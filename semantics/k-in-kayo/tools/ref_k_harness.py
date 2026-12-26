#!/usr/bin/env python3
"""Offline Reference-K evidence harvester with PGID RSS cap, RAM watermark guard, flock, and content-hashed disk cache."""

from __future__ import annotations

import argparse
import contextlib
import dataclasses
import datetime
import fcntl
import gzip
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
import tomllib
from pathlib import Path
from typing import Any, Iterator

DEFAULT_K_BIN = "/nix/store/18pfm4wc0m4b8phf1x7nwla65iv2s44r-k-7.1.337-4a46d1231473b599c699160132fd6e76a5c46406/bin"
DEFAULT_JAVA_OPTS = "-Xmx2G -XX:MaxMetaspaceSize=512M -XX:ActiveProcessorCount=2"
DEFAULT_LOCK_PATH = Path("/tmp/k-in-kayo-ref-k.lock")
DEFAULT_MAX_RSS_MB = 4096
DEFAULT_KOMPILE_TIMEOUT_S = 90.0
DEFAULT_EXEC_TIMEOUT_S = 30.0
DEFAULT_MIN_AVAIL_GB = 15.0
DEFAULT_MAX_SAVE_KORE_MB = 20
DEFAULT_CACHE_DIR = Path(__file__).resolve().parent.parent / "evidence" / "cache"
CACHE_SCHEMA_VERSION = 1
STDERR_TAIL_MAX_CHARS = 4000
MAX_CAPTURE_BYTES = 16 * 1024 * 1024

REQUIRES_RE = re.compile(r'^\s*requires\s+"([^"]+)"', re.MULTILINE)
KORE_PUNCT = frozenset("{}()[],:;")


class MemWatermarkError(RuntimeError):
    pass


@dataclasses.dataclass(frozen=True)
class HarnessConfig:
    k_bin: Path
    cache_dir: Path
    lock_path: Path
    max_rss_mb: int
    kompile_timeout_s: float
    exec_timeout_s: float
    min_avail_gb: float
    save_kore: bool
    max_save_kore_mb: int
    force: bool
    java_opts: str = DEFAULT_JAVA_OPTS


@dataclasses.dataclass
class ProcResult:
    status: str
    returncode: int | None
    stdout: str
    stderr: str
    wall_s: float
    peak_rss_mb: float
    reason: str | None = None


def read_mem_available_gib() -> float:
    with open("/proc/meminfo", "r", encoding="utf-8") as fh:
        for line in fh:
            if line.startswith("MemAvailable:"):
                kb = int(line.split()[1])
                return kb / (1024.0 * 1024.0)
    raise MemWatermarkError("Unable to read MemAvailable from /proc/meminfo")


def check_mem_watermark(min_avail_gb: float) -> float:
    avail = read_mem_available_gib()
    if avail < min_avail_gb:
        raise MemWatermarkError(
            f"Refusing to spawn Reference-K: MemAvailable={avail:.2f} GiB < required --min-avail-gb={min_avail_gb:.2f} GiB"
        )
    return avail


@contextlib.contextmanager
def exclusive_ref_k_lock(lock_path: Path) -> Iterator[None]:
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    with open(lock_path, "a+", encoding="utf-8") as lock_fh:
        fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)


def pgid_rss_kb(pgid: int) -> int:
    total_kb = 0
    proc_root = Path("/proc")
    for entry in proc_root.iterdir():
        if not entry.name.isdigit():
            continue
        try:
            stat_text = (entry / "stat").read_text()
            rparen = stat_text.rfind(")")
            if rparen < 0:
                continue
            fields = stat_text[rparen + 2 :].split()
            if len(fields) < 3:
                continue
            if int(fields[2]) != pgid:
                continue
            for line in (entry / "status").read_text().splitlines():
                if line.startswith("VmRSS:"):
                    total_kb += int(line.split()[1])
                    break
        except (FileNotFoundError, ProcessLookupError, PermissionError, ValueError):
            continue
    return total_kb


def kill_pgid(pgid: int) -> None:
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(pgid, sig)
        except ProcessLookupError:
            return
        if sig == signal.SIGTERM:
            time.sleep(0.2)


def _read_bounded_text(path: Path, max_bytes: int = MAX_CAPTURE_BYTES) -> str:
    if not path.exists():
        return ""
    with open(path, "rb") as fh:
        data = fh.read(max_bytes)
    return data.decode("utf-8", errors="replace")


def run_bounded(
    cmd: list[str],
    *,
    env: dict[str, str],
    cwd: Path | None,
    timeout_s: float,
    max_rss_mb: int,
    capture_dir: Path,
    tag: str,
) -> ProcResult:
    stdout_path = capture_dir / f"{tag}.stdout"
    stderr_path = capture_dir / f"{tag}.stderr"
    limit_kb = max_rss_mb * 1024
    peak_kb = 0
    status = "ok"
    reason: str | None = None

    t0 = time.monotonic()
    with open(stdout_path, "wb") as out_fh, open(stderr_path, "wb") as err_fh:
        proc = subprocess.Popen(
            cmd,
            cwd=str(cwd) if cwd else None,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=out_fh,
            stderr=err_fh,
            start_new_session=True,
        )
        pgid = proc.pid
        try:
            while True:
                rc = proc.poll()
                rss = pgid_rss_kb(pgid)
                if rss > peak_kb:
                    peak_kb = rss
                if rc is not None:
                    break
                elapsed = time.monotonic() - t0
                if rss > limit_kb:
                    status = "oom"
                    reason = f"RSS_LIMIT_EXCEEDED ({rss / 1024.0:.1f} MiB > {max_rss_mb} MiB)"
                    kill_pgid(pgid)
                    proc.wait()
                    break
                if elapsed > timeout_s:
                    status = "timeout"
                    reason = f"TIMEOUT_EXCEEDED ({elapsed:.1f}s > {timeout_s:.1f}s)"
                    kill_pgid(pgid)
                    proc.wait()
                    break
                time.sleep(0.05)
        except BaseException:
            kill_pgid(pgid)
            with contextlib.suppress(Exception):
                proc.wait(timeout=2)
            raise

    wall_s = time.monotonic() - t0
    stdout_text = _read_bounded_text(stdout_path)
    stderr_text = _read_bounded_text(stderr_path)
    if reason:
        stderr_text = (stderr_text + "\n" if stderr_text else "") + f"[ref_k_harness] {reason}"
    elif proc.returncode != 0:
        status = "err"

    return ProcResult(
        status=status,
        returncode=proc.returncode,
        stdout=stdout_text,
        stderr=stderr_text,
        wall_s=wall_s,
        peak_rss_mb=round(peak_kb / 1024.0, 2),
        reason=reason,
    )


def detect_k_version(k_bin: Path, cache_dir: Path) -> str:
    resolved_bin = k_bin.resolve()
    version_file = resolved_bin.parent / "lib" / "kframework" / "version"
    if version_file.is_file():
        text = version_file.read_text(encoding="utf-8").strip()
        if text:
            return text

    meta_path = cache_dir / "_k_versions.json"
    kompile_path = resolved_bin / "kompile"
    try:
        st = kompile_path.stat()
        sig = f"{resolved_bin}:{st.st_mtime_ns}:{st.st_size}"
    except OSError:
        sig = str(resolved_bin)

    cached_versions: dict[str, str] = {}
    if meta_path.is_file():
        with contextlib.suppress(Exception):
            cached_versions = json.loads(meta_path.read_text(encoding="utf-8"))
            if sig in cached_versions:
                return cached_versions[sig]

    env = os.environ.copy()
    env["JAVA_OPTS"] = DEFAULT_JAVA_OPTS
    env["K_OPTS"] = DEFAULT_JAVA_OPTS
    proc = subprocess.run(
        [str(kompile_path), "--version"],
        env=env,
        capture_output=True,
        text=True,
        timeout=15,
        check=False,
    )
    first_line = (proc.stdout or proc.stderr).splitlines()[0].strip() if (proc.stdout or proc.stderr) else "unknown"
    m = re.search(r"v?(\d+\.\d+\.\d+\S*)", first_line)
    version = m.group(1) if m else first_line

    cache_dir.mkdir(parents=True, exist_ok=True)
    cached_versions[sig] = version
    _atomic_write_text(meta_path, json.dumps(cached_versions, indent=2, sort_keys=True) + "\n")
    return version


def _atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, path)


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def collect_definition_files(def_file: Path, extra_files: list[Path]) -> tuple[list[tuple[str, str]], list[Path]]:
    seed_files = [def_file.resolve()] + [p.resolve() for p in extra_files]
    for p in seed_files:
        if not p.is_file():
            raise FileNotFoundError(f"Definition file not found: {p}")

    search_dirs: list[Path] = []
    for p in seed_files:
        if p.parent not in search_dirs:
            search_dirs.append(p.parent)

    visited: dict[Path, str] = {}
    queue: list[Path] = list(seed_files)
    while queue:
        cur = queue.pop(0)
        if cur in visited:
            continue
        content = cur.read_text(encoding="utf-8")
        visited[cur] = content
        if cur.suffix in (".k", ".md"):
            for req in REQUIRES_RE.findall(content):
                candidates = [cur.parent / req] + [d / req for d in search_dirs]
                for cand in candidates:
                    if cand.is_file():
                        resolved = cand.resolve()
                        if resolved not in visited:
                            queue.append(resolved)
                        if resolved.parent not in search_dirs:
                            search_dirs.append(resolved.parent)
                        break

    all_paths = list(visited.keys())
    common = Path(os.path.commonpath([str(p.parent) for p in all_paths]))
    entries = sorted(
        (p.relative_to(common).as_posix(), visited[p])
        for p in all_paths
    )
    return entries, search_dirs


def compute_cache_key(
    *,
    k_version: str,
    backend: str,
    main_module: str,
    syntax_module: str | None,
    files: list[tuple[str, str]],
    program_text: str | None,
    extra_flags: list[str],
) -> str:
    payload = {
        "schema": CACHE_SCHEMA_VERSION,
        "k_version": k_version,
        "backend": backend,
        "main_module": main_module,
        "syntax_module": syntax_module,
        "files": files,
        "program_text": program_text,
        "extra_flags": extra_flags,
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def normalize_kore(text: str | None) -> str | None:
    if text is None:
        return None
    out: list[str] = []
    i = 0
    n = len(text)
    pending_space = False

    while i < n:
        ch = text[i]
        if ch == '"':
            if pending_space and out and out[-1] not in KORE_PUNCT:
                out.append(" ")
            pending_space = False
            start = i
            i += 1
            while i < n:
                c = text[i]
                if c == "\\" and i + 1 < n:
                    i += 2
                    continue
                if c == '"':
                    i += 1
                    break
                i += 1
            out.append(text[start:i])
            continue

        if ch == "/" and i + 1 < n and text[i + 1] == "*":
            i += 2
            while i + 1 < n and not (text[i] == "*" and text[i + 1] == "/"):
                i += 1
            i = min(i + 2, n)
            pending_space = True
            continue

        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            i += 2
            while i < n and text[i] != "\n":
                i += 1
            pending_space = True
            continue

        if ch.isspace():
            pending_space = True
            i += 1
            continue

        if ch in KORE_PUNCT:
            pending_space = False
            out.append(ch)
            i += 1
            continue

        if pending_space and out and out[-1] not in KORE_PUNCT:
            out.append(" ")
        pending_space = False
        out.append(ch)
        i += 1

    return "".join(out)


def tail_stderr(text: str, limit: int = STDERR_TAIL_MAX_CHARS) -> str:
    stripped = text.strip()
    if len(stripped) <= limit:
        return stripped
    return stripped[-limit:]


def build_k_env(cfg: HarnessConfig, tmpdir: Path) -> dict[str, str]:
    sys_tmp = tmpdir / "sys-tmp"
    sys_tmp.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["PATH"] = f"{cfg.k_bin}:{env.get('PATH', '')}"
    env["JAVA_OPTS"] = cfg.java_opts
    env["K_OPTS"] = cfg.java_opts
    env["TMPDIR"] = str(sys_tmp)
    env["KSERVER_SOCKET"] = str(tmpdir / "no-kserver")
    return env


def _cache_record_path(cache_dir: Path, cache_key: str) -> Path:
    return cache_dir / f"{cache_key}.json"


def _cache_kore_path(cache_dir: Path, cache_key: str) -> Path:
    return cache_dir / f"{cache_key}.definition.kore.gz"


def _load_cache_hit(cfg: HarnessConfig, cache_key: str) -> dict[str, Any] | None:
    if cfg.force:
        return None
    rec_path = _cache_record_path(cfg.cache_dir, cache_key)
    if not rec_path.is_file():
        return None
    try:
        rec = json.loads(rec_path.read_text(encoding="utf-8"))
    except Exception:
        return None
    if cfg.save_kore and rec.get("status") == "ok" and not rec.get("definition_kore_capped"):
        kore_path = _cache_kore_path(cfg.cache_dir, cache_key)
        if not kore_path.is_file():
            return None
    return rec


def _maybe_save_definition_kore(
    cfg: HarnessConfig,
    cache_key: str,
    def_kore_path: Path,
) -> tuple[str | None, int | None, str | None, bool]:
    if not def_kore_path.is_file():
        return None, None, None, False
    size_bytes = def_kore_path.stat().st_size
    sha = _sha256_file(def_kore_path)
    if not cfg.save_kore:
        return sha, size_bytes, None, False
    max_bytes = cfg.max_save_kore_mb * 1024 * 1024
    if size_bytes > max_bytes:
        return sha, size_bytes, None, True
    out_path = _cache_kore_path(cfg.cache_dir, cache_key)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = out_path.with_name(f".{out_path.name}.tmp.{os.getpid()}")
    with open(def_kore_path, "rb") as src, gzip.open(tmp_path, "wb", compresslevel=6) as dst:
        while True:
            chunk = src.read(1024 * 1024)
            if not chunk:
                break
            dst.write(chunk)
    os.replace(tmp_path, out_path)
    return sha, size_bytes, out_path.name, False


def _utc_now_iso() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def run_single_backend(
    cfg: HarnessConfig,
    *,
    def_file: Path,
    extra_files: list[Path],
    main_module: str,
    syntax_module: str | None,
    backend: str,
    program_text: str | None,
    kompile_flags: list[str],
    krun_flags: list[str],
) -> tuple[dict[str, Any], bool]:
    k_version = detect_k_version(cfg.k_bin, cfg.cache_dir)
    files, search_dirs = collect_definition_files(def_file, extra_files)
    extra_flag_key = [f"kompile:{f}" for f in kompile_flags] + [f"krun:{f}" for f in krun_flags]
    cache_key = compute_cache_key(
        k_version=k_version,
        backend=backend,
        main_module=main_module,
        syntax_module=syntax_module,
        files=files,
        program_text=program_text,
        extra_flags=extra_flag_key,
    )

    hit = _load_cache_hit(cfg, cache_key)
    if hit is not None:
        return hit, True

    with exclusive_ref_k_lock(cfg.lock_path):
        hit = _load_cache_hit(cfg, cache_key)
        if hit is not None:
            return hit, True

        check_mem_watermark(cfg.min_avail_gb)

        with tempfile.TemporaryDirectory(prefix="ref-k-harness-") as tmp_str:
            tmpdir = Path(tmp_str)
            env = build_k_env(cfg, tmpdir)
            kompiled_dir = tmpdir / "kompiled"
            k_tmp_kompile = tmpdir / "k-tmp-kompile"
            k_tmp_kompile.mkdir()

            kompile_cmd = [
                str(cfg.k_bin / "kompile"),
                "--backend",
                backend,
                "--main-module",
                main_module,
                "--output-definition",
                str(kompiled_dir),
                "--temp-dir",
                str(k_tmp_kompile),
            ]
            if syntax_module:
                kompile_cmd.extend(["--syntax-module", syntax_module])
            for inc_dir in search_dirs:
                kompile_cmd.extend(["-I", str(inc_dir)])
            kompile_cmd.extend(kompile_flags)
            kompile_cmd.append(str(def_file.resolve()))

            komp = run_bounded(
                kompile_cmd,
                env=env,
                cwd=tmpdir,
                timeout_s=cfg.kompile_timeout_s,
                max_rss_mb=cfg.max_rss_mb,
                capture_dir=tmpdir,
                tag="kompile",
            )

            peak_rss = komp.peak_rss_mb
            total_wall = komp.wall_s
            def_kore_sha: str | None = None
            def_kore_bytes: int | None = None
            def_kore_saved: str | None = None
            def_kore_capped = False

            if komp.status != "ok":
                rec_status = komp.status if komp.status in ("timeout", "oom") else "kompile-err"
                record: dict[str, Any] = {
                    "cache_key": cache_key,
                    "k_version": k_version,
                    "mode": "run",
                    "status": rec_status,
                    "backend": backend,
                    "main_module": main_module,
                    "syntax_module": syntax_module,
                    "definition_kore_sha256": None,
                    "output_kore": None,
                    "output_pretty": None,
                    "stderr_tail": tail_stderr(komp.stderr),
                    "wall_s": round(total_wall, 3),
                    "kompile_wall_s": round(komp.wall_s, 3),
                    "exec_wall_s": 0.0,
                    "peak_rss_mb": peak_rss,
                    "timestamp": _utc_now_iso(),
                }
            else:
                def_kore_sha, def_kore_bytes, def_kore_saved, def_kore_capped = _maybe_save_definition_kore(
                    cfg, cache_key, kompiled_dir / "definition.kore"
                )
                check_mem_watermark(cfg.min_avail_gb)

                k_tmp_krun = tmpdir / "k-tmp-krun"
                k_tmp_krun.mkdir()
                result_kore_path = tmpdir / "result.kore"
                krun_cmd = [
                    str(cfg.k_bin / "krun"),
                    "-d",
                    str(kompiled_dir),
                    "--output",
                    "kore",
                    "--output-file",
                    str(result_kore_path),
                    "--color",
                    "off",
                    "--temp-dir",
                    str(k_tmp_krun),
                ]
                krun_cmd.extend(krun_flags)
                if program_text is not None:
                    pgm_path = tmpdir / "program.in"
                    pgm_path.write_text(program_text, encoding="utf-8")
                    krun_cmd.append(str(pgm_path))

                kr = run_bounded(
                    krun_cmd,
                    env=env,
                    cwd=tmpdir,
                    timeout_s=cfg.exec_timeout_s,
                    max_rss_mb=cfg.max_rss_mb,
                    capture_dir=tmpdir,
                    tag="krun",
                )
                peak_rss = max(peak_rss, kr.peak_rss_mb)
                total_wall += kr.wall_s

                if kr.status != "ok":
                    rec_status = kr.status if kr.status in ("timeout", "oom") else "krun-err"
                    record = {
                        "cache_key": cache_key,
                        "k_version": k_version,
                        "mode": "run",
                        "status": rec_status,
                        "backend": backend,
                        "main_module": main_module,
                        "syntax_module": syntax_module,
                        "definition_kore_sha256": def_kore_sha,
                        "output_kore": None,
                        "output_pretty": None,
                        "stderr_tail": tail_stderr(kr.stderr),
                        "wall_s": round(total_wall, 3),
                        "kompile_wall_s": round(komp.wall_s, 3),
                        "exec_wall_s": round(kr.wall_s, 3),
                        "peak_rss_mb": peak_rss,
                        "timestamp": _utc_now_iso(),
                    }
                else:
                    output_kore = (
                        _read_bounded_text(result_kore_path)
                        if result_kore_path.is_file()
                        else kr.stdout
                    )
                    output_pretty: str | None = None
                    stderr_combined = kr.stderr
                    if result_kore_path.is_file() and output_kore.strip():
                        k_tmp_kp = tmpdir / "k-tmp-kore-print"
                        k_tmp_kp.mkdir()
                        kp_cmd = [
                            str(cfg.k_bin / "kore-print"),
                            str(result_kore_path),
                            "-d",
                            str(kompiled_dir),
                            "--output",
                            "pretty",
                            "--color",
                            "off",
                            "--temp-dir",
                            str(k_tmp_kp),
                        ]
                        kp = run_bounded(
                            kp_cmd,
                            env=env,
                            cwd=tmpdir,
                            timeout_s=cfg.exec_timeout_s,
                            max_rss_mb=cfg.max_rss_mb,
                            capture_dir=tmpdir,
                            tag="kore-print",
                        )
                        peak_rss = max(peak_rss, kp.peak_rss_mb)
                        total_wall += kp.wall_s
                        if kp.status == "ok":
                            output_pretty = kp.stdout
                        elif kp.stderr:
                            stderr_combined = (stderr_combined + "\n" if stderr_combined else "") + kp.stderr

                    record = {
                        "cache_key": cache_key,
                        "k_version": k_version,
                        "mode": "run",
                        "status": "ok",
                        "backend": backend,
                        "main_module": main_module,
                        "syntax_module": syntax_module,
                        "definition_kore_sha256": def_kore_sha,
                        "output_kore": output_kore,
                        "output_pretty": output_pretty,
                        "stderr_tail": tail_stderr(stderr_combined),
                        "wall_s": round(total_wall, 3),
                        "kompile_wall_s": round(komp.wall_s, 3),
                        "exec_wall_s": round(kr.wall_s, 3),
                        "peak_rss_mb": peak_rss,
                        "timestamp": _utc_now_iso(),
                    }

            if cfg.save_kore:
                record["definition_kore_bytes"] = def_kore_bytes
                record["definition_kore_saved"] = def_kore_saved
                if def_kore_capped:
                    record["definition_kore_capped"] = True

            _atomic_write_text(
                _cache_record_path(cfg.cache_dir, cache_key),
                json.dumps(record, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
            )
            return record, False


def run_parse(
    cfg: HarnessConfig,
    *,
    def_file: Path,
    extra_files: list[Path],
    main_module: str,
    syntax_module: str | None,
    backend: str,
    program_text: str,
    tool: str,
    parse_module: str | None,
    parse_sort: str | None,
    kompile_flags: list[str],
) -> tuple[dict[str, Any], bool]:
    k_version = detect_k_version(cfg.k_bin, cfg.cache_dir)
    files, search_dirs = collect_definition_files(def_file, extra_files)
    extra_flag_key = [
        "mode:parse",
        f"tool:{tool}",
        f"parse_module:{parse_module or ''}",
        f"parse_sort:{parse_sort or ''}",
    ] + [f"kompile:{f}" for f in kompile_flags]
    cache_key = compute_cache_key(
        k_version=k_version,
        backend=backend,
        main_module=main_module,
        syntax_module=syntax_module,
        files=files,
        program_text=program_text,
        extra_flags=extra_flag_key,
    )

    hit = _load_cache_hit(cfg, cache_key)
    if hit is not None:
        return hit, True

    with exclusive_ref_k_lock(cfg.lock_path):
        hit = _load_cache_hit(cfg, cache_key)
        if hit is not None:
            return hit, True

        check_mem_watermark(cfg.min_avail_gb)

        with tempfile.TemporaryDirectory(prefix="ref-k-parse-") as tmp_str:
            tmpdir = Path(tmp_str)
            env = build_k_env(cfg, tmpdir)
            kompiled_dir = tmpdir / "kompiled"
            k_tmp_kompile = tmpdir / "k-tmp-kompile"
            k_tmp_kompile.mkdir()

            kompile_cmd = [
                str(cfg.k_bin / "kompile"),
                "--backend",
                backend,
                "--main-module",
                main_module,
                "--output-definition",
                str(kompiled_dir),
                "--temp-dir",
                str(k_tmp_kompile),
            ]
            if syntax_module:
                kompile_cmd.extend(["--syntax-module", syntax_module])
            for inc_dir in search_dirs:
                kompile_cmd.extend(["-I", str(inc_dir)])
            kompile_cmd.extend(kompile_flags)
            kompile_cmd.append(str(def_file.resolve()))

            komp = run_bounded(
                kompile_cmd,
                env=env,
                cwd=tmpdir,
                timeout_s=cfg.kompile_timeout_s,
                max_rss_mb=cfg.max_rss_mb,
                capture_dir=tmpdir,
                tag="kompile",
            )
            peak_rss = komp.peak_rss_mb
            total_wall = komp.wall_s
            def_kore_sha: str | None = None
            def_kore_bytes: int | None = None
            def_kore_saved: str | None = None
            def_kore_capped = False

            if komp.status != "ok":
                rec_status = komp.status if komp.status in ("timeout", "oom") else "kompile-err"
                record: dict[str, Any] = {
                    "cache_key": cache_key,
                    "k_version": k_version,
                    "mode": "parse",
                    "tool": tool,
                    "status": rec_status,
                    "backend": backend,
                    "main_module": main_module,
                    "syntax_module": syntax_module,
                    "definition_kore_sha256": None,
                    "output_kore": None,
                    "output_pretty": None,
                    "stderr_tail": tail_stderr(komp.stderr),
                    "wall_s": round(total_wall, 3),
                    "kompile_wall_s": round(komp.wall_s, 3),
                    "exec_wall_s": 0.0,
                    "peak_rss_mb": peak_rss,
                    "timestamp": _utc_now_iso(),
                }
            else:
                def_kore_sha, def_kore_bytes, def_kore_saved, def_kore_capped = _maybe_save_definition_kore(
                    cfg, cache_key, kompiled_dir / "definition.kore"
                )
                check_mem_watermark(cfg.min_avail_gb)

                pgm_path = tmpdir / "program.in"
                pgm_path.write_text(program_text, encoding="utf-8")
                k_tmp_parse = tmpdir / "k-tmp-parse"
                k_tmp_parse.mkdir()
                out_kore_path = tmpdir / "parsed.kore"

                if tool == "kast":
                    parse_cmd = [
                        str(cfg.k_bin / "kast"),
                        str(pgm_path),
                        "-d",
                        str(kompiled_dir),
                        "--output",
                        "kore",
                        "--output-file",
                        str(out_kore_path),
                        "--color",
                        "OFF",
                        "--temp-dir",
                        str(k_tmp_parse),
                    ]
                else:
                    parse_cmd = [
                        str(cfg.k_bin / "kparse"),
                        str(pgm_path),
                        "-d",
                        str(kompiled_dir),
                        "--output-file",
                        str(out_kore_path),
                        "--temp-dir",
                        str(k_tmp_parse),
                    ]
                if parse_module:
                    parse_cmd.extend(["-m", parse_module])
                if parse_sort:
                    parse_cmd.extend(["-s", parse_sort])

                pr = run_bounded(
                    parse_cmd,
                    env=env,
                    cwd=tmpdir,
                    timeout_s=cfg.exec_timeout_s,
                    max_rss_mb=cfg.max_rss_mb,
                    capture_dir=tmpdir,
                    tag="parse",
                )
                peak_rss = max(peak_rss, pr.peak_rss_mb)
                total_wall += pr.wall_s

                if pr.status != "ok":
                    rec_status = pr.status if pr.status in ("timeout", "oom") else "krun-err"
                    record = {
                        "cache_key": cache_key,
                        "k_version": k_version,
                        "mode": "parse",
                        "tool": tool,
                        "status": rec_status,
                        "backend": backend,
                        "main_module": main_module,
                        "syntax_module": syntax_module,
                        "definition_kore_sha256": def_kore_sha,
                        "output_kore": None,
                        "output_pretty": None,
                        "stderr_tail": tail_stderr(pr.stderr),
                        "wall_s": round(total_wall, 3),
                        "kompile_wall_s": round(komp.wall_s, 3),
                        "exec_wall_s": round(pr.wall_s, 3),
                        "peak_rss_mb": peak_rss,
                        "timestamp": _utc_now_iso(),
                    }
                else:
                    output_kore = (
                        _read_bounded_text(out_kore_path)
                        if out_kore_path.is_file()
                        else pr.stdout
                    )
                    output_pretty: str | None = None
                    if out_kore_path.is_file() and output_kore.strip():
                        k_tmp_kp = tmpdir / "k-tmp-kore-print"
                        k_tmp_kp.mkdir()
                        kp_cmd = [
                            str(cfg.k_bin / "kore-print"),
                            str(out_kore_path),
                            "-d",
                            str(kompiled_dir),
                            "--output",
                            "pretty",
                            "--color",
                            "off",
                            "--temp-dir",
                            str(k_tmp_kp),
                        ]
                        kp = run_bounded(
                            kp_cmd,
                            env=env,
                            cwd=tmpdir,
                            timeout_s=cfg.exec_timeout_s,
                            max_rss_mb=cfg.max_rss_mb,
                            capture_dir=tmpdir,
                            tag="kore-print",
                        )
                        peak_rss = max(peak_rss, kp.peak_rss_mb)
                        total_wall += kp.wall_s
                        if kp.status == "ok":
                            output_pretty = kp.stdout

                    record = {
                        "cache_key": cache_key,
                        "k_version": k_version,
                        "mode": "parse",
                        "tool": tool,
                        "status": "ok",
                        "backend": backend,
                        "main_module": main_module,
                        "syntax_module": syntax_module,
                        "definition_kore_sha256": def_kore_sha,
                        "output_kore": output_kore,
                        "output_pretty": output_pretty,
                        "stderr_tail": tail_stderr(pr.stderr),
                        "wall_s": round(total_wall, 3),
                        "kompile_wall_s": round(komp.wall_s, 3),
                        "exec_wall_s": round(pr.wall_s, 3),
                        "peak_rss_mb": peak_rss,
                        "timestamp": _utc_now_iso(),
                    }

            if cfg.save_kore:
                record["definition_kore_bytes"] = def_kore_bytes
                record["definition_kore_saved"] = def_kore_saved
                if def_kore_capped:
                    record["definition_kore_capped"] = True

            _atomic_write_text(
                _cache_record_path(cfg.cache_dir, cache_key),
                json.dumps(record, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
            )
            return record, False


def compare_backend_results(
    results: dict[str, dict[str, Any]],
) -> tuple[bool | None, bool, dict[str, Any] | None]:
    if len(results) < 2:
        return None, False, None

    statuses = {b: rec.get("status") for b, rec in sorted(results.items())}
    if any(s != "ok" for s in statuses.values()):
        unique_statuses = set(statuses.values())
        reason = "status_mismatch" if len(unique_statuses) > 1 else "non_ok_status"
        return False, True, {"reason": reason, "statuses": statuses}

    normalized = {b: normalize_kore(rec.get("output_kore")) for b, rec in sorted(results.items())}
    unique_outputs = set(normalized.values())
    if len(unique_outputs) == 1:
        return True, False, None

    hashes = {
        b: hashlib.sha256((val or "").encode("utf-8")).hexdigest()
        for b, val in normalized.items()
    }
    return False, True, {
        "reason": "output_kore_mismatch",
        "normalized_sha256": hashes,
        "output_pretty": {b: results[b].get("output_pretty") for b in sorted(results)},
    }


def _resolve_program_text(pgm: str | None, pgm_file: Path | None) -> str | None:
    if pgm is not None and pgm_file is not None:
        raise ValueError("Specify at most one of --pgm or --pgm-file")
    if pgm_file is not None:
        return pgm_file.read_text(encoding="utf-8")
    return pgm


def _toml_value(val: Any) -> str:
    if isinstance(val, bool):
        return "true" if val else "false"
    if isinstance(val, int):
        return str(val)
    if isinstance(val, float):
        return repr(val)
    if isinstance(val, str):
        return json.dumps(val, ensure_ascii=False)
    if isinstance(val, list):
        return "[" + ", ".join(_toml_value(v) for v in val) + "]"
    raise TypeError(f"Unsupported TOML scalar: {type(val).__name__}")


def render_ledger_toml(ledger: dict[str, Any]) -> str:
    lines: list[str] = [
        f"schema = {_toml_value(ledger['schema'])}",
        f"manifest = {_toml_value(ledger['manifest'])}",
        f"k_version = {_toml_value(ledger['k_version'])}",
        "",
        "[summary]",
    ]
    for k, v in sorted(ledger["summary"].items()):
        lines.append(f"{k} = {_toml_value(v)}")
    for case in ledger["cases"]:
        lines.append("")
        lines.append("[[case]]")
        for key in (
            "id",
            "mode",
            "def",
            "main_module",
            "syntax_module",
            "agree",
            "open_point",
            "expect_agree",
            "expectation_met",
            "disagreement_reason",
            "notes",
        ):
            val = case.get(key)
            if val is not None:
                lines.append(f"{key} = {_toml_value(val)}")
        for bname, binfo in sorted(case.get("backends", {}).items()):
            lines.append("")
            lines.append(f"[case.backends.{bname}]")
            for bk in (
                "cache_key",
                "cache_hit",
                "status",
                "definition_kore_sha256",
                "output_kore_normalized_sha256",
                "output_pretty",
                "stderr_tail",
                "wall_s",
                "peak_rss_mb",
                "timestamp",
            ):
                bv = binfo.get(bk)
                if bv is not None:
                    lines.append(f"{bk} = {_toml_value(bv)}")
    return "\n".join(lines) + "\n"


def _summarize_record_for_ledger(rec: dict[str, Any], cache_hit: bool) -> dict[str, Any]:
    norm = normalize_kore(rec.get("output_kore"))
    norm_sha = hashlib.sha256(norm.encode("utf-8")).hexdigest() if norm is not None else None
    out: dict[str, Any] = {
        "cache_key": rec["cache_key"],
        "cache_hit": cache_hit,
        "status": rec["status"],
        "definition_kore_sha256": rec.get("definition_kore_sha256"),
        "output_kore_normalized_sha256": norm_sha,
        "output_pretty": rec.get("output_pretty"),
        "stderr_tail": rec.get("stderr_tail", ""),
        "wall_s": rec.get("wall_s"),
        "peak_rss_mb": rec.get("peak_rss_mb"),
        "timestamp": rec.get("timestamp"),
    }
    return out


def cmd_run(args: argparse.Namespace, cfg: HarnessConfig) -> int:
    backends = [b.strip() for b in args.backends.split(",") if b.strip()]
    if not backends:
        print("Error: --backends must specify at least one backend", file=sys.stderr)
        return 2
    for b in backends:
        if b not in ("haskell", "llvm", "kore"):
            print(f"Error: unsupported backend {b!r}; expected haskell, llvm, or kore", file=sys.stderr)
            return 2

    pgm_text = _resolve_program_text(args.pgm, Path(args.pgm_file) if args.pgm_file else None)
    def_file = Path(args.def_file)
    extra_files = [Path(p) for p in (args.extra or [])]

    per_backend: dict[str, dict[str, Any]] = {}
    hits: dict[str, bool] = {}
    for b in backends:
        rec, is_hit = run_single_backend(
            cfg,
            def_file=def_file,
            extra_files=extra_files,
            main_module=args.main_module,
            syntax_module=args.syntax_module,
            backend=b,
            program_text=pgm_text,
            kompile_flags=args.kompile_flag or [],
            krun_flags=args.krun_flag or [],
        )
        per_backend[b] = rec
        hits[b] = is_hit

    agree, open_point, disagreement = compare_backend_results(per_backend)
    output_backends = {
        b: {**per_backend[b], "cache_hit": hits[b]}
        for b in backends
    }
    result = {
        "mode": "run",
        "main_module": args.main_module,
        "syntax_module": args.syntax_module,
        "agree": agree,
        "open_point": open_point,
        "disagreement": disagreement,
        "backends": output_backends,
    }
    print(json.dumps(result, separators=(",", ":"), sort_keys=True, ensure_ascii=False))
    if args.fail_on_disagreement and agree is False:
        return 1
    return 0


def cmd_parse(args: argparse.Namespace, cfg: HarnessConfig) -> int:
    pgm_text = _resolve_program_text(args.pgm, Path(args.pgm_file) if args.pgm_file else None)
    if pgm_text is None:
        print("Error: parse requires --pgm or --pgm-file", file=sys.stderr)
        return 2

    rec, is_hit = run_parse(
        cfg,
        def_file=Path(args.def_file),
        extra_files=[Path(p) for p in (args.extra or [])],
        main_module=args.main_module,
        syntax_module=args.syntax_module,
        backend=args.backend,
        program_text=pgm_text,
        tool=args.tool,
        parse_module=args.parse_module,
        parse_sort=args.sort,
        kompile_flags=args.kompile_flag or [],
    )
    out = {**rec, "cache_hit": is_hit}
    print(json.dumps(out, separators=(",", ":"), sort_keys=True, ensure_ascii=False))
    return 0


def cmd_batch(args: argparse.Namespace, cfg: HarnessConfig) -> int:
    manifest_path = Path(args.manifest).resolve()
    manifest_dir = manifest_path.parent
    data = tomllib.loads(manifest_path.read_text(encoding="utf-8"))
    defaults = data.get("defaults", {})
    cases = data.get("case", [])

    default_backends = defaults.get("backends", ["haskell", "llvm"])
    k_version = detect_k_version(cfg.k_bin, cfg.cache_dir)

    ledger_cases: list[dict[str, Any]] = []
    summary = {
        "total": len(cases),
        "ok": 0,
        "errors": 0,
        "disagreements": 0,
        "cache_hits": 0,
        "cache_misses": 0,
    }

    for idx, c in enumerate(cases):
        case_id = str(c.get("id", f"case-{idx + 1}"))
        mode = str(c.get("mode", "run"))
        raw_def = str(c["def"])
        def_path = (manifest_dir / raw_def).resolve() if not Path(raw_def).is_absolute() else Path(raw_def)
        extra_paths = [
            (manifest_dir / p).resolve() if not Path(p).is_absolute() else Path(p)
            for p in c.get("extra", [])
        ]
        main_module = str(c["main_module"])
        syntax_module = c.get("syntax_module")
        if syntax_module is not None:
            syntax_module = str(syntax_module)

        pgm_text: str | None = None
        if "pgm" in c and "pgm_file" in c:
            raise ValueError(f"Case {case_id!r} specifies both pgm and pgm_file")
        if "pgm" in c:
            pgm_text = str(c["pgm"])
        elif "pgm_file" in c:
            raw_pf = str(c["pgm_file"])
            pf = (manifest_dir / raw_pf).resolve() if not Path(raw_pf).is_absolute() else Path(raw_pf)
            pgm_text = pf.read_text(encoding="utf-8")

        case_cfg = dataclasses.replace(
            cfg,
            save_kore=bool(c.get("save_kore", defaults.get("save_kore", cfg.save_kore))),
            max_rss_mb=int(c.get("max_rss_mb", defaults.get("max_rss_mb", cfg.max_rss_mb))),
            kompile_timeout_s=float(c.get("kompile_timeout", defaults.get("kompile_timeout", cfg.kompile_timeout_s))),
            exec_timeout_s=float(c.get("krun_timeout", defaults.get("krun_timeout", cfg.exec_timeout_s))),
            min_avail_gb=float(c.get("min_avail_gb", defaults.get("min_avail_gb", cfg.min_avail_gb))),
        )
        kompile_flags = [str(f) for f in c.get("kompile_flags", defaults.get("kompile_flags", []))]

        entry: dict[str, Any] = {
            "id": case_id,
            "mode": mode,
            "def": raw_def,
            "main_module": main_module,
            "syntax_module": syntax_module,
            "notes": c.get("notes"),
            "backends": {},
        }

        if mode == "parse":
            if pgm_text is None:
                raise ValueError(f"Parse case {case_id!r} requires pgm or pgm_file")
            backend = str(c.get("backend", defaults.get("parse_backend", "kore")))
            rec, is_hit = run_parse(
                case_cfg,
                def_file=def_path,
                extra_files=extra_paths,
                main_module=main_module,
                syntax_module=syntax_module,
                backend=backend,
                program_text=pgm_text,
                tool=str(c.get("tool", "kparse")),
                parse_module=c.get("parse_module"),
                parse_sort=c.get("sort"),
                kompile_flags=kompile_flags,
            )
            entry["backends"][backend] = _summarize_record_for_ledger(rec, is_hit)
            if is_hit:
                summary["cache_hits"] += 1
            else:
                summary["cache_misses"] += 1
            if rec["status"] == "ok":
                summary["ok"] += 1
            else:
                summary["errors"] += 1
        elif mode == "run":
            backends = [str(b) for b in c.get("backends", default_backends)]
            krun_flags = [str(f) for f in c.get("krun_flags", defaults.get("krun_flags", []))]
            per_backend: dict[str, dict[str, Any]] = {}
            for b in backends:
                rec, is_hit = run_single_backend(
                    case_cfg,
                    def_file=def_path,
                    extra_files=extra_paths,
                    main_module=main_module,
                    syntax_module=syntax_module,
                    backend=b,
                    program_text=pgm_text,
                    kompile_flags=kompile_flags,
                    krun_flags=krun_flags,
                )
                per_backend[b] = rec
                entry["backends"][b] = _summarize_record_for_ledger(rec, is_hit)
                if is_hit:
                    summary["cache_hits"] += 1
                else:
                    summary["cache_misses"] += 1

            agree, open_point, disagreement = compare_backend_results(per_backend)
            entry["agree"] = agree
            entry["open_point"] = open_point
            if disagreement:
                entry["disagreement_reason"] = disagreement["reason"]
            if "expect_agree" in c:
                exp = bool(c["expect_agree"])
                entry["expect_agree"] = exp
                entry["expectation_met"] = agree is exp
            if open_point:
                summary["disagreements"] += 1
            if all(r["status"] == "ok" for r in per_backend.values()):
                summary["ok"] += 1
            else:
                summary["errors"] += 1
        else:
            raise ValueError(f"Case {case_id!r} has unsupported mode {mode!r}")

        ledger_cases.append(entry)

    ledger = {
        "schema": CACHE_SCHEMA_VERSION,
        "manifest": manifest_path.name,
        "k_version": k_version,
        "summary": summary,
        "cases": ledger_cases,
    }

    out_path = Path(args.out) if args.out else None
    fmt = args.format
    if fmt is None:
        if out_path and out_path.suffix.lower() == ".toml":
            fmt = "toml"
        else:
            fmt = "json"

    rendered = (
        render_ledger_toml(ledger)
        if fmt == "toml"
        else json.dumps(ledger, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    )
    if out_path:
        _atomic_write_text(out_path, rendered)
    print(rendered, end="")
    return 0


def _add_common_args(parser: argparse.ArgumentParser) -> None:
    parser.add_argument(
        "--k-bin",
        default=os.environ.get("K_BIN", DEFAULT_K_BIN),
        help=f"Reference K bin directory (default: $K_BIN or {DEFAULT_K_BIN})",
    )
    parser.add_argument(
        "--cache-dir",
        default=os.environ.get("REF_K_CACHE_DIR", str(DEFAULT_CACHE_DIR)),
        help=f"Content-hashed cache directory (default: {DEFAULT_CACHE_DIR})",
    )
    parser.add_argument(
        "--lock-file",
        default=str(DEFAULT_LOCK_PATH),
        help=f"Exclusive flock path (default: {DEFAULT_LOCK_PATH})",
    )
    parser.add_argument(
        "--max-rss-mb",
        type=int,
        default=DEFAULT_MAX_RSS_MB,
        help=f"Process-group RSS cap in MiB (default: {DEFAULT_MAX_RSS_MB})",
    )
    parser.add_argument(
        "--kompile-timeout",
        type=float,
        default=DEFAULT_KOMPILE_TIMEOUT_S,
        help=f"kompile wall-clock timeout in seconds (default: {DEFAULT_KOMPILE_TIMEOUT_S})",
    )
    parser.add_argument(
        "--krun-timeout",
        type=float,
        default=DEFAULT_EXEC_TIMEOUT_S,
        help=f"krun/kore-exec/kparse wall-clock timeout in seconds (default: {DEFAULT_EXEC_TIMEOUT_S})",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=None,
        help="Optional timeout override (seconds) applied to both kompile and krun/kparse",
    )
    parser.add_argument(
        "--min-avail-gb",
        type=float,
        default=DEFAULT_MIN_AVAIL_GB,
        help=f"Minimum host MemAvailable in GiB required to spawn Reference-K (default: {DEFAULT_MIN_AVAIL_GB})",
    )
    parser.add_argument(
        "--save-kore",
        action="store_true",
        help="Save gzip-compressed definition.kore alongside the cache record (subject to --max-save-kore-mb)",
    )
    parser.add_argument(
        "--max-save-kore-mb",
        type=int,
        default=DEFAULT_MAX_SAVE_KORE_MB,
        help=f"Maximum uncompressed definition.kore size in MiB to save with --save-kore (default: {DEFAULT_MAX_SAVE_KORE_MB})",
    )
    parser.add_argument(
        "--force",
        action="store_true",
        help="Bypass cache and re-run Reference-K",
    )


def build_arg_parser() -> argparse.ArgumentParser:
    common = argparse.ArgumentParser(add_help=False)
    _add_common_args(common)

    ap = argparse.ArgumentParser(
        prog="ref_k_harness.py",
        description="Memory-safe, content-hashed offline Reference-K evidence harvester.",
    )
    sub = ap.add_subparsers(dest="subcommand", required=True)

    p_run = sub.add_parser("run", parents=[common], help="Run a K definition on one or more backends and compare outputs")
    p_run.add_argument("--def", dest="def_file", required=True, help="Main K definition file (.k or .md)")
    p_run.add_argument("--extra", action="append", default=[], help="Additional .k/.md files (repeatable)")
    p_run.add_argument("--main-module", required=True, help="Main K module name")
    p_run.add_argument("--syntax-module", default=None, help="Syntax module name (optional)")
    p_run.add_argument("--pgm-file", default=None, help="Program file to execute")
    p_run.add_argument("--pgm", default=None, help="Inline program text to execute")
    p_run.add_argument("--backends", default="haskell,llvm", help="Comma-separated backends (default: haskell,llvm)")
    p_run.add_argument("--kompile-flag", action="append", default=[], help="Extra flag passed to kompile (repeatable)")
    p_run.add_argument("--krun-flag", action="append", default=[], help="Extra flag passed to krun (repeatable)")
    p_run.add_argument("--fail-on-disagreement", action="store_true", help="Exit 1 when backends disagree")

    p_parse = sub.add_parser("parse", parents=[common], help="Harvest reference inner-K parse tree via kompile + kparse/kast")
    p_parse.add_argument("--def", dest="def_file", required=True, help="Main K definition file (.k or .md)")
    p_parse.add_argument("--extra", action="append", default=[], help="Additional .k/.md files (repeatable)")
    p_parse.add_argument("--main-module", required=True, help="Main K module name")
    p_parse.add_argument("--syntax-module", default=None, help="Syntax module name (optional)")
    p_parse.add_argument("--pgm-file", default=None, help="Program file to parse")
    p_parse.add_argument("--pgm", default=None, help="Inline program text to parse")
    p_parse.add_argument("--backend", default="kore", choices=("kore", "haskell", "llvm"), help="Backend for kompile (default: kore)")
    p_parse.add_argument("--tool", default="kparse", choices=("kparse", "kast"), help="Parser tool (default: kparse)")
    p_parse.add_argument("--parse-module", default=None, help="Module passed via -m to kparse/kast")
    p_parse.add_argument("--sort", default=None, help="Start sort passed via -s to kparse/kast")
    p_parse.add_argument("--kompile-flag", action="append", default=[], help="Extra flag passed to kompile (repeatable)")

    p_batch = sub.add_parser("batch", parents=[common], help="Run a batch of cases from a TOML manifest")
    p_batch.add_argument("manifest", help="Path to MANIFEST.toml")
    p_batch.add_argument("--out", default=None, help="Write deterministic evidence ledger to file")
    p_batch.add_argument("--format", choices=("json", "toml"), default=None, help="Ledger output format (default: inferred from --out or json)")

    return ap


def make_config(args: argparse.Namespace) -> HarnessConfig:
    kompile_t = args.timeout if args.timeout is not None else args.kompile_timeout
    exec_t = args.timeout if args.timeout is not None else args.krun_timeout
    return HarnessConfig(
        k_bin=Path(args.k_bin),
        cache_dir=Path(args.cache_dir),
        lock_path=Path(args.lock_file),
        max_rss_mb=args.max_rss_mb,
        kompile_timeout_s=kompile_t,
        exec_timeout_s=exec_t,
        min_avail_gb=args.min_avail_gb,
        save_kore=args.save_kore,
        max_save_kore_mb=args.max_save_kore_mb,
        force=args.force,
    )


def main(argv: list[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    cfg = make_config(args)
    try:
        if args.subcommand == "run":
            return cmd_run(args, cfg)
        if args.subcommand == "parse":
            return cmd_parse(args, cfg)
        if args.subcommand == "batch":
            return cmd_batch(args, cfg)
        ap.error(f"Unknown subcommand: {args.subcommand}")
        return 2
    except MemWatermarkError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 75
    except (FileNotFoundError, ValueError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
