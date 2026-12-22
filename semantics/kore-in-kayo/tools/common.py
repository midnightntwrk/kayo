"""TOML loading, open-point enumeration and file output shared by the tools of this directory."""
import tomllib
from collections.abc import Iterator
from pathlib import Path

PROJECT = Path(__file__).resolve().parent.parent
KORE_ROOT = PROJECT.parent / "kore"
SPEC_ENTRY = PROJECT / "spec" / "kayo.toml"


def load_toml(path: Path) -> dict:
    return tomllib.loads(path.read_text(encoding="utf-8"))


def open_points(kore_root: Path) -> Iterator[tuple[dict, dict]]:
    """Yield each `[[parameter]]` of the open-point registry with the `entry.toml` it cites."""
    for p in load_toml(kore_root / "open-points.toml")["parameter"]:
        yield p, load_toml(kore_root / "texts" / p["entry"].removeprefix("kk:") / "entry.toml")


def quote_plain(text: str) -> str:
    """Quote metadata text that reads the same in a Kayo and a KORE string literal; refuse text that needs escaping."""
    if any(ord(ch) < 32 or ord(ch) > 126 or ch in '"\\' for ch in text):
        raise ValueError(f"{text!r} needs escaping")
    return f'"{text}"'


def write_if_changed(path: Path, data: bytes) -> bool:
    if path.exists() and path.read_bytes() == data:
        return False
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return True
