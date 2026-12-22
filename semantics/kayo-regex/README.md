# `kayo-regex` — Portable Kayo Token-Regex Dialect Specification

Standalone Kayo specification for the closed portable token-regex dialect shared across:

- Rust `validate_portable_token_regex` / `normalize_portable_token_regex` (`crates/kayo-lang-core/src/lang/grammar_lr.rs`),
- Self-hosted Kayo's `re_parse` / `re_is_valid_token_regex` / `re_matches_exact` (`semantics/kayo-lang/spec/eval_base.kayo`), and
- Generated `CoreEval`, `Native`, and `Lean 4` backends.

## Dialect Contract
- ASCII-only `(?i)` case folding (preventing Unicode Kelvin-sign / long-s mismatches),
- ASCII `\d` / `\D` / `\w` / `\W` and exact Unicode `White_Space` `\s` / `\S`,
- Named groups `(?<name>...)` and `(?P<name>...)`, scoped/inline flags `(?i)` / `(?-i)` / `(?s)` / `(?-s)` / `(?u)`,
- Stacked quantifiers (`a**`, `a+*`, `a{2}{2}`), repeat cap `256`, total expanded source-atom node cap `2048`, group/quantifier nesting cap `64`,
- Exact RFC-3629 UTF-8 negated character classes (`Utf8MbExcept` / `Utf8TailExcept`),
- Non-ASCII quit semantics for `\b` / `\B` matching `regex-automata`'s `.unicode_word_boundary(true)`,
- Fail-closed rejection of non-portable PCRE/Unicode features (`\p`, `[[:alpha:]]`, `\u`, `\x{`, `--`/`&&`/`~~`, nested `[`, `(?m)`/`(?x)`/`(?U)`/`(?-u)`, repeat `> 256`, total expanded source-atom nodes `> 2048`, group/quantifier nesting `> 64`, empty pattern).

## Operational Resource Budgets & Scope
- The portable syntactic dialect and exact match semantics (`re_parse`, `re_matches_exact`) are shared identically between Rust `normalize_portable_token_regex`, `semantics/kayo-regex`, and `semantics/kayo-lang/spec/eval_base.kayo`.
- Separately, when a `grammar` compiles token regexes into eager flat `[state * 256]` `TokenDfa` tables, Rust's `compile_token_dfa` enforces an operational `MAX_DFA_STATES = 4096` cap (rejecting exponential subset-construction patterns like `(?:a|b)*a(?:a|b){12}`), whereas the lazy Antimirov derivative engines in `kayo-regex` and `kayo-lang` do not pre-materialize a DFA table and are bounded by evaluation fuel.
- Note that `semantics/kayo-lang`'s object-language splitter `obj_lex_loop` splits source text into candidate tokens before calling `re_matches_exact`; standalone `kayo-regex` specifies exact regex validity and exact token matching directly.

## Commands
```bash
kayo hillclimb semantics/kayo-regex
bash semantics/kayo-regex/lean/generate.sh && (cd semantics/kayo-regex/lean && lake build)
```

## Pending Cross-Project Import Follow-Up
> **TODO (Cross-Project Imports):** Once cross-project `kayo.toml` package imports land, replace the inline `enum Re` + Antimirov matcher in `semantics/kayo-lang/spec/eval_base.kayo` with `import kayo_regex::{re_parse, re_matches_exact, re_is_valid_token_regex};` so `semantics/kayo-regex/` is the sole executable Kayo source of truth.
