# `kayo-regex` — Portable Kayo Token-Regex Dialect Specification

Standalone Kayo specification for the closed portable token-regex dialect shared across:

- Rust `validate_portable_token_regex` / `normalize_portable_token_regex` (`crates/kayo-lang-core/src/lang/grammar_lr.rs`),
- Self-hosted Kayo's `re_parse` / `re_is_valid_token_regex` / `re_matches_exact` (`semantics/kayo-lang/spec/eval_base.kayo`), and
- Generated `CoreEval`, `Native`, and `Lean 4` backends.

## Dialect Contract
- ASCII-only `(?i)` case folding (preventing Unicode Kelvin-sign / long-s mismatches),
- ASCII `\d` / `\D` / `\w` / `\W` and exact Unicode `White_Space` `\s` / `\S`,
- Named groups `(?<name>...)` and `(?P<name>...)`, scoped/inline flags `(?i)` / `(?-i)` / `(?s)` / `(?-s)` / `(?u)`,
- Stacked quantifiers (`a**`, `a+*`, `a{2}{2}`), repeat cap `256`, cumulative quantifier-expansion budget `2048`, group/quantifier nesting cap `64`,
- Exact RFC-3629 UTF-8 negated character classes (`Utf8MbExcept` / `Utf8TailExcept`),
- Non-ASCII quit semantics for `\b` / `\B` matching `regex-automata`'s `.unicode_word_boundary(true)`,
- Fail-closed rejection of non-portable PCRE/Unicode features (`\p`, `[[:alpha:]]`, `\u`, `\x{`, `--`/`&&`/`~~`, nested `[`, `(?m)`/`(?x)`/`(?U)`/`(?-u)`, repeat `> 256`, cumulative quantifier-expansion budget `> 2048`, group/quantifier nesting `> 64`, empty pattern).

## Operational Resource Budgets & Scope
- The portable syntactic dialect and mathematical match semantics (`re_parse`, `re_matches_exact`) are shared identically between Rust `normalize_portable_token_regex`, `semantics/kayo-regex`, and `semantics/kayo-lang/spec/eval_base.kayo`.
- **Rust explicit DFA cap (`MAX_DFA_STATES = 4096`) + lazy hybrid-DFA fallback:** `check.rs` validates standalone `tokens` groups via `validate_portable_token_regex` and grammar token regexes via `validate_token_regex_hybrid` (so valid portable regexes whose explicit DFA exceeds `4096` states, such as `(?:a|b)*a(?:a|b){13}`, are accepted identically by Rust `check.rs`, `check.kayo`, and `CoreEval` using `regex_automata::hybrid::dfa::DFA` fallback). Explicit AOT `TokenDfa` backends (`Native`, `Lean`, and `Symbolic`, which embed flat explicit DFA tables) fail closed on grammars exceeding `4096` states.
- **`CoreEval` fuel envelope:** Under `CoreEval`'s default `100_000` call-fuel budget, ambiguous nested quantifiers whose Antimirov derivative sets grow large (such as `(?:a{1,15}){1,10}` on 150 `a`'s or `(?:a?){256}a{256}` on 256 `a`'s) can hit `call-fuel-exhausted`, whereas Native / Rust `TokenDfa` match in `O(n)` per input byte.
- Note that `semantics/kayo-lang`'s object-language splitter `obj_lex_loop` splits source text into candidate tokens before calling `re_matches_exact`; standalone `kayo-regex` specifies exact regex validity and exact token matching directly.

## Commands
```bash
kayo hillclimb semantics/kayo-regex
bash semantics/kayo-regex/lean/generate.sh && (cd semantics/kayo-regex/lean && lake build)
```

## Cross-Project Composition
`semantics/kayo-lang/spec/kayo.toml` depends directly on `kayo-regex = { path = "../../kayo-regex" }`:
- `semantics/kayo-lang/spec/check.kayo` imports `kayo_regex::regex::{re_is_valid_token_regex};`, and
- `semantics/kayo-lang/spec/eval_base.kayo` imports `kayo_regex::regex::{Re, re_compile, re_matches_compiled, re_matches_exact, re_longest_prefix_at};`.

The Lean package `semantics/kayo-regex/lean` holds the library `RegexSpec` in the namespace `KayoSpec.RegexSpec`.
`semantics/kayo-lang/lean` requires it through Lake and imports its modules, so both packages use the same Lean types.

`semantics/kayo-regex/` is the sole executable Kayo source of truth for the portable token-regex dialect.
