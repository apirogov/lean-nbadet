#!/usr/bin/env python3
"""Comment/string-aware audit for proof and computation bypasses.

The shipped Lean libraries must not contain actual `sorry`/`admit` tactics,
custom axioms, `native_decide`, heartbeat overrides, linter suppressions,
`partial`/`unsafe` shortcuts, or similar explicit kernel/compiler bypasses.
Mentions in comments and docstrings are allowed and are common in explanatory
prose.  This script tokenizes Lean source just enough to skip nested comments,
strings, raw strings, and character literals before checking code tokens.

A synthetic in-memory self-test verifies that comments/docstrings/strings do
not trigger while real forbidden code does.  It never creates Lean declarations
in the repository.
"""

from __future__ import annotations

import re
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Exact code tokens that are never allowed in the project.
FORBIDDEN_TOKENS = {
    "sorry": "proof hole `sorry`",
    "admit": "proof hole `admit`",
    "axiom": "custom `axiom` declaration",
    "constant": "custom `constant` declaration",
    "native_decide": "`native_decide` computation bypass",
    "maxHeartbeats": "`maxHeartbeats` override",
    "nolint": "linter suppression (`nolint`)",
    "partial": "`partial` definition shortcut",
    "unsafe": "`unsafe` declaration shortcut",
    "implemented_by": "`implemented_by` implementation override",
    "extern": "`extern` implementation override",
}

# These can appear as dotted names such as `Lean.ofReduceBool`.
FORBIDDEN_SEGMENTS = {
    "ofReduceBool": "`ofReduceBool` computation bypass",
    "trustCompiler": "`trustCompiler` computation bypass",
    "skipKernelTC": "kernel type-checker bypass",
    "unsafeCast": "`unsafeCast` shortcut",
}

CHAR_LITERAL_RE = re.compile(
    r"'(?:\\(?:[nrt\\'\"0]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})|[^'\\\n])'"
)


@dataclass
class Token:
    text: str
    line: int
    col: int


def tokenize(text: str) -> list[Token]:
    """Extract identifier-like tokens while skipping comments and literals."""
    tokens: list[Token] = []
    i = 0
    n = len(text)
    line = 1
    col = 1

    def advance_chunk(chunk: str) -> None:
        nonlocal line, col
        newlines = chunk.count("\n")
        if newlines:
            line += newlines
            col = len(chunk) - chunk.rfind("\n")
        else:
            col += len(chunk)

    def skip_block_comment(start: int) -> int:
        depth = 0
        j = start
        while j < n:
            if text.startswith("/-", j):
                depth += 1
                j += 2
            elif text.startswith("-/", j):
                depth -= 1
                j += 2
                if depth == 0:
                    return j
            else:
                j += 1
        return n

    def skip_string(start: int) -> int:
        j = start + 1
        while j < n:
            ch = text[j]
            if ch == "\\":
                j += 2
            elif ch == '"':
                return j + 1
            else:
                j += 1
        return n

    def skip_raw_string(start: int, hashes: int) -> int:
        j = start + 1
        closing = '"' + "#" * hashes
        while j < n:
            if text.startswith(closing, j):
                return j + len(closing)
            j += 1
        return n

    while i < n:
        c = text[i]

        if c.isspace():
            if c == "\n":
                line += 1
                col = 1
            else:
                col += 1
            i += 1
            continue

        if text.startswith("--", i):
            j = text.find("\n", i)
            if j == -1:
                break
            advance_chunk(text[i:j])
            i = j
            continue

        if text.startswith("/-", i):
            j = skip_block_comment(i)
            advance_chunk(text[i:j])
            i = j
            continue

        # Raw string literals: r"...", r#"..."#, etc.
        if c == "r":
            m = re.match(r'r(#*)?"', text[i:])
            if m:
                hashes = len(m.group(1) or "")
                j = skip_raw_string(i + 1 + hashes, hashes)
                advance_chunk(text[i:j])
                i = j
                continue

        if c == '"':
            j = skip_string(i)
            advance_chunk(text[i:j])
            i = j
            continue

        if c == "'":
            m = CHAR_LITERAL_RE.match(text, i)
            if m:
                j = m.end()
                advance_chunk(text[i:j])
                i = j
                continue

        if c == "«":
            # Escaped identifier: treat as a single opaque token.
            j = text.find("»", i + 1)
            j = n if j == -1 else j + 1
            tokens.append(Token(text[i:j], line, col))
            advance_chunk(text[i:j])
            i = j
            continue

        if c.isalpha() or c == "_":
            start = i
            start_line, start_col = line, col
            j = i + 1
            while j < n:
                ch = text[j]
                if ch.isalnum() or ch in "_'!?.":
                    j += 1
                else:
                    break
            word = text[start:j]
            tokens.append(Token(word, start_line, start_col))
            advance_chunk(text[start:j])
            i = j
            continue

        # Keep punctuation that matters for `set_option` lookahead.
        tokens.append(Token(c, line, col))
        col += 1
        i += 1

    return tokens


@dataclass
class Finding:
    line: int
    col: int
    message: str


def audit_text(text: str) -> list[Finding]:
    tokens = tokenize(text)
    findings: list[Finding] = []

    def add(tok: Token, message: str) -> None:
        findings.append(Finding(tok.line, tok.col, message))

    for idx, tok in enumerate(tokens):
        word = tok.text
        if word in FORBIDDEN_TOKENS:
            add(tok, FORBIDDEN_TOKENS[word])
            continue

        # Check dotted identifier components for dangerous names.
        segments = word.split(".")
        for segment in segments:
            if segment in FORBIDDEN_SEGMENTS:
                add(tok, FORBIDDEN_SEGMENTS[segment])
                break

        # `set_option linter... false` / `set_option weak.linter... false`.
        if word == "set_option":
            if idx + 2 < len(tokens):
                opt = tokens[idx + 1].text
                value = tokens[idx + 2].text
                if "linter" in opt and value in {"false", "0"}:
                    add(tokens[idx + 1], f"linter suppression (`set_option {opt} {value}`)")

    return findings


def self_test() -> None:
    allowed_comments = """
-- sorry admit axiom native_decide maxHeartbeats @[nolint] partial unsafe
/- block comment with nested /- sorry axiom native_decide -/ still comment -/
/-- Docstring mentioning `sorry`, `native_decide`, `maxHeartbeats`, and
    `set_option linter.style.haveILetI false`. -/
/-! Module doc mentioning `axiom` and `@[nolint]`. -/
def message := "sorry axiom native_decide @[nolint] implemented_by"
def rawMessage := r#"axiom "@[nolint]" native_decide"#
def charA := 'a'
def quoteChar := '"'
def h' := 1
noncomputable def harmlessChoice := Classical.choice
set_option autoImplicit true
set_option maxRecDepth 1000
attribute [local instance] Classical.propDecidable
@[expose] public section
"""
    if audit_text(allowed_comments):
        raise AssertionError(
            "self-test failed: comments/docstrings/strings/legitimate code triggered"
        )

    forbidden_snippets = [
        "theorem t : False := by sorry",
        "theorem t : False := by admit",
        "axiom bad : False",
        "constant bad : False",
        "theorem t : True := by native_decide",
        "set_option maxHeartbeats 400000 in theorem t : True := trivial",
        "set_option linter.style.haveILetI false in theorem t : True := trivial",
        "set_option weak.linter.mathlibStandardSet false in theorem t : True := trivial",
        "@[nolint docBlame] def x : Nat := 1",
        "attribute [nolint docBlame] someName",
        "partial def loop : Nat := loop",
        "unsafe def bad : Nat := 0",
        '@[implemented_by other] def fast : Nat := 0',
        '@[extern "fast"] def external : Nat := 0',
        "theorem t : True := Lean.ofReduceBool rfl",
        "set_option debug.skipKernelTC true in theorem t : True := trivial",
    ]
    for snippet in forbidden_snippets:
        if not audit_text(snippet):
            raise AssertionError(f"self-test failed: forbidden snippet not caught: {snippet!r}")

    # Verify that a comment cannot hide real code after it.
    mixed = "/- sorry -/ theorem t : False := by sorry"
    findings = audit_text(mixed)
    if len(findings) != 1 or findings[0].line != 1:
        raise AssertionError("self-test failed: mixed comment/code case")

    print("Workaround audit self-test OK.")


def lean_files() -> list[Path]:
    files: list[Path] = []
    for top in ("LeanNbadet", "LeanNbadetExec", "LeanNbadetTests"):
        files.extend(sorted((ROOT / top).rglob("*.lean")))
    files.extend(p for p in sorted(ROOT.glob("*.lean")))
    return files


def main() -> int:
    if "--self-test" in sys.argv[1:]:
        self_test()
        return 0

    self_test()

    files = lean_files()
    failures = 0
    for path in files:
        text = path.read_text(encoding="utf-8")
        for finding in audit_text(text):
            rel = path.relative_to(ROOT)
            print(
                f"{rel}:{finding.line}:{finding.col}: {finding.message}",
                file=sys.stderr,
            )
            failures += 1

    if failures:
        print(
            f"Workaround audit FAIL: {failures} finding(s) in {len(files)} Lean files.",
            file=sys.stderr,
        )
        return 1

    print(f"Workaround audit OK: {len(files)} Lean files, no forbidden code.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
