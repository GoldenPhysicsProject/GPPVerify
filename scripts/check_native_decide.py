#!/usr/bin/env python3
"""Fail the build if any Lean source in `GppVerify/` uses `native_decide` or `ofReduceBool`.

`native_decide` closes a goal by compiling a decision procedure and running it, and the
resulting proof depends on `Lean.ofReduceBool`: an axiom outside the standard three
(`propext`, `Classical.choice`, `Quot.sound`) that trusts the compiler. The tree had 98 such
uses until 2026-12-01; PRs #737 and #742–#745 replaced every one with `decide +kernel`
(kernel evaluation, no extra axiom), and the root-build log now prints the axioms of each
converted theorem. This gate keeps that state: a decision procedure that the kernel can
evaluate is checked by `decide +kernel`, and anything the kernel cannot evaluate is proved
some other way.

## What it checks

Source-level, so no build cache can hide it (the lesson `check_sorries.py` records): strip
comments and string literals with the same `strip_comments` helper, then look for the tokens
`native_decide`, `ofReduceBool` and `trustCompiler` as whole identifiers. A comment that
discusses the history is not a use and is not flagged.

It does not replace the axiom audit in `build.yml`, which reads the compiled environment
(`Lean.ofReduceBool` reached through a lemma from another package, for instance); the two
cover different routes.
"""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_stub_naming import strip_comments  # noqa: E402

TOKEN = re.compile(r"(?<![A-Za-z0-9_'])(?:native_decide|(?:[A-Za-z0-9_.]*\.)?ofReduceBool|(?:[A-Za-z0-9_.]*\.)?trustCompiler)(?![A-Za-z0-9_'])")
STRING = re.compile(r'"(?:[^"\\]|\\.)*"')


def scan(root: Path, repo: Path) -> list[str]:
    hits: list[str] = []
    for path in sorted(root.rglob("*.lean")):
        src = strip_comments(path.read_text())
        src = STRING.sub(lambda m: " " * len(m.group(0)), src)
        for lineno, line in enumerate(src.splitlines(), start=1):
            if TOKEN.search(line):
                hits.append(f"{path.relative_to(repo)}:{lineno}: {line.strip()[:100]}")
    return hits


def main() -> int:
    repo = Path(__file__).resolve().parent.parent
    hits = scan(repo / "GppVerify", repo)
    if hits:
        print(f"::error::{len(hits)} use(s) of `native_decide` / `ofReduceBool` in GppVerify/.")
        print("Use `decide +kernel` (no extra axiom), `simp`/`norm_num`, or a structural proof.")
        for h in hits:
            print(f"  {h}")
        return 1
    print("No `native_decide` / `ofReduceBool` tokens in GppVerify/ (source-level check, cache-independent).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
