#!/usr/bin/env python3
"""Whitelist gate for the axiom audit output.

Usage: python3 scripts/check_axiom_whitelist.py /tmp/axioms.log

`scripts/check_axioms.lean` prints `#print axioms` for the flagship sample.
Grepping that output for `sorryAx` alone lets any other nonstandard axiom
through (`Lean.ofReduceBool` from `native_decide`, or a future custom axiom).
This gate parses every `depends on axioms: [...]` block (which may wrap
across lines) and fails unless every axiom named is one of the standard
three: propext, Classical.choice, Quot.sound. Declarations reporting
"does not depend on any axioms" pass. A log with no audit output at all
fails, so an empty or truncated run cannot pass silently.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    text = Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace")
    blocks = re.findall(r"depends on axioms:\s*\[(.*?)\]", text, re.DOTALL)
    clean = text.count("does not depend on any axioms")
    if not blocks and clean == 0:
        print("::error::Axiom audit produced no #print axioms output.")
        return 1
    offenders: dict[str, int] = {}
    for block in blocks:
        for name in block.split(","):
            name = name.strip()
            if name and name not in ALLOWED:
                offenders[name] = offenders.get(name, 0) + 1
    if offenders:
        for name, count in sorted(offenders.items()):
            print(f"::error::Nonstandard axiom in audit sample: {name} ({count} declaration(s))")
        return 1
    print(
        f"OK — axiom whitelist: {len(blocks)} declarations depend only on "
        f"{{propext, Classical.choice, Quot.sound}}, {clean} depend on no axioms."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
