# Contributing to GPPVerify

Contributions, corrections, and independent audits are welcome. The library claims exactly what is proved, at exact scope: hypotheses are named in theorem signatures, conjectures are labelled as conjectures, and open work is named in the stub ledger in the README.

## Before you start

- For a small correction, open a pull request directly.
- For a new module or a stub retirement, open an issue first naming the exact statement you intend to prove and where it sits in the tree. This avoids duplicated work in a large library.
- The 52 named `open_...` stubs in the README are the current work queue. A stub is retired by proving the mathematics its doc comment names, not by restating it.

## Standards

- No `sorry`, no `admit`, no custom axioms. The only axioms in the tree are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).
- State results at exact scope. If a theorem needs a hypothesis, the hypothesis goes in the signature.
- New modules are wired into the root graph (`python3 scripts/wire_root.py`) and pass `python3 scripts/check_import_graph.py`.
- Published counts are recomputed, never hand-typed: `python3 scripts/sync_published_counts.py`.

## Checking your work

```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
python3 scripts/sync_published_counts.py --check
```

Every merge to `main` is gated on the full root `lake build` in CI. A module that builds alone is not yet a tree that builds.

## Reporting a problem

If a statement looks wrong, vacuous, weaker than its name, or stronger than its proof, open an issue with the file, the declaration name, and the exact scope you believe is correct. Scope corrections are first-class contributions here.
