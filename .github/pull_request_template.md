## What this proves

State the exact result, at exact scope. Name every hypothesis in the signature.

## Scope check

- [ ] No `sorry`, `admit`, or custom axioms; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound` where checked.
- [ ] New modules wired into the root graph (`python3 scripts/wire_root.py`, import-graph check passes).
- [ ] Published counts resynced (`python3 scripts/sync_published_counts.py`), not hand-typed.
- [ ] Stub retired, if any: name it, and say how the proof fills the mathematics its doc comment names.
- [ ] Claims in README/docs match the proved scope exactly.

## Verification

Commands run and their results (root `lake build`, targeted builds, axiom checks):
