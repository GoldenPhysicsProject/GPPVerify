# API and documentation map

Where to read this library, from plain language to declaration level.

| Surface | Link | What it is |
|---|---|---|
| Site | https://lean.goldenphysics.org | Plain-language overview, live counts |
| Blueprint | https://lean.goldenphysics.org/blueprint/ | Technical blueprint: statements, dependencies, proof status |
| Source | [`GppVerify/`](../GppVerify/) | The Lean library; `GppVerify.lean` is the root graph every module is wired into |
| Flagship entry | [`RhOfSpectralIdentification.lean`](../GppVerify/RiemannHypothesis/RhOfSpectralIdentification.lean) | `riemannHypothesis_of_spectral_identification`, axiom audit in-file |
| Flagship entry | [`HalfFlipProposition.lean`](../GppVerify/StandardModel/HalfFlipProposition.lean) | The half-flip, axiom-audited in-file |
| Open work | README stub ledger; issues #903-#906 | The 30 named `open_...` stubs, grouped by area |
| Tate layer | [`TATE-GUIDE.md`](TATE-GUIDE.md) | Every file of the local and global Tate theory, pinned to a commit |
| Dated notes | [`docs/README.md`](README.md) | Audits, syntheses, and attack notes by date; history and evidence |
| Mathlib | https://leanprover-community.github.io/mathlib4_docs/ | Upstream API documentation for the pinned Mathlib |
| Lean | https://lean-lang.org/documentation/ | Language and toolchain documentation |

## Checking a declaration yourself

```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
python3 scripts/sync_published_counts.py --check
```

In an editor, `#print axioms <theorem_name>` shows the axioms a declaration
depends on; in this tree the answer is only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). A Codespaces/devcontainer
playground is configured in [`.devcontainer/`](../.devcontainer/devcontainer.json):
it installs elan, fetches the Mathlib cache, and opens with the Lean extension.
