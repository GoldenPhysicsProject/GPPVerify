/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.StandardModel.WWIFOperatorCarrier
import Mathlib.Tactic

/-!
# Which Way Is Forward: the three-label CPT flip

WWIF v32 label backing (Daniel, 2026-12-12), in Daniel's names throughout:
the three labels are `(q, t, h)` with `q = C`, `h = P`, and little `t` is the `t` in CPT (big `T` is thermodynamic reversal, a different operation), and the
presented charge is `χ = q t`. The label carrier and single flips are those
of `WWIFOperatorCarrier`; this module states the four label theorems of the
v32 text on that carrier:

1. `cpt_three_label_flip` — the CPT flip `(q, t, h) ↦ (-q, -t, -h)`: `χ`
   invariant, `h` flips, and the antiparticle is reached by a single flip,
   `C` alone or `T` alone, each reversing `χ`.
2. `cp_is_nothing` — the `CP` composite `flipQ ∘ flipH` sends
   `(χ, h) ↦ (-χ, -h)`, and every observable factoring through `(χ, h)`
   sees exactly that and nothing more: there is no `CP` observable beyond
   the pair `(χ, h)`.
3. `horizon_t_flip` — at the horizon the `t` flip alone acts: `χ` reverses,
   `h` is fixed; a left-handed electron and its `t`-flipped partner form a
   self-dual pair with opposite `χ` and the same `h`, and the pair's signed
   `χ` bookkeeping sums to zero (the label part of the two-photon
   bookkeeping; the dynamics is hypothesis, not label algebra).
4. `zitter_h_alternation` — the `h` label alternates under the fold:
   one fold step flips `h`, two return it, so `h` alternation is the
   observable carried by fold overlap.
-/

namespace GppWWIFNewCPT

open GppWWIFCarrier

/-- The CPT flip on labels: flip `q`, flip `t`, flip `h`. -/
def cptFlip (l : Lab) : Lab := flipQ (flipT (flipH l))

/-- The CP composite on labels: flip `q`, flip `h`. -/
def cpFlip (l : Lab) : Lab := flipQ (flipH l)

/-- Signed value of a label: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- **1. The three-label CPT flip.** `(q, t, h) ↦ (-q, -t, -h)`, `χ = q t`
invariant, `h` flips. The antiparticle is a single flip away: `C` alone
(`flipQ`) reverses `χ`, and `T` alone (`flipT`) reverses `χ`. -/
theorem cpt_three_label_flip (l : Lab) :
    cptFlip l = (!l.1, !l.2.1, !l.2.2) ∧
    chi (cptFlip l) = chi l ∧
    (cptFlip l).2.2 = !l.2.2 ∧
    chi (flipQ l) = !chi l ∧
    chi (flipT l) = !chi l := by
  revert l; decide

/-- **2. CP is nothing beyond `(χ, h)`.** The composite `flipQ ∘ flipH`
sends `(χ, h) ↦ (-χ, -h)`, and any observable factoring through the pair
`(χ, h)` transforms by exactly that pair flip: no `CP` observable exists
beyond `(χ, h)`. -/
theorem cp_is_nothing (l : Lab) :
    chi (cpFlip l) = !chi l ∧ (cpFlip l).2.2 = !l.2.2 ∧
    ∀ (F : Lab → ℂ) (G : Bool × Bool → ℂ),
      (∀ m : Lab, F m = G (chi m, m.2.2)) →
      F (cpFlip l) = G (!chi l, !l.2.2) := by
  refine ⟨by revert l; decide, by revert l; decide, ?_⟩
  intro F G hF
  rw [hF (cpFlip l)]
  congr 1
  exact by revert l; decide

/-- **3. The horizon `t` flip.** `flipT` alone: `χ` reverses, `h` fixed.
A left-handed electron (`h = false`) and its `t`-flipped partner are a
self-dual pair — same `h`, opposite `χ` — and the pair's signed `χ`
bookkeeping sums to zero. -/
theorem horizon_t_flip (l : Lab) :
    chi (flipT l) = !chi l ∧ (flipT l).2.2 = l.2.2 ∧
    sgn (chi l) + sgn (chi (flipT l)) = 0 ∧
    (l.2.2 = false → (flipT l).2.2 = false ∧ chi (flipT l) = !chi l) := by
  revert l; decide

/-- **4. Zitter `h` alternation.** One fold step (`flipH`) flips `h` and
leaves `χ` unchanged; two steps return `h`. The alternation of `h` is the
label observable the fold overlap carries. -/
theorem zitter_h_alternation (l : Lab) :
    (flipH l).2.2 = !l.2.2 ∧ chi (flipH l) = chi l ∧
    (flipH (flipH l)).2.2 = l.2.2 ∧
    sgn (flipH l).2.2 = -sgn l.2.2 := by
  revert l; decide

/-- The label flip of this module is the label map of Daniel's CPT operator
in `WWIFOperatorCarrier`, so the operator packaging there
(`GppWWIFCarrier.daniel_cpt_operator`) is the operator form of
`cpt_three_label_flip`: antilinear, antiunitary, `χ` invariant, parity the
visible residue, separated from Wigner's `T` and from the historical `Θ`. -/
theorem cptFlip_eq_cptLabel (l : Lab) : cptFlip l = GppWWIFCarrier.cptLabel l := by
  revert l; decide

end GppWWIFNewCPT

#print axioms GppWWIFNewCPT.cpt_three_label_flip
#print axioms GppWWIFNewCPT.cp_is_nothing
#print axioms GppWWIFNewCPT.horizon_t_flip
#print axioms GppWWIFNewCPT.zitter_h_alternation
#print axioms GppWWIFNewCPT.cptFlip_eq_cptLabel
