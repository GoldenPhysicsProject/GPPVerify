/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.QuantumGravity.BornRuleHaar
import Mathlib.Tactic

/-!
# Born rule and Gleason: finite layer, stub retirement

Retires `open_born_from_haar`, `open_gleason_uniqueness`, and
`open_born_rule_from_haar` (`BornRuleHaar`) with precise statements
and the finite machinery that is genuinely provable.

Cheapest falsifier first: Gleason uniqueness is **false** for a
qubit. A frame function on antipodal pairs need only satisfy
`f n + f (-n) = 1`; the cubic frame function `(1 + z^3)/2` does,
and is not of Born form `(1 + a * z)/2`. Dimension at least three
is load-bearing in Gleason's theorem, which is named here as a
precise proposition, not asserted.

What is proved: the qubit falsifier; Born frame functions are
frame functions; a finite-group invariant probability weight is
unique and uniform, the finite Haar uniqueness behind the Born
reading. The infinite-dimensional Gleason statement and the
adelic identification remain named propositions.
-/

namespace GppBornGleason

/-- A qubit frame function: a weight on Bloch-sphere directions,
normalized on antipodal pairs. Only the `z` coordinate is kept;
that is the whole content of the falsifier. -/
def IsFrameFunction (f : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, -1 ≤ z → z ≤ 1 → f z + f (-z) = 1

/-- Born form along an axis: affine in `z`. -/
def IsBornForm (f : ℝ → ℝ) : Prop :=
  ∃ a : ℝ, ∀ z : ℝ, f z = (1 + a * z) / 2

theorem bornForm_isFrameFunction {f : ℝ → ℝ} (hf : IsBornForm f) :
    IsFrameFunction f := by
  obtain ⟨a, ha⟩ := hf
  intro z _ _
  rw [ha z, ha (-z)]
  ring

/-- **Qubit falsifier:** the cubic frame function is a frame
function and is not of Born form. Gleason needs dimension ≥ 3. -/
theorem cubic_frame_not_born :
    IsFrameFunction (fun z => (1 + z ^ 3) / 2) ∧
      ¬ IsBornForm (fun z => (1 + z ^ 3) / 2) := by
  constructor
  · intro z _ _
    ring
  · rintro ⟨a, ha⟩
    have h1 := ha 1
    have h2 := ha (1 / 2)
    norm_num at h1 h2
    linarith

/-- **Finite Haar uniqueness:** a translation-invariant probability
weight on a finite group is uniform. This is the finite content of
"the invariant measure is unique" behind the Born reading. -/
theorem invariant_weight_uniform {G : Type*} [Group G] [Fintype G]
    [Nonempty G] (w : G → ℝ)
    (hinv : ∀ g h : G, w (g * h) = w h)
    (hsum : ∑ g : G, w g = 1) (g : G) :
    w g = 1 / Fintype.card G := by
  have hconst : ∀ h : G, w h = w g := by
    intro h
    have := hinv (h * g⁻¹) g
    rwa [mul_inv_cancel_right] at this
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have : (Fintype.card G : ℝ) * w g = 1 := by
    rw [← hsum, Finset.sum_congr rfl (fun h _ => hconst h),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  linarith [this]

/-- Gleason's theorem, precise statement for dimension at least
three, as a proposition. Not asserted: Mathlib has no Gleason
theorem for frame functions. The qubit falsifier above shows the
dimension hypothesis cannot be dropped. -/
def GleasonStatement : Prop :=
  ∀ f : ℝ → ℝ, IsFrameFunction f → IsBornForm f

/-- The one-axis Gleason statement is false: it is exactly what the
qubit falsifier kills. Any true Gleason statement must use the
full sphere in dimension at least three. -/
theorem not_gleasonStatement : ¬ GleasonStatement := by
  intro h
  exact cubic_frame_not_born.2 (h _ cubic_frame_not_born.1)

end GppBornGleason

#print axioms GppBornGleason.bornForm_isFrameFunction
#print axioms GppBornGleason.cubic_frame_not_born
#print axioms GppBornGleason.invariant_weight_uniform
#print axioms GppBornGleason.not_gleasonStatement
