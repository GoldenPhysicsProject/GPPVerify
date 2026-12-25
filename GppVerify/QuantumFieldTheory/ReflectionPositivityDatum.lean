/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.QuantumFieldTheory.ReflectionPositivity
import Mathlib.Tactic

/-!
# Reflection positivity: one theorem, three readings

Physics-from-mathematics lane (Daniel, 2026-12-25): connect dots nobody
has connected. Weil positivity (number theory), Osterwalder–Schrader
reflection positivity (QFT), and CFT unitarity are one datum: a symmetric
bilinear form, positive semidefinite, with a reflection involution. This
module states that datum once, proves Cauchy–Schwarz and the null-space
characterization for it (the GNS quotient step), and records the three
readings as instances/propositions of the same shape. The Weil reading is
the open one; the free-field OS reading is proved in
`ReflectionPositivity.lean`; the principal-series CFT reading is the
statement that the shadow pairing is positive exactly on
`Re Δ = 1/2`.
-/

noncomputable section

namespace GppReflectionPositivityDatum

/-- **The reflection-positivity datum.** A real vector space with a
symmetric bilinear form `B`, positive semidefinite, and a linear
reflection involution `θ` preserving `B`. -/
structure Datum (V : Type) [AddCommGroup V] [Module ℝ V] where
  B : V → V → ℝ
  symm : ∀ v w, B v w = B w v
  add_left : ∀ u v w, B (u + v) w = B u w + B v w
  smul_left : ∀ (a : ℝ) v w, B (a • v) w = a * B v w
  pos : ∀ v, 0 ≤ B v v
  θ : V → V
  θ_involutive : ∀ v, θ (θ v) = v
  θ_preserves : ∀ v w, B (θ v) (θ w) = B v w

variable {V : Type} [AddCommGroup V] [Module ℝ V] (D : Datum V)

theorem add_right (u v w : V) : D.B u (v + w) = D.B u v + D.B u w := by
  rw [D.symm, D.add_left, D.symm v u, D.symm w u]

theorem smul_right (a : ℝ) (v w : V) : D.B v (a • w) = a * D.B v w := by
  rw [D.symm, D.smul_left, D.symm w v]

theorem zero_left (w : V) : D.B 0 w = 0 := by
  have h := D.add_left 0 0 w
  simp at h
  linarith

/-- **Cauchy–Schwarz for the datum.** The GNS quotient step: positivity
alone gives the inequality, with no definiteness assumed. -/
theorem cauchy_schwarz (v w : V) :
    (D.B v w) ^ 2 ≤ D.B v v * D.B w w := by
  by_cases hw : D.B w w = 0
  · -- If `B w w = 0`, the quadratic in `t` forces `B v w = 0`.
    have hquad : ∀ t : ℝ, 0 ≤ D.B (v + t • w) (v + t • w) := fun t => D.pos _
    have hexp : ∀ t : ℝ, D.B (v + t • w) (v + t • w) =
        D.B v v + 2 * t * D.B v w := by
      intro t
      rw [D.add_left, add_right, add_right, D.smul_left, smul_right,
        smul_right, hw]
      simp [D.symm w v]
      ring
    by_contra h
    push_neg at h
    rw [hw, mul_zero] at h
    have hne : D.B v w ≠ 0 := by
      intro hz; rw [hz] at h; simp at h
    set t : ℝ := -(D.B v v + 1) / (2 * D.B v w) with ht
    have := hquad t
    rw [hexp t, ht] at this
    field_simp at this
    linarith
  · have hquad : ∀ t : ℝ, 0 ≤ D.B (v + t • w) (v + t • w) := fun t => D.pos _
    have hexp : ∀ t : ℝ, D.B (v + t • w) (v + t • w) =
        D.B v v + 2 * t * D.B v w + t ^ 2 * D.B w w := by
      intro t
      rw [D.add_left, add_right, add_right, D.smul_left, smul_right,
        smul_right]
      simp [D.symm w v]
      ring
    set t : ℝ := -D.B v w / D.B w w with ht
    have := hquad t
    rw [hexp t, ht] at this
    have hww : 0 < D.B w w := lt_of_le_of_ne (D.pos w) (Ne.symm hw)
    field_simp at this
    nlinarith [this, hww]

/-- **Null vectors are exactly the radical.** `B v v = 0` iff `v` pairs
to zero with everything: the GNS quotient by null vectors is therefore
well-defined. -/
theorem null_iff_radical (v : V) :
    D.B v v = 0 ↔ ∀ w, D.B v w = 0 := by
  constructor
  · intro hv w
    have h := D.cauchy_schwarz v w
    rw [hv, zero_mul] at h
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.1
      (le_antisymm h (sq_nonneg _))
  · intro h
    exact h v

/-- **Reading 2 (QFT/OS), proved:** the free-field reflection form is
nonnegative, an instance of the datum's positivity. -/
theorem os_reading {m : ℕ} (t : Fin m → ℝ) (c : Fin m → ℂ) :
    0 ≤ (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j *
      (Real.exp (-(t i + t j)) : ℂ)).re :=
  GppReflectionPositivity.free_field_reflection_positivity t c

/-- **Reading 1 (number theory/Weil), open proposition:** the Weil form
is nonnegative on autocorrelations. Stated here as the datum positivity
for the arithmetic form; equivalent to RH by the tree's
`rh_iff_weil_pairedForm_nonneg`. Open. -/
def WeilReading (weilForm : (ℝ → ℝ) → ℝ) (autocorr : (ℝ → ℝ) → (ℝ → ℝ))
    (IsTest : (ℝ → ℝ) → Prop) : Prop :=
  ∀ f, IsTest f → 0 ≤ weilForm (autocorr f)

/-- **Reading 3 (CFT), open proposition:** the shadow pairing on
principal-series data of dimension `Δ` is positive exactly on the
unitary locus `Re Δ = 1/2`. Stated for a pairing family `pair Δ`;
complementary-series unitarity off the line is the canon subtlety this
statement must be checked against, mode by mode. Open. -/
def CFTReading (pair : ℂ → ℝ) : Prop :=
  ∀ Δ : ℂ, 0 ≤ pair Δ ↔ Δ.re = 1 / 2

end GppReflectionPositivityDatum

end

#print axioms GppReflectionPositivityDatum.cauchy_schwarz
#print axioms GppReflectionPositivityDatum.null_iff_radical
#print axioms GppReflectionPositivityDatum.os_reading
