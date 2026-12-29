/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Jarlskog invariant, explicit conjugates

Dynamics joint (Daniel, 2026-12-28). `J = Im(V11 V22 conj V12
conj V21)` with explicit conjugates: rephasing invariance under unit
phases, sign flip under conjugation (CP), vanishing for real entries.
The measured value is an input, not derived.
-/

noncomputable section

namespace GppJarlskog

/-- Quartic product whose imaginary part is `J`. -/
def quartic (v11 v22 v12 v21 : ℂ) : ℂ :=
  v11 * v22 * (starRingEnd ℂ v12) * (starRingEnd ℂ v21)

/-- Jarlskog invariant. -/
def jarlskog (v11 v22 v12 v21 : ℂ) : ℝ :=
  (quartic v11 v22 v12 v21).im

/-- **Rephasing invariance:** unit phases `u1 u2 w1 w2` with
`V_ij → u_i * conj w_j * V_ij` leave the quartic unchanged. -/
theorem rephasing_invariant {v11 v22 v12 v21 u1 u2 w1 w2 : ℂ}
    (hu1 : ‖u1‖ = 1) (hu2 : ‖u2‖ = 1) (hw1 : ‖w1‖ = 1)
    (hw2 : ‖w2‖ = 1) :
    quartic (u1 * (starRingEnd ℂ w1) * v11)
        (u2 * (starRingEnd ℂ w2) * v22)
        (u1 * (starRingEnd ℂ w2) * v12)
        (u2 * (starRingEnd ℂ w1) * v21) =
      quartic v11 v22 v12 v21 := by
  unfold quartic
  have hconj : ∀ z : ℂ, ‖z‖ = 1 →
      (starRingEnd ℂ z) * z = 1 := by
    intro z hz
    have h := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq, hz] at h
    simp at h
    rw [mul_comm]
    exact h
  simp only [map_mul, Complex.conj_conj]
  have e1 := hconj u1 hu1
  have e2 := hconj u2 hu2
  have e3 := hconj w1 hw1
  have e4 := hconj w2 hw2
  have hfactor :
      u1 * (starRingEnd ℂ w1) * v11 *
          (u2 * (starRingEnd ℂ w2) * v22) *
          ((starRingEnd ℂ u1) * w2 * (starRingEnd ℂ v12)) *
          ((starRingEnd ℂ u2) * w1 * (starRingEnd ℂ v21)) =
        ((starRingEnd ℂ u1) * u1) * ((starRingEnd ℂ u2) * u2) *
          ((starRingEnd ℂ w1) * w1) * ((starRingEnd ℂ w2) * w2) *
          (v11 * v22 * (starRingEnd ℂ v12) *
            (starRingEnd ℂ v21)) := by ring
  rw [hfactor, e1, e2, e3, e4]
  ring

/-- **CP sign flip:** conjugating all entries negates `J`. -/
theorem cp_sign (v11 v22 v12 v21 : ℂ) :
    jarlskog (starRingEnd ℂ v11) (starRingEnd ℂ v22)
        (starRingEnd ℂ v12) (starRingEnd ℂ v21) =
      -jarlskog v11 v22 v12 v21 := by
  unfold jarlskog quartic
  simp [map_mul, Complex.conj_conj, Complex.conj_im]
  ring

/-- **Real entries:** `J = 0` with explicit conjugates. -/
theorem real_zero (a b c d : ℝ) :
    jarlskog (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) = 0 := by
  unfold jarlskog quartic
  simp

end GppJarlskog

end

#print axioms GppJarlskog.rephasing_invariant
#print axioms GppJarlskog.cp_sign
#print axioms GppJarlskog.real_zero
