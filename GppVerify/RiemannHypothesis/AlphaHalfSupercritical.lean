/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.AlphaHalfShift
import Mathlib.Analysis.PSeries

/-!
# The `α = 1/2` threshold, layer 3: the supercritical case `α > 1/2`

For `α > 1/2` and every `h ∈ L²(ℝ)` there is a bounded operator `W_h : ℓ²(ℕ₊) → L²(ℝ)` with
`W_h e_n = n^{-α} τ_{log n} h` that intertwines `C_p` with `T_{p,α}` at every prime `p`, and it is
Hilbert–Schmidt: `∑_n ‖W_h e_n‖² = ‖h‖² ∑_n n^{-2α} < ∞`.

`W_h` is built as the adjoint of the analysis operator `x ↦ (⟪v_n, x⟫)_n` of the family
`v_n = n^{-α} τ_{log n} h`, which is bounded because `∑ ‖v_n‖² < ∞` (Bessel bound with
`C = ∑ ‖v_n‖²`).
-/

noncomputable section

namespace GppAlphaHalfSupercritical

open MeasureTheory GppPhiG1Operator GppPhiG1Intertwine GppAlphaHalfShift

section Bessel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A family `v : ℕ+ → E` with Bessel constant `C`: `∑_{n∈S} |⟪v_n, x⟫|² ≤ C ‖x‖²`. -/
def Bessel (v : ℕ+ → E) (C : ℝ) : Prop :=
  ∀ (S : Finset ℕ+) (x : E), ∑ n ∈ S, ‖inner ℂ (v n) x‖ ^ 2 ≤ C * ‖x‖ ^ 2

theorem memℓp_analysis {v : ℕ+ → E} {C : ℝ} (hv : Bessel v C) (x : E) :
    Memℓp (fun n : ℕ+ => inner ℂ (v n) x) 2 := by
  refine memℓp_gen' (C := C * ‖x‖ ^ 2) fun S => ?_
  simpa using hv S x

/-- The analysis vector `(⟪v_n, x⟫)_n ∈ ℓ²`. -/
def analysisFn {v : ℕ+ → E} {C : ℝ} (hv : Bessel v C) (x : E) : L2seq :=
  ⟨fun n : ℕ+ => inner ℂ (v n) x, memℓp_analysis hv x⟩

theorem norm_analysisFn_le {v : ℕ+ → E} {C : ℝ} (hv : Bessel v C) (hC : 0 ≤ C) (x : E) :
    ‖analysisFn hv x‖ ≤ Real.sqrt C * ‖x‖ := by
  have hsq : ‖analysisFn hv x‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
    have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (analysisFn hv x)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    rw [this]
    refine Real.tsum_le_of_sum_le (fun n => sq_nonneg _) ?_
    intro S
    simpa [analysisFn] using hv S x
  have h0 : 0 ≤ Real.sqrt C * ‖x‖ := by positivity
  refine abs_le_of_sq_le_sq' ?_ h0 |>.2
  rw [mul_pow, Real.sq_sqrt hC]
  exact hsq

/-- The analysis operator of a Bessel family. -/
def analysis {v : ℕ+ → E} {C : ℝ} (hv : Bessel v C) (hC : 0 ≤ C) : E →L[ℂ] L2seq :=
  LinearMap.mkContinuous
    { toFun := analysisFn hv
      map_add' := fun x y => by
        ext n
        exact inner_add_right (v n) x y
      map_smul' := fun c x => by
        ext n
        simp [analysisFn, inner_smul_right] }
    (Real.sqrt C) (norm_analysisFn_le hv hC)

/-- The synthesis operator `ℓ² → E`, `e_n ↦ v_n`, of a Bessel family. -/
def synthesis [CompleteSpace E] {v : ℕ+ → E} {C : ℝ} (hv : Bessel v C) (hC : 0 ≤ C) : L2seq →L[ℂ] E :=
  ContinuousLinearMap.adjoint (analysis hv hC)

theorem synthesis_e [CompleteSpace E] {v : ℕ+ → E} {C : ℝ} (hv : Bessel v C) (hC : 0 ≤ C) (n : ℕ+) :
    synthesis hv hC (e n) = v n := by
  apply ext_inner_right ℂ
  intro x
  rw [synthesis, ContinuousLinearMap.adjoint_inner_left]
  unfold e
  rw [lp.inner_single_left]
  simp [analysis, analysisFn]

end Bessel

/-- The orbit vector `v_n = n^{-α} τ_{log n} h`. -/
def orbitVec (α : ℝ) (h : L2R) (n : ℕ+) : L2R :=
  ((((n : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) • shift (Real.log ((n : ℕ) : ℝ)) h

theorem norm_sq_orbitVec (α : ℝ) (h : L2R) (n : ℕ+) :
    ‖orbitVec α h n‖ ^ 2 = ‖h‖ ^ 2 * ((n : ℕ) : ℝ) ^ (-2 * α) := by
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := posR' n
  unfold orbitVec
  rw [norm_smul, norm_shift, mul_pow, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg hn.le _), ← Real.rpow_natCast, ← Real.rpow_mul hn.le]
  rw [mul_comm]
  congr 2
  push_cast
  ring

theorem orbitVec_one (α : ℝ) (h : L2R) : orbitVec α h 1 = h := by
  simp [orbitVec, shift_zero]

/-- The orbit vectors intertwine `C_p` with `T_{p,α}`: `v_{pm} = T_{p,α} v_m`. -/
theorem orbitVec_mul (α : ℝ) (h : L2R) (p m : ℕ+) :
    orbitVec α h (p * m) = spread α p (orbitVec α h m) := by
  have hp := posR' p
  have hm := posR' m
  have hpm : (((p * m : ℕ+) : ℕ) : ℝ) = ((p : ℕ) : ℝ) * ((m : ℕ) : ℝ) := by
    rw [PNat.mul_coe]; push_cast; ring
  unfold orbitVec
  rw [spread_apply, map_smul, smul_smul, hpm, Real.mul_rpow hp.le hm.le,
    Real.log_mul hp.ne' hm.ne', ← shift_shift]
  push_cast
  rw [mul_comm]

theorem summable_pow_pnat {α : ℝ} (hα : 1 / 2 < α) :
    Summable fun n : ℕ+ => ((n : ℕ) : ℝ) ^ (-2 * α) := by
  have hs : Summable fun n : ℕ => ((n : ℕ) : ℝ) ^ (-2 * α) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact hs.comp_injective PNat.coe_injective

theorem bessel_orbitVec {α : ℝ} (hα : 1 / 2 < α) (h : L2R) :
    Bessel (orbitVec α h) (‖h‖ ^ 2 * ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-2 * α)) := by
  intro S x
  have hsum := summable_pow_pnat hα
  calc ∑ n ∈ S, ‖inner ℂ (orbitVec α h n) x‖ ^ 2
      ≤ ∑ n ∈ S, ‖h‖ ^ 2 * ((n : ℕ) : ℝ) ^ (-2 * α) * ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← norm_sq_orbitVec]
        have := norm_inner_le_norm (𝕜 := ℂ) (orbitVec α h n) x
        calc ‖inner ℂ (orbitVec α h n) x‖ ^ 2 ≤ (‖orbitVec α h n‖ * ‖x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) this 2
          _ = _ := by ring
    _ = ‖h‖ ^ 2 * (∑ n ∈ S, ((n : ℕ) : ℝ) ^ (-2 * α)) * ‖x‖ ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ‖h‖ ^ 2 * (∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-2 * α)) * ‖x‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        exact hsum.sum_le_tsum S fun n _ => Real.rpow_nonneg (posR' n).le _

/-- **Supercritical Hilbert–Schmidt intertwiner.** For `α > 1/2` and every `h ∈ L²(ℝ)` there is a
bounded `W` with `W e_1 = h`, `W e_n = n^{-α} τ_{log n} h`, intertwining at every prime, and
`∑_n ‖W e_n‖² = ‖h‖² ∑_n n^{-2α} < ∞` (the Hilbert–Schmidt condition on the orthonormal basis). -/
theorem supercritical_exists {α : ℝ} (hα : 1 / 2 < α) (h : L2R) :
    ∃ W : L2seq →L[ℂ] L2R, IsIntertwiner α W ∧ W (e 1) = h ∧
      (∀ n : ℕ+, W (e n) = orbitVec α h n) ∧
      HasSum (fun n : ℕ+ => ‖W (e n)‖ ^ 2)
        (‖h‖ ^ 2 * ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-2 * α)) := by
  have hC : 0 ≤ ‖h‖ ^ 2 * ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-2 * α) :=
    mul_nonneg (by positivity) (tsum_nonneg fun n => Real.rpow_nonneg (posR' n).le _)
  set W := synthesis (bessel_orbitVec hα h) hC with hW
  have hWe : ∀ n : ℕ+, W (e n) = orbitVec α h n := synthesis_e _ _
  refine ⟨W, ?_, ?_, hWe, ?_⟩
  · intro p _
    refine ext_e fun m => ?_
    simp only [ContinuousLinearMap.comp_apply, C_e, hWe]
    exact orbitVec_mul α h p m
  · rw [hWe, orbitVec_one]
  · have := (summable_pow_pnat hα).hasSum.mul_left (‖h‖ ^ 2)
    have hfun : (fun n : ℕ+ => ‖W (e n)‖ ^ 2) =
        fun n : ℕ+ => ‖h‖ ^ 2 * ((n : ℕ) : ℝ) ^ (-2 * α) := by
      funext n
      rw [hWe, norm_sq_orbitVec]
    rw [hfun]
    exact this

end GppAlphaHalfSupercritical
