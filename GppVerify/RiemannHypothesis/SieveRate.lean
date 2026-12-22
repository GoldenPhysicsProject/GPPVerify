/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.MertensProduct
import GppVerify.RiemannHypothesis.PhiG1SieveSummary
import GppVerify.RiemannHypothesis.AlphaHalfLogMap

/-!
# The theta-kernel Euler sieve: a rate, and the conjugation to `L²(ℝ)`

On `H = L²((0,∞))` the sieve remainder satisfies
`‖K_N − |g₁⟩⟨g₁|‖ ≤ (φ(P_B)/P_B) · C` for `B ≤ N`, `P_B ≤ N`, with `C = Γ(1/4)²/(4√π)`
(`norm_Ksieve_sub_vac_le`) and `φ(P_B)/P_B = ∏_{p ≤ B}(1 − 1/p)`. With
`∏_{p ≤ B}(1 − 1/p) ≤ 1/log(B + 1)` (`GppMertensProduct.prod_le_inv_log`):

* `rate_B`: `‖K_N − |g₁⟩⟨g₁|‖ ≤ C / log (B + 1)` for `1 ≤ B ≤ N`, `P_B ≤ N`;
* `rate_N`: for `N ≥ 4`, `‖K_N − |g₁⟩⟨g₁|‖ ≤ C / log (⌊log₄ N⌋ + 1)` (using `P_B ≤ 4^B`);
* `rate_loglog`: for `N ≥ 5`, `‖K_N − |g₁⟩⟨g₁|‖ ≤ C / log (log N / log 4)`, i.e. `O(1/log log N)`.

These are upper bounds only.

The logarithmic isometry `V : H → L²(ℝ)`, `(Vf)(u) = e^{u/2} f(e^u)`, conjugates any operator `A` on
`H` to `V A V^*` on `L²(ℝ)` with the same norm (`norm_conj`). It sends the vacuum projector
`|g₁⟩⟨g₁|` to `|h⟩⟨h|` with `h = V g₁`, `h(u) = e^{u/2} e^{-π e^{2u}}` (`conj_vac`, `hV_ae`), so
the rates transfer to `‖V K_N V^* − |h⟩⟨h|‖` (`norm_conj_sieve_sub_vac`).
-/

noncomputable section

namespace GppSieveRate

open GppPhiG1Gram GppPhiG1Schur GppPhiG1SieveKernel GppPhiG1SieveNorm GppPhiG1SieveLimit
  GppMertensProduct GppAlphaHalfShift GppAlphaHalfLogMap MeasureTheory

/-- **Rate in `B`.** -/
theorem rate_B {B N : ℕ} (hB : 1 ≤ B) (hBN : B ≤ N) (hbN : primorial B ≤ N) :
    ‖Ksieve N - vac‖ ≤ schurC / Real.log ((B : ℝ) + 1) := by
  have h1 := norm_Ksieve_sub_vac_le hBN hbN
  rw [totient_primorial_div] at h1
  have hC : 0 ≤ schurC := by
    unfold schurC
    have : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  refine h1.trans ?_
  calc (∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ))) * schurC
      ≤ (1 / Real.log ((B : ℝ) + 1)) * schurC :=
        mul_le_mul_of_nonneg_right (prod_le_inv_log hB) hC
    _ = schurC / Real.log ((B : ℝ) + 1) := by ring

/-- **Rate in `N`.** -/
theorem rate_N {N : ℕ} (hN : 4 ≤ N) :
    ‖Ksieve N - vac‖ ≤ schurC / Real.log ((Nat.log 4 N : ℝ) + 1) := by
  have hN0 : N ≠ 0 := by omega
  have hB1 : 1 ≤ Nat.log 4 N := Nat.log_pos (by norm_num) hN
  have hBN : Nat.log 4 N ≤ N := Nat.log_le_self 4 N
  have hpow : 4 ^ Nat.log 4 N ≤ N := Nat.pow_log_le_self 4 hN0
  have hbN : primorial (Nat.log 4 N) ≤ N := (primorial_le_four_pow _).trans hpow
  exact rate_B hB1 hBN hbN

/-- `O(1/log log N)`: for `N ≥ 5`, `‖K_N − |g₁⟩⟨g₁|‖ ≤ C / log (log N / log 4)`. -/
theorem rate_loglog {N : ℕ} (hN : 5 ≤ N) :
    ‖Ksieve N - vac‖ ≤ schurC / Real.log (Real.log (N : ℝ) / Real.log 4) := by
  have hN4 : 4 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlt : (N : ℝ) < 4 ^ (Nat.log 4 N + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have h1 : Real.log (N : ℝ) < ((Nat.log 4 N : ℝ) + 1) * Real.log 4 := by
    have := Real.log_lt_log hN0 hlt
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have h2 : Real.log (N : ℝ) / Real.log 4 < (Nat.log 4 N : ℝ) + 1 := by
    rw [div_lt_iff₀ hl4]
    exact h1
  have hgt : 1 < Real.log (N : ℝ) / Real.log 4 := by
    rw [lt_div_iff₀ hl4, one_mul]
    have h5 : (4 : ℝ) < N := by exact_mod_cast hN
    exact Real.log_lt_log (by norm_num) h5
  have hlogpos : 0 < Real.log (Real.log (N : ℝ) / Real.log 4) := Real.log_pos hgt
  have hle : Real.log (Real.log (N : ℝ) / Real.log 4) ≤ Real.log ((Nat.log 4 N : ℝ) + 1) :=
    Real.log_le_log (by linarith) h2.le
  have hC : 0 ≤ schurC := by
    unfold schurC
    have : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  exact (rate_N hN4).trans (div_le_div_of_nonneg_left hC hlogpos hle)

/-! ### Conjugation by the logarithmic isometry -/

/-- `V` as a continuous linear map `H → L²(ℝ)`. -/
def Vc : H →L[ℂ] L2R := V.toContinuousLinearMap

/-- `V^* V = 1`. -/
theorem adjoint_Vc_comp : (ContinuousLinearMap.adjoint Vc).comp Vc = ContinuousLinearMap.id ℂ H := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  exact V.inner_map_map x y

/-- Conjugation `A ↦ V A V^*`. -/
def conj (A : H →L[ℂ] H) : L2R →L[ℂ] L2R :=
  Vc.comp (A.comp (ContinuousLinearMap.adjoint Vc))

theorem conj_sub (A B : H →L[ℂ] H) : conj (A - B) = conj A - conj B := by
  ext x
  simp [conj]

/-- Conjugation by the isometry `V` preserves the operator norm. -/
theorem norm_conj (A : H →L[ℂ] H) : ‖conj A‖ = ‖A‖ := by
  have hV : ‖Vc‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hVs : ‖ContinuousLinearMap.adjoint Vc‖ ≤ 1 := by
    have : ‖ContinuousLinearMap.adjoint Vc‖ = ‖Vc‖ := LinearIsometryEquiv.norm_map _ _
    rw [this]; exact hV
  have hrec : (ContinuousLinearMap.adjoint Vc).comp ((conj A).comp Vc) = A := by
    unfold conj
    ext x
    have h1 := congrArg (fun T => T x) adjoint_Vc_comp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 ⊢
    rw [h1]
    have h2 : ∀ y, (ContinuousLinearMap.adjoint Vc) (Vc y) = y := fun y => by
      have := congrArg (fun T => T y) adjoint_Vc_comp
      simpa using this
    rw [h2]
  apply le_antisymm
  · calc ‖conj A‖ ≤ ‖Vc‖ * ‖A.comp (ContinuousLinearMap.adjoint Vc)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖A‖ * ‖ContinuousLinearMap.adjoint Vc‖) :=
          mul_le_mul hV (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖A‖ * 1) := by gcongr
      _ = ‖A‖ := by ring
  · calc ‖A‖ = ‖(ContinuousLinearMap.adjoint Vc).comp ((conj A).comp Vc)‖ := by rw [hrec]
      _ ≤ ‖ContinuousLinearMap.adjoint Vc‖ * ‖(conj A).comp Vc‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖conj A‖ * ‖Vc‖) :=
          mul_le_mul hVs (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖conj A‖ * 1) := by gcongr
      _ = ‖conj A‖ := by ring

/-- The vacuum in `L²(ℝ)`: `h = V g₁`. -/
def hV : L2R := V (gL 1)

/-- `h(u) = e^{u/2} e^{-π e^{2u}}`. -/
theorem hV_ae : (hV : ℝ → ℂ) =ᵐ[volume]
    fun u => (((Real.exp (u / 2) * Real.exp (-(Real.pi * Real.exp (2 * u))) : ℝ)) : ℂ) := by
  have h1 := V_ae (gL 1)
  have hg : ((gL 1 : H) : ℝ → ℂ) =ᵐ[μpos] gaussFn ((1 : ℕ+) : ℝ) :=
    MemLp.coeFn_toLp _
  have h2 : ∀ᵐ u : ℝ ∂volume, ((gL 1 : H) : ℝ → ℂ) (Real.exp u) = gaussFn ((1 : ℕ+) : ℝ) (Real.exp u) :=
    qmp_exp.ae hg
  filter_upwards [h1, h2] with u e1 e2
  show (V (gL 1) : ℝ → ℂ) u = _
  rw [e1]
  unfold vFn
  rw [e2]
  unfold gaussFn
  push_cast
  have : Complex.exp (u : ℂ) ^ 2 = Complex.exp (2 * (u : ℂ)) := by
    rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  rw [this]
  simp

/-- `V |g₁⟩⟨g₁| V^* = |h⟩⟨h|`. -/
theorem conj_vac (x : L2R) : conj vac x = inner ℂ hV x • hV := by
  unfold conj
  simp only [ContinuousLinearMap.comp_apply]
  rw [vac_apply, map_smul]
  have : inner ℂ (gL 1) (ContinuousLinearMap.adjoint Vc x) = inner ℂ hV x := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [this]
  rfl

/-- The rates transfer: `‖V K_N V^* − |h⟩⟨h|‖ = ‖K_N − |g₁⟩⟨g₁|‖`. -/
theorem norm_conj_sieve_sub_vac (N : ℕ) : ‖conj (Ksieve N) - conj vac‖ = ‖Ksieve N - vac‖ := by
  rw [← conj_sub, norm_conj]

/-- **Rate for the conjugated sieve.** For `N ≥ 5`,
`‖V K_N V^* − |h⟩⟨h|‖ ≤ C / log (log N / log 4)`. -/
theorem rate_loglog_conj {N : ℕ} (hN : 5 ≤ N) :
    ‖conj (Ksieve N) - conj vac‖ ≤ schurC / Real.log (Real.log (N : ℝ) / Real.log 4) := by
  rw [norm_conj_sieve_sub_vac]
  exact rate_loglog hN

end GppSieveRate
