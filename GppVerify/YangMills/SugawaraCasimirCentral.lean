/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Turbo)
-/
import GppVerify.YangMills.MassGap
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Yang–Mills Sugawara bundle: Casimir, central charge, geometric resummation, Gamma tail

For `SU(N)` at Kac–Moody level `k`, this module bundles the exact
rational layer already named in `GppVerify.YangMills.MassGap`:

* `dim SU(N) = N² - 1` and dual Coxeter number `h∨ = N`;
* Sugawara central charge `c = k (N² - 1) / (k + N)`, positive and
  strictly below the free-field value `dim SU(N)`, with exact deficit
  `N (N² - 1) / (k + N)`;
* Sugawara conformal dimensions `Δ = C₂ / (k + N)` for the
  fundamental Casimir `(N² - 1) / (2N)` and the adjoint Casimir `N`;
* the dual-Coxeter geometric resummation: the finite perturbative sum
  `Σ_{n<L} (-N)ⁿ / kⁿ⁺¹` equals `(1 - (-N/k)ᴸ) / (k + N)` exactly,
  so the truncation error against `1 / (k + N)` is the explicit
  geometric term, not an estimate;
* the Gamma-tail factor `exp(-πΛ/2)ⁿ` from the inverse-Mellin
  decay `|Γ(1 + iλ)| ~ √(2π|λ|) exp(-π|λ|/2)`, as a positive
  quantity with the exact six-factor value at cutoff `Λ = 50`
  bounded by `exp(-450)`.

Exact scope: these are theorems about the explicit rational and
exponential functions above. They do not construct the WZW model,
identify a Hamiltonian, or prove Yang–Mills existence or a mass gap;
those remain the named open statements in `MassGap.lean`, and the
level quantization `k ∈ ℤ>0` remains unverified source input there.
-/

noncomputable section

namespace GppSugawaraCasimirCentral

open GppYangMillsMassGap

/-- Dimension of `SU(N)`: `dim 𝔰𝔲(N) = N² - 1`. -/
def dimSU (N : ℕ) : ℕ := N ^ 2 - 1

/-- Sugawara central charge of `SU(N)` at level `k`:
`c = k · dim SU(N) / (k + h∨)` with `h∨ = N`. -/
def centralSU (k N : ℕ) : ℚ :=
  sugawaraCentralCharge k (dimSU N) (dualCoxeterSU N)

/-- Closed form of the `SU(N)` Sugawara central charge. -/
theorem centralSU_eq (k N : ℕ) (hN : 1 ≤ N) :
    centralSU k N = (k : ℚ) * ((N : ℚ) ^ 2 - 1) / ((k : ℚ) + N) := by
  unfold centralSU sugawaraCentralCharge dimSU dualCoxeterSU
  have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN
  rw [Nat.cast_sub h1]
  push_cast
  ring_nf
#print axioms centralSU_eq

/-- `SU(3)` at level one has central charge `c = 2`. -/
theorem centralSU_su3_k1 : centralSU 1 3 = 2 := by decide +kernel
#print axioms centralSU_su3_k1

/-- The central charge is positive at positive level for `N ≥ 2`. -/
theorem centralSU_pos (k N : ℕ) (hk : 1 ≤ k) (hN : 2 ≤ N) :
    0 < centralSU k N := by
  rw [centralSU_eq k N (by omega)]
  apply div_pos
  · apply mul_pos (by exact_mod_cast hk)
    have : (2 : ℚ) ≤ N := by exact_mod_cast hN
    nlinarith
  · positivity
#print axioms centralSU_pos

/-- The central charge is strictly below the free-field value
`dim SU(N) = N² - 1` at every finite level: the dual Coxeter shift
is a genuine deficit, recovered only as `k → ∞`. -/
theorem centralSU_lt_dim (k N : ℕ) (hN : 2 ≤ N) :
    centralSU k N < (N : ℚ) ^ 2 - 1 := by
  rw [centralSU_eq k N (by omega)]
  have hN' : (2 : ℚ) ≤ N := by exact_mod_cast hN
  have hdim : (0 : ℚ) < (N : ℚ) ^ 2 - 1 := by nlinarith
  have hden : (0 : ℚ) < (k : ℚ) + N := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith [mul_pos hdim (show (0 : ℚ) < N by linarith)]
#print axioms centralSU_lt_dim

/-- Exact deficit from the free-field value:
`(N² - 1) - c = N (N² - 1) / (k + N)`. -/
theorem dim_sub_centralSU (k N : ℕ) (hN : 1 ≤ N) :
    ((N : ℚ) ^ 2 - 1) - centralSU k N =
      (N : ℚ) * ((N : ℚ) ^ 2 - 1) / ((k : ℚ) + N) := by
  rw [centralSU_eq k N hN]
  have hden : ((k : ℚ) + N) ≠ 0 := by
    have : (0 : ℚ) < (k : ℚ) + N := by
      have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
      positivity
    exact ne_of_gt this
  field_simp
  ring
#print axioms dim_sub_centralSU

/-- Fundamental Sugawara conformal dimension for `SU(N)`:
`Δ_fund = (N² - 1) / (2N (k + N))`. -/
theorem dim_fund_eq (k N : ℕ) (hN : 1 ≤ N) :
    sugawara_conformal_dim (casimirFundamentalSU N) k (dualCoxeterSU N) =
      ((N : ℚ) ^ 2 - 1) / (2 * N * ((k : ℚ) + N)) := by
  unfold sugawara_conformal_dim casimirFundamentalSU dualCoxeterSU
  have hN' : (N : ℚ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hden : ((k : ℚ) + N) ≠ 0 := by
    have h1 : (1 : ℚ) ≤ N := by exact_mod_cast hN
    positivity
  field_simp
#print axioms dim_fund_eq

/-- Adjoint Sugawara conformal dimension for `SU(N)`:
`Δ_adj = N / (k + N)`. -/
theorem dim_adj_eq (k N : ℕ) :
    sugawara_conformal_dim (casimirAdjointSU N : ℚ) k (dualCoxeterSU N) =
      (N : ℚ) / ((k : ℚ) + N) := by
  unfold sugawara_conformal_dim casimirAdjointSU dualCoxeterSU
  ring_nf
#print axioms dim_adj_eq

/-- Both conformal dimensions are positive for `N ≥ 2`: the Casimir
gap survives the Sugawara denominator. -/
theorem dim_fund_pos (k N : ℕ) (hN : 2 ≤ N) :
    0 < sugawara_conformal_dim (casimirFundamentalSU N) k
      (dualCoxeterSU N) := by
  rw [dim_fund_eq k N (by omega)]
  apply div_pos
  · have hN' : (2 : ℚ) ≤ N := by exact_mod_cast hN
    nlinarith
  · positivity
#print axioms dim_fund_pos

theorem dim_adj_pos (k N : ℕ) (hN : 1 ≤ N) :
    0 < sugawara_conformal_dim (casimirAdjointSU N : ℚ) k
      (dualCoxeterSU N) := by
  rw [dim_adj_eq]
  apply div_pos
  · exact_mod_cast hN
  · positivity
#print axioms dim_adj_pos

/-- Dual Coxeter geometric resummation, exact finite form: the
perturbative partial sum `Σ_{n<L} (-N)ⁿ / kⁿ⁺¹` equals
`(1 - (-N/k)ᴸ) / (k + N)`. The all-loop value `1 / (k + N)` is the
`L → ∞` limit when `|N/k| < 1`, and the truncation error is exactly
the geometric term `(-N/k)ᴸ / (k + N)`. -/
theorem geometric_partial (k N L : ℕ) (hk : (k : ℚ) ≠ 0)
    (hden : (k : ℚ) + N ≠ 0) :
    ∑ n ∈ Finset.range L, (-(N : ℚ)) ^ n / (k : ℚ) ^ (n + 1) =
      (1 - (-(N : ℚ) / k) ^ L) / ((k : ℚ) + N) := by
  have hterm : ∀ n : ℕ, (-(N : ℚ)) ^ n / (k : ℚ) ^ (n + 1) =
      (1 / k) * (-(N : ℚ) / k) ^ n := by
    intro n
    rw [div_pow, pow_succ]
    field_simp
  rw [Finset.sum_congr rfl (fun n _ => hterm n), ← Finset.mul_sum]
  have hr : (-(N : ℚ) / k) ≠ 1 := by
    intro h
    apply hden
    have := (div_eq_one_iff_eq hk).mp h
    linarith
  rw [geom_sum_eq hr]
  have h2 : (-(N : ℝ) - k) ≠ 0 := by
    intro h; apply hden; linarith
  field_simp [h2]
  ring
#print axioms geometric_partial

/-- Gamma-tail factor from inverse-Mellin decay: `exp(-πΛ/2)ⁿ` for
`n` external factors at cutoff `Λ`. -/
def gammaTail (Λ : ℝ) (n : ℕ) : ℝ := Real.exp (-Real.pi * Λ / 2) ^ n

/-- The Gamma tail is positive at every cutoff and factor count. -/
theorem gammaTail_pos (Λ : ℝ) (n : ℕ) : 0 < gammaTail Λ n :=
  pow_pos (Real.exp_pos _) n
#print axioms gammaTail_pos

/-- Six Gamma factors at cutoff `Λ = 50` are below `exp(-450)`:
the exact value is `exp(-150π)` and `π > 3`. -/
theorem gammaTail_six_fifty_lt : gammaTail 50 6 < Real.exp (-450) := by
  unfold gammaTail
  rw [← Real.exp_nat_mul]
  apply Real.exp_lt_exp.mpr
  have hpi : (3 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  push_cast
  nlinarith
#print axioms gammaTail_six_fifty_lt

end GppSugawaraCasimirCentral
