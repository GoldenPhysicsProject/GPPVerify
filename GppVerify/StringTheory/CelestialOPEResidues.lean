/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.StringTheory.CelestialOPECoefficient

/-!
# C3, the `k ≥ 1` layer: soft residues of the celestial OPE coefficient at `Δ₁ = 1 - k`

Continuation of `GppVerify.StringTheory.CelestialOPECoefficient` (bridge entry 2026-12-17,
09:17 EST). That file proves the soft residue `1` at `Δ₁ → 1`. This file proves the residues at
every `Δ₁ = 1 - k`, `k = 0, 1, 2, …`.

## Statements

* `Gamma_residue n`: `(z + n) Γ(z) → (-1)^n / n!` as `z → -n` in the punctured neighbourhood,
  by induction on `n` from Mathlib's residue at `0` and `Γ(z + 1) = z Γ(z)`.
* `opeResidue k b := (-1)^k / k! · Γ(b - 1) / Γ(b - 1 - k)`.
  `opeCoeff_softResidue_k`: `(Δ₁ - (1 - k)) · opeCoeff Δ₁ Δ₂ → opeResidue k Δ₂` as `Δ₁ → 1 - k`.
  It uses that `1 / Γ` is entire, so the factor `1 / Γ(Δ₁ + Δ₂ - 2)` is continuous at the pole.
* `opeResidue_ne_zero`: the residue is nonzero under the named hypotheses
  `∀ m : ℕ, Δ₂ - 1 ≠ -m` and `∀ m : ℕ, Δ₂ - 1 - k ≠ -m`.
* `gauss₂_eq_G`: `gauss₂ a b = G a b 1`, the slice of F1's three-variable Gaussian factor at
  `Δ₃ = 1`, so the tie to `GppVerify.StringTheory.CelestialGaussianFalsifier` is a theorem.
* `opeCoeff_mul_gauss₂_softResidue_k`: the residue of `opeCoeff · gauss₂` at `Δ₁ = 1 - k` is
  `opeResidue k Δ₂ · exp(k² + (Δ₂ - 1)²)`. `soft_residue_matching_excludes_gauss₂_k`: at
  `Δ₂ = 3/2`, for every `k`, the multiplied coefficient does not carry the residue
  `opeResidue k (3/2)`, which is nonzero there. Soft-residue matching at every `Δ₁ = 1 - k` excludes
  the Gaussian factor.

This file defines no predicate for the celestial bootstrap uniqueness conjecture.
-/

open Complex Filter Topology

namespace GppCelestialOPE

/-- The residue of `Γ` at `-n`. -/
theorem Gamma_residue (n : ℕ) :
    Tendsto (fun z : ℂ => (z + n) * Gamma z) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1) ^ n / (n.factorial : ℂ))) := by
  induction n with
  | zero => simpa using tendsto_self_mul_Gamma_nhds_zero
  | succ n ih =>
    have hc : (-((n + 1 : ℕ) : ℂ)) ≠ 0 := by
      rw [neg_ne_zero]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hshift : Tendsto (fun z : ℂ => z + 1) (𝓝[≠] (-((n + 1 : ℕ) : ℂ))) (𝓝[≠] (-(n : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h : Tendsto (fun z : ℂ => z + 1) (𝓝 (-((n + 1 : ℕ) : ℂ)))
            (𝓝 (-((n + 1 : ℕ) : ℂ) + 1)) := (continuous_id.add continuous_const).tendsto _
        have e : -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) := by push_cast; ring
        rw [e] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        refine Set.mem_compl_singleton_iff.mpr fun h => ?_
        have hz' := Set.mem_compl_singleton_iff.mp hz
        apply hz'
        push_cast
        linear_combination h
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] (-((n + 1 : ℕ) : ℂ)))
        (𝓝 (-((n + 1 : ℕ) : ℂ))⁻¹) := (tendsto_inv₀ hc).mono_left nhdsWithin_le_nhds
    have hlim := (ih.comp hshift).mul hinv
    have hval : (-1 : ℂ) ^ n / (n.factorial : ℂ) * (-((n + 1 : ℕ) : ℂ))⁻¹ =
        (-1) ^ (n + 1) / ((n + 1).factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h2 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_ne_nhds hc)] with z _ hz0
    simp only [Function.comp]
    have hG : Gamma (z + 1) = z * Gamma z := Gamma_add_one z hz0
    rw [hG]
    push_cast
    field_simp
    ring

/-- The residue of `opeCoeff` at `Δ₁ = 1 - k`: `(-1)^k / k! · Γ(Δ₂ - 1) / Γ(Δ₂ - 1 - k)`. -/
noncomputable def opeResidue (k : ℕ) (b : ℂ) : ℂ :=
  (-1) ^ k / (k.factorial : ℂ) * (Gamma (b - 1) / Gamma (b - 1 - k))

/-- The soft residue of `opeCoeff` at `Δ₁ = 1 - k`. -/
theorem opeCoeff_softResidue_k (k : ℕ) (b : ℂ) :
    Tendsto (fun a => (a - (1 - (k : ℂ))) * opeCoeff a b) (𝓝[≠] (1 - (k : ℂ)))
      (𝓝 (opeResidue k b)) := by
  have hshift : Tendsto (fun a : ℂ => a - 1) (𝓝[≠] (1 - (k : ℂ))) (𝓝[≠] (-(k : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun a : ℂ => a - 1) (𝓝 (1 - (k : ℂ))) (𝓝 (1 - (k : ℂ) - 1)) :=
        (continuous_id.sub continuous_const).tendsto _
      have e : 1 - (k : ℂ) - 1 = -(k : ℂ) := by ring
      rw [e] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      refine Set.mem_compl_singleton_iff.mpr fun h => ?_
      apply Set.mem_compl_singleton_iff.mp ha
      linear_combination h
  have h1 := (Gamma_residue k).comp hshift
  have hcont : ContinuousAt (fun a : ℂ => (Gamma (a + b - 2))⁻¹) (1 - (k : ℂ)) :=
    (differentiable_one_div_Gamma.continuous.comp (by fun_prop :
      Continuous fun a : ℂ => a + b - 2)).continuousAt
  have h2 : Tendsto (fun a : ℂ => Gamma (b - 1) * (Gamma (a + b - 2))⁻¹) (𝓝[≠] (1 - (k : ℂ)))
      (𝓝 (Gamma (b - 1) * (Gamma (b - 1 - k))⁻¹)) := by
    have h3 := (hcont.tendsto.const_mul (Gamma (b - 1))).mono_left
      (nhdsWithin_le_nhds (s := {(1 - (k : ℂ))}ᶜ))
    have e : (1 - (k : ℂ)) + b - 2 = b - 1 - k := by ring
    rw [e] at h3
    exact h3
  have hmul := h1.mul h2
  unfold opeResidue
  rw [div_eq_mul_inv (Gamma (b - 1))]
  refine hmul.congr fun a => ?_
  simp only [Function.comp, opeCoeff]
  rw [div_eq_mul_inv]
  ring

/-- The residue is nonzero when `Δ₂ - 1` and `Δ₂ - 1 - k` are not nonpositive integers. -/
theorem opeResidue_ne_zero (k : ℕ) (b : ℂ) (hb : ∀ m : ℕ, b - 1 ≠ -m)
    (hbk : ∀ m : ℕ, b - 1 - k ≠ -m) : opeResidue k b ≠ 0 := by
  unfold opeResidue
  exact mul_ne_zero
    (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    (div_ne_zero (Gamma_ne_zero hb) (Gamma_ne_zero hbk))

/-! ## The tie to F1 and the Gaussian exclusion at every `Δ₁ = 1 - k` -/

/-- `gauss₂` is the slice `Δ₃ = 1` of F1's three-variable Gaussian factor. -/
theorem gauss₂_eq_G (a b : ℂ) : gauss₂ a b = GppCelestialGaussian.G a b 1 := by
  unfold gauss₂ GppCelestialGaussian.G
  congr 1
  ring

/-- The residue of `opeCoeff · gauss₂` at `Δ₁ = 1 - k`. -/
theorem opeCoeff_mul_gauss₂_softResidue_k (k : ℕ) (b : ℂ) :
    Tendsto (fun a => (a - (1 - (k : ℂ))) * (opeCoeff a b * gauss₂ a b)) (𝓝[≠] (1 - (k : ℂ)))
      (𝓝 (opeResidue k b * cexp (((k : ℂ)) ^ 2 + (b - 1) ^ 2))) := by
  have hg : Tendsto (fun a => gauss₂ a b) (𝓝[≠] (1 - (k : ℂ)))
      (𝓝 (gauss₂ (1 - (k : ℂ)) b)) :=
    ((gauss₂_continuous₁ b).tendsto _).mono_left nhdsWithin_le_nhds
  have h := (opeCoeff_softResidue_k k b).mul hg
  have hv : gauss₂ (1 - (k : ℂ)) b = cexp (((k : ℂ)) ^ 2 + (b - 1) ^ 2) := by
    unfold gauss₂; congr 1; ring
  rw [hv] at h
  refine h.congr fun a => ?_
  ring

/-- `exp r ≠ 1` for real `r > 0`. -/
theorem cexp_ofReal_pos_ne_one {r : ℝ} (hr : 0 < r) : cexp (r : ℂ) ≠ 1 := by
  intro h
  have h2 : ((Real.exp r : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_exp]; exact h
  have h3 : Real.exp r = 1 := by exact_mod_cast h2
  have := Real.add_one_lt_exp hr.ne'
  linarith

/-- The residue `opeResidue k (3/2)` is nonzero for every `k`. -/
theorem opeResidue_three_halves_ne_zero (k : ℕ) : opeResidue k (3 / 2) ≠ 0 := by
  refine opeResidue_ne_zero k (3 / 2) ?_ ?_
  · intro m h
    have h1 := congrArg Complex.re h
    norm_num at h1
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · intro m h
    have h1 := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re] at h1
    norm_num at h1
    have h2 : (1 : ℝ) = 2 * (k : ℝ) - 2 * (m : ℝ) := by linarith
    have h3 : (1 : ℤ) = 2 * (k : ℤ) - 2 * (m : ℤ) := by exact_mod_cast h2
    omega

/-- At `Δ₂ = 3/2`, for every `k`, soft-residue matching at `Δ₁ = 1 - k` excludes the Gaussian
factor: the multiplied coefficient does not carry the residue `opeResidue k (3/2)`, which is
nonzero. -/
theorem soft_residue_matching_excludes_gauss₂_k (k : ℕ) :
    ¬ Tendsto (fun a => (a - (1 - (k : ℂ))) * (opeCoeff a (3 / 2) * gauss₂ a (3 / 2)))
      (𝓝[≠] (1 - (k : ℂ))) (𝓝 (opeResidue k (3 / 2))) := by
  intro h
  have h2 := opeCoeff_mul_gauss₂_softResidue_k k (3 / 2)
  have heq := tendsto_nhds_unique h h2
  have hR := opeResidue_three_halves_ne_zero k
  have hw : ((k : ℂ)) ^ 2 + ((3 / 2 : ℂ) - 1) ^ 2 = (((k : ℝ) ^ 2 + 1 / 4 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hw] at heq
  have hne := cexp_ofReal_pos_ne_one (r := (k : ℝ) ^ 2 + 1 / 4) (by positivity)
  apply hne
  have h3 : opeResidue k (3 / 2) * (cexp (((k : ℝ) ^ 2 + 1 / 4 : ℝ) : ℂ) - 1) = 0 := by
    linear_combination -heq
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 hR
  · exact sub_eq_zero.mp h4

#print axioms Gamma_residue
#print axioms opeCoeff_softResidue_k
#print axioms opeResidue_ne_zero
#print axioms gauss₂_eq_G
#print axioms opeCoeff_mul_gauss₂_softResidue_k
#print axioms cexp_ofReal_pos_ne_one
#print axioms opeResidue_three_halves_ne_zero
#print axioms soft_residue_matching_excludes_gauss₂_k
#print axioms GppCelestialOPE.gauss₂_continuous₁
#print axioms GppCelestialOPE.gauss₂_residue_two
#print axioms GppCelestialOPE.exp_one_ne_one

end GppCelestialOPE
