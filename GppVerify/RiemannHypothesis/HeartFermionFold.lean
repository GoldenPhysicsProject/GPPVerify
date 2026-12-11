import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.PosDef
import GppVerify.RiemannHypothesis.CompletedZetaReality
import GppVerify.RiemannHypothesis.HeartZetaUnitInterval

/-!
# Two copies and a fermion spectrum: the folded construction of `ξ` (Lean part, Heart D5)

Formalizes the PROVED statements of D. Toupin, *Two Copies and a Fermion Spectrum: the Folded
Construction of ξ* (GPPDiscovery5 `papers/black-holes-fermion-spectrum`) that need no Hadamard
factorization and no Fredholm theory:

* `xi` : the entire Riemann `ξ`, `ξ(s) = (s(s-1)Λ₀(s) + 1)/2` (equal to `½ s(s-1)Λ(s)` off
  `{0,1}`, with the correct value `½` at `0` and `1`); `ξ(1-s) = ξ(s)`, `ξ(s̄) = conj ξ(s)`.
* Lemma `lem:real` : `ξ` has no real zero (`xi_ofReal_ne_zero`).
* Theorem `thm:fold` : Klein-four invariance of the zero set, the quartet / folded pair
  dichotomy, and `Re ρ = ½ ⇔ γ_ρ ∈ ℝ ⇔ λ_π ∈ ℝ ⇔ λ_π > 0`; `λ_{ρ̄} = conj λ_ρ`.
* Corollary `cor:sa` at the level of the eigenvalue family, and its finite-dimensional
  operator form (diagonal matrices: Hermitian ⇔ real, PSD ⇔ nonnegative, det = product).
* Theorem `thm:dialects`(1), eigenvalue form: if the centred `ξ` equals `∏' (1 + u μⱼ)` with
  `μ` real and summable, every zero of `ξ` is on the line and every `μⱼ ≥ 0`.
* Theorem `thm:dialects`(3), CONDITIONAL on `RiemannHypothesis` (Mathlib's statement), taken as
  an explicit hypothesis: every `λ` is real and positive.

No zero of `ζ` is used as an input. No `sorry`, no axiom.
-/

open Complex ComplexConjugate
open scoped ComplexOrder

namespace HeartFermionFold

/-! ## §1  The entire `ξ` -/

/-- The entire Riemann `ξ`: `(s(s-1)Λ₀(s) + 1)/2`. -/
noncomputable def xi (s : ℂ) : ℂ := (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

theorem xi_eq (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = (1 / 2) * s * (s - 1) * completedRiemannZeta s := by
  have h1' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1'' : (s - 1) ≠ 0 := sub_ne_zero.mpr h1
  rw [completedRiemannZeta_eq, xi]
  field_simp
  ring

theorem xi_zero : xi 0 = 1 / 2 := by simp [xi]

theorem xi_one : xi 1 = 1 / 2 := by simp [xi]

/-- **The shadow.** `ξ(1-s) = ξ(s)`. -/
theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  simp only [xi, completedRiemannZeta₀_one_sub]
  ring

/-- `ξ` is even about `½`. -/
theorem xi_half_sub (z : ℂ) : xi (1 / 2 - z) = xi (1 / 2 + z) := by
  rw [← xi_one_sub]; congr 1; ring

/-- For `Re s > 0`, `s ≠ 1`: `ξ(s) = ½ s(s-1) Γ_ℝ(s) ζ(s)`. -/
theorem xi_eq_gamma_zeta {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    xi s = (1 / 2) * s * (s - 1) * (Gammaℝ s * riemannZeta s) := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  rw [xi_eq s h0 h1, riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hG]

theorem completedZeta₀_conj_of {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hc0 : conj s ≠ 0 := by simpa using h0
  have hc1 : conj s ≠ 1 := by
    intro h; apply h1; simpa using congrArg conj h
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hGc : Gammaℝ (conj s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simpa using hs)
  have hΛ : ∀ w : ℂ, w ≠ 0 → Gammaℝ w ≠ 0 →
      completedRiemannZeta₀ w = Gammaℝ w * riemannZeta w + 1 / w + 1 / (1 - w) := by
    intro w hw hGw
    rw [riemannZeta_def_of_ne_zero hw, mul_div_cancel₀ _ hGw, completedRiemannZeta_eq]
    ring
  rw [hΛ _ hc0 hGc, hΛ _ h0 hG, GppCompletedZetaReality.GammaR_conj, riemannZeta_conj]
  simp [map_add, map_mul, map_one, map_sub]

theorem completedZeta₀_conj (s : ℂ) :
    completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by
  -- agree off `{0, 1}`, then extend by continuity
  have hgood : ∀ w : ℂ, w ≠ 0 → w ≠ 1 →
      completedRiemannZeta₀ (conj w) = conj (completedRiemannZeta₀ w) := by
    intro w hw0 hw1
    by_cases hre : 0 < w.re
    · exact completedZeta₀_conj_of hre hw1
    · have h' : 0 < (1 - w).re := by simp; linarith
      have h1' : 1 - w ≠ 1 := by intro h; apply hw0; linear_combination -h
      have := completedZeta₀_conj_of h' h1'
      rw [completedRiemannZeta₀_one_sub] at this
      rw [← completedRiemannZeta₀_one_sub (conj w)]
      simpa [map_sub, map_one] using this
  have hc : Continuous completedRiemannZeta₀ := differentiable_completedZeta₀.continuous
  have hcont1 : Continuous (fun w => completedRiemannZeta₀ (conj w)) :=
    hc.comp continuous_conj
  have hcont2 : Continuous (fun w => conj (completedRiemannZeta₀ w)) :=
    continuous_conj.comp hc
  have hdense : Dense ({(0 : ℂ), 1}ᶜ : Set ℂ) :=
    ((Set.toFinite ({(0 : ℂ), 1} : Set ℂ)).countable).dense_compl ℂ
  have := hcont1.ext_on hdense hcont2 (fun w hw => by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
    exact hgood w hw.1 hw.2)
  exact congrFun this s

/-- **Conjugation.** `ξ(s̄) = conj ξ(s)`. -/
theorem xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  simp only [xi, completedZeta₀_conj, map_div₀, map_add, map_mul, map_sub, map_one,
    map_ofNat]

/-- **Lemma `lem:real` (no real zeros).** `ξ(σ) ≠ 0` for every real `σ`. -/
theorem xi_ofReal_ne_zero (σ : ℝ) : xi (σ : ℂ) ≠ 0 := by
  -- the case `σ > 0`, `σ ≠ 1`
  have hpos : ∀ τ : ℝ, 0 < τ → τ ≠ 1 → xi (τ : ℂ) ≠ 0 := by
    intro τ hτ hτ1
    have hτc : (τ : ℂ) ≠ 1 := by exact_mod_cast hτ1
    have hre : 0 < (τ : ℂ).re := by simpa using hτ
    rw [xi_eq_gamma_zeta hre hτc]
    have hz : riemannZeta (τ : ℂ) ≠ 0 := by
      rcases lt_or_gt_of_ne hτ1 with h | h
      · exact GppHeartZeta.riemannZeta_ne_zero_of_mem_Ioo hτ h
      · exact riemannZeta_ne_zero_of_one_lt_re (by simpa using h)
    have hτ0 : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    have hτ1' : (τ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hτc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hτ0) hτ1')
      (mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hre) hz)
  rcases lt_trichotomy σ 0 with h | h | h
  · rw [← xi_one_sub]
    have := hpos (1 - σ) (by linarith) (by intro e; linarith)
    simpa using this
  · subst h; simp [xi_zero]
  · by_cases h1 : σ = 1
    · subst h1; simp [xi_one]
    · exact hpos σ h h1

theorem xi_half_ne_zero : xi (1 / 2) ≠ 0 := by
  have := xi_ofReal_ne_zero (1 / 2); simpa using this

/-- A zero of `ξ` is not real. -/
theorem im_ne_zero_of_xi_eq_zero {ρ : ℂ} (h : xi ρ = 0) : ρ.im ≠ 0 := by
  intro him
  have : ρ = ((ρ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  exact xi_ofReal_ne_zero ρ.re (this ▸ h)

/-- A zero of `ξ` is a nontrivial zero of `ζ`. -/
theorem zeta_zero_of_xi_zero {ρ : ℂ} (h : xi ρ = 0) :
    riemannZeta ρ = 0 ∧ (¬∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := by
  have h0 : ρ ≠ 0 := by rintro rfl; simp [xi_zero] at h
  have h1 : ρ ≠ 1 := by rintro rfl; simp [xi_one] at h
  refine ⟨?_, ?_, h1⟩
  · rw [xi_eq ρ h0 h1] at h
    have hΛ : completedRiemannZeta ρ = 0 := by
      have hs1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr h1
      rcases mul_eq_zero.mp h with h' | h'
      · exfalso
        exact mul_ne_zero (mul_ne_zero (by norm_num) h0) hs1 h'
      · exact h'
    rw [riemannZeta_def_of_ne_zero h0, hΛ, zero_div]
  · rintro ⟨n, rfl⟩
    exact im_ne_zero_of_xi_eq_zero h (by simp)

/-! ## §2  The Klein four-group and the fold -/

/-- The shadow `σ(s) = 1 - s`. -/
def shadow (s : ℂ) : ℂ := 1 - s
/-- The fold `τ(s) = 1 - s̄`. -/
noncomputable def fold (s : ℂ) : ℂ := 1 - conj s

theorem shadow_shadow (s : ℂ) : shadow (shadow s) = s := by simp [shadow]
theorem fold_fold (s : ℂ) : fold (fold s) = s := by simp [fold]
theorem fold_eq_shadow_conj (s : ℂ) : fold s = shadow (conj s) := rfl
theorem shadow_conj_comm (s : ℂ) : shadow (conj s) = conj (shadow s) := by simp [shadow]

theorem fold_fixed_iff (s : ℂ) : fold s = s ↔ s.re = 1 / 2 := by
  constructor
  · intro h; have := congrArg Complex.re h; simp [fold] at this; linarith
  · intro h; apply Complex.ext <;> simp [fold] <;> linarith

theorem shadow_fixed_iff (s : ℂ) : shadow s = s ↔ s = 1 / 2 := by
  constructor
  · intro h; simp [shadow] at h; linear_combination -h / 2
  · rintro rfl; simp [shadow]; norm_num

theorem conj_fixed_iff (s : ℂ) : conj s = s ↔ s.im = 0 := Complex.conj_eq_iff_im

/-- **Theorem `thm:fold`(1).** The zero set of `ξ` is invariant under the Klein four-group. -/
theorem xi_zero_klein {ρ : ℂ} (h : xi ρ = 0) :
    xi (1 - ρ) = 0 ∧ xi (conj ρ) = 0 ∧ xi (1 - conj ρ) = 0 := by
  refine ⟨by rw [xi_one_sub, h], by rw [xi_conj, h, map_zero], ?_⟩
  rw [xi_one_sub, xi_conj, h, map_zero]

/-- The Klein-four orbit of `ρ`. -/
noncomputable def quartet (ρ : ℂ) : Finset ℂ := {ρ, conj ρ, 1 - ρ, 1 - conj ρ}

theorem quartet_eq_pair {ρ : ℂ} (hre : ρ.re = 1 / 2) : quartet ρ = {ρ, conj ρ} := by
  have e1 : 1 - ρ = conj ρ := by apply Complex.ext <;> simp <;> linarith
  have e2 : 1 - conj ρ = ρ := by apply Complex.ext <;> simp <;> linarith
  rw [quartet, e1, e2]
  ext x; simp; tauto

theorem quartet_card_of_re_half {ρ : ℂ} (him : ρ.im ≠ 0) (hre : ρ.re = 1 / 2) :
    (quartet ρ).card = 2 := by
  rw [quartet_eq_pair hre]
  apply Finset.card_pair
  intro e; apply him; have := congrArg Complex.im e; simp at this; linarith

theorem quartet_card_of_re_ne_half {ρ : ℂ} (him : ρ.im ≠ 0) (hre : ρ.re ≠ 1 / 2) :
    (quartet ρ).card = 4 := by
  have n1 : ρ ≠ conj ρ := by
    intro e; apply him; have := congrArg Complex.im e; simp at this; linarith
  have n2 : ρ ≠ 1 - ρ := by
    intro e; apply him; have := congrArg Complex.im e; simp at this; linarith
  have n3 : ρ ≠ 1 - conj ρ := by
    intro e; apply hre; have := congrArg Complex.re e; simp at this; linarith
  have n4 : conj ρ ≠ 1 - ρ := by
    intro e; apply hre; have := congrArg Complex.re e; simp at this; linarith
  have n5 : conj ρ ≠ 1 - conj ρ := by
    intro e; apply him; have := congrArg Complex.im e; simp at this; linarith
  have n6 : 1 - ρ ≠ 1 - conj ρ := by
    intro e; apply him; have := congrArg Complex.im e; simp at this; linarith
  rw [quartet, Finset.card_insert_of_notMem (by simp [n1, n2, n3]),
    Finset.card_insert_of_notMem (by simp [n4, n5]), Finset.card_pair n6]

/-- **Theorem `thm:fold`(2).** For a non-real `ρ` (every zero of `ξ`, by `lem:real`), the orbit
folds to a pair exactly on the critical line, and is a quartet otherwise. -/
theorem quartet_folds_iff {ρ : ℂ} (him : ρ.im ≠ 0) :
    (quartet ρ).card = 2 ↔ ρ.re = 1 / 2 := by
  constructor
  · intro h; by_contra hre; rw [quartet_card_of_re_ne_half him hre] at h; norm_num at h
  · exact quartet_card_of_re_half him

theorem quartet_card_two_or_four {ρ : ℂ} (him : ρ.im ≠ 0) :
    (quartet ρ).card = 2 ∨ (quartet ρ).card = 4 := by
  by_cases hre : ρ.re = 1 / 2
  · exact Or.inl (quartet_card_of_re_half him hre)
  · exact Or.inr (quartet_card_of_re_ne_half him hre)

theorem xi_zero_quartet_folds_iff {ρ : ℂ} (h : xi ρ = 0) :
    (quartet ρ).card = 2 ↔ ρ.re = 1 / 2 :=
  quartet_folds_iff (im_ne_zero_of_xi_eq_zero h)

/-! ## §3  The parametrization `ρ = ½ + iγ` and the weights `λ = 1/γ²` -/

/-- `γ_ρ`, defined by `ρ = ½ + i γ_ρ`. -/
noncomputable def gam (ρ : ℂ) : ℂ := -I * (ρ - 1 / 2)
/-- The fermion weight `λ = 1/γ²`. -/
noncomputable def lam (ρ : ℂ) : ℂ := (gam ρ ^ 2)⁻¹

theorem half_add_I_gam (ρ : ℂ) : 1 / 2 + I * gam ρ = ρ := by
  simp only [gam]; linear_combination (-(ρ - 1 / 2)) * I_sq

theorem gam_re (ρ : ℂ) : (gam ρ).re = ρ.im := by simp [gam]
theorem gam_im (ρ : ℂ) : (gam ρ).im = 1 / 2 - ρ.re := by simp [gam]

theorem gam_ne_zero {ρ : ℂ} (him : ρ.im ≠ 0) : gam ρ ≠ 0 := by
  intro h; apply him; rw [← gam_re, h, zero_re]

/-- `thm:fold`(3), (a)⇔(b). -/
theorem re_half_iff_gam_real (ρ : ℂ) : ρ.re = 1 / 2 ↔ (gam ρ).im = 0 := by
  rw [gam_im]; constructor <;> intro h <;> linarith

theorem gam_one_sub (ρ : ℂ) : gam (1 - ρ) = -gam ρ := by simp only [gam]; ring
theorem lam_one_sub (ρ : ℂ) : lam (1 - ρ) = lam ρ := by simp [lam, gam_one_sub]

theorem gam_conj (ρ : ℂ) : gam (conj ρ) = -conj (gam ρ) := by
  simp only [gam, map_mul, map_neg, conj_I, map_sub, map_div₀, map_one, map_ofNat]; ring

/-- `thm:fold`(4): `λ_{ρ̄} = conj λ_ρ`. -/
theorem lam_conj (ρ : ℂ) : lam (conj ρ) = conj (lam ρ) := by
  simp [lam, gam_conj, map_inv₀, map_pow]

theorem sq_gam (ρ : ℂ) : gam ρ ^ 2 = -(ρ - 1 / 2) ^ 2 := by
  simp only [gam]; linear_combination (ρ - 1 / 2) ^ 2 * I_sq

/-- The mode of the pair `{ρ, 1-ρ}` is a zero of `1 + uλ` exactly at `u = (ρ-½)²`. -/
theorem one_add_mul_lam_eq_zero_iff {ρ : ℂ} (him : ρ.im ≠ 0) (u : ℂ) :
    1 + u * lam ρ = 0 ↔ u = (ρ - 1 / 2) ^ 2 := by
  have hg : gam ρ ^ 2 ≠ 0 := pow_ne_zero 2 (gam_ne_zero him)
  rw [lam]
  have hs : (ρ - 1 / 2) ^ 2 = -gam ρ ^ 2 := by rw [sq_gam]; ring
  constructor
  · intro h
    have h2 : gam ρ ^ 2 + u = 0 := by
      have := congrArg (· * gam ρ ^ 2) h
      rw [add_mul, mul_assoc, inv_mul_cancel₀ hg] at this
      linear_combination this
    rw [hs]; linear_combination h2
  · intro h; rw [h, hs, neg_mul, mul_inv_cancel₀ hg]; ring

theorem im_sq_gam (ρ : ℂ) : (gam ρ ^ 2).im = 2 * ρ.im * (1 / 2 - ρ.re) := by
  rw [pow_two, mul_im, gam_re, gam_im]; ring

/-- `thm:fold`(3), (a)⇔(c): for non-real `ρ`, `λ` is real iff `Re ρ = ½`. -/
theorem lam_real_iff {ρ : ℂ} (him : ρ.im ≠ 0) : (lam ρ).im = 0 ↔ ρ.re = 1 / 2 := by
  have hg : gam ρ ^ 2 ≠ 0 := pow_ne_zero 2 (gam_ne_zero him)
  have hn : Complex.normSq (gam ρ ^ 2) ≠ 0 := (Complex.normSq_pos.mpr hg).ne'
  rw [lam, inv_im, neg_div, neg_eq_zero, div_eq_zero_iff, im_sq_gam]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd (by linarith : ρ.im = 0) him
      · linarith
    · exact absurd h hn
  · intro h; left; rw [h]; ring

/-- `thm:fold`(3), (a)⇔(d): for non-real `ρ`, `λ` is real and positive iff `Re ρ = ½`. -/
theorem lam_pos_iff {ρ : ℂ} (him : ρ.im ≠ 0) :
    (0 < (lam ρ).re ∧ (lam ρ).im = 0) ↔ ρ.re = 1 / 2 := by
  constructor
  · exact fun h => (lam_real_iff him).mp h.2
  · intro h
    refine ⟨?_, (lam_real_iff him).mpr h⟩
    have hgi : (gam ρ).im = 0 := (re_half_iff_gam_real ρ).mp h
    have hgam : gam ρ = ((ρ.im : ℝ) : ℂ) := Complex.ext (by simp [gam_re]) (by simp [hgi])
    rw [lam, hgam, ← ofReal_pow, ← ofReal_inv, ofReal_re]
    exact inv_pos.mpr (by positivity)

/-- On the line, `λ = e^{-h}` with the real energy `h = 2 log |γ|` (corrected `cor:sa`(iv)). -/
theorem lam_eq_exp_neg_energy {ρ : ℂ} (him : ρ.im ≠ 0) (hre : ρ.re = 1 / 2) :
    lam ρ = ((Real.exp (-(2 * Real.log |ρ.im|)) : ℝ) : ℂ) := by
  have hgi : (gam ρ).im = 0 := (re_half_iff_gam_real ρ).mp hre
  have hgam : gam ρ = ((ρ.im : ℝ) : ℂ) := Complex.ext (by simp [gam_re]) (by simp [hgi])
  have ha : 0 < |ρ.im| := abs_pos.mpr him
  have hR : Real.exp (-(2 * Real.log |ρ.im|)) = (ρ.im ^ 2)⁻¹ := by
    rw [Real.exp_neg, show 2 * Real.log |ρ.im| = Real.log (|ρ.im| ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), sq_abs]
  rw [hR, lam, hgam]; push_cast; rfl

/-- Corrected `cor:sa`(iv): `λ = e^{-h}` for some real `h` iff `Re ρ = ½` (non-real `ρ`). -/
theorem exists_real_energy_iff {ρ : ℂ} (him : ρ.im ≠ 0) :
    (∃ h : ℝ, lam ρ = ((Real.exp (-h) : ℝ) : ℂ)) ↔ ρ.re = 1 / 2 := by
  constructor
  · rintro ⟨h, hh⟩
    rw [← lam_pos_iff him, hh, ofReal_re, ofReal_im]
    exact ⟨Real.exp_pos _, rfl⟩
  · intro hre; exact ⟨_, lam_eq_exp_neg_energy him hre⟩

/-! ## §4  Corollary `cor:sa`: unitarity of the fermion is the line -/

/-- **Corollary `cor:sa`, eigenvalue form.** (i) all zeros on the line ⇔ (ii) all `λ` real ⇔
(iii) all `λ` real and positive. -/
theorem line_iff_lam_real :
    (∀ ρ, xi ρ = 0 → ρ.re = 1 / 2) ↔ (∀ ρ, xi ρ = 0 → (lam ρ).im = 0) :=
  forall_congr' fun _ρ => imp_congr_right fun h =>
    (lam_real_iff (im_ne_zero_of_xi_eq_zero h)).symm

theorem line_iff_lam_pos :
    (∀ ρ, xi ρ = 0 → ρ.re = 1 / 2) ↔
      (∀ ρ, xi ρ = 0 → 0 < (lam ρ).re ∧ (lam ρ).im = 0) :=
  forall_congr' fun _ρ => imp_congr_right fun h =>
    (lam_pos_iff (im_ne_zero_of_xi_eq_zero h)).symm

section Finite
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Finite-dimensional `cor:sa`: a diagonal operator is self-adjoint iff its eigenvalues are
real. -/
theorem diagonal_isHermitian_iff (d : n → ℂ) :
    (Matrix.diagonal d).IsHermitian ↔ ∀ i, (d i).im = 0 := by
  rw [Matrix.isHermitian_diagonal_iff]
  exact forall_congr' fun i => by
    rw [isSelfAdjoint_iff]; exact Complex.conj_eq_iff_im

/-- Finite-dimensional `cor:sa`: a diagonal operator is positive iff its eigenvalues are `≥ 0`
(in the complex order: real and nonnegative). -/
theorem diagonal_posSemidef_iff (d : n → ℂ) :
    (Matrix.diagonal d).PosSemidef ↔ ∀ i, 0 ≤ d i := by
  rw [Matrix.posSemidef_diagonal_iff]

/-- Finite-dimensional `thm:det`: `det(I + uA) = ∏ (1 + uλ)` for diagonal `A`. -/
theorem det_one_add_smul_diagonal (d : n → ℂ) (u : ℂ) :
    ((1 : Matrix n n ℂ) + u • Matrix.diagonal d).det = ∏ i, (1 + u * d i) := by
  have : (1 : Matrix n n ℂ) + u • Matrix.diagonal d = Matrix.diagonal (fun i => 1 + u * d i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply, Matrix.diagonal_apply, hij]
  rw [this, Matrix.det_diagonal]

end Finite

/-! ## §5  Theorem `thm:dialects`(1), eigenvalue form -/

theorem cpow_half_sq (u : ℂ) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  rw [one_div]
  exact_mod_cast Complex.cpow_nat_inv_pow u (n := 2) (by norm_num)

/-- **Theorem `thm:dialects`(1) (eigenvalue form).** Let `μ` be a real, absolutely summable
family (the eigenvalues of a self-adjoint trace-class `B`) with
`ξ(½ + √u)/ξ(½) = ∏' (1 + u μⱼ)` for all `u`. Then every `μⱼ ≥ 0` and every zero of `ξ` lies on
`Re s = ½`. (The passage from `B` to its eigenvalue list, and `det(I+uB) = ∏(1+uμⱼ)`, is
Lidskii/spectral theory: not in Mathlib; see LEAN_BUILD_SPEC.md.) -/
theorem line_of_fermion_det {ι : Type*} (μ : ι → ℝ) (hμ : Summable fun j => |μ j|)
    (hdet : ∀ u : ℂ, xi (1 / 2 + u ^ (1 / 2 : ℂ)) / xi (1 / 2) = ∏' j, (1 + u * (μ j : ℂ))) :
    (∀ j, 0 ≤ μ j) ∧ ∀ ρ, xi ρ = 0 → ρ.re = 1 / 2 := by
  have hsum : ∀ u : ℂ, Summable fun j => ‖u * (μ j : ℂ)‖ := fun u => by
    simpa [norm_mul] using hμ.mul_left ‖u‖
  -- a zero of the product has a zero factor
  have hfac : ∀ u : ℂ, xi (1 / 2 + u ^ (1 / 2 : ℂ)) = 0 → ∃ j, 1 + u * (μ j : ℂ) = 0 := by
    intro u hu
    by_contra hne
    push_neg at hne
    have := tprod_one_add_ne_zero_of_summable hne (hsum u)
    rw [← hdet u, hu, zero_div] at this
    exact this rfl
  have hnonneg : ∀ j, 0 ≤ μ j := by
    intro j
    by_contra hj
    push_neg at hj
    set u : ℝ := -1 / μ j with hu
    have hu0 : 0 ≤ u := by rw [hu]; exact div_nonneg_of_nonpos (by norm_num) hj.le
    have hzero : ∏' k, (1 + (u : ℂ) * (μ k : ℂ)) = 0 :=
      tprod_of_exists_eq_zero ⟨j, by
        rw [hu]; push_cast; field_simp [(by exact_mod_cast hj.ne : (μ j : ℂ) ≠ 0)]; ring⟩
    have hx : xi (1 / 2 + (u : ℂ) ^ (1 / 2 : ℂ)) = 0 := by
      rw [← hdet] at hzero
      exact (div_eq_zero_iff.mp hzero).resolve_right xi_half_ne_zero
    have hreal : (1 / 2 + (u : ℂ) ^ (1 / 2 : ℂ)) = ((1 / 2 + u ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hu0]
      push_cast; rfl
    exact xi_ofReal_ne_zero _ (hreal ▸ hx)
  refine ⟨hnonneg, fun ρ hρ => ?_⟩
  set u : ℂ := (ρ - 1 / 2) ^ 2 with hu
  have hxu : xi (1 / 2 + u ^ (1 / 2 : ℂ)) = 0 := by
    have hsq : (u ^ (1 / 2 : ℂ)) ^ 2 = (ρ - 1 / 2) ^ 2 := cpow_half_sq u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rw [h]; ring_nf; simpa using hρ
    · rw [h, ← sub_eq_add_neg, xi_half_sub]; ring_nf; simpa using hρ
  obtain ⟨j, hj⟩ := hfac u hxu
  have hμj : (μ j : ℂ) ≠ 0 := by intro h; rw [h, mul_zero, add_zero] at hj; exact one_ne_zero hj
  have hμpos : 0 < μ j := lt_of_le_of_ne (hnonneg j) (fun h => hμj (by rw [← h]; simp))
  -- `(ρ - ½)² = -1/μⱼ` is a negative real number
  have hval : (ρ - 1 / 2) ^ 2 = ((-1 / μ j : ℝ) : ℂ) := by
    rw [← hu]; push_cast; field_simp; linear_combination hj
  set z : ℂ := ρ - 1 / 2 with hz
  have hzre : z.re = ρ.re - 1 / 2 := by simp [hz]
  have hzim : z.im = ρ.im := by simp [hz]
  have him : (z ^ 2).im = 0 := by rw [hval, ofReal_im]
  rw [pow_two, mul_im] at him
  have hρim : ρ.im ≠ 0 := im_ne_zero_of_xi_eq_zero hρ
  have hre0 : z.re = 0 := by
    have h2 : 2 * z.re * z.im = 0 := by linear_combination him
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · exact absurd (hzim ▸ h) hρim
  linarith

/-! ## §6  Theorem `thm:dialects`(3), CONDITIONAL on the Riemann Hypothesis -/

/-- **CONDITIONAL** on `RiemannHypothesis` (a theorem, Alpöge 2026; not in GPPVerify, so taken as
an explicit hypothesis): every fermion weight `λ` is real and positive. -/
theorem lam_pos_of_RH (hRH : RiemannHypothesis) {ρ : ℂ} (h : xi ρ = 0) :
    0 < (lam ρ).re ∧ (lam ρ).im = 0 := by
  obtain ⟨hz, htriv, h1⟩ := zeta_zero_of_xi_zero h
  exact (lam_pos_iff (im_ne_zero_of_xi_eq_zero h)).mpr (hRH ρ hz htriv h1)

end HeartFermionFold

#print axioms HeartFermionFold.xi_one_sub
#print axioms HeartFermionFold.xi_conj
#print axioms HeartFermionFold.xi_ofReal_ne_zero
#print axioms HeartFermionFold.zeta_zero_of_xi_zero
#print axioms HeartFermionFold.xi_zero_klein
#print axioms HeartFermionFold.quartet_folds_iff
#print axioms HeartFermionFold.quartet_card_two_or_four
#print axioms HeartFermionFold.lam_conj
#print axioms HeartFermionFold.one_add_mul_lam_eq_zero_iff
#print axioms HeartFermionFold.lam_real_iff
#print axioms HeartFermionFold.lam_pos_iff
#print axioms HeartFermionFold.exists_real_energy_iff
#print axioms HeartFermionFold.line_iff_lam_pos
#print axioms HeartFermionFold.diagonal_isHermitian_iff
#print axioms HeartFermionFold.diagonal_posSemidef_iff
#print axioms HeartFermionFold.det_one_add_smul_diagonal
#print axioms HeartFermionFold.line_of_fermion_det
#print axioms HeartFermionFold.lam_pos_of_RH
