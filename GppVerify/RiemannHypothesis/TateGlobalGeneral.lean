/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.TateGlobalFE
import GppVerify.RiemannHypothesis.AdelicFourierInversion

/-!
# Continuation and functional equation of the Tate zeta integral on the whole adelic Schwartz class

For `f ∈ AdelicSchwartz`, the orbit sum `θ_f(x) = Σ_{q ∈ ℚ} f((x, 1) q)` has the three properties that
Mathlib's `WeakFEPair` asks for: continuity on `(0, ∞)`, the decay `θ_f(x) − f(0) = O(x^{-R})` and the
functional equation `θ_f(1/x) = x · θ_{𝓕f}(x)` (`adelicPoissonScaled`).

* `ThetaGood f`: summability, decay and continuity of `θ_f`; closed under sums and scalar multiples.
* `cosetTail`: for `φ` Schwartz, `ρ ∈ ℚ`, `N ≥ 1`, the sum over `m ∈ ℤ` with `ρ + N m ≠ 0`; its
  continuity on `[a, ∞)` (`cosetTail_continuousOn`).
* `thetaGood_coset`: `ThetaGood (φ ⊗ 1_{ρ + N ∏ℤ_v})`.
* `thetaGood_of_mem`: `ThetaGood f` for every `f ∈ AdelicSchwartz`, by the coset expansion of
  Schwartz–Bruhat functions.
* **`thetaA_feq`**: `θ_f(1/x) = x θ_{𝓕f}(x)` (`adelicPoissonScaled` at the idele `(1/x, 1)`).
* `thetaPairA f hf : WeakFEPair ℂ`, `tateLambdaA f hf := (thetaPairA f hf).Λ`.
* **`tateZeta_eq_tateLambdaA`**: for `Re s > 1`, `tateZeta f s = tateLambdaA f hf s`;
  `tateZeta_dual_eq_tateLambdaDualA` for `𝓕f`.
* **`tateLambdaA_functional_equation`**: `Λ_f(1 − s) = Λ_{𝓕f}(s)`.
* **`tateLambdaA_eq`**: `Λ_f(s) = Λ₀(s) − f(0)/s − 𝓕f(0)/(1 − s)` with `Λ₀` entire;
  `differentiableAt_tateLambdaA` off `{0, 1}`, `tateLambdaA_residue_one` (`𝓕f(0)`) and
  `tateLambdaA_residue_zero` (`−f(0)`).
* `thetaA_pureTensor_intIndicator`: on `φ ⊗ 1_{∏ℤ_v}` the orbit sum is `theta φ` of `TateGlobalFE`.

This is the Tate zeta integral, in unfolded (Meyer) form, for the full adelic Schwartz class, including the
coset components that carry Dirichlet-type zeta functions. No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Asymptotics Topology Complex GppIdeleQ Rat.FiniteAdeleRing
  GlobalTate.Poisson GlobalTate.Meyer GlobalTate.Theta
open scoped SchwartzMap FourierTransform

namespace GlobalTate.General

/-- The orbit sum `θ_f(x) = Σ_{q ∈ ℚ} f((x, 1) q)`. -/
noncomputable def thetaA (f : AQ → ℂ) (x : ℝ) : ℂ :=
  ∑' q : ℚ, f (((x : ℝ), (1 : Af)) * principal q)

/-- The Meyer averaging map on `ℝ₊` is `θ_f − f(0)`. -/
theorem meyerReal_eq_thetaA (f : AQ → ℂ) (x : ℝ) :
    GlobalTate.Zeta.meyerReal f x = thetaA f x - f 0 := rfl

/-- The three analytic properties of the orbit sum needed for the weak functional equation pair. -/
def ThetaGood (f : AQ → ℂ) : Prop :=
  (∀ x : ℝ, 0 < x → Summable (fun q : ℚ => f (((x : ℝ), (1 : Af)) * principal q))) ∧
  (∀ R : ℕ, 2 ≤ R → ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 < x → ‖thetaA f x - f 0‖ ≤ A * x ^ (-(R : ℝ))) ∧
  ContinuousOn (thetaA f) (Ioi 0)

theorem thetaGood_zero : ThetaGood (0 : AQ → ℂ) := by
  refine ⟨fun x _ => by simp, fun R _ => ⟨0, le_rfl, fun x _ => ?_⟩, ?_⟩
  · simp [thetaA]
  · have : thetaA (0 : AQ → ℂ) = fun _ => 0 := by funext x; simp [thetaA]
    rw [this]; exact continuousOn_const

theorem thetaGood_add {f g : AQ → ℂ} (hf : ThetaGood f) (hg : ThetaGood g) : ThetaGood (f + g) := by
  obtain ⟨s1, b1, c1⟩ := hf
  obtain ⟨s2, b2, c2⟩ := hg
  have hth : ∀ x : ℝ, 0 < x → thetaA (f + g) x = thetaA f x + thetaA g x := by
    intro x hx
    unfold thetaA
    simp only [Pi.add_apply]
    exact (s1 x hx).tsum_add (s2 x hx)
  refine ⟨fun x hx => by simpa using (s1 x hx).add (s2 x hx), fun R hR => ?_, ?_⟩
  · obtain ⟨A, hA0, hA⟩ := b1 R hR
    obtain ⟨B, hB0, hB⟩ := b2 R hR
    refine ⟨A + B, by positivity, fun x hx => ?_⟩
    rw [hth x hx]
    have : thetaA f x + thetaA g x - (f + g) 0 = (thetaA f x - f 0) + (thetaA g x - g 0) := by
      simp only [Pi.add_apply]; ring
    rw [this]
    calc ‖(thetaA f x - f 0) + (thetaA g x - g 0)‖ ≤ ‖thetaA f x - f 0‖ + ‖thetaA g x - g 0‖ :=
          norm_add_le _ _
      _ ≤ A * x ^ (-(R : ℝ)) + B * x ^ (-(R : ℝ)) := add_le_add (hA x hx) (hB x hx)
      _ = (A + B) * x ^ (-(R : ℝ)) := by ring
  · have hc := c1.add c2
    exact hc.congr (fun x hx => hth x hx)

theorem thetaGood_smul (k : ℂ) {f : AQ → ℂ} (hf : ThetaGood f) : ThetaGood (k • f) := by
  obtain ⟨s1, b1, c1⟩ := hf
  have hth : ∀ x : ℝ, thetaA (k • f) x = k * thetaA f x := by
    intro x
    unfold thetaA
    simp only [Pi.smul_apply, smul_eq_mul]
    exact tsum_mul_left
  refine ⟨fun x hx => by simpa using (s1 x hx).mul_left k, fun R hR => ?_, ?_⟩
  · obtain ⟨A, hA0, hA⟩ := b1 R hR
    refine ⟨‖k‖ * A, by positivity, fun x hx => ?_⟩
    rw [hth x]
    have : k * thetaA f x - (k • f) 0 = k * (thetaA f x - f 0) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, norm_mul]
    calc ‖k‖ * ‖thetaA f x - f 0‖ ≤ ‖k‖ * (A * x ^ (-(R : ℝ))) :=
          mul_le_mul_of_nonneg_left (hA x hx) (norm_nonneg _)
      _ = ‖k‖ * A * x ^ (-(R : ℝ)) := by ring
  · have : thetaA (k • f) = fun x => k * thetaA f x := funext hth
    rw [this]
    exact continuousOn_const.mul c1

/-! ### The coset tail -/

/-- `Σ_{m : ℤ, ρ + N m ≠ 0} φ(x (ρ + N m))`. -/
noncomputable def cosetTail (φ : 𝓢(ℝ, ℂ)) (ρ : ℚ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑' m : ℤ, (if coordNum ρ N m = 0 then 0 else φ (x * ((ρ : ℝ) + N * m)))

/-- Termwise bound for the coset tail: `‖φ(x (ρ + N m))‖ ≤ C x^{-R} |coordNum|^{-R}` off the zero point. -/
theorem coset_term_bound (φ : 𝓢(ℝ, ℂ)) (ρ : ℚ) (N : ℕ) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ m : ℤ,
      ‖(if coordNum ρ N m = 0 then 0 else φ (x * ((ρ : ℝ) + N * m)))‖ ≤
        (C * x ^ (-(R : ℝ))) * |((coordNum ρ N m : ℤ) : ℝ)| ^ (-(R : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := schwartz_decay_rpow φ R
  refine ⟨C * (ρ.den : ℝ) ^ (R : ℝ), by positivity, fun x hx m => ?_⟩
  by_cases h0 : coordNum ρ N m = 0
  · simp [h0]
    positivity
  · rw [if_neg h0]
    have hpt : x * ((ρ : ℝ) + N * m) ≠ 0 := by
      rw [coset_point_eq]
      have : ((coordNum ρ N m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h0
      have hd : (ρ.den : ℝ) ≠ 0 := by exact_mod_cast ρ.den_nz
      exact mul_ne_zero hx.ne' (div_ne_zero this hd)
    have h1 : 0 < |((coordNum ρ N m : ℤ) : ℝ)| := abs_pos.2 (by exact_mod_cast h0)
    have h2 : 0 < (ρ.den : ℝ) := by exact_mod_cast ρ.den_pos
    have key : |x * ((ρ : ℝ) + N * m)| ^ (-(R : ℝ)) =
        (ρ.den : ℝ) ^ (R : ℝ) * x ^ (-(R : ℝ)) * |((coordNum ρ N m : ℤ) : ℝ)| ^ (-(R : ℝ)) := by
      rw [coset_point_eq, abs_mul, abs_div, abs_of_pos hx, Nat.abs_cast,
        Real.mul_rpow hx.le (by positivity), Real.div_rpow (abs_nonneg _) h2.le]
      simp only [Real.rpow_neg hx.le, Real.rpow_neg h1.le, Real.rpow_neg h2.le]
      field_simp
    calc ‖φ (x * ((ρ : ℝ) + N * m))‖ ≤ C * |x * ((ρ : ℝ) + N * m)| ^ (-(R : ℝ)) := hC _ hpt
      _ = (C * (ρ.den : ℝ) ^ (R : ℝ) * x ^ (-(R : ℝ))) * |((coordNum ρ N m : ℤ) : ℝ)| ^ (-(R : ℝ)) := by
        rw [key]; ring

theorem cosetTail_continuousOn (φ : 𝓢(ℝ, ℂ)) (ρ : ℚ) {N : ℕ} (hN : N ≠ 0) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (cosetTail φ ρ N) (Ici a) := by
  obtain ⟨C, hC0, hC⟩ := coset_term_bound φ ρ N 2
  simp only [Nat.cast_ofNat] at hC
  have hsum : Summable (fun m : ℤ => |((coordNum ρ N m : ℤ) : ℝ)| ^ (-(2 : ℝ))) :=
    (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).comp_injective
      (coordNum_injective (ρ := ρ) hN)
  have hs : Summable (fun m : ℤ => (C * a ^ (-(2 : ℝ))) * |((coordNum ρ N m : ℤ) : ℝ)| ^ (-(2 : ℝ))) :=
    hsum.mul_left _
  refine continuousOn_tsum (fun m => ?_) hs (fun m x hx => ?_)
  · by_cases hm : coordNum ρ N m = 0
    · simp only [hm, if_true]; exact continuousOn_const
    · simp only [hm, if_false]
      exact (φ.continuous.comp (continuous_id.mul continuous_const)).continuousOn
  · have hx' : 0 < x := lt_of_lt_of_le ha hx
    refine (hC x hx' m).trans ?_
    have hxa : x ^ (-(2 : ℝ)) ≤ a ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_nonpos ha hx (by norm_num)
    have h0 : 0 ≤ |((coordNum ρ N m : ℤ) : ℝ)| ^ (-(2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxa hC0) h0

/-! ### A coset indicator -/

theorem realMul_principal (x : ℝ) (q : ℚ) :
    (((x : ℝ), (1 : Af)) * principal q : AQ) = ((x * (q : ℝ), algebraMap ℚ Af q) : AQ) :=
  Prod.ext (by simp [principal_fst]) (by simp [principal_snd])

theorem coordNum_eq_zero_iff (ρ : ℚ) (N : ℕ) (m : ℤ) : coordNum ρ N m = 0 ↔ ρ + N * m = 0 := by
  have h := coset_point_eq ρ N m
  have hd : (ρ.den : ℝ) ≠ 0 := by exact_mod_cast ρ.den_nz
  constructor
  · intro h0
    have : ((ρ : ℝ) + N * m) = 0 := by rw [h, h0]; simp
    exact_mod_cast this
  · intro h0
    have h1 : ((ρ : ℝ) + N * m) = 0 := by exact_mod_cast h0
    rw [h] at h1
    have : ((coordNum ρ N m : ℤ) : ℝ) = 0 := by
      rcases div_eq_zero_iff.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 hd
    exact_mod_cast this

open Classical in
theorem thetaGood_coset (φ : 𝓢(ℝ, ℂ)) {N : ℕ} (hN : N ≠ 0) (ρ : ℚ) :
    ThetaGood (pureTensor φ (cosetIndicator N (algebraMap ℚ Af ρ))) := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  set g := cosetIndicator N (algebraMap ℚ Af ρ) with hg
  let e : ℤ → ℚ := fun m => ρ + N * m
  have he : Function.Injective e := by
    intro a b h
    have : (N : ℚ) * a = N * b := by simpa [e] using h
    exact_mod_cast mul_left_cancel₀ hN' this
  -- the value of the summand
  have hA : ∀ (x : ℝ) (q : ℚ), pureTensor φ g (((x : ℝ), (1 : Af)) * principal q) =
      if ∃ m : ℤ, q = ρ + N * m then φ (x * (q : ℝ)) else 0 := by
    intro x q
    rw [realMul_principal]
    simp only [pureTensor, hg, cosetIndicator]
    by_cases h : ∃ m : ℤ, q = ρ + N * m
    · rw [if_pos h, Set.indicator_of_mem
        (show algebraMap ℚ Af q ∈ {y : Af | y - algebraMap ℚ Af ρ ∈ natMulIntegral N} from
          (rat_mem_coset_iff hN ρ q).2 h)]
      simp
    · rw [if_neg h, Set.indicator_of_notMem
        (show algebraMap ℚ Af q ∉ {y : Af | y - algebraMap ℚ Af ρ ∈ natMulIntegral N} from
          fun h' => h ((rat_mem_coset_iff hN ρ q).1 h'))]
      simp
  have hzero : ∀ (x : ℝ), ∀ q ∉ Set.range e,
      pureTensor φ g (((x : ℝ), (1 : Af)) * principal q) = 0 := by
    intro x q hq
    rw [hA, if_neg]
    rintro ⟨m, hm⟩
    exact hq ⟨m, hm.symm⟩
  have hAe : ∀ (x : ℝ) (m : ℤ), pureTensor φ g (((x : ℝ), (1 : Af)) * principal (e m)) =
      φ (x * ((ρ : ℝ) + N * m)) := by
    intro x m
    rw [hA, if_pos ⟨m, rfl⟩]
    simp [e]
  -- summability
  have hsumm : ∀ x : ℝ, 0 < x →
      Summable (fun q : ℚ => pureTensor φ g (((x : ℝ), (1 : Af)) * principal q)) := by
    intro x hx
    rw [← he.summable_iff (fun q hq => hzero x q hq)]
    have hxN : x * (N : ℝ) ≠ 0 := mul_ne_zero hx.ne' hNR
    have := summable_schwartz_int (SchwartzMap.affineComp φ (x * N) hxN (x * ρ))
    refine this.congr (fun m => ?_)
    simp only [Function.comp, hAe, SchwartzMap.affineComp_apply]
    exact congrArg φ (by ring)
  have hth : ∀ x : ℝ, 0 < x →
      thetaA (pureTensor φ g) x = ∑' m : ℤ, φ (x * ((ρ : ℝ) + N * m)) := by
    intro x hx
    unfold thetaA
    rw [← he.tsum_eq (fun q hq => by
      by_contra hne
      exact hq (by simpa using hzero x q (fun h => hne (by simpa using h))))]
    exact tsum_congr (fun m => hAe x m)
  -- the value at `0`
  have hf0 : pureTensor φ g 0 = if ∃ m : ℤ, coordNum ρ N m = 0 then φ 0 else 0 := by
    have h0 : pureTensor φ g 0 = φ 0 * g 0 := by simp [pureTensor]
    rw [h0]
    have hg0 : g 0 = if ∃ m : ℤ, coordNum ρ N m = 0 then 1 else 0 := by
      simp only [hg, cosetIndicator]
      have hmem : (0 : Af) ∈ {y : Af | y - algebraMap ℚ Af ρ ∈ natMulIntegral N} ↔
          ∃ m : ℤ, coordNum ρ N m = 0 := by
        have := rat_mem_coset_iff hN ρ 0
        simp only [map_zero] at this
        simp only [Set.mem_ofPred_eq]
        rw [this]
        constructor
        · rintro ⟨m, hm⟩
          exact ⟨m, (coordNum_eq_zero_iff ρ N m).2 (by simpa using hm.symm)⟩
        · rintro ⟨m, hm⟩
          exact ⟨m, by simpa using ((coordNum_eq_zero_iff ρ N m).1 hm).symm⟩
      by_cases h : ∃ m : ℤ, coordNum ρ N m = 0
      · rw [if_pos h, Set.indicator_of_mem (hmem.2 h)]
      · rw [if_neg h, Set.indicator_of_notMem (fun h' => h (hmem.1 h'))]
    rw [hg0]
    split_ifs <;> simp
  have hdiff : ∀ x : ℝ, 0 < x →
      thetaA (pureTensor φ g) x - pureTensor φ g 0 = cosetTail φ ρ N x := by
    intro x hx
    rw [hth x hx, hf0]
    have hsa : Summable (fun m : ℤ => φ (x * ((ρ : ℝ) + N * m))) := by
      have := (he.summable_iff (fun q hq => hzero x q hq)).2 (hsumm x hx)
      exact this.congr (fun m => hAe x m)
    unfold cosetTail
    by_cases h : ∃ m : ℤ, coordNum ρ N m = 0
    · obtain ⟨m0, hm0⟩ := h
      rw [if_pos ⟨m0, hm0⟩, hsa.tsum_eq_add_tsum_ite m0]
      have h1 : (ρ : ℝ) + N * m0 = 0 := by
        have := (coordNum_eq_zero_iff ρ N m0).1 hm0
        exact_mod_cast this
      rw [h1, mul_zero]
      have h2 : ∀ m : ℤ, (if m = m0 then (0 : ℂ) else φ (x * ((ρ : ℝ) + N * m))) =
          (if coordNum ρ N m = 0 then 0 else φ (x * ((ρ : ℝ) + N * m))) := by
        intro m
        have : m = m0 ↔ coordNum ρ N m = 0 := by
          constructor
          · rintro rfl; exact hm0
          · intro hm; exact coordNum_injective hN (hm.trans hm0.symm)
        simp only [this]
      simp_rw [h2]
      ring
    · rw [if_neg h]
      have h2 : ∀ m : ℤ, (if coordNum ρ N m = 0 then (0 : ℂ) else φ (x * ((ρ : ℝ) + N * m))) =
          φ (x * ((ρ : ℝ) + N * m)) := fun m =>
        if_neg (fun hm => h ⟨m, hm⟩)
      simp_rw [h2]
      ring
  refine ⟨hsumm, fun R hR => ?_, ?_⟩
  · obtain ⟨A, hA0, hA⟩ := coset_sum_bound φ ρ hN hR
    refine ⟨A, hA0, fun x hx => ?_⟩
    rw [hdiff x hx]
    exact (hA x hx).2
  · refine continuousOn_of_forall_continuousAt fun x0 hx0 => ?_
    have hx0' : 0 < x0 := hx0
    have hc : ContinuousAt (cosetTail φ ρ N) x0 :=
      (cosetTail_continuousOn φ ρ hN (half_pos hx0')).continuousAt
        (Ici_mem_nhds (half_lt_self hx0'))
    have heq : thetaA (pureTensor φ g) =ᶠ[𝓝 x0] fun x => pureTensor φ g 0 + cosetTail φ ρ N x := by
      filter_upwards [Ioi_mem_nhds hx0'] with x hx
      have := hdiff x hx
      rw [← this]; ring
    exact (continuousAt_const.add hc).congr heq.symm

/-! ### The whole adelic Schwartz class -/

open Classical in
theorem thetaGood_pureTensor_sb (φ : 𝓢(ℝ, ℂ)) {g : Af → ℂ} (hg : IsSchwartzBruhat g) :
    ThetaGood (pureTensor φ g) := by
  obtain ⟨N, hN, huni⟩ := exists_uniform_of_isLocallyConstant hg.1 hg.2
  obtain ⟨F, hF⟩ := exists_expansion hg.2 huni
  have hsum : pureTensor φ g = ∑ cl ∈ F, (g cl.out) • pureTensor φ (cosetIndicator N cl.out) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pureTensor]
    rw [hF x.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun cl _ => by ring
  have key : ∀ cl ∈ F, ThetaGood ((g cl.out) • pureTensor φ (cosetIndicator N cl.out)) := by
    intro cl _
    obtain ⟨ρ, hρ⟩ := exists_rat_sub_mem_natMulIntegral hN cl.out
    have hc : cosetIndicator N cl.out = cosetIndicator N (algebraMap ℚ Af ρ) :=
      cosetIndicator_eq_of_sub_mem hρ
    rw [hc]
    exact thetaGood_smul _ (thetaGood_coset φ hN ρ)
  rw [hsum]
  exact Finset.sum_induction _ ThetaGood (fun f g hf hg => thetaGood_add hf hg)
    thetaGood_zero key

/-- **Every function of the adelic Schwartz class has a good orbit sum.** -/
theorem thetaGood_of_mem {f : AQ → ℂ} (hf : f ∈ AdelicSchwartz) : ThetaGood f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨φ, g, hg, rfl⟩ := hf
    exact thetaGood_pureTensor_sb φ hg
  | zero => exact thetaGood_zero
  | add f g _ _ hf hg => exact thetaGood_add hf hg
  | smul k f _ hf => exact thetaGood_smul k hf

/-! ### The functional equation of the orbit sum -/

/-- **`θ_f(1/x) = x · θ_{𝓕f}(x)`** for `f ∈ AdelicSchwartz`: `adelicPoissonScaled` at the idele `(1/x, 1)`. -/
theorem thetaA_feq {f : AQ → ℂ} (hf : f ∈ AdelicSchwartz) {x : ℝ} (hx : 0 < x) :
    thetaA f (1 / x) = (x : ℂ) * thetaA (adelicFourier f) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hx1 : 1 / x ≠ 0 := one_div_ne_zero hx0
  have hP := adelicPoissonScaled f hf (realIdele (1 / x) hx1)
  rw [ideleNorm_realIdele, abs_of_pos (one_div_pos.2 hx)] at hP
  have hinv : (realIdele (1 / x) hx1)⁻¹ = realIdele x hx0 := by
    ext <;> simp [realIdele]
  rw [hinv, ideleToAdele_realIdele, ideleToAdele_realIdele] at hP
  unfold thetaA
  rw [hP]
  field_simp

theorem thetaA_sub_isBigO {f : AQ → ℂ} (hf : ThetaGood f) (r : ℝ) :
    (fun x : ℝ => thetaA f x - f 0) =O[atTop] (fun x : ℝ => x ^ r) := by
  set R : ℕ := max 2 ⌈-r⌉₊ with hR
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRr : -(R : ℝ) ≤ r := by
    have : -r ≤ (⌈-r⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈-r⌉₊ : ℝ) ≤ R := by exact_mod_cast le_max_right 2 ⌈-r⌉₊
    linarith
  obtain ⟨A, hA0, hA⟩ := hf.2.1 R hR2
  refine IsBigO.of_bound A ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  refine (hA x hx0).trans ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le r)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hRr) hA0

/-- **The weak FE-pair of an adelic Schwartz function**: `f = θ_f`, `g = θ_{𝓕f}`, `k = 1`, `ε = 1`,
`f₀ = f(0)`, `g₀ = 𝓕f(0)`. -/
noncomputable def thetaPairA (f : AQ → ℂ) (hf : f ∈ AdelicSchwartz) : WeakFEPair ℂ where
  f := thetaA f
  g := thetaA (adelicFourier f)
  k := 1
  ε := 1
  f₀ := f 0
  g₀ := adelicFourier f 0
  hf_int := (thetaGood_of_mem hf).2.2.locallyIntegrableOn measurableSet_Ioi
  hg_int := (thetaGood_of_mem (adelicFourier_mem hf)).2.2.locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := one_ne_zero
  h_feq := fun x hx => by
    have := thetaA_feq hf hx
    simpa [Real.rpow_one] using this
  hf_top := thetaA_sub_isBigO (thetaGood_of_mem hf)
  hg_top := thetaA_sub_isBigO (thetaGood_of_mem (adelicFourier_mem hf))

/-- The Mellin transform of `θ_f − f(0)` is the Tate zeta integral of `f`. -/
theorem tateZeta_eq_mellin_thetaA (f : AQ → ℂ) (s : ℂ) :
    GlobalTate.Zeta.tateZeta f s = mellin (fun x => thetaA f x - f 0) s := rfl

/-- The continued Tate zeta function of `f ∈ AdelicSchwartz` (`Λ` of `thetaPairA f`). -/
noncomputable def tateLambdaA (f : AQ → ℂ) (hf : f ∈ AdelicSchwartz) : ℂ → ℂ := (thetaPairA f hf).Λ

/-- The continued Tate zeta function of `𝓕f` (`Λ` of the symmetric pair). -/
noncomputable def tateLambdaDualA (f : AQ → ℂ) (hf : f ∈ AdelicSchwartz) : ℂ → ℂ :=
  (thetaPairA f hf).symm.Λ

/-- **Continuation:** for `Re s > 1`, `Z(f, s) = Λ_f(s)`. -/
theorem tateZeta_eq_tateLambdaA {f : AQ → ℂ} (hf : f ∈ AdelicSchwartz) {s : ℂ} (hs : 1 < s.re) :
    GlobalTate.Zeta.tateZeta f s = tateLambdaA f hf s := by
  have h := (thetaPairA f hf).hasMellin (s := s) (by simpa [thetaPairA] using hs)
  rw [tateZeta_eq_mellin_thetaA]
  exact h.2

theorem tateZeta_dual_eq_tateLambdaDualA {f : AQ → ℂ} (hf : f ∈ AdelicSchwartz) {s : ℂ}
    (hs : 1 < s.re) :
    GlobalTate.Zeta.tateZeta (adelicFourier f) s = tateLambdaDualA f hf s := by
  have h := (thetaPairA f hf).symm.hasMellin (s := s) (by simpa [thetaPairA] using hs)
  rw [tateZeta_eq_mellin_thetaA]
  exact h.2

/-- **Functional equation:** `Λ_f(1 − s) = Λ_{𝓕f}(s)`. -/
theorem tateLambdaA_functional_equation {f : AQ → ℂ} (hf : f ∈ AdelicSchwartz) (s : ℂ) :
    tateLambdaA f hf (1 - s) = tateLambdaDualA f hf s := by
  have h := (thetaPairA f hf).functional_equation s
  simpa [tateLambdaA, tateLambdaDualA, thetaPairA] using h

/-- **The pole terms are explicit:** `Λ_f(s) = Λ₀(s) − f(0)/s − 𝓕f(0)/(1 − s)` with `Λ₀` entire. -/
theorem tateLambdaA_eq {f : AQ → ℂ} (hf : f ∈ AdelicSchwartz) (s : ℂ) :
    tateLambdaA f hf s = (thetaPairA f hf).Λ₀ s - f 0 / s - adelicFourier f 0 / (1 - s) := by
  simp [tateLambdaA, WeakFEPair.Λ, thetaPairA, div_eq_inv_mul]

theorem differentiable_tateLambdaA₀ {f : AQ → ℂ} (hf : f ∈ AdelicSchwartz) :
    Differentiable ℂ (thetaPairA f hf).Λ₀ :=
  (thetaPairA f hf).differentiable_Λ₀

theorem differentiableAt_tateLambdaA {f : AQ → ℂ} (hf : f ∈ AdelicSchwartz) {s : ℂ} (h0 : s ≠ 0)
    (h1 : s ≠ 1) : DifferentiableAt ℂ (tateLambdaA f hf) s :=
  (thetaPairA f hf).differentiableAt_Λ (Or.inl h0) (Or.inl (by simpa [thetaPairA] using h1))

/-- The residue at `s = 1` is `𝓕f(0)`. -/
theorem tateLambdaA_residue_one {f : AQ → ℂ} (hf : f ∈ AdelicSchwartz) :
    Tendsto (fun s : ℂ => (s - 1) * tateLambdaA f hf s) (𝓝[≠] 1) (𝓝 (adelicFourier f 0)) := by
  have h := (thetaPairA f hf).Λ_residue_k
  simpa [thetaPairA, tateLambdaA] using h

/-- The residue at `s = 0` is `−f(0)`. -/
theorem tateLambdaA_residue_zero {f : AQ → ℂ} (hf : f ∈ AdelicSchwartz) :
    Tendsto (fun s : ℂ => s * tateLambdaA f hf s) (𝓝[≠] 0) (𝓝 (-f 0)) := by
  have h := (thetaPairA f hf).Λ_residue_zero
  simpa [thetaPairA, tateLambdaA] using h

/-- On `φ ⊗ 1_{∏ℤ_v}` the orbit sum is the theta function of `TateGlobalFE`. -/
theorem thetaA_pureTensor_intIndicator (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : x ≠ 0) :
    thetaA (pureTensor φ intIndicator) x = theta φ x := by
  have h := tsum_pureTensor_realIdele φ hx
  rw [ideleToAdele_realIdele] at h
  exact h

end GlobalTate.General

#print axioms GlobalTate.General.thetaGood_coset
#print axioms GlobalTate.General.thetaGood_of_mem
#print axioms GlobalTate.General.thetaA_feq
#print axioms GlobalTate.General.thetaPairA
#print axioms GlobalTate.General.tateZeta_eq_tateLambdaA
#print axioms GlobalTate.General.tateZeta_dual_eq_tateLambdaDualA
#print axioms GlobalTate.General.tateLambdaA_functional_equation
#print axioms GlobalTate.General.tateLambdaA_eq
#print axioms GlobalTate.General.differentiableAt_tateLambdaA
#print axioms GlobalTate.General.tateLambdaA_residue_one
#print axioms GlobalTate.General.tateLambdaA_residue_zero
#print axioms GlobalTate.General.thetaA_pureTensor_intIndicator
