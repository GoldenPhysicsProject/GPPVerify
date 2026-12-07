/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.DigammaVerticalBound
import GppVerify.RiemannHypothesis.ArchimedeanEdgeIdentification
import GppVerify.RiemannHypothesis.DigammaQuarterSech
import GppVerify.RiemannHypothesis.ArchimedeanScatteringRatio

/-!
# The lattice edge, archimedean half: the `σ → 0⁺` pairing

The lattice-side time delay at `Re Δ = 1 + σ` splits as `lamLog = g_∞ + ζ'/ζ`. This module treats the
archimedean part: `archPair σ τ = g_∞(1 + σ + iτ) + g_∞(1 + σ − iτ)`, with
`g_∞(s) = −½ log π + ½ ψ(s/2)`.

* `digamma_strip_bound`: a uniform bound `‖ψ(s)‖ ≤ B + C |Im s|` on the strip `Re s ∈ [½, 1]`.
  For `|Im s| ≥ 1` it is `GppDigammaVertical.norm_digamma_le` (`ψ = O(log |Im s|)`) with
  `log (x + 1) ≤ x`; for `|Im s| ≤ 1` it is compactness of the box and continuity of `ψ` on `Re s > 0`
  (`continuousAt_digamma`, through `Γ` analytic there).
* `norm_archPair_le`: `‖archPair σ τ‖ ≤ K (4 + |τ|)` for `σ ∈ [0, 1]`.
* `arch_pairing_tendsto`: for `g` in the test class, `∫ ĝ(τ) archPair σ τ dτ → ∫ ĝ(τ) archPair 0 τ dτ`
  as `σ → 0⁺`, by dominated convergence against `K (4 + |τ|) ‖ĝ(τ)‖`
  (`GppArchimedeanId.integrable_weight_hline`).
* `archPair_zero`: `archPair 0 τ = −log π + Re ψ(½ + iτ/2)` (via `ψ(z̄) = conj ψ(z)`).
* `arch_pairing_zero_eq`: for even `g`, `(1/2π) ∫ ĝ(τ) archPair 0 τ dτ = archimedeanTerm (foldMap g)`,
  from `GppArchimedeanEdge.archimedeanTerm_foldMap_even`.

Not here: the prime half (`LatticeEdgePrimePairing`), the pole compensator, and the assembly against
`weilForm`. No `sorry`, no axiom.
-/

open Complex Set MeasureTheory Filter Topology GppMeyerSpectralWeil GppArchimedeanId GppExplicitFormulaE1

namespace GppLatticeEdge

lemma notNegNat_of_re_pos {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -(m : ℂ) := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma analyticAt_Gamma_of_re_pos {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Complex.Gamma s := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) (fun z hz => ?_) (hU.mem_nhds hs)
  exact (Complex.differentiableAt_Gamma z (notNegNat_of_re_pos hz)).differentiableWithinAt

/-- `ψ` is continuous on `Re s > 0`. -/
lemma continuousAt_digamma {s : ℂ} (hs : 0 < s.re) : ContinuousAt Complex.digamma s := by
  have h : Complex.digamma = fun w => deriv Complex.Gamma w / Complex.Gamma w := by
    funext w
    rw [Complex.digamma_def, logDeriv_apply]
  rw [h]
  have han := analyticAt_Gamma_of_re_pos hs
  exact han.deriv.continuousAt.div han.continuousAt (Complex.Gamma_ne_zero (notNegNat_of_re_pos hs))


/-- `ψ` is bounded on the box `Re s ∈ [½, 1]`, `|Im s| ≤ 1`. -/
lemma digamma_bounded_box : ∃ B : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → |s.im| ≤ 1 →
    ‖Complex.digamma s‖ ≤ B := by
  have hK : IsCompact ((Set.Icc (1 / 2 : ℝ) 1) ×ℂ (Set.Icc (-1 : ℝ) 1)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn Complex.digamma ((Set.Icc (1 / 2 : ℝ) 1) ×ℂ (Set.Icc (-1 : ℝ) 1)) := by
    intro s hs
    have : 0 < s.re := by
      have := hs.1.1
      linarith
    exact (continuousAt_digamma this).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨B, fun s h1 h2 h3 => hB s ⟨⟨h1, h2⟩, ?_, ?_⟩⟩ <;> [skip; skip]
  all_goals first | exact (abs_le.mp h3).1 | exact (abs_le.mp h3).2


/-- Uniform linear bound for `ψ` on `Re s ∈ [½, 1]`: `‖ψ(s)‖ ≤ B + C |Im s|`. -/
lemma digamma_strip_bound : ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 →
    ‖Complex.digamma s‖ ≤ B + C * |s.im| := by
  obtain ⟨B0, hB0⟩ := digamma_bounded_box
  obtain ⟨C0, hC0⟩ := GppDigammaVertical.norm_digamma_le 1 zero_le_one
  refine ⟨max B0 0, max C0 0, le_max_right _ _, le_max_right _ _, fun s h1 h2 => ?_⟩
  by_cases hs : |s.im| ≤ 1
  · exact (hB0 s h1 h2 hs).trans ((le_max_left _ _).trans (by
      have : 0 ≤ max C0 0 * |s.im| := mul_nonneg (le_max_right _ _) (abs_nonneg _)
      linarith))
  · rw [not_le] at hs
    have hre : |s.re| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; exact h2
    have h := hC0 s hre hs.le
    have hlog : Real.log (|s.im| + 1) ≤ |s.im| := by
      have := Real.log_le_sub_one_of_pos (show 0 < |s.im| + 1 by positivity)
      linarith
    have hC : C0 * Real.log (|s.im| + 1) ≤ max C0 0 * |s.im| := by
      have hL : 0 ≤ Real.log (|s.im| + 1) := Real.log_nonneg (by linarith)
      calc C0 * Real.log (|s.im| + 1) ≤ max C0 0 * Real.log (|s.im| + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hL
        _ ≤ max C0 0 * |s.im| := mul_le_mul_of_nonneg_left hlog (le_max_right _ _)
    have : 0 ≤ max B0 0 := le_max_right _ _
    linarith


/-- The archimedean pair `g_∞(1+σ+iτ) + g_∞(1+σ−iτ)` at height `Re Δ = 1 + σ`. -/
noncomputable def archPair (σ τ : ℝ) : ℂ :=
  GppArchimedeanScattering.gInf (1 + (σ : ℂ) + τ * Complex.I) +
    GppArchimedeanScattering.gInf (1 + (σ : ℂ) - τ * Complex.I)

lemma re_half_arg (σ τ : ℝ) (sg : ℝ) :
    (((1 + (σ : ℂ) + sg * τ * Complex.I)) / 2).re = (1 + σ) / 2 := by
  simp

lemma continuousAt_digamma_arg (σ τ : ℝ) (hσ : 0 ≤ σ) (sg : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => Complex.digamma ((1 + (p.1 : ℂ) + sg * (p.2 : ℂ) * Complex.I) / 2)) (σ, τ) := by
  have hre : 0 < ((1 + (σ : ℂ) + sg * τ * Complex.I) / 2).re := by
    rw [re_half_arg]; linarith
  have hpath : Continuous (fun p : ℝ × ℝ => (1 + (p.1 : ℂ) + sg * (p.2 : ℂ) * Complex.I) / 2) := by
    fun_prop
  exact ContinuousAt.comp (f := fun p : ℝ × ℝ => (1 + (p.1 : ℂ) + sg * (p.2 : ℂ) * Complex.I) / 2)
    (x := (σ, τ)) (continuousAt_digamma hre) hpath.continuousAt

lemma norm_archPair_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ σ τ : ℝ, 0 ≤ σ → σ ≤ 1 →
    ‖archPair σ τ‖ ≤ K * (4 + |τ|) := by
  obtain ⟨B, C, hB, hC, h⟩ := digamma_strip_bound
  refine ⟨‖Complex.log (Real.pi : ℂ)‖ + B + C, by positivity, fun σ τ hσ hσ1 => ?_⟩
  have hs : ∀ sg : ℝ, |sg| = 1 → ‖Complex.digamma ((1 + (σ : ℂ) + sg * τ * Complex.I) / 2)‖ ≤ B + C * (|τ| / 2) := by
    intro sg hsg
    have hre : ((1 + (σ : ℂ) + sg * τ * Complex.I) / 2).re = (1 + σ) / 2 := re_half_arg σ τ sg
    have him : |((1 + (σ : ℂ) + sg * τ * Complex.I) / 2).im| = |τ| / 2 := by
      have : ((1 + (σ : ℂ) + sg * τ * Complex.I) / 2).im = sg * τ / 2 := by simp
      rw [this, abs_div, abs_mul, hsg, one_mul]; simp
    have := h _ (by rw [hre]; linarith) (by rw [hre]; linarith)
    rwa [him] at this
  have hg : ∀ sg : ℝ, |sg| = 1 →
      ‖GppArchimedeanScattering.gInf (1 + (σ : ℂ) + sg * τ * Complex.I)‖ ≤
        (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ + (1 / 2) * (B + C * (|τ| / 2)) := by
    intro sg hsg
    unfold GppArchimedeanScattering.gInf
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖-(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)‖ = (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ := by
      rw [norm_mul, norm_neg]; simp
    have h2 : ‖(1 / 2 : ℂ) * Complex.digamma ((1 + (σ : ℂ) + sg * τ * Complex.I) / 2)‖ ≤
        (1 / 2) * (B + C * (|τ| / 2)) := by
      rw [norm_mul]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (hs sg hsg) (by norm_num)
    linarith
  have hp' : ‖GppArchimedeanScattering.gInf (1 + (σ : ℂ) + τ * Complex.I)‖ ≤
      (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ + (1 / 2) * (B + C * (|τ| / 2)) := by
    have := hg 1 (by simp)
    simpa using this
  have hm' : ‖GppArchimedeanScattering.gInf (1 + (σ : ℂ) - τ * Complex.I)‖ ≤
      (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ + (1 / 2) * (B + C * (|τ| / 2)) := by
    have := hg (-1) (by simp)
    have e : (1 + (σ : ℂ) + ((-1 : ℝ) : ℂ) * τ * Complex.I) = 1 + (σ : ℂ) - τ * Complex.I := by
      push_cast; ring
    rwa [e] at this
  unfold archPair
  refine (norm_add_le _ _).trans ?_
  have hτ : 0 ≤ |τ| := abs_nonneg τ
  have hlogn : 0 ≤ ‖Complex.log (Real.pi : ℂ)‖ := norm_nonneg _
  nlinarith [mul_nonneg hB hτ, mul_nonneg hC hτ, mul_nonneg hlogn hτ]


lemma continuousAt_digamma_plus (σ τ : ℝ) (hσ : 0 ≤ σ) :
    ContinuousAt (fun p : ℝ × ℝ => Complex.digamma ((1 + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / 2)) (σ, τ) := by
  have hre : 0 < ((1 + (σ : ℂ) + (τ : ℂ) * Complex.I) / 2).re := by simp; linarith
  have hpath : Continuous (fun p : ℝ × ℝ => (1 + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / 2) := by fun_prop
  exact ContinuousAt.comp (f := fun p : ℝ × ℝ => (1 + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / 2)
    (x := (σ, τ)) (continuousAt_digamma hre) hpath.continuousAt

lemma continuousAt_digamma_minus (σ τ : ℝ) (hσ : 0 ≤ σ) :
    ContinuousAt (fun p : ℝ × ℝ => Complex.digamma ((1 + (p.1 : ℂ) - (p.2 : ℂ) * Complex.I) / 2)) (σ, τ) := by
  have hre : 0 < ((1 + (σ : ℂ) - (τ : ℂ) * Complex.I) / 2).re := by simp; linarith
  have hpath : Continuous (fun p : ℝ × ℝ => (1 + (p.1 : ℂ) - (p.2 : ℂ) * Complex.I) / 2) := by fun_prop
  exact ContinuousAt.comp (f := fun p : ℝ × ℝ => (1 + (p.1 : ℂ) - (p.2 : ℂ) * Complex.I) / 2)
    (x := (σ, τ)) (continuousAt_digamma hre) hpath.continuousAt

lemma continuousAt_archPair (σ τ : ℝ) (hσ : 0 ≤ σ) :
    ContinuousAt (fun p : ℝ × ℝ => archPair p.1 p.2) (σ, τ) := by
  unfold archPair GppArchimedeanScattering.gInf
  exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_digamma_plus σ τ hσ))).add
    (continuousAt_const.add (continuousAt_const.mul (continuousAt_digamma_minus σ τ hσ)))

/-- **The archimedean pairing is continuous at `σ = 0`** (dominated convergence with the
`O(log)` digamma bound on the strip `Re s ∈ [½, 1]`). -/
theorem arch_pairing_tendsto {g : ℝ → ℝ} (hg : IsTestFunction g) :
    Tendsto (fun σ : ℝ => ∫ τ : ℝ, hline g τ * archPair σ τ) (𝓝[>] 0)
      (𝓝 (∫ τ : ℝ, hline g τ * archPair 0 τ)) := by
  obtain ⟨K, hK0, hK⟩ := norm_archPair_le
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ : ℝ => K * ((4 + |τ|) * ‖hline g τ‖)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ0 : 0 ≤ σ := le_of_lt hσ
    have hc : Continuous (fun τ : ℝ => hline g τ * archPair σ τ) := by
      refine (hline_continuous hg).mul (continuous_iff_continuousAt.2 fun τ => ?_)
      exact ContinuousAt.comp (f := fun τ : ℝ => ((σ, τ) : ℝ × ℝ)) (x := τ)
        (continuousAt_archPair σ τ hσ0) (by fun_prop : Continuous fun τ : ℝ => ((σ, τ) : ℝ × ℝ)).continuousAt
    exact hc.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
    refine ae_of_all _ fun τ => ?_
    rw [norm_mul]
    have := hK σ τ hσ.1.le hσ.2.le
    calc ‖hline g τ‖ * ‖archPair σ τ‖ ≤ ‖hline g τ‖ * (K * (4 + |τ|)) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = K * ((4 + |τ|) * ‖hline g τ‖) := by ring
  · exact (integrable_weight_hline hg).const_mul K
  · refine ae_of_all _ fun τ => ?_
    have h1 : ContinuousAt (fun σ : ℝ => archPair σ τ) 0 :=
      ContinuousAt.comp (f := fun σ : ℝ => ((σ, τ) : ℝ × ℝ)) (x := 0)
        (continuousAt_archPair 0 τ le_rfl) (by fun_prop : Continuous fun σ : ℝ => ((σ, τ) : ℝ × ℝ)).continuousAt
    exact (h1.tendsto.mono_left nhdsWithin_le_nhds).const_mul (hline g τ)


/-- At `σ = 0` the archimedean pair is real: `g_∞(1+iτ) + g_∞(1−iτ) = −log π + Re ψ(½ + iτ/2)`. -/
lemma archPair_zero (τ : ℝ) :
    archPair 0 τ = ((-Real.log Real.pi + (Complex.digamma ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I)).re : ℝ) : ℂ) := by
  have hp : ∀ m : ℕ, ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I) ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hconj := GppDigammaQuarterSech.digamma_conj hp
  have e1 : (1 + ((0 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) / 2 = (1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I := by
    push_cast; ring
  have e2 : (1 + ((0 : ℝ) : ℂ) - (τ : ℂ) * Complex.I) / 2 =
      (starRingEnd ℂ) ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I) := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one, map_ofNat]
    push_cast; ring
  unfold archPair GppArchimedeanScattering.gInf
  rw [e1, e2, hconj]
  have : Complex.digamma ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I) +
      (starRingEnd ℂ) (Complex.digamma ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I)) =
      ((2 * (Complex.digamma ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  have hlog : Complex.log (Real.pi : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log Real.pi_pos.le]
  rw [hlog]
  generalize Complex.digamma ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I) = w at this ⊢
  push_cast at this ⊢
  linear_combination (1 / 2 : ℂ) * this


open GppArchimedeanEdge in
/-- **The `σ = 0` archimedean pairing is the archimedean term of the folded test function.**
For even `g` in the test class, `(1/2π) ∫ ĝ(τ)(g_∞(1+iτ) + g_∞(1−iτ)) dτ = archimedeanTerm (foldMap g)`. -/
theorem arch_pairing_zero_eq {g : ℝ → ℝ} (hg : IsTestFunction g) (hev : ∀ u, g (-u) = g u) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ τ : ℝ, hline g τ * archPair 0 τ =
      ((GppArchimedeanFloor.archimedeanTerm (GppEdgeLineFold.foldMap g) : ℝ) : ℂ) := by
  have hreal : ∀ τ : ℝ, hline g τ = (((hline g τ).re : ℝ) : ℂ) := fun τ =>
    Complex.ext (by simp) (by simp [hline_im_eq_zero hev τ])
  have hI1 : Integrable (fun τ : ℝ => (hline g τ).re) := (hline_integrable hg).re
  have hI2 : Integrable (fun τ : ℝ => (hline g τ).re *
      (Complex.digamma ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I)).re) := by
    have h := (integrable_hline_mul_digamma_edge hg).re
    refine h.congr (ae_of_all _ fun τ => ?_)
    simp only [RCLike.re_to_complex, Complex.mul_re, hline_im_eq_zero hev τ, zero_mul, sub_zero]
  have hint0 : ∫ τ : ℝ, (hline g τ).re = 2 * Real.pi * g 0 := by
    have h := integral_hline hg
    have hr := congrArg Complex.re h
    have hI := integral_re (hline_integrable hg)
    simp only [RCLike.re_to_complex] at hI
    rw [← hI] at hr
    simpa using hr
  have e : ∀ τ : ℝ, hline g τ * archPair 0 τ =
      (((hline g τ).re * (-Real.log Real.pi + (Complex.digamma ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I)).re) : ℝ) : ℂ) := by
    intro τ
    rw [archPair_zero]
    nth_rewrite 1 [hreal τ]
    push_cast; ring
  simp_rw [e]
  rw [integral_complex_ofReal]
  have hsplit : ∫ τ : ℝ, (hline g τ).re * (-Real.log Real.pi +
      (Complex.digamma ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I)).re) =
      (-Real.log Real.pi) * (2 * Real.pi * g 0) + ∫ τ : ℝ, (hline g τ).re *
        (Complex.digamma ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I)).re := by
    have e2 : ∀ τ : ℝ, (hline g τ).re * (-Real.log Real.pi +
        (Complex.digamma ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I)).re) =
        (-Real.log Real.pi) * (hline g τ).re + (hline g τ).re *
          (Complex.digamma ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I)).re := fun τ => by ring
    simp_rw [e2]
    rw [integral_add (hI1.const_mul _) hI2, integral_const_mul, hint0]
  rw [hsplit, archimedeanTerm_foldMap_even hg hev]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  generalize (∫ τ : ℝ, (hline g τ).re *
    (Complex.digamma ((1 / 2 : ℂ) + (τ / 2 : ℝ) * Complex.I)).re) = J
  push_cast
  field_simp

end GppLatticeEdge

#print axioms GppLatticeEdge.continuousAt_digamma
#print axioms GppLatticeEdge.norm_archPair_le
#print axioms GppLatticeEdge.arch_pairing_tendsto
#print axioms GppLatticeEdge.arch_pairing_zero_eq
