/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ArchimedeanIdentification
import GppVerify.RiemannHypothesis.EdgeLineFold

/-!
# The edge identification: the archimedean term of the folded test function

The archimedean half of the `e_corr` assembly. For a test function `g` (`C^∞`, compact support),
the fold `foldMap g = e^{-|u|/2} g` of `GppEdgeLineFold` is Lipschitz, not smooth, at `u = 0`, so
`GppArchimedeanId.archimedean_identification` does not apply to it as stated. This module avoids
the kink entirely.

**The algebra.** `archimedeanTerm r` integrates over `u > 0` only, with the integrand
`(e^{-2u} r(0) - e^{-u/2} r(u))/(1 - e^{-2u})`. For `r = foldMap g` and `u > 0`,
`e^{-u/2} · (foldMap g)(u) = e^{-u} g(u)`, and `(foldMap g)(0) = g(0)`. So `archimedeanTerm
(foldMap g)` is, with no Fourier analysis, the *edge* term of the smooth `g` itself: the same
integral with `e^{-u/2}` replaced by `e^{-u}`.

**The identification.** The edge term is the digamma line integral on `Re z = ½` instead of `¼`:
`archimedean_edge_identification`:
`(1/2π) ∫ ĝ(r) ψ(½ + i r/2) dr = archimedeanTerm (foldMap g) + g(0) log π`, `ĝ = hline g`.
This is `GppArchimedeanId.archimedean_identification` with the shift `¼ → ½`: the same Gauss integral
for `ψ`, Fubini in `(r, t)`, and Fourier inversion at `t/2`. The shifted lemmas are
`norm_K_le_edge`, `inner_integral_edge`, `integrable_prod_edge` and `archimedean_edge_identification`;
everything about `hline` (continuity, integrability, inversion, decay) is reused unchanged from
`GppArchimedeanId`. The kernel bound keeps the weaker exponential `e^{-t/4}`, which suffices.

**The line form.** For even `g`, `ĝ` is real (`hline_im_eq_zero`), and
`archimedeanTerm_foldMap_even`:
`archimedeanTerm (foldMap g) = -g(0) log π + (1/2π) ∫ ĝ(τ) Re ψ(½ + iτ/2) dτ`.
By `GppDigammaCauchy.conv_rhoBar` this is the Poisson smoothing, by `κ_{1/2}`, of the line form with
`Re ψ(¼ + iτ/2)`; that is an independent check, not used here.

Not here: the pole half, the lattice side `Q_lattice`, and the assembly against `weilForm`. No `sorry`,
no axiom.
-/

open Complex Set MeasureTheory FourierTransform SchwartzMap GppMeyerSpectralWeil GppExplicitFormulaE1
  GppArchimedeanId

namespace GppArchimedeanEdge

/-- Edge version: for `z = 1/2 + i r/2` the kernel is bounded by `(4 + |r|) e^{1/4} e^{-t/4}`, uniformly in `t > 0`. -/
theorem norm_K_le_edge (r : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖K ((1 / 2 : ℂ) + (r / 2 : ℝ) * Complex.I) t‖ ≤ (4 + |r|) * Real.exp (1 / 4) * Real.exp (-t / 4) := by
  set z : ℂ := (1 / 2 : ℂ) + (r / 2 : ℝ) * Complex.I with hz
  have hzre : z.re = 1 / 2 := by simp [hz]
  have hznorm : ‖z‖ ≤ 1 / 2 + |r| / 2 := by
    calc ‖z‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖((r / 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 / 2 + |r| / 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
        simp
  have hden : 0 < 1 - Real.exp (-t) := by
    have := Real.exp_lt_exp.2 (by linarith : -t < 0)
    rw [Real.exp_zero] at this
    linarith
  have hdenC : ‖1 - Complex.exp (-(t : ℂ))‖ = 1 - Real.exp (-t) := by
    have : (1 : ℂ) - Complex.exp (-(t : ℂ)) = ((1 - Real.exp (-t) : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    rw [this, Complex.norm_real, Real.norm_of_nonneg hden.le]
  have hbase : 1 ≤ Real.exp (1 / 4) * Real.exp (-t / 4) ∨ 1 ≤ t := by
    by_cases h1 : t < 1
    · left
      rw [← Real.exp_add]
      apply Real.one_le_exp
      linarith
    · right; linarith
  unfold K
  rw [norm_div, hdenC]
  rcases le_or_gt 1 t with h1 | h1
  · -- large t
    have hnum : ‖Complex.exp (-(t : ℂ)) - Complex.exp (-z * t)‖ ≤ 2 * Real.exp (-t / 4) := by
      refine (norm_sub_le _ _).trans ?_
      have e1 : ‖Complex.exp (-(t : ℂ))‖ = Real.exp (-t) := by
        rw [Complex.norm_exp]; simp
      have e2 : ‖Complex.exp (-z * t)‖ = Real.exp (-t / 2) := by
        rw [Complex.norm_exp]
        congr 1
        simp [hzre]
        ring
      rw [e1, e2]
      have : Real.exp (-t) ≤ Real.exp (-t / 4) := Real.exp_le_exp.2 (by linarith)
      have : Real.exp (-t / 2) ≤ Real.exp (-t / 4) := Real.exp_le_exp.2 (by linarith)
      linarith
    have hd2 : 1 / 2 ≤ 1 - Real.exp (-t) := by
      have h2 : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have h3 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      linarith
    rw [div_le_iff₀ hden]
    have he : 1 ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
    have hr : 0 ≤ |r| := abs_nonneg r
    have hep : 0 < Real.exp (-t / 4) := Real.exp_pos _
    have hA : 4 ≤ (4 + |r|) * Real.exp (1 / 4) := by nlinarith
    have h5 : 4 * Real.exp (-t / 4) * (1 / 2) ≤
        (4 + |r|) * Real.exp (1 / 4) * Real.exp (-t / 4) * (1 - Real.exp (-t)) := by
      have h6 : 4 * Real.exp (-t / 4) ≤ (4 + |r|) * Real.exp (1 / 4) * Real.exp (-t / 4) :=
        mul_le_mul_of_nonneg_right hA hep.le
      calc 4 * Real.exp (-t / 4) * (1 / 2) ≤
          (4 + |r|) * Real.exp (1 / 4) * Real.exp (-t / 4) * (1 / 2) := by gcongr
        _ ≤ _ := by gcongr
    linarith
  · -- small t
    have hnum : ‖Complex.exp (-(t : ℂ)) - Complex.exp (-z * t)‖ ≤
        ‖z‖ * t + (1 - Real.exp (-t)) := by
      have e : Complex.exp (-(t : ℂ)) - Complex.exp (-z * t) =
          (1 - Complex.exp (-z * t)) - (1 - Complex.exp (-(t : ℂ))) := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have h2 : ‖1 - Complex.exp (-z * t)‖ ≤ ‖z‖ * t := by
        have := GppDigammaIntegral.norm_one_sub_exp_neg_le (w := z * t) (by simpa [hzre] using by positivity)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] at this
        simpa [neg_mul] using this
      rw [hdenC]
      linarith
    have hd2 : t / 2 ≤ 1 - Real.exp (-t) := by
      have h3 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have h4 : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
      have h5 : Real.exp (-t) ≤ 1 - t / 2 := by
        rw [h4]
        have h6 : (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ (by positivity) h3
        have h7 : (1 + t)⁻¹ ≤ 1 - t / 2 := by
          rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      linarith
    rw [div_le_iff₀ hden]
    have hAE : 1 ≤ Real.exp (1 / 4) * Real.exp (-t / 4) := by
      rcases hbase with h | h
      · exact h
      · linarith
    have hr : 0 ≤ |r| := abs_nonneg r
    have hD : 0 < 1 - Real.exp (-t) := hden
    have h8 : ‖z‖ * t ≤ (1 + |r|) * (1 - Real.exp (-t)) := by
      have : t ≤ 2 * (1 - Real.exp (-t)) := by linarith
      calc ‖z‖ * t ≤ ‖z‖ * (2 * (1 - Real.exp (-t))) := by gcongr
        _ ≤ (2 * (1 / 2 + |r| / 2)) * (1 - Real.exp (-t)) := by nlinarith [norm_nonneg z]
        _ = (1 + |r|) * (1 - Real.exp (-t)) := by ring
    have h9 : (4 + |r|) * 1 * (1 - Real.exp (-t)) ≤
        (4 + |r|) * (Real.exp (1 / 4) * Real.exp (-t / 4)) * (1 - Real.exp (-t)) := by
      gcongr
    nlinarith



/-- Edge version: the `r`-integral of the kernel against `h` at a fixed height `t > 0`. -/
theorem inner_integral_edge {g : ℝ → ℝ} (hg : IsTestFunction g) {t : ℝ} (ht : 0 < t) :
    ∫ r : ℝ, hline g r * K ((1 / 2 : ℂ) + (r / 2 : ℝ) * Complex.I) t =
      ((2 * Real.pi : ℝ) : ℂ) *
        ((Complex.exp (-(t : ℂ)) * (g 0 : ℂ) - Complex.exp (-(t : ℂ) / 2) * (g (t / 2) : ℂ)) /
          (1 - Complex.exp (-(t : ℂ)))) := by
  have hD : (1 - Complex.exp (-(t : ℂ))) ≠ 0 := by
    intro h
    have h1 : Complex.exp (-(t : ℂ)) = 1 := by linear_combination -h
    have hr : ‖Complex.exp (-(t : ℂ))‖ < 1 := by
      rw [Complex.norm_exp]
      have := Real.exp_lt_exp.2 (by linarith : -t < 0)
      simpa using this
    rw [h1] at hr
    simp at hr
  have hK : ∀ r : ℝ, hline g r * K ((1 / 2 : ℂ) + (r / 2 : ℝ) * Complex.I) t =
      (Complex.exp (-(t : ℂ)) * hline g r -
        Complex.exp (-(t : ℂ) / 2) * (Complex.exp (-(Complex.I * r * ((t / 2 : ℝ) : ℂ))) * hline g r)) /
        (1 - Complex.exp (-(t : ℂ))) := by
    intro r
    unfold K
    have e : Complex.exp (-((1 / 2 : ℂ) + (r / 2 : ℝ) * Complex.I) * t) =
        Complex.exp (-(t : ℂ) / 2) * Complex.exp (-(Complex.I * r * ((t / 2 : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    ring
  simp_rw [hK]
  rw [integral_div, integral_sub ((hline_integrable hg).const_mul _)
    ((integrable_exp_mul_hline hg (t / 2)).const_mul _), integral_const_mul, integral_const_mul]
  have h0 := inversion hg 0
  have h1 := inversion hg (t / 2)
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at h0
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  have i0 : ∫ r : ℝ, hline g r = ((2 * Real.pi : ℝ) : ℂ) * (g 0 : ℂ) := by
    generalize (∫ r : ℝ, hline g r) = J at h0 ⊢
    rw [h0]; push_cast; field_simp
  have i1 : ∫ r : ℝ, Complex.exp (-(Complex.I * r * ((t / 2 : ℝ) : ℂ))) * hline g r =
      ((2 * Real.pi : ℝ) : ℂ) * (g (t / 2) : ℂ) := by
    generalize (∫ r : ℝ, Complex.exp (-(Complex.I * r * ((t / 2 : ℝ) : ℂ))) * hline g r) = J at h1 ⊢
    rw [h1]; push_cast; field_simp
  rw [i0, i1]
  ring


/-- Edge version: joint integrability of `h(r) K(z_r, t)` over `ℝ × (0, ∞)`, `z_r = 1/2 + i r/2`. -/
theorem integrable_prod_edge {g : ℝ → ℝ} (hg : IsTestFunction g) :
    Integrable (fun p : ℝ × ℝ => hline g p.1 * K ((1 / 2 : ℂ) + (p.1 / 2 : ℝ) * Complex.I) p.2)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hf : Integrable (fun r : ℝ => (4 + |r|) * ‖hline g r‖ * Real.exp (1 / 4)) :=
    (integrable_weight_hline hg).mul_const _
  have hgt : Integrable (fun t : ℝ => Real.exp (-t / 4)) (volume.restrict (Ioi (0 : ℝ))) := by
    have h : IntegrableOn (fun t : ℝ => ‖Complex.exp (-(1 / 4 : ℂ) * t)‖) (Ioi 0) :=
      (GppDigammaIntegral.integrableOn_exp_neg (a := (1 / 4 : ℂ)) (by simp)).norm
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Complex.norm_exp]
    congr 1
    simp
    ring
  have hM := hf.mul_prod hgt
  refine hM.mono' ?_ ?_
  · -- measurability
    have hc : Continuous (hline g) := hline_continuous hg
    have h1 : Measurable (fun p : ℝ × ℝ => hline g p.1) := hc.measurable.comp measurable_fst
    have h2 : Measurable (fun p : ℝ × ℝ =>
        K ((1 / 2 : ℂ) + (p.1 / 2 : ℝ) * Complex.I) p.2) := by
      unfold K
      refine Measurable.div ?_ ?_
      · refine Measurable.sub (by fun_prop) ?_
        exact Complex.measurable_exp.comp (by fun_prop)
      · exact measurable_const.sub (Complex.measurable_exp.comp (by fun_prop))
    exact (h1.mul h2).aestronglyMeasurable
  · rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict,
      Measure.restrict_univ]
    rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)]
    refine Filter.Eventually.of_forall fun p hp => ?_
    have ht : 0 < p.2 := hp.2
    rw [norm_mul]
    have := norm_K_le_edge p.1 ht
    calc ‖hline g p.1‖ * ‖K ((1 / 2 : ℂ) + (p.1 / 2 : ℝ) * Complex.I) p.2‖
        ≤ ‖hline g p.1‖ * ((4 + |p.1|) * Real.exp (1 / 4) * Real.exp (-p.2 / 4)) := by gcongr
      _ = (4 + |p.1|) * ‖hline g p.1‖ * Real.exp (1 / 4) * Real.exp (-p.2 / 4) := by ring

/-- **The archimedean term of the folded test function, from the digamma line integral at
`Re z = ½`.** For every test function `g`,
`(1/2π) ∫ h(r) ψ(1/2 + i r/2) dr = archimedeanTerm (foldMap g) + g(0) log π`, where
`h(r) = ĝ(1/2 + i r) = ∫ g(u) e^{i r u} du` and `foldMap g = e^{-|u|/2} g`. (For even `g` this is
`archimedeanTerm_foldMap_even` below, with `Re ψ(1/2 + i r/2)` in place of `ψ`.) -/
theorem archimedean_edge_identification {g : ℝ → ℝ} (hg : IsTestFunction g) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ r : ℝ, hline g r * Complex.digamma ((1 / 2 : ℂ) + (r / 2 : ℝ) * Complex.I) =
      ((GppArchimedeanFloor.archimedeanTerm (GppEdgeLineFold.foldMap g) + g 0 * Real.log Real.pi : ℝ) : ℂ) := by
  have hf0 : GppEdgeLineFold.foldMap g 0 = g 0 := by
    simp [GppEdgeLineFold.foldMap, GppEdgeLineFold.fold]
  set z : ℝ → ℂ := fun r => (1 / 2 : ℂ) + (r / 2 : ℝ) * Complex.I with hzdef
  have hzre : ∀ r, 0 < (z r).re := fun r => by simp [hzdef]
  have hdig : ∀ r, Complex.digamma (z r) = -(Real.eulerMascheroniConstant : ℂ) +
      ∫ t : ℝ in Ioi 0, K (z r) t := fun r => GppDigammaIntegral.digamma_eq_integral (hzre r)
  have hInt := integrable_prod_edge hg
  -- the `r`-integrable inner integral
  have hinner : Integrable (fun r : ℝ => ∫ t : ℝ in Ioi 0, hline g r * K (z r) t) := hInt.integral_prod_left
  have hpull : ∀ r : ℝ, ∫ t : ℝ in Ioi 0, hline g r * K (z r) t =
      hline g r * ∫ t : ℝ in Ioi 0, K (z r) t := fun r => integral_const_mul _ _
  have hstep1 : ∫ r : ℝ, hline g r * Complex.digamma (z r) =
      -(Real.eulerMascheroniConstant : ℂ) * (∫ r : ℝ, hline g r) +
        (∫ r : ℝ, ∫ t : ℝ in Ioi 0, hline g r * K (z r) t) := by
    have e : ∀ r : ℝ, hline g r * Complex.digamma (z r) =
        -(Real.eulerMascheroniConstant : ℂ) * hline g r + ∫ t : ℝ in Ioi 0, hline g r * K (z r) t := by
      intro r
      rw [hdig r, hpull r]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e),
      integral_add ((hline_integrable hg).const_mul _) hinner, integral_const_mul]
  have hswap : ∫ r : ℝ, ∫ t : ℝ in Ioi 0, hline g r * K (z r) t =
      ∫ t : ℝ in Ioi 0, ∫ r : ℝ, hline g r * K (z r) t :=
    MeasureTheory.integral_integral_swap hInt
  set F : ℝ → ℂ := fun t => (Complex.exp (-(t : ℂ)) * (g 0 : ℂ) -
    Complex.exp (-(t : ℂ) / 2) * (g (t / 2) : ℂ)) / (1 - Complex.exp (-(t : ℂ))) with hF
  have hstep3 : ∫ t : ℝ in Ioi 0, ∫ r : ℝ, hline g r * K (z r) t =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ t : ℝ in Ioi 0, F t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => inner_integral_edge hg ht)
  have hsub : ∫ t : ℝ in Ioi 0, F t = 2 * ∫ u : ℝ in Ioi 0, F (2 * u) := by
    have := integral_comp_mul_left_Ioi' F 0 (b := 2) (by norm_num)
    rw [mul_zero] at this
    rw [← this]
    simp [two_smul, two_mul]
  have hF2 : ∀ u ∈ Ioi (0 : ℝ), F (2 * u) =
      ((GppArchimedeanFloor.archimedeanIntegrand (GppEdgeLineFold.foldMap g) u : ℝ) : ℂ) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hfu : GppEdgeLineFold.foldMap g u = Real.exp (-u / 2) * g u := by
      simp [GppEdgeLineFold.foldMap, GppEdgeLineFold.fold, abs_of_pos hu0]
    simp only [hF, GppArchimedeanFloor.archimedeanIntegrand, hf0, hfu]
    push_cast
    have e1 : -((2 : ℂ) * u) = -2 * u := by ring
    have e2 : Complex.exp (-2 * (u : ℂ) / 2) = Complex.exp (-(u : ℂ)) := by
      congr 1; ring
    have e3 : g (2 * u / 2) = g u := by congr 1; ring
    have e4 : Complex.exp (-(u : ℂ) / 2) * Complex.exp (-(u : ℂ) / 2) = Complex.exp (-(u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [e1]
    rw [e2, e3]
    congr 1
    rw [← e4]; ring
  have hint : ∫ u : ℝ in Ioi 0, F (2 * u) =
      ((∫ u : ℝ in Ioi 0, GppArchimedeanFloor.archimedeanIntegrand (GppEdgeLineFold.foldMap g) u : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hF2]
    exact integral_ofReal
  -- assemble
  rw [hstep1, hswap, hstep3, hsub, hint, integral_hline hg]
  unfold GppArchimedeanFloor.archimedeanTerm
  rw [hf0]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring


/-- `h(r) K(z_r, t)` integrated in `t` is integrable in `r`, hence so is `h(r) ψ(z_r)`. -/
theorem integrable_hline_mul_digamma_edge {g : ℝ → ℝ} (hg : IsTestFunction g) :
    Integrable (fun r : ℝ => hline g r * Complex.digamma ((1 / 2 : ℂ) + (r / 2 : ℝ) * Complex.I)) := by
  set z : ℝ → ℂ := fun r => (1 / 2 : ℂ) + (r / 2 : ℝ) * Complex.I with hzdef
  have hzre : ∀ r, 0 < (z r).re := fun r => by simp [hzdef]
  have hdig : ∀ r, Complex.digamma (z r) = -(Real.eulerMascheroniConstant : ℂ) +
      ∫ t : ℝ in Ioi 0, K (z r) t := fun r => GppDigammaIntegral.digamma_eq_integral (hzre r)
  have hinner : Integrable (fun r : ℝ => ∫ t : ℝ in Ioi 0, hline g r * K (z r) t) :=
    (integrable_prod_edge hg).integral_prod_left
  have e : ∀ r : ℝ, hline g r * Complex.digamma (z r) =
      -(Real.eulerMascheroniConstant : ℂ) * hline g r + ∫ t : ℝ in Ioi 0, hline g r * K (z r) t := by
    intro r
    rw [hdig r, integral_const_mul]
    ring
  exact (((hline_integrable hg).const_mul _).add hinner).congr
    (Filter.Eventually.of_forall fun r => (e r).symm)

/-- For even `g` the spectral transform on the critical line is real. -/
theorem hline_im_eq_zero {g : ℝ → ℝ} (hev : ∀ u, g (-u) = g u) (r : ℝ) : (hline g r).im = 0 := by
  have hdef : hline g r = ∫ u : ℝ, (g u : ℂ) * Complex.exp (((r : ℂ) * Complex.I) * u) := by
    unfold hline spectralTransform
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only
    congr 2
    ring
  have h1 : hline g r = starRingEnd ℂ (hline g r) := by
    have hc : starRingEnd ℂ (hline g r) =
        ∫ u : ℝ, (g u : ℂ) * Complex.exp (-((r : ℂ) * Complex.I) * u) := by
      rw [hdef, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      congr 2
      simp
    rw [hc, hdef]
    rw [← integral_neg_eq_self (fun u : ℝ => (g u : ℂ) * Complex.exp (((r : ℂ) * Complex.I) * u))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [hev u]
    congr 2
    push_cast
    ring
  have := congrArg Complex.im h1
  simp only [Complex.conj_im] at this
  linarith

/-- **The archimedean term of the folded test function, in line form.** For even `g` in the test
class, `archimedeanTerm (e^{-|u|/2} g) = -g(0) log π + (1/2π) ∫ ĝ(τ) Re ψ(½ + iτ/2) dτ`
(`ĝ = hline g`, the Fourier transform of `g`). -/
theorem archimedeanTerm_foldMap_even {g : ℝ → ℝ} (hg : IsTestFunction g) (hev : ∀ u, g (-u) = g u) :
    GppArchimedeanFloor.archimedeanTerm (GppEdgeLineFold.foldMap g) =
      -(g 0 * Real.log Real.pi) + (1 / (2 * Real.pi)) *
        ∫ r : ℝ, (hline g r).re * (Complex.digamma ((1 / 2 : ℂ) + (r / 2 : ℝ) * Complex.I)).re := by
  have h := archimedean_edge_identification hg
  have hre := congrArg Complex.re h
  have hint := integrable_hline_mul_digamma_edge hg
  have hI := integral_re hint
  simp only [RCLike.re_to_complex] at hI
  rw [Complex.re_ofReal_mul, Complex.ofReal_re, ← hI] at hre
  have e : ∀ r : ℝ, (hline g r * Complex.digamma ((1 / 2 : ℂ) + (r / 2 : ℝ) * Complex.I)).re =
      (hline g r).re * (Complex.digamma ((1 / 2 : ℂ) + (r / 2 : ℝ) * Complex.I)).re := by
    intro r
    rw [Complex.mul_re, hline_im_eq_zero hev r]
    ring
  simp_rw [e] at hre
  linarith

end GppArchimedeanEdge

#print axioms GppArchimedeanEdge.norm_K_le_edge
#print axioms GppArchimedeanEdge.archimedean_edge_identification
#print axioms GppArchimedeanEdge.hline_im_eq_zero
#print axioms GppArchimedeanEdge.archimedeanTerm_foldMap_even
