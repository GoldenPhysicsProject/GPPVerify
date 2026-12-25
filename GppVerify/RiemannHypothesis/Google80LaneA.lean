import GppVerify.RiemannHypothesis.IdeleQ
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Google-80 Lane A: K¹ character orthogonality, finite Plancherel, discrete dual;
# Maass–Selberg cutoff model; ξ″(2)/ξ(2) product-rule form

Exact scope. `K1 := GppIdeleQ.A1 ⧸ GppIdeleQ.Qdiag` is the norm-one idèle class
group `𝔸¹/ℚˣ`, proved compact Hausdorff in `IdeleQ.lean`, with `haarK1` a
probability Haar measure. This module proves, unconditionally:

* the Pontryagin dual of `K1` (continuous Hecke characters `K1 →* Circle`)
  is discrete — the discrete-spectrum statement at the level of the dual group;
* distinct characters are orthogonal in `L²(haarK1)` and each has norm `1`
  (multiplicity one / orthonormality, the Peter–Weyl core for an abelian
  compact group);
* finite Plancherel: `∫ ‖∑_{χ∈S} c_χ χ‖² = ∑_{χ∈S} ‖c_χ‖²`.

What is *not* proved here: completeness of the characters in `L²(K1)`
(Peter–Weyl / Pontryagin duality proper). Mathlib has the dual group and its
discreteness for compact groups, but no Peter–Weyl theorem and no
Pontryagin-duality isomorphism, so completeness remains the named gap under
`open_peter_weyl_K1` / `open_plancherel_K1`.

Also included, as separate exact-scope models:

* a Maass–Selberg cutoff identity for the model Eisenstein constant term
  `y^{it} + y^{-it}` on `(0, ∞)` with measure `dy/y`:
  `∫₁ᵀ |y^{it}+y^{-it}|² dy/y = 2 log T + sin(2t log T)/t` for `t ≠ 0`,
  i.e. the truncated norm is `2 log T` plus a bounded oscillatory term.
  This is the GL(1) model computation, not the adelic `L²` regularization
  theorem itself.
* the product-rule form of `ξ″(2)/ξ(2)` for `ξ(s) = ½ s(s-1) Λ(s)`:
  `1 + 3 Λ′(2)/Λ(2) + Λ″(2)/Λ(2)`. There is no elementary closed form beyond
  the derivatives of `Λ` at `2`; the stub `open_cor_s2_xi_derivative` is in
  fact about `ξ″(1/2)/(2ξ(1/2))`, not about `s = 2`.
-/

namespace GppGoogle80LaneA

open MeasureTheory Complex

/-- The norm-one idèle class group `K¹ = 𝔸¹/ℚˣ`. -/
abbrev K1 := GppIdeleQ.A1 ⧸ GppIdeleQ.Qdiag

/-- A Hecke character of `K¹`, as an element of the Pontryagin dual. -/
abbrev HeckeChar := PontryaginDual K1

/-- **Discrete spectrum, dual-group form.** `K¹` is compact (Fujisaki, in
`IdeleQ.lean`), so its Pontryagin dual — the group of continuous Hecke
characters — is discrete. -/
instance : DiscreteTopology HeckeChar := inferInstance

noncomputable instance : DecidableEq HeckeChar := Classical.decEq _

/-- The character as a complex-valued function. -/
noncomputable def charFun (χ : HeckeChar) (x : K1) : ℂ := (χ x : ℂ)

lemma continuous_charFun (χ : HeckeChar) : Continuous (charFun χ) :=
  continuous_subtype_val.comp (map_continuous χ)

lemma norm_charFun (χ : HeckeChar) (x : K1) : ‖charFun χ x‖ = 1 :=
  Circle.norm_coe _

lemma charFun_mul (χ : HeckeChar) (a x : K1) :
    charFun χ (a * x) = charFun χ a * charFun χ x := by
  simp [charFun, map_mul]

/-- The pairing integrand `χ · conj ψ`. -/
noncomputable def pairFun (χ ψ : HeckeChar) (x : K1) : ℂ :=
  charFun χ x * starRingEnd ℂ (charFun ψ x)

lemma continuous_conj_comp {f : K1 → ℂ} (hf : Continuous f) :
    Continuous (fun x => starRingEnd ℂ (f x)) := by
  simpa [Function.comp_def] using Complex.continuous_conj.comp hf

lemma continuous_pairFun (χ ψ : HeckeChar) : Continuous (pairFun χ ψ) :=
  (continuous_charFun χ).mul (continuous_conj_comp (continuous_charFun ψ))

lemma pairFun_mul_left (χ ψ : HeckeChar) (a x : K1) :
    pairFun χ ψ (a * x) = pairFun χ ψ a * pairFun χ ψ x := by
  simp [pairFun, charFun_mul, map_mul]
  ring

lemma pairFun_self (χ : HeckeChar) (x : K1) : pairFun χ χ x = 1 := by
  have h : charFun χ x * starRingEnd ℂ (charFun χ x)
      = (Complex.normSq (charFun χ x) : ℂ) := Complex.mul_conj _
  rw [pairFun, h]
  simp [charFun, Circle.normSq_coe]

/-- **Character orthogonality on `K¹`.** Distinct Hecke characters are
orthogonal in `L²(haarK1)`; each character has `L²` norm `1`. This is the
multiplicity-one / orthonormality core of Peter–Weyl for the abelian compact
group `K¹`. Completeness is *not* asserted. -/
theorem integral_pairFun (χ ψ : HeckeChar) :
    ∫ x, pairFun χ ψ x ∂GppIdeleQ.haarK1 = if χ = ψ then 1 else 0 := by
  by_cases h : χ = ψ
  · subst h
    simp only [ite_true]
    simp [pairFun_self]
  · simp only [ite_eq_right h]
    obtain ⟨a, ha⟩ : ∃ a, χ a ≠ ψ a := by
      by_contra hcon
      push Not at hcon
      exact h (PontryaginDual.ext hcon)
    set I := ∫ x, pairFun χ ψ x ∂GppIdeleQ.haarK1 with hI
    have htrans : I = pairFun χ ψ a * I := by
      have h1 : ∫ x, pairFun χ ψ (a * x) ∂GppIdeleQ.haarK1 = I :=
        integral_mul_left_eq_self _ _
      have h2 : ∫ x, pairFun χ ψ (a * x) ∂GppIdeleQ.haarK1
          = pairFun χ ψ a * I := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => pairFun_mul_left χ ψ a x)
      rw [h1] at h2
      exact h2
    have hc : pairFun χ ψ a ≠ 1 := by
      intro hc
      apply ha
      apply Circle.coe_injective
      -- χ a * conj (ψ a) = 1 and ‖ψ a‖ = 1 give χ a = ψ a
      have hψ : (ψ a : ℂ) ≠ 0 := Circle.coe_ne_zero _
      have hmul : charFun χ a = charFun ψ a := by
        have h1 : charFun χ a * starRingEnd ℂ (charFun ψ a) = 1 := hc
        have h2 : starRingEnd ℂ (charFun ψ a) = (charFun ψ a)⁻¹ := by
          show starRingEnd ℂ ((ψ a : Circle) : ℂ) = (((ψ a : Circle) : ℂ))⁻¹
          rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
        rw [h2, ← div_eq_mul_inv] at h1
        exact (div_eq_one_iff_eq (by
          simp [charFun, Circle.coe_ne_zero])).mp h1
      exact hmul
    have : (1 - pairFun χ ψ a) * I = 0 := by
      rw [sub_mul, one_mul, ← htrans, sub_self]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd (eq_of_sub_eq_zero h0).symm hc
    · exact h0

/-- Fourier coefficient of a continuous function at a Hecke character. -/
noncomputable def fourierCoeff (f : K1 → ℂ) (χ : HeckeChar) : ℂ :=
  ∫ x, f x * starRingEnd ℂ (charFun χ x) ∂GppIdeleQ.haarK1

/-- The Fourier coefficient of a character is the Kronecker delta:
multiplicity one, stated as a coefficient computation. -/
theorem fourierCoeff_charFun (χ ψ : HeckeChar) :
    fourierCoeff (charFun χ) ψ = if χ = ψ then 1 else 0 :=
  integral_pairFun χ ψ

lemma integrable_continuous {f : K1 → ℂ} (hf : Continuous f) :
    Integrable f GppIdeleQ.haarK1 :=
  hf.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport f) (Set.subset_univ _))

/-- **Finite Plancherel on `K¹`.** For any finite set of distinct Hecke
characters and any coefficients, the `L²(haarK1)` norm squared of the finite
character sum is the sum of the coefficient norm squares. This is Plancherel
on the span of finitely many characters; completeness of all characters in
`L²(K1)` is the remaining Peter–Weyl/Pontryagin gap and is not asserted. -/
theorem finite_plancherel (S : Finset HeckeChar) (c : HeckeChar → ℂ) :
    ∫ x, ‖∑ χ ∈ S, c χ * charFun χ x‖ ^ 2 ∂GppIdeleQ.haarK1
      = ∑ χ ∈ S, ‖c χ‖ ^ 2 := by
  -- Work with the complex integral of `F * conj F`, then take real parts.
  set F : K1 → ℂ := fun x => ∑ χ ∈ S, c χ * charFun χ x with hF
  have hFcont : Continuous F := by
    apply continuous_finsetSum
    intro χ _
    exact continuous_const.mul (continuous_charFun χ)
  have hexpand : ∀ x : K1, F x * starRingEnd ℂ (F x)
      = ∑ χ ∈ S, ∑ ψ ∈ S,
          (c χ * starRingEnd ℂ (c ψ)) * pairFun χ ψ x := by
    intro x
    rw [hF]
    simp only [map_sum, map_mul]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro ψ _
    simp [pairFun]
    ring
  have hint : ∫ x, F x * starRingEnd ℂ (F x) ∂GppIdeleQ.haarK1
      = ∑ χ ∈ S, ‖c χ‖ ^ 2 := by
    have h1 : ∫ x, F x * starRingEnd ℂ (F x) ∂GppIdeleQ.haarK1
        = ∑ χ ∈ S, ∑ ψ ∈ S,
            (c χ * starRingEnd ℂ (c ψ))
              * ∫ x, pairFun χ ψ x ∂GppIdeleQ.haarK1 := by
      rw [integral_congr_ae (ae_of_all _ hexpand)]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro χ _
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro ψ _
          rw [integral_const_mul]
        · intro ψ _
          exact (integrable_continuous
            (continuous_const.mul (continuous_pairFun χ ψ)))
      · intro χ _
        apply integrable_finsetSum
        intro ψ _
        exact integrable_continuous
          (continuous_const.mul (continuous_pairFun χ ψ))
    rw [h1]
    have hterm : ∀ χ ∈ S, (∑ ψ ∈ S, (c χ * starRingEnd ℂ (c ψ))
          * ∫ x, pairFun χ ψ x ∂GppIdeleQ.haarK1)
        = ((‖c χ‖ ^ 2 : ℝ) : ℂ) := by
      intro χ hχ
      have h2 : (∑ ψ ∈ S, (c χ * starRingEnd ℂ (c ψ))
            * ∫ x, pairFun χ ψ x ∂GppIdeleQ.haarK1)
          = ∑ ψ ∈ S, if χ = ψ then c χ * starRingEnd ℂ (c ψ) else 0 := by
        apply Finset.sum_congr rfl
        intro ψ _
        rw [integral_pairFun]
        by_cases h : χ = ψ <;> simp [h]
      rw [h2, Finset.sum_ite_eq S χ (fun ψ => c χ * starRingEnd ℂ (c ψ)),
        ite_eq_left hχ]
      have h3 : c χ * starRingEnd ℂ (c χ)
          = (Complex.normSq (c χ) : ℂ) := Complex.mul_conj _
      rw [h3]
      simp [Complex.normSq_eq_norm_sq]
    rw [Finset.sum_congr rfl hterm]
    simp
  have hnorm : ∀ x : K1, ‖F x‖ ^ 2 = (F x * starRingEnd ℂ (F x)).re := by
    intro x
    have h3 : F x * starRingEnd ℂ (F x)
        = (Complex.normSq (F x) : ℂ) := Complex.mul_conj _
    rw [h3, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hintF : Integrable (fun x => F x * starRingEnd ℂ (F x))
      GppIdeleQ.haarK1 :=
    integrable_continuous (hFcont.mul (continuous_conj_comp hFcont))
  calc ∫ x, ‖∑ χ ∈ S, c χ * charFun χ x‖ ^ 2 ∂GppIdeleQ.haarK1
      = ∫ x, (F x * starRingEnd ℂ (F x)).re ∂GppIdeleQ.haarK1 :=
        integral_congr_ae (ae_of_all _ hnorm)
    _ = RCLike.re (∫ x, F x * starRingEnd ℂ (F x) ∂GppIdeleQ.haarK1) := by
        rw [← integral_re hintF]
        exact integral_congr_ae (ae_of_all _ fun x => rfl)
    _ = ∑ χ ∈ S, ‖c χ‖ ^ 2 := by rw [hint]; exact RCLike.ofReal_re _

/-! ## Maass–Selberg cutoff: the GL(1) model computation -/

/-- **Maass–Selberg cutoff identity (model constant term).** For the model
Eisenstein constant term `E_t(y) = y^{it} + y^{-it}` on `(0, ∞)` with
invariant measure `dy/y`, the truncated squared norm up to height `T ≥ 1` is
exactly `2 log T + sin(2t log T)/t` (`t ≠ 0`): the `2 log T` Maass–Selberg
main term plus a bounded oscillatory term, `|sin(2t log T)/t| ≤ 1/|t|`.
Stated here in the equivalent real form
`|E_t(y)|² = 2 + 2 cos(2t log y)`. -/
theorem maassSelberg_cutoff_model {t T : ℝ} (ht : t ≠ 0) (hT : 1 ≤ T) :
    ∫ y in Set.Ioc (1 : ℝ) T, (2 + 2 * Real.cos (2 * t * Real.log y)) / y
      = 2 * Real.log T + Real.sin (2 * t * Real.log T) / t := by
  have hderiv : ∀ y ∈ Set.Icc (1 : ℝ) T,
      HasDerivAt (fun y => 2 * Real.log y + Real.sin (2 * t * Real.log y) / t)
        ((2 + 2 * Real.cos (2 * t * Real.log y)) / y) y := by
    intro y hy
    have hy0 : (0 : ℝ) < y := lt_of_lt_of_le one_pos hy.1
    have hlog : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy0.ne'
    have h1 : HasDerivAt (fun y => 2 * Real.log y) (2 * y⁻¹) y :=
      hlog.const_mul 2
    have harg : HasDerivAt (fun y => 2 * t * Real.log y) (2 * t * y⁻¹) y :=
      hlog.const_mul (2 * t)
    have h2 : HasDerivAt (fun y => Real.sin (2 * t * Real.log y) / t)
        ((Real.cos (2 * t * Real.log y) * (2 * t * y⁻¹)) / t) y :=
      (harg.sin).div_const t
    have h := h1.add h2
    refine h.congr_deriv ?_
    field_simp
  have hlogcont : ContinuousOn Real.log (Set.Icc (1 : ℝ) T) :=
    Real.continuousOn_log.mono (fun y hy =>
      Set.mem_compl_singleton_iff.mpr
        (ne_of_gt (lt_of_lt_of_le one_pos hy.1)))
  have hcont : ContinuousOn
      (fun y => (2 + 2 * Real.cos (2 * t * Real.log y)) / y)
      (Set.Icc (1 : ℝ) T) := by
    apply ContinuousOn.div
    · exact continuousOn_const.add
        (continuousOn_const.mul
          (Real.continuous_cos.comp_continuousOn
            (continuousOn_const.mul hlogcont)))
    · exact continuousOn_id
    · intro y hy
      exact ne_of_gt (lt_of_lt_of_le one_pos hy.1)
  have hint : IntervalIntegrable
      (fun y => (2 + 2 * Real.cos (2 * t * Real.log y)) / y)
      MeasureTheory.volume 1 T :=
    hcont.intervalIntegrable_of_Icc hT
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    ((continuousOn_const.mul hlogcont).add
      ((Real.continuous_sin.comp_continuousOn
        (continuousOn_const.mul hlogcont)).div_const t))
    (fun y hy => hderiv y ⟨hy.1.le, hy.2.le⟩) hint
  rw [intervalIntegral.integral_of_le hT] at hFTC
  rw [hFTC]
  simp

/-- The oscillatory Maass–Selberg remainder is bounded uniformly in the
cutoff height: `|sin(2t log T)/t| ≤ 1/|t|`. -/
theorem maassSelberg_remainder_bound {t T : ℝ} (ht : t ≠ 0) :
    |Real.sin (2 * t * Real.log T) / t| ≤ 1 / |t| := by
  rw [abs_div]
  gcongr
  exact Real.abs_sin_le_one _

/-! ## `ξ″(2)/ξ(2)`: exact product-rule form, no elementary closed form -/

/-- For `ξ(s) = ½ s(s-1) Λ(s)` with `Λ` twice differentiable at `2` and
`Λ(2) ≠ 0`: `ξ″(2)/ξ(2) = 1 + 3 Λ′(2)/Λ(2) + Λ″(2)/Λ(2)`.
In particular there is no closed form for `ξ″(2)/ξ(2)` in elementary
constants alone: it is exactly as transcendental as `Λ′(2)/Λ(2)` and
`Λ″(2)/Λ(2)` (equivalently `ζ′(2)/ζ(2)`, `ζ″(2)/ζ(2)` and digamma values).
Note the tree stub `open_cor_s2_xi_derivative` concerns
`S₂ = ξ″(1/2)/(2ξ(1/2))`, a different point. -/
theorem xi_second_deriv_two_ratio {Λ : ℂ → ℂ}
    (hΛ : Differentiable ℂ Λ)
    (hΛ' : DifferentiableAt ℂ (deriv Λ) 2)
    (hΛ2 : Λ 2 ≠ 0) :
    deriv (deriv (fun s => (1 / 2 : ℂ) * s * (s - 1) * Λ s)) 2
        / ((1 / 2 : ℂ) * 2 * (2 - 1) * Λ 2)
      = 1 + 3 * deriv Λ 2 / Λ 2 + deriv (deriv Λ) 2 / Λ 2 := by
  set A : ℂ → ℂ := fun s => (1 / 2 : ℂ) * s * (s - 1) with hA
  have hAdiff : Differentiable ℂ A := by
    rw [hA]
    fun_prop
  have hAderiv : deriv A = fun s => s - 1 / 2 := by
    funext s
    have h1 : HasDerivAt (fun s : ℂ => (1 / 2 : ℂ) * s) (1 / 2) s := by
      simpa using (hasDerivAt_id s).const_mul (1 / 2 : ℂ)
    have h2 : HasDerivAt (fun s : ℂ => s - 1) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (1 : ℂ)
    have h := (h1.mul h2).deriv
    rw [hA]
    show deriv ((fun s : ℂ => (1 / 2 : ℂ) * s) * fun s : ℂ => s - 1) s = _
    rw [h]
    ring
  have hξderiv : deriv (fun s => A s * Λ s)
      = fun s => (s - 1 / 2) * Λ s + A s * deriv Λ s := by
    funext s
    have h := ((hAdiff s).hasDerivAt.mul (hΛ s).hasDerivAt).deriv
    rw [hAderiv] at h
    exact h
  have hA2 : A 2 = 1 := by simp [hA]; norm_num
  have hsecond : deriv (deriv (fun s => A s * Λ s)) 2
      = Λ 2 + 3 * deriv Λ 2 + deriv (deriv Λ) 2 := by
    rw [hξderiv]
    have h1 : HasDerivAt (fun s => (s - 1 / 2) * Λ s)
        (1 * Λ 2 + (2 - 1 / 2) * deriv Λ 2) 2 := by
      have ha : HasDerivAt (fun s : ℂ => s - 1 / 2) 1 2 := by
        simpa using (hasDerivAt_id (2 : ℂ)).sub_const (1 / 2 : ℂ)
      exact ha.mul (hΛ 2).hasDerivAt
    have h2 : HasDerivAt (fun s => A s * deriv Λ s)
        ((2 - 1 / 2) * deriv Λ 2 + A 2 * deriv (deriv Λ) 2) 2 := by
      have ha : HasDerivAt A (2 - 1 / 2) 2 := by
        have := (hAdiff 2).hasDerivAt
        rwa [hAderiv] at this
      exact ha.mul hΛ'.hasDerivAt
    have h := (h1.add h2).deriv
    show deriv ((fun s => (s - 1 / 2) * Λ s)
      + fun s => A s * deriv Λ s) 2 = _
    rw [h, hA2]
    ring
  have hξeq : (fun s => (1 / 2 : ℂ) * s * (s - 1) * Λ s)
      = fun s => A s * Λ s := rfl
  rw [hξeq, hsecond]
  have hden : (1 / 2 : ℂ) * 2 * (2 - 1) * Λ 2 = Λ 2 := by ring
  rw [hden]
  field_simp

end GppGoogle80LaneA

#print axioms GppGoogle80LaneA.integral_pairFun
#print axioms GppGoogle80LaneA.finite_plancherel
#print axioms GppGoogle80LaneA.maassSelberg_cutoff_model
#print axioms GppGoogle80LaneA.xi_second_deriv_two_ratio
