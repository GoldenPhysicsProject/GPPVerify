/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-!
# Archimedean phase synchronization

A rational multiplicative phase character `χ : ℚ_{>0} → U(1)`
corresponds to a homomorphism `ψ : H → U(1)`, where
`H = log (ℚ_{>0})` is an additive subgroup of `ℝ`. The subgroup `H` is
dense. Continuity at the identity, in the archimedean topology, extends
`ψ` to a continuous character of `ℝ`; continuous characters of `ℝ` are
classified; restriction gives prime synchronization `χ(p) = p^{it}`.
The hypothesis mentions no prime logarithms; the conclusion produces
them.

Continuity cannot be omitted: `χ(q) = exp (π v₃(q))` is a rational
multiplicative phase character off the Mellin orbit. Boundedness of the
circle-valued character is automatic and forces nothing; boundedness
of a real lift near the identity is a different condition, and the
counterexample's lift is unbounded near the identity. The two are not
identified here.

The synchronized phases are generalized eigenfunctions of translation
in the logarithmic scale variable, in the spectral representation:
pointwise eigenfunctions that are not square-integrable, hence not
ordinary eigenvectors in `L²`.
-/

namespace GppArchimedeanSync

open Filter Topology

/-- Integer independence of `log 2` and `log 3`. -/
theorem log_two_three_int_independent {m n : ℤ}
    (h : (n : ℝ) * Real.log 2 = (m : ℝ) * Real.log 3) :
    m = 0 ∧ n = 0 := by
  by_contra hcon
  push_neg at hcon
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at h
    simp only [Int.cast_zero, zero_mul] at h
    have : n = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact_mod_cast h1
      · exact absurd h1 hlog2
    exact hcon h0 this
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0] at h
    simp only [Int.cast_zero, zero_mul] at h
    have : m = 0 := by
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact_mod_cast h1
      · exact absurd h1 hlog3
    exact hcon this h0
  have hpow : (2 : ℝ) ^ n = (3 : ℝ) ^ m := by
    have e1 : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_intCast]
    have e2 : Real.exp ((m : ℝ) * Real.log 3) = (3 : ℝ) ^ m := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        Real.rpow_intCast]
    rw [← e1, ← e2, h]
  have hsign : (0 < m ∧ 0 < n) ∨ (m < 0 ∧ n < 0) := by
    by_cases hmpos : 0 < m
    · left
      refine ⟨hmpos, ?_⟩
      by_contra hnnot
      have hnneg : n < 0 := lt_of_le_of_ne (by omega) hn0
      have h1 : (n : ℝ) * Real.log 2 < 0 :=
        mul_neg_of_neg_of_pos (by exact_mod_cast hnneg)
          (Real.log_pos (by norm_num))
      have h2 : (0 : ℝ) < (m : ℝ) * Real.log 3 :=
        mul_pos (by exact_mod_cast hmpos) (Real.log_pos (by norm_num))
      linarith
    · right
      have hmneg : m < 0 := lt_of_le_of_ne (by omega) hm0
      refine ⟨hmneg, ?_⟩
      by_contra hnnot
      have hnpos : 0 < n := lt_of_le_of_ne (by omega) hn0.symm
      have h1 : (0 : ℝ) < (n : ℝ) * Real.log 2 :=
        mul_pos (by exact_mod_cast hnpos) (Real.log_pos (by norm_num))
      have h2 : (m : ℝ) * Real.log 3 < 0 :=
        mul_neg_of_neg_of_pos (by exact_mod_cast hmneg)
          (Real.log_pos (by norm_num))
      linarith
  rcases hsign with ⟨hmpos, hnpos⟩ | ⟨hmneg, hnneg⟩
  · have hnat : 2 ^ n.toNat = 3 ^ m.toNat := by
      have hh := hpow
      have en : n = (n.toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega : 0 ≤ n)).symm
      have em : m = (m.toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega : 0 ≤ m)).symm
      rw [en, em, zpow_natCast, zpow_natCast] at hh
      exact_mod_cast hh
    have hodd : Odd (3 ^ m.toNat) := Odd.pow (by decide)
    have heven : Even (2 ^ n.toNat) :=
      Even.pow_of_ne_zero even_two (by omega)
    rw [hnat] at heven
    exact Nat.not_even_iff_odd.mpr hodd heven
  · have hnat : 2 ^ (-n).toNat = 3 ^ (-m).toNat := by
      have hh : (2 : ℝ) ^ (-n) = (3 : ℝ) ^ (-m) := by
        rw [zpow_neg, zpow_neg, hpow]
      have en : -n = ((-n).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega : 0 ≤ -n)).symm
      have em : -m = ((-m).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega : 0 ≤ -m)).symm
      rw [en, em, zpow_natCast, zpow_natCast] at hh
      exact_mod_cast hh
    have hodd : Odd (3 ^ (-m).toNat) := Odd.pow (by decide)
    have heven : Even (2 ^ (-n).toNat) :=
      Even.pow_of_ne_zero even_two (by omega)
    rw [hnat] at heven
    exact Nat.not_even_iff_odd.mpr hodd heven

/-- `H = log (ℚ_{>0})`, an additive subgroup of `ℝ`. -/
def logPositiveRationals : AddSubgroup ℝ where
  carrier := {x | ∃ q : ℚ, 0 < q ∧ Real.log q = x}
  zero_mem' := ⟨1, by norm_num, by simp⟩
  add_mem' := by
    rintro _ _ ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩
    exact ⟨q * r, mul_pos hq hr, by
      rw [Rat.cast_mul, Real.log_mul (by exact_mod_cast hq.ne')
        (by exact_mod_cast hr.ne')]⟩
  neg_mem' := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q⁻¹, inv_pos.mpr hq, by
      rw [Rat.cast_inv, Real.log_inv]⟩

theorem mem_logPositiveRationals {x : ℝ} :
    x ∈ logPositiveRationals ↔ ∃ q : ℚ, 0 < q ∧ Real.log q = x :=
  Iff.rfl

theorem log_mem_logPositiveRationals {q : ℚ} (hq : 0 < q) :
    Real.log q ∈ logPositiveRationals :=
  ⟨q, hq, rfl⟩

/-- `H` is dense in `ℝ`. -/
theorem dense_logPositiveRationals :
    Dense (logPositiveRationals : Set ℝ) := by
  intro x
  rw [mem_closure_iff_seq_limit]
  obtain ⟨a, ha, halim⟩ := mem_closure_iff_seq_limit.mp
    (Rat.denseRange_cast (Real.exp x))
  choose q hq using fun n => ha n
  have hq : Tendsto (fun n => ((q n : ℚ) : ℝ)) atTop
      (𝓝 (Real.exp x)) := by
    convert halim using 1
    funext n
    exact hq n
  set q' : ℕ → ℚ := fun n => if 0 < q n then q n else 1 with hq'
  have hq'pos : ∀ n, 0 < q' n := by
    intro n
    by_cases h : 0 < q n <;> simp [hq', h]
  have hev : ∀ᶠ n in atTop, q' n = q n := by
    have hpos : ∀ᶠ n in atTop, (0 : ℝ) < q n := by
      have h := hq.eventually (Ioi_mem_nhds (Real.exp_pos x))
      filter_upwards [h] with n hn
      exact_mod_cast hn
    filter_upwards [hpos] with n hn
    simp [hq', show 0 < q n by exact_mod_cast hn]
  have hlim : Tendsto (fun n => ((q' n : ℚ) : ℝ)) atTop
      (𝓝 (Real.exp x)) := by
    apply hq.congr'
    filter_upwards [hev] with n hn
    rw [hn]
  refine ⟨fun n => Real.log (q' n), fun n =>
    log_mem_logPositiveRationals (hq'pos n), ?_⟩
  have hcont : ContinuousAt Real.log (Real.exp x) :=
    Real.continuousAt_log (Real.exp_ne_zero x)
  have h := hcont.tendsto.comp hlim
  rwa [Real.log_exp] at h

/-- A rational multiplicative phase character, on positive rationals. -/
def IsRationalPhaseCharacter (χ : ℚ → Circle) : Prop :=
  ∀ q r : ℚ, 0 < q → 0 < r → χ (q * r) = χ q * χ r

/-- A phase homomorphism on `H`. -/
def IsPhaseHom (ψ : logPositiveRationals → Circle) : Prop :=
  ∀ x y : logPositiveRationals, ψ (x + y) = ψ x * ψ y

theorem phaseHom_zero {ψ : logPositiveRationals → Circle}
    (hψ : IsPhaseHom ψ) : ψ 0 = 1 := by
  have h := hψ 0 0
  simp only [add_zero] at h
  exact mul_eq_left.mp h.symm

/-- Correspondence, character to homomorphism on `H`. -/
theorem exists_phaseHom_of_rationalCharacter {χ : ℚ → Circle}
    (hχ : IsRationalPhaseCharacter χ) :
    ∃ ψ : logPositiveRationals → Circle, IsPhaseHom ψ ∧
      ∀ q : ℚ, ∀ hq : 0 < q,
        ψ ⟨Real.log q, log_mem_logPositiveRationals hq⟩ = χ q := by
  classical
  choose! f hfpos hflog using
    (fun x : logPositiveRationals => x.2)
  refine ⟨fun x => χ (f x), ?_, ?_⟩
  · intro x y
    have hxy : f (x + y) = f x * f y := by
      have hlogeq : Real.log ((f (x + y) : ℚ) : ℝ) =
          Real.log ((f x * f y : ℚ) : ℝ) := by
        rw [hflog (x + y)]
        simp only [AddSubgroup.coe_add]
        rw [← hflog x, ← hflog y, Rat.cast_mul,
          Real.log_mul (by exact_mod_cast (hfpos x).ne')
            (by exact_mod_cast (hfpos y).ne')]
      have hreal := Real.log_injOn_pos
        (show ((f (x + y) : ℚ) : ℝ) ∈ Set.Ioi 0 from by simp only [Set.mem_Ioi]; exact_mod_cast hfpos (x + y))
        (show ((f x * f y : ℚ) : ℝ) ∈ Set.Ioi 0 from by simp only [Set.mem_Ioi]; exact_mod_cast mul_pos (hfpos x) (hfpos y))
        hlogeq
      exact_mod_cast hreal
    show χ (f (x + y)) = χ (f x) * χ (f y)
    rw [hxy]
    exact hχ _ _ (hfpos x) (hfpos y)
  · intro q hq
    have hfq : f ⟨Real.log q, log_mem_logPositiveRationals hq⟩ = q := by
      have hlogeq : Real.log
            ((f ⟨Real.log q, log_mem_logPositiveRationals hq⟩ : ℚ) : ℝ) =
          Real.log (q : ℝ) := by
        rw [hflog]
      have hreal := Real.log_injOn_pos
        (show ((f ⟨Real.log q, log_mem_logPositiveRationals hq⟩ : ℚ) : ℝ)
            ∈ Set.Ioi 0 from by simp only [Set.mem_Ioi]; exact_mod_cast hfpos _)
        (show (q : ℝ) ∈ Set.Ioi 0 from by simp only [Set.mem_Ioi]; exact_mod_cast hq)
        hlogeq
      exact_mod_cast hreal
    show χ (f ⟨Real.log q, log_mem_logPositiveRationals hq⟩) = χ q
    rw [hfq]

/-- Correspondence, homomorphism on `H` to character. -/
theorem exists_rationalCharacter_of_phaseHom
    {ψ : logPositiveRationals → Circle} (hψ : IsPhaseHom ψ) :
    ∃ χ : ℚ → Circle, IsRationalPhaseCharacter χ ∧
      ∀ q : ℚ, ∀ hq : 0 < q,
        χ q = ψ ⟨Real.log q, log_mem_logPositiveRationals hq⟩ := by
  refine ⟨fun q => if hq : 0 < q then
    ψ ⟨Real.log q, log_mem_logPositiveRationals hq⟩ else 1, ?_, ?_⟩
  · intro q r hq hr
    simp only [dif_pos hq, dif_pos hr, dif_pos (mul_pos hq hr)]
    have hlog : (⟨Real.log ((q * r : ℚ) : ℝ),
        log_mem_logPositiveRationals (mul_pos hq hr)⟩ :
        logPositiveRationals) =
        ⟨Real.log q, log_mem_logPositiveRationals hq⟩ +
          ⟨Real.log r, log_mem_logPositiveRationals hr⟩ := by
      apply Subtype.ext
      simp only [AddSubgroup.coe_add, Rat.cast_mul]
      rw [Real.log_mul (by exact_mod_cast hq.ne')
        (by exact_mod_cast hr.ne')]
    rw [hlog, hψ]
  · intro q hq
    simp only [dif_pos hq]

/-- The homomorphism on `H` is determined by the character values. -/
theorem phaseHom_unique {ψ₁ ψ₂ : logPositiveRationals → Circle}
    (h : ∀ q : ℚ, ∀ hq : 0 < q,
      ψ₁ ⟨Real.log q, log_mem_logPositiveRationals hq⟩ =
        ψ₂ ⟨Real.log q, log_mem_logPositiveRationals hq⟩) :
    ψ₁ = ψ₂ := by
  funext x
  obtain ⟨q, hq, hqx⟩ := x.2
  have hx : x = ⟨Real.log q, log_mem_logPositiveRationals hq⟩ :=
    Subtype.ext hqx.symm
  rw [hx]
  exact h q hq

/-- Classification of continuous characters of `ℝ`: every continuous
homomorphism `ℝ → U(1)` is `x ↦ exp (t x)` for a single real `t`. -/
theorem continuous_circle_hom_classification
    {φ : ℝ → Circle} (hadd : ∀ x y : ℝ, φ (x + y) = φ x * φ y)
    (hcont : Continuous φ) :
    ∃ t : ℝ, ∀ x : ℝ, φ x = Circle.exp (t * x) := by
  have hφ0 : φ 0 = 1 := by
    have h := hadd 0 0
    simp only [add_zero] at h
    exact mul_eq_left.mp h.symm
  set f : ℝ → ℂ := fun x => (φ x : ℂ) with hf
  have hfcont : Continuous f :=
    continuous_subtype_val.comp hcont
  have hfadd : ∀ x y : ℝ, f (x + y) = f x * f y := by
    intro x y
    simp only [hf, hadd x y, Circle.coe_mul]
  have hf0 : f 0 = 1 := by simp [hf, hφ0]
  have hfnorm : ∀ x : ℝ, ‖f x‖ = 1 := fun x => Circle.norm_coe (φ x)
  set Φ : ℝ → ℂ := fun x => ∫ u in (0)..x, f u with hΦ
  have hΦadd : ∀ x y : ℝ, Φ (x + y) = Φ x + f x * Φ y := by
    intro x y
    have h1 : Φ (x + y) = Φ x + ∫ u in x..(x + y), f u := by
      rw [hΦ]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hfcont.intervalIntegrable 0 x)
        (hfcont.intervalIntegrable x (x + y))).symm
    have h2 : (∫ u in x..(x + y), f u) = f x * Φ y := by
      have h3 : (∫ u in (0)..y, f (x + u)) = ∫ u in x..(x + y), f u := by
        rw [intervalIntegral.integral_comp_add_left]
        simp
      rw [← h3]
      simp only [hΦ]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      show f (x + u) = f x * f u
      exact hfadd x u
    rw [h1, h2]
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ Φ δ ≠ 0 := by
    have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), ‖f u - 1‖ < 1 / 2 := by
      have hc : ContinuousAt f 0 := hfcont.continuousAt
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨δ, hδpos, hδ⟩ := hc (1 / 2) (by norm_num)
      filter_upwards [Metric.ball_mem_nhds 0 hδpos] with u hu
      have := hδ (by simpa [dist_eq_norm] using hu)
      rwa [hf0, dist_eq_norm] at this
    obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨δ / 2, by linarith, ?_⟩
    intro hzero
    have hbound : ‖Φ (δ / 2) - δ / 2‖ < δ / 2 := by
      have hΦeq : Φ (δ / 2) - δ / 2 =
          ∫ u in (0)..(δ / 2), (f u - 1) := by
        rw [hΦ, intervalIntegral.integral_sub
          (hfcont.intervalIntegrable 0 (δ / 2))
          (continuous_const.intervalIntegrable 0 (δ / 2))]
        simp
      rw [hΦeq]
      calc ‖∫ u in (0)..(δ / 2), (f u - 1)‖
          ≤ (1 / 2) * |δ / 2 - 0| := by
            apply intervalIntegral.norm_integral_le_of_norm_le_const
            intro u hu
            simp only [Set.uIoc_of_le (by linarith : (0 : ℝ) ≤ δ / 2)] at hu
            exact le_of_lt (hδball (by
              rw [Metric.mem_ball, dist_eq_norm]
              simp only [sub_zero, Real.norm_eq_abs]
              rw [abs_lt]
              constructor <;> linarith [hu.1, hu.2]))
        _ < δ / 2 := by
            rw [abs_of_pos (by linarith : (0 : ℝ) < δ / 2 - 0)]
            linarith
    rw [hzero, zero_sub, norm_neg] at hbound
    have hnormδ : ‖(δ : ℂ) / 2‖ = δ / 2 := by
      rw [norm_div]
      simp [abs_of_pos hδpos]
    rw [hnormδ] at hbound
    exact lt_irrefl _ hbound
  have hfeq : ∀ x : ℝ, f x = (Φ (x + δ) - Φ x) / Φ δ := by
    intro x
    rw [hΦadd x δ]
    field_simp
    ring
  have hΦdiff : Differentiable ℝ Φ := by
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right
      (hfcont.intervalIntegrable 0 x)
      hfcont.stronglyMeasurable.stronglyMeasurableAtFilter
      hfcont.continuousAt).differentiableAt
  have hfdiff : Differentiable ℝ f := by
    have : f = fun x => (Φ (x + δ) - Φ x) / Φ δ := funext hfeq
    rw [this]
    exact fun x => (((hΦdiff.comp
      (differentiable_id.add_const δ)).sub hΦdiff) x).div_const _
  set c : ℂ := deriv f 0 with hc
  have hderiv : ∀ x : ℝ, deriv f x = f x * c := by
    intro x
    have h1 : HasDerivAt (fun h => f (x + h)) (deriv f x) 0 := by
      have hh := HasDerivAt.comp_const_add x (0 : ℝ)
        (hfdiff (x + 0)).hasDerivAt
      simpa using hh
    have h2 : HasDerivAt (fun h => f x * f h) (f x * c) 0 :=
      HasDerivAt.const_mul (f x) (hfdiff 0).hasDerivAt
    have hfun : (fun h => f (x + h)) = (fun h => f x * f h) :=
      funext fun h => hfadd x h
    rw [hfun] at h1
    exact h1.unique h2
  have hgexp : ∀ x : ℝ, f x = Complex.exp (c * x) := by
    set g : ℝ → ℂ := fun x => f x * Complex.exp (-c * x) with hg
    have hgdiff : Differentiable ℝ g := fun x =>
      (hfdiff x).mul (DifferentiableAt.comp x
        (Complex.differentiable_exp _)
        ((Complex.differentiable_ofReal x).const_mul (-c)))
    have hgderiv : ∀ x : ℝ, deriv g x = 0 := by
      intro x
      have hexp : HasDerivAt (fun y : ℝ => Complex.exp (-c * y))
          (-c * Complex.exp (-c * x)) x := by
        have hh := (((hasDerivAt_id x).ofReal_comp).const_mul (-c)).cexp
        simpa [mul_comm] using hh
      have hh := HasDerivAt.mul (hfdiff x).hasDerivAt hexp
      have hder : deriv g x =
          deriv f x * Complex.exp (-c * (x : ℂ)) +
            f x * (-c * Complex.exp (-c * (x : ℂ))) := hh.deriv
      rw [hder, hderiv x]
      ring
    have hgconst : ∀ x : ℝ, g x = g 0 :=
      fun x => is_const_of_deriv_eq_zero hgdiff hgderiv x 0
    intro x
    have hx := hgconst x
    simp only [hg, hf0] at hx
    simp at hx
    have hexpprod : Complex.exp (-(c * (x : ℂ))) *
        Complex.exp (c * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      simp
    have hfx : f x = (f x * Complex.exp (-(c * (x : ℂ)))) *
        Complex.exp (c * (x : ℂ)) := by
      calc f x = f x * 1 := (mul_one _).symm
        _ = f x * (Complex.exp (-(c * (x : ℂ))) *
            Complex.exp (c * (x : ℂ))) := by rw [hexpprod]
        _ = (f x * Complex.exp (-(c * (x : ℂ)))) *
            Complex.exp (c * (x : ℂ)) := (mul_assoc _ _ _).symm
    rw [hx] at hfx
    simpa using hfx
  have hre : c.re = 0 := by
    have h1 : ‖Complex.exp (c * ((1 : ℝ) : ℂ))‖ = 1 := by
      rw [← hgexp 1]; exact hfnorm 1
    rw [Complex.norm_exp] at h1
    simp at h1
    exact h1
  refine ⟨c.im, fun x => ?_⟩
  apply Circle.ext
  show (φ x : ℂ) = (Circle.exp (c.im * x) : ℂ)
  rw [Circle.coe_exp]
  calc (φ x : ℂ) = f x := rfl
    _ = Complex.exp (c * (x : ℂ)) := hgexp x
    _ = Complex.exp ((c.im * x : ℝ) * Complex.I) := by
        congr 1
        have hc_eq : c = c.im * Complex.I := by
          apply Complex.ext <;> simp [hre]
        rw [hc_eq]
        simp
        ring

/-- A phase homomorphism on `H` continuous at the identity is uniformly
continuous. -/
theorem phaseHom_uniformContinuous {ψ : logPositiveRationals → Circle}
    (hψ : IsPhaseHom ψ) (hcont : ContinuousAt ψ 0) :
    UniformContinuous ψ := by
  refine Metric.uniformContinuous_iff.mpr (fun ε hε => ?_)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδpos, hδ⟩ := hcont ε hε
  refine ⟨δ, hδpos, fun {x y} hxy => ?_⟩
  have hsub : ψ (x - y) * ψ y = ψ x := by
    rw [← hψ (x - y) y, sub_add_cancel]
  have hdist : dist (ψ x) (ψ y) = dist (ψ (x - y)) 1 := by
    have hcoe : ((ψ x : ℂ) - (ψ y : ℂ)) =
        (ψ y : ℂ) * ((ψ (x - y) : ℂ) - 1) := by
      have h1 : (ψ x : ℂ) = (ψ (x - y) : ℂ) * (ψ y : ℂ) := by
        rw [← Circle.coe_mul, hsub]
      rw [h1]
      ring
    calc dist (ψ x) (ψ y) = dist (ψ x : ℂ) (ψ y : ℂ) := rfl
      _ = ‖(ψ x : ℂ) - (ψ y : ℂ)‖ := Complex.dist_eq _ _
      _ = ‖(ψ (x - y) : ℂ) - 1‖ := by
          rw [hcoe, norm_mul, Circle.norm_coe, one_mul]
      _ = dist (ψ (x - y)) (1 : Circle) := by
          rw [← Complex.dist_eq]
          rfl
  rw [hdist, ← phaseHom_zero hψ]
  apply hδ
  have hxy' : dist x y < δ := hxy
  rw [dist_eq_norm] at hxy' ⊢
  have hnorm : ‖x - y‖ = ‖(x : ℝ) - (y : ℝ)‖ := by
    simp [AddSubgroup.coe_sub]
  rw [hnorm] at hxy'
  have h0 : ‖(x - y : logPositiveRationals)‖ =
      ‖((x - y : logPositiveRationals) : ℝ)‖ := by
    simp
  rw [sub_zero, h0]
  simp only [AddSubgroup.coe_sub]
  exact hxy'

/-- Extension under continuity at the identity: a phase homomorphism on
the dense subgroup `H`, continuous at `0`, extends to a continuous
character of `ℝ`. -/
theorem exists_continuous_extension {ψ : logPositiveRationals → Circle}
    (hψ : IsPhaseHom ψ) (hcont : ContinuousAt ψ 0) :
    ∃ Φ : ℝ → Circle, Continuous Φ ∧
      (∀ x y : ℝ, Φ (x + y) = Φ x * Φ y) ∧
      ∀ x : logPositiveRationals, Φ x = ψ x := by
  have huc : UniformContinuous ψ := phaseHom_uniformContinuous hψ hcont
  set Φ : ℝ → Circle := dense_logPositiveRationals.extend ψ with hΦdef
  have hΦcont : Continuous Φ :=
    (dense_logPositiveRationals.uniformContinuous_extend huc).continuous
  have hΦext : ∀ x : logPositiveRationals, Φ x = ψ x :=
    fun x => dense_logPositiveRationals.extend_of_ind huc x
  refine ⟨Φ, hΦcont, ?_, hΦext⟩
  intro x y
  obtain ⟨a, haH, ha⟩ := mem_closure_iff_seq_limit.mp
    (dense_logPositiveRationals x)
  obtain ⟨b, hbH, hb⟩ := mem_closure_iff_seq_limit.mp
    (dense_logPositiveRationals y)
  have hlim1 : Tendsto (fun n => Φ (a n + b n)) atTop (𝓝 (Φ (x + y))) :=
    hΦcont.continuousAt.tendsto.comp (ha.add hb)
  have hlim2 : Tendsto (fun n => Φ (a n + b n)) atTop
      (𝓝 (Φ x * Φ y)) := by
    have heq : (fun n => Φ (a n + b n)) =
        (fun n => Φ (a n) * Φ (b n)) := by
      funext n
      have h1 : Φ (a n + b n) =
          ψ (⟨a n, haH n⟩ + ⟨b n, hbH n⟩) := by
        rw [← hΦext]
        congr 1
      rw [h1, hψ, ← hΦext ⟨a n, haH n⟩, ← hΦext ⟨b n, hbH n⟩]
    rw [heq]
    exact (hΦcont.continuousAt.tendsto.comp ha).mul
      (hΦcont.continuousAt.tendsto.comp hb)
  exact tendsto_nhds_unique hlim1 hlim2

/-- Archimedean continuity at the identity for a rational character:
phase tends to `1` as the rational tends to `1` in the archimedean
topology. No prime logarithms occur in the hypothesis. -/
def ArchimedeanContinuousAtIdentity (χ : ℚ → Circle) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℚ, 0 < q →
    |(q : ℝ) - 1| < δ → dist (χ q) 1 < ε

/-- Prime synchronization from archimedean continuity. -/
theorem synchronization {χ : ℚ → Circle}
    (hχ : IsRationalPhaseCharacter χ)
    (hcont : ArchimedeanContinuousAtIdentity χ) :
    ∃ t : ℝ, (∀ q : ℚ, 0 < q → χ q = Circle.exp (t * Real.log q)) ∧
      ∀ p : ℕ, p.Prime → χ p = Circle.exp (t * Real.log p) := by
  obtain ⟨ψ, hψ, hψχ⟩ := exists_phaseHom_of_rationalCharacter hχ
  have hψcont : ContinuousAt ψ 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := hcont ε hε
    have hexp : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
    rw [Metric.continuousAt_iff] at hexp
    obtain ⟨δ', hδ'pos, hδ'⟩ := hexp δ hδpos
    refine ⟨δ', hδ'pos, fun x hx => ?_⟩
    obtain ⟨q, hq, hqx⟩ := x.2
    have hxψ : ψ x = χ q := by
      have hxeq : x = ⟨Real.log q, log_mem_logPositiveRationals hq⟩ :=
        Subtype.ext hqx.symm
      rw [hxeq]
      exact hψχ q hq
    rw [hxψ, phaseHom_zero hψ]
    apply hδ q hq
    have hxnorm : ‖(x : ℝ)‖ < δ' := by
      have := hx
      rwa [dist_eq_norm, sub_zero] at this
    have hdist0 : dist (x : ℝ) 0 < δ' := by
      rwa [dist_eq_norm, sub_zero]
    have h1 := hδ' hdist0
    rw [Real.exp_zero] at h1
    have hqx' : (x : ℝ) = Real.log q := hqx.symm
    rw [hqx', Real.exp_log (by exact_mod_cast hq)] at h1
    rwa [dist_eq_norm, Real.norm_eq_abs] at h1
  obtain ⟨Φ, hΦcont, hΦadd, hΦext⟩ :=
    exists_continuous_extension hψ hψcont
  obtain ⟨t, ht⟩ := continuous_circle_hom_classification hΦadd hΦcont
  refine ⟨t, fun q hq => ?_, fun p hp => ?_⟩
  · have h1 : χ q =
        Φ (Real.log q) := by
      rw [← hψχ q hq, ← hΦext]
    rw [h1, ht]
  · have hq : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have h1 : χ (p : ℚ) = Circle.exp (t * Real.log (p : ℚ)) := by
      have h2 : χ (p : ℚ) = Φ (Real.log (p : ℚ)) := by
        rw [← hψχ (p : ℚ) hq, ← hΦext]
      rw [h2, ht]
    convert h1 using 2
    simp

/-- Uniqueness of the synchronized parameter: equality of the phases
on all positive rationals extends by density of `H` and continuity to
every real scale variable, and the parameter is then unique. -/
theorem synchronized_parameter_unique {t t' : ℝ}
    (h : ∀ q : ℚ, 0 < q →
      Circle.exp (t * Real.log q) = Circle.exp (t' * Real.log q)) :
    (∀ x : ℝ, Circle.exp (t * x) = Circle.exp (t' * x)) ∧ t = t' := by
  have hext : ∀ x : ℝ, Circle.exp (t * x) = Circle.exp (t' * x) := by
    intro x
    obtain ⟨a, haH, ha⟩ := mem_closure_iff_seq_limit.mp
      (dense_logPositiveRationals x)
    have heqseq : ∀ n, Circle.exp (t * a n) = Circle.exp (t' * a n) := by
      intro n
      obtain ⟨q, hq, hqx⟩ := haH n
      rw [← hqx]
      exact h q hq
    have hlim1 : Tendsto (fun n => Circle.exp (t * a n)) atTop
        (𝓝 (Circle.exp (t * x))) :=
      ((Circle.exp.continuous.comp (continuous_const_mul t)).tendsto x).comp ha
    have hlim2 : Tendsto (fun n => Circle.exp (t' * a n)) atTop
        (𝓝 (Circle.exp (t' * x))) :=
      ((Circle.exp.continuous.comp (continuous_const_mul t')).tendsto x).comp ha
    exact tendsto_nhds_unique hlim1
      (hlim2.congr fun n => (heqseq n).symm)
  refine ⟨hext, ?_⟩
  by_contra hne
  have hd : t - t' ≠ 0 := sub_ne_zero.mpr hne
  have hx := hext (Real.pi / (t - t'))
  have harg : t * (Real.pi / (t - t')) =
      t' * (Real.pi / (t - t')) + Real.pi := by
    field_simp
    ring
  rw [harg, Circle.exp_add] at hx
  have hpi : Circle.exp Real.pi = 1 :=
    mul_left_cancel (a := Circle.exp (t' * (Real.pi / (t - t')))) (by simpa using hx)
  have hpi2 : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    rw [Circle.coe_exp]
    simp [Complex.exp_pi_mul_I]
  rw [hpi2] at hpi
  have hcoe := congrArg (fun z : Circle => (z : ℂ)) hpi
  norm_num at hcoe

/-- The off-orbit counterexample character `χ(q) = exp (π v₃(q))`. -/
noncomputable def threeAdicCharacter (q : ℚ) : Circle :=
  Circle.exp (Real.pi * padicValRat 3 q)

theorem threeAdicCharacter_isRationalPhaseCharacter :
    IsRationalPhaseCharacter threeAdicCharacter := by
  intro q r hq hr
  simp only [threeAdicCharacter, padicValRat.mul hq.ne' hr.ne',
    Int.cast_add, mul_add, Circle.exp_add]

theorem threeAdicCharacter_two : threeAdicCharacter 2 = 1 := by
  have h : padicValRat 3 2 = 0 := by
    have hnat : padicValRat 3 ((2 : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num)]
      simp
    exact_mod_cast hnat
  simp [threeAdicCharacter, h]

theorem threeAdicCharacter_three : threeAdicCharacter 3 = -1 := by
  have h : padicValRat 3 3 = 1 := padicValRat.self (by norm_num)
  simp only [threeAdicCharacter, h, Int.cast_one, mul_one]
  apply Circle.ext
  rw [Circle.coe_exp]
  simp [Complex.exp_pi_mul_I]

/-- The counterexample is not synchronized: continuity cannot be
omitted. -/
theorem threeAdicCharacter_not_synchronized :
    ¬ ∃ t : ℝ, ∀ p : ℕ, p.Prime →
      threeAdicCharacter p = Circle.exp (t * Real.log p) := by
  rintro ⟨t, ht⟩
  have h2 := ht 2 (by norm_num)
  have h3 := ht 3 (by norm_num)
  simp only [Nat.cast_ofNat] at h2 h3
  rw [threeAdicCharacter_two] at h2
  rw [threeAdicCharacter_three] at h3
  have h2' : Circle.exp (t * Real.log 2) = 1 := h2.symm
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp h2'
  have h3' : Circle.exp (t * Real.log 3) = Circle.exp Real.pi := by
    rw [← h3]
    apply Circle.ext
    rw [Circle.coe_exp]
    simp [Complex.exp_pi_mul_I]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp h3'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hkey : ((2 * n + 1 : ℤ) : ℝ) * Real.log 2 =
      ((2 * m : ℤ) : ℝ) * Real.log 3 := by
    have e1 : t * Real.log 2 = m * (2 * Real.pi) := hm
    have e2 : t * Real.log 3 = Real.pi + n * (2 * Real.pi) := by
      have := hn
      linarith [this]
    have hmul : Real.log 3 * (t * Real.log 2) =
        Real.log 2 * (t * Real.log 3) := by ring
    rw [e1, e2] at hmul
    have h3log : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have h2log : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    push_cast
    have hpi' : (0 : ℝ) < Real.pi := Real.pi_pos
    nlinarith [hmul, hpi']
  obtain ⟨hm0, hn0⟩ := log_two_three_int_independent hkey
  omega

/-- The counterexample is inversion-compatible: arithmetic composition
and the involution hold, so those premises do not exclude it. -/
theorem threeAdicCharacter_inv {q : ℚ} (hq : 0 < q) :
    threeAdicCharacter q⁻¹ = (threeAdicCharacter q)⁻¹ := by
  simp [threeAdicCharacter, padicValRat.inv, mul_neg, Circle.exp_neg]

/-- The counterexample violates archimedean continuity at the identity
itself: that hypothesis, and no weaker arithmetic or involution
premise, is what excludes it. -/
theorem threeAdicCharacter_not_archimedeanContinuous :
    ¬ ArchimedeanContinuousAtIdentity threeAdicCharacter := by
  intro hcont
  obtain ⟨t, -, htp⟩ := synchronization
    threeAdicCharacter_isRationalPhaseCharacter hcont
  exact threeAdicCharacter_not_synchronized ⟨t, htp⟩

/-- Boundedness of the circle-valued character is automatic and does
not imply synchronization. -/
theorem bounded_circle_character_not_synchronized :
    (∀ q : ℚ, ‖(threeAdicCharacter q : ℂ)‖ = 1) ∧
      ¬ ∃ t : ℝ, ∀ p : ℕ, p.Prime →
        threeAdicCharacter p = Circle.exp (t * Real.log p) :=
  ⟨fun q => Circle.norm_coe _, threeAdicCharacter_not_synchronized⟩

/-- The real lift of the counterexample is unbounded near the identity:
a different condition from boundedness of the circle-valued character,
not identified with it. -/
theorem threeAdicLift_unbounded_near_identity :
    ∀ M : ℝ, ∃ q : ℚ, 0 < q ∧ |Real.log q| < 1 ∧
      M < |Real.pi * padicValRat 3 q| := by
  intro M
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 0 / Real.pi)
  refine ⟨(3 : ℚ) ^ k / ((3 : ℚ) ^ k + 1), by positivity, ?_, ?_⟩
  · have hqeq : (((3 : ℚ) ^ k / ((3 : ℚ) ^ k + 1) : ℚ) : ℝ) =
        (3 : ℝ) ^ k / ((3 : ℝ) ^ k + 1) := by
      push_cast
      ring
    have hq1 : (0 : ℝ) < ((3 : ℚ) ^ k / ((3 : ℚ) ^ k + 1) : ℚ) := by
      rw [hqeq]; positivity
    have hq2 : (((3 : ℚ) ^ k / ((3 : ℚ) ^ k + 1) : ℚ) : ℝ) < 1 := by
      rw [hqeq]
      apply (div_lt_one (by positivity)).mpr
      linarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
    have hq3 : (1 / 2 : ℝ) ≤
        (((3 : ℚ) ^ k / ((3 : ℚ) ^ k + 1) : ℚ) : ℝ) := by
      rw [hqeq, le_div_iff₀ (by positivity)]
      have h3k : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
      linarith
    rw [abs_lt]
    constructor
    · have hlog : Real.log (1 / 2 : ℝ) ≤
          Real.log (((3 : ℚ) ^ k / ((3 : ℚ) ^ k + 1) : ℚ) : ℝ) :=
        Real.log_le_log (by norm_num) hq3
      have hlog2 : Real.log (2 : ℝ) < 1 := by
        have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
          (by norm_num)
        linarith
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
        zero_sub] at hlog
      linarith
    · have hlog : Real.log (((3 : ℚ) ^ k / ((3 : ℚ) ^ k + 1) : ℚ) : ℝ) < 0 :=
        Real.log_neg (by exact_mod_cast hq1) hq2
      linarith
  · have hval : padicValRat 3 ((3 : ℚ) ^ k / ((3 : ℚ) ^ k + 1)) = k := by
      rw [padicValRat.div (by positivity) (by positivity),
        padicValRat.pow]
      have hself : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (by norm_num)
      rw [hself, mul_one]
      have hden : padicValRat 3 ((3 : ℚ) ^ k + 1) = 0 := by
        have hnat : ((3 : ℚ) ^ k + 1) = ((3 ^ k + 1 : ℕ) : ℚ) := by
          push_cast
          ring
        rw [hnat, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd ?_]
        · simp
        intro hdvd
        have h1 : 3 ∣ 3 ^ k + 1 := hdvd
        have h2 : 3 ∣ 3 ^ k := by
          cases k with
          | zero => simp at h1
          | succ k => exact dvd_pow_self 3 (by omega)
        have : 3 ∣ 1 := by
          obtain ⟨c, hc⟩ := h1
          obtain ⟨d, hd⟩ := h2
          exact ⟨c - d, by omega⟩
        norm_num at this
      rw [hden, sub_zero]
    rw [hval]
    have hk' : M / Real.pi < k :=
      lt_of_le_of_lt (by
        apply div_le_div_of_nonneg_right (le_max_left M 0)
        exact Real.pi_pos.le) hk
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le (by positivity))]
    have hpi := Real.pi_pos
    rw [div_lt_iff₀ hpi] at hk'
    rw [mul_comm]
    exact hk'

/-- Generalized eigenfunction of translation in the logarithmic scale
variable: pointwise eigenfunction, not square-integrable, hence not an
ordinary `L²` eigenvector. -/
theorem generalized_eigenfunction_not_L2 (t : ℝ) :
    (∀ a x : ℝ, Complex.exp (t * (x + a) * Complex.I) =
      Complex.exp (t * a * Complex.I) * Complex.exp (t * x * Complex.I)) ∧
      ¬ MeasureTheory.Integrable
        (fun x : ℝ => ‖Complex.exp (t * x * Complex.I)‖ ^ 2) := by
  refine ⟨fun a x => by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring, ?_⟩
  have hnorm : (fun x : ℝ => ‖Complex.exp (t * x * Complex.I)‖ ^ 2) =
      fun _ => 1 := by
    funext x
    rw [Complex.norm_exp]
    simp
  rw [hnorm, MeasureTheory.integrable_const_iff]
  simp only [one_ne_zero, false_or]
  intro hfin
  have htop := hfin.measure_univ_lt_top
  simp at htop

end GppArchimedeanSync

#print axioms GppArchimedeanSync.dense_logPositiveRationals
#print axioms GppArchimedeanSync.exists_phaseHom_of_rationalCharacter
#print axioms GppArchimedeanSync.exists_rationalCharacter_of_phaseHom
#print axioms GppArchimedeanSync.continuous_circle_hom_classification
#print axioms GppArchimedeanSync.exists_continuous_extension
#print axioms GppArchimedeanSync.synchronization
#print axioms GppArchimedeanSync.synchronized_parameter_unique
#print axioms GppArchimedeanSync.threeAdicCharacter_not_synchronized
#print axioms GppArchimedeanSync.threeAdicCharacter_inv
#print axioms GppArchimedeanSync.threeAdicCharacter_not_archimedeanContinuous
#print axioms GppArchimedeanSync.bounded_circle_character_not_synchronized
#print axioms GppArchimedeanSync.threeAdicLift_unbounded_near_identity
#print axioms GppArchimedeanSync.generalized_eigenfunction_not_L2
