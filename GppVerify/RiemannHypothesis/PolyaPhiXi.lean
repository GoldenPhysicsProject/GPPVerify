import GppVerify.RiemannHypothesis.PolyaPhi
import GppVerify.RiemannHypothesis.LogDerivativeZeroFree

/-!
# The Fourier transform of Pólya's `Φ` is `ξ(½ + it)`

With `Φ = ½ (T'' − T/4)` and `T(u) = e^{u/2} θ(e^{2u})` (`PolyaPhi`), and `G = T − e^{u/2}`
(so `Φ = ½ (G'' − G/4)`):

* `completedRiemannZeta_eq_integral`: for `Re s > 1`, `Λ(s) = ∫ G(u) e^{(s−½)u} du` (Mathlib's Mellin
  representation of the completed zeta, in the log-scale variable).
* `G_neg_eq`, `deriv_G_neg_eq`, `deriv_deriv_G_neg_eq`: reflection formulas for `G, G', G''`.
* `integrable_G`, `integrable_G'`, `integrable_G''`: `G^{(k)}(u) e^{au}` is integrable for `Re a > ½`
  (double-exponential decay at `+∞`, `e^{−u/2}` growth at `−∞`).
* `laplace_second`: integration by parts, `∫ G'' e^{au} = a² ∫ G e^{au}`.
* `laplace_Phi_eq_xi`: for `Re s > 1`, `∫ Φ(u) e^{(s−½)u} du = ½ s (s−1) Λ(s)`.
* `differentiable_laplacePhi`: the left side is entire (Mathlib's Mellin differentiability, with the
  decay of `Φ` in the variable `x = e^u`).
* `laplacePhi_eq_xi`: **`∫ Φ(u) e^{(s−½)u} du = ξ(s)` for every `s ∈ ℂ`** (identity theorem), with
  `ξ = GppLogDerivZeroFree.xi`.
* `fourier_Phi_eq_xi`: **`∫ Φ(u) e^{itu} du = ξ(½ + it)`** for real `t`.

Status: all statements **proved**. Imports Mathlib, `PolyaPhi` and `LogDerivativeZeroFree` only.
No `sorry`, no axiom.
-/

open Complex Filter Topology Metric HurwitzZeta MeasureTheory Set
open scoped Real

namespace GppPolyaPhi

/-- Substitution `y = e^x` for integrals over the whole line. -/
theorem integral_Ioi_eq_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ y in Ioi (0 : ℝ), g y = ∫ x : ℝ, Real.exp x • g (Real.exp x) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ)) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x _ y _ hxy => Real.exp_injective hxy) g
  rw [Set.image_univ, Real.range_exp] at h
  simpa [abs_of_pos (Real.exp_pos _)] using h


theorem cpow_exp (v : ℝ) (w : ℂ) : ((Real.exp v : ℝ) : ℂ) ^ w = cexp (w * v) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos v).ne'),
    ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp, mul_comm]

/-- **The completed zeta as a two-sided Laplace integral of `G`**, for `Re s > 1`. -/
theorem completedRiemannZeta_eq_integral {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s = ∫ u : ℝ, ((G u : ℝ) : ℂ) * cexp ((s - 1 / 2) * u) := by
  have hk : (hurwitzEvenFEPair 0).k < (s / 2).re := by
    show (1 / 2 : ℝ) < (s / 2).re
    simp only [Complex.div_ofNat_re]; linarith
  have hM := (hurwitzEvenFEPair 0).hasMellin hk
  have e1 : completedRiemannZeta s = (hurwitzEvenFEPair 0).Λ (s / 2) / 2 := rfl
  rw [e1, ← hM.2]
  unfold mellin
  rw [integral_Ioi_eq_exp]
  have e2 : ∀ v : ℝ, (Real.exp v : ℝ) • ((((Real.exp v : ℝ) : ℂ) ^ (s / 2 - 1)) •
      ((hurwitzEvenFEPair 0).f (Real.exp v) - (hurwitzEvenFEPair 0).f₀)) =
      cexp (s / 2 * v) * (((evenKernel 0 (Real.exp v) : ℝ) : ℂ) - 1) := by
    intro v
    simp only [hurwitzEvenFEPair, Function.comp, if_true, smul_eq_mul, Complex.real_smul]
    rw [cpow_exp, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [e2]
  -- now `∫ v, cexp (s/2 * v) * (θ(e^v) - 1)` ; rescale v = 2u
  have e3 : ∀ u : ℝ, cexp (s / 2 * ((2 * u : ℝ) : ℂ)) * (((evenKernel 0 (Real.exp (2 * u)) : ℝ) : ℂ) - 1)
      = ((G u : ℝ) : ℂ) * cexp ((s - 1 / 2) * u) := by
    intro u
    rw [ofReal_G, gc]
    have : cexp (s / 2 * ((2 * u : ℝ) : ℂ)) = cexp ((u : ℂ) / 2) * cexp ((s - 1 / 2) * u) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h4 : ((Real.exp (2 * u) : ℝ) : ℂ) = cexp (2 * (u : ℂ)) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [this, evenKernel_zero_eq, h4]
    ring
  set h : ℝ → ℂ := fun v => cexp (s / 2 * (v : ℂ)) * (((evenKernel 0 (Real.exp v) : ℝ) : ℂ) - 1)
    with hh
  have hs2 : ∫ v : ℝ, h v = 2 • ∫ u : ℝ, h (2 * u) := by
    have := MeasureTheory.Measure.integral_comp_mul_left h (2 : ℝ)
    rw [this]
    simp
  have hcongr : ∫ u : ℝ, h (2 * u) = ∫ u : ℝ, ((G u : ℝ) : ℂ) * cexp ((s - 1 / 2) * u) :=
    integral_congr_ae (Eventually.of_forall fun u => e3 u)
  show (∫ v : ℝ, h v) / 2 = _
  rw [hs2, hcongr]
  simp


/-! ### Reflection formulas for `G` and its derivatives -/

theorem G_neg_eq (u : ℝ) : G u = Real.exp (-u / 2) - Real.exp (u / 2) + G (-u) := by
  unfold G; rw [T_neg u]; ring_nf

theorem G_differentiable : Differentiable ℝ G := G_contDiff.differentiable (by simp)

theorem G'_differentiable : Differentiable ℝ (deriv G) :=
  ((contDiff_infty_iff_deriv.mp G_contDiff).2).differentiable (by simp)

theorem hasDerivAt_exp_half (c x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (c * x)) (c * Real.exp (c * x)) x := by
  have := ((hasDerivAt_id x).const_mul c).exp
  simpa [mul_comm] using this

theorem hasDerivAt_G_comp_neg (u : ℝ) : HasDerivAt (fun x : ℝ => G (-x)) (-(deriv G (-u))) u := by
  have hd : DifferentiableAt ℝ (fun x : ℝ => G (-x)) u :=
    DifferentiableAt.comp u (G_differentiable (-u)) differentiableAt_id.neg
  have := hd.hasDerivAt
  rwa [deriv_comp_neg] at this

theorem deriv_G_neg_eq (u : ℝ) :
    deriv G u = -(1 / 2) * Real.exp (-u / 2) - 1 / 2 * Real.exp (u / 2) - deriv G (-u) := by
  have e : ((fun x : ℝ => Real.exp ((-1 / 2) * x) - Real.exp ((1 / 2) * x)) + fun x => G (-x)) = G := by
    funext x
    simp only [Pi.add_apply]
    rw [G_neg_eq x]; congr 2 <;> ring_nf
  have h1 : HasDerivAt (fun x : ℝ => Real.exp ((-1 / 2) * x) - Real.exp ((1 / 2) * x))
      ((-1 / 2) * Real.exp ((-1 / 2) * u) - (1 / 2) * Real.exp ((1 / 2) * u)) u :=
    (hasDerivAt_exp_half (-1 / 2) u).sub (hasDerivAt_exp_half (1 / 2) u)
  have h3 := h1.add (hasDerivAt_G_comp_neg u)
  have := h3.deriv
  rw [e] at this
  rw [this]
  have a1 : (-1 / 2 : ℝ) * u = -u / 2 := by ring
  have a2 : (1 / 2 : ℝ) * u = u / 2 := by ring
  rw [a1, a2]; ring


theorem hasDerivAt_G'_comp_neg (u : ℝ) :
    HasDerivAt (fun x : ℝ => deriv G (-x)) (-(deriv (deriv G) (-u))) u := by
  have hd : DifferentiableAt ℝ (fun x : ℝ => deriv G (-x)) u :=
    DifferentiableAt.comp u (G'_differentiable (-u)) differentiableAt_id.neg
  have := hd.hasDerivAt
  rwa [deriv_comp_neg] at this

theorem deriv_deriv_G_neg_eq (u : ℝ) :
    deriv (deriv G) u = 1 / 4 * Real.exp (-u / 2) - 1 / 4 * Real.exp (u / 2) + deriv (deriv G) (-u) := by
  have e : ((fun x : ℝ => (-(1 / 2) * Real.exp ((-1 / 2) * x) - 1 / 2 * Real.exp ((1 / 2) * x))) -
      fun x => deriv G (-x)) = deriv G := by
    funext x
    simp only [Pi.sub_apply]
    rw [deriv_G_neg_eq x]
    have a1 : (-1 / 2 : ℝ) * x = -x / 2 := by ring
    have a2 : (1 / 2 : ℝ) * x = x / 2 := by ring
    rw [a1, a2]
  have h1 : HasDerivAt (fun x : ℝ => (-(1 / 2) * Real.exp ((-1 / 2) * x) - 1 / 2 * Real.exp ((1 / 2) * x)))
      (-(1 / 2) * ((-1 / 2) * Real.exp ((-1 / 2) * u)) - 1 / 2 * ((1 / 2) * Real.exp ((1 / 2) * u))) u :=
    ((hasDerivAt_exp_half (-1 / 2) u).const_mul (-(1 / 2))).sub
      ((hasDerivAt_exp_half (1 / 2) u).const_mul (1 / 2))
  have h3 := h1.sub (hasDerivAt_G'_comp_neg u)
  have := h3.deriv
  rw [e] at this
  rw [this]
  have a1 : (-1 / 2 : ℝ) * u = -u / 2 := by ring
  have a2 : (1 / 2 : ℝ) * u = u / 2 := by ring
  rw [a1, a2]; ring


/-! ### Size of `G`, `G'`, `G''` -/

theorem abs_G_le_Bf {u : ℝ} (hu : 1 ≤ u) : |G u| ≤ Bf u := by
  have := norm_gc_le_Bf hu (z := (u : ℂ)) (by simp)
  rw [← ofReal_G u, Complex.norm_real, Real.norm_eq_abs] at this
  exact this

theorem abs_deriv_G_le_Bf {u : ℝ} (hu : 1 ≤ u) : |deriv G u| ≤ 8 * Bf u := by
  have := deriv_gc_le hu (z := (u : ℂ)) (by simp)
  rw [← deriv_G_transfer u, Complex.norm_real, Real.norm_eq_abs] at this
  exact this

theorem abs_deriv_deriv_G_le_Bf {u : ℝ} (hu : 1 ≤ u) : |deriv (deriv G) u| ≤ 64 * Bf u := by
  have := deriv_deriv_gc_le hu
  rw [← deriv_deriv_G_transfer u, Complex.norm_real, Real.norm_eq_abs] at this
  exact this

/-- A continuous function that is `≤ 256 e^{−e^{2u}}` for `u ≥ 1` decays faster than every
exponential on `[0, ∞)`. -/
theorem exp_decay_of_super {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ u : ℝ, 1 ≤ u → |f u| ≤ 256 * Real.exp (-Real.exp (2 * u))) (N : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |f u| ≤ C * Real.exp (-(N : ℝ) * u) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max (256 * (N.factorial : ℝ)) (M * Real.exp N), fun u hu0 => ?_⟩
  by_cases hu : 1 ≤ u
  · have h1 := h u hu
    have h2 : Real.exp (-Real.exp (2 * u)) ≤ (N.factorial : ℝ) * Real.exp (-(N : ℝ) * u) := by
      have hx := Real.pow_div_factorial_le_exp (Real.exp (2 * u)) (Real.exp_pos _).le N
      have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
      have hpow : (Real.exp (2 * u)) ^ N = Real.exp (2 * N * u) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow] at hx
      have hexp : Real.exp (-(N : ℝ) * u) ≥ Real.exp (-(2 * N * u)) := by
        apply Real.exp_le_exp.mpr; nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hx' : Real.exp (2 * N * u) ≤ (N.factorial : ℝ) * Real.exp (Real.exp (2 * u)) := by
        have h := (div_le_iff₀ hfac).mp hx
        linarith [mul_comm (Real.exp (Real.exp (2 * u))) (N.factorial : ℝ)]
      have h3 : Real.exp (-Real.exp (2 * u)) * Real.exp (2 * N * u) ≤ (N.factorial : ℝ) := by
        calc Real.exp (-Real.exp (2 * u)) * Real.exp (2 * N * u)
            ≤ Real.exp (-Real.exp (2 * u)) * ((N.factorial : ℝ) * Real.exp (Real.exp (2 * u))) :=
              mul_le_mul_of_nonneg_left hx' (Real.exp_pos _).le
          _ = (N.factorial : ℝ) := by
              rw [mul_comm (N.factorial : ℝ), ← mul_assoc, ← Real.exp_add]; simp
      have h4 : Real.exp (-Real.exp (2 * u)) ≤ (N.factorial : ℝ) * Real.exp (-(2 * N * u)) := by
        have e : Real.exp (-Real.exp (2 * u)) = Real.exp (-Real.exp (2 * u)) * Real.exp (2 * N * u) *
            Real.exp (-(2 * N * u)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
        calc Real.exp (-Real.exp (2 * u))
            = Real.exp (-Real.exp (2 * u)) * Real.exp (2 * N * u) * Real.exp (-(2 * N * u)) := e
          _ ≤ (N.factorial : ℝ) * Real.exp (-(2 * N * u)) := by gcongr
      calc Real.exp (-Real.exp (2 * u)) ≤ (N.factorial : ℝ) * Real.exp (-(2 * N * u)) := h4
        _ ≤ (N.factorial : ℝ) * Real.exp (-(N : ℝ) * u) := by gcongr
    calc |f u| ≤ 256 * Real.exp (-Real.exp (2 * u)) := h1
      _ ≤ 256 * ((N.factorial : ℝ) * Real.exp (-(N : ℝ) * u)) := by gcongr
      _ = (256 * (N.factorial : ℝ)) * Real.exp (-(N : ℝ) * u) := by ring
      _ ≤ max (256 * (N.factorial : ℝ)) (M * Real.exp N) * Real.exp (-(N : ℝ) * u) := by
          gcongr; exact le_max_left _ _
  · rw [not_le] at hu
    have h1 := hM u ⟨hu0, hu.le⟩
    rw [Real.norm_eq_abs] at h1
    have hM0 : 0 ≤ M := (abs_nonneg _).trans h1
    have h2 : Real.exp (-(N : ℝ)) ≤ Real.exp (-(N : ℝ) * u) := by
      apply Real.exp_le_exp.mpr; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    calc |f u| ≤ M := h1
      _ = M * Real.exp N * Real.exp (-(N : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ M * Real.exp N * Real.exp (-(N : ℝ) * u) := by gcongr
      _ ≤ max (256 * (N.factorial : ℝ)) (M * Real.exp N) * Real.exp (-(N : ℝ) * u) := by
          gcongr; exact le_max_right _ _


/-- Integrability of `f(u) e^{a u}` from a super-exponential bound on `[0,∞)` and an
`e^{−u/2}` bound on `(−∞,0]`, when `Re a > 1/2`. -/
theorem integrable_laplace {f : ℝ → ℝ} (hf : Continuous f)
    (hpos : ∀ N : ℕ, ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |f u| ≤ C * Real.exp (-(N : ℝ) * u))
    (hneg : ∃ C : ℝ, ∀ u : ℝ, u ≤ 0 → |f u| ≤ C * Real.exp (-u / 2))
    {a : ℂ} (ha : 1 / 2 < a.re) :
    Integrable (fun u : ℝ => ((f u : ℝ) : ℂ) * cexp (a * u)) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => ((f u : ℝ) : ℂ) * cexp (a * u)) volume :=
    ((Complex.continuous_ofReal.comp hf).mul (by fun_prop)).aestronglyMeasurable
  have hnorm : ∀ u : ℝ, ‖((f u : ℝ) : ℂ) * cexp (a * u)‖ = |f u| * Real.exp (a.re * u) := by
    intro u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    simp
  obtain ⟨Cn, hCn⟩ := hneg
  obtain ⟨N0, hN0⟩ := exists_nat_gt a.re
  obtain ⟨Cp, hCp⟩ := hpos N0
  have h1 : IntegrableOn (fun u : ℝ => ((f u : ℝ) : ℂ) * cexp (a * u)) (Set.Iic 0) volume := by
    have hg : IntegrableOn (fun u : ℝ => Cn * Real.exp ((a.re - 1 / 2) * u)) (Set.Iic 0) volume :=
      (integrableOn_exp_mul_Iic (by linarith) 0).const_mul Cn
    refine hg.mono' hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun u hu => ?_)
    rw [hnorm]
    calc |f u| * Real.exp (a.re * u) ≤ (Cn * Real.exp (-u / 2)) * Real.exp (a.re * u) := by
          gcongr; exact hCn u hu
      _ = Cn * Real.exp ((a.re - 1 / 2) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2 : IntegrableOn (fun u : ℝ => ((f u : ℝ) : ℂ) * cexp (a * u)) (Set.Ici 0) volume := by
    have hg : IntegrableOn (fun u : ℝ => Cp * Real.exp ((a.re - N0) * u)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul Cp
    have hg' : IntegrableOn (fun u : ℝ => Cp * Real.exp ((a.re - N0) * u)) (Set.Ici 0) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr hg
    refine hg'.mono' hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun u hu => ?_)
    rw [hnorm]
    calc |f u| * Real.exp (a.re * u) ≤ (Cp * Real.exp (-(N0 : ℝ) * u)) * Real.exp (a.re * u) := by
          gcongr; exact hCp u hu
      _ = Cp * Real.exp ((a.re - N0) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have := h1.union h2
  rwa [Set.Iic_union_Ici, integrableOn_univ] at this


theorem continuous_G : Continuous G := G_contDiff.continuous
theorem continuous_G' : Continuous (deriv G) := ((contDiff_infty_iff_deriv.mp G_contDiff).2).continuous
theorem continuous_G'' : Continuous (deriv (deriv G)) :=
  (((contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp G_contDiff).2)).2)).continuous

theorem G_pos_decay (N : ℕ) : ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |G u| ≤ C * Real.exp (-(N : ℝ) * u) :=
  exp_decay_of_super continuous_G (fun u hu => by
    have h1 := abs_G_le_Bf hu; have h2 := Bf_le hu
    have : 0 ≤ Real.exp (-Real.exp (2 * u)) := (Real.exp_pos _).le
    nlinarith) N

theorem G'_pos_decay (N : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |deriv G u| ≤ C * Real.exp (-(N : ℝ) * u) :=
  exp_decay_of_super continuous_G' (fun u hu => by
    have h1 := abs_deriv_G_le_Bf hu; have h2 := Bf_le hu
    have : 0 ≤ Real.exp (-Real.exp (2 * u)) := (Real.exp_pos _).le
    nlinarith) N

theorem G''_pos_decay (N : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |deriv (deriv G) u| ≤ C * Real.exp (-(N : ℝ) * u) :=
  exp_decay_of_super continuous_G'' (fun u hu => by
    have h1 := abs_deriv_deriv_G_le_Bf hu; have h2 := Bf_le hu
    have : 0 ≤ Real.exp (-Real.exp (2 * u)) := (Real.exp_pos _).le
    nlinarith) N

theorem exp_half_le_one {u : ℝ} (hu : u ≤ 0) : Real.exp (u / 2) ≤ 1 := by
  rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)

theorem one_le_exp_neg_half {u : ℝ} (hu : u ≤ 0) : 1 ≤ Real.exp (-u / 2) := by
  rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)

theorem G_neg_bound : ∃ C : ℝ, ∀ u : ℝ, u ≤ 0 → |G u| ≤ C * Real.exp (-u / 2) := by
  obtain ⟨C0, h0⟩ := G_pos_decay 0
  refine ⟨2 + |C0|, fun u hu => ?_⟩
  have h := h0 (-u) (by linarith)
  simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at h
  have e1 := exp_half_le_one hu
  have e2 := one_le_exp_neg_half hu
  have e3 := Real.exp_pos (u / 2)
  rw [G_neg_eq u]
  calc |Real.exp (-u / 2) - Real.exp (u / 2) + G (-u)|
      ≤ |Real.exp (-u / 2) - Real.exp (u / 2)| + |G (-u)| := abs_add_le _ _
    _ ≤ (Real.exp (-u / 2) + Real.exp (u / 2)) + |C0| := by
        have h1 : |Real.exp (-u / 2) - Real.exp (u / 2)| ≤ Real.exp (-u / 2) + Real.exp (u / 2) := by
          have := abs_sub (Real.exp (-u / 2)) (Real.exp (u / 2))
          rwa [abs_of_pos (Real.exp_pos _), abs_of_pos e3] at this
        exact add_le_add h1 (h.trans (le_abs_self _))
    _ ≤ (2 + |C0|) * Real.exp (-u / 2) := by nlinarith [abs_nonneg C0]

theorem G'_neg_bound : ∃ C : ℝ, ∀ u : ℝ, u ≤ 0 → |deriv G u| ≤ C * Real.exp (-u / 2) := by
  obtain ⟨C0, h0⟩ := G'_pos_decay 0
  refine ⟨1 + |C0|, fun u hu => ?_⟩
  have h := h0 (-u) (by linarith)
  simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at h
  have e1 := exp_half_le_one hu
  have e2 := one_le_exp_neg_half hu
  have e3 := Real.exp_pos (u / 2)
  have e4 := Real.exp_pos (-u / 2)
  rw [deriv_G_neg_eq u]
  have hb : |-(1 / 2) * Real.exp (-u / 2) - 1 / 2 * Real.exp (u / 2) - deriv G (-u)|
      ≤ 1 / 2 * Real.exp (-u / 2) + 1 / 2 * Real.exp (u / 2) + |deriv G (-u)| := by
    calc _ ≤ |-(1 / 2) * Real.exp (-u / 2) - 1 / 2 * Real.exp (u / 2)| + |deriv G (-u)| :=
          abs_sub _ _
      _ ≤ _ := by
        gcongr
        calc |-(1 / 2) * Real.exp (-u / 2) - 1 / 2 * Real.exp (u / 2)|
            ≤ |-(1 / 2) * Real.exp (-u / 2)| + |1 / 2 * Real.exp (u / 2)| := abs_sub _ _
          _ = _ := by
            rw [abs_mul, abs_mul, abs_of_pos e3, abs_of_pos e4]; norm_num
  calc _ ≤ _ := hb
    _ ≤ (1 + |C0|) * Real.exp (-u / 2) := by nlinarith [abs_nonneg C0, h.trans (le_abs_self _)]

theorem G''_neg_bound : ∃ C : ℝ, ∀ u : ℝ, u ≤ 0 → |deriv (deriv G) u| ≤ C * Real.exp (-u / 2) := by
  obtain ⟨C0, h0⟩ := G''_pos_decay 0
  refine ⟨1 + |C0|, fun u hu => ?_⟩
  have h := h0 (-u) (by linarith)
  simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at h
  have e1 := exp_half_le_one hu
  have e2 := one_le_exp_neg_half hu
  have e3 := Real.exp_pos (u / 2)
  have e4 := Real.exp_pos (-u / 2)
  rw [deriv_deriv_G_neg_eq u]
  have hb : |1 / 4 * Real.exp (-u / 2) - 1 / 4 * Real.exp (u / 2) + deriv (deriv G) (-u)|
      ≤ 1 / 4 * Real.exp (-u / 2) + 1 / 4 * Real.exp (u / 2) + |deriv (deriv G) (-u)| := by
    calc _ ≤ |1 / 4 * Real.exp (-u / 2) - 1 / 4 * Real.exp (u / 2)| + |deriv (deriv G) (-u)| :=
          abs_add_le _ _
      _ ≤ _ := by
        gcongr
        calc |1 / 4 * Real.exp (-u / 2) - 1 / 4 * Real.exp (u / 2)|
            ≤ |1 / 4 * Real.exp (-u / 2)| + |1 / 4 * Real.exp (u / 2)| := abs_sub _ _
          _ = _ := by
            rw [abs_mul, abs_mul, abs_of_pos e3, abs_of_pos e4]; norm_num
  calc _ ≤ _ := hb
    _ ≤ (1 + |C0|) * Real.exp (-u / 2) := by nlinarith [abs_nonneg C0, h.trans (le_abs_self _)]

theorem integrable_G {a : ℂ} (ha : 1 / 2 < a.re) :
    Integrable (fun u : ℝ => ((G u : ℝ) : ℂ) * cexp (a * u)) :=
  integrable_laplace continuous_G G_pos_decay G_neg_bound ha

theorem integrable_G' {a : ℂ} (ha : 1 / 2 < a.re) :
    Integrable (fun u : ℝ => ((deriv G u : ℝ) : ℂ) * cexp (a * u)) :=
  integrable_laplace continuous_G' G'_pos_decay G'_neg_bound ha

theorem integrable_G'' {a : ℂ} (ha : 1 / 2 < a.re) :
    Integrable (fun u : ℝ => ((deriv (deriv G) u : ℝ) : ℂ) * cexp (a * u)) :=
  integrable_laplace continuous_G'' G''_pos_decay G''_neg_bound ha


/-- Integration by parts for Laplace-type integrals on the whole line. -/
theorem ibp_laplace {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) {a : ℂ}
    (h1 : Integrable (fun u : ℝ => ((F u : ℝ) : ℂ) * cexp (a * u)))
    (h2 : Integrable (fun u : ℝ => ((F' u : ℝ) : ℂ) * cexp (a * u))) :
    a * ∫ u : ℝ, ((F u : ℝ) : ℂ) * cexp (a * u) = - ∫ u : ℝ, ((F' u : ℝ) : ℂ) * cexp (a * u) := by
  have hu : ∀ x ∈ tsupport (fun u : ℝ => cexp (a * u)),
      HasDerivAt (fun u : ℝ => ((F u : ℝ) : ℂ)) ((F' x : ℝ) : ℂ) x := fun x _ => (hF x).ofReal_comp
  have hv : ∀ x ∈ tsupport (fun u : ℝ => ((F u : ℝ) : ℂ)),
      HasDerivAt (fun u : ℝ => cexp (a * u)) (a * cexp (a * x)) x := by
    intro x _
    have h : HasDerivAt (fun z : ℂ => cexp (a * z)) (cexp (a * (x : ℂ)) * a) (x : ℂ) := by
      simpa using ((hasDerivAt_id (x : ℂ)).const_mul a).cexp
    have := h.comp_ofReal
    simpa [mul_comm] using this
  have huv' : Integrable ((fun u : ℝ => ((F u : ℝ) : ℂ)) * fun u : ℝ => a * cexp (a * u)) := by
    have := h1.const_mul a
    refine this.congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.mul_apply]; ring
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' h2 h1
  calc a * ∫ u : ℝ, ((F u : ℝ) : ℂ) * cexp (a * u)
      = ∫ u : ℝ, ((F u : ℝ) : ℂ) * (a * cexp (a * u)) := by
        rw [← integral_const_mul]; congr 1; funext u; ring
    _ = _ := key

theorem hasDerivAt_G (x : ℝ) : HasDerivAt G (deriv G x) x := (G_differentiable x).hasDerivAt
theorem hasDerivAt_G' (x : ℝ) : HasDerivAt (deriv G) (deriv (deriv G) x) x :=
  (G'_differentiable x).hasDerivAt

/-- `∫ G'' e^{au} = a² ∫ G e^{au}` for `Re a > 1/2`. -/
theorem laplace_second {a : ℂ} (ha : 1 / 2 < a.re) :
    ∫ u : ℝ, ((deriv (deriv G) u : ℝ) : ℂ) * cexp (a * u) =
      a ^ 2 * ∫ u : ℝ, ((G u : ℝ) : ℂ) * cexp (a * u) := by
  have s1 := ibp_laplace hasDerivAt_G (integrable_G ha) (integrable_G' ha)
  have s2 := ibp_laplace hasDerivAt_G' (integrable_G' ha) (integrable_G'' ha)
  have e1 : ∫ u : ℝ, ((deriv G u : ℝ) : ℂ) * cexp (a * u) =
      -(a * ∫ u : ℝ, ((G u : ℝ) : ℂ) * cexp (a * u)) := by rw [s1]; ring
  rw [e1] at s2
  have : ∫ u : ℝ, ((deriv (deriv G) u : ℝ) : ℂ) * cexp (a * u) =
      -(a * -(a * ∫ u : ℝ, ((G u : ℝ) : ℂ) * cexp (a * u))) := by
    rw [← neg_neg (∫ u : ℝ, ((deriv (deriv G) u : ℝ) : ℂ) * cexp (a * u)), ← s2]
  rw [this]; ring

/-- `∫ Φ e^{au} = ½ (a² − ¼) ∫ G e^{au}` for `Re a > 1/2`. -/
theorem laplace_Phi {a : ℂ} (ha : 1 / 2 < a.re) :
    ∫ u : ℝ, ((Phi u : ℝ) : ℂ) * cexp (a * u) =
      (1 / 2) * (a ^ 2 - 1 / 4) * ∫ u : ℝ, ((G u : ℝ) : ℂ) * cexp (a * u) := by
  have hfun : ∀ u : ℝ, ((Phi u : ℝ) : ℂ) * cexp (a * u) =
      (1 / 2 : ℂ) * (((deriv (deriv G) u : ℝ) : ℂ) * cexp (a * u)) -
      (1 / 8 : ℂ) * (((G u : ℝ) : ℂ) * cexp (a * u)) := by
    intro u
    rw [Phi_eq_G]; push_cast; ring
  simp_rw [hfun]
  rw [integral_sub ((integrable_G'' ha).const_mul _) ((integrable_G ha).const_mul _),
    integral_const_mul, integral_const_mul, laplace_second ha]
  ring

/-- **For `Re s > 1`: `∫ Φ(u) e^{(s − 1/2) u} du = ½ s (s − 1) Λ(s)`**, `Λ` the completed zeta. -/
theorem laplace_Phi_eq_xi {s : ℂ} (hs : 1 < s.re) :
    ∫ u : ℝ, ((Phi u : ℝ) : ℂ) * cexp ((s - 1 / 2) * u) =
      (1 / 2) * (s * (s - 1)) * completedRiemannZeta s := by
  have ha : 1 / 2 < (s - 1 / 2).re := by simp; linarith
  rw [laplace_Phi ha, completedRiemannZeta_eq_integral hs]
  ring


/-! ### `Φ` in the Mellin variable and entire continuation -/

/-- `Φ` as a function of `x = e^u > 0`. -/
noncomputable def Fx (x : ℝ) : ℂ := ((Phi (Real.log x) : ℝ) : ℂ)

theorem continuousOn_Fx : ContinuousOn Fx (Ioi 0) := by
  have : ContinuousOn (fun x : ℝ => Phi (Real.log x)) (Ioi 0) :=
    continuous_Phi.comp_continuousOn (Real.continuousOn_log.mono (fun x hx => ne_of_gt hx))
  exact Complex.continuous_ofReal.comp_continuousOn this

theorem Fx_top : Fx =O[atTop] fun t : ℝ => Real.exp (-1 * t) := by
  obtain ⟨C, hC⟩ := Phi_decay
  refine Asymptotics.IsBigO.of_bound |C| ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have h1 := hC (Real.log x)
  have h2 : x ^ 2 ≤ Real.exp (2 * |Real.log x|) := by
    have : Real.exp (2 * Real.log x) ≤ Real.exp (2 * |Real.log x|) :=
      Real.exp_le_exp.mpr (by nlinarith [le_abs_self (Real.log x)])
    rwa [show 2 * Real.log x = Real.log x * 2 by ring, Real.exp_mul, Real.exp_log hx0,
      Real.rpow_two] at this
  have h3 : x ≤ x ^ 2 := by nlinarith
  have h4 : Real.exp (-Real.exp (2 * |Real.log x|)) ≤ Real.exp (-1 * x) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Fx, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc |Phi (Real.log x)| ≤ C * Real.exp (-Real.exp (2 * |Real.log x|)) := h1
    _ ≤ |C| * Real.exp (-1 * x) := by
        calc C * Real.exp (-Real.exp (2 * |Real.log x|)) ≤ |C| * Real.exp (-Real.exp (2 * |Real.log x|)) := by
              gcongr; exact le_abs_self C
          _ ≤ |C| * Real.exp (-1 * x) := by gcongr

theorem Fx_bot (b : ℝ) : Fx =O[𝓝[>] 0] fun x : ℝ => x ^ (-b) := by
  obtain ⟨C, hC⟩ := Phi_decay
  obtain ⟨n, hn⟩ := exists_nat_ge ((-b) / 2)
  refine Asymptotics.IsBigO.of_bound (|C| * (n.factorial : ℝ)) ?_
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hev] with x hx
  obtain ⟨hx0, hx1⟩ := hx
  have h1 := hC (Real.log x)
  have h2 : x⁻¹ ^ 2 ≤ Real.exp (2 * |Real.log x|) := by
    have : Real.exp (-(2 * Real.log x)) ≤ Real.exp (2 * |Real.log x|) :=
      Real.exp_le_exp.mpr (by nlinarith [neg_le_abs (Real.log x)])
    rwa [show -(2 * Real.log x) = Real.log x * (-2) by ring, Real.exp_mul, Real.exp_log hx0,
      Real.rpow_neg hx0.le, Real.rpow_two, ← inv_pow] at this
  set y : ℝ := x⁻¹ ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h3 : Real.exp (-y) ≤ (n.factorial : ℝ) * x ^ (2 * n) := by
    have hx' := Real.pow_div_factorial_le_exp y hy0 n
    have hpy : y ^ n = (x ^ (2 * n))⁻¹ := by
      rw [hy, ← pow_mul, inv_pow]
    rw [hpy, div_le_iff₀ hfac] at hx'
    have hxp : 0 < x ^ (2 * n) := by positivity
    have h7 : Real.exp (-y) * (x ^ (2 * n))⁻¹ ≤ (n.factorial : ℝ) := by
      calc Real.exp (-y) * (x ^ (2 * n))⁻¹ ≤ Real.exp (-y) * (Real.exp y * (n.factorial : ℝ)) := by
            gcongr
        _ = (n.factorial : ℝ) := by rw [← mul_assoc, ← Real.exp_add]; simp
    calc Real.exp (-y) = (Real.exp (-y) * (x ^ (2 * n))⁻¹) * x ^ (2 * n) := by
          rw [mul_assoc, inv_mul_cancel₀ hxp.ne', mul_one]
      _ ≤ (n.factorial : ℝ) * x ^ (2 * n) := by gcongr
  have h4 : x ^ (2 * n) ≤ x ^ (-b) := by
    have : x ^ ((2 * n : ℕ) : ℝ) ≤ x ^ (-b) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (by push_cast; linarith)
    rwa [Real.rpow_natCast] at this
  have h5 : Real.exp (-Real.exp (2 * |Real.log x|)) ≤ Real.exp (-y) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Fx, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  calc |Phi (Real.log x)| ≤ C * Real.exp (-Real.exp (2 * |Real.log x|)) := h1
    _ ≤ |C| * ((n.factorial : ℝ) * x ^ (-b)) := by
        have : Real.exp (-Real.exp (2 * |Real.log x|)) ≤ (n.factorial : ℝ) * x ^ (-b) :=
          h5.trans (h3.trans (by gcongr))
        calc C * Real.exp (-Real.exp (2 * |Real.log x|)) ≤ |C| * Real.exp (-Real.exp (2 * |Real.log x|)) := by
              gcongr; exact le_abs_self C
          _ ≤ _ := by gcongr
    _ = |C| * (n.factorial : ℝ) * x ^ (-b) := by ring


/-- The two-sided Laplace transform of `Φ`, `A(s) = ∫ Φ(u) e^{(s−1/2)u} du`. -/
noncomputable def laplacePhi (s : ℂ) : ℂ := ∫ u : ℝ, ((Phi u : ℝ) : ℂ) * cexp ((s - 1 / 2) * u)

theorem mellin_Fx (z : ℂ) : mellin Fx z = ∫ u : ℝ, ((Phi u : ℝ) : ℂ) * cexp (z * u) := by
  unfold mellin
  rw [integral_Ioi_eq_exp]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Fx, Real.log_exp, Complex.real_smul, smul_eq_mul]
  rw [cpow_exp, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  have : cexp ((v : ℂ) + (z - 1) * (v : ℂ)) = cexp (z * (v : ℂ)) := by
    congr 1; ring
  rw [this]; ring

theorem differentiable_mellin_Fx (z : ℂ) : DifferentiableAt ℂ (mellin Fx) z :=
  mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := z.re - 1) one_pos
    (continuousOn_Fx.locallyIntegrableOn measurableSet_Ioi) Fx_top (Fx_bot _) (by linarith)

theorem differentiable_laplacePhi : Differentiable ℂ laplacePhi := by
  intro s
  have h := (differentiable_mellin_Fx (s - 1 / 2)).comp s
    ((differentiableAt_id.sub_const (1 / 2 : ℂ)))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s' => ?_)
  simp [laplacePhi, mellin_Fx]

theorem xi_eq_half_mul {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    GppLogDerivZeroFree.xi s = (1 / 2) * (s * (s - 1)) * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq, GppLogDerivZeroFree.xi]
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h2' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp
  ring

/-- **The Fourier–Laplace transform of Pólya's `Φ` is the entire function `ξ`**:
`∫ Φ(u) e^{(s−1/2)u} du = ξ(s)` for every complex `s`. -/
theorem laplacePhi_eq_xi (s : ℂ) : laplacePhi s = GppLogDerivZeroFree.xi s := by
  have hA : AnalyticOnNhd ℂ laplacePhi univ := fun z _ => differentiable_laplacePhi.analyticAt z
  have hB : AnalyticOnNhd ℂ GppLogDerivZeroFree.xi univ :=
    fun z _ => GppLogDerivZeroFree.differentiable_xi.analyticAt z
  have hev : laplacePhi =ᶠ[𝓝 (2 : ℂ)] GppLogDerivZeroFree.xi := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hz' : 1 < z.re := hz
    have h0 : z ≠ 0 := fun h => by rw [h] at hz'; norm_num at hz'
    have h1 : z ≠ 1 := fun h => by rw [h] at hz'; norm_num at hz'
    rw [xi_eq_half_mul h0 h1]
    exact laplace_Phi_eq_xi hz'
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB isPreconnected_univ (mem_univ _) hev (mem_univ s)

/-- On the critical line: `∫ Φ(u) e^{itu} du = ξ(1/2 + it)`. -/
theorem fourier_Phi_eq_xi (t : ℝ) :
    ∫ u : ℝ, ((Phi u : ℝ) : ℂ) * cexp (I * t * u) = GppLogDerivZeroFree.xi (1 / 2 + I * t) := by
  have h := laplacePhi_eq_xi (1 / 2 + I * t)
  unfold laplacePhi at h
  simpa using h

end GppPolyaPhi

#print axioms GppPolyaPhi.completedRiemannZeta_eq_integral
#print axioms GppPolyaPhi.laplace_second
#print axioms GppPolyaPhi.laplace_Phi_eq_xi
#print axioms GppPolyaPhi.differentiable_laplacePhi
#print axioms GppPolyaPhi.laplacePhi_eq_xi
#print axioms GppPolyaPhi.fourier_Phi_eq_xi
