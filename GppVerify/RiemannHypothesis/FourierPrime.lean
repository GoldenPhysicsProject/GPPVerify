/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.FourierMult
import GppVerify.RiemannHypothesis.ScattProduct
import GppVerify.RiemannHypothesis.ScattCayley

/-!
# The Fourier multipliers of the prime scattering operators

Conjugating the multiplier algebra of `FourierMult` by the unitary Fourier transform
`F = Lp.fourierTransformₗᵢ ℝ ℂ` gives operators `Mop m = F⁻¹ ∘ Mult m ∘ F` on `L²(ℝ)`.

With `T_p = p^{-1/2} τ_{log p}` and `F τ_c = e^{2πicξ} F` (`fourier_shift`):

* `T_p = Mop (p^{-1/2} e^{2πi log p · ξ})`, `T_p^* = Mop (conjugate)`;
* `R_p = (I − T_p)⁻¹ = Mop (1 − p^{-1/2+2πiξ})⁻¹` (Neumann resolvent of the tree);
* **`S_p = Mop ((1 − p^{-1/2−2πiξ}) / (1 − p^{-1/2+2πiξ}))`**, a unimodular symbol;
* `A_p = Mop ((log p)(r_p − 1))`, `P_p = A_p + A_p^* = Mop (2 Re …)`.

For the finite products over primes `p ≤ M`, `S_M`, `E_M`, `P_M` are `Mop` of the pointwise product
and sum of these symbols.
-/

noncomputable section

namespace GppFourierPrime

open MeasureTheory FourierTransform GppAlphaHalfShift GppFourierMult GppCommStabResolvent
  GppScattAdjoint GppScattCayley GppCommStabLag GppScattProduct

/-- The Plancherel unitary `F` on `L²(ℝ)`. -/
def Fi : L2R ≃ₗᵢ[ℂ] L2R := Lp.fourierTransformₗᵢ ℝ ℂ

theorem Fi_apply (f : L2R) : Fi f = (𝓕 f : L2R) := rfl

/-- The multiplier `m` transported to position space: `Mop m = F⁻¹ ∘ Mult m ∘ F`. -/
def Mop {m : ℝ → ℂ} (hm : IsMult m) : L2R →L[ℂ] L2R :=
  Fi.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L (Mult hm) ∘L
    Fi.toContinuousLinearEquiv.toContinuousLinearMap

theorem Mop_apply {m : ℝ → ℂ} (hm : IsMult m) (f : L2R) : Mop hm f = Fi.symm (Mult hm (Fi f)) := rfl

theorem Fi_Mop {m : ℝ → ℂ} (hm : IsMult m) (f : L2R) : Fi (Mop hm f) = Mult hm (Fi f) := by
  rw [Mop_apply, Fi.apply_symm_apply]

theorem Mop_mul {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) :
    Mop hm * Mop hn = Mop (hm.mul hn) := by
  ext f : 1
  apply Fi.injective
  show Fi (Mop hm (Mop hn f)) = Fi (Mop (hm.mul hn) f)
  rw [Fi_Mop, Fi_Mop, Fi_Mop]
  have := congrArg (fun T => T (Fi f)) (Mult_mul hm hn)
  simpa using this

theorem Mop_one : Mop isMult_one = 1 := by
  ext f : 1
  apply Fi.injective
  show Fi (Mop isMult_one f) = Fi f
  rw [Fi_Mop]
  have := congrArg (fun T => T (Fi f)) Mult_one
  simpa using this

theorem Mop_congr {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) (h : ∀ ξ, m ξ = n ξ) :
    Mop hm = Mop hn := by
  have : m = n := funext h
  subst this
  rfl

theorem Mop_comm {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) :
    Mop hm * Mop hn = Mop hn * Mop hm := by
  rw [Mop_mul, Mop_mul]
  exact Mop_congr _ _ fun ξ => mul_comm _ _

theorem adjoint_Mop {m : ℝ → ℂ} (hm : IsMult m) :
    ContinuousLinearMap.adjoint (Mop hm) = Mop hm.conj := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  have h1 : inner ℂ (Mop hm.conj f) g = inner ℂ (Fi (Mop hm.conj f)) (Fi g) :=
    (Fi.inner_map_map _ _).symm
  have h2 : inner ℂ f (Mop hm g) = inner ℂ (Fi f) (Fi (Mop hm g)) :=
    (Fi.inner_map_map _ _).symm
  rw [h1, h2, Fi_Mop, Fi_Mop]
  have := congrArg (fun T : L2R →L[ℂ] L2R => inner ℂ (Fi f) (T (Fi g)))
    (adjoint_Mult hm)
  have h3 : inner ℂ (Mult hm.conj (Fi f)) (Fi g) = inner ℂ (Fi f) (Mult hm (Fi g)) := by
    rw [← adjoint_Mult hm, ContinuousLinearMap.adjoint_inner_left]
  exact h3

theorem Mop_smul (c : ℂ) {m : ℝ → ℂ} (hm : IsMult m) :
    c • Mop hm = Mop (IsMult.mul (m := fun _ => c) ⟨aestronglyMeasurable_const,
      ⟨‖c‖, Filter.Eventually.of_forall fun _ => le_refl _⟩⟩ hm) := by
  ext f : 1
  apply Fi.injective
  show Fi (c • Mop hm f) = Fi (Mop _ f)
  rw [map_smul, Fi_Mop, Fi_Mop]
  refine Lp.ext ?_
  have h1 := Mult_ae hm (Fi f)
  filter_upwards [h1, Lp.coeFn_smul c (Mult hm (Fi f)), Mult_ae
    (IsMult.mul (m := fun _ => c) ⟨aestronglyMeasurable_const,
      ⟨‖c‖, Filter.Eventually.of_forall fun _ => le_refl _⟩⟩ hm) (Fi f)] with ξ e1 e2 e3
  rw [e2]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [e1, e3]
  ring

/-- Translation is the multiplier `e^{2πicξ}`. -/
theorem sh_eq_Mop (c : ℝ) : sh c = Mop (isMult_phase c) := by
  ext f : 1
  apply Fi.injective
  rw [Fi_Mop]
  exact fourier_shift c f

theorem Mop_add {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) :
    Mop (hm.add hn) = Mop hm + Mop hn := by
  ext f : 1
  apply Fi.injective
  show Fi (Mop (hm.add hn) f) = Fi ((Mop hm + Mop hn) f)
  rw [Fi_Mop, add_apply, map_add, Fi_Mop, Fi_Mop, Mult_add]
  rfl

theorem Mop_sub {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) :
    Mop (hm.sub hn) = Mop hm - Mop hn := by
  ext f : 1
  apply Fi.injective
  show Fi (Mop (hm.sub hn) f) = Fi ((Mop hm - Mop hn) f)
  rw [Fi_Mop, sub_apply, map_sub, Fi_Mop, Fi_Mop, Mult_sub]
  rfl

theorem isMult_of_cont {m : ℝ → ℂ} (hc : Continuous m) (C : ℝ) (hb : ∀ ξ, ‖m ξ‖ ≤ C) : IsMult m :=
  ⟨hc.aestronglyMeasurable, ⟨C, Filter.Eventually.of_forall hb⟩⟩

/-! ### The prime symbols -/

/-- `T_p ↔ p^{-1/2} e^{2πi (log p) ξ}`. -/
def tS (p : ℕ+) (ξ : ℝ) : ℂ := (cc p : ℂ) * phase (lg p) ξ

theorem norm_tS (p : ℕ+) (ξ : ℝ) : ‖tS p ξ‖ = cc p := by
  unfold tS
  rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (cc_nonneg p)]

theorem tS_continuous (p : ℕ+) : Continuous (tS p) := by
  unfold tS
  exact continuous_const.mul (phase_continuous _)

theorem isMult_tS (p : ℕ+) : IsMult (tS p) :=
  isMult_of_cont (tS_continuous p) (cc p) fun ξ => (norm_tS p ξ).le

theorem T_eq_Mop (p : ℕ+) : T p = Mop (isMult_tS p) := by
  rw [T_eq, sh_eq_Mop, Mop_smul]
  exact Mop_congr _ _ fun ξ => rfl

theorem Ts_eq_Mop (p : ℕ+) : Ts p = Mop (isMult_tS p).conj := by
  show ContinuousLinearMap.adjoint (T p) = _
  rw [T_eq_Mop, adjoint_Mop]

theorem one_sub_tS_ne {p : ℕ+} (hp : 1 < (p : ℕ)) (ξ : ℝ) : 1 - tS p ξ ≠ 0 := by
  intro h
  have h1 : tS p ξ = 1 := by linear_combination -h
  have := norm_tS p ξ
  rw [h1, norm_one] at this
  exact absurd (cc_lt_one hp) (by rw [← this]; exact lt_irrefl _)

theorem norm_one_sub_tS_ge {p : ℕ+} (ξ : ℝ) : 1 - cc p ≤ ‖1 - tS p ξ‖ := by
  have := norm_sub_norm_le (1 : ℂ) (tS p ξ)
  rw [norm_one, norm_tS] at this
  exact this

/-- `R_p ↔ (1 − p^{-1/2+2πiξ})⁻¹`. -/
def rS (p : ℕ+) (ξ : ℝ) : ℂ := (1 - tS p ξ)⁻¹

theorem rS_continuous {p : ℕ+} (hp : 1 < (p : ℕ)) : Continuous (rS p) := by
  unfold rS
  exact Continuous.inv₀ (continuous_const.sub (tS_continuous p)) (one_sub_tS_ne hp)

theorem norm_rS_le {p : ℕ+} (hp : 1 < (p : ℕ)) (ξ : ℝ) : ‖rS p ξ‖ ≤ (1 - cc p)⁻¹ := by
  unfold rS
  rw [norm_inv]
  have h0 : 0 < 1 - cc p := sub_pos.mpr (cc_lt_one hp)
  exact inv_anti₀ h0 (norm_one_sub_tS_ge ξ)

theorem isMult_rS {p : ℕ+} (hp : 1 < (p : ℕ)) : IsMult (rS p) :=
  isMult_of_cont (rS_continuous hp) _ (norm_rS_le hp)

theorem isMult_one_sub_tS (p : ℕ+) : IsMult (fun ξ => (1 : ℂ) - tS p ξ) :=
  isMult_one.sub (isMult_tS p)

theorem one_sub_T_eq_Mop (p : ℕ+) : 1 - T p = Mop (isMult_one.sub (isMult_tS p)) := by
  rw [Mop_sub isMult_one (isMult_tS p), Mop_one, T_eq_Mop]

theorem R_eq_Mop {p : ℕ+} (hp : 1 < (p : ℕ)) : R p = Mop (isMult_rS hp) := by
  have h1 : Mop (isMult_one.sub (isMult_tS p)) * Mop (isMult_rS hp) = 1 := by
    rw [Mop_mul, ← Mop_one]
    refine Mop_congr _ _ fun ξ => ?_
    show (1 - tS p ξ) * (1 - tS p ξ)⁻¹ = 1
    exact mul_inv_cancel₀ (one_sub_tS_ne hp ξ)
  calc R p = R p * 1 := (mul_one _).symm
    _ = R p * (Mop (isMult_one.sub (isMult_tS p)) * Mop (isMult_rS hp)) := by rw [h1]
    _ = (R p * (1 - T p)) * Mop (isMult_rS hp) := by rw [← mul_assoc, one_sub_T_eq_Mop]
    _ = Mop (isMult_rS hp) := by rw [R_mul hp, one_mul]

/-- `S_p ↔ (1 − p^{-1/2−2πiξ}) / (1 − p^{-1/2+2πiξ})`. -/
def sS (p : ℕ+) (ξ : ℝ) : ℂ := (1 - starRingEnd ℂ (tS p ξ)) * rS p ξ

theorem norm_sS {p : ℕ+} (hp : 1 < (p : ℕ)) (ξ : ℝ) : ‖sS p ξ‖ = 1 := by
  unfold sS rS
  have h : ‖1 - starRingEnd ℂ (tS p ξ)‖ = ‖1 - tS p ξ‖ := by
    rw [← RCLike.norm_conj (1 - tS p ξ), map_sub, map_one]
  rw [norm_mul, norm_inv, h]
  exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr (one_sub_tS_ne hp ξ))

theorem isMult_sS {p : ℕ+} (hp : 1 < (p : ℕ)) : IsMult (sS p) :=
  ((isMult_one.sub (isMult_tS p).conj).mul (isMult_rS hp))

/-- **Headline 1.** The prime scattering operator is the Fourier multiplier
`Ŝ_p(ξ) = (1 − p^{-1/2−2πiξ}) / (1 − p^{-1/2+2πiξ})`. -/
theorem S_eq_Mop {p : ℕ+} (hp : 1 < (p : ℕ)) : S p = Mop (isMult_sS hp) := by
  unfold S
  rw [Ts_eq_Mop, R_eq_Mop hp]
  have : (1 : L2R →L[ℂ] L2R) - Mop (isMult_tS p).conj =
      Mop (isMult_one.sub (isMult_tS p).conj) := by
    rw [Mop_sub isMult_one (isMult_tS p).conj, Mop_one]
  rw [this, Mop_mul]
  exact Mop_congr _ _ fun ξ => rfl

/-! ### `A_p`, `P_p` and the finite products -/

theorem isMult_const (c : ℂ) : IsMult (fun _ : ℝ => c) :=
  ⟨aestronglyMeasurable_const, ⟨‖c‖, Filter.Eventually.of_forall fun _ => le_refl _⟩⟩

/-- `A_p ↔ (log p)(r_p − 1)`. -/
def aS (p : ℕ+) (ξ : ℝ) : ℂ := (lg p : ℂ) * (rS p ξ - 1)

theorem isMult_aS {p : ℕ+} (hp : 1 < (p : ℕ)) : IsMult (aS p) :=
  (isMult_const (lg p : ℂ)).mul ((isMult_rS hp).sub isMult_one)

theorem A_eq_Mop {p : ℕ+} (hp : 1 < (p : ℕ)) : A p = Mop (isMult_aS hp) := by
  unfold A
  rw [R_eq_Mop hp]
  have h1 : Mop (isMult_rS hp) - 1 = Mop ((isMult_rS hp).sub isMult_one) := by
    rw [Mop_sub (isMult_rS hp) isMult_one, Mop_one]
  rw [h1]
  have h2 := Mop_smul (lg p : ℂ) ((isMult_rS hp).sub isMult_one)
  rw [h2]
  exact Mop_congr _ _ fun ξ => rfl

/-- `P_p = A_p + A_p^* ↔ 2 Re (A-symbol)`. -/
def pS (p : ℕ+) (ξ : ℝ) : ℂ := aS p ξ + starRingEnd ℂ (aS p ξ)

theorem isMult_pS {p : ℕ+} (hp : 1 < (p : ℕ)) : IsMult (pS p) :=
  (isMult_aS hp).add (isMult_aS hp).conj

theorem Pp_eq_Mop {p : ℕ+} (hp : 1 < (p : ℕ)) : Pp p = Mop (isMult_pS hp) := by
  unfold Pp
  rw [A_eq_Mop hp, adjoint_Mop, ← Mop_add]
  exact Mop_congr _ _ fun ξ => rfl

/-- Symbol of the finite product `S_l = ∏ S_p`. -/
def slSym : List ℕ+ → ℝ → ℂ
  | [], _ => 1
  | p :: l, ξ => sS p ξ * slSym l ξ

theorem isMult_slSym : ∀ l : List ℕ+, (∀ p ∈ l, 1 < (p : ℕ)) → IsMult (slSym l)
  | [], _ => isMult_one
  | p :: l, h =>
    (isMult_sS (h p (List.mem_cons_self))).mul
      (isMult_slSym l fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem Sl_eq_Mop : ∀ (l : List ℕ+) (h : ∀ p ∈ l, 1 < (p : ℕ)), Sl l = Mop (isMult_slSym l h)
  | [], _ => by
    show (1 : L2R →L[ℂ] L2R) = _
    exact Mop_one.symm
  | p :: l, h => by
    have h1 : Sl (p :: l) = S p * Sl l := by simp [Sl]
    rw [h1, S_eq_Mop (h p (List.mem_cons_self)),
      Sl_eq_Mop l fun q hq => h q (List.mem_cons_of_mem _ hq), Mop_mul]
    exact Mop_congr _ _ fun ξ => rfl

/-- Symbol of `R_l = ∏ R_p`. -/
def rlSym : List ℕ+ → ℝ → ℂ
  | [], _ => 1
  | p :: l, ξ => rS p ξ * rlSym l ξ

theorem isMult_rlSym : ∀ l : List ℕ+, (∀ p ∈ l, 1 < (p : ℕ)) → IsMult (rlSym l)
  | [], _ => isMult_one
  | p :: l, h =>
    (isMult_rS (h p (List.mem_cons_self))).mul
      (isMult_rlSym l fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem Rl_eq_Mop : ∀ (l : List ℕ+) (h : ∀ p ∈ l, 1 < (p : ℕ)), Rl l = Mop (isMult_rlSym l h)
  | [], _ => by
    show (1 : L2R →L[ℂ] L2R) = _
    exact Mop_one.symm
  | p :: l, h => by
    have h1 : Rl (p :: l) = R p * Rl l := by simp [Rl]
    rw [h1, R_eq_Mop (h p (List.mem_cons_self)),
      Rl_eq_Mop l fun q hq => h q (List.mem_cons_of_mem _ hq), Mop_mul]
    exact Mop_congr _ _ fun ξ => rfl

/-- Symbol of `P_l = ∑ P_p`. -/
def plSym : List ℕ+ → ℝ → ℂ
  | [], _ => 0
  | p :: l, ξ => pS p ξ + plSym l ξ

theorem isMult_plSym : ∀ l : List ℕ+, (∀ p ∈ l, 1 < (p : ℕ)) → IsMult (plSym l)
  | [], _ => isMult_const 0
  | p :: l, h =>
    (isMult_pS (h p (List.mem_cons_self))).add
      (isMult_plSym l fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem Pl_eq_Mop : ∀ (l : List ℕ+) (h : ∀ p ∈ l, 1 < (p : ℕ)), Pl l = Mop (isMult_plSym l h)
  | [], _ => by
    show (0 : L2R →L[ℂ] L2R) = _
    have : Mop (isMult_const 0) = 0 := by
      ext f : 1
      apply Fi.injective
      show Fi (Mop (isMult_const 0) f) = Fi 0
      rw [Fi_Mop]
      refine Lp.ext ?_
      filter_upwards [Mult_ae (isMult_const 0) (Fi f), Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ e1 e2
      rw [e1, map_zero, e2]
      simp
    exact this.symm
  | p :: l, h => by
    have h1 : Pl (p :: l) = Pp p + Pl l := by simp [Pl]
    rw [h1, Pp_eq_Mop (h p (List.mem_cons_self)),
      Pl_eq_Mop l fun q hq => h q (List.mem_cons_of_mem _ hq), ← Mop_add]
    exact Mop_congr _ _ fun ξ => rfl

/-- `S_M^{pr}` is the multiplier `∏_{p ≤ M} Ŝ_p`. -/
theorem SM_eq_Mop (M : ℕ) : SM M = Mop (isMult_slSym _ (primes_gt_one M)) :=
  Sl_eq_Mop _ (primes_gt_one M)

theorem EM_eq_Mop (M : ℕ) : EM M = Mop (isMult_rlSym _ (primes_gt_one M)) :=
  Rl_eq_Mop _ (primes_gt_one M)

theorem PM_eq_Mop (M : ℕ) : PM M = Mop (isMult_plSym _ (primes_gt_one M)) := by
  rw [PM_eq_Pl]
  exact Pl_eq_Mop _ (primes_gt_one M)

end GppFourierPrime
