import GppVerify.RiemannHypothesis.BNBilinear
import GppVerify.RiemannHypothesis.ArchimedeanFrequencySplit

/-!
# The four-face Weil form: the full signed assembly as a bilinear form

`BNBilinear` polarises `Λ = poleTerm + archimedeanTerm` (plus a `θ(N)` mass term) into
`bnBilin`. The prime side is not in that form. This module puts the prime side back in:
the **four-face form**

  `B(f, g) = ½ [W(xcorr f g) + W(xcorr g f)]`,
  `W = weilForm = poleTerm + archimedeanTerm − primeSide`,

the symmetrisation of the full Weil functional over the two cross-correlations. The two
cross-correlations are the two faces of one pairing: `xcorr_swap_eq_flip` proves
`xcorr g f x = xcorr f g (−x)`, so the symmetrisation is exactly flip-averaging, the
shadow flip `x ↦ −x` in the log variable. On the diagonal the two faces coincide and

  `B(f, f) = weilForm (autocorr f) = pole + archimedean − prime`

(`fourFaceForm_self`, `fourFaceForm_self_eq`), with the archimedean piece in frequency
form (`fourFaceForm_self_archSplit`, from `archimedeanTerm_autocorr_eq`: the gamma split
`(1/2π) ∫ |h(r)|² (Re ψ(1/4 + ir/2) − log π) dr`). `fourFaceForm` is a genuine
`LinearMap.BilinForm ℝ (windowSubmodule L)` on the width-`L` window space: bilinearity
of the prime side on the supported class is finite, because `primeSide` truncates
(`primeSide_eq_truncation`) once the support is bounded, and cross-correlation doubles
support (`xcorr_hasSupportIn`). Polarisation recovers the off-diagonal from the
diagonal (`fourFaceForm_polarization`, `fourFaceForm_eq_weilForm_polarization`): the
pairing is determined by `weilForm ∘ autocorr` alone.

Exact scope. This is the arithmetic-side form assembled from the pole, the gamma factor
and the primes; no zero of any L-function is mentioned, and positivity of the diagonal
is **not** asserted here — that is the named premise
`GppArithmeticReflection.ArithmeticReflectionPositivity`. The prime coefficients are
`Λ(n)/√n`, the coefficients of `ζ`; no statement is made for the `F_θ` or
Davenport–Heilbronn analogues, whose prime sides differ. No sequence `α` occurs: the
hypothesis `(A1)` (`TraceClassShiftComm`, `AdditiveCouplingRigidity`) is neither used
nor derived in this module; it remains a named premise of the rigidity theorem there.
The dilation control `M_τ` likewise does not occur here. `s = Δ` is the identity; this
module is one layer of its derivation, the signed form whose diagonal the sewing has
to reproduce.

Unconditional. No `sorry`, no axioms beyond the standard three, no named premises.
-/

open MeasureTheory Set
open GppArithmeticReflection GppArchimedeanFloor GppMeyerSpectralWeil GppWeilLadder
  GppShiftPresentation

noncomputable section

namespace GppECorrFourFace

/-! ### Support of a cross-correlation, and linearity of the prime side on a window -/

/-- **Support doubling for cross-correlation**: if `f` and `g` vanish outside
`[−L/2, L/2]`, then `xcorr f g` vanishes outside `[−L, L]`. -/
theorem xcorr_hasSupportIn {f g : ℝ → ℝ} {L : ℝ}
    (hf : ∀ y : ℝ, L / 2 < |y| → f y = 0) (hg : ∀ y : ℝ, L / 2 < |y| → g y = 0) :
    HasSupportIn (xcorr f g) L := by
  intro x hx
  show (∫ y : ℝ, f y * g (y - x)) = 0
  have hzero : ∀ y : ℝ, f y * g (y - x) = 0 := by
    intro y
    rcases le_or_gt |y| (L / 2) with h1 | h1
    · have h3 : |x| - |y| ≤ |y - x| := by
        have h4 := abs_sub_abs_le_abs_sub x y
        rwa [abs_sub_comm] at h4
      have h2 : L / 2 < |y - x| := by linarith
      rw [hg _ h2, mul_zero]
    · rw [hf _ h1, zero_mul]
  simp only [hzero, integral_zero]

/-- There is a truncation index for every support bound: `L < log (N + 1)` for some `N`. -/
theorem exists_log_succ_gt (L : ℝ) : ∃ N : ℕ, L < Real.log (N + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp L)
  refine ⟨N, ?_⟩
  have h1 : Real.log (Real.exp L) < Real.log N :=
    Real.log_lt_log (Real.exp_pos L) hN
  rw [Real.log_exp] at h1
  have hpos : (0 : ℝ) < N := (Real.exp_pos L).trans hN
  refine h1.trans_le (Real.log_le_log hpos ?_)
  exact_mod_cast Nat.le_succ N

/-- **The prime side is additive on a bounded-support class.** The sum truncates to
finitely many rungs, so additivity is a finite-sum identity; no summability hypothesis
is needed beyond the support bound. -/
theorem primeSide_add_of_support {a b : ℝ → ℝ} {L : ℝ}
    (ha : HasSupportIn a L) (hb : HasSupportIn b L) :
    primeSide (a + b) = primeSide a + primeSide b := by
  obtain ⟨N, hN⟩ := exists_log_succ_gt L
  have hab : HasSupportIn (a + b) L := fun x hx => by
    simp only [Pi.add_apply, ha x hx, hb x hx, add_zero]
  rw [primeSide_eq_truncation hab hN, primeSide_eq_truncation ha hN,
    primeSide_eq_truncation hb hN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Pi.add_apply]
  ring

/-- **The prime side is homogeneous on a bounded-support class.** -/
theorem primeSide_smul_of_support {a : ℝ → ℝ} {L : ℝ} (ha : HasSupportIn a L) (c : ℝ) :
    primeSide (c • a) = c * primeSide a := by
  obtain ⟨N, hN⟩ := exists_log_succ_gt L
  have hca : HasSupportIn (c • a) L := fun x hx => by
    simp only [Pi.smul_apply, smul_eq_mul, ha x hx, mul_zero]
  rw [primeSide_eq_truncation hca hN, primeSide_eq_truncation ha hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The full Weil functional is additive on test functions of bounded support**:
pole and archimedean pieces by `BNBilinear`, prime piece by truncation. -/
theorem weilForm_add_of_support {a b : ℝ → ℝ} {L : ℝ}
    (ha : IsTestFunction a) (hb : IsTestFunction b)
    (has : HasSupportIn a L) (hbs : HasSupportIn b L) :
    weilForm (a + b) = weilForm a + weilForm b := by
  unfold weilForm
  rw [poleTerm_add ha hb, archimedeanTerm_add ha hb, primeSide_add_of_support has hbs]
  ring

/-- **The full Weil functional is homogeneous on a bounded-support class.** -/
theorem weilForm_smul_of_support {a : ℝ → ℝ} {L : ℝ} (has : HasSupportIn a L) (c : ℝ) :
    weilForm (c • a) = c * weilForm a := by
  unfold weilForm
  rw [poleTerm_smul, archimedeanTerm_smul, primeSide_smul_of_support has c]
  ring

/-! ### The two faces: swap is the flip -/

/-- **Swap is the shadow flip**: `xcorr g f x = xcorr f g (−x)`. The two
cross-correlations in the definition of the form are flip-images of each other. -/
theorem xcorr_swap_eq_flip (f g : ℝ → ℝ) (x : ℝ) :
    xcorr g f x = xcorr f g (-x) := by
  unfold xcorr
  have h : (∫ y : ℝ, f (y - x) * g (y - x + x)) = ∫ y : ℝ, f y * g (y + x) :=
    integral_sub_right_eq_self (fun y : ℝ => f y * g (y + x)) x
  simp only [sub_neg_eq_add]
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [sub_add_cancel]
  ring

/-- The autocorrelation is even: `autocorr f (−x) = autocorr f x`, the diagonal case
of `xcorr_swap_eq_flip`. -/
theorem autocorr_neg (f : ℝ → ℝ) (x : ℝ) : autocorr f (-x) = autocorr f x := by
  have h := xcorr_swap_eq_flip f f x
  rw [xcorr_self] at h
  exact h.symm

/-! ### The four-face form -/

/-- The four-face form on functions: the symmetrisation of the full Weil functional
`W = pole + archimedean − prime` over the two cross-correlations, which are
flip-images of each other (`xcorr_swap_eq_flip`). -/
def fourFaceFormFun (f g : ℝ → ℝ) : ℝ :=
  (weilForm (xcorr f g) + weilForm (xcorr g f)) / 2

theorem fourFaceFormFun_symm (f g : ℝ → ℝ) :
    fourFaceFormFun f g = fourFaceFormFun g f := by
  unfold fourFaceFormFun
  rw [add_comm]

/-- **The diagonal identity**: `B(f, f) = weilForm (autocorr f)`. -/
theorem fourFaceFormFun_self (f : ℝ → ℝ) :
    fourFaceFormFun f f = weilForm (autocorr f) := by
  unfold fourFaceFormFun
  rw [xcorr_self]
  ring

theorem fourFaceFormFun_add_left {f₁ f₂ g : ℝ → ℝ} {L : ℝ}
    (h₁ : IsTestFunction f₁) (h₂ : IsTestFunction f₂) (hg : IsTestFunction g)
    (hs₁ : ∀ y : ℝ, L / 2 < |y| → f₁ y = 0) (hs₂ : ∀ y : ℝ, L / 2 < |y| → f₂ y = 0)
    (hsg : ∀ y : ℝ, L / 2 < |y| → g y = 0) :
    fourFaceFormFun (f₁ + f₂) g = fourFaceFormFun f₁ g + fourFaceFormFun f₂ g := by
  unfold fourFaceFormFun
  rw [xcorr_add_left h₁ h₂ hg, xcorr_add_right hg h₁ h₂,
    weilForm_add_of_support (isTestFunction_xcorr h₁ hg) (isTestFunction_xcorr h₂ hg)
      (xcorr_hasSupportIn hs₁ hsg) (xcorr_hasSupportIn hs₂ hsg),
    weilForm_add_of_support (isTestFunction_xcorr hg h₁) (isTestFunction_xcorr hg h₂)
      (xcorr_hasSupportIn hsg hs₁) (xcorr_hasSupportIn hsg hs₂)]
  ring

theorem fourFaceFormFun_smul_left {f g : ℝ → ℝ} {L : ℝ}
    (hsf : ∀ y : ℝ, L / 2 < |y| → f y = 0) (hsg : ∀ y : ℝ, L / 2 < |y| → g y = 0)
    (c : ℝ) :
    fourFaceFormFun (c • f) g = c * fourFaceFormFun f g := by
  unfold fourFaceFormFun
  rw [xcorr_smul_left, xcorr_smul_right,
    weilForm_smul_of_support (xcorr_hasSupportIn hsf hsg) c,
    weilForm_smul_of_support (xcorr_hasSupportIn hsg hsf) c]
  ring

/-- **The four-face Weil form on the width-`L` window space**, as a bilinear form.
Unlike `bnBilin` (pole + archimedean + `θ(N)` mass), this form carries the prime side
with its sign: its diagonal is the full signed assembly `pole + archimedean − prime`. -/
def fourFaceForm (L : ℝ) : LinearMap.BilinForm ℝ (windowSubmodule L) :=
  LinearMap.mk₂ ℝ (fun f g => fourFaceFormFun f.1 g.1)
    (fun f₁ f₂ g => fourFaceFormFun_add_left f₁.2.1 f₂.2.1 g.2.1 f₁.2.2 f₂.2.2 g.2.2)
    (fun c f g => by
      rw [smul_eq_mul]
      exact fourFaceFormFun_smul_left f.2.2 g.2.2 c)
    (fun f g₁ g₂ => by
      rw [fourFaceFormFun_symm, show ((g₁ + g₂ : windowSubmodule L) : ℝ → ℝ) = g₁.1 + g₂.1 from rfl,
        fourFaceFormFun_add_left g₁.2.1 g₂.2.1 f.2.1 g₁.2.2 g₂.2.2 f.2.2,
        fourFaceFormFun_symm g₁.1, fourFaceFormFun_symm g₂.1])
    (fun c f g => by
      rw [fourFaceFormFun_symm, show ((c • g : windowSubmodule L) : ℝ → ℝ) = c • g.1 from rfl,
        fourFaceFormFun_smul_left g.2.2 f.2.2, fourFaceFormFun_symm, smul_eq_mul])

theorem fourFaceForm_apply (L : ℝ) (f g : windowSubmodule L) :
    fourFaceForm L f g = fourFaceFormFun f.1 g.1 := rfl

theorem fourFaceForm_symm (L : ℝ) (f g : windowSubmodule L) :
    fourFaceForm L f g = fourFaceForm L g f :=
  fourFaceFormFun_symm f.1 g.1

/-- **The diagonal identity on the window space**: `B(f, f) = weilForm (autocorr f)`. -/
theorem fourFaceForm_self (L : ℝ) (f : windowSubmodule L) :
    fourFaceForm L f f = weilForm (autocorr f.1) :=
  fourFaceFormFun_self f.1

/-- **The signed assembly on the diagonal**:
`B(f, f) = poleTerm (autocorr f) + archimedeanTerm (autocorr f) − primeSide (autocorr f)`. -/
theorem fourFaceForm_self_eq (L : ℝ) (f : windowSubmodule L) :
    fourFaceForm L f f =
      poleTerm (autocorr f.1) + archimedeanTerm (autocorr f.1) - primeSide (autocorr f.1) := by
  rw [fourFaceForm_self]
  rfl

/-! ### Polarisation: the off-diagonal is determined by the diagonal -/

/-- **Polarisation** for the four-face form. -/
theorem fourFaceForm_polarization (L : ℝ) (f g : windowSubmodule L) :
    fourFaceForm L f g =
      (fourFaceForm L (f + g) (f + g) - fourFaceForm L (f - g) (f - g)) / 4 := by
  have hsymm : fourFaceForm L g f = fourFaceForm L f g := fourFaceForm_symm L g f
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hsymm]
  ring

/-- **Polarisation through the Weil functional**: the pairing is recovered from
`weilForm ∘ autocorr` alone,
`B(f, g) = ¼ [W(autocorr (f + g)) − W(autocorr (f − g))]`. -/
theorem fourFaceForm_eq_weilForm_polarization (L : ℝ) (f g : windowSubmodule L) :
    fourFaceForm L f g =
      (weilForm (autocorr (f.1 + g.1)) - weilForm (autocorr (f.1 - g.1))) / 4 := by
  rw [fourFaceForm_polarization, fourFaceForm_self, fourFaceForm_self]
  simp only [Submodule.coe_add, Submodule.coe_sub]

/-! ### The diagonal at each rung, and the archimedean frequency split -/

/-- **Rung 0 on the diagonal**: below the first rung `log 2` no prime is visible and
`B(f, f) = pole + archimedean` exactly. -/
theorem fourFaceForm_self_rung_zero {L : ℝ} (hL : L < Real.log 2)
    (f : windowSubmodule L) :
    fourFaceForm L f f = poleTerm (autocorr f.1) + archimedeanTerm (autocorr f.1) := by
  rw [fourFaceForm_self]
  exact weilForm_rung_zero f.2.2 hL

/-- **Every rung is finite on the diagonal**: for `L < log (N + 1)` the prime side of
`B(f, f)` is the finite sum over `n ≤ N`. -/
theorem fourFaceForm_self_eq_truncation {L : ℝ} (f : windowSubmodule L)
    {N : ℕ} (hN : L < Real.log (N + 1)) :
    fourFaceForm L f f = poleTerm (autocorr f.1) + archimedeanTerm (autocorr f.1) -
      ∑ n ∈ Finset.range (N + 1), (ArithmeticFunction.vonMangoldt n / Real.sqrt n) *
        (autocorr f.1 (Real.log n) + autocorr f.1 (-(Real.log n))) := by
  rw [fourFaceForm_self]
  exact weilForm_eq_truncation f.2.2 hN

/-- **The gamma split on the diagonal**: the archimedean piece of `B(f, f)` in
frequency form,
`B(f, f) = pole − prime + (1/2π) ∫ |h(r)|² (Re ψ(1/4 + ir/2) − log π) dr`
with `h(r) = ĝ(1/2 + ir)`. -/
theorem fourFaceForm_self_archSplit (L : ℝ) (f : windowSubmodule L) :
    fourFaceForm L f f = poleTerm (autocorr f.1) +
      ((1 / (2 * Real.pi)) * ∫ r : ℝ, ‖GppArchimedeanId.hline f.1 r‖ ^ 2 *
        ((Complex.digamma (GppArchimedeanFrequencySplit.zq r)).re - Real.log Real.pi)) -
      primeSide (autocorr f.1) := by
  rw [fourFaceForm_self_eq,
    GppArchimedeanFrequencySplit.archimedeanTerm_autocorr_eq f.2.1]

end GppECorrFourFace

end

#print axioms GppECorrFourFace.xcorr_hasSupportIn
#print axioms GppECorrFourFace.primeSide_add_of_support
#print axioms GppECorrFourFace.weilForm_add_of_support
#print axioms GppECorrFourFace.xcorr_swap_eq_flip
#print axioms GppECorrFourFace.fourFaceForm_self
#print axioms GppECorrFourFace.fourFaceForm_polarization
#print axioms GppECorrFourFace.fourFaceForm_eq_weilForm_polarization
#print axioms GppECorrFourFace.fourFaceForm_self_rung_zero
#print axioms GppECorrFourFace.fourFaceForm_self_eq_truncation
#print axioms GppECorrFourFace.fourFaceForm_self_archSplit
