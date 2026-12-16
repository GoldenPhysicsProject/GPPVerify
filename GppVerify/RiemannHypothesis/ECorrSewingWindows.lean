/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ECorrWeightUniqueness
import Mathlib.Tactic

/-!
# Sewing windows past `log 2`: enlarging the test class

The window core is supported in `|y| ≤ L/2` with `L < log 2`, so its
autocorrelation vanishes at every prime lag `log p ≥ log 2`
(`windowCore_autocorr_log_prime`): the core never reaches a prime,
and annihilators can hide at lags `≥ log 2`. Sewing is gluing
windows past `log 2`, where primes enter: enlarge the test class to
all pole-killed test functions, with no support bound
(`PoleKilledCore`).

Cheapest falsifier first: enlargement alone does not select. Core
profiles are even in frequency for every test function, so an odd
perturbation annihilates the enlarged class exactly as it
annihilates the window core (`odd_invisible_enlarged`). Evenness
remains load-bearing.

With evenness, the enlarged class selects, conditional on two named
inputs: pole-killing multiplier data `f = (d² - 1/4) g`, whose
profile is `(r² + 1/4)² ‖h_g(r)‖²` and which is pole-killed for
every test `g` (`PoleKillData`), and Fourier profile uniqueness for
even tempered weights (`FourierProfileUniqueness`). Then an even
enlarged annihilator is zero a.e.
(`enlarged_annihilator_eq_zero`). The two named inputs are the exact
remaining analytic content; everything else here is proved.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppArchimedeanId GppPinCelestial
  GppECorrOperatorWeight GppECorrWeightUniqueness

namespace GppECorrSewingWindows

/-- **The enlarged test class**: all pole-killed test functions, no
support bound. Windows glued past `log 2`; primes enter. -/
def PoleKilledCore : Type :=
  {f : ℝ → ℝ // IsTestFunction f ∧ PoleKilled f}

/-- The window core embeds in the enlarged class. -/
def windowCoreToPoleKilled (f : WindowCore) : PoleKilledCore :=
  ⟨f.1, f.2.1, f.2.2.1⟩

/-- Annihilator of the enlarged class. -/
def EnlargedAnnihilator (u : ℝ → ℝ) : Prop :=
  ∀ f : PoleKilledCore, ∫ r : ℝ, u r * ‖hline f.1 r‖ ^ 2 = 0

/-- Enlarging the class shrinks the annihilator. -/
theorem enlargedAnnihilator_window (u : ℝ → ℝ)
    (hu : EnlargedAnnihilator u) : Annihilator u :=
  fun f => hu (windowCoreToPoleKilled f)

/-- **Falsifier: enlargement alone does not select.** An odd
perturbation annihilates every enlarged profile, because profiles
are even in frequency for every test function. Evenness is still
load-bearing after sewing. -/
theorem odd_invisible_enlarged (u : ℝ → ℝ) (hu : ∀ r, u (-r) = -u r) :
    EnlargedAnnihilator u := by
  intro f
  have h := integral_neg_eq_self (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2)
    (μ := volume)
  have hfun : (fun r : ℝ => u (-r) * ‖hline f.1 (-r)‖ ^ 2) =
      fun r : ℝ => -(u r * ‖hline f.1 r‖ ^ 2) := by
    funext r
    rw [hu r, profile_even]
    ring
  rw [hfun, integral_neg] at h
  linarith

/-- **The window core never reaches a prime lag.** Its
autocorrelation vanishes at every lag of size at least `log 2`:
support `|y| ≤ L/2`, `L < log 2`, so the two factors in the
autocorrelation integrand cannot both be nonzero. -/
theorem windowCore_autocorr_eq_zero (f : WindowCore) {x : ℝ}
    (hx : Real.log 2 ≤ |x|) : autocorr f.1 x = 0 := by
  obtain ⟨-, -, L, hL, hsupp⟩ := f.2
  unfold autocorr
  have hzero : (∫ y : ℝ, f.1 y * f.1 (y - x)) = ∫ _y : ℝ, (0 : ℝ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : f.1 y = 0
    · simp [hy]
    · have hyL : |y| ≤ L / 2 := by
        by_contra h
        exact hy (hsupp y (lt_of_not_ge h))
      have hyx : f.1 (y - x) = 0 := by
        apply hsupp
        have h1 : |x| ≤ |y| + |y - x| := by
          have h := abs_add_le y (-(y - x))
          rwa [show y + -(y - x) = x by ring, abs_neg] at h
        linarith
      simp [hyx]
  simpa using hzero

/-- Prime lags specifically: `log p ≥ log 2` for `p ≥ 2`, so every
prime lag is invisible to the window core. Annihilators hide at
lags `≥ log 2` exactly because of this. -/
theorem windowCore_autocorr_log_prime (f : WindowCore) {p : ℕ}
    (hp : 2 ≤ p) : autocorr f.1 (Real.log p) = 0 := by
  apply windowCore_autocorr_eq_zero
  have hlog : Real.log 2 ≤ Real.log p := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hp
  have hpos : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast le_trans (by norm_num) hp)
  rwa [abs_of_nonneg hpos]

/-- **Pole-killing multiplier data**, named analytic input:
`f = (d² - 1/4) g` is a pole-killed test function for every test
`g`, with profile multiplied by `(r² + 1/4)²`. -/
structure PoleKillData where
  /-- The operator `g ↦ g'' - g/4`. -/
  op : (ℝ → ℝ) → ℝ → ℝ
  /-- It preserves the test class. -/
  op_test : ∀ g : ℝ → ℝ, IsTestFunction g → IsTestFunction (op g)
  /-- Its output is pole-killed: spectral multiplier `s(s-1)`. -/
  op_poleKilled : ∀ g : ℝ → ℝ, IsTestFunction g → PoleKilled (op g)
  /-- Profile multiplier `(r² + 1/4)²`. -/
  op_profile : ∀ (g : ℝ → ℝ) (r : ℝ),
    ‖hline (op g) r‖ ^ 2 = (r ^ 2 + 1 / 4) ^ 2 * ‖hline g r‖ ^ 2

/-- **Fourier profile uniqueness**, named analytic input: an even
weight integrating to zero against every test profile is zero a.e.
Evenness is in the statement because profiles are even; without it
the statement is false by `odd_invisible_enlarged`. -/
def FourierProfileUniqueness : Prop :=
  ∀ v : ℝ → ℝ, (∀ r, v (-r) = v r) →
    (∀ g : ℝ → ℝ, IsTestFunction g →
      ∫ r : ℝ, v r * ‖hline g r‖ ^ 2 = 0) →
    v =ᵐ[volume] 0

/-- **Sewing selects, with evenness.** An even annihilator of the
enlarged pole-killed class is zero a.e., conditional on the two
named analytic inputs. The weight `u (r² + 1/4)²` integrates to
zero against every test profile, by applying the annihilator
property to the pole-killed `(d² - 1/4) g`. -/
theorem enlarged_annihilator_eq_zero (D : PoleKillData)
    (huniq : FourierProfileUniqueness) {u : ℝ → ℝ}
    (hu_even : ∀ r, u (-r) = u r) (hu : EnlargedAnnihilator u) :
    u =ᵐ[volume] 0 := by
  set v : ℝ → ℝ := fun r => u r * (r ^ 2 + 1 / 4) ^ 2 with hv
  have hv_even : ∀ r, v (-r) = v r := by
    intro r
    simp [hv, hu_even r]
  have hv_zero : ∀ g : ℝ → ℝ, IsTestFunction g →
      ∫ r : ℝ, v r * ‖hline g r‖ ^ 2 = 0 := by
    intro g hg
    have h := hu ⟨D.op g, D.op_test g hg, D.op_poleKilled g hg⟩
    refine (integral_congr_ae
      (Filter.Eventually.of_forall fun r => ?_)).trans h
    rw [D.op_profile g r]
    simp [hv]
    ring
  have hv_ae : v =ᵐ[volume] 0 := huniq v hv_even hv_zero
  refine hv_ae.mono fun r hr => ?_
  have hfac : (0:ℝ) < (r ^ 2 + 1 / 4) ^ 2 := by positivity
  have : u r * (r ^ 2 + 1 / 4) ^ 2 = 0 := hr
  exact (mul_eq_zero.1 this).resolve_right (ne_of_gt hfac)

end GppECorrSewingWindows

#print axioms GppECorrSewingWindows.enlargedAnnihilator_window
#print axioms GppECorrSewingWindows.odd_invisible_enlarged
#print axioms GppECorrSewingWindows.windowCore_autocorr_eq_zero
#print axioms GppECorrSewingWindows.windowCore_autocorr_log_prime
#print axioms GppECorrSewingWindows.enlarged_annihilator_eq_zero
