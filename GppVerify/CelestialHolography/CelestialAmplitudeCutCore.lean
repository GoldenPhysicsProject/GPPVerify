import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Celestial amplitude cut / discontinuity: proved core (Google80)

The discontinuity of an amplitude across its cut is the loop integrand /
unitarity cut.  This module proves the analytic mechanisms that identity
rests on, and names the celestial statement exactly.

**Proved here.**

* **Schwarz reflection ⇒ Disc = 2i Im.**  If `A` satisfies
  `A (conj z) = conj (A z)` and has a boundary value `L` from above the
  real axis at `x`, then the discontinuity
  `lim_{ε→0⁺} (A (x + iε) - A (x - iε))` exists and equals
  `L - conj L = 2i Im L` (`disc_eq_two_i_im_of_schwarz`).
* **Optical theorem, finite form.**  If `Im A = ∑ₖ ‖Mₖ‖²` over finitely
  many intermediate states, then `A - conj A = 2i ∑ₖ ‖Mₖ‖²` and in
  particular `Im A ≥ 0` (`optical_theorem_finite`).
* **`iε` prescription.**  `1/(x + iε) - 1/(x - iε) = -2iε/(x² + ε²)`
  exactly, for real `x` and `ε ≠ 0` (`i_eps_prescription`): the
  discontinuity of the propagator is the Poisson kernel, whose mass
  concentrates on shell as `ε → 0⁺`.
* **Logarithmic cut.**  The discontinuity of `Complex.log` across the
  negative real axis is exactly `2πi`:
  `lim_{ε→0⁺} (log (-r + iε) - log (-r - iε)) = 2πi` for `r > 0`
  (`log_disc_neg_real`).  This is the branch cut every celestial Mellin
  amplitude with a logarithmic term inherits.

**Named open statement.**  `CelestialCutEqualsLoop` : for a celestial
amplitude `A` and loop integrand `loop`, the discontinuity across the
positive real axis equals `loop` at every `x > 0`.  Proved consequence:
under Schwarz reflection and existence of boundary values, `loop x` is
forced to be `2i Im L` (`loop_eq_two_i_im_of_cut`) — so the open content
is exactly the identification of `Im L` with the loop integrand, nothing
else.
-/

namespace GppGoogle80.CelestialCut

open Filter Topology
open scoped BigOperators

/-- The discontinuity of `A` at a real point `x`, as a limit from the two
sides of the cut.  `DiscEq A x L` says the discontinuity exists and is `L`. -/
def DiscEq (A : ℂ → ℂ) (x : ℝ) (L : ℂ) : Prop :=
  Tendsto (fun ε : ℝ => A (x + ε * Complex.I) - A (x - ε * Complex.I))
    (𝓝[>] 0) (𝓝 L)

/-- **Celestial cut = loop integrand (named open statement).** -/
def CelestialCutEqualsLoop (A : ℂ → ℂ) (loop : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, 0 < x → DiscEq A x (loop x)

/-- Schwarz reflection turns the lower boundary value into the conjugate of
the upper one, so the discontinuity is `2i Im L`. -/
theorem disc_eq_two_i_im_of_schwarz {A : ℂ → ℂ} {x : ℝ} {L : ℂ}
    (hschwarz : ∀ z : ℂ, A (starRingEnd ℂ z) = starRingEnd ℂ (A z))
    (hL : Tendsto (fun ε : ℝ => A (x + ε * Complex.I)) (𝓝[>] 0) (𝓝 L)) :
    DiscEq A x (2 * Complex.I * L.im) := by
  have hlower : Tendsto (fun ε : ℝ => A (x - ε * Complex.I))
      (𝓝[>] 0) (𝓝 (starRingEnd ℂ L)) := by
    have hconj : Tendsto (fun ε : ℝ => starRingEnd ℂ (A (x + ε * Complex.I)))
        (𝓝[>] 0) (𝓝 (starRingEnd ℂ L)) :=
      ((by continuity : Continuous (starRingEnd ℂ)).tendsto L).comp hL
    refine hconj.congr (fun ε => ?_)
    rw [← hschwarz]
    congr 1
    simp [Complex.ext_iff]
  have hsub := hL.sub hlower
  have hlim : L - starRingEnd ℂ L = 2 * Complex.I * L.im := by
    simp [Complex.ext_iff]
    ring
  rw [DiscEq, ← hlim]
  exact hsub

/-- Consequence fixing the open content: if the cut equals the loop
integrand and Schwarz + boundary value hold, the loop integrand is
`2i Im L`. -/
theorem loop_eq_two_i_im_of_cut {A : ℂ → ℂ} {loop : ℝ → ℂ} {x : ℝ} {L : ℂ}
    (hcut : CelestialCutEqualsLoop A loop) (hx : 0 < x)
    (hschwarz : ∀ z : ℂ, A (starRingEnd ℂ z) = starRingEnd ℂ (A z))
    (hL : Tendsto (fun ε : ℝ => A (x + ε * Complex.I)) (𝓝[>] 0) (𝓝 L)) :
    loop x = 2 * Complex.I * L.im :=
  tendsto_nhds_unique (hcut x hx) (disc_eq_two_i_im_of_schwarz hschwarz hL)

/-- **Optical theorem, finite intermediate states.** -/
theorem optical_theorem_finite {ι : Type*} [Fintype ι] (A : ℂ) (M : ι → ℂ)
    (h : A.im = ∑ k : ι, ‖M k‖ ^ 2) :
    A - starRingEnd ℂ A = 2 * Complex.I * (∑ k : ι, ‖M k‖ ^ 2 : ℝ)
      ∧ 0 ≤ A.im := by
  constructor
  · rw [← h]
    simp [Complex.ext_iff]
    ring
  · rw [h]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- **`iε` prescription, exact form.**  The discontinuity of the propagator
across the real axis is `-2i` times the Poisson kernel `ε/(x² + ε²)`. -/
theorem i_eps_prescription (x ε : ℝ) (hε : ε ≠ 0) :
    1 / ((x : ℂ) + ε * Complex.I) - 1 / ((x : ℂ) - ε * Complex.I)
      = -2 * Complex.I * ε / ((x : ℂ) ^ 2 + ε ^ 2) := by
  have h1 : (x : ℂ) + ε * Complex.I ≠ 0 := by
    intro hcon
    have := congrArg Complex.im hcon
    simp at this
    exact hε this
  have h2 : (x : ℂ) - ε * Complex.I ≠ 0 := by
    intro hcon
    have := congrArg Complex.im hcon
    simp at this
    exact hε (by linarith [this])
  have h3 : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0:ℝ) < x ^ 2 + ε ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hε)
    have hcast : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 = ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast]
    exact_mod_cast ne_of_gt hpos
  field_simp
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (-2 * (ε : ℂ) ^ 3 * Complex.I) * hI

/-- The Poisson kernel in the `iε` prescription is nonnegative and, at
`x = 0`, blows up like `1/ε`: the discontinuity concentrates on shell. -/
theorem poisson_kernel_nonneg (x ε : ℝ) (hε : 0 < ε) :
    0 ≤ ε / (x ^ 2 + ε ^ 2) := by
  apply div_nonneg hε.le
  positivity

theorem poisson_kernel_at_zero (ε : ℝ) (hε : ε ≠ 0) :
    ε / ((0:ℝ) ^ 2 + ε ^ 2) = ε⁻¹ := by
  field_simp
  ring

/-- **Logarithmic branch cut.**  Across the negative real axis,
`Disc log = 2πi`, as an honest two-sided limit. -/
theorem log_disc_neg_real {r : ℝ} (hr : 0 < r) :
    DiscEq Complex.log (-r) (2 * Real.pi * Complex.I) := by
  have hre : (-(r : ℂ)).re < 0 := by simp [hr]
  have him : (-(r : ℂ)).im = 0 := by simp
  have hupper : Tendsto (fun ε : ℝ => Complex.log (-r + ε * Complex.I))
      (𝓝[>] 0) (𝓝 (Real.log r + Real.pi * Complex.I)) := by
    have hmap : Tendsto (fun ε : ℝ => (-(r : ℂ)) + ε * Complex.I)
        (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] (-(r : ℂ))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hcont : Continuous (fun ε : ℝ => (-(r : ℂ)) + ε * Complex.I) := by
          continuity
        have := (hcont.tendsto 0)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Set.mem_Ioi] at hε
        simp [hε.le]
    have h := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      hre him).comp hmap
    have hlim : (Real.log ‖(-(r : ℂ))‖ : ℂ) + Real.pi * Complex.I
        = Real.log r + Real.pi * Complex.I := by
      simp [abs_of_pos hr]
    rw [← hlim]
    exact h
  have hlower : Tendsto (fun ε : ℝ => Complex.log (-r - ε * Complex.I))
      (𝓝[>] 0) (𝓝 (Real.log r - Real.pi * Complex.I)) := by
    have hmap : Tendsto (fun ε : ℝ => (-(r : ℂ)) - ε * Complex.I)
        (𝓝[>] 0) (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hcont : Continuous (fun ε : ℝ => (-(r : ℂ)) - ε * Complex.I) := by
          continuity
        have := (hcont.tendsto 0)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Set.mem_Ioi] at hε
        simp [hε]
    have h := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
      hre him).comp hmap
    have hlim : (Real.log ‖(-(r : ℂ))‖ : ℂ) - Real.pi * Complex.I
        = Real.log r - Real.pi * Complex.I := by
      simp [abs_of_pos hr]
    rw [← hlim]
    exact h
  have hsub := hupper.sub hlower
  have hlim : (Real.log r + Real.pi * Complex.I)
      - (Real.log r - Real.pi * Complex.I) = 2 * Real.pi * Complex.I := by
    ring
  rw [DiscEq, ← hlim]
  refine Tendsto.congr' ?_ hsub
  filter_upwards with ε
  congr 2 <;> simp

end GppGoogle80.CelestialCut
