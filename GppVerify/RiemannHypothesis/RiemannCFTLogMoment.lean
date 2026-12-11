/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Flint)
-/
import GppVerify.RiemannHypothesis.RiemannCFTHoleCount
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem 7, L1.9: derivatives of the hole functional are log moments

Blueprint: `THM7_BLUEPRINT.md` @ `a3ced01` (GPPDiscovery5), §3 L1.9.
Statement source: blueprint L1.9
(`iteratedDeriv_holeFn_eq_logMoment`), cited by the v9 paper.

With this, `HoleOrderGE ρ m` literally says the logarithmic partners
`x^(ρ-1) (log x)^j`, `j < m`, are orthogonal to every Beurling function.
Proof: the hole functional is the Mellin transform of the Beurling
function on the strip, and Mathlib's `mellin_hasDerivAt_of_isBigO_rpow`
differentiates it, bringing down one `log` factor at a time.
-/

open Complex Set MeasureTheory Filter Topology Asymptotics

namespace GppRiemannCFTThm7

open GppNymanBeurling

/-- The `j`-th logarithmic partner integrand factor. -/
noncomputable def logPartner (θ : ℝ) (j : ℕ) : ℝ → ℂ :=
  fun t => (Real.log t) ^ j • beurling θ t

theorem norm_logPartner_le {θ : ℝ} (hθ : 0 < θ) (j : ℕ) (t : ℝ) :
    ‖logPartner θ j t‖ ≤ (1 + θ) * |Real.log t| ^ j := by
  unfold logPartner
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  have h := norm_beurling_le hθ t
  have h1 : (0 : ℝ) ≤ |Real.log t| ^ j := by positivity
  calc |Real.log t| ^ j * ‖beurling θ t‖ ≤ |Real.log t| ^ j * (1 + θ) :=
        mul_le_mul_of_nonneg_left h h1
    _ = (1 + θ) * |Real.log t| ^ j := by ring

theorem measurable_logPartner (θ : ℝ) (j : ℕ) : Measurable (logPartner θ j) := by
  unfold logPartner
  exact (measurable_id.log.pow_const j).smul (measurable_beurling θ)

theorem locallyIntegrableOn_logPartner {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    LocallyIntegrableOn (logPartner θ j) (Ioi 0) := by
  have hbound : LocallyIntegrableOn (fun t : ℝ => (1 + θ) * |Real.log t| ^ j)
      (Ioi 0) := by
    apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.pow
    exact ContinuousOn.abs
      (Real.continuousOn_log.mono fun t ht => ne_of_gt ht)
  refine hbound.mono (measurable_logPartner θ j).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (pow_nonneg (abs_nonneg _) j))]
  exact norm_logPartner_le hθ j t

theorem isBigO_logPartner_atTop {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (j : ℕ)
    (a : ℝ) : logPartner θ j =O[atTop] (· ^ (-a)) := by
  apply IsBigO.of_bound 0
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  simp [logPartner, beurling_eq_zero hθ hθ1 ht]

theorem isBigO_logPartner_nhdsGT {θ : ℝ} (hθ : 0 < θ) (j : ℕ) {b : ℝ}
    (hb : 0 < b) : logPartner θ j =O[𝓝[>] 0] (· ^ (-b)) := by
  have hlog : (fun t : ℝ => |Real.log t| ^ (j : ℝ)) =o[𝓝[>] 0]
      fun t : ℝ => t ^ (-b) :=
    isLittleO_abs_log_rpow_rpow_nhdsGT_zero (j : ℝ) (neg_lt_zero.mpr hb)
  have hbound := hlog.isBigOWith.bound
  apply IsBigO.of_bound (1 + θ)
  filter_upwards [hbound, eventually_mem_nhdsWithin] with t ht htpos
  have ht0 : (0 : ℝ) < t := htpos
  have hnorm : ‖t ^ (-b)‖ = t ^ (-b) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
  rw [hnorm]
  calc ‖logPartner θ j t‖ ≤ (1 + θ) * |Real.log t| ^ j :=
        norm_logPartner_le hθ j t
    _ = (1 + θ) * ‖|Real.log t| ^ (j : ℝ)‖ := by
        rw [Real.rpow_natCast, Real.norm_eq_abs, abs_pow, abs_abs]
    _ ≤ (1 + θ) * (1 * ‖t ^ (-b)‖) :=
        mul_le_mul_of_nonneg_left ht (by linarith [hθ.le])
    _ = (1 + θ) * t ^ (-b) := by rw [hnorm]; ring

/-- Mellin convergence of every logarithmic partner in the strip. -/
theorem mellinConvergent_logPartner {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (j : ℕ) {s : ℂ} (hs : s ∈ strip) :
    MellinConvergent (logPartner θ j) s :=
  mellinConvergent_of_isBigO_rpow (locallyIntegrableOn_logPartner hθ j)
    (isBigO_logPartner_atTop hθ hθ1 j 2) (by linarith [hs.2])
    (isBigO_logPartner_nhdsGT hθ j (b := s.re / 2) (by linarith [hs.1]))
    (by linarith [hs.1])

/-- The Mellin transform of a logarithmic partner is the `Ioc 0 1` integral. -/
theorem mellin_logPartner_eq {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (j : ℕ) {s : ℂ} (hs : s ∈ strip) :
    mellin (logPartner θ j) s =
      ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ j * beurling θ x := by
  have hconv := mellinConvergent_logPartner hθ hθ1 j hs
  unfold mellin
  unfold MellinConvergent at hconv
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hconv.mono_set (by rw [hsplit]; exact subset_union_left))
    (hconv.mono_set (by rw [hsplit]; exact subset_union_right))]
  have hz : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • logPartner θ j t = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℂ))
      (fun t ht => by simp [logPartner, beurling_eq_zero hθ hθ1 ht])]
    simp
  rw [hz, add_zero]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  simp [logPartner, smul_eq_mul]
  ring

/-- Differentiating the Mellin transform brings down one `log` factor. -/
theorem hasDerivAt_mellin_logPartner {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (j : ℕ) {s : ℂ} (hs : s ∈ strip) :
    HasDerivAt (mellin (logPartner θ j)) (mellin (logPartner θ (j + 1)) s) s := by
  have h := (mellin_hasDerivAt_of_isBigO_rpow
    (locallyIntegrableOn_logPartner hθ j)
    (isBigO_logPartner_atTop hθ hθ1 j 2) (by linarith [hs.2])
    (isBigO_logPartner_nhdsGT hθ j (b := s.re / 2) (by linarith [hs.1]))
    (by linarith [hs.1])).2
  have heq : (fun t : ℝ => Real.log t • logPartner θ j t) = logPartner θ (j + 1) := by
    funext t
    simp [logPartner, pow_succ, mul_comm]
    ring
  rwa [heq] at h

/-- On the strip, the `j`-th derivative of the hole functional is the
Mellin transform of the `j`-th logarithmic partner. -/
theorem iteratedDeriv_holeFn_eq_mellin {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (j : ℕ) : ∀ s ∈ strip,
      iteratedDeriv j (holeFn θ) s = mellin (logPartner θ j) s := by
  induction j with
  | zero =>
    intro s hs
    rw [iteratedDeriv_zero, mellin_logPartner_eq hθ hθ1 0 hs]
    simp [holeFn]
  | succ j ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (holeFn θ) =ᶠ[𝓝 s] mellin (logPartner θ j) :=
      (EqOn.eventuallyEq_of_mem (fun t ht => ih t ht) (strip_isOpen.mem_nhds hs))
    rw [hev.deriv_eq, (hasDerivAt_mellin_logPartner hθ hθ1 j hs).deriv]

/-- **L1.9** (`iteratedDeriv_holeFn_eq_logMoment`). The `j`-th derivative
of the hole functional at a strip point is the `j`-th log moment. -/
theorem iteratedDeriv_holeFn_eq_logMoment {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {ρ : ℂ} (hρ : ρ ∈ strip) (j : ℕ) :
    iteratedDeriv j (holeFn θ) ρ =
      ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (ρ - 1) * (Real.log x : ℂ) ^ j * beurling θ x := by
  rw [iteratedDeriv_holeFn_eq_mellin hθ hθ1 j ρ hρ,
    mellin_logPartner_eq hθ hθ1 j hρ]

end GppRiemannCFTThm7

#print axioms GppRiemannCFTThm7.iteratedDeriv_holeFn_eq_logMoment
