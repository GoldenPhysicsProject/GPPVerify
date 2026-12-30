/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.InfSchurReduction
import Mathlib.Tactic

/-!
# Boundedness below is exactly the cross-term estimate

Daniel's order (2026-12-29): figure out `e_corr`. For a symmetric
bilinear form `B`, a subspace `K` (the neutral class), and a coset
representative `v`, under neutral positivity (`Q k ≥ 0` on `K`),
boundedness below of the coset values `Q (v + k)`, `k ∈ K`, is
equivalent to the cross term being controlled by the neutral form:
`(B v k)² ≤ C * Q k` for some constant `C` and every `k ∈ K`. This is Cauchy–Schwarz continuity of `B (v, ·)` in the
`Q`-seminorm on `K`, stated without square roots.

* `discriminant_of_quad_nonneg`: a quadratic `a t² + 2 b t + c`
  nonnegative for all `t` has `b² ≤ a c`.
* `cross_bound_of_bddBelow`: boundedness below gives the estimate,
  with `C = Q v - m` for any lower bound `m`. Isotropic `k` then force
  `B v k = 0` — Flint's radical obstruction is the `Q k = 0` case.
* `bddBelow_of_cross_bound`: neutral positivity plus the estimate
  gives boundedness below, `Q (v + k) ≥ Q v - C`. Neutral positivity
  is essential: at `C = 0` with `Q k < 0` and `B v k = 0` the estimate
  holds vacuously while the coset is unbounded below (counterexample
  `diag (0, -1)`, caught in audit).
* `bddBelow_iff_cross_bound`: the equivalence under neutral positivity.

Neutral positivity plus radical orthogonality alone do not give the
estimate in infinite dimensions; the estimate is the named joint. It
is not asserted for the Weil form here.
-/

noncomputable section

namespace GppBoundedBelow

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A everywhere-nonnegative quadratic has nonpositive discriminant. -/
theorem discriminant_of_quad_nonneg {a b c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) : b ^ 2 ≤ a * c := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · rw [hb]
      simp
    · have hcontra := h (-(|c| + 1) / (2 * b))
      have hval : (0 : ℝ) * (-(|c| + 1) / (2 * b)) ^ 2
          + 2 * b * (-(|c| + 1) / (2 * b)) + c = c - (|c| + 1) := by
        field_simp
        ring
      rw [hval] at hcontra
      have hcle : c ≤ |c| := le_abs_self c
      linarith
  · have hpos : 0 < a := by
      by_contra hnot
      have hneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hnot) ha
      set t := (|c| + 2 * |b| + 1) / (-a) + 1 with htdef
      have ht1 : 1 < t := by
        rw [htdef]
        have h1 : 0 < (|c| + 2 * |b| + 1) / (-a) :=
          div_pos (by positivity) (by linarith)
        linarith
      have ht : 0 < t := by linarith
      have hquad := h t
      have hbig : (-a) * t = (|c| + 2 * |b| + 1) + (-a) := by
        rw [htdef]
        field_simp
        ring
      have hsq : a * t ^ 2 = -((|c| + 2 * |b| + 1) + (-a)) * t := by
        have h1 : a * t ^ 2 = -((-a) * t) * t := by ring
        rw [h1, hbig]
      have hcross : 2 * b * t ≤ 2 * |b| * t := by
        have h1 : b ≤ |b| := le_abs_self b
        nlinarith [h1, ht]
      have hcabs : |c| ≤ |c| * t := by
        have h1 : (1 : ℝ) ≤ t := ht1.le
        nlinarith [h1, abs_nonneg c]
      have hcle : c ≤ |c| := le_abs_self c
      nlinarith [hquad, hsq, hcross, hcabs, hcle, ht, ht1, hneg,
        abs_nonneg b, abs_nonneg c]
    have hmin := h (-b / a)
    have hrewrite : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c
        = c - b ^ 2 / a := by
      field_simp
      ring
    rw [hrewrite] at hmin
    have h3 : b ^ 2 / a ≤ c := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hpos.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hpos)] at h4

theorem quad_expand {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hsymm : ∀ x y, B x y = B y x) (v k : E) (t : ℝ) :
    GppInfSchur.Q B (v + t • k)
      = GppInfSchur.Q B v + 2 * t * B v k + t ^ 2 * GppInfSchur.Q B k := by
  unfold GppInfSchur.Q
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [hsymm k v]
  ring

/-- **Boundedness below gives the cross-term estimate.** -/
theorem cross_bound_of_bddBelow {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hsymm : ∀ x y, B x y = B y x) {K : Submodule ℝ E} {v : E}
    (hbdd : BddBelow {q | ∃ k ∈ K, q = GppInfSchur.Q B (v + k)}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ K, (B v k) ^ 2 ≤ C * GppInfSchur.Q B k := by
  obtain ⟨m, hm⟩ := hbdd
  refine ⟨GppInfSchur.Q B v - m, ?_, fun k hk => ?_⟩
  · have h0 : m ≤ GppInfSchur.Q B (v + 0) :=
      hm ⟨0, K.zero_mem, rfl⟩
    simpa using sub_nonneg.mpr h0
  · have hquad : ∀ t : ℝ, 0 ≤ GppInfSchur.Q B k * t ^ 2
        + 2 * B v k * t + (GppInfSchur.Q B v - m) := by
      intro t
      have hmem : m ≤ GppInfSchur.Q B (v + t • k) :=
        hm ⟨t • k, K.smul_mem t hk, rfl⟩
      rw [quad_expand hsymm] at hmem
      linarith
    have hdisc := discriminant_of_quad_nonneg hquad
    linarith [hdisc]

/-- **The cross-term estimate gives boundedness below.** -/
theorem bddBelow_of_cross_bound {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hsymm : ∀ x y, B x y = B y x) {K : Submodule ℝ E} {v : E}
    (hKpos : ∀ k ∈ K, 0 ≤ GppInfSchur.Q B k)
    {C : ℝ} (hC : 0 ≤ C)
    (hcross : ∀ k ∈ K, (B v k) ^ 2 ≤ C * GppInfSchur.Q B k) :
    BddBelow {q | ∃ k ∈ K, q = GppInfSchur.Q B (v + k)} := by
  refine ⟨GppInfSchur.Q B v - C, ?_⟩
  rintro q ⟨k, hk, rfl⟩
  have hexpand : GppInfSchur.Q B (v + k)
      = GppInfSchur.Q B v + 2 * B v k + GppInfSchur.Q B k := by
    have h := quad_expand hsymm v k 1
    simpa using h
  rw [hexpand]
  have hbound := hcross k hk
  have hQk : 0 ≤ GppInfSchur.Q B k := hKpos k hk
  have hamgm : 2 * |B v k| ≤ C + GppInfSchur.Q B k := by
    have hsq : (2 * |B v k|) ^ 2 ≤ (C + GppInfSchur.Q B k) ^ 2 := by
      nlinarith [hbound, sq_nonneg (C - GppInfSchur.Q B k),
        sq_abs (B v k)]
    have hnn : 0 ≤ C + GppInfSchur.Q B k := add_nonneg hC hQk
    by_contra hnot
    have hgt : C + GppInfSchur.Q B k < 2 * |B v k| := lt_of_not_ge hnot
    nlinarith [hsq, hgt, hnn, abs_nonneg (B v k)]
  have hge : -(C + GppInfSchur.Q B k) ≤ 2 * B v k := by
    have h1 := neg_abs_le (B v k)
    linarith [hamgm]
  linarith

/-- **Boundedness below iff the cross-term estimate.** -/
theorem bddBelow_iff_cross_bound {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hsymm : ∀ x y, B x y = B y x) {K : Submodule ℝ E} {v : E}
    (hKpos : ∀ k ∈ K, 0 ≤ GppInfSchur.Q B k) :
    BddBelow {q | ∃ k ∈ K, q = GppInfSchur.Q B (v + k)} ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ K, (B v k) ^ 2 ≤ C * GppInfSchur.Q B k := by
  constructor
  · exact cross_bound_of_bddBelow hsymm
  · rintro ⟨C, hC, hcross⟩
    exact bddBelow_of_cross_bound hsymm hKpos hC hcross

end GppBoundedBelow

end

#print axioms GppBoundedBelow.discriminant_of_quad_nonneg
#print axioms GppBoundedBelow.bddBelow_iff_cross_bound
