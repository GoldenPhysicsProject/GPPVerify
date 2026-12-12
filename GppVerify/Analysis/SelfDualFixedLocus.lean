/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.RiemannHypothesis.HeartTwinLemmas
import GppVerify.RiemannHypothesis.LatticeShadowUnitary
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The self-dual fixed locus, general `d`

Trunk span 1 of the formalization pipeline (Daniel, 2026-12-11: Euclidean trunk
first, self-dual measure and Gaussian structure at its base). The shadow
involution at dimension `d` is `Δ ↦ d - Δ`. Its unitary (principal) locus —
where the shadow partner is the complex conjugate, `d - Δ = conj Δ` — is
exactly the line `Re Δ = d / 2`:

* `shadow_eq_conj_iff` : `shadow d Δ = conj Δ ↔ Δ.re = d / 2`.
* `shadow_one_eq_conj_iff` : at `d = 1` this is `Re Δ = 1 / 2`, the programme's
  `s = Δ` line.
* `shadow_two_eq_conj_iff` : at `d = 2` this is `Re Δ = 1`, the book's `Δ`
  convention, and `norm_phi_eq_one_of_shadow_two` recovers the lattice shadow
  unitarity `‖phi Δ‖ = 1` (`LatticeShadowUnitary`) as the `d = 2` case. The
  `d = 1` / `d = 2` reconciliation is this one lemma at two values of `d`.
* `re_eq_half_of_eigen_pos` : the pairing form. For a sesquilinear form `B`
  and a `B`-symmetric operator `D` (Heart's twin-lemma setup,
  `HeartTwinLemmas`), an eigenvector of the dilation generator with eigenvalue
  `i * (Δ - d / 2)` on a vector with `B v v ≠ 0` forces `Re Δ = d / 2`:
  positivity of the pairing lives exactly on the fixed locus.
  `neutral_of_re_ne_half` is the twin direction: off the locus the eigenvector
  is `B`-neutral.
* `mellin_weight_self_dual_iff` : the Mellin weight `x ^ (2σ - d)` on the
  half-line is invariant under the shadow substitution `x ↦ 1 / x` for every
  `x > 0` exactly when `σ = d / 2`. The self-dual measure is the one at the
  centre of the involution.
-/

open Complex

namespace GppSelfDual

/-- The shadow involution at dimension `d`: `Δ ↦ d - Δ`. -/
def shadow (d : ℝ) (Δ : ℂ) : ℂ := (d : ℂ) - Δ

/-- The shadow map is an involution. -/
theorem shadow_shadow (d : ℝ) (Δ : ℂ) : shadow d (shadow d Δ) = Δ := by
  simp [shadow]

/-- Twin pairs sum to the dimension: `Δ + shadow d Δ = d`. -/
theorem add_shadow (d : ℝ) (Δ : ℂ) : Δ + shadow d Δ = (d : ℂ) := by
  simp [shadow]

/-- The fixed point of the shadow involution is the centre `Δ = d / 2`. -/
theorem shadow_eq_self_iff {d : ℝ} {Δ : ℂ} : shadow d Δ = Δ ↔ Δ = (d : ℂ) / 2 := by
  constructor
  · intro h
    have : (2 : ℂ) * Δ = (d : ℂ) := by
      have h' : (d : ℂ) - Δ = Δ := h
      linear_combination -h'
    rw [← this]; ring
  · intro h
    rw [h]; simp [shadow]; ring

/-- **The unitary locus is the fixed line.** The shadow partner is the complex
conjugate exactly on `Re Δ = d / 2`. -/
theorem shadow_eq_conj_iff {d : ℝ} {Δ : ℂ} :
    shadow d Δ = conj Δ ↔ Δ.re = d / 2 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    simp [shadow] at hre
    linarith
  · intro h
    apply Complex.ext <;> simp [shadow, h] <;> linarith

/-- At `d = 1` the unitary locus is `Re Δ = 1 / 2`: the programme's `s = Δ`
line, the Riemann critical line under the identification. -/
theorem shadow_one_eq_conj_iff {Δ : ℂ} :
    shadow 1 Δ = conj Δ ↔ Δ.re = 1 / 2 := by
  rw [shadow_eq_conj_iff]; norm_num

/-- At `d = 2` the unitary locus is `Re Δ = 1`: the book's `Δ` convention.
One lemma, two dimensions — the `d = 1` and `d = 2` centres are the same
fixed-locus statement. -/
theorem shadow_two_eq_conj_iff {Δ : ℂ} :
    shadow 2 Δ = conj Δ ↔ Δ.re = 1 := by
  rw [shadow_eq_conj_iff]; norm_num

/-- The lattice shadow reflection coefficient `phi Δ = Λ(2 - Δ) / Λ(Δ)` is
unitary exactly as the `d = 2` fixed-locus statement says: on the locus
`shadow 2 Δ = conj Δ`, `‖phi Δ‖ = 1` (`LatticeShadowUnitary.norm_phi_eq_one`). -/
theorem norm_phi_eq_one_of_shadow_two {Δ : ℂ} (h : shadow 2 Δ = conj Δ) :
    ‖GppLatticeShadowUnitary.phi Δ‖ = 1 :=
  GppLatticeShadowUnitary.norm_phi_eq_one (shadow_two_eq_conj_iff.mp h)

/-- **Positivity lives on the fixed locus.** In Heart's twin-lemma setup
(`B` sesquilinear, `D` `B`-symmetric), an eigenvector of the dilation
generator with eigenvalue `i * (Δ - d / 2)` — the generator whose spectrum is
the displacement from the centre — on a vector with `B v v ≠ 0` forces
`Re Δ = d / 2`. -/
theorem re_eq_half_of_eigen_pos {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (D : V →ₗ[ℂ] V)
    (hD : ∀ v w, B (D v) w = B v (D w)) {v : V} {d : ℝ} {Δ : ℂ}
    (hv : D v = (Complex.I * (Δ - (d : ℂ) / 2)) • v) (hpos : B v v ≠ 0) :
    Δ.re = d / 2 := by
  have h := GppHeartTwin.eigen_real_of_pos B D hD hv hpos
  simp at h
  linarith

/-- The twin direction: off the fixed locus, the same eigenvector is
`B`-neutral. -/
theorem neutral_of_re_ne_half {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (D : V →ₗ[ℂ] V)
    (hD : ∀ v w, B (D v) w = B v (D w)) {v : V} {d : ℝ} {Δ : ℂ}
    (hv : D v = (Complex.I * (Δ - (d : ℂ) / 2)) • v) (hΔ : Δ.re ≠ d / 2) :
    B v v = 0 := by
  refine GppHeartTwin.twin_neutral B D hD hv ?_
  simp
  intro h
  exact hΔ (by linarith)

/-- **The self-dual Mellin weight.** The weight `x ^ (2σ - d)` on the
half-line is invariant under the shadow substitution `x ↦ 1 / x`, for every
`x > 0`, exactly when `σ = d / 2`: the self-dual measure sits at the centre
of the involution. -/
theorem mellin_weight_self_dual_iff {d σ : ℝ} :
    (∀ x : ℝ, 0 < x → x ^ (2 * σ - d) = (1 / x) ^ (2 * σ - d)) ↔ σ = d / 2 := by
  constructor
  · intro h
    have h1 := h (Real.exp 1) (Real.exp_pos 1)
    rw [Real.rpow_def_of_pos (Real.exp_pos 1),
      Real.rpow_def_of_pos (by positivity : (0:ℝ) < 1 / Real.exp 1)] at h1
    simp [Real.log_exp, Real.log_inv] at h1
    have h2 : (2 * σ - d) * 1 = (2 * σ - d) * (-1) := by
      have := Real.exp_injective h1
      simpa using this
    linarith
  · intro h x hx
    have : 2 * σ - d = 0 := by linarith
    rw [this]
    simp

end GppSelfDual

#print axioms GppSelfDual.shadow_eq_conj_iff
#print axioms GppSelfDual.shadow_one_eq_conj_iff
#print axioms GppSelfDual.shadow_two_eq_conj_iff
#print axioms GppSelfDual.norm_phi_eq_one_of_shadow_two
#print axioms GppSelfDual.re_eq_half_of_eigen_pos
#print axioms GppSelfDual.neutral_of_re_ne_half
#print axioms GppSelfDual.mellin_weight_self_dual_iff
