import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import GppVerify.RiemannHypothesis.InversionSelfDual

/-!
# The horizon is the fold (Lean part, Heart D5)

PROVED statements of §4 of D. Toupin, *Two Copies and a Fermion Spectrum* (and the matching
equations `eq:primaries`, `eq:fold` of *A Fermion on the Fold*):

* Proposition `prop:boostdil`: the boost `(x⁺, x⁻) ↦ (e^η x⁺, e^{-η} x⁻)` preserves both wedges
  and the future horizon, acts on the horizon as the dilation `x ↦ e^η x`, the reflection swaps
  the wedges, and for `η ≠ 0` the bifurcation point is the only fixed point.
* Proposition `prop:line`, the two Mellin identities
  `𝓜(D_a f)(s) = a^{½-s} 𝓜f(s)` and `𝓜(𝒥f)(s) = conj 𝓜f(1 - s̄)`, and on primaries
  `D_a f_s = a^{s-½} f_s`, `𝒥 f_s = f_{1-s̄}`; `𝒥 f_s = f_s ⇔ Re s = ½`.
  (Unitarity of `𝓜` on `Re s = ½` is `GppVerify.Analysis.MellinPlancherelHalfLine`.)
* Proposition `prop:tfd`, the algebraic core in finite dimensions (Hilbert–Schmidt picture,
  `Ω = ρ^{1/2} =: r`): the vector state is `Tr(ρ a)`, `Ω` is cyclic and separating,
  `J(Δ^{1/2}(a Ω)) = a* Ω` with `J X = X*`, `Δ^{1/2} X = r X r⁻¹`, `J` is an involution and
  `J L_a J = R_{a*}`, so `J 𝓜 J = 𝓜'`.

No `sorry`, no axiom.
-/

open Complex ComplexConjugate MeasureTheory Set

namespace HeartFoldHorizon

/-! ## Boosts and the Rindler wedges (null coordinates `(x⁺, x⁻)`) -/

noncomputable def boost (η : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (Real.exp η * x.1, Real.exp (-η) * x.2)

def rightWedge : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ x.2 < 0}
def leftWedge : Set (ℝ × ℝ) := {x | x.1 < 0 ∧ 0 < x.2}
def futureHorizon : Set (ℝ × ℝ) := {x | x.2 = 0 ∧ 0 < x.1}

theorem boost_mem_rightWedge_iff (η : ℝ) (x : ℝ × ℝ) :
    boost η x ∈ rightWedge ↔ x ∈ rightWedge := by
  simp only [rightWedge, boost, mem_setOf_eq]
  rw [mul_pos_iff_of_pos_left (Real.exp_pos η)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by nlinarith [Real.exp_pos (-η)]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, mul_neg_of_pos_of_neg (Real.exp_pos _) h2⟩

theorem boost_mem_leftWedge_iff (η : ℝ) (x : ℝ × ℝ) :
    boost η x ∈ leftWedge ↔ x ∈ leftWedge := by
  simp only [leftWedge, boost, mem_setOf_eq]
  rw [mul_pos_iff_of_pos_left (Real.exp_pos (-η))]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith [Real.exp_pos η], h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_neg_of_pos_of_neg (Real.exp_pos _) h1, h2⟩

theorem boost_mem_futureHorizon_iff (η : ℝ) (x : ℝ × ℝ) :
    boost η x ∈ futureHorizon ↔ x ∈ futureHorizon := by
  simp only [futureHorizon, boost, mem_setOf_eq, mul_eq_zero, (Real.exp_pos _).ne', false_or]
  rw [mul_pos_iff_of_pos_left (Real.exp_pos η)]

/-- On the horizon the boost is the dilation `x ↦ e^η x`. -/
theorem boost_on_horizon (η x : ℝ) : boost η (x, 0) = (Real.exp η * x, 0) := by
  simp [boost]

/-- The reflection `x ↦ -x` (with `t ↦ -t`) exchanges the wedges. -/
theorem neg_mem_rightWedge_iff (x : ℝ × ℝ) : -x ∈ rightWedge ↔ x ∈ leftWedge := by
  simp only [rightWedge, leftWedge, mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, neg_pos,
    neg_lt_zero]

/-- For `η ≠ 0` the bifurcation point is the only fixed point of the boost. -/
theorem boost_fixed_iff {η : ℝ} (hη : η ≠ 0) (x : ℝ × ℝ) : boost η x = x ↔ x = 0 := by
  constructor
  · intro h
    have h1 : Real.exp η * x.1 = x.1 := congrArg Prod.fst h
    have h2 : Real.exp (-η) * x.2 = x.2 := congrArg Prod.snd h
    have e1 : Real.exp η ≠ 1 := fun e => hη (Real.exp_eq_one_iff η |>.mp e)
    have e2 : Real.exp (-η) ≠ 1 := fun e => hη (by simpa using Real.exp_eq_one_iff (-η) |>.mp e)
    have hx1 : x.1 = 0 := by
      have : (Real.exp η - 1) * x.1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr e1)
    have hx2 : x.2 = 0 := by
      have : (Real.exp (-η) - 1) * x.2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr e2)
    exact Prod.ext hx1 hx2
  · rintro rfl; simp [boost]

/-! ## Mellin transform: the dilation and the inversion -/

/-- The unitary dilation `(D_a f)(x) = √a f(ax)`. -/
noncomputable def dil (a : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := (Real.sqrt a : ℂ) * f (a * x)

theorem mellin_conj (f : ℝ → ℂ) (w : ℂ) :
    mellin (fun t => conj (f t)) w = conj (mellin f (conj w)) := by
  simp only [mellin]
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : (t : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg (le_of_lt ht)]; exact Real.pi_pos.ne
  simp only [smul_eq_mul, map_mul]
  congr 1
  have := conj_cpow (t : ℂ) (w - 1) ht'
  rw [conj_ofReal] at this
  rw [this, map_sub, map_one]

/-- `prop:line`: `𝓜(D_a f)(s) = a^{½ - s} 𝓜f(s)`. -/
theorem mellin_dil (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (s : ℂ) :
    mellin (dil a f) s = (a : ℂ) ^ ((1 / 2 : ℂ) - s) * mellin f s := by
  have h1 : dil a f = fun x => (Real.sqrt a : ℂ) • f (a * x) := by
    funext x; simp [dil, smul_eq_mul]
  rw [h1, mellin_const_smul, mellin_comp_mul_left f s ha, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [sub_eq_add_neg, cpow_add _ _ ha0]
  congr 1
  rw [Real.sqrt_eq_rpow, ofReal_cpow ha.le]
  push_cast; rfl

/-- `prop:line`: `𝓜(𝒥f)(s) = conj 𝓜f(1 - s̄)`, for `(𝒥f)(x) = x⁻¹ conj f(x⁻¹)`. -/
theorem mellin_J (f : ℝ → ℂ) (s : ℂ) :
    mellin (GppInversionSelfDual.J f) s = conj (mellin f (1 - conj s)) := by
  have h1 : GppInversionSelfDual.J f = fun t : ℝ => (t : ℂ) ^ (-1 : ℂ) • conj (f t⁻¹) := by
    funext t; simp [GppInversionSelfDual.J, cpow_neg_one, smul_eq_mul]
  rw [h1, mellin_cpow_smul, mellin_comp_inv (fun t => conj (f t)), mellin_conj]
  congr 2
  simp [map_neg, map_add, map_sub, map_one]
  ring

/-- The primary `f_s(x) = x^{s-1}`. -/
noncomputable def primary (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (s - 1)

/-- `eq:primaries`: `D_a f_s = a^{s-½} f_s`. -/
theorem dil_primary (s : ℂ) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    dil a (primary s) x = (a : ℂ) ^ (s - 1 / 2) * primary s x := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [dil, primary]
  rw [ofReal_mul, mul_cpow_ofReal_nonneg ha.le hx.le, ← mul_assoc]
  congr 1
  rw [Real.sqrt_eq_rpow, ofReal_cpow ha.le, ← cpow_add _ _ ha0]
  congr 1; push_cast; ring

/-- `eq:fold`: `𝒥 f_s = f_{1 - s̄}`: on dimensions `𝒥` is the fold `τ(s) = 1 - s̄`. -/
theorem J_primary (s : ℂ) {x : ℝ} (hx : 0 < x) :
    GppInversionSelfDual.J (primary s) x = primary (1 - conj s) x := by
  have e1 : primary s = GppInversionSelfDual.prim (1 - s) := by
    funext y; simp [primary, GppInversionSelfDual.prim]
  rw [e1, GppInversionSelfDual.J_prim _ hx]
  simp [primary, GppInversionSelfDual.prim, map_sub, map_one]

/-- The fold fixes a primary exactly on the line. -/
theorem J_primary_fixed_iff (s : ℂ) :
    (∀ x : ℝ, 0 < x → GppInversionSelfDual.J (primary s) x = primary s x) ↔ s.re = 1 / 2 := by
  have e1 : primary s = GppInversionSelfDual.prim (1 - s) := by
    funext y; simp [primary, GppInversionSelfDual.prim]
  rw [e1, GppInversionSelfDual.prim_selfDual_iff]
  simp only [sub_re, one_re]
  constructor <;> intro h <;> linarith

/-! ## The thermofield double in finite dimensions (algebraic core of `prop:tfd`) -/

section TFD
variable {n : Type*} [Fintype n] [DecidableEq n]
open Matrix

/-- The vector state of `Ω = r` (`r = ρ^{1/2}`, Hermitian) on `a ⊗ 1` is `Tr(r² a) = Tr(ρ a)`. -/
theorem tfd_state (r a : Matrix n n ℂ) (hr : r.IsHermitian) :
    trace (rᴴ * (a * r)) = trace (r * r * a) := by
  rw [hr.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- `Ω` is separating for `𝓜 = {X ↦ a X}`. -/
theorem tfd_separating (r a : Matrix n n ℂ) (hr : IsUnit r.det) (h : a * r = 0) : a = 0 := by
  have := congrArg (· * r⁻¹) h
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hr] using this

/-- `Ω` is cyclic for `𝓜`. -/
theorem tfd_cyclic (r X : Matrix n n ℂ) (hr : IsUnit r.det) : ∃ a, a * r = X :=
  ⟨X * r⁻¹, by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hr, Matrix.mul_one]⟩

/-- Polar decomposition of the Tomita map: `J(Δ^{1/2}(a Ω)) = a* Ω`, with `J X = X*` and
`Δ^{1/2} X = r X r⁻¹`. -/
theorem tfd_tomita (r a : Matrix n n ℂ) (hr : r.IsHermitian) (hu : IsUnit r.det) :
    (r * (a * r) * r⁻¹)ᴴ = aᴴ * r := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
    conjTranspose_mul, hr.eq]

/-- `J` is an involution. -/
theorem tfd_J_involutive (X : Matrix n n ℂ) : (Xᴴ)ᴴ = X := conjTranspose_conjTranspose X

/-- `J L_a J = R_{a*}`: modular conjugation carries `𝓜` onto its commutant `𝓜'`. -/
theorem tfd_J_left_mul (a X : Matrix n n ℂ) : (a * Xᴴ)ᴴ = X * aᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

end TFD

end HeartFoldHorizon

#print axioms HeartFoldHorizon.boost_mem_rightWedge_iff
#print axioms HeartFoldHorizon.boost_mem_leftWedge_iff
#print axioms HeartFoldHorizon.boost_mem_futureHorizon_iff
#print axioms HeartFoldHorizon.boost_on_horizon
#print axioms HeartFoldHorizon.neg_mem_rightWedge_iff
#print axioms HeartFoldHorizon.boost_fixed_iff
#print axioms HeartFoldHorizon.mellin_conj
#print axioms HeartFoldHorizon.mellin_dil
#print axioms HeartFoldHorizon.mellin_J
#print axioms HeartFoldHorizon.dil_primary
#print axioms HeartFoldHorizon.J_primary
#print axioms HeartFoldHorizon.J_primary_fixed_iff
#print axioms HeartFoldHorizon.tfd_state
#print axioms HeartFoldHorizon.tfd_separating
#print axioms HeartFoldHorizon.tfd_cyclic
#print axioms HeartFoldHorizon.tfd_tomita
#print axioms HeartFoldHorizon.tfd_J_involutive
#print axioms HeartFoldHorizon.tfd_J_left_mul
