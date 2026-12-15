/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import GppVerify.RiemannHypothesis.StructuralPhaseNonuniqueness
import Mathlib.Tactic

/-!
# Independence theorem: displaced arithmetic assignments

The established premises are composition
`φ(qr) = φ(q) + φ(r)` for positive rationals and inversion
antisymmetry `φ(q⁻¹) = -φ(q)`, the assignment form of parity
covariance, together with the Theorem A geometric premises on the
doubled sewing operator: Hermiticity, indefiniteness, sheet-swap
compatibility, and spectrum in characteristic-polynomial form. Every
displaced model below discharges the complete premise set, geometric
and assignment-level together, with the sewing operator conjugated by
the displaced phases at the prime labels `2` and `3`. The displaced family
`φ_s(q) = log q + s * (v₂(q)/2 + v₃(q)/3)` satisfies both premises for
every real `s`, and distinct parameters give distinct assignments.
Hence the premises do not uniquely derive the Mellin assignment
`φ(q) = log q`.

The automorphism obstruction is exhibited directly: transposing the
prime generators `2` and `3` gives another assignment satisfying the
same premises, with value `log 3` at `2`.

The displaced-clock regression test is order compatibility. The
assignment `φ₁` is positive at the primes `2` and `3`, yet negative at
the composite rational `3^53 / 2^84 > 1`. Order compatibility on the
whole group is therefore a genuinely new principle relative to the
premises above, not a consequence of them. No derivation of that
principle from two-sheet dynamics is claimed here.
-/

namespace GppIndependence

/-- Two-prime displacement: completely additive on positive rationals,
with values `1/2` at `2` and `1/3` at `3`. -/
noncomputable def displacement (q : ℚ) : ℝ :=
  (padicValRat 2 q : ℝ) / 2 + (padicValRat 3 q : ℝ) / 3

/-- The displaced arithmetic assignment with parameter `s`.
At `s = 0` this is the Mellin assignment `log q`. -/
noncomputable def displacedAssignment (s : ℝ) (q : ℚ) : ℝ :=
  Real.log q + s * displacement q

/-- The established assignment-level premises: composition and
inversion antisymmetry on positive rationals. -/
def AssignmentPremises (φ : ℚ → ℝ) : Prop :=
  (∀ q r : ℚ, 0 < q → 0 < r → φ (q * r) = φ q + φ r) ∧
    ∀ q : ℚ, 0 < q → φ q⁻¹ = -φ q

theorem displacement_mul {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    displacement (q * r) = displacement q + displacement r := by
  simp only [displacement, padicValRat.mul hq hr, Int.cast_add]
  ring

theorem displacement_inv (q : ℚ) :
    displacement q⁻¹ = -displacement q := by
  simp only [displacement, padicValRat.inv, Int.cast_neg]
  ring

/-- Exact preservation: every displaced assignment satisfies the
complete assignment-level premise set. -/
theorem displacedAssignment_premises (s : ℝ) :
    AssignmentPremises (displacedAssignment s) := by
  constructor
  · intro q r hq hr
    simp only [displacedAssignment, Rat.cast_mul,
      Real.log_mul (show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne')
        (show (r : ℝ) ≠ 0 by exact_mod_cast hr.ne'),
      displacement_mul hq.ne' hr.ne']
    ring
  · intro q hq
    simp only [displacedAssignment, Rat.cast_inv, Real.log_inv,
      displacement_inv]
    ring

theorem displacement_two : displacement 2 = 1 / 2 := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by norm_num)
  have h3 : padicValRat 3 (2 : ℚ) = 0 := by
    have hnat : padicValRat 3 ((2 : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num)]
      simp
    exact_mod_cast hnat
  simp [displacement, h2, h3]

theorem displacedAssignment_two (s : ℝ) :
    displacedAssignment s 2 = Real.log 2 + s / 2 := by
  simp [displacedAssignment, displacement_two]
  ring

/-- Parameterized freedom with non-equivalence: distinct displacement
parameters give distinct arithmetic assignments, distinguished already
by their value at `2`. -/
theorem displacedAssignment_injective :
    Function.Injective displacedAssignment := by
  intro s t h
  have h2 := congrFun h 2
  rw [displacedAssignment_two, displacedAssignment_two] at h2
  linarith

theorem displacedAssignment_ne_zero_param {s : ℝ} (hs : s ≠ 0) :
    displacedAssignment s ≠ displacedAssignment 0 :=
  fun h => hs (displacedAssignment_injective h)

/-- Independence conclusion: the established premises do not uniquely
derive the Mellin assignment. The displaced family at any `s ≠ 0` is
a model of the same complete premise set with a different assignment. -/
theorem premises_do_not_uniquely_derive_mellin :
    ¬ ∀ φ : ℚ → ℝ, AssignmentPremises φ →
      ∀ q : ℚ, 0 < q → φ q = Real.log q := by
  intro h
  have h1 := h (displacedAssignment 1) (displacedAssignment_premises 1) 2
    (by norm_num)
  rw [displacedAssignment_two] at h1
  norm_num at h1

/-- The transposed assignment: prime generators `2` and `3` exchanged.
It satisfies the same premises, exhibiting the automorphism
obstruction directly. -/
noncomputable def transposedAssignment (q : ℚ) : ℝ :=
  Real.log q + ((padicValRat 2 q : ℝ) - (padicValRat 3 q : ℝ)) *
    (Real.log 3 - Real.log 2)

theorem transposedAssignment_premises :
    AssignmentPremises transposedAssignment := by
  constructor
  · intro q r hq hr
    simp only [transposedAssignment, Rat.cast_mul,
      Real.log_mul (show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne')
        (show (r : ℝ) ≠ 0 by exact_mod_cast hr.ne'),
      padicValRat.mul hq.ne' hr.ne', Int.cast_add]
    ring
  · intro q hq
    simp only [transposedAssignment, Rat.cast_inv, Real.log_inv,
      padicValRat.inv, Int.cast_neg]
    ring

theorem transposedAssignment_two :
    transposedAssignment 2 = Real.log 3 := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by norm_num)
  have h3 : padicValRat 3 (2 : ℚ) = 0 := by
    have hnat : padicValRat 3 ((2 : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num)]
      simp
    exact_mod_cast hnat
  simp [transposedAssignment, h2, h3]

theorem transposedAssignment_ne_mellin :
    transposedAssignment ≠ fun q : ℚ => Real.log (q : ℝ) := by
  intro h
  have h2 := congrFun h 2
  rw [transposedAssignment_two] at h2
  have hlt : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  norm_num at h2
  linarith

/-- Displaced-clock regression test: `φ₁` violates order compatibility
at the composite rational `3^53 / 2^84 > 1`, although the premises
above hold exactly. Order compatibility on the whole group is a new
principle relative to those premises. -/
theorem displacedAssignment_one_order_violation :
    (1 : ℚ) < (3 : ℚ) ^ 53 / (2 : ℚ) ^ 84 ∧
      displacedAssignment 1 ((3 : ℚ) ^ 53 / (2 : ℚ) ^ 84) < 0 := by
  have hq1 : (1 : ℚ) < (3 : ℚ) ^ 53 / (2 : ℚ) ^ 84 := by
    rw [lt_div_iff₀ (by positivity)]
    norm_num
  refine ⟨hq1, ?_⟩
  have hv2 : padicValRat 2 ((3 : ℚ) ^ 53 / (2 : ℚ) ^ 84) = -84 := by
    rw [padicValRat.div (by positivity) (by positivity),
      padicValRat.pow, padicValRat.pow]
    have h3 : padicValRat 2 (3 : ℚ) = 0 := by
      have hnat : padicValRat 2 ((3 : ℕ) : ℚ) = 0 := by
        rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num)]
        simp
      exact_mod_cast hnat
    have hself : padicValRat 2 (2 : ℚ) = 1 :=
      padicValRat.self (by norm_num)
    rw [h3, hself]
    norm_num
  have hv3 : padicValRat 3 ((3 : ℚ) ^ 53 / (2 : ℚ) ^ 84) = 53 := by
    rw [padicValRat.div (by positivity) (by positivity),
      padicValRat.pow, padicValRat.pow]
    have h2 : padicValRat 3 (2 : ℚ) = 0 := by
      have hnat : padicValRat 3 ((2 : ℕ) : ℚ) = 0 := by
        rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num)]
        simp
      exact_mod_cast hnat
    have hself : padicValRat 3 (3 : ℚ) = 1 :=
      padicValRat.self (by norm_num)
    rw [h2, hself]
    norm_num
  have hdisp : displacement ((3 : ℚ) ^ 53 / (2 : ℚ) ^ 84) = -73 / 3 := by
    simp [displacement, hv2, hv3]
    norm_num
  have hloglt : Real.log (((3 : ℚ) ^ 53 / (2 : ℚ) ^ 84 : ℚ) : ℝ) < 1 := by
    have hq2 : (((3 : ℚ) ^ 53 / (2 : ℚ) ^ 84 : ℚ) : ℝ) < 2 := by
      have h : (3 : ℚ) ^ 53 / (2 : ℚ) ^ 84 < 2 := by
        rw [div_lt_iff₀ (by positivity)]
        norm_num
      exact_mod_cast h
    have hlog2 : Real.log (2 : ℝ) < 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        (by norm_num)
      linarith
    have hpos : (0 : ℝ) < ((3 : ℚ) ^ 53 / (2 : ℚ) ^ 84 : ℚ) := by
      positivity
    linarith [Real.log_lt_log hpos hq2]
  simp only [displacedAssignment, hdisp]
  linarith

/-- Displaced phases at the two prime labels of the finite geometric
sector: the assignment values at `2` and `3`. -/
noncomputable def displacedPhases (s : ℝ) : Fin 2 → ℝ :=
  ![displacedAssignment s 2, displacedAssignment s 3]

/-- The complete premise set, geometric and assignment-level together:
composition and inversion antisymmetry for the assignment, and for the
displaced sewing operator Hermiticity, indefiniteness, sheet-swap
compatibility, and spectrum equal to the undisplaced sewing operator
in characteristic-polynomial form. -/
def CompletePremises (s : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  AssignmentPremises (displacedAssignment s) ∧
    (GppStructuralPhase.sewingTheta (displacedPhases s) A).IsHermitian ∧
    (∃ u v : Fin 2 ⊕ Fin 2 → ℂ,
      0 < (GppStructuralPhase.quadForm
        (GppStructuralPhase.sewingTheta (displacedPhases s) A) u).re ∧
        (GppStructuralPhase.quadForm
          (GppStructuralPhase.sewingTheta (displacedPhases s) A) v).re < 0) ∧
    GppStructuralPhase.sheetSwap *
        GppStructuralPhase.sewingTheta (displacedPhases s) A *
        GppStructuralPhase.sheetSwap =
      GppStructuralPhase.sewingTheta (displacedPhases s) A ∧
    (GppStructuralPhase.sewingTheta (displacedPhases s) A).charpoly =
      (GppStructuralPhase.sewing A).charpoly

/-- Exact preservation of the complete premise set: every displaced
model, for every real parameter `s` and every nonzero Hermitian
sewing block `A`, satisfies the geometric premises and the assignment
premises together. Nothing is carried by framing; each premise is
discharged by the Theorem A structural results. -/
theorem displacedModel_completePremises (s : ℝ)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) (hA0 : A ≠ 0) :
    CompletePremises s A :=
  ⟨displacedAssignment_premises s,
    GppStructuralPhase.sewingTheta_isHermitian hA _,
    GppStructuralPhase.sewingTheta_indefinite hA hA0 _,
    GppStructuralPhase.swap_sewingTheta_swap _ A,
    GppStructuralPhase.charpoly_sewingTheta _ A⟩

/-- Non-derivability against the complete premise set: models
satisfying every geometric and assignment premise together still do
not uniquely give the Mellin assignment. The displaced model at
`s = 1` is the counterexample, with the concrete nonzero Hermitian
block `!![0, 1; 1, 0]`. -/
theorem completePremises_do_not_uniquely_derive_mellin :
    ¬ ∀ s : ℝ, CompletePremises s !![0, 1; 1, 0] →
      ∀ q : ℚ, 0 < q → displacedAssignment s q = Real.log q := by
  intro h
  have hA : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose]
  have hA0 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    intro hzero
    have := congrFun (congrFun hzero 0) 1
    simp at this
  have h1 := h 1 (displacedModel_completePremises 1 hA hA0) 2
    (by norm_num)
  rw [displacedAssignment_two] at h1
  norm_num at h1

end GppIndependence

#print axioms GppIndependence.displacedAssignment_premises
#print axioms GppIndependence.displacedAssignment_injective
#print axioms GppIndependence.premises_do_not_uniquely_derive_mellin
#print axioms GppIndependence.transposedAssignment_premises
#print axioms GppIndependence.transposedAssignment_ne_mellin
#print axioms GppIndependence.displacedAssignment_one_order_violation
#print axioms GppIndependence.displacedModel_completePremises
#print axioms GppIndependence.completePremises_do_not_uniquely_derive_mellin
