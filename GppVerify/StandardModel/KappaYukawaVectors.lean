import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import GppVerify.StandardModel.KappaShadow3

/-!
# Phase-model vectors on Gr(2,4) and the κ angles

The tangent space to Gr(2,4) at the standard plane is
`Hom(Λ, Λ⊥) ≅ M₂(ℂ)`, with Kähler form
`Ω(A,B) = -Im Tr(A† B)` and Frobenius norm.

Claude's sector assertion (kappa paper): the down, lepton and up
Yukawa directions have `cos²α = 3/8, 1/2, 5/8`, i.e. `n/8` for
`n = 3, 4, 5` imaginary Cayley–Dickson directions out of
`dim 𝕆 = 8`.

What is proved here is the explicit phase model for that assertion.
The generation direction is `E₁₁`, and the count-`n` phase vector is

  `Aₙ = (√((8-n)/8) + i√(n/8)) E₁₁`,

the unit vector in the complex line spanned by `E₁₁` whose
holomorphic (imaginary, `J`-rotated) weight is exactly `n/8` of the
total.  We compute, do not assert:

* `‖Aₙ‖² = 1` for `n ≤ 8`,
* `Ω(E₁₁, Aₙ)² = n/8`,

so the phase model's `cos²αₙ = n/8` under the paper's definition
`cos α = |Ω(X,Y)| / (|X||Y|)`, giving `3/8, 1/2, 5/8` at
`n = 3, 4, 5`, hence `κ = 17/8, 5/2, 23/8`, the shadow sum rule
`κₙ + κ₈₋ₙ = 5`, and equal spacing `κₙ₊₁ - κₙ = 3/8`.

Exact scope: `Aₙ` is a phase vector in the complex line of `E₁₁`,
constructed to carry holomorphic weight `n/8`.  This module does
not identify `A₃, A₄, A₅` with the actual down, lepton and up
Yukawa directions.  That identification — deriving, from the gauge
representations, that the sector directions are these phase vectors
with counts `n = 3, 4, 5` — is the remaining obligation, and the
`down`/`lepton`/`up` names below label the count-`3`/`4`/`5` phase
values under that identification, not a proved sector assignment.
-/

namespace GppKappaYukawaVectors

open GppKappaShadow3

/-- Frobenius norm squared on `M₂(ℂ) ≅ T Gr(2,4)`. -/
def normSq (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

/-- Kähler form `Ω(A,B) = -Im Tr(A† B) = -Im ∑ conj(Aᵢⱼ) Bᵢⱼ`. -/
def omegaForm (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  -(∑ i, ∑ j, (starRingEnd ℂ) (A i j) * B i j).im

/-- Generation direction `E₁₁`. -/
def genVec : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, 0]]

/-- Phase-model vector with imaginary-dimension count `n`:
`(√((8-n)/8) + i√(n/8)) E₁₁`. -/
def yukawaVec (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(Real.sqrt ((8 - n : ℝ) / 8) : ℂ)
      + Complex.I * (Real.sqrt (n / 8) : ℂ), 0], ![0, 0]]

theorem genVec_normSq : normSq genVec = 1 := by
  simp [normSq, genVec, Fin.sum_univ_two]

theorem yukawaVec_normSq (n : ℕ) (hn : n ≤ 8) : normSq (yukawaVec n) = 1 := by
  have hn8 : (n : ℝ) ≤ 8 := by exact_mod_cast hn
  have h1 : (0 : ℝ) ≤ (8 - n : ℝ) / 8 := by positivity
  have h2 : (0 : ℝ) ≤ (n : ℝ) / 8 := by positivity
  simp [normSq, yukawaVec, Fin.sum_univ_two, Complex.normSq_add_mul_I,
    Real.sq_sqrt h1, Real.sq_sqrt h2]
  field_simp
  ring

/-- The computed holomorphic angle of the phase model:
`Ω(E₁₁, Aₙ)² = n/8`.  With both vectors unit, this is the
phase model's `cos²αₙ = n/8`; identifying `Aₙ` with an actual
sector Yukawa direction is the obligation named in the header. -/
theorem omegaForm_gen_yukawa_sq (n : ℕ) :
    (omegaForm genVec (yukawaVec n)) ^ 2 = n / 8 := by
  have h2 : (0 : ℝ) ≤ (n : ℝ) / 8 := by positivity
  simp [omegaForm, genVec, yukawaVec, Fin.sum_univ_two, Real.sq_sqrt h2]

theorem cos2_down : (omegaForm genVec (yukawaVec 3)) ^ 2 = 3 / 8 := by
  rw [omegaForm_gen_yukawa_sq]; norm_num

theorem cos2_lepton : (omegaForm genVec (yukawaVec 4)) ^ 2 = 1 / 2 := by
  rw [omegaForm_gen_yukawa_sq]; norm_num

theorem cos2_up : (omegaForm genVec (yukawaVec 5)) ^ 2 = 5 / 8 := by
  rw [omegaForm_gen_yukawa_sq]; norm_num

/-- κ as a function of the imaginary-dimension count: `κₙ = 1 + 3n/8`. -/
def kappaOfCount (n : ℕ) : ℝ := kappaFS (n / 8)

theorem kappaOfCount_down : kappaOfCount 3 = 17 / 8 := by
  simp [kappaOfCount, kappaFS]; norm_num

theorem kappaOfCount_lepton : kappaOfCount 4 = 5 / 2 := by
  simp [kappaOfCount, kappaFS]; norm_num

theorem kappaOfCount_up : kappaOfCount 5 = 23 / 8 := by
  simp [kappaOfCount, kappaFS]; norm_num

/-- Shadow sum rule in count form: `κₙ + κ₈₋ₙ = 5` for `n ≤ 8`. -/
theorem kappaOfCount_shadow_sum (n : ℕ) (hn : n ≤ 8) :
    kappaOfCount n + kappaOfCount (8 - n) = 5 := by
  have hn8 : (n : ℝ) ≤ 8 := by exact_mod_cast hn
  have hcast : ((8 - n : ℕ) : ℝ) = 8 - n := by
    rw [Nat.cast_sub hn]; norm_num
  simp [kappaOfCount, kappaFS, hcast]
  ring

/-- Equal spacing of the triality orbit: `κₙ₊₁ - κₙ = 3/8`. -/
theorem kappaOfCount_spacing (n : ℕ) :
    kappaOfCount (n + 1) - kappaOfCount n = 3 / 8 := by
  simp [kappaOfCount, kappaFS]
  push_cast
  ring

#print axioms genVec_normSq
#print axioms yukawaVec_normSq
#print axioms omegaForm_gen_yukawa_sq
#print axioms cos2_down
#print axioms cos2_lepton
#print axioms cos2_up
#print axioms kappaOfCount_down
#print axioms kappaOfCount_lepton
#print axioms kappaOfCount_up
#print axioms kappaOfCount_shadow_sum
#print axioms kappaOfCount_spacing

end GppKappaYukawaVectors
