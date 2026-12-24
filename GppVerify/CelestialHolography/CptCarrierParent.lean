import GppVerify.CelestialHolography.GooglyAntiunitaryExchange
import Mathlib.Tactic

/-!
# The sheet exchange on a complexified tagged incidence carrier

Daniel's boundary CPT operator `𝔱` is sheet exchange of a parity pair: opposite in every
label at once, handedness included (the author's definition; *The Googly Problem and the
Nonchiral Ambitwistor Parent*, v10, §4).  This module defines `𝔱` on a concrete carrier and
proves its properties as theorems about the defined operator, with no datum field and no
hypothesis that a derivation could replace.

**The carrier.**  The sum carrier `ℂ⁴ × ℂ⁴`: the first slot is a twistor-type vector, the second
a dual-twistor-type vector.  The `V`/`V*` identification is **named**: it is the plain
coordinate pairing `cdot z w = ∑ zᵢ wᵢ` (`TaggedAmbitwistorParity` keeps the two types apart
precisely so that this identification is never implicit).  With a real matrix `R` acting on
`ℂ⁴` through its complexification,

  `𝔱 R (z, w) = (R w̄, R z̄)`,

the tag swap composed with complex conjugation and the real map `R`.

**What is proved, each conclusion under the hypothesis it uses** (these are two different
hypotheses and neither implies the other):

* antilinearity and additivity: no hypothesis;
* `𝔱 R` is an involution: `R * R = 1`;
* incidence `z·w = 0` is preserved, `z′·w′ = conj (z·w)`: `R.transpose * R = 1`;
* on tangent pairs `u = (X, Y)`, the Levi form `X·Y′ − X′·Y` goes to `−conj` of itself and the
  neutral pair `X·Y′ + X′·Y` to `+conj` of itself: `R.transpose * R = 1`.  The sheet swap and the
  conjugation give these signs, **not** `R`;
* for the named reflection `R₀ = diag(−1, 1, 1, 1)` (which has both properties), the induced
  action on the Plücker vector of a plane is `H ∘ googlyExchange` (with `H` the tree's
  `hodgeStar`), **not** `googlyExchange`: the annihilator step contributes `H`, and
  `∧²R₀` anticommutes with `H`.  `googlyExchange = −∧²R₀ ∘ conj`.  This is stated
  projectively (as parallelism of Plücker vectors) because `(H ∘ googlyExchange)² = −1` on
  vectors: it is an involution on planes, not on vectors.  `H ∘ googlyExchange` exchanges the
  self-dual and anti-self-dual sectors and anticommutes with `H`.  On `Gr(2,4)` the carrier's
  `𝔱` therefore induces `⊥ ∘ (conj ∘ R)`: the tag exchange contributes the Grassmannian
  complement (`GrassmannianSelfDuality`), the reflection `R₀` the sector exchange.
* the annihilator step itself is **derived** (`annihilator_plucker_parallel`): if `c, d` are
  orthogonal to `a, b` under `cdot`, then `c ∧ d` is parallel to `H (a ∧ b)`.  The proof is a
  polynomial identity (each cross term is in the ideal of the four orthogonality relations,
  with explicit integer coefficients), not a hypothesis.

**What is not here, stated as located obligations.**  The identification of the abstract contact
halves `ContactHalf = Spinor2` of `AmbitwistorContactNeutralCone` with the projectivized
tangent components `X ∈ W^⊥ / Z`, `Y ∈ Z^⊥ / W` of a chart is not a definition in the tree, so
no statement here is about the tree's `exchangeHalves`; the tangent-pair signs are stated on the
carrier.  The helicity flip of a field, the identification of `𝔱` with the celestial shadow
transform (the author's hypothesis `hyp:shadow-sheet`), the boundary condition `hyp:boundary`,
the strict single-`PT` form of the googly problem, and the sky-contact intertwiner are not
touched.  The tag swap alone does **not** exchange the Hodge sectors (the induced Plücker action
of a pure tag swap would be `H`-twisted conjugation, which preserves them); the sector exchange is
the work of `R₀`.  Nothing here is Wigner's time reversal.
-/

namespace GppCptCarrierParent

open GppHolographicChain GppGooglyAntiunitaryExchange

/-! ## The carrier and `𝔱` -/

/-- The named `V`/`V*` identification: the plain coordinate pairing. -/
def cdot (z w : Fin 4 → ℂ) : ℂ := ∑ i, z i * w i

theorem cdot_comm (z w : Fin 4 → ℂ) : cdot z w = cdot w z := by
  simp [cdot, mul_comm]

/-- The sum carrier: first slot twistor-type, second slot dual-twistor-type. -/
abbrev Carrier := (Fin 4 → ℂ) × (Fin 4 → ℂ)

/-- A real matrix acting on `ℂ⁴` through its complexification. -/
def realAct (R : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun i => ∑ j, (R i j : ℂ) * v j

/-- Complex conjugation of coordinates. -/
def conjV (v : Fin 4 → ℂ) : Fin 4 → ℂ := fun i => star (v i)

/-- Daniel's sheet exchange on the carrier: tag swap, conjugation, and the real map `R`. -/
def sheetExch (R : Matrix (Fin 4) (Fin 4) ℝ) (x : Carrier) : Carrier :=
  (realAct R (conjV x.2), realAct R (conjV x.1))

theorem conjV_conjV (v : Fin 4 → ℂ) : conjV (conjV v) = v := by
  ext i; simp [conjV]

theorem conjV_add (v w : Fin 4 → ℂ) : conjV (v + w) = conjV v + conjV w := by
  ext i; simp [conjV]

theorem conjV_smul (c : ℂ) (v : Fin 4 → ℂ) : conjV (c • v) = star c • conjV v := by
  ext i; simp [conjV]

theorem realAct_add (R : Matrix (Fin 4) (Fin 4) ℝ) (v w : Fin 4 → ℂ) :
    realAct R (v + w) = realAct R v + realAct R w := by
  ext i; simp [realAct, mul_add, Finset.sum_add_distrib]

theorem realAct_smul (R : Matrix (Fin 4) (Fin 4) ℝ) (c : ℂ) (v : Fin 4 → ℂ) :
    realAct R (c • v) = c • realAct R v := by
  ext i; simp [realAct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

/-- A real matrix commutes with conjugation. -/
theorem realAct_conjV (R : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℂ) :
    realAct R (conjV v) = conjV (realAct R v) := by
  ext i; simp [realAct, conjV, star_sum, star_mul']

theorem realAct_realAct (R S : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℂ) :
    realAct R (realAct S v) = realAct (R * S) v := by
  ext i
  simp only [realAct, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem realAct_one (v : Fin 4 → ℂ) : realAct (1 : Matrix (Fin 4) (Fin 4) ℝ) v = v := by
  ext i
  simp only [realAct]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem sheetExch_add (R : Matrix (Fin 4) (Fin 4) ℝ) (x y : Carrier) :
    sheetExch R (x + y) = sheetExch R x + sheetExch R y := by
  simp [sheetExch, conjV_add, realAct_add]

theorem sheetExch_smul (R : Matrix (Fin 4) (Fin 4) ℝ) (c : ℂ) (x : Carrier) :
    sheetExch R (c • x) = star c • sheetExch R x := by
  simp [sheetExch, conjV_smul, realAct_smul]

/-- `𝔱` is an involution when `R * R = 1`. -/
theorem sheetExch_involutive (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R * R = 1) (x : Carrier) :
    sheetExch R (sheetExch R x) = x := by
  obtain ⟨z, w⟩ := x
  simp [sheetExch, realAct_conjV, conjV_conjV, realAct_realAct, hR, realAct_one]

/-! ## Incidence and the tangent pairings (hypothesis: `R.transpose * R = 1`) -/

theorem cdot_conjV (z w : Fin 4 → ℂ) : cdot (conjV z) (conjV w) = star (cdot z w) := by
  simp [cdot, conjV, star_sum, star_mul']

/-- A real orthogonal map preserves the coordinate pairing. -/
theorem cdot_realAct (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.transpose * R = 1)
    (a b : Fin 4 → ℂ) :
    cdot (realAct R a) (realAct R b) = cdot a b := by
  have h : ∀ j l, ∑ i, R i j * R i l = (1 : Matrix (Fin 4) (Fin 4) ℝ) j l := by
    intro j l
    rw [← hR]; simp [Matrix.mul_apply, Matrix.transpose_apply]
  have h'' : ∀ j l, ∑ i, (R i j : ℂ) * (R i l : ℂ) = if j = l then 1 else 0 := by
    intro j l
    have := congrArg (fun r : ℝ => (r : ℂ)) (h j l)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Matrix.one_apply] at this
    rw [this]; split_ifs <;> simp
  simp only [cdot, realAct, Fin.sum_univ_four]
  have e00 := h'' 0 0; simp [Fin.sum_univ_four] at e00
  have e01 := h'' 0 1; simp [Fin.sum_univ_four] at e01
  have e02 := h'' 0 2; simp [Fin.sum_univ_four] at e02
  have e03 := h'' 0 3; simp [Fin.sum_univ_four] at e03
  have e10 := h'' 1 0; simp [Fin.sum_univ_four] at e10
  have e11 := h'' 1 1; simp [Fin.sum_univ_four] at e11
  have e12 := h'' 1 2; simp [Fin.sum_univ_four] at e12
  have e13 := h'' 1 3; simp [Fin.sum_univ_four] at e13
  have e20 := h'' 2 0; simp [Fin.sum_univ_four] at e20
  have e21 := h'' 2 1; simp [Fin.sum_univ_four] at e21
  have e22 := h'' 2 2; simp [Fin.sum_univ_four] at e22
  have e23 := h'' 2 3; simp [Fin.sum_univ_four] at e23
  have e30 := h'' 3 0; simp [Fin.sum_univ_four] at e30
  have e31 := h'' 3 1; simp [Fin.sum_univ_four] at e31
  have e32 := h'' 3 2; simp [Fin.sum_univ_four] at e32
  have e33 := h'' 3 3; simp [Fin.sum_univ_four] at e33
  linear_combination (a 0) * (b 0) * e00 + (a 0) * (b 1) * e01 + (a 0) * (b 2) * e02 + (a 0) * (b 3) * e03 + (a 1) * (b 0) * e10 + (a 1) * (b 1) * e11 + (a 1) * (b 2) * e12 + (a 1) * (b 3) * e13 + (a 2) * (b 0) * e20 + (a 2) * (b 1) * e21 + (a 2) * (b 2) * e22 + (a 2) * (b 3) * e23 + (a 3) * (b 0) * e30 + (a 3) * (b 1) * e31 + (a 3) * (b 2) * e32 + (a 3) * (b 3) * e33

/-- Incidence is preserved up to conjugation: `z′ · w′ = conj (z · w)`. -/
theorem sheetExch_incidence (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.transpose * R = 1) (x : Carrier) :
    cdot (sheetExch R x).1 (sheetExch R x).2 = star (cdot x.1 x.2) := by
  obtain ⟨z, w⟩ := x
  simp only [sheetExch]
  rw [cdot_realAct R hR, cdot_conjV, cdot_comm]

theorem sheetExch_incident (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.transpose * R = 1) (x : Carrier)
    (hx : cdot x.1 x.2 = 0) :
    cdot (sheetExch R x).1 (sheetExch R x).2 = 0 := by
  rw [sheetExch_incidence R hR, hx]; simp

/-- The Levi form on tangent pairs `u = (X, Y)`: `X·Y′ − X′·Y`. -/
def leviC (u v : Carrier) : ℂ := cdot u.1 v.2 - cdot v.1 u.2

/-- The neutral pairing on tangent pairs: `X·Y′ + X′·Y`. -/
def neutralC (u v : Carrier) : ℂ := cdot u.1 v.2 + cdot v.1 u.2

/-- The Levi form goes to minus its conjugate.  The sign is the tag swap's and the
conjugation's; `R` enters only through `R.transpose * R = 1`. -/
theorem sheetExch_levi (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.transpose * R = 1) (u v : Carrier) :
    leviC (sheetExch R u) (sheetExch R v) = -star (leviC u v) := by
  obtain ⟨X, Y⟩ := u
  obtain ⟨X', Y'⟩ := v
  simp only [leviC, sheetExch, cdot_realAct R hR, star_sub, cdot_conjV]
  rw [cdot_comm Y X', cdot_comm Y' X]
  ring

/-- The neutral pairing goes to its conjugate. -/
theorem sheetExch_neutral (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.transpose * R = 1) (u v : Carrier) :
    neutralC (sheetExch R u) (sheetExch R v) = star (neutralC u v) := by
  obtain ⟨X, Y⟩ := u
  obtain ⟨X', Y'⟩ := v
  simp only [neutralC, sheetExch, cdot_realAct R hR, star_add, cdot_conjV]
  rw [cdot_comm Y X', cdot_comm Y' X]
  ring

/-! ## The named reflection `R₀ = diag(−1, 1, 1, 1)` -/

/-- The named coordinate reflection of the first coordinate. -/
def refl0 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

theorem refl0_orth : refl0.transpose * refl0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [refl0, Matrix.mul_apply, Matrix.diagonal]

theorem refl0_sq : refl0 * refl0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [refl0, Matrix.mul_apply, Matrix.diagonal]

theorem realAct_refl0 (v : Fin 4 → ℂ) :
    realAct refl0 v = ![-(v 0), v 1, v 2, v 3] := by
  ext i; fin_cases i <;>
    simp [realAct, refl0, Fin.sum_univ_four, Matrix.diagonal]

/-! ## The induced action on Plücker vectors -/

/-- The Plücker vector of the reflected conjugate of a plane is `−googlyExchange` of its
Plücker vector: `googlyExchange = −∧²R₀ ∘ conj`. -/
theorem pluckerVector_refl0_conj (c d : Fin 4 → ℂ) :
    pluckerVector (realAct refl0 (conjV c)) (realAct refl0 (conjV d)) =
      -googlyExchange (pluckerVector c d) := by
  ext i
  fin_cases i <;>
    simp [pluckerVector, plucker, googlyExchange, realAct_refl0, conjV] <;> ring


/-! ## The annihilator step, derived -/


theorem cross_01 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 0 * hodgeStar.mulVec (pluckerVector a b) 1 =
      pluckerVector c d 1 * hodgeStar.mulVec (pluckerVector a b) 0 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (1) * (b 3)*(d 0) * h1 + (-1) * (b 3)*(c 0) * h2 + (-1) * (a 3)*(d 0) * h3 + (1) * (a 3)*(c 0) * h4

theorem cross_02 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 0 * hodgeStar.mulVec (pluckerVector a b) 2 =
      pluckerVector c d 2 * hodgeStar.mulVec (pluckerVector a b) 0 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (-1) * (b 2)*(d 0) * h1 + (1) * (b 2)*(c 0) * h2 + (1) * (a 2)*(d 0) * h3 + (-1) * (a 2)*(c 0) * h4

theorem cross_03 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 0 * hodgeStar.mulVec (pluckerVector a b) 3 =
      pluckerVector c d 3 * hodgeStar.mulVec (pluckerVector a b) 0 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (1) * (b 3)*(d 1) * h1 + (-1) * (b 3)*(c 1) * h2 + (-1) * (a 3)*(d 1) * h3 + (1) * (a 3)*(c 1) * h4

theorem cross_04 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 0 * hodgeStar.mulVec (pluckerVector a b) 4 =
      pluckerVector c d 4 * hodgeStar.mulVec (pluckerVector a b) 0 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (-1) * (b 2)*(d 1) * h1 + (1) * (b 2)*(c 1) * h2 + (1) * (a 2)*(d 1) * h3 + (-1) * (a 2)*(c 1) * h4

theorem cross_05 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 0 * hodgeStar.mulVec (pluckerVector a b) 5 =
      pluckerVector c d 5 * hodgeStar.mulVec (pluckerVector a b) 0 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (-1) * (b 2)*(d 2) * h1 + (-1) * (b 3)*(d 3) * h1 + (1) * (b 2)*(c 2) * h2 + (1) * (b 3)*(c 3) * h2 + (-1) * (a 0)*(d 0) * h3 + (-1) * (a 1)*(d 1) * h3 + (1) * (a 0)*(c 0) * h4 + (1) * (a 1)*(c 1) * h4

theorem cross_12 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 1 * hodgeStar.mulVec (pluckerVector a b) 2 =
      pluckerVector c d 2 * hodgeStar.mulVec (pluckerVector a b) 1 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (1) * (b 1)*(d 0) * h1 + (-1) * (b 1)*(c 0) * h2 + (-1) * (a 1)*(d 0) * h3 + (1) * (a 1)*(c 0) * h4

theorem cross_13 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 1 * hodgeStar.mulVec (pluckerVector a b) 3 =
      pluckerVector c d 3 * hodgeStar.mulVec (pluckerVector a b) 1 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (1) * (b 3)*(d 2) * h1 + (-1) * (b 3)*(c 2) * h2 + (-1) * (a 3)*(d 2) * h3 + (1) * (a 3)*(c 2) * h4

theorem cross_14 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 1 * hodgeStar.mulVec (pluckerVector a b) 4 =
      pluckerVector c d 4 * hodgeStar.mulVec (pluckerVector a b) 1 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (1) * (b 1)*(d 1) * h1 + (1) * (b 3)*(d 3) * h1 + (-1) * (b 1)*(c 1) * h2 + (-1) * (b 3)*(c 3) * h2 + (1) * (a 0)*(d 0) * h3 + (1) * (a 2)*(d 2) * h3 + (-1) * (a 0)*(c 0) * h4 + (-1) * (a 2)*(c 2) * h4

theorem cross_15 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 1 * hodgeStar.mulVec (pluckerVector a b) 5 =
      pluckerVector c d 5 * hodgeStar.mulVec (pluckerVector a b) 1 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (1) * (b 1)*(d 2) * h1 + (-1) * (b 1)*(c 2) * h2 + (-1) * (a 1)*(d 2) * h3 + (1) * (a 1)*(c 2) * h4

theorem cross_23 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 2 * hodgeStar.mulVec (pluckerVector a b) 3 =
      pluckerVector c d 3 * hodgeStar.mulVec (pluckerVector a b) 2 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (1) * (b 0)*(d 0) * h1 + (1) * (b 3)*(d 3) * h1 + (-1) * (b 0)*(c 0) * h2 + (-1) * (b 3)*(c 3) * h2 + (1) * (a 1)*(d 1) * h3 + (1) * (a 2)*(d 2) * h3 + (-1) * (a 1)*(c 1) * h4 + (-1) * (a 2)*(c 2) * h4

theorem cross_24 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 2 * hodgeStar.mulVec (pluckerVector a b) 4 =
      pluckerVector c d 4 * hodgeStar.mulVec (pluckerVector a b) 2 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (-1) * (b 2)*(d 3) * h1 + (1) * (b 2)*(c 3) * h2 + (1) * (a 2)*(d 3) * h3 + (-1) * (a 2)*(c 3) * h4

theorem cross_25 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 2 * hodgeStar.mulVec (pluckerVector a b) 5 =
      pluckerVector c d 5 * hodgeStar.mulVec (pluckerVector a b) 2 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (1) * (b 1)*(d 3) * h1 + (-1) * (b 1)*(c 3) * h2 + (-1) * (a 1)*(d 3) * h3 + (1) * (a 1)*(c 3) * h4

theorem cross_34 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 3 * hodgeStar.mulVec (pluckerVector a b) 4 =
      pluckerVector c d 4 * hodgeStar.mulVec (pluckerVector a b) 3 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (-1) * (b 0)*(d 1) * h1 + (1) * (b 0)*(c 1) * h2 + (1) * (a 0)*(d 1) * h3 + (-1) * (a 0)*(c 1) * h4

theorem cross_35 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 3 * hodgeStar.mulVec (pluckerVector a b) 5 =
      pluckerVector c d 5 * hodgeStar.mulVec (pluckerVector a b) 3 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (-1) * (b 0)*(d 2) * h1 + (1) * (b 0)*(c 2) * h2 + (1) * (a 0)*(d 2) * h3 + (-1) * (a 0)*(c 2) * h4

theorem cross_45 (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    pluckerVector c d 4 * hodgeStar.mulVec (pluckerVector a b) 5 =
      pluckerVector c d 5 * hodgeStar.mulVec (pluckerVector a b) 4 := by
  simp only [Fin.sum_univ_four] at h1 h2 h3 h4
  simp (config := { decide := true }) [pluckerVector, plucker, hodgeStar, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  linear_combination (-1) * (b 0)*(d 3) * h1 + (1) * (b 0)*(c 3) * h2 + (1) * (a 0)*(d 3) * h3 + (-1) * (a 0)*(c 3) * h4

theorem annihilator_plucker_parallel (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    ∀ i j : Fin 6, pluckerVector c d i * hodgeStar.mulVec (pluckerVector a b) j =
      pluckerVector c d j * hodgeStar.mulVec (pluckerVector a b) i := by
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact cross_01 a b c d h1 h2 h3 h4
  · exact cross_02 a b c d h1 h2 h3 h4
  · exact cross_03 a b c d h1 h2 h3 h4
  · exact cross_04 a b c d h1 h2 h3 h4
  · exact cross_05 a b c d h1 h2 h3 h4
  · exact (cross_01 a b c d h1 h2 h3 h4).symm
  · rfl
  · exact cross_12 a b c d h1 h2 h3 h4
  · exact cross_13 a b c d h1 h2 h3 h4
  · exact cross_14 a b c d h1 h2 h3 h4
  · exact cross_15 a b c d h1 h2 h3 h4
  · exact (cross_02 a b c d h1 h2 h3 h4).symm
  · exact (cross_12 a b c d h1 h2 h3 h4).symm
  · rfl
  · exact cross_23 a b c d h1 h2 h3 h4
  · exact cross_24 a b c d h1 h2 h3 h4
  · exact cross_25 a b c d h1 h2 h3 h4
  · exact (cross_03 a b c d h1 h2 h3 h4).symm
  · exact (cross_13 a b c d h1 h2 h3 h4).symm
  · exact (cross_23 a b c d h1 h2 h3 h4).symm
  · rfl
  · exact cross_34 a b c d h1 h2 h3 h4
  · exact cross_35 a b c d h1 h2 h3 h4
  · exact (cross_04 a b c d h1 h2 h3 h4).symm
  · exact (cross_14 a b c d h1 h2 h3 h4).symm
  · exact (cross_24 a b c d h1 h2 h3 h4).symm
  · exact (cross_34 a b c d h1 h2 h3 h4).symm
  · rfl
  · exact cross_45 a b c d h1 h2 h3 h4
  · exact (cross_05 a b c d h1 h2 h3 h4).symm
  · exact (cross_15 a b c d h1 h2 h3 h4).symm
  · exact (cross_25 a b c d h1 h2 h3 h4).symm
  · exact (cross_35 a b c d h1 h2 h3 h4).symm
  · exact (cross_45 a b c d h1 h2 h3 h4).symm
  · rfl

/-- `H ∘ googlyExchange` on Plücker vectors: the action induced by `𝔱` on planes. -/
noncomputable def inducedPlucker (v : Fin 6 → ℂ) : Fin 6 → ℂ :=
  hodgeStar.mulVec (googlyExchange v)

theorem googlyExchange_hodge (v : Fin 6 → ℂ) :
    googlyExchange (hodgeStar.mulVec v) = -hodgeStar.mulVec (googlyExchange v) := by
  have := hodgeStar_googlyExchange_anticommute v
  rw [this]; ext i; simp

theorem hodgeStar_hodgeStar (w : Fin 6 → ℂ) : hodgeStar.mulVec (hodgeStar.mulVec w) = w := by
  rw [Matrix.mulVec_mulVec, hodgeStar_sq, Matrix.one_mulVec]

/-- `(H ∘ googlyExchange)² = −1` on vectors: an involution on planes, not on vectors. -/
theorem inducedPlucker_sq (v : Fin 6 → ℂ) : inducedPlucker (inducedPlucker v) = -v := by
  unfold inducedPlucker
  rw [googlyExchange_hodge (googlyExchange v), googlyExchange_involutive v, Matrix.mulVec_neg,
    hodgeStar_hodgeStar]

/-- `H ∘ googlyExchange` anticommutes with `H`. -/
theorem inducedPlucker_anticommute (v : Fin 6 → ℂ) :
    hodgeStar.mulVec (inducedPlucker v) = -inducedPlucker (hodgeStar.mulVec v) := by
  unfold inducedPlucker
  rw [hodgeStar_hodgeStar, googlyExchange_hodge v, Matrix.mulVec_neg, hodgeStar_hodgeStar]
  ext i; simp

/-- Self-dual Plücker vectors go to anti-self-dual ones. -/
theorem inducedPlucker_selfDual {v : Fin 6 → ℂ} (hv : hodgeStar.mulVec v = v) :
    hodgeStar.mulVec (inducedPlucker v) = (-1 : ℂ) • inducedPlucker v := by
  rw [inducedPlucker_anticommute, hv]; ext i; simp

/-- Anti-self-dual Plücker vectors go to self-dual ones. -/
theorem inducedPlucker_antiSelfDual {v : Fin 6 → ℂ} (hv : hodgeStar.mulVec v = (-1 : ℂ) • v) :
    hodgeStar.mulVec (inducedPlucker v) = inducedPlucker v := by
  rw [inducedPlucker_anticommute, hv]
  unfold inducedPlucker
  rw [googlyExchange_smul, Matrix.mulVec_smul]
  ext i; simp

/-- Parallelism of two vectors (equality in projective space, nonzero or not). -/
def Parallel (p q : Fin 6 → ℂ) : Prop := ∀ i j, p i * q j = p j * q i

/-- The sign pattern of `googlyExchange`. -/
def sgn : Fin 6 → ℂ := ![1, 1, 1, -1, -1, -1]

theorem googlyExchange_apply (v : Fin 6 → ℂ) (i : Fin 6) :
    googlyExchange v i = sgn i * star (v i) := by
  fin_cases i <;> simp [googlyExchange, sgn]

/-- `googlyExchange` preserves parallelism (conjugation and a sign pattern). -/
theorem parallel_googlyExchange {u v : Fin 6 → ℂ} (h : Parallel u v) :
    Parallel (googlyExchange u) (googlyExchange v) := by
  intro i j
  have h1 := congrArg star (h i j)
  rw [star_mul', star_mul'] at h1
  rw [googlyExchange_apply, googlyExchange_apply, googlyExchange_apply, googlyExchange_apply]
  calc sgn i * star (u i) * (sgn j * star (v j))
      = sgn i * sgn j * (star (v j) * star (u i)) := by ring
    _ = sgn i * sgn j * (star (v i) * star (u j)) := by linear_combination (sgn i * sgn j) * h1
    _ = sgn j * star (u j) * (sgn i * star (v i)) := by ring

/-- **The induced action on a plane.**  Let `c, d` be orthogonal to `a, b` under the named
pairing (so they lie in the annihilator of the plane `a ∧ b`).  The plane `R₀ c̄ ∧ R₀ d̄`
obtained by sheet exchange has Plücker vector parallel to `H (googlyExchange (a ∧ b))`: `𝔱`
induces `⊥ ∘ (conj ∘ R)` on `Gr(2,4)`, not `googlyExchange`. -/
theorem sheetExch_plane_plucker (a b c d : Fin 4 → ℂ)
    (h1 : ∑ i, c i * a i = 0) (h2 : ∑ i, d i * a i = 0)
    (h3 : ∑ i, c i * b i = 0) (h4 : ∑ i, d i * b i = 0) :
    Parallel (pluckerVector (realAct refl0 (conjV c)) (realAct refl0 (conjV d)))
      (inducedPlucker (pluckerVector a b)) := by
  have par : Parallel (pluckerVector c d) (hodgeStar.mulVec (pluckerVector a b)) :=
    annihilator_plucker_parallel a b c d h1 h2 h3 h4
  have hcomm : inducedPlucker (pluckerVector a b) =
      -googlyExchange (hodgeStar.mulVec (pluckerVector a b)) := by
    unfold inducedPlucker; rw [googlyExchange_hodge]; ext i; simp
  rw [pluckerVector_refl0_conj, hcomm]
  intro i j
  simp only [Pi.neg_apply, neg_mul_neg]
  exact parallel_googlyExchange par i j

/-! ## Assembly -/

/-- **The sheet exchange on the complexified tagged incidence carrier**, with the named
reflection `R₀`.  Every conclusion is stated under the hypothesis it uses. -/
theorem cpt_carrier_parent :
    -- antilinear, involutive (R₀ * R₀ = 1)
    (∀ (c : ℂ) (x y : Carrier), sheetExch refl0 (c • x + y) =
        star c • sheetExch refl0 x + sheetExch refl0 y) ∧
    (∀ x : Carrier, sheetExch refl0 (sheetExch refl0 x) = x) ∧
    -- incidence preserved (R₀ᵀ * R₀ = 1)
    (∀ x : Carrier, cdot (sheetExch refl0 x).1 (sheetExch refl0 x).2 = star (cdot x.1 x.2)) ∧
    -- the pairing signs
    (∀ u v : Carrier, leviC (sheetExch refl0 u) (sheetExch refl0 v) = -star (leviC u v)) ∧
    (∀ u v : Carrier, neutralC (sheetExch refl0 u) (sheetExch refl0 v) = star (neutralC u v)) ∧
    -- induced action on planes is H ∘ googlyExchange (projectively), not googlyExchange
    (∀ a b c d : Fin 4 → ℂ, ∑ i, c i * a i = 0 → ∑ i, d i * a i = 0 →
        ∑ i, c i * b i = 0 → ∑ i, d i * b i = 0 →
        Parallel (pluckerVector (realAct refl0 (conjV c)) (realAct refl0 (conjV d)))
          (inducedPlucker (pluckerVector a b))) ∧
    -- and that induced action exchanges the Hodge sectors and squares to −1 on vectors
    (∀ v : Fin 6 → ℂ, hodgeStar.mulVec v = v →
        hodgeStar.mulVec (inducedPlucker v) = (-1 : ℂ) • inducedPlucker v) ∧
    (∀ v : Fin 6 → ℂ, hodgeStar.mulVec v = (-1 : ℂ) • v →
        hodgeStar.mulVec (inducedPlucker v) = inducedPlucker v) ∧
    (∀ v : Fin 6 → ℂ, inducedPlucker (inducedPlucker v) = -v) := by
  refine ⟨?_, sheetExch_involutive refl0 refl0_sq, sheetExch_incidence refl0 refl0_orth,
    sheetExch_levi refl0 refl0_orth, sheetExch_neutral refl0 refl0_orth,
    fun a b c d h1 h2 h3 h4 => sheetExch_plane_plucker a b c d h1 h2 h3 h4,
    fun v hv => inducedPlucker_selfDual hv, fun v hv => inducedPlucker_antiSelfDual hv,
    inducedPlucker_sq⟩
  intro c x y
  rw [sheetExch_add, sheetExch_smul]

end GppCptCarrierParent

#print axioms GppCptCarrierParent.annihilator_plucker_parallel
#print axioms GppCptCarrierParent.sheetExch_involutive
#print axioms GppCptCarrierParent.sheetExch_incidence
#print axioms GppCptCarrierParent.sheetExch_levi
#print axioms GppCptCarrierParent.sheetExch_neutral
#print axioms GppCptCarrierParent.sheetExch_plane_plucker
#print axioms GppCptCarrierParent.inducedPlucker_sq
#print axioms GppCptCarrierParent.cpt_carrier_parent
