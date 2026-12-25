import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Twistor incidence and Čech machinery: Penrose, Ward, ASD/SD cohomology

Stub-campaign module (2026-12-24) for four `open_…` stubs in
`TwistorGoogly.lean`:

* `open_penrose_correspondence`;
* `open_penrose_ward_transform`;
* `open_asd_cohomology`;
* `open_sd_cohomology`.

Classification: **(a) machinery Mathlib is missing, write it ourselves**, for
all four.  The Penrose correspondence, the Penrose–Ward transform and the
ASD/SD cohomology identifications are classical theorems (Penrose 1967;
Ward 1977; Atiyah–Hitchin–Singer / Eastwood–Penrose–Wells), but Mathlib has
no twistor space, no holomorphic vector bundles on it, and no sheaf
cohomology of `ℙ³` with the `O(-4)` identification — so the statements
cannot even be typed yet.  This module builds the first layer of that
machinery from scratch and proves its core algebra:

1. **Incidence.**  Complexified spacetime points are `2×2` complex matrices
   `X` (the Hermitian slice is Minkowski space, cf.
   `GppHolographicChain.minkowskiMatrix`); a twistor is a pair `(ω, π)` of
   2-spinors; incidence is `ω = X π`.  The algebraic heart of the Penrose
   correspondence is proved: two spacetime points are null-separated
   (`det (X - Y) = 0`) iff their twistor lines share an incident twistor
   with `π ≠ 0` (`penrose_incidence_iff_det_eq_zero`).  The twistor line of
   `X` is the image of the injective map `π ↦ (Xπ, π)`, and incidence is
   invariant under the projective scaling `(ω, π) ↦ (cω, cπ)`.

2. **Čech cocycles (Ward).**  Transition functions for a bundle over a cover
   are multiplicative 1-cocycles.  Coboundaries are cocycles, gauge
   transformation preserves the cocycle condition and triviality on a subset
   (the Ward condition "trivial on every twistor line" is therefore
   gauge-invariant), and `g i i = 1`, `g i j * g j i = 1` are derived, not
   assumed.

3. **Additive Čech cohomology (ASD/SD).**  `H¹` for an abelian sheaf is
   additive cocycles modulo coboundaries.  That quotient is constructed
   here as an actual `Quotient` of the cocycle type by the coboundary
   equivalence relation (proved to be an equivalence), and the class of a
   cocycle is the zero class iff the cocycle is a coboundary.  Homogeneity
   of degree `k` under twistor scaling — the `O(k)` weight, with `k = -4`
   the ASD/SD Maxwell weight — is defined and shown to add under products
   and negate under duality, which is the weight bookkeeping distinguishing
   the ASD (`ℙ𝕋`, `O(-4)`) and SD (dual `ℙ𝕋*`, `O(-4)`) identifications.

What remains open, exactly: the analytic/geometric layer above this algebra
— twistor space as a complex manifold, holomorphic bundles and their
restriction to lines, sheaf cohomology of `ℙ³`, and the resulting
identifications with ASD/SD fields and ASD Yang–Mills.  The four stubs stay
until that layer exists; they now have typed algebraic foundations under
them instead of nothing.
-/

namespace GppTwistorIncidence

open scoped Matrix

/-! ## 1. Incidence: the algebraic Penrose correspondence -/

/-- A (complexified) spacetime point: a `2×2` complex matrix.  The Hermitian
slice is Minkowski space via `det X = t² - x² - y² - z²`. -/
abbrev SpacetimePoint := Matrix (Fin 2) (Fin 2) ℂ

/-- A twistor: a pair `(ω, π)` of 2-spinors. -/
abbrev Twistor := (Fin 2 → ℂ) × (Fin 2 → ℂ)

/-- **Incidence relation** `ω = X π`: the twistor `Z = (ω, π)` lies on the
twistor line of the spacetime point `X`. -/
def Incident (X : SpacetimePoint) (Z : Twistor) : Prop :=
  Z.1 = X *ᵥ Z.2

/-- The twistor line of `X`, parametrized by `π`: `π ↦ (Xπ, π)`. -/
def twistorLine (X : SpacetimePoint) (π : Fin 2 → ℂ) : Twistor :=
  (X *ᵥ π, π)

/-- Every point of the twistor line is incident to `X`, by construction. -/
theorem incident_twistorLine (X : SpacetimePoint) (π : Fin 2 → ℂ) :
    Incident X (twistorLine X π) := rfl

/-- Conversely every incident twistor is on the twistor line, with
parameter `π = Z.2`: incidence *is* membership in the line. -/
theorem eq_twistorLine_of_incident {X : SpacetimePoint} {Z : Twistor}
    (h : Incident X Z) : Z = twistorLine X Z.2 := by
  obtain ⟨ω, π⟩ := Z
  simp only [Incident] at h
  simp [twistorLine, h]

/-- The parametrization `π ↦ (Xπ, π)` is injective: the twistor line is a
genuine copy of the `π`-plane, so its projectivization is a `ℙ¹`. -/
theorem twistorLine_injective (X : SpacetimePoint) :
    Function.Injective (twistorLine X) := by
  intro π₁ π₂ h
  exact congrArg Prod.snd h

/-- Incidence is invariant under projective scaling of the twistor:
`(ω, π)` incident to `X` implies `(cω, cπ)` incident to `X` for any
`c : ℂ`.  This is why incidence descends to projective twistor space. -/
theorem incident_smul {X : SpacetimePoint} {Z : Twistor}
    (h : Incident X Z) (c : ℂ) :
    Incident X (c • Z.1, c • Z.2) := by
  simp only [Incident] at h ⊢
  rw [h, Matrix.mulVec_smul]

/-- For `c ≠ 0` the scaling invariance is an iff: incidence is a property
of the projective class `[Z]`, not of the representative. -/
theorem incident_smul_iff {X : SpacetimePoint} {Z : Twistor}
    {c : ℂ} (hc : c ≠ 0) :
    Incident X (c • Z.1, c • Z.2) ↔ Incident X Z := by
  constructor
  · intro h
    have := incident_smul h c⁻¹
    simpa [smul_smul, inv_mul_cancel₀ hc] using this
  · intro h
    exact incident_smul h c

/-- If one twistor with `π ≠ 0` is incident to both `X` and `Y`, then
`(X - Y) π = 0`: the difference of the two points annihilates `π`. -/
theorem sub_mulVec_eq_zero_of_incident {X Y : SpacetimePoint} {Z : Twistor}
    (hX : Incident X Z) (hY : Incident Y Z) :
    (X - Y) *ᵥ Z.2 = 0 := by
  simp only [Incident] at hX hY
  rw [Matrix.sub_mulVec, ← hX, ← hY, sub_self]

/-- **Algebraic Penrose correspondence.**  Two complexified spacetime
points are null-separated, `det (X - Y) = 0`, iff their twistor lines
intersect in a twistor with `π ≠ 0` (the `π ≠ 0` condition excludes the
degenerate twistor at infinity common to all lines in the compactification).

This is the incidence-algebra core of `open_penrose_correspondence`: null
separation in spacetime is intersection of lines in twistor space.  The
remaining content of the full correspondence is the complex geometry of
the space of lines, which is the machinery still to build. -/
theorem penrose_incidence_iff_det_eq_zero (X Y : SpacetimePoint) :
    (∃ Z : Twistor, Z.2 ≠ 0 ∧ Incident X Z ∧ Incident Y Z) ↔
      (X - Y).det = 0 := by
  constructor
  · rintro ⟨Z, hπ, hX, hY⟩
    exact Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨Z.2, hπ, sub_mulVec_eq_zero_of_incident hX hY⟩
  · intro hdet
    obtain ⟨π, hπ, hπ0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨(X *ᵥ π, π), hπ, rfl, ?_⟩
    simp only [Incident]
    have hsub : (X - Y) *ᵥ π = 0 := hπ0
    rw [Matrix.sub_mulVec] at hsub
    exact eq_of_sub_eq_zero hsub

/-- A spacetime point is null (lightlike from the origin) iff its twistor
line meets the line of the origin in a `π ≠ 0` twistor: the `Y = 0` case,
i.e. `det X = 0` is the null cone, seen twistorially. -/
theorem null_iff_lines_meet (X : SpacetimePoint) :
    (∃ Z : Twistor, Z.2 ≠ 0 ∧ Incident X Z ∧ Incident 0 Z) ↔ X.det = 0 := by
  simpa using penrose_incidence_iff_det_eq_zero X 0

/-! ## Dual incidence and the googly swap -/

/-- Dual incidence: a dual twistor `(π̃, ω̃)` is incident to `X` when
`ω̃ = Xᵀ π̃` (transpose, the complex-bilinear dual; on the Hermitian slice
this is the SD side of the correspondence). -/
def DualIncident (X : SpacetimePoint) (W : Twistor) : Prop :=
  W.2 = Xᵀ *ᵥ W.1

/-- The googly swap `(ω, π) ↦ (π, ω)` exchanges incidence with dual
incidence at the transposed point: `Z` incident to `Xᵀ` iff `swap Z`
dual-incident to `X`.  The swap is an involution on twistors; what the open
googly problem asks is whether it is induced by a geometric transform of
the underlying ASD/SD geometries — the algebra here only records the swap
itself. -/
theorem dualIncident_swap_iff (X : SpacetimePoint) (Z : Twistor) :
    DualIncident X (Z.2, Z.1) ↔ Incident Xᵀ Z := by
  simp [DualIncident, Incident]

theorem swap_swap (Z : Twistor) : (Z.2, Z.1).2 = Z.1 ∧ (Z.2, Z.1).1 = Z.2 :=
  ⟨rfl, rfl⟩

/-! ## 2. Multiplicative Čech cocycles: Ward transition functions -/

section Ward

variable {α ι G : Type*} [Group G] (U : ι → Set α)

/-- Transition functions `g i j : α → G` over the cover `U` form a
(multiplicative) Čech 1-cocycle: `g i j x * g j k x = g i k x` on triple
overlaps.  This is the data of a (holomorphic) principal bundle; in the
Penrose–Ward transform, of a bundle on twistor space trivial on lines. -/
def IsCocycle (g : ι → ι → α → G) : Prop :=
  ∀ i j k : ι, ∀ x : α, x ∈ U i → x ∈ U j → x ∈ U k →
    g i j x * g j k x = g i k x

/-- The identity transition functions are a cocycle (the trivial bundle). -/
theorem isCocycle_one : IsCocycle (G := G) U (fun _ _ _ => (1 : G)) := by
  intro i j k x _ _ _
  simp

/-- A coboundary `g i j x = h i x * (h j x)⁻¹` (change of local frames) is
a cocycle.  Bundles with coboundary transition functions are trivial. -/
theorem isCocycle_coboundary (h : ι → α → G) :
    IsCocycle U (fun i j x => h i x * (h j x)⁻¹) := by
  intro i j k x _ _ _
  group

/-- Diagonal transition functions are trivial: `g i i x = 1` on `U i`,
derived from the cocycle condition, not assumed. -/
theorem cocycle_self {g : ι → ι → α → G} (hg : IsCocycle U g)
    (i : ι) {x : α} (hx : x ∈ U i) : g i i x = 1 := by
  have h := hg i i i x hx hx hx
  apply mul_left_cancel (a := g i i x)
  rw [h, mul_one]

/-- Transition functions invert across an overlap: `g i j x * g j i x = 1`. -/
theorem cocycle_mul_inv {g : ι → ι → α → G} (hg : IsCocycle U g)
    (i j : ι) {x : α} (hi : x ∈ U i) (hj : x ∈ U j) :
    g i j x * g j i x = 1 := by
  have h := hg i j i x hi hj hi
  rwa [cocycle_self U hg i hi] at h

/-- Gauge transformation of transition functions by local frames `a`:
`g' i j x = a i x * g i j x * (a j x)⁻¹`. -/
def gaugeTransform (a : ι → α → G) (g : ι → ι → α → G) : ι → ι → α → G :=
  fun i j x => a i x * g i j x * (a j x)⁻¹

/-- Gauge transformation preserves the cocycle condition: isomorphic
bundles have cocycle transition functions in every frame. -/
theorem isCocycle_gaugeTransform {g : ι → ι → α → G} (hg : IsCocycle U g)
    (a : ι → α → G) : IsCocycle U (gaugeTransform a g) := by
  intro i j k x hi hj hk
  simp only [gaugeTransform]
  rw [← hg i j k x hi hj hk]
  group

/-- `g` is trivial on the subset `s` if it is a coboundary there: there are
local frames `h` with `g i j x = h i x * (h j x)⁻¹` for `x ∈ s`.  For the
Penrose–Ward transform `s` ranges over twistor lines: the bundle must be
trivial on every line. -/
def TrivialOn (g : ι → ι → α → G) (s : Set α) : Prop :=
  ∃ h : ι → α → G, ∀ i j : ι, ∀ x : α, x ∈ s → x ∈ U i → x ∈ U j →
    g i j x = h i x * (h j x)⁻¹

/-- **The Ward condition is gauge-invariant**: if `g` is trivial on `s`,
so is every gauge transform of `g`.  "Trivial on every twistor line" is a
property of the bundle, not of the chosen frames — the first thing the
Penrose–Ward statement needs. -/
theorem trivialOn_gaugeTransform {g : ι → ι → α → G} {s : Set α}
    (hg : TrivialOn U g s) (a : ι → α → G) :
    TrivialOn U (gaugeTransform a g) s := by
  obtain ⟨h, hh⟩ := hg
  refine ⟨fun i x => a i x * h i x, ?_⟩
  intro i j x hx hi hj
  simp only [gaugeTransform]
  rw [hh i j x hx hi hj]
  group

/-- A coboundary is trivial on the whole space. -/
theorem trivialOn_coboundary (h : ι → α → G) :
    TrivialOn U (fun i j x => h i x * (h j x)⁻¹) Set.univ :=
  ⟨h, fun _ _ _ _ _ _ => rfl⟩

/-- **Penrose–Ward data, as a precise proposition** about a cover `U` of a
candidate twistor space `α`, transition functions `g`, and a family of
candidate twistor lines `line : β → Set α`: `g` is a cocycle trivial on
every line.  The open stub is the theorem that such data correspond
bijectively to ASD Yang–Mills fields; that correspondence needs the
complex geometry of `α = ℙ𝕋` and is not claimed here.  What is proved
above is that the data type is well-formed and gauge-invariant. -/
def PenroseWardData {β : Type*} (line : β → Set α) (g : ι → ι → α → G) :
    Prop :=
  IsCocycle U g ∧ ∀ b : β, TrivialOn U g (line b)

theorem penroseWardData_gaugeTransform {β : Type*} {line : β → Set α}
    {g : ι → ι → α → G} (hg : PenroseWardData U line g) (a : ι → α → G) :
    PenroseWardData U line (gaugeTransform a g) :=
  ⟨isCocycle_gaugeTransform U hg.1 a,
    fun b => trivialOn_gaugeTransform U (hg.2 b) a⟩

end Ward

/-! ## 3. Additive Čech cohomology: the ASD/SD `H¹` quotient -/

section Cohomology

variable {α ι : Type*} (U : ι → Set α)

/-- Additive Čech 1-cocycle with values in `ℂ`: `f i j x + f j k x = f i k x`
on triple overlaps.  For `α = ℙ𝕋` and homogeneity degree `-4` (below) these
represent ASD Maxwell fields; for the dual space, SD fields. -/
def IsAddCocycle (f : ι → ι → α → ℂ) : Prop :=
  ∀ i j k : ι, ∀ x : α, x ∈ U i → x ∈ U j → x ∈ U k →
    f i j x + f j k x = f i k x

/-- The zero cocycle. -/
theorem isAddCocycle_zero : IsAddCocycle U (fun _ _ _ => 0) := by
  intro i j k x _ _ _
  simp

/-- An additive coboundary `f i j x = h i x - h j x` is a cocycle. -/
theorem isAddCocycle_coboundary (h : ι → α → ℂ) :
    IsAddCocycle U (fun i j x => h i x - h j x) := by
  intro i j k x _ _ _
  ring

/-- Diagonal values of an additive cocycle vanish on the diagonal chart. -/
theorem addCocycle_self {f : ι → ι → α → ℂ} (hf : IsAddCocycle U f)
    (i : ι) {x : α} (hx : x ∈ U i) : f i i x = 0 := by
  have h := hf i i i x hx hx hx
  linear_combination h

/-- Additive cocycles are antisymmetric across overlaps:
`f j i x = - f i j x`. -/
theorem addCocycle_antisymm {f : ι → ι → α → ℂ} (hf : IsAddCocycle U f)
    (i j : ι) {x : α} (hi : x ∈ U i) (hj : x ∈ U j) :
    f j i x = - f i j x := by
  have h := hf i j i x hi hj hi
  rw [addCocycle_self U hf i hi] at h
  linear_combination h

/-- The type of additive Čech 1-cocycles over the cover `U`. -/
def AddCocycle : Type _ :=
  { f : ι → ι → α → ℂ // IsAddCocycle U f }

/-- Two cocycles are cohomologous if they differ by a coboundary. -/
def Cohomologous (f g : AddCocycle U) : Prop :=
  ∃ h : ι → α → ℂ, ∀ i j : ι, ∀ x : α, x ∈ U i → x ∈ U j →
    f.1 i j x - g.1 i j x = h i x - h j x

theorem cohomologous_refl (f : AddCocycle U) : Cohomologous U f f :=
  ⟨fun _ _ => 0, fun _ _ _ _ _ => by simp⟩

theorem cohomologous_symm {f g : AddCocycle U}
    (h : Cohomologous U f g) : Cohomologous U g f := by
  obtain ⟨h, hh⟩ := h
  exact ⟨fun i x => - h i x, fun i j x hi hj => by
    linear_combination -(hh i j x hi hj)⟩

theorem cohomologous_trans {f g k : AddCocycle U}
    (h₁ : Cohomologous U f g) (h₂ : Cohomologous U g k) :
    Cohomologous U f k := by
  obtain ⟨h, hh⟩ := h₁
  obtain ⟨h', hh'⟩ := h₂
  exact ⟨fun i x => h i x + h' i x, fun i j x hi hj => by
    have e1 := hh i j x hi hj
    have e2 := hh' i j x hi hj
    linear_combination e1 + e2⟩

/-- The coboundary equivalence relation on cocycles, as a `Setoid`. -/
def cechSetoid : Setoid (AddCocycle U) where
  r := Cohomologous U
  iseqv := ⟨cohomologous_refl U, cohomologous_symm U,
    fun h₁ h₂ => cohomologous_trans U h₁ h₂⟩

/-- **Čech `H¹` of the cover**, as the quotient of cocycles by
coboundaries.  For `U` a cover of twistor space by Stein opens and
degree-`-4` homogeneous cocycles this is the group the ASD cohomology
identification is about; the identification itself needs sheaf theory on
`ℙ³`, still to build. -/
def CechH1 : Type _ :=
  Quotient (cechSetoid U)

/-- The zero class in `H¹`: the class of the zero cocycle. -/
def CechH1.zero : CechH1 U :=
  Quotient.mk (cechSetoid U) ⟨fun _ _ _ => 0, isAddCocycle_zero U⟩

/-- A cocycle represents the zero class in `H¹` iff it is a coboundary.
This is the exact algebraic content of "the field is pure gauge" on the
cohomology side. -/
theorem cechH1_eq_zero_iff (f : AddCocycle U) :
    Quotient.mk (cechSetoid U) f = CechH1.zero U ↔
      ∃ h : ι → α → ℂ, ∀ i j : ι, ∀ x : α, x ∈ U i → x ∈ U j →
        f.1 i j x = h i x - h j x := by
  constructor
  · intro h
    have hrel : Cohomologous U f ⟨fun _ _ _ => 0, isAddCocycle_zero U⟩ :=
      Quotient.exact h
    obtain ⟨h, hh⟩ := hrel
    exact ⟨h, fun i j x hi hj => by
      have := hh i j x hi hj
      simpa using this⟩
  · rintro ⟨h, hh⟩
    apply Quotient.sound
    exact ⟨h, fun i j x hi hj => by
      rw [hh i j x hi hj]; simp⟩

end Cohomology

/-! ## Homogeneity weights: the `O(k)` bookkeeping for ASD vs SD -/

/-- A function on twistor space is homogeneous of degree `k` if
`F (cZ) = c^k F Z` for `c ≠ 0`, where scaling is componentwise.  Sections of
`O(k)` are degree-`k` homogeneous; ASD and SD Maxwell fields both sit at
`k = -4`, on `ℙ𝕋` and on the dual `ℙ𝕋*` respectively. -/
def Homogeneous (k : ℤ) (F : Twistor → ℂ) : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ Z : Twistor,
    F (c • Z.1, c • Z.2) = c ^ k * F Z

/-- Products add homogeneity degrees: `O(k) ⊗ O(l) = O(k + l)` at the level
of representing functions. -/
theorem homogeneous_mul {k l : ℤ} {F G : Twistor → ℂ}
    (hF : Homogeneous k F) (hG : Homogeneous l G) :
    Homogeneous (k + l) (fun Z => F Z * G Z) := by
  intro c hc Z
  show F (c • Z.1, c • Z.2) * G (c • Z.1, c • Z.2) = c ^ (k + l) * (F Z * G Z)
  rw [hF c hc Z, hG c hc Z, zpow_add₀ hc]
  ring

/-- The constant function `1` has degree `0`. -/
theorem homogeneous_one : Homogeneous 0 (fun _ => 1) := by
  intro c _ Z
  simp

/-- Inversion negates the degree, where defined: duality `O(k)* = O(-k)`.
This sign flip is the weight-level difference between a twistor
identification and its dual (SD) counterpart. -/
theorem homogeneous_inv {k : ℤ} {F : Twistor → ℂ}
    (hF : Homogeneous k F) :
    Homogeneous (-k) (fun Z => (F Z)⁻¹) := by
  intro c hc Z
  show (F (c • Z.1, c • Z.2))⁻¹ = c ^ (-k) * (F Z)⁻¹
  rw [hF c hc Z, mul_inv, ← zpow_neg]
  ring

/-- **ASD weight datum, as a precise proposition**: an additive cocycle over
a cover of twistor space, each of whose components is homogeneous of degree
`-4`.  Its class in `CechH1` is the algebraic shadow of an ASD Maxwell
field; `open_asd_cohomology` is the identification of such classes with
ASD fields, which needs the sheaf layer. -/
def AsdCocycle {ι : Type*} (U : ι → Set Twistor) (f : ι → ι → Twistor → ℂ) :
    Prop :=
  IsAddCocycle U f ∧ ∀ i j : ι, Homogeneous (-4) (f i j)

/-- **SD weight datum**: the same construction on dual twistor space
(coordinates swapped).  A degree-`-4` homogeneous function of the dual
coordinates is, under the googly swap, a degree-`-4` homogeneous function
of the original coordinates — the weight does not distinguish ASD from SD;
the incidence relation does.  That is exactly why `open_sd_cohomology` is a
separate stub from `open_asd_cohomology` and not a duplicate. -/
theorem homogeneous_swap {k : ℤ} {F : Twistor → ℂ}
    (hF : Homogeneous k F) :
    Homogeneous k (fun Z => F (Z.2, Z.1)) := by
  intro c hc Z
  have := hF c hc (Z.2, Z.1)
  exact this

end GppTwistorIncidence

#print axioms GppTwistorIncidence.penrose_incidence_iff_det_eq_zero
#print axioms GppTwistorIncidence.penroseWardData_gaugeTransform
#print axioms GppTwistorIncidence.cechH1_eq_zero_iff
