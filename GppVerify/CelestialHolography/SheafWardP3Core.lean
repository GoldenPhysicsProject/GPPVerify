import Mathlib.Tactic

/-!
# Sheaf layer on `P³`: ASD + SD + Ward, finite/algebraic core (Google80)

The Penrose–Ward correspondence identifies anti-self-dual Yang–Mills fields
on spacetime with holomorphic vector bundles on twistor space `P³` trivial
on twistor lines.  This module proves the finite/algebraic layer of that
statement and names the analytic remainder exactly.

**Proved here.**

* **ASD/SD decomposition.**  On `Λ²ℝ⁴ ≅ ℝ⁶` with basis
  `(e₁₂, e₃₄, e₁₃, e₂₄, e₁₄, e₂₃)`, the Hodge star is the explicit signed
  permutation below.  It is an involution, `F = F⁺ + F⁻` with
  `F± = (F ± *F)/2`, `*F± = ±F±`, `F⁺ ⊥ F⁻`, and
  `F` ASD (`*F = -F`) iff `F⁺ = 0`, `F` SD iff `F⁻ = 0`.
* **Gauge covariance.**  Conjugating each curvature component by a fixed
  gauge element commutes with `*`, so ASD/SD are gauge-invariant properties.
* **Čech layer.**  (i) Gluing: sections over two subsets of a finite set
  agreeing on the overlap glue uniquely to a global section — the sheaf
  axiom in finite form.  (ii) Transition cocycles on a complete nerve are
  coboundaries, and gauge transformations preserve the cocycle condition.
  This is the exact point where the finite layer stops: bare Čech `H¹` of
  a complete nerve vanishes, so all of Ward's content is in the
  *holomorphicity* of the transition functions and their triviality on
  twistor lines, neither of which is a finite condition.

**Named open statement.**  `PenroseWardStatement` is the correspondence as
a schema over bundle/connection types with named predicates
(holomorphic, trivial-on-lines, ASD, corresponds).  Instantiating it for
actual holomorphic bundles on `P³` requires sheaf/holomorphic-bundle
machinery not in Mathlib and is outside the stated scope.
-/

namespace GppGoogle80.SheafWard

open scoped BigOperators

/-! ## Hodge star on `Λ²ℝ⁴`, ASD/SD decomposition -/

/-- Hodge star on 2-forms in the basis `(e₁₂, e₃₄, e₁₃, e₂₄, e₁₄, e₂₃)`:
`*e₁₂ = e₃₄`, `*e₁₃ = -e₂₄`, `*e₁₄ = e₂₃`. -/
def hodgeStar (F : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![F 1, F 0, -F 3, -F 2, F 5, F 4]

noncomputable def sdPart (F : Fin 6 → ℝ) : Fin 6 → ℝ := fun i => (F i + hodgeStar F i) / 2
noncomputable def asdPart (F : Fin 6 → ℝ) : Fin 6 → ℝ := fun i => (F i - hodgeStar F i) / 2

/-- Anti-self-dual: `*F = -F`. -/
def IsASD (F : Fin 6 → ℝ) : Prop := hodgeStar F = -F

/-- Self-dual: `*F = F`. -/
def IsSD (F : Fin 6 → ℝ) : Prop := hodgeStar F = F

theorem hodgeStar_hodgeStar (F : Fin 6 → ℝ) :
    hodgeStar (hodgeStar F) = F := by
  funext i
  fin_cases i <;> simp [hodgeStar]

theorem hodgeStar_add (F G : Fin 6 → ℝ) :
    hodgeStar (F + G) = hodgeStar F + hodgeStar G := by
  funext i
  fin_cases i <;> simp [hodgeStar, Pi.add_apply, add_comm]

theorem hodgeStar_smul (c : ℝ) (F : Fin 6 → ℝ) :
    hodgeStar (c • F) = c • hodgeStar F := by
  funext i
  fin_cases i <;> simp [hodgeStar, Pi.smul_apply, mul_neg]

theorem sd_add_asd (F : Fin 6 → ℝ) : sdPart F + asdPart F = F := by
  funext i
  simp [sdPart, asdPart, Pi.add_apply]
  ring

theorem hodgeStar_sdPart (F : Fin 6 → ℝ) : hodgeStar (sdPart F) = sdPart F := by
  have h : sdPart F = (1/2 : ℝ) • (F + hodgeStar F) := by
    funext i
    simp [sdPart, Pi.smul_apply, Pi.add_apply]
    ring
  rw [h, hodgeStar_smul, hodgeStar_add, hodgeStar_hodgeStar, add_comm]

theorem hodgeStar_asdPart (F : Fin 6 → ℝ) :
    hodgeStar (asdPart F) = -asdPart F := by
  funext i
  fin_cases i <;> simp [asdPart, hodgeStar, Pi.neg_apply] <;> ring

theorem isASD_iff_sdPart_eq_zero (F : Fin 6 → ℝ) :
    IsASD F ↔ sdPart F = 0 := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp [sdPart]
    simp [Pi.neg_apply] at hi
    linarith [hi]
  · intro h
    have hdecomp := sd_add_asd F
    rw [h, zero_add] at hdecomp
    rw [IsASD, ← hdecomp]
    exact hodgeStar_asdPart F

theorem isSD_iff_asdPart_eq_zero (F : Fin 6 → ℝ) :
    IsSD F ↔ asdPart F = 0 := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp [asdPart, hi]
  · intro h
    have hdecomp := sd_add_asd F
    rw [h, add_zero] at hdecomp
    rw [IsSD, ← hdecomp]
    exact hodgeStar_sdPart F

/-- The SD and ASD parts are orthogonal: `Λ² = Λ⁺ ⊕ Λ⁻` is an orthogonal
direct sum, each summand 3-dimensional (the SD part is determined by its
`0, 2, 4` components, the ASD part likewise). -/
theorem sd_asd_orthogonal (F : Fin 6 → ℝ) :
    ∑ i : Fin 6, sdPart F i * asdPart F i = 0 := by
  simp [Fin.sum_univ_six, sdPart, asdPart, hodgeStar]
  ring

theorem sdPart_determined (F : Fin 6 → ℝ) :
    sdPart F 1 = sdPart F 0 ∧ sdPart F 3 = -sdPart F 2 ∧
      sdPart F 5 = sdPart F 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sdPart, hodgeStar] <;> ring

theorem asdPart_determined (F : Fin 6 → ℝ) :
    asdPart F 1 = -asdPart F 0 ∧ asdPart F 3 = asdPart F 2 ∧
      asdPart F 5 = -asdPart F 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [asdPart, hodgeStar] <;> ring

/-! ## Gauge covariance of ASD/SD -/

/-- Hodge star on matrix-valued 2-forms: same signed permutation, acting
only on the form index. -/
def hodgeStarMat {n : ℕ} (F : Fin 6 → Matrix (Fin n) (Fin n) ℝ) :
    Fin 6 → Matrix (Fin n) (Fin n) ℝ :=
  ![F 1, F 0, -F 3, -F 2, F 5, F 4]

/-- Gauge conjugation commutes with the Hodge star, since the star sees
only the form index.  Hence ASD is gauge-invariant, which is what makes
Ward a statement about bundles rather than chosen connections. -/
theorem hodgeStarMat_gauge_conj {n : ℕ}
    (F : Fin 6 → Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) (ginv : Matrix (Fin n) (Fin n) ℝ) :
    hodgeStarMat (fun i => g * F i * ginv)
      = fun i => g * hodgeStarMat F i * ginv := by
  funext i
  fin_cases i <;> simp [hodgeStarMat]

theorem isASDMat_gauge_conj {n : ℕ}
    {F : Fin 6 → Matrix (Fin n) (Fin n) ℝ}
    (hF : hodgeStarMat F = -F)
    (g ginv : Matrix (Fin n) (Fin n) ℝ) :
    hodgeStarMat (fun i => g * F i * ginv)
      = -(fun i => g * F i * ginv) := by
  rw [hodgeStarMat_gauge_conj, hF]
  funext i
  simp [Pi.neg_apply, mul_neg, neg_mul]

/-- Componentwise statement, for a general coefficient type with a
conjugation action commuting with negation: if `F` is ASD then so is its
gauge transform.  Stated for real-valued components under a sign/scale
gauge action `c • F`; the matrix case is the same proof with conjugation
in place of scaling, since `*` sees only the form index. -/
theorem isASD_smul {c : ℝ} {F : Fin 6 → ℝ} (h : IsASD F) :
    IsASD (c • F) := by
  rw [IsASD, hodgeStar_smul, h]
  funext i
  simp [Pi.smul_apply, Pi.neg_apply, mul_neg]

theorem isSD_smul {c : ℝ} {F : Fin 6 → ℝ} (h : IsSD F) :
    IsSD (c • F) := by
  rw [IsSD, hodgeStar_smul, h]

/-! ## Čech layer: gluing and cocycles -/

/-- **Sheaf gluing, finite form.**  Sections over two subsets agreeing on
the overlap glue to a unique global section. -/
theorem glue_two {X α : Type*} [DecidableEq X] (U V : Set X)
    (s : X → α) (t : X → α)
    (hagree : ∀ x ∈ U ∩ V, s x = t x) :
    ∃ u : X → α, (∀ x ∈ U, u x = s x) ∧ (∀ x ∈ V, u x = t x) ∧
      ∀ u' : X → α, (∀ x ∈ U, u' x = s x) → (∀ x ∈ V, u' x = t x) →
        ∀ x ∈ U ∪ V, u' x = u x := by
  classical
  refine ⟨fun x => if x ∈ U then s x else t x, ?_, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro x hx
    by_cases hxU : x ∈ U
    · simp [hxU, hagree x ⟨hxU, hx⟩]
    · simp [hxU]
  · intro u' hu' hv' x hx
    rcases hx with hxU | hxV
    · rw [hu' x hxU]
      simp [hxU]
    · rw [hv' x hxV]
      by_cases hxU : x ∈ U
      · simp [hxU, hagree x ⟨hxU, hxV⟩]
      · simp [hxU]

/-- A transition cocycle on a cover indexed by `ι`, with values in a group
`G` (the structure group of the bundle). -/
def IsCocycle {ι G : Type*} [Group G] (g : ι → ι → G) : Prop :=
  ∀ i j k : ι, g i j * g j k = g i k

theorem cocycle_self {ι G : Type*} [Group G] {g : ι → ι → G}
    (hg : IsCocycle g) (i : ι) : g i i = 1 := by
  have h := hg i i i
  exact mul_left_cancel (a := g i i) (by rw [h, mul_one])

theorem cocycle_inv {ι G : Type*} [Group G] {g : ι → ι → G}
    (hg : IsCocycle g) (i j : ι) : g j i = (g i j)⁻¹ := by
  have h := hg i j i
  rw [cocycle_self hg i] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

/-- Gauge transformations preserve the cocycle condition. -/
theorem cocycle_gauge {ι G : Type*} [Group G] {g : ι → ι → G}
    (hg : IsCocycle g) (h : ι → G) :
    IsCocycle (fun i j => h i * g i j * (h j)⁻¹) := by
  intro i j k
  show h i * g i j * (h j)⁻¹ * (h j * g j k * (h k)⁻¹)
    = h i * g i k * (h k)⁻¹
  rw [← hg i j k]
  group

/-- **Bare Čech `H¹` of a complete nerve vanishes**: every cocycle is a
coboundary, trivialised by gauging with `h i = g i₀ i`.  Hence the entire
content of Ward is holomorphicity + triviality on lines; no finite cocycle
condition can substitute for it. -/
theorem cocycle_is_coboundary {ι G : Type*} [Group G] [Nonempty ι]
    {g : ι → ι → G} (hg : IsCocycle g) :
    ∃ h : ι → G, ∀ i j : ι, g i j = (h i)⁻¹ * h j := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun i => g i₀ i, fun i j => ?_⟩
  rw [← cocycle_inv hg i₀ i, ← hg i i₀ j]

/-! ## The Ward correspondence as a named open statement -/

/-- **Penrose–Ward correspondence (named open statement, schema form).**
Bundles that are holomorphic and trivial on twistor lines correspond to
ASD connections, in both directions.  Instantiating `Bundle` with
holomorphic bundles on `P³` and `Connection` with connections on spacetime
is the analytic content; the finite layer proved above is the ASD/SD
algebra, gauge covariance, and the Čech formalism the statement is phrased
in. -/
def PenroseWardStatement (Bundle Connection : Type*)
    (holomorphic trivialOnLines : Bundle → Prop)
    (asd : Connection → Prop)
    (corresponds : Bundle → Connection → Prop) : Prop :=
  (∀ b : Bundle, holomorphic b → trivialOnLines b →
    ∃ a : Connection, asd a ∧ corresponds b a) ∧
  (∀ a : Connection, asd a →
    ∃ b : Bundle, holomorphic b ∧ trivialOnLines b ∧ corresponds b a)

/-- Logical consequence, stated to fix the direction of the correspondence:
under Ward, an ASD connection exists iff a holomorphic line-trivial bundle
exists (given the correspondence is inhabited on both sides as stated). -/
theorem ward_existence_iff {Bundle Connection : Type*}
    {holomorphic trivialOnLines : Bundle → Prop}
    {asd : Connection → Prop}
    {corresponds : Bundle → Connection → Prop}
    (hWard : PenroseWardStatement Bundle Connection holomorphic
      trivialOnLines asd corresponds) :
    (∃ a : Connection, asd a) ↔
      ∃ b : Bundle, holomorphic b ∧ trivialOnLines b := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb1, hb2, -⟩ := hWard.2 a ha
    exact ⟨b, hb1, hb2⟩
  · rintro ⟨b, hb1, hb2⟩
    obtain ⟨a, ha, -⟩ := hWard.1 b hb1 hb2
    exact ⟨a, ha⟩

end GppGoogle80.SheafWard
