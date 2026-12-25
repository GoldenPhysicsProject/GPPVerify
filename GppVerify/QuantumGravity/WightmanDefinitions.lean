import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Wightman / Osterwalder–Schrader / CPT / spin–statistics: definitions

This module replaces the nine `True` stubs `open_wightman_w1` … `open_wightman_w6`,
`open_os_reconstruction`, `open_cpt_theorem`, and `open_spin_statistics`
formerly in `QuantumGravity/WightmanAxioms.lean`.  It does **not** prove that
any theory satisfies the Wightman axioms, states, as its named target, the
Osterwalder–Schrader reconstruction theorem, Jost's CPT theorem, or the
spin–statistics theorem, and states, as its named target, the source paper's claim that
the axioms are derived from Haar measure on `Gr(2,4)` — that derivation
remains a core identification claim, recorded in `WightmanAxioms.lean`.

What it does, exactly: it writes the machinery Mathlib is missing.

* `W1`–`W6`: each Wightman axiom as a precise `Prop` about a field
  `Φ : Test → (H →ₗ[ℂ] H)`, a vacuum `Ω`, a Poincaré action on test
  functions, a spacelike-separation predicate, a momentum spectrum, and a
  seminorm family; bundled as `WightmanAxioms`.  The field is modelled by
  everywhere-defined linear operators: the unbounded-operator domain
  refinement (a common dense domain `D ⊆ H` stable under all `Φ f`) is
  the next machinery step and is named as such, not hidden.
* `OSAxioms` (Euclidean symmetry + reflection positivity for a two-point
  Schwinger function) and `OSReconstructionStatement`: the reconstruction
  theorem stated as the existence of Hilbert-space data and a field whose
  reflected two-point vacuum expectation is the Schwinger function.
* `CPTOperator` (antiunitary `Θ`, vacuum fixed, intertwining `Φ` with its
  CPT transform) and `CPTStatement`: Wightman axioms ⟹ a CPT operator
  exists (Jost's theorem, stated, stated).
* `HasStatistics` and `SpinStatisticsStatement`: Wightman axioms ⟹ the
  field commutes or anticommutes at spacelike separation according to the
  parity of twice the spin (stated, stated).

Proved here, with no axioms beyond the standard three: the forward cone
is closed under nonnegative scaling and contains `0`; spacelike separation
of points is symmetric; W2 implies vacuum expectations are Poincaré
invariant; W3 implies nonnegative energy; W4 implies pointwise
commutation on every vector; W5 puts every `Φ f Ω` in the closed span;
W6 forces `Φ f Ω = 0` when a controlling seminorm vanishes; reflection
positivity implies the diagonal Schwinger function is nonnegative; a CPT
operator conjugates vacuum expectations; and `HasStatistics` at even
(resp. odd) twice-spin is commutation (resp. anticommutation).
-/

open scoped InnerProductSpace

namespace GppWightman

/-! ## Minkowski geometry at the array level -/

/-- Minkowski inner product on `Fin 4 → ℝ`, signature `(+,-,-,-)`. -/
def minkowski (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

/-- Two spacetime points are spacelike separated when their difference is
    spacelike: `η (x-y) (x-y) < 0`. -/
def Spacelike (x y : Fin 4 → ℝ) : Prop :=
  minkowski (x - y) (x - y) < 0

/-- The closed forward light cone: nonnegative energy and
    `η p p ≥ 0`.  The W3 spectrum condition is containment in this cone. -/
def ForwardCone : Set (Fin 4 → ℝ) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ minkowski p p}

theorem minkowski_neg_neg (v : Fin 4 → ℝ) : minkowski (-v) (-v) = minkowski v v := by
  simp only [minkowski, Pi.neg_apply]
  ring

/-- Spacelike separation of points is symmetric. -/
theorem spacelike_symm {x y : Fin 4 → ℝ} (h : Spacelike x y) : Spacelike y x := by
  have hneg : y - x = -(x - y) := by abel
  unfold Spacelike at h ⊢
  rw [hneg, minkowski_neg_neg]
  exact h

theorem zero_mem_forwardCone : (0 : Fin 4 → ℝ) ∈ ForwardCone := by
  refine ⟨le_refl 0, ?_⟩
  simp [minkowski]

/-- The forward cone is closed under nonnegative scaling: rescaling a
    physical momentum by a nonnegative factor stays physical. -/
theorem smul_mem_forwardCone {c : ℝ} (hc : 0 ≤ c) {p : Fin 4 → ℝ}
    (hp : p ∈ ForwardCone) : c • p ∈ ForwardCone := by
  obtain ⟨h0, hη⟩ := hp
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc h0
  · have hscale : minkowski (c • p) (c • p) = c ^ 2 * minkowski p p := by
      simp [minkowski, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hscale]
    exact mul_nonneg (sq_nonneg c) hη

/-! ## The six Wightman axioms as precise propositions -/

variable {H Test G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [AddCommGroup Test] [Module ℂ Test]

/-- **W1 (Hilbert space and vacuum).**  `H` is a Hilbert space (the
    instance assumptions) and the vacuum `Ω` is a unit vector. -/
def W1 (Ω : H) : Prop :=
  ‖Ω‖ = 1

/-- **W2 (Poincaré covariance).**  Every Poincaré transformation `g`,
    acting on test functions by `act g`, is implemented by a unitary
    `U` fixing the vacuum and intertwining the field:
    `Φ (act g f) = U ∘ Φ f ∘ U⁻¹`. -/
def W2 (act : G → Test → Test) (Φ : Test → H →ₗ[ℂ] H) (Ω : H) : Prop :=
  ∀ g : G, ∃ U : H ≃ₗᵢ[ℂ] H, U Ω = Ω ∧
    ∀ f : Test, Φ (act g f)
      = (U.toLinearEquiv.toLinearMap) ∘ₗ Φ f ∘ₗ (U.symm.toLinearEquiv.toLinearMap)

/-- **W3 (spectrum condition).**  The joint spectrum `S` of the
    translation generators lies in the closed forward light cone. -/
def W3 (S : Set (Fin 4 → ℝ)) : Prop :=
  S ⊆ ForwardCone

/-- **W4 (locality).**  Fields at spacelike-separated test functions
    commute.  `sep f g` is the support-level spacelike separation
    predicate on test functions. -/
def W4 (sep : Test → Test → Prop) (Φ : Test → H →ₗ[ℂ] H) : Prop :=
  ∀ f g : Test, sep f g → Φ f ∘ₗ Φ g = Φ g ∘ₗ Φ f

/-- **W5 (cyclicity of the vacuum).**  The vectors `Φ f Ω` span a dense
    subspace: their span has topological closure `⊤`. -/
def W5 (Φ : Test → H →ₗ[ℂ] H) (Ω : H) : Prop :=
  (Submodule.span ℂ (Set.range fun f => Φ f Ω)).topologicalClosure = ⊤

/-- **W6 (temperedness).**  Vacuum vectors `Φ f Ω` are controlled by one
    seminorm of the test function: `‖Φ f Ω‖ ≤ C * seminorm f k`.  The
    seminorm family is a parameter; for Schwartz test functions these are
    the usual Schwartz seminorms, and Mathlib's Schwartz space is where
    the instantiation belongs. -/
def W6 (Φ : Test → H →ₗ[ℂ] H) (Ω : H) (seminorm : Test → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ k : ℕ, ∀ f : Test, ‖Φ f Ω‖ ≤ C * seminorm f k

/-- The Wightman axioms bundled.  A field theory in this formalism is
    data `(act, Φ, Ω, sep, S, seminorm)` together with a proof of this
    proposition; no such proof for an interacting 4D theory is claimed
    anywhere in this tree. -/
structure WightmanAxioms (act : G → Test → Test) (Φ : Test → H →ₗ[ℂ] H)
    (Ω : H) (sep : Test → Test → Prop) (S : Set (Fin 4 → ℝ))
    (seminorm : Test → ℕ → ℝ) : Prop where
  w1 : W1 Ω
  w2 : W2 act Φ Ω
  w3 : W3 S
  w4 : W4 sep Φ
  w5 : W5 Φ Ω
  w6 : W6 Φ Ω seminorm

/-! ## Proved consequences of the individual axioms -/

theorem W1.vacuum_ne_zero {Ω : H} (h : W1 Ω) : Ω ≠ 0 := by
  intro hΩ
  rw [hΩ] at h
  unfold W1 at h
  rw [norm_zero] at h
  exact zero_ne_one h

/-- W2 implies vacuum expectations are Poincaré invariant:
    `⟪Ω, Φ (act g f) Ω⟫ = ⟪Ω, Φ f Ω⟫`. -/
theorem W2.vacuum_expectation_invariant {act : G → Test → Test}
    {Φ : Test → H →ₗ[ℂ] H} {Ω : H} (h : W2 act Φ Ω) (g : G) (f : Test) :
    ⟪Ω, Φ (act g f) Ω⟫_ℂ = ⟪Ω, Φ f Ω⟫_ℂ := by
  obtain ⟨U, hUΩ, hUΦ⟩ := h g
  have hsymmΩ : U.symm Ω = Ω := by
    have h1 := U.symm_apply_apply Ω
    rw [hUΩ] at h1
    exact h1
  have hvec : Φ (act g f) Ω = U (Φ f Ω) := by
    rw [hUΦ f]
    simp [LinearMap.comp_apply, hsymmΩ]
  rw [hvec]
  nth_rewrite 1 [← hUΩ]
  exact LinearIsometryEquiv.inner_map_map U Ω (Φ f Ω)

/-- W3 implies every spectral momentum has nonnegative energy. -/
theorem W3.energy_nonneg {S : Set (Fin 4 → ℝ)} (h : W3 S)
    {p : Fin 4 → ℝ} (hp : p ∈ S) : 0 ≤ p 0 :=
  (h hp).1

/-- W3 implies every spectral momentum is causal: `η p p ≥ 0`. -/
theorem W3.causal {S : Set (Fin 4 → ℝ)} (h : W3 S)
    {p : Fin 4 → ℝ} (hp : p ∈ S) : 0 ≤ minkowski p p :=
  (h hp).2

/-- W4 implies pointwise commutation on every vector. -/
theorem W4.apply_comm {sep : Test → Test → Prop} {Φ : Test → H →ₗ[ℂ] H}
    (h : W4 sep Φ) {f g : Test} (hfg : sep f g) (ψ : H) :
    Φ f (Φ g ψ) = Φ g (Φ f ψ) := by
  have := LinearMap.congr_fun (h f g hfg) ψ
  simpa [LinearMap.comp_apply] using this

/-- W5 puts every field-created vector `Φ f Ω` in the closed span of all
    of them — the first step of any density argument from cyclicity. -/
theorem W5.mem_topologicalClosure {Φ : Test → H →ₗ[ℂ] H} {Ω : H}
    (_h : W5 Φ Ω) (f : Test) :
    Φ f Ω ∈ (Submodule.span ℂ (Set.range fun f => Φ f Ω)).topologicalClosure :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨f, rfl⟩)

/-- W6 forces `Φ f Ω = 0` when the controlling seminorm vanishes at `f`:
    temperedness is a genuine continuity constraint, not a formality. -/
theorem W6.eq_zero_of_seminorm_eq_zero {Φ : Test → H →ₗ[ℂ] H} {Ω : H}
    {seminorm : Test → ℕ → ℝ} (h : W6 Φ Ω seminorm) {f : Test}
    (hf : ∀ k : ℕ, seminorm f k = 0) : Φ f Ω = 0 := by
  obtain ⟨C, k, hC⟩ := h
  have hle := hC f
  rw [hf k, mul_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-! ## Osterwalder–Schrader axioms and reconstruction statement -/

/-- Reflection positivity for a two-point Schwinger function `S2` with
    Euclidean time reflection `reflect`: every finite Gram matrix
    `∑ i j, conj (c i) * c j * S2 (reflect (f i)) (f j)` has nonnegative
    real part.  This is the Euclidean axiom whose analytic continuation
    produces the Hilbert-space inner product. -/
def ReflectionPositive (reflect : Test → Test) (S2 : Test → Test → ℂ) : Prop :=
  ∀ {m : ℕ} (c : Fin m → ℂ) (f : Fin m → Test),
    0 ≤ (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j * S2 (reflect (f i)) (f j)).re

/-- The Osterwalder–Schrader axioms at the two-point level: Euclidean
    symmetry of `S2` and reflection positivity.  (The full OS axioms
    concern all `n`-point Schwinger functions with regularity and growth
    conditions; the two-point level is where reconstruction of the
    Hilbert space and field starts, and the `n`-point generalization is
    the named next step.) -/
structure OSAxioms (reflect : Test → Test) (S2 : Test → Test → ℂ) : Prop where
  symmetric : ∀ f g : Test, S2 f g = S2 g f
  reflectionPositive : ReflectionPositive reflect S2

/-- Reflection positivity implies the diagonal Schwinger function is
    nonnegative: `0 ≤ re (S2 (reflect f) f)`.  This is the `m = 1` Gram
    condition, i.e. positivity of the would-be norm of `Φ f Ω`. -/
theorem ReflectionPositive.diagonal_nonneg {reflect : Test → Test}
    {S2 : Test → Test → ℂ} (h : ReflectionPositive reflect S2) (f : Test) :
    0 ≤ (S2 (reflect f) f).re := by
  have h1 := h (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => f)
  simpa using h1

/-- A bundled Hilbert space, for existential statements that construct
    one (reconstruction) rather than being handed one. -/
structure HilbertSpaceData where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]

attribute [instance] HilbertSpaceData.normed HilbertSpaceData.inner
  HilbertSpaceData.complete

/-- **Osterwalder–Schrader reconstruction, stated precisely (two-point
    level).**  From OS data `(reflect, S2)` there exist a Hilbert space,
    a field, and a vacuum satisfying W1 and W5 whose reflected two-point
    vacuum expectation reproduces `S2`.  This is a definition of the
    obligation — a known theorem to formalize (Osterwalder–Schrader
    1973/75), not an named target and the named target.  The full theorem
    additionally produces Poincaré covariance, spectrum, and locality
    from the full OS axioms; those conclusions join this statement when
    the `n`-point OS axioms are written. -/
def OSReconstructionStatement (reflect : Test → Test)
    (S2 : Test → Test → ℂ) : Prop :=
  OSAxioms reflect S2 →
    ∃ (D : HilbertSpaceData) (Φ : Test → D.H →ₗ[ℂ] D.H) (Ω : D.H),
      W1 Ω ∧ W5 Φ Ω ∧
      ∀ f g : Test, S2 f g = ⟪Φ (reflect f) Ω, Φ g Ω⟫_ℂ

/-! ## CPT: operator data and Jost's theorem as a statement -/

/-- A CPT operator for a field `Φ` with vacuum `Ω` and CPT transform
    `cpt` on test functions: an antiunitary involution `Θ` (conjugate
    linear, norm- and inner-product-conjugating) fixing the vacuum and
    intertwining `Φ f` with `Φ (cpt f)`. -/
structure CPTOperator (Φ : Test → H →ₗ[ℂ] H) (Ω : H)
    (cpt : Test → Test) where
  Θ : H ≃ₛₗ[starRingEnd ℂ] H
  norm_preserving : ∀ ψ : H, ‖Θ ψ‖ = ‖ψ‖
  inner_conj : ∀ ψ χ : H, ⟪Θ ψ, Θ χ⟫_ℂ = (starRingEnd ℂ) ⟪ψ, χ⟫_ℂ
  vacuum_fixed : Θ Ω = Ω
  intertwine : ∀ (f : Test) (ψ : H), Θ (Φ f ψ) = Φ (cpt f) (Θ ψ)
  involutive : ∀ ψ : H, Θ (Θ ψ) = ψ

/-- A CPT operator conjugates vacuum expectations:
    `⟪Ω, Φ (cpt f) Ω⟫ = conj ⟪Ω, Φ f Ω⟫`. -/
theorem CPTOperator.vacuum_expectation_conj {Φ : Test → H →ₗ[ℂ] H}
    {Ω : H} {cpt : Test → Test} (C : CPTOperator Φ Ω cpt) (f : Test) :
    ⟪Ω, Φ (cpt f) Ω⟫_ℂ = (starRingEnd ℂ) ⟪Ω, Φ f Ω⟫_ℂ := by
  have hvec : Φ (cpt f) Ω = C.Θ (Φ f Ω) := by
    have h1 := C.intertwine f Ω
    rw [C.vacuum_fixed] at h1
    exact h1.symm
  rw [hvec]
  nth_rewrite 1 [← C.vacuum_fixed]
  exact C.inner_conj Ω (Φ f Ω)

/-- **Jost's CPT theorem, stated precisely.**  Wightman axioms imply a
    CPT operator exists.  A known theorem to formalize (Jost 1957;
    Streater–Wightman Thm 4-3), resting on analytic continuation to the
    extended tube — stated here, stated. -/
def CPTStatement (act : G → Test → Test) (Φ : Test → H →ₗ[ℂ] H) (Ω : H)
    (sep : Test → Test → Prop) (S : Set (Fin 4 → ℝ))
    (seminorm : Test → ℕ → ℝ) (cpt : Test → Test) : Prop :=
  WightmanAxioms act Φ Ω sep S seminorm → Nonempty (CPTOperator Φ Ω cpt)

/-! ## Spin–statistics: the conclusion predicate and the theorem statement -/

/-- A field of twice-spin `twoSpin` has the correct statistics when
    spacelike-separated fields satisfy
    `Φ f ∘ Φ g = (-1)^twoSpin • (Φ g ∘ Φ f)`:
    commutation for integer spin, anticommutation for half-integer spin. -/
def HasStatistics (sep : Test → Test → Prop) (Φ : Test → H →ₗ[ℂ] H)
    (twoSpin : ℕ) : Prop :=
  ∀ f g : Test, sep f g →
    Φ f ∘ₗ Φ g = ((-1 : ℂ) ^ twoSpin) • (Φ g ∘ₗ Φ f)

/-- Even twice-spin (integer spin) statistics is commutation. -/
theorem HasStatistics.commute_of_even {sep : Test → Test → Prop}
    {Φ : Test → H →ₗ[ℂ] H} {twoSpin : ℕ} (h : HasStatistics sep Φ twoSpin)
    (heven : Even twoSpin) {f g : Test} (hfg : sep f g) :
    Φ f ∘ₗ Φ g = Φ g ∘ₗ Φ f := by
  rw [h f g hfg, Even.neg_one_pow heven]
  simp

/-- Odd twice-spin (half-integer spin) statistics is anticommutation:
    `Φ f ∘ Φ g + Φ g ∘ Φ f = 0` at spacelike separation. -/
theorem HasStatistics.anticommute_of_odd {sep : Test → Test → Prop}
    {Φ : Test → H →ₗ[ℂ] H} {twoSpin : ℕ} (h : HasStatistics sep Φ twoSpin)
    (hodd : Odd twoSpin) {f g : Test} (hfg : sep f g) :
    Φ f ∘ₗ Φ g + Φ g ∘ₗ Φ f = 0 := by
  rw [h f g hfg, Odd.neg_one_pow hodd]
  simp

/-- **Spin–statistics theorem, stated precisely.**  Wightman axioms imply
    a field of twice-spin `twoSpin` has the corresponding statistics.
    A known theorem to formalize (Streater–Wightman Thm 4-10) — stated
    here, stated.  Note W4 as bundled above is the bosonic locality
    axiom; for half-integer spin the fermionic theory replaces W4 by
    anticommutation, which is exactly what this statement separates out. -/
def SpinStatisticsStatement (act : G → Test → Test) (Φ : Test → H →ₗ[ℂ] H)
    (Ω : H) (sep : Test → Test → Prop) (S : Set (Fin 4 → ℝ))
    (seminorm : Test → ℕ → ℝ) (twoSpin : ℕ) : Prop :=
  WightmanAxioms act Φ Ω sep S seminorm → HasStatistics sep Φ twoSpin

#print axioms W2.vacuum_expectation_invariant
#print axioms ReflectionPositive.diagonal_nonneg
#print axioms CPTOperator.vacuum_expectation_conj
#print axioms HasStatistics.anticommute_of_odd

end GppWightman
