import GppVerify.RiemannHypothesis.BTSigma
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Google Tier-2 targets: exact finite cores and the named missing joints

Three suggested routes were audited firsthand against this tree (2026-12-25).
Each is, as stated, either RH-strength or an infinite-dimensional analytic
statement; none is an unconditional shortcut. This module proves the smallest
exact finite statements that are true now and names the missing joint of each
route. Nothing here asserts RH, Weil positivity, a trace-class property of any
operator on `L²(K)`, or boundedness of the flux defect.

## 1. Trace class (`open_K_trace_class`)

In-tree: `open_K_trace_class` (`GppVerify/RHSpectralMultiplicity.lean`) is a
`True` stub for "Haar-square convolution operators are positive trace-class on
`H₁`". The exact finite core is below: for a finite matrix `A`, the Gram
matrix `Aᴴ * A` is positive semidefinite and its trace is the finite
Hilbert–Schmidt sum `Σᵢⱼ ‖Aᵢⱼ‖²` (`gram_posSemidef_and_trace`). Finiteness is
doing all the work: every finite matrix is trace-class. Missing joints, named
not asserted: that the Haar-square convolution operator on `L²(K)` is the
limit of such Gram operators in trace norm, and summability of the limiting
Hilbert–Schmidt sum — compactness of `K = A¹/ℚ×` alone gives neither.

## 2. Orbit trace / Ward identity
(`open_flux_eq_bdry_orbit_trace`, `open_arithmetic_ward_identity`)

In-tree: both are `True` stubs (`BTSigma.lean`, `RHProofStructure.lean`); the
typed trace form is `GppBTSigma.FluxEqBdryTrace`, proved equal to
`GppFluxBound.FluxBound` (`fluxEqBdryTrace_iff_fluxBound`), and the tree has
no orbit trace `τ̂` and no flux kernel. The exact finite cores are below: a
finite commutator has trace zero (`trace_commutator_eq_zero`), a finite orbit
sum is invariant under relabelling (`orbit_sum_comp_equiv`), and a finite
flux sum telescopes to its two boundary terms, interior cancelling exactly
(`flux_sum_telescope`). These are the finite shadows of "the defect is a
boundary term"; they do not construct `τ̂`, do not identify any finite defect
with `fluxDefect`, and do not pass to an exhaustion limit. Missing joint:
that identification plus the limit, which by round 3 R5 is RH-strength.

## 3. Finite seed to flux bound
(`open_flux_bound_finite_seed` → `open_flux_bound`)

In-tree: `GppFluxBound.FluxBoundFiniteSeed` (the round-5 certified window
`[2, 12]`, proved on paper from zero data, `True` stub in Lean) and
`GppFluxBound.FluxBound` (uniform boundedness on `[0, ∞)`, RH-strength).
A bound on every finite window does not imply a uniform bound, with no
analytic input at all: `finite_window_bounds_not_uniform` exhibits the
identity function, bounded on every `[0, N]` and on no tail. The exact
finite algebra a window-doubling argument would use is also below: a finite
quadratic form splits over a doubled window with an explicit cross term
(`quad_add_split`), the cross term is controlled by the two halves
(`cross_term_bound`), and disjoint windows add exactly
(`quad_union_disjoint`). Missing joint, named not asserted:
`ConjectureFiniteSeedImpliesFluxBound` — some input that makes the constants
independent of the window; by R5 that input is zero-location information.
-/

open Finset Matrix
open scoped ComplexConjugate ComplexOrder

namespace GppGoogleTier2

/-! ## 1. Finite Gram / Hilbert–Schmidt trace -/

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Finite Gram trace = Hilbert–Schmidt sum.** For a finite matrix `A`, the
trace of the Gram matrix `Aᴴ * A` is `Σᵢⱼ ‖Aᵢⱼ‖²`, a finite sum of
nonnegative reals. This is the whole finite content of "positive
trace-class"; the infinite-dimensional statement needs trace-norm convergence
and summability, neither of which finiteness supplies. -/
theorem gram_trace_eq_sum_normSq (A : Matrix m n ℂ) :
    (Aᴴ * A).trace = ∑ i, ∑ j, (Complex.normSq (A i j) : ℂ) := by
  unfold Matrix.trace Matrix.diag
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply]
  exact Complex.normSq_eq_conj_mul_self.symm

/-- **Finite Gram matrix is PSD with nonnegative trace.** `Aᴴ * A` is positive
semidefinite and its trace is a nonnegative real. Finite scope only: no
operator on `L²(K)` is constructed or identified here. -/
theorem gram_posSemidef_and_trace (A : Matrix m n ℂ) :
    (Aᴴ * A).PosSemidef ∧
      ∃ t : ℝ, 0 ≤ t ∧ (Aᴴ * A).trace = t := by
  refine ⟨Matrix.posSemidef_conjTranspose_mul_self A,
    ∑ i, ∑ j, Complex.normSq (A i j),
    Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _,
    ?_⟩
  rw [gram_trace_eq_sum_normSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]

/-! ## 2. Finite commutator, orbit sum, and boundary flux -/

/-- **Finite commutator trace is zero.** `tr (A * B - B * A) = 0` for finite
matrices, unconditionally. The Ward-identity content would be an
infinite-dimensional trace in which this cyclicity can fail by exactly a
boundary term; no such trace is constructed here. -/
theorem trace_commutator_eq_zero (A B : Matrix n n ℂ) :
    (A * B - B * A).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- **Finite orbit sum is relabelling-invariant.** Summing a function over a
finite orbit does not depend on the parametrisation. The orbit-trace content
would be the identification of such a sum, in an exhaustion limit, with the
prime-stratum term of `fluxDefect`; that identification is not made here. -/
theorem orbit_sum_comp_equiv {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (f : ι → ℂ) : ∑ i, f (σ i) = ∑ i, f i :=
  Equiv.sum_comp σ f

/-- **Finite boundary-flux identity.** A finite sum of consecutive flux
increments telescopes to the difference of the two boundary values; every
interior term cancels exactly. This is the finite shadow of (FLUX=∂): what
is missing is not the telescoping but the construction of the orbit trace
whose increments are the flux, and the exhaustion limit. -/
theorem flux_sum_telescope (F : ℕ → ℂ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (F (i + 1) - F i) = F N - F 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      abel

/-! ## 3. Window doubling: finite quadratic splitting and the cross term -/

/-- The finite quadratic form `Q x = Σᵢ xᵢ²` on a finite window. -/
def quad {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ := ∑ i ∈ s, x i ^ 2

/-- **Window-doubling splitting.** On a finite window, the quadratic form of
a sum splits into the two halves plus twice the explicit cross term. No
cross term vanishes in general; controlling it uniformly in the window is
exactly the missing input. -/
theorem quad_add_split {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    quad s (x + y) = quad s x + quad s y + 2 * ∑ i ∈ s, x i * y i := by
  unfold quad
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

/-- **Cross-term bound.** Twice the absolute cross term is at most the sum of
the two quadratic halves, so a doubled window costs at most twice the sum of
its halves: `Q (x + y) ≤ 2 (Q x + Q y)`. The constant depends on the window
through `Q x` and `Q y` themselves; nothing here makes it window-independent. -/
theorem cross_term_bound {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    |2 * ∑ i ∈ s, x i * y i| ≤ quad s x + quad s y ∧
      quad s (x + y) ≤ 2 * (quad s x + quad s y) := by
  have hterm : ∀ i ∈ s, |2 * (x i * y i)| ≤ x i ^ 2 + y i ^ 2 := by
    intro i _
    have h := sq_nonneg (|x i| - |y i|)
    have habs : |2 * (x i * y i)| = 2 * |x i| * |y i| := by
      simp only [abs_mul, abs_two]
      ring
    rw [habs]
    nlinarith [sq_abs (x i), sq_abs (y i)]
  have hsum : |2 * ∑ i ∈ s, x i * y i| ≤ quad s x + quad s y := by
    unfold quad
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum hterm)
  refine ⟨hsum, ?_⟩
  rw [quad_add_split]
  have := le_abs_self (2 * ∑ i ∈ s, x i * y i)
  linarith

/-- **Disjoint windows add exactly.** The quadratic form over a disjoint
union of two finite windows is the sum over the windows, with no cross term.
Cross terms appear only when the windows overlap or the datum is split, as
in `quad_add_split`. -/
theorem quad_union_disjoint {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (h : Disjoint s t)
    (x : ι → ℝ) : quad (s ∪ t) x = quad s x + quad t x :=
  Finset.sum_union h

/-- **Finite-window bounds do not imply a uniform bound.** The identity is
bounded on every finite window `[0, N]` yet bounded on no tail `[0, ∞)`.
Hence `open_flux_bound_finite_seed`, and indeed a bound on every finite
window with window-dependent constants, cannot yield `open_flux_bound`
without an additional input making the constant window-independent. -/
theorem finite_window_bounds_not_uniform :
    (∀ N : ℝ, ∃ C : ℝ, ∀ W : ℝ, 0 ≤ W → W ≤ N → |W| ≤ C) ∧
      ¬ ∃ C : ℝ, ∀ W : ℝ, 0 ≤ W → |W| ≤ C := by
  refine ⟨fun N => ⟨|N|, fun W hW0 hWN => ?_⟩, ?_⟩
  · rw [abs_of_nonneg hW0]
    exact le_trans hWN (le_abs_self N)
  · rintro ⟨C, hC⟩
    have h1 := hC (|C| + 1) (by positivity)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |C| + 1)] at h1
    have := le_abs_self C
    linarith

/-- **Named conjecture, not asserted:** the round-5 finite-seed certificate
implies the uniform flux bound. By round 3 R5 the conclusion is RH-strength,
so this implication, if true, carries zero-location content that no finite
window computation supplies. -/
def ConjectureFiniteSeedImpliesFluxBound : Prop :=
  GppFluxBound.FluxBoundFiniteSeed → GppFluxBound.FluxBound

end GppGoogleTier2

#print axioms GppGoogleTier2.gram_trace_eq_sum_normSq
#print axioms GppGoogleTier2.gram_posSemidef_and_trace
#print axioms GppGoogleTier2.trace_commutator_eq_zero
#print axioms GppGoogleTier2.orbit_sum_comp_equiv
#print axioms GppGoogleTier2.flux_sum_telescope
#print axioms GppGoogleTier2.quad_add_split
#print axioms GppGoogleTier2.cross_term_bound
#print axioms GppGoogleTier2.quad_union_disjoint
#print axioms GppGoogleTier2.finite_window_bounds_not_uniform
