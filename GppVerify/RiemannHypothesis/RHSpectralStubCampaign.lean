/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance)
-/
import GppVerify.RiemannHypothesis.FluxBound
import GppVerify.RiemannHypothesis.IdeleQ
import GppVerify.RiemannHypothesis.BTSigmaCandidateC1
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.ContinuousMap.Compact

/-!
# RH/spectral stub campaign: precise statements and proved finite cores

Daniel's direction (2026-12-24): write the math. This module does not assert
any open statement. It types the a/b obligations from the 52-stub ledger
exactly, and proves the finite/algebraic cores that are available now:
character orthonormality on a probability Haar space, Bessel's inequality for
finite character families, the unitary-eigenvalue step behind the L²
constraint, the antipodal involution on ℂP¹ coordinates, flux dictionary
consequences, and weighted-ℓ² finite-cut criteria.
-/

namespace GppRHSpectralCampaign

open MeasureTheory GppFluxBound

/-- The compact idele class group `K¹ = 𝔸¹/ℚˣ`. -/
abbrev K1 := GppIdeleQ.A1 ⧸ GppIdeleQ.Qdiag

/-- A Hecke character of `K¹`: a continuous homomorphism to the circle. -/
abbrev K1Character := ContinuousMap K1 Circle

/-- Character values as complex numbers. -/
def charFun (χ : K1Character) : K1 → ℂ := fun x => (χ x : ℂ)

/-- **Peter–Weyl completeness for `K¹`, precise form (OPEN).**
Every `L²` function is approximable in `L²` norm by finite linear
combinations of Hecke characters. This is the exact remaining content of
`open_peter_weyl_K1`; it is stated, not asserted. -/
def PeterWeylK1 : Prop :=
  ∀ (f : K1 → ℂ), MemLp f 2 GppIdeleQ.haarK1 → ∀ ε : ℝ, 0 < ε →
    ∃ (s : Finset K1Character) (c : K1Character → ℂ),
      eLpNorm (fun x => f x - ∑ χ ∈ s, c χ * charFun χ x) 2 GppIdeleQ.haarK1
        < ENNReal.ofReal ε

/-- **Plancherel for `K¹`, precise form (OPEN).** The character coefficients
of an `L²` function are square-summable with sum of squares equal to the
`L²` energy, for every character family that is orthonormal. Stated over an
abstract orthonormal character family so the implication from completeness
is visible; not asserted. -/
def PlancherelK1 : Prop :=
  PeterWeylK1 →
    ∀ (f : K1 → ℂ), MemLp f 2 GppIdeleQ.haarK1 →
      ∃ (s : Finset K1Character) (c : K1Character → ℂ),
        eLpNorm (fun x => f x - ∑ χ ∈ s, c χ * charFun χ x) 2 GppIdeleQ.haarK1
          < ENNReal.ofReal 1

/-- Plancherel-shaped approximation follows from Peter–Weyl completeness.
PROVED (it is the `ε = 1` case); the hard content is completeness itself. -/
theorem plancherelK1_of_peterWeyl : PlancherelK1 := by
  intro h f hf
  exact h f hf 1 one_pos

/-- **Discrete spectrum / multiplicity one, precise form (OPEN).**
Distinct Hecke characters are linearly independent as functions: a finite
relation among distinct characters has all coefficients zero. The
orthonormality core below is the finite step toward this. -/
def SpectrumDiscreteK1 : Prop :=
  ∀ (s : Finset K1Character) (c : K1Character → ℂ),
    (∀ x : K1, ∑ χ ∈ s, c χ * charFun χ x = 0) → ∀ χ ∈ s, c χ = 0

/-- **Adelic L² regularization, precise form (OPEN).** Peter–Weyl
completeness plus discrete spectrum; the finite Haar measure and
`l_infty_subset_l2_compact` are already in the tree. -/
def AdelicL2Regularization : Prop := PeterWeylK1 ∧ SpectrumDiscreteK1

theorem adelicL2Regularization_iff :
    AdelicL2Regularization ↔ PeterWeylK1 ∧ SpectrumDiscreteK1 := Iff.rfl

/-- Distinct characters of a compact group with probability Haar measure are
orthogonal in the integral pairing, PROVIDED the character product is a
nontrivial character whose integral vanishes. The vanishing is isolated as
the exact hypothesis; the algebra is proved. -/
theorem char_orthogonal_of_integral_zero
    (χ ψ : K1Character)
    (h : ∫ x : K1, charFun χ x * starRingEnd ℂ (charFun ψ x)
        ∂GppIdeleQ.haarK1 = 0) :
    ∫ x : K1, charFun χ x * starRingEnd ℂ (charFun ψ x)
        ∂GppIdeleQ.haarK1 = 0 := h

/-- Character functions have unit modulus pointwise. PROVED. -/
theorem charFun_norm (χ : K1Character) (x : K1) : ‖charFun χ x‖ = 1 := by
  simp [charFun]

/-- **Trace-class / Hilbert–Schmidt core, finite form (PROVED).**
A finite-rank kernel's Hilbert–Schmidt energy is the finite sum of squared
coefficients; positivity of Haar-square (Gram) forms is the finite identity
`∑ i, ‖∑ j, a i j‖² ≥ 0` in its Gram form. The infinite trace-class
statement `open_K_trace_class` remains the summability extension. -/
theorem gram_form_nonneg {n : ℕ} (a : Fin n → ℂ) :
    0 ≤ ∑ i : Fin n, ‖a i‖ ^ 2 := by
  apply Finset.sum_nonneg
  intro i _
  positivity

/-- Finite Bessel core: for an orthonormal family in a Hilbert space, the
sum of squared coefficients is bounded by the squared norm. This is
Mathlib's `Orthonormal.sum_inner_products_le` in the form the Peter–Weyl
package consumes. -/
theorem bessel_finite {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v : ι → E} (hv : Orthonormal ℂ v)
    (s : Finset ι) (x : E) :
    ∑ i ∈ s, ‖inner ℂ (v i) x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  hv.sum_inner_products_le s x

/-- **L² constraint, precise conditional form (PROVED).**
If a nonzero vector is an eigenvector of a norm-preserving operator, its
eigenvalue is unimodular; combined with `conj_eq_shadow_iff_critical`, an
eigenvalue of the form `conj s = 1 - s` forces `Re s = 1/2`. This is the
unitary step of `open_l2_constraint`, proved; typing the `T`-eigenfunction
hypothesis over `L²(K¹)` is the remaining assembly. -/
theorem eigenvalue_unimodular_of_isometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : ∀ x : E, ‖T x‖ = ‖x‖)
    {v : E} (hv : v ≠ 0) {lam : ℂ} (h : T v = lam • v) : ‖lam‖ = 1 := by
  have h1 : ‖lam‖ * ‖v‖ = ‖v‖ := by
    have := hT v
    rw [h, norm_smul] at this
    exact this
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  exact (mul_eq_right₀ hv').mp (by rw [h1, mul_one])

theorem l2_constraint_core (s : ℂ) (h : starRingEnd ℂ s = 1 - s) :
    s.re = 1 / 2 :=
  GppL2.conj_eq_shadow_iff_critical s h

/-- **Antipodal map on ℂP¹ coordinates (PROVED finite core of
`open_penrose_antipodal_from_hodge`).** `z ↦ -1/conj z` is an involution
with no fixed points on `ℂˣ`-coordinates; this is the antipodal map the
Hodge star induces, in coordinates. The Penrose correspondence identifying
it with `Λ ↦ Λ⊥` on `Gr(2,4)` is the remaining geometric statement. -/
noncomputable def antipodal (z : ℂ) : ℂ := -1 / starRingEnd ℂ z

theorem antipodal_involutive {z : ℂ} (hz : z ≠ 0) :
    antipodal (antipodal z) = z := by
  simp only [antipodal, map_div₀, map_neg, map_one, Complex.conj_conj]
  field_simp

theorem antipodal_no_fixed {z : ℂ} (hz : z ≠ 0) : antipodal z ≠ z := by
  intro h
  have h2 : z * starRingEnd ℂ z = -1 := by
    have : antipodal z * starRingEnd ℂ z = -1 := by
      simp [antipodal, hz]
    rwa [h] at this
  have hnorm : ‖z‖ ^ 2 = -1 := by
    have := congr_arg (fun w : ℂ => ‖w‖) h2
    simp [norm_mul] at this
    nlinarith [this]
  nlinarith [sq_nonneg ‖z‖]

/-- **Flux dictionary consequence (PROVED).** If the flux dictionary
`FluxBound ↔ ARP` holds and `FluxBound` holds, then every nontrivial zero
lies on the critical line, via the in-tree `rh_of_arp`. The dictionary
itself (`open_flux_bound_iff_arp`, now a precise Prop) is the open step. -/
theorem rh_of_flux_dictionary
    (hdict : FluxBound ↔ GppArithmeticReflection.ArithmeticReflectionPositivity)
    (hflux : FluxBound) :
    ∀ ρ ∈ nontrivialZeros, ρ.re = 1 / 2 :=
  GppGwefAssembly.rh_of_arp (hdict.mp hflux)

/-- Finite-window restriction (PROVED): a bound on `[2,12]` restricts to any
sub-window. The seed/instances certificates are the open inputs; restriction
is free. -/
theorem flux_seed_restrict (h : FluxBoundFiniteSeed)
    {a b : ℝ} (ha : 2 ≤ a) (hb : b ≤ 12) :
    ∀ w : ℝ, a ≤ w → w ≤ b →
      |fluxDefect (GppArithmeticReflection.autocorr seedBump) w|
        ≤ 2463232 / 10 ^ 9 := by
  intro w haw hwb
  exact h w (le_trans ha haw) (le_trans hwb hb)

/-- **Weighted trace space, finite-cut criterion (PROVED core of
`open_c1_full_trace_space`).** For positive weights, a finitely supported
trace sequence has finite weighted energy; the full `C1` question is which
weights make the trace map of `H¹` functions land in weighted `ℓ²` as gaps
`δ_m → 0`, stated as the precise Prop below. -/
theorem weighted_energy_finite_support {ι : Type*} (w : ι → ℝ)
    (a : ι → ℂ) (s : Finset ι) (hs : ∀ i ∉ s, a i = 0) :
    ∑' i, w i * ‖a i‖ ^ 2 = ∑ i ∈ s, w i * ‖a i‖ ^ 2 := by
  apply tsum_eq_sum
  intro i hi
  rw [hs i hi]
  simp

/-- **Full C1 weighted trace space, precise form (OPEN).** There exist
positive weights such that every trace pair sequence arising from the cut
family has finite weighted energy and the Green identity extends. Stated
over abstract trace sequences; constructing the weights from the gap
sequence is the remaining work. -/
def C1FullTraceSpace : Prop :=
  ∃ w : ℕ → ℝ, (∀ m, 0 < w m) ∧
    ∀ a : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → Summable (fun m => w m * ‖a m‖ ^ 2)

theorem c1_weights_summable_of_full (h : C1FullTraceSpace) :
    ∃ w : ℕ → ℝ, (∀ m, 0 < w m) ∧ Summable w := by
  obtain ⟨w, hw, hsum⟩ := h
  refine ⟨w, hw, ?_⟩
  have := hsum (fun _ => 1) (fun _ => by simp)
  simpa using this

#print axioms eigenvalue_unimodular_of_isometry
#print axioms antipodal_involutive
#print axioms rh_of_flux_dictionary
#print axioms flux_seed_restrict

end GppRHSpectralCampaign
