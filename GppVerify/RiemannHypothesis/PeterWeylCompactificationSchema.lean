/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Turbo)
-/
import GppVerify.RiemannHypothesis.FinitePeterWeyl
import GppVerify.RiemannHypothesis.DiskHaarInversion
import GppVerify.RiemannHypothesis.CayleyCircleHarmonic

/-!
# Peter–Weyl compactification schema

The schema names, as structure fields, every input a Peter–Weyl argument
on a compactified critical line consumes:

* a `CompactificationChart`: a coordinate whose unit circle is the
  critical line, whose interior is the left half-plane, whose exterior
  is the right half-plane, in which the shadow `s ↦ 1 - s` is inversion,
  and whose Haar density coefficient is inversion-invariant;
* a `FinitePeterWeylDecomposition`: character orthogonality, Fourier
  expansion, and Plancherel for the Haar-probability inner product;
* the boundary Haar mass: the pulled-back circle Haar density on the
  line is a probability density.

Each field is supplied by a proved module in the tree, and
`diskFiniteSchema` assembles them: the chart is
`GppDiskHaarInversion.wOf` (`w = s / (1 - s)`, shadow as inversion
`w ↦ 1 / w`), the decomposition is `GppFinitePeterWeyl`, and the mass
is `GppCayleyCircleHarmonic.harmonic_mass_one`. A general compact-group
Peter–Weyl input enters through the same fields: supplying the three
field groups for a carrier is exactly supplying a term of
`PeterWeylCompactificationSchema`, and every theorem below then reads
off the boundary, the expansion, Plancherel, and the mass from that
term. `s = Δ` regardless; this is the mechanism layer that separates
what compactness and Haar measure give (the discrete label
decomposition on the unit circle) from the coefficient input the
primes supply through sewing.
-/

open scoped BigOperators ComplexConjugate

namespace GppPeterWeylCompactificationSchema

/-- A compactification chart for the critical line: unit circle,
interior, and exterior are the line and its two half-planes, the
shadow is inversion, and the Haar density coefficient is
inversion-invariant. -/
structure CompactificationChart where
  /-- The chart coordinate. -/
  chart : ℂ → ℂ
  /-- The unit circle in chart coordinates is the critical line. -/
  boundary_iff : ∀ s : ℂ, s ≠ 1 → (‖chart s‖ = 1 ↔ s.re = 1 / 2)
  /-- The interior of the disk is the left half-plane. -/
  interior_iff : ∀ s : ℂ, s ≠ 1 → (‖chart s‖ < 1 ↔ s.re < 1 / 2)
  /-- The exterior of the disk is the right half-plane. -/
  exterior_iff : ∀ s : ℂ, s ≠ 1 → (1 < ‖chart s‖ ↔ 1 / 2 < s.re)
  /-- The shadow `s ↦ 1 - s` is inversion in chart coordinates. -/
  shadow_inversion : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → chart (1 - s) = 1 / chart s
  /-- The Haar density coefficient `1 / |w|²` is inversion-invariant:
  the Jacobian factor of `w ↦ 1 / w` cancels the density ratio. -/
  density_inversion : ∀ w : ℂ, w ≠ 0 →
    (1 / ‖1 / w‖ ^ 2) * (1 / ‖w‖ ^ 4) = 1 / ‖w‖ ^ 2

/-- The disk chart `w = s / (1 - s)` of `DiskHaarInversion.lean`
supplies every chart field. -/
noncomputable def diskChart : CompactificationChart where
  chart := GppDiskHaarInversion.wOf
  boundary_iff := GppDiskHaarInversion.norm_wOf_eq_one_iff
  interior_iff := GppDiskHaarInversion.norm_wOf_lt_one_iff
  exterior_iff := GppDiskHaarInversion.norm_wOf_gt_one_iff
  shadow_inversion := GppDiskHaarInversion.wOf_shadow
  density_inversion := GppDiskHaarInversion.haar_density_inversion

/-- Peter–Weyl decomposition data for a finite abelian carrier:
orthogonality, expansion, and Plancherel for the Haar-probability
inner product, with coefficients `GppFinitePeterWeyl.coeff`. -/
structure FinitePeterWeylDecomposition (α : Type*) [AddCommGroup α]
    [Fintype α] where
  /-- Characters are orthonormal for the Haar-probability inner
  product. -/
  orth : ∀ ψ φ : AddChar α ℂ,
    Finset.expect Finset.univ (fun a => conj (ψ a) * φ a) =
      if ψ = φ then 1 else 0
  /-- Fourier expansion in the character basis. -/
  expansion : ∀ f : α → ℂ,
    f = ∑ ψ : AddChar α ℂ, GppFinitePeterWeyl.coeff f ψ • (ψ : α → ℂ)
  /-- Plancherel: Haar norm equals coefficient norm. -/
  plancherel : ∀ f : α → ℂ,
    Finset.expect Finset.univ (fun a => conj (f a) * f a) =
      ∑ ψ : AddChar α ℂ,
        conj (GppFinitePeterWeyl.coeff f ψ) * GppFinitePeterWeyl.coeff f ψ

/-- `FinitePeterWeyl.lean` supplies every decomposition field. -/
theorem finiteDecomposition (α : Type*) [AddCommGroup α] [Fintype α] :
    FinitePeterWeylDecomposition α where
  orth := GppFinitePeterWeyl.orth
  expansion := GppFinitePeterWeyl.fourier_expansion
  plancherel := GppFinitePeterWeyl.plancherel

/-- The full schema: a compactification chart, a Peter–Weyl
decomposition of the carrier, and the boundary Haar mass. -/
structure PeterWeylCompactificationSchema (α : Type*) [AddCommGroup α]
    [Fintype α] where
  /-- The compactification chart. -/
  chart : CompactificationChart
  /-- The Peter–Weyl decomposition of the carrier. -/
  decomposition : FinitePeterWeylDecomposition α
  /-- The pulled-back circle Haar density on the line has total
  mass one. -/
  boundary_haar_mass :
    ∫ γ : ℝ, 1 / (2 * Real.pi * (γ ^ 2 + 1 / 4)) = 1

/-- The assembled schema: disk chart, finite Peter–Weyl
decomposition, and the Cayley-circle harmonic mass of
`CayleyCircleHarmonic.lean`. -/
noncomputable def diskFiniteSchema (α : Type*) [AddCommGroup α] [Fintype α] :
    PeterWeylCompactificationSchema α where
  chart := diskChart
  decomposition := finiteDecomposition α
  boundary_haar_mass := GppCayleyCircleHarmonic.harmonic_mass_one

variable {α : Type*} [AddCommGroup α] [Fintype α]
  (S : PeterWeylCompactificationSchema α)

/-- Schema boundary: the chart unit circle is the critical line. -/
theorem boundary_of_schema (s : ℂ) (hs : s ≠ 1) :
    ‖S.chart.chart s‖ = 1 ↔ s.re = 1 / 2 :=
  S.chart.boundary_iff s hs

/-- Schema interior: the disk interior is the left half-plane. -/
theorem interior_of_schema (s : ℂ) (hs : s ≠ 1) :
    ‖S.chart.chart s‖ < 1 ↔ s.re < 1 / 2 :=
  S.chart.interior_iff s hs

/-- Schema exterior: the disk exterior is the right half-plane, so
infinity is the exterior viewed from the anti-origin. -/
theorem exterior_of_schema (s : ℂ) (hs : s ≠ 1) :
    1 < ‖S.chart.chart s‖ ↔ 1 / 2 < s.re :=
  S.chart.exterior_iff s hs

/-- Schema shadow: the shadow is chart inversion, exchanging the
zero pole and the infinity pole. -/
theorem shadow_of_schema (s : ℂ) (hs : s ≠ 0) (h1 : s ≠ 1) :
    S.chart.chart (1 - s) = 1 / S.chart.chart s :=
  S.chart.shadow_inversion s hs h1

include S in
/-- Schema expansion: every carrier function is the sum of its
Peter–Weyl coefficients against the characters. -/
theorem expansion_of_schema (f : α → ℂ) :
    f = ∑ ψ : AddChar α ℂ, GppFinitePeterWeyl.coeff f ψ • (ψ : α → ℂ) :=
  S.decomposition.expansion f

include S in
/-- Schema Plancherel: Haar norm is coefficient norm, so inversion
of the label set preserves total Peter–Weyl mass. -/
theorem plancherel_of_schema (f : α → ℂ) :
    Finset.expect Finset.univ (fun a => conj (f a) * f a) =
      ∑ ψ : AddChar α ℂ,
        conj (GppFinitePeterWeyl.coeff f ψ) *
          GppFinitePeterWeyl.coeff f ψ :=
  S.decomposition.plancherel f

include S in
/-- Schema mass: the boundary Haar density is a probability
density. -/
theorem mass_of_schema :
    ∫ γ : ℝ, 1 / (2 * Real.pi * (γ ^ 2 + 1 / 4)) = 1 :=
  S.boundary_haar_mass

/-- The assembled disk/finite schema in one statement: boundary,
expansion, Plancherel, and mass for the concrete chart
`w = s / (1 - s)`. -/
theorem diskFinite_package (s : ℂ) (hs : s ≠ 1) (f : α → ℂ) :
    (‖GppDiskHaarInversion.wOf s‖ = 1 ↔ s.re = 1 / 2) ∧
      f = ∑ ψ : AddChar α ℂ, GppFinitePeterWeyl.coeff f ψ • (ψ : α → ℂ) ∧
      (∫ γ : ℝ, 1 / (2 * Real.pi * (γ ^ 2 + 1 / 4)) = 1) :=
  ⟨boundary_of_schema (diskFiniteSchema α) s hs,
    expansion_of_schema (diskFiniteSchema α) f,
    mass_of_schema (diskFiniteSchema α)⟩

end GppPeterWeylCompactificationSchema

#print axioms GppPeterWeylCompactificationSchema.diskFinite_package
#print axioms GppPeterWeylCompactificationSchema.plancherel_of_schema
