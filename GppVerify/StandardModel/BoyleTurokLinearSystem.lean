/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Muse Spark)
-/
import Mathlib.Tactic
import GppVerify.StandardModel.PrimePatiSalamSpectrum

/-!
# T4: the Boyle--Turok linear system, exact rational arithmetic

Touchstone target T4 (bridge Week 29 archive, 2026-12-16): on top of the counts in
`StandardModel/PrimePatiSalamSpectrum.lean`, formalize the conditional arithmetic of the
Boyle--Turok anomaly system exactly. With the gauge count fixed at `n₁ = 12` and the named
hypotheses in the statement (Standard Model gauge group, emergent Higgs, FT dimension-zero
scalars, free-field one-loop anomaly coefficients as a stated table), the system
`a = c = vacuum = 0` in the unknowns `n_{1/2}` (Weyl fermions) and `n₀′` (dimension-zero
scalars) has the unique solution `n_{1/2} = 48`, `n₀′ = 36`, with the overdetermined
consistency (three equations, two unknowns once `n₁` is fixed) as the named nontrivial
content. `36` is solved for, not derived from `Gr(2,4)`; the `Gr(2,4)` origin stays a
separate named conjecture and no geometric claim is attached to this module.

## The coefficient table (named hypothesis data)

The equations are not in the tree before this module: `PrimePatiSalamSpectrum` carries the
spectrum counts and `CelestialHolography/Link6` carries the Boyle--Turok conclusion
`c_{4D}^Weyl = 0 → n_gen = 3` as an explicit hypothesis. So the free-field one-loop table is
stated here exactly, as definitions, and every theorem below is conditional on it in the
visible sense that the table is what `aCoeff`, `cCoeff` and `vacuumCoeff` are:

| field                        | `a`      | `c`     | vacuum weight |
|------------------------------|----------|---------|---------------|
| FT dimension-zero scalar     | `-7/90`  | `-1/15` | `+2`          |
| Weyl fermion                 | `11/720` | `1/40`  | `-2`          |
| gauge vector                 | `31/180` | `1/10`  | `+2`          |
| real Higgs scalar (if fund.) | `1/360`  | `1/120` | `+1`          |

The vacuum weight is the helicity supertrace count (bosonic minus fermionic on-shell
degrees). The emergent-Higgs hypothesis is the equation `nHiggs = 0`: the Higgs doublet is
not a fundamental field in the count, so its row contributes nothing. That hypothesis is
load-bearing, not decorative: `no_solution_with_fundamental_higgs` proves the three
equations are inconsistent at `n₁ = 12` if a fundamental Higgs doublet (`nHiggs = 4` real
scalars) is counted. The Standard Model gauge hypothesis is `n₁ = 8 + 3 + 1`
(`SU(3) × SU(2) × U(1)`), i.e. `n₁ = 12`.

## What is proved

* `solution_satisfies_system`: `(n₀′, n_{1/2}, n₁, nHiggs) = (36, 48, 12, 0)` satisfies
  `a = c = vacuum = 0`, by exact rational arithmetic.
* `unique_solution`: any rational solution at `n₁ = 12`, `nHiggs = 0` is that one.
* `overdetermined_consistency`: the named nontrivial content. Each *pair* of the three
  equations already forces `(48, 36)`, and the third equation then holds automatically;
  three equations in two unknowns are consistent, and no pair is redundant for the
  uniqueness (each pair's solution is the same point).
* `solution_of_hypotheses`: the same conclusion from the bundled named hypotheses
  `BoyleTurokHypotheses`.
* `generations_eq_three`: `48` Weyl fermions at the `16` Weyl slots per chiral family
  proved in `PrimePatiSalamSpectrum.chiral_family_dimension` is `3` generations.
* `no_solution_with_fundamental_higgs`: the falsifier for the emergent-Higgs hypothesis
  inside this arithmetic: with `nHiggs = 4` the system has no rational solution at all.

Scope. This is exact linear algebra over `ℚ` conditional on the stated table and the named
hypotheses. It proves nothing about whether the dimension-zero scalars exist, whether the
Higgs is emergent, or where `36` comes from geometrically.
-/

namespace GppBoyleTurok

/-- The `a` trace-anomaly coefficient as a linear form in the field counts, with the
free-field one-loop table stated in the module header: dimension-zero scalar `-7/90`,
Weyl fermion `11/720`, gauge vector `31/180`, real Higgs scalar `1/360`. -/
def aCoeff (n0' nHalf n1 nHiggs : ℚ) : ℚ :=
  (-7 / 90) * n0' + (11 / 720) * nHalf + (31 / 180) * n1 + (1 / 360) * nHiggs

/-- The `c` trace-anomaly coefficient as a linear form in the field counts, with the
free-field one-loop table stated in the module header: dimension-zero scalar `-1/15`,
Weyl fermion `1/40`, gauge vector `1/10`, real Higgs scalar `1/120`. -/
def cCoeff (n0' nHalf n1 nHiggs : ℚ) : ℚ :=
  (-1 / 15) * n0' + (1 / 40) * nHalf + (1 / 10) * n1 + (1 / 120) * nHiggs

/-- The vacuum (helicity supertrace) count as a linear form in the field counts:
dimension-zero scalar `+2`, Weyl fermion `-2`, gauge vector `+2`, real Higgs scalar `+1`. -/
def vacuumCoeff (n0' nHalf n1 nHiggs : ℚ) : ℚ :=
  2 * n0' - 2 * nHalf + 2 * n1 + nHiggs

/-- The named hypotheses of target T4, bundled: the field counts, the Standard Model gauge
count `n₁ = 8 + 3 + 1`, the emergent-Higgs equation `nHiggs = 0`, and the three anomaly
equations `a = c = vacuum = 0` for the stated coefficient table. -/
structure BoyleTurokHypotheses where
  /-- Number of FT dimension-zero scalars, `n₀′`. -/
  n0' : ℚ
  /-- Number of Weyl fermions, `n_{1/2}`. -/
  nHalf : ℚ
  /-- Number of gauge vectors, `n₁`. -/
  n1 : ℚ
  /-- Number of fundamental real Higgs scalars. -/
  nHiggs : ℚ
  /-- Standard Model gauge group `SU(3) × SU(2) × U(1)`: `n₁ = 8 + 3 + 1`. -/
  sm_gauge_group : n1 = 8 + 3 + 1
  /-- Emergent Higgs: no fundamental Higgs scalar is counted. -/
  emergent_higgs : nHiggs = 0
  /-- The `a` anomaly vanishes. -/
  a_eq_zero : aCoeff n0' nHalf n1 nHiggs = 0
  /-- The `c` anomaly vanishes. -/
  c_eq_zero : cCoeff n0' nHalf n1 nHiggs = 0
  /-- The vacuum count vanishes. -/
  vacuum_eq_zero : vacuumCoeff n0' nHalf n1 nHiggs = 0

/-- The Standard Model gauge count is `12`. -/
theorem gauge_count_twelve : (8 : ℚ) + 3 + 1 = 12 := by norm_num

/-- The point `(n₀′, n_{1/2}) = (36, 48)` at `n₁ = 12`, `nHiggs = 0` satisfies all three
equations `a = c = vacuum = 0`, by exact rational arithmetic. -/
theorem solution_satisfies_system :
    aCoeff 36 48 12 0 = 0 ∧ cCoeff 36 48 12 0 = 0 ∧ vacuumCoeff 36 48 12 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [aCoeff, cCoeff, vacuumCoeff]

/-- Uniqueness: at `n₁ = 12` with an emergent Higgs (`nHiggs = 0`), the system
`a = c = vacuum = 0` has the unique rational solution `n_{1/2} = 48`, `n₀′ = 36`. -/
theorem unique_solution {n0' nHalf : ℚ}
    (ha : aCoeff n0' nHalf 12 0 = 0)
    (hc : cCoeff n0' nHalf 12 0 = 0)
    (_hv : vacuumCoeff n0' nHalf 12 0 = 0) :
    nHalf = 48 ∧ n0' = 36 := by
  simp only [aCoeff, cCoeff, vacuumCoeff] at ha hc _hv
  constructor <;> linarith

/-- **Overdetermined consistency**, the named nontrivial content of T4: three equations in
two unknowns (once `n₁ = 12` is fixed and the Higgs is emergent), and each pair of
equations already forces the same point `(n_{1/2}, n₀′) = (48, 36)`, with the remaining
equation then holding automatically. The system is consistent, and consistently so from
every pair. -/
theorem overdetermined_consistency {n0' nHalf : ℚ} :
    (aCoeff n0' nHalf 12 0 = 0 → cCoeff n0' nHalf 12 0 = 0 →
      nHalf = 48 ∧ n0' = 36 ∧ vacuumCoeff n0' nHalf 12 0 = 0) ∧
    (aCoeff n0' nHalf 12 0 = 0 → vacuumCoeff n0' nHalf 12 0 = 0 →
      nHalf = 48 ∧ n0' = 36 ∧ cCoeff n0' nHalf 12 0 = 0) ∧
    (cCoeff n0' nHalf 12 0 = 0 → vacuumCoeff n0' nHalf 12 0 = 0 →
      nHalf = 48 ∧ n0' = 36 ∧ aCoeff n0' nHalf 12 0 = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h1 h2 <;>
    simp only [aCoeff, cCoeff, vacuumCoeff] at h1 h2 ⊢ <;>
    refine ⟨by linarith, by linarith, by linarith⟩

/-- The conclusion of T4 from the bundled named hypotheses: the Standard Model gauge
count, the emergent Higgs, and `a = c = vacuum = 0` for the stated table force
`n_{1/2} = 48` and `n₀′ = 36`. -/
theorem solution_of_hypotheses (h : BoyleTurokHypotheses) :
    h.nHalf = 48 ∧ h.n0' = 36 := by
  have hn1 : h.n1 = 12 := by rw [h.sm_gauge_group]; norm_num
  have ha := h.a_eq_zero
  have hc := h.c_eq_zero
  have hv := h.vacuum_eq_zero
  rw [hn1, h.emergent_higgs] at ha hc hv
  exact unique_solution ha hc hv

/-- `48` Weyl fermions is three generations: one chiral Pati--Salam family has the `16`
Weyl slots proved in `PrimePatiSalamSpectrum.chiral_family_dimension`, and `48 / 16 = 3`. -/
theorem generations_eq_three {nHalf : ℚ} (h : nHalf = 48) :
    nHalf / 16 = 3 ∧ (48 : ℕ) = 3 * (4 * 2 + 4 * 2) := by
  have h16 := GppPrimePatiSalamSpectrum.chiral_family_dimension
  refine ⟨by rw [h]; norm_num, by rw [h16]⟩

/-- The emergent-Higgs hypothesis is essential inside this arithmetic: if a fundamental
Higgs doublet is counted (`nHiggs = 4` real scalars) at `n₁ = 12`, the three equations
`a = c = vacuum = 0` have no rational solution at all. The overdetermined system is
consistent exactly in the emergent case. -/
theorem no_solution_with_fundamental_higgs {n0' nHalf : ℚ}
    (ha : aCoeff n0' nHalf 12 4 = 0)
    (hc : cCoeff n0' nHalf 12 4 = 0)
    (hv : vacuumCoeff n0' nHalf 12 4 = 0) :
    False := by
  simp only [aCoeff, cCoeff, vacuumCoeff] at ha hc hv
  linarith

end GppBoyleTurok

#print axioms GppBoyleTurok.solution_satisfies_system
#print axioms GppBoyleTurok.unique_solution
#print axioms GppBoyleTurok.overdetermined_consistency
#print axioms GppBoyleTurok.solution_of_hypotheses
#print axioms GppBoyleTurok.generations_eq_three
#print axioms GppBoyleTurok.no_solution_with_fundamental_higgs
