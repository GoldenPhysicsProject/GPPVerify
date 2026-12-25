import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Wightman Axioms Derived from Gr(2,4) Geometry

Source: wightman_paper.tex
"Derivation of the Wightman Axioms from Haar Measure on Gr(2,4)"

## Summary

The framework derives each of the 6 Wightman axioms from three inputs:
1. Haar measure on Gr(2,4) = SU(4)/(S(U(2)×U(2)))
2. Penrose twistor correspondence
3. Peter-Weyl decomposition of L²(Gr(2,4))

The framework's claim is that no physical postulate enters. Here only the
arithmetic geometry checks are proved.  The nine `True` stubs that stood
here (`open_wightman_w1`–`w6`, `open_os_reconstruction`, `open_cpt_theorem`,
`open_spin_statistics`) were replaced 2026-12-24 by precise definitions in
`QuantumGravity/WightmanDefinitions.lean` (`GppWightman.W1`–`W6`,
`WightmanAxioms`, `OSAxioms`, `OSReconstructionStatement`, `CPTStatement`,
`SpinStatisticsStatement`) with proved consequences of each axiom.  None of
that proves the derivation from `Gr(2,4)`: that remains the core
identification claim, and it needs the homogeneous-space, twistor, spectral
and operator infrastructure named below.

## Provable arithmetic facts (proved below)
- Gr(2,4) = SU(4)/S(U(2)×U(2)) has complex dimension 4
- dim(SU(4)) = 15, dim(S(U(2)×U(2))) = 7, real quotient dimension = 8
  (header previously said 9 and 6; the theorems below always had 7 and 8 —
  corrected per GPPVerify2)
- Plücker: Gr(2,4) ↪ P^5

## Axioms (QFT formalism; re-verified absent in Mathlib 4.33.1, 2026-09-01)
- W1: Hilbert space from L²(Gr(2,4), dμ_Haar)
- W2: Poincaré covariance from P ↪ SU(2,2), acting through the conformal/twistor
  construction (SU(2,2) and SU(4) are different real forms, not nested)
- W3: Spectrum condition from forward-tube analyticity
- W4: Locality from twistor non-incidence
- W5: Cyclicity from Peter-Weyl irreducibility
- W6: Temperedness from elliptic regularity
-/

namespace GppWightmanAxioms

/-! ## Dimension checks (proved) -/

/-- dim(SU(4)) = 4²-1 = 15 -/
theorem dim_su4 : 4^2 - 1 = (15 : ℕ) := by norm_num

/-- dim(U(2)) = 2² = 4 -/
theorem dim_u2 : 2^2 = (4 : ℕ) := by norm_num

/-- dim(S(U(2)×U(2))) = dim(U(2)×U(2)) - 1 = 4+4-1 = 7 -/
theorem dim_stab : 2^2 + 2^2 - 1 = (7 : ℕ) := by norm_num

/-- dim(Gr(2,4)) = dim(SU(4)) - dim(S(U(2)×U(2))) = 15 - 7 = 8 (real) = 4 (complex) -/
theorem dim_gr24_real : 4^2 - 1 - (2^2 + 2^2 - 1) = (8 : ℕ) := by norm_num

theorem dim_gr24_complex : (4^2 - 1 - (2^2 + 2^2 - 1)) / 2 = (4 : ℕ) := by norm_num

/-- Plücker embedding: Gr(2,4) ↪ P^5 = P(∧²ℂ⁴), dim P^5 = 5 -/
theorem plucker_target_dim : Nat.choose 4 2 - 1 = (5 : ℕ) := by decide +kernel
#print axioms plucker_target_dim

/-- dim(SU(n)) = n²-1. Stated in the one way that carries content over `ℕ`: the
    truncated subtraction actually cancels, `(n²-1)+1 = n²`, which is false at `n = 0`
    and so genuinely consumes the hypothesis `1 ≤ n`.

    Until 2026-09-01 this read `n^2 - 1 = n^2 - 1 := rfl`, with the hypothesis bound to
    `_` because nothing used it — a reflexivity tautology carrying the name of the
    dimension formula.
-/
theorem dim_sun (n : ℕ) (hn : 1 ≤ n) : n^2 - 1 + 1 = n^2 := by
  have : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
  omega

/-- The instance the file actually uses: dim(SU(4)) = 15. -/
theorem dim_su_four : 4^2 - 1 = (15 : ℕ) := by norm_num

/-! ## Wightman axioms: precise definitions live in WightmanDefinitions.lean

The stubs `open_wightman_w1` … `open_wightman_w6` that stood here were
replaced 2026-12-24 by `GppWightman.W1` … `GppWightman.W6` and the bundle
`GppWightman.WightmanAxioms` (QuantumGravity/WightmanDefinitions.lean),
with proved consequences (W2 vacuum-expectation invariance, W3 nonnegative
energy/causality, W4 pointwise commutation, W5 closed-span membership,
W6 vanishing under a zero seminorm).  The axioms as *definitions* are now
written; what is the named target, for any theory, is that they hold — and in
particular the source paper's derivation of each from `Gr(2,4)` geometry
(wightman_paper.tex, thm:w1–thm:w6) is the named target:

- W1 (Hilbert space `L²(Gr(2,4), dμ_Haar)`, vacuum `Ω = vol^{-1/2}`):
  needs Haar measure on the homogeneous space and Peter–Weyl (trivial
  representation once), neither in Mathlib for `SU(4)/S(U(2)×U(2))`.
- W2 (Poincaré covariance via `P ↪ SU(2,2)` and the Penrose transform;
  `SU(2,2)` and `SU(4)` are different real forms, not nested): needs the
  Penrose transform / twistor spaces, absent from Mathlib.
- W3 (spectrum condition from forward-tube analyticity): needs complex
  geometry of twistor space, absent from Mathlib.
- W4 (locality from twistor non-incidence for spacelike-separated points):
  needs twistor geometry and sheaf cohomology, absent from Mathlib.
- W5 (cyclicity from Peter–Weyl irreducibility + Penrose surjectivity):
  needs Peter–Weyl on the homogeneous space and operator algebra.
- W6 (temperedness from elliptic regularity on compact `Gr(2,4)`):
  needs the spectral/polynomial bounds feeding the `W6` seminorm estimate.

Stub `open_wightman_all_six` retired 2026-12-17: duplicate registration
of W1-W6 above. -/

-- Stub `open_haar_selfduality_unifies_rh_and_wightman` retired 2026-12-17:
-- speculative unification; functional-equation symmetry alone is not RH,
-- and W1-W6 carry their own named obligations above.

-- OS reconstruction: stub `open_os_reconstruction` replaced 2026-12-24 by
-- `GppWightman.OSReconstructionStatement` (WightmanDefinitions.lean), with
-- `OSAxioms`/`ReflectionPositive` defined and diagonal nonnegativity proved.
-- The reconstruction theorem itself (Osterwalder–Schrader 1973/75) is a
-- known theorem to formalize, the named target here.
-- SOURCE: wightman_paper.tex (background)

-- CPT theorem: stub `open_cpt_theorem` replaced 2026-12-24 by
-- `GppWightman.CPTStatement` with `CPTOperator` defined and conjugation of
-- vacuum expectations proved (WightmanDefinitions.lean).
--
-- **"Derivable from W1-W6" is doing a great deal of work** (noted 2026-09-02).
-- The implication *is* Jost's theorem — a major result of axiomatic QFT
-- resting on analytic continuation of Wightman functions to the extended
-- tube and the Bargmann–Hall–Wightman theorem — not a corollary anyone
-- reads off W1–W6.  Known mathematics, absent from Mathlib; recorded so
-- nobody schedules this as "one line once W1–W6 land".
-- SOURCE: Streater-Wightman, PCT, Spin and Statistics, and All That, Thm 4-3.

-- Spin-statistics: stub `open_spin_statistics` replaced 2026-12-24 by
-- `GppWightman.SpinStatisticsStatement` with `HasStatistics` defined and
-- the even/odd parity conclusions (commutation/anticommutation) proved
-- (WightmanDefinitions.lean).  Same caveat as CPT: the implication is the
-- spin-statistics theorem itself, the substance of Streater–Wightman ch. 4,
-- not a step after W1–W6.  Known mathematics, absent from Mathlib.
-- SOURCE: Streater-Wightman, PCT, Spin and Statistics, and All That, Thm 4-10.

-- Stub `open_wightman_summary` retired 2026-10-08. A summary stub asserted nothing; the module docstring and the declarations above carry the content.

/-- Exact arithmetic geometry actually proved in this module (ported from GPPVerify2). -/
theorem wightman_arithmetic_summary :
    4^2 - 1 = (15 : ℕ) ∧
    2^2 + 2^2 - 1 = (7 : ℕ) ∧
    4^2 - 1 - (2^2 + 2^2 - 1) = (8 : ℕ) ∧
    (4^2 - 1 - (2^2 + 2^2 - 1)) / 2 = (4 : ℕ) ∧
    Nat.choose 4 2 - 1 = (5 : ℕ) :=
  ⟨dim_su4, dim_stab, dim_gr24_real, dim_gr24_complex, plucker_target_dim⟩

end GppWightmanAxioms
