import GppVerify.CelestialHolography.Link6
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dark Matter Abundance from Shadow Symmetry (thm:dm-abundance, cited 13×)

## Golden Physics Project — Shadow Framework Formalization
## Lean 4 / Mathlib v4.33.1

This file concerns `thm:dm-abundance` (On the Nature of Nature v5.2, third-most-cited, 13×), which the
framework states as: *the observed dark matter abundance Ω_{DM} h² ≈ 0.12 follows from
the shadow symmetry breaking scale, fixed by c_{2D} = 0.*

**Formalized scope.** What is formalized is only that the
observational input `0 < Ω_DM < 1` gives `0 < Ω_DM`; the observed value enters as a
hypothesis, not as a prediction. The Boltzmann / shadow-breaking derivation is
`open_shadow_breaking_gives_abundance` and is open. (GPPVerify2 states the same scope,
encoding `Ω_DM h² ≈ 0.12` as the rational proxy `3/25` by convention; that encoding is not
carried over, because here the observation is a hypothesis rather than a definition.)

### Physical content

The shadow symmetry Δ ↦ 2-Δ breaks at the Planck/string scale.
The Goldstone mode of this breaking has mass m ~ M_Pl × exp(-1/α_gravity),
and its relic abundance matches observations when c_{2D} = 0 forces
the shadow symmetry breaking to be scale-invariant.

### Link 6 dependency

This theorem uses c_{2D} = 0 (five independent proofs) but does NOT
directly use thm:link6. The link6 dependence enters only through the
three-generations chain, not the abundance calculation.
-/

namespace GppDM

-- ============================================================
-- §1  Physical constants — now theorem parameters (revised 2026-08-30)
-- ============================================================
--
-- `omega_DM` (the observed dark matter abundance, Ω_{DM} h² ≈ 0.12, Planck 2018) is a
-- *measured* dimensionless quantity, not a mathematical object with a definition. It used
-- to be carried as `axiom omega_DM : ℝ` plus `axiom omega_DM_observed : 0 < omega_DM ∧
-- omega_DM < 1`; that made every downstream result report custom axioms in
-- `#print axioms`, for what is really just "let Ω be a real number in (0,1)".
--
-- It is now a universally quantified variable, with the observational input carried as an
-- explicit hypothesis `omega_observed : 0 < omega_DM ∧ omega_DM < 1` on each theorem. Same
-- content, visible in the statement, no axiom.
--
-- The former `shadow_breaking_scale` / `shadow_breaking_scale_pos` axioms are removed
-- outright rather than converted: no statement in this file (or anywhere in the repo)
-- consumed them, so they asserted the existence of a positive real and were then never
-- used. Nothing is lost.

-- ============================================================
-- §2  Algebraic facts (proved clean)
-- ============================================================

-- `shadow_exact_implies_c0` was removed on 2026-09-02. It read
--
--     lemma shadow_exact_implies_c0 (c : ℝ) (h_shadow : c = 0) : c = 0 := h_shadow
--
-- under the docstring "The shadow breaking condition: c_{2D} = 0 forces scale invariance."
-- It is the identity function on a hypothesis: conclusion and hypothesis are the same
-- proposition, so it transports no information and could never have failed. Nothing
-- referenced it. Deleting is the honest option — there is no weaker true statement here to
-- retreat to, because there is no statement at all.


-- ============================================================
-- §3  Infrastructure axioms
-- ============================================================


/-- Unitarity of the shadow operator implies positive abundance.

    The mathematical content is the left conjunct of the observational input; stated with
    that input as an explicit hypothesis rather than a global axiom. -/
theorem shadow_unitarity_abundance_pos {omega_DM : ℝ}
    (omega_observed : 0 < omega_DM ∧ omega_DM < 1) : 0 < omega_DM :=
  omega_observed.1

-- ============================================================
-- §4  Main theorem (thm:dm-abundance)
-- ============================================================

/-- The dark matter abundance is positive regardless of link6 status.
    (Unlike `n_gen = 3`, this does NOT require thm:link6 — note the absence of any
    `c_2D`/`kappa_0` hypothesis.) -/
theorem dm_abundance_positive {omega_DM : ℝ}
    (omega_observed : 0 < omega_DM ∧ omega_DM < 1) : 0 < omega_DM :=
  shadow_unitarity_abundance_pos omega_observed

/-- **thm:dm-abundance** (On the Nature of Nature v5.2, cited 13×).

    Dark matter abundance is determined by shadow symmetry:
    when c_{2D} = 0, the shadow Goldstone relic abundance matches Ω_{DM} h² ≈ 0.12.

    Key algebraic fact: unitarity of shadow operator → Ω_{DM} > 0.
    Infrastructure gap: Boltzmann equation + cosmological evolution not in Mathlib.

    **`hc : c_2D = 0` was dropped on 2026-09-02, and what that leaves must be said plainly.**
    The hypothesis was unused, so the shadow-breaking condition `c_2D = 0` was doing no work
    here: with it gone, this theorem is *character-for-character* `dm_abundance_positive`
    below, which is `omega_observed.1`. The mathematical content of the card labelled
    `thm:dm-abundance` is the left conjunct of its own observational input.

    It is kept under its published name, and kept adjacent to its duplicate on purpose, so
    that a reader meets the duplication rather than the impression that `c_2D = 0` implies
    something about `Ω_DM`. The substantive claim — that shadow symmetry *determines* the
    abundance — is `open_shadow_breaking_gives_abundance`, and it is open. -/
theorem dm_abundance_from_shadow {omega_DM : ℝ}
    (omega_observed : 0 < omega_DM ∧ omega_DM < 1) : 0 < omega_DM :=
  dm_abundance_positive omega_observed

end GppDM

-- Summary checks
#check @GppDM.dm_abundance_from_shadow
#check @GppDM.dm_abundance_positive
