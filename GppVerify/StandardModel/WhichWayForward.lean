/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.StandardModel.WhichWayForwardArithmetic
import GppVerify.StandardModel.WhichWayForwardDeckAntilinear
import GppVerify.StandardModel.WhichWayForwardDeterminantCover
import GppVerify.StandardModel.WhichWayForwardFamilySigns
import GppVerify.StandardModel.WhichWayForwardNewCPT
import GppVerify.StandardModel.WhichWayForwardParentFamilies
import GppVerify.StandardModel.WhichWayForwardParentSigns
import GppVerify.StandardModel.WhichWayForwardPauliStrings
import GppVerify.StandardModel.WhichWayForwardSignatureScan
import Mathlib.Tactic

/-!
# Which Way Is Forward: assembly

Appendix inventory (WWIF v32): `WhichWayForward.lean` imports the full
set and audits the principal declarations of each group. The audit
theorem conjoins principal declarations from the assembly modules:
anomaly arithmetic and charge oddness, parent signs, Pauli strings,
signature scan, determinant cover, antilinear obstruction, and the
three-label CPT flip's chi invariance. The family-signs and
parent-families modules are imported into the assembly graph.
-/

namespace GppWWIFAssembly

theorem assembly_audit :
    (GppWWIFArithmetic.generation.map fun p => (p.1 : ℤ) * p.2).sum = 0 ∧
    (∀ p ∈ GppWWIFArithmetic.generation, Odd p.2) ∧
    GppWWIFParentSigns.bottClass 6 2 = 4 ∧
    GppWWIFPauliStrings.sigX * GppWWIFPauliStrings.sigZ +
      GppWWIFPauliStrings.sigZ * GppWWIFPauliStrings.sigX = 0 ∧
    GppWWIFSignatureScan.realizes 2 ∧
    (∀ s : ℂ, GppWWIFDeterminantCover.deck
      (GppWWIFDeterminantCover.deck s) = s) ∧
    (∀ a : ℂ, a * (starRingEnd ℂ) a ≠ -1) ∧
    (∀ l : GppWWIFCarrier.Lab,
      GppWWIFCarrier.chi (GppWWIFNewCPT.cptFlip l) = GppWWIFCarrier.chi l) :=
  ⟨GppWWIFArithmetic.linear_anomaly_cancels,
   GppWWIFArithmetic.all_charges_odd,
   GppWWIFParentSigns.bott_62,
   GppWWIFPauliStrings.anticommute,
   GppWWIFSignatureScan.scan_table.2.2.1,
   GppWWIFDeterminantCover.deck_involution,
   GppWWIFDeckAntilinear.anti_sq_ne_neg_one,
   fun l => (GppWWIFNewCPT.cpt_three_label_flip l).2.1⟩

end GppWWIFAssembly

#print axioms GppWWIFAssembly.assembly_audit
