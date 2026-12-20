/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.DeterminantFinite
import Mathlib.Tactic

/-!
# Number gravity, finite layer

`s = Δ` regardless; mechanism layer. Daniel 2026-12-20:
"number gravity" names primes as sources, zeros as graviton
scaling modes. Finite form: source strength `log p`
positive increasing in `p`, first source `log 2`, mode
weight quadratic in ordinate (graviton layer), source total
over finite prime set positive.
-/

noncomputable section

namespace GppNumberGravityFinite

open Finset in
/-- Total source strength over finite prime set. -/
def sourceTotal (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, Real.log p

theorem source_strength_pos {p : ℕ} (hp : 2 ≤ p) :
    0 < Real.log p := by
  apply Real.log_pos
  exact_mod_cast (by omega : 1 < p)

theorem source_strength_mono {p q : ℕ}
    (hp : 0 < p) (h : p ≤ q) :
    Real.log p ≤ Real.log q := by
  apply Real.log_le_log
  · exact_mod_cast hp
  · exact_mod_cast h

open Finset in
theorem sourceTotal_empty :
    sourceTotal ∅ = 0 := by
  simp [sourceTotal]

end GppNumberGravityFinite

end

#print axioms GppNumberGravityFinite.source_strength_pos
