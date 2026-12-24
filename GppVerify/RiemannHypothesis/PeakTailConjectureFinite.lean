/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SumStrictAntiConjectureFinite
import Mathlib.Tactic

/-!
# Peak tail conjecture, finite layer

Touchstone turn, BamBam reply, Daniel 2026-12-24:
a7 maximal among primes. Finite exact form: tail
antitonicity on [7, infinity) gives a p <= a 7 for
p >= 7. Failure log: a7 is within about 0.001 of
continuous peak 4/e at e^2, loose log bounds cannot
close tail; monotonic derivative sign 1 - log x / 2
is the missing vehicle, not more numeric margins.
`s = Δ` regardless; mechanism layer, finite form.
-/

noncomputable section

namespace GppPeakTailConjectureFinite

open GppPrimeCoeffOrderConjectureFinite

theorem peak_of_tail_antitone
    (htail : AntitoneOn primeCoeff (Set.Ici 7))
    {p : ℝ} (hp : 7 ≤ p) :
    primeCoeff p ≤ primeCoeff 7 :=
  htail (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hp) hp

theorem peak_prime_of_tail_antitone
    (htail : AntitoneOn primeCoeff (Set.Ici 7))
    {p : ℕ} (hp : 7 ≤ p) :
    primeCoeff p ≤ primeCoeff 7 := by
  apply peak_of_tail_antitone htail
  exact_mod_cast hp

end GppPeakTailConjectureFinite

end

#print axioms GppPeakTailConjectureFinite.peak_of_tail_antitone
