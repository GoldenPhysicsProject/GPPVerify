/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Eta partial sum to four, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial sums stated; values
and control exact. Limit prose only.
-/

noncomputable section

namespace GppEtaPartialFour

theorem eta_four : (1 : ℝ) - 1 / 4 + 1 / 9 - 1 / 16 = 115 / 144 := by norm_num
theorem eta_two : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
theorem control_one : (115 : ℝ) / 144 ≠ 1 := by norm_num

end GppEtaPartialFour

end

#print axioms GppEtaPartialFour.eta_four
#print axioms GppEtaPartialFour.eta_two
#print axioms GppEtaPartialFour.control_one
