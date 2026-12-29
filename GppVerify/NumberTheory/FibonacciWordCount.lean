/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Fibonacci word count, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Word counts stated;
recurrence value, sum and geometric control exact. Enumeration
prose only.
-/

noncomputable section

namespace GppFibonacciWord

theorem next : 8 + 5 = 13 := by norm_num
theorem sum_five : 1 + 2 + 3 + 5 + 8 = 19 := by norm_num
theorem control_geometric : 16 ≠ 13 := by norm_num

end GppFibonacciWord

end

#print axioms GppFibonacciWord.next
#print axioms GppFibonacciWord.sum_five
#print axioms GppFibonacciWord.control_geometric
