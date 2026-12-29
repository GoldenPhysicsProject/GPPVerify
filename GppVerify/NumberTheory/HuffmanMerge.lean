/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Huffman merge, finite exact cases

Langlands joint (Daniel, 2026-12-28). Merge values stated;
two cases and control exact. Information prose only.
-/

noncomputable section

namespace GppHuffmanMerge

theorem quarter : (1 : ℝ) / 4 + 1 / 4 = 1 / 2 := by ring

theorem half : (1 : ℝ) / 2 + 1 / 2 = 1 := by ring

theorem control : (1 : ℝ) / 4 + 1 / 2 = 3 / 4 := by ring

end GppHuffmanMerge

end

#print axioms GppHuffmanMerge.quarter
#print axioms GppHuffmanMerge.half
#print axioms GppHuffmanMerge.control
