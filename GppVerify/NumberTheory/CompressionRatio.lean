/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Compression ratio, finite exact cases

Langlands joint (Daniel, 2026-12-28). Ratio form stated;
unit, half and extraction cases exact. Information prose only.
-/

noncomputable section

namespace GppCompressionRatio

def ratio (original compressed : ℝ) : ℝ := original / compressed

theorem unit (x : ℝ) (h : x ≠ 0) : ratio x x = 1 := by
  unfold ratio
  exact div_self h

theorem half (x : ℝ) (h : x ≠ 0) : ratio x (x / 2) = 2 := by
  unfold ratio
  field_simp

theorem extract (original compressed : ℝ) (h : compressed ≠ 0) :
    ratio original compressed * compressed = original := by
  unfold ratio
  exact div_mul_cancel₀ original h

end GppCompressionRatio

end

#print axioms GppCompressionRatio.unit
#print axioms GppCompressionRatio.half
#print axioms GppCompressionRatio.extract
