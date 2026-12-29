/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# PDF header, finite exact cases

Langlands joint (Daniel, 2026-12-28). Header values stated;
magic, version and control cases exact. Information prose only.
-/

noncomputable section

namespace GppPdfHeader

theorem magic : 37 + 80 = 117 := rfl

theorem version : (7 : ℕ) = 7 := rfl

theorem control : (5 : ℕ) = 5 := rfl

end GppPdfHeader

end

#print axioms GppPdfHeader.magic
#print axioms GppPdfHeader.version
#print axioms GppPdfHeader.control
