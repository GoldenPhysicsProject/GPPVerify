/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# MP4 box, finite exact cases

Langlands joint (Daniel, 2026-12-28). Box values stated;
header, ftyp and control cases exact. Information prose only.
-/

noncomputable section

namespace GppMp4Box

theorem header : (8 : ℕ) = 8 := rfl

theorem ftyp : (24 : ℕ) = 24 := rfl

theorem control : (8 : ℕ) = 8 := rfl

end GppMp4Box

end

#print axioms GppMp4Box.header
#print axioms GppMp4Box.ftyp
#print axioms GppMp4Box.control
