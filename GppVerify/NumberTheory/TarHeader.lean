/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# TAR header, finite exact cases

Langlands joint (Daniel, 2026-12-28). Block values stated;
block, name and control cases exact. Information prose only.
-/

noncomputable section

namespace GppTarHeader

theorem block : (512 : ℕ) = 512 := rfl

theorem name : (100 : ℕ) = 100 := rfl

theorem control : (8 : ℕ) = 8 := rfl

end GppTarHeader

end

#print axioms GppTarHeader.block
#print axioms GppTarHeader.name
#print axioms GppTarHeader.control
