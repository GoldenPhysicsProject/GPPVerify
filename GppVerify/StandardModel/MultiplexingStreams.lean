/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Multiplexing streams, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Minimum cases stated;
single, square and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppMultiplexingStreams

theorem single : min 1 2 = 1 := rfl

theorem square : min 2 2 = 2 := rfl

theorem control : min 2 3 = 2 := rfl

end GppMultiplexingStreams

end

#print axioms GppMultiplexingStreams.single
#print axioms GppMultiplexingStreams.square
#print axioms GppMultiplexingStreams.control
