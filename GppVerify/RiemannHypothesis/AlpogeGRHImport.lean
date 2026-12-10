/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import Main

/-!
# Alpöge GRH dependency import

This module imports `Main` from the pinned `GRH` dependency
(`GoldenPhysicsProject/GPP-Review` at
`8c75841b77780c8c9611e3e9fbc5137430d47862`), the compact edition of
Levent Alpöge's Lean proof of the Riemann Hypothesis and the Generalized
Riemann Hypothesis for Dirichlet L-functions, and re-exports its
`riemannHypothesis` theorem under a GppVerify name.

The proof itself lives in the dependency; this module is the import point
that makes the dependency part of the root build, so the kernel checks the
imported theorem and the `#print axioms` line below records its axiom
dependencies in the build log.
-/

namespace GppAlpogeImport

/-- Mathlib's `RiemannHypothesis`, imported from the pinned Alpöge GRH
dependency (`riemannHypothesis` in its `Main` module). -/
theorem riemannHypothesis_alpoge : RiemannHypothesis :=
  riemannHypothesis

end GppAlpogeImport

#print axioms riemannHypothesis
#print axioms GppAlpogeImport.riemannHypothesis_alpoge
