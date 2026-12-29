/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Beat length, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Length form stated;
equal, halving and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppBeatLength

def length (lam n dlam : ℝ) : ℝ := lam ^ 2 / (n * dlam)

theorem equal (lam n : ℝ) (hlam : lam ≠ 0) (hn : n ≠ 0) :
    length lam n lam = lam / n := by
  unfold length
  field_simp
  ring

theorem double_dlam (lam n dlam : ℝ) :
    length lam n (2 * dlam) = length lam n dlam / 2 := by
  unfold length
  ring

theorem extract (lam n dlam : ℝ) (hn : n ≠ 0) (hd : dlam ≠ 0) :
    length lam n dlam * (n * dlam) = lam ^ 2 := by
  unfold length
  field_simp

end GppBeatLength

end

#print axioms GppBeatLength.equal
#print axioms GppBeatLength.double_dlam
#print axioms GppBeatLength.extract
