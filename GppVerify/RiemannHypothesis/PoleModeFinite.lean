/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SewingRFinite
import Mathlib.Tactic

/-!
# Pole/mode distinction, finite layer

`s = Δ` regardless; mechanism layer. Daniel: ordinary
graviton modes are zeros, celestial `Δ = 1 + 2iγ`; the
`s = 1` pole is not a mode but the sewing joint between
levels at `Δ = 1`. A twist `τ` would move the joint onto a
mode address `Δ = 1 + iτ`. Finite form: mode addresses have
real part one, joint address is one, twist zero exactly at
the joint.
-/

noncomputable section

namespace GppPoleModeFinite

/-- Celestial mode address at ordinate `γ`. -/
def modeAddress (γ : ℝ) : ℂ :=
  1 + 2 * Complex.I * (γ : ℂ)

/-- Sewing joint address. -/
def jointAddress : ℂ :=
  1

/-- Twisted joint address. -/
def twistedJoint (τ : ℝ) : ℂ :=
  1 + Complex.I * (τ : ℂ)

theorem modeAddress_re (γ : ℝ) :
    (modeAddress γ).re = 1 := by
  simp [modeAddress]

theorem jointAddress_re : jointAddress.re = 1 := by
  simp [jointAddress]

theorem twistedJoint_zero :
    twistedJoint 0 = jointAddress := by
  simp [twistedJoint, jointAddress]

/-- Twist moves joint onto mode address exactly when
`τ = 2γ`: joint is not a mode except at resonance. -/
theorem twistedJoint_eq_mode_iff (τ γ : ℝ) :
    twistedJoint τ = modeAddress γ ↔ τ = 2 * γ := by
  constructor
  · intro h
    have him := congrArg Complex.im h
    simp [twistedJoint, modeAddress] at him
    linarith
  · intro h
    unfold twistedJoint modeAddress
    rw [h]
    push_cast
    ring

end GppPoleModeFinite

end

#print axioms GppPoleModeFinite.twistedJoint_eq_mode_iff
