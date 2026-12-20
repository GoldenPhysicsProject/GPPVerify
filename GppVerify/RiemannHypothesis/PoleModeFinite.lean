/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SewingRFinite
import Mathlib.Tactic

/-!
# Pole/mode distinction, finite layer, level-explicit

`s = Δ` regardless; mechanism layer. Daniel correction
2026-12-20: the `s = 1` pole and celestial `Δ = 2` pole are
literally the same pole rescaled, because `Δ₂ = 2s`. Levels
explicit: downstairs `Δ₁ = s`, zeros `Δ₁ = 1/2 + iγ`, pole
`Δ₁ = 1` with shadow partner `0`; upstairs `Δ₂ = 2s`,
zeros/modes `Δ₂ = 1 + 2iγ`, pole `Δ₂ = 2` with shadow
partner `0`. Celestial soft point `Δ₂ = 1` is a different
address (`s = 1/2`, centre of mode line), not zeta pole.
Twist moving pole to `s = 1 + iτ` gives `Δ₂ = 2 + 2iτ`;
slides along `Re Δ₂ = 2`, does not land on principal/mode
line `Re Δ₂ = 1`.
-/

noncomputable section

namespace GppPoleModeFinite

/-- Downstairs zero address `Δ₁ = 1/2 + iγ`. -/
def zeroAddress1 (γ : ℝ) : ℂ :=
  1 / 2 + Complex.I * (γ : ℂ)

/-- Downstairs pole address `Δ₁ = 1`. -/
def poleAddress1 : ℂ :=
  1

/-- Upstairs mode address `Δ₂ = 1 + 2iγ`. -/
def modeAddress2 (γ : ℝ) : ℂ :=
  1 + 2 * Complex.I * (γ : ℂ)

/-- Upstairs pole address `Δ₂ = 2`, same pole rescaled. -/
def poleAddress2 : ℂ :=
  2

/-- Celestial soft point `Δ₂ = 1`, centre of mode line,
not the zeta pole. -/
def softPoint2 : ℂ :=
  1

/-- Twisted pole downstairs `s = 1 + iτ`. -/
def twistedPole1 (τ : ℝ) : ℂ :=
  1 + Complex.I * (τ : ℂ)

/-- Twisted pole upstairs `Δ₂ = 2 + 2iτ`. -/
def twistedPole2 (τ : ℝ) : ℂ :=
  2 + 2 * Complex.I * (τ : ℂ)

theorem modeAddress2_eq_two_mul_zero (γ : ℝ) :
    modeAddress2 γ = 2 * zeroAddress1 γ := by
  unfold modeAddress2 zeroAddress1
  ring

theorem poleAddress2_eq_two_mul_pole :
    poleAddress2 = 2 * poleAddress1 := by
  unfold poleAddress2 poleAddress1
  norm_num

theorem twistedPole2_eq_two_mul (τ : ℝ) :
    twistedPole2 τ = 2 * twistedPole1 τ := by
  unfold twistedPole2 twistedPole1
  ring

theorem modeAddress2_re (γ : ℝ) :
    (modeAddress2 γ).re = 1 := by
  simp [modeAddress2]

theorem twistedPole2_re (τ : ℝ) :
    (twistedPole2 τ).re = 2 := by
  simp [twistedPole2]

/-- Twist slides along `Re Δ₂ = 2`; never lands on mode
line `Re Δ₂ = 1`, no resonance. -/
theorem twistedPole2_ne_mode (τ γ : ℝ) :
    twistedPole2 τ ≠ modeAddress2 γ := by
  intro h
  have hre := congrArg Complex.re h
  rw [twistedPole2_re, modeAddress2_re] at hre
  norm_num at hre

/-- Soft point is not the pole upstairs. -/
theorem softPoint2_ne_pole :
    softPoint2 ≠ poleAddress2 := by
  unfold softPoint2 poleAddress2
  norm_num

end GppPoleModeFinite

end

#print axioms GppPoleModeFinite.twistedPole2_ne_mode
