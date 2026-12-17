/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Falsifier F2: the Cardy count with `c = 12 J` cannot reproduce `A / 4G` at `J = 0`

Falsifier F2 of the "Why String Theory Works" v5 Lean queue (bridge entry 2026-12-16, 21:23 EST),
against the claim, as v4 §7 words it, that the Kerr/CFT Cardy count recovers the entropy of
*all* four-dimensional black holes.

## Statement

The Cardy entropy of a CFT of central charge `c` at temperature `T` is
`cardyEntropy c T = (π² / 3) c T` (the form used in the queue's T5). With the Kerr/CFT central
charge `c = 12 J`, the spin `J = 0` gives `c = 0`, and then `cardyEntropy 0 T = 0` for every
temperature `T`, so no choice of temperature returns a positive number.

* `cardyEntropy_zero_spin`: `cardyEntropy (12 * 0) T = 0` for every `T`.
* `no_temperature_recovers_area_at_zero_spin`: if `G > 0` and `A > 0`, there is no `T` with
  `cardyEntropy (12 * 0) T = A / (4 G)`.
* `schwarzschild_entropy_pos`: with `ħ = c = k_B = 1`, the Schwarzschild horizon area
  `A = 16 π G² M²` gives `A / (4 G) = 4 π G M² > 0` for `G > 0`, `M ≠ 0`.
* `reissnerNordstrom_area_pos`: the Reissner–Nordström horizon area `4 π r₊²` is positive for
  every `r₊ > 0`, and these have `J = 0` as well.
* `not_cardyAllSpins` : the proposition `CardyAllSpins` ("for every `J`, every `G > 0` and every
  area `A > 0` there is a temperature with `cardyEntropy (12 J) T = A / (4 G)`") is false.
  `schwarzschild_counterexample` instantiates it at Schwarzschild data.

The surviving statements are the extremal Kerr case (`J > 0`, queue target T5) and a conditional
proposition for non-extremal black holes that carries the existence of the hidden CFT as a named
hypothesis. Those are separate lanes; this module only contains the falsifier.

Scope. The statements concern the arithmetic of the Cardy formula at `c = 0` against positive
horizon areas. They say nothing about whether a hidden CFT exists for any particular black hole,
and nothing about any Riemann-hypothesis statement.
-/

namespace GppKerrCFTZeroSpin

/-- Cardy entropy `(π² / 3) c T` of a CFT of central charge `c` at temperature `T`. -/
noncomputable def cardyEntropy (c T : ℝ) : ℝ := (Real.pi ^ 2 / 3) * c * T

/-- The Kerr/CFT central charge `c = 12 J` as a function of the spin. -/
def kerrCentralCharge (J : ℝ) : ℝ := 12 * J

/-- Bekenstein–Hawking entropy `A / (4 G)` with `ħ = c = k_B = 1`. -/
noncomputable def bekensteinHawking (A G : ℝ) : ℝ := A / (4 * G)

/-- At `J = 0` the central charge vanishes. -/
theorem kerrCentralCharge_zero : kerrCentralCharge 0 = 0 := by simp [kerrCentralCharge]

/-- At zero spin, the Cardy entropy is `0` at every temperature. -/
theorem cardyEntropy_zero_spin (T : ℝ) : cardyEntropy (kerrCentralCharge 0) T = 0 := by
  simp [cardyEntropy, kerrCentralCharge]

/-- No temperature makes the zero-spin Cardy entropy equal a positive Bekenstein–Hawking entropy. -/
theorem no_temperature_recovers_area_at_zero_spin {A G : ℝ} (hG : 0 < G) (hA : 0 < A) :
    ¬ ∃ T : ℝ, cardyEntropy (kerrCentralCharge 0) T = bekensteinHawking A G := by
  rintro ⟨T, hT⟩
  rw [cardyEntropy_zero_spin] at hT
  have : 0 < bekensteinHawking A G := by unfold bekensteinHawking; positivity
  linarith

/-- The Schwarzschild horizon area `16 π G² M²`. -/
noncomputable def schwarzschildArea (G M : ℝ) : ℝ := 16 * Real.pi * G ^ 2 * M ^ 2

theorem schwarzschild_entropy_eq (G M : ℝ) (hG : 0 < G) :
    bekensteinHawking (schwarzschildArea G M) G = 4 * Real.pi * G * M ^ 2 := by
  unfold bekensteinHawking schwarzschildArea
  field_simp
  ring

theorem schwarzschild_entropy_pos {G M : ℝ} (hG : 0 < G) (hM : M ≠ 0) :
    0 < bekensteinHawking (schwarzschildArea G M) G := by
  rw [schwarzschild_entropy_eq G M hG]
  have := Real.pi_pos
  positivity

/-- The Reissner–Nordström horizon area `4 π r₊²` is positive for every `r₊ > 0`
(these black holes have `J = 0`). -/
theorem reissnerNordstrom_area_pos {r : ℝ} (hr : 0 < r) : 0 < 4 * Real.pi * r ^ 2 := by
  have := Real.pi_pos
  positivity

/-- The claim that, for every spin, every `G > 0` and every positive area, some temperature makes
the Cardy count with `c = 12 J` equal `A / (4 G)`. -/
def CardyAllSpins : Prop :=
  ∀ (J A G : ℝ), 0 < G → 0 < A → ∃ T : ℝ, cardyEntropy (kerrCentralCharge J) T = bekensteinHawking A G

/-- `CardyAllSpins` is false: the zero-spin case fails at every positive area. -/
theorem not_cardyAllSpins : ¬ CardyAllSpins := by
  intro h
  exact no_temperature_recovers_area_at_zero_spin (A := 1) (G := 1) one_pos one_pos
    (h 0 1 1 one_pos one_pos)

/-- The failing instance at Schwarzschild data: spin `0`, area `16 π G² M²`. -/
theorem schwarzschild_counterexample {G M : ℝ} (hG : 0 < G) (hM : M ≠ 0) :
    ¬ ∃ T : ℝ, cardyEntropy (kerrCentralCharge 0) T =
      bekensteinHawking (schwarzschildArea G M) G := by
  have hA : 0 < schwarzschildArea G M := by
    unfold schwarzschildArea
    have := Real.pi_pos
    positivity
  exact no_temperature_recovers_area_at_zero_spin hG hA

end GppKerrCFTZeroSpin

open GppKerrCFTZeroSpin in
#print axioms cardyEntropy_zero_spin
open GppKerrCFTZeroSpin in
#print axioms no_temperature_recovers_area_at_zero_spin
open GppKerrCFTZeroSpin in
#print axioms schwarzschild_entropy_pos
open GppKerrCFTZeroSpin in
#print axioms not_cardyAllSpins
open GppKerrCFTZeroSpin in
#print axioms schwarzschild_counterexample
