/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Muse Spark)
-/
import Mathlib.Tactic
import GppVerify.StringTheory.KerrCFTZeroSpin

/-!
# T5: Cardy arithmetic, extremal and non-extremal, split

Touchstone target T5 (bridge Week 29 archive, 2026-12-16): Cardy arithmetic split into the
extremal case, which is exact algebra, and the non-extremal case, which is conditional on
the existence of the hidden CFT with the stated data, carried as a named hypothesis in the
statement. No "all 4D" claim anywhere; the conditional form is the theorem. The zero-spin
falsifier F2 (`KerrCFTZeroSpin.not_cardyAllSpins`) is why the split is forced: at `J = 0`
the central charge `c = 12J` vanishes and no temperature recovers a positive area, so
`J > 0` is in the hypotheses of every statement below.

The Cardy entropy, central charge and Bekenstein--Hawking entropy are the definitions of
`KerrCFTZeroSpin`: `cardyEntropy c T = (π² / 3) c T`, `kerrCentralCharge J = 12 J`,
`bekensteinHawking A G = A / (4 G)`.

## Extremal

For `J > 0`, `c = 12J` and `T = 1 / (2π)` give `S = (π² / 3) c T = 2πJ`
(`extremal_cardy`), positive (`extremal_cardy_pos`), and equal to `A / (4G)` at the
extremal area `A = 8π G J` (`extremal_cardy_eq_area`).

## Non-extremal, conditional

The hidden-CFT data is stated exactly as named hypothesis data in `HiddenCFTHypothesis`:
spin `J > 0`, mass `M > 0`, rotation parameter `a > 0` with `J = a M`, horizon radii
`rPlus, rMinus` with `rPlus + rMinus = 2M` and the horizon relation
`rPlus² + a² = 2 M rPlus`, area `A = 4π G (rPlus² + a²)` with `G > 0`, and left/right
central charges `cL = cR = 12J` at temperatures
`T_L = (rPlus + rMinus) / (4π a)`, `T_R = (rPlus - rMinus) / (4π a)`.
Conditional on that data existing (`nonextremal_cardy_of_hidden_cft`), the Cardy algebra
returns `S = A / (4G)` exactly. The existence of a hidden CFT with this data for any
particular black hole is the hypothesis, not a conclusion of this module.
-/

namespace GppCardySplit

open GppKerrCFTZeroSpin

/-- Extremal Cardy arithmetic: for `J > 0`, central charge `c = 12J` at temperature
`T = 1 / (2π)` gives entropy `S = (π² / 3) c T = 2πJ`, exactly. -/
theorem extremal_cardy {J : ℝ} (_hJ : 0 < J) :
    cardyEntropy (kerrCentralCharge J) (1 / (2 * Real.pi)) = 2 * Real.pi * J := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  unfold cardyEntropy kerrCentralCharge
  field_simp
  ring

/-- The extremal Cardy entropy at `J > 0` is positive. -/
theorem extremal_cardy_pos {J : ℝ} (hJ : 0 < J) :
    0 < cardyEntropy (kerrCentralCharge J) (1 / (2 * Real.pi)) := by
  rw [extremal_cardy hJ]
  have := Real.pi_pos
  positivity

/-- The extremal Cardy entropy is `A / (4G)` at the extremal area `A = 8π G J`, for
`J > 0` and `G > 0`. -/
theorem extremal_cardy_eq_area {J G : ℝ} (hJ : 0 < J) (hG : 0 < G) :
    cardyEntropy (kerrCentralCharge J) (1 / (2 * Real.pi)) =
      bekensteinHawking (8 * Real.pi * G * J) G := by
  rw [extremal_cardy hJ]
  unfold bekensteinHawking
  have hG' : G ≠ 0 := hG.ne'
  field_simp
  ring

/-- The named hidden-CFT hypothesis for the non-extremal case, with its data stated
exactly: a spinning (`J > 0`) black hole of mass `M > 0` and rotation parameter `a > 0`
with `J = a M`, horizon radii `rPlus, rMinus` satisfying `rPlus + rMinus = 2M` and the
horizon relation `rPlus² + a² = 2 M rPlus`, horizon area `A = 4π G (rPlus² + a²)` with
`G > 0`, and a hidden CFT with left/right central charges `cL = cR = 12J` at temperatures
`T_L = (rPlus + rMinus) / (4π a)` and `T_R = (rPlus - rMinus) / (4π a)`. Existence of
such a CFT is this hypothesis; the theorem below is conditional on it. -/
structure HiddenCFTHypothesis where
  /-- Spin, strictly positive (the `J = 0` case is falsifier F2). -/
  J : ℝ
  /-- Mass. -/
  M : ℝ
  /-- Rotation parameter. -/
  a : ℝ
  /-- Outer horizon radius. -/
  rPlus : ℝ
  /-- Inner horizon radius. -/
  rMinus : ℝ
  /-- Horizon area. -/
  A : ℝ
  /-- Newton's constant, in the area normalisation stated below. -/
  G : ℝ
  J_pos : 0 < J
  M_pos : 0 < M
  a_pos : 0 < a
  G_pos : 0 < G
  /-- Spin is mass times rotation parameter. -/
  spin_eq : J = a * M
  /-- The horizon radii sum to twice the mass. -/
  horizon_sum : rPlus + rMinus = 2 * M
  /-- The horizon relation at the outer horizon. -/
  horizon_eq : rPlus ^ 2 + a ^ 2 = 2 * M * rPlus
  /-- The horizon area, with the stated `G` normalisation. -/
  area_eq : A = 4 * Real.pi * G * (rPlus ^ 2 + a ^ 2)
  /-- Left central charge of the hidden CFT. -/
  cL : ℝ
  /-- Right central charge of the hidden CFT. -/
  cR : ℝ
  cL_eq : cL = 12 * J
  cR_eq : cR = 12 * J
  /-- Left temperature of the hidden CFT. -/
  TL : ℝ
  /-- Right temperature of the hidden CFT. -/
  TR : ℝ
  TL_eq : TL = (rPlus + rMinus) / (4 * Real.pi * a)
  TR_eq : TR = (rPlus - rMinus) / (4 * Real.pi * a)

/-- The non-extremal Cardy entropy under the hidden-CFT hypothesis, in the intermediate
closed form `2π M rPlus`: the left/right temperatures sum to `M / (π a)`, and `J = a M`
converts `2π J rPlus / a` into `2π M rPlus`. Stated separately so the algebra step that
uses `J = a M` is visible, not buried in the area identification. -/
theorem nonextremal_cardy_eq_two_pi_M_rPlus (h : HiddenCFTHypothesis) :
    cardyEntropy h.cL h.TL + cardyEntropy h.cR h.TR = 2 * Real.pi * h.M * h.rPlus := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have ha : h.a ≠ 0 := h.a_pos.ne'
  rw [h.cL_eq, h.cR_eq, h.TL_eq, h.TR_eq]
  have hT : (h.rPlus + h.rMinus) / (4 * Real.pi * h.a) +
        (h.rPlus - h.rMinus) / (4 * Real.pi * h.a) = h.rPlus / (2 * Real.pi * h.a) := by
    field_simp
    ring
  unfold cardyEntropy
  have hfactor : (Real.pi ^ 2 / 3) * (12 * h.J) *
        ((h.rPlus + h.rMinus) / (4 * Real.pi * h.a)) +
      (Real.pi ^ 2 / 3) * (12 * h.J) *
        ((h.rPlus - h.rMinus) / (4 * Real.pi * h.a)) =
      (Real.pi ^ 2 / 3) * (12 * h.J) *
        ((h.rPlus + h.rMinus) / (4 * Real.pi * h.a) +
          (h.rPlus - h.rMinus) / (4 * Real.pi * h.a)) := by ring
  rw [hfactor, hT, h.spin_eq]
  field_simp
  ring

/-- Non-extremal Cardy arithmetic, conditional on the named hidden-CFT hypothesis: with
`cL = cR = 12J` at the stated left/right temperatures, the Cardy entropy
`(π² / 3) (cL T_L + cR T_R)` is exactly `A / (4G)`. -/
theorem nonextremal_cardy_of_hidden_cft (h : HiddenCFTHypothesis) :
    cardyEntropy h.cL h.TL + cardyEntropy h.cR h.TR = bekensteinHawking h.A h.G := by
  have hG : h.G ≠ 0 := h.G_pos.ne'
  rw [nonextremal_cardy_eq_two_pi_M_rPlus h, h.area_eq, h.horizon_eq]
  unfold bekensteinHawking
  field_simp

end GppCardySplit

#print axioms GppCardySplit.extremal_cardy
#print axioms GppCardySplit.extremal_cardy_pos
#print axioms GppCardySplit.extremal_cardy_eq_area
#print axioms GppCardySplit.nonextremal_cardy_of_hidden_cft
#print axioms GppCardySplit.nonextremal_cardy_eq_two_pi_M_rPlus
