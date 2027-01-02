import GppVerify.RiemannHypothesis.CelestialRiemannAffineBridge
import Mathlib.Tactic

/-!
# Antiholomorphic shadow–τ correspondence, dimension-aware

This file strengthens the repo's prior holomorphic-only bridge
(`GppCelestialRiemannAffine`), which proved only the ring identity
`celestialDelta (1 - s) = 2 - celestialDelta s`.

Here the dimension parameter `d : ℝ` is kept explicit. Under the dictionary
`Δ = d·s`, the shadow involution `Δ ↦ d − Δ` *intertwined with complex
conjugation* is exactly the dictionary applied to the antiholomorphic Mellin
involution `τ(s) = 1 − conj s`:

* `shadowMap d (conj (dict d s)) = dict d (tauMellin s)` for real `d`;
* the fixed locus `(dict d s).re = d / 2` is exactly `s.re = 1 / 2` for `d ≠ 0`;
* both `tauMellin` and `shadowMap d` are involutions;
* `d = 2` recovers the celestial case `Δ ↦ 2 − Δ`, `Δ = 2s` (connected to the
  existing `celestialDelta`);
* `d = 1` recovers the arithmetic case `Δ ↦ 1 − Δ`, `Δ = s`.

These are algebraic identities about the coordinate dictionary; the statements
are about the maps `tauMellin` and `shadowMap d` on ℂ. The conjugation is carried by
`starRingEnd ℂ`, matching `WeilPositivityCriterion.zetaInvolution`.
-/

namespace GppShadowTau

open Complex

/-- Dimension-parameterized dictionary: the shadow coordinate is `d` times the
Mellin coordinate. For `d = 2` this is the celestial dictionary `Δ = 2s`; for
`d = 1` it is the identity dictionary `Δ = s`. -/
noncomputable def dict (d : ℝ) (s : ℂ) : ℂ := (d : ℂ) * s

/-- Shadow involution `Δ ↦ d − Δ` at dimension parameter `d`. -/
noncomputable def shadowMap (d : ℝ) (Δ : ℂ) : ℂ := (d : ℂ) - Δ

/-- Antiholomorphic Mellin involution `τ(s) = 1 − conj s`, with conjugation via
`starRingEnd ℂ` as in `WeilPositivityCriterion.zetaInvolution`. -/
noncomputable def tauMellin (s : ℂ) : ℂ := 1 - (starRingEnd ℂ) s

/-- Main intertwining theorem: the shadow map applied to the conjugate of the
dictionary image is the dictionary image of `τ`. In coordinates,
`d − d·conj s = d·(1 − conj s)`, using that a real scalar commutes with
conjugation. -/
theorem shadowMap_conj_dict (d : ℝ) (s : ℂ) :
    shadowMap d ((starRingEnd ℂ) (dict d s)) = dict d (tauMellin s) := by
  unfold shadowMap dict tauMellin
  rw [map_mul, Complex.conj_ofReal]
  ring

/-- Fixed-locus correspondence: under the dictionary, the shadow fixed locus
`Re Δ = d / 2` is exactly the critical line `Re s = 1 / 2` (for `d ≠ 0`). -/
theorem dict_fixed_locus (d : ℝ) (hd : d ≠ 0) (s : ℂ) :
    (dict d s).re = d / 2 ↔ s.re = 1 / 2 := by
  unfold dict
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  constructor
  · intro h
    have h2 : d * s.re = d * (1 / 2) := by linarith
    exact mul_left_cancel₀ hd h2
  · intro h
    rw [h]
    ring

/-- `τ` is an involution on all of `ℂ`. -/
theorem tauMellin_involutive (s : ℂ) : tauMellin (tauMellin s) = s := by
  simp [tauMellin, map_sub, map_one]

/-- The shadow map is an involution for every dimension parameter `d`. -/
theorem shadowMap_involutive (d : ℝ) (Δ : ℂ) :
    shadowMap d (shadowMap d Δ) = Δ := by
  unfold shadowMap
  ring

/-- 2D celestial instantiation: the dictionary at `d = 2` is exactly the
existing `celestialDelta`. -/
theorem dict_two (s : ℂ) :
    dict 2 s = GppCelestialRiemannAffine.celestialDelta s := by
  unfold dict GppCelestialRiemannAffine.celestialDelta
  push_cast
  ring

/-- 2D celestial intertwining through the existing `celestialDelta`. -/
theorem celestial_shadow_tau (s : ℂ) :
    shadowMap 2 ((starRingEnd ℂ)
      (GppCelestialRiemannAffine.celestialDelta s)) =
      GppCelestialRiemannAffine.celestialDelta (tauMellin s) := by
  rw [← dict_two, ← dict_two]
  exact shadowMap_conj_dict 2 s

/-- 2D celestial fixed locus: `Re Δ = 1 ↔ Re s = 1 / 2`. -/
theorem celestial_fixed_locus (s : ℂ) :
    (GppCelestialRiemannAffine.celestialDelta s).re = 1 ↔ s.re = 1 / 2 := by
  rw [← dict_two]
  have h := dict_fixed_locus 2 (two_ne_zero) s
  norm_num at h ⊢
  exact h

/-- 1D arithmetic dictionary: `d = 1` gives the identity dictionary `Δ = s`. -/
theorem dict_one (s : ℂ) : dict 1 s = s := by
  unfold dict
  push_cast
  ring

/-- 1D arithmetic intertwining: the shadow `Δ ↦ 1 − Δ` on the conjugate is
exactly `τ`, i.e. `1 − conj s = tauMellin s` after unfolding. -/
theorem arithmetic_intertwining (s : ℂ) :
    shadowMap 1 ((starRingEnd ℂ) (dict 1 s)) = tauMellin s := by
  simp only [dict, shadowMap, tauMellin, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- 1D arithmetic fixed locus: `Re Δ = 1 / 2 ↔ Re s = 1 / 2`. -/
theorem arithmetic_fixed_locus (s : ℂ) :
    (dict 1 s).re = 1 / 2 ↔ s.re = 1 / 2 :=
  dict_fixed_locus 1 one_ne_zero s

#print axioms GppShadowTau.shadowMap_conj_dict
#print axioms GppShadowTau.dict_fixed_locus
#print axioms GppShadowTau.tauMellin_involutive
