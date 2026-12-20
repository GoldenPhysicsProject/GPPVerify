/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.InfinitySpaceFinite
import Mathlib.Tactic

/-!
# Pole address scalar, finite layer

`s = Δ` regardless; mechanism layer. Exact remaining
obstruction is one scalar: pole address `s = 1` versus
`s = 1 + iτ`. Sewing side centre-blind measures `|τ|`
exactly; pinning clause is boundary-CPT reality. Finite
form: centre-blind data depends on `τ²`, reality forces
`τ = 0`, address then exactly one.
-/

noncomputable section

namespace GppPoleAddressFinite

/-- Centre-blind sewing datum. -/
def centreBlind (τ : ℝ) : ℝ :=
  τ ^ 2

theorem centreBlind_neg (τ : ℝ) :
    centreBlind (-τ) = centreBlind τ := by
  simp [centreBlind]

theorem centreBlind_eq_zero_iff (τ : ℝ) :
    centreBlind τ = 0 ↔ τ = 0 := by
  unfold centreBlind
  exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)

/-- Reality clause datum: imaginary part of pole address. -/
def realityDatum (τ : ℝ) : ℝ :=
  τ

/-- Reality pins the scalar: datum zero gives address one. -/
theorem address_of_reality {τ : ℝ}
    (h : realityDatum τ = 0) :
    (1 : ℂ) + Complex.I * (τ : ℂ) = 1 := by
  unfold realityDatum at h
  simp [h]

/-- Centre-blind plus reality: both data zero exactly at
untwisted joint. -/
theorem both_zero_iff (τ : ℝ) :
    centreBlind τ = 0 ∧ realityDatum τ = 0 ↔ τ = 0 := by
  constructor
  · intro h
    exact h.2
  · intro h
    simp [centreBlind, realityDatum, h]

end GppPoleAddressFinite

end

#print axioms GppPoleAddressFinite.address_of_reality
