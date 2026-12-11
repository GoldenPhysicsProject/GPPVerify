/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Flint)
-/
import GppVerify.RiemannHypothesis.ZeroEigenvectorCorrespondence
import GppVerify.RiemannHypothesis.XiZeroCounting
import GppVerify.RiemannHypothesis.MeyerSpectralWeil
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Theorem 7, item 1A: the holes, counted with multiplicity

Blueprint: `THM7_BLUEPRINT.md` @ `a3ced01` (GPPDiscovery5,
`papers/riemann-cft-v8/THM7_BLUEPRINT.md`), §2–§3, by Heart of the Cosmos.
Statement source: blueprint D1–D5, L1.1–L1.8, Theorem 1A, `isHole_iff`.

On the integers quotient (the Beurling side), the hole functional
`holeFn θ s = ∫ x in Ioc 0 1, x^(s-1) * ρ_θ(x)` equals the closed form
`(θ^s - θ) * (-ζ(s)/s)` on the strip. Its first `m` derivatives at `ρ`
vanish for every `θ ∈ (0,1]` iff `m ≤ zeroMult ρ`: a zero of order `m`
has exactly `m` logarithmic partners orthogonal to every Beurling
function. Unconditional; no zero input is used.
-/

open Complex Set MeasureTheory Filter Topology

namespace GppRiemannCFTThm7

open GppNymanBeurling GppXiZeroCounting

/-- D1. The hole functional of the Beurling function `ρ_θ` at dimension `s`. -/
noncomputable def holeFn (θ : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * beurling θ x

/-- D2. Its closed form on the strip. -/
noncomputable def holeClosed (θ : ℝ) (s : ℂ) : ℂ :=
  ((θ : ℂ) ^ s - θ) * (-riemannZeta s / s)

/-- D3. `ρ` is a hole of order `≥ m`: the first `m` logarithmic partners are
orthogonal to every Beurling function, i.e. the first `m` `s`-derivatives of
every hole functional vanish at `ρ`. -/
def HoleOrderGE (ρ : ℂ) (m : ℕ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ j < m, iteratedDeriv j (holeFn θ) ρ = 0

/-- D4. The critical strip. -/
def strip : Set ℂ := {s | 0 < s.re ∧ s.re < 1}

/-- D5. Even test functions (the test class of the count; blueprint §4.3). -/
def IsEvenTest (g : ℝ → ℝ) : Prop :=
  GppMeyerSpectralWeil.IsTestFunction g ∧ ∀ u, g (-u) = g u

/-- L1.1. The strip is open. -/
theorem strip_isOpen : IsOpen strip := by
  have h1 : IsOpen {s : ℂ | 0 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {s : ℂ | s.re < 1} :=
    isOpen_lt Complex.continuous_re continuous_const
  exact h1.inter h2

/-- L1.2. The hole functional equals its closed form on the strip. -/
theorem holeFn_eqOn {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    EqOn (holeFn θ) (holeClosed θ) strip := by
  intro s hs
  exact GppZeroEigenvector.integral_cpow_mul_beurling hθ hθ1 hs.1 hs.2

/-- L1.3. The hole functional agrees with its closed form near a strip point. -/
theorem holeFn_eventuallyEq {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {ρ : ℂ}
    (hρ : ρ ∈ strip) : holeFn θ =ᶠ[𝓝 ρ] holeClosed θ :=
  (holeFn_eqOn hθ hθ1).eventuallyEq_of_mem (strip_isOpen.mem_nhds hρ)

/-- L1.4. Derivatives of the hole functional are derivatives of the closed form. -/
theorem iteratedDeriv_holeFn {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {ρ : ℂ}
    (hρ : ρ ∈ strip) (j : ℕ) :
    iteratedDeriv j (holeFn θ) ρ = iteratedDeriv j (holeClosed θ) ρ :=
  Filter.EventuallyEq.iteratedDeriv_eq j (holeFn_eventuallyEq hθ hθ1 hρ)

/-- L1.5. The closed form is analytic at a strip point. -/
theorem analyticAt_holeClosed {θ : ℝ} (hθ : 0 < θ) {ρ : ℂ} (hρ : ρ ∈ strip) :
    AnalyticAt ℂ (holeClosed θ) ρ := by
  have hρ0 : ρ ≠ 0 := fun h => by have := hρ.1; simp [h] at this
  have hρ1 : ρ ≠ 1 := fun h => by have := hρ.2; simp [h] at this
  have hpow : AnalyticAt ℂ (fun s : ℂ => (θ : ℂ) ^ s) ρ := by
    have heq : (fun s : ℂ => (θ : ℂ) ^ s) =
        fun s : ℂ => Complex.exp ((Real.log θ : ℂ) * s) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hθ.ne'), Complex.ofReal_log hθ.le]
    rw [heq]
    fun_prop
  have hzeta : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta hρ1
  exact (hpow.sub analyticAt_const).mul (hzeta.neg.div analyticAt_id hρ0)

/-- L1.6. For `0 < θ < 1`, the closed form has the same order as `ζ` in the strip. -/
theorem analyticOrderAt_holeClosed {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {ρ : ℂ}
    (hρ : ρ ∈ strip) :
    analyticOrderAt (holeClosed θ) ρ = analyticOrderAt riemannZeta ρ := by
  have hρ0 : ρ ≠ 0 := fun h => by have := hρ.1; simp [h] at this
  have hρ1 : ρ ≠ 1 := fun h => by have := hρ.2; simp [h] at this
  have hpow : AnalyticAt ℂ (fun s : ℂ => (θ : ℂ) ^ s - θ) ρ := by
    have heq : (fun s : ℂ => (θ : ℂ) ^ s) =
        fun s : ℂ => Complex.exp ((Real.log θ : ℂ) * s) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hθ.ne'), Complex.ofReal_log hθ.le]
    have : AnalyticAt ℂ (fun s : ℂ => (θ : ℂ) ^ s) ρ := by
      rw [heq]; fun_prop
    exact this.sub analyticAt_const
  have hpow0 : analyticOrderAt (fun s : ℂ => (θ : ℂ) ^ s - θ) ρ = 0 := by
    rw [hpow.analyticOrderAt_eq_zero]
    exact sub_ne_zero.mpr (GppZeroEigenvector.cpow_ne_self hθ hθ1 hρ.2)
  have hfact : AnalyticAt ℂ (fun s : ℂ => -riemannZeta s / s) ρ :=
    (analyticAt_riemannZeta hρ1).neg.div analyticAt_id hρ0
  have hsplit : holeClosed θ =
      fun s => ((θ : ℂ) ^ s - θ) * (-riemannZeta s / s) := rfl
  rw [hsplit]
  have hmul := analyticOrderAt_mul hpow hfact
  simp only [Pi.mul_def] at hmul
  rw [hmul, hpow0, zero_add]
  have hneg : (fun s : ℂ => -riemannZeta s / s) =
      fun s => (-(1 : ℂ) / s) * riemannZeta s := by
    funext s; simp [div_eq_mul_inv]; ring
  rw [hneg]
  have hunitA : AnalyticAt ℂ (fun s : ℂ => -(1 : ℂ) / s) ρ :=
    (analyticAt_const (v := (-1 : ℂ))).div analyticAt_id hρ0
  have hmul2 := analyticOrderAt_mul hunitA (analyticAt_riemannZeta hρ1)
  simp only [Pi.mul_def] at hmul2
  rw [hmul2]
  have hunit : analyticOrderAt (fun s : ℂ => -(1 : ℂ) / s) ρ = 0 := by
    rw [hunitA.analyticOrderAt_eq_zero]
    simp [hρ0]
  rw [hunit, zero_add]

/-- L1.7. The order of `ζ` at a strip point is finite. -/
theorem analyticOrderAt_zeta_ne_top {ρ : ℂ} (hρ : ρ ∈ strip) :
    analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  rw [← analyticOrderAt_xi_eq hρ.1 hρ.2]
  exact analyticOrderAt_xi_ne_top ρ

/-- The multiplicity is the analytic order, as an `ℕ∞`. -/
theorem zeroMult_cast {ρ : ℂ} (hρ : ρ ∈ strip) :
    (zeroMult ρ : ℕ∞) = analyticOrderAt riemannZeta ρ := by
  unfold zeroMult analyticOrderNatAt
  exact ENat.natCast_toNat (analyticOrderAt_zeta_ne_top hρ)

/-- L1.8 (Mathlib). Derivatives below `m` vanish iff `m` is at most the order. -/
theorem iteratedDeriv_eq_zero_iff_le_order {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (m : ℕ) :
    (∀ j < m, iteratedDeriv j f z = 0) ↔ (m : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).symm

/-- **Theorem 1A** (`holeOrder_iff`). In the strip, `ρ` is a hole of order
`≥ m` iff `m ≤ zeroMult ρ`: exactly `mult(ρ)` logarithmic partners. -/
theorem holeOrder_iff {ρ : ℂ} (hρ : ρ ∈ strip) (m : ℕ) :
    HoleOrderGE ρ m ↔ m ≤ zeroMult ρ := by
  constructor
  · intro h
    have hhalf := h (1 / 2) (by norm_num) (by norm_num)
    have hderiv : ∀ j < m, iteratedDeriv j (holeClosed (1 / 2)) ρ = 0 := by
      intro j hj
      rw [← iteratedDeriv_holeFn (by norm_num) (by norm_num) hρ j]
      exact hhalf j hj
    have hle := (iteratedDeriv_eq_zero_iff_le_order
      (analyticAt_holeClosed (by norm_num) hρ) m).mp hderiv
    rw [analyticOrderAt_holeClosed (by norm_num) (by norm_num) hρ,
      ← zeroMult_cast hρ] at hle
    exact_mod_cast hle
  · intro hm θ hθ hθ1 j hj
    rw [iteratedDeriv_holeFn hθ hθ1 hρ j]
    rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
    · have hzero : holeClosed 1 = 0 := by
        funext s
        simp [holeClosed]
      rw [hzero]
      simp
    · have hle : (m : ℕ∞) ≤ analyticOrderAt (holeClosed θ) ρ := by
        rw [analyticOrderAt_holeClosed hθ hθ1' hρ, ← zeroMult_cast hρ]
        exact_mod_cast hm
      exact (iteratedDeriv_eq_zero_iff_le_order
        (analyticAt_holeClosed hθ hρ) m).mpr hle j hj

/-- Corollary (`isHole_iff`). A hole of order `≥ 1` is exactly a zero of `ζ`. -/
theorem isHole_iff {ρ : ℂ} (hρ : ρ ∈ strip) :
    HoleOrderGE ρ 1 ↔ riemannZeta ρ = 0 := by
  rw [holeOrder_iff hρ 1]
  constructor
  · intro hm
    by_contra hz
    have hord : analyticOrderAt riemannZeta ρ = 0 :=
      (analyticAt_riemannZeta (fun h => by have := hρ.2; simp [h] at this)).analyticOrderAt_eq_zero.mpr hz
    have : (zeroMult ρ : ℕ∞) = 0 := by rw [zeroMult_cast hρ, hord]
    simp at this
    omega
  · intro hz
    have hne : analyticOrderAt riemannZeta ρ ≠ 0 := by
      rw [Ne, (analyticAt_riemannZeta
        (fun h => by have := hρ.2; simp [h] at this)).analyticOrderAt_eq_zero]
      simpa using hz
    have htop := analyticOrderAt_zeta_ne_top hρ
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    have hcast : (zeroMult ρ : ℕ∞) = n := by rw [zeroMult_cast hρ, ← hn]
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp at hn
        exact absurd hn.symm hne
      · exact hpos
    have : (1 : ℕ∞) ≤ (zeroMult ρ : ℕ∞) := by rw [hcast]; exact_mod_cast hn1
    exact_mod_cast this

end GppRiemannCFTThm7

#print axioms GppRiemannCFTThm7.holeOrder_iff
#print axioms GppRiemannCFTThm7.isHole_iff
