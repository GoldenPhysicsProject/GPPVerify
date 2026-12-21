/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1Intertwine
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# The `α = 1/2` threshold, layer 1: translations on `L²(ℝ)` and the spread operators

On `L²(ℝ)` (complex) the translation by `c` is `(τ_c f)(u) = f(u + c)`, a linear isometry with
`τ_a τ_b = τ_{a+b}` and `t ↦ τ_t h` continuous. The spread operator of weight `α` at the prime
`p` is `(T_{p,α} f)(u) = p^{-α} f(u + log p)`.

An *intertwiner of weight `α`* is a bounded operator `W : ℓ²(ℕ₊) → L²(ℝ)` with
`W ∘ C_p = T_{p,α} ∘ W` for every prime `p` (`C_p e_m = e_{pm}`). This module proves that such a
`W` is determined by `h = W e_1` through `W e_n = n^{-α} τ_{log n} h`; the all-primes hypothesis
is exactly what reaches every `n`.
-/

noncomputable section

namespace GppAlphaHalfShift

open MeasureTheory GppPhiG1Operator GppPhiG1Intertwine

/-- The Hilbert space `L²(ℝ)` over `ℂ`. -/
abbrev L2R : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- Translation `(τ_c f)(u) = f (u + c)` as a linear isometry of `L²(ℝ)`. -/
def shift (c : ℝ) : L2R →ₗᵢ[ℂ] L2R :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun u : ℝ => u + c) (measurePreserving_add_right volume c)

theorem shift_ae (c : ℝ) (f : L2R) :
    (shift c f : ℝ → ℂ) =ᵐ[volume] fun u => (f : ℝ → ℂ) (u + c) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume c)

theorem norm_shift (c : ℝ) (f : L2R) : ‖shift c f‖ = ‖f‖ := (shift c).norm_map f

theorem shift_zero (f : L2R) : shift 0 f = f := by
  refine Lp.ext ?_
  filter_upwards [shift_ae 0 f] with u hu
  simpa using hu

theorem shift_shift (a b : ℝ) (f : L2R) : shift a (shift b f) = shift (a + b) f := by
  refine Lp.ext ?_
  have h1 := shift_ae a (shift b f)
  have h2 := shift_ae b f
  have h3 := shift_ae (a + b) f
  have h2' : ∀ᵐ u : ℝ ∂volume, (shift b f : ℝ → ℂ) (u + a) = (f : ℝ → ℂ) (u + a + b) :=
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h2
  filter_upwards [h1, h2', h3] with u e1 e2 e3
  rw [e1, e2, e3, add_assoc]

/-- The translation family as continuous maps `ℝ → ℝ`. -/
def addCM (t : ℝ) : C(ℝ, ℝ) := ⟨fun u => u + t, by fun_prop⟩

/-- Translation is continuous in the shift parameter, for every `h ∈ L²(ℝ)`. -/
theorem continuous_shift (h : L2R) : Continuous fun t : ℝ => shift t h := by
  have hc : Continuous addCM :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous fun z : ℝ × ℝ => z.2 + z.1
      fun_prop)
  exact (continuous_const (y := h)).compMeasurePreservingLp hc
    (fun t => measurePreserving_add_right volume t) (by norm_num)

/-- The spread operator `(T_{p,α} f)(u) = p^{-α} f (u + log p)`. -/
def spread (α : ℝ) (p : ℕ+) : L2R →L[ℂ] L2R :=
  (((((p : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ)) • (shift (Real.log ((p : ℕ) : ℝ))).toContinuousLinearMap

theorem spread_apply (α : ℝ) (p : ℕ+) (f : L2R) :
    spread α p f = (((((p : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ)) • shift (Real.log ((p : ℕ) : ℝ)) f := rfl

/-- `W` intertwines `C_p` with `T_{p,α}` for every prime `p`. -/
def IsIntertwiner (α : ℝ) (W : L2seq →L[ℂ] L2R) : Prop :=
  ∀ p : ℕ+, Nat.Prime (p : ℕ) → W.comp (C p) = (spread α p).comp W

theorem posR' (p : ℕ+) : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.pos

/-- The basis vector `e_n`. -/
def e (n : ℕ+) : L2seq := lp.single 2 n (1 : ℂ)

theorem C_e (p m : ℕ+) : C p (e m) = e (p * m) := C_single p m

/-- **Orbit formula.** An intertwiner of weight `α` is determined by `h = W e_1`:
`W e_n = n^{-α} τ_{log n} h`. -/
theorem intertwiner_orbit {α : ℝ} {W : L2seq →L[ℂ] L2R} (hW : IsIntertwiner α W) (n : ℕ+) :
    W (e n) = ((((n : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) • shift (Real.log ((n : ℕ) : ℝ)) (W (e 1)) := by
  have main : ∀ k : ℕ, ∀ n : ℕ+, (n : ℕ) = k →
      W (e n) = ((((n : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) • shift (Real.log ((n : ℕ) : ℝ)) (W (e 1)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n hn
      by_cases h1 : (n : ℕ) = 1
      · have : n = 1 := PNat.coe_eq_one_iff.mp h1
        subst this
        simp [shift_zero]
      · set p : ℕ+ := ⟨(n : ℕ).minFac, Nat.minFac_pos _⟩ with hp
        have hpp : Nat.Prime (p : ℕ) := Nat.minFac_prime h1
        obtain ⟨m, hm⟩ : (p : ℕ) ∣ (n : ℕ) := Nat.minFac_dvd _
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, mul_zero] at hm; exact absurd hm n.ne_zero
          · exact h
        let q : ℕ+ := ⟨m, hm0⟩
        have hnm : n = p * q := PNat.eq (by rw [PNat.mul_coe]; exact hm)
        have hmlt : m < k := by
          rw [← hn, hm]
          have : 2 ≤ (p : ℕ) := hpp.two_le
          nlinarith
        have ihm := ih m hmlt q rfl
        have key := congrArg (fun T => T (e q)) (hW p hpp)
        simp only [ContinuousLinearMap.comp_apply] at key
        rw [C_e] at key
        rw [hnm, key, ihm, spread_apply, map_smul]
        have hpq : (((p * q : ℕ+) : ℕ) : ℝ) = ((p : ℕ) : ℝ) * ((q : ℕ) : ℝ) := by
          rw [PNat.mul_coe]; push_cast; ring
        rw [shift_shift, ← Real.log_mul (posR' p).ne' (posR' q).ne', smul_smul, hpq,
          Real.mul_rpow (posR' p).le (posR' q).le]
        congr 2
        push_cast
        ring
  exact main n n rfl

/-- A bounded operator out of `ℓ²(ℕ₊)` that kills every basis vector is zero. -/
theorem eq_zero_of_forall_e {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : L2seq →L[ℂ] E} (h : ∀ n : ℕ+, A (e n) = 0) : A = 0 := by
  have hadj : ContinuousLinearMap.adjoint A = 0 := by
    ext v : 1
    refine lp.ext (funext fun n => ?_)
    have : inner ℂ (e n) (ContinuousLinearMap.adjoint A v) = inner ℂ (A (e n)) v := by
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [h n, inner_zero_left] at this
    unfold e at this
    rw [lp.inner_single_left] at this
    simpa using this
  have := congrArg ContinuousLinearMap.adjoint hadj
  rwa [ContinuousLinearMap.adjoint_adjoint, map_zero] at this

/-- Two bounded operators out of `ℓ²(ℕ₊)` that agree on every basis vector are equal. -/
theorem ext_e {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A B : L2seq →L[ℂ] E} (h : ∀ n : ℕ+, A (e n) = B (e n)) : A = B := by
  have := eq_zero_of_forall_e (A := A - B) fun n => by simp [h n]
  exact sub_eq_zero.mp this

end GppAlphaHalfShift
