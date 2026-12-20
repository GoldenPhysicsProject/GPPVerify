/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code, spec by Heart)
-/
import GppVerify.RiemannHypothesis.HaarSewingIdentification
import GppVerify.RiemannHypothesis.DecimationOperators
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-!
# The concrete Haar ↔ decimation intertwiner

`s = Δ` regardless; this is the mechanism layer, at exact scope.

The carrier is `ℕ+ → ℂ`: positive indices only, so the point `n = 0` never
duplicates `n = 1` under `log`. The sampling map is
`R f n = f (log n)`.

* `logSample_flow`: `R (flow (log p) f) = D_p (R f)` on the nose, for all
  `p n : ℕ+` and all `f : ℝ → ℂ`. The decimation sits on the codomain side,
  so `R` runs from archimedean functions to arithmetic sequences.
* `logSample_surjective`: `R` is onto `ℕ+ → ℂ`, and `ker R` is exactly the
  functions vanishing on `{log n}`.
* `logSampleTwoSheet`: `R_± f = (f (log n), f (-log n))`, with
  `R_± ∘ inversion = σ ∘ R_±` and `R_± ∘ sewingProjector = ((1+σ)/2) ∘ R_±`.
* The gauge `V_τ f (x) = exp (i τ x) f x` satisfies `R ∘ V_τ = U_τ ∘ R` with
  `U_τ a n = n ^ (i τ) a n`, and `R ∘ V_τ` carries `flow (log p)` to
  `p ^ (-i τ) D_p`.
* `twisted_intertwine_forces`: if the twisted two-sheet sampling `R_± ∘ V_τ`
  intertwines inversion with the sheet swap on `f`, then `n ^ (2 i τ) = 1` at
  every `n` with `f (-log n) ≠ 0`; with `f` nonvanishing at `-log 2` and
  `-log 3` this gives `τ = 0`, because `3 ^ k = 2 ^ l` has no nonzero integer
  solution.
* The product-lock scalar: `α = α ^ 2` with `α ≠ 0` gives `α = 1`.

Scope, exact. These are algebraic identities on all functions and sequences;
no boundedness `L² → ℓ²` is asserted, and the sewing form on this carrier is
the separate analytic layer. The decimation on `ℕ+` agrees with
`GppDecimationOperators.decimate` on positive indices.
-/

noncomputable section

namespace GppECorrHaarIntertwiner

open GppHaarSewing

/-- Decimation on the positive-index carrier: `(D_p a) n = a (p n)`. -/
def decimatePos (p : ℕ+) (a : ℕ+ → ℂ) : ℕ+ → ℂ := fun n => a (p * n)

/-- Logarithmic sampling `R f n = f (log n)` on positive indices. -/
def logSample (f : ℝ → ℂ) : ℕ+ → ℂ := fun n => f (Real.log (n : ℕ))

/-- Two-sheet folded sampling `R_± f = (f (log n), f (-log n))`. -/
def logSampleTwoSheet (f : ℝ → ℂ) : (ℕ+ → ℂ) × (ℕ+ → ℂ) :=
  (fun n => f (Real.log (n : ℕ)), fun n => f (-Real.log (n : ℕ)))

/-- The sheet swap `σ`. -/
def sheetSwap (q : (ℕ+ → ℂ) × (ℕ+ → ℂ)) : (ℕ+ → ℂ) × (ℕ+ → ℂ) := (q.2, q.1)

/-- The symmetrising projector `(1 + σ) / 2` on the two-sheet carrier. -/
def sheetSym (q : (ℕ+ → ℂ) × (ℕ+ → ℂ)) : (ℕ+ → ℂ) × (ℕ+ → ℂ) :=
  (fun n => (q.1 n + q.2 n) / 2, fun n => (q.1 n + q.2 n) / 2)

/-- The gauge `V_τ f (x) = exp (i τ x) f x`. -/
def vTau (τ : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun x => Complex.exp (Complex.I * τ * x) * f x

/-- The arithmetic gauge `U_τ a n = n ^ (i τ) a n`. -/
def uTau (τ : ℝ) (a : ℕ+ → ℂ) : ℕ+ → ℂ := fun n => ((n : ℕ) : ℂ) ^ (Complex.I * τ) * a n

/-- `exp (i τ log n) = n ^ (i τ)` for a positive integer `n`. -/
theorem exp_I_tau_log (τ : ℝ) (n : ℕ+) :
    Complex.exp (Complex.I * τ * (Real.log (n : ℕ) : ℝ)) = ((n : ℕ) : ℂ) ^ (Complex.I * τ) := by
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  rw [Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg _)]
  congr 1
  ring

/-! ### The intertwiner -/

/-- **Flow ↔ decimation, on the nose.** `R (flow (log p) f) = D_p (R f)`. -/
theorem logSample_flow (p : ℕ+) (f : ℝ → ℂ) :
    logSample (flow (Real.log (p : ℕ)) f) = decimatePos p (logSample f) := by
  funext n
  simp only [logSample, flow, decimatePos, PNat.mul_coe, Nat.cast_mul]
  rw [Real.log_mul (Nat.cast_ne_zero.mpr p.ne_zero) (Nat.cast_ne_zero.mpr n.ne_zero), add_comm]

/-- The kernel of `R` is exactly the functions vanishing at every `log n`. -/
theorem logSample_eq_zero_iff (f : ℝ → ℂ) :
    logSample f = 0 ↔ ∀ n : ℕ+, f (Real.log (n : ℕ)) = 0 := by
  constructor
  · intro h n
    exact congrFun h n
  · intro h
    funext n
    exact h n

/-- `n ↦ log n` is injective on positive indices. -/
theorem log_injective_pnat : Function.Injective (fun n : ℕ+ => Real.log ((n : ℕ) : ℝ)) := by
  intro m n h
  have hm : (0 : ℝ) < ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr hm) (Set.mem_Ioi.mpr hn) h
  exact PNat.coe_injective (by exact_mod_cast this)

/-- `R` is surjective onto `ℕ+ → ℂ`. -/
theorem logSample_surjective : Function.Surjective logSample := by
  intro a
  refine ⟨Function.extend (fun n : ℕ+ => Real.log ((n : ℕ) : ℝ)) a 0, ?_⟩
  funext n
  exact log_injective_pnat.extend_apply a 0 n

/-- **Inversion ↔ sheet swap.** `R_± (inversion f) = σ (R_± f)`. -/
theorem logSampleTwoSheet_inversion (f : ℝ → ℂ) :
    logSampleTwoSheet (inversion f) = sheetSwap (logSampleTwoSheet f) := by
  simp only [logSampleTwoSheet, inversion, sheetSwap, neg_neg]

/-- **Sewing projector ↔ `(1 + σ) / 2`.** -/
theorem logSampleTwoSheet_sewingProjector (f : ℝ → ℂ) :
    logSampleTwoSheet (sewingProjector f) = sheetSym (logSampleTwoSheet f) := by
  refine Prod.ext ?_ ?_ <;> funext n <;>
    simp [logSampleTwoSheet, sewingProjector, sheetSym, add_comm]

/-- The sheet swap is an involution. -/
theorem sheetSwap_sheetSwap (q : (ℕ+ → ℂ) × (ℕ+ → ℂ)) : sheetSwap (sheetSwap q) = q := rfl

/-! ### The gauge -/

/-- **Gauge intertwining.** `R (V_τ f) = U_τ (R f)`. -/
theorem logSample_vTau (τ : ℝ) (f : ℝ → ℂ) :
    logSample (vTau τ f) = uTau τ (logSample f) := by
  funext n
  simp only [logSample, vTau, uTau]
  rw [exp_I_tau_log]

/-- **Twisted flow ↔ twisted decimation.** `R_τ = R ∘ V_τ` carries
`flow (log p)` to `p ^ (-i τ) D_p`, in the form
`p ^ (i τ) · R_τ (flow (log p) f) n = D_p (R_τ f) n`. -/
theorem logSample_vTau_flow (τ : ℝ) (p : ℕ+) (f : ℝ → ℂ) (n : ℕ+) :
    ((p : ℕ) : ℂ) ^ (Complex.I * τ) * logSample (vTau τ (flow (Real.log (p : ℕ)) f)) n
      = decimatePos p (logSample (vTau τ f)) n := by
  have h := congrFun (logSample_flow p f) n
  rw [logSample_vTau, logSample_vTau]
  simp only [uTau, decimatePos, PNat.mul_coe, Nat.cast_mul] at h ⊢
  rw [Complex.natCast_mul_natCast_cpow, ← h]
  ring

/-! ### Pinning `τ = 0` -/

/-- No nonzero integer power of `3` is a power of `2`. -/
theorem three_zpow_ne_two_zpow (k l : ℤ) (hk : k ≠ 0) : (3 : ℝ) ^ k ≠ 2 ^ l := by
  have key : ∀ a b : ℕ, 0 < a → (3 : ℝ) ^ a ≠ 2 ^ b := by
    intro a b ha h
    have hn : 3 ^ a = 2 ^ b := by exact_mod_cast h
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      have : 1 < 3 ^ a := Nat.one_lt_pow ha.ne' (by norm_num)
      simp at hn
      omega
    · have h2 : 2 ∣ 3 ^ a := by rw [hn]; exact dvd_pow_self 2 hb.ne'
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
      omega
  intro h
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · -- k < 0
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = -(a : ℤ) := ⟨k.natAbs, by omega⟩
    have ha : 0 < a := by omega
    rw [zpow_neg, zpow_natCast] at h
    have h' : (3 : ℝ) ^ a = 2 ^ (-l) := by
      rw [zpow_neg]; field_simp at h ⊢; simpa [mul_comm] using h.symm
    rcases le_total 0 l with hl | hl
    · -- 3^a = 2^(-l) with -l ≤ 0 : left > 1, right ≤ 1
      have h1 : (1 : ℝ) < 3 ^ a := one_lt_pow₀ (by norm_num) ha.ne'
      have h2 : (2 : ℝ) ^ (-l) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      linarith
    · obtain ⟨b, hb⟩ : ∃ b : ℕ, -l = (b : ℤ) := ⟨(-l).natAbs, by omega⟩
      rw [hb, zpow_natCast] at h'
      exact key a b ha h'
  · exact hk hk0
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = (a : ℤ) := ⟨k.natAbs, by omega⟩
    have ha : 0 < a := by omega
    rw [zpow_natCast] at h
    rcases le_total 0 l with hl | hl
    · obtain ⟨b, rfl⟩ : ∃ b : ℕ, l = (b : ℤ) := ⟨l.natAbs, by omega⟩
      rw [zpow_natCast] at h
      exact key a b ha h
    · have h1 : (1 : ℝ) < 3 ^ a := one_lt_pow₀ (by norm_num) ha.ne'
      have h2 : (2 : ℝ) ^ l ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hl
      linarith

/-- **`τ = 0` from two primes.** If `exp (2 i τ log n) = 1` at `n = 2` and `n = 3`,
then `τ = 0`. -/
theorem tau_eq_zero_of_two_three (τ : ℝ)
    (h2 : Complex.exp (2 * Complex.I * τ * (Real.log 2 : ℝ)) = 1)
    (h3 : Complex.exp (2 * Complex.I * τ * (Real.log 3 : ℝ)) = 1) : τ = 0 := by
  have key : ∀ x : ℝ, Complex.exp (2 * Complex.I * τ * (x : ℝ)) = 1 →
      ∃ k : ℤ, τ * x = k * Real.pi := by
    intro x hx
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hx
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    nlinarith [this]
  obtain ⟨k, hk⟩ := key _ h2
  obtain ⟨l, hl⟩ := key _ h3
  by_contra hτ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h0 : τ * Real.log 2 = 0 := by rw [hk]; simp
    rcases mul_eq_zero.mp h0 with h | h
    · exact hτ h
    · exact hl2.ne' h
  -- l * log 2 = k * log 3 from τ log 2 = k π, τ log 3 = l π
  have hmain : (k : ℝ) * Real.log 3 = (l : ℝ) * Real.log 2 := by
    have : τ * Real.log 2 * (l * Real.pi) = τ * Real.log 3 * (k * Real.pi) := by
      rw [hk, hl]; ring
    have h' : (k : ℝ) * Real.log 3 * (τ * Real.pi) = (l : ℝ) * Real.log 2 * (τ * Real.pi) := by
      nlinarith [hk, hl]
    exact mul_right_cancel₀ (mul_ne_zero hτ hpi) h'
  have hz : (3 : ℝ) ^ k = 2 ^ l := by
    have e1 : Real.exp ((k : ℝ) * Real.log 3) = (3 : ℝ) ^ k := by
      rw [← Real.log_zpow, Real.exp_log (zpow_pos (by norm_num) _)]
    have e2 : Real.exp ((l : ℝ) * Real.log 2) = (2 : ℝ) ^ l := by
      rw [← Real.log_zpow, Real.exp_log (zpow_pos (by norm_num) _)]
    rw [← e1, ← e2, hmain]
  exact three_zpow_ne_two_zpow k l hk0 hz

/-- **Twisted inversion constraint.** If the twisted two-sheet sampling
`R_± ∘ V_τ` intertwines inversion with the sheet swap on `f`, then at every
`n` where `f (-log n) ≠ 0` it holds that `exp (2 i τ log n) = 1`
(that is, `n ^ (2 i τ) = 1`). -/
theorem twisted_intertwine_forces (τ : ℝ) (f : ℝ → ℂ)
    (h : logSampleTwoSheet (vTau τ (inversion f)) = sheetSwap (logSampleTwoSheet (vTau τ f)))
    (n : ℕ+) (hf : f (-Real.log (n : ℕ)) ≠ 0) :
    Complex.exp (2 * Complex.I * τ * (Real.log (n : ℕ) : ℝ)) = 1 := by
  have h1 := congrFun (congrArg Prod.fst h) n
  simp only [logSampleTwoSheet, vTau, inversion, sheetSwap, neg_neg, mul_neg, Complex.ofReal_neg] at h1
  have hcancel : Complex.exp (Complex.I * τ * (Real.log (n : ℕ) : ℝ)) =
      Complex.exp (-(Complex.I * τ * (Real.log (n : ℕ) : ℝ))) :=
    mul_right_cancel₀ hf h1
  have h2 : Complex.exp (Complex.I * τ * (Real.log (n : ℕ) : ℝ)) *
        Complex.exp (Complex.I * τ * (Real.log (n : ℕ) : ℝ)) =
      Complex.exp (-(Complex.I * τ * (Real.log (n : ℕ) : ℝ))) *
        Complex.exp (Complex.I * τ * (Real.log (n : ℕ) : ℝ)) := by rw [← hcancel]
  rw [← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero] at h2
  rw [← h2]
  congr 1
  ring

/-- **Two primes pin the twist.** If the twisted two-sheet sampling intertwines
inversion with the sheet swap on a test function not vanishing at `-log 2` and
`-log 3`, then `τ = 0`. -/
theorem tau_eq_zero_of_twisted_intertwine (τ : ℝ) (f : ℝ → ℂ)
    (h : logSampleTwoSheet (vTau τ (inversion f)) = sheetSwap (logSampleTwoSheet (vTau τ f)))
    (hf2 : f (-Real.log 2) ≠ 0) (hf3 : f (-Real.log 3) ≠ 0) : τ = 0 := by
  have e2 := twisted_intertwine_forces τ f h 2 (by simpa using hf2)
  have e3 := twisted_intertwine_forces τ f h 3 (by simpa using hf3)
  exact tau_eq_zero_of_two_three τ (by simpa using e2) (by simpa using e3)

/-! ### Product-lock scalar core -/

/-- **Product lock.** `α = α ^ 2` with `α ≠ 0` gives `α = 1`. -/
theorem eq_one_of_eq_sq {α : ℂ} (h : α = α ^ 2) (h0 : α ≠ 0) : α = 1 := by
  have : α * (α - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two]; exact sub_eq_zero.mpr h.symm
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 h0
  · exact sub_eq_zero.mp h1

/-! ### Axiom audit -/

#print axioms logSample_flow
#print axioms logSample_eq_zero_iff
#print axioms logSample_surjective
#print axioms logSampleTwoSheet_inversion
#print axioms logSampleTwoSheet_sewingProjector
#print axioms logSample_vTau
#print axioms logSample_vTau_flow
#print axioms three_zpow_ne_two_zpow
#print axioms tau_eq_zero_of_two_three
#print axioms twisted_intertwine_forces
#print axioms tau_eq_zero_of_twisted_intertwine
#print axioms eq_one_of_eq_sq

end GppECorrHaarIntertwiner
