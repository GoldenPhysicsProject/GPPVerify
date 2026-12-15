/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.RiemannHypothesis.ArchimedeanSynchronization
import GppVerify.RiemannHypothesis.IndependenceTheorem
import Mathlib.Tactic

/-!
# Bridge theorem: displaced characters and archimedean continuity

The displaced phase family `χ_s(q) = exp(φ_s(q))`, where `φ_s` is the
independence theorem's displaced assignment. The exact interface
between the independence theorem and the archimedean classification:

`χ_s` is archimedean-continuous at the identity if and only if
`s ∈ 12πℤ`. On that lattice `χ_s = χ_0` exactly, the synchronized
character at unique parameter `t = 1`, while the underlying
assignments `φ_s` and `φ_0` remain distinct for `s ≠ 0`.

The exponential character forgets displacements in `12πℤ`; the
assignment retains them. Continuity selects the synchronized
character, not a unique underlying assignment. Deriving continuity
from two-sheet dynamics remains open; no hypothesis of the
classification or the independence theorem is altered here, and no
representation-level or operator-level independence is claimed.
-/

namespace GppBridge

open GppIndependence GppArchimedeanSync

/-- Integer independence of logarithmic prime scales: distinct primes
have rationally independent logarithms. Zero and negative exponents
are handled before prime factorization is applied. -/
theorem log_prime_int_independent {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {n m : ℤ}
    (h : (n : ℝ) * Real.log p = (m : ℝ) * Real.log q) :
    n = 0 ∧ m = 0 := by
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq.one_lt)
  by_cases hn : n = 0
  · refine ⟨hn, ?_⟩
    rw [hn] at h
    simp only [Int.cast_zero, zero_mul] at h
    have : (m : ℝ) = 0 := by
      by_contra hm
      exact absurd h (Ne.symm (mul_ne_zero hm hlogq.ne'))
    exact_mod_cast this
  by_cases hm : m = 0
  · refine ⟨?_, hm⟩
    rw [hm] at h
    simp only [Int.cast_zero, zero_mul] at h
    have : (n : ℝ) = 0 := by
      by_contra hn'
      exact absurd h (mul_ne_zero hn' hlogp.ne')
    exact_mod_cast this
  exfalso
  have hpow : (p : ℝ) ^ n = (q : ℝ) ^ m := by
    have e1 : Real.exp ((n : ℝ) * Real.log p) = (p : ℝ) ^ n := by
      rw [show (n : ℝ) * Real.log p = Real.log p * n by ring,
        ← Real.rpow_def_of_pos (by exact_mod_cast hp.pos),
        Real.rpow_intCast]
    have e2 : Real.exp ((m : ℝ) * Real.log q) = (q : ℝ) ^ m := by
      rw [show (m : ℝ) * Real.log q = Real.log q * m by ring,
        ← Real.rpow_def_of_pos (by exact_mod_cast hq.pos),
        Real.rpow_intCast]
    rw [← e1, ← e2, h]
  have hsign : (0 < n ∧ 0 < m) ∨ (n < 0 ∧ m < 0) := by
    by_cases hnpos : 0 < n
    · left
      refine ⟨hnpos, ?_⟩
      by_contra hmpos
      have hmneg : m < 0 := lt_of_le_of_ne (by omega) hm
      have h1 : (0 : ℝ) < (n : ℝ) * Real.log p :=
        mul_pos (by exact_mod_cast hnpos) hlogp
      have h2 : (m : ℝ) * Real.log q < 0 :=
        mul_neg_of_neg_of_pos (by exact_mod_cast hmneg) hlogq
      linarith
    · right
      have hnneg : n < 0 := lt_of_le_of_ne (by omega) hn
      refine ⟨hnneg, ?_⟩
      by_contra hmneg
      have hmpos : 0 < m := lt_of_le_of_ne (by omega) (Ne.symm hm)
      have h1 : (n : ℝ) * Real.log p < 0 :=
        mul_neg_of_neg_of_pos (by exact_mod_cast hnneg) hlogp
      have h2 : (0 : ℝ) < (m : ℝ) * Real.log q :=
        mul_pos (by exact_mod_cast hmpos) hlogq
      linarith
  have hnat : ∀ a b : ℕ, p ^ a = q ^ b → a = 0 ∧ b = 0 := by
    intro a b hab
    have hfact := congrArg Nat.factorization hab
    have hpa : (p ^ a).factorization p = a := by
      rw [Nat.factorization_pow, Nat.Prime.factorization hp]
      simp
    have hqb : (q ^ b).factorization p = 0 := by
      rw [Nat.factorization_pow, Nat.Prime.factorization hq]
      simp [Finsupp.single_apply, hpq]
    have ha : a = 0 := by
      have happ := Finsupp.ext_iff.mp hfact p
      rw [hpa, hqb] at happ
      exact happ
    refine ⟨ha, ?_⟩
    rw [ha] at hab
    simp only [pow_zero] at hab
    by_contra hb
    have : 1 < q ^ b := one_lt_pow₀ hq.one_lt hb
    omega
  rcases hsign with ⟨hnpos, hmpos⟩ | ⟨hnneg, hmneg⟩
  · have hnat' : p ^ n.toNat = q ^ m.toNat := by
      have hh := hpow
      have en : n = (n.toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega : 0 ≤ n)).symm
      have em : m = (m.toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega : 0 ≤ m)).symm
      rw [en, em, zpow_natCast, zpow_natCast] at hh
      exact_mod_cast hh
    obtain ⟨ha, -⟩ := hnat _ _ hnat'
    omega
  · have hnat' : p ^ (-n).toNat = q ^ (-m).toNat := by
      have hh : (p : ℝ) ^ (-n) = (q : ℝ) ^ (-m) := by
        rw [zpow_neg, zpow_neg, hpow]
      have en : -n = ((-n).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega : 0 ≤ -n)).symm
      have em : -m = ((-m).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega : 0 ≤ -m)).symm
      rw [en, em, zpow_natCast, zpow_natCast] at hh
      exact_mod_cast hh
    obtain ⟨ha, -⟩ := hnat _ _ hnat'
    omega

/-- The displaced phase character. -/
noncomputable def displacedPhase (s : ℝ) (q : ℚ) : Circle :=
  Circle.exp (displacedAssignment s q)

theorem displacedPhase_isRationalPhaseCharacter (s : ℝ) :
    IsRationalPhaseCharacter (displacedPhase s) := by
  intro q r hq hr
  obtain ⟨hcomp, -⟩ := displacedAssignment_premises s
  simp only [displacedPhase, hcomp q r hq hr, Circle.exp_add]

theorem displacedPhase_inv (s : ℝ) {q : ℚ} (hq : 0 < q) :
    displacedPhase s q⁻¹ = (displacedPhase s q)⁻¹ := by
  obtain ⟨-, hinv⟩ := displacedAssignment_premises s
  simp only [displacedPhase, hinv q hq, Circle.exp_neg]

/-- On the exceptional lattice the displaced character is exactly the
synchronized character `χ_0`. -/
theorem displacedPhase_eq_zero_of_lattice {s : ℝ} {k : ℤ}
    (hs : s = 12 * Real.pi * k) (q : ℚ) :
    displacedPhase s q = displacedPhase 0 q := by
  apply Circle.exp_eq_exp.mpr
  refine ⟨k * (3 * padicValRat 2 q + 2 * padicValRat 3 q), ?_⟩
  simp only [displacedPhase, displacedAssignment, displacement, hs]
  push_cast
  ring

/-- The synchronized character `χ_0` is archimedean-continuous at the
identity. -/
theorem displacedPhase_zero_continuous :
    ArchimedeanContinuousAtIdentity (displacedPhase 0) := by
  intro ε hε
  have hcont : ContinuousAt (fun x : ℝ => Circle.exp (Real.log x)) 1 := by
    apply Circle.exp.continuous.continuousAt.comp
    exact Real.continuousAt_log one_ne_zero
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨δ, hδ, ?_⟩
  intro q hq hqδ
  have hdist : dist (q : ℝ) 1 < δ := by
    rw [Real.dist_eq]
    exact hqδ
  have := hδε hdist
  simp only [displacedPhase, displacedAssignment, zero_mul, add_zero]
  simpa using this

theorem displacement_three : displacement 3 = 1 / 3 := by
  have h3 : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (by norm_num)
  have h2 : padicValRat 2 (3 : ℚ) = 0 := by
    have hnat : padicValRat 2 ((3 : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num)]
      simp
    exact_mod_cast hnat
  simp [displacement, h2, h3]

theorem displacement_prime_ne_two_three {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) :
    displacement p = 0 := by
  have hv2 : padicValRat 2 (p : ℚ) = 0 := by
    have hnat : padicValRat 2 ((p : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (fun hdvd =>
          h2 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdvd).symm)]
      simp
    exact_mod_cast hnat
  have hv3 : padicValRat 3 (p : ℚ) = 0 := by
    have hnat : padicValRat 3 ((p : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (fun hdvd =>
          h3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdvd).symm)]
      simp
    exact_mod_cast hnat
  simp [displacement, hv2, hv3]

/-- **Bridge theorem.** The displaced phase character is
archimedean-continuous at the identity if and only if the displacement
parameter lies in the exceptional lattice `12πℤ`. -/
theorem displacedPhase_continuous_iff (s : ℝ) :
    ArchimedeanContinuousAtIdentity (displacedPhase s) ↔
      ∃ k : ℤ, s = 12 * Real.pi * k := by
  constructor
  · intro hcont
    obtain ⟨t, htq, -⟩ := synchronization
      (displacedPhase_isRationalPhaseCharacter s) hcont
    have hprime : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 →
        ∃ m : ℤ, (1 - t) * Real.log p = m * (2 * Real.pi) := by
      intro p hp h2 h3
      have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
      have heq := htq p hpq
      simp only [displacedPhase, displacedAssignment,
        displacement_prime_ne_two_three hp h2 h3, mul_zero, add_zero] at heq
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp heq
      refine ⟨m, ?_⟩
      have hcast : Real.log ((p : ℚ) : ℝ) = Real.log p := by
        norm_num
      rw [hcast] at hm
      linarith [hm]
    obtain ⟨m5, hm5⟩ := hprime 5 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨m7, hm7⟩ := hprime 7 (by norm_num) (by norm_num) (by norm_num)
    have ht1 : t = 1 := by
      have hcross : (m5 : ℝ) * Real.log 7 = (m7 : ℝ) * Real.log 5 := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have e1 : (m5 : ℝ) * (2 * Real.pi) * Real.log 7 =
            (1 - t) * Real.log 5 * Real.log 7 := by
          rw [← hm5]; ring
        have e2 : (m7 : ℝ) * (2 * Real.pi) * Real.log 5 =
            (1 - t) * Real.log 5 * Real.log 7 := by
          rw [← hm7]; ring
        have : (m5 : ℝ) * Real.log 7 * (2 * Real.pi) =
            (m7 : ℝ) * Real.log 5 * (2 * Real.pi) := by
          linarith [e1, e2]
        exact mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) this
      obtain ⟨hm50, -⟩ := log_prime_int_independent (by norm_num)
        (by norm_num) (by norm_num) hcross
      rw [hm50] at hm5
      simp only [Int.cast_zero, zero_mul] at hm5
      have hlog5 : Real.log (5 : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by norm_num))
      have : 1 - t = 0 := by
        by_contra hne
        exact absurd hm5 (mul_ne_zero hne hlog5)
      linarith
    have hval : ∀ q : ℚ, 0 < q →
        ∃ m : ℤ, displacedAssignment s q =
          Real.log q + m * (2 * Real.pi) := by
      intro q hq
      have heq := htq q hq
      simp only [displacedPhase, ht1, one_mul] at heq
      exact Circle.exp_eq_exp.mp heq
    obtain ⟨m2, hm2⟩ := hval 2 (by norm_num)
    obtain ⟨m3, hm3⟩ := hval 3 (by norm_num)
    simp only [displacedAssignment, displacement_two] at hm2
    simp only [displacedAssignment, displacement_three] at hm3
    have hs2 : s = 4 * Real.pi * m2 := by
      have hcast : Real.log ((2 : ℚ) : ℝ) = Real.log 2 := by norm_num
      rw [hcast] at hm2
      push_cast at hm2 ⊢
      linarith [hm2]
    have hs3 : s = 6 * Real.pi * m3 := by
      have hcast : Real.log ((3 : ℚ) : ℝ) = Real.log 3 := by norm_num
      rw [hcast] at hm3
      push_cast at hm3 ⊢
      linarith [hm3]
    have hrel : 2 * m2 = 3 * m3 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have : (4 * Real.pi * m2 : ℝ) = 6 * Real.pi * m3 := by
        rw [← hs2, hs3]
      have h2 : (2 * m2 : ℝ) = 3 * m3 := by
        exact mul_right_cancel₀ hpi (a := (2 * (m2 : ℝ)))
          (b := Real.pi) (c := (3 * (m3 : ℝ)))
          (by push_cast; linarith [this])
      exact_mod_cast h2
    refine ⟨m2 - m3, ?_⟩
    rw [hs2]
    push_cast
    have hrel' : (m2 : ℝ) = 3 * (m2 - m3) := by
      have : (2 * m2 : ℝ) = 3 * m3 := by exact_mod_cast hrel
      push_cast
      linarith
    linear_combination 12 * Real.pi * hrel'
  · rintro ⟨k, hk⟩
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := displacedPhase_zero_continuous ε hε
    refine ⟨δ, hδ, ?_⟩
    intro q hq hqδ
    rw [displacedPhase_eq_zero_of_lattice hk q]
    exact hδε q hq hqδ

/-- On the exceptional lattice with nonzero parameter, the characters
are equal while the underlying assignments remain distinct. -/
theorem lattice_character_eq_assignment_ne {k : ℤ} (hk : k ≠ 0) :
    (∀ q : ℚ, displacedPhase (12 * Real.pi * k) q =
      displacedPhase 0 q) ∧
      displacedAssignment (12 * Real.pi * k) ≠
        displacedAssignment 0 := by
  refine ⟨fun q => displacedPhase_eq_zero_of_lattice rfl q, ?_⟩
  apply displacedAssignment_ne_zero_param
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp [mul_ne_zero, hpi, hk]

end GppBridge

#print axioms GppBridge.log_prime_int_independent
#print axioms GppBridge.displacedPhase_isRationalPhaseCharacter
#print axioms GppBridge.displacedPhase_eq_zero_of_lattice
#print axioms GppBridge.displacedPhase_continuous_iff
#print axioms GppBridge.lattice_character_eq_assignment_ne
