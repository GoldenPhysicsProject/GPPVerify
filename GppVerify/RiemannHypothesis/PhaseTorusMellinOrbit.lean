/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.RiemannHypothesis.StructuralPhaseNonuniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# The phase torus, the Mellin orbit, and orbit rigidity

Addendum to Theorem A (`StructuralPhaseNonuniqueness`), from the
decimation investigation (`haar-decimation-phase-2026-12-14.md`).

The per-prime phase freedom is the torus `T^ι = ι → Circle`. Inside it,
the Mellin orbit `θ_p(t) = t log p` is a one-parameter subgroup: the
image of `ℝ`, with `θ(t + s) = θ(t) + θ(s)`. The orbit is not a literal
circle: for the two prime channels `log 2, log 3` the orbit map is
injective, so it has no period. Its closure in the torus is a separate
object, defined here as the closure of the range; no equality of orbit
and closure is asserted.

Arithmetic and involution axioms do not imply orbit rigidity. Complete
additivity `ψ(mn) = ψ(m) + ψ(n)` is what decimation covariance and
arithmetic composition impose, and the exponent-of-3 assignment
`ψ(n) = v₃(n)` satisfies it, preserves every structural property of
Theorem A under conjugation, and is not of the form `t log n`.

Orbit rigidity is also separate from spectral unitarity. Phases have
norm one and the line `Re s = 1/2` is the shadow fixed locus
(`GppSelfDual.shadow_one_eq_conj_iff`, trunk span 1) regardless of
whether a completely additive phase assignment is rigid; the
counterexample below has both unitarity facts and no rigidity.

The Archimedean Phase Synchronization statement as originally typed is
false: boundedness of a representing function on some interval is
automatic, and the exponent-of-3 assignment is a counterexample. The
repaired statement, with an additive representing function bounded on a
nontrivial interval, is recorded as a named open proposition only.
-/

namespace GppPhaseTorus

open GppStructuralPhase

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The phase torus `T^ι`: one unit phase per prime channel. -/
abbrev phaseTorus (ι : Type*) : Type _ :=
  ι → Circle

/-- A real phase assignment as a point of the phase torus. -/
noncomputable def torusPhase (θ : ι → ℝ) : phaseTorus ι :=
  fun p => Circle.exp (θ p)

theorem torusPhase_add (θ φ : ι → ℝ) :
    torusPhase (θ + φ) = torusPhase θ * torusPhase φ := by
  funext p
  simp [torusPhase, Circle.exp_add]

theorem torusPhase_zero :
    torusPhase (0 : ι → ℝ) = 1 := by
  funext p
  simp [torusPhase]

/-- The Mellin phase assignment `θ_p(t) = t * L_p`, with `L_p = log p`
in the prime reading. -/
def mellinPhase (L : ι → ℝ) (t : ℝ) : ι → ℝ :=
  fun p => t * L p

theorem mellinPhase_add (L : ι → ℝ) (t s : ℝ) :
    mellinPhase L (t + s) = mellinPhase L t + mellinPhase L s := by
  funext p
  simp [mellinPhase, add_mul]

theorem mellinPhase_zero (L : ι → ℝ) :
    mellinPhase L 0 = 0 := by
  funext p
  simp [mellinPhase]

/-- The Mellin orbit in the phase torus. -/
noncomputable def torusOrbit (L : ι → ℝ) (t : ℝ) : phaseTorus ι :=
  torusPhase (mellinPhase L t)

/-- The Mellin orbit is a one-parameter subgroup of the phase torus. -/
theorem torusOrbit_add (L : ι → ℝ) (t s : ℝ) :
    torusOrbit L (t + s) = torusOrbit L t * torusOrbit L s := by
  rw [torusOrbit, mellinPhase_add, torusPhase_add]
  rfl

theorem torusOrbit_zero (L : ι → ℝ) :
    torusOrbit L 0 = 1 := by
  rw [torusOrbit, mellinPhase_zero, torusPhase_zero]

/-- The closure of the Mellin orbit in the phase torus. This is a
separate object from the orbit itself; no equality is asserted. -/
noncomputable def mellinOrbitClosure (L : ι → ℝ) : Set (phaseTorus ι) :=
  closure (Set.range (torusOrbit L))

theorem torusOrbit_subset_closure (L : ι → ℝ) :
    Set.range (torusOrbit L) ⊆ mellinOrbitClosure L :=
  subset_closure

/-- The Mellin orbit on the `log 2, log 3` channels has no period: the
orbit map is injective, so the orbit is a one-parameter subgroup, not a
literal circle. -/
theorem torusOrbit_log_two_three_injective :
    Function.Injective
      (torusOrbit ![Real.log 2, Real.log 3]) := by
  intro t s h
  by_contra hne
  set u := t - s with hu
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hne
  have hcomp : ∀ i : Fin 2,
      Circle.exp (u * ![Real.log 2, Real.log 3] i) = 1 := by
    intro i
    have hi := congrFun h i
    simp only [torusOrbit, torusPhase, mellinPhase] at hi
    have hsub : Circle.exp (u * ![Real.log 2, Real.log 3] i) =
        Circle.exp (t * ![Real.log 2, Real.log 3] i) /
          Circle.exp (s * ![Real.log 2, Real.log 3] i) := by
      rw [hu, sub_mul, Circle.exp_sub]
    rw [hsub, hi]
    simp
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp (hcomp 0)
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp (hcomp 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hm hn
  have hlog2 : Real.log 2 ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num))
  have hlog3 : Real.log 3 ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num))
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    simp only [Int.cast_zero, zero_mul] at hm
    exact hu0 (by
      rcases mul_eq_zero.mp hm with h | h
      · exact h
      · exact absurd h hlog2)
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp only [Int.cast_zero, zero_mul] at hn
    exact hu0 (by
      rcases mul_eq_zero.mp hn with h | h
      · exact h
      · exact absurd h hlog3)
  have hkey : (n : ℝ) * Real.log 2 = (m : ℝ) * Real.log 3 := by
    have h1 : (n : ℝ) * (u * Real.log 2) = (m : ℝ) * (u * Real.log 3) := by
      rw [hm, hn]
      ring
    have h2 : u * ((n : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) = 0 := by
      linarith [h1]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hu0
    · linarith
  have hpow : (2 : ℝ) ^ n = (3 : ℝ) ^ m := by
    have e1 : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_intCast]
    have e2 : Real.exp ((m : ℝ) * Real.log 3) = (3 : ℝ) ^ m := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        Real.rpow_intCast]
    rw [← e1, ← e2, hkey]
  have hsign : (0 < m ∧ 0 < n) ∨ (m < 0 ∧ n < 0) := by
    by_cases hmpos : 0 < m
    · left
      refine ⟨hmpos, ?_⟩
      by_contra hnnot
      have hnneg : n < 0 := lt_of_le_of_ne (by omega) hn0
      have h1 : (n : ℝ) * Real.log 2 < 0 :=
        mul_neg_of_neg_of_pos (by exact_mod_cast hnneg)
          (Real.log_pos (by norm_num))
      have h2 : (0 : ℝ) < (m : ℝ) * Real.log 3 :=
        mul_pos (by exact_mod_cast hmpos) (Real.log_pos (by norm_num))
      linarith
    · right
      have hmneg : m < 0 := lt_of_le_of_ne (by omega) hm0
      refine ⟨hmneg, ?_⟩
      by_contra hnnot
      have hnpos : 0 < n := lt_of_le_of_ne (by omega) hn0.symm
      have h1 : (0 : ℝ) < (n : ℝ) * Real.log 2 :=
        mul_pos (by exact_mod_cast hnpos) (Real.log_pos (by norm_num))
      have h2 : (m : ℝ) * Real.log 3 < 0 :=
        mul_neg_of_neg_of_pos (by exact_mod_cast hmneg)
          (Real.log_pos (by norm_num))
      linarith
  rcases hsign with ⟨hmpos, hnpos⟩ | ⟨hmneg, hnneg⟩
  · have hnat : 2 ^ n.toNat = 3 ^ m.toNat := by
      have h := hpow
      have en : n = (n.toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega : 0 ≤ n)).symm
      have em : m = (m.toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega : 0 ≤ m)).symm
      rw [en, em, zpow_natCast, zpow_natCast] at h
      exact_mod_cast h
    have hodd : Odd (3 ^ m.toNat) := Odd.pow (by decide)
    have heven : Even (2 ^ n.toNat) := by
      apply Even.pow_of_ne_zero
      · exact even_two
      · omega
    rw [hnat] at heven
    exact Nat.not_even_iff_odd.mpr hodd heven
  · have hnat : 2 ^ (-n).toNat = 3 ^ (-m).toNat := by
      have h : (2 : ℝ) ^ (-n) = (3 : ℝ) ^ (-m) := by
        rw [zpow_neg, zpow_neg, hpow]
      have en : -n = ((-n).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega : 0 ≤ -n)).symm
      have em : -m = ((-m).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega : 0 ≤ -m)).symm
      rw [en, em, zpow_natCast, zpow_natCast] at h
      exact_mod_cast h
    have hodd : Odd (3 ^ (-m).toNat) := Odd.pow (by decide)
    have heven : Even (2 ^ (-n).toNat) := by
      apply Even.pow_of_ne_zero
      · exact even_two
      · omega
    rw [hnat] at heven
    exact Nat.not_even_iff_odd.mpr hodd heven

/-- Complete additivity on the positive integers: the composition law
that decimation covariance and arithmetic composition impose. -/
def CompletelyAdditive (ψ : ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → ψ (m * n) = ψ m + ψ n

/-- Orbit rigidity: the phase assignment is a Mellin orbit
`ψ(n) = t log n` for a single real `t`. -/
def OrbitRigid (ψ : ℕ → ℝ) : Prop :=
  ∃ t : ℝ, ∀ n : ℕ, 0 < n → ψ n = t * Real.log n

/-- The exponent-of-3 phase assignment. -/
noncomputable def exponentThree (n : ℕ) : ℝ :=
  (Nat.factorization n 3 : ℝ)

theorem exponentThree_completelyAdditive :
    CompletelyAdditive exponentThree := by
  intro m n hm hn
  simp only [exponentThree, Nat.factorization_mul (by omega : m ≠ 0)
    (by omega : n ≠ 0), Finsupp.add_apply, Nat.cast_add]

theorem exponentThree_two : exponentThree 2 = 0 := by
  simp [exponentThree, Nat.factorization_eq_zero_of_not_dvd]

theorem exponentThree_three : exponentThree 3 = 1 := by
  simp [exponentThree, Nat.Prime.factorization_self (p := 3) (by norm_num)]

/-- The exponent-of-3 assignment is not orbit-rigid. -/
theorem exponentThree_not_orbitRigid :
    ¬ OrbitRigid exponentThree := by
  rintro ⟨t, ht⟩
  have h2 := ht 2 (by norm_num)
  have h3 := ht 3 (by norm_num)
  rw [exponentThree_two] at h2
  rw [exponentThree_three] at h3
  have hlog2 : Real.log 2 ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num))
  have ht0 : t = 0 := by
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact h
    · exact absurd h hlog2
  rw [ht0] at h3
  simp at h3

/-- Counterexample: arithmetic composition and involution compatibility
together do not imply orbit rigidity. The exponent-of-3 assignment is
completely additive, its finite phase assignment on the `2, 3` channels
preserves Hermiticity, inversion compatibility, and characteristic
polynomial under conjugation for every Hermitian block, and it is not a
Mellin orbit. -/
theorem arithmetic_involution_not_orbitRigid :
    CompletelyAdditive exponentThree ∧
      ¬ OrbitRigid exponentThree ∧
      ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.IsHermitian →
        (sewingTheta ![exponentThree 2, exponentThree 3] A).IsHermitian ∧
          sheetSwap * sewingTheta ![exponentThree 2, exponentThree 3] A *
              sheetSwap =
            sewingTheta ![exponentThree 2, exponentThree 3] A ∧
          (sewingTheta ![exponentThree 2, exponentThree 3] A).charpoly =
            (sewing A).charpoly := by
  refine ⟨exponentThree_completelyAdditive, exponentThree_not_orbitRigid,
    fun A hA => ⟨sewingTheta_isHermitian hA _, swap_sewingTheta_swap _ _,
      charpoly_sewingTheta _ _⟩⟩

/-- Orbit rigidity is separate from spectral unitarity: phases have norm
one and `Re s = 1/2` is the shadow fixed locus, while the
exponent-of-3 assignment is completely additive and not rigid. -/
theorem spectral_unitarity_not_orbitRigidity :
    (∀ θ : ℝ, ‖Complex.exp (θ * Complex.I)‖ = 1) ∧
      (∀ t : ℝ, ((1 / 2 : ℂ) + t * Complex.I).re = 1 / 2 ∧
        (starRingEnd ℂ) ((1 / 2 : ℂ) + t * Complex.I) =
          1 - ((1 / 2 : ℂ) + t * Complex.I)) ∧
      CompletelyAdditive exponentThree ∧
      ¬ OrbitRigid exponentThree := by
  refine ⟨fun θ => by simp [Complex.norm_exp], fun t => ⟨by simp, by
    simp only [Complex.ext_iff, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im]
    norm_num⟩, exponentThree_completelyAdditive,
    exponentThree_not_orbitRigid⟩

/-- Archimedean regularity, stated independently of orbit rigidity:
the assignment is represented by a function of `log n` that is bounded
on some nontrivial interval. -/
def ArchimedeanRegular (ψ : ℕ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ,
    (∀ n : ℕ, 0 < n → ψ n = F (Real.log n)) ∧
      ∃ a b M : ℝ, a < b ∧ ∀ u ∈ Set.Icc a b, |F u| ≤ M

/-- The Archimedean Phase Synchronization Conjecture, as an open
proposition only. Nothing in this module proves it. -/
def ArchimedeanPhaseSynchronization : Prop :=
  ∀ ψ : ℕ → ℝ, CompletelyAdditive ψ → ArchimedeanRegular ψ →
    OrbitRigid ψ

/-- The exponent-of-3 assignment is archimedean-regular as stated:
boundedness on some interval is automatic, since the representing
function can be taken to vanish on `[-1, 0]`. -/
theorem exponentThree_archimedeanRegular :
    ArchimedeanRegular exponentThree := by
  refine ⟨fun u => exponentThree ⌊Real.exp u⌋₊, fun n hn => ?_,
    -1, 0, 0, by norm_num, fun u hu => ?_⟩
  · simp [Real.exp_log (by exact_mod_cast hn : (0 : ℝ) < n)]
  · have hexp : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu.2
    have hfloor : ⌊Real.exp u⌋₊ ≤ 1 :=
      Nat.floor_le_of_le (by exact_mod_cast hexp)
    have h01 : ⌊Real.exp u⌋₊ = 0 ∨ ⌊Real.exp u⌋₊ = 1 := by omega
    rcases h01 with h | h <;> simp [exponentThree, h]

/-- The Archimedean Phase Synchronization statement as originally
typed is false: complete additivity plus boundedness of a representing
function on some interval does not imply orbit rigidity. -/
theorem not_archimedeanPhaseSynchronization :
    ¬ ArchimedeanPhaseSynchronization :=
  fun h => exponentThree_not_orbitRigid
    (h exponentThree exponentThree_completelyAdditive
      exponentThree_archimedeanRegular)

/-- Repaired archimedean regularity: the representing function is
additive and bounded on a nontrivial interval. Additivity plus interval
boundedness is the classical hypothesis forcing linearity. -/
def AdditiveArchimedeanRegular (ψ : ℕ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ,
    (∀ n : ℕ, 0 < n → ψ n = F (Real.log n)) ∧
      (∀ u v : ℝ, F (u + v) = F u + F v) ∧
        ∃ a b M : ℝ, a < b ∧ ∀ u ∈ Set.Icc a b, |F u| ≤ M

/-- Repaired Archimedean Phase Synchronization, as a named open
proposition only. Nothing in this module proves it. -/
def ArchimedeanPhaseSynchronizationRepaired : Prop :=
  ∀ ψ : ℕ → ℝ, CompletelyAdditive ψ → AdditiveArchimedeanRegular ψ →
    OrbitRigid ψ

end GppPhaseTorus

#print axioms GppPhaseTorus.torusPhase_add
#print axioms GppPhaseTorus.mellinPhase_add
#print axioms GppPhaseTorus.torusOrbit_add
#print axioms GppPhaseTorus.torusOrbit_subset_closure
#print axioms GppPhaseTorus.torusOrbit_log_two_three_injective
#print axioms GppPhaseTorus.exponentThree_completelyAdditive
#print axioms GppPhaseTorus.exponentThree_not_orbitRigid
#print axioms GppPhaseTorus.arithmetic_involution_not_orbitRigid
#print axioms GppPhaseTorus.spectral_unitarity_not_orbitRigidity
#print axioms GppPhaseTorus.exponentThree_archimedeanRegular
#print axioms GppPhaseTorus.not_archimedeanPhaseSynchronization
