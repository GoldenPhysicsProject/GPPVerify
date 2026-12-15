/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.QuantumFieldTheory.WickTheorem
import Mathlib.Tactic

/-!
# Wick's theorem, general form

The pairing sum over a list of field labels, defined by pairing the
first label with each later label in turn, with the fermionic sign of
the crossing, and recursing on the remainder. This is the Pfaffian
pairing sum for the covariance `C`, in recursive form.

Exact hypotheses for the moment theorem: a moment functional `M` on
lists of labels with `M [] = 1` and the Gaussian recursion
`M (a :: l) = ∑ i, (-1)^i * C a (l.get i) * M (l.eraseIdx i)`.
Under exactly those hypotheses `M` equals the pairing sum on every
list, odd-length moments vanish, and the `2k`-point moment is the
pairing sum. No symmetry hypothesis on `C` is needed for these
conclusions; the recursion is the hypothesis.

Concrete connection: for the free-field covariance
`C a b = if a = b then 1 else 0`, the four-label pairing sum is the
signed three-pairing formula, hence equals the four-field vacuum
expectation by the finite Wick theorem.
-/

namespace GppGeneralWick

variable {ι : Type*}

/-- The Pfaffian pairing sum for covariance `C` over a list of field
labels: pair the first label with each later label, fermionic sign
`(-1)^i` for the crossing, recurse on the remainder. -/
def pairingSum (C : ι → ι → ℂ) : List ι → ℂ
  | [] => 1
  | a :: l => ∑ i : Fin l.length,
      (-1 : ℂ) ^ (i : ℕ) * C a (l.get i) * pairingSum C (l.eraseIdx i)
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have _hi := i.isLt
  have hlen : (l.eraseIdx i).length ≤ l.length :=
    List.length_eraseIdx_le _ _
  omega

theorem pairingSum_nil (C : ι → ι → ℂ) : pairingSum C [] = 1 := by
  rw [pairingSum]

theorem pairingSum_cons (C : ι → ι → ℂ) (a : ι) (l : List ι) :
    pairingSum C (a :: l) = ∑ i : Fin l.length,
      (-1 : ℂ) ^ (i : ℕ) * C a (l.get i) * pairingSum C (l.eraseIdx i) := by
  rw [pairingSum]

/-- Odd products vanish: the pairing sum over an odd-length list of
labels is zero. -/
theorem pairingSum_odd (C : ι → ι → ℂ) :
    ∀ l : List ι, Odd l.length → pairingSum C l = 0
  | [], h => by simp at h
  | a :: l, h => by
      rw [pairingSum_cons]
      apply Finset.sum_eq_zero
      intro i _
      have hodd : Odd (l.eraseIdx i).length := by
        have hlen : (l.eraseIdx i).length = l.length - 1 :=
          List.length_eraseIdx_of_lt i.isLt
        rw [List.length_cons] at h
        obtain ⟨k, hk⟩ := h
        have _hi := i.isLt
        refine ⟨k - 1, ?_⟩
        omega
      rw [pairingSum_odd C (l.eraseIdx i) hodd, mul_zero]
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have _hi := i.isLt
  have hlen : (l.eraseIdx i).length ≤ l.length :=
    List.length_eraseIdx_le _ _
  omega

/-- **General Wick theorem.** A moment functional satisfying exactly
`M [] = 1` and the Gaussian recursion for covariance `C` equals the
Pfaffian pairing sum on every list of labels. In particular the
`2k`-point moment is the pairing sum over pairings of the `2k`
labels, and odd moments vanish. -/
theorem wick_theorem (C : ι → ι → ℂ) (M : List ι → ℂ)
    (h0 : M [] = 1)
    (hrec : ∀ (a : ι) (l : List ι), M (a :: l) = ∑ i : Fin l.length,
      (-1 : ℂ) ^ (i : ℕ) * C a (l.get i) * M (l.eraseIdx i)) :
    ∀ l : List ι, M l = pairingSum C l
  | [] => by rw [h0, pairingSum_nil]
  | a :: l => by
      rw [hrec a l, pairingSum_cons]
      apply Finset.sum_congr rfl
      intro i _
      rw [wick_theorem C M h0 hrec (l.eraseIdx i)]
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have _hi := i.isLt
  have hlen : (l.eraseIdx i).length ≤ l.length :=
    List.length_eraseIdx_le _ _
  omega

/-- Odd moments vanish under the exact hypotheses of the general
Wick theorem. -/
theorem odd_moment_vanishes (C : ι → ι → ℂ) (M : List ι → ℂ)
    (h0 : M [] = 1)
    (hrec : ∀ (a : ι) (l : List ι), M (a :: l) = ∑ i : Fin l.length,
      (-1 : ℂ) ^ (i : ℕ) * C a (l.get i) * M (l.eraseIdx i))
    (l : List ι) (hl : Odd l.length) :
    M l = 0 := by
  rw [wick_theorem C M h0 hrec l]
  exact pairingSum_odd C l hl

/-- The `2k`-point moment is the Pfaffian pairing sum, under the exact
hypotheses of the general Wick theorem. -/
theorem even_moment_pairing_sum (C : ι → ι → ℂ) (M : List ι → ℂ)
    (h0 : M [] = 1)
    (hrec : ∀ (a : ι) (l : List ι), M (a :: l) = ∑ i : Fin l.length,
      (-1 : ℂ) ^ (i : ℕ) * C a (l.get i) * M (l.eraseIdx i))
    (k : ℕ) (l : List ι) (_hl : l.length = 2 * k) :
    M l = pairingSum C l :=
  wick_theorem C M h0 hrec l

section Concrete

variable {n : ℕ}

/-- Free-field covariance: the two-point function. -/
noncomputable def freeCovariance (a b : Fin n) : ℂ :=
  if a = b then 1 else 0

/-- The four-label pairing sum for the free-field covariance is the
signed sum over the three pairings. -/
theorem pairingSum_four (a b c d : Fin n) :
    pairingSum freeCovariance [a, b, c, d] =
      (if a = b then (1 : ℂ) else 0) * (if c = d then 1 else 0) -
      (if a = c then (1 : ℂ) else 0) * (if b = d then 1 else 0) +
      (if a = d then (1 : ℂ) else 0) * (if b = c then 1 else 0) := by
  rw [pairingSum_cons]
  simp [Fin.sum_univ_three, pairingSum_cons, pairingSum_nil,
    freeCovariance]
  split_ifs <;> norm_num

/-- The four-field vacuum expectation is the pairing sum: the general
pairing sum agrees with the concrete finite Wick theorem. -/
theorem four_point_pairing_sum (a b c d : Fin n) :
    GppVacuumTwoPoint.ip GppCARFock.vacuum
      (GppVacuumTwoPoint.field a (GppVacuumTwoPoint.field b
        (GppVacuumTwoPoint.field c (GppVacuumTwoPoint.field d
          GppCARFock.vacuum)))) =
      pairingSum freeCovariance [a, b, c, d] := by
  rw [pairingSum_four]
  exact GppWickTheorem.four_point_wick a b c d

end Concrete

end GppGeneralWick

#print axioms GppGeneralWick.pairingSum_odd
#print axioms GppGeneralWick.wick_theorem
#print axioms GppGeneralWick.odd_moment_vanishes
#print axioms GppGeneralWick.even_moment_pairing_sum
#print axioms GppGeneralWick.pairingSum_four
#print axioms GppGeneralWick.four_point_pairing_sum
