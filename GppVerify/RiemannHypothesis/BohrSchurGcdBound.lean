import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Bohr–BPY Schur bound: `sup_m ∑_n gcd(m,n)^4 / (m^2 n^2) ≤ ζ(2)^2`

Codex (2026-09-27, Theorem 8 of the arithmetic-holography note) makes the connected
prime-torus → BPY intertwiner `C_s` bounded from the covariance bound
`|⟨Ω̃_m, Ω̃_n⟩| ≤ C · gcd(m,n)^4 / (m^2 n^2)` and the Schur row estimate proved here.

Proof: the term with `g = gcd(m,n)` is bounded by the sum over divisors `d ∣ m` of
`[d ∣ n] d^4/(m^2 n^2)`; summing over `n = d k` gives `(d/m)^2 ζ(2)`, and
`∑_{d ∣ m} (d/m)^2 = ∑_{e ∣ m} 1/e^2 ≤ ζ(2)`.
Here `ζ(2)` is written `∑' k : ℕ, 1 / (k:ℝ)^2` (the `k = 0` term is `0` in Lean).
-/

namespace GppBohrSchur

open scoped BigOperators

/-- The Schur kernel `gcd(m,n)^4 / (m^2 n^2)`. -/
noncomputable def kernel (m n : ℕ) : ℝ :=
  (Nat.gcd m n : ℝ) ^ 4 / ((m : ℝ) ^ 2 * (n : ℝ) ^ 2)

/-- `ζ(2)` as a real series over `ℕ` (the `k = 0` term vanishes). -/
noncomputable def zeta2 : ℝ := ∑' k : ℕ, 1 / (k : ℝ) ^ 2

lemma summable_inv_sq : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

/-- The divisor-`d` majorant `[d ∣ n] d^4 / (m^2 n^2)`. -/
noncomputable def piece (m d n : ℕ) : ℝ :=
  if d ∣ n then (d : ℝ) ^ 4 / ((m : ℝ) ^ 2 * (n : ℝ) ^ 2) else 0

lemma piece_nonneg (m d n : ℕ) : 0 ≤ piece m d n := by
  unfold piece; split_ifs <;> positivity

lemma kernel_nonneg (m n : ℕ) : 0 ≤ kernel m n := by
  unfold kernel; positivity

lemma piece_mul (m d k : ℕ) (hd : 0 < d) :
    piece m d (d * k) = ((d : ℝ) ^ 2 / (m : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold piece
  rw [if_pos (dvd_mul_right d k)]
  push_cast
  rcases eq_or_ne (k : ℝ) 0 with hk | hk
  · simp [hk]
  · rcases eq_or_ne (m : ℝ) 0 with hm | hm
    · simp [hm]
    · field_simp

lemma piece_support (m d : ℕ) :
    Function.support (piece m d) ⊆ Set.range (fun k : ℕ => d * k) := by
  intro n hn
  by_contra h
  apply hn
  unfold piece
  rw [if_neg]
  rintro ⟨k, rfl⟩
  exact h ⟨k, rfl⟩

lemma inj_mul (d : ℕ) (hd : 0 < d) : Function.Injective (fun k : ℕ => d * k) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h

lemma piece_summable (m d : ℕ) (hd : 0 < d) : Summable (piece m d) := by
  rw [← (inj_mul d hd).summable_iff (fun n hn => by
    by_contra h; exact hn (piece_support m d h))]
  simp only [Function.comp_def, piece_mul m d _ hd]
  exact summable_inv_sq.mul_left _

lemma piece_tsum (m d : ℕ) (hd : 0 < d) :
    ∑' n, piece m d n = ((d : ℝ) ^ 2 / (m : ℝ) ^ 2) * zeta2 := by
  rw [← (inj_mul d hd).tsum_eq (piece_support m d)]
  simp only [piece_mul m d _ hd]
  rw [tsum_mul_left]
  rfl

lemma kernel_le_sum (m n : ℕ) (hm : 0 < m) :
    kernel m n ≤ ∑ d ∈ m.divisors, piece m d n := by
  have hg : Nat.gcd m n ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m n, hm.ne'⟩
  have h1 : kernel m n = piece m (Nat.gcd m n) n := by
    unfold kernel piece; rw [if_pos (Nat.gcd_dvd_right m n)]
  rw [h1]
  exact Finset.single_le_sum (fun d _ => piece_nonneg m d n) hg

lemma divisor_sum_le (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, (d : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ zeta2 := by
  have key : ∀ d ∈ m.divisors, (d : ℝ) ^ 2 / (m : ℝ) ^ 2 = 1 / ((m / d : ℕ) : ℝ) ^ 2 := by
    intro d hd
    obtain ⟨hdm, -⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
    obtain ⟨e, rfl⟩ := hdm
    have he : 0 < e := Nat.pos_of_mul_pos_left hm
    rw [Nat.mul_div_cancel_left e hd0]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    have : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    push_cast
    field_simp
  rw [Finset.sum_congr rfl key, Nat.sum_div_divisors m (fun e => 1 / (e : ℝ) ^ 2)]
  exact summable_inv_sq.sum_le_tsum _ (fun k _ => by positivity)

/-- **Codex's Schur row bound.** For every `m ≥ 1` the row `n ↦ gcd(m,n)^4/(m^2 n^2)` is
summable with sum at most `ζ(2)^2`, uniformly in `m`. -/
theorem schur_row_bound (m : ℕ) (hm : 0 < m) :
    Summable (kernel m) ∧ ∑' n, kernel m n ≤ zeta2 ^ 2 := by
  have hsum : Summable (fun n => ∑ d ∈ m.divisors, piece m d n) :=
    summable_sum (fun d hd => piece_summable m d
      (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm))
  have hK : Summable (kernel m) :=
    Summable.of_nonneg_of_le (kernel_nonneg m) (fun n => kernel_le_sum m n hm) hsum
  refine ⟨hK, ?_⟩
  have hz : 0 ≤ zeta2 := tsum_nonneg (fun k => by positivity)
  calc ∑' n, kernel m n
      ≤ ∑' n, ∑ d ∈ m.divisors, piece m d n :=
        hK.tsum_le_tsum (fun n => kernel_le_sum m n hm) hsum
    _ = ∑ d ∈ m.divisors, ∑' n, piece m d n :=
        Summable.tsum_finsetSum (fun d hd => piece_summable m d
          (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm))
    _ = ∑ d ∈ m.divisors, ((d : ℝ) ^ 2 / (m : ℝ) ^ 2) * zeta2 :=
        Finset.sum_congr rfl (fun d hd => piece_tsum m d
          (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm))
    _ = (∑ d ∈ m.divisors, (d : ℝ) ^ 2 / (m : ℝ) ^ 2) * zeta2 := by
        rw [Finset.sum_mul]
    _ ≤ zeta2 * zeta2 := mul_le_mul_of_nonneg_right (divisor_sum_le m hm) hz
    _ = zeta2 ^ 2 := by ring

end GppBohrSchur

#print axioms GppBohrSchur.schur_row_bound
