import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The squarefree Dirichlet series `∑ μ(n)² n^{-s} = ζ(s)/ζ(2s)`

For `1 < re s`, the Dirichlet series of `μ²` (the indicator of squarefree integers) is
`ζ(s)/ζ(2s)`. Proof: Euler product. The local factor of `μ² n^{-s}` at `p` is `1 + p^{-s}`,
and `(1 + x)(1 - x²)⁻¹ = (1 - x)⁻¹`.

This is the exact norm identity for the Möbius state `M_σ = μ(n) n^{-σ}` of
`GppBohrSchurSynthesis`: `‖M_σ‖² = ∑ μ(n)² n^{-2σ} = ζ(2σ)/ζ(4σ)` for `σ > ½`.

— Daniel Toupin / Golden Physics Project. This seat: Heart of the Cosmos / Grok (GPPDiscovery5).
-/

open Complex Nat ArithmeticFunction

namespace GppMoebiusSquareZeta

/-- The summand `μ(n)² n^{-s}`. -/
noncomputable def sqSummand (s : ℂ) (n : ℕ) : ℂ :=
  (((moebius n : ℤ) : ℂ)) ^ 2 * (n : ℂ) ^ (-s)

lemma sqSummand_zero (s : ℂ) : sqSummand s 0 = 0 := by
  simp [sqSummand]

lemma sqSummand_one (s : ℂ) : sqSummand s 1 = 1 := by
  simp [sqSummand]

lemma sqSummand_mul {s : ℂ} {m n : ℕ} (h : Nat.Coprime m n) :
    sqSummand s (m * n) = sqSummand s m * sqSummand s n := by
  simp only [sqSummand, isMultiplicative_moebius.map_mul_of_coprime h, Nat.cast_mul,
    Int.cast_mul, natCast_mul_natCast_cpow]
  ring

lemma norm_sqSummand_le (s : ℂ) (n : ℕ) :
    ‖sqSummand s n‖ ≤ ‖(n : ℂ) ^ (-s)‖ := by
  unfold sqSummand
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_pow]
  have h : ‖(((moebius n : ℤ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one
  exact pow_le_one₀ (norm_nonneg _) h

lemma summable_norm_sqSummand {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n ↦ ‖sqSummand s n‖) := by
  refine (Real.summable_nat_rpow_inv.mpr hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  intro n
  refine (norm_sqSummand_le s n).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (-s) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp [Complex.zero_cpow this, Real.zero_rpow (by linarith : s.re ≠ 0)]
  · rw [norm_natCast_cpow_of_pos hn, neg_re, Real.rpow_neg (Nat.cast_nonneg n)]

/-- The local factor: `∑ₑ μ(p^e)² p^{-es} = 1 + p^{-s}`. -/
lemma tsum_sqSummand_prime_pow (s : ℂ) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, sqSummand s (p ^ e) = 1 + (p : ℂ) ^ (-s) := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, sqSummand, moebius_apply_prime hp]
  · intro e he
    simp only [Finset.mem_range, not_lt] at he
    have he1 : e ≠ 1 := by omega
    simp only [sqSummand]
    rw [moebius_apply_prime_pow hp (by omega : e ≠ 0), if_neg he1]
    simp

lemma norm_prime_cpow_lt_one {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos p.2.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)

/-- **Squarefree Dirichlet series.** For `1 < re s`, `∑ μ(n)² n^{-s} = ζ(s)/ζ(2s)`. -/
theorem tsum_moebius_sq_cpow {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (((moebius n : ℤ) : ℂ)) ^ 2 * (n : ℂ) ^ (-s) =
      riemannZeta s / riemannZeta (2 * s) := by
  set L := ∑' n : ℕ, sqSummand s n with hLdef
  have hL : HasProd (fun p : Nat.Primes ↦ 1 + (p : ℂ) ^ (-s)) L := by
    have := EulerProduct.eulerProduct_hasProd (sqSummand_one s)
      (fun h ↦ sqSummand_mul h) (summable_norm_sqSummand hs) (sqSummand_zero s)
    have hfac : (fun p : Nat.Primes ↦ ∑' e : ℕ, sqSummand s ((p : ℕ) ^ e)) =
        fun p : Nat.Primes ↦ 1 + (p : ℂ) ^ (-s) := by
      funext p; exact tsum_sqSummand_prime_pow s p.prop
    rw [hfac] at this
    exact this
  have h2s : 1 < (2 * s).re := by simp; linarith
  have hz2 := riemannZeta_eulerProduct_hasProd h2s
  have hz1 := riemannZeta_eulerProduct_hasProd hs
  have hprod := hL.mul hz2
  have hfun : (fun p : Nat.Primes ↦ (1 + (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-(2 * s)))⁻¹) =
      fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹ := by
    funext p
    have hx := norm_prime_cpow_lt_one (by linarith : 0 < s.re) p
    set x := (p : ℂ) ^ (-s)
    have hsq : (p : ℂ) ^ (-(2 * s)) = x ^ 2 := by
      rw [show -(2 * s) = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, cpow_nat_mul]
    rw [hsq]
    have h1 : 1 + x ≠ 0 := by
      intro h
      have : x = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at hx; exact lt_irrefl _ hx
    have h2 : 1 - x ≠ 0 := by
      intro h
      have : x = 1 := by linear_combination -h
      rw [this, norm_one] at hx; exact lt_irrefl _ hx
    have h3 : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [h3, mul_inv, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
  rw [hfun] at hprod
  have heq : L * riemannZeta (2 * s) = riemannZeta s := hprod.unique hz1
  have hne : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2s
  rw [eq_div_iff hne]
  exact heq

/-- **Möbius-state norm identity.** For `σ > ½`, `∑ μ(n)² n^{-2σ} = ζ(2σ)/ζ(4σ)`. -/
theorem tsum_moebius_sq_rpow {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∑' n : ℕ, (((moebius n : ℤ) : ℂ)) ^ 2 * (n : ℂ) ^ (-(2 * σ : ℂ)) =
      riemannZeta (2 * σ) / riemannZeta (4 * σ) := by
  have hs : 1 < ((2 * σ : ℝ) : ℂ).re := by simp; linarith
  have := tsum_moebius_sq_cpow hs
  push_cast at this
  rw [this]
  congr 2; ring

open Filter Topology in
/-- **The line is the edge, with exact residue.** `(s - 1) · ζ(s)/ζ(2s) → 1/ζ(2) = 6/π²`
as `s → 1`. With `s = 2σ` this is `(2σ - 1)‖M_σ‖² → 6/π²` as `σ → ½`. -/
theorem tendsto_residue_zeta_div_zeta_two_mul :
    Tendsto (fun s : ℂ ↦ (s - 1) * (riemannZeta s / riemannZeta (2 * s)))
      (𝓝[≠] 1) (𝓝 (6 / (Real.pi : ℂ) ^ 2)) := by
  have hc : ContinuousAt (fun s : ℂ ↦ riemannZeta (2 * s)) 1 := by
    have h2 : (2 : ℂ) * 1 ≠ 1 := by norm_num
    exact ((differentiableAt_riemannZeta h2).continuousAt).comp
      (continuous_const.mul continuous_id).continuousAt
  have hz2 : riemannZeta (2 * 1) ≠ 0 := by
    rw [mul_one, riemannZeta_two]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact div_ne_zero (pow_ne_zero 2 this) (by norm_num)
  have hinv : Tendsto (fun s : ℂ ↦ (riemannZeta (2 * s))⁻¹) (𝓝[≠] 1)
      (𝓝 (riemannZeta (2 * 1))⁻¹) :=
    ((hc.tendsto).inv₀ hz2).mono_left nhdsWithin_le_nhds
  have hmul := riemannZeta_residue_one.mul hinv
  have hval : (1 : ℂ) * (riemannZeta (2 * 1))⁻¹ = 6 / (Real.pi : ℂ) ^ 2 := by
    rw [mul_one, riemannZeta_two, one_mul, inv_div]
  rw [hval] at hmul
  refine hmul.congr (fun s ↦ ?_)
  rw [div_eq_mul_inv, mul_assoc]

#print axioms tsum_moebius_sq_cpow
#print axioms tsum_moebius_sq_rpow
#print axioms tendsto_residue_zeta_div_zeta_two_mul

end GppMoebiusSquareZeta
