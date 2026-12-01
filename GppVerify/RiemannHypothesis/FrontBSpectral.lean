/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements approved in scope by Touchstone, bridge d93928f5)
-/
import GppVerify.RiemannHypothesis.FrontBEmbed

/-!
# The positive-definite function of the generator `e_1` on `ℚ₊^×` (analytic layer, spectral fragment)

`e_1 ∈ K` is the image of the Smith unit vector `u_1` (the sawtooth `f_1`). Its orbit under the dilations
`U_m e_1 = e_m` has the Gram `⟨U_a e_1, U_b e_1⟩ = gcd(a,b)² / (12 a b)` (`inner_UK_e1`), the sawtooth Gram
`S_{ab}`; for a positive rational `q` this gives the positive-definite function of `ℚ₊^×`

  `⟨U_q e_1, e_1⟩ = 1 / (12 · num(q) · den(q))`  (`f_K_eq`),

and it factors over the primes, `num(q) · den(q) = ∏_p p^{|v_p(q)|}` (`f_K_prod`): the Fourier coefficient
of the generator's spectral measure at `v_p(q) = k` is `p^{−|k|}`.
-/

open Finset TensorProduct
noncomputable section
namespace GppSmith

theorem div_gcd_eq_one_iff {d a : ℕ} (hd : 0 < d) : d / Nat.gcd d a = 1 ↔ d ∣ a := by
  constructor
  · intro h
    have h1 : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
    have h2 := Nat.div_mul_cancel h1
    rw [h] at h2
    have hdg : Nat.gcd d a = d := by omega
    have := Nat.gcd_dvd_right d a
    rwa [hdg] at this
  · intro h
    rw [Nat.gcd_eq_left h, Nat.div_self hd]

theorem dilFin_unit_apply {a : ℕ} (ha : 0 < a) (c : ℕ) :
    ((dilFin a ha (unitH 1) : Hfin) : ℕ → ℚ) c = (1 / (a : ℚ)) * (if c / Nat.gcd c a = 1 then 1 else 0) := by
  rw [dilFin_coe, smithDil, unitH_apply]

theorem dilFin_unit_support {a : ℕ} (ha : 0 < a) (c : ℕ) (hc : a < c) :
    ((dilFin a ha (unitH 1) : Hfin) : ℕ → ℚ) c = 0 := by
  rw [dilFin_unit_apply]
  have : ¬ c / Nat.gcd c a = 1 := fun h => by
    have := Nat.le_of_dvd ha ((div_gcd_eq_one_iff (by omega)).1 h)
    omega
  simp [this]

/-- **The sawtooth Gram of the dilated generator**, `⟨V_a u_1, V_b u_1⟩ = gcd(a,b)²/(12ab)`. -/
theorem pairF_dil_unit {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    pairF (dilFin a ha (unitH 1)) (dilFin b hb (unitH 1)) = ((Nat.gcd a b : ℚ) ^ 2) / (12 * a * b) := by
  rw [pairF_eq_sum (N := a) (fun e he => dilFin_unit_support ha e he)]
  have hterm : ∀ d ∈ Icc 1 a,
      ((J2 d : ℚ) / 12) * ((dilFin a ha (unitH 1) : Hfin) : ℕ → ℚ) d * ((dilFin b hb (unitH 1) : Hfin) : ℕ → ℚ) d =
        (if d ∣ Nat.gcd a b then (J2 d : ℚ) else 0) / (12 * a * b) := by
    intro d hd
    have hd1 : 0 < d := (mem_Icc.1 hd).1
    rw [dilFin_unit_apply, dilFin_unit_apply]
    simp only [div_gcd_eq_one_iff hd1, Nat.dvd_gcd_iff]
    by_cases h1 : d ∣ a
    · by_cases h2 : d ∣ b
      · simp [h1, h2]; field_simp
      · simp [h1, h2]
    · simp [h1]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_filter]
  have hfs : (Icc 1 a).filter (fun d => d ∣ Nat.gcd a b) = (Nat.gcd a b).divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, (Nat.gcd_pos_of_pos_left b ha).ne'⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.gcd_pos_of_pos_left b ha), Nat.le_of_dvd ha (h.trans (Nat.gcd_dvd_left a b))⟩, h⟩
  rw [hfs]
  have hs := sum_divisors_J2 (Nat.gcd a b) (Nat.gcd_pos_of_pos_left b ha)
  have hq : ∑ d ∈ (Nat.gcd a b).divisors, (J2 d : ℚ) = (Nat.gcd a b : ℚ) ^ 2 := by
    exact_mod_cast hs
  rw [hq]

/-- **The generator `e_1 ∈ K`:** the image of the Smith unit vector `u_1` (the sawtooth `f_1`) at level one. -/
def e1K : K := eK (embR idx1 ((1 : ℝ) ⊗ₜ[ℚ] unitH 1))

theorem UK_e1K (m : ℕ) (hm : 0 < m) :
    UK m hm e1K = eK (embR idx1 ((1 : ℝ) ⊗ₜ[ℚ] dilFin m hm (unitH 1))) := by
  rw [e1K, UK_eK]
  simp [embR, Uext_emb]

/-- **The Gram of the dilation orbit of `e_1`:** `⟨U_a e_1, U_b e_1⟩ = gcd(a,b)² / (12ab)`. -/
theorem inner_UK_e1K {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    inner ℝ (UK a ha e1K) (UK b hb e1K) = ((Nat.gcd a b : ℝ) ^ 2) / (12 * a * b) := by
  rw [UK_e1K, UK_e1K, inner_eK]
  simp only [embR, LinearMap.baseChange_tmul, PhiR_tmul, Phi_emb_same, pairF_dil_unit]
  push_cast
  ring

theorem UK_comm_UKq {q : ℚ} (hq : 0 < q) (d : ℕ) (hd : 0 < d) (k : K) :
    UK d hd (UKq q hq k) = UKq q hq (UK d hd k) := by
  have hden : (0 : ℕ) < q.den := q.den_pos
  have hnum := num_pos' hq
  obtain ⟨j, rfl⟩ : ∃ j, UK q.den hden j = k := ⟨(UK q.den hden).symm k, (UK _ _).apply_symm_apply k⟩
  rw [UKq_UK hq hnum hden (mul_den_cast' hq), UK_comm d q.den hd hden j,
    UKq_UK hq hnum hden (mul_den_cast' hq)]
  exact UK_comm d q.num.toNat hd hnum j

/-- **`f_K(q) = ⟨U_q e_1, e_1⟩ = 1/(12 · num(q) · den(q))`** for a positive rational `q`: the
positive-definite function on `ℚ₊^×` of the generator of `K`. -/
theorem f_K_eq {q : ℚ} (hq : 0 < q) :
    inner ℝ (UKq q hq e1K) e1K = 1 / (12 * (q.num.toNat : ℝ) * (q.den : ℝ)) := by
  have hden : (0 : ℕ) < q.den := q.den_pos
  have hnum := num_pos' hq
  have h1 : inner ℝ (UKq q hq e1K) e1K =
      inner ℝ (UK q.den hden (UKq q hq e1K)) (UK q.den hden e1K) :=
    ((UK q.den hden).inner_map_map _ _).symm
  rw [h1, UK_comm_UKq hq q.den hden e1K, UKq_UK hq hnum hden (mul_den_cast' hq)]
  rw [inner_UK_e1K hnum hden]
  have hcop : Nat.gcd q.num.toNat q.den = 1 := by
    have := q.reduced
    have e : q.num.toNat = q.num.natAbs := by have := Rat.num_pos.2 hq; omega
    rw [e]; exact this
  rw [hcop]
  have hn : (0 : ℝ) < q.num.toNat := by exact_mod_cast hnum
  have hd : (0 : ℝ) < q.den := by exact_mod_cast hden
  push_cast
  field_simp

/-- **The prime-wise form:** for a prime `p`, the exponent of `p` in `num(q) · den(q)` is `|v_p(q)|`.
Hence `1/(12 num(q) den(q)) = (1/12) ∏_p p^{−|v_p(q)|}`: the Fourier coefficient of the spectral measure
at `v_p(q) = k` is `p^{−|k|}`. -/
theorem factorization_num_mul_den {q : ℚ} (hq : 0 < q) {p : ℕ} (hp : p.Prime) :
    (q.num.toNat * q.den).factorization p = (padicValRat p q).natAbs := by
  have hnum := num_pos' hq
  have hden : (0 : ℕ) < q.den := q.den_pos
  have e : q.num.toNat = q.num.natAbs := by have := Rat.num_pos.2 hq; omega
  have hcop : Nat.Coprime q.num.toNat q.den := by rw [e]; exact q.reduced
  rw [Nat.factorization_mul hnum.ne' hden.ne', Finsupp.add_apply]
  have hv : padicValRat p q = (padicValNat p q.num.toNat : ℤ) - (padicValNat p q.den : ℤ) := by
    rw [padicValRat, padicValInt, e]
  rw [hv, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  have hdisj : padicValNat p q.num.toNat = 0 ∨ padicValNat p q.den = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : p ∣ q.num.toNat := dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.2 hcon.1)
    have h2 : p ∣ q.den := dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.2 hcon.2)
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop h1 h2)
  rcases hdisj with h | h <;> simp [h]

#print axioms GppSmith.inner_UK_e1K
#print axioms GppSmith.f_K_eq
#print axioms GppSmith.factorization_num_mul_den

end GppSmith
