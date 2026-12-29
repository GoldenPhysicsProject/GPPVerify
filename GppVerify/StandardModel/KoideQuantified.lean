/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import Mathlib.Tactic

/-!
# Koide relation quantified, with sector controls

Dynamics joint, attaching to `KoideRelation` (the SU(3) phase-sum
algebra: `Q = 2/3` forces `ε = √2` in the parametrization). For
charged leptons,
`Q = (m_e + m_μ + m_τ) / (√m_e + √m_μ + √m_τ)²` equals `2/3` to
six parts in a million at central PDG masses (`Q = 0.6666605`).
This module proves the numeric relation at exact scope from
interval hypotheses, with controls:

* charged leptons: `Q ∈ (0.6664, 0.6669)` over widened PDG
  intervals (`m_τ` widened to `±1 MeV` against PDG `±0.12`), an
  interval containing `2/3` of width `5 × 10⁻⁴`;
* up-type quarks `(u, c, t)`: `Q > 0.8` over widened intervals
  (central `0.8489`);
* down-type quarks `(d, s, b)`: `Q ∈ (0.715, 0.745)` over PDG
  intervals (central `0.7316`; box range `[0.7265, 0.7368]`);
* neutrinos, normal ordering, from oscillation splittings:
  `Q ≤ 0.586` at `m₁ = 0`, decreasing toward `1/3` degenerate —
  numerics-table prose only, no theorem in this module; `m₁` is
  unmeasured.

Every formalized control is bounded away from `2/3` by at least
`0.048`; the charged leptons sit within `6.2 × 10⁻⁶` centrally.
Mechanism is a candidate only: the phase geometry of
`KoideRelation` with `θ ≈ 0.222` unexplained. The claim proved is
the numeric relation and its controls. Falsifier: `Q` measured
outside the interval, or a control sector equally close to `2/3`,
kills the specialness. Proofs bound numerator and the cross term
`P = Σ√mᵢ√mⱼ` separately via `(Σ√m)² = Σm + 2P`.
-/

noncomputable section

namespace GppKoideQuantified

/-- Koide quotient of three masses. -/
def Q (m₁ m₂ m₃ : ℝ) : ℝ :=
  (m₁ + m₂ + m₃) / (Real.sqrt m₁ + Real.sqrt m₂ + Real.sqrt m₃) ^ 2

theorem sqrt_lower {a m : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ m) :
    a ≤ Real.sqrt m := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha] at this

theorem sqrt_upper {a m : ℝ} (ha : 0 ≤ a) (h : m ≤ a ^ 2) :
    Real.sqrt m ≤ a := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha] at this

/-- Explicit quotient bounds: `(Σ√m)² = Σm + 2P`; numerator and
cross term `P` bounded separately, small search. -/
theorem q_bounds {a b c nlo nhi plo phi lo hi : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : nlo ≤ a + b + c ∧ a + b + c ≤ nhi)
    (hp : plo ≤ Real.sqrt a * Real.sqrt b + Real.sqrt a * Real.sqrt c
        + Real.sqrt b * Real.sqrt c
      ∧ Real.sqrt a * Real.sqrt b + Real.sqrt a * Real.sqrt c
        + Real.sqrt b * Real.sqrt c ≤ phi)
    (hlo : lo * (nlo + 2 * phi) < nlo)
    (hhi : nhi < hi * (nhi + 2 * plo))
    (hnlo : 0 < nlo) (_hlo0 : 0 ≤ lo) (hplo : 0 ≤ plo) :
    lo < Q a b c ∧ Q a b c < hi := by
  have hS2 : (Real.sqrt a + Real.sqrt b + Real.sqrt c) ^ 2
      = (a + b + c) + 2 * (Real.sqrt a * Real.sqrt b
          + Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt c) := by
    have e1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have e2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    have e3 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
    linear_combination e1 + e2 + e3
  have hden : (0:ℝ) < (Real.sqrt a + Real.sqrt b + Real.sqrt c) ^ 2 := by
    rw [hS2]; linarith [hn.1, hp.1, hnlo, hplo]
  unfold Q
  rw [div_lt_iff₀ hden, lt_div_iff₀ hden, hS2]
  constructor <;> nlinarith [hn.1, hn.2, hp.1, hp.2, hlo, hhi]

/-- Charged leptons: `Q ∈ (0.6664, 0.6669)` over widened PDG
intervals, masses in MeV. -/
theorem leptons_near_two_thirds {me mmu mtau : ℝ}
    (he : 510 / 1000 ≤ me ∧ me ≤ 512 / 1000)
    (hmu : 10565 / 100 ≤ mmu ∧ mmu ≤ 10567 / 100)
    (htau : 177586 / 100 ≤ mtau ∧ mtau ≤ 177786 / 100) :
    6664 / 10000 < Q me mmu mtau ∧ Q me mmu mtau < 6669 / 10000 := by
  have hse1 : 7141 / 10000 ≤ Real.sqrt me :=
    sqrt_lower (by norm_num) (by linarith [he.1])
  have hse2 : Real.sqrt me ≤ 7156 / 10000 :=
    sqrt_upper (by norm_num) (by linarith [he.2])
  have hsm1 : 102785 / 10000 ≤ Real.sqrt mmu :=
    sqrt_lower (by norm_num) (by linarith [hmu.1])
  have hsm2 : Real.sqrt mmu ≤ 102796 / 10000 :=
    sqrt_upper (by norm_num) (by linarith [hmu.2])
  have hst1 : 42140 / 1000 ≤ Real.sqrt mtau :=
    sqrt_lower (by norm_num) (by linarith [htau.1])
  have hst2 : Real.sqrt mtau ≤ 42165 / 1000 :=
    sqrt_upper (by norm_num) (by linarith [htau.2])
  have hp1 := mul_le_mul hse1 hsm1 (by norm_num) (by positivity)
  have hp2 := mul_le_mul hse2 hsm2 (by positivity) (by norm_num)
  have hp3 := mul_le_mul hse1 hst1 (by norm_num) (by positivity)
  have hp4 := mul_le_mul hse2 hst2 (by positivity) (by norm_num)
  have hp5 := mul_le_mul hsm1 hst1 (by norm_num) (by positivity)
  have hp6 := mul_le_mul hsm2 hst2 (by positivity) (by norm_num)
  exact q_bounds (nlo := 188202 / 100) (nhi := 1884042 / 1000)
    (plo := 470568 / 1000) (phi := 470969 / 1000)
    (lo := 6664 / 10000) (hi := 6669 / 10000)
    (by linarith [he.1]) (by linarith [hmu.1])
    (by linarith [htau.1])
    ⟨by linarith [he.1, hmu.1, htau.1], by linarith [he.2, hmu.2, htau.2]⟩
    ⟨by linarith [hp1, hp3, hp5], by linarith [hp2, hp4, hp6]⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Up-type control: `Q > 0.8`, masses in GeV, widened intervals. -/
theorem up_type_control {mu mc mt : ℝ}
    (hu : 17 / 10000 ≤ mu ∧ mu ≤ 27 / 10000)
    (hc : 11 / 10 ≤ mc ∧ mc ≤ 145 / 100)
    (ht : 171 ≤ mt ∧ mt ≤ 174) :
    8 / 10 < Q mu mc mt := by
  have hsu1 : 41 / 1000 ≤ Real.sqrt mu :=
    sqrt_lower (by norm_num) (by linarith [hu.1])
  have hsu2 : Real.sqrt mu ≤ 52 / 1000 :=
    sqrt_upper (by norm_num) (by linarith [hu.2])
  have hsc1 : 1048 / 1000 ≤ Real.sqrt mc :=
    sqrt_lower (by norm_num) (by linarith [hc.1])
  have hsc2 : Real.sqrt mc ≤ 121 / 100 :=
    sqrt_upper (by norm_num) (by linarith [hc.2])
  have hst1 : 1307 / 100 ≤ Real.sqrt mt :=
    sqrt_lower (by norm_num) (by linarith [ht.1])
  have hst2 : Real.sqrt mt ≤ 1320 / 100 :=
    sqrt_upper (by norm_num) (by linarith [ht.2])
  have hp1 := mul_le_mul hsu1 hsc1 (by norm_num) (by positivity)
  have hp2 := mul_le_mul hsu2 hsc2 (by positivity) (by norm_num)
  have hp3 := mul_le_mul hsu1 hst1 (by norm_num) (by positivity)
  have hp4 := mul_le_mul hsu2 hst2 (by positivity) (by norm_num)
  have hp5 := mul_le_mul hsc1 hst1 (by norm_num) (by positivity)
  have hp6 := mul_le_mul hsc2 hst2 (by positivity) (by norm_num)
  exact (q_bounds (nlo := 1721017 / 10000) (nhi := 1754527 / 10000)
    (plo := 14276 / 1000) (phi := 16722 / 1000)
    (lo := 8 / 10) (hi := 1)
    (by linarith [hu.1]) (by linarith [hc.1])
    (by linarith [ht.1])
    ⟨by linarith [hu.1, hc.1, ht.1], by linarith [hu.2, hc.2, ht.2]⟩
    ⟨by linarith [hp1, hp3, hp5], by linarith [hp2, hp4, hp6]⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

/-- Down-type control: `Q ∈ (0.715, 0.745)` over PDG intervals,
masses in GeV. -/
theorem down_type_control {md ms mb : ℝ}
    (hd : 45 / 10000 ≤ md ∧ md ≤ 49 / 10000)
    (hs : 90 / 1000 ≤ ms ∧ ms ≤ 96 / 1000)
    (hb : 410 / 100 ≤ mb ∧ mb ≤ 426 / 100) :
    715 / 1000 < Q md ms mb ∧ Q md ms mb < 745 / 1000 := by
  have hsd1 : 670 / 10000 ≤ Real.sqrt md :=
    sqrt_lower (by norm_num) (by linarith [hd.1])
  have hsd2 : Real.sqrt md ≤ 700 / 10000 :=
    sqrt_upper (by norm_num) (by linarith [hd.2])
  have hss1 : 300 / 1000 ≤ Real.sqrt ms :=
    sqrt_lower (by norm_num) (by linarith [hs.1])
  have hss2 : Real.sqrt ms ≤ 310 / 1000 :=
    sqrt_upper (by norm_num) (by linarith [hs.2])
  have hsb1 : 2024 / 1000 ≤ Real.sqrt mb :=
    sqrt_lower (by norm_num) (by linarith [hb.1])
  have hsb2 : Real.sqrt mb ≤ 2065 / 1000 :=
    sqrt_upper (by norm_num) (by linarith [hb.2])
  have hp1 := mul_le_mul hsd1 hss1 (by norm_num) (by positivity)
  have hp2 := mul_le_mul hsd2 hss2 (by positivity) (by norm_num)
  have hp3 := mul_le_mul hsd1 hsb1 (by norm_num) (by positivity)
  have hp4 := mul_le_mul hsd2 hsb2 (by positivity) (by norm_num)
  have hp5 := mul_le_mul hss1 hsb1 (by norm_num) (by positivity)
  have hp6 := mul_le_mul hss2 hsb2 (by positivity) (by norm_num)
  exact q_bounds (nlo := 41945 / 10000) (nhi := 43609 / 10000)
    (plo := 762 / 1000) (phi := 807 / 1000)
    (lo := 715 / 1000) (hi := 745 / 1000)
    (by linarith [hd.1]) (by linarith [hs.1])
    (by linarith [hb.1])
    ⟨by linarith [hd.1, hs.1, hb.1], by linarith [hd.2, hs.2, hb.2]⟩
    ⟨by linarith [hp1, hp3, hp5], by linarith [hp2, hp4, hp6]⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end GppKoideQuantified

end

#print axioms GppKoideQuantified.leptons_near_two_thirds
#print axioms GppKoideQuantified.up_type_control
#print axioms GppKoideQuantified.down_type_control
