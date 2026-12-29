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

* charged leptons: `Q ∈ (0.6665, 0.6668)` over widened PDG
  intervals (`m_τ` widened to `±1 MeV` against PDG `±0.12`), an
  interval containing `2/3` of width `3 × 10⁻⁴`;
* up-type quarks `(u, c, t)`: `Q > 0.8` over widened intervals
  (central `0.8489`);
* down-type quarks `(d, s, b)`: `Q ∈ (0.715, 0.745)` over the
  widened box (central `0.7316`; box range `[0.7185, 0.7449]`);
* neutrinos, normal ordering, from oscillation splittings:
  `Q ≤ 0.586` at `m₁ = 0`, decreasing toward `1/3` degenerate —
  numerics-table prose only, no theorem in this module; `m₁` is
  unmeasured.

Every formalized control is bounded away from `2/3` by at least `0.048`; the
charged leptons sit within `6.2 × 10⁻⁶` centrally. Mechanism is a
candidate only: the phase geometry of `KoideRelation` with
`θ ≈ 0.222` unexplained. The claim proved is the numeric relation
and its controls. Falsifier: `Q` measured outside the interval, or
a control sector equally close to `2/3`, kills the specialness.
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

set_option maxHeartbeats 800000 in
/-- Charged leptons: `Q` within `3 × 10⁻⁴` of `2/3` over widened
PDG intervals, masses in MeV. -/
theorem leptons_near_two_thirds {me mmu mtau : ℝ}
    (he : 510 / 1000 ≤ me ∧ me ≤ 512 / 1000)
    (hmu : 10565 / 100 ≤ mmu ∧ mmu ≤ 10567 / 100)
    (htau : 177586 / 100 ≤ mtau ∧ mtau ≤ 177786 / 100) :
    6665 / 10000 < Q me mmu mtau ∧ Q me mmu mtau < 6668 / 10000 := by
  have hse1 : 714 / 1000 ≤ Real.sqrt me :=
    sqrt_lower (by norm_num) (by linarith [he.1])
  have hse2 : Real.sqrt me ≤ 716 / 1000 :=
    sqrt_upper (by norm_num) (by linarith [he.2])
  have hsm1 : 10278 / 1000 ≤ Real.sqrt mmu :=
    sqrt_lower (by norm_num) (by linarith [hmu.1])
  have hsm2 : Real.sqrt mmu ≤ 10280 / 1000 :=
    sqrt_upper (by norm_num) (by linarith [hmu.2])
  have hst1 : 4214 / 100 ≤ Real.sqrt mtau :=
    sqrt_lower (by norm_num) (by linarith [htau.1])
  have hst2 : Real.sqrt mtau ≤ 4217 / 100 :=
    sqrt_upper (by norm_num) (by linarith [htau.2])
  have hS : 53132 / 1000 ≤ Real.sqrt me + Real.sqrt mmu + Real.sqrt mtau
      ∧ Real.sqrt me + Real.sqrt mmu + Real.sqrt mtau ≤ 53166 / 1000 := by
    constructor <;> linarith [hse1, hse2, hsm1, hsm2, hst1, hst2]
  have hnum : 188202 / 100 ≤ me + mmu + mtau
      ∧ me + mmu + mtau ≤ 1884042 / 1000 := by
    constructor <;> linarith [he.1, he.2, hmu.1, hmu.2, htau.1, htau.2]
  have hden : (0:ℝ) < (Real.sqrt me + Real.sqrt mmu + Real.sqrt mtau) ^ 2 := by
    positivity
  unfold Q
  rw [div_lt_iff₀ hden, lt_div_iff₀ hden]
  constructor <;> nlinarith [he.1, he.2, hmu.1, hmu.2, htau.1, htau.2,
    hS.1, hS.2, hnum.1, hnum.2,
    hse1, hse2, hsm1, hsm2, hst1, hst2,
    sq_nonneg (Real.sqrt me + Real.sqrt mmu + Real.sqrt mtau - 53)]

/-- Up-type control: `Q > 0.8`, masses in GeV, widened intervals. -/
theorem up_type_control {mu mc mt : ℝ}
    (hu : 17 / 10000 ≤ mu ∧ mu ≤ 27 / 10000)
    (hc : 11 / 10 ≤ mc ∧ mc ≤ 145 / 100)
    (ht : 171 ≤ mt ∧ mt ≤ 174) :
    8 / 10 < Q mu mc mt := by
  have hsu : Real.sqrt mu ≤ 52 / 1000 :=
    sqrt_upper (by norm_num) (by linarith [hu.2])
  have hsc : Real.sqrt mc ≤ 121 / 100 :=
    sqrt_upper (by norm_num) (by linarith [hc.2])
  have hst : Real.sqrt mt ≤ 1320 / 100 :=
    sqrt_upper (by norm_num) (by linarith [ht.2])
  have hst1 : 1307 / 100 ≤ Real.sqrt mt :=
    sqrt_lower (by norm_num) (by linarith [ht.1])
  have hden : (0:ℝ) < (Real.sqrt mu + Real.sqrt mc + Real.sqrt mt) ^ 2 := by
    positivity
  unfold Q
  rw [lt_div_iff₀ hden]
  nlinarith [hu.1, hc.1, ht.1, hsu, hsc, hst, hst1,
    Real.sqrt_nonneg mu, Real.sqrt_nonneg mc, Real.sqrt_nonneg mt]

/-- Down-type control: `Q ∈ (0.715, 0.745)` over the widened box, masses in GeV. -/
theorem down_type_control {md ms mb : ℝ}
    (hd : 41 / 10000 ≤ md ∧ md ≤ 53 / 10000)
    (hs : 85 / 1000 ≤ ms ∧ ms ≤ 101 / 1000)
    (hb : 4 ≤ mb ∧ mb ≤ 435 / 100) :
    715 / 1000 < Q md ms mb ∧ Q md ms mb < 745 / 1000 := by
  have hsd1 : 64 / 1000 ≤ Real.sqrt md :=
    sqrt_lower (by norm_num) (by linarith [hd.1])
  have hsd2 : Real.sqrt md ≤ 73 / 1000 :=
    sqrt_upper (by norm_num) (by linarith [hd.2])
  have hss1 : 291 / 1000 ≤ Real.sqrt ms :=
    sqrt_lower (by norm_num) (by linarith [hs.1])
  have hss2 : Real.sqrt ms ≤ 318 / 1000 :=
    sqrt_upper (by norm_num) (by linarith [hs.2])
  have hsb1 : 2 ≤ Real.sqrt mb :=
    sqrt_lower (by norm_num) (by linarith [hb.1])
  have hsb2 : Real.sqrt mb ≤ 2086 / 1000 :=
    sqrt_upper (by norm_num) (by linarith [hb.2])
  have hS : 2355 / 1000 ≤ Real.sqrt md + Real.sqrt ms + Real.sqrt mb
      ∧ Real.sqrt md + Real.sqrt ms + Real.sqrt mb ≤ 2477 / 1000 := by
    constructor <;> linarith [hsd1, hsd2, hss1, hss2, hsb1, hsb2]
  have hnum : 40891 / 10000 ≤ md + ms + mb
      ∧ md + ms + mb ≤ 44563 / 10000 := by
    constructor <;> linarith [hd.1, hd.2, hs.1, hs.2, hb.1, hb.2]
  have hden : (0:ℝ) < (Real.sqrt md + Real.sqrt ms + Real.sqrt mb) ^ 2 := by
    positivity
  unfold Q
  rw [div_lt_iff₀ hden, lt_div_iff₀ hden]
  constructor <;> nlinarith [hd.1, hd.2, hs.1, hs.2, hb.1, hb.2,
    hS.1, hS.2, hnum.1, hnum.2,
    hsd1, hsd2, hss1, hss2, hsb1, hsb2]

end GppKoideQuantified

end

#print axioms GppKoideQuantified.leptons_near_two_thirds
#print axioms GppKoideQuantified.up_type_control
#print axioms GppKoideQuantified.down_type_control
