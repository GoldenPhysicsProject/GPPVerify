import GppVerify.RiemannHypothesis.ECorrKleinReality

/-!
# Diameter position: per-channel positivity, orientation signs, translation covariance

The joint sewing datum at centre `τ` marks its own diameter
`diameter τ = {s : ℂ | s.im = τ}` with centre `centre τ = 1 / 2 + τ * I` on it.
This module formalises the elementary coefficient-level content of the
position question: what pins `diameter τ` to `diameter 0`, equivalently
`τ = 0`, and what merely transports with `τ`.

## Results

* `cos_eq_one_of_nonneg_cos_nat_mul`: the tower lemma. If
  `0 ≤ cos (k * θ)` for every `k : ℕ`, then `cos θ = 1`. The proof is the
  doubling dynamics `1 - cos (2 ^ (j+1) * θ) = 2 * (1 - cos (2 ^ j * θ)) *
  (1 + cos (2 ^ j * θ)) ≥ 2 * (1 - cos (2 ^ j * θ))`, so
  `2 ^ j * (1 - cos θ) ≤ 1` for every `j`. Only the prime-power tower
  `k = 2 ^ j` at one prime is used; no prime distribution input.
* `PosPrime α`: per-channel prime positivity, `0 ≤ (α n).re` at every
  positive `n` (no P/C sign swap in the signed assembly).
  `tau_eq_zero_of_posPrime_globalCompat`: under complete multiplicativity
  and global compatibility, `PosPrime` pins `τ = 0`, through the towers at
  `3` and `5` alone. On the dilation line this is an equivalence
  (`posPrime_mTau_iff`).
* `OrientMult α`: orientation multiplicativity. At each prime there is a
  sign `ε ∈ {1, -1}` with `0 ≤ ε ^ k * (α p ^ k).re` for every `k`: the
  channel sign at the `k`-fold self-gluing of the prime boundary is the
  `k`-th power of the prime orientation sign, and the oriented channel
  weight is nonnegative. `OrientMult` does not imply `PosPrime`: the flip
  character satisfies it (`orientMult_flipChar`) while failing `PosPrime`
  (`not_posPrime_flipChar`). The real shift
  satisfies `PosPrime` (`posPrime_alphaTheta`) while failing unitarity
  (`GppECorrKleinReality.alphaTheta_not_unimodular`).
  `tau_eq_zero_of_orientMult_globalCompat`: under global compatibility it
  still pins `τ = 0`, through the towers at `3` and `5`.
* `OrientConst α`: one constant orientation sign per prime tower.
  `tau_eq_zero_of_orientConst_globalCompat`: under global compatibility it
  pins `τ = 0` (the `k = 0` channel forces the sign to be `1`, reducing to
  the tower lemma).
* Falsifier receipts at `τ = 1`: `re_mTau_one_five_neg` (`Re α(5) < 0`, so
  `PosPrime` fails, `not_posPrime_mTau_one`) and
  `not_orientMult_mTau_one` (at the prime `2` the sign is forced to `1` by
  `k = 1` and contradicted at `k = 3`, the channel `n = 8`).
* Translation covariance: `mTau_add` (the gauge datum at `τ + a` is the
  product of the data at `τ` and at `a`), `centre_add`, `diameter_add_image`
  (translation by `a * I` carries `diameter τ` to `diameter (τ + a)`), and
  `centre_mem_diameter` (the centre lies on the marked diameter for every
  `τ`). The diameter and centre are defined by their imaginary coordinate
  (`diameter τ = {s | s.im = τ}`, `centre τ = 1 / 2 + τ * I`), so
  `centre_mem_diameter`, `tau_eq_zero_of_diameter_eq` and
  `tau_eq_zero_of_centre_eq` are definitional bookkeeping: equality with the
  fixed diameter or centre is `τ = 0` by definition. The non-definitional
  content is the per-channel clauses (`PosPrime`, `OrientMult`,
  `OrientConst`) above. And
  `posPrime_not_translation_invariant` records that per-channel positivity
  is not transported by translation, unlike the joint relations.

Exact scope. Everything is pointwise algebra and elementary trigonometry on
coefficient sequences. No sewing operator, signed assembly, or orientation
line is constructed here, and neither `PosPrime` nor orientation
multiplicativity is derived from sewing data: the theorems state exactly
what those orientation clauses would supply, the controls state which gates
(global compatibility, unitarity) must accompany them, and the receipts
locate the step that fails on the dilation line at `τ = 1`. `s = Δ`
regardless; this is the mechanism layer.

Unconditional. No `sorry`, no axioms beyond the standard three, no named
premises.
-/

namespace GppECorrDiameterPosition

open GppAdditiveCoupling GppSewingFormSpec GppSewingAdjunctionIndependence
  GppECorrKleinReality

/-! ### The tower lemma -/

/-- **Tower lemma.** If `cos (k * θ) ≥ 0` for every `k`, then `cos θ = 1`.
Only the doubling subsequence `k = 2 ^ j` is used: nonnegativity there gives
`2 ^ j * (1 - cos θ) ≤ 1 - cos (2 ^ j * θ) ≤ 1` for every `j`. -/
theorem cos_eq_one_of_nonneg_cos_nat_mul {θ : ℝ}
    (h : ∀ k : ℕ, 0 ≤ Real.cos ((k : ℝ) * θ)) : Real.cos θ = 1 := by
  have hclaim : ∀ j : ℕ,
      (2 : ℝ) ^ j * (1 - Real.cos θ) ≤
        1 - Real.cos (((2 ^ j : ℕ) : ℝ) * θ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      set x : ℝ := Real.cos (((2 ^ j : ℕ) : ℝ) * θ) with hx
      have hx0 : 0 ≤ x := h (2 ^ j)
      have hx1 : x ≤ 1 := Real.cos_le_one _
      have hsucc : Real.cos (((2 ^ (j + 1) : ℕ) : ℝ) * θ) = 2 * x ^ 2 - 1 := by
        have e : ((2 ^ (j + 1) : ℕ) : ℝ) * θ = 2 * (((2 ^ j : ℕ) : ℝ) * θ) := by
          push_cast
          ring
        rw [e, Real.cos_two_mul]
      rw [hsucc, pow_succ]
      nlinarith [ih, mul_nonneg (sub_nonneg.mpr hx1) hx0]
  by_contra hc
  have hlt : Real.cos θ < 1 := lt_of_le_of_ne (Real.cos_le_one θ) hc
  have hpos : (0 : ℝ) < 1 - Real.cos θ := by linarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / (1 - Real.cos θ))
    (by norm_num : (1 : ℝ) < 2)
  have hj' : (1 : ℝ) < (2 : ℝ) ^ j * (1 - Real.cos θ) :=
    (div_lt_iff₀ hpos).mp hj
  have hnn : 0 ≤ Real.cos (((2 ^ j : ℕ) : ℝ) * θ) := h (2 ^ j)
  have := hclaim j
  linarith

/-- If `cos θ = 1` then `sin θ = 0`. -/
theorem sin_eq_zero_of_cos_eq_one {θ : ℝ} (h : Real.cos θ = 1) :
    Real.sin θ = 0 := by
  have hsq : Real.sin θ ^ 2 = 0 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [h] at this
    linarith
  exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hsq

/-! ### Orientation clauses -/

/-- Per-channel prime positivity: every channel weight `Re α(n)` is
nonnegative, no P/C sign swap. -/
def PosPrime (α : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 ≤ (α n).re

/-- Orientation multiplicativity: at each prime, one orientation sign
`ε ∈ {1, -1}` whose powers orient the whole prime-power tower, with
nonnegative oriented channel weights. -/
def OrientMult (α : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∀ k : ℕ, 0 ≤ ε ^ k * (α p ^ k).re

/-- One constant orientation sign per prime tower, with nonnegative oriented
channel weights. -/
def OrientConst (α : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∀ k : ℕ, 0 ≤ ε * (α p ^ k).re

/-! ### The anchors under global compatibility -/

/-- The imaginary part at a prime under global compatibility is the sine of
the centre times the prime lag. -/
theorem im_of_globalCompat {α : ℕ → ℂ} {τ : ℝ} (h : GlobalCompat α τ)
    {p : ℕ} (hp : p.Prime) : (α p).im = Real.sin (τ * Real.log p) := by
  rw [h p hp, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]

/-- Tower positivity at one prime kills the sine at that prime. -/
theorem sin_eq_zero_of_towerPos {α : ℕ → ℂ} {τ : ℝ} (h : GlobalCompat α τ)
    {p : ℕ} (hp : p.Prime) (hpos : ∀ k : ℕ, 0 ≤ (α p ^ k).re) :
    Real.sin (τ * Real.log p) = 0 := by
  apply sin_eq_zero_of_cos_eq_one
  apply cos_eq_one_of_nonneg_cos_nat_mul
  intro k
  have hk := hpos k
  rw [globalCompat_coeff h hp k] at hk
  have e : (k : ℝ) * τ * Real.log p = (k : ℝ) * (τ * Real.log p) := by ring
  rwa [e] at hk

/-- Complete multiplicativity reads the prime-power value as the power of
the prime value. -/
theorem alpha_pow_of_compMult {α : ℕ → ℂ} (hM : CompMult α) {p : ℕ}
    (hp : 1 ≤ p) (k : ℕ) : α (p ^ k) = (α p) ^ k := by
  induction k with
  | zero => simp [hM.1]
  | succ k ih =>
    rw [pow_succ, hM.2 (p ^ k) p (Nat.one_le_pow k p hp) hp, ih, pow_succ]

/-- **`PosPrime` pins the centre.** Under complete multiplicativity and
global compatibility, per-channel prime positivity forces `τ = 0`, through
the prime-power towers at `3` and `5` alone. -/
theorem tau_eq_zero_of_posPrime_globalCompat {α : ℕ → ℂ} {τ : ℝ}
    (hM : CompMult α) (h : GlobalCompat α τ) (hpos : PosPrime α) : τ = 0 := by
  apply tau_eq_zero_of_im_three_five h
  · rw [im_of_globalCompat h Nat.prime_three]
    apply sin_eq_zero_of_towerPos h Nat.prime_three
    intro k
    rw [← alpha_pow_of_compMult hM (by norm_num : 1 ≤ 3) k]
    exact hpos (3 ^ k) (Nat.one_le_pow k 3 (by norm_num))
  · rw [im_of_globalCompat h Nat.prime_five]
    apply sin_eq_zero_of_towerPos h Nat.prime_five
    intro k
    rw [← alpha_pow_of_compMult hM (by norm_num : 1 ≤ 5) k]
    exact hpos (5 ^ k) (Nat.one_le_pow k 5 (by norm_num))

/-- Orientation multiplicativity at one prime kills the sine at that prime:
the sign `ε = -1` case is the tower lemma at the shifted angle `θ + π`. -/
theorem sin_eq_zero_of_orientMult {α : ℕ → ℂ} {τ : ℝ}
    (h : GlobalCompat α τ) {p : ℕ} (hp : p.Prime)
    (hor : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ k : ℕ, 0 ≤ ε ^ k * (α p ^ k).re) :
    Real.sin (τ * Real.log p) = 0 := by
  obtain ⟨ε, hε, hk⟩ := hor
  rcases hε with rfl | rfl
  · apply sin_eq_zero_of_towerPos h hp
    intro k
    simpa using hk k
  · -- `(-1) ^ k * cos (k * θ) = cos (k * (θ + π))`
    have hcos : ∀ k : ℕ,
        Real.cos ((k : ℝ) * (τ * Real.log p + Real.pi)) =
          (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * (τ * Real.log p)) := by
      intro k
      have e : (k : ℝ) * (τ * Real.log p + Real.pi) =
          (k : ℝ) * (τ * Real.log p) + (k : ℝ) * Real.pi := by ring
      rw [e, Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      simp [mul_comm]
    have hsin : Real.sin (τ * Real.log p + Real.pi) = 0 := by
      apply sin_eq_zero_of_cos_eq_one
      apply cos_eq_one_of_nonneg_cos_nat_mul
      intro k
      rw [hcos k]
      have hkk := hk k
      rw [globalCompat_coeff h hp k] at hkk
      have e : (k : ℝ) * τ * Real.log p = (k : ℝ) * (τ * Real.log p) := by ring
      rwa [e] at hkk
    rw [Real.sin_add, Real.cos_pi, Real.sin_pi] at hsin
    simpa using hsin

/-- **Orientation multiplicativity pins the centre.** Under global
compatibility, a multiplicative orientation sign at each prime forces
`τ = 0`, through the towers at `3` and `5`. -/
theorem tau_eq_zero_of_orientMult_globalCompat {α : ℕ → ℂ} {τ : ℝ}
    (h : GlobalCompat α τ) (hor : OrientMult α) : τ = 0 := by
  apply tau_eq_zero_of_im_three_five h
  · rw [im_of_globalCompat h Nat.prime_three]
    exact sin_eq_zero_of_orientMult h Nat.prime_three (hor 3 Nat.prime_three)
  · rw [im_of_globalCompat h Nat.prime_five]
    exact sin_eq_zero_of_orientMult h Nat.prime_five (hor 5 Nat.prime_five)

/-- **Constant orientation per tower pins the centre.** Under global
compatibility, one constant orientation sign per prime tower forces
`τ = 0`: the `k = 0` channel has weight `1`, so the sign is `1` and the
tower lemma applies. -/
theorem tau_eq_zero_of_orientConst_globalCompat {α : ℕ → ℂ} {τ : ℝ}
    (h : GlobalCompat α τ) (hor : OrientConst α) : τ = 0 := by
  have htower : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 ≤ (α p ^ k).re := by
    intro p hp k
    obtain ⟨ε, hε, hk⟩ := hor p hp
    have h0 := hk 0
    simp only [pow_zero, Complex.one_re] at h0
    rcases hε with rfl | rfl
    · simpa using hk k
    · norm_num at h0
  apply tau_eq_zero_of_im_three_five h
  · rw [im_of_globalCompat h Nat.prime_three]
    exact sin_eq_zero_of_towerPos h Nat.prime_three (htower 3 Nat.prime_three)
  · rw [im_of_globalCompat h Nat.prime_five]
    exact sin_eq_zero_of_towerPos h Nat.prime_five (htower 5 Nat.prime_five)

/-! ### Controls -/

/-- The flip character satisfies orientation multiplicativity: the sign at
`2` is `-1`, at every other prime `1`. Separate orientation without global
compatibility leaves the flip. -/
theorem orientMult_flipChar : OrientMult flipChar := by
  intro p hp
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨-1, Or.inr rfl, fun k => ?_⟩
    have h2 : flipChar 2 = -1 := by simp [flipChar]
    rw [h2]
    have hre : ((-1 : ℂ) ^ k).re = (-1 : ℝ) ^ k := by
      rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hre, ← mul_pow]
    norm_num
  · refine ⟨1, Or.inl rfl, fun k => ?_⟩
    have hp1 : flipChar p = 1 := by simp [flipChar, hp2]
    rw [hp1]
    simp

/-- The flip character fails per-channel positivity at `n = 2`:
`OrientMult` does not imply `PosPrime`: the flip separates them. -/
theorem not_posPrime_flipChar : ¬ PosPrime flipChar := by
  intro hpos
  have h2 := hpos 2 (by norm_num)
  have : flipChar 2 = -1 := by simp [flipChar]
  rw [this] at h2
  norm_num at h2

/-- The real shift satisfies per-channel positivity for every `θ`:
`PosPrime` without unitarity leaves `F_θ`. -/
theorem posPrime_alphaTheta (θ : ℝ) : PosPrime (alphaTheta θ) := by
  intro n _
  simp only [alphaTheta, Complex.ofReal_re]
  exact Real.rpow_nonneg (Nat.cast_nonneg n) θ

/-! ### Falsifier receipts at `τ = 1` -/

/-- `log 5` lies strictly between `π / 2` and `3π / 2`, so
`cos (log 5) < 0`. The lower bound is `log 5 > 8 / 5 > π / 2`, from
`exp 8 < 5 ^ 5`. -/
theorem cos_log_five_neg : Real.cos (Real.log 5) < 0 := by
  have hlog5gt : (8 : ℝ) / 5 < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    apply lt_of_pow_lt_pow_left₀ 5 (by norm_num : (0 : ℝ) ≤ 5)
    have hexp : Real.exp ((8 : ℝ) / 5) ^ 5 = Real.exp 8 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [hexp]
    have hexp8 : Real.exp 8 = Real.exp 1 ^ 8 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [hexp8]
    calc Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ < (5 : ℝ) ^ 5 := by norm_num
  have hlog5lt : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [hexp2]
    calc (5 : ℝ) < 2.7182818283 * 2.7182818283 := by norm_num
      _ < Real.exp 1 * Real.exp 1 :=
          mul_lt_mul'' Real.exp_one_gt_d9 Real.exp_one_gt_d9
            (by norm_num) (by norm_num)
  apply Real.cos_neg_of_pi_div_two_lt_of_lt
  · linarith [Real.pi_lt_d2]
  · linarith [Real.pi_gt_three]

/-- At `τ = 1` the channel `n = 5` has negative weight. -/
theorem re_mTau_one_five_neg : (GppAdditiveCoupling.mTau 1 5).re < 0 := by
  rw [re_mTau]
  simp only [Nat.cast_ofNat, one_mul]
  exact cos_log_five_neg

/-- Per-channel positivity fails on the dilation line at `τ = 1`, at
`n = 5`. -/
theorem not_posPrime_mTau_one : ¬ PosPrime (GppAdditiveCoupling.mTau 1) := by
  intro hpos
  exact not_lt.mpr (hpos 5 (by norm_num)) re_mTau_one_five_neg

/-- Orientation multiplicativity fails on the dilation line at `τ = 1`:
at the prime `2` the sign is forced to `1` by the `k = 1` channel
(`cos (log 2) > 0`) and contradicted by the `k = 3` channel, `n = 8`
(`cos (3 * log 2) < 0`). -/
theorem not_orientMult_mTau_one : ¬ OrientMult (GppAdditiveCoupling.mTau 1) := by
  intro hor
  obtain ⟨ε, hε, hk⟩ := hor 2 Nat.prime_two
  have hcoeff : ∀ k : ℕ, ((GppAdditiveCoupling.mTau 1) 2 ^ k).re = Real.cos ((k : ℝ) * Real.log 2) := by
    intro k
    rw [globalCompat_coeff (globalCompat_mTau 1) Nat.prime_two k]
    congr 1
    push_cast
    ring
  have hcos2 : 0 < Real.cos (Real.log 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos, Real.log_two_gt_d9]
    · linarith [Real.pi_gt_three, Real.log_two_lt_d9]
  have hcos8 : Real.cos (3 * Real.log 2) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt
    · linarith [Real.pi_lt_d2, Real.log_two_gt_d9]
    · linarith [Real.pi_gt_three, Real.log_two_lt_d9]
  have h1 := hk 1
  rw [hcoeff 1] at h1
  simp only [pow_one, Nat.cast_one, one_mul] at h1
  have h3 := hk 3
  rw [hcoeff 3] at h3
  norm_num at h3
  rcases hε with rfl | rfl
  · simp only [one_pow, one_mul] at h3
    exact not_lt.mpr h3 hcos8
  · simp only [neg_mul, one_mul] at h1
    linarith

/-- On the dilation line, per-channel positivity is exactly `τ = 0`. -/
theorem posPrime_mTau_iff {τ : ℝ} : PosPrime (GppAdditiveCoupling.mTau τ) ↔ τ = 0 := by
  constructor
  · intro hpos
    by_cases hτ : τ = 0
    · exact hτ
    · obtain ⟨hM, -, -⟩ := mTau_compMult_unimodular_not_one hτ
      exact tau_eq_zero_of_posPrime_globalCompat hM (globalCompat_mTau τ) hpos
  · intro hτ
    subst hτ
    intro n _
    simp [GppAdditiveCoupling.mTau]

/-! ### Translation covariance and the pin -/

/-- The gauge datum is translation-covariant: the datum at `τ + a` is the
product of the data at `τ` and at `a`. -/
theorem mTau_add (τ a : ℝ) (n : ℕ) : GppAdditiveCoupling.mTau (τ + a) n = GppAdditiveCoupling.mTau τ n * GppAdditiveCoupling.mTau a n := by
  simp only [GppAdditiveCoupling.mTau, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The centre of the joint datum at parameter `τ`. -/
noncomputable def centre (τ : ℝ) : ℂ := 1 / 2 + τ * Complex.I

/-- The diameter marked by the joint datum at parameter `τ`. -/
def diameter (τ : ℝ) : Set ℂ := {s : ℂ | s.im = τ}

/-- The centre lies on the marked diameter for every `τ`: the
centre–diameter tie for the datum's own diameter is automatic by the
definition of `diameter` and `centre`. -/
theorem centre_mem_diameter (τ : ℝ) : centre τ ∈ diameter τ := by
  simp [centre, diameter]

/-- Translation moves the centre by `a * I`. -/
theorem centre_add (τ a : ℝ) : centre (τ + a) = centre τ + a * Complex.I := by
  simp only [centre]
  push_cast
  ring

/-- Translation by `a * I` carries the marked diameter at `τ` to the marked
diameter at `τ + a`: position of the diameter is covariant, not invariant. -/
theorem diameter_add_image (τ a : ℝ) :
    (fun s : ℂ => s + a * Complex.I) '' diameter τ = diameter (τ + a) := by
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [diameter, Set.mem_ofPred_eq] at ht ⊢
    simp [ht]
  · intro hs
    simp only [diameter, Set.mem_ofPred_eq] at hs
    refine ⟨s - a * Complex.I, ?_, by simp⟩
    simp only [diameter, Set.mem_ofPred_eq]
    simp [hs]

/-- The diameter pin is exactly `τ = 0`. -/
theorem tau_eq_zero_of_diameter_eq {τ : ℝ} (h : diameter τ = diameter 0) :
    τ = 0 := by
  have hmem : centre τ ∈ diameter 0 := h ▸ centre_mem_diameter τ
  simp only [diameter, Set.mem_ofPred_eq] at hmem
  have : (centre τ).im = τ := centre_mem_diameter τ
  rw [hmem] at this
  exact this.symm

/-- The centre pin is exactly `τ = 0`. -/
theorem tau_eq_zero_of_centre_eq {τ : ℝ} (h : centre τ = centre 0) : τ = 0 := by
  have him := congrArg Complex.im h
  have h1 : (centre τ).im = τ := centre_mem_diameter τ
  have h0 : (centre 0).im = 0 := centre_mem_diameter 0
  rw [h1, h0] at him
  exact him

/-- Per-channel positivity is not translation-invariant: it holds at
`τ = 0` and fails at `τ = 0 + 1`, at the channel `n = 5`. A pin is
exactly a translation-breaking clause of this kind. -/
theorem posPrime_not_translation_invariant :
    PosPrime (GppAdditiveCoupling.mTau 0) ∧ ¬ PosPrime (GppAdditiveCoupling.mTau (0 + 1)) := by
  refine ⟨posPrime_mTau_iff.mpr rfl, ?_⟩
  simpa using not_posPrime_mTau_one

end GppECorrDiameterPosition

#print axioms GppECorrDiameterPosition.cos_eq_one_of_nonneg_cos_nat_mul
#print axioms GppECorrDiameterPosition.tau_eq_zero_of_posPrime_globalCompat
#print axioms GppECorrDiameterPosition.tau_eq_zero_of_orientMult_globalCompat
#print axioms GppECorrDiameterPosition.tau_eq_zero_of_orientConst_globalCompat
#print axioms GppECorrDiameterPosition.orientMult_flipChar
#print axioms GppECorrDiameterPosition.not_posPrime_flipChar
#print axioms GppECorrDiameterPosition.posPrime_alphaTheta
#print axioms GppECorrDiameterPosition.re_mTau_one_five_neg
#print axioms GppECorrDiameterPosition.not_orientMult_mTau_one
#print axioms GppECorrDiameterPosition.posPrime_mTau_iff
#print axioms GppECorrDiameterPosition.mTau_add
#print axioms GppECorrDiameterPosition.diameter_add_image
#print axioms GppECorrDiameterPosition.tau_eq_zero_of_diameter_eq
#print axioms GppECorrDiameterPosition.posPrime_not_translation_invariant
