/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Turbo)
-/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Totient

/-!
# Google-50 cluster 2 (targets 11–20): exact finite/conditional cores

Verification pass over proposals 11–20 (arithmetic geometry / BSD / controls),
with the cheapest exact cores formalized. Exact scope, per target:

* **11 BSD rank formula** (`open_bsd_rank_formula_gap`, a `True := trivial` stub in
  `BSDPointCounts`): open in general. Proved here: the shadow `s ↦ 2 - s` is an
  involution fixing exactly the centre `s = 1`, and root number `-1` forces a
  central zero of any function obeying `f (2 - s) = -f s`.
* **12 Parity conjecture** (`open_parity_conjecture_gap`, also a stub): a theorem
  in the literature for `E / ℚ` (Dokchitser–Dokchitser–Maistret–Morgan), with no
  Mathlib support; the named target beyond these cores. Proved here: the sign algebra
  `(-1) ^ rank = w` determines the parity of `rank`, and root number `+1` forces
  no central zero (constant counterexample).
* **13 Eta / `12πℤ` synchronization**: the Bridge theorem
  `GppBridge.displacedPhase_continuous_iff` (`s ∈ 12πℤ` iff archimedean
  continuity) exists in-tree. Proved here: the lattice arithmetic behind it,
  `4πℤ ∩ 6πℤ = 12πℤ`, and the eta multiplier phase `exp (2πi/24)` has order
  dividing `24` with twelfth power `-1`.
* **14 Golden hyperbolic / Selberg geodesic**: `A_charpoly_root_goldSq` exists in
  `GoldenRatioHyperbolicSector`. Proved here: the translation length data
  `φ² + φ⁻² = 3 = tr A`, `(3 + √5)/2 = φ²`, and `exp (ℓ/2) = φ²` for
  `ℓ = 4 log φ`.
* **15 Selberg zeta zeros**: false as stated without excluding residual /
  topological zeros (the residual parameter `s = 1` has `s (1 - s) = 0`).
  Proved here: the spectral algebra — `s (1 - s) = μ ≥ 1/4` (real) forces
  `Re s = 1/2`, and `μ ≥ 0` forces `Re s = 1/2` or an exceptional real
  parameter in `[0, 1]`. No Laplacian, no Selberg zeta, no spectral theory.
* **16 Beurling `{3×6}` witness `Q = -19.220339`**: no definition of `{3×6}` or
  of that number exists in-tree, so the claim is unverifiable as stated and is
  not asserted. Proved here: an explicitly defined two-weight packet form
  (weights `3` and `6`) with an exact negative interval certificate.
* **17 Davenport–Heilbronn ghost pair**: `mirror_pair_indefinite` exists in
  `HolographicReflectionPositivity`, and `dh_not_multiplicative` in
  `FactorMapCGC`. Proved here: the two-point mirror form at `(1, -1)` is
  exactly `-2`, and the DH coefficient gap `1 ≠ κ * (-κ)` for real `κ`.
* **18 Shifted control `F_θ` two-packet**: the general no-masking theorem is
  `GppShiftedPoleRankOneNoGo.one_channel_cannot_heal_two_negative_modes`.
  Proved here: the explicit two-packet residual at the kernel witness is
  exactly `-2` for every compensation strength `κ`, with interval certificate.
* **19 Mellin–Barnes residues `ĝ(0) + ĝ(1)`**: `explicit_formula_even` exists in
  `ExplicitFormulaAssembly`, with `Psi_one` identifying the pole term.
  Proved here: for the Mellin hat defined below, the pole integrand
  `2 cosh (u/2)` splits exactly as the `s = 0` and `s = 1` exponentials, so
  the pole integral equals `hat g 0 + hat g 1` under the two integrability
  hypotheses. No contour shift is reproved.
* **20 Ramanujan-sum orthogonality on the adelic circle**: proved here in full
  finite form — the character sum over `a ∈ [0, q)` of `exp (2πi a k / q)` is
  `q` if `q ∣ k` and `0` otherwise, and the Ramanujan sum at `0` over the
  units mod `q` counts the units.
-/

open Complex MeasureTheory Finset

namespace GppGoogle80LaneD

/-! ## 11–12. BSD shadow `s ↦ 2 - s`, root number, parity sign algebra -/

/-- The BSD shadow involution about the centre `s = 1`. -/
def shadow2 (s : ℂ) : ℂ := 2 - s

theorem shadow2_shadow2 (s : ℂ) : shadow2 (shadow2 s) = s := by
  unfold shadow2; ring

theorem shadow2_fixed_iff (s : ℂ) : shadow2 s = s ↔ s = 1 := by
  unfold shadow2
  constructor <;> intro h
  · linear_combination -h / 2
  · rw [h]; norm_num

/-- Root number `-1` forces a central zero: the elementary half of analytic
parity. The BSD rank formula itself is the named target; this is only the
functional-equation sign at the centre. -/
theorem center_zero_of_rootNumber_neg {f : ℂ → ℂ}
    (hfe : ∀ s, f (2 - s) = -f s) : f 1 = 0 := by
  have h := hfe 1
  norm_num at h
  linear_combination h / 2

/-- Root number `+1` forces no central zero. -/
theorem rootNumber_pos_no_force :
    ∃ f : ℂ → ℂ, (∀ s, f (2 - s) = f s) ∧ f 1 ≠ 0 :=
  ⟨fun _ => 1, fun _ => rfl, one_ne_zero⟩

/-- Parity sign algebra: `(-1) ^ rank = w` with `w = ±1` determines the
parity of `rank`. (The parity conjecture identifying `w` with the algebraic
rank parity is a literature theorem with no Mathlib support.) -/
theorem parity_of_sign {rank : ℕ} {w : ℤ} (h : (-1 : ℤ) ^ rank = w) :
    (w = 1 → Even rank) ∧ (w = -1 → Odd rank) := by
  rcases Nat.even_or_odd rank with he | ho
  · rw [he.neg_one_pow] at h
    exact ⟨fun _ => he, fun hw => by rw [← h] at hw; norm_num at hw⟩
  · rw [ho.neg_one_pow] at h
    exact ⟨fun hw => by rw [← h] at hw; norm_num at hw, fun _ => ho⟩

/-! ## 13. The `12πℤ` lattice and the eta phase -/

/-- The lattice arithmetic behind the Bridge synchronization theorem:
`4πℤ ∩ 6πℤ = 12πℤ` (the `2`- and `3`-primary conditions synchronize at
`lcm (4, 6) = 12`). -/
theorem mem_twelve_pi_iff {s : ℝ} :
    ((∃ a : ℤ, s = 4 * Real.pi * a) ∧ (∃ b : ℤ, s = 6 * Real.pi * b)) ↔
      ∃ k : ℤ, s = 12 * Real.pi * k := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hrel : 2 * a = 3 * b := by
      have h : (4 * Real.pi * a : ℝ) = 6 * Real.pi * b := by rw [← ha, hb]
      have h2 : (2 * (a : ℝ)) = 3 * b := by
        apply mul_right_cancel₀ hpi (a := (2 * (a : ℝ))) (b := Real.pi)
          (c := (3 * (b : ℝ)))
        linarith [h]
      exact_mod_cast h2
    refine ⟨a - b, ?_⟩
    rw [ha]
    have ha' : (a : ℝ) = 3 * (a - b) := by
      have : (2 * a : ℝ) = 3 * b := by exact_mod_cast hrel
      linarith
    push_cast
    linear_combination 4 * Real.pi * ha'
  · rintro ⟨k, hk⟩
    exact ⟨⟨3 * k, by rw [hk]; push_cast; ring⟩,
      ⟨2 * k, by rw [hk]; push_cast; ring⟩⟩

/-- The Dedekind eta multiplier phase `exp (2πi / 24)`: its `24`-th power is
`1` (so `η²⁴ = Δ` has trivial multiplier) and its `12`-th power is `-1`. -/
theorem etaPhase_pow_twentyfour :
    (Complex.exp (2 * Real.pi * Complex.I / 24)) ^ 24 = 1 := by
  rw [← Complex.exp_nat_mul]
  have h : (24 : ℕ) * (2 * Real.pi * Complex.I / 24) =
      2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

theorem etaPhase_pow_twelve :
    (Complex.exp (2 * Real.pi * Complex.I / 24)) ^ 12 = -1 := by
  rw [← Complex.exp_nat_mul]
  have h : (12 : ℕ) * (2 * Real.pi * Complex.I / 24) =
      Real.pi * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.exp_pi_mul_I

/-! ## 14. Golden hyperbolic element: trace and geodesic length -/

/-- `φ² + φ⁻² = 3`, the trace of the minimal hyperbolic element `A`. -/
theorem goldSq_add_goldInvSq :
    Real.goldenRatio ^ 2 + Real.goldenRatio⁻¹ ^ 2 = 3 := by
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio]
    show -((1 - Real.sqrt 5) / 2) = (1 + Real.sqrt 5) / 2 - 1
    ring
  rw [hinv]
  nlinarith [Real.goldenRatio_sq]

/-- `(3 + √5) / 2 = φ²`: the larger eigenvalue of `A` in trace form. -/
theorem three_add_sqrt_five_div_two :
    (3 + Real.sqrt 5) / 2 = Real.goldenRatio ^ 2 := by
  have hφ : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  rw [hφ]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

/-- Geodesic length data: for `ℓ = 4 log φ`, `exp (ℓ / 2) = φ²`, the
expanding eigenvalue; `ℓ` is the translation length of `A` on the
hyperbolic plane. -/
theorem exp_half_goldenLength :
    Real.exp ((4 * Real.log Real.goldenRatio) / 2) =
      Real.goldenRatio ^ 2 := by
  have h : (4 * Real.log Real.goldenRatio) / 2 =
      2 * Real.log Real.goldenRatio := by ring
  rw [h]
  have h2 : Real.exp (2 * Real.log Real.goldenRatio) =
      (Real.exp (Real.log Real.goldenRatio)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h2, Real.exp_log Real.goldenRatio_pos]

/-! ## 15. Selberg spectral algebra (conditional; false as stated bare) -/

/-- Spectral algebra above the tempered threshold: a real eigenvalue
`μ = s (1 - s) ≥ 1/4` forces `Re s = 1/2`. This is the algebraic core of
"Selberg zeros on the line" for cuspidal spectrum; it assumes the spectral
parameter relation and the bound, neither of which is constructed here. -/
theorem re_half_of_spectral_ge_quarter {s : ℂ} {μ : ℝ}
    (hμ : s * (1 - s) = μ) (hge : 1 / 4 ≤ μ) : s.re = 1 / 2 := by
  have him : s.im * (1 - 2 * s.re) = 0 := by
    have h := congrArg Complex.im hμ
    simp [Complex.mul_im, Complex.sub_im, Complex.one_im] at h
    linarith [h]
  have hre : s.re * (1 - s.re) + s.im ^ 2 = μ := by
    have h := congrArg Complex.re hμ
    simp [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im] at h
    linarith [h]
  rcases mul_eq_zero.mp him with hy | hx
  · nlinarith [hre, hge, hy]
  · linarith

/-- Below the threshold the only alternative is an exceptional real
parameter: `μ = s (1 - s) ≥ 0` forces `Re s = 1/2` or `s ∈ [0, 1]` real.
The residual parameter `s = 1` (next theorem) shows the bare claim
"all Selberg zeros have `Re = 1/2`" is false without exclusions. -/
theorem re_half_or_exceptional {s : ℂ} {μ : ℝ}
    (hμ : s * (1 - s) = μ) (hge : 0 ≤ μ) :
    s.re = 1 / 2 ∨ (s.im = 0 ∧ 0 ≤ s.re ∧ s.re ≤ 1) := by
  have him : s.im * (1 - 2 * s.re) = 0 := by
    have h := congrArg Complex.im hμ
    simp [Complex.mul_im, Complex.sub_im, Complex.one_im] at h
    linarith [h]
  have hre : s.re * (1 - s.re) + s.im ^ 2 = μ := by
    have h := congrArg Complex.re hμ
    simp [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im] at h
    linarith [h]
  rcases mul_eq_zero.mp him with hy | hx
  · right
    refine ⟨hy, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      nlinarith [hre, hge, hy, mul_pos (show (0 : ℝ) < -s.re by linarith)
        (show (0 : ℝ) < 1 - s.re by linarith)]
    · by_contra hlt
      push Not at hlt
      nlinarith [hre, hge, hy, mul_pos (show (0 : ℝ) < s.re by linarith)
        (show (0 : ℝ) < s.re - 1 by linarith)]
  · left; linarith

/-- The residual counterexample to the bare Selberg claim. -/
theorem selberg_residual_counterexample :
    (1 : ℂ) * (1 - 1) = 0 ∧ (1 : ℂ).re ≠ 1 / 2 := by
  constructor <;> norm_num

/-! ## 16. Finite two-weight packet: exact negative certificate

The proposal's `{3×6}` and `Q = -19.220339` have no definition in-tree and
are not asserted. The form below is the explicitly defined packet with
weights `3` and `6`; its witness value is exact. -/

/-- Two-weight packet form with weights `3` and `6` (mirror-pair signs
already folded in). -/
def packet36 (a b : ℝ) : ℝ := -(3 * a ^ 2 + 6 * b ^ 2)

theorem packet36_witness_interval :
    packet36 1 1 = -9 ∧ -10 < packet36 1 1 ∧ packet36 1 1 < -8 := by
  unfold packet36
  norm_num

theorem packet36_neg {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : packet36 a b < 0 := by
  unfold packet36
  rcases h with ha | hb
  · have : 0 < 3 * a ^ 2 := by positivity
    nlinarith [sq_nonneg b]
  · have : 0 < 6 * b ^ 2 := by positivity
    nlinarith [sq_nonneg a]

/-! ## 17. Davenport–Heilbronn ghost pair, finite form -/

/-- The two-point mirror form on `Bool` with swap involution, unit
multiplicities, at the ghost vector `(1, -1)`: exactly `-2`. (General form:
`GppHolographicRP.mirror_pair_indefinite`.) -/
theorem dh_ghost_pair_value :
    (∑ z : Bool, (fun w : Bool => if w then (-1 : ℂ) else 1) z *
      starRingEnd ℂ ((fun w : Bool => if w then (-1 : ℂ) else 1) (!z))) =
      -2 := by
  rw [Fintype.univ_bool, Finset.sum_pair (by decide)]
  norm_num

/-- The DH coefficient gap at `n = 6`: `a₆ = 1 ≠ -κ² = a₂ a₃` for every real
`κ`, so no Euler product represents the Davenport–Heilbronn function.
(Coefficient values: `GppFactorMapCGC.dhCoeff_two/three/six`.) -/
theorem dh_coefficient_gap (κ : ℝ) : (1 : ℂ) ≠ (κ : ℂ) * (-κ : ℂ) := by
  intro h
  have h' : ((1 + κ ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination h
  have h'' : (1 + κ ^ 2 : ℝ) = 0 := by exact_mod_cast h'
  nlinarith [sq_nonneg κ]

/-! ## 18. Shifted control `F_θ`: two-packet residual certificate -/

/-- Two-channel negative form plus rank-one compensation (as in
`GppShiftedPoleRankOneNoGo.residual`). -/
def twoPacketResidual (α β a b kappa x y : ℝ) : ℝ :=
  kappa * (a * x + b * y) ^ 2 - (α * x ^ 2 + β * y ^ 2)

/-- At the kernel witness `(1, 1)` for coupling `(1, -1)`, the residual is
exactly `-2` for every compensation strength `κ`: interval certificate
`-3 < Q < -1`. No rank-one compensation heals the two-packet sector. -/
theorem twoPacket_witness_interval (kappa : ℝ) :
    twoPacketResidual 1 1 1 (-1) kappa 1 1 = -2 ∧
      -3 < twoPacketResidual 1 1 1 (-1) kappa 1 1 ∧
      twoPacketResidual 1 1 1 (-1) kappa 1 1 < -1 := by
  unfold twoPacketResidual
  norm_num

/-! ## 19. Mellin–Barnes pole residues `hat g 0 + hat g 1` -/

/-- Mellin hat at spectral parameter `s` (centre `1/2` normalization, as in
`GppExplicitFormulaAssembly.spectralTransform`). -/
noncomputable def mellinHat (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ, (g u : ℂ) * Complex.exp ((s - 1 / 2) * u)

/-- The pole term is the sum of the two residues: the `2 cosh (u/2)`
integrand splits as the `s = 1` and `s = 0` exponentials. Conditional on
the two integrability hypotheses; no contour argument is reproved (that is
`explicit_formula_even` / `Psi_one` in-tree). -/
theorem pole_eq_hat_zero_add_hat_one {g : ℝ → ℝ}
    (h0 : Integrable fun u : ℝ =>
      (g u : ℂ) * Complex.exp ((0 - 1 / 2 : ℂ) * u))
    (h1 : Integrable fun u : ℝ =>
      (g u : ℂ) * Complex.exp ((1 - 1 / 2 : ℂ) * u)) :
    (∫ u : ℝ, (g u : ℂ) * (2 * Real.cosh (u / 2) : ℂ)) =
      mellinHat g 0 + mellinHat g 1 := by
  unfold mellinHat
  rw [← integral_add h0 h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hcosh : (2 * Real.cosh (u / 2) : ℂ) =
      Complex.exp ((0 - 1 / 2 : ℂ) * u) +
        Complex.exp ((1 - 1 / 2 : ℂ) * u) := by
    have e1 : Complex.exp ((u / 2 : ℝ) : ℂ) =
        Complex.exp ((1 - 1 / 2 : ℂ) * u) := by
      congr 1; push_cast; ring
    have e2 : Complex.exp (-((u / 2 : ℝ) : ℂ)) =
        Complex.exp ((0 - 1 / 2 : ℂ) * u) := by
      congr 1; push_cast; ring
    rw [Complex.ofReal_cosh, Complex.two_cosh, e1, e2, add_comm]
  show (g u : ℂ) * (2 * Real.cosh (u / 2) : ℂ) =
    (g u : ℂ) * Complex.exp ((0 - 1 / 2 : ℂ) * u) +
      (g u : ℂ) * Complex.exp ((1 - 1 / 2 : ℂ) * u)
  rw [hcosh]
  ring

/-! ## 20. Ramanujan-sum orthogonality on the finite adelic circle -/

/-- **Character orthogonality**: `∑_{a < q} exp (2πi a k / q)` is `q` if
`q ∣ k`, else `0`. This is the finite adelic-circle orthogonality behind
Ramanujan sums. -/
theorem circle_orthogonality (q : ℕ) (k : ℤ) :
    (∑ a ∈ Finset.range q,
      Complex.exp (2 * Real.pi * Complex.I * a * k / q)) =
      if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / q) with hω
  have hterm : ∀ a : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * a * k / q) = ω ^ a := by
    intro a
    rw [hω, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  by_cases hdvd : (q : ℤ) ∣ k
  · obtain ⟨m, hm⟩ := hdvd
    have hω1 : ω = 1 := by
      rw [hω, hm]
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      have hexp : 2 * Real.pi * Complex.I * ((q : ℤ) * m : ℤ) / (q : ℂ) =
          m * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [if_pos ⟨m, hm⟩, hω1]
    simp
  · rw [if_neg hdvd]
    have hωq : ω ^ q = 1 := by
      rw [hω, ← Complex.exp_nat_mul]
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      have hexp : (q : ℕ) * (2 * Real.pi * Complex.I * k / q) =
          k * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hω1 : ω ≠ 1 := by
      intro hω1
      apply hdvd
      -- `exp (2πi k / q) = 1` forces `q ∣ k` via the period lattice.
      have h := Complex.exp_eq_one_iff.mp (by
        have : Complex.exp (2 * Real.pi * Complex.I * k / q) = 1 := hω1
        exact this)
      obtain ⟨m, hm⟩ := h
      refine ⟨m, ?_⟩
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      have hm' := hm
      field_simp at hm'
      -- hm' : (k : ℂ) = q * m after clearing the denominator
      exact_mod_cast hm'
    have hgeom : (∑ a ∈ Finset.range q, ω ^ a) * (ω - 1) = 0 := by
      rw [geom_sum_mul ω q, hωq]
      simp
    rcases mul_eq_zero.mp hgeom with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hω1

/-- The Ramanujan sum at `0`, `c_q (0) = ∑_{a ∈ (ℤ/q)ˣ} 1`, counts the
units mod `q` (for `q ≥ 1`, this is Euler's totient). -/
theorem ramanujan_sum_zero (q : ℕ) [NeZero q] :
    (∑ _a : (ZMod q)ˣ, (1 : ℂ)) = (Nat.totient q : ℂ) := by
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient]
  simp

end GppGoogle80LaneD

#print axioms GppGoogle80LaneD.center_zero_of_rootNumber_neg
#print axioms GppGoogle80LaneD.parity_of_sign
#print axioms GppGoogle80LaneD.mem_twelve_pi_iff
#print axioms GppGoogle80LaneD.etaPhase_pow_twentyfour
#print axioms GppGoogle80LaneD.goldSq_add_goldInvSq
#print axioms GppGoogle80LaneD.exp_half_goldenLength
#print axioms GppGoogle80LaneD.re_half_of_spectral_ge_quarter
#print axioms GppGoogle80LaneD.re_half_or_exceptional
#print axioms GppGoogle80LaneD.packet36_witness_interval
#print axioms GppGoogle80LaneD.dh_ghost_pair_value
#print axioms GppGoogle80LaneD.twoPacket_witness_interval
#print axioms GppGoogle80LaneD.pole_eq_hat_zero_add_hat_one
#print axioms GppGoogle80LaneD.circle_orthogonality
#print axioms GppGoogle80LaneD.ramanujan_sum_zero
