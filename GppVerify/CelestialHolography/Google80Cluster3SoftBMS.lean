import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
# Google-80 Cluster 3 (targets 21–30): celestial soft / BMS — exact finite layer

Lane E verification + attack, 2026-12-25. Daniel's frame: the shadow is boundary
CPT, `s = Δ` at `d = 1`, `Δ₂ = 2s` on the celestial sphere, the pole at `s = 1`
is the sewing joint.

## Exact scope — read this first

This module proves only the finite/algebraic/analytic models named in each
theorem. The physics identifications (Weinberg soft factor = Mellin pole
residue, subleading soft mode = celestial stress tensor, `w_{1+∞}` = soft
graviton wedge algebra, inversion = time reversal, Beta coefficient = celestial
OPE coefficient, supertranslation invariance of the equator measure,
AdS₂/CFT₁ slice dilation, shadow two-point delta normalization,
holographic entanglement entropy, BRST nilpotency at `c = 26`) are
**conjectures / external physics inputs**, recorded in the comments. None of
them is dressed as a `Prop` here, because no formal model of the celestial
S-matrix, the BRST complex, or the bulk geometry exists in this tree.

Classification of the ten targets at this layer:

* 21 Weinberg soft as `s = 1` pole residue — CONDITIONAL. The retired stub
  `open_weinberg_soft_tree` no longer exists (`Link6.lean` carries the soft
  inputs as explicit hypotheses). `soft_pole_residue_extraction` proves the
  residue-extraction algebra for a simple-pole-plus-regular model; that the
  Mellin-transformed amplitude has that form with Weinberg's coefficient is
  external physics.
* 22 Subleading soft / stress tensor, `Δ₂ = 0` — CONDITIONAL. Shadow
  arithmetic `2 - 0 = 2`, `2 - 1 = 1` is proved; the identification of the
  shadow of the `Δ₂ = 0` mode with `T(z)` is Cachazo–Strominger, external.
* 23 `w_{1+∞}` wedge algebra — DONE at finite-mode coefficient level:
  antisymmetry, Jacobi coefficient identity, and wedge closure (the bracket
  of wedge modes either vanishes or lands back in the wedge). The central
  extension and the soft-mode realization are the named target.
* 24 Radial quantization inversion = time reversal — DONE as algebra:
  `z ↦ z⁻¹` is an involution, fixed locus `{±1}`, on the unit circle it is
  conjugation, and on the radial coordinate `eᵗ ↦ e⁻ᵗ`. The operator-level
  time-reversal identification is physics.
* 25 Celestial OPE Beta coefficient — DONE in finite form: Beta symmetry from
  the Gamma formula, and the exact factorial value at integer arguments.
  That the OPE coefficient equals this Beta value is external.
* 26 BMS supertranslation equator Haar invariance — CONDITIONAL. Finite model
  proved: the period integral of a periodic density is shift-invariant.
  `[M_m, M_n] = 0` already lives in `GppVerify/RiemannHypothesis/BMSFinite.lean`.
  The equator-measure identification is physics.
* 27 AdS₂/CFT₁ bulk–boundary vs celestial slice dilation — CONDITIONAL.
  Dilation eigenvalue arithmetic for `x ↦ x^{-Δ}` proved; the bulk–boundary
  identification is physics.
* 28 Shadow two-point delta normalization, principal series — CONDITIONAL.
  Principal-series shadow = conjugation proved here; the `d = 1`
  delta-normalization itself is the Mellin–Plancherel isometry already in
  tree (`GppVerify/Analysis/MellinPlancherelHalfLine.lean`,
  `MellinPlancherelL2.lean`). The celestial `d = 2` two-point form is not
  formalized.
* 29 Holographic entanglement `c/3 · log`, min at `τ = 0`, `c = 1 + 12τ²` —
  DONE as arithmetic: `c(τ) ≥ 1` with equality iff `τ = 0`, hence the
  `(c/3) log` coefficient is minimized at `τ = 0` whenever `log ≥ 0`.
  Ryu–Takayanagi itself is external.
* 30 `c = 26`, `τ = √(25/12)`, BRST nilpotency — DONE as arithmetic:
  `c(τ) = 26 ↔ τ² = 25/12`, and `τ = √(25/12)` attains it; matter-plus-ghost
  central charge `26 + (-26) = 0`. Nilpotency of a BRST operator is not
  formalized (no BRST complex in tree) and is outside the stated scope.

No axiom, no sorry. Imports Mathlib only.
-/

set_option autoImplicit false

namespace GppGoogle80Cluster3

open Complex Filter Topology

/-! ## 21–22. Soft poles and shadow arithmetic -/

/-- **Residue extraction at the sewing pole (target 21, finite model).**
If a Mellin-space amplitude has the form `F(s) = A / (s - 1) + G(s)` with `G`
continuous at `s = 1`, then `(s - 1) · F(s) → A` as `s → 1`: multiplying by
`s - 1` extracts exactly the pole coefficient. That the celestial amplitude
has this form with `A` the Weinberg soft factor is external physics. -/
theorem soft_pole_residue_extraction {A : ℂ} {G : ℂ → ℂ}
    (hG : ContinuousAt G 1) :
    Tendsto (fun s : ℂ => (s - 1) * (A / (s - 1) + G s)) (𝓝[≠] 1) (𝓝 A) := by
  have h1 : (fun s : ℂ => (s - 1) * (A / (s - 1) + G s))
      =ᶠ[𝓝[≠] 1] fun s => A + (s - 1) * G s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp
  refine Tendsto.congr' h1.symm ?_
  have h2 : Tendsto (fun s : ℂ => (s - 1) * G s) (𝓝[≠] 1) (𝓝 0) := by
    have ha : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
      have hcont : ContinuousAt (fun s : ℂ => s - 1) 1 :=
        continuousAt_id.sub continuousAt_const
      simpa using hcont.mono_left nhdsWithin_le_nhds
    have hb : Tendsto G (𝓝[≠] 1) (𝓝 (G 1)) :=
      hG.mono_left nhdsWithin_le_nhds
    simpa using ha.mul hb
  simpa using tendsto_const_nhds.add h2

/-- Celestial shadow at sphere dimension `d = 2`: `Δ ↦ 2 - Δ`. -/
def shadow2 (Δ : ℂ) : ℂ := 2 - Δ

/-- The shadow is an involution (boundary CPT applied twice is the identity
at the level of weights). -/
theorem shadow2_involutive : Function.Involutive shadow2 := by
  intro Δ
  simp [shadow2]

/-- **Target 22 arithmetic.** The subleading soft mode sits at `Δ₂ = 0`
(`Δ₂ = 2s` at `s = 0`); its shadow has weight `2`, the stress-tensor weight.
The identification of that shadow with `T(z)` is external physics. -/
theorem shadow2_zero : shadow2 0 = 2 := by simp [shadow2]

/-- The leading soft mode at `Δ₂ = 2` (`s = 1`, the sewing pole) shadows to
the subleading weight `0`: leading and subleading soft modes are shadow
partners. -/
theorem shadow2_two : shadow2 2 = 0 := by simp [shadow2]

/-- The `Δ₂ = 1` mode is shadow-self-dual: the fixed point of `Δ ↦ 2 - Δ`. -/
theorem shadow2_fixed_iff {Δ : ℂ} : shadow2 Δ = Δ ↔ Δ = 1 := by
  constructor
  · intro h
    simp only [shadow2] at h
    linear_combination -h / 2
  · intro h
    rw [h]; simp [shadow2]; norm_num

/-- `Δ₂ = 2s` bookkeeping: `s = 1` (sewing pole) gives `Δ₂ = 2`;
`s = 0` gives `Δ₂ = 0`; `s = 1/2` (principal line at `d = 1`) gives the
shadow-fixed `Δ₂ = 1`. -/
theorem delta2_values :
    2 * (1 : ℂ) = 2 ∧ 2 * (0 : ℂ) = 0 ∧ 2 * (1 / 2 : ℂ) = 1 := by
  norm_num

/-! ## 23. `w_{1+∞}` wedge algebra, finite modes -/

/-- Wedge bracket coefficient: `[w^p_m, w^q_n] = ((q-1)m - (p-1)n) w^{p+q-2}_{m+n}`,
for `p, q ≥ 1`. This is the centerless wedge coefficient; the central
extension of the full `w_{1+∞}` is the named target here. -/
def wCoeff (p q m n : ℤ) : ℤ := (q - 1) * m - (p - 1) * n

/-- Bracket antisymmetry at the coefficient level. -/
theorem wCoeff_antisymm (p q m n : ℤ) :
    wCoeff q p n m = - wCoeff p q m n := by
  simp only [wCoeff]; ring

/-- **Jacobi coefficient identity** for the wedge bracket: the cyclic sum of
`wCoeff p q m n · wCoeff (p+q-2) r (m+n) k` vanishes identically. Pure
polynomial identity, checked by `ring`. -/
theorem wCoeff_jacobi (p q r m n k : ℤ) :
    wCoeff p q m n * wCoeff (p + q - 2) r (m + n) k +
    wCoeff q r n k * wCoeff (q + r - 2) p (n + k) m +
    wCoeff r p k m * wCoeff (r + p - 2) q (k + m) n = 0 := by
  simp only [wCoeff]; ring

/-- **Wedge closure (target 23).** Wedge modes satisfy `|m| ≤ p - 1`,
`|n| ≤ q - 1`. If the bracket coefficient is nonzero, the output mode
`m + n` again satisfies the wedge bound `|m + n| ≤ (p + q - 2) - 1`:
at the saturated extremes `m + n = ±(p + q - 2)` the coefficient vanishes,
so the bracket never leaves the wedge. -/
theorem wCoeff_wedge_closure {p q m n : ℤ}
    (hm : |m| ≤ p - 1) (hn : |n| ≤ q - 1)
    (hcoeff : wCoeff p q m n ≠ 0) :
    |m + n| ≤ (p + q - 2) - 1 := by
  rw [abs_le] at hm hn
  by_contra h
  push Not at h
  rcases le_or_gt 0 (m + n) with hsign | hsign
  · rw [abs_of_nonneg hsign] at h
    have hm' : m = p - 1 := by omega
    have hn' : n = q - 1 := by omega
    apply hcoeff
    simp only [wCoeff, hm', hn']; ring
  · rw [abs_of_neg hsign] at h
    have hm' : m = -(p - 1) := by omega
    have hn' : n = -(q - 1) := by omega
    apply hcoeff
    simp only [wCoeff, hm', hn']; ring

/-! ## 24. Radial quantization inversion -/

/-- Inversion `z ↦ z⁻¹` is an involution. -/
theorem inversion_involutive (z : ℂ) : (z⁻¹)⁻¹ = z :=
  inv_inv z

/-- Fixed locus of inversion: exactly `z = 1` and `z = -1` (the two ends of
the radial-quantization cylinder that the sphere picture identifies). -/
theorem inversion_fixed_iff {z : ℂ} (hz : z ≠ 0) :
    z⁻¹ = z ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    have h2 : z ^ 2 = 1 := by
      have hmul := congrArg (· * z) h
      rw [inv_mul_cancel₀ hz] at hmul
      rw [pow_two]
      exact hmul.symm
    have hfact : (z - 1) * (z + 1) = 0 := by
      have h3 : z ^ 2 - 1 = 0 := by rw [h2]; norm_num
      calc (z - 1) * (z + 1) = z ^ 2 - 1 := by ring
        _ = 0 := h3
    rcases mul_eq_zero.mp hfact with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  · rintro (rfl | rfl) <;> norm_num

/-- **Inversion on the unit circle is conjugation** (target 24 algebra):
for `|z| = 1`, `z⁻¹ = conj z`. In radial quantization the circle is the
equal-time slice and conjugation is the time-reversal/reflection operation;
that operator identification is physics, this identity is exact. -/
theorem inversion_eq_conj_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    z⁻¹ = starRingEnd ℂ z := by
  have hz0 : z ≠ 0 := by
    rintro rfl; simp at hz
  rw [Complex.inv_def]
  have hnorm : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz]; norm_num
  simp [hnorm]

/-- Radial coordinate: inversion sends `eᵗ` to `e⁻ᵗ` — Euclidean time
reflection `t ↦ -t` in the cylinder picture. -/
theorem exp_inversion (t : ℝ) : (Real.exp t)⁻¹ = Real.exp (-t) := by
  rw [Real.exp_neg]

/-- On the log-radial coordinate, inversion is negation. -/
theorem log_inversion (x : ℝ) :
    Real.log x⁻¹ = - Real.log x :=
  Real.log_inv x

/-! ## 25. Celestial OPE Beta coefficient, finite form -/

/-- **Beta symmetry** (target 25): `B(a, b) = B(b, a)` for `Re a, Re b > 0`,
from the Gamma formula `Γa Γb = Γ(a+b) B(a,b)`. The celestial OPE
coefficient identification is external physics. -/
theorem betaIntegral_symm {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.betaIntegral a b = Complex.betaIntegral b a := by
  have h1 := Complex.Gamma_mul_Gamma_eq_betaIntegral ha hb
  have h2 := Complex.Gamma_mul_Gamma_eq_betaIntegral hb ha
  rw [add_comm b a, mul_comm (Complex.Gamma b)] at h2
  have hΓ : Complex.Gamma (a + b) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  exact mul_left_cancel₀ hΓ (h1.symm.trans h2)

/-- **Beta at integer arguments, exact finite form** (target 25):
`B(m+1, n+1) = m! · n! / (m+n+1)!`. This is the finite coefficient that the
Mellin-space OPE Beta function specializes to at integer weights. -/
theorem betaIntegral_nat (m n : ℕ) :
    Complex.betaIntegral (m + 1 : ℕ) (n + 1 : ℕ)
      = (Nat.factorial m * Nat.factorial n : ℂ) / Nat.factorial (m + n + 1) := by
  have ha : 0 < ((m + 1 : ℕ) : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast Nat.succ_pos m
  have hb : 0 < ((n + 1 : ℕ) : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast Nat.succ_pos n
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral ha hb
  push_cast at h
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial] at h
  have hsum : ((m : ℂ) + 1) + ((n : ℂ) + 1) = ((m + n + 1 : ℕ) : ℂ) + 1 := by
    push_cast; ring
  rw [hsum, Complex.Gamma_nat_eq_factorial] at h
  have hfact : (Nat.factorial (m + n + 1) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  rw [eq_div_iff hfact]
  linear_combination -h

/-! ## 26. Supertranslation shift invariance, finite model -/

/-- **Equator shift invariance, finite model** (target 26): the integral of
a period-`1` density over any full period is independent of where the period
starts. This is the Haar-invariance content of supertranslation shifts on
the equator circle, at the level of a periodic density; the BMS
identification is physics. (`[M_m, M_n] = 0` is in `BMSFinite.lean`.) -/
theorem period_integral_shift_invariant {f : ℝ → ℂ}
    (hf : Function.Periodic f 1) (a : ℝ) :
    (∫ x in a..a + 1, f x) = ∫ x in (0 : ℝ)..1, f x := by
  have h := hf.intervalIntegral_add_eq a 0
  simpa using h

/-! ## 27. Dilation eigenvalues -/

/-- **Dilation eigenvalue** (target 27 algebra): the boundary mode
`x ↦ x^{-Δ}` (real power, `x > 0`) scales under `x ↦ λx` by exactly
`λ^{-Δ}`. Bulk–boundary and celestial-slice dilations share this exponent
arithmetic; their identification is physics. -/
theorem dilation_eigenvalue {lam x Δ : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    (lam * x) ^ (-Δ) = lam ^ (-Δ) * x ^ (-Δ) :=
  Real.mul_rpow hlam hx

/-- Shadow at boundary dimension `d = 1`: `Δ ↦ 1 - Δ`, fixed point `1/2`
(the principal line, `s = Δ`). -/
theorem shadow1_fixed_iff {Δ : ℂ} : 1 - Δ = Δ ↔ Δ = 1 / 2 := by
  constructor
  · intro h; linear_combination -h / 2
  · intro h; rw [h]; norm_num

/-! ## 28. Principal-series shadow -/

/-- **Principal-series shadow is conjugation** (target 28): on the celestial
principal series `Δ = 1 + iν` (`ν` real), the shadow `2 - Δ` equals
`conj Δ = 1 - iν`, so the shadow preserves the principal series and flips
the spectral parameter `ν ↦ -ν`. Delta-normalization of the two-point
function is the Mellin–Plancherel isometry already in tree at `d = 1`;
the celestial two-point form itself is the named target here. -/
theorem shadow2_principal (ν : ℝ) :
    shadow2 (1 + ν * Complex.I) = starRingEnd ℂ (1 + ν * Complex.I) := by
  rw [shadow2]; apply Complex.ext <;> simp; norm_num

/-- The principal series is exactly the shadow-fixed real-part locus:
`Re (shadow2 Δ) = Re Δ` iff `Re Δ = 1`. -/
theorem shadow2_re_eq_iff {Δ : ℂ} :
    (shadow2 Δ).re = Δ.re ↔ Δ.re = 1 := by
  have hre : (shadow2 Δ).re = 2 - Δ.re := by simp [shadow2]
  rw [hre]
  constructor <;> intro h <;> linarith

/-! ## 29–30. Central charge `c(τ) = 1 + 12τ²` -/

/-- Feigin–Fuchs / background-charge central charge as a function of the
spectral parameter `τ`. (The Fock realization is in
`GppVerify/RiemannHypothesis/FeiginFuksFock.lean`; here only the arithmetic.) -/
def centralCharge (τ : ℝ) : ℝ := 1 + 12 * τ ^ 2

/-- **Target 29 minimization:** `c(τ) ≥ 1`, with equality iff `τ = 0`. -/
theorem centralCharge_ge_one (τ : ℝ) : 1 ≤ centralCharge τ := by
  unfold centralCharge
  have hnn : 0 ≤ 12 * τ ^ 2 := by positivity
  linarith

theorem centralCharge_eq_one_iff {τ : ℝ} :
    centralCharge τ = 1 ↔ τ = 0 := by
  unfold centralCharge
  constructor
  · intro h
    have h2 : τ ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h2
  · intro h; rw [h]; norm_num

/-- **Holographic entanglement coefficient minimized at `τ = 0`**
(target 29 arithmetic): for `logTerm ≥ 0`, `(c(τ)/3) · logTerm ≥
(1/3) · logTerm`, with the minimum attained at `τ = 0`. The
Ryu–Takayanagi formula supplying `S = (c/3) log(L/ε)` is external. -/
theorem entanglement_coeff_min {τ logTerm : ℝ} (hlog : 0 ≤ logTerm) :
    (1 / 3) * logTerm ≤ (centralCharge τ / 3) * logTerm := by
  have hc := centralCharge_ge_one τ
  have hle : (1 : ℝ) / 3 ≤ centralCharge τ / 3 := by linarith
  exact mul_le_mul_of_nonneg_right hle hlog

/-- **Target 30 value:** `c(τ) = 26 ↔ τ² = 25/12`. -/
theorem centralCharge_eq_26_iff {τ : ℝ} :
    centralCharge τ = 26 ↔ τ ^ 2 = 25 / 12 := by
  unfold centralCharge
  constructor <;> intro h <;> linarith

/-- `τ = √(25/12)` attains `c = 26` exactly. -/
theorem centralCharge_sqrt : centralCharge (Real.sqrt (25 / 12)) = 26 := by
  rw [centralCharge_eq_26_iff, Real.sq_sqrt (by norm_num)]

/-- Matter plus ghost central charge at the critical value: `26 + (-26) = 0`.
This is the arithmetic shadow of BRST nilpotency; no BRST complex is
formalized in this tree and nilpotency is outside the stated scope. -/
theorem critical_total_central_charge : (26 : ℝ) + (-26) = 0 := by norm_num

end GppGoogle80Cluster3

#print axioms GppGoogle80Cluster3.soft_pole_residue_extraction
#print axioms GppGoogle80Cluster3.wCoeff_jacobi
#print axioms GppGoogle80Cluster3.wCoeff_wedge_closure
#print axioms GppGoogle80Cluster3.inversion_eq_conj_of_norm_one
#print axioms GppGoogle80Cluster3.betaIntegral_nat
#print axioms GppGoogle80Cluster3.period_integral_shift_invariant
#print axioms GppGoogle80Cluster3.centralCharge_eq_26_iff
