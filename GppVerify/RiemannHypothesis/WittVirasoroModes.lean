/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ConformalCommutators
import GppVerify.CelestialHolography.WInfinityCentralSewing
import Mathlib.Tactic

/-!
# Witt modes, Virasoro bracket, stress tensor, primary OPE coefficients

Daniel's question: if the Riemann CFT needs a stress tensor, OPE and
Virasoro, why don't we have them? Survey answer: the tree has the
* wedge* — `ConformalCommutators` proves `L₋₁, L₀, L₁` with
`[L_m, L_n] = (n - m) L_{m+n}` for every weight `Δ`, and
`WInfinityCentralSewing` has the central polynomial with its wedge
vanishing. What was missing is everything past the wedge: `L_n` for
`|n| ≥ 2` as operators, the Virasoro bracket with its central term, a
stress tensor, and OPE coefficients. This module builds that layer.

## Cheapest falsifier first

Finite truncation is not a subalgebra: for `N ≥ 2`,
`[L_N, L_{N-1}]` has a nonzero `L_{2N-1}` coefficient outside the
truncation (`truncation_not_closed`). Only the wedge `{-1, 0, 1}`
closes finitely. So "finite modes" cannot substitute for the Virasoro
algebra; the full mode tower is forced. Likewise the wedge cannot
detect the central charge (`wedge_central_zero`), and the first
detecting bracket is `[L₂, L₋₂]` with central term `c/2`
(`bracketGen_two_neg_two`).

## What is built

* `wittOp Δ n`: the Witt generator `L_n = z^{n+1}∂ + Δ(n+1)z^n` as a
  concrete operator on mode sequences, extending the wedge operators
  of `ConformalCommutators` (same sign convention
  `[L_m, L_n] = (n - m) L_{m+n}`, proved for all `m, n` in
  `witt_bracket`).
* `bracketGen c m n`: the Virasoro bracket of generators, with central
  term `GppWInfinityCentralSewing.central c m` on the anti-diagonal.
  Antisymmetry, wedge closure, truncation escape, and the two scalar
  identities that are the Jacobi content at generator level
  (`witt_jacobi_coeff`, `central_cocycle_jacobi`).
* Stress tensor as the weight-`2` density: mode `n` sits at Laurent
  degree `-n - 2`, `L₀` eigenvalue `-n` (`stress_mode_L0`), finite
  field expansion `stressField`.
* Primary OPE coefficient layer: `T(z)φ(w)` singular coefficients
  `Δφ(w)` at `(z-w)⁻²` and `φ'(w)` at `(z-w)⁻¹` (`opeCoeffs`), and the
  shadow pairing of weights `Δ ↔ 1 - Δ` with `L₀` eigenvalues summing
  to `1` (`shadow_L0_sum`).

Scope: exact algebra of modes, brackets and OPE coefficients. This is
not a construction of a CFT representation (no Verma module, no
crossing, no state-operator map); it is the operator/bracket layer the
tree was missing, with the truncation falsifier marking why the layer
cannot be finite.
-/

open Complex GppWInfinityCentralSewing

noncomputable section

namespace GppWittVirasoro

/-! ## Witt generators as concrete operators on mode sequences -/

/-- Mode basis vector: the monomial `z^k` as a sequence. -/
def basis (k : ℤ) : ℤ → ℂ := Pi.single k 1

/-- The Witt generator of weight `Δ`:
`L_n = z^{n+1}∂ + Δ(n+1)z^n`, acting on mode sequences by
`(L_n f)_j = (j - n + Δ(n+1)) f_{j-n}`. For `n ∈ {-1, 0, 1}` these
are the operators of `ConformalCommutators`. -/
def wittOp (Δ : ℂ) (n : ℤ) (f : ℤ → ℂ) : ℤ → ℂ :=
  fun j => (((j - n : ℤ) : ℂ) + Δ * (n + 1 : ℤ)) * f (j - n)

/-- Action on a monomial: `L_n z^k = (k + Δ(n+1)) z^{n+k}`. -/
theorem wittOp_basis (Δ : ℂ) (n k : ℤ) :
    wittOp Δ n (basis k) =
      ((k : ℂ) + Δ * (n + 1 : ℤ)) • basis (n + k) := by
  funext j
  by_cases hj : j = n + k
  · subst hj
    have e1 : n + k - n = k := by ring
    simp [wittOp, basis, Pi.single_apply, e1]
  · have hjk : j - n ≠ k := by
      intro h
      apply hj
      omega
    have hj' : n + k ≠ j := fun h => hj h.symm
    simp [wittOp, basis, Pi.single_apply, hj, hjk, hj']

/-- **The Witt bracket for all modes**, in the sign convention of
`ConformalCommutators`: `[L_m, L_n] = (n - m) L_{m+n}`, pointwise on
mode sequences, for every weight `Δ`. The central charge is invisible
at this level: this is a representation of the Witt algebra, so any
`c ≠ 0` must come from the extension below, not from these operators. -/
theorem witt_bracket (Δ : ℂ) (m n : ℤ) (f : ℤ → ℂ) (j : ℤ) :
    wittOp Δ m (wittOp Δ n f) j - wittOp Δ n (wittOp Δ m f) j =
      ((n - m : ℤ) : ℂ) * wittOp Δ (m + n) f j := by
  simp only [wittOp]
  have e1 : j - m - n = j - (m + n) := by ring
  have e2 : j - n - m = j - (m + n) := by ring
  rw [e1, e2]
  push_cast
  ring

/-- `L₀` eigenvalue on a monomial of weight `Δ`: `k + Δ`. -/
theorem wittOp_zero_basis (Δ : ℂ) (k : ℤ) :
    wittOp Δ 0 (basis k) = ((k : ℂ) + Δ) • basis k := by
  have h := wittOp_basis Δ 0 k
  simpa using h

/-! ## The Virasoro bracket of generators -/

/-- Generator `L_n` in the extended algebra `(modes, central)`. -/
def gen (n : ℤ) : (ℤ →₀ ℂ) × ℂ := (Finsupp.single n 1, 0)

/-- The central generator `K`. -/
def centralGen : (ℤ →₀ ℂ) × ℂ := (0, 1)

/-- **Virasoro bracket of generators** at central charge `c`:
`[L_m, L_n] = (n - m) L_{m+n} + δ_{m+n,0} · (c/12)(m³ - m) K`,
with the central polynomial of `WInfinityCentralSewing`. -/
def bracketGen (c : ℝ) (m n : ℤ) : (ℤ →₀ ℂ) × ℂ :=
  (((n - m : ℤ) : ℂ) • Finsupp.single (m + n) 1,
    if m + n = 0 then (central c m : ℂ) else 0)

/-- The central polynomial is odd in the mode index. -/
theorem central_neg (c : ℝ) (m : ℤ) : central c (-m) = -central c m := by
  simp only [central]
  push_cast
  ring

/-- The Virasoro bracket is antisymmetric on generators. -/
theorem bracketGen_antisymm (c : ℝ) (m n : ℤ) :
    bracketGen c m n = -bracketGen c n m := by
  unfold bracketGen
  apply Prod.ext
  · ext k
    simp only [Prod.fst_neg, Finsupp.neg_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, add_comm n m]
    split_ifs with h
    · push_cast
      ring
    · simp
  · simp only [Prod.snd_neg]
    by_cases h : m + n = 0
    · have hn : n = -m := by omega
      subst hn
      simp [central_neg]
    · have h' : n + m ≠ 0 := by omega
      simp [h, h']

/-- The wedge cannot detect the central charge: for `m ∈ {-1, 0, 1}`
the central term vanishes even on the anti-diagonal. This is why the
tree's wedge operators never saw `c`. -/
theorem wedge_central_zero (c : ℝ) {m n : ℤ}
    (hm : m = -1 ∨ m = 0 ∨ m = 1) : (bracketGen c m n).2 = 0 := by
  unfold bracketGen
  split_ifs with h
  · rcases hm with rfl | rfl | rfl <;> norm_num [central]
  · rfl

/-- The first bracket that detects the central charge:
`[L₂, L₋₂] = -4 L₀ + (c/2) K`. -/
theorem bracketGen_two_neg_two (c : ℝ) :
    bracketGen c 2 (-2) =
      (-4 : ℂ) • gen 0 + ((c / 2 : ℝ) : ℂ) • centralGen := by
  unfold bracketGen gen centralGen
  rw [central_mode_two]
  apply Prod.ext
  · ext k
    simp [Finsupp.single_apply]
  · simp

/-- **Truncation falsifier.** For `N ≥ 2` the bracket `[L_N, L_{N-1}]`
has coefficient `-1` at mode `2N - 1 > N`: finite mode truncation is
not a subalgebra. The Virasoro tower cannot be cut off; only the
wedge closes finitely. -/
theorem truncation_not_closed {N : ℤ} (hN : 2 ≤ N) (c : ℝ) :
    (bracketGen c N (N - 1)).1 (2 * N - 1) = -1 ∧ N < 2 * N - 1 := by
  constructor
  · unfold bracketGen
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    rw [if_pos (by ring : N + (N - 1) = 2 * N - 1)]
    push_cast
    ring
  · omega

/-- Jacobi content, Witt part: the cyclic coefficient identity. -/
theorem witt_jacobi_coeff (m n p : ℤ) :
    ((n - m : ℤ) : ℂ) * ((p - (m + n) : ℤ) : ℂ) +
      ((p - n : ℤ) : ℂ) * ((m - (n + p) : ℤ) : ℂ) +
      ((m - p : ℤ) : ℂ) * ((n - (p + m) : ℤ) : ℂ) = 0 := by
  push_cast
  ring

/-- Jacobi content, central part: the cocycle identity. When
`m + n + p = 0`, the cyclic sum of `(n - m) · central c (m + n)`
vanishes; this is exactly the condition that the central extension is
a Lie algebra bracket on generators. -/
theorem central_cocycle_jacobi (c : ℝ) {m n p : ℤ}
    (h : m + n + p = 0) :
    ((n - m : ℤ) : ℂ) * (central c (m + n) : ℂ) +
      ((p - n : ℤ) : ℂ) * (central c (n + p) : ℂ) +
      ((m - p : ℤ) : ℂ) * (central c (p + m) : ℂ) = 0 := by
  have hp : p = -(m + n) := by omega
  subst hp
  simp only [central]
  push_cast
  ring

/-! ## Stress tensor: the weight-2 density -/

/-- Finite stress-tensor field from finitely many modes:
`T(z) = Σ_n a_n z^{-n-2}`. -/
def stressField (a : ℤ →₀ ℂ) (z : ℂ) : ℂ :=
  a.sum fun n c => c * z ^ (-n - 2)

/-- The stress tensor is a weight-`2` primary density: its mode `n`
sits at Laurent degree `-n - 2` and `L₀` acts with eigenvalue `-n`.
In particular `L₀` is the dilation density operator, and the mode
expansion is diagonalized by it. -/
theorem stress_mode_L0 (n : ℤ) :
    wittOp 2 0 (basis (-n - 2)) = (-(n : ℂ)) • basis (-n - 2) := by
  have h := wittOp_zero_basis 2 (-n - 2)
  rw [h]
  congr 1
  push_cast
  ring

/-- A single stress mode field is the monomial `z^{-n-2}`. -/
theorem stressField_single (n : ℤ) (c : ℂ) (z : ℂ) :
    stressField (Finsupp.single n c) z = c * z ^ (-n - 2) := by
  simp [stressField]

/-! ## Primary OPE coefficients and the shadow pairing -/

/-- Singular OPE coefficients of `T(z) φ(w)` as a Laurent coefficient
sequence in `z - w`: `Δφ(w)` at degree `-2`, `φ'(w)` at degree `-1`,
zero elsewhere. This is the coefficient layer of
`T(z)φ(w) ~ Δφ(w)/(z-w)² + φ'(w)/(z-w)`. -/
def opeCoeffs (Δ : ℂ) (φ : ℂ → ℂ) (w : ℂ) : ℤ → ℂ :=
  Pi.single (-2) (Δ * φ w) + Pi.single (-1) (deriv φ w)

theorem opeCoeffs_neg_two (Δ : ℂ) (φ : ℂ → ℂ) (w : ℂ) :
    opeCoeffs Δ φ w (-2) = Δ * φ w := by
  simp [opeCoeffs, Pi.single_apply]

theorem opeCoeffs_neg_one (Δ : ℂ) (φ : ℂ → ℂ) (w : ℂ) :
    opeCoeffs Δ φ w (-1) = deriv φ w := by
  simp [opeCoeffs, Pi.single_apply]

theorem opeCoeffs_of_ne {k : ℤ} (hk2 : k ≠ -2) (hk1 : k ≠ -1)
    (Δ : ℂ) (φ : ℂ → ℂ) (w : ℂ) :
    opeCoeffs Δ φ w k = 0 := by
  simp [opeCoeffs, Pi.single_apply, hk2, hk1]

/-- A primary of weight `Δ` has `L₀` eigenvalue `Δ` on its ground
mode. -/
theorem primary_L0 (Δ : ℂ) :
    wittOp Δ 0 (basis 0) = Δ • basis 0 := by
  have h := wittOp_zero_basis Δ 0
  simpa using h

/-- Shadow weight in dimension `1`: `Δ ↦ 1 - Δ`. -/
def shadowWeight (Δ : ℂ) : ℂ := 1 - Δ

theorem shadowWeight_involutive (Δ : ℂ) :
    shadowWeight (shadowWeight Δ) = Δ := by
  simp [shadowWeight]

/-- The shadow pairing: a primary and its shadow have `L₀` eigenvalues
summing to `1`, the fixed point `Δ = 1/2` being the critical line.
The two-point exponent `2Δ` of the primary and `2(1 - Δ)` of its
shadow sum to `2`, the stress-tensor weight. -/
theorem shadow_L0_sum (Δ : ℂ) :
    Δ + shadowWeight Δ = 1 ∧ 2 * Δ + 2 * shadowWeight Δ = 2 := by
  simp [shadowWeight]
  ring

theorem shadow_fixed_iff (Δ : ℂ) :
    shadowWeight Δ = Δ ↔ Δ = 1 / 2 := by
  unfold shadowWeight
  constructor
  · intro h
    have h2 : (2 : ℂ) * Δ = 1 := by linear_combination -h
    linear_combination h2 / 2
  · intro h
    rw [h]
    norm_num


/-! ## Feigin–Fuks layer: charged fermions, background charge `τ`

Claude's layer: the representation is labelled by
`κ = 1/2 + iτ` (a charge/shift parameter), not by a primary weight
`Δ`. The deformed generators
`D_n = L_n + iτnJ_n - (τ²/2)δ_{n0}K` satisfy Virasoro with
`c = 1 + 12τ²`. Sign note: the formula as relayed,
`L_n = L_n^0 + iτnJ_n + (τ²/2)δ`, is in the standard convention
`[l_m, l_n] = (m - n)l_{m+n}`; in this tree's convention
`[L_m, L_n] = (n - m)L_{m+n}` (`L = -l`) the `δ` term flips sign and
`c` is unchanged. The bracket below is explicit and bilinear on
`(L-modes, J-modes, central)`, with current algebra
`[J_m, J_n] = mδ_{m+n,0}K`, `[L_m, J_n] = nJ_{m+n}`, and undeformed
`c₀ = 1` Sugawara sector; the deformed bracket is derived, not
assumed. -/

/-- Extended algebra element: `(L-mode coefficients, J-mode
coefficients, central coefficient)`. -/
abbrev Ext := (ℤ →₀ ℂ) × (ℤ →₀ ℂ) × ℂ

/-- Bilinear bracket on the extended algebra. -/
def extBracket (x y : Ext) : Ext :=
  (x.1.sum fun m a => y.1.sum fun n b =>
      (a * b * ((n - m : ℤ) : ℂ)) • Finsupp.single (m + n) 1,
    (x.1.sum fun m a => y.2.1.sum fun n b =>
        (a * b * (n : ℂ)) • Finsupp.single (m + n) 1) +
      (x.2.1.sum fun m a => y.1.sum fun n b =>
        (a * b * (-(m : ℂ))) • Finsupp.single (m + n) 1),
    (x.1.sum fun m a => y.1.sum fun n b =>
        if m + n = 0 then a * b * (central 1 m : ℂ) else 0) +
      (x.2.1.sum fun m a => y.2.1.sum fun n b =>
        if m + n = 0 then a * b * (m : ℂ) else 0))

/-- Undeformed Virasoro generator in the extended algebra. -/
def extL (n : ℤ) : Ext := (Finsupp.single n 1, 0, 0)

/-- Current generator `J_n` (charged-fermion bosonization current). -/
def extJ (n : ℤ) : Ext := (0, Finsupp.single n 1, 0)

/-- Central generator in the extended algebra. -/
def extK : Ext := (0, 0, 1)

/-- Feigin–Fuks deformed generator at background charge `τ`:
`D_n = L_n + iτnJ_n - (τ²/2)δ_{n0}K`. -/
def deformedGen (τ : ℝ) (n : ℤ) : Ext :=
  (Finsupp.single n 1,
    (Complex.I * (τ : ℂ) * (n : ℂ)) • Finsupp.single n 1,
    if n = 0 then -((τ : ℂ) ^ 2 / 2) else 0)

/-- **Feigin–Fuks bracket.** The deformed generators satisfy Virasoro
with central charge `c = 1 + 12τ²`:
`[D_m, D_n] = (n - m)D_{m+n} + δ_{m+n,0} · central (1 + 12τ²) m · K`.
For real `τ` this is the unitary range `c ≥ 1`. -/
theorem deformedGen_bracket (τ : ℝ) (m n : ℤ) :
    extBracket (deformedGen τ m) (deformedGen τ n) =
      ((n - m : ℤ) : ℂ) • deformedGen τ (m + n) +
        (if m + n = 0 then (central (1 + 12 * τ ^ 2) m : ℂ) else 0) •
          extK := by
  by_cases h : m + n = 0
  · have hn : n = -m := by omega
    subst hn
    unfold extBracket deformedGen extK
    simp only [Finsupp.sum_single_index, Finsupp.smul_sum, Finsupp.sum_smul_index,
      add_neg_cancel, ↓reduceIte]
    apply Prod.ext
    · ext k
      simp only [Prod.fst_add, Prod.fst_smul, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> simp_all <;> push_cast <;> ring
    apply Prod.ext
    · ext k
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_smul, Prod.snd_smul,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, Pi.zero_apply]
      split_ifs <;> simp_all <;> push_cast <;> ring
    · simp only [Prod.snd_add, Prod.snd_smul, smul_eq_mul, add_neg_cancel,
        ↓reduceIte, neg_eq_zero]
      by_cases hm : m = 0
      · subst hm
        simp [central]
      · simp only [hm, ↓reduceIte, central]
        push_cast
        ring
  · unfold extBracket deformedGen extK
    simp only [Finsupp.sum_single_index, Finsupp.smul_sum, Finsupp.sum_smul_index,
      h, ↓reduceIte, add_zero, zero_smul]
    apply Prod.ext
    · ext k
      simp only [Prod.fst_add, Prod.fst_smul, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
        Pi.zero_apply, add_zero]
      split_ifs <;> simp_all <;> push_cast <;> ring
    apply Prod.ext
    · ext k
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_smul, Prod.snd_smul,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, Pi.zero_apply, add_zero]
      split_ifs <;> simp_all <;> push_cast <;> ring
    · simp only [Prod.snd_add, Prod.snd_smul, smul_eq_mul, h, ↓reduceIte,
        add_zero, mul_zero]
      by_cases hm : m = 0
      · subst hm
        simp [h]
      · by_cases hn : n = 0
        · subst hn
          simp [h]
        · simp [hm, hn, h]

/-- The `κ` label of the charged-fermion representation:
`κ = 1/2 + iτ`. This is a charge/shift parameter, not a primary
weight `Δ`. -/
def kappa (τ : ℝ) : ℂ := 1 / 2 + Complex.I * (τ : ℂ)

/-- `κ` lies on the critical line for real `τ`. -/
theorem kappa_re (τ : ℝ) : (kappa τ).re = 1 / 2 := by
  simp [kappa]

/-- Shadow of `κ` is its conjugate: `1 - κ = κ̄`, i.e. `τ ↦ -τ`
across the fold. -/
theorem kappa_shadow (τ : ℝ) :
    shadowWeight (kappa τ) = starRingEnd ℂ (kappa τ) := by
  apply Complex.ext <;> simp [kappa, shadowWeight] <;> norm_num

/-- Central charge as a function of `κ`:
`c = 1 - 12(κ - 1/2)²`, which on the critical line is `1 + 12τ²`. -/
theorem centralCharge_kappa (τ : ℝ) :
    (1 + 12 * τ ^ 2 : ℝ) =
      (1 - 12 * (kappa τ - 1 / 2) ^ 2).re := by
  have hκ : kappa τ - 1 / 2 = Complex.I * (τ : ℂ) := by
    simp [kappa]
  rw [hκ]
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring_nf

/-- Unitary range: real `τ` gives `c = 1 + 12τ² ≥ 1`, with equality
only at `τ = 0` (the undeformed `c = 1` charged fermion). -/
theorem centralCharge_ge_one (τ : ℝ) : 1 ≤ 1 + 12 * τ ^ 2 := by
  nlinarith [sq_nonneg τ]

theorem centralCharge_eq_one_iff (τ : ℝ) :
    1 + 12 * τ ^ 2 = 1 ↔ τ = 0 := by
  constructor
  · intro h
    nlinarith [sq_nonneg τ, h]
  · intro h
    simp [h]

/-- `κ` determines `τ`: the label is faithful. -/
theorem kappa_injective : Function.Injective kappa := by
  intro a b h
  have him := congrArg Complex.im h
  simp [kappa] at him
  exact him

end GppWittVirasoro

end

#print axioms GppWittVirasoro.witt_bracket
#print axioms GppWittVirasoro.bracketGen_antisymm
#print axioms GppWittVirasoro.bracketGen_two_neg_two
#print axioms GppWittVirasoro.truncation_not_closed
#print axioms GppWittVirasoro.central_cocycle_jacobi
#print axioms GppWittVirasoro.stress_mode_L0
#print axioms GppWittVirasoro.shadow_L0_sum
#print axioms GppWittVirasoro.deformedGen_bracket
#print axioms GppWittVirasoro.kappa_shadow
#print axioms GppWittVirasoro.centralCharge_kappa
