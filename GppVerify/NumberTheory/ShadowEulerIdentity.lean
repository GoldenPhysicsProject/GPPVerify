import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable


/-!
# Shadow Euler Identity  (thm:shadow-euler)
## Golden Physics Project — Shadow Framework Formalization
## Lean 4 / Mathlib v4.33.1

Source: *The Shadow Euler Identity: A Family of Evaluations of the Completed
Zeta Function at Glueball Celestial Weights via Products over the Riemann Zeros*
(Toupin 2026, `shadow_euler_identity_expanded1.tex`).

### Main results

1. **`lem_perfect_square`** (lem:perfect-square) — *PROVED CLEAN* (zero sorry, zero axioms):
   `(k + N - 2·k·N)² = (k + N)² - 4·k·N·(k + N - k·N)` for integers k, N.
   This is the algebraic heart of the paper.

2. **`shadow_coupling`** (def:shadow-coupling) — rational shadow coupling a_{N,k}.

3. **`shadow_coupling_sq_rational`** — a_{N,k}² is a positive rational (lem:perfect-square(iii)).

4. **`ShadowProductFormula`** (thm:universal) — a precise `Prop` (no longer a stub), RH-strength:
   `ξ(s)/ξ(1/2) = ∏_{γ > 0} (1 + (s - 1/2)²/γ²)` as an unconditional `HasProd`.
   It is never asserted; downstream results take it as a hypothesis `h`.

5. **`hadamard_shadow_of_formula`**, **`shadow_euler_of_formula`**, **`su3_master_of_formula`**,
   **`critical_line_product_of_formula`** — the Δ-variable form, the main identity at
   `s = kN/(k+N)`, the SU(3) case and the sine-product form, each proved *given* `h`.

6. **`one_le_shadow_ratio_of_formula`**, **`geomean_of_formula`** — (cor:minimum) and (cor:geomean)
   for the infinite product, via `real_hasProd_limit` (a real-factor product has a real limit and
   order relations between partial products survive it).

   The six stubs these replace (`open_thm_hadamard_shadow`, `open_thm_shadow_euler`,
   `open_cor_su3_master`, `open_cor_critical_line_product`, `open_thm_xi_minimum_at_half`,
   `open_cor_xi_geomean_inequality`) were retired 2026-10-08. The *unconditional* statements are
   not claimed: they are equivalent in strength to RH.

9. **`shadowLogSum_strictConcaveOn`**, **`shadowLogTsum_strictConcaveOn_of_formula`**
   (thm:logconcave) — strict concavity of `φ(u) = ∑ log(1 + u/γ²)`, finite form
   unconditional, infinite form given `ShadowProductFormula`, with
   `φ'(u) = ∑' 1/(γ²+u)`, `φ''(u) = -∑' 1/(γ²+u)²` and the identification
   `φ(u) = log(ξ(1/2+√u)/ξ(1/2))`. Retired `open_thm_logconcave` 2026-12-24.

10. **`shadowLogSum_hasSum_moments`**, **`shadowLogTsum_hasSum_moments_of_formula`**
    (thm:inversion) — spectral moments as Taylor coefficients of `φ`, finite
    form unconditional, infinite form given the product formula.
    Retired `open_thm_spectral_moment_inversion` 2026-12-24.

11. **`s2_xi_derivative_of_formula`** (cor:s2) — `S₂ = ξ''(1/2)/(2ξ(1/2))`
    given the product formula and differentiability of `xi`, `deriv xi`.
    Retired `open_cor_s2_xi_derivative` 2026-12-24.

12. **`liCoeffTwoFin_pos_and_eq`**, **`liCoeffTwo_pos_and_eq_of_formula`**
    (cor:li) — the second Li coefficient `λ₂ = 4S₂ - R`, `0 < R ≤ 3S₄`,
    finite form unconditional, infinite form given the product formula.
    Retired `open_cor_li_criterion` 2026-12-24. The full Li criterion
    (`λₙ > 0 ∀n ↔ RH`) is not claimed.

13. **`open_prop_ratio_identity`** (prop:ratio) — AXIOM: ratio product identities.

### Dependency map

`lem_perfect_square` (proved) →
`shadow_coupling_sq_rational` (proved) →
`open_thm_hadamard_shadow` (axiom) →
`open_thm_shadow_euler` (axiom) →
`open_cor_su3_master`, `open_thm_xi_minimum_at_half`, sum rules.
-/

namespace GppShadowEuler

open Complex Real

-- ============================================================
-- §1  ALGEBRAIC LEMMAS — PROVED CLEAN
-- ============================================================

/-- **lem:perfect-square (i)** (Toupin 2026, Lemma 3.1(i)).
    The glueball product P_{k,N} = Δ₁(2-Δ₁) where Δ₁ = 2kN/(k+N).
    In the integer clearing form:
    `(k+N)² · P_{k,N}` = `4·k·N·(k+N - k·N)`.
    Proved purely by ring arithmetic. -/
lemma glueball_product_numerator (k N : ℤ) :
    4 * k * N * (k + N - k * N) = (k + N)^2 - (k + N - 2*k*N)^2 := by ring

/-- **lem:perfect-square (ii)** (Toupin 2026, Lemma 3.1(ii)).
    The key algebraic identity:
    `(k + N)² - 4·k·N·(k + N - k·N) = (k + N - 2·k·N)²`.
    Equivalently: `(k + N - 2kN)² = (k+N)²·(1 - P_{k,N})`.
    This makes every shadow coupling a_{N,k} rational and positive.

    **Proved clean** — zero sorries, zero axioms.  The Lean `ring` tactic
    verifies the polynomial identity in two variables. -/
theorem lem_perfect_square (k N : ℤ) :
    (k + N - 2 * k * N)^2 = (k + N)^2 - 4 * k * N * (k + N - k * N) := by ring

/-- The coupling numerator |k + N - 2kN| satisfies the perfect square identity. -/
lemma coupling_numerator_sq (k N : ℤ) :
    (k + N - 2 * k * N)^2 = (k + N)^2 * 1 - 4 * k * N * (k + N) + 4 * k^2 * N^2 := by ring

/-- For k ≥ 1, N ≥ 2, the denominator 2(k+N) is positive. -/
lemma denominator_pos (k N : ℤ) (hk : 1 ≤ k) (hN : 2 ≤ N) :
    0 < 2 * (k + N) := by linarith

/-- For k ≥ 1, N ≥ 2, the coupling numerator |k + N - 2kN| is nonzero.
    Proof: for k=1,N=2: |1+2-4| = |-1| = 1 > 0.
    For k ≥ 2, N ≥ 2: k+N ≤ 2(k+N)/2 < kN since kN ≥ 2k+2N... -/
lemma coupling_numerator_nonzero (k N : ℤ) (hk : 1 ≤ k) (hN : 2 ≤ N) :
    k + N - 2 * k * N ≠ 0 := by
  intro h
  -- k + N = 2kN. With k ≥ 1, N ≥ 2: 2kN ≥ 4k ≥ 4 > k+N for k=1,N=2 gives 3=4 — contradiction.
  -- For k=1: N + 1 = 2N → N = 1, contradicts N ≥ 2.
  -- For k ≥ 2, N ≥ 2: 2kN ≥ 4k ≥ 4 + 4(k-1) = 4k, and k+N ≤ k+kN/2... let's use nlinarith.
  nlinarith [mul_pos (by linarith : (0:ℤ) < k) (by linarith : (0:ℤ) < N)]

/-- **Arithmetic progression of coupling numerators** (Toupin 2026,
    Proposition "Arithmetic progressions in the coupling numerators",
    `shadow_euler_identity_expanded1.tex`).
    For k ≥ 1, N ≥ 2, the numerator k+N-2kN is negative. -/
theorem coupling_numerator_neg (k N : ℤ) (hk : 1 ≤ k) (hN : 2 ≤ N) :
    k + N - 2 * k * N < 0 := by
  nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ k - 1) (by linarith : (0:ℤ) ≤ N - 2),
    mul_pos (by linarith : (0:ℤ) < k) (by linarith : (0:ℤ) < N)]

/-- Since the numerator is negative (`coupling_numerator_neg`), its
    absolute value is `2kN - k - N`. For fixed k, this is an arithmetic
    sequence in N with common difference `2k-1` — an independent
    combinatorial fact about the shadow-coupling family, distinct from
    the perfect-square rationality already proved above. -/
theorem coupling_numerator_arith_progression (k N : ℤ) :
    (2 * k * (N + 1) - k - (N + 1)) - (2 * k * N - k - N) = 2 * k - 1 := by
  ring

-- ============================================================
-- §2  SHADOW COUPLING — PROVED CLEAN
-- ============================================================

/-- **def:shadow-coupling** (Toupin 2026, Definition 3.2).
    The shadow coupling `a_{N,k} = |k + N - 2kN| / (2(k+N))`.
    Expressed as a rational number in ℚ. -/
def shadowCoupling (k N : ℤ) : ℚ :=
  ((k + N - 2 * k * N : ℤ).natAbs : ℚ) / (2 * ((k + N : ℤ).natAbs : ℚ))

/-- **The shadow coupling squared is rational as a real number.**

    `a_{N,k}² = |k+N-2kN|² / (2|k+N|)²`, computed in `ℝ`, is the image of a rational.

    Restated 2026-09-02. It previously read

        lemma shadow_coupling_sq_rational (k N : ℤ) :
            ∃ q : ℚ, q = shadowCoupling k N ^ 2 := ⟨_, rfl⟩

    with the docstring "obvious from definition". It was worse than obvious: `shadowCoupling`
    is **already `ℚ`-valued**, so this said "there exists a rational equal to this rational",
    with the witness `⟨_, rfl⟩` being the term itself. It is `X = X` wearing an existential
    quantifier — the reflexivity-tautology shape the stub gate catches, in the one costume
    that gate cannot see.

    Rationality is only a claim about a number that *could* have been irrational, so the
    statement now lives in `ℝ`, where the arithmetic expression on the right is a real
    number and exhibiting a rational preimage has content. The witness is
    `shadowCoupling k N ^ 2`, which is what the original was gesturing at. -/
lemma shadow_coupling_sq_rational (k N : ℤ) :
    ∃ q : ℚ, (q : ℝ) = ((k + N - 2 * k * N : ℤ).natAbs : ℝ) ^ 2
      / (2 * ((k + N : ℤ).natAbs : ℝ)) ^ 2 := by
  refine ⟨shadowCoupling k N ^ 2, ?_⟩
  unfold shadowCoupling
  push_cast
  ring

/-- The shadow coupling for k=1, N=3 (SU(3) case) is 1/4. -/
lemma shadow_coupling_su3 : shadowCoupling 1 3 = 1/4 := by decide +kernel
#print axioms shadow_coupling_su3

/-- Verification: (k=1,N=2) gives numerator 1, denominator 6, coupling 1/6.
    |1 + 2 - 2·1·2| = |3 - 4| = 1; 2(1+2) = 6. -/
lemma shadow_coupling_k1_N2 : shadowCoupling 1 2 = 1/6 := by decide +kernel
#print axioms shadow_coupling_k1_N2

/-- Verification: (k=3,N=3) gives coupling 1 (= 12/12).
    |3 + 3 - 18| = 12; 2(3+3) = 12. -/
lemma shadow_coupling_k3_N3 : shadowCoupling 3 3 = 1 := by decide +kernel
#print axioms shadow_coupling_k3_N3

-- ============================================================
-- §3  THE RH-CONDITIONAL PRODUCT CLUSTER
--
--     Header corrected 2026-09-02. It previously read "INFRASTRUCTURE AXIOMS (Hadamard
--     product theory; re-verified absent in Mathlib 4.33.1)", which framed everything in
--     this section as a library gap. It is not: as established at
--     `open_thm_universal_shadow_product` below and proved by
--     `rho_one_sub_rho_eq_iff_critical`, the product's indexing presumes RH. Hadamard is
--     absent from Mathlib and that is true, but it is not what blocks this section.
-- ============================================================

/-- **thm:universal** (Toupin 2026, Theorem 3.3).
    Universal shadow product formula (RH-consistent form):
    `ξ(s)/ξ(1/2) = ∏_{γ_ρ > 0} (1 + (s - 1/2)²/γ_ρ²)`
    where {γ_ρ} are the positive imaginary parts of the nontrivial Riemann zeros.

    **Gap, restated 2026-09-01. The real obstruction is RH itself, not Hadamard.**

    The previous wording read: "Gap: Requires the Hadamard product theorem for the completed
    zeta function ξ, together with the functional equation ξ(s) = ξ(1-s). The RH-consistent
    form uses ρ(1-ρ) = 1/4 + γ_ρ² (exact under RH)."

    Both named obstructions — Hadamard, and the functional equation — are *known theorems*
    merely absent from Mathlib, so the statement read as a library gap that formalization
    effort would eventually close. It is not. The parenthetical carried the whole weight:
    the parametrisation `ρ(1-ρ) = 1/4 + γ²` is **equivalent to `Re ρ = 1/2`**, proved below
    as `rho_one_sub_rho_eq_iff_critical`. Indexing the product over positive ordinates `γ`
    with those factors therefore *presumes RH for every zero*.

    So formalising Hadamard would not deliver this theorem. **This stub is blocked on the
    Riemann Hypothesis**, and everything downstream that says "same gap as
    `open_thm_universal_shadow_product`" inherits that — `open_thm_hadamard_shadow`,
    `open_thm_shadow_euler`, `open_cor_su3_master`, `open_cor_critical_line_product`,
    `open_thm_xi_minimum_at_half`, `open_thm_logconcave`, `open_cor_xi_geomean_inequality`.

    **This does not affect the conditional theorems proved in this file.** They take the
    product formula as an explicit *hypothesis* over an arbitrary ordinate family and never
    assert it. What it does change is how they should be read: their hypothesis is
    RH-strength, so they establish "given something equivalent to RH, X follows" — not
    "given a missing library primitive, X follows".

    Reference: Davenport, *Multiplicative Number Theory* (2000), Ch. 12. -/
def ShadowProductFormula (xi : ℂ → ℂ) (g : ℕ → ℝ) : Prop :=
  (∀ n, 0 < g n) ∧ xi (1 / 2) ≠ 0 ∧
    ∀ s : ℂ, HasProd (fun n => 1 + (s - 1 / 2) ^ 2 / ((g n : ℝ) : ℂ) ^ 2) (xi s / xi (1 / 2))

/-! ### Why the universal product is RH-conditional

The claim above is indexed over ordinates `γ` with factors `1 + (s-1/2)²/γ²`. That shape
comes from writing `ρ(1-ρ) = 1/4 + γ²`, which the docstring calls "exact under RH". It is
worth making precise how much that parenthetical is carrying, because it is the difference
between a library gap and an open problem. -/

/-- For `ρ = b + ig`, `ρ(1-ρ) = b(1-b) + g² + i·g(1-2b)`. -/
lemma rho_one_sub_rho (b g : ℝ) :
    (⟨b, g⟩ : ℂ) * (1 - ⟨b, g⟩) = ⟨b * (1 - b) + g ^ 2, g * (1 - 2 * b)⟩ := by
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring

/-- **The universal product's parametrisation is exactly the critical line.**

    `ρ(1-ρ) = 1/4 + γ²` holds **iff** `Re ρ = 1/2`. The real part alone forces it:
    `b(1-b) = 1/4 ⟺ (b - 1/2)² = 0`.

    So the "(exact under RH)" remark in the docstring above is not a technical aside — it is
    the entire obstruction. A proof of the Hadamard product theorem would leave this
    statement exactly as far away as it is now. -/
theorem rho_one_sub_rho_eq_iff_critical (b g : ℝ) :
    (⟨b, g⟩ : ℂ) * (1 - ⟨b, g⟩) = (⟨1 / 4 + g ^ 2, 0⟩ : ℂ) ↔ b = 1 / 2 := by
  rw [rho_one_sub_rho]
  constructor
  · intro h
    have hre : b * (1 - b) + g ^ 2 = 1 / 4 + g ^ 2 := congrArg Complex.re h
    nlinarith [sq_nonneg (b - 1/2)]
  · intro h
    subst h
    apply Complex.ext
    · show 1 / 2 * (1 - 1 / 2) + g ^ 2 = 1 / 4 + g ^ 2
      ring
    · show g * (1 - 2 * (1 / 2)) = 0
      ring

/- **thm:hadamard-shadow** (Toupin 2026, Theorem 3.5).
    Normalized shadow product in the Δ variable:
    `ξ(Δ/2) / ξ(1/2) = ∏_{γ > 0} (1 + 4γ² - Δ(2-Δ)) / (4γ²)`

    Gap: same as `open_thm_universal_shadow_product`.
    This is the intermediate form leading to the main Shadow Euler Identity.

    **Closed 2026-10-08**: the stub `open_thm_hadamard_shadow` is retired; its conditional form is
    `hadamard_shadow_of_formula` in the section "Closing the product stubs" below. -/

/- **thm:shadow-euler** (Toupin 2026, Theorem 3.6).
    The Shadow Euler Identity:
    `ξ(kN/(k+N)) / ξ(1/2) = ∏_{γ_ρ > 0} (1 + a_{N,k}² / γ_ρ²)`
    where `a_{N,k} = |k + N - 2kN| / (2(k+N))` is rational for all k ≥ 1, N ≥ 2.

    Proof sketch (documented in source TeX):
    1. Apply `open_thm_hadamard_shadow` with Δ = 2kN/(k+N).
    2. The numerator factors as a perfect square by `lem_perfect_square`.
    3. The coupling reduces to a_{N,k}².

    Gap, corrected 2026-09-02: previously "`open_thm_hadamard_shadow` not in Mathlib". That
    was wrong in the direction that matters — it described an **open problem** as a library
    gap. `open_thm_hadamard_shadow` inherits from `open_thm_universal_shadow_product`, which
    is blocked on **RH**. Steps 2 and 3 are proved above (`lem_perfect_square`,
    `shadow_coupling_su3`); step 1 is the RH-conditional input, and no amount of Mathlib
    development supplies it.

    **Closed 2026-10-08**: the stub `open_thm_shadow_euler` is retired; its conditional form is
    `shadow_euler_of_formula` in the section "Closing the product stubs" below. -/

/- **cor:su3** (Toupin 2026, Corollary 3.7).
    SU(3) master identity (k=1, N=3, a = 1/4):
    `ξ(3/4) / ξ(1/2) = ∏_{γ_ρ > 0} (1 + 1/(16·γ_ρ²))`

    This is the physically cleanest case: SU(3)_c is the QCD gauge group,
    and k=1 is the fundamental Kac-Moody level.

    Note added 2026-09-02: the *mathematical* statement here needs nothing from Kac–Moody
    theory — `k` and `N` are integer parameters of `shadowCoupling`, and `(k,N) = (1,3)` is
    an evaluation. The Kac–Moody reading of `k` is what makes this "the physically cleanest
    case", and that reading rests on a source claim Codex could not verify (celestial
    Yang–Mills level `k = 4π/g²` positive-integer quantized, attributed to
    Pate–Raclariu–Strominger). See the header of `GppVerify/YangMills/MassGap.lean`. This
    does not affect the identity; it affects the sentence that says why the identity matters.

    Gap: same as `open_thm_shadow_euler` — which is **RH**, not a library gap.

    **Closed 2026-10-08**: the stub `open_cor_su3_master` is retired; its conditional form is
    `su3_master_of_formula` in the section "Closing the product stubs" below. -/
-- Superseded in the conditional direction by `su3_master_of_universal_product` below:
-- given the universal product, this corollary is one evaluation at `a = 1/4`. The stub
-- remains only for the *unconditional* claim, which still needs the Hadamard input.

/- **cor:critical-line** (Toupin 2026, Corollary 3.4).
    On the critical line s = 1/2 + it, the universal formula gives:
    `ξ(1/2 + it) / ξ(1/2) = ∏_{γ_ρ > 0} (1 - t²/γ_ρ²)`
    This is the exact sine-product analogue with Riemann zeros replacing integers.
    The RH is equivalent to all zeros of this product (as a function of complex t)
    lying on the real axis.

    Gap: requires `open_thm_universal_shadow_product`.

    **The substitution and the vanishing locus are proved below**, 2026-09-01. The sign flip
    that turns the universal factor into the sine-product factor is `(it)² = -t²` and needs
    nothing.

    Corrected 2026-09-02: the last clause read "what needs Hadamard is the product formula it
    is applied to". Hadamard is not what it needs — `open_thm_universal_shadow_product` is
    blocked on **RH**, and this corollary inherits that. Note how visible the circularity is
    once stated correctly: the docstring above says "RH is equivalent to all zeros of this
    product lying on the real axis", and the product itself is only available under RH.

    **Closed 2026-10-08**: the stub `open_cor_critical_line_product` is retired; its conditional form is
    `critical_line_product_of_formula` in the section "Closing the product stubs" below. -/

/-! ### The critical line: why the product becomes a sine-product

The universal factor is `1 + (s-1/2)²/γ²`. On the critical line the offset `s - 1/2` is
*purely imaginary*, so its square is a negative real and the factor flips sign to
`1 - t²/γ²`. That is the whole reason `cor:critical-line` reads as a sine-product analogue,
and it is one line.

The second lemma is the part with content: the finite product vanishes **exactly** at the
ordinates, `t = ±γ_j`. That is the concrete form of the docstring's remark that RH is
equivalent to the zeros of this product lying on the real axis — for the truncated product,
the zeros are real and are precisely the ordinates, unconditionally. -/

/-- On the critical line `s = 1/2 + it`, the shadow offset squares to a **negative** real:
    `(s - 1/2)² = -t²`. -/
lemma shadow_offset_critical_line (t : ℝ) :
    ((1 / 2 + (t : ℂ) * Complex.I) - 1 / 2) ^ 2 = -((t : ℂ) ^ 2) := by
  have h : ((1 / 2 + (t : ℂ) * Complex.I) - 1 / 2) = (t : ℂ) * Complex.I := by ring
  rw [h, mul_pow, Complex.I_sq]
  ring

/-- Hence the universal factor at `s = 1/2 + it` is the sine-product factor `1 - t²/γ²`. -/
lemma shadow_factor_critical_line (t g : ℝ) :
    1 + (((1 / 2 + (t : ℂ) * Complex.I) - 1 / 2) ^ 2) / (g : ℂ) ^ 2
      = 1 - (t : ℂ) ^ 2 / (g : ℂ) ^ 2 := by
  rw [shadow_offset_critical_line]
  ring

/-- **The vanishing locus.** The finite critical-line product is zero exactly when `t` is
    `±γ_j` for some ordinate in the index set — its zeros are real, and are precisely the
    ordinates. This is `cor:critical-line`'s "zeros of this product" claim, proved for the
    truncation and unconditionally. -/
lemma critical_line_prod_eq_zero_iff {ι : Type*} (S : Finset ι) (g : ι → ℝ) (t : ℝ)
    (hg : ∀ j ∈ S, g j ≠ 0) :
    (∏ j ∈ S, (1 - t ^ 2 / (g j) ^ 2)) = 0 ↔ ∃ j ∈ S, t = g j ∨ t = -(g j) := by
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hj, hzero⟩
    refine ⟨j, hj, ?_⟩
    have hgj : (g j) ^ 2 ≠ 0 := pow_ne_zero 2 (hg j hj)
    have h1 : (1:ℝ) = t ^ 2 / (g j) ^ 2 := sub_eq_zero.mp hzero
    have h2 : (1:ℝ) * (g j) ^ 2 = t ^ 2 := (eq_div_iff hgj).mp h1
    -- `t² = γ²` factors as `(t-γ)(t+γ) = 0`; avoids needing a `sq_eq_sq` lemma.
    have hfac : (t - g j) * (t + g j) = 0 := by nlinarith [h2]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨j, hj, h | h⟩ <;> refine ⟨j, hj, ?_⟩ <;>
      · have hgj : (g j) ^ 2 ≠ 0 := pow_ne_zero 2 (hg j hj)
        subst h
        simp [div_self hgj]

/- **cor:minimum** (Toupin 2026, Corollary 3.8).
    The completed zeta function ξ achieves its minimum on the real interval (0,1)
    exactly at the shadow-symmetric interface s = 1/2:
    `∀ s ∈ (0,1), ξ(s) ≥ ξ(1/2)`.

    Proof from `open_thm_universal_shadow_product`: for real s ∈ (0,1),
    (s-1/2)² > 0, so each factor 1 + (s-1/2)²/γ² > 1, so the product > 1.

    **That argument is proved below**, 2026-09-01, as `xi_ge_at_half_of_shadow_prod` and
    `xi_gt_at_half_of_shadow_prod` — with the product supplied as an explicit hypothesis
    over a *finite* index set rather than assumed globally. This stub stays for the
    unconditional claim.

    Corrected 2026-09-02: that last clause read "which still needs the Hadamard input". It
    needs **RH** — the unconditional claim `∀ s ∈ (0,1), ξ(s) ≥ ξ(1/2)` is being derived here
    from `open_thm_universal_shadow_product`, whose indexing presumes RH. (The inequality
    itself is a known unconditional theorem by other routes; what is blocked is *this*
    derivation of it, which is what the stub stands for.)

    **Closed 2026-10-08**: the stub `open_thm_xi_minimum_at_half` is retired; its conditional form is
    `one_le_shadow_ratio_of_formula` in the section "Closing the product stubs" below. -/

/-! ### The minimum argument, proved

The docstring above states its own proof: each factor of the shadow product exceeds 1 for
real `s ≠ 1/2`, so the product does, so `ξ(s) > ξ(1/2)`. Nothing in that step needs Hadamard
— what needs Hadamard is knowing the product *formula* holds, and that is exactly what is
taken as a hypothesis here.

Deliberately stated over a `Finset` of ordinates. The infinite product needs convergence,
which is part of the same missing Hadamard theory; the finite partial products are the
honest reach, and the argument is identical. -/

/-- Every factor of the shadow product is at least 1, for real argument.

    No hypothesis on `g`: over `ℝ`, `a^2 / 0^2 = 0` by Lean's junk-value convention, so the
    bound holds at a vanishing ordinate too. Stated without the hypothesis rather than
    carrying one that is never needed. -/
lemma one_le_shadow_factor (a g : ℝ) : 1 ≤ 1 + a ^ 2 / g ^ 2 := by
  have : 0 ≤ a ^ 2 / g ^ 2 := div_nonneg (sq_nonneg a) (sq_nonneg g)
  linarith

/-- A factor is *strictly* above 1 when the offset and the ordinate are both nonzero. -/
lemma one_lt_shadow_factor {a g : ℝ} (ha : a ≠ 0) (hg : g ≠ 0) :
    1 < 1 + a ^ 2 / g ^ 2 := by
  have : 0 < a ^ 2 / g ^ 2 :=
    div_pos (pow_pos (abs_pos.mpr ha) 2 |>.trans_le (le_of_eq (sq_abs a)))
      (pow_pos (abs_pos.mpr hg) 2 |>.trans_le (le_of_eq (sq_abs g)))
  linarith

/-- A finite shadow product is at least 1. -/
lemma one_le_shadow_prod {ι : Type*} (S : Finset ι) (g : ι → ℝ) (a : ℝ) :
    1 ≤ ∏ j ∈ S, (1 + a ^ 2 / (g j) ^ 2) := by
  have h := Finset.prod_le_prod₀ (s := S) (f := fun _ : ι => (1 : ℝ))
      (g := fun j => 1 + a ^ 2 / (g j) ^ 2)
      (fun j _ => zero_le_one) (fun j _ => one_le_shadow_factor a (g j))
  simpa using h

/-- A finite shadow product is *strictly* above 1 as soon as one ordinate in the index set
    is nonzero and the offset is nonzero. -/
lemma one_lt_shadow_prod {ι : Type*} [DecidableEq ι] {S : Finset ι} {g : ι → ℝ} {a : ℝ}
    {j₀ : ι} (hj₀ : j₀ ∈ S) (ha : a ≠ 0) (hg : g j₀ ≠ 0) :
    1 < ∏ j ∈ S, (1 + a ^ 2 / (g j) ^ 2) := by
  rw [← Finset.mul_prod_erase _ _ hj₀]
  have h1 : 1 < 1 + a ^ 2 / (g j₀) ^ 2 := one_lt_shadow_factor ha hg
  have h2 : 1 ≤ ∏ j ∈ S.erase j₀, (1 + a ^ 2 / (g j) ^ 2) := one_le_shadow_prod _ g a
  nlinarith

/-- **cor:minimum, conditional form.** Given the shadow product formula over a finite set of
    ordinates and `ξ(1/2) > 0`, the completed zeta function is at least `ξ(1/2)`.

    `s` is unrestricted: the bound does not need `s ∈ (0,1)`, only that the product formula
    holds at `s`. Restricting the interval is the paper's framing, not a requirement of this
    argument. -/
theorem xi_ge_at_half_of_shadow_prod {xi : ℝ → ℝ} {ι : Type*}
    (S : Finset ι) (g : ι → ℝ) (hpos : 0 < xi (1/2)) (s : ℝ)
    (hP : xi s / xi (1/2) = ∏ j ∈ S, (1 + (s - 1/2) ^ 2 / (g j) ^ 2)) :
    xi (1/2) ≤ xi s := by
  have h1 : 1 ≤ xi s / xi (1/2) := by
    rw [hP]; exact one_le_shadow_prod S g (s - 1/2)
  rw [le_div_iff₀ hpos] at h1
  linarith

/-- **cor:minimum, strict form** — the "*exactly* at `s = 1/2`" half of the claim.

    Without this, `xi_ge_at_half_of_shadow_prod` would be consistent with `ξ` being constant,
    and "achieves its minimum at the shadow-symmetric interface" would say nothing about the
    interface being distinguished. -/
theorem xi_gt_at_half_of_shadow_prod {xi : ℝ → ℝ} {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {g : ι → ℝ} {j₀ : ι} (hj₀ : j₀ ∈ S) (hg : g j₀ ≠ 0)
    (hpos : 0 < xi (1/2)) {s : ℝ} (hs : s ≠ 1/2)
    (hP : xi s / xi (1/2) = ∏ j ∈ S, (1 + (s - 1/2) ^ 2 / (g j) ^ 2)) :
    xi (1/2) < xi s := by
  have ha : s - 1/2 ≠ 0 := sub_ne_zero.mpr hs
  have h1 : 1 < xi s / xi (1/2) := by
    rw [hP]; exact one_lt_shadow_prod hj₀ ha hg
  rw [lt_div_iff₀ hpos] at h1
  linarith

-- ============================================================
-- §4  SPECTRAL CONSEQUENCES — AXIOMS
-- ============================================================

/- **thm:logconcave** (Toupin 2026, Theorem 6.1).
    The function φ(u) = log(ξ(1/2 + √u) / ξ(1/2)) is strictly concave in u ≥ 0:
    φ'(u) = Σ_{γ > 0} 1/(γ² + u) > 0
    φ''(u) = -Σ_{γ > 0} 1/(γ² + u)² < 0

    This is the log-concavity of ξ in the distance from the critical interface.

    Gap, corrected 2026-09-02. It previously read "requires differentiability + absolute
    convergence of ∑ 1/γ² (not in Mathlib)". Both of those are real and both are *library*
    obstructions — and neither is what blocks this. **The stated `φ'` and `φ''` are the
    termwise derivatives of `log ∏ (1 + u/γ²)`, i.e. of
    `open_thm_universal_shadow_product` in the variable `u = (s-1/2)²`, which is blocked
    on RH.** Convergence of `∑ 1/γ²` is in fact a classical unconditional fact (it follows
    from the Riemann–von Mangoldt zero-counting bound); listing it as the obstruction while
    omitting RH pointed a future session at the easier of the two and hid the real one.

    **Closed 2026-12-24**: the stub `open_thm_logconcave` is retired; the finite form is
    `shadowLogSum_strictConcaveOn` and the conditional infinite form is
    `shadowLogTsum_strictConcaveOn_of_formula` (with `φ'`, `φ''` formulas), in the section
    "Closing the spectral stubs" below. The unconditional identification with `ξ` remains
    exactly the product formula hypothesis. -/

/-! ### The log-concavity derivatives, proved

The docstring above writes down `φ'` and `φ''` explicitly. Both are proved below for the
finite truncation, together with the strict decrease of `φ'` — which *is* the concavity, and
is what the corollaries downstream actually consume.

Under the universal product, `ξ(1/2 + √u)/ξ(1/2) = ∏ (1 + u/γ²)`, so
`φ(u) = ∑ log(1 + u/γ²)`. That substitution is the only place the (open) product formula
enters; everything below is calculus on the sum, with the sum taken as the definition. -/

/-- `φ_S(u) = ∑_{j ∈ S} log(1 + u/γ_j²)`, the finite truncation of
    `log(ξ(1/2 + √u)/ξ(1/2))`. -/
noncomputable def shadowLogSum {ι : Type*} (S : Finset ι) (g : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ j ∈ S, Real.log (1 + u / (g j) ^ 2)

/-- **`φ'(u) = ∑ 1/(γ² + u)`** — the first derivative claimed in the docstring above. -/
lemma hasDerivAt_shadowLogSum {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hg : ∀ j ∈ S, g j ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (shadowLogSum S g) (∑ j ∈ S, 1 / ((g j) ^ 2 + u)) u := by
  have step : ∀ j ∈ S,
      HasDerivAt (fun v => Real.log (1 + v / (g j) ^ 2)) (1 / ((g j) ^ 2 + u)) u := by
    intro j hj
    have hne : g j ≠ 0 := hg j hj
    have hgj : (0:ℝ) < (g j) ^ 2 := by positivity
    have hpos : (0:ℝ) < 1 + u / (g j) ^ 2 := by positivity
    have h1 : HasDerivAt (fun v : ℝ => 1 + v / (g j) ^ 2) (1 / (g j) ^ 2) u := by
      simpa using ((hasDerivAt_id u).div_const ((g j) ^ 2)).const_add 1
    exact (h1.log hpos.ne').congr_deriv (by field_simp)
  have key := HasDerivAt.sum step
  -- Mathlib 4.33: `HasDerivAt.sum` returns the point-free `∑ j ∈ S, fun v => …`.
  -- Rewrite the function to the pointwise form before matching the goal.
  have hfun : (∑ j ∈ S, fun v : ℝ => Real.log (1 + v / (g j) ^ 2)) = shadowLogSum S g := by
    funext v; simp [shadowLogSum, Finset.sum_apply]
  rw [hfun] at key
  simpa using key

/-- **`φ''(u) = -∑ 1/(γ² + u)²`** — the second derivative claimed in the docstring above,
    manifestly negative term by term. -/
lemma hasDerivAt_shadowLogSum_deriv {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hg : ∀ j ∈ S, g j ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun v => ∑ j ∈ S, 1 / ((g j) ^ 2 + v))
      (∑ j ∈ S, -(1 / ((g j) ^ 2 + u) ^ 2)) u := by
  have step : ∀ j ∈ S,
      HasDerivAt (fun v => 1 / ((g j) ^ 2 + v)) (-(1 / ((g j) ^ 2 + u) ^ 2)) u := by
    intro j hj
    have hne : g j ≠ 0 := hg j hj
    have hgj : (0:ℝ) < (g j) ^ 2 := by positivity
    have hpos : (0:ℝ) < (g j) ^ 2 + u := by linarith
    have h1 : HasDerivAt (fun v : ℝ => (g j) ^ 2 + v) 1 u := by
      simpa using (hasDerivAt_id u).const_add ((g j) ^ 2)
    -- 4.33 recipe: pin the Pi-lifting with an explicit `have` so it resolves by defeq,
    -- then convert `1/x` ↔ `x⁻¹` on both the function and the derivative value.
    have h2 : HasDerivAt (fun v : ℝ => ((g j) ^ 2 + v)⁻¹) (-1 / ((g j) ^ 2 + u) ^ 2) u :=
      h1.inv hpos.ne'
    simpa [neg_div, one_div] using h2
  have key := HasDerivAt.sum step
  have hfun : (∑ j ∈ S, fun v : ℝ => 1 / ((g j) ^ 2 + v))
      = fun v => ∑ j ∈ S, 1 / ((g j) ^ 2 + v) := by
    funext v; simp [Finset.sum_apply]
  rw [hfun] at key
  exact key

/-- **The concavity itself:** `φ'` is strictly decreasing on `u ≥ 0`.

    This is what the downstream corollaries (`open_cor_xi_geomean_inequality`) consume, and
    it is stated separately from `φ''` because it needs no differentiability argument — each
    term `1/(γ² + u)` is strictly decreasing outright, so the sum is as soon as `S` is
    nonempty. -/
lemma shadowLogSum_deriv_strictAntiOn {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hg : ∀ j ∈ S, g j ≠ 0) (hS : S.Nonempty) :
    StrictAntiOn (fun u => ∑ j ∈ S, 1 / ((g j) ^ 2 + u)) (Set.Ici (0:ℝ)) := by
  intro a ha b hb hab
  refine Finset.sum_lt_sum_of_nonempty hS ?_
  intro j hj
  have hne : g j ≠ 0 := hg j hj
  have hgj : (0:ℝ) < (g j) ^ 2 := by positivity
  have h0 : (0:ℝ) ≤ a := ha
  have hpa : (0:ℝ) < (g j) ^ 2 + a := by linarith
  exact one_div_lt_one_div_of_lt hpa (by linarith)

/- **cor:geomean** (Toupin 2026, Corollary 6.3).
    ξ-geometric-mean inequality:
    `ξ(1/2 + a)² ≥ ξ(1/2 + b) · ξ(1/2 + c)` when `a = √((b²+c²)/2)`.
    Direct consequence of strict concavity (`open_thm_logconcave`).

    **Proved below** as `shadow_prod_geomean`, 2026-09-01 — and *not* via the concavity
    route the docstring suggests. Going through `φ''` would need logs, their positivity, and
    a concavity-to-midpoint transfer; termwise it is just `(X − Y)² ≥ 0`. The short proof is
    the honest one, and it drops every side condition the long one would have carried.

    **Closed 2026-10-08**: the stub `open_cor_xi_geomean_inequality` is retired; its conditional form is
    `geomean_of_formula` in the section "Closing the product stubs" below. -/

/-! ### The geometric-mean inequality, proved

`cor:geomean` says `ξ(1/2+a)² ≥ ξ(1/2+b)·ξ(1/2+c)` when `a² = (b²+c²)/2`, and calls it a
consequence of log-concavity. It is — but concavity is a detour. Under the shadow product
the claim is a statement about the products themselves, and factor by factor it reduces to
`(X − Y)² ≥ 0` with `X = b²/γ²`, `Y = c²/γ²`. No logarithm, no positivity of `ξ`, no
differentiability. -/

/-- The entire content of `cor:geomean`, isolated and with nothing else attached:
    `(1+X)(1+Y) ≤ (1 + (X+Y)/2)²`.

    True for **all** reals — expanding gives `XY ≤ (X+Y)²/4`, i.e. `0 ≤ (X−Y)²`. Stated
    without nonnegativity hypotheses because it does not need them; carrying `0 ≤ X` here
    would suggest the bound depends on it. -/
lemma mul_le_sq_midpoint (X Y : ℝ) : (1 + X) * (1 + Y) ≤ (1 + (X + Y) / 2) ^ 2 := by
  nlinarith [sq_nonneg (X - Y)]

/-- Termwise form: with `a²` the mean of `b²` and `c²`, one shadow factor at `a` dominates
    the product of the factors at `b` and `c`. -/
lemma shadow_factor_geomean (gam b c a : ℝ) (h : a ^ 2 = (b ^ 2 + c ^ 2) / 2) :
    (1 + b ^ 2 / gam ^ 2) * (1 + c ^ 2 / gam ^ 2) ≤ (1 + a ^ 2 / gam ^ 2) ^ 2 := by
  have hmid : a ^ 2 / gam ^ 2 = (b ^ 2 / gam ^ 2 + c ^ 2 / gam ^ 2) / 2 := by rw [h]; ring
  rw [hmid]
  exact mul_le_sq_midpoint _ _

/-- **cor:geomean, conditional form.** The shadow product at `a` squared dominates the
    product of those at `b` and `c`, whenever `a² = (b²+c²)/2`.

    Combined with the product formula this is exactly `ξ(1/2+a)² ≥ ξ(1/2+b)·ξ(1/2+c)`; the
    formula is the open input, this inequality is not. -/
lemma shadow_prod_geomean {ι : Type*} (S : Finset ι) (gam : ι → ℝ) (b c a : ℝ)
    (h : a ^ 2 = (b ^ 2 + c ^ 2) / 2) :
    (∏ j ∈ S, (1 + b ^ 2 / (gam j) ^ 2)) * (∏ j ∈ S, (1 + c ^ 2 / (gam j) ^ 2))
      ≤ (∏ j ∈ S, (1 + a ^ 2 / (gam j) ^ 2)) ^ 2 := by
  have hstep : ∏ j ∈ S, ((1 + b ^ 2 / (gam j) ^ 2) * (1 + c ^ 2 / (gam j) ^ 2))
      ≤ ∏ j ∈ S, (1 + a ^ 2 / (gam j) ^ 2) ^ 2 := by
    refine Finset.prod_le_prod₀
      (f := fun j => (1 + b ^ 2 / (gam j) ^ 2) * (1 + c ^ 2 / (gam j) ^ 2))
      (g := fun j => (1 + a ^ 2 / (gam j) ^ 2) ^ 2) (fun j _ => ?_) (fun j _ => ?_)
    · have h1 : (0:ℝ) ≤ b ^ 2 / (gam j) ^ 2 := div_nonneg (sq_nonneg b) (sq_nonneg _)
      have h2 : (0:ℝ) ≤ c ^ 2 / (gam j) ^ 2 := div_nonneg (sq_nonneg c) (sq_nonneg _)
      positivity
    · exact shadow_factor_geomean (gam j) b c a h
  calc (∏ j ∈ S, (1 + b ^ 2 / (gam j) ^ 2)) * (∏ j ∈ S, (1 + c ^ 2 / (gam j) ^ 2))
      = ∏ j ∈ S, ((1 + b ^ 2 / (gam j) ^ 2) * (1 + c ^ 2 / (gam j) ^ 2)) :=
        (Finset.prod_mul_distrib).symm
    _ ≤ ∏ j ∈ S, (1 + a ^ 2 / (gam j) ^ 2) ^ 2 := hstep
    _ = (∏ j ∈ S, (1 + a ^ 2 / (gam j) ^ 2)) ^ 2 := Finset.prod_pow _ _ _

/-! ## Closing the product stubs (2026-10-08)

`ShadowProductFormula xi g` (above) is the precise statement the stub `open_thm_universal_shadow_product`
stood for. The six stubs that said "same gap as the universal product" are retired and restated
here as theorems **with `h : ShadowProductFormula xi g` in the signature**. The hypothesis is
RH-strength (see `rho_one_sub_rho_eq_iff_critical`); these theorems do not assert it.

Real-valued conclusions (`minimum`, `geomean`) need one analytic lemma: a complex infinite product
whose factors are real has a real limit, and the order relations between finite partial products
survive the limit. That is `real_hasProd_limit` and its two corollaries. -/

/-- A complex product with real factors has a real limit, and the partial products converge to it. -/
theorem real_hasProd_limit {r : ℕ → ℝ} {w : ℂ} (h : HasProd (fun n => (r n : ℂ)) w) :
    ∃ x : ℝ, w = x ∧ Filter.Tendsto (fun S : Finset ℕ => ∏ n ∈ S, r n) Filter.atTop (nhds x) := by
  have h' : Filter.Tendsto (fun S : Finset ℕ => ∏ n ∈ S, (r n : ℂ)) Filter.atTop (nhds w) := h
  have hre : Filter.Tendsto (fun S : Finset ℕ => ∏ n ∈ S, r n) Filter.atTop (nhds w.re) := by
    have := (Complex.continuous_re.tendsto w).comp h'
    refine this.congr (fun S => ?_)
    simp [Function.comp, ← Complex.ofReal_prod]
  have him : Filter.Tendsto (fun S : Finset ℕ => (∏ n ∈ S, (r n : ℂ)).im) Filter.atTop
      (nhds w.im) := (Complex.continuous_im.tendsto w).comp h'
  have him0 : Filter.Tendsto (fun S : Finset ℕ => (∏ n ∈ S, (r n : ℂ)).im) Filter.atTop
      (nhds 0) := by
    refine tendsto_const_nhds.congr (fun S => ?_)
    have h0 : (∏ n ∈ S, (r n : ℂ)).im = 0 := by
      rw [← Complex.ofReal_prod]
      exact Complex.ofReal_im _
    exact h0.symm
  have hw : w.im = 0 := tendsto_nhds_unique him him0
  exact ⟨w.re, Complex.ext (by simp) (by simpa using hw), hre⟩

/-- A product of real factors that are each `≥ 1` has real limit `≥ 1`. -/
theorem one_le_of_real_hasProd {r : ℕ → ℝ} {w : ℂ} (hr : ∀ n, 1 ≤ r n)
    (h : HasProd (fun n => (r n : ℂ)) w) : ∃ x : ℝ, w = x ∧ 1 ≤ x := by
  obtain ⟨x, hx, ht⟩ := real_hasProd_limit h
  refine ⟨x, hx, ge_of_tendsto' ht (fun S => ?_)⟩
  simpa using Finset.prod_le_prod₀ (s := S) (f := fun _ => (1:ℝ)) (g := r)
    (fun n _ => zero_le_one) (fun n _ => hr n)

/-- Factorwise `p n * q n ≤ (a n)^2` (all nonnegative) passes to the limits of the products. -/
theorem mul_le_sq_of_real_hasProd {p q a : ℕ → ℝ} {wp wq wa : ℂ}
    (hp : HasProd (fun n => (p n : ℂ)) wp) (hq : HasProd (fun n => (q n : ℂ)) wq)
    (ha : HasProd (fun n => (a n : ℂ)) wa)
    (hle : ∀ n, 0 ≤ p n * q n ∧ p n * q n ≤ (a n) ^ 2) :
    ∃ x y z : ℝ, wp = x ∧ wq = y ∧ wa = z ∧ x * y ≤ z ^ 2 := by
  obtain ⟨x, rfl, hx⟩ := real_hasProd_limit hp
  obtain ⟨y, rfl, hy⟩ := real_hasProd_limit hq
  obtain ⟨z, rfl, hz⟩ := real_hasProd_limit ha
  refine ⟨x, y, z, rfl, rfl, rfl, ?_⟩
  have hxy : Filter.Tendsto (fun S : Finset ℕ => (∏ n ∈ S, p n) * ∏ n ∈ S, q n)
      Filter.atTop (nhds (x * y)) := hx.mul hy
  have hzz : Filter.Tendsto (fun S : Finset ℕ => (∏ n ∈ S, a n) ^ 2) Filter.atTop
      (nhds (z ^ 2)) := hz.pow 2
  refine le_of_tendsto_of_tendsto' hxy hzz (fun S => ?_)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun n _ => (hle n).1) (fun n _ => (hle n).2)

/-- **thm:hadamard-shadow** (Toupin 2026, Theorem 3.5), conditional form: in the variable `Δ`,
    `ξ(Δ/2)/ξ(1/2) = ∏ₙ (1 + 4γₙ² − Δ(2−Δ)) / (4γₙ²)`. The factor identity is
    `1 + (Δ/2 − 1/2)²/γ² = (4γ² + (Δ−1)²)/(4γ²)`. -/
theorem hadamard_shadow_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ} (h : ShadowProductFormula xi g)
    (Δ : ℂ) :
    HasProd (fun n => (1 + 4 * ((g n : ℝ) : ℂ) ^ 2 - Δ * (2 - Δ)) / (4 * ((g n : ℝ) : ℂ) ^ 2))
      (xi (Δ / 2) / xi (1 / 2)) := by
  have hP := h.2.2 (Δ / 2)
  have hf : (fun n => (1 + 4 * ((g n : ℝ) : ℂ) ^ 2 - Δ * (2 - Δ)) / (4 * ((g n : ℝ) : ℂ) ^ 2))
      = (fun n => 1 + (Δ / 2 - 1 / 2) ^ 2 / ((g n : ℝ) : ℂ) ^ 2) := by
    funext n
    have hg : ((g n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.1 n).ne'
    field_simp
    ring
  rw [hf]
  exact hP

/-- The squared shadow coupling, as a quotient of squares of integers. -/
lemma shadowCoupling_sq_eq (k N : ℤ) :
    (shadowCoupling k N) ^ 2 = ((k + N - 2 * k * N : ℤ) : ℚ) ^ 2 / (2 * ((k + N : ℤ) : ℚ)) ^ 2 := by
  simp [shadowCoupling, div_pow, mul_pow, Nat.cast_natAbs, sq_abs]

/-- **thm:shadow-euler** (Toupin 2026, Theorem 3.6), conditional form. At `s = kN/(k+N)`,
    `ξ(s)/ξ(1/2) = ∏ₙ (1 + a_{N,k}²/γₙ²)` with `a_{N,k}` the (rational) shadow coupling.
    The algebra is `s − 1/2 = (2kN − k − N)/(2(k+N))`, whose square is `a²`. -/
theorem shadow_euler_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ} (h : ShadowProductFormula xi g)
    (k N : ℤ) (hkN : k + N ≠ 0) :
    HasProd (fun n => 1 + (((shadowCoupling k N : ℚ) : ℂ)) ^ 2 / ((g n : ℝ) : ℂ) ^ 2)
      (xi ((k * N : ℂ) / (k + N)) / xi (1 / 2)) := by
  have hP := h.2.2 ((k * N : ℂ) / (k + N))
  have hkN' : ((k : ℂ) + N) ≠ 0 := by exact_mod_cast hkN
  have hsq : (((shadowCoupling k N : ℚ) : ℂ)) ^ 2 = ((k * N : ℂ) / (k + N) - 1 / 2) ^ 2 := by
    have := shadowCoupling_sq_eq k N
    have hc : (((shadowCoupling k N ^ 2 : ℚ)) : ℂ) = ((((k + N - 2 * k * N : ℤ) : ℚ) ^ 2
        / (2 * ((k + N : ℤ) : ℚ)) ^ 2 : ℚ) : ℂ) := by rw [this]
    push_cast at hc
    rw [hc]
    field_simp
    ring
  simp only [hsq]
  exact hP

/-- **cor:su3** (Toupin 2026, Corollary 3.7), conditional form: `k = 1, N = 3`, `a = 1/4`,
    `ξ(3/4)/ξ(1/2) = ∏ₙ (1 + 1/(16 γₙ²))`. -/
theorem su3_master_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ} (h : ShadowProductFormula xi g) :
    HasProd (fun n => 1 + (1 / 4 : ℂ) ^ 2 / ((g n : ℝ) : ℂ) ^ 2) (xi (3 / 4) / xi (1 / 2)) := by
  have := shadow_euler_of_formula h 1 3 (by norm_num)
  have hc : ((shadowCoupling 1 3 : ℚ) : ℂ) = 1 / 4 := by rw [shadow_coupling_su3]; norm_num
  rw [hc] at this
  have e : ((((1 : ℤ) : ℂ) * ((3 : ℤ) : ℂ)) / (((1 : ℤ) : ℂ) + ((3 : ℤ) : ℂ))) = 3 / 4 := by
    norm_num
  rw [e] at this
  exact this

/-- **cor:critical-line** (Toupin 2026, Corollary 3.4), conditional form: on `s = 1/2 + it`
    the universal factor becomes the sine-product factor,
    `ξ(1/2+it)/ξ(1/2) = ∏ₙ (1 − t²/γₙ²)`. -/
theorem critical_line_product_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ} (h : ShadowProductFormula xi g)
    (t : ℝ) :
    HasProd (fun n => 1 - (t : ℂ) ^ 2 / ((g n : ℝ) : ℂ) ^ 2)
      (xi (1 / 2 + (t : ℂ) * Complex.I) / xi (1 / 2)) := by
  have hP := h.2.2 (1 / 2 + (t : ℂ) * Complex.I)
  simp only [shadow_factor_critical_line] at hP
  exact hP

/-- The real-argument form of the product: for real `a`, the factors are real. -/
theorem shadow_hasProd_real {xi : ℂ → ℂ} {g : ℕ → ℝ} (h : ShadowProductFormula xi g) (a : ℝ) :
    HasProd (fun n => (((1 + a ^ 2 / (g n) ^ 2 : ℝ)) : ℂ)) (xi (1 / 2 + (a : ℂ)) / xi (1 / 2)) := by
  have hP := h.2.2 (1 / 2 + (a : ℂ))
  have hf : (fun n => (((1 + a ^ 2 / (g n) ^ 2 : ℝ)) : ℂ))
      = (fun n => 1 + (1 / 2 + (a : ℂ) - 1 / 2) ^ 2 / ((g n : ℝ) : ℂ) ^ 2) := by
    funext n
    push_cast
    ring_nf
  rw [hf]
  exact hP

/-- **cor:minimum** (Toupin 2026, Corollary 3.8), conditional form: under the product formula,
    `ξ(1/2 + a)/ξ(1/2)` is a real number `≥ 1` for every real `a`. (With `ξ(1/2) > 0` this is
    `ξ(1/2) ≤ ξ(1/2 + a)`.) -/
theorem one_le_shadow_ratio_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ} (h : ShadowProductFormula xi g)
    (a : ℝ) : ∃ r : ℝ, xi (1 / 2 + (a : ℂ)) / xi (1 / 2) = r ∧ 1 ≤ r :=
  one_le_of_real_hasProd (fun n => one_le_shadow_factor a (g n)) (shadow_hasProd_real h a)

/-- **cor:geomean** (Toupin 2026, Corollary 6.3), conditional form. For real `a, b, c` with
    `a² = (b²+c²)/2` the three normalised values `x = ξ(1/2+b)/ξ(1/2)`, `y = ξ(1/2+c)/ξ(1/2)`,
    `z = ξ(1/2+a)/ξ(1/2)` are real and `x·y ≤ z²`. -/
theorem geomean_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ} (h : ShadowProductFormula xi g)
    (a b c : ℝ) (habc : a ^ 2 = (b ^ 2 + c ^ 2) / 2) :
    ∃ x y z : ℝ, xi (1 / 2 + (b : ℂ)) / xi (1 / 2) = x ∧ xi (1 / 2 + (c : ℂ)) / xi (1 / 2) = y ∧
      xi (1 / 2 + (a : ℂ)) / xi (1 / 2) = z ∧ x * y ≤ z ^ 2 := by
  refine mul_le_sq_of_real_hasProd (shadow_hasProd_real h b) (shadow_hasProd_real h c)
    (shadow_hasProd_real h a) (fun n => ⟨?_, shadow_factor_geomean (g n) b c a habc⟩)
  have h1 := one_le_shadow_factor b (g n)
  have h2 := one_le_shadow_factor c (g n)
  nlinarith


/-! ## Closing the spectral stubs (2026-12-24)

The four stubs `open_thm_logconcave`, `open_thm_spectral_moment_inversion`,
`open_cor_s2_xi_derivative` and `open_cor_li_criterion` are retired below in the
same style as the product stubs above: the finite truncations are proved
unconditionally, and the infinite statements are proved **given**
`h : ShadowProductFormula xi g` (plus, for the `ξ''` form, differentiability of
`xi` and of `deriv xi`, which the actual completed zeta function satisfies).
The hypothesis `h` is RH-strength (see `rho_one_sub_rho_eq_iff_critical`); it is
never asserted. What is proved here is the analysis that was previously parked
inside the stubs: summability of `∑ 1/γ²` from the product, termwise
differentiation of `φ(u) = ∑ log(1 + u/γ²)`, strict concavity, the Taylor
(moment-inversion) expansion, `S₂ = ξ''(1/2)/(2ξ(1/2))`, and the second Li
coefficient with an explicit `O(S₄)` remainder. -/

/-- `φ(u) = ∑' n, log(1 + u/γ_n²)`, the infinite form of `shadowLogSum`. Under
    `ShadowProductFormula` this is `log(ξ(1/2+√u)/ξ(1/2))` for `u ≥ 0`
    (`shadowLogTsum_eq_log_ratio_of_formula`). -/
noncomputable def shadowLogTsum (g : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' n, Real.log (1 + u / (g n) ^ 2)

/-- The `2m`-th spectral moment `S_{2m} = ∑' n, (1/γ_n²)^m`. -/
noncomputable def spectralMoment (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑' n, (1 / (g n) ^ 2) ^ m

/-- Finite spectral moment `S_{2m}^{(S)} = ∑_{j ∈ S} (1/γ_j²)^m`. -/
noncomputable def spectralMomentFin {ι : Type*} (S : Finset ι) (g : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ S, (1 / (g j) ^ 2) ^ m

/-- The second Li coefficient in ordinate form,
    `λ₂ = ∑' n, 4γ_n²/(γ_n² + 1/4)²` (pairing `ρ = 1/2 + iγ` with its conjugate
    in `∑_ρ (1 - (1 - 1/ρ)²)`). -/
noncomputable def liCoeffTwo (g : ℕ → ℝ) : ℝ :=
  ∑' n, 4 * (g n) ^ 2 / ((g n) ^ 2 + 1 / 4) ^ 2

/-- Finite second Li coefficient. -/
noncomputable def liCoeffTwoFin {ι : Type*} (S : Finset ι) (g : ι → ℝ) : ℝ :=
  ∑ j ∈ S, 4 * (g j) ^ 2 / ((g j) ^ 2 + 1 / 4) ^ 2

/-- Each summand of `φ` is strictly concave on `u ≥ 0`: `log` is strictly
    concave and `u ↦ 1 + u/c` is affine with positive values there. -/
lemma strictConcaveOn_log_one_add_div {c : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ (Set.Ici 0) (fun u => Real.log (1 + u / c)) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  have hx1 : (0 : ℝ) < 1 + x / c := by positivity
  have hy1 : (0 : ℝ) < 1 + y / c := by positivity
  have hne : 1 + x / c ≠ 1 + y / c := by
    intro hcon
    apply hxy
    have h2 : x / c = y / c := by linarith
    exact mul_right_cancel₀ hc.ne' ((div_eq_div_iff hc.ne' hc.ne').mp h2)
  have h := strictConcaveOn_log_Ioi.2 hx1 hy1 hne ha hb hab
  have hmid : a * (1 + x / c) + b * (1 + y / c) = 1 + (a * x + b * y) / c := by
    have hc' : c ≠ 0 := hc.ne'
    have h1 : a * (1 + x / c) + b * (1 + y / c) = (a + b) + (a * x + b * y) / c := by
      field_simp
      ring
    rw [h1, hab]
  simpa [smul_eq_mul, hmid] using h

/-- **thm:logconcave, finite form.** The truncated
    `φ_S(u) = ∑_{j ∈ S} log(1 + u/γ_j²)` is strictly concave on `u ≥ 0`
    whenever `S` is nonempty and no ordinate vanishes. Unconditional. -/
theorem shadowLogSum_strictConcaveOn {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hg : ∀ j ∈ S, g j ≠ 0) (hS : S.Nonempty) :
    StrictConcaveOn ℝ (Set.Ici 0) (shadowLogSum S g) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have step : ∀ j ∈ S,
      a * Real.log (1 + x / (g j) ^ 2) + b * Real.log (1 + y / (g j) ^ 2)
        < Real.log (1 + (a * x + b * y) / (g j) ^ 2) := by
    intro j hj
    have hne : g j ≠ 0 := hg j hj
    have h := (strictConcaveOn_log_one_add_div (c := (g j) ^ 2)
      (by positivity)).2 hx hy hxy ha hb hab
    simpa [smul_eq_mul] using h
  have hsum := Finset.sum_lt_sum_of_nonempty hS step
  unfold shadowLogSum
  simpa [smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib] using hsum

/-- The real product at `a = 1`, packaged as a `HasProd` over `ℝ`. -/
lemma hasProd_one_add_inv_sq_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) :
    ∃ x : ℝ, 1 ≤ x ∧ HasProd (fun n => 1 + 1 / (g n) ^ 2) x := by
  obtain ⟨x, _hx, ht⟩ := real_hasProd_limit (shadow_hasProd_real h 1)
  simp only [one_pow] at ht
  refine ⟨x, ?_, ht⟩
  have hle : (∏ n ∈ (∅ : Finset ℕ), (1 + 1 / (g n) ^ 2)) ≤ x := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
    filter_upwards [Filter.eventually_ge_atTop (∅ : Finset ℕ)] with T _hT
    simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.empty_subset T)
      (fun n _ => le_trans zero_le_one (one_le_shadow_factor 1 (g n)))
      (fun n _ _ => one_le_shadow_factor 1 (g n))
  simpa using hle

/-- `∑ log(1 + 1/γ_n²)` converges under the product formula: the partial sums
    are `log` of partial products, each bounded by the full product. -/
lemma summable_log_one_add_inv_sq_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) :
    Summable fun n => Real.log (1 + 1 / (g n) ^ 2) := by
  obtain ⟨x, hx1, hprod⟩ := hasProd_one_add_inv_sq_of_formula h
  have hprod_le : ∀ S : Finset ℕ, ∏ n ∈ S, (1 + 1 / (g n) ^ 2) ≤ x := by
    intro S
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hprod ?_
    filter_upwards [Filter.eventually_ge_atTop S] with T hT
    simpa using Finset.prod_le_prod_of_subset_of_one_le₀ hT
      (fun n _ => le_trans zero_le_one (one_le_shadow_factor 1 (g n)))
      (fun n _ _ => one_le_shadow_factor 1 (g n))
  refine summable_of_sum_le (c := Real.log x)
    (fun n => Real.log_nonneg (by simpa using one_le_shadow_factor 1 (g n))) (fun S => ?_)
  calc ∑ n ∈ S, Real.log (1 + 1 / (g n) ^ 2)
      = Real.log (∏ n ∈ S, (1 + 1 / (g n) ^ 2)) :=
        (Real.log_prod (fun n _ =>
          ne_of_gt (lt_of_lt_of_le one_pos (by simpa using one_le_shadow_factor 1 (g n))))).symm
    _ ≤ Real.log x :=
        Real.log_le_log
          (Finset.prod_pos (fun n _ =>
            lt_of_lt_of_le one_pos (by simpa using one_le_shadow_factor 1 (g n))))
          (hprod_le S)

/-- For `0 ≤ t ≤ 1`, `t ≤ 2 log(1 + t)`: from `log(1 + t) ≥ t/(1 + t) ≥ t/2`. -/
lemma le_two_mul_log_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ 2 * Real.log (1 + t) := by
  have h1 : Real.log (1 / (1 + t)) ≤ 1 / (1 + t) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div one_ne_zero (by positivity : (1 + t) ≠ 0), Real.log_one] at h1
  have h2 : (1 : ℝ) / (1 + t) - 1 = -(t / (1 + t)) := by field_simp; ring
  rw [h2] at h1
  have h3 : t / 2 ≤ t / (1 + t) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t)]
    nlinarith [mul_nonneg ht0 (show (0 : ℝ) ≤ 1 - t by linarith)]
  linarith

/-- **`∑ 1/γ_n²` converges under the product formula.** This is the classical
    convergence of the second spectral moment, here derived from the product
    itself rather than from zero-counting. -/
lemma summable_inv_sq_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) :
    Summable fun n => 1 / (g n) ^ 2 := by
  obtain ⟨x, _hx1, hprod⟩ := hasProd_one_add_inv_sq_of_formula h
  have htend : Filter.Tendsto (fun n => 1 / (g n) ^ 2) Filter.atTop (nhds 0) := by
    have hlogtend := (summable_log_one_add_inv_sq_of_formula h).tendsto_atTop_zero
    have hexp := (Real.continuous_exp.tendsto (0 : ℝ)).comp hlogtend
    simp only [Real.exp_zero] at hexp
    have hfac : Filter.Tendsto (fun n => 1 + 1 / (g n) ^ 2) Filter.atTop (nhds 1) := by
      refine hexp.congr (fun n => ?_)
      simp only [Function.comp_apply]
      exact Real.exp_log (by positivity)
    have h1 := hfac.sub_const 1
    simpa only [add_sub_cancel_left, sub_self] using h1
  have hev : ∀ᶠ n in Filter.atTop,
      ‖1 / (g n) ^ 2‖ ≤ 2 * Real.log (1 + 1 / (g n) ^ 2) := by
    filter_upwards [htend.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hn
    have ht0 : (0 : ℝ) ≤ 1 / (g n) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg ht0]
    exact le_two_mul_log_one_add ht0 hn
  have hlog2 := (summable_log_one_add_inv_sq_of_formula h).mul_left (2 : ℝ)
  exact hlog2.of_norm_bounded_eventually_nat hev

/-- Every spectral moment `S_{2m}`, `m ≥ 1`, converges under the product
    formula: eventually `1/γ_n² ≤ 1`, so `(1/γ_n²)^m ≤ 1/γ_n²`. -/
lemma summable_spectralMoment_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) {m : ℕ} (hm : 1 ≤ m) :
    Summable fun n => (1 / (g n) ^ 2) ^ m := by
  have htend : Filter.Tendsto (fun n => 1 / (g n) ^ 2) Filter.atTop (nhds 0) :=
    (summable_inv_sq_of_formula h).tendsto_atTop_zero
  refine (summable_inv_sq_of_formula h).of_norm_bounded_eventually_nat ?_
  filter_upwards [htend.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hn
  have ht0 : (0 : ℝ) ≤ 1 / (g n) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_of_le_one ht0 hn (by omega)

/-- The ordinates are bounded away from zero under the product formula:
    `1/γ_n² → 0` and each term is positive, so `∑`-boundedness gives a uniform
    bound `1/γ_n² ≤ C`. Packaged as: some `δ > 0` has `δ ≤ (g n)²` for all `n`,
    which is what termwise differentiation on a neighbourhood of `0` needs. -/
lemma exists_pos_le_sq_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ (g n) ^ 2 := by
  have htend : Filter.Tendsto (fun n => 1 / (g n) ^ 2) Filter.atTop (nhds 0) :=
    (summable_inv_sq_of_formula h).tendsto_atTop_zero
  obtain ⟨C, hC⟩ := htend.isBoundedUnder_le
  -- `C` bounds `1/γ_n²` eventually; enlarge to bound every term.
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  classical
  set C' := max (max C 1) (∑ n ∈ Finset.range N, 1 / (g n) ^ 2) with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_of_le_left (le_max_right C 1))
  have hbound : ∀ n, 1 / (g n) ^ 2 ≤ C' := by
    intro n
    by_cases hn : n < N
    · refine le_trans ?_ (le_max_right _ _)
      exact Finset.single_le_sum (f := fun i => 1 / (g i) ^ 2)
        (fun i _ => by positivity) (Finset.mem_range.mpr hn)
    · exact le_trans (hN n (Nat.le_of_not_lt hn))
        (le_max_of_le_left (le_max_left C 1))
  refine ⟨1 / C', div_pos one_pos hC'pos, fun n => ?_⟩
  have hne : g n ≠ 0 := (h.1 n).ne'
  have hgn : (0 : ℝ) < (g n) ^ 2 := by positivity
  rw [div_le_iff₀ hC'pos]
  have h1 : 1 / (g n) ^ 2 ≤ C' := hbound n
  rw [div_le_iff₀ hgn] at h1
  linarith [h1]

/-- `∑ log(1 + u/γ_n²)` converges for every `u ≥ 0` under the product formula,
    since `0 ≤ log(1 + u/γ_n²) ≤ u/γ_n²`. -/
lemma summable_log_shadow_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) {u : ℝ} (hu : 0 ≤ u) :
    Summable fun n => Real.log (1 + u / (g n) ^ 2) := by
  refine ((summable_inv_sq_of_formula h).mul_left u).of_norm_bounded (fun n => ?_)
  have hne : g n ≠ 0 := (h.1 n).ne'
  have hgn : (0 : ℝ) < (g n) ^ 2 := by positivity
  have hterm : (0 : ℝ) ≤ u / (g n) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [hterm]))]
  calc Real.log (1 + u / (g n) ^ 2) ≤ u / (g n) ^ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + u / (g n) ^ 2 by positivity)
        linarith
    _ = u * (1 / (g n) ^ 2) := by ring

/-- Termwise derivative of one summand of `φ`, at any `u > -γ²`. -/
lemma hasDerivAt_log_one_add_div_sq {γ u : ℝ} (hγ : γ ≠ 0) (hu : -γ ^ 2 < u) :
    HasDerivAt (fun v => Real.log (1 + v / γ ^ 2)) (1 / (γ ^ 2 + u)) u := by
  have hγ2 : (0 : ℝ) < γ ^ 2 := by positivity
  have hpos : (0 : ℝ) < 1 + u / γ ^ 2 := by
    rw [show (1 : ℝ) + u / γ ^ 2 = (γ ^ 2 + u) / γ ^ 2 by field_simp]
    exact div_pos (by linarith) hγ2
  have h1 : HasDerivAt (fun v : ℝ => 1 + v / γ ^ 2) (1 / γ ^ 2) u := by
    simpa using ((hasDerivAt_id u).div_const (γ ^ 2)).const_add 1
  refine (h1.log hpos.ne').congr_deriv ?_
  have hγ2' : γ ^ 2 ≠ 0 := hγ2.ne'
  have hden : γ ^ 2 + u ≠ 0 := by linarith [hu]
  field_simp

/-- **`φ'(u) = ∑' n, 1/(γ_n² + u)` for `u ≥ 0`, under the product formula.**
    Termwise differentiation on `Ioi (-δ/2)`, where `δ ≤ γ_n²` uniformly, with
    derivative bound `2/γ_n²`. -/
theorem hasDerivAt_shadowLogTsum_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (shadowLogTsum g) (∑' n, 1 / ((g n) ^ 2 + u)) u := by
  obtain ⟨δ, hδ, hδg⟩ := exists_pos_le_sq_of_formula h
  have hg0 : ∀ n, g n ≠ 0 := fun n => (h.1 n).ne'
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun n => 2 * (1 / (g n) ^ 2)) (t := Set.Ioi (-δ / 2))
    ((summable_inv_sq_of_formula h).mul_left 2) isOpen_Ioi isPreconnected_Ioi
    (fun n v hv => hasDerivAt_log_one_add_div_sq (hg0 n) (by
      have hv' : -δ / 2 < v := hv
      have := hδg n
      linarith))
    (fun n v hv => ?_) (show (0 : ℝ) ∈ Set.Ioi (-δ / 2) by simp only [Set.mem_Ioi]; linarith)
    (by simp) (show u ∈ Set.Ioi (-δ / 2) by simp only [Set.mem_Ioi]; linarith)
  have hv' : -δ / 2 < v := hv
  have hne : g n ≠ 0 := hg0 n
  have hgn : (0 : ℝ) < (g n) ^ 2 := by positivity
  have hden : (g n) ^ 2 / 2 ≤ (g n) ^ 2 + v := by
    have := hδg n
    linarith
  have hpos : (0 : ℝ) < (g n) ^ 2 + v := by
    have := hδg n
    linarith
  have hne : g n ≠ 0 := hg0 n
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((g n) ^ 2 + v))]
  calc 1 / ((g n) ^ 2 + v) ≤ 1 / ((g n) ^ 2 / 2) :=
        one_div_le_one_div_of_le (by positivity) hden
    _ = 2 * (1 / (g n) ^ 2) := by
        have hne : g n ≠ 0 := hg0 n
        field_simp

/-- **`φ''(u) = -∑' n, 1/(γ_n² + u)²` for `u ≥ 0`, under the product formula**,
    as the derivative of the `φ'` series. In particular `φ''(u) < 0`. -/
theorem hasDerivAt_shadowLogTsum_deriv_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun v => ∑' n, 1 / ((g n) ^ 2 + v))
      (∑' n, -(1 / ((g n) ^ 2 + u) ^ 2)) u := by
  obtain ⟨δ, hδ, hδg⟩ := exists_pos_le_sq_of_formula h
  have hg0 : ∀ n, g n ≠ 0 := fun n => (h.1 n).ne'
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun n => 4 * (1 / (g n) ^ 2) ^ 2) (t := Set.Ioi (-δ / 2))
    (g := fun n v => 1 / ((g n) ^ 2 + v))
    (g' := fun n v => -(1 / ((g n) ^ 2 + v) ^ 2))
    ((summable_spectralMoment_of_formula h (m := 2) (by norm_num)).mul_left 4)
    isOpen_Ioi isPreconnected_Ioi
    (fun n v hv => ?_) (fun n v hv => ?_)
    (show (0 : ℝ) ∈ Set.Ioi (-δ / 2) by simp only [Set.mem_Ioi]; linarith)
    (by simpa using summable_spectralMoment_of_formula h (m := 1) (by norm_num))
    (show u ∈ Set.Ioi (-δ / 2) by simp only [Set.mem_Ioi]; linarith)
  · have hv' : -δ / 2 < v := hv
    have hne : g n ≠ 0 := hg0 n
    have hgn : (0 : ℝ) < (g n) ^ 2 := by positivity
    have hpos : (0 : ℝ) < (g n) ^ 2 + v := by
      have := hδg n
      linarith
    have h1 : HasDerivAt (fun w : ℝ => (g n) ^ 2 + w) 1 v := by
      simpa using (hasDerivAt_id v).const_add ((g n) ^ 2)
    have h2 : HasDerivAt (fun w : ℝ => ((g n) ^ 2 + w)⁻¹)
        (-1 / ((g n) ^ 2 + v) ^ 2) v := h1.inv hpos.ne'
    simpa [neg_div, one_div] using h2
  · have hv' : -δ / 2 < v := hv
    have hne : g n ≠ 0 := hg0 n
    have hgn : (0 : ℝ) < (g n) ^ 2 := by positivity
    have hden : (g n) ^ 2 / 2 ≤ (g n) ^ 2 + v := by
      have := hδg n
      linarith
    have hpos : (0 : ℝ) < (g n) ^ 2 + v := by
      have := hδg n
      linarith
    have hne : g n ≠ 0 := hg0 n
    rw [Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((g n) ^ 2 + v) ^ 2)]
    calc 1 / ((g n) ^ 2 + v) ^ 2 ≤ 1 / ((g n) ^ 2 / 2) ^ 2 :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) hden 2)
      _ = 4 * (1 / (g n) ^ 2) ^ 2 := by
          have hne : g n ≠ 0 := hg0 n
          field_simp
          ring

/-- **thm:logconcave, conditional form.** Under the product formula,
    `φ(u) = ∑' n, log(1 + u/γ_n²)` is strictly concave on `u ≥ 0`. Each
    summand is strictly concave (`strictConcaveOn_log_one_add_div`) and the
    inequality survives the sum, strict already at the first ordinate. -/
theorem shadowLogTsum_strictConcaveOn_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) :
    StrictConcaveOn ℝ (Set.Ici 0) (shadowLogTsum g) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  have hmid0 : (0 : ℝ) ≤ a * x + b * y := by positivity
  have step : ∀ n,
      a * Real.log (1 + x / (g n) ^ 2) + b * Real.log (1 + y / (g n) ^ 2)
        ≤ Real.log (1 + (a * x + b * y) / (g n) ^ 2) := by
    intro n
    have hne : g n ≠ 0 := (h.1 n).ne'
    have hle := (strictConcaveOn_log_one_add_div (c := (g n) ^ 2)
      (by positivity)).concaveOn.2 hx hy ha.le hb.le hab
    simpa [smul_eq_mul] using hle
  have step0 :
      a * Real.log (1 + x / (g 0) ^ 2) + b * Real.log (1 + y / (g 0) ^ 2)
        < Real.log (1 + (a * x + b * y) / (g 0) ^ 2) := by
    have hne : g 0 ≠ 0 := (h.1 0).ne'
    have hlt := (strictConcaveOn_log_one_add_div (c := (g 0) ^ 2)
      (by positivity)).2 hx hy hxy ha hb hab
    simpa [smul_eq_mul] using hlt
  have hsumm_left : Summable fun n =>
      a * Real.log (1 + x / (g n) ^ 2) + b * Real.log (1 + y / (g n) ^ 2) :=
    ((summable_log_shadow_of_formula h hx0).mul_left a).add
      ((summable_log_shadow_of_formula h hy0).mul_left b)
  have hsumm_right : Summable fun n => Real.log (1 + (a * x + b * y) / (g n) ^ 2) :=
    summable_log_shadow_of_formula h hmid0
  have hlt := Summable.tsum_lt_tsum step step0 hsumm_left hsumm_right
  have hleft : a * shadowLogTsum g x + b * shadowLogTsum g y
      = ∑' n, (a * Real.log (1 + x / (g n) ^ 2)
          + b * Real.log (1 + y / (g n) ^ 2)) := by
    unfold shadowLogTsum
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add
      ((summable_log_shadow_of_formula h hx0).mul_left a)
      ((summable_log_shadow_of_formula h hy0).mul_left b)]
  rw [smul_eq_mul, smul_eq_mul, hleft]
  exact hlt

/-- Under the product formula, `φ(u)` is the log of the normalised value:
    for `u ≥ 0`, with `a = √u`,
    `φ(u) = log ((ξ(1/2 + a)/ξ(1/2)).re)`, the ratio being the real number
    `∏' n, (1 + u/γ_n²) ≥ 1`. This is the identification of `φ` with
    `log(ξ(1/2 + √u)/ξ(1/2))` in thm:logconcave. -/
theorem shadowLogTsum_eq_log_ratio_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) {u : ℝ} (hu : 0 ≤ u) :
    shadowLogTsum g u
      = Real.log ((xi (1 / 2 + (Real.sqrt u : ℂ)) / xi (1 / 2)).re) := by
  obtain ⟨x, hx, ht⟩ := real_hasProd_limit (shadow_hasProd_real h (Real.sqrt u))
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  rw [hsq] at ht
  have hprod : HasProd (fun n => 1 + u / (g n) ^ 2) x := ht
  have hx1 : (1 : ℝ) ≤ x := by
    have hle : (∏ n ∈ (∅ : Finset ℕ), (1 + u / (g n) ^ 2)) ≤ x := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hprod ?_
      filter_upwards [Filter.eventually_ge_atTop (∅ : Finset ℕ)] with T _hT
      simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.empty_subset T)
        (fun n _ => le_trans zero_le_one (by
          rw [← hsq]; exact one_le_shadow_factor (Real.sqrt u) (g n)))
        (fun n _ _ => by rw [← hsq]; exact one_le_shadow_factor (Real.sqrt u) (g n))
    simpa using hle
  have hexp : Real.exp (shadowLogTsum g u) = x := by
    unfold shadowLogTsum
    rw [Real.rexp_tsum_eq_tprod (fun n =>
      lt_of_lt_of_le one_pos (by
        have : (0 : ℝ) ≤ u / (g n) ^ 2 := by positivity
        linarith)) (summable_log_shadow_of_formula h hu)]
    exact hprod.tprod_eq
  have hre : (xi (1 / 2 + (Real.sqrt u : ℂ)) / xi (1 / 2)).re = x := by
    rw [hx]; simp
  rw [hre, ← hexp, Real.log_exp]



/-- One summand's Taylor expansion: for `|u| < γ²`,
    `log(1 + u/γ²) = ∑' k, (-1)^k (1/γ²)^(k+1) u^(k+1)/(k+1)`. -/
lemma hasSum_log_one_add_div_sq {γ u : ℝ} (hu : |u| < γ ^ 2) :
    HasSum (fun k : ℕ => (-1) ^ k * (1 / γ ^ 2) ^ (k + 1) * u ^ (k + 1) / (k + 1))
      (Real.log (1 + u / γ ^ 2)) := by
  have hc : (0 : ℝ) < γ ^ 2 := lt_of_le_of_lt (abs_nonneg u) hu
  have hx : |(-u / γ ^ 2)| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos hc, div_lt_one hc]
    exact hu
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hx).neg
  simp only [neg_neg] at h
  have h2 : HasSum (fun k : ℕ => (-1) ^ k * (1 / γ ^ 2) ^ (k + 1) * u ^ (k + 1) / ((k : ℝ) + 1))
      (Real.log (1 - -u / γ ^ 2)) := h.congr_fun (fun k => ?_)
  · have hval : Real.log (1 - -u / γ ^ 2) = Real.log (1 + u / γ ^ 2) := by
      congr 1
      field_simp
      ring
    rwa [hval] at h2
  · have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    rw [neg_pow]
    ring

/-- **thm:inversion, finite form.** For `|u|` below every `γ_j²`, the truncated
    `φ_S(u)` is the moment series
    `∑' k, (-1)^k S_{2(k+1)}^{(S)} u^(k+1)/(k+1)`; i.e. every finite spectral
    moment is recoverable from the Taylor coefficients of `φ_S` at `0`:
    `S_{2(k+1)}^{(S)} = (-1)^k (k+1) [u^(k+1)] φ_S`. Unconditional. -/
theorem shadowLogSum_hasSum_moments {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    {u : ℝ} (hu : ∀ j ∈ S, |u| < (g j) ^ 2) :
    HasSum (fun k : ℕ => (-1) ^ k * spectralMomentFin S g (k + 1)
        * u ^ (k + 1) / (k + 1))
      (shadowLogSum S g u) := by
  classical
  induction S using Finset.induction with
  | empty =>
      simp [shadowLogSum, spectralMomentFin]
  | @insert j S hj ih =>
      have huj : |u| < (g j) ^ 2 := hu j (Finset.mem_insert_self j S)
      have huS : ∀ i ∈ S, |u| < (g i) ^ 2 :=
        fun i hi => hu i (Finset.mem_insert_of_mem hi)
      have hsum := (hasSum_log_one_add_div_sq huj).add (ih huS)
      have h2 : HasSum (fun k : ℕ => (-1) ^ k * spectralMomentFin (insert j S) g (k + 1)
            * u ^ (k + 1) / ((k : ℝ) + 1))
          (Real.log (1 + u / (g j) ^ 2) + shadowLogSum S g u) :=
        hsum.congr_fun (fun k => ?_)
      · have hval : Real.log (1 + u / (g j) ^ 2) + shadowLogSum S g u
            = shadowLogSum (insert j S) g u := by
          simp [shadowLogSum, Finset.sum_insert hj]
        rwa [hval] at h2
      · simp only [spectralMomentFin, Finset.sum_insert hj]
        ring

/-- **thm:inversion, conditional form.** Under the product formula there is a
    neighbourhood of `0` on which
    `φ(u) = ∑' k, (-1)^k S_{2(k+1)} u^(k+1)/(k+1)`,
    with `S_{2m} = ∑' n, (1/γ_n²)^m` the full spectral moments. The double
    series is absolutely summable there (`|u|/γ_n² ≤ 1/2` uniformly, since the
    ordinates are bounded away from `0`), so the two orders of summation agree. -/
theorem shadowLogTsum_hasSum_moments_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ →
      HasSum (fun k : ℕ => (-1) ^ k * spectralMoment g (k + 1)
          * u ^ (k + 1) / (k + 1))
        (shadowLogTsum g u) := by
  obtain ⟨δ, hδ, hδg⟩ := exists_pos_le_sq_of_formula h
  refine ⟨δ / 2, by positivity, fun u hu => ?_⟩
  -- The double-series terms.
  set a : ℕ → ℕ → ℝ := fun n k =>
    (-1) ^ k * (1 / (g n) ^ 2) ^ (k + 1) * u ^ (k + 1) / (k + 1) with ha
  have hγ : ∀ n, |u| < (g n) ^ 2 := by
    intro n
    have := hδg n
    linarith [hu, abs_nonneg u]
  have hper_n : ∀ n, HasSum (a n) (Real.log (1 + u / (g n) ^ 2)) :=
    fun n => hasSum_log_one_add_div_sq (hγ n)
  have hper_k : ∀ k, HasSum (fun n => a n k)
      ((-1) ^ k * spectralMoment g (k + 1) * u ^ (k + 1) / (k + 1)) := by
    intro k
    have hsumm : Summable fun n => (1 / (g n) ^ 2) ^ (k + 1) :=
      summable_spectralMoment_of_formula h (by omega)
    have h1 := hsumm.hasSum.mul_left ((-1) ^ k * u ^ (k + 1) / (k + 1))
    have h2 : HasSum (fun n => a n k)
        ((-1) ^ k * u ^ (k + 1) / ((k : ℝ) + 1) * ∑' n, (1 / (g n) ^ 2) ^ (k + 1)) :=
      h1.congr_fun (fun n => ?_)
    · have hval : (-1) ^ k * u ^ (k + 1) / (k + 1)
          * (∑' n, (1 / (g n) ^ 2) ^ (k + 1))
          = (-1) ^ k * spectralMoment g (k + 1) * u ^ (k + 1) / (k + 1) := by
        unfold spectralMoment
        ring
      rwa [hval] at h2
    · simp only [ha]
      ring
  -- Absolute summability of the double series.
  have hsumm_uncurry : Summable (Function.uncurry a) := by
    have hbound_summ : Summable fun p : ℕ × ℕ =>
        (|u| * (1 / (g p.1) ^ 2)) * (1 / 2 : ℝ) ^ p.2 :=
      Summable.mul_of_nonneg
        ((summable_inv_sq_of_formula h).mul_left |u|)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        (fun n => by positivity) (fun k => by positivity)
    refine hbound_summ.of_norm_bounded (fun p => ?_)
    obtain ⟨n, k⟩ := p
    have hg0n : g n ≠ 0 := (h.1 n).ne'
    have hgn : (0 : ℝ) < (g n) ^ 2 := by positivity
    have hratio : |u| / (g n) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ hgn]
      have := hδg n
      linarith [hu]
    have hnorm : ‖a n k‖
        = (1 / (g n) ^ 2) * |u| * (|u| / (g n) ^ 2) ^ k / ((k : ℝ) + 1) := by
      have h1 : ‖a n k‖
          = (1 / (g n) ^ 2) ^ (k + 1) * |u| ^ (k + 1) / ((k : ℝ) + 1) := by
        simp [ha, Real.norm_eq_abs,
          abs_of_pos (show (0 : ℝ) < (k : ℝ) + 1 by positivity)]
      rw [h1]
      congr 1
      have hswap : (1 / (g n) ^ 2) * |u| = |u| / (g n) ^ 2 := by ring
      calc (1 / (g n) ^ 2) ^ (k + 1) * |u| ^ (k + 1)
          = ((1 / (g n) ^ 2) * |u|) ^ (k + 1) := by rw [mul_pow]
        _ = (|u| / (g n) ^ 2) ^ (k + 1) := by rw [hswap]
        _ = (1 / (g n) ^ 2) * |u| * (|u| / (g n) ^ 2) ^ k := by
            rw [pow_succ', ← hswap]
    show ‖a n k‖ ≤ (|u| * (1 / (g n) ^ 2)) * (1 / 2 : ℝ) ^ k
    rw [hnorm]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ k := by positivity
      linarith
    calc (1 / (g n) ^ 2) * |u| * (|u| / (g n) ^ 2) ^ k / ((k : ℝ) + 1)
        ≤ (1 / (g n) ^ 2) * |u| * (1 / 2 : ℝ) ^ k := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have hpow : (|u| / (g n) ^ 2) ^ k ≤ (1 / 2 : ℝ) ^ k :=
            pow_le_pow_left₀ (by positivity) hratio k
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ (1 / (g n) ^ 2) * |u| by positivity)
            (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity),
            mul_le_mul_of_nonneg_left hpow
              (show (0 : ℝ) ≤ (1 / (g n) ^ 2) * |u| by positivity)]
      _ = (|u| * (1 / (g n) ^ 2)) * (1 / 2 : ℝ) ^ k := by ring
  -- Sum in the two orders.
  have hsum_n : HasSum (fun n => Real.log (1 + u / (g n) ^ 2))
      (∑' p : ℕ × ℕ, Function.uncurry a p) :=
    hsumm_uncurry.hasSum.prod_fiberwise hper_n
  have hsum_k : HasSum (fun k : ℕ => (-1) ^ k * spectralMoment g (k + 1)
        * u ^ (k + 1) / (k + 1))
      (∑' p : ℕ × ℕ, Function.uncurry a p) := by
    have hswap : HasSum (fun p : ℕ × ℕ => a p.2 p.1)
        (∑' p : ℕ × ℕ, Function.uncurry a p) := by
      have h1 := hsumm_uncurry.hasSum
      rw [← (Equiv.prodComm ℕ ℕ).hasSum_iff] at h1
      exact h1
    exact hswap.prod_fiberwise hper_k
  have htsum : shadowLogTsum g u = ∑' p : ℕ × ℕ, Function.uncurry a p :=
    hsum_n.tsum_eq
  rw [htsum]
  exact hsum_k

/-- **cor:s2, finite form.** `φ_S'(0) = S₂^{(S)} = ∑_{j ∈ S} 1/γ_j²`.
    Unconditional; immediate from `hasDerivAt_shadowLogSum`. -/
theorem deriv_shadowLogSum_zero {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hg : ∀ j ∈ S, g j ≠ 0) :
    deriv (shadowLogSum S g) 0 = spectralMomentFin S g 1 := by
  rw [(hasDerivAt_shadowLogSum S g hg le_rfl).deriv]
  simp [spectralMomentFin]

/-- **cor:s2, conditional form.** Under the product formula,
    `φ'(0) = S₂ = ∑' n, 1/γ_n²`. -/
theorem deriv_shadowLogTsum_zero_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) :
    deriv (shadowLogTsum g) 0 = spectralMoment g 1 := by
  rw [(hasDerivAt_shadowLogTsum_of_formula h le_rfl).deriv]
  simp [spectralMoment]

/-- **cor:s2, the `ξ''` form.** Under the product formula, and assuming `xi`
    and `deriv xi` are differentiable (true for the completed zeta function,
    which is entire), `ξ'(1/2) = 0` and
    `S₂ = ξ''(1/2)/(2ξ(1/2))`, stated as the HasSum identity
    `∑' n, 1/γ_n² = ξ''(1/2)/(2ξ(1/2))` in `ℂ`.
    Proof: on the real line `ξ(1/2 + a) = ξ(1/2)·exp(φ(a²))`; differentiating
    twice at `a = 0` gives `ξ(1/2)·2φ'(0) = ξ(1/2)·2S₂`, and the real second
    derivative of the restriction is the complex `ξ''(1/2)`. -/
theorem s2_xi_derivative_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g)
    (hxi : Differentiable ℂ xi) (hxi' : Differentiable ℂ (deriv xi)) :
    deriv xi (1 / 2) = 0 ∧
      HasSum (fun n => ((1 / (g n) ^ 2 : ℝ) : ℂ))
        (deriv (deriv xi) (1 / 2) / (2 * xi (1 / 2))) := by
  -- `F a = exp (φ (a²))`, the real normalised value.
  set F : ℝ → ℝ := fun a => Real.exp (shadowLogTsum g (a ^ 2)) with hF
  have hψ : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt (shadowLogTsum g) (∑' n, 1 / ((g n) ^ 2 + u)) u :=
    fun u hu => hasDerivAt_shadowLogTsum_of_formula h hu
  have hFderiv : ∀ a : ℝ, HasDerivAt F
      (F a * (2 * a * (∑' n, 1 / ((g n) ^ 2 + a ^ 2)))) a := by
    intro a
    have h1 : HasDerivAt (fun v : ℝ => shadowLogTsum g (v ^ 2))
        ((∑' n, 1 / ((g n) ^ 2 + a ^ 2)) * (2 * a)) a := by
      have hcomp := (hψ (a ^ 2) (by positivity)).comp a (hasDerivAt_pow 2 a)
      refine hcomp.congr_deriv ?_
      simp
    have h2 := h1.exp
    refine h2.congr_deriv ?_
    simp [hF]
    ring
  have hderivF : deriv F = fun a => F a * (2 * a * (∑' n, 1 / ((g n) ^ 2 + a ^ 2))) :=
    funext fun a => (hFderiv a).deriv
  -- Second derivative of `F` at `0` is `2 S₂`.
  have hF0 : F 0 = 1 := by simp [hF, shadowLogTsum]
  have hψ0 : (∑' n, 1 / ((g n) ^ 2 + (0 : ℝ) ^ 2)) = spectralMoment g 1 := by
    simp [spectralMoment]
  have hψcont : HasDerivAt (fun v : ℝ => ∑' n, 1 / ((g n) ^ 2 + v))
      (∑' n, -(1 / ((g n) ^ 2 + (0 : ℝ)) ^ 2)) 0 :=
    hasDerivAt_shadowLogTsum_deriv_of_formula h le_rfl
  have hsecond : HasDerivAt (deriv F) (2 * spectralMoment g 1) 0 := by
    rw [hderivF]
    have hA : HasDerivAt F 0 0 := by
      have := hFderiv 0
      simpa using this
    have hB : HasDerivAt (fun a : ℝ => 2 * a * (∑' n, 1 / ((g n) ^ 2 + a ^ 2)))
        (2 * spectralMoment g 1) 0 := by
      have hψa : HasDerivAt (fun a : ℝ => ∑' n, 1 / ((g n) ^ 2 + a ^ 2))
          ((∑' n, -(1 / ((g n) ^ 2 + (0 : ℝ)) ^ 2)) * 0) 0 := by
        have hpow : HasDerivAt (fun v : ℝ => v ^ 2) 0 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        have hψcont' : HasDerivAt (fun v : ℝ => ∑' n, 1 / ((g n) ^ 2 + v))
            (∑' n, -(1 / ((g n) ^ 2 + (0 : ℝ)) ^ 2)) ((fun v : ℝ => v ^ 2) 0) := by
          simpa using hψcont
        exact hψcont'.comp (h := fun v : ℝ => v ^ 2) 0 hpow
      have hprod := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul hψa
      refine hprod.congr_deriv ?_
      simp [spectralMoment]
    have hprod := hA.mul hB
    refine hprod.congr_deriv ?_
    simp [hF0]
  -- The real restriction `G a = ξ(1/2 + a) = ξ(1/2) · F a`.
  set G : ℝ → ℂ := fun a => xi (1 / 2 + (a : ℂ)) with hG
  have hGeq : ∀ a : ℝ, G a = xi (1 / 2) * (F a : ℂ) := by
    intro a
    obtain ⟨x, hx, _ht⟩ := real_hasProd_limit (shadow_hasProd_real h a)
    have hexp : F a = x := by
      have hlog := shadowLogTsum_eq_log_ratio_of_formula h (u := a ^ 2) (by positivity)
      rw [Real.sqrt_sq_eq_abs] at hlog
      -- `φ(a²) = log x` where the ratio at `|a|` equals the ratio at `a`
      -- (same product factors), and `x ≥ 1`.
      have hx1 : (1 : ℝ) ≤ x := by
        obtain ⟨x', hx', hx'1⟩ := one_le_of_real_hasProd
          (fun n => one_le_shadow_factor a (g n)) (shadow_hasProd_real h a)
        have hxx : x = x' := by
          have : ((x : ℂ)) = (x' : ℂ) := by rw [← hx, ← hx']
          exact_mod_cast this
        rw [hxx]; exact hx'1
      have hre : (xi (1 / 2 + ((|a| : ℝ) : ℂ)) / xi (1 / 2)).re = x := by
        have hprod_a := shadow_hasProd_real h a
        have hprod_abs := shadow_hasProd_real h |a|
        simp only [sq_abs] at hprod_abs
        have hEq : xi (1 / 2 + ((|a| : ℝ) : ℂ)) / xi (1 / 2)
            = xi (1 / 2 + (a : ℂ)) / xi (1 / 2) :=
          hprod_abs.unique hprod_a
        rw [hEq, hx]; simp
      rw [hre] at hlog
      show Real.exp (shadowLogTsum g (a ^ 2)) = x
      rw [hlog, Real.exp_log (by linarith)]
    show xi (1 / 2 + (a : ℂ)) = xi (1 / 2) * (F a : ℂ)
    rw [hexp, ← hx, ← mul_div_assoc]
    exact (mul_div_cancel_left₀ _ h.2.1).symm
  have hderivG : deriv G = fun a => xi (1 / 2) * ((deriv F a : ℝ) : ℂ) := by
    funext a
    have h1 : HasDerivAt (fun v : ℝ => xi (1 / 2) * (F v : ℂ))
        (xi (1 / 2) * ((F a * (2 * a * (∑' n, 1 / ((g n) ^ 2 + a ^ 2))) : ℝ) : ℂ)) a :=
      ((hFderiv a).ofReal_comp).const_mul (xi (1 / 2))
    have h2 : (fun v : ℝ => xi (1 / 2) * (F v : ℂ)) = G :=
      funext fun v => (hGeq v).symm
    rw [h2] at h1
    rw [h1.deriv, congrFun hderivF a]
  have hsecondG : HasDerivAt (deriv G) (xi (1 / 2) * ((2 * spectralMoment g 1 : ℝ) : ℂ)) 0 := by
    rw [hderivG]
    exact (hsecond.ofReal_comp).const_mul (xi (1 / 2))
  -- Complex side: `deriv G a = ξ'(1/2 + a)`, second derivative `ξ''(1/2)`.
  have hderivG' : deriv G = fun a : ℝ => deriv xi (1 / 2 + (a : ℂ)) := by
    funext a
    have h1 : HasDerivAt G (deriv xi (1 / 2 + (a : ℂ))) a := by
      have hshift := ((hxi (1 / 2 + (a : ℂ))).hasDerivAt).comp (a : ℂ)
        ((hasDerivAt_id (a : ℂ)).const_add (1 / 2 : ℂ))
      simpa [hG] using hshift.comp_ofReal
    exact h1.deriv
  have hsecondG' : HasDerivAt (deriv G) (deriv (deriv xi) (1 / 2)) 0 := by
    rw [hderivG']
    have hshift := ((hxi' (1 / 2 + ((0 : ℝ) : ℂ))).hasDerivAt).comp ((0 : ℝ) : ℂ)
      ((hasDerivAt_id ((0 : ℝ) : ℂ)).const_add (1 / 2 : ℂ))
    simpa using hshift.comp_ofReal
  have hxi'_half : deriv xi (1 / 2) = 0 := by
    have h1 : deriv G 0 = xi (1 / 2) * ((deriv F 0 : ℝ) : ℂ) := by rw [hderivG]
    have h2 : deriv G 0 = deriv xi (1 / 2) := by
      rw [hderivG']; simp
    have hF'0 : deriv F 0 = 0 := by
      rw [hderivF]; simp
    rw [hF'0] at h1
    simp at h1
    rw [← h2, h1]
  refine ⟨hxi'_half, ?_⟩
  have heq : deriv (deriv xi) (1 / 2)
      = xi (1 / 2) * ((2 * spectralMoment g 1 : ℝ) : ℂ) := by
    rw [← hsecondG'.deriv, hsecondG.deriv]
  have hsumm : Summable fun n => ((1 / (g n) ^ 2 : ℝ) : ℂ) :=
    Complex.summable_ofReal.mpr (summable_inv_sq_of_formula h)
  have hval : (∑' n, ((1 / (g n) ^ 2 : ℝ) : ℂ))
      = deriv (deriv xi) (1 / 2) / (2 * xi (1 / 2)) := by
    rw [← Complex.ofReal_tsum (fun n => 1 / (g n) ^ 2)]
    have hS2 : (∑' n, 1 / (g n) ^ 2) = spectralMoment g 1 := by simp [spectralMoment]
    rw [hS2, heq]
    push_cast
    field_simp [h.2.1]
    exact (mul_div_cancel_right₀ _ h.2.1).symm
  have hsum := hsumm.hasSum
  rw [hval] at hsum
  exact hsum

/-- The Li summand identity, termwise:
    `4γ²/(γ² + 1/4)² = 4/γ² - (2γ² + 1/4)/(γ²(γ² + 1/4)²)`,
    with remainder term between `0` and `3/γ⁴`. -/
lemma li_term_eq {γ : ℝ} (hγ : γ ≠ 0) :
    4 * γ ^ 2 / (γ ^ 2 + 1 / 4) ^ 2
      = 4 * (1 / γ ^ 2) - (2 * γ ^ 2 + 1 / 4) / (γ ^ 2 * (γ ^ 2 + 1 / 4) ^ 2) := by
  field_simp
  ring

lemma li_remainder_nonneg (γ : ℝ) :
    0 ≤ (2 * γ ^ 2 + 1 / 4) / (γ ^ 2 * (γ ^ 2 + 1 / 4) ^ 2) := by positivity

lemma li_remainder_le {γ : ℝ} (hγ : γ ≠ 0) :
    (2 * γ ^ 2 + 1 / 4) / (γ ^ 2 * (γ ^ 2 + 1 / 4) ^ 2) ≤ 3 * (1 / γ ^ 2) ^ 2 := by
  have hγ2 : (0 : ℝ) < γ ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < γ ^ 2 * (γ ^ 2 + 1 / 4) ^ 2)]
  have h1 : 3 * (1 / γ ^ 2) ^ 2 * (γ ^ 2 * (γ ^ 2 + 1 / 4) ^ 2)
      = 3 * (γ ^ 2 + 1 / 4) ^ 2 / γ ^ 2 := by field_simp
  rw [h1, le_div_iff₀ hγ2]
  nlinarith [sq_nonneg (γ ^ 2), hγ2]

/-- **cor:li, finite form.** The truncated second Li coefficient is positive
    (for nonempty `S`, no vanishing ordinate) and
    `λ₂^{(S)} = 4S₂^{(S)} - R_S` with `0 ≤ R_S ≤ 3S₄^{(S)}` explicit.
    Unconditional. -/
theorem liCoeffTwoFin_pos_and_eq {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hg : ∀ j ∈ S, g j ≠ 0) (hS : S.Nonempty) :
    0 < liCoeffTwoFin S g ∧
      ∃ R : ℝ, 0 ≤ R ∧ R ≤ 3 * spectralMomentFin S g 2 ∧
        liCoeffTwoFin S g = 4 * spectralMomentFin S g 1 - R := by
  refine ⟨?_, ∑ j ∈ S, (2 * (g j) ^ 2 + 1 / 4) / ((g j) ^ 2 * ((g j) ^ 2 + 1 / 4) ^ 2),
    Finset.sum_nonneg (fun j _ => li_remainder_nonneg (g j)), ?_, ?_⟩
  · unfold liCoeffTwoFin
    refine Finset.sum_pos (fun j hj => by
      have hne : g j ≠ 0 := hg j hj
      positivity) hS
  · unfold spectralMomentFin
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => li_remainder_le (hg j hj))
  · unfold liCoeffTwoFin spectralMomentFin
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j hj => by
      rw [li_term_eq (hg j hj)]
      simp only [pow_one])

/-- **cor:li, conditional form.** Under the product formula the second Li
    coefficient `λ₂ = ∑' n, 4γ_n²/(γ_n² + 1/4)²` converges, is positive, and
    `λ₂ = 4S₂ - R` with `0 < R ≤ 3S₄` — i.e. `λ₂ = 2ξ''(1/2)/ξ(1/2) + O(S₄)`
    with the `O(S₄)` term explicit and signed, once `s2_xi_derivative_of_formula`
    is applied. This is the `λ₂` instance of Li's criterion
    (`λₙ > 0` for all `n` iff RH); the full criterion is not claimed here. -/
theorem liCoeffTwo_pos_and_eq_of_formula {xi : ℂ → ℂ} {g : ℕ → ℝ}
    (h : ShadowProductFormula xi g) :
    0 < liCoeffTwo g ∧
      ∃ R : ℝ, 0 < R ∧ R ≤ 3 * spectralMoment g 2 ∧
        liCoeffTwo g = 4 * spectralMoment g 1 - R := by
  have hg0 : ∀ n, g n ≠ 0 := fun n => (h.1 n).ne'
  have hsumm_R : Summable fun n =>
      (2 * (g n) ^ 2 + 1 / 4) / ((g n) ^ 2 * ((g n) ^ 2 + 1 / 4) ^ 2) :=
    ((summable_spectralMoment_of_formula h (m := 2) (by norm_num)).mul_left 3).of_nonneg_of_le
      (fun n => li_remainder_nonneg (g n)) (fun n => li_remainder_le (hg0 n))
  have hsumm_li : Summable fun n => 4 * (g n) ^ 2 / ((g n) ^ 2 + 1 / 4) ^ 2 := by
    have h1 : Summable fun n => 4 * (1 / (g n) ^ 2)
        - (2 * (g n) ^ 2 + 1 / 4) / ((g n) ^ 2 * ((g n) ^ 2 + 1 / 4) ^ 2) :=
      ((summable_inv_sq_of_formula h).mul_left 4).sub hsumm_R
    exact h1.congr (fun n => (li_term_eq (hg0 n)).symm)
  refine ⟨?_, ∑' n, (2 * (g n) ^ 2 + 1 / 4) / ((g n) ^ 2 * ((g n) ^ 2 + 1 / 4) ^ 2),
    ?_, ?_, ?_⟩
  · unfold liCoeffTwo
    have hlt := Summable.tsum_lt_tsum (i := 0) (f := fun _ : ℕ => (0 : ℝ))
      (fun n => by
        have hne : g n ≠ 0 := hg0 n
        positivity)
      (show (0 : ℝ) < 4 * (g 0) ^ 2 / ((g 0) ^ 2 + 1 / 4) ^ 2 by
        have hne : g 0 ≠ 0 := hg0 0
        positivity)
      summable_zero hsumm_li
    simpa only [tsum_zero] using hlt
  · have hlt := Summable.tsum_lt_tsum (i := 0) (f := fun _ : ℕ => (0 : ℝ))
      (fun n => li_remainder_nonneg (g n))
      (show (0 : ℝ) < (2 * (g 0) ^ 2 + 1 / 4)
          / ((g 0) ^ 2 * ((g 0) ^ 2 + 1 / 4) ^ 2) by
        have hne : g 0 ≠ 0 := hg0 0
        positivity)
      summable_zero hsumm_R
    simpa only [tsum_zero] using hlt
  · unfold spectralMoment
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun n => li_remainder_le (hg0 n)) hsumm_R
      ((summable_spectralMoment_of_formula h (m := 2) (by norm_num)).mul_left 3)
  · unfold liCoeffTwo spectralMoment
    have h1 : (∑' n, 4 * (g n) ^ 2 / ((g n) ^ 2 + 1 / 4) ^ 2)
        = ∑' n, (4 * (1 / (g n) ^ 2)
          - (2 * (g n) ^ 2 + 1 / 4) / ((g n) ^ 2 * ((g n) ^ 2 + 1 / 4) ^ 2)) :=
      tsum_congr (fun n => li_term_eq (hg0 n))
    rw [h1, Summable.tsum_sub ((summable_inv_sq_of_formula h).mul_left 4) hsumm_R,
      ← tsum_mul_left]
    simp only [pow_one]


/- **thm:inversion** (Toupin 2026, Theorem 6.5).
    Spectral moment inversion: every complete spectral moment
    `S_{2m} = Σ_{γ_ρ > 0} γ_ρ^{-2m}`
    is recoverable as a Taylor coefficient:
    `S_{2m} = (-1)^{m+1} · m · [a^{2m}] log(ξ(1/2+a)/ξ(1/2))`.

    This gives a new algorithm: extract ALL spectral moments (= infinite sums
    over Riemann zeros) from finitely many evaluations of ξ at rational arguments.
    The coefficient matrix is a generalized Vandermonde — non-singular for distinct
    positive coupling values.

    Gap: requires `open_thm_universal_shadow_product` + Taylor expansion.

    **Closed 2026-12-24**: the stub `open_thm_spectral_moment_inversion` is retired; the
    finite form is `shadowLogSum_hasSum_moments` and the conditional infinite form is
    `shadowLogTsum_hasSum_moments_of_formula`, above. -/

/- **cor:s2** (Toupin 2026, Corollary 6.6).
    The second spectral moment equals the second derivative of log ξ at 1/2:
    `S₂ = Σ_{γ > 0} γ^{-2} = ξ''(1/2) / (2 · ξ(1/2))`.
    Gap: requires `open_thm_spectral_moment_inversion` + functional equation ξ'(1/2) = 0.

    **Closed 2026-12-24**: the stub `open_cor_s2_xi_derivative` is retired;
    `s2_xi_derivative_of_formula` proves `ξ'(1/2) = 0` and `S₂ = ξ''(1/2)/(2ξ(1/2))`
    given the product formula and differentiability of `xi` and `deriv xi`, above.
    Note the stated `S₂` here is `∑_{γ>0} γ^{-2}`; with `φ'(0) = S₂` and
    `ξ(1/2+a)/ξ(1/2) = exp(φ(a²))`, the second derivative is `2S₂`, giving the
    formula as written. -/

/-- **prop:ratio** (Toupin 2026, Proposition 6.8), as a *proved implication*.

    `ξ(s₁)/ξ(s₂) = ∏_{γ > 0} (γ² + a₁²)/(γ² + a₂²)` where `aᵢ = |sᵢ - 1/2|`.

    The stub this replaces recorded its own gap as "follows from
    `open_thm_shadow_euler` by division (unconditional)" — i.e. the *only* missing
    ingredient was the universal shadow product itself, and the step from it to the
    ratio identity is arithmetic. That step is now proved, with the product supplied
    as an explicit hypothesis `hP` rather than assumed globally.

    This is the same move that retired twelve physics axioms in `Link6`/`DMAbundance`:
    a claim that was being parked as a vacuous `True` becomes a real theorem whose
    input is visible in its own signature. `P` is deliberately an arbitrary function —
    nothing here presumes it *is* the Hadamard product, only that `ξ` normalised at
    `1/2` agrees with it. Establishing that remains open
    (`open_thm_universal_shadow_product`).

    **Nonvanishing at `a₂` was dropped, 2026-09-02.** The signature carried
    `h₂ : ξ(1/2 + a₂) ≠ 0`, and this note claimed `P a₂ ≠ 0` was "derived, not assumed: it
    follows from `ξ(1/2 + a₂) ≠ 0`". Neither half was true. The proof cancels `ξ(1/2)` off
    both sides via `mul_div_mul_right` and never touches `P a₂` at all — Lean's `x / 0 = 0`
    makes the identity hold *including* where `ξ(1/2 + a₂) = 0`, both sides being `0`. So the
    hypothesis was never used and the theorem is strictly stronger without it. Caught by the
    compiler's unused-binder warning; the false docstring note would not have been. An unused
    hypothesis is a lie about what a theorem depends on, and the same goes for a docstring
    that explains a dependency the proof does not have. -/
theorem ratio_identity_of_universal_product
    {xi P : ℝ → ℝ} (hxi0 : xi (1/2) ≠ 0)
    (hP : ∀ a : ℝ, xi (1/2 + a) / xi (1/2) = P a)
    (a₁ a₂ : ℝ) :
    xi (1/2 + a₁) / xi (1/2 + a₂) = P a₁ / P a₂ := by
  have e₁ : xi (1/2 + a₁) = P a₁ * xi (1/2) := by rw [← hP a₁]; field_simp
  have e₂ : xi (1/2 + a₂) = P a₂ * xi (1/2) := by rw [← hP a₂]; field_simp
  rw [e₁, e₂, mul_div_mul_right _ _ hxi0]

/-- **cor:su3-master** (Toupin 2026), as a *proved implication*.

    The SU(3) case `k = 1, N = 3` is the universal product evaluated at the shadow
    coupling `a = 1/4`, which `shadow_coupling_su3` above proves is the correct
    coupling for those indices. Given the product as a hypothesis, the corollary is
    a single evaluation — which is exactly what the stub it replaces said its gap
    was ("same as `open_thm_shadow_euler`"). -/
theorem su3_master_of_universal_product
    {xi P : ℝ → ℝ} (hP : ∀ a : ℝ, xi (1/2 + a) / xi (1/2) = P a) :
    xi (1/2 + 1/4) / xi (1/2) = P (1/4) :=
  hP (1/4)

/- **cor:li** (Toupin 2026, Corollary 6.9).
    Li's criterion via ξ-derivatives: under RH, the second Li coefficient is
    `λ₂ = Σ_{γ > 0} 4γ² / (γ² + 1/4)² = 2·ξ''(1/2)/ξ(1/2) + O(S₄)`.
    Li's criterion (RH ↔ λₙ > 0 for all n ≥ 1) becomes an explicit family
    of positivity conditions on ξ-derivatives at s = 1/2.
    Gap: requires `open_cor_s2_xi_derivative` + `open_thm_spectral_moment_inversion`.

    **Closed 2026-12-24**: the stub `open_cor_li_criterion` is retired;
    `liCoeffTwo_pos_and_eq_of_formula` proves `λ₂ > 0` and `λ₂ = 4S₂ - R` with
    `0 < R ≤ 3S₄` given the product formula (so `λ₂ = 2ξ''(1/2)/ξ(1/2) - R` by
    `s2_xi_derivative_of_formula`), and `liCoeffTwoFin_pos_and_eq` is the
    unconditional finite form, above. The full Li criterion for all `n` is a
    known theorem whose formalization is not claimed here. -/

-- ============================================================
-- §5  MAIN THEOREM ASSEMBLY
-- ============================================================

/- **Summary**: The Shadow Euler Identity sits at the intersection of the
    Hadamard product theory of ξ and the Shadow framework's physically
    distinguished evaluation points kN/(k+N).

    Algebraic part (proved clean, zero sorries):
    - `lem_perfect_square`: (k+N-2kN)² = (k+N)² - 4kN(k+N-kN)
    - `shadow_coupling_su3`: a_{3,1} = 1/4
    - `coupling_numerator_nonzero`: a_{N,k} ≠ 0 for k≥1, N≥2

    Product part (2026-10-08): the universal product is the `Prop` `ShadowProductFormula`; the
    Δ-form, main identity, SU(3) case, critical-line form, minimum and geometric-mean inequality
    are proved *given* it (`*_of_formula`).

    Spectral part (2026-12-24): log-concavity, moment inversion, `S₂ = ξ''(1/2)/(2ξ(1/2))`
    and the second Li coefficient are proved in finite form unconditionally and in infinite
    form given the same product formula. No `open_…` stubs remain in this file; the
    unconditional statements remain exactly as strong as the product formula hypothesis. -/
-- Stub `open_shadow_euler_summary` retired 2026-10-08. A summary stub asserted nothing; the module docstring and the declarations above carry the content.

end GppShadowEuler

-- ============================================================
-- VERIFICATION CHECKS
-- ============================================================
#check @GppShadowEuler.lem_perfect_square
#check @GppShadowEuler.shadow_coupling_su3
#check @GppShadowEuler.coupling_numerator_nonzero
#check @GppShadowEuler.shadow_euler_of_formula
#check @GppShadowEuler.su3_master_of_formula
#check @GppShadowEuler.shadowLogTsum_strictConcaveOn_of_formula
#check @GppShadowEuler.shadowLogTsum_hasSum_moments_of_formula
#check @GppShadowEuler.s2_xi_derivative_of_formula
#check @GppShadowEuler.liCoeffTwo_pos_and_eq_of_formula
#print axioms GppShadowEuler.shadowLogSum_strictConcaveOn
#print axioms GppShadowEuler.shadowLogTsum_strictConcaveOn_of_formula
#print axioms GppShadowEuler.shadowLogSum_hasSum_moments
#print axioms GppShadowEuler.shadowLogTsum_hasSum_moments_of_formula
#print axioms GppShadowEuler.s2_xi_derivative_of_formula
#print axioms GppShadowEuler.liCoeffTwoFin_pos_and_eq
#print axioms GppShadowEuler.liCoeffTwo_pos_and_eq_of_formula
