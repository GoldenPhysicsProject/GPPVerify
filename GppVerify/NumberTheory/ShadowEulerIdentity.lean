import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-- Toolchain port helper: nonnegative factorwise product monotonicity
(the ring form of `Finset.prod_le_prod` is not visible under the module system). -/
theorem prodLeProdNonneg_aux {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
      simp only [Finset.prod_cons, Finset.forall_mem_cons] at h0 h1 ⊢
      gcongr
      · exact Finset.prod_nonneg h0.2
      · exact h0.1.trans h1.1
      · exact h1.1
      · exact ih h0.2 h1.2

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

9. **`open_thm_logconcave`** (thm:logconcave) — AXIOM: log-concavity.

10. **`open_thm_spectral_moment_inversion`** (thm:inversion) — AXIOM: spectral moments from ξ.

11. **`open_cor_li_criterion`** (cor:li) — AXIOM: Li's criterion via ξ-derivatives.

12. **`open_prop_ratio_identity`** (prop:ratio) — AXIOM: ratio product identities.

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
  have h := prodLeProdNonneg_aux (s := S) (f := fun _ : ι => (1 : ℝ))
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

/-- **thm:logconcave** (Toupin 2026, Theorem 6.1).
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
    omitting RH pointed a future session at the easier of the two and hid the real one. -/
theorem open_thm_logconcave : True := trivial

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
    refine prodLeProdNonneg_aux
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
  simpa using prodLeProdNonneg_aux (s := S) (f := fun _ => (1:ℝ)) (g := r)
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
  exact prodLeProdNonneg_aux (fun n _ => (hle n).1) (fun n _ => (hle n).2)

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


/-- **thm:inversion** (Toupin 2026, Theorem 6.5).
    Spectral moment inversion: every complete spectral moment
    `S_{2m} = Σ_{γ_ρ > 0} γ_ρ^{-2m}`
    is recoverable as a Taylor coefficient:
    `S_{2m} = (-1)^{m+1} · m · [a^{2m}] log(ξ(1/2+a)/ξ(1/2))`.

    This gives a new algorithm: extract ALL spectral moments (= infinite sums
    over Riemann zeros) from finitely many evaluations of ξ at rational arguments.
    The coefficient matrix is a generalized Vandermonde — non-singular for distinct
    positive coupling values.

    Gap: requires `open_thm_universal_shadow_product` + Taylor expansion. -/
theorem open_thm_spectral_moment_inversion : True := trivial

/-- **cor:s2** (Toupin 2026, Corollary 6.6).
    The second spectral moment equals the second derivative of log ξ at 1/2:
    `S₂ = Σ_{γ > 0} γ^{-2} = ξ''(1/2) / (2 · ξ(1/2))`.
    Gap: requires `open_thm_spectral_moment_inversion` + functional equation ξ'(1/2) = 0. -/
theorem open_cor_s2_xi_derivative : True := trivial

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

/-- **cor:li** (Toupin 2026, Corollary 6.9).
    Li's criterion via ξ-derivatives: under RH, the second Li coefficient is
    `λ₂ = Σ_{γ > 0} 4γ² / (γ² + 1/4)² = 2·ξ''(1/2)/ξ(1/2) + O(S₄)`.
    Li's criterion (RH ↔ λₙ > 0 for all n ≥ 1) becomes an explicit family
    of positivity conditions on ξ-derivatives at s = 1/2.
    Gap: requires `open_cor_s2_xi_derivative` + `open_thm_spectral_moment_inversion`. -/
theorem open_cor_li_criterion : True := trivial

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
    are proved *given* it (`*_of_formula`). Still open stubs: `open_thm_logconcave`,
    `open_thm_spectral_moment_inversion`, `open_cor_s2_xi_derivative`, `open_cor_li_criterion`. -/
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
#check @GppShadowEuler.open_cor_li_criterion
