# GppVerify/Upstream

The staging area for Mathlib contribution: files written Mathlib-only,
in Mathlib's naming and header conventions, proved here and intended for
`leanprover-community/mathlib4`. Thirty-five files. Status
is recorded per file; at the time of writing one pull request is open
and the rest are staged, none merged yet.

## The entire-function cluster

Hadamard theory Mathlib does not have: the order of growth of an entire
function and its consequences.

- `OrderOfGrowth.lean`: order of growth of an entire function.
- `ZeroCounting.lean`: the zero-counting bound for finite order.
- `ZeroSummability.lean`: the zeros are summable beyond the order.
- `DyadicSummability.lean`: summability from a polynomial counting bound.
- `WeierstrassFactor.lean`: the elementary factors.
- `WeierstrassProduct.lean`: the product theorem.

## The adele files

From the Tate layer ([`../../docs/TATE-GUIDE.md`](../../docs/TATE-GUIDE.md)),
written against Mathlib's own adele API:

- `RatAdeleRingEquiv.lean`: Mathlib's `AdeleRing ℤ ℚ` is `ℝ × 𝔸_f`, as a
  ring equivalence and a homeomorphism, with the diagonal law.
- `RatFiniteAdeleRingHaar.lean`: Haar measure on the finite adeles of ℚ,
  with `vol(∏_p ℤ_p) = 1` under the normalization.
- `RatFiniteAdeleRingApprox.lean`: strong approximation for the finite
  adeles of ℚ, upstream-style.
- `RatFiniteAdeleRingLattice.lean`: the lattices `N·∏ℤ_v` and their Haar
  volumes.
- `RatFiniteAdeleRingNhds.lean`: the lattices `N·∏ℤ_v` are a neighbourhood
  basis of `0`.
- `RatFiniteAdeleRingSchwartzBruhat.lean`: locally constant, compactly
  supported functions are uniformly locally constant and finite combinations
  of coset indicators.

Staging constraint for the three files that use `Rat.HeightOneSpectrum.primesEquiv`
(`Haar`, `Approx`, `Nhds`): avoid simp-family tactics (`simp`, `simpa`, `norm_cast`,
`push_cast`, `exact_mod_cast`) on goals containing `primesEquiv v`. Such a call makes Lean
realize the generated congruence lemma `primesEquiv.congr_simp`, whose statement is
literally `primesEquiv = primesEquiv` because every argument is instance-implicit. It is
then stored in whichever GppVerify module first needs it, and the native stub audit
(`scripts/check_native_stubs.lean`) correctly rejects it as an `a = a` theorem. Direct
lemma applications (`Nat.one_lt_cast.mpr`, `Rat.cast_le`, explicit `rw`) avoid it, and
they are equally acceptable upstream.

## Linear algebra

- `QuadraticFormLDL.lean`: a quadratic form is bounded below by `δ Σ x_i²` whenever
  `M = δ I + L D Lᵀ` entrywise with `D ≥ 0`, with a rational version
  (`Matrix.le_quadForm_of_ldl_rat`). This is the positive-definiteness step of a computer-assisted
  lower bound: the identity is checked by evaluation, the implication is proved once.
  **Status: staged.**

- `TwoVectorProjection.lean`: the orthogonal projection onto the span of
  two vectors, evaluated by Cramer's rule for the Gram matrix, and the
  squared distance formula. **Status: open as
  [mathlib4 PR #45825](https://github.com/leanprover-community/mathlib4/pull/45825)**,
  in adapted form at `Mathlib/Analysis/InnerProductSpace/Projection/SpanPair.lean`.

## Real analysis

- `DigammaVerticalBounds.lean`: two-sided bounds for `Re ψ(a + b i)`, `a > 0`:
  monotone in `b ≥ 0` (`Complex.monotoneOn_re_digamma`), the truncated Gauss series as a lower
  bound (`Complex.re_digamma_ge_sum`), asymptotic two-sided bounds, and a shifted enclosure
  (`Complex.re_digamma_mem_Icc`) of width `3/(4(a+M)²)`, i.e. `7.5·10⁻⁷` at `a = 1/4`,
  `M = 1000`, uniformly in `b`. **Status: staged.**

- `LogSubLogBound.lean`: the sharp bound `2 (x - y) / (x + y) ≤ log x - log y`
  for `0 < y < x`, the first term of `Real.hasSum_log_one_add_inv`. Used by
  `RiemannHypothesis/DigammaVerticalFloor.lean`. **Status: staged.**
- `LogArctanBounds.lean`: two-sided rational enclosures of `log x` (`1 ≤ x`, via
  `u = (x-1)/(x+1)`: partial sums below, partial sum plus geometric tail above) and of
  `arctan x` (`0 ≤ x < 1`, alternating partial sums), written so `norm_num
  [Finset.sum_range_succ]` certifies ten-digit facts such as `log 2`, `log 3` and
  `arctan (1/2)` in seconds. The rational-arithmetic base for certificates. **Status: staged.**

- `DigammaGaussSeries.lean`: Gauss's series for the digamma function and a lower bound on
  vertical lines. `Complex.hasSum_digamma` / `Complex.digamma_eq_tsum`:
  `ψ(s) = -γ - 1/s + Σ_{n ≥ 0} (1/(n+1) - 1/(n+1+s))` for `s ∉ {0, -1, -2, …}` (Mathlib's
  `Analysis/SpecialFunctions/Gamma/Digamma.lean` lists this under `TODO`).
  `Real.tendsto_log_add_sub_sum_inv`: Gauss's limit on the positive reals, from the convexity of
  `log ∘ Γ`. `Complex.log_sub_le_re_digamma`: `log b - (a + 1/4)/b² ≤ Re ψ(a + b i)` for
  `0 ≤ a`, `1/2 ≤ b`. Self-contained, imports Mathlib and `LogSubLogBound.lean` only. It is a
  Mathlib-ready copy of `RiemannHypothesis/DigammaSeries.lean`, `DigammaGaussLimit.lean`,
  `DigammaGaussSeries.lean` and `DigammaVerticalFloor.lean`, which stay in place because other
  modules import them. **Status: staged.**

- `BoseIntegral.lean`:
  - `Real.hasDerivAt_log_one_sub_exp_neg`;
  - the improper integral `Real.integral_Ioi_one_div_exp_sub_one`:
    `∫_{(a,∞)} 1/(e^x - 1) = -log(1 - e^{-a})`, with integrability;
  - `Real.quintic_le_exp_of_nonneg` (Taylor lower bound);
  - the truncated Bernoulli bound `Real.div_exp_sub_one_le`: `x/(e^x-1) ≤ 1 - x/2 + x²/12`,
    and `Real.div_exp_sub_one_le_one`;
  - `Real.integrableOn_Ioc_div_exp_sub_one`.
  **Status: staged.**
- `TriangleFunction.lean`: the Fejér triangle `max (a - |x|) 0`. It is continuous, vanishes for
  `a ≤ |x|`, and has `Real.integral_max_sub_abs : ∫ max (a - |x|) 0 = a²`. Candidate home:
  `Mathlib/MeasureTheory/Integral/...` next to `integral_comp_abs`. **Status: staged.**
- `LogPiBounds.lean`: `Real.log_pi_gt_d2 : 1.14 < log π` and `Real.log_pi_lt_d2 : log π < 1.15`.
  These are companions to `Real.log_two_gt_d9` and `Real.log_three_gt_d9` in
  `Mathlib/Analysis/Complex/ExponentialBounds.lean`. **Status: staged.**

## Positive-definite functions (towards Bochner)

- `PositiveDefiniteFunction.lean`: positive-definite functions `ℝ → ℂ`
  (`Complex.IsPositiveDefinite`, stated with `ComplexOrder`, as Mathlib does for positive
  semidefinite complex matrices): `0 ≤ φ 0`, `φ (-x) = conj (φ x)`, `‖φ x‖ ≤ φ 0`; closure
  under sums, nonnegative scaling, conjugation and dilation; characteristic functions of finite
  measures are positive definite, hence so is `exp (-t²/2)`; and integral positivity
  `0 ≤ ∫∫ conj (g x) g y φ (x - y)` for continuous `φ` and continuous `g` on an interval or
  with compact support. Steps 1–2 of the Bochner route in
  `GPP-bridge/work/claude-code/KREIN-BOCHNER-SCOPE-2026-11-14.md`. **Status: staged.**
- `Bochner.lean`: **Bochner's theorem on `ℝ`.** A continuous positive-definite `φ : ℝ → ℂ` is
  the characteristic function of a unique finite measure
  (`Complex.IsPositiveDefinite.exists_measure_charFun_eq`,
  `existsUnique_measure_charFun_eq`). Along the way: integral positivity for continuous
  integrable `g`, nonnegativity of the Gaussian-damped Fourier transform of `φ`, and
  `Real.integrable_fourier_of_nonneg` (a nonnegative Fourier transform of an integrable function
  continuous at `0` is integrable, by Gaussian duality and monotone convergence). The limit uses
  Mathlib's Lévy continuity theorem and Prokhorov compactness. **Status: staged.**

## Operator theory

- `StoneTheorem.lean`: **Stone's theorem**, generator direction. A strongly continuous
  one-parameter group of isometries of a complex Hilbert space
  (`StronglyContinuousUnitaryGroup E`) has a self-adjoint generator, a `LinearPMap` with domain the
  vectors whose orbit is differentiable at `0` (`isSelfAdjoint_generator`, packaged as `stone`),
  built on Mathlib's `LinearPMap.adjoint`. The proof shows the domain is dense (averages
  `ε⁻¹ ∫₀^ε U s z ds`), the generator symmetric (differentiating `⟪U t x, U t y⟫`), and `A ± i`
  surjective (the resolvent `∫₀^∞ e^{-t} U t z dt`, and the reflected group for `A - i`). The
  converse direction (every self-adjoint operator generates a group) needs the spectral theorem.
  Mathlib-only imports. **Status: staged.**

## Elliptic curves

- `WeierstrassAffinePointCount.lean`: `WeierstrassCurve.Affine.numAffinePoints`, the number of
  affine points as a `Nat.card`. `numAffinePoints_eq_card_filter` gives it as an explicit
  `Finset.filter` card over a finite ring, so small cases close by `decide`. Candidate home:
  `Mathlib/AlgebraicGeometry/EllipticCurve/Affine/`, as a first step toward `#E(𝔽_q)` and `a_p`.
  **Status: staged.**

Back to the [library README](../../README.md).
