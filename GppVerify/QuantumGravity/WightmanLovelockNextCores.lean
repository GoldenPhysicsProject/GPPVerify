import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# Next cores: Lovelock / Einstein-from-shadow, Wightman–OS, CPT / spin–statistics

Google third-batch Tier 3 verification lane (2026-12-25), off main `b8ab94b9`.
On main, `open_lovelock_theorem`, `open_einstein_uniqueness_from_shadow`,
`open_wightman_w1`–`w6`, `open_os_reconstruction`, `open_cpt_theorem` and
`open_spin_statistics` are all `True` stubs.  The unmerged foundations branch
`11621c4a` (`turbo/stub-campaign-foundations-1224`) replaces them with precise
`Prop` definitions and first proved cores (Lovelock coefficient uniqueness,
alternating-5 vanishing in dim 4, W2–W6 consequences, reflection-positivity
diagonal, CPT vacuum conjugation, spin–statistics parity conclusions).
This module is self-contained (it does not import that branch) and proves
the *next* layer, at exact scope only.  Lovelock's theorem is the named target beyond these cores,
Einstein uniqueness from shadow symmetry, that any theory satisfies
W1–W6, OS reconstruction, Jost's CPT theorem, or spin–statistics.

Proved here:
* `alternating_succ_eq_zero`: an alternating `(n+1)`-index array on `Fin n`
  vanishes for every `n` (foundations: the `n = 4` case only).  This is the
  combinatorial reason higher Lovelock tensors are absent in dim 4.
* `shadow_fixed_iff`: `2 - Δ = Δ ↔ Δ = 1`, the unique shadow fixed point.
* `lovelock_three_dependent`: any three tensors of Lovelock form
  `a • G + b • g` (same `G, g`) are linearly dependent — the solution space
  of Lovelock's conclusion has dimension at most two.
* `einstein_trace_determines_lambda`: in `A = G + b • gId`, the trace of `A`
  determines `b`, hence `A` (the cosmological-constant coefficient is fixed
  by one scalar once the Einstein coefficient is normalised to `1`).
* `forwardCone_add`: the closed forward light cone is closed under addition
  (sum of two W3-spectral momenta is spectral).  Foundations proved only
  nonnegative scaling and `0 ∈ ForwardCone`.
* `gns_null_orthogonal` + `gns_quotient_well_defined`: the GNS step from
  reflection positivity — for a positive-semidefinite sesquilinear form `B`
  (the form `B f g = S₂ (reflect f) g` OS reconstruction starts from), a
  null vector `B f f = 0` is orthogonal to everything, so `B` descends to
  the quotient by null vectors.  Quotient + completion is the remaining
  machinery; this is the algebraic heart.
* `w6_bound_always_satisfiable`: a W6-style bound with an unconstrained
  seminorm parameter is vacuous (choose the seminorm to be `‖Φ f Ω‖`).
  W6 only has content when the seminorm family is fixed in advance
  (e.g. Schwartz seminorms).
* `wrong_statistics_vanishes`: a field that both commutes (W4 locality) and
  anticommutes at spacelike separation has vanishing product there.  Hence
  the foundations `SpinStatisticsStatement` for odd twice-spin, bundled with
  bosonic W4, forces `Φ f ∘ Φ g = 0` at spacelike separation rather than
  fermionic locality — the fermionic theory must replace W4, as that
  module's docstring notes.
* `cpt_fixed_expectation_real`: a CPT-fixed test function has real vacuum
  expectation.  `cpt_obstruction_of_vacuum_kernel`: if `Φ f Ω = 0` but
  `Φ (cpt f) Ω ≠ 0`, no CPT operator exists — so a CPT statement quantified
  over an arbitrary transform `cpt` is false as stated; Jost's theorem needs
  `cpt` to be spacetime inversion plus analyticity.
-/

open scoped InnerProductSpace

namespace GppLaneB1225

/-! ## Lovelock / Einstein-from-shadow cores -/

/-- An alternating `(n+1)`-index array on `Fin n` vanishes identically,
    for every `n`: any `n+1` indices drawn from `Fin n` collide, and the
    swap of the colliding positions leaves the tuple unchanged while
    negating the value.  At `n = 4` this kills the Gauss–Bonnet and higher
    Lovelock tensors in four dimensions. -/
theorem alternating_succ_eq_zero {n : ℕ} (T : (Fin (n + 1) → Fin n) → ℝ)
    (halt : ∀ (f : Fin (n + 1) → Fin n) (i j : Fin (n + 1)), i ≠ j →
      T (Function.update (Function.update f i (f j)) j (f i)) = -T f)
    (f : Fin (n + 1) → Fin n) : T f = 0 := by
  obtain ⟨i, j, hij, hcoll⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hswap : Function.update (Function.update f i (f j)) j (f i) = f := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [Function.update_self, hcoll]
    · by_cases hki : k = i
      · subst hki
        simp [Function.update_of_ne hij, Function.update_self, hcoll]
      · simp [Function.update_of_ne hk, Function.update_of_ne hki]
  have h := halt f i j hij
  rw [hswap] at h
  linarith

/-- The shadow involution `Δ ↦ 2 - Δ` (boundary dimension `d = 2`) has the
    unique fixed point `Δ = 1`: self-shadow data sits at `Δ = 1`, the
    graviton at `Δ = 2` shadows to `Δ = 0`. -/
theorem shadow_fixed_iff (Δ : ℝ) : 2 - Δ = Δ ↔ Δ = 1 := by
  constructor <;> intro h <;> linarith

/-- A `(0,2)`-tensor array in four dimensions. -/
abbrev Tensor4 : Type := Fin 4 → Fin 4 → ℝ

/-- Helper: a combination of Lovelock-form tensors whose `G`- and
    `g`-coefficients both cancel is zero. -/
theorem lovelock_combination_eq_zero {G g : Tensor4}
    {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℝ}
    (hG : c₁ * a₁ + c₂ * a₂ + c₃ * a₃ = 0)
    (hg : c₁ * b₁ + c₂ * b₂ + c₃ * b₃ = 0) :
    c₁ • (a₁ • G + b₁ • g) + c₂ • (a₂ • G + b₂ • g)
      + c₃ • (a₃ • G + b₃ • g) = 0 := by
  funext i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  linear_combination (G i j) * hG + (g i j) * hg

/-- **The Lovelock solution space has dimension at most two.**  Any three
    tensors of Lovelock conclusion form `aᵢ • G + bᵢ • g` for the same
    Einstein tensor `G` and metric `g` are linearly dependent.  Together
    with coefficient uniqueness (foundations branch), this pins the
    conclusion space to exactly `span {G, g}` when `G, g` are independent. -/
theorem lovelock_three_dependent {G g A₁ A₂ A₃ : Tensor4}
    {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (h₁ : A₁ = a₁ • G + b₁ • g) (h₂ : A₂ = a₂ • G + b₂ • g)
    (h₃ : A₃ = a₃ • G + b₃ • g) :
    ∃ c₁ c₂ c₃ : ℝ, (c₁, c₂, c₃) ≠ (0, 0, 0) ∧
      c₁ • A₁ + c₂ • A₂ + c₃ • A₃ = 0 := by
  -- Cross-product coefficients of the three coefficient vectors in `ℝ²`.
  set c₁ := a₂ * b₃ - a₃ * b₂ with hc₁
  set c₂ := a₃ * b₁ - a₁ * b₃ with hc₂
  set c₃ := a₁ * b₂ - a₂ * b₁ with hc₃
  by_cases hne : (c₁, c₂, c₃) ≠ (0, 0, 0)
  · refine ⟨c₁, c₂, c₃, hne, ?_⟩
    rw [h₁, h₂, h₃]
    apply lovelock_combination_eq_zero <;> simp [hc₁, hc₂, hc₃] <;> ring
  · -- All `2 × 2` minors vanish: the coefficient vectors are pairwise
    -- proportional, and a dependence already lives on `A₁, A₂`.
    have heq : (c₁, c₂, c₃) = (0, 0, 0) := not_not.mp hne
    have hc₁0 : c₁ = 0 := congrArg Prod.fst heq
    have hc₂0 : c₂ = 0 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) heq
    have hc₃0 : c₃ = 0 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) heq
    by_cases ha₁ : a₁ = 0
    · by_cases hb₁ : b₁ = 0
      · refine ⟨1, 0, 0, by norm_num, ?_⟩
        rw [h₁, ha₁, hb₁]
        simp
      · refine ⟨b₂, -b₁, 0, by
          simp [Prod.ext_iff, hb₁], ?_⟩
        rw [h₁, h₂, h₃]
        apply lovelock_combination_eq_zero
        · -- `c₃ = a₁ * b₂ - a₂ * b₁ = -a₂ * b₁ = 0` since `a₁ = 0`.
          have hminor : a₂ * b₁ = 0 := by
            have h := hc₃0
            rw [hc₃, ha₁] at h
            linarith [h]
          have hswap : b₁ * a₂ = 0 := by
            rw [mul_comm]; exact hminor
          rw [ha₁]
          simp only [mul_zero, zero_mul, add_zero]
          linarith [hswap]
        · ring
    · refine ⟨a₂, -a₁, 0, by
        simp [Prod.ext_iff, ha₁], ?_⟩
      rw [h₁, h₂, h₃]
      apply lovelock_combination_eq_zero
      · ring
      · simp
        have h := hc₃0
        rw [hc₃] at h
        linarith [h]

/-- Trace of a `(0,2)`-tensor array (identity contraction). -/
def trace4 (A : Tensor4) : ℝ := ∑ i, A i i

/-- The identity tensor array. -/
def gId : Tensor4 := fun i j => if i = j then 1 else 0

theorem trace4_gId : trace4 gId = 4 := by
  simp [trace4, gId]

theorem trace4_add (A B : Tensor4) : trace4 (A + B) = trace4 A + trace4 B := by
  simp [trace4, Finset.sum_add_distrib]

theorem trace4_smul (c : ℝ) (A : Tensor4) : trace4 (c • A) = c * trace4 A := by
  simp [trace4, Finset.mul_sum]

/-- **Normalised Einstein form: the trace determines `Λ`.**  If
    `A = G + b • gId` and `A' = G + b' • gId` (Einstein coefficient
    normalised to `1`, as the shadow/two-derivative condition is meant to
    force) and `trace A = trace A'`, then `b = b'` and `A = A'`.  So
    Einstein-from-shadow uniqueness, conditional on the Lovelock form and
    the normalisation, needs exactly one further scalar. -/
theorem einstein_trace_determines_lambda {G A A' : Tensor4} {b b' : ℝ}
    (hA : A = G + b • gId) (hA' : A' = G + b' • gId)
    (htr : trace4 A = trace4 A') : b = b' ∧ A = A' := by
  have h1 : trace4 A = trace4 G + 4 * b := by
    rw [hA, trace4_add, trace4_smul, trace4_gId]; ring
  have h2 : trace4 A' = trace4 G + 4 * b' := by
    rw [hA', trace4_add, trace4_smul, trace4_gId]; ring
  have hb : b = b' := by linarith [htr, h1, h2]
  exact ⟨hb, by rw [hA, hA', hb]⟩

/-! ## Wightman W3 spectrum cone and W6 -/

/-- Minkowski inner product on `Fin 4 → ℝ`, signature `(+,-,-,-)`. -/
def minkowski (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

/-- The closed forward light cone: the W3 spectrum condition is
    containment of the joint spectrum in this cone. -/
def ForwardCone : Set (Fin 4 → ℝ) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ minkowski p p}

/-- **The forward cone is closed under addition**: the sum of two
    W3-spectral momenta is spectral.  This is the reverse triangle
    inequality for causal vectors, via spatial Cauchy–Schwarz
    (Lagrange's identity) in the proof. -/
theorem forwardCone_add {p q : Fin 4 → ℝ}
    (hp : p ∈ ForwardCone) (hq : q ∈ ForwardCone) :
    p + q ∈ ForwardCone := by
  obtain ⟨hp0, hpη⟩ := hp
  obtain ⟨hq0, hqη⟩ := hq
  constructor
  · simp only [Pi.add_apply]
    linarith
  · -- Spatial Cauchy–Schwarz, as a sum of squares (Lagrange identity).
    have hcs : (p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2
        ≤ (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
      nlinarith [sq_nonneg (p 1 * q 2 - p 2 * q 1),
        sq_nonneg (p 1 * q 3 - p 3 * q 1),
        sq_nonneg (p 2 * q 3 - p 3 * q 2)]
    have hp_spatial : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ p 0 ^ 2 := by
      simp only [minkowski] at hpη
      nlinarith [hpη]
    have hq_spatial : q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≤ q 0 ^ 2 := by
      simp only [minkowski] at hqη
      nlinarith [hqη]
    have hdot_sq : (p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2 ≤ (p 0 * q 0) ^ 2 := by
      have hnonneg : 0 ≤ q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by positivity
      calc (p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2
          ≤ (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := hcs
        _ ≤ p 0 ^ 2 * q 0 ^ 2 :=
            mul_le_mul hp_spatial hq_spatial hnonneg (sq_nonneg (p 0))
        _ = (p 0 * q 0) ^ 2 := by ring
    have hdot : p 1 * q 1 + p 2 * q 2 + p 3 * q 3 ≤ p 0 * q 0 := by
      have habs := abs_le_of_sq_le_sq hdot_sq (mul_nonneg hp0 hq0)
      exact le_trans (le_abs_self _) habs
    simp only [minkowski, Pi.add_apply] at hpη hqη ⊢
    nlinarith [hpη, hqη, hdot]

variable {H Test : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [AddCommGroup Test] [Module ℂ Test]

/-- **W6 with an unconstrained seminorm parameter is vacuous.**  For any
    field `Φ` and vacuum `Ω` there is a `seminorm` family and constants
    `C, k` with `‖Φ f Ω‖ ≤ C * seminorm f k` for all `f` — take the
    seminorm to be `‖Φ f Ω‖` itself.  Temperedness only constrains a
    theory when the seminorm family is fixed before `Φ` (Schwartz
    seminorms on the test-function space). -/
theorem w6_bound_always_satisfiable (Φ : Test → H →ₗ[ℂ] H) (Ω : H) :
    ∃ (seminorm : Test → ℕ → ℝ) (C : ℝ) (k : ℕ),
      ∀ f : Test, ‖Φ f Ω‖ ≤ C * seminorm f k :=
  ⟨fun f _ => ‖Φ f Ω‖, 1, 0, fun f => by simp⟩

/-! ## OS reconstruction: the GNS null-space step -/

/-- **GNS step 1 (null vectors are orthogonal to everything).**  Let `B` be
    a sesquilinear form (conjugate-linear in the first argument, linear in
    the second), Hermitian, and positive semidefinite on the diagonal —
    exactly what reflection positivity gives for
    `B f g = S₂ (reflect f) g` once sesquilinearity is in hand.  Then
    `B f f = 0` implies `B f g = 0` for every `g`: the null space is the
    radical, so `B` descends to a genuine inner product on the quotient.
    Quotient and completion (the rest of GNS / OS reconstruction) are the
    remaining machinery, the named target beyond these cores. -/
theorem gns_null_orthogonal {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : V → V → ℂ}
    (hadd_left : ∀ x y z : V, B (x + y) z = B x z + B y z)
    (hadd_right : ∀ x y z : V, B x (y + z) = B x y + B x z)
    (hsmul_left : ∀ (c : ℂ) (x y : V), B (c • x) y = (starRingEnd ℂ) c * B x y)
    (hsmul_right : ∀ (c : ℂ) (x y : V), B x (c • y) = c * B x y)
    (hherm : ∀ x y : V, B y x = (starRingEnd ℂ) (B x y))
    (hpsd : ∀ x : V, 0 ≤ (B x x).re)
    {f : V} (hf : B f f = 0) (g : V) : B f g = 0 := by
  -- Quadratic-form expansion along `f + t • g`, `t` real.
  have hexpand : ∀ (t : ℝ) (g : V),
      (B (f + (t : ℂ) • g) (f + (t : ℂ) • g)).re
        = 2 * t * (B f g).re + t ^ 2 * (B g g).re := by
    intro t g
    simp only [hadd_left, hadd_right, hsmul_left, hsmul_right, hf, hherm g f]
    simp [Complex.add_re, Complex.mul_re, Complex.conj_ofReal]
    ring
  -- A quadratic `2 t u + t² v ≥ 0` for all real `t`, with `v ≥ 0`, has `u = 0`:
  -- plug in `t = -u / (v + 1)`.
  have hquad : ∀ u v : ℝ, 0 ≤ v → (∀ t : ℝ, 0 ≤ 2 * t * u + t ^ 2 * v) →
      u = 0 := by
    intro u v hv h
    by_contra hu
    have hv1 : (0 : ℝ) < v + 1 := by linarith
    have hplug := h (-u / (v + 1))
    have hsq : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    have hmul : 0 ≤ (v + 1) ^ 2 *
        (2 * (-u / (v + 1)) * u + (-u / (v + 1)) ^ 2 * v) :=
      mul_nonneg (by positivity) hplug
    have heq : (v + 1) ^ 2 *
        (2 * (-u / (v + 1)) * u + (-u / (v + 1)) ^ 2 * v)
        = -u ^ 2 * (v + 2) := by
      field_simp
      ring
    rw [heq] at hmul
    nlinarith [hmul, mul_pos hsq (show (0 : ℝ) < v + 2 by linarith)]
  have hre : (B f g).re = 0 := by
    apply hquad _ _ (hpsd g)
    intro t
    rw [← hexpand t g]
    exact hpsd _
  have him : (B f g).im = 0 := by
    have h := hquad (B f (Complex.I • g)).re (B (Complex.I • g) (Complex.I • g)).re
      (hpsd _) (fun t => by rw [← hexpand t (Complex.I • g)]; exact hpsd _)
    rw [hsmul_right] at h
    simp at h
    linarith [h]
  exact Complex.ext hre him

/-- **GNS step 2 (the form descends to the quotient).**  Adding a null
    vector to either argument does not change `B`, so `B` is well defined
    on `V / {f | B f f = 0}`. -/
theorem gns_quotient_well_defined {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : V → V → ℂ}
    (hadd_left : ∀ x y z : V, B (x + y) z = B x z + B y z)
    (hadd_right : ∀ x y z : V, B x (y + z) = B x y + B x z)
    (hsmul_left : ∀ (c : ℂ) (x y : V), B (c • x) y = (starRingEnd ℂ) c * B x y)
    (hsmul_right : ∀ (c : ℂ) (x y : V), B x (c • y) = c * B x y)
    (hherm : ∀ x y : V, B y x = (starRingEnd ℂ) (B x y))
    (hpsd : ∀ x : V, 0 ≤ (B x x).re)
    {n : V} (hn : B n n = 0) (f g : V) :
    B (f + n) g = B f g ∧ B f (g + n) = B f g := by
  have hng : B n g = 0 :=
    gns_null_orthogonal hadd_left hadd_right hsmul_left hsmul_right hherm hpsd hn g
  have hfn : B f n = 0 := by
    have h := gns_null_orthogonal hadd_left hadd_right hsmul_left hsmul_right
      hherm hpsd hn f
    rw [hherm n f, h]
    simp
  exact ⟨by rw [hadd_left, hng, add_zero], by rw [hadd_right, hfn, add_zero]⟩

/-! ## CPT and spin–statistics obstructions/consequences -/

/-- **Wrong statistics vanishes.**  If fields at spacelike-separated test
    functions both commute (W4 locality) and anticommute, their product is
    zero.  So bosonic locality bundled with the odd-spin conclusion of
    spin–statistics does not describe a fermionic field; it kills the
    spacelike product.  The fermionic theory replaces W4 by
    anticommutation — the two must not be bundled. -/
theorem wrong_statistics_vanishes {sep : Test → Test → Prop}
    {Φ : Test → H →ₗ[ℂ] H} {f g : Test} (hfg : sep f g)
    (hcomm : ∀ f g : Test, sep f g → Φ f ∘ₗ Φ g = Φ g ∘ₗ Φ f)
    (hanti : ∀ f g : Test, sep f g → Φ f ∘ₗ Φ g = -(Φ g ∘ₗ Φ f)) :
    Φ f ∘ₗ Φ g = 0 := by
  have h : Φ f ∘ₗ Φ g = -(Φ f ∘ₗ Φ g) := by
    calc Φ f ∘ₗ Φ g = -(Φ g ∘ₗ Φ f) := hanti f g hfg
      _ = -(Φ f ∘ₗ Φ g) := by rw [hcomm f g hfg]
  have h2 : (2 : ℂ) • (Φ f ∘ₗ Φ g) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  rcases smul_eq_zero.mp h2 with h20 | hX
  · norm_num at h20
  · exact hX

/-- A CPT operator, in the minimal data used below: an antiunitary
    involution `Θ` fixing the vacuum and intertwining `Φ f` with
    `Φ (cpt f)`. -/
structure CPTOperatorData (Φ : Test → H →ₗ[ℂ] H) (Ω : H)
    (cpt : Test → Test) where
  Θ : H → H
  inner_conj : ∀ ψ χ : H, ⟪Θ ψ, Θ χ⟫_ℂ = (starRingEnd ℂ) ⟪ψ, χ⟫_ℂ
  vacuum_fixed : Θ Ω = Ω
  intertwine : ∀ (f : Test) (ψ : H), Θ (Φ f ψ) = Φ (cpt f) (Θ ψ)
  involutive : ∀ ψ : H, Θ (Θ ψ) = ψ

/-- The CPT operator is bijective (it is its own inverse). -/
theorem CPTOperatorData.bijective {Φ : Test → H →ₗ[ℂ] H} {Ω : H}
    {cpt : Test → Test} (C : CPTOperatorData Φ Ω cpt) :
    Function.Bijective C.Θ :=
  Function.Involutive.bijective C.involutive

/-- **CPT-fixed test functions have real vacuum expectation.**  If
    `cpt f = f`, then `⟪Ω, Φ f Ω⟫` equals its own conjugate, so its
    imaginary part vanishes. -/
theorem cpt_fixed_expectation_real {Φ : Test → H →ₗ[ℂ] H} {Ω : H}
    {cpt : Test → Test} (C : CPTOperatorData Φ Ω cpt) {f : Test}
    (hf : cpt f = f) :
    (starRingEnd ℂ) ⟪Ω, Φ f Ω⟫_ℂ = ⟪Ω, Φ f Ω⟫_ℂ
      ∧ (⟪Ω, Φ f Ω⟫_ℂ).im = 0 := by
  have hvec : Φ (cpt f) Ω = C.Θ (Φ f Ω) := by
    have h1 := C.intertwine f Ω
    rw [C.vacuum_fixed] at h1
    exact h1.symm
  have hconj : ⟪Ω, Φ (cpt f) Ω⟫_ℂ = (starRingEnd ℂ) ⟪Ω, Φ f Ω⟫_ℂ := by
    rw [hvec]
    nth_rewrite 1 [← C.vacuum_fixed]
    exact C.inner_conj Ω (Φ f Ω)
  rw [hf] at hconj
  exact ⟨hconj.symm, Complex.conj_eq_iff_im.mp hconj.symm⟩

/-- **CPT obstruction.**  If `Φ f Ω = 0` but `Φ (cpt f) Ω ≠ 0`, no CPT
    operator for `(Φ, Ω, cpt)` exists: intertwining at the vacuum would
    force `Θ 0 = Φ (cpt f) Ω`, while `Θ` fixes `Ω` and conjugates inner
    products, so `Θ 0 = 0`.  Hence a CPT existence statement quantified
    over an arbitrary transform `cpt` is false as stated; Jost's theorem
    is about `cpt` = spacetime inversion, proved via analyticity. -/
theorem cpt_obstruction_of_vacuum_kernel {Φ : Test → H →ₗ[ℂ] H} {Ω : H}
    {cpt : Test → Test} {f : Test}
    (hf : Φ f Ω = 0) (hcpt : Φ (cpt f) Ω ≠ 0) :
    IsEmpty (CPTOperatorData Φ Ω cpt) := by
  constructor
  intro C
  apply hcpt
  have h1 := C.intertwine f Ω
  rw [hf, C.vacuum_fixed] at h1
  -- `Θ 0 = 0`: from `inner_conj` at `ψ = χ = 0` and definiteness.
  have hΘ0 : C.Θ 0 = 0 := by
    have hnorm : ⟪C.Θ 0, C.Θ 0⟫_ℂ = 0 := by
      rw [C.inner_conj]
      simp
    exact inner_self_eq_zero.mp hnorm
  rw [hΘ0] at h1
  exact h1.symm

#print axioms alternating_succ_eq_zero
#print axioms lovelock_three_dependent
#print axioms einstein_trace_determines_lambda
#print axioms forwardCone_add
#print axioms gns_null_orthogonal
#print axioms wrong_statistics_vanishes
#print axioms cpt_fixed_expectation_real
#print axioms cpt_obstruction_of_vacuum_kernel

end GppLaneB1225
