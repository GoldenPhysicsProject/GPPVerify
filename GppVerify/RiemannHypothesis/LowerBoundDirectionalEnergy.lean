import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# Directional-energy estimate and the smallest eigenvalue on a subspace

Heart (seat D5), lower-bound blueprint Pieces 1 and 3 (2026-12-11).

Piece 1: for a positive operator `T` and any inner generalized inverse `S`
(`T ∘ₗ S ∘ₗ T = T`), the quadratic form of `S` on `range T` is independent of
the choice of `S`, and the directional-energy estimate
`‖⟪w, x⟫‖ ^ 2 ≤ re ⟪x, T x⟫ * re ⟪w, S w⟫` holds for `w ∈ range T`.
Lemma 1.4 of the blueprint (eigen-sum form) is skipped: it is optional and
not needed for Piece 3.

Piece 3: on a nontrivial `T`-invariant subspace `E` where `T` is positive
definite, the infimum `m` of the Rayleigh quotient of `T|_E` is positive,
`re ⟪w, S w⟫ ≤ 1 / m` for unit `w ∈ E`, and equality is attained.

Inner-product convention is Mathlib's: `⟪x, y⟫_𝕜` is conjugate-linear in the
first argument and linear in the second.
-/

open RCLike
open scoped InnerProductSpace ComplexConjugate

namespace LowerBound

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-! ## Piece 1 -/

/-- Blueprint Lemma 1.1: the quadratic form of an inner generalized inverse
on the range of `T` does not depend on the choice of generalized inverse
or of preimage. -/
theorem inner_apply_generalizedInverse {T S : V →ₗ[𝕜] V} (hT : T.IsSymmetric)
    (hSTS : T ∘ₗ S ∘ₗ T = T) {w y : V} (hw : w = T y) :
    ⟪w, S w⟫_𝕜 = ⟪y, T y⟫_𝕜 := by
  subst hw
  rw [hT y (S (T y))]
  congr 1
  have h := LinearMap.congr_fun hSTS y
  simpa [LinearMap.comp_apply] using h

/-- Expansion of the quadratic form of `T` on a two-term combination.
This is the elementary quadratic input to Cauchy–Schwarz for `T ≥ 0`. -/
private lemma re_inner_add_smul_apply {T : V →ₗ[𝕜] V} (hT : T.IsSymmetric)
    (u x : V) (α β : 𝕜) :
    re ⟪α • u + β • x, T (α • u + β • x)⟫_𝕜
      = ‖α‖ ^ 2 * re ⟪u, T u⟫_𝕜 + ‖β‖ ^ 2 * re ⟪x, T x⟫_𝕜
        + 2 * re (conj α * β * ⟪u, T x⟫_𝕜) := by
  have hcross : ⟪x, T u⟫_𝕜 = conj ⟪u, T x⟫_𝕜 := by
    rw [inner_conj_symm, ← hT x u]
  have hexpand : ⟪α • u + β • x, T (α • u + β • x)⟫_𝕜
      = conj α * α * ⟪u, T u⟫_𝕜 + conj α * β * ⟪u, T x⟫_𝕜
        + (conj β * α * ⟪x, T u⟫_𝕜 + conj β * β * ⟪x, T x⟫_𝕜) := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right]
    ring
  rw [hexpand, hcross]
  have hconj : conj β * α * conj ⟪u, T x⟫_𝕜 = conj (conj α * β * ⟪u, T x⟫_𝕜) := by
    simp [map_mul, mul_comm, mul_assoc, mul_left_comm]
  rw [hconj, RCLike.conj_mul α, RCLike.conj_mul β]
  simp only [map_add, ← ofReal_pow, re_ofReal_mul, conj_re]
  ring

/-- Blueprint Lemma 1.2: Cauchy–Schwarz for a positive operator, by the
elementary quadratic route.  The test vector
`(re ⟪x, T x⟫ : 𝕜) • u - conj ⟪u, T x⟫ • x` produces
`re ⟪x, T x⟫ * (re ⟪u, T u⟫ * re ⟪x, T x⟫ - ‖⟪u, T x⟫‖ ^ 2) ≥ 0`,
and symmetrically with `u, x` swapped; the remaining case
`re ⟪u, T u⟫ = re ⟪x, T x⟫ = 0` is handled by `u - conj ⟪u, T x⟫ • x`. -/
theorem norm_inner_apply_sq_le {T : V →ₗ[𝕜] V} (hT : T.IsPositive) (u x : V) :
    ‖⟪u, T x⟫_𝕜‖ ^ 2 ≤ re ⟪u, T u⟫_𝕜 * re ⟪x, T x⟫_𝕜 := by
  set a := re ⟪u, T u⟫_𝕜 with _ha
  set b := re ⟪x, T x⟫_𝕜 with _hb
  set c := ⟪u, T x⟫_𝕜 with _hc
  have ha0 : 0 ≤ a := hT.re_inner_nonneg_right u
  have hb0 : 0 ≤ b := hT.re_inner_nonneg_right x
  have key : ∀ α β : 𝕜, 0 ≤ ‖α‖ ^ 2 * a + ‖β‖ ^ 2 * b
      + 2 * re (conj α * β * c) := by
    intro α β
    rw [← re_inner_add_smul_apply hT.isSymmetric u x α β]
    exact hT.re_inner_nonneg_right _
  -- `α = b`, `β = -conj c` gives `b * (a * b - ‖c‖ ^ 2) ≥ 0`.
  have h1 := key (b : 𝕜) (-conj c)
  -- `α = -c`, `β = a` gives `a * (a * b - ‖c‖ ^ 2) ≥ 0`.
  have h2 := key (-c) (a : 𝕜)
  simp only [norm_neg, RCLike.norm_conj, RCLike.norm_ofReal, sq_abs] at h1 h2
  have hcc : conj (b : 𝕜) * (-conj c) * c = -(b * ‖c‖ ^ 2 : ℝ) := by
    rw [conj_ofReal]
    have : (b : 𝕜) * (-conj c) * c = -((b : 𝕜) * (conj c * c)) := by ring
    rw [this, RCLike.conj_mul c]
    simp
  have hcc2 : conj (-c) * (a : 𝕜) * c = -(a * ‖c‖ ^ 2 : ℝ) := by
    have : conj (-c) * (a : 𝕜) * c = -((a : 𝕜) * (conj c * c)) := by
      simp [map_neg]; ring
    rw [this, RCLike.conj_mul c]
    simp
  rw [hcc] at h1
  rw [hcc2] at h2
  simp only [map_neg, ofReal_re] at h1 h2
  -- h1 : 0 ≤ b ^ 2 * a + ‖c‖ ^ 2 * b + 2 * -(b * ‖c‖ ^ 2)
  -- h2 : 0 ≤ ‖c‖ ^ 2 * a + a ^ 2 * b + 2 * -(a * ‖c‖ ^ 2)
  rcases eq_or_lt_of_le hb0 with hb' | hb'
  · rcases eq_or_lt_of_le ha0 with ha' | ha'
    · -- a = b = 0: use `u - conj c • x`.
      have h3 := key 1 (-conj c)
      simp only [norm_one, norm_neg, RCLike.norm_conj, one_pow,
        ← hb', ← ha', mul_zero, add_zero] at h3
      have hcc3 : conj (1 : 𝕜) * (-conj c) * c = -(‖c‖ ^ 2 : ℝ) := by
        have : conj (1 : 𝕜) * (-conj c) * c = -(conj c * c) := by simp
        rw [this, RCLike.conj_mul c]
        simp
      rw [hcc3] at h3
      simp only [map_neg, ofReal_re] at h3
      have : ‖c‖ ^ 2 ≤ 0 := by linarith
      rw [← ha', ← hb']
      simpa using this
    · -- a > 0: divide h2 by a.
      have : 0 ≤ a * (a * b - ‖c‖ ^ 2) := by nlinarith [h2]
      have := nonneg_of_mul_nonneg_right this ha'
      linarith
  · -- b > 0: divide h1 by b.
    have : 0 ≤ b * (a * b - ‖c‖ ^ 2) := by nlinarith [h1]
    have := nonneg_of_mul_nonneg_right this hb'
    linarith

/-- Blueprint Theorem 1: the directional-energy estimate. -/
theorem directional_energy_estimate {T S : V →ₗ[𝕜] V} (hT : T.IsPositive)
    (hSTS : T ∘ₗ S ∘ₗ T = T) {w : V} (hw : w ∈ LinearMap.range T) (x : V) :
    ‖⟪w, x⟫_𝕜‖ ^ 2 ≤ re ⟪x, T x⟫_𝕜 * re ⟪w, S w⟫_𝕜 := by
  obtain ⟨y, hy⟩ := hw
  -- hy : T y = w
  have h1 : ⟪w, S w⟫_𝕜 = ⟪y, T y⟫_𝕜 :=
    inner_apply_generalizedInverse hT.isSymmetric hSTS hy.symm
  have h2 : ⟪w, x⟫_𝕜 = ⟪y, T x⟫_𝕜 := by
    rw [← hy, hT.isSymmetric y x]
  rw [h2, h1]
  have h := norm_inner_apply_sq_le hT y x
  rwa [mul_comm] at h


/-! ## Piece 3 -/

/-- The infimum of the Rayleigh quotient of `B : E →ₗ[𝕜] E`, in the form
used by Mathlib's Rayleigh file
(`LinearMap.IsSymmetric.hasEigenvalue_iInf_of_finiteDimensional`). -/
noncomputable def rayleighInf {E : Submodule 𝕜 V} (B : E →ₗ[𝕜] E) : ℝ :=
  ⨅ x : {x : E // x ≠ 0}, re ⟪B x.1, x.1⟫_𝕜 / ‖x.1‖ ^ 2

private lemma coe_ne_zero_of_ne_zero {E : Submodule 𝕜 V} {v : E} (hv : v ≠ 0) :
    (v : V) ≠ 0 :=
  fun h => hv (Subtype.ext h)

set_option linter.style.haveILetI false in
private lemma exists_eigenvector_restrict [FiniteDimensional 𝕜 V] {T : V →ₗ[𝕜] V}
    (hT : T.IsPositive) {E : Submodule 𝕜 V} (hE : E ≠ ⊥)
    (hinv : ∀ x ∈ E, T x ∈ E) :
    ∃ v : E, v ≠ 0 ∧ T (v : V)
      = (rayleighInf (T.restrict hinv) : 𝕜) • (v : V) := by
  letI : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
  obtain ⟨v, hv⟩ := (hT.isSymmetric.restrict_invariant
    hinv).hasEigenvalue_iInf_of_finiteDimensional.exists_hasEigenvector
  refine ⟨v, (Module.End.hasEigenvector_iff.mp hv).2, ?_⟩
  have hcoe := congrArg (fun z : E => (z : V)) hv.apply_eq_smul
  simpa [rayleighInf] using hcoe

/-- Blueprint Theorem 3 (i): the Rayleigh infimum on `E` is positive. -/
theorem rayleighInf_restrict_pos [FiniteDimensional 𝕜 V] {T : V →ₗ[𝕜] V}
    (hT : T.IsPositive) {E : Submodule 𝕜 V} (hE : E ≠ ⊥)
    (hinv : ∀ x ∈ E, T x ∈ E)
    (hdef : ∀ x ∈ E, x ≠ 0 → 0 < re ⟪T x, x⟫_𝕜) :
    0 < rayleighInf (T.restrict hinv) := by
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_restrict hT hE hinv
  have hpos := hdef (v : V) v.2 (coe_ne_zero_of_ne_zero hv0)
  rw [hv, inner_smul_left, conj_ofReal, re_ofReal_mul,
    ← InnerProductSpace.norm_sq_eq_re_inner] at hpos
  exact pos_of_mul_pos_left hpos (sq_nonneg _)

private lemma rayleighInf_mul_norm_sq_le {T : V →ₗ[𝕜] V} {E : Submodule 𝕜 V}
    (hinv : ∀ x ∈ E, T x ∈ E)
    (hdef : ∀ x ∈ E, x ≠ 0 → 0 < re ⟪T x, x⟫_𝕜) {y : E} (hy : y ≠ 0) :
    rayleighInf (T.restrict hinv) * ‖(y : V)‖ ^ 2 ≤ re ⟪T (y : V), (y : V)⟫_𝕜 := by
  have hquot : ∀ x : {x : E // x ≠ 0},
      re ⟪(T.restrict hinv) x.1, x.1⟫_𝕜 = re ⟪T (x.1 : V), (x.1 : V)⟫_𝕜 := by
    intro x
    rw [Submodule.coe_inner]
    simp
  have hbdd : BddBelow (Set.range fun x : {x : E // x ≠ 0} =>
      re ⟪(T.restrict hinv) x.1, x.1⟫_𝕜 / ‖x.1‖ ^ 2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    apply div_nonneg _ (sq_nonneg _)
    rw [hquot x]
    exact (hdef _ x.1.2 (coe_ne_zero_of_ne_zero x.2)).le
  have hle := ciInf_le hbdd ⟨y, hy⟩
  have hy2 : (0 : ℝ) < ‖y‖ ^ 2 := by positivity
  calc rayleighInf (T.restrict hinv) * ‖(y : V)‖ ^ 2
      ≤ (re ⟪(T.restrict hinv) y, y⟫_𝕜 / ‖y‖ ^ 2) * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = re ⟪T (y : V), (y : V)⟫_𝕜 := by
        rw [div_mul_cancel₀ _ (ne_of_gt hy2)]
        exact hquot ⟨y, hy⟩

/-- Blueprint Theorem 3 (ii): for unit `w ∈ E`,
`re ⟪w, S w⟫ ≤ 1 / m` where `m` is the Rayleigh infimum of `T|_E`. -/
theorem re_inner_generalizedInverse_le_inv_rayleighInf [FiniteDimensional 𝕜 V]
    {T S : V →ₗ[𝕜] V} (hT : T.IsPositive) (hSTS : T ∘ₗ S ∘ₗ T = T)
    {E : Submodule 𝕜 V} (hE : E ≠ ⊥) (hinv : ∀ x ∈ E, T x ∈ E)
    (hdef : ∀ x ∈ E, x ≠ 0 → 0 < re ⟪T x, x⟫_𝕜)
    {w : V} (hwE : w ∈ E) (hw : ‖w‖ = 1) :
    re ⟪w, S w⟫_𝕜 ≤ 1 / rayleighInf (T.restrict hinv) := by
  set m := rayleighInf (T.restrict hinv) with _hm_def
  have hm : 0 < m := rayleighInf_restrict_pos hT hE hinv hdef
  -- `T|_E` is injective by positive definiteness, hence surjective.
  have hinj : Function.Injective (T.restrict hinv) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    by_contra hy0
    have hTy : T (y : V) = 0 := by
      have hcoe := congrArg (fun z : E => (z : V)) hy
      simpa using hcoe
    have hpos := hdef (y : V) y.2 (coe_ne_zero_of_ne_zero hy0)
    rw [hTy] at hpos
    simp at hpos
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj ⟨w, hwE⟩
  have hTy : T (y : V) = w := by
    have hcoe := congrArg (fun z : E => (z : V)) hy
    simpa using hcoe
  have hy0 : y ≠ 0 := by
    intro h
    subst h
    simp at hTy
    rw [← hTy] at hw
    simp at hw
  have hnormy : 0 < ‖(y : V)‖ := norm_pos_iff.mpr (coe_ne_zero_of_ne_zero hy0)
  have h1 : ⟪w, S w⟫_𝕜 = ⟪(y : V), T (y : V)⟫_𝕜 :=
    inner_apply_generalizedInverse hT.isSymmetric hSTS hTy.symm
  have hlow := rayleighInf_mul_norm_sq_le hinv hdef hy0
  have hup : re ⟪T (y : V), (y : V)⟫_𝕜 ≤ ‖(y : V)‖ := by
    calc re ⟪T (y : V), (y : V)⟫_𝕜 ≤ ‖⟪T (y : V), (y : V)⟫_𝕜‖ := re_le_norm _
      _ ≤ ‖T (y : V)‖ * ‖(y : V)‖ := norm_inner_le_norm _ _
      _ = ‖(y : V)‖ := by rw [hTy, hw, one_mul]
  have hmy : m * ‖(y : V)‖ ≤ 1 := by
    have h : (m * ‖(y : V)‖) * ‖(y : V)‖ ≤ 1 * ‖(y : V)‖ := by
      nlinarith [hlow, hup]
    exact le_of_mul_le_mul_right h hnormy
  rw [h1, inner_re_symm]
  apply (le_div_iff₀ hm).mpr
  calc re ⟪T (y : V), (y : V)⟫_𝕜 * m ≤ ‖(y : V)‖ * m :=
        mul_le_mul_of_nonneg_right hup hm.le
    _ = m * ‖(y : V)‖ := mul_comm _ _
    _ ≤ 1 := hmy

/-- Blueprint Theorem 3 (iii): the bound `1 / m` is attained, at a
normalised eigenvector for the Rayleigh infimum. -/
theorem exists_re_inner_generalizedInverse_eq_inv_rayleighInf
    [FiniteDimensional 𝕜 V] {T S : V →ₗ[𝕜] V} (hT : T.IsPositive)
    (hSTS : T ∘ₗ S ∘ₗ T = T) {E : Submodule 𝕜 V} (hE : E ≠ ⊥)
    (hinv : ∀ x ∈ E, T x ∈ E)
    (hdef : ∀ x ∈ E, x ≠ 0 → 0 < re ⟪T x, x⟫_𝕜) :
    ∃ w₀ ∈ E, ‖w₀‖ = 1
      ∧ re ⟪w₀, S w₀⟫_𝕜 = 1 / rayleighInf (T.restrict hinv) := by
  set m := rayleighInf (T.restrict hinv) with _hm_def
  have hm : 0 < m := rayleighInf_restrict_pos hT hE hinv hdef
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_restrict hT hE hinv
  have hvnorm : 0 < ‖(v : V)‖ := norm_pos_iff.mpr (coe_ne_zero_of_ne_zero hv0)
  refine ⟨((‖(v : V)‖⁻¹ : ℝ) : 𝕜) • (v : V), E.smul_mem _ v.2, ?_, ?_⟩
  · rw [norm_smul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hvnorm), inv_mul_cancel₀ (ne_of_gt hvnorm)]
  · set w₀ := ((‖(v : V)‖⁻¹ : ℝ) : 𝕜) • (v : V) with hw₀
    have hw₀norm : ‖w₀‖ = 1 := by
      rw [hw₀, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hvnorm), inv_mul_cancel₀ (ne_of_gt hvnorm)]
    have hTw₀ : T w₀ = (m : 𝕜) • w₀ := by
      rw [hw₀, map_smul, hv, smul_smul, smul_smul, mul_comm]
    have hTy : T (((m⁻¹ : ℝ) : 𝕜) • w₀) = w₀ := by
      rw [map_smul, hTw₀, smul_smul]
      have : ((m⁻¹ : ℝ) : 𝕜) * (m : 𝕜) = 1 := by
        rw [ofReal_inv]
        exact inv_mul_cancel₀ (by exact_mod_cast ne_of_gt hm)
      rw [this, one_smul]
    have h1 : ⟪w₀, S w₀⟫_𝕜 = ⟪((m⁻¹ : ℝ) : 𝕜) • w₀, T (((m⁻¹ : ℝ) : 𝕜) • w₀)⟫_𝕜 :=
      inner_apply_generalizedInverse hT.isSymmetric hSTS hTy.symm
    rw [h1, hTy, inner_smul_left, conj_ofReal, re_ofReal_mul,
      ← InnerProductSpace.norm_sq_eq_re_inner, hw₀norm]
    simp [one_div]

end LowerBound

#print axioms LowerBound.inner_apply_generalizedInverse
#print axioms LowerBound.norm_inner_apply_sq_le
#print axioms LowerBound.directional_energy_estimate
#print axioms LowerBound.rayleighInf_restrict_pos
#print axioms LowerBound.re_inner_generalizedInverse_le_inv_rayleighInf
#print axioms LowerBound.exists_re_inner_generalizedInverse_eq_inv_rayleighInf
