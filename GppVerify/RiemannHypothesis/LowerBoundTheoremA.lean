import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Theorem A (outer quasi-isometry), finite-dimensional / min–max form

Piece 5 of Heart's lower-bound blueprint (2026-12-11). For a subspace `L` of an inner
product space `E` over an `RCLike` field `𝕜`, the squared distance form is
`q_L(x) = (infDist x L)^2` and the Rayleigh quotient is `R_L(x) = q_L(x) / ‖x‖^2`.
The min–max rung `μ_n(K, L)` is *defined* by the Courant–Fischer formula: the infimum,
over subspaces `F ≤ K` of finrank `n + 1`, of the supremum of `R_L` on `F ∖ {0}`.
No Courant–Fischer identification with eigenvalues is claimed (blueprint Corollary 5.3
is skipped).

Theorem A: if `M : E ≃L[𝕜] E` preserves `K` and `L' = L.map M`, then with
`κ = ‖M‖ * ‖M.symm‖` (operator norms of the coercions to `E →L[𝕜] E`),
`κ⁻² * μ_n(K, L) ≤ μ_n(K, L') ≤ κ² * μ_n(K, L)`.

Statement choices, exactly:
* No `FiniteDimensional 𝕜 E` hypothesis: the proof needs only `(n+1)`-dimensional
  subspaces of `K`, whose existence follows from `n + 1 ≤ finrank 𝕜 K` alone.
  Closedness of `L` is never used; `infDist` needs no closedness.
* `L.map M` is written `L.map (M.toLinearEquiv : E →ₗ[𝕜] E)`.
* Norms are `‖(M : E →L[𝕜] E)‖` and `‖(M.symm : E →L[𝕜] E)‖`; there is no norm
  instance on `E ≃L[𝕜] E` itself at this pin, and `M⁻¹` is not used.
-/

namespace GppLowerBoundTheoremA

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Squared distance to a subspace: `q_L(x) = (infDist x L)^2`. -/
noncomputable def distSq (L : Submodule 𝕜 E) (x : E) : ℝ :=
  (Metric.infDist x L) ^ 2

/-- Rayleigh quotient `R_L(x) = q_L(x) / ‖x‖^2`. -/
noncomputable def rayleighQuotient (L : Submodule 𝕜 E) (x : E) : ℝ :=
  distSq L x / ‖x‖ ^ 2

/-- Supremum of the Rayleigh quotient `R_L` over the nonzero vectors of `F`. -/
noncomputable def supRayleigh (F L : Submodule 𝕜 E) : ℝ :=
  sSup {r | ∃ x ∈ F, x ≠ 0 ∧ r = rayleighQuotient L x}

/-- The min–max rung `μ_n(K, L)`, defined by the Courant–Fischer formula. -/
noncomputable def minMaxRung (n : ℕ) (K L : Submodule 𝕜 E) : ℝ :=
  sInf {s | ∃ F ≤ K, Module.finrank 𝕜 F = n + 1 ∧ s = supRayleigh F L}

theorem rayleighQuotient_nonneg (L : Submodule 𝕜 E) (x : E) :
    0 ≤ rayleighQuotient L x :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem rayleighQuotient_le_one (L : Submodule 𝕜 E) {x : E} (hx : x ≠ 0) :
    rayleighQuotient L x ≤ 1 := by
  have hdist : Metric.infDist x L ≤ ‖x‖ := by
    have h := Metric.infDist_le_dist_of_mem (s := (L : Set E)) (x := x) (y := 0) L.zero_mem
    rwa [dist_zero_right] at h
  unfold rayleighQuotient distSq
  rw [div_le_one (by positivity : (0 : ℝ) < ‖x‖ ^ 2)]
  exact pow_le_pow_left₀ Metric.infDist_nonneg hdist 2

/-- The set of Rayleigh quotients on `F ∖ {0}` is bounded above by `1`. -/
theorem bddAbove_rayleighSet (F L : Submodule 𝕜 E) :
    BddAbove {r | ∃ x ∈ F, x ≠ 0 ∧ r = rayleighQuotient L x} := by
  refine ⟨1, ?_⟩
  rintro r ⟨x, _hxF, hx0, rfl⟩
  exact rayleighQuotient_le_one L hx0

theorem exists_nonzero_mem_of_finrank_eq (F : Submodule 𝕜 E) {n : ℕ}
    (hF : Module.finrank 𝕜 F = n + 1) : ∃ x ∈ F, x ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro hbot
  rw [hbot, finrank_bot] at hF
  omega

/-- The set of Rayleigh quotients on `F ∖ {0}` is nonempty when `finrank F = n + 1`. -/
theorem nonempty_rayleighSet (F L : Submodule 𝕜 E) {n : ℕ}
    (hF : Module.finrank 𝕜 F = n + 1) :
    {r | ∃ x ∈ F, x ≠ 0 ∧ r = rayleighQuotient L x}.Nonempty := by
  obtain ⟨x, hxF, hx0⟩ := exists_nonzero_mem_of_finrank_eq F hF
  exact ⟨rayleighQuotient L x, x, hxF, hx0, rfl⟩

theorem supRayleigh_nonneg (F L : Submodule 𝕜 E) {n : ℕ}
    (hF : Module.finrank 𝕜 F = n + 1) : 0 ≤ supRayleigh F L := by
  obtain ⟨x, hxF, hx0⟩ := exists_nonzero_mem_of_finrank_eq F hF
  exact (rayleighQuotient_nonneg L x).trans
    (le_csSup (bddAbove_rayleighSet F L) ⟨x, hxF, hx0, rfl⟩)

theorem supRayleigh_le_one (F L : Submodule 𝕜 E) {n : ℕ}
    (hF : Module.finrank 𝕜 F = n + 1) : supRayleigh F L ≤ 1 := by
  apply csSup_le (nonempty_rayleighSet F L hF)
  rintro r ⟨x, _hxF, hx0, rfl⟩
  exact rayleighQuotient_le_one L hx0

/-! ## Lemma 5.1: distortion of distance to a subspace -/

/-- Lemma 5.1. A bounded invertible map distorts the distance to a subspace by at
most `‖M‖` above and `‖M.symm‖⁻¹` below, where `L' = L.map M`. -/
theorem infDist_map_bounds (M : E ≃L[𝕜] E) (L : Submodule 𝕜 E) (x : E) :
    ‖(M.symm : E →L[𝕜] E)‖⁻¹ * Metric.infDist x L
        ≤ Metric.infDist (M x) (L.map (M.toLinearEquiv : E →ₗ[𝕜] E))
      ∧ Metric.infDist (M x) (L.map (M.toLinearEquiv : E →ₗ[𝕜] E))
        ≤ ‖(M : E →L[𝕜] E)‖ * Metric.infDist x L := by
  constructor
  · -- Lower bound: every point of `L'` is `M l`, and `M.symm` pulls it back.
    rw [Metric.le_infDist ⟨0, by simp⟩]
    intro y hy
    obtain ⟨l, hlL, rfl⟩ := hy
    by_cases hs : ‖(M.symm : E →L[𝕜] E)‖ = 0
    · simp [hs]
    · have hspos : 0 < ‖(M.symm : E →L[𝕜] E)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs)
      rw [inv_mul_le_iff₀ hspos]
      have h1 : Metric.infDist x L ≤ dist x l :=
        Metric.infDist_le_dist_of_mem hlL
      have h2 : dist x l ≤ ‖(M.symm : E →L[𝕜] E)‖ * dist (M x) (M l) := by
        have h := (M.symm : E →L[𝕜] E).dist_le_opNorm (M x) (M l)
        simpa using h
      exact h1.trans h2
  · -- Upper bound: approximate the infimum defining `infDist x L`.
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set a := ‖(M : E →L[𝕜] E)‖ with ha
    have ha0 : 0 ≤ a := norm_nonneg _
    have hδ : (0 : ℝ) < ε / (a + 1) := div_pos hε (by positivity)
    obtain ⟨l, hlL, hl⟩ := (Metric.infDist_lt_iff (s := (L : Set E))
      ⟨0, L.zero_mem⟩).mp (show Metric.infDist x L
        < Metric.infDist x L + ε / (a + 1) by linarith)
    have hmem : M l ∈ L.map (M.toLinearEquiv : E →ₗ[𝕜] E) :=
      ⟨l, hlL, rfl⟩
    calc Metric.infDist (M x) (L.map (M.toLinearEquiv : E →ₗ[𝕜] E))
        ≤ dist (M x) (M l) := Metric.infDist_le_dist_of_mem hmem
      _ ≤ a * dist x l := (M : E →L[𝕜] E).dist_le_opNorm x l
      _ ≤ a * (Metric.infDist x L + ε / (a + 1)) :=
          mul_le_mul_of_nonneg_left hl.le ha0
      _ ≤ a * Metric.infDist x L + ε := by
          have hle : a * (ε / (a + 1)) ≤ ε := by
            rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < a + 1)]
            nlinarith [hε.le, ha0]
          rw [mul_add]
          linarith

/-! ## Lemma 5.2: Rayleigh quotients move by at most `κ²` -/

/-- Lemma 5.2. With `κ = ‖M‖ * ‖M.symm‖` and `L' = L.map M`,
`κ⁻² * R_L x ≤ R_{L'} (M x) ≤ κ² * R_L x` for `x ≠ 0`. -/
theorem rayleighQuotient_map_bounds (M : E ≃L[𝕜] E) (L : Submodule 𝕜 E)
    {x : E} (hx : x ≠ 0) :
    (‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖)⁻¹ ^ 2 * rayleighQuotient L x
        ≤ rayleighQuotient (L.map (M.toLinearEquiv : E →ₗ[𝕜] E)) (M x)
      ∧ rayleighQuotient (L.map (M.toLinearEquiv : E →ₗ[𝕜] E)) (M x)
        ≤ (‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖) ^ 2
          * rayleighQuotient L x := by
  set a := ‖(M : E →L[𝕜] E)‖ with ha
  set b := ‖(M.symm : E →L[𝕜] E)‖ with hb
  set d := Metric.infDist x L with hd
  set d' := Metric.infDist (M x) (L.map (M.toLinearEquiv : E →ₗ[𝕜] E)) with hd'
  have hMx : M x ≠ 0 := by
    intro h
    apply hx
    have h2 := congrArg M.symm h
    simpa using h2
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hMxnorm : 0 < ‖M x‖ := norm_pos_iff.mpr hMx
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  -- `a, b > 0` since `M x ≠ 0` and `x = M.symm (M x) ≠ 0`.
  have hMle : ‖M x‖ ≤ a * ‖x‖ := (M : E →L[𝕜] E).le_opNorm x
  have hSle : ‖x‖ ≤ b * ‖M x‖ := by
    have h := (M.symm : E →L[𝕜] E).le_opNorm (M x)
    simpa using h
  have ha_pos : 0 < a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hMle
      linarith
  have hb_pos : 0 < b := by
    rcases hb0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hSle
      linarith
  have hκ : 0 < a * b := mul_pos ha_pos hb_pos
  obtain ⟨hlow, hup⟩ := infDist_map_bounds M L x
  rw [← hb, ← hd, ← hd'] at hlow
  rw [← ha, ← hd, ← hd'] at hup
  -- `d ≤ b * d'` from the lower bound of Lemma 5.1.
  have hd_le : d ≤ b * d' := by
    have h := (inv_mul_le_iff₀ hb_pos).mp hlow
    exact h
  have hd0 : 0 ≤ d := Metric.infDist_nonneg
  have hd'0 : 0 ≤ d' := Metric.infDist_nonneg
  have hsq_d : d ^ 2 ≤ (b * d') ^ 2 := pow_le_pow_left₀ hd0 hd_le 2
  have hsq_d' : d' ^ 2 ≤ (a * d) ^ 2 := pow_le_pow_left₀ hd'0 hup 2
  have hsq_x : ‖x‖ ^ 2 ≤ (b * ‖M x‖) ^ 2 :=
    pow_le_pow_left₀ hxnorm.le hSle 2
  have hsq_Mx : ‖M x‖ ^ 2 ≤ (a * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ hMxnorm.le hMle 2
  unfold rayleighQuotient distSq
  rw [← hd, ← hd']
  constructor
  · -- Lower bound, cross-multiplied.
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : d ^ 2 * ‖M x‖ ^ 2 ≤ (a * b) ^ 2 * (d' ^ 2 * ‖x‖ ^ 2) := by
      calc d ^ 2 * ‖M x‖ ^ 2 ≤ (b * d') ^ 2 * (a * ‖x‖) ^ 2 :=
            mul_le_mul hsq_d hsq_Mx (sq_nonneg _) (sq_nonneg _)
        _ = (a * b) ^ 2 * (d' ^ 2 * ‖x‖ ^ 2) := by ring
    have h := (inv_mul_le_iff₀ (pow_pos hκ 2)).mpr hprod
    calc (a * b)⁻¹ ^ 2 * d ^ 2 * ‖M x‖ ^ 2
        = ((a * b) ^ 2)⁻¹ * (d ^ 2 * ‖M x‖ ^ 2) := by
          rw [inv_pow]; ring
      _ ≤ d' ^ 2 * ‖x‖ ^ 2 := h
  · -- Upper bound, cross-multiplied.
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc d' ^ 2 * ‖x‖ ^ 2 ≤ (a * d) ^ 2 * (b * ‖M x‖) ^ 2 :=
          mul_le_mul hsq_d' hsq_x (sq_nonneg _) (sq_nonneg _)
      _ = (a * b) ^ 2 * d ^ 2 * ‖M x‖ ^ 2 := by ring

/-! ## The min–max rung: existence, bounds, and Theorem 5 -/

/-- There is an `(n+1)`-dimensional subspace of `K` as soon as `n + 1 ≤ finrank K`.
This is the only existence input; no finite-dimensionality of `E` is needed. -/
theorem exists_submodule_le_finrank_eq (K : Submodule 𝕜 E) {n : ℕ}
    (hn : n + 1 ≤ Module.finrank 𝕜 K) :
    ∃ F ≤ K, Module.finrank 𝕜 F = n + 1 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hn
  refine ⟨(Submodule.span 𝕜 (Set.range f)).map K.subtype, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, _hz, rfl⟩ := hy
    exact z.2
  · rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin]

theorem nonempty_rungSet (K L : Submodule 𝕜 E) {n : ℕ}
    (hn : n + 1 ≤ Module.finrank 𝕜 K) :
    {s | ∃ F ≤ K, Module.finrank 𝕜 F = n + 1 ∧ s = supRayleigh F L}.Nonempty := by
  obtain ⟨F, hFK, hF⟩ := exists_submodule_le_finrank_eq K hn
  exact ⟨supRayleigh F L, F, hFK, hF, rfl⟩

theorem bddBelow_rungSet (K L : Submodule 𝕜 E) {n : ℕ} :
    BddBelow {s | ∃ F ≤ K, Module.finrank 𝕜 F = n + 1 ∧ s = supRayleigh F L} := by
  refine ⟨0, ?_⟩
  rintro s ⟨F, _hFK, hF, rfl⟩
  exact supRayleigh_nonneg F L hF

theorem minMaxRung_nonneg (K L : Submodule 𝕜 E) {n : ℕ}
    (hn : n + 1 ≤ Module.finrank 𝕜 K) : 0 ≤ minMaxRung n K L := by
  apply le_csInf (nonempty_rungSet K L hn)
  rintro s ⟨F, _hFK, hF, rfl⟩
  exact supRayleigh_nonneg F L hF

theorem minMaxRung_le_one (K L : Submodule 𝕜 E) {n : ℕ}
    (hn : n + 1 ≤ Module.finrank 𝕜 K) : minMaxRung n K L ≤ 1 := by
  obtain ⟨F, hFK, hF⟩ := exists_submodule_le_finrank_eq K hn
  exact (csInf_le (bddBelow_rungSet K L) ⟨F, hFK, hF, rfl⟩).trans
    (supRayleigh_le_one F L hF)

/-- Operator norms of `M` and `M.symm` are positive as soon as `E` has a nonzero
vector (in Theorem 5 this comes from `n + 1 ≤ finrank K`). -/
theorem norm_pos_of_ne_zero (M : E ≃L[𝕜] E) {x : E} (hx : x ≠ 0) :
    0 < ‖(M : E →L[𝕜] E)‖ ∧ 0 < ‖(M.symm : E →L[𝕜] E)‖ := by
  have hMx : M x ≠ 0 := by
    intro h
    apply hx
    have h2 := congrArg M.symm h
    simpa using h2
  constructor
  · rcases (norm_nonneg (M : E →L[𝕜] E)).lt_or_eq with h | h
    · exact h
    · have hle := (M : E →L[𝕜] E).le_opNorm x
      rw [← h, zero_mul] at hle
      exact absurd (norm_pos_iff.mpr hMx) (not_lt.mpr hle)
  · rcases (norm_nonneg (M.symm : E →L[𝕜] E)).lt_or_eq with h | h
    · exact h
    · have hle : ‖x‖ ≤ ‖(M.symm : E →L[𝕜] E)‖ * ‖M x‖ := by
        have h' := (M.symm : E →L[𝕜] E).le_opNorm (M x)
        simpa using h'
      rw [← h, zero_mul] at hle
      exact absurd (norm_pos_iff.mpr hx) (not_lt.mpr hle)

/-- The supremum of `R_{L'}` over `M F` is at most `κ²` times the supremum of
`R_L` over `F`, by Lemma 5.2 pointwise. -/
theorem supRayleigh_map_le (M : E ≃L[𝕜] E) (F L : Submodule 𝕜 E) {n : ℕ}
    (hF : Module.finrank 𝕜 F = n + 1) :
    supRayleigh (F.map (M.toLinearEquiv : E →ₗ[𝕜] E))
        (L.map (M.toLinearEquiv : E →ₗ[𝕜] E))
      ≤ (‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖) ^ 2 * supRayleigh F L := by
  have hFmap : Module.finrank 𝕜 (F.map (M.toLinearEquiv : E →ₗ[𝕜] E)) = n + 1 := by
    rw [LinearEquiv.finrank_map_eq]
    exact hF
  apply csSup_le (nonempty_rayleighSet _ _ hFmap)
  rintro r ⟨y, hy, hy0, rfl⟩
  obtain ⟨x, hxF, rfl⟩ := hy
  have hx0 : x ≠ 0 := by
    intro h
    apply hy0
    rw [h]
    simp
  calc rayleighQuotient (L.map (M.toLinearEquiv : E →ₗ[𝕜] E)) (M x)
      ≤ (‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖) ^ 2
          * rayleighQuotient L x :=
        (rayleighQuotient_map_bounds M L hx0).2
    _ ≤ (‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖) ^ 2 * supRayleigh F L :=
        mul_le_mul_of_nonneg_left
          (le_csSup (bddAbove_rayleighSet F L) ⟨x, hxF, hx0, rfl⟩) (sq_nonneg _)

/-- One-sided Theorem A: `μ_n(K, L') ≤ κ² * μ_n(K, L)` when `M` preserves `K`.
The map `F ↦ F.map M` sends `(n+1)`-dimensional subspaces of `K` to
`(n+1)`-dimensional subspaces of `K`; applying the same statement to `M.symm`
gives the other side, so no bijection needs to be packaged. -/
theorem minMaxRung_map_le (M : E ≃L[𝕜] E) {K L : Submodule 𝕜 E} {n : ℕ}
    (hK : K.map (M.toLinearEquiv : E →ₗ[𝕜] E) = K)
    (hn : n + 1 ≤ Module.finrank 𝕜 K) :
    minMaxRung n K (L.map (M.toLinearEquiv : E →ₗ[𝕜] E))
      ≤ (‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖) ^ 2 * minMaxRung n K L := by
  obtain ⟨F₀, hF₀K, hF₀⟩ := exists_submodule_le_finrank_eq K hn
  obtain ⟨x₀, _hx₀F, hx₀⟩ := exists_nonzero_mem_of_finrank_eq F₀ hF₀
  obtain ⟨ha_pos, hb_pos⟩ := norm_pos_of_ne_zero M hx₀
  have hκ2 : (0 : ℝ) < (‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖) ^ 2 :=
    pow_pos (mul_pos ha_pos hb_pos) 2
  have key : ((‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖) ^ 2)⁻¹
        * minMaxRung n K (L.map (M.toLinearEquiv : E →ₗ[𝕜] E))
      ≤ minMaxRung n K L := by
    apply le_csInf (nonempty_rungSet K L hn)
    rintro s ⟨F, hFK, hF, rfl⟩
    have hFmapK : F.map (M.toLinearEquiv : E →ₗ[𝕜] E) ≤ K :=
      hK ▸ Submodule.map_mono hFK
    have hFmap : Module.finrank 𝕜 (F.map (M.toLinearEquiv : E →ₗ[𝕜] E)) = n + 1 := by
      rw [LinearEquiv.finrank_map_eq]
      exact hF
    have hμ' : minMaxRung n K (L.map (M.toLinearEquiv : E →ₗ[𝕜] E))
        ≤ supRayleigh (F.map (M.toLinearEquiv : E →ₗ[𝕜] E))
            (L.map (M.toLinearEquiv : E →ₗ[𝕜] E)) :=
      csInf_le (bddBelow_rungSet K _) ⟨F.map _, hFmapK, hFmap, rfl⟩
    calc ((‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖) ^ 2)⁻¹
          * minMaxRung n K (L.map (M.toLinearEquiv : E →ₗ[𝕜] E))
        ≤ ((‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖) ^ 2)⁻¹
            * ((‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖) ^ 2
              * supRayleigh F L) :=
          mul_le_mul_of_nonneg_left
            (hμ'.trans (supRayleigh_map_le M F L hF)) (inv_nonneg.mpr hκ2.le)
      _ = supRayleigh F L := inv_mul_cancel_left₀ hκ2.ne' _
  exact (inv_mul_le_iff₀ hκ2).mp key

/-- Theorem 5 (Theorem A, finite-dimensional / min–max form). If `M` preserves `K`
and `L' = L.map M`, then with `κ = ‖M‖ * ‖M.symm‖`,
`κ⁻² * μ_n(K, L) ≤ μ_n(K, L') ≤ κ² * μ_n(K, L)`. The lower bound is the one-sided
statement applied to `M.symm`, using `K.map M.symm = K` (derived from
`K.map M = K`) and `L'.map M.symm = L`. -/
theorem minMaxRung_map_bounds (M : E ≃L[𝕜] E) {K L : Submodule 𝕜 E} {n : ℕ}
    (hK : K.map (M.toLinearEquiv : E →ₗ[𝕜] E) = K)
    (hn : n + 1 ≤ Module.finrank 𝕜 K) :
    (‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖)⁻¹ ^ 2 * minMaxRung n K L
        ≤ minMaxRung n K (L.map (M.toLinearEquiv : E →ₗ[𝕜] E))
      ∧ minMaxRung n K (L.map (M.toLinearEquiv : E →ₗ[𝕜] E))
        ≤ (‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖) ^ 2 * minMaxRung n K L := by
  refine ⟨?_, minMaxRung_map_le M hK hn⟩
  -- `M.symm` also preserves `K`.
  have hKsymm : K.map ((M.symm).toLinearEquiv : E →ₗ[𝕜] E) = K := by
    apply le_antisymm
    · intro y hy
      obtain ⟨x, hxK, rfl⟩ := hy
      have hxK' : x ∈ K.map (M.toLinearEquiv : E →ₗ[𝕜] E) := hK.symm ▸ hxK
      obtain ⟨z, hzK, hz⟩ := hxK'
      have hxz : M.symm x = z := by
        rw [← hz]
        simp
      show M.symm x ∈ K
      rw [hxz]
      exact hzK
    · intro y hy
      refine ⟨M y, ?_, by simp⟩
      have hMy : M y ∈ K.map (M.toLinearEquiv : E →ₗ[𝕜] E) := ⟨y, hy, rfl⟩
      rwa [hK] at hMy
  -- `L'.map M.symm = L`.
  have hLsymm : (L.map (M.toLinearEquiv : E →ₗ[𝕜] E)).map
        ((M.symm).toLinearEquiv : E →ₗ[𝕜] E) = L := by
    apply le_antisymm
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨l, hlL, rfl⟩ := hz
      simpa using hlL
    · intro y hy
      exact ⟨M y, ⟨y, hy, rfl⟩, by simp⟩
  have h := minMaxRung_map_le M.symm (K := K)
    (L := L.map (M.toLinearEquiv : E →ₗ[𝕜] E)) hKsymm hn
  rw [hLsymm] at h
  simp only [ContinuousLinearEquiv.symm_symm] at h
  -- `h : μ_n(K, L) ≤ (‖M.symm‖ * ‖M‖)^2 * μ_n(K, L')`; rearrange.
  obtain ⟨F₀, _hF₀K, hF₀⟩ := exists_submodule_le_finrank_eq K hn
  obtain ⟨x₀, _hx₀F, hx₀⟩ := exists_nonzero_mem_of_finrank_eq F₀ hF₀
  obtain ⟨ha_pos, hb_pos⟩ := norm_pos_of_ne_zero M hx₀
  have hκ : (0 : ℝ) < ‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖ :=
    mul_pos ha_pos hb_pos
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos hκ 2)]
  calc minMaxRung n K L
      ≤ (‖(M.symm : E →L[𝕜] E)‖ * ‖(M : E →L[𝕜] E)‖) ^ 2
          * minMaxRung n K (L.map (M.toLinearEquiv : E →ₗ[𝕜] E)) := h
    _ = (‖(M : E →L[𝕜] E)‖ * ‖(M.symm : E →L[𝕜] E)‖) ^ 2
          * minMaxRung n K (L.map (M.toLinearEquiv : E →ₗ[𝕜] E)) := by ring

#print axioms infDist_map_bounds
#print axioms rayleighQuotient_map_bounds
#print axioms minMaxRung_map_bounds

end GppLowerBoundTheoremA
