import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Real
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Min–max values of a form on a test-function domain (route R1)

Abstract setting, no operator. `D` is a module over a field `𝕜` (the domain of test functions, with
`𝕜 = ℂ` in the application), `q` and `N` are real functions on `D` standing for a quadratic form and
the squared norm, with `N f > 0` for `f ≠ 0`.

**Definitions (the R1 reading, as gated by Touchstone, bridge entry "GATE DECISION: route R1").**

* `mu 𝕜 q N n := inf over n-dimensional subspaces V of D of sup over nonzero f ∈ V of q f / N f`,
  valued in `[0, ∞]` (`ℝ≥0∞`, with `inf ∅ = ∞`);
* `lam 𝕜 k q n := sup over n-dimensional subspaces V of inf over nonzero f ∈ V of k f / q f`.

`mu` is the min–max value of the form `q` on `D`, the quantity that the §§2–3 arguments of the OB-6
spectral audit use. Identifying `mu` with the n-th eigenvalue of the closed operator is the separate
R2 construction (Friedrichs extension, compact resolvent); nothing in this file refers to it.

**Theorems.**

* `mu_mono`, `lam_mono` (M1): monotone in the form;
* `mu_weyl` (M2, in the one-sided form Touchstone pinned): `q₂ ≤ q₁ + T·N` pointwise gives
  `mu q₂ ≤ mu q₁ + T`; `mu_weyl_abs` states the two-sided corollary as two one-sided bounds;
* `mu_le_of_subspace` (M4): any n-dimensional test subspace bounds `mu` above by its sup quotient;
* `lam_inv` and `lam_sandwich` (M3): `lam N q n = (mu q N n)⁻¹` for positive forms, and
  `c·N ≤ k ≤ t·N` gives `c·(mu q N n)⁻¹ ≤ lam k q n ≤ t·(mu q N n)⁻¹`, with `1/∞ = 0`.

No hypothesis beyond positivity of the forms on nonzero vectors; no sorry, no axiom; no zero of `ζ`.
-/

open scoped ENNReal

namespace GppMinMax

variable {𝕜 D : Type*} [Field 𝕜] [AddCommGroup D] [Module 𝕜 D]

/-- The n-dimensional subspaces of `D`. -/
abbrev Sub (𝕜 D : Type*) [Field 𝕜] [AddCommGroup D] [Module 𝕜 D] (n : ℕ) :=
  {V : Submodule 𝕜 D // Module.finrank 𝕜 V = n}

/-- The nonzero vectors of a subspace. -/
abbrev NZ (V : Submodule 𝕜 D) := {f : D // f ∈ V ∧ f ≠ 0}

/-- **Min–max value** `inf_V sup_{f ∈ V∖0} q f / N f`. -/
noncomputable def mu (𝕜 : Type*) [Field 𝕜] {D : Type*} [AddCommGroup D] [Module 𝕜 D]
    (q N : D → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ V : Sub 𝕜 D n, ⨆ f : NZ V.1, ENNReal.ofReal (q f / N f)

/-- **Max–min value** `sup_V inf_{f ∈ V∖0} k f / q f`. -/
noncomputable def lam (𝕜 : Type*) [Field 𝕜] {D : Type*} [AddCommGroup D] [Module 𝕜 D]
    (k q : D → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ V : Sub 𝕜 D n, ⨅ f : NZ V.1, ENNReal.ofReal (k f / q f)

/-! ### (M1) Monotonicity -/

theorem mu_mono {q₁ q₂ N : D → ℝ} (h : ∀ f, f ≠ 0 → q₁ f ≤ q₂ f) (hN : ∀ f, f ≠ 0 → 0 < N f)
    (n : ℕ) : mu 𝕜 q₁ N n ≤ mu 𝕜 q₂ N n :=
  iInf_mono fun _ => iSup_mono fun f =>
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h f f.2.2) (hN f f.2.2).le)

theorem lam_mono {k₁ k₂ q : D → ℝ} (h : ∀ f, f ≠ 0 → k₁ f ≤ k₂ f) (hq : ∀ f, f ≠ 0 → 0 < q f)
    (n : ℕ) : lam 𝕜 k₁ q n ≤ lam 𝕜 k₂ q n :=
  iSup_mono fun _ => iInf_mono fun f =>
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h f f.2.2) (hq f f.2.2).le)

/-! ### (M2) Weyl, in the one-sided form -/

/-- **Weyl (one-sided).** If `q₂ ≤ q₁ + T N` on nonzero vectors, then `mu q₂ ≤ mu q₁ + T`. -/
theorem mu_weyl {q₁ q₂ N : D → ℝ} {T : ℝ} (h : ∀ f, f ≠ 0 → q₂ f ≤ q₁ f + T * N f)
    (hN : ∀ f, f ≠ 0 → 0 < N f) (n : ℕ) :
    mu 𝕜 q₂ N n ≤ mu 𝕜 q₁ N n + ENNReal.ofReal T := by
  unfold mu
  rw [ENNReal.iInf_add]
  refine iInf_mono fun V => ?_
  refine iSup_le fun f => ?_
  have hf : q₂ f / N f ≤ q₁ f / N f + T := by
    have := h f f.2.2
    have hN' := hN f f.2.2
    rw [div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne']
    exact this
  calc ENNReal.ofReal (q₂ f / N f) ≤ ENNReal.ofReal (q₁ f / N f + T) :=
        ENNReal.ofReal_le_ofReal hf
    _ ≤ ENNReal.ofReal (q₁ f / N f) + ENNReal.ofReal T := ENNReal.ofReal_add_le
    _ ≤ (⨆ g : NZ V.1, ENNReal.ofReal (q₁ g / N g)) + ENNReal.ofReal T :=
        add_le_add_left (le_iSup (fun g : NZ V.1 => ENNReal.ofReal (q₁ g / N g)) f) _

/-- **Weyl, two-sided hypothesis, two one-sided conclusions.** If `|q₁ − q₂| ≤ T N`, each of the two
min–max values is bounded by the other plus `T`. -/
theorem mu_weyl_abs {q₁ q₂ N : D → ℝ} {T : ℝ} (h : ∀ f, f ≠ 0 → |q₁ f - q₂ f| ≤ T * N f)
    (hN : ∀ f, f ≠ 0 → 0 < N f) (n : ℕ) :
    mu 𝕜 q₂ N n ≤ mu 𝕜 q₁ N n + ENNReal.ofReal T ∧
      mu 𝕜 q₁ N n ≤ mu 𝕜 q₂ N n + ENNReal.ofReal T :=
  ⟨mu_weyl (fun f hf => by linarith [(abs_le.1 (h f hf)).1]) hN n,
   mu_weyl (fun f hf => by linarith [(abs_le.1 (h f hf)).2]) hN n⟩

/-! ### (M4) A test subspace bounds `mu` above -/

theorem mu_le_of_subspace {q N : D → ℝ} {n : ℕ} (V : Submodule 𝕜 D)
    (hV : Module.finrank 𝕜 V = n) :
    mu 𝕜 q N n ≤ ⨆ f : NZ V, ENNReal.ofReal (q f / N f) :=
  iInf_le (fun W : Sub 𝕜 D n => ⨆ f : NZ W.1, ENNReal.ofReal (q f / N f)) ⟨V, hV⟩

/-! ### (M3) Reciprocal identity and sandwich -/

/-- **Reciprocal identity.** For positive forms, `lam N q n = (mu q N n)⁻¹` (with `∞⁻¹ = 0`). -/
theorem lam_inv {q N : D → ℝ} (hq : ∀ f, f ≠ 0 → 0 < q f) (hN : ∀ f, f ≠ 0 → 0 < N f) (n : ℕ) :
    lam 𝕜 N q n = (mu 𝕜 q N n)⁻¹ := by
  unfold lam mu
  rw [ENNReal.inv_iInf]
  refine iSup_congr fun V => ?_
  rw [ENNReal.inv_iSup]
  refine iInf_congr fun f => ?_
  have hpos : 0 < q f / N f := div_pos (hq f f.2.2) (hN f f.2.2)
  rw [← ENNReal.ofReal_inv_of_pos hpos, inv_div]

/-- Scaling: `lam (a · g) q = a · lam g q` for `a > 0`. -/
theorem lam_smul {g q : D → ℝ} {a : ℝ} (ha : 0 < a) (n : ℕ) :
    lam 𝕜 (fun f => a * g f) q n = ENNReal.ofReal a * lam 𝕜 g q n := by
  unfold lam
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun V => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using ha) ENNReal.ofReal_ne_top]
  refine iInf_congr fun f => ?_
  rw [mul_div_assoc, ENNReal.ofReal_mul ha.le]

/-- **Sandwich.** If `c N ≤ k ≤ t N` on nonzero vectors (`0 < c`, `0 < t`) and `q, N` are positive,
then `c · (mu q N n)⁻¹ ≤ lam k q n ≤ t · (mu q N n)⁻¹`. -/
theorem lam_sandwich {k q N : D → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hk : ∀ f, f ≠ 0 → c * N f ≤ k f ∧ k f ≤ t * N f) (hq : ∀ f, f ≠ 0 → 0 < q f)
    (hN : ∀ f, f ≠ 0 → 0 < N f) (n : ℕ) :
    ENNReal.ofReal c * (mu 𝕜 q N n)⁻¹ ≤ lam 𝕜 k q n ∧
      lam 𝕜 k q n ≤ ENNReal.ofReal t * (mu 𝕜 q N n)⁻¹ := by
  rw [← lam_inv hq hN n]
  constructor
  · rw [← lam_smul hc]
    exact lam_mono (fun f hf => (hk f hf).1) hq n
  · rw [← lam_smul ht]
    exact lam_mono (fun f hf => (hk f hf).2) hq n

end GppMinMax

#print axioms GppMinMax.mu_weyl
#print axioms GppMinMax.mu_weyl_abs
#print axioms GppMinMax.lam_inv
#print axioms GppMinMax.lam_sandwich
