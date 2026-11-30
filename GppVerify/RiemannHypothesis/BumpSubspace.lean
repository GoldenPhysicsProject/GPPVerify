import GppVerify.RiemannHypothesis.HlowMinMax
import GppVerify.RiemannHypothesis.BNformUpper

/-!
# An `n`-dimensional subspace of the test domain with an exact derivative bound

`n` translates of one smooth bump, scaled to width `L/n`, with disjoint supports inside `[−L/2, L/2]`.
Their span `V` is `n`-dimensional and orthogonal, and for `f ∈ V`
`‖f′‖² ≤ (C n / L)² ‖f‖²`, with `C² = ∫ φ′² / ∫ φ²` for the base bump `φ` (`ContDiffBump 0`, radii `1/4`,
`1/2`). No approximation argument: the family lies in the domain `testDomain L` itself.
-/

open MeasureTheory Set GppMinMax GppHlow
open scoped ContDiff

noncomputable section

namespace GppBump

/-- The base bump: smooth, supported in `(−1/2, 1/2)`, equal to `1` on `[−1/4, 1/4]`. -/
def φ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem φ_contDiff : ContDiff ℝ ∞ φ := φ.contDiff
theorem φ_support : Function.support φ = Metric.ball (0 : ℝ) (1 / 2) := φ.support_eq
theorem φ_compact : HasCompactSupport φ := φ.hasCompactSupport
theorem φ_zero : φ 0 = 1 := φ.one_of_mem_closedBall (by simpa using φ.rIn_pos.le)

variable (L : ℝ) (n : ℕ)

/-- The affine rescaling for the `k`-th slot: `s_k(x) = n x / L − (k + 1/2 − n/2)`. -/
def slot (k : Fin n) (x : ℝ) : ℝ := n * x / L - ((k : ℝ) + 1 / 2 - n / 2)

/-- The `k`-th bump `b_k(x) = φ(s_k(x))`. -/
def bump (k : Fin n) (x : ℝ) : ℝ := φ (slot L n k x)

theorem bump_contDiff (k : Fin n) : ContDiff ℝ ∞ (bump L n k) := by
  unfold bump slot
  exact φ_contDiff.comp (by fun_prop)

/-- `b_k` is supported in the open interval `(−L/2 + kL/n, −L/2 + (k+1)L/n)`. -/
theorem bump_eq_zero (hL : 0 < L) (hn : 1 ≤ n) (k : Fin n) {x : ℝ}
    (hx : ¬ (-(L / 2) + k * L / n < x ∧ x < -(L / 2) + (k + 1) * L / n)) : bump L n k x = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra h
  have hmem : slot L n k x ∈ Function.support φ := h
  rw [φ_support, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hmem
  apply hx
  unfold slot at hmem
  obtain ⟨h1, h2⟩ := hmem
  constructor
  · have : -(L / 2) + k * L / n < x := by
      have h3 : (k + 1 / 2 - n / 2 : ℝ) - 1 / 2 < n * x / L := by linarith
      have h4 : ((k : ℝ) - n / 2) * L / n < x := by
        rw [div_lt_iff₀ hn'] ; rw [lt_div_iff₀ hL] at h3
        nlinarith
      have e : -(L / 2) + k * L / n = ((k : ℝ) - n / 2) * L / n := by field_simp; ring
      linarith
    exact this
  · have h3 : n * x / L < (k + 1 / 2 - n / 2 : ℝ) + 1 / 2 := by linarith
    rw [div_lt_iff₀ hL] at h3
    have e : -(L / 2) + (k + 1) * L / n = ((k : ℝ) + 1 - n / 2) * L / n := by field_simp; ring
    rw [e, lt_div_iff₀ hn']
    nlinarith


/-- The open interval of the `k`-th slot lies inside `(−L/2, L/2)`. -/
theorem slot_interval_sub (hL : 0 < L) (hn : 1 ≤ n) (k : Fin n) {x : ℝ}
    (hx : -(L / 2) + k * L / n < x ∧ x < -(L / 2) + (k + 1) * L / n) : |x| < L / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [abs_lt]
  constructor
  · have : 0 ≤ (k : ℝ) * L / n := by positivity
    linarith [hx.1]
  · have : ((k : ℝ) + 1) * L / n ≤ L := by
      rw [div_le_iff₀ hn']; nlinarith
    linarith [hx.2]

theorem bump_vanish (hL : 0 < L) (hn : 1 ≤ n) (k : Fin n) :
    ∀ y : ℝ, L / 2 < |y| → bump L n k y = 0 := by
  intro y hy
  refine bump_eq_zero L n hL hn k fun hxy => ?_
  have := slot_interval_sub L n hL hn k hxy
  linarith

theorem bump_mem (hL : 0 < L) (hn : 1 ≤ n) (k : Fin n) : bump L n k ∈ testDomain L := by
  refine ⟨bump_contDiff L n k, ?_, bump_vanish L n hL hn k⟩
  refine HasCompactSupport.intro (isCompact_Icc (a := -(L / 2)) (b := L / 2)) fun x hx => ?_
  apply bump_vanish L n hL hn k
  simp only [mem_Icc, not_and_or, not_le] at hx
  rw [lt_abs]
  rcases hx with h | h
  · right; linarith
  · left; exact h

/-- Distinct bumps have disjoint supports: `b_i b_j = 0` pointwise. -/
theorem bump_mul_eq_zero (hL : 0 < L) (hn : 1 ≤ n) {i j : Fin n} (hij : i ≠ j) (x : ℝ) :
    bump L n i x * bump L n j x = 0 := by
  by_contra h
  have hi : bump L n i x ≠ 0 := left_ne_zero_of_mul h
  have hj : bump L n j x ≠ 0 := right_ne_zero_of_mul h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hxi : -(L / 2) + i * L / n < x ∧ x < -(L / 2) + (i + 1) * L / n := by
    by_contra hh; exact hi (bump_eq_zero L n hL hn i hh)
  have hxj : -(L / 2) + j * L / n < x ∧ x < -(L / 2) + (j + 1) * L / n := by
    by_contra hh; exact hj (bump_eq_zero L n hL hn j hh)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    have h2 : ((i : ℝ) + 1) * L / n ≤ j * L / n :=
      div_le_div_of_nonneg_right (by nlinarith) hn'.le
    linarith [hxi.2, hxj.1]
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    have h2 : ((j : ℝ) + 1) * L / n ≤ i * L / n :=
      div_le_div_of_nonneg_right (by nlinarith) hn'.le
    linarith [hxj.2, hxi.1]


/-- `Φ = ∫ φ²` and `Ψ = ∫ (φ′)²` for the base bump. -/
def Phi : ℝ := ∫ x : ℝ, φ x ^ 2
def Psi : ℝ := ∫ x : ℝ, deriv φ x ^ 2

theorem φ_continuous : Continuous φ := φ.continuous

theorem deriv_φ_contDiff : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 φ_contDiff).2

theorem deriv_φ_compact : HasCompactSupport (deriv φ) := φ_compact.deriv

theorem φ_rIn : φ.rIn = 1 / 4 := rfl

theorem sq_compact {f : ℝ → ℝ} (hf : HasCompactSupport f) : HasCompactSupport fun x => f x ^ 2 := by
  exact hf.comp_left (g := fun y : ℝ => y ^ 2) (by simp)

theorem integrable_φ_sq : Integrable (fun x : ℝ => φ x ^ 2) :=
  (φ_continuous.pow 2).integrable_of_hasCompactSupport (sq_compact φ_compact)

theorem integrable_dφ_sq : Integrable (fun x : ℝ => deriv φ x ^ 2) :=
  (deriv_φ_contDiff.continuous.pow 2).integrable_of_hasCompactSupport (sq_compact deriv_φ_compact)

theorem Phi_pos : 0 < Phi := by
  unfold Phi
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) integrable_φ_sq]
  have hsub : Metric.ball (0 : ℝ) (1 / 4) ⊆ Function.support fun x : ℝ => φ x ^ 2 := by
    intro x hx
    have hx' : x ∈ Metric.closedBall (0 : ℝ) φ.rIn := by
      rw [φ_rIn]; exact Metric.ball_subset_closedBall hx
    have h1 : φ x = 1 := φ.one_of_mem_closedBall hx'
    simp [Function.mem_support, h1]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : ℝ) (by norm_num)) (measure_mono hsub)

theorem Psi_nonneg : 0 ≤ Psi := integral_nonneg fun x => sq_nonneg _

/-- Affine change of variables: `∫ h(a x − c) = a⁻¹ ∫ h` for `a > 0`. -/
theorem integral_affine (h : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ x : ℝ, h (a * x - c) = a⁻¹ * ∫ x : ℝ, h x := by
  have e : ∀ x : ℝ, h (a * x - c) = (fun y => h (a * y)) (x - c / a) := fun x => by
    simp only; congr 1; field_simp
  simp_rw [e]
  rw [integral_sub_right_eq_self (fun y => h (a * y)) (c / a),
    MeasureTheory.Measure.integral_comp_mul_left h a, abs_of_pos (inv_pos.2 ha), smul_eq_mul]


theorem slot_eq (hL : 0 < L) (k : Fin n) (x : ℝ) :
    slot L n k x = (n / L) * x - ((k : ℝ) + 1 / 2 - n / 2) := by
  unfold slot; ring

theorem φ_differentiable : Differentiable ℝ φ := φ_contDiff.differentiable (by simp)

/-- `∫ b_k² = (L/n) Φ`. -/
theorem integral_bump_sq (hL : 0 < L) (hn : 1 ≤ n) (k : Fin n) :
    ∫ x : ℝ, bump L n k x ^ 2 = (L / n) * Phi := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < (n : ℝ) / L := div_pos hn' hL
  have h := integral_affine (fun y => φ y ^ 2) ha ((k : ℝ) + 1 / 2 - n / 2)
  have e : ∀ x : ℝ, bump L n k x ^ 2 = (fun y => φ y ^ 2) ((n / L) * x - ((k : ℝ) + 1 / 2 - n / 2)) := by
    intro x; unfold bump; rw [slot_eq L n hL k x]
  simp_rw [e]
  rw [h]
  unfold Phi
  field_simp

/-- The derivative of a bump. -/
theorem deriv_bump (hL : 0 < L) (k : Fin n) (x : ℝ) :
    deriv (bump L n k) x = (n / L) * deriv φ (slot L n k x) := by
  have h2 : HasDerivAt (fun y : ℝ => (n / L) * y - ((k : ℝ) + 1 / 2 - n / 2)) (n / L) x := by
    simpa using ((hasDerivAt_id x).const_mul ((n : ℝ) / L)).sub_const ((k : ℝ) + 1 / 2 - n / 2)
  have h1 := (φ_differentiable (slot L n k x)).hasDerivAt
  have hc : HasDerivAt (bump L n k) (deriv φ (slot L n k x) * (n / L)) x := by
    have e : bump L n k = fun y => φ ((n / L) * y - ((k : ℝ) + 1 / 2 - n / 2)) := by
      funext y; unfold bump; rw [slot_eq L n hL k y]
    rw [e]
    have h1' : HasDerivAt φ (deriv φ ((n / L) * x - ((k : ℝ) + 1 / 2 - n / 2)))
        ((n / L) * x - ((k : ℝ) + 1 / 2 - n / 2)) := by
      rw [← slot_eq L n hL k x]; exact h1
    have := h1'.comp x h2
    rw [slot_eq L n hL k x]
    exact this
  rw [hc.deriv]; ring

/-- `∫ (b_k′)² = (n/L) Ψ`. -/
theorem integral_deriv_bump_sq (hL : 0 < L) (hn : 1 ≤ n) (k : Fin n) :
    ∫ x : ℝ, deriv (bump L n k) x ^ 2 = (n / L) * Psi := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < (n : ℝ) / L := div_pos hn' hL
  have h := integral_affine (fun y => deriv φ y ^ 2) ha ((k : ℝ) + 1 / 2 - n / 2)
  have e : ∀ x : ℝ, deriv (bump L n k) x ^ 2 =
      ((n / L) ^ 2) * ((fun y => deriv φ y ^ 2) ((n / L) * x - ((k : ℝ) + 1 / 2 - n / 2))) := by
    intro x; rw [deriv_bump L n hL k x, slot_eq L n hL k x]; ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, h]
  unfold Psi
  field_simp


theorem bump_nonneg (k : Fin n) (x : ℝ) : 0 ≤ bump L n k x := φ.nonneg

/-- A nonnegative smooth function has zero derivative where it vanishes (global minimum). -/
theorem deriv_eq_zero_of_eq_zero {f : ℝ → ℝ} (hnn : ∀ x, 0 ≤ f x) {x : ℝ} (hx : f x = 0) :
    deriv f x = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by rw [hx]; exact hnn y)

theorem deriv_bump_mul_eq_zero (hL : 0 < L) (hn : 1 ≤ n) {i j : Fin n} (hij : i ≠ j) (x : ℝ) :
    deriv (bump L n i) x * deriv (bump L n j) x = 0 := by
  have h := bump_mul_eq_zero L n hL hn hij x
  rcases mul_eq_zero.1 h with h | h
  · rw [deriv_eq_zero_of_eq_zero (bump_nonneg L n i) h, zero_mul]
  · rw [deriv_eq_zero_of_eq_zero (bump_nonneg L n j) h, mul_zero]

/-- If `a_i a_j = 0` for `i ≠ j`, then `(Σ a)² = Σ a²`. -/
theorem sq_sum_of_mul_eq_zero {a : Fin n → ℝ} (h : ∀ i j, i ≠ j → a i * a j = 0) :
    (∑ k, a k) ^ 2 = ∑ k, a k ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => h i j (Ne.symm hj)) (fun h => absurd (Finset.mem_univ i) h),
    sq]

/-- The combination `Σ c_k b_k`. -/
def combo (c : Fin n → ℝ) (x : ℝ) : ℝ := ∑ k, c k * bump L n k x

theorem combo_contDiff (c : Fin n → ℝ) : ContDiff ℝ ∞ (combo L n c) := by
  unfold combo
  exact ContDiff.sum fun k _ => contDiff_const.mul (bump_contDiff L n k)

theorem deriv_combo (c : Fin n → ℝ) (x : ℝ) :
    deriv (combo L n c) x = ∑ k, c k * deriv (bump L n k) x := by
  unfold combo
  rw [deriv_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    exact deriv_const_mul _ ((bump_contDiff L n k).differentiable (by simp) x)
  · intro k _
    exact ((bump_contDiff L n k).differentiable (by simp) x).const_mul _


theorem bump_compact (hL : 0 < L) (hn : 1 ≤ n) (k : Fin n) : HasCompactSupport (bump L n k) :=
  (bump_mem L n hL hn k).2.1

theorem integrable_bump_sq (hL : 0 < L) (hn : 1 ≤ n) (k : Fin n) :
    Integrable (fun x : ℝ => bump L n k x ^ 2) :=
  ((bump_contDiff L n k).continuous.pow 2).integrable_of_hasCompactSupport
    (sq_compact (bump_compact L n hL hn k))

theorem integrable_deriv_bump_sq (hL : 0 < L) (hn : 1 ≤ n) (k : Fin n) :
    Integrable (fun x : ℝ => deriv (bump L n k) x ^ 2) :=
  (((contDiff_infty_iff_deriv.1 (bump_contDiff L n k)).2).continuous.pow 2
    ).integrable_of_hasCompactSupport (sq_compact (bump_compact L n hL hn k).deriv)

theorem integral_combo_sq (hL : 0 < L) (hn : 1 ≤ n) (c : Fin n → ℝ) :
    ∫ x : ℝ, combo L n c x ^ 2 = (L / n) * Phi * ∑ k, c k ^ 2 := by
  have hpt : ∀ x : ℝ, combo L n c x ^ 2 = ∑ k, c k ^ 2 * bump L n k x ^ 2 := by
    intro x
    unfold combo
    rw [sq_sum_of_mul_eq_zero]
    · exact Finset.sum_congr rfl fun k _ => by ring
    · intro i j hij
      have := bump_mul_eq_zero L n hL hn hij x
      calc c i * bump L n i x * (c j * bump L n j x) = c i * c j * (bump L n i x * bump L n j x) := by ring
        _ = 0 := by rw [this, mul_zero]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ => (integrable_bump_sq L n hL hn k).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul, integral_bump_sq L n hL hn]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem integral_deriv_combo_sq (hL : 0 < L) (hn : 1 ≤ n) (c : Fin n → ℝ) :
    ∫ x : ℝ, deriv (combo L n c) x ^ 2 = (n / L) * Psi * ∑ k, c k ^ 2 := by
  have hpt : ∀ x : ℝ, deriv (combo L n c) x ^ 2 = ∑ k, c k ^ 2 * deriv (bump L n k) x ^ 2 := by
    intro x
    rw [deriv_combo]
    rw [sq_sum_of_mul_eq_zero]
    · exact Finset.sum_congr rfl fun k _ => by ring
    · intro i j hij
      have := deriv_bump_mul_eq_zero L n hL hn hij x
      calc c i * deriv (bump L n i) x * (c j * deriv (bump L n j) x) =
          c i * c j * (deriv (bump L n i) x * deriv (bump L n j) x) := by ring
        _ = 0 := by rw [this, mul_zero]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ => (integrable_deriv_bump_sq L n hL hn k).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul, integral_deriv_bump_sq L n hL hn]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- The bump constant `C_φ = √(Ψ/Φ) + 1 > 0`. -/
def Cbump : ℝ := Real.sqrt (Psi / Phi) + 1

theorem Cbump_pos : 0 < Cbump := by unfold Cbump; positivity

theorem Psi_le : Psi ≤ Cbump ^ 2 * Phi := by
  have h1 : Psi / Phi ≤ Cbump ^ 2 := by
    unfold Cbump
    have := Real.sq_sqrt (div_nonneg Psi_nonneg Phi_pos.le)
    nlinarith [Real.sqrt_nonneg (Psi / Phi)]
  rwa [div_le_iff₀ Phi_pos] at h1

/-- **The exact derivative bound on the span:** `‖f′‖² ≤ (C n / L)² ‖f‖²`. -/
theorem combo_deriv_bound (hL : 0 < L) (hn : 1 ≤ n) (c : Fin n → ℝ) :
    ∫ x : ℝ, deriv (combo L n c) x ^ 2 ≤ ((n / L) * Cbump) ^ 2 * ∫ x : ℝ, combo L n c x ^ 2 := by
  rw [integral_deriv_combo_sq L n hL hn, integral_combo_sq L n hL hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : 0 ≤ ∑ k, c k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have e : ((n : ℝ) / L * Cbump) ^ 2 * ((L / n) * Phi * ∑ k, c k ^ 2) =
      (n / L) * (Cbump ^ 2 * Phi) * ∑ k, c k ^ 2 := by field_simp
  rw [e]
  have h2 : (n / L) * Psi ≤ (n / L) * (Cbump ^ 2 * Phi) :=
    mul_le_mul_of_nonneg_left Psi_le (div_pos hn' hL).le
  exact mul_le_mul_of_nonneg_right h2 hS

end GppBump
