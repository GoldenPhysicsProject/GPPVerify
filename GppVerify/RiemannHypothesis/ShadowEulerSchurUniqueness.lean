import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import GppVerify.RiemannHypothesis.CasimirRiemannHypothesis

/-!
# Shadow Euler coordinates: Schur complement and analytic uniqueness

Source: Daniel Toupin, *The Shadow Euler Identity* (September 2026 revision),
the parallel-sum identity and the Shadow-Euler uniqueness-set theorem.

For fixed `k ≥ 1` the Shadow Euler evaluation points are

  `s_{k,N} = kN / (k + N)`,   `u_{k,N} = (s_{k,N} − 1/2)²`,   `N = 2, 3, …`.

This module proves, at exact scope:

* `shadowEulerS_eq_parallel_sum`: `s_{k,N}` is the scalar Schur-complement
  (parallel-sum) stiffness: it is the minimum of `k x² + N y²` subject to
  `x + y = 1`, attained at the explicit split. This reuses the parallel-sum
  energy identity already in `CasimirRiemannHypothesis`.
* `shadowEulerU_eq_quarter_sub_casimir`: `u_{k,N} = 1/4 − s_{k,N}(1 − s_{k,N})`,
  the centered-square / Casimir relation at these points.
* `shadowEulerS_strictMonoOn`, `shadowEulerU_strictMonoOn`: both sequences are
  strictly increasing in `N` (for `N ≥ 2`), hence the `u_{k,N}` are distinct.
* `tendsto_shadowEulerS`, `tendsto_shadowEulerU`: `s_{k,N} → k` and
  `u_{k,N} → (k − 1/2)²`, an interior accumulation point.
* `eq_of_agree_on_shadowEulerU`: **the uniqueness theorem.** Two entire
  functions that agree at every `u_{k,N}` (`N ≥ 2`, one fixed `k ≥ 1`) are
  equal everywhere, by Mathlib's identity theorem for analytic functions.

Scope: this is the discrete-identification step only. It says a candidate
determinant need only be matched to the completed-zeta response on one
Shadow Euler family to be identified with it everywhere. Constructing a
positive trace-class operator whose determinant matches on that family is
the remaining input; nothing here assumes or proves RH.
-/

namespace GppShadowEulerSchurUniqueness

open Filter Topology

/-- The Shadow Euler evaluation point `s_{k,N} = kN / (k + N)`. -/
noncomputable def shadowEulerS (k : ℝ) (N : ℕ) : ℝ := k * N / (k + N)

/-- The centered square `u_{k,N} = (s_{k,N} − 1/2)²`. -/
noncomputable def shadowEulerU (k : ℝ) (N : ℕ) : ℝ := (shadowEulerS k N - 1 / 2) ^ 2

/-- `s_{k,N} = k − k² / (k + N)`: the defect from the limit is explicit. -/
theorem shadowEulerS_eq_sub (k : ℝ) (N : ℕ) (hkN : k + N ≠ 0) :
    shadowEulerS k N = k - k ^ 2 / (k + N) := by
  rw [shadowEulerS]; field_simp; ring

/-- The centered square is `1/4` minus the Casimir `s(1 − s)` at `s_{k,N}`. -/
theorem shadowEulerU_eq_quarter_sub_casimir (k : ℝ) (N : ℕ) :
    shadowEulerU k N = 1 / 4 - shadowEulerS k N * (1 - shadowEulerS k N) := by
  rw [shadowEulerU]; ring

/-- **`s_{k,N}` is a Schur complement.** For positive stiffnesses `k, N`, the
value `s_{k,N}` is the minimum of `k x² + N y²` over splits `x + y = 1`, and
the minimum is attained at `x = N / (k + N)`, `y = k / (k + N)`. -/
theorem shadowEulerS_eq_parallel_sum (k : ℝ) (N : ℕ) (hk : 0 < k) (hN : 2 ≤ N) :
    (∀ x y : ℝ, x + y = 1 → shadowEulerS k N ≤ k * x ^ 2 + N * y ^ 2) ∧
      ∃ x y : ℝ, x + y = 1 ∧ k * x ^ 2 + N * y ^ 2 = shadowEulerS k N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  constructor
  · intro x y hxy
    have h := GppCasimirRH.parallel_sum_lower_bound k N x y 1 hk hN' hxy
    simpa [shadowEulerS] using h
  · obtain ⟨hsum, hval⟩ :=
      GppCasimirRH.parallel_sum_attained k N 1 (by positivity : k + N ≠ 0)
    exact ⟨N / (k + N), k / (k + N), by simpa using hsum, by simpa [shadowEulerS] using hval⟩

/-- For `k ≥ 1` and `N ≥ 2`, the evaluation point lies strictly between the
critical value `1/2` and its limit `k`. -/
theorem shadowEulerS_mem_Ioo (k : ℝ) (N : ℕ) (hk : 1 ≤ k) (hN : 2 ≤ N) :
    1 / 2 < shadowEulerS k N ∧ shadowEulerS k N < k := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hkN : (0 : ℝ) < k + N := by linarith
  constructor
  · rw [shadowEulerS, lt_div_iff₀ hkN]
    nlinarith
  · rw [shadowEulerS_eq_sub k N hkN.ne']
    have : 0 < k ^ 2 / (k + N) := by positivity
    linarith

/-- The increment of `s_{k,N}` in `N`, in closed form. -/
theorem shadowEulerS_sub (k : ℝ) (M N : ℕ) (hkM : k + M ≠ 0) (hkN : k + N ≠ 0) :
    shadowEulerS k M - shadowEulerS k N
      = k ^ 2 * (M - N : ℝ) / ((k + M) * (k + N)) := by
  rw [shadowEulerS, shadowEulerS]; field_simp; ring

/-- `s_{k,N}` is strictly increasing in `N` for `k > 0`. -/
theorem shadowEulerS_strictMonoOn (k : ℝ) (hk : 0 < k) :
    StrictMonoOn (shadowEulerS k) {N : ℕ | 2 ≤ N} := by
  intro N hN M hM hNM
  have hN' : (0 : ℝ) < k + N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hM' : (0 : ℝ) < k + M := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hdiff : 0 < shadowEulerS k M - shadowEulerS k N := by
    rw [shadowEulerS_sub k M N hM'.ne' hN'.ne']
    apply div_pos _ (mul_pos hM' hN')
    apply mul_pos (pow_pos hk 2)
    have : (N : ℝ) < M := by exact_mod_cast hNM
    linarith
  linarith

/-- `u_{k,N}` is strictly increasing in `N ≥ 2` for `k ≥ 1`, because
`s_{k,N}` increases through values above `1/2`. In particular the points
`u_{k,N}` are distinct. -/
theorem shadowEulerU_strictMonoOn (k : ℝ) (hk : 1 ≤ k) :
    StrictMonoOn (shadowEulerU k) {N : ℕ | 2 ≤ N} := by
  intro N hN M hM hNM
  have hs := shadowEulerS_strictMonoOn k (by linarith) hN hM hNM
  have hNhalf := (shadowEulerS_mem_Ioo k N hk hN).1
  rw [shadowEulerU, shadowEulerU]
  nlinarith [hs, hNhalf]

/-- `s_{k,N} → k` as `N → ∞`. -/
theorem tendsto_shadowEulerS (k : ℝ) :
    Tendsto (shadowEulerS k) atTop (𝓝 k) := by
  have hden : Tendsto (fun N : ℕ => k + (N : ℝ)) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop k tendsto_natCast_atTop_atTop
    simpa [add_comm] using h
  have hterm : Tendsto (fun N : ℕ => k ^ 2 / (k + (N : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := k ^ 2)).div_atTop hden
  have h := (tendsto_const_nhds (x := k)).sub hterm
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-k)
  refine Tendsto.congr' ?_ (by simpa using h)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hkN : k + (N : ℝ) ≠ 0 := by linarith
  rw [shadowEulerS_eq_sub k N hkN]

/-- `u_{k,N} → (k − 1/2)²` as `N → ∞`: the Shadow Euler points accumulate at
an interior point. -/
theorem tendsto_shadowEulerU (k : ℝ) :
    Tendsto (shadowEulerU k) atTop (𝓝 ((k - 1 / 2) ^ 2)) := by
  have h := (tendsto_shadowEulerS k).sub_const (1 / 2)
  have h2 := h.pow 2
  show Tendsto (fun N : ℕ => (shadowEulerS k N - 1 / 2) ^ 2) atTop (𝓝 ((k - 1 / 2) ^ 2))
  exact h2

/-- No `u_{k,N}` with `k ≥ 1`, `N ≥ 2` equals the accumulation point
`(k − 1/2)²`; the approach is strict, from below. -/
theorem shadowEulerU_lt_limit (k : ℝ) (N : ℕ) (hk : 1 ≤ k) (hN : 2 ≤ N) :
    shadowEulerU k N < (k - 1 / 2) ^ 2 := by
  obtain ⟨hhalf, hlt⟩ := shadowEulerS_mem_Ioo k N hk hN
  rw [shadowEulerU]
  nlinarith [hhalf, hlt, hk]

/-- **Shadow-Euler uniqueness.** Fix `k ≥ 1`. Two entire functions that agree
at every centered-square point `u_{k,N}`, `N ≥ 2`, are equal everywhere.
Matching a candidate determinant to the completed-zeta response on this one
discrete family therefore identifies it on the whole plane. -/
theorem eq_of_agree_on_shadowEulerU (k : ℝ) (hk : 1 ≤ k) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ N : ℕ, 2 ≤ N → f (shadowEulerU k N : ℂ) = g (shadowEulerU k N : ℂ)) :
    f = g := by
  -- The shifted sequence `N ↦ u_{k,N+2}` in `ℂ`, tending to the limit point.
  have hlim : Tendsto (fun N : ℕ => (shadowEulerU k (N + 2) : ℂ)) atTop
      (𝓝 (((k - 1 / 2) ^ 2 : ℝ) : ℂ)) := by
    have hreal := (tendsto_shadowEulerU k).comp (tendsto_add_atTop_nat 2)
    have hcont := (Complex.continuous_ofReal.tendsto _).comp hreal
    simpa [Function.comp_def] using hcont
  have hne : ∀ᶠ N : ℕ in atTop,
      (shadowEulerU k (N + 2) : ℂ) ≠ (((k - 1 / 2) ^ 2 : ℝ) : ℂ) := by
    filter_upwards with N
    have hlt := shadowEulerU_lt_limit k (N + 2) hk (by omega)
    exact_mod_cast ne_of_lt hlt
  have hwithin : Tendsto (fun N : ℕ => (shadowEulerU k (N + 2) : ℂ)) atTop
      (𝓝[≠] (((k - 1 / 2) ^ 2 : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (hne.mono fun N hN => hN)
  have hfreq : ∃ᶠ z in 𝓝[≠] (((k - 1 / 2) ^ 2 : ℝ) : ℂ), f z = g z := by
    apply hwithin.frequently
    rw [frequently_atTop]
    intro N
    exact ⟨N, le_rfl, h (N + 2) (by omega)⟩
  exact AnalyticOnNhd.eq_of_frequently_eq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg) hfreq

#print axioms shadowEulerS_eq_parallel_sum
#print axioms shadowEulerU_strictMonoOn
#print axioms tendsto_shadowEulerU
#print axioms eq_of_agree_on_shadowEulerU

end GppShadowEulerSchurUniqueness
