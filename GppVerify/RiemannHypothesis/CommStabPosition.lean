/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.AlphaHalfShift
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Position–dilation commutator, layer 1: the position relation and `[T_{p,α}, U] = (log p) T_{p,α}`

On `L²(ℝ)` the position operator `(U f)(u) = u f(u)` is unbounded with domain
`Dom(U) = {f : u f ∈ L²}`. It is encoded here as the relation `HasPos f g`
("`f ∈ Dom(U)` and `U f = g`"): `g =ᵐ u ↦ u · f(u)`.

This module proves

* `HasPos` is linear (zero, add, smul, finite sums), functional, and closed under `L²`-limits
  of pairs (graph-norm closedness of `U`);
* the commutator `T_{p,α} U f − U T_{p,α} f = (log p) T_{p,α} f` for `f ∈ Dom(U)`, in the form
  `HasPos f g → HasPos (T f) (T g − (log p) T f)`;
* its iterate `HasPos f g → HasPos (T^k f) (T^k (g − k (log p) f))`.
-/

noncomputable section

namespace GppCommStabPosition

open MeasureTheory GppAlphaHalfShift Filter Topology

/-- `HasPos f g`: `f` lies in the domain of the position operator and `U f = g`. -/
def HasPos (f g : L2R) : Prop :=
  (g : ℝ → ℂ) =ᵐ[volume] fun u => (u : ℂ) * (f : ℝ → ℂ) u

theorem HasPos.unique {f g g' : L2R} (h : HasPos f g) (h' : HasPos f g') : g = g' := by
  refine Lp.ext ?_
  filter_upwards [h, h'] with u e1 e2
  rw [e1, e2]

theorem hasPos_zero : HasPos 0 0 := by
  unfold HasPos
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u hu
  simp

theorem HasPos.add {f g f' g' : L2R} (h : HasPos f g) (h' : HasPos f' g') :
    HasPos (f + f') (g + g') := by
  unfold HasPos at *
  filter_upwards [h, h', Lp.coeFn_add f f', Lp.coeFn_add g g'] with u e1 e2 e3 e4
  rw [e4, e3]
  simp only [Pi.add_apply, e1, e2]
  ring

theorem HasPos.smul (c : ℂ) {f g : L2R} (h : HasPos f g) : HasPos (c • f) (c • g) := by
  unfold HasPos at *
  filter_upwards [h, Lp.coeFn_smul c f, Lp.coeFn_smul c g] with u e1 e2 e3
  rw [e3, e2]
  simp only [Pi.smul_apply, e1, smul_eq_mul]
  ring

theorem HasPos.sub {f g f' g' : L2R} (h : HasPos f g) (h' : HasPos f' g') :
    HasPos (f - f') (g - g') := by
  have := h.add (h'.smul (-1))
  simpa [sub_eq_add_neg] using this

theorem HasPos.sum {ι : Type*} (s : Finset ι) (F G : ι → L2R)
    (h : ∀ i ∈ s, HasPos (F i) (G i)) : HasPos (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPos_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Graph-norm closedness: if `f_n → f`, `g_n → g` in `L²` and `HasPos f_n g_n`, then
`HasPos f g`. -/
theorem HasPos.of_tendsto {f g : L2R} {F G : ℕ → L2R}
    (hF : Tendsto F atTop (𝓝 f)) (hG : Tendsto G atTop (𝓝 g))
    (h : ∀ n, HasPos (F n) (G n)) : HasPos f g := by
  have hFm : TendstoInMeasure volume (fun n => (F n : ℝ → ℂ)) atTop (f : ℝ → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hF
  obtain ⟨ns, hns, hae⟩ := hFm.exists_seq_tendsto_ae
  have hG' : Tendsto (fun i => G (ns i)) atTop (𝓝 g) := hG.comp hns.tendsto_atTop
  have hGm : TendstoInMeasure volume (fun i => (G (ns i) : ℝ → ℂ)) atTop (g : ℝ → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hG'
  obtain ⟨ms, hms, hae'⟩ := hGm.exists_seq_tendsto_ae
  have hall : ∀ᵐ u : ℝ ∂volume, ∀ n, (G n : ℝ → ℂ) u = (u : ℂ) * (F n : ℝ → ℂ) u :=
    ae_all_iff.mpr h
  filter_upwards [hae, hae', hall] with u h1 h2 h3
  have h1' : Tendsto (fun i => (F (ns (ms i)) : ℝ → ℂ) u) atTop (𝓝 ((f : ℝ → ℂ) u)) :=
    h1.comp hms.tendsto_atTop
  have h4 : Tendsto (fun i => (G (ns (ms i)) : ℝ → ℂ) u) atTop
      (𝓝 ((u : ℂ) * (f : ℝ → ℂ) u)) := by
    have := h1'.const_mul (u : ℂ)
    simpa [h3] using this
  exact tendsto_nhds_unique h2 h4

theorem spread_ae (α : ℝ) (p : ℕ+) (f : L2R) :
    (spread α p f : ℝ → ℂ) =ᵐ[volume]
      fun u => ((((p : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) *
        (f : ℝ → ℂ) (u + Real.log ((p : ℕ) : ℝ)) := by
  rw [spread_apply]
  filter_upwards [Lp.coeFn_smul ((((p : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ)
    (shift (Real.log ((p : ℕ) : ℝ)) f), shift_ae (Real.log ((p : ℕ) : ℝ)) f] with u e1 e2
  rw [e1]
  simp only [Pi.smul_apply, smul_eq_mul, e2]

/-- The commutator `[T_{p,α}, U] = (log p) T_{p,α}` on `Dom(U)`: `T f ∈ Dom(U)` and
`U (T f) = T (U f) − (log p) T f`. -/
theorem hasPos_spread (α : ℝ) (p : ℕ+) {f g : L2R} (h : HasPos f g) :
    HasPos (spread α p f) (spread α p g - (Real.log ((p : ℕ) : ℝ) : ℂ) • spread α p f) := by
  unfold HasPos at *
  set ℓ : ℝ := Real.log ((p : ℕ) : ℝ) with hℓ
  have h1 : ∀ᵐ u : ℝ ∂volume, (g : ℝ → ℂ) (u + ℓ) = ((u + ℓ : ℝ) : ℂ) * (f : ℝ → ℂ) (u + ℓ) :=
    (measurePreserving_add_right volume ℓ).quasiMeasurePreserving.ae h
  filter_upwards [h1, Lp.coeFn_sub (spread α p g) ((ℓ : ℂ) • spread α p f),
    Lp.coeFn_smul (ℓ : ℂ) (spread α p f), spread_ae α p f, spread_ae α p g] with u e1 e2 e3 e4 e5
  rw [e2]
  simp only [Pi.sub_apply]
  rw [e3]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [e4, e5, e1]
  push_cast
  ring

/-- Iterated commutator: `U T^k f = T^k (U f − k (log p) f)`. -/
theorem hasPos_spread_pow (α : ℝ) (p : ℕ+) {f g : L2R} (h : HasPos f g) (k : ℕ) :
    HasPos ((spread α p ^ k) f)
      ((spread α p ^ k) (g - ((k : ℂ) * (Real.log ((p : ℕ) : ℝ) : ℂ)) • f)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := hasPos_spread α p ih
    have e : ∀ x : L2R, (spread α p ^ (k + 1)) x = spread α p ((spread α p ^ k) x) := by
      intro x
      rw [pow_succ', mul_apply_eq_comp]
    have e2 : (spread α p ^ k) (g - ((((k + 1 : ℕ) : ℂ)) * (Real.log ((p : ℕ) : ℝ) : ℂ)) • f)
        = (spread α p ^ k) (g - ((k : ℂ) * (Real.log ((p : ℕ) : ℝ) : ℂ)) • f)
          - (Real.log ((p : ℕ) : ℝ) : ℂ) • (spread α p ^ k) f := by
      rw [← map_smul, ← map_sub]
      congr 1
      rw [sub_sub, ← add_smul]
      congr 2
      push_cast
      ring
    rw [e f, e (g - _), e2, map_sub, map_smul]
    exact this

end GppCommStabPosition
