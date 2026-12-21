/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1Schur
import GppVerify.RiemannHypothesis.PhiG1SchurFinite

/-!
# `Φ_{g₁}`, layer 3: the finite norm bound `‖∑ b_n g_n‖² ≤ C ∑ |b_n|²`

Combines the Gram identity (layer 1), the exact row-sum bound (layer 2) and the
finite weighted Schur test: for every finite `S ⊆ ℕ₊` and coefficients `b`,
`‖∑_{n∈S} b_n g_n‖² ≤ C · ∑_{n∈S} ‖b_n‖²` with `C = Γ(1/4)² / (4 √π)`.
-/

noncomputable section

namespace GppPhiG1Norm

open GppPhiG1Gram GppPhiG1Schur GppPhiG1SchurFinite MeasureTheory

/-- The weight `w_n = n^{-1/2}` on `ℕ₊`. -/
def wt (n : ℕ+) : ℝ := ((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))

theorem wt_pos (n : ℕ+) : 0 < wt n := by
  unfold wt
  have : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  positivity

/-- The Gram kernel on `ℕ₊`. -/
def Gk (m n : ℕ+) : ℝ := gram ((m : ℕ) : ℝ) ((n : ℕ) : ℝ)

theorem Gk_nonneg (m n : ℕ+) : 0 ≤ Gk m n := gram_nonneg _ _

/-- Row sums over an arbitrary finite subset of `ℕ₊` obey the Schur bound. -/
theorem row_sum_finset (S : Finset ℕ+) (m : ℕ+) :
    ∑ n ∈ S, Gk m n * wt n ≤ schurC * wt m := by
  classical
  have hm : (0 : ℝ) < ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  set N : ℕ := S.sup (fun n : ℕ+ => (n : ℕ)) with hN
  set f : ℕ → ℝ := fun k => gram ((m : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) *
    ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by
    simp only [hf]
    exact mul_nonneg (gram_nonneg _ _) (Real.rpow_nonneg (by positivity) _)
  have h1 : ∑ n ∈ S, Gk m n * wt n = ∑ k ∈ S.image (fun n : ℕ+ => n.natPred), f k := by
    rw [Finset.sum_image (fun a _ b _ h => PNat.natPred_inj.mp h)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hf, Gk, wt, PNat.natPred_add_one]
  have hsub : S.image (fun n : ℕ+ => n.natPred) ⊆ Finset.range N := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    have : (n : ℕ) ≤ N := Finset.le_sup (f := fun n : ℕ+ => (n : ℕ)) hn
    have := n.pos
    simp only [PNat.natPred]
    omega
  calc ∑ n ∈ S, Gk m n * wt n
      = ∑ k ∈ S.image (fun n : ℕ+ => n.natPred), f k := h1
    _ ≤ ∑ k ∈ Finset.range N, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hf0 k)
    _ ≤ schurC * ((m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := row_sum_le hm N
    _ = schurC * wt m := rfl

/-- **Finite norm bound.** For finite `S ⊆ ℕ₊` and coefficients `b`,
`‖∑_{n∈S} b_n g_n‖² ≤ C ∑_{n∈S} ‖b_n‖²`. -/
theorem norm_sq_sum_le (S : Finset ℕ+) (b : ℕ+ → ℂ) :
    ‖∑ n ∈ S, b n • gL n‖ ^ 2 ≤ schurC * ∑ n ∈ S, ‖b n‖ ^ 2 := by
  set v : H := ∑ n ∈ S, b n • gL n with hv
  have hinner : inner ℂ v v = ∑ m ∈ S, ∑ n ∈ S,
      (starRingEnd ℂ) (b m) * b n * ((Gk m n : ℝ) : ℂ) := by
    rw [hv, sum_inner]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_gL]
    simp only [Gk, gram]
    ring
  have h1 : ‖v‖ ^ 2 ≤ ∑ m ∈ S, ∑ n ∈ S, ‖b m‖ * ‖b n‖ * Gk m n := by
    have e : ((‖v‖ : ℝ) : ℂ) ^ 2 = inner ℂ v v := (inner_self_eq_norm_sq_to_K v).symm
    have h2 : ‖v‖ ^ 2 = ‖inner ℂ v v‖ := by
      rw [← e]
      simp
    rw [h2, hinner]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Gk_nonneg m n)]
  refine h1.trans ?_
  exact schur_finite S Gk (fun m n => gram_nonneg _ _) (fun m n => gram_symm _ _) wt wt_pos
    schurC (fun m _ => row_sum_finset S m) (fun n => ‖b n‖)

end GppPhiG1Norm
