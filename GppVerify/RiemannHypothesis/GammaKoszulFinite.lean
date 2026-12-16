/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.MobiusKoszulOccupation
import Mathlib.Tactic

/-!
# Finite Gamma–Koszul layer: channel-weighted Koszul complex

The Möbius–Koszul occupation complex (`MobiusKoszulOccupation`)
carries unit weight in every channel. Here each channel `i`
carries a weight `γ i : ℚ` — the finite shadow of a per-channel
gamma factor — and the differential is twisted by it:

  `(dγ f) T = Σ_{i ∈ T} sign i (T.erase i) * γ i * f (T.erase i)`.

Proved here, finite and exact:

* `dGamma_dGamma_eq_zero`: `dγ ∘ dγ = 0` for every weight
  function, by the same pairwise `(i, j)`/`(j, i)` cancellation;
  the weights enter symmetrically as `γ i * γ j`.
* `homotopyGamma`: contraction at a least channel `i₀` with
  `γ i₀ ≠ 0`, scaled by `(γ i₀)⁻¹`, satisfies
  `dγ (hγ f) + hγ (dγ f) = f`. Hence
  `exact_of_exists_weight_ne_zero`: one nonzero channel weight
  at a least channel makes every closed cochain exact, in every
  degree.
* Cheapest falsifier, decided (`zero_weight_not_exact`): if every
  weight vanishes then `dγ = 0`, the constant cochain is closed
  and not exact. Numeric check before
  formalization: `dγ² = 0` and the homotopy identity at `0..4`
  channels with random rational weights.
* `alternating_weighted_sum`: the weighted Euler characteristic
  of the cube, `Σ_{S ⊆ T} (-1)^|S| ∏_{i ∈ S} γ i =
  ∏_{i ∈ T} (1 - γ i)`, the finite product formula behind the
  gamma-factor assembly.

Finite algebraic layer only: no completed gamma factor, no
archimedean limit, and no Weil-form statement is built here.
-/

open Finset GppMobiusKoszul

namespace GppGammaKoszul

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- The Gamma–Koszul differential: Koszul differential twisted by
per-channel weights `γ`. -/
def dGamma (γ : ι → ℚ) (f : Cochain ι) : Cochain ι :=
  fun T => ∑ i ∈ T, sign i (T.erase i) * γ i * f (T.erase i)

/-- Contraction at channel `i₀`, scaled by the inverse weight. -/
def hGamma (γ : ι → ℚ) (i₀ : ι) (f : Cochain ι) : Cochain ι :=
  fun T => if i₀ ∈ T then 0 else (γ i₀)⁻¹ * f (insert i₀ T)

/-- Unit weights recover the Möbius–Koszul differential. -/
theorem dGamma_one (f : Cochain ι) : dGamma (fun _ => 1) f = d f := by
  funext T
  simp [dGamma, d]

/-- **`dγ² = 0`** for every weight function: pairwise cancellation,
weights symmetric in the two channels. -/
theorem dGamma_dGamma_eq_zero (γ : ι → ℚ) (f : Cochain ι)
    (T : Finset ι) : dGamma γ (dGamma γ f) T = 0 := by
  unfold dGamma
  have expand : ∀ i ∈ T,
      sign i (T.erase i) * γ i * (∑ j ∈ T.erase i,
        sign j ((T.erase i).erase j) * γ j *
          f ((T.erase i).erase j)) =
      ∑ j ∈ T.erase i,
        sign i (T.erase i) * sign j ((T.erase i).erase j) *
          (γ i * γ j) * f ((T.erase i).erase j) := by
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl expand]
  have hpair : (∑ i ∈ T, ∑ j ∈ T.erase i,
        sign i (T.erase i) * sign j ((T.erase i).erase j) *
          (γ i * γ j) * f ((T.erase i).erase j)) =
      ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 ≠ p.2),
        sign p.1 (T.erase p.1) * sign p.2 ((T.erase p.1).erase p.2) *
          (γ p.1 * γ p.2) * f ((T.erase p.1).erase p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j _ => rfl
    ext j
    simp [Finset.mem_erase, eq_comm, and_comm]
  rw [hpair]
  have hneg : (∑ p ∈ (T ×ˢ T).filter (fun p => p.1 ≠ p.2),
        sign p.1 (T.erase p.1) * sign p.2 ((T.erase p.1).erase p.2) *
          (γ p.1 * γ p.2) * f ((T.erase p.1).erase p.2)) =
      -∑ p ∈ (T ×ˢ T).filter (fun p => p.1 ≠ p.2),
        sign p.1 (T.erase p.1) * sign p.2 ((T.erase p.1).erase p.2) *
          (γ p.1 * γ p.2) * f ((T.erase p.1).erase p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpT, hpne⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpT
      exact Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hp2, hp1⟩, fun hh => hpne hh.symm⟩
    · intro p _ q _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro p hp
      obtain ⟨hpT, hpne⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpT
      exact ⟨(p.2, p.1),
        Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨hp2, hp1⟩, fun hh => hpne hh.symm⟩,
        Prod.ext rfl rfl⟩
    · intro p hp
      obtain ⟨hpT, hpne⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpT
      have hsign := sign_antisymm hp1 hp2 hpne
      have herase : (T.erase p.2).erase p.1 = (T.erase p.1).erase p.2 :=
        Finset.erase_right_comm
      rw [herase]
      have hthis : sign p.1 (T.erase p.1) *
            sign p.2 ((T.erase p.1).erase p.2) =
          -(sign p.2 (T.erase p.2) *
            sign p.1 ((T.erase p.1).erase p.2)) := by
        rw [herase] at hsign
        exact hsign
      rw [hthis]
      ring
  linarith

/-- **Contracting homotopy** at a least channel with nonzero
weight: `dγ (hγ f) + hγ (dγ f) = f` pointwise. -/
theorem homotopyGamma {γ : ι → ℚ} {i₀ : ι} (hmin : ∀ i, i₀ ≤ i)
    (hγ : γ i₀ ≠ 0) (f : Cochain ι) (T : Finset ι) :
    dGamma γ (hGamma γ i₀ f) T + hGamma γ i₀ (dGamma γ f) T = f T := by
  by_cases hT : i₀ ∈ T
  · have hh : hGamma γ i₀ (dGamma γ f) T = 0 := by
      simp [hGamma, hT]
    rw [hh, add_zero]
    unfold dGamma
    rw [Finset.sum_eq_single i₀]
    · have h1 : sign i₀ (T.erase i₀) = 1 := sign_min hmin _
      have h2 : hGamma γ i₀ f (T.erase i₀) =
          (γ i₀)⁻¹ * f T := by
        simp [hGamma, Finset.insert_erase hT]
      rw [h1, h2]
      field_simp
    · intro i hiT hi0
      have hmem : i₀ ∈ T.erase i :=
        Finset.mem_erase.2 ⟨fun hh => hi0 hh.symm, hT⟩
      simp [hGamma, hmem]
    · exact fun hh => absurd hT hh
  · have hh : hGamma γ i₀ (dGamma γ f) T =
        (γ i₀)⁻¹ * dGamma γ f (insert i₀ T) := by
      simp [hGamma, hT]
    rw [hh]
    unfold dGamma
    rw [Finset.sum_insert hT, Finset.erase_insert hT,
      sign_min hmin T]
    have hcancel : (∑ i ∈ T, sign i (T.erase i) * γ i *
          hGamma γ i₀ f (T.erase i)) =
        -(γ i₀)⁻¹ * ∑ i ∈ T, sign i ((insert i₀ T).erase i) * γ i *
          f ((insert i₀ T).erase i) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hiT => ?_
      have hi0 : i ≠ i₀ := fun hh => hT (hh ▸ hiT)
      have hlt : i₀ < i := lt_of_le_of_ne (hmin i) (Ne.symm hi0)
      have herase : (insert i₀ T).erase i = insert i₀ (T.erase i) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxi, rfl | hxT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hxT⟩
        · rintro (rfl | ⟨hxi, hxT⟩)
          · exact ⟨hi0.symm, Or.inl rfl⟩
          · exact ⟨hxi, Or.inr hxT⟩
      have hi0erase : i₀ ∉ T.erase i :=
        fun hh => hT (Finset.mem_erase.1 hh).2
      rw [herase, sign_insert_of_lt hi0erase hlt,
        show hGamma γ i₀ f (T.erase i) =
          (γ i₀)⁻¹ * f (insert i₀ (T.erase i)) from by
          simp [hGamma, hi0erase]]
      ring
    rw [hcancel]
    field_simp
    ring

/-- **Exactness from a nonzero least-channel weight:** every
closed cochain is exact. -/
theorem exact_of_least_weight_ne_zero {γ : ι → ℚ} {i₀ : ι}
    (hmin : ∀ i, i₀ ≤ i) (hγ : γ i₀ ≠ 0) (f : Cochain ι)
    (hf : ∀ T, dGamma γ f T = 0) :
    ∃ g, ∀ T, f T = dGamma γ g T := by
  refine ⟨hGamma γ i₀ f, fun T => ?_⟩
  have h := homotopyGamma hmin hγ f T
  have hzero : hGamma γ i₀ (dGamma γ f) T = 0 := by
    by_cases hT : i₀ ∈ T <;> simp [hGamma, hT, hf]
  rw [hzero, add_zero] at h
  exact h.symm

/-- **Falsifier:** all weights zero kills the differential, and
the constant cochain is closed but not exact. -/
theorem zero_weight_not_exact (γ : ι → ℚ) (hγ : ∀ i, γ i = 0) :
    (∀ T, dGamma γ (fun _ => 1) T = 0) ∧
      ¬ ∃ g, ∀ T, (1 : ℚ) = dGamma γ g T := by
  constructor
  · intro T
    simp [dGamma, hγ]
  · rintro ⟨g, hg⟩
    have h0 := hg ∅
    simp [dGamma] at h0

/-- **Weighted Euler characteristic of the cube:**
`Σ_{S ⊆ T} (-1)^|S| ∏_{i ∈ S} γ i = ∏_{i ∈ T} (1 - γ i)`. -/
theorem alternating_weighted_sum (γ : ι → ℚ) (T : Finset ι) :
    ∑ S ∈ T.powerset, (-1 : ℚ) ^ S.card * ∏ i ∈ S, γ i =
      ∏ i ∈ T, (1 - γ i) := by
  induction T using Finset.induction with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, ← ih, Finset.powerset_insert,
      Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        have hterm : ∀ S ∈ T.powerset,
            (1 - γ a) * ((-1 : ℚ) ^ S.card * ∏ i ∈ S, γ i) =
              (-1 : ℚ) ^ S.card * ∏ i ∈ S, γ i +
                (-1 : ℚ) ^ (insert a S).card * ∏ i ∈ insert a S, γ i := by
          intro S hS
          have haS : a ∉ S :=
            fun hh => ha (Finset.mem_powerset.1 hS hh)
          rw [Finset.card_insert_of_notMem haS,
            Finset.prod_insert haS, pow_succ]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      · intro S hS S' hS' hEq
        have haS : a ∉ S :=
          fun hh => ha (Finset.mem_powerset.1 hS hh)
        have := congrArg (Finset.erase · a) hEq
        simpa [Finset.erase_insert haS,
          Finset.erase_insert (fun hh =>
            ha (Finset.mem_powerset.1 hS' hh))] using this
    · rw [Finset.disjoint_left]
      intro S hS hS'
      obtain ⟨S', hS'pow, rfl⟩ := Finset.mem_image.1 hS'
      have haS' : a ∉ S' :=
        fun hh => ha (Finset.mem_powerset.1 hS'pow hh)
      exact haS' (Finset.mem_powerset.1 hS (Finset.mem_insert_self a S'))

end GppGammaKoszul

#print axioms GppGammaKoszul.dGamma_one
#print axioms GppGammaKoszul.dGamma_dGamma_eq_zero
#print axioms GppGammaKoszul.homotopyGamma
#print axioms GppGammaKoszul.exact_of_least_weight_ne_zero
#print axioms GppGammaKoszul.zero_weight_not_exact
#print axioms GppGammaKoszul.alternating_weighted_sum
