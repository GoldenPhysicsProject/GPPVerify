/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements A1–A3 gated by Touchstone)
-/
import GppVerify.RiemannHypothesis.FrontBDilationLimit

/-!
# The form `Φ` on the direct limit `H_∞`, and the dilations as isometries (analytic layer, stage A)

On the finite Smith vectors `Hfin` the pairing `pairF y z = (1/12) Σ_d J₂(d) y_d z_d` (`J₂(0) = 0`) is bilinear and
symmetric (`pairF_add_left`, `pairF_smul_left`, `pairF_comm`; `pairFL`), positive semidefinite
(`pairF_self_nonneg`), with null vectors exactly those whose positive coordinates vanish
(`pairF_self_eq_zero_iff`), and every transition map preserves it (`pairF_trans`, the polarisation of `smithDil_norm`).

Hence the form descends to the direct limit:

* **`Phi : Hinf →ₗ Hinf →ₗ ℚ`** with `Φ(ι_n y, ι_m z) = pairAt n m y z`, the pairing of `y` and `z` carried to the
  common level `n·m` (`pairAt_eq`: any common level gives the same value), built by two applications of the universal
  property (`Theta`, `Phi`); `Phi_emb_same`: `Φ(ι_n y, ι_n z) = pairF y z`;
* **`Phi_comm`**, **`Phi_self_nonneg`**, and **`Phi_self_eq_zero_iff`**: `Φ` is symmetric and positive semidefinite, with
  `Φ(x, x) = 0` exactly for `x = ι_n y` with every positive coordinate of `y` zero;
* **`Phi_Uext`**: `Φ(U_m x, U_m z) = Φ(x, z)`; **`Uext_mul`**, **`Uext_one`**: `U_m U_n = U_{mn}`, `U_1 = id`; with
  `Wext_comp_Uext` and `Uext_comp_Wext` (`FrontBDilationLimit`) the group `ℚ₊^×` acts on `H_∞` by `Φ`-preserving
  automorphisms extending the dilations `V_m` of `H`.

So `H_∞` is a `ℚ`-pre-Hilbert space (positive semidefinite form with the explicit null space above) on which the
integer dilations act invertibly and isometrically. The completion over `ℝ` is the next layer.
-/

open Finset
noncomputable section
namespace GppSmith

theorem J2_zero : J2 0 = 0 := by simp [J2]

theorem exists_bound (y z : Hfin) : ∃ N : ℕ, (∀ e, N < e → (y : ℕ → ℚ) e = 0) ∧ (∀ e, N < e → (z : ℕ → ℚ) e = 0) := by
  obtain ⟨N, hN⟩ := y.2
  obtain ⟨M, hM⟩ := z.2
  exact ⟨max N M, fun e he => hN e (lt_of_le_of_lt (le_max_left _ _) he),
    fun e he => hM e (lt_of_le_of_lt (le_max_right _ _) he)⟩

/-- The pairing on finite Smith vectors: `⟨y, z⟩ = (1/12) Σ_d J₂(d) y_d z_d`. -/
def pairF (y z : Hfin) : ℚ := ∑ᶠ d : ℕ, ((J2 d : ℚ) / 12) * (y : ℕ → ℚ) d * (z : ℕ → ℚ) d

theorem pairF_eq_sum {y z : Hfin} {N : ℕ} (hy : ∀ e, N < e → (y : ℕ → ℚ) e = 0) :
    pairF y z = ∑ d ∈ Icc 1 N, ((J2 d : ℚ) / 12) * (y : ℕ → ℚ) d * (z : ℕ → ℚ) d := by
  unfold pairF
  apply finsum_eq_sum_of_support_subset
  intro d hd
  rw [Function.mem_support] at hd
  simp only [coe_Icc, Set.mem_Icc]
  by_contra hcon
  apply hd
  by_cases h0 : d = 0
  · subst h0; simp [J2_zero]
  · have : N < d := by omega
    simp [hy d this]

theorem pairF_comm (y z : Hfin) : pairF y z = pairF z y := by
  unfold pairF
  refine finsum_congr fun d => ?_
  ring

theorem pairF_add_left (y y' z : Hfin) : pairF (y + y') z = pairF y z + pairF y' z := by
  obtain ⟨N, hN, hN'⟩ := exists_bound y y'
  have h3 : ∀ e, N < e → ((y + y' : Hfin) : ℕ → ℚ) e = 0 := fun e he => by
    simp [hN e he, hN' e he]
  rw [pairF_eq_sum hN, pairF_eq_sum hN', pairF_eq_sum h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Submodule.coe_add, Pi.add_apply]
  ring

theorem pairF_smul_left (r : ℚ) (y z : Hfin) : pairF (r • y) z = r * pairF y z := by
  obtain ⟨N, hN, _⟩ := exists_bound y z
  have h2 : ∀ e, N < e → ((r • y : Hfin) : ℕ → ℚ) e = 0 := fun e he => by simp [hN e he]
  rw [pairF_eq_sum hN, pairF_eq_sum h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The pairing as a bilinear map. -/
def pairFL : Hfin →ₗ[ℚ] Hfin →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ pairF pairF_add_left pairF_smul_left
    (fun y z z' => by rw [pairF_comm, pairF_add_left, pairF_comm z y, pairF_comm z' y])
    (fun r y z => by rw [pairF_comm, pairF_smul_left, pairF_comm z y, smul_eq_mul])

theorem pairF_self_nonneg (y : Hfin) : 0 ≤ pairF y y := by
  obtain ⟨N, hN, _⟩ := exists_bound y y
  rw [pairF_eq_sum hN]
  refine Finset.sum_nonneg fun d hd => ?_
  have h : (0 : ℚ) < J2 d := by exact_mod_cast J2_pos (mem_Icc.1 hd).1
  have : 0 ≤ ((J2 d : ℚ) / 12) := by positivity
  nlinarith [sq_nonneg ((y : ℕ → ℚ) d), mul_nonneg this (sq_nonneg ((y : ℕ → ℚ) d))]

/-- **Null directions.** `⟨y, y⟩ = 0` exactly when the positive coordinates of `y` vanish. -/
theorem pairF_self_eq_zero_iff (y : Hfin) : pairF y y = 0 ↔ ∀ d, 1 ≤ d → (y : ℕ → ℚ) d = 0 := by
  obtain ⟨N, hN, _⟩ := exists_bound y y
  constructor
  · intro h
    rw [pairF_eq_sum hN] at h
    have hnn : ∀ d ∈ Icc 1 N, 0 ≤ ((J2 d : ℚ) / 12) * (y : ℕ → ℚ) d * (y : ℕ → ℚ) d := fun d hd => by
      have h1 : (0 : ℚ) < J2 d := by exact_mod_cast J2_pos (mem_Icc.1 hd).1
      have : 0 ≤ ((J2 d : ℚ) / 12) := by positivity
      nlinarith [mul_nonneg this (sq_nonneg ((y : ℕ → ℚ) d))]
    intro d hd
    by_cases hdN : d ≤ N
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h d (mem_Icc.2 ⟨hd, hdN⟩)
      have h1 : (0 : ℚ) < J2 d := by exact_mod_cast J2_pos hd
      have hc : ((J2 d : ℚ) / 12) ≠ 0 := by positivity
      have : (y : ℕ → ℚ) d * (y : ℕ → ℚ) d = 0 := by
        rcases mul_eq_zero.1 (by simpa [mul_assoc] using hz : ((J2 d : ℚ) / 12) * ((y : ℕ → ℚ) d * (y : ℕ → ℚ) d) = 0) with h0 | h0
        · exact absurd h0 hc
        · exact h0
      exact mul_self_eq_zero.1 this
    · exact hN d (by omega)
  · intro h
    rw [pairF_eq_sum hN]
    refine Finset.sum_eq_zero fun d hd => ?_
    simp [h d (mem_Icc.1 hd).1]

theorem pol_sum (N : ℕ) (a b : ℕ → ℚ) :
    ∑ d ∈ Icc 1 N, ((J2 d : ℚ) / 12) * a d * b d =
      (1 / 48) * (wsum N (fun d => a d + b d) - wsum N (fun d => a d - b d)) := by
  unfold wsum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem smithDil_add (m : ℕ) (a b : ℕ → ℚ) :
    smithDil m (fun d => a d + b d) = fun c => smithDil m a c + smithDil m b c := by
  funext c; simp [smithDil]; ring

theorem smithDil_sub (m : ℕ) (a b : ℕ → ℚ) :
    smithDil m (fun d => a d - b d) = fun c => smithDil m a c - smithDil m b c := by
  funext c; simp [smithDil]; ring

/-- **The transition maps preserve the pairing** (polarisation of `trans_wsum`). -/
theorem pairF_trans {i j : DvdIdx} (h : i ≤ j) (y z : Hfin) :
    pairF (trans i j h y) (trans i j h z) = pairF y z := by
  obtain ⟨N, hy, hz⟩ := exists_bound y z
  set m := j.val / i.val with hmdef
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd j.pos h) i.pos
  have hVy : ∀ e, m * N < e → ((trans i j h y : Hfin) : ℕ → ℚ) e = 0 := fun e he =>
    smithDil_supported hm hy e he
  have hcoe : ∀ w : Hfin, ((trans i j h w : Hfin) : ℕ → ℚ) = smithDil m (w : ℕ → ℚ) := fun w => rfl
  rw [pairF_eq_sum hVy, pairF_eq_sum hy, pol_sum, pol_sum, hcoe y, hcoe z]
  have hs1 : ∀ e, N < e → (fun d => (y : ℕ → ℚ) d + (z : ℕ → ℚ) d) e = 0 := fun e he => by
    simp [hy e he, hz e he]
  have hs2 : ∀ e, N < e → (fun d => (y : ℕ → ℚ) d - (z : ℕ → ℚ) d) e = 0 := fun e he => by
    simp [hy e he, hz e he]
  have e1 := smithDil_norm hm N _ hs1
  have e2 := smithDil_norm hm N _ hs2
  rw [smithDil_add] at e1
  rw [smithDil_sub] at e2
  unfold wsum
  rw [e1, e2]

/-- The product level `n * m`, used only inside this file (a `local` instance, so no global `Mul DvdIdx` is introduced). -/
local instance : Mul DvdIdx := ⟨fun a b => ⟨a.val * b.val, Nat.mul_pos a.pos b.pos⟩⟩

theorem DvdIdx.le_mul_left (a b : DvdIdx) : a ≤ a * b := Dvd.intro _ rfl
theorem DvdIdx.le_mul_right (a b : DvdIdx) : b ≤ a * b := Dvd.intro_left _ rfl

theorem pairF_up {n m k K : DvdIdx} (hn : n ≤ k) (hm : m ≤ k) (hk : k ≤ K) (y z : Hfin) :
    pairF (trans n K (hn.trans hk) y) (trans m K (hm.trans hk) z) =
      pairF (trans n k hn y) (trans m k hm z) := by
  rw [← trans_trans hn hk y, ← trans_trans hm hk z, pairF_trans]

/-- The pairing of two vectors, each transported to a common level (the canonical one, `n * m`). -/
def pairAt (n m : DvdIdx) (y z : Hfin) : ℚ :=
  pairF (trans n (n * m) (DvdIdx.le_mul_left n m) y) (trans m (n * m) (DvdIdx.le_mul_right n m) z)

/-- **Independence of the level.** -/
theorem pairAt_eq {n m k : DvdIdx} (hn : n ≤ k) (hm : m ≤ k) (y z : Hfin) :
    pairAt n m y z = pairF (trans n k hn y) (trans m k hm z) := by
  unfold pairAt
  have h1 : n * m ≤ (n * m) * k := DvdIdx.le_mul_left _ _
  have h2 : k ≤ (n * m) * k := DvdIdx.le_mul_right _ _
  rw [← pairF_up (DvdIdx.le_mul_left n m) (DvdIdx.le_mul_right n m) h1,
    ← pairF_up hn hm h2 y z]

theorem pairAt_trans_right {n m m' : DvdIdx} (h : m ≤ m') (y : Hfin) (z : Hfin) :
    pairAt n m' y (trans m m' h z) = pairAt n m y z := by
  have hk : n ≤ n * m' := DvdIdx.le_mul_left n m'
  have hk' : m' ≤ n * m' := DvdIdx.le_mul_right n m'
  rw [pairAt_eq hk hk', pairAt_eq hk (h.trans hk'), trans_trans h hk']

theorem pairAt_trans_left {n n' m : DvdIdx} (h : n ≤ n') (y : Hfin) (z : Hfin) :
    pairAt n' m (trans n n' h y) z = pairAt n m y z := by
  have hk : n' ≤ n' * m := DvdIdx.le_mul_left n' m
  have hk' : m ≤ n' * m := DvdIdx.le_mul_right n' m
  rw [pairAt_eq hk hk', pairAt_eq (h.trans hk) hk', trans_trans h hk]

theorem pairAt_add_left (n m : DvdIdx) (y y' z : Hfin) :
    pairAt n m (y + y') z = pairAt n m y z + pairAt n m y' z := by
  unfold pairAt
  rw [map_add, pairF_add_left]

theorem pairAt_smul_left (n m : DvdIdx) (r : ℚ) (y z : Hfin) :
    pairAt n m (r • y) z = r * pairAt n m y z := by
  unfold pairAt
  rw [map_smul, pairF_smul_left]

theorem pairAt_add_right (n m : DvdIdx) (y z z' : Hfin) :
    pairAt n m y (z + z') = pairAt n m y z + pairAt n m y z' := by
  unfold pairAt
  rw [map_add, pairF_comm, pairF_add_left, pairF_comm, pairF_comm _ (trans n _ _ y)]

theorem pairAt_smul_right (n m : DvdIdx) (r : ℚ) (y z : Hfin) :
    pairAt n m y (r • z) = r * pairAt n m y z := by
  unfold pairAt
  rw [map_smul, pairF_comm, pairF_smul_left, pairF_comm]

/-- For fixed levels `n, m`, the pairing as a bilinear map `H_m × H_n → ℚ`. -/
def pairC (n m : DvdIdx) : Hfin →ₗ[ℚ] Hfin →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun z y => pairAt n m y z) (fun z z' y => pairAt_add_right n m y z z')
    (fun r z y => by simpa using pairAt_smul_right n m r y z)
    (fun z y y' => pairAt_add_left n m y y' z)
    (fun r z y => by simpa using pairAt_smul_left n m r y z)

/-- `Θ n : H_∞ → (H_n →ₗ ℚ)`: the pairing against a vector at level `n`. -/
def Theta (n : DvdIdx) : Hinf →ₗ[ℚ] (Hfin →ₗ[ℚ] ℚ) :=
  Module.DirectLimit.lift ℚ DvdIdx (fun _ => Hfin) trans (fun m => pairC n m) (by
    intro i j h z
    ext y
    show pairAt n j y (trans i j h z) = pairAt n i y z
    exact pairAt_trans_right h y z)

/-- **The form `Φ` on the direct limit.** -/
def Phi : Hinf →ₗ[ℚ] Hinf →ₗ[ℚ] ℚ :=
  Module.DirectLimit.lift ℚ DvdIdx (fun _ => Hfin) trans (fun n => (Theta n).flip) (by
    intro i j h y
    apply Module.DirectLimit.hom_ext
    intro m
    ext z
    show Theta j (emb m z) (trans i j h y) = Theta i (emb m z) y
    simp only [Theta, emb, Module.DirectLimit.lift_of]
    exact pairAt_trans_left h y z)

theorem Phi_emb (n m : DvdIdx) (y z : Hfin) : Phi (emb n y) (emb m z) = pairAt n m y z := by
  simp only [Phi, Theta, emb, Module.DirectLimit.lift_of, LinearMap.flip_apply]
  rfl

theorem exists_emb (z : Hinf) : ∃ i y, emb i y = z := Module.DirectLimit.exists_of z

theorem exists_emb₂ (x z : Hinf) : ∃ i y w, emb i y = x ∧ emb i w = z := Module.DirectLimit.exists_of₂ x z

theorem Phi_emb_same (n : DvdIdx) (y z : Hfin) : Phi (emb n y) (emb n z) = pairF y z := by
  rw [Phi_emb, pairAt_eq (le_refl n) (le_refl n), trans_self, trans_self]

theorem Phi_comm (x z : Hinf) : Phi x z = Phi z x := by
  obtain ⟨i, y, w, rfl, rfl⟩ := exists_emb₂ x z
  exact (Phi_emb_same i y w).trans ((pairF_comm y w).trans (Phi_emb_same i w y).symm)

theorem Phi_self_nonneg (x : Hinf) : 0 ≤ Phi x x := by
  obtain ⟨i, y, rfl⟩ := exists_emb x
  rw [Phi_emb_same]
  exact pairF_self_nonneg y

/-- **The null directions of `Φ`.** `Φ(x, x) = 0` exactly when `x = ι_n(y)` with every positive coordinate of
`y` zero (the coordinate `0` carries weight `J₂(0) = 0`). -/
theorem Phi_self_eq_zero_iff (x : Hinf) :
    Phi x x = 0 ↔ ∃ n y, emb n y = x ∧ ∀ d, 1 ≤ d → (y : ℕ → ℚ) d = 0 := by
  constructor
  · intro h
    obtain ⟨i, y, rfl⟩ := exists_emb x
    rw [Phi_emb_same] at h
    exact ⟨i, y, rfl, (pairF_self_eq_zero_iff y).1 h⟩
  · rintro ⟨n, y, rfl, hy⟩
    rw [Phi_emb_same]
    exact (pairF_self_eq_zero_iff y).2 hy

theorem pairF_dilFin {m : ℕ} (hm : 0 < m) (y z : Hfin) : pairF (dilFin m hm y) (dilFin m hm z) = pairF y z := by
  have h := pairF_trans (i := idx1) (j := ⟨m, hm⟩) (by exact one_dvd m) y z
  have e : ∀ w : Hfin, trans idx1 ⟨m, hm⟩ (by exact one_dvd m) w = dilFin m hm w := fun w => by
    apply Subtype.ext
    funext c
    show smithDil (m / 1) (w : ℕ → ℚ) c = smithDil m (w : ℕ → ℚ) c
    rw [Nat.div_one]
  rw [e, e] at h
  exact h

theorem Uext_emb (m : ℕ) (hm : 0 < m) (n : DvdIdx) (y : Hfin) : Uext m hm (emb n y) = emb n (dilFin m hm y) := by
  simp [Uext, emb]

/-- **`U_m` preserves `Φ`.** -/
theorem Phi_Uext (m : ℕ) (hm : 0 < m) (x z : Hinf) : Phi (Uext m hm x) (Uext m hm z) = Phi x z := by
  obtain ⟨i, y, w, rfl, rfl⟩ := exists_emb₂ x z
  rw [Uext_emb, Uext_emb, Phi_emb_same, Phi_emb_same, pairF_dilFin]

theorem dilFin_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (y : Hfin) :
    dilFin m hm (dilFin n hn y) = dilFin (m * n) (Nat.mul_pos hm hn) y := by
  apply Subtype.ext
  funext c
  show smithDil m (smithDil n (y : ℕ → ℚ)) c = smithDil (m * n) (y : ℕ → ℚ) c
  rw [smithDil_mul]

/-- **The dilations compose** on `H_∞`: `U_m U_n = U_{mn}`. -/
theorem Uext_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (z : Hinf) :
    Uext m hm (Uext n hn z) = Uext (m * n) (Nat.mul_pos hm hn) z := by
  obtain ⟨i, y, rfl⟩ := exists_emb z
  rw [Uext_emb, Uext_emb, Uext_emb, dilFin_mul]

theorem dilFin_one (y : Hfin) : dilFin 1 one_pos y = y := by
  apply Subtype.ext
  funext c
  show smithDil 1 (y : ℕ → ℚ) c = (y : ℕ → ℚ) c
  rw [smithDil_one]

theorem Uext_one (z : Hinf) : Uext 1 one_pos z = z := by
  obtain ⟨i, y, rfl⟩ := exists_emb z
  rw [Uext_emb, dilFin_one]

end GppSmith

#print axioms GppSmith.Phi_emb
#print axioms GppSmith.Phi_comm
#print axioms GppSmith.Phi_self_nonneg
#print axioms GppSmith.Phi_self_eq_zero_iff
#print axioms GppSmith.Phi_Uext
#print axioms GppSmith.Uext_mul
#print axioms GppSmith.Uext_one
