/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements gated by Touchstone, S1′ with his pin)
-/
import GppVerify.RiemannHypothesis.FrontBDilation
import Mathlib.Algebra.Colimit.Module

/-!
# The dilation unitary on the direct limit of the Front B completion (S1′)

The integer dilations `V_m` of `FrontBDilation` are commuting isometries of the finite Smith vectors `Hfin`, proper
for `m ≥ 2`. This file builds the space on which they become invertible, with the three named pieces of the
statement:

* **the transition maps** `V_{n/m}` (`trans`): for positive integers ordered by divisibility (`DvdIdx`), `trans i j h`
  is `V_{j/i}` for `i ∣ j`; `trans_self` (`V_1 = id`) and `trans_trans` (`V_{k/j} V_{j/i} = V_{k/i}`, from
  `smithDil_mul` and `div_mul_div_of_dvd`) make `(Hfin, trans)` a directed system, and `trans_wsum` records that each
  transition preserves the form `Σ_{d ≤ N} J₂(d) y_d²` (from `smithDil_norm`);
* **the embedding** `H ↪ H_∞` (`incl`, at index `1`) into the direct limit `Hinf = Module.DirectLimit Hfin trans`;
  `incl_injective` (each `V_m` is injective, `smithDil_injective`, and `of.zero_exact`);
* **the extension and the restriction**: `Uext m` (`ι_n(y) ↦ ι_n(V_m y)`) and `Wext m` (`ι_n(y) ↦ ι_{mn}(y)`) are
  mutually inverse linear maps of `Hinf` (`Wext_comp_Uext`, `Uext_comp_Wext`, resting on
  `ι_n(y) = ι_{mn}(V_m y)`, `emb_eq_emb_mul`), and `Uext_incl` states `U_m ∘ ι = ι ∘ V_m`: `U_m` restricts to
  `V_m` on `H`.

So the integer dilations extend to invertible maps of `H_∞`; the form `Σ J₂(d) y_d²` is compatible with every transition.
-/

open Finset

noncomputable section
namespace GppSmith

/-- Smith-coordinate sequences with finite support: the space `H_fin` of finite Smith vectors. -/
def Hfin : Submodule ℚ (ℕ → ℚ) where
  carrier := {y | ∃ N : ℕ, ∀ e, N < e → y e = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun e he => by
      simp [hN e (lt_of_le_of_lt (le_max_left _ _) he), hM e (lt_of_le_of_lt (le_max_right _ _) he)]⟩
  smul_mem' := by
    rintro r a ⟨N, hN⟩
    exact ⟨N, fun e he => by simp [hN e he]⟩

/-- The dilation `V_m` in Smith coordinates, as a linear map of sequences. -/
def dilLin (m : ℕ) : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun := smithDil m
  map_add' := by intro a b; funext c; simp [smithDil]; ring
  map_smul' := by intro r a; funext c; simp [smithDil]; ring

theorem dilLin_apply (m : ℕ) (y : ℕ → ℚ) : dilLin m y = smithDil m y := rfl

theorem smithDil_supported {m : ℕ} (hm : 0 < m) {N : ℕ} {y : ℕ → ℚ} (hy : ∀ e, N < e → y e = 0)
    (c : ℕ) (hc : m * N < c) : smithDil m y c = 0 := by
  unfold smithDil
  have hg : 0 < Nat.gcd c m := Nat.gcd_pos_of_pos_right _ hm
  have hle : Nat.gcd c m ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_right c m)
  have h1 : N < c / Nat.gcd c m := by
    by_contra h
    push Not at h
    have : c = Nat.gcd c m * (c / Nat.gcd c m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c m)).symm
    have h2 : Nat.gcd c m * (c / Nat.gcd c m) ≤ m * N := Nat.mul_le_mul hle h
    omega
  rw [hy _ h1]; simp

/-- `V_m` restricted to the finite Smith vectors. -/
def dilFin (m : ℕ) (hm : 0 < m) : Hfin →ₗ[ℚ] Hfin :=
  (dilLin m).restrict (p := Hfin) (q := Hfin) (fun _ ⟨N, hN⟩ =>
    ⟨m * N, fun e he => smithDil_supported hm hN e he⟩)

theorem dilFin_coe (m : ℕ) (hm : 0 < m) (y : Hfin) : ((dilFin m hm y : Hfin) : ℕ → ℚ) = smithDil m y := rfl

/-- The positive integers ordered by divisibility: the index set of the directed system. -/
structure DvdIdx where
  val : ℕ
  pos : 0 < val
  deriving DecidableEq

instance : Preorder DvdIdx where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl _
  le_trans _ _ _ := dvd_trans

theorem DvdIdx.le_def {a b : DvdIdx} : a ≤ b ↔ a.val ∣ b.val := Iff.rfl

instance : IsDirectedOrder DvdIdx :=
  ⟨fun a b => ⟨⟨a.val * b.val, Nat.mul_pos a.pos b.pos⟩, Dvd.intro _ rfl, Dvd.intro_left _ rfl⟩⟩

instance : Nonempty DvdIdx := ⟨⟨1, one_pos⟩⟩

/-- **The transition maps** `V_{n/m} : H_m → H_n` for `m ∣ n`. -/
def trans (i j : DvdIdx) (h : i ≤ j) : Hfin →ₗ[ℚ] Hfin :=
  dilFin (j.val / i.val) (Nat.div_pos (Nat.le_of_dvd j.pos h) i.pos)

theorem div_mul_div_of_dvd {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i ∣ j) (hjk : j ∣ k) :
    (k / j) * (j / i) = k / i := by
  obtain ⟨b, rfl⟩ := hij
  obtain ⟨a, rfl⟩ := hjk
  have hb : 0 < b := Nat.pos_of_mul_pos_left hj
  rw [show i * b * a = (i * b) * a from rfl, Nat.mul_div_cancel_left _ hj, Nat.mul_div_cancel_left _ hi,
    show i * b * a = i * (b * a) by ring, Nat.mul_div_cancel_left _ hi, mul_comm]

theorem trans_self (i : DvdIdx) (y : Hfin) : trans i i le_rfl y = y := by
  apply Subtype.ext
  funext c
  show smithDil (i.val / i.val) (y : ℕ → ℚ) c = (y : ℕ → ℚ) c
  rw [Nat.div_self i.pos, smithDil_one]

theorem trans_trans {i j k : DvdIdx} (hij : i ≤ j) (hjk : j ≤ k) (y : Hfin) :
    trans j k hjk (trans i j hij y) = trans i k (hij.trans hjk) y := by
  apply Subtype.ext
  funext c
  show smithDil (k.val / j.val) (smithDil (j.val / i.val) (y : ℕ → ℚ)) c =
    smithDil (k.val / i.val) (y : ℕ → ℚ) c
  rw [smithDil_mul, div_mul_div_of_dvd i.pos j.pos hij hjk]

instance : DirectedSystem (fun _ : DvdIdx => Hfin) (fun i j h => trans i j h) :=
  ⟨fun i x => trans_self i x, fun _ _ _ hij hjk x => trans_trans hij hjk x⟩

theorem dilFin_comm_trans (m : ℕ) (hm : 0 < m) {i j : DvdIdx} (h : i ≤ j) (y : Hfin) :
    dilFin m hm (trans i j h y) = trans i j h (dilFin m hm y) := by
  apply Subtype.ext
  funext c
  show smithDil m (smithDil (j.val / i.val) (y : ℕ → ℚ)) c = smithDil (j.val / i.val) (smithDil m (y : ℕ → ℚ)) c
  rw [smithDil_mul, smithDil_mul, mul_comm]

/-- **The direct limit `H_∞`** of the finite Smith vectors along the transition maps `V_{n/m}`. -/
abbrev Hinf : Type := Module.DirectLimit (fun _ : DvdIdx => Hfin) trans

/-- **The embedding at index `n`**, `H_n → H_∞`. -/
def emb (n : DvdIdx) : Hfin →ₗ[ℚ] Hinf := Module.DirectLimit.of ℚ DvdIdx (fun _ => Hfin) trans n

theorem emb_trans {i j : DvdIdx} (h : i ≤ j) (y : Hfin) : emb j (trans i j h y) = emb i y :=
  Module.DirectLimit.of_f

/-- The base index `1`. -/
def idx1 : DvdIdx := ⟨1, one_pos⟩

/-- **The embedding `H ↪ H_∞`** (at index `1`). -/
def incl : Hfin →ₗ[ℚ] Hinf := emb idx1

/-- The index `m · n`. -/
def mulIdx (m : ℕ) (hm : 0 < m) (n : DvdIdx) : DvdIdx := ⟨m * n.val, Nat.mul_pos hm n.pos⟩

theorem trans_mulIdx (m : ℕ) (hm : 0 < m) {i j : DvdIdx} (h : i ≤ j)
    (hle : mulIdx m hm i ≤ mulIdx m hm j) (y : Hfin) :
    trans (mulIdx m hm i) (mulIdx m hm j) hle y = trans i j h y := by
  apply Subtype.ext
  funext c
  show smithDil (m * j.val / (m * i.val)) (y : ℕ → ℚ) c = smithDil (j.val / i.val) (y : ℕ → ℚ) c
  rw [Nat.mul_div_mul_left _ _ hm]

/-- **The extension `U_m` of `V_m` to `H_∞`** (`ι_n(y) ↦ ι_n(V_m y)`). -/
def Uext (m : ℕ) (hm : 0 < m) : Hinf →ₗ[ℚ] Hinf :=
  Module.DirectLimit.lift ℚ DvdIdx (fun _ => Hfin) trans (fun n => emb n ∘ₗ dilFin m hm) (by
    intro i j h y
    simp only [LinearMap.comp_apply]
    rw [dilFin_comm_trans, emb_trans])

/-- **The inverse `W_m` of `U_m`** (`ι_n(y) ↦ ι_{mn}(y)`). -/
def Wext (m : ℕ) (hm : 0 < m) : Hinf →ₗ[ℚ] Hinf :=
  Module.DirectLimit.lift ℚ DvdIdx (fun _ => Hfin) trans (fun n => emb (mulIdx m hm n)) (by
    intro i j h y
    have hle : mulIdx m hm i ≤ mulIdx m hm j := Nat.mul_dvd_mul_left m h
    rw [← trans_mulIdx m hm h hle y]
    exact emb_trans hle y)

/-- **The restriction.** `U_m ∘ ι = ι ∘ V_m`: `U_m` extends `V_m`. -/
theorem Uext_incl (m : ℕ) (hm : 0 < m) (y : Hfin) : Uext m hm (incl y) = incl (dilFin m hm y) := by
  simp [Uext, incl, emb]

theorem emb_eq_emb_mul (m : ℕ) (hm : 0 < m) (n : DvdIdx) (y : Hfin) :
    emb n y = emb (mulIdx m hm n) (dilFin m hm y) := by
  have hle : n ≤ mulIdx m hm n := Dvd.intro_left _ rfl
  have : trans n (mulIdx m hm n) hle y = dilFin m hm y := by
    apply Subtype.ext
    funext c
    show smithDil (m * n.val / n.val) (y : ℕ → ℚ) c = smithDil m (y : ℕ → ℚ) c
    rw [Nat.mul_div_cancel _ n.pos]
  rw [← this, emb_trans]

theorem Wext_comp_Uext (m : ℕ) (hm : 0 < m) (z : Hinf) : Wext m hm (Uext m hm z) = z := by
  have := LinearMap.congr_fun (Module.DirectLimit.hom_ext (R := ℚ) (g₁ := (Wext m hm).comp (Uext m hm))
    (g₂ := LinearMap.id) (fun n => by
      ext y
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      show Wext m hm (Uext m hm (emb n y)) = emb n y
      simp [Wext, Uext, emb]
      rw [← emb]
      exact (emb_eq_emb_mul m hm n y).symm)) z
  exact this

theorem Uext_comp_Wext (m : ℕ) (hm : 0 < m) (z : Hinf) : Uext m hm (Wext m hm z) = z := by
  have := LinearMap.congr_fun (Module.DirectLimit.hom_ext (R := ℚ) (g₁ := (Uext m hm).comp (Wext m hm))
    (g₂ := LinearMap.id) (fun n => by
      ext y
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      show Uext m hm (Wext m hm (emb n y)) = emb n y
      simp [Wext, Uext, emb]
      rw [← emb]
      exact (emb_eq_emb_mul m hm n y).symm)) z
  exact this

theorem smithDil_apply_mul {m : ℕ} (hm : 0 < m) (y : ℕ → ℚ) (d : ℕ) :
    smithDil m y (d * m) = (1 / (m : ℚ)) * y d := by
  unfold smithDil
  rw [Nat.gcd_eq_right (dvd_mul_left m d), Nat.mul_div_cancel _ hm]

theorem smithDil_injective {m : ℕ} (hm : 0 < m) {y : ℕ → ℚ} (h : smithDil m y = 0) : y = 0 := by
  funext d
  have h1 := smithDil_apply_mul hm y d
  rw [h] at h1
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have : y d = 0 := by
    have h2 : (1 / (m : ℚ)) * y d = 0 := h1.symm
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (by simpa using hm')
    · exact h3
  simpa using this

theorem trans_injective {i j : DvdIdx} (h : i ≤ j) : Function.Injective (trans i j h) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  apply Subtype.ext
  have := smithDil_injective (Nat.div_pos (Nat.le_of_dvd j.pos h) i.pos) (y := (y : ℕ → ℚ))
    (congrArg (fun z : Hfin => (z : ℕ → ℚ)) hy)
  exact this

/-- **`H ↪ H_∞` is injective.** -/
theorem incl_injective : Function.Injective incl := by
  refine (injective_iff_map_eq_zero incl).2 fun y hy => ?_
  obtain ⟨j, hj, hz⟩ := Module.DirectLimit.of.zero_exact (R := ℚ) (G := fun _ : DvdIdx => Hfin) (f := trans) hy
  have h1 : trans idx1 j hj y = trans idx1 j hj 0 := by rw [hz, map_zero]
  exact trans_injective hj h1

/-- The form `Σ_{d ≤ N} J₂(d) y_d²` on Smith vectors supported on `[1, N]`. -/
def wsum (N : ℕ) (y : ℕ → ℚ) : ℚ := ∑ d ∈ Icc 1 N, (J2 d : ℚ) * (y d) ^ 2

/-- **The transition maps are isometries** for the form `Σ J₂(d) y_d²` (the norm of `H` is `1/12` of it):
for `y` supported on `[1, N]` and `i ≤ j`, `wsum ((j/i) N) (V_{j/i} y) = wsum N y`. The form therefore descends to `H_∞`. -/
theorem trans_wsum {i j : DvdIdx} (h : i ≤ j) (N : ℕ) (y : Hfin) (hy : ∀ e, N < e → (y : ℕ → ℚ) e = 0) :
    wsum ((j.val / i.val) * N) ((trans i j h y : Hfin) : ℕ → ℚ) = wsum N (y : ℕ → ℚ) :=
  smithDil_norm (Nat.div_pos (Nat.le_of_dvd j.pos h) i.pos) N (y : ℕ → ℚ) hy

end GppSmith

#print axioms GppSmith.trans_trans
#print axioms GppSmith.Uext_incl
#print axioms GppSmith.Wext_comp_Uext
#print axioms GppSmith.Uext_comp_Wext
#print axioms GppSmith.incl_injective
#print axioms GppSmith.trans_wsum
