/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements B2 gated by Touchstone, bridge 15e17d43)
-/
import GppVerify.RiemannHypothesis.FrontBHilbertReal
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Hilbert space `K` and the unitary dilations (analytic layer, stage B2)

`HS` is `HinfR = ℝ ⊗_ℚ H_∞` with the semi-inner product `PhiR` (`PreInnerProductSpace.Core`). `K` is the Hilbert
completion of `HS` (`UniformSpace.Completion`, which identifies the null directions `PhiR x x = 0`); `eK : HinfR →ₗ[ℝ] K`
is the canonical map, with `⟪eK x, eK z⟫ = PhiR x z` (`inner_eK`) and dense range (`denseRange_eK`).

The realified dilation `UR m = Uext m ⊗ id : HinfR ≃ₗ[ℝ] HinfR` (`Uext m` and `Wext m` are inverse equivalences of
`H_∞`) preserves `PhiR` (`PhiR_UR`, from `Phi_Uext`), hence descends to the quotient and extends to the unitary
`UK m : K ≃ₗᵢ[ℝ] K` with `UK m (eK x) = eK (UR m x)` (`UK_eK`). The laws `UK m ∘ UK n = UK (mn)` and `UK 1 = id`
follow from the laws of `Uext` by density.
-/

open Finset TensorProduct
noncomputable section
namespace GppSmith

/-- `HinfR` carrying the semi-inner product `PhiR` (a type synonym, so no instance leaks onto `HinfR`). -/
def HS : Type := HinfR

instance : AddCommGroup HS := inferInstanceAs (AddCommGroup HinfR)
instance : Module ℝ HS := inferInstanceAs (Module ℝ HinfR)

/-- The identification `HS = HinfR`. -/
def toR (x : HS) : HinfR := x

/-- The identification `HinfR = HS`. -/
def ofR (x : HinfR) : HS := x

theorem toR_add (x y : HS) : toR (x + y) = toR x + toR y := rfl
theorem toR_smul (r : ℝ) (x : HS) : toR (r • x) = r • toR x := rfl

/-- `PhiR` is a positive semidefinite symmetric real form. -/
instance coreHS : PreInnerProductSpace.Core ℝ HS where
  inner x y := PhiR (toR x) (toR y)
  conj_inner_symm x y := by
    show starRingEnd ℝ (PhiR (toR y) (toR x)) = PhiR (toR x) (toR y)
    rw [RCLike.conj_to_real, PhiR_comm]
  re_inner_nonneg x := by
    show 0 ≤ RCLike.re (PhiR (toR x) (toR x))
    simpa using PhiR_self_nonneg (toR x)
  add_left x y z := by
    show PhiR (toR (x + y)) (toR z) = PhiR (toR x) (toR z) + PhiR (toR y) (toR z)
    rw [toR_add, map_add, LinearMap.add_apply]
  smul_left x y r := by
    show PhiR (toR (r • x)) (toR y) = starRingEnd ℝ r * PhiR (toR x) (toR y)
    rw [toR_smul, map_smul, LinearMap.smul_apply, RCLike.conj_to_real, smul_eq_mul]

instance : SeminormedAddCommGroup HS := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ HS := InnerProductSpace.ofCore (𝕜 := ℝ) coreHS

theorem inner_HS (x y : HS) : inner ℝ x y = PhiR (toR x) (toR y) := rfl

/-- **The Hilbert space `K`:** the completion of `HinfR` for the form `PhiR`. -/
abbrev K : Type := UniformSpace.Completion HS

/-- The canonical map `HinfR → K`. -/
def eK : HinfR →ₗ[ℝ] K :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := HS)).toLinearMap

theorem eK_apply (x : HinfR) : eK x = ((ofR x : HS) : K) := rfl

theorem inner_eK (x y : HinfR) : inner ℝ (eK x) (eK y) = PhiR x y := by
  rw [eK_apply, eK_apply, UniformSpace.Completion.inner_coe]
  rfl

theorem norm_eK_sq (x : HinfR) : ‖eK x‖ ^ 2 = PhiR x x := by
  rw [← real_inner_self_eq_norm_sq, inner_eK]

theorem denseRange_eK : DenseRange eK :=
  (UniformSpace.Completion.denseRange_coe (α := HS) : DenseRange ((↑) : HS → K))

/-- `Uext m` as an equivalence of `H_∞` (inverse `Wext m`). -/
def UE (m : ℕ) (hm : 0 < m) : Hinf ≃ₗ[ℚ] Hinf :=
  LinearEquiv.ofLinearMap (Uext m hm) (Wext m hm)
    (LinearMap.ext fun z => Uext_comp_Wext m hm z) (LinearMap.ext fun z => Wext_comp_Uext m hm z)

/-- **The realified dilation** `Uext m ⊗ id` on `HinfR`. -/
def UR (m : ℕ) (hm : 0 < m) : HinfR ≃ₗ[ℝ] HinfR := (UE m hm).baseChange ℚ ℝ Hinf Hinf

@[simp] theorem UR_tmul (m : ℕ) (hm : 0 < m) (a : ℝ) (x : Hinf) :
    UR m hm (a ⊗ₜ[ℚ] x) = a ⊗ₜ[ℚ] Uext m hm x := rfl

/-- The realified dilation preserves the real form. -/
theorem PhiR_UR (m : ℕ) (hm : 0 < m) (x z : HinfR) : PhiR (UR m hm x) (UR m hm z) = PhiR x z := by
  induction x using TensorProduct.induction_on generalizing z with
  | zero => simp
  | tmul a x =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b z => simp [Phi_Uext]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

theorem norm_eK_UR (m : ℕ) (hm : 0 < m) (x : HinfR) : ‖eK (UR m hm x)‖ = ‖eK x‖ := by
  have h : ‖eK (UR m hm x)‖ ^ 2 = ‖eK x‖ ^ 2 := by rw [norm_eK_sq, norm_eK_sq, PhiR_UR]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- **The unitary dilation** `U_m` on `K`: the isometric extension of `Uext m ⊗ id`. -/
def UK (m : ℕ) (hm : 0 < m) : K ≃ₗᵢ[ℝ] K :=
  (UR m hm).extendOfIsometry eK eK denseRange_eK denseRange_eK (norm_eK_UR m hm)

theorem UK_eK (m : ℕ) (hm : 0 < m) (x : HinfR) : UK m hm (eK x) = eK (UR m hm x) := by
  rw [UK, LinearEquiv.extendOfIsometry_apply]
  exact LinearMap.extendOfNorm_eq denseRange_eK ⟨1, fun y => by simp [norm_eK_UR]⟩ x

theorem UK_ext {f g : K → K} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : HinfR, f (eK x) = g (eK x)) : f = g :=
  funext fun k => denseRange_eK.induction_on k (isClosed_eq hf hg) h

theorem UR_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (x : HinfR) :
    UR m hm (UR n hn x) = UR (m * n) (Nat.mul_pos hm hn) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [Uext_mul]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

theorem UR_one (x : HinfR) : UR 1 one_pos x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [Uext_one]
  | add u v hu hv => rw [map_add, hu, hv]

/-- `U_m U_n = U_{mn}` on `K`. -/
theorem UK_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (k : K) :
    UK m hm (UK n hn k) = UK (m * n) (Nat.mul_pos hm hn) k := by
  have := UK_ext (f := fun k => UK m hm (UK n hn k)) (g := fun k => UK (m * n) (Nat.mul_pos hm hn) k)
    (by fun_prop) (by fun_prop) (fun x => by simp only [UK_eK, UR_mul])
  exact congr_fun this k

/-- `U_1 = id` on `K`. -/
theorem UK_one (k : K) : UK 1 one_pos k = k := by
  have := UK_ext (f := fun k => UK 1 one_pos k) (g := fun k => k)
    (by fun_prop) (by fun_prop) (fun x => by simp only [UK_eK, UR_one])
  exact congr_fun this k

theorem UK_comm (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (k : K) :
    UK m hm (UK n hn k) = UK n hn (UK m hm k) := by
  rw [UK_mul, UK_mul]
  simp only [mul_comm]

#print axioms GppSmith.inner_eK
#print axioms GppSmith.UK_eK
#print axioms GppSmith.UK_mul
#print axioms GppSmith.UK_one

end GppSmith
