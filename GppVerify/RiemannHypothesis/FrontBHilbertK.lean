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

theorem UK_congr {m n : ℕ} {hm : 0 < m} {hn : 0 < n} (h : m = n) (k : K) : UK m hm k = UK n hn k := by
  subst h; rfl

/-- Injectivity of `UK n` as a function. -/
theorem UK_injective (n : ℕ) (hn : 0 < n) : Function.Injective (UK n hn) := (UK n hn).injective

theorem num_pos' {q : ℚ} (hq : 0 < q) : 0 < q.num.toNat := by
  have := Rat.num_pos.2 hq
  omega

theorem num_cast' {q : ℚ} (hq : 0 < q) : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
  have h := Rat.num_pos.2 hq
  have : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg h.le
  exact_mod_cast this

/-- **The action of a positive rational** `q = m/n` on `K`: `U_m U_n⁻¹`. -/
def UKq (q : ℚ) (hq : 0 < q) : K ≃ₗᵢ[ℝ] K :=
  (UK q.den q.den_pos.ne'.bot_lt).symm.trans (UK q.num.toNat (num_pos' hq))

/-- `U_q` is determined by `q · b = a`: `U_q U_b = U_a`. -/
theorem UKq_UK {q : ℚ} (hq : 0 < q) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : q * b = a) (j : K) :
    UKq q hq (UK b hb j) = UK a ha j := by
  have hden : (0 : ℕ) < q.den := q.den_pos
  have hnat : q.num.toNat * b = a * q.den := by
    have h1 : (q.num : ℚ) = q * q.den := by
      have := Rat.mul_den_eq_num q
      exact this.symm
    have h2 : ((q.num.toNat * b : ℕ) : ℚ) = ((a * q.den : ℕ) : ℚ) := by
      push_cast
      rw [num_cast' hq, h1, ← hab]
      ring
    exact_mod_cast h2
  set j2 := (UK q.den hden).symm (UK b hb j) with hj2
  show UK q.num.toNat (num_pos' hq) j2 = UK a ha j
  apply UK_injective q.den hden
  have hj : UK q.den hden j2 = UK b hb j := (UK q.den hden).apply_symm_apply _
  have e1 : UK q.den hden (UK q.num.toNat (num_pos' hq) j2) =
      UK (q.num.toNat * b) (Nat.mul_pos (num_pos' hq) hb) j :=
    calc UK q.den hden (UK q.num.toNat (num_pos' hq) j2)
        = UK q.num.toNat (num_pos' hq) (UK q.den hden j2) := UK_comm _ _ _ _ _
      _ = UK q.num.toNat (num_pos' hq) (UK b hb j) := by rw [hj]
      _ = _ := UK_mul _ _ _ _ _
  have e2 : UK q.den hden (UK a ha j) = UK (q.den * a) (Nat.mul_pos hden ha) j := UK_mul _ _ _ _ _
  rw [e1, e2]
  exact UK_congr (by rw [hnat, mul_comm]) _

theorem mul_den_cast' {q : ℚ} (hq : 0 < q) : q * (q.den : ℚ) = ((q.num.toNat : ℕ) : ℚ) := by
  rw [num_cast' hq]; exact Rat.mul_den_eq_num q

/-- **The multiplicativity of the rational action:** `U_{qr} = U_q U_r` on `K`. -/
theorem UKq_mul {q r : ℚ} (hq : 0 < q) (hr : 0 < r) (k : K) :
    UKq (q * r) (mul_pos hq hr) k = UKq q hq (UKq r hr k) := by
  have hdq : 0 < q.den := q.den_pos
  have hdr : 0 < r.den := r.den_pos
  have hnq := num_pos' hq
  have hnr := num_pos' hr
  obtain ⟨j, rfl⟩ : ∃ j, UK (q.den * r.den) (Nat.mul_pos hdq hdr) j = k :=
    ⟨(UK (q.den * r.den) (Nat.mul_pos hdq hdr)).symm k, (UK _ _).apply_symm_apply k⟩
  have h1 : UKq (q * r) (mul_pos hq hr) (UK (q.den * r.den) (Nat.mul_pos hdq hdr) j) =
      UK (q.num.toNat * r.num.toNat) (Nat.mul_pos hnq hnr) j := by
    refine UKq_UK (mul_pos hq hr) _ _ ?_ j
    push_cast
    calc q * r * ((q.den : ℚ) * r.den) = (q * q.den) * (r * r.den) := by ring
      _ = _ := by rw [mul_den_cast' hq, mul_den_cast' hr]
  have h2 : UK (q.den * r.den) (Nat.mul_pos hdq hdr) j = UK r.den hdr (UK q.den hdq j) :=
    (UK_congr (mul_comm q.den r.den) j).trans (UK_mul r.den q.den hdr hdq j).symm
  rw [h1, h2, UKq_UK hr hnr hdr (mul_den_cast' hr), UK_comm, UKq_UK hq hnq hdq (mul_den_cast' hq),
    UK_mul]

/-- `U_1 = id`. -/
theorem UKq_one (k : K) : UKq 1 one_pos k = k := by
  obtain ⟨j, rfl⟩ : ∃ j, UK 1 one_pos j = k := ⟨(UK 1 one_pos).symm k, (UK _ _).apply_symm_apply k⟩
  have := UKq_UK (q := 1) one_pos (a := 1) (b := 1) one_pos one_pos (by simp) j
  rw [this]

#print axioms GppSmith.UKq_UK
#print axioms GppSmith.UKq_mul
#print axioms GppSmith.UKq_one
#print axioms GppSmith.inner_eK
#print axioms GppSmith.UK_eK
#print axioms GppSmith.UK_mul
#print axioms GppSmith.UK_one

end GppSmith
