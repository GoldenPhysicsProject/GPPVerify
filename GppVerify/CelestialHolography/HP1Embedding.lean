/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.CelestialHolography.GrassmannianGr24
import Mathlib.Tactic

/-!
# The quaternionic locus in `Gr(2,4)`: finite/algebraic `HP¹` embedding

`J` is the standard quaternionic structure on `C^4`: antilinear,
`J (J v) = -v`, antiunitary. The `J`-invariant 2-planes form a locus
in the `Gr24` model, included by the subtype map, and the shadow
(orthogonal complement) restricts to the locus. Every point of the
locus is the quaternionic span `span {v, J v}` of any of its nonzero
vectors, and the affine quaternionic chart `q ↦ span {v q, J (v q)}`
is injective into the locus, with the plane at infinity outside the
chart. This is the finite/algebraic level of the `HP¹` embedding;
no manifold structure is claimed.
-/

namespace GppHP1Embedding

open GppGrassmannianGr24 Module

/-- The quaternionic structure on `C^4`, left multiplication by `j`
in each quaternionic coordinate pair. -/
noncomputable def J (v : Ambient) : Ambient :=
  (EuclideanSpace.equiv (Fin 4) ℂ).symm
    ![-(starRingEnd ℂ) (v 1), (starRingEnd ℂ) (v 0),
      -(starRingEnd ℂ) (v 3), (starRingEnd ℂ) (v 2)]

theorem J_apply (v : Ambient) :
    J v 0 = -(starRingEnd ℂ) (v 1) ∧ J v 1 = (starRingEnd ℂ) (v 0) ∧
    J v 2 = -(starRingEnd ℂ) (v 3) ∧ J v 3 = (starRingEnd ℂ) (v 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [J]

/-- `J` is additive. -/
theorem J_add (v w : Ambient) : J (v + w) = J v + J w := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [J, PiLp.add_apply] <;> abel

/-- `J` is antilinear. -/
theorem J_smul (c : ℂ) (v : Ambient) : J (c • v) = (starRingEnd ℂ) c • J v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [J, PiLp.smul_apply]

/-- **`J ^ 2 = -1`.** -/
theorem J_J (v : Ambient) : J (J v) = -v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [J]

/-- No nonzero vector is `J`-fixed: the falsifier separating `J ^ 2 = -1`
from a real structure. -/
theorem J_fixed_eq_zero {v : Ambient} (h : J v = v) : v = 0 := by
  have h2 := congrArg J h
  rw [J_J, h] at h2
  have h3 : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h2.symm
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

/-- `J` is antiunitary. -/
theorem inner_J_J (v w : Ambient) :
    @inner ℂ Ambient _ (J v) (J w) = (starRingEnd ℂ) (@inner ℂ Ambient _ v w) := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, J]
  ring

/-- `v` is orthogonal to `J v`. -/
theorem inner_self_J (v : Ambient) :
    @inner ℂ Ambient _ v (J v) = 0 := by
  have h := inner_J_J v (J v)
  rw [J_J] at h
  simp only [inner_neg_right] at h
  have hsymm : @inner ℂ Ambient _ (J v) v =
      (starRingEnd ℂ) (@inner ℂ Ambient _ v (J v)) :=
    (inner_conj_symm (J v) v).symm
  rw [hsymm] at h
  have h2 : (2 : ℂ) * (starRingEnd ℂ) (@inner ℂ Ambient _ v (J v)) = 0 := by
    linear_combination -h
  have h0 : (starRingEnd ℂ) (@inner ℂ Ambient _ v (J v)) = 0 :=
    (mul_eq_zero.1 h2).resolve_left (by norm_num)
  simpa using congrArg (starRingEnd ℂ) h0

/-- For nonzero `v`, `v` and `J v` are linearly independent. -/
theorem linearIndependent_pair_J {v : Ambient} (hv : v ≠ 0) :
    LinearIndependent ℂ ![v, J v] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hvv : @inner ℂ Ambient _ v v ≠ 0 := by
    simp [inner_self_eq_zero, hv]
  have ha : a = 0 := by
    have h := congrArg (@inner ℂ Ambient _ v) hab
    simp only [inner_add_right, inner_smul_right, inner_self_J,
      mul_zero, add_zero, inner_zero_right] at h
    exact (mul_eq_zero.1 h).resolve_right hvv
  have hb : b = 0 := by
    have h := congrArg (@inner ℂ Ambient _ (J v)) hab
    have hJJ : @inner ℂ Ambient _ (J v) (J v) ≠ 0 := by
      rw [inner_J_J]
      simp only [ne_eq, map_eq_zero]
      exact hvv
    have hJv : @inner ℂ Ambient _ (J v) v = 0 := by
      rw [(inner_conj_symm (J v) v).symm, inner_self_J]
      simp
    simp only [inner_add_right, inner_smul_right, hJv,
      mul_zero, zero_add, inner_zero_right] at h
    exact (mul_eq_zero.1 h).resolve_right hJJ
  exact ⟨ha, hb⟩

/-- The quaternionic span has finrank two. -/
theorem finrank_quatSpan {v : Ambient} (hv : v ≠ 0) :
    finrank ℂ (Submodule.span ℂ {v, J v}) = 2 := by
  have hset : ({v, J v} : Set Ambient) = Set.range ![v, J v] := by
    ext x
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
  rw [hset, finrank_span_eq_card (linearIndependent_pair_J hv)]
  simp

/-- The quaternionic span of a nonzero vector is a point of `Gr24`. -/
noncomputable def quatSpan {v : Ambient} (hv : v ≠ 0) : Gr24 :=
  ⟨Submodule.span ℂ {v, J v}, finrank_quatSpan hv⟩

/-- The `J`-invariant locus in `Gr(2,4)`. -/
def Locus : Type :=
  {K : Gr24 // ∀ v ∈ K.1, J v ∈ K.1}

/-- Inclusion of the locus into the `Gr24` model. -/
def Locus.inclusion (K : Locus) : Gr24 := K.1

theorem Locus.inclusion_injective : Function.Injective Locus.inclusion :=
  fun _ _ h => Subtype.ext h

/-- Quaternionic spans lie in the locus. -/
noncomputable def quatSpanLocus {v : Ambient} (hv : v ≠ 0) : Locus :=
  ⟨quatSpan hv, by
    intro w hw
    rw [quatSpan] at hw ⊢
    rw [Submodule.mem_span_pair] at hw ⊢
    obtain ⟨a, b, rfl⟩ := hw
    refine ⟨-(starRingEnd ℂ) b, (starRingEnd ℂ) a, ?_⟩
    rw [J_add, J_smul, J_smul, J_J]
    simp [smul_neg, neg_smul]
    abel⟩

/-- Every point of the locus is the quaternionic span of any of its
nonzero vectors. -/
theorem Locus.eq_quatSpan (K : Locus) {v : Ambient} (hvK : v ∈ K.1.1)
    (hv : v ≠ 0) : K.1.1 = Submodule.span ℂ {v, J v} := by
  apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
  · intro w hw
    rw [Submodule.mem_span_pair] at hw
    obtain ⟨a, b, rfl⟩ := hw
    exact K.1.1.add_mem (K.1.1.smul_mem a hvK)
      (K.1.1.smul_mem b (K.2 v hvK))
  · rw [finrank_quatSpan hv, K.1.2]

/-- **The shadow restricts to the locus:** the orthogonal complement
of a `J`-invariant plane is `J`-invariant. -/
noncomputable def Locus.shadow (K : Locus) : Locus :=
  ⟨GppGrassmannianGr24.shadow K.1, by
    intro v hv
    rw [GppGrassmannianGr24.shadow_eq_complement] at hv ⊢
    change v ∈ (K.1.1)ᗮ at hv
    change J v ∈ (K.1.1)ᗮ
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    have hJu : J u ∈ K.1.1 := K.2 u hu
    have h0 := hv (J u) hJu
    have h := inner_J_J u (J v)
    rw [J_J] at h
    simp only [inner_neg_right] at h
    rw [h0] at h
    simpa using (congrArg (starRingEnd ℂ) h).symm⟩

/-- Shadow on the locus is an involution. -/
theorem Locus.shadow_involutive (K : Locus) : K.shadow.shadow = K := by
  apply Subtype.ext
  exact GppGrassmannianGr24.shadow_involutive K.1

/-- Affine chart vector for a quaternionic coordinate pair. -/
noncomputable def chartVec (α β : ℂ) : Ambient :=
  (EuclideanSpace.equiv (Fin 4) ℂ).symm ![1, 0, α, β]

theorem chartVec_ne_zero (α β : ℂ) : chartVec α β ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Ambient => v 0) h
  simp [chartVec] at h0

/-- The affine quaternionic chart into the locus. -/
noncomputable def chart (α β : ℂ) : Locus :=
  quatSpanLocus (chartVec_ne_zero α β)

/-- **The chart is injective:** the coordinate pair is recovered from
the plane. -/
theorem chart_injective : Function.Injective (fun p : ℂ × ℂ => chart p.1 p.2) := by
  intro ⟨α, β⟩ ⟨α', β'⟩ h
  have hplane : Submodule.span ℂ {chartVec α β, J (chartVec α β)} =
      Submodule.span ℂ {chartVec α' β', J (chartVec α' β')} := by
    have := congrArg (fun K : Locus => K.1.1) h
    simpa [chart, quatSpanLocus, quatSpan] using this
  have hmem : chartVec α β ∈
      Submodule.span ℂ {chartVec α' β', J (chartVec α' β')} := by
    rw [← hplane]
    exact Submodule.subset_span (by simp)
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  have h0 := congrArg (fun v : Ambient => v 0) hab
  have h1 := congrArg (fun v : Ambient => v 1) hab
  have h2 := congrArg (fun v : Ambient => v 2) hab
  have h3 := congrArg (fun v : Ambient => v 3) hab
  simp [chartVec, J, PiLp.add_apply, PiLp.smul_apply] at h0 h1 h2 h3
  subst h0
  subst h1
  simp at h2 h3
  exact Prod.ext h2.symm h3.symm

/-- The plane at infinity, outside the affine chart. -/
noncomputable def infinity : Locus :=
  quatSpanLocus (v := (EuclideanSpace.equiv (Fin 4) ℂ).symm ![0, 0, 1, 0]) (by
    intro h
    have h2 := congrArg (fun v : Ambient => v 2) h
    simp at h2)

theorem infinity_not_mem_chart (α β : ℂ) : infinity ≠ chart α β := by
  intro h
  have hplane : Submodule.span ℂ {((EuclideanSpace.equiv (Fin 4) ℂ).symm ![0, 0, 1, 0] : Ambient),
        J ((EuclideanSpace.equiv (Fin 4) ℂ).symm ![0, 0, 1, 0] : Ambient)} =
      Submodule.span ℂ {chartVec α β, J (chartVec α β)} := by
    have := congrArg (fun K : Locus => K.1.1) h
    simpa [infinity, chart, quatSpanLocus, quatSpan] using this
  have hmem : chartVec α β ∈ Submodule.span ℂ {((EuclideanSpace.equiv (Fin 4) ℂ).symm ![0, 0, 1, 0] : Ambient),
      J ((EuclideanSpace.equiv (Fin 4) ℂ).symm ![0, 0, 1, 0] : Ambient)} := by
    rw [hplane]
    exact Submodule.subset_span (by simp)
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  have h0 := congrArg (fun v : Ambient => v 0) hab
  simp [chartVec, J, PiLp.add_apply, PiLp.smul_apply] at h0

end GppHP1Embedding

#print axioms GppHP1Embedding.J_J
#print axioms GppHP1Embedding.J_fixed_eq_zero
#print axioms GppHP1Embedding.inner_J_J
#print axioms GppHP1Embedding.linearIndependent_pair_J
#print axioms GppHP1Embedding.Locus.eq_quatSpan
#print axioms GppHP1Embedding.Locus.shadow_involutive
#print axioms GppHP1Embedding.chart_injective
#print axioms GppHP1Embedding.infinity_not_mem_chart
