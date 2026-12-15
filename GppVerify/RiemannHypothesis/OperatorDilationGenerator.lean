/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.Upstream.StoneTheorem
import Mathlib.Tactic

/-!
# Operator D: the dilation generator and reflection positivity

The dilation group on the completed test space is a strongly
continuous unitary group `U`; its generator `D = U.generator` is
self-adjoint on its dense domain by Stone's theorem
(`dilationGenerator_isSelfAdjoint`), with no reflection-positivity
hypothesis. Reflection positivity for a reflection `Θ` is the
separate statement `0 ≤ Re ⟪Θx, x⟫` for every `x`
(`ReflectionPositiveForm`).

The two are not equivalent. The trivial group on `ℂ` has
self-adjoint generator, while the reflection `Θ = -id` gives
`Re ⟪Θx, x⟫ = -‖x‖² < 0` for `x ≠ 0`
(`selfAdjoint_not_reflectionPositive`): essential self-adjointness
of the dilation generator holds by unitarity of dilation alone, and
reflection positivity is additional structure on the reflection,
not a condition on the generator's domain.
-/

open scoped InnerProductSpace

namespace GppOperatorD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- Reflection positivity of the form of a reflection `Θ`:
`0 ≤ Re ⟪Θx, x⟫` for every `x`. -/
def ReflectionPositiveForm (Θ : E → E) : Prop :=
  ∀ x : E, 0 ≤ (⟪Θ x, x⟫_ℂ).re

/-- **The dilation generator is self-adjoint** on its dense domain,
by Stone's theorem, with no reflection-positivity hypothesis. -/
theorem dilationGenerator_isSelfAdjoint
    (U : StronglyContinuousUnitaryGroup E) :
    IsSelfAdjoint U.generator :=
  U.isSelfAdjoint_generator

/-- The dilation generator's domain is dense in the completed test
space. -/
theorem dilationGenerator_domain_dense
    (U : StronglyContinuousUnitaryGroup E) :
    Dense (U.generator.domain : Set E) :=
  U.dense_domain

/-- The trivial dilation group on `ℂ`. -/
noncomputable def trivialGroup : StronglyContinuousUnitaryGroup ℂ where
  toFun _ := LinearIsometry.id
  map_zero' _ := rfl
  map_add' _ _ _ := rfl
  continuous' _ := continuous_const

/-- **Self-adjointness does not give reflection positivity.** The
trivial group's generator is self-adjoint, and the reflection
`Θ = -id` on `ℂ` is not reflection positive. -/
theorem selfAdjoint_not_reflectionPositive :
    IsSelfAdjoint trivialGroup.generator ∧
      ¬ ReflectionPositiveForm (fun x : ℂ => -x) := by
  refine ⟨trivialGroup.isSelfAdjoint_generator, ?_⟩
  intro h
  have h1 := h 1
  simp at h1
  norm_num at h1

end GppOperatorD

#print axioms GppOperatorD.dilationGenerator_isSelfAdjoint
#print axioms GppOperatorD.dilationGenerator_domain_dense
#print axioms GppOperatorD.selfAdjoint_not_reflectionPositive
