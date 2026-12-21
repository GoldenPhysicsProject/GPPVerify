/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1SieveAlgebra

/-!
# Theta-kernel Euler sieve, layer 2: `K_N = Φ Q_N Φ†`

On `H = L²((0,∞), dx)` put `K = Φ Φ†` (a bounded positive operator) and define the sieved
operators `K_N = ∑_{d ∣ P_N} μ(d) U_d K U_d†`. Using the intertwinings
`U_d Φ = Φ C_d` and `T U_d† = D_d T` of layer 6 of `Φ_{g₁}`, this is
`K_N = Φ Q_N Φ†` with `Q_N` the coprime restriction of layer 1.
-/

noncomputable section

namespace GppPhiG1SieveKernel

open GppPhiG1Gram GppPhiG1Operator GppPhiG1Dilation GppPhiG1Intertwine GppPhiG1SieveAlgebra
  ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The bounded positive operator `K = Φ Φ†` on `H`. -/
def Kop : H →L[ℂ] H := Phi.comp T

/-- `U_d` for a natural number `d` (zero for `d = 0`). -/
def Ud (d : ℕ) : H →L[ℂ] H := if h : 0 < d then U ⟨d, h⟩ else 0

/-- The sieved operator `K_N = ∑_{d ∣ P_N} μ(d) U_d K U_d†`. -/
def Ksieve (N : ℕ) : H →L[ℂ] H :=
  ∑ d ∈ (primorial N).divisors,
    ((μ d : ℤ) : ℂ) • (Ud d).comp (Kop.comp (ContinuousLinearMap.adjoint (Ud d)))

theorem Ud_term (d : ℕ) (hd : 0 < d) :
    (Ud d).comp (Kop.comp (ContinuousLinearMap.adjoint (Ud d))) =
      Phi.comp ((PdN d).comp T) := by
  simp only [Ud, PdN, hd, ↓reduceDIte]
  set p : ℕ+ := ⟨d, hd⟩
  have h1 : (U p).comp Phi = Phi.comp (C p) := (Phi_comp_C p).symm
  have h2 : T.comp (ContinuousLinearMap.adjoint (U p)) = (D p).comp T := T_comp_U_adjoint p
  calc (U p).comp (Kop.comp (ContinuousLinearMap.adjoint (U p)))
      = ((U p).comp Phi).comp (T.comp (ContinuousLinearMap.adjoint (U p))) := by
        simp only [Kop]; rfl
    _ = (Phi.comp (C p)).comp ((D p).comp T) := by rw [h1, h2]
    _ = Phi.comp ((Pd p).comp T) := by
        simp only [Pd]; rfl

/-- **`K_N = Φ Q_N Φ†`.** -/
theorem Ksieve_eq (N : ℕ) : Ksieve N = Phi.comp ((Qsieve N).comp T) := by
  unfold Ksieve Qsieve
  have : ∀ d ∈ (primorial N).divisors,
      ((μ d : ℤ) : ℂ) • (Ud d).comp (Kop.comp (ContinuousLinearMap.adjoint (Ud d))) =
        Phi.comp ((((μ d : ℤ) : ℂ) • PdN d).comp T) := by
    intro d hd
    rw [Ud_term d (Nat.pos_of_mem_divisors hd)]
    ext x
    simp
  rw [Finset.sum_congr rfl this]
  ext x
  simp [map_sum]

end GppPhiG1SieveKernel
