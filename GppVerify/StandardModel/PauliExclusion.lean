import Mathlib.Tactic
import GppVerify.StandardModel.ChargedCAROrientationFock

/-!
# Pauli exclusion in the two-mode charged CAR core

Pauli exclusion, stated as its own theorem in the finite two-mode fermionic
Fock space of `ChargedCAROrientationFock`, with basis `|0>, |p>, |a>, |pa>`.

Creating the same fermion twice gives zero: `apDag * apDag = 0` and
`aaDag * aaDag = 0`.  There is no state with two particles in the particle
mode, and no state with two antiparticles in the antiparticle mode.  The
pair state `|pa>` holds one of each, which is a different mode, and is
exactly the state exclusion permits.

The occupation-number operators are projections, `Np * Np = Np` and
`Na * Na = Na`, so their eigenvalues are only `0` and `1`: each mode holds
at most one fermion.
-/

namespace GppChargedCAROrientationFock

/-- Pauli exclusion for the particle mode: creating a particle twice in a
    row gives zero.  No state carries two particles in the same mode. -/
theorem apDag_sq_zero : apDag * apDag = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [apDag, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Pauli exclusion for the antiparticle mode: creating an antiparticle
    twice in a row gives zero.  No state carries two antiparticles in the
    same mode. -/
theorem aaDag_sq_zero : aaDag * aaDag = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [aaDag, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Annihilating a particle twice in a row gives zero: the second
    annihilation finds the mode already empty. -/
theorem ap_sq_zero : ap * ap = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ap, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Annihilating an antiparticle twice in a row gives zero: the second
    annihilation finds the mode already empty. -/
theorem aa_sq_zero : aa * aa = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [aa, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The particle occupation number is a projection, so its eigenvalues are
    only `0` and `1`: the particle mode holds at most one particle. -/
theorem Np_idempotent : Np * Np = Np := by
  rw [number_operators_explicit.1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

/-- The antiparticle occupation number is a projection, so its eigenvalues
    are only `0` and `1`: the antiparticle mode holds at most one
    antiparticle. -/
theorem Na_idempotent : Na * Na = Na := by
  rw [number_operators_explicit.2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

/-- **Pauli exclusion.**  In the two-mode charged CAR core, creating the
    same fermion twice vanishes for both the particle and the antiparticle
    mode, and each occupation number is a projection with eigenvalues only
    `0` and `1`.  Each mode holds at most one fermion. -/
theorem pauli_exclusion :
    apDag * apDag = 0 ∧
    aaDag * aaDag = 0 ∧
    Np * Np = Np ∧
    Na * Na = Na :=
  ⟨apDag_sq_zero, aaDag_sq_zero, Np_idempotent, Na_idempotent⟩

end GppChargedCAROrientationFock
