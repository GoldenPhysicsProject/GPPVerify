/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.HemispherePair
import Mathlib.Tactic

/-!
# Joint eigenfunction of the prime defects

`s = Δ` regardless; this is the mechanism layer. The power
sequence `a_n = n^{-κ}` is a simultaneous eigenfunction of
every decimation operator: `D_p a = p^{-κ} a` for all `p` at
once. Eigen is therefore not extra arithmetic input on the
spectral side — the joint spectral basis diagonalizes all prime
defects by construction, and the eigenvalue phase
`p^{-iγ}` for `κ = 1/2 + iγ` lies on the unit circle, the
equator. Off the equator the modulus `p^{-Re κ}` moves off
`p^{-1/2}`: the `F_θ` control breaks exactly there.
-/

noncomputable section

namespace GppJointEigenfunction

open GppDecimationOperators GppPrimeDefectEigen GppPrimeScreeningOnset GppWittVirasoro

/-- Power coefficient sequence at label `κ`:
`a_n = exp(-κ log n)` for `n ≥ 1`, `a_0 = 0`. -/
def powerSeq (κ : ℂ) : ℕ → ℂ :=
  fun n => if n = 0 then 0 else Complex.exp (-κ * (Real.log n : ℂ))

/-- The power sequence is a joint eigenfunction: every
decimation acts by the scalar `exp(-κ log p)`, simultaneously
for all `p ≥ 1`. -/
theorem powerSeq_eigen (κ : ℂ) {p : ℕ} (hp : 1 ≤ p) :
    DecimationEigen (powerSeq κ) p
      (Complex.exp (-κ * (Real.log p : ℂ))) := by
  intro n
  by_cases hn : n = 0
  · simp [powerSeq, hn]
  · have hpn : p * n ≠ 0 := by
      apply mul_ne_zero _ hn
      omega
    simp only [powerSeq, if_neg hpn, if_neg hn]
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    rw [mul_add, neg_mul, Complex.exp_add]

/-- At the equator label `κ = 1/2 + iγ` the eigenvalue modulus
is `p^{-1/2}` exactly, independent of `γ`: the tempered phase
is `p^{-iγ}` on the unit circle. -/
theorem powerSeq_eigen_modulus_equator {p : ℕ} (hp : 0 < p)
    (γ : ℝ) :
    ‖Complex.exp (-(kappa γ) * (Real.log p : ℂ))‖ =
      Real.exp (-(Real.log p) / 2) :=
  eulerCoeff_kappa_abs hp γ

/-- The normalized phase `exp(-iγ log p)` is tempered: it lies
on the unit circle for every prime and every ordinate. -/
theorem phase_tempered (p : ℕ) (γ : ℝ) :
    Tempered (Complex.exp (-(Complex.I * (γ : ℂ)) *
      (Real.log p : ℂ))) := by
  unfold Tempered
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  simp

/-- Joint diagonalization, stated whole: one sequence, every
prime defect, scalar action. The spectral basis is the family
of power sequences; eigen is its defining property. -/
theorem joint_diagonalization (κ : ℂ) :
    ∀ p : ℕ, 1 ≤ p →
      decimate p (powerSeq κ) =
        fun n => Complex.exp (-κ * (Real.log p : ℂ)) *
          powerSeq κ n := by
  intro p hp
  exact decimationEigen_iff.mp (powerSeq_eigen κ hp)

end GppJointEigenfunction

end

#print axioms GppJointEigenfunction.powerSeq_eigen
#print axioms GppJointEigenfunction.joint_diagonalization
