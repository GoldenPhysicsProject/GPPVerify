/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Two-state determinant quartet detector, finite model

Finite two-state model of the v34 detector (lines 3183-3245).
Semigroup deflation: `q(S_h)² K(t) = Σ_ζ m_ζ q(e^{-hα_ζ})²
e^{-α_ζ t}`; off-line `α₀ = A + iB`, `B ≠ 0`, `q` vanishing at
the other alias values, surviving term
`2m Re(q(e^{-hα₀})² e^{-iBt})` negative along a sequence.

The two-state kernel is `K(t) = 2 Re(c e^{-(A+iB)t})`, written
here in real form with `c = u + iv`:
`K(t) = 2 e^{-At} (u cos Bt - v sin Bt)`. Its determinant
`D(T,s) = K(2T)K(2T+2s) - K(2T+s)²` satisfies the exact identity

  `D(T,s) = -4 (u²+v²) e^{-A(4T+2s)} sin²(Bs)`,

negative when `c ≠ 0` and `sin(Bs) ≠ 0`, and zero on-line at
`B = 0`. Detection theorem in the finite model, not an RH proof.
-/

namespace GppQuartetDetector

/-- Two-state kernel `K(t) = 2 Re(c e^{-(A+iB)t})`, `c = u + iv`,
in real form. -/
noncomputable def twoStateKernel (A B u v t : ℝ) : ℝ :=
  2 * Real.exp (-A * t) * (u * Real.cos (B * t) - v * Real.sin (B * t))

/-- **Exact determinant identity** for the two-state kernel. -/
theorem twoState_determinant (A B u v T s : ℝ) :
    twoStateKernel A B u v (2 * T) * twoStateKernel A B u v (2 * T + 2 * s) -
        twoStateKernel A B u v (2 * T + s) ^ 2 =
      -4 * (u ^ 2 + v ^ 2) * Real.exp (-A * (4 * T + 2 * s)) *
        Real.sin (B * s) ^ 2 := by
  unfold twoStateKernel
  have hexp : Real.exp (-A * (2 * T)) * Real.exp (-A * (2 * T + 2 * s)) =
      Real.exp (-A * (4 * T + 2 * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : (Real.exp (-A * (2 * T + s))) ^ 2 =
      Real.exp (-A * (4 * T + 2 * s)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hcos : Real.cos (B * (2 * T + 2 * s)) =
      Real.cos (B * (2 * T + s)) * Real.cos (B * s) -
        Real.sin (B * (2 * T + s)) * Real.sin (B * s) := by
    have : B * (2 * T + 2 * s) = B * (2 * T + s) + B * s := by ring
    rw [this, Real.cos_add]
  have hsin : Real.sin (B * (2 * T + 2 * s)) =
      Real.sin (B * (2 * T + s)) * Real.cos (B * s) +
        Real.cos (B * (2 * T + s)) * Real.sin (B * s) := by
    have : B * (2 * T + 2 * s) = B * (2 * T + s) + B * s := by ring
    rw [this, Real.sin_add]
  have hcos0 : Real.cos (B * (2 * T)) =
      Real.cos (B * (2 * T + s)) * Real.cos (B * s) +
        Real.sin (B * (2 * T + s)) * Real.sin (B * s) := by
    have : B * (2 * T) = B * (2 * T + s) - B * s := by ring
    rw [this, Real.cos_sub]
  have hsin0 : Real.sin (B * (2 * T)) =
      Real.sin (B * (2 * T + s)) * Real.cos (B * s) -
        Real.cos (B * (2 * T + s)) * Real.sin (B * s) := by
    have : B * (2 * T) = B * (2 * T + s) - B * s := by ring
    rw [this, Real.sin_sub]
  rw [hcos, hsin, hcos0, hsin0]
  have hpyth : Real.cos (B * s) ^ 2 + Real.sin (B * s) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hpyth2 : Real.cos (B * (2 * T + s)) ^ 2 +
      Real.sin (B * (2 * T + s)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hexp3 : Real.exp (-A * (2 * T)) * Real.exp (-A * (2 * T + 2 * s)) =
      (Real.exp (-A * (2 * T + s))) ^ 2 := by rw [hexp, hexp2]
  linear_combination
    (4 * (u * Real.cos (B * (2 * T + s)) - v * Real.sin (B * (2 * T + s))) *
      (u * Real.cos (B * (2 * T + s)) - v * Real.sin (B * (2 * T + s))) -
      4 * (u ^ 2 + v ^ 2) * Real.sin (B * s) ^ 2) * hexp3 +
    (-4 * Real.exp (-A * (4 * T + 2 * s)) *
      (u * Real.cos (B * (2 * T + s)) - v * Real.sin (B * (2 * T + s))) ^ 2 +
      4 * Real.exp (-A * (4 * T + 2 * s)) * (u ^ 2 + v ^ 2) *
        Real.sin (B * s) ^ 2) * hpyth +
    (4 * Real.exp (-A * (4 * T + 2 * s)) * (u ^ 2 + v ^ 2) *
      Real.cos (B * s) ^ 2) * hpyth2

/-- **Detection:** off-line (`sin(Bs) ≠ 0`) with `c ≠ 0`, the
determinant is strictly negative at every `T`. -/
theorem twoState_determinant_neg (A B u v T s : ℝ)
    (hc : u ^ 2 + v ^ 2 ≠ 0) (hs : Real.sin (B * s) ≠ 0) :
    twoStateKernel A B u v (2 * T) * twoStateKernel A B u v (2 * T + 2 * s) -
        twoStateKernel A B u v (2 * T + s) ^ 2 < 0 := by
  rw [twoState_determinant]
  have h1 : 0 < u ^ 2 + v ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hc)
  have h2 : 0 < Real.sin (B * s) ^ 2 := sq_pos_of_ne_zero hs
  have h3 := Real.exp_pos (-A * (4 * T + 2 * s))
  nlinarith [mul_pos (mul_pos h1 h3) h2]

/-- **On-line:** at `B = 0` the determinant vanishes identically. -/
theorem twoState_determinant_online (A u v T s : ℝ) :
    twoStateKernel A 0 u v (2 * T) * twoStateKernel A 0 u v (2 * T + 2 * s) -
        twoStateKernel A 0 u v (2 * T + s) ^ 2 = 0 := by
  rw [twoState_determinant]
  simp

end GppQuartetDetector

#print axioms GppQuartetDetector.twoState_determinant
#print axioms GppQuartetDetector.twoState_determinant_neg
#print axioms GppQuartetDetector.twoState_determinant_online
