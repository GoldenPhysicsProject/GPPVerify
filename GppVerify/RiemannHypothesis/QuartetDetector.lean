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

/-- Abstract determinant algebra in rotated coordinates. -/
theorem determinant_algebra (X Y c sn e1 e2 em E w : ℝ)
    (hexp : e1 * e2 = E) (hexp2 : em ^ 2 = E)
    (hpyth : c ^ 2 + sn ^ 2 = 1) (hXY : X ^ 2 + Y ^ 2 = w) :
    (2 * e1 * (X * c + Y * sn)) * (2 * e2 * (X * c - Y * sn)) -
        (2 * em * X) ^ 2 = -4 * w * E * sn ^ 2 := by
  linear_combination
    (4 * (X * c + Y * sn) * (X * c - Y * sn)) * hexp +
    (-4 * X ^ 2) * hexp2 +
    (8 * E * X ^ 2) * hpyth +
    (-4 * E * sn ^ 2) * hXY

/-- **Exact determinant identity** for the two-state kernel. -/
theorem twoState_determinant (A B u v T s : ℝ) :
    twoStateKernel A B u v (2 * T) * twoStateKernel A B u v (2 * T + 2 * s) -
        twoStateKernel A B u v (2 * T + s) ^ 2 =
      -4 * (u ^ 2 + v ^ 2) * Real.exp (-A * (4 * T + 2 * s)) *
        Real.sin (B * s) ^ 2 := by
  set θ := B * (2 * T + s) with hθ
  set φ := B * s with hφ
  set X := u * Real.cos θ - v * Real.sin θ with hX
  set Y := u * Real.sin θ + v * Real.cos θ with hY
  have hXY : X ^ 2 + Y ^ 2 = u ^ 2 + v ^ 2 := by
    rw [hX, hY]
    have h := Real.cos_sq_add_sin_sq θ
    nlinarith [h]
  have hmid : twoStateKernel A B u v (2 * T + s) =
      2 * Real.exp (-A * (2 * T + s)) * X := rfl
  have hleft : twoStateKernel A B u v (2 * T) =
      2 * Real.exp (-A * (2 * T)) * (X * Real.cos φ + Y * Real.sin φ) := by
    unfold twoStateKernel
    have h1 : B * (2 * T) = θ - φ := by rw [hθ, hφ]; ring
    rw [h1, Real.cos_sub, Real.sin_sub, hX, hY]
    ring
  have hright : twoStateKernel A B u v (2 * T + 2 * s) =
      2 * Real.exp (-A * (2 * T + 2 * s)) * (X * Real.cos φ - Y * Real.sin φ) := by
    unfold twoStateKernel
    have h1 : B * (2 * T + 2 * s) = θ + φ := by rw [hθ, hφ]; ring
    rw [h1, Real.cos_add, Real.sin_add, hX, hY]
    ring
  have hexp : Real.exp (-A * (2 * T)) * Real.exp (-A * (2 * T + 2 * s)) =
      Real.exp (-A * (4 * T + 2 * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : (Real.exp (-A * (2 * T + s))) ^ 2 =
      Real.exp (-A * (4 * T + 2 * s)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hleft, hright, hmid, hφ]
  have hpyth : Real.cos (B * s) ^ 2 + Real.sin (B * s) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have h := determinant_algebra X Y (Real.cos (B * s)) (Real.sin (B * s))
    (Real.exp (-A * (2 * T))) (Real.exp (-A * (2 * T + 2 * s)))
    (Real.exp (-A * (2 * T + s))) (Real.exp (-A * (4 * T + 2 * s)))
    (u ^ 2 + v ^ 2) hexp hexp2 hpyth hXY
  rw [h]
  ring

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
