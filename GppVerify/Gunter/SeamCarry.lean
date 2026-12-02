import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Seam-carry ledger on the circle (Gunter, §4)

Formalization of §4 of Don Gunter's *Lift, Phase, and a Seam-Carry Ledger on
the Flat Torus* (WodansEye Research Series, December 2026), the paper's one
named contribution: the lift–phase split (Definition 2), the seam-carry
(Definition 3), and the carry composition law (Proposition 4).

For a phase `θ ∈ [0, 1)` and a signed step `s`, the carry is
`C θ s = ⌊θ + s⌋`, the net seam-crossing count of the step. The composition
law is the floor decomposition identity: writing `θ + a` as its phase
`Int.fract (θ + a)` (the paper's `(θ + a) mod 1`) plus the integer carry
`C θ a`, the second step `b` crosses the seam from the new phase, and the
counts add.
-/

namespace GppGunterSeamCarry

/-- **Definition 2 (lift and phase), existence.** Every real `x` splits as
`x = ⌊x⌋ + Int.fract x` with the phase `Int.fract x ∈ [0, 1)`. -/
theorem lift_phase_split (x : ℝ) :
    x = ⌊x⌋ + Int.fract x ∧ Int.fract x ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨(Int.floor_add_fract x).symm,
    Set.mem_Ico.mpr ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩⟩

/-- **Definition 2 (lift and phase), uniqueness.** The split is forced: if
`x = K + θ` with `K : ℤ` and `θ ∈ [0, 1)`, then `K = ⌊x⌋` and
`θ = Int.fract x`. -/
theorem lift_phase_unique {x θ : ℝ} {K : ℤ} (hx : x = K + θ)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) : K = ⌊x⌋ ∧ θ = Int.fract x := by
  have hK : ⌊x⌋ = K := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [hx]; linarith [hθ.1]
    · rw [hx]; linarith [hθ.2]
  have h1 : θ = x - (K : ℝ) := by rw [hx]; ring
  have h2 : x - Int.fract x = (K : ℝ) := by
    have h := Int.self_sub_fract x
    rw [hK] at h
    exact h
  exact ⟨hK.symm, by linarith⟩

/-- **Definition 3 (seam-carry).** For a phase `θ` and a signed step `s`, the
net seam-crossing count of the step is `C θ s = ⌊θ + s⌋ ∈ ℤ`. -/
noncomputable def seamCarry (θ s : ℝ) : ℤ :=
  ⌊θ + s⌋

/-- The carry is the unique integer `n` with `(n : ℝ) ≤ θ + s < n + 1`:
exactly `n` seam crossings leave the displaced phase `θ + s - n` in
`[0, 1)`. -/
theorem seamCarry_eq_iff {θ s : ℝ} {n : ℤ} :
    seamCarry θ s = n ↔ (n : ℝ) ≤ θ + s ∧ θ + s < n + 1 :=
  Int.floor_eq_iff

/-- A step of length `0` crosses no seam: for a phase `θ ∈ [0, 1)`,
`C θ 0 = 0`. -/
theorem seamCarry_zero {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    seamCarry θ 0 = 0 := by
  rw [seamCarry_eq_iff]
  simp [hθ.1, hθ.2]

/-- The paper's `(θ + a) mod 1` is `Int.fract (θ + a)`, i.e.
`θ + a - ⌊θ + a⌋`. -/
theorem fract_eq_sub_floor (x : ℝ) : Int.fract x = x - ⌊x⌋ :=
  rfl

/-- The first move of Proposition 4's proof: `θ + a` splits as its phase
plus its carry, `θ + a = Int.fract (θ + a) + C θ a`. -/
theorem add_eq_fract_add_seamCarry (θ a : ℝ) :
    θ + a = Int.fract (θ + a) + (seamCarry θ a : ℝ) := by
  simp only [seamCarry]
  rw [add_comm (Int.fract (θ + a))]
  exact (Int.floor_add_fract (θ + a)).symm

/-- **Proposition 4 (carry composition law).** For all `θ ∈ [0, 1)` and all
`a b : ℝ`,
`C θ (a + b) = C θ a + C ((θ + a) mod 1, b)`.
(The identity holds for every real `θ`; the hypothesis is the paper's
quantification.) -/
theorem seamCarry_comp (θ : ℝ) (_hθ : θ ∈ Set.Ico (0 : ℝ) 1) (a b : ℝ) :
    seamCarry θ (a + b) = seamCarry θ a + seamCarry (Int.fract (θ + a)) b := by
  simp only [seamCarry]
  have h : θ + (a + b) = (Int.fract (θ + a) + b) + (⌊θ + a⌋ : ℝ) := by
    have h2 := Int.floor_add_fract (θ + a)
    linarith
  rw [h, Int.floor_add_intCast, add_comm]

end GppGunterSeamCarry

#print axioms GppGunterSeamCarry.lift_phase_split
#print axioms GppGunterSeamCarry.lift_phase_unique
#print axioms GppGunterSeamCarry.seamCarry_eq_iff
#print axioms GppGunterSeamCarry.seamCarry_zero
#print axioms GppGunterSeamCarry.add_eq_fract_add_seamCarry
#print axioms GppGunterSeamCarry.seamCarry_comp
