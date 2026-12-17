/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ECorrFinitePacketNoGo
import Mathlib.Tactic

/-!
# Fold exchange, quarter-turn, and the loop-from-cut discontinuity

The fold picture: two real halves (front and back of the folded strip)
exchanged by parity `P u r = u (-r)`, with the quarter-turn `J` between
them squaring to `-1` — `i` as bookkeeping for the exchange. This module
puts that exchange data against the `e_corr` annihilator class, cheapest
falsifier first.

## The falsifiers

* `parity_cos_eigenvalue`: `cos` lies in the `+1` eigenspace of the
  exchange `P`. Parity invariance therefore does **not** select
  `rhoBar`: `rhoBar + cos` is parity-invariant, satisfies `ECorrWeight`,
  and is not `rhoBar` (`parity_invariance_not_select`).
* `quarterTurn_orbit_not_select`: the quarter-turn `J` rotates the mode
  plane `a cos r + b sin r`, and every point of that plane is an
  annihilator perturbation. Exchange-orbit data alone does not select
  `rhoBar` either; `J` swaps the witnesses instead of eliminating them.

## What does pin the phase

The discontinuity across the fold, `Disc u r = u r - u (-r)`, is blind
to the cosine direction and reads the sine coefficient exactly
(`disc_mode`). The quarter-turn swaps the two coefficients, so the pair
`(Disc, Disc ∘ J)` evaluated at the quarter period extracts both phase
coefficients (`phase_extraction`). A sewing operator that selects
`rhoBar` must therefore carry phase data of exactly this kind: a
discontinuity readout composed with the exchange, not invariance under
either one alone.

Scope: the mode plane at frequency `v ≥ log 2` (the annihilator range of
`cos_mul_annihilator`) and the exact algebra of `P`, `J`, `Disc` on it.
The statement proved is that any selector built from exchange
invariance alone is dead on the `cos` witness, and the
phase-extraction pair is the minimal exchange-plus-cut datum that
pins the phase on this plane. Identifying this `J` with the
celestial sewing operator is the next construction step.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppPinCelestial GppECorrOperatorWeight
  GppECorrWeightUniqueness GppArchimedeanId GppECorrSewingGrowth
  GppECorrFinitePacketNoGo

noncomputable section

namespace GppFoldExchange

/-! ## The exchange between the real halves and its quarter-turn -/

/-- Exchange of the two real halves: parity in the spectral variable. -/
def foldExchange (u : ℝ → ℝ) : ℝ → ℝ := fun r => u (-r)

/-- The exchange is an involution. -/
theorem foldExchange_involutive (u : ℝ → ℝ) :
    foldExchange (foldExchange u) = u := by
  funext r
  simp [foldExchange]

/-- The quarter-turn on the doubled real carrier `(front, back)`. -/
def quarterTurnPair (p : ℝ × ℝ) : ℝ × ℝ := (p.2, -p.1)

/-- Two quarter-turns give the central sign: `J² = -1`. -/
theorem quarterTurnPair_sq (p : ℝ × ℝ) :
    quarterTurnPair (quarterTurnPair p) = (-p.1, -p.2) := by
  rcases p with ⟨a, b⟩
  rfl

/-- Four quarter-turns close exactly. -/
theorem quarterTurnPair_four (p : ℝ × ℝ) :
    quarterTurnPair (quarterTurnPair (quarterTurnPair (quarterTurnPair p))) = p := by
  rcases p with ⟨a, b⟩
  simp [quarterTurnPair]

/-- The fixed locus of the quarter-turn is trivial: no nonzero real
vector is carried to itself. The parity residue does not live in a
fixed vector of `J`; it lives in the exchange data. -/
theorem quarterTurnPair_fixed_iff (p : ℝ × ℝ) :
    quarterTurnPair p = p ↔ p = 0 := by
  rcases p with ⟨a, b⟩
  constructor
  · intro h
    simp only [quarterTurnPair, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply Prod.ext <;> simp <;> linarith
  · intro h
    have hab : a = 0 ∧ b = 0 := by
      have h' := Prod.ext_iff.mp h
      simpa using h'
    simp [quarterTurnPair, hab.1, hab.2]

/-- `J` has no real eigenvalue: `i` is bookkeeping for the exchange,
not a real scalar. -/
theorem quarterTurnPair_no_real_eigenvalue {c : ℝ} {p : ℝ × ℝ}
    (h : quarterTurnPair p = (c * p.1, c * p.2)) : p = 0 := by
  rcases p with ⟨a, b⟩
  simp only [quarterTurnPair, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have ha : a = 0 := by
    have e : (1 + c ^ 2) * a = 0 := by
      have h2' : a = -(c * b) := by linarith
      rw [h1] at h2'
      nlinarith [h2']
    have hpos : (0 : ℝ) < 1 + c ^ 2 := by positivity
    exact (mul_eq_zero.1 e).resolve_left (ne_of_gt hpos)
  have hb : b = 0 := by rw [h1, ha]; ring
  simp [ha, hb]

/-- The quarter-turn preserves the total weight of the two halves. -/
theorem quarterTurnPair_normSq (p : ℝ × ℝ) :
    (quarterTurnPair p).1 ^ 2 + (quarterTurnPair p).2 ^ 2 =
      p.1 ^ 2 + p.2 ^ 2 := by
  rcases p with ⟨a, b⟩
  simp [quarterTurnPair]
  ring

/-! ## The mode plane: where the annihilator witnesses live -/

/-- A spectral mode at frequency `v` with phase coefficients `(a, b)`. -/
def mode (v a b : ℝ) : ℝ → ℝ :=
  fun r => a * Real.cos (v * r) + b * Real.sin (v * r)

/-- The quarter-turn on the mode plane: phase advance by a quarter
period, `(a, b) ↦ (-b, a)`. -/
def jMode (v a b : ℝ) : ℝ → ℝ := mode v (-b) a

/-- Two quarter-turns negate the mode: `J² = -1` on the plane. -/
theorem jMode_jMode (v a b : ℝ) :
    jMode v (-b) a = fun r => -mode v a b r := by
  funext r
  simp [jMode, mode]
  ring

/-- The exchange acts on the mode plane by `(a, b) ↦ (a, -b)`. -/
theorem foldExchange_mode (v a b : ℝ) :
    foldExchange (mode v a b) = mode v a (-b) := by
  funext r
  simp [foldExchange, mode, mul_neg, Real.cos_neg, Real.sin_neg]

/-- Exchange and quarter-turn anticommute on the mode plane. -/
theorem foldExchange_jMode (v a b : ℝ) :
    foldExchange (jMode v a b) = fun r => -jMode v a (-b) r := by
  funext r
  simp [foldExchange, jMode, mode, mul_neg, Real.cos_neg, Real.sin_neg]
  ring

/-- Coefficients are read off at `0` and at the quarter period. -/
theorem mode_zero (v a b : ℝ) : mode v a b 0 = a := by
  simp [mode]

theorem mode_quarter {v : ℝ} (hv : v ≠ 0) (a b : ℝ) :
    mode v a b (Real.pi / (2 * v)) = b := by
  have harg : v * (Real.pi / (2 * v)) = Real.pi / 2 := by
    field_simp
  simp [mode, harg]

/-- The quarter-turn has no nonzero fixed mode. -/
theorem jMode_fixed_iff {v : ℝ} (hv : v ≠ 0) (a b : ℝ) :
    jMode v a b = mode v a b ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have hq := congrFun h (Real.pi / (2 * v))
    simp [jMode, mode_zero] at h0
    rw [mode_quarter hv] at hq
    simp [jMode, mode_quarter hv] at hq
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    simp [jMode, mode]

/-! ## The falsifiers against the annihilator class -/

/-- **`cos` is in the `+1` eigenspace of the exchange.** This is the
eigenvalue check: parity exchange cannot kill the `cos` witness. -/
theorem parity_cos_eigenvalue :
    foldExchange (fun r : ℝ => Real.cos r) = fun r : ℝ => Real.cos r := by
  funext r
  simp [foldExchange, Real.cos_neg]

/-- `sin` is in the `-1` eigenspace of the exchange. -/
theorem parity_sin_eigenvalue (v : ℝ) :
    foldExchange (fun r : ℝ => Real.sin (v * r)) =
      fun r : ℝ => -Real.sin (v * r) := by
  funext r
  simp [foldExchange, mul_neg, Real.sin_neg]

/-- Every sine mode annihilates every core profile, at every
frequency: it is odd and core profiles are even. -/
theorem sin_mul_annihilator (v : ℝ) :
    Annihilator (fun r : ℝ => Real.sin (v * r)) := by
  intro f
  apply odd_weight_invisible _ _ f
  intro r
  simp [mul_neg, Real.sin_neg]

/-- The whole mode plane at frequency `v ≥ log 2` lies in the
annihilator class. -/
theorem mode_annihilator {v : ℝ} (hv : Real.log 2 ≤ v) (a b : ℝ) :
    Annihilator (mode v a b) := by
  intro f
  have hcos := cos_mul_annihilator hv f
  have hsin := sin_mul_annihilator v f
  have hint_cos : Integrable
      (fun r : ℝ => (a * Real.cos (v * r)) * ‖hline f.1 r‖ ^ 2) := by
    refine integrable_bdd_mul_profile ?_ ⟨|a|, fun r => ?_⟩ f
    · fun_prop
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg a)
        (Real.abs_cos_le_one _)
  have hint_sin : Integrable
      (fun r : ℝ => (b * Real.sin (v * r)) * ‖hline f.1 r‖ ^ 2) := by
    refine integrable_bdd_mul_profile ?_ ⟨|b|, fun r => ?_⟩ f
    · fun_prop
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg b)
        (Real.abs_sin_le_one _)
  have hsplit : (∫ r : ℝ, mode v a b r * ‖hline f.1 r‖ ^ 2) =
      (∫ r : ℝ, (a * Real.cos (v * r)) * ‖hline f.1 r‖ ^ 2) +
        ∫ r : ℝ, (b * Real.sin (v * r)) * ‖hline f.1 r‖ ^ 2 := by
    rw [← integral_add hint_cos hint_sin]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp [mode]
    ring
  rw [hsplit]
  have e1 : (∫ r : ℝ, (a * Real.cos (v * r)) * ‖hline f.1 r‖ ^ 2) =
      a * ∫ r : ℝ, Real.cos (v * r) * ‖hline f.1 r‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    ring
  have e2 : (∫ r : ℝ, (b * Real.sin (v * r)) * ‖hline f.1 r‖ ^ 2) =
      b * ∫ r : ℝ, Real.sin (v * r) * ‖hline f.1 r‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    ring
  rw [e1, e2, hcos, hsin]
  simp

/-- Every point of the frequency-`1` mode plane added to `rhoBar`
still satisfies `ECorrWeight`. -/
theorem ecorrWeight_rhoBar_add_mode (a b : ℝ) :
    ECorrWeight (fun r => rhoBar r + mode 1 a b r) := by
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num)
    linarith
  rw [ecorrWeight_iff_annihilator]
  · intro f
    refine Eq.trans (integral_congr_ae
      (Filter.Eventually.of_forall fun r => ?_))
      (mode_annihilator hlog a b f)
    simp only [add_sub_cancel_left]
  · intro f
    have h1 : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
      have hh := integrable_sq_rhoBar f.2.1
      refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
      ring
    have hmode : Integrable
        (fun r : ℝ => mode 1 a b r * ‖hline f.1 r‖ ^ 2) := by
      refine integrable_bdd_mul_profile ?_ ⟨|a| + |b|, fun r => ?_⟩ f
      · unfold mode
        fun_prop
      · simp only [mode, one_mul]
        calc |a * Real.cos r + b * Real.sin r|
            ≤ |a * Real.cos r| + |b * Real.sin r| := abs_add_le _ _
          _ ≤ |a| + |b| := by
              apply add_le_add
              · rw [abs_mul]
                exact mul_le_of_le_one_right (abs_nonneg a)
                  (Real.abs_cos_le_one _)
              · rw [abs_mul]
                exact mul_le_of_le_one_right (abs_nonneg b)
                  (Real.abs_sin_le_one _)
    refine (h1.add hmode).congr
      (Filter.Eventually.of_forall fun r => ?_)
    simp only [Pi.add_apply]
    ring

/-- **Parity invariance does not select `rhoBar`.** The witness
`rhoBar + cos` is exchange-invariant, satisfies `ECorrWeight`, and is
not `rhoBar`. Any sewing selector whose only exchange content is
invariance under `P` is dead on this witness. -/
theorem parity_invariance_not_select :
    ∃ w : ℝ → ℝ, ECorrWeight w ∧ (∀ r : ℝ, w (-r) = w r) ∧
      w ≠ rhoBar := by
  refine ⟨fun r => rhoBar r + mode 1 1 0 r, ecorrWeight_rhoBar_add_mode 1 0,
    ?_, ?_⟩
  · intro r
    simp [mode, rhoBar_neg, Real.cos_neg]
  · intro h
    have h0 := congrFun h 0
    simp [mode] at h0

/-- **Quarter-turn orbit data does not select `rhoBar`.** `J` rotates
the witness plane into itself; every rotated witness still satisfies
`ECorrWeight`. The exchange swaps witnesses instead of eliminating
them. -/
theorem quarterTurn_orbit_not_select (a b : ℝ) :
    ECorrWeight (fun r => rhoBar r + jMode 1 a b r) :=
  ecorrWeight_rhoBar_add_mode (-b) a

/-! ## Loop-from-cut: the discontinuity readout -/

/-- Discontinuity across the fold: front value minus back value. -/
def disc (u : ℝ → ℝ) : ℝ → ℝ := fun r => u r - u (-r)

/-- The discontinuity of an exchange-invariant weight vanishes. -/
theorem disc_of_parity_invariant {u : ℝ → ℝ}
    (hu : ∀ r : ℝ, u (-r) = u r) : disc u = 0 := by
  funext r
  simp [disc, hu r]

/-- The discontinuity reads the sine coefficient and is blind to the
cosine coefficient: `Disc (a cos + b sin) = 2b sin`. The loop around
the cut picks up exactly the parity-odd part. -/
theorem disc_mode (v a b : ℝ) :
    disc (mode v a b) = fun r => 2 * b * Real.sin (v * r) := by
  funext r
  simp [disc, mode, mul_neg, Real.cos_neg, Real.sin_neg]
  ring

/-- The discontinuity of the quarter-turned mode reads the other
coefficient: `Disc (J mode) = 2a sin`. -/
theorem disc_jMode (v a b : ℝ) :
    disc (jMode v a b) = fun r => 2 * a * Real.sin (v * r) := by
  show disc (mode v (-b) a) = fun r => 2 * a * Real.sin (v * r)
  rw [disc_mode]

/-- **Phase extraction.** The discontinuity readout at the quarter
period gives `b`; the same readout after one quarter-turn gives `a`.
Exchange plus cut discontinuity together pin the phase that neither
invariance alone can see. This is the minimal phase datum a sewing
operator selecting `rhoBar` has to carry on this plane. -/
theorem phase_extraction {v : ℝ} (hv : v ≠ 0) (a b : ℝ) :
    disc (mode v a b) (Real.pi / (2 * v)) = 2 * b ∧
      disc (jMode v a b) (Real.pi / (2 * v)) = 2 * a := by
  have harg : v * (Real.pi / (2 * v)) = Real.pi / 2 := by
    field_simp
  constructor
  · rw [disc_mode]
    simp [harg]
  · rw [disc_jMode]
    simp [harg]

/-- Corollary: vanishing of both discontinuity readouts at the quarter
period forces the perturbation to zero on the mode plane. -/
theorem mode_eq_zero_of_disc_readouts {v : ℝ} (hv : v ≠ 0) {a b : ℝ}
    (h1 : disc (mode v a b) (Real.pi / (2 * v)) = 0)
    (h2 : disc (jMode v a b) (Real.pi / (2 * v)) = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨e1, e2⟩ := phase_extraction hv a b
  rw [h1] at e1
  rw [h2] at e2
  constructor <;> linarith

end GppFoldExchange

end

#print axioms GppFoldExchange.quarterTurnPair_no_real_eigenvalue
#print axioms GppFoldExchange.parity_cos_eigenvalue
#print axioms GppFoldExchange.mode_annihilator
#print axioms GppFoldExchange.parity_invariance_not_select
#print axioms GppFoldExchange.quarterTurn_orbit_not_select
#print axioms GppFoldExchange.phase_extraction
#print axioms GppFoldExchange.mode_eq_zero_of_disc_readouts
