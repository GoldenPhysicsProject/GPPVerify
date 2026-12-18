/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Turbo)
-/
import GppVerify.StandardModel.WWIFOperatorCarrier
import GppVerify.RiemannHypothesis.DiskHaarInversion
import Mathlib.Tactic

/-!
# Shadow CPT, the fold, and the googly passage

Daniel, 2026-12-18. Shadow symmetry is boundary CPT. This module
packages, at exact label / representation / finite-model scope, the
structure around Daniel's CPT operator (`danielCPT` in
`WWIFOperatorCarrier`, where `q = C`, `h = P`, and little `t` is the
`t` in CPT):

* Daniel's `t` is the sheet exchange and arrow flip, antilinear and
  antiunitary; big `T`, thermodynamic reversal, is a different
  operation, and so is Wigner's `T`.
* The antiunitary reading: on the doubled pair the passage is a
  linear unitary sheet swap; conjugation appears only when the pair
  is read from one side.
* The fold is one time dimension, not two: the past of one side is
  the future of the other, and both futures are the other's past.
* Observables built from `x²` do not see the sign of the root:
  charge and time roots come in `±` pairs with the same square,
  while `χ = q t` is invariant under the simultaneous flip and
  parity `h` is the visible residue.
* The four-element orbit `{s, 1-s, s̄, 1-s̄}` collapses on the fold
  `Re s = 1/2` to the conjugate pair.
* In the disk coordinate `w = s / (1 - s)` the fold is the unit
  circle, the two half-planes are interior and exterior, and the
  four hemispheres are the four sign quadrants of the orbit.
* The googly passage: shadow sends `(Δ, J)` to `(d - Δ, -J)`, so
  helicity `λ` passes to `-λ`.

Scope: label, representation and finite-model statements, proved
exactly as stated. The prime sewing identity that would force the
zero spectrum onto the fold is a separate open proposition and is
not asserted or proved in this module.
-/

namespace GppShadowCPTFoldGoogly

open GppWWIFCarrier

/-! ## Daniel's `t`: sheet exchange and arrow flip -/

/-- The sheet a label sits on is its `t` label. -/
def sheetOf (l : Lab) : Bool := l.2.1

/-- Daniel's `t` exchanges the sheets: the `t` label flips, while
`q = C` and `h = P` are held by this leg alone. The simultaneous
flip of all three is `cptLabel`. -/
theorem danielT_label_sheet_exchange (l : Lab) :
    sheetOf (flipT l) = !sheetOf l ∧ (flipT l).1 = l.1 ∧
      (flipT l).2.2 = l.2.2 := by
  revert l; decide

theorem danielT_apply (ψ : Carrier) (l : Lab) :
    danielT ψ l = (starRingEnd ℂ) (ψ (flipT l)) := rfl

/-- Daniel's `t` is antilinear: the arrow flip carries conjugation. -/
theorem danielT_smul (c : ℂ) (ψ : Carrier) :
    danielT (c • ψ) = (starRingEnd ℂ) c • danielT ψ :=
  Tg_smul c ψ

theorem danielT_add (ψ φ : Carrier) :
    danielT (ψ + φ) = danielT ψ + danielT φ :=
  Tg_add ψ φ

/-- Daniel's `t` is antiunitary. -/
theorem danielT_antiunitary (ψ φ : Carrier) :
    ip (danielT ψ) (danielT φ) = (starRingEnd ℂ) (ip ψ φ) :=
  Tg_antiunitary ψ φ

theorem danielT_sq (ψ : Carrier) : danielT (danielT ψ) = ψ :=
  Tg_sq ψ

/-! ## Big `T` is not little `t`, and neither is Wigner's `T`

Big `T` is thermodynamic reversal: it reverses the entropy arrow.
At the scope of this finite label carrier it moves no `(q, t, h)`
label and conjugates nothing, so it is the identity on the carrier.
That is exactly what separates it from Daniel's little `t` (sheet
exchange with conjugation), from Daniel's CPT operator (the
simultaneous three-label flip with conjugation), and from Wigner's
`T` (which holds `χ = q t` and `h` fixed while reversing `t`). -/

/-- Big `T`, thermodynamic reversal, at label scope: no label moves. -/
def thermoLabel (l : Lab) : Lab := l

/-- Big `T` on the carrier at label scope: the identity. -/
def bigT (ψ : Carrier) : Carrier := ψ

theorem thermoLabel_ne_cptLabel : ∃ l : Lab, thermoLabel l ≠ cptLabel l := by
  decide

theorem thermoLabel_ne_flipT : ∃ l : Lab, thermoLabel l ≠ flipT l := by
  decide

theorem thermoLabel_ne_wignerLabel :
    ∃ l : Lab, thermoLabel l ≠ wignerLabel l := by
  decide

/-- Big `T` is not Daniel's little `t` as an operator: on the
constant `i` state, big `T` fixes the value and little `t`
conjugates it. -/
theorem bigT_ne_danielT : ∃ ψ : Carrier, bigT ψ ≠ danielT ψ := by
  refine ⟨fun _ => Complex.I, fun h => ?_⟩
  have h1 := congrFun h (true, true, true)
  simp only [bigT, danielT, Tg, flipT] at h1
  rw [Complex.ext_iff] at h1
  simp at h1
  norm_num at h1

/-- Big `T` is not Daniel's CPT operator. -/
theorem bigT_ne_danielCPT : ∃ ψ : Carrier, bigT ψ ≠ danielCPT ψ := by
  refine ⟨fun _ => Complex.I, fun h => ?_⟩
  have h1 := congrFun h (true, true, true)
  simp only [bigT, danielCPT, cptLabel] at h1
  rw [Complex.ext_iff] at h1
  simp at h1
  norm_num at h1

/-- Big `T` is not Wigner's `T`. -/
theorem bigT_ne_wignerT : ∃ ψ : Carrier, bigT ψ ≠ TW ψ := by
  refine ⟨fun _ => Complex.I, fun h => ?_⟩
  have h1 := congrFun h (true, true, true)
  simp only [bigT, TW, wignerLabel] at h1
  rw [Complex.ext_iff] at h1
  simp at h1
  norm_num at h1

/-- Daniel's little `t` is not Wigner's `T` at label scope: little
`t` flips `t` alone, Wigner also flips `q` to hold `χ` fixed. -/
theorem danielT_label_ne_wignerLabel :
    ∃ l : Lab, flipT l ≠ wignerLabel l := by
  decide

/-! ## The antiunitary reading: doubled pair unitary

The pair of holograms is one object. On the doubled carrier the
CPT passage is the sheet swap, which is linear and unitary with no
conjugation anywhere. Conjugation appears only in the one-sided
reading: a state of one hologram, embedded as the graph
`ψ ↦ (ψ, danielCPT ψ)`, has its second component presented through
conjugation, and the swap read on the first component is exactly
the antilinear antiunitary `danielCPT`. -/

/-- The doubled carrier: the two holograms as one pair. -/
abbrev Doubled := Carrier × Carrier

/-- Inner product on the doubled carrier. -/
def pairIP (x y : Doubled) : ℂ := ip x.1 y.1 + ip x.2 y.2

/-- The CPT passage on the doubled pair: sheet swap. -/
def pairSwap (x : Doubled) : Doubled := (x.2, x.1)

theorem pairSwap_pairSwap (x : Doubled) : pairSwap (pairSwap x) = x := rfl

/-- The doubled passage is linear: scalars pass through unconjugated. -/
theorem pairSwap_smul (c : ℂ) (x : Doubled) :
    pairSwap (c • x) = c • pairSwap x := rfl

theorem pairSwap_add (x y : Doubled) :
    pairSwap (x + y) = pairSwap x + pairSwap y := rfl

/-- The doubled passage is unitary: the pair inner product is
preserved exactly, with no conjugation. -/
theorem pairSwap_unitary (x y : Doubled) :
    pairIP (pairSwap x) (pairSwap y) = pairIP x y := by
  simp [pairIP, pairSwap, add_comm]

/-- One-sided embedding: a state of one hologram as the graph of
Daniel's CPT operator across the pair. The second component is the
same state read from the other side, presented through conjugation
composed with the simultaneous label flip. -/
def embed (ψ : Carrier) : Doubled := (ψ, danielCPT ψ)

theorem embed_snd_apply (ψ : Carrier) (l : Lab) :
    (embed ψ).2 l = (starRingEnd ℂ) (ψ (cptLabel l)) := rfl

/-- The sheet swap carries the graph of `ψ` to the graph of
`danielCPT ψ`: the doubled unitary passage and the one-sided
antiunitary operator are the same passage read two ways. -/
theorem pairSwap_embed (ψ : Carrier) :
    pairSwap (embed ψ) = embed (danielCPT ψ) := by
  simp [pairSwap, embed, danielCPT_sq]

/-- Read from one side, the doubled swap is Daniel's CPT operator. -/
theorem pairSwap_embed_fst (ψ : Carrier) :
    (pairSwap (embed ψ)).1 = danielCPT ψ := rfl

/-- The antiunitary reading packaged: linear unitary on the doubled
pair, antilinear antiunitary in the one-sided reading, and the two
readings agree on the graph. -/
theorem doubled_pair_unitary_one_sided_antiunitary
    (c : ℂ) (ψ φ : Carrier) (x y : Doubled) :
    pairSwap (c • x) = c • pairSwap x ∧
    pairIP (pairSwap x) (pairSwap y) = pairIP x y ∧
    pairSwap (pairSwap x) = x ∧
    pairSwap (embed ψ) = embed (danielCPT ψ) ∧
    danielCPT (c • ψ) = (starRingEnd ℂ) c • danielCPT ψ ∧
    ip (danielCPT ψ) (danielCPT φ) = (starRingEnd ℂ) (ip ψ φ) :=
  ⟨pairSwap_smul c x, pairSwap_unitary x y, pairSwap_pairSwap x,
   pairSwap_embed ψ, danielCPT_smul c ψ, danielCPT_antiunitary ψ φ⟩

/-! ## The fold: one time dimension

The fold is not a second time dimension. It is the other end of the
same time dimension: one signed coordinate, two arrows. The past of
one side is the future of the other, and both futures are the
other's past. The second forwards actually is backwards. -/

/-- The fold on the one time coordinate. -/
def foldTime (x : ℝ) : ℝ := -x

theorem foldTime_foldTime (x : ℝ) : foldTime (foldTime x) = x := by
  simp [foldTime]

/-- Distance from the fold is the same on both sides: one time
dimension, read from either end. -/
theorem abs_foldTime (x : ℝ) : |foldTime x| = |x| := by
  simp [foldTime]

/-- Signed time from sheet and distance: the two sheets are the two
signs of the one coordinate. -/
def signedTime (sheet : Bool) (τ : ℝ) : ℝ := if sheet then τ else -τ

/-- Sheet exchange negates signed time: the other end of the same
dimension. -/
theorem signedTime_sheet_exchange (sheet : Bool) (τ : ℝ) :
    signedTime (!sheet) τ = -signedTime sheet τ := by
  cases sheet <;> simp [signedTime]

theorem abs_signedTime (sheet : Bool) (τ : ℝ) :
    |signedTime sheet τ| = |τ| := by
  cases sheet <;> simp [signedTime]

/-- `Future arrow x y`: `y` is in the future of `x` under the arrow
`arrow` (`true` reads the coordinate forwards, `false` backwards). -/
def Future (arrow : Bool) (x y : ℝ) : Prop :=
  if arrow then x < y else y < x

/-- The past under one arrow is the future under the other. -/
def Past (arrow : Bool) (x y : ℝ) : Prop := Future (!arrow) x y

/-- Both futures are the other's past: each side's future is the
other side's past, on the same one coordinate. -/
theorem both_futures_others_past (x y : ℝ) :
    (Future true x y ↔ Past false x y) ∧
      (Future false x y ↔ Past true x y) := by
  simp [Future, Past]

/-- The past of one side is the future of the other, for either
arrow. -/
theorem past_one_side_future_other (arrow : Bool) (x y : ℝ) :
    Past arrow x y ↔ Future (!arrow) x y := Iff.rfl

/-- The fold exchanges future and past on the one coordinate. -/
theorem foldTime_future_iff_past (x y : ℝ) :
    Future true x y ↔ Past true (foldTime x) (foldTime y) := by
  simp [Future, Past, foldTime]

/-- The fold packaged: one coordinate, involution, distance
preserved, future and past exchanged between the two arrows. -/
theorem fold_one_time_dimension (x y : ℝ) :
    foldTime (foldTime x) = x ∧ |foldTime x| = |x| ∧
    (Future true x y ↔ Past false x y) ∧
    (Future false x y ↔ Past true x y) ∧
    (Future true x y ↔ Past true (foldTime x) (foldTime y)) :=
  ⟨foldTime_foldTime x, abs_foldTime x,
   (both_futures_others_past x y).1, (both_futures_others_past x y).2,
   foldTime_future_iff_past x y⟩

/-! ## `x²` observables and the sign of the root

An observable built from `x²` cannot see the sign of the root:
`+x` and `-x` have the same square. Charge and time enter the
presented charge as roots `q`, `t` with `χ = q t`; under Daniel's
CPT flip both roots change sign, `χ` is invariant, and parity `h`
is the visible residue. -/

/-- The two roots have the same square. -/
theorem sq_neg_root (x : ℂ) : (-x) ^ 2 = x ^ 2 := by ring

/-- Any observable factoring through the square is blind to the
sign of the root. -/
theorem observable_of_sq_sign_blind {α : Type*} (F : ℂ → α) (x : ℂ) :
    F ((-x) ^ 2) = F (x ^ 2) := by
  rw [sq_neg_root]

/-- Equal squares means equal or opposite roots: the root pair is
exactly `{x, -x}`. -/
theorem roots_pair {x y : ℂ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y :=
  (sq_eq_sq_iff_eq_or_eq_neg).mp h

/-- The sign of a label, as a real root: `true = +1`, `false = -1`. -/
def signOf (b : Bool) : ℝ := if b then 1 else -1

theorem signOf_sq (b : Bool) : (signOf b) ^ 2 = 1 := by
  cases b <;> simp [signOf]

theorem signOf_not (b : Bool) : signOf (!b) = -signOf b := by
  cases b <;> simp [signOf]

/-- The presented charge as a sign is the product of the charge
root and the time root: `χ = q t`. -/
theorem signOf_chi (l : Lab) :
    signOf (chi l) = signOf l.1 * signOf l.2.1 := by
  obtain ⟨q, t, h⟩ := l
  cases q <;> cases t <;> cases h <;> simp [chi, signOf]

/-- Under Daniel's CPT flip both roots change sign, so `χ = q t`
is invariant and parity flips: the parity residue. -/
theorem cpt_roots_flip_chi_invariant (l : Lab) :
    signOf (cptLabel l).1 = -signOf l.1 ∧
    signOf (cptLabel l).2.1 = -signOf l.2.1 ∧
    signOf (chi (cptLabel l)) = signOf (chi l) ∧
    signOf (cptLabel l).2.2 = -signOf l.2.2 := by
  obtain ⟨q, t, h⟩ := l
  cases q <;> cases t <;> cases h <;>
    simp [cptLabel, chi, signOf]

/-- The squares of all three roots are invariant under the flip:
`x²` observables see none of the three sign changes; the residue
that remains visible at label level is parity. -/
theorem cpt_root_squares_invariant (l : Lab) :
    (signOf (cptLabel l).1) ^ 2 = (signOf l.1) ^ 2 ∧
    (signOf (cptLabel l).2.1) ^ 2 = (signOf l.2.1) ^ 2 ∧
    (signOf (cptLabel l).2.2) ^ 2 = (signOf l.2.2) ^ 2 := by
  obtain ⟨q, t, h⟩ := l
  cases q <;> cases t <;> cases h <;> simp [cptLabel, signOf]

/-! ## The four orbit and its collapse on the fold

The orbit of `s` under shadow `s ↦ 1 - s` and conjugation is
`{s, 1 - s, s̄, 1 - s̄}`. On the fold `Re s = 1/2` the shadow and
the conjugate coincide, and the orbit collapses to the conjugate
pair `{s, s̄}`. -/

/-- The shadow involution at `d = 1`. -/
def shadow (s : ℂ) : ℂ := 1 - s

theorem shadow_shadow (s : ℂ) : shadow (shadow s) = s := by
  simp [shadow]

/-- Shadow and conjugation commute: the orbit is a Klein four. -/
theorem conj_shadow (s : ℂ) :
    (starRingEnd ℂ) (shadow s) = shadow ((starRingEnd ℂ) s) := by
  simp [shadow]

/-- The four orbit of `s`. -/
def orbit (s : ℂ) : Set ℂ :=
  {s, shadow s, (starRingEnd ℂ) s, shadow ((starRingEnd ℂ) s)}

theorem orbit_shadow (s : ℂ) : orbit (shadow s) = orbit s := by
  ext z
  simp only [orbit, Set.mem_insert_iff, Set.mem_singleton_iff,
    shadow_shadow, conj_shadow]
  tauto

theorem orbit_conj (s : ℂ) : orbit ((starRingEnd ℂ) s) = orbit s := by
  ext z
  simp only [orbit, Set.mem_insert_iff, Set.mem_singleton_iff,
    Complex.conj_conj, conj_shadow]
  tauto

/-- On the fold, shadow is conjugation. -/
theorem shadow_eq_conj_of_re_half {s : ℂ} (hs : s.re = 1 / 2) :
    shadow s = (starRingEnd ℂ) s := by
  apply Complex.ext <;> simp [shadow, hs] <;> linarith

/-- Off the fold, shadow moves the point. -/
theorem shadow_ne_self_of_re_ne_half {s : ℂ} (hs : s.re ≠ 1 / 2) :
    shadow s ≠ s := by
  intro h
  apply hs
  have h1 := congrArg Complex.re h
  simp [shadow] at h1
  linarith

/-- Collapse on the fold: the four orbit is the conjugate pair. -/
theorem orbit_collapse_on_fold {s : ℂ} (hs : s.re = 1 / 2) :
    orbit s = {s, (starRingEnd ℂ) s} := by
  have h1 : shadow s = (starRingEnd ℂ) s := shadow_eq_conj_of_re_half hs
  have h2 : shadow ((starRingEnd ℂ) s) = s := by
    rw [← conj_shadow, h1, Complex.conj_conj]
  ext z
  simp only [orbit, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2]
  tauto

/-- The four orbit, packaged: invariant under shadow and under
conjugation, and collapsed to the conjugate pair on the fold. -/
theorem four_orbit_collapse_on_fold {s : ℂ} (hs : s.re = 1 / 2) :
    orbit (shadow s) = orbit s ∧
    orbit ((starRingEnd ℂ) s) = orbit s ∧
    shadow s = (starRingEnd ℂ) s ∧
    orbit s = {s, (starRingEnd ℂ) s} :=
  ⟨orbit_shadow s, orbit_conj s, shadow_eq_conj_of_re_half hs,
   orbit_collapse_on_fold hs⟩

/-! ## Disk coordinate: unit circle and four hemispheres

In `w = s / (1 - s)` (`GppDiskHaarInversion.wOf`) the fold is the
unit circle, the left half-plane is the disk interior and the right
half-plane the exterior. The sign of `Im w` is the sign of `Im s`,
so the four hemispheres are the four quadrants cut by the fold and
the real axis, and the four orbit permutes them: shadow exchanges
interior with exterior, conjugation exchanges upper with lower. -/

open GppDiskHaarInversion in
/-- Conjugation in disk coordinates is conjugation. -/
theorem wOf_conj (s : ℂ) :
    wOf ((starRingEnd ℂ) s) = (starRingEnd ℂ) (wOf s) := by
  simp [wOf]

open GppDiskHaarInversion in
/-- The imaginary part in disk coordinates: `Im w = Im s / |1 - s|²`,
so its sign is the sign of `Im s`. -/
theorem im_wOf (s : ℂ) :
    (wOf s).im = s.im / Complex.normSq (1 - s) := by
  simp only [wOf, Complex.div_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  congr 1
  ring

open GppDiskHaarInversion in
theorem im_wOf_pos_iff {s : ℂ} (h1 : s ≠ 1) :
    0 < (wOf s).im ↔ 0 < s.im := by
  rw [im_wOf]
  have hpos : 0 < Complex.normSq (1 - s) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm h1))
  exact div_pos_iff_of_pos_right hpos

/-- The hemisphere quadrant of `s`: (right of the fold, above the
real axis). The four values are the four hemispheres. -/
noncomputable def quadrant (s : ℂ) : Bool × Bool :=
  (decide (1 / 2 < s.re), decide (0 < s.im))

/-- Shadow exchanges interior and exterior hemispheres and
reverses the upper/lower reading: both quadrant signs flip. -/
theorem quadrant_shadow {s : ℂ} (hre : s.re ≠ 1 / 2) (him : s.im ≠ 0) :
    quadrant (shadow s) = (!(quadrant s).1, !(quadrant s).2) := by
  have hre' : (1 / 2 < (shadow s).re) ↔ ¬ (1 / 2 < s.re) := by
    simp only [shadow, Complex.sub_re, Complex.one_re]
    constructor
    · intro h; linarith
    · intro h
      by_contra hc
      exact hre (by linarith [le_of_not_gt h, le_of_not_gt hc])
  have him' : (shadow s).im = -s.im := by simp [shadow]
  have e1 : decide (1 / 2 < (shadow s).re) = !(decide (1 / 2 < s.re)) := by
    by_cases h : 1 / 2 < s.re
    · have h' : ¬ (1 / 2 < (shadow s).re) := by
        rw [hre']; exact not_not_intro h
      rw [decide_eq_false h', decide_eq_true h]; rfl
    · have h' : 1 / 2 < (shadow s).re := hre'.mpr h
      rw [decide_eq_true h', decide_eq_false h]; rfl
  have e2 : decide (0 < (shadow s).im) = !(decide (0 < s.im)) := by
    by_cases h : 0 < s.im
    · have h' : ¬ (0 < (shadow s).im) := by rw [him']; linarith
      rw [decide_eq_false h', decide_eq_true h]; rfl
    · have hlt : s.im < 0 := lt_of_le_of_ne (le_of_not_gt h) him
      have h' : 0 < (shadow s).im := by rw [him']; linarith
      rw [decide_eq_true h', decide_eq_false h]; rfl
  simp only [quadrant]
  exact Prod.ext e1 e2

/-- Shadow composed with conjugation exchanges interior and
exterior while holding the upper/lower reading: this is the
hemisphere passage of the fold. -/
theorem quadrant_shadow_conj {s : ℂ} (hre : s.re ≠ 1 / 2) :
    quadrant (shadow ((starRingEnd ℂ) s)) =
      (!(quadrant s).1, (quadrant s).2) := by
  have hre' : (1 / 2 < (shadow ((starRingEnd ℂ) s)).re) ↔
      ¬ (1 / 2 < s.re) := by
    simp only [shadow, Complex.sub_re, Complex.one_re, Complex.conj_re]
    constructor
    · intro h; linarith
    · intro h
      by_contra hc
      exact hre (by linarith [le_of_not_gt h, le_of_not_gt hc])
  have him' : (shadow ((starRingEnd ℂ) s)).im = s.im := by simp [shadow]
  have e1 : decide (1 / 2 < (shadow ((starRingEnd ℂ) s)).re) =
      !(decide (1 / 2 < s.re)) := by
    by_cases h : 1 / 2 < s.re
    · have h' : ¬ (1 / 2 < (shadow ((starRingEnd ℂ) s)).re) := by
        rw [hre']; exact not_not_intro h
      rw [decide_eq_false h', decide_eq_true h]; rfl
    · have h' : 1 / 2 < (shadow ((starRingEnd ℂ) s)).re := hre'.mpr h
      rw [decide_eq_true h', decide_eq_false h]; rfl
  have e2 : decide (0 < (shadow ((starRingEnd ℂ) s)).im) =
      decide (0 < s.im) := by rw [him']
  simp only [quadrant]
  exact Prod.ext e1 e2

/-- Conjugation exchanges upper and lower hemispheres. -/
theorem quadrant_conj {s : ℂ} (him : s.im ≠ 0) :
    quadrant ((starRingEnd ℂ) s) = ((quadrant s).1, !(quadrant s).2) := by
  have e1 : decide (1 / 2 < ((starRingEnd ℂ) s).re) =
      decide (1 / 2 < s.re) := by simp
  have e2 : decide (0 < ((starRingEnd ℂ) s).im) =
      !(decide (0 < s.im)) := by
    by_cases h : 0 < s.im
    · have himc : ((starRingEnd ℂ) s).im = -s.im := by simp
      have h' : ¬ (0 < ((starRingEnd ℂ) s).im) := by rw [himc]; linarith
      rw [decide_eq_false h', decide_eq_true h]; rfl
    · have himc : ((starRingEnd ℂ) s).im = -s.im := by simp
      have hlt : s.im < 0 := lt_of_le_of_ne (le_of_not_gt h) him
      have h' : 0 < ((starRingEnd ℂ) s).im := by rw [himc]; linarith
      rw [decide_eq_true h', decide_eq_false h]; rfl
  simp only [quadrant]
  exact Prod.ext e1 e2

open GppDiskHaarInversion in
/-- The disk form packaged: fold is the unit circle, left is
interior, right is exterior, shadow is inversion, and the sign of
`Im w` is the sign of `Im s`. -/
theorem disk_unit_circle_hemispheres {s : ℂ} (hs : s ≠ 0) (h1 : s ≠ 1) :
    (‖wOf s‖ = 1 ↔ s.re = 1 / 2) ∧
    (‖wOf s‖ < 1 ↔ s.re < 1 / 2) ∧
    (1 < ‖wOf s‖ ↔ 1 / 2 < s.re) ∧
    wOf (shadow s) = 1 / wOf s ∧
    (0 < (wOf s).im ↔ 0 < s.im) :=
  ⟨norm_wOf_eq_one_iff s h1, norm_wOf_lt_one_iff s h1,
   norm_wOf_gt_one_iff s h1, wOf_shadow s hs h1, im_wOf_pos_iff h1⟩

/-! ## The googly passage

Shadow passage on representation labels: `(Δ, J) ↦ (d - Δ, -J)`.
Helicity `λ = J` passes to `-λ`; the pair of opposite helicities is
one googly pair, exchanged by shadow. At `d = 2` this is the
celestial shadow on `(Δ, J)`; at `d = 1` it is the `s = Δ` shadow
with its helicity reading. -/

/-- The googly shadow passage at dimension `d`. -/
def googlyShadow (d : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (d - p.1, -p.2)

theorem googlyShadow_fst (d : ℂ) (p : ℂ × ℂ) :
    (googlyShadow d p).1 = d - p.1 := rfl

theorem googlyShadow_snd (d : ℂ) (p : ℂ × ℂ) :
    (googlyShadow d p).2 = -p.2 := rfl

/-- Helicity reverses under shadow passage: `λ ↦ -λ`. -/
theorem helicity_flip (d lam : ℂ) (Δ : ℂ) :
    (googlyShadow d (Δ, lam)).2 = -lam := rfl

theorem googlyShadow_googlyShadow (d : ℂ) (p : ℂ × ℂ) :
    googlyShadow d (googlyShadow d p) = p := by
  obtain ⟨Δ, J⟩ := p
  simp [googlyShadow]

/-- The googly pair is invariant as a pair: shadow exchanges its
two members and nothing leaves the pair. -/
theorem googly_pair_invariant (d : ℂ) (p : ℂ × ℂ) :
    ({googlyShadow d p, googlyShadow d (googlyShadow d p)} : Set (ℂ × ℂ)) =
      {p, googlyShadow d p} := by
  rw [googlyShadow_googlyShadow]
  exact Set.pair_comm _ _

/-- A googly pair with nonzero helicity has two distinct members:
opposite helicities are genuinely exchanged, not fixed. -/
theorem googly_pair_distinct {d : ℂ} {p : ℂ × ℂ} (hJ : p.2 ≠ 0) :
    googlyShadow d p ≠ p := by
  intro h
  apply hJ
  have h2 := congrArg Prod.snd h
  simp only [googlyShadow] at h2
  linear_combination -h2 / 2

/-- Fixed labels of the googly passage sit on the fold with zero
helicity: `Δ = d / 2` and `J = 0`. -/
theorem googlyShadow_eq_self_iff {d : ℂ} {p : ℂ × ℂ} :
    googlyShadow d p = p ↔ p.1 = d / 2 ∧ p.2 = 0 := by
  obtain ⟨Δ, J⟩ := p
  simp only [googlyShadow, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination -h1 / 2
    · linear_combination -h2 / 2
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination -2 * h1
    · rw [h2]; simp

/-- Spin-two googly exchange: `+2` helicity passes to `-2`. -/
theorem graviton_helicity_passage (d Δ : ℂ) :
    googlyShadow d (Δ, 2) = (d - Δ, -2) := rfl

/-- Spin-one googly exchange: `+1` helicity passes to `-1`. -/
theorem gauge_helicity_passage (d Δ : ℂ) :
    googlyShadow d (Δ, 1) = (d - Δ, -1) := rfl

/-- At `d = 1` the googly passage is the `s = Δ` shadow
`s ↦ 1 - s` together with the helicity flip. -/
theorem googlyShadow_d1 (Δ J : ℂ) :
    googlyShadow 1 (Δ, J) = (shadow Δ, -J) := rfl

/-- At `d = 2` the googly passage is the celestial shadow
`(Δ, J) ↦ (2 - Δ, -J)`. -/
theorem googlyShadow_d2 (Δ J : ℂ) :
    googlyShadow 2 (Δ, J) = (2 - Δ, -J) := rfl

/-- The label form of the helicity flip: Daniel's CPT flip reverses
the parity/helicity label `h`, which is the visible residue. -/
theorem googly_label_helicity_flip (l : Lab) :
    (cptLabel l).2.2 = !l.2.2 :=
  danielCPT_parity_residue l

/-! ## The shadow CPT fold googly package -/

/-- **Shadow CPT fold googly, packaged.** Daniel's `t` sheet
exchange and arrow flip; `q = C`, `h = P`, little `t` in CPT with
big `T` thermodynamic and Wigner `T` both distinct; `χ = q t`
invariant with parity the residue; doubled pair unitary with
one-sided antiunitary reading; one time dimension with past and
future exchanged; `x²` observables blind to the root sign; four
orbit collapsing on the fold; disk unit circle with four
hemispheres; googly passage `(Δ, J) ↦ (d - Δ, -J)`, `λ ↦ -λ`.
Exact label / representation / finite-model scope; the prime
sewing identity is a separate open proposition, not asserted here. -/
theorem shadow_cpt_fold_googly (c : ℂ) (ψ φ : Carrier) (l : Lab)
    (x y : ℝ) (d Δ lam : ℂ) :
    danielT (c • ψ) = (starRingEnd ℂ) c • danielT ψ ∧
    ip (danielT ψ) (danielT φ) = (starRingEnd ℂ) (ip ψ φ) ∧
    (∃ ψ' : Carrier, bigT ψ' ≠ danielT ψ') ∧
    (∃ l' : Lab, flipT l' ≠ wignerLabel l') ∧
    chi (cptLabel l) = chi l ∧
    (cptLabel l).2.2 = !l.2.2 ∧
    pairSwap (embed ψ) = embed (danielCPT ψ) ∧
    pairIP (pairSwap (embed ψ)) (pairSwap (embed φ)) =
      pairIP (embed ψ) (embed φ) ∧
    (Future true x y ↔ Past false x y) ∧
    (Future false x y ↔ Past true x y) ∧
    (-lam) ^ 2 = lam ^ 2 ∧
    googlyShadow d (Δ, lam) = (d - Δ, -lam) :=
  ⟨danielT_smul c ψ, danielT_antiunitary ψ φ, bigT_ne_danielT,
   danielT_label_ne_wignerLabel, danielCPT_chi_invariant l,
   danielCPT_parity_residue l, pairSwap_embed ψ,
   pairSwap_unitary (embed ψ) (embed φ),
   (both_futures_others_past x y).1, (both_futures_others_past x y).2,
   sq_neg_root lam, rfl⟩

end GppShadowCPTFoldGoogly

#print axioms GppShadowCPTFoldGoogly.shadow_cpt_fold_googly
#print axioms GppShadowCPTFoldGoogly.doubled_pair_unitary_one_sided_antiunitary
#print axioms GppShadowCPTFoldGoogly.four_orbit_collapse_on_fold
#print axioms GppShadowCPTFoldGoogly.disk_unit_circle_hemispheres
#print axioms GppShadowCPTFoldGoogly.googly_pair_invariant
#print axioms GppShadowCPTFoldGoogly.fold_one_time_dimension
