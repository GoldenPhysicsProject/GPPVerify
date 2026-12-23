import Mathlib.Tactic
import GppVerify.StandardModel.WWIFOperatorCarrier
import GppVerify.StandardModel.ContactDiracHadamardBridge
import GppVerify.CelestialHolography.CelestialLightWeylIntertwiners

/-!
# Googly `t`, finite layer: one conjugate-after-swap pattern on two carriers, and the weight fork

Scope: **finite and algebraic**. No analytic lift, no operator on a function space, no zero of
`ζ`, no hypothesis standing for a conclusion.

## What is proved

1. **The pattern.** For any map `κ : H → H`, the sheet exchange `t_κ (a, b) = (κ b, κ a)` on
   `H × H`. If `κ` is an involution, additive and conjugate-homogeneous, so is `t_κ`
   (`sheetExchange_involutive`, `_add`, `_smul`); if a form `B` satisfies
   `B (κ x) (κ y) = conj (B x y)`, then `t_κ` is antiunitary for the pair form
   (`sheetExchange_pairIP`). It is natural in `κ`-equivariant maps (`sheetExchange_natural`).
2. **Daniel's `t` on the label carrier is this pattern.** Splitting `Lab = Bool × (Bool × Bool)`
   along the `t` label gives `Carrier ≃ SlotFn × SlotFn` (`toPair`, `ofPair`), and
   `danielT = ofPair ∘ t_κ ∘ toPair` with `κ` the pointwise conjugate (`danielT_eq_pattern`).
3. **The contact factor exchange is this pattern.** In the coordinate `z = (conj w₁, w₂)`,
   `w = contactToDirac u`, the relative complex orientation `J1` (`relativeJ`) is multiplication by
   `i` (`toZ_relativeJ`) and the factor exchange `E` is `t_conj` (`toZ_exchangeHalves`): the
   banked statement "`E` commutes with `J0` and anticommutes with `J1`" becomes "`E` is
   conjugate-linear for the complex structure `J1`" (`toZ_exchange_relativeJ`).
4. **Contact `E` is a one-slot restriction of `danielT`** (`contact_exchange_is_slot_restriction`),
   by naturality.
5. **The weight fork, two reality classes.** With `K` componentwise complex conjugation of a
   weight pair, and the tree's `parity` (swap) and `shadow`:
   * **Lorentzian class (leads).** Real spin, `Δ = h + h̄ = 1 + iν`, `J = h - h̄` real
   (helicity `±1, ±2`): `parity ∘ K = shadow` for all `(ν, J)`
   (`lorentzClass_parity_weightConj_eq_shadow`), and `K = shadow` iff `J = 0`.
   * **Split class (control).** The tree's principal family `(½+ia, ½+ib)`, `J = i(a-b)`
   imaginary, the real form the tree's ambitwistor geometry sits in: `K = shadow`
   (`splitClass_weightConj_eq_shadow`), `parity ∘ K = shadow` iff `a = b`, and
   `parity ∘ K = shadow ∘ parity` (`splitClass_parity_weightConj_eq_shadow_parity`): the
   parity leg is the extra factor there.
   The two classes differ by whether the sheet exchange is already inside the conjugation or must
   be composed with it. So "the sheet exchange is the shadow" is `parity ∘ K = shadow` and
   carries a reality class; every weight statement below names its class.

Three labels stay distinct until a dictionary theorem identifies them: the **sheet** label
(`t`, or the first/second component of a pair), the Bool **`h`** label (`Lab`), and the weight
**spin** `J = h - h̄`. The sheet exchange holds `q` and `h` and swaps the sheet
(`danielT_slot_fixed_sheet_swapped`); a helicity flip comes with the parity leg, which is
`parity` on weights. `parity` alone is linear and carries no conjugation, so
`parity = shadow` is false in general (the spine's non-identification of `P` with shadow
stands); the statement here is `parity ∘ K = shadow`.

At `d = 1` there is no spin: `J = 0`, both classes coincide, and `K = shadow = parity ∘ K`.
The `d = 1` carrier (`PSSTimeFlip.conjL2`, `PSSMellinDiag.mellinL2_conjL2`) therefore does not
discriminate the classes; the fork bites at `d = 2` with helicity.

## Scope and inputs

* The pattern lemmas take exactly the stated properties of `κ` and `B`; the instances discharge
  them for the pointwise conjugate on `Slot → ℂ`, for complex conjugation on `ℂ`, and for the
  tree's own `danielT`, `exchangeHalves`, `relativeJ`, `parity` and `shadow`.
* The weight statements are about weight pairs. The tie between the contact halves and the chiral
  weights `(h, h̄)`, or the positive/negative frequency sheets of the PSS carrier, is the external
  dictionary named in `AmbitwistorContactNeutralCone`; it is an input to the next layer and enters
  nothing below.
* The `d = 1` analytic carrier (`PSSTimeFlip.conjL2`, `PSSMellinDiag.mellinL2_conjL2`) is the next
  layer: its relation to this pattern is the first obligation after this module.
* The reality class: the Lorentzian real-`J` class (`Δ = 1 + iν`, `J` real) leads, with
  `parity ∘ weightConj = shadow` on the whole family; the split class (the tree's
  `principalWeights`, `J` imaginary) is the control, with `weightConj = shadow`. Every weight
  statement below names its class.
* No zero of `ζ` and no statement about the Riemann Hypothesis enters.

Daniel's identification (shadow as boundary CPT, `s = Δ` at `d = 1`, the fold) is Daniel's;
celestial holography and the shadow transform `Δ ↦ d − Δ` are Pasterski's framework.
-/

namespace GppGooglySheetExchange

open GppWWIFCarrier
open GppAmbitwistorContactNeutralCone
open GppAmbitwistorBicomplexOrientation
open GppContactDiracHadamardBridge
open GppCelestialLightWeylIntertwiners

/-! ## 1. The general pattern -/

section general

variable {H H' : Type*}

/-- Sheet exchange built from a map `κ` on one sheet: swap the sheets and apply `κ`. -/
def sheetExchange (κ : H → H) (p : H × H) : H × H := (κ p.2, κ p.1)

@[simp] theorem sheetExchange_apply (κ : H → H) (a b : H) :
    sheetExchange κ (a, b) = (κ b, κ a) := rfl

/-- If `κ` is an involution, so is the sheet exchange. -/
theorem sheetExchange_involutive {κ : H → H} (hκ : ∀ x, κ (κ x) = x) (p : H × H) :
    sheetExchange κ (sheetExchange κ p) = p := by
  obtain ⟨a, b⟩ := p
  simp [sheetExchange, hκ]

/-- If `κ` is additive, so is the sheet exchange. -/
theorem sheetExchange_add [Add H] {κ : H → H} (h : ∀ x y, κ (x + y) = κ x + κ y)
    (p q : H × H) :
    sheetExchange κ (p + q) = sheetExchange κ p + sheetExchange κ q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp [sheetExchange, h]

/-- If `κ` is conjugate-homogeneous, so is the sheet exchange. -/
theorem sheetExchange_smul [SMul ℂ H] {κ : H → H}
    (h : ∀ (c : ℂ) x, κ (c • x) = (starRingEnd ℂ) c • κ x) (c : ℂ) (p : H × H) :
    sheetExchange κ (c • p) = (starRingEnd ℂ) c • sheetExchange κ p := by
  obtain ⟨a, b⟩ := p
  simp [sheetExchange, h]

/-- The pair form on `H × H` built from a form `B` on one sheet. -/
def pairIP (B : H → H → ℂ) (x y : H × H) : ℂ := B x.1 y.1 + B x.2 y.2

/-- If `κ` conjugates the form `B`, the sheet exchange conjugates the pair form: it is
antiunitary for the pair form. -/
theorem sheetExchange_pairIP {κ : H → H} {B : H → H → ℂ}
    (hB : ∀ x y, B (κ x) (κ y) = (starRingEnd ℂ) (B x y)) (x y : H × H) :
    pairIP B (sheetExchange κ x) (sheetExchange κ y) = (starRingEnd ℂ) (pairIP B x y) := by
  simp only [pairIP, sheetExchange, hB, map_add]
  ring

/-- Naturality: a map `f` carrying `κ` to `κ'` carries the sheet exchange of `κ` to that of
`κ'`. -/
theorem sheetExchange_natural {κ : H → H} {κ' : H' → H'} {f : H → H'}
    (hf : ∀ x, f (κ x) = κ' (f x)) (p : H × H) :
    Prod.map f f (sheetExchange κ p) = sheetExchange κ' (Prod.map f f p) := by
  obtain ⟨a, b⟩ := p
  simp [sheetExchange, hf]

end general

/-! ## 2. Daniel's `t` on the label carrier -/

/-- The `(q, h)` slots of one sheet. -/
abbrev Slot := Bool × Bool

/-- A complex function on the slots of one sheet. -/
abbrev SlotFn := Slot → ℂ

/-- Pointwise conjugation on one sheet. -/
def kapSlot (f : SlotFn) : SlotFn := fun s => (starRingEnd ℂ) (f s)

theorem kapSlot_kapSlot (f : SlotFn) : kapSlot (kapSlot f) = f := by
  funext s
  simp [kapSlot]

theorem kapSlot_add (f g : SlotFn) : kapSlot (f + g) = kapSlot f + kapSlot g := by
  funext s
  simp [kapSlot]

theorem kapSlot_smul (c : ℂ) (f : SlotFn) : kapSlot (c • f) = (starRingEnd ℂ) c • kapSlot f := by
  funext s
  simp [kapSlot]

/-- Split the carrier along the `t` label: first component the `t = true` sheet. -/
def toPair (ψ : Carrier) : SlotFn × SlotFn :=
  (fun s => ψ (s.1, true, s.2), fun s => ψ (s.1, false, s.2))

/-- Reassemble a carrier vector from its two sheets. -/
def ofPair (p : SlotFn × SlotFn) : Carrier :=
  fun l => if l.2.1 then p.1 (l.1, l.2.2) else p.2 (l.1, l.2.2)

theorem ofPair_toPair (ψ : Carrier) : ofPair (toPair ψ) = ψ := by
  funext l
  obtain ⟨q, t, h⟩ := l
  cases t <;> rfl

theorem toPair_ofPair (p : SlotFn × SlotFn) : toPair (ofPair p) = p := by
  obtain ⟨a, b⟩ := p
  exact Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)

/-- **Daniel's `t` is the pattern.** On the two sheets, `danielT` swaps them and conjugates. -/
theorem toPair_danielT (ψ : Carrier) :
    toPair (danielT ψ) = sheetExchange kapSlot (toPair ψ) :=
  Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)

theorem danielT_eq_pattern (ψ : Carrier) :
    danielT ψ = ofPair (sheetExchange kapSlot (toPair ψ)) := by
  rw [← toPair_danielT, ofPair_toPair]

/-- The induced label map of `danielT`: `q` and `h` are held, the sheet `t` is swapped, and
the value is conjugated. -/
theorem danielT_slot_fixed_sheet_swapped (ψ : Carrier) (q t h : Bool) :
    danielT ψ (q, t, h) = (starRingEnd ℂ) (ψ (q, !t, h)) := by
  cases t <;> rfl

/-- The slot form: `⟨x, y⟩ = Σ conj (x s) · y s`. -/
def ipSlot (x y : SlotFn) : ℂ := ∑ s : Slot, (starRingEnd ℂ) (x s) * y s

theorem ipSlot_kapSlot (x y : SlotFn) :
    ipSlot (kapSlot x) (kapSlot y) = (starRingEnd ℂ) (ipSlot x y) := by
  simp [ipSlot, kapSlot, map_sum, map_mul]

/-- The carrier inner product is the pair form of the two sheets. -/
theorem ip_eq_pairIP (ψ φ : Carrier) :
    ip ψ φ = pairIP ipSlot (toPair ψ) (toPair φ) := by
  simp [ip, pairIP, ipSlot, toPair, Fintype.sum_prod_type]
  ring

/-- Antiunitarity of `danielT`, re-derived from the pattern. -/
theorem danielT_antiunitary_from_pattern (ψ φ : Carrier) :
    ip (danielT ψ) (danielT φ) = (starRingEnd ℂ) (ip ψ φ) := by
  rw [ip_eq_pairIP, ip_eq_pairIP, toPair_danielT, toPair_danielT,
    sheetExchange_pairIP ipSlot_kapSlot]

/-! ## 3. The contact factor exchange -/

/-- The `J1`-adapted complex coordinate on the contact screen, `z = (conj w₁, w₂)` with
`w = contactToDirac u`. -/
def toZ (u : ContactVector) : ℂ × ℂ :=
  ((starRingEnd ℂ) (halfToComplex u.1), halfToComplex u.2)

/-- **The contact factor exchange is the pattern** with `κ` complex conjugation on `ℂ`. -/
theorem toZ_exchangeHalves (u : ContactVector) :
    toZ (exchangeHalves u) = sheetExchange (starRingEnd ℂ) (toZ u) := by
  simp [toZ, exchangeHalves, sheetExchange]

/-- In the `z` coordinate the relative complex orientation `J1` is multiplication by `i`. -/
theorem toZ_relativeJ (u : ContactVector) :
    toZ (relativeJ u) = Complex.I • toZ u := by
  rcases u with ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩
  apply Prod.ext <;> apply Complex.ext <;>
    simp [toZ, relativeJ, quarter2, halfToComplex]

/-- Consequently the factor exchange is conjugate-linear for `J1`: `E J1 = - J1 E` in the
`z` coordinate, derived from the pattern rather than from the real-coordinate computation. -/
theorem toZ_exchange_relativeJ (u : ContactVector) :
    toZ (exchangeHalves (relativeJ u)) = -(Complex.I • toZ (exchangeHalves u)) := by
  rw [toZ_exchangeHalves, toZ_relativeJ, toZ_exchangeHalves,
    sheetExchange_smul (fun c x => map_mul (starRingEnd ℂ) c x)]
  simp only [Complex.conj_I]
  ext <;> simp

/-- The coordinate `toZ` is faithful. -/
theorem toZ_injective : Function.Injective toZ := by
  rintro ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩ ⟨⟨x0', x1'⟩, ⟨y0', y1'⟩⟩ h
  have h1 := congrArg (fun z => z.1) h
  have h2 := congrArg (fun z => z.2) h
  simp only [toZ, halfToComplex, Complex.ext_iff, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
  simp only [Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## 4. Contact `E` is a one-slot restriction of `danielT` -/

/-- Include one complex number into one slot of a sheet. -/
def inclSlot (s : Slot) (z : ℂ) : SlotFn := fun s' => if s' = s then z else 0

theorem inclSlot_conj (s : Slot) (z : ℂ) :
    inclSlot s ((starRingEnd ℂ) z) = kapSlot (inclSlot s z) := by
  funext s'
  by_cases h : s' = s <;> simp [inclSlot, kapSlot, h]

/-- The contact factor exchange, pushed into slot `s` of both sheets, is `danielT` applied to
the carrier vector carrying the contact vector in that slot. -/
theorem contact_exchange_is_slot_restriction (s : Slot) (u : ContactVector) :
    Prod.map (inclSlot s) (inclSlot s) (toZ (exchangeHalves u)) =
      toPair (danielT (ofPair (Prod.map (inclSlot s) (inclSlot s) (toZ u)))) := by
  rw [toZ_exchangeHalves, sheetExchange_natural (inclSlot_conj s), toPair_danielT,
    toPair_ofPair]

/-! ## 5. The weight fork: which reality class makes `swap ∘ conj` the shadow -/

/-- Componentwise complex conjugation of a weight pair: the antilinear piece. -/
def weightConj (w : WeightPair) : WeightPair := (starRingEnd ℂ w.1, starRingEnd ℂ w.2)

/-- On the tree's principal family `(½+ia, ½+ib)` (spin `h - h̄ = i(a-b)`, imaginary), plain
complex conjugation **is** the shadow. -/
theorem splitClass_weightConj_eq_shadow (a b : ℝ) :
    weightConj (principalWeights a b) = shadow (principalWeights a b) := by
  apply Prod.ext <;> simp [weightConj, shadow, principalWeights, Complex.ext_iff] <;> ring_nf

/-- There, `parity ∘ conj` sends `(a, b)` to `(-b, -a)`. -/
theorem splitClass_parity_weightConj (a b : ℝ) :
    parity (weightConj (principalWeights a b)) = principalWeights (-b) (-a) := by
  apply Prod.ext <;> simp [weightConj, parity, principalWeights, Complex.ext_iff]

/-- On the tree's principal family, `parity ∘ conj` is the shadow iff the spin is zero. -/
theorem splitClass_parity_weightConj_eq_shadow_iff (a b : ℝ) :
    parity (weightConj (principalWeights a b)) = shadow (principalWeights a b) ↔ a = b := by
  rw [splitClass_parity_weightConj, shadow_principal]
  constructor
  · intro h
    have := congrArg (fun w => w.1.im) h
    simp [principalWeights] at this
    linarith
  · rintro rfl
    rfl

/-- Split class: the parity leg is the extra factor, `parity ∘ K = shadow ∘ parity`. -/
theorem splitClass_parity_weightConj_eq_shadow_parity (a b : ℝ) :
    parity (weightConj (principalWeights a b)) = shadow (parity (principalWeights a b)) := by
  rw [splitClass_weightConj_eq_shadow, parity_shadow_commute]

/-- Lorentzian class: a real-spin family: `Δ = h + h̄ = 1 + iν`, `J = h - h̄` real. -/
noncomputable def lorentzWeights (ν J : ℝ) : WeightPair :=
  (⟨(1 + J) / 2, ν / 2⟩, ⟨(1 - J) / 2, ν / 2⟩)

theorem lorentzWeights_delta_spin (ν J : ℝ) :
    (lorentzWeights ν J).1 + (lorentzWeights ν J).2 = 1 + Complex.I * ν ∧
      (lorentzWeights ν J).1 - (lorentzWeights ν J).2 = J := by
  constructor <;> apply Complex.ext <;> simp [lorentzWeights] <;> ring

/-- On a real-spin family, `parity ∘ conj` **is** the shadow. -/
theorem lorentzClass_parity_weightConj_eq_shadow (ν J : ℝ) :
    parity (weightConj (lorentzWeights ν J)) = shadow (lorentzWeights ν J) := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [weightConj, parity, shadow, lorentzWeights] <;> ring

/-- There, plain conjugation is the shadow iff the spin is zero. -/
theorem lorentzClass_weightConj_eq_shadow_iff (ν J : ℝ) :
    weightConj (lorentzWeights ν J) = shadow (lorentzWeights ν J) ↔ J = 0 := by
  constructor
  · intro h
    have := congrArg (fun w => w.1.re) h
    simp [weightConj, shadow, lorentzWeights] at this
    linarith
  · rintro rfl
    apply Prod.ext <;> apply Complex.ext <;>
      simp [weightConj, shadow, lorentzWeights] <;> ring

/-- **Finite layer, packaged.** `danielT` is the conjugate-after-swap pattern and is antiunitary;
the contact factor exchange `E` is the same pattern in the `J1` coordinate, is conjugate-linear for
`J1`, and is `danielT` on the embedded subspace `inclSlot s` (an intertwining through the
embedding into slot `s` of both sheets, read back through `toPair`). The weight fork, Lorentzian
real-`J` class first: `parity ∘ weightConj = shadow` on `lorentzWeights ν J`, and
`weightConj = shadow ↔ J = 0` there; then the split control on `principalWeights a b`:
`weightConj = shadow`, and `parity ∘ weightConj = shadow ↔ a = b`. -/
theorem googly_t_finite_layer (s : Slot) (ψ φ : Carrier) (u : ContactVector) (a b ν J : ℝ) :
    danielT ψ = ofPair (sheetExchange kapSlot (toPair ψ)) ∧
    ip (danielT ψ) (danielT φ) = (starRingEnd ℂ) (ip ψ φ) ∧
    Prod.map (inclSlot s) (inclSlot s) (toZ (exchangeHalves u)) =
      toPair (danielT (ofPair (Prod.map (inclSlot s) (inclSlot s) (toZ u)))) ∧
    toZ (exchangeHalves u) = sheetExchange (starRingEnd ℂ) (toZ u) ∧
    toZ (relativeJ u) = Complex.I • toZ u ∧
    parity (weightConj (lorentzWeights ν J)) = shadow (lorentzWeights ν J) ∧
    (weightConj (lorentzWeights ν J) = shadow (lorentzWeights ν J) ↔ J = 0) ∧
    weightConj (principalWeights a b) = shadow (principalWeights a b) ∧
    (parity (weightConj (principalWeights a b)) = shadow (principalWeights a b) ↔ a = b) :=
  ⟨danielT_eq_pattern ψ, danielT_antiunitary_from_pattern ψ φ,
   contact_exchange_is_slot_restriction s u, toZ_exchangeHalves u, toZ_relativeJ u,
   lorentzClass_parity_weightConj_eq_shadow ν J, lorentzClass_weightConj_eq_shadow_iff ν J,
   splitClass_weightConj_eq_shadow a b, splitClass_parity_weightConj_eq_shadow_iff a b⟩

end GppGooglySheetExchange

#print axioms GppGooglySheetExchange.sheetExchange_involutive
#print axioms GppGooglySheetExchange.sheetExchange_pairIP
#print axioms GppGooglySheetExchange.sheetExchange_natural
#print axioms GppGooglySheetExchange.danielT_eq_pattern
#print axioms GppGooglySheetExchange.danielT_antiunitary_from_pattern
#print axioms GppGooglySheetExchange.toZ_exchangeHalves
#print axioms GppGooglySheetExchange.toZ_relativeJ
#print axioms GppGooglySheetExchange.toZ_exchange_relativeJ
#print axioms GppGooglySheetExchange.toZ_injective
#print axioms GppGooglySheetExchange.contact_exchange_is_slot_restriction
#print axioms GppGooglySheetExchange.splitClass_weightConj_eq_shadow
#print axioms GppGooglySheetExchange.splitClass_parity_weightConj_eq_shadow_iff
#print axioms GppGooglySheetExchange.splitClass_parity_weightConj_eq_shadow_parity
#print axioms GppGooglySheetExchange.danielT_slot_fixed_sheet_swapped
#print axioms GppGooglySheetExchange.lorentzClass_parity_weightConj_eq_shadow
#print axioms GppGooglySheetExchange.lorentzClass_weightConj_eq_shadow_iff
#print axioms GppGooglySheetExchange.googly_t_finite_layer
