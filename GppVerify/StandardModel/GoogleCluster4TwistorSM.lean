/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Muse Spark)
-/
import Mathlib.Tactic
import GppVerify.StandardModel.WhichWayForwardNewCPT
import GppVerify.StandardModel.PrimePatiSalamSpectrum
import GppVerify.StandardModel.BoyleTurokLinearSystem
import GppVerify.StandardModel.ComptonZitterBeatBridge
import GppVerify.StandardModel.MajoranaCondition
import GppVerify.StandardModel.MajoranaHalfFlipNeutralPortal
import GppVerify.CelestialHolography.GrassmannianGooglyDecomposition
import GppVerify.CelestialHolography.GrassmannianGr24
import GppVerify.CelestialHolography.HP1Embedding
import GppVerify.CelestialHolography.PolarizationGaugeCocycle
import GppVerify.QuantumFieldTheory.WickBridge

/-!
# Google 50-cluster, Cluster 4 (31--40): twistor / SM / WWIF verification

Firsthand audit against GPPVerify main `b8ab94b9` (2026-12-25), with the
cheapest falsifier / corollary for each target proved below. Daniel's
labels throughout: `(q, t, h)`, `q = C`, `h = P`, little `t` is the `t`
in CPT, presented charge `χ = q t`. PT is the chargeless sector, CPT the
charged one. The three imaginary directions of `ℍ` are ordinary space;
directions above `ℍ` are internal (octonionic generation module,
standalone); nothing below re-derives that identification.

## Verdicts at exact scope

* **31 Pati--Salam from `(q,t,h)` / Spin(10) `16`: conditional.**
  Done in tree: dimension and charge bookkeeping
  (`PrimePatiSalamSpectrum.chiral_family_dimension : 4*2+4*2 = 16`,
  vector `10`, adjoint `45`, hypercharges, anomaly sums). Not done: the
  group embedding `Spin(10) ⊃ SU(4)×SU(2)_L×SU(2)_R` and the branching
  `16 = (4,2,1) ⊕ (4̄,1,2)` as representations. As stated, "`(q,t,h)`
  gives the 16" is **false by counting**: the labels are `2^3 = 8`
  (`label_card` below); the 16 needs a further doubling / two more
  Cartan signs. Proved here: the counting obstruction, the branching
  dimension arithmetic, and the full 16-slot charge sum.
* **32 Link 6 three generations: conditional, minimal.**
  `GppLink6.three_generations_from_c0` exists with every physics input
  an explicit hypothesis (`κ₀ > 0`, `c_2D = κ₀ c_4D`, Boyle--Turok
  implication, `c_2D = 0`). `open_three_generations_from_c0_and_link6`
  does **not** exist as a theorem; it is a retired-stub comment in
  `ShadowSymmetry.lean`. `GppSM.exactly_three_doublings` exists but is
  only `({1,2,3} : Finset ℕ).card = 3`, not a generation theorem.
  Proved here: each of the four hypotheses is necessary, by explicit
  countermodel (`link6_*_necessary`).
* **33 Weak chiral diagonal sheet `q t = -1`: sheet done, identification
  false.** The `χ = -1` sheet is the anti-diagonal `q ≠ t`, four labels,
  and `h` (weak chirality / parity label) takes both values on it
  (`qt_sheet_*`). Identifying the sheet *as* weak chirality is refuted:
  `h` cuts across it. This matches
  `ParityExchangeOrientationSeparation`: weak chirality is a separate
  grading, parity anticommutes with it and acts trivially on `(q,t)`.
* **34 Zitterbewegung rate `2mc²/ℏ`, box model: rate done, box open.**
  `ComptonZitterBeatBridge.restBeatRate_eq_zitterFrequency` and
  `GppWWIFNewCPT.zitter_h_alternation` exist. Proved here: the rate in
  closed form and its period. The tiny-box-with-light dynamics
  (position oscillation, amplitude `ℏ/(2mc)` as a Dirac expectation) is
  not formalized; no theorem below claims it.
* **35 Klein quadric double fibration `Gr(2,4)`: conditional.**
  Done: Plücker relation, frame covariance, projective googly exchange
  preserving the quadric, `Gr24` complement involution, Klein-spinor
  incidence kernels. Not done: surjectivity onto the quadric (every
  quadric point decomposable) and the manifold double fibration.
  Proved here: the set-level incidence correspondence
  `{(v, K) : v ∈ K}` with both projections and both fibres identified.
* **36 Self-dual Yang--Mills / Ward: open.** In tree,
  `open_penrose_ward_transform : True` is a stub; there is no SDYM
  equation or Ward correspondence theorem. Proved here: the finite
  linear-algebra core any Ward statement must restrict to — every
  2-form splits uniquely as self-dual plus anti-self-dual for the
  Euclidean Hodge star `pluckerStar`.
* **37 Majorana reality from antilinear shadow: finite core done,
  neutrino Majorana open.** Done: `diracC² = +1`, nonzero Majorana
  spinors, real subspace; the Weyl variant is **false**
  (`weyl_majorana_eq_zero`: `C² = -1` forces `ψ = 0`).
  `open_majorana_from_penrose_ward` does not exist as a theorem
  (retired stub, objection on record). Proved here: Daniel's antilinear
  CPT operator has a real form (every state is `a + i b` with `a, b`
  CPT-fixed) and the bare-Majorana charge obstruction. Whether the
  neutrino is Majorana is an open experimental question; a bare
  Majorana term is gauge-allowed only for a gauge-singlet neutral
  field, and nothing here asserts the neutrino case.
* **38 `HP¹` Wick rotation: two layers done, joint open.**
  `GppWickBridge.wick_kernel` (free kernel, Euclidean contraction,
  Lorentzian unitarity) and the finite/algebraic `HP¹` locus in
  `Gr(2,4)` both exist. No theorem Wick-rotates the `HP¹` locus
  itself. Proved here: the contrast that blocks a naive identification
  — `J² = -1` has no nonzero fixed vector (quaternionic), while the
  antilinear CPT reality structure `Θ² = +1` does (real form).
* **39 Boyle--Turok CPT universe boundary: conditional.**
  Done: the anomaly linear system (`48` Weyl, `36` scalars, unique,
  overdetermined-consistent, emergent-Higgs falsifier) and finite
  folded-CPT sign bookkeeping (`BlackMirrorFoldedCPTOrientation`).
  The cosmological boundary condition itself is not a theorem here.
  Proved here: CPT pair bookkeeping on labels (same `χ`, opposite
  `h`, signed `h` sums to zero) joined to `48/16 = 3`.
* **40 Sky polarization gauge invariance: done at finite layer.**
  `no_canonical_polarization_selector`, the gauge cocycle, ray
  invariance and coordinate transition all exist. Proved here as
  corollaries: `skyForm` scales by `c²` under gauge rescaling, and the
  sign of `skyForm e (quarterTurn e)` is gauge-invariant (positive for
  every nonzero choice), so gauge freedom cannot flip it.
-/

namespace GppGoogleCluster4

open GppWWIFCarrier GppWWIFNewCPT

/-! ## 31. Pati--Salam / Spin(10) 16: counting obstruction + bookkeeping -/

/-- The `(q, t, h)` label set has eight elements. -/
theorem label_card : Fintype.card Lab = 8 := by decide

/-- **Counting falsifier for 31 as stated.** The three labels alone
cannot be the Spin(10) `16`: `8 ≠ 16`, and exactly one further doubling
is needed. The Pati--Salam branching dimensions and generator counts
are consistent bookkeeping: `(4,2,1) ⊕ (4̄,1,2)` has `8 + 8 = 16`
slots, `SU(4)×SU(2)×SU(2)` has `15+3+3 = 21` generators, and the mixed
sector `24` completes the Spin(10) adjoint `45`. -/
theorem patiSalam_counting :
    Fintype.card Lab ≠ 16 ∧ 2 * Fintype.card Lab = 16 ∧
    4 * 2 + 4 * 2 = 16 ∧ (4 ^ 2 - 1) + (2 ^ 2 - 1) + (2 ^ 2 - 1) = 21 ∧
    21 + 6 * 2 * 2 = 45 :=
  ⟨by rw [label_card]; norm_num, by rw [label_card],
   GppPrimePatiSalamSpectrum.chiral_family_dimension, by norm_num,
   by norm_num⟩

/-- The full 16-slot Pati--Salam family charge table (left and right
physical particles: `u×3, d×3, ν, e` on each side) sums to zero, with
six `2/3` slots, six `-1/3` slots, two neutral and two `-1` slots.
Charges are `PrimePatiSalamSpectrum.electricCharge`. -/
theorem patiSalam_charge_table_sum :
    (6 : ℚ) * GppPrimePatiSalamSpectrum.electricCharge 1 1 0 +
    6 * GppPrimePatiSalamSpectrum.electricCharge 1 (-1) 0 +
    2 * GppPrimePatiSalamSpectrum.electricCharge (-3) 1 0 +
    2 * GppPrimePatiSalamSpectrum.electricCharge (-3) (-1) 0 = 0 ∧
    6 + 6 + 2 + 2 = 16 := by
  constructor
  · norm_num [GppPrimePatiSalamSpectrum.electricCharge]
  · norm_num

/-! ## 32. Link 6: the four hypotheses are each necessary

The implication shape is exactly `GppLink6.three_generations_from_c0`:
`0 < κ₀ → c₂ = κ₀ * c₄ → (c₄ = 0 → n = 3) → c₂ = 0 → n = 3`.
Each countermodel below satisfies three hypotheses and falsifies the
conclusion, so no hypothesis can be dropped. -/

theorem link6_kappa_pos_necessary :
    ∃ c₂ c₄ κ₀ : ℝ, ∃ n : ℕ,
      c₂ = κ₀ * c₄ ∧ (c₄ = 0 → n = 3) ∧ c₂ = 0 ∧ n ≠ 3 ∧ ¬ 0 < κ₀ :=
  ⟨0, 1, 0, 4, by norm_num, by norm_num, rfl, by norm_num, by norm_num⟩

theorem link6_relation_necessary :
    ∃ c₂ c₄ κ₀ : ℝ, ∃ n : ℕ,
      0 < κ₀ ∧ (c₄ = 0 → n = 3) ∧ c₂ = 0 ∧ n ≠ 3 ∧ c₂ ≠ κ₀ * c₄ :=
  ⟨0, 1, 1, 4, by norm_num, by norm_num, rfl, by norm_num, by norm_num⟩

theorem link6_boyle_turok_necessary :
    ∃ c₂ c₄ κ₀ : ℝ, ∃ n : ℕ,
      0 < κ₀ ∧ c₂ = κ₀ * c₄ ∧ c₂ = 0 ∧ n ≠ 3 ∧ ¬ (c₄ = 0 → n = 3) :=
  ⟨0, 0, 1, 4, by norm_num, by norm_num, rfl, by norm_num, by norm_num⟩

theorem link6_c0_necessary :
    ∃ c₂ c₄ κ₀ : ℝ, ∃ n : ℕ,
      0 < κ₀ ∧ c₂ = κ₀ * c₄ ∧ (c₄ = 0 → n = 3) ∧ n ≠ 3 ∧ c₂ ≠ 0 :=
  ⟨1, 1, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num,
   by norm_num⟩

/-! ## 33. The `q t = -1` sheet is anti-diagonal, and `h` cuts across it -/

/-- `χ = q t = -1` exactly on the anti-diagonal `q ≠ t`. -/
theorem qt_sheet_iff (l : Lab) : chi l = false ↔ l.1 ≠ l.2.1 := by
  revert l; decide

/-- The `q t = -1` sheet has four labels. -/
theorem qt_sheet_card :
    (Finset.univ.filter (fun l : Lab => chi l = false)).card = 4 := by
  decide

/-- Both values of `h` occur on the `q t = -1` sheet, and both occur off
it: `h` is independent of the sheet. -/
theorem qt_sheet_both_h :
    (∃ l : Lab, chi l = false ∧ l.2.2 = true) ∧
    (∃ l : Lab, chi l = false ∧ l.2.2 = false) ∧
    (∃ l : Lab, chi l = true ∧ l.2.2 = true) ∧
    (∃ l : Lab, chi l = true ∧ l.2.2 = false) := by decide

/-- **Falsifier for 33 as an identification.** Weak chirality (`h`) is
not the `q t = -1` sheet, in either orientation. -/
theorem weak_chirality_not_qt_sheet :
    (¬ ∀ l : Lab, chi l = false ↔ l.2.2 = false) ∧
    (¬ ∀ l : Lab, chi l = false ↔ l.2.2 = true) := by decide

/-- Sheet dynamics: `flipH` (parity) preserves the sheet, `flipQ` and
Daniel's `t` (`flipT`) toggle it, and CPT preserves `χ` while flipping
`h` — the charged sector's residue is parity. -/
theorem qt_sheet_dynamics (l : Lab) :
    chi (flipH l) = chi l ∧ chi (flipQ l) = !chi l ∧
    chi (flipT l) = !chi l ∧ chi (cptFlip l) = chi l ∧
    (cptFlip l).2.2 = !l.2.2 := by
  revert l; decide

/-! ## 34. Zitterbewegung rate in closed form -/

/-- The rest-frame beat rate is `2 m c² / ℏ` in closed form. -/
theorem zitter_rate_closed (m c hbar : ℝ) :
    GppComptonZitterBeatBridge.restBeatRate m c hbar =
      2 * m * c ^ 2 / hbar := by
  simp [GppComptonZitterBeatBridge.restBeatRate,
    GppComptonZitterBeatBridge.positiveRestPhaseRate,
    GppComptonZitterBeatBridge.negativeRestPhaseRate]
  ring

/-- Its period is `π ℏ / (m c²)` whenever the rate is nonzero. -/
theorem zitter_period_closed {m c hbar : ℝ}
    (h : 2 * m * c ^ 2 / hbar ≠ 0) :
    2 * Real.pi / GppComptonZitterBeatBridge.restBeatRate m c hbar =
      Real.pi * hbar / (m * c ^ 2) := by
  rw [zitter_rate_closed]
  field_simp

/-- Two fold steps return the label: `h` alternation has period two at
label level (`zitter_h_alternation` is the one-step statement). -/
theorem zitter_two_steps_return (l : Lab) : flipH (flipH l) = l :=
  flipH_flipH l

/-! ## 35. Klein incidence correspondence, set level -/

open GppGrassmannianGr24 in
/-- The incidence space of the double fibration, set level: a twistor
vector together with a 2-plane containing it. -/
def Incidence : Type :=
  {p : GppGrassmannianGr24.Ambient × GppGrassmannianGr24.Gr24 //
    p.1 ∈ p.2.1}

/-- Projection to the twistor side. -/
def incidenceToTwistor (p : Incidence) :
    GppGrassmannianGr24.Ambient := p.1.1

/-- Projection to the Grassmannian (spacetime) side. -/
def incidenceToGr (p : Incidence) : GppGrassmannianGr24.Gr24 := p.1.2

/-- The projection to `Gr(2,4)` is surjective: the zero vector lies in
every plane. -/
theorem incidenceToGr_surjective :
    Function.Surjective incidenceToGr :=
  fun K => ⟨⟨(0, K), K.1.zero_mem⟩, rfl⟩

/-- The fibre over a plane `K` is exactly `K` itself: incidence points
over `K` are the vectors of `K`. This is the `CP¹` fibre at set level. -/
def incidenceFibreOverGr (K : GppGrassmannianGr24.Gr24) :
    {p : Incidence // incidenceToGr p = K} ≃ {v // v ∈ K.1} where
  toFun p := ⟨p.1.1.1, by
    have h := p.1.2
    rw [show p.1.1.2 = K from p.2] at h
    exact h⟩
  invFun v := ⟨⟨(v.1, K), v.2⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl p.2.symm
  right_inv v := rfl

/-- The fibre over a twistor vector `v` is exactly the set of 2-planes
containing `v`. -/
def incidenceFibreOverTwistor (v : GppGrassmannianGr24.Ambient) :
    {p : Incidence // incidenceToTwistor p = v} ≃
      {K : GppGrassmannianGr24.Gr24 // v ∈ K.1} where
  toFun p := ⟨p.1.1.2, by
    have h := p.1.2
    rw [show p.1.1.1 = v from p.2] at h
    exact h⟩
  invFun K := ⟨⟨(v, K.1), K.2⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext p.2.symm rfl
  right_inv K := rfl

/-- Chart Plücker bivectors lie on the Klein quadric. -/
theorem chartPlucker_on_klein_quadric
    (A : GppGrassmannianGooglyDecomposition.M2) :
    GppGrassmannianGooglyDecomposition.kleinQ
      (GppGrassmannianGooglyDecomposition.chartPlucker A) = 0 := by
  rcases A with ⟨a, b, c, d⟩
  simp [GppGrassmannianGooglyDecomposition.kleinQ,
    GppGrassmannianGooglyDecomposition.chartPlucker,
    GppGrassmannianGooglyDecomposition.det2]
  ring

/-! ## 36. Self-dual / anti-self-dual splitting of 2-forms

`pluckerStar` is the Euclidean Hodge star on `Λ²ℝ⁴` in Plücker
coordinates. SDYM is `F = *F`; the Ward correspondence itself remains
open/external (see header). -/

open GppGrassmannianGooglyDecomposition in
/-- Componentwise addition of Plücker-coordinate 2-forms. -/
def addP6 (p q : GppGrassmannianGooglyDecomposition.P6) :
    GppGrassmannianGooglyDecomposition.P6 :=
  ⟨p.p01 + q.p01, p.p02 + q.p02, p.p03 + q.p03,
   p.p12 + q.p12, p.p13 + q.p13, p.p23 + q.p23⟩

open GppGrassmannianGooglyDecomposition in
/-- Componentwise negation of Plücker-coordinate 2-forms. -/
def negP6 (p : GppGrassmannianGooglyDecomposition.P6) :
    GppGrassmannianGooglyDecomposition.P6 :=
  ⟨-p.p01, -p.p02, -p.p03, -p.p12, -p.p13, -p.p23⟩

open GppGrassmannianGooglyDecomposition in
/-- Self-dual part `(p + *p) / 2`. -/
noncomputable def sdPart (p : GppGrassmannianGooglyDecomposition.P6) :
    GppGrassmannianGooglyDecomposition.P6 :=
  ⟨(p.p01 + p.p23) / 2, (p.p02 - p.p13) / 2, (p.p03 + p.p12) / 2,
   (p.p12 + p.p03) / 2, (p.p13 - p.p02) / 2, (p.p23 + p.p01) / 2⟩

open GppGrassmannianGooglyDecomposition in
/-- Anti-self-dual part `(p - *p) / 2`. -/
noncomputable def asdPart (p : GppGrassmannianGooglyDecomposition.P6) :
    GppGrassmannianGooglyDecomposition.P6 :=
  ⟨(p.p01 - p.p23) / 2, (p.p02 + p.p13) / 2, (p.p03 - p.p12) / 2,
   (p.p12 - p.p03) / 2, (p.p13 + p.p02) / 2, (p.p23 - p.p01) / 2⟩

theorem sdPart_selfDual (p : GppGrassmannianGooglyDecomposition.P6) :
    GppGrassmannianGooglyDecomposition.pluckerStar (sdPart p) =
      sdPart p := by
  rcases p with ⟨a, b, c, d, e, f⟩
  apply GppGrassmannianGooglyDecomposition.P6.ext <;>
    simp [sdPart, GppGrassmannianGooglyDecomposition.pluckerStar] <;> ring

theorem asdPart_antiSelfDual
    (p : GppGrassmannianGooglyDecomposition.P6) :
    GppGrassmannianGooglyDecomposition.pluckerStar (asdPart p) =
      negP6 (asdPart p) := by
  rcases p with ⟨a, b, c, d, e, f⟩
  apply GppGrassmannianGooglyDecomposition.P6.ext <;>
    simp [asdPart, negP6,
      GppGrassmannianGooglyDecomposition.pluckerStar] <;> ring

theorem sd_add_asd (p : GppGrassmannianGooglyDecomposition.P6) :
    addP6 (sdPart p) (asdPart p) = p := by
  rcases p with ⟨a, b, c, d, e, f⟩
  apply GppGrassmannianGooglyDecomposition.P6.ext <;>
    simp [addP6, sdPart, asdPart] <;> ring

/-- The splitting is unique: a self-dual plus anti-self-dual
decomposition of `p` is necessarily `(sdPart p, asdPart p)`. In
particular `p` is self-dual iff its anti-self-dual part vanishes. -/
theorem sd_asd_unique {p a b : GppGrassmannianGooglyDecomposition.P6}
    (hp : addP6 a b = p)
    (ha : GppGrassmannianGooglyDecomposition.pluckerStar a = a)
    (hb : GppGrassmannianGooglyDecomposition.pluckerStar b = negP6 b) :
    a = sdPart p ∧ b = asdPart p := by
  rcases p with ⟨p01, p02, p03, p12, p13, p23⟩
  rcases a with ⟨a01, a02, a03, a12, a13, a23⟩
  rcases b with ⟨b01, b02, b03, b12, b13, b23⟩
  simp only [addP6, sdPart, asdPart, negP6,
    GppGrassmannianGooglyDecomposition.pluckerStar,
    GppGrassmannianGooglyDecomposition.P6.mk.injEq] at hp ha hb ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hb
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith,
     by linarith, by linarith⟩⟩

/-! ## 37. Majorana reality: real form of the antilinear shadow -/

/-- Every state is `a + i b` with `a, b` fixed by Daniel's antilinear
CPT operator: the fixed set is a real form of the carrier. This is the
finite reality structure behind the Majorana condition; it does not
assert that any physical neutrino satisfies it. -/
theorem danielCPT_real_form (ψ : Carrier) :
    ∃ a b : Carrier, danielCPT a = a ∧ danielCPT b = b ∧
      ψ = a + Complex.I • b := by
  refine ⟨(2 : ℂ)⁻¹ • (ψ + danielCPT ψ),
    (2 : ℂ)⁻¹ • (-Complex.I) • (ψ - danielCPT ψ), ?_, ?_, ?_⟩
  · rw [danielCPT_smul, danielCPT_add, danielCPT_sq,
      show (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by simp [starRingEnd_apply]]
    simp [smul_add, add_comm]
  · rw [danielCPT_smul, danielCPT_smul]
    have hsub : danielCPT (ψ - danielCPT ψ) =
        -(ψ - danielCPT ψ) := by
      have h : danielCPT (ψ + (-1 : ℂ) • danielCPT ψ) =
          danielCPT ψ + (-1 : ℂ) • ψ := by
        rw [danielCPT_add, danielCPT_smul, danielCPT_sq]
        simp
      simpa [sub_eq_add_neg, neg_smul, one_smul] using h
    rw [hsub, show (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by simp [starRingEnd_apply],
      show (starRingEnd ℂ) (-Complex.I) = Complex.I by simp,
      smul_smul, smul_smul, smul_neg, ← neg_smul]
    congr 1
    ring
  · ext l
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    rw [Complex.I_sq]
    ring

/-- The CPT-fixed set is nonzero: the constant state is fixed. -/
theorem danielCPT_fixed_nonzero :
    ∃ ψ : Carrier, danielCPT ψ = ψ ∧ ψ ≠ 0 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · funext l
    simp [danielCPT]
  · intro h
    have := congrFun h (true, true, true)
    simp at this

/-- Bare Majorana mixing is gauge-neutral only at zero charge: a
charged field admits no bare Majorana term. The neutrino case is not
asserted; it is open. -/
theorem bare_majorana_requires_neutral {q : ℝ} (hq : q ≠ 0) :
    GppMajoranaHalfFlipNeutralPortal.mixingCharge q ≠ 0 :=
  GppMajoranaHalfFlipNeutralPortal.nonzero_charge_forbids_neutral_bare_mixing
    q hq

/-- The Weyl-spinor Majorana condition is inconsistent except at zero
(`C² = -1` there); the Dirac condition is the consistent one. -/
theorem weyl_majorana_falsifier {v : Fin 2 → ℂ}
    (h : GppMajorana.weylC v = v) : v = 0 :=
  GppMajorana.weyl_majorana_eq_zero h

/-! ## 38. `HP¹` locus versus Wick kernel: quaternionic ≠ real -/

/-- The quaternionic structure `J` of the `HP¹` locus squares to `-1`
and fixes no nonzero vector, while the Wick kernel contracts on the
Euclidean axis and is unitary on the Lorentzian axis. The two layers
are proved separately in tree; no Wick rotation of the locus itself is
claimed. -/
theorem hp1_wick_layers {m τ : ℝ} (hm : 0 < m) (hτ : 0 ≤ τ) (t : ℝ) :
    (∀ v : GppGrassmannianGr24.Ambient,
      GppHP1Embedding.J (GppHP1Embedding.J v) = -v) ∧
    (∀ v : GppGrassmannianGr24.Ambient,
      GppHP1Embedding.J v = v → v = 0) ∧
    ‖GppWickBridge.kernel m τ‖ ≤ 1 ∧
    ‖GppWickBridge.kernel m (Complex.I * t)‖ = 1 :=
  ⟨GppHP1Embedding.J_J, fun _ h => GppHP1Embedding.J_fixed_eq_zero h,
   GppWickBridge.euclidean_contraction hm hτ,
   GppWickBridge.lorentzian_unitary m t⟩

/-! ## 39. Boyle--Turok boundary pair bookkeeping -/

/-- CPT boundary pairing on labels: partner has the same presented
charge `χ`, opposite `h`, and the signed `h` bookkeeping of the pair
sums to zero. -/
theorem cpt_boundary_pair (l : Lab) :
    chi (cptFlip l) = chi l ∧ (cptFlip l).2.2 = !l.2.2 ∧
    sgn l.2.2 + sgn (cptFlip l).2.2 = 0 := by
  revert l; decide

/-- Joined to the Boyle--Turok system: under its named hypotheses the
Weyl count is `48`, i.e. three 16-slot families. The cosmological
boundary condition is the hypothesis layer, not this arithmetic. -/
theorem boyle_turok_boundary_generations
    (h : GppBoyleTurok.BoyleTurokHypotheses) :
    h.nHalf = 48 ∧ h.n0' = 36 ∧ h.nHalf / 16 = 3 := by
  obtain ⟨h48, h36⟩ := GppBoyleTurok.solution_of_hypotheses h
  exact ⟨h48, h36, by rw [h48]; norm_num⟩

/-! ## 40. Sky polarization gauge invariance, corollaries -/

open GppPolarizationSelectorNoGo in
/-- The sky form scales by `c²` under gauge rescaling of both entries. -/
theorem skyForm_gauge_scaling (c : ℝ)
    (e f : GppPolarizationSelectorNoGo.SkyPlane) :
    GppPolarizationSelectorNoGo.skyForm (c • e) (c • f) =
      c ^ 2 * GppPolarizationSelectorNoGo.skyForm e f := by
  simp [GppPolarizationSelectorNoGo.skyForm,
    GppPolarizationSelectorNoGo.ray_scaling]
  ring

open GppPolarizationSelectorNoGo in
/-- `skyForm e (quarterTurn e)` is the squared norm of `e`. -/
theorem skyForm_quarterTurn_self
    (e : GppPolarizationSelectorNoGo.SkyPlane) :
    GppPolarizationSelectorNoGo.skyForm e
        (GppPolarizationSelectorNoGo.quarterTurn e) =
      e 0 ^ 2 + e 1 ^ 2 := by
  simp [GppPolarizationSelectorNoGo.skyForm,
    GppPolarizationSelectorNoGo.quarterTurn]
  ring

/-- **Gauge-invariant sign.** For every nonzero polarization choice and
every nonzero gauge rescaling, `skyForm e (quarterTurn e)` stays
strictly positive: gauge freedom cannot flip its sign, and no gauge
choice makes the quarter-turn a gauge transition. Together with
`no_canonical_polarization_selector` this is the finite content of
sky polarization gauge invariance. -/
theorem sky_polarization_sign_gauge_invariant
    {e : GppPolarizationSelectorNoGo.SkyPlane} (he : e ≠ 0)
    {c : ℝ} (hc : c ≠ 0) :
    0 < GppPolarizationSelectorNoGo.skyForm (c • e)
      (GppPolarizationSelectorNoGo.quarterTurn (c • e)) ∧
    ¬ GppPolarizationGaugeCocycle.GaugeTransition e
      (GppPolarizationSelectorNoGo.quarterTurn e) ∧
    ¬ ∃ e' : GppPolarizationSelectorNoGo.SkyPlane,
      e' ≠ 0 ∧ GppPolarizationSelectorNoGo.quarterTurn e' = e' := by
  have hqt : GppPolarizationSelectorNoGo.quarterTurn (c • e) =
      c • GppPolarizationSelectorNoGo.quarterTurn e := by
    funext i
    fin_cases i <;>
      simp [GppPolarizationSelectorNoGo.quarterTurn,
        GppPolarizationSelectorNoGo.ray_scaling]
  refine ⟨?_,
    GppPolarizationGaugeCocycle.quarterTurn_not_gaugeTransition he,
    GppPolarizationSelectorNoGo.no_canonical_polarization_selector⟩
  rw [hqt, skyForm_gauge_scaling, skyForm_quarterTurn_self]
  apply mul_pos (pow_pos (abs_pos.mpr hc) 2 |>.trans_eq (sq_abs c))
  have hne : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
    by_contra h
    push_neg at h
    exact he (funext fun i => by fin_cases i <;> simp [h.1, h.2])
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (pow_pos (abs_pos.mpr h0) 2 |>.trans_eq
      (sq_abs _)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (pow_pos (abs_pos.mpr h1) 2 |>.trans_eq (sq_abs _))

end GppGoogleCluster4

#print axioms GppGoogleCluster4.patiSalam_counting
#print axioms GppGoogleCluster4.link6_kappa_pos_necessary
#print axioms GppGoogleCluster4.weak_chirality_not_qt_sheet
#print axioms GppGoogleCluster4.zitter_rate_closed
#print axioms GppGoogleCluster4.incidenceFibreOverGr
#print axioms GppGoogleCluster4.sd_asd_unique
#print axioms GppGoogleCluster4.danielCPT_real_form
#print axioms GppGoogleCluster4.hp1_wick_layers
#print axioms GppGoogleCluster4.boyle_turok_boundary_generations
#print axioms GppGoogleCluster4.sky_polarization_sign_gauge_invariant
