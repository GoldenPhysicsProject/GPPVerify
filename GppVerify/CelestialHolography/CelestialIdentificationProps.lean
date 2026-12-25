import GppVerify.CelestialHolography.CelestialShadowHelicity
import GppVerify.CelestialHolography.ShadowCutDiscontinuity
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-!
# The two identification stubs as precise propositions: Bost–Connes, googly

Stub-campaign module (2026-12-24) for the remaining two `open_…` stubs of
the celestial/twistor group:

* `open_bost_connes_celestial_restriction` (`HolographicChain.lean`);
* `open_googly_is_shadow` (`TwistorGoogly.lean`).

Classification: **(c) core conjecture / identification** for both.  Neither
is a known theorem awaiting transcription, and neither is blocked merely
by missing Mathlib machinery: each asserts that two independently defined
structures *are the same*, and that identification is the research claim.
What this module does is state both identifications exactly, prove the
parts that are already theorems, and prove separations showing precisely
why the already-proved fragments do not close the stubs.

* Bost–Connes: the partition-function identity `Z_BC(β) = ζ(β)` for
  `β > 1` is proved here directly (`bostConnesPartition_eq_zeta`), matching
  `FockGibbs.partitionFn_eq_riemannZeta` in the arithmetic Fock picture.
  The open part is the *celestial* restriction: that a celestial Hilbert
  space has an eigenbasis indexed by positive integers with Hamiltonian
  eigenvalues `log n`.  That is stated as `CelestialPrimeRestriction`, and
  it is proved that *if* it holds then the celestial partition sum is
  `ζ(β)` — so the stub's remaining content is exactly the existence of
  that eigenbasis, nothing vaguer.

* Googly: `googly_is_shadow_at_helicity` (`TwistorGoogly.lean`) already
  proves shadow flips graviton helicity.  `GooglyIsShadow` below states
  the full identification for a candidate googly transform on weight
  space, and `helicity_flip_not_googly_is_shadow` proves helicity flip
  alone does not imply it: the transform `(Δ, J) ↦ (Δ, -J)` flips every
  helicity and is not the shadow.  The stub therefore cannot be closed by
  the helicity computation; it needs the dimension reflection too, i.e.
  the geometric intertwiner the `TwistorGoogly.lean` header identifies.
-/

namespace GppCelestialIdentification

open GppCelestialShadowHelicity

/-! ## Bost–Connes: partition function and the celestial restriction -/

/-- The Bost–Connes partition function at inverse temperature `β`, as the
Dirichlet series over positive integers: `Z_BC(β) = ∑' n, 1/(n+1)^β`. -/
noncomputable def bostConnesPartition (β : ℝ) : ℂ :=
  ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (β : ℂ)

/-- **The known half of the Bost–Connes stub**: for `β > 1`,
`Z_BC(β) = ζ(β)`.  This is a theorem, proved from Mathlib's Dirichlet
series for `riemannZeta`; it is not the open part of the stub. -/
theorem bostConnesPartition_eq_zeta {β : ℝ} (hβ : 1 < β) :
    bostConnesPartition β = riemannZeta (β : ℂ) := by
  have hre : 1 < (β : ℂ).re := by simpa using hβ
  rw [bostConnesPartition, zeta_eq_tsum_one_div_nat_add_one_cpow hre]

/-- **The open half, as a precise proposition.**  A candidate celestial
system with energy spectrum `energy : ι → ℝ` (indexed by a basis `ι`)
satisfies the Bost–Connes celestial restriction if its basis is indexed by
the positive integers with energies `log (n+1)`: i.e. the celestial
Hamiltonian, restricted to the prime sublattice, is the Bost–Connes
Hamiltonian `H |n⟩ = log n |n⟩`.  The stub
`open_bost_connes_celestial_restriction` is this assertion for the actual
celestial Hilbert space, which is not constructed in the tree. -/
def CelestialPrimeRestriction {ι : Type*} (energy : ι → ℝ) : Prop :=
  ∃ e : ι ≃ ℕ, ∀ i : ι, energy i = Real.log ((e i : ℝ) + 1)

/-- The celestial partition sum of a spectrum: `∑' i, exp(-β · energy i)`,
cast to `ℂ`. -/
noncomputable def celestialPartition {ι : Type*} (energy : ι → ℝ)
    (β : ℝ) : ℂ :=
  ∑' i : ι, (Real.exp (-β * energy i) : ℂ)

/-- **Conditional closure of the Bost–Connes stub**: if a celestial
spectrum satisfies `CelestialPrimeRestriction`, then for `β > 1` its
partition sum equals `ζ(β)`.  So the stub reduces exactly to exhibiting
the eigenbasis with `log n` energies; the partition-function computation
itself is done. -/
theorem celestialPartition_eq_zeta_of_restriction {ι : Type*}
    {energy : ι → ℝ} (h : CelestialPrimeRestriction energy)
    {β : ℝ} (hβ : 1 < β) :
    celestialPartition energy β = riemannZeta (β : ℂ) := by
  obtain ⟨e, he⟩ := h
  rw [celestialPartition, ← e.symm.tsum_eq,
    ← bostConnesPartition_eq_zeta hβ, bostConnesPartition]
  apply tsum_congr
  intro n
  rw [he (e.symm n)]
  simp only [Equiv.apply_symm_apply]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hexp : Real.exp (-β * Real.log ((n : ℝ) + 1)) =
      ((n : ℝ) + 1) ^ (-β) := by
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    ring
  rw [hexp, Complex.ofReal_cpow hpos.le]
  push_cast
  rw [Complex.cpow_neg, inv_eq_one_div]

/-- The restriction proposition is satisfiable: the Bost–Connes spectrum
itself, `energy n = log (n+1)` on `ι = ℕ`, satisfies it.  The open content
is that the *celestial* spectrum is this one. -/
theorem celestialPrimeRestriction_bostConnes :
    CelestialPrimeRestriction (fun n : ℕ => Real.log ((n : ℝ) + 1)) :=
  ⟨Equiv.refl ℕ, fun _ => rfl⟩

/-- And falsifiable: a flat spectrum `energy ≡ 0` does not satisfy it,
since `log 2 ≠ 0` must occur in the spectrum. -/
theorem not_celestialPrimeRestriction_const_zero :
    ¬ CelestialPrimeRestriction (fun _ : ℕ => (0 : ℝ)) := by
  rintro ⟨e, he⟩
  have h := he (e.symm 1)
  simp only [Equiv.apply_symm_apply] at h
  norm_num at h
  exact Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num) h.symm

/-! ## Googly = shadow: the identification and why helicity is not enough -/

/-- **The googly-is-shadow identification, as a precise proposition** about
a candidate googly transform `G` on celestial weight space: `G` equals the
shadow transform on every weight.  The stub `open_googly_is_shadow` is this
assertion for the geometric googly transform (ASD ↔ SD exchange), which is
not constructed in the tree; `Weights.shadow` is. -/
def GooglyIsShadow (G : Weights → Weights) : Prop :=
  ∀ w : Weights, G w = Weights.shadow w

/-- If the identification holds, the googly transform flips graviton
helicity and reflects dimension — the proved helicity fragment
(`googly_is_shadow_at_helicity`) is a *consequence* of the identification,
not a substitute for it. -/
theorem googlyIsShadow_spin_delta {G : Weights → Weights}
    (hG : GooglyIsShadow G) (w : Weights) :
    Weights.spin (G w) = - Weights.spin w ∧
      Weights.delta (G w) = 2 - Weights.delta w := by
  rw [hG w]
  exact ⟨Weights.spin_shadow w, Weights.delta_shadow w⟩

/-- The helicity-flip-only transform `(Δ, J) ↦ (Δ, -J)` on weight space:
flips spin, fixes dimension. -/
noncomputable def helicityFlipOnly (w : Weights) : Weights :=
  Weights.ofDeltaSpin (Weights.delta w) (- Weights.spin w)

/-- `helicityFlipOnly` does flip every helicity. -/
theorem helicityFlipOnly_spin (w : Weights) :
    Weights.spin (helicityFlipOnly w) = - Weights.spin w := by
  simp [helicityFlipOnly]

/-- **Separation**: helicity flip does not imply googly-is-shadow.
`helicityFlipOnly` flips every spin but is not the shadow transform: at
`Δ = 0, J = 2` it gives dimension `0`, the shadow gives dimension `2`.
Hence the already-proved helicity computation cannot close
`open_googly_is_shadow`; the dimension reflection — the geometric content
— is essential. -/
theorem helicity_flip_not_googly_is_shadow :
    ¬ GooglyIsShadow helicityFlipOnly := by
  intro h
  have h0 := h (Weights.ofDeltaSpin 0 2)
  have hdelta := congrArg Weights.delta h0
  simp [helicityFlipOnly, Weights.delta_shadow] at hdelta

/-- The identification is satisfiable (by the shadow transform itself) —
again a real dichotomy about a candidate geometric transform, not a
vacuity. -/
theorem googlyIsShadow_shadow : GooglyIsShadow Weights.shadow :=
  fun _ => rfl

end GppCelestialIdentification

#print axioms GppCelestialIdentification.celestialPartition_eq_zeta_of_restriction
#print axioms GppCelestialIdentification.helicity_flip_not_googly_is_shadow
#print axioms GppCelestialIdentification.bostConnesPartition_eq_zeta
