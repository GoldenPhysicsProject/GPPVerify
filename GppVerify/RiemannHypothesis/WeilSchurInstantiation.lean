/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.InfSchurReduction
import GppVerify.RiemannHypothesis.WeilFormHilbert
import GppVerify.RiemannHypothesis.PacketPairingWeilForm

/-!
# Instantiating the infimum-Schur reduction at the Weil form

Daniel's order (2026-12-29): stop building physics, figure out `e_corr`.
The abstract reduction (`GppInfSchur.schur_reduction`,
`GppInfSchur.extensionJoint_of_resolvent`) is merged; this module
instantiates it at the concrete Weil bilinear form `weilBilin` on test
functions, with `K` the pole-killed (pole-neutral) submodule and `V` a
vacuum complement.

What is proved:

* `spectralTransform_add`, `spectralTransform_smul`: the pole moments
  are linear on the test class, so `poleKilledSubmodule` is a submodule
  `K` of `testSubmodule`.
* `exists_vacuum_complement`: a complement `V` with `IsCompl K V`
  exists (noncanonical; no choice of vacuum bumps is made).
* `arp_iff_neutral_schur`: given `K ⊔ V = ⊤` and the resolvent
  `WeilResolvent V`, arithmetic reflection positivity is equivalent to
  pole-neutral positivity plus the Schur sign `WeilSchurSign V`.
* `positiveExtensionJoint_of_resolvent_schur`: given the resolvent and
  the Schur sign, every test function admits a pole-killed test
  function at or below it in Weil value — the positive-extension joint
  in concrete form.

What is **not** proved, named exactly: `WeilResolvent V` (a neutral
correction `k*` solving the normal equation
`weilBilin (v + k*) m = 0` for all neutral `m`, inside the test class)
and `WeilSchurSign V` (nonnegativity of the corrected vacuum values).
Attainment of the correction inside the test class versus
approximability by radical directions is the open joint; neither
obligation is asserted here. Taking `V = ⊤` instead of a complement
would collapse the infimum-Schur sign to ARP itself, so the complement
is load-bearing.
-/

open MeasureTheory GppArithmeticReflection GppMeyerSpectralWeil GppPacketPairing
  GppWeilHilbert GppAutocorrTransport
open scoped ContDiff

noncomputable section

namespace GppWeilSchur

/-- The pole moments are additive on the test class. -/
theorem spectralTransform_add {f g : ℝ → ℝ} (hf : IsTestFunction f)
    (hg : IsTestFunction g) (s : ℂ) :
    spectralTransform (f + g) s = spectralTransform f s + spectralTransform g s := by
  unfold spectralTransform
  rw [← integral_add (integrable_spectral hf s) (integrable_spectral hg s)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply]
  push_cast
  ring

/-- The pole moments are homogeneous on the test class. -/
theorem spectralTransform_smul {f : ℝ → ℝ} (_hf : IsTestFunction f) (c : ℝ) (s : ℂ) :
    spectralTransform (c • f) s = (c : ℂ) * spectralTransform f s := by
  unfold spectralTransform
  rw [← integral_const_mul (c : ℂ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **The pole-neutral submodule** `K`: pole-killed test functions. -/
def poleKilledSubmodule : Submodule ℝ testSubmodule where
  carrier := {f | PoleKilled f.1}
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, ?_⟩ <;>
      · show spectralTransform (f.1 + g.1) _ = 0
        rw [spectralTransform_add f.2 g.2]
        simp [hf.1, hf.2, hg.1, hg.2]
  zero_mem' := by
    constructor <;> simp [spectralTransform]
  smul_mem' := by
    intro c f hf
    refine ⟨?_, ?_⟩ <;>
      · show spectralTransform (c • f.1) _ = 0
        rw [spectralTransform_smul f.2]
        simp [hf.1, hf.2]

theorem mem_poleKilledSubmodule {f : testSubmodule} :
    f ∈ poleKilledSubmodule ↔ PoleKilled f.1 := Iff.rfl

/-- A vacuum complement exists: some `V` with `IsCompl K V`. Noncanonical. -/
theorem exists_vacuum_complement :
    ∃ V : Submodule ℝ testSubmodule, IsCompl poleKilledSubmodule V :=
  Submodule.exists_isCompl poleKilledSubmodule

/-- The Weil bilinear form is symmetric. -/
theorem weilBilin_symm (f g : testSubmodule) : weilBilin f g = weilBilin g f :=
  weilBilFun_symm f.1 g.1

/-- The quadratic form of `weilBilin` is the Weil value of the autocorrelation. -/
theorem Q_weilBilin (f : testSubmodule) :
    GppInfSchur.Q weilBilin f = weilForm (autocorr f.1) :=
  weilBilin_self f

/-- **Pole-neutral positivity**: Weil value nonnegative on pole-killed tests. -/
def PoleNeutralNonneg : Prop :=
  ∀ f : ℝ → ℝ, IsTestFunction f → PoleKilled f → 0 ≤ weilForm (autocorr f)

/-- **The resolvent obligation** (named, not asserted): every vacuum
vector has a pole-killed correction solving the normal equation inside
the test class. -/
def WeilResolvent (V : Submodule ℝ testSubmodule) : Prop :=
  GppInfSchur.Resolvent weilBilin poleKilledSubmodule V

/-- **The Schur sign obligation** (named, not asserted): corrected
vacuum values are nonnegative. -/
def WeilSchurSign (V : Submodule ℝ testSubmodule) : Prop :=
  ∀ v ∈ V, ∀ k' ∈ poleKilledSubmodule,
    (∀ m ∈ poleKilledSubmodule, weilBilin (v + k') m = 0) →
      0 ≤ weilForm (autocorr (v + k').1)

/-- **The positive-extension joint, concrete form** (named, not asserted):
every test function admits a pole-killed test function at or below it. -/
def PositiveExtensionJoint : Prop :=
  ∀ f : ℝ → ℝ, IsTestFunction f →
    ∃ n : ℝ → ℝ, IsTestFunction n ∧ PoleKilled n ∧
      weilForm (autocorr n) ≤ weilForm (autocorr f)

/-- **ARP as neutral positivity plus Schur sign**, given a vacuum
complement covering the test class and the resolvent. -/
theorem arp_iff_neutral_schur (V : Submodule ℝ testSubmodule)
    (hKV : poleKilledSubmodule ⊔ V = ⊤) (hR : WeilResolvent V) :
    ArithmeticReflectionPositivity ↔ PoleNeutralNonneg ∧ WeilSchurSign V := by
  have hschur := GppInfSchur.schur_reduction weilBilin weilBilin_symm
    poleKilledSubmodule V hR
  constructor
  · intro harp
    have hpos : ∀ x ∈ poleKilledSubmodule ⊔ V, 0 ≤ GppInfSchur.Q weilBilin x := by
      intro x _
      rw [Q_weilBilin]
      exact harp x.1 x.2.1 x.2.2
    obtain ⟨hK, hS⟩ := hschur.mp hpos
    refine ⟨fun f hf hk => ?_, fun v hv k' hk' hres => ?_⟩
    · have := hK ⟨f, hf⟩ hk
      rwa [Q_weilBilin] at this
    · have := hS v hv k' hk' hres
      rwa [Q_weilBilin] at this
  · rintro ⟨hK, hS⟩ f hf hc
    have hpos : ∀ x ∈ poleKilledSubmodule ⊔ V, 0 ≤ GppInfSchur.Q weilBilin x := by
      apply hschur.mpr
      refine ⟨fun k hk => ?_, fun v hv k' hk' hres => ?_⟩
      · rw [Q_weilBilin]
        exact hK k.1 k.2 hk
      · rw [Q_weilBilin]
        exact hS v hv k' hk' hres
    have := hpos ⟨f, hf, hc⟩ (by rw [hKV]; exact Submodule.mem_top)
    rwa [Q_weilBilin] at this

/-- **The extension joint from resolvent plus Schur sign.** -/
theorem positiveExtensionJoint_of_resolvent_schur (V : Submodule ℝ testSubmodule)
    (hKV : poleKilledSubmodule ⊔ V = ⊤) (hR : WeilResolvent V)
    (hS : WeilSchurSign V) : PositiveExtensionJoint := by
  have hJ := GppInfSchur.extensionJoint_of_resolvent weilBilin weilBilin_symm
    poleKilledSubmodule V hR (fun v hv k' hk' hres => by
      rw [Q_weilBilin]; exact hS v hv k' hk' hres)
  intro f hf
  obtain ⟨n, hn, hle⟩ := hJ ⟨f, hf⟩ (by rw [hKV]; exact Submodule.mem_top)
  refine ⟨n.1, n.2, hn, ?_⟩
  rwa [Q_weilBilin, Q_weilBilin] at hle

end GppWeilSchur

end

#print axioms GppWeilSchur.spectralTransform_add
#print axioms GppWeilSchur.exists_vacuum_complement
#print axioms GppWeilSchur.arp_iff_neutral_schur
#print axioms GppWeilSchur.positiveExtensionJoint_of_resolvent_schur
