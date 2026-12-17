/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.WittVirasoroModes
import GppVerify.RiemannHypothesis.SamenessIffRH
import GppVerify.RiemannHypothesis.HeartFermionFold
import Mathlib.Tactic

/-!
# Feigin–Fuks Fock space and the Theorem 8 zero-space tie

The v13 statement: compactify by Cayley, take `κ = 1/2 + iτ`, and on
the charged-fermion Fock space over weight-`κ` densities the
normal-ordered `L_n` satisfy Virasoro with `c = 1 + 12τ²` and
`L_n† = L_{-n}` (Feigin–Fuks). `WittVirasoroModes` proves the bracket
layer. This module builds the Fock layer and states exactly what does
not yet tie it to the zero space of Theorem 8
(`GppSameness.ZeroSpace`, `ℓ²` over the zeros of `ξ`).

## Built here

* `extAdjoint`: the adjoint involution on the extended algebra, and
  `extAdjoint_deformedGen`: `D_n† = D_{-n}` for the Feigin–Fuks
  generators at real `τ`. Unitarity of the bracket layer is exactly
  this identity plus `c = 1 + 12τ² ≥ 1`.
* Fock space as finite linear combinations of occupation configs
  (`FockState`), creation/annihilation operators with
  `[a_k, a†_k] = 1` on basis states, vacuum annihilated by every
  `a_k`, and diagonal `L₀` (`fockL0`) with eigenvalue
  `h + Σ k·occ_k` on a config: spectrum contained in `h + ℕ`, real,
  bounded below by `h`.
* The deformed ground shift: `D₀` acts as `fockL0 (h - τ²/2)`.

## The tie that does not exist yet, stated exactly

`L₀` eigenvalues on Fock space are real. A zero `ρ` of `ξ` has
`Im ρ ≠ 0` (`HeartFermionFold.im_ne_zero_of_xi_eq_zero`). Therefore
no zero is an `L₀` eigenvalue (`zero_ne_fockL0_eigenvalue`), and any
tie identifying the zero's `Δ = ρ` with an `L₀` eigenvalue is dead
(`not_L0ZeroTie`). The surviving candidate tie is per-zero:
`κ = ρ` iff `Re ρ = 1/2 ∧ Im ρ = τ` (`kappa_eq_iff`), which assigns
each zero its own representation with `c = 1 + 12γ²` varying by zero
(`centralCharge_injective_nonneg`). A single Fock representation has
one `c`; tying the whole zero space to one representation therefore
needs a mechanism other than `κ = ρ` — character/trace matching or a
direct-sum/integral over `τ` — and that mechanism is the named open
datum (`FockZeroTie` records only the map shape; no intertwining is
asserted).
-/

open Complex GppWittVirasoro

noncomputable section

namespace GppFeiginFuksFock

/-! ## Adjoint: `D_n† = D_{-n}` -/

/-- Adjoint involution on the extended algebra:
`L_n† = L_{-n}`, `J_n† = J_{-n}`, `K† = K`, coefficients conjugated. -/
def extAdjoint (x : Ext) : Ext :=
  ((x.1.mapDomain fun n => -n).mapRange (starRingEnd ℂ) (map_zero _),
    (x.2.1.mapDomain fun n => -n).mapRange (starRingEnd ℂ) (map_zero _),
    starRingEnd ℂ x.2.2)

/-- **Unitarity of the Feigin–Fuks generators:** `D_n† = D_{-n}` at
real background charge `τ`. -/
theorem extAdjoint_deformedGen (τ : ℝ) (n : ℤ) :
    extAdjoint (deformedGen τ n) = deformedGen τ (-n) := by
  unfold extAdjoint deformedGen
  apply Prod.ext
  · simp [Finsupp.mapDomain_single, Finsupp.mapRange_single]
  apply Prod.ext
  · simp only [Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.mapDomain_single, Finsupp.mapRange_single]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_intCast]
    push_cast
    ring
  · by_cases hn : n = 0
    · subst hn
      apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> norm_num
    · have hn' : -n ≠ 0 := by simpa using hn
      simp [hn, hn']

/-! ## Fock space: occupation configs -/

/-- Occupation config: finitely many occupied oscillator modes. -/
abbrev FockConfig := ℕ →₀ ℕ

/-- Finite-particle Fock space: finite linear combinations of configs. -/
abbrev FockState := FockConfig →₀ ℂ

/-- Basis state of a config. -/
def basisState (config : FockConfig) : FockState :=
  Finsupp.single config 1

/-- Vacuum config and state. -/
def vacuumState : FockState := basisState 0

/-- Energy of a config: `Σ k · occ_k`. -/
def energy (config : FockConfig) : ℕ :=
  config.sum fun k occ => k * occ

theorem energy_vacuum : energy (0 : FockConfig) = 0 := by
  simp [energy]

/-- Raise occupation of mode `k` by one. -/
def raise (config : FockConfig) (k : ℕ) : FockConfig :=
  config + Finsupp.single k 1

/-- Lower occupation of mode `k` by one (truncated at zero). -/
def lower (config : FockConfig) (k : ℕ) : FockConfig :=
  config - Finsupp.single k 1

theorem energy_raise (config : FockConfig) (k : ℕ) :
    energy (raise config k) = energy config + k := by
  unfold energy raise
  rw [Finsupp.sum_add_index' (fun a => by simp)
    (fun a b₁ b₂ => by ring)]
  simp [Finsupp.sum_single_index]

/-- Creation operator `a†_k` on finite-particle states. -/
def create (k : ℕ) (ψ : FockState) : FockState :=
  ψ.sum fun config c => c • basisState (raise config k)

/-- Annihilation operator `a_k` on finite-particle states, in the
unnormalized occupation basis: `a_k e_config = occ_k · e_{config - k}`. -/
def annihilate (k : ℕ) (ψ : FockState) : FockState :=
  ψ.sum fun config c =>
    (c * (config k : ℂ)) • basisState (lower config k)

theorem create_basisState (config : FockConfig) (k : ℕ) :
    create k (basisState config) = basisState (raise config k) := by
  simp [create, basisState]

theorem annihilate_basisState (config : FockConfig) (k : ℕ) :
    annihilate k (basisState config) =
      (config k : ℂ) • basisState (lower config k) := by
  simp [annihilate, basisState]

/-- The vacuum is annihilated by every annihilation operator. -/
theorem annihilate_vacuum (k : ℕ) : annihilate k vacuumState = 0 := by
  simp [vacuumState, annihilate_basisState]

/-- Canonical commutation on basis states:
`a_k a†_k e - a†_k a_k e = e`. -/
theorem annihilate_create_sub_create_annihilate
    (config : FockConfig) (k : ℕ) :
    annihilate k (create k (basisState config)) -
        create k (annihilate k (basisState config)) =
      basisState config := by
  have hcreate_smul : ∀ (c : ℂ) (cfg : FockConfig),
      create k (c • basisState cfg) = c • basisState (raise cfg k) := by
    intro c cfg
    simp [create, basisState, Finsupp.smul_sum]
  have h1 : annihilate k (create k (basisState config)) =
      ((config k : ℂ) + 1) • basisState config := by
    rw [create_basisState, annihilate_basisState]
    have hocc : (raise config k) k = config k + 1 := by
      simp [raise]
    have hraise_lower : lower (raise config k) k = config := by
      ext j
      by_cases hj : j = k
      · subst hj
        simp only [lower, raise, Finsupp.sub_apply, Finsupp.add_apply,
          Finsupp.single_eq_same]
        omega
      · simp [lower, raise, Finsupp.single_apply, hj]
    rw [hocc, hraise_lower]
    congr 1
    push_cast
    ring
  rw [h1, annihilate_basisState, hcreate_smul]
  by_cases hk : config k = 0
  · rw [hk]
    simp
  · have hraise_lower' : raise (lower config k) k = config := by
      ext j
      by_cases hj : j = k
      · subst hj
        simp only [raise, lower, Finsupp.add_apply, Finsupp.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp [raise, lower, Finsupp.single_apply, hj]
    rw [hraise_lower']
    module

/-! ## Diagonal `L₀` and its spectrum -/

/-- `L₀` on Fock space with ground weight `h`: diagonal with
eigenvalue `h + energy config` on each config. -/
def fockL0 (h : ℝ) (ψ : FockState) : FockState :=
  ψ.sum fun config c =>
    (c * ((h : ℂ) + (energy config : ℂ))) • basisState config

theorem fockL0_basisState (h : ℝ) (config : FockConfig) :
    fockL0 h (basisState config) =
      ((h : ℂ) + (energy config : ℂ)) • basisState config := by
  simp [fockL0, basisState]

/-- `L₀` spectrum on basis states is contained in `h + ℕ`: real and
bounded below by `h`. -/
theorem fockL0_eigenvalue_mem (h : ℝ) (config : FockConfig) :
    ∃ N : ℕ, (h : ℂ) + (energy config : ℂ) = (h + N : ℝ) ∧
      h ≤ h + N :=
  ⟨energy config, by push_cast; ring, by
    have : (0 : ℝ) ≤ energy config := by positivity
    linarith⟩

/-- Deformed ground shift: `D₀` is `fockL0` at `h - τ²/2`, matching
the `-(τ²/2)δ_{n0}K` term of `deformedGen`. -/
theorem deformed_ground_eigenvalue (τ h : ℝ) (config : FockConfig) :
    fockL0 (h - τ ^ 2 / 2) (basisState config) =
      (((h - τ ^ 2 / 2 : ℝ) : ℂ) + (energy config : ℂ)) •
        basisState config :=
  fockL0_basisState _ _

/-! ## The zero-space tie: obstruction and exact candidate -/

/-- The map shape of a Fock-to-zero-space tie. No intertwining is
asserted: that is the open datum. -/
structure FockZeroTie where
  toZeroSpace : FockState →ₗ[ℂ] GppSameness.ZeroSpace
  vacuum_ne_zero : toZeroSpace vacuumState ≠ 0

/-- A zero of `ξ` is never an `L₀` eigenvalue: `L₀` eigenvalues are
real, zeros have nonzero height. -/
theorem zero_ne_fockL0_eigenvalue {ρ : ℂ}
    (hρ : GppLogDerivZeroFree.xi ρ = 0) (h : ℝ) (config : FockConfig) :
    ρ ≠ (h : ℂ) + (energy config : ℂ) := by
  intro heq
  have hxi : HeartFermionFold.xi ρ = 0 := by
    have hfun : HeartFermionFold.xi = GppLogDerivZeroFree.xi := by
      funext s
      simp only [HeartFermionFold.xi, GppLogDerivZeroFree.xi]
      ring
    rw [hfun]
    exact hρ
  have him := HeartFermionFold.im_ne_zero_of_xi_eq_zero hxi
  apply him
  rw [heq]
  simp

/-- The naive tie — zero weight `Δ = ρ` as an `L₀` eigenvalue — does
not exist. -/
theorem not_L0ZeroTie :
    ¬ ∃ (h : ℝ) (config : FockConfig) (ρ : ℂ),
      GppLogDerivZeroFree.xi ρ = 0 ∧
        ρ = (h : ℂ) + (energy config : ℂ) := by
  rintro ⟨h, config, ρ, hρ, heq⟩
  exact zero_ne_fockL0_eigenvalue hρ h config heq

/-- The surviving per-zero candidate: `κ = ρ` exactly when `ρ` is on
the critical line at height `τ`. -/
theorem kappa_eq_iff (τ : ℝ) (ρ : ℂ) :
    kappa τ = ρ ↔ ρ.re = 1 / 2 ∧ ρ.im = τ := by
  constructor
  · intro h
    constructor
    · have := congrArg Complex.re h
      simpa [kappa] using this.symm
    · have := congrArg Complex.im h
      simpa [kappa] using this.symm
  · rintro ⟨hre, him⟩
    apply Complex.ext
    · simp [kappa, hre]
    · simp [kappa, him]

/-- Central charge is injective on nonnegative `τ`: distinct zero
heights assigned by `κ = ρ` give distinct representations. One Fock
representation, one `c`, cannot serve the whole zero space through
`κ = ρ` alone. -/
theorem centralCharge_injective_nonneg {τ₁ τ₂ : ℝ}
    (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂)
    (h : 1 + 12 * τ₁ ^ 2 = 1 + 12 * τ₂ ^ 2) : τ₁ = τ₂ := by
  have hsq : τ₁ ^ 2 = τ₂ ^ 2 := by linarith
  nlinarith [sq_nonneg (τ₁ - τ₂), sq_nonneg (τ₁ + τ₂)]

end GppFeiginFuksFock

end

#print axioms GppFeiginFuksFock.extAdjoint_deformedGen
#print axioms GppFeiginFuksFock.annihilate_vacuum
#print axioms GppFeiginFuksFock.fockL0_basisState
#print axioms GppFeiginFuksFock.zero_ne_fockL0_eigenvalue
#print axioms GppFeiginFuksFock.not_L0ZeroTie
#print axioms GppFeiginFuksFock.kappa_eq_iff
