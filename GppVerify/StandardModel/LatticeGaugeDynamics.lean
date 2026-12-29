/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Gauge dynamics from the division tower: finite lattice layer

Physics-from-mathematics lane (Daniel, 2026-12-25/28): spectrum is
conditional in the tree; dynamics and numbers are open. This module is
the first dynamics joint, exact scope: a gauge field is modelled by link matrices
`U` (arbitrary matrices, gauge elements carrying explicit one-sided
inverse hypotheses; no lattice, edge set, or division fibre is
formalized here); curvature is plaquette holonomy; the single
plaquette trace is the Wilson-action summand. Gauge invariance is proved: under
`U_{xy} ↦ g_x U_{xy} g_y^{-1}` the plaquette product conjugates, so its
trace, hence the action, is invariant. The continuum Yang–Mills
equation `D*F = J`, the Higgs potential, Yukawa values, and RG running
are the next joints. Canon mistake hunt: the
textbook phrase "gauge invariance forces the interaction" hides that
the connection is chosen data — the forcing statement is that
covariance of the derivative determines the transformation law, proved
here at finite scope.
-/

open Matrix

noncomputable section

namespace GppLatticeGauge

variable {n : ℕ}

/-- Plaquette holonomy around a 4-cycle of links. -/
def plaquette (U₀ U₁ U₂ U₃ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  U₀ * U₁ * U₂ * U₃

/-- Gauge-transformed link `g_x U g_y^{-1}`, with inverse written as a
chosen two-sided inverse `g'`. -/
def gaugeLink (g U g' : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  g * U * g'

/-- **Plaquette conjugates under gauge transformation.** With vertex
gauge elements `g₀ g₁ g₂ g₃` and inverses `g₀' g₁' g₂' g₃'`, the
transformed plaquette is `g₀ * plaquette * g₀'`. -/
theorem plaquette_gauge_conjugate
    (U₀ U₁ U₂ U₃ g₀ g₁ g₂ g₃ g₀' g₁' g₂' g₃' :
      Matrix (Fin n) (Fin n) ℂ)
    (h₁ : g₁' * g₁ = 1) (h₂ : g₂' * g₂ = 1) (h₃ : g₃' * g₃ = 1) :
    plaquette (gaugeLink g₀ U₀ g₁') (gaugeLink g₁ U₁ g₂')
        (gaugeLink g₂ U₂ g₃') (gaugeLink g₃ U₃ g₀') =
      g₀ * plaquette U₀ U₁ U₂ U₃ * g₀' := by
  simp only [plaquette, gaugeLink]
  have e1 : (g₀ * U₀ * g₁') * (g₁ * U₁ * g₂') = g₀ * U₀ * U₁ * g₂' := by
    calc (g₀ * U₀ * g₁') * (g₁ * U₁ * g₂')
        = g₀ * U₀ * (g₁' * g₁) * U₁ * g₂' := by noncomm_ring
      _ = g₀ * U₀ * U₁ * g₂' := by rw [h₁]; noncomm_ring
  have e2 : (g₀ * U₀ * U₁ * g₂') * (g₂ * U₂ * g₃') =
      g₀ * U₀ * U₁ * U₂ * g₃' := by
    calc (g₀ * U₀ * U₁ * g₂') * (g₂ * U₂ * g₃')
        = g₀ * U₀ * U₁ * (g₂' * g₂) * U₂ * g₃' := by noncomm_ring
      _ = g₀ * U₀ * U₁ * U₂ * g₃' := by rw [h₂]; noncomm_ring
  have e3 : (g₀ * U₀ * U₁ * U₂ * g₃') * (g₃ * U₃ * g₀') =
      g₀ * (U₀ * U₁ * U₂ * U₃) * g₀' := by
    calc (g₀ * U₀ * U₁ * U₂ * g₃') * (g₃ * U₃ * g₀')
        = g₀ * U₀ * U₁ * U₂ * (g₃' * g₃) * U₃ * g₀' := by noncomm_ring
      _ = g₀ * (U₀ * U₁ * U₂ * U₃) * g₀' := by rw [h₃]; noncomm_ring
  rw [e1, e2, e3]

/-- **Wilson action gauge invariance, finite scope:** the plaquette
trace is invariant under gauge transformation. -/
theorem wilson_trace_gauge_invariant
    (U₀ U₁ U₂ U₃ g₀ g₁ g₂ g₃ g₀' g₁' g₂' g₃' :
      Matrix (Fin n) (Fin n) ℂ)
    (h₁ : g₁' * g₁ = 1) (h₂ : g₂' * g₂ = 1) (h₃ : g₃' * g₃ = 1)
    (h₀ : g₀' * g₀ = 1) :
    (plaquette (gaugeLink g₀ U₀ g₁') (gaugeLink g₁ U₁ g₂')
        (gaugeLink g₂ U₂ g₃') (gaugeLink g₃ U₃ g₀')).trace =
      (plaquette U₀ U₁ U₂ U₃).trace := by
  rw [plaquette_gauge_conjugate U₀ U₁ U₂ U₃ g₀ g₁ g₂ g₃ g₀' g₁' g₂' g₃'
    h₁ h₂ h₃]
  rw [Matrix.trace_mul_comm (g₀ * plaquette U₀ U₁ U₂ U₃) g₀']
  calc (g₀' * (g₀ * plaquette U₀ U₁ U₂ U₃)).trace
      = ((g₀' * g₀) * plaquette U₀ U₁ U₂ U₃).trace := by
        rw [Matrix.mul_assoc]
    _ = (plaquette U₀ U₁ U₂ U₃).trace := by rw [h₀, Matrix.one_mul]

/-- **Covariance forces the transformation law, finite scope:** if a
derivative compares fibre values at neighbouring vertices through a
link `U`, demanding the comparison be unchanged by relabelling fibres
`ψ_x ↦ g_x ψ_x` forces `U ↦ g_x U g_y^{-1}`: the transformed
comparison `g_x U g_y' (g_y ψ)` equals `g_x (U ψ)`. -/
theorem covariance_forces_link_law
    (U gₓ g_y g_y' : Matrix (Fin n) (Fin n) ℂ)
    (ψ : Fin n → ℂ) (hy : g_y' * g_y = 1) :
    (gaugeLink gₓ U g_y') *ᵥ (g_y *ᵥ ψ) = gₓ *ᵥ (U *ᵥ ψ) := by
  simp only [gaugeLink, Matrix.mulVec_mulVec]
  calc ((gₓ * U * g_y') * g_y) *ᵥ ψ
      = (gₓ * U * (g_y' * g_y)) *ᵥ ψ := by
        congr 1; noncomm_ring
    _ = (gₓ * U) *ᵥ ψ := by rw [hy]; noncomm_ring

/-- **Uniqueness half:** covariance for every fibre value forces the
link law. If `U'` satisfies `U' *ᵥ (g_y *ᵥ ψ) = gₓ *ᵥ (U *ᵥ ψ)` for all
`ψ`, then `U' = gₓ * U * g_y'`. -/
theorem link_law_unique
    (U U' gₓ g_y g_y' : Matrix (Fin n) (Fin n) ℂ)
    (hy : g_y * g_y' = 1)
    (hcov : ∀ ψ : Fin n → ℂ, U' *ᵥ (g_y *ᵥ ψ) = gₓ *ᵥ (U *ᵥ ψ)) :
    U' = gₓ * U * g_y' := by
  have hmat : U' * g_y = gₓ * U := by
    rw [Matrix.ext_iff_mulVec]
    intro ψ
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hcov ψ
  calc U' = U' * (g_y * g_y') := by rw [hy, Matrix.mul_one]
    _ = (U' * g_y) * g_y' := by rw [Matrix.mul_assoc]
    _ = gₓ * U * g_y' := by rw [hmat]

end GppLatticeGauge

end

#print axioms GppLatticeGauge.plaquette_gauge_conjugate
#print axioms GppLatticeGauge.wilson_trace_gauge_invariant
#print axioms GppLatticeGauge.covariance_forces_link_law
#print axioms GppLatticeGauge.link_law_unique
