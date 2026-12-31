/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ShellMass
import Mathlib.Tactic

/-!
# Actual packet shell mass form

Continuous density positive at a point has positive shell mass
on some shell around that point
(`exists_shell_mass_pos_of_continuous_pos`), by continuity
giving half-value lower bound on a neighbourhood shell.
Heuristic reading: actual packet density is continuous and
nonzero somewhere for nonzero packet, so some shell carries
mass; uniformity over shells and packets is separate named
obligation, and support-below falsifier shows total mass alone
does not give it.  Heuristic reading: shifted control fails
prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppActualPackets

open MeasureTheory intervalIntegral Topology

/-- Continuous positive density has a positive-mass shell. -/
theorem exists_shell_mass_pos_of_continuous_pos
    (d : ℝ → ℝ) (hd : Continuous d) {t0 : ℝ} (hpos : 0 < d t0) :
    ∃ a b : ℝ, a < b ∧ 0 < ∫ t in a..b, d t := by
  have hcont : ∀ᶠ t in 𝓝 t0, d t0 / 2 < d t :=
    hd.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hcont
  refine ⟨t0 - δ / 2, t0 + δ / 2, by linarith, ?_⟩
  have hpoint : ∀ t ∈ Set.Icc (t0 - δ / 2) (t0 + δ / 2),
      d t0 / 2 ≤ d t := by
    intro t ht
    have hdist : dist t t0 < δ := by
      rw [Real.dist_eq]
      have h1 : t - t0 ≤ δ / 2 := by linarith [ht.2]
      have h2 : -(δ / 2) ≤ t - t0 := by linarith [ht.1]
      rw [abs_lt]
      constructor <;> linarith
    exact le_of_lt (hδ hdist)
  have hci : IntervalIntegrable (fun _ => d t0 / 2)
      MeasureTheory.volume (t0 - δ / 2) (t0 + δ / 2) :=
    intervalIntegrable_const
  have hdi : IntervalIntegrable d MeasureTheory.volume
      (t0 - δ / 2) (t0 + δ / 2) :=
    hd.intervalIntegrable _ _
  have hcomp : (∫ _t in (t0 - δ / 2)..(t0 + δ / 2), d t0 / 2) ≤
      ∫ t in (t0 - δ / 2)..(t0 + δ / 2), d t :=
    intervalIntegral.integral_mono_on (by linarith) hci hdi
      (fun t ht => hpoint t
        (Set.uIcc_of_le (by linarith : t0 - δ / 2 ≤ t0 + δ / 2) ▸ ht))
  rw [intervalIntegral.integral_const] at hcomp
  have hval : ((t0 + δ / 2) - (t0 - δ / 2)) • (d t0 / 2) =
      δ * (d t0 / 2) := by
    rw [smul_eq_mul]; ring
  rw [hval] at hcomp
  have hpos2 : 0 < δ * (d t0 / 2) := by positivity
  linarith

end GppActualPackets

end

#print axioms GppActualPackets.exists_shell_mass_pos_of_continuous_pos
