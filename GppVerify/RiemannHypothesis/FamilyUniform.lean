/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ActualNormalizedPacket
import Mathlib.Tactic

/-!
# Arbitrary family uniform constants

For an arbitrary packet family, a uniform `L¹` integral
bound `K` gives amplitude at most `K` for every member and
frequency (`family_amplitude_uniform`), and a uniform moment
integral bound `M` gives moment amplitude at most `M`
(`family_moment_uniform`); together
(`family_uniform_constants`).  The uniform hypothesis is
load-bearing: scaled unit packets `n * unitPacket` admit no
uniform integral bound (`no_uniform_scaled_unit`).
Heuristic reading: uniformity over a family is exactly a
uniform integral bound, nothing about the family shape;
verifying the bound for the actual prime packet family
remains named obligation.  Heuristic reading: shifted
control fails prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppFamilyUniform

open MeasureTheory GppNormalizedPackets GppActualNormalizedPacket

/-- Uniform integral bound gives uniform amplitude. -/
theorem family_amplitude_uniform {ι : Type*} (f : ι → ℝ → ℝ)
    {K : ℝ} (hK : ∀ i, (∫ u : ℝ, |f i u|) ≤ K) (i : ι) (t : ℝ) :
    ‖GppArchimedeanId.hline (f i) t‖ ≤ K :=
  normalized_amplitude_le (f i) (hK i) t

/-- Uniform moment integral bound gives uniform moment amplitude. -/
theorem family_moment_uniform {ι : Type*} (f : ι → ℝ → ℝ)
    {M : ℝ} (hM : ∀ i, (∫ u : ℝ, |u * f i u|) ≤ M) (i : ι) (t : ℝ) :
    ‖GppArchimedeanId.hline (fun u => u * f i u) t‖ ≤ M :=
  normalized_moment_le (f i) (hM i) t

/-- Both uniform constants together. -/
theorem family_uniform_constants {ι : Type*} (f : ι → ℝ → ℝ)
    {K M : ℝ} (hK : ∀ i, (∫ u : ℝ, |f i u|) ≤ K)
    (hM : ∀ i, (∫ u : ℝ, |u * f i u|) ≤ M) (i : ι) (t : ℝ) :
    ‖GppArchimedeanId.hline (f i) t‖ ≤ K ∧
      ‖GppArchimedeanId.hline (fun u => u * f i u) t‖ ≤ M :=
  ⟨family_amplitude_uniform f hK i t,
    family_moment_uniform f hM i t⟩

/-- Scaled unit packet integral is the scale. -/
theorem scaled_unit_integral (n : ℕ) :
    (∫ u : ℝ, |(n : ℝ) * unitPacket u|) = n := by
  have h : (fun u : ℝ => |(n : ℝ) * unitPacket u|) =
      fun u => (n : ℝ) * |unitPacket u| := by
    funext u
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  rw [h, integral_const_mul, unitPacket_integral_abs, mul_one]

/-- No uniform integral bound for scaled unit packets. -/
theorem no_uniform_scaled_unit :
    ¬ ∃ K : ℝ, ∀ n : ℕ,
      (∫ u : ℝ, |(n : ℝ) * unitPacket u|) ≤ K := by
  rintro ⟨K, hK⟩
  obtain ⟨n, hn⟩ := exists_nat_gt K
  have := hK n
  rw [scaled_unit_integral] at this
  exact not_le.mpr hn this

end GppFamilyUniform

end

#print axioms GppFamilyUniform.family_amplitude_uniform
#print axioms GppFamilyUniform.family_moment_uniform
#print axioms GppFamilyUniform.family_uniform_constants
#print axioms GppFamilyUniform.scaled_unit_integral
#print axioms GppFamilyUniform.no_uniform_scaled_unit
