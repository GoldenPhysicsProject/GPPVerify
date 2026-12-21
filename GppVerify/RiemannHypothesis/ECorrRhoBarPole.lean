/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.ECorrConcretePackets
import GppVerify.RiemannHypothesis.DigammaGaussSeries
import GppVerify.RiemannHypothesis.DigammaQuarterSech
import GppVerify.RiemannHypothesis.LatticeEdgeArchPairing

/-!
# `e_corr` selector layer: the archimedean density has no entire extension

`ρ̄(r) = Re ψ(1/4 + i r / 2) − log π` extends holomorphically to the strip `|Im z| < 1/2` by
`F(z) = ½ (ψ(1/4 + i z / 2) + ψ(1/4 − i z / 2)) − log π`, and `F` has a simple pole at
`z = i/2`.  Hence no entire function agrees with `ρ̄` on `ℝ`; in particular
`¬ SelectorData ρ̄ n` for every `n` (the strip bound is never used).

* `rhoBarExt` and `rhoBarExt_real`: the extension and its agreement with `ρ̄` on `ℝ`;
* `analyticOnNhd_rhoBarExt`: analyticity on the open strip;
* `rhoBarExt_blowup`: `‖F(i (1/2 − t))‖ ≥ 1/t − B` for small `t > 0`;
* `no_entire_extension_rhoBar`: no entire `W` agrees with `ρ̄` on `ℝ`;
* `not_selectorData_rhoBar`: `¬ SelectorData ρ̄ n`.
-/

open Complex Filter Topology Set GppPacketPairing GppECorrSelectorGrowth
  GppArchimedeanFrequencySplit

namespace GppECorrRhoBarPole

/-- The holomorphic extension of `ρ̄` to the strip `|Im z| < 1/2`. -/
noncomputable def rhoBarExt (z : ℂ) : ℂ :=
  (Complex.digamma (1 / 4 + Complex.I * z / 2) + Complex.digamma (1 / 4 - Complex.I * z / 2)) / 2
    - (Real.log Real.pi : ℂ)

/-- On the real line the extension is `ρ̄`. -/
theorem rhoBarExt_real (r : ℝ) : rhoBarExt (r : ℂ) = (rhoBar r : ℂ) := by
  have h1 : (1 / 4 : ℂ) + Complex.I * (r : ℂ) / 2 = zq r := by
    unfold zq
    push_cast
    ring
  have h2 : (1 / 4 : ℂ) - Complex.I * (r : ℂ) / 2 = (starRingEnd ℂ) (zq r) := by
    unfold zq
    push_cast
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hs : ∀ m : ℕ, zq r ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp [zq] at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  unfold rhoBarExt rhoBar
  rw [h1, h2, GppDigammaQuarterSech.digamma_conj hs, Complex.add_conj]
  push_cast
  ring

/-- The strip `|Im z| < 1/2`. -/
def strip : Set ℂ := {z : ℂ | |z.im| < 1 / 2}

theorem isOpen_strip : IsOpen strip := by
  have : strip = Complex.im ⁻¹' Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    ext z; simp [strip, abs_lt]
  rw [this]
  exact isOpen_Ioo.preimage Complex.continuous_im

theorem isPreconnected_strip : IsPreconnected strip := by
  have : strip = Complex.im ⁻¹' Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    ext z; simp [strip, abs_lt]
  rw [this]
  exact ((convex_Ioo (-(1 / 2 : ℝ)) (1 / 2)).linear_preimage Complex.imLm).isPreconnected

theorem mem_integerComplement_of_re {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    s ∈ Complex.integerComplement := by
  rintro ⟨n, hn⟩
  have := congrArg Complex.re hn
  simp at this
  have h2 : (0 : ℝ) < n := by linarith
  have h3 : (n : ℝ) < 1 := by linarith
  have h4 : 0 < n := by exact_mod_cast h2
  have h5 : n < 1 := by exact_mod_cast h3
  omega

theorem analyticOnNhd_rhoBarExt : AnalyticOnNhd ℂ rhoBarExt strip := by
  intro z hz
  have hz' : |z.im| < 1 / 2 := hz
  rw [abs_lt] at hz'
  have hA : (1 / 4 + Complex.I * z / 2 : ℂ) ∈ Complex.integerComplement := by
    refine mem_integerComplement_of_re ?_ ?_ <;> simp <;> linarith [hz'.1, hz'.2]
  have hB : (1 / 4 - Complex.I * z / 2 : ℂ) ∈ Complex.integerComplement := by
    refine mem_integerComplement_of_re ?_ ?_ <;> simp <;> linarith [hz'.1, hz'.2]
  have aA : AnalyticAt ℂ (fun w : ℂ => 1 / 4 + Complex.I * w / 2) z := by fun_prop
  have aB : AnalyticAt ℂ (fun w : ℂ => 1 / 4 - Complex.I * w / 2) z := by fun_prop
  have dA : AnalyticAt ℂ (fun w : ℂ => Complex.digamma (1 / 4 + Complex.I * w / 2)) z :=
    (GppDigammaGaussSeries.analyticAt_digamma hA).comp_of_eq aA rfl
  have dB : AnalyticAt ℂ (fun w : ℂ => Complex.digamma (1 / 4 - Complex.I * w / 2)) z :=
    (GppDigammaGaussSeries.analyticAt_digamma hB).comp_of_eq aB rfl
  unfold rhoBarExt
  exact ((dA.add dB).div_const).sub analyticAt_const

/-- The bounded part of the extension along `z_t = i (1/2 − t)`. -/
noncomputable def regPart (t : ℝ) : ℂ :=
  (Complex.digamma (((t / 2 : ℝ) : ℂ) + 1) + Complex.digamma ((1 / 2 - t / 2 : ℝ) : ℂ)) / 2
    - (Real.log Real.pi : ℂ)

/-- Along `z_t = i (1/2 − t)` the extension is the bounded part minus `1/t`. -/
theorem rhoBarExt_at {t : ℝ} (ht : 0 < t) :
    rhoBarExt (Complex.I * ((1 / 2 - t : ℝ) : ℂ)) = regPart t - 1 / (t : ℂ) := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h1 : (1 / 4 : ℂ) + Complex.I * (Complex.I * ((1 / 2 - t : ℝ) : ℂ)) / 2 = ((t / 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have h2 : (1 / 4 : ℂ) - Complex.I * (Complex.I * ((1 / 2 - t : ℝ) : ℂ)) / 2 =
      ((1 / 2 - t / 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hs : ∀ m : ℕ, ((t / 2 : ℝ) : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrec := Complex.digamma_apply_add_one _ hs
  unfold rhoBarExt regPart
  rw [h1, h2, hrec]
  push_cast
  field_simp
  ring

theorem continuousAt_regPart : ContinuousAt regPart 0 := by
  have hA : ContinuousAt (fun t : ℝ => Complex.digamma (((t / 2 : ℝ) : ℂ) + 1)) 0 := by
    have hc : ContinuousAt Complex.digamma ((((0 : ℝ) / 2 : ℝ) : ℂ) + 1) :=
      GppLatticeEdge.continuousAt_digamma (by simp)
    exact hc.comp_of_eq (by fun_prop) (by simp)
  have hB : ContinuousAt (fun t : ℝ => Complex.digamma ((1 / 2 - t / 2 : ℝ) : ℂ)) 0 := by
    have hc : ContinuousAt Complex.digamma ((((1 : ℝ) / 2 - (0 : ℝ) / 2 : ℝ) : ℂ)) :=
      GppLatticeEdge.continuousAt_digamma (by simp)
    exact hc.comp_of_eq (by fun_prop) (by simp)
  unfold regPart
  exact ((hA.add hB).div_const 2).sub continuousAt_const

/-- **No entire extension.** No entire function agrees with `ρ̄` on `ℝ`. -/
theorem no_entire_extension_rhoBar {W : ℂ → ℂ} (hW : Differentiable ℂ W)
    (hWr : ∀ r : ℝ, W r = rhoBar r) : False := by
  -- identity theorem on the strip
  have han : AnalyticOnNhd ℂ W strip := fun z _ => hW.analyticAt z
  have hseq : Tendsto (fun n : ℕ => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp h0
      rw [Complex.ofReal_zero] at h1
      exact h1
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact_mod_cast this.ne'
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), W z = rhoBarExt z := by
    refine hseq.frequently (Filter.Eventually.of_forall fun n => ?_).frequently
    rw [hWr, rhoBarExt_real]
  have heq : EqOn W rhoBarExt strip :=
    han.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_rhoBarExt isPreconnected_strip
      (show (0 : ℂ) ∈ strip by simp [strip]) hfreq
  -- boundedness of `W` near `i/2`
  have hcont : ContinuousAt W (Complex.I * ((1 / 2 : ℝ) : ℂ)) := hW.continuous.continuousAt
  have hzt : Tendsto (fun t : ℝ => Complex.I * ((1 / 2 - t : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (Complex.I * ((1 / 2 : ℝ) : ℂ))) := by
    have : Continuous (fun t : ℝ => Complex.I * ((1 / 2 - t : ℝ) : ℂ)) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  have hWb : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖W (Complex.I * ((1 / 2 - t : ℝ) : ℂ))‖ ≤ ‖W (Complex.I * ((1 / 2 : ℝ) : ℂ))‖ + 1 := by
    have h1 := (hcont.norm.tendsto.comp hzt)
    have h2 : ∀ᶠ y in 𝓝 ‖W (Complex.I * ((1 / 2 : ℝ) : ℂ))‖,
        y ≤ ‖W (Complex.I * ((1 / 2 : ℝ) : ℂ))‖ + 1 :=
      (eventually_lt_nhds (by linarith : ‖W (Complex.I * ((1 / 2 : ℝ) : ℂ))‖ <
        ‖W (Complex.I * ((1 / 2 : ℝ) : ℂ))‖ + 1)).mono fun y hy => le_of_lt hy
    exact h1.eventually h2
  -- boundedness of the regular part
  have hRb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖regPart t‖ ≤ ‖regPart 0‖ + 1 := by
    have h1 := continuousAt_regPart.norm.tendsto
    have h2 : ∀ᶠ y in 𝓝 ‖regPart 0‖, y ≤ ‖regPart 0‖ + 1 :=
      (eventually_lt_nhds (by linarith : ‖regPart 0‖ < ‖regPart 0‖ + 1)).mono
        fun y hy => le_of_lt hy
    exact (h1.eventually h2).filter_mono nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  have hbig : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖W (Complex.I * ((1 / 2 : ℝ) : ℂ))‖ + 1 + (‖regPart 0‖ + 1) < 1 / t :=
    tendsto_inv_nhdsGT_zero.eventually_gt_atTop _ |>.mono fun t ht => by simpa using ht
  have hall := hWb.and (hRb.and (hsmall.and (hbig.and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))))))
  obtain ⟨t, ht1, ht2, ht3, ht4, ht0⟩ := hall.exists
  have htp : 0 < t := ht0
  have hmem : Complex.I * ((1 / 2 - t : ℝ) : ℂ) ∈ strip := by
    simp only [strip, Set.mem_ofPred_eq, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [abs_lt]; constructor <;> linarith
  have hWF := heq hmem
  rw [rhoBarExt_at htp] at hWF
  have hnorm : ‖regPart t - 1 / (t : ℂ)‖ ≥ 1 / t - ‖regPart t‖ := by
    have h1 : ‖(1 : ℂ) / (t : ℂ)‖ = 1 / t := by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg htp.le]
    have := norm_sub_norm_le (1 / (t : ℂ)) (regPart t)
    rw [h1, norm_sub_rev] at this
    linarith
  rw [← hWF] at hnorm
  linarith

/-- **`ρ̄` carries no selector data.** For every exponent `n`, `¬ SelectorData ρ̄ n`: the
entire-extension requirement alone already fails (the strip bound is never used). -/
theorem not_selectorData_rhoBar (n : ℕ) : ¬ SelectorData rhoBar n := by
  rintro ⟨_, W, hW, hg⟩
  exact no_entire_extension_rhoBar hg.entire fun r => by rw [hW r]

end GppECorrRhoBarPole

#print axioms GppECorrRhoBarPole.not_selectorData_rhoBar
