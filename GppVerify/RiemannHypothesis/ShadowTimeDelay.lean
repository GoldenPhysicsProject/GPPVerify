import GppVerify.RiemannHypothesis.ArchimedeanScatteringRatio
import GppVerify.RiemannHypothesis.DigammaQuarterSech
import GppVerify.RiemannHypothesis.PacketPairingWeilForm

/-!
# The archimedean density is the time delay of the celestial shadow

With `S_∞(s) = γ_ℝ(1−s)/γ_ℝ(s)` (`GppArchimedeanScattering.S`, unimodular on the line) and
`ρ̄(t) = Re ψ(¼ + it/2) − log π` (`GppPacketPairing.rhoBar`):

* `shadow_line_hasDerivAt`: `d/dt S_∞(½ + it) = −i ρ̄(t) · S_∞(½ + it)`.

Since `|S_∞(½+it)| = 1`, this says `ρ̄(t) = −d/dt arg S_∞(½+it)`: the log weight that no constant
celestial weight carries (`EcorrNoConstantWeight`) is the phase velocity (Wigner–Smith time delay)
of the d = 1 shadow intertwiner. No arithmetic input. Source: Heart (D5), GPPDiscovery5 `5f1e811`.
-/

open Complex
open scoped ComplexConjugate

namespace GppShadowTimeDelay

open GppArchimedeanScattering

/-- Off the poles of `Γ(s/2)`. -/
lemma half_ne_neg_nat {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s / 2 ≠ -m := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma differentiableAt_gammaR {s : ℂ} (hs : ∀ m : ℕ, s / 2 ≠ -m) :
    DifferentiableAt ℂ Gammaℝ s := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG : DifferentiableAt ℂ (fun x : ℂ => Gamma (x / 2)) s :=
    (Complex.differentiableAt_Gamma _ hs).comp s ((differentiableAt_id).div_const 2)
  have hP : DifferentiableAt ℂ (fun x : ℂ => (Real.pi : ℂ) ^ (-x / 2)) s :=
    ((differentiableAt_id.neg).div_const 2).const_cpow (Or.inl hπ)
  have e : Gammaℝ = fun x : ℂ => (Real.pi : ℂ) ^ (-x / 2) * Gamma (x / 2) := rfl
  rw [e]
  exact hP.mul hG

lemma deriv_gammaR_eq {s : ℂ} (hs : ∀ m : ℕ, s / 2 ≠ -m) (h0 : Gammaℝ s ≠ 0) :
    deriv Gammaℝ s = gInf s * Gammaℝ s := by
  have := logDeriv_gammaR s hs
  field_simp at this ⊢
  rw [← this]

/-- `g_∞(½ − it) + g_∞(½ + it) = ρ̄(t)`. -/
lemma gInf_pair (t : ℝ) :
    gInf (1 - (1 / 2 + t * I)) + gInf (1 / 2 + t * I) = (GppPacketPairing.rhoBar t : ℂ) := by
  have hz : (1 / 2 + (t : ℂ) * I) / 2 = GppArchimedeanFrequencySplit.zq t := by
    unfold GppArchimedeanFrequencySplit.zq; push_cast; ring
  have hzc : (1 - (1 / 2 + (t : ℂ) * I)) / 2 = conj (GppArchimedeanFrequencySplit.zq t) := by
    have hzre : (GppArchimedeanFrequencySplit.zq t).re = 1 / 4 := by
      simp [GppArchimedeanFrequencySplit.zq]
    have hzim : (GppArchimedeanFrequencySplit.zq t).im = t / 2 := by
      simp [GppArchimedeanFrequencySplit.zq]
    apply Complex.ext
    · rw [Complex.conj_re, hzre]; simp <;> norm_num
    · rw [Complex.conj_im, hzim]; simp <;> ring
  have hnp : ∀ m : ℕ, GppArchimedeanFrequencySplit.zq t ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    unfold GppArchimedeanFrequencySplit.zq at this
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  unfold gInf GppPacketPairing.rhoBar
  rw [hz, hzc, GppDigammaQuarterSech.digamma_conj hnp]
  have hlog : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  rw [hlog]
  set w := digamma (GppArchimedeanFrequencySplit.zq t)
  have hw : conj w + w = 2 * (w.re : ℂ) := by
    rw [add_comm]; exact_mod_cast Complex.add_conj w
  push_cast
  linear_combination (1 / 2 : ℂ) * hw

/-- **The shadow's time delay.** `d/dt S_∞(½ + it) = −i ρ̄(t) S_∞(½ + it)`. -/
theorem shadow_line_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u : ℝ => S (1 / 2 + u * I))
      (-(I * (GppPacketPairing.rhoBar t : ℂ)) * S (1 / 2 + t * I)) t := by
  set s0 : ℂ := 1 / 2 + t * I with hs0
  have hre : 0 < s0.re := by simp [hs0] <;> norm_num
  have hre' : 0 < (1 - s0).re := by simp [hs0] <;> norm_num
  have hp := half_ne_neg_nat hre
  have hSfun : S = fun x : ℂ => Gammaℝ (1 - x) / Gammaℝ x := by funext x; rfl
  have hp' := half_ne_neg_nat hre'
  have hG0 : Gammaℝ s0 ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre
  have hG1 : Gammaℝ (1 - s0) ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre'
  have dG : HasDerivAt Gammaℝ (deriv Gammaℝ s0) s0 := (differentiableAt_gammaR hp).hasDerivAt
  have dG' : HasDerivAt Gammaℝ (deriv Gammaℝ (1 - s0)) (1 - s0) :=
    (differentiableAt_gammaR hp').hasDerivAt
  have hsub : HasDerivAt (fun x : ℂ => 1 - x) (-1) s0 := by
    simpa using (hasDerivAt_id s0).const_sub (1 : ℂ)
  have hnum : HasDerivAt (fun x : ℂ => Gammaℝ (1 - x)) (deriv Gammaℝ (1 - s0) * (-1)) s0 :=
    dG'.comp s0 hsub
  have hS : HasDerivAt S ((deriv Gammaℝ (1 - s0) * (-1) * Gammaℝ s0 -
      Gammaℝ (1 - s0) * deriv Gammaℝ s0) / Gammaℝ s0 ^ 2) s0 := by
    rw [hSfun]
    exact hnum.div dG hG0
  have hline : HasDerivAt (fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * I) I t := by
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    simpa using (h1.mul_const I).const_add (1 / 2 : ℂ)
  have hc := hS.comp t hline
  have hfun : (S ∘ fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * I) = fun u : ℝ => S (1 / 2 + u * I) := rfl
  rw [hfun] at hc
  refine hc.congr_deriv ?_
  rw [deriv_gammaR_eq hp hG0, deriv_gammaR_eq hp' hG1]
  have hpair := gInf_pair t
  rw [← hs0] at hpair
  rw [← hpair]
  rw [hSfun]
  field_simp
  ring

/-- `ρ̄(t)` in `ℝ`: the real form, via the unimodular phase. -/
theorem rhoBar_eq_shadow_time_delay (t : ℝ) :
    (GppPacketPairing.rhoBar t : ℂ) =
      I * (deriv (fun u : ℝ => S (1 / 2 + u * I)) t / S (1 / 2 + t * I)) := by
  have hS0 : S (1 / 2 + t * I) ≠ 0 := by
    intro h
    have := scattering_unimodular t
    rw [h, norm_zero] at this
    exact zero_ne_one this
  rw [(shadow_line_hasDerivAt t).deriv]
  rw [mul_div_assoc, div_self hS0, mul_one, mul_neg, ← mul_assoc, I_mul_I]
  ring

end GppShadowTimeDelay

#print axioms GppShadowTimeDelay.gInf_pair
#print axioms GppShadowTimeDelay.shadow_line_hasDerivAt
#print axioms GppShadowTimeDelay.rhoBar_eq_shadow_time_delay
