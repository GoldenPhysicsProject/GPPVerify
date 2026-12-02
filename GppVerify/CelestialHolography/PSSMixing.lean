import GppVerify.CelestialHolography.PSSMellinDiag
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# The celestial dilation is mixing

On the radial space `L²((0, ∞), dω)` of the `d = 1` state space, every vector's dilation correlation
function decays: `⟨f, U_λ f⟩ → 0` as `λ → ∞` (`dilL2_mixing`). By `mellinL2_dilL2` the correlation is
the Fourier transform of the `L¹` density `|f̃(ξ)|²`, so the Riemann–Lebesgue lemma applies. The
dilation spectrum of every vector is absolutely continuous.

* `inner_mulUnimod_self`: `⟨g, m·g⟩ = ∫ m(x) |g(x)|² dx` for a unimodular multiplier `m`.
* `dilL2_mixing`: **mixing.** `⟨f, U_λ f⟩ → 0` along `λ → ∞`.
* `exists_dilL2_inner_lt`: for `f ≠ 0` the correlation modulus is eventually strictly below `‖f‖²`.

Status: all statements **proved**. No zero, no arithmetic object, no import from
`GppVerify/RiemannHypothesis/`. No `sorry`, no axiom.
-/

open MeasureTheory Complex Filter Topology
open scoped FourierTransform Real
open GppMellinPlancherelL2 GppPSSStateSpace

namespace GppPSSStateSpace

/-- `⟨g, m·g⟩ = ∫ m |g|²` for a unimodular multiplier. -/
theorem inner_mulUnimod_self (m : ℝ → ℂ) (hm : Measurable m) (hu : ∀ x, ‖m x‖ = 1)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ g (mulUnimod m hm hu g) = ∫ x, m x * ((‖(g : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulUnimod_ae hm hu g] with x hx
  rw [hx]
  simp only [RCLike.inner_apply]
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **The celestial dilation is mixing.** The correlation `⟨f, U_λ f⟩` of any radial state tends to
`0` as `λ → ∞`. -/
theorem dilL2_mixing (f : Lp ℂ 2 μHalf) :
    Tendsto (fun l : ℝ => inner ℂ f (dilL2 l f)) atTop (𝓝 0) := by
  have key : ∀ l : ℝ, inner ℂ f (dilL2 l f) =
      ∫ x, 𝐞 (-(x * (-Real.log l))) • ((‖((mellinL2 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    intro l
    rw [← mellinL2.inner_map_map f (dilL2 l f), mellinL2_dilL2,
      inner_mulUnimod_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [phase]
    congr 2
    push_cast
    ring
  simp_rw [key]
  have hRL := Real.tendsto_integral_exp_smul_cocompact
    (fun x : ℝ => ((‖((mellinL2 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ))
  refine hRL.comp ?_
  rw [cocompact_eq_atBot_atTop]
  exact (tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop).mono_right le_sup_left

/-- A nonzero state's dilation correlation modulus is eventually strictly below `‖f‖²`. -/
theorem exists_dilL2_inner_lt (f : Lp ℂ 2 μHalf) (hf : f ≠ 0) :
    ∃ L : ℝ, ∀ l ≥ L, ‖inner ℂ f (dilL2 l f)‖ < ‖f‖ ^ 2 := by
  have hpos : 0 < ‖f‖ ^ 2 := by positivity
  have h := Filter.Tendsto.eventually_lt_const (by simpa using hpos) (dilL2_mixing f).norm
  rw [eventually_atTop] at h
  simpa using h

end GppPSSStateSpace

#print axioms GppPSSStateSpace.inner_mulUnimod_self
#print axioms GppPSSStateSpace.dilL2_mixing
#print axioms GppPSSStateSpace.exists_dilL2_inner_lt
