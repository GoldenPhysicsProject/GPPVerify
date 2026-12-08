/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.LatticeEdgeArchPairing
import GppVerify.RiemannHypothesis.LatticeEdgePrimePairing
import GppVerify.RiemannHypothesis.PoleHalfFold

/-!
# The order-2 assembly: `weilForm (foldMap g) = Q_lattice g + ∫ g e^{−|u|}`

The whole-line Weil form of the folded test function `foldMap g = e^{−|u|/2} g` is the lattice edge's
time-delay pairing plus one explicit Cauchy term.

* `delaySigma σ τ = lamLog(1+σ+iτ) + lamLog(1+σ−iτ)`: the lattice time delay at `Re Δ = 1 + σ`.
* `pairComp g σ = (1/2π) ∫ ĝ(τ) [D_σ(τ) + 2σ/(σ² + τ²)] dτ`: the delay pairing with the pole
  compensator `2σ/(σ²+τ²)` (the Abel level of Weil's `δ`-pole at the edge). The compensator is needed:
  `ζ'/ζ(1+σ±iτ) ≈ −1/(σ±iτ)` is already inside the prime sum, so the bare `σ → 0⁺` limit is
  `Q_lattice g − ∫ g`.
* `delay_pairing_split`, `pairComp_eq`: for `0 < σ ≤ 1`, `pairComp g σ` is the archimedean pairing
  minus the two edge prime sums plus the compensator pairing (`lamLog_eq_sub_lseries`,
  `prime_pairing`, `integrable_hline_mul_lseries`).
* `edge_sums_eq_primeSide`: at `σ = 0` the two edge sums are `primeSide (foldMap g)` for even `g`.
* `pairComp_tendsto`: `pairComp g σ → archimedeanTerm (foldMap g) − primeSide (foldMap g) + ∫ g`
  as `σ → 0⁺` (archimedean limit `arch_pairing_tendsto`/`arch_pairing_zero_eq`; prime limit
  `prime_sum_tendsto`; compensator limit `GppAbelDelta.abel_pole_delta_explicit` with
  `GppPoleHalf.hline_zero`).
* `QLattice g`: the real part of that limit, defined as `limUnder`.
* `weilForm_foldMap_eq`: for even `g` in the test class,
  `weilForm (foldMap g) = QLattice g + ∫ g e^{−|u|}`, from the pole half `poleIntegral_foldMap`
  (`poleTerm (foldMap g) = ∫ g + ∫ g e^{−|u|}`).

The identity holds for every even smooth compactly supported `g` and takes no hypothesis on the zeros
of `ζ`: it relates the Weil form on the line to the lattice's regularised edge pairing. No `sorry`,
no axiom.
-/

open Complex Set MeasureTheory Filter Topology GppMeyerSpectralWeil GppArchimedeanId GppExplicitFormulaE1

namespace GppLatticeEdge

/-- The lattice time delay at `Re Δ = 1 + σ`. -/
noncomputable def delaySigma (σ τ : ℝ) : ℂ :=
  GppLatticeShadow.lamLog (1 + (σ : ℂ) + τ * Complex.I) +
    GppLatticeShadow.lamLog (1 + (σ : ℂ) - τ * Complex.I)

lemma delaySigma_eq {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    delaySigma σ τ = archPair σ τ +
      (-LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (1 + (σ : ℂ) + (1 : ℝ) * τ * Complex.I) +
       -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (1 + (σ : ℂ) + ((-1 : ℝ) : ℝ) * τ * Complex.I)) := by
  have h1 : 1 < (1 + (σ : ℂ) + τ * Complex.I).re := by simp; linarith
  have h2 : 1 < (1 + (σ : ℂ) - τ * Complex.I).re := by simp; linarith
  unfold delaySigma archPair
  rw [lamLog_eq_sub_lseries h1, lamLog_eq_sub_lseries h2]
  have e1 : (1 + (σ : ℂ) + ((1 : ℝ) : ℂ) * τ * Complex.I) = 1 + (σ : ℂ) + τ * Complex.I := by push_cast; ring
  have e2 : (1 + (σ : ℂ) + (((-1 : ℝ)) : ℂ) * τ * Complex.I) = 1 + (σ : ℂ) - τ * Complex.I := by push_cast; ring
  rw [e1, e2]
  ring


lemma continuous_archPair_line {σ : ℝ} (hσ : 0 ≤ σ) : Continuous (fun τ : ℝ => archPair σ τ) := by
  refine continuous_iff_continuousAt.2 fun τ => ?_
  exact ContinuousAt.comp (f := fun τ : ℝ => ((σ, τ) : ℝ × ℝ)) (x := τ)
    (continuousAt_archPair σ τ hσ) (by fun_prop : Continuous fun τ : ℝ => ((σ, τ) : ℝ × ℝ)).continuousAt

lemma integrable_hline_mul_archPair {g : ℝ → ℝ} (hg : IsTestFunction g) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) : Integrable (fun τ : ℝ => hline g τ * archPair σ τ) := by
  obtain ⟨K, hK0, hK⟩ := norm_archPair_le
  refine ((integrable_weight_hline hg).const_mul K).mono' ?_ ?_
  · exact ((hline_continuous hg).mul (continuous_archPair_line hσ0)).aestronglyMeasurable
  · refine ae_of_all _ fun τ => ?_
    rw [norm_mul]
    have := hK σ τ hσ0 hσ1
    calc ‖hline g τ‖ * ‖archPair σ τ‖ ≤ ‖hline g τ‖ * (K * (4 + |τ|)) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = K * ((4 + |τ|) * ‖hline g τ‖) := by ring

/-- **The delay pairing at `σ > 0` splits** into the archimedean pairing and the two prime sums. -/
theorem delay_pairing_split {g : ℝ → ℝ} (hg : IsTestFunction g) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∫ τ : ℝ, hline g τ * delaySigma σ τ =
      (∫ τ : ℝ, hline g τ * archPair σ τ) +
        (-(((2 * Real.pi : ℝ) : ℂ)) * ((∑' n : ℕ, aN σ n * g (1 * Real.log n) : ℝ) : ℂ) +
         -(((2 * Real.pi : ℝ) : ℂ)) * ((∑' n : ℕ, aN σ n * g ((-1) * Real.log n) : ℝ) : ℂ)) := by
  have hI1 := integrable_hline_mul_archPair hg hσ.le hσ1
  have hI2 := integrable_hline_mul_lseries hg hσ 1
  have hI3 := integrable_hline_mul_lseries hg hσ (-1)
  have hpt : ∀ τ : ℝ, hline g τ * delaySigma σ τ = hline g τ * archPair σ τ +
      (hline g τ * (-LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        (1 + (σ : ℂ) + (1 : ℝ) * τ * Complex.I)) +
       hline g τ * (-LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        (1 + (σ : ℂ) + (-1 : ℝ) * τ * Complex.I))) := by
    intro τ
    rw [delaySigma_eq hσ τ]; ring
  simp_rw [hpt]
  have hI23 : Integrable (fun τ : ℝ => hline g τ * (-LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        (1 + (σ : ℂ) + (1 : ℝ) * τ * Complex.I)) +
       hline g τ * (-LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        (1 + (σ : ℂ) + (-1 : ℝ) * τ * Complex.I))) := hI2.add hI3
  rw [integral_add hI1 hI23, integral_add hI2 hI3, prime_pairing hg hσ 1,
    prime_pairing hg hσ (-1)]


/-- The pole compensator `2σ/(σ² + τ²)` (the Abel level of Weil's `δ`-pole at the edge). -/
noncomputable def poleComp (σ τ : ℝ) : ℂ := ((2 * σ / (σ ^ 2 + τ ^ 2) : ℝ) : ℂ)

/-- **The compensated lattice pairing** `(1/2π) ∫ ĝ(τ) [D_σ(τ) + 2σ/(σ² + τ²)] dτ`. -/
noncomputable def pairComp (g : ℝ → ℝ) (σ : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ τ : ℝ, hline g τ * (delaySigma σ τ + poleComp σ τ)

lemma integrable_hline_mul_poleComp {g : ℝ → ℝ} (hg : IsTestFunction g) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun τ : ℝ => hline g τ * poleComp σ τ) := by
  refine ((hline_integrable hg).norm.mul_const (2 / σ)).mono' ?_ ?_
  · refine (hline_continuous hg).aestronglyMeasurable.mul ?_
    unfold poleComp
    have : Continuous (fun τ : ℝ => (2 * σ / (σ ^ 2 + τ ^ 2) : ℝ)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) (fun τ => ?_)
      positivity
    exact (Complex.continuous_ofReal.comp this).aestronglyMeasurable
  · refine ae_of_all _ fun τ => ?_
    rw [norm_mul]
    unfold poleComp
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [div_le_div_iff₀ (by positivity) hσ]
    nlinarith [sq_nonneg τ, sq_nonneg σ, mul_pos hσ hσ]

/-- **The compensated pairing, split.** -/
theorem pairComp_eq {g : ℝ → ℝ} (hg : IsTestFunction g) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    pairComp g σ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ τ : ℝ, hline g τ * archPair σ τ) -
        (((∑' n : ℕ, aN σ n * g (1 * Real.log n) : ℝ) : ℂ) +
         ((∑' n : ℕ, aN σ n * g ((-1) * Real.log n) : ℝ) : ℂ)) +
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ τ : ℝ, hline g τ * poleComp σ τ := by
  have hI1 : Integrable (fun τ : ℝ => hline g τ * delaySigma σ τ) := by
    have hpt : ∀ τ : ℝ, hline g τ * delaySigma σ τ = hline g τ * archPair σ τ +
      (hline g τ * (-LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        (1 + (σ : ℂ) + (1 : ℝ) * τ * Complex.I)) +
       hline g τ * (-LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        (1 + (σ : ℂ) + (-1 : ℝ) * τ * Complex.I))) := by
      intro τ; rw [delaySigma_eq hσ τ]; ring
    simp_rw [hpt]
    exact (integrable_hline_mul_archPair hg hσ.le hσ1).add
      ((integrable_hline_mul_lseries hg hσ 1).add (integrable_hline_mul_lseries hg hσ (-1)))
  have hI2 := integrable_hline_mul_poleComp hg hσ
  unfold pairComp
  have : ∀ τ : ℝ, hline g τ * (delaySigma σ τ + poleComp σ τ) =
      hline g τ * delaySigma σ τ + hline g τ * poleComp σ τ := fun τ => by ring
  simp_rw [this]
  rw [integral_add hI1 hI2, delay_pairing_split hg hσ hσ1]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi
  push_cast at hpiC ⊢
  field_simp
  ring


lemma summable_edge_sum {g : ℝ → ℝ} (hg : HasCompactSupport g) {sg : ℝ} (hsg : |sg| = 1) (σ : ℝ) :
    Summable (fun n : ℕ => aN σ n * g (sg * Real.log n)) := by
  obtain ⟨N, hN⟩ := prime_sum_finite hg hsg
  refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) (fun n hn => ?_)
  exact hN σ n (by simpa [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn)

/-- At `σ = 0` the two edge sums add up to the line prime side of `foldMap g`. -/
theorem edge_sums_eq_primeSide {g : ℝ → ℝ} (hg : HasCompactSupport g) (hev : ∀ u, g (-u) = g u) :
    (∑' n : ℕ, aN 0 n * g (1 * Real.log n)) + (∑' n : ℕ, aN 0 n * g ((-1) * Real.log n)) =
      GppWeilLadder.primeSide (GppEdgeLineFold.foldMap g) := by
  rw [primeSide_foldMap_eq hev,
    ← (summable_edge_sum hg (sg := 1) (by simp) 0).tsum_add (summable_edge_sum hg (sg := -1) (by simp) 0)]
  refine tsum_congr fun n => ?_
  simp only [one_mul, neg_mul, mul_add]

/-- **The compensated lattice pairing converges** to `archimedeanTerm(foldMap g) − primeSide(foldMap g) + ∫ g`. -/
theorem pairComp_tendsto {g : ℝ → ℝ} (hg : IsTestFunction g) (hev : ∀ u, g (-u) = g u) :
    Tendsto (pairComp g) (𝓝[>] 0)
      (𝓝 (((GppArchimedeanFloor.archimedeanTerm (GppEdgeLineFold.foldMap g) -
        GppWeilLadder.primeSide (GppEdgeLineFold.foldMap g) + ∫ u : ℝ, g u : ℝ) : ℂ))) := by
  have hA := (arch_pairing_tendsto hg).const_mul (((1 / (2 * Real.pi) : ℝ) : ℂ))
  rw [arch_pairing_zero_eq hg hev] at hA
  have hP1 := (Complex.continuous_ofReal.tendsto _).comp (prime_sum_tendsto hg.2 (sg := 1) (by simp))
  have hP2 := (Complex.continuous_ofReal.tendsto _).comp (prime_sum_tendsto hg.2 (sg := -1) (by simp))
  obtain ⟨M, hM⟩ := GppPoleHalf.hline_bounded hg
  have hC := GppAbelDelta.abel_pole_delta_explicit (hline_continuous hg) hM
  rw [GppPoleHalf.hline_zero] at hC
  have hall := (hA.sub (hP1.add hP2)).add hC
  have hlim : (((GppArchimedeanFloor.archimedeanTerm (GppEdgeLineFold.foldMap g) : ℝ) : ℂ) -
      (((∑' n : ℕ, aN 0 n * g (1 * Real.log n) : ℝ) : ℂ) +
       ((∑' n : ℕ, aN 0 n * g ((-1) * Real.log n) : ℝ) : ℂ)) + ((∫ u : ℝ, g u : ℝ) : ℂ)) =
      (((GppArchimedeanFloor.archimedeanTerm (GppEdgeLineFold.foldMap g) -
        GppWeilLadder.primeSide (GppEdgeLineFold.foldMap g) + ∫ u : ℝ, g u : ℝ) : ℂ)) := by
    rw [← edge_sums_eq_primeSide hg.2 hev]
    push_cast; ring
  rw [hlim] at hall
  refine hall.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
  rw [pairComp_eq hg hσ.1 hσ.2.le]
  simp only [Function.comp_apply, poleComp]
  push_cast
  ring


/-- **`Q_lattice`**: the pole-compensated `σ → 0⁺` limit of the lattice time-delay pairing
`(1/2π) ∫ ĝ(τ)[D_σ(τ) + 2σ/(σ² + τ²)] dτ` (real part of the limit). -/
noncomputable def QLattice (g : ℝ → ℝ) : ℝ := (limUnder (𝓝[>] (0 : ℝ)) (pairComp g)).re

/-- **The order-2 assembly.** For even `g` in the test class,
`weilForm (foldMap g) = Q_lattice g + ∫ g e^{−|u|}`. -/
theorem weilForm_foldMap_eq {g : ℝ → ℝ} (hg : IsTestFunction g) (hev : ∀ u, g (-u) = g u) :
    GppArithmeticReflection.weilForm (GppEdgeLineFold.foldMap g) =
      QLattice g + ∫ u : ℝ, g u * Real.exp (-|u|) := by
  have hint : Integrable g := hg.1.continuous.integrable_of_hasCompactSupport hg.2
  have hint' : Integrable fun u : ℝ => g u * Real.exp (-|u|) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hg.2.mul_right)
    exact hg.1.continuous.mul (by fun_prop)
  have hlim := (pairComp_tendsto hg hev).limUnder_eq
  have hQ : QLattice g = GppArchimedeanFloor.archimedeanTerm (GppEdgeLineFold.foldMap g) -
      GppWeilLadder.primeSide (GppEdgeLineFold.foldMap g) + ∫ u : ℝ, g u := by
    unfold QLattice
    rw [hlim, Complex.ofReal_re]
  unfold GppArithmeticReflection.weilForm GppArithmeticReflection.poleTerm
  rw [GppEdgeLineFold.poleIntegral_foldMap hint hint', hQ]
  ring

end GppLatticeEdge

#print axioms GppLatticeEdge.delay_pairing_split
#print axioms GppLatticeEdge.pairComp_eq
#print axioms GppLatticeEdge.edge_sums_eq_primeSide
#print axioms GppLatticeEdge.pairComp_tendsto
#print axioms GppLatticeEdge.weilForm_foldMap_eq
