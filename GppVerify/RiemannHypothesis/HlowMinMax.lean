import GppVerify.RiemannHypothesis.MinMaxForms
import GppVerify.RiemannHypothesis.BNformFourierLower
import GppVerify.RiemannHypothesis.BandBridge

/-!
# `hlow`: the lower estimate for the min–max values of `B_{L,N}`

Domain `testDomain L`: real test functions (`C^∞`, compact support) vanishing outside `[−L/2, L/2]`, a
real vector space. The R1 min–max value `mu` (MinMaxForms) of the form `BNform N` against the norm
`‖g‖² = autocorr g 0 = ∫ g²` is bounded below, for every `n ≥ 1` and `R ≥ 0`, by

  `θ(N) + κ_L + a(R) (1 − L R / (π n))`,

with `a = kineticSymbol`, `θ(N) = Σ_{p ≤ N} log p` and `κ_L = C∞ + L − 2 sinh(L/2)`.

Proof. For an `n`-dimensional `V`, a real orthonormal basis (Gram–Schmidt through the injection into
`Lp ℝ 2`) is `ℂ`-orthonormal in `L²(I; ℂ)` (`orthonormal_gLp`); `sum_bandEnergy_le` bounds
`Σ_j band_R f_j ≤ L R / π`, so some unit `f_j` has `band_R f_j ≤ L R / (π n)`; the Fourier-side lower bound
`BNform_ge_kinetic` evaluates `BNform` at that `f_j`.

This is the min–max value of the form on the test-function domain (route R1); identifying it with the
eigenvalues of the closed operator is the separate R2 construction.
-/

open MeasureTheory Set GppMinMax GppTimeBand GppBandBridge GppBNformFourier GppArithmeticReflection
open scoped ContDiff ENNReal

noncomputable section

namespace GppHlow

/-- Real test functions vanishing outside `[−L/2, L/2]`. -/
def testDomain (L : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ y : ℝ, L / 2 < |y| → g y = 0}
  add_mem' := by
    rintro f g ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩
    exact ⟨hf1.add hg1, hf2.add hg2, fun y hy => by simp [hf3 y hy, hg3 y hy]⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨hf1, hf2, hf3⟩
    exact ⟨hf1.const_smul c, hf2.smul_left, fun y hy => by simp [hf3 y hy]⟩

theorem mem_testDomain {L : ℝ} {g : ℝ → ℝ} :
    g ∈ testDomain L ↔ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ y : ℝ, L / 2 < |y| → g y = 0 :=
  Iff.rfl

variable {L : ℝ}

theorem memLp_dom (g : testDomain L) : MemLp g.1 2 (volume : Measure ℝ) :=
  ((mem_testDomain.1 g.2).1.continuous).memLp_of_hasCompactSupport (mem_testDomain.1 g.2).2.1

/-- The injection of the test domain into `L²(ℝ)`. -/
def toL2 (L : ℝ) : testDomain L →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ) where
  toFun g := (memLp_dom g).toLp g.1
  map_add' f g := by
    rw [← MemLp.toLp_add]; rfl
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]; rfl

theorem toL2_injective (L : ℝ) : Function.Injective (toL2 L) := by
  intro f g h
  have hae : f.1 =ᵐ[volume] g.1 := by
    have h1 := MemLp.coeFn_toLp (memLp_dom f)
    have h2 := MemLp.coeFn_toLp (memLp_dom g)
    have h3 : ((toL2 L f : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
        ((toL2 L g : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) := by rw [h]
    exact h1.symm.trans (h3.trans h2)
  exact Subtype.ext (Continuous.ae_eq_iff_eq volume
    (mem_testDomain.1 f.2).1.continuous (mem_testDomain.1 g.2).1.continuous |>.1 hae)

/-- The real `L²` inner product of two test functions is the integral of their product. -/
theorem inner_toL2 (f g : testDomain L) :
    inner ℝ (toL2 L f) (toL2 L g) = ∫ x : ℝ, f.1 x * g.1 x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_dom f), MemLp.coeFn_toLp (memLp_dom g)] with x h1 h2
  show inner ℝ ((memLp_dom f).toLp f.1 x) ((memLp_dom g).toLp g.1 x) = _
  rw [h1, h2]
  simp [RCLike.inner_apply, mul_comm]


/-- A finite-dimensional subspace `W` of a real Hilbert space with `finrank W = n` contains an
orthonormal family of `n` vectors. -/
theorem exists_orthonormal_in {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] {n : ℕ} (hW : Module.finrank ℝ W = n) :
    ∃ w : Fin n → E, (∀ i, w i ∈ W) ∧ ∀ i j, inner ℝ (w i) (w j) = if i = j then (1 : ℝ) else 0 := by
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  refine ⟨fun i => (b i : E), fun i => (b i).2, fun i j => ?_⟩
  have := (orthonormal_iff_ite.1 b.orthonormal) i j
  simpa using this

/-- **Real-orthonormal bases.** An `n`-dimensional subspace `V` of the test domain contains `n` functions
`f_j` with `∫ f_i f_j = δ_ij`. -/
theorem exists_orthonormal (V : Submodule ℝ (testDomain L)) {n : ℕ}
    (hV : Module.finrank ℝ V = n) :
    ∃ f : Fin n → testDomain L, (∀ i, f i ∈ V) ∧
      ∀ i j, ∫ x : ℝ, (f i).1 x * (f j).1 x = if i = j then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hfree : Module.Free ℝ V := Module.Free.of_divisionRing ℝ V
  have hfin : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
  have hinj : Function.Injective ((toL2 L).comp V.subtype) :=
    (toL2_injective L).comp Subtype.val_injective
  have hfd : FiniteDimensional ℝ (LinearMap.range ((toL2 L).comp V.subtype)) :=
    Module.Finite.range _
  have hW : Module.finrank ℝ (LinearMap.range ((toL2 L).comp V.subtype)) = n := by
    rw [LinearMap.finrank_range_of_inj hinj]; exact hV
  obtain ⟨w, hwW, hw⟩ := exists_orthonormal_in (LinearMap.range ((toL2 L).comp V.subtype)) hW
  choose v hv using hwW
  refine ⟨fun i => (v i).1, fun i => (v i).2, fun i j => ?_⟩
  rw [← inner_toL2]
  have e1 : toL2 L (v i).1 = w i := hv i
  have e2 : toL2 L (v j).1 = w j := hv j
  rw [e1, e2, hw i j]


theorem supp_Iset {g : ℝ → ℝ} (hs : ∀ y : ℝ, L / 2 < |y| → g y = 0) :
    ∀ y : ℝ, y ∉ Iset L → g y = 0 := by
  intro y hy
  apply hs
  rw [lt_abs]
  simp only [Iset, mem_Icc, not_and_or, not_le] at hy
  rcases hy with h | h
  · right; linarith
  · left; exact h

/-- **A unit test function with small band energy.** Every `n`-dimensional subspace `V` of the test
domain (`n ≥ 1`) contains `f` with `∫ f² = 1` and `band_R f ≤ L R / (π n)`. -/
theorem exists_unit_low_band (hL : 0 ≤ L) {R : ℝ} (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n)
    (V : Submodule ℝ (testDomain L)) (hV : Module.finrank ℝ V = n) :
    ∃ f : testDomain L, f ∈ V ∧ ∫ x : ℝ, f.1 x * f.1 x = 1 ∧
      bandR f.1 R ≤ L * R / (Real.pi * n) := by
  obtain ⟨f, hfV, horth⟩ := exists_orthonormal V hV
  have hcont : ∀ i, Continuous (f i).1 := fun i => (mem_testDomain.1 (f i).2).1.continuous
  have hcs : ∀ i, HasCompactSupport (f i).1 := fun i => (mem_testDomain.1 (f i).2).2.1
  have hsup : ∀ i, ∀ y : ℝ, y ∉ Iset L → (f i).1 y = 0 := fun i =>
    supp_Iset (mem_testDomain.1 (f i).2).2.2
  have hon := orthonormal_gLp (L := L) (fun i => (f i).1) hcont hcs hsup horth
  have hsum := sum_bandEnergy_le hL hR (fun i => gLp L (hcont i) (hcs i)) hon
  have hbd : ∀ i, bandEnergy L R (gLp L (hcont i) (hcs i)) = bandR (f i).1 R := fun i =>
    bandEnergy_gLp (hcont i) (hcs i) (hsup i) R
  simp_rw [hbd] at hsum
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hconst : ∑ _i : Fin n, L * R / (Real.pi * n) = L * R / Real.pi := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le hne (hsum.trans_eq hconst.symm)
  exact ⟨f j, hfV j, by simpa using horth j j, hj⟩


/-- **`hlow`.** The R1 min–max value of `B_N` against `‖·‖²` on the width-`L` test domain satisfies,
for `n ≥ 1`, `R ≥ 0`, every cutoff `N`:

`θ(N) + κ_L + a(R) (1 − L R / (π n)) ≤ mu (BNform N) (‖·‖²) n`. -/
theorem hlow (hL : 0 ≤ L) (N : ℕ) {R : ℝ} (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal ((∑ p ∈ GppShiftPresentation.primesUpTo N, Real.log p) +
        GppShiftPresentation.kappa L +
        GppKinetic.kineticSymbol R * (1 - L * R / (Real.pi * n))) ≤
      mu ℝ (fun g : testDomain L => GppShiftPresentation.BNform N g.1)
        (fun g : testDomain L => autocorr g.1 0) n := by
  unfold mu
  refine le_iInf fun V => ?_
  obtain ⟨f, hfV, hnorm, hband⟩ := exists_unit_low_band hL hR hn V.1 V.2
  have hac : autocorr f.1 0 = 1 := by
    rw [GppRungZeroPositivity.autocorr_zero_eq]
    simpa [sq] using hnorm
  have hf0 : f ≠ 0 := by
    intro h
    rw [h] at hac
    simp [GppRungZeroPositivity.autocorr_zero_eq] at hac
  refine le_trans ?_ (le_iSup (fun g : NZ V.1 =>
    ENNReal.ofReal (GppShiftPresentation.BNform N g.1.1 / autocorr g.1.1 0)) ⟨f, hfV, hf0⟩)
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hf, hc, hs⟩ := mem_testDomain.1 f.2
  have hB := BNform_ge_kinetic hf hc hL hs N hR
  have ha := GppKinetic.kineticSymbol_nonneg hR
  simp only [hac, div_one]
  rw [hac] at hB
  nlinarith [mul_le_mul_of_nonneg_left hband ha]

end GppHlow

#print axioms GppHlow.exists_unit_low_band
#print axioms GppHlow.hlow
