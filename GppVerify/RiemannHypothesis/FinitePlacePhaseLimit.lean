import GppVerify.RiemannHypothesis.FinitePlacePhaseTransport
import GppVerify.RiemannHypothesis.LatticeEdgePrimePairing
import GppVerify.RiemannHypothesis.EdgeLineFold
import GppVerify.RiemannHypothesis.WeilSupportLadder
import GppVerify.RHSpectralMultiplicity

/-!
# The finite-place phase symbol in the limit `Y → ∞`: three topologies

For `Y : ℕ`, `UY Y τ` is the layer-1 finite-place phase symbol `uS` over the
primes `p ≤ Y`, and `edgePhase τ = ζ(1 − iτ) / ζ(1 + iτ)` for `τ ≠ 0`, with
the extension `edgePhase 0 = −1`. The limit `Y → ∞` is stated in three
topologies, with the label of each statement carried in its form:

* **3A, pairing limit, unconditional and eventually exact**
  (`delay_pairing_eventually_eq_neg_primeSide`): for a test function `g`, the
  delay pairing `(1/2π) ∫ hline g τ * D_{p≤Y} τ dτ` is eventually constant in
  `Y`, equal to `−primeSide (foldMap g)`, minus sign and factor `1`, matching
  the prime term of `pairComp_tendsto`. This is the limit of the delay
  pairing; the pairing is eventually exact because every prime power past the
  support of `g` contributes `0`. No compensator is added on the `UY` side:
  the pole compensator belongs to the `σ`-Abel side, where its pairing is
  already inside `pairComp_tendsto`.
* **3B, pointwise / strong limit, named hypothesis with proved conditional
  implication** (`integral_norm_sq_tendsto_zero_of_HAe`): `HAe` is a.e.
  convergence `UY Y τ → edgePhase τ`, stated directly as a hypothesis. Under
  `HAe`, `∫ ‖UY Y τ − edgePhase τ‖² ‖f τ‖² dτ → 0` for `f` with `‖f‖²`
  integrable, by dominated convergence with dominator `4‖f‖²`.
* **3C, operator-norm limit, exact value**
  (`iSup_norm_UY_sub_edgePhase`): `sup_τ ‖UY Y τ − edgePhase τ‖ = 2` for
  every `Y`, from unimodularity of both symbols, `UY Y 0 = 1`, continuity of
  `UY Y` at `0`, and `edgePhase τ → −1` as `τ → 0` through nonzero values
  (`tendsto_edgePhase_nhdsWithin_zero`, from the ζ pole limit
  `riemannZeta_residue_one`, isolated in `tendsto_mul_riemannZeta_edge`).

`edgePhase` is unimodular at every `τ` (`norm_edgePhase`); for `τ ≠ 0` the
denominator `ζ(1 + iτ)` is nonzero by `riemannZeta_ne_zero_of_one_le_re`.
-/

open Complex MeasureTheory Filter Topology GppMeyerSpectralWeil GppArchimedeanId
  GppLatticeEdge GppFinitePlacePhase

namespace GppFinitePlaceLimit

/-- The primes `p ≤ Y`, as a finset. -/
noncomputable def primesUpTo (Y : ℕ) : Finset ℕ :=
  (Finset.range (Y + 1)).filter Nat.Prime

lemma mem_primesUpTo {Y p : ℕ} : p ∈ primesUpTo Y ↔ p ≤ Y ∧ p.Prime := by
  simp [primesUpTo]

lemma prime_of_mem_primesUpTo {Y p : ℕ} (hp : p ∈ primesUpTo Y) : p.Prime :=
  (mem_primesUpTo.mp hp).2

lemma two_le_of_mem_primesUpTo {Y p : ℕ} (hp : p ∈ primesUpTo Y) : 2 ≤ p :=
  (prime_of_mem_primesUpTo hp).two_le

/-- The finite-place phase symbol over the primes `p ≤ Y`. -/
noncomputable def UY (Y : ℕ) (τ : ℝ) : ℂ :=
  uS (primesUpTo Y) τ

/-- The edge phase `ζ(1 − iτ) / ζ(1 + iτ)` for `τ ≠ 0`, extended by
`edgePhase 0 = −1`. -/
noncomputable def edgePhase (τ : ℝ) : ℂ :=
  if τ = 0 then -1 else riemannZeta (1 - τ * Complex.I) / riemannZeta (1 + τ * Complex.I)

lemma edgePhase_of_ne {τ : ℝ} (hτ : τ ≠ 0) :
    edgePhase τ = riemannZeta (1 - τ * Complex.I) / riemannZeta (1 + τ * Complex.I) :=
  by simp [edgePhase, hτ]

lemma edgePhase_zero : edgePhase 0 = -1 := by simp [edgePhase]

/-- The a.e. convergence hypothesis for the pointwise / strong limit:
`UY Y τ → edgePhase τ` for a.e. `τ`. -/
def HAe : Prop :=
  ∀ᵐ τ : ℝ ∂volume, Tendsto (fun Y : ℕ => UY Y τ) atTop (𝓝 (edgePhase τ))

theorem norm_UY (Y : ℕ) (τ : ℝ) : ‖UY Y τ‖ = 1 :=
  norm_uS (fun _p hp => two_le_of_mem_primesUpTo hp) τ

lemma continuous_placeFactor {p : ℕ} (hp : 2 ≤ p) : Continuous (placeFactor p) := by
  unfold placeFactor
  refine Continuous.div ?_ ?_ (fun τ => one_sub_exp_sub_ne_zero hp τ)
  · exact continuous_const.sub
      (Complex.continuous_exp.comp (by fun_prop))
  · exact continuous_const.sub
      (Complex.continuous_exp.comp (by fun_prop))

theorem continuous_UY (Y : ℕ) : Continuous (UY Y) := by
  unfold UY uS
  exact continuous_finsetProd _ (fun p hp =>
    continuous_placeFactor (two_le_of_mem_primesUpTo hp))

lemma placeFactor_zero {p : ℕ} (hp : 2 ≤ p) : placeFactor p 0 = 1 := by
  have h := one_sub_exp_sub_ne_zero hp (0 : ℝ)
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at h
  unfold placeFactor
  simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero]
  exact div_self h

theorem UY_zero (Y : ℕ) : UY Y 0 = 1 := by
  unfold UY uS
  exact Finset.prod_eq_one (fun p hp => placeFactor_zero (two_le_of_mem_primesUpTo hp))

/-- The edge phase is unimodular at every height. For `τ ≠ 0` the numerator
is the conjugate of the denominator, and the denominator is nonzero by
`riemannZeta_ne_zero_of_one_le_re` at `Re (1 + iτ) = 1`. -/
theorem norm_edgePhase (τ : ℝ) : ‖edgePhase τ‖ = 1 := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [edgePhase_zero]
  · rw [edgePhase_of_ne hτ, norm_div]
    have hconj : riemannZeta (1 - τ * Complex.I) =
        starRingEnd ℂ (riemannZeta (1 + τ * Complex.I)) := by
      rw [← GppRH.riemannZeta_conj]
      congr 1
      simp [Complex.ext_iff]
    have hne : riemannZeta (1 + τ * Complex.I) ≠ 0 := by
      apply riemannZeta_ne_zero_of_one_le_re
      simp
    rw [hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne)]

lemma measurable_edgePhase : Measurable edgePhase := by
  refine measurable_of_continuousOn_compl_singleton 0 (fun τ hτ => ?_)
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hτ
  have hev : edgePhase =ᶠ[𝓝 τ]
      fun τ : ℝ => riemannZeta (1 - τ * Complex.I) / riemannZeta (1 + τ * Complex.I) := by
    filter_upwards [eventually_ne_nhds hτ] with τ' hτ'
    exact edgePhase_of_ne hτ'
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.congr ?_ hev.symm
  have hne_sub : (1 : ℂ) - τ * Complex.I ≠ 1 := by
    intro h
    apply hτ
    have him := congrArg Complex.im h
    simp at him
    exact him
  have hne_add : (1 : ℂ) + τ * Complex.I ≠ 1 := by
    intro h
    apply hτ
    have him := congrArg Complex.im h
    simpa using him
  refine ContinuousAt.div ?_ ?_ ?_
  · exact ContinuousAt.comp (x := τ)
      (differentiableAt_riemannZeta hne_sub).continuousAt (by fun_prop)
  · exact ContinuousAt.comp (x := τ)
      (differentiableAt_riemannZeta hne_add).continuousAt (by fun_prop)
  · apply riemannZeta_ne_zero_of_one_le_re
    simp

/-- The ζ pole limit along an edge line: `(cτ) ζ(1 + cτ) → 1` as `τ → 0`
through nonzero values, for `c ≠ 0`. This is `riemannZeta_residue_one`
composed with `τ ↦ 1 + cτ`. -/
lemma tendsto_mul_riemannZeta_edge {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun τ : ℝ => (c * τ) * riemannZeta (1 + c * τ)) (𝓝[≠] 0) (𝓝 1) := by
  have hmap : Tendsto (fun τ : ℝ => 1 + c * τ) (𝓝[≠] 0) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous fun τ : ℝ => 1 + c * (τ : ℂ) := by fun_prop
      have hlim : Tendsto (fun τ : ℝ => 1 + c * (τ : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
        have h := (hcont.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
        simpa only [ContinuousWithinAt, Complex.ofReal_zero, mul_zero, add_zero] using h
      exact hlim
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hτ ⊢
      intro h
      apply hτ
      have h2 : c * (τ : ℂ) = 0 := by
        have := congrArg (fun z : ℂ => z - 1) h
        simpa using this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hc
      · exact_mod_cast h3
  have hcomp := riemannZeta_residue_one.comp hmap
  refine hcomp.congr (fun τ => ?_)
  simp only [Function.comp_apply]
  ring

/-- The edge phase tends to `−1` at `0` through nonzero values:
`ζ(1 − iτ) / ζ(1 + iτ) = − ((−iτ) ζ(1 − iτ)) / ((iτ) ζ(1 + iτ))`, and both
factors in the ratio tend to `1` by the ζ pole limit. -/
theorem tendsto_edgePhase_nhdsWithin_zero :
    Tendsto edgePhase (𝓝[≠] 0) (𝓝 (-1)) := by
  have hplus := tendsto_mul_riemannZeta_edge (c := Complex.I) Complex.I_ne_zero
  have hminus := tendsto_mul_riemannZeta_edge (c := -Complex.I) (by simp)
  have hratio : Tendsto
      (fun τ : ℝ => -(((-Complex.I * τ) * riemannZeta (1 + -Complex.I * τ)) /
        ((Complex.I * τ) * riemannZeta (1 + Complex.I * τ)))) (𝓝[≠] 0) (𝓝 (-1)) := by
    have h := (hminus.div hplus one_ne_zero).neg
    simpa using h
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hτ
  rw [edgePhase_of_ne hτ]
  have hζ : riemannZeta (1 + τ * Complex.I) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    simp
  have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  field_simp
  ring_nf

/-! ## 3A: the pairing limit -/

/-- The `n`-th edge prime term `Λ(n)/n · (g (log n) + g (−log n))`, written
with the tree weight `aN 0 n = Λ(n) n⁻¹`. -/
noncomputable def edgePrimeTerm (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  aN 0 n * (g (Real.log n) + g (-Real.log n))

lemma edgePrimeTerm_eq_zero_of_not_primePow {g : ℝ → ℝ} {n : ℕ}
    (hn : ¬IsPrimePow n) : edgePrimeTerm g n = 0 := by
  have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn
  simp [edgePrimeTerm, aN, hΛ]

lemma exists_edgePrimeTerm_eq_zero {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 < n → edgePrimeTerm g n = 0 := by
  obtain ⟨N1, hN1⟩ := prime_sum_finite hg (sg := 1) (by simp)
  obtain ⟨N2, hN2⟩ := prime_sum_finite hg (sg := -1) (by simp)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 0 n (lt_of_le_of_lt (le_max_left N1 N2) hn)
  have h2 := hN2 0 n (lt_of_le_of_lt (le_max_right N1 N2) hn)
  simp only [one_mul, neg_mul, one_mul] at h1 h2
  unfold edgePrimeTerm
  rw [mul_add, h1, h2, add_zero]

/-- The prime side of the folded test function is the edge prime sum, for
every `g`: termwise, `fold (±log n) = n^{-1/2}` turns the line weight
`Λ(n)/√n` on `foldMap g` into the edge weight `Λ(n)/n` on `g`. -/
theorem primeSide_foldMap_eq_edgePrimeTerm (g : ℝ → ℝ) :
    GppWeilLadder.primeSide (GppEdgeLineFold.foldMap g) =
      ∑' n : ℕ, edgePrimeTerm g n := by
  unfold GppWeilLadder.primeSide
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [edgePrimeTerm, aN]
  · have hfold : GppEdgeLineFold.fold (Real.log n) = (Real.sqrt n)⁻¹ := by
      rw [GppEdgeLineFold.fold_log hn, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
    have hfoldneg : GppEdgeLineFold.fold (-Real.log n) = (Real.sqrt n)⁻¹ := by
      rw [GppEdgeLineFold.fold_neg, hfold]
    have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := by
      positivity
    have haN : aN 0 n = ArithmeticFunction.vonMangoldt n * (n : ℝ)⁻¹ := by
      simp [aN, Real.rpow_neg_one]
    simp only [GppEdgeLineFold.foldMap, hfold, hfoldneg, edgePrimeTerm, haN]
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    ring

/-- The layer-1 seam term at `(p, k)` is the edge prime term at `p^(k+1)`:
`Λ(p^(k+1)) = log p` and `log (p^(k+1)) = (k+1) log p`. -/
lemma seamTerm_eq_edgePrimeTerm {g : ℝ → ℝ} {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
        (g (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
          g (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))) =
      edgePrimeTerm g (p ^ (k + 1)) := by
  have hΛ : ArithmeticFunction.vonMangoldt (p ^ (k + 1)) = Real.log (p : ℝ) := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hlog : Real.log ((p ^ (k + 1) : ℕ) : ℝ) =
      ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  unfold edgePrimeTerm aN
  rw [hΛ, hlog]
  push_cast
  simp only [add_zero, Real.rpow_neg_one]

lemma summable_edgePrimeTerm {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    Summable (edgePrimeTerm g) := by
  obtain ⟨N0, hN0⟩ := exists_edgePrimeTerm_eq_zero hg
  refine summable_of_ne_finset_zero (s := Finset.range (N0 + 1)) (fun n hn => ?_)
  exact hN0 n (by simpa [Finset.mem_range, not_lt] using hn)

/-- The edge prime sum grouped by prime powers: the sum over `n` is the
iterated sum over primes `p` and exponents `k` of the term at `p^(k+1)`,
through `Nat.Primes.prodNatEquiv`. -/
theorem tsum_edgePrimeTerm_eq_iterated {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    (∑' n : ℕ, edgePrimeTerm g n) =
      ∑' p : Nat.Primes, ∑' k : ℕ, edgePrimeTerm g ((p : ℕ) ^ (k + 1)) := by
  have hsupp : Function.support (edgePrimeTerm g) ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    by_contra hcon
    exact hn (edgePrimeTerm_eq_zero_of_not_primePow hcon)
  have hsumm_sub : Summable (fun n : {n : ℕ // IsPrimePow n} => edgePrimeTerm g n.val) :=
    (summable_edgePrimeTerm hg).comp_injective Subtype.coe_injective
  have hsumm_pair : Summable
      (fun pk : Nat.Primes × ℕ => edgePrimeTerm g ((pk.1 : ℕ) ^ (pk.2 + 1))) := by
    have h := (Equiv.summable_iff Nat.Primes.prodNatEquiv).mpr hsumm_sub
    refine h.congr fun ⟨p, k⟩ => ?_
    simp only [Function.comp_apply, Nat.Primes.coe_prodNatEquiv_apply]
  calc (∑' n : ℕ, edgePrimeTerm g n)
      = ∑' n : {n : ℕ // IsPrimePow n}, edgePrimeTerm g n.val :=
        (tsum_subtype_eq_of_support_subset hsupp).symm
    _ = ∑' pk : Nat.Primes × ℕ, edgePrimeTerm g ((pk.1 : ℕ) ^ (pk.2 + 1)) := by
        rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv
          (fun n : {n : ℕ // IsPrimePow n} => edgePrimeTerm g n.val)]
        refine tsum_congr fun ⟨p, k⟩ => ?_
        simp only [Nat.Primes.coe_prodNatEquiv_apply]
    _ = ∑' p : Nat.Primes, ∑' k : ℕ, edgePrimeTerm g ((p : ℕ) ^ (k + 1)) := by
        refine hsumm_pair.tsum_prod' (fun p => ?_)
        obtain ⟨N0, hN0⟩ := exists_edgePrimeTerm_eq_zero hg
        refine summable_of_ne_finset_zero (s := Finset.range (N0 + 1)) (fun k hk => ?_)
        refine hN0 _ ?_
        have hk' : N0 < k := by simpa [Finset.mem_range, not_lt] using hk
        calc N0 < k + 1 := by omega
          _ < 2 ^ (k + 1) := Nat.lt_two_pow_self
          _ ≤ (p : ℕ) ^ (k + 1) :=
              Nat.pow_le_pow_left p.property.two_le _

/-- For `Y` past the support bound, the finite seam sum over `p ≤ Y` is the
full edge prime sum: primes `p > Y` contribute `0` at every exponent. -/
theorem seam_sum_eq_tsum_edgePrimeTerm {g : ℝ → ℝ} (hg : HasCompactSupport g)
    {Y : ℕ} (hY : ∀ n : ℕ, Y < n → edgePrimeTerm g n = 0) :
    (∑ p ∈ primesUpTo Y, ∑' k : ℕ,
        Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          (g (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
            g (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))))) =
      ∑' n : ℕ, edgePrimeTerm g n := by
  set N0 := Y with hN0def
  have hN0 : ∀ n : ℕ, N0 < n → edgePrimeTerm g n = 0 := hY
  rw [tsum_edgePrimeTerm_eq_iterated hg]
  have hterm : ∀ p ∈ primesUpTo N0, (∑' k : ℕ,
        Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          (g (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
            g (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))))) =
      ∑' k : ℕ, edgePrimeTerm g (p ^ (k + 1)) :=
    fun p hp => tsum_congr fun k =>
      seamTerm_eq_edgePrimeTerm (prime_of_mem_primesUpTo hp) k
  rw [Finset.sum_congr rfl hterm]
  -- the finite sum over `p ≤ N0` is the tsum over all primes
  classical
  set s : Finset Nat.Primes :=
    (primesUpTo N0).attach.image
      (fun p : {x : ℕ // x ∈ primesUpTo N0} =>
        (⟨p.val, prime_of_mem_primesUpTo p.property⟩ : Nat.Primes)) with hs
  have hsum_s : ∑ p ∈ s, ∑' k : ℕ, edgePrimeTerm g ((p : ℕ) ^ (k + 1)) =
      ∑ p ∈ primesUpTo N0, ∑' k : ℕ, edgePrimeTerm g (p ^ (k + 1)) := by
    rw [hs]
    refine (Finset.sum_image (s := (primesUpTo N0).attach)
      (g := fun p : {x : ℕ // x ∈ primesUpTo N0} =>
        (⟨p.val, prime_of_mem_primesUpTo p.property⟩ : Nat.Primes))
      (f := fun p : Nat.Primes => ∑' k : ℕ, edgePrimeTerm g ((p : ℕ) ^ (k + 1)))
      (fun a _ b _ hab => Subtype.ext (congrArg (fun q : Nat.Primes => (q : ℕ)) hab))).trans ?_
    exact Finset.sum_attach (primesUpTo N0)
      (fun p : ℕ => ∑' k : ℕ, edgePrimeTerm g (p ^ (k + 1)))
  rw [← hsum_s]
  refine (tsum_eq_sum (fun p hp => ?_)).symm
  -- `p ∉ s` gives `N0 < p`, so every term at `p^(k+1)` vanishes
  have hpgt : N0 < (p : ℕ) := by
    by_contra hle
    push Not at hle
    apply hp
    rw [hs]
    refine Finset.mem_image.mpr
      ⟨⟨(p : ℕ), mem_primesUpTo.mpr ⟨hle, p.property⟩⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl
  refine (tsum_congr fun k => ?_).trans tsum_zero
  refine hN0 _ ?_
  calc N0 < (p : ℕ) := hpgt
    _ ≤ (p : ℕ) ^ (k + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero k) _

/-- **3A.** The delay pairing is eventually constant in `Y`, equal to
`−primeSide (foldMap g)`: for `Y` past the support bound of `g`,
`(1/2π) ∫ hline g τ * D_{p≤Y} τ dτ = −primeSide (foldMap g)`. -/
theorem delay_pairing_eventually_eq_neg_primeSide {g : ℝ → ℝ}
    (hg : IsTestFunction g) :
    ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ τ : ℝ, hline g τ * (D_S (primesUpTo Y) τ : ℂ) =
        -((GppWeilLadder.primeSide (GppEdgeLineFold.foldMap g) : ℝ) : ℂ) := by
  obtain ⟨N0, hN0⟩ := exists_edgePrimeTerm_eq_zero hg.2
  refine ⟨N0, fun Y hY => ?_⟩
  have hseam : (∑ p ∈ primesUpTo Y, ∑' k : ℕ,
        Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          (g (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
            g (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))))) =
      GppWeilLadder.primeSide (GppEdgeLineFold.foldMap g) := by
    rw [primeSide_foldMap_eq_edgePrimeTerm]
    -- primes in `(N0, Y]` contribute `0`; reduce to the bound `N0`
    have hsub : primesUpTo N0 ⊆ primesUpTo Y := by
      intro p hp
      rw [mem_primesUpTo] at hp ⊢
      exact ⟨le_trans hp.1 hY, hp.2⟩
    rw [← seam_sum_eq_tsum_edgePrimeTerm hg.2 hN0]
    refine (Finset.sum_subset hsub (fun p hpY hpN0 => ?_)).symm
    have hpprime : p.Prime := prime_of_mem_primesUpTo hpY
    have hpgt : N0 < p := by
      by_contra hle
      push Not at hle
      exact hpN0 (mem_primesUpTo.mpr ⟨hle, hpprime⟩)
    refine (tsum_congr fun k => ?_).trans tsum_zero
    rw [seamTerm_eq_edgePrimeTerm hpprime k]
    refine hN0 _ ?_
    calc N0 < p := hpgt
      _ ≤ p ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) _
  rw [integral_hline_mul_delay (fun p hp => two_le_of_mem_primesUpTo hp) hg, hseam]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast
  field_simp

/-! ## 3B: the conditional strong limit -/

/-- **3B.** Under the a.e. convergence hypothesis `HAe`, the weighted
`L²` distance from `UY Y` to `edgePhase` tends to `0`, by dominated
convergence with dominator `4‖f‖²`. -/
theorem integral_norm_sq_tendsto_zero_of_HAe (hHAe : HAe)
    {f : ℝ → ℂ} (hf : Integrable fun τ : ℝ => ‖f τ‖ ^ 2) :
    Tendsto (fun Y : ℕ => ∫ τ : ℝ, ‖UY Y τ - edgePhase τ‖ ^ 2 * ‖f τ‖ ^ 2)
      atTop (𝓝 0) := by
  have hbound : ∀ τ : ℝ, ∀ Y : ℕ, ‖UY Y τ - edgePhase τ‖ ≤ 2 := by
    intro τ Y
    calc ‖UY Y τ - edgePhase τ‖ ≤ ‖UY Y τ‖ + ‖edgePhase τ‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_UY, norm_edgePhase]; norm_num
  have hDCT := tendsto_integral_of_dominated_convergence
    (bound := fun τ : ℝ => 4 * ‖f τ‖ ^ 2)
    (F := fun Y : ℕ => fun τ : ℝ => ‖UY Y τ - edgePhase τ‖ ^ 2 * ‖f τ‖ ^ 2)
    (f := fun _ : ℝ => (0 : ℝ))
    (fun Y => (((continuous_UY Y).measurable.sub
      measurable_edgePhase).norm.pow_const 2).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (hf.const_mul 4)
    (fun Y => ae_of_all _ fun τ => by
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h := hbound τ Y
      nlinarith [norm_nonneg (UY Y τ - edgePhase τ)])
    (by
      filter_upwards [hHAe] with τ hτ
      have h1 : Tendsto (fun Y : ℕ => ‖UY Y τ - edgePhase τ‖) atTop (𝓝 0) := by
        have h2 := (hτ.sub (tendsto_const_nhds (x := edgePhase τ))).norm
        simpa using h2
      have h3 := (h1.pow 2).mul_const (‖f τ‖ ^ 2)
      simpa using h3)
  simpa using hDCT

/-! ## 3C: the operator-norm value -/

/-- **3C.** `sup_τ ‖UY Y τ − edgePhase τ‖ = 2` for every `Y`: at most `2` by
unimodularity of both symbols, and at least `2 − ε` for every `ε > 0` from
heights `τ` near `0`, where `UY Y τ` is near `UY Y 0 = 1` and `edgePhase τ`
is near `−1`. -/
theorem iSup_norm_UY_sub_edgePhase (Y : ℕ) :
    iSup (fun τ : ℝ => ‖UY Y τ - edgePhase τ‖) = 2 := by
  have hle : ∀ τ : ℝ, ‖UY Y τ - edgePhase τ‖ ≤ 2 := by
    intro τ
    calc ‖UY Y τ - edgePhase τ‖ ≤ ‖UY Y τ‖ + ‖edgePhase τ‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_UY, norm_edgePhase]; norm_num
  refine le_antisymm (ciSup_le hle) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hU : Tendsto (UY Y) (𝓝[≠] 0) (𝓝 1) := by
    have h := ((continuous_UY Y).continuousAt (x := (0 : ℝ))).continuousWithinAt
      (s := ({0} : Set ℝ)ᶜ)
    rwa [ContinuousWithinAt, UY_zero] at h
  have hevU : ∀ᶠ τ : ℝ in 𝓝[≠] 0, dist (UY Y τ) 1 < ε / 2 :=
    hU.eventually (Metric.ball_mem_nhds 1 (by positivity))
  have heve : ∀ᶠ τ : ℝ in 𝓝[≠] 0, dist (edgePhase τ) (-1) < ε / 2 :=
    tendsto_edgePhase_nhdsWithin_zero.eventually
      (Metric.ball_mem_nhds (-1) (by positivity))
  obtain ⟨τ, hτU, hτe⟩ := (hevU.and heve).exists
  have htri : dist (1 : ℂ) (-1) ≤
      dist (1 : ℂ) (UY Y τ) + dist (UY Y τ) (edgePhase τ) + dist (edgePhase τ) (-1) :=
    le_trans (dist_triangle 1 (UY Y τ) (-1))
      (by linarith [dist_triangle (UY Y τ) (edgePhase τ) (-1)])
  have hdist1 : dist (1 : ℂ) (-1) = 2 := by
    rw [dist_eq_norm]
    norm_num
  have hbdd : BddAbove (Set.range fun τ : ℝ => ‖UY Y τ - edgePhase τ‖) :=
    ⟨2, by rintro _ ⟨τ', rfl⟩; exact hle τ'⟩
  have hle_iSup : ‖UY Y τ - edgePhase τ‖ ≤
      iSup (fun τ : ℝ => ‖UY Y τ - edgePhase τ‖) :=
    le_ciSup hbdd τ
  rw [dist_comm (1 : ℂ) (UY Y τ), dist_eq_norm (UY Y τ) (edgePhase τ),
    hdist1] at htri
  linarith

end GppFinitePlaceLimit

#print axioms GppFinitePlaceLimit.delay_pairing_eventually_eq_neg_primeSide
#print axioms GppFinitePlaceLimit.integral_norm_sq_tendsto_zero_of_HAe
#print axioms GppFinitePlaceLimit.iSup_norm_UY_sub_edgePhase
#print axioms GppFinitePlaceLimit.norm_edgePhase
#print axioms GppFinitePlaceLimit.tendsto_edgePhase_nhdsWithin_zero
