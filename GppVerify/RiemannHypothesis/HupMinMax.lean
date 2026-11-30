import GppVerify.RiemannHypothesis.BumpSubspace

/-!
# `hup`: the upper estimate for the min–max values of `B_{L,N}`

On the width-`L` test domain, the R1 min–max value of `B_N` against `‖·‖² = autocorr · 0` satisfies, for
every `n ≥ 1`,

  `mu(BNform N, ‖·‖², n) ≤ θ(N) + C∞ + 2 sinh(L/2) + L + log(1 + C_φ n / L) + A₀`,

where `C_φ = √(∫ φ′² / ∫ φ²) + 1` is the constant of the base bump `φ`. Proof: the span `V` of the `n`
disjoint bumps of width `L/n` is an `n`-dimensional subspace of the domain (`BumpSubspace`), on which
`‖f′‖² ≤ (C_φ n / L)² ‖f‖²` exactly; `BNform_le` bounds `B_N(f)/‖f‖²` on `V`, and `mu_le_of_subspace` (M4)
bounds the min–max value by the supremum over `V`.

Consequently `mu ≤ log n + E` with `E = θ(N) + C∞ + 2 sinh(L/2) + L + A₀ + log(1 + C_φ/L)`, carrying the
bump constant explicitly.
-/

open MeasureTheory Set GppMinMax GppHlow GppBump GppArithmeticReflection
open scoped ContDiff ENNReal

noncomputable section

namespace GppHup

variable (L : ℝ) (n : ℕ)

/-- The bumps as elements of the test domain. -/
def bumpDom (hL : 0 < L) (hn : 1 ≤ n) (k : Fin n) : testDomain L :=
  ⟨bump L n k, bump_mem L n hL hn k⟩

theorem bumpDom_ne_zero (hL : 0 < L) (hn : 1 ≤ n) (k : Fin n) : bumpDom L n hL hn k ≠ 0 := by
  intro h
  have hz : bump L n k = 0 := congrArg Subtype.val h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the value at the slot centre is `φ 0 = 1`
  have hc : slot L n k (-(L / 2) + ((k : ℝ) + 1 / 2) * L / n) = 0 := by
    unfold slot; field_simp; ring
  have := congrFun hz (-(L / 2) + ((k : ℝ) + 1 / 2) * L / n)
  unfold bump at this
  rw [hc, φ_zero] at this
  simp at this

theorem linearIndependent_bumpDom (hL : 0 < L) (hn : 1 ≤ n) :
    LinearIndependent ℝ (bumpDom L n hL hn) := by
  have hli : LinearIndependent ℝ (fun k => toL2 L (bumpDom L n hL hn k)) := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun k h => ?_) (fun i j hij => ?_)
    · exact bumpDom_ne_zero L n hL hn k ((toL2_injective L) (h.trans (map_zero _).symm))
    · show inner ℝ (toL2 L (bumpDom L n hL hn i)) (toL2 L (bumpDom L n hL hn j)) = 0
      rw [inner_toL2]
      have h0 : ∀ x : ℝ, (bumpDom L n hL hn i).1 x * (bumpDom L n hL hn j).1 x = 0 := fun x =>
        bump_mul_eq_zero L n hL hn hij x
      simp [h0]
  exact LinearIndependent.of_comp (toL2 L) hli


/-- The span of the `n` bumps. -/
def bumpSpan (hL : 0 < L) (hn : 1 ≤ n) : Submodule ℝ (testDomain L) :=
  Submodule.span ℝ (Set.range (bumpDom L n hL hn))

theorem finrank_bumpSpan (hL : 0 < L) (hn : 1 ≤ n) : Module.finrank ℝ (bumpSpan L n hL hn) = n := by
  rw [bumpSpan, finrank_span_eq_card (linearIndependent_bumpDom L n hL hn)]
  simp

theorem mem_bumpSpan {hL : 0 < L} {hn : 1 ≤ n} {f : testDomain L} (hf : f ∈ bumpSpan L n hL hn) :
    ∃ c : Fin n → ℝ, f.1 = combo L n c := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hf
  refine ⟨c, ?_⟩
  rw [← hc]
  funext x
  simp [combo, bumpDom, Finset.sum_apply]

theorem autocorr_pos {f : testDomain L} (hf : f ≠ 0) : 0 < autocorr f.1 0 := by
  rw [GppRungZeroPositivity.autocorr_zero_eq]
  have h0 : toL2 L f ≠ 0 := fun h => hf ((toL2_injective L) (h.trans (map_zero _).symm))
  have h1 := inner_toL2 f f
  have h2 : 0 < inner ℝ (toL2 L f) (toL2 L f) := real_inner_self_pos.2 h0
  have e : ∫ x : ℝ, f.1 x ^ 2 = ∫ x : ℝ, f.1 x * f.1 x := by simp [sq]
  rw [e, ← h1]; exact h2

/-- **`hup`, explicit form.** For `n ≥ 1`, every cutoff `N`:
`mu(BNform N, ‖·‖², n) ≤ θ(N) + C∞ + (2 sinh(L/2) + L) + log(1 + (n/L) C_φ) + A₀`. -/
theorem hup (hL : 0 < L) (hn : 1 ≤ n) (N : ℕ) :
    mu ℝ (fun g : testDomain L => GppShiftPresentation.BNform N g.1)
        (fun g : testDomain L => autocorr g.1 0) n ≤
      ENNReal.ofReal ((∑ p ∈ GppShiftPresentation.primesUpTo N, Real.log p) +
        GppArchimedeanFloor.archimedeanFloor + (2 * Real.sinh (L / 2) + L) +
        Real.log (1 + ((n : ℝ) / L) * Cbump) + GppKineticUpper.A0) := by
  refine (mu_le_of_subspace (𝕜 := ℝ) (bumpSpan L n hL hn) (finrank_bumpSpan L n hL hn)).trans ?_
  refine iSup_le fun f => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨c, hc⟩ := mem_bumpSpan L n f.2.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < ((n : ℝ) / L) * Cbump := mul_pos (div_pos hn' hL) Cbump_pos
  obtain ⟨hf1, hf2, hf3⟩ := mem_testDomain.1 f.1.2
  have hA := autocorr_pos L f.2.2
  have hbd : autocorr (deriv f.1.1) 0 ≤ (((n : ℝ) / L) * Cbump) ^ 2 * autocorr f.1.1 0 := by
    rw [GppRungZeroPositivity.autocorr_zero_eq, GppRungZeroPositivity.autocorr_zero_eq, hc]
    exact combo_deriv_bound L n hL hn c
  have hB := GppBNformUpper.BNform_le hf1 hf2 hL.le hf3 N ht hbd
  rw [div_le_iff₀ hA]
  linarith


/-- The additive constant `E = θ(N) + C∞ + (2 sinh(L/2) + L) + A₀ + log(1 + C_φ / L)`. -/
def Econst (N : ℕ) : ℝ :=
  (∑ p ∈ GppShiftPresentation.primesUpTo N, Real.log p) + GppArchimedeanFloor.archimedeanFloor +
    (2 * Real.sinh (L / 2) + L) + GppKineticUpper.A0 + Real.log (1 + Cbump / L)

/-- **`hup`, logarithmic form.** `mu(BNform N, ‖·‖², n) ≤ log n + E`, the bump constant carried in `E`. -/
theorem hup_log (hL : 0 < L) (hn : 1 ≤ n) (N : ℕ) :
    mu ℝ (fun g : testDomain L => GppShiftPresentation.BNform N g.1)
        (fun g : testDomain L => autocorr g.1 0) n ≤
      ENNReal.ofReal (Real.log n + Econst L N) := by
  refine (hup L n hL hn N).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCb := Cbump_pos
  have hx : 0 < 1 + Cbump / L := by positivity
  have hle : 1 + ((n : ℝ) / L) * Cbump ≤ n * (1 + Cbump / L) := by
    have e : (n : ℝ) * (1 + Cbump / L) = n + (n / L) * Cbump := by ring
    rw [e]; linarith
  have hlog : Real.log (1 + ((n : ℝ) / L) * Cbump) ≤ Real.log n + Real.log (1 + Cbump / L) := by
    rw [← Real.log_mul hn'.ne' hx.ne']
    exact Real.log_le_log (by positivity) hle
  unfold Econst
  linarith

end GppHup

#print axioms GppHup.hup
#print axioms GppHup.hup_log
