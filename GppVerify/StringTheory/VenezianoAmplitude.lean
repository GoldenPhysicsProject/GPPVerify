import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

/-!
# The Veneziano amplitude: Beta representation, poles, residues (Touchstone T3)

Exact layer, `α' = 1` normalization (general `α'` is
`veneziano (α' * s) (α' * t)`):

  `A(s,t) = Γ(-s) Γ(-t) / Γ(-s-t)`.

What is proved here, at exact scope:

* **Beta representation / convergence domain.** For `Re s < 0`, `Re t < 0`,
  `A(s,t) = B(-s,-t) = ∫₀¹ x^{-s-1} (1-x)^{-t-1} dx`, and the Beta kernel
  is interval-integrable on `[0,1]` exactly on that domain
  (`betaIntegral_convergent`).
* **Regularity away from the pole loci (sufficient condition).** As a
  function of `s`, `A(·,t)` is differentiable at every `s` with
  `-s ∉ {0,-1,-2,…}` (i.e. `s ∉ ℕ`, the `s`-channel pole locations) and
  `-s-t ∉ {0,-1,-2,…}`.  These two displayed hypotheses are the sufficient
  condition proved here; at `-s-t ∈ {0,-1,…}` the reciprocal Gamma factor
  vanishes.
* **Residues are polynomials of degree `n`.** At `s = n ∈ ℕ`, under the
  named hypotheses `t + (k+1) ≠ 0` for `k < n` and `-n-t ∉ {0,-1,…}`,
  `(s-n) A(s,t) → -(1/n!) ∏_{k<n} (t+k+1)` as `s → n`, `s ≠ n`.  The
  residue is `residuePoly n` evaluated at `t`, a polynomial of
  `natDegree` exactly `n`.

The proved layer is the Beta representation, the differentiability
statement under its displayed hypotheses, the `s ↔ t` symmetry, and the
residue polynomials with their limit formula.
-/

namespace GppVeneziano

open Complex Filter Finset Polynomial
open scoped Topology

/-- Veneziano amplitude at `α' = 1`: `A(s,t) = Γ(-s) Γ(-t) / Γ(-s-t)`. -/
noncomputable def veneziano (s t : ℂ) : ℂ :=
  Gamma (-s) * Gamma (-t) / Gamma (-s - t)

/-- Crossing symmetry `s ↔ t` is manifest. -/
theorem veneziano_symm (s t : ℂ) : veneziano s t = veneziano t s := by
  unfold veneziano
  rw [mul_comm (Gamma (-s)) (Gamma (-t)), show -t - s = -s - t by ring]

/-- **Beta representation on the convergence domain** `Re s < 0`, `Re t < 0`:
    `A(s,t) = B(-s,-t)`. -/
theorem veneziano_eq_betaIntegral {s t : ℂ} (hs : s.re < 0) (ht : t.re < 0) :
    veneziano s t = betaIntegral (-s) (-t) := by
  have hs' : 0 < (-s).re := by simpa using hs
  have ht' : 0 < (-t).re := by simpa using ht
  have hst : 0 < (-s - t).re := by
    simp only [Complex.sub_re, Complex.neg_re]
    linarith
  have h := Gamma_mul_Gamma_eq_betaIntegral hs' ht'
  rw [show -s + -t = -s - t by ring] at h
  unfold veneziano
  rw [h]
  exact mul_div_cancel_left₀ _ (Gamma_ne_zero_of_re_pos hst)

/-- **Convergence of the Beta kernel** on `[0,1]` for `Re s < 0`, `Re t < 0`:
    the integrand `x^{-s-1} (1-x)^{-t-1}` is interval-integrable. -/
theorem beta_kernel_intervalIntegrable {s t : ℂ} (hs : s.re < 0) (ht : t.re < 0) :
    IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ (-s - 1) * (1 - (x : ℂ)) ^ (-t - 1))
      MeasureTheory.volume 0 1 :=
  betaIntegral_convergent (by simpa using hs) (by simpa using ht)

/-- **Regularity away from the pole loci (sufficient condition).**
    `A(·,t)` is differentiable at `s` provided `-s ∉ {0,-1,-2,…}`
    (away from the `s`-channel poles `s ∈ ℕ`) and `-s-t ∉ {0,-1,-2,…}`. -/
theorem differentiableAt_veneziano_left {s t : ℂ}
    (hs : ∀ m : ℕ, -s ≠ -m) (hst : ∀ m : ℕ, -s - t ≠ -m) :
    DifferentiableAt ℂ (fun s => veneziano s t) s := by
  have hnum : DifferentiableAt ℂ (fun s => Gamma (-s) * Gamma (-t)) s :=
    ((differentiableAt_Gamma _ hs).comp s differentiableAt_id.neg).mul
      (differentiableAt_const _)
  have hden : DifferentiableAt ℂ (fun s => Gamma (-s - t)) s :=
    (differentiableAt_Gamma _ hst).comp s
      (differentiableAt_id.neg.sub_const t)
  exact hnum.div hden (Gamma_ne_zero hst)

/-- Gamma shift by `n+1`: `Γ(z+n+1) = (∏_{k≤n} (z+k)) Γ(z)`,
    under the named nonvanishing hypotheses `z + k ≠ 0` for `k ≤ n`. -/
theorem gamma_shift_prod (n : ℕ) (z : ℂ)
    (hz : ∀ k : ℕ, k ≤ n → z + k ≠ 0) :
    Gamma (z + n + 1) = (∏ k ∈ range (n + 1), (z + k)) * Gamma z := by
  induction n with
  | zero =>
    simpa using Gamma_add_one z (by simpa using hz 0 le_rfl)
  | succ n ih =>
    have ih' := ih (fun k hk => hz k (Nat.le_succ_of_le hk))
    have hstep : Gamma (z + ((n + 1 : ℕ) : ℂ) + 1)
        = (z + n + 1) * Gamma (z + n + 1) := by
      have harg : z + (n : ℂ) + 1 ≠ 0 := by
        have h := hz (n + 1) le_rfl
        push_cast at h
        convert h using 1
        ring
      have h := Gamma_add_one (z + n + 1) harg
      convert h using 2
      push_cast
      ring
    rw [hstep, ih']
    conv_rhs => rw [prod_range_succ]
    push_cast
    ring

/-- Gamma ratio as a finite product:
    `Γ(-t) = (∏_{k<n} -(t+k+1)) Γ(-t-n)`, under `t + (k+1) ≠ 0` for `k < n`.
    This is the polynomial-in-`t` factor of the `s = n` residue. -/
theorem gamma_ratio_prod (n : ℕ) (t : ℂ)
    (ht : ∀ k : ℕ, k < n → t + ((k : ℂ) + 1) ≠ 0) :
    Gamma (-t) = (∏ k ∈ range n, (-(t + ((k : ℂ) + 1)))) * Gamma (-t - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk => ht k (Nat.lt_succ_of_lt hk))
    have hw : -t - n - 1 ≠ 0 := by
      have h := ht n (Nat.lt_succ_self n)
      intro hcon
      apply h
      linear_combination -hcon
    have hstep : Gamma (-t - n) = (-(t + ((n : ℂ) + 1))) * Gamma (-t - (n + 1 : ℕ)) := by
      have h := Gamma_add_one (-t - n - 1) hw
      convert h using 2 <;> push_cast <;> ring
    rw [ih', hstep, prod_range_succ]
    push_cast
    ring

/-- The residue polynomial at `s = n`:
    `-(1/n!) ∏_{k<n} (X + (k+1))`. -/
noncomputable def residuePoly (n : ℕ) : Polynomial ℂ :=
  C (-(1 / (n.factorial : ℂ))) * ∏ k ∈ range n, (X + C ((k : ℂ) + 1))

/-- The residue polynomial has degree exactly `n`. -/
theorem residuePoly_natDegree (n : ℕ) : (residuePoly n).natDegree = n := by
  unfold residuePoly
  rw [natDegree_C_mul (by simp [Nat.factorial_ne_zero]),
    natDegree_prod_of_monic (range n) (fun k => X + C ((k : ℂ) + 1))
      (fun k _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

/-- Evaluation of the residue polynomial. -/
theorem residuePoly_eval (n : ℕ) (t : ℂ) :
    (residuePoly n).eval t
      = -(1 / (n.factorial : ℂ)) * ∏ k ∈ range n, (t + ((k : ℂ) + 1)) := by
  simp [residuePoly, eval_prod]

/-- `∏_{k<n} (n-k) = n!` in `ℂ`. -/
theorem prod_nat_sub_eq_factorial (n : ℕ) :
    (∏ k ∈ range n, ((n : ℂ) - k)) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ']
    simp only [Nat.cast_zero, sub_zero]
    have hshift : (∏ k ∈ range n, (((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)))
        = ∏ k ∈ range n, ((n : ℂ) - k) := by
      apply prod_congr rfl
      intro k _
      push_cast
      ring
    rw [hshift, ih]
    push_cast [Nat.factorial_succ]
    ring

/-- `∏_{k<n} (k-n) = (-1)^n n!` in `ℂ`. -/
theorem prod_sub_nat_eq (n : ℕ) :
    (∏ k ∈ range n, ((k : ℂ) - n)) = (-1) ^ n * n.factorial := by
  have h : (∏ k ∈ range n, ((k : ℂ) - n))
      = ∏ k ∈ range n, (-((n : ℂ) - k)) := by
    apply prod_congr rfl
    intro k _
    ring
  rw [h, prod_neg, card_range, prod_nat_sub_eq_factorial]

/-- **Residue at `s = n` is the degree-`n` polynomial `residuePoly n`.**
    Named hypotheses: `t + (k+1) ≠ 0` for `k < n` (the Gamma-ratio product
    is valid) and `-n-t ∉ {0,-1,-2,…}` (the denominator Gamma factor is
    regular and nonzero at the pole). -/
theorem tendsto_sub_mul_veneziano {n : ℕ} {t : ℂ}
    (ht : ∀ k : ℕ, k < n → t + ((k : ℂ) + 1) ≠ 0)
    (hden : ∀ m : ℕ, -(n : ℂ) - t ≠ -m) :
    Tendsto (fun s => (s - n) * veneziano s t)
      (nhdsWithin (n : ℂ) {(n : ℂ)}ᶜ)
      (nhds ((residuePoly n).eval t)) := by
  -- The regular factor `Γ(-t) / Γ(-s-t)` tends to its value at `s = n`.
  have hreg : Tendsto (fun s => Gamma (-t) / Gamma (-s - t))
      (nhdsWithin (n : ℂ) {(n : ℂ)}ᶜ)
      (nhds (Gamma (-t) / Gamma (-(n : ℂ) - t))) := by
    apply Tendsto.div tendsto_const_nhds _ (Gamma_ne_zero hden)
    have hcont : ContinuousAt Gamma (-(n : ℂ) - t) :=
      (differentiableAt_Gamma _ hden).continuousAt
    have harg : Tendsto (fun s : ℂ => -s - t)
        (nhdsWithin (n : ℂ) {(n : ℂ)}ᶜ) (nhds (-(n : ℂ) - t)) := by
      have hcont : ContinuousAt (fun s : ℂ => -s - t) (n : ℂ) :=
        (continuous_id.neg.sub continuous_const).continuousAt
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hcont.tendsto.comp harg
  -- The singular factor: `(s-n) Γ(-s) = -Γ(n+1-s) / ∏_{k<n} (-s+k)`
  -- eventually in the punctured neighborhood, with limit `-1/((-1)^n n!)`.
  have hsing_lim : Tendsto
      (fun s => -Gamma ((n : ℂ) + 1 - s) / ∏ k ∈ range n, (-s + k))
      (nhdsWithin (n : ℂ) {(n : ℂ)}ᶜ)
      (nhds (-1 / ((-1) ^ n * n.factorial))) := by
    have hnum : Tendsto (fun s => -Gamma ((n : ℂ) + 1 - s))
        (nhdsWithin (n : ℂ) {(n : ℂ)}ᶜ) (nhds (-1)) := by
      have hcont : ContinuousAt Gamma 1 := by
        apply (differentiableAt_Gamma 1 _).continuousAt
        intro m hm
        have hre := congrArg Complex.re hm
        simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have harg : Tendsto (fun s : ℂ => (n : ℂ) + 1 - s)
          (nhdsWithin (n : ℂ) {(n : ℂ)}ᶜ) (nhds 1) := by
        have hcont : ContinuousAt (fun s : ℂ => (n : ℂ) + 1 - s) (n : ℂ) :=
          (continuous_const.sub continuous_id).continuousAt
        have h : Tendsto (fun s : ℂ => (n : ℂ) + 1 - s)
            (nhdsWithin (n : ℂ) {(n : ℂ)}ᶜ) (nhds ((n : ℂ) + 1 - (n : ℂ))) :=
          hcont.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h
      have h := (hcont.tendsto.comp harg).neg
      simpa [Gamma_one] using h
    have hprod : Tendsto (fun s => ∏ k ∈ range n, (-s + (k : ℂ)))
        (nhdsWithin (n : ℂ) {(n : ℂ)}ᶜ)
        (nhds (∏ k ∈ range n, (-(n : ℂ) + k))) := by
      apply tendsto_finsetProd
      intro k _
      exact ((continuous_id.neg.add continuous_const).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hprod_val : (∏ k ∈ range n, (-(n : ℂ) + k))
        = (-1) ^ n * n.factorial := by
      have h : (∏ k ∈ range n, (-(n : ℂ) + (k : ℂ)))
          = ∏ k ∈ range n, ((k : ℂ) - n) := by
        apply prod_congr rfl
        intro k _
        ring
      rw [h, prod_sub_nat_eq]
    rw [hprod_val] at hprod
    exact hnum.div hprod
      (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (by exact_mod_cast Nat.factorial_ne_zero n))
  -- Eventual identity of the two factorizations.
  have hev : ∀ᶠ s in nhdsWithin (n : ℂ) {(n : ℂ)}ᶜ,
      (s - n) * veneziano s t
        = (-Gamma ((n : ℂ) + 1 - s) / ∏ k ∈ range n, (-s + k))
          * (Gamma (-t) / Gamma (-s - t)) := by
    have hne : ∀ᶠ s in nhdsWithin (n : ℂ) {(n : ℂ)}ᶜ,
        ∀ k ∈ range (n + 1), s ≠ (k : ℂ) := by
      rw [Finset.eventually_all]
      intro k hk
      rw [mem_range] at hk
      by_cases hkn : k = n
      · subst hkn
        filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using hs
      · have hcast : (n : ℂ) ≠ (k : ℂ) := by
          exact_mod_cast (Ne.symm hkn)
        exact (eventually_ne_nhds hcast).filter_mono nhdsWithin_le_nhds
    filter_upwards [hne] with s hs
    have hshift := gamma_shift_prod n (-s) (fun k hk => by
      have hsk : s ≠ (k : ℂ) := hs k (mem_range.mpr (Nat.lt_succ_of_le hk))
      intro hcon
      apply hsk
      linear_combination -hcon)
    rw [prod_range_succ] at hshift
    have hprod_ne : (∏ k ∈ range n, (-s + (k : ℂ))) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro k hk
      rw [mem_range] at hk
      have hsk : s ≠ (k : ℂ) := hs k (mem_range.mpr (Nat.lt_succ_of_lt hk))
      intro hcon
      apply hsk
      linear_combination -hcon
    have hsing_eq : (s - n) * Gamma (-s)
        = -Gamma ((n : ℂ) + 1 - s) / ∏ k ∈ range n, (-s + k) := by
      rw [eq_div_iff hprod_ne]
      have harg : (n : ℂ) + 1 - s = -s + n + 1 := by ring
      rw [harg, hshift]
      ring
    unfold veneziano
    calc (s - n) * (Gamma (-s) * Gamma (-t) / Gamma (-s - t))
        = ((s - n) * Gamma (-s)) * (Gamma (-t) / Gamma (-s - t)) := by ring
      _ = (-Gamma ((n : ℂ) + 1 - s) / ∏ k ∈ range n, (-s + k))
            * (Gamma (-t) / Gamma (-s - t)) := by rw [hsing_eq]
  -- Assemble and identify the limit value with the residue polynomial.
  have hlim := (tendsto_congr' hev).2 (hsing_lim.mul hreg)
  convert hlim using 1
  rw [residuePoly_eval, gamma_ratio_prod n t ht]
  have hGne : Gamma (-(n : ℂ) - t) ≠ 0 := Gamma_ne_zero hden
  have harg : -t - (n : ℂ) = -(n : ℂ) - t := by ring
  rw [harg]
  have hprod_neg : (∏ k ∈ range n, (-(t + ((k : ℂ) + 1))))
      = (-1) ^ n * ∏ k ∈ range n, (t + ((k : ℂ) + 1)) := by
    rw [prod_neg, card_range]
  rw [hprod_neg]
  have hfact : (n.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hpow : ((-1 : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

end GppVeneziano

#print axioms GppVeneziano.veneziano_eq_betaIntegral
#print axioms GppVeneziano.differentiableAt_veneziano_left
#print axioms GppVeneziano.residuePoly_natDegree
#print axioms GppVeneziano.tendsto_sub_mul_veneziano
