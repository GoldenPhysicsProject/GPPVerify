/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.AdelicPoissonScaled
import GppVerify.RiemannHypothesis.AdelicPoissonSummation
import GppVerify.RiemannHypothesis.AdelicFundamentalDomain

/-!
# Meyer's averaging map on `AdelicSchwartz`

For `f` in the adelic Schwartz class on `AQ = ℝ × 𝔸_f` and an idele `a`, the averaging map is the
orbit sum over `ℚ^×`:
`E f (a) = Σ_{q ≠ 0} f(a q)`, written as the sum over all of `ℚ` minus the `q = 0` term `f 0`.

* `summable_meyer`: the sum over `ℚ` converges for every `f ∈ AdelicSchwartz` and every idele `a`
  (the first component of `adelicPoissonSummation` applied to the dilate `dilate a f`).
* `meyerAvgIdele_eq_tsum_ne`: `E f a` is the sum over `q ≠ 0`.
* `meyerAvgIdele_dilate`: covariance, `E (dilate b f) a = E f (b a)`.
* `meyerAvgIdele_diag`: invariance under principal ideles, `E f (a q₀) = E f a` for `q₀ ∈ ℚ^×`, so `E f`
  is a function on the idele class group. `meyerAvgIdele_of_dilate_eq`: invariance under any `b` that
  fixes `f`, in particular `b = (1, u)` with `u ∈ Ẑ^×` for `Ẑ^×`-invariant `f`.
* `isSchwartzBruhat_intIndicator`: `1_{∏ ℤ_v}` is a Schwartz–Bruhat function (clopen and compact).
* `meyerAvg_pureTensor`: for `f = φ ⊗ 1_{∏ℤ_v}` and `x ≠ 0`, `E f (x, 1) = Σ_{n ∈ ℤ} φ(x n) − φ(0)`.

The Mellin transform of `E f` and the global Tate integral are in the next modules.
No `sorry`, no axiom.
-/

open MeasureTheory GppIdeleQ
open scoped SchwartzMap

namespace GlobalTate.Meyer

open GlobalTate.Poisson

/-- Meyer's averaging map at an idele `a`: the sum of `f` over the orbit `a · ℚ^×`, i.e. `Σ_{q ≠ 0} f(a q)`.
The `q = 0` term `f 0` is removed from the sum over all of `ℚ`. -/
noncomputable def meyerAvgIdele (f : AQ → ℂ) (a : Idele) : ℂ :=
  ∑' q : ℚ, f (ideleToAdele a * principal q) - f 0

/-- The idele `(x, 1)`: real component `x ≠ 0`, finite component `1`. -/
noncomputable def realIdele (x : ℝ) (hx : x ≠ 0) : Idele := (Units.mk0 x hx, 1)

theorem ideleToAdele_realIdele (x : ℝ) (hx : x ≠ 0) :
    ideleToAdele (realIdele x hx) = ((x : ℝ), (1 : Af)) := by
  simp [ideleToAdele, realIdele]

/-- The orbit sum over `ℚ` converges for every `f` in the adelic Schwartz class and every idele. -/
theorem summable_meyer {f : AQ → ℂ} (hf : f ∈ AdelicSchwartz) (a : Idele) :
    Summable (fun q : ℚ => f (ideleToAdele a * principal q)) :=
  (adelicPoissonSummation _ (dilate_mem a hf)).1

theorem meyerAvgIdele_eq_tsum_ne {f : AQ → ℂ} (hf : f ∈ AdelicSchwartz) (a : Idele) :
    meyerAvgIdele f a = ∑' q : ℚ, if q = 0 then 0 else f (ideleToAdele a * principal q) := by
  unfold meyerAvgIdele
  rw [(summable_meyer hf a).tsum_eq_add_tsum_ite 0]
  simp


theorem dilate_apply_principal (b : Idele) (f : AQ → ℂ) (a : Idele) (q : ℚ) :
    dilate b f (ideleToAdele a * principal q) = f (ideleToAdele (b * a) * principal q) := by
  simp only [dilate, ideleToAdele_mul, mul_assoc]

/-- **Covariance:** averaging the dilate of `f` by `b` at `a` is averaging `f` at `b a`. -/
theorem meyerAvgIdele_dilate (b : Idele) (f : AQ → ℂ) (a : Idele) :
    meyerAvgIdele (dilate b f) a = meyerAvgIdele f (b * a) := by
  unfold meyerAvgIdele
  simp only [dilate, mul_zero, ideleToAdele_mul, mul_assoc]

lemma ideleToAdele_diag (q : ℚˣ) : ideleToAdele (diag q) = principal (q : ℚ) := by
  refine Prod.ext ?_ ?_
  · simp [ideleToAdele, diag, principal]
  · simp [ideleToAdele, diag, principal]

/-- **Invariance under principal ideles:** `E f (a q₀) = E f a` for `q₀ ∈ ℚ^×`; `E f` is a function on
the idele class group. -/
theorem meyerAvgIdele_diag (f : AQ → ℂ) (a : Idele) (q₀ : ℚˣ) :
    meyerAvgIdele f (a * diag q₀) = meyerAvgIdele f a := by
  unfold meyerAvgIdele
  congr 1
  have h : ∀ q : ℚ, f (ideleToAdele (a * diag q₀) * principal q) =
      f (ideleToAdele a * principal ((q₀ : ℚ) * q)) := by
    intro q
    rw [ideleToAdele_mul, ideleToAdele_diag, map_mul, mul_assoc]
  simp_rw [h]
  exact (Equiv.mulLeft₀ (q₀ : ℚ) q₀.ne_zero).tsum_eq (fun q => f (ideleToAdele a * principal q))


theorem isClopen_intBox : IsClopen intBox := ⟨isCompact_intBox.isClosed, isOpen_intBox⟩

/-- The indicator of `∏ ℤ_v` is a Schwartz–Bruhat function. -/
theorem isSchwartzBruhat_intIndicator : IsSchwartzBruhat intIndicator := by
  refine ⟨?_, ?_⟩
  · have := (LocallyConstant.indicator (LocallyConstant.const Af (1 : ℂ)) isClopen_intBox).isLocallyConstant
    convert this using 1
    funext a
    by_cases ha : a ∈ intBox <;> simp [intIndicator, ha]
  · exact HasCompactSupport.intro isCompact_intBox (fun a ha => by simp [intIndicator, ha])


theorem intIndicator_zero : intIndicator 0 = 1 := by
  have : (0 : Af) ∈ intBox := fun v => zero_mem _
  simp [intIndicator, this]

/-- **The pure-tensor case.** For `f = φ ⊗ 1_{∏ℤ_v}` and `x ≠ 0` the averaging map at the idele `(x, 1)`
is the sum of `φ` over the multiples of `x` by the nonzero integers: `Σ_{n ∈ ℤ} φ(x n) − φ(0)`. -/
theorem meyerAvg_pureTensor (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : x ≠ 0) :
    meyerAvgIdele (pureTensor φ intIndicator) (realIdele x hx) = ∑' n : ℤ, φ (x * n) - φ 0 := by
  unfold meyerAvgIdele
  have h : ∀ q : ℚ, pureTensor φ intIndicator (ideleToAdele (realIdele x hx) * principal q) =
      dilate (realIdele x hx) (pureTensor φ intIndicator) (principal q) := fun q => rfl
  simp_rw [h]
  rw [dilate_pureTensor]
  have hg : (fun b : Af => intIndicator (((realIdele x hx).2 : Af) * b)) = intIndicator := by
    funext b; simp [realIdele]
  rw [hg, tsum_pureTensor_integral]
  have h0 : pureTensor φ intIndicator 0 = φ 0 := by
    simp [pureTensor, intIndicator_zero]
  rw [h0]
  congr 1
  refine tsum_congr fun n => ?_
  simp [SchwartzMap.affineComp_apply, realIdele]

/-- If `f` is fixed by dilation by `b`, then `E f` is invariant under multiplication by `b`; for
`b = (1, u)`, `u ∈ Ẑ^×`, this is the invariance modulo `Ẑ^×`. -/
theorem meyerAvgIdele_of_dilate_eq {f : AQ → ℂ} {b : Idele} (hb : dilate b f = f) (a : Idele) :
    meyerAvgIdele f (b * a) = meyerAvgIdele f a := by
  rw [← meyerAvgIdele_dilate, hb]

end GlobalTate.Meyer

#print axioms GlobalTate.Meyer.summable_meyer
#print axioms GlobalTate.Meyer.meyerAvgIdele_eq_tsum_ne
#print axioms GlobalTate.Meyer.meyerAvgIdele_dilate
#print axioms GlobalTate.Meyer.meyerAvgIdele_diag
#print axioms GlobalTate.Meyer.meyerAvgIdele_of_dilate_eq
#print axioms GlobalTate.Meyer.isSchwartzBruhat_intIndicator
#print axioms GlobalTate.Meyer.meyerAvg_pureTensor
