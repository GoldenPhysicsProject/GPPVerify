/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.ScattBoxed

/-!
# Summary: the boxed scattering identity on `L²(ℝ)`

With `U` the position operator (`HasPos f g :⇔ g = u·f`), `H_arch` the multiplier `ρ̄(2π·)` on the
Fourier side (`HasArch f k :⇔ 𝓕k = ρ̄(2π·)𝓕f`, `ρ̄(2πξ) = Re ψ(1/4 + iπξ) − log π`), `S_arch = F⁻¹ σ F`
the unitary of `ArchScattering` and `S_M = S_arch ∘ S_M^{pr}`:

1. `position_dictionary`: `F ∘ F = Θ`; a `C¹` function `G` with `G, G' ∈ L¹ ∩ L²` has
   `u · F⁻¹G = (i/2π) F⁻¹G'`; and `HasPos h y` follows from `∫ φ (y − u h) = 0` for every real
   `φ ∈ C_c^∞(ℝ)`.
2. `boxed_arch` (**Headline 3**): `HasPos f g ∧ HasArch f k → HasPos (S_arch f) (S_arch (g + k))`,
   i.e. `S_arch^* U S_arch = U + H_arch` on `D = Dom U ∩ Dom H_arch` in relation form, with
   `S_arch` preserving `HasArch`.
3. `boxed_product` (**Headline 4**): `HasPos f g ∧ HasArch f k →
   HasPos (S_M f) (S_M (g + k − P_M^{lag} f))`, i.e. `S_M^* U S_M − U = H_arch − P_M^{lag}`.
4. `boxed_quadratic_form` and `boxed_stabilization`: `⟪S_M f, U S_M f⟫ − ⟪f, U f⟫ =
   ⟪f, H_arch f⟫ − ⟪f, P_M^{lag} f⟫`, independent of `M ≥ ⌊e^L⌋` for `AutoVanish L f`.
5. `boxed_vacuum_intertwining`: `S_M (E_M^* h^∨) = E_M h`.

The proof of the position relation for `S_arch f` pairs against Schwartz test functions in position
space, where `S_arch^*` of a Schwartz function has the explicit Fourier side `σ̄ 𝓕φ` with `σ' = −2πiρ̄σ`
and `ρ̄` of linear growth; the position relation, the archimedean relation and the unitarity of
`S_arch` are then combined by Plancherel. `U` and `H_arch` stay in relation form; no closedness or
self-adjointness of either operator is asserted, and the positivity of `⟪f, (H_arch − P_M^{lag}) f⟫`
is a separate question that this module leaves untouched.
-/

open scoped ContDiff

noncomputable section

namespace GppBoxedScattSummary

open GppAlphaHalfShift GppCommStabPosition GppFourierMult GppFourierPrime GppPosFourier
  GppArchScattering GppScattBoxed GppScattProduct GppCommStabLag

theorem position_dictionary :
    (∀ f : L2R, Fi (Fi f) = refl f) ∧
    (∀ {h y : L2R}, (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ u, φ u • ((y : ℝ → ℂ) u - (u : ℂ) * (h : ℝ → ℂ) u) = 0) → HasPos h y) :=
  ⟨fourier_fourier, fun H => hasPos_of_testFunctions H⟩

theorem boxed_arch {f g k : L2R} (h : HasPos f g) (hk : HasArch f k) :
    HasPos (Sarch f) (Sarch (g + k)) ∧ HasArch (Sarch f) (Sarch k) :=
  ⟨hasPos_Sarch h hk, Sarch_hasArch hk⟩

theorem boxed_product (M : ℕ) {f g k : L2R} (h : HasPos f g) (hk : HasArch f k) :
    HasPos (Sarch (SM M f)) (Sarch (SM M (g + k - PM M f))) ∧
      HasArch (Sarch (SM M f)) (Sarch (SM M k)) :=
  boxed_SM M h hk

theorem boxed_quadratic_form (M : ℕ) {f g k y : L2R} (h : HasPos f g) (hk : HasArch f k)
    (hy : HasPos (Sarch (SM M f)) y) :
    inner ℂ (Sarch (SM M f)) y - inner ℂ f g = inner ℂ f k - inner ℂ f (PM M f) :=
  boxed_quadratic M h hk hy

theorem boxed_stabilization' {L : ℝ} {f g k : L2R} (hf : AutoVanish L f) (h : HasPos f g)
    (hk : HasArch f k) {M M' : ℕ} (hM : ⌊Real.exp L⌋₊ ≤ M) (hMM' : M ≤ M') {y y' : L2R}
    (hy : HasPos (Sarch (SM M f)) y) (hy' : HasPos (Sarch (SM M' f)) y') :
    inner ℂ (Sarch (SM M' f)) y' - inner ℂ f g = inner ℂ (Sarch (SM M f)) y - inner ℂ f g :=
  boxed_stabilization hf h hk hM hMM' hy hy'

theorem boxed_vacuum_intertwining (M : ℕ) :
    Sarch (SM M (ContinuousLinearMap.adjoint (EM M) (refl GppSieveRate.hV))) =
      EM M GppSieveRate.hV :=
  boxed_vacuum M

end GppBoxedScattSummary
