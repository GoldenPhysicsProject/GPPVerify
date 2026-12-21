/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1SieveLimit

/-!
# The theta-kernel Euler sieve on `Φ_{g₁}` (summary)

With `K = Φ Φ†` on `H = L²((0,∞), dx)` and `U_d` the dilations (`U_d g_n = g_{dn}`), the Möbius
sieve over the primes `p ≤ N`,
`K_N = ∑_{d ∣ P_N} μ(d) U_d K U_d†`  (`P_N` the primorial),
equals `Φ Q_N Φ†`, where `Q_N` restricts `ℓ²(ℕ₊)` to the coordinates coprime to `P_N`.
The layered modules `PhiG1SieveAlgebra`, `PhiG1SieveKernel`, `PhiG1SieveOrder`,
`PhiG1SieveBlock`, `PhiG1SieveRow`, `PhiG1SieveTail`, `PhiG1SieveNorm`, `PhiG1SieveLimit` prove:

* `K_N = Φ Q_N Φ†` (the sieve is the coprime coordinate restriction);
* the monotone chain: `0 ≤ Re⟪x, K_N x⟫`, antitone in `N`, and bounded below by
  `|⟪g₁, x⟫|²`;
* the remainder bound `‖K_N − |g₁⟩⟨g₁|‖ ≤ (φ(b)/b) · C` for `b = P_B`, `B ≤ N`, `b ≤ N`,
  with the exact Schur constant `C = Γ(1/4)² / (4 √π)` and `φ(b)/b = ∏_{p ≤ B}(1 − 1/p)`;
* the norm limit `‖K_N − |g₁⟩⟨g₁|‖ → 0` as `N → ∞`.

Scope. These statements concern the operator `K = Φ Φ†` built from the Gaussian family
`g_n`; no zeros are taken as input.
-/

noncomputable section

namespace GppPhiG1SieveSummary

open GppPhiG1Gram GppPhiG1Schur GppPhiG1Operator GppPhiG1SieveAlgebra GppPhiG1SieveKernel
  GppPhiG1SieveOrder GppPhiG1SieveNorm GppPhiG1SieveLimit Filter Topology

/-- The packaged sieve theorem. -/
theorem phiG1_sieve_summary :
    (∀ N : ℕ, Ksieve N = Phi.comp ((Qsieve N).comp T)) ∧
    (∀ (N : ℕ) (a : L2seq) (n : ℕ+),
      Qsieve N a n = if Nat.Coprime (primorial N) (n : ℕ) then a n else 0) ∧
    (∀ (N : ℕ) (x : H), 0 ≤ (inner ℂ x (Ksieve N x)).re) ∧
    (∀ {N N' : ℕ}, N ≤ N' → ∀ x : H,
      (inner ℂ x (Ksieve N' x)).re ≤ (inner ℂ x (Ksieve N x)).re) ∧
    (∀ (N : ℕ) (x : H), ‖inner ℂ (gL 1) x‖ ^ 2 ≤ (inner ℂ x (Ksieve N x)).re) ∧
    (∀ {B N : ℕ}, B ≤ N → primorial B ≤ N →
      ‖Ksieve N - vac‖ ≤ ((Nat.totient (primorial B) : ℝ) / (primorial B : ℕ)) * schurC) ∧
    (∀ B : ℕ, (Nat.totient (primorial B) : ℝ) / (primorial B : ℕ) =
      ∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ))) ∧
    Tendsto (fun N : ℕ => ‖Ksieve N - vac‖) atTop (𝓝 0) :=
  ⟨Ksieve_eq, Qsieve_apply, Ksieve_form_nonneg, fun h x => Ksieve_form_anti h x,
    Ksieve_form_ge_vacuum, fun hB hb => norm_Ksieve_sub_vac_le hB hb, totient_primorial_div,
    tendsto_Ksieve_vac⟩

end GppPhiG1SieveSummary
