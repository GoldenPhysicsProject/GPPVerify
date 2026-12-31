/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.HardyBalanceAbstract
import GppVerify.RiemannHypothesis.ApproxResolvent
import Mathlib.Tactic

/-!
# Balance limit

Literal scope: `W : ℕ → ℝ` converging to `Wlim`, fixed
`P D`.
-/

open Filter Topology

namespace GppBalanceLimit

/-- Balance converges. -/
theorem balance_tendsto {W : ℕ → ℝ} {Wlim P D : ℝ}
    (hlim : Tendsto W atTop (nhds Wlim)) :
    Tendsto (fun n => GppHardyBalance.balance (W n) P D)
      atTop (nhds (GppHardyBalance.balance Wlim P D)) :=
  (hlim.add tendsto_const_nhds).sub tendsto_const_nhds

/-- Nonnegative balances have nonnegative limit. -/
theorem balance_limit_nonneg {W : ℕ → ℝ} {Wlim P D : ℝ}
    (hlim : Tendsto W atTop (nhds Wlim))
    (h : ∀ n, 0 ≤ GppHardyBalance.balance (W n) P D) :
    0 ≤ GppHardyBalance.balance Wlim P D :=
  GppApproxResolvent.limit_nonneg h (balance_tendsto hlim)

end GppBalanceLimit

#print axioms GppBalanceLimit.balance_tendsto
#print axioms GppBalanceLimit.balance_limit_nonneg
