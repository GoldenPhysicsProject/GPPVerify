import GppVerify.RiemannHypothesis.AdditiveCouplingRigidity
import GppVerify.RiemannHypothesis.DiskHaarInversion

/-!
# The `W` intertwiner no-go, the spectator countermodel, and the `(A1)` receipt

The sewing identification asks for an intertwiner `W` carrying the finite prime
operators to the archimedean flow. This module formalises the elementary closing
pieces of that question, each at its exact scope.

* **Decimation form is dead algebraically** (`eq_zero_of_decimate_intertwine`,
  `basisVec_eq_zero_of_decimate_intertwine`,
  `eq_zero_on_finite_support_of_decimate_intertwine`). If a linear map `W` from
  coefficient sequences to any `ℂ`-module satisfies `W (D_p a) = U_p (W a)` with
  `U_p` injective, then `W` vanishes on `ker D_p`. Doing this at every prime kills
  every basis vector `e_m`, `m ≥ 1`: a prime `p > m` does not divide `m`, so
  `e_m ∈ ker D_p`. Hence `W` vanishes on every finitely supported sequence
  supported on positive indices. No boundedness, topology, or choice of codomain
  is involved; decimation is a coisometry with spectator kernel, translation is a
  symmetry, and the intertwining equation alone forces the vanishing. The index
  `0` is genuinely exceptional: `D_p e_0 = e_0`, and nothing here kills `W e_0`,
  which is why the finite core is stated with support in positive indices.
* **One prime already factors `W` through the multiples**
  (`eq_spread_decimate_of_decimate_intertwine`): intertwining at a single prime
  with injective `U_p` gives `W a = W (C_p (D_p a))`, where `C_p` is the spread.
  `W` sees only the `p`-divisible part of `a`.
* **Injectivity of `W` is essential** (`exists_intertwiner_spectator`). On the
  fibre `ℂ²` with `D_2 = diag(1, -1)`, `D_p = I` for odd primes, the projection
  `W = [1 0]` intertwines every `D_p` with the trivial character (the identity, an
  injective flow side) and is nonzero, while the spectator eigenvalue at `2` is
  `-1` and lies in the kernel of `W`. Intertwining without a kernel computation
  on `W` fixes nothing about the spectator sector.
* **The `(A1)` receipt** (`traceClassShiftComm_iff_eq_one`). Under complete
  multiplicativity and unimodularity, `(A1)` (`TraceClassShiftComm`) is
  *equivalent* to `α ≡ 1` on positive indices: forward is Theorem 1 of
  `AdditiveCouplingRigidity`, backward is trivial. Deriving `(A1)` is therefore
  deriving the conclusion; it is not a lemma on the way.
* **Character/Weyl gauge relations** (`gauge_spread_apply`,
  `decimate_gauge_apply`, `compMult_six`). For completely multiplicative `α`, the
  diagonal gauge `U_α a = α · a` satisfies the Weyl relation against spread and
  decimation at every positive index, and the eigenvalue at `6` is forced to be
  `α 2 * α 3`: Euler locality is a prerequisite for a gauge, stated here as the
  pointwise identities it consists of. Index `0` is excluded because
  `CompMult`/`Unimodular` are hypotheses on positive indices only.

Exact scope. Everything here is algebraic and pointwise on coefficient sequences.
No bounded `W : ℓ²(ℕ_{>0}) → L²(ℝ)` is constructed or refuted here (the packet
argument for two primes is a separate analytic statement), no positivity of any
sewing form is asserted, and `(A1)` is neither derived from sewing data nor used
beyond the stated equivalence. `s = Δ` regardless; this is the mechanism layer,
locating exactly which intertwiner statements can and cannot carry the
identification.

Unconditional. No `sorry`, no axioms beyond the standard three, no named premises.
-/

namespace GppECorrWNoGo

open GppAdditiveCoupling GppDecimationOperators GppDiskHaarInversion

/-- The basis sequence `e_m`, supported at the single index `m`. -/
def basisVec (m : ℕ) : ℕ → ℂ := fun n => if n = m then 1 else 0

/-- **Spectators are killed at one prime.** If `W` intertwines decimation at `p`
with an injective operator `U`, then `W` vanishes on `ker D_p`. -/
theorem eq_zero_of_decimate_intertwine {H : Type*} [AddCommGroup H] [Module ℂ H]
    {p : ℕ} (W : (ℕ → ℂ) →ₗ[ℂ] H) (U : H →ₗ[ℂ] H) (hU : Function.Injective U)
    (hW : ∀ a : ℕ → ℂ, W (decimate p a) = U (W a))
    {a : ℕ → ℂ} (ha : decimate p a = 0) :
    W a = 0 := by
  apply hU (a₁ := W a) (a₂ := 0)
  rw [map_zero, ← hW a, ha, map_zero]

/-- **Every positive basis vector is a spectator at some prime.** If `W`
intertwines decimation at every prime with an injective operator, then
`W e_m = 0` for every `m ≥ 1`: choose a prime `p > m`, so `p ∤ m` and
`e_m ∈ ker D_p`. -/
theorem basisVec_eq_zero_of_decimate_intertwine {H : Type*} [AddCommGroup H]
    [Module ℂ H] (W : (ℕ → ℂ) →ₗ[ℂ] H) (U : ℕ → H →ₗ[ℂ] H)
    (hU : ∀ p : ℕ, p.Prime → Function.Injective (U p))
    (hW : ∀ p : ℕ, p.Prime → ∀ a : ℕ → ℂ, W (decimate p a) = U p (W a))
    {m : ℕ} (hm : 1 ≤ m) :
    W (basisVec m) = 0 := by
  obtain ⟨p, hpm, hp⟩ := Nat.exists_infinite_primes (m + 1)
  apply eq_zero_of_decimate_intertwine W (U p) (hU p hp) (hW p hp)
  funext n
  simp only [decimate, basisVec, Pi.zero_apply]
  split_ifs with h
  · exfalso
    have hdvd : p ∣ m := ⟨n, h.symm⟩
    have := Nat.le_of_dvd hm hdvd
    omega
  · rfl

/-- **`W = 0` on the finite core.** Under the hypotheses of
`basisVec_eq_zero_of_decimate_intertwine`, `W` vanishes on every finitely
supported sequence supported on positive indices (`a 0 = 0` and `a n = 0` beyond
some bound). The index `0` is excluded because `D_p e_0 = e_0`: no prime kills
the `0` spectator, so the positive-support hypothesis is exact. -/
theorem eq_zero_on_finite_support_of_decimate_intertwine {H : Type*}
    [AddCommGroup H] [Module ℂ H] (W : (ℕ → ℂ) →ₗ[ℂ] H) (U : ℕ → H →ₗ[ℂ] H)
    (hU : ∀ p : ℕ, p.Prime → Function.Injective (U p))
    (hW : ∀ p : ℕ, p.Prime → ∀ a : ℕ → ℂ, W (decimate p a) = U p (W a))
    (N : ℕ) (a : ℕ → ℂ) (ha0 : a 0 = 0) (hN : ∀ n : ℕ, N < n → a n = 0) :
    W a = 0 := by
  induction N generalizing a with
  | zero =>
    have ha : a = 0 := by
      funext n
      cases n with
      | zero => exact ha0
      | succ n => exact hN (n + 1) (Nat.succ_pos n)
    rw [ha, map_zero]
  | succ N ih =>
    set a' := Function.update a (N + 1) 0 with ha'
    have hdecomp : a = a' + a (N + 1) • basisVec (N + 1) := by
      funext n
      by_cases hn : n = N + 1
      · subst hn
        simp [ha', basisVec]
      · simp [ha', basisVec, hn]
    rw [hdecomp, map_add, map_smul,
      basisVec_eq_zero_of_decimate_intertwine W U hU hW (Nat.succ_pos N),
      smul_zero, add_zero]
    apply ih a'
    · simp [ha', ha0]
    · intro n hn
      by_cases h : n = N + 1
      · simp [ha', h]
      · simp [ha', Function.update_of_ne h, hN n (by omega)]

/-- **One prime factors `W` through the multiples.** Intertwining decimation at
a single prime `p ≥ 1` with an injective `U` forces `W a = W (C_p (D_p a))`:
`W` sees only the `p`-divisible part of `a`, the spectator complement being
exactly `ker D_p`. -/
theorem eq_spread_decimate_of_decimate_intertwine {H : Type*} [AddCommGroup H]
    [Module ℂ H] {p : ℕ} (hp : 0 < p) (W : (ℕ → ℂ) →ₗ[ℂ] H) (U : H →ₗ[ℂ] H)
    (hU : Function.Injective U)
    (hW : ∀ a : ℕ → ℂ, W (decimate p a) = U (W a)) (a : ℕ → ℂ) :
    W a = W (spread p (decimate p a)) := by
  have hker : decimate p (a - spread p (decimate p a)) = 0 := by
    funext n
    have h := congrFun (decimate_spread p hp (decimate p a)) n
    simp only [decimate, Pi.sub_apply, Pi.zero_apply] at h ⊢
    rw [h]
    exact sub_self _
  have h0 := eq_zero_of_decimate_intertwine W U hU hW hker
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- **The spectator countermodel.** On the fibre `ℂ²`, with `D_2 = diag(1, -1)`
and `D_p = I` at odd primes, the projection `W = [1 0]` is nonzero, intertwines
every `D_p` with the trivial character (`W (D_p · v) = W v`), and the spectator
eigenvalue at `2` is `-1`. So intertwining equations alone, without injectivity
of `W` (a proved kernel computation), do not fix the spectator sector: every
equation holds and the conclusion `α₂ = 1` on the whole fibre is false. -/
theorem exists_intertwiner_spectator :
    ∃ (D : ℕ → Fin 2 → ℂ) (W : (Fin 2 → ℂ) →ₗ[ℂ] ℂ),
      (∀ p : ℕ, p.Prime → ∀ i : Fin 2, ‖D p i‖ = 1) ∧
      D 2 1 = -1 ∧
      W ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ∀ v : Fin 2 → ℂ, W (fun i => D p i * v i) = W v := by
  refine ⟨fun p => if p = 2 then ![1, -1] else ![1, 1],
    LinearMap.proj 0, ?_, ?_, ?_, ?_⟩
  · intro p _ i
    fin_cases i <;> by_cases hp : p = 2 <;> simp [hp]
  · simp
  · intro h
    have h1 : (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) ![1, 0] = 1 := by simp
    rw [h] at h1
    simp at h1
  · intro p _ v
    by_cases hp : p = 2 <;> simp [hp]

/-- **The `(A1)` receipt.** Under complete multiplicativity and unimodularity,
`(A1)` is equivalent to `α ≡ 1` on positive indices. Forward is Theorem 1 of
`AdditiveCouplingRigidity`; backward, the differences vanish. Any derivation of
`(A1)` from sewing data is therefore a derivation of the conclusion itself. -/
theorem traceClassShiftComm_iff_eq_one {α : ℕ → ℂ}
    (hM : CompMult α) (hU : Unimodular α) :
    TraceClassShiftComm α ↔ ∀ m : ℕ, 1 ≤ m → α m = 1 := by
  constructor
  · exact eq_one_of_compMult_unimodular_traceClass hM hU
  · intro h
    refine Summable.congr summable_zero (fun n => ?_)
    simp [h (n + 2) (by omega), h (n + 1) (by omega)]

/-- The diagonal gauge operator of a sequence `α`, pointwise on coefficient
sequences: `(U_α a) n = α n * a n`. -/
def gauge (α : ℕ → ℂ) (a : ℕ → ℂ) : ℕ → ℂ := fun n => α n * a n

/-- **Weyl relation, spread form.** For completely multiplicative `α`, the gauge
and the spread satisfy `U_α (C_p a) = α p • C_p (U_α a)` at every positive
index: on multiples `m = p * k` this is `α (p * k) = α p * α k`, and off the
multiples both sides vanish. Index `0` is excluded, `CompMult` being a
hypothesis on positive indices. -/
theorem gauge_spread_apply {α : ℕ → ℂ} (hM : CompMult α) (p : ℕ)
    (a : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    gauge α (spread p a) m = α p * spread p (gauge α a) m := by
  by_cases hdvd : p ∣ m
  · obtain ⟨k, hk⟩ := hdvd
    have hp : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with rfl | h
      · simp at hk
        omega
      · exact h
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hk
        omega
      · exact h
    have hmk : m / p = k := by
      rw [hk]
      exact Nat.mul_div_cancel_left k hp
    have hdvd' : p ∣ m := ⟨k, hk⟩
    have hspread : spread p a m = a k := by simp [spread, hdvd', hmk]
    have hspread2 : spread p (gauge α a) m = α k * a k := by
      simp [spread, gauge, hdvd', hmk]
    simp only [gauge, hspread, hspread2]
    rw [hk, hM.2 p k hp hk1]
    ring
  · simp [gauge, spread, hdvd]

/-- **Weyl relation, decimation form.** For completely multiplicative `α`,
`D_p (U_α a) = α p • U_α (D_p a)` at every positive index: decimation past the
gauge reads off the eigenvalue `α p`. This is the eigenrelation a character of
the rational fibre must satisfy; it is complete multiplicativity restated
operatorially, not an extra input. -/
theorem decimate_gauge_apply {α : ℕ → ℂ} (hM : CompMult α) {p : ℕ}
    (hp : 1 ≤ p) (a : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    decimate p (gauge α a) n = α p * gauge α (decimate p a) n := by
  simp only [decimate, gauge]
  rw [hM.2 p n hp hn]
  ring

/-- **Euler locality at `6` is forced.** A completely multiplicative gauge has
eigenvalue `α 6 = α 2 * α 3`; a datum with `α 6 ≠ α 2 * α 3` admits no such
gauge, hence no character of the rational fibre and no gauge intertwining. -/
theorem compMult_six {α : ℕ → ℂ} (hM : CompMult α) :
    α 6 = α 2 * α 3 := by
  have h := hM.2 2 3 (by norm_num) (by norm_num)
  norm_num at h
  exact h

end GppECorrWNoGo

#print axioms GppECorrWNoGo.basisVec_eq_zero_of_decimate_intertwine
#print axioms GppECorrWNoGo.eq_zero_on_finite_support_of_decimate_intertwine
#print axioms GppECorrWNoGo.eq_spread_decimate_of_decimate_intertwine
#print axioms GppECorrWNoGo.exists_intertwiner_spectator
#print axioms GppECorrWNoGo.traceClassShiftComm_iff_eq_one
#print axioms GppECorrWNoGo.gauge_spread_apply
#print axioms GppECorrWNoGo.decimate_gauge_apply
