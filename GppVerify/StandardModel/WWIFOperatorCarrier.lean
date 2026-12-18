import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

/-!
# WWIF operator lift, milestone 1: a finite-dimensional carrier for `(C, P, T_g, T_W, Θ)`

State space `ℂ^{ {±}³ }`, the functions on the label set `(q, t, h)` (`true = +1`), with the
standard inner product. Operators:

* `Ĉ ψ = ψ ∘ flipQ`, `P̂ ψ = ψ ∘ flipH`: **linear and unitary**;
* `T̂_g ψ = conj (ψ ∘ flipT)`: **Daniel's `t` operator** (`danielT`), the sheet exchange and
  arrow flip, **antilinear and antiunitary**. His `t` is not Wigner's `T`: reversing the arrow
  together with the parity label reverses the helicity reading, positive left positive becoming
  negative right negative;
* `T̂_W ψ = conj (ψ ∘ wignerLabel)` where `wignerLabel` is **specified independently** as the label map
  that holds the presented charge `χ = qt` fixed while reversing `t` (uniqueness proved).
  `T̂_W = Ĉ T̂_g` is then a **theorem**, not a definition: the non-circularity rule of the brief;
* `danielCPT ψ = conj (ψ ∘ cptLabel)`, **Daniel's CPT operator**: the simultaneous flip
  `(q, t, h) ↦ (-q, -t, -h)` with `q = C`, `h = P`, and little `t` is the `t` in CPT (big `T` is thermodynamic reversal, a different operation), presented charge `χ = q t`
  invariant and parity `h` the visible residue. Shadow symmetry is CPT in CFT: this operator
  is the boundary CPT passage between the two holograms;
* `Θ̂ = P̂ T̂_g`, the historical Wigner composite of WWIF v31, retained at that exact scope.
  It flips `χ` and `h`; it is not Daniel's CPT operator.

Proved: antilinearity and antiunitarity of `T̂_g, T̂_W, Θ̂`; unitarity of `Ĉ, P̂`; all squares are
the identity; `Ĉ, P̂, T̂_g` pairwise commute (so the commutation sign `λ = +1`; `T̂_W² = λ T̂_g²`
holds with equality `1 = 1`); `T̂_W = Ĉ T̂_g`; `Ĉ P̂ T̂_W = P̂ T̂_g` (the two charge flips cancel);
and the observables-level statements of Theorem 9.12 and the remarks that follow it
(`C T_g` acts trivially on `(χ, h)`; Daniel's CPT `C P T_g` acts on `(χ, h)` as `P` alone,
which is the parity residue; the historical `Θ` flips `χ` and `h`; the bare arrow flip
reverses the presented charge).

**Scope (milestone 1 only).** This is a finite carrier: consistency of the operator algebra with the
label maps, (anti)linearity, squares and phases. Fields, spacetime arguments and dynamics are
milestone 2. Here `T̂_W` is the paper's label-level definition of Wigner's operation (hold `χ = qt`
fixed, reverse `t`); matching it to Wigner's `T` on a field theory belongs to milestone 2. The
Kramers (`T² = −1`) refinement is the last section. No hypothesis, no axiom; no zero of `ζ` enters.
-/

namespace GppWWIFCarrier

open scoped BigOperators

/-- Labels `(q, t, h)`; `true` stands for `+1`. -/
abbrev Lab := Bool × Bool × Bool

/-- The state space: complex functions on the labels. -/
abbrev Carrier := Lab → ℂ

def flipQ (l : Lab) : Lab := (!l.1, l.2.1, l.2.2)
def flipT (l : Lab) : Lab := (l.1, !l.2.1, l.2.2)
def flipH (l : Lab) : Lab := (l.1, l.2.1, !l.2.2)

/-- Presented charge `χ = q t` as a Boolean: `true` iff `q t = +1`, i.e. `q = t`. -/
def chi (l : Lab) : Bool := l.1 == l.2.1

/-- **Wigner's label map, specified independently.** Hold `χ = qt` and `h` fixed, reverse `t`:
`t' = ¬t`, and `q'` is whatever restores `χ`. -/
def wignerLabel (l : Lab) : Lab := ((if l.1 == l.2.1 then !l.2.1 else l.2.1), !l.2.1, l.2.2)

/-- Uniqueness: the independent specification determines the label map. -/
theorem wignerLabel_spec (l : Lab) :
    chi (wignerLabel l) = chi l ∧ (wignerLabel l).2.1 = !l.2.1 ∧ (wignerLabel l).2.2 = l.2.2 := by
  revert l; decide

theorem wignerLabel_unique (l l' : Lab)
    (h1 : chi l' = chi l) (h2 : l'.2.1 = !l.2.1) (h3 : l'.2.2 = l.2.2) : l' = wignerLabel l := by
  revert l l'; decide

/-- The independent specification is the composite of the two half flips. -/
theorem wignerLabel_eq (l : Lab) : wignerLabel l = flipQ (flipT l) := by
  revert l; decide

/-- Inner product on the carrier (conjugate-linear in the first slot). -/
def ip (ψ φ : Carrier) : ℂ := ∑ l : Lab, (starRingEnd ℂ) (ψ l) * φ l

/-- `Ĉ`: linear. -/
def Chat (ψ : Carrier) : Carrier := fun l => ψ (flipQ l)
/-- `P̂`: linear. -/
def Phat (ψ : Carrier) : Carrier := fun l => ψ (flipH l)
/-- `T̂_g`: the temporal half flip — label map `flipT` **and** complex conjugation. -/
def Tg (ψ : Carrier) : Carrier := fun l => (starRingEnd ℂ) (ψ (flipT l))
/-- `T̂_W`, built from the independent label map. -/
def TW (ψ : Carrier) : Carrier := fun l => (starRingEnd ℂ) (ψ (wignerLabel l))
/-- `Θ̂ = P̂ T̂_g`, the historical Wigner composite. Not Daniel's CPT operator. -/
def Theta (ψ : Carrier) : Carrier := Phat (Tg ψ)

/-- **Daniel's `t` operator**: sheet exchange and arrow flip, `flipT` with conjugation.
Not Wigner's `T` (`TW` below holds `χ` and `h` fixed; Daniel's `t` is one leg of the
simultaneous CPT flip and reverses the helicity reading with the parity label).
The fold is not a second time dimension: it is the other end of the same time
dimension, the past of one side the future of the other, both futures the
other's past; the second forwards actually is backwards, hence the
antiunitary reading. -/
def danielT (ψ : Carrier) : Carrier := Tg ψ

/-- **Daniel's CPT label map**: `(q, t, h) ↦ (-q, -t, -h)`, `q = C`, `h = P`, and little `t` is the `t` in CPT (big `T` is thermodynamic reversal, a different operation). -/
def cptLabel (l : Lab) : Lab := (!l.1, !l.2.1, !l.2.2)

/-- **Daniel's CPT operator**: conjugation composed with the simultaneous three-label
flip. Antilinear and antiunitary (proved below); `χ = q t` invariant, parity `h` the
visible residue; positive left positive passes to negative right negative. -/
def danielCPT (ψ : Carrier) : Carrier := fun l => (starRingEnd ℂ) (ψ (cptLabel l))

/-! ### Involutive label maps -/

theorem flipQ_flipQ (l : Lab) : flipQ (flipQ l) = l := by revert l; decide
theorem flipT_flipT (l : Lab) : flipT (flipT l) = l := by revert l; decide
theorem flipH_flipH (l : Lab) : flipH (flipH l) = l := by revert l; decide
theorem wignerLabel_wignerLabel (l : Lab) : wignerLabel (wignerLabel l) = l := by revert l; decide
theorem flipQ_flipT_comm (l : Lab) : flipQ (flipT l) = flipT (flipQ l) := by revert l; decide

/-! ### The theorem `T̂_W = Ĉ T̂_g` (proved, not defined) -/

theorem TW_eq_C_Tg (ψ : Carrier) : TW ψ = Chat (Tg ψ) := by
  funext l
  simp only [TW, Chat, Tg, wignerLabel_eq, flipQ_flipT_comm]

/-- The two charge flips cancel: `Ĉ P̂ T̂_W = P̂ T̂_g`. CPT assembled from Wigner's `T`
is the historical composite `Θ̂`, which flips `χ`; Daniel's CPT operator is `danielCPT`. -/
theorem CPTW_eq_Theta (ψ : Carrier) : Chat (Phat (TW ψ)) = Theta ψ := by
  funext l
  simp [Chat, Phat, TW, Theta, Tg, wignerLabel_eq, flipT, flipQ, flipH]

/-! ### (Anti)linearity -/

theorem Chat_add (ψ φ : Carrier) : Chat (ψ + φ) = Chat ψ + Chat φ := rfl
theorem Chat_smul (c : ℂ) (ψ : Carrier) : Chat (c • ψ) = c • Chat ψ := rfl
theorem Phat_add (ψ φ : Carrier) : Phat (ψ + φ) = Phat ψ + Phat φ := rfl
theorem Phat_smul (c : ℂ) (ψ : Carrier) : Phat (c • ψ) = c • Phat ψ := rfl

theorem Tg_add (ψ φ : Carrier) : Tg (ψ + φ) = Tg ψ + Tg φ := by
  funext l; simp [Tg]
theorem Tg_smul (c : ℂ) (ψ : Carrier) : Tg (c • ψ) = (starRingEnd ℂ) c • Tg ψ := by
  funext l; simp [Tg]
theorem TW_add (ψ φ : Carrier) : TW (ψ + φ) = TW ψ + TW φ := by
  funext l; simp [TW]
theorem TW_smul (c : ℂ) (ψ : Carrier) : TW (c • ψ) = (starRingEnd ℂ) c • TW ψ := by
  funext l; simp [TW]
theorem Theta_smul (c : ℂ) (ψ : Carrier) : Theta (c • ψ) = (starRingEnd ℂ) c • Theta ψ := by
  funext l; simp [Theta, Phat, Tg]

/-! ### Unitarity and antiunitarity -/

private theorem sum_comp_perm (f : Lab → Lab) (hf : ∀ l, f (f l) = l) (g : Lab → ℂ) :
    ∑ l : Lab, g (f l) = ∑ l : Lab, g l :=
  Fintype.sum_equiv ⟨f, f, hf, hf⟩ _ _ (fun _ => rfl)

theorem Chat_unitary (ψ φ : Carrier) : ip (Chat ψ) (Chat φ) = ip ψ φ := by
  unfold ip Chat
  exact sum_comp_perm flipQ flipQ_flipQ (fun l => (starRingEnd ℂ) (ψ l) * φ l)

theorem Phat_unitary (ψ φ : Carrier) : ip (Phat ψ) (Phat φ) = ip ψ φ := by
  unfold ip Phat
  exact sum_comp_perm flipH flipH_flipH (fun l => (starRingEnd ℂ) (ψ l) * φ l)

theorem Tg_antiunitary (ψ φ : Carrier) : ip (Tg ψ) (Tg φ) = (starRingEnd ℂ) (ip ψ φ) := by
  unfold ip Tg
  rw [map_sum]
  simpa using sum_comp_perm flipT flipT_flipT (fun l => (starRingEnd ℂ) (starRingEnd ℂ (ψ l) * φ l))
    |>.trans (by simp)

theorem TW_antiunitary (ψ φ : Carrier) : ip (TW ψ) (TW φ) = (starRingEnd ℂ) (ip ψ φ) := by
  unfold ip TW
  rw [map_sum]
  simpa using sum_comp_perm wignerLabel wignerLabel_wignerLabel
    (fun l => (starRingEnd ℂ) (starRingEnd ℂ (ψ l) * φ l)) |>.trans (by simp)

theorem Theta_antiunitary (ψ φ : Carrier) :
    ip (Theta ψ) (Theta φ) = (starRingEnd ℂ) (ip ψ φ) := by
  unfold Theta
  rw [Phat_unitary, Tg_antiunitary]

/-! ### Squares and commutation (all signs `+1`) -/

theorem Chat_sq (ψ : Carrier) : Chat (Chat ψ) = ψ := by
  funext l; simp [Chat, flipQ_flipQ]
theorem Phat_sq (ψ : Carrier) : Phat (Phat ψ) = ψ := by
  funext l; simp [Phat, flipH_flipH]
theorem Tg_sq (ψ : Carrier) : Tg (Tg ψ) = ψ := by
  funext l; simp [Tg, flipT_flipT]
theorem TW_sq (ψ : Carrier) : TW (TW ψ) = ψ := by
  funext l; simp [TW, wignerLabel_wignerLabel]
theorem Theta_sq (ψ : Carrier) : Theta (Theta ψ) = ψ := by
  funext l
  simp only [Theta, Phat, Tg, flipH, flipT]
  simp

theorem C_Tg_comm (ψ : Carrier) : Chat (Tg ψ) = Tg (Chat ψ) := by
  funext l; simp only [Chat, Tg, flipQ, flipT]
theorem P_Tg_comm (ψ : Carrier) : Phat (Tg ψ) = Tg (Phat ψ) := by
  funext l; simp only [Phat, Tg, flipH, flipT]
theorem C_P_comm (ψ : Carrier) : Chat (Phat ψ) = Phat (Chat ψ) := by
  funext l; simp only [Chat, Phat, flipQ, flipH]

/-! ### Observables-level statements of Theorem 9.12 and its remarks -/

/-- The observables `(χ, h)`. -/
def obs (l : Lab) : Bool × Bool := (chi l, l.2.2)

/-- `C T_g` (the diagonal reversal) changes no observable. -/
theorem CTg_trivial_on_obs (l : Lab) : obs (flipQ (flipT l)) = obs l := by revert l; decide

/-- **Parity residue.** Daniel's CPT label map acts on the observables `(χ, h)` as `P`
alone: `χ = q t` is invariant and `h` flips. -/
theorem danielCPT_acts_as_P_on_obs (l : Lab) : obs (cptLabel l) = obs (flipH l) := by
  revert l; decide

/-- Legacy name for `danielCPT_acts_as_P_on_obs`, retained for API stability. -/
theorem CPTg_acts_as_P (l : Lab) : obs (flipH (flipQ (flipT l))) = obs (flipH l) := by
  revert l; decide

/-- The historical composite `Θ = P T_g` flips both `χ` and `h`, which separates it
from Daniel's CPT operator, under which `χ` is invariant. -/
theorem Theta_flips_chi_h (l : Lab) :
    chi (flipH (flipT l)) = !chi l ∧ (flipH (flipT l)).2.2 = !l.2.2 := by
  revert l; decide

/-- The bare arrow flip reverses the presented charge. -/
theorem Tg_flips_chi (l : Lab) : chi (flipT l) = !chi l := by revert l; decide

/-- Label action of the historical `Θ`: `(q, t, h) ↦ (q, ¬t, ¬h)`. The `q` leg is
missing, so this is not Daniel's CPT flip `(q, t, h) ↦ (-q, -t, -h)`. -/
theorem Theta_label_action (l : Lab) :
    flipH (flipT l) = (l.1, !l.2.1, !l.2.2) := by revert l; decide

/-! ### Daniel's CPT operator, packaged

Shadow symmetry is CPT in CFT. On this carrier the statement is the following
bundle: the simultaneous flip `(q, t, h) ↦ (-q, -t, -h)`, `χ = q t` invariant,
parity `h` flipped as the visible residue, the operator antilinear and
antiunitary with square the identity, positive left positive passing to
negative right negative, and separation from both Wigner's `T` (which holds
`h` fixed) and the historical composite `Θ` (which flips `χ`). -/

theorem cptLabel_cptLabel (l : Lab) : cptLabel (cptLabel l) = l := by revert l; decide

theorem cptLabel_eq_composite (l : Lab) :
    cptLabel l = flipQ (flipT (flipH l)) := by revert l; decide

/-- `χ = q t` is invariant under Daniel's CPT flip. -/
theorem danielCPT_chi_invariant (l : Lab) : chi (cptLabel l) = chi l := by revert l; decide

/-- Parity is the visible residue: `h` flips under Daniel's CPT flip, so the
helicity reading reverses across the two holograms. -/
theorem danielCPT_parity_residue (l : Lab) : (cptLabel l).2.2 = !l.2.2 := by revert l; decide

/-- Positive left positive passes to negative right negative. -/
theorem danielCPT_second_hologram :
    cptLabel (true, true, false) = (false, false, true) := by decide

theorem danielCPT_add (ψ φ : Carrier) : danielCPT (ψ + φ) = danielCPT ψ + danielCPT φ := by
  funext l; simp [danielCPT]
theorem danielCPT_smul (c : ℂ) (ψ : Carrier) :
    danielCPT (c • ψ) = (starRingEnd ℂ) c • danielCPT ψ := by
  funext l; simp [danielCPT]

theorem danielCPT_antiunitary (ψ φ : Carrier) :
    ip (danielCPT ψ) (danielCPT φ) = (starRingEnd ℂ) (ip ψ φ) := by
  unfold ip danielCPT
  rw [map_sum]
  simpa using sum_comp_perm cptLabel cptLabel_cptLabel
    (fun l => (starRingEnd ℂ) ((starRingEnd ℂ) (ψ l) * φ l)) |>.trans (by simp)

theorem danielCPT_sq (ψ : Carrier) : danielCPT (danielCPT ψ) = ψ := by
  funext l; simp [danielCPT, cptLabel_cptLabel]

/-- Daniel's CPT operator is the composite of his three legs. -/
theorem danielCPT_eq_composite (ψ : Carrier) :
    danielCPT ψ = Chat (Phat (danielT ψ)) := by
  funext l
  simp only [danielCPT, Chat, Phat, danielT, Tg, cptLabel, flipQ, flipT, flipH]

/-- Separation from Wigner's `T`: Wigner's label map holds `h` fixed, Daniel's
CPT flip reverses it, so the label maps differ. -/
theorem danielCPT_ne_wignerLabel : ∃ l : Lab, cptLabel l ≠ wignerLabel l := by decide

/-- Separation from the historical composite `Θ`: `Θ` flips `χ`, Daniel's CPT
flip holds `χ` invariant, so the label maps differ. -/
theorem danielCPT_ne_thetaLabel : ∃ l : Lab, cptLabel l ≠ flipH (flipT l) := by decide

/-- **Daniel's CPT operator, packaged.** Simultaneous three-label flip, `χ`
invariant, parity residue, antilinear, antiunitary, square the identity,
second hologram, and separation from Wigner's `T` and from `Θ`. -/
theorem daniel_cpt_operator (ψ φ : Carrier) (c : ℂ) :
    (∀ l : Lab, cptLabel l = (!l.1, !l.2.1, !l.2.2)) ∧
    (∀ l : Lab, chi (cptLabel l) = chi l) ∧
    (∀ l : Lab, (cptLabel l).2.2 = !l.2.2) ∧
    danielCPT (c • ψ) = (starRingEnd ℂ) c • danielCPT ψ ∧
    ip (danielCPT ψ) (danielCPT φ) = (starRingEnd ℂ) (ip ψ φ) ∧
    danielCPT (danielCPT ψ) = ψ ∧
    cptLabel (true, true, false) = (false, false, true) ∧
    (∃ l : Lab, cptLabel l ≠ wignerLabel l) ∧
    (∃ l : Lab, cptLabel l ≠ flipH (flipT l)) :=
  ⟨fun _l => rfl, danielCPT_chi_invariant, danielCPT_parity_residue,
   danielCPT_smul c ψ, danielCPT_antiunitary ψ φ, danielCPT_sq ψ,
   danielCPT_second_hologram, danielCPT_ne_wignerLabel, danielCPT_ne_thetaLabel⟩

/-! ## Kramers refinement: `T̂_g² = T̂_W² = −1`

Tensor a two-state spin factor. `T̂_g` acts as `ψ(l, s) ↦ ε(s) · conj ψ(flipT l, ¬s)` with
`ε(true) = 1`, `ε(false) = −1` (the matrix `iσ_y` composed with conjugation), so it squares to `−1`.
`T̂_W` is again specified from the independent label map and `T̂_W = Ĉ T̂_g` is a theorem. The
commutation sign is still `λ = +1` and `T̂_W² = λ T̂_g² = −1`. -/

/-- Labels with a spin state. -/
abbrev SLab := Lab × Bool
/-- Carrier with spin. -/
abbrev SCarrier := SLab → ℂ

/-- The sign `ε(s)` of the Kramers matrix. -/
def eps (s : Bool) : ℂ := if s then 1 else -1

theorem eps_conj (s : Bool) : (starRingEnd ℂ) (eps s) = eps s := by cases s <;> simp [eps]
theorem eps_mul (s : Bool) : eps s * eps (!s) = -1 := by cases s <;> simp [eps]
theorem eps_sq (s : Bool) : eps s * eps s = 1 := by cases s <;> simp [eps]

def ChatS (ψ : SCarrier) : SCarrier := fun x => ψ (flipQ x.1, x.2)
def TgS (ψ : SCarrier) : SCarrier := fun x => eps x.2 * (starRingEnd ℂ) (ψ (flipT x.1, !x.2))
def TWS (ψ : SCarrier) : SCarrier :=
  fun x => eps x.2 * (starRingEnd ℂ) (ψ (wignerLabel x.1, !x.2))

def ipS (ψ φ : SCarrier) : ℂ := ∑ x : SLab, (starRingEnd ℂ) (ψ x) * φ x

theorem TWS_eq_C_TgS (ψ : SCarrier) : TWS ψ = ChatS (TgS ψ) := by
  funext x
  simp only [TWS, ChatS, TgS, wignerLabel_eq, flipQ_flipT_comm]

theorem TgS_sq (ψ : SCarrier) : TgS (TgS ψ) = -ψ := by
  funext x
  simp only [TgS, flipT_flipT, Bool.not_not, map_mul, eps_conj, Complex.conj_conj, Pi.neg_apply]
  rw [← mul_assoc, eps_mul]; simp

theorem TWS_sq (ψ : SCarrier) : TWS (TWS ψ) = -ψ := by
  funext x
  simp only [TWS, wignerLabel_wignerLabel, Bool.not_not, map_mul, eps_conj, Complex.conj_conj,
    Pi.neg_apply]
  rw [← mul_assoc, eps_mul]; simp

theorem ChatS_TgS_comm (ψ : SCarrier) : ChatS (TgS ψ) = TgS (ChatS ψ) := by
  funext x; simp only [ChatS, TgS, flipQ, flipT]

theorem TgS_antiunitary (ψ φ : SCarrier) : ipS (TgS ψ) (TgS φ) = (starRingEnd ℂ) (ipS ψ φ) := by
  unfold ipS TgS
  rw [map_sum]
  have key : ∀ x : SLab, (starRingEnd ℂ) (eps x.2 * (starRingEnd ℂ) (ψ (flipT x.1, !x.2))) *
      (eps x.2 * (starRingEnd ℂ) (φ (flipT x.1, !x.2))) =
      (starRingEnd ℂ) ((starRingEnd ℂ) (ψ (flipT x.1, !x.2)) * φ (flipT x.1, !x.2)) := by
    intro x
    simp only [map_mul, eps_conj, Complex.conj_conj]
    calc eps x.2 * ψ _ * (eps x.2 * (starRingEnd ℂ) (φ _))
        = (eps x.2 * eps x.2) * (ψ _ * (starRingEnd ℂ) (φ _)) := by ring
      _ = _ := by rw [eps_sq]; ring
  simp_rw [key]
  exact Fintype.sum_equiv ⟨fun x => (flipT x.1, !x.2), fun x => (flipT x.1, !x.2),
    fun x => by simp [flipT_flipT], fun x => by simp [flipT_flipT]⟩ _ _ (fun _ => rfl)

end GppWWIFCarrier

#print axioms GppWWIFCarrier.TW_eq_C_Tg
#print axioms GppWWIFCarrier.TW_antiunitary
#print axioms GppWWIFCarrier.Theta_antiunitary
#print axioms GppWWIFCarrier.CPTg_acts_as_P
#print axioms GppWWIFCarrier.daniel_cpt_operator
#print axioms GppWWIFCarrier.TWS_sq
#print axioms GppWWIFCarrier.TgS_antiunitary
