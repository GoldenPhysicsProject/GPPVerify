/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ArithmeticReflectionPositivity
import Mathlib.Tactic

/-!
# Sewing existence in the first wider window

Uniqueness is cheap; existence is the theorem. Below `log 2` no
prime enters (`primeSide_eq_zero_of_support_lt_log_two`). In the
first wider window `log 2 < L < log 3` exactly one prime has
entered: the prime side is the single gluing term
`(log 2 / √2) · (h (log 2) + h (-log 2))`
(`primeSide_first_window`), with positive coefficient. A sewing
form on this window is therefore pole plus archimedean minus that
term; such a form exists (`weilForm` itself, `exists_sewingData`),
any two agree on the window class
(`sewingData_unique_on_window`), and the archimedean-only form
differs from it whenever the gluing term is nonzero, which happens
(`exists_primeTerm_ne_zero`): the `Λ` term cannot be dropped.
Scope exact: first wider window only; no celestial weight
construction beyond naming the form the gluing must reproduce.
-/

namespace GppECorrSewingExistence

open GppWeilLadder GppArithmeticReflection GppArchimedeanFloor
  ArithmeticFunction

/-- The prime-2 gluing term. -/
noncomputable def primeTerm (h : ℝ → ℝ) : ℝ :=
  (Real.log 2 / Real.sqrt 2) * (h (Real.log 2) + h (-(Real.log 2)))

theorem primeTerm_coeff_pos : 0 < Real.log 2 / Real.sqrt 2 := by
  positivity

/-- **First wider window:** supported below `log 3`, the prime side
is exactly the prime-2 gluing term. Only prime `2` has entered. -/
theorem primeSide_first_window {h : ℝ → ℝ} {L : ℝ}
    (hf : HasSupportIn h L) (hL : L < Real.log 3) :
    primeSide h = primeTerm h := by
  have htrunc := primeSide_eq_truncation hf (N := 2) (by
    have : ((2 + 1 : ℕ) : ℝ) = 3 := by norm_num
    rwa [this] at hL ⊢)
  rw [htrunc]
  norm_num [Finset.sum_range_succ, primeTerm,
    ArithmeticFunction.vonMangoldt_apply_one,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]

/-- The Weil form in the first wider window, autocorr form. -/
theorem weilForm_first_window {f : ℝ → ℝ} {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) (hL : L < Real.log 3) :
    weilForm (autocorr f) =
      poleTerm (autocorr f) + archimedeanTerm (autocorr f) -
        primeTerm (autocorr f) := by
  rw [weilForm, primeSide_first_window (autocorr_hasSupportIn hsupp) hL]

/-- A sewing form on the first wider window: reproduces pole plus
archimedean minus the gluing term on every supported test function
below `log 3`. -/
def SewingData (F : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ (h : ℝ → ℝ) (L : ℝ), HasSupportIn h L → L < Real.log 3 →
    F h = poleTerm h + archimedeanTerm h - primeTerm h

/-- **Existence:** the Weil form is sewing data on the window. -/
theorem weilForm_sewingData : SewingData weilForm := by
  intro h L hf hL
  rw [weilForm, primeSide_first_window hf hL]

theorem exists_sewingData : ∃ F : (ℝ → ℝ) → ℝ, SewingData F :=
  ⟨weilForm, weilForm_sewingData⟩

/-- **Uniqueness is cheap:** any two sewing forms agree on the
window class. -/
theorem sewingData_unique_on_window {F G : (ℝ → ℝ) → ℝ}
    (hF : SewingData F) (hG : SewingData G)
    {h : ℝ → ℝ} {L : ℝ} (hf : HasSupportIn h L) (hL : L < Real.log 3) :
    F h = G h := by
  rw [hF h L hf hL, hG h L hf hL]

/-- **Falsifier:** the gluing term is genuinely present in the
window `log 2 < L < log 3`; it cannot be dropped. -/
theorem exists_primeTerm_ne_zero :
    ∃ (h : ℝ → ℝ) (L : ℝ), Real.log 2 < L ∧ L < Real.log 3 ∧
      HasSupportIn h L ∧ primeTerm h ≠ 0 := by
  refine ⟨fun y => if y = Real.log 2 then 1 else 0,
    (Real.log 2 + Real.log 3) / 2, ?_, ?_, ?_, ?_⟩
  · have h23 : Real.log 2 < Real.log 3 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · have h23 : Real.log 2 < Real.log 3 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · intro x hx
    by_cases hxx : x = Real.log 2
    · subst hxx
      have h23 : Real.log 2 < Real.log 3 :=
        Real.log_lt_log (by norm_num) (by norm_num)
      have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [abs_of_pos hpos] at hx
      linarith
    · simp [hxx]
  · have hne : -(Real.log 2) ≠ Real.log 2 := by
      have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      intro hcon
      linarith
    simp [primeTerm, hne, primeTerm_coeff_pos.ne']

/-- Archimedean-only differs from any sewing form where the gluing
term is nonzero. -/
theorem archOnly_ne_sewing {F : (ℝ → ℝ) → ℝ} (hF : SewingData F)
    {h : ℝ → ℝ} {L : ℝ} (hf : HasSupportIn h L) (hL : L < Real.log 3)
    (hne : primeTerm h ≠ 0) :
    poleTerm h + archimedeanTerm h ≠ F h := by
  rw [hF h L hf hL]
  intro hcon
  apply hne
  linarith

end GppECorrSewingExistence

#print axioms GppECorrSewingExistence.primeSide_first_window
#print axioms GppECorrSewingExistence.weilForm_first_window
#print axioms GppECorrSewingExistence.exists_sewingData
#print axioms GppECorrSewingExistence.sewingData_unique_on_window
#print axioms GppECorrSewingExistence.exists_primeTerm_ne_zero
#print axioms GppECorrSewingExistence.archOnly_ne_sewing
