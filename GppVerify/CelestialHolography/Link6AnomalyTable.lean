import GppVerify.CelestialHolography.Link6LoopInputs
import Mathlib.Tactic

/-!
# Link 6 anomaly table: coefficients, the 288 total, and the generation scan

Exact integer arithmetic for the Weyl-anomaly side of Link 6, in units of
`1/120`.  The coefficient table is: real scalar `1`, Weyl fermion `3`,
vector `12`.  With 48 Weyl fermions (16 per generation, three generations)
and 12 gauge vectors, and no Higgs contribution, the Standard Model total
is `48 * 3 + 12 * 12 = 288`.

The Boyle--Turok fakeon (FT) scalar contribution is **not** proved here.
It is carried as the explicit hypothesis `FTHypothesis`: 36 FT scalars at
8 effective degrees of freedom each contribute `-288`.  Given that
hypothesis, the generation scan `48 * n + 144 - 288 = 0` holds exactly
when `n = 3`.  Without the FT hypothesis the matter total `48 * n + 144`
never vanishes, so the hypothesis is load-bearing and is named as such.
-/

namespace GppLink6AnomalyTable

/-- Weyl anomaly coefficient numerator for a real scalar, in units of `1/120`. -/
def cScalar : ℤ := 1

/-- Weyl anomaly coefficient numerator for a Weyl fermion, in units of `1/120`. -/
def cWeyl : ℤ := 3

/-- Weyl anomaly coefficient numerator for a vector, in units of `1/120`. -/
def cVector : ℤ := 12

/-- The coefficient table: scalar `1`, Weyl fermion `3`, vector `12`. -/
theorem coeff_table : cScalar = 1 ∧ cWeyl = 3 ∧ cVector = 12 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Standard Model matter total with three generations and no Higgs:
48 Weyl fermions and 12 gauge vectors. -/
def cSM : ℤ := 48 * cWeyl + 12 * cVector

/-- The Standard Model total is `288` in units of `1/120`:
`48 * 3 + 12 * 12 = 144 + 144 = 288`. -/
theorem cSM_eq_288 : cSM = 288 := by
  norm_num [cSM, cWeyl, cVector]

/-- Matter total for `n` generations: 16 Weyl fermions per generation,
12 gauge vectors fixed. -/
def cMatter (n : ℕ) : ℤ := 16 * n * cWeyl + 12 * cVector

/-- Closed form of the generation scan: `cMatter n = 48 * n + 144`. -/
theorem cMatter_formula (n : ℕ) : cMatter n = 48 * n + 144 := by
  norm_num [cMatter, cWeyl, cVector]
  ring

/-- The generation scan at `n = 1, 2, 3, 4, 5`, after subtracting the
288 FT contribution: only `n = 3` gives zero. -/
theorem generation_scan :
    [1, 2, 3, 4, 5].map (fun n => cMatter n - 288) = [-96, -48, 0, 48, 96] := by
  decide

/-- Total with the 288 subtraction vanishes exactly at three generations,
for every natural `n`, not only the scanned values. -/
theorem total_eq_zero_iff (n : ℕ) : cMatter n - 288 = 0 ↔ n = 3 := by
  rw [cMatter_formula]
  constructor
  · intro h
    have : (48 : ℤ) * n = 144 := by linarith
    have hn : n = 3 := by
      have h' : (48 : ℤ) * n = 48 * 3 := by rw [this]; norm_num
      exact_mod_cast (mul_right_cancel₀ (by norm_num : (48 : ℤ) ≠ 0) h')
    exact hn
  · intro h
    rw [h]; norm_num

/-- Per-scalar FT share: 288 effective degrees of freedom over 36 FT
scalars is exactly 8 per scalar. -/
theorem ft_per_scalar : (288 : ℚ) / 36 = 8 := by norm_num

/-- **Boyle--Turok FT hypothesis, explicit.**  The FT scalars contribute
`-288` in units of `1/120`, namely 36 scalars at 8 effective degrees of
freedom each.  This is a physics input consumed as a hypothesis; it is
not proved in this module. -/
def FTHypothesis (ftContribution : ℤ) : Prop :=
  ftContribution = -(36 * 8)

/-- Given the FT hypothesis, the three-generation total cancels exactly:
matter `288` plus FT `-288` is zero. -/
theorem total_three_of_ft {ftContribution : ℤ}
    (hft : FTHypothesis ftContribution) :
    cMatter 3 + ftContribution = 0 := by
  rw [hft, cMatter_formula]; norm_num

/-- Given the FT hypothesis, cancellation at `n` generations forces
`n = 3`.  The hypothesis is essential: without it the matter total
`48 * n + 144` is positive for every `n`. -/
theorem gen_eq_three_of_ft_zero {ftContribution : ℤ} {n : ℕ}
    (hft : FTHypothesis ftContribution)
    (hz : cMatter n + ftContribution = 0) : n = 3 := by
  rw [hft] at hz
  have h : cMatter n - 288 = 0 := by linarith
  exact (total_eq_zero_iff n).mp h

end GppLink6AnomalyTable

#print axioms GppLink6AnomalyTable.cSM_eq_288
#print axioms GppLink6AnomalyTable.total_eq_zero_iff
#print axioms GppLink6AnomalyTable.gen_eq_three_of_ft_zero
