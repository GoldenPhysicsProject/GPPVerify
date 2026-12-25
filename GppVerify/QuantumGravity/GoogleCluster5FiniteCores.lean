import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Basic

/-!
# Google 50-cluster, Cluster 5 (41–50): finite exact cores and falsifiers

Verification lane G, 2026-12-25, against GPPVerify `origin/main`
`b8ab94b9`.  This module proves only the finite/arithmetic cores named
below.  It does **not** prove Gleason's theorem, the Unruh effect,
Jacobson's derivation, Tomita–Takesaki theory, the von Neumann
bicommutant theorem, Paley–Wiener, or Yang–Mills existence/mass gap.
Classification of the ten proposals is in the lane report; the exact
scope of each proved item is stated at the item.

* 41 Gleason: dimension-2 falsifier at Bloch-coordinate level
  (`gleason_dim_two_not_affine`).  The hard direction in dim ≥ 3
  remains the formalization obligation already stated on the
  foundations branch (`11621c4a`, `GleasonStatement` + converse +
  uniqueness); it is not on `main` and the named target beyond these cores.
* 42 Unruh: temperature/periodicity arithmetic only.
* 43 Jacobson: coefficient arithmetic only (the geometric and
  thermodynamic inputs are hypotheses of the derivation, the named target).
* 44 Fisher: one flat binary family and one diverging Bernoulli
  family; "the" Fisher metric of the principal series is not defined
  by the proposal, so flat-vs-diverging is family-dependent.
* 45 Koszul/Möbius: Euler characteristic of the finite Koszul complex.
  Exactness itself is already in `main`
  (`MobiusKoszulOccupation.exact_of_nonempty`, `empty_not_exact`).
* 46 Connes: finite-dimensional commutator formula and entrywise
  bound; unboundedness falsifier for unbounded diagonal spectrum.
* 47 Tomita/primon: modular factor at KMS point `β = 1` arithmetic.
* 48 Paley–Wiener/Mellin: half-line support exponential bound and its
  sharpness falsifier, single-mode level.
* 49 Bicommutant: finite diagonal algebra equals its commutant
  (maximal abelian, finite-dimensional core).
* 50 Yang–Mills/Sugawara/`S₃`: Sugawara central charge arithmetic for
  `SU(3)` at level 1 and the `K_{3,3}` Laplacian gap identity
  (`K_{3,3}` is the Cayley graph of `S₃` on its three transpositions;
  that identification is stated, the named target).  The mass gap
  itself is the named target (`open_yang_mills_mass_gap` in `main`).
-/

namespace GppGoogleCluster5

/-! ## 41. Gleason in dimension 2: the Bloch-coordinate falsifier -/

/-- Bloch `z`-coordinate frame candidate in dimension 2:
`F(x) = (1 + x³)/2` for `x ∈ [-1, 1]`. -/
noncomputable def blochCubic (x : ℝ) : ℝ := (1 + x ^ 3) / 2

/-- Antipodal symmetry: `F(-x) = 1 - F(x)`, so `F` sums to `1` on every
antipodal pair, i.e. on every orthonormal basis of `ℂ²` read through
the Bloch sphere. -/
theorem blochCubic_antipodal (x : ℝ) :
    blochCubic (-x) = 1 - blochCubic x := by
  unfold blochCubic; ring

/-- `F` is not affine: an affine function with `F 0 = 1/2` and
`F 1 = 1` would give `F (1/2) = 3/4`, but `F (1/2) = 9/16`.
A density operator restricts to an affine function of the Bloch
vector, so no density operator gives this frame function: the
dimension `≥ 3` hypothesis in Gleason is essential.  (The
Bloch-sphere reduction itself is stated here, the named target.) -/
theorem gleason_dim_two_not_affine :
    blochCubic 0 = 1 / 2 ∧ blochCubic 1 = 1 ∧ blochCubic (1 / 2) = 9 / 16 ∧
      blochCubic (1 / 2) ≠ (blochCubic 0 + blochCubic 1) / 2 := by
  refine ⟨by norm_num [blochCubic], by norm_num [blochCubic],
    by norm_num [blochCubic], by norm_num [blochCubic]⟩

/-! ## 42. Unruh temperature: arithmetic core -/

/-- Unruh temperature `T = ħ a / (2π c kB)`. -/
noncomputable def unruhTemp (ħ a c kB : ℝ) : ℝ := ħ * a / (2 * Real.pi * c * kB)

theorem unruhTemp_pos {ħ a c kB : ℝ}
    (hħ : 0 < ħ) (ha : 0 < a) (hc : 0 < c) (hk : 0 < kB) :
    0 < unruhTemp ħ a c kB := by
  unfold unruhTemp
  positivity

/-- KMS inverse temperature: `1 / (kB T) = 2π c / (ħ a)`, so the
imaginary-proper-time period `2π c / a` is `β ħ`.  Arithmetic only;
the KMS property of the Minkowski vacuum restricted to the Rindler
wedge is the analytic input, the named target beyond these cores. -/
theorem unruh_beta {ħ a c kB : ℝ}
    (hħ : ħ ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hk : kB ≠ 0) :
    1 / (kB * unruhTemp ħ a c kB) = 2 * Real.pi * c / (ħ * a) := by
  unfold unruhTemp
  field_simp

theorem unruhTemp_zero_accel (ħ c kB : ℝ) : unruhTemp ħ 0 c kB = 0 := by
  simp [unruhTemp]

theorem unruhTemp_double (ħ a c kB : ℝ) :
    unruhTemp ħ (2 * a) c kB = 2 * unruhTemp ħ a c kB := by
  unfold unruhTemp; ring

/-! ## 43. Jacobson thermodynamic derivation: coefficient arithmetic -/

/-- With entropy density `η = 1 / (4 ħ G)`, Jacobson's coefficient
`2π / (ħ η)` equals `8π G`.  This is the arithmetic that turns
`δQ = T δS` with the Unruh temperature into the Einstein equation
coefficient; the Clausius relation, the area law, and the
Raychaudhuri/geometric inputs are the named target beyond these cores. -/
theorem jacobson_coefficient {ħ G : ℝ} (hħ : ħ ≠ 0) (hG : G ≠ 0) :
    2 * Real.pi / (ħ * (1 / (4 * ħ * G))) = 8 * Real.pi * G := by
  field_simp
  ring

/-! ## 44. Fisher metric: flat and diverging finite families -/

/-- Binary Fisher information of `p` with derivative `p'`:
`(p')² / (p (1 - p))`. -/
noncomputable def binaryFisher (p p' : ℝ) : ℝ := p' ^ 2 / (p * (1 - p))

/-- Flat family: `p(θ) = (1 + cos θ)/2`, `p'(θ) = -sin θ / 2` gives
Fisher information identically `1` wherever `sin θ ≠ 0`. -/
theorem binaryFisher_cos (θ : ℝ) (hθ : Real.sin θ ≠ 0) :
    binaryFisher ((1 + Real.cos θ) / 2) (-Real.sin θ / 2) = 1 := by
  unfold binaryFisher
  have h : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hden : ((1 + Real.cos θ) / 2) * (1 - (1 + Real.cos θ) / 2)
      = Real.sin θ ^ 2 / 4 := by nlinarith [h]
  rw [hden]
  field_simp
  norm_num

/-- Diverging family: Bernoulli `p(θ) = θ` has Fisher information
`1 / (θ (1 - θ))`, which exceeds any bound near the endpoint.
Together with `binaryFisher_cos`: flat vs diverging is a property of
the chosen family/parametrization, not of a bare label such as
"principal series". -/
theorem binaryFisher_bernoulli (θ : ℝ) :
    binaryFisher θ 1 = 1 / (θ * (1 - θ)) := by
  simp [binaryFisher]

theorem binaryFisher_bernoulli_unbounded (C : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ C < binaryFisher θ 1 := by
  set θ : ℝ := 1 / (|C| + 4) with hθ
  have hden : (0:ℝ) < |C| + 4 := by positivity
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one hden]; linarith [abs_nonneg C]
  refine ⟨θ, hθ0, hθ1, ?_⟩
  rw [binaryFisher_bernoulli]
  have hpos : 0 < θ * (1 - θ) := by positivity
  have hle : θ * (1 - θ) ≤ θ := by nlinarith [hθ0, hθ1]
  calc C < |C| + 4 := by linarith [le_abs_self C]
    _ = 1 / θ := by rw [hθ]; field_simp
    _ ≤ 1 / (θ * (1 - θ)) := one_div_le_one_div_of_le hpos hle

/-- Principal-series label arithmetic: for `Δ = 1/2 + i s`, the
shadow `1 - Δ` is the complex conjugate and `Re Δ = 1/2`. -/
theorem principalSeries_shadow (s : ℝ) :
    1 - (1 / 2 + s * Complex.I) = starRingEnd ℂ (1 / 2 + s * Complex.I) ∧
      ((1 / 2 + s * Complex.I : ℂ)).re = 1 / 2 := by
  constructor
  · simp only [Complex.ext_iff, Complex.sub_re, Complex.add_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im,
      Complex.one_im, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    constructor <;> norm_num
  · simp

/-! ## 45. Koszul/Möbius: Euler characteristic -/

/-- Euler characteristic of the finite Koszul complex on `n` channels:
`Σ_{k=0}^n (-1)^k C(n,k) = 1` if `n = 0`, else `0`.  Exactness of
the complex for `n ≥ 1` (and its failure at `n = 0`) is already in
`main` (`MobiusKoszulOccupation`); this is the alternating-dimension
count. -/
theorem koszul_euler_characteristic (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ)) =
      if n = 0 then 1 else 0 := by
  have h := add_pow (-1 : ℤ) 1 n
  simp only [one_pow, mul_one] at h
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ite_false]
    have h0 : ((-1 : ℤ) + 1) ^ n = 0 := by
      rw [show ((-1 : ℤ) + 1) = 0 by norm_num]
      exact zero_pow hn
    rw [h0] at h
    exact h.symm

/-! ## 46. Connes spectral triple: finite commutator core -/

section FiniteCommutator

variable {n : ℕ} (lam : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℂ)

/-- Diagonal operator `D` with eigenvalues `lam`, acting on functions. -/
def diagOp (f : Fin n → ℂ) : Fin n → ℂ := fun i => (lam i : ℂ) * f i

/-- Matrix operator `a` acting on functions. -/
def matOp (f : Fin n → ℂ) : Fin n → ℂ := fun i => ∑ j, A i j * f j

/-- Commutator formula: `([D, a] f) i = Σ_j (λ_i - λ_j) A i j f j`.
In finite dimension this is automatically bounded; the content of
Connes' axiom is the infinite-dimensional case, where boundedness is
a real condition (see the falsifier below). -/
theorem commutator_diag_mat (f : Fin n → ℂ) (i : Fin n) :
    diagOp lam (matOp A f) i - matOp A (diagOp lam f) i =
      ∑ j, ((lam i : ℂ) - lam j) * A i j * f j := by
  simp only [diagOp, matOp, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Entrywise bound: each commutator entry is controlled by the
spectral spread times the entry of `a`. -/
theorem commutator_entry_bound (i j : Fin n) (C : ℝ)
    (hC : |lam i - lam j| ≤ C) :
    ‖((lam i : ℂ) - lam j) * A i j‖ ≤ C * ‖A i j‖ := by
  rw [norm_mul]
  have h1 : ‖((lam i : ℂ) - lam j)‖ = |lam i - lam j| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [h1]
  exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)

end FiniteCommutator

/-- Falsifier for naive infinite-dimensional extension: with unbounded
diagonal spectrum `λ_k = k`, spectral differences are unbounded, so
no uniform commutator bound exists for shift-type `a`.  Boundedness
of `[D, a]` must be imposed/checked, it does not come free. -/
theorem spectral_differences_unbounded :
    ¬ ∃ C : ℝ, ∀ k : ℕ, (k : ℝ) ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  exact absurd (hC k) (not_le_of_gt hk)

/-! ## 47. Tomita–Takesaki / primon: KMS-point arithmetic -/

/-- Modular factor for a prime channel at inverse temperature `β`:
`p^{-β}`.  At the Bost–Connes KMS point `β = 1` this is `1 / p`,
the factor in `σ_i(μ_p) = p^{-1} μ_p`.  The Tomita–Takesaki theorem
(modular operator, conjugation, KMS condition for the primon state)
is the analytic input, the named target beyond these cores. -/
theorem primon_kms_factor {p : ℝ} (hp : 0 < p) :
    Real.exp (-Real.log p) = 1 / p := by
  rw [Real.exp_neg, Real.exp_log hp, one_div]

/-- Dilation eigenvalue: `Δ^{i t}` on the `n`-th primon level has
modulus `1` (unitary modular flow), since `|exp(i t log n)| = 1`. -/
theorem modular_flow_unitary (t : ℝ) (n : ℕ) :
    ‖Complex.exp (t * Real.log n * Complex.I)‖ = 1 := by
  have hcast : (t : ℂ) * Real.log n * Complex.I
      = ((t * Real.log n : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hcast, Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, Real.exp_zero]

/-! ## 48. Paley–Wiener / Mellin half-line support: single-mode core -/

/-- Half-line support bound, single exponential mode: if the Mellin
variable `x ≤ 0` (support in the half-line) and `Re s ≥ 0`, then
`|exp (s x)| ≤ 1`.  This is the growth estimate behind
Paley–Wiener analyticity in a half-plane; the full theorem
(entire extension + `L²` bounds ⟺ compact support) is the named target. -/
theorem mellin_halfline_bound {s : ℂ} {x : ℝ}
    (hx : x ≤ 0) (hs : 0 ≤ s.re) :
    ‖Complex.exp (s * x)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (s * (x : ℂ)).re = s.re * x := by simp
  rw [hre]
  calc Real.exp (s.re * x) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hs hx)
      _ = 1 := Real.exp_zero

/-- Sharpness falsifier: a mode with `x > 0` is unbounded as
`Re s → ∞`, so the half-line support hypothesis cannot be dropped. -/
theorem mellin_positive_mode_unbounded {x : ℝ} (hx : 0 < x) (C : ℝ) :
    ∃ σ : ℝ, C < ‖Complex.exp ((σ : ℂ) * x)‖ := by
  obtain ⟨σ, hσ⟩ := exists_nat_gt (max C 1 / x)
  refine ⟨(σ : ℝ), ?_⟩
  rw [Complex.norm_exp]
  have hre : (((σ : ℝ) : ℂ) * (x : ℂ)).re = σ * x := by simp
  rw [hre]
  have h1 : max C 1 < σ * x := by
    have := (div_lt_iff₀ hx).mp hσ
    linarith [this]
  have h2 := Real.add_one_le_exp (σ * x)
  linarith [le_max_left C 1]

/-! ## 49. Bicommutant: finite diagonal algebra is maximal abelian -/

section DiagonalCommutant

variable {n : ℕ}

/-- If a matrix commutes with every diagonal matrix, it is diagonal.
Finite-dimensional core of "diagonal algebra is maximal abelian";
the von Neumann bicommutant theorem itself (weak closure, infinite
dimension, prime-shift algebras) is the named target beyond these cores. -/
theorem eq_diagonal_of_commute_diagonal
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ d : Fin n → ℂ,
      Matrix.diagonal d * A = A * Matrix.diagonal d)
    {i j : Fin n} (hij : i ≠ j) : A i j = 0 := by
  have h := congrFun (congrFun (hA (Pi.single i 1)) i) j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal,
    Pi.single_eq_same, Pi.single_apply] at h
  have hji : ¬ j = i := fun hji => hij hji.symm
  simp only [hji, ite_false, mul_zero, one_mul] at h
  exact h

/-- Diagonal matrices commute with each other (abelian half). -/
theorem diagonal_commute (d e : Fin n → ℂ) :
    Matrix.diagonal d * Matrix.diagonal e =
      Matrix.diagonal e * Matrix.diagonal d := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  ring

end DiagonalCommutant

/-! ## 50. Yang–Mills / Sugawara / `S₃` Laplacian: finite cores -/

/-- Sugawara central charge for `SU(3)` at level `1`:
`c = k·dim / (k + h∨) = 8 / 4 = 2`.  Arithmetic only; no statement
about the Yang–Mills mass gap, which is the named target. -/
theorem sugawara_su3_level_one : (1 * 8 : ℚ) / (1 + 3) = 2 := by norm_num

/-- Casimir ratio arithmetic already in `main` at `SU(3)`:
fundamental Casimir `(3² - 1) / (2·3) = 4/3`. -/
theorem casimir_su3_fundamental : ((3 : ℚ) ^ 2 - 1) / (2 * 3) = 4 / 3 := by
  norm_num

/-- Laplacian gap identity for `K_{3,3}`, the Cayley graph of `S₃` on
its three transpositions (even part `{a,b,c}`, odd part `{d,e,f}`):
the edge energy `Σ_{edges} (x_i - x_j)²` equals
`3 Σ x_i² + 2 (a+b+c)²` on the mean-zero subspace
`a+b+c+d+e+f = 0`, hence is `≥ 3 Σ x_i²`: spectral gap at least `3`
for this finite graph Laplacian.  This is a finite graph fact; it
implies nothing about the Yang–Mills mass gap. -/
theorem k33_laplacian_gap (a b c d e f : ℝ)
    (hmean : a + b + c + d + e + f = 0) :
    (a - d) ^ 2 + (a - e) ^ 2 + (a - f) ^ 2 +
    (b - d) ^ 2 + (b - e) ^ 2 + (b - f) ^ 2 +
    (c - d) ^ 2 + (c - e) ^ 2 + (c - f) ^ 2 =
      3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
        2 * (a + b + c) ^ 2 := by
  linear_combination -2 * (a + b + c) * hmean

theorem k33_laplacian_gap_ge (a b c d e f : ℝ)
    (hmean : a + b + c + d + e + f = 0) :
    3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) ≤
    (a - d) ^ 2 + (a - e) ^ 2 + (a - f) ^ 2 +
    (b - d) ^ 2 + (b - e) ^ 2 + (b - f) ^ 2 +
    (c - d) ^ 2 + (c - e) ^ 2 + (c - f) ^ 2 := by
  rw [k33_laplacian_gap a b c d e f hmean]
  have := sq_nonneg (a + b + c)
  linarith

#print axioms gleason_dim_two_not_affine
#print axioms unruh_beta
#print axioms jacobson_coefficient
#print axioms binaryFisher_cos
#print axioms binaryFisher_bernoulli_unbounded
#print axioms koszul_euler_characteristic
#print axioms commutator_diag_mat
#print axioms eq_diagonal_of_commute_diagonal
#print axioms k33_laplacian_gap

end GppGoogleCluster5
