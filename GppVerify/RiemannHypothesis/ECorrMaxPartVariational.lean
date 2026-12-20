import GppVerify.RiemannHypothesis.ECorrArpPositivity

/-!
# Partition maximality (MaxPart): finite pinning, and what it does not supply

Lane 21 of the `e_corr` continuation. Lane 20 named one unpriced anchor
form: for `β > 1`, `|Z_α(β)| = ζ(β)` with `Z_α(β) = Σ_n α(n) n⁻ᵝ` pins
`α ≡ 1` under complete multiplicativity and unimodularity alone, by
equality in the triangle inequality, and it is false on `M_τ`, `τ ≠ 0`
(the lane note's numerics, not part of the module: at `β = 2`,
`τ = 1`, ratio `|ζ(2 - i)| / ζ(2) ≈ 0.74821`, slope of
`log |ζ(2 - iτ)|` at `τ = 1` approximately `-0.38944`, curvature at the
centre approximately `-0.88448`). The question of this lane is whether
sewing geometry produces the two ingredients a variational reading
needs: a temperature `β`, and an extremisation rule over the flow
orbit `T_a : τ ↦ τ + a` (free energy, entropy, stability, or an RG
fixed point). The analysis is in the lane note; this module formalises
the finite pinning theorem and the exact algebraic facts that price
the variational routes.

* **Finite MaxPart pins.** For positive weights `w`, unimodular `α`,
  and a reference index `i₀` with `α i₀ = 1`, equality
  `‖∑ i ∈ s, α i * w i‖ = ∑ i ∈ s, w i` forces `α i = 1` on `s`
  (`eq_one_of_norm_sum_eq_sum`). The real-part form
  (`eq_one_of_re_sum_eq_sum`) is the same statement read through the
  deficit `∑ w i * (1 - (α i).re)`. No multiplicativity and no flow
  continuity are used: this is aggregate phase alignment, one scalar
  equation whose equality case is per-term. Strictness is the
  contrapositive (`norm_sum_lt_of_ne_one`): a single `α i ≠ 1` in the
  window makes the modulus strictly smaller than the weight sum. That
  is the finite `M₁` falsifier and it also kills the flip in any
  window containing the flipped index.
* **`β` is not load-bearing for the location.** The pinning holds for
  every choice of positive weights, in particular for
  `w n = n ^ (-β)` at every real `β` on every finite window
  (`eq_one_of_norm_sum_rpow_eq`): the extremiser's location does not
  depend on `β`. In the lane note's reading `β` changes the stiffness (the
  curvature at the centre is minus the Gibbs variance of `log n`,
  approximately `-0.88448` at `β = 2`, diverging like `-(β - 1)⁻²` at
  the pole face `β = 1` and vanishing as `β → ∞`). Producing a `β` from sewing
  geometry therefore cannot be the step that pins the centre; the
  step that pins is the extremisation rule itself, evaluated against
  a fixed reference.
* **The honest partition function is centre-blind.** The Gibbs
  partition value built from the weights and the moduli,
  `partitionValue w α = ∑ i ∈ s, w i * ‖α i‖ ^ 2`, equals `∑ w i` for
  every unimodular `α` (`partitionValue_eq_sum`), so every function
  of it — free energy, entropy, heat capacity at fixed `β` — is
  constant on the twist orbit (`thermo_of_partitionValue_const`).
  The object that does vary on the orbit is the twisted trace
  `twistedTrace w α = ∑ i ∈ s, α i * w i`, an overlap with the fixed
  untwisted reference, not the trace of a positive Gibbs operator:
  the twisted weights `α i * w i` are not positive unless `α ≡ 1`
  (`twisted_weights_pos_iff`). Extremising `|twistedTrace|` is
  therefore extremising fidelity to a reference that the extremisation
  rule itself must supply; the four-face sewing datum is covariant
  under simultaneous translation of the datum and the evaluation
  point, and the covariant orbit value is constant
  (`covariant_orbit_const`).

Controls. The flip has `α i = -1` at the prime-2 index, so strictness
applies in any window containing it (`norm_sum_lt_of_ne_one`); its
standing gate remains Item 2 continuity, and in the infinite
`β = 2` sum its ratio is `(1 - 2⁻²) / (1 + 2⁻²) = 3 / 5`, not maximal.
`F_θ` (`α(n) = n ^ θ`, `θ > 0`) is not unimodular, so the triangle
bound is unavailable; in the two-term model the second term `c * w₂`
with `c > 1` exceeds `w₂` (`fTheta_twisted_gt`, a scalar inequality);
its gate remains unitarity. In the framework's reading Davenport–Heilbronn has no
multiplicative `α`, so neither sum is defined for it; its gate
remains multiplicativity at `6`.
For `M_τ` the gate is, in the lane note's reading, the extremisation
clause: the module proves that every finite window containing a
phase `≠ 1` has modulus strictly below the weight sum
(`norm_sum_lt_of_ne_one`), and the lane note's numerics indicate that
criticality and local maximality do not pin (the orbit function
`τ ↦ |ζ(2 - iτ)|` has a local maximum near `τ ≈ 9.664` of ratio
approximately `0.732`, and near-recurrences of ratio approximately
`0.948` at `τ ≈ 480`).

Exact scope. Finite sums and scalar algebra. No infinite partition
function, no `ζ` API, no sewing operator, measure on the flow orbit,
or variational principle is constructed; the module proves that
*if* global maximality against the fixed reference is adjoined, the
centre is pinned at finite level for every `β`, and that the honest
Gibbs quantities do not vary on the orbit. Whether sewing produces
the extremisation rule is the named open joint, priced in the lane
note as an adjoined `T_a`-breaking selection, not a sewing output.
-/

namespace GppECorrMaxPart

open Finset Complex

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {α : ι → ℂ}

/-- The twisted trace: overlap of the twist `α` with the fixed
untwisted reference at weights `w`. This is the finite model of
`Z_α(β) = Σ_n α(n) n⁻ᵝ`. -/
noncomputable def twistedTrace (s : Finset ι) (w : ι → ℝ) (α : ι → ℂ) : ℂ :=
  ∑ i ∈ s, α i * (w i : ℂ)

/-- The honest Gibbs partition value: weights times moduli squared.
This is the finite model of `Tr e⁻ᵝᴴ = ζ(β)`, which does not see the
twist. -/
noncomputable def partitionValue (s : Finset ι) (w : ι → ℝ) (α : ι → ℂ) : ℝ :=
  ∑ i ∈ s, w i * ‖α i‖ ^ 2

/-- A unimodular complex number with real part `1` is `1`. -/
theorem eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (hz : ‖z‖ = 1)
    (hre : z.re = 1) : z = 1 := by
  have him : z.im = 0 := by
    have h : |z.re| = ‖z‖ := by rw [hre, hz]; norm_num
    exact Complex.abs_re_eq_norm.mp h
  exact Complex.ext hre him

/-- Real-part MaxPart: if the real part of the twisted trace attains
the full weight sum, every phase in the window is `1`. The deficit
`∑ w i * (1 - (α i).re)` is a sum of nonnegative terms. -/
theorem eq_one_of_re_sum_eq_sum (hw : ∀ i ∈ s, 0 < w i)
    (hα : ∀ i ∈ s, ‖α i‖ = 1)
    (h : (twistedTrace s w α).re = ∑ i ∈ s, w i) :
    ∀ i ∈ s, α i = 1 := by
  have hre : (twistedTrace s w α).re = ∑ i ∈ s, w i * (α i).re := by
    rw [twistedTrace, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_comm]
  have hdef : ∑ i ∈ s, w i * (1 - (α i).re) = 0 := by
    rw [Finset.sum_congr rfl (g := fun i => w i - w i * (α i).re)
      (fun i _ => by ring), Finset.sum_sub_distrib, ← hre, h, sub_self]
  have hterm : ∀ i ∈ s, w i * (1 - (α i).re) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i hi => by
      apply mul_nonneg (le_of_lt (hw i hi))
      have hle : (α i).re ≤ ‖α i‖ := Complex.re_le_norm _
      rw [hα i hi] at hle
      linarith).mp hdef
  intro i hi
  have hre1 : (α i).re = 1 := by
    have := hterm i hi
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (ne_of_gt (hw i hi))
    · linarith
  exact eq_one_of_norm_eq_one_of_re_eq_one (hα i hi) hre1

/-- Finite MaxPart pinning: equality of the modulus of the twisted
trace with the weight sum, with the phase fixed to `1` at a reference
index in the window, forces every phase in the window to `1`. No
multiplicativity and no continuity are used. -/
theorem eq_one_of_norm_sum_eq_sum (hw : ∀ i ∈ s, 0 < w i)
    (hα : ∀ i ∈ s, ‖α i‖ = 1) {i₀ : ι} (hi₀ : i₀ ∈ s) (h0 : α i₀ = 1)
    (h : ‖twistedTrace s w α‖ = ∑ i ∈ s, w i) :
    ∀ i ∈ s, α i = 1 := by
  set W : ℝ := ∑ i ∈ s, w i with hW
  have hWpos : 0 < W :=
    Finset.sum_pos hw ⟨i₀, hi₀⟩
  set S : ℂ := twistedTrace s w α with hS
  -- Rotate by the argument of `S`: the rotated trace is real and maximal.
  set u : ℂ := S / (W : ℂ) with hu
  have hu_norm : ‖u‖ = 1 := by
    rw [hu, norm_div, h]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos, ne_of_gt hWpos]
  have hrot_re : (twistedTrace s w (fun i => (starRingEnd ℂ) u * α i)).re
      = ∑ i ∈ s, w i := by
    have hsum : twistedTrace s w (fun i => (starRingEnd ℂ) u * α i)
        = (starRingEnd ℂ) u * S := by
      rw [twistedTrace, hS, twistedTrace, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have hconj : (starRingEnd ℂ) u * S = (W : ℂ) := by
      have hnorm : (starRingEnd ℂ) S * S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul' S]
        simp
      calc (starRingEnd ℂ) u * S
          = ((starRingEnd ℂ) S * S) / (W : ℂ) := by
            rw [hu, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div]
        _ = ((‖S‖ ^ 2 : ℝ) : ℂ) / (W : ℂ) := by rw [hnorm]
        _ = (W : ℂ) := by
            rw [h]
            push_cast
            rw [sq, mul_div_cancel_left₀ _
              (Complex.ofReal_ne_zero.mpr (ne_of_gt hWpos))]
    rw [hconj]
    simp only [Complex.ofReal_re]
    exact hW
  have hrot := eq_one_of_re_sum_eq_sum (s := s) (w := w)
    (α := fun i => (starRingEnd ℂ) u * α i) hw
    (fun i hi => by
      rw [norm_mul, Complex.norm_conj, hu_norm, hα i hi, mul_one]) hrot_re
  have hu1 : (starRingEnd ℂ) u = 1 := by
    have := hrot i₀ hi₀
    rw [h0, mul_one] at this
    exact this
  intro i hi
  have := hrot i hi
  rw [hu1, one_mul] at this
  exact this

/-- The modulus of the twisted trace never exceeds the weight sum
(the triangle bound behind MaxPart). -/
theorem norm_twistedTrace_le_sum (hw : ∀ i ∈ s, 0 < w i)
    (hα : ∀ i ∈ s, ‖α i‖ = 1) :
    ‖twistedTrace s w α‖ ≤ ∑ i ∈ s, w i := by
  calc ‖twistedTrace s w α‖
      ≤ ∑ i ∈ s, ‖α i * (w i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, w i := by
        exact Finset.sum_congr rfl fun i hi => by
          rw [norm_mul, hα i hi, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hw i hi), one_mul]

/-- Strictness: one phase different from `1` in the window makes the
modulus strictly smaller than the weight sum. This is the finite
`M₁` falsifier, and it kills the flip in any window containing the
flipped index. -/
theorem norm_sum_lt_of_ne_one (hw : ∀ i ∈ s, 0 < w i)
    (hα : ∀ i ∈ s, ‖α i‖ = 1) {i₀ i₁ : ι} (hi₀ : i₀ ∈ s) (h0 : α i₀ = 1)
    (hi₁ : i₁ ∈ s) (h1 : α i₁ ≠ 1) :
    ‖twistedTrace s w α‖ < ∑ i ∈ s, w i := by
  rcases lt_or_eq_of_le (norm_twistedTrace_le_sum hw hα) with hlt | heq
  · exact hlt
  · exact absurd (eq_one_of_norm_sum_eq_sum hw hα hi₀ h0 heq i₁ hi₁) h1

/-- `β`-independence of the extremiser location: for the weights
`w n = n ^ (-β)` at any real `β`, equality on any finite window
`[1, N]` forces every phase in the window to `1`. The temperature
changes the stiffness of the orbit function, not where its global
maximum sits; producing `β` is not the pinning step. -/
theorem eq_one_of_norm_sum_rpow_eq {β : ℝ} {N : ℕ} {α : ℕ → ℂ} (hN : 1 ≤ N)
    (hα : ∀ n ∈ Finset.Icc 1 N, ‖α n‖ = 1) (h0 : α 1 = 1)
    (h : ‖twistedTrace (Finset.Icc 1 N) (fun n => (n : ℝ) ^ (-β)) α‖
      = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-β)) :
    ∀ n ∈ Finset.Icc 1 N, α n = 1 := by
  apply eq_one_of_norm_sum_eq_sum _ hα _ h0 h
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn.1) _
  · rw [Finset.mem_Icc]
    exact ⟨le_refl 1, hN⟩

/-- The honest Gibbs partition value is centre-blind: it equals the
weight sum for every unimodular twist. -/
theorem partitionValue_eq_sum (hα : ∀ i ∈ s, ‖α i‖ = 1) :
    partitionValue s w α = ∑ i ∈ s, w i := by
  rw [partitionValue]
  exact Finset.sum_congr rfl fun i hi => by rw [hα i hi]; norm_num

/-- Every thermodynamic quantity that is a function of the partition
value alone (free energy, entropy, heat capacity at fixed `β`) is
constant on the twist orbit. Extremising it cannot select a centre. -/
theorem thermo_of_partitionValue_const {α' : ι → ℂ} (F : ℝ → ℝ)
    (hα : ∀ i ∈ s, ‖α i‖ = 1) (hα' : ∀ i ∈ s, ‖α' i‖ = 1) :
    F (partitionValue s w α) = F (partitionValue s w α') := by
  rw [partitionValue_eq_sum hα, partitionValue_eq_sum hα']

/-- The twisted weights are positive real exactly when the twist is
trivial: the twisted trace is the partition function of a positive
Gibbs operator only at `α ≡ 1`. Away from the centre it is an overlap
with the fixed reference, not a free energy. -/
theorem twisted_weights_pos_iff (hw : ∀ i ∈ s, 0 < w i)
    (hα : ∀ i ∈ s, ‖α i‖ = 1) :
    (∀ i ∈ s, ∃ r : ℝ, 0 < r ∧ α i * (w i : ℂ) = (r : ℂ))
      ↔ ∀ i ∈ s, α i = 1 := by
  constructor
  · intro h i hi
    obtain ⟨r, hr, hri⟩ := h i hi
    have hnorm : r = w i := by
      have := congrArg (‖·‖) hri
      rw [norm_mul, hα i hi, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hw i hi), abs_of_pos hr,
        one_mul] at this
      exact this.symm
    have : α i * (w i : ℂ) = (w i : ℂ) := by rw [hri, hnorm]
    have hw0 : (w i : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (hw i hi))
    exact (mul_eq_right₀ hw0).mp this
  · intro h i hi
    exact ⟨w i, hw i hi, by rw [h i hi, one_mul]⟩

/-- Covariance model: if the evaluation point is translated together
with the datum, the orbit value is constant (the identity
`F ((τ + a) - a) = F τ`). In the lane note's reading extremisation
breaks the translation covariance `T_a` exactly by fixing the
reference. -/
theorem covariant_orbit_const (F : ℝ → ℂ) (τ a : ℝ) :
    F ((τ + a) - a) = F τ := by
  ring_nf

/-- `F_θ` control, two-term model: a real coefficient `c > 1` at the
second index (the `F_θ` coefficient `2 ^ θ`, `θ > 0`) makes the
two-term sum `w₁ + c * w₂` exceed `w₁ + w₂`. The statement is the
scalar inequality; the triangle bound, hence MaxPart, is stated under
unimodularity, and `F_θ`'s gate is unitarity. -/
theorem fTheta_twisted_gt {c w₁ w₂ : ℝ} (hc : 1 < c)
    (hw₂ : 0 < w₂) :
    w₁ + w₂ < w₁ + c * w₂ := by
  have : w₂ < c * w₂ := by
    calc w₂ = 1 * w₂ := (one_mul w₂).symm
      _ < c * w₂ := by exact mul_lt_mul_of_pos_right hc hw₂
  linarith

/-- Package: finite MaxPart pinning, strictness away from the centre,
`β`-independence of the location, centre-blindness of the honest
partition value, and positivity of the twisted weights exactly at
the trivial twist. -/
theorem maxPart_variational_package :
    (∀ {s : Finset ℕ} {w : ℕ → ℝ} {α : ℕ → ℂ},
      (∀ i ∈ s, 0 < w i) → (∀ i ∈ s, ‖α i‖ = 1) →
      1 ∈ s → α 1 = 1 →
      ‖twistedTrace s w α‖ = ∑ i ∈ s, w i → ∀ i ∈ s, α i = 1) ∧
    (∀ {β : ℝ} {N : ℕ} {α : ℕ → ℂ}, 1 ≤ N →
      (∀ n ∈ Finset.Icc 1 N, ‖α n‖ = 1) → α 1 = 1 →
      ‖twistedTrace (Finset.Icc 1 N) (fun n => (n : ℝ) ^ (-β)) α‖
        = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-β) →
      ∀ n ∈ Finset.Icc 1 N, α n = 1) ∧
    (∀ {s : Finset ℕ} {w : ℕ → ℝ} {α : ℕ → ℂ},
      (∀ i ∈ s, ‖α i‖ = 1) → partitionValue s w α = ∑ i ∈ s, w i) := by
  refine ⟨fun hw hα hi₀ h0 h => eq_one_of_norm_sum_eq_sum hw hα hi₀ h0 h,
    fun hN hα h0 h => eq_one_of_norm_sum_rpow_eq hN hα h0 h,
    fun hα => partitionValue_eq_sum hα⟩

end GppECorrMaxPart
#print axioms GppECorrMaxPart.eq_one_of_norm_eq_one_of_re_eq_one
#print axioms GppECorrMaxPart.eq_one_of_re_sum_eq_sum
#print axioms GppECorrMaxPart.eq_one_of_norm_sum_eq_sum
#print axioms GppECorrMaxPart.norm_twistedTrace_le_sum
#print axioms GppECorrMaxPart.norm_sum_lt_of_ne_one
#print axioms GppECorrMaxPart.eq_one_of_norm_sum_rpow_eq
#print axioms GppECorrMaxPart.partitionValue_eq_sum
#print axioms GppECorrMaxPart.thermo_of_partitionValue_const
#print axioms GppECorrMaxPart.twisted_weights_pos_iff
#print axioms GppECorrMaxPart.covariant_orbit_const
#print axioms GppECorrMaxPart.fTheta_twisted_gt
#print axioms GppECorrMaxPart.maxPart_variational_package
