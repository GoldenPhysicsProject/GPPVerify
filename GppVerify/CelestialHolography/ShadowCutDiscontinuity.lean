import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Shadow cut and discontinuity: precise propositions and their algebra

Stub-campaign module (2026-12-24) for two `open_…` stubs in
`ShadowDiscontinuity.lean`:

* `open_celestial_amplitude_has_cut`;
* `open_shadow_discontinuity`.

Classification: **(c) core conjecture / identification** for both, as
statements about the physical celestial amplitude.  No celestial amplitude
`A : ℂ → ℂ` is defined in this tree (or in Mathlib), so neither stub can be
proved or refuted as written; what *can* be done — and is done here — is to
replace the informal wording with exact propositions about an arbitrary
candidate amplitude, prove the relations between them, and exhibit both a
function with a genuine jump discontinuity and the theorem that a
continuous candidate has none.  The remaining obstruction is then stated
exactly: exhibit the physical amplitude and prove `CelestialAmplitudeHasCut`
resp. `ShadowDiscontinuityEq` for it.

Definitions.  For `f : ℂ → ℂ`, a real point `x` and `ε > 0`, the
finite-`ε` discontinuity across the real axis is
`discAt f x ε = f (x + iε) - f (x - iε)`.  A *jump* at `x` is a nonzero
limit of `discAt f x ε` as `ε → 0⁺`.  The limit formulation matters: the
bare finite-`ε` difference is nonzero even for `f z = z`, which has no cut;
the limit correctly gives `0` there (`continuous_no_jump` below).
-/

namespace GppShadowCut

open Filter Topology

/-- Finite-`ε` discontinuity of `f` across the real axis at `x`:
`f (x + iε) - f (x - iε)`. -/
def discAt (f : ℂ → ℂ) (x ε : ℝ) : ℂ :=
  f ((x : ℂ) + Complex.I * (ε : ℂ)) - f ((x : ℂ) - Complex.I * (ε : ℂ))

/-- `f` has a jump discontinuity of size `L ≠ 0` across the real axis at
`x`: the finite-`ε` discontinuity tends to `L` as `ε → 0⁺`. -/
def HasJump (f : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun ε => discAt f x ε) (𝓝[>] 0) (𝓝 L)

/-- **The celestial-amplitude-has-cut claim, as a precise proposition**
about a candidate amplitude `A`: `A` has a jump discontinuity somewhere on
the shadow line (the real axis in the `Δ`-plane picture).  The stub
`open_celestial_amplitude_has_cut` is the assertion that this holds for the
physical celestial amplitude; that amplitude is not defined in the tree, so
the stub stays open with this as its exact statement. -/
def CelestialAmplitudeHasCut (A : ℂ → ℂ) : Prop :=
  ∃ x : ℝ, HasJump A x

/-- **The shadow-discontinuity claim, as a precise proposition**: the jump
of the candidate amplitude `A` at every real point `x` equals the candidate
loop integrand `loop x`, in the limit sense.  The stub
`open_shadow_discontinuity` is this assertion for the physical amplitude
and loop integrand, neither of which is defined in the tree. -/
def ShadowDiscontinuityEq (A : ℂ → ℂ) (loop : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, Tendsto (fun ε => discAt A x ε) (𝓝[>] 0) (𝓝 (loop x))

/-! ## Algebra of the finite-`ε` discontinuity -/

/-- Discontinuity is additive in the function. -/
theorem discAt_add (f g : ℂ → ℂ) (x ε : ℝ) :
    discAt (fun z => f z + g z) x ε = discAt f x ε + discAt g x ε := by
  simp only [discAt]
  ring

/-- Discontinuity is homogeneous under complex scaling. -/
theorem discAt_smul (c : ℂ) (f : ℂ → ℂ) (x ε : ℝ) :
    discAt (fun z => c * f z) x ε = c * discAt f x ε := by
  simp only [discAt]
  ring

/-- A constant function has no discontinuity at any `ε`. -/
theorem discAt_const (c : ℂ) (x ε : ℝ) :
    discAt (fun _ => c) x ε = 0 := by
  simp [discAt]

/-- **Schwarz-reflection form of the discontinuity.**  If `f` satisfies the
reflection identity `f (conj z) = conj (f z)` — the reality condition a
celestial amplitude is expected to obey — then the finite-`ε` discontinuity
is purely imaginary and equals `2i · Im f (x + iε)`.  This is the rigorous
form of the `Disc f = 2i Im f` formula quoted in `ShadowDiscontinuity.lean`,
with the reflection hypothesis made explicit: without it the formula is
false in general. -/
theorem discAt_eq_two_i_im_of_reflection {f : ℂ → ℂ}
    (hrefl : ∀ z : ℂ, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (x ε : ℝ) :
    discAt f x ε =
      2 * Complex.I * (f ((x : ℂ) + Complex.I * (ε : ℂ))).im := by
  have hconj : (x : ℂ) - Complex.I * (ε : ℂ) =
      starRingEnd ℂ ((x : ℂ) + Complex.I * (ε : ℂ)) := by
    simp [Complex.ext_iff]
  unfold discAt
  rw [hconj, hrefl]
  set w := f ((x : ℂ) + Complex.I * (ε : ℂ)) with hw
  apply Complex.ext <;>
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im] <;> ring

/-! ## Jumps: continuity excludes them, and they do occur -/

/-- **A continuous candidate amplitude has no jump anywhere.**  Hence
`CelestialAmplitudeHasCut A` forces `A` to be discontinuous at some real
point: the cut claim is a genuine singularity claim, not a formality that
every reasonable amplitude satisfies automatically. -/
theorem continuous_no_jump {f : ℂ → ℂ} (hf : Continuous f) (x : ℝ) :
    ¬ HasJump f x := by
  rintro ⟨L, hL, hlim⟩
  have hlim0 : Tendsto (fun ε => discAt f x ε) (𝓝[>] 0) (𝓝 0) := by
    have hplus : Tendsto (fun ε : ℝ => f ((x : ℂ) + Complex.I * (ε : ℂ)))
        (𝓝[>] 0) (𝓝 (f (x : ℂ))) := by
      apply Tendsto.comp (hf.tendsto (x : ℂ))
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      have : Continuous fun ε : ℝ => (x : ℂ) + Complex.I * (ε : ℂ) := by
        fun_prop
      simpa using (this.tendsto 0)
    have hminus : Tendsto (fun ε : ℝ => f ((x : ℂ) - Complex.I * (ε : ℂ)))
        (𝓝[>] 0) (𝓝 (f (x : ℂ))) := by
      apply Tendsto.comp (hf.tendsto (x : ℂ))
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      have : Continuous fun ε : ℝ => (x : ℂ) - Complex.I * (ε : ℂ) := by
        fun_prop
      simpa using (this.tendsto 0)
    have := hplus.sub hminus
    simpa [discAt] using this
  exact hL (tendsto_nhds_unique hlim hlim0)

/-- The sign-of-imaginary-part function: the simplest function with a jump
across the whole real axis.  It is not analytic and is not proposed as an
amplitude; its role is to prove `CelestialAmplitudeHasCut` is satisfiable,
i.e. the proposition has content in both directions. -/
noncomputable def signIm (z : ℂ) : ℂ :=
  if 0 < z.im then 1 else if z.im < 0 then -1 else 0

/-- `signIm` has jump `2` at every real point: for `ε > 0`,
`discAt signIm x ε = 1 - (-1) = 2` identically, so the limit is `2 ≠ 0`. -/
theorem signIm_hasJump (x : ℝ) : HasJump signIm x := by
  refine ⟨2, by norm_num, ?_⟩
  have hev : (fun ε => discAt signIm x ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ => (2 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_Ioi] at hε
    have him1 : ((x : ℂ) + Complex.I * (ε : ℂ)).im = ε := by simp
    have him2 : ((x : ℂ) - Complex.I * (ε : ℂ)).im = -ε := by simp
    have hneg : ¬ (0 : ℝ) < -ε := by linarith
    have hneg' : -ε < (0 : ℝ) := by linarith
    simp [discAt, signIm, him1, him2, hε, hneg, hneg']
    norm_num
  exact tendsto_const_nhds.congr' hev.symm

/-- Hence `CelestialAmplitudeHasCut` is satisfiable. -/
theorem celestialAmplitudeHasCut_satisfiable :
    CelestialAmplitudeHasCut signIm :=
  ⟨0, signIm_hasJump 0⟩

/-- And it is falsifiable: no continuous function satisfies it.  Together
with satisfiability this pins the proposition as a real dichotomy about a
candidate amplitude, which is what the open stub needs. -/
theorem celestialAmplitudeHasCut_not_continuous {A : ℂ → ℂ}
    (hA : CelestialAmplitudeHasCut A) : ¬ Continuous A := by
  obtain ⟨x, hx⟩ := hA
  intro hcont
  exact continuous_no_jump hcont x hx

/-! ## Relations between the two open claims -/

/-- **Shadow discontinuity with a nonzero loop integrand implies the cut.**
If `ShadowDiscontinuityEq A loop` holds and `loop x ≠ 0` at some point,
then `A` has a jump at `x`, hence `CelestialAmplitudeHasCut A`.  So the
shadow-discontinuity identification is strictly stronger than the cut
claim wherever the loop integrand does not vanish: proving the
identification would discharge the cut stub, and refuting the cut would
refute the identification. -/
theorem hasCut_of_shadowDiscontinuityEq {A : ℂ → ℂ} {loop : ℝ → ℂ}
    (h : ShadowDiscontinuityEq A loop) {x : ℝ} (hx : loop x ≠ 0) :
    CelestialAmplitudeHasCut A :=
  ⟨x, loop x, hx, h x⟩

/-- **A continuous amplitude forces the loop integrand to vanish** under
the shadow-discontinuity identification.  Contrapositive form of the
previous theorem and a concrete falsifier: any nonzero value of the loop
integrand, together with the identification, certifies a genuine
discontinuity of the amplitude. -/
theorem loop_eq_zero_of_continuous {A : ℂ → ℂ} {loop : ℝ → ℂ}
    (h : ShadowDiscontinuityEq A loop) (hA : Continuous A) (x : ℝ) :
    loop x = 0 := by
  by_contra hx
  exact celestialAmplitudeHasCut_not_continuous
    (hasCut_of_shadowDiscontinuityEq h hx) hA

/-- The identification determines the loop integrand uniquely: two
candidates satisfying `ShadowDiscontinuityEq` for the same amplitude agree
everywhere.  (Uniqueness of limits; the identification, if true, leaves no
freedom in what the loop integrand is.) -/
theorem shadowDiscontinuityEq_unique {A : ℂ → ℂ} {loop₁ loop₂ : ℝ → ℂ}
    (h₁ : ShadowDiscontinuityEq A loop₁)
    (h₂ : ShadowDiscontinuityEq A loop₂) :
    loop₁ = loop₂ := by
  funext x
  exact tendsto_nhds_unique (h₁ x) (h₂ x)

end GppShadowCut

#print axioms GppShadowCut.continuous_no_jump
#print axioms GppShadowCut.hasCut_of_shadowDiscontinuityEq
#print axioms GppShadowCut.discAt_eq_two_i_im_of_reflection
