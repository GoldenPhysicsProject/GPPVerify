import GppVerify.RiemannHypothesis.ShadowTheory
import GppVerify.RiemannHypothesis.BTSigmaSpectralTransform

/-!
# `s = Δ` implies the Riemann Hypothesis: the closing composition

The arithmetic model `shadowZeta` is the shadow theory whose weights are the nontrivial
zeros of `ζ`. A shadow theory `C` with reflection positivity whose character transform and
pairing agree with the arithmetic model's — an isomorphism of shadow theories
`ShadowIso shadowZeta C` — is the identification of the arithmetic spectral datum with a
theory whose dimensions are the conformal dimensions `Δ`. For such a `C`:

* `rh_of_identification` puts every nontrivial zero on `Re = 1/2`: reflection positivity
  transports across the isomorphism to the arithmetic model, and the closing theorem of
  the shadow-theory package puts every weight of a reflection-positive theory on the
  principal line.
* `riemannHypothesis_of_strip` turns the strip statement into Mathlib's
  `RiemannHypothesis`.

`riemannHypothesis_of_s_eq_delta` is the composition of the two: the identification,
stated as the pair `(C, φ)` with `C` reflection positive, gives `RiemannHypothesis`.

No `sorry`, no axiom.
-/

open GppShadowTheory

namespace GppShadowTheory

/-- **`s = Δ` implies RH.** Let `C` be a shadow theory that is reflection positive, and
let `φ : ShadowIso shadowZeta C` be an isomorphism of shadow theories from the arithmetic
model to `C`. Then Mathlib's `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_s_eq_delta (C : ShadowTheory) (hC : C.ReflectionPositive)
    (φ : ShadowIso shadowZeta C) : RiemannHypothesis :=
  GppBTSigmaSpectralTransform.riemannHypothesis_of_strip (rh_of_identification C hC φ)

end GppShadowTheory

#print axioms GppShadowTheory.riemannHypothesis_of_s_eq_delta
