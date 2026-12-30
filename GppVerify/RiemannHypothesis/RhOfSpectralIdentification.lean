import GppVerify.RiemannHypothesis.ShadowTheory
import GppVerify.RiemannHypothesis.BTSigmaSpectralTransform

/-!
# The spectral identification implies the Riemann Hypothesis: the closing composition

Two identifications must not share one name.

* **`s = Δ`, the intertwining identification (proved elsewhere in the tree).** At `d = 1` the
  shadow `Δ ↦ 1 - Δ` is Riemann's mirror `s ↦ 1 - s`, the principal series `Re Δ = 1/2` is the
  critical line, and the prime-spreading and dilation actions intertwine (`Φ C_p = U_p Φ` for
  every prime). This is known and is not a hypothesis of anything in this file.
* **The spectral identification (the hypothesis here; its construction from the primes is OPEN).**
  A shadow theory `C` with reflection positivity whose character transform and
  pairing agree with the arithmetic model's: an isomorphism of shadow theories
  `ShadowIso shadowZeta C`. By `GppShadowTheory.modelIdentification_iff_arp` the existence of such
  a pair is equivalent to `ArithmeticReflectionPositivity`, hence to RH; it carries no content
  beyond Weil positivity unless `C` is built without the zeros as input. Building `C` from the
  primes alone, so that its positivity is proved rather than assumed, is the programme's
  prime-sewn proof, and it is the work, not a result.

For such a `C`:

* `rh_of_identification` puts every nontrivial zero on `Re = 1/2`: reflection positivity
  transports across the isomorphism to the arithmetic model, and the closing theorem of
  the shadow-theory package puts every weight of a reflection-positive theory on the
  principal line.
* `riemannHypothesis_of_strip` turns the strip statement into Mathlib's `RiemannHypothesis`.

`riemannHypothesis_of_spectral_identification` is the composition of the two.
The former name `riemannHypothesis_of_s_eq_delta` is kept as a deprecated alias for
compatibility only; it named the spectral identification `s = Δ`, which the README now reserves
for the intertwining identification.

No `sorry`, no axiom.
-/

open GppShadowTheory

namespace GppShadowTheory

/-- **The spectral identification implies RH.** Let `C` be a shadow theory that is reflection
positive, and let `φ : ShadowIso shadowZeta C` be an isomorphism of shadow theories from the
arithmetic model to `C`. Then Mathlib's `RiemannHypothesis` holds. The existence of such a pair is
equivalent to `ArithmeticReflectionPositivity` (`modelIdentification_iff_arp`), and building `C`
from the primes without the zeros as input is the open construction; the hypothesis is not the
intertwining identification `s = Δ`. -/
theorem riemannHypothesis_of_spectral_identification (C : ShadowTheory)
    (hC : C.ReflectionPositive) (φ : ShadowIso shadowZeta C) : RiemannHypothesis :=
  GppBTSigmaSpectralTransform.riemannHypothesis_of_strip (rh_of_identification C hC φ)

@[deprecated riemannHypothesis_of_spectral_identification (since := "2026-12-29")]
alias riemannHypothesis_of_s_eq_delta := riemannHypothesis_of_spectral_identification

end GppShadowTheory

#print axioms GppShadowTheory.riemannHypothesis_of_spectral_identification
