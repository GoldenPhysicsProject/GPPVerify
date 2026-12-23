# Twistor version map — 2026-12-23

Daniel's direction: "And if our shit isn't all in twistor theory i want a
twistor theory version working with the googly correction."

Audit base: GPPVerify `origin/main` 82c02803, 1,908 modules, 345 of them
in `GppVerify/CelestialHolography/`. Counts below are firsthand content
searches over the tree at that head.

## Verdict in one line

The geometry is already twistor theory; the arithmetic is not. The
proved finite spine lives in tagged PT/PT* incidence, ambitwistor
contact algebra, and SD/ASD exchange. The s = Δ statement about ζ, its
zeros, the primes, and the e_corr/sewing operator is stated in
celestial/Mellin/number-theoretic language only.

## Already in twistor language (proved, finite scope)

- 96 modules mention twistor, 29 ambitwistor, 47 Penrose, 90 googly,
  47 helicity, 38 contact, 22 sky (tree-wide content counts).
- `TaggedAmbitwistorParity` — PT and PT* as distinct tagged types,
  incidence Z·W = 0, factor exchange involutive, projections preserved.
  Explicitly does not claim the exchange is already physical CPT.
- `AmbitwistorContactExchange` — exchange negates Θ = Z·dW − W·dZ,
  preserves the contact hyperplane distribution.
- `AmbitwistorContactNeutralCone` — rank-four screen H = L₋ ⊕ L₊,
  Levi form, neutral q(X,Y) = 2X·Y, null cone X·Y = 0, halves exchange.
- `AmbitwistorContactRaySlice` — polarized slice Levi = Wronskian,
  exchange descends to (x,p) ↦ (p,x) (rayReciprocal action).
- `GooglyAntiunitaryExchange` — conjugation + orientation reversal on
  ∧²ℂ⁴, anti-linear involution, anticommutes with Hodge star,
  SD ↔ ASD, Plücker quadric preserved.
- `EinsteinChiralCurvatureBlocks` — orientation reversal exchanges
  diagonal Weyl blocks, mixed-block vanishing preserved.
- `GooglyGeometryIntertwinerSpine` — finite intertwiner spine at a
  point: Fourier support = annihilator incidence = epsilon-dual
  Plücker plane = Clifford kernel; compositions −Q_Klein·id.
- `SkyEinsteinIntrinsicSpine`, `SkyProjectiveEinsteinCriterion`,
  `NSFSchwarzianEinsteinBridge`, `EinsteinNullRaySL2Geometry` — sky /
  null-ray / Schwarzian finite algebra.
- `NonlinearGooglyClosure` — conditional closure: hypotheses are the
  content, stated as such.
- `CelestialShadowHelicity` — shadow (Δ,J) ↦ (2−Δ,−J) label algebra;
  explicitly does not assert Penrose–Ward sheaf identification.
- `TwistorGoogly` — legacy file, honestly demoted: open stubs, not a
  resolution.

## Celestial/Mellin/arithmetic only (not twistor-stated)

Content-count cross-check (modules mentioning X, of which mention
twistor/ambitwistor/Penrose):

- shadow / 1−s: 286 modules, 15 twistor-word.
- principal series: 152, 6 twistor-word.
- e_corr / sewing: 131, 1 twistor-word.
- zeta zeros: 180, 0 twistor-word.
- primes: 524, 6 twistor-word.
- Mellin: 115, 4 twistor-word.

So: s = Δ as arithmetic, zeros on the line, prime side, sewing
operator, Weil/Q_lag positivity — none of it is currently stated as
twistor geometry. It is celestial representation theory plus analytic
number theory. That is the gap Daniel named.

## Newly translated (this branch)

`GppVerify/CelestialHolography/TwistorVersionGooglyCorrection.lean`
(namespace `GppTwistorVersionGooglyCorrection`):

- `Sector` — `plusLeftPlus` (+ left +, PT side) and `minusRightMinus`
  (− right −, PT* side), neither defined from the other;
  `Sector.sheetExchange` = 𝔱, involutive, no fixed sector, parity sign
  flips. No fixed sector is the exact point where 𝔱 differs from
  Wigner T (helicity-preserving, within one sheet).
- `TwistorLabel` (Δ, J) at d = 2; `googlyCorrection` (Δ,J) ↦ (2−Δ,−J),
  involutive, graviton/gauge helicity flips, principal-series correction
  = conjugation; `sOf` = Δ/2 with `sOf (correction l) = 1 − sOf l` and
  Re Δ = 1 ↔ Re s = 1/2 — the label bridge between the twistor ruler
  and the s = Δ ruler, asserting nothing about ζ itself.
- `toWeights_googlyCorrection` — twistor correction = celestial shadow
  on (h, h̄). One operator, two languages, proved equal.
- Parent projections `plusProjection`/`minusProjection` from ambitwistor
  incidence; both surjective (each sector complete on its own side);
  `minus_not_determined_by_plus` and `plus_not_determined_by_minus` —
  neither sector is a function of the other. This is the googly
  correction as a theorem: one PT alone cannot supply the partner;
  the parent carries both.
- Contact compatibility: correction negates contact potential,
  preserves neutral form and contact-null cone, pure sector directions
  null, descends to ray reciprocal on polarized slices.
- Mode level: SD ↔ ASD, anti-linear involution, Plücker preserved;
  Einstein block form preserved under orientation reversal.
- `twistor_version_googly_correction` — assembled statement.

## Still open / external, named exactly

1. Curved ambitwistor manifold, contact bundle, sky family as geometric
   objects: not in tree. Sky–contact intertwiner remains a stated
   target (v10 paper §8 conjecture), the remaining theorem.
2. Penrose–Ward sheaf-cohomology identification of label sectors with
   nonlinear SD/ASD bundles: external (LeBrun reconstruction; Witten /
   Isenberg–Yasskin–Green ambitwistor Yang–Mills), cited, not reproved.
3. Strict single-PT googly form: open. Proved here is the
   nonchiral-parent form.
4. Arithmetic crossing: no twistor statement of ζ, zeros, primes, or
   e_corr exists yet. The label bridge (Δ = 2s, correction = shadow =
   s ↦ 1−s) is exact and is where a twistor arithmetic would have to
   attach; attaching it is the remaining construction.
5. Operator identification shadow = sheet exchange at the boundary:
   hypothesis in the paper; here the label, sector, contact, and mode
   actions are proved to agree in form, which is the finite content of
   that identification, not the boundary operator theorem.

## Gates

- `scripts/wire_root.py`: wired 1 import.
- `scripts/check_import_graph.py`: 1,909 modules on disk, 1,909 imported.
- Compile receipt: branch CI Build check by name (see PR / branch
  `turbo/twistor-version-googly`). Not merged; Turbo audit first.
