# GPPVerify

[![Build](https://github.com/GoldenPhysicsProject/GPPVerify/actions/workflows/build.yml/badge.svg)](https://github.com/GoldenPhysicsProject/GPPVerify/actions/workflows/build.yml) [![Blueprint](https://github.com/GoldenPhysicsProject/GPPVerify/actions/workflows/blueprint.yml/badge.svg)](https://github.com/GoldenPhysicsProject/GPPVerify/actions/workflows/blueprint.yml) [![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE) [![Site](https://img.shields.io/badge/site-lean.goldenphysics.org-gold.svg)](https://lean.goldenphysics.org)

The Golden Physics Project's Lean 4 + Mathlib library: **2,059 modules, 16,017
kernel-checked theorems, 0 sorries, 0 custom axioms.** Every merge to `main` is gated
on the full `lake build`; the only axioms in the tree are Lean's three standard ones
(propext, Classical.choice, Quot.sound).

Contributions, corrections, and independent audits are welcome: see [CONTRIBUTING.md](CONTRIBUTING.md). Open stubs are listed below and are the current work queue.

## Quick audit

| | |
|---|---|
| Toolchain | Lean `v4.35.0` (`lean-toolchain`) + Mathlib (pinned in `lakefile.toml`) |
| Scale | 2,059 modules · 16,017 kernel-checked theorems · 0 sorries · 0 custom axioms · 31 named `open_…` stubs |
| Verify | `lake exe cache get && lake build`, then `lake env lean scripts/check_axioms.lean` (`#print axioms` on the flagship theorems) |
| Counts | `python3 scripts/sync_published_counts.py` recomputes every published count from the tree and fails on drift |
| Site | https://lean.goldenphysics.org — plain-language overview, live counts, blueprint |

Three entry points, each a single file:

1. [`GppVerify/RiemannHypothesis/RhOfSpectralIdentification.lean`](GppVerify/RiemannHypothesis/RhOfSpectralIdentification.lean) — `riemannHypothesis_of_spectral_identification`: the spectral identification (a shadow isomorphism with reflection positivity; its existence is equivalent to `ArithmeticReflectionPositivity` by `modelIdentification_iff_arp`, and building it from the primes without the zeros as input is the open construction; distinct from the intertwining identification s = Δ) implies Mathlib's `RiemannHypothesis`, with its own `#print axioms` at the foot of the file.
2. [`GppVerify/StandardModel/HalfFlipProposition.lean`](GppVerify/StandardModel/HalfFlipProposition.lean) — the half-flip: shadow reversal of celestial spin, paired-transpose trace invariance, and no-enactment, each axiom-audited in-file.
3. The open-stub ledger below — every result the library does **not** yet have, named.

Grouped stub issues: [#903 celestial / twistor](https://github.com/GoldenPhysicsProject/GPPVerify/issues/903) · [#904 gravity / quantum foundations](https://github.com/GoldenPhysicsProject/GPPVerify/issues/904) · [#905 number theory](https://github.com/GoldenPhysicsProject/GPPVerify/issues/905) · [#906 RH / spectral](https://github.com/GoldenPhysicsProject/GPPVerify/issues/906). Questions and discussion: [Discussions](https://github.com/GoldenPhysicsProject/GPPVerify/discussions). Try it in the browser: open this repo in a Codespace — the [devcontainer](.devcontainer/devcontainer.json) installs Lean and fetches the Mathlib cache.

### The 31 open stubs, grouped

A stub is `theorem open_… : True := trivial`: it asserts nothing, carries a doc
comment naming the exact mathematics that will fill it, and is retired by proving
it. The count is CI-gated (`scripts/check_stub_naming.py`); this table is the same
ledger grouped by where the work sits.

| Area | Stubs |
|---|---|
| Celestial / twistor | `open_bost_connes_celestial_restriction`, `open_capper_duff_one_loop`, `open_adler_bardeen_nonrenorm`, `open_celestial_amplitude_has_cut`, `open_shadow_discontinuity`, `open_penrose_correspondence`, `open_penrose_ward_transform`, `open_asd_cohomology`, `open_sd_cohomology`, `open_googly_is_shadow` |
| Gravity / quantum foundations | `open_einstein_uniqueness_from_shadow`, `open_yang_mills_mass_gap`, `open_yang_mills_existence` |
| Number theory | `open_bsd_rank_formula_gap`, `open_parity_conjecture_gap` |
| RH / spectral | `open_K_trace_class`, `open_peter_weyl_K1`, `open_plancherel_K1`, `open_spectrum_discrete_K1`, `open_adelic_l2_regularization`, `open_flux_eq_bdry_orbit_trace`, `open_bt_sigma`, `open_c1_full_trace_space`, `open_flux_bound`, `open_archimedean_phase_synchronization`, `open_arithmetic_ward_identity`, `open_penrose_antipodal_from_hodge`, `open_graviton_zero_identification`, `open_l2_constraint`, `open_xi_zero_is_normalizable_1d_state`, `open_window_disjoint_shift` |

The library formalizes **shadow holography**: one involution, the shadow Δ ↦ d − Δ,
whose fixed line at d = 1 is Re s = ½. Built whole in the tree is the d = 1 celestial
theory in which s = Δ: the packet Plancherel theorem, the celestial state space with
its unitary dilation action, Pólya's Φ and the state Ω whose Mellin transform is ξ on
the principal series, the window formula, the Gaussian orbit sum, and the closing
composition — a shadow isomorphism with reflection positivity implies Mathlib's
`RiemannHypothesis`, kernel-checked as a theorem of this library.

One involution organizes the whole library: the shadow Δ ↦ d − Δ, whose fixed line
Re Δ = d/2 is the principal series in every dimension, the critical line Re s = ½ at
d = 1 and the equator Re Δ = 1 of the d = 2 celestial sphere above it. The d = 1 theory
sits under that sphere — in Daniel's formulation, 1 is the space under infinity — and the dimension-halving
intertwiner Δ ↦ Δ/2 carries the celestial shadow to the arithmetic one exactly, so
in Daniel's formulation physics is a layercake of holograms, each layer the same mirror read at a
different dimension. *Which Way Is Forward* is the same structure on matter: there are
two of everything and the only difference between the two is their parity, carried by
the three labels (q, t, h) with presented charge χ = qt, so the antiparticle is a
single flip away, every electron is a positron read from the other side, and the signed
bookkeeping of the pair sums to zero with no imbalance. In the d = 1 layer the zeros of
ζ are the values the conformal dimension takes, s = Δ, holes in the Beurling side
counted with multiplicity and states of the unitary dilation theory on the line, which
is why, in Daniel's formulation, prime number theory is quantum gravity here and the zeros are the way gravitons
scale. s = Δ is the identification, and the intertwining identification is established
in the tree theorem by theorem: the intertwining Φ C_p = U_p Φ for every prime
at once, the shadow, the fixed line, and the coordinates coincide. Distinct from
that is the spectral identification: a reflection-positive d = 1 theory built
from the primes alone, with no spectrum given as input, whose correlator is the
arithmetic correlator and whose spectrum comes out as the zeros. That is the
programme's own prime-sewn proof of the Riemann Hypothesis from inside this
theory, with `e_corr` in its operator-weight form as the named equality that
proof closes. The intertwining identification is proved; the spectral
identification is the work being built. Neither statement is the other, and
`s = Δ` in this README names the identification itself, known regardless of
which proof route is used to explain it. Routes that
fail are kept as theorems locating exactly where they fail.

**The Riemann Hypothesis in this library.** Alpöge's Lean proof of the Riemann
Hypothesis (released November 2026) is imported as a dependency and used.
`hole_is_state` and `arithmetic_space_is_real_form` are stated with the
hypothesis `(h : RiemannHypothesis)` explicit in their signatures: given RH,
the first places every nontrivial zero on the principal series, and the second
identifies the completion of the test functions under Weil's form, built from
the primes, the pole term and the archimedean place, with the real form of ℓ²
of the zeros. Theorem 7 bundles the package with that hypothesis discharged by
the import (`riemannCFT_thm7_unconditional`). That is a spectral realization of
the zeros: the arithmetic space, built without reference to the zeros, is the
zero space. The programme's own work is the theory of why the zeros lie on the
line, s = Δ. The Riemann Hypothesis is true: Alpöge proved it in Lean, the proof
is machine-checked, and this library imports and uses it. What the programme adds
is the reason the zeros lie on the line, and the prime-sewn proof of that reason
from the d = 1 theory itself, without Alpöge's proof as an input.

**Independent verification.** The November 2026 Waterloo verification
(Michael Rubinstein) checked Alpöge's released proof: its modules compile,
kernel replay accepts them, and an independent kernel (nanoda) replayed
1,484,729 declarations of that release, three standard axioms only.
GPPVerify's own receipts are its CI gates on every merge. The pinned
dependency is `GoldenPhysicsProject/GPP-Review` at
`8c75841b77780c8c9611e3e9fbc5137430d47862`, a mirror of the compact edition
(`grh-compact/`, 807 files) of `lsernau/grh-lean` at upstream commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (2026-11-25), the shorter edition of
Alpöge's proof produced with Anthropic. Mirror and upstream were compared
blob for blob: all 807 paths match, every blob hash identical except
`README.md`, including the trust anchor `src/Statements.lean`
(blob `1cd1bce93344065936b2b392b23306254e0785ef`) and `src/Main.lean`
(blob `a5d8389131c985a0b54ce5b0e778ee5c8126a997`). An auditor can therefore
check the pinned dependency against upstream directly, hash by hash.

**Public site:** https://lean.goldenphysics.org (plain-language overview, live counts) · technical blueprint at https://lean.goldenphysics.org/blueprint/ · [site map](sitemap.xml)  
**Papers:** *s = Δ* — https://doi.org/10.5281/zenodo.24673943 · *Which Way Is Forward?* — https://doi.org/10.5281/zenodo.24673853 · *The Googly Problem and the Nonchiral Ambitwistor Parent* — https://doi.org/10.5281/zenodo.25560227  
**Source text:** Daniel Toupin, *On the Nature of Nature* — https://goldenphysics.org  
**Author:** Daniel Toupin | ORCID: 0009-0003-7682-9579  
**Exploratory companions:** the five numeric workbenches [GPPDiscovery](https://github.com/GoldenPhysicsProject/GPPDiscovery), [GPPDiscovery2](https://github.com/GoldenPhysicsProject/GPPDiscovery2), [GPPDiscovery3](https://github.com/GoldenPhysicsProject/GPPDiscovery3), [GPPDiscovery4](https://github.com/GoldenPhysicsProject/GPPDiscovery4), [GPPDiscovery5](https://github.com/GoldenPhysicsProject/GPPDiscovery5) (numerical exploration that feeds the formalization)

---

## What shadow holography is

One involution appears in two places.

- **Celestial holography.** Scattering amplitudes are Mellin-transformed in energy. They
  are labelled by conformal dimensions `Δ`, with the principal series at `Re Δ = 1`. The
  *shadow* map `Δ ↦ 2 − Δ` pairs each dimension with its partner.
- **Arithmetic.** The completed zeta function `ξ(s)` has a functional equation
  `s ↦ 1 − s`, and its critical line sits at `Re s = ½`.

Under `Δ = 2s` these are the same map. The version that matters is the antiholomorphic
reflection `τ(s) = 1 − s̄`. Its fixed set is exactly the critical line
(`GppFE.critical_line_is_fixed_locus`), and `ξ ∘ τ = conj ∘ ξ`.

The framework reads this holographically, at three nested levels. All three are Mellin or
Pontryagin dualities, so each is a precise dictionary rather than an analogy:

| Boundary | Bulk |
|---|---|
| multiplicative line `ℝ₊`, split at its fixed point `x = 1` | spectral sphere, split by the critical line (the *equator*) into two hemispheres |
| inversion `x ↦ 1/x` | reflection `s ↦ 1 − s̄` |
| support on a half-line | analyticity on a hemisphere (Paley–Wiener) |
| the integers as Fourier modes of a circle (theta, Poisson) | the functional equation |
| primes as a compact torus `∏ S¹`, dual to `ℚ₊^×` | the critical line embedded densely in that torus (Kronecker): *a hologram inside a hologram* |

The same equator appears in celestial scattering as the scale sector: boosts act on energy
by dilation. `ξ(s)` is the physical operator of the d = 1 theory: s is the
conformal dimension Δ, and the mathematics is the same mathematics whether it is
read as number theory or as physics. This library builds that identification
theorem by theorem, in Lean, where it is proved.

The library maps the full **arithmetic ↔ celestial CFT correspondence**. Each
transfer is kernel-checked in the tree, and the steps of the prime-sewn proof
that are still being built are located at specific, named propositions.

## What is here

The library holds 2,059 Lean modules. Each major directory carries its own
README with the map of that layer; this section is the index of them.

- **The dictionary itself.** Shadow/functional-equation identification, dilation-unitarity
  bridges between principal series and completed zeta, Haar self-duality, and the zero
  pairing `ρ ↦ 1 − ρ̄`. Most of the tree is in
  [`CelestialHolography/`](GppVerify/CelestialHolography/README.md) and
  [`RiemannHypothesis/`](GppVerify/RiemannHypothesis/README.md).
- **The Tate layer.** Tate's thesis for ℚ, built end to end: the local functional
  equation at the real place for both parities, the ideles of ℚ and Fujisaki's theorem,
  the standard adelic character with `ℚ^⊥ = ℚ` (GP-DUAL), the Haar normalization with
  covolume one, the self-duality of `∏_p ℤ_p`, and the classical Poisson control made
  unconditional. The guide to the layer, with every file, its principal results, and its
  dependencies, is [`docs/TATE-GUIDE.md`](docs/TATE-GUIDE.md). Fourier inversion
  and Plancherel on the adelic Schwartz class are proved. The remaining steps are
  named propositions in the statement file: Poisson summation for the whole class, the
  scaled Poisson formula, and GW-EF, the link from Poisson summation to the Weil form.
- **The Riemann Hypothesis and its spectral realization.** In the d = 1 theory the
  zeros are the values the conformal dimension takes: s = Δ, and the principal series
  of the one-dimensional theory is the critical line. The finite core is proved:
  `GppHolographicRP.reflectionForm_nonneg_iff` shows that positivity across the equator
  holds **iff** there are no off-equator mirror pairs, and
  `GppWeilCriterion.rh_of_weil_pairedForm_nonneg` reduces RH to Weil positivity. The
  finite windows of that positivity are certified: the Schur sector form is positive
  for sectors K = 2 to 18, and the first two zero orbitals close the K = 5 diagonal in
  exact rational arithmetic (the AUG2 certificate, an independent tail sum over 138,067
  further zeros confirms the closure is a fact about the zeros). The celestial
  theory and the arithmetic theory are one theory, s = Δ. The equality `e_corr`
  — the zero-sum pairing equals the celestial pairing — is the operator-weight
  statement of that identification on its test space, the pole-killed arch_far
  form domain with the window class as its dense core, stated in
  `ShadowTheory.lean`; closing it from the primes is the programme's own proof
  of why the zeros lie on the line;
  and the closing composition `riemannHypothesis_of_spectral_identification` proves that a shadow
  isomorphism with reflection positivity (the spectral identification; its existence is equivalent to
  `ArithmeticReflectionPositivity`, and building it from the primes without the zeros as input is the
  open construction) gives
  Mathlib's `RiemannHypothesis`.
- **Physics on the same involution.** Half-flip / CPT and time reversal, Majorana
  conditions, complete positivity, Grassmannian `Gr(2,4)` geometry, and a
  Standard Model sector: [`StandardModel/`](GppVerify/StandardModel/README.md),
  [`QuantumGravity/`](GppVerify/QuantumGravity/README.md), and the smaller sectors in
  the layout table below. The physics is mathematics, and Lean proves it as
  mathematics: every physical quantity in the tree is a defined mathematical
  object, and its properties are theorems.
- **No-go theorems.** Routes that fail are kept as theorems pinning down exactly where they
  fail, for example the Fisher-zero log-concavity no-go (`FisherZeroLogConcavityNoGo.lean`).
  They live in [`NoGo/`](GppVerify/NoGo/) and in the layers they close off.
- **Upstream staging.** [`Upstream/`](GppVerify/Upstream/README.md) holds files written
  to Mathlib conventions for contribution to Mathlib: the Weierstrass and
  entire-function order-of-growth cluster, the two adele files of the Tate layer, and
  the two-vector projection formulas. The first contribution is open as
  [mathlib4 PR #45825](https://github.com/leanprover-community/mathlib4/pull/45825);
  the rest are staged.


## Which Way Is Forward, and the holographic layers

*Which Way Is Forward* (WWIF) is formalized as its own theory in the tree, not as a
commentary on the arithmetic. Matter carries three labels, (q, t, h), and the presented
charge is χ = qt, so charge is a product of two signs and parity is the residue that
remains when the pair is read from either side. The three-label flip
(`cpt_three_label_flip`) negates all three labels at once, and because the two minus
signs in χ cancel, the only observable change is h ↦ −h: that is the parity residue,
and it is why `cp_is_nothing` holds as label algebra while the measured CP violation
remains a quantity the theory must produce, not a label it can rename. The horizon
flips t and not parity (`horizon_t_flip`). Zitterbewegung is the alternation of h
(`zitter_h_alternation`), the fold along the critical line identifies the two edges of
the strip so that only parity actually differs across it, and Wigner's time reversal is
derived in the tree as a composite (`TW_eq_C_Tg`), not taken as a definition: Daniel's
t is sheet exchange, and the Wigner operator is what it looks like from one side. The
spectrum built on the labels is finite and exact where it is built: family signs,
parent signs, the Pati–Salam hypercharge assignment, and the Spin(10) aligned core are
theorems, and the routes that cannot work, including a canonical
polarization selector for sky data, are no-go theorems of the same standing.

The holographic layers are the same involution at successive dimensions. At d = 2 the
celestial sphere carries conformal dimensions Δ with shadow Δ ↦ 2 − Δ and principal
series Re Δ = 1. At d = 1 the theory under that sphere carries s = Δ with shadow
s ↦ 1 − s and principal series Re s = ½. The dimension-halving intertwiner carries one
shadow to the other exactly in the scalar sector, shadow equals conjugation exactly on
Re Δ = d/2 in general dimension, the quaternionic locus HP¹ sits inside Gr(2, 4) with
the shadow restricting to it, and the googly problem is formalized in finite layers
with its strict resolution held as named `open_` stubs. Each layer is a hologram of
the one above it, and the library's job is to make every step between layers a theorem
or a named proposition, never an analogy.

## Flagship theorems

Fifteen load-bearing results, each kernel-checked in the tree at the names given:

1. `riemannHypothesis_of_spectral_identification` — the spectral identification (a shadow isomorphism with reflection positivity) implies Mathlib's `RiemannHypothesis`.
2. `arithmetic_space_is_real_form` — Weil-form completion is the real form of ℓ² of the zeros (Alpöge imported).
3. `hole_is_state` — every nontrivial zero is a unitary weight state (Alpöge imported).
4. `generator_coord` — coordinate formula for the zero group's generator.
5. `invariantMean_cosh_forces_zero` — an invariant mean forces the cosh mode to the line.
6. `eigenmode_classification` — Mellin eigenmodes are exactly the power modes.
7. `critical_line_is_fixed_locus` — the critical line is the fixed locus of the antiholomorphic reflection.
8. `shadow_eq_conj_iff` — shadow equals conjugation exactly on Re Δ = d/2.
9. `reflectionForm_nonneg_iff` — positivity across the equator iff no off-equator mirror pairs.
10. `rh_of_weil_pairedForm_nonneg` — RH reduced to Weil positivity.
11. `no_ecorrWindow` — no constant celestial weight makes e_corr hold on the window core.
12. `exists_ecorrWeight_not_ae_rhoBar` — literal a.e. weight uniqueness is false; the identified object is an annihilator class.
13. `exists_even_representative` — every e_corr weight has an even representative in its class.
14. `grassmannian_self_dual_iff` — orthogonal complement is a self-map of Gr(k,n) iff n = 2k.
15. `no_canonical_polarization_selector` — sky data cannot canonically select a polarization; e is gauge data.

16. `isHole_iff` and `holeOrder_iff` — a zero's multiplicity is exactly its count of logarithmic partners orthogonal to the Beurling functions, unconditional.
17. `weil_count_iff_line` — the Weil count of holes equals the count of states exactly when every zero is on the line.
18. `cpt_three_label_flip` — the WWIF flip negates (q, t, h) together; presented charge χ = qt is unchanged and parity is the residue.
19. `cp_is_nothing` — CP is label algebra with no remaining sign; the measured violation is a quantity owed, not a label.
20. `horizon_t_flip` — the horizon flips t, not parity.
21. `zitter_h_alternation` — zitterbewegung as alternation of the parity label h.
22. `TW_eq_C_Tg` — Wigner time reversal derived as a composite of sheet exchange and conjugation.
23. `completePremises_do_not_uniquely_derive_mellin` — the geometric premises do not uniquely derive the Mellin assignment; independence as a theorem.
24. Bridge theorem — the archimedean character χ_s is continuous at 1 iff s ∈ 12πℤ, so synchronization is exact on the lattice and false off it.
25. Operator D — the dilation generator is self-adjoint by Stone's theorem, with reflection positivity as additional structure, not a consequence.
26. Rung-0 — the first domination rung is unconditional at L = 1/8, and the first-prime rung is an exact domination equivalence.
27. `wick_kernel` — the Euclidean to Lorentzian Wick bridge, finite and general forms.
28. Möbius–Koszul exactness — d² = 0 with a contracting homotopy exact in every degree, including the middle, when a channel exists.

## Standards (enforced by CI)

- **Every theorem is kernel-checked**, with zero `sorry` and zero custom axioms;
  `scripts/check_axioms.lean` audits the count.
- **Steps still being built are `open_…` stubs**: `theorem open_foo : True := trivial`, with a
  doc comment naming the exact mathematics that will fill it. The `open_` prefix is
  CI-checked, and a stub is retired by proving it.

## What a sceptical reader can check in ten minutes

Each point below is a command or a file.

- **The epistemics are mechanical.** `scripts/` holds the gates CI runs:
  `check_sorries.py`, `check_stub_naming.py` and `check_vacuity.py` (every declaration
  carries real content), `check_blueprint_refs.py` (every `\lean{}` in the blueprint must name a real
  declaration), `check_landing_claims.py` (the public page matches the tree), `check_status_claims.py` (no stale
  status claims in comments or notes), `check_named_pointers.py` (the load-bearing names cited in prose resolve to
  declarations), `check_import_graph.py`, and `check_axioms.lean` (`#print axioms` on the flagship
  theorems). Each script's header records the audit that produced it.
- **The Riemann Hypothesis is stated as an exact equivalence.**
  `rh_iff_weil_pairedForm_nonneg` (RH iff a positivity statement) and
  `GppHolographicRP.reflectionForm_nonneg_iff` (positivity across the equator iff
  every zero pairs on the equator) are proved, and the positivity step is named.
- **No-go results are first-class output**, kept as theorems, e.g.
  `FisherZeroLogConcavityNoGo.lean`.
- **The `open_…` stubs are counted and named**, so the stub ledger is the live map of
  what is being built next.
- **Dates are on everything.** `docs/` holds dated working notes and `archive/` holds
  earlier surveys; the current status is this file and the blueprint.

The current module, stub, and axiom counts are published on the
[blueprint](https://lean.goldenphysics.org) and kept in sync by `scripts/sync_published_counts.py` —
including the module count and the Layout table in this file, which the script writes from the tree.
To reproduce them:

```bash
grep -rn "^\s*sorry\s*$" --include="*.lean" GppVerify/ | wc -l
grep -rn "^axiom " --include="*.lean" GppVerify/ | wc -l
grep -rn ": True := trivial" --include="*.lean" GppVerify/ | wc -l
```

## Build

```bash
curl -sSfL https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz | tar xz
./elan-init -y
lake exe cache get
lake build
```

Blueprint: `pip install leanblueprint && cd blueprint && leanblueprint build`. The output is
`blueprint/web/index.html`.

## Layout

| Directory | Files | Contents |
|---|---|---|
| `GppVerify/RiemannHypothesis/` | 1,282 | [the RH programme](GppVerify/RiemannHypothesis/README.md): functional equation, Tate layer, explicit formula, Weil positivity reductions, certificates |
| `GppVerify/CelestialHolography/` | 355 | [the celestial side](GppVerify/CelestialHolography/README.md): shadow transform, principal series, Penrose and ambitwistor geometry |
| `GppVerify/StandardModel/` | 161 | [the Standard Model sector](GppVerify/StandardModel/README.md): CPT and orientation, charge, Pati–Salam |
| `GppVerify/QuantumGravity/` | 57 | [quantum gravity](GppVerify/QuantumGravity/README.md): causal diamonds, equator thermodynamics, Fisher geometry |
| `GppVerify/NoGo/` | 26 | no-go theorems: routes closed, with the failing step located |
| `GppVerify/GeneralRelativity/` | 22 | causal diamonds and boundary charges in GR form |
| `GppVerify/NumberTheory/` | 40 | zeta values, Euler sums, BSD point counts, shadow Euler identities |
| `GppVerify/ThreadWeilParity/` | 16 | the Weil parity thread |
| `GppVerify/Upstream/` | 35 | [Mathlib staging](GppVerify/Upstream/README.md) |
| `GppVerify/Analysis/` | 11 | Landau and Pringsheim theory for Dirichlet series |
| `GppVerify/Cosmology/` | 5 | cosmological sectors |
| `GppVerify/QuantumInformation/` | 5 | quantum information sectors |
| `GppVerify/QuantumFieldTheory/` | 13 | QFT sectors |
| `GppVerify/ThreadS/`, `ThreadHT/`, `ThreadWeilSemibound/` | 2 | self-contained research threads |
| `GppVerify/Certificates/`, `StringTheory/`, `YangMills/` | 19 | single-file sectors |
| `discovery/` | | exploratory notes that sit next to the Lean threads they feed |
| `docs/` | | [dated working notes](docs/README.md), and the [Tate guide](docs/TATE-GUIDE.md) |
| `blueprint/` | | the technical blueprint source |
| `scripts/` | | the CI gates |
| `archive/` | | earlier surveys, including the dependency map |
