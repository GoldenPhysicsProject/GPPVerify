# Retired speculative stubs

Removed from the Lean tree 2026-12-16 (first batch) and 2026-12-17 (second batch, Daniel-approved). Each was a `theorem open_... : True := trivial` stub with no proof dependents (only comments or `#check` lines referenced any of them). They are recorded here so the claims are not lost; restoring one is a one-line stub plus its docstring from git history.

- `open_T_image_baryons` — was in `GppVerify/StandardModel/MajoranaCondition.lean`
- `open_anomaly_cancellation_forces_three_generations` — was in `GppVerify/StandardModel/ThreeGenerations.lean`
- `open_boltzmann_relic_form` — was in `GppVerify/StandardModel/DMAbundance.lean`
- `open_born_from_haar` — was in `GppVerify/QuantumGravity/BornRuleHaar.lean`
- `open_bost_connes_inflation_phase` — was in `GppVerify/Cosmology/UnifiedDipole.lean`
- `open_c0_eliminates_higher_curvature` — was in `GppVerify/GeneralRelativity/Rigidity.lean`
- `open_celestial_cft_unique_irfp` — was in `GppVerify/StringTheory/DivisionAlgebras.lean`
- `open_cp_phase_from_jacobi_sum` — was in `GppVerify/NumberTheory/DecodingReality.lean`
- `open_dark_energy_eos_from_t_boundary` — was in `GppVerify/Cosmology/DarkEnergy.lean`
- `open_googly_map_on_cohomology` — was in `GppVerify/CelestialHolography/TwistorGoogly.lean`
- `open_googly_resolution_T_image` — was in `GppVerify/CelestialHolography/TwistorGoogly.lean`
- `open_haar_confinement` — was in `GppVerify/YangMills/MassGap.lean`
- `open_kac_moody_level_appears_in_commutator` — was in `GppVerify/YangMills/MassGap.lean`
- `open_kac_peterson_unitarity` — was in `GppVerify/YangMills/MassGap.lean`
- `open_klt_gravity_gauge_squared` — was in `GppVerify/StringTheory/DivisionAlgebras.lean`
- `open_koide_from_spin8_triality` — was in `GppVerify/NumberTheory/DecodingReality.lean`
- `open_lightest_neutrino_massless` — was in `GppVerify/StandardModel/MajoranaCondition.lean`
- `open_lovelock_uniqueness_algebraic` — was in `GppVerify/GeneralRelativity/Rigidity.lean`
- `open_majorana_from_T_boundary` — was in `GppVerify/NumberTheory/WeylCasimir.lean`
- `open_mirror_baryon_abundance` — was in `GppVerify/StandardModel/MajoranaCondition.lean`
- `open_mirror_baryon_lower_bound` — was in `GppVerify/NumberTheory/WeylCasimir.lean`
- `open_neutrino_delocalisation` — was in `GppVerify/StandardModel/MajoranaCondition.lean`
- `open_neutrino_inverted_hierarchy` — was in `GppVerify/StandardModel/MajoranaCondition.lean`
- `open_os_reconstruction_theorem` — was in `GppVerify/RiemannHypothesis/HaarPositivityWeil.lean`
- `open_peter_weyl_adelic_discrete_spectrum` — was in `GppVerify/RiemannHypothesis/HaarMeasure.lean`
- `open_peter_weyl_discrete_spectrum` — was in `GppVerify/YangMills/MassGap.lean`
- `open_quark_masses_from_casimir_cascade` — was in `GppVerify/NumberTheory/DecodingReality.lean`
- `open_reflection_positivity_celestial` — was in `GppVerify/YangMills/MassGap.lean`
- `open_shadow_breaking_gives_abundance` — was in `GppVerify/StandardModel/DMAbundance.lean`
- `open_shadow_dimension_at_critical` — was in `GppVerify/NumberTheory/WeylCasimir.lean`
- `open_shadow_forces_massless_graviton` — was in `GppVerify/GeneralRelativity/Rigidity.lean`
- `open_shadow_reflection_correspondence` — was in `GppVerify/YangMills/MassGap.lean`
- `open_sugawara_construction` — was in `GppVerify/YangMills/MassGap.lean`
- `open_three_roots_match_three_doublings` — was in `GppVerify/StandardModel/ThreeGenerations.lean`
- `open_two_derivative_from_c0` — was in `GppVerify/GeneralRelativity/Rigidity.lean`
- `open_veneziano_celestial_unified` — was in `GppVerify/StringTheory/DivisionAlgebras.lean`
- `open_weyl_curvature_zero_at_boundary` — was in `GppVerify/Cosmology/DarkEnergy.lean`
- `open_wightman_axioms_satisfied` — was in `GppVerify/YangMills/MassGap.lean`

## Second batch, 2026-12-17 (Daniel-approved, stubs 77 → 52)

- `open_tate_functional_equation` — was in `GppVerify/RiemannHypothesis/FunctionalEquation.lean`; proved as `GlobalTate.General.tateLambdaA_functional_equation`
- `open_weil_explicit_formula` — was in `GppVerify/RiemannHypothesis/SpectralWeil.lean`; proved assembly layers / Meyer typed structure
- `open_spectral_sum_well_defined` — was in `GppVerify/RiemannHypothesis/SpectralWeil.lean`; typed Weil-count assembly
- `open_three_generations_from_c0_and_link6` — was in `GppVerify/RiemannHypothesis/ShadowSymmetry.lean`; typed `GppLink6.three_generations_from_c0`
- `open_meyer_spectral_weil` — was in `GppVerify/RHSpectralMultiplicity.lean`; typed `GppMeyerSpectralWeil.MeyerSpectralWeil` / `MeyerTarget`
- `open_plancherel_atom_one` — was in `GppVerify/RHSpectralMultiplicity.lean`; typed `AtomWeightOne`, `rh_iff_atomWeightOne` proved
- `open_weil_distribution_positivity` — was in `GppVerify/RiemannHypothesis/SpectralWeil.lean`; named ARP / Weil-form obligation
- `open_spectral_weil` — was in `GppVerify/RiemannHypothesis/SpectralWeil.lean`; conflated duplicate; Meyer typed carrier
- `open_spectral_weil_closes_arithmetic_admissibility` — was in `GppVerify/RiemannHypothesis/SpectralWeil.lean`; obsolete referent
- `open_disc_equals_loop_integrand` — was in `GppVerify/CelestialHolography/ShadowDiscontinuity.lean`; duplicate of shadow-discontinuity / sewing hypothesis
- `open_cut_shadow_correspondence` — was in `GppVerify/CelestialHolography/TwistorGoogly.lean`; duplicate registration
- `open_shadow_discontinuity_one_loop` — was in `GppVerify/CelestialHolography/TwistorGoogly.lean`; duplicate registration
- `open_wightman_all_six` — was in `GppVerify/QuantumGravity/WightmanAxioms.lean`; duplicate of W1-W6
- `open_l2_constraint_forces_critical_line` — was in `GppVerify/RiemannHypothesis/HaarMeasure.lean`; duplicate of `open_l2_constraint`
- `open_l2_constraint_implies_rh` — was in `GppVerify/RiemannHypothesis/L2Constraint.lean`; duplicate of `open_l2_constraint`
- `open_cosmological_constant_unique` — was in `GppVerify/GeneralRelativity/Rigidity.lean`; duplicate corollary of Einstein uniqueness stub
- `open_born_rule_from_haar` — was in `GppVerify/QuantumGravity/BornRuleHaar.lean`; duplicate/misstated; Gleason gap stays
- `open_celestial_holography` — was in `GppVerify/CelestialHolography/TwistorGoogly.lean`; umbrella registration
- `open_l2_controls_zero_count` — was in `GppVerify/RiemannHypothesis/AdelicL2.lean`; no bound named
- `open_universal_positivity_construction` — was in `GppVerify/RiemannHypothesis/HaarPositivityWeil.lean`; undefined; principle refuted in-tree
- `open_shadow_disc_mellin_density` — was in `GppVerify/CelestialHolography/ShadowDiscontinuity.lean`; no formula stated
- `open_haar_selfduality_unifies_rh_and_wightman` — was in `GppVerify/QuantumGravity/WightmanAxioms.lean`; speculative unification
- `open_majorana_from_penrose_ward` — was in `GppVerify/StandardModel/MajoranaCondition.lean`; speculative, objection recorded
- `open_weinberg_soft_tree` — was in `GppVerify/CelestialHolography/Link6.lean`; input carried in `Link6Hypothesis`
- `open_cachazo_strominger` — was in `GppVerify/CelestialHolography/Link6.lean`; input carried in `Link6Hypothesis`

Kept stubs (52) are the named programme obligations: write-now analysis targets, machinery chains we build ourselves (Peter-Weyl K1, Penrose/twistor, Wightman/OS, FluxBound certificates), and programme-weight named propositions (RH core, celestial identifications, Yang-Mills, BSD). Audit: stub-audit-77-2026-12-17.
