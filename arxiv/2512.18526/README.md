# Read-Only Opacity and Restricted-Access Inference on Quantum Memories via U-QRAM (`arXiv:2512.18526`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Leonardo Bohac, *"Read-Only Opacity and Restricted-Access Inference on Quantum Memories via U-QRAM"* (`arXiv:2512.18526`). Every definition, lemma, theorem, corollary, proposition, quantitative remark, and worked example in the compiled source is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Read-Only Opacity and Restricted-Access Inference on Quantum Memories via U-QRAM*
- **Author(s)**: Leonardo Bohac
- **Copyright**: Copyright © 2025 Leonardo Bohac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18526 (`arXiv:2512.18526v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2512_18526` and are exported from `Papers.arxiv_2512_18526`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2.1 (`L122-138`): Registers `A`, `D`, `M` and truth-table basis | `Addr`, `TruthTable`, `Accessible` |
| Definition 2.1 (`def:uqram`, `eq:uqram`, `L141-151`): U-QRAM read unitary `U_UQRAM` | `uqramUnitary`, `uqramUnitary_mem_unitaryGroup`, `uqramUnitary_action_ket` |
| Lemma 2.2 (`lem:controlled`, `eq:controlled`, `L158-177`): Controlled decomposition | `controlledReadUnitary`, `controlledReadUnitary_mem_unitaryGroup`, `controlledReadUnitary_action_ket`, `uqramUnitary_eq_sum_controlled`, `exists_controlled_decomposition` |
| Lemma 2.3 (`lem:phase`, `L179-192`): Phase-kickback reduction | `ketMinus`, `phaseOracle`, `phaseOracle_mem_unitaryGroup`, `phaseOracle_action_ket`, `controlledReadUnitary_phase_kickback` |
| Section 3.1 (`L198-230`): General read-only `t`-query protocols and induced states | `CPTPMap`, `ReadOnlyProtocol`, `ReadOnlyProtocol.jointChannel`, `ReadOnlyProtocol.inducedChannel`, `ReadOnlyProtocol.inducedState`, `ReadOnlyProtocol.basisInducedState` |
| Theorem 3.1 (`thm:helstrom`, `L234-249`): Helstrom optimal test (general & equal priors) | `binarySuccessProb`, `helstromWeightedPOVM`, `helstrom_success_le_general`, `helstromWeightedPOVM_success`, `helstrom_equal_prior_formula`, `helstrom_optimal_test` |
| Section 4.1 (`eq:dephase`, `L255-263`): Truth-table dephasing and diagonal distribution | `dephase`, `dephase_eq_sum_proj`, `truthTableProb`, `truthTablePMF` |
| Lemma 4.1 (`lem:commute`, `L265-292`): Commutation with dephasing | `commute_dephase_extendedUqram`, `commute_dephase_localChannel` |
| Theorem 4.2 (`thm:opacity`, `eq:mixture`, `L296-336`): Read-only opacity / dephasing reduction | `commute_dephase_jointChannel`, `partialTraceRight_idTensor_dephase`, `readOnly_opacity_dephasing`, `readOnly_opacity_mixture_complex`, `readOnly_opacity_mixture`, `readOnly_opacity_indistinguishable_of_same_diagonal` |
| Corollary 4.4 (`cor:eb`, `L343-350`): Measure-and-prepare form & entanglement-breaking | `IsSeparableState`, `IsEntanglementBreaking`, `inducedChannel_measure_and_prepare`, `inducedChannel_entanglementBreaking` |
| Remark 4.5 (`L352-361`): Extension to memories entangled with a reference `Q` | `inducedChannel_tensorId_dephase` |
| Remark 4.6 (`L363-389`): Universal total-variation distance bound | `totalVariation`, `totalVariation_eq_dist`, `traceDistance_inducedState_le_tv`, `helstrom_equalPrior_inducedState_le_tv` |
| Proposition 4.7(1) (`prop:quant`, `L391-418`, `L535-555`): Tightness of TV bound & orthogonal supports | `diagonalMixture`, `posDiffWeight`, `negDiffWeight`, `posDiffMixture`, `negDiffMixture`, `ArePerfectlyDistinguishable`, `HaveOrthogonalSupports`, `traceDistance_eq_one_iff_perfectlyDistinguishable`, `traceDistance_eq_one_iff_orthogonalSupports`, `prop_quant_tv_tightness` |
| Proposition 4.7(2) (`prop:quant`, `L420-426`, `L557-570`): Output-dimension obstruction `P_succ⋆ ≤ d / K` | `multiHypSuccessProb`, `prop_quant_output_dimension_bound`, `prop_quant_output_dimension_sup_bound`, `prop_quant_perfect_identification_dim_ge` |
| Example 5.1 (`ex:phasekick`, `L444-456`): One-query phase-kickback identification | `table00`, `table01`, `exampleOneQueryProtocol`, `xBasisPOVM`, `example1_phaseOracle_action`, `example1_phasekick_distinguishable` |
| Example 5.2 (`ex:helstrom34`, `L460-486`): Minimal Helstrom instance with `P_succ⋆ = 3/4` | `table11`, `example2Rho0`, `example2Rho1`, `example2_induced_states`, `example2_helstrom_opt_three_fourths` |
| Example 5.3 (`ex:phaseblind`, `L490-507`): Relative-phase indistinguishability for `|Φ⁺⟩` vs. `|Φ⁻⟩` | `ketPhiPlus`, `ketPhiMinus`, `example3_states_distinct`, `example3_same_diagonal`, `example3_indistinguishable` |
| Joint non-vacuity witnesses | `witness_nontrivial_protocol_and_bounds` |

## Modules

- `Papers/arxiv_2512_18526/Defs.lean`: register index types, finite-dimensional CPTP maps and tensor extensions, computational-basis dephasing, separability and entanglement-breaking predicates, U-QRAM unitaries, general read-only protocols, and truth-table distributions.
- `Papers/arxiv_2512_18526/Uqram.lean`: Definition 2.1, Lemma 2.2 (controlled decomposition), and Lemma 2.3 (phase-kickback reduction).
- `Papers/arxiv_2512_18526/Helstrom.lean`: Theorem 3.1 (Helstrom optimal binary test for general and equal priors), `σ ≤ 1` for density matrices, and the three-way equivalence between `traceDistance = 1`, perfect distinguishability, and orthogonal supports.
- `Papers/arxiv_2512_18526/Opacity.lean`: Lemma 4.1, Theorem 4.2, Corollary 4.4, Remarks 4.5–4.6, and Proposition 4.7 (both parts).
- `Papers/arxiv_2512_18526/Examples.lean`: Worked Examples 5.1, 5.2, and 5.3 and unconditional non-vacuity witnesses.
- `Papers/arxiv_2512_18526.lean`: top-level umbrella module re-exporting all five submodules.

## Upstream Libraries Reused

This formalization builds directly on canonical finite-dimensional quantum-information and probability carriers from `Mathlib`, `Cslib`, and `CslibFrontier`, including `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.ket`, `Cslib.Quantum.prodState`, `Cslib.Quantum.partialTraceRight`, `Cslib.Quantum.POVM`, `Cslib.Quantum.POVM.densityProb`, `Cslib.Quantum.POVM.measureDensity`, `Cslib.Quantum.traceDistance`, `Cslib.Quantum.helstromObservable`, `Cslib.Quantum.helstromPOVM`, `Matrix.traceNorm`, and `Cslib.Probability.PMF.dist_eq`.

## Formalization Notes

- **Register representation**: For an `n`-qubit address register (`N = 2^n`), we model the computational basis of `A`, `D`, `M`, and `S = A ⊗ D ⊗ R` via `Addr n := Fin (2 ^ n)`, `Bool`, `TruthTable n := Addr n → Bool`, and `Accessible n R := (Addr n × Bool) × R` for an arbitrary finite-dimensional ancilla index type `R`.
- **CPTP maps**: Arbitrary finite-dimensional CPTP maps on `Matrix ι ι ℂ` are modeled via `CPTPMap` (linear maps preserving positive semidefiniteness under arbitrary finite ancilla extensions `E ⊗ Id_k`, and preserving trace), capturing all Kraus channels, unitary evolutions, partial traces, and intermediate measurements/adaptivity without restricting protocols to fixed Kraus rank.
- **Prior conventions**: In Theorem 3.1 (`helstrom_optimal_test`), the prior probabilities satisfy `π₀ + π₁ = 1` (with `0 ≤ π₀, π₁` in operational usage); in Proposition 4.7(2), the equal-prior multi-hypothesis bound assumes `0 < K` so the uniform prior `1 / K` is well-defined.
- **Source fidelity**: All mathematical statements and proofs in the compiled source (`arXiv:2512.18526`) were verified directly with no mathematical discrepancies requiring repair.
