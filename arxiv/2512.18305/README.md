# Cyber Risk Scoring with QUBO: A Quantum and Hybrid Benchmark Study (`arXiv:2512.18305`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, QUBO/Ising reductions, Hamiltonian analysis,
mean-risk drift laws, recursive-minimization stability regimes, and layered security-barrier
containment properties in Remo Marini and Riccardo Arpe, *Cyber Risk Scoring with QUBO: A Quantum
and Hybrid Benchmark Study* (`arXiv:2512.18305`), verified strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Cyber Risk Scoring with QUBO: A Quantum and Hybrid Benchmark Study*
- **Author(s)**: Remo Marini, Riccardo Arpe
- **Copyright**: Copyright © 2025 Remo Marini, Riccardo Arpe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18305 (`arXiv:2512.18305v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Honest Coverage

The source preprint (`arXiv:2512.18305`) is an applied modeling and benchmarking study with no
numbered theorem environments. Its mathematical core consists of:

1. The layered IT infrastructure graph model and 255-node 7-layer security-barrier architecture
   (§2.1, `main.tex:86-131`).
2. The QUBO formulation (`main.tex:138`), its equivalence to Ising spin Hamiltonians
   (§2.3, `main.tex:217`), and the five-component composite cyber-risk Hamiltonian
   $H = \lambda_1 H_1 + \lambda_2 H_2 + \lambda_3 H_3 + \lambda_4 H_4 + \lambda_5 H_5$
   (§2.2, Eqs. (1)–(6), `main.tex:147-200`).
3. The qualitative and structural dynamics attributed to the Hamiltonian terms, including
   higher-risk retention stiffness, 2-hop non-neighbor coupling and QUBO edge density, weighted
   upward risk drift, flag-driven amplification, security-layer containment, and recursive QUBO
   minimization stability versus saturation at maximum risk `10` (§3, Appendix A,
   `main.tex:253-329, 375-380`).

Empirical solver timing benchmarks on D-Wave hardware, heuristic Tabu Search / quantum annealing /
hybrid trajectory plots, and randomly instantiated experimental figures (§3, Appendix A–B) are
computational/experimental measurements outside the scope of deductive proof. All formalized
definitions and theorems are proved unconditionally under standard Lean axioms.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2512_18305.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2512_18305/Defs.lean` | QUBO/Ising energies, `Infrastructure`, `HamiltonianWeights`, Eqs. (1)–(6), `rwLaplacian`, score domains |
| `Papers/arxiv_2512_18305/QuboIsing.lean` | `Matrix.toQuadraticForm'` equivalence, bidirectional QUBO–Ising equivalence, exact 4-bit `(1,2,4,2)` and penalized one-hot encodings |
| `Papers/arxiv_2512_18305/HamiltonianAnalysis.lean` | Properties of `H₁`–`H₅`, random-walk Laplacian kernel & 2-hop coupling density, linear collapse of `H₄`, exact quadratic/QUBO reduction of `H`, diagonal-dominance `Matrix.PosDef`, unique continuous minimizer, large-`λ₂` unboundedness |
| `Papers/arxiv_2512_18305/StabilityAndLayers.lean` | Uniform-shift identity, continuous & discrete weighted mean-risk drift laws, discrete minimizer existence, absorbing saturation at `10`, stable non-maximal fixed points vs. destabilization, 7-layer 255-node containment, and concrete non-vacuity witnesses |

## Correspondence to Source (`main.tex`)

All declarations live in `namespace Papers.arxiv_2512_18305`.

| Source reference (`main.tex`) | Lean declaration(s) | Mathematical content |
| :--- | :--- | :--- |
| §2.1 (`main.tex:86-105`) | `Infrastructure`, `scoreVal`, `scoreProfile`, `riskBox` | Undirected infrastructure graph, initial scores in `{1, …, 10}`, connection strengths, binary update/internet flags |
| §2.1 (`main.tex:108-131, 260`) | `IsLayeredGraph`, `walk_visits_intermediate_layer`, `layer_diff_le_walk_length`, `RealisticNode`, `realisticNode_card`, `realistic_workstation_to_database_containment` | 255-node 7-layer architecture (`100 + 30 + 30 + 30 + 20 + 30 + 15 = 255`), security-layer cut containment, and `≥ 6` hop separation between workstations and databases |
| §2.2 (`main.tex:138`) | `quboEnergy`, `quboSymMatrix_isSymm`, `quboEnergy_eq_dotProduct_upper`, `quboEnergy_eq_quadraticForm` | General QUBO objective and exact identification with `Matrix.toQuadraticForm'` |
| §2.3 (`main.tex:217`) | `IsingHamiltonian`, `isingEnergy`, `quboToIsing`, `isingToQubo`, `quboEnergy_eq_isingEnergy`, `isingEnergy_eq_quboEnergy`, `isMinOn_quboEnergy_iff_isingEnergy`, `isMinOn_isingEnergy_iff_quboEnergy` | Bidirectional energy- and minimizer-preserving equivalence between QUBO and Ising spin Hamiltonians |
| §2.2 (`main.tex:138, 148-199`) | `decodeScoreFin_surjective`, `quadEnergy_decodeProfile_eq_quboEnergy`, `isMinOn_encodedQubo_iff_discrete`, `totalHamiltonian_decodeProfile_eq_quboEnergy`, `isMinOn_totalHamiltonian_iff_qubo`, `isOneHot_of_isMinOn_penalized`, `isMinOn_discrete_of_isMinOn_penalized` | Exact penalty-free 4-bit `(1, 2, 4, 2)` QUBO reduction of `H` on `4 |V|` binary variables and exact penalized one-hot threshold theorem |
| Eq. (2) (`main.tex:157-164`) | `hamiltonianH1`, `hamiltonianH1_nonneg`, `hamiltonianH1_self`, `hamiltonianH1_eq_zero_iff`, `hamiltonianH1_isMinOn`, `hamiltonianH1_stiffness_lt`, `hamiltonianH1_expand` | Nonnegativity, unique global minimization at `FS = IS`, higher-risk stiffness, and quadratic expansion |
| Eq. (3) (`main.tex:166-174`) | `hamiltonianH2`, `hamiltonianH2_eq_neg_half_dotProduct`, `hamiltonianH2_antitone_on_nonneg`, `hamiltonianH2_isMinOn_riskBox_const_ten`, `hamiltonianH2_indefinite` | Symmetric bilinear form `-(1/2) ⟨FS, S · FS⟩`, antitonicity on nonnegative scores, box minimum at `10`, and indefiniteness |
| Eq. (4) (`main.tex:175-183, 70, 268, 310`) | `hamiltonianH3`, `rwLaplacian`, `hamiltonianH3_eq_sum_rwLaplacian_sq`, `hamiltonianH3_eq_dotProduct_gram`, `hamiltonianH3_shift_invariant`, `hamiltonianH3_eq_zero_iff_forall_reachable`, `hamiltonianH3_eq_zero_iff_const_of_connected`, `rwLaplacian_gram_offDiag_eq`, `rwLaplacian_gram_pos_of_common_neighbor` | Random-walk Laplacian `L_rw = D⁻¹ L_G` representation via `SimpleGraph.lapMatrix`, shift invariance, discrete-harmonic kernel characterization, and strictly positive 2-hop quadratic couplings between distance-2 vertices |
| Eq. (5) (`main.tex:184-192, 123, 377`) | `hamiltonianH4`, `hamiltonianH4_eq_linear`, `hamiltonianH4_eq_zero_of_no_flags`, `hamiltonianH4_antitone_scores`, `hamiltonianH4_antitone_flags` | Exact linear-collapse identity `-∑_i ((|V| - 2) w_i + W) FS_i`, vanishing under zero flags, and score/flag antitonicity |
| Eq. (6) (`main.tex:194-200`) | `hamiltonianH5`, `hamiltonianH5_eq_dotProduct`, `hamiltonianH5_eq_zero_of_lt_seven`, `hamiltonianH5_antitone` | Critical-node linear penalty for `IS_i ≥ 7` |
| Eq. (1) (`main.tex:148-199`) | `totalHamiltonian`, `totalQuadMatrix`, `totalHamiltonian_eq_quadEnergy`, `totalQuadMatrix_posDef_of_diagDom`, `existsUnique_isMinOn_totalHamiltonian_of_posDef`, `totalHamiltonian_unboundedBelow_of_large_lam2` | Exact quadratic decomposition, diagonal-dominance `Matrix.PosDef`, unique continuous global minimizer, and large-`λ₂` unboundedness |
| §3.1–3.2 (`main.tex:256, 266, 316-329`) | `totalHamiltonian_shift_sub`, `weighted_mean_risk_drift_continuous`, `weighted_mean_risk_nondecrease_continuous`, `weighted_mean_risk_drift_discrete`, `exists_isMinOn_discrete`, `IsRecursiveFixedPoint`, `maxRisk_strict_isMinOn_riskBox`, `maxScoreProfile_isRecursiveFixedPoint`, `uniform_strict_recursiveFixedPoint_of_dominant_lam1`, `not_isRecursiveFixedPoint_uniform_of_large_lam2` | Weighted upward risk-drift conservation laws, discrete minimizer existence, absorbing saturation fixed point at `FS ≡ 10`, retention-dominant non-maximal stable basins, and connectivity-dominant destabilization |
| Non-vacuity witnesses | `benchmarkInfra_joint_nonvacuity`, `stability_regimes_joint_nonvacuity` | Unconditional non-degenerate 4-node intended-domain inhabitation of all main theorem hypotheses |

## Formalization Notes

1. **Isolated-vertex guard in Eq. (4) (`main.tex:179`)**: Eq. (4) divides by the vertex degree
   `|N(i)|`. To avoid Lean's real-division totalization `x / 0 = 0` introducing a spurious `FS_i^2`
   term at isolated vertices, theorems involving the random-walk Laplacian representation,
   shift invariance, and kernel of `H₃` carry the explicit hypothesis `∀ i, 0 < infra.graph.degree i`
   (automatically satisfied on every connected graph with at least two nodes).
2. **Literal pair-sum structure of Eq. (5) (`main.tex:188`)**: Eq. (5) is formalized verbatim as
   `H₄(FS) = -∑_{i < j} (f_i^{no_update} + f_i^{internet} + f_j^{no_update} + f_j^{internet}) * (FS_i + FS_j)`.
   Because this pair sum ranges over all `i < j` without an adjacency factor, `hamiltonianH4_eq_linear`
   proves that it collapses algebraically to the purely linear functional
   `-∑_i ((|V| - 2) w_i + ∑_j w_j) FS_i` (with zero quadratic cross-terms), matching the global
   amplification behavior observed when flagging a single node in Appendix A (`main.tex:377`).
3. **Parameterized weights and binary QUBO encodings (`main.tex:138, 148`)**: The source preprint
   treats the five weighting coefficients `λ₁, …, λ₅` as tunable parameters without fixing numerical
   values and leaves the binary encoding of integer scores `FS_i ∈ {1, …, 10}` implicit. All
   theorems are therefore proved parametrically over arbitrary `HamiltonianWeights`, and exact
   QUBO reductions are provided for both a penalty-free 4-bit encoding with bit weights `(1, 2, 4, 2)`
   (`4 |V|` binary variables, surjective onto `{1, …, 10}` with zero infeasible states) and a
   penalized one-hot encoding (`10 |V|` binary variables with an explicit exact penalty threshold).
