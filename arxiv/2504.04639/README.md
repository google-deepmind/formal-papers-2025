# Ineffectiveness for Search and Undecidability of PCSP Meta-Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alberto Larrauri, *"Ineffectiveness for Search and Undecidability of PCSP Meta-Problems"* (`arXiv:2504.04639`), proving all main algorithmic and algebraic results strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Ineffectiveness for Search and Undecidability of PCSP Meta-Problems*
- **Author(s)**: Alberto Larrauri
- **Copyright**: Copyright © 2025 Alberto Larrauri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04639 (`arXiv:2504.04639v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

Every compiled definition, fact, observation, lemma, proposition, theorem, and corollary in `main.tex` is formalized inside `namespace Papers.arxiv_2504_04639` and exported via `Papers/arxiv_2504_04639.lean`:

| Paper result (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (Main algorithmic result, `main.tex:308-310`) | `th_main_algorithmic` | `MainResults.lean` |
| Theorem 1.2 (`main.tex:325-328`) | `th_minor_identities_main` | `MainResults.lean` |
| Theorem 2.1 (`main.tex:442-445`) | `algAccepts_iff_hasHom_freeStruct`, `algSolves_iff_hasMinionHom` | `Minions.lean` |
| Theorem 3.1 (`main.tex:468-478`) | `th_AIP_main` | `AIPGrid.lean` |
| Theorem 3.2 (`main.tex:480-490`) | `th_BLP_main` | `BLPGrid.lean` |
| Theorem 3.3 (`main.tex:492-497`) | `th_BLP_AIP_main` | `BLPAIP.lean` |
| Theorem 4.1 (`main.tex:508-512`) | `th_warmup` | `AIPWarmup.lean` |
| Proposition 4.2 (`main.tex:520-524`) | `tfnp1Hard_sPCSP_grid`, `not_computablePred_homSet_grid`, `exists_noncomputable_hom_grid` | `SourcesHardnessGrid.lean`, `SourcesBase.lean`, `SourcesHanf.lean` |
| Proposition 4.3 (`main.tex:564-567`) | `prop_PMC_reduction_warmup` | `AIPWarmup.lean` |
| Fact 4.4 (`main.tex:574-576`) | `fact_warmup_unquotiented_expMinion` | `AIPWarmup.lean` |
| Fact 4.5 (`main.tex:599-601`) | `fact_warmup_quotient_conditions` | `AIPWarmup.lean` |
| Proposition 4.6 (`main.tex:611-613`) | `prop_warmup_partialIso_pol` | `AIPWarmup.lean` |
| Fact 4.7 (`main.tex:618-620`) | `fact_warmup_pol_conditions` | `AIPWarmup.lean` |
| Lemma 5.1 (`main.tex:692-695`) | `isInternal_of_internalRef`, `isInternal_of_internalDef` | `MinorConditions.lean` |
| Observation 1 (`main.tex:745-752`) | `globalStruct_disjointUnion_iso`, `localStruct_disjointUnion_eq` | `MinorConditions.lean` |
| Lemma 5.2 (`main.tex:759-772`) | `localStruct_quotInterp_eq`, `localStruct_incl_of_partialHom` | `MinorConditions.lean` |
| Lemma 5.3 (`main.tex:800-813`) | `hasMinionHom_expMinion_of_hasHom`, `relHom_of_partialHom_expMinion` | `MinorConditions.lean` |
| Lemma 5.4 (`main.tex:842-853`) | `hasMinionHom_expMinion_disjointUnion`, `relHom_of_partialHom_expMinion_disjointUnion` | `MinorConditions.lean` |
| Lemma 5.5 (`main.tex:886-892`) | `relHom_of_pattern_assignment`, `polyRed_sPCSP_sPMC_of_pattern` | `MinorConditions.lean`, `Reductions.lean` |
| Lemma 5.6 (`main.tex:956-961`) | `finitelyEquivalent_hom_iff` | `Relational.lean` |
| Lemma 6.1 (`main.tex:978-982`) | `HasRankAtMost.mono`, `polMinion_hasRankAtMost` | `Closures.lean` |
| Lemma 6.2 (`main.tex:992-1001`) | `expMinion_hasRankAtMost` | `Closures.lean` |
| Proposition 6.3 (`main.tex:1036-1039`) | `minionClosure_partialIso` | `Closures.lean` |
| Proposition 6.4 (`main.tex:1054-1059`) | `hasPartialMinionHom_iff_hasMinionHom_closure` | `Closures.lean` |
| Theorem 6.5 (`main.tex:1077-1082`) | `minionClosure_iso_pol_completeStruct`, `minionClosure_iso_pol_finTemplate` | `Closures.lean` |
| Fact 7.1 (`main.tex:1128-1133`) | `sPCSPRelax_eq_sPCSP_freeStruct` | `Complexity.lean` |
| Theorem 7.2 (`main.tex:1142-1147`) | `logspaceEquiv_sPMC_sPCSP`, `logspaceEquiv_sPCSPRelax_sPMC` | `SPMCBack.lean` |
| Theorem 7.3 (`main.tex:1181-1193`) | `polyRed_sPCSP_freeStruct_of_pattern` | `Reductions.lean` |
| Theorem 7.4 (`main.tex:1210-1222`) | `undecidable_minionHom_of_interpretation`, `undecidable_validTemplate_minionHom_of_interpretation` | `Reductions.lean` |
| Theorem 7.5 (`main.tex:1235-1254`) | `reduction_undecidability_disjointUnion` | `Reductions.lean` |
| Theorem 7.6 (`main.tex:1266-1281`) | `exists_noncomputable_minionHom_of_interpretation` | `Reductions.lean` |
| Proposition 8.1 (`main.tex:1334-1338`) | `tfnpHard_sPCSP_superGrid`, `not_computablePred_homSet_superGrid`, `exists_noncomputable_hom_superGrid` | `SourcesHardnessSuperGrid.lean`, `SourcesBase.lean`, `SourcesHanf.lean` |
| Proposition 8.2 (`main.tex:1357-1360`) | `not_computablePred_triangles_hom`, `not_computablePred_triangles_homEg`, `not_computablePred_triangles_homIo` | `SourcesTriangles.lean` |
| Lemma 8.3 (`main.tex:2496-2499`) | `hasMinionHom_cyclicMinion_iff` | `CyclicMinion.lean` |
| Corollary 8.4 (`main.tex:2526-2529`) | `hasMinionHom_allCyclicMinion_iff` | `CyclicMinion.lean` |
| Lemma 8.5 (`main.tex:2862-2865`) | `hasMinionHom_wnuMinion_iff`, `le_wnu_literal_refutation` | `WNUMinion.lean` |
| Corollary 8.6 (`main.tex:2880-2883`) | `hasMinionHom_allWnuMinion_iff` | `WNUMinion.lean` |
| Theorem 9.1 (`main.tex:3143-3145`) | `not_fnpHard_sPCSP_of_polyDecision` | `Complexity.lean` |
| Lemma A.1 (`main.tex:3233-3238`) | `tfnpHard_tmRunSearch` | `SourcesHardnessTM.lean` |
| Lemma A.2 (`main.tex:3249-3252`) | `tfnp1Hard_tmRunSearch1` | `SourcesHardnessTM.lean` |

Unconditional non-degenerate (`|A| = |B| = 2`) non-vacuity witnesses for `RelaxTemplateSet Q k` and `sPCSPRelax Q` are proved in `MainResults.lean` (`nonvacuous_relaxTemplateSet`, `nonvacuous_sPCSPRelax`).

## Formalization Notes

Two local definitions and one minor arithmetic typo in `arXiv:2504.04639` required a minor clarification relative to the literal wording in `main.tex`; in all cases, all main theorems hold unconditionally with the exact stated parameters once the intended definitions are used, and public compiling witnesses under standard Lean axioms document the two definition repairs:

1. **Equivalence relation defining $\overline{\mathscr{W}}_k$ in Lemma 8.5 (`main.tex:2858-2865`, `arXiv:2504.04639`)**: The literal definition of $\sim_k$ (`main.tex:2858-2860`) asks that for every $i \in [n]$ either $\gamma_i = \omega_i$, or $|\gamma_i| = |\omega_i| = 1$ while $|\gamma_j| = |\omega_j| = k - 1$ for *every* $j \neq i$. For $k \ge 3$ and $n \ge 3$, two distinct indices $j_1 \neq j_2$ cannot both hold blocks of size $k - 1$ inside a $k$-element set, and for $n = 2$ the symmetric roles of the size-$1$ and size-$(k - 1)$ blocks force $\gamma = \omega$ as well (`wnuLiteralEquiv_iff_eq`). Consequently, the literal quotient `wnuLiteralMinion k hk` contains no $k$-ary WNU operation, even though it admits the identity homomorphism to itself (`Papers.arxiv_2504_04639.le_wnu_literal_refutation` in `WNUMinion.lean`). Replacing the universal quantifier over $j \neq i$ by the existential form used in the author's proof (`main.tex:2871-2873`) — two partitions are equivalent iff they are equal or share a singleton block at some index $i$ and a $(k - 1)$-block at some distinct index $j$ (`WNUEquiv`, `wnuMinion`) — restores Lemma 8.5 (`hasMinionHom_wnuMinion_iff`), Corollary 8.6 (`hasMinionHom_allWnuMinion_iff`), and all four WNU undecidability results in Theorem 1.2 (`th_minor_identities_main`) with the exact arity bound $|A| \le 3$ (`K_3^4`).

2. **Description $\mathcal{D}$ for Claim 3 of Section 6.3.2 (`main.tex:2066-2073`, `arXiv:2504.04639`)**: Under the literal 4-element binary description `blpGridDescOrig` $= \{U^{\mathcal{I}}, O^{\mathcal{I}}, D_{1/2}, D_{1/3}\}$, the element $x = (1/5, 4/5) \notin D_{1/2} \cup D_{1/3}$ is $\mathcal{D}_{\mathrm{orig}}$-equivalent to its coordinate swap $(4/5, 1/5)$ (since none of $1/5, 4/5, 1$ except $1$ belongs to $U^{\mathcal{I}}$, and $1/5, 4/5$ are outside $U^{\mathcal{I}}$), and similarly $y = (1/5, 1/5, 3/5)$ is $\mathcal{D}_{\mathrm{orig}}$-equivalent to both cyclic shifts $(3/5, 1/5, 1/5)$ and $(1/5, 3/5, 1/5)$ while $y^{(1, 2, 2)} = x$. Thus both defining formulas $\varphi_{1/2}(x)$ and $\varphi_{1/3}(x)$ are satisfied in $\mathscr{M}_{\mathrm{BLP}} / \mathcal{D}_{\mathrm{orig}}$ by $x \notin D_{1/2} \cup D_{1/3}$ (`Papers.arxiv_2504_04639.blpGrid_claim3_literal_refutation` in `BLPGridBase.lean`). Extending the description by the two binary threshold predicates $D_{<1/2} = \{f \in \mathscr{M}_{\mathrm{BLP}}(2) \mid f(1) < 1/2\}$ and $D_{<1/3} = \{f \in \mathscr{M}_{\mathrm{BLP}}(2) \mid f(1) < 1/3\}$ (`blpGridDesc`) remains finite of arity $2$, makes both $\varphi_{1/2}$ and $\varphi_{1/3}$ exact internal definitions (`blpGrid_quot_half_of_swap`, `blpGrid_quot_third_of_cyc`), and establishes Theorem 3.2 (`th_BLP_main`) on the exact complete template $K_2^5$.

3. **Origin element $O^{\mathcal{I}}$ in the AIP super-grid interpretation (`main.tex:1382`, `arXiv:2504.04639`)**: In `main.tex:1382`, the origin predicate $O^{\mathcal{I}} \subseteq \mathscr{M}_{\mathrm{AIP}}(4)$ is printed as $\{(1, 1, 1, -4)\}$, whose coordinates sum to $-1$ rather than $1$. The formalization uses the intended element $(1, 1, 1, -2) \in \mathscr{M}_{\mathrm{AIP}}(4)$ (`aipSuperInterp` in `AIPSuperGridBase.lean`), since $1 + 1 + 1 + (-2) = 1$.

## Module Structure

- **Foundations & Minions**: `Relational.lean`, `Minions.lean`, `MinionEncodings.lean`, `MinorConditions.lean`, `Closures.lean`, `EncodedBridge.lean`.
- **Complexity, Log-Space, and Reductions**: `LogSpaceList.lean`, `Complexity.lean`, `SPMC.lean`, `SPMCBack.lean`, `Reductions.lean`.
- **Sources of Hardness, Undecidability, and Non-Computability**: `SourcesBase.lean`, `SourcesHanf.lean`, `SourcesTriangles.lean`, `BinaryNTM.lean`, `BigNTMCompile.lean`, `BigNTMSim.lean`, `BigNTMSimP2.lean`, `BigNTMSimStep.lean`, `SourcesHardnessTM.lean`, `SourcesHardnessGrid.lean`, `SourcesHardnessSuperGrid.lean`.
- **Coordinate Recovery and Generic Pattern Engine**: `GridCompRoots.lean`, `GridCoords1D.lean`, `GridCoords.lean`, `SuperGridCoords1D.lean`, `SuperGridCoords1DSpec.lean`, `SuperGridCoords.lean`, `PatternBuilder.lean`, `PatternBlocks.lean`, `PatternAssign.lean`.
- **Algorithmic Interpretations & Patterns**: `AIPWarmup.lean`, `AIPSuperGridBase.lean`, `AIPSuperGrid.lean`, `AIPGrid.lean`, `BLPSuperGridBase.lean`, `BLPSuperGrid.lean`, `BLPGridBase.lean`, `BLPGrid.lean`, `BLPAIPBase.lean`, `BLPAIP.lean`.
- **Algebraic Interpretations & Assembly**: `CyclicMinion.lean`, `Cyclic.lean`, `WNUMinion.lean`, `WNU.lean`, `MainResults.lean`, and umbrella `Papers/arxiv_2504_04639.lean`.

## Verification

Built and checked under Lean 4 (`v4.36.0`) using:

- `lake build`
- `lake exe module-system Papers.arxiv_2504_04639`
- `lake exe axioms --module Papers.arxiv_2504_04639`
- `lake exe runLinter --no-build`
