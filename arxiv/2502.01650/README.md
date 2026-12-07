# Solving Infinitary Rubik's Cubes (`arXiv:2502.01650v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jack Edward Tisdell, *"Solving infinitary Rubik's cubes"* (`arXiv:2502.01650v1`), imported via `Papers.arxiv_2502_01650`.

## Source & Attribution

- **Title**: *Solving infinitary Rubik's cubes*
- **Author(s)**: Jack Edward Tisdell
- **Copyright**: Copyright © 2025 Jack Edward Tisdell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01650 (`arXiv:2502.01650v1`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations in `Papers/arxiv_2502_01650.lean` and its 12 submodules live in `namespace Papers.arxiv_2502_01650` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.
- Covers all numbered definitions, observations, lemmas, theorems, corollaries, and constructions in Sections 2–5 and Section 7 of `arXiv:2502.01650v1` across odd/even and edged/edgeless cubes parameterized uniformly over any universe-polymorphic layer index type `L : Type u` (`Section 6` states open questions without formal theorem claims).

## Formalization Notes

- **Missing four-per-color / accessibility hypothesis in Lemma 15 (`lemma:cluster_product_soln`)** (`infinitary_Rubiks_cube.tex:549-552`, `arXiv:2502.01650v1`, Section 5):
  - As stated, Lemma 15 assumes only that all clusters intersecting $X \times Y$ share a common configuration $h$, omitting the hypothesis that the configuration is accessible (or equivalently that $h$ contains four cells of each of the six legal colors), even though its proof (`infinitary_Rubiks_cube.tex:557`) appeals directly to Lemma 14 (`lemma:cluster_solution`), which assumes accessibility. Without this condition, basic twists cannot solve an arbitrary shared cluster pattern because they preserve color multiplicities within each cluster. (The statement also writes $Y \subset \{0\} \times L$ as a minor typographical slip for $Y \subset \{0\} \cup L$.)
  - **Counterexample**: `Papers.arxiv_2502_01650.lemma_cluster_product_soln_unconstrained_counterexample` (`Papers/arxiv_2502_01650/ParallelMoves.lean`) exhibits the legal constant-red configuration `fun _ => some .red` on `EdgelessCube ℕ` with disjoint nonempty subsets $X = \{1\}$ and $Y = \{2\}$ where no basic sequence solves `clusterSet (Cell.mkFront (.pos 1) (.pos 2))`.
  - **Sharp repair**: `Papers.arxiv_2502_01650.lemma_cluster_product_soln` adds the sharp hypothesis `hh : h.HasFourPerColor` (with $X \subseteq L$ and $Y \subseteq \{0\} \cup L$), and `Papers.arxiv_2502_01650.lemma_cluster_product_soln_of_accessible` derives `h.HasFourPerColor` from `IsAccessible f`, `f.IsLegal`, and nonemptiness of `X` and `Y`. All downstream results (`thm_edgeless_countable_solution`, `cor_edgeless_godsNumber`, `lemma_std_access`, `thm_inclusions`) hold unconditionally as stated.

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2502_01650.lean` | All | Top-level umbrella re-exporting all 12 submodules |
| `Papers/arxiv_2502_01650/Coords.lean` | §2 | `Parity`, `CubeKind`, `Sign`, `Axis`, `Layer`, `ExtCoord` |
| `Papers/arxiv_2502_01650/Cells.lean` | §2, §4 | `Face`, `Cell`, `EdgelessCube`, `EdgedCube`, even variants, edge/corner coupling |
| `Papers/arxiv_2502_01650/Clusters.lean` | §2, §3 | `quarterTurn`, `OctaRot`, `clusterSet`, Front Upper-Right representatives $\mathcal{D}$ |
| `Papers/arxiv_2502_01650/Defs.lean` | §2 | `CubeColor`, `Labelling`, `Config`, `fSolved`, `BasicTwist`, `BasicSeq` ($\mathbf{m}_L$) |
| `Papers/arxiv_2502_01650/TransfiniteSeq.lean` | §2 | Transfinite `trace`/`act`, convergence, accessibility, `godsNumber`, $\mathbf{m}_L/{\sim}$, $G_L$ |
| `Papers/arxiv_2502_01650/UniversalConvergence.lean` | §3 | Observations 1–2, Cor. 4, Lemmas 3, 5–7, Remark, $\mathrm{UC}_L$ group & $S_{24}$ bound |
| `Papers/arxiv_2502_01650/EdgedSolvability.lean` | §4 | Lemmas 8–9, Theorem 10, Corollary 11 (`cor_edged_godsNumber`, $\le \omega_{\alpha+1}$) |
| `Papers/arxiv_2502_01650/ClusterMoves.lean` | §5.1 | Observation 12, Observation 13 (`obs:four`), $A_{24}$ parity, Schütze 3-cycle, Lemma 14 |
| `Papers/arxiv_2502_01650/ParallelMoves.lean` | §5.2 | Repaired Lemma 15, target-relative parallelization, unconstrained counterexample, `IsStandard` |
| `Papers/arxiv_2502_01650/EdgelessAlgorithm.lean` | §5.3 | Theorem 16 ($\le \omega^2$ solve), Corollary 17 ($\le \omega^2$ God's number), Lemma 18 |
| `Papers/arxiv_2502_01650/ConfigSpace.lean` | §5.3 | Theorem 19 (`thm_inclusions`), even standardness, finite asymmetry, diagonal realization |
| `Papers/arxiv_2502_01650/WellOrderCoding.lean` | §7 | Observation 20 (`wellOrderOrdinalEmbedding`, $\lvert L \rvert^+ \le \lvert \text{legal accessible} \rvert$) |

## Formalized Results

- **Section 3 (General observations & $\mathrm{UC}_L$)**: `illegality_persistent`, `BasicSeq.ucBij` (`obs:uc_bijective`), `isUniversallyConvergent_iff_isTwistFinite` (`lemma:UC=TF`), `ucSubmonoid` (`cor:uc_monoid`), `sameAction_iff_act_idLabelling` (`lemma:equiv_id`), `exists_not_uc_act_idLabelling_eq_and_not_sameAction`, `BasicSeq.IsUniversallyConvergent.of_sameAction` (`lemma:un_closed_eq`), and `UCL.instGroup` / `FinCubeGroup.toUCL` / `UCL.orderOf_le_s24Exponent` (`lemma:UC_group`).
- **Section 4 (Edged cube solvability)**: `lemma_color_coupling` (`lemma:color_coupling`), `lemma_edged_convergence` (`lemma:edged_convergence`), `thm_edged_group` / `edged_scramble_solvable` / `isSolvable_of_isAccessible_edged` (`thm:edged_group`), and `cor_edged_godsNumber` / `cor_edgedCube_godsNumber` / `exists_isTwistFinite_of_lt_succ_ord` (`cor:edged_GN`).
- **Section 5 (Countable edgeless algorithm & configuration space)**: `exists_convergentOver_fSolved_sq_not_convergent` (Obs. 12), `natCard_color_in_cluster_eq_four` (`obs:four`), `lemma_cluster_solution` (`lemma:cluster_solution`), `lemma_cluster_product_soln` / `lemma_cluster_product_soln_of_accessible` / `lemma_cluster_product_soln_unconstrained_counterexample` (`lemma:cluster_product_soln`), `lemma_std_access` (`lemma:std_access`), `thm_edgeless_countable_solution` / `thm_edgeless_aleph0_solution` (`thm:edgeless_countable_solution`), `cor_edgeless_godsNumber` / `cor_edgelessCube_godsNumber` (`cor:GN_edgeless`), `thm_inclusions` / `thm_inclusions_aleph0` (`thm:inclusions`), `isStandard_even_iff`, `isAccessible_of_finite_nonFaceInvariant`, and `exists_accessible_diagonal_patterns`.
- **Section 7 (Coding well-orders)**: `codeWellOrderSeq`, `codeWellOrderConfig`, `rel_iff_codeWellOrderConfig_frontInnerCell_eq_orange`, `codeWellOrderConfig_injective`, `wellOrderOrdinalEmbedding`, `edgedWellOrderOrdinalEmbedding`, `edgelessWellOrderOrdinalEmbedding`, and `succ_card_le_card_legal_accessible`.
