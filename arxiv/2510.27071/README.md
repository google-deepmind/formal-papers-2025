# Multilevel Constructions of Constant Dimension Codes (`arXiv:2510.27071v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, example, lemma, theorem, corollary, and numerical bound
in Dengming Xu and Mengmeng Li, *"Multilevel constructions of constant dimension codes based on
one-factorization of complete graphs"* (`arXiv:2510.27071v1`, `limm1111.tex`).

All definitions, proofs, and numerical evaluations are formalized under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero
external megatheorems. Remark 3.1 (`limm1111.tex:808`, noting informally that an analogous
construction can be carried out when `t` is odd without stating a closed-form theorem) and the
qualitative remark in Section 4 (`limm1111.tex:1209`, noting that optimal FDRMCs are not known
for some individual Ferrers diagrams in the construction) are prose observations rather than
formalized claims.

## Source & Attribution

- **Title**: *Multilevel constructions of constant dimension codes based on one-factorization of complete graphs*
- **Author(s)**: Dengming Xu, Mengmeng LI
- **Copyright**: Copyright © 2025 Dengming Xu, Mengmeng LI (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.27071 (`arXiv:2510.27071v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Reused Foundational Carriers

- `PaperLib.InformationTheory.Coding.ConstantDimCode` (`SubspaceCode.IsConstantDimCode`, `SubspaceCode.IsMinDistCode`, `SubspaceCode.subspaceDist`, `SubspaceCode.maxCodeCard`)
- `PaperLib.InformationTheory.Coding.FerrersDiagram` (`RankMetric.FerrersDiagram`, `RankMetric.finrank_le_nuMin`, `RankMetric.skewPolyEval`)
- `PaperLib.Combinatorics.EdgeColoring.Factorization` (`SimpleGraph.IsKFactorization`, `SimpleGraph.roundRobinFactor`, `SimpleGraph.exists_isKFactorization_top_of_even_card`)
- `PaperLib.FieldTheory.Finite.SubfieldLattice` (`IntermediateField.frobeniusPow`)
- `TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce` and `TauCeti.FieldTheory.Finite.FrobeniusFixed`

## Module Map

- `Papers/arxiv_2510_27071.lean` — Root importer re-exporting all formalization modules.
- `Papers/arxiv_2510_27071/FerrersRankMetric.lean` — Rank distance, linear MRD codes, rectangular Ferrers diagrams (`RectFerrersDiagram`), transposition duality, Example 2.1, FDRMCs, and Lemma 2.4 (`nuMin`).
- `Papers/arxiv_2510_27071/OptimalFDRMC.lean` — Existence of linear MRD codes and optimal FDRMC constructions (Lemmas 2.5–2.9).
- `Papers/arxiv_2510_27071/MultilevelPending.lean` — Theorem 2.1 (`liftedCode_of_isLinearMRDCode`), $\overline{A}_q(n, d, k)$ (`maxLMRDCodeCard`), RREF and identifying vectors, Example 2.2, Lemmas 2.11–2.12, multilevel construction, quasi-pending blocks (Definition 2.13, Lemma 2.14), and Lemma 2.15 (`exists_isWeightTwoPartition_of_even`, `exists_isWeightTwoPartition_of_odd`).
- `Papers/arxiv_2510_27071/BlockFDRMC.lean` — Upper-triangular block FDRMC construction (`exists_isFDRMC_upperTriBlock`) and the `[2, 2, 4, 4, 4, 4, 6]` code of Table 3.
- `Papers/arxiv_2510_27071/SkeletonConstruction.lean` — Vector extension `extendVec`, identifying vector classes $\mathcal{A}, \mathcal{B}_i, \mathcal{B}, \mathcal{C}$, quasi-pending block compatibility, residual diagrams, and Theorem 3.1 (`theorem3_1_constructedCodeD`).
- `Papers/arxiv_2510_27071/SmallF2Code.lean` — Explicit 10-dimensional `[[2, 4, 5, 5, 6, 6], 10, 4]_2` FDRMC (`exists_isFDRMC_245566_ten`).
- `Papers/arxiv_2510_27071/SmallFDRMC.lean` — Optimal `[[2, 2, 4, 4, 6, 6], 8, 4]_q` FDRMC over all finite fields (`exists_isOptimalFDRMC_224466`).
- `Papers/arxiv_2510_27071/CardinalityB.lean` — Section 3.2.1 Ferrers diagram dimensions and exact cardinality formula $|\mathscr{B}|$ (`ncard_codeB_eq`).
- `Papers/arxiv_2510_27071/CardinalityC.lean` — Section 3.2.2 Ferrers diagram dimensions, Tables 1–2, and exact cardinality formula $|\mathscr{C}|$ (`ncard_codeC_eq`).
- `Papers/arxiv_2510_27071/MainTheorem.lean` — Theorem 3.2 (`maxLMRDCodeCard_ge_of_ge_six`, `maxLMRDCodeCard_ge_of_eq_five`).
- `Papers/arxiv_2510_27071/ApplicationsCore.lean` — Quasi-pending lifting helpers, Corollary 3.3 (`maxLMRDCodeCard_16_8_6_ge`), and Corollary 3.4 (`maxLMRDCodeCard_18_8_6_ge`).
- `Papers/arxiv_2510_27071/ApplicationsCor35.lean` — Table 3 (`table3VecA`, `table3VecB`, `table3VecC`) and Corollary 3.5 (`maxLMRDCodeCard_17_8_6_ge`).
- `Papers/arxiv_2510_27071/ApplicationsCor36.lean` — Table 4 (`table4VecA`, `table4VecB`, `table4VecC`, `table4Nu9`, `table4Nu10`) and Corollary 3.6 (`maxLMRDCodeCard_19_8_6_ge`).
- `Papers/arxiv_2510_27071/ApplicationsTable5.lean` — Table 5 numerical bounds (`table5_*`) and Theorem 3.2 parameter-branch witnesses.
- `## Formalization Notes` — Formalization notes log (`None.`).

## Paper-to-Lean Correspondence

| Paper Reference (`limm1111.tex`) | Lean Declaration(s) in `Papers.arxiv_2510_27071` |
|:--- |:--- |
| §1 Rank metric & MRD codes (`175–193`) | `rankDist`, `IsRankMetricCode`, `IsLinearRankMetricCode`, `IsLinearMRDCode`, `maxLMRDCodeCard` |
| Theorem 2.1 (`\label{mrtheo1}`, `186`) | `liftedCode_of_isLinearMRDCode` |
| Definition 2.2 (`\label{mrDef2}`, `197`) | `RectFerrersDiagram`, `RectFerrersDiagram.IsProper`, `RectFerrersDiagram.transpose`, `RectFerrersDiagram.IsFull` |
| Example 2.1 (`216`) | `example2_1_diagram`, `example2_1_transpose_colHeight` |
| Definition 2.3 (`\label{mrDef3}`, `257`) | `IsFDRMC`, `maxFDRMCDim`, `IsOptimalFDRMC` |
| Lemma 2.4 (`\label{mrlem1}`, `263`) | `RectFerrersDiagram.nuMin`, `finrank_le_nuMin`, `maxFDRMCDim_le_nuMin` |
| Lemma 2.5 (`\label{firstcons}`, `270`) | `exists_isOptimalFDRMC_of_colHeight_ge` |
| Lemma 2.6 (`\label{stcons}`, `278`) | `exists_isOptimalFDRMC_of_missing_dots_le` |
| Lemma 2.7 (`\label{gecons}`, `285`) | `exists_isOptimalFDRMC_of_dvd_chain` |
| Lemma 2.8 (`\label{ratlem}`, `292`) | `blockMultiplesDiagram`, `exists_isOptimalFDRMC_block_multiples` |
| Lemma 2.9 (`\label{comcons}`, `302`) | `blockFerrersDiagram`, `exists_isFDRMC_blockFerrersDiagram` |
| Definition 2.10 (`\label{mrDef1}`, `320`) | `identifyingVec`, `ferrersDiagramOfVec`, `ferrersTableaux` |
| Example 2.2 (`324`) | `example2_2_matrix`, `identifyingVec_example2_2` |
| Lemma 2.11 (`\label{mrlem2.10}`, `339`) | `hammingDist_identifyingVec_le_subspaceDist` |
| Lemma 2.12 (`\label{mrlem2.11}`, `344`) | `subspaceDist_eq_two_mul_rankDist_rrefMatrix` |
| Multilevel construction (`348`) | `multilevelCode_of_isFDRMC` |
| Definition 2.13 (`\label{mrDef2.14}`, `356`) | `RectFerrersDiagram.HasQuasiPendingBlock` |
| Lemma 2.14 (`\label{lempendingblock}`, `360`) | `two_mul_add_two_mul_rank_quasiPendingSubmatrix_le_subspaceDist` |
| Lemma 2.15 (`\label{lempar}`, `371`) | `exists_isWeightTwoPartition_of_even`, `exists_isWeightTwoPartition_of_odd` |
| §3.1 Vector extension & skeleton (`390–464`) | `extendVec`, `extendVec_example`, `idVecA`, `idVecB`, `idVecC`, `classA`, `classB`, `classC` |
| Theorem 3.1 (`\label{theo1}`, `465`) | `constructedCodeD`, `theorem3_1_constructedCodeD` |
| §3.2.1 Component $\mathscr{B}$ (`496–688`) | `dimB`, `exists_isFDRMC_residualDiagramB`, `exists_isOptimalFDRMC_224466`, `cardBFormula`, `ncard_codeB_eq` |
| §3.2.2 Component $\mathscr{C}$ & Tables 1–2 (`689–776`) | `dimC`, `exists_isFDRMC_residualDiagramC`, `exists_isFDRMC_245566_ten`, `cardCFormula`, `ncard_codeC_eq` |
| Theorem 3.2 (`\label{myth2}`, `780`) | `mainBoundGeSix`, `mainBoundEqFive`, `maxLMRDCodeCard_ge_of_ge_six`, `maxLMRDCodeCard_ge_of_eq_five` |
| Corollary 3.3 (`\label{coro1686}`, `817`) | `maxLMRDCodeCard_16_8_6_ge` |
| Corollary 3.4 (`\label{coro1886}`, `831`) | `maxLMRDCodeCard_18_8_6_ge` |
| Corollary 3.5 & Table 3 (`\label{coro1786}`, `876–976`) | `table3VecA`, `table3VecB`, `table3VecC`, `maxLMRDCodeCard_17_8_6_ge` |
| Corollary 3.6 & Table 4 (`\label{coro1986}`, `981–1157`) | `table4VecA`, `table4VecB`, `table4VecC`, `table4Nu9`, `table4Nu10`, `maxLMRDCodeCard_19_8_6_ge` |
| Table 5 & Remark (`1159–1203`) | `table5_16_8_6_q2` .. `table5_19_8_6_q4` |
