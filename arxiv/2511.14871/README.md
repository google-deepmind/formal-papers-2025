# Formalization of *On Fair and Tolerant Colorings of Graphs* (`arXiv:2511.14871`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Fair and Tolerant Colorings of Graphs*
- **Author(s)**: Saeed Shaebani
- **Copyright**: Copyright © 2025 Saeed Shaebani (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2511.14871> (`arXiv:2511.14871v2`, `arXiv math.CO (2025)`,
  publication date `2025-11-21`; compiled LaTeX source in
  `FAT_3rd_Edition_Arxiv.tex`, superseding the unreferenced earlier
  journal-submission subset `FAT_Submitted_to_DAMJOURNAL.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>, legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided
  without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2511_14871.lean`,
  `Papers/arxiv_2511_14871/*.lean`, and `Papers/arxiv_2511_14871/README.md`) is an AI-generated
  adaptation translating and verifying the definitions, constructions, remarks, questions, and
  theorems of the preprint in Lean 4. No endorsement by or affiliation with the original author or
  copyright holder is implied.

## Mathematical Scope

- **Scope**: Formalizes every compiled mathematical definition, structural identity, cited
  prerequisite, remark, question, and theorem in Sections 1–3 of
  `FAT_3rd_Edition_Arxiv.tex`, under the paper's explicit standing
  domain of finite nonempty simple graphs (`SimpleGraph V` with `[Fintype V] [Nonempty V]`). All
  cited structural results of Beers and Mulas (`arXiv:2510.18494`)—including the parameter relation
  $\beta + (k - 1)\alpha = 1$, the connected minimum-degree bound $\chi^{\mathrm{FAT}}(G) \le
  \delta(G) + 1$, and the trichotomy between $\chi^{\mathrm{FAT}}$ and $\chi$—are proved from first
  principles in `Papers.arxiv_2511_14871.Prerequisites.Combinatorics.SimpleGraph.FairTolerantColoring`.

## Formalization Notes

None.

## Module Architecture

| Module | Source Coverage | Mathematical Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2511_14871.Prerequisites.Combinatorics.SimpleGraph.FairTolerantColoring` | Section 1 (`lines 166–243`) & Beers–Mulas (`arXiv:2510.18494`) | Paper-independent theory of Fair and Tolerant vertex colorings and partitions (`SimpleGraph.IsFairTolerantColoringWith`, `SimpleGraph.IsFairTolerantPartitionWith`), FAT $k$-colorability (`SimpleGraph.IsFairTolerantColorable`), FAT chromatic number `SimpleGraph.fatChromaticNumber`, parameter relation $\beta + (k - 1)\alpha = 1$, proper-coloring specialization at $\beta = 0$, component bounds, connected minimum-degree bound $\chi^{\mathrm{FAT}}(G) \le \delta(G) + 1$, exact values on $\overline{K}_V$ and $K_V$, and trichotomy witnesses. |
| [`Defs.lean`](Papers/arxiv_2511_14871/Defs.lean) | Section 1 (`lines 166–243`) & graph families | Paper-scoped abbreviations and Beers–Mulas prerequisites inside `namespace Papers.arxiv_2511_14871`, plus the five canonical graph families (`uniformDisjointCliquesGraph`, `splitDisjointCliquesGraph`, `crownBipartiteGraph`, `cliquePendantTrianglesGraph`, `cliquePendantEdgeGraph`) instantiated on `SimpleGraph.sigmaGraph`, `SimpleGraph.sum`, `SimpleGraph.crownGraph`, `SimpleGraph.corona`, and `SimpleGraph.cliqueWithPendant`. |
| [`Disconnected.lean`](Papers/arxiv_2511_14871/Disconnected.lean) | Section 2.1 (`lines 301–556`) | Disjoint-clique analyses for `Papers.arxiv_2511_14871.uniformDisjointCliquesGraph` and `Papers.arxiv_2511_14871.splitDisjointCliquesGraph`, Theorems 2.1 and 2.2, Remark 2 (resolutions of Questions 1–5 within disconnected graphs), and Remark 3 (negative resolution of Question 6 via $\chi^{\mathrm{FAT}}(G) > 1$ for finite nonempty disconnected graphs). |
| [`Connected.lean`](Papers/arxiv_2511_14871/Connected.lean) | Section 2.2 (`lines 561–784`) | Crown bipartite graphs `Papers.arxiv_2511_14871.crownBipartiteGraph` ($K_{n,n} - M$) and pendant-triangle clique graphs `Papers.arxiv_2511_14871.cliquePendantTrianglesGraph` ($K_n$ with $\frac{n - 1}{2}$ pendant triangles per vertex), Theorem 2.3, and Remark 4 (resolutions of Questions 1–5 within connected graphs). |
| [`General.lean`](Papers/arxiv_2511_14871/General.lean) | Section 3 (`lines 786–872`) & Section 1 (Questions 1–5) | Clique-plus-pendant-edge construction `Papers.arxiv_2511_14871.cliquePendantEdgeGraph` (with $n = 2$ sharpness witness), Theorem 3.1, and Remark 5 (unrestricted resolutions of Questions 1–5 across all finite nonempty simple graphs). |
| [`../arxiv_2511_14871.lean`](Papers/arxiv_2511_14871/) | Umbrella | Public re-export of all paper modules. |

## Source Correspondence

| Compiled Source Item (`FAT_3rd_Edition_Arxiv.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1, $e(v, S) := \lvert S \cap N(v) \rvert$ (`lines 166–170`) | `Papers.arxiv_2511_14871.neighborInterCard`, `SimpleGraph.neighborInterCard_def` |
| Section 1, FAT $k$-coloring (`lines 176–188`) | `Papers.arxiv_2511_14871.IsFairTolerantColoringWith`, `Papers.arxiv_2511_14871.IsFairTolerantPartitionWith`, `Papers.arxiv_2511_14871.IsFairTolerantColoring`, `Papers.arxiv_2511_14871.IsFairTolerantColorable`, `SimpleGraph.isFairTolerantColoringWith_iff_isFairTolerantPartitionWith` |
| Section 1, parameter identity $\beta + (k - 1)\alpha = 1$ (`lines 199–206`) | `Papers.arxiv_2511_14871.beta_add_sub_one_mul_alpha_eq_one`, `SimpleGraph.IsFairTolerantColoringWith.beta_add_card_sub_one_mul_alpha_eq_one` |
| Section 1, FAT chromatic number $\chi^{\mathrm{FAT}}(G)$ (`lines 210–217`) | `Papers.arxiv_2511_14871.fatChromaticNumber`, `Papers.arxiv_2511_14871.one_le_fatChromaticNumber`, `Papers.arxiv_2511_14871.fatChromaticNumber_le_card`, `SimpleGraph.isFairTolerantColorable_fatChromaticNumber` |
| Section 1, Remark 1 on nonempty color classes (`lines 221–230`) | `Papers.arxiv_2511_14871.monochromatic_fat_degree_eqs` |
| Section 1, Beers–Mulas trichotomy (`lines 233–242`) | `Papers.arxiv_2511_14871.exists_connected_fatChromaticNumber_trichotomy`, `Papers.arxiv_2511_14871.exists_fatChromaticNumber_trichotomy` |
| Section 1, Question 1 (`lines 247–249`) | `Papers.arxiv_2511_14871.unbounded_above_and_below_fatChromaticNumber_sub_chromaticNumber`, `Papers.arxiv_2511_14871.unbounded_above_and_below_chromaticNumber_sub_fatChromaticNumber` |
| Section 1, Question 2 (`lines 253–258`) | `Papers.arxiv_2511_14871.not_exists_bound_fatChromaticNumber_of_chromaticNumber`, `Papers.arxiv_2511_14871.not_exists_bound_fatChromaticNumber_of_chromaticNumber_univ` |
| Section 1, Question 3 (`lines 267–273`) | `Papers.arxiv_2511_14871.not_exists_bound_chromaticNumber_of_fatChromaticNumber`, `Papers.arxiv_2511_14871.not_exists_bound_chromaticNumber_of_fatChromaticNumber_univ` |
| Section 1, Question 4 (`lines 277–281`) | `Papers.arxiv_2511_14871.exists_seq_chromaticNumber_one_tendsto_fatChromaticNumber` |
| Section 1, Question 5 (`lines 285–288`) | `Papers.arxiv_2511_14871.exists_seq_fatChromaticNumber_one_tendsto_chromaticNumber` |
| Section 2.1, Theorem 2.1 (`lines 307–416`) | `Papers.arxiv_2511_14871.uniformDisjointCliquesGraph`, `Papers.arxiv_2511_14871.fatChromaticNumber_uniformDisjointCliquesGraph`, `Papers.arxiv_2511_14871.exists_not_connected_chromaticNumber_eq_and_fatChromaticNumber_eq` |
| Section 2.1, Theorem 2.2 (`lines 420–503`) | `Papers.arxiv_2511_14871.splitDisjointCliquesGraph`, `Papers.arxiv_2511_14871.fatChromaticNumber_splitDisjointCliquesGraph`, `Papers.arxiv_2511_14871.exists_not_connected_fatChromaticNumber_eq_and_chromaticNumber_eq` |
| Section 2.1, Remark 2 (`lines 513–527`) | `Papers.arxiv_2511_14871.exists_seq_not_connected_chromaticNumber_eq_tendsto_fatChromaticNumber`, `Papers.arxiv_2511_14871.not_exists_bound_fatChromaticNumber_of_chromaticNumber_not_connected`, `Papers.arxiv_2511_14871.exists_seq_not_connected_fatChromaticNumber_eq_tendsto_chromaticNumber`, `Papers.arxiv_2511_14871.not_exists_bound_chromaticNumber_of_fatChromaticNumber_not_connected`, `Papers.arxiv_2511_14871.unbounded_fatChromaticNumber_sub_chromaticNumber_not_connected`, `Papers.arxiv_2511_14871.unbounded_chromaticNumber_sub_fatChromaticNumber_not_connected` |
| Section 2.1, Question 6 (`lines 541–543`) | `Papers.arxiv_2511_14871.not_exists_not_connected_fatChromaticNumber_eq_one`, `Papers.arxiv_2511_14871.not_exists_not_connected_fatChromaticNumber_eq_one_and_chromaticNumber_eq` |
| Section 2.1, Remark 3 (`lines 549–556`) | `Papers.arxiv_2511_14871.natCard_connectedComponent_le_fatChromaticNumber`, `Papers.arxiv_2511_14871.one_lt_fatChromaticNumber_of_not_connected` |
| Section 2.2, Beers–Mulas bound $\chi^{\mathrm{FAT}}(G) \le \delta(G) + 1$ (`lines 593–594`) | `Papers.arxiv_2511_14871.fatChromaticNumber_le_minDegree_add_one_of_connected`, `SimpleGraph.fatChromaticNumber_le_ncard_neighborSet_add_one_of_connected`, `SimpleGraph.fatChromaticNumber_le_degree_add_one_of_connected` |
| Section 2.2, Theorem 2.3 (`lines 567–756`) | `Papers.arxiv_2511_14871.crownBipartiteGraph`, `Papers.arxiv_2511_14871.fatChromaticNumber_crownBipartiteGraph`, `Papers.arxiv_2511_14871.cliquePendantTrianglesGraph`, `Papers.arxiv_2511_14871.fatChromaticNumber_cliquePendantTrianglesGraph`, `Papers.arxiv_2511_14871.exists_connected_chromaticNumber_two_and_fatChromaticNumber_two` |
| Section 2.2, Remark 4 (`lines 767–783`) | `Papers.arxiv_2511_14871.exists_seq_connected_chromaticNumber_two_tendsto_fatChromaticNumber`, `Papers.arxiv_2511_14871.not_exists_bound_fatChromaticNumber_of_chromaticNumber_connected`, `Papers.arxiv_2511_14871.exists_seq_connected_fatChromaticNumber_two_tendsto_chromaticNumber`, `Papers.arxiv_2511_14871.not_exists_bound_chromaticNumber_of_fatChromaticNumber_connected`, `Papers.arxiv_2511_14871.unbounded_fatChromaticNumber_sub_chromaticNumber_connected`, `Papers.arxiv_2511_14871.unbounded_chromaticNumber_sub_fatChromaticNumber_connected` |
| Section 3, Theorem 3.1 (`lines 793–859`) | `Papers.arxiv_2511_14871.cliquePendantEdgeGraph`, `Papers.arxiv_2511_14871.fatChromaticNumber_cliquePendantEdgeGraph`, `Papers.arxiv_2511_14871.fatChromaticNumber_cliquePendantEdgeGraph_two`, `Papers.arxiv_2511_14871.exists_chromaticNumber_one_and_fatChromaticNumber_one` |
| Section 3, Remark 5 (`lines 864–871`) | `Papers.arxiv_2511_14871.unbounded_above_and_below_fatChromaticNumber_sub_chromaticNumber`, `Papers.arxiv_2511_14871.unbounded_above_and_below_chromaticNumber_sub_fatChromaticNumber`, `Papers.arxiv_2511_14871.not_exists_bound_fatChromaticNumber_of_chromaticNumber`, `Papers.arxiv_2511_14871.not_exists_bound_chromaticNumber_of_fatChromaticNumber`, `Papers.arxiv_2511_14871.exists_seq_chromaticNumber_one_tendsto_fatChromaticNumber`, `Papers.arxiv_2511_14871.exists_seq_fatChromaticNumber_one_tendsto_chromaticNumber` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2511_14871
```
