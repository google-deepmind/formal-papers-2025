# Formalization of `arxiv-2507.15472`: *Trees with extremal Laplacian eigenvalue multiplicity*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Vinayak Gupta, Gargi Lather, and R. Balaji, *Trees with extremal Laplacian eigenvalue multiplicity* (`arXiv:2507.15472v1`, *Discrete Mathematics*, 2026), constructed from the compiled paper source `journal_submission.tex` (lines 1–1130 up to `\end{document}`, plus the inspected figures `p-1final.pdf` and `diag.png`; non-included source fragments `name.tex` and `p-2.tex` and post-`\end{document}` text are excluded). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `megatheorem` axioms and zero open-conjecture assumptions; all three boundary/typographical statement discrepancies discovered during formalization are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Formalization Notes

Documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`:

1. **Missing `0 < q` restriction in Theorem 1 and Theorem 3**: disproved for unrestricted `q = 0` on `SimpleGraph.quartetTree` (`Papers.arxiv_2507_15472.quartetTree_counterexample_unrestricted_q`) and repaired by `0 < q`.
2. **Degenerate single-vertex tree `|V(T)| = 1` in Theorem 1 and Theorem 5**: disproved on `SimpleGraph.pathGraph 1` (`Papers.arxiv_2507_15472.pathGraph_one_counterexample_subsingleton`) and repaired by `[Nontrivial V]`.
3. **Omission of "pendant" in Example 1 (line 1085)**: disproved over arbitrary distinct vertices on `(pathGraph 6).adjoinLeaf (1 : Fin 6)` (`Papers.arxiv_2507_15472.example_diag_counterexample_all_vertices`) and proved for distinct pendant vertices (`Papers.arxiv_2507_15472.example_diag_leaves_and_laplacianMultiplicity_one`).

### Source Notes and Errata for `arxiv-2507.15472`

Paper: Vinayak Gupta, Gargi Lather, and R. Balaji, *Trees with extremal Laplacian eigenvalue multiplicity* (`arXiv:2507.15472v1`, compiled source `journal_submission.tex`, lines 1–1130).

All three items below document minor repairable statement discrepancies in the compiled source text, each paired with its exact source location, mathematical explanation, a compiling Lean 4 counterexample theorem under standard Lean axioms satisfying all remaining hypotheses, and the corresponding sharp amended theorem in `Papers.arxiv_2507_15472`.

---

### 1. Missing positivity condition `0 < q` in Theorem 1 and Theorem 3

1. **Source location**:
   - `journal_submission.tex`, lines 240–246 (Theorem 1, item `(ii)`) and lines 1011–1017 (Theorem 3, item `(ii)`), `arXiv:2507.15472v1`: both state *"there exists an integer $q$ such that ... $d(\alpha, \beta) \equiv 2q \pmod{2q + 1}$"* without requiring $q > 0$ (contrast Lemma 6, line 482, which explicitly requires *"a positive integer $q$"*).
2. **Counterexample explanation**:
   - When $q = 0$ (or $q = -1$), the modulus is $2q + 1 = \pm 1$, so the congruence $d(\alpha, \beta) \equiv 2q \pmod{2q + 1}$ holds trivially for **every** pair of vertices in **every** tree. In the proof of `(ii) => (i)` of Theorem 3 (line 1020), the paper invokes Lemma 9 with an integer $b \in [0, q)$, which is empty when $q \le 0$ and therefore produces no eigenvalue.
   - Concretely, let $T$ be the 6-vertex 4-leaf caterpillar (`SimpleGraph.quartetTree` on `Fin 6`, having adjacent degree-3 vertices `0` and `1` with leaves `2, 3` at `0` and `4, 5` at `1`). Then $T$ is a non-path finite tree with $|\mathbf{p}(T)| = 4$, and $q = 0$ satisfies $d(\alpha, \beta) \equiv 0 \pmod{1}$ for all distinct leaves; however, $d(2, 3) = 2$ and $d(2, 4) = 3$, so no positive odd integer $2q + 1 \ge 3$ can divide both $2 + 1 = 3$ and $3 + 1 = 4$, and consequently $L_T$ has **no** eigenvalue of multiplicity $|\mathbf{p}(T)| - 1 = 3$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2507_15472.quartetTree_counterexample_unrestricted_q` (`Papers/arxiv-2507.15472/Examples.lean`).
4. **Sharp amended Lean theorems**:
   - `Papers.arxiv_2507_15472.exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff_nonpath` (Theorem 3, `Papers/arxiv-2507.15472/MainResults.lean`) and `Papers.arxiv_2507_15472.exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff` (Theorem 1, `Papers/arxiv-2507.15472/MainResults.lean`), backed by the strengthened necessity theorem `Papers.arxiv_2507_15472.exists_pos_int_leaves_dist_modEq_of_laplacianMultiplicity` (`Papers/arxiv-2507.15472/Necessity.lean`).

---

### 2. Degenerate single-vertex tree (`|V(T)| = 1`) in Theorem 1 and Theorem 5

1. **Source location**:
   - `journal_submission.tex`, lines 240–246 (Theorem 1) and lines 1047–1049 (Theorem 5), `arXiv:2507.15472v1`: both quantify over *"Let $T$ be a tree"* without excluding the 1-vertex tree $K_1 \cong P_1$ (`|V(T)| = 1`).
2. **Counterexample explanation**:
   - On the 1-vertex path tree $T = P_1$ (`SimpleGraph.pathGraph 1`), the sole vertex has degree $0 \ne 1$, so the pendant set $\mathbf{p}(P_1) = \emptyset$ has cardinality $p = 0$, whereas $\mathrm{spec}_L(P_1) = \{0\}$ has multiplicity $m_{P_1}(0) = 1$.
   - In Theorem 1, condition `(ii)` holds because $P_1$ is a path, while condition `(i)` fails because no eigenvalue in $\mathrm{spec}_L(P_1)$ has multiplicity $p - 1$ (whether $-1 \in \mathbb{Z}$ or $0 \in \mathbb{N}$).
   - In Theorem 5, the congruence $d(\alpha, \beta) \equiv 2 \pmod{3}$ for all distinct $\alpha, \beta \in \mathbf{p}(P_1)$ holds vacuously because $\mathbf{p}(P_1) = \emptyset$, while $1 \notin \mathrm{spec}_L(P_1) = \{0\}$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2507_15472.pathGraph_one_counterexample_subsingleton` (`Papers/arxiv-2507.15472/Examples.lean`).
4. **Sharp amended Lean theorems**:
   - `Papers.arxiv_2507_15472.exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff` (Theorem 1) and `Papers.arxiv_2507_15472.laplacianMultiplicity_one_eq_card_leaves_sub_one_iff` (Theorem 5) in `Papers/arxiv-2507.15472/MainResults.lean`, adding `[Nontrivial V]` ($|V(T)| \ge 2$). (Theorem 3 needs no `[Nontrivial V]` hypothesis because `¬ T.IsFinitePathGraph` already implies `3 ≤ T.leaves.card`.)

---

### 3. Omission of "pendant" in Example 1

1. **Source location**:
   - `journal_submission.tex`, lines 1084–1086 (Example 1, following Figure 2), `arXiv:2507.15472v1`: *"If $\alpha$ and $\beta$ are any two distinct vertices of $T$, then $d(\alpha, \beta) \equiv 2 \pmod{3}$. By Theorem 5, $1$ is an eigenvalue of $L_T$ with multiplicity two."*
2. **Counterexample explanation**:
   - In the 7-vertex tree $T$ of Figure 2 (`diag.png`, represented canonically as `(SimpleGraph.pathGraph 6).adjoinLeaf (1 : Fin 6)`), any two adjacent vertices (such as `none` and `some 1`) are distinct vertices at distance $1 \not\equiv 2 \pmod{3}$. The intended statement — matching the hypothesis of Theorem 5 immediately cited in the next sentence — restricts $\alpha$ and $\beta$ to distinct **pendant** vertices of $T$ (whose pairwise distances are $2, 5, 5 \equiv 2 \pmod{3}$).
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2507_15472.example_diag_counterexample_all_vertices` (`Papers/arxiv-2507.15472/Examples.lean`).
4. **Sharp amended Lean theorem**:
   - `Papers.arxiv_2507_15472.example_diag_leaves_and_laplacianMultiplicity_one` (`Papers/arxiv-2507.15472/Examples.lean`).

## Source & Attribution

- **Title**: *Trees with extremal Laplacian eigenvalue multiplicity*
- **Author(s)**: Vinayak Gupta, Gargi Lather, R. Balaji
- **Copyright**: Copyright © 2025 Vinayak Gupta, Gargi Lather, R. Balaji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15472 (`arXiv:2507.15472v1`); DOI: https://doi.org/10.1016/j.disc.2026.115314; *Discrete Mathematics*, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Architecture

For any nontrivial finite tree $T = (V, E(T))$ with pendant (leaf) set $\mathbf{p}(T)$ (`SimpleGraph.leaves`) and combinatorial Laplacian matrix $L_T$ (`SimpleGraph.lapMatrix ℝ`), the Grone–Merris–Sunder theorem bounds the multiplicity $m_T(\lambda)$ (`SimpleGraph.laplacianMultiplicity`) of every Laplacian eigenvalue $\lambda$ by $|\mathbf{p}(T)| - 1$. The paper characterizes all finite trees attaining equality $m_T(\lambda) = |\mathbf{p}(T)| - 1$, determines the odd-denominator cosine form of any attaining eigenvalue on non-path trees, deduces $\lambda \in [0, 4)$, and characterizes all nontrivial finite trees for which $\lambda = 1$ has multiplicity $|\mathbf{p}(T)| - 1$ via the leaf-distance congruence $d(\alpha, \beta) \equiv 2 \pmod{3}$.

### Reusable Spectral Graph Foundations (`PaperLib/Combinatorics/SpectralGraph/`)

Domain-general spectral graph definitions and cited literature theorems reside in reusable `PaperLib` leaf modules built on `Mathlib` and `PaperLib.Combinatorics.SimpleGraph.{TreeGluing,GraphBurning}`:

- `PaperLib/Combinatorics/SpectralGraph/LaplacianSpectrum.lean`:
  - Real Laplacian eigenspace `SimpleGraph.laplacianEigenspace`, characteristic-root spectrum multiset `SimpleGraph.laplacianSpectrum`, multiplicity `SimpleGraph.laplacianMultiplicity`, equality of geometric and algebraic multiplicities (`SimpleGraph.finrank_laplacianEigenspace_eq_laplacianMultiplicity`), isomorphism invariance, and connected zero-eigenvalue simplicity (`SimpleGraph.Connected.laplacianMultiplicity_zero`).
  - Rank–nullity coordinate-vanishing lemmas (`SimpleGraph.exists_mem_laplacianEigenspace_ne_zero_vanishing`, `SimpleGraph.exists_mem_laplacianEigenspace_ne_zero_of_card_eq_sub_one`), generalizing Lemma 3 to arbitrary finite simple graphs.
  - Leaf-deletion eigenvector restriction (`SimpleGraph.eq_zero_and_induce_mem_laplacianEigenspace_of_mem_leaves`, generalizing Lemma 2) and zero-anchored eigenvector gluing (`SimpleGraph.vertexGlue_mem_laplacianEigenspace_of_eq_zero`, `SimpleGraph.vertexGlue_inl_mem_laplacianEigenspace_of_eq_zero`, `SimpleGraph.mem_laplacianEigenspace_of_union_inter_singleton`, generalizing Lemma 5).
  - Discrete Neumann cosine eigenvectors `SimpleGraph.pathLaplacianCosVec`, explicit path Laplacian spectrum (Theorem 2), simplicity of path eigenvalues, and `SimpleGraph.IsFinitePathGraph`.
- `PaperLib/Combinatorics/SpectralGraph/TreeLaplacian.lean`:
  - Major (branch) vertex finset `SimpleGraph.majorVertices`, canonical geodesic path isomorphism `SimpleGraph.IsTree.uniquePathGraphIso`, tree degree-balance identity, and major-vertex characterization of path vs. non-path trees.
  - Path-support concentration of tree Laplacian eigenvectors vanishing on almost all leaves (`SimpleGraph.IsTree.eq_zero_majorVertices_of_leaves_eq_zero`, `SimpleGraph.IsTree.eq_zero_outside_uniquePath_of_leaves_eq_zero`, `SimpleGraph.IsTree.induce_uniquePath_mem_laplacianEigenspace_of_leaves_eq_zero`, `SimpleGraph.IsTree.induce_uniquePath_ne_zero_of_leaves_eq_zero`, generalizing Lemma 4).
  - Unconditional proof under standard Lean axioms of the cited Grone–Merris–Sunder Theorem 2.3 (`SimpleGraph.IsTree.laplacianMultiplicity_le_card_leaves_sub_one`), star-tree equality (`SimpleGraph.laplacianMultiplicity_starGraph_one`, `SimpleGraph.laplacianMultiplicity_clawGraph_one`), and the cyclic sharpness witness on $K_3$.

### Paper Modules (`Papers/arxiv-2507.15472/`)

All paper declarations live in `namespace Papers.arxiv_2507_15472` and are re-exported by `Papers/arxiv-2507.15472.lean`:

- `Papers/arxiv-2507.15472/PathDistance.lean`: Lemma 1, Lemma 6 (and geodesic-path lift), and Lemma 7 (plus major-to-major modular distance congruence invariance).
- `Papers/arxiv-2507.15472/Sufficiency.lean`: Lemma 8, Lemma 9, and exact extremal multiplicity `T.laplacianMultiplicity μ = T.leaves.card - 1`.
- `Papers/arxiv-2507.15472/Necessity.lean`: Lemma 10 and joint coprime odd-ratio eigenvalue + positive-modulus necessity.
- `Papers/arxiv-2507.15472/MainResults.lean`: Theorem 1, Theorem 3, Theorem 4, the `[0, 4)` corollary, and Theorem 5.
- `Papers/arxiv-2507.15472/Examples.lean`: concrete extremal trees for orders $4 \le n \le 8$ (Figure 1), Example 1 and Figure 2, and compiling counterexamples for all three formalization notes.

## Source Correspondence

| Source item (`journal_submission.tex`, `arXiv:2507.15472v1`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Grone–Merris–Sunder bound (cited, line 218) | `SimpleGraph.IsTree.laplacianMultiplicity_le_card_leaves_sub_one` | `PaperLib.Combinatorics.SpectralGraph.TreeLaplacian` |
| Path simplicity & star multiplicity (lines 229–231) | `SimpleGraph.IsFinitePathGraph.laplacianMultiplicity_eq_one_of_mem_laplacianSpectrum`, `SimpleGraph.laplacianMultiplicity_starGraph_one`, `SimpleGraph.laplacianMultiplicity_clawGraph_one` | `PaperLib.Combinatorics.SpectralGraph.{LaplacianSpectrum,TreeLaplacian}` |
| Theorem 1 (lines 240–246) | `Papers.arxiv_2507_15472.exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff` | `Papers.arxiv_2507_15472.MainResults` |
| Theorem 2 (lines 302–314) | `SimpleGraph.lapMatrix_mulVec_pathLaplacianCosVec`, `SimpleGraph.laplacianSpectrum_pathGraph`, `SimpleGraph.mem_laplacianEigenspace_pathGraph_iff_exists_smul` | `PaperLib.Combinatorics.SpectralGraph.LaplacianSpectrum` |
| Lemma 1 (lines 320–328) | `Papers.arxiv_2507_15472.pathLaplacianCosVec_eq_zero_iff_of_dist_modEq` | `Papers.arxiv_2507_15472.PathDistance` |
| Lemma 2 (lines 352–359) | `SimpleGraph.eq_zero_and_induce_mem_laplacianEigenspace_of_mem_leaves` | `PaperLib.Combinatorics.SpectralGraph.LaplacianSpectrum` |
| Lemma 3 (lines 375–381) | `SimpleGraph.exists_mem_laplacianEigenspace_ne_zero_of_card_eq_sub_one`, `SimpleGraph.exists_mem_laplacianEigenspace_ne_zero_vanishing` | `PaperLib.Combinatorics.SpectralGraph.LaplacianSpectrum` |
| Lemma 4 (lines 391–403) | `SimpleGraph.IsTree.eq_zero_majorVertices_of_leaves_eq_zero`, `SimpleGraph.IsTree.eq_zero_outside_uniquePath_of_leaves_eq_zero`, `SimpleGraph.IsTree.induce_uniquePath_mem_laplacianEigenspace_of_leaves_eq_zero`, `SimpleGraph.IsTree.induce_uniquePath_ne_zero_of_leaves_eq_zero` | `PaperLib.Combinatorics.SpectralGraph.TreeLaplacian` |
| Lemma 5 (lines 442–447) | `SimpleGraph.vertexGlue_inl_mem_laplacianEigenspace_of_eq_zero`, `SimpleGraph.mem_laplacianEigenspace_of_union_inter_singleton` | `PaperLib.Combinatorics.SpectralGraph.LaplacianSpectrum` |
| Lemma 6 (lines 479–489) | `Papers.arxiv_2507_15472.exists_mem_laplacianEigenspace_pathGraph_of_dist_modEq`, `Papers.arxiv_2507_15472.exists_mem_laplacianEigenspace_uniquePath_of_dist_modEq` | `Papers.arxiv_2507_15472.PathDistance` |
| Lemma 7 (lines 512–518) | `Papers.arxiv_2507_15472.forall_leaves_dist_modEq_iff_majorVertices` | `Papers.arxiv_2507_15472.PathDistance` |
| Lemma 8 (lines 545–563) | `Papers.arxiv_2507_15472.exists_linearIndependent_laplacianEigenspace_of_majorVertices_singleton` | `Papers.arxiv_2507_15472.Sufficiency` |
| Lemma 9 (lines 748–761) | `Papers.arxiv_2507_15472.exists_linearIndependent_laplacianEigenspace_of_leaves_dist_modEq`, `Papers.arxiv_2507_15472.laplacianMultiplicity_eq_card_leaves_sub_one_of_leaves_dist_modEq` | `Papers.arxiv_2507_15472.Sufficiency` |
| Lemma 10 (lines 936–942) | `Papers.arxiv_2507_15472.exists_int_leaves_dist_modEq_of_laplacianMultiplicity`, `Papers.arxiv_2507_15472.exists_pos_int_leaves_dist_modEq_of_laplacianMultiplicity`, `Papers.arxiv_2507_15472.exists_odd_ratio_and_leaves_dist_modEq_of_laplacianMultiplicity` | `Papers.arxiv_2507_15472.Necessity` |
| Theorem 3 (lines 1011–1017) | `Papers.arxiv_2507_15472.exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff_nonpath` | `Papers.arxiv_2507_15472.MainResults` |
| Theorem 4 (lines 1024–1026) | `Papers.arxiv_2507_15472.exists_odd_ratio_cos_of_laplacianMultiplicity`, `Papers.arxiv_2507_15472.exists_odd_ratio_cos_Ico_of_laplacianMultiplicity` | `Papers.arxiv_2507_15472.MainResults` |
| Corollary (unlabelled, lines 1034–1036) | `Papers.arxiv_2507_15472.mem_Ico_zero_four_of_laplacianMultiplicity_eq_card_leaves_sub_one` | `Papers.arxiv_2507_15472.MainResults` |
| Theorem 5 (lines 1047–1049) | `Papers.arxiv_2507_15472.laplacianMultiplicity_one_eq_card_leaves_sub_one_iff` | `Papers.arxiv_2507_15472.MainResults` |
| Figure 1 (lines 251–255; `p-1final.pdf`) | `Papers.arxiv_2507_15472.pathGraph_laplacianMultiplicity_zero_eq_card_leaves_sub_one`, `Papers.arxiv_2507_15472.example_diag_leaves_and_laplacianMultiplicity_one`, `Papers.arxiv_2507_15472.spider_two_two_two_laplacianMultiplicity`, `Papers.arxiv_2507_15472.spider_one_one_one_four_laplacianMultiplicity_one`, `Papers.arxiv_2507_15472.two_major_eight_tree_laplacianMultiplicity_one`, `Papers.arxiv_2507_15472.figure_one_extrema_summary` | `Papers.arxiv_2507_15472.Examples` |
| Figure 2 & Example 1 (lines 1077–1086; `diag.png`) | `Papers.arxiv_2507_15472.example_diag_leaves_and_laplacianMultiplicity_one` | `Papers.arxiv_2507_15472.Examples` |
