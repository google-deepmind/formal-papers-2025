# Formalization of *Spectra of T-vertex and T-edge neighbourhood corona of Two Graphs* (`arXiv:2509.12342v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Indranil Mukherjee, Suvra Kanti Chakraborty, and Arpita Das, *Spectra of
T-vertex and T-edge neighbourhood corona of Two Graphs* (`arXiv:2509.12342v1`,
`main__2_.tex`).

## Scope

All definitions, structural lemmas, Example 1.1 (`P₃` and `P₂`), Lemmas 1.1–1.3 and 2.1,
Theorems 2.1–2.4, and Corollaries 2.1–2.5 (including non-regularity and $A$-/$L$-cospectrality
inheritance with concrete non-regular cospectral witnesses) are proved using canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.totalGraph`,
`SimpleGraph.lineGraph`, `SimpleGraph.edgeIncMatrix`, `SimpleGraph.lapMatrixEigenvalues`,
`SimpleGraph.adjEigenvalues`, `Matrix.coronal`, and `SimpleGraph.AreCospectral`). Six statement
discrepancies in `arXiv:2509.12342v1` (affecting Definition 1.1(ii), Theorems 2.1, 2.2, 2.4, and
Corollaries 2.1, 2.2, 2.4) are formalized with machine-checked counterexamples and sharp repairs
documented under `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Spectra of T-vertex and T-edge neighbourhood corona of Two Graphs*
- **Author(s)**: Indranil Mukherjee, Suvra Kanti Chakraborty, Arpita Das
- **Copyright**: Copyright © 2025 Indranil Mukherjee, Suvra Kanti Chakraborty, Arpita Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12342 (`arXiv:2509.12342v1`, submitted 2025-09-15); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Supporting `PaperLib` Spectral Graph Theory Modules
- `PaperLib.Combinatorics.SpectralGraph.LaplacianCospectrality`: ascending Laplacian eigenvalues
  `SimpleGraph.lapEigenvaluesAsc`, determinant product factorizations, `SimpleGraph.lapSpectrumMultiset`,
  `SimpleGraph.AreLapCospectral`, invariants, and regular $A$-/$L$-cospectrality equivalence.
- `PaperLib.Combinatorics.SpectralGraph.LineGraphSpectrum`: `SimpleGraph.edgeFinsetEquivEdgeSet`,
  incidence Gram identities reusing `SimpleGraph.edgeIncMatrix`, scaled Sylvester determinant
  identity, and regular line-graph spectra.
- `PaperLib.Combinatorics.SpectralGraph.CoronalEvaluation`: scalar coronal `Matrix.coronalAt`
  bridged to `Matrix.coronal`, constant-row-sum and $K_{p,q}$ coronal evaluations, Schur
  complements, and finite-pole polynomial equality.

### Paper Formalization (`namespace Papers.arxiv_2509_12342`)
- `Papers/arxiv_2509_12342.lean`: umbrella root module exporting all six sub-modules.
- `Papers/arxiv_2509_12342/CoronaGraph.lean`: total-graph degrees, T-vertex neighbourhood corona
  `tVertexNbrCorona` ($G_1 \boxdot_T G_2$), induced embeddings, isomorphism congruence,
  connectivity, degrees, and edge count.
- `Papers/arxiv_2509_12342/EdgeCoronaGraph.lean`: T-edge neighbourhood corona `tEdgeNbrCorona`
  ($G_1 \boxminus_T G_2$), comparison with `tEdgeTotalNbrCorona`, and Example 1.1 on `P₃` and `P₂`.
- `Papers/arxiv_2509_12342/BlockMatrices.lean`: Kronecker all-ones contraction calculus,
  `edgeIncSetMatrix` bridging `SimpleGraph.edgeIncMatrix` to `G.edgeSet`, block adjacency and
  Laplacian matrix decompositions, spectral quadratic determinant formulas, and 1-to-1 recalls of
  Lemmas 1.1–1.3, Definition 2.1, and Lemma 2.1 (`schur_det_*`, `spectrumMultiset_lineGraph_*`,
  `matrixCoronal`, `coronal_of_rowSum_eq`).
- `Papers/arxiv_2509_12342/TVertexCoronaSpectra.lean`: Section 2.1 repaired Theorems 2.1 and 2.2
  with literal-statement counterexamples on `(K₃, K₁)`.
- `Papers/arxiv_2509_12342/TEdgeAdjSpectra.lean`: Section 2.2.1 Theorem 2.3, repaired Corollaries
  2.1 and 2.2 with counterexamples on `(K₃, K₁)` and `(K₄, K_{1,2})`, Corollary 2.3,
  `not_isRegular_tEdgeNbrCorona_of_regular`, `areCospectral_and_not_isRegular_tEdgeNbrCorona`, and
  `nonRegular_areCospectral_tEdgeNbrCorona_example`.
- `Papers/arxiv_2509_12342/TEdgeLapSpectra.lean`: Section 2.2.2 repaired Theorem 2.4 and Corollary
  2.4 with counterexamples on `(K₃, K₁)`, Corollary 2.5,
  `areLapCospectral_and_not_isRegular_tEdgeNbrCorona`, and
  `nonRegular_areLapCospectral_tEdgeNbrCorona_example`.

## Source-to-Lean Correspondence (`main__2_.tex`)

| Paper Item (`main__2_.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| §1 Spectral conventions & $L$-cospectrality (L39) | `SimpleGraph.lapEigenvaluesAsc`, `SimpleGraph.AreLapCospectral`, `IsRegularOfDegree.areCospectral_iff_areLapCospectral` | Exact |
| §1 $T$-graph & Def 1.1(i) ($G_1 \boxdot_T G_2$, L40–47) | `SimpleGraph.totalGraph`, `Papers.arxiv_2509_12342.tVertexNbrCorona`, `degree_tVertexNbrCorona_*`, `card_edgeFinset_tVertexNbrCorona` | Exact |
| §1 Def 1.1(ii) ($G_1 \boxminus_T G_2$, L48, Fig. 1) | `tEdgeNbrCorona`, `tEdgeTotalNbrCorona`, `tEdgeTotalNbrCorona_eq_tEdgeNbrCorona_iff` | Disambiguated (see Formalization Notes) |
| §1 Ex 1.1 ($P_3$ and $P_2$, L51–63) | `card_*_pathGraph_three_two`, `connected_*_pathGraph_three_two`, `not_isRegular_*_pathGraph_three_two`, `tEdgeTotalNbrCorona_pathGraph_three_two_ne` | Exact |
| §1 Kronecker & Lemma 1.1 (Schur complement, L68–79) | `schur_det_bottomRight`, `schur_det_topLeft`, `kronOnesRight_*`, `sumKronOnesRight_*` | Exact |
| §1 Incidence & Lemmas 1.2–1.3 (L80–88) | `edgeIncSetMatrix_*`, `spectrumMultiset_lineGraph_adj`, `spectrumMultiset_lineGraph_lap` | Exact |
| §2 Coronal Def. 2.1 & Lemma 2.1 (L91–102) | `matrixCoronal`, `coronal_of_rowSum_eq`, `Matrix.coronal_const_one_of_rowSum_eq` | Exact |
| §2.1 Theorem 2.1 (L123–181) | `charpoly_eval_adjMatrix_tVertexNbrCorona`, `literal_thm1_false_completeGraph_three_one` | Repaired (see Formalization Notes) |
| §2.1 Theorem 2.2 (L199–260) | `charpoly_eval_lapMatrix_tVertexNbrCorona`, `literal_thm2_false_completeGraph_three_one` | Repaired (see Formalization Notes) |
| §2.2.1 Theorem 2.3 (L280–351) | `tEdgeAdjQuad`, `charpoly_eval_adjMatrix_tEdgeNbrCorona` | Exact |
| §2.2.1 Corollary 2.1 (L361–371) | `tEdgeAdjRegularCubic`, `charpoly_adjMatrix_tEdgeNbrCorona_regular`, `spectrumMultiset_tEdgeNbrCorona_regular`, `literal_cor2_1_false_completeGraph_three_one` | Repaired (see Formalization Notes) |
| §2.2.1 Corollary 2.2 (L372–382) | `tEdgeAdjBipartiteQuartic`, `charpoly_adjMatrix_tEdgeNbrCorona_completeBipartiteGraph`, `spectrumMultiset_tEdgeNbrCorona_completeBipartiteGraph`, `literal_cor2_2_false_completeGraph_four_one_two` | Repaired (see Formalization Notes) |
| §2.2.1 Corollary 2.3 (L383–388) | `areCospectral_tEdgeNbrCorona_left`, `areCospectral_tEdgeNbrCorona_right`, `areCospectral_tEdgeNbrCorona`, `not_isRegular_tEdgeNbrCorona_of_regular`, `areCospectral_and_not_isRegular_tEdgeNbrCorona`, `nonRegular_areCospectral_tEdgeNbrCorona_example` | Exact |
| §2.2.2 Theorem 2.4 (L406–476) | `tEdgeLapQuad`, `charpoly_eval_lapMatrix_tEdgeNbrCorona`, `literal_thm4_false_completeGraph_three_one` | Repaired (see Formalization Notes) |
| §2.2.2 Corollary 2.4 (L477–486) | `tEdgeLapCubic`, `charpoly_lapMatrix_tEdgeNbrCorona_regular`, `spectrumMultiset_lap_tEdgeNbrCorona_regular`, `literal_cor2_4_false_completeGraph_three_one` | Repaired (see Formalization Notes) |
| §2.2.2 Corollary 2.5 (L488–493) | `areLapCospectral_tEdgeNbrCorona_left`, `areLapCospectral_tEdgeNbrCorona_right`, `areLapCospectral_tEdgeNbrCorona`, `areLapCospectral_and_not_isRegular_tEdgeNbrCorona`, `nonRegular_areLapCospectral_tEdgeNbrCorona_example` | Exact |

## Formalization Notes

During formalization of `main__2_.tex` (`arXiv:2509.12342v1`), six
statement discrepancies were identified between the compiled text and the true identities. Each is
repairable in place: every affected literal statement has a machine-checked counterexample under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) paired with its sharp repair and
all downstream consequences.

1. **Definition 1.1(ii) — Edge-neighborhood convention (`main__2_.tex:48` vs. `main__2_.tex:273–278, 399–404` and Fig. 1 `INDRA_IMAGE1.jpg`, `arXiv:2509.12342v1`)**
   - **Note**: Line 48 describes $G_1 \boxminus_T G_2$ as joining the neighbors of the $i$-th vertex
     of $I(G_1)$ in $T(G_1)$ to every vertex in the $i$-th copy of $G_2$. In $T(G_1)$, an edge
     vertex $e_i \in I(G_1)$ is adjacent both to its two endpoint vertices in $V(G_1)$ and to
     adjacent edges in $I(G_1)$. However, Figure 1 (`INDRA_IMAGE1.jpg`) and both Section 2.2 block
     matrices (`main__2_.tex:276–277, 402–403`, whose $(2,3)$ and $(3,2)$ blocks are zero) join
     each copy of $G_2$ exclusively to the two $V(G_1)$-endpoints of $e_i$.
   - **Formalization & separation**: `Papers.arxiv_2509_12342.tEdgeNbrCorona` models the
     endpoint-joining operation analyzed in Section 2.2 and Figure 1, while
     `Papers.arxiv_2509_12342.tEdgeTotalNbrCorona` models the literal total-neighborhood wording.
     `Papers.arxiv_2509_12342.tEdgeTotalNbrCorona_eq_tEdgeNbrCorona_iff` proves they coincide iff
     `V₂` is empty or `G₁.lineGraph = ⊥`, and
     `Papers.arxiv_2509_12342.tEdgeTotalNbrCorona_pathGraph_three_two_ne` separates them on
     Example 1.1 (`P₃` and `P₂`).

2. **Theorem 2.1 (`main__2_.tex:125–130` vs. `main__2_.tex:178`, `arXiv:2509.12342v1`)**
   - **Note**: The displayed theorem statement omits the prefactor
     $\prod_{j=1}^{n_2}(x - \lambda_j(G_2))^{n_1}$ from the first Schur complement
     (`main__2_.tex:143`), which is present in the proof summary (`main__2_.tex:178`). In addition,
     $(x + 2)^{m_1 - n_1}$ uses integer exponent `(m₁ : ℤ) - (n₁ : ℤ)` when $m_1 < n_1$.
   - **Counterexample**: `Papers.arxiv_2509_12342.literal_thm1_false_completeGraph_three_one`
     verifies on $G_1 = K_3$ (`2`-regular) and $G_2 = K_1$ at $x = 2$ that all standing and
     invertibility hypotheses hold while the literal statement without
     $\prod_j (x - \lambda_j(G_2))^{n_1}$ differs from the true characteristic polynomial by a
     factor of $2^3 = 8$.
   - **Repair**: `Papers.arxiv_2509_12342.charpoly_eval_adjMatrix_tVertexNbrCorona` restores the
     missing prefactor and uses `zpow` `((m₁ : ℤ) - (n₁ : ℤ))`.

3. **Theorem 2.2 (`main__2_.tex:202–205, 256–257` vs. `main__2_.tex:249`, `arXiv:2509.12342v1`)**
   - **Note**: Line 205 (and summary line 257) writes `+` in
     $(R^T + \Gamma_{L(G_2)}(x - 2 r_1) R^T A(G_1))$ instead of `-`, matching line 249 of the
     proof. Line 203 also prints $\mu_i(G_2)$ inside $\prod_{j=2}^{n_2}$, and line 256 prints
     $(x - 4 - 2 n_2 - r_1)$ instead of $(x - 2 - 2 n_2 - 2 r_1)$.
   - **Counterexample**: `Papers.arxiv_2509_12342.literal_thm2_false_completeGraph_three_one`
     shows on $G_1 = K_3$ and $G_2 = K_1$ at $x = 1$ that all standing and invertibility hypotheses
     hold while the literal `+` expression differs from the true Laplacian characteristic
     polynomial.
   - **Repair**: `Papers.arxiv_2509_12342.charpoly_eval_lapMatrix_tVertexNbrCorona`.

4. **Corollary 2.1 (`main__2_.tex:361–371`, `arXiv:2509.12342v1`)**
   - **Note**: Line 368 contains an $r_1 \leftrightarrow r_2$ transposition in the $x^1$ coefficient
     of the cubic factor, writing
     $(r_1 r_2 - r_1 n_2 - 3 r_1 - (n_2 - 3 r_1 + 3)\lambda_i + \lambda_i^2)$ instead of
     $(r_1 r_2 - r_1 n_2 - 2 r_2 - r_1 - (n_2 - 2 r_2 - r_1 + 3)\lambda_i + \lambda_i^2)$.
   - **Counterexample**: `Papers.arxiv_2509_12342.literal_cor2_1_false_completeGraph_three_one`
     shows on $G_1 = K_3$ and $G_2 = K_1$ that $x = 2$ is a root of the literal cubic
     $X^3 - 4 X^2 + 8$ for $\lambda_1(K_3) = 2$, whereas $2$ is not an eigenvalue of
     $K_3 \boxminus_T K_1$.
   - **Repair**: `Papers.arxiv_2509_12342.tEdgeAdjRegularCubic`,
     `Papers.arxiv_2509_12342.charpoly_adjMatrix_tEdgeNbrCorona_regular`, and
     `Papers.arxiv_2509_12342.spectrumMultiset_tEdgeNbrCorona_regular` (with unconditional
     polynomial identity `Papers.arxiv_2509_12342.pow_mul_charpoly_adjMatrix_tEdgeNbrCorona_regular`
     valid for arbitrary $n_1, m_1$).

5. **Corollary 2.2 (`main__2_.tex:372–382`, `arXiv:2509.12342v1`)**
   - **Note**: Part (ii) on line 376 states that $p q$ is an eigenvalue with multiplicity
     $m_1 - n_1$, whereas the factor $(x^2 - p q)^{m_1 - n_1}$ arising from the characteristic
     polynomial of $K_{p,q}$ yields the pair of eigenvalues $\pm \sqrt{p q}$, each with
     multiplicity $m_1 - n_1$.
   - **Counterexample**:
     `Papers.arxiv_2509_12342.literal_cor2_2_false_completeGraph_four_one_two` verifies on
     $G_1 = K_4$ ($m_1 - n_1 = 2$) and $G_2 = K_{1,2}$ ($p = 1, q = 2$) that $p q = 2$ is not an
     eigenvalue of $K_4 \boxminus_T K_{1,2}$.
   - **Repair**:
     `Papers.arxiv_2509_12342.charpoly_adjMatrix_tEdgeNbrCorona_completeBipartiteGraph` and
     `Papers.arxiv_2509_12342.spectrumMultiset_tEdgeNbrCorona_completeBipartiteGraph`.

6. **Theorem 2.4 (`main__2_.tex:409–411`) and Corollary 2.4 (`main__2_.tex:477–486`, `arXiv:2509.12342v1`)**
   - **Note (Theorem 2.4)**: Line 410 omits the factor $(x - 2)^{m_1}$ coming from $\mu_1(G_2) = 0$
     in $\prod_{j=1}^{n_2}(x - 2 - \mu_j(G_2))^{m_1}$ (writing only $j = 2, \dots, n_2$ while
     $\Gamma_{L(G_2)}(x - 2)$ is not yet substituted), and lines 409–411 carry algebraic sign and
     coefficient slips from lines 465–467 in the quadratic factor ($r_1(7 + n_2)$ vs.
     $r_1(3 + n_2)$, $-r_1 \gamma + (2 - \gamma)\lambda$ vs. $+r_1 \gamma - (2 - \gamma)\lambda$,
     $(1 + \gamma)\lambda^2$ vs. $(1 - \gamma)\lambda^2$, etc.). The true quadratic at
     $\lambda = r_1 - \mu_i(G_1)$ and $\gamma = \Gamma_{L(G_2)}(x - 2)$ is
     $$x^2 - \bigl(r_1(3+n_2) + 2 + r_1\gamma - (2-\gamma)\lambda\bigr)x + (1-\gamma)\lambda^2 - \bigl(r_1(3+n_2) + 3 - 2\gamma\bigr)\lambda + r_1\bigl(r_1(2+n_2) + 2n_2 + 3\bigr) + r_1(r_1+2)\gamma.$$
   - **Note (Corollary 2.4)**: Line 484 propagates the quadratic slips of Theorem 2.4 into the
     cubic factor; in addition, regularity of $G_2$ is not required because $L(G_2)$ always has
     zero row sums.
   - **Counterexamples**:
     - `Papers.arxiv_2509_12342.literal_thm4_false_completeGraph_three_one`: on $G_1 = K_3$ and
       $G_2 = K_1$ at $x = 0$, the literal Theorem 2.4 formula evaluates to `380192 ≠ 0`, whereas
       the true Laplacian characteristic polynomial vanishes at $x = 0$.
     - `Papers.arxiv_2509_12342.literal_cor2_4_false_completeGraph_three_one`: on $G_1 = K_3$ and
       $G_2 = K_1$, the literal Corollary 2.4 polynomial evaluates to `-3252744 ≠ 0` at $x = 0$,
       whereas the true characteristic polynomial evaluates to `0`.
   - **Repairs**: `Papers.arxiv_2509_12342.tEdgeLapQuad`,
     `Papers.arxiv_2509_12342.charpoly_eval_lapMatrix_tEdgeNbrCorona`,
     `Papers.arxiv_2509_12342.tEdgeLapCubic`,
     `Papers.arxiv_2509_12342.charpoly_lapMatrix_tEdgeNbrCorona_regular`, and
     `Papers.arxiv_2509_12342.spectrumMultiset_lap_tEdgeNbrCorona_regular`.

*Minor proof-line note*: In the proof of Theorem 2.3 (`main__2_.tex:298`), the intermediate step
prints exponent $n_1$ instead of $m_1$ on $\prod_{j=1}^{n_2}(x - \lambda_j(G_2))$, while the
statement (`main__2_.tex:283`) and conclusion (`main__2_.tex:348`) have the exact $m_1$.
Theorem 2.3, Corollary 2.3, and Corollary 2.5 hold as stated under the repaired formulas.
