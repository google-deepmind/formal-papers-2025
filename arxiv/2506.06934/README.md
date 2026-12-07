# Characterization of All Graphs Cospectral to the Double Star $P_2(1,n)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emily Barranca and Michael D. Barrus, *"A characterization of all graphs cospectral to the double star $P_2(1,n)$"* (`arXiv:2506.06934v1`, submitted 2025-06-07, `arXiv math.CO`).

## Source & Attribution

- **Title**: *A characterization of all graphs cospectral to the double star $P_2(1,n)$*
- **Author(s)**: Emily Barranca, Michael D. Barrus
- **Copyright**: Copyright © 2025 Emily Barranca, Michael D. Barrus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.06934 (`arXiv:2506.06934v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **First-Principles Verification**: Every theorem, lemma, corollary, and counterexample in this formalization is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems, zero open-conjecture axioms, and zero `sorry`s. In particular, Schwenk's vertex- and cycle-deletion recurrence (Theorem 2.2), Sachs' coefficient theorem (Theorem 3.1), Cauchy eigenvalue interlacing (Theorem 3.2), and the height-`2` double nested decomposition of diameter-`3` bipartite $2K_2$-free graphs (Theorem 3.6) are all verified directly from first principles.
- **Compiled Results Covered**: All compiled mathematical claims in `double_star_DS.tex` (`arXiv:2506.06934v1`), spanning Section 1 (introductory spectral witnesses $K_{1,4}$ vs $C_4 + K_1$, bipartite spectral symmetry, double-star bridge join and diameter, $P_2(0, n)$ DS iff, starlike property of $P_2(1, n)$, and small DS double stars $P_2(1, 0), P_2(1, 1), P_2(1, 2), P_2(2, 1), P_2(1, 3), P_2(1, 5), P_2(1, 7), P_2(1, 9)$), Section 2 (Theorem 2.1 characteristic polynomial and spectrum of $P_2(a, b)$ — with natural domain $2 \le a + b$ for the zero-multiplicity formula alongside the separate $a = 0$ formula for $P_2(0, n)$ — Theorem 2.2 Schwenk recurrence, Theorem 2.3 all eight non-DS families, Theorem 2.4 cospectral mates $A_a + (a - 1)K_1$ and $B_a + (3a - 2)K_1$ and the complete mate-count summary), and Section 3 (Theorem 3.1 Sachs theorem, Theorem 3.2 interlacing, Lemma 3.3 $\lambda_2 < 1$, Corollary 3.4 forbidden induced subgraphs $2K_2, R, P_2(2, 2)$, Lemma 3.5 $\{2K_2, R\}$-free elimination of $P_4 + K_1$, Theorem 3.6 four-part double nested structure and diameter $3$, Lemma 3.7 fourth Sachs coefficient for bipartite graphs, Lemma 3.8 rank-`4` characteristic polynomial, Theorem 3.9 structural trichotomy and complete cospectrality equivalence, Theorem 3.10 parity condition, and Theorem 3.11 main DS characterization of $P_2(1, n)$).
- **Non-Theorem Prose Remarks & Open Conjectures**: Background survey citations in prose (`\cite{schwenk_trees}`, `\cite{starlike}`, `\cite{vandam}`, `\cite{BABEL}`), unproved computational brute-force search remarks mentioned in prose ($P_2(5, 5)$ on graphs up to 13 vertices at `double_star_DS.tex:138`, and cospectral mate counts for $P_2(4, 4)$, $P_2(4, 6)$, $P_2(2, 9)$, $P_2(3, 4)$, $P_2(5, 6)$, $P_2(4, 5)$, $P_2(4, 7)$, $P_2(3, 8)$ at `double_star_DS.tex:720-721`), and open research conjectures in Section 4 (`double_star_DS.tex:718-728`) are background/open remarks rather than proved theorems in the paper.
- **Boundary & Convention Notes**: Seven minor boundary/convention discrepancies found in the source preprint are repaired in the formalization with explicit compiling counterexamples and documented in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2506_06934.lean](Papers/arxiv_2506_06934/): Umbrella module publicly exporting all 11 sub-modules under `Papers.arxiv_2506_06934`.
- [AdjPermCycles.lean](Papers/arxiv_2506_06934/AdjPermCycles.lean): Cycle vertex sets, component/cycle counts, Sachs elementary subgraphs, adjacency-permutation determinant expansion, and directed-cycle edge sets.
- [SachsSubgraphFibers.lean](Papers/arxiv_2506_06934/SachsSubgraphFibers.lean): Cycle-count additivity across connected components and the permutation-to-Sachs-subgraph spanning fiber correspondence.
- [SchwenkRecurrence.lean](Papers/arxiv_2506_06934/SchwenkRecurrence.lean): Schwenk's vertex- and cycle-deletion recurrence (`charpoly_adjMatrix_schwenk`, `_incidence`, and leaf specialization `charpoly_adjMatrix_of_isLeaf`, Theorem 2.2).
- [SachsCoefficients.lean](Papers/arxiv_2506_06934/SachsCoefficients.lean): Sachs' coefficient theorem (`charpoly_adjMatrix_sachs`, `coeff_charpoly_adjMatrix_sachs`, Theorem 3.1) and leading, edge-count, and bipartite odd-degree specializations.
- [BipartiteFourthCoeff.lean](Papers/arxiv_2506_06934/BipartiteFourthCoeff.lean): Fourth Sachs coefficient of finite bipartite graphs via non-$C_4$-inducing $2K_2$ subgraphs and $2$-matchings (`coeff_charpoly_card_sub_four_of_isBipartite`, Lemma 3.7).
- [ForbiddenSubgraphs.lean](Papers/arxiv_2506_06934/ForbiddenSubgraphs.lean): Cauchy eigenvalue interlacing (Theorem 3.2), the $6$-vertex graph $R$ (Figure 3.1), spectral obstructions for $2K_2, R, P_2(2, 2)$, $\{2K_2, R\}$-free elimination of $P_4 + K_1$ (Lemma 3.5), and induced embeddings into double nested graphs.
- [NonDSDoubleStars.lean](Papers/arxiv_2506_06934/NonDSDoubleStars.lean): Section 1 spectral invariants and witnesses, double-star characteristic polynomial and spectrum (Theorem 2.1), five-block rank-`2` bipartite graphs and all eight non-DS families (Theorem 2.3), and the even cospectral-mate constructions $A_a$ and $B_a$ (Theorem 2.4).
- [DoubleStarStructure.lean](Papers/arxiv_2506_06934/DoubleStarStructure.lean): Second-eigenvalue bound $\lambda_2 < 1$ (Lemma 3.3), forbidden induced subgraphs for $P_2(1, n)$-cospectral graphs (Corollary 3.4), height-`2` double nested structure and four-part partition (Theorem 3.6), and rank-`4` characteristic polynomial (`charpoly_doubleNestedGraph_two`, `charpoly_of_four_partition`, Lemma 3.8).
- [SchwenkGraphSpectra.lean](Papers/arxiv_2506_06934/SchwenkGraphSpectra.lean): Starlike tree classification of $P_2(1, n)$ and Schwenk-recurrence derivations of $\phi(A_a)$ (`charpoly_graphA_via_schwenk`) and $\phi(B_a)$ (`charpoly_graphB_via_schwenk`).
- [DoubleNestedSachsCount.lean](Papers/arxiv_2506_06934/DoubleNestedSachsCount.lean): Induced-$P_4$ neighborhood-cell proof of Theorem 3.6 and combinatorial $2$-matching / Sachs derivation of Lemma 3.8 (`coeff_relations_and_charpoly_via_sachs`).
- [DoubleStarClassification.lean](Papers/arxiv_2506_06934/DoubleStarClassification.lean): Height-`2` chain isomorphisms (Figures 3.4 & 3.5), Diophantine classification and structural trichotomy (`induce_support_trichotomy_of_areCospectral_doubleStar_one`, `counterexample_thm39`, `counterexample_thm39_partition`, Theorem 3.9), parity necessary condition (Theorem 3.10), complete mate-count classification, main DS characterization of $P_2(1, n)$ (Theorem 3.11), small DS witnesses $P_2(1, 3), P_2(1, 5), P_2(1, 7), P_2(1, 9)$, and Section 1 discrepancy witnesses.

## Formalization Notes

Formalization notes for Emily Barranca and Michael D. Barrus, *"A characterization of all graphs cospectral to the double star $P_2(1,n)$"*, `arXiv:2506.06934v1` (`double_star_DS.tex`). Each item below identifies a minor boundary omission, typographical slip, or convention discrepancy in the compiled source text, pairs it with an explicit compiling Lean 4 counterexample theorem in `namespace Papers.arxiv_2506_06934` (proved under standard Lean axioms), and notes the sharp repair proved alongside it.

### 1. Characteristic Polynomial Sign Convention (Section 1, `double_star_DS.tex:69`)

- **Source text**: `\label{sec: intro}` (`double_star_DS.tex:69`, `arXiv:2506.06934v1`) defines the characteristic polynomial as $\phi(G) = \det(A(G) - xI)$, whereas Theorem 2.1 (`\label{double_star_spec}`, line 148), Theorem 2.2 (`\label{thm: schwenk_charpoly}`, line 163), Theorem 2.4 (`\label{thm: P_2(1,even)}`, lines 200 and 265), Theorem 3.1 (`\label{sachs}`, line 288), and Lemma 3.8 (`\label{lem: char poly complete minus edge}`, line 495) all state monic formulas matching $\det(xI - A(G))$ (differing by a factor of $(-1)^{|V(G)|}$ when $|V(G)|$ is odd).
- **Lean witness**: `Papers.arxiv_2506_06934.counterexample_sec1_charpoly_sign` shows that for the $5$-vertex double star $P_2(1, 2)$, $\det(A(P_2(1, 2)) - X \cdot I) = -\det(X \cdot I - A(P_2(1, 2))) \neq \det(X \cdot I - A(P_2(1, 2)))$.
- **Formalization repair**: All characteristic polynomials use the standard monic definition `Matrix.charpoly` ($\det(X \cdot I - A(G))$), matching every spectral formula and recurrence in Theorems 2.1, 2.2, 2.4, 3.1, and Lemma 3.8.

### 2. Boundary Case $n = 0$ for Stars $P_2(0, n) \cong K_{1, n+1}$ (Section 1, `double_star_DS.tex:132`)

- **Source text**: `\label{sec: intro}` (`double_star_DS.tex:132`, `arXiv:2506.06934v1`) states that "$P_2(0, n)$ is DS if and only if $n + 1$ is prime." At $n = 0$, $P_2(0, 0) \cong K_2$ is determined by its spectrum, even though $0 + 1 = 1$ is not prime.
- **Lean witness**: `Papers.arxiv_2506_06934.counterexample_sec1_doubleStar_zero_zero` proves `(doubleStar 0 0).IsDeterminedBySpectrum ∧ ¬ Nat.Prime (0 + 1)`.
- **Formalization repair**: Both the $n \ge 1$ equivalence (`isDeterminedBySpectrum_doubleStar_zero_iff_of_one_le`) and the unconditional characterization `n = 0 ∨ Nat.Prime (n + 1)` (`isDeterminedBySpectrum_doubleStar_zero_iff`) are proved.

### 3. Small-Parameter Boundaries in Non-DS Double Star Families (Theorem 2.3, `double_star_DS.tex:172,177,178`)

- **Source text**: `\label{thm:pairs}` (Theorem 2.3, `double_star_DS.tex:168-182`, `arXiv:2506.06934v1`) omits lower bounds on three of its eight parameter families:
  - **Part (i)** (`line 172`): states "$a = 2$ and $b$ is odd," omitting $b \ge 3$; at $b = 1$, $P_2(2, 1) \cong P_2(1, 2)$ is DS.
  - **Part (vi)** (`line 177`): states "$a = 2n - 1$ and $b = n$," omitting $n \ge 2$; at $n = 1$, $P_2(1, 1) \cong P_4$ is DS.
  - **Part (vii)** (`line 178`): states "$a = 2r$ and $b = r - 1$," omitting $r \ge 2$; at $r = 1$, $P_2(2, 0) \cong K_{1, 3}$ is DS.
- **Lean witnesses**: `Papers.arxiv_2506_06934.counterexample_thm23_i`, `Papers.arxiv_2506_06934.counterexample_thm23_vi`, and `Papers.arxiv_2506_06934.counterexample_thm23_vii`.
- **Formalization repair**: All eight families are proved with exact sharp lower bounds (`not_isDeterminedBySpectrum_doubleStar_two_odd` for $b \ge 3$, `not_isDeterminedBySpectrum_doubleStar_two_mul_sub_one` for $n \ge 2$, `not_isDeterminedBySpectrum_doubleStar_two_mul_sub_one_right` for $r \ge 2$, and the remaining five families as stated).

### 4. Unique Cospectral Mate at $k = 2$ ($P_2(1, 4)$) (Theorem 2.4, `double_star_DS.tex:185-187`)

- **Source text**: `\label{thm: P_2(1,even)}` (Theorem 2.4, `double_star_DS.tex:185-187`, `arXiv:2506.06934v1`) states: "Let $k > 1$. ... Furthermore, if $k$ is even, then there are at least two nonisomorphic graphs cospectral to $P_2(1, 2k)$." At $k = 2$ ($n = 4$), $k > 1$ and $k$ is even, yet $A_2 \cong B_1$ and hence $A_2 + K_1 \cong B_1 + K_1$, so $P_2(1, 4)$ has only one nonisomorphic cospectral mate up to isomorphism (matching the paper's own summary on `double_star_DS.tex:271`).
- **Lean witnesses**: `Papers.arxiv_2506_06934.graphATwoIsoGraphBOne`, `Papers.arxiv_2506_06934.graphATwoSumBotIsoGraphBOneSumBot`, and `Papers.arxiv_2506_06934.counterexample_thm24_k_eq_two`.
- **Formalization repair**: `exists_two_mates_doubleStar_one_even_of_two_lt` and `two_mates_doubleStar_one` establish two nonisomorphic cospectral mates for all even $k > 2$ ($n \equiv 0 \pmod 4$ with $n \notin \{0, 4\}$), while `unique_mate_doubleStar_one` establishes uniqueness at $n = 4$ and $n \equiv 2 \pmod 4$ ($n \neq 2$).

### 5. Typographical Slip in Second-Eigenvalue Formula (Lemma 3.3 Proof, `double_star_DS.tex:305`)

- **Source text**: In the proof of `\label{thm: lambda2 less 1}` (Lemma 3.3, `double_star_DS.tex:305`, `arXiv:2506.06934v1`), the displayed formula reads $\lambda_2 = \sqrt{(n + 1 - \sqrt{n^2 + 4}) / 2}$, where $n + 1$ is a typographical slip for $n + 2$ (compare Theorem 2.1 at $a = 1, b = n$). At $n = 1$, the printed radicand $(1 + 1 - \sqrt{1^2 + 4})/2 = (2 - \sqrt{5})/2$ is strictly negative.
- **Lean witness**: `Papers.arxiv_2506_06934.counterexample_lemma33_formula` proves `((1 : ℝ) + 1 - Real.sqrt ((1 : ℝ) ^ 2 + 4)) / 2 < 0`.
- **Formalization repair**: `doubleStarEig2_one_eq` proves the corrected formula $\sqrt{(n + 2 - \sqrt{n^2 + 4}) / 2}$, and `doubleStarEig2_one_lt_one` and `adjEigenvalues_one_lt_one_of_areCospectral_doubleStar_one` prove the lemma's conclusion $\lambda_2 < 1$ for all $n \in \mathbb{N}$.

### 6. Omitted Self-Isomorphic Case in Structural Classification (Theorem 3.9, `double_star_DS.tex:509-515`)

- **Source text**: `\label{thm: restructure}` (Theorem 3.9, `double_star_DS.tex:509-515`, `arXiv:2506.06934v1`) states that under the Section 3 hypothesis ($G$ cospectral to $P_2(1, n)$ with $n \ge 3$, lines 298 and 370), the nontrivial component $G'$ satisfies either (i) $c = 1, d = 2$ or (ii) $b = 2, d = 2$ (with $m \ge 2$). The proof itself (`lines 680-685`) derives the third outcome $b = 1, c = 1, d = n$ ($G' \cong G \cong P_2(1, n)$), which was omitted from the theorem statement.
- **Lean witness**: `Papers.arxiv_2506_06934.counterexample_thm39` and `Papers.arxiv_2506_06934.counterexample_thm39_partition` verify at $n = 3$ that $G = P_2(1, 3)$ is cospectral to $P_2(1, 3)$ with nontrivial component isomorphic to neither `graphA m` nor `graphB m` for any $m \ge 2$, and that no four-set partition `(A, B, C, D)` of its nontrivial component satisfies `|C| = 1 ∧ |D| = 2` or `|B| = 2 ∧ |D| = 2`.
- **Formalization repair**: `induce_support_trichotomy_of_areCospectral_doubleStar_one` proves the full three-way trichotomy for every graph cospectral to $P_2(1, n)$ ($n \ge 1$), `restructure_of_areCospectral_doubleStar_one_of_isEmpty_iso` proves the two-case theorem under `IsEmpty (G ≃g doubleStar 1 n)`, and `areCospectral_doubleStar_one_iff` gives the exact cospectrality equivalence for all $n \in \mathbb{N}$.

### 7. Boundary Case $n = 0$ in Main Spectral Determination Theorem (Theorem 3.11, `double_star_DS.tex:714-716`)

- **Source text**: `\label{thm: big boy}` (Theorem 3.11, `double_star_DS.tex:714-716`, `arXiv:2506.06934v1`) states: "The double star $P_2(1, n)$ is DS if and only if $n$ is odd or $n = 2$." At $n = 0$, $P_2(1, 0) \cong K_{1, 2}$ is DS even though $0$ is neither odd nor equal to $2$ (as already noted in the paper's mate summary on `double_star_DS.tex:271`).
- **Lean witness**: `Papers.arxiv_2506_06934.counterexample_thm311_zero` proves `(doubleStar 1 0).IsDeterminedBySpectrum ∧ ¬ (Odd 0 ∨ 0 = 2)`.
- **Formalization repair**: `isDeterminedBySpectrum_doubleStar_one_iff_of_one_le` proves `Odd n ∨ n = 2` for $n \ge 1$, and `isDeterminedBySpectrum_doubleStar_one_iff` proves `Odd n ∨ n = 0 ∨ n = 2` unconditionally for all $n \in \mathbb{N}$.
