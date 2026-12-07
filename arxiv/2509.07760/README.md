# Formalization of `arXiv:2509.07760`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yisai Xue, *"A directed Andrásfai–Erdős–Sós theorem and chromatic profiles
of oriented cycles"* (`arXiv:2509.07760`, 2025-09-09 source snapshot in
`main.tex`).

## Formalization Notes

The notes below record the formalization notes and statement discrepancies identified while formalizing Yisai Xue, *"A directed Andrásfai–Erdős–Sós theorem and chromatic profiles of oriented cycles"* (`arXiv:2509.07760`, 2025-09-09 source snapshot in `main.tex`).

All counterexamples below satisfy every standing assumption of the paper (finite loopless digraphs without parallel arcs, `main.tex:145`) and are formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2509_07760/ErrataCounterexamples.lean).

### 1. Unguarded Small-$n$ Behavior in Equation (1) (`eq:profile`, `main.tex:147-149`)

- **Compiled statement**: Equation (1) defines
  $$
  \delta^+_\chi(H, k) := \inf\{d : \delta^+(D) \ge d|D| \text{ and } H \not\subseteq D \implies \chi(D) \le k\}
  $$
  without a sufficiently-large vertex-count guard $n \ge N_0(H, k, d)$.
- **Note**: Under the literal universal quantification over all $n$ (`Papers.arxiv_2509_07760.chromaticProfileExact`), any finite pattern digraph $H$ with $|V(H)| > n > k$ is vacuously absent from the complete bidirected loopless digraph $(K_n)^\leftrightarrow$, which satisfies $\delta^+ = n - 1$ and $\chi = n > k$. Consequently:
  - For every pentagon orientation $H \in \{C'_5, C''_5, C'''_5\}$, $(K_4)^\leftrightarrow$ witnesses $\delta^+_\chi{}^{\text{exact}}(H, 2) \ge 3/4 > 1/3$, falsifying the literal unguarded statement of Theorem 1.4 (`thm:C5`, `main.tex:268-270`).
  - For every $\ell \ge 2$, $(K_{2\ell})^\leftrightarrow$ witnesses $\delta^+_\chi{}^{\text{exact}}(\overrightarrow{C}_{2\ell+1}, 2) \ge (2\ell - 1)/(2\ell) > 1/2$, falsifying the literal unguarded statement of Theorem 1.3 (`thm:directed-cycles`, `main.tex:167-169`).
- **Formal counterexamples**:
  - `Papers.arxiv_2509_07760.le_chromaticProfileExact_of_lt_card`
  - `Papers.arxiv_2509_07760.chromaticProfileExact_pentagons_gt_third`
  - `Papers.arxiv_2509_07760.chromaticProfileExact_directedOddCycle_gt_half`
- **Formalization**: Formalize the standard asymptotic profile `Papers.arxiv_2509_07760.chromaticProfile` (requiring $n \ge N_0$ in `IsDirChromaticAdmissible`). Both Theorem 1.3 (`chromaticProfile_directedOddCycle`) and Theorem 1.4 (`chromaticProfile_pentagons`) hold under this definition (and Theorem 1.1 as well as $\ell = 1$ of Theorem 1.3 also hold in the unguarded exact sense: `chromaticProfileExact_transitiveTournament`, `chromaticProfileExact_directedTriangle`).

### 2. Parity and Small-$n$ Bounds in Proposition 3.1 (`prop:3.1`, `main.tex:655-657`)

- **Compiled statement**: Construction $A_n$ (`main.tex:650-653`) adjoins a universal source $v$ to the double orientation of $K_{\lfloor(n-1)/2\rfloor, \lceil(n-1)/2\rceil}$, and Proposition 3.1 (`prop:3.1`) claims $\chi(A_n) = 3$ and $\delta^+(A_n) = \lfloor n/2 \rfloor$ for all $n$.
- **Discrepancies**:
  1. Each vertex in the $\lceil(n-1)/2\rceil$-part has out-degree $\lfloor(n-1)/2\rfloor$. Whenever $n = 2m + 2$ is even ($m \ge 0$), $\delta^+(A_{2m+2}) = m \ne m + 1 = \lfloor (2m+2)/2 \rfloor$ (for instance $\delta^+(A_4) = 1 \ne 2$).
  2. At $n = 2$, $A_2$ has parts of sizes $0$ and $1$ plus $v$, so its underlying graph is a single edge $K_2$ and $\chi(A_2) = 2 \ne 3$. (At $n = 1$, $\chi(A_1) = 1$.)
- **Formal counterexamples**:
  - `Papers.arxiv_2509_07760.aGraph_even_minOutDegree_ne` and `aGraph_four_minOutDegree_ne`
  - `Papers.arxiv_2509_07760.aGraph_two_chromaticNumber_ne`
- **Formalization**: `Papers.arxiv_2509_07760.prop_three_one` proves for all $n \ge 3$ and $\ell$ that $A_n$ is $\overrightarrow{C}_{2\ell+1}$-free, $\chi(A_n) = 3$, and $\delta^+(A_n) = \lfloor (n-1)/2 \rfloor$ (giving $\lfloor n/2 \rfloor$ for all odd $n$, `aGraph_minOutDegree_of_odd`, which suffices for Theorem 1.3).

### 3. Small-$n$ Chromatic Number in Proposition 4.1 (`prop:3.2`, `main.tex:795-797`)

- **Compiled statement**: Proposition 4.1 claims $\chi(B_n) = 3$ and $\delta^+(B_n) = \lfloor(n-2)/3\rfloor$ without a lower bound on $n$.
- **Note**: At $n = 2$, the parts $X, Y, Z$ in Construction 3 (`cons3`, `main.tex:790`) are all empty, leaving only the single arc $u \to v$. Thus $B_2$ is 2-colorable and $\chi(B_2) = 2 \ne 3$.
- **Formal counterexample**: `Papers.arxiv_2509_07760.bGraph_two_chromaticNumber_ne`.
- **Formalization**: `Papers.arxiv_2509_07760.bGraph_chromaticNumber` establishes $\chi(B_n) = 3$ for all $n \ge 3$, while `bGraph_c5OneBack_isFree` holds for all $n$ and `bGraph_minOutDegree` holds for $n \ge 2$.

### 4. Small-$n$ Chromatic Number in Proposition 4.2 (`prop:3.3`, `main.tex:810-812`)

- **Compiled statement**: Proposition 4.2 claims $\chi(\overrightarrow{C_3}[n_1, n_2, n_3]) = 3$ with $n_1 = \lceil n/3 \rceil$, $n_2 = \lfloor n/3 \rfloor$, $n_3 = n - n_1 - n_2$, without requiring $n \ge 3$.
- **Note**: At $n = 2$, the part sizes are $(n_1, n_2, n_3) = (1, 0, 1)$, so one vertex class is empty and the digraph is bipartite ($\chi = 2 \ne 3$).
- **Formal counterexample**: `Papers.arxiv_2509_07760.blowupC3_two_chromaticNumber_ne`.
- **Formalization**: `Papers.arxiv_2509_07760.blowupC3_chromaticNumber` proves $\chi = 3$ for all $n \ge 3$.

### 5. Layer Sizes in Corollary 4.5 (`cor:path-hom`, `main.tex:858-864`)

- **Compiled statement**: Corollary 4.5 (`cor:path-hom`) asserts that for every $\varepsilon > 0$ and $k$, there exists $\alpha' = \alpha'(\varepsilon, k) > 0$ such that every digraph $D$ on $n$ vertices with $\delta^+(D) \ge \varepsilon n$ contains pairwise disjoint vertex sets $X_1, \dots, X_k \subseteq V(D)$ with $|X_i| \ge \alpha' n$ for all $i \in [k]$ and all arcs from $X_i$ to $X_{i+1}$.
- **Note**: The linear size requirement $|X_i| \ge \alpha' n$ on *all* layers $i \in [k]$ is false already for $k = 2$ and every $0 < \varepsilon < 1/2$. On the Walsh–Hadamard digraph $W_m$ with vertex set $\mathbb{F}_2^m \setminus \{0\}$ ($n = 2^m - 1$) and arcs $x \to y$ whenever $x \ne y$ and $\langle x, y \rangle_{\mathbb{F}_2} = 1$, every vertex has out-degree $\ge 2^{m-1} - 1 \ge \varepsilon n$ for large $m$, yet by Lindsey's lemma every complete bipartite subdigraph $X_1 \to X_2$ satisfies $|X_1|\,|X_2| \le 2^m = O(n)$, ruling out $|X_1|, |X_2| \ge \alpha' n$. Indeed, iterating Lemma 4.4 (`prop:intersection`) selects finite $s$-element subsets inside large common out-neighborhoods rather than preserving linear size on earlier layers.
- **Formal counterexamples**:
  - `Papers.arxiv_2509_07760.walshHadamardDigraph`
  - `Papers.arxiv_2509_07760.lindsey_zmod2`
  - `Papers.arxiv_2509_07760.walshHadamardDigraph_bipartite_product_le`
  - `Papers.arxiv_2509_07760.cor_pathHom_literal_false` and `cor_pathHom_literal_false_quarter`
- **Formalization**: `Papers.arxiv_2509_07760.exists_directedPath_layers_of_minOutDegree` proves that for any $\varepsilon > 0$, $k \ge 1$, and $s \ge 1$, there exist $N_0$ and $\alpha' > 0$ such that every loopless $n$-vertex digraph ($n \ge N_0$) with $\delta^+(D) \ge \varepsilon n$ admits pairwise disjoint layers $X_1, \dots, X_k$ with $|X_i| \ge s$ for all $i$ (and $|X_k| \ge \alpha' n$ on the final layer) and all arcs $X_i \to X_{i+1}$. This suffices to embed the path blow-up $\overrightarrow{P}_{k-1}[s]$ (`containsCopy_digraphBlowup_orientedPath_of_minOutDegree`) needed for Lemma 4.6 (`cor:cycles`, `main.tex:866-887`).

### 6. Missing Large-$n$ Guard in Lemma 4.7 and Theorem 4.11 (`lmm:og=3`, `main.tex:891-894`; `thm:bipartite`, `main.tex:1227-1229`)

- **Compiled statements**: Lemma 4.7 (`lmm:og=3`) and Theorem 4.11 (`thm:bipartite`) omit the hypothesis that $n = |V(D)|$ is sufficiently large in terms of $\varepsilon$. (Note that the proof of Claim 4.10 in Lemma 4.7 invokes Lemma 4.6 (`cor:cycles`) at `main.tex:1191`, which explicitly requires $n$ sufficiently large, and part (ii) at `main.tex:1004` also contains a minor sign/constant typo when substituting $|Z| \le (1/3 - 2\varepsilon)n + 2$.)
- **Note**: For small $n$ and small $\varepsilon > 0$, both statements fail:
  - On $n = 4$ (with $\varepsilon = 1/3$), $(K_4)^\leftrightarrow$ is loopless, has $g_{\text{odd}} = 3$, satisfies $\delta^+ = 3 > (1/3 + 1/3)\cdot 4$, is $\{C'_5, C''_5, C'''_5\}$-free, and is not 2-colorable.
  - On $n = 8$ (with $\varepsilon = 1/48$), the disjoint union $(K_4)^\leftrightarrow \sqcup (K_4)^\leftrightarrow$ is loopless, has $g_{\text{odd}} = 3$, satisfies $\delta^+ = 3 > (1/3 + 1/48)\cdot 8$, is $\{C'_5, C''_5, C'''_5\}$-free, and is not 2-colorable.
- **Formal counterexamples**:
  - `Papers.arxiv_2509_07760.lmm_og3_and_bipartite_false_fin4`
  - `Papers.arxiv_2509_07760.lmm_og3_and_bipartite_false_fin8`
- **Formalization**: `Papers.arxiv_2509_07760.containsCopy_pentagons_of_oddGirth_three` (repaired Lemma 4.7) and `colorable_two_of_isFree_pentagon_of_minOutDegree` / `isBipartite_of_isFree_pentagon_of_minOutDegree` (repaired Theorem 4.11) include explicit looplessness and $N_0 \le |V(D)|$ hypotheses, yielding Theorem 1.4 (`chromaticProfile_pentagons`) in full.

### 7. Directed Pair Density in Section 5 and Lemma 5.1 (`Diregularity`, `main.tex:1517-1530`)

- **Compiled statement**: At `main.tex:1517`, the prose defining pair density $d(A, B)$ writes *"in the undirected case"*, immediately followed by the directed $(\varepsilon, d)$-reduced digraph $R$ (`main.tex:1521-1522`) and the minimum out-degree Diregularity Lemma (Lemma 5.1, `main.tex:1528-1530`).
- **Note**: Undirected pair density would yield a symmetric reduced graph $R$ rather than the directed reduced digraph required for the minimum out-degree Diregularity Lemma and the directed $T_r[t]$ blow-up embedding in Theorem 1.2.
- **Formalization**: `Papers.arxiv_2509_07760.reducedDigraph` and `Papers.arxiv_2509_07760.diregularity_minOutDegree` use directed pair density (`Digraph.dirPairDensity`) and directed $\varepsilon$-uniformity (`Digraph.IsDirUniform`), matching the directed reduced digraph $R$ and yielding Theorem 1.2 (`exists_subdigraph_colorable_of_isFree_blowup`).

## Source & Attribution

- **Title**: *A directed Andrásfai–Erdős–Sós theorem and chromatic profiles of oriented cycles*
- **Author(s)**: Yisai Xue
- **Copyright**: Copyright © 2025 Yisai Xue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.07760 (`arXiv:2509.07760v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiom dependencies**: Proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero axiomatized external megatheorems. In particular:
  - The dense family intersection lemma (Lemma 4.4, `prop:intersection`, cited from Gao–Liu–Wu–Xue) is
    proved directly from double counting and pigeonhole
    (`Papers.arxiv_2509_07760.dense_family_exists_inter`).
  - The minimum-out-degree Diregularity Lemma (Lemma 5.1, `Diregularity`, cited from Alon–Shapira /
    Keevash–Kühn–Osthus / Taylor) is derived directly from PaperLib's
    `Digraph.directed_szemeredi_regularity_uniform`
    (`Papers.arxiv_2509_07760.diregularity_minOutDegree`).
- **Mathematical scope**: Formalizes all definitions, intermediate lemmas, constructions, and all
  four main theorems of the paper (Theorem 1.1, Theorem 1.2, Theorem 1.3, Theorem 1.4),
  the Section 5 stability remark counterexample (`remarkThreePartite` /
  `stability_remark_counterexample`), and formal statements of the three Section 6 open questions
  (`SectionSixQuestion1`, `SectionSixQuestion2`, `SectionSixQuestion3`).
- **Statement repairs and counterexamples**: Seven local statement discrepancies and notes in the
  source preprint (missing asymptotic `N₀ ≤ n` guards in Equation (1), Corollary 4.5, Lemma 4.7,
  and Theorem 4.11; the `|X_i| ≥ α' n` layer-size claim in Corollary 4.5 refuted at `k = 2` via
  Walsh–Hadamard digraphs and Lindsey's lemma; boundary/parity bounds in Proposition 3.1,
  Proposition 4.1, and Proposition 4.2; and the Section 5 regularity prose slip) are repaired cleanly
  and paired with verified counterexamples in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2509_07760/ErrataCounterexamples.lean) and
  `## Formalization Notes`.
- **Section 6 background values**: Section 6 cites external values for directed chromatic thresholds
  (Ding et al., Koerts–Moore–Spirkl) and undirected $K_r[t]$-free stability (Alon–Sudakov) solely as
  motivation for three open problems, which are stated as `Prop` definitions in
  [`Defs.lean`](Papers/arxiv_2509_07760/Defs.lean).

## Module Map

| File | Paper Coverage | Key Declarations (`Papers.arxiv_2509_07760.*`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2509_07760/Defs.lean) | §1, §2, §5, §6 defs; Figure 1.1 (*Orientations of $C_5$*), Figure 2.1 (`fig:5-wheel-like`) | `transitiveTournament`, `propertyInduceIso`, `property_append_source`, `property_append_sink`, `IsDirChromaticAdmissible`, `chromaticProfile`, `chromaticProfileExact`, `directedChromaticThreshold`, `c5Directed`, `c5OneBack`, `c5TwoBack`, `c5TwoSinkTwoSource`, `IsFiveWheelLike`, `inclusion_exclusion_biInter`, `reducedDigraph`, `SectionSixQuestion1`, `SectionSixQuestion2`, `SectionSixQuestion3` |
| [`TransitiveTournamentAES.lean`](Papers/arxiv_2509_07760/TransitiveTournamentAES.lean) | §2 (Lemma 2.2, Claim 2.3, Lemma 2.5, Theorem 2.7, Claim 2.10, $G_n^r$) & Theorem 1.1 (`thm:1.1`) | `containsCopy_transitiveTournament_of_isCompleteMultipartite`, `colorable_induce_outNeighborSet`, `containsCopy_transitiveTournament_of_minOutDegree_le`, `colorable_of_isFree_transitiveTournament`, `aesExtremalGraph`, `aesExtremalDigraph`, `chromaticProfileExact_transitiveTournament`, `chromaticProfile_transitiveTournament` |
| [`DirectedOddCycles.lean`](Papers/arxiv_2509_07760/DirectedOddCycles.lean) | §3 ($A_n$, repaired Proposition 3.1, Lemma 3.2) & Theorem 1.3 (`thm:directed-cycles`) | `aGraph`, `prop_three_one`, `directedCycle_of_minOutDegree_ge`, `chromaticProfile_directedOddCycle`, `chromaticProfileExact_directedTriangle` |
| [`PentagonPathIntersection.lean`](Papers/arxiv_2509_07760/PentagonPathIntersection.lean) | §4 Part 1 (Construction 3 / Proposition 4.1, Construction 4 / Proposition 4.2, Lemma 4.3, Lemma 4.4, repaired Corollary 4.5) | `bGraph`, `bGraph_c5OneBack_isFree`, `bGraph_minOutDegree`, `bGraph_chromaticNumber`, `blowupC3`, `blowupC3_c5TwoBack_isFree`, `blowupC3_c5TwoSinkTwoSource_isFree`, `blowupC3_minOutDegree`, `blowupC3_chromaticNumber`, `orientedPath_hom_directed`, `dense_family_exists_inter`, `exists_directedPath_layers_of_minOutDegree`, `containsCopy_digraphBlowup_orientedPath_of_minOutDegree` |
| [`PentagonTriangleCase.lean`](Papers/arxiv_2509_07760/PentagonTriangleCase.lean) | §4 Part 2a (Lemma 4.6, repaired Lemma 4.7) | `containsCopy_orientedCycle_of_minOutDegree`, `containsCopy_of_isOrientedCycle_of_minOutDegree`, `c5TwoBack_of_oddGirth_three`, `c5OneBack_of_oddGirth_three`, `c5TwoSinkTwoSource_of_oddGirth_three`, `containsCopy_pentagons_of_oddGirth_three` |
| [`PentagonProfiles.lean`](Papers/arxiv_2509_07760/PentagonProfiles.lean) | §4 Part 2b (Claim 4.12, Case 2, Case 3, repaired Theorem 4.11) & Theorem 1.4 (`thm:C5`) | `antiPath_commonOut_ncard_ge`, `exists_commonOut_notMem_of_cliqueFree_three`, `containsCopy_pentagons_of_oddGirth_five`, `not_seven_le_oddGirth_of_minOutDegree`, `colorable_two_of_isFree_pentagon_of_minOutDegree`, `isBipartite_of_isFree_pentagon_of_minOutDegree`, `chromaticProfile_c5OneBack`, `chromaticProfile_c5TwoBack`, `chromaticProfile_c5TwoSinkTwoSource`, `chromaticProfile_pentagons` |
| [`StabilityRegularity.lean`](Papers/arxiv_2509_07760/StabilityRegularity.lean) | §5 (Lemma 5.1, directed blow-up embedding, §5 Remark) & Theorem 1.2 (`thm:app-of-AES`) | `diregularity_minOutDegree`, `containsCopy_digraphBlowup_transitiveTournament_of_reducedDigraph`, `exists_subdigraph_colorable_of_isFree_blowup`, `remarkThreePartite`, `stability_remark_counterexample` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2509_07760/ErrataCounterexamples.lean) | Counterexamples for `## Formalization Notes` | `aGraph_even_minOutDegree_ne`, `aGraph_two_chromaticNumber_ne`, `bGraph_two_chromaticNumber_ne`, `blowupC3_two_chromaticNumber_ne`, `walshHadamardDigraph`, `lindsey_zmod2`, `cor_pathHom_literal_false`, `chromaticProfileExact_pentagons_gt_third`, `chromaticProfileExact_directedOddCycle_gt_half`, `lmm_og3_and_bipartite_false_fin4`, `lmm_og3_and_bipartite_false_fin8` |

## Canonical Upstream Carriers Reused

- `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), `Digraph.toSimpleGraphInclusive`
  (`Mathlib.Combinatorics.Digraph.Orientation`)
- `SimpleGraph.IsBipartite`, `SimpleGraph.Colorable`, `SimpleGraph.chromaticNumber`,
  `SimpleGraph.IsCompleteMultipartite`, `SimpleGraph.IsPathGraph3Compl`,
  `SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.cycleGraph`
- `SimpleGraph.join` (`PaperLib.Combinatorics.StructuralDecomposition.Modular`),
  `SimpleGraph.uniformBlowup` (`PaperLib.Combinatorics.RandomBlowupRamsey.Basic`)
- `Digraph.IsLoopless`, `Digraph.Copy`, `Digraph.ContainsCopy`, `Digraph.IsFree`,
  `Digraph.minOutDegree`, `Digraph.minInDegree`, `Digraph.arcCountBetween`,
  `Digraph.dirPairDensity`, `Digraph.IsDirUniform`,
  `Digraph.directed_szemeredi_regularity_uniform`, `Digraph.orientedPath`,
  `Digraph.orientedCycle`, `Digraph.IsOrientedCycle`, `Digraph.IsDirectedCycleOrientation`,
  `Digraph.ofLinearOrder`, `Digraph.isTournament_ofLinearOrder`, `Digraph.isTrans_ofLinearOrder`,
  `Digraph.lexProd`, `Digraph.weightedBlowup` (`PaperLib.Combinatorics.Digraph.*`)
- `SimpleGraph.oddGirth`, `SimpleGraph.eoddGirth`,
  `SimpleGraph.cliqueFree_three_iff_five_le_eoddGirth` (`PaperLib.Combinatorics.SimpleGraph.OddGirth`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2509_07760
lake exe axioms --root Papers
```
