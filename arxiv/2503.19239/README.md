# Formalization of arXiv:2503.19239 — *Isodiametric inequality for vector spaces*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Jiaqi Liao, Hong Liu, and Guiying Yan, *Isodiametric inequality for vector spaces* ([arXiv:2503.19239](https://arxiv.org/abs/2503.19239))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv-2503.19239.lean` (`Papers.arxiv_2503_19239`)
- **Layer 3 `PaperLib` prerequisites authored**:
  - `PaperLib.Combinatorics.SetFamily.FranklWilson` (`PaperLib/Combinatorics/SetFamily/FranklWilson`, registered in `PaperLib/Combinatorics/SetFamily.lean` and `PaperLib/Combinatorics/`)
- **Layer 3 / Layer 2 reused foundations**:
  - `PaperLib.Combinatorics.SetFamily.GrassmannSpace`, `PaperLib.LinearAlgebra.FiniteDimensional.{GaussianBinomial,GaussianBinomialBounds,SubspaceCount}`, `PaperLib.Combinatorics.SimpleGraph.HammingGraph`, `PaperLib.InformationTheory.Coding.Anticode`, `PaperLib.Algebra.BigOperators.Weierstrass`, and `TauCeti` (`TauCeti.maxAnticodeCard_binary_even`, `TauCeti.maxAnticodeCard_binary_odd`)
- **Verification & Axioms**: `0` errors, `0` warnings, `0` `sorry`s; depends strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero `megatheorem`s and zero assumed open-conjecture hypotheses).

## Formalization Notes

All differences from the source statements found in `main.tex` (*Isodiametric
inequality for vector spaces*, Jiaqi Liao, Hong Liu, and Guiying Yan) are documented below
: (1) exact source location, (2) mathematical explanation of
the counterexample, (3) compiling Lean 4 counterexample satisfying all remaining original
hypotheses, and (4) sharp amended theorem(s).

---

### 1. Missing positive-degree hypothesis $0 < d$ in Proposition 2.2 (lines 228–232)

1. **Source location**: `main.tex`, Section 2, Proposition 2.2 (lines 228–232):
   > *Every finite regular bipartite graph has a perfect matching.*
   (Preceded on line 226 by the setup *"Let $G$ be a finite bipartite graph with partite sets $X$
   and $Y$ where $|X| = |Y|$."* and the commented-out proof sketch on lines 234–236 canceling $d$
   from $d |W| \le d |\Gamma(W)|$.)

2. **Counterexample explanation**: A $d$-regular bipartite graph with equal-sized non-empty partite
   sets $X$ and $Y$ (`|X| = |Y|`) need not admit a perfect matching when the regularity degree is
   $d = 0$, because in the proof step $d |W| \le d |\Gamma(W)| \implies |W| \le |\Gamma(W)|$
   dividing by $d = 0$ is invalid. Explicitly, let $G = \bot$ be the edgeless simple graph on
   `Fin 2` ($2$ vertices, $0$ edges) with bipartition $X = \{0\}$ and $Y = \{1\}$. Then $G$ is
   finite, bipartite (`G.IsBipartite` and `G.IsBipartiteWith {0} {1}`), covers the vertex set
   ($X \cup Y = V(G)$) with equal-sized parts ($|X| = |Y| = 1$), and is $0$-regular
   (`G.IsRegularOfDegree 0`), yet $G$ has no edges and therefore admits no perfect matching (for
   $W = \{0\}$, $|W| = 1 > 0 = |\Gamma(W)|$, violating Hall's marriage condition). Note that in the
   paper's sole application of Proposition 2.2 (Section 3, line 358, to the disjointness graph
   $G_k$ on $\mathcal{V}(k) \uplus \mathcal{V}(n - k)$), the regularity degree is
   $d = q^{k(n - k)} \ge 1 > 0$, so Theorem 1.2 itself is completely unaffected.

3. **Compiling Lean counterexample** (`Papers/arxiv-2503.19239/Preliminaries.lean`):
   - `SimpleGraph.not_exists_isPerfectMatching_bot_fin_two`

4. **Sharp amended theorems** (`Papers/arxiv-2503.19239/Preliminaries.lean`):
   - `SimpleGraph.exists_isPerfectMatching_of_isBipartite_of_isRegularOfDegree_pos`
   - `SimpleGraph.exists_bijective_adj_of_isBipartiteWith_of_isRegularOfDegree_pos`

## Source & Attribution

- **Title**: *Isodiametric inequality for vector spaces*
- **Author(s)**: Jiaqi Liao, Hong Liu, Guiying Yan
- **Copyright**: Copyright © 2025 Jiaqi Liao, Hong Liu, Guiying Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19239 (`arXiv:2503.19239v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Layer 3 Frankl–Wilson $s$-Intersecting EKR Theorem for Vector Spaces (`PaperLib/Combinatorics/SetFamily/FranklWilson.lean`)**:
   - Proves under standard Lean axioms the **Frankl–Wilson (1986) $s$-intersecting Erdős–Ko–Rado theorem** for $k$-dimensional subspaces (`Submodule.natCard_le_qBinom_of_isSIntersecting` over any finite division ring for $2k \le n$, and `Submodule.natCard_le_max_qBinom_of_isSIntersecting` over any finite field for $2k - s \le n$) via the $q$-Wilson spectral matrix method on `Grassmann.Space F V k`, including $q$-Vandermonde and alternating $q$-Vandermonde identities (`qBinom_vandermonde`, `qAltVandermonde`), harmonic eigenvalues of `Grassmann.qDisjPairOp` and `Grassmann.qWilsonOp`, exact $-1$ calibration on $1 \le i \le t$, principal eigenvalue calibration via a trivial $t$-star, strict spectral gap $|\mu_i| < 1$ on $t + 1 \le i \le k$, projective-duality transfer (`Submodule.IsSIntersecting.dualAnnihilator`), and $\mathbb{F}_2^6$ / $\mathbb{F}_2^5$ sharpness and threshold-separation witnesses.
2. **Preliminaries, Binary Kleitman Theorem & $q$-Binomial Bounds (`Preliminaries.lean`)**:
   - Formalizes graph subset diameter (`SimpleGraph.setDiam`), the binary Hamming graph on $2^{[n]}$ (`SimpleGraph.finsetHammingGraph`) and its isomorphism with `SimpleGraph.hypercubeGraph n`, and **Kleitman's 1966 Isodiametric Theorem** (`SimpleGraph.kleitman_isodiametric`, `kleitman_isodiametric_even`, `kleitman_isodiametric_odd`) via `TauCeti`'s Katona–Kleitman anticode bounds.
   - Formalizes the subspace intersection counting formula (`Submodule.natCard_finrank_eq_and_finrank_inf_eq_paper`), Hall's matching corollary for positive-degree regular bipartite graphs (`SimpleGraph.exists_isPerfectMatching_of_isBipartite_of_isRegularOfDegree_pos`, alongside the $d = 0$ counterexample `SimpleGraph.not_exists_isPerfectMatching_bot_fin_two`), and all Gaussian $q$-binomial ratio/tail inequalities used in Section 3 (bypassing any external partition-asymptotic citation via Weierstrass's finite product inequality `Finset.one_sub_sum_le_prod_one_sub`).
3. **Subspace Metric Space, $q$-Hamming Graph & Orthogonal-Complement Isometry (`MetricSpace.lean`)**:
   - Formalizes the subspace metric $\Delta(A, B) = \dim_F(A \sqcup B) - \dim_F(A \sqcap B)$ (`Submodule.subspaceDist`), Grassmann identities, triangle inequality (`Submodule.subspaceDist_triangle`), the $q$-Hamming graph (`SimpleGraph.qHammingGraph`), connectedness, and exact identification $\delta_G = \Delta$ (`SimpleGraph.dist_qHammingGraph`).
   - Formalizes both the characteristic-free standard dot-product orthogonal complement $W^\perp \le F^n$ (`Submodule.dotOrthoCompl`, `Submodule.dotOrthoCompl_isometry`) and the coordinate-free dual annihilator (`Submodule.subspaceDist_dualAnnihilator`), together with diameter `Submodule.subspaceDiam`, dimension span `Submodule.dimSpan`, slices `Submodule.dimSlice`, support `Submodule.dimSupp`, and minimal shift $m_{\mathcal{F}} \le (n - d)/2$ (`Submodule.minShift`, `Submodule.minShift_le_half_sub`, `Submodule.exists_dual_supp_subset_Icc`, `Submodule.exists_dual_minSupp_le`).
4. **Cross-Intersecting Slices, Complementary Matching & Diameter Case Splits (`Intersecting.lean`, `SmallDiam.lean`, `LargeDiam.lean`)**:
   - Proves Lemma 2.5 (`Submodule.isCrossIntersecting_dimSlice_of_subspaceDiam_eq`, `isSIntersecting_dimSlice_of_subspaceDiam_le`), Theorem 2.6 (`Submodule.ekr_vector_spaces` and relative-ambient `natCard_le_max_qBinom_of_le_of_isSIntersecting`), the slice bound Eq. (3.1) (`Submodule.natCard_dimSlice_le_max_qBinom`), and the $n = d + 1$ case via regular bipartite disjointness matchings (`Submodule.natCard_dimSlice_add_compl_le_qBinom`, `card_le_of_finrank_eq_succ_even`, `card_le_of_finrank_eq_succ_odd`).
   - Proves the small-diameter regime $d \in \{0, 1, 2, 3\}$ (`SmallDiam.lean`) and the large-diameter regime $d \ge 4, n > 2d$ (`LargeDiam.lean`), including the exponential tail sums Eq. (3.3)–Eq. (3.4), the middle-slice non-disjointness bounds ($c_1 = 11/32$ for $t = 2$, $c_1 = 1/2$ for $t \ge 3$), and the five-term $q = t = 2$ bound $41/64$.
5. **Main Theorem, Extremal Balls, Open Conjecture & Concrete Witnesses (`MainTheorem.lean`)**:
   - Proves **Theorem 1.2** in both graph-diameter form (`SimpleGraph.qHamming_isodiametric`, `qHamming_isodiametric_even`, `qHamming_isodiametric_odd`, and coordinate specialization `qHamming_isodiametric_fin_fun` on `Fin n → F`) and metric form (`Submodule.isodiametric`, `isodiametric_even`, `isodiametric_odd`).
   - Formalizes the attaining binary Hamming balls (`SimpleGraph.finsetHammingBall`, `finsetHammingOddBall`) and $q$-Hamming balls (`Submodule.qHammingBall`, `qHammingOddBall`), proving exact `IsGreatest` optimality (`Submodule.isGreatest_natCard_of_subspaceDiam_le_even`, `isGreatest_natCard_of_subspaceDiam_le_odd`), the authors' open conjecture for all $n > d$ (`Submodule.QHammingIsodiametricConjecture`), and concrete $\mathbb{F}_2^9$ and $\mathbb{F}_2^6$ witnesses.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Thm. 1.1 (lines 185–193) & optimality (line 196) | `Preliminaries.lean`, `MainTheorem.lean` | `SimpleGraph.setDiam`, `SimpleGraph.finsetHammingGraph`, `SimpleGraph.kleitman_isodiametric`, `SimpleGraph.finsetHammingBall`, `SimpleGraph.finsetHammingOddBall`, `SimpleGraph.isGreatest_natCard_of_finsetHammingGraph_setDiam_le_even`, `SimpleGraph.isGreatest_natCard_of_finsetHammingGraph_setDiam_le_odd` |
| Sec. 1, Thm. 1.2 (lines 203–211), optimality via $\mathcal{F}_1, \mathcal{F}_2$ (lines 213–214), & open conjecture (lines 216–217) | `MainTheorem.lean` | `SimpleGraph.qHamming_isodiametric`, `SimpleGraph.qHamming_isodiametric_even`, `SimpleGraph.qHamming_isodiametric_odd`, `SimpleGraph.qHamming_isodiametric_fin_fun`, `Submodule.isodiametric`, `Submodule.qHammingBall`, `Submodule.qHammingOddBall`, `Submodule.isGreatest_natCard_of_subspaceDiam_le_even`, `Submodule.isGreatest_natCard_of_subspaceDiam_le_odd`, `Submodule.QHammingIsodiametricConjecture` |
| Sec. 2, Lemma 2.1 (lines 222–224) | `Preliminaries.lean` | `Submodule.natCard_finrank_eq_and_finrank_inf_eq_paper` |
| Sec. 2, Prop. 2.2 (lines 228–232) | `Preliminaries.lean` | `SimpleGraph.not_exists_isPerfectMatching_bot_fin_two`, `SimpleGraph.exists_isPerfectMatching_of_isBipartite_of_isRegularOfDegree_pos`, `SimpleGraph.exists_bijective_adj_of_isBipartiteWith_of_isRegularOfDegree_pos` |
| Sec. 2.1, Eq. (2.1), Lemma 2.3, & Lemma 2.4 (lines 240–279) | `MetricSpace.lean` | `Submodule.subspaceDist`, `Submodule.subspaceDist_eq_add_sub_two_mul`, `Submodule.subspaceDist_triangle`, `SimpleGraph.qHammingGraph`, `SimpleGraph.dist_qHammingGraph` |
| Sec. 2.1, Lemma 2.5 (lines 285–290) & Thm. 2.6 (lines 292–296) | `FranklWilson.lean`, `Intersecting.lean` | `Submodule.IsCrossIntersecting`, `Submodule.IsSIntersecting`, `Submodule.isCrossIntersecting_dimSlice_of_subspaceDiam_eq`, `Submodule.isSIntersecting_dimSlice_of_subspaceDiam_le`, `Submodule.ekr_vector_spaces`, `Submodule.natCard_le_max_qBinom_of_isSIntersecting` |
| Sec. 2.2, Lemma 2.7 (lines 304–319) & Lemma 2.8, Eq. (2.2) (lines 321–347) | `MetricSpace.lean` | `Submodule.dotOrthoCompl`, `Submodule.dotOrthoCompl_isometry`, `Submodule.subspaceDist_dotOrthoCompl`, `Submodule.minShift`, `Submodule.minShift_le_half_sub`, `Submodule.minShift_le_div_two`, `Submodule.exists_dual_supp_subset_Icc`, `Submodule.exists_dual_minSupp_le` |
| Sec. 3, Case $n = d + 1$ (lines 356–364) & Eq. (3.1) (lines 365–368) | `Intersecting.lean` | `Submodule.natCard_dimSlice_add_compl_le_qBinom`, `Submodule.card_le_of_finrank_eq_succ_even`, `Submodule.card_le_of_finrank_eq_succ_odd`, `Submodule.natCard_dimSlice_le_max_qBinom` |
| Sec. 3.1–3.2, Cases $d \in \{0, 1, 2, 3\}$, $n > 2d$ (lines 365, 373–456) | `SmallDiam.lean` | `Submodule.card_le_of_subspaceDiam_le_zero`, `Submodule.card_le_of_subspaceDiam_le_one`, `Submodule.card_le_of_subspaceDiam_le_two`, `Submodule.card_le_of_subspaceDiam_le_three` |
| Sec. 3.3, Cases $d \ge 4$, $n > 2d$ (Eqs. (3.3), (3.4), lines 457–523) | `Preliminaries.lean`, `LargeDiam.lean` | `pow_mul_qBinom_sub_div_qBinom_ge_two`, `pow_mul_qBinom_sub_div_qBinom_ge_three`, `sum_inv_four_pow_pair_le`, `Submodule.sum_natCard_dimSlice_tail_lt`, `Submodule.sum_natCard_dimSlice_tail_le_of_card_two_div_two`, `Submodule.natCard_dimSlice_le_eleven_div_thirtytwo_qBinom`, `Submodule.natCard_dimSlice_le_half_qBinom`, `Submodule.card_le_of_finrank_gt_two_mul_ge_four_even`, `Submodule.card_le_of_finrank_gt_two_mul_ge_four_odd` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Combinatorics/SetFamily/FranklWilson.lean` | 1,491 |
| `Papers/arxiv-2503.19239/Preliminaries.lean` | 811 |
| `Papers/arxiv-2503.19239/MetricSpace.lean` | 1,082 |
| `Papers/arxiv-2503.19239/Intersecting.lean` | 472 |
| `Papers/arxiv-2503.19239/SmallDiam.lean` | 493 |
| `Papers/arxiv-2503.19239/LargeDiam.lean` | 649 |
| `Papers/arxiv-2503.19239/MainTheorem.lean` | 884 |
| `Papers/arxiv-2503.19239.lean` | 172 |
| **Total (`Papers/arxiv-2503.19239*`)** | **4,563** |
| **Total including new Layer 3 `PaperLib` module** | **6,054** |
