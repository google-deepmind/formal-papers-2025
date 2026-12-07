# The Fundamental Limits of Recovering Planted Subgraphs (`arXiv:2503.15723`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Confirmed statement discrepancies found while formalizing *The Fundamental Limits of Recovering Planted Subgraphs* (`arXiv:2503.15723`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each entry below pairs the compiled TeX location with a compiling counterexample on genuine objects and a amended theorem.

### 1. Missing posterior normalizer in `eq:MMSE_formula` (`real_appendix_iz.tex:30`)

- **Source statement**: In the proof of Lemma `lem:MMSE_poly`, `real_appendix_iz.tex:30` displays
  $$\operatorname{MMSE}_n(p) = 1 - \frac{M_H}{|H|} \sum_{\ell} \ell\, \mathbb{P}(|H'' \cap H^*| = \ell)\, p^{|H| - \ell},$$
  where $H'', H^*$ are independent uniform copies of $H$ in $K_n$ and $M_H = |\mathrm{isoCopies}(H)|$.
- **Note**: The inverse posterior count $1 / Z(G)$ (where $Z(G)$ counts copies of $H$ contained in $G$) was dropped when passing from the posterior expectation to the unnormalized sum over $H'', H^*$. For $p = 1/2$:
  - Taking $H = K_2$ on $n = 3$ vertices gives $M_H = 3$, $|H| = 1$, and a literal RHS of $0 < 5/12 = \operatorname{MMSE}_3(1/2)$ (`MMSEPoly.lean`: `paperEqMMSEFormulaRHS_k2_fin3_lt`).
  - Taking $H = K_3$ on $n = 4$ vertices gives $M_H = 4$, $|H| = 3$, and a negative literal RHS of $-1/4 < 0 \le \operatorname{MMSE}_4(1/2)$ (`MMSEPoly.lean`: `paperEqMMSEFormulaRHS_k3_fin4_neg`).
- **Formalization**: Retaining the explicit $1 / Z(G)$ factor yields the exact polynomial identity `plantedSubgraphMMSE_eq_posterior_sum` and `plantedSubgraphMMSE_eq_poly` in [`MMSEPoly.lean`](Papers/arxiv_2503_15723/MMSEPoly.lean).

### 2. Complete-graph boundary in `thm:wek_dense` and the AoN characterization (`non-sparse_iz.tex:122, 244-250`)

- **Source statement**:
  1. The "In particular" sentence of Theorem `thm:wek_dense` (`non-sparse_iz.tex:122`) states that for *every* weakly dense graph sequence $H = H_n$ and *every* constant $q \in [0, 1]$, there exists $p = p_n$ satisfying $\lim_n p / \varphi_q = 1$ and $\lim_n \operatorname{MMSE}_n(p) = 1 - q$.
  2. The All-or-Nothing remark (`non-sparse_iz.tex:244-250`) states without restriction that a weakly dense graph sequence exhibits the All-or-Nothing phenomenon if and only if $\lim_n \varphi_q / \varphi_{q'} = 1$ for all $q, q' \in (0, 1)$.
- **Note**: When $H_n = K_n$ (the complete graph on $n$ vertices), $H_n$ is weakly dense (`isWeaklyDense_completeGraph`), has only a single isomorphic copy in $K_n$, and hence satisfies $\operatorname{MMSE}_n(p) = 0$ identically for all $p \in [0, 1]$ (`plantedSubgraphMMSE_completeGraph_eq_zero`), whereas $\varphi_q(K_n) = n^{-2/(n-1)} \to 1$ for all $q \in [0, 1)$ (`tendsto_phiThresh_completeGraph_one`) and $\varphi_1(K_n) = 0$. Consequently:
  - No sequence $p_n$ can simultaneously yield $\operatorname{MMSE}_n(p_n) \to 1 - q$ for $q \in [0, 1)$, and at $q = 1$, $p_n / \varphi_1$ divides by $0$ (`WeaklyDenseMain.lean`: `erratum_thm_wek_dense_completeGraph`).
  - For $H_n = K_n$, $\varphi_q(K_n) / \varphi_{q'}(K_n) \to 1$ for all $q, q' \in (0, 1)$, yet $K_n$ does not exhibit All-or-Nothing (`WeaklyDenseInversion.lean`: `not_hasAllOrNothing_completeGraph`).
- **Formalization**: Restricting to $q \in [0, 1)$ with $\limsup_n \varphi_q(H_n) < 1$ yields `thm_wek_dense_diagonalization` in [`WeaklyDenseMain.lean`](Papers/arxiv_2503_15723/WeaklyDenseMain.lean), and adding $\limsup_n \varphi_{1/2}(H_n) < 1$ yields the exact equivalence `hasAllOrNothing_iff` and `hasAllOrNothing_iff_of_limsup_lt_one` in [`WeaklyDenseInversion.lean`](Papers/arxiv_2503_15723/WeaklyDenseInversion.lean).

### 3. Unconditional limit-point inversion in `cor:limit-point-inversion` (`non-sparse_iz.tex:313-322`, `appendix_iz.tex:676-692`)

- **Source statement**: Corollary `cor:limit-point-inversion` defines $\alpha_n = \inf\{q \in (0, 1] : \varphi_q \le p_n\}$ and asserts an unconditional one-to-one correspondence between limit points of $\alpha_n$ and limit points of $\operatorname{MMSE}_n(p_n)$, with $\lim_n \operatorname{MMSE}_n(p_n) = 1 - \lim_n \alpha_n$.
- **Note**: For balanced graphs $H_n$ where $\varphi_q(H_n)$ is constant in $q \in [0, 1)$ and converges to a limit $L \in (0, 1)$ (for instance, planted cliques of size $r_n \approx 2 \log_2 n$ with $L = 1/2$), diagonalization produces $p_n \in (0, 1)$ with $\operatorname{MMSE}_n(p_n) \to 1/2$. Yet because $q \mapsto \varphi_q(H_n)$ is constant on $[0, 1)$ and $\varphi_1 = 0 \le p_n$, $\alpha_n \in \{0, 1\}$ for every $n$, so no subsequence of $\alpha_n$ can converge to $1/2$ and any convergent subsequence of $\alpha_n$ converges to $a \in \{0, 1\}$ while $\operatorname{MMSE} \to 1/2 \ne 1 - a$ (`WeaklyDenseInversion.lean`: `erratum_limitPointInversion_counterexample`). The proof in `appendix_iz.tex:685-690` assumes strict inequalities $\limsup p_{k_n} / G(y - \varepsilon) < 1 < \liminf p_{k_n} / G(y + \varepsilon)$ rather than the weak inequalities $\le 1 \le$ written there.
- **Formalization**: Assuming strict separation of $p_{f(k)} / \varphi_{q}(H_{f(k)})$ away from $1$ for every $q \in (0, 1) \setminus \{x\}$ (forward direction) or $q \in (0, 1) \setminus \{1 - L\}$ (reverse direction) yields `cor_limitPointInversion_of_alpha_tendsto` and `cor_limitPointInversion_of_mmse_tendsto` in [`WeaklyDenseInversion.lean`](Papers/arxiv_2503_15723/WeaklyDenseInversion.lean).

### 4. Sub-logarithmic edge bound in `rem:jump` (`non-sparse_iz.tex:224`)

- **Source statement**: Remark `rem:jump` claims that the reciprocal-density jump condition `eq:jump` — namely $\rho(J^{(t+1)} \mid J^{(t)})^{-1} - \rho(J^{(t)} \mid J^{(t-1)})^{-1} = \Omega(1 / \log n)$ — holds straightforwardly for all steps $t$ whenever $|H_n| = o(\log n)$, ensuring the recovery interval `eq:interval` is nonempty.
- **Note**: Taking $H_n = K_r \sqcup (K_r \setminus \{e\})$ with $r = \lfloor (\log n)^{2/5} \rfloor$ gives a weakly dense sequence with $|H_n| = O((\log n)^{4/5}) = o(\log n)$ and two onion layers $J^{(1)} = K_r$ and $J^{(2)} = H_n$. At $t = 1$, the reciprocal-density difference is $\Theta(r^{-3}) = o(1 / \log n)$, so `(v₂ / e₂ - v₁ / e₁) * log n → 0` and for every $\delta > 0$ the interval `eq:interval` is eventually empty (`WeaklyDenseInversion.lean`: `erratum_rem_jump_counterexample`).
- **Formalization**: Under the stronger bound $|H_n| \le C \sqrt{\log n}$, every consecutive difference of distinct reciprocal rational cut densities is at least $4 / |H_n|^2 = \Omega(1 / \log n)$, proved in `cut_gap_ge_four_div_sq`, `cut_gap_of_edges_le_sqrt_log`, and `interval_nonempty_of_cut_gap` in [`WeaklyDenseCorollaries.lean`](Papers/arxiv_2503_15723/WeaklyDenseCorollaries.lean).

### 5. Boundary condition `r_m = 1` in `sec:examples_wek` (`non-sparse_iz.tex:331, 334`)

- **Source statement**: In the disjoint-cliques example (`non-sparse_iz.tex:331, 334`), $H = \bigcup_{s=1}^m K_{r_s}$ assumes $r_1 > \dots > r_m \ge 1$ and states that the onion decomposition has length $M(H) = m$ with $\varphi_q = n^{-2/(r_{t+1} - 1)}$.
- **Note**: Allowing $r_m = 1$ introduces a $0$-edge isolated vertex $K_1$, which contributes neither edges nor vertices in `support` and causes $n^{-2/(r_m - 1)} = n^{-2/0}$. Specifically, for $r = (3, 1)$ on $n = 4$ vertices, `r` is strictly decreasing and $\ge 1$, yet `onionLength = 1 ≠ 2` and $\varphi_q = 1/4$ for all $q \in [0, 1)$ (`DisjointCliques.lean`: `erratum_disjointCliques_r_eq_one`).
- **Formalization**: Requiring `∀ s, 2 ≤ r s` restores `onionLength = m`, `phiThresh_disjointCliquesGraph`, and `disjointCliques_mmse_plateau` in [`DisjointCliques.lean`](Papers/arxiv_2503_15723/DisjointCliques.lean).

### Minor Notation and Index Notes

- `non-sparse_iz.tex:137` (`rem:MMSE`): The intervals where $\varphi_q$ is constant are written $[q_{i+1}, q_i)$ with $q_{i+1} > q_i$, a reversal typo for $[q_i, q_{i+1})$ (consistent with `non-sparse_iz.tex:144`).
- `non-sparse_iz.tex:348` (`sec:examples_wek`): Prints $p_{-1} = 0$ in the logarithmic regime where $p_{-1} = 1$ is intended (matching `non-sparse_iz.tex:342`).
- `non-sparse_iz.tex:453` (`sec:gen_example`): States $\psi_q = (1 + o(1)) e / n$ for $q \in (0, 1)$; the asymptotic holds for all $q \in [0, 1)$ (`PerfectMatching.lean`: `tendsto_psiThresh_perfectMatching_div`), while $\psi_1 = 0$ by the boundary convention at `non-sparse_iz.tex:403`.

## Source & Attribution

- **Title**: *The Fundamental Limits of Recovering Planted Subgraphs*
- **Author(s)**: Daniel Z. Lee, Francisco Pernice, Amit Rajaraman, Ilias Zadik
- **Copyright**: Source paper copyright © 2025 Daniel Z. Lee, Francisco Pernice, Amit Rajaraman, Ilias Zadik (retained under CC BY 4.0); Lean 4 formalization by Google DeepMind (Apache-2.0).
- **Source**: https://arxiv.org/abs/2503.15723v1 (`arXiv:2503.15723v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems, corollaries, and examples from the source archive (`main_iz.tex`, `intro3_iz.tex`, `non-sparse_iz.tex`, `appendix_iz.tex`, and `real_appendix_iz.tex`) inside `namespace Papers.arxiv_2503_15723`, exported from [`Papers/arxiv-2503.15723.lean`](Papers/arxiv_2503_15723/).

All theorems are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or open-conjecture hypotheses. Where the preprint states an unconditional claim or remark with a counterexample or missing boundary assumption, both the compiling counterexample and the sharp amended theorem are formalized and documented in `## Formalization Notes`.

## Module Architecture

| Module | Topic & Source Correspondence | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2503_15723/Defs.lean) | Weak density, graph-cuts, $\varphi_q$, $\tilde{\varphi}_q$, $\psi_q$, planted models, recovery thresholds (`intro3_iz.tex`, `non-sparse_iz.tex`) | `IsWeaklyDense`, `GraphCut`, `rhoCut`, `phiThresh`, `phiTildeThresh`, `psiThresh`, `plantedSubgraphMMSE`, `plantedSubsetMMSE`, `minimaxRate`, `weakRecoveryThresh` |
| [`Nishimori.lean`](Papers/arxiv_2503_15723/Nishimori.lean) | Posterior representations, boundedness, and Nishimori identities (`real_appendix_iz.tex:11-15`) | `nishimori_euclidean`, `nishimori_plantedSubgraph`, `nishimori_plantedSubset` |
| [`MMSEPoly.lean`](Papers/arxiv_2503_15723/MMSEPoly.lean) | Data-processing monotonicity, polynomiality, and `eq:MMSE_formula` formalization note (`real_appendix_iz.tex:23-34`) | `plantedSubgraphMMSE_mono`, `plantedSubsetMMSE_mono`, `plantedSubgraphMMSE_eq_poly`, `plantedSubgraphMMSE_eq_posterior_sum`, `paperEqMMSEFormulaRHS_k2_fin3_lt`, `paperEqMMSEFormulaRHS_k3_fin4_neg` |
| [`Onion.lean`](Papers/arxiv_2503_15723/Onion.lean) | Cut density modularity, onion decomposition uniqueness, $\varphi_q$ formula, and minimax duality (`non-sparse_iz.tex:161-196`, `appendix_iz.tex:59-132, 248-309`) | `onionLayer`, `onionLength`, `onionLayer_unique`, `phiThresh_eq_onionLayer`, `phiTildeThresh_eq_phiThresh`, `exists_minimax_pair_ge_mul` |
| [`OnionCharikar.lean`](Papers/arxiv_2503_15723/OnionCharikar.lean) | Charikar graph-cut LP relaxation, threshold rounding, and greedy step merging (`appendix_iz.tex:141-181`) | `charikarCutLPVal_eq_max_rho`, `charikarCutLPVal_graphCutOf_eq_max_rhoCut`, `greedyMerge_eq_onionLayer` |
| [`PolyMaxFlow.lean`](Papers/arxiv_2503_15723/PolyMaxFlow.lean) | Polynomial-time bit-array combinators and integer Edmonds–Karp flow/cut specification (`appendix_iz.tex:134-181`) | `polyTime_buildSlotArray`, `maxFlowRun_spec`, `maxMinCut_spec` |
| [`OnionFlow.lean`](Papers/arxiv_2503_15723/OnionFlow.lean) | Picard–Queyranne $s–t$ network for densest cut augmentation (`appendix_iz.tex:134-181`) | `pqOptW`, `pqOptW_spec`, `optW_mem_support` |
| [`OnionLayerAlg.lean`](Papers/arxiv_2503_15723/OnionLayerAlg.lean) | Exact iterative Picard–Queyranne construction of `onionLayer` (`appendix_iz.tex:134-181`) | `pqBestW`, `pqBestW_spec`, `onionMaskSeq`, `onionMaskSeq_spec` |
| [`PolyFlowEngine.lean`](Papers/arxiv_2503_15723/PolyFlowEngine.lean) | Polynomial-time compilation of BFS, Edmonds–Karp augmentation, and maximal min-cut (`appendix_iz.tex:134-181`) | `polyTime_bfsDist`, `polyTime_maxFlowRun`, `polyTime_maxMinCut` |
| [`OnionPolyTime.lean`](Papers/arxiv_2503_15723/OnionPolyTime.lean) | Polynomial-time computation of the onion decomposition and $(\varphi_q)_{q \in [0, 1]}$ breakpoints (`non-sparse_iz.tex:194`, `intro3_iz.tex:98`) | `onionDecomp`, `onionDecomp_phiThresh_spec`, `computableInPolyTime_onionDecomp`, `exists_tm2_onionDecomp_poly_edgeCard_of_noIsolated` |
| [`WeaklyDenseUpper.lean`](Papers/arxiv_2503_15723/WeaklyDenseUpper.lean) | First-moment threshold, $S_n$ overlap tail bound, and recovery possibility (`real_appendix_iz.tex:37-40`, `appendix_iz.tex:209-218, 304-340`) | `firstMomentThresh_tendsto_weaklyDense`, `prob_inter_isoCopies_eq_le`, `thm_lem_ease_seq`, `lem_ease` |
| [`WeaklyDenseLower.lean`](Papers/arxiv_2503_15723/WeaklyDenseLower.lean) | Planted $S^c$-graph model and reduction lemma (`appendix_iz.tex:367-434`) | `plantedGraphCutMMSE`, `nishimori_plantedGraphCut`, `lem_reduction` |
| [`WeaklyDenseLowerPost.lean`](Papers/arxiv_2503_15723/WeaklyDenseLowerPost.lean) | Post-reduction planting trick, stabilizer overlap tail bound, and impossibility (`appendix_iz.tex:225-231, 438-496`) | `lem_post_reduction_lower_bd`, `thm_lem_difficulty_seq`, `lem_difficulty` |
| [`WeaklyDenseMain.lean`](Papers/arxiv_2503_15723/WeaklyDenseMain.lean) | Main weakly dense MMSE theorem, $K_n$ diagonalization formalization note, and `rem:MMSE` plateaus (`non-sparse_iz.tex:110-153`) | `thm_wek_dense`, `thm_wek_dense_diagonalization`, `erratum_thm_wek_dense_completeGraph`, `phiThresh_const_on_onionInterval`, `rem_MMSE_interval`, `rem_MMSE_above_zero` |
| [`WeaklyDenseCorollaries.lean`](Papers/arxiv_2503_15723/WeaklyDenseCorollaries.lean) | Balanced graphs, $\varphi_0$, `cor:wek-dense-improved`, `thm:inf_main`, `rem:jump`, `cor:inf_main`, and `thm:gen` (`intro3_iz.tex:91-100, 188-190`, `non-sparse_iz.tex:173-241, 413-428`) | `onionLength_eq_one_of_balanced`, `phiThresh_zero_eq_iSup`, `cor_wek_dense_improved`, `thm_inf_main`, `cut_gap_of_edges_le_sqrt_log`, `cor_inf_main`, `thm_gen`, `thm_gen_fin` |
| [`WeaklyDenseInversion.lean`](Papers/arxiv_2503_15723/WeaklyDenseInversion.lean) | Subsequence lifting, All-or-Nothing characterization, limit-point inversion Note #3, and `rem:jump` Note #4 (`non-sparse_iz.tex:224, 244-250, 313-322`, `appendix_iz.tex:676-692`) | `thm_wek_dense_subseq_lower`, `thm_wek_dense_subseq_upper`, `hasAllOrNothing_iff`, `not_hasAllOrNothing_completeGraph`, `erratum_limitPointInversion_counterexample`, `cor_limitPointInversion_of_alpha_tendsto`, `cor_limitPointInversion_of_mmse_tendsto`, `erratum_rem_jump_counterexample` |
| [`DisjointCliques.lean`](Papers/arxiv_2503_15723/DisjointCliques.lean) | Disjoint cliques example, logarithmic regime, planted-clique AoN, and `r_m = 1` formalization note (`non-sparse_iz.tex:327-353`) | `disjointCliquesGraph_onion`, `phiThresh_disjointCliquesGraph`, `disjointCliques_mmse_plateau`, `disjointCliques_fixedM_asymptotics`, `disjointCliques_plantedClique_aon`, `erratum_disjointCliques_r_eq_one` |
| [`MonotoneDuality.lean`](Papers/arxiv_2503_15723/MonotoneDuality.lean) | Simplex minimax equality and Bayes risk concavity (`non-sparse_iz.tex:376-386`) | `minimaxRate_eq_inf_sup`, `exists_leastFavorablePrior`, `plantedSubsetMMSE_concaveOn` |
| [`MonotonePsi.lean`](Papers/arxiv_2503_15723/MonotonePsi.lean) | Equivalence of $\psi_0$ and fractional expectation threshold; general minimax upper bound (`non-sparse_iz.tex:413-423`, `appendix_iz.tex:585-615`) | `psiThresh_zero_eq_fractionalExpectationThreshold`, `thm_gen_upper`, `thm_gen_upper_fin` |
| [`MonotoneWorstCase.lean`](Papers/arxiv_2503_15723/MonotoneWorstCase.lean) | Transitive-permutation proof that the uniform prior is least favorable for subgraph recovery (`real_appendix_iz.tex:44-66`) | `plantedSubsetMMSE_map_perm`, `lem_unif_is_worst_case` |
| [`MonotoneMinimax.lean`](Papers/arxiv_2503_15723/MonotoneMinimax.lean) | LP Slater duality and planting-trick minimax lower bound (`non-sparse_iz.tex:416-419`, `appendix_iz.tex:617-663`) | `thm_gen_lower`, `thm_gen_lower_fin` |
| [`PerfectMatching.lean`](Papers/arxiv_2503_15723/PerfectMatching.lean) | Planted perfect matching family, Stirling asymptotic, and sharp threshold at $e/(2m)$ (`non-sparse_iz.tex:440-499`) | `perfectMatchingFamily_ncard`, `psiThresh_perfectMatching_bounds`, `tendsto_psiThresh_perfectMatching_div`, `tendsto_perfectMatching_subcritical`, `tendsto_perfectMatching_supercritical` |
