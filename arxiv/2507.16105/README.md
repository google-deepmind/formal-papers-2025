# Monotone Circuit Complexity of Matching (`arXiv:2507.16105`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, algorithms, claims, lemmas, and theorems in
*Monotone Circuit Complexity of Matching* by Bruno Cavalar, Mika Göös, Artur Riazanov, Anastasia
Sofronova, and Dmitry Sokolov (`arXiv:2507.16105`), proved with zero `sorry` under standard Lean
axioms.

## Source & Attribution

- **Title**: *Monotone Circuit Complexity of Matching*
- **Author(s)**: Bruno Cavalar, Mika Göös, Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov
- **Copyright**: Copyright © 2025 Bruno Cavalar, Mika Göös, Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16105 (`arXiv:2507.16105`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper establishes three main complexity-theoretic results on monotone Boolean circuits:

1. **Theorem 1 (`thm:main`)**: Deciding whether a bipartite graph on $n + n$ vertices has a perfect
   matching (`Cslib.Circuits.bipartitePerfectMatching n`) requires monotone circuits
   (`Cslib.Circuits.Circuit Cslib.Circuits.Monotone.signature (n * n) 1`) of size
   $2^{n^{1/3 - o(1)}}$.
2. **Theorem 2 (`thm:l`)**: There is a monotone language in deterministic logarithmic space
   (`Cslib.Complexity.L Turing.MultiTapeTM.encBits`) — namely bipartite odd factor — requiring
   monotone circuits of size $2^{n^{\Omega(1)}}$.
3. **Theorem 3 (`thm:ac0`)**: For every integer $k \ge 0$, there is a monotone language in
   uniform/non-uniform polynomial-size constant-depth circuits (`Cslib.Circuits.Boolean.AC0`)
   requiring monotone circuits of size $n^{\Omega(\log^k n)}$.

## Module Layout

### Paper Modules (`Papers/arxiv_2507_16105/`, `namespace Papers.arxiv_2507_16105`)

- `Papers/arxiv_2507_16105.lean`: Root export module.
- `Papers/arxiv_2507_16105/Defs.lean`: Bipartite perfect matching (`HasPerfectMatching`,
  `matchBool`, bridged to `Cslib.Circuits.bipartitePerfectMatching` and Mathlib's
  `SimpleGraph.Subgraph.IsPerfectMatching`), bipartite odd factor (`oddBipartiteBool`), partial
  matchings (`IsPartialMatching`, `partialMatchingsOfSize`), $(k, r)$-DNFs (`termEval`, `dnfEval`,
  `IsWidthDNF`, `IsRSmall`, `IsKRDNF`), distributions $\mathcal{D}_0, \mathcal{D}_1, \mathcal{D}$
  (`oddColorings`, `cutGraph`, `oddCutProb`, `d0PMF`, `permGraph`, `matchingProb`, `d1PMF`,
  `mixProb`, `mixPMF`, `suppD`), support agreement
  (`bipartiteOddFactorSlice_eq_bipartitePerfectMatching_on_suppD`), and $\varepsilon$-matching
  sunflowers (`IsMatchingSunflower`).
- `Papers/arxiv_2507_16105/MatchingSunflower.lean`: Recall of Rao's robust sunflower bound
  (`robust_sunflower_lemma`), consistent block labellings (`endpointSet`, `IsConsistentWith`,
  `exists_consistent_coloring_three_pow_bound`), core identification and conditioning over $K_1$
  (`coreMatching`, `cubeProb_matching_ge_of_robustSunflower`,
  `isMatchingSunflower_of_robustSunflower`), and Lemma 2 (`matching_sunflower_lemma`,
  `matching_sunflower_lemma_general`).
- `Papers/arxiv_2507_16105/Approximation.lean`: Claim 2 (`matchingProb_termEval_eq`, `claim_match`),
  Lemma 4 (`lem_dnfs_are_dumb_bound`, `lem_dnfs_are_dumb`), Algorithm 1 (`pluck`) and Claim 3
  (`claim_pluck_of_card_le`, `claim_pluck`), gate-by-gate Razborov approximation (`eq:0`, `eq:1`,
  `lem_dnfs_approximate_bound`, `lem_dnfs_approximate`), and Theorem 1 (`thm_main_on_suppD`,
  `thm_main`, `thm_main_ecomplexity`, `thm_main_witness`).
- `Papers/arxiv_2507_16105/LogSpaceAndAC0.lean`: Prefix zero-padding (`zeroPadCircuit`), Theorem 2
  both at square lengths $M = n^2$ (`thm_l_bipartite`) and across all input lengths $N \to \infty$
  (`oddFactorPaddedLanguage`, `thm_l`), and Theorem 3 (`ac0OddFactor`, `thm_ac0`,
  `thm_ac0_witness`).

### Shared Library Leaves (`PaperLib/`, `namespace PaperLib`)

- `PaperLib/Combinatorics/SetFamily/RobustSunflower.lean`: Robust sunflowers (`IsRobustSunflower`)
  and full proof of Rao's $O(\log(\ell/\varepsilon))^\ell$ robust sunflower theorem
  (`exists_robustSunflower_of_card_eq`).
- `PaperLib/Combinatorics/SimpleGraph/OddFactor.lean`: Spanning odd-degree subgraphs
  (`HasOddDegreeSpanningSubgraph`) and the connected-component parity characterization
  (`hasOddDegreeSpanningSubgraph_iff_even_connectedComponent_card`).
- `PaperLib/Computability/Complexity/OddFactor.lean`: Unbounded-range logspace batch
  evaluation (`computableInLogSpace_map_range`, `computableInLogSpace_mapToBits_range`,
  `computableInLogSpace_listMap`) and `L`-membership of undirected and bipartite odd factor via
  Reingold's theorem (`oddFactorUGraph_mem_L`, `bipartiteOddFactorLanguage_mem_L`).
- `PaperLib/Computability/Circuit/DepthReduction.lean`: Nepomnyashchii / Allender et al.
  savitch-style $C \cdot 2^{n^{1/r}}$ constant-depth simulation of `NL` and `L`
  (`nl_subexp_unbounded_circuits`, `l_subexp_unbounded_circuits_rpow`) and `AC0`-membership of
  polylogarithmically padded `NL`/`L` languages (`mem_AC0_of_mem_L_padded`).

## Paper-to-Lean Fidelity Table

| Paper Item | Location (`main.tex`) | Lean Declaration(s) | Module | Status | Axioms | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Theorem 1 (`thm:main`) | `main.tex:46-48` | `Papers.arxiv_2507_16105.thm_main`, `thm_main_on_suppD`, `thm_main_ecomplexity` | `Approximation.lean` | Proved | Standard Lean axioms | Exact $2^{n^{1/3 - \varepsilon}}$ bound on `Cslib.Circuits.bipartitePerfectMatching` |
| Theorem 2 (`thm:l`) | `main.tex:63-66`, `503-506` | `Papers.arxiv_2507_16105.thm_l`, `thm_l_bipartite` | `LogSpaceAndAC0.lean` | Proved | Standard Lean axioms | Proved in `Cslib.Complexity.L encBits` both for $M = n^2$ and all $N \to \infty$ |
| Theorem 3 (`thm:ac0`) | `main.tex:68-71`, `508-516` | `Papers.arxiv_2507_16105.thm_ac0` | `LogSpaceAndAC0.lean` | Proved | Standard Lean axioms | In `Cslib.Circuits.Boolean.AC0` with $N^{c (\log N)^k}$ monotone lower bound |
| Lemma 1 (`lem:robust-sunflowers`) | `main.tex:122-127` | `Papers.arxiv_2507_16105.robust_sunflower_lemma` | `MatchingSunflower.lean` | Proved | Standard Lean axioms | Proved from first principles in `PaperLib.SetFamily.exists_robustSunflower_of_card_eq` |
| Definition 1 (`def:odd-cut`) | `main.tex:130-137` | `Papers.arxiv_2507_16105.oddColorings`, `cutGraph`, `oddCutProb`, `d0PMF` | `Defs.lean` | Defined & Proved | Standard Lean axioms | Supported on $\mathrm{Odd}_n^{-1}(0) \subseteq \mathrm{Match}_n^{-1}(0)$ (`oddBipartiteBool_cutGraph_eq_false`) |
| Matching Sunflower (`eq:match-sunflower`) | `main.tex:140-145` | `Papers.arxiv_2507_16105.IsMatchingSunflower` | `Defs.lean` | Defined | Standard Lean axioms | Matches Equation `(1)` under $\mathcal{D}_0$ |
| Lemma 2 (`lem:matching-sunflowers`) | `main.tex:147-152` | `Papers.arxiv_2507_16105.matching_sunflower_lemma`, `matching_sunflower_lemma_general` | `MatchingSunflower.lean` | Proved | Standard Lean axioms | $(c \ell \log^2(\ell/\varepsilon))^\ell$ bound |
| Section 2 Claim & `(eq:error)` | `main.tex:241-263` | `Papers.arxiv_2507_16105.cubeProb_matching_ge_of_robustSunflower`, `isMatchingSunflower_of_robustSunflower` | `MatchingSunflower.lean` | Proved | Standard Lean axioms | Block-flipping conditioning over $K_1$ and factor-$2$ pass to $\mathcal{D}_0$ |
| Lemma 3 (`lem:dnfs-approximate-intro`) | `main.tex:282-287` | `Papers.arxiv_2507_16105.lem_dnfs_approximate`, `lem_dnfs_approximate_bound` | `Approximation.lean` | Proved | Standard Lean axioms | Quantitative and $O(w^3 \log^2 n)$-small asymptotic forms |
| Lemma 4 (`lem:dnfs-are-dumb-intro`) | `main.tex:289-293` | `Papers.arxiv_2507_16105.lem_dnfs_are_dumb`, `lem_dnfs_are_dumb_bound` | `Approximation.lean` | Proved | Standard Lean axioms | Quantitative and $o(n)$-small asymptotic forms |
| Claim 2 (`claim:match`) | `main.tex:319-322` | `Papers.arxiv_2507_16105.matchingProb_termEval_eq`, `claim_match` | `Approximation.lean` | Proved | Standard Lean axioms | Exact $(n-\ell)!/n!$ identity and $(e/n)^\ell$ bound |
| Algorithm 1 & Claim 3 (`alg:pluck`, `claim:pluck`, `eq:pluck`) | `main.tex:402-440` | `Papers.arxiv_2507_16105.pluck`, `claim_pluck_of_card_le`, `claim_pluck` | `Approximation.lean` | Proved | Standard Lean axioms | Both $|\mathcal{M}| \le n^{2w}$ ($\varepsilon = n^{-3w}$) and unconditional width-$2w$ forms |
| Gate Error Bounds (`eq:0`, `eq:1`) | `main.tex:446-480` | `Papers.arxiv_2507_16105.orGate_approx_oddCutProb`, `orGate_approx_matchingProb`, `andGate_approx_oddCutProb`, `andGate_approx_matchingProb` | `Approximation.lean` | Proved | Standard Lean axioms | $\lor$- and $\land$-gate one-sided bounds on $\mathcal{D}_0$ and $\mathcal{D}_1$ |
