# Formalization of `arXiv:2509.10679v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Peter Keevash and Peleg Michaeli, *"A generalised
Ramsey–Turán problem for matchings"* (`arXiv:2509.10679v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A generalised Ramsey–Turán problem for matchings*
- **Author(s)**: Peter Keevash, Peleg Michaeli
- **Copyright**: Copyright © 2025 Peter Keevash, Peleg Michaeli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10679 (`arXiv:2509.10679v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All compiled definitions, algorithms (Algorithms 1–9), structural lemmas (Lemmas 2.2–2.6, 2.8–2.9,
2.11–2.13, 3.1, 3.4–3.11; Corollaries 2.7 and 2.10), Theorem 1.1 (`thm:max`), Theorem 1.2
(`thm:grt`), Theorem 2.1 (`thm:GE`), the Subsection 1.2 specialisations (Erdős–Gallai, Wang et al.
generalised Turán, Cockayne–Lorimer, and Omidi–Raeisi), Claim 4.2 (`cl:g:convex`), and Theorem 5.1
(`thm:l=2:asymp`), together with a formalization of Claim 4.1 (`cl:A`) with its boundary analysis,
are proved inside `namespace Papers.arxiv_2509_10679` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Claim 4.1 (`cl:A`, `monomatch.tex:2547-2562`)**: Under the standing Section 4 hypotheses
  $\mathbf{t} \in \mathbb{N}_+^q$ and $n \ge \max\{\ell, \|\mathbf{t}\|_\infty +
  \Lambda_{\mathbf{t}}\}$ (`monomatch.tex:2537`), Claim 4.1 states
  $\mathcal{A} \subseteq \mathcal{A}_0 := \{(x, y) \in \mathbb{N}^2 : y \le \Lambda_{\mathbf{t}} - \lfloor x / 2 \rfloor\}$,
  opening its proof (`monomatch.tex:2556`) with $\nu(G_{n,x,y}) = y + \lfloor x/2 \rfloor$.
  1. For arbitrary $x + y \le n$, the exact matching number of $G_{n,x,y}$ is
     $\min(y + \lfloor x/2 \rfloor, \lfloor n/2 \rfloor)$ (`maxMatchingSize_cliqueConeGraph` in
     [`CliqueCone.lean`](Papers/arxiv_2509_10679/CliqueCone.lean)), which equals $y + \lfloor x/2 \rfloor$ whenever
     $2(y + \lfloor x/2 \rfloor) \le n$ (`maxMatchingSize_cliqueConeGraph_of_two_mul_le`).
  2. When $\|\mathbf{t}\|_\infty + \Lambda_{\mathbf{t}} \le n < 2\Lambda_{\mathbf{t}} + 2$, a
     parameter pair $(x, y) \in \mathcal{A}$ can satisfy
     $\lfloor n/2 \rfloor \le \Lambda_{\mathbf{t}} < y + \lfloor x/2 \rfloor$ and lie outside
     $\mathcal{A}_0$. Concretely, for $q = 1$, $\mathbf{t} = (3)$ ($\|\mathbf{t}\|_\infty = 3$,
     $\Lambda_{\mathbf{t}} = 2$), $\ell = 2$, $n = 5 \ge \max\{2, 3 + 2\}$, and $(x, y) = (2, 2)$:
     $\nu(G_{5,2,2}) = \min(3, 2) = 2 < 3$, so $(2, 2) \in \mathcal{A}$, whereas $y = 2 > 1$
     gives $(2, 2) \notin \mathcal{A}_0$.
  3. **Formal resolution**: [`Convexity.lean`](Papers/arxiv_2509_10679/Convexity.lean) proves both the compiling
     counterexample `Papers.arxiv_2509_10679.counterexample_claim_A_five` and the sharp
     repaired bounds `Papers.arxiv_2509_10679.min_le_matchingTargetExcess_of_mem_admissibleRegion`
     (exact general bound $\min(y + \lfloor x/2 \rfloor, \lfloor n/2 \rfloor) \le \Lambda_{\mathbf{t}}$),
     `Papers.arxiv_2509_10679.claim_admissible_subset_of_two_mul_le` (under
     $2(y + \lfloor x/2 \rfloor) \le n$), and `Papers.arxiv_2509_10679.claim_admissible_subset`
     (uniform under $n \ge 2\Lambda_{\mathbf{t}} + 2$). Theorem 1.2 (`thm_grt`, `thm_grt_main`)
     holds unconditionally for all $n \ge \|\mathbf{t}\|_\infty + \Lambda_{\mathbf{t}}$ because
     `thm_max_above_threshold` in [`Distilling.lean`](Papers/arxiv_2509_10679/Distilling.lean) directly supplies
     $(x, y) \in \mathcal{A} \cap \mathcal{A}_0$ whenever
     $n > \|\mathbf{t}\|_\infty + \Lambda_{\mathbf{t}}$.
- **Lemma 3.8 (`lem:merge:clr`, `monomatch.tex:2176-2256`)**: `lem_mergeColor` in
  [`ColorMerge.lean`](Papers/arxiv_2509_10679/ColorMerge.lean) omits the unused cardinality hypothesis $|L| \le |K|$,
  yielding a slightly more general statement than the source lemma.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv-2509.10679.lean`](Papers/arxiv_2509_10679/) | Umbrella module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2509_10679/Defs.lean) | Matchings $t K_2$, $\mathbf{GRT}_T$, $\mathbf{GRT}_\ell$, $\mathbf{RT}$, $\|\mathbf{t}\|_\infty$, $\Lambda_{\mathbf{t}}$, multi-colourings |
| [`CliqueCone.lean`](Papers/arxiv_2509_10679/CliqueCone.lean) | Clique-cone graphs $G_{n,x,y}$, $\varphi_{\ell,n}(x,y)$, $\nu(G_{n,x,y})$, sparse/dense constructions |
| [`GallaiEdmonds.lean`](Papers/arxiv_2509_10679/GallaiEdmonds.lean) | Gallai–Edmonds decomposition, Theorem 2.1, Lemmas 2.2–2.3, $CAD$-completion (Lemmas 2.4–2.7) |
| [`Hyperforest.lean`](Papers/arxiv_2509_10679/Hyperforest.lean) | Loose hyperforests, links, leaf merging, surplus maximality (Lemma 3.1), Lemmas 3.7 and 3.9 |
| [`Convexity.lean`](Papers/arxiv_2509_10679/Convexity.lean) | Admissible regions, Claim 4.1 counterexample & repairs, convexity (Claim 4.2), Section 5 curves |
| [`SingleColor.lean`](Papers/arxiv_2509_10679/SingleColor.lean) | $CA$-transfer, $AD$-completion, $D$-isolation, component deletion, and $D$-merging (Lemmas 2.8–2.13) |
| [`Decycle.lean`](Papers/arxiv_2509_10679/Decycle.lean) | Partial multi-colourings, $\mathcal{K}(\mathcal{G})$, $\mathcal{A}(\mathcal{G})$, $\sigma_{\mathcal{G}}$, Lemma 3.4, Algorithm 6, Lemma 3.5 |
| [`Dissolution.lean`](Papers/arxiv_2509_10679/Dissolution.lean) | Clique dissolution (Algorithm 7 and Lemma 3.6) |
| [`ColorMerge.lean`](Papers/arxiv_2509_10679/ColorMerge.lean) | Coloured graph merging (Lemma 3.8) |
| [`Peeling.lean`](Papers/arxiv_2509_10679/Peeling.lean) | Recursive peeling (Algorithm 8 and Lemma 3.10) |
| [`Distilling.lean`](Papers/arxiv_2509_10679/Distilling.lean) | Distilling algorithm (Algorithm 9, Lemma 3.11) and structural Theorem 1.1 (`thm_max`) |
| [`MainTheorems.lean`](Papers/arxiv_2509_10679/MainTheorems.lean) | Theorem 1.2 (`thm_grt`), Section 1.2 corollaries, Theorem 5.1 (`thm_l2_asymp`), joint witnesses |

## Theorem Correspondence

| Source Reference | Lean Declaration(s) |
| :--- | :--- |
| Theorem 1.1 (`thm:max`) | `thm_max`, `thm_max_above_threshold` |
| Theorem 1.2 (`thm:grt`) | `thm_grt`, `thm_grt_main`, `thm_grt_of_lt`, `thm_grt_of_le` |
| Sparse / dense constructions | `not_isEdgeRamsey_cliqueConeGraph_sparse`, `not_isEdgeRamsey_cliqueConeGraph_dense` |
| Erdős–Gallai (`eq:h:T`) | `erdos_gallai`, `erdos_gallai_of_le` |
| Wang et al. (`eq:h:GT`) | `wang_et_al_generalized_turan` |
| Cockayne–Lorimer | `cockayne_lorimer_ramsey`, `isEdgeRamsey_top_matchingTargetFam_iff` |
| Omidi–Raeisi (`eq:h:RT`) | `omidi_raeisi_ramsey_turan` |
| Theorem 2.1, Lemmas 2.2–2.3 | `thm_gallai_edmonds`, `lem_ge_stability`, `lem_cover` |
| Lemmas/Corollaries 2.4–2.13 | `lem_essential_add_edge`, `lem_ca_add_edge`, `lem_d_add_edge`, `cor_cadComplete`, `lem_caTransfer`, `lem_dFlation`, `cor_adComplete`, `lem_dIsolate`, `lem_erase_comp`, `lem_dMerge` |
| Lemmas 3.1, 3.4–3.11 | `lem_sigma_maximal`, `lem_acyclic_stable`, `lem_decycle`, `lem_dissol`, `lem_binom_bd`, `lem_mergeColor`, `lem_choose_iep`, `lem_choose_iep_int`, `lem_peel`, `lem_distil` |
| Claim 4.1 (`cl:A`) | `counterexample_claim_A_five`, `min_le_matchingTargetExcess_of_mem_admissibleRegion`, `claim_admissible_subset_of_two_mul_le`, `claim_admissible_subset` |
| Claim 4.2 (`cl:g:convex`) | `claim_boundaryG_discrete_convex`, `claim_boundaryG_convexOn`, `cliqueConePhi_le_max_of_mem_admissibleUpperRegion` |
| Theorem 5.1 (`thm:l=2:asymp`) | `thm_l2_finite`, `thm_l2_finite_fin`, `thm_l2_asymp` |
