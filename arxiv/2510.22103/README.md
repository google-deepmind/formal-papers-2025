# EKR-Type Theorems for Pendant Graph Constructions (`arXiv:2510.22103v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Carrion, Melissa M. Fuentes, Zaphenath Joseph, and Alexander Nappo,
*EKR-Type Theorems for Pendant Graph Constructions* (`arXiv:2510.22103v1`).

## Source & Attribution

- **Title**: *EKR-Type Theorems for Pendant Graph Constructions*
- **Author(s)**: Michael Carrion, Melissa M. Fuentes, Zaphenath Joseph, Alexander Nappo
- **Copyright**: Copyright © 2025 Michael Carrion, Melissa M. Fuentes, Zaphenath Joseph, Alexander Nappo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.22103 (`arXiv:2510.22103v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, claims, theorems, and remarks in
`EKR_Type_Theorems_for_Pendant_Graph_Constructions_FINAL_VERSION.tex`
(`arXiv:2510.22103v1`), built directly on canonical `PaperLib` carriers
(`SimpleGraph.indepSetsOfCard`, `SimpleGraph.indepStar`, `SimpleGraph.IsIntersectingIndepFamily`,
`SimpleGraph.IsEKR`, `SimpleGraph.IsStrictlyEKR`, `SimpleGraph.coronaK1`, and
`SimpleGraph.uniformDisjointCliques`):

- **Complete pendant graphs ($K_n^*$)**: shifting-and-shadow proof via Katona's shadow bound and
  classical Erdős–Ko–Rado establishing that $K_n^*$ is `r`-EKR for `0 < n` and `2 * r ≤ n`,
  strictly `r`-EKR for `2 * r < n`, and uniquely maximized by pendant-centered `r`-stars when
  `2 ≤ r` and `2 * r < n` (see `## Formalization Notes` below for the `r = 1` boundary).
- **Disjoint cliques ($n K_m$) & generalized pendant complete graphs ($K_n^m$, $K_n^{\mathbf{s}}$)**:
  full proof of the Bollobás–Leader intersecting family bound on $n K_m$ via Katona's cyclic-arc
  inequality and wreath-product averaging, the `r`-EKR theorem for uniform pendant complete graphs
  $K_n^m$ (`0 < n`, `2 * r ≤ n`), and the inductive `r`-EKR theorem for generalized pendant complete
  graphs $K_n^{\mathbf{s}}$ with arbitrary positive pendant clique sizes (`0 < n`, `2 * r ≤ n`).
- **Pendant path graphs ($P_n^*$)**: unconditional proof via independence-polynomial recurrences
  that the largest `r`-stars of $P_n^*$ (`2 ≤ n`) are centered at $p_2$ and $p_{n-1}$, together
  with explicit intersecting families refuting `(n - k)`-EKR (`2 ≤ k`, `3 * k + 2 ≤ n`),
  `(n - 1)`-EKR (`6 ≤ n`), and `n`-EKR (`4 ≤ n`, including the repaired ceiling bound for odd
  `n - k` and repaired auxiliary set $C'$ for $n \in \{4, 5\}$ in `## Formalization Notes`).

## Formalization Notes

1. **Section 2, Theorem 2 (`\label{thm:KnstarEKR}`, `EKR_Type_Theorems_for_Pendant_Graph_Constructions_FINAL_VERSION.tex:249-251`, `arXiv:2510.22103v1`) — `r = 1` boundary in pendant-centered uniqueness**:
   The second sentence states that when $n > 2r$, equality holds only for an $r$-star centered at a
   pendant vertex. For $r = 1$ and $n \ge 3$ (so $n > 2r = 2$ holds), every vertex of $K_n^*$ defines
   a singleton $1$-star of maximum cardinality $1 = 1 \cdot \binom{n - 1}{0}$; thus $K_n^*$ is
   strictly $1$-EKR (`Papers.arxiv_2510_22103.isStrictlyREKR_pendantCompleteGraph`), while a
   $1$-star centered at a base vertex $v_1 \in V(K_n)$ (`Sum.inl ⟨0, _⟩`) also attains the maximum
   size $1$ and is distinct from every pendant-centered $1$-star
   (`Papers.arxiv_2510_22103.baseStar_one_counterexample_pendantCompleteGraph`). Adding `r ≥ 2`
   (matching Theorem 4 of De Silva, Dionne, Dunkelberg, and Harris, *Involve* 16 (2023), 35–47)
   makes pendant-centered $r$-stars the unique extremal families whenever `2 * r < n`
   (`Papers.arxiv_2510_22103.eq_indepStar_inr_of_card_eq_pendantCompleteGraph`,
   `Papers.arxiv_2510_22103.eq_indepStar_inr_of_isLargestIntersectingIndep_pendantCompleteGraph`).
2. **Section 4, Proof of Theorem 6 (`\label{notEKR1}`, `EKR_Type_Theorems_for_Pendant_Graph_Constructions_FINAL_VERSION.tex:611-614`, `arXiv:2510.22103v1`) — ceiling inequality for odd $n - k$**:
   The proof writes $\lceil (n - k)/2 \rceil \le (n - k)/2$ under $n \ge 3k + 2$, which fails when
   $n - k$ is odd (witnessed at $k = 2, n = 9$ by
   `Papers.arxiv_2510_22103.odd_ceil_half_counterexample_nine_two`). Using $(n - k + 1)/2$ in the
   intermediate bound gives $k + \lceil (n - k)/2 \rceil \le k + (n - k + 1)/2 < n - k$ for every
   $n \ge 3k + 2$ (`Papers.arxiv_2510_22103.sub_k_ceil_bound_sharp`), so Theorem 6 itself holds in
   full (`Papers.arxiv_2510_22103.not_isREKR_pendantPathGraph_sub`).
3. **Section 4, Proof of Theorem 8 (`\label{notEKR3}`, `EKR_Type_Theorems_for_Pendant_Graph_Constructions_FINAL_VERSION.tex:667-670`, `arXiv:2510.22103v1`) — coincidence $C = A^c$ at $n \in \{4, 5\}$**:
   To show that at least two independent $n$-sets of $P_n^*$ avoid $p_2$ for all $n \ge 4$, the text
   displays $A^c = \{x_i : i \text{ even}\} \cup \{p_i : i \text{ odd}\}$
   (`Papers.arxiv_2510_22103.paritySetAc`) alongside
   $C = \{x_2, x_4\} \cup \{p_i : i \notin \{2, 4\}\}$ (`Papers.arxiv_2510_22103.paperAuxSetC`).
   While $C \ne A^c$ for $n \ge 6$ (`Papers.arxiv_2510_22103.paperAuxSetC_ne_paritySetAc_of_six_le`),
   at $n = 4$ and $n = 5$ we have $C = A^c$
   (`Papers.arxiv_2510_22103.paperAuxSetC_eq_paritySetAc_four`,
   `Papers.arxiv_2510_22103.paperAuxSetC_eq_paritySetAc_five`). Replacing $C$ with
   $C' = \{x_2\} \cup \{p_i : i \ne 2\}$ (`Papers.arxiv_2510_22103.repairedAuxSetC`) provides an
   independent $n$-set avoiding $p_2$ distinct from $A^c$ for every $n \ge 4$
   (`Papers.arxiv_2510_22103.repairedAuxSetC_ne_paritySetAc`,
   `Papers.arxiv_2510_22103.second_pendant_notMem_repairedAuxSetC`), so Theorem 8 itself holds
   in full (`Papers.arxiv_2510_22103.not_isREKR_pendantPathGraph_self`).

## Module Map

| Source section (`arXiv:2510.22103v1`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Umbrella export | `Papers/arxiv_2510_22103.lean` | Re-exports all modules under `Papers.arxiv_2510_22103` |
| Section 1 (Introduction), Section 3 | `Papers/arxiv_2510_22103/Defs.lean` | `indepFinsets`, `indepStar`, `IsREKR`, `IsStrictlyREKR`, `pendantGraph`, `genPendantGraph`, `uniformPendantGraph`, `pendantGraphIsoUniformOne`, `disjointCliques` |
| Section 2, Section 3 | `Papers/arxiv_2510_22103/GraphShift.lean` | `sShadow`, `sShadow_eq_shadow_iterate`, `katona_sShadow_bound`, `memberShift`, `graphShift`, `exists_reflTransGen_graphShift_stable` |
| Section 2 (`\label{sec3}`, Claims 1–3, Theorem 2 `\label{thm:KnstarEKR}`) | `Papers/arxiv_2510_22103/CompletePendant.lean` | `card_indepStar_pendantCompleteGraph_inr`, `intersecting_pendantBaseTrace`, `le_card_inter_complPendantTrace`, `disjoint_starPendantTrace_sShadow_complPendantTrace`, `isREKR_pendantCompleteGraph`, `isStrictlyREKR_pendantCompleteGraph`, `eq_indepStar_inr_of_isLargestIntersectingIndep_pendantCompleteGraph` |
| Section 3 (`\label{sec4}`, Theorem 3 `\label{thm:BollobasLeader}`) | `Papers/arxiv_2510_22103/DisjointCliques.lean` | `card_indepFinsets_disjointCliques`, `bollobas_leader_disjointCliques`, `card_le_disjointCliques_of_two_mul_le` |
| Section 3 (`\label{sec4}`, Claims 4–6, Theorems 4–5 `\label{thm:PendantKn}`) | `Papers/arxiv_2510_22103/GeneralizedComplete.lean` | `isIntersectingIndep_pendantTrace_uniformPendantCompleteGraph`, `card_indepStar_uniformPendantCompleteGraph_inr`, `isREKR_uniformPendantCompleteGraph`, `isIntersectingIndep_link_genPendantCompleteGraph`, `card_indepStar_genPendantCompleteGraph_split`, `isREKR_genPendantCompleteGraph` |
| Section 4 (`\label{sec5}`, Remark 9) | `Papers/arxiv_2510_22103/PendantPathStars.lean` | `card_indepStar_pendantGraph_inl_le_inr`, `card_indepStar_pendantPathGraph_le_second`, `maxIndepStarCard_pendantPathGraph_eq_second`, `maxIndepStarCard_pendantPathGraph_eq_penultimate` |
| Section 4 (`\label{sec5}`, Theorems 6–8 `\label{notEKR1}`–`\label{notEKR3}`) | `Papers/arxiv_2510_22103/PendantPath.lean` | `not_isREKR_pendantPathGraph_sub`, `not_isREKR_pendantPathGraph_pred`, `not_isREKR_pendantPathGraph_self`, `repairedAuxSetC`, `sub_k_ceil_bound_sharp` |
