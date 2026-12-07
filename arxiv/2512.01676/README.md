# Feedback vertex sets of digraphs with bounded maximum degree (`arXiv:2512.01676v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Feedback vertex sets of digraphs with bounded maximum degree*
- **Author(s)**: Jiangdong Ai, Gregory Gutin, Xiangzhou Liu, Anders Yeo, Yacong Zhou
- **Copyright**: Copyright © 2025 Jiangdong Ai, Gregory Gutin, Xiangzhou Liu, Anders Yeo, Yacong Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.01676 (`arXiv:2512.01676v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, claims, theorems, corollaries, tightness
constructions, and Section 4 optimality bounds in Jiangdong Ai, Gregory Gutin, Xiangzhou Liu,
Anders Yeo, and Yacong Zhou, *Feedback vertex sets of digraphs with bounded maximum degree*
(`arXiv:2512.01676v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations specific to this paper live in `namespace Papers.arxiv_2512_01676` and are
exported via `Papers/arxiv_2512_01676.lean`. Paper-independent digraph feedback vertex set theory,
maximum total degree, the extremal ratio `Digraph.orientedMaxDegreeFvsSup`, and the two open
conjecture predicates live in `PaperLib.Combinatorics.Digraph.FeedbackVertexSet`.

A minor repairable discrepancy in the literal Section 4 asymptotic comparison inequality at
`main-2.tex:1877` is disproved and sharply repaired in
`Papers/arxiv_2512_01676/ErdosMoser.lean` with the intended downstream optimality bound (`θ ≤ 2`)
proved intact; see `## Formalization Notes` below.

## Formalization Notes

### Section 4 asymptotic comparison inequality (`main-2.tex:1877`, `arXiv:2512.01676v1`)

In Section 4 (*Conclusions*), after recalling the Erdős–Moser tournament bound
$\mathrm{fvs}(T) / |V(T)| \ge 1 - (2\lfloor \log_2 n\rfloor + 1) / n$ on $n = k + 1$ vertices,
`main-2.tex:1877` writes:
> Note that $k = n - 1$ and $1 - \frac{2\lfloor \log_2(k + 1)\rfloor + 1}{k + 1} \ge 1 - \frac{2\log_2 k}{k}$ for $k$ large enough.

- **Counterexample family**: The literal inequality does not hold for all sufficiently large $k$.
  Whenever $k = 2^m$ with $m \ge 3$, we have $\lfloor \log_2(2^m + 1)\rfloor = m = \log_2(2^m)$, so
  \[
    \frac{2\lfloor \log_2(k + 1)\rfloor + 1}{k + 1} - \frac{2\log_2 k}{k}
    = \frac{2m + 1}{2^m + 1} - \frac{2m}{2^m}
    = \frac{2^m - 2m}{2^m(2^m + 1)} > 0,
  \]
  reversing the stated inequality for infinitely many arbitrarily large $k$. Formalized under
  standard Lean axioms in `Papers/arxiv_2512_01676/ErdosMoser.lean` as
  `Papers.arxiv_2512_01676.not_eventually_erdos_moser_ineq` and
  `Papers.arxiv_2512_01676.not_eventually_erdos_moser_ineq_floor_logb`.
- **Sharp repairs and downstream optimality**:
  1. *Infinitely often*: The literal inequality holds along $k = 2^{m + 1} - 2$ for every $m \ge 3$
     (`Papers.arxiv_2512_01676.erdos_moser_asymptotic_ineq_infinitely_often`).
  2. *Eventually with any constant $c > 2$*: For every real $c > 2$,
     $1 - (\lfloor 2\log_2(k + 1)\rfloor + 1) / (k + 1) \ge 1 - c \log_2 k / k$ holds for all
     sufficiently large $k$ (`Papers.arxiv_2512_01676.erdos_moser_asymptotic_ineq_eventually`).
  3. *Downstream optimality intact*: The intended conclusion at `main-2.tex:1878`—that any
     constant $\theta$ witnessing `Digraph.AsymptoticOrientedMaxDegreeFvsConjecture` must satisfy
     $\theta \le 2$—holds unconditionally and is proved in
     `Papers.arxiv_2512_01676.asymptotic_conjecture_theta_le_two` via the $n = 2^m$ family
     (`Papers.arxiv_2512_01676.erdos_moser_pow_two_fvs`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None. The two open conjectures in
  Section 4 (Conjectures 4.1 and 4.2) are formalized as canonical predicates
  `Digraph.AsymptoticOrientedMaxDegreeFvsConjecture` and
  `Digraph.OrientedMaxDegreeSixFvsConjecture` in
  `PaperLib.Combinatorics.Digraph.FeedbackVertexSet`, and all paper theorems (including the
  optimality bound `asymptotic_conjecture_theta_le_two` and the lower bound `f(6) ≥ 4/7`) are
  proved unconditionally under standard Lean axioms.

## Module Map

| Module | Contents |
|---|---|
| `PaperLib.Combinatorics.Digraph.FeedbackVertexSet` | Paper-independent `Digraph.maxTotalDegree`, `Digraph.IsFeedbackVertexSet`, `Digraph.feedbackVertexNumber`, WCC/SCC decomposition, `Digraph.orientedMaxDegreeFvsSup`, and the two Section 4 conjecture predicates |
| `Papers.arxiv_2512_01676.ClassH` | Base digraphs `H1`, `H2`, `H3` (Fig. 1), recursive class `InClassH` (Fig. 2), and invariants |
| `Papers.arxiv_2512_01676.ClassHLemma` | Strong-component characterization of `InClassH` and Lemma 2.3 (a)–(d) |
| `Papers.arxiv_2512_01676.ClassHTree` | Component count `hCount`, SCC-tree characterization, replacement lemma, and pure-`H1` degree-2 counting |
| `Papers.arxiv_2512_01676.OrgraphDelta4Setup` | `IsCounterexample`, `IsMinCounterexample`, and Claims A–B |
| `Papers.arxiv_2512_01676.OrgraphDelta4Cuts` | Cut lower bounds and Claims C–D |
| `Papers.arxiv_2512_01676.OrgraphDelta4SubclaimE1` | Subclaim E.1 and `H2` subdigraph embedding helpers |
| `Papers.arxiv_2512_01676.OrgraphDelta4MinDeg` | Subclaim E.2 and Claim E (`δ(D) ≥ 3`) |
| `Papers.arxiv_2512_01676.OrgraphDelta4Regular` | Claim F (`D` is 2-regular) |
| `Papers.arxiv_2512_01676.OrgraphDelta4Reducible` | `IsReduciblePair`, peeling lemmas, and Claim G (a)–(d) |
| `Papers.arxiv_2512_01676.OrgraphDelta4Triangles` | Claims H–M (no transitive triangle, no induced `H2`/`H3`, no subgraph `Q`, no `(3, 3)` reducible pair with `≤ 8` arcs, unique 3-cycle per arc, local induced matching of size 2) |
| `Papers.arxiv_2512_01676.OrgraphDelta4Main` | Claims N–P, Theorem 2.1, Corollary 2.2, and `f(4) = 3/7`, `f(5) = 1/2` |
| `Papers.arxiv_2512_01676.FeedbackArcBounds` | Odd symmetric cycle class `InClassCo`, Claims 1–3, Lemma 3.1, and Theorems 2.4, 3.2, and 3.3 |
| `Papers.arxiv_2512_01676.Tightness` | Explicit tightness witnesses for Corollary 2.2 (Fig. 3), Theorems 2.4, 3.2, and 3.3, and Conjecture 4.2 (Paley tournament $T_7$); odd symmetric cycle sharpness; `f(4) ≥ 3/7`, `f(5) ≥ 1/2`, `f(6) ≥ 4/7` |
| `Papers.arxiv_2512_01676.ErdosMoser` | Section 4 Erdős–Moser tournament lower bounds, disproof and sharp repairs of `main-2.tex:1877`, and `asymptotic_conjecture_theta_le_two` (`θ ≤ 2`) |
| `Papers.arxiv_2512_01676` | Top-level umbrella module re-exporting all 14 paper modules |

## Statement Correspondence

| Source Reference (`main-2.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2512_01676.*` unless noted) |
|---|---|
| Class $\mathcal{H}$, $H_1, H_2, H_3$, $h(D)$ (Section 2.1, Figs. 1–2) | `H1`, `H2`, `H3`, `InClassH`, `hCount` |
| Theorem 2.1 | `main4`, `main4_nat` |
| Corollary 2.2 | `mainCor`, `mainCor_nat` |
| Corollary 2.2 tightness witness (Fig. 3) | `orgraph4Witness`, `orgraph4Witness_fvs`, `three_sevenths_le_orientedMaxDegreeFvsSup_four` |
| Lemma 2.3 (a)–(d) | `Hlemma_a`, `Hlemma_a_real`, `Hlemma_b`, `Hlemma_c`, `Hlemma_c_int`, `Hlemma_c_sum`, `Hlemma_d`, `Hlemma_d_int`, `Hlemma_d_sum` |
| Claim A (proof of Theorem 2.1) | `claimA_connected`, `claimA_hCount_eq_zero`, `claimA_two_edge_connected` |
| Claim B (proof of Theorem 2.1) | `claimB_four_le_card` |
| Claim C (proof of Theorem 2.1) | `claimC_three_le_boundary_arcs` |
| Claim D (proof of Theorem 2.1) | `claimD_one_le_outDegree`, `claimD_one_le_inDegree` |
| Claim E & Subclaims E.1, E.2 (proof of Theorem 2.1) | `subclaimE1_adj`, `subclaimE2_not_two_regular_nbrs`, `claimE_three_le_totalDegree` |
| Claim F (proof of Theorem 2.1) | `claimF_two_regular` |
| Claim G (a)–(d) (proof of Theorem 2.1) | `IsReduciblePair`, `claimG_a`, `claimG_b`, `claimG_c`, `claimG_d` |
| Claim H (proof of Theorem 2.1) | `claimH_no_transitive_triangle` |
| Claim I (proof of Theorem 2.1) | `claimI_no_induced_H2_H3` |
| Claim J (proof of Theorem 2.1) | `claimJ_no_subgraph_Q` |
| Claim K (proof of Theorem 2.1) | `claimK_no_reducible_3_3` |
| Claim L (proof of Theorem 2.1) | `claimL_unique_three_cycle_of_adj` |
| Claim M (proof of Theorem 2.1) | `claimM_neighborSet_ncard`, `claimM_nbr_induced_matching` |
| Claim N (proof of Theorem 2.1) | `claimN_no_undirected_four_cycle` |
| Claim O (proof of Theorem 2.1) | `claimO_five_cycle_directed` |
| Claim P (proof of Theorem 2.1) | `claimP_false` |
| Class $\mathcal{C}_o$ & Theorem 2.4 | `InClassCo`, `thm_fvs4di`, `thm_fvs4di_nat`, `cycleGraph_odd_toDigraph_fvs`, `half_lt_cycleGraph_odd_toDigraph_fvs` |
| Claim 1 (proof of Theorem 2.4) | `claim41` |
| Claim 2 (proof of Theorem 2.4) | `claim2` |
| Theorem 2.4 tightness witness (Section 2.2) | `digraph4Witness`, `digraph4Witness_fvs` |
| Lemma 3.1 & Claim 3 | `claim1`, `lemma1` |
| Theorem 3.2 | `thm_fvs5o`, `thm_fvs5o_nat` |
| Theorem 3.2 tightness witness (Section 3.1) | `orgraph5Witness`, `orgraph5Witness_fvs`, `one_half_le_orientedMaxDegreeFvsSup_five` |
| Theorem 3.3 | `thm_fvs5di`, `thm_fvs5di_nat` |
| Theorem 3.3 tightness witness (Section 3.2) | `digraph5Witness`, `digraph5Witness_fvs` |
| Section 4 exact values $f(4) = 3/7$, $f(5) = 1/2$ | `orientedMaxDegreeFvsSup_four_eq`, `orientedMaxDegreeFvsSup_five_eq` |
| Conjecture 4.1 & optimality (Section 4) | `Digraph.AsymptoticOrientedMaxDegreeFvsConjecture` (`PaperLib`), `exists_tournament_acyclic_ncard_le`, `erdos_moser_tournament_fvs`, `asymptotic_conjecture_theta_le_two`, `not_eventually_erdos_moser_ineq`, `erdos_moser_asymptotic_ineq_infinitely_often`, `erdos_moser_asymptotic_ineq_eventually` (see `## Formalization Notes`) |
| Conjecture 4.2 & Paley tournament $T_7$ (Section 4) | `Digraph.OrientedMaxDegreeSixFvsConjecture` (`PaperLib`), `paleyT7`, `paleyT7_fvs`, `four_sevenths_le_orientedMaxDegreeFvsSup_six` |
