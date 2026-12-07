# An Iterative Process for the Feasibility-Seeking Problem with Sets That Are Unions of Convex Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yair Censor and Alexander J. Zaslavski, *"An iterative process for the feasibility-seeking problem with sets that are unions of convex sets"*, `arXiv:2504.04912v1` (2025).

## Formalization Notes

The notes below record minor statement and notation discrepancies observed while formalizing Yair Censor and Alexander J. Zaslavski, *"An iterative process for the feasibility-seeking problem with sets that are unions of convex sets"*, `arXiv:2504.04912v1` (`main.tex`).

### 1. Discarded vs. Retained Index Set $R$ in Example 4.4

- **Source location**: `arXiv:2504.04912v1`, Section 4, Example 4.4 (`main.tex`, lines 526–544, specifically line 539), compared against Algorithm 1, Step (2)–(3), equation (4.11) (`main.tex`, lines 331–340).
- **Note**: In Algorithm 1, equation (4.11) defines
  $$R := \{r \mid 1 \leq r \leq m_1 \text{ for which } \tau(r, m + 1) \neq r \text{ has occurred}\},$$
  and Step (3) retains the complement $\{1, 2, \dots, m_1\} \setminus R$ while deleting $R$. In Example 4.4 ($m = 2$, $m_1 = 4$, $m_2 = 2$ in $\mathbb{R}^2$), the unique nearest-piece transitions satisfy $\theta(1, 1) = 1$, $\theta(1, 2) = 2$, $\theta(1, 3) = 2$, $\theta(1, 4) = 1$, $\theta(2, 1) = 1$, and $\theta(2, 2) = 2$, so at the end of the first sweep ($m + 1 = 3$):
  $$\tau(1, 3) = 1, \quad \tau(2, 3) = 2, \quad \tau(3, 3) = 2 \neq 3, \quad \tau(4, 3) = 1 \neq 4.$$
  Line 539 writes *"In this example, Condition 4.1 holds and $R = \{1, 2\}$ so that if $r = 1$ we solve a convex feasibility-seeking problem with two sets $C_{1,1}, C_{2,1}$ which has a unique solution $(0, 0)$, and if $j = 2$ we deal with an inconsistent convex feasibility-seeking problem with sets $C_{1,2}, C_{2,2}$ which does not have a solution."* Here `{1, 2}` is the **retained** set $\{1, 2, 3, 4\} \setminus R$ of surviving orbits passed to Step (3), whereas under equation (4.11) the **discarded** set is $R = \{3, 4\}$. (Indeed, for any branch with $C \cap C_{1,r} \neq \emptyset$, such as $r = 1$ where $C \cap C_{1,1} = \{(0, 0)\}$, Condition 4.1 forces $\tau(r, m + 1) = r$ and hence $r \notin R$.)
- **Lean witness & amended statements** (`Papers/arxiv_2504_04912/Example.lean`, `0`-indexed `Fin 4 = {0, 1, 2, 3}` corresponding to `1`-indexed `{1, 2, 3, 4}`):
  - Standing assumptions verified on `EuclideanSpace ℝ (Fin 2)`: `Papers.arxiv_2504_04912.isUCSFamily_planarBallUCS`, `Papers.arxiv_2504_04912.nonempty_ucsIntersection_planarBallUCS`, `Papers.arxiv_2504_04912.isPieceSelective_planarBallUCS`.
  - Disproof of `R = {1, 2}` (`{0, 1}` in `Fin 4`) under equation (4.11): `Papers.arxiv_2504_04912.pucsDiscardedSet_planarBallUCS_ne`.
  - Exact discarded and retained index sets: `Papers.arxiv_2504_04912.pucsDiscardedSet_planarBallUCS` (`= {2, 3}`) and `Papers.arxiv_2504_04912.pucsRetainedSet_planarBallUCS` (`= {0, 1}`).

### 2. Wraparound Index $i = m$ in the Sufficient Condition Remark for Condition 4.1

- **Source location**: `arXiv:2504.04912v1`, Section 4 (`main.tex`, lines 278–280), referring to Condition 4.1 (lines 255–271) and Proposition 4.3 (lines 481–490).
- **Note**: Lines 278–280 state that Proposition 4.3 implies Condition 4.1 *"if for each $i \in \{1, 2, \dots, m - 1\}$ and each $x \in C_i$, $P_{C_{i+1}}(x)$ is a singleton."* Because Condition 4.1 quantifies over all $i \in \{1, 2, \dots, m\}$ (using the appended copy $C_{m+1} = C_1$ from equation (4.1)), restricting the singleton hypothesis to $i \in \{1, 2, \dots, m - 1\}$ leaves the wraparound projection $P_{C_1}(x)$ for $x \in C_m$ unconstrained. For instance, in $\mathbb{R}^2$ with $m = 2$, $C_1 = \{0\} \cup \{2 e_0\}$, and $C_2 = \{0\} \cup \{e_0\}$ (where $e_0 = (1, 0)$), both $C_1$ and $C_2$ are UCS sets with nonempty intersection $C_1 \cap C_2 = \{0\}$, and for every $i \in \{1, \dots, m - 1\} = \{1\}$ and $x \in C_1$, $P_{C_2}(x)$ is a singleton ($P_{C_2}(0) = \{0\}$ and $P_{C_2}(2 e_0) = \{e_0\}$); however, at $i = m = 2$ and $x = e_0 \in C_{2,2}$, $P_{C_3}(e_0) = P_{C_1}(e_0) = \{0, 2 e_0\}$ has two points and Condition 4.1 does not hold. Requiring $P_{C_{i+1}}(x)$ to be a singleton for all $i \in \{1, 2, \dots, m\}$ and $x \in C_i$ yields Condition 4.1 immediately from Proposition 4.3.
- **Lean counterexample & amended statement** (`Papers/arxiv_2504_04912/Algorithm.lean`):
  - Explicit counterexample satisfying the standing assumptions on `EuclideanSpace ℝ (Fin 2)`: `Papers.arxiv_2504_04912.exists_isUCSFamily_singleton_lt_pred_not_isPieceSelective`.
  - Repaired sufficient condition over all `i : Fin m`: `Papers.arxiv_2504_04912.isPieceSelective_of_forall_singleton`.

### Minor Typographical Notes

- In Section 2 (`main.tex`, lines 150–151), $\mathrm{dist}(x, \Omega) := \inf\{\|x - y\| \mid x \in \Omega\}$ prints $x \in \Omega$ in place of the dummy variable $y \in \Omega$; formalized via `Metric.infDist x Ω`.
- In Section 4, Algorithm 1, Step (3) (`main.tex`, line 348), $\tau(r, k + 1) \in \{1, 2, \dots, m_{k+1}\}$ is shorthand for $\{1, 2, \dots, m_{i(k+1)}\}$ (matching Step (2), line 317); formalized via `Fin (numPieces (cyclicControl hC.pos (k + 1)))`.

## Source & Attribution

- **Title**: An iterative process for the feasibility-seeking problem with sets that are unions of convex sets
- **Authors**: Yair Censor (Department of Mathematics, University of Haifa) and Alexander J. Zaslavski (Department of Mathematics, The Technion–Israel Institute of Technology)
- **Copyright**: Copyright © 2025 Yair Censor and Alexander J. Zaslavski; retained supplied notice from compiled `main.tex`: `© 2022 Communications in Optimization Theory`, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2504.04912v1 (`arXiv:2504.04912v1`, `math.OC`, 7 April 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2504_04912.lean` and `Papers/arxiv_2504_04912/` together with `README.md` constitute an AI-generated formalization adapted from `arXiv:2504.04912v1`, translating the paper's definitions, iterative algorithm, propositions, theorems, example, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry` declarations, and zero unproved assumptions.

- **General Hilbert-space generality**: Sections 2–4 are formalized over arbitrary real inner product and complete real Hilbert spaces `H` (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`) without imposing finite-dimensionality restrictions.
- **Full compiled-paper coverage**: Covers closed-ball and convex orthogonal-projection preliminaries (Section 2), unions of convex sets (UCS) decompositions, set-valued metric projections, finite-piece projection representations, and problem formulation (Section 3), the appended wraparound set, uniform piece-selectivity condition (Condition 4.1), cyclic control sequence, PUCS algorithm (Algorithm 1), asymptotic regularity and UCS distance convergence (Theorem 4.2), strong norm convergence under Bauschke–Borwein bounded regularity (and unconditionally in proper real Hilbert spaces), uniform piece selection over convex domains (Proposition 4.3), and the concrete two-dimensional closed-ball problem in `EuclideanSpace ℝ (Fin 2)` (Example 4.4).

## Module Overview & Source Mapping

| Module | Source sections & labels (`arXiv:2504.04912v1`) | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2504_04912/Defs.lean` | Section 2 (eq. (2.1)), Section 3 Definitions 3.1–3.2 & Remark 3.3, Section 4 non-uniqueness remark, Proposition 4.3 | `Papers.arxiv_2504_04912.closedBall_add_singleton`, `Papers.arxiv_2504_04912.infDist_closedBall_eq_max`, `Papers.arxiv_2504_04912.existsUnique_mem_and_norm_sub_eq_infDist`, `Papers.arxiv_2504_04912.IsUCSDecomposition`, `Papers.arxiv_2504_04912.IsUCSSet`, `Papers.arxiv_2504_04912.ucsPieceProj`, `Papers.arxiv_2504_04912.nearestPieceIndices`, `Papers.arxiv_2504_04912.metricProjSet_iUnion_eq_image_nearestPieceIndices`, `Papers.arxiv_2504_04912.exists_eq_singleton_metricProjSet_iUnion_iff`, `Papers.arxiv_2504_04912.exists_isUCSDecomposition_not_subsingleton_metricProjSet`, `Papers.arxiv_2504_04912.exists_piece_metricProjSet_subset_of_convex`, `Papers.arxiv_2504_04912.existsUnique_piece_metricProjSet_eq_and_infDist_lt_of_convex` |
| `Papers/arxiv_2504_04912/Algorithm.lean` | Section 3 Problem 3.4 (eq. (3.7)), Section 4 appended set (eq. (4.1)), Condition 4.1, Proposition 4.3 sufficiency remark, cyclic control sequence, Algorithm 1 (eqs. (4.6), (4.7), (4.11)) | `Papers.arxiv_2504_04912.IsUCSFamily`, `Papers.arxiv_2504_04912.ucsLargeSet`, `Papers.arxiv_2504_04912.ucsIntersection`, `Papers.arxiv_2504_04912.appendedUCSFamily`, `Papers.arxiv_2504_04912.ucsIntersection_appendedUCSFamily`, `Papers.arxiv_2504_04912.cyclicControl`, `Papers.arxiv_2504_04912.IsPieceSelective`, `Papers.arxiv_2504_04912.pieceTransition`, `Papers.arxiv_2504_04912.isPieceSelective_of_forall_singleton`, `Papers.arxiv_2504_04912.exists_isUCSFamily_singleton_lt_pred_not_isPieceSelective`, `Papers.arxiv_2504_04912.pucsPieceIndex`, `Papers.arxiv_2504_04912.pucsIter`, `Papers.arxiv_2504_04912.IsPUCSOrbit`, `Papers.arxiv_2504_04912.pucsDiscardedSet`, `Papers.arxiv_2504_04912.pucsRetainedSet`, `Papers.arxiv_2504_04912.pucsDiscardedSet_ne_univ`, `Papers.arxiv_2504_04912.ucsIntersection_inter_piece_eq_iInter` |
| `Papers/arxiv_2504_04912/Convergence.lean` | Section 4 Theorem 4.2 (eqs. (4.14)–(4.16), (4.18)) & bounded-regularity convergence remark (Bauschke–Borwein 1996, Definition 5.1) | `Papers.arxiv_2504_04912.norm_sub_sq_add_norm_sub_succ_sq_le_of_isPUCSOrbit`, `Papers.arxiv_2504_04912.summable_norm_sub_succ_sq_of_isPUCSOrbit`, `Papers.arxiv_2504_04912.tsum_norm_sub_succ_sq_le_of_isPUCSOrbit`, `Papers.arxiv_2504_04912.pucs_tendsto_norm_sub_succ_and_infDist`, `Papers.arxiv_2504_04912.pucsIter_tendsto_norm_sub_succ_and_infDist`, `Papers.arxiv_2504_04912.pucsPostSweep_tendsto_norm_sub_succ_and_infDist`, `Papers.arxiv_2504_04912.exists_retained_and_pucs_tendsto_of_feasible`, `Papers.arxiv_2504_04912.IsFejerMonotone`, `Papers.arxiv_2504_04912.IsBoundedlyRegular`, `Papers.arxiv_2504_04912.exists_mem_and_tendsto_of_isPUCSOrbit_of_isBoundedlyRegular`, `Papers.arxiv_2504_04912.exists_mem_and_tendsto_of_isPUCSOrbit_of_properSpace` |
| `Papers/arxiv_2504_04912/Example.lean` | Section 4 Example 4.4 | `Papers.arxiv_2504_04912.planarBallUCS`, `Papers.arxiv_2504_04912.isUCSFamily_planarBallUCS`, `Papers.arxiv_2504_04912.planarBallUCS_zero_zero_inter_one_zero`, `Papers.arxiv_2504_04912.planarBallUCS_zero_one_inter_one_one`, `Papers.arxiv_2504_04912.ucsIntersection_planarBallUCS`, `Papers.arxiv_2504_04912.isPieceSelective_planarBallUCS`, `Papers.arxiv_2504_04912.pucsDiscardedSet_planarBallUCS`, `Papers.arxiv_2504_04912.pucsRetainedSet_planarBallUCS`, `Papers.arxiv_2504_04912.planarBallUCS_tendsto_of_isPUCSOrbit`, `Papers.arxiv_2504_04912.planarBallUCS_pucsIter_tendsto_zero` |
| `Papers/arxiv_2504_04912.lean` | Paper umbrella re-export | Re-exports `Defs`, `Algorithm`, `Convergence`, and `Example` |
