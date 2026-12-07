# Formalization of `arXiv:2510.02783`: On Unconditionality and Higher-Order Schreier Unconditionality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Mark Shiliaev, *"On Unconditionality and Higher-Order Schreier
Unconditionality"* (`arXiv:2510.02783`, `main.tex`). All
declarations live inside `namespace Papers.arxiv_2510_02783` and are re-exported by
[`Papers/arxiv_2510_02783.lean`](Papers/arxiv_2510_02783/).

## Formalization Notes

Source: Mark Shiliaev, *"On Unconditionality and Higher-Order Schreier Unconditionality"*,
`arXiv:2510.02783` (`main.tex`).

### 1. Minimum-Index Hypothesis in Lemma 3.1 (`\label{unb_F}`, `main.tex:339-345`)

- **Statement in source (`main.tex:339-345`)**: Lemma 3.1 states that for every $n \in \mathbb{N}$
  (where the paper uses `1`-indexed $\mathbb{N} = \{1, 2, \dots\}$) and every $A \subseteq \omega_1$
  such that $\sup_{\alpha \in A} F(n, \alpha) = \infty$, we have
  $\mathcal{P}_{<\infty}(\mathbb{N}_{\ge n}) \subseteq \bigcup_{\alpha \in A} S_\alpha$, via
  the claim that $\{n, n+1, \dots, n + F(n, \alpha)\} \in S_\alpha$.
- **Why it fails at the minimum index ($n = 1$ in `1`-indexed $\mathbb{N}$, i.e., `n = 0` in `0`-indexed Lean `ℕ`)**:
  By the inductive definition of the Schreier families (`main.tex:200-205`), any nonempty
  $E \in S_{\gamma+1}$ is a union $\bigcup_{i=1}^m E_i$ with $m \le E_1 < \dots < E_m$ and
  $E_i \in S_\gamma$. When the minimum element (`1` in `1`-indexed notation, `0` in Lean) belongs
  to $E$, the condition $m \le E_1$ forces $m = 1$, so by transfinite induction on
  $\alpha < \omega_1$, the only subsets containing the minimum element in $S_\alpha$ are
  singletons (`mem_schreierFamily_zero_subset` in
  [`SchreierTree.lean`](Papers/arxiv_2510_02783/SchreierTree.lean)). In particular, $\{1, 2\} \notin \bigcup_{\alpha < \omega_1} S_\alpha$
  (`{0, 1} ∉ SchreierFamily sys α` in `0`-indexed Lean `ℕ`, proved in
  `not_mem_schreierFamily_zero_one`), even though $\sup_{\alpha < \omega_1} F(1, \alpha) = \infty$
  (`tendsto_treeRank_atTop sys 0`).
- **Counterexample witness**: `erratum_unbF_zero_counterexample` in
  [`MainResults.lean`](Papers/arxiv_2510_02783/MainResults.lean) (together with `not_mem_schreierFamily_zero_one` in
  [`SchreierTree.lean`](Papers/arxiv_2510_02783/SchreierTree.lean)) proves that for every valid approximating sequence
  system `sys`,
  $$(\forall M : \mathbb{N},\; \exists \alpha < \omega_1,\; M \le F(0, \alpha))
    \quad\text{and}\quad
    \{0, 1\} \notin \bigcup_{\alpha < \omega_1} S_\alpha.$$
- **Adjusted formulation and downstream impact**: Adding the hypothesis $n \ge 2$ in `1`-indexed
  $\mathbb{N}$ (`1 ≤ n` in `0`-indexed Lean `ℕ`) makes the inductive step
  $\{n, \dots, k\} \in S_\gamma \implies \{n, \dots, k+1\} = \{n, \dots, k\} \cup \{k+1\} \in S_{\gamma+1}$
  valid with $m = 2 \le n$ (`Icc_succ_mem_schreierStep`, `Icc_add_treeRank_mem_schreierFamily`,
  and `iUnion_schreierFamily_of_unbounded_treeRank` in [`SchreierTree.lean`](Papers/arxiv_2510_02783/SchreierTree.lean)).
  Because $F(n, \alpha)$ is non-decreasing in $n$, Corollary 3.5 (`\label{3Main}`,
  `exists_tail_subset_iUnion_schreierFamily`) and Main Theorem 5.2 remain completely valid
  without modification (simply applying Lemma 3.1 at $\max(n, 2)$ in `1`-indexed notation, i.e.
  `max n 1` in `0`-indexed Lean `ℕ`).

## Source & Attribution

- **Title**: On Unconditionality and Higher-Order Schreier Unconditionality
- **Author**: Mark Shiliaev
- **Source**: `arXiv:2510.02783v1` (<https://arxiv.org/abs/2510.02783>),
  `main.tex`
- **Copyright**: Copyright (c) 2025 Mark Shiliaev
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>). As stated in CC BY 4.0 §5, the
  original work is provided without warranties of any kind.
- **Adaptation & Non-Endorsement Notice**: This directory contains an AI-generated Lean 4
  formalization and accompanying documentation adapted from `arXiv:2510.02783` by translating the
  mathematical definitions, theorem statements, and proofs into Lean 4. No endorsement of this
  formalization by the original author is implied.

## Conditional Hypotheses

- **Explicit set-theoretic / question hypotheses (not kernel axioms):** `ConditionA` (equivalent to
  $\mathfrak{b} = \aleph_1$), its negation `¬ ConditionA`, and `Cardinal.ContinuumHypothesis` are
  passed as explicit `Prop` hypotheses to the conditional theorems in Sections 4–6.

## Module Architecture

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`SchreierTree.lean`](Papers/arxiv_2510_02783/SchreierTree.lean) | Sections 1–3 (`main.tex:199-206`, `251-255`, `280-368`) | `SchreierFamily`, `ApproxSystem`, `isAlmostSubset_schreierFamily`, `OrientedTreeEdge`, `OrientedTreePath`, `treeRank` ($F(n,\alpha)$), `treeRank_eq_sSup_paths`, `le_treeRank_add_nat` (Cor. 2.2), `eventually_treeRank_lt_of_lt` (Lem. 2.3), `tendsto_treeRank_atTop` (Cor. 2.4), `iUnion_schreierFamily_of_unbounded_treeRank` (Lem. 3.1), `IsUniformlyBounded` (Def. 3.2), `treeRankFamily` (Def. 3.3), `isUniformlyBounded_treeRankFamily_of_bddAbove` (Lem. 3.4), `exists_tail_subset_iUnion_schreierFamily` (Cor. 3.5) |
| [`ConditionA.lean`](Papers/arxiv_2510_02783/ConditionA.lean) | Sections 4 & 6 (`main.tex:257-261`, `371-404`, `431-486`) | `schreierFamily_add_nat_mono` (Lem. 4.1), `ApproxSystemUpTo.shiftAt` (Cor. 4.2), `defaultApproxSystem`, `ConditionA`, `conditionA_iff_boundingNumber_eq_aleph_one`, `conditionA_of_continuumHypothesis`, `exists_approxSystem_treeRank_ge` (Lem. 4.3), `intervalUpperBound` ($G(n,\alpha)$, Rem. 6.1), `isUniformlyBounded_intervalBoundFamily` (Lem. 6.2), `exists_uncountable_intervalBound_le` (Lem. 6.3), `schreierOmega1` ($S_{\omega_1}$, Def. 6.4), `exists_Icc_notMem_schreierOmega1` (Lem. 6.6) |
| [`FamilyBases.lean`](Papers/arxiv_2510_02783/FamilyBases.lean) | Sections 1 & 5 (`main.tex:208-231`, `409-411`) | `IsFamilyUnconditionalWith`, `IsFamilyUnconditional` (Def. 1.2), `IsFamilyGreedyWith`, `IsFamilyGreedy` (Def. 1.1), `isFamilyUnconditionalWith_iUnion`, `isFamilyGreedyWith_iUnion`, `isFamilyUnconditional_of_isAlmostSubset`, `isFamilyGreedy_of_isAlmostSubset`, `isUnconditional_of_isFamilyUnconditional_tail`, `isGreedy_of_isFamilyGreedy_tail` (Lem. 5.1) |
| [`SchreierBlockWeights.lean`](Papers/arxiv_2510_02783/SchreierBlockWeights.lean) | Section 1 (`main.tex:239`) | `exists_schreier_block_weights` |
| [`BeanlandChuCounterexample.lean`](Papers/arxiv_2510_02783/BeanlandChuCounterexample.lean) | Section 1 (`main.tex:239`) | `exists_basis_schreierSucc_not_unconditional` (Lem. 1.3(2), unconditionality part) |
| [`BeanlandChuGreedyCounterexample.lean`](Papers/arxiv_2510_02783/BeanlandChuGreedyCounterexample.lean) | Section 1 (`main.tex:239`) | `exists_basis_schreierSucc_not_greedy` (Lem. 1.3(2), greediness part) |
| [`MainResults.lean`](Papers/arxiv_2510_02783/MainResults.lean) | Sections 1, 5 & 6 (`main.tex:235-247`, `264-271`, `412-422`, `468-486`) | `isUnconditional_iff_forall_schreierAdd`, `isGreedy_iff_forall_schreierAdd` (Lem. 1.3(1)), `QuestionUnconditionalProp`, `QuestionGreedyProp`, `QuestionUnconditionalFor`, `QuestionGreedyFor` (Quest. 1.4), `exists_approxSystem_question_of_conditionA`, `exists_approxSystem_question_of_ch`, `isUnconditional_of_forall_schreier_of_conditionA`, `isGreedy_of_forall_schreier_of_conditionA`, `isUnconditional_of_forall_schreier_of_ch`, `isGreedy_of_forall_schreier_of_ch` (Thm. 5.2), `isFamilyUnconditional_schreierOmega1_imp`, `isFamilyGreedy_schreierOmega1_imp` (Lem. 6.5 / Lem. 1.6), `exists_schreierOmega1_without_intervals` (Lem. 6.6 / Lem. 1.7), `erratum_unbF_zero_counterexample` |

## Scope & Conventions

- **Indexing**: Lean's `ℕ` is `0`-indexed, so index `n : ℕ` corresponds to `n + 1` in the
  paper's `1`-indexed $\mathbb{N} = \{1, 2, \dots\}$. All thresholds in the formalization are
  shifted accordingly (`0`-indexed `1 ≤ n` corresponds to `1`-indexed $n \ge 2$).
- **Theorem 5.2**: `isUnconditional_of_forall_schreier_of_not_isUniformlyBounded` and
  `isGreedy_of_forall_schreier_of_not_isUniformlyBounded` prove the conclusion of Theorem 5.2 for
  any approximating system `sys` whose tree-rank family $H_{\omega_1}(\mathrm{sys})$ is not
  uniformly bounded; `exists_approxSystem_question_of_conditionA` and
  `exists_approxSystem_question_of_ch` exhibit a single approximating system `sys` answering both
  parts of Question 1.4 uniformly for all bases under `ConditionA` (and under
  `Cardinal.ContinuumHypothesis`), via the transfinite extension construction of countable limit
  approximating sequences (`main.tex:399-400`).
- **Lemma 1.3(2) background citation**: Lemma 1.3(2) (`main.tex:239`) cites Beanland and Chu
  (*Canad. J. Math.* **76** (2024), Theorem 1.11). Both halves are proved under standard Lean
  axioms for every countable ordinal $\alpha < \omega_1$:
  - `exists_basis_schreierSucc_not_unconditional` (`BeanlandChuCounterexample.lean`) exhibits a
    normalized Markushevich basis of a Banach space that is $S_{\alpha+n}$-unconditional for all
    $n \in \mathbb{N}$ yet neither unconditional nor greedy.
  - `exists_basis_schreierSucc_not_greedy` (`BeanlandChuGreedyCounterexample.lean`) exhibits a
    normalized $1$-unconditional Markushevich basis of a Banach space that is
    $S_{\alpha+n}$-greedy for all $n \in \mathbb{N}$ yet not greedy.
- **Note**: Lemma 3.1 (`\label{unb_F}`, `main.tex:339-345`) requires `1`-indexed
  $n \ge 2$ (`0`-indexed `1 ≤ n`); see `## Formalization Notes`.
