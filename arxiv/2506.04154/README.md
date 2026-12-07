# Metric Functionals and Weak Convergence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Armando W. Gutiérrez and Olavi Nevanlinna, *Metric functionals and weak convergence* (`dWeakConvergence.tex`, `arXiv:2506.04154v1`).

## Formalization Notes

Formalization notes for Armando W. Gutiérrez and Olavi Nevanlinna, *Metric functionals and weak convergence* (`dWeakConvergence.tex`, `arXiv:2506.04154v1`).

### 1. Linear Metric Functionals on $\ell_1$ in the Proof of Proposition 3.12

- **Source location**: `dWeakConvergence.tex`, Section 3, proof of Proposition 3.12, lines 750–776 (Eq. (3.2)).
- **Source claim**: The proof states that for every nonempty subset $I \subseteq \mathbb{N}$ and every sign function $\varepsilon : I \to \{-1, 1\}$, the functional
  $$\mathbf{h}(x) = \sum_{k \in I} \varepsilon(k) x(k)$$
  is a metric functional on $\ell_1$.
- **Note**: Every metric functional $\mathbf{h}$ on $\ell_1$ (based at $0$) is the pointwise limit of internal functionals $\mathbf{h}_w(x) = \|x - w\|_1 - \|w\|_1$ and therefore satisfies $\max(\mathbf{h}(e_k), \mathbf{h}(-e_k)) = 1$ for every coordinate $k \in \mathbb{N}$ (`max_apply_single_neg_single_eq_one_of_mem_closure_lpOne` in `Papers/arxiv_2506_04154/SequenceExamples.lean`). Whenever $I \neq \mathbb{N}$, choosing $k_0 \notin I$ gives $\mathbf{h}(e_{k_0}) = \mathbf{h}(-e_{k_0}) = 0$, so $\mathbf{h}$ is not a metric functional on $\ell_1$.
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2506_04154.linear_subset_notMem_closure_range_metricInternalMap_lpOne` (`Papers/arxiv_2506_04154/SequenceExamples.lean`) proves that for every $I \neq \mathbb{N}$ and $\varepsilon : \mathbb{N} \to \mathbb{R}$, $x \mapsto \sum_{k \in I} \varepsilon(k) x(k)$ does not belong to the metric compactification of $\ell_1$.
  - Repair: Proposition 3.12 itself holds unconditionally (`Papers.arxiv_2506_04154.tendsto_of_dWeakTendsto_lpOne`). Filling the complementary coordinates outside the gliding-hump blocks with $\pm 1$ yields a full sign sequence $\varepsilon : \mathbb{N} \to \{-1, 1\}$ ($I = \mathbb{N}$), for which `Papers.arxiv_2506_04154.tsum_sign_mem_closure_range_metricInternalMap_lpOne` proves that $x \mapsto \sum_{k=0}^\infty \varepsilon(k) x(k)$ is a genuine metric functional on $\ell_1$.

### 2. Unbounded $d$-Weakly Convergent Sequences in $C([0, 1], \mathbb{R})$ (Theorem 1.4 and Conjecture 1.5)

- **Source location**: `dWeakConvergence.tex`, Section 1, Theorem 1.4 (lines 134–138) and Conjecture 1.5 (lines 140–142), and Section 4, proof of Theorem 1.4 (lines 962–975).
- **Source claim**: Theorem 1.4 states that if $X$ is $\ell_1$, $C([0, 1], \mathbb{R})$, or a normed linear space whose dual is strictly convex, then unbounded sequences in $X$ do not converge $d$-weakly. Conjecture 1.5 further conjectures that no normed linear space admits an unbounded $d$-weakly convergent sequence. In the proof for $C([0, 1], \mathbb{R})$, it is asserted that every unbounded sequence $(f_n)_{n \ge 1}$ in $C([0, 1], \mathbb{R})$ admits a single point $\tau \in [0, 1]$ and a subsequence $(n_i)_{i \ge 1}$ with $|f_{n_i}(\tau)| \to \infty$.
- **Note**: While the $\ell_1$ clause (`isBounded_of_dWeakTendsto_lpOne`) and the strictly-convex-dual clause (`isBounded_of_dWeakTendsto_of_strictConvexSpace_dual`) of Theorem 1.4 hold unconditionally, the $C([0, 1], \mathbb{R})$ clause and Conjecture 1.5 fail. A moving-spike sequence $(f_n)_{n \ge 1}$ in $C([0, 1], \mathbb{R})$ defined by continuous tent functions supported on $[1/(n + 2), 1/(n + 1)]$ with peak height $f_n(\tfrac{1}{2}(\tfrac{1}{n + 2} + \tfrac{1}{n + 1})) = n$ satisfies $\|f_n\|_\infty = n \to \infty$ (so $(f_n)$ is norm-unbounded), $f_n \ge 0$ everywhere, and $f_n(0) = 0$ for all $n$. For every metric functional $\mathbf{h}$ on $C([0, 1], \mathbb{R})$ based at $0$, one has $\mathbf{h}(f_n) \ge 0 = \mathbf{h}(0)$ for all $n$, so $f_n \xrightharpoonup{d} 0$.
- **Formalized counterexample**:
  - `Papers.arxiv_2506_04154.spikeSeq`, `norm_spikeSeq`, `not_isBounded_range_spikeSeq`, `dWeakTendsto_spikeSeq_zero`, and `exists_unbounded_dWeakTendsto_continuousMap_Icc` in `Papers/arxiv_2506_04154/MainTheorems.lean` construct this sequence in `C(Set.Icc (0 : ℝ) 1, ℝ)` and prove both `¬ Bornology.IsBounded (Set.range spikeSeq)` and `DWeakTendsto spikeSeq 0`.

## Source & Attribution

- **Title**: *Metric functionals and weak convergence*
- **Author(s)**: Armando W. Gutiérrez, Olavi Nevanlinna
- **Copyright**: Copyright © 2025 Armando W. Gutiérrez, Olavi Nevanlinna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.04154 (`arXiv:2506.04154v1`); DOI: https://doi.org/10.4171/zaa/1828; EMS Press Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, examples, and counterexamples in `Papers.arxiv_2506_04154` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, using the pointwise metric compactification, normed Busemann-ray, Walsh extreme-point, Rainwater weak-convergence, full-rotundity, conical-bicombing, and snowflake-metric foundations from `Mathlib`, `TauCeti`, and `PaperLib`.

Two statements in `arXiv:2506.04154v1` require qualification as documented in `## Formalization Notes`:
1. In the proof of Proposition 3.12, Eq. (3.2) claims that $\mathbf{h}(x) = \sum_{k \in I} \varepsilon(k) x(k)$ is a metric functional on $\ell_1$ for every nonempty $I \subseteq \mathbb{N}$; this holds only for $I = \mathbb{N}$ (proved in `tsum_sign_mem_closure_range_metricInternalMap_lpOne`) and fails for every $I \neq \mathbb{N}$ (`linear_subset_notMem_closure_range_metricInternalMap_lpOne`). Proposition 3.12 itself holds unconditionally (`tendsto_of_dWeakTendsto_lpOne`).
2. In Theorem 1.4, the clauses for $\ell_1$ (`isBounded_of_dWeakTendsto_lpOne`) and normed spaces with strictly convex dual (`isBounded_of_dWeakTendsto_of_strictConvexSpace_dual`) hold unconditionally, whereas the $C([0, 1], \mathbb{R})$ clause and Conjecture 1.5 are refuted by a moving-spike sequence `spikeSeq` in $C([0, 1], \mathbb{R})$ that is unbounded yet converges $d$-weakly to $0$ (`exists_unbounded_dWeakTendsto_continuousMap_Icc`).

## Module Map

- [`Papers/arxiv_2506_04154.lean`](Papers/arxiv_2506_04154/): root module exporting all submodules below.
- [`Papers/arxiv_2506_04154/Defs.lean`](Papers/arxiv_2506_04154/Defs.lean): $d$-weak convergence (`DWeakTendstoAt`, `DWeakTendsto`), limit sets (`dWeakLimits`), metric hulls (`metricHull`), $\Delta$-convergence (`DeltaTendsto`), and Takahashi $W$-convexity (`IsTakahashiConvex`, `IsWConvex`, `IsTakahashiConvexFun`, `IsTakahashiConvexSet`, `convexCombo`).
- [`Papers/arxiv_2506_04154/MetricFunctionals.lean`](Papers/arxiv_2506_04154/MetricFunctionals.lean): net characterization, $1$-Lipschitz regularity, distance maximization (Proposition 2.5), $W$-convexity of metric functionals (Proposition 2.8), conical bicombings, and the affine combination decomposition lemma (Lemma 4.1).
- [`Papers/arxiv_2506_04154/BusemannFunctionals.lean`](Papers/arxiv_2506_04154/BusemannFunctionals.lean): Busemann functionals $h^u$ in normed spaces (Definition 2.9, Propositions 2.11–2.12, Proposition 2.14, Theorem 2.15, Theorem 2.16) and an explicit $\ell_1(\mathbb{N}, \mathbb{R})$ witness.
- [`Papers/arxiv_2506_04154/SequenceExamples.lean`](Papers/arxiv_2506_04154/SequenceExamples.lean): sequence-space and snowflaked-line examples (Remarks 2.2–2.3, Section 2.3 examples), linear metric functionals on $\ell_1$, and Proposition 3.12 ($d$-weak convergence implies strong convergence in $\ell_1$).
- [`Papers/arxiv_2506_04154/DWeakConvergence.lean`](Papers/arxiv_2506_04154/DWeakConvergence.lean): basepoint invariance (Proposition 3.1, Remark 3.2), distance lower semicontinuity (Proposition 3.3), alternating sequences (Proposition 3.5), discrete metric spaces (Proposition 3.6), closed balls and metric hulls (Proposition 3.7, Remark 3.8, Example 3.9), strong and proper-space convergence (Propositions 3.10–3.11), uniformly convex spaces (Proposition 3.13, Remark 3.14), $\ell_1$ examples (Examples 3.17–3.18), and $\Delta$-convergence vs. $d$-weak convergence on $\ell_1$.
- [`Papers/arxiv_2506_04154/HilbertBallExamples.lean`](Papers/arxiv_2506_04154/HilbertBallExamples.lean): explicit characterization of metric functionals on $B_{\ell_2}$ and $\Lambda_d(\theta e_n)$ (Example 3.16).
- [`Papers/arxiv_2506_04154/MainTheorems.lean`](Papers/arxiv_2506_04154/MainTheorems.lean): Theorems 1.2, 1.3, 1.4, 1.6, and 1.7, Remark 3.4 (weakly convergent lower bound), the unbounded $\ell_1$ subspace example, the weak non-convergence of $e_n$ in $\ell_1$, and the $C([0, 1], \mathbb{R})$ counterexample to the $C[0, 1]$ clause of Theorem 1.4 and Conjecture 1.5.
