# Fast Stochastic Greedy Algorithm for $k$-Submodular Cover Problem (`arXiv:2511.00869v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Fast Stochastic Greedy Algorithm for $k$-Submodular Cover Problem*
- **Author(s)**: Hue T. Nguyen, Tan D. Tran, Nguyen Long Giang, Canh V. Pham
- **Copyright**: Copyright © 2025 Hue T. Nguyen, Tan D. Tran, Nguyen Long Giang, Canh V. Pham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00869v1 (`arXiv:2511.00869v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the definitions, structural $k$-submodular properties, algorithms, lemmas, and formal refutations of key statements from *Fast Stochastic Greedy Algorithm for $k$-Submodular Cover Problem* by Hue T. Nguyen, Tan D. Tran, Nguyen Long Giang, and Canh V. Pham (`arXiv:2511.00869v1`), verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All well-posed definitions and sound mathematical results of `arXiv:2511.00869v1` are proved in full:
- $k$-sets $(k+1)^V$, support sets, partial order $\sqsubseteq$, meet $\sqcap$, Ward–Živný join $\sqcup$, $k$-submodularity, monotonicity, orthant submodularity, pairwise monotonicity, and the $k = 1$ equivalence with `Cslib.Algorithms.Lean.Submodular.IsSubmodular` (`Defs.lean`);
- the Ward–Živný implications ($k$-submodularity implies orthant submodularity and pairwise monotonicity), telescoping marginal-gain bounds, preservation under upper truncation $\min\{f(\cdot), c\}$, and monotonicity and $k$-submodularity of the Section 4 extended $k$-type Product Revenue objective (`KSubmodular.lean`);
- Algorithm 1 (`SGOpt`), Algorithm 2 (`FastSG`) selection rule, and full-ground-set deterministic greedy built on `Cslib.Probability.PMF.uniformOfFinset` (`Algorithms.lean`);
- a sharp repaired form of **Lemma 1** (`main.tex:348–366`) together with concrete counterexamples to its unrestricted wording, **Lemma 2** (`main.tex:367–393`) proved in full generality, and the deterministic greedy approximation bound $(1 - e^{-2t/\mathsf{opt}}) T/2$ (`Lemmas.lean`);
- a non-degenerate standing-hypothesis non-vacuity witness (`Papers.arxiv_2511_00869.standing_hypotheses_nonvacuous`) and formal refutations of **Theorem 1** (`main.tex:395–437`) and **Theorem 2** (`main.tex:459–489`) under all standing and local hypotheses of the preprint (`Refutations.lean`).

The empirical runtime plots and experiments on real-world graph datasets in Section 4 (`main.tex:490–514`) are outside the scope of formal proof, while the mathematical claim that the Section 4 extended Product Revenue objective is monotone and $k$-submodular (`main.tex:496–498`) is formalized and proved (`isMonotoneK_revenueFn`, `isKSubmodular_revenueFn`).

## Formalization Notes

During formalization of `arXiv:2511.00869v1`, several statement discrepancies and notational slips in the compiled LaTeX source (`main.tex`) were identified and addressed:

1. **Lemma 1 (`main.tex:348–366`) — clarified hypotheses and counterexamples**:
   - The stated bound $\Pr[O^j \cap X^j = \emptyset] \le \delta / n$ (where $O^j$ is a typographical slip for $R^j$, cf. `main.tex:360`) holds cleanly for iterations $1 \le j \le v \le n$ with $|\mathrm{supp}(\mathbf{x})| = v$ and $|\mathrm{supp}(\mathbf{s}^{j-1})| = j - 1$ when $R^j$ is sampled uniformly without replacement of size $\Upsilon_j = \min\{n - j + 1, \lceil \frac{n-j+1}{v-j+1}\ln(n/\delta) \rceil\}$ from $V \setminus \mathrm{supp}(\mathbf{s}^{j-1})$ (`Papers.arxiv_2511_00869.lemma1_prob_miss_le`).
   - Two edge conditions in the literal statement require this refinement: (i) for iterations $j > v$ (which occur inside Algorithm 1 whenever $\delta < e^{-2}$, e.g. $\delta = 0.1$), the denominator $v - j + 1$ becomes nonpositive and $X^j$ may be empty, yielding $\Pr[R^j \cap X^j = \emptyset] = 1 > \delta / n$ (`Papers.arxiv_2511_00869.lemma1_counterexample_past_v`); (ii) if the selections are instead independent with replacement as written at `main.tex:358–361` and capped at $n$, then $n = 2, v = 1, j = 1, \delta = 3/20$ gives $(1 - 1/2)^2 = 1/4 > 3/40 = \delta / n$ (`Papers.arxiv_2511_00869.lemma1_counterexample_with_replacement_cap`).

2. **Lemma 2 (`main.tex:367–393`) — slight generalization and notation clarification**:
   - Line 339 writes $\mathbf{s}^0 = \mathbf{x}$, whereas Algorithm 1 (`main.tex:318`) initializes $\mathbf{s}^0 = \mathbf{0}$ and `main.tex:390` uses $f(\mathbf{s}^0) = 0$.
   - Under $\mathbf{s}^0 = \mathbf{0}$, compiled Equations (9)–(11) (`\label{ine:1}`–`\label{ine:13}`, formalized as `lemma2_ineq5`, `lemma2_ineq6`, `lemma2_ineq7`) and the telescoping conclusion $f(\mathbf{x}) - f(\mathbf{x}^j) \le f(\mathbf{s}^j)$ hold for every greedy trajectory without requiring $R^j \cap X^j \neq \emptyset$ (`Papers.arxiv_2511_00869.lemma2_ksubmodular_bound`, with `lemma2_of_nonempty_inter` matching the stated assumption).

3. **Theorem 1 (`main.tex:395–437`) — statement discrepancies and deterministic benchmark**:
   - All standing assumptions of Sections 1–2 (`KSCInstance`) are jointly inhabited on a non-degenerate, strictly non-modular instance (`Papers.arxiv_2511_00869.standing_hypotheses_nonvacuous`).
   - The proof's key step, compiled Equation (24) (`\label{ine-1}`, `main.tex:421`, within compiled Equations (21)–(29)), bounds $\sum_{e \in X^j} \Delta_{(e, \mathbf{o}(e))} f(\mathbf{s}^j)$ by $\mathsf{opt} \cdot (f(\mathbf{s}^{j+1}) - f(\mathbf{s}^j))$ assuming only $R^j \cap X^j \neq \emptyset$. Unlike the full-ground-set deterministic greedy algorithm (where compiled Equations (21)–(29) hold and yield $f(\mathbf{s}^t) \ge (1 - e^{-2t/\mathsf{opt}}) T/2$, proved in `Papers.arxiv_2511_00869.detGreedy_approx`), hitting a low-gain element of $X^j$ does not bound the remaining marginal gains (`Papers.arxiv_2511_00869.theorem1_refutation_step_eq14`).
   - Consequently, the claimed high-probability approximation bound of Theorem 1 fails on concrete instances satisfying all standing and local hypotheses (`Papers.arxiv_2511_00869.theorem1_refutation_approx`, `Papers.arxiv_2511_00869.theorem1_refutation_approx_truncated`, `Papers.arxiv_2511_00869.theorem1_refutation_small_exact`), the claimed support-size equality $|\mathrm{supp}(\mathbf{s})| = (1 + \ln(1/\delta)) v$ can exceed $|V|$ (`Papers.arxiv_2511_00869.theorem1_refutation_support_size`), and for all $\delta < e^{-2}$ the iteration count $\lceil \frac{v}{2}\ln(1/\delta) \rceil$ exceeds $v$ so the sample-size denominator $v - j + 1$ vanishes (`Papers.arxiv_2511_00869.theorem1_refutation_sample_size_breakdown`, `Papers.arxiv_2511_00869.theorem1_sample_size_breakdown_at_tenth`).

4. **Theorem 2 (`main.tex:459–489`) — statement discrepancies**:
   - Because Theorem 2 states a bicriteria ratio of $((1+\epsilon)\ln(1/\delta), (1-\delta)/2)$ for all $\epsilon, \delta \in (0, 1)$, whenever $(1+\epsilon)\ln(1/\delta) < 1$ (e.g. $\epsilon = 1/4, \delta = 1/2$, since $\frac{5}{4}\ln 2 < 1$) no $k$-set can simultaneously have support size $< 1$ and positive value when $\mathsf{opt} = 1$ (`Papers.arxiv_2511_00869.theorem2_refutation_bicriteria_impossible`).
   - In addition, Algorithm 2 Line 4 (`main.tex:451`) takes $\arg\max \{ f(\mathbf{s}_v) : |\mathrm{supp}(\mathbf{s}_v)| \le v \ln(1/\epsilon), v \in O \}$, which maximizes $f(\mathbf{s}_v)$ over all guesses $v \in O$ rather than minimizing support size among candidates meeting the utility threshold (noted inconsistently in the prose at `main.tex:457`); `Papers.arxiv_2511_00869.theorem2_refutation_argmax_rule` shows (for $\epsilon = 1/4, \delta = 1/5$) this forces an oversized output violating both Theorem 2's and Table 1's size bounds.
   - No further downstream theorems appear in `arXiv:2511.00869v1` beyond Theorem 1 and Theorem 2.

5. **Minor typographical clarifications**:
   - In Definition 1 (`main.tex:149`), $T \le \max_{\mathbf{x} \in (k+1)^V} \mathrm{supp}(\mathbf{x})$ is formalized as the intended feasibility condition $T \le \max_{\mathbf{x} \in (k+1)^V} f(\mathbf{x})$ (`KSCInstance.feasible`).

## Module Summary

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2511_00869.Defs` | `KSet`, `suppAt`, `supp`, `size`, `kInf`, `kSup`, `addElem`, `overwrite`, `IsKSubmodular`, `IsMonotoneK`, `IsOrthantSubmodular`, `IsPairwiseMonotone`, $k = 1$ bridge to `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `KSCInstance`, `optSize`, `IsBicriteriaApprox` |
| `Papers.arxiv_2511_00869.KSubmodular` | Ward–Živný implications (`isOrthantSubmodular`, `isPairwiseMonotone`), telescoping bound (`overwrite_sub_le_sum_marginalGain`), truncation preservation (`min_const`), `modularSupportFn`, Section 4 `revenueFn` monotonicity and $k$-submodularity |
| `Papers.arxiv_2511_00869.Algorithms` | `truncatedObj`, `uniformSubsetPMF` (on `Cslib.Probability.PMF.uniformOfFinset`), `sgOptSampleSize`, `sgOptIters`, `IsValidGreedyRule`, `canonicalGreedyRule`, `sgOptPMF`, trajectory maps `xSeq`/`xHalf`/`remainingOpt`, `detGreedy`, `IsFastSGArgmaxChoice` |
| `Papers.arxiv_2511_00869.Lemmas` | `lemma1_prob_miss_le`, `lemma1_counterexample_past_v`, `lemma1_counterexample_with_replacement_cap`, `lemma2_ineq5`, `lemma2_ineq6`, `lemma2_ineq7`, `lemma2_ksubmodular_bound`, `lemma2_of_nonempty_inter`, `detGreedy_approx` |
| `Papers.arxiv_2511_00869.Refutations` | `standing_hypotheses_nonvacuous`, `prob_targetHits_ge_le_chernoff`, `theorem1_refutation_approx`, `theorem1_refutation_approx_truncated`, `theorem1_refutation_small_exact`, `theorem1_refutation_support_size`, `theorem1_refutation_step_eq14`, `theorem1_refutation_sample_size_breakdown`, `theorem2_refutation_bicriteria_impossible`, `theorem2_refutation_argmax_rule` |
