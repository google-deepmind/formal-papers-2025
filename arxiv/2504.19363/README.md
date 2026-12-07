# Sequence Reconstruction for Sticky Insertion/Deletion Channels

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Van Long Phuoc Pham, Yeow Meng Chee, Kui Cai, and Van Khu Vu, *Sequence Reconstruction for Sticky Insertion/Deletion Channels* (`arXiv:2504.19363v2`).

## Formalization Notes

The notes below record mathematical and algorithmic discrepancies identified while formalizing Van Long Phuoc Pham, Yeow Meng Chee, Kui Cai, and Van Khu Vu, *Sequence Reconstruction for Sticky Insertion/Deletion Channels* (`arXiv:2504.19363v2`), together with the corresponding compiling Lean 4 counterexamples and amended statements in `Papers/arxiv_2504_19363/`.

---

### 1. Lower Binomial Index in the Expanded Closed-Form Formula for $N_{t,s}(r)$

- **Source location**: `arXiv:2504.19363v2`, Section 4, unnumbered expanded display for $N_{t,s}(r)$ following Theorem 2.
- **Note**:
  - In `arXiv:2504.19363v2`, Equation (7) already uses the alternating sign $(-1)^i$, and the Section 4 expanded display following Theorem 2 already uses subtraction ($-$) before the second sum and $(-1)^i$ in both sums. However, the second sum in that unnumbered display still writes lower binomial index $r$ instead of $r - 1$:
    $$N_{t,s}(r) = 1 + \sum_{i=0}^{\min(t, s, r)} \binom{r+t-i}{r} \binom{r+s-i}{r} \binom{r}{i} (-1)^i - \sum_{i=0}^{\min(t, s, r-1)} \binom{r-1+t-i}{r} \binom{r-1+s-i}{r} \binom{r-1}{i} (-1)^i.$$
  - Combining Theorem 2 ($N_{t,s}(r) = \sum_{i=1}^t A_{t-i,s}(r-1) + \sum_{i=1}^s A_{t,s-i}(r-1) + 1$) with the recurrence $A_{t,s}(r) - A_{t,s}(r-1) = \sum_{i=1}^t A_{t-i,s}(r-1) + \sum_{i=1}^s A_{t,s-i}(r-1)$ requires subtracting $A_{t,s}(r-1)$ from $A_{t,s}(r)$, so the second sum must have lower binomial index $r - 1$ rather than $r$. At $(t, s, r) = (1, 1, 2)$, the v2 display evaluates to $1 + 7 - 1 = 7$, whereas $N_{1,1}(2) = A_{0,1}(1) + A_{1,0}(1) + 1 = 5$.
- **Lean counterexamples**:
  - `Papers.arxiv_2504_19363.erratum1_v2_expandedN_counterexample` (`Papers/arxiv_2504_19363/Errata.lean`): proves `paperV2ExpandedNFormula 1 1 2 = 7`, whereas `(ballMaxRec 0 1 1 + ballMaxRec 1 0 1 + 1 : ℤ) = 5` and `minOutputsClosedForm 1 1 2 = 5`.
- **Amended statements**:
  - `Papers.arxiv_2504_19363.ballMaxRec_eq_closedForm` (`Papers/arxiv_2504_19363/MaxBallSize.lean`):
    $$(A_{t,s}(r) : \mathbb{Z}) = \sum_{i=0}^{\min(t, s, r)} \binom{r+t-i}{r} \binom{r+s-i}{r} \binom{r}{i} (-1)^i.$$
  - `Papers.arxiv_2504_19363.minOutputsFormula_eq_closedForm` (`Papers/arxiv_2504_19363/MinOutputs.lean`): for all $r \ge 1$ and $t, s \in \mathbb{N}$ (with $A_{t,s}(0) = 1$),
    $$(N_{t,s}(r) : \mathbb{Z}) = \sum_{i=0}^{\min(t, s, r)} \binom{r+t-i}{r} \binom{r+s-i}{r} \binom{r}{i} (-1)^i - \sum_{i=0}^{\min(t, s, r-1)} \binom{r-1+t-i}{r-1} \binom{r-1+s-i}{r-1} \binom{r-1}{i} (-1)^i + 1.$$

---

### 2. Omission of Distinct-Center Constraint in the Max-Intersection Definition of $N_{t,s}(r)$

- **Source location**: `arXiv:2504.19363v2`, Section 2 (unnumbered displays defining $N_{t,s}(r) = \max_{\mathbf{x}_1, \mathbf{x}_2 \in J_r^*} |\mathcal{B}_{t,s}(\mathbf{x}_1, \mathbf{x}_2)|$ and $N_{t,s}(r) = \max_{\mathbf{u}_1, \mathbf{u}_2 \in \mathbb{Z}_+^r} |\mathcal{A}_{t,s}(\mathbf{u}_1, \mathbf{u}_2)|$) and Section 4 (introductory display $N_{t,s}(r) = \max_{\mathbf{u}, \mathbf{v} \in \mathbb{Z}_+^r} |\mathcal{A}_{t,s}(\mathbf{u}, \mathbf{v})| + 1$).
- **Note**:
  - Neither display restricts the maximum to *distinct* pairs $\mathbf{x}_1 \neq \mathbf{x}_2$ (respectively $\mathbf{u}_1 \neq \mathbf{u}_2$), and Section 2 also omits the $+1$ offset used in Section 4 and Theorem 2. Without $\mathbf{x}_1 \neq \mathbf{x}_2$, taking $\mathbf{x}_1 = \mathbf{x}_2$ yields $\max_{\mathbf{x}_1, \mathbf{x}_2 \in J_r^*} |\mathcal{B}_{t,s}(\mathbf{x}_1, \mathbf{x}_2)| = \max_{\mathbf{x} \in J_r^*} |\mathcal{B}_{t,s}(\mathbf{x})| = A_{t,s}(r)$, which exceeds the maximum intersection of two distinct balls by $A_{t,s}(r-1) \ge 1$. For instance, at $(t, s, r) = (1, 1, 2)$ over $\{0, 1\}$, the unrestricted maximum is $A_{1,1}(2) = 7$ (attained at $\mathbf{x}_1 = \mathbf{x}_2 = 0011$), whereas every pair of distinct $2$-run binary words has $|\mathcal{B}_{1,1}(\mathbf{x}_1, \mathbf{x}_2)| \le 4$ and $N_{1,1}(2) = 5$.
- **Lean counterexamples**:
  - `Papers.arxiv_2504_19363.erratum2_unrestricted_max_counterexample` (`Papers/arxiv_2504_19363/Errata.lean`): proves `unrestrictedMaxWordInter Bool 1 1 2 = 7` while `∀ x₁ x₂ : List.WordsWithRuns Bool 2, x₁ ≠ x₂ → #(stickyBallInter 1 1 x₁.1 x₂.1) ≤ 4` (so `unrestrictedMaxWordInter Bool 1 1 2 + 1 = 8 ≠ 5`).
  - `Papers.arxiv_2504_19363.erratum_distinct_pair_witness` (`Papers/arxiv_2504_19363/MinOutputs.lean`): exhibits the corresponding run-tuple discrepancy at $(t, s, r) = (1, 1, 1)$ ($3$ vs $2$).
- **Amended statements**:
  - `Papers.arxiv_2504_19363.theorem1_minOutputsTuple_eq`, `Papers.arxiv_2504_19363.theorem1_minOutputsWord_eq_of_one`, `Papers.arxiv_2504_19363.theorem1_minOutputsWord_eq_of_two_le`, and `Papers.arxiv_2504_19363.isLeast_unique_reconstruction_outputs` (`Papers/arxiv_2504_19363/MinOutputs.lean`), defining $N_{t,s}(r)$ as $\max_{\mathbf{x}_1 \neq \mathbf{x}_2 \in J_r^*} |\mathcal{B}_{t,s}(\mathbf{x}_1, \mathbf{x}_2)| + 1$ and proving it equals the least output count guaranteeing unique reconstruction.

---

### 3. Pseudocode Discrepancies in Section 5 Algorithms 1, 2, and 4

- **Source location**: `arXiv:2504.19363v2`, Section 5, Algorithm 1 (`CheckValid`), Algorithm 2 (`Reconstruction`), and Algorithm 4 (`Optimized FindSatisfiedValue`).
- **Note**:
  1. **Algorithm 1 (`CheckValid`)**: The pseudocode scans each received word $\mathbf{y}_i$ using a single fixed length bound $n$ (whereas sticky insertions and deletions change word lengths) and returns `SUCCESS` at the end of the inner loop without checking `check_pos = pos`. Consequently, any $\mathbf{y}_i$ whose run skeleton is a *proper prefix* of $\mathbf{y}_1$'s run skeleton is accepted as valid. For example, on $\mathbf{y}_1 = [0, 1, 0]$ (`pos = 3`) and $\mathbf{y}_2 = [0, 0, 1]$ (`check_pos = 2`), Algorithm 1 returns `SUCCESS` despite $\mathrm{r}(\mathbf{y}_1) = 3 \neq 2 = \mathrm{r}(\mathbf{y}_2)$.
  2. **Algorithm 2 (`Reconstruction`)**: Line 1 invokes `CheckValid` without propagating a `FAILURE` result (`if CheckValid(...) = FAILURE then return FAILURE`).
  3. **Algorithm 4 (`Optimized FindSatisfiedValue`)**:
     - The loop initializes $u_j \gets a_j + s$ and $k \gets a_j + s - 1$, and returns $u_j$ immediately upon reaching `if k = a_j` *before* checking whether $c_{j, a_j} > A_{t, s - u_j + a_j}(r - 1)$. For $(t, s, r) = (2, 2, 3)$ ($N_{2,2}(3) = 37$) and transmitted binary sequence $\mathbf{x}_0 = 0^2 1^{10} 0^{10}$ (run lengths $(2, 10, 10)$), there is a valid set of $37$ distinct outputs in $\mathcal{B}_{2,2}(\mathbf{x}_0)$ whose first-run lengths take values $1, 2, 3, 4$ with frequencies $(c_{1,1}, c_{1,2}, c_{1,3}, c_{1,4}) = (11, 12, 12, 2)$ ($a_1 = 1, b_1 = 4$). Starting at $(u_1, k) = (3, 2)$, Algorithm 4 checks $c_{1,2} = 12 \le A_{2,1}(2) = 12$, decrements $k$ to $1 = a_1$, and immediately returns $u_1 = 3$ (which violates $c_{1,1} = 11 \le A_{2,0}(2) = 6$) instead of the true value $u_1 = 2$.
     - When $s = 0$ and $a_j \ge 1$, the initial state $(u_j, k) = (a_j, a_j - 1)$ satisfies $k < a_j$, so `k = a_j` is never reached and $k$ decrements indefinitely.
     - On general inputs not guaranteed to arise from a valid channel transmission, Algorithm 4 does not verify $b_j - t \le u_j$ or the second reconstruction condition on $(u_j, b_j]$ before returning $u_j$.
- **Lean counterexamples**:
  - `Papers.arxiv_2504_19363.erratum3_algo1_counterexample` (`Papers/arxiv_2504_19363/Errata.lean`): proves `paperAlgo1CheckValid [[false, true, false], [false, false, true]] = true` while `[false, true, false].collapse ≠ [false, false, true].collapse` and `checkValid [[false, true, false], [false, false, true]] = false`.
  - `Papers.arxiv_2504_19363.erratum3_algo5_counterexample` (`Papers/arxiv_2504_19363/Errata.lean`): constructs the explicit $37$-word set `algo5CounterexampleSet` inside `stickyBall 2 2 x₀` and proves `paperAlgo5OptimizedFind 20 2 2 3 1 4 freq37 = some 3`, whereas `optimizedFindSatisfiedValue 2 2 3 1 4 freq37 = some 2` and `reconstructOptimized 2 2 Y.toList = some x₀`.
  - `Papers.arxiv_2504_19363.erratum3_algo5_zero_s_counterexample` (`Papers/arxiv_2504_19363/Errata.lean`): proves `∀ fuel : ℕ, paperAlgo5OptimizedFind fuel 1 0 2 1 2 freq = none` while `optimizedFindSatisfiedValue 1 0 2 1 2 freq = some 1`.
- **Amended algorithms and theorems**:
  - `Papers.arxiv_2504_19363.checkValid` and `Papers.arxiv_2504_19363.checkValid_eq_true_iff` (`Papers/arxiv_2504_19363/Algorithms.lean`): scans each word over its own length and verifies both skeleton symbol equality and final run-count equality.
  - `Papers.arxiv_2504_19363.optimizedFindSatisfiedValue`, `Papers.arxiv_2504_19363.optimizedFindSatisfiedValue_eq_naive_of_unique` (`Papers/arxiv_2504_19363/Algorithms.lean`), and `Papers.arxiv_2504_19363.reconstruct_channel_outputs_eq_some` (`Papers/arxiv_2504_19363/MinOutputs.lean`): propagates `checkValid`, terminates the first-condition scan only once $k < a_j$ (after testing $k = a_j$), verifies $b_j - t \le u_j$ and Condition (2) on $(u_j, b_j]$, terminates in at most $2(s + t) + 2$ steps for all $s, t \ge 0$, and recovers the exact transmitted sequence on every $M \ge N_{t,s}(r)$ distinct channel outputs.

---

### Minor Proof-Text Typos (No Statement Impact)

- **Subsection 4.1**: The text specifies $w_1 = s + i + 1, w_2 = s + 2, w_3 = s + k$, and writes "$w_j = s + 2$ for all $j > 1$" in place of "$w_j = s + 1$ for all $j > 3$" (matching $\mathbf{u}_0$ and $\mathbf{v}_0$ for $j > 3$), and states the construction for $r \ge 3$ whereas the two-run pair $(s + 2, s + 1)$ and $(s + 1, s + 2)$ works identically for $r = 2$ (and $(s + 1)$ vs $(s + 2)$ for $r = 1$).

## Source & Attribution

- **Title**: *Sequence Reconstruction for Sticky Insertion/Deletion Channels*
- **Author(s)**: Van Long Phuoc Pham, Yeow Meng Chee, Kui Cai, Van Khu Vu
- **Copyright**: Copyright © 2026 Van Long Phuoc Pham, Yeow Meng Chee, Kui Cai, Van Khu Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19363 (`arXiv:2504.19363v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `arXiv:2504.19363v2` (Sections 2–5 and Section 5 Algorithms 1–4) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axiomatic assumptions. Formula and pseudocode discrepancies in `arXiv:2504.19363v2` are documented with compiling Lean counterexamples and proved repairs in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2504_19363/Errata.lean).

## Module Overview

- **[`Papers/arxiv-2504.19363.lean`](Papers/arxiv_2504_19363/)**: Top-level umbrella re-exporting all formalization modules for `arXiv:2504.19363v2`.
- **[`MaxBallSize.lean`](Papers/arxiv_2504_19363/MaxBallSize.lean)** (Sections 2–3):
  - Sticky insertion-deletion error balls $\mathcal{B}_{t,s}(\mathbf{x})$ (`stickyBall`), two-ball intersections $\mathcal{B}_{t,s}(\mathbf{x}_1, \mathbf{x}_2)$ (`stickyBallInter`) and $\mathcal{A}_{t,s}(\mathbf{u}_1, \mathbf{u}_2)$ (`asymBallInter`), and the recursive maximum ball size $A_{t,s}(r)$ (`ballMaxRec`) with its integer-budget extension (`ballMaxRecInt`).
  - Shift monotonicity $|\mathcal{A}_{t,s}(\mathbf{u})| \le |\mathcal{A}_{t,s}(\mathbf{u} + s)|$ (`lemma1_card_asymBall_le_shift`), interior exactness $|\mathcal{A}_{t,s}(\mathbf{u})| = A_{t,s}(r)$ for $u_i \ge s + 1$ (`lemma2_card_asymBall_eq_of_ge`), and exact supremum characterizations (`max_card_asymBall_eq`, `max_card_stickyBall_eq`).
  - Bivariate ordinary generating function $f_r(x, y) \in \mathbb{Z}\llbracket y\rrbracket\llbracket x\rrbracket$ (`ballMaxGenFun`), functional equation $(1 - y)(1 - x)f_{r+1}(x, y) = (1 - xy)f_r(x, y)$ (`ballMaxGenFun_recurrence`), closed-form product identity `(1 - y)^(r+1) * (1 - x)^(r+1) * f_r(x, y) = (1 - xy)^r` (`ballMaxGenFun_closed_form`), and the alternating binomial closed form (`ballMaxRec_eq_closedForm`).
- **[`Algorithms.lean`](Papers/arxiv_2504_19363/Algorithms.lean)** (Section 5, Algorithms 1–4):
  - Monotonicity slicing claims for the two coordinate reconstruction conditions (`claim1_not_cond1_of_gt`, `claim2_not_cond2_of_lt`).
  - Repaired run-formation validation (`checkValid`, `checkValid_eq_true_iff`), coordinate run-length frequency histogram (`findFrequency`, `freqLookup_eq_count`, `sum_findFrequency`), naive linear search (`naiveFindSatisfiedValue`, $O((s+t)^2)$ candidate bound `naiveCandidateCount_le`), repaired two-pointer search (`optimizedFindSatisfiedValue`, $O(s+t)$ step bound `optimizedSearchFuel_le`, equivalence `optimizedFindSatisfiedValue_eq_naive_of_unique`), and generic sequence reconstruction (`reconstructNaive`, `reconstructOptimized`, `reconstructWith_eq_some`).
- **[`MinOutputs.lean`](Papers/arxiv_2504_19363/MinOutputs.lean)** (Section 4 & End-to-End Reconstruction):
  - Exact minimum distinct output count $N_{t,s}(r) = \sum_{i=1}^t A_{t-i,s}(r-1) + \sum_{i=1}^s A_{t,s-i}(r-1) + 1$ (`minOutputsFormula`), repaired closed-form expansion (`minOutputsFormula_eq_closedForm`), and the $s = 0$ specialization $N_{t,0}(r) = \binom{t+r-1}{r} + 1$ (`minOutputsFormula_zero_right`).
  - Explicit lower-bound pairs achieving $|\mathcal{A}_{t,s}(\mathbf{u}_0, \mathbf{v}_0)| \ge N_{t,s}(r) - 1$ (`lower_bound_card_asymBallInter`, `lower_bound_card_stickyBallInter`).
  - Necessary coordinate frequency conditions (`lemma3_reconstruction_conditions`), uniqueness of any integer satisfying the three conditions (`lemma4_reconstruction_uniqueness`), exact maximum distinct-pair intersection and operational threshold characterizations (`theorem1_minOutputsTuple_eq`, `theorem1_minOutputsWord_eq_of_one`, `theorem1_minOutputsWord_eq_of_two_le`, `isLeast_unique_reconstruction_outputs`), and end-to-end channel recovery (`reconstruct_channel_outputs_eq_some`).
- **[`Errata.lean`](Papers/arxiv_2504_19363/Errata.lean)**:
  - Compiling Lean counterexamples on word and run-length carriers for the Section 4 expanded closed-form binomial-index discrepancy (`erratum1_v2_expandedN_counterexample`, plus historical v1 witnesses `erratum1_eq7_counterexample`, `erratum1_expandedN_counterexample`), the unrestricted two-ball intersection supremum (`erratum2_unrestricted_max_counterexample`), and Section 5 Algorithms 1 and 4 (`erratum3_algo1_counterexample`, `erratum3_algo5_counterexample`, `erratum3_algo5_zero_s_counterexample`), together with the intended-domain $7$-word binary reconstruction witness (`intended_domain_nonvacuity_witness_bool`).
