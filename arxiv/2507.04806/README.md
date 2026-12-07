# On the Maximum Size of Codes Under the Damerau–Levenshtein Metric (`arXiv:2507.04806v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records verified statement discrepancies encountered while formalizing Zuo Ye and Gennian Ge, *On the Maximum Size of Codes Under the Damerau-Levenshtein Metric* (`arXiv:2507.04806v1`, staged in `main.tex`).

---

## Source & Attribution

- **Title**: *On the Maximum Size of Codes Under the Damerau-Levenshtein Metric*
- **Author(s)**: Zuo Ye, Gennian Ge
- **Copyright**: Copyright © 2025 Zuo Ye, Gennian Ge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04806 (`arXiv:2507.04806v1`; staged in `main.tex`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Umbrella module**: [`Papers/arxiv-2507.04806.lean`](Papers/arxiv_2507_04806/)

## Scope and Foundations

This directory formalizes every definition, claim, lemma, proposition, theorem, corollary, and worked example of `arXiv:2507.04806v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Canonical carriers**: Sequences over a $q$-ary alphabet $\Sigma_q$ are represented as `List (Fin q)` (or `List α` with `[DecidableEq α]` for alphabet-independent combinatorial results), finite codes and error balls as `Finset (List (Fin q))` / `Finset (List α)`, and cardinalities and asymptotic bounds in `ℕ`, `ℤ`, and `ℝ` using Mathlib's `Finset`, `List`, `Nat.choose`, `Real.log`, `Real.rpow`, and `Filter.Tendsto`.
- **Statement discrepancies and adjusted formulations**: Several statements in `arXiv:2507.04806v1` require minor corrections over non-binary alphabets, intermediate floor or binomial-to-real chains, run-bound hypotheses, parameter definitions, or non-divisible block lengths (`Lemma II.1(ii)`, `Lemma III.4(iii)` / `Theorem III.2`, the intermediate inequality in `Theorem III.3`, the binomial bound of `Theorem III.4`, `Theorem IV.1` / `Theorem IV.3`, the $b \nmid n$ proof reduction in `Theorem V.1`, and the intermediate chain in `Lemma VII.1`). For each discrepancy, we commit a compiling Lean counterexample on genuine sequence carriers and prove the sharp amended theorem (while the real lower bounds of `Theorem III.3`, `Theorem III.4`, and `Lemma VII.1` and `Theorem IV.2` hold verbatim as written); full details are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Source Labels | Module | Main Formalized Results |
|:--- |:--- |:--- |:--- |
| **Section II** (Preliminaries & commutation of deletions and transpositions) | Example II.1, Lemma II.1 (`lem_order`) | [`Preliminaries.lean`](Papers/arxiv_2507_04806/Preliminaries.lean) | `wordsOfLength`, `delBall`, `transpose0`, `transpose1`, `transSphere`, `transBall`, `simulTranspose`, `simulTransSphere`, `example_simulTransSphere`, `delTransBall`, `delTransBall_eq_transBallSet_delBall`, `delBallSet_transBall_subset_transBallSet_delBall`, `transBallSet_delBall_eq_delBallSet_transBall_fin_two`, `lem_order_counterexample_012`, `lem_order_ii_counterexample_const`, `exists_delBallSet_transBall_ssubset` |
| **Section II & II.A** (Codes, redundancy & hypergraph matching framework) | Definition II.1, Eqs. (1)–(3) (`eq_framework`, `eq_spherepacking1`, `eq_spherepacking2`), Lemmas III.1, III.3, IV.1 (`lem_Hammingdistance`, `lem_transpositionballsize`, `lem_runchange`) | [`FrameworkAndRuns.lean`](Papers/arxiv_2507_04806/FrameworkAndRuns.lean) | `IsDelTransCode`, `codeRedundancy`, `IsHypergraphMatching`, `hypergraphMatchingNumber`, `hypergraphMatchingNumber_eq_max_indicator`, `IsChannelCode`, `isHypergraphMatching_image_of_isChannelCode`, `card_code_le_hypergraphMatchingNumber`, `card_code_le_sSup_indicator`, `eq_spherepacking1`, `sSup_indicator_eq_hypergraphMatchingNumber`, `card_code_le_sum_weights`, `card_code_le_sInf_weights`, `wordHammingDist`, `runs`, `runCount`, `delRun`, `wordHammingDist_delRun_eq_sub`, `card_transBall_one_eq_runCount`, `runCount_le_add_two_mul_of_mem_delTransBall` |
| **Subsection III.A** (Intersection of two single-transposition balls) | Claims III.1–III.5 (`clm_inclusion`, `clm_matching`, `clm_in`, `clm_notin`, `clm_intersection2`), Theorem III.1 (`thm_intersection`, Eqs. (4)–(6)) | [`TranspositionIntersection.lean`](Papers/arxiv_2507_04806/TranspositionIntersection.lean) | `mem_transSphere1_symm`, `ne_of_transpose0_eq_transpose0`, `transBall_one_inter_eq_pair_of_mem`, `transBall_one_inter_eq_transSphere1_inter_of_notMem`, `transSphere1_inter_of_two_matches`, `card_transBall_one_inter_le_two`, `card_transBall_one_inter_eq_two_iff`, `card_transBall_one_inter_eq_one_iff`, `wordHammingDist_mem_of_transBall_one_inter_nonempty`, `wordHammingDist_mem_of_transBall_one_inter_nonempty_fin_two` |
| **Subsection III.B** (Inclusion-exclusion truncation, run classes & exact size of $\mathcal{B}_{1,1}(\mathbf{x})$) | Eq. (7) (`eq_exformula`), Lemmas III.2, III.4, III.5 (`lem_fourseq`, `lem_twoseq`, `lem_threeseq`), Definitions III.1–III.2 (`dfn_setofruns`, Eq. (8)), Corollary III.1 (`cor_oneseq`), Theorem III.2 (`thm_DTballsize`, Eq. (9)), Eqs. (10)–(12), Example III.1 | [`SingleDelSingleTransCounts.lean`](Papers/arxiv_2507_04806/SingleDelSingleTransCounts.lean), [`SingleDelSingleTransBall.lean`](Papers/arxiv_2507_04806/SingleDelSingleTransBall.lean) | `card_delTransBall_one_one_eq_sum_Icc`, `inter_four_transBall_delRun_eq_empty`, `rGeTwo`, `rOnePrime`, `rOneDoublePrime`, `rOneSide`, `rOnePair`, `rTwoIn`, `rThreeIn`, `rThreeIn_eq_zero_fin_two`, `sum_card_transBall_one_delRun`, `delRun_eq_pair_swap_iff`, `delRun_eq_double_pair_swap_iff`, `delRun_eq_triple_rot_iff`, `sum_card_transBall_one_delRun_inter`, `inter_three_transBall_delRun_nonempty_iff`, `card_inter_three_transBall_delRun_eq_one`, `sum_card_inter_three_transBall_delRun`, `card_delTransBall_one_one_eq_int`, `card_delTransBall_one_one_ge_of_rOnePrime_eq_zero`, `card_delTransBall_one_one_ge_of_rOnePrime_eq_zero_fin_two`, `card_delTransBall_one_one_ge_of_rOnePrime_eq_one`, `card_delTransBall_one_one_ge_of_two_le_rOnePrime`, `card_delTransBall_one_one_ge_of_three_le_runCount`, `example_delTransBall_one_one`, `thm_DTballsize_counterexample_0120` |
| **Subsections III.C & III.D** (Bounds on $|\mathcal{B}_{1,t}(\mathbf{x})|$ and $|\mathcal{B}_{s,t}(\mathbf{x})|$) | Lemmas III.6–III.8 (`lem_transdistinct`, `lem_lowerboundttransposition`, Eq. (13), `lem_lowerboundsdeletion`), Theorems III.3–III.4 (`thm_bound1delttrans`, Eqs. (14)–(15), `thm_boundsdelttrans`) | [`SimultaneousTranspositions.lean`](Papers/arxiv_2507_04806/SimultaneousTranspositions.lean), [`MultiDelMultiTransBall.lean`](Papers/arxiv_2507_04806/MultiDelMultiTransBall.lean) | `simulTranspose_injOn`, `card_simulTransSphere_ge`, `card_simulTransSphere_real_ge`, `card_delTransBall_one_le`, `card_delTransBall_one_ge_tight`, `card_delTransBall_one_ge`, `card_delTransBall_one_real_ge`, `thm_bound1delttrans_real_counterexample_r12_t1`, `choose_sub_add_one_le_sum_choose`, `sum_choose_le_card_delBall`, `card_delBall_le_choose`, `card_delTransBall_le`, `card_delTransBall_ge`, `thm_boundsdelttrans_binom_counterexample`, `card_delTransBall_real_ge` |
| **Section IV** (Upper bounds on $s$-deletion-$t$-transposition codes) | Theorems IV.1–IV.3 (`thm_1del1trans`, `thm_1delmultitrans`, `thm_multidelmultitran`, Eqs. (16)–(18)) | [`DelTransCodeBounds.lean`](Papers/arxiv_2507_04806/DelTransCodeBounds.lean), [`DelTransCodeRefinements.lean`](Papers/arxiv_2507_04806/DelTransCodeRefinements.lean) | `card_wordsOfLength_runCount_eq`, `lambda1Del1Trans`, `threshold1Del1Trans`, `eq_upperbound1`, `thm_1del1trans`, `thm_1del1trans_threshold_missing_eps_example`, `lambda1DelMultiTrans`, `threshold1DelMultiTrans`, `eq_upperbound2`, `thm_1delmultitrans`, `nuMultiDelMultiTrans`, `nuMultiDelMultiTransPaper`, `lambdaMultiDelMultiTrans`, `thresholdMultiDelMultiTrans`, `eq_upperbound3`, `thm_multidelmultitran`, `nuMultiDelMultiTrans_paper_counterexample`, `thm_multidelmultitran_paper_nu` |
| **Section V** (Codes correcting block deletions and adjacent block transpositions) | Definition V.1 (`dfn_blockcode`), Eq. (19) (`eq_blockupperbound1`), Theorem V.1 (`thm_upperboundblock`) | [`BlockCodeBalls.lean`](Papers/arxiv_2507_04806/BlockCodeBalls.lean), [`BlockCodeBounds.lean`](Papers/arxiv_2507_04806/BlockCodeBounds.lean) | `blockDelBall`, `blockTransBall`, `blockDelTransBall`, `IsBlockDelTransCode`, `eq_blockupperbound1`, `blockTailFactor`, `card_wordRunBelow_le_mgf`, `upperboundblock_of_dvd`, `card_image_take_eq_of_isBlockDelTransCode`, `blockCode_prefix_truncation_counterexample`, `upperboundblock` |
| **Section VI** (Extension to codes tolerating insertions and substitutions) | Eqs. (20)–(21) (`eq_ballsizeinser`, `eq_ballsizesub`), Lemma VI.1 (`lem_extensionlowerbound`), Theorem VI.1 (`thm_extenedbound`) | [`ExtendedCodeBalls.lean`](Papers/arxiv_2507_04806/ExtendedCodeBalls.lean), [`ExtendedCodeBounds.lean`](Papers/arxiv_2507_04806/ExtendedCodeBounds.lean) | `card_insBall`, `card_subBall`, `extDelInsTransSubBall`, `IsExtErrorCode`, `lem_extensionlowerbound`, `thm_extenedbound` |
| **Section VII** (Codes correcting deletions and asymmetric transpositions) | Lemma VII.1 (`lem_asyballsize`), Theorem VII.1 (`thm_asybound`) | [`AsymmetricTranspositionBalls.lean`](Papers/arxiv_2507_04806/AsymmetricTranspositionBalls.lean), [`AsymmetricTranspositionBounds.lean`](Papers/arxiv_2507_04806/AsymmetricTranspositionBounds.lean) | `zeroRightShift0`, `zeroLeftShift0`, `asyDelTransBall`, `IsAsyDelTransCode`, `lem_asyballsize_binom`, `lem_asyballsize`, `lem_asyballsize_chain_counterexample_r11`, `thm_asybound` |

## 1. Universal vs. Existential Strict Inclusion in Lemma II.1(ii) (`lem_order`)

### Source Location
- `main.tex`, Section II (`lem_order`, lines 145–151 and 159–160) of `arXiv:2507.04806v1`.

### Discrepancy Analysis
Lemma II.1 introduces universally quantified $\mathbf{x} \in \Sigma_q^n$ ($n > s \ge 1$, $t \ge 0$) and asserts in item (ii):
> *if $q > 2$, it holds that $\mathcal{D}_s(\mathcal{T}_{\le t}(\mathbf{x})) \subsetneq \mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x}))$.*

As shown by the proof of Lemma II.1(ii) (lines 159–160: *"When $q > 2$, it is not necessary that $\mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x})) \subseteq \mathcal{D}_s(\mathcal{T}_{\le t}(\mathbf{x}))$. For a counterexample, let $\mathbf{x} = 012$ and $\mathbf{y} = 20 \in \mathcal{T}_{\le 1}(\mathcal{D}_1(\mathbf{x}))$"*), the universal inclusion $\mathcal{D}_s(\mathcal{T}_{\le t}(\mathbf{x})) \subseteq \mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x}))$ holds for every $\mathbf{x} \in \Sigma_q^n$, while strictness holds existentially under valid parameter regimes (e.g., $q > 2$, $1 \le t \le s$, $n \ge s + 2$, and the paper's $\mathbf{x} = 012, s = t = 1$ witness) and fails when $t = 0$, when $\mathbf{x}$ has at most two distinct symbols (including constant words $\mathbf{x} = a^n$), or even for every $\mathbf{x} \in \Sigma_q^3$ when $s = 1, t = 2$ (for $\mathbf{x} = 012$, $\mathcal{D}_1(\mathcal{T}_{\le 2}(012)) = \mathcal{T}_{\le 2}(\mathcal{D}_1(012))$).

### Compiling Lean Counterexamples and Amended Statements
In [`Preliminaries.lean`](Papers/arxiv_2507_04806/Preliminaries.lean):
- `lem_order_ii_counterexample_const` proves the universal constant-word identity $\mathcal{D}_s(\mathcal{T}_{\le t}(a^n)) = \mathcal{T}_{\le t}(\mathcal{D}_s(a^n))$ for all alphabets, $n, s, t, a$ (specializing in particular to $\mathbf{x} = [0, 0, 0] \in \Sigma_3^3$, $q = 3 > 2$, $n = 3 > s = 1$, $t = 1$, where strict inclusion fails).
- `delBallSet_transBall_subset_transBallSet_delBall` proves $\mathcal{D}_s(\mathcal{T}_{\le t}(\mathbf{x})) \subseteq \mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x}))$ for all $\mathbf{x}$, `lem_order_counterexample_012` verifies the paper's $\mathbf{x} = 012$ witness at $q = 3, s = t = 1$, and `exists_delBallSet_transBall_ssubset` proves existential strict inclusion $\exists \mathbf{x} \in \Sigma_q^n,\, \mathcal{D}_s(\mathcal{T}_{\le t}(\mathbf{x})) \subsetneq \mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x}))$ for all $q \ge 3$, $1 \le t \le s$, and $n \ge s + 2$.

---

## 2. Omitted $q > 2$ Triple-Rotation Overlap Term $r_3^{\mathrm{in}}$ in Lemma III.4(iii) (`lem_twoseq`) and Theorem III.2 (`thm_DTballsize`)

### Source Location
- `main.tex`, Subsection III.B (`lem_twoseq`, lines 369 and 373–380; `thm_DTballsize`, lines 428–443) of `arXiv:2507.04806v1`.

### Discrepancy Analysis
1. In Lemma III.4(iii), the paper states that for $1 \le i < j \le r$, the run-deleted sequences $\mathbf{x}^{(i)}$ and $\mathbf{x}^{(j)}$ satisfy the size-$1$ intersection pattern (6) ($\{\mathbf{x}^{(i)}, \mathbf{x}^{(j)}\} = \{\mathbf{u} a a' a'' \mathbf{v}, \mathbf{u} a' a'' a \mathbf{v}\}$ with $a', a'' \in \Sigma_q \setminus \{a\}$) if and only if $j = i + 2$, $l_{i+1} = 2$, and $a_i = a_{i+2}$, claiming in the proof (line 373) that $d_H(\mathbf{x}^{(i)}, \mathbf{x}^{(j)}) \ne 3$ when $q > 2$. In fact, when $q > 2$, choosing $j = i + 3$ with $l_{i+1} = l_{i+2} = 1$ and $a_i = a_{i+3}$ (so $a_i, a_{i+1}, a_{i+2}$ are pairwise distinct) gives
   \[
     \mathbf{x}^{(i)} = \mathbf{u} a_{i+1} a_{i+2} a_i \mathbf{v}, \qquad
     \mathbf{x}^{(i+3)} = \mathbf{u} a_i a_{i+1} a_{i+2} \mathbf{v},
   \]
   which has $d_H(\mathbf{x}^{(i)}, \mathbf{x}^{(i+3)}) = 3$ and satisfies pattern (6).
2. Consequently, in Theorem III.2 (`thm_DTballsize`, Equation (9)), the exact ball size over an arbitrary $q$-ary alphabet includes the additional subtraction $r_3^{\mathrm{in}} = \lvert\{1 \le i \le r - 3 : l_{i+1} = l_{i+2} = 1,\, a_i = a_{i+3}\}\rvert$:
   \[
     \lvert\mathcal{B}_{1,1}(\mathbf{x})\rvert = r^2 - 4 r_1' - r_1'' - r_1^{\mathrm{side}} - r_1^{\mathrm{pair}} - r_2^{\mathrm{in}} - r_3^{\mathrm{in}}.
   \]
   In the $r_1' = 0$ case of Theorem III.2 (line 437), the paper states $\lvert\mathcal{B}_{1,1}(\mathbf{x})\rvert \ge \max\{r(r - 1), 1\}$. Over $\Sigma_2$ ($q = 2$), $r_3^{\mathrm{in}} = 0$ automatically and $\max\{r(r - 1), 1\}$ holds, whereas for $q > 2$ the lower bound when $r_1' = 0$ is $\max\{(r - 1)^2 + 1, 1\}$ (since $r_3^{\mathrm{in}} \le r_1''$). The unified lower bound $\lvert\mathcal{B}_{1,1}(\mathbf{x})\rvert \ge r(r - 5) + 9$ for $r \ge 3$ (line 442) remains unaffected because $(r - 1)^2 + 1 \ge r(r - 5) + 9$ for all $r \ge 3$.

### Compiling Lean Counterexample and Amended Statements
In [`SingleDelSingleTransCounts.lean`](Papers/arxiv_2507_04806/SingleDelSingleTransCounts.lean) and [`SingleDelSingleTransBall.lean`](Papers/arxiv_2507_04806/SingleDelSingleTransBall.lean):
- `thm_DTballsize_counterexample_0120` exhibits $\mathbf{x} = [0, 1, 2, 0] \in \Sigma_3^4$ ($q = 3$, $r(\mathbf{x}) = 4$, $r_1'(\mathbf{x}) = 0$, $r_3^{\mathrm{in}}(\mathbf{x}) = 1$), for which $\lvert\mathcal{B}_{1,1}(\mathbf{x})\rvert = 11 < 12 = \max\{r(r - 1), 1\}$.
- `delRun_eq_triple_rot_iff` proves the exact equivalence characterizing pattern (6), `rThreeIn_eq_zero_fin_two` proves $r_3^{\mathrm{in}}(\mathbf{x}) = 0$ for $\mathbf{x} \in \{0, 1\}^n$, `card_delTransBall_one_one_eq_int` proves the exact formula with $- r_3^{\mathrm{in}}$, `card_delTransBall_one_one_ge_of_rOnePrime_eq_zero` proves $\max\{(r - 1)^2 + 1, 1\} \le \lvert\mathcal{B}_{1,1}(\mathbf{x})\rvert$ over arbitrary alphabets, `card_delTransBall_one_one_ge_of_rOnePrime_eq_zero_fin_two` proves $\max\{r(r - 1), 1\} \le \lvert\mathcal{B}_{1,1}(\mathbf{x})\rvert$ over $\{0, 1\}$, and `card_delTransBall_one_one_ge_of_three_le_runCount` proves $\lvert\mathcal{B}_{1,1}(\mathbf{x})\rvert \ge r(r - 5) + 9$ for all $r \ge 3$.

---

## 3. Intermediate Binomial Floor Inequality in Theorem III.3 (`thm_bound1delttrans`) and Unbounded $s$ in Theorem III.4 (`thm_boundsdelttrans`)

### Source Location
- `main.tex`, Subsections III.C–III.D (`thm_bound1delttrans`, lines 515–520 and 550; `thm_boundsdelttrans`, lines 569–579) of `arXiv:2507.04806v1`.

### Discrepancy Analysis
1. **Theorem III.3 (`thm_bound1delttrans`, lines 515–520 and 550)**: Theorem III.3 bounds $\lvert\mathcal{B}_{1,t}(\mathbf{x})\rvert$ for $r \ge 8t + 3$ via the chain
   \[
     r\left(\frac{r - 4t - 3}{4t}\right)^t \le r \sum_{i=0}^t \binom{\lfloor(r - 4t - 1)/4\rfloor}{i}\binom{\lfloor(r - 4t - 1)/4\rfloor - 2i - 1}{t - i} \le \lvert\mathcal{B}_{1,t}(\mathbf{x})\rvert.
   \]
   Both lower bounds on $\lvert\mathcal{B}_{1,t}(\mathbf{x})\rvert$ are true as stated: for each $1 \le i \le r$, either the left substring has at least $\lceil (r - 4t - 1)/2 \rceil$ runs or the right substring has at least $\lceil (r - 4t - 1)/2 \rceil$ runs, giving the sharper floor parameter $\lfloor \lceil (r - 4t - 1)/2 \rceil / 2 \rfloor = \lfloor (r - 4t)/4 \rfloor \ge (r - 4t - 3)/4$. However, the first inequality in the printed chain (comparing $r\left(\frac{r - 4t - 3}{4t}\right)^t$ directly to the weakened binomial sum with $\lfloor(r - 4t - 1)/4\rfloor$) fails whenever $r \equiv 0 \pmod 4$ and $t$ is small.
2. **Theorem III.4 (`thm_boundsdelttrans`, lines 574–577)**: The binomial lower bound
   \[
     \lvert\mathcal{B}_{s,t}(\mathbf{x})\rvert \ge \sum_{i=0}^{s} \binom{\lfloor r/2 \rfloor - s}{i} \cdot \sum_{j=0}^{t} \binom{\lceil (r - 2)/4 \rceil}{j} \binom{\lceil (r - 2)/4 \rceil - 2j - 1}{t - j}
   \]
   is stated under $r \ge 4t + 2$ with no upper bound on $s$ relative to $r(\mathbf{x})$. Its proof applies $s$ deletions to a prefix $\mathbf{u}$ with $\lfloor r/2 \rfloor$ runs, which requires $s \le |\mathbf{u}|$ (in particular $s \le \lfloor r/2 \rfloor$). Without an upper bound on $s$, the printed inequality fails (under both the paper's integer convention $\binom{m}{0} = 1$ from line 496 and `Nat.choose`). The real lower bound on line 578 already assumes $r \ge \max\{4s + 1, 4t + 2\}$ (so $s < \lfloor r/2 \rfloor$) and holds verbatim.

### Compiling Lean Counterexamples and Verified Bounds
In [`MultiDelMultiTransBall.lean`](Papers/arxiv_2507_04806/MultiDelMultiTransBall.lean):
- `thm_bound1delttrans_real_counterexample_r12_t1` verifies at $r = 12, t = 1$ ($12 \ge 8(1) + 3$) on $\mathbf{x} = 010101010101 \in \{0, 1\}^{12}$ that the intermediate binomial sum evaluates to $12 \cdot 1 = 12 < 15 = 12 \cdot \frac{12 - 4(1) - 3}{4(1)}$ (while $|\mathcal{B}_{1,1}(\mathbf{x})| = 94$).
- `card_delTransBall_one_ge_tight` proves the sharp binomial bound with $\lfloor (r - 4t)/4 \rfloor$, from which both the paper's binomial bound (`card_delTransBall_one_ge`) and the paper's exact real lower bound $r\left(\frac{r - 4t - 3}{4t}\right)^t \le \lvert\mathcal{B}_{1,t}(\mathbf{x})\rvert$ (`card_delTransBall_one_real_ge`) follow directly; consequently, Theorem IV.2 (`thm_1delmultitrans`) holds verbatim as written in `main.tex`.
- `thm_boundsdelttrans_binom_counterexample` verifies at $\mathbf{x} = 0101010 \in \{0, 1\}^7$ ($r = 7 \ge 4(1) + 2$, $s = 6 < 7$, $t = 1$) that $|\mathcal{B}_{6,1}(\mathbf{x})| \le 2 < 3 = 1 \cdot 3$, refuting the unrestricted binomial bound. `card_delTransBall_ge` proves the binomial lower bound under the sharp condition $s \le \lfloor r/2 \rfloor$ and $r \ge 4t + 2$, and `card_delTransBall_real_ge` proves the real lower bound verbatim for $r \ge \max\{4s + 1, 4t + 2\}$.

---

## 4. Parameter Definitions in Section IV (`thm_1del1trans` and `thm_multidelmultitran`)

### Source Location
- `main.tex`, Section IV (`thm_1del1trans`, line 610; `thm_multidelmultitran`, lines 720 and 753) of `arXiv:2507.04806v1`.

### Discrepancy Analysis
1. **Theorem IV.1 (`thm_1del1trans`, line 610)**: The threshold condition defining $n_{q,u,\epsilon}$ omits the factor $\epsilon$ on the right-hand side, writing $\lambda_{q,u}(n) \le \frac{(u+2)(u+3)q}{[u(u-5)+9](q-1)^2} \cdot \frac{q^n}{n(n-1)}$ instead of $\lambda_{q,u}(n) \le \epsilon \frac{(u+2)(u+3)q}{[u(u-5)+9](q-1)^2} \cdot \frac{q^n}{n(n-1)}$ (whereas Theorems IV.2 and IV.3 include $\epsilon$). Without the factor $\epsilon$, the inequality holds at smaller $n$ where $\lambda_{q,u}(n) > \epsilon M_{q,u}(n)$, so Equation (16) yields $(1 + 1) M_{q,u}(n)$ rather than $(1 + \epsilon) M_{q,u}(n)$.
2. **Subsection IV.C / Theorem IV.3 (`thm_multidelmultitran`, lines 720 and 753)**: To upper bound the tail sum over $r \ge u + 1$ using the decreasing ratio $h(r) = \frac{[r + s + t]_{s + t - 1}}{(r - 2s - 2t)^s (r - 1 - 2t)^t}$, line 720 defines $\nu(s,t,u) = \frac{[u + 2s + 2t + 1]_{s + t - 1}}{(u - s - t + 1)^s (u + s - t)^t}$, which evaluates $h(r)$ at $r = u + s + t + 1$ rather than at the left endpoint $r = u + 1$. Because $h(r)$ is strictly decreasing for $r \ge r_{s,t}$, $\nu(s, t, u) = h(u + s + t + 1) < h(u + 1)$, and the Equation (18) LP upper bound fails when evaluated with $\nu(s, t, u)$ (e.g., at $q = 2, s = 1, t = 1, u = 7, n = 10$). The supremum over $r \ge u + 1$ is $\nu^*(s,t,u) = h(u + 1) = \frac{[u + s + t + 1]_{s + t - 1}}{(u + 1 - 2s - 2t)^s (u - 2t)^t}$. Note also that $\nu(s, t, u) = \nu^*(s, t, u + s + t)$, so the paper's exact RHS with $\nu(s, t, u)$ holds for all $n \ge n_{q, s, t, u + s + t, \epsilon}$.

### Compiling Lean Counterexamples and Amended Statements
In [`DelTransCodeBounds.lean`](Papers/arxiv_2507_04806/DelTransCodeBounds.lean) and [`DelTransCodeRefinements.lean`](Papers/arxiv_2507_04806/DelTransCodeRefinements.lean):
- `thm_1del1trans_threshold_missing_eps_example` proves at $q = 2, u = 6, n = 14, \epsilon = 1/2$ that $\lambda_{2,6}(14) \le M_{2,6}(14)$ while $\frac{1}{2} M_{2,6}(14) < \lambda_{2,6}(14)$. `threshold1Del1Trans` and `thm_1del1trans` incorporate the $\epsilon$ factor.
- `nuMultiDelMultiTrans_paper_counterexample` proves at $q = 2, s = 1, t = 1, u = 7, n = 10$ both $\nu(1,1,7) = 22/7 < 9/2 = \nu^*(1,1,7)$ and that $\sum_{\mathbf{y} \in \Sigma_2^9} w_{\mathbf{y}}$ strictly exceeds the Equation (18) right-hand side formed with $\nu(1,1,7)$. `nuMultiDelMultiTrans` / `eq_upperbound3` / `thm_multidelmultitran` prove the amended Equation (18) and Theorem IV.3 with $\nu^*(s, t, u)$, and `thm_multidelmultitran_paper_nu` recovers the paper's exact RHS with $\nu(s, t, u)$ for $n \ge n_{q, s, t, u + s + t, \epsilon}$.

---

## 5. Non-Divisible Block Length Reduction in Theorem V.1 (`thm_upperboundblock`)

### Source Location
- `main.tex`, Section V (`thm_upperboundblock`, lines 788–792) of `arXiv:2507.04806v1`.

### Discrepancy Analysis
In the proof of Theorem V.1, when $b \nmid n$, the paper defines the prefix-truncated set $\mathcal{C}' = \{\mathbf{x}_{[1, \lfloor n/b \rfloor b]} : \mathbf{x} \in \mathcal{C}\}$ and states:
> *Since $\mathcal{C}$ can correct $s$ $b$-block deletions, we have $\lvert\mathcal{C}'\rvert = \lvert\mathcal{C}\rvert$. Moreover, since $\mathcal{C}$ is an $(s,t,b)$-block-deletion-transposition correcting code, $\mathcal{C}'$ is also an $(s,t,b)$-block-deletion-transposition correcting code.*

The first assertion ($\lvert\mathcal{C}'\rvert = \lvert\mathcal{C}\rvert$) **is true** whenever $s \ge 1$ and $sb \le n$, because $n - sb \le n - b \le \lfloor n/b \rfloor b$, so any two codewords agreeing on their first $\lfloor n/b \rfloor b$ coordinates share the word obtained by deleting the trailing $s$ blocks of length $b$. However, the second assertion **fails** in general when $b \nmid n$: two distinct codewords with disjoint $(s,t,b)$-error balls in $\Sigma_q^n$ can have length-$\lfloor n/b \rfloor b$ prefixes whose $(s,t,b)$-error balls intersect.

### Compiling Lean Verification, Counterexample, and Repaired Proof
In [`BlockCodeBounds.lean`](Papers/arxiv_2507_04806/BlockCodeBounds.lean):
- `card_image_take_eq_of_isBlockDelTransCode` proves the first claim $\lvert\mathcal{C}'\rvert = \lvert\mathcal{C}\rvert$ for all $s \ge 1, b \ge 1, sb \le n$.
- `blockCode_prefix_truncation_counterexample` refutes the second claim for $q = 2, s = 1, t = 1, b = 2, n = 7$: $\mathcal{C} = \{0000000, 0000101\}$ is a valid $(1,1,2)$-code, whereas its length-$6$ prefix set $\{000000, 000010\}$ fails to be a $(1,1,2)$-code because both $(1,1,2)$-balls contain $0000$.
- `upperboundblock` proves Theorem V.1 unconditionally for all $n$ by partitioning $\mathcal{C}$ into $q^{n \bmod b}$ slices according to the trailing $n \bmod b$ coordinates (each slice preserves codeword distinctness and the $(s,t,b)$-code property) and applying the $b \mid n$ theorem (`upperboundblock_of_dvd`) to each slice.

---

## 6. Intermediate Binomial-to-Real Chain in Lemma VII.1 (`lem_asyballsize`)

### Source Location
- `main.tex`, Section VII (`lem_asyballsize`, lines 928–936) of `arXiv:2507.04806v1`.

### Discrepancy Analysis
Lemma VII.1 states that for $r = r(\mathbf{x}) \ge \max\{4s + 1, 8t^+ + 2\}$,
\[
  \lvert\mathcal{B}_s^{t^+, t^-}(\mathbf{x})\rvert
  \ge \sum_{i=0}^{s}\binom{r_1 - s}{i}\binom{\lfloor\lceil r/2\rceil/2\rfloor}{t^+}\binom{\lfloor\lceil r/2\rceil/2\rfloor - 2t^+}{t^-}
  \ge \left(\frac{r - 1 - 2s}{2s}\right)^s \left(\frac{r - 2}{4t^+}\right)^{t^+} \left(\frac{r - 2 - 8t^+}{4t^-}\right)^{t^-}.
\]
Both lower bounds on $\lvert\mathcal{B}_s^{t^+, t^-}(\mathbf{x})\rvert$ hold verbatim under $r \ge \max\{4s + 1, 8t^+ + 2\}$. However, the intermediate inequality comparing the binomial bound directly to the real bound fails whenever $r > 8t^+ + 2$ and $t^- > \lfloor\lceil r/2\rceil/2\rfloor - 2t^+$: in that regime the last binomial coefficient vanishes (so the binomial product is $0$), whereas the real expression is strictly positive (though strictly smaller than $|\mathcal{B}_s^{t^+, t^-}(\mathbf{x})|$ because the factor $\left(\frac{r - 2 - 8t^+}{4t^-}\right)^{t^-} < 1$ makes the real product smaller than the ball size).

### Compiling Lean Counterexample and Verified Bounds
In [`AsymmetricTranspositionBalls.lean`](Papers/arxiv_2507_04806/AsymmetricTranspositionBalls.lean) and [`AsymmetricTranspositionBounds.lean`](Papers/arxiv_2507_04806/AsymmetricTranspositionBounds.lean):
- `lem_asyballsize_chain_counterexample_r11` verifies at $s = 1, t^+ = 1, t^- = 2$ on $\mathbf{x} = [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] \in \{0, 1\}^{11}$ ($r(\mathbf{x}) = 11 \ge \max\{5, 10\}$) that the binomial lower bound evaluates to $0 < 9/64 =$ the real lower bound, while both bounds individually hold against $|\mathcal{B}_1^{1,2}(\mathbf{x})|$.
- `lem_asyballsize_binom` and `lem_asyballsize` prove both lower bounds on $|\mathcal{B}_s^{t^+, t^-}(\mathbf{x})|$ verbatim under $r \ge \max\{4s + 1, 8t^+ + 2\}$.

---

## 7. Minor Proof-Display Notes (Non-Blocking)

For completeness, several minor typographical or display-level conventions in `main.tex` do not affect the truth of their enclosing theorems:
- **Section III.B non-emptiness convention (Lemma III.3, `lem_transpositionballsize`)**: Lemma III.3 states $\lvert\mathcal{T}_{\le 1}(\mathbf{u})\rvert = r(\mathbf{u})$ for any sequence $\mathbf{u}$ in the context of $n \ge 2$ (`\mathbf{u}` non-empty). Since $\lvert\mathcal{T}_{\le 1}(\epsilon)\rvert = 1 \ne 0 = r(\epsilon)$ for the empty sequence $\epsilon$, `card_transBall_one_eq_runCount` makes the implicit non-emptiness precondition `u ≠ []` explicit.
- **Section IV prose typo (line 670)**: Theorem IV.2 refers to $\mathcal{C}$ as a *"single-deletion-single-transposition code"* where a $1$-deletion-$t$-transposition code is intended (and used in the proof).
- **Section V auxiliary definition (line 782)**: Theorem V.1 defines $f(q) = \min\left\{\frac{1}{q}, \frac{q-1}{2q}, \frac{(q-1)^2}{q^2-3q+6}\left(\frac{1}{q} - \frac{(q-1)\ln q}{2q^3}\right)\right\}$ (formalized as `blockTailFactor`), which is used in the MGF/Chernoff bound for $\lvert\mathcal{C}_2\rvert$ (line 838).
- **Section VII alphabet notation (line 956)**: Section VII restricts to the binary alphabet $\{0, 1\}$ (line 925), while Theorem VII.1 writes $\lvert\mathcal{C}\rvert \le C \frac{q^n}{n^t}$ for $\mathcal{C} \subseteq \Sigma_q^n$ (`thm_asybound` states the binary bound $C \frac{2^n}{n^{s+t^++t^-}}$ on `Finset (List (Fin 2))`).
- **Display typos in proof bodies**: Lines 127, 487, and 489 write $k_{i+1} - k_i > 2$ where non-overlapping adjacent pairs require $k_{i+1} - k_i \ge 2$; line 299 writes $a_1^{l_1}\cdots a_{i-1} a_{l_i-1} \cdots$ for $\mathbf{x}^{(i)} = a_1^{l_1}\cdots a_{i-1}^{l_{i-1}} a_i^{l_i-1}\cdots$; line 373 writes $\mathbf{y}^{(j)}$ for $\mathbf{x}^{(j)}$; line 478 writes $\cup_{i=1}^4$ for $\cup_{i=1}^6$; line 549 writes $t \ge 4t + 2$ for $i \ge 4t + 2$; line 583 writes $r_1 = r(\mathbf{x}^{(2)})$ for $r_2 = r(\mathbf{v})$; line 653 writes $n_{q,t,\epsilon}$ for $n_{q,u,\epsilon}$; line 747 writes $r(\mathbf{y})$ in place of $r(\mathbf{x})$ in the denominator; line 817 writes `\binom` for `\frac`; line 950 writes $\cap$ instead of $\cup$ in $R_0 \setminus (\{i_1,\dots,i_{t^+}\} \cup \{i_1+2,\dots,i_{t^+}+2\})$; and line 967 writes $\mathcal{B}_{s_{\mathrm{D}},s_{\mathrm{I}},t_{\mathrm{T}},t_{\mathrm{S}}}(\mathbf{x})$ for $\mathcal{B}_s^{t^+,t^-}(\mathbf{x})$. All proofs in `Papers/arxiv-2507.04806/` formalize the mathematically intended arguments.
