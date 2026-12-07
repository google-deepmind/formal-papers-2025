# The Chung-Graham Expansion (`arXiv:2504.00314v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sungkon Chang, *"The Chung-Graham Expansion"* (`arXiv:2504.00314v1`).

## Formalization Notes

All line numbers and item numbers below refer to the compiled body (preceding `\end{document}`, excluding `\iffalse...\fi` blocks) of `CG-Decomp-public.tex` (`arXiv:2504.00314v1`).

### 1. Superscript Typo in Rule 1.1 (Section 1, line 92)

- **Source statement**: Rule 1.1 item (2) states:
  "If $\epsilon^{(n)}_k = \epsilon^{(n)}_j = 2$ where $1 \le k < j$, then $\epsilon^{(k)}_i = 0$ for some $k < i < j$."
- **Note**: In the second clause, $\epsilon^{(k)}_i = 0$ uses superscript $(k)$—the notation reserved on lines 68–84 for the expansion sequence of the integer $k$—rather than $\epsilon^{(n)}_i = 0$ (an entry of the sequence $\epsilon^{(n)}$ itself). Under the literal reading (`IsLiteralRuleCG` in `Classical.lean`), whenever a sequence family `seqFamily` represents all positive integers `m ≥ 1` by $F_{2r}$ (such as `greedySeq 2`), the `1`-based coordinate `k = 1` forces `(seqFamily 1) 1 = 0`, so `(2, 1, 2)` and `(0, 0, 0, 1)` are two distinct sequences both satisfying the literal condition and evaluating to $21$.
- **Lean witness**:
  - `Papers.arxiv_2504_00314.literalRuleCG_not_unique` (`Classical.lean`): proves non-uniqueness for any positive-integer representing family `seqFamily` via `(2, 1, 2)` and `(0, 0, 0, 1)` with evaluation $21$.
  - `Papers.arxiv_2504_00314.literalRuleCG_not_unique_greedySeq` (`GreedyProof.lean`): instantiates the counterexample on `greedySeq 2`.
- **Formalized statement**: Replacing $\epsilon^{(k)}_i = 0$ with $\epsilon^{(n)}_i = 0$ gives the intended rule `IsClassicalChungGraham` (`Classical.lean`), which rejects `(2, 1, 2)` (`not_isClassicalChungGraham_two_one_two`), agrees with `IsChungGraham 2` (`isClassicalChungGraham_iff_isChungGraham_two`), and yields unique representations (`existsUnique_classicalChungGraham_greedy` in `GreedyProof.lean`, `existsUnique_classicalChungGraham_lex` in `LexOrder.lean`).

### 2. Strict Inequality $A < B$ in Section 5 (`CG-Decomp-public.tex`, lines 619 and 743)

- **Source statement**: Line 619 states:
  "Notice that $A = K_d - 1 < B = F_{2+d} - 1$ for all $d \ge 1$."
  Similarly, line 743 in the proof of Proposition 5.6 states:
  "If $\ell = 1$, then $A - 1 < B - 1$ implies that $\epsilon$ is a lower proper block."
- **Note**: Earlier in Eq. (10) (lines 483–486), the paper correctly states the non-strict inequality $A \le B$ for all $d \ge 1$ with equality holding iff $d = 2$. At the positive even interval $d = 2$, $A = K_2 - 1 = 2$ equals $B = F_4 - 1 = 2$, so strict inequality fails. Consequently, in the $\ell = 1$ case of the proof of Proposition 5.6 at $d = 2$, a sequence of the form $(B - 1, A - 1, \dots, A - 1, A) = (1, 1, \dots, 1, 2)$ is the maximal sequence $\beta^{(m)}$ rather than a lower proper block.
- **Lean witness**:
  - `Papers.arxiv_2504_00314.erratum_line619_paramA_eq_paramB_two` (`Blocks.lean`): proves `paramA 2 = paramB 2`, `¬ paramA 2 < paramB 2`, `InE 2 (maximalSeq 2 3)`, `IsChungGraham 2 (maximalSeq 2 3)`, `ofTuple [1, 1, 2] = maximalSeq 2 3`, `¬ IsLowerProperTuple 2 [1, 1, 2]`, and `¬ IsLowerProperBlock 2 (maximalSeq 2 3)`.
- **Formalized statement**: $A \le B$ holds for all $d \ge 1$, with $A = B \iff d = 2$ and $A < B$ for $d = 1$ or $d \ge 3$ (`paramA_le_paramB`, `paramA_lt_paramB`, `paramA_eq_paramB_iff` in `Defs.lean`). Proposition 5.6 ($\mathcal{F} = \mathcal{E}$) remains valid for all positive even $d \ge 2$ (`inE_iff_isChungGraham` in `Blocks.lean`) because $\epsilon = \beta^{(m)}$ belongs directly to $\mathcal{E}$.

### 3. Order-$1$ Lower Proper Block Bound in Section 5 (`CG-Decomp-public.tex`, line 621)

- **Source statement**: Line 621 states:
  "and the lower proper blocks of order $1$, which are obtained with $m = 1$, are $(\zeta'_1)$ where $0 \le \zeta'_1 \le B - 2$."
- **Note**: Definition 5.3 (lines 609–615) defines lower proper blocks of order $m \ge 1$ via $\zeta'_1 < \beta^{(m)}_1$. By Definition 3.2 (line 352), $\beta^{(1)} = (B)$ whereas $\beta^{(m)}_1 = B - 1$ for $m \ge 2$. Hence $m = 1$ yields $0 \le \zeta'_1 < B$, i.e., $0 \le \zeta'_1 \le B - 1$, rather than $0 \le \zeta'_1 \le B - 2$. Restricting order-$1$ lower proper blocks to $\zeta'_1 \le B - 2$ omits the valid order-$1$ block $(B - 1)$ (represented by `Finsupp.single 0 (paramB d - 1)`), which satisfies `IsChungGraham d` ($\in \mathcal{F}$) for every positive even $d \ge 2$ yet would fail to belong to $\mathcal{E}$, breaking Proposition 5.6.
- **Lean witnesses**:
  - `Papers.arxiv_2504_00314.erratum_line621_lowerProperOrderOne_gt_paramB_sub_two` (`Blocks.lean`): proves `IsLowerProperTuple 4 [6]` with `paramB 4 - 2 < 6` ($d = 4$, $B = 7$) and `IsLowerProperTuple 2 [1]` with `paramB 2 - 2 < 1` ($d = 2$, $B = 2$).
  - `Papers.arxiv_2504_00314.erratum_line621_restricted_breaks_prop56` (`Blocks.lean`): proves for every positive even $d \ge 2$ that `Finsupp.single 0 (paramB d - 1)` satisfies `IsChungGraham d`, cannot be formed from a lower proper tuple with first entry $\le B - 2$ followed by upper proper tuples, and cannot be formed from $\beta^{(n)}$ followed by upper proper tuples.
- **Formalized statement**: Using Definition 5.3 verbatim, order-$1$ lower proper blocks are $(\zeta'_1)$ with $0 \le \zeta'_1 \le B - 1$ (`IsLowerProperTuple` in `ProperBlocks.lean`), under which Proposition 5.6 ($\mathcal{F} = \mathcal{E}$) holds for all positive even $d \ge 2$ (`inE_iff_isChungGraham` in `Blocks.lean`).

## Source & Attribution

- **Title**: *The Chung-Graham Expansion*
- **Author(s)**: Sungkon Chang
- **Copyright**: Copyright © 2025 Sungkon Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00314 (`arXiv:2504.00314v1`, submitted 2025-04-01); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized target**: `CG-Decomp-public.tex` (`arXiv:2504.00314v1`, compiled body strictly preceding `\end{document}` and excluding `\iffalse...\fi` draft blocks).
- **Coverage**: All definitions, lemmas, propositions, theorems, concrete numerical witnesses, and both independent proofs of Theorem 2.2 (the Section 4 greedy algorithm proof and the Sections 5–6 colexicographic least upper bound proof) are formalized. Brief historical remarks in Sections 1–3 citing Daykin's theorem and prior base-sequence existence work serve as background context; in addition, `eq_fibStepSeq_of_monotone_unique` directly proves that `fibStepSeq d` is the unique positive monotone base sequence for `IsChungGraham d` when `d` is positive and even.
- **Canonical representations & reused infrastructure**:
  - Finite-support coefficient sequences are modeled on `ℕ →₀ ℕ` using `0`-based indexing (`ε k` represents $\epsilon_{k+1}$, and `fibStepSeq d k = Nat.fib (2 + d * k)` represents $H_{k+1} = F_{2 + d k}$), while `seqOrd ε ≥ 1` preserves the paper's `1`-based order convention.
  - Fibonacci/Lucas numbers and Zeckendorf expansions reuse `PaperLib.Data.Nat.Zeckendorf` (`Nat.fib`, `Nat.lucas`, `Nat.zeckendorfEquiv`).
  - Second-order linear recurrences reuse `PaperLib.Algebra.LinearRecurrence.Lucas` (`LinearRecurrence.orderTwo`).
  - Minimal polynomials and algebraic identities in $\mathbb{Q}[\varphi]$ reuse Mathlib's `Real.goldenRatio`, `Real.goldenConj`, `Algebra.adjoin ℚ {Real.goldenRatio}`, and `minpoly ℚ`.
  - Colexicographic order reuses Mathlib's `Colex (ℕ →₀ ℕ)`.
- **Statement discrepancies**: Three minor statement/prose discrepancies in `arXiv:2504.00314v1` (Rule 1.1 superscript and two Section 5 remarks) are documented with Lean counterexamples and amended statements in `## Formalization Notes`.

## Source-to-Module Map

| Source Section (`CG-Decomp-public.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction): classical Chung–Graham rule, Rule 1.1, Zeckendorf theorem, Definition 1.2 | `Classical.lean`, `Defs.lean` | `evalSeq`, `IsZeckendorfSeq`, `existsUnique_zeckendorfSeq`, `IsClassicalChungGraham`, `isClassicalChungGraham_iff_isChungGraham_two`, `IsLiteralRuleCG`, `literalRuleCG_not_unique` |
| Section 2 (The rule of expansion): sequences $K_d, H_k$, parameters $A, B$, Definition 2.1, $d=2,4$ examples, Theorem 2.2, $\mathrm{ord}(\epsilon)$ | `Defs.lean`, `Classical.lean`, `GreedyProof.lean`, `LexOrder.lean` | `seqOrd`, `fibStepSeq`, `paramA`, `paramB`, `IsChungGraham`, `isChungGraham_of_bounded`, `example_isChungGraham_four_*`, `eq_fibStepSeq_of_monotone_unique`, `existsUnique_chungGraham_greedy`, `existsUnique_chungGraham_lex` |
| Section 3 (The recurrence and the maximal coefficient sequences): Binet formula, minpoly of $\varphi^d$, Lemma 3.1, recurrence Eq. (5), Definition 3.2 ($\beta^{(n)}$), Lemma 3.3 | `Recurrence.lean` | `coe_lucas_eq`, `fibStepSeq_eq_binet_adjoin`, `lucas_sq_sub_five_mul_fib_sq_paper`, `minpoly_goldenRatio_pow`, `fibStepSeq_add_two`, `isSolution_orderTwo_fibStepSeq`, `maximalSeq`, `one_add_evalSeq_maximalSeq` |
| Section 4 (Proof of Theorem 2.2): Lemmas 4.1–4.3, Eq. (10), greedy existence, uniqueness, first proof of Theorem 2.2 | `Defs.lean`, `GreedyBounds.lean`, `GreedySeq.lean`, `GreedyProof.lean` | `paramA_le_paramB`, `paramA_eq_paramB_iff`, `cutoffSeq`, `appendSeq`, `maxFibStepIndex`, `greedySeq`, `isChungGraham_greedySeq`, `evalSeq_greedySeq`, `evalSeq_lt_fibStepSeq_seqOrd`, `eq_of_isChungGraham_of_evalSeq_eq`, `existsUnique_chungGraham_greedy`, `chungGrahamEquiv` |
| Section 5 (Construction of coefficient sequences): colex order, $\mathrm{lub}$, Lemma 5.2, Definition 5.3, $\mathcal{E}_\circ$, $\vee$, $\mathcal{E}$, block uniqueness, Proposition 5.6, examples & prose discrepancies | `ProperBlocks.lean`, `BlockDecomp.lean`, `Blocks.lean`, `LexOrder.lean` | `toColex_lt_iff`, `IsLubIn`, `toColex_le_maximalSeq`, `StartsWithMaximal`, `ofTuple`, `toTuple`, `concatSeq`, `IsUpperProperTuple`, `IsLowerProperTuple`, `InE0`, `InE`, `existsUnique_blockList_of_inE`, `inE_iff_isChungGraham`, `example_inE0_four_valid`, `example_not_inE0_four_invalid`, `erratum_*` |
| Section 6 (Expansions of least upper bounds): well-ordering of $\mathcal{F}$, existence & carry-over formulas for $\mathrm{lub}$, Theorem 6.1, second proof of Theorem 2.2 | `WellOrder.lean`, `LexOrder.lean` | `finite_isChungGraham_colex_lt`, `wellFounded_isChungGraham_colex`, `exists_isLubIn_chungGraham`, `lubSeq`, `lubSeq_of_inE0`, `lubSeq_of_concatSeq_maximalSeq`, `isLubIn_chungGraham_lubSeq`, `example_lubSeq_four`, `one_add_evalSeq_lubSeq`, `evalSeq_iterate_lubSeq`, `range_iterate_lubSeq_eq_isChungGraham`, `chungGrahamOrderIso`, `existsUnique_chungGraham_lex`, `example_lubSeq_iter_five_four` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2504_00314
lake exe axioms --module Papers.arxiv_2504_00314
```
