# Test-Time Steering for Lossless Text Compression via Weighted Product of Experts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from **"Test-Time Steering for Lossless Text
Compression via Weighted Product of Experts"** (`arXiv:2511.10660v1`) by Qihang Zhang, Muchen Li,
Ziao Wang, Renjie Liao, and Lele Wang (*Findings of the Association for Computational Linguistics:
EMNLP 2025*, pp. 2076–2088).

## Formalization Notes

The notes below record three minor formalization notes in Appendix A.2 of Qihang Zhang, Muchen Li,
Ziao Wang, Renjie Liao, and Lele Wang, *"Test-Time Steering for Lossless Text Compression via
Weighted Product of Experts"*, `arXiv:2511.10660v1`. None of these notes affects the inequality in
Lemma 1, Lemma 2, or the main theoretical guarantee in Proposition 1.

---

### 1. Equality Condition in Lemma 1 for $K \ge 3$ with Zero Weights

* **Source location**: Appendix A.2, Lemma 1 (`section/9_appendix.tex`, lines 66–79) and
  lines 83–84 / 227–232 (`arXiv:2511.10660v1`).
* **Source statement**: For $K$ categorical distributions
  $p^{(k)} = (p^{(k)}_1, \dots, p^{(k)}_D)$ with $\sum_{j=1}^D p^{(k)}_j = 1$ and weights
  $\alpha_1, \dots, \alpha_K \ge 0$ satisfying $\sum_{k=1}^K \alpha_k = 1$,
  $$\sum_{j=1}^D \prod_{k=1}^K \bigl(p^{(k)}_j\bigr)^{\alpha_k} \le 1,$$
  "with equality if and only if $p^{(1)} = p^{(2)} = \cdots = p^{(K)}$ or exactly one
  $\alpha_k = 1$ and the rest are zero."
* **Formalization note**: The inequality $\sum_{j=1}^D \prod_{k=1}^K (p^{(k)}_j)^{\alpha_k} \le 1$
  holds unconditionally for all $K \ge 1$, and the stated equality characterization holds verbatim
  whenever $K = 2$ (Lemma 2) or whenever all weights are strictly positive ($\alpha_k > 0$ for all
  $k$). When $K \ge 3$ and some weights may be zero while two or more weights lie in $(0, 1)$, an
  expert $k$ with $\alpha_k = 0$ contributes $(p^{(k)}_j)^0 = 1$ to the product and therefore does
  not constrain $p^{(k)}$. Consequently, equality holds if and only if all distributions assigned
  *strictly positive* weight agree:
  $$\forall k_1, k_2 \in \{1, \dots, K\},\quad \alpha_{k_1} > 0 \land \alpha_{k_2} > 0 \implies p^{(k_1)} = p^{(k_2)}.$$
* **Lean counterexample and adjusted formulation (`Papers/arxiv_2511_10660/WeightedProduct.lean`)**:
  - `Papers.arxiv_2511_10660.exists_three_pos_probDist_multiDistPartition_eq_one`: for $K = 3$ and
    $D = 2$, the strictly positive probability distributions $p^{(1)} = p^{(2)} = (1/2, 1/2)$ and
    $p^{(3)} = (1/4, 3/4)$ with simplex weights $\boldsymbol{\alpha} = (1/2, 1/2, 0)$ satisfy
    $\sum_{j=1}^2 \prod_{k=1}^3 (p^{(k)}_j)^{\alpha_k} = 1$, whereas $p^{(3)} \ne p^{(1)}$ and no
    weight equals $1$.
  - `Papers.arxiv_2511_10660.multiDistPartition_eq_one_iff` and
    `Papers.arxiv_2511_10660.wpoePartition_eq_one_iff`: prove the exact biconditional that
    equality with $1$ holds if and only if $p^{(k_1)} = p^{(k_2)}$ for all $k_1, k_2$ with
    $\alpha_{k_1} > 0$ and $\alpha_{k_2} > 0$.
  - `Papers.arxiv_2511_10660.multiDistPartition_eq_one_iff_of_pos`: recovers the biconditional
    $\forall k_1, k_2,\, p^{(k_1)} = p^{(k_2)}$ when all weights satisfy $\alpha_k > 0$.
  - `Papers.arxiv_2511_10660.multiDistPartition_eq_one_of_all_eq_or_single`: proves that the
    paper's stated condition ($p^{(1)} = \cdots = p^{(K)}$ or $\exists k,\, \alpha_k = 1$) is
    always sufficient for equality.

---

### 2. Exponent Typo in the Single-Variable Substitution of Lemma 2, Step 1

* **Source location**: Appendix A.2, Proof of Lemma 2 (`section/9_appendix.tex`, lines 118–132,
  `arXiv:2511.10660v1`).
* **Source derivation**: In Step 1, to establish the two-variable weighted AM-GM inequality
  $\alpha x + (1 - \alpha) y \ge x^\alpha y^{1 - \alpha}$ for $x > 0$, $y \ge 0$, and
  $\alpha \in [0, 1]$, lines 119–130 define $t := y / x > 0$ and write the divided inequality as
  $t^\alpha \le \alpha + (1 - \alpha) t$.
* **Formalization note**: Dividing $x^\alpha y^{1 - \alpha} \le \alpha x + (1 - \alpha) y$ by
  $x > 0$ with $t = y / x$ gives $t^{1 - \alpha} \le \alpha + (1 - \alpha) t$ (or equivalently,
  setting $t = x / y$ gives $t^\alpha \le (1 - \alpha) + \alpha t$). In the written display
  $t^\alpha \le \alpha + (1 - \alpha) t$, the weights $\alpha$ and $1 - \alpha$ on the right-hand
  side are transposed relative to the exponent $\alpha$: for example, at $t = 4$ and
  $\alpha = 3/4$, $t^\alpha = 4^{3/4} = 2\sqrt{2} > 7/4 = \alpha + (1 - \alpha) t$. The two-variable
  inequality $x^\alpha y^{1 - \alpha} \le \alpha x + (1 - \alpha) y$ on lines 116 and 132 and the
  resulting statement of Lemma 2 are unaffected.
* **Lean counterexample and adjusted formulation (`Papers/arxiv_2511_10660/WeightedProduct.lean`)**:
  - `Papers.arxiv_2511_10660.exists_rpow_gt_add_mul_sub`: exhibits $t = 4 > 0$ and
    $w = 3/4 \in (0, 1)$ satisfying $w + (1 - w) t < t^w$.
  - `Papers.arxiv_2511_10660.rpow_one_sub_le_add_mul_sub` and
    `Papers.arxiv_2511_10660.rpow_one_sub_eq_add_mul_sub_iff`: prove
    $t^{1 - w} \le w + (1 - w) t$ for $t \ge 0$ and $w \in [0, 1]$, with equality if and only if
    $t = 1$ or $w \in \{0, 1\}$.
  - `Papers.arxiv_2511_10660.rpow_le_add_mul_sub` and
    `Papers.arxiv_2511_10660.rpow_eq_add_mul_sub_iff`: prove $t^w \le (1 - w) + w t$ for
    $t \ge 0$ and $w \in [0, 1]$, with equality if and only if $t = 1$ or $w \in \{0, 1\}$.
  - `Papers.arxiv_2511_10660.rpow_mul_rpow_one_sub_le` and
    `Papers.arxiv_2511_10660.rpow_mul_rpow_one_sub_eq_iff`: prove the two-variable inequality
    $x^w y^{1 - w} \le w x + (1 - w) y$ and its equality characterization
    $x = y \lor w = 0 \lor w = 1$.

---

### 3. Zero Denominator and Exponent Normalization in the Inductive Step of Lemma 1

* **Source location**: Appendix A.2, Proof of Lemma 1 (`section/9_appendix.tex`,
  lines 171–218, `arXiv:2511.10660v1`).
* **Source derivation**: In the inductive step for $K$ distributions with $\alpha' = \alpha_1 +
  \alpha_2$, lines 179–192 assert *"Given this sum can not be zero, define a new 'composite'
  distribution $r = (r_1, \dots, r_D)$ by $r_j = (p^{(1)}_j)^{\alpha_1/\alpha'}
  (p^{(2)}_j)^{\alpha_2/\alpha'} / \sum_{i=1}^D (p^{(1)}_i)^{\alpha_1/\alpha'}
  (p^{(2)}_i)^{\alpha_2/\alpha'}$."* Lines 207–218 subsequently write
  $\bigl(\sum_{i=1}^D (p^{(1)}_i)^{\alpha_1}(p^{(2)}_i)^{\alpha_2}\bigr)^{\alpha'}$ and state
  that the base case gives $\sum_{i=1}^D (p^{(1)}_i)^{\alpha_1}(p^{(2)}_i)^{\alpha_2} \le 1$.
* **Formalization note**: For general categorical distributions $p^{(1)}, p^{(2)}$ with disjoint
  supports and $\alpha_1, \alpha_2 > 0$, the denominator $\sum_{i=1}^D (p^{(1)}_i)^w
  (p^{(2)}_i)^{1 - w}$ is in fact $0$, so the normalized composite distribution $r$ is undefined
  when supports are disjoint (though the denominator is strictly positive whenever $p^{(1)}$ and
  $p^{(2)}$ are strictly positive). Furthermore, on the boundary $\alpha_1 = \alpha_2 = 0$ one has
  $\alpha' = 0$, and in lines 207–218 the normalized exponents $\alpha_1/\alpha'$ and
  $\alpha_2/\alpha'$ are omitted inside the sum: when $\alpha' = \alpha_1 + \alpha_2 < 1$, the
  unnormalized sum $\sum_i (p^{(1)}_i)^{\alpha_1}(p^{(2)}_i)^{\alpha_2}$ can strictly exceed $1$
  (whereas the normalized base-case sum with exponents summing to $1$ is at most $1$). In our
  formalization, `multiDistPartition_le_one` proves Lemma 1 for all general probability distributions
  directly via weighted AM-GM summation, and `twoCompositeDist` is proved to be a valid strictly
  positive probability distribution in the strictly positive regime.
* **Lean counterexample and repair (`Papers/arxiv_2511_10660/WeightedProduct.lean`)**:
  - `Papers.arxiv_2511_10660.exists_two_probDist_twoDistPartition_eq_zero`: exhibits $D = 2$
    probability distributions $p = (1, 0)$ and $q = (0, 1)$ with $w = 1/2 \in (0, 1)$ satisfying
    `twoDistPartition p q w = 0`.
  - `Papers.arxiv_2511_10660.exists_multiDistPartition_gt_one_of_sum_lt_one`: exhibits two
    probability distributions with weights summing to $< 1$ whose unnormalized partition sum
    strictly exceeds $1$.
  - `Papers.arxiv_2511_10660.twoDistPartition_pos`,
    `Papers.arxiv_2511_10660.twoCompositeDist_pos`, and
    `Papers.arxiv_2511_10660.isProbDist_twoCompositeDist`: prove strict positivity and validity
    of `twoCompositeDist` for strictly positive distributions, while `multiDistPartition_le_one`
    establishes Lemma 1 for all categorical distributions without assuming non-disjoint supports.

## Source & Attribution

* **Title**: Test-Time Steering for Lossless Text Compression via Weighted Product of Experts
* **Authors**: Qihang Zhang, Muchen Li, Ziao Wang, Renjie Liao, and Lele Wang
* **Copyright**: Copyright © 2025 Qihang Zhang, Muchen Li, Ziao Wang, Renjie Liao, and Lele Wang
  (retained under the Creative Commons Attribution 4.0 International license)
* **Source**: https://arxiv.org/abs/2511.10660 (`arXiv:2511.10660v1`; latest version `v1`),
  published in *Findings of the Association for Computational Linguistics: EMNLP 2025*,
  pages 2076–2088, Suzhou, China, 2025, DOI:
  [`10.18653/v1/2025.findings-emnlp.110`](https://doi.org/10.18653/v1/2025.findings-emnlp.110)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  canonical license URL: https://creativecommons.org/licenses/by/4.0/,
  full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
* **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as
  set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0
  legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2511_10660.lean` and
  `Papers/arxiv_2511_10660/*.lean`) and companion documentation
  (`Papers/arxiv_2511_10660/README.md`) are an
  AI-generated formalization adapted from the source preprint `arXiv:2511.10660v1`, translating and
  formalizing its mathematical definitions, propositions, lemmas, and proofs in Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, propositions, lemmas, and proofs in Sections 4, 5, 6.2–6.3, Figure 1,
and Appendices A.1, A.2, and A.4 of `arXiv:2511.10660v1` are formalized inside
`namespace Papers.arxiv_2511_10660` using canonical `Mathlib` and `PaperLib` carriers
(`ProbabilityTheory.IsProbDist`, `ProbabilityTheory.binaryPrior`, `PMF.uniformFintype`,
`InformationTheory.pmfCrossEntropy`, `InformationTheory.pmfShannonEntropyReal`,
`InformationTheory.pmfEntropyBase`, `InformationTheory.IsPrefixFreeCode`,
`InformationTheory.IsUniquelyDecodableCode`, `InformationTheory.CausalSource`,
`InformationTheory.acWidth`, `InformationTheory.acBase`, `InformationTheory.acInterval`, and
`InformationTheory.dyadicVal`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), without custom axioms or external megatheorem assumptions.

Empirical compression benchmarks and training/optimizer hyperparameter settings in Section 6 and
Appendices A.3–A.4 (evaluating pretrained byte-level Transformers, GPT-2, LLaMA 3, `gzip`, and
`LZMA2` on external text datasets) are experimental evaluations outside the scope of the formal
theorems. Three minor Appendix A.2 statement/derivation discrepancies and their adjusted formulations are
documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2511.10660v1`) | Lean Module | Key Declarations (`Papers.arxiv_2511_10660.*`) |
|:--- |:--- |:--- |
| Section 4: Cross-entropy, Shannon entropy, Gibbs' inequality, binary source coding bounds (`H_2(p) ≤ H_2(p, q) ≤ E[|c(X)|] < H_2(p, q) + 2`) | `Papers/arxiv_2511_10660/Defs.lean` | `crossEntropy`, `shannonEntropy`, `crossEntropyBits`, `shannonEntropyBits`, `shannonEntropy_le_crossEntropy`, `crossEntropy_eq_shannonEntropy_iff`, `shannonEntropyBits_le_expectedCodeLength_of_isUniquelyDecodableCode`, `exists_isPrefixFreeCode_crossEntropyBits_bounds` |
| Section 4 ("LLM-based compressor") & Appendix A.2 (Eqs. (6)–(7)): Autoregressive models, `CausalSource` bridge, chain rule | `Papers/arxiv_2511_10660/Defs.lean` | `seqPrefix`, `AutoregressiveModel`, `AutoregressiveModel.toCausalSource`, `AutoregressiveModel.seqProb`, `AutoregressiveModel.toReal_seqPMF_toCausalSource`, `AutoregressiveModel.sum_seqProb_eq_one`, `crossEntropy_seqProb_eq` |
| Section 5.1 (Eq. (1) and Proposition 1) & Appendix A.2 (Lemma 1 and Lemma 2): Weighted Product of Experts | `Papers/arxiv_2511_10660/WeightedProduct.lean` | `twoDistPartition_le_one`, `twoDistPartition_eq_one_iff`, `multiDistPartition_le_one`, `multiDistPartition_eq_one_iff`, `wpoePartition`, `wpoeModel`, `crossEntropy_wpoeModel_eq`, `crossEntropy_wpoeModel_le_weighted_sum`, `sInf_crossEntropy_wpoeModel_le_min_expert`, `exists_multiDistPartition_gt_one_of_sum_lt_one` |
| Section 4, Section 5.4, Figure 1 (`figs/pipeline_v7.pdf`) & Appendix A.1 ("Detailed Introduction to Arithmetic Coding"): Adaptive arithmetic coding & dyadic codewords | `Papers/arxiv_2511_10660/ArithmeticCoding.lean` | `AutoregressiveModel.toStepProb`, `AutoregressiveModel.initModel`, `acWidth_toStepProb_eq_seqProb`, `acInterval_toStepProb_subset_initModel`, `acInterval_toStepProb_pairwiseDisjoint`, `eq_of_mem_acInterval_toStepProb`, `exists_dyadicVal_mem_acInterval_toStepProb`, `expectedArithCodeLength_bounds`, `fig1PipelineModel`, `acInterval_fig1PipelineModel` |
| Section 5.2 (Eq. (2)) & Appendix A.4.1 ("Naive Bayes with Lidstone Smoothing"): Prefix token counts, empirical MLE, Naive Bayes with Lidstone/KT/Laplace smoothing | `Papers/arxiv_2511_10660/LidstoneSmoothing.lean` | `tokenCount`, `sum_tokenCount_eq`, `empiricalMLE`, `isProbDist_empiricalMLE`, `lidstoneProb`, `lidstoneProb_eq_interpolation`, `lidstoneProb_zero_eq_empiricalMLE`, `ktProb`, `laplaceProb`, `lidstoneModel`, `ktNaiveBayesModel`, `laplaceNaiveBayesModel` |
| Sections 5.2–5.4 (Eq. (3) and Section 5.3 "Learning the Optimal Weights"), Sections 6.2–6.3 & Appendix A.4.2 ("Beyond a Single Global $\alpha$"): Test-time steering $\pi_\alpha$, log-convexity, multi-expert & dynamic steering, joint witnesses | `Papers/arxiv_2511_10660/TestTimeSteering.lean` | `twoDistPartition_convex_comb_le`, `steeringPartition`, `steeringModel`, `laplaceSteeringModel`, `sInf_crossEntropy_steeringModel_le_min`, `log_steeringPartition_convex_comb_le`, `crossEntropy_steeringModel_convex_comb_le`, `extendWeight`, `sInf_crossEntropy_wpoeModel_comp_embedding_le`, `dynamicSteeringModel`, `sInf_crossEntropy_dynamicSteeringModel_le_global`, `exists_laplaceSteeringModel_strict_improvement_and_codingIntervals` |
