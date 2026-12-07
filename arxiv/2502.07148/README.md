# Expressing Entropy and Cross-Entropy in Expansions of Common Meadows

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan A Bergstra and John V Tucker, *Expressing entropy and cross-entropy in expansions of common meadows* (`arXiv:2502.07148v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 8.3, Example 8.1 (`main.tex`, line 1095) — Sign in cross-entropy evaluation over $\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}, \log_2}$**:
   - **Compiled source statement**: For probability mass functions $P, Q$ with $P(x) = \tfrac{1}{2}$ and $Q(x) = 0$ for some $x \in V$, Example 8.1 writes:
     $$-P(x) \cdot \log_2 Q(x) = -\frac{1}{2} \cdot \log_2 0 = -\frac{1}{2} \cdot (-\infty_{\mathsf{cmp}}) = -\infty_{\mathsf{cmp}}.$$
   - **Note**: Under the defining equations of $\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}, \log_2}$ in the same subsection ($\log_2 0 = -\infty_{\mathsf{cmp}}$ on line 1080, $a < 0 \to \infty_{\mathsf{cmp}} \cdot a = -\infty_{\mathsf{cmp}}$ on line 1054, and $-(-\infty_{\mathsf{cmp}}) = \infty_{\mathsf{cmp}}$ from $-\infty_{\mathsf{cmp}}$ being the negative counterpart of $\infty_{\mathsf{cmp}}$), multiplying $-\tfrac{1}{2} < 0$ by $-\infty_{\mathsf{cmp}}$ yields $+\infty_{\mathsf{cmp}}$ rather than $-\infty_{\mathsf{cmp}}$.
   - **Formalization & counterexample**: In `Papers/arxiv-2502.07148/SignedInfinityAndBayes.lean`, `SignedCommonMeadow.crossEntropy_term_half_zero_ne_negInf` proves that $-P(x) \cdot \log_2 Q(x) \neq -\infty_{\mathsf{cmp}}$ whenever $P(x) = \tfrac{1}{2}$ and $Q(x) = 0$, and `SignedCommonMeadow.crossEntropy_term_half_zero` proves the corrected identity $-P(x) \cdot \log_2 Q(x) = \infty_{\mathsf{cmp}}$.

2. **Section 5.3, Proof of Proposition 5.3 (`main.tex`, lines 679 and 687) — Typographical self-reference in auxiliary proof terms**:
   - **Compiled source proof**: Line 679 defines the auxiliary terms $t_1, \dots, t_n$ in the proof of Proposition 5.3 by $t_1 =_{\mathsf{syn}} c_1$ and $t_{i+1} =_{\mathsf{syn}} f(\alpha(c_{i+1})) \cdot t_{i+1} + (1 - f(\alpha(c_{i+1}))) \cdot t_i$, and line 687 prints $\mathsf{s}^2(P(c_i)) = 1$ in the branch $P(c_i) = 0$.
   - **Note**: The right-hand side of $t_{i+1}$ refers to $t_{i+1}$ itself rather than $\alpha(c_{i+1})$ (and starts from $c_1$, which may be $0 \in V$, rather than $\alpha(c_1)$), while for $P(c_i) = 0$ one has $\mathsf{s}^2(P(c_i)) = 0$. Proposition 5.3 itself holds unconditionally.
   - **Formalization**: `Papers/arxiv-2502.07148/TermDefinability.lean` proves Proposition 5.3 (`allowsEntropyExpr_signSq`, via `allowsCrossEntropyExpr_signSq`) using the well-founded recurrence $t_0 = \alpha(c_0)$ and $t_{k+1} = \mathsf{s}^2(\alpha(c_{k+1})) \cdot \alpha(c_{k+1}) + (1 - \mathsf{s}^2(\alpha(c_{k+1}))) \cdot t_k$.

## Source & Attribution

- **Title**: *Expressing entropy and cross-entropy in expansions of common meadows*
- **Author(s)**: Jan A Bergstra, John V Tucker
- **Copyright**: Copyright © 2025 Jan A Bergstra, John V Tucker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07148 (`arXiv:2502.07148v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, algebraic constructions, term-definability theorems, fracterm-flattening results, signed-infinity extensions, and conditional-probability statements in `arXiv:2502.07148v1` under standard Lean axioms:

- **Common Meadows & Auxiliary Operators (`Papers.arxiv_2502_07148.CommonMeadow`)**:
  - Common meadow $K_\bot = K \cup \{\bot\}$ (`CommonMeadow K := Option K`) over a field $K$ with absorptive default peripheral value $\bot = 1 / 0$ and equational meadow laws (Section 2).
  - Totalized binary logarithm `meadowLog2` on $\mathbb{R}_\bot$ ($\log_2 x = \bot$ for $x \le 0$), ternary conditional operator $x \lhd y \rhd z$ (`condOp`), left-sequential multiplication $x \leftmult y = (x \cdot y) \lhd x \rhd 0$ (`leftSeqMul`), sign operator $\mathsf{s}(x)$ (`meadowSign`) and $\mathsf{s}^2(x)$ (`meadowSignSq`), and the two-variable operator $f(x, y) = x \leftmult (\log_2(y^2)/2) + 0 \cdot y$ (`logSqAux`) with its $\mathsf{s}^2$-form (Sections 3.2, 5.3, and 6).
- **Information Measures & Divergences (`Papers.arxiv_2502_07148.EntropyExpressions`)**:
  - Discrete base-2 Shannon entropy, cross-entropy, Kullback–Leibler divergence, and Jensen–Shannon divergence on `PMF V`, bridged to `InformationTheory.pmfShannonEntropyReal`, `InformationTheory.pmfCrossEntropy`, `InformationTheory.klDiv`, and `InformationTheory.jensenShannonDiv`.
  - Uniform algebraic representations $H(P) = \sum_{x \in V} P(x) \leftmult \log_2(1 / P(x)) = -\sum_{x \in V} P(x) \leftmult \log_2 P(x)$ and $H(P, Q) = \sum_{x \in V} P(x) \leftmult \log_2(1 / Q(x)) = -\sum_{x \in V} P(x) \leftmult \log_2 Q(x)$ in $\mathbb{R}_{\bot, \log_2, \leftmult}$ (Proposition 3.1), peripheral cross-entropy witnesses (`crossEntropy_eq_bot_of_half_zero`, Example 3.2), sequential expected values $\overline{E}_P^V(F)$, non-$\bot$ totality of Jensen–Shannon divergence (`meadowJSDiv_ne_bot`, Section 6.1), and comparison with Suppes–Ono totalized division and logarithm (Section 8.2).
- **Term Definability & Expressivity (`Papers.arxiv_2502_07148.TermDefinability`)**:
  - Finitary generalized sums (`finitarySum`, Definition 3.1) and expansion term definability (`AllowsEntropyExpr`, `AllowsCrossEntropyExpr`, Definitions 5.1–5.2).
  - Incompleteness of $\mathbb{R}_{\bot, \log_2}$ for entropy on sample spaces of size $n = 2$ (`not_allowsEntropyExpr_base_two`, Section 1.2 Theorem and Proposition 4.1).
  - Positive expressivity of $\mathbb{R}_{\bot, \log_2, x \leftmult \log_2 x}$ for entropy (`allowsEntropyExpr_mulLog2`, Proposition 5.1) and negative expressivity of $\mathbb{R}_{\bot, \log_2, x \leftmult x}$ for cross-entropy at $n = 2$ (`not_allowsCrossEntropyExpr_mulSelf_two`, Proposition 5.2).
  - Positive expressivity of $\mathbb{R}_{\bot, \log_2, \mathsf{s}^2}$ for both entropy and cross-entropy at all finite sizes (`allowsEntropyExpr_signSq`, `allowsCrossEntropyExpr_signSq`, Propositions 5.3–5.4), non-definability of $\leftmult$ over $\mathbb{R}_{\bot, \log_2, \mathsf{s}^2}$ (`not_termDefinable_leftSeqMul_in_signSqLog`, Lemma 5.1), and positive expressivity of $\mathbb{R}_{\bot, \log_2, f}$ (`allowsCrossEntropyExpr_logSqAux`, `allowsEntropyExpr_logSqAux`, Proposition 6.1).
- **Fracterm Flattening (`Papers.arxiv_2502_07148.FractermFlattening`)**:
  - Fracterm flattening in $\mathbb{R}_\bot$ (`commonMeadow_fracterm_flattening`, Theorem 7.1), in $\mathbb{R}_{\bot, x \lhd y \rhd z}$ (`condOpMeadow_fracterm_flattening`, Proposition 7.1), in $\mathbb{R}_{\bot, x \lhd y \rhd z, \log_2}$ (`condOpLogMeadow_fracterm_flattening`, Lemma 7.1), and in $\mathbb{R}_{\bot, \log_2, \mathsf{s}^2}$ (`signSqLogMeadow_fracterm_flattening`, Proposition 7.3), together with the proof that fracterm flattening fails in $\mathbb{R}_{\bot, \leftmult}$ (`not_fracterm_flattening_leftSeqMul`, Proposition 7.2).
- **Signed Infinities & Bayes–Price Theorem (`Papers.arxiv_2502_07148.SignedInfinityAndBayes`)**:
  - Infinite peripheral axioms (`IsInfinitePeripheral`, Section 8.2), the signed common meadow $\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}}$ (`SignedCommonMeadow`, Section 8.3), loss of distributivity (`SignedCommonMeadow.distributivity_fails`, Lemma 8.1), preservation of fracterm flattening (`SignedCommonMeadow.fracterm_flattening`), failure of $\log_2(1/0) = -\log_2 0$ (`SignedCommonMeadow.log2_div_zero_ne_neg_log2_zero`, Lemma 8.2), Example 8.1, and the Bayes–Price theorem in $\mathbb{R}_\bot$ (`BooleanProbFunction.bayes_price_of_ne_zero_or_eq_zero`, Proposition 8.1).

Two minor typographical discrepancies in `arXiv:2502.07148v1` (a sign typo in Example 8.1 and a self-referential typo in the proof recurrence of Proposition 5.3) are documented with formal counterexamples and repairs in `## Formalization Notes`.
