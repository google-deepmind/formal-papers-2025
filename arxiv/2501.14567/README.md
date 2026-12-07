# A Countable Boolean Algebra that is Reichenbach's Common Cause Complete

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dominika Burešová, *"A countable Boolean algebra that is Reichenbach's
common cause complete"* (`arXiv:2501.14567v1`), organized under the root namespace
`Papers.arxiv_2501_14567`.

## Formalization Notes

The following three localized discrepancies were identified when formalizing Dominika Burešová,
*A countable Boolean algebra that is Reichenbach's common cause complete* (`arXiv:2501.14567v1`,
`main.tex`). Each item below is accompanied by a compiling
counterexample in the formalization satisfying all standing assumptions of the source paper,
together with the amended formulation verified under standard Lean axioms.

---

### 1. Distinctness in Proposition 3.4 for comparable events ($a < b$)

- **Source location**: `arXiv:2501.14567v1`, `main.tex`,
  Section 3, Proposition 3.4 (lines 193–212).
- **Note**: Proposition 3.4 asserts that if $\mathrm{cov}_p(a, b) > 0$, $c \le a \land b$,
  and
  $$p(c) = \frac{p(a \land b) - p(a)p(b)}{1 + p(a \land b) - p(a) - p(b)},$$
  then $c$ is a common cause of $a, b$. The proof verifies the four probabilistic conditions
  `(RCCP1)`–`(RCCP4)`, which indeed follow unconditionally when $0 < \mathrm{cov}_p(a, b)$,
  $c \le a \land b$, and $p(c)$ equals the Reichenbach target
  (`Papers.arxiv_2501_14567.condProb_reichenbach_of_le_inf_of_map_eq` in `CommonCause.lean`).
  However, Definition 2.2 requires $a, b, c$ to be pairwise distinct. When $a < b$ (or $b < a$)
  under a strictly positive measure, $p(a \land b) = p(a)$, the target value equals $p(a)$, and
  $c \le a \land b = a$ forces $c = a$
  (`Papers.arxiv_2501_14567.lt_and_lt_of_isCommonCause_of_le_of_strictPos` in `CommonCause.lean`).
- **Counterexample**: `Papers.arxiv_2501_14567.not_isCommonCause_quarterInterval_halfInterval` in
  `Completeness.lean` proves on `(ratIntervalSubalgebra, ratIntervalProb)` that
  `quarterInterval` $= (0, 1/4]$ and `halfInterval` $= (0, 1/2]$ satisfy
  `quarterInterval ≠ halfInterval`, `0 < ratIntervalProb.cov quarterInterval halfInterval`,
  `quarterInterval ≤ quarterInterval ⊓ halfInterval`, and
  `ratIntervalProb quarterInterval = reichenbachTarget ratIntervalProb quarterInterval halfInterval = 1 / 4`,
  yet neither `quarterInterval` nor any `c ≤ quarterInterval ⊓ halfInterval` is a Reichenbach
  common cause of `quarterInterval` and `halfInterval`.
- **Amended statements**:
  - Under $a \neq b$, $c \neq a$, $c \neq b$ (or automatically when $p(a \land b) < p(a)$ and
    $p(a \land b) < p(b)$, which holds for all incomparable pairs under a strictly positive
    measure), the sub-intersection witness $c \le a \land b$ is a Reichenbach common cause
    (`isCommonCause_of_le_inf_of_map_eq`, `isCommonCause_of_le_inf_of_map_inf_lt` in
    `CommonCause.lean`).
  - For comparable events $a \le b$ with $\mathrm{cov}_p(a, b) > 0$, any strictly intermediate
    event $a \le c \le b$ with $p(a) < p(c) < p(b)$ (equivalently $a < c < b$ under strict
    positivity, such as `threeEighthsInterval` $= (0, 3/8]$ above) is a Reichenbach common cause
    (`isCommonCause_of_le_of_le_of_map_lt`, `isCommonCause_of_lt_of_lt_of_strictPos` in
    `CommonCause.lean`).

---

### 2. Strict positivity in the finite Boolean algebra and finite quantum-logic remarks

- **Source location**: `arXiv:2501.14567v1`, `main.tex`,
  Section 3, line 217 (Boolean case) and line 231 (quantum-logic case).
- **Note**: Both remarks state unconditionally that finite Boolean algebras and finite
  quantum logics can be only trivially common cause complete. Without requiring strict positivity
  ($p(a) = 0 \implies a = \bot$), atoms of positive probability can be split by adding
  measure-zero elements so that distinct positively correlated events share common causes differing
  from them by null elements.
- **Counterexamples**:
  - **Boolean case**: `Papers.arxiv_2501_14567.finFourSplitProb_isNontriviallyCommonCauseComplete`
    in `FiniteObstruction.lean` proves that the 16-element finite Boolean algebra `Set (Fin 4)`
    with probability weights $(1/2, 1/2, 0, 0)$ is nontrivially common cause complete (since
    `finFourSplitProb` is not strictly positive, `not_isStrictlyPositive_finFourSplitProb`).
  - **Non-Boolean quantum-logic case**:
    `Papers.arxiv_2501_14567.finFourSplitProb_quantum_nontriviallyCCC` in
    `QuantumCommonCause.lean` (16-element Boolean case) and
    `Papers.arxiv_2501_14567.finiteNonBooleanQuantumProb_nontriviallyCCC` in
    `HorizontalSumQuantumLogic.lean` (finite non-Boolean horizontal sum of two copies of
    `Set (Fin 4)`) witness nontrivial quantum common cause completeness on finite orthomodular
    lattices when strict positivity fails.
- **Amended statements**:
  - Under strict positivity (`p.IsStrictlyPositive` / `m.IsStrictlyPositive`), every finite
    common cause complete Boolean algebra or orthomodular lattice is trivially common cause
    complete (`not_isNontriviallyCommonCauseComplete_of_finite_of_strictPos` in
    `FiniteObstruction.lean`, `not_isQuantumNontriviallyCommonCauseComplete_of_finite_of_strictPos`
    in `QuantumCommonCause.lean`).
  - Passing to the quotient Boolean algebra modulo the measure-zero ideal `nullIdeal p` restores
    strict positivity unconditionally and rules out nontrivial common cause completeness for every
    finitely additive probability measure on a finite Boolean algebra
    (`quotientProbMeasure_not_isNontriviallyCommonCauseComplete_of_finite` in
    `FiniteObstruction.lean`).

---

### 3. Inequality direction $c \le a \lor b$ versus $c \le a \land b$ in Construction 3.6

- **Source location**: `arXiv:2501.14567v1`, `main.tex`,
  Section 3, Construction 3.6 (line 223).
- **Note**: After observing that the Reichenbach target satisfies $0 < v \le p(a \land b)$,
  Construction 3.6 states: *"there is an element $c$ such that $c \le a \lor b$ and $p(c) = v$"*.
  The upper bound $c \le a \lor b$ is a typographical slip for $c \le a \land b$: choosing $c \le
  a \lor b$ of probability $v$ need not even satisfy positive statistical relevance `(RCCP3)` or
  `(RCCP4)`.
- **Counterexample**: `Papers.arxiv_2501_14567.not_isCommonCause_secondQuarterInterval` in
  `Completeness.lean` proves on `(ratIntervalSubalgebra, ratIntervalProb)` that
  `secondQuarterInterval` $= (1/4, 1/2]$ satisfies
  `secondQuarterInterval ≤ quarterInterval ⊔ halfInterval` and has exact target probability
  `ratIntervalProb secondQuarterInterval = reichenbachTarget ratIntervalProb quarterInterval halfInterval = 1 / 4`,
  yet is disjoint from `quarterInterval`, giving
  `ratIntervalProb.condProb quarterInterval secondQuarterInterval = 0 ≤ ratIntervalProb.condProb quarterInterval secondQuarterIntervalᶜ`
  and violating `(RCCP3)`.
- **Amended construction**: Choosing $c \le a \land b$ with $p(c) = v$ for incomparable pairs
  (via `exists_le_and_intervalProb_eq` in `IntervalAlgebra.lean`), together with a strictly
  intermediate element $a < c < b$ or $b < c < a$ for comparable pairs, proves Proposition 3.5 for
  every subfield $K \subseteq \mathbb{R}$ (`intervalProb_isCommonCauseComplete` and
  `exists_countable_nonSigmaComplete_nontriviallyCommonCauseComplete` in `Completeness.lean`).

## Source & Attribution

- **Title**: *A countable Boolean algebra that is Reichenbach's common cause complete*
- **Author(s)**: Dominika Burešová
- **Copyright**: Copyright © 2025 Dominika Burešová (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14567 (`arXiv:2501.14567v1`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Faithfulness & boundary clarifications**: All definitions, constructions, propositions, and
  remarks in `main.tex` (`arXiv:2501.14567v1`) are formalized in
  `Papers/arxiv_2501_14567/`, with three localized boundary/typographical clarifications recorded
  and witnessed by compiling counterexamples in `## Formalization Notes` (comparable
  events $a < b$ in Proposition 3.4, strict positivity in the finite Boolean and quantum-logic
  obstructions, and $c \le a \land b$ in place of $c \le a \lor b$ in Construction 3.6).
- **Reusable library foundations**: Abstract finitely additive probability measures, strict
  positivity, conditional probability, covariance, and Reichenbach's covariance factorization on
  Boolean algebras reside in `PaperLib.Order.BooleanAlgebra.Probability`, alongside
  `PaperLib.Order.BooleanAlgebra.Quotient`, `PaperLib.Order.BooleanAlgebra.FreeAtomless`,
  `PaperLib.Order.Lattice.InvolutionKleeneLattice`, and
  `PaperLib.Order.Lattice.OrthomodularSum`.

## Repository Layout

- `Papers/arxiv_2501_14567/CommonCause.lean`: Definitions of `IsCommonCause`,
  `IsCommonCauseComplete`, `IsTriviallyCommonCauseComplete`, `IsNontriviallyCommonCauseComplete`,
  covariance positivity (`IsCommonCause.cov_pos`), sub-intersection criteria (Proposition 3.1),
  Reichenbach target bounds (Proposition 3.2), screening-off and common-cause criteria for
  incomparable and comparable pairs (Proposition 3.4 and companions).
- `Papers/arxiv_2501_14567/FiniteObstruction.lean`: Impossibility of nontrivial common cause
  completeness on finite Boolean algebras under strict positivity
  (`not_isNontriviallyCommonCauseComplete_of_finite_of_strictPos`), null-ideal quotient reduction
  (`quotientProbMeasure_not_isNontriviallyCommonCauseComplete_of_finite`), and the 16-element
  non-strictly-positive sharpness counterexample (`finFourSplitProb`).
- `Papers/arxiv_2501_14567/IntervalAlgebra.lean`: Subfield half-open interval Boolean subalgebras
  `intervalSubalgebra K` on `(0, 1]`, restricted Lebesgue probability `intervalProb K`, `K`-Darboux
  divisibility (`exists_le_and_intervalProb_eq`), strict positivity, and atomlessness.
- `Papers/arxiv_2501_14567/IntervalCardinality.lean`: Rational specialization
  `ratIntervalSubalgebra`, countability, infinitude, failure of `σ`-completeness
  (`not_exists_countable_isLUB_ratIntervalSubalgebra`), and construction of proper uncountable dense
  subfields of `ℝ` via transcendence bases (`exists_proper_uncountable_dense_subfield_real`).
- `Papers/arxiv_2501_14567/Completeness.lean`: Proof of nontrivial common cause completeness of
  `(intervalSubalgebra K, intervalProb K)` for every subfield `K : Subfield ℝ`, countable and
  proper-dense-subfield uncountable existence theorems (Proposition 3.5 / Construction 3.6 and
  Section 3 remarks), and explicit interval counterexamples illustrating the Proposition 3.4 and
  Construction 3.6 edge cases.
- `Papers/arxiv_2501_14567/QuantumLogic.lean`: Orthomodular compatibility calculus (`Commutes`,
  Foulis–Holland distributivity `commutes_inf_sup_eq`) and finitely additive probability states
  `OrthoProbMeasure` with canonical Boolean embedding `toOrthoProbMeasure`.
- `Papers/arxiv_2501_14567/QuantumCommonCause.lean`: Quantum common causes (`IsQuantumCommonCause`,
  `IsQuantumCommonCauseComplete`, `IsQuantumNontriviallyCommonCauseComplete`) and the finite
  quantum-logic obstruction under strict positivity
  (`not_isQuantumNontriviallyCommonCauseComplete_of_finite_of_strictPos`).
- `Papers/arxiv_2501_14567/HorizontalSumQuantumLogic.lean`: Glued probability states on horizontal
  sums `HorizontalSum L`, non-Boolean finite non-strictly-positive sharpness witness
  (`finiteNonBooleanQuantumProb_nontriviallyCCC`), countable non-Boolean strictly positive CCC
  quantum logic (`exists_countable_nonBoolean_quantumLogic_ccc`), and strictly positive non-Boolean
  CCC quantum logics of every infinite cardinality (`exists_quantumLogic_ccc_card_eq`,
  `exists_quantumLogic_ccc_card_ge`).
- `## Formalization Notes`: Verified formalization notes and counterexamples.
