# L'Hôpital's Rule is Equivalent to the Least Upper Bound Property

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Grant, Kyle Hambrook, and Alex Rusterholtz, *"L'Hôpital's Rule is
Equivalent to the Least Upper Bound Property"* (`arXiv:2505.23092v1`).

## Formalization Notes

The notes below record two mathematical discrepancies encountered when formalizing Martin Grant,
Kyle Hambrook, and Alex Rusterholtz, *"L'Hôpital's Rule is Equivalent to the Least Upper Bound
Property"* (`arXiv:2505.23092v1`, `L_Hopital_2025_05_27.tex`), together with Lean 4
counterexamples on `ℚ` (and `Lex (LaurentSeries ℝ)`) and the corresponding amended statements and
proofs.

---

### 1. Single-Point vs. Punctured-Neighborhood L'Hôpital's Rule and Step `(c) ⇒ (b)`

- **Compiled source location (`arXiv:2505.23092v1`)**:
  - `L_Hopital_2025_05_27.tex`, Section 2, *L'Hôpital's Rule* (lines 137–140),
  - `L_Hopital_2025_05_27.tex`, Section 3, Main Theorem, item `(b)` (lines 186–194) and proof
    steps `(b) ⇒ (c)` (lines 201–203), `(c) ⇒ (b)` (lines 205–210), and `(b) ⇒ (d)`
    (lines 212–216).
- **Description**:
  In Section 2 (lines 138–140), L'Hôpital's Rule on an ordered field $\mathbb{F}$ is stated as:
  > If $f, g : \mathbb{F} \to \mathbb{F}$ are differentiable at $a$, $g'(a) \neq 0$, and
  > $f(a) = f'(a) = g(a) = 0$, then $\lim_{x \to a} \frac{f(x)}{g(x)} = \frac{f'(a)}{g'(a)}$.

  Under single-point differentiability of $f$ and $g$ at $a$ with $f(a) = g(a) = 0$ and
  $g'(a) \neq 0$, the identity
  $$\frac{f(x)}{g(x)} = \frac{(f(x) - f(a)) / (x - a)}{(g(x) - g(a)) / (x - a)} \quad (x \neq a)$$
  implies $\lim_{x \to a} \frac{f(x)}{g(x)} = \frac{f'(a)}{g'(a)}$ in **every** ordered field
  $\mathbb{F}$ by algebra of limits (even without assuming $f'(a) = 0$). This aligns with the
  observation in Remark (3) (line 175) that the $n = 1$ case of Taylor's Theorem with Peano
  Remainder holds in every ordered field, which is what step `(c) ⇒ (b)` (lines 205–210) invokes.
  Consequently, the verbatim Section 2 statement (`LHopitalRuleVerbatim`) holds on incomplete
  ordered fields such as $\mathbb{Q}$ and $\mathbb{R}((X))$, whereas the Least Upper Bound
  Property, Taylor's Theorem with Peano Remainder, and the Limit of Derivatives Property all fail
  there.

  Conversely, the proofs of `(b) ⇒ (c)` (lines 201–203, where $G(x) = (x - a)^n$ has $G'(a) = 0$
  for $n \ge 2$) and `(b) ⇒ (d)` (lines 212–216, where $F(x) = f(x) - f(a)$ is only known to be
  continuous at $a$ and differentiable on a punctured neighborhood of $a$) rely on the standard
  punctured-neighborhood $0/0$ L'Hôpital's Rule (as in Bartle, Rudin, and Deveau–Teismann).
- **Lean counterexamples**:
  - `Papers.arxiv_2505_23092.lHopitalRuleVerbatim_holds` (`Remarks.lean`) proves that
    `LHopitalRuleVerbatim F` holds in every ordered field `F` equipped with its order topology.
  - `Papers.arxiv_2505_23092.rat_lHopitalRuleVerbatim_counterexample` and
    `Papers.arxiv_2505_23092.rat_not_leastUpperBoundProperty_iff_lHopitalRuleVerbatim`
    (`MainTheorem.lean`) prove on $\mathbb{F} = \mathbb{Q}$ that `LHopitalRuleVerbatim ℚ` holds
    while `LeastUpperBoundProperty ℚ`, `LHopitalRule ℚ`, `TaylorPeanoProperty ℚ`, and
    `LimitOfDerivativesProperty ℚ` are all false, refuting
    `LeastUpperBoundProperty ℚ ↔ LHopitalRuleVerbatim ℚ` (analogously on formal Laurent series via
    `laurentSeries_lHopitalRuleVerbatim_counterexample`).
- **Amended statement and proof**:
  - `Papers.arxiv_2505_23092.LHopitalRule` (`Defs.lean`) states the standard
    punctured-neighborhood $0/0$ L'Hôpital's Rule (shown equivalent in every ordered field to the
    formulation assuming `ContinuousAt f a`, `ContinuousAt g a`, and `f a = g a = 0` in
    `lHopitalRule_iff_continuousAt`).
  - For `(c) ⇒ (b)` under `LHopitalRule`, squaring the locally-constant linear-pinch function
    constructed in Case 1 and Case 2 of Section 3 yields an infinitely differentiable function
    $h = f^2$ with $h(0) = h'(0) = h''(0) = 0$ whose $n = 2$ Peano quotient $h(t)/t^2$ is bounded
    away from $0$, giving `taylorPeanoProperty_imp_leastUpperBoundProperty`
    (`Incompleteness.lean`) and hence `taylorPeanoProperty_imp_lHopitalRule` and the full four-way
    equivalence `leastUpperBoundProperty_tfae` (`MainTheorem.lean`).

---

### 2. Downward Closure in the Proof of Remark (2) (`MVT ⇒ LUBP`)

- **Compiled source location (`arXiv:2505.23092v1`)**:
  - `L_Hopital_2025_05_27.tex`, Section 2, Remark (2) (lines 164–169).
- **Description**:
  To show that the Mean Value Property implies the Least Upper Bound Property, Remark (2) takes a
  non-empty bounded-above subset $A \subseteq \mathbb{F}$ without a least upper bound, picks
  $a \in A$ and an upper bound $b$ of $A$, defines $f : \mathbb{F} \to \mathbb{F}$ as the indicator
  function of $A \cup (-\infty, a)$, and states (line 167) that $A \cup (-\infty, a)$ and its
  complement are both open in $\mathbb{F}$. When $A$ is not downward closed above $a$, neither
  $A \cup (-\infty, a)$ nor its complement need be open in $\mathbb{F}$.
- **Lean counterexample**:
  - `Papers.arxiv_2505_23092.remark2CounterexampleSet` and
    `Papers.arxiv_2505_23092.rat_remark2_union_not_isOpen` (`Remarks.lean`) exhibit
    $A = \{0\} \cup \{q \in \mathbb{Q} : 1 < q \text{ and } q^2 < 2\} \subseteq \mathbb{Q}$ with
    $a = 0 \in A$ and $b = 2 \in \mathrm{upperBounds}(A)$, verifying that $A$ is non-empty, bounded
    above, and has no least upper bound in $\mathbb{Q}$, while neither $A \cup (-\infty, 0)$ nor
    its complement is open in $\mathbb{Q}$.
- **Amended proof**:
  - Replacing $A \cup (-\infty, a)$ by its downward closure
    $U = \{x \in \mathbb{F} : \exists y \in A,\; x < y\}$ ensures that both $U$ and
    $U^c = \mathrm{upperBounds}(A)$ are open in $\mathbb{F}$ with $a \in U$ and $b \notin U$,
    completing the proof of the unaltered equivalence
    `Papers.arxiv_2505_23092.meanValueProperty_imp_leastUpperBoundProperty` and
    `Papers.arxiv_2505_23092.leastUpperBoundProperty_tfae_meanValue_taylorLagrange`
    (`Remarks.lean`).

## Source & Attribution

- **Title**: *L'Hôpital's Rule is Equivalent to the Least Upper Bound Property*
- **Author(s)**: Martin Grant, Kyle Hambrook, Alex Rusterholtz
- **Copyright**: Copyright © 2025 Martin Grant, Kyle Hambrook, Alex Rusterholtz (retained under
  CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.23092 (`arXiv:2505.23092v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, and theorems of `arXiv:2505.23092v1` are formalized in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars and no
unproven conjecture hypotheses. Every paper-specific declaration is placed inside
`namespace Papers.arxiv_2505_23092`.

Because an arbitrary ordered field $\mathbb{F}$ (in particular, a non-Archimedean ordered field)
need not admit an $\mathbb{R}$-valued norm, one-dimensional limits, continuity, first derivatives
(`HasOrderedDerivAt`, `OrderedDifferentiableAt`, `orderedDeriv`), and higher derivatives
(`iteratedOrderedDeriv`, `OrderedDifferentiableAtN`) are formulated directly in the order topology
of $\mathbb{F}$, shown invariant under order-ring isomorphisms $\mathbb{F} \simeq_{+*o} \mathbb{K}$,
and proved equivalent on $\mathbb{R}$ to Mathlib's `HasDerivAt`, `DifferentiableAt`, `deriv`, and
`iteratedDeriv`.

Two compiled-source notes — regarding the single-point vs. punctured-neighborhood statement of
L'Hôpital's Rule in Section 2 (`LHopitalRuleVerbatim` vs. `LHopitalRule`) and the downward closure
used in Remark (2) — are documented with counterexamples on $\mathbb{Q}$ and repaired proofs in
`## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`L_Hopital_2025_05_27.tex`, `arXiv:2505.23092v1`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1 (Introduction, lines 61–93) | `Defs.lean`, `Remarks.lean`, `MainTheorem.lean` | Classic completeness equivalences (Monotone Convergence, IVT, EVT, MVT, Archimedean + Cauchy Completeness), separation of Archimedean and Cauchy Completeness on $\mathbb{Q}$ and $\mathbb{R}((X))$, and the Deveau–Teismann cofinality corollary. |
| Section 2 (Definitions, lines 95–150) | `Defs.lean`, `MainTheorem.lean` | Order-topology $\varepsilon$-$\delta$ characterizations, ordered-field derivatives and iterated derivatives, bridge to $\mathbb{R}$, all named ordered-field properties, and verification on $\mathbb{R}$. |
| Section 2, Remarks (1)–(3) (lines 151–183) | `Remarks.lean` | `ArchimedeanProperty → CountableCofinality`, non-Archimedean formal Laurent series `Lex (LaurentSeries ℝ)` witness, equivalence of LUBP, MVT, and Taylor–Lagrange, and the $n = 1$ cases of Taylor–Lagrange and Taylor–Peano. |
| Section 3 (Main Result, lines 184–325) | `Remarks.lean`, `Incompleteness.lean`, `MainTheorem.lean` | Forward implications `(a) ⇒ (b)`, `(b) ⇒ (c)`, `(b) ⇒ (d)`; Case 1 (Archimedean incomplete embedding into $\mathbb{R}$) and Case 2 (non-Archimedean `ArchimedeanClass` partition) proving `(d) ⇒ (a)` and `(c) ⇒ (a)`; full four-way (`leastUpperBoundProperty_tfae`) and ten-way (`leastUpperBoundProperty_tfae_extended`) equivalences; and polynomial benchmarks on $\mathbb{R}$. |
| Umbrella export | `Papers/arxiv_2505_23092.lean` | Re-exports `Defs`, `Remarks`, `Incompleteness`, and `MainTheorem`. |

## Key Lean Declarations (`namespace Papers.arxiv_2505_23092`)

- **Ordered-field calculus & properties (`Defs.lean`)**:
  `HasOrderedDerivAt`, `OrderedDifferentiableAt`, `orderedDeriv`, `iteratedOrderedDeriv`,
  `OrderedDifferentiableAtN`, `LeastUpperBoundProperty`, `ArchimedeanProperty`,
  `CountableCofinality`, `MeanValueProperty`, `TaylorLagrangeProperty`, `TaylorPeanoProperty`,
  `LHopitalRule`, `lHopitalRule_iff_continuousAt`, `LHopitalRuleVerbatim`,
  `LimitOfDerivativesProperty`.
- **Remarks & forward implications (`Remarks.lean`)**:
  `archimedeanProperty_imp_countableCofinality`,
  `laurentSeries_countableCofinality_and_not_archimedeanProperty`,
  `laurentSeries_cauchyCompleteProperty_and_not_leastUpperBoundProperty`,
  `leastUpperBoundProperty_tfae_meanValue_taylorLagrange`, `taylorPeano_one`,
  `leastUpperBoundProperty_imp_lHopitalRule`, `lHopitalRule_imp_taylorPeanoProperty`,
  `lHopitalRule_imp_limitOfDerivativesProperty`, `lHopitalRuleVerbatim_holds`,
  `rat_remark2_union_not_isOpen`.
- **Incompleteness constructions (`Incompleteness.lean`)**:
  `IsInfinitesimalRel`, `IsArchimedeanEquiv`, `isOpen_archimedeanClass_of_ne_zero`,
  `not_limitOfDerivativesProperty_of_archimedean_not_lub`,
  `not_limitOfDerivativesProperty_of_not_archimedeanProperty`,
  `limitOfDerivativesProperty_imp_leastUpperBoundProperty`,
  `taylorPeanoProperty_imp_leastUpperBoundProperty`.
- **Main theorem, real benchmarks & separation (`MainTheorem.lean`)**:
  `leastUpperBoundProperty_tfae`, `leastUpperBoundProperty_iff_lHopitalRule`,
  `leastUpperBoundProperty_iff_taylorPeanoProperty`,
  `leastUpperBoundProperty_iff_limitOfDerivativesProperty`, `leastUpperBoundProperty_tfae_extended`,
  `rat_lHopitalRuleVerbatim_counterexample`, `real_lHopitalRule_cubic_over_sq_example`,
  `real_taylorPeano_cubic_at_one_example`, `real_limitOfDerivatives_sq_at_one_example`.
