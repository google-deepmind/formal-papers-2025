# Bounds on Elliptic Sombor and Euler Sombor Indices of Join and Corona Product of Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Bishal Sonar and Ravi Srivastava,
*"Bounds on Elliptic Sombor and Euler Sombor indices of join and corona product of graphs"*
(`arXiv:2502.06277`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source
`main.tex` (`arXiv:2502.06277`).

### 1. Proposition 3.2 (`main.tex`, lines 126–128)

- **Printed statement**: For $r_1$-regular $G_1$ and $r_2$-regular $G_2$,
  $$ESO(G_1 + G_2) = 2\sqrt{2}\,m_1(r_1 + n_2)^2 + 2\sqrt{2}\,m_2(r_2 + n_1)^2 + n_1 n_2(r_1 + r_2 + n_1 + n_2).$$
- **Note**: The cross-edge term omits the Euclidean-norm radical factor
  $\{(r_1 + n_2)^2 + (r_2 + n_1)^2\}^{1/2}$ from Theorem 3.1.
- **Counterexample**: Taking $G_1 = K_2$ and $G_2 = K_2$ ($n_1 = n_2 = 2$, $m_1 = m_2 = 1$,
  $r_1 = r_2 = 1$), the true value is $ESO(K_2 + K_2) = 108\sqrt{2}$, whereas the printed formula
  gives $36\sqrt{2} + 24$. Formalized in
  `Papers.arxiv_2502_06277.not_prop_after_thm1_printed` (`Join.lean`).
- **Formalized statement**: `Papers.arxiv_2502_06277.ellipticSomborIndex_join_eq_of_isRegularOfDegree`
  includes the factor $\sqrt{(r_1 + n_2)^2 + (r_2 + n_1)^2}$.

### 2. Theorem 3.3 (`main.tex`, lines 134–138)

- **Printed statement**: Both $\alpha_1$ and $\alpha_2$ write $\sqrt{3}\,n_1 m_2(\delta_{G_2} + 1)$
  (resp. $\Delta_{G_2} + 1$) and use $(\delta_{G_2} + 1)$ (resp. $\Delta_{G_2} + 1$) inside the
  cross-term radical, matching the corona product rather than the join $G_1 + G_2$ (whereas line
  147 in the proof derives the join expression with $m_2(\Delta_{G_2} + n_1)$ and
  $(\Delta_{G_2} + n_1)$).
- **Counterexamples**:
  - **Upper bound**: For $G_1 = K_2$ and $G_2 = K_2$, $EU(K_2 + K_2) = 18\sqrt{3}$, whereas the
    printed upper bound $\alpha_2$ evaluates to $7\sqrt{3} + 4\sqrt{19} < 18\sqrt{3}$
    ($16 \cdot 19 = 304 < 363 = 121 \cdot 3$). Formalized in
    `Papers.arxiv_2502_06277.not_thm2_printed_upper` (`Join.lean`).
  - **Lower bound**: For $G_1 = K_2$ and $G_2 = K_3$, $EU(K_2 + K_3) = 40\sqrt{3}$, whereas the
    printed lower bound $\alpha_1$ evaluates to $22\sqrt{3} + 6\sqrt{37} > 40\sqrt{3}$
    ($18\sqrt{3} = 6\sqrt{27} < 6\sqrt{37}$). Formalized in
    `Papers.arxiv_2502_06277.not_thm2_printed_lower` (`Join.lean`).
- **Amended statements**: `Papers.arxiv_2502_06277.le_eulerSomborIndex_join`,
  `Papers.arxiv_2502_06277.eulerSomborIndex_join_le`, and
  `Papers.arxiv_2502_06277.eulerSomborIndex_join_bounds` use $\sqrt{3}\,m_2(\delta_{G_2} + n_1)$
  and $(\delta_{G_2} + n_1)$ (and symmetrically $\Delta_{G_2} + n_1$).

### 3. Proposition 3.4 (`main.tex`, lines 155–157)

- **Printed statement**: States the formula
  $$EU(G_1 \circ G_2) = \sqrt{3}\,m_1(r_1 + n_2) + \sqrt{3}\,m_2(r_2 + n_1) + n_1 n_2\{(r_1 + n_2)^2 + (r_2 + n_1)^2 + (r_1 + n_2)(r_2 + n_1)\}^{1/2}.$$
- **Note**: The left-hand side writes the corona product $G_1 \circ G_2$ instead of the
  join $G_1 + G_2$ (the right-hand side is the join formula from line 147).
- **Counterexample**: For $G_1 = K_2$ and $G_2 = K_2$, $EU(K_2 \circ K_2) = 7\sqrt{3} + 4\sqrt{19}$,
  whereas the right-hand side evaluates to $18\sqrt{3}$. Formalized in
  `Papers.arxiv_2502_06277.not_prop_after_thm2_printed` (`Join.lean`).
- **Formalized statement**: `Papers.arxiv_2502_06277.eulerSomborIndex_join_eq_of_isRegularOfDegree`
  states the identity for `G₁.join G₂`.

### 4. Proposition 3.6 (`main.tex`, lines 185–187)

- **Printed statement**: For $r_1$-regular $G_1$ and $r_2$-regular $G_2$,
  $$ESO(G_1 \circ G_2) = 2\sqrt{2}\,m_1(r_1 + n_2)^2 + 2\sqrt{2}\,n_1 m_2(r_2 + 1)^2 + n_1 n_2(r_1 + r_2 + 1 + n_2).$$
- **Note**: The spoke-edge term omits the radical factor
  $\{(r_1 + n_2)^2 + (r_2 + 1)^2\}^{1/2}$ from Theorem 3.5.
- **Counterexample**: For $G_1 = K_2$ and $G_2 = K_2$, $ESO(K_2 \circ K_2) = 34\sqrt{2} + 20\sqrt{13}$,
  whereas the printed formula gives $34\sqrt{2} + 20$. Formalized in
  `Papers.arxiv_2502_06277.not_prop_after_thm3_printed` (`Corona.lean`).
- **Formalized statement**:
  `Papers.arxiv_2502_06277.ellipticSomborIndex_corona_eq_of_isRegularOfDegree` includes the factor
  $\sqrt{(r_1 + n_2)^2 + (r_2 + 1)^2}$.

### Proof-Text Notes

- In the proof of Theorem 3.1 (`main.tex`, lines 116–117), the second and third sums
  print `+ 1` where the join uses `+ n_1`, and line 122 prints `\Delta_{G_2}` in place of
  `\delta_{G_2}`; the statement of Theorem 3.1 itself (`main.tex`, lines 106–110) is unaffected and
  holds as stated.
- In the proof of Theorem 3.3 (`main.tex`, lines 150–151), the concluding lines print
  `(\Delta_{G_2} + 1)` and `(\delta_{G_2} + 1)` in the cross-term product, whereas line 147 has
  the correct `(\Delta_{G_2} + n_1)`.

## Source & Attribution

- **Title**: *Bounds on Elliptic Sombor and Euler Sombor indices of join and corona product of graphs*
- **Author(s)**: Bishal Sonar, Ravi Srivastava
- **Copyright**: Copyright © 2025 Bishal Sonar, Ravi Srivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06277 (`arXiv:2502.06277v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All four main degree-bound theorems and all four regular-graph propositions in Section 3 of
`main.tex` are formalized on finite `SimpleGraph` carriers using
`SimpleGraph.join`, `SimpleGraph.corona`, and `SimpleGraph.edgeDegreeSum`. Four printed
statement discrepancies in `arXiv:2502.06277` are documented, disproved by explicit Lean
counterexamples on connected regular graphs, and repaired in the formalized statements (see
`## Formalization Notes`). Joint non-vacuity and strict separation of the upper and lower
bounds are verified on connected non-regular graphs (`pathGraph 3` with `⊤ : SimpleGraph (Fin 2)`).

## Module Map

| Source section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries: $ESO(G)$, $EU(G)$, join/corona edge sums) | [`Defs.lean`](Papers/arxiv_2502_06277/Defs.lean) | `ellipticSomborWeight`, `eulerSomborWeight`, `ellipticSomborIndex`, `eulerSomborIndex`, `degree_corona_inl`, `edgeDegreeSum_join`, `edgeDegreeSum_corona` |
| Section 3, Theorem 3.1 & Prop. 3.2; Theorem 3.3 & Prop. 3.4 (Join bounds & regular formulas) | [`Join.lean`](Papers/arxiv_2502_06277/Join.lean) | `ellipticSomborIndex_join_bounds`, `ellipticSomborIndex_join_eq_of_isRegularOfDegree`, `eulerSomborIndex_join_bounds`, `eulerSomborIndex_join_eq_of_isRegularOfDegree`, `not_prop_after_thm1_printed`, `not_thm2_printed_upper`, `not_thm2_printed_lower`, `not_prop_after_thm2_printed`, strict witnesses |
| Section 3, Theorem 3.5 & Prop. 3.6; Theorem 3.7 & Prop. 3.8 (Corona bounds & regular formulas) | [`Corona.lean`](Papers/arxiv_2502_06277/Corona.lean) | `ellipticSomborIndex_corona_bounds`, `ellipticSomborIndex_corona_eq_of_isRegularOfDegree`, `eulerSomborIndex_corona_bounds`, `eulerSomborIndex_corona_eq_of_isRegularOfDegree`, `not_prop_after_thm3_printed`, strict witnesses |
| Umbrella re-export | [`../arxiv_2502_06277.lean`](Papers/arxiv_2502_06277/) | Publicly exports `Defs`, `Join`, and `Corona` under `Papers.arxiv_2502_06277` |
