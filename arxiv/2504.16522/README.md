# Formalization of *On Bell numbers of type $D$* (`arXiv:2504.16522v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Hasan Arslan, Nazmiye Alemdar,
Mariam Zaarour, and Hüseyin Altındiş, *On Bell numbers of type $D$* (`arXiv:2504.16522v1`,
2025-04-23), built on canonical `Mathlib` and `PaperLib` carriers.

## Formalization Notes

1. **Section 2, proof of Theorem 2.4, `main.tex`
   lines 312 and 315 (`arXiv:2504.16522v1`)**:
   - **Compiled statement**: Line 311 writes
     $$D'(x) = B(x) - e^{\frac{e^{2x} - 1}{2}} + e^{2x} D(x),$$
     which is accurate, whereas the next display on line 312 substitutes $B(x) = e^{\frac{e^{2x} - 1}{2} + x}$
     and writes $+ e^{\frac{e^{2x} - 1}{2}}$ in place of $- e^{\frac{e^{2x} - 1}{2}}$:
     $$D'(x) = e^{\frac{e^{2x} - 1}{2} + x} + e^{\frac{e^{2x} - 1}{2}} + e^{2x} D(x),$$
     and line 315 repeats the same `+`-sign ODE when stating the initial value problem
     $$D'(x) = e^{\frac{e^{2x} - 1}{2} + x} + e^{\frac{e^{2x} - 1}{2}} + e^{2x} D(x), \qquad D(0) = 1.$$
   - **Formalization note**: The theorem statement itself ($D(x) = e^{\frac{e^{2x} - 1}{2}} (e^x - x)$)
     is unaffected and holds unconditionally. However, with the `+` sign of lines 312 and 315,
     $D(x) = e^{\frac{e^{2x} - 1}{2}} (e^x - x)$ does not satisfy the ODE (at $x = 0$,
     $D'(0) = D(1) = 1 \ne 3$), while the unique differentiable solution to the `+`-sign initial
     value problem is $y_+(x) = e^{\frac{e^{2x} - 1}{2}} (e^x + x)$, which has $y_+'(0) = 3 \ne D(1)$.
     See `Papers.arxiv_2504_16522.erratum_plus_ode_counterexample` in
     [`GeneratingFunction.lean`](Papers/arxiv_2504_16522/GeneratingFunction.lean) for the formalized counterexample and
     `Papers.arxiv_2504_16522.real_bellTypeD_egf_ivp` / `eq_bellTypeD_egf_of_ivp` /
     `egf_bellTypeD` for the repaired `-`-sign ODE and IVP uniqueness proof.

## Source & Attribution

- **Title**: *On Bell numbers of type $D$*
- **Author(s)**: Hasan Arslan, Nazmiye Alemdar, Mariam Zaarour, Hüseyin Altındiş
- **Copyright**: Copyright © 2025 Hasan Arslan, Nazmiye Alemdar, Mariam Zaarour, Hüseyin Altındiş
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16522 (`arXiv:2504.16522v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` /
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no megatheorems and no external unproved hypotheses. Every compiled
definition, proposition, theorem, corollary, numerical table, and concrete partition example in
Sections 1 and 2 of `main.tex` (`arXiv:2504.16522v1`) is
formalized; Section 3 consists solely of open research questions and makes no theorem-level claims.
In the proof of Theorem 2.4 (`main.tex` lines 312 and 315), a typographical sign discrepancy (`+` in
place of `-`) in the intermediate ODE is documented with a compiling counterexample and proved
with the corrected `-` sign (see `## Formalization Notes`).

## Module Map

- [`Papers/arxiv_2504_16522.lean`](Papers/arxiv_2504_16522/): root entry module re-exporting all
  paper modules.
- [`Defs.lean`](Papers/arxiv_2504_16522/Defs.lean): combinatorial definition `bellTypeD` on
  `Finpartition (Finset.signedIcc n)`, Definition 2.1 row-sum identity
  `bellTypeD_eq_sum_stirlingSecondD`, relation `bellTypeD_add_eq_bellB` to `Nat.bellB`, and
  evaluations `bellTypeD_zero` through `bellTypeD_seven`.
- [`Section1TypeB.lean`](Papers/arxiv_2504_16522/Section1TypeB.lean): classical Stirling/Bell identities, formal and
  analytic exponential generating functions, classical Dobiński formula, Tables 1--3, Example 1.1
  signed/type-$D$ partition witnesses (`exampleRho`, `exampleTau`, `exampleGamma`), Zaslavsky and
  Suter identities, analytic EGF of $S_D(n, k)$, and Proposition 1.3 with
  $n = 2, 3$ verifications.
- [`TypeDBellRecurrence.lean`](Papers/arxiv_2504_16522/TypeDBellRecurrence.lean): combinatorial proof of Theorem 2.2
  (`bellTypeD_succ`, `bellTypeD_succ_Icc`) via zero-block vs. non-zero-block decomposition and
  Example 2.3 evaluations ($D(3) = 15$, $D(4) = 72$, $D(5) = 403$).
- [`GeneratingFunction.lean`](Papers/arxiv_2504_16522/GeneratingFunction.lean): line 306 binomial-Stirling identity,
  Theorem 2.4 formal and analytic exponential generating function (`egf_bellTypeD`,
  `complex_hasSum_bellTypeD_div_factorial`, `real_hasSum_bellTypeD_div_factorial`), real IVP
  verification and uniqueness (`real_bellTypeD_egf_ivp`, `eq_bellTypeD_egf_of_ivp`), counterexample
  for the `+`-sign ODE misprint (`erratum_plus_ode_counterexample`), and Corollary 2.5
  Dobiński-type convergent series formulas (`hasSum_bellTypeD_dobinski`,
  `bellTypeD_eq_exp_neg_half_tsum`, `hasSum_bellTypeD_dobinski_succ`,
  `bellTypeD_succ_eq_exp_neg_half_tsum`).

Supporting reusable library modules added in `PaperLib/Combinatorics/TypeBStirling/`:
- `SignedPartition.lean`: `Finset.negMap`, `Finset.signedIcc`, `Finpartition.IsSigned`,
  `Finpartition.pairedBlockCount`, `Finpartition.posZeroBlock`, `Finpartition.IsTypeD`.
- `SignedExtension.lean`: `Finpartition.extendSignedPair`, `Finpartition.extendSignedBlock`, and
  filtered inductive cardinality splitting `Finpartition.card_isSigned_succ_filter`.
- `SignedEnumeration.lean`: bijective signed-partition enumeration and Zaslavsky's identity.
- `SignedBell.lean`: `Nat.stirlingSecondD`, Suter's identity, `PowerSeries.stirlingSecondDPow`,
  `Nat.bellB`, Dowling's recurrence, formal and analytic EGFs, and Dobiński formula for `Nat.bellB`.
