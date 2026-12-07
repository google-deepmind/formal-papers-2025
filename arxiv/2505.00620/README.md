# Formalization of *Beyond Affine Loops: A Geometric Approach to Program Synthesis* (`arXiv:2505.00620v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All definitions, propositions, and theorems in Sections 2 and 3 of Bayarmagnai, Mohammadi, and Prébet, *Beyond Affine Loops: A Geometric Approach to Program Synthesis* (`arXiv:2505.00620v1`), hold as stated. Two printed formula discrepancies in worked examples are recorded below together with compiling counterexamples and amended statements.

### Statement Discrepancies in Worked Examples

1. **First composed polynomial in the planar quadratic example (`arXiv.tex`, line 353, `arXiv:2505.00620v1`)**:
   - **Printed text**: For $F(x_1, x_2) = (2x_1 - 3x_2, x_1 + x_2)$ and $g(x_1, x_2) = x_1^2 - x_2^2 + x_1 x_2$, the first bullet on line 353 displays $\mathsf{Compose}(g, F) = 5x_1^2 - 15x_2 x_2 + 5x_2^2$ (and line 359 writes $\mathsf{InRadical}(\widetilde{g}, F) = \mathsf{True}$ in prose for the loop guard check $\mathsf{InRadical}(\widetilde{g}, S) = \mathsf{True}$).
   - **Counterexample and formalization**: Expanding $g(2x_1 - 3x_2, x_1 + x_2)$ gives $5x_1^2 - 15x_1 x_2 + 5x_2^2$; at $(x_1, x_2) = (1, -1) \in \mathbb{Q}^2$, the true composition evaluates to $25$ whereas $5x_1^2 - 15x_2 x_2 + 5x_2^2$ evaluates to $-5$ (`Papers.arxiv_2505_00620.ex2_printed_compose_discrepancy` in `InvariantSet.lean`). Both the second iterate $-5x_1^2 - 35x_1 x_2 + 95x_2^2$ on line 358 and the concluding zero-locus statement on line 362 already use the intended polynomial $5x_1^2 - 15x_1 x_2 + 5x_2^2$ (`bind₁_ex2F_ex2g`, `ex2_compose_step1`, `ex2_compose_step2`, `ex2_invariantSetAlg_eq`).

2. **Rational two-parameter loop maps $F_2$ and $F_3$ (`arXiv.tex`, lines 523–524, `arXiv:2505.00620v1`)**:
   - **Printed text**: For the template $\mathbf{f} = (\{x_1^3, x_2^2\}, \{x_1, x_2^2\}, \{x_1\})$ (`arXiv.tex`, lines 255–259 and 471–473) with invariants $g_1 = x_2^2 - x_1$ and $g_2 = x_3^3 + 2x_2^2 - x_1$ from initial state $(1, 1, -1)$, lines 523–524 list the rational loop maps associated with $\mathbf{V}(y_5 + 1, y_3 + y_4 - 1, y_1 + y_2 - 1)$ and $\mathbf{V}(y_5 + 1, y_3 + y_4 + 1, y_1 + y_2 - 1)$ as
     $$F_2(x_1, x_2, x_3) = (\mu_1 x_1^3 + (1 - \mu_1) x_2^2,\; \mu_2 x_1 + (1 - \mu_2) x_2^2,\; -1),$$
     $$F_3(x_1, x_2, x_3) = (\mu_1 x_1^3 - (1 + \mu_1) x_2^2,\; \mu_2 x_1 + (1 - \mu_2) x_2^2,\; -1).$$
   - **Counterexample and formalization**: First, on the third template component $\mathrm{span}_{\mathbb{Q}}\{x_1\}$, setting $y_5 = -1$ gives $-x_1$ rather than the constant polynomial $-1 \notin \mathrm{span}_{\mathbb{Q}}\{x_1\}$ (`Papers.arxiv_2505_00620.ex4_printed_third_coord_not_mem_span` in `PrimaryDecomposition.lean`). Second, on the third component $y_1 + y_2 - 1 = 0$, $y_3 + y_4 + 1 = 0$, $y_5 + 1 = 0$, the relation $y_4 = -(1 + \mu_2)$ applies to the second coordinate rather than the first: under the printed map $F_3$, for every $\mu_1, \mu_2 \in \mathbb{Q}$, the first iterate from $(1, 1, -1)$ is $(-1, 1, -1)$, at which $g_1(-1, 1, -1) = 2 \neq 0$ and $g_2(-1, 1, -1) = 2 \neq 0$, so neither $g_1$ nor $g_2$ is a loop invariant (`Papers.arxiv_2505_00620.ex4_printed_F3_not_invariant`). Substituting the exact parameterizations $(\mu_1, 1 - \mu_1, \mu_2, 1 - \mu_2, -1)$ and $(\mu_1, 1 - \mu_1, \mu_2, -(1 + \mu_2), -1)$ into `structuredUpdate ex3Template` yields
     $$F_2(x_1, x_2, x_3) = (\mu_1 x_1^3 + (1 - \mu_1) x_2^2,\; \mu_2 x_1 + (1 - \mu_2) x_2^2,\; -x_1),$$
     $$F_3(x_1, x_2, x_3) = (\mu_1 x_1^3 + (1 - \mu_1) x_2^2,\; \mu_2 x_1 - (1 + \mu_2) x_2^2,\; -x_1),$$
     both of which preserve $g_1$ and $g_2$ for all $\mu_1, \mu_2 \in \mathbb{Q}$ (`Papers.arxiv_2505_00620.ex4Repaired_coords` and `Papers.arxiv_2505_00620.ex4_repaired_loops_invariant`).

### Formalization Notes

- **Guard coefficient field in the `GenerateLoops` correctness theorem (`arXiv.tex`, lines 446 and 456)**: The `Require` specification of `GenerateLoops` (`\label{algo:generateloops}`, line 446) takes $h \in \mathbb{Q}[\mathbf{x}]$, whereas the theorem statement on line 456 writes $h \in \mathbb{C}[\mathbf{x}]$ alongside $\mathbf{g}, \mathbf{f}$ over $\mathbb{Q}$ and $\mathbf{a} \in \mathbb{Q}^n$. `LoopSynthesis.lean` proves the general field-extension theorem `zeroLocus_generateLoopsAlg` together with both `zeroLocus_generateLoopsAlgQ` ($h \in \mathbb{Q}[\mathbf{x}]$) and `zeroLocus_generateLoopsAlg_complex_guard` ($h \in \mathbb{C}[\mathbf{x}]$).
- **Minimal primes over $\mathbb{Q}$ vs. complex zero loci (`arXiv.tex`, lines 505–514)**: Macaulay2's `minimalPrimes` routine operates in $\mathbb{Q}[y_1, \dots, y_5]$ and outputs the five $\mathbb{Q}$-minimal prime ideals of $\langle P_1, P_2, P_3, P_4 \rangle$, formalized via `Ideal.minimalPrimes` in `ex4_minimalPrimes_eq` together with their complex zero-locus union `ex4_zeroLocus_eq_union_components` and pairwise non-redundancy `ex4Comp_not_subset_iUnion_other` (note that the cyclotomic factor $y_5^2 - y_5 + 1$ in the fourth and fifth ideals is irreducible over $\mathbb{Q}$ and splits into two linear factors over $\mathbb{C}$).

## Source & Attribution

- **Title**: *Beyond Affine Loops: A Geometric Approach to Program Synthesis*
- **Author(s)**: Erdenebayar Bayarmagnai, Fatemeh Mohammadi, Rémi Prébet
- **Copyright**: Copyright © 2025 Erdenebayar Bayarmagnai, Fatemeh Mohammadi, Rémi Prébet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00620 (`arXiv:2505.00620v1`); arXiv cs.SC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, propositions, theorems, symbolic synthesis algorithms, and worked algebraic examples of Bayarmagnai, Mohammadi, and Prébet's preprint *Beyond Affine Loops: A Geometric Approach to Program Synthesis* (`arXiv:2505.00620v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All mathematical results — including the cited single-invariant criterion ([Bayarmagnai–Mohammadi–Prébet 2024, Proposition 2.7]) and the termination and correctness of the symbolic `InvariantSet` procedure ([Bayarmagnai–Mohammadi–Prébet, ISSAC 2024, Theorem 2.4]) — are proved directly from `Mathlib` (`MvPolynomial`, `MvPolynomial.zeroLocus`, `MvPolynomial.vanishingIdeal`, `Ideal.minimalPrimes`, Hilbert's Basis Theorem, and Hilbert's Nullstellensatz) and `PaperLib` (`AlgebraicGeometry.affineZariskiTopology`), with zero custom axioms or external megatheorems.

**Empirical / software boundary.** Numerical homotopy-continuation solution counts reported with `HomotopyContinuation.jl` (`arXiv.tex`, line 549) and empirical execution timings and solver statistics for Macaulay2 and `Z3` in Section 5 (Tables 1 and 2, `arXiv.tex`, lines 564–665) are experimental software measurements rather than mathematical claims and are outside the formalization scope; the underlying mathematical statement in Example 5 (`\label{ex4}`, infinitude of solutions to $\{P_1, P_2, P_3, P_4\}$) is proved over both $\mathbb{Q}$ and $\mathbb{C}$. Statement discrepancies in two printed intermediate/example formulas (`arXiv.tex`, lines 353 and 523–524) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2505_00620.lean`](Papers/arxiv_2505_00620/): top-level entry point re-exporting all formalization modules.
- [`Papers/arxiv_2505_00620/Defs.lean`](Papers/arxiv_2505_00620/Defs.lean):
  - `polyEvalMap`, `IsPolynomialMap`, `IsAlgebraicVariety`, `setOf_eval_eq_zero_eq_zeroLocus_span`, `isAlgebraicVariety_iff_exists_finset`: polynomial maps, affine algebraic varieties via `AlgebraicGeometry.affineZariskiTopology`, and finite generation (`arXiv.tex`, lines 293–301).
  - `invariantSet`, `iterPreimage`: forward-invariant sets $S_{(F, X)}$ and finite preimage intersections $X_m = \bigcap_{k \le m} F^{-k}(X)$ (`arXiv.tex`, lines 304–320).
  - `PolynomialLoop`, `IsLoopInvariant`, `isLoopInvariant_iff_forall_guard`, `invariantIdeal`: guarded polynomial while-loops $\mathcal{L}(\mathbf{a}, h, F)$, polynomial loop invariants, and the invariant ideal $I_{\mathcal{L}(\mathbf{a}, h, F)}$.
  - `ParamIdx`, `structuredUpdate`, `structuredMap`, `structuredLoop`, `coeffVariety`: template-structured polynomial update maps $F_{\mathbf{f}, \mathbf{b}}$ and the coefficient set $\mathscr{C}(\mathbf{a}, h, \mathbf{f}; \mathbf{g})$ (`arXiv.tex`, lines 382–398).
- [`Papers/arxiv_2505_00620/InvariantSet.lean`](Papers/arxiv_2505_00620/InvariantSet.lean):
  - `iterPreimage_eq_of_stabilize`, `iterPreimage_eq_invariantSet_of_stabilize`, `exists_iterPreimage_stabilize`, `stabilization_of_algebraicVariety`, `stabilization_of_algebraicVariety_complex`, `isAlgebraicVariety_invariantSet`: Noetherian stabilization of $X_m$ and Zariski closedness of $S_{(F, X)}$.
  - `composeSeq`, `inRadical`, `invariantSetState`, `invariantSetAlg_terminates`, `invariantSetSteps`, `invariantSetAlg`, `invariantSetAlgQ`, `zeroLocus_invariantSetAlg`, `zeroLocus_invariantSetAlgQ`: symbolic `InvariantSet` algorithm, finite termination, and Nullstellensatz correctness.
  - `ex2F`, `ex2g`, `ex2_compose_step1`, `ex2_printed_compose_discrepancy`, `ex2_inRadical_step1_false`, `ex2_compose_step2`, `ex2_inRadical_step2_true`, `ex2_invariantSetAlg_eq`, `ex2_invariantSet_eq`: complete trace and complex zero locus for the planar quadratic example (`arXiv.tex`, lines 350–363).
- [`Papers/arxiv_2505_00620/LoopSynthesis.lean`](Papers/arxiv_2505_00620/LoopSynthesis.lean):
  - `guardExtPoint`, `guardExtMap`, `guardExtPoly`, `guardGen`, `mem_invariantIdeal_iff_mem_invariantSet_singleton`, `range_subset_invariantIdeal_iff_mem_invariantSet`, `invariantTest_complex`: guard-extended dynamics $G_h(\mathbf{x}, z) = (F(\mathbf{x}), z h(\mathbf{x}))$ and multi-polynomial invariant testing.
  - `synthBasePoly`, `synthExtPoly`, `synthTargetGen`, `coeffVariety_eq_setOf_mem_invariantSet`, `coeffVariety_eq_setOf_mem_invariantSet_complex`, `isAlgebraicVariety_coeffVariety`: parameter-extended synthesis map $G_{\mathbf{y}, h}(\mathbf{x}, \mathbf{y}, z)$, invariant-set characterization of $\mathscr{C}(\mathbf{a}, h, \mathbf{f}; \mathbf{g})$, and proof that $\mathscr{C}(\mathbf{a}, h, \mathbf{f}; \mathbf{g})$ is an affine algebraic variety.
  - `specSubst`, `generateLoopsAlg`, `generateLoopsAlgQ`, `zeroLocus_generateLoopsAlg`, `zeroLocus_generateLoopsAlgQ`, `zeroLocus_generateLoopsAlg_complex_guard`, `guarded_synthesis_nonvacuous`: the `GenerateLoops` algorithm, its soundness and completeness theorems (`arXiv.tex`, lines 455–464), and concrete non-vacuity of guarded loop synthesis.
- [`Papers/arxiv_2505_00620/MotivatingExample.lean`](Papers/arxiv_2505_00620/MotivatingExample.lean):
  - `ex3SupportSizes`, `ex3Init`, `ex3Template`, `ex3g1`, `ex3g2`, `ex3Invariants`, `ex3ParamEquiv`, `ex3P1`, `ex3P2`, `ex3P3`, `ex3P4`: motivating three-variable cubic-quadratic loop template and verbatim synthesis polynomials.
  - `ex3_invariantSetAlg_trace`, `ex3_generateLoopsAlgQ_eq`: exact algorithmic execution showing `invariantSetAlg` halts after $2$ iterations with $6$ polynomials $\{Q_1, \dots, Q_6\}$ and `generateLoopsAlgQ` outputs $\{0, P_1, P_2, P_3, P_4\}$ (`arXiv.tex`, lines 475–489).
  - `ex3_aeval_system_iff`, `ex3_mem_coeffVariety_iff_mem_zeroLocus`, `ex3_coeffVariety_iff_zeroLocus`, `ex1Witness`, `ex1Witness_mem_zeroLocus`, `ex1Witness_mem_coeffVariety`, `ex1Witness_structuredUpdate`: algebraic root classification, equivalence with $\mathscr{C}((1, 1, -1), 1, \mathbf{f}; \mathbf{g})$, and verification of the motivating witness $(-3, 3, 1, -1, 0)$.
- [`Papers/arxiv_2505_00620/PrimaryDecomposition.lean`](Papers/arxiv_2505_00620/PrimaryDecomposition.lean):
  - `ex4CompIdeal1`–`ex4CompIdeal5`, `ex4Comp1`–`ex4Comp5`, `ex4_zeroLocus_field_eq_union`, `ex4_zeroLocus_eq_union_components`, `ex4Comp_not_subset_iUnion_other`, `ex4CompIdeal_isPrime`, `ex4_minimalPrimes_eq`: five-component zero-locus and minimal prime decomposition in $\mathbb{Q}[y_1, \dots, y_5]$ (`arXiv.tex`, lines 505–517).
  - `ex4_rat_cyclotomic_components_empty`, `ex4Param1`–`ex4Param3`, `ex4_zeroLocus_rat_eq_union_params`, `ex4RepairedF1`–`ex4RepairedF3`, `ex4Repaired_coords`, `ex4_repaired_loops_invariant`, `ex4_printed_third_coord_not_mem_span`, `ex4_printed_F3_not_invariant`: emptiness of rational points on the cyclotomic components, exact rational parameterization, repaired two-parameter loop families, and counterexamples to the printed formulas (`arXiv.tex`, lines 520–529).
  - `ex5_zeroLocus_rat_infinite`, `ex5_zeroLocus_complex_infinite`: infinitude of rational and complex solutions to $\{P_1, P_2, P_3, P_4\}$ (`\label{ex4}`, `arXiv.tex`, lines 547–550).
