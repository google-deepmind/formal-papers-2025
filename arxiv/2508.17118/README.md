# Measurable Solutions of an Alternative Functional Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Péter Tóth
- **Source:** *Measurable solutions of an alternative functional equation*, `arXiv:2508.17118v1`
  (`P-Toth_Measurable_solutions_of_an_alternative_func_eq.tex`)

## Source & Attribution

- **Title**: *Measurable solutions of an alternative functional equation*
- **Author(s)**: Péter Tóth
- **Copyright**: Copyright © 2025 Péter Tóth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17118 (`arXiv:2508.17118v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory contains a Lean 4 formalization of every definition, proposition, corollary, lemma,
and theorem in `arXiv:2508.17118v1` inside `namespace Papers.arxiv_2508_17118`. Every declaration
is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s, zero open-conjecture hypotheses, and zero imported `megatheorem` axioms.

Given nonempty open intervals $I_1, I_2 \subseteq \mathbb{R}$ (`Real.IsOpenInterval`) and their
midpoint interval $J = \frac{1}{2}(I_1 + I_2)$ (`Real.midpointSet I₁ I₂`), the paper studies
triples of functions $(\varphi, \psi_1, \psi_2)$ satisfying the alternative functional equation

$$
\varphi\!\left(\frac{x + y}{2}\right)\bigl(\psi_1(x) - \psi_2(y)\bigr) = 0
\qquad (\forall x \in I_1,\; \forall y \in I_2).
$$

The formalization establishes:

1. **Irregular Darboux solutions (Section 2, Theorem 1):** Using a Hamel basis of $\mathbb{R}$ over
   $\mathbb{Q}$ containing $1$, partitioned into two continuum-sized subsets $H_1 \cup H_2$, there
   exists a global solution $(\varphi, \psi_1, \psi_2)$ on $\mathbb{R} \times \mathbb{R}$ (nontrivial
   on every pair of nonempty open intervals and nowhere constant on any nonempty open interval) in
   which $\varphi$, $\psi_1$, and $\psi_2$ all satisfy the Darboux intermediate-value property
   (`Real.IsDarbouxOn`) on $\mathbb{R}$ yet are nowhere continuous
   (`Papers.arxiv_2508_17118.thm_darboux_example`,
   `Papers.arxiv_2508_17118.thm_darboux_example_nontrivial`,
   `Papers.arxiv_2508_17118.thm_darboux_example_not_constOn`). This resolves in the negative an
   open problem posed by T. Kiss at the 59th International Symposium on Functional Equations.
2. **Measurable solutions (Section 3, Propositions 1–2, Corollary 1, Lemma 1, Theorem 2):** When
   $\varphi$ is Lebesgue measurable (`MeasureTheory.NullMeasurable` on `volume.restrict J`),
   Lebesgue's density theorem (`Papers.arxiv_2508_17118.prop_measure`,
   `Papers.arxiv_2508_17118.coro_positive_measure`) and Steinhaus's difference-set theorem yield
   local constancy on reflected intervals (`Papers.arxiv_2508_17118.lemm_locally_constant`), an
   endpoint constancy dichotomy (`Papers.arxiv_2508_17118.prop_end_constant`,
   `Papers.arxiv_2508_17118.prop_end_constant_exclusive`,
   `Papers.arxiv_2508_17118.prop_end_constant_unique`), and the three-regime classification of
   all measurable solutions (`Papers.arxiv_2508_17118.thm_main_measurable`,
   `Papers.arxiv_2508_17118.thm_main_measurable_exclusive`,
   `Papers.arxiv_2508_17118.thm_main_measurable_unique`,
   `Papers.arxiv_2508_17118.thm_main_measurable_indexed`,
   `Papers.arxiv_2508_17118.thm_main_measurable_indexed_exclusive`).
3. **Derivative solutions (Section 4, Lemma 2, Theorem 3):** When $\varphi = \Phi'$ is an
   everywhere derivative on $J$ (`Papers.arxiv_2508_17118.IsDerivOn`), $\varphi$ is automatically
   Lebesgue null-measurable and vanishes identically on any open subinterval where it vanishes
   almost everywhere (`Papers.arxiv_2508_17118.lemm_derivative_ae00`). This upgrades the measurable
   classification to a necessary and sufficient characterization of all solutions with derivative
   $\varphi$ (`Papers.arxiv_2508_17118.thm_main_derivative_forward`,
   `Papers.arxiv_2508_17118.thm_main_derivative_converse`,
   `Papers.arxiv_2508_17118.thm_main_derivative_iff`,
   `Papers.arxiv_2508_17118.thm_main_derivative_exclusive`,
   `Papers.arxiv_2508_17118.thm_main_derivative_unique`,
   `Papers.arxiv_2508_17118.thm_main_derivative_exclusive_iff`,
   `Papers.arxiv_2508_17118.thm_main_derivative_indexed_iff`,
   `Papers.arxiv_2508_17118.thm_main_derivative_indexed_exclusive_iff`).

Reusable real-analysis foundations for nonempty open intervals with extended-real endpoints
(`Real.IsOpenInterval`, `Real.eInf`, `Real.eSup`, `Real.eIoo`), Minkowski midpoint and point
reflection sets (`Real.midpointSet`, `Real.reflectSet`), connected-component decompositions of open
sets in $\mathbb{R}$, right-interval Lebesgue density positivity, almost-everywhere zero derivative
rigidity, strict open-interval Darboux criteria, and Hamel-basis continuum cardinality are developed
in `PaperLib/Analysis/Real/OpenInterval.lean`.

Where Proposition 2, Theorem 2, and Theorem 3 state that "exactly one" of three unmodified cases
holds, those unmodified cases overlap on constant or partially constant solutions, while the
disjunctions themselves hold unconditionally. Both the unmodified disjunctions and the mutually
exclusive `*Strict` refinements (together with explicit refutation theorems for verbatim mutual
exclusivity, pairwise disjointness lemmas, uniqueness wrappers, and non-degenerate witnesses) are
proved in Lean; see `## Formalization Notes` below.

## Formalization Notes

All definitions, propositions, corollaries, lemmas, and theorems in `arXiv:2508.17118v1` are
formalized cleanly and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). The following source-level notes document exact mutual-exclusivity refinements and
proof adjustments recorded during formalization:

1. **Overlapping cases in Proposition 2 (`\label{prop_end_constant}`,
   `P-Toth_Measurable_solutions_of_an_alternative_func_eq.tex:968-1014`, `arXiv:2508.17118v1`):**
   - *Observation:* Line 984 states *"Then exactly one of the following three cases holds."* Under
     the stated hypotheses, Cases 1, 2, and 3 as written are not mutually exclusive because Cases 1
     and 2 do not exclude global constancy of $\psi_1$ or $\psi_2$. On $I_1 = I_2 = (-1, 1)$ with
     $\varphi \equiv 1$, $\psi_1 \equiv \psi_2 \equiv 0$, and $\gamma_1 = \gamma_2 = 0$,
     $s = 0$ satisfies $\mu(\mathrm{supp}\,\varphi \cap [0, \delta]) = \min(\delta, 1) > 0$ for
     all $\delta > 0$, yet Case 1 holds with $P_1 = P_2 = (-1, \tfrac{1}{2})$, Case 2 holds with
     $Q_1 = Q_2 = (-\tfrac{1}{2}, 1)$, and Case 3 holds trivially.
   - *Formalized counterexample and repair:*
     `Papers.arxiv_2508_17118.prop_end_constant_not_unique` and
     `Papers.arxiv_2508_17118.prop_end_constant_verbatim_exclusivity_false` refute verbatim
     mutual exclusivity under all standing and local hypotheses of Proposition 2. The disjunction
     itself is proved in `Papers.arxiv_2508_17118.prop_end_constant`, and adding the
     non-constancy condition $\neg\mathrm{ConstOn}\,\psi_1\,I_1 \land \neg\mathrm{ConstOn}\,\psi_2\,I_2$
     from lines 1084–1130 of the proof (`PropEndCase1Strict`, `PropEndCase2Strict`) yields
     existence and pairwise mutual exclusivity in
     `Papers.arxiv_2508_17118.prop_end_constant_exclusive`,
     `Papers.arxiv_2508_17118.prop_end_constant_unique`, and
     `Papers.arxiv_2508_17118.propEndCase*Strict_disjoint_*` (with non-degenerate witnesses
     `Papers.arxiv_2508_17118.strict_case1_witness`,
     `Papers.arxiv_2508_17118.strict_case2_witness`, and
     `Papers.arxiv_2508_17118.strict_case3_indexed_witness`).

2. **Overlapping cases in Theorem 2 (`\label{thm-main_measurable}`,
   `P-Toth_Measurable_solutions_of_an_alternative_func_eq.tex:1146-1221`, `arXiv:2508.17118v1`) and
   Theorem 3 (`\label{thm-main_derivative}`,
   `P-Toth_Measurable_solutions_of_an_alternative_func_eq.tex:1505-1592`, `arXiv:2508.17118v1`):**
   - *Observation:* Lines 1152 and 1514 state *"Then exactly one of the following statements is
     true."* As stated, Cases (1), (2), and (3) are not mutually exclusive because (2) and (3) omit
     the proof's case-splitting exclusions ($\mu(\mathrm{supp}\,\varphi) > 0$ / $\varphi \not\equiv 0$
     and non-constancy of $\psi_1, \psi_2$ in (2) or $\psi_i$ in (3)):
     - On $I_1 = I_2 = (-1, 1)$ with $\varphi(t) = \max(0, 2t - 1)$ (an everywhere derivative of
       $\Phi(t) = \max(0, t - \tfrac{1}{2})^2$, with $\mu(\mathrm{supp}\,\varphi) = \tfrac{1}{2} > 0$)
       and $\psi_1 \equiv \psi_2 \equiv 0$, Statements (1), (2) (with $U_i = \emptyset$,
       $V_i = (0, 1)$, $K_i = (-1, 0]$, $\lambda = \nu = 0$), and (3) (with $j = 1$, $i = 2$,
       $N = 1$, $U_1 = (0, 1)$, $\lambda = 0$) hold simultaneously.
     - With the same $I_1, I_2, \varphi$, taking $\psi_1 \equiv 0$ and $\psi_2(y) = 1$ at $y = 0$
       ($0$ otherwise), Statement (1) fails while (2) and (3) both hold simultaneously.
   - *Formalized counterexamples and repairs:*
     `Papers.arxiv_2508_17118.thm_main_all_cases_overlap`,
     `Papers.arxiv_2508_17118.thm_main_case2_case3_overlap_not_case1`,
     `Papers.arxiv_2508_17118.thm_main_measurable_verbatim_exclusivity_false`, and
     `Papers.arxiv_2508_17118.thm_main_derivative_verbatim_exclusivity_false` formalize these
     witnesses and refutations under all hypotheses. The verbatim disjunctions and equivalences are
     proved in `Papers.arxiv_2508_17118.thm_main_measurable`,
     `Papers.arxiv_2508_17118.thm_main_measurable_indexed`,
     `Papers.arxiv_2508_17118.thm_main_derivative_forward`,
     `Papers.arxiv_2508_17118.thm_main_derivative_converse`,
     `Papers.arxiv_2508_17118.thm_main_derivative_iff`, and
     `Papers.arxiv_2508_17118.thm_main_derivative_indexed_iff`. The sharp mutually exclusive
     versions using `MeasurableCase2Strict`, `MeasurableCase3Strict`,
     `MeasurableCase3IndexedStrict`, `DerivCase2Strict`, `DerivCase3Strict`, and
     `DerivCase3IndexedStrict` are proved in
     `Papers.arxiv_2508_17118.thm_main_measurable_exclusive`,
     `Papers.arxiv_2508_17118.thm_main_measurable_unique`,
     `Papers.arxiv_2508_17118.thm_main_measurable_indexed_exclusive`,
     `Papers.arxiv_2508_17118.thm_main_derivative_exclusive`,
     `Papers.arxiv_2508_17118.thm_main_derivative_unique`,
     `Papers.arxiv_2508_17118.thm_main_derivative_exclusive_iff`,
     `Papers.arxiv_2508_17118.thm_main_derivative_indexed_exclusive_iff`, and all `*_disjoint_*`
     lemmas, with non-degenerate witnesses `strict_case1_witness`, `strict_case2_witness`,
     `strict_case3_witness`, and `strict_case3_indexed_witness`.

3. **Non-statement proof notes:**
   - *Common constants in the proof of Theorem 2 (`arXiv:2508.17118v1`, lines 1275–1309):* Defining
     $U_i = \,]\inf I_i, \sup A_i(\lambda)[$ independently for $i = 1, 2$ whenever $\exists \lambda,\,
     A_i(\lambda) \ne \emptyset$ need not produce a single common constant $\lambda$ across $U_1$
     and $U_2$ if $A_1(\lambda_1)$ and $A_2(\lambda_2)$ are nonempty for distinct $\lambda_1 \ne
     \lambda_2$ (or for only one index $i$). In `MeasurableMain.lean`, $a_1, a_2$ are defined using
     a common $\lambda$ when $A_1(\lambda)$ and $A_2(\lambda)$ are both nonempty (and $a_i =
     \inf I_i$ otherwise), and analogously for $b_1, b_2$ and $\nu$.
   - *Reflected points and singleton intervals in the proof of Lemma 1 (`arXiv:2508.17118v1`, lines
     822–962):* At line 957, $\widehat{x}_0 = 2s_1 - x_0$ lies in $I_2$ (rather than
     $\mathrm{refl}_s(K)$ when $s_1 > s$), and lines 822–824 assume $x < y$ in $K$. In
     `MeasurableLocal.lean` (`locally_constant_reflect_eq`), constancy across reflection
     $\psi_1(x_0) = \psi_2(2s - x_0)$ is proved directly for every $x_0 \in K$ (including
     singletons $K = \{x_0\}$) via a three-step Steinhaus midpoint chain inside $I_1$ and $I_2$.

## Section-to-Module Mapping

| Paper Section & Source Labels | Lean Module | Key Declarations (`Papers.arxiv_2508_17118.*`) |
| :--- | :--- | :--- |
| Sec. 1–4 setup (`\label{eq-maineq}`, case predicates) | `Papers/arxiv_2508_17118/Defs.lean` | `IsAltFuncEqSolution`, `IsTrivialAltSolution`, `suppOn`, `ConstOn`, `IsDerivOn`, `PropEndCase1`–`3`, `MeasurableCase1`–`3`, `Case3On`, `Case3OnIndexed`, `DerivCase1`–`3`, `*Strict` variants |
| Sec. 2 | `Papers/arxiv_2508_17118/DarbouxExample.lean` | `thm_darboux_example`, `thm_darboux_example_nontrivial`, `thm_darboux_example_not_constOn` |
| Sec. 3 local theory | `Papers/arxiv_2508_17118/MeasurableLocal.lean` | `prop_measure`, `coro_positive_measure`, `lemm_locally_constant`, `prop_end_constant`, `prop_end_constant_exclusive`, `prop_end_constant_unique`, `propEndCase*Strict_disjoint_*` |
| Sec. 3 main theorem | `Papers/arxiv_2508_17118/MeasurableMain.lean` | `thm_main_measurable`, `thm_main_measurable_exclusive`, `thm_main_measurable_unique`, `thm_main_measurable_indexed`, `thm_main_measurable_indexed_exclusive`, `measurableCase*_disjoint_*` |
| Sec. 4 | `Papers/arxiv_2508_17118/DerivativeMain.lean` | `lemm_derivative_ae00`, `thm_main_derivative_forward`, `thm_main_derivative_converse`, `thm_main_derivative_iff`, `thm_main_derivative_exclusive`, `thm_main_derivative_unique`, `thm_main_derivative_exclusive_iff`, `thm_main_derivative_indexed_iff`, `thm_main_derivative_indexed_exclusive_iff`, `derivCase*_disjoint_*` |
| Overlapping-case counterexamples & strict witnesses | `Papers/arxiv_2508_17118/Counterexamples.lean` | `prop_end_constant_not_unique`, `prop_end_constant_verbatim_exclusivity_false`, `thm_main_all_cases_overlap`, `thm_main_case2_case3_overlap_not_case1`, `thm_main_measurable_verbatim_exclusivity_false`, `thm_main_derivative_verbatim_exclusivity_false`, `strict_case1_witness`, `strict_case2_witness`, `strict_case3_witness`, `strict_case3_indexed_witness`, `lemm_locally_constant_witness`, `lemm_derivative_ae00_witness` |
| Top-level export | `Papers/arxiv_2508_17118.lean` | Re-exports all modules above |
