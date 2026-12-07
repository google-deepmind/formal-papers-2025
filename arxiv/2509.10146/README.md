# On Syntactical Simplification of Temporal Operators in Negation-free MTL (`arXiv:2509.10146`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Syntactical Simplification of Temporal Operators in Negation-free MTL*
by Mathijs van Noort, Femke Ongenae, and Pieter Bonte (`arXiv:2509.10146`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Syntactical Simplification of Temporal Operators in Negation-free MTL*
- **Author(s)**: Mathijs van Noort, Femke Ongenae, Pieter Bonte
- **Copyright**: Copyright © 2025 Mathijs van Noort, Femke Ongenae, Pieter Bonte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10146 (`arXiv:2509.10146v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2509_10146` and are re-exported by
`Papers/arxiv_2509_10146.lean`. Closed bounded rational intervals are represented using Mathlib's
`NonemptyInterval ℚ`.

- `Papers/arxiv_2509_10146/Defs.lean`: rational-time MTL models (`Model`, Definition 1), bounded
  MTL formula syntax (`Formula`, Definition 2) with syntactic fragment predicates (`IsBMTL`,
  `IsBMITL`, `IsNegFree`, `IsBoxFree`, `IsDiamondFree`, `IsSinceUntilOnly`), model-theoretic
  semantics (`Model.Satisfies`, Table 1), semantic equivalence (`Formula.Equiv`, Definition 3) and
  congruences, the introductory equivalence `⊞_{[0, i]} A ≡ A U_{[i, i]} ⊤`, classical negation
  dualities, and monotonicity of negation-free MTL.
- `Papers/arxiv_2509_10146/Rewriting.lean`: Proposition 1 (`prop_diamond_since_until`),
  Theorems 1–4 (`thm_alwaysAfter_singleton`, `thm_alwaysBefore_singleton`,
  `thm_alwaysAfter_nonSingleton`, `thm_alwaysBefore_nonSingleton`), exact BMTL/BMITL interval
  non-negativity characterizations and counterexamples (`I = [0, 2]`), and repaired strictly
  non-negative, non-singleton Bounded MITL rewritings (`boxPlusBMITL`, `boxMinusBMITL`).
- `Papers/arxiv_2509_10146/Elimination.lean`: global recursive elimination into the `{S, U}`-only
  fragment for negation-free BMTL (`exists_equiv_sinceUntil_bmtl`) and negation-free Bounded MITL
  (`exists_equiv_sinceUntil_bmitl`), non-expressibility of disjunction in negation-free BMTL
  (`not_exists_negFree_equiv_or`), and intended-domain non-vacuity verification
  (`windowModel_intended_domain_witness`).

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2509_10146.*`) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`def:MTLmodel`, L204–207) | `Model` | Rational-time MTL model `(ℚ, <, V)` |
| Definition 2 (`def:MTLformula`, L211–216) | `Formula`, `Formula.IsBMTL`, `Formula.IsBMITL` | Bounded MTL / MITL syntax over `NonemptyInterval ℚ` |
| Table 1 (`tab:semantics`, L222–242) | `Model.Satisfies` | Model-theoretic semantics `M, t ⊨ A` |
| Definition 3 (`def:equivalence_metric_atoms`, L247–249) | `Formula.Equiv` | Semantic equivalence `A₁ ≡ A₂` |
| Proposition 1 (`prop:diamond_si_ui`, L266–268) | `Formula.prop_diamond_since_until` | `◇⁺_I A ≡ ⊤ U_I A` and `◇⁻_I A ≡ ⊤ S_I A` |
| Theorem 1 (`th:AlwaysAfter2`, L276–285) | `Formula.thm_alwaysAfter_singleton` | Singleton-interval elimination of `⊞_I A` |
| Theorem 2 (`th:AlwaysBefore2`, L314–321) | `Formula.thm_alwaysBefore_singleton` | Singleton-interval elimination of `⊟_I A` |
| BMTL expressivity (L323–328) | `Formula.exists_equiv_sinceUntil_bmtl` | Every negation-free BMTL formula reduces to `{S, U}`-only BMTL |
| Disjunction non-expressibility (L330) | `Formula.not_exists_negFree_equiv_or` | `p₁ ∨ p₂` is not expressible in negation-free BMTL for `p₁ ≠ p₂` |
| Theorem 3 (`th:AlwaysAfter`, L420–434) | `Formula.thm_alwaysAfter_nonSingleton` | Non-singleton rewriting of `⊞_I A` |
| Theorem 4 (`th:AlwaysBefore`, L500–510) | `Formula.thm_alwaysBefore_nonSingleton` | Non-singleton rewriting of `⊟_I A` |
| Bounded MITL expressivity (L518) | `Formula.exists_equiv_sinceUntil_bmitl` | Every negation-free Bounded MITL formula reduces to `{S, U}`-only Bounded MITL |

## Formalization Notes

### Outer Interval Non-Negativity in Theorems 3 and 4 (`main.tex:420-434, 500-510`, `arXiv:2509.10146`)

Definition 2 (`def:MTLformula`, `main.tex:215`) defines Bounded MTL interval subscripts as
non-negative closed bounded intervals $I = [i_1, i_2]$ with $0 \le i_1 \le i_2$. In Theorems 3 and
4 (`th:AlwaysAfter`, `main.tex:420-434`; `th:AlwaysBefore`, `main.tex:500-510`), the hypotheses
assume only that $I = [i_1, i_2]$ is non-negative and $\kappa, \lambda > 0$, while the first outer
interval on the right-hand side is $\left[\frac{3i_1 - i_2}{2}, i_1\right]$.

1. **Semantic validity:** When `Formula` permits general closed bounded rational intervals
   `NonemptyInterval ℚ` with the same satisfaction clauses $t' - t \in I$ and $t - t' \in I$, the
   equivalences of Theorems 3 and 4 hold unconditionally for every closed interval $I = [i_1, i_2]$
   and $\kappa, \lambda > 0$ (`Formula.thm_alwaysAfter_nonSingleton`,
   `Formula.thm_alwaysBefore_nonSingleton`).
2. **Boundary of Definition 2 non-negativity:** The literal right-hand sides of Theorems 3 and 4
   have all interval subscripts non-negative (`IsBMTL`) if and only if $i_2 \le 3 i_1$
   (`Formula.boxPlusNonSingletonRhs_isBMTL_iff`, `Formula.boxMinusNonSingletonRhs_isBMTL_iff`),
   and lie in Bounded MITL (`IsBMITL`) if and only if $i_1 < i_2 \le 3 i_1$
   (`Formula.boxPlusNonSingletonRhs_isBMITL_iff`, `Formula.boxMinusNonSingletonRhs_isBMITL_iff`).
   For any non-negative interval with $i_2 > 3 i_1$, the lower endpoint $\frac{3i_1 - i_2}{2}$ is
   strictly negative; `Formula.thm_alwaysAfter_nonneg_counterexample` and
   `Formula.thm_alwaysBefore_nonneg_counterexample` witness this on $I = [0, 2]$, $\kappa = \lambda
   = 1$, where $\left[\frac{3 \cdot 0 - 2}{2}, 0\right] = [-1, 0]$.
3. **Strictly non-negative Bounded MITL elimination:** The expressivity conclusion for Bounded MITL
   (`main.tex:518`) holds in full without introducing negative interval endpoints. When
   $i_1 = 0 < i_2$, replacing $\diamondplus_{[-i_2/2, 0]}$ by $\diamondminus_{[0, i_2/2]}$ (and
   dually $\diamondminus_{[-i_2/2, 0]}$ by $\diamondplus_{[0, i_2/2]}$) yields an equivalent
   strictly non-negative, non-singleton rewriting (`Formula.boxPlusZeroBMITL_equiv`,
   `Formula.boxMinusZeroBMITL_equiv`). When $0 < i_1 < i_2$, splitting $[i_1, i_2]$ geometrically
   into finitely many subintervals $[a, b]$ with $b \le 3 a$ and applying Theorems 3 and 4 on each
   subinterval yields an equivalent box-free Bounded MITL formula (`Formula.boxPlusBMITL_equiv`,
   `Formula.boxMinusBMITL_equiv`), establishing `Formula.exists_equiv_sinceUntil_bmitl` for all
   negation-free Bounded MITL formulae.
