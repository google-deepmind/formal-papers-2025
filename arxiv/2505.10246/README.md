# An Algorithm for Computing the Leading Monomials of a Minimal Gröbner Basis of Generic Sequences

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kosuke Sakata and Tsuyoshi Takagi, *"An Algorithm for Computing the Leading Monomials of a Minimal Groebner Basis of Generic Sequences"* (`arXiv:2505.10246`).

## Source & Attribution

- **Title**: *An Algorithm for Computing the Leading Monomials of a Minimal Groebner Basis of Generic Sequences*
- **Author(s)**: Kosuke Sakata, Tsuyoshi Takagi
- **Copyright**: Copyright © 2025 Kosuke Sakata, Tsuyoshi Takagi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.10246 (`arXiv:2505.10246`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit open-conjecture hypotheses**: `Papers.arxiv_2505_10246.MorenoSociasConjecture` (Conjecture 1) is modeled strictly as a `Prop` hypothesis and passed explicitly to Theorem 1 (`frobergConjecture_of_morenoSociasConjecture`) and to the generic-sequence corollaries of Theorems 2–3, Section 4 termination bounds, and Algorithm 3. All ideal-level statements for weakly reverse-lexicographic ideals, Propositions 1–2, Algorithm 1 (`HPS`), and Theorems 4–7 (Tiers 1–4) are proved unconditionally under standard Lean axioms.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2505_10246` and are exported via `Papers/arxiv_2505_10246.lean`, reusing `TauCeti.MonomialOrder.degRevLex`, `TauCeti`'s Gröbner-basis and Hilbert-function finrank infrastructure, `TauCeti.LinearAlgebra.Matrix.Rank`, and `Mathlib`'s multivariate polynomial, Dickson's lemma (`WellQuasiOrderedLE`), and formal power series APIs.

| Module | Contents |
| --- | --- |
| `Defs.lean` | Monomial sets `M_d`, monomial ideals, finite minimal generators (Dickson's lemma), `degRevLex`, minimal and degree-truncated Gröbner bases (`IsMinimalGroebnerBasis`, `IsGroebnerBasisUpToDeg`). |
| `HilbertSeries.lean` | Hilbert functions and series (`hilbertFunction`, `hilbertSeries`), **Propositions 1–2**, and **Remark 1**. |
| `HPS.lean` | **Algorithm 1 (`HPS`)** recursive Hilbert–Poincaré series computation and correctness (`hps_eq_hilbertSeries`, `hps_minGenerators_eq_hilbertSeries`). |
| `WeaklyRevLex.lean` | Weakly reverse-lexicographic ideals (`IsWeaklyRevLex`), positive-part series truncation (`posPart`), Fröberg series (`frobergSeries`), Zariski-generic homogeneous sequences (`HoldsGenerically`), and **Conjectures 1–2**. |
| `GenericSequences.lean` | Exact-sequence Hilbert bounds, Zariski-openness via Macaulay matrix minors (`holdsGenerically_hilbertFunction_le`), and **Theorem 1** (Pardue 2010: `frobergConjecture_of_morenoSociasConjecture`). |
| `LGB.lean` | **Algorithm 2 (`LGB`)** (`lgbStep`, `lgbState`, `lgb`), **Theorem 2** (correctness), **Theorem 3** (termination), and complete verification of the **Section 3.1 Toy Example**. |
| `TerminationBounds.lean` | **Section 4.1** (`n ≤ m`, `degreeOfRegularity`) and **Section 4.2** (`n > m`, `macaulayBound`, proved unconditionally via weakly-revlex variable dropping). |
| `Tiers.lean` | **Theorems 4–7** (Tiers 1–4 candidate monomial and relevant divisor reductions). |
| `ImprovedLGB.lean` | **Algorithm 3 (`improvedLgb`)**, equivalence and correctness, compiling formalization-note disproofs, and intended-domain non-vacuity witnesses. |

## Paper-to-Lean Map

All Lean identifiers below are in `namespace Papers.arxiv_2505_10246`.

| Paper item (`main.tex`) | Lean declaration |
| --- | --- |
| Def. 1 (Minimal Gröbner basis, `:156-162`) | `IsMinimalGroebnerBasis`, `IsMinimalGroebnerBasis.leadingMonomials_eq_minGenerators` |
| Def. 2 (`d`-Gröbner basis, `:164-175`) | `IsGroebnerBasisUpToDeg`, `IsMinimalGroebnerBasisUpToDeg` |
| Def. 3 (Hilbert function & series, `:189-199`) | `hilbertFunction`, `hilbertSeries` |
| Prop. 1 (Hilbert-series GB criterion, `:201-207`) | `isGroebnerBasis_iff_forall_hilbertFunction_eq`, `isGroebnerBasis_iff_hilbertSeries_eq` |
| Prop. 2 (Truncated Hilbert-series criterion, `:209-215`) | `isGroebnerBasisUpToDeg_iff_hilbertFunction_eq_le`, `isGroebnerBasisUpToDeg_iff_trunc_hilbertSeries_eq` |
| Remark 1 (Uniqueness of minimal leading monomials, `:217-223`) | `exists_isMinimalGroebnerBasis_leadingMonomials_eq` |
| Algorithm 1 (`HPS`, `:260-280`) | `hps`, `hps_eq_hilbertSeries`, `hps_minGenerators_eq_hilbertSeries` |
| Def. 4 (Weakly revlex ideal, `:306-308`) | `IsWeaklyRevLex` |
| Conjecture 1 (Moreno–Socías, `:310-312`) | `MorenoSociasConjecture` |
| Def. 5 (Positive part `[h(z)]`, `:316-322`) | `posPart` |
| Conjecture 2 (Fröberg, `:324-329`) | `FrobergConjecture`, `frobergSeries` |
| Theorem 1 (Pardue, `:331-333`) | `frobergConjecture_of_morenoSociasConjecture` |
| Algorithm 2 (`LGB`, `:356-376`) | `lgbStep`, `lgbState`, `lgb` |
| Theorem 2 (LGB correctness, `:380-405`) | `lgb_correct_of_isWeaklyRevLex`, `lgb_eq_leadingMonomials_of_isMinimalGroebnerBasis`, `lgb_correct_generic` |
| Theorem 3 (LGB termination, `:407-427`) | `lgb_terminates_of_isWeaklyRevLex`, `lgb_terminates_generic` |
| Section 3.1 Toy Example (`:430-460`) | `toyExample_hilbertSeries`, `toyExample_lgb` |
| Section 4.1 (`n ≤ m`, `:467-479`) | `degreeOfRegularity`, `degree_le_of_hilbertFunction_eq_zero`, `lgbState_eq_minGenerators_of_le`, `lgbState_eq_leadingMonomials_generic_of_le` |
| Section 4.2 (`n > m`, `:482-499`) | `macaulayBound`, `degree_le_macaulayBound_of_isWeaklyRevLex`, `lgbState_eq_minGenerators_of_gt`, `lgbState_eq_leadingMonomials_generic_of_gt` |
| Observation (`\widetilde{B}_d`, `:517`) | `reducedB_eq_sdiff_topN` |
| Theorem 4 (Tier 1, `:531-554`) | `tier1_eq` |
| Theorem 5 (Tier 2, `:568-604`) | `tier2_eq` |
| Theorem 6 (Tier 3, `:619-649`) | `tier3_eq` |
| Theorem 7 (Tier 4, `:740-759, 773`) | `tier4_eq`, `tier4_inter_eq` |
| Algorithm 3 (`LGB` improved, `:856-887`) | `improvedLgb`, `improvedLgbState_eq`, `improvedLgb_correct_of_isWeaklyRevLex`, `improvedLgb_correct_generic` |
| Intended-domain witnesses | `witness_overdetermined_toy`, `witness_underdetermined_ci` |

## Formalization Notes

1. **Graded reverse lexicographic tie-breaker (`main.tex:120`, `arXiv:2505.10246`)**:
   In Section 2.1 (`main.tex:120`), the equal-degree tie-breaker is written with `α_i < β_i` at the rightmost differing entry rather than the standard grevlex inequality `α_i > β_i`. Subsequent parts of the paper—including the Section 3.1 Toy Example (`main.tex:447,450`) and Theorems 5–6 (`main.tex:568-649`)—use standard grevlex (`α_i > β_i`). The formalization uses standard grevlex (`TauCeti.MonomialOrder.degRevLex`), and `ImprovedLGB.lean` records compiling counterexamples under standard Lean axioms showing that the literal `α_i < β_i` convention yields `x_1^2 < x_3^2` (`reversedGrevlex_disagrees_with_toyExample`) and causes Theorem 5 (Tier 2) to miss `x_2^3 ∈ B_3` for `L = {x_1^2, x_1 x_2}` (`reversedGrevlex_tier2_false`).

2. **Algorithm 3 degree bound and candidate lookup (`main.tex:865, 874`, `arXiv:2505.10246`)**:
   In Algorithm 3 (`main.tex:865`), the `n ≤ m` branch sets `D ← deg(H_{R/⟨F⟩}(z))`, omitting the `+ 1` stated in Section 4.1 (`main.tex:471`) and Section 7.1 prose (`main.tex:834`, "one more than the degree"). On the paper's own Section 3.1 Toy Example (`n = 3, m = 4, d = (2, 2, 3, 4)`), `H = 1 + 3z + 4z^2 + 3z^3` has degree `3`, so stopping at `d = 3` omits the three degree-4 minimal generators (`x_1 x_3^3, x_2 x_3^3, x_3^4`). Additionally, line 11 (`main.tex:874`) writes `B_d` instead of `\widetilde{B}_{d-1}` (matching Theorems 5–7), and at `d = 1` the element `1 ∈ \widetilde{B}_0` contains no variable, so Tier 1 (`B_1 = M_1`) applies. The formalization defines `improvedLgb` with the repaired bound `D = degreeOfRegularity` (`deg(H) + 1` for `n ≤ m`) and `\widetilde{B}_{d-1}` lookup, proves full correctness (`improvedLgb_correct_of_isWeaklyRevLex`, `improvedLgb_correct_generic`), and provides a compiling counterexample (`alg3_literal_bound_incomplete`) verifying that `D = 3` misses `x_3^4` on the Toy Example whereas `D = 4` recovers all seven generators.

3. **Theorem 7 generator-subset vs. ideal-intersection formulation (`main.tex:747, 756, 773`, `arXiv:2505.10246`)**:
   Theorem 7's displayed equation (`main.tex:747`) filters `\widetilde{M}_d` by non-membership in `⟨L_G^{(d-1)}⟩ ∩ ⟨x_t⟩`, while the proof (`main.tex:756`) and Section 6.2 (`main.tex:773`, Table 2) use the strictly smaller generator subset `(L_G^{(d-1)})_{x_t} = {l ∈ L_G^{(d-1)} | x_t ∣ l}`. Both the generator-subset form (`tier4_eq`) and the displayed ideal-intersection form (`tier4_inter_eq`) are proved.

4. **Experimental sections (`main.tex:653-716, 763-823, 903-944`)**:
   The computational runtime/memory benchmarks in Magma V2.28-4 (Tables 1–2 and Figures 1–2) are empirical evaluations rather than mathematical theorems; all mathematical definitions, propositions, remarks, algorithms, conjectures, and theorems (Propositions 1–2, Remark 1, Algorithms 1–3, Conjectures 1–2, Theorems 1–7, the Section 3.1 Toy Example, and Sections 4.1–4.2) are formalized.
