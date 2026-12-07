# Automatic Bounds on Constant Term Sequences Modulo Primes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Justin Offutt**, *"Automatic Bounds on Constant Term Sequences Modulo Primes"* (`arXiv:2504.19031v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of **Justin Offutt**, *"Automatic Bounds on Constant Term Sequences Modulo Primes"*, `arXiv:2504.19031v1` (submitted 2025-04-26).

---

### 1. Section 4.1 (`main.tex`, lines 329–332): Base-7 Digit-Reversed Index `225` vs. True Least Zero `81`

- **Compiled source statement (`arXiv:2504.19031v1`, Section 4.1, lines 329–332)**:
  For the univariate degree-$2$ Laurent polynomial
  $$P(t) = 4t^2 + 6t + 1 + 6t^{-1} + 0t^{-2} \in \mathbb{F}_7[t, t^{-1}]$$
  (obtained by reducing $32t^2 + 13t + 1 + 27t^{-1} + 35t^{-2} \in \mathbb{Z}[t, t^{-1}]$ modulo $7$), Section 4.1 states that the first zero of $A_7(n) = \mathrm{ct}(P(t)^n) \bmod 7$ occurs at $n_0 = 225$, giving a counterexample to Conjecture 2.3 since $225 > 7^2 = 49$.
- **Note**:
  At $n = 225$, direct computation gives $A_7(225) = 4 \neq 0$. Instead, the true least index with $A_7(n_0) = 0$ is $n_0 = 81$. In standard most-significant-first base-$7$ notation, $81 = (144)_7$, whereas reversing the base-$7$ digits gives $(441)_7 = 4 \cdot 7^2 + 4 \cdot 7 + 1 = 225$ (equivalently, in little-endian digit lists, `Nat.digits 7 81 = [4, 4, 1]` while `Nat.ofDigits 7 [4, 4, 1].reverse = 225`). Because $81 > 49 = 7^2$, the polynomial $P(t)$ remains a valid counterexample to Conjecture 2.3.
- **Lean counterexample and amended statement (`Papers/arxiv_2504_19031/Counterexamples.lean`)**:
  - Disproof of $A_7(225) = 0$ and digit-reversal relation: `Papers.arxiv_2504_19031.constantTermSeq_mainCounterexampleMod7_225`, `Papers.arxiv_2504_19031.constantTermSeq_mainCounterexampleMod7_225_ne_zero`, `Papers.arxiv_2504_19031.not_dvd_constantTermSeq_mainCounterexampleInt_225`, and `Papers.arxiv_2504_19031.digits_7_81_reverse_225`.
  - Sharp verified counterexample to Conjecture 2.3 at $n_0 = 81 > 49 = 7^2$: `Papers.arxiv_2504_19031.leastZero_mainCounterexampleMod7`, `Papers.arxiv_2504_19031.not_modUnivariateDegreeBoundConjecture`, and `Papers.arxiv_2504_19031.not_univariateDegreeBoundConjecture`.

---

### 2. Section 4.2 (`main.tex`, lines 342–359): Least Zeros Among the Ten Additional Polynomials `P₁`–`P₁₀`

- **Compiled source statement (`arXiv:2504.19031v1`, Section 4.2, lines 342–359)**:
  Section 4.2 lists ten reduced degree-$2$ Laurent polynomials $P_1, \dots, P_{10}$ over prime fields $\mathbb{F}_p$ as additional counterexamples to Conjecture 2.3 ($n_0 < p^{\deg(P)}$).
- **Note**:
  Computing the exact least zero $n_0$ of $A_p(n) = \mathrm{ct}[P_i(t)^n]$ over each stated field $\mathbb{F}_p$ shows that five of the ten polynomials genuinely violate $n_0 < p^{\deg(P)}$:
  - $P_2(t) = 3t^2 + 2 + 3t^{-1} + 3t^{-2} \in \mathbb{F}_5[t, t^{-1}]$: least zero $n_0 = 43 > 25 = 5^2$;
  - $P_3(t) = t^2 + t + 1 + t^{-1} + 2t^{-2} \in \mathbb{F}_3[t, t^{-1}]$: least zero $n_0 = 23 > 9 = 3^2$;
  - $P_7(t) = 3t + 1 + 4t^{-2} \in \mathbb{F}_5[t, t^{-1}]$: least zero $n_0 = 39 > 25 = 5^2$ (and $39 > 5^1 = 5$);
  - $P_8(t) = 2t^2 + 2t + 1 + 2t^{-1} + t^{-2} \in \mathbb{F}_3[t, t^{-1}]$: least zero $n_0 = 23 > 9 = 3^2$;
  - $P_{10}(t) = t^2 + 2t + 1 + 2t^{-1} + 2t^{-2} \in \mathbb{F}_3[t, t^{-1}]$: least zero $n_0 = 23 > 9 = 3^2$.

  The remaining five polynomials attain their first zero strictly below $p^{\deg(P)}$ over their stated fields:
  - $P_1(t) = t^2 + 2t + 3 + 10t^{-1} + 2t^{-2} \in \mathbb{F}_{11}[t, t^{-1}]$: least zero $n_0 = 28 < 121 = 11^2$;
  - $P_4(t) = 4t^2 + 4 + 4t^{-1} + t^{-2} \in \mathbb{F}_5[t, t^{-1}]$: least zero $n_0 = 24 < 25 = 5^2$;
  - $P_5(t) = 3t + 3 + 6t^{-1} + t^{-2} \in \mathbb{F}_7[t, t^{-1}]$: least zero $n_0 = 3 < 49 = 7^2$ (and $3 < 7^1 = 7$);
  - $P_6(t) = t^2 + 4 + 4t^{-1} + 9t^{-2} \in \mathbb{F}_{11}[t, t^{-1}]$: least zero $n_0 = 42 < 121 = 11^2$;
  - $P_9(t) = 4t^2 + t + 2 + 4t^{-1} + t^{-2} \in \mathbb{F}_5[t, t^{-1}]$: least zero $n_0 = 2 < 25 = 5^2$.
- **Lean counterexamples and verified classifications (`Papers/arxiv_2504_19031/Counterexamples.lean`)**:
  - Non-violation proofs for $P_1, P_4, P_5, P_6, P_9$: `Papers.arxiv_2504_19031.satisfies_bound_additionalPoly1`, `satisfies_bound_additionalPoly4`, `satisfies_bound_additionalPoly5`, `satisfies_bound_additionalPoly6`, and `satisfies_bound_additionalPoly9` (with exact least zeros `leastZero_additionalPoly1`, `leastZero_additionalPoly4`, `leastZero_additionalPoly5`, `leastZero_additionalPoly6`, and `leastZero_additionalPoly9`).
  - Bound-violation proofs for $P_2, P_3, P_7, P_8, P_{10}$: `Papers.arxiv_2504_19031.violates_bound_additionalPoly2`, `violates_bound_additionalPoly3`, `violates_bound_additionalPoly7`, `violates_pos_degree_bound_additionalPoly7`, `violates_bound_additionalPoly8`, and `violates_bound_additionalPoly10`.

---

### 3. Section 5, Proposition 5.1 (`\label{auto_bound}`, `main.tex`, lines 364–395): Lower-Bound Inequality $p^{\kappa(P, p) - 1} \le n_0$

- **Compiled source statement (`arXiv:2504.19031v1`, Section 5, Proposition 5.1, lines 364–369; Figure 4, lines 398–419; Section 6, lines 436–439)**:
  For a univariate Laurent polynomial $P(t) \in \mathbb{F}_p[t, t^{-1}]$, let $\kappa(P, p) \in \mathbb{N}$ denote the number of states in a minimal deterministic finite automaton computing $A_p(n) = \mathrm{ct}[P(t)^n] \bmod p$ from the base-$p$ representation of $n$. Proposition 5.1 states that if $A_p(n)$ ever takes the value $0$, then the index $n_0$ of the first zero satisfies
  $$p^{\kappa(P, p) - 1} \le n_0 < p^{\kappa(P, p)}$$
  (matching the upper bound $n_0 < p^{\kappa(P, p)}$ highlighted in the Abstract, line 64).
- **Note**:
  The upper bound $n_0 < p^{\kappa(P, p)}$ holds for every univariate Laurent polynomial $P(t) \in \mathbb{F}_p[t, t^{-1}]$ whose constant term sequence attains $0$. However, the lower bound $p^{\kappa(P, p) - 1} \le n_0$ does not hold in general: Case 1 of the proof (lines 376–379) observes that inputs of fewer than $\kappa(P, p)$ base-$p$ digits are not guaranteed to visit every state of the automaton, which shows only that the upper-bound exponent cannot in general be lowered below $\kappa(P, p) - 1$, not that a zero-outputting state cannot be reached in fewer steps. For example, for $p = 3$ and the symmetric degree-$1$ Laurent polynomial
  $$P(t) = t + 2 + t^{-1} \in \mathbb{F}_3[t, t^{-1}]$$
  (with all coefficients on $[-1, 1]$ nonzero in $\mathbb{F}_3^\times$), one has $A_3(0) = 1$, $A_3(1) = 2$, and $A_3(2) = 0$, so the first zero occurs at $n_0 = 2$. Because $A_3$ takes all $3$ distinct values of $\mathbb{F}_3$, any deterministic finite automaton with output computing $A_3$ (under any digit-ordering or zero-padding convention) has at least $3$ states ($\kappa(P, 3) = 3$), giving $3^{\kappa(P, 3) - 1} = 3^2 = 9 > 2 = n_0$.
- **Lean counterexample and amended statements (`Papers/arxiv_2504_19031/RowlandZeilberger.lean`)**:
  - Counterexample to $p^{\kappa(P, p) - 1} \le n_0$: `Papers.arxiv_2504_19031.lowerBoundCounterexamplePoly`, `firstZero_lowerBoundCounterexamplePoly`, `laurentAutomaticity_lowerBoundCounterexamplePoly`, `not_pow_laurentAutomaticity_sub_one_le_firstZero`, and representation-independently `two_lt_three_pow_card_sub_one_of_computes_counterexample`.
  - Sharp proved upper bound $n_0 < p^{\kappa(P, p)}$ and minimal $\kappa$-state `DFAO` tightness $p^{\kappa - 1} \le n_0 < p^\kappa$: `Papers.arxiv_2504_19031.firstZero_lt_pow_laurentAutomaticity`, `exists_firstZero_lt_pow_laurentAutomaticity`, `exists_firstZero_modConstantTermSeq_lt_pow_laurentAutomaticity`, and `exists_minimal_dfao_zmod_firstZero_ge_pow_sub_one`.

## Source & Attribution

- **Title**: *Automatic Bounds on Constant Term Sequences Modulo Primes*
- **Author(s)**: Justin Offutt
- **Copyright**: Copyright © 2025 Justin Offutt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19031 (`arXiv:2504.19031v1`, submitted 2025-04-26); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, motivating examples, finite-state automata, general first-zero bounds, and explicit polynomial counterexamples in `arXiv:2504.19031v1` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or unproved conditional hypotheses.

- **Section 3 (Methodology)** describes the randomized Sage search loop used empirically to locate candidate Laurent polynomials; its mathematical target (the univariate $p^{\deg(P)}$ shortest-zero conjecture) and every polynomial reported from that search in Section 4 are formalized and verified directly in `Counterexamples.lean`.
- Three minor statement discrepancies in `arXiv:2504.19031v1` (the base-$7$ digit-reversed index `225` vs. the true least zero `81 > 49` in Section 4.1, five non-violating polynomials among the ten listed in Section 4.2, and the lower-bound inequality in Proposition 5.1 alongside the proved upper bound $n_0 < p^{\kappa(P, p)}$) are documented with machine-checked counterexamples and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2504.19031v1`) | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Sections 1, 2 (Definition 2.1), 2.1, 2.2 (Figure 1) | `Papers/arxiv_2504_19031/Defs.lean` | Multivariate Laurent polynomials `AddMonoidAlgebra R (Fin m → ℤ)` and univariate Laurent polynomials `R[T;T⁻¹]`; constant term operators `mvConstantTerm` and `constantTerm`; constant term sequences `mvConstantTermSeq`, `constantTermSeq`, and `modConstantTermSeq`; symmetric Laurent degrees `mvLaurentDeg` and `laurentDeg`; origin-returning 2D cardinal lattice paths (`OriginReturningCardinalPath`) for $P(x, y) = x^{-1} + x + y^{-1} + y$ with path-counting bijection, $\binom{2k}{k}^2$ formula, odd vanishing, $A(6) = 400$, and the three illustrated 6-step paths; and the four-state base-$2$ output automaton `base2ExampleDFAO`. |
| Sections 2.2, 2.3 (Proposition 2.2), 5 (Proposition 5.1, Figure 4) | `Papers/arxiv_2504_19031/RowlandZeilberger.lean` | Multivariate $p$-th root Cartier operator `mvCartier`; Frobenius–Cartier constant term recurrence modulo $p$; the Rowland–Zeilberger automaton `rzDFAO` on `[-m, m]^r` of state size $p^{(2\deg(P)-1)^r}$; $p$-automaticity of multivariate and univariate constant term sequences modulo primes; unconditional proof of the Rowland–Zeilberger / Kohen bound $B_{P,p} = p^{p^{(2\deg(P)-1)^r}}$; minimal `DFAO` state count `laurentAutomaticity` $\kappa(P, p)$; proof of the upper bound $n_0 < p^{\kappa(P, p)}$; counterexample $P(t) = t + 2 + t^{-1} \in \mathbb{F}_3[t, t^{-1}]$ to the lower bound $p^{\kappa(P,p)-1} \le n_0$; and minimal $\kappa$-state `DFAO` sharpness $k^{\kappa-1} \le n_0 < k^\kappa$. |
| Sections 2.3 (Conjecture 2.3), 4.1, 4.2 | `Papers/arxiv_2504_19031/Counterexamples.lean` | Integer divisibility (`UnivariateDegreeBoundConjecture`) and finite-field (`ModUnivariateDegreeBoundConjecture`) formulations of Kohen's univariate $p^{\deg(P)}$ shortest-zero conjecture and their equivalence; computable three-state Cartier evaluator `degTwoEval` for symmetric degree-$\le 2$ Laurent polynomials over `ZMod p`; verification that $P(t) = 4t^2 + 6t + 1 + 6t^{-1} \in \mathbb{F}_7[t, t^{-1}]$ (modulo-$7$ reduction of $32t^2 + 13t + 1 + 27t^{-1} + 35t^{-2}$) has exact least zero $n_0 = 81 > 49 = 7^2$, refuting both conjecture formulations; and exact least-zero determinations for $P_1, \dots, P_{10}$. |
| Umbrella | `Papers/arxiv_2504_19031.lean` | Re-exports `Defs`, `RowlandZeilberger`, and `Counterexamples`. |

## Key Declarations (`namespace Papers.arxiv_2504_19031`)

- **Constant term sequences and lattice walks**: `mvConstantTermSeq`, `constantTermSeq`, `modConstantTermSeq`, `mvLaurentDeg`, `laurentDeg`, `cardinalWalkPoly`, `OriginReturningCardinalPath`, `mvConstantTermSeq_cardinalWalkPoly_eq_card`, `mvConstantTermSeq_cardinalWalkPoly_even`, `base2ExampleDFAO`, `isAutomatic_base2ExampleSeq`.
- **Rowland–Zeilberger automaton and automaticity bounds**: `mvCartier`, `rzDFAO`, `output_eval_rzDFAO`, `isAutomatic_mvConstantTermSeq_zmod`, `isAutomatic_modConstantTermSeq`, `rowlandZeilbergerBound`, `exists_zero_lt_rowlandZeilbergerBound`, `exists_firstZero_bound_mvLaurent`, `laurentAutomaticity`, `firstZero_lt_pow_laurentAutomaticity`, `exists_firstZero_lt_pow_laurentAutomaticity`.
- **Degree-bound conjecture and explicit counterexamples**: `UnivariateDegreeBoundConjecture`, `ModUnivariateDegreeBoundConjecture`, `univariateDegreeBoundConjecture_iff_mod`, `mainCounterexampleInt`, `mainCounterexampleMod7`, `leastZero_mainCounterexampleMod7`, `not_univariateDegreeBoundConjecture`, `not_modUnivariateDegreeBoundConjecture`, `violates_bound_additionalPoly2`, `violates_bound_additionalPoly3`, `violates_bound_additionalPoly7`, `violates_bound_additionalPoly8`, `violates_bound_additionalPoly10`.
