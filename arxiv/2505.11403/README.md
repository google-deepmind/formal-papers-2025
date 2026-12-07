# Novel Constructions of Words with Strong Avoidance Properties and their Combinatorial Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below apply to the compiled LaTeX source `full_research_paper.tex` of Duaa Abdullah and Jasem Hamoud, *Novel Constructions of Words with Strong Avoidance Properties and their Combinatorial Analysis* (`arXiv:2505.11403v1`).

### 1. Proof of Theorem 2.6, Case 1: Length-3 Factor Form (`full_research_paper.tex:217`)

- **Note**: In the base case $m = 1$ of Theorem 2.6, line 217 of `full_research_paper.tex` states: *"More precisely, any factor of length $3$ in $W_{A, \sigma, a_0}$ is of the form $x \sigma(x) \sigma^2(x)$."* The argument treats two consecutive length-$2$ factors $u_1 u_2$ and $u_2 u_3$ as both being aligned $\psi_{A, \sigma}$-images of single letters, which omits factors starting at odd indices in $W_{A, \sigma, a_0}$ that straddle consecutive $2$-blocks $\psi_{A, \sigma}(x) = x\sigma(x)$ and $\psi_{A, \sigma}(y) = y\sigma(y)$. Note that line 216 already begins with an unaligned expression $\sigma(x_0) x_1 \sigma(x_1)$ before line 217 asserts the aligned form for every length-$3$ factor.
- **Counterexample (`Papers/arxiv_2505_11403/Avoidance.lean`)**: For $A = \mathrm{Fin}\, 3$, the cyclic permutation $\sigma(x) = x + 1 \pmod 3$, and $a_0 = 0$, the prefix of $W_{A, \sigma, 0}$ begins
  $$0, 1, 1, 2, 1, 2, 2, 0, \dots$$
  so the length-$3$ factor starting at index $1$ is $[1, 1, 2]$, which is not equal to $[x, \sigma(x), \sigma^2(x)]$ for any $x \in \mathrm{Fin}\, 3$. Formalized in `Papers.arxiv_2505_11403.erratum_case1_length_three_factor_counterexample`.
- **Amended proof**: The statement of Theorem 2.6 (`Papers.arxiv_2505_11403.cyclicShiftWord_isStronglyFreeInf`) holds without modification. For $m = 1$, comparing a length-$3$ strongly $(3, \sigma^j)$-repetition either at an even starting index $r = 2k$ (positions $2k$ and $2k+1$) or at an odd starting index $r = 2k + 1$ (positions $2k+2 = 2(k+1)$ and $2k+3$) directly gives $\sigma(W(k')) = \sigma^j(W(k'))$ and hence $j \equiv 1 \pmod N$. Formalized in private lemma `not_strongly_repetition_three_base_one` (`Papers/arxiv_2505_11403/Avoidance.lean`).

### 2. Conjecture 2.8: Eventual Linear Complexity Formula (`full_research_paper.tex:261–264`)

- **Note**: Conjecture 2.8 states that for $N \ge 3$ and a cyclic permutation $\sigma$ of $A$, the factor complexity $p(k)$ of $W_{A, \sigma, a_0}$ is linear and, specifically, for sufficiently large $k$, satisfies
  $$p(k) = (N - 1)k + C_N$$
  for some constant $C_N$ depending on $N$. While the qualitative linear growth claim $p(k) = \Theta(k)$ is true, the specific formula $p(k) = (N - 1)k + C_N$ for large $k$ is false for every alphabet size $N \ge 3$ and every integer constant $C_N \in \mathbb{Z}$. For any $k \ge 1$ and $M = k + 1$, every ordered pair $(i, j) \in \mathrm{Fin}\, N \times \mathrm{Fin}\, N$ occurs as the final two symbols $(\sigma^i(a_0), \sigma^j(a_0))$ of a length-$(k+1)$ factor ending at $q 2^M$ for a suitable $q \ge 1$, giving $N^2$ distinct factors of length $k+1$ whose length-$k$ prefixes form only $N$ distinct factors of length $k$. Consequently, for every $k \ge 1$,
  $$p(k + 1) - p(k) \ge N(N - 1) > N - 1,$$
  which prevents $p(k)$ from eventually matching $(N - 1)k + C_N$ (whose first difference is $N - 1$).
- **Counterexamples (`Papers/arxiv_2505_11403/FactorComplexity.lean`)**:
  - `Papers.arxiv_2505_11403.not_exists_real_linear_formula_of_ge_three` and `Papers.arxiv_2505_11403.not_exists_linear_formula_of_ge_three`: disprove eventual equality to $(N - 1)k + C$ (for any `C : ℝ` or `C : ℤ`) for every alphabet `α` with `3 ≤ Fintype.card α`, single-cycle permutation `σ`, and initial symbol `a₀`.
  - `Papers.arxiv_2505_11403.not_cyclicShiftComplexityConjecture`: disproves the universe-polymorphic predicate `Papers.arxiv_2505_11403.CyclicShiftComplexityConjecture`.
  - `Papers.arxiv_2505_11403.erratum_conjecture_formula_fin3_false`: concrete witness for $N = 3$ on `Fin 3` with $\sigma(x) = x + 1 \pmod 3$ and $a_0 = 0$.
- **Formalized statement**: Qualitative linear factor complexity holds for all $N \ge 2$ (`Papers.arxiv_2505_11403.asymptoticEquiv_oneSidedComplexity_cyclicShiftWord`, establishing `InfiniteWord.AsymptoticEquiv (InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀)) id`), supported by the explicit bounds $N + N(N - 1)(k - 1) \le p(k) < 2N^2 k$ for all $k \ge 1$ (`Papers.arxiv_2505_11403.add_mul_sub_one_le_oneSidedComplexity`, `Papers.arxiv_2505_11403.oneSidedComplexity_cyclicShiftWord_lt`).

## Source & Attribution

- **Title**: Novel Constructions of Words with Strong Avoidance Properties and their Combinatorial Analysis
- **Authors**: Duaa Abdullah, Jasem Hamoud
- **Source**: [arXiv:2505.11403v1](https://arxiv.org/abs/2505.11403) (`arXiv:2505.11403v1`, submitted 2025-05-16)
- **Copyright**: Copyright © 2025 Duaa Abdullah, Jasem Hamoud (retained under the source license)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source material is licensed under CC BY 4.0 and provided as-is without warranties (see Section 5 of CC BY 4.0 at the legal code URL above).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2505_11403.lean` and `Papers/arxiv_2505_11403/*.lean`), and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint `arXiv:2505.11403v1`. All definitions, theorem statements, and proofs have been translated and formalized in Lean 4, with documented errata and disproofs where source statements required adjustment. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory formalizes the mathematical definitions, avoidance theorems, synchronization lemma, factor complexity bounds, and complexity conjecture analysis in Section 2.1 of Duaa Abdullah and Jasem Hamoud, *Novel Constructions of Words with Strong Avoidance Properties and their Combinatorial Analysis* (`arXiv:2505.11403v1`). All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

Section 1 (historical survey and background definitions of combinatorics on words and symbolic dynamics) and Sections 3–4 (open future-work discussion and conclusion) contain background exposition and open research directions rather than numbered theorems or lemmas, and therefore have no separate theorems to formalize. In Section 2.1, Theorem 2.6 and Lemma 2.7 are proved directly by binary digit-sum and 2-adic valuation analysis together with even-length halving, bypassing the auxiliary length-3 factor claim in Case 1 of the preprint's proof (see `## Formalization Notes`). For Conjecture 2.8, both the true qualitative linear growth (`p ~ id` for every alphabet size `N ≥ 2`) and the disproof of the specific eventual formula `p(k) = (N - 1)k + C_N` for `N ≥ 3` are established.

## Module Structure

- [`Papers/arxiv_2505_11403.lean`](Papers/arxiv_2505_11403/): Top-level module re-exporting all Section 2.1 declarations.
- [`TwistedRepetition.lean`](Papers/arxiv_2505_11403/TwistedRepetition.lean):
  - Definition 2.1: `Papers.arxiv_2505_11403.twistedWord` ($w^{(\delta)}$) with letterwise, concatenation, length, identity, and composition API lemmas.
  - Definition 2.2: `Papers.arxiv_2505_11403.IsStronglyRepetition`, `Papers.arxiv_2505_11403.IsStronglyFree`, and `Papers.arxiv_2505_11403.IsStronglyFreeInf`, together with coordinate and slice characterizations.
  - Remark 2.3: equivalence of strong `(k, id)`-repetitions and strong `(k, id)`-freeness with classical `k`-power-freeness (`isStronglyRepetition_one_perm_iff`, `isStronglyFree_one_perm_iff`, `isStronglyFreeInf_one_perm_iff`).
  - Example 2.4: verification of the strongly `(3, δ)`-repetition `[0, 1, 1, 2, 2, 0]` over `Fin 3` (`example_strongly_repetition_fin3`).
  - Definition 2.5: 2-uniform cyclic shift morphism `Papers.arxiv_2505_11403.cyclicShiftMorphism` ($\psi_{A, \sigma}(a) = a\sigma(a)$), word-expansion injectivity and twisting commutation (`expandWord_cyclicShiftMorphism_injective`, `twistedWord_expandWord_cyclicShiftMorphism`), infinite fixed point `Papers.arxiv_2505_11403.cyclicShiftWord` ($W_{A, \sigma, a_0}$), prefix convergence (`iterWord_cyclicShiftMorphism_eq_infPrefix`), binary digit-sum closed form (`cyclicShiftWord_eq_pow_sum_digits`), identification with the Thue–Morse word on `Bool` (`cyclicShiftWord_bool_swap`), and the single-cycle `Fin 3` witness (`isCycleOn_addRight_one_fin3`).
- [`Avoidance.lean`](Papers/arxiv_2505_11403/Avoidance.lean):
  - Theorem 2.6: `Papers.arxiv_2505_11403.cyclicShiftWord_isStronglyFreeInf_of_not_modEq`, `Papers.arxiv_2505_11403.cyclicShiftWord_isStronglyFreeInf_zpow`, and `Papers.arxiv_2505_11403.cyclicShiftWord_isStronglyFreeInf` — for `N = Fintype.card α ≥ 3`, a single-cycle permutation `σ`, any `a₀ : α`, and any exponent `j` with `j ≢ 1 (mod N)`, `cyclicShiftWord σ a₀` is strongly `(3, σ ^ j)`-free, proved by infinite descent via `cyclicShiftWord_synchronization` and commutation of `σ` with `σ ^ j`.
  - Lemma 2.7 (Synchronization Lemma): `Papers.arxiv_2505_11403.cyclicShiftWord_synchronization`, proved constructively via `Papers.arxiv_2505_11403.cyclicShiftWord_synchronization_dichotomy` (with intended-domain non-vacuity witness `synchronization_dichotomy_witness_fin3`).
  - Sharpness witness at `j = 1` on `Fin 3`: `Papers.arxiv_2505_11403.cyclicShiftWord_not_strongly_free_one` (factor `[2, 0, 1]` at index `6`).
  - Proof-step counterexample for Case 1 of Theorem 2.6: `Papers.arxiv_2505_11403.erratum_case1_length_three_factor_counterexample`.
- [`FactorComplexity.lean`](Papers/arxiv_2505_11403/FactorComplexity.lean):
  - Factor complexity linear upper bound (`oneSidedComplexity_cyclicShiftWord_lt`), stepwise lower bound (`mul_sub_one_le_oneSidedComplexity_succ_sub`: `N(N - 1) ≤ p(k + 1) - p(k)`), linear lower bound (`add_mul_sub_one_le_oneSidedComplexity`), and qualitative linear asymptotic equivalence `p ~ id` (`asymptoticEquiv_oneSidedComplexity_cyclicShiftWord`).
  - Conjecture 2.8 (`Papers.arxiv_2505_11403.CyclicShiftComplexityConjecture`): refutation of the specific eventual formula `p(k) = (N - 1)k + C_N` (over arbitrary `C_N : ℝ` and `C_N : ℤ`) for every `N ≥ 3` (`not_exists_real_linear_formula_of_ge_three`, `not_exists_linear_formula_of_ge_three`, `not_cyclicShiftComplexityConjecture`, `erratum_conjecture_formula_fin3_false`).
  - Remark following Conjecture 2.8 (`N = 2` Thue–Morse values): `oneSidedComplexity_thueMorse_{one,two,three,four,five}` verifying `p(1) = 2`, `p(2) = 4`, `p(3) = 6`, `p(4) = 10`, `p(5) = 12`.
- `## Formalization Notes`: Documented discrepancies in `arXiv:2505.11403v1`, compiling counterexamples, and amended statements.
