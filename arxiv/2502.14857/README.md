# A Correlation Inequality on Three Functions (`arXiv:2502.14857v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kada K Williams, *"A Correlation Inequality on Three Functions"*, `arXiv:2502.14857v2`.

## Formalization Notes

The notes below record a minor typographical discrepancy noted during the Lean 4 formalization of Kada K Williams, *"A Correlation Inequality on Three Functions"*, `arXiv:2502.14857v2` (`main.tex`). All mathematical theorems, bounds, and counterexample constructions in the paper hold as intended.

### 1. Section 2 concluding comparison (`main.tex`, line 79, `arXiv:2502.14857v2`)

- **Source location**: `main.tex`, Section 2 (*Proof that Conjecture 2 is false*), line 79 (`arXiv:2502.14857v2`).
- **Source text**: For the explicit upward-closed set systems $X, Y, Z \subseteq Q_5$ of common density $\rho = \frac{1}{2}$, the final sentence of Section 2 states:
  > "Thus, $|S_1|=5+5+3=13$, which is larger than $\frac49\cdot 2^5=12$."
- **Note**: On $Q_5$, $\frac{4}{9} \cdot 2^5 = \frac{128}{9} = 14.\overline{2}$, so $\frac{4}{9} \cdot 2^5 \neq 12$ and $|S_1| = 13 < \frac{4}{9} \cdot 2^5$. Here $\frac{4}{9}$ (the constant from Kahn's Conjecture 4, achieved by $3\rho(1-\rho)^2$ at $\rho = \frac{1}{3}$) is a typographical slip for $\frac{3}{8}$, which is the value of Conjecture 2's density bound $3\rho(1-\rho)^2$ at $\rho = \frac{1}{2}$:
  $$3 \cdot \frac{1}{2} \cdot \left(1 - \frac{1}{2}\right)^2 \cdot 2^5 = \frac{3}{8} \cdot 32 = 12 < 13.$$
  Consequently, the $Q_5$ triple $(X, Y, Z)$ refutes Conjecture 2 at $\rho = \frac{1}{2}$ exactly as Section 2 intends, while still satisfying Kahn's $\frac{4}{9}$ bound.
- **Lean verification on the paper's $Q_5$ construction**:
  - `Papers.arxiv_2502_14857.four_ninths_mul_two_pow_five_ne_twelve` and `Papers.arxiv_2502_14857.section2_card_exactlyOne_lt_four_ninths_two_pow` (`Papers/arxiv_2502_14857/Defs.lean`) verify on the paper's upward-closed systems `section2X`, `section2Y`, `section2Z` in `Finset (Finset (Fin 5))` (each of cardinality $16 = \frac{1}{2} \cdot 2^5$, satisfying all standing and local assumptions of Section 2) that `(4 : ℝ) / 9 * 2 ^ 5 ≠ 12` and `(#(exactlyOne section2X section2Y section2Z) : ℝ) < 4 / 9 * 2 ^ 5`.
- **Amended statement in Lean**:
  - `Papers.arxiv_2502_14857.three_eighths_mul_two_pow_five_eq_twelve`, `Papers.arxiv_2502_14857.section2_card_exactlyOne_gt_equal_bound`, `Papers.arxiv_2502_14857.not_equalDensityConjectureAt_five`, and `Papers.arxiv_2502_14857.not_equalDensityConjecture` (`Papers/arxiv_2502_14857/Defs.lean`) establish `(3 : ℝ) * (1 / 2) * (1 - 1 / 2) ^ 2 * 2 ^ 5 = 12 < 13 = #(exactlyOne section2X section2Y section2Z)`, giving a counterexample to Conjecture 2.

## Source & Attribution

- **Title**: *A Correlation Inequality on Three Functions*
- **Author(s)**: Kada K Williams (Kada Williams)
- **Copyright**: Copyright © 2025 Kada Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.14857 (`arXiv:2502.14857v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, theorems, counterexample constructions, and proofs in `arXiv:2502.14857v2` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using zero external megatheorems and zero open-conjecture assumptions:

1. **Harris–Kleitman and Two-System Independence (`Section 1`)**: For upward-closed set systems $X, Y \subseteq Q_n = \mathcal{P}([n])$ of densities $\alpha$ and $\beta$, $|X \cap Y| \ge \alpha \beta 2^n$, $|X^c \cap Y^c| \ge (1-\alpha)(1-\beta) 2^n$, and $|X \cap Y^c| + |X^c \cap Y| \le (\alpha + \beta - 2\alpha\beta) 2^n$, with equality if and only if $|X \cap Y| = \alpha \beta 2^n$.
2. **Independent Product Systems and $S_1$ (`Section 1`)**: For three upward-closed systems $X, Y, Z \subseteq Q_n$, $S_1$ denotes the set of subsets lying in exactly one of $X, Y, Z$. On $Q_{a+b+c} \cong Q_a \times Q_b \times Q_c$, independent coordinate pullbacks of common density $\rho$ satisfy $|S_1|/2^n = 3\rho(1-\rho)^2 \le \frac{4}{9}$ (attaining $\frac{4}{9}$ iff $\rho = \frac{1}{3}$).
3. **Refutation of the Equal-Density Conjecture in $Q_5$ (`Section 2`)**: Explicit upward-closed set systems $X, Y, Z \subseteq Q_5$ of common cardinality $16 = \frac{1}{2} \cdot 2^5$ achieve $|S_1| = 5 + 5 + 3 = 13 > 12 = 3 \cdot \frac{1}{2} (1 - \frac{1}{2})^2 \cdot 2^5$, refuting Conjecture 2.
4. **General Upper Bound and Weighted Five-Element Poset (`Section 3`)**: Using the occupancy-density linear program $(s_0, s_1, s_2, s_3)$ together with triple and complement Harris–Kleitman inequalities, any three upward-closed systems $X, Y, Z \subseteq Q_n$ of common density $\rho$ satisfy
   $$\frac{|S_1|}{2^n} \le 3\rho \cdot \frac{1 - \rho}{1 + \rho} \le 9 - 6\sqrt{2} \approx 0.515,$$
   maximized at $\rho = \sqrt{2} - 1 \approx 0.414$. Furthermore, the five-element weighted poset $P = \{a, A, p_1, p_2, p_3\}$ with weights $\frac{(1-p)^2}{1+p}$, $\frac{(1-p)p}{1+p}$, and $\frac{2p^2}{1+p}$ satisfies the weighted Harris–Kleitman inequality for all upward-closed subsets and attains $\frac{3p(1-p)}{1+p}$ on the three upward-closed arms $\{p_i, A\}$.
5. **Weighted Hypercubes, Dyadic Block Pullbacks, and the $Q_{21}$ Refutation of Kahn's Conjecture (`Section 4`)**: Modeling the biased hypercube $Q_n(p)$ via `ProbabilityTheory.setBernoulli`, proving the FKG inequality and exact measure preservation of dyadic block projections $Q_{m v} \to Q_m(|I|/2^v)$, analyzing the trimmed-threshold systems in $Q_n(p)$ (whose $S_1$-measure equals $\frac{4}{9}$ at $p = \frac{1}{3}$ and $\frac{468975}{1048576} > 0.447 > \frac{4}{9}$ at $(n, l, p) = (7, 3, \frac{3}{8})$), pulling back to $Q_{21}$ along $I = \{\{1,2\},\{1,3\},\{1,2,3\}\} \subset Q_3$, and incrementing $f^{-1}(Z)$ one maximal subset at a time inside $f^{-1}(Z \cup (X \cap Y))$ yields three upward-closed systems in $Q_{21}$ of common cardinality $786432 = \frac{3}{8} \cdot 2^{21}$ with $|S_1| = 937950$ and density $\frac{468975}{1048576} > 0.447 > \frac{4}{9}$, refuting Kahn's Conjecture 4.
6. **Component-Wise Open Questions (`Section 5`)**: The two open questions of Narayanan, Kahn, and Spirkl asking whether all three disjoint summands of $S_1$ can simultaneously exceed density $\frac{4}{27}$ or $0.153$ for equal-sized upward-closed systems are stated as `Prop` definitions (`NarayananKahnSpirklQuestion` and `StrongComponentDensityQuestion`) along with their logical implications.

## Module Structure

| Module | Paper Coverage | Key Declarations (`namespace Papers.arxiv_2502_14857`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_14857/Defs.lean` | Sections 1, 2, 5 | `harris_kleitman`, `card_inter_compl_add_card_compl_inter_le`, `exactlyOne`, `cubeProdOrderIso`, `density_exactlyOne_prodLift_eq`, `three_mul_one_sub_sq_le_four_ninths`, `EqualDensityConjecture`, `KahnConjecture`, `section2X`, `section2Y`, `section2Z`, `not_equalDensityConjecture`, `NarayananKahnSpirklQuestion`, `StrongComponentDensityQuestion` |
| `Papers/arxiv_2502_14857/UpperBound.lean` | Section 1, Section 3 | `occupancySet`, `occupancyDensity`, `rho_mul_occupancyDensity_two_le`, `one_sub_rho_mul_occupancyDensity_one_le`, `lp_s1_upper_bound`, `card_exactlyOne_div_two_pow_le`, `card_exactlyOne_div_two_pow_le_nine_sub_six_sqrt_two`, `FivePoset`, `fivePoset_harris_kleitman`, `fivePosetMeasure_exactlyOne_arms` |
| `Papers/arxiv_2502_14857/Counterexample.lean` | Section 4 (`\label{Kahn}` counterexample) | `bernoulliCubeProb`, `bernoulliCubeProb_mul_le_inter_of_isUpperSet`, `dyadicBlockMap`, `card_dyadicPullback_div_two_pow`, `measurePreserving_setDyadicBlockMap`, `thresholdTrimmed`, `bernoulliCubeProb_exactlyOne_eq_qFormula`, `binomial_split_sum_eq_one`, `qFormula_one_third`, `bernoulliCubeProb_exactlyOne_q7`, `exists_isUpperSet_card_eq_between`, `kahnCounterexampleZ`, `density_exactlyOne_kahnCounterexample`, `not_kahnConjectureAt_twentyOne`, `not_kahnConjecture` |
| `Papers/arxiv_2502_14857.lean` | Top-level paper export | Re-exports `Defs`, `UpperBound`, and `Counterexample` |

## Source Statement Notes

See `## Formalization Notes` for a note on the typographical constant `\frac49\cdot 2^5=12` (in place of `\frac38\cdot 2^5=12`) at the end of Section 2 (`main.tex`, line 79).
