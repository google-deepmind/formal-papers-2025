# Iterating Additive Polynomials Over Finite Fields (`arxiv-2502.19141`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled text of `main.tex` (`arXiv:2502.19141` v2; lines 1–594 before `\end{document}`).

### 1. Boundary Hypotheses in Theorem 4.1

- **Source location**: Section 4.1, Theorem 4.1 (`main.tex` lines 397–401).
- **Note**: Theorem 4.1 states that for any polynomial $f \in \mathbb{F}_q[X]$ not divisible by $X$, with squarefree part $f_0$, least $e \ge 1$ such that $f \mid f_0^e$, and $E = \mathrm{ord}(f_0)$, the $q$-linearized polynomial $A = L_f(X)$ satisfies $s_A(n) = E \cdot p^{\lceil \log_p(n e) \rceil}$ for all $n \ge 0$ and $c_A = E e$. Two edge-case hypotheses are omitted:
  1. **Constant nonzero $f$ ($\deg(f) = 0$)**: Taking $f = 1 \in \mathbb{F}_2[X]$, we have $X \nmid f$ and $A = L_1(X) = X$ (nonconstant of degree $1$, yet exceptional of the form $a X^{p^h}$). Here $f_0 = 1$, $E = 1$, $e = 1$, and $s_A(2) = 1$, whereas $E \cdot 2^{\lceil \log_2(2 \cdot 1) \rceil} = 2 \ne 1$ (and $c_A$ from Theorem 1.2 is inapplicable).
  2. **Zeroth iterate ($n = 0$)**: For $f = X^2 + X + 1 \in \mathbb{F}_2[X]$, we have $X \nmid f$ and $\deg(f) = 2 \ge 1$, with $E = \mathrm{ord}(f_0) = 3$. At $n = 0$, $A^{(0)}(X) = X$ gives $s_A(0) = 1$, while $\log_2(0 \cdot e)$ is undefined and $3 \cdot 2^k \ne 1$ for every $k \in \mathbb{Z}$.
- **Counterexamples & repair in Lean**:
  - `thm_special_counterexample_const` and `thm_special_counterexample_zero` in `Papers/arxiv-2502.19141/SpecialAdditive.lean`.
  - Amended statement `theorem_special` (and `splittingDegIter_qLinearizedMap_eq`, `limitConstant_qLinearizedMap_eq`) in `Papers/arxiv-2502.19141/SpecialAdditive.lean`, adding `1 ≤ f.natDegree` and `1 ≤ n`.

### 2. Fixed-$i$ "Only If" Step in the Proof of Theorem 1.2

- **Source location**: Section 3.1, Proof of Theorem 1.2 (`main.tex` lines 361–362).
- **Note**: In the proof of the equality criterion $c_A = s_A(1)/s_0$, the manuscript asserts at a fixed index $i \ge 0$ that $s_i = s_0 p^i$ holds if and only if $A_*^{(p^i)}(X)$ is not of the form $E(A(X))$ for some additive $E \in \mathbb{F}_q[X]$. The "only if" direction fails at a fixed $i$ when $A$ is inseparable: over $\mathbb{F}_2$, the non-exceptional additive polynomial $A(X) = (X^8 + X^4 + X^2 + X)^{32}$ has $s_A(1) = 4$, $s_0 = 1$, and companion polynomial $A_*(X) = (X^2 + X)^2$ satisfying $A_* \circ A^{(1)} = \mathcal{S}_{4, 6}$. At $i = 2$, $s_2 = 5 > 4 = s_0 \cdot 2^2$, yet $A \nmid A_*^{(4)}$, so $A_*^{(4)}$ is not of the form $E(A(X))$ for any additive $E$.
- **Impact & repair in Lean**: The main theorem itself holds because the universal equivalence across all $i \ge 0$ (`∀ i, s_i = s_0 p^i` iff $z \mapsto A_*(z)$ is not nilpotent over $\mathbb{F}_{q^{s_A(1)}}$) remains valid by passing to a larger power $p^{n+r}$.
  - Counterexample: `counterexample_fixed_plateau_only_if` in `Papers/arxiv-2502.19141/Example.lean`.
  - Repaired proof: `isNilpotent_companion_iff_exists_plateauMax_gt` and `companionPoly_limitConstant_le_and_eq_iff` in `Papers/arxiv-2502.19141/MainTheoremNilpotent.lean`.

### 3. Nonemptiness of $\mathcal{U}_0$ in the Proof of Theorem 1.6

- **Source location**: Section 4.2, Proof of Theorem 1.6 (`main.tex` lines 422–423).
- **Note**: For $B(X) = A(X) + b$ and $\mathcal{Z}_n$ the set of distinct roots of $B^{(n)}$ in $\overline{\mathbb{F}}_q$, the proof asserts that each intersection $\mathcal{U}_j := \mathcal{Z}_n \cap \mathbb{F}_{q^{M p^j}}$ ($M = s_B(1)$, $0 \le j \le t$) is an $\mathbb{F}_p$-affine space of dimension $\delta_j$ with $\#\mathcal{U}_j = p^{\delta_j}$. However, $\mathcal{U}_0$ can be empty: over $\mathbb{F}_2$ with $A(X) = X^2 + X$ and $B(X) = X^2 + X + 1$, we have $M = s_B(1) = 2$, yet $B^{(n)}(y) = 1 \ne 0$ for all $y \in \mathbb{F}_{2^2}$ and all $n \ge 2$, so $\mathcal{Z}_n \cap \mathbb{F}_{2^M} = \emptyset$.
- **Impact & repair in Lean**: Theorem 1.6 itself holds: whenever $\mathcal{U}_j$ is nonempty it is a coset of the $\mathbb{F}_p$-vector space $\mathcal{W}_j = \{y \in \mathbb{F}_{q^{Mp^j}} : A^{(n)}(y) = 0\}$, and in all cases $\#\mathcal{U}_j \le \#\mathcal{W}_j = p^{\delta_j}$ (together with the bound $\delta_j - j \le d n - t + 1$ accommodating the case $s_B(1) = p \cdot s_A(1)$).
  - Counterexample: `counterexample_initial_affine_space_empty` in `Papers/arxiv-2502.19141/Example.lean`.
  - Repaired proof: `ncard_rootSet_inter_extField_le` and `eq_ineq_and_dim_bounds` in `Papers/arxiv-2502.19141/AverageDegree.lean`.

## Source & Attribution

- **Title**: *Iterating additive polynomials over finite fields*
- **Author(s)**: Lucas Reis
- **Copyright**: Copyright © 2025 Lucas Reis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19141 (`arXiv:2502.19141v1`); DOI: https://doi.org/10.1017/S0013091525000173; Proceedings of the Edinburgh Mathematical Society 68 (2025) 795-810
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, examples, and remarks in the compiled text of `main.tex` (lines 1–594; uncompiled commented blocks and text after `\end{document}` are excluded). Every result is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms.

Two boundary hypotheses (`1 ≤ f.natDegree` and `1 ≤ n`) omitted from Theorem 4.1 in the source manuscript are made explicit in `Papers/arxiv-2502.19141/SpecialAdditive.lean`, and compiling counterexamples at $\deg(f) = 0$ and $n = 0$ (together with counterexamples to two intermediate proof steps) are recorded in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2502.19141.lean` | Paper root export | Imports and re-exports all paper modules |
| `Papers/arxiv-2502.19141/Basic.lean` | Sections 1–3, 4.2–4.3; Lemmas 2.1, 2.2, 3.1; Eq. (3) | `IsAdditivePoly`, `IsAffinePoly`, `IsExceptionalAdditive`, `IsExceptionalIterPoly`, `extField`, `splittingDeg`, `splittingDegIter`, `frobeniusDiffPoly`, `additive_dvd_iff_exists_comp`, `splits_extField_tfae_frobeniusDiffPoly` |
| `Papers/arxiv-2502.19141/LinearDynamics.lean` | Finite linear dynamics helper for Section 4.3 | `eventuallyZeroSubmodule`, `periodicSubmodule`, `isCompl_eventuallyZeroSubmodule_periodicSubmodule`, `natCard_periodicPts_eq_div` |
| `Papers/arxiv-2502.19141/PolynomialOrder.lean` | Multiplicative polynomial order helper for Section 4.1 | `polyOrder`, `squarefreePart`, `maxFactorMult`, `polyOrder_dvd_iff`, `polyOrder_pow_eq_mul_char_pow` |
| `Papers/arxiv-2502.19141/RemarkLinearLower.lean` | Remark 1.1 | `distinctRootCount_polyIterate_lower`, `exists_irred_and_splittingDegIter_lower_of_not_exceptional`, `splittingDegIter_eq_one_of_isExceptionalIterPoly` |
| `Papers/arxiv-2502.19141/MainTheoremCore.lean` | Theorem 1.2 items (i)–(v), Eq. (1) | `splittingDegIter_mul_char`, `exists_splittingDegIter_eq_mul_char_pow`, `splittingDegIter_add_C_mem`, `splittingRatio`, `plateauMax`, `limitConstant`, `clusterPts_splittingRatio_eq_Icc`, `clusterPts_splittingRatio_affine_subset_Icc`, `limitConstant_polyIterate`, `additiveEvalAddEnd` |
| `Papers/arxiv-2502.19141/MainTheoremNilpotent.lean` | Theorem 1.2 companion & nilpotence criterion, Eq. (2), Remark 1.4, Section 3.1.1 | `exists_companionPoly`, `companionPoly_limitConstant_le_and_eq_iff`, `theorem_main`, `reversedOrbit`, `isNilpotent_iff_forall_dvd_iterate`, `reversedOrbit_subset_of_isNilpotent`, `stepFunction_preimage_card`, `splittingDegIter_add_mem_of_le` |
| `Papers/arxiv-2502.19141/AverageDegree.lean` | Definition 1.5, Theorem 1.6, Eqs. (5)–(6) | `distinctIrredFactors`, `numDistinctIrredFactors`, `avgIrredFactorDeg`, `avgIrredFactorDeg_eq_of_separable_pow`, `theorem_main2` |
| `Papers/arxiv-2502.19141/PeriodicPoints.lean` | Theorem 4.2, Theorem 1.7 | `periodicPointMap`, `periodicPointCount`, `periodicPointRatio`, `isCompl_eventuallyZeroExtAddSubgroup_periodicExtAddSubgroup`, `periodicPointCount_eq_div`, `theorem_main3` |
| `Papers/arxiv-2502.19141/SpecialAdditive.lean` | Section 4.1, Theorem 4.1, Odoni's $X^p - X$ formula | `splittingDegIter_qLinearizedMap_X_pow_mul`, `splittingDegIter_qLinearizedMap_eq`, `limitConstant_qLinearizedMap_eq`, `theorem_special`, `splittingDegIter_X_pow_sub_X`, `thm_special_counterexample_const`, `thm_special_counterexample_zero` |
| `Papers/arxiv-2502.19141/Example.lean` | Example 1.3 over $\mathbb{F}_4$, non-vacuity & proof-step witnesses | `example13_galoisField_two_two`, `joint_nonvacuity_galoisField_two_two`, `counterexample_fixed_plateau_only_if`, `counterexample_initial_affine_space_empty` |
