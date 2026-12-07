# Formalization of `arXiv:2510.15758v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"The Diophantine problem for addition and divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$"* (`arXiv:2510.15758v1`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Natalia Hormazábal and Carlos Martínez-Ranero, *"The Diophantine problem for addition and divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$"* (`arXiv:2510.15758v1`), together with formal counterexamples and sharp amended formulations.

### 1. Section 5, Equations (3)–(4) (Theorem 5.1, `main.tex` lines 346–379): Unshifted Formula Fails at `(i, -1)` over `ℚ(i)`

- **Compiled claim (`arXiv:2510.15758v1`, `main.tex` lines 346–375, 379)**:
  The paper defines $\varphi_{\rm sq}(x, y)$ by
  $$(x = 0 \wedge y = 0) \vee \bigvee_{\alpha \in J} (x = \pm p^{-\alpha} \wedge y = p^{-2\alpha}) \vee \exists \varepsilon (\varepsilon \mid 1 \wedge \varphi_\infty(\varepsilon)) \wedge \psi(x, y),$$
  where $\psi_4(\varepsilon_2): \varepsilon_1 = \varepsilon^{17}$, $\psi_5(x, y, \varepsilon_1)$ uses $\varepsilon_1^2$, and lines 375 and 379 write $\alpha \in I$ (`\{0,\dots,4\}^k`) in place of $J$ (`\{0,\dots,6\}^k`).
- **Counterexample (`Papers.arxiv_2510_15758.not_phiZeroCond_gaussianI` in `MainResults.lean`)**:
  Even after repairing parenthesization, changing $I$ to $J$, eliminating $\varepsilon_1^2$ as a unit product $\varepsilon_2 = \varepsilon_1 \cdot \varepsilon_1$, and adding nonzero guards $x \neq 0 \wedge y \neq 0$, the unshifted formula `PhiZeroCond` fails over $K = \mathbb{Q}(i)$ (`GaussianField`) with $S = \{(1 + i)\}$ (`{gaussianDyadicPrime}`) at the square pair $(x, y) = (i, -1)$:
  1. $i^2 = -1$ and $i \neq 0$;
  2. $p^\alpha i \neq \pm 1$ for every $\alpha \in J$ (squaring yields $(p^\alpha)^2 + 1 = 0$, impossible in $\mathbb{Q}(i)$);
  3. In the third disjunct, taking $\alpha = (0, \dots, 0) \in J$ ($p^\alpha = 1$) in $\psi_2(y, \varepsilon)$ forces $(-1) + 1 = 0 \mid \varepsilon - 1$, hence $\varepsilon = 1$, which contradicts $\varphi_\infty(\varepsilon)$ (`¬ IsOfFinOrder ε`).
  More generally, for any imaginary quadratic field containing $i$ and any $\alpha \in J$, the square $(x, y) = (\pm i p^{-\alpha}, -p^{-2\alpha})$ fails `PhiZeroCond`.
- **Adjusted formulation (`PhiSqCond` and `phiSqCond_iff_sq` in `SquareCondition.lean`)**:
  Define $\varphi_{\rm sq}(x, y) := \varphi_0(x, y) \vee \varphi_0(x + 1, y + 2x + 1)$. By `not_sq_eq_neg_one_add_one` (under any complex embedding $K \hookrightarrow \mathbb{C}$, $(p^\alpha x)^2 = -1$ forces $\operatorname{Re}(x) = 0$, so $\operatorname{Re}(x + 1) = 1 \neq 0$ and $(p^\beta(x + 1))^2 \neq -1$ for all $\beta \in J$), every square $(x, x^2)$ satisfies at least one of the two disjuncts while preserving unconditional soundness.

### 2. Section 5, Soundness Reduction and Claim A (`main.tex` lines 379–396): Missing `y ≠ 0` Guard

- **Compiled claim (`arXiv:2510.15758v1`, `main.tex` lines 379–396)**:
  Line 379 reduces the soundness direction to the case $x \neq 0$ and $x \neq \pm p^{-\alpha}$ without ruling out $y = 0$. Claim A (`main.tex` line 385, proof line 388) then assumes $x, y \in \mathcal{O}_{K,S}^* = \mathcal{O}_{K,S} \setminus \{0\}$, and line 396 applies Lemma 4.3 to $Y = p^{2\alpha} y$. (Line 390 also writes $-v_\mathfrak{p}(\varepsilon_1)/e(\mathfrak{p}:p_i)$ instead of $(v_\mathfrak{p}(\varepsilon_1) - v_\mathfrak{p}(x))/e(\mathfrak{p}:p_i)$ inside the forbidden exponent set.)
- **Witness (`Papers.arxiv_2510_15758.not_isKeyLemmaRepr_zero` in `MainResults.lean`)**:
  When $y = 0$, $Y = p^{2\alpha} y = 0 \notin \mathcal{O}_{K,S}^*$ fails Claim A's nonzero assumption $y \in \mathcal{O}_{K,S}^*$ and admits no `IsKeyLemmaRepr` denominator-clearing decomposition $Y = c / d$ (since $d \cdot 0 = c$ forces $c = 0$, contradicting $c \neq 0$ and $C < |c|$).
- **Adjusted formulation (`PhiZeroCond` and `exists_multiIndex_fin7_sInteger`)**:
  Include the positive-existential guard $x \neq 0 \wedge y \neq 0$ inside the third disjunct of `PhiZeroCond`, after which Claim A (`exists_multiIndex_fin7_sInteger`) and Lemma 4.3 (`exists_isKeyLemmaRepr`) apply verbatim.

### 3. Section 4, Lemma 4.3 (`main.tex` line 274): Literal `v_𝔭(a) ≥ 0 → v_𝔭(b) = 0` Side Condition

- **Compiled claim (`arXiv:2510.15758v1`, `main.tex` line 274)**:
  Lemma 4.3 asserts that every $x \in \mathcal{O}_{K,S}^*$ can be written $x = a / b$ with $a \in \mathcal{O}_{K,S}^*$, $b \in \mathcal{O}_K^*$, $v_\mathfrak{p}(a) > -h_K$ for all $\mathfrak{p} \in S$, $|a| > C$, and *"for every $\mathfrak{p} \in S$, if $v_\mathfrak{p}(a) \ge 0$, then $v_\mathfrak{p}(b) = 0$"*.
- **Counterexample (`Papers.arxiv_2510_15758.not_exists_literal_keyLemma_gaussian` in `LargeUnits.lean`)**:
  Over $K = \mathbb{Q}(i)$ (`h_K = 1`) with $S = \{(1 + i)\}$ and $x = (1 + i)^{-1}$, one has $v_\mathfrak{p}(x) = -1$. Any representation $x = a / b$ with $b \in \mathcal{O}_K^*$ and $v_\mathfrak{p}(a) > -1$ has $v_\mathfrak{p}(a) \ge 0$, so the literal condition $v_\mathfrak{p}(a) \ge 0 \implies v_\mathfrak{p}(b) = 0$ forces $v_\mathfrak{p}(b) = 0$, contradicting $v_\mathfrak{p}(a) - v_\mathfrak{p}(b) = -1$. More generally, in the proof's construction whenever $v_\mathfrak{p}(x) < 0$ and $\mathfrak{p}^{-v_\mathfrak{p}(x)}$ is principal, $\beta_\mathfrak{p} = -v_\mathfrak{p}(x) > 0$ gives $v_\mathfrak{p}(a) = 0$ and $v_\mathfrak{p}(b) > 0$.
- **Adjusted formulation (`IsKeyLemmaRepr` and `exists_isKeyLemmaRepr` in `LargeUnits.lean`)**:
  Replace the boundary implication with strict positivity $0 < v_\mathfrak{p}(a) \implies v_\mathfrak{p}(b) = 0$ (together with $0 \le v_\mathfrak{p}(x) \implies v_\mathfrak{p}(b) = 0$), which matches the case splits actually used in Lemma 4.4 and Section 5 Claim B.

### 4. Section 3, Lemma 3.1 (`main.tex` lines 200, 208–215): Missing Universal `z` Binder and `u_K` Notation

- **Compiled claim (`arXiv:2510.15758v1`, `main.tex` lines 200, 209, 214)**:
  Section 3 defines $u_K = \#\mathcal{O}_{K,S}^\times$ on line 200 (whereas $\mathcal{O}_{K,S}^\times$ is infinite whenever $S \neq \emptyset$—witnessed by `Papers.arxiv_2510_15758.exists_infiniteOrder_unit_dvd_sub_one` in `LargeUnits.lean`—and line 240 counts units in $\mathcal{O}_K^\times$), and Lemma 3.1 (lines 208–215) states *"For every $x, y \in \mathcal{O}_{K,S}^\times$"* while referencing a third unit $z \in \mathcal{O}_{K,S}^\times$ in $v_\mathfrak{p}(p^\beta z) \neq v_\mathfrak{p}(y)$. (Line 214 also writes $(v_\mathfrak{p}(z) - v_\mathfrak{p}(y))/e(\mathfrak{p}:p_i)$ instead of $(v_\mathfrak{p}(y) - v_\mathfrak{p}(z))/e(\mathfrak{p}:p_i)$.)
- **Adjusted formulation (`UnitMultiplication.lean`)**:
  Formalize `u_K` as `Nat.card (𝓞 K)ˣ` (`finite_units_ringOfIntegers`, with `card_units_ringOfIntegers_gaussianField` showing `u_{ℚ(i)} = 4`), quantify over all three $S$-units $x, y, z \in \mathcal{O}_{K,S}^\times$ in `exists_multiIndex_fin5_sUnit`, and define the excluded exponent via $(v_\mathfrak{p}(y) - v_\mathfrak{p}(z))/e(\mathfrak{p}:p_i)$.

## Source & Attribution

- **Title**: *The Diophantine problem for addition and divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$*
- **Author(s)**: Natalia Hormazábal, Carlos Martínez-Ranero
- **Copyright**: Copyright © 2025 Natalia Hormazábal, Carlos Martínez-Ranero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15758 (`arXiv:2510.15758v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All paper constructions and definability results—Section 2 (`y ≠ 0`), Section 3 (unit multiplication), Section 4 (large `S`-units and archimedean height bounds), Section 5 (`Theorem 5.1`, positive-existential definability of squaring in `(S.integer K, Language.addDvd)`), and the positive-existential definability of full multiplication (`Theorem 1.1`, Part 1)—together with the final undecidability deductions (`Theorem 1.1` Part 2, `Corollary 5.2`, and `Equation (1)` via `NumberField.shlapentokh_posExistDefinable_int_sInteger` in `PaperLib.NumberTheory.Diophantine.ShlapentokhSInteger`, formalizing Shlapentokh 2007, Ch. 7, Theorem 7.3.1 / Corollary 7.3.3 & Ch. 4, Theorem 4.2.4, and DPRM / Matiyasevich positive-existential undecidability) are proved unconditionally in Lean.

## Axioms

All declarations in `Papers.arxiv_2510_15758` rely exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, or custom/megatheorem axioms.

## Module Structure

### Paper Modules (`namespace Papers.arxiv_2510_15758`)

- `Papers/arxiv_2510_15758/LargeUnits.lean` — Section 4: `𝔭`-adic valuation calculus (`ord`), imaginary quadratic archimedean modulus (`archAbs`), squared product formula (`archAbs_sq_eq_finprod`), infinite-order congruent `S`-units (`exists_infiniteOrder_unit_dvd_sub_one`), finite torsion characterization, bounded-pole denominator clearing (`IsKeyLemmaRepr`, `exists_isKeyLemmaRepr`), archimedean height domination (`max_le_max_sq_of_dvd_sub_one`), and Gaussian counterexample `not_exists_literal_keyLemma_gaussian`.
- `Papers/arxiv_2510_15758/Distinctness.lean` — Section 2: upper and lower Dirichlet density calculus, proof that unramified degree-one primes have Dirichlet density `1`, Lenstra's upper-density bound (`upperDirichletDensity_lenstraPrimeSet_lt_one`) via Kummer extensions and Chebotarev density, non-unit linear progressions `p * x + b` (`exists_prime_and_offset_not_isUnit_sInteger`), and divisibility-addition equivalence for `y ≠ 0` and `y₁ ≠ y₂`.
- `Papers/arxiv_2510_15758/UnitMultiplication.lean` — Section 3, Remark 4.2, and Section 5 Claim A: rational primes below `S`, `primeMultiPow`, finiteness of `(𝓞 K)ˣ`, fibre bound `≤ 2`, `Fin 5` and `Fin 7` multi-index valuation avoidance (`exists_multiIndex_fin5_sUnit`, `exists_multiIndex_fin7_sInteger`), unit multiplication equivalence (`unitMulCond_iff`), unit-power chains (`isUnit_and_eq_pow_iff_chain`), and infinite-order unit criteria.
- `Papers/arxiv_2510_15758/SquareCondition.lean` — Section 5: complex-embedding shift lemma (`not_sq_eq_neg_one_add_one`), Claim B (`ord_cross_pow_le`), archimedean height contradiction (`eq_sq_of_div_cond`), and full equivalence `phiSqCond_iff_sq` for `PhiSqCond`.
- `Papers/arxiv_2510_15758/MainResults.lean` — `Language.addDvd` positive-existential definability of distinctness, unit multiplication, infinite-order units, squaring (`posExistDefinable₂_sq`), and multiplication (`posExistDefinable₃_mul`), undecidability of `Language.addDvd.posExistTheory`, `completeTheory`, `linearDivTheory`, and `LinearDivSystem.IsSolvable`, joint domain benchmark on `ℚ(i)` at `S = {(1 + i)}`, and formalization notes witnesses `not_phiZeroCond_gaussianI` and `not_isKeyLemmaRepr_zero`.

### Supporting General Modules (`PaperLib`)

- `PaperLib/NumberTheory/Diophantine/PosExistential.lean` — `Set.PosExistDefinable`, `FirstOrder.Language.addDvd`, affine combinators, squaring-to-multiplication reduction.
- `PaperLib/ModelTheory/Decidability/PositiveExistential.lean` — computable Gödel encoding of first-order formulas and positive-existential DPRM/Matiyasevich transfer.
- `PaperLib/NumberTheory/Diophantine/LinearDivSystem.lean` — inhomogeneous integer linear equation and divisibility systems (`FirstOrder.AddDvd.LinearDivSystem`) and `ConjDefinable`.
- `PaperLib/NumberTheory/Diophantine/PosExistentialUndecidability.lean` — DPRM undecidability of `Language.ring` and `Language.addDvd` theories and `LinearDivSystem.IsSolvable` under standard Lean axioms.
- `PaperLib/NumberTheory/Diophantine/ShlapentokhSInteger.lean` — Shlapentokh's `S`-integer `ℤ`-definability theorem (`nrComplexPlaces K ≤ 1`), undecidability corollaries, unconditional `(ℚ, ∅)` base case, and algebraically closed sharpness counterexample (`ℂ`).

## Paper-to-Lean Correspondence

| Compiled Source Item (`arXiv:2510.15758v1`) | Lean 4 Declaration (`Papers.arxiv_2510_15758.*`) |
|---|---|
| Eq. (1) (`main.tex` L83–88) | `not_computablePred_isSolvable_linearDivSystem`, `not_computablePred_linearDivTheory` |
| Theorem 1.1 (`main.tex` L102–104) | `posExistDefinable₃_mul`, `not_computablePred_posExistTheory_addDvd` |
| Definition 2.1 (`main.tex` L138–148) | `dirichletRatio`, `upperDirichletDensity`, `lowerDirichletDensity` |
| Lemma 2.2 (`main.tex` L154–156) | `unramifiedDegOnePrimes`, `hasDirichletDensity_unramifiedDegOnePrimes` |
| Theorem 2.3 (`main.tex` L159–170) | `lenstraPrimeSet`, `upperDirichletDensity_lenstraPrimeSet_lt_one` |
| Lemma 2.4 (`main.tex` L172–177) | `exists_prime_and_offset_not_isUnit_sInteger` |
| Lemma 2.5 (`main.tex` L179–194) | `ne_zero_iff_exists_dvd_add_eq_one`, `posExistDefinable₁_ne_zero`, `posExistDefinable₂_ne` |
| Lemma 3.1 (`main.tex` L208–217) | `exists_multiIndex_fin5_ord_ne`, `exists_multiIndex_fin5_sUnit` |
| Proposition 3.2 (`main.tex` L219–243) | `unitMulCond_iff`, `posExistDefinable₃_unitMul` |
| Lemma 4.1 (`main.tex` L250–255) | `exists_infiniteOrder_unit_dvd_sub_one` |
| Remark 4.2 (`main.tex` L259–261) | `not_isOfFinOrder_sUnit_iff`, `posExistDefinable₁_infiniteOrder_unit` |
| Lemma 4.3 (`main.tex` L273–287) | `IsKeyLemmaRepr`, `exists_isKeyLemmaRepr` |
| Lemma 4.4 (`main.tex` L299–325) | `exists_prime_gt_and_ord_eq_zero`, `max_le_max_sq_of_dvd_sub_one` |
| Theorem 5.1 (`main.tex` L337–520) | `ord_cross_pow_le`, `eq_sq_of_div_cond`, `PhiSqCond`, `phiSqCond_iff_sq`, `posExistDefinable₂_sq` |
| Corollary 5.2 (`main.tex` L523–527) | `not_computablePred_posExistTheory_addDvd`, `isUndecidable_completeTheory_addDvd` |

See `## Formalization Notes` for statement discrepancies found during formalization and their sharp amended formulations.
