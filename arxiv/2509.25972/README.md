# Roots in the Substitution Group and in the Group of Riordan Matrices with Ones in the Main Diagonal (`arXiv:2509.25972v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jorge Calero-Sanz and L. Felipe Prieto-Martínez, *"Roots in the substitution group and in the group of Riordan matrices with ones in the main diagonal"* (`arXiv:2509.25972v1`, `elsart_arxiv.tex`).

## Formalization Notes

Statement discrepancies identified while formalizing Jorge Calero-Sanz and L. Felipe Prieto-Martínez, *"Roots in the substitution group and in the group of Riordan matrices with ones in the main diagonal"* (`arXiv:2509.25972v1`, `elsart_arxiv.tex`), together with Lean counterexamples and amended statements.

---

### 1. Theorem 1, Equation (2.1d) — Off-by-One Matrix-Polynomial Weights

- **Source location**: `arXiv:2509.25972v1`, `elsart_arxiv.tex`, Section 2, Theorem 1, Equation (2.1d) (line 378).
- **Note**: For $n \ge 3$ and $k \ge 3$, Equation (2.1d) prints the matrix polynomial multiplying $\bm{c}_k$ as
  $$\bm{M}_k^{n-2} + 2\bm{M}_k^{n-3} + \dots + (n - 3)\bm{M}_k + (n - 2)\bm{I},$$
  i.e. with coefficients $1, 2, \dots, n - 3, n - 2$ (summed over $n - 2$ terms rather than $n - 1$). In the authors' own block-matrix calculation in the proof (line 459), the polynomial is correctly
  $$\sum_{j=0}^{n-2} (n - 1 - j)\bm{M}_k^j = \bm{M}_k^{n-2} + 2\bm{M}_k^{n-3} + \dots + (n - 2)\bm{M}_k + (n - 1)\bm{I}.$$
- **Counterexample**: Taking $\omega(X) = X + X^2 \in \mathcal{J}(\mathbb{Z})$ and $g = \omega^{[n]}$ for any $n \ge 3$ gives $\bm{M}_3 = [1]$, $\bm{c}_3 = [1]$, $\bm{r}_3 = [2]$, so replacing $(n - 1 - j)$ by $(n - 2 - j)$ misses $2(n - 1) \neq 0$ at degree $k = 3$ (`Papers.arxiv_2509_25972.erratum_eq_hell_off_by_one_int` in `Characterization.lean`).
- **Formalized statement**: `Papers.arxiv_2509_25972.pow_eq_iff_coeff_equations` (and `pow_eq_iff_coeff_equations_of_pos`) using `iterPolyMatrix ω k n = ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : Z) • (coreSubmatrix ω k) ^ j`.

---

### 2. Section 3.2, Proposition 8 — Printed Third Case for Square Roots in $\mathcal{L}_7'(\mathbb{Z}_2)$

- **Source location**: `arXiv:2509.25972v1`, `elsart_arxiv.tex`, Section 3.2, Proposition 8 (line 657).
- **Note**: The third bullet of Proposition 8 states "$g_4 = 1$, $g_5 = g_7 = 1$". In the paper's own proof (line 701), setting $\omega_2 = 1, \omega_3 = 0$ yields $g_4 = \omega_2 + \omega_2\omega_3 = 1$ and $g_5 = g_7 = \omega_3 + \omega_2\omega_3 = 0$.
- **Counterexample**: Over $\mathbb{Z}_2$:
  1. $g_{\mathrm{bad}}(X) = X + X^4 + X^5 + X^7$ satisfies $g_2 = g_3 = 0$, $g_4 = 1$, $g_5 = g_7 = 1$, yet $R_7(1, g_{\mathrm{bad}})$ has no square root in $\mathcal{L}_7'(\mathbb{Z}_2)$.
  2. $g_{\mathrm{good}}(X) = X + X^4$ satisfies $g_2 = g_3 = 0$, $g_4 = 1$, $g_5 = g_7 = 0$, and $R_7(1, g_{\mathrm{good}})$ admits the square root $R_7(1, X + X^2)$.
  Both facts are verified in `Papers.arxiv_2509_25972.erratum_prop_zmod_two_case_three` (`SubstitutionRoots.lean`).
- **Formalized statement**: `Papers.arxiv_2509_25972.exists_sq_principalSubmatrix_seven_iff_zmod_two` (and `exists_sq_mem_finiteUnitLagrangeSubgroup_seven_iff_zmod_two`), with third case $g_4 = 1, g_5 = g_7 = 0$.

---

### 3. Section 3.3, Proposition 11 — Explicit Degree-3 and Degree-4 Root Coefficient Formulas

- **Source location**: `arXiv:2509.25972v1`, `elsart_arxiv.tex`, Section 3.3, Proposition 11 (statement at line 789; proof at lines 807, 811, 817).
- **Note**: The $(3, 1)$-entry of $(R_4(1, \omega))^2$ is printed on line 807 as $2\omega_2 + 2\omega_3$ instead of $2\omega_2^2 + 2\omega_3$, leading to the printed formulas
  $$\omega_3 = \frac{g_3 - g_2}{2}, \qquad \omega_4 = \frac{8g_4 - 10g_2(g_3 - g_2) - g_2^3}{16}.$$
  From $g_2 = 2\omega_2$, $g_3 = 2\omega_3 + 2\omega_2^2$, and $g_4 = 2\omega_4 + 5\omega_2\omega_3 + \omega_2^3$, the exact formulas are
  $$\omega_3 = \frac{2g_3 - g_2^2}{4}, \qquad \omega_4 = \frac{8g_4 - 10g_2 g_3 + 4g_2^3}{16}.$$
  Because $5 g_2^2 (2 - g_2) = 40 k^2 (1 - k) \equiv 0 \pmod{16}$ whenever $g_2 = 2k$ is even (`dvd_sixteen_paper_iff_true`), the printed divisibility criterion modulo $16$ remains equivalent to the true one, so existence of a square root of $R_4(1, g)$ is unaffected.
- **Counterexample**: For $\omega(X) = X + 2X^2 \in \mathcal{J}(\mathbb{Z})$ and $g = \omega^{[2]} = X + 4X^2 + 8X^3 + 8X^4 + \dots$, we have $\omega_3 = 0 \neq (8 - 4)/2 = 2$ and $\omega_4 = 0 \neq (64 - 40 \cdot 4 - 64)/16 = -10$ (`Papers.arxiv_2509_25972.erratum_prop_eleven_coeff_three_four_int` in `IntegerSubstitutionRoots.lean`).
- **Formalized statement**: `Papers.arxiv_2509_25972.prop_eleven_necessity` and `prop_eleven_necessity_of_principalSubmatrix`, alongside the equivalence `prop_eleven_iff`.

---

### 4. Section 4, Theorem 13 — Converse Direction at $g = X$ and Torsion Rings

- **Source location**: `arXiv:2509.25972v1`, `elsart_arxiv.tex`, Section 4, Theorem 13 (line 928).
- **Note**: Theorem 13 asserts that $R(\alpha, \omega)^n = R(f, g)$ in $\mathcal{R}'(Z)$ if and only if $\omega^{[n]} = g$ and $R(f / (f \circ \omega), g)$ stabilizes the coefficient vector of $\alpha$. The forward implication holds unconditionally over every commutative ring $Z$ (`unitDiagSubgroup_pow_eq_implies`). However, the converse fails over every nontrivial commutative ring $Z$ (including $\mathbb{Z}$ and $\mathbb{C}$) and every $n \ge 1$ when $g = X$ and $\omega = X$: the matrix $R(f / (f \circ X), X) = I$ stabilizes every coefficient vector $\alpha$, imposing no condition on $\alpha$.
- **Counterexample**: Over any nontrivial commutative ring $Z$ and any $n \ge 1$, take $R(f, g) = R(1, X) = I$ and $R(\alpha, \omega) = R(1 + X, X) \in \mathcal{R}'(Z)$. Then $\omega^{[n]} = X = g$ and $R(1, X)$ stabilizes $\alpha = 1 + X$, yet $R(1 + X, X)^n = R((1 + X)^n, X) \neq I$ since $[X^n]\bigl((1 + X)^n\bigr) = 1 \neq 0$ (`Papers.arxiv_2509_25972.erratum_theo_e_converse` in `RiordanRoots.lean`).
- **Formalized statement**:
  - Over an integral domain $Z$ of characteristic zero with $g \neq X$ (`hSubstitution Rfg ≠ 1`), the full equivalence holds (`Papers.arxiv_2509_25972.unitDiagSubgroup_pow_eq_iff_of_isDomain_charZero_ne_one`, proved via `eq_C_of_subst_eq_self`).
  - Over arbitrary commutative rings $Z$, `Papers.arxiv_2509_25972.unitDiagSubgroup_pow_eq_iff` characterizes $R(\alpha, \omega)^n = R(f, g)$ via $\omega^{[n]} = g$ and $\prod_{j=0}^{n-1} (\alpha \circ \omega^{[j]}) = f$.

---

### 5. Section 6.3, Corollary 18 — Root Count for Finite-Order Elements in $\mathcal{A}(\mathbb{K})$

- **Source location**: `arXiv:2509.25972v1`, `elsart_arxiv.tex`, Section 6.3, Corollary 18 (lines 1086–1088).
- **Note**: Corollary 18 states that if $\mathbb{K}$ is an algebraically closed field of characteristic zero and $g = g_1 x + g_2 x^2 + \dots \in \mathcal{A}(\mathbb{K})$ has finite order, then for every $n$ [$n \ge 1$], $g$ has an $n$-th root in $\mathcal{A}(\mathbb{K})$ and "there are as many such roots as roots of order $n$ of $g_1$ in the field $\mathbb{K}$." Existence holds (`exists_pow_eq_formalCoordinate_of_isOfFinOrder` via Bochner linearization `bochnerLinearizer_conj_eq`), whereas the cardinality equality is false because the centralizer of $g_1 x$ in $\mathcal{J}(\mathbb{K})$ yields infinitely many distinct $n$-th roots whenever $\omega_1^{k-1} \neq 1$ and $g_1^{k-1} = 1$ for some $k \ge 2$.
- **Counterexamples**: Over any field $\mathbb{K}$ of characteristic zero (with `[IsAlgClosed K]` for the second example) and $n = 2$:
  1. $g(X) = X$ (order $1$, $g_1 = 1$) has $2$ square roots in $\mathbb{K}$, yet $\omega_c(X) = -X / (1 + c X)$ satisfies $\omega_c^{[2]} = X$ with $[X^2]\omega_c = c$, yielding infinitely many square roots in $\mathcal{A}(\mathbb{K})$ (`Papers.arxiv_2509_25972.erratum_cor_finite_order_infinite_sq_roots_one` in `Connections.lean`).
  2. $g(X) = -X$ (order $2$, $g_1 = -1$) has $2$ square roots in $\mathbb{K}$, yet $h_d^{-1} \circ (i X) \circ h_d$ for $h_d(X) = X + d X^3$ satisfies $\omega_d^{[2]} = -X$ with $[X^3]\omega_d = 2 i d$, yielding infinitely many square roots in $\mathcal{A}(\mathbb{K})$ (`Papers.arxiv_2509_25972.erratum_cor_finite_order_infinite_sq_roots_neg_one` in `Connections.lean`).

---

### Formalization Notes on Standing Hypotheses

- Following the paper's convention ("For some positive integer $n \in \mathbb{N}$", line 250), root-order hypotheses require $1 \le n$ (`n ≠ 0`).
- In Section 3.2, Theorem 6 assumes a nontrivial ring of positive characteristic (`[Nontrivial Z]`, `[CharP Z p]`, `0 < p`), which forces $p \ge 2$; similarly, the proof of Proposition 9 (Section 3.3, lines 725–728) uses reduction modulo $p$ for $p \ge 2$, and Proposition 10 (Section 3.3, line 758) uses $1 \le k$ so that $k + 1 \ge 2$ indexes a genuine higher coefficient of $\tilde{g} \in \mathcal{J}(\mathbb{Z})$.

## Source & Attribution

- **Title**: *Roots in the substitution group and in the group of Riordan matrices with ones in the main diagonal*
- **Author(s)**: Jorge Calero-Sanz, L. Felipe Prieto-Martínez
- **Copyright**: Copyright © 2025 Jorge Calero-Sanz, L. Felipe Prieto-Martínez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.25972 (`arXiv:2509.25972v1`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, proposition, lemma, and corollary in all eight modules is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s. In particular, external citations in the paper (such as Proposition 8(b) of Luzón–Morón–Prieto-Martínez 2023 in Section 5 and conjugacy linearization of finite-order formal series in Section 6.3) are proved directly from first principles.
- **Compiled-source coverage**: Every compiled mathematical definition, lemma, proposition, theorem, and corollary in `elsart_arxiv.tex` (up to `\end{document}`) is formalized inside `namespace Papers.arxiv_2509_25972` on canonical `Mathlib`, `TauCeti` (`TauCeti.FormalCoordinate`), and `PaperLib` (`RiordanArray`) carriers.
- **Amended statements and non-theorem remarks**: Five statement discrepancies found in `arXiv:2509.25972v1` (Theorem 1 Eq. 2.1d, Proposition 8 case 3, Proposition 11 explicit degree-3/4 formulas, Theorem 13 converse, and Corollary 18 root-count equality) are documented with compiling counterexamples and amended statements in `## Formalization Notes`. Informal remarks and open questions not formulated as theorems (the OEIS sequence examples in Sections 2 and 3.3, the heuristic density remark in Section 3.3, and Open Problems 1–3 in Section 6.5) are not formalized as theorems.

## Module Map

| Module | Paper Section | Key Declarations (`Papers.arxiv_2509_25972.*`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2509_25972/Defs.lean) | Section 1 | `IsAlgebraicallyComplete`, `substitutionSubgroup`, `strictMultiplicity`, `unitDiagSubgroup`, `hSubstitution`, `ofUnitDiag`, `mapSubstitutionSubgroup`, `mapUnitDiagSubgroup` |
| [`Truncations.lean`](Papers/arxiv_2509_25972/Truncations.lean) | Sections 1.1, 2 | `unitLagrangeSubgroup`, `lagrangeStrict`, `unitLagrangeMulEquiv`, `principalSubmatrix`, `principalGLHom`, `finiteUnitDiagSubgroup`, `finiteUnitLagrangeSubgroup` |
| [`Characterization.lean`](Papers/arxiv_2509_25972/Characterization.lean) | Section 2 (Theorem 1) | `colVec`, `rowVec`, `shiftedLagrangeSq`, `coreSubmatrix`, `iterPolyMatrix`, `pow_eq_iff_coeff_equations`, `sq_eq_iff_coeff_equations`, `erratum_eq_hell_off_by_one_int` |
| [`Multiplicity.lean`](Papers/arxiv_2509_25972/Multiplicity.lean) | Section 2 (Proposition 2) | `strictMultiplicity_le_of_pow_eq`, `strictMultiplicity_pow_eq_of_isSMulRegular`, `pow_injective_of_isSMulRegular`, `hasUniqueRoots_substitutionSubgroup`, `existsUnique_pow_eq_of_isUnit_natCast` |
| [`SubstitutionRoots.lean`](Papers/arxiv_2509_25972/SubstitutionRoots.lean) | Sections 3.1, 3.2 (Theorem 3, Prop 4, Lemma 5, Theorem 6, Cor 7, Prop 8) | `existsUnique_pow_eq_substitutionSubgroup_of_charZero`, `strictMultiplicity_eq_of_pow_eq_of_charZero`, `geomMulEquiv`, `exists_orderOf_eq_charP_ne_one`, `exists_two_roots_of_dvd`, `exists_no_root_of_dvd`, `existsUnique_pow_eq_substitutionSubgroup_of_charP_not_dvd`, `exists_sq_principalSubmatrix_seven_iff_zmod_two`, `erratum_prop_zmod_two_case_three` |
| [`IntegerSubstitutionRoots.lean`](Papers/arxiv_2509_25972/IntegerSubstitutionRoots.lean) | Section 3.3 (Propositions 9–12) | `hasUniqueRoots_substitutionSubgroup_int`, `exists_no_root_substitutionSubgroup_int`, `exists_parity_succ_principalSubmatrix_sq_eq`, `prop_eleven_necessity`, `prop_eleven_sufficiency`, `erratum_prop_eleven_coeff_three_four_int`, `exists_sq_eq_of_four_dvd_coeff` |
| [`RiordanRoots.lean`](Papers/arxiv_2509_25972/RiordanRoots.lean) | Sections 4, 5 (Theorems 13–15) | `mulVecSeq`, `IsStabilized`, `isStabilized_iff_subst`, `unitDiagSubgroup_pow_eq_implies`, `erratum_theo_e_converse`, `unitDiagSubgroup_pow_eq_iff_of_isDomain_charZero_ne_one`, `existsUnique_pow_eq_unitDiagSubgroup_of_charZero`, `hasUniqueRoots_unitDiagSubgroup_int` |
| [`Connections.lean`](Papers/arxiv_2509_25972/Connections.lean) | Section 6 (Theorem 16, Prop 17, Cor 18, Def 5) | `isStabilized_of_pow_eq_of_hasUniqueRoots`, `equivRootsFormalCoordinateOfNotIsOfFinOrder`, `ncard_roots_formalCoordinate_eq_nat`, `bochnerLinearizer_conj_eq`, `exists_pow_eq_formalCoordinate_of_isOfFinOrder`, `erratum_cor_finite_order_infinite_sq_roots_one`, `erratum_cor_finite_order_infinite_sq_roots_neg_one`, `mem_field_riordan_iff`, `ofFieldSeries` |

## Verification

- Lake library target: `Papers_arxiv_2509_25972` (`Papers/arxiv_2509_25972/*.lean`)
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
