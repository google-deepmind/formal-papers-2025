# Fields with Small Class Group in the Family $\mathbb{Q}(\sqrt{9m^2+2m})$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2504.02319v1` by **Kalyan Chakraborty** and **Azizul Hoque**, formalized in [`Papers/arxiv_2504_02319/`](Papers/arxiv_2504_02319/) inside `namespace Papers.arxiv_2504_02319`.

## Formalization Notes

**Paper**: Kalyan Chakraborty and Azizul Hoque, *"Fields with small class group in the family $\mathbb{Q}(\sqrt{9m^2+2m})$"*, `arXiv:2504.02319v1` (https://arxiv.org/abs/2504.02319).

---

### 1. Coincidence $\mathcal{C} = \mathcal{A}$ at the Prime Boundary $p = m$

- **Source location**: `arXiv:2504.02319v1` (`main.tex`), Section 3 (*Proof of Theorem 1.1*), lines 185–188:
  > *"Along the same lines, we can verify that $\mathcal{C}$ is distinct from both $\mathcal{A}$ and $\mathcal{B}$. This confirms that there are at least $4$ distinct ideal classes in $\mathcal{O}_{k_m}$, and therefore $h(9m^2+2m)\geq 4$. We now assume that $h(9m^2+2m)= 4$. Then $\mathcal{P}, \mathcal{A}, \mathcal{B}$ and $\mathcal{C}$ are the only ideal classes in $\mathcal{O}_{k_m}$."*
- **Note**: Comparing Equations (2.2) and (2.4) gives
  $$180 p^2 \bigl(\zeta_{k_m}(-1, \mathcal{A}) - \zeta_{k_m}(-1, \mathcal{C})\bigr) = 9(3m + 1)(p^2 - 4)(m^2 - p^2).$$
  When $m$ is composite and $p < m$ is a proper prime divisor, the factor $m^2 - p^2$ is strictly positive and $\mathcal{C} \ne \mathcal{A}$. However, when $m$ itself is prime (such as $m = 5$, for which $9m^2 + 2m = 235 = 5 \cdot 47$ is squarefree, $m$ is odd, and $m \equiv 2 \pmod{3}$), its sole prime divisor is $p = m$, so $m^2 - p^2 = 0$ and $\zeta_{k_m}(-1, \mathcal{C}) = \zeta_{k_m}(-1, \mathcal{A})$. Algebraically, in $\mathcal{O}_{k_m} = \mathbb{Z}[\sqrt{9m^2 + 2m}]$ the element $\alpha = 3m + \sqrt{9m^2 + 2m}$ has norm $(3m)^2 - (9m^2 + 2m) = -2m$ and lies in both $\mathfrak{a}_2 = (2, 1 + \sqrt{9m^2 + 2m})$ (since $3m$ is odd) and $\mathfrak{c}_m = (m, \sqrt{9m^2 + 2m})$, yielding the exact ideal equality
  $$(2, 1 + \sqrt{9m^2 + 2m}) \cdot (m, \sqrt{9m^2 + 2m}) = (3m + \sqrt{9m^2 + 2m}).$$
  Because $\mathcal{A}^2 = 1$, it follows that $\mathcal{C} = \mathcal{A}^{-1} = \mathcal{A}$ whenever $p = m$.
- **Lean counterexample on genuine carriers**: `Papers.arxiv_2504_02319.counterexample_m5_classC_eq_classA` and `Papers.arxiv_2504_02319.not_forall_classC_ne_classA` (in [`MainTheorem.lean`](Papers/arxiv_2504_02319/MainTheorem.lean), together with `idealA_mul_idealC_eq_span_of_eq` and `classC_eq_classA_of_eq`, proved strictly under standard Lean axioms) verify on $k_5 = \mathbb{Q}(\sqrt{235})$ with $m = p = 5$ that all standing and local assumptions ($0 < 5$, $\mathrm{Odd}\; 5$, $5 \equiv 2 \pmod{3}$, $\mathrm{Squarefree}\; 235$, $5$ prime, $5 \ge 5$, $5 \mid 5$) hold while $\mathcal{C} = \mathcal{A}$ in $\mathrm{Cl}(\mathcal{O}_{k_5})$ (with $\zeta_{k_5}(-1, \mathcal{C}) = \zeta_{k_5}(-1, \mathcal{A}) = \frac{721}{30}$ recorded in `Papers.arxiv_2504_02319.partialZeta_m5_classC_eq_classA`).
- **Sharp amended statements and resolution for Theorem 1.1**:
  - `Papers.arxiv_2504_02319.classC_ne_classA_iff_lt` proves the sharp equivalence $\mathcal{C} \ne \mathcal{A} \leftrightarrow p < m$.
  - `Papers.arxiv_2504_02319.four_le_classNumber_km` proves $h(9m^2 + 2m) \ge 4$ for every admissible $m$ without needing $\mathcal{C} \ne \mathcal{A}$: the three classes $\mathcal{P}, \mathcal{A}, \mathcal{B}$ are pairwise distinct for all $m$ (`classA_ne_classP`, `classB_ne_classP`, `classA_ne_classB`), giving $h(9m^2 + 2m) \ge 3$, and $|\mathcal{A}| = 2$ (`orderOf_classA`) implies $2 \mid h(9m^2 + 2m)$ (`even_classNumber_km`), hence $h(9m^2 + 2m) \ge 4$.
  - For composite $m$ ($p < m$), `Papers.arxiv_2504_02319.thm1_order_four_of_lt` formalizes the Section 3 partial-zeta exhaustion and Siegel–Zagier comparison directly. Moreover, Pell descent on $x^2 - (9m^2 + 2m)y^2 = 81$ under standard Lean axioms proves $\mathcal{B}^4 \ne 1$ (`classB_pow_four_ne_one`), whence $h(9m^2 + 2m) \ne 4$ (`classNumber_km_ne_four`) and $h(9m^2 + 2m) \ge 6$ (`six_le_classNumber_km`) for all admissible $m$, including the prime case $p = m$.

---

### 2. Final Term $+3p^2$ versus $+9p^2$ When Scaling Equation (2.4) by $60$

- **Source location**: `arXiv:2504.02319v1` (`main.tex`), Section 3, lines 202–205 (and the corresponding display in Theorem 1.1(ii), line 81):
  > *"Utilizing (2.1)–(2.4), we get*
  > $$\sum_{|\ell|<\sqrt{9m^2+2m}} \sigma(9m^2+2m-\ell^2)=\frac{1}{3}(147m^3+49m^2+308m+46)+\frac{m^2}{p^2}(36m+12) + 9mp^2+10m+9p^2.\text{"}$$
- **Note**: Multiplying Equation (2.4),
  $$\zeta_{k_m}(-1, \mathcal{C}) = \frac{108m^3 + 36m^2 + 27p^4 m + 30p^2 m + 9p^4}{180p^2},$$
  by $60$ divides every numerator coefficient by $\frac{180}{60} = 3$:
  $$60\,\zeta_{k_m}(-1, \mathcal{C}) = \frac{m^2}{p^2}(36m + 12) + 9mp^2 + 10m + 3p^2.$$
  In `main.tex` lines 81 and 205, the first four coefficients $108, 36, 27, 30$ are divided by $3$ to give $36, 12, 9, 10$, while the final numerator term $9p^4$ is written as $+9p^2$ rather than $\frac{60 \cdot 9p^4}{180p^2} = +3p^2$ (a difference of $6p^2$).
- **Lean counterexample on genuine carriers**: `Papers.arxiv_2504_02319.counterexample_m35_eq205_scaling_ne` (proved strictly under standard Lean axioms in [`MainTheorem.lean`](Papers/arxiv_2504_02319/MainTheorem.lean), together with its partial-zeta corollary `Papers.arxiv_2504_02319.counterexample_m35_sixty_mul_sum_partialZeta_ne`) instantiates the composite admissible parameter $m = 35, p = 5 < 35$ ($d = 9 \cdot 35^2 + 2 \cdot 35 = 11095 = 5 \cdot 7 \cdot 317$), verifying all standing hypotheses ($0 < 35$, $\mathrm{Odd}\; 35$, $35 \equiv 2 \pmod{3}$, $\mathrm{Squarefree}\; 11095$, $5$ prime, $5 \ge 5$, $5 \mid 35$, and $5 < 35$ so that $\mathcal{P}, \mathcal{A}, \mathcal{B}, \mathcal{C}$ are pairwise distinct, with $h(11095) \ne 4$) and proving that $60$ times the sum of Equations (2.1)–(2.4) equals
  $$60\bigl(\zeta_{k_{35}}(-1, \mathcal{P}) + \zeta_{k_{35}}(-1, \mathcal{A}) + \zeta_{k_{35}}(-1, \mathcal{B}) + \zeta_{k_{35}}(-1, \mathcal{C})\bigr) = 2195120 \ne 2195270,$$
  where $2195270$ is the value of the $+9p^2$ expression.
- **Sharp amended statements**:
  - `Papers.arxiv_2504_02319.sixty_mul_sum_partialZeta_eq` proves the exact identity for $60(\zeta_{k_m}(-1, \mathcal{P}) + \zeta_{k_m}(-1, \mathcal{A}) + \zeta_{k_m}(-1, \mathcal{B}) + \zeta_{k_m}(-1, \mathcal{C}))$ with final term $+3p^2$.
  - `Papers.arxiv_2504_02319.thm1_order_four_of_lt`, `thm1_repaired`, and `thm1_repaired_of_numberField` establish the order-$4$ divisor-sum formula with $+3p^2$.
  - Because `classNumber_km_ne_four` proves $h(9m^2 + 2m) \ne 4$ for every admissible $m$, the conditional implication $h(9m^2 + 2m) = 4 \to \dots$ in Theorem 1.1 also holds verbatim and is exported as `Papers.arxiv_2504_02319.thm1` and `thm1_of_numberField`.

## Source & Attribution

- **Title**: *Fields with small class group in the family $\mathbb{Q}(\sqrt{9m^2+2m})$*
- **Author(s)**: Kalyan Chakraborty, Azizul Hoque
- **Copyright**: Copyright © 2025 Kalyan Chakraborty, Azizul Hoque (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.02319 (`arXiv:2504.02319v1`, submitted 2025-04-03); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundational Assumptions

This formalization covers all definitions, lemmas, equations, and theorems of `arXiv:2504.02319v1` (`main.tex`, Sections 1–3) on canonical algebraic and analytic number-theoretic types (`NumberField`, `NumberField.RingOfIntegers`, `Ideal`, `ClassGroup`, `NumberField.classNumber`, `TauCeti.LFunctions.dedekindZetaC`, and `NumberField.partialDedekindZetaC`).

## Axioms

This formalization uses the three standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) together with **one** `@[megatheorem]` imported from `PaperLib.NumberTheory.PartialDedekindZeta.RealQuadraticZeta`:

1. **`NumberField.partialDedekindZetaC_neg_one_eq_lang`** (`_private.PaperLib.NumberTheory.PartialDedekindZeta.RealQuadraticZeta.0.NumberField.partialDedekindZetaC_neg_one_eq_lang.megatheoremAx`; H. Lang, *"Über eine Gattung elementar-arithmetischer Klasseninvarianten reell-quadratischer Zahlkörper"*, *J. Reine Angew. Math.* **233** (1968), 123–175, p. 159): expresses the meromorphically continued partial Dedekind zeta value $\zeta_K(-1, A)$ of a real quadratic field $K$ in terms of the fundamental unit's action matrix on an integral ideal basis of $\mathfrak{a} \in A^{-1}$ and the weight-$4$ Apostol–Carlitz Dedekind sums $S^3 = s_{1,3}$ and $S^2 = s_{2,2}$.

### Results Proved Under Standard Lean Axioms

All remaining algebraic, arithmetic, Dedekind-sum, and complete zeta-value ingredients are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without megatheorem dependencies:

- The Siegel–Zagier divisor-sum formula at $s = -1$, **`NumberField.dedekindZetaC_neg_one_eq_siegel_zagier`** (C. L. Siegel, *Nachr. Akad. Wiss. Göttingen Math.-Phys. Kl. II* **10** (1969), 87–102; D. Zagier, *Enseign. Math.* (2) **22** (1976), 55–95, p. 76), proved in `PaperLib.NumberTheory.PartialDedekindZeta.RealQuadraticZeta` under standard Lean axioms.
- The Richaud–Degert quadratic field model $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$, maximal order $\mathcal{O}_{k_m} \simeq \mathbb{Z}[\sqrt{9m^2 + 2m}]$, and field discriminant $\mathrm{discr}(k_m) = 4(9m^2 + 2m)$ for odd $m \equiv 2 \pmod{3}$ with $9m^2 + 2m$ squarefree (`km`, `ringOfIntegersKmEquiv`, `discr_km`).
- Proof via Pell-equation minimality and regulator comparison that $\varepsilon_m = (9m + 1) + 3\sqrt{9m^2 + 2m}$ is a fundamental unit of $\mathcal{O}_{k_m}$ generating $\mathcal{O}_{k_m}^\times$ modulo torsion (`fundUnit`, `closure_fundUnit_sup_torsion_eq_top`, `one_lt_abs_realEmbedding_fundUnit`).
- Meromorphic continuation of $\zeta_K(s, A)$ via orthogonality of ray class characters mod $1$, class-group summation $\sum_A \zeta_K(s, A) = \zeta_K(s)$, quadratic inversion symmetry $\zeta_K(s, A^{-1}) = \zeta_K(s, A)$, the trace entries of `NumberField.unitBasisMatrix` (`lem_2_1`), and the closed-form rational formulas for $S^3(\pm 1, m)$ and $S^2(\pm 1, m)$ (`lem_2_2_s3_pos`, `lem_2_2_s3_neg`, `lem_2_2_s2_pos`, `lem_2_2_s2_neg`).
- Explicit prime ideal factorizations $(2) = \mathfrak{a}_2^2$, $(3) = \mathfrak{b}\overline{\mathfrak{b}}$, and $(p) = \mathfrak{c}_p^2$ for prime $p \mid m$, explicit $\mathbb{Z}$-bases of each ideal, and reduction of Lang's formula to the closed-form rational polynomials of Equations (2.1)–(2.4).
- The principal-product identity $(2, 1 + \sqrt{9m^2 + 2m})(m, \sqrt{9m^2 + 2m}) = (3m + \sqrt{9m^2 + 2m})$ (`idealA_mul_idealC_eq_span_of_eq`, proving $\mathcal{C} = \mathcal{A}$ when $p = m$) and Pell descent on $x^2 - (9m^2 + 2m)y^2 = 81$ proving $\mathcal{B}^4 \ne 1$ and $h(9m^2 + 2m) \ne 4$ (`classB_pow_four_ne_one`, `classNumber_km_ne_four`).

## Module Structure & Source Correspondence

| Paper Reference (`main.tex`) | Module | Main Lean Declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2 setup (lines 72–95, 156–180): $k_m = \mathbb{Q}(\sqrt{9m^2+2m})$, $\mathcal{O}_{k_m}$, $\mathrm{discr}(k_m)$, and fundamental unit $\varepsilon_m$ | [`PartialZetaValues.lean`](Papers/arxiv_2504_02319/PartialZetaValues.lean) | `radicand`, `km`, `finrank_km`, `realEmbedding`, `ringOfIntegersKmEquiv`, `sqrtRadicand`, `discr_km`, `fundUnit`, `norm_fundUnit`, `one_lt_abs_realEmbedding_fundUnit`, `closure_fundUnit_sup_torsion_eq_top` |
| Theorem A (lines 113–126): Lang's real quadratic partial zeta formula at $s = -1$ | [`PartialZetaValues.lean`](Papers/arxiv_2504_02319/PartialZetaValues.lean) | `thmA_lang` (from `NumberField.partialDedekindZetaC_neg_one_eq_lang`) |
| Lemma 2.1 (lines 131–142): trace formula, determinant, and off-diagonal nonvanishing of $M$ | [`PartialZetaValues.lean`](Papers/arxiv_2504_02319/PartialZetaValues.lean) | `lem_2_1` |
| Lemma 2.2 (lines 144–150): closed forms of $S^3(\pm 1, m)$ and $S^2(\pm 1, m)$ | [`PartialZetaValues.lean`](Papers/arxiv_2504_02319/PartialZetaValues.lean) | `lem_2_2_s3_pos`, `lem_2_2_s3_neg`, `lem_2_2_s2_pos`, `lem_2_2_s2_neg` |
| Equations (2.1)–(2.4) (lines 156–180): $\zeta_{k_m}(-1, \cdot)$ on $\mathcal{P}, \mathcal{A}, \mathcal{B}, \mathcal{B}^{-1}, \mathcal{C}$ | [`PartialZetaValues.lean`](Papers/arxiv_2504_02319/PartialZetaValues.lean) | `classP`, `partialZeta_classP`, `idealA`, `span_two_eq_idealA_sq`, `classA`, `classA_sq_eq_one`, `partialZeta_classA`, `idealB`, `idealBConj`, `span_three_eq_idealB_mul_conj`, `classB`, `mk0_idealBConj_eq_classB_inv`, `partialZeta_classB`, `partialZeta_classB_inv`, `idealC`, `span_prime_eq_idealC_sq`, `classC`, `classC_sq_eq_one`, `partialZeta_classC` |
| Theorem B (lines 191–195, 200–203): Siegel–Zagier formula at $s = -1$ and specialization to $D = 4(9m^2+2m)$ | [`MainTheorem.lean`](Papers/arxiv_2504_02319/MainTheorem.lean) | `thmA_siegel_zagier`, `dedekindZetaC_km_neg_one` |
| Section 3 (lines 182–188): class orders, pairwise distinctness, $p < m$ dichotomy, and $h(9m^2+2m) \ge 4$ | [`MainTheorem.lean`](Papers/arxiv_2504_02319/MainTheorem.lean) | `classA_ne_classP`, `orderOf_classA`, `even_classNumber_km`, `classB_ne_classP`, `classC_ne_classP`, `orderOf_classC`, `classA_ne_classB`, `classC_ne_classB`, `four_le_classNumber_km`, `classC_ne_classA_of_lt`, `idealA_mul_idealC_eq_span_of_eq`, `classC_eq_classA_of_eq`, `classC_ne_classA_iff_lt`, `counterexample_m5_classC_eq_classA`, `not_forall_classC_ne_classA`, `partialZeta_m5_classC_eq_classA` |
| Section 3 (lines 187–206) & Theorem 1.1 (lines 76–84): order-$4$ analysis, Pell descent ($\mathcal{B}^4 \ne 1$, $h \ge 6$), and main theorems | [`MainTheorem.lean`](Papers/arxiv_2504_02319/MainTheorem.lean) | `sixty_mul_sum_partialZeta_eq`, `thm1_order_four_of_lt`, `classB_pow_four_ne_one`, `classNumber_km_ne_four`, `six_le_classNumber_km`, `thm1_repaired`, `thm1`, `kmAlgEquivOfMinpoly`, `classNumber_eq_km_of_minpoly`, `thm1_repaired_of_numberField`, `thm1_of_numberField`, `intended_domain_witness_m5`, `intended_domain_witness_m35`, `counterexample_m35_eq205_scaling_ne`, `counterexample_m35_sixty_mul_sum_partialZeta_ne` |
