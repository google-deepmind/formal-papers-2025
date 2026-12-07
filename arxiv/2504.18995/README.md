# Formalization of Kai Yan (`arXiv:2504.18995`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kai Yan, *"On the spectral identities and fundamental properties of
one-sided Drazin inverses in Banach algebras"* (`arXiv:2504.18995`), covering Sections 1–5 together
with supporting paper-independent theories in `PaperLib/`.

All formalized results—including all section theorems, propositions, corollaries, concrete
counterexamples, disproofs of four formalization notes, and their adjusted formulations—are proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero new
`megatheorem` or `axiom` declarations.

## Formalization Notes

Mathematical discrepancies identified while formalizing Kai Yan, *"On the spectral identities and
fundamental properties of one-sided Drazin inverses in Banach algebras"* (`arXiv:2504.18995`),
together with standard-Lean-axioms disproofs of the literal printed statements and verified sharp
repairs under which all downstream results in the paper hold.

### 1. Misprinted commutativity-like condition in Proposition 2.1(ii)

* **Location**: `main.tex:155-158` (`arXiv:2504.18995`),
  Proposition 2.1(ii).
* **Printed statement**: Claims $a \in \mathcal{A}$ is right generalized Drazin invertible if and
  only if there exists $c \in \mathcal{A}$ such that $a c a = c^2 a$, $c a c = a c^2 = c$, and
  $a c a - a \in \mathcal{A}^{\mathrm{qnil}}$.
* **Note**: The condition $a c a = c^2 a$ (copied from the left-sided part (i) $a b a = b a^2$
  with swapped variables) should be $a c a = a^2 c$. Even over $\mathcal{A} = \mathbb{C}$ with
  $a = 2$, $2$ is right generalized Drazin invertible, whereas $2 c \cdot 2 = c^2 \cdot 2$ and
  $2 c^2 = c$ force $c \in \{0, 2^{-1}\}$, neither of which satisfies all four clauses ($c = 2^{-1}$
  gives $2 = 2^{-1}$, and $c = 0$ leaves $-2$ non-quasinilpotent).
* **Formalization**:
  * Standing-hypothesis non-vacuity witness:
    `Papers.arxiv_2504_18995.isRightGeneralizedDrazinInvertible_two_complex`
  * Counterexample and universal disproofs (over $\mathbb{C}$, over complex Banach algebras, and
    over complete normed rings):
    `Papers.arxiv_2504_18995.not_exists_erratum_one_reduced_two_complex`,
    `Papers.arxiv_2504_18995.not_prop_2_1_ii_erratum_banach`,
    `Papers.arxiv_2504_18995.not_prop_2_1_ii_erratum` (`Papers/arxiv-2504.18995/Fundamental.lean`)
  * Adjusted formulation (using $a c a = a^2 c$):
    `Papers.arxiv_2504_18995.isRightGeneralizedDrazinInvertible_iff_exists_reduced`
    (`Papers/arxiv-2504.18995/Fundamental.lean`)

### 2. Factor order in the right-sided reverse order law (Theorem 2.4(i)–(ii))

* **Location**: `main.tex:203-208` (`arXiv:2504.18995`),
  Theorem 2.4(i)–(ii).
* **Printed statement**: Assuming $a \in \mathrm{comm}^2(b)$, $x$ is the (generalized) Drazin inverse
  of $a$, and $y$ is a right (generalized) Drazin inverse of $b$, the statement claims $y x$ is a
  right (generalized) Drazin inverse of $a b$.
* **Note**: While $y x$ works for left (generalized) Drazin inverses, the right-sided case
  requires $x y$ (dually to $y x$ on the left). Taking the complex Banach space
  $X = (\mathbb{N} \to_b \mathbb{C}) \times \mathbb{C}$, $\mathcal{A} = \mathcal{B}(X)$,
  $a(f, z) = (0, z)$, $b(f, z) = (L f, 2 z)$, and $y(f, z) = (R f + z e_0, 2^{-1} z)$ (where
  $L, R$ are the unilateral left and right shifts on $\mathbb{N} \to_b \mathbb{C}$), one verifies
  $a \in \mathrm{comm}^2(b)$, $x = a$ is the Drazin inverse of $a$ (index $1$), and $y$ is a
  right inverse (hence right Drazin inverse of index $0$ and right generalized Drazin inverse) of
  $b$, yet $(a b)(y x)^2 \neq y x$.
* **Formalization**:
  * Explicit Banach-space counterexample and hypothesis proofs:
    `Papers.arxiv_2504_18995.erratumTwoA`, `Papers.arxiv_2504_18995.erratumTwoB`,
    `Papers.arxiv_2504_18995.erratumTwoY`,
    `Papers.arxiv_2504_18995.erratumTwoA_mem_doubleCommutant_erratumTwoB`,
    `Papers.arxiv_2504_18995.isDrazinInverseOf_erratumTwoA`,
    `Papers.arxiv_2504_18995.isGeneralizedDrazinInverseOf_erratumTwoA`,
    `Papers.arxiv_2504_18995.isRightDrazinInverseOf_erratumTwoB_erratumTwoY`,
    `Papers.arxiv_2504_18995.isRightGeneralizedDrazinInverseOf_erratumTwoB_erratumTwoY`,
    `Papers.arxiv_2504_18995.erratumTwo_counterexample_mul_sq_ne`
  * Universal disproofs over complex Banach algebras:
    `Papers.arxiv_2504_18995.not_thm_2_4_i_right_erratum`,
    `Papers.arxiv_2504_18995.not_thm_2_4_ii_right_erratum`
    (`Papers/arxiv-2504.18995/Fundamental.lean`)
  * Adjusted formulations (with $x y$):
    `Papers.arxiv_2504_18995.isRightDrazinInverseOf_mul_of_mem_doubleCommutant`,
    `Papers.arxiv_2504_18995.isRightDrazinInvertible_mul_of_mem_doubleCommutant`,
    `Papers.arxiv_2504_18995.isRightGeneralizedDrazinInverseOf_mul_of_mem_doubleCommutant`,
    `Papers.arxiv_2504_18995.isRightGeneralizedDrazinInvertible_mul_of_mem_doubleCommutant`
    (`Papers/arxiv-2504.18995/Fundamental.lean`)

### 3. Misprinted inverse factor in the converse formula of Theorem 3.7

* **Location**: `main.tex:433-438` (`arXiv:2504.18995`),
  Theorem 3.7.
* **Printed statement**: In the converse direction (given a left or right generalized Drazin inverse
  $y$ of $\beta = 1 - b d$), the explicit formula for $\alpha = 1 - a c$ writes
  $x = (1 - d p' [1 - p' \beta (1 + a c)]^{-1} b a c)(1 + a c) + d y b a c$.
* **Note**: The factor $(1 + a c)$ inside the inverse $[1 - p' \beta (1 + a c)]^{-1}$
  should be $(1 + b d)$, giving $[1 - p' \beta (1 + b d)]^{-1}$. In the complex Banach algebra
  $\mathcal{B}(\mathbb{C}^2)$ with $a = d = \begin{pmatrix}0 & 1 \\ 1 & 1\end{pmatrix}$,
  $b = c = \begin{pmatrix}0 & 1 \\ 1 & 0\end{pmatrix}$, and $y = 0$, the standing relations
  $a c d = d b d$ and $d b a = a c a$ hold and $(1 - c a)^2 = 0$, $(1 - a c)^2 = 0$, so $y = 0$ is
  both a left and right generalized Drazin inverse of $1 - b d$, $1 - p' \beta (1 + a c) =
  \begin{pmatrix}2 & 2 \\ 0 & 1\end{pmatrix}$ is invertible (with inverse
  $\begin{pmatrix}1/2 & -1 \\ 0 & 1\end{pmatrix}$), yet the printed formula produces a
  nonzero matrix $x = \begin{pmatrix}0 & 0 \\ -1/2 & 1\end{pmatrix}$ that satisfies neither
  $x^2 (1 - a c) = x$ nor $(1 - a c) x^2 = x$.
* **Formalization**:
  * Concrete $2 \times 2$ counterexample and universal disproofs:
    `Papers.arxiv_2504_18995.generalizedDrazin_literal_converse_counterexample`,
    `Papers.arxiv_2504_18995.not_generalizedDrazin_literal_converse_left`,
    `Papers.arxiv_2504_18995.not_generalizedDrazin_literal_converse_right`
    (`Papers/arxiv-2504.18995/Jacobson.lean`)
  * Adjusted formulations (using $[1 - p' \beta (1 + b d)]^{-1}$):
    `Papers.arxiv_2504_18995.isLeftGeneralizedDrazinInverseOf_one_sub_mul_witness_symm`,
    `Papers.arxiv_2504_18995.isRightGeneralizedDrazinInverseOf_one_sub_mul_witness_symm`
    (`Papers/arxiv-2504.18995/Jacobson.lean`)

### 4. Two formula typos in Theorems 4.3, 4.4, and 4.5 (intertwining witnesses)

* **Location**: `main.tex:588-593, 619-624, 626-631`
  (`arXiv:2504.18995`), Theorems 4.3, 4.4, and 4.5.
* **Printed statements and discrepancies**:
  1. In Theorem 4.4 (`main.tex:623`), the idempotent defect for the left group inverse case is
     printed as $p = x(1 - a)$ instead of $p = 1 - x(1 - a)$. For $a = b = 1 \in \mathbb{C}$,
     $n = 1$, $x = 0$, one gets $p = 0$ and $y = 2$, which satisfies neither $y^2 (1 - b) = y$ nor
     $(1 - b) y^2 = y$.
  2. In the converse statements of Theorems 4.3 (`main.tex:591`), 4.4 (`main.tex:622`), and 4.5
     (`main.tex:629`), the final summand of the formula defining $x$ from $y$ is misprinted as
     $+ b^n x a^n$ instead of $+ b^n y a^n$. For $a = b = 1 \in \mathbb{C}$, $n = 1$, $y = 0$, and
     $x = 1$, all three literal formulas evaluate to $1$, which is not a Drazin, group, or
     generalized Drazin inverse of $1 - a = 0$.
* **Formalization**:
  * Counterexamples and universal disproofs:
    `Papers.arxiv_2504_18995.thm_4_4_p_erratum_counterexample`,
    `Papers.arxiv_2504_18995.not_thm_4_4_p_erratum`,
    `Papers.arxiv_2504_18995.converse_plus_b_pow_x_erratum_counterexample`,
    `Papers.arxiv_2504_18995.not_converse_plus_b_pow_x_erratum`
    (`Papers/arxiv-2504.18995/Intertwining.lean`)
  * Adjusted formulations (using $p = 1 - x(1 - a)$ and $+ b^n y a^n$):
    `Papers.arxiv_2504_18995.isLeftDrazinInverseOf_one_sub_witness_symm_of_intertwine`,
    `Papers.arxiv_2504_18995.isRightDrazinInverseOf_one_sub_witness_symm_of_intertwine`,
    `Papers.arxiv_2504_18995.isLeftGroupInverse_one_sub_witness_of_intertwine`,
    `Papers.arxiv_2504_18995.isLeftGroupInverse_one_sub_witness_symm_of_intertwine`,
    `Papers.arxiv_2504_18995.isRightGroupInverse_one_sub_witness_symm_of_intertwine`,
    `Papers.arxiv_2504_18995.isLeftGeneralizedDrazinInverseOf_one_sub_witness_symm_of_intertwine`,
    `Papers.arxiv_2504_18995.isRightGeneralizedDrazinInverseOf_one_sub_witness_symm_of_intertwine`
    (`Papers/arxiv-2504.18995/Intertwining.lean`)

## Source & Attribution

- **Title**: *On the spectral identities and fundamental properties of one-sided Drazin inverses in Banach algebras*
- **Author(s)**: Kai Yan
- **Copyright**: Copyright © 2025 Kai Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.18995v1 (`arXiv:2504.18995v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

All results across Sections 1–5 of `main.tex` are formalized under
standard Lean axioms. Four repairable formalization notes were found in explicit conditions/witness formulas of
Proposition 2.1(ii), Theorem 2.4 (right-sided case), Theorem 3.7 (converse formula), and Theorems
4.3–4.5 (converse formulas and group-inverse defect $p$); for each one, a standard-Lean-axioms
disproof theorem and its adjusted formulation are proved and documented in
[Formalization Notes](#formalization-notes), so every downstream theorem and spectral identity holds in full.

Minor display typos that do not affect the mathematical statements (e.g. an unused integer $j$ in
the statement of Proposition 2.1, index bounds/typos inside the proofs of Theorem 3.3 and Remark
4.6, $\sigma_{\mathrm{rgd}}(a)$ prose saying "left" instead of "right" at `main.tex:502`, and
$k = j$ in Proposition 1.4(i) referring to minimal left/right Drazin indices) are handled cleanly
in the corresponding Lean statements and proofs.

## Module Map

### Supporting Theories (`PaperLib/`)

* `PaperLib.RingTheory.GeneralizedInverse.OneSidedDrazin`: One-sided regularity, one-sided
  ($\pi$- and strong $\pi$-)regularity, one-sided Drazin and group inverses, left/right Drazin
  indices and spectra, one-sided Azumaya realization, bounded-nilpotency equivalences, and
  coincidence with two-sided Drazin invertibility.
* `PaperLib.Analysis.Spectral.GeneralizedDrazin.OneSided`: Left and right generalized Drazin
  inverses in normed rings, reduced characterizations, intertwining uniqueness, and coincidence
  with two-sided generalized Drazin invertibility.
* `PaperLib.Analysis.Fredholm.BFredholm`: Stable iteration degree, (upper/lower semi-,
  left, right, and two-sided) B-Fredholm operators, B-Fredholm index, finite-rank quotient
  $\mathcal{B}(X)/\mathcal{F}(X)$ (`ContinuousLinearMap.finiteRankMk`), and B-Fredholm spectra.
* `PaperLib.Analysis.Fredholm.BFredholmDecomposition`: Uniform power-range/kernel
  decompositions for B-Fredholm operators.
* `PaperLib.Analysis.Fredholm.BFredholmAtkinson`: Atkinson-type characterization of left
  B-Fredholm operators via left Drazin invertibility in $\mathcal{B}(X)/\mathcal{F}(X)$.
* `PaperLib.Analysis.Fredholm.BFredholmRight`: Complemented range/kernel persistence for
  right B-Fredholm operators.
* `PaperLib.Analysis.Fredholm.BFredholmQuotient`: Atkinson-type characterization of right
  B-Fredholm operators via right Drazin invertibility in $\mathcal{B}(X)/\mathcal{F}(X)$.
* `PaperLib.Analysis.Fredholm.BFredholmDrazin`: Two-sided B-Fredholm splitting and
  Atkinson-type characterization via Drazin invertibility in $\mathcal{B}(X)/\mathcal{F}(X)$.

### Paper Modules (`Papers/arxiv-2504.18995/`)

* [Papers/arxiv-2504.18995.lean](Papers/arxiv_2504_18995/): Public entry module exporting the five
  paper modules.
* [IntertwiningCommon.lean](Papers/arxiv_2504_18995/IntertwiningCommon.lean): Abstract algebraic and Banach-algebraic
  intertwining witnesses `(u, v, P, Q, S_u, S_v)` and `MulOpposite` dualities shared between
  Sections 3 and 4.
* [Fundamental.lean](Papers/arxiv_2504_18995/Fundamental.lean): Sections 1 and 2 — strong $\pi$-regularity
  characterizations and Theorem 1.1, Proposition 1.4, Proposition 2.1 + Note 1 disproof & repair,
  Proposition 2.2, Corollary 2.3, `commutant`/`doubleCommutant` and Theorem 2.4 + Note 2
  Banach-space operator disproof & repair, Theorem 2.6, Remark 2.7, and Corollary 2.8.
* [Jacobson.lean](Papers/arxiv_2504_18995/Jacobson.lean): Section 3 — Jacobson's lemmas under $a c d = d b d$ and
  $d b a = a c a$ for one-sided regularity (Theorem 3.1, Corollary 3.2), $\pi$- and strong
  $\pi$-regularity (Theorem 3.3, Corollary 3.4), Drazin inverses (Theorem 3.5), group inverses
  (Theorem 3.6), generalized Drazin inverses (Theorem 3.7 + Note 3 $2 \times 2$ matrix disproof
  & repair), classical specialization $a = d, b = c$ (Corollary 3.8), one-sided spectra and
  nonzero product identities (Corollary 3.9), Question 3.10 note, and conditional Cline formulas
  (Proposition 3.11).
* [Intertwining.lean](Papers/arxiv_2504_18995/Intertwining.lean): Section 4 — transfer under $a b^n = b^{n+1}$ and
  $b a^n = a^{n+1}$ for one-sided regularity (Theorem 4.1), strong $\pi$-regularity (Theorem
  4.2), Drazin inverses (Theorem 4.3), group inverses (Theorem 4.4), generalized Drazin inverses
  (Theorem 4.5) + Note 4 disproofs & repairs, four-element generalization (Remark 4.6), and
  nonzero intertwining spectral identities (Corollary 4.7).
* [Operators.lean](Papers/arxiv_2504_18995/Operators.lean): Section 5 — Hamdan–Berkani Atkinson characterizations for left,
  right, and two-sided B-Fredholm operators (Theorem 5.1), B-Fredholm spectral identifications
  with Drazin spectra in $\mathcal{B}(X)/\mathcal{F}(X)$, and nonzero B-Fredholm spectral
  identities for products (Corollary 5.2) and intertwining operators (Corollary 5.3).
