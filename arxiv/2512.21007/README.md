# Toeplitz and Symmetric Toeplitz Determinants for Inverse Functions of Certain Classes of Univalent Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Milutin Obradović** and **Nikola Tuneski**, *"Toeplitz and symmetric Toeplitz determinants for inverse functions of certain classes of univalent functions"* (`arXiv:2512.21007v1`).

## Formalization Notes

The mathematical statements and sharp determinant bounds in Milutin Obradović and Nikola Tuneski,
*"Toeplitz and symmetric Toeplitz determinants for inverse functions of certain classes of univalent
functions"* (`arXiv:2512.21007v1`, `MONT-2025-6-v1.tex`) hold across
Sections 1–3. During formalization we recorded five minor typographical or rounding discrepancies in
the compiled `arXiv:2512.21007v1` LaTeX source, together with verified counterexamples on the
paper's intended function classes and amended statements.

---

### 1. Right-Hand Side Subscript in Theorem 1

- **Source location**: `MONT-2025-6-v1.tex`, lines 325–328
  (`arXiv:2512.21007v1`, Section 2, Theorem 1).
- **Note**: The displayed statement of Theorem 1 reads
  $$T_{2,1}(f^{-1}) = T_{2,1}(f) \quad \text{and} \quad T_{3,1}(f^{-1}) = T_{2,1}(f)$$
  for $f \in \mathcal{S}$. The subscript $2,1$ on the right-hand side of the second identity is a
  typographical slip for $3,1$: the proof immediately below (lines 337–342) computes
  $T_{3,1}(f^{-1}) = 2\,\mathrm{Re}(a_2^2 \overline{a_3}) - 2|a_2|^2 - |a_3|^2 + 1 = T_{3,1}(f)$,
  and Corollary 1 (lines 346–352) applies $T_{3,1}(f^{-1}) = T_{3,1}(f)$ to deduce
  $-1 \le T_{3,1}(f^{-1}) \le 8$. For the Koebe function $k(z) = z / (1 - z)^2 \in \mathcal{S}$,
  $T_{3,1}(k^{-1}) = 8$ whereas $T_{2,1}(k) = -3$.
- **Lean counterexample**: `Papers.arxiv_2512_21007.koebeFun_toeplitzDet_three_one_invFunOn_ne_two_one`
  (`Papers/arxiv_2512_21007/GeneralClass.lean`).
- **Formalized statement**: `Papers.arxiv_2512_21007.toeplitzDet_three_one_invFunOn` and
  `Papers.arxiv_2512_21007.theorem1_toeplitzDet_invFunOn`
  (`Papers/arxiv_2512_21007/GeneralClass.lean`), establishing
  $T_{2,1}(f^{-1}) = T_{2,1}(f)$ and $T_{3,1}(f^{-1}) = T_{3,1}(f)$ for all $f \in \mathcal{S}$.

---

### 2. Extremal Witness List for $T_{2,1}(f^{-1}) \le 1$ in Corollary 1

- **Source location**: `MONT-2025-6-v1.tex`, lines 350–351
  (`arXiv:2512.21007v1`, Section 2, Corollary 1).
- **Note**: Corollary 1 states that all four bounds
  $-3 \le T_{2,1}(f^{-1}) \le 1$ and $-1 \le T_{3,1}(f^{-1}) \le 8$ on $\mathcal{S}$ are sharp
  "with extremal functions that reach the boundaries of the estimates being the Koebe function
  $k(z) = \frac{z}{(1-z)^2}$ ... and the function $f_1(z) = \frac{z}{1-z+z^2}$". While $k$ attains
  $-3$ and $8$ and $f_1$ attains $-1$, neither named function attains the upper bound
  $T_{2,1}(f^{-1}) = 1$: since $T_{2,1}(f^{-1}) = 1 - |a_2|^2$, we have $T_{2,1}(k^{-1}) = -3$ and
  $T_{2,1}(f_1^{-1}) = 0$, whereas equality $T_{2,1}(f^{-1}) = 1$ requires $a_2 = 0$ and is
  attained by $f(z) = z \in \mathcal{S}$.
- **Lean counterexample**: `Papers.arxiv_2512_21007.corollary1_named_extremals_ne_one`
  (`Papers/arxiv_2512_21007/GeneralClass.lean`).
- **Amended sharpness witness**: `Papers.arxiv_2512_21007.toeplitzDet_two_one_invFunOn_id`
  (`Papers/arxiv_2512_21007/GeneralClass.lean`), together with
  `toeplitzDet_two_one_invFunOn_koebeFun`, `toeplitzDet_three_one_invFunOn_extremalF1`, and
  `toeplitzDet_three_one_invFunOn_koebeFun`.

---

### 3. Two-Decimal Truncation `3.88` in the Remark on Theorem C(c)

- **Source location**: `MONT-2025-6-v1.tex`, lines 420 and
  451 (`arXiv:2512.21007v1`, Section 3).
- **Note**: Line 451 remarks that cases (c) in the quoted Theorems C, D, and E are correct.
  While Theorem D(c) ($|T^s_{3,1}(f^{-1})| \le 24$ on $\mathcal{S}^\star$) and Theorem E(c)
  ($|T^s_{3,1}(f^{-1})| \le 4$ on $\mathcal{C}$) are exact, Theorem C(c) (line 420) prints
  $|T^s_{3,1}(f^{-1})| \le 3.88$ for $f \in \mathcal{R}$, which truncates the sharp rational bound
  $\frac{35}{9} = 3.8888\ldots$ downward: for $f(z) = -z + 2 i \log(1 - i z) \in \mathcal{R}$,
  $|T^s_{3,1}(f^{-1})| = \frac{35}{9} > 3.88$.
- **Lean counterexample**: `Papers.arxiv_2512_21007.extremalBoundedTurning_symmToeplitzDet_three_one_gt`
  (`Papers/arxiv_2512_21007/Subclasses.lean`).
- **Formalized statement**: `Papers.arxiv_2512_21007.norm_taylorSymmToeplitzDet_three_one_invFunOn_le_of_isNoshiroWarschawski`
  and `Papers.arxiv_2512_21007.norm_taylorSymmToeplitzDet_three_one_invFunOn_extremalBoundedTurning`
  (`Papers/arxiv_2512_21007/Subclasses.lean`), establishing the exact sharp bound $\frac{35}{9}$ on
  $\mathcal{R}$ under standard Lean axioms.

---

### 4. Parenthetical Decimal Expansion in Theorem 3(iii)

- **Source location**: `MONT-2025-6-v1.tex`, line 463
  (`arXiv:2512.21007v1`, Section 3, Theorem 3(iii)).
- **Note**: Item (iii) of Theorem 3 is written as
  $$|T^s_{3,2}(f^{-1})| \le \frac{817}{108} = 7.5448\ldots$$
  for $f \in \mathcal{R}$. The exact rational bound $\frac{817}{108}$ derived on line 529 is sharp
  (attained by the extremal function $f(z) = -z + 2 i \log(1 - i z) \in \mathcal{R}$), whereas its
  decimal expansion is $\frac{817}{108} = 7.5648148\ldots > 7.55$ rather than $7.5448\ldots$.
- **Lean counterexample**: `Papers.arxiv_2512_21007.extremalBoundedTurning_symmToeplitzDet_three_two_gt`
  (`Papers/arxiv_2512_21007/Subclasses.lean`), showing that `extremalBoundedTurning` belongs to
  $\mathcal{R}$ (`Complex.IsNoshiroWarschawski`) and satisfies
  $|T^s_{3,2}(f^{-1})| = \frac{817}{108} > \frac{755}{100}$.
- **Formalized statement**: `Papers.arxiv_2512_21007.norm_taylorSymmToeplitzDet_three_two_invFunOn_le_of_isNoshiroWarschawski`
  and `Papers.arxiv_2512_21007.norm_taylorSymmToeplitzDet_three_two_invFunOn_extremalBoundedTurning`
  (`Papers/arxiv_2512_21007/Subclasses.lean`), formalizing the exact sharp bound $\frac{817}{108}$.

---

### 5. Intermediate Schwarz-Coefficient Expressions in the Proof of Theorem 4

- **Source location**: `MONT-2025-6-v1.tex`, lines 568, 575,
  and 590–591 (`arXiv:2512.21007v1`, Section 3, proof of Theorem 4).
- **Note**: Substituting the starlike coefficient relations
  $a_2 = 2 c_1$, $a_3 = c_2 + 3 c_1^2$, and $a_4 = \frac{2}{3}(c_3 + 5 c_1 c_2 + 6 c_1^3)$
  (equation (11)) into $A_4 = -a_4 + 5 a_2 a_3 - 5 a_2^3$ (equation (6)) gives
  $$A_4 = -\frac{2}{3}\left(c_3 - 10 c_1 c_2 + 21 c_1^3\right)$$
  and consequently
  $$A_2^2 - 2 A_3^2 + A_2 A_4 = 4 c_1^2 - 2 c_2^2 + \frac{4}{3} c_1 \left(c_3 + 5 c_1 c_2 - \frac{33}{2} c_1^3\right).$$
  Equation (12) on line 568 prints $-\frac{10}{3} c_1 c_2$ in place of $-10 c_1 c_2$ (referencing
  $D_7$ on line 575 rather than $D_6$, since $|-10| = 10 \ge 4$ and
  $\frac{2}{3}(10 - 1) = 6 \le 21$), and lines 590–591 propagate this coefficient to print
  $+\frac{35}{3} c_1 c_2$ in place of $+5 c_1 c_2$ (with $(5, -33/2) \in D_4$). Because Lemma 1
  still bounds the cubic expressions by $|21| = 21$ on $D_6$ and by $|-33/2| = 33/2$ on $D_4$, both
  $|A_4| \le 14$ and all three stated bounds of Theorem 4 ($29$, $221$, and $416$) remain valid and
  sharp.
- **Lean counterexamples**: `Papers.arxiv_2512_21007.exists_starlike_eq12_counterexample`
  (`Papers/arxiv_2512_21007/ProkhorovSzynal.lean`, using $f(z) = \frac{z}{1 - z/2} \in \mathcal{S}^\star$
  and $\omega(z) = \frac{z}{4 - z} \in \Omega$) and
  `Papers.arxiv_2512_21007.exists_starlike_symmToeplitz_factor_counterexample`
  (`Papers/arxiv_2512_21007/Subclasses.lean`, using $f_1(z) = \frac{z}{1 - z + z^2} \in \mathcal{S}^\star$).
- **Amended intermediate identities and theorem**: `Papers.arxiv_2512_21007.taylorCoeffZero_of_isStarlikeUnivalent_schwarz`
  (`Papers/arxiv_2512_21007/ProkhorovSzynal.lean`) and
  `Papers.arxiv_2512_21007.theorem4_symmToeplitzDet_invFunOn_of_isStarlikeUnivalent`
  (`Papers/arxiv_2512_21007/Subclasses.lean`).

## Source & Attribution

- **Title**: *Toeplitz and symmetric Toeplitz determinants for inverse functions of certain classes of univalent functions*
- **Author(s)**: Milutin Obradović, Nikola Tuneski
- **Copyright**: Copyright © 2025 Milutin Obradović, Nikola Tuneski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.21007 (`arXiv:2512.21007v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Sections 1–3 of `arXiv:2512.21007v1` on complex-analytic functions $f : \mathbb{C} \to \mathbb{C}$ over the open unit disc $\mathbb{D} = B(0, 1)$ (`Metric.ball (0 : ℂ) 1`), the normalized analytic class $\mathcal{A}$ (`Complex.IsNormalizedAnalytic`), the normalized univalent (*schlicht*) class $\mathcal{S}$ (`Complex.IsSchlicht`) and its geometric subclasses $\mathcal{R}$ (`Complex.IsNoshiroWarschawski`), $\mathcal{S}^\star$ (`Complex.IsStarlikeUnivalent`), and $\mathcal{C}$ (`Complex.IsConvexAnalytic`), the holomorphic inverse $f^{-1}$ (`Function.invFunOn f (Metric.ball 0 1)`, holomorphic on $f(\mathbb{D}) \supseteq B(0, 1/4)$ via Koebe's quarter theorem), and `Matrix.det` of Hermitian (`Papers.arxiv_2512_21007.toeplitzDet`) and symmetric (`Complex.taylorSymmToeplitzDet`) Toeplitz matrices of origin Taylor coefficients (`Complex.taylorCoeffZero`):

- **Results proved under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
  - Differential characterizations of $\mathcal{R}$, $\mathcal{S}^\star$, and $\mathcal{C}$ (including isolated-zeros non-vanishing of $f'$ from $\mathrm{Re}(1 + z f''(z) / f'(z)) > 0$ on $\mathbb{D}$), the univalence inclusions $\mathcal{R} \subseteq \mathcal{S}$ and $\mathcal{C} \subseteq \mathcal{S}^\star \subseteq \mathcal{S}$, Hermitian and symmetric Toeplitz determinant expansions (equations (2)–(4)), holomorphic inverse properties on $B(0, 1/4)$, and inverse Taylor coefficient formulas $A_2, A_3, A_4$ (equation (6)).
  - **Lemma 1** (Prokhorov–Szynal, 1981): $|c_1| \le 1$, $|c_2| \le 1 - |c_1|^2$, and $|c_3 + \mu c_1 c_2 + \nu c_1^3| \le |\nu|$ across $D_4 \cup D_6 \cup D_7$ for analytic Schwarz maps $\omega : \mathbb{D} \to \mathbb{D}$ with $\omega(0) = 0$ (`Complex.IsSchwarzMap`).
  - The Fekete–Szegö inequality $|a_3 - a_2^2| \le 1$ on $\mathcal{S}$ (via Gronwall's area theorem on $\zeta \mapsto f(\zeta^{-1})^{-1}$), the lower bound $\mathrm{Re}\,T_{3,1}(f) \ge -1$, **Theorem 1** ($T_{2,1}(f^{-1}) = T_{2,1}(f)$ and $T_{3,1}(f^{-1}) = T_{3,1}(f)$), and the symmetric invariance $T^s_{3,1}(f^{-1}) = T^s_{3,1}(f)$.
  - **Theorem 3** (bounded turning $\mathcal{R}$), **Theorem 4** (starlike $\mathcal{S}^\star$), **Theorem 5** (convex $\mathcal{C}$), the sharp $|T^s_{3,1}(f^{-1})|$ bounds on $\mathcal{R}, \mathcal{S}^\star, \mathcal{C}$ noted on page 5, and simultaneous sharpness on explicit holomorphic extremal maps (`extremalBoundedTurning`, `extremalF2`, `extremalConvex`).
- **Imported external theorem on the full class $\mathcal{S}$**:
  - The upper bounds over the general univalent class $\mathcal{S}$ that rely on $|a_3| \le 3$ and $|a_4| \le 4$ (**Theorem A** upper bound $\mathrm{Re}\,T_{3,1}(f) \le 8$, **Theorem B**, **Corollary 1** upper bound $\mathrm{Re}\,T_{3,1}(f^{-1}) \le 8$, and **Theorem 2**) invoke de Branges' coefficient theorem `Complex.norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht` (L. de Branges, *Acta Math.* 154 (1985), 137–152). Note that in Corollary 1, the four sharp boundary values $\{-3, 1, -1, 8\}$ on $\mathcal{S}$ are attained respectively by the Koebe function $k(z) = z / (1 - z)^2$ ($-3$ and $8$), $f_1(z) = z / (1 - z + z^2)$ ($-1$), and $f(z) = z$ ($1$, since $T_{2,1}(k^{-1}) = -3$ and $T_{2,1}(f_1^{-1}) = 0$).

Minor typographical discrepancies in `arXiv:2512.21007v1` and their verified Lean counterexamples are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result (`MONT-2025-6-v1.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2512_21007`) |
|:--- |:--- |:--- |
| §1 Subclass characterizations ($\mathcal{R}, \mathcal{S}^\star, \mathcal{C}$), $T_{q,n}(f), T^s_{q,n}(f)$, $f^{-1}$ & eqs. (1)–(6) | `Papers/arxiv_2512_21007/Defs.lean` | `isStarlikeUnivalent_iff_re_pos`, `isConvexAnalytic_iff_re_pos`, `toeplitzMatrix`, `toeplitzDet`, `taylorSymmToeplitzDet_three_one_of_one`, `taylorCoeffZero_invFunOn_{two,three,four}` |
| §1 Lemma 1 (Prokhorov–Szynal) & §3 Cayley–Schwarz formulas | `Papers/arxiv_2512_21007/ProkhorovSzynal.lean` | `prokhorovRegionD4`, `prokhorovRegionD6`, `prokhorovRegionD7`, `norm_prokhorovSzynal_le`, `lemma1_prokhorov_szynal`, `taylorCoeffZero_of_{isNoshiroWarschawski,isStarlikeUnivalent,isConvexAnalytic}_schwarz` |
| §1 Theorems A & B; §2 Theorem 1 & Corollary 1; §3 Theorem 2 | `Papers/arxiv_2512_21007/GeneralClass.lean` | `norm_taylorCoeffZero_three_sub_sq_le_one`, `theoremA_toeplitzDet_bounds`, `theoremB_symmToeplitzDet_bounds`, `theorem1_toeplitzDet_invFunOn`, `corollary1_toeplitzDet_invFunOn_bounds`, `theorem2_symmToeplitzDet_invFunOn_bounds`, `extremalF1`, `extremalF2` |
| §3 Theorems 3, 4, & 5 ($\mathcal{R}$, $\mathcal{S}^\star$, $\mathcal{C}$) & sharpness | `Papers/arxiv_2512_21007/Subclasses.lean` | `theorem3_symmToeplitzDet_invFunOn_of_isNoshiroWarschawski`, `theorem4_symmToeplitzDet_invFunOn_of_isStarlikeUnivalent`, `theorem5_symmToeplitzDet_invFunOn_of_isConvexAnalytic`, `extremalBoundedTurning`, `extremalConvex` |
| Paper umbrella | `Papers/arxiv_2512_21007.lean` | Re-exports all modules above |
