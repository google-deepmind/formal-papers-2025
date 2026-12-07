# Lean 4 Formalization of `arXiv:2503.21642v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Picard number and the extension degree of period matrices of
complex tori* by Robert Auffarth and Jorge Duque Franco (`arXiv:2503.21642v2`, DOI
`10.1016/j.jpaa.2025.108097`), built on canonical complex-torus foundations in `PaperLib` and
`Mathlib`.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, example, and remark in
`arXiv:2503.21642v2` (`main.tex`, `intro.tex`, `s2.tex`, `s3.tex`) is formalized with
zero `sorry` solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with no external axiomatized megatheorems. All supporting complex-torus theory (isogenies, period
matrices, Néron–Severi groups, Rosati involutions, Poincaré complete reducibility, Hulek–Laface
Picard bounds, and Beauville–Shimizu CM splitting) is proved completely from first principles.

Four genuine mathematical discrepancies in the compiled source (overlapping index conditions for
$\mathcal{B}$ in Remark 2.1, equality conditions in Lemma 2.1, the missing $g \ge 2$ hypothesis in
Theorem 1.2 and Theorem 3.1, and the missing quaternionic-multiplication branch in Remark 3.4) are
documented in [Formalization Notes](#formalization-notes), each accompanied by formally verified counterexamples and
sharp repaired theorems.

## Module Map

- **`Papers/arxiv_2503_21642/PeriodExtension.lean`**:
  - Period extension field `F_X = ℚ({τ_{ij}})` and degree `d_X = [F_X : ℚ] ∈ ℕ∞` (Definition 2.1);
  - Functoriality under finite-kernel, surjective, isogeny, dual, product, power, and subtorus
    morphisms (Proposition 2.2, Remark 2.2);
  - Quadratic sum inequality and sharp equality characterization (Lemma 2.1,
    plus counterexamples `lemma_1202_erratum_r_eq_one_counterexample` and
    `lemma_1202_erratum_g_eq_two_k1_counterexample`).
- **`Papers/arxiv_2503_21642/PicardRankMatrix.lean`**:
  - Period-matrix linear map `T` and Picard rank formula `ρ = 2 g^2 - g - rank_ℚ(T)`
    (Proposition 2.1);
  - Repaired block-matrix decomposition `(I | ℬ | 𝒞)` and discrepancy witness
    `remark_2_1_blockB_discrepancy` (Remark 2.1);
  - Explicit dimension-`2` Picard formula `ρ = 6 - dim_ℚ ⟨1, τ₁₁, τ₁₂, τ₂₁, τ₂₂, det τ⟩`
    (Example 2.1);
  - Pair-subspace and extension-degree lower bounds (Proposition 2.3, Equation (2)).
- **`Papers/arxiv_2503_21642/ExtensionDegreeBounds.lean`**:
  - Projectivity (polarizability) of `ρ`-maximal complex tori (Remark 3.1);
  - Rearranged degree-Picard inequality (Equation (5)) and Beauville's `g ≥ 2` splitting;
  - Extension-degree Picard bounds for `d = 2, 3, 4` (`theorem_NS1002`, Theorem 1.2
    for `g ≥ 2`) and the `ρ < g → d ≥ 5` bound (Remark 3.2);
  - Endomorphism rank bound and five-way `ρ`-maximality characterization (`theorem_max_tfae` for
    `g ≥ 2`, `theorem_max_ii_to_v_tfae` for `g ≥ 1`, Theorem 3.1);
  - Dimension-`1` counterexamples (`thm_NS1002_erratum_dim_one_cubic`,
    `thm_NS1002_erratum_dim_one_quartic`, `theorem_max_erratum_dim_one`) and dimension-`2`
    intended-domain witnesses (`d = 2, 3, 4`).
- **`Papers/arxiv_2503_21642/StructureTheorems.lean`**:
  - Hulek–Laface self-product Picard bound (Equation (6));
  - Poincaré-decomposition Picard upper bound and CM-free specialization (`prop_1303_nat`,
    `prop_1303_rat`, `two_mul_picardNumber_le_of_no_cm_elliptic`, Proposition 3.1);
  - Odd period-degree Picard bound (`cor_1303`, Corollary 3.1);
  - Repaired Remark 3.4 structure dichotomy
    (`structure_dichotomy_of_picardNumber_eq_half_dim_mul_succ`);
  - Cubic-extension structure theorem (`thm_main`, Theorem 1.1: for an abelian
    variety of dimension `g ≥ 2` with `d_X = 3`, `X` is isogenous to `E^g` for a non-CM elliptic
    curve `E` and `ρ(X) = g(g+1)/2`), including the auxiliary `A × Y` elimination of simple abelian
    surfaces (`not_exists_simple_surface_periodDegree_three`) and non-vacuity witnesses for every
    `g ≥ 2` (`thm_main_nonvacuous`).
- **`Papers/arxiv_2503_21642/QuaternionicSurface.lean`**:
  - Explicit simple abelian surface `qmSurface` with quaternionic multiplication by the indefinite
    quaternion division algebra `(2, 3 / ℚ)` at `z = 2 i ∈ ℍ` (`dim = 2`, polarizable, simple,
    `ρ = 3`, `rank_ℤ End = 4`);
  - Formal refutations of the unamended Remark 3.4 in dimension `2` and every even dimension
    `g = 2k ≥ 2` (`not_remark_3_4`, `remark_3_4_counterexample`,
    `remark_3_4_counterexample_even_dim`).

## Shared Library Foundations (`PaperLib`)

Paper-independent complex-torus foundations were contributed as modular leaves under
`PaperLib/AlgebraicGeometry/AbelianVariety/ComplexTorus/`:
- `Basic`, `Isogeny`, `PeriodMatrix`, `CMSplitting`, `NeronSeveri`, `Rosati`,
  `PoincareReducibility`, `SimplePicardBounds`.

## Source & Attribution

- **Title**: *On the Picard number and the extension degree of period matrices of complex tori*
- **Author(s)**: Robert Auffarth, Jorge Duque Franco
- **Copyright**: Copyright © 2025 Robert Auffarth, Jorge Duque Franco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21642 (`arXiv:2503.21642v2`); DOI: https://doi.org/10.1016/j.jpaa.2025.108097; *Journal of Pure and Applied Algebra*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records genuine mathematical discrepancies found in the compiled source of Robert
Auffarth and Jorge Duque Franco, *On the Picard number and the extension degree of period matrices
of complex tori* (`arXiv:2503.21642v2`), together with formally verified Lean 4 counterexamples and
sharp repaired statements proved under standard Lean axioms.

### 1. Overlapping index conditions in the block matrix $\mathcal{B}$ (Remark 2.1)

- **Source location**: `s2.tex:60-66` (`arXiv:2503.21642v2`).
- **Issue**: For $i < j$ and $(i_0, j_0) \in \{1, \dots, g\}^2$, the remark defines
  $\mathcal{B}_{(i,j)(i_0,j_0)}$ as $\tau_{j_0 i}$ when $i < i_0$, $-\tau_{j_0 j}$ when $i_0 < j$,
  and $0$ otherwise. For $g \ge 3$ and any triple $i < i_0 < j$, both inequalities $i < i_0$ and
  $i_0 < j$ hold simultaneously, and neither branch matches the actual coefficient of $b_{i_0 j_0}$
  in $w_{ij} = a_{ij} + \sum_k (b_{jk}\tau_{ki} - b_{ik}\tau_{kj}) + \dots$, which is $0$ when
  $i_0 \notin \{i, j\}$.
- **Formal witness**: `Papers.arxiv_2503_21642.remark_2_1_blockB_discrepancy` (in
  `Papers/arxiv_2503_21642/PicardRankMatrix.lean`) constructs an explicit $3 \times 3$ period matrix
  $\tau$ with $p = (0, 2)$ and $q = (1, 1)$ where $0 < 1 < 2$, $\tau_{1,0} \ne 0$,
  $-\tau_{1,2} \ne 0$, $\tau_{1,0} \ne -\tau_{1,2}$, and the true matrix entry is $0$.
- **Sharp repair**: The disjoint index conditions $j = i_0$ (entry $\tau_{j_0 i}$) and $i = i_0$
  (entry $-\tau_{j_0 j}$), formalized in `Papers.arxiv_2503_21642.periodNSBlockB` and proved to
  represent $T$ in `Papers.arxiv_2503_21642.periodNeronSeveriMap_eq_blocks`.

### 2. Equality characterization in the quadratic sum inequality (Lemma 2.1)

- **Source location**: `s2.tex:181-183` (Lemma 2.1, `arXiv:2503.21642v2`).
- **Issue**: For $g = \sum_{j=1}^l n_j k_j + \sum_{j=l+1}^r k_j$ ($n_j \ge 2$, $k_j \ge 1$), the
  statement asserts that equality $2\sum_{j=1}^l n_j k_j^2 + \sum_{j=l+1}^r k_j^2 = g^2$ holds if
  and only if $(l = 1 \wedge n_1 = 2 \wedge r = 0)$ or $(l = 0 \wedge r = 1)$, summarized as "if
  and only if $g = 2 k_1$ or $g = k_1$".
  1. Under the standing summation convention $l \le r$, when the first sum has one term ($l = 1$)
     and the second sum $\sum_{j=l+1}^r k_j$ is empty, one has $r = l = 1$ rather than $r = 0$.
  2. The summary condition $g = 2 k_1 \vee g = k_1$ is necessary (in the corresponding branch) but
     not sufficient: at $l = 0, r = 2, k_1 = k_2 = 1$, we have $g = 2 = 2 k_1$ while
     $k_1^2 + k_2^2 = 2 < 4 = g^2$.
- **Formal counterexamples**:
  - `Papers.arxiv_2503_21642.lemma_1202_erratum_r_eq_one_counterexample` ($l = 1, r = 1, n_1 = 2,
    k_1 = 1$),
  - `Papers.arxiv_2503_21642.lemma_1202_erratum_g_eq_two_k1_counterexample` ($l = 0, r = 2,
    k_1 = k_2 = 1$).
- **Sharp repair**: For $1 \le g$ (equivalently $1 \le r$ with $l \le r$), equality holds if and
  only if $(l = 1 \wedge n_1 = 2 \wedge r = 1)$ or $(l = 0 \wedge r = 1)$, proved in
  `Papers.arxiv_2503_21642.two_mul_sum_sq_add_sum_sq_eq_iff`,
  `Papers.arxiv_2503_21642.two_mul_sum_sq_add_sum_sq_eq_iff_of_le`, and
  `Papers.arxiv_2503_21642.fin_two_mul_sum_sq_add_sum_sq_eq_iff`.

### 3. Dimension $g = 1$ in Theorem 1.2 and Theorem 3.1

- **Source locations**: `intro.tex:47-57` (Theorem 1.2) and
  `s3.tex:41-55` (Theorem 3.1, `arXiv:2503.21642v2`).
- **Issue**: Both theorems are stated for a complex torus $X$ of arbitrary dimension $g$, omitting
  the hypothesis $g \ge 2$ (also required to avoid dividing by $g(g-1) = 0$ in `s3.tex:18`,
  Equation (5)). Every elliptic curve ($g = 1$) satisfies $\rho(X) = 1 = g^2$ and is
  therefore $\rho$-maximal regardless of its period extension degree $\mathfrak{d}_X$. Consequently,
  at $g = 1$:
  - Item 1 of Theorem 1.2 ($\mathfrak{d} = 2 \iff X$ is $\rho$-maximal) fails for every non-CM
    elliptic curve;
  - Items 2 and 3 of Theorem 1.2 (which include the strict upper bound $\rho < g^2$) fail for
    elliptic curves with $\mathfrak{d} = 3$ and $\mathfrak{d} = 4$;
  - Condition (i) ($X$ is $\rho$-maximal) of Theorem 3.1 is not equivalent to conditions (ii)–(v).
- **Formal counterexamples** (in `Papers/arxiv_2503_21642/ExtensionDegreeBounds.lean`):
  - `Papers.arxiv_2503_21642.thm_NS1002_erratum_dim_one_cubic` (elliptic curve with non-real
    cubic period $\tau_3 = 2^{1/3}(-1/2 + \frac{\sqrt{3}}{2} i)$, $\mathfrak{d} = 3$, $\rho = 1$),
  - `Papers.arxiv_2503_21642.thm_NS1002_erratum_dim_one_quartic` (elliptic curve with quartic
    period $\tau_4 = 2^{1/4} i$, $\mathfrak{d} = 4$, $\rho = 1$),
  - `Papers.arxiv_2503_21642.theorem_max_erratum_dim_one`.
- **Sharp repair**: Theorem 1.2 and the full five-way equivalence (i)–(v) of Theorem 3.1 hold for
  all $g \ge 2$, proved in `Papers.arxiv_2503_21642.theorem_NS1002` and
  `Papers.arxiv_2503_21642.theorem_max_tfae`. Moreover, the four-way equivalence of conditions
  (ii)–(v) of Theorem 3.1 holds for all $g \ge 1$
  (`Papers.arxiv_2503_21642.theorem_max_ii_to_v_tfae`).

### 4. Missing quaternionic-multiplication branch in Remark 3.4

- **Source location**: `s3.tex:159-161` (`arXiv:2503.21642v2`).
- **Issue**: The remark claims that from the proof of Theorem 1.1, any abelian
  variety $X$ with $\rho(X) = \frac{g(g+1)}{2}$ containing no elliptic curves with complex
  multiplication satisfies the same structure conclusion as Theorem 1.1 (namely $X \sim E^g$ for a
  non-CM elliptic curve $E$). However, the proof of Theorem 1.1 yields the dichotomy
  $X \sim E^g$ or $X \sim A^{g/2}$ (with $A$ a simple abelian surface satisfying $\rho(A) = 3$),
  and eliminates the $A^{g/2}$ branch *only* by using the hypothesis $\mathfrak{d}_X = 3$ on the
  auxiliary product $A \times Y$ (`s3.tex:156`). Without the hypothesis $\mathfrak{d}_X = 3$, the
  $A^{g/2}$ branch genuinely occurs for every simple abelian surface $A$ with quaternionic
  multiplication and all of its powers $A^k$ ($k \ge 1$).
- **Formal counterexamples** (in `Papers/arxiv_2503_21642/QuaternionicSurface.lean`):
  Constructing the explicit simple abelian surface `qmSurface` with quaternionic multiplication by
  the indefinite quaternion division algebra $B = (2, 3 / \mathbb{Q})$ at $z = 2 i \in \mathbb{H}$,
  we prove $\dim A = 2$, $A$ is polarizable and simple, $\rho(A) = 3$, and
  $\mathrm{rank}_\mathbb{Z}\mathrm{End}(A) = 4$, yielding:
  - `Papers.arxiv_2503_21642.not_remark_3_4` (direct disproof of the universal statement),
  - `Papers.arxiv_2503_21642.remark_3_4_counterexample` (dimension $g = 2$),
  - `Papers.arxiv_2503_21642.remark_3_4_counterexample_even_dim` (every even dimension
    $g = 2k \ge 2$ via `qmSurface.pow k`).
- **Sharp repair**: `Papers.arxiv_2503_21642.structure_dichotomy_of_picardNumber_eq_half_dim_mul_succ`
  (in `Papers/arxiv_2503_21642/StructureTheorems.lean`) establishes the exact dichotomy for every
  abelian variety $X$ of dimension $g \ge 2$ with $\rho(X) = \frac{g(g+1)}{2}$ containing no CM
  elliptic curve: either $X \sim E^g$ for a non-CM elliptic curve $E$, or $g = 2k$ is even and
  $X \sim A^k$ for a simple abelian surface $A$ with $\rho(A) = 3$.
