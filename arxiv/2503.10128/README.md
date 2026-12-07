# Min-max relations for tuples of operators in terms of component spaces (`arXiv:2503.10128v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Arpita Mal, *"Min-max relations for tuples of operators in terms of component spaces"* (`arXiv:2503.10128v2`, compiled source `Tuple-AFA-r1.tex`).

## Formalization Notes

The notes below record the mathematical discrepancies and implicit side conditions found while formalizing the compiled source `Tuple-AFA-r1.tex` (`arXiv:2503.10128v2`) by Arpita Mal, together with the verified Lean counterexamples and amended formulations.

---

### 1. Missing Scaling Weights (and Real-Part Projection) in Theorem 2.5

#### Source statement
- **Location**: `Tuple-AFA-r1.tex`, Theorem 2.5 (lines 274–289); also the unnumbered directional-derivative display in Section 1 (lines 89–91).
- **Claimed inequality**: For reflexive $\mathcal{X}$ and compact operators $\mathcal{T}, \mathcal{S} \in \mathcal{K}(\mathcal{X}, \ell_p^d(\mathcal{Y}))$ ($1 \le p < \infty$) satisfying $\bigcap_{i=1}^d M_{T_i} \ne \emptyset$,
  $$\sum_{i=1}^d \rho_-(T_i, S_i) \le \rho_-(\mathcal{T}, \mathcal{S}) \le \rho_+(\mathcal{T}, \mathcal{S}) \le \sum_{i=1}^d \rho_+(T_i, S_i).$$
- **Background formula at lines 89–91**: $\rho_+(x, y) = \sup\{f(y) : f \in E_{J(x)}\}$ and $\rho_-(x, y) = \inf\{f(y) : f \in E_{J(x)}\}$ without taking $\mathrm{Re}(f(y))$ over $\mathbb{F} = \mathbb{C}$.

#### Discrepancy and mechanism
1. **Unweighted sum fails for $1 < p < \infty$**: In the proof of Theorem 2.5 (lines 281–285), an extreme point $\phi \in E_{J(\mathcal{T})}$ has the form $\phi = f \otimes x$ with $f = (f_1, \dots, f_d) \in E_{\ell_q^d(\mathcal{Y}^*)}$ and $x \in M_{\mathcal{T}} \cap E_{\mathcal{X}}$. Equality in Hölder's inequality forces $f_i(T_i x) = \|f_i\|\,\|T_i\|$, **not** $f_i(T_i x) = \|T_i\|$: for $1 < p < \infty$ and $\mathcal{T} \ne 0$, each component norm is
   $$\|f_i\| = \left(\frac{\|T_i\|}{\|\mathcal{T}\|}\right)^{p - 1}.$$
   Consequently, $\mathrm{Re}(f_i(S_i x))$ is bounded by $(\|T_i\| / \|\mathcal{T}\|)^{p - 1} \rho_+(T_i, S_i)$ rather than $\rho_+(T_i, S_i)$, and the unweighted sum can be strictly smaller than $\rho_+(\mathcal{T}, \mathcal{S})$ when $\rho_+(T_i, S_i) < 0$. (At $p = 1$, $q = \infty$, and nonzero components have $\|f_i\| = 1$, so the unweighted bound does hold at $p = 1$.)
2. **Real part over $\mathbb{C}$**: Over $\mathbb{F} = \mathbb{C}$, the one-sided directional derivatives $\rho_{\pm}(x, y)$ are real, and the extreme-point representation takes $\mathrm{Re}(f(y))$ (formalized in `NormedSpace.isLUB_re_apply_extremePoints_unitDualitySet` and `NormedSpace.isGLB_re_apply_extremePoints_unitDualitySet`).

#### Counterexample (`Papers.arxiv_2503_10128.th_07_unweighted_counterexample`)
Take $\mathbb{F} = \mathbb{R}$, $\mathcal{X} = \mathcal{Y} = \mathbb{R}$, $d = 2$, $p = 2$, $\mathcal{T} = (\mathrm{id}, \mathrm{id})$, and $\mathcal{S} = (-\mathrm{id}, -\mathrm{id})$:
- All standing hypotheses hold: $\mathbb{R}$ is reflexive, $\mathcal{T}, \mathcal{S} \in \mathcal{K}(\mathbb{R}, \ell_2^2(\mathbb{R}))$, and $1 \in M_{T_1} \cap M_{T_2}$.
- $\|\mathcal{T}\| = \sqrt{2}$, so $\rho_+(\mathcal{T}, \mathcal{S}) = \rho_+(\mathcal{T}, -\mathcal{T}) = -\sqrt{2}$.
- Meanwhile $\rho_+(T_1, S_1) = \rho_+(T_2, S_2) = -1$, so $\rho_+(T_1, S_1) + \rho_+(T_2, S_2) = -2 < -\sqrt{2} = \rho_+(\mathcal{T}, \mathcal{S})$.

#### Formalized resolution
- **`Papers.arxiv_2503_10128.th_07_weighted`** (`Papers/arxiv_2503_10128/LpGateauxSmooth.lean`): for all $1 \le p < \infty$ with $\mathcal{T} \ne 0$,
  $$\sum_{i} \left(\frac{\|T_i\|}{\|\mathcal{T}\|}\right)^{p-1} \rho_-(T_i, S_i) \le \rho_-(\mathcal{T}, \mathcal{S}) \le \rho_+(\mathcal{T}, \mathcal{S}) \le \sum_{i} \left(\frac{\|T_i\|}{\|\mathcal{T}\|}\right)^{p-1} \rho_+(T_i, S_i).$$
- **`Papers.arxiv_2503_10128.th_07_unweighted_p1`**: retains the exact unweighted inequality at $p = 1$ (including $\mathcal{T} = 0$).
- **`Papers.arxiv_2503_10128.cor_03`**: Corollary 2.6 follows from the weighted inequality without additional assumptions, since the nonnegative weights preserve equality $\rho_-(T_i, S_i) = \rho_+(T_i, S_i)$ across the sum.

---

### 2. First Component in Example 2.8 Is Smooth

#### Source statement
- **Location**: `Tuple-AFA-r1.tex`, Example 2.8 (lines 306–315; also introducing prose at line 304).
- **Claimed property**: For $1 < m < \infty$ and $\mathcal{X} = \mathcal{Y} = \ell_m^d$, defining for $1 \le n \le d$
  $$T_n(x) = \Bigl(x_1, \frac{x_2}{n+1}, \dots, \frac{x_{n-1}}{n+1}, x_n, \frac{x_{n+1}}{n+1}, \dots, \frac{x_d}{n+1}\Bigr),$$
  the text states that $M_{T_n} = \mathrm{span}\{e_1, e_n\} \cap S_{\mathcal{X}}$ and *"So $T_n$ is not smooth for any $1 \le n \le d$."*

#### Discrepancy and mechanism
At $n = 1$ (index `0 : Fin D` in 0-based Lean indexing), $\mathrm{span}\{e_1, e_1\} = \mathrm{span}\{e_1\}$ is one-dimensional rather than two-dimensional:
$$T_1(x) = \Bigl(x_1, \frac{x_2}{2}, \dots, \frac{x_d}{2}\Bigr), \qquad M_{T_1} = \{\alpha e_1 : |\alpha| = 1\}.$$
Because $\ell_m^d$ ($1 < m < \infty$) is smooth, $T_1 e_1 = e_1$ is a smooth point of $\ell_m^d$, so $T_1$ **is** smooth (`IsSmoothAt 𝕜 (ex28Op 𝕜 m 0)`). For $2 \le n \le d$ (`n ≠ 0`), $\mathrm{span}\{e_1, e_n\}$ is genuinely two-dimensional and both $e_1, e_n \in M_{T_n}$, so $T_n$ is indeed non-smooth.

#### Counterexample and formalized resolution
- **`Papers.arxiv_2503_10128.ex_2_8_component_smooth_iff`** (`Papers/arxiv_2503_10128/LpGateauxSmooth.lean`): proves the exact characterization for every $D \ge 1$, $1 < m < \infty$, and $n : \mathrm{Fin}\, D$,
  $$\mathrm{IsSmoothAt}\ \mathbb{K}\ (\mathrm{ex28Op}\ \mathbb{K}\ m\ n) \iff n = 0.$$
  In particular, the 1-based first operator $T_1$ (`n = 0`) is smooth, giving a counterexample to the claim for $n = 1$, while every $n \ge 2$ (`n ≠ 0`) is non-smooth.
- **`Papers.arxiv_2503_10128.ex_2_8_tuple_smooth`**: for $d \ge 2$, taking the $d$-tuple $\mathcal{T}' = (T_2, \dots, T_{d+1})$ (`fun i : Fin d ↦ ex28Op 𝕜 m i.succ`) on $\ell_m^{d+1}$ yields a $d$-tuple in which **every** component $T_n$ is non-smooth, $\bigcap_{i=1}^d M_{T'_i} = \{\alpha e_1 : |\alpha| = 1\}$, and yet $\mathcal{T}' \in \mathcal{K}(\ell_m^{d+1}, \ell_p^d(\ell_m^{d+1}))$ is smooth.

---

### 3. Non-Degeneracy and Scoping in Remark 2.7

#### Source statement
- **Location**: `Tuple-AFA-r1.tex`, Remark 2.7 (lines 300–302).
- **Statement**: *"In Example 2.4, if we additionally assume that $\mathcal{X}$ is strictly convex, and $\mathcal{Y}$ is smooth, then it is easy to check that $\bigcap_{j=1}^d M_{T_j} = \{\alpha x : |\alpha| = 1\}$. Therefore, each $T_j$ is smooth, and so the tuple $\mathcal{T}$ is smooth by Corollary 2.6."*

#### Discrepancy and mechanism
1. **Restriction to Example 2.4(a)**: In Example 2.4(b), taking $\Lambda_j = (1, 1, 0, \dots) \in c_0$ satisfies $\Lambda_{j,1} = 1$ and $\|\Lambda_j\|_\infty = 1$, yet both $e_1, e_2 \in M_{T_j}$, so $M_{T_j} \ne \{\alpha e_1 : |\alpha| = 1\}$ and $T_j$ is not smooth even though $\ell_m$ ($1 < m < \infty$) is strictly convex and smooth.
2. **Implicit $A \ne 0$ condition in Example 2.4(a)**: If $A = 0$ in Example 2.4(a), then $T_j = 0$, so $M_{T_j} = S_{\mathcal{X}} \ne \{\alpha x : |\alpha| = 1\}$ whenever $\dim \mathcal{X} \ge 2$ (for instance on $\mathcal{X} = \ell_2^2(\mathbb{R})$) and $T_j = 0$ is not smooth.

#### Formalized resolution
- **`Papers.arxiv_2503_10128.rem_ex_01_smooth`** (`Papers/arxiv_2503_10128/LpGateauxSmooth.lean`): explicitly assumes `(hA : A ≠ 0)` and is formulated for Example 2.4(a) (`ex01Operator`).

## Source & Attribution

- **Title**: *Min-max relations for tuples of operators in terms of component spaces*
- **Author(s)**: Arpita Mal
- **Copyright**: Copyright © 2025 Arpita Mal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.10128 (`arXiv:2503.10128v2`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in Section 1 (reused literature prerequisites) and Section 2 (all numbered propositions, lemmas, theorems, corollaries, examples, remarks, and display equations) of `Tuple-AFA-r1.tex` are formalized **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Mathematical statement discrepancies and implicit hypotheses in `Tuple-AFA-r1.tex` (Theorem 2.5 missing scaling weights for $1 < p < \infty$, Remark 2.7 non-degeneracy $A \ne 0$ and scoping to Example 2.4(a), and Example 2.8 first-component smoothness) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Canonical Shared Carriers & Upstream Prerequisites

The formalization states every theorem directly on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Finite $\ell_p$-direct sums $\ell_p^d(\mathcal{Y}_k)$ and $\ell_p^d$: `PiLp p Y` (`Mathlib.Analysis.Normed.Lp.PiLp`), with dual identification `PiLp.dualLinearIsometryEquiv`, Hölder equality alignment, unit-ball extreme points, reflexivity transfer, and smoothness for $1 < p < \infty$ (`PaperLib.Analysis.NormedSpace.PiLpDual`).
- Bounded and compact operator spaces $\mathcal{L}(\mathcal{X}, \mathcal{Y})$ and $\mathcal{K}(\mathcal{X}, \mathcal{Y})$: `X →L[𝕜] Y` and `compactOperator (RingHom.id 𝕜) X Y`, with norm-attainment sets `ContinuousLinearMap.normAttainmentSet` and `c₀`-diagonal compact operators `lp.isCompactOperator_diagonalCLM`.
- Birkhoff–James orthogonality, best approximation, and directional Gâteaux norm tangents: `NormedSpace.IsBirkhoffOrthogonal`, `NormedSpace.metricProjSet`, `NormedSpace.normTangentPos`, `NormedSpace.normTangentNeg`, `NormedSpace.IsSmoothAt`, `NormedSpace.IsSmoothNorm`, and `NormedSpace.strictConvexSpace_iff_isSmoothNorm_strongDual`.
- Background theorems from Section 1 (`Tuple-AFA-r1.tex`, lines 88–125):
  - Extreme-point representation of one-sided Gâteaux norm derivatives (`NormedSpace.isLUB_re_apply_extremePoints_unitDualitySet`, `NormedSpace.isGLB_re_apply_extremePoints_unitDualitySet`) and Singer's best-approximation theorem (Theorem 1.1, `Submodule.exists_extremePoints_of_mem_metricProjSet_finrank`, `Submodule.mem_metricProjSet_of_exists_extremePoints`) in `PaperLib.Analysis.Normed.SingerExtreme`.
  - Ruess–Stegall extreme-point characterization in $\mathcal{K}(\mathcal{X}, \mathcal{Y})^*$ (equation `(1.2)`, `StrongDual.mem_extremePoints_closedBall_compactOperator_iff`), norm attainment on reflexive spaces (`IsCompactOperator.normAttainmentSet_nonempty_of_reflexive`), and smoothness/Birkhoff–James characterization for compact operators (`IsCompactOperator.isSmoothAt_iff_of_reflexive`, `IsCompactOperator.isBirkhoffOrthogonal_apply_of_isSmoothAt`) in `PaperLib.Analysis.Normed.CompactOperatorExtreme` (via `PaperLib.Analysis.LocallyConvex.MilmanConverse`).
  - Dual hyperplane distance formula `StrongDual.infDist_span_eq_opNorm_ker` and smooth-dual Birkhoff–James zero condition `StrongDual.exists_norm_eq_and_mul_eq_zero_of_isBirkhoffOrthogonal` in `PaperLib.Analysis.Normed.SingerExtreme`.

## Module Structure

- `Papers/arxiv_2503_10128/Defs.lean`: `tupleOp`, `compactTupleOp`, `scalarTuple`, `tupleSpan`, `tupleOpSpan`, `compactTupleOpSpan`, `strongDualToCompact`, `compactFunctionalTupleOp`, `compactFunctionalTupleOfOp`.
- `Papers/arxiv_2503_10128/LpMinMax.lean`: $1 \le p < \infty$ min-max distance bounds, best approximation theorems, and concrete operator-tuple examples (`lp_sum_infDist_apply_le` through `ex_01_b`).
- `Papers/arxiv_2503_10128/LpGateauxSmooth.lean`: $1 \le p < \infty$ directional Gâteaux derivative bounds, smoothness criteria and examples, and Birkhoff–James orthogonality equivalence (`th_07_weighted` through `ex_2_10`).
- `Papers/arxiv_2503_10128/LInfMinMax.lean`: $p = \infty$ operator-norm and distance min-max formulas, Birkhoff–James equivalence, functional-tuple corollaries, and directional Gâteaux formulas (`norm_tupleOp_top` through `th_06`).

## Theorem & Item Correspondence

All paper declarations reside in `namespace Papers.arxiv_2503_10128`:

| Source Item (`Tuple-AFA-r1.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Section 1, unnumbered display for $\rho_+/\rho_-$ (L89–91) | `NormedSpace.isLUB_re_apply_extremePoints_unitDualitySet`, `NormedSpace.isGLB_re_apply_extremePoints_unitDualitySet` | Repaired for $\mathbb{C}$ (`RCLike.re`) |
| Section 1, eq. `(1.2)` (L118–120) | `StrongDual.mem_extremePoints_closedBall_compactOperator_iff` | Proved unconditionally |
| Section 1, Theorem 1.1 (L122–125) | `Submodule.exists_extremePoints_of_mem_metricProjSet_finrank`, `Submodule.mem_metricProjSet_of_exists_extremePoints` | Proved unconditionally |
| Section 2, inline inequality (L141) | `lp_sum_infDist_apply_le` | Proved unconditionally |
| Proposition 2.1 & eq. `(2.1)` | `prop_04`, `eq_012` | Proved unconditionally |
| Equation `(2.2)` | `eq_013` | Proved unconditionally |
| Lemma 2.2 & eq. `(2.3)` | `lem_02`, `eq_01` | Proved unconditionally |
| Theorem 2.3 & eqs. `(2.4)`–`(2.5)` | `th_02`, `eq_02`, `eq_07` | Proved unconditionally |
| Example 2.4(a) (L239–257) | `ex_01_a` | Proved unconditionally (generalizes without reflexivity) |
| Example 2.4(b) (L259–265) | `ex_01_b` | Proved unconditionally (all $1 \le m \le \infty$) |
| Theorem 2.5 (L274–289) | `th_07_weighted`, `th_07_unweighted_p1`, `th_07_unweighted_counterexample` | Repaired with weights $(\|T_i\|/\|\mathcal{T}\|)^{p-1}$ (`## Formalization Notes`) |
| Corollary 2.6 (L293–298) | `cor_03` | Proved unconditionally |
| Remark 2.7 (L300–302) | `ex01Operator`, `rem_ex_01_smooth` | Scoped to Example 2.4(a) with $A \ne 0$ (`## Formalization Notes`) |
| Example 2.8 (L306–315) | `ex28Op`, `ex_2_8_component_smooth_iff`, `ex_2_8_tuple_smooth` | Discrepancy at $n = 1$ corrected (`## Formalization Notes`) |
| Corollary 2.9 & eq. `(2.8)` | `eq_06`, `cor_01_converse`, `cor_01` | Proved unconditionally |
| Example 2.10 (L336–352) | `ex210T₁`, `ex210T₂`, `ex210S₁`, `ex210S₂`, `ex_2_10` | Proved unconditionally |
| Theorem 2.11 (L358–381) | `norm_tupleOp_top`, `infDist_tupleOpSpan_top`, `th_01` | Proved unconditionally |
| Corollary 2.12 (L386–400) | `cor_04` | Proved unconditionally |
| Inline remark after Corollary 2.12 (L402) | `rem_cor_04` | Proved unconditionally |
| Corollary 2.13 (L404–416) | `cor_2_13_i`, `cor_2_13_ii`, `cor_2_13_iii`, `cor_2_13` | Proved unconditionally |
| Theorem 2.14 (L419–444) | `maxNormIndexSet`, `maxNormIndexSet_nonempty`, `th_06` | Proved unconditionally |
