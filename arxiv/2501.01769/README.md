# A Topological Proof of the Archimedean Axiom for Archimedean Copulas (`arXiv:2501.01769v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four minor statement and proof discrepancies in the compiled source `main.tex` of Victory Idowu, *A Topological Proof of the Archimedean Axiom for Archimedean Copulas* (`arXiv:2501.01769v1`, 2025-01-03), together with compiling Lean 4 counterexamples in `Papers/arxiv_2501_01769/Counterexamples.lean` and the amended formulations used in `Papers/arxiv_2501_01769/Defs.lean`, `Papers/arxiv_2501_01769/ArchimedeanGenerator.lean`, and `Papers/arxiv_2501_01769/ArchimedeanAxiom.lean`.

### 1. Definition 2(1)–(2) (`main.tex:65, 67`): Grounding Threshold and Right-Continuity Argument

- **Source statement**: Definition 2 (`main.tex:62-70`, citing Durante, Fernández-Sánchez, and Sempi 2013) defines a $d$-dimensional cumulative distribution function $F : \bar{\mathbb{R}}^d \to [0, 1]$ on $\bar{\mathbb{R}}^d = [-\infty, +\infty]^d$ with:
  1. "for every $\mathbf{x} \in \bar{\mathbb{R}}$ [sic] if at least one argument of $\mathbf{x}$ is 0 then $F(\mathbf{x}) = 0$ and we define $F(+\infty, +\infty, \ldots, +\infty) = 1$";
  2. "for every $j \in \{1, 2, \ldots, d\}$ and for all $x_1, \ldots, x_{j-1}, x_{j+1}, \ldots, x_d \in \bar{\mathbb{R}}$, $t \in \mathbb{R}$, the mapping $t \mapsto F(x_1, \ldots, x_{j-1}, x_{j+1}, \ldots, x_d)$ is right continuous".
- **Note**: Condition (1) states the copula grounding property on $[0, \infty]^d$ rather than the general CDF grounding property on $[-\infty, +\infty]^d$ (which requires $F(\mathbf{x}) = 0$ whenever $x_j = -\infty$ for some $j$, as in Durante–Fernández-Sánchez–Sempi 2013), and condition (2) omits the varying argument $t$ in the $j$-th coordinate slot.
- **Counterexample (`Papers.arxiv_2501_01769.def2_counterexample_dirac_neg_one`)**: The joint CDF `diracNegOneJointCdf` of the Dirac probability measure $\delta_{(-1, -1)}$ on $\mathbb{R}^2$ satisfies all standard $2$-dimensional CDF axioms (`IsMultivariateCdf 2`) yet has $F(0, 0) = 1 \neq 0$.
- **Formalization**: `IsMultivariateCdf` uses `∃ j, x j = ⊥` ($-\infty$) for general CDFs on $\bar{\mathbb{R}}^d$ and places `t` in the $j$-th coordinate via `Function.update x j (s : EReal)`. For extended copulas `multivariateCopulaERealExtend C`, `multivariateCopulaERealExtend_eq_zero_of_nonpos` additionally establishes vanishing whenever any coordinate satisfies $x_j \le 0$.

### 2. Definition 4 (`main.tex:83`): Order of $\varphi$ and $\varphi^{[-1]}$

- **Source statement**: Definition 4 (`main.tex:79-98`, citing Joe 2014) writes
  $$C(\mathbf{u}) = \varphi\left(\sum_{j=1}^d \varphi^{[-1]}(u_j)\right), \qquad \mathbf{u} \in [0, 1]^d,$$
  for a continuous strictly decreasing generator $\varphi : [0, 1] \to [0, \infty]$ with $\varphi(1) = 0$ and pseudo-inverse $\varphi^{[-1]}$ defined in Eq. (1) (`main.tex:92-97`).
- **Note**: The roles of $\varphi$ and $\varphi^{[-1]}$ are transposed in `main.tex:83`; the standard representation (which the paper itself uses in the proof of Lemma 3.1 at `main.tex:123`, $\varphi^{[-1]}(\varphi(u) + \varphi(v))$) is $C(\mathbf{u}) = \varphi^{[-1]}\bigl(\sum_{j=1}^d \varphi(u_j)\bigr)$.
- **Counterexamples (`Papers.arxiv_2501_01769.def4_swapped_out_of_domain_at_zero`, `Papers.arxiv_2501_01769.def4_swapped_exp_at_one`)**:
  - For every dimension $d \ge 2$ and every generator $\varphi$ satisfying Definition 4(1)–(3), $\varphi^{[-1]}(0) = 1$, so at $\mathbf{u} = \mathbf{0}$ the sum $\sum_{j=1}^d \varphi^{[-1]}(0) = d \ge 2$ lies outside the domain $[0, 1]$ of $\varphi$.
  - For the standard independence/exponential generator `expExtendedGen` ($\varphi(u) = -\log u$ on $(0, 1]$, $\varphi(0) = \infty$), at $\mathbf{u} = (1, 1)$ the sum $s = \varphi^{[-1]}(1) + \varphi^{[-1]}(1) = 2e^{-1}$ lies in $[0, 1]$, yet $\varphi(s) = 1 - \log 2 \neq 1$, violating the copula boundary axiom $C(1, 1) = 1$.
- **Formalization**: `archimedeanGenOp` and `multivariateArchimedeanGenOp` formalize $C(\mathbf{u}) = \varphi^{[-1]}\bigl(\sum_{j=1}^d \varphi(u_j)\bigr)$, matching `main.tex:123`.

### 3. Lemma 3.1 (`main.tex:118-120`): Omitted Boundary Hypotheses $u < 1$ and $v > 0$

- **Source statement**: Lemma 3.1 (`main.tex:118-120`) states: "For any Archimedean copula $C$, $V_C([0, u] \times [0, v]) < v$ for any $v < 1$."
- **Note**: The statement omits the hypotheses $u < 1$ and $v > 0$ (both of which are used in the arguments: `main.tex:123` invokes $\varphi(u) > \varphi(1) = 0$ for $u \in (0, 1)$, and `main.tex:174` invokes the bound for $v > 0$).
- **Counterexamples (`Papers.arxiv_2501_01769.lemma31_counterexample_u_one`, `Papers.arxiv_2501_01769.lemma31_counterexample_v_zero`)**: For the Archimedean independence copula $C(u, v) = uv$ (`Copula.indep`), $V_C([0, 1] \times [0, 1/2]) = 1/2 \not< 1/2$ at $u = 1, v = 1/2 \in (0, 1)$, and $V_C([0, 1/2] \times [0, 0]) = 0 \not< 0$ at $u = 1/2 \in (0, 1), v = 0 < 1$.
- **Formalization**: `isArchimedeanCopula_lt_right` and `hVolume_archimedeanCopula_lt_right` include the sharp boundary hypotheses `u < 1` and `0 < v` (alongside the symmetric contraction `hVolume_archimedeanCopula_lt_left` for `0 < u` and `v < 1`).

### 4. Section 4 (`main.tex:140, 161, 172`): Continuity of Copulas vs. Marginals and Monotonicity Direction of $f_n(u)$

- **Source statement**: Section 4 (`main.tex:140`) begins: "Suppose $C$ is [sic] has discontinuities over the box $B = [0, u] \times [0, v]$. Consider the partition of $B = \cup_{k,j} B_{k,j}$, where $C$ is continuous", and later (`main.tex:161`) writes: "As $f_n(u)$ is non-decreasing, $V_C^{n+1}(u) \le V_C^n(u)$".
- **Note**:
  1. Even when the underlying marginal distribution functions $F_1, F_2$ (and joint CDF $F(x, y) = C(F_1(x), F_2(y))$) have jump discontinuities (`archimedeanAxiom_sklar_discontinuous`), every bivariate copula $C : [0, 1]^2 \to [0, 1]$ is globally $1$-Lipschitz continuous on $[0, 1]^2$ (`Copula.continuous_uncurry`, recorded in `not_exists_discontinuous_copula`, which also justifies passing to the limit $\lim_{n \to \infty} C(u, f_n(u)) = C(u, L)$ at `main.tex:172`); moreover, the finite box-partition telescoping identity (`hVolume_partition_sum`) holds unconditionally for every $H : \bar{\mathbb{R}}^2 \to \mathbb{R}$ and every grid partition of $[0, u] \times [0, v]$.
  2. At `main.tex:161`, "non-decreasing" reverses the monotonicity direction proved in Lemma 3.2 (`main.tex:127`, $f_{n+1}(u) \le f_n(u)$, i.e., non-increasing / `Antitone`).
- **Counterexample (`Papers.arxiv_2501_01769.sec4_noninc_counterexample_indep`)**: For the Archimedean independence copula `Copula.indep` at $u = 1/2 \in (0, 1)$, $f_2(1/2) = 1/4 < 1/2 = f_1(1/2)$, so the positive-index sequence $n \mapsto f_{n+1}(1/2)$ is not non-decreasing.
- **Formalization**: `recursiveVolume_antitone` derives $V_C^{n+1}(u) \le V_C^n(u)$ directly from `antitone_copulaPower` (Lemma 3.2) and right-monotonicity of $C$.

## Source & Attribution

- **Title**: *A Topological Proof of the Archimedean Axiom for Archimedean Copulas*
- **Author(s)**: Victory Idowu
- **Copyright**: Copyright © 2025 Victory Idowu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01769 (`arXiv:2501.01769`, version `arXiv:2501.01769v1`, 2025-01-03); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Victory Idowu, *A Topological Proof of the Archimedean Axiom for Archimedean Copulas* (`arXiv:2501.01769v1`, `main.tex`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

All declarations are isolated inside `namespace Papers.arxiv_2501_01769` and stated on canonical `Mathlib` and `PaperLib` carriers (`unitInterval`, `EReal`, `ℝ≥0∞`, `ProbabilityTheory.Copula`, `ProbabilityTheory.MultivariateCopula`, `ProbabilityTheory.IsFiniteArchimedeanGenerator`, `ProbabilityTheory.IsStrictLaplaceGenerator`).

## Module Structure

- `Papers/arxiv_2501_01769/Defs.lean`: Section 2, Definitions 1–3 (`vertexSign`, `boxVertices`, `hVolume`, `erealToUnit`, `IsMultivariateCdf`, `IsMultivariateCdf.mono_update`, `IsUnivariateCdf`, `sklarCdf`, `isMultivariateCdf_sklarCdf`, `multivariateCopulaERealExtend`, `copulaERealExtend`, `isMultivariateCopula_restrict_of_isMultivariateCdf`, `hVolume_copulaERealExtend_origin`).
- `Papers/arxiv_2501_01769/ArchimedeanGenerator.lean`: Section 2, Definitions 4–5 (`IsExtendedArchimedeanGen`, `genPseudoInv`, `eq_genPseudoInv_iff_of_le_zero`, `archimedeanGenOp`, `IsArchimedeanCopula`, `IsMultivariateArchimedeanCopula`, bridges `isArchimedeanCopula_ofFiniteArchimedean` and `isArchimedeanCopula_ofStrictLaplace`, and recursive $C$-powers `copulaPower`).
- `Papers/arxiv_2501_01769/ArchimedeanAxiom.lean`: Idempotent behavior at `{0, 1}` (Section 2 Remark), strict contraction (amended Lemma 3.1), monotone decrease of $C$-powers (Lemma 3.2), box-partition telescoping $H$-volume identity, strictly increasing uniform grid partitions with vanishing mesh and two-parameter refinement limit, monotone recursive volume sequence $V_C^n(u)$, convergence $f_n(u) \to 0$, Theorem 2.1 (the Archimedean axiom), instantiations on discontinuous Sklar distributions (`bernoulliHalfUnit`, `archimedeanAxiom_sklar_discontinuous`), `Copula.indep`, `Copula.frechetLower`, and `Copula.clayton`, and the `Copula.frechetUpper` non-Archimedean obstruction.
- `Papers/arxiv_2501_01769/Counterexamples.lean`: Compiling Lean 4 counterexamples on genuine carriers witnessing the four source statement/proof discrepancies documented in `## Formalization Notes`.

## Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2501_01769`) | Notes |
|:--- |:--- |:--- |
| Section 2, Definition 1 (`main.tex:46-59`) | `vertexSign`, `boxVertices`, `hVolume`, `hVolume_eq_vertex_sum`, `hVolume_eq_zero_of_eq`, `hVolume_two_eq` | $H$-volume $V_H([\mathbf{a}, \mathbf{b}])$ on $\bar{\mathbb{R}}^d = [-\infty, +\infty]^d$ and identification with `hyperrectVol` and `Copula.rectVol` |
| Section 2, Definition 2 (`main.tex:62-70`) | `erealToUnit`, `unitToEReal`, `IsMultivariateCdf`, `IsMultivariateCdf.mono_update`, `IsUnivariateCdf`, `sklarCdf`, `isMultivariateCdf_sklarCdf`, `isMultivariateCdf_multivariateCopulaERealExtend` | Extended-real CDF axioms and Sklar compositions for general (including non-continuous) marginals (`## Formalization Notes` item 1 repairs grounding at $-\infty$ and varying slot $t$) |
| Section 2, Definition 3 (`main.tex:73-77`) | `multivariateCopulaERealExtend`, `copulaERealExtend`, `multivariateCopulaERealExtend_marginal`, `isMultivariateCopula_restrict_of_isMultivariateCdf`, `hVolume_copulaERealExtend_origin` | Clamped extension and `[0, 1]^d` restriction between `IsMultivariateCdf d` with `Uniform(0, 1)` marginals and `MultivariateCopula d`, plus $V_C([0, u] \times [0, v]) = C(u, v)$ |
| Section 2, Definition 4 (`main.tex:79-98`) | `IsExtendedArchimedeanGen`, `genPseudoInv`, `eq_genPseudoInv_iff_of_le_zero`, `genPseudoInv_eq_zero_of_ge`, `archimedeanGenOp`, `IsArchimedeanCopula`, `IsMultivariateArchimedeanCopula`, `isArchimedeanCopula_ofFiniteArchimedean`, `isArchimedeanCopula_ofStrictLaplace` | Extended $[0, \infty]$-valued generator $\varphi$, pseudo-inverse $\varphi^{[-1]}$ (Eq. (1)), piecewise/Galois calculus, and bridges to finite/strict Archimedean families (`## Formalization Notes` item 2) |
| Section 2, Definition 5 (`main.tex:101-103`) | `copulaPower`, `copulaPower_zero`, `copulaPower_one`, `copulaPower_succ`, `copulaPower_archimedean` | Recursive $C$-power $f_1(u) = u$, $f_{n+1}(u) = C(u, f_n(u))$ |
| Section 2, Remark (`main.tex:111-113`) | `copulaPower_at_one`, `copulaPower_succ_eq_self_at_one`, `not_tendsto_copulaPower_at_one_zero`, `not_archimedeanAxiom_at_one`, `copulaPower_at_zero`, `copulaPower_succ_eq_self_at_zero`, `not_strictAnti_copulaPower_at_zero`, `not_archimedeanAxiom_at_v_zero` | Stabilization at idempotents $\{0, 1\}$ and failure of the Archimedean axiom at endpoints |
| Section 3, Lemma 3.1 (`main.tex:118-124`) | `isArchimedeanCopula_lt_right`, `hVolume_archimedeanCopula_lt_right`, `isArchimedeanCopula_lt_left`, `hVolume_archimedeanCopula_lt_left` | Sharp strict contraction $V_C([0, u] \times [0, v]) = C(u, v) < v$ for $u < 1$ and $v > 0$ (`## Formalization Notes` item 3) |
| Section 3, Lemma 3.2 (`main.tex:126-137`) | `copulaPower_succ_le`, `antitone_copulaPower` | Monotone decrease $f_{n+1}(u) \le f_n(u)$ |
| Section 4 (`main.tex:139-180`) | `not_exists_discontinuous_copula`, `hVolume_partition_sum`, `uniformPartition`, `uniformPartition_strictMonoOn`, `tendsto_uniformPartition_mesh_zero`, `tendsto_hVolume_uniformPartition_prod`, `tendsto_hVolume_partition_sum`, `recursiveVolume`, `recursiveVolume_antitone`, `tendsto_copulaPower_zero`, `tendsto_recursiveVolume_zero` | Telescoping box-partition sum, vanishing-mesh uniform grid refinement, monotone recursive volumes $V_C^n(u)$, and convergence $f_n(u) \to 0$ (`## Formalization Notes` item 4) |
| Section 2, Theorem 2.1 (`main.tex:106-108, 179`) | `archimedeanAxiom_Ioo`, `archimedeanAxiom`, `bernoulliHalfUnit`, `archimedeanAxiom_sklar_discontinuous`, `archimedeanAxiom_ofFiniteArchimedean`, `archimedeanAxiom_ofStrictLaplace`, `archimedeanAxiom_indep`, `archimedeanAxiom_frechetLower`, `archimedeanAxiom_clayton`, `not_isArchimedeanCopula_frechetUpper` | Archimedean axiom $\exists n \ge 1, f_n(u) < v$ on $(0, 1)^2$ and $[0, 1) \times (0, 1]$, discontinuous Sklar CDF instantiation, concrete family instantiations, and `Copula.frechetUpper` obstruction |
