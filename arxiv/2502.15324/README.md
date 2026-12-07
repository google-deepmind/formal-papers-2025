# Functional equation arising in behavioral sciences: solvability and collocation scheme in Hölder spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer strictly to the compiled body of `collocationHolder.tex` (lines 34–855, `arXiv:2502.15324`, publication date `2025-02-21`; *Applied Numerical Mathematics* 212 (2025), 268–282). Commented-out draft fragments are excluded.

### 1. Anchored Hölder Product Inequality (Section 2, Remark 1, line 139)

- **Source statement**: After proving closure under pointwise multiplication on `[a, b]` (Lemma 3), Remark 1 asserts:
  $$\|f \cdot g\|_\gamma \le \|f\|_\infty (\|g\|_\gamma - |g(0)|) + \|g\|_\infty (\|f\|_\gamma - |f(0)|).$$
- **Note**: Because the norm on $H^\gamma[a, b]$ is $\|h\|_\gamma = |h(a)| + [h]_\gamma$, the seminorm bound $[f \cdot g]_\gamma \le \|f\|_\infty [g]_\gamma + \|g\|_\infty [f]_\gamma$ leaves out the anchor value $|(f \cdot g)(a)| = |f(a) g(a)|$ (and evaluates the anchor at `0` rather than `a`).
- **Lean counterexample**: `Papers.arxiv_2502_15324.nota1_counterexample` (`Papers/arxiv_2502_15324/CollocationCounterexamples.lean`) exhibits `f = g = HolderInterval.const 1` in `HolderInterval γ 0 1`, for which the left-hand side equals `1` and the printed right-hand side equals `0`.
- **Formalized statement**: `Papers.arxiv_2502_15324.HolderInterval.norm_mul_le_anchored` (`Papers/arxiv_2502_15324/HolderInterval.lean`) proves `‖f * g‖ ≤ |f a * g a| + f.supNorm * (‖g‖ - |g a|) + g.supNorm * (‖f‖ - |f a|)` for `a ≤ b`.

### 2. Contraction Hypothesis in Theorem 1(iv) (Section 3, Theorem 1(iv), line 227)

- **Source statement**: Theorem 1(iv) states that if
  $$\|\varphi\|_\gamma \bigl(2\|\varphi_2\|_1^\gamma + (\|\varphi_1\|_1 - \varphi_1(0))^\gamma + \|\varphi_1\|_1^\gamma\bigr) < 1$$
  (printing $\|\varphi_1\|^\gamma$ with subscript `1` omitted), then $T$ has a unique fixed point in $D_\gamma^{0,1}[0, 1]$.
- **Note**: The inequality displayed in part (iv) repeats the unvanishing norm constant from part (ii) rather than the Lipschitz contraction constant $2 \|\varphi\|_\gamma \bigl(\|\varphi_2\|_1^\gamma + (\|\varphi_1\|_1 - \varphi_1(0))^\gamma\bigr)$ established in part (iii) (Theorem 1(iii), line 221). Under the hypotheses of Theorem 1, $\varphi(0) = 0, \varphi(1) = 1$ implies $\|\varphi\|_\gamma \ge 1$, and $\varphi_1 : [0, 1] \to [0, 1]$ with $\varphi_1(1) = 1$ implies $\|\varphi_1\|_1 \ge \varphi_1(0) + (1 - \varphi_1(0)) = 1$, so the printed part (ii) expression is always $\ge 1$ and the stated hypothesis `< 1` is unsatisfiable.
- **Lean counterexample**: `Papers.arxiv_2502_15324.one_le_teo1_iv_printed_const` and `Papers.arxiv_2502_15324.not_teo1_iv_printed_lt_one` (`Papers/arxiv_2502_15324/CollocationCounterexamples.lean`) prove `1 ≤ ‖φ‖ * (2 * ‖φ₂‖ ^ γ + (‖φ₁‖ - φ₁ 0) ^ γ + ‖φ₁‖ ^ γ)` and `¬ (... < 1)` for every admissible coefficient triple `(φ, φ₁, φ₂)`.
- **Amended theorems**: `Papers.arxiv_2502_15324.contractingWith_nonlocalBoundaryMap` and `Papers.arxiv_2502_15324.existsUnique_fixedPoint_boundarySet` (`Papers/arxiv_2502_15324/FunctionalEquation.lean`) establish Banach contraction, unique existence in `boundarySet γ 0 1 zero_le_one`, and Picard iterate convergence under the sharp part (iii) condition `2 * ‖φ‖ * (‖φ₂‖ ^ γ + (‖φ₁‖ - φ₁ 0) ^ γ) < 1`, inhabited concretely by `Papers.arxiv_2502_15324.inhabited_teo1_iv_witness`.

### 3. Collocation Boundary Condition and Uniform Convergence Rate (Section 4, Equation (49), line 450 & Theorem 2, lines 612–665)

- **Source statements**:
  - (a) Equation (49) (line 450) writes `f_h(0) = 0, f_h(1) = 1` as boundary conditions for approximating the homogeneous $H_0^\gamma[0, 1]$ equation (48) (`f(0) = f(1) = 0`). (Theorem 2 at line 614 also cites Equation (1) instead of Equation (48), and line 451 writes `f_h(t_{i-1}^+) = f_h(t_i^-)` for continuity across interior nodes.)
  - (b) Theorem 2 (lines 612–620) asserts that whenever $2 \|\varphi\|_\gamma (\|\varphi_2\|_1^\gamma + (\|\varphi_1\|_1 - \varphi_1(0))^\gamma) < (1 + 2^{1-\gamma})^{-1}$ for some $0 < \gamma < 1$, the collocation error satisfies $\|f - f_h\|_\infty \le C h^{k + \gamma}$ for $f \in H_0^{k,\gamma}[0, 1]$ ($k = 0, 1$), where $h = 1 / N$.
- **Discrepancies**:
  - (a) Any approximation with $f_h(1) = 1$ differs from any exact homogeneous solution $f \in H_0^\gamma[0, 1]$ by at least $1$ in supremum norm at $t = 1$.
  - (b) Even after correcting the boundary conditions to $f_h(0) = f_h(1) = 0$ (and Equation (48)), lines 675–681 estimate $|f(t_i) - f_h(t)| \le \|f - f_h\|_\gamma h^\gamma$ as if $f(t_i) = f_h(t_i)$ at grid nodes, whereas $f_h$ satisfies $f_h(t_i) = T f_h(t_i) + k(t_i)$ rather than interpolating $f$. Iterating $(I - P_h T)^{-1}$ near the endpoints `{0, 1}` over $\Theta(\log N)$ contracting delay scales accumulates an unbounded $\log N$ amplification relative to $N^{-(k + \gamma)}$ for both $k = 0$ and $k = 1$.
- **Lean counterexamples**:
  - (a) `Papers.arxiv_2502_15324.one_le_supNorm_sub_of_boundary_one` and `Papers.arxiv_2502_15324.not_tendsto_of_printed_collocation_bc` (`Papers/arxiv_2502_15324/CollocationCounterexamples.lean`) prove `1 ≤ (f.1 - f_h).supNorm` whenever `f ∈ vanishingSubspace γ 0 1 zero_le_one` and `f_h(1) = 1`.
  - (b) On the valid `γ = 1 / 2` equation with `φ(t) = t`, `φ₁(t) = 1`, `φ₂(t) = t / 26` (`ceContraction`, where `2 / √26 < (1 + √2)⁻¹`), `Papers.arxiv_2502_15324.not_exists_supNorm_sub_collocationApprox_le_k0`, `Papers.arxiv_2502_15324.thm_convergence_k0_counterexample`, `Papers.arxiv_2502_15324.not_exists_supNorm_sub_collocationApprox_le_k1`, and `Papers.arxiv_2502_15324.thm_convergence_k1_counterexample` (`Papers/arxiv_2502_15324/CollocationCounterexamples.lean`) prove that lacunary series `counterExFunK0 ∈ H_0^{1/2}[0, 1]` and `counterExFunK1 ∈ H_0^{1, 1/2}[0, 1]` admit no constant $C$ satisfying $\|f - f_{1/N}\|_\infty \le C N^{-(k + 1/2)}$ for all $N \ge 1$.
- **Amended theorems** (`Papers/arxiv_2502_15324/Collocation.lean`):
  - Homogeneous collocation existence and uniqueness: `IsCollocationApprox`, `isCollocationApprox_iff_eq_projOp`, and `existsUnique_collocationApprox`.
  - Unconditional Hölder-norm rates: `norm_sub_collocationApprox_le_k0` and `norm_sub_collocationApprox_le_k1`.
  - Repaired logarithmic uniform rates for all $f \in H_0^{k,\gamma}[0, 1]$ ($0 < \gamma < 1$): `supNorm_sub_collocationApprox_le_log_k0` ($O((1 + \log N) N^{-\gamma})$) and `supNorm_sub_collocationApprox_le_log_k1` ($O((1 + \log N) N^{-(1 + \gamma)})$).
  - Log-free uniform rates $O(N^{-(k + \gamma)})$ whenever $f \in H_0^{k,\beta}[0, 1]$ with $\beta > \gamma$: `supNorm_sub_collocationApprox_le_of_lt_exponent_k0` and `supNorm_sub_collocationApprox_le_of_lt_exponent_k1` (and for Section 5's cusp example directly in `supNorm_exactCusp_sub_sec5CollocationApprox_le`).

### 4. Parameter Threshold Exponent in Section 5 (Section 5, line 707)

- **Source statement**: For $\varphi(x) = x$, $\varphi_1(x) = 1 - \frac{\alpha}{2}(1 - x)$, and $\varphi_2(x) = \frac{\alpha}{2} x$, line 707 states $\alpha \in \bigl(0, (2^{2-\gamma}(1 + 2^{1-\gamma}))^{-\gamma}\bigr)$ as satisfying the hypothesis of Theorem 2.
- **Note**: Direct evaluation gives $2 \|\varphi\|_\gamma (\|\varphi_2\|_1^\gamma + (\|\varphi_1\|_1 - \varphi_1(0))^\gamma) = 2^{2-\gamma} \alpha^\gamma$ (`sec5_contraction_const_eq`). Solving $2^{2-\gamma} \alpha^\gamma < (1 + 2^{1-\gamma})^{-1}$ for $\alpha > 0$ requires exponent $-1 / \gamma$ rather than $-\gamma$.
- **Lean counterexample**: `Papers.arxiv_2502_15324.section5_printed_alpha_counterexample` (`Papers/arxiv_2502_15324/CollocationCounterexamples.lean`) and `Papers.arxiv_2502_15324.sec5_printed_exponent_not_contraction` (`Papers/arxiv_2502_15324/NumericalExample.lean`) exhibit $\gamma = 1 / 2$ and $\alpha = 1 / 4$, which lies inside the printed interval $\bigl(0, (2^{3/2}(1 + \sqrt{2}))^{-1/2}\bigr)$ while giving contraction quantity $\sqrt{2} > 1 > (1 + \sqrt{2})^{-1}$.
- **Amended theorems**: `Papers.arxiv_2502_15324.sec5_contraction_lt` and `Papers.arxiv_2502_15324.sec5_contraction_lt_iff` (`Papers/arxiv_2502_15324/NumericalExample.lean`) prove exact equivalence with $0 < \alpha < (2^{2-\gamma}(1 + 2^{1-\gamma}))^{-1/\gamma}$, under which `supNorm_exactCusp_sub_sec5CollocationApprox_le` establishes log-free $O(N^{-\gamma})$ convergence for `exactCusp`.

### Minor Typographical and Formalization Notes

- Section 2 (`H^{1,\gamma}[a, b]`, line 99) leaves the non-degeneracy hypothesis $a < b$ (needed for uniqueness of the within-interval derivative) and the explicit norm formula $|f(a)| + \|f'\|_\gamma$ implicit; `C1HolderInterval` makes both explicit.
- Lemma 5 (proof, lines 179–191) writes `=` instead of `\le` in displaying item (ii) and divides by $|\varphi(t) - \varphi(s)|^\gamma$ and $|\varphi(t)|^\gamma$ without splitting the zero-denominator cases; the lemma statements hold unconditionally via `compOp`, `norm_compOp_le`, and `abs_compOp_le_of_map_zero`.
- Theorem 1(ii) and 1(iv) (lines 218, 227) omit the subscript `1` in `\|\varphi_1\|^\gamma` (the proof at line 298 writes `\|\varphi_1\|_1^\gamma`).

## Source & Attribution

- **Title**: *Functional equation arising in behavioral sciences: solvability and collocation scheme in Hölder spaces*
- **Author(s)**: Josefa Caballero, Hanna Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani
- **Copyright**: Copyright © 2025 Josefa Caballero, Hanna Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15324 (`arXiv:2502.15324v1`); DOI: https://doi.org/10.1016/j.apnum.2025.02.010; Applied Numerical Mathematics 212 (2025), 268-282
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Umbrella module**: `Papers.arxiv_2502_15324` (`Papers/arxiv_2502_15324.lean`), namespace `Papers.arxiv_2502_15324`.

## Verification Scope

All formalized definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproven conjectures.

Every formalizable mathematical definition, lemma, proposition, theorem, corollary, and numerical example in the compiled source text (`collocationHolder.tex`, lines 34–855; commented-out blocks are ignored) is covered. For four literal statement discrepancies in the compiled text (detailed with exact citations in `## Formalization Notes`), the formalization provides both compiling counterexamples on the paper's genuine Hölder and collocation function spaces and sharp amended theorems:

1. **Section 2, Remark 1**: repaired with the missing anchor product `|f(a) * g(a)|` (`HolderInterval.norm_mul_le_anchored`) and refuted without it (`nota1_counterexample`).
2. **Section 3, Theorem 1(iv)**: repaired using the sharp part (iii) Lipschitz contraction constant `< 1` (`contractingWith_nonlocalBoundaryMap`, `existsUnique_fixedPoint_boundarySet`), with a universal proof that the literally printed part (ii) constant is always `≥ 1` (`one_le_teo1_iv_printed_const`).
3. **Section 4, Collocation System (Equation (49)) & Theorem 2**: repaired homogeneous boundary conditions (`f_h(0) = f_h(1) = 0`), unconditional unique solvability (`existsUnique_collocationApprox`), Hölder-norm convergence (`O(N ^ (-k))`), log-corrected uniform convergence (`O((1 + Real.log N) * N ^ (-(k + γ)))`), and log-free uniform convergence (`O(N ^ (-(k + γ)))`) under higher regularity `β > γ`; accompanied by lacunary counterexamples at both `k = 0` and `k = 1` (`thm_convergence_k0_counterexample`, `thm_convergence_k1_counterexample`) showing the logarithmic factor cannot be removed in general on `H_0^{k,γ}[0, 1]`.
4. **Section 5, parameter threshold (line 707)**: repaired upper bound exponent `-1 / γ` (`sec5_contraction_lt_iff`), with a concrete witness inside the printed `-γ` interval where contraction fails (`section5_printed_alpha_counterexample`, `sec5_printed_exponent_not_contraction`), plus a full proof of log-free `O(N ^ (-γ))` uniform convergence for Section 5's cusp benchmark (`supNorm_exactCusp_sub_sec5CollocationApprox_le`).

## Section-to-Module Mapping

| Source Section | Lean Module(s) | Main Declarations |
|:--- |:--- |:--- |
| Section 1 (Equation (2)) | `Papers.arxiv_2502_15324.FunctionalEquation` | `alphaZeroFactor`, `multipliable_alphaZeroFactor`, `alphaZeroSolution`, `alphaZeroSolution_zero`, `alphaZeroSolution_one`, `alphaZeroSolution_eq` |
| Section 2 (`H^\gamma`, `H_0^\gamma`, `H^{1,\gamma}`, Lemmas 1–5, Remark 1) | `Papers.arxiv_2502_15324.HolderInterval` | `HolderInterval`, `HolderInterval.equivHolderSpace`, `vanishingSubspace`, `boundarySet`, `C1HolderInterval`, `C1HolderInterval.vanishingSubspace`, `HolderInterval.supNorm_le_max_mul_norm`, `HolderInterval.ofExponentLe`, `HolderInterval.seminorm_mul_le`, `HolderInterval.norm_mul_le_anchored`, `idInterval`, `compOp`, `norm_compOp_le`, `abs_compOp_le_of_map_zero` |
| Section 3 (Equation (24), Theorem 1, Equation (44), Corollary 1, Equation (48), Corollary 2) | `Papers.arxiv_2502_15324.FunctionalEquation` | `nonlocalOp`, `nonlocalOpVanishing`, `nonlocalBoundaryMap`, `nonlocalOp_mem_boundarySet`, `norm_nonlocalOp_le_of_mem_boundarySet`, `dist_nonlocalOp_le_of_mem_boundarySet`, `contractingWith_nonlocalBoundaryMap`, `existsUnique_fixedPoint_boundarySet`, `paradiseFish_existsUnique_of_pow_sum_lt`, `paradiseFish_existsUnique_of_lt_inv_rpow`, `mem_boundarySet_fixedPoint_iff_vanishingSubspace`, `isUnit_one_sub_nonlocalOpVanishing`, `nonhomogeneousSolver`, `existsUnique_nonhomogeneous` |
| Section 4 (general piecewise linear interpolation estimates) | `PaperLib.NumericalAnalysis.Approximation.PolygonalHolder` | `IntervalSubdivision.norm_piecewiseLinear_sub_le_of_holderOnWith`, `IntervalSubdivision.norm_piecewiseLinear_sub_le_of_hasDerivWithinAt_holderOnWith`, `IntervalSubdivision.holderOnWith_piecewiseLinear_sub_of_holderOnWith`, `IntervalSubdivision.holderOnWith_piecewiseLinear_sub_of_hasDerivWithinAt_holderOnWith`, `IntervalSubdivision.uniformPiecewiseLinearCLM`, `IntervalSubdivision.norm_uniformPiecewiseLinearCLM_le` |
| Section 4 (Equation (50), Propositions 1–2, Lemma 6) | `Papers.arxiv_2502_15324.CollocationProjection` | `C1HolderInterval.toHolderInterval`, `projOp`, `projOpVanishing`, `norm_projOp_le`, `norm_projOpVanishing_le`, `supNorm_projOp_sub_le_k0`, `supNorm_projOp_sub_le_k1`, `norm_projOp_sub_le_k0`, `norm_projOp_sub_le_k1` |
| Section 4 (Equation (49), Theorem 2) | `Papers.arxiv_2502_15324.Collocation`, `Papers.arxiv_2502_15324.CollocationUniformRate` | `IsCollocationApprox`, `isCollocationApprox_iff_eq_projOp`, `collocationOp`, `collocationSolver`, `collocationApprox`, `existsUnique_collocationApprox`, `collocationErrorOp`, `norm_sub_collocationApprox_le_k0`, `norm_sub_collocationApprox_le_k1`, `supNorm_le_of_shell_bound`, `supNorm_sub_collocationApprox_le_log_k0`, `supNorm_sub_collocationApprox_le_log_k1`, `supNorm_sub_collocationApprox_le_of_lt_exponent_k0`, `supNorm_sub_collocationApprox_le_of_lt_exponent_k1` |
| Section 5 (Equation (90), Figure 1, Figure 2) | `Papers.arxiv_2502_15324.NumericalExample` | `exactCusp`, `norm_exactCusp_eq_one`, `sec5Phi`, `sec5Phi1`, `sec5Phi2`, `sec5_contraction_const_eq`, `sec5_contraction_lt_iff`, `sec5RHS`, `sec5CollocationApprox`, `supNorm_exactCusp_sub_sec5CollocationApprox_le`, `inhabited_sec5_example` |
| Counterexamples for compiled discrepancies | `Papers.arxiv_2502_15324.CounterexampleSeries`, `Papers.arxiv_2502_15324.CollocationCounterexamples` | `nota1_counterexample`, `one_le_teo1_iv_printed_const`, `one_le_supNorm_sub_of_boundary_one`, `thm_convergence_k0_counterexample`, `thm_convergence_k1_counterexample`, `section5_printed_alpha_counterexample` |
| Umbrella | `Papers.arxiv_2502_15324` | Re-exports all eight paper modules |

## Concrete Non-Vacuity Witnesses

Each main theorem bundle is explicitly inhabited on non-degenerate elements of the paper's actual Hölder spaces:
- `Papers.arxiv_2502_15324.inhabited_teo1_iv_witness` (`FunctionalEquation.lean`): `γ = 1 / 2`, `φ(t) = t`, `φ₁(t) = t / 25 + 24 / 25`, `φ₂(t) = t / 25` (contraction constant `4 / 5 < 1`).
- `Papers.arxiv_2502_15324.inhabited_collocation_witness` (`CollocationUniformRate.lean`): `γ = 1 / 2`, `φ(t) = t`, `φ₁(t) = t / 144 + 143 / 144`, `φ₂(t) = t / 144` (contraction constant `1 / 3 < (1 + √2)⁻¹`), tested on the `C^{1, 1/2}` bubble `bubbleC1Interval`.
- `Papers.arxiv_2502_15324.inhabited_sec5_example` (`NumericalExample.lean`): `γ = 1 / 2`, `α = 1 / 100` on `exactCusp`, verifying `1 / 100 < (2 ^ (3 / 2) * (1 + √2)) ^ (-2)` and log-free `O(N ^ (-1 / 2))` convergence.
