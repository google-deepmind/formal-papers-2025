# Ridge Kernel Averaging and Uniform Approximation (`arXiv:2508.17410v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following mathematical discrepancies and explicit formalization choices were identified in `random-nn.tex` (`arXiv:2508.17410v1`, James Tian, *Ridge Kernel Averaging and Uniform Approximation*) during formalization:

1. **Section 2, Corollary 4 (`random-nn.tex`, lines 321–325)**
   - **Source statement**: For a compact subset $X \subset \mathbb{R}^d$ and continuous positive-semidefinite kernel $K : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ with $|K(s, t)| \le 1$, the family $\{K_\rho : \rho \text{ finite}\}$ generates a uniformly dense subset of $\mathrm{PD}(X)$ if and only if $\mathcal{F} = C(X)$, where $\mathcal{F} = \overline{\{\psi_z : z \in Z\}}^{\|\cdot\|_\infty}$.
   - **Note**:
     1. Under the standing assumption $|K(s, t)| \le 1$, every ridge atom satisfies $\|\psi_z\|_\infty \le 1$. Since the closed unit ball of $C(X, \mathbb{R})$ is closed in the uniform norm, $\mathcal{F}$ is contained in $\{f \in C(X, \mathbb{R}) : \|f\|_\infty \le 1\}$ and therefore never equals $C(X, \mathbb{R})$ whenever $X \neq \emptyset$ (for instance, the constant function $2 \notin \mathcal{F}$). Thus the forward implication $\overline{\{K_\rho\}} = \mathrm{PD}(X) \implies \mathcal{F} = C(X)$ never holds when $X \neq \emptyset$.
     2. Moreover, the conic hull $\mathrm{Cone}(\mathcal{F})$ depends only on $\{f \otimes f : f \in \mathcal{F}\}$, which is invariant under positive scalar rescaling and sign flips. Consequently, $\overline{\{K_\rho\}} = \mathrm{PD}(X)$ can hold even when $\mathcal{F} \subsetneq C(X)$ (and even when $\mathcal{F} \subsetneq \overline{B}_{C(X, \mathbb{R})}(0, 1)$).
   - **Lean counterexample**: `Papers.arxiv_2508_17410.cor4_literal_counterexample` in `Papers/arxiv_2508_17410/RidgeKernels.lean` constructs $d = 1$, $X = \{0\} \subset \mathbb{R}^1$ (compact and nonempty), and $K(s, t) = 1$ (jointly continuous, positive semidefinite, and $|K(s, t)| \le 1$), and proves `closure (inducedKernelSet K X) = PDKernel X` alongside `atomClosure K X ≠ Set.univ`.
   - **Amended statements**:
     - Exact equivalence: `Papers.arxiv_2508_17410.closure_inducedKernelSet_eq_pdKernel_iff` proves $\overline{\{K_\rho\}} = \mathrm{PD}(X) \iff \overline{\mathrm{Cone}(\mathcal{F})} = \mathrm{PD}(X)$.
     - Sufficient unit-ball condition: `Papers.arxiv_2508_17410.closure_inducedKernelSet_eq_pdKernel_of_closedBall_subset` proves that $\overline{B}_{C(X, \mathbb{R})}(0, 1) \subseteq \mathcal{F} \implies \overline{\{K_\rho\}} = \mathrm{PD}(X)$.

2. **Section 2, Proposition 6(1) (`random-nn.tex`, lines 356–366)**
   - **Source statement**: For a compact subset $X \subset \mathbb{R}^d$ with nonempty interior, if every slice $s \mapsto K(s, t)$ is a polynomial of degree at most $m$, then $H_\rho$ lies in the space of multivariate polynomials on $\mathbb{R}^d$ of degree at most $m$ and the family $\{H_\rho\}$ cannot be universal.
   - **Note**: While the polynomial containment `integralFun_mem_polyFunSubmoduleOn` holds for every $d \ge 0$, the non-universality conclusion implicitly requires $d \ge 1$. When $d = 0$, $\mathbb{R}^0 = \{0\}$ is a singleton, so $X = \{0\}$ is compact with nonempty interior and $C(X, \mathbb{R}) \cong \mathbb{R}$ is one-dimensional; taking the constant positive-semidefinite kernel $K(s, t) = 1$ (degree $0 \le m$) and $\rho = \delta_0$ yields $H_\rho = C(X, \mathbb{R})$.
   - **Lean counterexample**: `Papers.arxiv_2508_17410.prop6_poly_d_zero_counterexample` in `Papers/arxiv_2508_17410/Universality.lean` constructs $d = 0$, $X = \mathbb{R}^0$, and $K(s, t) = 1$, proving all hypotheses of Proposition 6(1) hold while the uniform closure of $\{H_\rho\}$ equals all of $C(X, \mathbb{R})$.
   - **Sharp statement**: `Papers.arxiv_2508_17410.not_dense_integralClass_of_poly_slices` includes the explicit dimension hypothesis `hd : 1 ≤ d`.

3. **Section 2, Proposition 6(2) (`random-nn.tex`, lines 367–376)**
   - **Source statement**: If there exists $t_0 \in \mathbb{R}$ such that $s \mapsto K(s, t_0)$ is not a polynomial, then the linear span of the dictionary $G := \{x \mapsto K(\langle a, x \rangle + b, t_0) : (a, b) \in \mathbb{R}^d \times \mathbb{R}\}$ is dense in $C(X)$ under the uniform norm. Hence for *any* finite measure $\rho$ that assigns positive mass to the slice $\{t = t_0\}$, the corresponding kernel $K_\rho$ induces an RKHS that is universal on $X$.
   - **Note**: While $\mathrm{span}(G)$ is indeed uniformly dense in $C(X)$ (`dense_span_sliceAtomSet_of_not_poly`), assigning positive mass to the slice $\{t = t_0\}$ alone does not ensure that $\rho$ charges open neighborhoods of all parameters $(a, b, t_0)$ in $G$. In particular, a measure concentrated on a single point of $\{t = t_0\}$ assigns positive mass to $\{t = t_0\}$ while generating a one-dimensional RKHS.
   - **Lean counterexample**: `Papers.arxiv_2508_17410.prop6_literal_counterexample` in `Papers/arxiv_2508_17410/Universality.lean` constructs $d = 1$, $X = \overline{B}_{\mathbb{R}^1}(0, 1)$ (compact with nonempty interior), $K(s, t) = \cos(s - t)$ (jointly continuous, positive semidefinite, $|K(s, t)| \le 1$, and $s \mapsto K(s, 0)$ non-polynomial), $t_0 = 0$, and the Dirac probability measure $\rho = \delta_{(0, 0, 0)}$ (satisfying $\rho(\{t = 0\}) = 1 > 0$), and proves that the uniform closure of $H_\rho$ on $X$ is a proper subset of $C(X, \mathbb{R})$ (since $f(1) = f(-1)$ for every $f \in H_\rho$).
   - **Amended statements**:
     - Slice-support universality: `Papers.arxiv_2508_17410.dense_integralFun_of_slice_subset_support` (and its RKHS formulation `Papers.arxiv_2508_17410.dense_rkhs_of_slice_subset_support`) proves that if $\mathbb{R}^d \times \mathbb{R} \times \{t_0\} \subseteq \mathrm{supp}(\rho)$ (every open subset meeting $\mathbb{R}^d \times \mathbb{R} \times \{t_0\}$ has positive $\rho$-measure), then $H_\rho$ (and hence the RKHS of $K_\rho$) is uniformly dense in $C(X, \mathbb{R})$.
     - Existence of universal slice-supported measures: `Papers.arxiv_2508_17410.exists_probMeasure_slice_universal` explicitly constructs a Borel probability measure $\rho$ supported on $\{t = t_0\}$ whose induced integral class is uniformly dense in $C(X, \mathbb{R})$.

4. **Section 3, Corollary 12 and Equation (3.8) (`random-nn.tex`, lines 774–807)**
   - **Source statement**: If $X \subset \mathbb{R}^d$ is contained in a Euclidean ball of radius $D$, then with probability at least $1 - \delta$, $\sup_{x \in X} |F_N(x) - f(x)| = \tilde{\mathcal{O}}\!\left(C \sqrt{\frac{d \log N + \log 1/\delta}{N}}\right)$, derived in the proof via the heuristic net scale $\varepsilon^* \approx \frac{1}{L_k} \sqrt{\frac{d}{N \log N}}$.
   - **Note**: The formalization replaces the asymptotic $\tilde{\mathcal{O}}(\cdot)$ bound with explicit non-asymptotic bounds for any compact $X \subseteq \overline{B}_{\mathbb{R}^d}(x_0, D)$ ($D > 0$):
     - `coveringNumber_euclidean_closedBall_le` and `randomNetwork_uniform_prob_ge_of_subset_closedBall` leave the net scale $\varepsilon \in (0, D]$ free;
     - `randomNetwork_uniform_rate_of_subset_closedBall` specializes $\varepsilon = D / \sqrt{N}$ so that the bound holds without division-by-zero side conditions for all $d \ge 0$, $N \ge 1$, and $L_k \ge 0$;
     - `randomNetwork_uniform_rate_heuristic_of_subset_closedBall` specializes the truncated heuristic scale $\varepsilon^* = \min\big(D,\, \frac{1}{L_k} \sqrt{\frac{d}{N \ln N}}\big)$ for $d \ge 1$, $N \ge 2$, and $L_k > 0$, recovering the $L_k$- and $D$-independent discretization term $2 C \sqrt{d / (N \ln N)}$.

## Source & Attribution

- **Title**: *Ridge Kernel Averaging and Uniform Approximation*
- **Author(s)**: James Tian
- **Copyright**: Copyright © 2025 James Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17410 (`arXiv:2508.17410v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of Sections 2 and 3 of `random-nn.tex` (`arXiv:2508.17410v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s or custom axioms. Literal discrepancies in Section 2 (`Corollary 4`, the $d = 0$ edge case of `Proposition 6(1)`, and the second sentence of `Proposition 6(2)`) as well as the explicit non-asymptotic choices for `Corollary 12` are formalized and documented in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2508_17410/RidgeKernels.lean` — Section 2 (Part 1): parametric ridge atoms $\psi_z$, induced kernels $K_\rho$, integral function spaces $H_\rho$, isometric identification with the RKHS $H_{K_\rho}$ and minimum-norm representation, uniform conic-sum approximation, closure equality $\overline{\{K_\rho\}} = \overline{\mathrm{Cone}(\mathcal{F})}$, conic density in $\mathrm{PD}(X)$, and the repaired kernel-synthesis criterion.
- `Papers/arxiv_2508_17410/Universality.lean` — Section 2 (Part 2): slice-wise universality dichotomy, proving finite-dimensional multivariate polynomial containment and non-universality for $d \ge 1$ (with the $d = 0$ counterexample) when all slices $s \mapsto K(s, t)$ have degree $\le m$, and single-slice uniform density in $C(X, \mathbb{R})$ when some slice is non-polynomial, together with the counterexample and slice-support RKHS universality repair for positive-mass slices.
- `Papers/arxiv_2508_17410/RandomNetworks.lean` — Section 3 (Part 1): single hidden-layer random-kernel networks with possibly indefinite pathwise activations $k(\omega, \cdot, \cdot)$ having positive-semidefinite mean $K = \mathbb{E}[k]$, $L^2(\mu)$ mean-square error and Chebyshev tail bounds, and uniform density of bounded continuous coefficients in $H_\rho$.
- `Papers/arxiv_2508_17410/RandomUniformApproximation.lean` — Section 3 (Part 2): Hoeffding–Lipschitz uniform concentration on compact sets, volumetric covering bounds and explicit uniform rates on arbitrary Euclidean balls, and high-probability uniform approximation for general $f \in H_\rho$.

## Source-to-Lean Correspondence

| Paper Reference | Mathematical Content | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2 | Parameter space $Z$, ridge atom $\psi_z$, induced kernel $K_\rho$, integral class $H_\rho$ | `ParamSpace`, `ridgeAtom`, `inducedKernel`, `integralFun`, `integralClass` (`RidgeKernels.lean`) |
| Lemma 1 | Continuity and positive semidefiniteness of $K_\rho$; isometric identification $H_{K_\rho} \cong \overline{\mathrm{span}}\{\psi_z\} \subseteq L^2(\rho)$ and minimum-norm integral representation | `inducedKernel_continuous`, `inducedKernel_posSemidef`, `rkhsEquivAtomSpan`, `rkhs_apply_eq_integralFun`, `mem_integralClass_on_iff_exists_rkhs`, `rkhs_norm_eq_sInf`, `exists_minNorm_integralFun_eq` (`RidgeKernels.lean`) |
| Lemma 2 | Uniform approximation of $K_\rho$ on compact sets by finite conic sums of ridge atoms | `exists_conicSum_ridgeAtom_sub_lt` (`RidgeKernels.lean`) |
| Proposition 3 | Uniform closure equality $\overline{\{K_\rho : \rho \text{ finite}\}} = \overline{\mathrm{Cone}(\mathcal{F})}$ | `atomSet`, `atomClosure`, `tensorSelf`, `conicHull`, `inducedKernelSet`, `closure_inducedKernelSet_eq_closure_conicHull` (`RidgeKernels.lean`) |
| Corollary 4 (repaired) | Conic density in $\mathrm{PD}(X)$, sharp kernel-synthesis criterion, unit-ball sufficient condition, and literal counterexample | `PDKernel`, `isClosed_pdKernel`, `conicHull_subset_pdKernel`, `closure_conicHull_univ_eq_pdKernel`, `closure_inducedKernelSet_eq_pdKernel_iff`, `closure_inducedKernelSet_eq_pdKernel_of_closedBall_subset`, `atomClosure_ne_univ_of_abs_le_one`, `cor4_literal_counterexample` (`RidgeKernels.lean`) |
| Proposition 6(1) | Polynomial-slice multivariate expansion, membership in degree-$\le m$ polynomial subspace, non-universality for $d \ge 1$ on sets with nonempty interior, and $d = 0$ counterexample | `ridgePoly`, `polyFunSubmoduleOn`, `ridgeAtom_mem_polyFunSubmoduleOn`, `integralFun_mem_polyFunSubmoduleOn`, `not_dense_integralClass_of_poly_slices`, `prop6_poly_d_zero_counterexample` (`Universality.lean`) |
| Proposition 6(2) (repaired) | Single-slice dictionary uniform density in $C(X, \mathbb{R})$, slice-support RKHS universality, existence of universal slice-supported probability measures, and literal counterexample | `sliceAtomSet`, `dense_span_sliceAtomSet_of_not_poly`, `prop6_literal_counterexample`, `dense_integralFun_of_slice_subset_support`, `dense_rkhs_of_slice_subset_support`, `exists_probMeasure_slice_universal` (`Universality.lean`) |
| Section 3 | Mean kernel $K(s, t) = \mathbb{E}[k(\omega, s, t)]$, finite random-kernel network $F_N$, joint i.i.d. measure $\rho^{\otimes N} \otimes P^{\otimes N}$ | `meanKernel`, `abs_meanKernel_le_one`, `continuous_meanKernel`, `randomNetwork`, `jointSampleMeasure` (`RandomNetworks.lean`) |
| Theorem 9 | $L^2(\mu)$ mean-square error $\mathbb{E}\|F_N - f\|_{L^2(\mu)}^2 \le C^2 / N$ and Chebyshev tail bounds | `randomNetwork_mse_le`, `randomNetwork_prob_l2_sq_gt_le`, `randomNetwork_prob_l2_gt_le` (`RandomNetworks.lean`) |
| Lemma 10 | Uniform density of bounded continuous coefficients in $H_\rho$ | `exists_continuous_approx_integralFun` (`RandomNetworks.lean`) |
| Theorem 11 | High-probability uniform approximation bound on compact sets via Hoeffding's inequality and $\varepsilon$-nets | `paramProductBall`, `randomNetwork_uniform_prob_ge` (`RandomUniformApproximation.lean`) |
| Corollary 12, Equation (3.8) | Volumetric covering bound on arbitrary Euclidean balls and explicit non-asymptotic uniform rates | `coveringNumber_euclidean_closedBall_le`, `randomNetwork_uniform_prob_ge_of_subset_closedBall`, `randomNetwork_uniform_rate_of_subset_closedBall`, `randomNetwork_uniform_rate_heuristic_of_subset_closedBall` (`RandomUniformApproximation.lean`) |
| Corollary 13 | High-probability uniform approximation on compact sets for general $f \in H_\rho$ | `randomNetwork_uniform_approx_mem_integralClass`, `randomNetwork_uniform_approx_mem_integralClass_le` (`RandomUniformApproximation.lean`) |
