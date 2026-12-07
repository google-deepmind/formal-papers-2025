# Neumann Eigenmaps for Landmark Embedding

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Neumann eigenmaps for landmark embedding** by Shashank Sule and Wojciech Czaja (`arXiv:2502.06689v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and formula discrepancies noted while formalizing *Neumann eigenmaps for landmark embedding* by Shashank Sule and Wojciech Czaja (`arXiv:2502.06689v1`), along with machine-checked counterexamples on connected, loopless, symmetric, positive-weight finite graphs and the corresponding amended statements proved in Lean.

---

### 1. Definition 3.3 and Theorem 3.3: Squared Probability Differences, Right vs. Left Eigenvectors, and Truncation Dimension

- **Source location (`arXiv:2502.06689v1`)**: Section 3, Definition 3.3 (`main.tex`, lines 241–244), Theorem 3.3 (`main.tex`, lines 246–252, equation (3.4)), and Appendix D (`main.tex`, lines 383–395).
- **Statement in source**:
  Section 3 factors the row-stochastic reflecting transition matrix as $R = T_S^{-1/2}(I - \mathcal{N})T_S^{1/2} = V \Sigma Y^\top$ with $V = T_S^{-1/2} U$ and $Y = T_S^{1/2} U$ (`main.tex`, lines 235–236). Definition 3.3 defines the $d$-dimensional Neumann map at $x_i \in S$ using the columns of $Y$:
  $$g_t^d(x_i) = \begin{bmatrix} \sigma_2^t y_2^\top(x_i) \\ \vdots \\ \sigma_{d+1}^t y_{d+1}^\top(x_i) \end{bmatrix},$$
  and Theorem 3.3 states, for $p_{ji}^t := P(X(t) = i \mid X(0) = j)$,
  $$\sum_{j=1}^{|S|} (p_{ji}^t - p_{jk}^t) d(x_j)^{-1} = \|g_t^{|S|}(x_i) - g_t^{|S|}(x_k)\|^2.$$
- **Note**:
  Three coupled notation conventions interact in equation (3.4) and Definition 3.3:
  1. **Omitted square exponent**: Equation (3.4) (`main.tex`, line 249) omits the exponent $2$ on $(p_{ji}^t - p_{jk}^t)$ that appears in the proof in Appendix D (`main.tex`, line 386: $\sum_{j=1}^n (P(X(t) = j \mid X(0) = i) - P(X(t) = j \mid X(0) = k))^2 \frac{1}{d_j}$). Without the square, swapping $x_i$ and $x_k$ negates the left-hand side whenever it is nonzero, so it can be strictly negative and cannot equal a squared Euclidean norm.
  2. **Right vs. left eigenvectors ($V = T_S^{-1/2} U$ vs. $Y = T_S^{1/2} U$)**: In the Coifman–Lafon diffusion-map identity derived in Appendix D (`main.tex`, lines 385–395), the forward $t$-step distribution starting at $x_i$ is the $i$-th row $(R^t)_{i, j} = P(X(t) = x_j \mid X(0) = x_i) = \sum_{r=1}^{|S|} \sigma_r^t v_r(x_i) y_r(x_j)$. Weighting squared forward row differences $((R^t)_{i, j} - (R^t)_{k, j})^2$ by $d(x_j)^{-1}$ contracts the left eigenvectors via $Y^\top T_S^{-1} Y = U^\top U = I$, leaving the squared Euclidean distance of the **right-eigenvector** embedding $\psi_t^{|S|-1}(x_i) = (\sigma_2^t v_2(x_i), \dots, \sigma_{|S|}^t v_{|S|}(x_i))$ built from $V = T_S^{-1/2} U$ (whose leading stationary mode $v_1(x) = \mathrm{vol}(S)^{-1/2}$ is constant and cancels identically). By contrast, when vertex degrees on $S$ are non-constant, the left-eigenvector coordinates $Y = T_S^{1/2} U$ from Definition 3.3 satisfy $V^\top T_S V = I$ rather than $V^\top T_S^{-1} V = I$ and have a non-constant leading stationary mode $y_1(x) = d(x) / \sqrt{\mathrm{vol}(S)}$.
  3. **Truncation dimension $|S| - 1$ vs. $|S|$**: Because Definition 3.3 (`main.tex`, line 243) indexes $d$ nontrivial modes from $2$ to $d + 1$ out of $|S|$ total eigenpairs, omitting the trivial stationary mode leaves $d = |S| - 1$ nontrivial coordinates rather than $|S|$.
- **Counterexample in Lean**:
  On the connected, symmetric, loopless, positive-weight $3$-vertex complete graph `triangleLandmarkWeight` on `Fin 3` ($W(0, 1) = 1$, $W(0, 2) = 1$, $W(1, 2) = 2$) with landmark set `triangleLandmarkSet = {0, 1}` ($d(0) = 2$, $d(1) = 3$, $\delta S = \{2\}$ with $d(2) = \partial d(2) = 3$) at $t = 1$:
  - `Papers.arxiv_2502_06689.counterexample_unsquared_diffusion_distance` (`Papers/arxiv_2502_06689/Benchmarks.lean`) proves that the un-squared column sum equals $-8/27 < 0$ and the un-squared forward row sum equals $-7/108 < 0$, giving a counterexample to equality with $\|g_1^d(0) - g_1^d(1)\|^2$ and $\|\psi_1^d(0) - \psi_1^d(1)\|^2$ for every $d \in \mathbb{N}$.
  - `Papers.arxiv_2502_06689.counterexample_leftMap_ne_diffusion_distances` (`Papers/arxiv_2502_06689/Benchmarks.lean`) proves that even with squared differences, $\|g_1^d(0) - g_1^d(1)\|^2 = 98/135$ (`neumannLeftMap` for $d = 1$ and $d = 2$), which differs from the forward inverse-degree diffusion distance $245/1944$, the inverse-degree column sum $55/243$, and the degree-weighted column sum $25/27$.
- **Amended statements in Lean**:
  - `Papers.arxiv_2502_06689.neumann_diffusion_distance_condProb`, `Papers.arxiv_2502_06689.neumann_diffusion_distance_walkLaw`, and `Papers.arxiv_2502_06689.neumann_diffusion_distance_matrix` (`Papers/arxiv_2502_06689/NeumannEigenmaps.lean`) prove the exact Coifman–Lafon forward diffusion distance identity
    $$\sum_{x_j \in S} \big(P(X(t) = x_j \mid X(0) = x_i) - P(X(t) = x_j \mid X(0) = x_k)\big)^2 d(x_j)^{-1} = \|\psi_t^{|S|-1}(x_i) - \psi_t^{|S|-1}(x_k)\|^2$$
    for the right-eigenvector Neumann map `neumannMap` at dimension $|S| - 1$ (and zero-padded dimension $|S|$ via `norm_neumannMap_card_sub_eq`).
  - `Papers.arxiv_2502_06689.neumann_column_distance_fullLeftMap` and `Papers.arxiv_2502_06689.norm_sq_neumannLeftMap_sub_eq_of_const_deg` (`Papers/arxiv_2502_06689/NeumannEigenmaps.lean`) prove the dual degree-weighted column identity for the full $|S|$-coordinate left-eigenvector map `neumannFullLeftMap` and the $c^2$-proportionality between `neumannLeftMap` and `neumannMap` when ambient degrees on $S$ equal a constant $c > 0$.

---

### 2. Remark 3.2: Eigenvector Rescaling and Boundary Degree vs. Ambient Degree in Extension Formula (3.5)

- **Source location (`arXiv:2502.06689v1`)**: Section 3, Remark 3.2 (`main.tex`, lines 261–266, equation (3.5)).
- **Statement in source**:
  Remark 3.2 states that if $\mathcal{N} g = \lambda g$, then defining $f = T^{1/2} g$ gives $L_S^N g = \lambda T_S g$, and setting the discrete normal derivative on $x \in \delta S$ to zero via $f(x) = d(x)^{-1} \sum_{y \in V_S} w(x, y) f(y)$ yields after rescaling:
  $$g(x) = \sum_{y \in V_S} \frac{w(x, y)}{\sqrt{d(x) d(y)}} g(y).$$
- **Note**:
  1. **Inverse square-root rescaling**: Since $\mathcal{N} = T_S^{-1/2} L_S^N T_S^{-1/2}$, converting $\mathcal{N} g = \lambda g$ into the generalized Neumann eigenproblem $L_S^N f = \lambda T_S f$ requires $f = T_S^{-1/2} g$ rather than $f = T_S^{1/2} g$ (or $g$ itself).
  2. **Boundary degree $\partial d(x)$ vs. ambient degree $d(x)$**: As derived in Appendix B (`main.tex`, lines 354–357, equation (5.4)), the vanishing discrete normal derivative condition $\sum_{\{x, y\} \in \partial S} w(x, y)(f(x) - f(y)) = 0$ at $x \in \delta S$ solves to $f(x) = \partial d(x)^{-1} \sum_{y \in V_S} w(x, y) f(y)$ where $\partial d(x) = T_S^\delta[x, x] = \sum_{y \in V_S} w(x, y)$. When $x \in \delta S$ also has edges to vertices outside $V_S$, $\partial d(x) < d(x)$, so rescaling $g(x) = \sqrt{d(x)} f(x)$ with $f = T_S^{-1/2} g$ introduces the scalar factor $\frac{d(x)}{\partial d(x)}$ in front of equation (3.5).
- **Counterexample in Lean**:
  - `Papers.arxiv_2502_06689.counterexample_sqrtDeg_rescaling_eigenproblem` (`Papers/arxiv_2502_06689/Benchmarks.lean`) shows on `triangleLandmarkWeight` ($S = \{0, 1\}$, $\lambda_1^N = 25/18$) that for the unit $\mathcal{N}$-eigenvector $g$, neither $T_S^{1/2} g$ nor $g$ solves $L_S^N u = \lambda_1^N T_S u$, whereas $u = T_S^{-1/2} g$ does.
  - On the connected unit-weight complete graph $K_4$ (`completeFourWeight` on `Fin 4`) with $S = \{0, 1\}$ and $\delta S = \{2, 3\}$ ($d(2) = 3$, $\partial d(2) = 2$), `Papers.arxiv_2502_06689.counterexample_ambient_degree_extension_not_neumann` and `Papers.arxiv_2502_06689.counterexample_unscaled_nystrom_ne_rescaledNeumannExtend` (`Papers/arxiv_2502_06689/Benchmarks.lean`) prove that dividing by $d(2) = 3$ instead of $\partial d(2) = 2$ violates the discrete Neumann boundary condition and differs from the rescaled Neumann extension by the factor $d(2) / \partial d(2) = 3/2$.
- **Amended statements in Lean**:
  - `Papers.arxiv_2502_06689.neumannLapMatrix_mulVec_invSqrt_of_normNeumannLapMatrix`, `Papers.arxiv_2502_06689.rescaledNeumannExtend_boundary_apply`, and `Papers.arxiv_2502_06689.rescaledNeumannExtend_boundary_apply_of_eq` (`Papers/arxiv_2502_06689/SubgraphWalkBasis.lean`) prove that $u = T_S^{-1/2} g$ solves $L_S^N u = \lambda T_S u$ and that `rescaledNeumannExtend` satisfies
    $$g(x) = \frac{d(x)}{\partial d(x)} \sum_{y \in V_S} \frac{w(x, y)}{\sqrt{d(x) d(y)}} g(y) \quad (x \in \delta S),$$
    reducing identically to equation (3.5) whenever $\partial d(x) = d(x)$ (i.e., when $x \in \delta S$ has no edges to $V_G \setminus V_S$).

## Source & Attribution

- **Title**: *Neumann eigenmaps for landmark embedding*
- **Author(s)**: Shashank Sule, Wojciech Czaja
- **Copyright**: Copyright © 2025 Shashank Sule, Wojciech Czaja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06689 (`arXiv:2502.06689v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, propositions, theorems, remarks, and appendix proofs in Sections 2 and 3 (together with the Appendix) of `arXiv:2502.06689v1` under standard Lean axioms, with all paper-specific declarations placed in `namespace Papers.arxiv_2502_06689`:

- **Section 2 (`main.tex`, Neumann spectra of subgraphs & Appendix A)**: finite symmetric nonnegative weighted graphs, vertex degrees, combinatorial graph Laplacians, induced subgraphs $S$, boundary edges $\partial S$ and active boundary vertices $\delta S$, extended sets $V^* = S \cup \delta S$ and $S^* = \partial S \cup E_S$, the variational Neumann Rayleigh quotient and sequential Courant–Fischer eigenvalues $\lambda_k^N$ (Definition 2.6), and Chung's variational theorem proving that Neumann eigenfunctions satisfy the ambient Laplacian eigenvalue equation on $S$ and vanishing discrete normal derivative on $\delta S$ (Theorem 2.1).
- **Section 3 (`main.tex`, Neumann Maps & Appendices B–D)**: the active boundary operator $B_S$ and invertible boundary degree matrix $T_S^\delta$, the Schur-complement Neumann Laplacian $L_S^N = L_S^D - B_S^\top (T_S^\delta)^{-1} B_S$, equivalence between the boundary-constrained $V^*$ eigenproblem and the generalized eigenproblem $\lambda T_S u = L_S^N u$ (Proposition 3.1), the normalized Neumann Laplacian $\mathcal{N} = T_S^{-1/2} L_S^N T_S^{-1/2}$, the reflecting random walk transition matrix $R = T_S^{-1/2}(I - \mathcal{N})T_S^{1/2}$ and its row-stochasticity and reflection decomposition (Proposition 3.2), the rescaled Nyström-type Neumann extension (Remark 3.2), biorthogonal spectral factorization $R^t = V \Sigma^t Y^\top$, the discrete-time homogeneous Markov chain generated by $R$, and isometric recovery of the inverse-degree-weighted forward diffusion distance by the right-eigenvector Neumann map $\psi_t^{|S|-1}$ alongside the dual degree-weighted column identity for left eigenvectors (Definition 3.3 and Theorem 3.3).

Section 1 (background motivation) and Section 4 (empirical numerical benchmarks on UCI handwritten digits and OpenMM butane molecular dynamics simulations) contain no formal mathematical statements and are outside the formalization scope. Statement discrepancies identified during formalization—together with machine-checked counterexamples on connected loopless positive-weight graphs and amended theorems—are documented in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2502_06689.lean`: paper umbrella module re-exporting all submodules.
- `Papers/arxiv_2502_06689/SubgraphLaplacian.lean`: Section 2 weighted-graph and subgraph-boundary definitions, Section 3 Schur-complement Neumann Laplacian $L_S^N$, completion-of-squares energy identity, positive semidefiniteness of $L_S^N$, discrete Neumann boundary condition, harmonic boundary extension, and Proposition 3.1 (`lapMatrix_extendedVertices_eq_iff_neumannLapMatrix`).
- `Papers/arxiv_2502_06689/SubgraphWalkBasis.lean`: normalized Neumann Laplacian $\mathcal{N}$, reflecting random walk transition matrix $R$, Proposition 3.2 (`neumannWalkMatrix_mem_rowStochastic`, `neumannWalkMatrix_eq_add_reflection`), Remark 3.2 boundary extension (`rescaledNeumannExtend`, `rescaledNeumannExtend_boundary_apply`), and the coherent orthonormal eigenbasis (`neumannBasis`, `neumannSigma`) of $I - \mathcal{N}$.
- `Papers/arxiv_2502_06689/NeumannSpectrum.lean`: Definition 2.6 (`neumannRayleighQuotient`, `neumannEigenvalue₁`, `neumannEigenfunction₁`, sequential Courant–Fischer `neumannEigenvalue`) and Theorem 2.1 (`neumann_eigenfunction_main_of_isLeast`, `neumann_eigenfunction₁_main`, `neumann_eigenfunction_main`).
- `Papers/arxiv_2502_06689/NeumannEigenmaps.lean`: biorthogonal spectral factorization $R^t = V \Sigma^t Y^\top$, Definition 3.3 (`neumannMap`, `neumannLeftMap`, `neumannFullLeftMap`), finite-state Markov transition kernel `neumannWalkKernel` and path-space Markov chain `neumannWalkLaw`, conditional transition probability formula `cond_neumannWalk_eq_pow`, and Theorem 3.3 (`neumann_diffusion_distance_condProb`, `neumann_diffusion_distance_walkLaw`, `neumann_diffusion_distance_matrix`, `neumann_column_distance_fullLeftMap`).
- `Papers/arxiv_2502_06689/Benchmarks.lean`: explicit connected positive-weight $K_3$ and $K_4$ landmark benchmarks, joint intended-domain non-vacuity witness (`exists_joint_neumann_eigenmap_witness`), and counterexamples supporting `## Formalization Notes`.
