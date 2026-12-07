# Solving the Fokker–Planck Equation of Discretized Dean–Kawasaki Models with Functional Hierarchical Tensor (`arXiv:2503.22816`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Xun Tang and Lexing Ying, *Solving the Fokker–Planck Equation of Discretized Dean–Kawasaki Models with Functional Hierarchical Tensor* (`arXiv:2503.22816`, SIAM Journal on Scientific Computing, DOI `10.1137/25m1746318`; staged local source unversioned in `NOTICE`, reading `main.tex` and `supplemental_material.tex`).

## Formalization Notes

Reference: Xun Tang and Lexing Ying, *Solving the Fokker–Planck Equation of Discretized Dean–Kawasaki Models with Functional Hierarchical Tensor* (`arXiv:2503.22816`, SIAM Journal on Scientific Computing, DOI `10.1137/25m1746318`; staged local source unversioned in `NOTICE`, reading `main.tex` and `supplemental_material.tex`).

### 1. Time-Step Divisibility Discrepancy in Table 1 (`T / \delta t \notin \mathbb{Z}` for 2D Potential Setting)

1. **Source location**: `main.tex` (`arXiv:2503.22816`), Section 2.1 (`\label{sec: 1D discretization}`, line 191: *"We take $\delta t$ to be a fixed time step, and we assume that $\delta t$ is an integer fraction of $T$ with $K = T/\delta t$"*), Section 2.2 (`\label{sec: 2D discretization}`, line 320: *"Subsequently, one can perform similar time discretizations as in Section 2.1"*), and Section 4.1 Table 1 (`\label{tab:parameters}`, lines 664 and 674: terminal time $T = 1$, time step $d t = 0.0003$ in the 2D setting with potential).
2. **Explanation**: While the 1D zero-potential ($1 / 0.005 = 200$), 1D potential ($1 / 0.0002 = 5000$), and 2D zero-potential ($1 / 0.001 = 1000$) parameter rows satisfy $T / \delta t \in \mathbb{Z}$, the 2D potential configuration lists $T = 1$ and $\delta t = 0.0003$. Their quotient is $T / \delta t = 10000 / 3 \notin \mathbb{Z}$, so no integer $K \in \mathbb{Z}$ satisfies $K = T / \delta t$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2503_22816.not_exists_int_exp2D_steps_pot` in `Papers/arxiv_2503_22816/ObservablesAndExperiments.lean`:
     $$\neg \exists K : \mathbb{Z},\ (K : \mathbb{R}) = 1 / (3 / 10000).$$
4. **Formalized statement**:
   - In `Papers/arxiv_2503_22816/DeanKawasaki1D.lean` (`eulerMaruyamaTraj1D`) and `Papers/arxiv_2503_22816/DeanKawasaki2D.lean` (`eulerMaruyamaStep2D`, `eulerMaruyamaTraj2D`), discrete time-stepping is parameterized directly by a step index $k \in \mathbb{N}$ and step size $\delta t \ge 0$ without assuming $T / \delta t \in \mathbb{Z}$.

### 2. Formalization Notes on Notational Conventions

The following formalization conventions in `main.tex` are recorded transparently (none are claimed as differences from the source text):

1. **Roe characteristic speed on equal-density interfaces (`main.tex` lines 169, 228, 301, 308)**:
   - The Roe speed $A_{V, j + 1/2} = (F_{V, j+1} - F_{V, j}) / (\Pi_{j+1} - \Pi_j)$ (and its 2D directional counterparts) has zero denominator whenever adjacent cell densities agree ($\Pi_{j+1} = \Pi_j$). Every algebraic, vanishing, sign, and upwind-selection theorem (`roeSpeed1D_mul_sub`, `roeSpeed1D_eq_zero_iff_of_ne`, `roeSpeed1D_lt_zero_iff`, `potentialInterfaceFlux1D_eq_left_of_neg`, `potentialInterfaceFlux1D_eq_right_of_nonneg`, and their 2D directional counterparts) explicitly guards $\Pi_{j+1} \neq \Pi_j$ (automatically implied by strict negativity of the jump product in the left-upwind case), avoiding reliance on division-by-zero totalization while preserving exact discrete flux telescoping for all profiles.
2. **Modified arithmetic mean scaling (`main.tex` lines 179, 236, 317–318)**:
   - Section 2.1 writes $H(h \Pi_j(t)) H(h \Pi_{j+1}(t))$ in the semi-discrete SDE (line 179) and $H(h N \Pi_j^k) H(h N \Pi_{j+1}^k)$ in the Euler–Maruyama scheme (line 236), while Section 2.2 (lines 317–318) omits an explicit 2D formula for $\tilde{\Pi}_{l, (i+1/2, j+1/2)}$. `modArithMean1D`, `modArithMean2DX`, and `modArithMean2DY` parameterize the scale factor by an arbitrary $\alpha \in \mathbb{R}$, specializing simultaneously to $\alpha = h$, $\alpha = h N$, and $\alpha = h^2 N$.
3. **2D flux subscript notation (`main.tex` lines 287, 315)**:
   - Line 287 writes $F_{V, l, (i+1/2, j+1/2)}$ when introducing the horizontal and vertical face fluxes defined on lines 296–309 as $F_{V, 1, (i+1/2, j)}$ and $F_{V, 2, (i, j+1/2)}$; similarly line 315 writes $F_{s, l, (i+1/2, j)}$ for the two directional stochastic fluxes. Both directional fluxes are formalized with their face indices in `Papers/arxiv_2503_22816/DeanKawasaki2D.lean`.
4. **FHT-W internal vertex index set at $L = 1$ and Figure 1 level $l = -1$ (`main.tex` line 516 and `\label{fig:wavelet_FHT_L_3}`)**:
   - Line 516 writes the internal node set as $\{w_{k, l}\}_{l \in [L-2] \cup \{0\}, k \in [2^l]}$, which presupposes $L \ge 2$. Indexing internal nodes by `Fourier.HaarDetailIdx (L - 1)` coincides identically with $\{0, \ldots, L - 2\} \times [2^l]$ for all $L \ge 2$ and yields the empty internal vertex set at $L = 1$, making `Papers.arxiv_2503_22816.fhtwTreeGraph L` a tree if and only if $1 \le L$ (`isTree_fhtwTreeGraph_iff`).
   - Figure 1 depicts the unprojected $d = 2^L$ tree including the coarsest scaling node $v_{1, -1}$, whereas Section 3.2 projects out the vanishing barycenter mode $y_0 = 0$ on the zero-sum hyperplane $\sum_j s_j = 0$ to obtain $|V_{\mathrm{ext}}| = 2^L - 1$ external nodes over $l \in \{0, \ldots, L - 1\}$, matching `Fourier.HaarDetailIdx L → ℝ`.

## Source & Attribution

- **Title**: *Solving the Fokker–Planck Equation of Discretized Dean–Kawasaki Models with Functional Hierarchical Tensor*
- **Author(s)**: Xun Tang, Lexing Ying
- **Copyright**: Copyright © 2026 Xun Tang, Lexing Ying (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.22816 (`arXiv:2503.22816v2`, local staged source unversioned in `NOTICE`); DOI: https://doi.org/10.1137/25m1746318; SIAM Journal on Scientific Computing (Rank #65)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, coordinate diffeomorphisms/homeomorphisms, finite-volume discretizations, tree-tensor-network interpolation equations, exact-recovery theorems, observable properties, and domain-guarded error-metric bounds in Sections 1–4 and the supplementary material are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Continuous-time SPDE / Fokker–Planck PDE well-posedness and empirical Monte Carlo numerical simulations reported in Section 4 are not formalized; instead, the discrete finite-volume operators, semi-implicit Euler–Maruyama step properties, observable definitions, and accuracy-metric inequalities are proved directly. One statement discrepancy in Table 1 is documented with a compiling counterexample in `## Formalization Notes`.

## Architecture & Module Map

### Reusable Mathematical Infrastructure (`PaperLib/`)

1. **`PaperLib.Analysis.Convex.CenteredLogRatio`**:
   - Open simplex `Convexity.openSimplex`, truncated simplex `Convexity.truncatedSimplex`, zero-sum hyperplane `Convexity.zeroSumHyperplane` (`TauCeti.singleParityCheckCode ℝ ι`), centered log-ratio homeomorphism `Convexity.centeredLogRatioHomeomorph` and $C^n$ diffeomorphism `Convexity.centeredLogRatioDiffeomorph` with softmax inverse and explicit Fréchet differentials (`Convexity.hasFDerivAt_centeredLogRatio`, `Convexity.hasFDerivAt_softmax`), uniform logarithmic $\ell^\infty$ bound, and boundary blowup (`Convexity.tendsto_centeredLogRatio_atBot`).
2. **`PaperLib.Analysis.Fourier.DiscreteHaar`**:
   - Orthogonal 1D and 2D multi-level discrete Haar wavelet transforms (`Fourier.haarDWT1D`, `Fourier.haarIDWT1D`, `Fourier.haarDWT2D`, `Fourier.haarIDWT2D`), dyadic detail index equivalence (`Fourier.haarDetailIdx2DEquiv1D`), zero-sum hyperplane coarse-mode annihilation, and exact Parseval energy conservation (`Fourier.parseval_haarDWT1D`, `Fourier.parseval_haarDWT2D`).
3. **`PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Basic`** and **`PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Recovery`**:
   - General tree-based tensor networks (`TreeTensorNetwork.TreeTensor`), functional evaluations (`TreeTensor.evalFun`), product-measure $L^2$ orthonormal contraction (`TreeTensor.integral_evalFun_mul_evalFun`), edge-cut and star core-determining equations, point-evaluation sketch tensors (`TreeTensorNetwork.pointSketchTensor`, `TreeTensorNetwork.nodeSketchMatrix`), Moore–Penrose pseudoinverse least-squares recovery (`TreeTensor.sketchedExtRHS_eq_pinv_mulVec`, `TreeTensor.isLeastSquaresSol_sketchedExtRHS_iff`), gauge invariance (`TreeTensor.eval_gaugeTransform`), and exact recovery (`TreeTensor.existsUnique_exactRecovery_of_sketchedEdgeMatrix`).

### Paper Formalization (`Papers/arxiv_2503_22816/`)

All paper-specific declarations live inside `namespace Papers.arxiv_2503_22816`:

- **`Papers/arxiv_2503_22816.lean`**: Top-level module re-exporting all five paper modules.
- **`Papers/arxiv_2503_22816/DeanKawasaki1D.lean`** (Sections 1, 2.1, 4.2): 1D periodic finite-volume Dean–Kawasaki discretization, Roe fluxes, smoothed Heaviside modified arithmetic mean, Gaussian noise clamping, Fokker–Planck diffusion tensor, semi-implicit Euler–Maruyama scheme with discrete maximum principle and simplex preservation, and 1D potentials.
- **`Papers/arxiv_2503_22816/DeanKawasaki2D.lean`** (Sections 2.2, 4.3): 2D periodic 5-point finite-volume Dean–Kawasaki discretization, directional Roe and stochastic fluxes, 2D Fokker–Planck diffusion tensor (`dkDiffusionMatrix2D`, `dkDiffusionTensor2D`), Stieltjes matrix inverse-positivity for `[-5, 5]`-clamped semi-implicit Euler–Maruyama stepping and trajectories (`eulerMaruyamaStep2D`, `eulerMaruyamaTraj2D`), simplex cell-mass scaling, and 2D potentials.
- **`Papers/arxiv_2503_22816/SimplexWaveletPipeline.lean`** (Sections 3.1, 3.2, 4.1): Invertible 1D and 2D simplex-to-wavelet-to-hypercube homeomorphisms ($\pi \mapsto s \mapsto y \mapsto c$), truncated-simplex box containment in $[-9/10, 9/10]^d \subset [-1, 1]^d$, empirical pushforward measures, and the FHT-W dyadic tree graph `Papers.arxiv_2503_22816.fhtwTreeGraph` (`IsTree ↔ 1 ≤ L`).
- **`Papers/arxiv_2503_22816/WaveletTreeAnsatz.lean`** (Sections 3.2, 3.3, 4.1): Probability-orthonormal Legendre basis on $[-1, 1]$, FHT-W functional tree tensor network ansatz (`FHTWTensor`, `fhtwCoeffTensor`, `fhtwEvalFun`), $L^2([-1, 1]^{2^L - 1})$ Parseval contraction, wavelet observable pushforwards, point-query interpolation equations, and Algorithm 1 exact recovery (`Papers.arxiv_2503_22816.existsUnique_fhtw_exactRecovery`).
- **`Papers/arxiv_2503_22816/ObservablesAndExperiments.lean`** (Sections 3.3, 4, and Supplementary Material): Shannon and 2-Rényi entropy observables on the open simplex, site-wise correlation matrix and 2D two-point correlation function, domain-guarded MRPE / MaxErr / MeanErr metrics and matrix error sandwich inequalities, and the Table 1 divisibility counterexample (`Papers.arxiv_2503_22816.not_exists_int_exp2D_steps_pot`).
- **`## Formalization Notes`**: Record of the Table 1 time-step discrepancy and formalization notes.
