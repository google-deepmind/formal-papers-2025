# Formalization of `arXiv:2502.08559v2` — *Separable Approximations of Optimal Value Functions and Their Representation by Neural Networks*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Statement discrepancies and omitted boundary or structural conditions identified in
the source archive (Mario Sperl, Luca Saluzzi, Dante Kalise, and Lars Grüne,
*Separable Approximations of Optimal Value Functions and Their Representation by Neural Networks*)
are documented below with: (1) exact source location, (2) mathematical explanation of the
counterexample, (3) compiling Lean 4 counterexample satisfying all remaining original hypotheses,
and (4) sharp amended theorem(s).

---

### 1. Missing Block-Zero-Closure Hypothesis (`IsBlockZeroClosed Ω`) in `prop:Decay_Hessian` and `lem:SepApprox:QuadraticEstimate`

1. **Source location**:
   - `sections/separableApproximation.tex`, Proposition
     `\label{prop:Decay_Hessian}`, lines 6–29 (specifically line 22).
   - `sections/separableApproximation.tex`, Lemma
     `\label{lem:SepApprox:QuadraticEstimate}`, lines 114–165 (specifically lines 128–140).
2. **Counterexample explanation**:
   Both results assume only a general domain $\Omega \subset \mathbb{R}^n$ (convex for
   `\label{prop:Decay_Hessian}`, arbitrary for `\label{lem:SepApprox:QuadraticEstimate}`), yet
   evaluate $V$, $g_j$, and $\frac{\partial^2 V}{\partial z_i \partial z_j}$ at coordinate-zeroed
   states $\Lambda_j x$, intermediate zeroed states along $\{z_1, \dots, z_s\}$, and line segments
   connecting $\Lambda_j x$ to $x$, as well as at $0$. Those states need not lie in $\Omega$ even
   when $\Omega$ is open and convex.

   - For `\label{prop:Decay_Hessian}`, take $s = 2$, $n_1 = n_2 = 1$, $\mathcal{G}$ the empty
     digraph (`⊥ : Digraph (Fin 2)`), $\Omega = \{x \in \mathbb{R}^2 \mid 1 < x_2\}$ (open,
     convex, nonempty), and $V(x) = x_1$ if $x_2 \le 1/2$ and $0$ otherwise. On $\Omega$, $V \equiv 0$,
     so $V \in C^\infty(\Omega)$ and every mixed Hessian block vanishes identically on $\Omega$.
     However, for $x_0 = (1, 2) \in \Omega$, zeroing coordinate $2$ exits $\Omega$ into the
     region $x_2 = 0 \le 1/2$, giving $g_2(x_0) = V(1, 2) - V(1, 0) = -1$ whereas
     $g_2(0, 2) = V(0, 2) - V(0, 0) = 0$. Since $\mathrm{dist}_{\mathcal{G}}(1, 2) = \infty$,
     $\gamma$-decaying sensitivity requires $\lvert g_2(1, 2) - g_2(0, 2) \rvert \le 0$,
     contradiction. (When $\Omega$ is only assumed convex rather than open, `\label{prop:Decay_Hessian}`
     also needs `UniqueDiffOn ℝ Ω` so within-domain second Fréchet derivatives are unique.)
   - For `\label{lem:SepApprox:QuadraticEstimate}`, take $s = 2$, $n_1 = n_2 = 1$, $\mathcal{G}$ the
     empty digraph (`⊥`), $\Omega = \{x \in \mathbb{R}^2 \mid 1 < x_1 \land 1 < x_2\}$ (open,
     convex, nonempty), $\gamma(\tau) = 2^{-\tau}$, and $V(x) = 1$ if $x_1 \le 1/2 \land x_2 \le 1/2$
     and $0$ otherwise. On $\Omega$, $V$ is identically $0$ ($C^\infty$) and $g_1 = g_2 = 0$, so
     $V$ has $\gamma$-decaying sensitivity on $\Omega$. Yet at $x_0 = (2, 2) \in \Omega$ and
     $l = 0$, $D_0 = 0$, $V(0) = 1$, and $\Psi_0(x_0) = -2$, so
     $\lvert V(x_0) - \Psi_0(x_0) - V(0) \rvert = 1 > 0 = \lVert x_0 \rVert_2^2 \lVert D_0 \rVert_2$.
3. **Compiling Lean counterexamples**:
   - `DecayingSensitivity.exists_counterexample_hessianBlock_without_blockZeroClosed` in
     `Papers/arxiv_2502_08559/DecayingSensitivity.lean`.
   - `DecayingSensitivity.exists_counterexample_quadraticEstimate_without_blockZeroClosed` in
     `Papers/arxiv_2502_08559/SeparableApproximation.lean`.
4. **Sharp amended theorems**:
   Add `IsBlockZeroClosed Ω` (closure of $\Omega$ under `blockZero j` for every $j$, satisfied
   automatically by hypercubes `agentCube n R`, Euclidean balls, and `Set.univ`, together with
   convexity and `UniqueDiffOn ℝ Ω` for the Hessian criterion):
   - `DecayingSensitivity.hasDecayingSensitivity_of_hessianBlock_le` and
     `DecayingSensitivity.hasDecayingSensitivity_univ_of_hessianBlockUniv_le`
     (`Papers/arxiv_2502_08559/DecayingSensitivity.lean`).
   - `DecayingSensitivity.eq_add_sepApprox_of_pred_le`,
     `DecayingSensitivity.abs_sub_sepApprox_le_symmDecayTruncMatrix`, and
     `DecayingSensitivity.abs_sub_sepApprox_le_decayTruncMatrix`
     (`Papers/arxiv_2502_08559/SeparableApproximation.lean`).

---

### 2. Missing Factor of `2` in `cor:decay_P` for $V(x) = x^\top P x$

1. **Source location**:
   - `sections/separableApproximation.tex`, Corollary
     `\label{cor:decay_P}`, lines 40–51.
2. **Counterexample explanation**:
   The proof asserts *"Since $P$ is the Hessian of $V$, the claim follows directly from
   Proposition `\ref{prop:Decay_Hessian}`."* In fact, the Hessian of $V(x) = x^\top P x$ is
   $P + P^\top$ (equal to $2P$ when $P$ is symmetric), not $P$. Therefore
   $\lVert P[i, j] \rVert \le \gamma(\mathrm{dist}_{\mathcal{G}}(i, j))$ yields
   $\gamma$-decaying sensitivity only for $\frac{1}{2} x^\top P x$, whereas $V(x) = x^\top P x$
   requires the sharp comparison function $2\gamma$ (and fails for unscaled $\gamma$).

   Explicitly, take $s = 2$, $n_1 = n_2 = 1$, $\mathcal{G} = \top$ on `Fin 2`, and the symmetric
   matrix
   $$
   P = \begin{pmatrix} 0 & 1/2 \\ 1/2 & 0 \end{pmatrix}, \qquad V(x) = x^\top P x = x_1 x_2.
   $$
   Then $P$ is $(1, 1/2)$-SED ($\lVert P[0, 1] \rVert = 1/2 = 1 \cdot (1/2)^1$), yet for $x = (1, 1)$
   and $\tilde{z}_1 = 0$, $\lvert g_2(1, 1) - g_2(0, 1) \rvert = 1 > 1/2 = \gamma(1)\lVert x_2 \rVert \lVert x_1 - 0 \rVert$.
3. **Compiling Lean counterexample**:
   - `DecayingSensitivity.exists_counterexample_isSED_quadValue_unscaled` in
     `Papers/arxiv_2502_08559/DecayingSensitivity.lean`.
4. **Sharp amended theorems** (`Papers/arxiv_2502_08559/DecayingSensitivity.lean`):
   - Exact $\gamma$ for $\frac{1}{2} x^\top P x$ on any digraph (`P.IsSymm`):
     `DecayingSensitivity.hasDecayingSensitivity_half_quadValue_of_isSymm` and
     `DecayingSensitivity.IsSED.hasDecayingSensitivity_half_quadValue_of_isSymm`.
   - Exact $2\gamma$ for $x^\top P x$ under either `P.IsSymm` on any digraph or `G.IsSymmetric` on
     the digraph: `DecayingSensitivity.hasDecayingSensitivity_quadValue_of_isSymm`,
     `DecayingSensitivity.hasDecayingSensitivity_quadValue_of_isSymmetric`,
     `DecayingSensitivity.IsSED.hasDecayingSensitivity_quadValue_of_isSymm`, and
     `DecayingSensitivity.IsSED.hasDecayingSensitivity_quadValue_of_isSymmetric`.

---

### 3. $\lVert D_l \rVert_1$ Bound on Asymmetric Directed Graphs in `thm.ExpDecay` and `thm.PolyDecay`

1. **Source location**:
   - `sections/separableApproximation.tex`, Theorem
     `\label{thm.ExpDecay}` (lines 181–208, specifically line 203) and Theorem
     `\label{thm.PolyDecay}` (lines 211–225).
2. **Counterexample explanation**:
   The graph growth bound `\label{eq.graphBound}` bounds only outgoing spheres
   $\lvert \{ i \mid \mathrm{dist}_{\mathcal{G}}(j, i) = k \} \rvert \le r(k)$, while $D_l[i, j]$
   uses $\mathrm{dist}_{\mathcal{G}}(i, j)$. Consequently, row sums of $D_l$ are controlled by
   $r(k)$ (`‖D_l‖_∞` is bounded), whereas column sums (`‖D_l‖_1`) count incoming vertices and need
   not be bounded independently of $s$. Indeed, on the directed inward star on $s \ge 1$ vertices
   with arcs $i \to 0$ ($i \ne 0$), every vertex has at most one outgoing neighbor so $r \equiv 1$
   satisfies `\label{eq.graphBound}` (`Ĉ = 1`, `μ = 1`), yet column $0$ of `D_0` has $s - 1$
   entries equal to $\gamma(1)$, forcing
   $$
   \lVert D_0 \rVert_2 \ge \gamma(1)\sqrt{s - 1} \xrightarrow[s \to \infty]{} \infty.
   $$
3. **Compiling Lean counterexample**:
   - `DecayingSensitivity.exists_directed_star_decayTruncMatrix_opNorm_unbounded` in
     `Papers/arxiv_2502_08559/SeparableApproximationRates.lean`.
4. **Sharp amended theorems**:
   - **Full directed-graph generality via symmetrized truncation**: by
     `DecayingSensitivity.abs_influenceMap_sub_blockZero_le_min`, each $(i, j)$ sensitivity term is
     bounded by the smaller of $\gamma(\mathrm{dist}_{\mathcal{G}}(i, j))$ and
     $\gamma(\mathrm{dist}_{\mathcal{G}}(j, i))$, replacing $D_l$ with
     `DecayingSensitivity.symmDecayTruncMatrix` (`symmDecayTruncMatrix G γ l i j` vanishes whenever
     $\mathrm{dist}_{\mathcal{G}}(i, j) \le l$ and equals
     $\min(\gamma(\mathrm{dist}_{\mathcal{G}}(i, j)), \gamma(\mathrm{dist}_{\mathcal{G}}(j, i)))$
     otherwise). Both `\label{thm.ExpDecay}` and `\label{thm.PolyDecay}` then hold unconditionally
     on **every** directed graph with explicit constants independent of $s$ and $n$:
     `DecayingSensitivity.abs_sub_sepApprox_le_expDecay`, `DecayingSensitivity.exists_expDecay_bound`,
     `DecayingSensitivity.abs_sub_sepApprox_le_polyDecay`, and `DecayingSensitivity.exists_polyDecay_bound`
     (`Papers/arxiv_2502_08559/SeparableApproximationRates.lean`).
   - **Exact paper constants under symmetric digraph**: when `G.IsSymmetric`, `D_l` itself is
     symmetric and the paper's exact constants $C \hat{C} / (1 - \delta)$ and $C C_r$ hold
     verbatim: `DecayingSensitivity.abs_sub_sepApprox_le_expDecay_of_isSymmetric` and
     `DecayingSensitivity.abs_sub_sepApprox_le_polyDecay_of_isSymmetric`.

---

### 4. Complex-Symmetric vs. Hermitian Matrices in `thm_benzi` and Edge Guards in `prop.ExistenceDecayCont`

1. **Source location**:
   - `sections/CARE.tex`, Theorem `\label{thm_benzi}`, lines 76–86
     (specifically line 78).
   - `sections/CARE.tex`, Proposition `\label{prop.ExistenceDecayCont}`, lines 90–117 (implicit assumptions $1 \le p$ and $a < b$).
2. **Counterexample explanation**:
   Line 78 states Theorem `\label{thm_benzi}` (adapted from Benzi–Golub 1999, Theorem 2.2) for
   "$A \in \mathbb{C}^{n \times n}$ be symmetric" ($A^\top = A$) rather than **Hermitian**
   ($A^* = A$). For $n = 2$, $p = 1$, $\chi = 2$ ($M(\chi) = 5/4$ for $g(z) = z$), take the
   complex-symmetric $(1, 1)$-banded diagonalizable matrix
   $$
   A = \begin{pmatrix} 101/20 & (99/20)i \\ (99/20)i & -101/20 \end{pmatrix}.
   $$
   Here $A^\top = A$, $A$ is $(1, 1)$-banded, $A = V \mathrm{diag}(1, -1) V^{-1}$ with
   $\sigma(A) = \{-1, 1\} \subseteq [-1, 1]$, and $g = \mathrm{id}$ is entire, yet
   $\lvert g(A)_{0, 1} \rvert = \lvert A_{0, 1} \rvert = 99/20 = 4.95 > 5/2 = \frac{2 \chi M}{\chi - 1} \chi^{-1/p}$.

   In addition, `\label{prop.ExistenceDecayCont}` uses $\rho = \chi^{-1/p}$ and $\theta$ dividing by
   $\gamma (b - a)^2$, leaving the diagonal ($p = 0$) and scalar-spectrum ($a = b$) edge cases
   unhandled by the formula.
3. **Compiling Lean counterexample**:
   - `DecayingSensitivity.exists_counterexample_benzi_complex_isSymm`
     (`Papers/arxiv_2502_08559/ContinuousLQRDecay.lean`), backed by
     `Matrix.not_benzi_golub_of_isSymm_complex`
     (`PaperLib/NumericalAnalysis/LinearAlgebra/BernsteinDecay.lean`).
4. **Sharp amended theorems**:
   - Hermitian / real-symmetric Benzi–Golub decay (`1 ≤ p`):
     `Matrix.norm_cfc_apply_le_of_bernsteinEllipse`,
     `Matrix.abs_cfc_apply_le_of_bernsteinEllipse`, `Matrix.abs_closedFormCARE_apply_le`
     (`PaperLib/NumericalAnalysis/LinearAlgebra/BernsteinDecay.lean`), and
     `DecayingSensitivity.isSED_closedFormCARE_pathDigraph`,
     `DecayingSensitivity.hasDecayingSensitivity_closedFormCARE_pathDigraph` (`1 ≤ p`, `a < b`) in
     `Papers/arxiv_2502_08559/ContinuousLQRDecay.lean`.
   - Explicit edge-case theorems for `p = 0` and `a = b`:
     `DecayingSensitivity.cfc_apply_eq_zero_of_isBanded_zero_complex`,
     `DecayingSensitivity.cfc_apply_eq_zero_of_isBanded_zero_real`, and
     `DecayingSensitivity.closedFormCARE_eq_smul_one_of_spectrum_subset_singleton`.

---

### 5. Omitted $V(0)$ Offset in Proof Step of `thm:separableNN` (Non-Counterexample Repair)

1. **Source location**:
   - `sections/Connection_NN.tex`, Proof of Theorem
     `\label{thm:separableNN}`, line 23.
2. **Mathematical clarification and resolution**:
   Line 23 writes $\lvert V(x) - \Psi_l(x) \rvert \le \widetilde{C}\delta^{l+1}\lVert x \rVert_2^2$,
   omitting the anchor term $- V(0)$ from `\eqref{eq:SepApprox:CDC_approx}` and Theorem
   `\label{thm.ExpDecay}` when $V(0) \ne 0$. Because the output neuron of the S-NN already budgets
   $1$ scalar output bias in the exact parameter formula
   $P(W) = \sum_{j=1}^s (d_{j,l} M + M) + s M + 1$ (`Connection_NN.tex` lines 46–48), setting
   `W.outBias := V 0` (`SeparableNetParams.outBias` in
   `Papers/arxiv_2502_08559/NeuralNetworkRepresentation.lean`) absorbs $V(0)$ without adding any
   neurons or parameters and without adding a $V(0) = 0$ hypothesis. The theorem statement
   `\label{thm:separableNN}` is therefore proved in full generality as stated
   (`DecayingSensitivity.exists_separableNetParams_expDecay`, `exists_ann_expDecay`,
   `exists_uniform_const_separableNetParams_expDecay`, `exists_separableNetParams_polyDecay`).

## Source & Attribution

- **Title**: *Separable Approximations of Optimal Value Functions and Their Representation by Neural Networks*
- **Author(s)**: Mario Sperl, Luca Saluzzi, Dante Kalise, Lars Grüne
- **Copyright**: Copyright © 2026 Mario Sperl, Luca Saluzzi, Dante Kalise, Lars Grüne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08559 (`arXiv:2502.08559v2`, `manuscript.tex`); DOI: https://doi.org/10.1137/25m173346x; SIAM Journal on Control and Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

- **Root module**: `Papers/arxiv_2502_08559.lean` (`Papers.arxiv_2502_08559`)
- **Reusable `PaperLib` Modules**:
  - `PaperLib.Optimization.Control.Riccati.Kleinman` (Kleinman Newton–Lyapunov iteration and stabilizing CARE existence/uniqueness)
  - `PaperLib.Analysis.Approximation.ShallowNetwork.QuantitativeRate` (Corominas non-polynomiality and Mhaskar quantitative shallow network rates)
  - `PaperLib.NumericalAnalysis.LinearAlgebra.BernsteinDecay` (Bernstein-ellipse off-diagonal decay for banded matrix functions and closed-form CARE)
  - `PaperLib.Optimization.Control.Riccati.BandedInverseDecay` & `PaperLib.Optimization.Control.Riccati.SpatialDecay` (graph-banded Neumann inverse decay and network-size-independent DARE spatial exponential decay)
- **Axiom Footprint**: Standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) only; zero `sorry`, `admit`, `axiom`, or `native_decide`.

## Highlights & Architectural Design

1. **Decaying Sensitivity, Block State Spaces & Hessian/SED Criteria (`DecayingSensitivity.lean`)**:
   - Modeled the multi-agent state space `AgentState n` directly on Mathlib's `PiLp 2 (fun j : Fin s ↦ EuclideanSpace ℝ (Fin (n j)))` with canonical linear isometry equivalences `agentStateSigmaEquiv` and `agentStateFlatEquiv` to `EuclideanSpace ℝ`, comparison class `IsClassL`, extended digraph-distance evaluation `evalClassLENat`, block zeroing `blockZero`, `subsetZero`, `anchorSubst`, `IsBlockZeroClosed`, and `HasDecayingSensitivity`.
   - Proved the mixed-Hessian criterion (`hasDecayingSensitivity_of_hessianBlock_le`, `hasDecayingSensitivity_univ_of_hessianBlockUniv_le`), quadratic spatially exponential decay (`IsSED`), and exact factor-of-2 quadratic sensitivity bounds (`hasDecayingSensitivity_half_quadValue_of_isSymm`, `hasDecayingSensitivity_quadValue_of_isSymm`, `hasDecayingSensitivity_quadValue_of_isSymmetric`), together with compiling counterexamples for the omitted `IsBlockZeroClosed` and missing-factor-2 source discrepancies.
2. **Separable Approximations, Decay Rates & Anchored Decomposition (`SeparableApproximation.lean`, `SeparableApproximationRates.lean`)**:
   - Defined `IsDSeparable`, `IsDSeparableAgent`, forward graph neighborhoods `forwardNeighborhood`, separable components `sepComponent`, and `sepApprox` ($\Psi_l$).
   - Proved the quadratic error estimate (`abs_sub_sepApprox_le_symmDecayTruncMatrix`, `abs_sub_sepApprox_le_decayTruncMatrix`), Schur matrix norm interpolation (`l2_opNorm_le_sqrt_col_mul_row`), directed inward-star counterexample to asymmetric `‖D_l‖₁`, dimension-independent exponential (`abs_sub_sepApprox_le_expDecay`, `exists_expDecay_bound`) and polynomial (`abs_sub_sepApprox_le_polyDecay`, `exists_polyDecay_bound`) decay bounds across arbitrary directed graphs plus exact symmetric-digraph constants, and the full anchored-decomposition Mobius inversion & triple-sensitivity bridge (`anchoredComponent_triple_eq_influenceMap`, `sepComponent_localStateProj_eq_sum_anchoredComponent`).
3. **Separable-Structured Neural Networks & Benchmarks (`NeuralNetworkRepresentation.lean`, `TrigonometricBenchmarks.lean`)**:
   - Built `SeparableNetParams` over `ShallowNetwork.Params` (`QuantitativeRate.lean`) and compiled it to sparse `NeuralNetwork.ANN` (`toANN`, `toANN_realizeEuclidScalar`, `toANN_layerAt_zero_weight_eq_zero_of_notMem`).
   - Proved Theorem `\label{thm:separableNN}` (`exists_separableNetParams_expDecay`, `exists_ann_expDecay`, `exists_uniform_const_separableNetParams_expDecay`) and its polynomial-decay counterpart (`exists_separableNetParams_polyDecay`) using `W.outBias := V 0`, plus sequential `pathDigraph` curse-of-dimensionality avoidance (`d ≤ l + 1`), smooth non-polynomial `logisticSigmoid`, empirical MSE & Sobolev-origin losses, and end-to-end exponential/polynomial trigonometric benchmarks (`sinExpValue`, `sinPolyValue`).
4. **Continuous-Time & Discrete-Time LQR Decay, Heat/Allen–Cahn & No-SVD-Decay (`ContinuousLQRDecay.lean`, `DiscreteLQRDecay.lean`)**:
   - Connected infinite-horizon continuous/discrete LQR optimal value functions (`lqr_discrete_optimal_value`, `lqr_continuous_optimal_value`) to Kleinman CARE uniqueness (`Kleinman.lean`), closed-form scalar-cost CARE Bernstein-ellipse `IsSED` decay (`BernsteinDecay.lean`), and the complex-symmetric vs. Hermitian counterexample (`exists_counterexample_benzi_complex_isSymm`).
   - Verified the discretized 1D Neumann heat-equation LQR end-to-end across all dimensions (`heatEquation_lqr_snn_end_to_end`) and specifically at $s = 200$ on $[-1, 1]^{200}$ (`heatEquation_lqr_snn_dim200_verification`, non-`1`-separable yet polynomial-size S-NN), as well as state-uniform `IsSED` decay for the Allen–Cahn SDRE (`isSED_allenCahnSDREMatrix_of_abs_le`).
   - Proved network-size-independent DARE spatial exponential decay (`exists_dare_isSED_of_boundedDegree`, `exists_dare_isSED_pathDigraph`) over `SpatialDecay.lean`, $p$-banded neighborhood dimensions ($d = 4$ for $p = 1, l = 3$; $d = 10$ for $p = 3, l = 3$), discrete LQR S-NN existence, and the coupled tridiagonal Remark 6.1 family exhibiting uniform SED decay alongside `(P - 1).PosSemidef`, full rank, and no singular-value decay (`exists_coupled_tridiag_dare_no_svd_decay`).

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2502.08559v2`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1.3 & Sec. 2 | `DecayingSensitivity.lean` | `IsClassL`, `AgentState`, `blockZero`, `influenceMap`, `HasDecayingSensitivity` |
| Sec. 3.1 (`\label{prop:Decay_Hessian}`, SED) | `DecayingSensitivity.lean` | `hessianBlock`, `hasDecayingSensitivity_of_hessianBlock_le`, `IsSED`, `hasDecayingSensitivity_quadValue_of_isSymm` |
| Sec. 3.2 | `SeparableApproximation.lean` | `IsDSeparable`, `IsDSeparableAgent`, `forwardNeighborhood`, `sepApprox`, `abs_sub_sepApprox_le_symmDecayTruncMatrix` |
| Sec. 3.2 | `SeparableApproximationRates.lean` | `IsGraphGrowthBound`, `l2_opNorm_le_sqrt_col_mul_row`, `abs_sub_sepApprox_le_expDecay`, `abs_sub_sepApprox_le_polyDecay` |
| Sec. 3.3 (`sections/anchored.tex`) | `SeparableApproximationRates.lean` | `anchoredComponent`, `anchoredComponent_triple_eq_influenceMap`, `sepComponent_localStateProj_eq_sum_anchoredComponent` |
| Sec. 4 (`sections/LQRSetting.tex`) | `ContinuousLQRDecay.lean` | `lqrInteractionDigraph`, `lqrSymmetricDigraph`, `lqr_discrete_optimal_value`, `lqr_continuous_optimal_value` |
| Sec. 4.1 (`\eqref{eq:expdecay}`, `\eqref{eq_dare}`) | `DiscreteLQRDecay.lean`, `SpatialDecay.lean` | `exists_l2_opNorm_pow_le_of_spectrum_lt`, `IsDARE`, `IsUniformDiscreteLQR`, `exists_dare_isSED_of_boundedDegree`, `exists_dare_isSED_pathDigraph` |
| Sec. 4.2 (`\label{ex_uni_ARE}`, Ex. 4.1) | `ContinuousLQRDecay.lean`, `Kleinman.lean`, `BernsteinDecay.lean` | `care_existsUnique_isStabilizingCARE`, `care_closedForm_unique`, `isSED_closedFormCARE_pathDigraph`, `heatEquation_lqr_snn_end_to_end` |
| Sec. 5 | `NeuralNetworkRepresentation.lean`, `QuantitativeRate.lean` | `SeparableNetParams`, `SeparableNetParams.toANN`, `exists_separableNetParams_expDecay`, `exists_ann_expDecay`, `exists_separableNetParams_polyDecay` |
| Sec. 6.1–6.3 (`\label{fig:bandwidth3}`, `V`/`Ṽ`) | `TrigonometricBenchmarks.lean`, `ContinuousLQRDecay.lean`, `DiscreteLQRDecay.lean` | `heatEquation_lqr_snn_dim200_verification`, `maxNeighborhoodDim_bandwidthDigraph_three_three`, `exists_coupled_tridiag_dare_no_svd_decay`, `exists_snn_logisticSigmoid_sinExpValue`, `isSED_allenCahnSDREMatrix_of_abs_le` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Optimization/Control/Riccati/Kleinman.lean` | 1,093 |
| `PaperLib/Analysis/Approximation/ShallowNetwork/QuantitativeRate.lean` | 1,484 |
| `PaperLib/NumericalAnalysis/LinearAlgebra/BernsteinDecay.lean` | 1,474 |
| `PaperLib/Optimization/Control/Riccati/BandedInverseDecay.lean` | 1,347 |
| `PaperLib/Optimization/Control/Riccati/SpatialDecay.lean` | 1,497 |
| `Papers/arxiv_2502_08559.lean` | 186 |
| `Papers/arxiv_2502_08559/DecayingSensitivity.lean` | 1,440 |
| `Papers/arxiv_2502_08559/SeparableApproximation.lean` | 1,148 |
| `Papers/arxiv_2502_08559/SeparableApproximationRates.lean` | 1,447 |
| `Papers/arxiv_2502_08559/NeuralNetworkRepresentation.lean` | 1,160 |
| `Papers/arxiv_2502_08559/TrigonometricBenchmarks.lean` | 995 |
| `Papers/arxiv_2502_08559/ContinuousLQRDecay.lean` | 1,488 |
| `Papers/arxiv_2502_08559/DiscreteLQRDecay.lean` | 1,488 |
| **Total (`Papers/arxiv-2502.08559`)** | **9,352** |
| **Total (`Papers/arxiv-2502.08559` + new `PaperLib` leaves)** | **16,247** |
