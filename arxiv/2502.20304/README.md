# Fast $\ell_1$-Regularized EEG Source Localization Using Variable Projection (`arXiv:2502.20304v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, algorithms, matrix/Kronecker derivations,
and convergence theorems from *Fast $\ell_1$-Regularized EEG Source Localization Using Variable
Projection* (`arXiv:2502.20304v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified between the compiled LaTeX
source `mainarxiv.tex` (`arXiv:2502.20304v1`) and the
corresponding Lean 4 formalization under `Papers/arxiv_2502_20304/`.

### 1. Inner-Loop Primary Update Sign in Algorithm 2 (`arXiv:2502.20304v1`, Section 3.1, lines 275 & 295)

- **Compiled statement**: Line 7 of Algorithm 2 (, , repeated
  in the unnumbered display at line 295) states the primary variable update as
  $$\mathbf{x}^{(j+1)} = \mathbf{x}^{(j)} - \alpha^{(j)} \mathbf{s}^{(j)}$$
  with initial search direction $\mathbf{s}^{(0)} = -\mathbf{g}^{(0)}$ (line 269), whereas the
  nonmonotone Armijo line-search condition at line 370 evaluates
  $$\varphi(\mathbf{x}^{(j)} + \alpha^{(j)} \mathbf{s}^{(j)}) \leq \varphi(\mathbf{x}^{(j)}) - \delta \lVert \alpha^{(j)} \mathbf{s}^{(j)} \rVert^2 + \epsilon_j$$
  along $+\mathbf{s}^{(j)}$.
- **Note**: Because $\mathbf{s}^{(0)} = -\mathbf{g}^{(0)}$ is a descent direction and
  line-search decrease is tested at $\mathbf{x}^{(j)} + \alpha^{(j)} \mathbf{s}^{(j)}$, taking
  $\mathbf{x}^{(j+1)} = \mathbf{x}^{(j)} - \alpha^{(j)} \mathbf{s}^{(j)}$ steps in the ascent
  direction $+\alpha^{(j)} \mathbf{g}^{(0)}$.
- **Formal counterexample & resolution**: `Papers.arxiv_2502_20304.vpal_minus_sign_counterexample`
  (`Papers/arxiv_2502_20304/VPALTheory.lean`) constructs a strictly convex quadratic model
  $\varphi(x, y) = \frac{1}{2}\lVert x \rVert^2 + \frac{1}{2}\lVert x - y \rVert^2$, $r(y) = 0$ on
  $\mathbb{R} \times \mathbb{R}$ satisfying all standing hypotheses and Assumptions 1–2 for which
  the literal minus-sign update exits the sublevel set $\mathcal{L}_\epsilon(\mathbf{x}^0, \mathbf{y}^0)$
  at $j = 1$ (counterexample to literal Lemma 1, ) and admits no subsequence
  converging to any stationary point (counterexample to literal Theorem 1, ).
  Replacing `-` with `+` ($\mathbf{x}^{(j+1)} = \mathbf{x}^{(j)} + \alpha^{(j)} \mathbf{s}^{(j)}$)
  aligns Algorithm 2 with , under which Lemma 1, Lemma 2, Lemma 3,
  Theorem 1, and Theorem 2 hold (`Papers.arxiv_2502_20304.VPALInnerTrajectory`).

### 2. Linearized Optimal Step-Size Numerator (`arXiv:2502.20304v1`, Section 3.1, line 314)

- **Compiled statement**: The closed-form linearized step size minimizing
  $\alpha \mapsto \frac{1}{2}\lVert \mathbf{A}(\mathbf{x}^{(j)} - \alpha\mathbf{s}^{(j)}) - \mathbf{w}\rVert_2^2 + \frac{\eta^2}{2}\lVert \tilde{\mathbf{D}}_2(\mathbf{x}^{(j)} - \alpha\mathbf{s}^{(j)}) - \mathbf{y}^{(j)} + \mathbf{c}_k\rVert_2^2$
  is displayed at line 314 as
  $$\alpha^{(j)} = \frac{\mathbf{s}^{(j)\top}\mathrm{vec}(\mathbf{L}^\top\mathbf{L}\mathbf{X}^{(j)} - \mathbf{L}^\top\mathbf{B} + \eta^2\mathbf{D}_2^\top\mathbf{D}_2\mathbf{X} + \mathbf{D}_2^\top\mathbf{D}_2(\mathbf{C}_k - \mathbf{Y}^{(j)}) + \lambda^2\mathbf{X}^{(j)}\mathbf{D}_1\mathbf{D}_1^\top)}{\mathbf{s}^{(j)\top}\mathrm{vec}(\mathbf{L}^\top\mathbf{L}\mathbf{S}^{(j)} + \eta^2\mathbf{D}_2^\top\mathbf{D}_2\mathbf{S}^{(j)} + \lambda^2\mathbf{S}^{(j)}\mathbf{D}_1\mathbf{D}_1^\top)}.$$
- **Note**: Differentiating $\frac{\eta^2}{2}\lVert \mathbf{D}_2(\mathbf{X}^{(j)} - \alpha\mathbf{S}^{(j)}) - \mathbf{Y}^{(j)} + \mathbf{C}_k\rVert_F^2$
  with respect to $\alpha$ produces $+\eta^2 \mathbf{D}_2^\top(\mathbf{C}_k - \mathbf{Y}^{(j)})$ in
  the numerator rather than $+\mathbf{D}_2^\top\mathbf{D}_2(\mathbf{C}_k - \mathbf{Y}^{(j)})$ (an
  extra $\mathbf{D}_2^\top$ factor and omitted $\eta^2$ weight).
- **Formal counterexample & resolution**: `Papers.arxiv_2502_20304.linearizedStepSize_eq314_counterexample`
  (`Papers/arxiv_2502_20304/VectorizationAndGradients.lean`) gives a concrete $2 \times 2$ instance
  ($\eta = 2$, edge weight $2$) where the true unique line-search minimizer is $\alpha^* = 8/17$
  (`Papers.arxiv_2502_20304.eeg_linearizedStepSize_eq`), whereas the displayed formula gives $4/17$.

### 3. Penalty Weight and Multiplier Sign in Gradient Displays (`arXiv:2502.20304v1`, lines 256 & 937)

- **Compiled statement**: In Section 3.1 (line 256), the reduced gradient
  $\nabla_{\mathbf{x}} f_{\mathrm{proj}}(\mathbf{x})$ is displayed as
  $\mathbf{A}^\top(\mathbf{A}\mathbf{x} - \mathbf{w}) + \lambda^2 \tilde{\mathbf{D}}_2^\top(\tilde{\mathbf{D}}_2\mathbf{x} + \mathbf{c} - \mathbf{Z}(\mathbf{x}))$,
  printing $\lambda^2$ instead of the augmented Lagrangian penalty weight $\eta^2$ used in line 255
  and Appendix B.3 (line 956). In Appendix B.3 (line 937), the intermediate gradient display writes
  $\eta^2 \tilde{\mathbf{D}}_2^\top(\tilde{\mathbf{D}}_2\mathbf{x} - \mathbf{y} - \mathbf{c})$ with
  $-\mathbf{c}$ instead of $+\mathbf{c}$ (corrected to $+\mathbf{C}$ at line 956).
- **Resolution**: `Papers.arxiv_2502_20304.hasGradientAt_varProjProjectedObj` and
  `Papers.arxiv_2502_20304.eeg_varProjSmoothGrad_eq_vec` (`Papers/arxiv_2502_20304/VectorizationAndGradients.lean`)
  establish the exact gradient $\mathbf{A}^\top(\mathbf{A}\mathbf{x} - \mathbf{w}) + \eta^2 \tilde{\mathbf{D}}_2^\top(\tilde{\mathbf{D}}_2\mathbf{x} + \mathbf{c} - \mathbf{Z}(\mathbf{x}))$
  with weight $\eta^2$ and sign $+\mathbf{c}$.

## Source & Attribution

- **Title**: *Fast $\ell_1$-Regularized EEG Source Localization Using Variable Projection*
- **Author(s)**: Jack Michael Solomon, Rosemary Anne Renaut, Matthias Chung
- **Copyright**: Copyright © 2025 Jack Michael Solomon, Rosemary Anne Renaut, Matthias Chung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.20304 (`arXiv:2502.20304v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions and theorems are verified unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - **Variational EEG model, graph total variation, and ADMM splitting (Sections 1–2)**:
    columnwise/Frobenius least-squares equivalence, temporal difference matrix $\mathbf{D}_1$,
    weighted directed/undirected edge graphs and spatial graph total variation
    $\mathbf{D}_2 = \mathbf{W}(\mathbf{P}_1 - \mathbf{P}_2)$ (including 2D 4-neighbor grid TV),
    convexity of the generalized elastic net objective, and scaled ADMM subproblem splitting with
    entrywise soft-thresholding optimality.
  - **Vectorization, Kronecker identities, Sylvester optimality, and VPAL gradients (Section 3.1 & Appendices B.1–B.3)**:
    column-major isometric vectorization $\mathrm{vec}$, Kronecker product identities for
    $\tilde{\mathbf{L}} = \mathbf{I}_T \otimes \mathbf{L}$,
    $\tilde{\mathbf{D}}_1 = \mathbf{D}_1^\top \otimes \mathbf{I}_n$, and
    $\tilde{\mathbf{D}}_2 = \mathbf{I}_T \otimes \mathbf{D}_2$, Sylvester equation first-order
    optimality for the ADMM $\mathbf{X}$-update, the Moreau-envelope Fréchet gradient theorem for
    $f_{\mathrm{proj}}(\mathbf{x}) = f_{\mathrm{joint}}(\mathbf{x}, \mathbf{Z}(\mathbf{x}))$,
    and the closed-form linearized optimal line-search step size.
  - **General VPAL convergence theory (Section 3.2: Algorithm 2, Assumptions 1–2, Lemmas 1–3, Theorem 1)**:
    variable-projected Polak–Ribière nonlinear conjugate gradient updates with summable-tolerance
    nonmonotone Armijo backtracking, sublevel invariance (`Lemma 1`), vanishing step/auxiliary
    increments (`Lemma 2`), Polak–Ribière $\beta$ decay and direction boundedness (`Lemma 3`),
    subsequence convergence to stationarity (`Theorem 1`), global optimality under convexity, and
    full-sequence convergence under strict convexity.
  - **EEG VPAL convergence (Section 3.2: Theorem 2)**:
    full column rank of $\mathbf{A} = \begin{bmatrix} \mathbf{I}_T \otimes \mathbf{L} \\ \lambda(\mathbf{D}_1^\top \otimes \mathbf{I}_n) \end{bmatrix}$
    implies strict convexity and coercivity of $f_{\mathrm{joint}}$, satisfaction of Assumptions 1–2
    for every initial iterate $(\mathbf{x}^0, \mathbf{y}^0)$, and full-sequence convergence to the
    unique global minimizer.
  - **Windowed VPAL and quantitative evaluation metrics (Section 4)**:
    overlapping moving-window time partitions, sequential warm-started solver $\mathrm{VPAL}_W$,
    global trajectory assembly, relative error ($\mathrm{RE}$), peak signal-to-noise ratio
    ($\mathrm{PSNR}$), and graph total-variation sparsity.
- **Outside formal proof scope**: empirical wall-clock timings, ICBM-NY cortical mesh numerical
  simulation runs ($n \in \{2{,}004, 10{,}016, 74{,}382\}$), perceptual/heuristic image metrics
  ($\mathrm{SSIM}$, $\mathrm{SED}$), and grid-search hyperparameter tuning curves in Section 4 and
  Appendix A.

## Module Map

- `PaperLib/Optimization/FirstOrder/VariableProjectionCG.lean`: reusable convergence theory for
  variable-projected Polak–Ribière conjugate gradient methods with nonmonotone Armijo backtracking.
- `Papers/arxiv_2502_20304/GraphTV.lean`: Sections 1–2 variational EEG objective, temporal
  difference $\mathbf{D}_1$, spatial $\mathrm{graphTV}$ operator $\mathbf{D}_2$, convexity, and
  scaled ADMM soft-thresholding optimality.
- `Papers/arxiv_2502_20304/VectorizationAndGradients.lean`: Section 3.1 and Appendices B.1–B.3
  Kronecker vectorization, Sylvester optimality, envelope gradient theorem, linearized step size,
  and eq. (314) numerator counterexample.
- `Papers/arxiv_2502_20304/VPALTheory.lean`: Algorithm 2 and Section 3.2 convergence theory
  (Assumptions 1–2, Lemmas 1–3, Theorem 1) and Algorithm 2 minus-sign counterexample.
- `Papers/arxiv_2502_20304/EEGConvergence.lean`: Section 3.2 Theorem 2 (strict convexity,
  coercivity, Assumptions 1–2, and full-sequence convergence for EEG source localization).
- `Papers/arxiv_2502_20304/WindowedAndMetrics.lean`: Section 4 overlapping time-window solver
  $\mathrm{VPAL}_W$, evaluation metrics ($\mathrm{RE}$, $\mathrm{PSNR}$, $\mathrm{graphTV}$
  sparsity), and $2 \times 3$ benchmark verification.
- `Papers/arxiv_2502_20304.lean`: root umbrella module exporting all paper formalization leaves.
- `## Formalization Notes`: statement discrepancies and formal counterexamples.
