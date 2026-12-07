# Variably Scaled Kernels for the Regularized Solution of the Parametric Fourier Imaging Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, and corollaries in
Anna Volpara, Alessandro Lupoli, and Emma Perracchione, *Variably Scaled Kernels for the regularized
solution of the parametric Fourier imaging problem* (`arXiv:2505.14060`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor typographical and statement discrepancies identified in the compiled LaTeX
source `ArXive.tex` (`arXiv:2505.14060`) during formalization in
Lean 4.

### 1. Evaluation Argument in the VSK Expansion (`ArXive.tex:203`)

- **Source location**: Section 2.1 (`sec:error`), unnumbered display equation after Equation `(2)`
  (`ArXive.tex:203`).
- **Note**: The VSK interpolant is printed as
  $$P_g^{\tilde{g}}(\boldsymbol{u}) = \sum_{i=1}^n c_i \kappa\bigl((\boldsymbol{u}_i, \tilde{g}(\boldsymbol{u}_i)), (\boldsymbol{u}, \tilde{g}(\boldsymbol{u}_i))\bigr),$$
  evaluating $\tilde{g}$ at $\boldsymbol{u}_i$ instead of $\boldsymbol{u}$ in the second slot.
  With $\tilde{g}(\boldsymbol{u}_i)$ in the second slot, evaluating at $\boldsymbol{u} = \boldsymbol{u}_j$
  would produce $\kappa((\boldsymbol{u}_i, \tilde{g}(\boldsymbol{u}_i)), (\boldsymbol{u}_j, \tilde{g}(\boldsymbol{u}_i)))$
  rather than the collocation matrix entry
  $\mathsf{K}_{ij} = \kappa((\boldsymbol{u}_i, \tilde{g}(\boldsymbol{u}_i)), (\boldsymbol{u}_j, \tilde{g}(\boldsymbol{u}_j)))$
  defined at `ArXive.tex:209`.
- **Formalization**: `vskInterpolant` in `Papers/arxiv_2505_14060/VSKInterpolation.lean` uses
  $(\boldsymbol{u}, \tilde{g}(\boldsymbol{u}))$ in the second argument, matching the standard VSK
  definition and ensuring the nodal interpolation identity `vskInterp_node`
  ($P_g^{\tilde{g}}(\boldsymbol{u}_j) = g_j$).

### 2. Intermediate Inequality in Proposition 2.2 (`ArXive.tex:330`)

- **Source location**: Section 2.2 (`param_prob`), proof of Proposition 2.2 (`th:g-tildeg`,
  `ArXive.tex:330`).
- **Note**: The integral $\int_{\beta_1}^{\beta_2} |w(\boldsymbol{u}, b)\eta(\beta_1, b)|\,db$
  is bounded above by
  $$|\beta_1 - \beta_2| \sup_{b \in [\beta_1, \beta_2]} |\eta(\beta_1, b)| \int_{\beta_1}^{\beta_2} |w(\boldsymbol{u}, b)|\,db,$$
  which carries an extra factor $|\beta_1 - \beta_2|$ when applying Hölder's inequality in
  $(L^\infty, L^1)$ (for instance, for $w \equiv 1$, $\eta \equiv 1$, and $|\beta_1 - \beta_2| < 1$,
  the left-hand side is $|\beta_1 - \beta_2|$ while the printed right-hand side is
  $|\beta_1 - \beta_2|^2 < |\beta_1 - \beta_2|$).
- **Formalization**: `abs_parametricScaling_sub_le` in `Papers/arxiv_2505_14060/ParametricIntegral.lean`
  establishes the valid $(L^\infty, L^1)$ bound
  $M \int_{(\min(\beta_1, \beta_2), \max(\beta_1, \beta_2)]} |w(\boldsymbol{u}, b)|\,db$, which still
  converges to $0$ as $\beta_1 \to \beta_2$ by dominated convergence
  (`tendsto_parametricScaling_of_lipschitz`), so Proposition 2.2 holds as stated.

### 3. Omitted Relaxation Factor $\tau$ in Theorem 2.3 (`ArXive.tex:397`)

- **Source location**: Section 2.3 (`Landweber`), Theorem 2.3 (`th:convergence`, `ArXive.tex:397`).
- **Note**: The theorem statement prints
  $$\left|\|\mathcal{F}\bar{f}_{\mathrm{nb}} - \mathcal{F}\tilde{f}^{(k)}\|_{L^2(D)} - \|\mathcal{F}\mathcal{P}_- f^{(k+1)}\|_{L^2(\mathbb{R}^d)}\right| \le \delta,$$
  omitting the relaxation parameter $\tau \in (0, 2)$ in front of
  $\|\mathcal{F}\bar{f}_{\mathrm{nb}} - \mathcal{F}\tilde{f}^{(k)}\|_{L^2(D)}$. The paper's own
  proof at `ArXive.tex:405` derives the bound with the factor $\tau$:
  $$\left|\tau \|\mathcal{F}\bar{f}_{\mathrm{nb}} - \mathcal{F}\tilde{f}^{(k)}\|_{L^2(D)} - \|\mathcal{F}\tilde{\tilde{f}}^{(k+1)}\|_{L^2(\mathbb{R}^d)}\right| \le \delta.$$
- **Counterexample & Formalization**: On $E = \mathbb{R}$, compact $D = [0, 1]$, $\tau = 1/4 \in (0, 2)$,
  $k = 0$ ($\tilde{f}^{(0)} = 0$), $\delta = 1 > 0$, and bandlimited
  $\bar{f}_{\mathrm{nb}} = \mathcal{F}^{-1}(4 \cdot \mathbf{1}_{[0, 1]})$, the stopping criterion
  $\|\tilde{f}^{(1)} - \tilde{f}^{(0)}\|_{L^2(\mathbb{R})} \le 1$ holds, whereas the unscaled
  left-hand side satisfies
  $\bigl|\|\mathcal{F}\bar{f}_{\mathrm{nb}} - \mathcal{F}\tilde{f}^{(0)}\|_{L^2(D)} - \|\mathcal{F}\mathcal{P}_- f^{(1)}\|_{L^2(\mathbb{R})}\bigr| \ge 4 - 1 = 3 > 1$.
  This counterexample is formalized in `erratum_th_convergence_unscaled_counterexample`, and the
  amended theorem with the factor $\tau$ is proved in `landweber_stopping_residual_bound`
  (`Papers/arxiv_2505_14060/ProjectedLandweber.lean`).

### 4. Sign of $(1 - \tau)^{\ell+1}$ for $\tau \in (1, 2)$ in Proposition 2.4 (`ArXive.tex:411-418`)

- **Source location**: Section 2.3 (`Landweber`), Proposition 2.4 (`prop land`, `ArXive.tex:411-418`).
- **Note**: Proposition 2.4 states the multi-parameter Landweber stability bound with
  un-absoluted powers $(1 - \tau)^{\ell+1}$ for $\tau \in (0, 2)$ (the range introduced in Step 2
  at `ArXive.tex:361`). When $\tau \in (1, 2)$, $1 - \tau < 0$, so odd powers $(1 - \tau)^{\ell+1}$
  are negative (`erratum_prop_land_coeff_neg`), whereas applying the triangle inequality to the
  iterative recurrence at `ArXive.tex:440-456` yields $|1 - \tau|^{\ell+1}$.
- **Formalization**: `Papers/arxiv_2505_14060/ProjectedLandweber.lean` proves both the general
  form `landweber_parameter_stability_bound_abs` (valid for all $\tau \in \mathbb{R}$ with
  $|\tau|$ and $|1 - \tau|$) and the exact un-absoluted form `landweber_parameter_stability_bound`
  for $0 \le \tau \le 1$ (covering the paper's numerical setting $\tau = 0.2$ in Section 3.1).

### 5. Real-Valued Iterates in Proposition 2.4 (`ArXive.tex:178, 358, 371-376, 488`)

- **Source location**: Section 2 (`sec:intro`, `ArXive.tex:178`) and Section 2.3 (`Landweber`,
  `ArXive.tex:358, 371-376, 411-418`).
- **Note**: While `ArXive.tex:178, 358, 488` assumes real-valued target images,
  `ArXive.tex:371-376` defines $(\mathcal{P}_+ f)(x) = 0$ if $\Re(f(x)) < 0$ and $f(x)$ otherwise
  on $\mathbb{C}$-valued iterates. On genuinely complex-valued iterates, $\mathcal{P}_+$ is
  discontinuous along $\Re(z) = 0$ whenever $\Im(z) \ne 0$ and fails to be non-expansive
  (for instance, at $k = 0$, $\tau = 1$, $D = [-2, 2]$, taking
  $\bar{f}_{\mathrm{nb},1} = (-1/10 + i)\,\mathrm{sinc}^2$ and
  $\bar{f}_{\mathrm{nb},2} = (1/10 + i)\,\mathrm{sinc}^2$ gives
  $\|\mathcal{P}_+ \bar{f}_{\mathrm{nb},2} - \mathcal{P}_+ \bar{f}_{\mathrm{nb},1}\|_{L^2} =
  \sqrt{1.01}\,\|\mathrm{sinc}^2\|_{L^2} > 0.2\,\|\mathrm{sinc}^2\|_{L^2} =
  \|\bar{f}_{\mathrm{nb},2} - \bar{f}_{\mathrm{nb},1}\|_{L^2}$).
- **Formalization**: `landweber_parameter_stability_bound` and
  `landweber_parameter_stability_bound_abs` carry explicit almost-everywhere realness hypotheses
  `hReal₁` and `hReal₂` encoding the real-valued setting required for 1-Lipschitz non-expansiveness
  of $\mathcal{P}_+$ (`norm_posProjLp_sub_le_of_real`).

## Source & Attribution

- **Title**: *Variably Scaled Kernels for the regularized solution of the parametric Fourier imaging problem*
- **Author(s)**: Anna Volpara, Alessandro Lupoli, Emma Perracchione
- **Copyright**: Copyright © 2025 Anna Volpara, Alessandro Lupoli, Emma Perracchione (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14060 (`arXiv:2505.14060v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2505_14060` across the modules under
`Papers/arxiv_2505_14060/`:

- `Papers/arxiv_2505_14060/VSKInterpolation.lean` — Section 2.1 (`sec:error`):
  - `vskKernelMatrix`, `vskCoeffs`, `vskInterpolant`, `vskInterp`, `radialKernel`,
    `radialKernelL2`, and nodal interpolation theorems (`vskInterp_node`,
    `vskInterp_node_of_posDef`).
  - `vskCardinalBasis` and `vskLebesgueFunction`, proving the VSK Lebesgue error bound
    `abs_sub_vskInterp_le` (Equations `(3)`–`(4)`).
  - `vskExtendRaw`, `vskExtend`, `indicatorLp`, and the $L^2$ Fourier stability estimates
    `fourier_l2_stability_estimate`, `fourier_l2_stability_estimate_sSup`, and
    `fourier_l2_stability_estimate_sSup_sq` (Theorem 2.1).
- `Papers/arxiv_2505_14060/ParametricIntegral.lean` — Sections 2.2 (`param_prob`) and 3 (`application`):
  - `parametricScaling` (Equation `(5)`, `eq:schr`), quantitative continuity bound
    `abs_parametricScaling_sub_le`, and the limit theorem `tendsto_parametricScaling_of_lipschitz`
    (Proposition 2.2, `th:g-tildeg`).
  - `photonVisibility` (Section 3, unnumbered photon-visibility integral display),
    `tendsto_photonVisibility_of_lipschitz` (Corollary 3.1), and the sequential energy-channel
    VSK reconstruction recursion `sequentialEnergyReconstruct` (Section 3.1, unnumbered sequential
    channel-update displays).
- `Papers/arxiv_2505_14060/ProjectedLandweber.lean` — Section 2.3 (`Landweber`):
  - Pointwise and $L^2$ non-negativity projection `posProjLp` ($\mathcal{P}_+$) and negative
    projection `negProjLp` ($\mathcal{P}_-$), orthogonal decomposition `posProjLp_add_negProjLp`,
    and non-expansiveness on real-valued $L^2$ functions `norm_posProjLp_sub_le_of_real`.
  - Modified projected Landweber iteration `landweberRawNext`, `landweberProjectedIter`,
    `landweberRawIter`, and `landweberNegIter` (Section 2.3, unnumbered Landweber iteration and
    projection displays).
  - Stopping-criterion residual bound `landweber_stopping_residual_bound` (Theorem 2.3,
    `th:convergence`) and multi-parameter Landweber stability estimates
    `landweber_parameter_stability_bound_abs` and `landweber_parameter_stability_bound`
    (Proposition 2.4, `prop land`).

## Scope & Formalization Notes

- Every mathematical definition, proposition, theorem, and corollary in Sections 2 and 3 of
  `arXiv:2505.14060` is formalized under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), using Mathlib's $L^2$ Fourier transform (`Lp.fourierTransformₗᵢ`), Bochner
  integrals, and matrix inverses.
- Section 3.1 contains empirical astronomical imaging experiments on solar flare observations from
  RHESSI (July 3, 2002); the mathematical recursion governing the sequential channel
  reconstruction is formalized in `sequentialEnergyReconstruct`, while numerical plots and
  experimental measurements are outside the scope of theorem proving.
- Minor typographical and statement discrepancies in `ArXive.tex` (with compiling counterexamples
  and amended statements) are documented in `## Formalization Notes`.
