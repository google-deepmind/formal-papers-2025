module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17054.KernelAndForward.TransitionKernel
public import Papers.arxiv_2501_17054.KernelAndForward.ForwardFokkerPlanck
public import Papers.arxiv_2501_17054.KernelAndForward.ForwardSDE

/-!
# Ornstein--Uhlenbeck Transition Kernel, Forward Fokker--Planck Solution, and Forward SDE

Formalization in Lean 4 under standard Lean axioms of the Ornstein--Uhlenbeck transition kernel
and density, the forward Fokker--Planck evolution $\partial_t \rho = L^*[\rho]$, the forward
Ornstein--Uhlenbeck SDE $\mathrm{d}X_t = -X_t\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}B_t$ and its
integrating-factor representation on `MultiWienerSpace (Fin d)`, the Kolmogorov backward equation,
the Feynman--Kac equation, and the standard Gaussian stationary equilibrium from
`reverse_diff.tex`.

## Main declarations

* `Papers.arxiv_2501_17054.ouVariance`,
  `Papers.arxiv_2501_17054.ouTransitionDensity`,
  `Papers.arxiv_2501_17054.ouEuclideanKernelMeasure_eq_multivariateGaussian`,
  `Papers.arxiv_2501_17054.ouTransitionKernel`,
  `Papers.arxiv_2501_17054.ouTransitionKernel_comp`,
  `Papers.arxiv_2501_17054.ouTransitionDensity_chapmanKolmogorov`.
* `Papers.arxiv_2501_17054.eucGrad_ouTransitionDensity`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouTransitionDensity`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouTransitionDensity_backward`.
* `Papers.arxiv_2501_17054.ouForwardMeasure`,
  `Papers.arxiv_2501_17054.ouForwardDensity`,
  `Papers.arxiv_2501_17054.ouWeightedIntegral`,
  `Papers.arxiv_2501_17054.ouJointLaw`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouWeightedIntegral`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouForwardDensity`,
  `Papers.arxiv_2501_17054.tendsto_integral_ouForwardMeasure_zero`,
  `Papers.arxiv_2501_17054.tendsto_ouForwardDensity_zero`.
* `Papers.arxiv_2501_17054.multiWienerVec`,
  `Papers.arxiv_2501_17054.ouPathwiseProcess`,
  `Papers.arxiv_2501_17054.ouItoCoord`,
  `Papers.arxiv_2501_17054.ouItoProcess`,
  `Papers.arxiv_2501_17054.hasLaw_ouPathwiseProcess`,
  `Papers.arxiv_2501_17054.hasLaw_ouItoProcess`.
* `Papers.arxiv_2501_17054.ouBackwardSol`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouBackwardSol`,
  `Papers.arxiv_2501_17054.ouFeynmanKacSol`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouFeynmanKacSol`.
* `Papers.arxiv_2501_17054.ouForwardMeasure_stdGaussian`,
  `Papers.arxiv_2501_17054.ouForwardDensity_stdGaussian`,
  `reverseFokkerPlanckOp_ouForwardDensity_dirac_multivariateGaussianPDFReal_zero_one_ne`,
  `Papers.arxiv_2501_17054.tendsto_charFun_ouForwardMeasure_atTop`,
  `Papers.arxiv_2501_17054.tendsto_ouForwardDensity_atTop`.

## Source correspondence

`reverse_diff.tex`:
*  (`\eqref{eq:forward_PDE}`): `ouForwardMeasure`, `ouForwardDensity`,
  `hasDerivAt_ouForwardDensity`, `tendsto_ouForwardDensity_zero`.
* :
  * `\eqref{eq:SDE}`--`\eqref{eq:sol_OU}`: `ouPathwiseProcess`, `ouItoCoord`, `ouItoProcess`,
    `isMultiLocalItoProcess_ouItoCoord`, `hasLaw_ouPathwiseProcess`, `hasLaw_ouItoProcess`.
  * `\eqref{eq:u}`--`\eqref{eq:kolmo_backward}`: `ouBackwardSol`, `hasDerivAt_ouBackwardSol`.
  * `\eqref{eq:v}`--`\eqref{eq:Feynmann_Kac}`: `ouFeynmanKacSol`, `hasDerivAt_ouFeynmanKacSol`.
  * `\eqref{eq:joint_law}`, `\eqref{eq:joint_law_at_0}`: `ouJointLaw`.
*  (`\eqref{eq:explicit_q_y_T_x_0}`): `ouTransitionDensity`,
  `ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity`.
*  (`\eqref{eq:grad_rho}`): `eucGrad_ouTransitionDensity`.

## Formalization Notes

None.
-/
