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

public import Papers.arxiv_2501_17054.ExplicitAndDiscrete.ConditionalOrigin
public import Papers.arxiv_2501_17054.ExplicitAndDiscrete.StiffRelaxation
public import Papers.arxiv_2501_17054.ExplicitAndDiscrete.DiracExplicitAndW2
public import Papers.arxiv_2501_17054.ExplicitAndDiscrete.DiscreteAndAppendix

/-!
# Explicit Solutions, Conditional-Origin Drift, Stiff Relaxation, and Discrete Schemes

Formalization in Lean 4 under standard Lean axioms of Sections 4.1--4.3
and Appendix A of
`reverse_diff.tex`:

* `Papers.arxiv_2501_17054.ExplicitAndDiscrete.ConditionalOrigin`: conditional origin
  expectation `ouExpectedOrigin`, gradient/score formula (`eucGrad_log_ouForwardDensity_eq`),
  reverse drift representations (`ouReverseDrift_eq_tanh_cosh`, `ouReverseDrift_eq_tanh_half_csch`),
  and large-time / near-zero asymptotics (`tendsto_reverseDriftOfOrigin_atTop`,
  `tendsto_reverseDriftOfOrigin_sub_inv_mul`).
* `Papers.arxiv_2501_17054.ExplicitAndDiscrete.StiffRelaxation`: multi-Brownian Gaussian Itô
  integral law (`hasLaw_itoIntegral_vec`), smooth time-to-go regularization (`smoothClampRem`),
  exact Itô SDE solution and Gaussian law for the stiff-relaxation SDE
  (`isMultiLocalItoProcess_stiffRelaxationCoord`, `hasLaw_stiffRelaxationNoise`), and
  counterexample to the un-corrected linear-mean formula printed on line 751
  (`stiffRelaxation_paper_formula_ne_of_ne`).
* `Papers.arxiv_2501_17054.ExplicitAndDiscrete.DiracExplicitAndW2`: exact explicit solution of
  the $\rho_0 = \delta_{x_0}$ reverse SDE (`isMultiLocalItoProcess_ouReverseDiracCoord`,
  `hasLaw_ouReverseDiracNoise`, `hasLaw_ouReverseDiracProcess`), time-reversal preservation
  (`ouReverseDiracLaw_ouForwardMeasure_dirac`), exact $W_2^2$ identity
  (`wassersteinEDist_sq_ouReverseDiracLaw_dirac`), and $W_2 \to 0$ convergence as $s \to T_*$
  (`tendsto_wassersteinEDist_ouReverseDiracLaw`).
* `Papers.arxiv_2501_17054.ExplicitAndDiscrete.DiscreteAndAppendix`: Euler--Maruyama step
  (`ouReverseEulerStep`, `hasLaw_ouReverseEulerStep`) and $\sqrt{2}$ noise-coefficient erratum
  witness (`ouReverseEulerStepPaperRaw_variance_mismatch`), frozen-$\overline{\mathbf{x}}_0$
  linear SDE discretization (`ouReverseLinearSDEStep`, `hasLaw_ouReverseLinearSDEStep`), Stable
  Diffusion equivalence (Proposition `\eqref{eq:stable_diffusion}`--`\eqref{eq:sig_n}`,
  `ouReverseStableDiffStep_eq_stableDiffusion`), Lemma `\ref{lem:product_gauss}`
  (`multivariateGaussianPDFReal_mul_eq`, `bayesPosterior_mul_multivariateGaussian_eq`), and
  Appendix A Markov Bayes derivation (`ouTransitionDensity_bayes_ratio_eq`,
  `ouMarkovTwoStep_condLaw_eq`).
-/
