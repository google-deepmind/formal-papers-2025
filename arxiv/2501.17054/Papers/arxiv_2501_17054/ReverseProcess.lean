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

public import Papers.arxiv_2501_17054.ReverseProcess.CevVAndPDE
public import Papers.arxiv_2501_17054.ReverseProcess.DoobTimeReversal
public import Papers.arxiv_2501_17054.ReverseProcess.KernelsAndPastFuture
public import Papers.arxiv_2501_17054.ReverseProcess.GeneratedSupportAndDirac

/-!
# Reverse Ornstein--Uhlenbeck Process, Time-Reversal Duality, and Support Containment

Formalization in Lean 4 under standard Lean axioms of Sections 2.2.2 and 3 of
`reverse_diff.tex`:

* `Papers.arxiv_2501_17054.ReverseProcess.CevVAndPDE`: reverse terminal expectation `ouCevV`
  (Eq. (2.21)--Eq. (2.22)), conditional expectation identification,
  spatial $C^2$ regularity, Kolmogorov backward PDE (Proposition 2.1, Eq. (2.25)),
  and terminal convergence as $s \to T_*^-$.
* `Papers.arxiv_2501_17054.ReverseProcess.DoobTimeReversal`: detailed balance of the OU
  transition density wrt the standard Gaussian equilibrium, `ProbabilityTheory.DoobTimeReversal`
  semigroup duality (`ouTwoParamCylinderExpectation_eq`), reverse Fokker--Planck product identity
  (`reverseFokkerPlanckOp_mul_eq`), and reverse Fokker--Planck PDE $\partial_s q = R^*[q, s]$
  (Eq. (2.36), `hasDerivAt_ouReverseDensityFromRatio`).
* `Papers.arxiv_2501_17054.ReverseProcess.KernelsAndPastFuture`: backward and reverse-time
  Markov transition kernels (`ouBackwardCondKernel`, `ouReverseKernel`), non-tautological swapped
  joint-law disintegration, time-homogeneity vs. non-homogeneity witness (Remark 2, lines 502--508),
  and past--future duality (Theorem 1, Eq. (3.4),
  `past_future_duality`).
* `Papers.arxiv_2501_17054.ReverseProcess.GeneratedSupportAndDirac`: terminal reverse transition
  kernel (Corollary 3.1 / Eq. (3.13), Eq. (3.18)), generated terminal law
  (Corollary 3.2, Eq. (3.19)), exact recovery at $q_0 = \mu_{T_*}$, large-$T_*$
  convergence $q(y, T_*) \to \rho_0(y)$, support containment $\mathrm{Supp}(q(\cdot, T_*)) \subseteq
  \mathrm{Supp}(\rho_0)$ (Corollary 3.3, Eq. (3.21)), and empirical Dirac mixture
  weights (Eq. (3.22)).
-/
