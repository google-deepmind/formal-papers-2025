module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewook J. Suh, Shiqian Ma, "An Adaptive
   and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization",
   arXiv:2505.11670, https://arxiv.org/abs/2505.11670v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11670.Smoothness
public import Papers.arxiv_2505_11670.AdaNAGWeights
public import Papers.arxiv_2505_11670.AdaNAG
public import Papers.arxiv_2505_11670.AdaNAGSimple
public import Papers.arxiv_2505_11670.AdaNAGSimpleRates
public import Papers.arxiv_2505_11670.AdaNAGLocal
public import Papers.arxiv_2505_11670.AdaNAGLocalRates
public import Papers.arxiv_2505_11670.AdaGD
public import Papers.arxiv_2505_11670.AdaNAGG
public import Papers.arxiv_2505_11670.AdaNAGGParams
public import Papers.arxiv_2505_11670.CounterexamplesAdaNAGGD
public import Papers.arxiv_2505_11670.Counterexamples

/-!
# An Adaptive and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization

Entry point exporting all Lean 4 modules formalizing Jaewook J. Suh and Shiqian Ma,
*"An Adaptive and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization"*
(`arXiv:2505.11670v1`, licensed under CC BY 4.0):

* `Smoothness`: local smoothness Bregman inequality (`lemma:local_smoothness`), quotient
  curvature bounds (`cor:L_k_bound`, including `exists_stepLipEst_le_of_isCompact`), and initial
  step-size guess `L_0` (`eq:initial_guess`).
* `AdaNAGWeights`: `thetaSeq`, `alphaSeq`, `alphaTilde0`, `adaNAGConst`, `adaNAGR0`, and
  `barEpsilon`.
* `AdaNAG`: `Alg:AdaNAG`, `adaNAGConstTight`, Lyapunov analysis (`lemma:lyapunov_analysis`,
  `lemma:lyapunov_analysis_k0`), step-size bounds (`lemma:stepsize_lowerbound`,
  `lemma:stepsize_lowerbound_L_smooth`), gradient-norm bounds (`prop:adanag_gradient_norm`),
  and repaired `thm:main_tight` (`adaNAG_main_tight_exact`, `adaNAG_main_tight_rounded`).
* `AdaNAGSimple` & `AdaNAGSimpleRates`: Simple AdaNAG (`Alg:AdaNAG-S`), repaired
  `thm:main_simple` (`28.5` / `2407`, conditional `24` from step 2, `k = 150` counterexample),
  and genuine-carrier disproofs of literal `alg:AdaNAG-S` lines 41 and 55.
* `AdaNAGLocal` & `AdaNAGLocalRates`: Relaxed AdaNAG, iterate boundedness
  (`prop:adanag_boundedness_locally`, `prop:adanag_boundedness`), and locally smooth convergence
  (`prop:adanag_local_smooth`, `thm:adanag_local_smooth`).
* `AdaGD`: `alg:AdaGD`, Lyapunov analysis, step-size lower bounds, repaired `thm:gd`,
  pointwise iterate convergence via `quasi_fejer_additive`, `cor:adagd_1/k_rate`, and
  `AdaGD^1`, `AdaGD^{1/2}`, `AdaGD^0`.
* `AdaNAGG` & `AdaNAGGParams`: `alg:AdaNAG-G`, repaired `thm:adanag_g`, asymptotic step-size
  lower bound (`lemma:asymptotic_lower_bound_step_size`), `prop:ananaga_g_p`,
  `cor:adanag_12` (`AdaNAG-G_{12}`), and `cor:adanag_half` (`AdaNAG-G_{sqrt}`).
* `CounterexamplesAdaNAGGD` & `Counterexamples`: genuine-carrier counterexamples on `ℝ` and
  `EuclideanSpace ℝ (Fin 2)` for source discrepancies (`README.md#formalization-notes`) and a joint
  intended-domain
  non-vacuity witness (`joint_intended_domain_nonvacuity`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`. Section 7 (Python numerical experiments) and Section 8
(conclusion) of `arXiv:2505.11670v1` contain no formalizable mathematical theorems.
-/
