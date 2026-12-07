# The Surprising Agreement Between Convex Optimization Theory and Learning-Rate Scheduling for Large Model Training

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from `arXiv:2501.18965v2` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Surprising Agreement Between Convex Optimization Theory and Learning-Rate Scheduling for Large Model Training*
- **Author(s)**: Fabian Schaipp, Alexander Hägele, Adrien Taylor, Umut Şimşekli, Francis Bach
- **Copyright**: Copyright © 2025 Fabian Schaipp, Alexander Hägele, Adrien Taylor, Umut Şimşekli, Francis Bach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18965 (`arXiv:2501.18965v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, assumption, lemma, theorem, corollary, and analytical schedule
derivation in the compiled TeX source (`paper.tex` and `appendix.tex` of `arXiv:2501.18965v2`) is
formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Schedules and bound functionals** (Sections 1, 3, 4.1, 5.1, 5.2; Appendices A, B.2, B.3, B.5,
  D):
  auxiliary Lemmas D.1, D.2, and D.3, all schedules defined in the paper (`constSchedule`,
  `wsdSchedule`, `linearDecaySchedule`, `cosineSchedule`, `cosineScaledSchedule`, `cooldownFraction`,
  `invSqrtSchedule`, `oneSubSqrtSchedule`, `extendedWsdSchedule`), bound functionals
  $\mathcal{T}_1, \mathcal{T}_2, \gamma^\star, \Omega_t, \Omega_t^{\mathrm{ablation}}$ with AM-GM
  `IsMinOn` minimization and uniqueness on $(0, \infty)$, exact constant-schedule closed forms,
  multiplicative $(D, G)$-invariance of optimal base learning-rate transfer across schedules
  (Section 5.2), the empirical surrogate sweep minimizer and uniqueness (Appendix B.5), and the
  Chinchilla scaling-law inversions (Appendix B.5).
- **Stochastic convex optimization and last-iterate SGD bounds** (Sections 1 & 3, Appendices A & E):
  the expected objective $f(x) := \mathbb{E}_s[f(x, s)]$ on $\mathbb{R}^d$
  (`EuclideanSpace ℝ (Fin d)`), samplewise Fréchet subdifferentials
  `sampleSubdiff` (defined via `VariationalAnalysis.frechetSubdiff` and matching
  `Optimization.hilbertSubdiff` under `(A1)` while distinguished on nonconvex objectives),
  Assumptions `(A1)`–`(A3)`, Remark 3.2 derivation of `(A3)` from uniform samplewise
  $G$-Lipschitzness (`paper.tex:236-238`), the Fubini independence expectation bridge, Lemma E.1, Remark E.3(ii) terminal-weight independence
  (`general_last_iterate_bound_terminal_indep`), Theorem E.2 (`\label{thm:general}`, together with
  strict-inequality witness `general_last_iterate_eq_counterexample`), Theorem 3.1, Corollary 3.3, the anytime upper-bound
  curve $\Omega_t$, the constant-schedule rate $\frac{DG}{\sqrt{T}}\sqrt{1 + H_{T-1}}$, the
  ablation min-suboptimality bound Theorem A.1, and non-smooth
  convex $\ell_\infty$-norm regression witnesses (Section 4.3 / Appendix B.1), including genuine
  stochastic `Measure.pi` trajectories over `Fin T → Bool`.
- **Suboptimality bound for the `wsd` (warmup-stable-decay) schedule** (Section 3.2 & Appendix G):
  Theorem 3.4 (`\label{thm:wsd-bound-shortened}`, `wsd_last_iterate_bound_shortened`) and its full
  version Theorem G.1 (`\label{thm:wsd-bound}`, `wsd_last_iterate_bound`) for all $1 \le T_0 < T$,
  all intermediate tail-sum and ratio identities for $\Lambda_1$–$\Lambda_4$ and
  $\Omega_1, \Omega_2, \Omega_3$, the $o(1)$ vanishing asymptotics of $\Lambda_4$ as $T \to \infty$
  (`realHarmonic_div_tendsto_zero`, `wsdLambda4_tendsto_zero_of_sub_tendsto`,
  `wsdLambda4_tendsto_zero_fixed`, `wsdLambda4_tendsto_zero_proportional`) and proportional-cooldown
  asymptotics (`wsdLambda3_proportional_tendsto`, `wsd_last_iterate_bound_proportional_log`), the
  exact closed form and Appendix G Defazio comparison for linear decay ($T_0 = 1$), the
  logarithmic-in-$T$-free cooldown bound on $\Lambda_2$ via Lemma D.3, and both deterministic and genuine stochastic `Measure.pi`
  `WSD` witnesses.
- **Stochastic mirror descent analysis** (Appendix F):
  arbitrary vector norms `NormedSpace.IsNorm N` on `Seminorm ℝ (EuclideanSpace ℝ (Fin d))` and
  dual norms `NormedSpace.dualSeminorm N` ($\|x\|_* := \sup_{N(z) \le 1} \langle x, z \rangle$) on
  $\mathbb{R}^d$ via `PaperLib.Analysis.RegularNorm.Basic`, Young's inequality
  (`inner_smul_le_strong_convex_young`), $\mu$-strongly convex $C^1$ mirror potentials
  (`IsStronglyConvexMirrorMap`) and Bregman divergences $B_\psi$ defined via
  `Optimization.subgradBregmanDiv` with the quadratic lower bound derived as a theorem and the
  three-point identity
  (`\eqref{eqn:bregman-three-point}`), Fermat first-order optimality for the mirror descent update
  (`\eqref{eqn:mirror-update}`, `\eqref{eqn:mirror-opt-cond}`), Lemma F.1, Theorem F.2, Euclidean
  specialization recovering Theorem E.2, and a genuine non-Euclidean anisotropic stochastic
  `Measure.pi` witness in dimension $d + 2 \ge 2$.

Numerical simulations, semidefinite-programming PEP solver plots (Section 4.3 / Appendix B.4),
empirical `Llama`-style transformer runs on `SlimPajama` / `OpenWebText2` and `ResNet50` runs on
`Imagenet` (Section 5, Appendices B.5 & C.1–C.2), and PyTorch projected-gradient schedule
optimization experiments (Appendix C.3) are empirical components outside deductive formalization.

## Formalization Notes

- **Appendix F, Theorem F.2 (`appendix.tex:582-590`,
  `arXiv:2501.18965v2`)**: The displayed formula on `appendix.tex:587` prints an equality sign `=`
  in place of the upper-bound inequality `\le`, whereas the surrounding text (`appendix.tex:542`,
  `appendix.tex:580`, describing Theorem F.2 as a last-iterate upper bound extending Theorem E.2
  via Lemma F.1) establishes the upper bound `\le`. For the Euclidean norm $N(z) = \|z\|_2$ and
  mirror potential $\psi(z) = \frac{1}{2}\|z\|_2^2$ ($\mu = 1$) on $\mathbb{R}^{d+1}$ with
  $f(z, s) = 0$, $g_t = 0$, $T = 1$, $\eta_1 = 1$, $x_1 = e_0$, and $x_\star = 0$, all standing and
  local hypotheses of Theorem F.2 hold while the left-hand side equals $0$ and the right-hand side
  equals $1/2 \ne 0$ (formalized under standard Lean axioms in
  `Papers.arxiv_2501_18965.mirror_general_last_iterate_eq_counterexample`). The intended upper
  bound `\le` is proved in `Papers.arxiv_2501_18965.mirror_general_last_iterate_bound`, together
  with its Euclidean specialization
  `Papers.arxiv_2501_18965.mirror_general_last_iterate_bound_euclidean` and anisotropic stochastic
  non-vacuity witness `Papers.arxiv_2501_18965.exists_anisotropic_stochastic_mirrorDescent_witness`.

## Module Structure

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2501_18965/Schedules.lean` | Sections 1, 3.2, 4.1, 5.1, 5.2; Appendices B.2, B.3, D | Auxiliary Lemmas D.1 (`qt_equality`), D.2 (`summation_identities`), and D.3 (`bound_harmonic_number`); all learning-rate schedules |
| `Papers/arxiv_2501_18965/BoundFunctionals.lean` | Sections 3, 5.2; Appendices A, B.5 | Bound functionals $\mathcal{T}_1, \mathcal{T}_2, \gamma^\star, \Omega_t, \Omega_t^{\mathrm{ablation}}$ and AM-GM `IsMinOn` uniqueness; constant-schedule closed forms; $(D, G)$-transfer invariance; surrogate curve minimizer and Chinchilla inversions |
| `Papers/arxiv_2501_18965/Defs.lean` | Sections 1, 3 | Expected objective, Fréchet `sampleSubdiff`, `(A1)` `IsSampleConvex`, `IsMeasurableWrtIterate`, `(A2)` SGD trajectories, `(A3)` `HasGradNormSqBound`, and Remark 3.2 Lipschitz-to-`(A3)` derivation (`hasGradNormSqBound_of_lipschitz`) |
| `Papers/arxiv_2501_18965/StochasticSetup.lean` | Sections 1, 3, 4.3; Appendices B.1, E | Fubini independence expectation bridge, Lemma E.1 (`basic_ineq*`), Remark E.3(ii) modified terminal inequality, non-smooth convex $\ell_\infty$ regression model, and deterministic + `Measure.pi` stochastic witnesses |
| `Papers/arxiv_2501_18965/SGDConvergence.lean` | Section 3; Appendices A, E | Theorem E.2 (`general_last_iterate_bound`), Remark E.3(i)–(ii), Theorem 3.1 (`convex_last_iterate_bound`), Corollary 3.3, constant-schedule rate, Theorem A.1 (`standard_min_rate_*`), and joint $\ell_\infty$ witnesses |
| `Papers/arxiv_2501_18965/WSDSums.lean` | Section 3.2; Appendix G | Schedule terms $\Lambda_1$–$\Lambda_4$, closed-form `WSD` tail sums and sums of squares, $\Omega_1$–$\Omega_3$ bounds, `termT2_wsdSchedule_le`, linear-decay ($T_0 = 1$) exact and Defazio comparison bounds, and `o(1)` / proportional-cooldown asymptotics |
| `Papers/arxiv_2501_18965/WSDBound.lean` | Section 3.2; Appendix G | Theorem 3.4 (`wsd_last_iterate_bound_shortened`), Theorem G.1 (`wsd_last_iterate_bound`), proportional-cooldown bound, linear-decay last-iterate bounds, log-free cooldown bound (`wsdLambda2_le_one_add_log_ratio`), and deterministic + `Measure.pi` stochastic `WSD` witnesses |
| `Papers/arxiv_2501_18965/MirrorDefs.lean` | Appendix F | Definite seminorms (`NormedSpace.IsNorm`) and dual norms (`NormedSpace.dualSeminorm`), Bregman divergence (`Optimization.subgradBregmanDiv`) and three-point identity, $C^1$ strongly convex mirror maps (`IsStronglyConvexMirrorMap`), quadratic lower bound, Fermat optimality, and `IsMirrorDescentTrajectory` |
| `Papers/arxiv_2501_18965/MirrorDescent.lean` | Appendix F | Lemma F.1 (`mirror_basic_ineq*`), Theorem F.2 (`mirror_general_last_iterate_bound`), Euclidean recovery, Theorem F.2 equality counterexample, and non-Euclidean anisotropic `Measure.pi` witness |
| `Papers/arxiv_2501_18965.lean` | All | Top-level umbrella module publicly re-exporting all 9 leaf modules |
