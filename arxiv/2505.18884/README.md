# LORE: Lagrangian-Optimized Robust Embeddings for Visual Encoders

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below document all statement adjustments and minor preprint discrepancies identified
while formalizing *LORE: Lagrangian-Optimized Robust Embeddings for Visual Encoders*
(`arXiv:2505.18884v2`), together with Lean 4 counterexamples satisfying all standing assumptions
of the preprint and the corresponding formalized theorems.

---

### 1. Omission of the First-Argument Lipschitz Constant $L_d$ in Theorem 6.2

- **Compiled source location (`arXiv:2505.18884v2`)**: `sec/experiment.tex:163-187`
  (Assumption 6.1 and Theorem 6.2), and `sec/appendix.tex:46-54` (Appendix A).
- **Note**: Assumption 6.1 assumes only that $d(\cdot, c)$ is $L_d$-Lipschitz in its first
  argument (`|d(u_1, c) - d(u_2, c)| \le L_d \|u_1 - u_2\|`) for some constant $L_d$. However,
  Theorem 6.2 states
  $$0 \le R_\rho - R \le \sqrt{k}(L_\rho^* + L')\varepsilon + \|\phi_\rho^* - \phi^*\|,$$
  omitting the factor $L_d$ (while `sec/appendix.tex:54` notes that $L_d = 1$ was set "for
  brevity" and that in general the constant must be carried through the analysis). When $L_d > 1$,
  scaling $d$ scales $R_\rho - R$ by $L_d$ while leaving the right-hand side unchanged, so the
  stated bound fails.
- **Lean counterexample**: `Papers.arxiv_2505_18884.not_suboptimality_without_Ld` in
  [`Suboptimality.lean`](Papers/arxiv_2505_18884/Suboptimality.lean). On $\mathbb{R}$ ($k = 1$) with $\Delta = \ell_\infty(1)$
  ($\varepsilon = 1$), $\mu = \delta_0$, $d(u, c) = 2|u - c|$ (nonnegative metric with $L_d = 2$),
  $\phi_0(x) = 10x_0$, $m(x) = 1$, $\rho = 1$, and $H = \{\phi^*, \phi_\rho^*\}$ where
  $\phi^*(x) = 2$ ($L' = 0$) and $\phi_\rho^*(x) = \phi_0(x)$ ($L_\rho^* = 10$), we obtain
  $R_\rho = 20$, $R = 4$, and $\mathbb{E}[\|\phi_\rho^* - \phi^*\|] = 2$, so
  $$R_\rho - R = 16 > 12 = \sqrt{1}(10 + 0)\cdot 1 + 2.$$
- **Formalized statement**: `Papers.arxiv_2505_18884.suboptimality_repaired` and
  `Papers.arxiv_2505_18884.suboptimality_optVal_repaired` in
  [`Suboptimality.lean`](Papers/arxiv_2505_18884/Suboptimality.lean) prove the sharp bound with explicit $L_d$:
  $$0 \le R_\rho - R \le L_d \left(\sqrt{k}(L_\rho^* + L')\varepsilon + \mathbb{E}[\|\phi_\rho^* - \phi^*\|]\right),$$
  and `suboptimality_unit_lipschitz` records the $L_d = 1$ case matching the literal display.

---

### 2. Appendix B Parametrization Gap, Strong Duality Scope, and Uniform Residual Bound

- **Compiled source location (`arXiv:2505.18884v2`)**: `sec/appendix.tex:271-351` (Appendix B).
- **Discrepancies and adjustments**:
  1. At `sec/appendix.tex:309-312`, the proof asserts that since $g^*$ is strictly feasible for
     the relaxed constraint, complementary slackness implies $\tilde\lambda^*(x) = 0$ almost
     everywhere (conflating strict feasibility of $g^*$ for the original/relaxed constraint with
     strict feasibility for the tightened constraint), allowing $-\eta\,\mathbb{E}[\tilde\lambda^*(x)]$
     in `sec/appendix.tex:306` to be dropped to yield $d^* \ge \tilde p^*$ and
     $d^* \ge p^* - L\sqrt{k}\varepsilon - \eta$. In fact, complementary slackness concerns the
     constraint $d(g^*(x), \phi_0(x)) \le \rho m(x) - \eta$ at the tightened primal minimizer
     $g^*$, where the constraint is typically active (`d(g^*(x), \phi_0(x)) = \rho m(x) - \eta`),
     so $\tilde\lambda^*(x)$ can be strictly positive even when $\phi_0$ satisfies Slater's
     condition strictly everywhere. Moreover, $d^*$ need not satisfy $d^* \ge \tilde p^*$.
  2. At `sec/appendix.tex:314-338`, the proximity step reuses the $L_d = 1$ version of Appendix A
     and derives clean feasibility of $\phi_{\tilde\theta^*}$ from $\|g^* - \phi_{\tilde\theta^*}\| < \eta$
     without carrying $L_d$ into either the feasibility check ($L_d \|g^*(x) - \phi_{\tilde\theta^*}(x)\| \le \eta$)
     or the adversarial loss stability bound.
  3. For general probability measures $\mu$ over `EuclideanSpace ℝ (Fin k)`,
     `parametrization_gap_repaired` takes strong duality `htildeStrong` of the convexified
     tightened program as an explicit hypothesis (since an infinite-dimensional $L^\infty$
     Slater multiplier need not admit an $L^1(\mu)$ function density without additional
     structure). Whenever $\mu$ is finitely supported (`∃ S : Finset X, μ (S : Set X)ᶜ = 0`),
     `finite_support_slater_strong_duality` proves Slater strong duality and an explicit
     $L^1(\mu)$ multiplier bound unconditionally, and `parametrization_gap_finite_support`
     discharges `htildeStrong` directly.
  4. At `sec/appendix.tex:343-351`, the dual parametrization error bound claims that $L^1(\mu)$
     approximation within $\xi$ incurs error $O(\xi)$. `dualOptVal_sub_paramDualOptVal_le`
     makes explicit the required uniform a.e. residual bound
     $|d(\phi(x), \phi_0(x)) - \rho m(x)| \le M$ across $\phi \in \mathcal{H}$, yielding error
     at most $M \xi$.
- **Lean counterexamples**: in [`ParametrizationWitnesses.lean`](Papers/arxiv_2505_18884/ParametrizationWitnesses.lean),
  we construct a 1D model on $\mathbb{R}$ ($k = 1$) with $\mu = \delta_0$, $\Delta = \ell_\infty(1)$
  ($\varepsilon = 1$), $d(u, c) = |u - c|$ ($L_d = 1$), $\phi_0(x) = 1 + 100\|x\|$,
  $m(x) = \|\phi_0(x)\|^2$, $\rho = 99/100$, $\eta = 1/10$, and
  $H = \{\phi_a : a \in [0, 4/5]\} \cup \{\phi_1\}$ where $\phi_a(x) = (1 + a) + 100(1 - a)\|x\|$.
  Here $\phi_0 \in H$, Slater's condition holds strictly for all $x$, and every
  $g \in \mathrm{conv}(H)$ has an $\eta$-close member in $H$ (`erratum_approx_hypothesis_holds`),
  yet:
  - `erratum_complementary_slackness_nonzero`: strong duality holds for the tightened convex
    program at $g^* = \phi_{89/100}$, a dual optimizer $\tilde\lambda^* \ge 0$ exists, and every
    such dual optimizer satisfies $\tilde\lambda^*(0) = 99 \ne 0$ and $\mathbb{E}[\tilde\lambda^*] = 99 > 0$;
  - `erratum_dual_lt_tildePrimal`: $d^* = 199/100 < 1189/100 = \tilde p^*$;
  - `erratum_robey_bound_missing_dual_norm`: for $g^* = \phi_{89/100}$ and its feasible
    approximator $\tilde\phi = \phi_{4/5} \in H$ (with $\|g^* - \tilde\phi\| = 9/100 < 1/10$
    a.e. and Lipschitz constant $L = 9$),
    $$d^* = \frac{199}{100} < \frac{104}{5} - 9\sqrt{1}\cdot 1 - \frac{1}{10} = p^* - L\sqrt{k}\varepsilon - \eta,$$
    whereas restoring the dual penalty gives exact equality
    $\tilde p^* - \eta\,\mathbb{E}[\tilde\lambda^*] = 1189/100 - 99/10 = 199/100 = d^*$.
- **Formalized statements**: `Papers.arxiv_2505_18884.parametrization_gap_repaired`,
  `parametrization_gap_unit_lipschitz`, and `parametrization_gap_finite_support` in
  [`ParametrizationGap.lean`](Papers/arxiv_2505_18884/ParametrizationGap.lean) retain both $L_d$
  (with a.e. slack $L_d \|g^*(x) - \tilde\phi(x)\| \le \eta$) and the multiplier term
  $-\eta\,\mathbb{E}[\tilde\lambda^*(x)]$, proving
  $$p^* - L_d\left(\sqrt{k}\,L\,\varepsilon + \mathbb{E}[\|g^* - \tilde\phi\|]\right) - \eta\,\mathbb{E}[\tilde\lambda^*] \le d^*,$$
  and `exists_parametrization_gap_witness` verifies on a non-singleton two-point measure on
  $\mathbb{R}^2$ ($k = 2$, $\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_{e_1}$) that all
  hypotheses of both `parametrization_gap_repaired` and `parametrization_gap_finite_support`
  as well as $d^* > 0$ hold jointly.

---

### 3. Appendix E Rademacher Complexity Notation and Regularity Hypotheses

- **Compiled source location (`arXiv:2505.18884v2`)**: `sec/appendix.tex:581-592` (Theorem E.1).
- **Note**: Theorem E.1 states the $1 - 2\delta$ two-sided bound
  $2\mathfrak{R}_n(\mathcal{L}_{\mathcal{H}}) + B\sqrt{\log(1/\delta)/(2n)}$ using the
  population Rademacher complexity symbol $\mathfrak{R}_n(\mathcal{L}_{\mathcal{H}})$ and the
  single-McDiarmid constant $B$, while prose at `sec/appendix.tex:591` calls
  $\mathfrak{R}_n(\mathcal{L}_{\mathcal{H}})$ "empirical".
  `generalization_gap_adversarial` and `generalization_gap_adversarial_pointwise` in
  [`GeneralizationCosine.lean`](Papers/arxiv_2505_18884/GeneralizationCosine.lean) formalize
  $\mathfrak{R}_n(\mathcal{L}_{\mathcal{H}})$ as `populationRademacherComplexity`, matching the
  formula and notation, with explicit `Measurable`, `HasCountablePointwiseDense`,
  `‖φ₀ z‖ ≤ K` (applied at `sec/appendix.tex:584`), and `Δ = lInfBall k ε` (`0 ≤ ε`) hypotheses.

---

### 4. Appendix F Nondegeneracy and Appendix J.7 Supervised KL-Entropy Formulation

- **Compiled source location (`arXiv:2505.18884v2`)**: `sec/appendix.tex:627-646` (Assumption F.1,
  Proposition F.2) and `sec/appendix.tex:1280-1292` (Appendix J.7).
- **Note**:
  1. In [`GeneralizationCosine.lean`](Papers/arxiv_2505_18884/GeneralizationCosine.lean),
     `cosine_similarity_deviation` (and `cosine_similarity_deviation_encoder`) adds the
     implicitly assumed nondegeneracy `u ≠ 0` (`φ₀ x ≠ 0`) needed both for $S_C(u, v) =
     v^T u / (\|v\|\|u\|)$ to be defined without zero-division and to conclude `u_hat ≠ 0`.
  2. In [`Basic.lean`](Papers/arxiv_2505_18884/Basic.lean), `supervisedKLLagrangian` takes an
     already label-marginalized loss `supLoss : (X → PMF C) → X → ℝ` over `Measure X`, while
     `supervisedKLJointLagrangian` retains the explicit label `y : L` over `(x, y) ~ μ` on
     `Measure (X × L)` as in `sec/appendix.tex:1291`. To avoid both `ENNReal.ofReal` negative
     clamping on $\rho$ and `ENNReal.toReal ⊤ = 0` totalization on predictors with
     $D_{\mathrm{KL}} = +\infty$, `klFidelityClass` and `supervisedKLFidelityClass` compare
     `(InformationTheory.klDiv ... : EReal) ≤ ((ρ * klEntropyMargin p₀ _ : ℝ) : EReal)` (so
     `ref_mem_klFidelityClass` and `ref_mem_supervisedKLFidelityClass` require `0 ≤ ρ`), and
     `supervisedKLLagrangian`, `supervisedKLJointLagrangian`, `supervisedKLPrimalOptVal`,
     `supervisedKLDualEval`, and `supervisedKLDualOptVal` are formulated in `EReal` using the
     Lebesgue integral of the `ℝ≥0∞`-valued KL penalty (`supervisedKLDualOptVal_le_primalOptVal`).

## Source & Attribution

- **Title**: *LORE: Lagrangian-Optimized Robust Embeddings for Visual Encoders*
- **Author(s)**: Borna Khodabandeh, Amirabbas Afzali, Amirhossein Afsharrad, Seyed Shahabeddin Mousavi, Sanjay Lall, Sajjad Amini, Seyed-Mohsen Moosavi-Dezfooli
- **Copyright**: Copyright © 2025 Borna Khodabandeh, Amirabbas Afzali, Amirhossein Afsharrad, Seyed Shahabeddin Mousavi, Sanjay Lall, Sajjad Amini, Seyed-Mohsen Moosavi-Dezfooli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.18884 (`arXiv:2505.18884v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Covered

All definitions, lemmas, and theorems in this formalization are verified in Lean 4 inside
`namespace Papers.arxiv_2505_18884` strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), using canonical shared carriers from `Mathlib` and
`PaperLib` (`EuclideanSpace ℝ (Fin k)`, `InnerProductGeometry.angle`,
`MeasureTheory.Measure`, `InformationTheory.klDiv`, `InformationTheory.pmfShannonEntropyReal`,
and Rademacher / conic separation / minimax results).

- **Covered mathematical content**: the core constrained adversarial fine-tuning framework
  (`sec/preliminary.tex`, `sec/method.tex`, `sec/experiment.tex`: Eq. (2), Eq. (5), Eq. (6),
  Eq. (7), Eq. (8)), the suboptimality gap and $\rho$-monotonicity bounds (Assumption 6.1,
  Theorem 6.2, and Appendix A), Lagrangian duality and parametrization gap analysis (Appendix B,
  Assumption B.1), the adversarial Rademacher generalization gap theorem (Appendix E, Theorem E.1),
  the cosine similarity deviation proposition (Appendix F, Assumption F.1 and Proposition F.2),
  and the supervised KL-entropy formulation (Appendix J.7, `sec/appendix.tex:1280-1292`).
- **Out-of-scope empirical content**: empirical vision-language experiments, ImageNet/CLIP model
  training, APGD attack optimization, dual-MLP hyperparameter ablations, and experimental tables
  and plots are excluded.

## Module and Source Mapping

| Module | Paper Section(s) | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2505_18884/Basic.lean) | §3 (Eq. (2)), §5 (Eq. (5)–(7)), §6 (Eq. (8)), App. B (`sec/appendix.tex:353-391`), App. J.7 (`sec/appendix.tex:1280-1292`) | `lInfBall`, `sqL2Dist`, `sqL2Margin`, `sqL2Dist_smul_le_iff`, `pointwiseAdvLoss`, `fareLoss`, `expectedAdvLoss`, `cleanLoss`, `fidelityClass`, `primalOptVal`, `unconstrainedOptVal`, `dualCone`, `lagrangian`, `dualEval`, `dualOptVal`, `avgFidelityClass`, `constLagrangian`, `iInf_iSup_constLagrangian_eq_avgPrimal`, `constDualOptVal_le_avgPrimalOptVal`, `klEntropyMargin`, `klFidelityClass`, `supervisedKLLagrangian`, `supervisedKLFidelityClass`, `supervisedKLJointLagrangian`, `supervisedKLPrimalOptVal`, `supervisedKLDualEval`, `supervisedKLDualOptVal`, `supervisedKLDualOptVal_le_primalOptVal` |
| [`Suboptimality.lean`](Papers/arxiv_2505_18884/Suboptimality.lean) | §6 (Assumption 6.1, Theorem 6.2), App. A (`sec/appendix.tex:4-86`) | `IsFirstArgLipschitz`, `abs_pointwiseAdvLoss_sub_le`, `abs_cleanLoss_sub_le`, `abs_expectedAdvLoss_sub_le`, `suboptimality_repaired`, `suboptimality_unit_lipschitz`, `suboptimality_optVal_repaired`, `suboptimality_antitone_in_rho`, `exists_suboptimality_witness`, `not_suboptimality_without_Ld` |
| [`ParametrizationGap.lean`](Papers/arxiv_2505_18884/ParametrizationGap.lean) | App. B (`sec/appendix.tex:271-351`) | `dualOptValEReal_le_primalOptValEReal`, `dualOptVal_le_primalOptVal`, `abs_lagrangian_sub_le`, `dualOptVal_sub_paramDualOptVal_le`, `tightFidelityClass`, `tildePrimalOptVal`, `tildeLagrangian`, `tildeLagrangian_eq_lagrangian_add`, `dualOptVal_ge_tildeInf_sub`, `convexOn_expectedAdvLoss`, `finite_support_slater_strong_duality`, `parametrization_gap_repaired`, `parametrization_gap_unit_lipschitz`, `parametrization_gap_finite_support` |
| [`ParametrizationWitnesses.lean`](Papers/arxiv_2505_18884/ParametrizationWitnesses.lean) | App. B (`sec/appendix.tex:309-391`) | `erratum_approx_hypothesis_holds`, `erratum_complementary_slackness_nonzero`, `erratum_dual_lt_tildePrimal`, `erratum_robey_bound_missing_dual_norm`, `exists_parametrization_gap_witness`, `constDualOptVal_strict_gap_witness` |
| [`GeneralizationCosine.lean`](Papers/arxiv_2505_18884/GeneralizationCosine.lean) | App. E (Theorem E.1, `sec/appendix.tex:578-597`), §5 (`sec/method.tex:227`), App. F (Assumption F.1 & Proposition F.2, `sec/appendix.tex:626-698`) | `advNormLoss`, `advNormLossClass`, `advLossSupBound`, `sSup_advNormLoss_le_two_mul`, `measureReal_empiricalSupExcess_le_rad_ge`, `measureReal_empiricalSupDiscrepancy_le_two_mul_rad_ge`, `generalization_gap_adversarial`, `generalization_gap_adversarial_pointwise`, `populationRademacherComplexity_advNormLossClass_mono`, `exists_generalization_gap_witness`, `cosSim`, `abs_cosSim_sub_le_two_mul_norm_div`, `cosine_similarity_deviation`, `cosine_similarity_deviation_encoder`, `cosine_similarity_deviation_of_mem_fidelityClass`, `exists_cosine_similarity_witness` |
