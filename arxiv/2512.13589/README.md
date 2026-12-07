# Reciprocal relationship between detectability and observability in a non-uniform setting (`arXiv:2512.13589v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ignacio Huerta and Pablo Monzón, *"Reciprocal relationship between detectability and observability in a non-uniform setting"* (`arXiv:2512.13589v1`, `JDE-observability.tex`).

## Source & Attribution

- **Title**: *Reciprocal relationship between detectability and observability in a non-uniform setting*
- **Author(s)**: Ignacio Huerta, Pablo Monzón
- **Copyright**: Copyright © 2025 Ignacio Huerta, Pablo Monzón (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.13589 (`arXiv:2512.13589v1`, submitted 2025-12-15); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical carriers & standing regularity**: State spaces are modeled on `EuclideanSpace ℝ n` with `Matrix.Norms.L2Operator` (`‖·‖`) and Loewner matrix order (`MatrixOrder`), and state transition matrices $\Phi_A(t, s)$ use `TauCeti.linearPropagator` (`PaperLib.Analysis.ODE.ParametricLinear`) alongside Gronwall's inequality (`TauCeti.Analysis.ODE.Gronwall`) and Liouville's determinant identity (`det_transitionMatrix`). Following Section 2 (`JDE-observability.tex:147–164, 2401–2413, 2789–2795`), matrix coefficient paths ($A, B, C, L, F$) carry `Continuous` regularity and admissible control inputs $u$ carry `ContinuousOn` regularity on $[t_0, t_f]$, which also guards `TauCeti.linearPropagator` and `intervalIntegral` totalizations.
- **Discrepancy analysis & sharp repairs**: Every compiled definition, lemma, proposition, theorem, and diagram in `arXiv:2512.13589v1` is formalized. Where literal compiled formulations admit counterexamples on $\mathbb{R}$ or mutually inconsistent hypotheses on nonempty state spaces, those discrepancies are substantiated with compiling counterexamples and accompanied by sharp repaired theorems; see [Formalization Notes](#formalization-notes). In particular, the main detectability-to-observability and stabilizability-to-controllability results are proved in sharp, non-vacuous generalized form (`nuco_of_nued_exp_bound` and `nucc_of_nuestab_exp_bound`, valid for arbitrary exponential gain rate $\lambda \in \mathbb{R}$) and instantiated on genuine non-uniform `Fin 2` time-varying systems (`fin_two_nued_implies_nuco_witness` and `fin_two_nuestab_implies_nucc_witness`).

## Module Map

| Module | Source Scope | Highlights |
| :--- | :--- | :--- |
| [Basic.lean](Papers/arxiv_2512_13589/Basic.lean) | Sections 2, 3, 5, 6 | Euclidean $L^2$ / Loewner bridges, `transitionMatrix`, `stateSolution`, `adjointMatrix`, `dualMatrix`, Gramians `W`/`K`/`M`/`N`, all uniform and non-uniform system predicates (`IsUCC`, `IsNUCC`, `IsUCO`, `IsNUCO`, `IsNUED`, `IsNUEStab`, etc.) |
| [Uniform.lean](Papers/arxiv_2512_13589/Uniform.lean) | Section 2 | Kalman Gramian criteria (`isControllableAt_iff_exists_posDef_*`, `isObservableOn_iff_posDef_*`), `hasKalmanCondition_iff_hasUniformBoundedGrowth`, `prop2_ucc_kalman_triad`, `prop_adjuntoydual`, `isUCO_iff_adjoint_isUCC`, `isUCO_iff_dual_isUCC`, `thm_p2l3obs`, `halfSineOutput` separation |
| [NonUniform.lean](Papers/arxiv_2512_13589/NonUniform.lean) | Section 3 | Motivating system `motivatingA` (`-t sin t`), `hasNonUniformKalman_of_hasNonUniformBoundedGrowth`, `isNUCO_iff_adjoint_isNUCC`, `rampOutput` dual counterexample & bounded-horizon repair `isBoundedNUCO_iff_dual_isBoundedNUCCAbs`, unconditional Kalman-to-Gramian bounds & bounded-horizon triad repairs (`isNUCO_negId_expHalfSq`, `hasNonUniformKalman_of_hasBoundedNUCOBoundM_of_hasBoundedNUCOBoundN`) |
| [OutputFeedback.lean](Papers/arxiv_2512_13589/OutputFeedback.lean) | Sections 4, 6.1 | `hasNonUniformBoundedGrowthWith_add_of_exp_decay`, `hasNonUniformBoundedGrowthWith_sub_mul_of_exp_decay`, `hasNUCOBoundM_outputFeedback_of_isNUCO`, `isNUCO_iff_outputFeedback_isNUCO`, `hasNonUniformBoundedGrowthWith_adjointMatrix`, `isNUCC_iff_stateFeedback_isNUCC`, `Fin 2` witnesses |
| [Detectability.lean](Papers/arxiv_2512_13589/Detectability.lean) | Section 5 | Liouville obstruction `not_joint_nues_backward_nued_exp_decay`, $t < 0$ / $t \ge 0$ closed-loop lower bound `hasLowerBound_gramianM_closedLoop_of_nues_exp_decay`, sharp `nuco_of_nued_exp_bound` ($\lambda \in \mathbb{R}$), `reciprocodetectabilidadyobservabilidad`, `fin_two_nued_implies_nuco_witness` |
| [Stabilizability.lean](Papers/arxiv_2512_13589/Stabilizability.lean) | Section 6.2, Figure 1 | Smooth `Fin 1` counterexample `asympStableCounterexample` & spectral-gap / target-time (`estabilidadOriginalAdjunto_target`) / uniform (`estabilidadOriginalAdjunto_uniform`) stability equivalences, Liouville obstruction `not_joint_nues_backward_nuestab_exp_decay`, Figure 1 dual steps (`fig1_step1_dual_stability`, `fig1_step2_dual_nuco`), sharp `nucc_of_nuestab_exp_bound` ($\lambda \in \mathbb{R}$), `teo_teorema_algo`, `fin_two_nuestab_implies_nucc_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2512_13589.Basic Papers.arxiv_2512_13589.Uniform Papers.arxiv_2512_13589.NonUniform Papers.arxiv_2512_13589.OutputFeedback Papers.arxiv_2512_13589.Detectability Papers.arxiv_2512_13589.Stabilizability
lake exe axioms --module Papers.arxiv_2512_13589.Detectability
lake exe axioms --module Papers.arxiv_2512_13589.Stabilizability
```

## Formalization Notes

This document records compiled statement discrepancies identified while formalizing Ignacio Huerta and Pablo Monzón, *"Reciprocal relationship between detectability and observability in a non-uniform setting"* (`arXiv:2512.13589v1`, compiled source `JDE-observability.tex`), together with the compiling counterexamples and repaired formulations proved under standard Lean axioms.

### 1. Standing Continuity Regularity (Sections 2, 5, 6)

- **Compiled location**: `JDE-observability.tex:147–164, 167–174, 236–245, 2401–2413, 2789–2795`.
- **Convention**: The manuscript treats matrix-valued coefficients ($A, B, C, L, F$) and admissible control inputs $u$ in variation-of-constants solutions as classical ODE data without stating continuity explicitly in each definition. In Lean, `IsStateControllableAt` and `IsStateObservableOn` (`Basic.lean:546, 638`) carry `ContinuousOn u (Icc t s)` (guarding `intervalIntegral`, while leaving `IsObservableOn` unaffected because output differences depend only on $y - x$), and `IsNUED` / `IsNUEStab` (`Basic.lean:847, 858`) carry `Continuous L₀` / `Continuous F₀` (guarding `TauCeti.linearPropagator`).

### 2. Complete Observability vs. Total Observability (Section 2)

- **Compiled location**: `JDE-observability.tex:236–245, 256, 637`.
- **Discrepancy**: Item b) of Definition 3 (`JDE-observability.tex:243`) defines *complete observability* (CO) as observability on *every* interval $[t_0, t_f]$ (`IsTotallyObservable`), whereas `JDE-observability.tex:256` states Kalman's characterization as $\forall t_0 \in \mathbb{R},\ \exists t_f > t_0,\ M(t_0, t_f) > 0$ (`IsCompletelyObservable`) and `JDE-observability.tex:637` states that NUCO lies strictly between UCO and CO. Under the literal "every interval" wording, UCO does not imply total observability.
- **Counterexample (`Uniform.lean`)**: On `Fin 1` with $A(t) = 0$ and $C(t) = \max(0, \sin t)$ (`halfSineOutput`), the system is uniformly completely observable (`isUCO_zero_halfSineOutput`) and satisfies Kalman's complete observability (`isCompletelyObservable_zero_halfSineOutput`), yet fails total observability on $[\pi, 2\pi]$ (`not_isTotallyObservable_zero_halfSineOutput`).
- **Formalization**: Both `IsCompletelyObservable` and `IsTotallyObservable` are defined; `isUCO_implies_isCompletelyObservable` and `isTotallyObservable_implies_isCompletelyObservable` hold cleanly.

### 3. Section 3 Equation Typos, Two-Sided Exponents, and Unbounded Time Horizons

### 3(a). Motivating Equation Typo and Non-Uniform Kalman Exponent
- **Compiled location**: `JDE-observability.tex:545, 565–572` (Equation (3.1), Definition 6, Equation (3.3)).
- **Discrepancy**: Equation (3.1) (`JDE-observability.tex:545`) prints $\dot{x} = -x \sin(x)$ instead of the linear system $\dot{x} = -t \sin(t) x$ (matching `[HM, Example 4]` and its explicit transition matrix). In Definition 6 (`JDE-observability.tex:570`), the non-uniform Kalman inequality prints $\|\Phi_A(t, \tau)\| \le e^{\nu \tau} \alpha(|t - \tau|)$ ($\nu > 0$, `HasLiteralNonUniformKalman`) without absolute value on $\tau$, which is unsatisfiable on $\mathbb{R}$ for any nonempty state space on $A = 0$ as $t = \tau \to -\infty$.
- **Counterexample (`NonUniform.lean`)**: `not_hasLiteralNonUniformKalman_zero_of_nonempty` and `exists_hasNonUniformBoundedGrowth_not_hasLiteralNonUniformKalman_fin_one` disprove literal Equation (3.3) on $A = 0$, while `motivatingA` ($-t \sin t$ on `Fin 1`) establishes `hasNonUniformBoundedGrowth_motivatingA`, `not_hasKalmanCondition_motivatingA`, `not_isUCO_motivatingA`, and `isNUCO_motivatingA`.
- **Repair**: Replacing $e^{\nu \tau}$ by $e^{\nu |\tau|}$ (`HasNonUniformKalman`) makes Remark 3 (`hasNonUniformKalman_of_hasNonUniformBoundedGrowth`) and its adjoint/dual invariances (`hasNonUniformKalman_adjoint`, `hasNonUniformKalman_dual`) valid on $\mathbb{R}$.

### 3(b). Non-Uniform Duality Between NUCO and Dual NUCC (Theorem 5)
- **Compiled location**: `JDE-observability.tex:580–607, 617–621` (Definition 7, Theorem 5).
- **Discrepancy**: In Definition 7 (`JDE-observability.tex:585, 589`), the exponential factors on $W$ and $K$ print $t$ instead of $|t|$, and the horizon threshold $\sigma_0(t) > 0$ depends freely on $t \in \mathbb{R}$. Under the identity $M(t, t+\sigma) = K^d(-t-\sigma, -t)$ (`observabilityGramianM_eq_dual_K`), time reversal couples $r = -t - \sigma$ with $\sigma$, so `(A, C)` NUCO does not imply `(A^d, C^d)` NUCC when $\sigma_0(t)$ can grow with $|t|$.
- **Counterexample (`NonUniform.lean`)**: On `Fin 1` with $A(t) = 0$ and $C(t) = \min(1, \max(0, t + 1))$ (`rampOutput`), `(A, C)` is NUCO with $\sigma_0(t) = |t| + 1$ (`isNUCO_zero_rampOutput`), whereas `(dualMatrix A, dualMatrix C)` has $W^d(1, 1 + \sigma) = 0$ for all $\sigma > 0$ and therefore fails complete controllability (`not_isCompletelyControllable_dual_zero_rampOutput`), literal NUCC (`not_isNUCC_dual_zero_rampOutput`), and even NUCC with `|t|` weights (`not_isNUCC_dual_zero_rampOutput_abs`).
- **Repair**: Under a uniformly bounded horizon $\sigma \ge d_0 > 0$ (`IsBoundedNUCO`) and symmetric $|t|$ weights on controllability (`IsBoundedNUCCAbs`), full equivalence holds (`isBoundedNUCO_iff_dual_isBoundedNUCCAbs`, `hasBoundedNUCOBoundM_iff_dual_hasBoundedNUCCAbsBoundK`, `hasBoundedNUCOBoundN_iff_dual_hasBoundedNUCCAbsBoundW`). Note that adjoint duality (`isNUCO_iff_adjoint_isNUCC`, Theorem 4) holds unconditionally without bounded horizon.

### 3(c). Unbounded-Horizon Gramian-to-Kalman Direction (Theorems 6–7)
- **Compiled location**: `JDE-observability.tex:625–634`.
- **Discrepancy**: Even with two-sided $e^{\nu |\tau|}$ (`HasNonUniformKalman`), when $\sigma_0(t)$ in Definitions 7–8 is allowed to grow unboundedly with $|t|$, bounded $M$ and $N$ Gramians (resp. $W$ and $K$ Gramians) do not imply the non-uniform Kalman condition.
- **Counterexamples (`NonUniform.lean`)**: On `Fin 1`, the system $(A(t), C(t)) = (-t, e^{t^2/2})$ satisfies `HasNUCOBoundM`, `HasNUCOBoundN`, and `IsNUCO` with $\sigma_0(t) = |t| + 1$ (`isNUCO_negId_expHalfSq`), yet fails `HasNonUniformKalman` (`not_hasNonUniformKalman_negId`); dually, $(A(t), B(t)) = (t, -e^{t^2/2})$ satisfies `IsNUCC` (`isNUCC_id_negExpHalfSq`) yet fails `HasNonUniformKalman` (`not_hasNonUniformKalman_id`).
- **Repairs**: Both Kalman-to-Gramian implications hold unconditionally (`hasNUCOBoundN_of_hasNonUniformKalman_of_hasNUCOBoundM`, `hasNUCOBoundM_of_hasNonUniformKalman_of_hasNUCOBoundN`, `hasNUCCBoundK_of_hasNonUniformKalman_of_hasNUCCBoundW`, `hasNUCCBoundW_of_hasNonUniformKalman_of_hasNUCCBoundK`), and the Gramian-to-Kalman direction holds under uniformly bounded horizons $\sigma \ge d_0 > 0$ (`hasNonUniformKalman_of_hasBoundedNUCOBoundM_of_hasBoundedNUCOBoundN`, `hasNonUniformKalman_of_hasBoundedNUCCAbsBoundW_of_hasBoundedNUCCAbsBoundK`, `hasNonUniformKalman_of_hasBoundedNUCCBoundW_of_hasBoundedNUCCBoundK`).

### 4. Mutual Inconsistency of Literal Exponential-Decay Gain Hypotheses & Output-Feedback Proof Typos

- **Compiled locations**:
  - Theorem 8 proof (Section 4): `JDE-observability.tex:1704, 1821`.
  - Theorem 9 (Section 5): `JDE-observability.tex:2419–2431`.
  - Theorem 12 (Section 6.2): `JDE-observability.tex:2802–2814`.
- **Discrepancy**:
  1. In Theorem 9, requiring $A$ to be backward NUES ($\mu < \alpha$), $A - LC$ to be forward NUES ($\alpha_e > 0$), $\|C(t)\| \le C_{\mathrm{bd}} e^{\gamma |t|}$, and $\|L(t)\| \le \mathcal{L} e^{-\ell |t|}$ with $\ell > \gamma + \varepsilon$ ($\varepsilon > 0$) makes $L C \in L^1([0, \infty))$. On any nonempty state space, Liouville's determinant formula forces $|\det \Phi_{A - LC}(t, 0)|$ to grow like $e^{n(\alpha - \mu) t}$ while forward NUES forces it to decay like $e^{-n \alpha_e t}$, a contradiction. Symmetrically, the literal decay hypotheses of Theorem 12 (where `JDE-observability.tex:2803` also prints a cross-reference typo citing Eq. (4.7) instead of Eq. (6.3)) are mutually unsatisfiable on nonempty state spaces.
  2. In the proof of Theorem 8 (`JDE-observability.tex:1704, 1821`), the squared norm factors $K_0$ and $\mathcal{K}$ are written without their squares ($K_0^2$ and $\mathcal{K}^2$); `OutputFeedback.lean` proves `hasNUCOBoundM_outputFeedback_of_isNUCO` and `isNUCO_iff_outputFeedback_isNUCO` with the corrected squares.
- **Formalized obstructions (`Detectability.lean`, `Stabilizability.lean`)**: `not_joint_nues_backward_nued_exp_decay`, `reciprocodetectabilidadyobservabilidad_vacuous`, `not_joint_nues_backward_nuestab_exp_decay`, and `teo_teorema_algo_vacuous`.
- **Non-vacuous repairs**:
  - `hasLowerBound_gramianM_closedLoop_of_nues_exp_decay` establishes the paper's $t < 0$ / $t \ge 0$ lower bound on $M_{A - LC}(t, t + \sigma)$ under $\alpha + \mu < \ell$ without imposing $\ell > \gamma + \varepsilon$ (non-vacuous when $\ell \le \gamma$).
  - Relaxing the gain bound to $\|L(t)\| \le \mathcal{L} e^{\lambda |t|}$ (resp. $\|F(t)^T\| \le \mathcal{L}_c e^{\lambda |t|}$) for an arbitrary real rate $\lambda \in \mathbb{R}$—covering bounded gains ($\lambda = 0$) as well as decaying gains ($\lambda = -\ell$)—yields the sharp non-vacuous theorems `nuco_of_nued_exp_bound` (`Detectability.lean`) and `nucc_of_nuestab_exp_bound` (`Stabilizability.lean`), jointly inhabited by non-uniform `Fin 2` time-varying systems (`fin_two_nued_implies_nuco_witness` and `fin_two_nuestab_implies_nucc_witness`). Removing the conflicting $\alpha + \mu < \ell$ and $\gamma + \varepsilon < \ell$ inequalities gives the non-vacuous specializations `reciprocodetectabilidadyobservabilidad` and `teo_teorema_algo`.

### 5. Adjoint/Dual Stability Equivalence Without Spectral Gap $\delta < \beta$ (Section 6.2)

- **Compiled location**: `JDE-observability.tex:2355–2371, 2777–2785` (Definition 9, Remark 5, Theorem 11).
- **Discrepancy**: Definition 9 (`JDE-observability.tex:2355–2366`) drops the condition $\delta \in [0, \beta)$ from `[HMR, Def. 15 ii)]` (noted in Remark 5, `JDE-observability.tex:2368–2371`). Without $\delta < \beta$, forward NUES of $V$, backward NUES of $V^a(t) = -V(t)^T$, and forward NUES of $V^d(t) = V(-t)^T$ are not equivalent on $\mathbb{R}$.
- **Counterexample (`Stabilizability.lean`)**: On `Fin 1`, the smooth system $V(t) = \frac{1}{2} - \frac{3t}{2\sqrt{t^2 + 1}}$ (`asympStableCounterexample`) satisfies `IsNUESForwardWith V (exp (3 / 2)) 1 3` (`isNUESForward_asympStableCounterexample`), while its adjoint fails backward NUES (`not_isNUESBackward_adjoint_asympStableCounterexample`) and its dual fails forward NUES (`not_isNUESForward_dual_asympStableCounterexample`).
- **Repairs**:
  - Pairwise implications hold under $\delta < \beta$ with exponential rate $\beta - \delta$ (`isNUESBackward_adjoint_of_lt`, `isNUESForward_of_adjoint_backward_of_lt`, `isNUESForwardWith_dual_of_lt`, `isNUESForwardWith_of_dual_of_lt`, `isNUESBackward_dual_of_lt`).
  - Under target-time weighting (`IsNUESTargetForward`), target-time forward NUES of $V$, backward NUES of $V^a$, and initial-time forward NUES of $V^d$ are unconditionally equivalent (`estabilidadOriginalAdjunto_target`, alongside `isNUESForward_iff_dual_targetForward` and `not_isNUESTargetForward_asympStableCounterexample`).
  - Under uniform exponential stability ($\delta = 0$, `IsUES`), the full three-way equivalence holds unconditionally (`estabilidadOriginalAdjunto_uniform`).
