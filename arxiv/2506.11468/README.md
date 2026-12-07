# Formalization of `arXiv:2506.11468v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of De-xuan Xu, Zhun Gou, and Nan-jing Huang,
*Linear-quadratic stochastic nonzero-sum differential games between graphon teams*
(`arXiv:2506.11468v1`, compiled from `LQSNDGBGFT.tex`), inside
`namespace Papers.arxiv_2506_11468` with zero `sorry`s under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Linear-quadratic stochastic nonzero-sum differential games between graphon teams*
- **Author(s)**: De-xuan Xu, Zhun Gou, Nan-jing Huang
- **Copyright**: Copyright © 2025 De-xuan Xu, Zhun Gou, Nan-jing Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11468 (`arXiv:2506.11468`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Pinned version**: `arXiv:2506.11468v1` (`LQSNDGBGFT.tex`).
- **Equilibrium notions and source discrepancy**:
  - Problem 1.1 (`LQSNDGBGFT.tex:96–102`) defines an **open-loop** two-team Nash
    equilibrium (`IsTwoTeamNashEquilibrium`), whereas Proposition 2.1 (proof lines 250–259,
    Eq. (7)) evaluates `ū²_s = K̄₂(s, x_s)` along the deviated trajectory `x_s`, proving a
    closed-loop **feedback** Nash equilibrium (`IsFeedbackNashEquilibrium`). Literal open-loop
    `IsTwoTeamNashEquilibrium` fails for Proposition 2.1 and Theorem 2.1 whenever `ε ≠ 0` under
    `TeamGameParams.IsStandard` — refuted constructively at `ε = 1` and for arbitrarily small
    nonzero `ε ≠ 0` in [OpenLoopDisproof.lean](Papers/arxiv_2506_11468/OpenLoopDisproof.lean) (`thm_openLoopNash_false_unitCoupling`,
    `thm_openLoopNash_false_smallEps`); see [Formalization Notes](#formalization-notes).
  - For small coupling `|ε| ≤ ε₀` under `TeamGameParams.IsStandard` (`T > 0`, `Q̄ᵢ ≥ 0`,
    `Q̄ᵢf ≥ 0`, `Rᵢᵢ > 0` for `i = 1, 2`), `thm_exists_feedbackNash_value_smallEps` and
    `thm_exists_feedbackNashEquilibrium_smallEps` prove existence of continuous linear feedback
    strategies `(Kbar₁, Kbar₂)` forming a closed-loop feedback Nash equilibrium
    (`IsFeedbackNashEquilibrium`) with explicit equilibrium values `Jⁱ = ⟪Πⁱ(0) x₀, x₀⟫ + qⁱ(0)`.
  - At zero cross-team coupling `ε = 0`, `thm_openLoopNash_zeroCoupling` establishes an
    unconditional literal open-loop Nash equilibrium (`IsTwoTeamNashEquilibrium`, Problem 1.1) from
    decoupled single-team operator Riccati equations.
  - Section 4 (*Conclusions and future work*) of `LQSNDGBGFT.tex` consists solely of prose
    commentary with no additional definitions, lemmas, or theorems.

## Module Map

| Module | Contents |
| :--- | :--- |
| [GraphonOperators.lean](Papers/arxiv_2506_11468/GraphonOperators.lean) | `TeamSpace = L²([0, 1], ℝ)`, `JointStateSpace`, `SignedGraphon`, `graphonOp`, `TeamGameParams`, block game operators, and trace-class covariance operators |
| [Tikhonov.lean](Papers/arxiv_2506_11468/Tikhonov.lean) | Terminal-value ODE integral equivalence, Banach contraction (`B_{r,τ}`), and Banach-space Tikhonov regular perturbation theorem |
| [Dynamics.lean](Papers/arxiv_2506_11468/Dynamics.lean) | `IsJointQWiener`, `IsAdmissibleControl`, `IsStateTrajectory`, `stateTrajectory`, closed-loop Dyson propagators, expected costs, and `IsTwoTeamNashEquilibrium` |
| [StochasticGenerator.lean](Papers/arxiv_2506_11468/StochasticGenerator.lean) | Second-order Kolmogorov generator `gameGenerator`, quadratic specialization, covariance-trace continuity, and Wiener increment orthogonality |
| [C12ItoPrelims.lean](Papers/arxiv_2506_11468/C12ItoPrelims.lean) | `IsC12ValueFunction`, dyadic time partitions, trajectory drift bounds, second-order Taylor bounds, and uniform oscillation estimates |
| [C12ItoStep.lean](Papers/arxiv_2506_11468/C12ItoStep.lean) | Six dyadic Itô remainder terms `c12Error1`–`c12Error5` and the exact level-`m` martingale telescoping identity `c12_step_id` |
| [C12ItoBounds.lean](Papers/arxiv_2506_11468/C12ItoBounds.lean) | `L¹(μP)` integrability (`c12Error_integrable`) and asymptotic vanishing (`c12_lim_helpers`) of all dyadic Itô remainders |
| [C12ItoFormula.lean](Papers/arxiv_2506_11468/C12ItoFormula.lean) | General `C^{1,2}` Itô expectation formula `integral_c12_trajectory`, quadratic form specialization, and running-cost integrability |
| [NashVerification.lean](Papers/arxiv_2506_11468/NashVerification.lean) | `IsFeedbackNashEquilibrium`, semi-closed-loop trajectory existence, `prop_nashVerification`, `IsCoupledRiccatiSolution`, `hjbVerification_of_coupledRiccati`, and `thm_feedbackNash_value_of_riccati` |
| [RiccatiExistence.lean](Papers/arxiv_2506_11468/RiccatiExistence.lean) | Banach space `DiagSelfAdjointOp`, Eq. (12) ↔ Eq. (10) equivalence, `thm_localExistence_unitCoupling`, global `ε = 0` existence, and `thm_exists_coupledRiccati_smallEps` |
| [MainResults.lean](Papers/arxiv_2506_11468/MainResults.lean) | End-to-end equilibrium existence theorems (`ε` small feedback Nash and `ε = 0` open-loop Nash) and concrete infinite-dimensional witnesses |
| [OpenLoopDisproof.lean](Papers/arxiv_2506_11468/OpenLoopDisproof.lean) | Counterexample `cexParams`, `cexInitialState`, and open-loop Problem 1.1 refutations `thm_openLoopNash_false_unitCoupling` and `thm_openLoopNash_false_smallEps` for `ε ≠ 0` |

## Paper-to-Lean Correspondence

| Paper Item (`LQSNDGBGFT.tex`) | Lean Declaration(s) in `Papers.arxiv_2506_11468` |
| :--- | :--- |
| Graphon operator `(T_M φ)(α) = ∫_0^1 M(α,β) φ(β) dβ` (Eq. (2)) | `SignedGraphon`, `graphonOp`, `coeFn_graphonOp`, `isSelfAdjoint_graphonOp`, `isCompactOperator_graphonOp`, `norm_graphonOp_le_one`, `meanGraphonOp` |
| State dynamics (Eq. (1), Eq. (3), Eq. (4)) and `Q`-Wiener `W = (W¹, W²)` | `IsJointQWiener`, `exists_isJointQWiener`, `IsAdmissibleControl`, `IsStateTrajectory`, `isStateTrajectory_iff_components`, `stateTrajectory`, `exists_closedLoop_isStateTrajectory` |
| Problem 1.1 & `ε = 0` open-loop equilibrium | `teamCost₁`, `teamCost₂`, `controlCost₁`, `controlCost₂`, `IsTwoTeamNashEquilibrium`, `thm_openLoopNash_zeroCoupling` |
| Literal open-loop Problem 1.1 disproof for `ε ≠ 0` (Eq. (6)–Eq. (10)) | `cexParams`, `cexInitialState`, `cexParams_isStandard`, `thm_openLoopNash_false_unitCoupling`, `thm_openLoopNash_false_smallEps`, `exists_cex_openLoopNash_false_unitCoupling`, `exists_cex_openLoopNash_false_smallEps` |
| Generator `ℒ_{u¹ u²} V` and Proposition 2.1 (Eq. (5)–Eq. (7)) | `gameGenerator`, `integral_c12_trajectory`, `IsFeedbackNashEquilibrium`, `prop_nashVerification` |
| Coupled Riccati system (Eq. (8)–Eq. (10)) and Theorem 2.1 | `quad_hamiltonian_min₁`, `quad_hamiltonian_min₂`, `IsCoupledRiccatiSolution`, `riccatiScalarOffset`, `hjbVerification_of_coupledRiccati`, `thm_feedbackNash_value_of_riccati`, `thm_isFeedbackNashEquilibrium_of_riccati` |
| Lemma 3.1 (and Eq. (11)) | `FourTeamSpace`, `DiagSelfAdjointSubmodule`, `DiagSelfAdjointOp`, `isClosed_diagSelfAdjointSubmodule`, `norm_diagSelfAdjointOp_eq_max` |
| Block Riccati equation (Eq. (12)) | `bigRiccatiRhs`, `coupledRiccatiForm_of_hasDerivWithinAt_bigRiccati`, `hasDerivWithinAt_bigRiccati_iff_coupled` |
| Theorem 3.1 | `thm_localExistence_unitCoupling`, `exists_unitCoupling_witness` |
| Theorem 3.3 (and Eq. (13)) | `tikhonovDomain`, `tikhonovTube`, `eqOn_of_perturbed_terminal_ode_solution`, `exists_perturbed_terminal_ode_solution`, `exists_perturbed_riccati_scalar_witness`, `not_exists_riccati_scalar_large_perturbation` |
| Theorem 3.2 & end-to-end feedback Nash equilibria | `exists_global_bigRiccati_zeroCoupling`, `exists_global_decoupled_riccati_blocks`, `thm_exists_coupledRiccati_smallEps`, `thm_exists_bigRiccati_smallEps`, `thm_exists_coupledRiccati_smallEps_sol`, `thm_exists_feedbackNash_value_smallEps`, `thm_exists_feedbackNashEquilibrium_smallEps`, `exists_concrete_game_equilibria` |

## Formalization Notes

Source paper: De-xuan Xu, Zhun Gou, and Nan-jing Huang, *Linear-quadratic stochastic nonzero-sum
differential games between graphon teams*, `arXiv:2506.11468v1`
(`LQSNDGBGFT.tex`).

### 1. Open-Loop Problem 1.1 vs. Closed-Loop Feedback Nash in Proposition 2.1 & Theorem 2.1

- **Location**: Problem 1.1 (`LQSNDGBGFT.tex:96–102`), Proposition 2.1 (and Eq. (6)–Eq. (7), `LQSNDGBGFT.tex:204–262`), Theorem 2.1 (and Eq. (10), `LQSNDGBGFT.tex:297–322`), and abstract/Section 1 equilibrium statements (`LQSNDGBGFT.tex:54, 108–109`) in `arXiv:2506.11468v1`.
- **Mathematical discrepancy**:
  1. `Problem 1.1` literally defines an **open-loop** two-team Nash equilibrium (`Papers.arxiv_2506_11468.IsTwoTeamNashEquilibrium` in [Dynamics.lean](Papers/arxiv_2506_11468/Dynamics.lean)): each team's unilateral admissible deviation `vⁱ` is compared against the opponent's fixed open-loop control `uʲ`.
  2. `Proposition 2.1` and `Theorem 2.1` state that the linear state-feedback controls `ūⁱ = K̄ᵢ(t, x) = -(2/Rᵢᵢ) Bᵢ* Πⁱ(t) x` solve **Problem 1.1**. However, the dynamic-programming verification proof (lines 250–259, leading to Eq. (7)) evaluates the opponent's strategy `ū²_s = K̄₂(s, x_s)` along the **deviated** state trajectory `x_s`, which establishes a **closed-loop feedback Nash equilibrium** (`Papers.arxiv_2506_11468.IsFeedbackNashEquilibrium`), not an open-loop Problem 1.1 equilibrium.
  3. Whenever cross-team coupling `ε ≠ 0`, the literal open-loop Problem 1.1 claim fails under `TeamGameParams.IsStandard` (`T > 0`, `Q̄ᵢ ≥ 0`, `Q̄ᵢf ≥ 0`, `Rᵢᵢ > 0`). On the standard-parameter counterexample `Papers.arxiv_2506_11468.cexParams` (`T = 1/100`, `B₁ = B₂ = F₂ = R₁₁ = R₁₂ = R₂₂ = 1`, `Q̄₂f = 2`, vanishing noise, running-state, and team-1 terminal weights, proved standard in `Papers.arxiv_2506_11468.cexParams_isStandard`) with initial state `Papers.arxiv_2506_11468.cexInitialState` (`x₀ = (0, 1)`), coupled Riccati solutions `(Π¹, Π²)` exist both at unit coupling `ε = 1` and for small `ε ∈ [-ε₀, ε₀]` and yield Proposition 2.1 value functions and closed-loop feedback Nash equilibria, yet `(ū¹, ū²)` satisfies `(Π¹)''(T)₁₂ = 4 ε² M̄ ≠ 0`, forcing `ū¹ ≠ 0` and hence open-loop `J¹(0, ū²) < J¹(ū¹, ū²)`.
- **Formal disproofs (standard Lean axioms)**:
  - `Papers.arxiv_2506_11468.thm_openLoopNash_false_unitCoupling` ([OpenLoopDisproof.lean](Papers/arxiv_2506_11468/OpenLoopDisproof.lean)): exhibits a coupled Riccati solution, `C^{1,2}` HJB verification functions, and an `IsFeedbackNashEquilibrium` at `ε = 1` for `cexParams` and `cexInitialState`, together with `¬ IsTwoTeamNashEquilibrium cexParams 1 ℱ μP cexInitialState W ubar₁ ubar₂`.
  - `Papers.arxiv_2506_11468.thm_openLoopNash_false_smallEps` ([OpenLoopDisproof.lean](Papers/arxiv_2506_11468/OpenLoopDisproof.lean)): proves the same refutation for all nonzero `ε ∈ [-ε₀, ε₀] \ {0}`.
  - `Papers.arxiv_2506_11468.exists_cex_openLoopNash_false_unitCoupling` and `Papers.arxiv_2506_11468.exists_cex_openLoopNash_false_smallEps` ([OpenLoopDisproof.lean](Papers/arxiv_2506_11468/OpenLoopDisproof.lean)): realize both disproofs on a concrete nontrivial probability space and `Q`-Wiener process on `L²([0, 1], ℝ)`.
- **Sharp repair**:
  - **General coupling `ε` (Proposition 2.1, Theorem 2.1, small-`ε` Theorem 3.2)**: replacing literal open-loop `IsTwoTeamNashEquilibrium` with closed-loop feedback Nash `Papers.arxiv_2506_11468.IsFeedbackNashEquilibrium` restores Proposition 2.1 (`Papers.arxiv_2506_11468.prop_nashVerification`), Theorem 2.1 (`Papers.arxiv_2506_11468.thm_feedbackNash_value_of_riccati`, `Papers.arxiv_2506_11468.thm_isFeedbackNashEquilibrium_of_riccati`), and the small-coupling equilibrium theorems (`Papers.arxiv_2506_11468.thm_exists_feedbackNash_value_smallEps`, `Papers.arxiv_2506_11468.thm_exists_feedbackNashEquilibrium_smallEps`).
  - **Zero coupling `ε = 0`**: when cross-team coupling vanishes, the decoupled feedback laws depend only on each team's own state component, so literal open-loop Problem 1.1 (`IsTwoTeamNashEquilibrium`) holds unconditionally (`Papers.arxiv_2506_11468.thm_openLoopNash_zeroCoupling`).

### 2. Explicit `C^{1,2}` Continuity, Growth Bounds, and Standard Parameter Hypotheses

- **Location**: Proposition 2.1(i) (`LQSNDGBGFT.tex:207`) and standing hypotheses (`LQSNDGBGFT.tex:63, 93`).
- **Details**:
  - Proposition 2.1(i) prints only pointwise differentiability in `t` and twice Fréchet differentiability in `x`, whereas its proof (lines 231–262, citing Ichikawa [17], Lemma 4.1) applies infinite-dimensional Itô's formula and takes expectations assuming the stochastic integral has mean zero. Without joint continuity and growth bounds, even smooth solutions of `V_t + ℒ V = 0` with `V(T, ·) = 0` can fail uniqueness or integrability under `L²`-admissible controls.
  - `IsC12ValueFunction` ([C12ItoPrelims.lean](Papers/arxiv_2506_11468/C12ItoPrelims.lean), used by `prop_nashVerification` in [NashVerification.lean](Papers/arxiv_2506_11468/NashVerification.lean)) makes explicit the standard joint continuity of `V_t`, `V_x`, `V_{xx}` on `[0, T] × ℋ²` and quadratic/linear/constant growth bounds (`|V_t(t, y)| ≤ C(1 + ‖y‖²)`, `‖V_x(t, y)‖ ≤ C(1 + ‖y‖)`, `‖V_{xx}(t, y)‖ ≤ C`). For the quadratic value functions `Vⁱ(t, y) = ⟪Πⁱ(t) y, y⟫ + qⁱ(t)` of Theorem 2.1, `isC12ValueFunction_quad` discharges all conditions automatically from `IsCoupledRiccatiSolution`.
  - `TeamGameParams.IsStandard` ([GraphonOperators.lean](Papers/arxiv_2506_11468/GraphonOperators.lean)) explicitly packages `0 < P.T` (`LQSNDGBGFT.tex:63`) together with `0 ≤ Q̄ᵢ`, `0 ≤ Q̄ᵢf`, and `0 < Rᵢᵢ` (`LQSNDGBGFT.tex:93`).

### 3. Minor Typographical Note

- `LQSNDGBGFT.tex:304` (Theorem 2.1): prints `v^i(t, x)` in place of `V^i(t, x)` for team `i`'s quadratic value function `⟪Π^i(t) x, x⟫ + q^i(t)`. Formalized as `V₁`, `V₂` in [NashVerification.lean](Papers/arxiv_2506_11468/NashVerification.lean).
