# State Estimator Design Using Jordan-Based Long Short-Term Memory Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *State estimator design using Jordan based long short-term memory networks*
- **Author(s)**: Avneet Kaur, Kirsten Morris
- **Copyright**: Copyright © 2025 Avneet Kaur, Kirsten Morris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04518 (`arXiv:2502.04518v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of all mathematical
definitions, theorems, and corollaries in Avneet Kaur and Kirsten Morris, *State estimator design
using Jordan based long short-term memory networks* (`arXiv:2502.04518`, 2025-02-06). Every theorem
and lemma is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`). All paper-specific declarations live
inside `namespace Papers.arxiv_2502_04518` and are built on canonical `Mathlib` and
`PaperLib` carriers (`NeuralNetwork.ANN`, `NeuralNetwork.LstmCell`,
`MeasureTheory.kyFanEDist`, and `NeuralNetwork.IsSquashingOn`).

**Scope notes:**
- **Theorem 2.11 discrepancy (repaired)**: In `main.tex:189–223`, Theorem 2.11 states that
  `F` is measurable while its proof assumes continuity of `F` and invokes uniform compact
  approximation. We prove a counterexample showing that uniform approximation on compact sets fails
  for discontinuous measurable estimators, prove the sharp uniform theorem under `Continuous F`, and
  also prove a single-trajectory version valid for arbitrary (possibly discontinuous) `F`. See
  [Formalization Notes](#formalization-notes).
- **Sections 4–5 (numerical experiments)**: Sections 4–5 consist of Python/Keras empirical
  simulations (a linear mass-spring-damper benchmark, a nonlinear damped pendulum, a Van der Pol
  oscillator, and noisy training/testing comparisons with Kalman and extended Kalman filters). All
  mathematical evaluation definitions introduced in Section 4 (`mseLoss`, `avgErrorAt`, `nmse` for
  Eqs. (10)–(12)) and their non-negativity and algebraic identities are formalized in `Defs.lean`;
  the numerical simulation tables and plots themselves are empirical rather than theorem-proving
  content.

## Module Structure

| Module | Paper Section | Contents |
| --- | --- | --- |
| `Papers.arxiv_2502_04518.Defs` | §§1–4 | Discrete-time state-space systems (Eqs. (1), (6)), activation functions (Def. 2.1), Elman & Jordan RNNs (Eqs. (2)–(3), Def. 2.10), feedforward classes & compact/Ky Fan metrics (Defs. 2.2–2.7), ELSTM & JLSTM architectures (Eqs. (8)–(9)), and MSE/NMSE metrics (Eqs. (10)–(12)) |
| `Papers.arxiv_2502_04518.FeedforwardApprox` | §2 | Equivalence of `SingleHiddenClass` / `SingleHiddenVecClass` with `NeuralNetwork.ANN`, identification of `rhoMu` with `MeasureTheory.kyFanEDist`, and full proofs of Theorem 2.8 (`theorem_ffnn`) and Corollary 2.9 (`corollary_ffnn`) |
| `Papers.arxiv_2502_04518.JordanApprox` | §§2–3 | Single-step JRN approximation, finite-horizon stability, Theorem 2.11 (`theorem_jrn_universal_approx_compact`, `theorem_jrn_universal_approx_dynamical_system`, `theorem_jrn_universal_approx_fixed_trajectory`), counterexample to uniform measurable approximation, non-vacuity witness, exact JRN embedding into JLSTM (`JordanRNParam.rollout_toJordanLSTM_eq_toJordanRN`, `JordanRNParam.rollout_toJordanLSTM`), and Section 3 JLSTM universal approximation (`theorem_jlstm_universal_approx_compact`, `theorem_jlstm_zero_init_universal_approx_compact`, `theorem_jlstm_zero_init_unit_universal_approx_compact`, `theorem_jlstm_zero_init_continuous_universal_approx_compact`) |

## Paper-to-Lean Correspondence

| Paper Item | Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2502_04518.*`) |
| --- | --- | --- |
| Eq. (1), Eq. (6) | `main.tex:74–78, 193–198` | `DiscreteStateSpaceSystem`, `noisyStateSeq`, `noisyMeasSeq`, `detStateSeq`, `detMeasSeq` |
| Definition 2.1 | `main.tex:84–86` | `IsActivationFunction`, `IsUnitActivationFunction`, `isActivationFunction_iff_isSquashingOn` |
| Eq. (2) (ERN), Eq. (3) (JRN) | `main.tex:95–114` | `ElmanRN`, `JordanRN` |
| Definition 2.2 (`A^n`) | `main.tex:126–128` | `AffineFunClass` |
| Definition 2.3 (`Σ^n(σ)`, `Σ^{m,n}(σ)`) | `main.tex:130–136, 176` | `SingleHiddenClass`, `SingleHiddenVecClass` |
| Function classes `C^n`, `M^n`, `C^{m,n}`, `M^{m,n}` | `main.tex:141, 176` | `ContinuousFunClass`, `MeasurableFunClass`, `ContinuousVecFunClass`, `MeasurableVecFunClass` |
| Definition 2.4 (`ρ`-dense) & Definition 2.5 (compact uniform density) | `main.tex:145–154` | `IsRhoDense`, `compactSupDist`, `IsUniformlyDenseOnCompacts`, `compactSupDistVec`, `IsUniformlyDenseOnCompactsVec` |
| Definition 2.6 (`μ`-equivalence) | `main.tex:156–158` | `IsMuEquiv`, `isMuEquiv_iff_ae_eq` |
| Definition 2.7 (`ρ_μ`, `ρ_μ^n`) | `main.tex:160–167` | `rhoMu`, `rhoMuVec`, `rhoMu_eq_zero_of_isMuEquiv`, `rhoMu_eq_zero_iff_isMuEquiv` |
| Theorem 2.8 (FFNN UAT) | `main.tex:169–172` | `theorem_ffnn` (plus general `[a, b]` versions `theorem_ffnn_compact_general`, `theorem_ffnn_measure_general`) |
| Corollary 2.9 (Vector FFNN UAT) | `main.tex:174–177` | `corollary_ffnn` (plus general `[a, b]` versions `corollary_ffnn_compact_general`, `corollary_ffnn_measure_general`) |
| Definition 2.10 (`JRN^{m,n}(σ)`) | `main.tex:183–187` | `JordanRNParam`, `JRNClass`, `JordanRNParam.toANN`, `JordanRNParam.realize_toANN`, `JordanRNParam.toJordanRN_rollout` |
| Theorem 2.11 (JRN State Estimator UAT) | `main.tex:189–223` | `theorem_jrn_universal_approx_compact`, `theorem_jrn_universal_approx_dynamical_system`, `theorem_jrn_universal_approx_fixed_trajectory`, `counterexample_discontinuous_measurable_estimator_not_uniformly_approximable`, `exists_standing_hypotheses_witness` |
| Eq. (8) (ELSTM) | `main.tex:239–250` | `ElmanLSTM`, `ElmanLSTM.step_sigmoid_eq_lstmCell` |
| Eq. (9) (JLSTM) | `main.tex:254–265` | `JordanLSTM` |
| Section 3 JLSTM UAT claim | `main.tex:275` | `exists_jlstm_gate_points`, `JordanRNParam.toJordanLSTM`, `JordanRNParam.rollout_toJordanLSTM_eq_toJordanRN`, `JordanRNParam.rollout_toJordanLSTM`, `theorem_jlstm_universal_approx_compact`, `theorem_jlstm_zero_init_universal_approx_compact`, `theorem_jlstm_zero_init_unit_universal_approx_compact`, `theorem_jlstm_zero_init_continuous_universal_approx_compact` |
| Eqs. (10)–(12) (MSE, NMSE) | `main.tex:288–309` | `mseLoss`, `avgErrorAt`, `nmse`, `mseLoss_nonneg`, `avgErrorAt_nonneg`, `nmse_nonneg`, `nmse_eq_avg_avgErrorAt` |

## Shared Mathematical Infrastructure

The general Hornik–Stinchcombe–White (1989) universal approximation results for arbitrary
monotone squashing functions `σ : ℝ → [a, b]` (`a < b`) in both compact uniform and Ky Fan
convergence-in-measure topologies are formalized independently in
`PaperLib.NumericalAnalysis.NeuralNetwork.SquashingUniversal`.

## Formalization Notes

Source pinned: Avneet Kaur, Kirsten Morris, *State estimator design using Jordan based long
short-term memory networks*, `arXiv:2502.04518` (2025-02-06).

### 1. Theorem 2.11 (`main.tex:189–223`): Continuity Hypothesis for Uniform Compact Approximation

- **Location**: Theorem 2.11 statement (`main.tex:189–200`) and proof (`main.tex:202–223`).
- **Discrepancy**: The theorem statement assumes only that the state estimator update map
  $F : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^n$ is measurable (`main.tex:190`), while
  the proof invokes uniform $\sup$-norm approximation of $F$ on a compact set $K$ by a continuous
  neural network (Eq. (7), `main.tex:209–215`) and explicitly appeals to continuity of $F$
  (`main.tex:207`: *"and then use the continuity of $F$ to reach the conclusion"*; `main.tex:218`:
  *"Since $F$ is continuous, corresponding to the $\delta > 0$ in Eqn. (7)..."*).
  Uniform approximation on a compact set $K_0 \subseteq \mathbb{R}^n$ by elements of
  $\mathrm{JRN}^{m, n}(\sigma)$ with a continuous activation function $\sigma$ is impossible in
  general when $F$ is merely Borel measurable, because every uniform limit of continuous functions
  on $K_0$ is continuous.
- **Formalized counterexample**:
  `Papers.arxiv_2502_04518.counterexample_discontinuous_measurable_estimator_not_uniformly_approximable`
  proves (under standard Lean axioms) that for $n = m = 1$, $T = 1$, $f = h = \mathrm{id}$,
  compact initial-state domain $K_0 = [-1, 1]$, and the continuous unit activation function
  $\sigma = \mathrm{Real.sigmoid}$, the Borel-measurable estimator
  $F(x, y) = \mathbf{1}_{x \ge 0}$ cannot be approximated uniformly within $1/2$ on $K_0$ at
  $t = 1$ by any network in $\mathrm{JRN}^{1, 1}(\sigma)$.
- **Sharp repair and downstream results**:
  1. Adding continuity of $F$ (matching `main.tex:207, 218`) — together with continuity of $f$ and
     compactness of the initial-state/measurement sets — yields the full uniform finite-horizon
     approximation theorem on compact domains:
     `Papers.arxiv_2502_04518.theorem_jrn_universal_approx_compact` and
     `Papers.arxiv_2502_04518.theorem_jrn_universal_approx_dynamical_system`, with a joint
     non-vacuity witness on a nonlinear damped pendulum in
     `Papers.arxiv_2502_04518.exists_standing_hypotheses_witness`.
  2. For a single fixed initial state $x_0$ and initial estimate $\bar{x}_0$ over a finite horizon
     $T$, uniform approximation is not needed and the finite trajectory $(\bar{x}^{(t)})_{t \le T}$
     *is* approximable to arbitrary accuracy $\varepsilon > 0$ for any (possibly discontinuous)
     function $F$, via continuous interpolation on the finite trajectory set:
     `Papers.arxiv_2502_04518.theorem_jrn_universal_approx_fixed_trajectory`.
  3. All downstream Section 3 JLSTM universal approximation results follow from the repaired
     uniform theorem and are proved in
     `Papers.arxiv_2502_04518.theorem_jlstm_universal_approx_compact` (for arbitrary
     non-degenerate activation functions `IsActivationFunction a b σ` with `a < b`) and
     `Papers.arxiv_2502_04518.theorem_jlstm_zero_init_universal_approx_compact` (with zero
     initial cell state `c₀ = 0`, specialized to all unit activations and all continuous
     zero-crossing activations in
     `Papers.arxiv_2502_04518.theorem_jlstm_zero_init_unit_universal_approx_compact` and
     `Papers.arxiv_2502_04518.theorem_jlstm_zero_init_continuous_universal_approx_compact`).

### 2. Measurement-Index Alignment & Minor Manuscript Typos

- Equations (2), (3), (8), and (9) (`main.tex:97–110, 241–262`) feed $y^{(t+1)}$ at step $t+1$
  (updating $\hat{x}^{(t)}$ to $\hat{x}^{(t+1)}$), matching `ElmanRN.rolloutHidden`,
  `JordanRN.rollout`, and `JordanLSTM.rolloutPair`; Definition 2.10 and Theorem 2.11
  (`main.tex:185, 191, 206, 221`) index the measurement at step $t+1$ as $y^{(t)}$, matching
  `JordanRNParam.rollout` and `estimatorRollout`. Both conventions are related by a 1-step
  shift (`JordanRNParam.toJordanRN_rollout`, `JordanRNParam.rollout_toJordanLSTM_eq_toJordanRN`,
  and `JordanRNParam.rollout_toJordanLSTM`).
- Minor notational typos in `main.tex` (such as $\theta$ vs. $b$ for the hidden bias in
  Definition 2.10, `main.tex:185–186`, and requiring $a < b$ in the universal approximation
  theorems for non-degeneracy of an activation function $\sigma : \mathbb{R} \to [a, b]$ from
  Definition 2.1) do not affect the mathematical content and are handled cleanly in the
  formalization.
