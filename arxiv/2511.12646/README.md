# Global Synchronization Beyond Dense Graphs: The Case of Threshold Graphs

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results and proofs in:
Hongjin Wu and Ulrik Brandes, *Global synchronization beyond dense graphs: the case of threshold graphs* (`arXiv:2511.12646`, source snapshot `2026-06-16`).

## Formalization Notes

Source formalized: Hongjin Wu and Ulrik Brandes, *Global synchronization beyond dense graphs: the case of threshold graphs* (`arXiv:2511.12646`, source snapshot `2026-06-16`, `CC BY 4.0`).

### 1. Nondegeneracy Condition Omitted in Jacobian Stability Criterion

- **Compiled location**: Section 3.1, Proposition `\label{second-order1}` (`03_kuramoto.tex:20-28`).
- **Source claim**: The literal statement asserts that an equilibrium point $\boldsymbol{\theta} \in \mathbb{R}^n$ of the homogeneous Kuramoto model is Lyapunov stable whenever its Jacobian matrix $\boldsymbol{J}(\boldsymbol{\theta})$ is negative semidefinite, and its proof computes only the entries of $\boldsymbol{J}(\boldsymbol{\theta})$.
- **Note**: Even under all standing assumptions of the paper (connected, finite, unweighted simple graphs) and modulo global uniform phase shifts $\mathbb{R}\mathbf{1}$, negative semidefiniteness of $\boldsymbol{J}(\boldsymbol{\theta}^*)$ does not imply Lyapunov stability when $\ker \boldsymbol{J}(\boldsymbol{\theta}^*)$ strictly contains $\mathbb{R}\mathbf{1}$ (a degenerate equilibrium in the sense of the subsequent Remark at `03_kuramoto.tex:30-32`, as also reflected by Figure `\label{equivalence-gradient}` at `03_kuramoto.tex:93-108` placing local minima strictly inside second-order stationary points).
- **Formalized counterexample**: `Papers.arxiv_2511_12646.not_prop_second_order1_cycleGraph_four` (`Papers/arxiv_2511_12646/KuramotoStability.lean`) establishes on the connected $4$-cycle `SimpleGraph.cycleGraph 4` at the equilibrium $\boldsymbol{\theta}^* = (0, \pi/2, \pi, 3\pi/2)$ that:
  - `(SimpleGraph.cycleGraph 4).Connected`,
  - `IsEquilibrium (SimpleGraph.cycleGraph 4) θ*`,
  - `kuramotoJacobian (SimpleGraph.cycleGraph 4) θ* = 0` (so `-kuramotoJacobian (SimpleGraph.cycleGraph 4) θ*` is positive semidefinite),
  - yet `¬ IsLyapunovStable (SimpleGraph.cycleGraph 4) θ*`, because perturbations $\boldsymbol{\theta}_0 = (0, \pi/2 - s, \pi + s, 3\pi/2)$ have strictly lower energy than $\boldsymbol{\theta}^*$ ($E(\boldsymbol{\theta}_0) < 4$) while every equilibrium in a $1/4$-ball around $\boldsymbol{\theta}^*$ has energy $4$.
- **Amended formalization**:
  - `Papers.arxiv_2511_12646.isLyapunovStable_of_nondegenerate_jacobian` and `Papers.arxiv_2511_12646.isLyapunovStable_of_nondegenerate_posSemidef` (`Papers/arxiv_2511_12646/KuramotoStability.lean`) prove Lyapunov stability (and local minimality) under the sharp nondegeneracy hypothesis $\ker \boldsymbol{J}(\boldsymbol{\theta}^*) \subseteq \mathbb{R}\mathbf{1}$ (equivalently strict positivity of the Hessian quadratic form on $\{x \mid \sum_i x_i = 0\} \setminus \{0\}$).
  - `Papers.arxiv_2511_12646.isLyapunovStable_iff_isLocalMinimum` (`Papers/arxiv_2511_12646/KuramotoStability.lean`) establishes the unconditional Absil–Kurdyka characterization: an equilibrium is Lyapunov stable if and only if it is a local minimum of $E_G$.
  - Note that the main synchronization results of the paper (`\label{main}` and the windmill theorem) depend only on second-order stationarity (`IsSOSP`), so this discrepancy does not affect any subsequent theorem.

## Source & Attribution

- **Title**: *Global synchronization beyond dense graphs: the case of threshold graphs*
- **Author(s)**: Hongjin Wu, Ulrik Brandes
- **Copyright**: Copyright © 2026 Hongjin Wu, Ulrik Brandes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12646 (`arXiv:2511.12646v6`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers.arxiv_2511_12646` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or external black-box theorem postulates. The strict-saddle center-stable avoidance theorem (`volume_setOf_exists_tendsto_strictSaddle_eq_zero`), the Absil–Kurdyka stability equivalence (`isLyapunovStable_iff_isLocalMinimum`), and global Łojasiewicz gradient-flow convergence (`tendsto_equilibrium_of_isKuramotoSolution`) are all proved directly from `Mathlib`, `TauCeti`, and `PaperLib` foundations.

Open research problems and discussion remarks outside theorem scope (such as the unknown critical minimum-degree synchronization threshold $\mu_c \in [0.6875, 0.75]$ in Section 1.1 and the open questions in Section 7) are not formal claims and are excluded accordingly. For Proposition `\label{second-order1}` in Section 3.1, see `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2511_12646`, exported through `Papers/arxiv_2511_12646.lean`:

- [`Papers/arxiv_2511_12646/Defs.lean`](Papers/arxiv_2511_12646/Defs.lean): Kuramoto energy `kuramotoEnergy`, ODE vector field `kuramotoRHS`, trajectories `IsKuramotoSolution`, equilibria `IsEquilibrium`, FOSP/SOSP definitions, Jacobian and Hessian matrices, local minima `IsLocalMinimum`, Lyapunov stability `IsLyapunovStable`, planar phasors `phasor`, `PosCollinear`, `IsFullySynchronized`, `IsSecondOrderGloballySynchronizing`, `IsGloballySynchronizing`, `IsThresholdConstructible`, `IsClosedTwins`, geometric twins, and `windmillGraph`.
- [`Papers/arxiv_2511_12646/ThresholdGraphs.lean`](Papers/arxiv_2511_12646/ThresholdGraphs.lean): five-way characterization `tfae_isThresholdGraph`, density lemma `exists_thresholdGraph_card_edges`, Peled–Srinivasan degree-sequence majorization `isThresholdDegreeSeq_iff_not_strictlyMajorized`, and minimum-degree realizability `exists_thresholdGraph_connected_minDegree`.
- [`Papers/arxiv_2511_12646/KuramotoCalculus.lean`](Papers/arxiv_2511_12646/KuramotoCalculus.lean): smoothness and real-analyticity of `kuramotoEnergy`, gradient/Hessian formulas (`hessian_eq_kuramotoHessian`), quadratic-form identity, rotational kernel `J 1 = 0` and `H 1 = 0`, global Lipschitz constants, zero-energy characterization of synchronized states, and graph-isomorphism invariance.
- [`Papers/arxiv_2511_12646/VectorGeometry.lean`](Papers/arxiv_2511_12646/VectorGeometry.lean): geometric equilibrium characterization `eq_vec`, local-coherence normalization identity, and second-order phasor alignment `stable_eq` with `stable_eq_of_neighbors_sync`.
- [`Papers/arxiv_2511_12646/SyncPrimitives.lean`](Papers/arxiv_2511_12646/SyncPrimitives.lean): unit-phasor trichotomy `false_twins`, `sync_twins`, closed-twin synchronization `cor_twins_sync`, second-order windmill synchronization `isSecondOrderGloballySynchronizing_windmillGraph`, and synchronous pendant extension `sync_implies_common_alignment` and `pendant_sync`.
- [`Papers/arxiv_2511_12646/KuramotoStability.lean`](Papers/arxiv_2511_12646/KuramotoStability.lean): local-minimum stationarity, `C_4` counterexample `not_prop_second_order1_cycleGraph_four`, repaired nondegenerate Jacobian/Hessian stability criteria, and the Absil–Kurdyka equivalence `isLyapunovStable_iff_isLocalMinimum`.
- [`Papers/arxiv_2511_12646/CenterStableNull.lean`](Papers/arxiv_2511_12646/CenterStableNull.lean): shifted hyperbolic spectral splitting, Lyapunov–Perron reverse-Lipschitz projection estimate, local trapped nullity, Lindelöf subcover, and Lipschitz backward-flow pullback proving `volume_setOf_exists_tendsto_strictSaddle_eq_zero`.
- [`Papers/arxiv_2511_12646/ThresholdSync.lean`](Papers/arxiv_2511_12646/ThresholdSync.lean): explicit 8-step proof for the prototype graph `01010101` (`isSecondOrderGloballySynchronizing_prototype01010101`) and general backward-induction theorem `isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected` (`\label{main}`, second-order part).
- [`Papers/arxiv_2511_12646/LojasiewiczFlow.lean`](Papers/arxiv_2511_12646/LojasiewiczFlow.lean): global Kuramoto trajectory convergence `tendsto_equilibrium_of_isKuramotoSolution` via $2\pi\mathbb{Z}^V$ compactification and the real-analytic Łojasiewicz gradient inequality, plus `isGloballySynchronizing_of_isSecondOrderGloballySynchronizing`.
- [`Papers/arxiv_2511_12646/GlobalSync.lean`](Papers/arxiv_2511_12646/GlobalSync.lean): final global synchronization results `isGloballySynchronizing_of_isThresholdGraph_of_connected` and `thresholdGraph_sync_pair`, `{P_4, C_4, 2K_2}`-free corollary, `isGloballySynchronizing_windmillGraph`, `isGloballySynchronizing_prototype01010101`, density/minimum-degree global synchronization corollaries, and sparse/dense extremes (`starGraph`, complete graph `⊤`).
