# Convex Semidefinite Tensor Optimization and Quantum Entanglement (`arXiv:2511.05258v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, algorithms,
worked examples, and quantum entanglement applications from *Convex semidefinite tensor
optimization and quantum entanglement* by Liding Xu, Ye-Chao Liu, and Sebastian Pokutta.

## Formalization Notes

### Source Paper formalization notes (`arXiv:2511.05258v1`)

This file documents mathematical and typographic discrepancies encountered in the source TeX
(`paperv2.tex`) of Liding Xu, Ye-Chao Liu, and Sebastian Pokutta, *Convex semidefinite tensor
optimization and quantum entanglement* (`arXiv:2511.05258v1`), together with the corresponding
Lean 4 counterexamples and amended statements in `Papers/arxiv_2511_05258/`.

### 1. Proposition 2 (`paperv2.tex:475`): Dual-Cone Strict Inclusion Requires Two Modes $\ge 2$

- **Source text**: Asserts $\mathrm{PSDT}_{\mathbb{F}}^*(\mathbf{d}) \supsetneq
  \mathrm{PSDT}_{\mathbb{F}}(\mathbf{d})$ for all $m \ge 2$ without restricting the subsystem
  dimensions $d_k$.
- **Analysis**: When at most one subsystem has dimension $\ge 2$ (for example $\mathbf{d} = (2, 1)$
  at $m = 2$), the multipartite tensor space is isometric to a single-party matrix space and the
  PSD tensor cone is self-dual. Strict inclusion holds if and only if all $d_k > 0$ and at least
  two distinct modes satisfy $d_k \ge 2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_05258.isSelfDual_realPsdtCone_two_one` (`EntanglementWitness.lean`)
  - `Papers.arxiv_2511_05258.isSelfDual_hermPsdtCone_two_one` (`EntanglementWitness.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2511_05258.realPsdtCone_lt_innerDual_iff` (`EntanglementWitness.lean`)
  - `Papers.arxiv_2511_05258.hermPsdtCone_lt_innerDual_iff` (`EntanglementWitness.lean`)

### 2. Lemma 1, `(LSDTO)`, `(C)`, and `(DRelDSDTO)` (`paperv2.tex:530, 540, 645, 647, 734`): Objective Variable `z` vs. `y` / `Ψ(x)`

- **Source text**: Primal `(SDTO)` (`paperv2.tex:379`), dual `(DSDTO)` (`paperv2.tex:462`), and
  lifted `(L)` (`paperv2.tex:660`) place the linear objective $\langle c, z \rangle$ on $z \in
  \mathcal{Z}$ with $c \in \mathcal{V}_{\mathcal{Z}}$ and constraint $y = \mathcal{A}(z) + b \in
  \mathcal{T}$, whereas Lemma 1 (`paperv2.tex:530`), `(LSDTO)` (`paperv2.tex:540`), `(C)`
  (`paperv2.tex:645, 647`), and `(DRelDSDTO)` (`paperv2.tex:734`) write $\langle c, y \rangle$ or
  $\langle c, \Psi(x) \rangle$.
- **Analysis**: In general $\mathcal{V}_{\mathcal{Z}}$ and $\mathcal{V}_{\mathcal{T}}$ are distinct
  spaces (for instance $\mathcal{V}_{\mathcal{Z}} = \mathbb{R}$ and $\mathcal{V}_{\mathcal{T}} =
  \mathbb{H}^{\mathbf{d}}$ in the entanglement robustness `Threshold` program), and even when
  $\mathcal{V}_{\mathcal{Z}} = \mathcal{V}_{\mathcal{T}}$, $\langle c, y \rangle = \langle c,
  \mathcal{A}(z) + b \rangle$ differs from $\langle c, z \rangle$ whenever $\mathcal{A} \ne
  \mathrm{Id}$ or $b \ne 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_05258.counterexample_L530_primalObjective_typo` (`SDTODuality.lean`)
  - `Papers.arxiv_2511_05258.counterexample_L540_L734_objective_typo` (`SDTODuality.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2511_05258.liftedOptValReal_eq_primalOptVal` (`SDTODuality.lean`)
  - `Papers.arxiv_2511_05258.liftedOptValHerm_eq_primalOptVal` (`SDTODuality.lean`)
  - `Papers.arxiv_2511_05258.relaxedDualOptVal_le_dualRelaxedOptVal` (`SDTODuality.lean`)

### 3. Proposition 3 (`paperv2.tex:560, 565–574`): Unnormalized Cone vs. Unit-Trace `(BSS)` Lower Bound

- **Source text**: Defines `(LM)` (`paperv2.tex:560`) by $\min_{y \in \mathrm{PSDT}_{\mathbb{F}}
  (\mathbf{d})} \langle y^*, y \rangle$ over the unnormalized cone and asserts in Proposition 3
  (`paperv2.tex:566`) that any lower bound $\underline{b}$ on `(LM)` yields $\mathrm{ub}_{\mathrm{relax}}
  + \underline{b} \le \mathrm{opt}$. Later (`paperv2.tex:823–831`) `(LM)` is normalized to `(BSS)`
  over unit-trace separable states.
- **Analysis**: Over the unnormalized cone $\mathrm{PSDT}_{\mathbb{F}}(\mathbf{d})$, the infimum is
  $-\infty$ whenever $y^* \notin \mathrm{PSDT}_{\mathbb{F}}^*(\mathbf{d})$. When $\underline{b}$ is
  instead a lower bound over unit-trace states (`BSS`), $\mathrm{ub}_{\mathrm{relax}} + \underline{b}
  \le \mathrm{opt}$ requires primal feasible tensors $y = \mathcal{A}(z) + b$ to have unit trace
  (or trace $\le 1$ when $\underline{b} \le 0$).
- **Lean counterexamples**:
  - `Papers.arxiv_2511_05258.sInf_inner_coneT_eq_bot_of_not_mem_innerDual` (`SDTODuality.lean`)
  - `Papers.arxiv_2511_05258.unboundedTraceCounterexample_violates_L566` (`SDTODuality.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2511_05258.ConicTensorProgram.le_primalOptVal_of_normalized_lower_bound`
    (`SDTODuality.lean`)
  - `Papers.arxiv_2511_05258.ConicTensorProgram.relaxedDualOptVal_add_le_primalOptVal_of_normalized_lower_bound`
    (`SDTODuality.lean`)

### 4. Example 2 (`paperv2.tex:604`): Missing $1 / \bar{d}$ Factor in Relaxed `Threshold` Dual Constraint

- **Source text**: Writes the dual constraint of the relaxed `Threshold` problem as
  $1 + \langle y^*, \varphi - \mathrm{Id} \rangle \ge 0$ (`paperv2.tex:604`).
- **Analysis**: Because the primal affine map in `Threshold` (`paperv2.tex:448`) is
  $z(\mathrm{Id} / \bar{d} - \varphi) + \varphi$ with $\bar{d} = \prod_{k=1}^m d_k$, the adjoint
  pairing requires $1 + \langle y^*, \varphi - \mathrm{Id} / \bar{d} \rangle \ge 0$. On the
  2-qubit Bell state ($\bar{d} = 4$), the unnormalized constraint caps the dual objective at
  $1 / 3$ rather than the true optimum $2 / 3$.
- **Lean counterexample**:
  - `Papers.arxiv_2511_05258.bell_L604_counterexample` (`SDTODuality.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2511_05258.mem_relaxedDualFeasible_thresholdProgram_iff` (`SDTODuality.lean`)
  - `Papers.arxiv_2511_05258.primalOptVal_thresholdProgram_ghzState` (`SDTODuality.lean`)

### 5. Lemma 2 (`paperv2.tex:737–743`): Heuristic Dual Bound Inequality vs. Equality

- **Source text**: Claims $\mathrm{ub}_{\mathrm{heur}} \ge \mathrm{ub}_{\mathrm{relax}}$, with
  equality whenever the active ray set $R(x)$ is affinely independent and $\mathcal{A}$ is
  injective.
- **Analysis**: In `(DRelDSDTO)` (`paperv2.tex:733–735`), $(z, \lambda) \in \mathcal{Z} \times
  \mathbb{R}_+^{|P|}$ are optimization variables rather than fixed at $(z_0, \lambda(x))$. Even in
  dimension $D = 1$ with singleton $R(x) = \{I\}$ (linearly and affinely independent) and
  $\mathcal{A} = \mathrm{id}$ (injective), $\mathrm{ub}_{\mathrm{heur}} = \langle c, z_0 \rangle$
  can strictly exceed $\mathrm{ub}_{\mathrm{relax}}$ whenever $z_0$ is suboptimal on the
  restricted cone.
- **Lean counterexample**:
  - `Papers.arxiv_2511_05258.counterexample_lem_pair_equality_false` (`ActiveRayPairing.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2511_05258.relaxedDualOptVal_realActiveRays_le` (`ActiveRayPairing.lean`)
  - `Papers.arxiv_2511_05258.relaxedDualOptVal_hermActiveRays_le` (`ActiveRayPairing.lean`)
  - `Papers.arxiv_2511_05258.relaxedDualOptVal_realActiveRays_eq_iff`
    (`ActiveRayPairing.lean`)

### 6. Algorithm 3 Step 8 and Proposition 4 (`paperv2.tex:793, 801–806`): Active Ray Pruning and $4D + 2$ Bound

- **Source text**: Step 8 of Algorithm 3 (`paperv2.tex:793`) retains $P_{k+1} := \{p \in P''_k :
  \lambda_p > 0\}$ for any optimal multiplier vector $\lambda$, and Proposition 4
  (`paperv2.tex:802`) concludes $|P'_k| \le 4D + 2$ for the intermediate active set $P'_k = P_k
  \cup R(x'_k)$.
- **Analysis**: If $(z, \lambda)$ is a non-basic optimal solution of `(DRelDSDTO)`, arbitrarily
  many parallel or linearly dependent rays can carry strictly positive multipliers $\lambda_p > 0$,
  allowing $|P_{k+1}|$ (and hence $|P'_{k+1}| = |P_{k+1} \cup R(x'_{k+1})|$) to exceed $4D + 2$.
  Selecting a basic feasible conic Carathéodory support subset of size $|P_{k+1}| \le D$ restores
  $|P'_k| = |P_k \cup R(x'_k)| \le D + r \le 3D + 1 \le 4D + 2$ whenever $r \le 2D + 1$ (over both
  $\mathbb{R}$ and $\mathbb{C}$).
- **Lean counterexample**:
  - `Papers.arxiv_2511_05258.counterexample_nonbasic_active_set_exceeds_4D_plus_2`
    (`ActiveSetPruning.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2511_05258.exists_basic_active_subset` (`ActiveSetPruning.lean`)
  - `Papers.arxiv_2511_05258.card_union_realActiveRays_le` (`ActiveSetPruning.lean`)
  - `Papers.arxiv_2511_05258.card_union_hermActiveRays_le` (`ActiveSetPruning.lean`)

### 7. Section 4.1.1 (`paperv2.tex:876, 892`): Symmetric Subspace Projector Invariance on Pure vs. Mixed Product States

- **Source text**: States that for any product state $\rho_{AB} = \rho_A \otimes \rho_B$, the
  extension $\rho_{AB_{[\ell]}} = \rho_A \otimes \rho_B^{\otimes \ell}$ satisfies Bose symmetric
  projector invariance $(\mathrm{Id} \otimes \Pi)\rho_{AB_{[\ell]}}(\mathrm{Id} \otimes \Pi) =
  \rho_{AB_{[\ell]}}$.
- **Analysis**: Permutation conjugation invariance holds for every mixed state $\rho_B$, whereas
  two-sided symmetric-subspace projection $(\mathrm{Id} \otimes \Pi)(\rho_A \otimes \rho_B^{\otimes
  \ell})(\mathrm{Id} \otimes \Pi) = \rho_A \otimes \rho_B^{\otimes \ell}$ holds on pure states
  $\rho_B = v v^\dagger$ (and therefore extends to all $\mathrm{Sep}(d_{AB})$ by convex
  combinations of pure product states), but fails on mixed $\rho_B = \frac{1}{2} I_2$ at $\ell = 2$
  (where the projected trace is $3 / 4 \ne 1$).
- **Lean counterexample**:
  - `Papers.arxiv_2511_05258.mixedProductExtCounterexample_not_symProj_invariant`
    (`DPSHierarchy.lean`)
  - `Papers.arxiv_2511_05258.mixedProductExtCounterexample_perm_invariant` (`DPSHierarchy.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2511_05258.kronecker_symProj_sandwich_outerSelf` (`DPSHierarchy.lean`)
  - `Papers.arxiv_2511_05258.separableStates_subset_dpsSet` (`DPSHierarchy.lean`)

### 8. Proof of Theorem 1 (`paperv2.tex:1006`): Non-Hermitian $2 \times 2$ Test Matrix $E'$

- **Source text**: Defines $E' = \begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}$ as a Hermitian PSD
  test matrix to extract $U'_{11} + U'_{22} + 2 V'_{12} \ge 0$.
- **Analysis**: The real skew-off-diagonal matrix $\begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}$
  is not Hermitian; using the Hermitian rank-1 PSD matrix
  $\begin{pmatrix} 1 & i \\ -i & 1 \end{pmatrix} = v v^\dagger$ with $v = (1, -i)^\top$ yields the
  intended inequality $U'_{11} + U'_{22} \pm 2 V'_{12} \ge 0$.
- **Lean counterexample**:
  - `Papers.arxiv_2511_05258.typo_E'_not_isHermitian` (`ComplexMcCormick.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2511_05258.eq_implieq_of_cond3` (`ComplexMcCormick.lean`)
  - `Papers.arxiv_2511_05258.thm_implication` (`ComplexMcCormick.lean`)

### 9. Equations `(24b)` and `(28b, 28d)` (`paperv2.tex:1058–1059, 1211–1216`): McCormick Envelope Bound Direction and Violation Sign

- **Source text**: Equation `(24b)` (`paperv2.tex:1058–1059`) writes $\mu_{AB} \le a - a'$ with
  $a \in \mathrm{under}(u_A u_B)$ and $a' \in \mathrm{over}(v_A v_B)$ (repeating the lower-bound
  quantifiers from `(24a)` instead of $a \in \mathrm{over}(u_A u_B)$ and $a' \in
  \mathrm{under}(v_A v_B)$). Equations `(28b)` and `(28d)` (`paperv2.tex:1211–1216`) repeat the
  swapped quantifiers and apply $\max$ instead of $\min$ to upper-bound slack differences.
- **Analysis**: For $\mu_{AB} = u_A u_B - v_A v_B$, valid upper bounds subtract a lower envelope of
  $v_A v_B$ from an upper envelope of $u_A u_B$, and upper-bound violation of $\mu_{AB} \le
  \min_{a, a'} (a - a')$ is $\max\{\mu_{AB} - \min_{a, a'}(a - a'), 0\}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_05258.not_verbatimMcCormick1059_unitBox_half` (`ComplexMcCormick.lean`)
  - `Papers.arxiv_2511_05258.exists_densitySet_not_verbatimMcCormick1059`
    (`ComplexMcCormick.lean`)
  - `Papers.arxiv_2511_05258.verbatimViolateTerm2L1211_pos_on_valid` (`ComplexMcCormick.lean`)
  - `Papers.arxiv_2511_05258.verbatimMaxOverTerm2_zero_on_invalid` (`ComplexMcCormick.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2511_05258.aggMcCormickValid_of_mem_eq` (`ComplexMcCormick.lean`)
  - `Papers.arxiv_2511_05258.mcconsTotalViolation_eq_zero_iff_aggMcCormickValid`
    (`ComplexMcCormick.lean`)

### 10. Equation `(26)` (`paperv2.tex:1128–1131`): Subset Partial Trace Diagonal Contraction

- **Source text**: Writes the subset partial trace $\mathrm{tr}_S(Z)$ as a sum over all pairs
  $(i_k, j_k) \in [d_k]^2$ for $k \in S$ rather than contracting along the diagonal $i_k = j_k$.
- **Analysis**: Summing over off-diagonal entries $i_k \ne j_k$ fails to preserve matrix trace: on
  $v v^\dagger$ with $v = (1, -1)^\top$ (trace $2$), the double sum evaluates to $0 \ne 2$.
  Contracting $i_k = j_k$ for $k \in S$ preserves both trace and positive semidefiniteness.
- **Lean counterexample**:
  - `Papers.arxiv_2511_05258.verbatimDoubleSumL1131_fails_trace` (`TensorRLT.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2511_05258.trace_partialTraceSubset` (`TensorRLT.lean`)
  - `Papers.arxiv_2511_05258.posSemidef_partialTraceSubset` (`TensorRLT.lean`)
  - `Papers.arxiv_2511_05258.evalExtWord_eq_partialTrace_partialTranspose` (`TensorRLT.lean`)

### 11. Section 4.1.4 Item `(b)` (`paperv2.tex:1191`): DPS Partial-Trace Projection Recovery for $\ell \ge 3$

- **Source text**: States that applying tensor RLT to $\mathcal{F}' = (\rho_A, \rho_B) \cup
  (\mathrm{tr}(\rho_B) - 1)_{k \in [2:\ell]}$ yields the 2-term equality
  $\mathrm{tr}_{B_{[2:\ell]}}(\rho_{AB_{[\ell]}}) - \rho_{AB} = 0$.
- **Analysis**: For $\ell = 2$, expanding $(\rho_A, \rho_B, \mathrm{tr}(\rho_B) - 1)$ gives exact
  2-term recovery $\mathrm{tr}_{B_2}(\rho_{AB_{[2]}}) - \rho_{AB} = 0$. For $\ell \ge 3$, however,
  expanding $\prod_{k=2}^\ell (\mathrm{tr}(\rho_B) - 1)$ produces $2^{\ell - 1}$ monomials (at
  $\ell = 3$, the 4-term equality $\mathrm{tr}_{B_2, B_3}(\rho_{AB_{[3]}}) - 2\,\mathrm{tr}_{B_2}
  (\rho_{AB_{[2]}}) + \rho_{AB} = 0$), which neither implies nor is implied by
  $\mathrm{tr}_{B_{[2:3]}}(\rho_{AB_{[3]}}) = \rho_{AB}$ on density-matrix assignments unless paired
  with lower-level projections. Stepwise 2-term RLT constraints on $(\rho_A) \cup
  (\rho_B)_{k \in [j]} \cup (\mathrm{tr}(\rho_B) - 1)$ for $1 \le j < \ell$ telescope to
  $\mathrm{tr}_{B_{[2:\ell]}}(\rho_{AB_{[\ell]}}) = \rho_{AB}$ for all $\ell \ge 1$.
- **Lean counterexample**:
  - `Papers.arxiv_2511_05258.verbatim_L1191_counterexample` (`TensorRLTDPS.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2511_05258.length_expandFactorAtoms_dpsTraceAtoms` (`TensorRLTDPS.lean`)
  - `Papers.arxiv_2511_05258.dpsTraceAtoms_two_linearized_eq_zero_iff` (`TensorRLTDPS.lean`)
  - `Papers.arxiv_2511_05258.extPartialTrace_of_telescopic_rlt` (`TensorRLTDPS.lean`)

### 12. Section 4.3 (`paperv2.tex:1240–1245`): Alternating Spectral Heuristic Sign Direction

- **Source text**: States that each alternating heuristic step maximizes
  $\langle \chi, \bigotimes_{k \in [m]} X_k \rangle$ over $X_{k'} \in \mathbb{D}^{d_{k'}}$
  (`paperv2.tex:1240–1242`), and then describes the optimal rank-1 solution as $x x^\dagger$
  where $x$ is a unit eigenvector corresponding to the *most negative eigenvalue* of the
  contracted matrix $\chi_{k'}$ (`paperv2.tex:1245`).
- **Analysis**: Minimizing $\langle \chi_{k'}, X_{k'} \rangle$ (the `(BSS)` direction) is attained
  by the unit eigenvector for the minimum (most negative) eigenvalue of $\chi_{k'}$, whereas
  maximizing $\langle \chi_{k'}, X_{k'} \rangle$ is attained by the unit eigenvector for the
  maximum eigenvalue. Both spectral update directions are proved in `ComplexMcCormick.lean`,
  together with a separating witness on $\mathrm{diag}(1, -1)$.
- **Lean witness**:
  - `Papers.arxiv_2511_05258.alternating_spectral_sign_witness` (`ComplexMcCormick.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2511_05258.alternating_min_update_optimal` (`ComplexMcCormick.lean`)
  - `Papers.arxiv_2511_05258.alternating_max_update_optimal` (`ComplexMcCormick.lean`)

## Source & Attribution

- **Title**: *Convex semidefinite tensor optimization and quantum entanglement*
- **Author(s)**: Liding Xu, Ye-Chao Liu, Sebastian Pokutta
- **Copyright**: Copyright © 2025 Liding Xu, Ye-Chao Liu, Sebastian Pokutta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.05258 (`arXiv:2511.05258v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical sections of the preprint (Sections 1–4, covering multipartite real symmetric and
complex Hermitian PSD tensor cones, conic duality for semidefinite tensor optimization, lifted
augmented-Lagrangian ADMM, iterative active-ray cutting-plane refinement, the Best Separable State
problem, Doherty–Parrilo–Spedalieri and dichotomy-tree hierarchies, complex bilinear McCormick
relaxations, violating spatial branch-and-bound rules, and the tensor Reformulation-Linearization
Technique) are formalized over general multipartite mode counts $m$ and subsystem dimension tuples
$\mathbf{d} = (d_1, \dots, d_m)$.

Section 5 consists of numerical benchmark tables and solver runtime comparisons (`MOSEK`, `SDPA`,
and C++/Julia prototypes); its analytical test family (the $m$-qubit GHZ entanglement robustness
`Threshold` program with exact optimal value $1 - 1 / (1 + 2^{m-1})$ for all $m \ge 2$) is proved
in `SDTODuality.lean`. Source-paper boundary conditions and typographic discrepancies, together
with their compiled Lean counterexamples and amended statements, are documented in `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Multipartite real/Hermitian tensor spaces, rank-1 product tensors, density matrices, conic programs, dichotomy trees, McCormick boxes, RLT alphabets, GHZ/Bell states |
| `PSDTensorCone.lean` | `ProperCone` structure of $\mathrm{PSDT}_{\mathbb{R}}(\mathbf{d})$ and $\mathrm{PSDT}_{\mathbb{C}}(\mathbf{d})$ (`Proposition 1`), Carathéodory factorization bounds, smooth lift maps |
| `PSDTensorDuality.lean` | Inner-dual PSD tensor cones, extreme-ray characterizations, interiority of the identity and maximally mixed state |
| `EntanglementWitness.lean` | Self-duality vs. strict dual-cone inclusion (`Proposition 2`), hyperplane entanglement witnesses, Bell witness separation |
| `SDTODuality.lean` | Primal/dual `(SDTO)`/`(DSDTO)` conic duality, outer-cone relaxations (`Lemma 1`, `Proposition 3`), exact $m$-qubit GHZ `Threshold` value (`Examples 1–2`) |
| `LiftedADMM.lean` | Smooth lifted formulation `(L)`, augmented Lagrangian saddle-point optimality, `LADMM` $x$-/$z$-/dual updates (`Algorithm 1`), closed-form `Threshold` $z$-step (`Example 3`) |
| `ActiveRayPairing.lean` | Active rank-1 ray sets `R(x)`, multiplicity-weighted decompositions, restricted heuristic dual `(DRelDSDTO)` (`Lemma 2`), sharp equality characterization and counterexample |
| `CuttingPlane.lean` | Cutting-plane algorithm (`Algorithm 2`, `algo.dual`) termination optimality, strict cut-generation progress, Lagrangian lower bounds, and non-vacuity witnesses |
| `IterativeRefinement.lean` | Iterative refinement (`Algorithm 3`), monotonic dual bound improvement with independent LADMM and CP iterates (`Proposition 4`), and crossover (`Remark 3`) |
| `ActiveSetPruning.lean` | Two-step IR non-vacuity witnesses, basic Carathéodory active-set pruning (`Proposition 4`, $\le 4D + 2$), and non-basic active-set counterexample |
| `DPSHierarchy.lean` | `(BSS)` scaling equivalence, lifted separable-state convex hull (`Proposition 5`), bipartite `DPS` hierarchy (`Remark 4`), dichotomy-tree `(DDPS)` and `(RMMR)` relaxations (`Proposition 6`) |
| `ComplexMcCormick.lean` | Hermitian trace/PSD entrywise hierarchy (`Theorem 1`), complex bilinear McCormick envelopes, violating sBB branching (`Proposition 8`), spectral alternating updates |
| `TensorRLT.lean` | Kronecker RLT, tensor McCormick dominance (`Proposition 7`, `Theorem 2`), subset partial trace and partial transpose, monomial alphabet rewriting (`Theorem 3`) |
| `TensorRLTRecovery.lean` | Tensor RLT Steps 2–4 expansion, rewriting, and linearization soundness, worked 4-term RLT equality (`Example 4`) |
| `TensorRLTDPS.lean` | Tensor RLT recovery of `DPS` positivity, partial-trace projection (including `L1191` counterexample and telescopic repair), and `PPT` constraints |

## Paper-to-Lean Correspondence

| Paper Item | Location in `paperv2.tex` | Lean Declarations | Module |
|:--- |:--- |:--- |:--- |
| Multipartite tensor spaces $\mathcal{S}^{\mathbf{d}}, \mathbb{H}^{\mathbf{d}}$, product tensors | §1, §1.2, §2.1 (`L356–452`) | `RealTensorSpace`, `HermTensorSpace`, `realProdTensor`, `hermProdTensor`, `hermDensityProd` | `Defs.lean` |
| PSD tensor cones $\mathrm{PSDT}_{\mathbb{F}}(\mathbf{d})$ & separable states $\mathrm{Sep}(\mathbf{d})$ | §1 (`L360–375`) | `realPsdtCone`, `hermPsdtCone`, `separableStates`, `separableStates_eq_convexHull_pure` | `PSDTensorCone.lean` |
| **Proposition 1** (Proper cone & compact rank-$r$ smooth lift) | §2.1 (`L438–452`) | `realPsdtCone`, `hermPsdtCone`, `isSalient_realPsdtCone`, `isSalient_hermPsdtCone`, `isSolid_hermPsdtCone`, `isCompactFactorizationSizeReal_finrank`, `isCompactFactorizationSizeHerm_finrank`, `range_realLiftMap_eq_realPsdtCone`, `range_hermLiftMap_eq_hermPsdtCone` | `PSDTensorCone.lean`, `PSDTensorDuality.lean` |
| `(SDTO)` & `(DSDTO)` conic programs, `Threshold` example (**Example 1**) | §1, §2, §2.1 (`L376–463`) | `ConicTensorProgram`, `primalOptVal`, `dualOptVal`, `thresholdProgram`, `ghzState`, `bellState` | `Defs.lean`, `SDTODuality.lean` |
| **Proposition 2** (Dual cone $\mathrm{PSDT}_{\mathbb{F}}^*(\mathbf{d})$ & strict inclusion) | §2.1 (`L470–508`) | `mem_innerDual_realPsdtCone_iff`, `mem_innerDual_hermPsdtCone_iff`, `realPsdtCone_le_innerDual`, `hermPsdtCone_le_innerDual`, `realPsdtCone_lt_innerDual_iff`, `hermPsdtCone_lt_innerDual_iff`, `isSelfDual_hermPsdtCone_two_one` | `PSDTensorDuality.lean`, `EntanglementWitness.lean` |
| Entanglement witnesses & geometric Hahn–Banach separation | §2.1 (`L510–518`) | `IsEntanglementWitnessFor`, `exists_entanglementWitness_of_not_mem_separableStates`, `bellWitness_isEntanglementWitness`, `bellState_not_mem_separableStates` | `EntanglementWitness.lean` |
| **Lemma 1** & outer-cone relaxation `(RelSDTO)` / `(RelDSDTO)` | §2.2 (`L525–556`) | `dualOptVal_le_primalOptVal`, `HasPrimalSlater.dualOptVal_eq_primalOptVal`, `HasDualSlater.dualOptVal_eq_primalOptVal`, `liftedOptValReal_eq_primalOptVal`, `liftedOptValHerm_eq_primalOptVal`, `relaxedDualOptVal_eq_dualRelaxedOptVal_of_primalSlater` | `SDTODuality.lean` |
| **Proposition 3** (Dual shift lower bound via `(LM)` / `(BSS)`) | §2.2 (`L557–585`) | `ConicTensorProgram.le_primalOptVal_of_normalized_lower_bound`, `ConicTensorProgram.relaxedDualOptVal_add_le_primalOptVal_of_normalized_lower_bound`, `sInf_inner_coneT_eq_bot_of_not_mem_innerDual`, `unboundedTraceCounterexample_violates_L566` | `SDTODuality.lean` |
| **Example 2** (relaxed `Threshold` & exact $m$-qubit GHZ value) | §2.2 (`L596–606`), §5.2 (`L1262`) | `mem_relaxedDualFeasible_thresholdProgram_iff`, `primalOptVal_thresholdProgram_ghzState`, `primalOptVal_thresholdProgram_bellState`, `bell_L604_counterexample` | `SDTODuality.lean` |
| Lifted smooth problem `(L)`, spurious local minima, `LADMM` (**Algorithm 1**, **Example 3**) | §3.1 (`L615–715`) | `IsSmoothLift`, `IsSmoothLift.sInf_liftedObjective_eq`, `exists_compact_spuriousLocalMin`, `augLagrangian`, `IsLagrangianSaddlePoint.isConstrainedOptimal`, `augLagrangian_next_le`, `isLagrangianSaddlePoint_of_ladmm_fixedPoint`, `thresholdProgram_zStep_closedForm` | `LiftedADMM.lean` |
| **Lemma 2** (active-ray restricted dual `(DRelDSDTO)`) | §3.2 (`L720–752`) | `realActiveRays`, `hermActiveRays`, `relaxedDualOptVal_realActiveRays_le`, `relaxedDualOptVal_hermActiveRays_le`, `relaxedDualOptVal_realActiveRays_eq_iff`, `counterexample_lem_pair_equality_false`, `witness_lem_pair_equality` | `ActiveRayPairing.lean` |
| Cutting-Plane (**Algorithm 2**), Iterative Refinement (**Algorithm 3**), **Proposition 4** ($4D + 2$ active-ray bound), **Remark 3** (crossover) | §3.2 (`L747–814`) | `IsCPTerminationOptimal`, `IsCPCutProgress.relaxedDualFeasible_ssubset_and_optVal_le`, `witness_isCPTerminationOptimal`, `witness_isCPCutProgress`, `IsIRStepReal.dualRelaxedOptVal_le`, `IsIRStepReal.relaxedDualOptVal_le_of_strongDuality`, `IsIRStepHerm.dualRelaxedOptVal_le`, `IsIRStepHerm.relaxedDualOptVal_le_of_strongDuality`, `witness_isIRStepReal_two_steps`, `witness_isIRStepHerm_two_steps`, `exists_basic_active_subset`, `card_union_realActiveRays_le`, `card_union_hermActiveRays_le`, `counterexample_nonbasic_active_set_exceeds_4D_plus_2`, `crossover_primalFeasible_and_primalOptVal_le` | `CuttingPlane.lean`, `IterativeRefinement.lean`, `ActiveSetPruning.lean` |
| `(BSS)` scaling, **Proposition 5**, bipartite `DPS` hierarchy (**Remark 4**) | §4, §4.1.1 (`L822–916`) | `bssOptVal`, `bss_scaling_equivalence`, `separableStates_eq_convexHull_hermDensityProd`, `dpsSet`, `convex_dpsSet`, `separableStates_subset_dpsSet`, `dpsSet_antitone`, `dpsSet_one_eq_ppt`, `mixedProductExtCounterexample_not_symProj_invariant` | `DPSHierarchy.lean` |
| Dichotomy-tree `(DDPS)`, `(RMMR)` hierarchy (**Proposition 6**) | §4.1.2 (`L919–977`) | `DichotomyTree`, `IsValidDichotomyTree`, `ddpsSet`, `convex_ddpsSet`, `separableStates_subset_ddpsSet`, `rmmrSet`, `separableStates_subset_rmmrSet` | `Defs.lean`, `DPSHierarchy.lean` |
| **Theorem 1** (entrywise bounds from density-matrix conditions) | §4.1.3 (`L980–1025`) | `cond1`, `cond2`, `cond3`, `cond4`, `cond1_imp_cond2`, `cond2_imp_cond3`, `cond3_imp_cond4`, `eq_implieq_of_cond3`, `thm_implication`, `typo_E'_not_isHermitian` | `ComplexMcCormick.lean` |
| Complex bilinear McCormick relaxation `(24a–d)` | §4.1.3 (`L1027–1068`) | `aggMcCormickValid`, `aggMcCormickValid_of_mem_eq`, `aggMcCormickValid_of_densitySet`, `not_verbatimMcCormick1059_unitBox_half`, `exists_densitySet_not_verbatimMcCormick1059` | `ComplexMcCormick.lean` |
| Tensor McCormick (`(25a–c)`, **Proposition 7** `L1089`, **Theorem 2** `L1106`) | §4.1.4 (`L1069–1115`) | `kroneckerRLT_affine_posSemidef`, `tensorMcCormickValid`, `tensorMcCormickValid_of_cond2`, `tensorMcCormickValid_of_eq`, `aggMcCormickValid_of_tensorMcCormickValid` | `TensorRLT.lean` |
| Subset partial trace/transpose `(26)–(27)` & **Theorem 3** | §4.1.4 (`L1116–1153`) | `partialTraceSubset`, `partialTransposeSubset`, `verbatimDoubleSumL1131_fails_trace`, `evalExtWord_eq_partialTrace_partialTranspose`, `thm_rewrite`, `evalFactorAtoms_posSemidef_and_zero` | `TensorRLT.lean` |
| Tensor RLT Steps 2–4, **Example 4** `L1174`, & `DPS` recovery `(a)–(c)` | §4.1.4 (`L1154–1197`) | `expandFactorAtoms`, `evalExpandedRLT`, `evalLinearizedRLT`, `evalLinearizedRLT_sound`, `evalLinearizedRLT_rltExampleAtoms_eq`, `rltExample_valid_equality`, `dpsPosAtoms_linearized_posSemidef_iff`, `dpsTraceAtoms_two_linearized_eq_zero_iff`, `verbatim_L1191_counterexample`, `extPartialTrace_of_telescopic_rlt`, `dpsPPTAtoms_linearized_posSemidef_iff`, `dpsPPTSubsetAtoms_linearized_posSemidef_iff` | `TensorRLTRecovery.lean`, `TensorRLTDPS.lean` |
| Violating spatial branch-and-bound (**Proposition 8** `L1221`) & alternating spectral heuristic | §4.2–4.3 (`L1198–1248`) | `mcconsTotalViolation`, `mcconsTotalViolation_eq_zero_iff_aggMcCormickValid`, `prop_branch_infeasible_both`, `branchScore_pos`, `alternating_min_update_optimal`, `alternating_max_update_optimal`, `alternating_spectral_sign_witness` | `ComplexMcCormick.lean` |
