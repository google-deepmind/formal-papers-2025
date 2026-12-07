# RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic Programs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record four printed statement discrepancies observed in the compiled TeX source
`main.tex` of Di Hou, Tianyun Tang, and Kim-Chuan Toh,
*RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic Programs*
(`arXiv:2507.13776v1`). Each entry provides a compiling Lean counterexample on canonical carriers
satisfying all standing assumptions of the paper (in [`Errata.lean`](Papers/arxiv_2507_13776/Errata.lean)) together with
the corresponding amended statement proved under standard Lean axioms.

---

### 1. Index Range in the Complementarity Set $\mathcal{E}_C$ in `(COMP)` (Subsection 2.3, Theorem 2)

- **Source location**: `main.tex`, lines 860–879 (`arXiv:2507.13776v1`),
  Subsection 2.3, Example 1, equation `(COMP)`, and Theorem 2.
- **Note**: In `(P_3)`, the binary constraints $x_B \in \{0, 1\}^p$ with slack
  $x_B + s = e$ are replaced by the elementwise complementarity constraint $x_B \circ s = 0$, i.e.,
  $x_{i_k} s_k = 0$ for each matched index pair $k \in \{1, \dots, p\}$ (where
  $B = \{i_1 < \dots < i_p\}$). However, the displayed set $\mathcal{E}_C$ in `(COMP)`
  writes
  $$X'_{ij} = 0 \quad \text{for } i \in B,\; j \in \{n+1, \dots, n+p\},$$
  which constrains the entire $p \times p$ cross-block $B \times \{n+1, \dots, n+p\}$ rather than
  only the $p$ matched pairs $(i_k, n+k)$. When $|B| \ge 2$, the literal Cartesian-product feasible
  set (`compLiteralFeasible`) can be strictly smaller than the `(DNN)` feasible set—and even
  exclude feasible binary points—violating both $v^{\mathrm{DNN}} = v^{\mathrm{COMP}}$ and
  $v^{\mathrm{COMP}} \le v^{P_1}$ in Theorem 2.
- **Counterexamples (`Papers.arxiv_2507_13776`, [`Errata.lean`](Papers/arxiv_2507_13776/Errata.lean))**:
  1. `erratumCompProblem1` (`EqualityMBQPProblem 1 3` with $A = [1, 1, 1]$, $b = [1]$,
     $B = \{0, 1\}$, $Q = 0$, $c = (-1, 0, 0)$) satisfies all standing assumptions
     (`erratumCompProblem1_hasStandardAssumptions`, $\operatorname{rank}(A) = 1$, $b \ge 0$), and
     both `dnnFeasible (smbqpToMBQP erratumCompProblem1)` and `compLiteralFeasible erratumCompProblem1`
     are nonempty (`erratumCompProblem1_feasible_nonempty`). Yet every matrix in
     `compLiteralFeasible` satisfies $x_0 = x_1 \le 1/2$ and objective value $\ge -1$, whereas
     $x = (1, 0, 0)$ is primal feasible with objective $-2$. This yields strict separation
     `dnnOptVal < compLiteralOptVal` and `smbqpOptVal < compLiteralOptVal` in both `EReal` and `ℝ`
     (`erratumCompProblem1_strict_gap`, `erratumCompProblem1_real_strict_gap`).
  2. `erratumCompProblem2` (`EqualityMBQPProblem 1 2` with $A = [1, 1]$, $b = [1]$,
     $B = \{0, 1\}$, $Q = 0$, $c = 0$) satisfies `HasStandardAssumptions` and has nonempty
     `dnnFeasible` with optimal value $0$, whereas `compLiteralFeasible erratumCompProblem2 = ∅`,
     giving `compLiteralOptVal = ⊤` (`erratumCompProblem2_optVal_ne`).
- **Formalized statement**: Restricting $\mathcal{E}_C$ to the $p$ matched complementarity entries
  $X'_{i_k, n+k} = 0$ for $k = 1, \dots, p$ (`compEqSet`, `compFeasible` in
  [`Examples.lean`](Papers/arxiv_2507_13776/Examples.lean)) recovers exact feasible-set equality
  `compFeasible_eq_dnnFeasible` and the full tightness hierarchy `thm_tightness_SMBQP` /
  `thm_tightness_SMBQP_real`.

---

### 2. Omitted Simplex Constraints in the Complementarity Reformulation of Sparse StQP (Subsection 5.6)

- **Source location**: `main.tex`, lines 1888–1891 (`arXiv:2507.13776v1`),
  Subsection 5.6 (Sparse Standard Quadratic Programming).
- **Note**: The complementarity reformulation in Subsection 5.6 is stated to be equivalent to
  the sparse standard quadratic program `(SStQP)`
  $\min \{x^\top Q x : e^\top x = 1, \|x\|_0 \le \rho, x \in \mathbb{R}_+^m\}$, but the display
  $$\min \{x^\top Q x : x^\top v = 0,\; e^\top v = m - \rho,\; x \le e,\; v \ge 0,\; v \in \{0, 1\}^m\}$$
  omits the simplex constraints $e^\top x = 1$ and $x \in \mathbb{R}_+^m$.
- **Counterexamples (`Papers.arxiv_2507_13776`, [`Errata.lean`](Papers/arxiv_2507_13776/Errata.lean))**:
  1. For $m = 2$, $\rho = 1$, and $Q = I_2$ (`erratumSStQPEye`), `(SStQP)` has optimal
     value $1$, whereas the literal complementarity problem (`sstqpLiteralFeasible₃`) admits
     $(x, v) = ((0, 0), (1, 0))$ and has optimal value $0 < 1$ in both `EReal` and `ℝ`
     (`erratumSStQP_eye_strict_gap`).
  2. For $m = 2$, $\rho = 1$, and $Q = -I_2$, `(SStQP)` has optimal value $-1$,
     whereas the literal complementarity problem is unbounded below (`⊥`) along
     $(x, v) = ((0, -t), (1, 0))$ for $t \ge 0$ (`erratumSStQP_negEye_unbounded`).
- **Formalized statement**: Restoring $e^\top x = 1$ and $x \in \mathbb{R}_+^m$ (`sstqpFeasible₃` in
  [`Benchmarks.lean`](Papers/arxiv_2507_13776/Benchmarks.lean)) yields exact equivalence across all three formulations
  `sstqp_equiv` and `sstqpReal_equiv`.

---

### 3. Non-Homogenized Constraint in the Intermediate Display for $\mathcal{K}$ (Subsection 3.3)

- **Source location**: `main.tex`, lines 1205–1208 (`arXiv:2507.13776v1`),
  Subsection 3.3.
- **Note**: With $P = [b^\top; -A^\top]$, the text writes
  $$\mathcal{K} := \{Y \in \mathbb{S}_+^{n+1} : \langle P P^\top, Y \rangle = 0\}
    = \left\{ \begin{bmatrix} z & x^\top \\ x & X \end{bmatrix} \in \mathbb{S}_+^{n+1} :
    A x = b,\; A X = b x^\top \right\}.$$
  Since $\mathcal{K}$ is a cone and $\langle P P^\top, Y \rangle = 0 \iff P^\top Y = 0$, the
  top-block identity is the homogenized equation $A x = z b$ (together with $A X = b x^\top$), not
  $A x = b$ when $b \ne 0$.
- **Counterexamples (`Papers.arxiv_2507_13776`, [`ConvexLifting.lean`](Papers/arxiv_2507_13776/ConvexLifting.lean) &
  [`Errata.lean`](Papers/arxiv_2507_13776/Errata.lean))**:
  For $A = [1, 1]$ ($\operatorname{rank}(A) = 1$) and $b = [1] \ge 0$, both $Y = 0$
  (`erratumCone_zero_counterexample`, `exists_mem_subspacePsdCone_rltConeMatrix_mulVec_ne`) and the
  nonzero rank-one PSD matrix $Y = 2 [1, 1, 0]^\top [1, 1, 0]$ (`erratumCone_nonzero_counterexample`)
  belong to `subspacePsdCone (rltConeMatrix A b)` and satisfy $A x = z b$, yet fail $A x = b$.
- **Formalized statement**: Using the homogenized characterization `mem_subspacePsdCone_rltConeMatrix_iff`
  ($Y \in \mathcal{K} \iff Y \succeq 0 \land A x = z b \land A X = b x^\top$), intersecting with
  the affine hyperplane $\mathcal{P}$ (which enforces $z = 1$) still yields the exact decomposition
  $\mathcal{K} \cap \mathcal{P} = \mathcal{F} \cap \mathbb{S}_+^{n+1}$
  (`inter_rltCone_hyperplane_eq`) and the reduced dual formulations in
  [`ConvexLifting.lean`](Papers/arxiv_2507_13776/ConvexLifting.lean).

---

### 4. Sign inside the Relative Dual Cone Residual $\mathrm{R}_d$ (Section 5)

- **Source location**: `main.tex`, line 1468 (`arXiv:2507.13776v1`),
  Section 5 (Stopping Conditions).
- **Note**: The relative dual KKT residual is printed as
  $$\mathrm{R}_d := \frac{\|\Pi_{\mathbb{S}_+^{n+1}}(S)\|}{1 + \|S\|}.$$
  Because dual feasibility requires $S \in \mathbb{S}_+^{n+1}$, the printed expression measures the
  distance of $S$ from $-\mathbb{S}_+^{n+1}$ rather than from $\mathbb{S}_+^{n+1}$: it is strictly
  positive for every nonzero dual-feasible $S \succeq 0$ and vanishes for dual-infeasible
  $S \preceq 0$. The intended residual is
  $\|\Pi_{\mathbb{S}_+^{n+1}}(-S)\| / (1 + \|S\|)$ (equivalently
  $\|S - \Pi_{\mathbb{S}_+^{n+1}}(S)\| / (1 + \|S\|)$).
- **Counterexamples (`Papers.arxiv_2507_13776`, [`ALMFramework.lean`](Papers/arxiv_2507_13776/ALMFramework.lean) &
  [`Errata.lean`](Papers/arxiv_2507_13776/Errata.lean))**:
  On the concrete semidefinite program `erratumDualSDP` with KKT tuple `(Y, 0, 0, 0, S)` where
  $S \in \mathbb{S}_+^2$ and $S \ne 0$, the repaired residuals satisfy `relDualRes S = 0` and
  `relMaxRes erratumDualSDP Y S = 0`, whereas the printed formula gives
  `relDualResLiteral S = 1 / 2 > 0` (`erratumDual_kkt_counterexample`,
  `exists_relDualResLiteral_ne_zero_of_mem_psdCone`). Conversely, `-S ∉ ProperCone.psdCone _`
  yields `relDualResLiteral (-S) = 0` while `relDualRes (-S) = 1 / 2 > 0`
  (`erratumDual_infeasible_counterexample`).
- **Formalized statement**: Replacing $\Pi_{\mathbb{S}_+^{n+1}}(S)$ with
  $\Pi_{\mathbb{S}_+^{n+1}}(-S)$ (`relDualRes` in [`ALMFramework.lean`](Papers/arxiv_2507_13776/ALMFramework.lean)) gives
  `relDualRes_eq_zero_iff` ($R_d(S) = 0 \iff S \in \mathbb{S}_+^{n+1}$),
  `relMaxRes_eq_zero_iff_of_mem_psdCone`, and `relMaxRes_eq_zero_of_isKKTPoint`.

## Source & Attribution

- **Title**: *RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic Programs*
- **Author(s)**: Di Hou, Tianyun Tang, Kim-Chuan Toh
- **Copyright**: Copyright © 2025 Di Hou, Tianyun Tang, Kim-Chuan Toh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.13776 (`arXiv:2507.13776v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes the mathematical definitions, convex relaxation theory, algorithmic
duality and factorization results, acceleration analyses, and benchmark problem reformulations from
Sections 1–5 of `arXiv:2507.13776v1` (`main.tex`) in Lean 4,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
extra axioms or `sorry`s.

- **Included**: Every formalizable mathematical statement in Sections 1–5 of `arXiv:2507.13776v1`:
  - Mixed-binary quadratic programs `(MBQP)`, slack reformulation `(P_2)`, `(SHOR)`, `(SDP-RLT)`,
    `(DNN)`, the lifting map `Φ`, Lemma 1, Theorem 1, and the QCQP extension (Remark 1).
  - Strengthened equality-constrained MBQP (Example 1), complementarity relaxation `(COMP)`,
    Theorem 2, and $\ell_0$-norm Big-M / complementarity projections (Example 2).
  - General conic SDP formulation `(P)`, KKT optimality sufficiency, augmented Lagrangian objective,
    exact gradient, and dual updates (Subsection 3.1).
  - Burer–Monteiro low-rank factorization, varieties $\mathcal{N}_r$ and $\mathcal{M}_r$,
    rank-bounded surjectivity, `(CVX)`–`(LR)` value equivalence, and exact Frobenius gradient
    (Subsection 3.2).
  - Convex lifting projection onto the subspace-orthogonal PSD face $\mathcal{K}$, the projection
    identity $\Pi_{\mathcal{K}}(G) = \Pi_{\mathbb{S}_+^n}(JGJ)$ (Lemma 2), RLT face
    decomposition, reduced projection duals, weak/strong/KKT duality, and exact dual gradient
    (Subsection 3.3).
  - Equivalence between `(SDP-RLT)` and `(DNN)` ALM subproblems (Lemma 3 and optimal value
    identity, Subsection 3.4).
  - Acceleration techniques (Section 4): invertible preprocessing congruence `K`,
    diagonalized projection problem and dual, Shor BIQ to Max-Cut SDP reformulation
    (Subsection 4.1); random perturbation variety $\mathcal{M}_{r,v}$, oblique manifold
    bijection for BIQ, and an unconditional proof of Lemma 4 (citing Tang and Toh,
    Theorem 4) via the Morse–Sard theorem on canonical `Optimization.NonlinearProgram.HasLICQ`
    (Subsection 4.2); and exact warm-start dual multiplier recovery bijection
    (Subsection 4.3).
  - Mathematical problem formulations and equivalences from Section 5: relative KKT residuals,
    `(BIQ)`/`(BIQ-S)`, Dolan–Moré performance profiles, maximum stable set `(\theta_+)`,
    `(QKP)`/`(QKP-S)`, `(ccMSSC)`, `(SStQP)`, and `(QMSTP)`.
  - Compiling counterexamples and amended statements for four printed statement discrepancies in
    `arXiv:2507.13776v1` (see `## Formalization Notes`).
- **Outside mathematical scope**: Numerical solver execution, MATLAB/SDPNAL+/Gurobi runtime tables,
  and empirical performance plots in Section 5 and Appendices A–D, as well as the global convergence
  of outer ALM iterations and projected-gradient/SSN inner loops referenced from external papers.

## Module Structure

All declarations live in `namespace Papers.arxiv_2507_13776` and are exported through
[`Papers/arxiv-2507.13776.lean`](Papers/arxiv_2507_13776/):

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| [`Relaxations.lean`](Papers/arxiv_2507_13776/Relaxations.lean) | Secs. 1, 2.1–2.2 (Remark 1, Lemma 1, Theorem 1) | `MBQPProblem`, `phiLinearMap`, `lemma_F1_F2`, `thm_1`, `thm_1_real`, `QCQPProblem`, `qcqpSdpOptVal_le_qcqpOptVal` |
| [`Examples.lean`](Papers/arxiv_2507_13776/Examples.lean) | Sec. 2.3 (Example 1, Theorem 2, Example 2) | `EqualityMBQPProblem`, `compFeasible_eq_dnnFeasible`, `thm_tightness_SMBQP`, `thm_tightness_SMBQP_real`, `example_L0_eq`, `example_L0_scaled_eq` |
| [`ALMFramework.lean`](Papers/arxiv_2507_13776/ALMFramework.lean) | Secs. 3.1, 3.4, 5 (`(P)`, Lemma 3, residuals) | `GeneralSDP`, `IsKKTPoint.isOptimal`, `mbqpToGeneralSDP`, `augLag_eq_plus`, `hasGradientAt_augLag`, `lemma_F1F2sub`, `dnnAlmSubOptVal_eq_sdpRltAlmSubOptVal`, `relMaxRes_eq_zero_iff` |
| [`LowRankPhase.lean`](Papers/arxiv_2507_13776/LowRankPhase.lean) | Sec. 3.2 (Low-rank phase) | `augFactor`, `liftFactor`, `varietyN`, `varietyM`, `mem_sdpRltPsdSet_iff_mem_varietyN`, `mem_varietyN_iff_mem_varietyM`, `exists_liftFactor_eq_of_mem_sdpRltPsdSet`, `cvxOptVal_eq_lrOptVal_of_exists_rank_le`, `hasGradientAt_lrObj` |
| [`ConvexLifting.lean`](Papers/arxiv_2507_13776/ConvexLifting.lean) | Sec. 3.3 (Convex lifting, Lemma 2) | `subspacePsdCone`, `orthProjJ`, `lemma_proj_JGJ`, `inter_rltCone_hyperplane_eq`, `projDualObj_eq_new2`, `weak_duality_proj`, `kkt_duality_proj`, `hasGradientAt_projDualObjNew2` |
| [`Preprocessing.lean`](Papers/arxiv_2507_13776/Preprocessing.lean) | Secs. 4.1, 4.3 (Preprocessing, warm start) | `preprocK`, `conjSymm_preprocK_preprocH0`, `four_smul_conjSymm_preprocK_preprocHk_add`, `bijOn_conjSymm_preprocK_transpose_preprocProjFeasible`, `hasGradientAt_preprocProjDualObj`, `shorBiqOptVal_eq_maxCutSdpOptVal`, `isPreprocProjKKT_warmStart_iff` |
| [`Perturbation.lean`](Papers/arxiv_2507_13776/Perturbation.lean) | Secs. 4.2, 5.2 (Lemma 4, oblique manifold) | `varietyMPerturbed`, `varietyMPerturbed_zero_eq_varietyM`, `bijOn_shiftedFactor_biq`, `perturbedVarietyNLP`, `HasVarietyLICQ`, `ae_forall_hasLICQ_varietyMPerturbed`, `dense_forall_hasLICQ_varietyMPerturbed`, `warmStart_augLag_kkt_and_dual_stationarity` |
| [`Benchmarks.lean`](Papers/arxiv_2507_13776/Benchmarks.lean) | Sec. 5 (`BIQ`, Dolan–Moré, `θ_+`, `QKP`, `ccMSSC`, `SStQP`, `QMSTP`) | `biqOptVal_eq_biqStrengthenedOptVal`, `sum_dolanMoreProfile_ge_one`, `maxStableSetRealOptVal_eq_indepNum`, `qkpStrengthenedOptVal_le_qkpOptVal`, `ccMSSCOptVal_eq_smbqpOptVal`, `sstqp_equiv`, `qmstpRelaxOptVal_le_qmstpOptVal`, `spanningTree_mem_qmstpTreeIndicatorFeasible` |
| [`Errata.lean`](Papers/arxiv_2507_13776/Errata.lean) | Source discrepancy counterexamples | `erratumCompProblem1_strict_gap`, `erratumCompProblem2_optVal_ne`, `erratumSStQP_eye_strict_gap`, `erratumSStQP_negEye_unbounded`, `erratumCone_nonzero_counterexample`, `erratumDual_kkt_counterexample`, `erratumDual_infeasible_counterexample` |
