# Combinatorial Control Barrier Functions: Nested Boolean and $p$-choose-$r$ Compositions of Safety Constraints

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Pio Ong, Haejoon Lee, Tamas G. Molnar, Dimitra Panagou, and Aaron D. Ames
- **Source**: `arXiv:2509.10716v2` (`eess.SY` / `math.OC`), IEEE Control Systems Letters,
  DOI [`10.1109/LCSYS.2025.3640191`](https://doi.org/10.1109/LCSYS.2025.3640191)
- **Root Module**: `Papers/arxiv-2509.10716.lean` (`namespace Papers.arxiv_2509_10716`)

---

## Formalization Notes

- **Paper**: Pio Ong, Haejoon Lee, Tamas G. Molnar, Dimitra Panagou, and Aaron D. Ames,
  *"Combinatorial Control Barrier Functions: Nested Boolean and $p$-choose-$r$ Compositions of Safety Constraints"*,
  `arXiv:2509.10716v2` (DOI: `10.1109/LCSYS.2025.3640191`).

---

### 1. Index Direction $j \ge r$ vs. $j \le r$ in Equation (17) (Theorem 1 and Proof)

- **Source Location**: `arXiv:2509.10716v2`, Section III (*Combinatorial Control Barrier Functions*),
  Theorem 1 (*Combinatorial Safety*) and Proof of Theorem 1, `version_journal.tex`,
  lines 436–440 and 457–461:
  - Theorem 1 statement (`version_journal.tex`, lines 436–440):
    > *"on a neighborhood $\mathcal{D} \supset \mathcal{C}$, renders the set $\mathcal{C}$ forward
    > invariant and ensures the bounds:*
    > $$\frac{d}{dt} \big(\max^j\{h_k(\mathbf{x}(t))\}_{k=1}^p\big) \geq -\alpha\big(\max^j\{h_k(\mathbf{x}(t))\}_{k=1}^p\big)$$
    > *for all $j \geq r$ at almost every time $t \geq 0$."*
  - Proof of Theorem 1 (`version_journal.tex`, lines 457–461):
    > *"Then we note the inequalities in (16) enforce for every $k \in \mathcal{K}_j(\mathbf{x})$:*
    > $$\dot{h}_k(\mathbf{x}(t), \mathbf{u}(t)) \geq -\alpha(h_k(\mathbf{x}(t)))$$
    > *when $j \geq r$, from the definition of the sorting operator $\max^j$. Hence, the bounds
    > given in (17) follow."*

- **Note**:
  Because $\max^j \{h_k(\mathbf{x})\}_{k=1}^p$ is the $j$-th **largest** value (descending order:
  $\max^1 \ge \max^2 \ge \dots \ge \max^p$), the pivot $h(\mathbf{x}) = \max^r \{h_k(\mathbf{x})\}_{k=1}^p$
  satisfies $h_k(\mathbf{x}) \ge h(\mathbf{x})$ when $k \in \mathcal{K}_j(\mathbf{x})$ with
  $j \le r$ (the top $r$ values), in which case
  $$h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})| = h_k(\mathbf{x}),$$
  so the barrier condition (16) gives $\dot{h}_k(\mathbf{x}, \mathbf{u}) \ge -\alpha(h_k(\mathbf{x}))$.
  By contrast, for $j > r$ with $h_k(\mathbf{x}) < h(\mathbf{x})$, one has
  $$h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})| = 2h(\mathbf{x}) - h_k(\mathbf{x}) > h_k(\mathbf{x}).$$
  Since $\alpha \in \mathcal{K}^{\rm e}$ is strictly increasing, condition (16) only enforces
  $\dot{h}_k(\mathbf{x}, \mathbf{u}) \ge -\alpha(2h(\mathbf{x}) - h_k(\mathbf{x}))$, which is
  strictly weaker than $-\alpha(h_k(\mathbf{x}))$. Consequently, Eq. (17) can fail at every
  $t \ge 0$ for inactive ranks $j > r$, whereas it holds universally for all active ranks $j \le r$.
  Because the forward-invariance proof of Theorem 1 only invokes the pivot rank $j = r$, all
  forward-invariance, cardinality, and CBF-QP conclusions of Theorem 1 remain completely intact.

- **Formalized Full-Hypothesis Counterexample for $j > r$**:
  `Papers.arxiv_2509_10716.counterexample_thm1_eq17_j_gt_r` in
  `Papers/arxiv-2509.10716/SurveillanceAndErrata.lean` (verified under standard Lean axioms)
  constructs a planar single-integrator system $\dot{\mathbf{x}} = \mathbf{u}$ on $\mathbb{R}^2$
  ($n = m = p = 2$) with $C^1$ primitive scalar CBFs $h_1(x_1, x_2) = x_1$,
  $h_2(x_1, x_2) = x_2$, $\alpha(s) = s \in \mathcal{K}^{\rm e}$, target rank $r = 1$ (0-indexed
  `0 : Fin 2`, so $h(\mathbf{x}) = \max^1\{h_1(\mathbf{x}), h_2(\mathbf{x})\} = \max\{x_1, x_2\}$),
  open neighborhood $\mathcal{D} = \mathbb{R}^2 \supset \mathcal{C}$, globally continuous feedback
  controller
  $$\mathbf{k}(\mathbf{x}) = \bigl(\max\{0, -(h(\mathbf{x}) + |x_1 - h(\mathbf{x})|)\},\;
  -(h(\mathbf{x}) + |x_2 - h(\mathbf{x})|)\bigr)^\top,$$
  and global closed-loop trajectory $\mathbf{x}(t) = (1, 2 - 2 e^t)^\top$ on $[0, \infty)$ starting
  at $\mathbf{x}(0) = (1, 0)^\top \in \mathcal{C}$:
  1. Each $h_k$ is a scalar CBF (Definition 1) and $h = \max^1 \{h_1, h_2\}$ is a genuine
     $2$-choose-$1$ Combinatorial CBF (Definition 4);
  2. $\mathcal{D} = \mathbb{R}^2$ is open and contains $\mathcal{C}$, $\mathbf{k}$ is continuous on
     $\mathbb{R}^2$, and $\mathbf{k}$ satisfies the combinatorial barrier condition (16) at every
     state $\mathbf{x} \in \mathbb{R}^2$;
  3. $\mathbf{x}(t)$ solves $\dot{\mathbf{x}}(t) = \mathbf{k}(\mathbf{x}(t))$ globally on
     $[0, \infty)$;
  4. Yet for the inactive rank $j = 2 > r = 1$ (0-indexed `1 : Fin 2`),
     $\max^2\{h_1(\mathbf{x}(t)), h_2(\mathbf{x}(t))\} = 2 - 2 e^t$ for all $t \ge 0$, so at
     **every** $t \ge 0$,
     $$\frac{d}{dt} \max^2\{h_1(\mathbf{x}(t)), h_2(\mathbf{x}(t))\} = -2 e^t < 2 e^t - 2 =
     -\alpha\big(\max^2\{h_1(\mathbf{x}(t)), h_2(\mathbf{x}(t))\}\big),$$
     refuting Eq. (17) for $j > r$ on all of $[0, \infty)$ under every hypothesis of Theorem 1.

- **Amended Statement and Downstream Proofs**:
  `Papers.arxiv_2509_10716.orderStatistic_dini_and_deriv_ge_neg_alpha` and
  `Papers.arxiv_2509_10716.ae_differentiableAt_and_deriv_maxR_ge_neg_alpha` in
  `Papers/arxiv-2509.10716/CombinatorialSafety.lean` prove the sharp Eq. (17) bound for all ranks
  $j \le r$ (both via lower right Dini derivatives at every $t \ge 0$ and classical derivatives at
  almost every $t \ge 0$ via Rademacher's theorem), and
  `Papers.arxiv_2509_10716.combinatorialSafety_isForwardInvariantOn` and
  `Papers.arxiv_2509_10716.combinatorialSafety_slater_and_cbfQP` establish all remaining claims of
  Theorem 1 in full generality from the $j = r$ case.

## Source & Attribution

This directory contains an AI-generated Lean 4 formalization adapted from:

> Pio Ong, Haejoon Lee, Tamas G. Molnar, Dimitra Panagou, and Aaron D. Ames,
> *"Combinatorial Control Barrier Functions: Nested Boolean and $p$-choose-$r$ Compositions of Safety Constraints"*,
> `arXiv:2509.10716v2`, <https://arxiv.org/abs/2509.10716>,
> DOI: <https://doi.org/10.1109/LCSYS.2025.3640191>.

- **Copyright**: Copyright © 2025 Pio Ong, Haejoon Lee, Tamas G. Molnar, Dimitra Panagou, and Aaron D. Ames (retained under CC BY 4.0).
- **License**: Creative Commons Attribution 4.0 International
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original work is provided on an "as-is" basis without warranties
  of any kind, as set forth in Section 5 of the CC BY 4.0 legal code.
- **Modifications**: Mathematical definitions, examples, remarks, propositions, and theorems from
  `arXiv:2509.10716v2` have been translated and formalized into Lean 4 (`v4.36.0`). No
  endorsement of this formalization by the original authors is implied.

---

## Scope

All declarations in `Papers/arxiv-2509.10716/` are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems. Numerical ODE simulation
trajectories and plotting scripts from Figures 1–3 are not deductive claims; all analytical
definitions, safe-set equivalences, combinatorial counting identities, Clarke subdifferential and
right Dini derivative chain rules, CBF-QP continuity and Slater-neighborhood guarantees, and
forward invariance theorems across Sections II–V are formalized and proved.

See `## Formalization Notes` for the minor index direction discrepancy $j \ge r$ (versus the sharp
condition $j \le r$) in display equation (17) of Theorem 1 (`version_journal.tex`, lines 437–440
and 457–461): both a full-hypothesis counterexample for $j > r$ (`counterexample_thm1_eq17_j_gt_r`)
and the repaired differential inequality for all $j \le r$
(`orderStatistic_dini_and_deriv_ge_neg_alpha`, `ae_differentiableAt_and_deriv_maxR_ge_neg_alpha`)
are proved; the main forward-invariance and CBF-QP conclusions of Theorem 1 rely only on $j = r$
and hold in full.

---

## Module Architecture

| Module | Paper Sections Covered | Description |
|:--- |:--- |:--- |
| `Papers/arxiv-2509.10716/BackgroundAndMCBF.lean` | Section II (Eqs. (1)–(10), Definitions 1–3) | Control-affine systems, extended class-$\mathcal{K}$ functions, $0$-superlevel safe sets, Lie derivatives, scalar CBFs, CBF-QP objective, AND/OR safe sets, Matrix CBFs via continuous functional calculus, Indefinite-MCBFs, and exact diagonal reductions. |
| `Papers/arxiv-2509.10716/SortingAndCombinatorialCBF.lean` | Section III, Part 1 (Eqs. (11)–(16), Example 1, Definition 4) | Order-statistic sorting operators $\max^r$ and $\min^{p-r+1}$, Eq. (11) duality, exact $p$-choose-$r$ cardinality equivalence, OR/AND special cases, Example 1 planar corner/rectangle/cross sets (Eqs. (12)–(14)), pivot shift algebra, Definition 4 Combinatorial CBF (Eq. (15)), and barrier condition (Eq. (16)). |
| `Papers/arxiv-2509.10716/CombinatorialSafety.lean` | Section III, Part 2 (Eqs. (16)–(17), Theorem 1) | Clarke subdifferential and right Dini / classical derivative chain rules for $\max^r$, almost-everywhere differentiability via Rademacher's theorem, order-statistic differential inequality for $j \le r$, extended class-$\mathcal{K}$ Dini comparison lemma, and Theorem 1 closed-loop forward invariance. |
| `Papers/arxiv-2509.10716/CombinatorialCBFQP.lean` | Section III, Part 3 (Eq. (18), Theorem 1 CBF-QP) | Closedness and convexity of the combinatorial CBF-QP feasible set, unique minimum-norm projection controller `combinatorialCBFQP`, openness of the Slater neighborhood $\mathcal{D} \supseteq \mathcal{C}$, continuity `continuousOn_combinatorialCBFQP`, and the full Theorem 1 CBF-QP control-invariance package. |
| `Papers/arxiv-2509.10716/SurveillanceAndErrata.lean` | Section III, Part 4 (Eq. (17) Formalization note, Remark 1, Example 2) | Full-hypothesis counterexample `counterexample_thm1_eq17_j_gt_r` refuting Eq. (17) for $j > r$, plus Remark 1 and Example 2 multi-agent circular/spherical surveillance in general spatial dimension $d$ on $\mathbb{R}^{p \cdot d}$ (specialized to $d = 2, 3$ and $p = 3, r = 2$). |
| `Papers/arxiv-2509.10716/NestedLogicSafety.lean` | Section IV (Eqs. (19)–(21), Example 3, Theorem 2, Remark 2) | Two-level nested CBFs (Eq. (19)), Example 3 L-shaped region (Eq. (20)) bridged to `twoLevelNestedCBF`, $M$-level nested hierarchy (`NestedLogicTree`, `NestedLevelStep`, `NestedLevelTower`, Eq. (21)), right Dini and convex-hull derivative chain rules, Theorem 2 forward invariance and continuous CBF-QP synthesis, and Remark 2 eigenvalue-sorted MCBF composition. |
| `Papers/arxiv-2509.10716/MultiAgentPatrolling.lean` | Section V (Eqs. (22)–(24), Fig. 3) | $N = 11$ planar single-integrator patrolling agents, desired controller (Eq. (23)), tracking-error ODE, combinatorial reduction $5448$ vs. $132$, 3-level patrolling CBF (Eq. (24)) bridged pointwise to `patrollingLogicTree`, end-to-end safety ($\ge 4$ in each L-shape and $\le 3$ outside both), and concrete separated L-shape non-vacuity witness. |

---

## Mathematical Fidelity Table

| Paper Item | Source Location | Informal Summary | Lean Declaration | Module | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| System (1) | Sec. II, Eq. (1), p. 1 | Control-affine system $\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}) + \mathbf{g}(\mathbf{x})\mathbf{u}$ and closed-loop vector field | `ctrlAffineSys`, `closedLoopField` | `BackgroundAndMCBF.lean` | Verified | Built on canonical `ODE.controlAffineField` over `EuclideanSpace ℝ (Fin n)` |
| Class $\mathcal{K}^{\rm e}$ | Sec. II, p. 2 | Local extended class-$\mathcal{K}$ $\alpha : (-b, a) \to \mathbb{R}$ and global $\alpha \in \mathcal{K}^{\rm e}$ | `ODE.IsExtendedClassKOn`, `ODE.IsExtendedClassK`, `isExtendedClassKOn_Ioo_iff` | `BackgroundAndMCBF.lean` | Verified | Reuses canonical `PaperLib` `ODE.IsExtendedClassKOn` / `ODE.IsExtendedClassK` |
| Safe set $\mathcal{C}$ | Sec. II, Eq. (2), p. 2 | $0$-superlevel set $\mathcal{C} = \{\mathbf{x} \in \mathbb{R}^n \mid h(\mathbf{x}) \ge 0\}$ | `ODE.superlevelSafeSet`, `ODE.mem_superlevelSafeSet_iff` | `BackgroundAndMCBF.lean` | Verified | Reuses canonical `PaperLib` `ODE.superlevelSafeSet` |
| Definition 1 (CBF) | Sec. II, Def. 1, Eq. (3), p. 2 | Control Barrier Function and directional derivative $\dot{h}(\mathbf{x}, \mathbf{u}) = L_{\mathbf{f}}h(\mathbf{x}) + L_{\mathbf{g}}h(\mathbf{x})\mathbf{u}$ | `ODE.lieDeriv`, `barrierDeriv`, `IsControlBarrierFunction` | `BackgroundAndMCBF.lean` | Verified | Includes Fréchet and gradient inner-product bridges (`barrierDeriv_eq_inner_gradient`) |
| CBF-QP (4) | Sec. II, Eq. (4), p. 2 | Pointwise CBF-QP feasible half-space and squared-norm objective $\|\mathbf{u} - \mathbf{k}_{\rm d}(\mathbf{x})\|^2$ | `cbfQPFeasibleSet`, `cbfQPObj` | `BackgroundAndMCBF.lean` | Verified | Exact objective $\|\mathbf{u} - \mathbf{k}_{\rm d}(\mathbf{x})\|^2$ matching Eq. (4) |
| AND / OR safe sets | Sec. II, Eqs. (5)–(6), p. 2 | $\bigcap_{k=1}^p \mathcal{C}_k = \{\min_k h_k \ge 0\}$ and $\bigcup_{k=1}^p \mathcal{C}_k = \{\max_k h_k \ge 0\}$ | `iInter_safeSet_eq_safeSet_inf'`, `iUnion_safeSet_eq_safeSet_sup'` | `BackgroundAndMCBF.lean` | Verified | Proved for general `p` with `[NeZero p]` |
| Matrix safe set (7) | Sec. II, Eq. (7), p. 2 | PSD matrix safe set $\mathcal{C} = \{\mathbf{x} \mid \mathbf{H}(\mathbf{x}) \succeq 0\}$ and $\lambda_1(\mathbf{H}(\mathbf{x})) \ge 0$ | `matrixSafeSetAnd`, `mem_matrixSafeSetAnd_iff_eigenvaluesInc_nonneg` | `BackgroundAndMCBF.lean` | Verified | Stated on `Matrix (Fin d) (Fin d) ℝ` with `Matrix.PosSemidef` |
| Definition 2 (MCBF) | Sec. II, Def. 2, Eq. (8), p. 2 | Matrix CBF with spectral functional calculus $\mathbf{A}(\mathbf{H}(\mathbf{x})) = \mathbf{V}\operatorname{diag}(\alpha(\lambda_i))\mathbf{V}^\top$ | `matrixLieDeriv`, `matrixBarrierDeriv`, `IsMatrixCBF`, `isMatrixCBF_diagonal_iff` | `BackgroundAndMCBF.lean` | Verified | Uses `cfc α (H x)`; exact diagonal reduction proved |
| Indefinite safe set (9) | Sec. II, Eq. (9), p. 2 | OR matrix safe set $\mathcal{C} = \{\mathbf{x} \mid \mathbf{H}(\mathbf{x}) \not\prec 0\} = \{\mathbf{x} \mid \lambda_p(\mathbf{H}(\mathbf{x})) \ge 0\}$ | `matrixSafeSetOr`, `mem_matrixSafeSetOr_iff_maxEigenvalue_nonneg` | `BackgroundAndMCBF.lean` | Verified | Exact equivalence between `¬(-H x).PosDef` and `0 ≤ (hH x).maxEigenvalue` |
| Definition 3 (Indefinite-MCBF) | Sec. II, Def. 3, Eq. (10), p. 2 | $\dot{\mathbf{H}}(\mathbf{x}, \mathbf{u}) \succ -\alpha(\lambda_p(\mathbf{H}(\mathbf{x})))\mathbf{I} - c_\perp(\lambda_p(\mathbf{H}(\mathbf{x}))\mathbf{I} - \mathbf{H}(\mathbf{x}))$ and diagonal reduction | `IsIndefiniteMatrixCBF`, `diagonal_indefinite_mcbf_cond_iff` | `BackgroundAndMCBF.lean` | Verified | Diagonal reduction proves $\forall k, \dot{h}_k > -\alpha(h_{\max}) - c_\perp(h_{\max} - h_k)$ |
| Sorting functions (11) | Sec. III, Eq. (11), p. 2 | $r$-th largest $\max^r$ and $r$-th smallest $\min^r$ operators, duality $\max^r = \min^{p-r+1}$, and $p$-choose-$r$ safe set | `maxR`, `minR`, `maxR_eq_minR_rev`, `le_maxR_iff_card_ge`, `mem_safeSet_maxR_iff`, `safeSet_maxR_zero_eq_iUnion`, `safeSet_maxR_last_eq_iInter` | `SortingAndCombinatorialCBF.lean` | Verified | Built on `TauCeti.decSort`, `TauCeti.incSort`, and `VariationalAnalysis.kthLargest`; 0-indexed `r : Fin p` corresponds to rank $r.val + 1$ |
| Example 1 (Corner, Box, Cross) | Sec. III, Ex. 1, Eqs. (12)–(14), Fig. 2(a)–(c), p. 2 | Planar corner ($2$-choose-$1$), rectangle ($4$-choose-$4$), and cross ($4$-choose-$3$) safe sets | `planarCornerBarriers`, `planarBoxBarriers`, `mem_safeSet_planarCorner_iff`, `mem_safeSet_planarRectangle_iff`, `mem_safeSet_planarCross_iff`, `mem_safeSet_planarCross_iff_abs_le`, `planarBox_rectangle_strictSubset_cross` | `SortingAndCombinatorialCBF.lean` | Verified | Includes explicit strict-inclusion witnesses for $\mathcal{C}_{\rm rect} \subsetneq \mathcal{C}_{\rm cross} \subsetneq \mathbb{R}^2$ |
| Definition 4 (Combinatorial CBF) | Sec. III, Def. 4, Eqs. (15)–(16), p. 3 | Pivot shift $h(\mathbf{x}) + \|h_k(\mathbf{x}) - h(\mathbf{x})\|$, Combinatorial CBF (15), and barrier condition (16) | `pivotShift`, `IsCombinatorialCBFWithPivot`, `IsCombinatorialCBF`, `SatisfiesCombinatorialBarrierCondOn` | `SortingAndCombinatorialCBF.lean` | Verified | Includes piecewise pivot regimes and $r = p$ standard AND reduction |
| Theorem 1 & Eq. (17) | Sec. III, Thm. 1, Eqs. (16)–(17), p. 3 | Clarke subgradient chain rule, a.e. order-statistic differential inequality for $j \le r$, and forward invariance of $\mathcal{C}$ | `activeGradConvexHull_eq_image_clarkeGradSubdiff`, `dini_maxR_comp_sandwich`, `deriv_maxR_comp_mem_convexHull_barrierDeriv`, `orderStatistic_dini_and_deriv_ge_neg_alpha`, `ae_differentiableAt_and_deriv_maxR_ge_neg_alpha`, `combinatorialSafety_isForwardInvariantOn` | `CombinatorialSafety.lean` | Verified | Rademacher a.e. differentiability proved for all $j \le r$; counterexample for $j > r$ in `SurveillanceAndErrata.lean` (see `## Formalization Notes`) |
| Combinatorial CBF-QP (18) | Sec. III, Thm. 1, Eq. (18), p. 3 | Minimum-norm CBF-QP with $p$ linear constraints, open Slater neighborhood $\mathcal{D} \supseteq \mathcal{C}$, and **controller continuity** | `combinatorialQPFeasibleSet`, `combinatorialCBFQP`, `combinatorialCBFQP_spec`, `combinatorialSlaterSet`, `isOpen_combinatorialSlaterSet_and_satisfiesBarrierCond`, `continuousOn_combinatorialCBFQP`, `combinatorialSafety_slater_and_cbfQP` | `CombinatorialCBFQP.lean` | Verified | Uses `VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex` and sequential compactness + Slater argument for `ContinuousOn k_qp D` |
| Eq. (17) Formalization note Counterexample | Sec. III, Thm. 1, Eq. (17), p. 3 | Full-hypothesis counterexample refuting Eq. (17) for inactive rank $j = 2 > r = 1$ at all $t \ge 0$ | `counterexample_thm1_eq17_j_gt_r` | `SurveillanceAndErrata.lean` | Verified | Continuous feedback $\mathbf{k}$ on $\mathcal{D} = \mathbb{R}^2$, global ODE solution $\mathbf{x}(t) = (1, 2 - 2 e^t)^\top$ |
| Remark 1 & Example 2 (Surveillance) | Sec. III, Rem. 1 & Ex. 2, Fig. 1, p. 3 | $p$-robot $r$-choose surveillance $h_k(\mathbf{x}) = R^2 - \|c - \mathbf{x}_k\|_2^2$ on $\mathbb{R}^{p \cdot d}$ and 3-robot 2-choose task | `agentBlock`, `stackAgents`, `surveillanceAgentBarrier`, `surveillance_maxR_nonneg_iff`, `isCombinatorialCBF_surveillance`, `example2_threeRobot_twoChoose_surveillance_2d`, `example2_threeRobot_twoChoose_surveillance_3d` | `SurveillanceAndErrata.lean` | Verified | Formalized in general dimension $d$ with arbitrary center $c \in \mathbb{R}^d$ and specialized to $d = 2, 3$ |
| Two-level nested CBF (19) | Sec. IV, Eq. (19), p. 3 | Two-level nested composition $h(\mathbf{x}) = \max^{r^2}\{\max^{r_i^1}\{h_k\}_{k \in \mathcal{I}_i}\}_{i=1}^{p^2}$ | `firstLevelNestedCBF`, `twoLevelNestedCBF`, `mem_safeSet_twoLevelNestedCBF_iff` | `NestedLogicSafety.lean` | Verified | Exact two-level nested cardinality characterization |
| Example 3 (L-shaped region) | Sec. IV, Ex. 3, Eq. (20), Fig. 2(d), p. 3 | $2$-choose-$2$ combination of $4$-choose-$4$ rectangle and $2$-choose-$1$ corner | `planarLShapePrimBarriers`, `planarLShapeLevel1`, `planarLShapeCBF`, `planarLShapeCBF_eq_twoLevelNestedCBF`, `mem_safeSet_planarLShapeCBF_iff`, `planarLShape_nonempty_and_strictSubset_rectangle` | `NestedLogicSafety.lean` | Verified | Explicitly bridged to `twoLevelNestedCBF` with geometric equivalence and strict-subset witnesses |
| $M$-level nested logic (21) | Sec. IV, Eq. (21), p. 4 | $M$-level recursive specification $h_i^\ell(\mathbf{x}) = \max^{r_i^\ell}\{h_k^{\ell-1}(\mathbf{x})\}_{k \in I_i^\ell}$ | `NestedLogicTree`, `NestedLevelStep`, `NestedLevelTower`, `NestedLevelTower.evalLevel_eq_toTrees_eval` | `NestedLogicSafety.lean` | Verified | Formalizes both level-indexed towers ($p_i^\ell \le p^{\ell-1}$) and inductive syntax trees |
| Theorem 2 (Nested Logic Safety) | Sec. IV, Thm. 2, p. 4 | Active-primitive sandwich, Dini/convex-hull chain rules, forward invariance, and continuous CBF-QP on $\mathcal{D} \supseteq \mathcal{C}$ | `NestedLogicTree.eval_active_sandwich`, `NestedLogicTree.dini_evalFn_comp_sandwich`, `NestedLogicTree.deriv_evalFn_comp_mem_convexHull_barrierDeriv`, `NestedLogicTree.nestedLogicSafety_isForwardInvariantOn`, `NestedLogicTree.nestedLogicSafety_slater_and_cbfQP`, `NestedLevelTower.isForwardInvariantOn_topCBF`, `NestedLevelTower.slater_and_cbfQP_topCBF` | `NestedLogicSafety.lean` | Verified | Both `NestedLogicTree` and `NestedLevelTower` forms include `ContinuousOn k_qp D` |
| Remark 2 (MCBF composition) | Sec. IV, Rem. 2, p. 4 | Logical composition of standard and Indefinite-MCBFs via minimal/maximal eigenvalue sorting | `mcbfFirstLevelAnd`, `mcbfFirstLevelOr`, `mem_safeSet_maxR_mcbfFirstLevelAnd_iff`, `mem_safeSet_maxR_mcbfFirstLevelOr_iff` | `NestedLogicSafety.lean` | Verified | Exact equivalence with $r + 1$ matrices satisfying $\mathbf{H}_k \succeq 0$ or $\mathbf{H}_k \not\prec 0$ |
| Section V (11-agent patrolling) | Sec. V, Eqs. (22)–(24), Fig. 3, p. 4 | $N = 11$ patrolling agents, desired controller (23), $5448$ vs. $132$ constraint count, 3-level patrolling CBF (24), and $\le 3$ agents outside separated L-shapes | `desiredPatrolX`, `desiredPatrolController`, `hasDerivAt_patrolTrackingError`, `patrolling_boolean_combinations_eq_5448`, `patrolling_primitive_constraints_eq_132`, `agentLShapeBarrier`, `patrollingCBF`, `patrollingCBF_nonneg_iff`, `card_agents_outside_both_LShapes_le_three`, `patrollingPrimBarriers`, `patrollingLogicTree`, `patrollingLogicTree_evalFn_eq_patrollingCBF`, `patrolling_isForwardInvariantOn`, `patrolling_endToEnd_safety`, `patrolling_separated_LShapes_nonvacuous` | `MultiAgentPatrolling.lean` | Verified | Exact tree-to-CBF bridge, end-to-end closed-loop safety, and concrete separated L-shape non-vacuity witness |
