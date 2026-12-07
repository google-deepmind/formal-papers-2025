# Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and Dinkelbach Iteration

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions,
theorems, corollaries, and algorithmic convergence results in `arXiv:2506.23131v1`.

## Source & Attribution

- **Title**: *Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and Dinkelbach Iteration*
- **Author(s)**: Sihong Shao, Chuan Yang, Xinyang Ye
- **Copyright**: Copyright © 2026 Sihong Shao, Chuan Yang, Xinyang Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.23131 (`arXiv:2506.23131v1`); DOI: https://doi.org/10.1137/25m1772393; *SIAM Journal on Matrix Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All sound mathematical definitions, intermediate lemmas, propositions, theorems, corollaries, and
algorithmic convergence results in Sections 1–3 and Appendices A–B of `arXiv:2506.23131v1`,
together with the discrete `{0, 1}` conductance formulation stated in Section 4.1, are formalized
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems and zero unproved conjecture or preprint hypotheses.

Section 4 consists otherwise of empirical Julia benchmark comparisons (synthetic Directed
Stochastic Block Model plots in Figure 1 and runtime/quality tables against Sweepcut and Gurobi on
synthetic and real-world networks in Tables 1–2), which are numerical experiments rather than
mathematical theorem statements. Statement discrepancies identified in `arXiv:2506.23131v1`—including
the strongly connected 4-vertex counterexample `Papers.arxiv_2506_23131.erratum5Digraph_counterexample`
(standing-hypothesis witness `Papers.arxiv_2506_23131.erratum5Digraph_properties`) refuting the
unconditional $1$-flip $C_r$ local-optimality claim of Theorem 3.5 (`\label{them:local convergence}`,
`article.tex:967`, `arXiv:2506.23131v1`, with no subsequent paper results depending on Theorem 3.5)
together with the three sharp repaired local-optimality guarantees proved in
`Papers.arxiv_2506_23131.LocalConvergence`—are documented with compiling counterexamples and
sharp repairs under `## Formalization Notes` below.

## Module Map

### Reusable Prerequisites (`PaperLib`)

- `PaperLib/Optimization/Combinatorial/LovaszFractional.lean`: ascending step formula and
  Choquet layer-cake interval-integral representation of the Lovász extension, pointwise-minimum
  inequalities, exact continuous fractional Lovász minimization and majorant equivalences over
  nonconstant vectors, symmetric modular volume medians, and directed cut Lovász extensions.
- `PaperLib/Optimization/NonlinearProgramming/Dinkelbach.lean`: Dinkelbach's parametric
  fractional programming theory over compact feasible sets, master value function concavity and
  Lipschitz continuity, root optimality equivalence, and global convergence of two-step Dinkelbach
  iterations.

### Paper Formalization (`Papers/arxiv_2506_23131.lean`, `namespace Papers.arxiv_2506_23131`)

- `Papers/arxiv_2506_23131/Conductance.lean`: weighted digraph degrees (`totalDegree`,
  `deltaDegree`), volumes (`digraphVol`), out/in/minimum directed cuts (`outCut`, `inCut`,
  `minDirCut`), directed conductance (`dirConductance`, `outConductance`, `inConductance`,
  `minDirConductance`, `minDirConductance_eq_min_minOutConductance_minInConductance`), submodular
  transformations (`IsSubmodularTransformation`, `digraphArcTrans`), non-submodularity of
  `minDirCut` (`not_isSubmodular_minDirCut_directedPath3`), and the Section 4.1 `{0, 1}` quadratic
  cut analysis and repair.
- `Papers/arxiv_2506_23131/Objectives.lean`: nonconstant vectors (`IsNonconstantVec`) and
  continuous functionals `edgeSumAbs` ($I^+$), `edgeDiffAbs` ($I$), `netImbalance` ($J_0$),
  `absNetImbalance` ($J$), `weightedMedianDev` ($N$), `dirCutLovaszBound` ($G$), `dsiNumerator`
  ($F$), `tildeRatio` ($\tilde{r}$), `dsiRatio` ($r$), and `dinkelbachQ` ($Q_r$).
- `Papers/arxiv_2506_23131/ContinuousFormulation.lean`: signed `{-1, 1}` indicators (`signedInd`),
  ascending-step and Choquet layer-cake integral representations (`lovaszExtension_eq_asc_step`,
  `lovaszExtension_eq_choquet_integral`), repaired pointwise-minimum Lovász bounds and
  `singleArc2` counterexample (`lovaszExtension_min_le_of_eq_univ`,
  `lovaszExtension_min_le_of_vec_nonneg`, `not_lovaszExtension_min_le_singleArc2`), general
  fractional Lovász and majorant equivalences (`sInf_frac_lovasz_min_eq`,
  `sInf_majorant_frac_lovasz_eq_of_indVec`), equivalent continuous
  objective sets `equivObjSet` ($\mathcal{F}(\varphi_F)$), and exact continuous minimization
  equivalences (`IsLeast` and `sInf`) for submodular transformations, digraph conductance
  (`isLeast_tildeRatio`, `isLeast_dsiRatio`, `sInf_dsiRatio_eq_minDirConductance`), single directed
  conductance (`minOutConductance`, `minInConductance`), and symmetric undirected conductance.
- `Papers/arxiv_2506_23131/DinkelbachTwoStep.lean`: compact `ℓ^p` sphere domain `dinkelbachDomain`
  ($\Omega_p^1 \cup \Omega_p^2$) for $p \in [1, \infty]$ and monotone global convergence of the
  two-step Dinkelbach iteration to `minDirConductance` (`tendsto_minDirConductance_of_isTwoStepDinkelbachSeq`,
  `antitone_and_tendsto_of_isTwoStepDinkelbachSeq`).
- `Papers/arxiv_2506_23131/Subdifferential.lean`: scalar sign conventions (`posSign`, `setSgn`),
  Euclidean subdifferentials (`vecSubdiff`), convexity and Euler homogeneity characterizations, and
  exact coordinate intervals of $\partial I^+(x)$ and $\partial J(x)$.
- `Papers/arxiv_2506_23131/MedianSubdifferential.lean`: weighted median sets (`weightedMedians`),
  coordinate partitions ($S^\pm, S^<, S^\alpha$), and exact full-vector and coordinate-interval
  characterizations of $\partial N(x)$ and $\partial Q_r(x)$.
- `Papers/arxiv_2506_23131/RelaxedDsi.lean`: relaxed linear-minorant subproblem `dsiSubproblemObj`
  and optimal value `dsiSubproblemVal` ($L(s)$) for $p \in [1, \infty]$, dual `ℓ^1`-norm sign
  characterizations (`sum_abs_eq_one_iff_forall_div_norm_mem_setSgn`, `dsiSubproblemVal_neg_iff`),
  monotone descent of three-step and accepted DSI sequences (`IsThreeStepDsiSeq.antitone`,
  `IsDsiAcceptedSeq.antitone`), and Remark A.1 nonconstancy and strict descent.
- `Papers/arxiv_2506_23131/SubproblemSolver.lean`: exact closed-form analytical solvers for the
  relaxed subproblem at $p = \infty$ (`solveSubproblemTop`) and $p = 1$ (Algorithm A.1,
  `algA1Vec`, `isMinOn_dsiSubproblemObj_algA1Vec`, `isNonconstantVec_algA1Vec`).
- `Papers/arxiv_2506_23131/BoundaryIndicators.lean`: boundary subgradient coordinates
  (`dsiBoundaryA`, `dsiBoundaryChi`, `dsiBoundaryB`), boundary-sorting permutations
  (`IsBoundaryPerm`), active boundary set (`dsiBoundarySet`, $V_b$), and coordinate sign
  propagation.
- `Papers/arxiv_2506_23131/SubgradientSelection.lean`: boundary-detected subgradient selection
  (`selectSubgradient`, repairing Algorithm 3.2) and the exact strict-descent equivalence
  (`dsiBoundarySet_nonempty_iff_exists_dsiSubproblemVal_neg`,
  `dsiRatio_lt_of_isMinOn_selectSubgradient`).
- `Papers/arxiv_2506_23131/FlipDifferences.lean`: single-coordinate sign flips (`coordSignFlip`,
  $R_i$), the domain-guarded `1`-flip local minimum set (`localMinSet`, $C_r$), and exact flip
  difference and subgradient realization formulas for $I^+$, $N$, $J$, and $Q_r$.
- `Papers/arxiv_2506_23131/LocalConvergence.lean`: binary DSI stationarity (`IsDsiStationary`), a
  strongly connected 4-vertex orientation-flip counterexample (`erratum5Digraph_counterexample`),
  three sharp repaired `1`-flip local-optimality theorems, and finite-step termination of the
  $p = \infty$ boundary-detected DSI iteration (`exists_halt_or_stationary_le_two_pow_card_of_top_dsi`,
  `exists_stationary_le_two_pow_card_of_top_dsi`).

## Formalization Notes

Each note below documents a mathematical discrepancy encountered while formalizing
`arXiv:2506.23131v1` (`article.tex`), naming a compiling Lean
counterexample on genuine weighted-digraph carriers satisfying the paper's standing assumptions and
summarizing the repaired statement proved in `namespace Papers.arxiv_2506_23131`.

### 1. Pointwise-Minimum Lovász Inequality on Signed Vectors in Lemma 2.5 (`article.tex`, lines 333–349)

- **Compiled source claim**: Lemma 2.5 (`\label{lem:min Lovasz}`, lines 333–337) states that for
  arbitrary $g, h : P(V) \to [0, +\infty)$ and $f(S) := \min\{g(S), h(S)\}$, their Lovász
  extensions satisfy $F^L(\boldsymbol{x}) \le \min\{G^L(\boldsymbol{x}), H^L(\boldsymbol{x})\}$
  for all $\boldsymbol{x} \in \mathbb{R}^n$ (whereas $g(V) = h(V) = 0$ is only assumed later in
  Theorem 2.6 at line 360).
- **Counterexample**: Under Definition 2.3 (line 309) and Proposition 2.4 (line 321), the $i = 0$
  term in $F^L(\boldsymbol{x})$ is $(\min_j x_j) f(V)$, whose coefficient is negative whenever
  $\min_j x_j < 0$. When $g(V) \neq h(V)$,
  $(\min_j x_j) \min\{g(V), h(V)\} > \min\{(\min_j x_j) g(V), (\min_j x_j) h(V)\}$.
  In `ContinuousFormulation.lean`, `not_lovaszExtension_min_le_singleArc2` instantiates two
  nonnegative, $\emptyset$-normalized, submodular digraph set functions on `singleArc2`
  ($g = \mathrm{outCut}(\mathrm{singleArc2})$ with $g(V) = 0$ and
  $h = \mathrm{digraphVol}(\mathrm{singleArc2})$ with $h(V) = 2$) at the nonconstant vector
  $\boldsymbol{x} = (-2, -1)$, proving
  $F^L(\boldsymbol{x}) = 0 > -3 = \min\{G^L(\boldsymbol{x}), H^L(\boldsymbol{x})\}$.
- **Sharp repair**: `ContinuousFormulation.lean` proves the inequality in both valid regimes:
  (a) across all $\boldsymbol{x} \in \mathbb{R}^V$ when $g(V) = h(V)$
  (`lovaszExtension_min_le_of_eq_univ`, which covers Theorem 2.6 and $\mathrm{cut}^\pm$ since
  $\mathrm{cut}^+(V) = \mathrm{cut}^-(V) = 0$), and
  (b) for all nonnegative vectors $\boldsymbol{x} \ge 0$ without requiring $g(V) = h(V)$
  (`lovaszExtension_min_le_of_vec_nonneg`).

### 2. Indicator Evaluation of `F(x)` in Section 2.3 (`article.tex`, lines 329, 484, 490)

- **Compiled source claim**: Line 329 defines $\mathbf{1}_S \in \{0, 1\}^n$ as the binary indicator
  vector of $S \subseteq V$, eq. (2.10) (line 484) defines
  $F(\boldsymbol{x}) := \frac{1}{2}(\mathrm{Vol}(V)\|\boldsymbol{x}\|_\infty - I^+(\boldsymbol{x}) - J(\boldsymbol{x}))$
  (`dsiNumerator W x`), and line 490 states that
  $F(\mathbf{1}_S) = \min\{\mathrm{cut}^+(S), \mathrm{cut}^-(S)\}$ for every $S \subset V$.
- **Counterexample**: Because $|(\mathbf{1}_S)_i + (\mathbf{1}_S)_j| = 0$ when
  $i, j \in V \setminus S$, internal arcs inside $V \setminus S$ do not cancel against
  $\frac{1}{2}\mathrm{Vol}(V)\|\mathbf{1}_S\|_\infty$. For every nonempty $S \subseteq V$,
  `dsiNumerator_indVec_of_nonempty` (`ContinuousFormulation.lean`) proves
  $F(\mathbf{1}_S) = \min\{\mathrm{cut}^+(S), \mathrm{cut}^-(S)\} + \sum_{i, j \in V \setminus S} w_{ij}$.
  On the 3-vertex loopless positive-degree directed path `directedPath3` ($0 \to 1 \to 2$) at the
  proper bipartition $S = \{0\}$, `dsiNumerator_indVec_ne_minDirCut_directedPath3` verifies
  $F(\mathbf{1}_{\{0\}}) = 1 \neq 0 = \min\{\mathrm{cut}^+(\{0\}), \mathrm{cut}^-(\{0\})\}$.
- **Sharp repair**: Evaluating on signed indicators $\mathrm{signedInd}(S) \in \{-1, 1\}^V$ cancels
  internal arcs on both $S$ and $V \setminus S$, yielding
  `dsiNumerator W (signedInd S) = 2 * minDirCut W S` (`dsiNumerator_signedInd`, i.e.,
  $F(\mathrm{signedInd}(S)) = 2 \min\{\mathrm{cut}^+(S), \mathrm{cut}^-(S)\}$),
  `weightedMedianDev W (signedInd S) = 2 * min (digraphVol W S) (digraphVol W Sᶜ)`
  (`weightedMedianDev_signedInd`), and `dsiRatio W (signedInd S) = dirConductance W S`
  (`dsiRatio_signedInd`). Combining this with the signed-indicator majorant theorem establishes the
  main continuous equivalence eq. (1.3) (`isLeast_dsiRatio`, `sInf_dsiRatio_eq_minDirConductance`).

### 3. Constant `p = 1` Subproblem Minimizers When `L(s^k) = 0` (`article.tex`, lines 628, 666, 1242, 1252)

- **Compiled source claim**: Section 3 (line 628) states that subproblem (3.5a) admits an
  analytical solution via Algorithm A.1 with $\boldsymbol{x}^{k+1}$
  remaining nonconstant, while Algorithm A.1 (line 1242) prescribes
  $\boldsymbol{x}^{k+1} \in \mathsf{Sgn}(\boldsymbol{s}^k)/n$ in the branch $\|\boldsymbol{s}^k\|_1 \le 1$
  ($L(\boldsymbol{s}^k) = 0$).
- **Counterexample**: Remark A.1 (`\label{remark: nonconstant}`, line 1252) establishes nonconstancy
  of $\boldsymbol{x}^{k+1}$ under the strict descent hypothesis $L(\boldsymbol{s}^k) < 0$
  ($\|\boldsymbol{s}^k\|_1 > 1$). When $L(\boldsymbol{s}^k) = 0$ ($\|\boldsymbol{s}^k\|_1 = 1$),
  `exists_const_isMinOn_lpUnitSphere_one_singleArc2` (`RelaxedDsi.lean`) exhibits a nonconstant
  iterate $\boldsymbol{x} = (1, 0)$ on `singleArc2` and subgradient
  $\boldsymbol{s} = (1, 0) \in \partial Q_{r(\boldsymbol{x})}(\boldsymbol{x})$ with
  $\|\boldsymbol{s}\|_1 = 1$ and $L(\boldsymbol{s}) = 0$ for which the constant vector
  $(1/2, 1/2) \in \mathsf{Sgn}(\boldsymbol{s})/2$ lies on the $\ell^1$ unit sphere and globally
  minimizes $\boldsymbol{y} \mapsto \|\boldsymbol{y}\|_\infty - \langle \boldsymbol{y}, \boldsymbol{s}\rangle$,
  falling outside the domain $\mathbb{R}^n \setminus \{t\mathbf{1}\}$ of $r$.
- **Sharp repair**: Under $L(\boldsymbol{s}^k) < 0$ ($\|\boldsymbol{s}^k\|_1 > 1$), every subproblem
  minimizer on `lpUnitSphere p V` is nonconstant for all $p \in [1, \infty]$
  (`isNonconstantVec_of_isMinOn_of_dsiSubproblemVal_neg`, `isNonconstantVec_algA1Vec`). For general
  three-step trajectories, `IsThreeStepDsiSeq` records nonconstancy explicitly and
  `IsDsiAcceptedSeq` (matching Algorithm 3.1's acceptance test $r^{k+1} < r^*$) halts whenever
  $L(\boldsymbol{s}^k) = 0$, preserving unconditional monotonicity (`IsThreeStepDsiSeq.antitone`,
  `IsDsiAcceptedSeq.antitone`).

### 4. Subgradient `y`-Component Sign in Algorithm 3.2 and Theorem 3.4 (`article.tex`, lines 863–870, 931–934)

- **Compiled source claim**: Algorithm 3.2 (`\label{alg:subgradient selection}`, lines 931–934)
  sets $\boldsymbol{y} = \chi_{i^*} \boldsymbol{d}^\delta$ if $J(\boldsymbol{x}) = 0$ and
  $\boldsymbol{y} = \mathsf{Sign}(J(\boldsymbol{x})) \boldsymbol{d}^\delta$ otherwise, and
  Theorem 3.4 states that when
  $V_{\boldsymbol{b}} \neq \emptyset$, the selected vector $\boldsymbol{s}^k$ lies in
  $\partial Q_{r^k}(\boldsymbol{x}^k)$ with $s^k_{i^*} = b_{i^*} / \mathrm{Vol}(V)$ and
  $L(\boldsymbol{s}^k) < 0$.
- **Counterexamples**: Two sign discrepancies occur in lines 931–934 (`SubgradientSelection.lean`):
  1. Since $J(\boldsymbol{x}) = |\sum_i d_i^\delta x_i| \ge 0$ (eq. (1.6)) and
     $\mathsf{Sign}(t) = 1$ for $t \ge 0$ (line 757), whenever
     $J_0(\boldsymbol{x}) := \sum_i d_i^\delta x_i < 0$ one has $\mathsf{Sign}(J(\boldsymbol{x})) = 1$
     instead of $\mathsf{Sign}(J_0(\boldsymbol{x})) = -1$ (cf. line 777), producing
     $+\boldsymbol{d}^\delta \notin \partial J(\boldsymbol{x})$ and
     $\boldsymbol{s} \notin \partial Q_r(\boldsymbol{x})$ on `singleArc2` at $\boldsymbol{x} = (-1, 1)$
     (`paperSelectSubgradY_notMem_vecSubdiff_singleArc2`).
  2. When $J(\boldsymbol{x}) = 0$ and $d_{i^*}^\delta < 0$, the coordinate
     $\chi_{i^*} d_{i^*}^\delta = -\chi_{i^*} |d_{i^*}^\delta|$ has the opposite sign from the term
     $+\chi_{i^*} |d_{i^*}^\delta|$ in $b_{i^*}$ (eq. (3.22), line 822). On the 3-vertex loopless
     positive-degree digraph `erratum4Digraph` at $\boldsymbol{x} = (0, 1, 1)$ and median $\alpha = 1$,
     `paperSelectSubgradient_sum_abs_eq_one_erratum4Digraph` proves $V_{\boldsymbol{b}} = \{1\} \neq \emptyset$
     while the verbatim selector outputs $\boldsymbol{s} \in \partial Q_r(\boldsymbol{x})$ with
     $\|\boldsymbol{s}\|_1 = 1$ and $L(\boldsymbol{s}) = 0$ for every $p \in [1, \infty]$.
- **Sharp repair**: Defining `selectSubgradY` with `posSign (netImbalance W x)` when
  $J(\boldsymbol{x}) \neq 0$ and `dsiBoundaryChi W x α iStar * posSign (deltaDegree W iStar)` when
  $J(\boldsymbol{x}) = 0$ ensures `selectSubgradient ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x`
  (`selectSubgradient_mem_vecSubdiff`), `(selectSubgradient)_{i^*} = b_{i^*} / Vol(V)`
  (`selectSubgradient_apply_self`), $\|\boldsymbol{s}^k\|_1 > 1$, $L(\boldsymbol{s}^k) < 0$, and
  $r^{k+1} < r^k$ whenever $i^* \in V_{\boldsymbol{b}}$ (`dsiSubproblemVal_selectSubgradient_neg`,
  `dsiRatio_lt_of_isMinOn_selectSubgradient`).

### 5. Binary Iterates, Median Flip Formula, and Orientation-Reversing Flips in Theorem 3.5 (`article.tex`, lines 967–1033)

- **Compiled source claims**: Section 3.2, Theorem 3.5 (`\label{them:local convergence}`,
  lines 967–969) states that any limit $\boldsymbol{x}^*$ of the DSI algorithm belongs to the
  $1$-flip local minimum set $C_r$. Its proof asserts that:
  (a) Algorithm A.1 ($p = 1$) always outputs binary-scaled vectors
  $\boldsymbol{x}^* / \|\boldsymbol{x}^*\|_\infty \in \{-1, 1\}^n$ (line 978);
  (b) $N(\boldsymbol{x}) - N(R_i \boldsymbol{x}) = -|\Delta - d_i x_i| + |\Delta + d_i x_i|$ with
  middle condition $\Delta \le d_i \|\boldsymbol{x}\|_\infty$ and value $2\Delta x_i$
  (eqs. (3.33)–(3.34), lines 990–1004, 1017–1020); and
  (c) $l_i \in (\partial J(\boldsymbol{x}))_i$ can always be chosen so that
  $2 x_i l_i = J(\boldsymbol{x}) - J(R_i \boldsymbol{x})$ (lines 1007–1011, 1022–1031).
  Theorem 3.5 is the terminal theorem of Section 3.2, with no subsequent paper results
  depending on it, and Section 4.1 is formalized independently.
- **Counterexamples**:
  1. *Non-binary $p = 1$ outputs (`SubproblemSolver.lean`)*: When $m_0 < n$ in Algorithm A.1
     (lines 1235–1236), coordinates $m_0 < i \le n$ are set to $0$. On `directedPath3` at
     $\boldsymbol{x} = (1, 0, 0)$ with $\boldsymbol{s} = (1, -1, 0) \in \partial Q_r(\boldsymbol{x})$,
     `exists_nonbinary_algA1Vec_subdiff_directedPath3` shows $m_0 = 2 < 3$ so every Algorithm A.1
     output has coordinate $2$ equal to $0$. By contrast, the $p = \infty$ solver
     `solveSubproblemTop` always outputs $\{-1, 1\}^V$ vectors (`abs_solveSubproblemTop`).
  2. *Median flip sign and scaling (`FlipDifferences.lean`)*: For binary-scaled vectors,
     $N(\boldsymbol{y}) = \|\boldsymbol{y}\|_\infty \mathrm{Vol}(V) - |\sum_j d_j y_j|$
     (`weightedMedianDev_of_forall_abs_eq`), hence
     $N(\boldsymbol{x}) - N(R_i \boldsymbol{x}) = |\Delta - d_i x_i| - |\Delta + d_i x_i|$
     (`weightedMedianDev_sub_weightedMedianDev_coordSignFlip`), separated from line 990 on
     `unbalancedCycle3` at $\boldsymbol{x} = (1, 1, -1)$ where
     $N(\boldsymbol{x}) - N(R_0 \boldsymbol{x}) = -2 \neq 2$
     (`weightedMedianDev_sub_coordSignFlip_ne_neg_on_unbalancedCycle3`), with middle regime
     $|\Delta| \le d_i \|\boldsymbol{x}\|_\infty$ and homogeneous coordinate $-\Delta / \|\boldsymbol{x}\|_\infty$.
     Despite the sign flip, `exists_mem_vecSubdiff_weightedMedianDev_two_mul_eq_sub` proves there
     always exists $\boldsymbol{v} \in \partial N(\boldsymbol{x})$ satisfying
     $2 x_i v_i = N(\boldsymbol{x}) - N(R_i \boldsymbol{x})$.
  3. *Orientation-reversing flips in $J$ and $C_r$ counterexample (`LocalConvergence.lean`)*: When
     $J_0(\boldsymbol{x})$ and $J_0(R_i \boldsymbol{x})$ have opposite strict signs
     ($J_0(\boldsymbol{x}) J_0(R_i \boldsymbol{x}) < 0$, equivalently $|\kappa| < |d_i^\delta| \|\boldsymbol{x}\|_\infty$
     with $J_0(\boldsymbol{x}) \neq 0$), $(\partial J(\boldsymbol{x}))_i = \{\mathsf{Sign}(J_0(\boldsymbol{x})) d_i^\delta\}$
     is a singleton whereas
     $J(\boldsymbol{x}) - J(R_i \boldsymbol{x}) = |\kappa + d_i^\delta x_i| - |\kappa - d_i^\delta x_i| = 2\,\mathrm{sgn}(d_i^\delta x_i)\,\kappa$,
     so solving $2 x_i l_i = J(\boldsymbol{x}) - J(R_i \boldsymbol{x})$ requires
     $l_i = \mathrm{sgn}(d_i^\delta)\,\kappa / \|\boldsymbol{x}\|_\infty$ with
     $|l_i| = |\kappa| / \|\boldsymbol{x}\|_\infty < |d_i^\delta|$, which lies strictly inside
     $(-|d_i^\delta|, |d_i^\delta|)$ rather than in $(\partial J(\boldsymbol{x}))_i$. On the
     strongly connected, loopless, positive-degree 4-vertex digraph `erratum5Digraph` at
     `erratum5Vec = ![1, 1, 1, -1]`, `erratum5Digraph_counterexample` proves that `erratum5Vec` is
     binary stationary (`IsDsiStationary`, `dsiBoundarySet = ∅`, so DSI halts immediately with
     $r(\boldsymbol{x}^*) = 5/14$), yet flipping coordinate $0$ reverses $J_0$ from $+8$ to $-22$
     and strictly reduces $r(R_0 \boldsymbol{x}^*) = 9/31 < 5/14$, so $\boldsymbol{x}^* \notin C_r$.
- **Sharp repairs**: `LocalConvergence.lean` establishes three exact local-optimality guarantees for
  every binary stationary point `IsDsiStationary W x` on a loopless nonnegative digraph with
  positive total degrees:
  1. $r(\boldsymbol{x}) \le r(R_i \boldsymbol{x})$ holds for every nonconstant flip satisfying
     orientation consistency $0 \le J_0(\boldsymbol{x}) J_0(R_i \boldsymbol{x})$
     (`dsiRatio_le_coordSignFlip_of_isDsiStationary_of_nonneg_mul`,
     `mem_localMinSet_of_isDsiStationary_of_forall_nonneg_mul`);
  2. $\boldsymbol{x} \in C_r$ (`localMinSet W`) holds unconditionally on all weight-balanced and
     symmetric digraphs (`mem_localMinSet_of_isDsiStationary_of_isWeightBalanced`,
     `mem_localMinSet_of_isDsiStationary_of_isSymm`); and
  3. on arbitrary loopless nonnegative digraphs, the active single-directed conductance of the
     associated bipartition $S = \{j \in V \mid x_j > 0\}$ ($\varphi^+$ when
     $\mathrm{cut}^+(S) \le \mathrm{cut}^-(S)$, $\varphi^-$ when
     $\mathrm{cut}^-(S) \le \mathrm{cut}^+(S)$) is unconditionally $1$-flip locally optimal
     (`active_orientation_local_min_of_isDsiStationary`).
  Moreover, `exists_halt_or_stationary_le_two_pow_card_of_top_dsi` and
  `exists_stationary_le_two_pow_card_of_top_dsi` prove finite-step termination within $2^{|V|}$
  iterations for the $p = \infty$ boundary-detected DSI iteration.

### 6. Binary `{0, 1}` Quadratic Cut Numerator in Section 4.1 (`article.tex`, line 1114)

- **Compiled source claim**: Line 1114 formulates $\varphi_D(G)$ over nonconstant
  $\boldsymbol{x} \in \{0, 1\}^n$ with numerator
  $\sum_{i \to j \in A} w_{ij}(x_i + x_j - 2 x_i x_j)$.
- **Counterexample**: Because $x_i + x_j - 2 x_i x_j$ equals $1$ on both
  $S \times \bar{S}$ and $\bar{S} \times S$, `gurobiCutNum_indVec` (`Conductance.lean`) proves
  $\sum_{i, j} w_{ij}((\mathbf{1}_S)_i + (\mathbf{1}_S)_j - 2(\mathbf{1}_S)_i(\mathbf{1}_S)_j) = \mathrm{cut}^+(S) + \mathrm{cut}^-(S)$,
  giving $\varphi^+(S) + \varphi^-(S)$ (`gurobiRatio_indVec`) rather than
  $\varphi_D(S) = \min\{\varphi^+(S), \varphi^-(S)\}$. On `singleArc2`,
  `minDirConductance_singleArc2_ne_sInf_gurobiRatio` proves $\varphi_D(G) = 0 \neq 1$.
- **Sharp repair**: Replacing the numerator by
  $\min\{\sum_{i, j} w_{ij}\max(0, x_i - x_j), \sum_{i, j} w_{ij}\max(0, x_j - x_i)\}$ recovers
  $\min\{\mathrm{cut}^+(S), \mathrm{cut}^-(S)\}$ and $\varphi_D(G)$ across all weighted digraphs
  (`min_sum_max_sub_indVec_eq_minDirCut`, `sInf_repairedBinaryRatio_eq_minDirConductance`).
