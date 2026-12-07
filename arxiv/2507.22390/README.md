# Global Descent Method for Non-convex Multi-objective Optimization Problems (`arXiv:2507.22390v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization, proved under standard Lean axioms, of the
analytical theory in:

> Bikram Adhikary, Md Abu Talhamainuddin Ansary, and Savin Treanță,
> *Global Descent Method for Non-convex Multi-objective Optimization Problems*,
> `arXiv:2507.22390v1` (30 July 2025).

## Formalization Notes

The notes below record four statement discrepancies identified while formalizing Bikram Adhikary,
Md Abu Talhamainuddin Ansary, and Savin Treanță, *Global Descent Method for Non-convex
Multi-objective Optimization Problems*, `arXiv:2507.22390v1` (`MOGDM.tex`), in Lean 4. Every
counterexample below is proved in [`ErrataCounterexamples.lean`](Papers/arxiv_2507_22390/ErrataCounterexamples.lean)
on `EuclideanSpace ℝ (Fin 2)` ($n = 2, m = 2$) while simultaneously satisfying the paper's full
standing-assumption bundle `IsStandingMOGDMSetup` (Assumptions 1–4, [`StandingBenchmarks.lean`](Papers/arxiv_2507_22390/StandingBenchmarks.lean)).

---

### 1. Norm Gap vs. Coordinatewise Gap in Eq. (9)

- **Source location**: `MOGDM.tex`, Section 3, Eq. (9) (lines 331–335), invoked in
  the proof of Theorem 3.6 (lines 980–983), `arXiv:2507.22390v1`.
- **Printed statement**: Eq. (9) selects
  $$0 < \tau < \min \{ \lvert \boldsymbol{\theta}^\dagger - \boldsymbol{\theta}^{\dagger\dagger} \rvert :
  \boldsymbol{\theta}^\dagger, \boldsymbol{\theta}^{\dagger\dagger} \in \boldsymbol{\theta}^\dagger_{\text{all}},\;
  \boldsymbol{\theta}^\dagger \neq \boldsymbol{\theta}^{\dagger\dagger} \}$$
  and asserts (lines 334–335 and 980–983) that whenever $\theta_j(z^{\dagger\dagger}) < \theta_j(z^\dagger)$
  for all $j \in \mathfrak{I}_m$, the coordinatewise inequality
  $\theta_j(z^{\dagger\dagger}) < \theta_j(z^\dagger) - \tau$ follows.
- **Note**: In multi-objective space ($m \geq 2$), a vector norm (whether $\ell_\infty$ or
  Euclidean $\ell_2$) between two distinct objective vectors in $\boldsymbol{\theta}^\dagger_{\text{all}}$
  can exceed $\tau$ because one coordinate differs by much more than $\tau$, while another
  coordinate has a positive difference strictly smaller than $\tau$. Consequently, bounding $\tau$
  below pairwise vector norms does not imply $\theta_j(z^{\dagger\dagger}) < \theta_j(z^\dagger) - \tau$
  in every coordinate.
- **Standing-assumption counterexample**: `Papers.arxiv_2507_22390.counterexample_eq2_2_norm_gap_standing`
  constructs a smooth non-convex double-well problem on `EuclideanSpace ℝ (Fin 2)` ($n = 2, m = 2$)
  satisfying `IsStandingMOGDMSetup` with two strict locally weakly efficient interior solutions
  $z^\dagger$ and $z^{\dagger\dagger}$ (with $z^{\dagger\dagger}$ globally Pareto efficient and
  strongly dominating $z^\dagger$) such that every pair of distinct vectors in
  `localWeakEffValues (sublevelSet θ z0) θ` has distance strictly greater than $\tau = 1$ in both
  the sup-norm and Euclidean $\ell_2$-norm, yet $\theta_0(z^{\dagger\dagger}) \not< \theta_0(z^\dagger) - 1$
  and no feasible $z' \in \Omega$ satisfies $\forall j,\; \theta_j(z') < \theta_j(z^\dagger) - 1$.
  (See also `exists_distinct_values_norm_gt_tau_not_coord_lt` in [`Preliminaries.lean`](Papers/arxiv_2507_22390/Preliminaries.lean).)
- **Formalized statement**: `Papers.arxiv_2507_22390.IsCoordGapTau` requires $0 < \tau$ to lie
  strictly below every positive *coordinatewise* difference $y_1(j) - y_2(j) > 0$ among
  $y_1, y_2 \in \boldsymbol{\theta}^\dagger_{\text{all}}$. Whenever $\boldsymbol{\theta}^\dagger_{\text{all}}$
  is finite (Assumption 3), such a parameter $\tau > 0$ always exists
  (`exists_isCoordGapTau_of_finite`) and directly implies
  $\theta_j(z^{\dagger\dagger}) < \theta_j(z^\dagger) - \tau$ (`IsCoordGapTau.lt_sub_of_lt`).

---

### 2. Evaluation Point in the Second Claim of Theorem 3.2

- **Source location**: `MOGDM.tex`, Section 3, Theorem 3.2 (line 382; proof at
  lines 391–392), `arXiv:2507.22390v1`.
- **Printed statement**: The second sentence of Theorem 3.2 states: *"If, in addition, $z^\dagger$
  be a global weak efficient solution of $\boldsymbol{\theta}$ over $\Omega$, then
  $\mathcal{G}_{j,\varsigma,\vartheta,z^\dagger}(z^\dagger) < 0$ for at least one $j$."*
- **Note**: By definition of $\mathcal{G}_{j,\varsigma,\vartheta,z^\dagger}$ (Eq. (8), line 316) and $A_\varsigma(0) = 0$, evaluating at the anchor $z = z^\dagger$ itself
  yields $\mathcal{G}_{j,\varsigma,\vartheta,z^\dagger}(z^\dagger) = 0$ for every $j \in \mathfrak{I}_m$
  (`mogdf_self`). As the two-line proof at lines 391–392 indicates by appealing to Theorem 3.1, the intended evaluation point is any non-anchor feasible point
  $z \in \Omega \setminus \{z^\dagger\}$.
- **Standing-assumption counterexample**: `Papers.arxiv_2507_22390.counterexample_theorem_c1_second_claim_at_anchor`
  exhibits a smooth standing-assumption instance (`IsStandingMOGDMSetup`) on `EuclideanSpace ℝ (Fin 2)`
  with an interior globally efficient (hence globally weakly efficient) anchor $z^\dagger$,
  exponential shaping kernel `expShaping`, $\vartheta > 0$, and $0 < \varsigma < \min\{1, \vartheta/\ell\}$
  for which $\mathcal{G}_{j,\varsigma,\vartheta,z^\dagger}(z^\dagger) = 0$ for all $j$, refuting
  $\exists j,\; \mathcal{G}_{j,\varsigma,\vartheta,z^\dagger}(z^\dagger) < 0$.
- **Formalized statement**: `Papers.arxiv_2507_22390.exists_mogdf_lt_zero_of_isWeaklyEfficient`
  proves that if $z^\dagger$ is globally weakly efficient for $\boldsymbol{\theta}$ on $\Omega$,
  then for every $z \in \Omega$ with $z \neq z^\dagger$, there exists $j$ such that
  $\mathcal{G}_{j,\varsigma,\vartheta,z^\dagger}(z) < 0$; equivalently, $z^\dagger$ is a global
  strict weakly efficient solution of $-\mathcal{G}_{\varsigma,\vartheta,z^\dagger}$ on $\Omega$
  (`isStrictWeaklyEfficient_neg_mogdf`).

---

### 3. Omitted $\mathcal{P}_2$ Upper Bound on $\varsigma$ in Theorem 3.4

- **Source location**: `MOGDM.tex`, Section 3, Theorem 3.4 (lines 688–744; proof
  at lines 746–787), `arXiv:2507.22390v1`.
- **Printed statement**: For a non-critical point $\bar{z} \in \mathrm{int}(\Omega) \setminus \{z^\dagger\}$
  with $\theta_j(\bar{z}) \geq \theta_j(z^\dagger)$ for at least one $j$, Theorem 3.4 asserts that
  *any* direction $s$ satisfying $s^\top(\bar{z} - z^\dagger) > 0$ is a descent direction of
  $\mathcal{G}_{\varsigma,\vartheta,z^\dagger}$ at $\bar{z}$ whenever $\vartheta$ satisfies the
  $\mathcal{R}_2$ lower bound and $\varsigma$ satisfies $0 < \varsigma < \min\{1, \vartheta/\mathcal{M}, \dots\}$
  involving only $\mathcal{Q}_2$ (and $\mathcal{Q}_3$ when $c' > 0$), omitting the
  $\mathcal{P}_2 = \{i \in \mathcal{I}_1 : s^\top \nabla\theta_i(\bar{z}) > 0\}$ upper bound
  $\varsigma < \frac{\vartheta}{\|\bar{z} - z^\dagger\|} \frac{s^\top(\bar{z} - z^\dagger)}{\max_{i \in \mathcal{P}_2} s^\top \nabla\theta_i(\bar{z})}$
  that was included in Theorem 3.3 (lines 461–471).
- **Note**: In the proof of Theorem 3.4 for $j \in \mathcal{I}_1$ (lines 748–787), the text
  switches from proving directional descent $s^\top \nabla\mathcal{G}_j(\bar{z}) < 0$ along an
  arbitrary $s$ to proving by contradiction that $\bar{z}$ is not Fritz John critical when all
  objectives lie in $\mathcal{I}_1$. For a general vector $s$ with $s^\top(\bar{z} - z^\dagger) > 0$
  (for example, $s$ nearly orthogonal to $\bar{z} - z^\dagger$ with large positive inner product
  $s^\top \nabla\theta_i(\bar{z})$ for $i \in \mathcal{P}_2$), the condition $\varsigma < \vartheta/\mathcal{M}$
  does not control $\varsigma \, s^\top \nabla\theta_i(\bar{z}) - \vartheta \frac{s^\top(\bar{z} - z^\dagger)}{\|\bar{z} - z^\dagger\|}$
  because $\|s\|$ does not cancel. By contrast, for the radial direction $s = \bar{z} - z^\dagger$
  used in Theorem 3.5, Cauchy–Schwarz implies the $\mathcal{P}_2$ bound
  automatically from $\varsigma < \vartheta/\mathcal{M}$.
- **Standing-assumption counterexample**: `Papers.arxiv_2507_22390.counterexample_theorem_3_4_missing_P2_bound`
  constructs a smooth standing-assumption problem (`IsStandingMOGDMSetup`) on `EuclideanSpace ℝ (Fin 2)`,
  a non-critical point $\bar{z} \in \hat{\Omega}(z^\dagger)$ with $\mathcal{I}_1 = \mathfrak{I}_2$
  and $\mathcal{I}_2 = \mathcal{I}_3 = \emptyset$, a direction $s$ with $s^\top(\bar{z} - z^\dagger) > 0$,
  and parameters $\vartheta > 0$, $0 < \varsigma < \min\{1, \vartheta/\mathcal{M}\}$ satisfying all
  printed hypotheses of Theorem 3.4, for which $s$ fails to be a descent direction simultaneously
  for `flatRightShaping` ($c' = 0$) and `expShaping` ($c' > 0$).
- **Amended formulations**:
  1. `Papers.arxiv_2507_22390.isDescentDirection_mogdf_on_basinHat_of_dirPos` (and
     `isDescentDirection_mogdf_of_dirPos_bounds`) restores the `dirPos (idxEq θ zDag zBar)` upper
     bound on $\varsigma$ for arbitrary directions $s$ with $s^\top(\bar{z} - z^\dagger) > 0$ while
     retaining the sharpened $\mathcal{R}_2$ lower bound on $\vartheta$ across all points in
     `basinHat Ω θ zDag`.
  2. `Papers.arxiv_2507_22390.isDescentDirection_mogdf_radial` proves radial descent along
     $s = \bar{z} - z^\dagger$ under $\varsigma < \min\{1, \vartheta/\mathcal{M}\}$ (and the $c' > 0$
     bound) with no extra $\mathcal{P}_2$ hypothesis, supporting Theorem 3.5 (`not_isFritzJohnCritical_mogdf_on_basinHat`).
  3. `Papers.arxiv_2507_22390.not_isFritzJohnCritical_mogdf_of_forall_eq` formalizes the direct
     contradiction proof of lines 748–787 when $\boldsymbol{\theta}(\bar{z}) = \boldsymbol{\theta}(z^\dagger)$.

---

### 4. Strictness of $z^{\dagger\dagger}$ and Local vs. Global Efficiency of $z'$ in Theorem 3.6 and Definition 1

- **Source location**: `MOGDM.tex`, Section 3, Definition 1 `(C3)` (line 311)
  and Theorem 3.6 (lines 967–1050), `arXiv:2507.22390v1`.
- **Printed statement**: Theorem 3.6 assumes $z^{\dagger\dagger} \in \mathrm{int}(\Omega)$ is a
  local weak efficient solution of $\boldsymbol{\theta}$ with
  $\theta_j(z^{\dagger\dagger}) < \theta_j(z^\dagger)$ for all $j \in \mathfrak{I}_m$, and concludes
  that for sufficiently small $\vartheta > 0$ and $0 < \varsigma < 1$,
  $\mathcal{G}_{\varsigma,\vartheta,z^\dagger}$ has a weak efficient solution $z' \in \Omega$ in
  $N(z^{\dagger\dagger}, \varepsilon) \subset \Omega$ with $\theta_j(z') < \theta_j(z^\dagger) - \tau$.
- **Note**: Two distinct issues arise in the statement and proof:
  1. **Strict local weak efficiency of $z^{\dagger\dagger}$**: Line 978 of the proof writes
     $\theta_j(z^{\dagger\dagger}) \leq \theta_j(z)$ on $N(z^{\dagger\dagger}, \varepsilon)$, and
     lines 990–994 and 1034–1045 claim that $L = \{z \in N(z^{\dagger\dagger}, \varepsilon) : \dots\}$
     is compact with $L \setminus B$ contained strictly inside the open ball
     $N(z^{\dagger\dagger}, \varepsilon)$. If $z^{\dagger\dagger}$ is merely a non-strict local weak
     efficient solution (for instance, lying on a flat connected plateau segment where
     $\boldsymbol{\theta}$ is constant — note that Assumption 3 explicitly allows infinitely many
     local weak efficient points sharing finitely many objective values, line 298), then for every
     $\delta > 0$ the level set $L$ meets the boundary of $N(z^{\dagger\dagger}, \varepsilon)$, and
     the radial term $-\vartheta \|z - z^\dagger\|$ strictly decreases all coordinates of
     $\mathcal{G}_{\varsigma,\vartheta,z^\dagger}$ along the plateau away from $z^\dagger$,
     eliminating all local weak efficient points of $\mathcal{G}_{\varsigma,\vartheta,z^\dagger}$ in
     every dominating neighborhood $N(z^{\dagger\dagger}, \varepsilon) \subset \Omega$.
  2. **Local vs. global weak efficiency of $z'$**: In Section 2 (line 241), unqualified *"weak
     efficient solution"* denotes global weak efficiency, whereas Definition 1 `(C3)` (line 311)
     requires a *local* weak efficient solution $z'$, and lines 1043–1048 of the proof verify
     optimality only on a small open neighborhood $N(\varepsilon', z') \subset L \setminus B$. When
     $\Omega$ also contains a third, deeper distant basin $z_{\text{glob}} \in \Omega$ with
     $\boldsymbol{\theta}(z_{\text{glob}}) < \boldsymbol{\theta}(z')$ and
     $\|z_{\text{glob}} - z^\dagger\| > \|z' - z^\dagger\|$, $\mathcal{G}_{\varsigma,\vartheta,z^\dagger}(z_{\text{glob}})$
     strictly dominates $\mathcal{G}_{\varsigma,\vartheta,z^\dagger}(z')$ in every coordinate for
     every $\vartheta > 0$, so $z'$ is locally weakly efficient on $\Omega$ but not globally weakly
     efficient on $\Omega$.
- **Standing-assumption counterexamples**: Two standalone theorems in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2507_22390/ErrataCounterexamples.lean) establish both phenomena on
  `EuclideanSpace ℝ (Fin 2)` ($n = 2, m = 2$) under `IsStandingMOGDMSetup` and `IsCoordGapTau`:
  - `Papers.arxiv_2507_22390.counterexample_theorem_3_6_nonstrict_plateau`: constructs a smooth
    standing-assumption problem with a globally Pareto-efficient (but non-strict locally weakly
    efficient) plateau point $z^{\dagger\dagger} \in \mathrm{int}(\Omega)$ strongly dominating
    $z^\dagger$ such that for *every* function $V : \mathbb{R} \to \mathbb{R}$ (in particular, every
    `IsShapingFunction`) and *every* $\vartheta > 0$, `mogdf V ϑ θ zDag` has no locally weakly
    efficient point in `Metric.ball zDag2 1`, admits **no** radius $\varepsilon > 0$ with
    `Metric.ball zDag2 ε ⊆ sublevelSet θ z0`,
    $\forall z \in B(z^{\dagger\dagger}, \varepsilon),\; \boldsymbol{\theta}(z) < \boldsymbol{\theta}(z^\dagger)$,
    and a locally weakly efficient point $z' \in B(z^{\dagger\dagger}, \varepsilon)$, and therefore
    fails `IsMOGDF`.
  - `Papers.arxiv_2507_22390.counterexample_theorem_3_6_not_global_weaklyEfficient`: constructs a
    smooth three-basin standing-assumption problem with strict locally weakly efficient interior
    solutions $z^\dagger$ and $z^{\dagger\dagger}$ (strongly dominating $z^\dagger$) for which a
    locally weakly efficient escape point $z'$ exists near $z^{\dagger\dagger}$ for small
    $\vartheta > 0$, yet for *every* `IsShapingFunction` and *every* $\vartheta > 0$, no point in
    `Metric.ball zDag2 1` — and no point in **any** dominating ball
    `Metric.ball zDag2 ε ⊆ sublevelSet θ z0` — is globally weakly efficient for `mogdf V ϑ θ zDag`
    on $\Omega$.
- **Formalized statement**: `Papers.arxiv_2507_22390.exists_localWeaklyEfficient_mogdf_near_better`
  assumes `IsStrictLocallyWeaklyEfficient Ω θ zDag2` and `IsCoordGapTau Ω θ τ` (replacing the single-index
  level set of lines 991–992 by the continuous max-excess gauge
  $\Phi(z) = \max_j (\theta_j(z) - \theta_j(z^{\dagger\dagger}))$ on the closed ball
  $\overline{B}(z^{\dagger\dagger}, \varepsilon)$) and proves existence of a *locally* weakly
  efficient solution $z' \in B(z^{\dagger\dagger}, \varepsilon)$ of `mogdf V ϑ θ zDag` on $\Omega$
  satisfying $\forall j,\; \theta_j(z') < \theta_j(z^\dagger) - \tau$. Correspondingly,
  `Preliminaries.lean` provides both the literal predicate `IsMOGDF` and the strict-superior variant
  `IsMOGDFStrict` (`IsMOGDF.isMOGDFStrict`, `isMOGDF_iff_isMOGDFStrict_of_forall_strict`), and
  `exists_nonconvex_two_basin_standing_mogdf` proves that both `IsMOGDFStrict` and `IsMOGDF` hold
  simultaneously on a concrete smooth non-convex multi-basin problem.

## Source & Attribution

- **Title**: *Global Descent Method for Non-convex Multi-objective Optimization Problems*
- **Author(s)**: Bikram Adhikary, Md Abu Talhamainuddin Ansary, Savin Treanță (Savin Treanta)
- **Copyright**: Copyright © 2025 Bikram Adhikary, Md Abu Talhamainuddin Ansary, Savin Treanță (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.22390 (`arXiv:2507.22390v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All declarations in `Papers/arxiv_2507_22390/` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero
open-conjecture hypotheses.

- **Formalized in full**:
  - **Section 2 (`Preliminaries`)**: ideal solutions, global and local Pareto
    efficiency and weak efficiency, strict global and local weak efficiency, global and local
    Pareto sets and fronts, collapse of local to global efficiency and Pareto fronts under
    convexity, Fritz John / Pareto criticality, first-order necessary optimality conditions, and convex / strictly convex sufficiency criteria.
  - **Section 3 (`Multi-objective global descent method`)**: initial sublevel sets
    and local weak efficient value sets (Assumptions 1–4, lines 261–283), diameter and gradient norm bounds, the
    interior non-dominating basin complement $\hat{\Omega}(z^\dagger)$,
    multi-objective global descent function conditions `(C1)`–`(C3)`,
    the two-parameter family $\mathcal{G}_{j,\varsigma,\vartheta,z^\dagger}$,
    shaping-kernel conditions `(V1)`–`(V2)` and Lemma 3.1, Theorems 3.1–3.6, joint parameter synthesis, and the
    non-dominated Pareto-front filtering identity of Algorithm 1 (lines 1169–1170).
  - **Section 4 shaping kernel (Eq. (15), lines 1182–1187)**: the explicit exponential
    shaping function $v_\varsigma(y) = \varsigma[(1 - c)(\frac{\varsigma(1 - c)}{1 - c\varsigma})^{y/\tau} + c]$
    for $0 < c < 1$, verification of `(V1)`–`(V2)`, the asymptotic slope law
    $\lim_{\varsigma \to 0^+} \varsigma c'(\varsigma) = 0$, plus a smooth $C^1$ quadratic-flat
    spline realizing the $c = 1, c' = 0$ regime.
  - **Multi-basin benchmark & formalization notes counterexamples**: a concrete smooth non-convex two-basin
    problem on `EuclideanSpace ℝ (Fin 2)` ($n = 2, m = 2$) jointly satisfying all standing
    assumptions (`IsStandingMOGDMSetup`) and both `IsMOGDFStrict` and `IsMOGDF` for the exponential
    shaping family, together with smooth standing-assumption counterexamples for four statement
    discrepancies documented in `## Formalization Notes`.
- **Outside formal scope**:
  - The iterative numerical search heuristics in Phases 0–2 of Algorithm 1 (Section 3.1,
    lines 1113–1168, which invoke external `MOSQCQP`/`fmincon`/`quadprog` subroutines and state no
    formal convergence theorem) and the empirical MATLAB benchmark counts, performance profiles,
    and test-problem listings in Section 4 and Appendix A (lines 1188–1545).

## Canonical Mathematical Carriers

Decision vectors in $\mathbb{R}^n$ are modeled on `EuclideanSpace ℝ (Fin n)` with inner product
`⟪·, ·⟫`, Euclidean norm `‖·‖`, and Fréchet gradient `gradient`, and vector-valued objectives
$\boldsymbol{\theta} : \mathbb{R}^n \to \mathbb{R}^m$ are modeled as
`θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ`. Foundational dominance, efficiency, Pareto-front, and
criticality predicates (`Multiobjective.StronglyDominates`, `Multiobjective.IsEfficient`,
`Multiobjective.IsWeaklyEfficient`, `Multiobjective.IsLocallyEfficient`,
`Multiobjective.IsLocallyWeaklyEfficient`, `Multiobjective.IsLocallyEfficient.isEfficient_of_convex`,
`Multiobjective.IsLocallyWeaklyEfficient.isWeaklyEfficient_of_convex`, `Multiobjective.paretoSet`,
`Multiobjective.paretoFront`, `Multiobjective.weakParetoSet`,
`Multiobjective.weakParetoFront`, `Multiobjective.weightedObj`, and `Multiobjective.IsParetoCritical`) are reused from
`PaperLib.Optimization.Multiobjective.LocalCriticality`, and all paper-specific declarations
reside in `namespace Papers.arxiv_2507_22390`.

## Section-to-Module Mapping

| Source section / item (`MOGDM.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 2: ideal solutions, strict weak efficiency, local/global Pareto fronts, convex collapse | [`Preliminaries.lean`](Papers/arxiv_2507_22390/Preliminaries.lean) | `IsIdealSolution`, `IsIdealSolution.isEfficient`, `IsStrictWeaklyEfficient`, `IsStrictLocallyWeaklyEfficient`, `localParetoSet`, `localParetoFront`, `localParetoFront_eq_paretoFront_of_convex` |
| Section 2, Theorem 2.1 & convex sufficiency | [`Preliminaries.lean`](Papers/arxiv_2507_22390/Preliminaries.lean) | `IsFritzJohnCritical`, `isFritzJohnCritical_iff_isParetoCritical`, `isFritzJohnCritical_of_isLocallyWeaklyEfficient`, `isFritzJohnCritical_of_isWeaklyEfficient`, `isFritzJohnCritical_of_isWeaklyEfficient_univ`, `isWeaklyEfficient_of_isFritzJohnCritical_convex`, `isEfficient_of_isFritzJohnCritical_strictConvex` |
| Section 3: Assumptions 1–4, implications, coordinatewise gap | [`Preliminaries.lean`](Papers/arxiv_2507_22390/Preliminaries.lean) | `sublevelSet`, `localWeakEffValues`, `exists_pos_max_dist_of_compact_interior_nonempty`, `exists_diam_bound_of_compact_interior_nonempty`, `exists_grad_bound_of_compact_contDiff`, `exists_pos_max_grad_of_compact_contDiff`, `IsCoordGapTau`, `IsCoordGapTau.lt_sub_of_lt`, `exists_isCoordGapTau_of_finite` |
| Section 3: basin complement & MOGDF definition | [`Preliminaries.lean`](Papers/arxiv_2507_22390/Preliminaries.lean) | `basinHat`, `IsDescentDirection`, `not_isFritzJohnCritical_of_isDescentDirection`, `IsMOGDF`, `IsMOGDFStrict`, `IsMOGDF.isMOGDFStrict`, `isMOGDF_iff_isMOGDFStrict_of_forall_strict` |
| Section 3.1, Algorithm 1 (lines 1169–1170): non-dominated Pareto-front filtering | [`Preliminaries.lean`](Papers/arxiv_2507_22390/Preliminaries.lean) | `paretoFront_eq_paretoSet_weakParetoFront`, `paretoSet_image_eq_paretoFront` |
| Section 3: shaping conditions `(V1)`–`(V2)`, auxiliary product $A_\varsigma$, Lemma 3.1 | [`ShapingKernel.lean`](Papers/arxiv_2507_22390/ShapingKernel.lean) | `IsShapingFunction`, `auxA`, `hasDerivAt_auxA`, `deriv_auxA`, `IsShapingFunction.gt_one_of_lt_neg_tau`, `IsShapingFunction.le_of_nonneg`, `IsShapingFunction.eq_of_nonneg_of_cPrime_eq_zero`, `IsShapingFunction.sub_lt_auxA_sub_of_le_neg_tau`, `IsShapingFunction.deriv_auxA_zero`, `IsShapingFunction.deriv_auxA_le_of_pos`, `IsShapingFunction.deriv_auxA_eq_of_pos_of_cPrime_eq_zero` |
| Section 4 (Eq. (15), line 1184): exponential shaping kernel & $c' = 0$ spline | [`ShapingKernel.lean`](Papers/arxiv_2507_22390/ShapingKernel.lean) | `expShapingBase`, `expShaping`, `expShapingCPrime`, `isShapingFunction_expShaping`, `tendsto_mul_expShapingCPrime_nhdsGT_zero`, `exists_varsigma_expShaping_mul_lt`, `flatRightShaping`, `isShapingFunction_flatRightShaping` |
| Section 3: Eq. (8) & Condition `(C1)` (Theorems 3.1–3.2) | [`GlobalDescent.lean`](Papers/arxiv_2507_22390/GlobalDescent.lean) | `mogdf`, `continuousOn_mogdf`, `hasGradientAt_mogdf_of_ne`, `gradient_mogdf_of_ne`, `inner_gradient_mogdf_of_ne`, `exists_neg_mogdf_gt_of_mem_basinHat`, `isStrictLocallyWeaklyEfficient_neg_mogdf`, `isLocallyWeaklyEfficient_neg_mogdf`, `exists_mogdf_lt_zero_of_isWeaklyEfficient`, `isStrictWeaklyEfficient_neg_mogdf` |
| Section 3: Condition `(C2)` (Theorems 3.3–3.5) | [`GlobalDescent.lean`](Papers/arxiv_2507_22390/GlobalDescent.lean) | `idxEq`, `idxGt`, `idxLt`, `dirZero`, `dirPos`, `dirNeg`, `card_dirNeg_lt_of_isFritzJohnCritical`, `isDescentDirection_mogdf_of_dirPos_bounds`, `isDescentDirection_mogdf_of_bounds`, `isDescentDirection_mogdf_on_basinHat`, `isDescentDirection_mogdf_on_basinHat_of_dirPos`, `isDescentDirection_mogdf_radial`, `not_isFritzJohnCritical_mogdf_of_forall_eq`, `not_isFritzJohnCritical_mogdf_on_basinHat`, `exists_vartheta_no_stationary_on_basinHat` |
| Section 3: Condition `(C3)` (Theorem 3.6) & joint parameter synthesis | [`GlobalDescent.lean`](Papers/arxiv_2507_22390/GlobalDescent.lean) | `exists_localWeaklyEfficient_mogdf_near_better`, `exists_params_isMOGDFStrict_expShaping_of_comonotone`, `exists_tau_params_isMOGDFStrict_expShaping_of_comonotone` |
| Standing-assumption bundle (Assumptions 1–4, lines 261–283) & smooth non-convex two-basin MOGDF witness | [`StandingBenchmarks.lean`](Papers/arxiv_2507_22390/StandingBenchmarks.lean) | `IsStandingMOGDMSetup`, `exists_nonconvex_two_basin_standing_mogdf` |
| Smooth standing-assumption counterexamples for Section 3 statement repairs | [`ErrataCounterexamples.lean`](Papers/arxiv_2507_22390/ErrataCounterexamples.lean) | `counterexample_theorem_c1_second_claim_at_anchor`, `counterexample_theorem_3_4_missing_P2_bound`, `counterexample_eq2_2_norm_gap_standing`, `counterexample_theorem_3_6_nonstrict_plateau`, `counterexample_theorem_3_6_not_global_weaklyEfficient` |
