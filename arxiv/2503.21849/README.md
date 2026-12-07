# Selection of the Fittest or Selection of the Luckiest (`arXiv:2503.21849v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Selection of the fittest or selection of the luckiest: the emergence of Goodhart's law in evolution*
- **Author(s)**: Bastien Mallein, Francesco Paparella, Emmanuel Schertzer, Zsófia Talyigás
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.21849 (`arXiv:2503.21849v2`); arXiv q-bio.PE (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the mathematical results of `luckyArXiv.tex` (`arXiv:2503.21849v2`) in Lean 4 inside `namespace Papers.arxiv_2503_21849`, exported from [`Papers/arxiv_2503_21849.lean`](Papers/arxiv_2503_21849/), with zero `sorry`s.

- **Formalized mathematical scope**:
  - **Deterministic profile dynamics & a priori regularity** (Sections 4.1–4.2 and S.2): extended-real log-profiles, phenotypic and genotypic operators, concavity preservation (`lem:concave`, `prop:regularityG`), Lipschitz estimates, dual threshold dynamics (`lem: s`, `prop: sngn`), free-boundary threshold uniqueness (`\eqref{eq: deterministicDynamic2}`), slope monotonicity (`lem: lambda`), and translation equivariance.
  - **Traveling waves, phase transition & selection properties** (Sections 4.2–4.3, S.1, and S.3): support normalization, steepness cutoff, slope and operator formulas (`lem:slope`, `cor:formula`), speed positivity and equation (`lem: speed`), explicit piecewise-linear traveling wave constructions and uniqueness characterizations in both the fully pulled (`prop:ful`, $\gamma < \gamma_c(\mu)$ and boundary $\gamma = \gamma_c(\mu)$) and semipulled (`prop:sem`, $\gamma > \gamma_c(\mu)$) regimes, the classification theorem (`thm: x`), the main existence/uniqueness/monotonicity theorem (`thm:main`), $\mu \to 1$ continuity and conditional uniform convergence remarks, and selection dominance/alignment (`thm:reprod`).
  - **Single-lineage ancestral structure** (Sections 4.4–4.5, S.1, and S.4.1): sharp parental argmax characterization (`lem: Ax`), monotonicity and finite-time convergence of backward iterations $A^j(x)$ and $(A^+)^j(x)$ (`thm:ancestralLineages`), bulk-separation remark ($L < -c_1$ and $g(-c_1) = c_1 < \gamma$ for $\mu < 1$), and monotonicity of the ancestral interval width $\mu \mapsto \chi(\mu, \gamma)$.
  - **Finite-size particle model, exact Laplace tail asymptotics & sexual reproduction** (Sections 2, 4.1, S.1.1, and S.6): super-exponential mutation densities (`laplacePDFReal` at $\alpha = 1$), finite-population truncation selection dynamics, exact closed-form Laplace tail probabilities (`sect:tails`, `\eqref{eqn:tail1}`, `\eqref{eqn:tail2}`), non-asymptotic exponential bounds and iterated $\varepsilon \to 0^+$ / $N \to \infty$ $\log(\cdot)/\log N$ asymptotics for `\eqref{eq:tail}`, conditional uniform distribution limit at $\mu = 1$, and the sexual reproduction reduction (`\eqref{eq: sex2}` = `\eqref{eq:sex1}`), free-boundary mass conservation, and concavity preservation (`sexualPhiTwo_eq_sexualPhiOne`, `iSup_sexualGenoStep_eq_gamma`, `sexualDynGeno_isConcaveProfile`).
- **Non-theorem heuristics and numerical figures**: Section 3 and Section S.1.4 simulations, Section 4.5/S.4.2 coalescent heuristics (the noisy exponential $K$-BRW comparison invoking Cortines–Mallein and Schertzer–Wences Theorem 2.7 for $N_e$), Section S.5 finite-size correction heuristics, and empirical plots (`Fig. 1`, `Fig. 3`, `Fig. 4`, `Fig. 5`, `Fig. 6`, `Fig. 7`, and top panels of `Fig. 2`) are heuristic/simulation exposition rather than formal theorems in the source.
- **Statement discrepancies (`## Formalization Notes`)**: Two local discrepancies in `luckyArXiv.tex` (`arXiv:2503.21849v2`) were identified, disproved via concrete and universal counterexamples, and sharply amended in [`Errata.lean`](Papers/arxiv_2503_21849/Errata.lean) (see `## Formalization Notes` below).

## Formalization Notes

All declarations below are verified in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in
[`Papers/arxiv_2503_21849/Errata.lean`](Papers/arxiv_2503_21849/Errata.lean) (and downstream modules) against the
compiled source `luckyArXiv.tex` (`arXiv:2503.21849v2`).

### 1. Reversed Integration Limits in `\eqref{eq: gint}` (`luckyArXiv.tex:1014`, `arXiv:2503.21849v2`)

- **Compiled claim**: In Theorem `\ref{x}` (`luckyArXiv.tex:1014`, `arXiv:2503.21849v2`), a
  normalized traveling wave supported on `[L, 0]` is expressed via its piecewise-constant
  derivative `g'` as
  $$g : x \in \mathbb{R} \mapsto \pi\!\left(\int_x^0 g'(y)\,\mathrm{d}y\right).$$
- **Note**: Since `g(0) = 0` and `g(x) > 0` on `(L, 0)`, the Fundamental Theorem of
  Calculus yields
  $$\int_x^0 g'(y)\,\mathrm{d}y = g(0) - g(x) = -g(x) < 0 \qquad (x \in (L, 0)),$$
  so the literal expression evaluates to $\pi(-g(x)) = -\infty$ (`⊥` in `EReal`) at every
  interior point $x \in (L, 0)$, disagreeing with $g(x) > 0$.
- **Counterexamples & universal refutations** (`Errata.lean`):
  - `Papers.arxiv_2503_21849.erratum_eq_gint_fullyPulled_false` and
    `Papers.arxiv_2503_21849.erratum_eq_gint_semiPulled_false`: universal disproofs across
    both regimes showing $\pi(\int_x^0 g'(y)\,\mathrm{d}y) = \bot \neq g(x)$ for every
    normalized concave traveling wave and every $x \in (L, 0)$.
  - `Papers.arxiv_2503_21849.erratum_eq_gint_concrete_counterexample`: explicit numerical
    counterexample at $(\gamma, \mu) = (2/5, 2/5)$ and $x = -1$, where $g(-1) = 2/5$ while
    $\pi(\int_{-1}^0 g'(y)\,\mathrm{d}y) = \bot$.
  - `Papers.arxiv_2503_21849.not_forall_eq_gint_literal`: refutation of the universally
    quantified literal identity under all standing and local hypotheses of Theorem `\ref{x}`.
- **Formalized statement**: Reversing the integration limits to $\int_0^x g'(y)\,\mathrm{d}y =
  -\int_x^0 g'(y)\,\mathrm{d}y$ makes the representation valid for all $x \in \mathbb{R}$:
  $$g(x) = \pi\!\left(\int_0^x g'(y)\,\mathrm{d}y\right) = \pi\!\left(-\int_x^0 g'(y)\,\mathrm{d}y\right).$$
  This adjusted formulation is proved across `erratum_eq_gint_repair`, `fullyPulledWave_integral_eq`,
  `prop_ful`, `semiPulledWave_integral_eq`, `prop_sem_integral_eq`, and `thm_x`.

### 2. Flat Slope-`1` Segment in Semipulled $A^+(x)$ (`\label{lem: Ax}`, `luckyArXiv.tex:1362`, `arXiv:2503.21849v2`)

- **Compiled claim**: In Lemma `\ref{lem: Ax}` (`luckyArXiv.tex:1362`, `arXiv:2503.21849v2`), for
  a traveling wave $g$ with speed $v$, phenotypic threshold $s$, steepness cutoff $d$, and
  $\gamma > \gamma_c(\mu)$, the rightmost parental argmax
  $$A^+(x) := \mathrm{Argmax}_{y \in \mathbb{R}} \{g(y) - |x + v - y|\}$$
  is stated as $A^+(x) = \min(0, \max(x + v, d))$ for all $x \in [L, 0]$.
- **Note**: Let $K = \lfloor 2/\mu \rfloor$. When $K \mu = 2$ (i.e., $2/\mu \in \mathbb{N}$),
  the $K$-th affine segment of $g$ on $[s - (K+1)v, s - Kv]$ has slope $K\mu - 1 = 1$, and
  $d = \max(L, s - (K+1)v)$. If in addition $s < 0$ and $x \in [L, s - (K+1)v)$, then $L < d$
  and $c := x + v < s - Kv$, while $y \mapsto g(y) - y$ is constant on $[d, s - Kv]$.
  Hence the objective $y \mapsto g(y) - |c - y|$ attains its maximum throughout the interval
  $[\max(c, d), s - Kv]$ rather than uniquely at $\max(c, d)$, giving
  $$A^+(x) = s - K v > \min(0, \max(x + v, d)).$$
  (The proof sketch at `luckyArXiv.tex:1374` implicitly assumed $g'(y) < 1$ on $(d, s-v)$, which
  fails on $(d, s - Kv)$ precisely when $2/\mu \in \mathbb{N}$ and $s < 0$.)
- **Counterexamples & universal refutations** (`Errata.lean`):
  - `Papers.arxiv_2503_21849.erratum_lem_Ax_counterexample`: concrete counterexample at
    $(\gamma, \mu) = (4/5, 1/2)$ ($K = 4$, $v = 1/5$, $s = -1/2 < 0$, $d = -3/2$) and
    $x = -31/20 \in (L, 0)$, where $A^+(x) = s - 4v = -13/10$ whereas
    $\min(0, \max(x + v, d)) = -27/20$.
  - `Papers.arxiv_2503_21849.not_forall_lem_Ax_literal`: universal refutation of the literal
    semipulled formula $A^+(x) = \min(0, \max(x + v, d))$ under all standing and regime
    hypotheses.
- **Amended formulation & downstream stability**:
  - `lem_Ax_semiPulled` and `erratum_lem_Ax_repair` establish the exact characterization for all
    $x \in [L, 0]$:
    $$A^+(x) = \begin{cases} s - K v & \text{if } K \mu = 2 \text{ and } x < s - (K+1)v,\\ \min(0, \max(x + v, d)) & \text{otherwise.} \end{cases}$$
  - `ancestralMax_eq_min_zero_max` proves that the literal formula $A^+(x) = \min(0, \max(x + v, d))$
    holds whenever $K\mu < 2$, $s \ge 0$, or $x \ge s - (K+1)v$.
  - `thm_ancestralLineages` and `erratum_lem_Ax_repair` verify that monotonicity of $A^+$ on
    $[L, 0]$ and the eventual-ancestry conclusions of Theorem `\ref{thm:ancestralLineages}`
    still hold unconditionally across all parameter values (since $s - Kv \le 0$ and iterates
    advance by at least $v$ until reaching $[s - v, 0]$).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2503_21849/Defs.lean) | Truncation projector `piProj`, profile predicates, phenotypic/genotypic operators, deterministic dynamics `dynGeno`, `IsTravelingWave`, `criticalGamma`, `waveSpeed`, `ancestralMin`/`ancestralMax` |
| [`Apriori.lean`](Papers/arxiv_2503_21849/Apriori.lean) | Tropical sup-convolution, `lem_concave`, `prop_regularityG`, Lipschitz bounds, `lem_s_antitone`, `prop_sngn`, free-boundary threshold uniqueness, `lem_lambda`, translation equivariance |
| [`SlopeAndSpeed.lean`](Papers/arxiv_2503_21849/SlopeAndSpeed.lean) | Support interval & translation normalization, `steepCutoff`, `lem_slope`, `cor_formula`, `lem_speed_pos`, `lem_speed_formula`, `lem_speed` |
| [`FullyPulled.lean`](Papers/arxiv_2503_21849/FullyPulled.lean) | Explicit piecewise-linear `fullyPulledWave`, integral & derivative API, `fullyPulledWave_isTravelingWave`, `prop_ful` |
| [`SemiPulled.lean`](Papers/arxiv_2503_21849/SemiPulled.lean) | Explicit piecewise-linear `semiPulledWave`, steepness cutoff, integral & derivative API, `semiPulledWave_isTravelingWave`, `prop_sem` |
| [`MainTheorems.lean`](Papers/arxiv_2503_21849/MainTheorems.lean) | Unified `canonicalWave`, `travelingWave_unique_up_to_translation`, `thm_x`, `waveSpeed` monotonicity & $\mu \to 1$ limits, `thm_main`, `thm_reprod` |
| [`AncestralLineages.lean`](Papers/arxiv_2503_21849/AncestralLineages.lean) | Variational characterization of `ancestralArgmaxSet`, `lem_Ax_fullyPulled`, `lem_Ax_semiPulled`, `ancestralMax_eq_min_zero_max`, `lem_Ax`, `thm_ancestralLineages`, bulk-separation and $\chi$-monotonicity remarks |
| [`StochasticAndSexual.lean`](Papers/arxiv_2503_21849/StochasticAndSexual.lean) | Section 2 particle model (`superExpPDFReal`, `asexualParticleStep`), Section 4.1 Laplace tail bounds & asymptotics (`\eqref{eq:tail}`), and $\mu = 1$ conditional uniform convergence (`laplacePairMeasure_one_cond_le_tendsto`) |
| [`TailAsymptotics.lean`](Papers/arxiv_2503_21849/TailAsymptotics.lean) | Section S.1.1 (`sect:tails`) exact closed-form Laplace tail formulas (`laplacePairMeasure_sum_gt_eq_of_{nonneg,neg}`, `laplacePairMeasure_sum_gt_log_eq`, `laplacePairMeasure_joint_tail_exact_pos`, `laplacePairMeasure_joint_tail_tendsto_pos`) and open-ball $\varepsilon \to 0^+$ iterated $\liminf$/$\limsup$ limits (`\eqref{eqn:tail2}`) |
| [`SexualReproduction.lean`](Papers/arxiv_2503_21849/SexualReproduction.lean) | Section 4.1 & S.6 sexual reduction (`sexualPhiTwo_eq_sexualPhiOne`), free-boundary mass conservation (`iSup_sexualGenoStep_eq_gamma`), and concavity preservation (`sexualDynGeno_isConcaveProfile`) |
| [`Errata.lean`](Papers/arxiv_2503_21849/Errata.lean) | Non-vacuity witnesses across all regimes (`nonvacuity_*`), counterexamples, universal refutations, and amended formulations (`erratum_eq_gint_*`, `erratum_lem_Ax_*`) |

## Main Results & Source Correspondence

| Source Label (`luckyArXiv.tex`) | Lean Declaration(s) (`Papers.arxiv_2503_21849.*`) | Notes |
| :--- | :--- | :--- |
| Sec. 2 (`sec:theModel`, L140–177) | `superExpPDFReal`, `superExpPDFReal_one_eq_laplacePDFReal`, `asexualParticleStep`, `asexualParticleStep_selection_dominates` | Finite-size branching-selection particle model |
| Sec. 4.1 (`\eqref{eq:tail}`, L247–253) & Sec. S.1.1 (`sect:tails`, L603–648) | `laplacePairMeasure`, `laplacePairMeasure_sum_gt_{lower,upper,upper_one}`, `laplacePairMeasure_sum_gt_eq_of_{nonneg,neg}`, `laplacePairMeasure_sum_gt_log_eq`, `laplacePairMeasure_tendsto_log_div_log`, `laplacePairMeasure_joint_tail_{exact_pos,tendsto_pos,open_eq_closed,lower,upper,liminf,limsup,liminf_tendsto,limsup_tendsto}` | Exact closed-form Laplace tail probabilities, non-asymptotic bounds, and $\varepsilon \to 0^+$ / $N \to \infty$ asymptotics |
| Sec. 4.1 (`\eqref{eq: deterministicDynamic2}`, L277–285) | `phenoBar_strictAnti_of_le_gamma`, `iSup_genoStep_eq_gamma_iff`, `dynThresholdNext_unique_iSup_eq_gamma` | Uniqueness of free-boundary threshold $s_n$ satisfying $\sup g_n = \gamma$ |
| `\label{thm:main}` (`luckyArXiv.tex:695–706`) | `thm_main`, `waveSpeed_strictMonoOn_Ioc`, `waveSpeed_strictAntiOn_Ico`, `waveSpeed_le_at_criticalGamma`, `waveSpeed_strictAntiOn_of_one_lt`, `waveSpeed_monotoneOn_mu`, `criticalGamma_antitoneOn` | Existence, uniqueness up to translation, piecewise speed, monotonicity & optimality |
| Remark at $\mu = 1$ (`luckyArXiv.tex:710–712`) | `laplacePairMeasure_one_sum_gt_eq`, `laplacePairMeasure_one_cond_le_tendsto`, `tendsto_criticalGamma_one`, `tendsto_waveSpeed_one` | Conditional uniform convergence at $\mu = 1$ and continuous extension limits as $\mu \to 1$ |
| `\label{thm:ancestralLineages}` (`luckyArXiv.tex:747–754`) | `thm_ancestralLineages`, `ancestralMin_monotoneOn`, `ancestralMax_monotoneOn` | Monotonicity and finite-time convergence of $A^j(x)$ and $(A^+)^j(x)$ |
| Remark on $c_1$ (`luckyArXiv.tex:756–758`) | `semiPulledWave_at_neg_ancestralWidth` | Verifies $L < -c_1$, $g(-c_1) = c_1 < \gamma$ ($\mu < 1$), and $g(-c_1) = \gamma$ ($\mu > 1$) |
| `\label{thm:reprod}` (`luckyArXiv.tex:772–780`) | `thm_reprod`, `thm_reprod_fullyPulled`, `thm_reprod_semiPulled` | Selection of the luckiest ($\gamma < \gamma_c$) vs selection of the fittest ($\gamma > \gamma_c$) |
| `\label{lem:concave}` (`luckyArXiv.tex:874–881`) | `lem_concave_hypograph`, `lem_concave` | Concavity preservation under tropical sup-convolution |
| `\label{prop:regularityG}` (`luckyArXiv.tex:895–898`) | `prop_regularityG`, `dynGeno_isConcaveProfile_and_bddAbove` | Concavity propagation along $(p_n, g_n)$ |
| `\label{lem: s}` (`luckyArXiv.tex:922–928`) | `iSup_phiOp_eq_phenoBar`, `lem_s_antitone` | Antitonicity of $\xi \mapsto \sup_x \Phi_\xi[g](x)$ |
| `\label{prop: sngn}` (`luckyArXiv.tex:945–953`) | `prop_sngn`, `isWellPosedDynamics_of_hasCompactSupport` | Dual threshold characterization and mass conservation $\sup g_{n+1} = \gamma$ |
| `\label{lem: lambda}` (`luckyArXiv.tex:964–966`) | `lem_lambda` | Monotonicity of $x \mapsto \Phi_\xi[g](x) + x$ |
| `\label{x}` (`luckyArXiv.tex:1009–1042`) | `thm_x`, `canonicalWave_isTravelingWave`, `canonicalWave_hasDerivAt`, `travelingWave_unique_up_to_translation`, `erratum_eq_gint_*` | Piecewise-linear profiles with amended integral limits in `\eqref{eq: gint}` |
| `\label{lem:slope}` (`luckyArXiv.tex:1053–1056`) | `lem_slope`, `steepCutoff_mem` | Slope bounds on $(-\infty, 0]$, $[d, \infty)$, and $[L, d]$ |
| `\label{cor:formula}` (`luckyArXiv.tex:1063–1074`) | `cor_formula`, `phiOp_eq_of_gt_zero`, `phiOp_eq_of_mem_Icc`, `phiOp_eq_of_lt_steepCutoff` | Three-branch formula for $\Phi_s[g]$ |
| `\label{lem: speed}` (`luckyArXiv.tex:1108–1117`) | `lem_speed`, `lem_speed_pos`, `lem_speed_formula` | Strict speed positivity and speed equation |
| `\label{prop:ful}` (`luckyArXiv.tex:1153–1161`) | `prop_ful`, `fullyPulledWave_isTravelingWave` | Fully pulled characterization and existence |
| `\label{prop:sem}` (`luckyArXiv.tex:1212–1218`) | `prop_sem`, `semiPulledWave_isTravelingWave` | Semipulled characterization and existence |
| `\label{lem: Ax}` (`luckyArXiv.tex:1350–1365`) | `lem_Ax`, `lem_Ax_fullyPulled`, `lem_Ax_semiPulled`, `ancestralMax_eq_min_zero_max`, `erratum_lem_Ax_*` | Sharp parental argmax characterization with flat slope-$1$ amendment for $2/\mu \in \mathbb{N}$ |
| Remark on $\chi$ (`luckyArXiv.tex:486`) | `ancestralIntervalWidth_monotoneOn_mu` | Monotonicity of $\mu \mapsto v_{\mathrm{s}} - s_{\mathrm{s}}$ on $(0, \infty) \setminus \{1\}$ |
| Sec. 4.1 & S.6 (`\eqref{eq: deterministicDynamic2sex}`, `\eqref{eq:sex1}`, `\eqref{eq: sex2}`, L288–296, L1743–1799) | `sexualPhiTwo_eq_sexualPhiOne`, `iSup_sexualGenoStep_eq_gamma`, `sexualGenoStep_isConcaveProfile`, `sexualDynGeno_isConcaveProfile` | Equivalence of two-parent and reduced sexual operators, mass conservation, and concavity preservation |

## Shared Mathematical Libraries Used

- **Mathlib & TauCeti**: `EReal`, `Convex.hypograph`, `ConcaveOn`, `intervalIntegral`, `MeasureTheory.Measure`, `Tuple.sortDesc`, `TauCeti.Probability.laplaceMeasure`, `TauCeti.Probability.laplacePDFReal`, `TauCeti.Data.EReal.Operations`, `TauCeti.Analysis.Convex.EffectiveDomain`.
- **PaperLib**: `PaperLib.Analysis.AbstractConvexity.Basic` (`Convex.convex_hypograph_iff_convex_epigraph_neg`, `Convex.convex_hypograph_coe_iff`), `PaperLib.Optimization.VariationalAnalysis.InfimalConvolution` (`VariationalAnalysis.infConv`, `VariationalAnalysis.convex_epigraph_infConv`), `PaperLib.Data.EReal.Lattice`.
