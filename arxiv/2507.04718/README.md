# Beyond the stability (`arXiv:2507.04718v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Majid Akbarian, *Beyond the stability*, `arXiv:2507.04718v1` (submitted
2025-07-07, `arXiv math.DS`).

## Formalization Notes

The notes below record three mathematical statement and proof discrepancies identified while
formalizing Majid Akbarian, *Beyond the stability*, `arXiv:2507.04718v1`
(`report.tex`, submitted 2025-07-07), together with the
corresponding machine-checked counterexamples and amended statements in
`namespace Papers.arxiv_2507_04718`.

---

### 1. Vanishing of $M(x_0)$ at the Origin in Theorem 1 (and Theorem 2)

- **Compiled location**: `report.tex`, lines 68–86, Theorem 1 (equation `(equ.7)`) and Theorem 2.
- **Printed statement**: Theorem 1 assumes that $M(x_0)$ is a bounded and continuous function on $D$
  bounding the integrated positive overshoot of $W^*$ along trajectories starting at $x(t_0) = x_0$,
  without requiring $M(0) = 0$ (and writes the lower limit of integration in `(equ.7)` as $0$,
  whereas lines 134, 151, and 200 write $t_0$ for trajectories initialized at $t_0 \ge 0$).
- **Counterexample (`Papers.arxiv_2507_04718.not_isNonautUniformlyStable_overshoot_positive_M0`)**:
  On `EuclideanSpace ℝ (Fin n)` for any $n \ge 1$ (`[NeZero n]`) with $D = \mathbb{R}^n$, consider
  the smooth autonomous vector field
  $$f(t, x) = (1 - \|x\|^2)\, x$$
  with $V(t, x) = V_1(x) = V_2(x) = \frac{1}{2}\|x\|^2$, $W^*(t, x) = (1 - \|x\|^2)\|x\|^2$, and
  constant function $M(x_0) = \frac{1}{2}$. Then $f(t, 0) = 0$, $W^*(t, 0) = 0$, $M$ is bounded and
  continuous on $\mathbb{R}^n$, $\dot{V}(t, x) - \max\{W^*(t, x), 0\} \le 0$ everywhere, global
  solutions exist on $[t_0, \infty)$ for all $t_0 \ge 0$ and $x_0 \in \mathbb{R}^n$, and both the
  finite-horizon integral $\int_{t_0}^{t_1} \max\{W^*(\tau, x(\tau)), 0\}\, d\tau$ and the improper
  integral $\int_{t_0}^\infty \max\{W^*(\tau, x(\tau)), 0\}\, d\tau$ (including $t_0 = 0$) are
  bounded above by $\frac{1}{2} = M(x_0)$. Nevertheless, every nonzero trajectory starting inside
  the open unit ball satisfies $\|x(t)\| \to 1$ as $t \to \infty$, so $x = 0$ is not uniformly
  stable.
- **Formalization**: Requiring $M(0) = 0$ (and integrating from the initial time $t_0$) restores
  uniform stability in `isNonautUniformlyStable_of_overshoot`,
  `isNonautUniformlyStable_of_overshoot_improper`, and `theorem1_uniformlyStable`, as well as
  uniform and global uniform asymptotic stability in
  `isNonautUniformlyAsymptoticallyStable_of_overshoot`,
  `isNonautUniformlyAsymptoticallyStable_of_overshoot_improper`,
  `isNonautGloballyUniformlyAsymptoticallyStable_of_overshoot`,
  `theorem2_uniformlyAsymptoticallyStable`, and `theorem2_globallyUniformlyAsymptoticallyStable`
  (in [`OvershootStability.lean`](Papers/arxiv_2507_04718/OvershootStability.lean)). Note that in the paper's separable
  example (`report.tex`, line 226), $M(x_0) = M_1 \|x_0\|^2 e^{2 M_1}$ satisfies $M(0) = 0$.

---

### 2. Joint Continuity in $(t, x)$ and Uniform Drift Bound $\|f(t, x)\| \le X$ in Theorem 3

- **Compiled location**: `report.tex`, lines 34–41 and lines 100–109, Theorem 3 (citing V. M.
  Matrosov, *On the stability of motion*, J. Appl. Math. Mech. 26(5), 1337–1353, 1962, `\cite{8}`).
- **Printed statement**: System `(equ.2)` (`report.tex`, line 41) assumes that $f(t, x)$ is
  piecewise continuous in $t$ and locally Lipschitz in $x$, and Theorem 3 states Matrosov's four
  Lyapunov conditions on $V$ and $W$ without stating Matrosov's standing hypotheses in `\cite{8}`
  that $f$ is jointly continuous in $(t, x)$ and uniformly bounded ($\|f(t, x)\| \le X$, a constant
  $X$ subsequently used in the proof of Corollary 1 at `report.tex`, line 157).
- **Counterexamples (`Papers.arxiv_2507_04718.not_uas_theorem3_piecewiseContinuous` and
  `Papers.arxiv_2507_04718.not_uas_theorem3_unboundedField`)**:
  On $D = B_2(0) \subset \mathbb{R}^2$ with $V(t, x) = \frac{1}{2}\|x\|^2$, $W(t, x) = x_1 x_2$,
  and $V^*(x) = -x_2^4$:
  1. *Piecewise-continuous switching in $t$*: `ODE.switchedMatrosovField` satisfies $f(t, 0) = 0$,
     piecewise continuity in $t$, local Lipschitz regularity in $x$, uniform boundedness
     $\|f(t, x)\| \le 14$ on $[0, \infty) \times B_2(0)$, $\dot{V}(t, x) \le -x_2^4 \le 0$,
     $|W(t, x)| \le 2$, and Definition 1 (`Metric.infDist` definite nonvanishing of $\dot{W}$ on
     $E(V^* = 0)$); yet for every candidate attraction radius $c > 0$, initializing at $t_0 = 0$
     with $\|x(0)\| = r_0 = \min(c / 2, 1) < c$ yields a global trajectory in $B_2(0)$ satisfying
     $\|x(t)\| = r_0 / \sqrt{1 + 2 r_0^2 \int_0^t \sin^2 \Theta_{\mathrm{sw}}(\tau)\, d\tau}
     > r_0 / 2$ for all $t \ge 0$ (since $\int_0^t \sin^2 \Theta_{\mathrm{sw}}(\tau)\, d\tau \le
     \frac{1}{2}$), so $x = 0$ is not uniformly asymptotically stable
     (`not_uas_theorem3_piecewiseContinuous`).
  2. *Unbounded smooth drift*: `ODE.unboundedMatrosovField` is $C^\infty$ on
     $\mathbb{R} \times \mathbb{R}^2$ (hence jointly continuous and locally Lipschitz in $x$) with
     $f(t, 0) = 0$ and satisfies $\dot{V}(t, x) \le -x_2^4 \le 0$, $|W(t, x)| \le 2$, and
     Definition 1 on $B_2(0)$, while $\sup_{t \ge 0, x \in B_2(0)} \|f(t, x)\| = \infty$; for every
     candidate attraction radius $c > 0$, initializing at $t_0 = \Phi(2) > 0$ (where $\Phi(u) =
     \int_0^u (1 + s^2 \sin^2 s)^{-1}\, ds$ is `ODE.smoothBurstInvPhase`) with $\|x(t_0)\| =
     r_0 = \min(c / 2, 1) < c$ yields a global trajectory in $B_2(0)$ satisfying
     $\|x(t)\| = r_0 / \sqrt{1 + 2 r_0^2 \int_{t_0}^t \sin^2 \Phi^{-1}(\tau)\, d\tau} > r_0 / 2$
     for all $t \ge t_0$ (since $\int_{t_0}^t \sin^2 \Phi^{-1}(\tau)\, d\tau \le \frac{1}{2}$), so
     $x = 0$ is not uniformly asymptotically stable (`not_uas_theorem3_unboundedField`).
- **Formalization**: Restoring Matrosov's standing hypotheses from `\cite{8}` — joint continuity
  of $f$ on $[0, \infty) \times B_H(0)$ and a uniform bound $\|f(t, x)\| \le X$ — yields uniform
  asymptotic stability in `ODE.isNonautUniformlyAsymptoticallyStable_matrosov`,
  `theorem3_matrosov_uniformlyAsymptoticallyStable`, and
  `theorem3_matrosov_uniformlyAsymptoticallyStable_of_infDist` (in
  [`MatrosovCriterion.lean`](Papers/arxiv_2507_04718/MatrosovCriterion.lean)).

---

### 3. Discontinuity of the Piecewise Ansatz for $W^*$ and $V_3$ in Corollary 1

- **Compiled location**: `report.tex`, lines 113–188, Corollary 1 and equations `(equ.12)` and
  `(equ.16)`.
- **Printed construction**: To construct $(W^*, V_3, M)$ for Theorem 2 from the data of Theorem 3,
  `(equ.12)` (`report.tex`, lines 125–131) defines $W^*(t, x) = 0$ when $V^*(x) < 0$ and
  $|\dot{W}(t, x)|$ when $V^*(x) = 0$, and lines 181–185 define $V_3$ piecewise by $-V^*(x)$ when
  $V^*(x) < 0$ and $|\dot{W}(t, x)|$ when $V^*(x) = 0$. However, Theorem 1 requires $W^*$ to be
  continuous on $[0, \infty) \times D_0$, and Theorem 2 requires $V_3$ to be a time-independent
  continuous positive-definite function on $D_0$.
- **Counterexample (`Papers.arxiv_2507_04718.not_continuousOn_rawMatrosov_planarDampedOscillator`)**:
  For the autonomous planar linear damped oscillator $\dot{x} = (x_2, -x_1 - x_2)$ on $B_1(0)
  \subset \mathbb{R}^2$ with $V(x) = \frac{1}{2}\|x\|^2$, $V^*(x) = -x_2^2$, and $W(x) = x_1 x_2$,
  all hypotheses of Theorem 3 hold and $|\dot{W}(t, x)| = |x_2^2 - x_1^2 - x_1 x_2|$ is independent
  of $t$. Yet on **every** open ball $B_c(0)$ ($c > 0$), taking $r = \min(c/2, 1/2) > 0$ and
  $x^{(k)} = (r, (k+1)^{-1}) \to x^* = (r, 0) \in E(V^* = 0)$ gives $V^*(x^{(k)}) < 0$, so the
  piecewise $W^*(0, x^{(k)}) = 0$ and piecewise $V_3(x^{(k)}) = (k+1)^{-2} \to 0$, whereas at $x^*$
  both evaluate to $|\dot{W}(0, x^*)| = r^2 > 0$. Thus neither function is continuous on any
  neighborhood of the origin.
- **Formalization**: On an attraction ball $B_c(0) \subseteq B_H(0)$ from `(equ.10)`, replacing
  the discontinuous indicator switch by a uniformly convergent dyadic hinge series constructs a
  time-independent continuous positive-definite rate $V_3$, continuous $W^*(t, x) = V_3(x)$ with
  $W^*(t, 0) = 0$, and bounded continuous $M$ with $0 \le M(x_0) \le 1$ and $M(0) = 0$ satisfying
  all finite-horizon and improper-integral hypotheses of Theorem 2 with the same $V$
  (`exists_overshoot_of_uas`, `exists_overshoot_of_matrosov`, and
  `corollary1_exists_overshoot_of_matrosov` in
  [`MatrosovOvershoot.lean`](Papers/arxiv_2507_04718/MatrosovOvershoot.lean)).

## Source & Attribution

- **Title**: *Beyond the stability*
- **Author(s)**: Majid Akbarian
- **Copyright**: Copyright © 2025 Majid Akbarian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04718 (`arXiv:2507.04718v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, theorems, corollaries, and benchmark derivations in the compiled LaTeX source
`report.tex` (lines 1–240) are formalized inside
`namespace Papers.arxiv_2507_04718` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with **no** external megatheorems and **no** open-conjecture or
preprint hypotheses.

Three statement and proof discrepancies in `arXiv:2507.04718v1` require mathematical hypotheses or
construction repairs for validity (`M(0) = 0` in Theorem 1, joint continuity and bounded drift
`‖f(t, x)‖ ≤ X` from Matrosov (1962) in Theorem 3, and a continuous dyadic hinge replacement for
the discontinuous piecewise switch in Corollary 1). Each discrepancy is documented in
`## Formalization Notes` alongside a machine-checked counterexample on `EuclideanSpace ℝ (Fin n)`
and its sharp amended theorem.

## Module Map

### Paper Modules (`Papers/arxiv_2507_04718/`)

- [`Papers/arxiv_2507_04718.lean`](Papers/arxiv_2507_04718/) — Umbrella module exporting all paper
  declarations.
- [`OvershootStability.lean`](Papers/arxiv_2507_04718/OvershootStability.lean) — Nonautonomous Lyapunov stability with
  integrable positive overshoot on proper real normed spaces and `EuclideanSpace ℝ (Fin n)`:
  Theorem 1 (`isNonautUniformlyStable_of_overshoot`,
  `isNonautUniformlyStable_of_overshoot_improper`, `theorem1_uniformlyStable`), Theorem 2
  (`isNonautUniformlyAsymptoticallyStable_of_overshoot`,
  `isNonautUniformlyAsymptoticallyStable_of_overshoot_improper`,
  `isNonautGloballyUniformlyAsymptoticallyStable_of_overshoot`,
  `theorem2_uniformlyAsymptoticallyStable`, `theorem2_globallyUniformlyAsymptoticallyStable`),
  smooth counterexample for $M(0) > 0$ (`not_isNonautUniformlyStable_overshoot_positive_M0`), and
  transient-growth global stability witness
  (`isNonautGloballyUniformlyAsymptoticallyStable_transientGrowthField`).
- [`MatrosovCriterion.lean`](Papers/arxiv_2507_04718/MatrosovCriterion.lean) — Zero-dissipation ensemble
  `zeroDissipationEnsemble`, Euclidean distance and `Metric.infDist` identities (Definition 1,
  `euclideanDist_eq_sqrt_sum_sq`, `infDist_eq_sInf_euclideanDist`,
  `isDefinitelyNonzeroOn_zeroDissipationEnsemble_iff`), Matrosov's uniform asymptotic stability
  criterion (Theorem 3, `theorem3_matrosov_uniformlyAsymptoticallyStable`,
  `theorem3_matrosov_uniformlyAsymptoticallyStable_of_infDist`), planar damped-oscillator witness
  (`planarDampedOscillator_matrosov_witness`), and counterexamples showing the necessity of joint
  continuity in $t$ and boundedness $\|f(t, x)\| \le X$ (`not_uas_theorem3_piecewiseContinuous`,
  `not_uas_theorem3_unboundedField`).
- [`MatrosovOvershoot.lean`](Papers/arxiv_2507_04718/MatrosovOvershoot.lean) — Annular neighborhood `(equ.13)` and
  single-visit dwell-time and $|\dot{W}|$ integral bounds `(equ.14)` (`matrosovAnnularSet`,
  `dwell_and_integral_abs_lyapunovDeriv_le`), discontinuity counterexample for the raw piecewise
  formulas `(equ.12)` and `(equ.16)` (`not_continuousOn_rawMatrosov_planarDampedOscillator`),
  dyadic hinge-series construction establishing Corollary 1 (`exists_overshoot_of_uas`,
  `exists_overshoot_of_matrosov`, `corollary1_exists_overshoot_of_matrosov`), and planar
  damped-oscillator witness (`planarDampedOscillator_corollary1_witness`).
- [`SeparableSystem.lean`](Papers/arxiv_2507_04718/SeparableSystem.lean) — Coordinate-separable nonautonomous system
  `(equ.17)`–`(equ.21)` (`separableField`, `separableLyapunov`, `separableOvershoot`), exact
  integrating-factor separation and logarithmic identity (`coord_eq_mul_exp_separableField`,
  `log_abs_coord_sub_eq_integral_separableField`), coordinate and Euclidean norm bounds
  (`abs_coord_le_mul_exp_separableField`, `norm_sq_le_separableField`), global forward solutions
  (`exists_isNonautGlobalSol_separableField`), strict positivity of $\dot{V}$ off the origin
  (`lyapunovDeriv_separableLyapunov_pos`), finite-horizon and improper-integral overshoot bounds
  (`integral_max_separableOvershoot_le`, `integrableOn_and_integral_max_separableOvershoot_Ici_le`),
  uniform stability via Theorem 1 (`isNonautUniformlyStable_separableField_ball`,
  `isNonautUniformlyStable_separableField`), and non-smooth planar witness
  (`isNonautUniformlyStable_separableField_exp_abs_fin2`).

### Shared ODE Foundations (`PaperLib/Analysis/ODE/`)

- `PaperLib.Analysis.ODE.NonautonomousStability` — Carathéodory/piecewise-continuous
  nonautonomous ODE solutions on `[ProperSpace E]`, continuation on trapped closed balls, orbital
  derivatives `ODE.lyapunovDeriv`, fundamental theorem of calculus along piecewise-continuous
  solutions, positive-definite comparison functions, and uniform / uniform asymptotic / global
  uniform asymptotic stability.
- `PaperLib.Analysis.ODE.Matrosov` — Definite nonvanishing predicate `ODE.IsDefinitelyNonzeroOn`,
  Matrosov's 1962 uniform asymptotic stability theorem
  `ODE.isNonautUniformlyAsymptoticallyStable_matrosov` on proper real Banach spaces, planar linear
  damped oscillator witness, and sharpness counterexamples for piecewise-continuous switching and
  unbounded drift.

## Source Correspondence Summary

| Source item (`report.tex`) | Lean declaration(s) in `Papers.arxiv_2507_04718` (and `ODE`) |
|:--- |:--- |
| System `(equ.2)` & stability defs `(equ.3)`–`(equ.5)` (L34–64) | `ODE.IsNonautLocalSol`, `ODE.IsNonautGlobalSol`, `ODE.IsNonautUniformlyStable`, `ODE.IsNonautUniformlyAsymptoticallyStable`, `ODE.IsNonautGloballyUniformlyAsymptoticallyStable` |
| Theorem 1, `(equ.6)`–`(equ.8)` (L68–81) | `isNonautUniformlyStable_of_overshoot`, `isNonautUniformlyStable_of_overshoot_improper`, `theorem1_uniformlyStable`, `not_isNonautUniformlyStable_overshoot_positive_M0` |
| Theorem 2, `(equ.9)` (L82–86) | `isNonautUniformlyAsymptoticallyStable_of_overshoot`, `isNonautUniformlyAsymptoticallyStable_of_overshoot_improper`, `isNonautGloballyUniformlyAsymptoticallyStable_of_overshoot`, `theorem2_uniformlyAsymptoticallyStable`, `theorem2_globallyUniformlyAsymptoticallyStable` |
| Definition 1 (L89–97) | `zeroDissipationEnsemble`, `euclideanDist_eq_sqrt_sum_sq`, `infDist_eq_sInf_euclideanDist`, `isDefinitelyNonzeroOn_zeroDissipationEnsemble_iff`, `ODE.IsDefinitelyNonzeroOn` |
| Theorem 3 (L100–109) | `theorem3_matrosov_uniformlyAsymptoticallyStable`, `theorem3_matrosov_uniformlyAsymptoticallyStable_of_infDist`, `not_uas_theorem3_piecewiseContinuous`, `not_uas_theorem3_unboundedField` |
| Corollary 1, `(equ.10)`–`(equ.16)` (L113–188) | `matrosovAnnularSet`, `dwell_and_integral_abs_lyapunovDeriv_le`, `not_continuousOn_rawMatrosov_planarDampedOscillator`, `exists_overshoot_of_uas`, `exists_overshoot_of_matrosov`, `corollary1_exists_overshoot_of_matrosov` |
| Separable system `(equ.17)`–`(equ.21)` (L190–235) | `separableField`, `coord_eq_mul_exp_separableField`, `norm_sq_le_separableField`, `lyapunovDeriv_separableLyapunov_pos`, `integral_max_separableOvershoot_le`, `integrableOn_and_integral_max_separableOvershoot_Ici_le`, `isNonautUniformlyStable_separableField_ball`, `isNonautUniformlyStable_separableField` |
