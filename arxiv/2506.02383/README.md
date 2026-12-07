# Formalization of *Rescaled topological entropy* (`arXiv:2506.02383v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the minor statement and proof discrepancies identified while formalizing E. Rego, C. Rojas, and X. Wen, *Rescaled topological entropy* (`Rescaled_topological_entropy_arXiv1.tex`, `arXiv:2506.02383v1`). In every case, the intended theorem remains valid and is proved under standard Lean axioms in `Papers/arxiv_2506_02383/`, while the literal unguarded or localized slip in `arXiv:2506.02383v1` is shown not to hold as stated by a compiling Lean 4 counterexample.

---

### 1. Definition of $k^*$-expansivity: missing $\delta > 0$ guard and unbound $s_0$ (Lines 249–250)

- **Source text (`Rescaled_topological_entropy_arXiv1.tex`, lines 249–250)**:
  > We say that $X$ is *k\*-expansive* `\cite{k}` if for every $\epsilon>0$ there is $\delta$ such that if $x,y\in M$ satisfy $d(\phi_s(x),\phi_{h(s)}(y))\leq \delta$ for every $s\in\mathbb{R}$ and some increasing homeomorphism $h:\mathbb{R}\to\mathbb{R}$ fixing $0$, then $\phi_{h(s_0)}(y)\in \phi_{[s_0-\epsilon,s_0+\epsilon]}(x)$.
- **Observation**:
  1. The quantifier on $\delta$ omits the positivity constraint $\delta > 0$. Without $\delta > 0$, choosing $\delta = -1$ makes the hypothesis $d(\phi_s(x), \phi_{h(s)}(y)) \le -1$ false for every pair $x, y$, so every $C^1$ vector field vacuously satisfies the literal condition.
  2. The variable $s_0$ on the right-hand side is left syntactically unbound; standard $k^*$-expansivity (Komuro, `\cite{k}`; Rojas–Wen–Yang, `\cite{rwy}`) requires the relation for some $s_0 \in \mathbb{R}$ (in particular, `rwy` proves every $k^*$-expansive vector field is rescaling expansive, and for `PeriodicOrbits.lean` / `Corollary 1`, existence of $s_0 \in \mathbb{R}$ yields orbit coincidence).
- **Lean counterexample (`ErrataCounterexamples.lean`)**:
  - `IsKStarExpansiveUnguarded` formalizes the literal unguarded predicate from lines 249–250 without `0 < δ`.
  - `isKStarExpansiveUnguarded_all` proves that every $C^1$ vector field on any closed manifold satisfies `IsKStarExpansiveUnguarded`.
  - `isKStarExpansiveUnguarded_torusPositiveEntropyVecField` and `not_isKStarExpansive_torusPositiveEntropyVecField` show that `torusPositiveEntropyVecField` on `RiemannianTorus2` satisfies `IsKStarExpansiveUnguarded` yet fails `IsKStarExpansive` because its singular locus `{1, -1} × Circle` contains nontrivial arcs of fixed points.
- **Resolution in formalization**: `Defs.lean` defines `IsKStarExpansive` with explicit `∃ δ > 0` and `∃ s₀ : ℝ`.

---

### 2. Rescaled separating sets and Lemma `\ref{rasca}` ball typo (Lines 587 & 670)

- **Source text (`Rescaled_topological_entropy_arXiv1.tex`, lines 587 & 670)**:
  - Line 587: defines `rescaled (t, \epsilon, K)-separating set` by requiring $E \subset K$ and $B(x, t, \epsilon) \cap E = \{x\}$ for all $x \in E$, using the unrescaled dynamical ball $B(x, t, \epsilon)$ instead of $B^*(x, t, \epsilon)$.
  - Line 670 (proof of Lemma `\ref{rasca}`): writes $B^*(y, t, \epsilon/4) \subset B(x, t, \epsilon)$ when invoking Lemma `\ref{symmetry}` instead of $B^*(y, t, \epsilon/4) \subset B^*(x, t, \epsilon)$.
- **Observation**:
  1. Using the unrescaled ball $B(x, t, \epsilon)$ in the definition of $S^*(t, \epsilon, K)$ forces $S^*(t, \epsilon, K) \le R(t, \epsilon/2)$ (`unrescaledSepMaxcardOn_le_flowSpanMincard`), collapsing the supremum separating-set entropy to at most the classical topological entropy $e(X)$. Whenever $0 = e(X) < e^*(X)$, Lemma `\ref{rasca}` fails under the literal unrescaled definition.
  2. The inclusion $B^*(y, t, \epsilon/4) \subset B(x, t, \epsilon)$ fails whenever $\|X\|$ exceeds $4$, even at $t = 0$.
- **Lean counterexamples (`ErrataCounterexamples.lean`)**:
  - `IsUnrescaledSepOn` and `unrescaledSepMaxcardOn` implement the literal line 587–590 definitions; `iSup_unrescaledSepEntropy_torusPositiveEntropyVecField_lt` proves that on `torusPositiveEntropyVecField` the resulting supremum entropy is `≤ 0 < rescaledTopEntropy`.
  - `not_rescaledBowenBall_quarter_subset_flowBowenBall` proves on `circleRotVecField 16` (`RiemannianCircle1`, norm `16`) that the antipodal point `-1` lies in `rescaledBowenBall X φ 0 1 (1 / 4)` while lying outside `Dynamics.flowBowenBall φ 0 1 1`.
- **Resolution in formalization**: `Defs.lean` defines `IsRescaledSepOn` with `rescaledBowenBall`, and `TopologicalEntropyProps.lean` applies Lemma `symmetry` (`exists_radius_rescaledBowenBall_quarter_subset`) to `rescaledBowenBall`.

---

### 3. Two-torus example: transit time across $[-2, -1]$ (Line 1055)

- **Source text (`Rescaled_topological_entropy_arXiv1.tex`, lines 1034–1055)**:
  Defines a $C^\infty$ function $\rho : [-2, 2] \to \mathbb{R}$ equal to $1$ on $[-2, -1] \cup [1, 2]$, $-x$ on $[-1/4, 1/4]$, and $x - 2/3$ on $[7/12, 9/12]$, sets $C = \{-2\} \times [0, 4]$, and states at line 1055:
  > Moreover, by the choice of $\rho$ we have $\|X(\varphi_n(p))\| = e^{-n}$ whenever $p \in C$.
- **Observation**: Because $\rho(x) = 1$ on $[-2, -1]$, any trajectory $\varphi_t(p) = (x(t), y)$ starting at $p = (-2, y) \in C$ travels at unit horizontal velocity across $[-2, -1]$ until reaching $x(1) = -1$ at $t = 1$, where $\|X(\varphi_1(p))\| = |\rho(-1)| = 1 \neq e^{-1}$. Exponential contraction $\|X(\varphi_n(p))\| = c\,e^{-n}$ only begins after the orbit enters $[-1/4, 1/4]$ (i.e., for $n \ge N_0$ with a constant $c > 0$).
- **Lean counterexample (`ErrataCounterexamples.lean`)**:
  - `torusSourceProfile` constructs an explicit $C^\infty$ function matching all three piecewise requirements at lines 1037–1041 (`contDiff_torusSourceProfile`, `torusSourceProfile_eq_one_of_le_neg_one`, `torusSourceProfile_eq_one_of_mem_right`, `torusSourceProfile_eq_neg_of_mem_center`, `torusSourceProfile_eq_sub_of_mem_third`).
  - `torusSourceProfile_ode_time_one_ne_exp` proves that every $C^1$ solution of $x'(t) = \rho(x(t))$ with $x(0) = -2$ satisfies $x(1) = -1$ and $|\rho(x(1))| = 1 \neq e^{-1}$.
- **Resolution in formalization**: `TorusExample.lean` realizes the torus construction directly on `RiemannianTorus2` using the smooth modulation $\rho(z) = -\mathrm{Im}(z)$ starting on the regular circle $\{(0, 1)\} \times S^1$, yielding the exact global trajectory $t \mapsto ((\tanh t, (\cosh t)^{-1}), w)$ with $\|X(\varphi_n(p))\| = (\cosh n)^{-1} \le 2 e^{-n}$ for all $n \in \mathbb{N}$.

---

### 4. Rescaled conjugacy invariance: global spanning-number inequality $R^*(t, \epsilon, X) \le R^*(t, \delta, Y)$ (Line 1081)

- **Source text (`Rescaled_topological_entropy_arXiv1.tex`, lines 1074–1081)**:
  Given $\epsilon > 0$ and $\delta > 0$ from rescaled continuity of $h : N \to M$ (line 1077), the proof states:
  > Then, if $F$ is rescaling $(t,\delta)$-spanning for $Y$, $h(F)$ is rescaling $(t,\epsilon)$-spanning for $X$ thus $R^*(t,\epsilon,X)\leq R^*(t,\delta,Y)$ for all $t\geq 0$.
- **Observation**: Being rescaled $(t, \delta)$-spanning for $Y$ only guarantees coverage of the superlevel set $N_\delta = \{y \in N : \|Y(y)\| \ge \delta\}$, whereas rescaled $(t, \epsilon)$-spanning for $X$ requires coverage of $M_\epsilon = \{x \in M : \|X(x)\| \ge \epsilon\}$. Since $h$ need not preserve fiber norms, $h^{-1}(M_\epsilon)$ need not be contained in $N_\delta$ (even when the line-1077 implication holds), so $R^*(t, \epsilon, X) \le R^*(t, \delta, Y)$ need not hold globally.
- **Lean counterexample (`ErrataScaleAndSphere.lean`)**:
  - `scaledCircle_line1081_counterexample` compares `Y = circleRotVecField 1` (norm `1`) on `RiemannianCircle1` against `X = scaledCircleRotVecField` (norm `10`) on `ScaledCircle1` (whose Riemannian metric is rescaled by $100$). The natural diffeomorphism `h` is a rescaled conjugacy (`IsRescaledConj`) satisfying line 1077 for $\epsilon = \delta = 2$, yet `rescaledSpanMincard Y φ_Y 0 2 = 0` (as $N_2 = \emptyset$) while `1 ≤ rescaledSpanMincard X φ_X 0 2` (as $M_2 = S^1 \neq \emptyset$).
- **Resolution in formalization**: In `EntropyBoundsAndConjugacy.lean` (`rescaledTopEntropyEReal_le_of_isRescaledConj`), Lemma `\ref{fria}` (`rescaledTopEntropyEReal_eq_iSup_compact`) localizes `e^*(X)` to compact subsets $K \subset M^*$; by `IsRescaledConj.continuousOn_regSet`, $h^{-1}(K) \subset N^*$ is compact and covered by $B^*(F, t, \delta)$ whenever $F$ is rescaled $(t, \delta, h^{-1}(K))$-spanning for $Y$, which proves $e^*(X) \le e^*(Y)$ and hence Item (5).

---

### 5. Periodic orbit growth bound: index truncation to $\lfloor t/\alpha \rfloor$ and $t/\alpha$ factor (Lines 1130–1136)

- **Source text (`Rescaled_topological_entropy_arXiv1.tex`, lines 1128–1137)**:
  > It follows that $v(t) \leq \sum_{n=1}^{\left[\frac{t}{\alpha}\right]} v_{\frac{\alpha}{2}}(n\alpha) \overset{\eqref{poro}}{\leq} \sum_{n=1}^{\left[\frac{t}{\alpha}\right]} S^*(n\alpha, \alpha, M_\delta)$, $\forall t \ge 0$. ... thus $v(t) \leq \frac{t}{\alpha} S^*(t, \alpha, N_\delta)$, $\forall t \ge 0$.
- **Observation**:
  1. The sum up to $n = \lfloor t/\alpha \rfloor$ only covers periods in $[\alpha/2, \lfloor t/\alpha \rfloor \alpha + \alpha/2]$. When $t - \lfloor t/\alpha \rfloor \alpha > \alpha/2$, orbits with primitive period near $t$ are omitted (and for $0 < t < \alpha$, the sum $\sum_{n=1}^0$ is empty while $v(t)$ can be positive).
  2. Even for $t \in (0, \alpha)$, the factor $t/\alpha < 1$ fails in $v(t) \le (t/\alpha) S^*(t, \alpha, M_\delta)$. (Lines 1133 and 1136 also print $M_\alpha$ and $N_\delta$ in place of $M_\delta$.)
- **Lean counterexamples (`ErrataScaleAndSphere.lean`)**:
  - `periodicOrbitCount_truncation_counterexample`: for `circleRotVecField (8 * π / 7)` (primitive period $7/4$) with $\alpha = 1$ and $t = 7/4$, `periodicOrbitCount φ t = 1` whereas the truncated sum up to $\lfloor t/\alpha \rfloor = 1$ equals `0`.
  - `periodicOrbitCount_time_div_alpha_counterexample`: for `circleRotVecField (8 * π / 3)` (primitive period $3/4$) with $\alpha = 1$, $t = 3/4$, and $\delta = 1$, `periodicOrbitCount φ t = 1` while `(t / α) * S^*(t, α, M_1) ≤ 3/4 < 1`.
- **Resolution in formalization**: `PeriodicOrbits.lean` sums up to $\lceil t/\alpha \rceil$ (`periodicOrbitCount_le_ceil_mul_rescaledSepMaxcardOn`) using time monotonicity up to $t + \alpha$, giving $v(t) \le \lceil t/\alpha \rceil S^*(t + \alpha, \alpha, M_\delta)$ for all $t \ge 0$ (and ensuring $\alpha/2 < P_0$, the uniform minimal period lower bound), which preserves the same asymptotic $\limsup_{t \to \infty} t^{-1} \log v(t) \le e^*(X)$ bound.

---

### 6. Example `\ref{eno}` on $S^2$: derivative monotonicity interval $[a, -\delta]$ (Lines 1203 & 1207)

- **Source text (`Rescaled_topological_entropy_arXiv1.tex`, lines 1184–1208)**:
  Constructs a $C^\infty$ approximation $\rho$ of $\rho_0(z) = (1 - z^2) e^{-1/(1-z^2)}$ with two additional zeros $-1 < b < a < 0 < 1$, and writes at lines 1202–1208:
  > Next, choose $\delta > 0$ small enough so that $\rho'(z) \in [\rho'(a), \rho'(-\delta)] \subset (0, \infty)$ for $z \in [a, -\delta]$. Then, `\begin{equation}\label{weissman}` $\rho'(z)(z^2 - 1) \le \rho'(a)(a^2 - 1)$, $\forall z \in [a, -\delta]$.
- **Observation**: Because $\rho_0$ is even and smooth at $0$, $\rho_0'(0) = 0$. If $\rho$ is obtained by a localized $C^\infty$ perturbation below $z = 0$ agreeing with $\rho_0$ on $[0, \infty)$, then $\rho'(0) = 0$ as well. Since $\rho'(a) > 0$, continuity of $\rho'$ implies $\rho'(-\delta) \to 0 < \rho'(a)$ as $\delta \to 0^+$, so $[\rho'(a), \rho'(-\delta)]$ is empty and `\eqref{weissman}` fails at $z = -\delta$ for every sufficiently small $\delta > 0$.
- **Lean counterexamples (`ErrataScaleAndSphere.lean`)**:
  - `hasDerivAt_sphereProfile0_zero`: proves `HasDerivAt sphereProfile0 0 0`.
  - `not_deriv_mono_on_Icc_of_eqOn_sphereProfile0`: proves that for *every* $C^1$ function $\rho$ agreeing with `sphereProfile0` on $[0, \infty)$ and satisfying $a \in (-1, 0)$ with $\rho'(a) > 0$, there exists $\delta_0 \in (0, -a)$ such that for all $\delta \in (0, \delta_0)$, both `Set.Icc (deriv ρ a) (deriv ρ (-δ)) = ∅` and `deriv ρ a * (a ^ 2 - 1) < deriv ρ (-δ) * ((-δ) ^ 2 - 1)`.
  - `enoConcreteProfile` and `example_eno_concrete_profile_erratum`: construct an explicit $C^\infty$ function satisfying all conditions of Example `\ref{eno}` (vanishing at $-1, -3/4, -1/2, 1$, positive on $(-1/2, 1)$, matching `sphereProfile0` on $[0, \infty)$, positive derivative at $-1/2$) and witnessing the line 1203/1207 failure.
- **Resolution in formalization**: `SphereExample.lean` chooses an interval $[a, a + \delta_1] \subset (b, 0)$ near $a$ by continuity of $z \mapsto \rho'(z)(z^2 - 1)$ at $a$ (where its value is $-\gamma = \rho'(a)(a^2 - 1) < 0$), ensuring $\rho'(z)(z^2 - 1) \le -\gamma / 2 < 0$ on $[a, a + \delta_1]$ and yielding exponential velocity decay along trajectories starting at level $z = a + \delta_1$.

## Source & Attribution

- **Title**: *Rescaled topological entropy*
- **Author(s)**: E. Rego, C. Rojas, X. Wen
- **Copyright**: Copyright © 2025 E. Rego, C. Rojas, X. Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.02383 (`arXiv:2506.02383v1`, formalized version `arXiv:2506.02383v1`, `Rescaled_topological_entropy_arXiv1.tex`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every formalizable compiled definition, lemma, proposition, theorem, corollary, and concrete example in `Rescaled_topological_entropy_arXiv1.tex` (`arXiv:2506.02383v1`, up to `\end{document}` at line 1537) inside `namespace Papers.arxiv_2506_02383`.

All theorems are proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved external pillars.

Scope and companion notes:
- Motivating open questions (`Problem \label{q1}` and `Problem \label{q2}`, lines 138–154) are motivating research problems rather than theorems and are not formalized as assertions.
- Figures `\label{fig1}` and `\label{fig2}` (`furunculo2.eps` and `furunculo3.eps`) are not present in the staged source bundle; the corresponding torus and two-sphere constructions in `TorusExample.lean` and `SphereExample.lean` are built and proved directly from the explicit mathematical formulas in Section 4.
- Six statement or proof-step discrepancies found in `arXiv:2506.02383v1` are amended in the main development and documented with explicit machine-checked counterexamples in `## Formalization Notes`.

## Key Formalized Results

| Source item (`Rescaled_topological_entropy_arXiv1.tex`) | Lean declaration(s) in `Papers.arxiv_2506_02383` |
|:--- |:--- |
| Definition `\label{dino}`, `R^*(t, \varepsilon)`, `e^*(X)`, `e^*(X, K)` (L322–438) | `rescaledBowenDist`, `rescaledBowenBall`, `rescaledSpanMincard`, `rescaledTopEntropy`, `rescaledTopEntropyOn` |
| `IsRescalingExpansive`, `IsKStarExpansive`, conjugacy, `Sing(X)` isolation, `v(t)` (L176–265) | `IsRescalingExpansive`, `IsKStarExpansive`, `IsRescaledConj`, `IsDynamicallyIsolatedSing`, `periodicOrbitCount`, `crSectionTopology`, `IsHyperbolicSingularityAt` |
| Lemma `\label{wendy}`, `\eqref{metanfeta}`, `\eqref{cope}` (L377–385, L506) | `exists_radius_norm_vecField_between`, `exists_exp_norm_flowOfVecField_bounds` |
| Lemma `\label{symmetry}` (L393–401) | `exists_radius_rescaledBowenBall_quarter_subset` |
| Lemma `\label{fria}` (L442–449) | `rescaledTopEntropyEReal_eq_iSup_compact`, `rescaledTopEntropy_eq_iSup_compact` |
| Lemma `\label{perseguido}` (L489–492) | `rescaledTopEntropyEReal_lt_top` |
| Lemma `\label{rasca}` (L586–601) | `rescaledTopEntropyEReal_eq_iSup_sep`, `rescaledTopEntropy_eq_iSup_sep` |
| Proposition `\label{naro}` / `\eqref{sambada}` (L702–713) | `rescaledTopEntropy_pos_iff` |
| Remark `\label{ba}` (L742–747) & Item (4) (L229–231, L1031–1067) | `exists_smooth_vecField_torus_rescaledTopEntropy_pos`, `rescaledTopEntropy_torusPositiveEntropyVecField_pos`, `topologicalEntropy_torusPositiveEntropyVecField_eq_zero`, `main_theorem_item4` |
| Section 3: Lemmas `\label{paja}`, `\label{singar}` (L774–919) | `exists_finite_isRescaledMetricSpanningOn`, `rescaledMetricEntropy_eq_univ`, `iSup_rescaledMetricEntropyOn_le_rescaledTopEntropyOn`, `rescaledMetricEntropy_eq_iSup_compact` |
| Section 4: Bowen–Dinaburg `\eqref{bolso}` & ergodic dichotomy (L296–320, L966–984) | `coverEntropy_time_one_eq_flowBowenSpan`, `topologicalEntropy_eq_flowBowenSpan`, `ergodic_time_one_measure_singSet_eq_zero_or_eq_dirac` |
| Main Theorem `\label{precatorinho}` (nonnegativity & Items (1)–(6), L219–240) | `main_theorem`, `main_theorem_nonneg`, `main_theorem_item1`..`main_theorem_item6` |
| Corollary 1 (L255–259) | `corollary_1`, `corollary_1_ereal` |
| Corollary 2 (L261–270) | `corollary_2`, `corollary_2_ereal`, `corollary_2_kstar`, `corollary_2_kstar_ereal` |
| Example `\label{eno}` (L1153–1274) | `example_eno`, `example_eno_seq`, `sphereBaseSection_mem_closure_pos_rescaledTopEntropy` |
| Joint non-vacuity witnesses (`RiemannianCircle1`, `RiemannianTorus2`) | `circleRot_joint_witness`, `torusPositiveEntropy_joint_witness` |

## Module Inventory

- `Papers/arxiv_2506_02383.lean`: Root export re-exporting `Main`, `ErrataCounterexamples`, and `ErrataScaleAndSphere`.
- `Papers/arxiv_2506_02383/Defs.lean`: Foundational definitions and `@[simp]`/`_def`/`_iff` API for rescaled Bowen distances, covering/packing numbers, entropies, expansivity predicates, rescaled conjugacy, dynamic isolation, closed-orbit counts, hyperbolicity, and $C^r$ weak Whitney topology.
- `Papers/arxiv_2506_02383/ChartFlowEstimates.lean`: Uniform finite-atlas chart estimates, Lemma `wendy` (`\eqref{metanfeta}`), and Gronwall norm bounds `\eqref{cope}` along flows.
- `Papers/arxiv_2506_02383/FlowDisplacementAndCovers.lean`: Exponential Gronwall flow-distance bounds, local flow-displacement estimates, uniform lower bounds on closed-orbit periods, and compact regular-locus covers.
- `Papers/arxiv_2506_02383/TopologicalEntropyProps.lean`: Proofs of Lemma `symmetry`, Lemma `fria`, Lemma `perseguido`, Lemma `rasca`, and Proposition `naro`.
- `Papers/arxiv_2506_02383/MetricEntropy.lean`: Localized and global rescaled metric entropy (Section 3: Lemmas `paja`, `babel`, `short`, `singar`) and Proof of Item (1).
- `Papers/arxiv_2506_02383/EntropyBoundsAndConjugacy.lean`: Continuous-time Bowen–Dinaburg formula (`\eqref{bolso}`), ergodic singularity dichotomy, Katok covering comparison, Items (2) and (3), and localized proof of conjugacy invariance (Item (5)).
- `Papers/arxiv_2506_02383/TorusExample.lean`: Explicit $C^\infty$ vector field on `RiemannianTorus2` with `0 = e(X) < e^*(X)`, proving Remark `ba` and Item (4).
- `Papers/arxiv_2506_02383/SphereExample.lean`: Explicit smooth perturbation family on `RiemannianSphere2` approximating `X^0` in `crSectionTopology ∞`, proving Example `eno`.
- `Papers/arxiv_2506_02383/PeriodicOrbits.lean`: Windowed periodic-orbit separation inequality `\eqref{poro}` and periodic-orbit growth bound `\eqref{precatorinho}` for rescaling expansive and $k^*$-expansive flows (Item (6) and Corollary 1).
- `Papers/arxiv_2506_02383/HyperbolicIsolation.lean`: Spectral/invertibility perturbation openness and proof that all-hyperbolic singularities are finite and dynamically isolated.
- `Papers/arxiv_2506_02383/Genericity.lean`: Whitney openness and Sard/bump-function density of hyperbolic singularities in `crSectionTopology r` (`1 ≤ r`), proving Corollary 2.
- `Papers/arxiv_2506_02383/CircleRotation.lean`: Exact distance, flow, expansivity, dynamic-isolation, and closed-orbit counting formulas on `RiemannianCircle1`.
- `Papers/arxiv_2506_02383/Main.lean`: Assembled Main Theorem (`main_theorem`, Items (1)–(6)), Corollaries 1–2, Example `eno`, and joint non-vacuity witnesses (`circleRot_joint_witness`, `torusPositiveEntropy_joint_witness`).
- `Papers/arxiv_2506_02383/ErrataCounterexamples.lean`: Machine-checked counterexamples for Formalization notes 1–3 (`## Formalization Notes`).
- `Papers/arxiv_2506_02383/ErrataScaleAndSphere.lean`: Machine-checked counterexamples for Formalization notes 4–6 (`## Formalization Notes`).
