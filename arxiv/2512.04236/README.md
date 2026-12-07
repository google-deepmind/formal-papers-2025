# McMullen's Game for Equicontinuously-Twisted Badly Approximable Points (`arXiv:2512.04236v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *McMullen's game for equicontinuously-twisted badly approximable points in continued fractions and beta expansions* by David Lambert, David Simmons, and Jiajie Zheng (`arXiv:2512.04236v1`, submitted 2025-12-03; compiled LaTeX source: `main-4.tex`, ending at `\end{document}` on line 754).

## Formalization Notes

All references below are to the compiled LaTeX preprint `main-4.tex` (`arXiv:2512.04236v1`, submitted 2025-12-03, up to `\end{document}` at line 754). Concrete Lean 4 counterexamples witnessing all seven items are proved under standard Lean axioms in `Papers/arxiv_2512_04236/Errata.lean`.

### 1. Abstract $\beta > 0$ and System I Real Base $\gamma > 1$ vs. Integer Base $\gamma \ge 2$ (`main-4.tex:135, 159, 187, 219, 287, 291, 447, 485`)

- **Compiled source**:
  1. The abstract (`main-4.tex:135`) states "In a $\beta$-transformation system for an integer $\beta > 0$", which includes $\beta = 1$.
  2. Section 0 (`main-4.tex:159, 219`) and Section 1 (`main-4.tex:287, 291`) write System I with real $\gamma > 1$ (and Theorem 1 at `main-4.tex:187` does not repeat an integer hypothesis), whereas the preceding normality paragraph (`main-4.tex:178–183`), Theorem 2 (`main-4.tex:195`), and Theorem 3 (`main-4.tex:205`) explicitly take integer $\gamma > 1$, and Section 2.2 uses top-cylinder length $1/\gamma$ (`main-4.tex:447`) and $1/\gamma^m$ order-$n$ vertex separation (`main-4.tex:485`), matching integer $\gamma \ge 2$.
- **Counterexamples and resolution**:
  1. For $\gamma = 1$, $T(x) = x \bmod 1$ fixes $[0, 1)$ pointwise and sends $1 \mapsto 0$. Under the equicontinuous identity twist $f_n = \mathrm{id}$, $\mathfrak{BA}((\mathrm{id})_n) = \{1\}$, which is neither winning in Schmidt's game nor $\beta$-absolute winning in McMullen's game (`erratum_systemI_gamma_one_not_winning` in `Errata.lean`).
  2. For non-integer $\gamma = 3/2 > 1$, $1$ is not an order-$1$ vertex ($T(1) = 1/2$), the top cylinder $[2/3, 1]$ has diameter $1/3 \ne (3/2)^{-1}$, and the order-$1$ vertex $2/3$ and order-$2$ vertex $4/9$ satisfy $|2/3 - 4/9| = 2/9 < (3/2)^{-2}$ (`erratum_systemI_nonint_three_halves`). Moreover, at $\gamma = 89/55$ and $\beta = 1/4$, two Type-II levels occur with no intervening Type-III level and $|v_1 - v_2| < \gamma^{-3}$ (`erratum_systemI_nonint_lemmanoconsec2`), giving a counterexample to Lemma 2's separation bound when $\gamma \notin \mathbb{Z}$.
  3. System I results in `Papers/arxiv_2512_04236` (`sysIStrategy`, `mainthm_systemI`, `cor1_systemI`, `cor2_systemI`, `classicthm1..3`) are formalized for all integer bases `γ : ℕ` with `2 ≤ γ`.

### 2. System I Inclusion $\mathfrak{A}(0)^c \subset \mathfrak{BA}$ (`main-4.tex:183`)

- **Compiled source**: `main-4.tex:183` asserts $\mathfrak{A}(0)^c \subset \mathfrak{BA}$ immediately after defining normality to integer base $\gamma$ (`main-4.tex:178–182`), without restricting $\mathfrak{A}(0)$ to System II.
- **Counterexample and resolution**: Under System I with base $\gamma = 2$, the rational point $x_0 = 1/3$ has purely periodic orbit $1/3 \leftrightarrow 2/3$ bounded away from $0$, so $x_0 \in (\mathfrak{A}(0))^c$, whereas $x_0 \notin \mathfrak{BA}$ (`erratum_sysI_non_shrinking_target_not_subset_badlyApprox` in `Errata.lean`). In `MainTheorem.lean`, `not_isNormalToBase_of_mem_compl_shrinkingTargetSet` proves directly that for every integer base $\gamma \ge 2$, every point in $(\mathfrak{A}_{T_\gamma}(0))^c$ fails to be normal to base $\gamma$ (`¬ IsNormalToBase γ x`), yielding `isAbsWinning_not_isNormalToBase`, `dimH_not_isNormalToBase_eq_one`, and `not_normal_to_any_base_alphaWinning_and_dimH`.

### 3. Proposition 4 on General Complete Metric Spaces (`main-4.tex:229, 280–282`)

- **Compiled source**: Section 1 (`main-4.tex:229`) introduces $(X, \mathrm{dist})$ as an arbitrary complete metric space and Proposition 4 (`main-4.tex:280–282`) states without extra hypotheses on $X$ that every $\beta$-absolute winning set ($\forall \beta \in (0, 1/3)$) is $\alpha$-winning in Schmidt's game ($\forall \alpha \in (0, 1/2)$).
- **Counterexample and resolution**: On the discrete two-point complete subspace $\{0, 1\} \subseteq \mathbb{R}$, Alice can legally shrink inside `{0, 1}` so Bob cannot avoid choosing one point and Alice can delete the other, making $\emptyset$ vacuously $\beta$-absolute winning for all $\beta \in (0, 1/3)$, whereas $\emptyset$ cannot be $\alpha$-winning in Schmidt's game for any $\alpha \in (0, 1/2)$ (`erratum_prop4_discrete_complete_metric_counterexample` in `Errata.lean` via `McMullenGame.isAbsWinning_empty_twoPointSet`). Thus Proposition 4 is formalized across the Euclidean and interval classes `[0, 1]` (`secgameprop4`), `[a, b]` (`secgameprop4_Icc`), `ℝ` (`secgameprop4_real`), and `ℝ^d` (`secgameprop4_euclidean`) via `PaperLib.MeasureTheory.Geometric.McMullenGame`.

### 4. System I Thresholds, Eq. (2) (`rhosys1`), Eq. (5) (`Iradiusproj`), and Statement 2 (`main-4.tex:350–351, 380–383, 410–413, 441–456, 465–466`)

- **Compiled source**:
  1. Statement 1 (`main-4.tex:350–351`) places the Type II / Type III split at $\rho / \gamma$, whereas Case III (`main-4.tex:441, 451`) halts at $\diam(B_k^{(n)}) < \rho / \gamma$ and bounds $\radius(T^{n-1} B_{L-1}^{(n)}) \ge \beta / (2\gamma)$, using $(\beta / 2) / \gamma$ for $\diam(T^{n-1} B_1^{(n)})$.
  2. Statement 2 (`main-4.tex:380–383`) assigns $\rho_1^{(n)} \ge \rho$ when a Type-II level occurs after $J^{(n)}$ and $\ge \beta \rho$ otherwise—the reverse of the proof at `main-4.tex:466, 476, 489` (immediately after a Type-III exit $\rho_1^{(J+1)} \ge \rho$; an intervening Type-II level shrinks by $\beta$, giving $\ge \beta \rho$).
  3. Eq. (2) (`rhosys1`, `main-4.tex:410–413`) and Eq. (5) (`Iradiusproj`, `main-4.tex:465–466`) solve $(-\log \rho_\# - \log \beta) / \log \gamma = -4$, giving $\rho_\# = \gamma^4 / \beta > 48 > 1$, $\lambda = -3 < 0$, and the false identity $\gamma \cdot \beta^{\lceil -4 \rceil + 4} (\rho / \gamma) = \rho$ in Eq. (5) (`Iradiusproj`, `main-4.tex:465–466`).
  4. In Case III (`main-4.tex:443, 449–456`), $L^{(1)}$ is a typo for $L^{(n)}$, and the derivative bound applies in the domain ball $B_{H+2}^{(n)}$ before scaling by $\gamma^j$, introducing $\gamma^{-(\lambda - 1)}$ in Eq. (4) (`Iresult!`).
- **Counterexamples and resolution**: `erratum_sysI_rhosys1_no_pos_solution`, `erratum_sysI_radiusproj_strict_lt`, and `erratum_sysI_ih2_inverted_counterexample` (with $\gamma = 2$, $\beta = 1/4$, $\rho = 2^{-17}$, Type-II ball $P = [1/2 \pm 2^{-18}]$, and legal Bob move $Q$ giving $\diam(T(Q)) < \rho$) witness all three discrepancies in `Errata.lean`. In `SystemI.lean` and `SystemIProof.lean`, `IsSysITypeII`/`IsSysITypeIII` use the scale-free threshold $(\beta / 2) / \gamma$, `exists_sysIConstants` selects $(\rho, k)$ ($\lambda = 2^k$) using $\gamma^{2^k} \gg (1/\beta)^k$, and `sysI_statement_ih2` states the valid branch bounds (`≥ ρ` when no Type-II level intervened, and `≥ β * ρ` in general).

### 5. Proposition 5 at Relabeled Type-I Levels (`main-4.tex:403–405, 427`)

- **Compiled source**: Proposition 5 (`main-4.tex:403–405`) asserts $\forall n > 1,\ \forall x \in B_1^{(n+1)},\ \dist(T^n x, f_n(c^{(n)})) \ge \delta$. However, at any Type-I level $n$, Case I (`main-4.tex:427`) sets $B_1^{(n+1)} := B_1^{(n)}$ without removing any point, so if $f_n(c^{(n)}) \in T^n(B_1^{(n)})$, some $x \in B_1^{(n+1)}$ has $\dist(T^n x, f_n(c^{(n)})) = 0$.
- **Counterexample and resolution**: `erratum_resultprop_typeI_relabeled` exhibits for every level $m \ge 0$ ($n = m + 1$) an explicit Type-I interior ball $P = [2^{-(m+4)}, 3 \cdot 2^{-(m+4)}]$ for `systemIMap 2` whose center maps onto the constant twist $1/4$ at time $m + 1$. Separation at level $m$ holds once the next Type-III block $k \in [m, m + \lambda)$ exits (`B_start (k + 1)`), implying $\dist(T^m x, f_m(c^{(m)})) \ge \delta$ for all $m \in \mathbb{N}$ at every limit point $x \in \bigcap_t B_t$ (`sysI_resultprop`, `sysII_resultprop`).

### 6. Lemma 3 and Lemma 4 Domain Outside Order-$n$ Vertices (`main-4.tex:515–520, 536–541`)

- **Compiled source**: Lemma 3 (`main-4.tex:515–520`) states $|D_x T^n| \ge R \psi^n$ "for all positive $n \in \mathbb{N}$ and for all $x \in (0, 1)$", and Lemma 4 (`main-4.tex:536–541`) states bounded distortion "for all $x, y$ in an $n$th order cylinder" (which includes boundary order-$n$ vertices). Under the Gauss map $T$, $T^n$ has jump discontinuities at every order-$n$ vertex $x \in \bigcup_{k=1}^n T^{-k}(0)$ in $(0, 1)$, so $D_x T^n$ does not exist there.
- **Counterexample and resolution**: `erratum_expandii_vertex_not_differentiable` proves $T(1/2) = 0$ yet $T$ is neither continuous nor differentiable at $1/2 \in (0, 1)$ (jumping to $1$ from the right). `sysII_expandii` and `sysII_bdii` prove differentiability (`HasDerivAt`), expansion, and bounded distortion at every $x \in (0, 1)$ free of order-$n$ vertices (equivalently on every open $n$-th order cylinder `openCylinder a n`), covering every vertex-free ball in Section 2.3.

### 7. System II Eq. (7) (`r1nest`), Eq. (13) (`5.3.eqcompareNK`), Statement 2, and Lemma 2 (`main-4.tex:380–383, 547–722`)

- **Compiled source**:
  1. Eq. (7) (`r1nest`, `main-4.tex:577–583`) infers $\rho_1^{(n)} < 1 / N^{(n)}$ from $\rho_1^{(n)} < 1 / (N^{(n)} - 1)$ when $N^{(n)} \ne 1$, which fails at $N^{(n)} = 2$ (where $1 / (N^{(n)} - 1) = 1$).
  2. Eq. (13) (`5.3.eqcompareNK`, `main-4.tex:610–617`) flips $\beta / 4$ in $1 / K^{(n)} > (\beta / 4) \rho_1^{(n)}$ to write $\rho_1^{(n)} < (\beta / 4) / K^{(n)}$ and deduces $1 / N^{(n)} < (1 + \beta / 2) / K^{(n)}$ (whereas the true upper bound is $1/N < (1 + 4/\beta)/K$, and even $1/N < 2/K$ fails).
  3. Statement 2 (`main-4.tex:380–383`) inverts the Type-II/III branch condition, Eq. (6) (`IIrholambda`, `main-4.tex:550–557`) drops $1/2$ and mixes $R$ with $1/R$ at `main-4.tex:669`, Subcase 1/2 (`main-4.tex:586–679`) omits direct threshold branches on $B_2^{(n)}$, and `main-4.tex:722` omits the `1 / 4` bounded-distortion factor in $\diam(T^n B_2^{(n)}) \ge \beta \diam(T^n B_1^{(n)})$.
  4. Lemma 2 (`main-4.tex:699–722`) omits the case $m \ge n + 1$ and the $T$-image step on $(1/N_1, 1/(N_1 - 1))$.
- **Counterexamples and resolution**: `erratum_sysII_r1nest_counterexample` exhibits $[1/4, 9/10]$ with $N = 2$ and $\diam = 13/20 > 1/2$; `erratum_sysII_compareNK_counterexample` exhibits $[3/20, 3/5]$ ($\beta = 1/10$, $K = 5$, $N = 2$) refuting both inequalities in Eq. (13) (`5.3.eqcompareNK`) and $1/2 < 2/5$; and `erratum_sysII_ih2_inverted_counterexample` exhibits both the inverted `ih.2` branch ($\beta = 1/5$, $\rho_0 = 1/(4 \cdot 10^{12})$, $P = [1/2 \pm \rho_0/2]$) and $P_2 = [51/100, 99/100]$, $Q_2 = [9/10, 99/100]$ ($\beta_2 = 3/16$) where $\diam(T(Q_2)) < \beta_2 \diam(T(P_2))$. In `SystemII.lean` and `SystemIIProof.lean`, replacing Eq. (7) (`r1nest`) by $\rho_1^{(n)} < 2 / N^{(n)}$ ($N^{(n)} \ge 2$), using left-endpoint preimage trimming with `sysIIThreshold β N = (β^3 / 256) / N^2`, proving `diam_succ_ge_beta_mul_of_typeII` cleanly (preserving $\ge \beta \rho$ in `sysII_statement_ih2` and `sysII_indlemma`), and proving `sysII_lemmanoconsec2` via $1/w_0 - 1/w_1 = (b_0 - a_0) / (N_1^2 a_0 b_0) > 1/\beta > 3$ yields a complete, unconditional proof under standard Lean axioms.

## Source & Attribution

- **Title**: *McMullen's game for equicontinuously-twisted badly approximable points in continued fractions and beta expansions*
- **Author(s)**: David Lambert, David Simmons, Jiajie Zheng
- **Copyright**: Copyright © 2025 David Lambert, David Simmons, Jiajie Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.04236 (`arXiv:2512.04236v1`); arXiv math.DS (2025), submitted 2025-12-03
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Domain Scope & Mathematical Summary

Every theorem and lemma in `Papers/arxiv_2512_04236` is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero `sorry`s.

- **Scope Disclosures**:
  - **System I base (`2 ≤ γ`, integer)**: System I (`systemIMap (γ : ℝ)`, `mainthm_systemI`, `cor1_systemI`, `cor2_systemI`, `classicthm1`, `classicthm2`, `classicthm3`) is formalized for all **integer bases** $\gamma \ge 2$ matching Section 2.2's integer-vertex lattice and Theorems 2–3, rather than arbitrary real $\gamma > 1$ (Section 0 writes $\gamma > 1$ in real notation; counterexamples for $\gamma = 1$ and non-integer $\gamma > 1$ are proved in `Errata.lean`).
  - **McMullen-to-Schmidt transfer (`secgameprop4`, `secgameprop4_Icc`, `secgameprop4_real`, `secgameprop4_euclidean`)**: Proposition 4 is formalized across `[0, 1]` (`UnitInterval`), `[a, b]`, `ℝ`, and `ℝ^d` (`PaperLib.MeasureTheory.Geometric.McMullenGame`), rather than on arbitrary complete metric spaces, because absolute winning does not imply Schmidt winning on discrete complete spaces (`{0, 1} ⊆ ℝ`, `Errata.lean`).
- **Main Theorem (`mainthm`, `mainthm_systemI`, `mainthm_systemII`)**: For every equicontinuous family $f : \mathbb{N} \to [0, 1] \to [0, 1]$, the twisted badly approximable set
  $$\mathfrak{BA}\bigl((f_n)_n\bigr) = \bigl\{x \in [0, 1] : 0 < \liminf_{n \to \infty} \mathrm{dist}(T^n x, f_n(x))\bigr\}$$
  is $\beta$-absolute winning in McMullen's game for all $\beta \in (0, 1/3)$ under both System I ($T_\gamma(x) = \gamma x \bmod 1$ for any integer base $\gamma \ge 2$) and System II (the Gauss map $T(0) = 0$, $T(x) = 1/x \bmod 1$ for $x > 0$).
- **Schmidt Game and Local Hausdorff Dimension (`cor1`, `cor2`)**: In both systems, $\mathfrak{BA}((f_n)_n)$ is $\alpha$-winning in Schmidt's game for all $\alpha \in (0, 1/2)$ and has local Hausdorff dimension $1$ on every nonempty open subset of $[0, 1]$.
- **Classical Consequences (`classicthm1`, `classicthm2`, `classicthm3`, `IsNormalToBase`, `not_normal_to_any_base_alphaWinning_and_dimH`)**: Deduces $\beta$-absolute winning, $\alpha$-winning, and Hausdorff dimension $1$ for the non-shrinking-target sets $(\mathfrak{A}(y))^c$, the non-recurrent sets $\mathfrak{R}^c$, the badly approximable numbers $\mathfrak{BA}$ (bridged to `TauCeti.BadlyApproximable` via `badlyApproxUnitInterval_eq_compl_shrinkingTargetSet_zero`), the non-normal sets to any fixed integer base $\gamma \ge 2$ (`IsGammaAdicRational`, `IsNormalToBase`, `not_isNormalToBase_of_mem_compl_shrinkingTargetSet`, `isAbsWinning_not_isNormalToBase`, `dimH_not_isNormalToBase_eq_one`), and the set of numbers normal to no integer base $\gamma \ge 2$ (`not_normal_to_any_base_alphaWinning_and_dimH`, `not_normal_iInter_alphaWinning_and_dimH`).
- **Statement Discrepancies**: Seven statement/intermediate-step discrepancies in `arXiv:2512.04236v1`—namely (1) the abstract's $\beta > 0$ and Section 0's real $\gamma > 1$ vs. integer $\gamma \ge 2$, (2) the false inclusion $\mathfrak{A}(0)^c \subset \mathfrak{BA}$ for System I, (3) Proposition 4 on general complete metric spaces, (4) System I constants / Eq. (2) (`rhosys1`) / Eq. (5) (`Iradiusproj`) / inverted Statement 2, (5) Proposition 5 at relabeled Type-I levels, (6) differentiability of $T^n$ in Lemma 3 and Lemma 4 at order-$n$ vertices, and (7) System II's Eq. (7) (`r1nest`), Eq. (13) (`5.3.eqcompareNK`), inverted Statement 2, and Lemma 2 distortion bounds—are documented in `## Formalization Notes` and witnessed by concrete Lean counterexamples in `Papers/arxiv_2512_04236/Errata.lean`.

## Module Architecture (`Papers.arxiv_2512_04236`)

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2512_04236/Defs.lean` | `UnitInterval`, `systemIMap` (`Dynamics.betaMap`), `systemIIMap` (`GenContFract.gaussMap`), `recurrentSet`, `shrinkingTargetSet`, `twistedBadlyApprox`, `badlyApproxUnitInterval`, Section 1 game propositions `secgameprop1..4` (`secgameprop4_{Icc,real,euclidean}`), and Section 2.1 vertices. |
| `Papers/arxiv_2512_04236/GameCommon.lean` | Interior closed-ball API (`IsInteriorBall`), stateful Moore-machine strategy driver (`machineStrategy`), endpoint trimming, monotone interval clamping, and thickened median halving (`activeTargets`, `finsetMedian`). |
| `Papers/arxiv_2512_04236/SystemI.lean` | Section 2.2 affine branches on vertex-free balls, vertex separation, `SysIConstants` existence (`exists_sysIConstants`), Type I/II/III trichotomy (`sysI_trichotomy`), and `sysIStrategy`. |
| `Papers/arxiv_2512_04236/SystemIProof.lean` | System I infinite-play block induction (`sysI_block_step`), level balls (`sysILevelBall`), `sysI_lemmanoconsec2`, `sysI_indlemma`, and `sysI_resultprop`. |
| `Papers/arxiv_2512_04236/SystemII.lean` | Section 2.3 continued-fraction cylinder calculus, golden-ratio expansion (`sysII_expandii`), bounded distortion (`sysII_bdii`), trichotomy (`sysII_trichotomy`), `SysIIConstants`, and `sysIIStrategy`. |
| `Papers/arxiv_2512_04236/SystemIIProof.lean` | System II infinite-play block induction (`sysII_block_step`), `sysII_lemmanoconsec2`, `sysII_indlemma`, and `sysII_resultprop` via explicit Möbius algebra. |
| `Papers/arxiv_2512_04236/MainTheorem.lean` | Section 2.4 uniform equicontinuity proof (`mem_twistedBadlyApprox_of_equicontinuous_tendsto`), `mainthm`, `cor1`, `cor2`, `classicthm1..3`, `IsNormalToBase`, `not_normal_to_any_base_alphaWinning_and_dimH`, and concrete non-vacuity witnesses. |
| `Papers/arxiv_2512_04236/Errata.lean` | Concrete counterexamples on `UnitInterval`, `ℝ`, and `{0, 1} ⊆ ℝ` for all seven documented preprint discrepancies. |

## Shared Upstream Foundations

- `PaperLib.MeasureTheory.Geometric.MetricSchmidtGame`: closed balls, Schmidt's $(\alpha, \beta)$- and $\alpha$-winning games, density, and countable intersections.
- `PaperLib.MeasureTheory.Geometric.MetricSchmidtDim`: Hausdorff dimension of Schmidt winning sets on Ahlfors $s$-regular spaces.
- `PaperLib.MeasureTheory.Geometric.McMullenGame`: McMullen's $\beta$-absolute game, McMullen-to-Schmidt transfer on `[0, 1]`, Ahlfors $1$-regularity of `unitIntervalMeasure`, and local/global Hausdorff dimension $1$.
- `PaperLib.Dynamics.IntervalMap.BetaTransformation`: canonical $\beta$-transformation map `Dynamics.betaMap`.
- `PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap` and `PaperLib.Algebra.ContinuedFractions.Cylinders`: `GenContFract.gaussMap`, continued-fraction digits, `cylinderParamEval`, Cassini's law, and fundamental cylinders.
- `TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable` and `PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable`: `TauCeti.BadlyApproximable` and equivalence with bounded partial quotients.
- `Mathlib.Topology.UniformSpace.HeineCantor` and `Mathlib.Topology.MetricSpace.Equicontinuity`: Heine–Cantor theorem lifting `Equicontinuous` to `UniformEquicontinuous` on compact spaces.
