# Topological and Metric Pressure for Singular Flows (`arXiv:2510.27216v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Meijie Zhao, Xiao Wen
- **Title**: *Topological and Metric Pressure for Singular Flows*
- **Source**: [`arXiv:2510.27216v1`](https://arxiv.org/abs/2510.27216) (2025-10-31)
- **Source License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Source & Attribution

- **Title**: *Topological and Metric Pressure for Singular Flows*
- **Author(s)**: Meijie Zhao, Xiao Wen
- **Copyright**: Copyright © 2025 Meijie Zhao, Xiao Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.27216 (`arXiv:2510.27216v1`); arXiv math.DS (2025-10-31)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, claims, and main theorems of
`arXiv:2510.27216v1` — Sections 1–5 and Appendix A, including Theorems 1.1, 1.2, 1.3,
1.4, Proposition 2.1, Proposition A.1, and Theorem A.4, together with the cited
classical prerequisites (Pugh–Shub ergodic flow times, Abramov's entropy scaling formula,
Mañé's countable partition lemma, the countable Shannon–McMillan–Breiman theorem,
Wen–Wen's uniform rescaled flowbox theorem, Thomas's covering lemma, and the
He–Yang–Gao Katok pressure formula for nonsingular flows) — are formalized and proved
in full under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero additional axioms.

Minor statement adjustments in `arXiv:2510.27216v1` (Lemma 4.1 assuming integrability of
`ρ` rather than `log ρ`, Lemma 4.6 omitting the factor `1 / τ` on the left-hand side and
standing flow-invariance, and Proposition 2.1 using `limsup_{t → ∞}` rather than
`lim_{t → ∞}` to match the paper's proof and Appendix A) are documented in
[Formalization Notes](#formalization-notes), together with formalized counterexamples for
Lemmas 4.1 and 4.6 on the flat circle `UnitAddTorus (Fin 1)`.

## Module Map

All paper declarations live in `namespace Papers.arxiv_2510_27216` and are exported by
[`Papers/arxiv_2510_27216.lean`](Papers/arxiv_2510_27216/).

| Paper Section / Results | Lean Module | Key Declarations |
|---|---|---|
| §1 & App. A definitions (reparametrizations, classical & reparametrized Bowen balls, metric pressures, bounded variation) | [`Defs.lean`](Papers/arxiv_2510_27216/Defs.lean) | `IsRep`, `classicalBowenBall`, `reparamBowenBall`, `reparamVar`, `HasBoundedVariation`, `classicalMetricSumInf`, `reparamMetricSumInf`, `upperPressureLim`, `lowerPressureLim` |
| §1 & §2 definitions ($C^1$ vector field flow, `Sing(X)`, rescaled Bowen balls $B_1^*, B_2^*, B_3^*$, rescaled metric & topological pressures) | [`RescaledDefs.lean`](Papers/arxiv_2510_27216/RescaledDefs.lean) | `vectorFieldFlow`, `singSet`, `rescaledBall1`, `rescaledBall2`, `rescaledBall3`, `rescaledMetricSumInf`, `rescaledSpanPressure`, `rescaledSepPressure`, `rescaledMetricPressure`, `rescaledTopPressure`, `rescaledVar2`, `rescaledVar3` |
| §2 Bounded Variation (Lemmas 2.2–2.3, Claim, Proposition 2.1) | [`BoundedVariation.lean`](Papers/arxiv_2510_27216/BoundedVariation.lean) | `lemma_2_2_flowbox`, `lemma_2_3_control_of_reparametrization`, `section_2_claim_reparam_interval`, `prop_2_1_uniform_bound_ball2`, `prop_2_1_uniform_bound_ball3`, `prop_2_1_bounded_variation` |
| §3 Rescaled Metric Pressure & §4 Katok Assembly (Lemmas 3.1–3.4, Theorem 1.1, full Lemma 4.4, Theorem 1.2) | [`RescaledMetricPressure.lean`](Papers/arxiv_2510_27216/RescaledMetricPressure.lean) | `lemma_3_1_ball_inclusion`, `lemma_3_2_metric_pressure_2_eq_3`, `lemma_3_3_rescaled_covering`, `lemma_3_4_metric_pressure_1_eq_2`, `theorem_1_1_rescaled_metric_pressure_eq`, `lemma_4_4_rescaled_upper_bound`, `theorem_1_2_katok_formula`, `theorem_1_2_rescaledMetricPressure_eq` |
| §4 Time Discretization & Hamming Balls (Lemma 4.3, Lemma 4.5(1)–(2)) | [`HammingAndDiscretization.lean`](Papers/arxiv_2510_27216/HammingAndDiscretization.lean) | `time_discretization_monotone_log`, `lemma_4_3_time_discretization`, `classical_time_discretization`, `normHammingDist`, `normHammingBall`, `lemma_4_5_hamming_ball_card`, `lemma_4_5_hamming_ball_growth` |
| §4 Katok Upper Bound (repaired Lemma 4.1, Lemma 4.2, Lemma 4.4 for $B_1^*$) | [`KatokUpper.lean`](Papers/arxiv_2510_27216/KatokUpper.lean) | `lemma_4_1_mane_partition`, `lemma_4_2_countable_smb`, `lemma_4_4_ball1_upper_bound` |
| §4 Katok Lower Bound (Claims 1–2, repaired Lemma 4.6, classical lower bound) | [`KatokLower.lean`](Papers/arxiv_2510_27216/KatokLower.lean) | `claim_1_bad_visit_measure`, `claim_2_hamming_ball_card_bound`, `classical_katok_lower_bound_partition`, `lemma_4_6_rescaled_lower_bound` |
| §5 Rescaled Topological Pressure & Partial Variational Principle (Lemmas 5.1–5.5, Claim, Theorem 1.3, Lemma 5.6, Theorem 1.4) | [`RescaledTopPressure.lean`](Papers/arxiv_2510_27216/RescaledTopPressure.lean) | `lemma_5_1_top_pressure_2_eq_3`, `lemma_5_2_maximal_sep1_is_span1`, `lemma_5_3_maximal_sep2_is_span2`, `lemma_5_4_top_pressure_inequalities`, `section_5_claim_sep1_at_most_one`, `lemma_5_5_Q1_le_P2`, `theorem_1_3_rescaled_top_pressure_eq`, `lemma_5_6_metric_pressure_le_top_pressure`, `theorem_1_4_partial_variational_principle` |
| Appendix A Fixed-Point-Free Bounded Variation (Lemma A.2, Proposition A.1) | [`FixedPointFreeBV.lean`](Papers/arxiv_2510_27216/FixedPointFreeBV.lean) | `lemma_A_2_thomas_time_control`, `prop_A_1_uniform_bound`, `prop_A_1_hasBoundedVariation` |
| Appendix A Fixed-Point-Free Covering & Pressure Equivalence (Thomas covering, Lemma A.3) | [`FixedPointFreeCover.lean`](Papers/arxiv_2510_27216/FixedPointFreeCover.lean) | `thomas_covering_reparamBowenBall`, `lemma_A_3_metric_pressure_eq` |
| Appendix A Katok Formula for Fixed-Point-Free Flows (He–Yang–Gao Theorem 1, Theorem A.4) | [`FixedPointFreePressure.lean`](Papers/arxiv_2510_27216/FixedPointFreePressure.lean) | `he_yang_gao_theorem_1`, `theorem_A_4_reparam_katok_formula`, `theorem_A_4_reparam_katok_tendsto` |
| Non-Vacuity Witnesses & Errata Counterexamples | [`ExamplesAndErrata.lean`](Papers/arxiv_2510_27216/ExamplesAndErrata.lean) | `isRiemannianManifold_unitAddTorus_one`, `witness_singular_flow_boundedVariation_and_thm_1_1`, `witness_ergodic_flow_katok_and_appendix_A`, `erratum_1_lemma_4_1_counterexample`, `erratum_2_lemma_4_6_counterexample` |

## Supporting Reusable Library Modules

The paper relies on several classical dynamical systems and ergodic theory results that
were formalized as general library modules in `PaperLib`:

- `PaperLib.Dynamics.Ergodic.KolmogorovSinai.CountablePartition` — countable
  measurable partitions, Shannon and dynamical entropy, and Mañé's lemma (Mañé 1981).
- `PaperLib.Dynamics.Ergodic.KolmogorovSinai.CountableEquipartition` — Chung's
  countable Shannon–McMillan–Breiman theorem (Chung 1961).
- `PaperLib.Dynamics.Ergodic.FlowErgodicTime` — zero-frontier finite partition
  approximation of Kolmogorov–Sinai entropy, Pugh–Shub's theorem on ergodic time-`τ`
  maps of ergodic continuous flows (Pugh–Shub 1971), and Abramov's time-scaling formula
  (Abramov 1959).
- `PaperLib.Dynamics.Flow.CompactManifoldFlow` — compact Riemannian manifold
  polynomial covering/packing bounds, global exponential Lipschitz/speed bounds for
  $C^1$ flows, and uniform proportional vector-field norm-ratio neighborhoods.
- `PaperLib.Dynamics.Flow.RescaledFlowbox` — Wen–Wen's uniform rescaled flowbox
  theorem (Wen–Wen 2019, Prop. 2.2).

## Formalization Notes

This section records three minor statement adjustments observed while formalizing
Meijie Zhao and Xiao Wen, *Topological and Metric Pressure for Singular Flows*,
`arXiv:2510.27216v1` (`main.tex`). None affects
the main theorems (Theorems 1.1–1.4, Proposition 2.1, Proposition A.1, Theorem A.4)
or the paper's proof strategy: in each case the paper's own proofs and downstream
applications use the formalized statements.

---

### 1. Lemma 4.1 (Section 4, `main.tex` line 802, `arXiv:2510.27216v1`)

#### Source statement
Lemma 4.1 cites Mañé (1981) and states:

> Let $\mu$ be a probability measure on $M$, and $\rho : M \to (0, 1)$ be a measurable
> function. If $\rho$ is $\mu$-integrable, then there exists a countable measurable
> partition $\xi$ of $M$ such that $H_\mu(\xi) < +\infty$ and
> $\operatorname{diam} \xi(x) \le \rho(x)$ for $\mu$-a.e. $x \in M$.

#### Discrepancy
Because $0 < \rho(x) < 1$ pointwise, every measurable function $\rho : M \to (0, 1)$ is
automatically $\mu$-integrable for any probability measure $\mu$. Mañé's lemma (1981,
Lemma 2) requires $\log \rho$ to be $\mu$-integrable (which is also the hypothesis
actually checked when Lemma 4.1 is applied in the proof of Lemma 4.4 at `main.tex`
line 948: *"Since $\log \eta \|X(x)\|$ is $\mu$-integrable, by Lemma 4.1..."*).

Without integrability of $\log \rho$, the conclusion fails on the flat unit circle
$M = \mathbb{R}/\mathbb{Z}$ with Lebesgue probability measure $\mu$: partitioning
$[0, 1)$ into dyadic intervals $I_k = [1 - 2^{-k}, 1 - 2^{-(k+1)})$ of measure
$2^{-(k+1)}$ and setting $\rho(x) = \exp(-2^{k+2})$ on $I_k$ yields a measurable
function $\rho : M \to (0, 1)$ (hence $\mu$-integrable) for which every measurable
countable partition $\xi$ satisfying $\operatorname{diam} \xi(x) \le \rho(x)$
$\mu$-a.e. has $H_\mu(\xi) = +\infty$.

#### Formalized counterexample and repair
- **Counterexample**: [`erratum_1_lemma_4_1_counterexample`](Papers/arxiv_2510_27216/ExamplesAndErrata.lean) on
  the compact boundaryless Riemannian manifold `UnitAddTorus (Fin 1)` with Haar
  probability measure `volume`.
- **Repaired statement**: [`lemma_4_1_mane_partition`](Papers/arxiv_2510_27216/KatokUpper.lean) (and the
  general manifold/metric version `MeasureTheory.mane_exists_countablePartition` in
  `PaperLib.Dynamics.Ergodic.KolmogorovSinai.CountablePartition`), assuming
  `Integrable (fun x ↦ Real.log (ρ x)) μ`.

---

### 2. Lemma 4.6 (Section 4, `main.tex` lines 1062–1066, `arXiv:2510.27216v1`)

#### Source statement
Lemma 4.6 states:

> Suppose that $\mu$ is an ergodic measure of $\phi_\tau$ for some constant $\tau > 0$.
> Let $\xi = \{C_1, C_2, \ldots, C_N\}$ ($N \ge 3$) be a finite measurable partition of
> $M$ with $\mu(\partial \xi) = 0$. Then for any $\delta \in (0, 1)$ and
> $f \in C(M, \mathbb{R})$, we have
> $$\lim_{\gamma \to 0} \liminf_{n \to \infty} \frac{1}{n} \log N_1^\mu(\delta, n\tau, \gamma, f, X) \ge \frac{1}{\tau} h_\mu(\phi_\tau, \xi) + \int f \, \mathrm{d}\mu.$$

#### Discrepancy
The left-hand side of the displayed statement at `main.tex` line 1065 omits the factor
$1/\tau$, writing $\frac{1}{n} \log N_1^\mu(\delta, n\tau, \gamma, f, X)$ instead of
$\frac{1}{n\tau} \log N_1^\mu(\delta, n\tau, \gamma, f, X)$. In the proof immediately
following (`main.tex` lines 1239–1257), the authors divide by $n\tau$ throughout and
prove the inequality with $\frac{1}{n\tau}$, which is also the form combined with
Lemma 4.3 at `main.tex` lines 1262–1265 to prove Theorem 1.2. (In addition, the
Birkhoff ergodic theorem step at `main.tex` line 1098 uses the standing assumption
from Theorem 1.2 that $\mu$ is $\phi$-invariant with $\mu(\operatorname{Sing}(X)) = 0$.)

With the literal factor $1/n$ on the left-hand side, the stated inequality fails on
the flat unit circle $M = \mathbb{R}/\mathbb{Z}$ with unit translation vector field
$X = \partial/\partial\theta$, Haar probability measure $\mu$, $\tau = \sqrt{2}$,
$\delta = 1/2$, constant potential $f \equiv -1$, and the 3-arc zero-boundary
partition $\{[0, 1/3), [1/3, 2/3), [2/3, 1)\}$: the literal left-hand side is at most
$-\sqrt{2}$, whereas the right-hand side is at least $-1 > -\sqrt{2}$.

#### Formalized counterexample and repair
- **Counterexample**: [`erratum_2_lemma_4_6_counterexample`](Papers/arxiv_2510_27216/ExamplesAndErrata.lean) on
  `UnitAddTorus (Fin 1)` with `unitTorusVectorField`, `volume`, `τ = Real.sqrt 2`,
  `δ = 1 / 2`, and `f = ContinuousMap.const _ (-1)`.
- **Repaired statement**: [`lemma_4_6_rescaled_lower_bound`](Papers/arxiv_2510_27216/KatokLower.lean) (and its
  continuous-time corollary `lemma_4_6_rescaled_lower_bound_lim`), using the intended
  normalization `1 / ((n : ℝ) * τ)` together with standing $\phi$-invariance of $\mu$
  and $\mu(\operatorname{Sing}(X)) = 0$.

---

### 3. Proposition 2.1 (Section 2, `arXiv:2510.27216v1`)

#### Source statement
Proposition 2.1 displays:
$$\lim_{\varepsilon \to 0} \lim_{t \to \infty} \frac{\gamma_{i, t}(f, \varepsilon)}{t} = 0, \quad i = 2, 3.$$

#### Formalization adjustment
In the proof of Proposition 2.1, the authors establish the uniform $(\varepsilon_0, T)$
estimate that for every $\sigma \in (0, 1)$ there exist $\varepsilon_0 > 0$ and $T > 0$
such that $\frac{1}{t} \left| \int_0^t \bigl(f(\phi_s(y)) - f(\phi_s(z))\bigr) \, \mathrm{d}s \right| < \sigma$
for all $0 < \varepsilon \le \varepsilon_0$, $t > T$, $x \in M \setminus \operatorname{Sing}(X)$,
and $y, z \in B_i^*(x, t, \varepsilon, X)$. This yields
$$\lim_{\varepsilon \to 0^+} \limsup_{t \to \infty} \frac{\gamma_{i, t}(f, \varepsilon)}{t} = 0, \quad i = 2, 3,$$
without asserting that the ordinary limit $\lim_{t \to \infty} \gamma_{i, t}(f, \varepsilon) / t$
exists at each fixed $\varepsilon > 0$. This matches both the paper's proof and Appendix A's
definition of bounded variation (`HasBoundedVariation`).

In [`BoundedVariation.lean`](Papers/arxiv_2510_27216/BoundedVariation.lean), we formalize both the uniform
$(\varepsilon_0, T)$ bounds (`prop_2_1_uniform_bound_ball2`, `prop_2_1_uniform_bound_ball3`)
and the resulting `limsup_{t → ∞}` convergence statement (`prop_2_1_bounded_variation`).
