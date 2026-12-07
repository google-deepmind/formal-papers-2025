# Lipschitz distance between clouds (`arXiv:2510.22696`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan N. Mikhailov, *Lipschitz distance between clouds* (`arXiv:2510.22696v1`), proving that the extended Lipschitz distance between the Gromov–Hausdorff cloud of the real line $[\mathbb{R}]$ and the bounded cloud $[\Delta_1]$ is strictly positive under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: Lipschitz distance between clouds
- **Author**: Ivan N. Mikhailov
- **Identifier**: `arXiv:2510.22696v1` (<https://arxiv.org/abs/2510.22696>, submitted 2025-10-26)
- **Copyright**: Copyright © 2025 Ivan N. Mikhailov
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical license at <https://creativecommons.org/licenses/by/4.0/> and full legal text at <https://creativecommons.org/licenses/by/4.0/legalcode>; the original work is provided without warranties (see CC BY 4.0 §5).
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization and documentation adapted from `arXiv:2510.22696v1`. Statements, proofs, and notes on two localized proof-step corrections in Section 3 have been translated and verified in Lean 4. No endorsement by the original author is implied.

## Module Map

- [`Papers/arxiv_2510_22696.lean`](Papers/arxiv_2510_22696/): Root umbrella re-exporting all formalization modules for `arXiv:2510.22696`.
- [`Papers/arxiv_2510_22696/Preliminaries.lean`](Papers/arxiv_2510_22696/Preliminaries.lean): Section 2.1–2.3 preliminaries:
  - `Papers.arxiv_2510_22696.gromovHausdorff_correspondence_formula` (Proposition 1): correspondence distortion formula $2 d_{\mathrm{GH}}(X, Y) = \inf_{R \in \mathcal{R}(X, Y)} \mathrm{dis}(R)$.
  - `Papers.arxiv_2510_22696.IsBiLipschitzHomeomorph`, `Papers.arxiv_2510_22696.isBiLipschitzHomeomorph_iff`, `Papers.arxiv_2510_22696.bilipLogDist_lt_top_iff_exists_biLipschitzHomeomorph`, and `Papers.arxiv_2510_22696.lipschitzEDist_eq_iInf_biLipschitzHomeomorph` (Definitions 7 and 8): bi-Lipschitz homeomorphisms and exact infimum formula $d_L(X, Y) = \inf_f \ln(\max\{\mathrm{dil}(f), \mathrm{dil}(f^{-1})\})$ for nontrivial metric spaces.
  - `Papers.arxiv_2510_22696.gromovHausdorff_pseudometric_laws`, `Papers.arxiv_2510_22696.gromovHausdorff_nonisometric_zero_and_top`, `Papers.arxiv_2510_22696.gromovHausdorff_generalised_pseudometric`, and `Papers.arxiv_2510_22696.cloud_equivalence_relation` (Theorem 1 and Definition 9): generalized pseudometric laws, non-isometric zero-distance and infinite-distance witnesses, and equivalence relation defining clouds.
  - `Papers.arxiv_2510_22696.boundedCloud_diameter_bounds`, `Papers.arxiv_2510_22696.boundedCloud_homothety_contractible`, `Papers.arxiv_2510_22696.boundedCloud_homothety_geodesic`, and `Papers.arxiv_2510_22696.boundedCloud_homothety_geodesic_ray` (Theorem 2): diameter bounds, homothety contractibility, and full geodesic rays $\lambda \mapsto \lambda A$ ($\lambda \in [0, +\infty)$) in $[\Delta_1]$.
  - `Papers.arxiv_2510_22696.not_small_ghCloud`, `Papers.arxiv_2510_22696.nontrivial_ghCloud`, `Papers.arxiv_2510_22696.cardinal_ghCloud_eq_univ`, and `Papers.arxiv_2510_22696.cloud_bijection` (Theorem 3 and Corollary 1): universe-stratified proper-class cardinality `Cardinal.univ.{u, u + 1}` of every Gromov–Hausdorff cloud `Metric.GHCloud.{u} X₀`, nontriviality, and existence of bijections between clouds in the same universe.
- [`Papers/arxiv_2510_22696/GeodesicPair.lean`](Papers/arxiv_2510_22696/GeodesicPair.lean): End-of-Section-2 construction (Theorem 4):
  - `Papers.arxiv_2510_22696.correspondenceEGHDist_intIntervalUnion_realL1Scaled`: general cross-distance formula $d_{\mathrm{GH}}(\mathbb{Z}_t, \mathbb{R} \times_{\ell^1} (d X)) = (\frac{1}{2} - t) + \frac{d}{2}$ for any nonempty bounded metric space $X$ with $\mathrm{diam}(X) = 1$, $t \in [0, \frac{1}{2}]$, and $d \in [0, 1]$.
  - `Papers.arxiv_2510_22696.correspondenceEGHDist_intIntervalUnion_realL1Scaled_zero`: specialization $d_{\mathrm{GH}}(\mathbb{Z}, \mathbb{R} \times_{\ell^1} [0, 1]) = 1$.
  - `Papers.arxiv_2510_22696.geodesicThroughRealCurve`, `Papers.arxiv_2510_22696.geodesic_through_real`, and `Papers.arxiv_2510_22696.geodesic_through_real_Icc_witness` (Theorem 4): glued and reparametrized shortest curve (`TauCeti.IsGeodesicSegment`) in `Metric.GHCloud.{u} (ULift.{u} ℝ)` for arbitrary bounded diameter-$1$ space $X$ and $0 < \delta < \frac{1}{2}$ with $[\mathbb{R}]$ as an interior point (at parameter $\frac{2}{3} \in (0, 1)$), plus non-vacuity witness on $[0, 1]$.
  - `Papers.arxiv_2510_22696.exists_symmetric_realCloud_geodesic_pair`: existence of $X = [\mathbb{Z}]$ and $Y = [\mathbb{R} \times_{\ell^1} [0, 1]]$ in `Metric.GHCloud.{u} (ULift.{u} ℝ)` at distance $r = 1 / 2$ from $[\mathbb{R}]$ with $d_{\mathrm{GH}}(X, Y) = 2r = 1$.
- [`Papers/arxiv_2510_22696/MainTheorem.lean`](Papers/arxiv_2510_22696/MainTheorem.lean): Section 3 main results:
  - `Papers.arxiv_2510_22696.IsEpsBijection`, `Papers.arxiv_2510_22696.isEpsBijection_iff`, `Papers.arxiv_2510_22696.lipschitzEDist_eq_zero_iff_eps_equiv`, and `Papers.arxiv_2510_22696.lipschitzEDist_ghCloud_eq_zero_iff` (Lemma 1): $(1 \pm \varepsilon)$-distortion characterization of zero extended Lipschitz distance.
  - `Papers.arxiv_2510_22696.case1_eps_lower_bound`, `Papers.arxiv_2510_22696.case2_eps_lower_bound`, `Papers.arxiv_2510_22696.exists_epsBijection_eps_lower_bound`, `Papers.arxiv_2510_22696.log_four_sub_two_sqrt_two_le_lipschitzEDist`, `Papers.arxiv_2510_22696.log_four_sub_two_sqrt_two_le_lipschitzEDist_symm`, and `Papers.arxiv_2510_22696.lipschitzEDist_realCloud_boundedCloud_pos` (Theorem 5): repaired two-case distortion bounds ($\varepsilon \ge 3 - 2\sqrt{2}$ and $\varepsilon \ge 1/3$), lower bound $\ln(4 - 2\sqrt{2})$, and strict positivity $d_L([\mathbb{R}], [\Delta_1]) > 0$.
  - `Papers.arxiv_2510_22696.half_log_two_le_lipschitzEDist`, `Papers.arxiv_2510_22696.half_log_two_le_lipschitzEDist_symm`, `Papers.arxiv_2510_22696.log_four_thirds_le_lipschitzEDist`, and `Papers.arxiv_2510_22696.log_four_thirds_le_lipschitzEDist_symm` (Corollary 2): sharp scaled geodesic-pair lower bound $d_L([\Delta_1], [\mathbb{R}]) = d_L([\mathbb{R}], [\Delta_1]) \ge \frac{1}{2}\ln 2$, implying the paper's exact Corollary 2 statement $d_L([\Delta_1], [\mathbb{R}]) \ge \ln\frac{4}{3}$.
  - `Papers.arxiv_2510_22696.errata_boundedCloud_half_max_counterexample` and `Papers.arxiv_2510_22696.errata_min_exp_bound_counterexample`: explicit counterexamples for the proof-step corrections documented in [Formalization Notes](#formalization-notes).
- Reusable foundation module [`PaperLib/Topology/MetricSpace/LipschitzDistance.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/MetricSpace/LipschitzDistance.lean): extended Lipschitz distance `Metric.lipschitzEDist`, real Lipschitz distance `Metric.lipschitzDist`, and logarithmic bi-Lipschitz distortion `Metric.bilipLogDist`.

## Scope & Verification

Every compiled definition, proposition, lemma, theorem, and corollary of `arXiv:2510.22696v1` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `sorry` or custom axioms. See [Formalization Notes](#formalization-notes) for two localized proof-step corrections in Section 3 (whose conclusions, including Corollary 2 $d_L([\Delta_1], [\mathbb{R}]) \ge \ln\frac{4}{3}$, hold unconditionally).

## Formalization Notes

### 1. Spurious Factor of $\frac{1}{2}$ in Bounded-Cloud Diameter Bound (Section 3, lines 310 & 316, and Corollary 2)

- **Source location**: `Lipschitz_ArXiv.tex` (`arXiv:2510.22696v1`), Section 3, proof of Theorem 5 (Case 1, line 310; Case 2, line 316) and Corollary 2 (lines 323–327).
- **Compiled claim**: In both Case 1 and Case 2, the paper cites Theorem 2 (line 234: $d_{\mathrm{GH}}(X, Y) \le \max\{d_{\mathrm{GH}}(X, \Delta_1), d_{\mathrm{GH}}(Y, \Delta_1)\}$) with an extra factor of $\frac{1}{2}$:
  $$d_{\mathrm{GH}}(X_1, X_2) \le \frac{1}{2}\max\bigl\{d_{\mathrm{GH}}(X_1, \Delta_1), d_{\mathrm{GH}}(X_2, \Delta_1)\bigr\}.$$
  Using this extra factor of $\frac{1}{2}$, the paper derives $\varepsilon \ge \frac{1}{3}$ in Case 1, $\varepsilon \ge \frac{3}{5}$ in Case 2, and $d_L([\Delta_1], [\mathbb{R}]) \ge \ln\frac{4}{3}$ in Corollary 2.
- **Counterexample**: Let $X_1 = [0, 2] \subset \mathbb{R}$ and $X_2 = \Delta_1$ (a one-point metric space). Then $d_{\mathrm{GH}}(X_1, \Delta_1) = \frac{1}{2}\operatorname{diam}([0, 2]) = 1$ and $d_{\mathrm{GH}}(X_2, \Delta_1) = 0$, so
  $$d_{\mathrm{GH}}(X_1, X_2) = 1 > \frac{1}{2} = \frac{1}{2}\max\bigl\{d_{\mathrm{GH}}(X_1, \Delta_1), d_{\mathrm{GH}}(X_2, \Delta_1)\bigr\}.$$
  This counterexample is formalized in `Papers.arxiv_2510_22696.errata_boundedCloud_half_max_counterexample` in [`MainTheorem.lean`](Papers/arxiv_2510_22696/MainTheorem.lean).
- **Impact and sharp repair**:
  1. Using the true bound $d_{\mathrm{GH}}(X_1, X_2) \le \max\{d_{\mathrm{GH}}(X_1, \Delta_1), d_{\mathrm{GH}}(X_2, \Delta_1)\}$ from Theorem 2:
     - **Case 1** (`Papers.arxiv_2510_22696.case1_eps_lower_bound`): $(1 - \varepsilon)^2 \rho \le \frac{(1 + \varepsilon)^2}{2}\rho$ yields $\varepsilon^2 - 6\varepsilon + 1 \le 0$, hence $\varepsilon \ge 3 - 2\sqrt{2} > 0$ (in place of $\frac{1}{3}$).
     - **Case 2** (`Papers.arxiv_2510_22696.case2_eps_lower_bound`): $2(1 - \varepsilon)r \le (1 + \varepsilon)r$ yields $\varepsilon \ge \frac{1}{3} > 0$ (in place of $\frac{3}{5}$).
  2. **Theorem 5 remains true**: since $\min\{3 - 2\sqrt{2}, \frac{1}{3}\} = 3 - 2\sqrt{2} > 0$, `Papers.arxiv_2510_22696.lipschitzEDist_realCloud_boundedCloud_pos` holds unconditionally.
  3. **Corollary 2 lower bound**: from the repaired two-case $(1 \pm \varepsilon)$ distortion estimate alone, $\max\{e^\delta - 1, 1 - e^{-\delta}\} \ge \varepsilon \ge 3 - 2\sqrt{2}$ yields $\delta \ge \ln(4 - 2\sqrt{2}) > 0$ (`Papers.arxiv_2510_22696.log_four_sub_two_sqrt_two_le_lipschitzEDist`). Nevertheless, the paper's stated Corollary 2 $d_L([\Delta_1], [\mathbb{R}]) \ge \ln\frac{4}{3}$ **itself holds unconditionally**: applying the true bounded-cloud inequality to the scaled geodesic pair $(R \cdot [\mathbb{Z}], R \cdot [\mathbb{R} \times_{\ell^1} [0, 1]])$ and letting $R \to \infty$ gives the sharper bound $d_L([\Delta_1], [\mathbb{R}]) \ge \frac{1}{2}\ln 2$ (`Papers.arxiv_2510_22696.half_log_two_le_lipschitzEDist`), which implies $d_L([\Delta_1], [\mathbb{R}]) \ge \ln\frac{4}{3}$ (`Papers.arxiv_2510_22696.log_four_thirds_le_lipschitzEDist`) since $\frac{16}{9} < 2$.

### 2. `min` vs. `max` Slip in Converting Bi-Lipschitz Distortion to $\delta$ (Section 3, line 323)

- **Source location**: `Lipschitz_ArXiv.tex` (`arXiv:2510.22696v1`), Section 3, line 323 (derivation preceding Corollary 2, citing Lemma 1 and Theorem 5).
- **Compiled claim**: For a bijection with $\ln\max\{\mathrm{dil}\,f, \mathrm{dil}\,f^{-1}\} \le \delta$, the paper writes
  $$\min\{e^\delta - 1, 1 - e^{-\delta}\} \ge \min\Bigl\{\frac{1}{3}, \frac{3}{5}\Bigr\}$$
  and deduces $\delta \ge \min\{\ln\frac{4}{3}, \ln\frac{3}{2}\} = \ln\frac{4}{3}$.
- **Counterexample**: To obtain a valid $(1 \pm \varepsilon)$-distortion parameter from $e^{-\delta} d(x, x') \le d(f(x), f(x')) \le e^\delta d(x, x')$, one needs both $1 - \varepsilon \le e^{-\delta}$ and $e^\delta \le 1 + \varepsilon$, i.e., $\varepsilon \ge \max\{e^\delta - 1, 1 - e^{-\delta}\}$ (not $\min$). Moreover, at $\delta = \ln\frac{4}{3}$, $\min\{e^\delta - 1, 1 - e^{-\delta}\} = \min\{\frac{1}{3}, \frac{1}{4}\} = \frac{1}{4} < \frac{1}{3}$ (formalized in `Papers.arxiv_2510_22696.errata_min_exp_bound_counterexample` in [`MainTheorem.lean`](Papers/arxiv_2510_22696/MainTheorem.lean)).
- **Impact and sharp repair**: Using $\max\{e^\delta - 1, 1 - e^{-\delta}\} = e^\delta - 1$ for $\delta \ge 0$ gives the valid implication $\varepsilon \ge c \implies \delta \ge \ln(1 + c)$ (used in `Papers.arxiv_2510_22696.log_four_sub_two_sqrt_two_le_lipschitzEDist`). As noted in Note 1, the Corollary 2 statement $d_L([\Delta_1], [\mathbb{R}]) \ge \ln\frac{4}{3}$ is proved unconditionally via `Papers.arxiv_2510_22696.half_log_two_le_lipschitzEDist` and `Papers.arxiv_2510_22696.log_four_thirds_le_lipschitzEDist`.
