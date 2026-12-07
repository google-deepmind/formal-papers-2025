# Formalization of *Travel Time Reliability in Stochastic Kinematic Flow Models* (`arXiv:2502.17359v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

> **Note:** During formal verification of `arXiv:2502.17359v2`
> (`Reliability_KinematicFlow.tex`), we found that **Theorem 1** and
> several foundational lemmas of its Section 2–3 proof pipeline — Eq. (9), Lemma 2.2,
> the line 204 implication `v''(k) ≤ 0 ⇒ q'''(k) ≤ 0` and
> convexity claim of Lemma 3.3, Lemma 3.4(1) and the unguarded
> shock-crossing literal statement of Lemma 3.4(2), and the
> Section 3.2.3 proportional scaling identity — are false under the paper's standing
> hypotheses. This package formally proves all sound definitions, standing-hypothesis
> non-vacuity witnesses, and independent theorems (Lemma 2.1 in both general concave and
> normalized Greenshields settings including the Eq. (1) integral conservation law, Lemma 3.1,
> Lemma 3.2, the sound monotonicity and repaired `Q''' ≤ 0` convexity of Lemma 3.3, the
> shock-free descending-branch inequality of Lemma 3.4(2), and Lemmas 3.21–3.22 under the
> physical free-flow travel-time lower bound `τ ≥ 1 / v₀`), commits zero-`sorry`,
> standard-Lean-axioms formal disproofs of all claims discussed in `## Formalization Notes`,
> and omits broken downstream lemmas of the Section 3.2–3.3 proof chain (including Lemma 3.29).

## Source & Attribution

- **Title**: *Travel Time Reliability in Stochastic Kinematic Flow Models* (manuscript title in
  `Reliability_KinematicFlow.tex`: *Travel Time Reliability in Stochastic Kinematic Wave Models*)
- **Author(s)**: Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, Otto Anker Nielsen
- **Copyright**: Copyright © 2025 Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, Otto
  Anker Nielsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17359 (`arXiv:2502.17359v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Overview

The paper studies travel-time mean-variance loops in stochastic Lighthill-Whitham-Richards
(LWR) kinematic wave models on a corridor of length `l` ending in a bottleneck of capacity
`q_{bn}`, with a trapezoidal upstream boundary inflow whose peak `q_p` is random. Under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this formalization:

1. Formalizes the model objects (`IsConcaveDiagramFlux`, `FundamentalDiagramData`,
   `IsAggressiveDriving`, `charFluxChange`, `charFluxChangeInv`, `denormResidual`, `fluxDiffE`,
   `TrapezoidalDemandParams`, `eq9LiteralInflow`, `repairedTrapezoidalInflow`,
   `repairedCumInflow`, `newellVariationalCount`, `concaveNewellVariationalCount`,
   `vehicleTravelTime`) and proves non-vacuity of the standing hypotheses
   (`Papers.arxiv_2502_17359.standing_hypotheses_nonvacuous`) as well as Section 4's
   piecewise-linear triangular diagram (`triangularSection4Diagram`).
2. Proves every sound independent theorem in the paper: Lemma 2.1 including the Eq. (1)
   integral conservation law and classical PDE conservation law in both the general concave
   (`ConcaveNewell.lean`) and normalized Greenshields (`ModelAndNewell.lean`) settings, the
   single-crossing covariance and variance characterization (Lemma 3.1), the congested-regime
   queueing delay monotonicity and counterclockwise variance loop (Lemma 3.2), the
   monotonicity of `dN/dx(q)` for concave `Q` together with its convexity under the
   additional hypothesis `Q''' ≤ 0` (sound/repaired parts of Lemma 3.3), the shock-free
   descending-branch average-flow inequality of Lemma 3.4(2), and the monotonicity of the
   de-normalization residual `Λ(q, τ)` in `(q, τ)` under aggressive driving and `τ ≥ 1 / v₀`
   (Lemmas 3.21–3.22).
3. Commits direct formal disproofs of Theorem 1 and all refuted intermediate claims under the
   paper's full standing and local hypotheses.

Sections 4 (`Numerical Examples`) and 5 (`Empirical Data`, Interstate-880 loop detector plots)
consist of numerical simulations and empirical plots rather than mathematical theorems and are
not formalized, though Section 4's triangular fundamental diagram is formally instantiated as
`triangularSection4Diagram` in `ModelAndNewell.lean`.

## Module Organization

- `Papers/arxiv_2502_17359/Defs.lean` — Core structures and definitions (`IsConcaveDiagramFlux`,
  `FundamentalDiagramData` with `kCrit`, `qMax`, and `freeFlowDensity`, `IsAggressiveDriving`,
  `charFluxChange`, `charFluxChangeInv`, `denormResidual`, `fluxDiffE`,
  `TrapezoidalDemandParams`, `eq9LiteralInflow`, `repairedTrapezoidalInflow`,
  `repairedCumInflow`, `greenshieldsLegendreFlux`, `newellCharCount`, `newellVariationalCount`,
  `vehicleTravelTime`).
- `Papers/arxiv_2502_17359/ModelAndNewell.lean` — Greenshields and Section 4 triangular
  (`triangularSection4Diagram`) fundamental diagrams, Rankine-Hugoniot shock speed, continuity
  and differentiability of the repaired trapezoidal inflow/cumulative count, normalized
  Greenshields Newell variational principle, envelope derivatives, Eq. (1) integral conservation
  law, classical PDE conservation law (Lemma 2.1), rarefaction witness, and
  `standing_hypotheses_nonvacuous`.
- `Papers/arxiv_2502_17359/ConcaveNewell.lean` — General concave Legendre-Fenchel flux and
  Newell-Lax-Hopf integral/classical conservation lemmas (Lemma 2.1) for arbitrary
  `IsConcaveDiagramFlux` fundamental diagrams (`ConcaveOn`), with non-unit witness.
- `Papers/arxiv_2502_17359/VarianceAndCongested.lean` — Single-crossing covariance and
  variance theorems (Lemma 3.1), trapezoidal cumulative-flow difference strict monotonicity
  (`repairedCumInflow_diff_strictMonoOn`), congested-regime queueing delay monotonicity and
  counterclockwise mean-variance inequality (Lemma 3.2: `lemma_3_2_c_final`,
  `lemma_3_2_c_final_trapezoidal`, `congested_regime_counterclockwise_variance`,
  `congested_regime_counterclockwise_variance_trapezoidal`), and non-vacuity witness
  (`congested_variance_witness`) proved directly on `repairedCumInflow`,
  `FundamentalDiagramData`, and bottleneck discharge conservation.
- `Papers/arxiv_2502_17359/CharacteristicFlux.lean` — Derivative identities and proofs of
  monotonicity (for concave `Q`) and convexity (under `Q''' ≤ 0`) of `charFluxChangeInv`
  (Lemma 3.3), positive witness on Greenshields (`lemma_3_3_positive_witness`), and explicit
  `C^∞` aggressive-driving counterexample refuting line 204 and Lemma 3.3 convexity
  (`refutation_l204_and_lemma_3_3_convexity`).
- `Papers/arxiv_2502_17359/DenormResidual.lean` — Positive proofs of Lemmas 3.21 and 3.22
  under aggressive driving (`v'' ≤ 0`) and `τ ≥ 1 / v₀`, with Greenshields witness
  (`lemma_3_22_greenshields_witness`).
- `Papers/arxiv_2502_17359/RefutedClaims.lean` — Formal refutations of Eq. (9), Lemma 2.2,
  unconditional descending-branch Lemma 3.4(2) on a continuous `repairedTrapezoidalInflow`
  profile, and the Section 3.2.3 proportional scaling identity, together with
  `exists_valid_trapezoidal_params`, `shockPriorityCounterexample_standing_hyps`, positive
  shock-free `lemma_3_4_part2_shock_free`, and `lemma_3_4_part2_shock_free_witness`.
- `Papers/arxiv_2502_17359/TheoremMainRefutation.lean` — Monotonicity of
  `newellVariationalCount`, direct formal refutation of Theorem 1 (`refutation_theorem_1_main`),
  formal refutation of Lemma 3.4(1) (`refutation_lemma_3_4_part1_avgflow`), and variational
  latest-characteristic strengthening of the Lemma 2.2 refutation
  (`refutation_lemma_2_2_shockpriority_variational`).

## Formalized Sound Results

Every sound, logically independent theorem in `arXiv:2502.17359v2` is formalized and proved
with zero `sorry` under standard Lean axioms:

| Paper Item | Source Location | Lean Declaration(s) |
|---|---|---|
| Standing hypotheses & Section 4 triangular diagram | `Reliability_KinematicFlow.tex:76-153, 820` | `Papers.arxiv_2502_17359.standing_hypotheses_nonvacuous`, `Papers.arxiv_2502_17359.triangularSection4Diagram`, `Papers.arxiv_2502_17359.triangularSection4Diagram_kCrit_qMax` |
| Lemma 2.1 (general concave diagrams & Eq. (1)) | `Reliability_KinematicFlow.tex:78-107, 154-157` | `Papers.arxiv_2502_17359.lemma_2_1_concave_variational_le`, `Papers.arxiv_2502_17359.lemma_2_1_concave_characteristic_attains`, `Papers.arxiv_2502_17359.lemma_2_1_concave_derivs_of_differentiable`, `Papers.arxiv_2502_17359.lemma_2_1_concave_integral_conservation`, `Papers.arxiv_2502_17359.lemma_2_1_concave_classical_conservation`, `Papers.arxiv_2502_17359.lemma_2_1_concave_witness` |
| Lemma 2.1 (normalized Greenshields & Eq. (1)) | `Reliability_KinematicFlow.tex:78-107, 154-157` | `Papers.arxiv_2502_17359.lemma_2_1_newell_variational_le`, `Papers.arxiv_2502_17359.lemma_2_1_newell_characteristic_attains`, `Papers.arxiv_2502_17359.lemma_2_1_newell_derivs_of_differentiable`, `Papers.arxiv_2502_17359.lemma_2_1_newell_envelope_derivs`, `Papers.arxiv_2502_17359.lemma_2_1_newell_integral_conservation`, `Papers.arxiv_2502_17359.lemma_2_1_newell_classical_conservation`, `Papers.arxiv_2502_17359.lemma_2_1_greenshields_witness` |
| Lemma 3.1 | `Reliability_KinematicFlow.tex:210-216` | `Papers.arxiv_2502_17359.lemma_3_1_single_crossing_cov_nonneg`, `Papers.arxiv_2502_17359.lemma_3_1_characterization_nonneg`, `Papers.arxiv_2502_17359.lemma_3_1_characterization`, `Papers.arxiv_2502_17359.lemma_3_1_variance_strict_lt` |
| Lemma 3.2 & congested counterclockwise loop (on `repairedCumInflow`, `FundamentalDiagramData`, & bottleneck discharge conservation) | `Reliability_KinematicFlow.tex:249, 320-327` | `Papers.arxiv_2502_17359.repairedCumInflow_diff_strictMonoOn`, `Papers.arxiv_2502_17359.lemma_3_2_c_final_trapezoidal`, `Papers.arxiv_2502_17359.lemma_3_2_c_final`, `Papers.arxiv_2502_17359.congested_regime_counterclockwise_variance`, `Papers.arxiv_2502_17359.congested_regime_counterclockwise_variance_trapezoidal`, `Papers.arxiv_2502_17359.congested_variance_witness` |
| Lemma 3.3 (sound monotonicity & repaired `Q''' ≤ 0` convexity) | `Reliability_KinematicFlow.tex:361-364` | `Papers.arxiv_2502_17359.lemma_3_3_charFluxChange_mono`, `Papers.arxiv_2502_17359.lemma_3_3_charFluxChange_convex_of_thirdDeriv_nonpos`, `Papers.arxiv_2502_17359.lemma_3_3_positive_witness` |
| Lemma 3.4(2) (shock-free descending branch) | `Reliability_KinematicFlow.tex:378-381, 977-991` | `Papers.arxiv_2502_17359.lemma_3_4_part2_shock_free`, `Papers.arxiv_2502_17359.lemma_3_4_part2_shock_free_witness` |
| Lemmas 3.21–3.22 (under `τ ≥ 1 / v₀`) | `Reliability_KinematicFlow.tex:752-760` | `Papers.arxiv_2502_17359.lemma_3_21_lambda_incr_pre_of_aggressive`, `Papers.arxiv_2502_17359.lemma_3_21_lambda_incr_pre`, `Papers.arxiv_2502_17359.lemma_3_22_lambda_incr`, `Papers.arxiv_2502_17359.lemma_3_22_greenshields_witness` |

## Formalization Notes

All counterexample proofs below are verified with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) while preserving all standing and local hypotheses of `arXiv:2502.17359v2`:

- **Fundamental diagram concavity (`Reliability_KinematicFlow.tex:96, 270, 820`, `arXiv:2502.17359v2`)**:
  `FundamentalDiagramData` uses `IsConcaveDiagramFlux` (`0 < kj`, `ContinuousOn`, `ConcaveOn` on
  `[0, kj]`, `Q(0) = Q(kj) = 0`, and positive interior capacity), with critical density
  `kCrit = inf (argmax_{[0, kj]} Q)` and free-flow inverse `freeFlowDensity` on `[0, kCrit]`.
  This preserves strict concavity (`TrafficNetwork.IsConcaveTrafficFlux`, embedded via
  `isConcaveDiagramFlux_of_isConcaveTrafficFlux`) for smooth Sections 2–3 analyses while also
  admitting Section 4's piecewise-linear triangular diagram (`triangularSection4Diagram`).
- **Differential cumulative flow bound `fluxDiffE` (`Reliability_KinematicFlow.tex:592-595`, `arXiv:2502.17359v2`)**:
  `fluxDiffE kInv kInvDeriv qBc qBcStar qBar qBarStar` faithfully takes distinct arguments `qBc`
  and `qBcStar` for `k'(q_{B,c}^+)` and `k'(q_{B,c}^{+*})`, matching the source definition
  `[k'(q_{B,c}^{+*})(q_{B,c}^+ - q̄^*) - k'(q_{B,c}^+)(q_{B,c}^+ - q̄)] - [k(q̄^*) - k(q̄)]`.
- **Eq. (9) (`Reliability_KinematicFlow.tex:134-142`, `arXiv:2502.17359v2`)**: The literal
  statement admits a counterexample in `Papers.arxiv_2502_17359.refutation_eq9_inflow_formula`
  (non-vacuous parameter witness: `Papers.arxiv_2502_17359.exists_valid_trapezoidal_params`):
  for every valid trapezoidal parameter tuple with `0 < q_e < q_p` and
  `(q_p - q_b)/a < t_{pe} < q_p / (q_e b) + t_{pe}`, the compiled third branch
  `q_p - b(t_e - t)` on `[t_{pe}, q_p/(q_e b) + t_{pe}]` is strictly increasing (slope `+b > 0`)
  on `(t_{pe}, q_p/(q_e b) + t_{pe})` and admits no value of `t_e` making `eq9LiteralInflow`
  continuous on `ℝ`. For all downstream model constructions and the Theorem 1 counterexample,
  we use the natural continuous trapezoidal repair `repairedTrapezoidalInflow` (slope `-b` on
  `[t_{pe}, t_{pe} + (q_p - q_e)/b]`, verified continuous in
  `repairedTrapezoidalInflow_continuous`).
- **Lemma 2.2 (`Reliability_KinematicFlow.tex:161-164`, `arXiv:2502.17359v2`)**:
  The literal statement is negated in `Papers.arxiv_2502_17359.refutation_lemma_2_2_shockpriority`
  and `Papers.arxiv_2502_17359.refutation_lemma_2_2_shockpriority_variational` (standing-hypothesis
  witness: `Papers.arxiv_2502_17359.shockPriorityCounterexample_standing_hyps`): even on the unit
  Greenshields diagram `Q(k) = k(1 - k)` (concave `Q'(k) = 1 - 2k`) with a continuous unimodal
  uncongested inflow, at `(x, t) = (1, 3/2)` the exact Newell variational count is `1/24`, attained
  by the earlier characteristic `s = 0`, whereas `s = 1/2` is the latest characteristic reaching
  `(1, 3/2)` (no characteristic with `s > 1/2` reaches `(1, 3/2)`) yet has strictly larger
  candidate count `233/2880 > 1/24`.
- **Lemma 3.2 (`Reliability_KinematicFlow.tex:249, 320-327`, `arXiv:2502.17359v2`)**:
  `repairedCumInflow_diff_strictMonoOn`, `lemma_3_2_c_final_trapezoidal`, `lemma_3_2_c_final`, and
  `congested_regime_counterclockwise_variance_trapezoidal` hold under the sharp endpoint
  hypotheses `P.qb ≤ qMin` and `P.qe ≤ qMin` (since `qM < qP` with `qM, qP ∈ [qMin, qMax]`
  already yields `P.qe < qP`).
- **Aggressive-driving third-derivative implication (`Reliability_KinematicFlow.tex:204`) and Lemma 3.3 (`Reliability_KinematicFlow.tex:361-364`, `arXiv:2502.17359v2`)**:
  Aggressive driving `v''(k) ≤ 0` on `(0, k_{crit})` does not imply `Q'''(k) ≤ 0` and does not
  imply convexity of `dN/dx(q) = q k'(q) - k(q)`: in
  `Papers.arxiv_2502_17359.refutation_l204_and_lemma_3_3_convexity`, the smooth (`C^∞`) concave
  fundamental diagram `counterexampleDiagram` satisfies all standing hypotheses including
  `IsAggressiveDriving` (`v''(k) ≤ 0` on `(0, k_{crit})`), yet satisfies `Q'''(k₀) > 0` and has
  strictly negative second derivative of `dN/dx(q) = q k'(q) - k(q)` at `q₀ = Q(k₀)`, so `dN/dx`
  is not convex on `(0, q_{max})`. Monotonicity of `dN/dx(q)` holds for every concave `Q`
  (`lemma_3_3_charFluxChange_mono`), and convexity holds under the sharpened additional assumption
  `Q'''(k) ≤ 0` (`lemma_3_3_charFluxChange_convex_of_thirdDeriv_nonpos`); both are proved in
  `CharacteristicFlux.lean`.
- **Lemma 3.4, Parts 1 & 2 (`Reliability_KinematicFlow.tex:368-383`, `arXiv:2502.17359v2`)**:
  Part 1 fails even without shocks on a monotone ascending-plus-plateau trapezoidal inflow
  `ascendingPlateauInflow` on unit Greenshields, giving downstream average flow `29/234 < 55/432`
  upstream average flow (`Papers.arxiv_2502_17359.refutation_lemma_3_4_part1_avgflow`). The
  literal statement of Part 2 omits a shock-free condition and fails on a continuous
  `repairedTrapezoidalInflow` descending ramp with
  `(q_b, q_e, t_{pe}, a, b) = (1/25, 9/100, 20, 1/5, 1/20)`, `q_p = 6/25 < q_{bn} = 249/1000 < 1/4`,
  and `t_{pe} ≤ t₁ᵈ = 103/5 < t₂ᵈ = 108/5 < 23`, where an earlier plateau characteristic reaches
  downstream counts and exact Newell variational counts give downstream average flow
  `6/25 > 37/200` upstream average flow
  (`Papers.arxiv_2502_17359.refutation_lemma_3_4_part2_avgflow`); under the additional
  shock-free characteristic ordering hypothesis (together with convex decreasing `q₀` and
  convex increasing `k'`), Part 2 holds (`lemma_3_4_part2_shock_free`, witnessed non-vacuously
  by `lemma_3_4_part2_shock_free_witness`).
- **Lemmas 3.21–3.22 (`Reliability_KinematicFlow.tex:752-760`, `arXiv:2502.17359v2`)**:
  The literal statements in Section 3.2.3 omit the physical free-flow travel-time lower bound
  `τ ≥ k'(0) = 1 / v₀` (`Reliability_KinematicFlow.tex:144`, normalized to unit corridor length
  `l = 1`). Once `1 / v₀ ≤ τ` is included alongside aggressive driving (`v'' ≤ 0`) and
  `q_b > 0`, `Λ(q, τ)` is unconditionally monotone in `(q, τ)` (`lemma_3_21_lambda_incr_pre`,
  `lemma_3_22_lambda_incr`, witnessed by `lemma_3_22_greenshields_witness`).
- **Section 3.2.3 Proportional Scaling Identity (`Reliability_KinematicFlow.tex:1271, 1275, 1284`, `arXiv:2502.17359v2`)**:
  Under trapezoidal boundary inflow with fixed initial flow `q_b ≥ 0` and slope `a > 0`, for
  every `q_b < q_p⁻ < q_p⁺` on the initial ramp `t ∈ (0, (q_p⁻ - q_b)/a]` the repaired
  trapezoidal inflows satisfy `q(0, t; q_p⁺) = q(0, t; q_p⁻) > 0`, so
  `q(0, t; q_p⁺) / q(0, t; q_p⁻) = 1 ≠ q_p⁺ / q_p⁻`
  (`Papers.arxiv_2502_17359.refutation_proportional_scaling_eq_3_2_3`).
- **Theorem 1 (`Reliability_KinematicFlow.tex:135-144, 244-247`, `arXiv:2502.17359v2`)**:
  In the uncongested free-flow regime with `q_b < q_e < q_1 < q_2 < q_{bn}` (which satisfies
  the paper's standing assumption `q_e < q_{bn}` and matches Section 4's allowance of
  `q_b ≠ q_e`), on the normalized Greenshields corridor `Q(k) = k(1 - k)` (aggressive driving
  `v''(k) = 0 ≤ 0`, `l = 1`, `q_{bn} = 49/200 < 1/4 = q_{max}`), with repaired continuous
  trapezoidal inflow parameters `(q_b, q_e, t_{pe}, a, b) = (1/25, 4/25, 2, 1/2, 1/2)`,
  departure times `0 < t₁ = 2/5 < t_{pe} = 2 < t₂ = 20`, and a non-degenerate two-point
  peak-flow probability measure `μ` supported on `{17/100, 6/25}` (strictly below `q_{bn}`),
  exact Newell-Lax-Hopf variational travel times satisfy `𝔼[τ(t₁)] = 𝔼[τ(t₂)] = 5/4` while
  `Var[τ(t₂)] = 0 < Var[τ(t₁)]` (with reversed crossing `τ(t₁, q₁) < τ(t₂, q₁)` and
  `τ(t₂, q₂) < τ(t₁, q₂)`), as formalized in
  `Papers.arxiv_2502_17359.refutation_theorem_1_main`, negating both Theorem 1 as literally
  stated and the uncongested free-flow claim Lemma 3.28 (`Reliability_KinematicFlow.tex:797-800`).
  Whether a repaired uncongested Theorem 1 holds under the additional assumption
  `q_b = q_e = 0` (noting that when `q_e = 0`, Eq. (8)'s strict inequality
  `N(l, t + T) > N(0, t)` has an empty admissible set once `N(0, t)` reaches its finite total
  mass) remains open and is not asserted here.
- **Strictly dependent downstream results omitted**: The following results depend on Theorem 1,
  Eq. (9), Lemma 2.2, Lemma 3.3 convexity, Lemma 3.4, or Section 3.2.3 proportional scaling and
  are omitted rather than wrapped in unsatisfiable hypotheses: Lemma 3.5
  (`Reliability_KinematicFlow.tex:386-389`), Lemma 3.6 (`Reliability_KinematicFlow.tex:406-414`),
  Lemma 3.7 (`Reliability_KinematicFlow.tex:427-430`), Lemma 3.8
  (`Reliability_KinematicFlow.tex:449-452`), Lemma 3.9 (`Reliability_KinematicFlow.tex:503-506`),
  Lemma 3.10 (`Reliability_KinematicFlow.tex:519-522`), Lemma 3.11
  (`Reliability_KinematicFlow.tex:526-537`), Lemma 3.12 (`Reliability_KinematicFlow.tex:598-601`),
  Lemma 3.13 (`Reliability_KinematicFlow.tex:605-608`), Lemma 3.14
  (`Reliability_KinematicFlow.tex:612-618`), Lemma 3.15 (`Reliability_KinematicFlow.tex:622-625`),
  Lemma 3.16 (`Reliability_KinematicFlow.tex:644-647`), Lemma 3.17
  (`Reliability_KinematicFlow.tex:655-662`), Lemma 3.18 (`Reliability_KinematicFlow.tex:705-712`),
  Lemma 3.19 (`Reliability_KinematicFlow.tex:714-721`), Lemma 3.20
  (`Reliability_KinematicFlow.tex:723-744`), Lemma 3.23 (`Reliability_KinematicFlow.tex:762-765`),
  Lemma 3.24 (`Reliability_KinematicFlow.tex:767-770`), Lemma 3.25
  (`Reliability_KinematicFlow.tex:773-781`), Lemma 3.26 (`Reliability_KinematicFlow.tex:783-789`),
  Lemma 3.27 (`Reliability_KinematicFlow.tex:791-794`), Lemma 3.28
  (`Reliability_KinematicFlow.tex:797-800`, directly refuted by
  `Papers.arxiv_2502_17359.refutation_theorem_1_main`), Lemma 3.29
  (`Reliability_KinematicFlow.tex:805-808, 1910-1918`, whose proof invokes Lemmas 3.6 and 3.23),
  Lemma 3.30 (`Reliability_KinematicFlow.tex:811-814`), and Theorem 1
  (`Reliability_KinematicFlow.tex:244-247`, directly refuted by
  `Papers.arxiv_2502_17359.refutation_theorem_1_main`).
