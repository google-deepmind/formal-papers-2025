# Hedging against Black Swans in Day-Ahead Energy Markets (`arXiv:2510.14328v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Hedging against Black Swans in Day-Ahead Energy Markets* by Liviu Aolaritei,
Boubacar Bangoura, Saverio Bolognani, Nicolas Lanzetti, and Florian Dörfler
([`arXiv:2510.14328v1`](https://arxiv.org/abs/2510.14328), compiled source
`main.tex`).

## Source & Attribution

- **Title**: *Hedging against Black Swans in Day-Ahead Energy Markets*
- **Author(s)**: Liviu Aolaritei, Boubacar Bangoura, Saverio Bolognani, Nicolas Lanzetti, Florian Dörfler
- **Copyright**: Copyright © 2025 Liviu Aolaritei, Boubacar Bangoura, Saverio Bolognani, Nicolas Lanzetti, Florian Dörfler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14328 (`arXiv:2510.14328v1`); DOI: https://doi.org/10.1016/j.epsr.2026.113788; Electric Power Systems Research, 2027 263, 113788
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Included mathematical content**:
  - Single-hour day-ahead market model `MarketOutcome = (g, s, r^-, r^+)`, profit function
    `\pi(n, x) = n s + (g - n)_+ r^- - (n - g)_+ r^+`, ensemble `meanForecast`, piecewise-linear
    representation, perfect-foresight upper bound `dayAheadProfit_le_g_mul_s` under `r^- \le s \le r^+`,
    and strict-reversal sharpness (`exists_dayAheadProfit_ne_sub_max_of_lt`).
  - Optimal transport ambiguity balls `\mathbb{B}_\varepsilon(P_0)`, 1D Dirac-0 moment identity,
    two-point Pareto decay `\alpha |x|^p \le \varepsilon`, general Markov exceedance bound
    `Q.real {y | q \le y} \le \varepsilon q^{-p}`, 4D up-regulation spike tail bound
    `upRegSpikeProb_le_div_rpow_of_wassersteinBall`, and diameter worst-case robust optimization limits
    in 4D and 6D.
  - Nearest-neighbor calibration (`\lceil \alpha N \rceil`, distance-decay weights with uniform fallback
    when all selected neighbors have equal distance to `f`), 4D/6D empirical measures and lifting
    pushforward, 20% box enlargement (`calibratedBounds6D`), `12 \times 6` support polyhedron
    `calibratedSupport6D`, and bounded-box Lipschitzness `(1 + 2 B_g + 2 B_r)` of the 6D lifting map
    `\Phi(g, s, r^-, r^+) = (g, s, r^-, r^+, g r^-, g r^+)`.
  - Infinite-dimensional 4D/6D OT-DRO objectives, 4D-to-6D Lipschitz lifting bound (with scaled budget
    `(1 + 2 B_g + 2 B_r)\varepsilon`), 6D-to-4D 1-Lipschitz projection bound, conservative box relaxation,
    exact finite-dimensional dual convex reformulation (`le_droPrimalObj6D_iff_convex`) for arbitrary
    conjugate exponents `(p, q)`, `1`-Wasserstein linear programming reformulation
    (`le_droPrimalObj6D_l1_iff_lp`), outer minimax equivalence, and optimal nomination characterization
    (`isMaxOn_droPrimalObj6D_l1_iff`).
  - Quantitative Finnish-scale benchmarks verifying the `p = 1, \varepsilon = 1, q = 3000` Pareto
    saturation (`1/3000`) and Table 1 implied budget consistency, plus end-to-end
    synthetic 3- and 9-scenario LP hedging and global optimal nomination witnesses across
    `\varepsilon \in \{0.5, 1.0, 1.5, 5000\}`.
- **Out of scope**: Empirical numerical evaluations on proprietary 52-member Fortum wind generation
  forecasts and 4-year Fingrid market time series (Figures 1–10 and
  seasonal percentage Table 2), as those raw datasets are not distributed with the paper
  source.

## Formalization Notes

None.

## Module Map

| Source Section (`main.tex`) | Module | Contents |
| :--- | :--- | :--- |
| Sec. 2 (Eq. (1)), Sec. 4.4 | [`Defs.lean`](Papers/arxiv_2510_14328/Defs.lean) | `MarketOutcome`, `dayAheadProfit`, `meanForecast`, `marketLiftVec`, `liftedLoss`, `liftedProfit` |
| Sec. 2 (Eq. (1)), Sec. 4.4 | [`Profit.lean`](Papers/arxiv_2510_14328/Profit.lean) | Mean-forecast expectation identity, piecewise-linear equivalence, imbalance shortfall, Lipschitz bounds, crash profit witness |
| Sec. 3 (Eq. (2)), Sec. 4.3 | [`AmbiguityAndTails.lean`](Papers/arxiv_2510_14328/AmbiguityAndTails.lean) | OT discrepancy, ambiguity balls, 1D Pareto & Markov tail decay, 4D up-regulation spike bound, 4D diameter limit, Table 1 check |
| Sec. 4.1–4.2, Sec. 4.4 | [`DataCalibration.lean`](Papers/arxiv_2510_14328/DataCalibration.lean) | Nearest-neighbor weights, empirical measures `empiricalMarketMeasure4D`/`6D`, 20% box margins, `12 \times 6` polyhedron `calibratedSupport6D`, box Lipschitzness |
| Sec. 3 (Eq. (3)), Sec. 4.4 (Eq. (4)) | [`LiftingBridge.lean`](Papers/arxiv_2510_14328/LiftingBridge.lean) | `droPrimalObj4D`, `droPrimalObj6D`, 4D-6D lifting/projection bounds, conservative polyhedral relaxation, 6D diameter limit |
| Sec. 4.4 (Eq. (4)) | [`ConvexReformulation.lean`](Papers/arxiv_2510_14328/ConvexReformulation.lean) | General convex and `p = 1` LP reformulations, perfect-foresight revenue bound, outer minimax & LP optimality theorems |
| Sec. 4.1, 4.3, 4.4 | [`HedgingWitnesses.lean`](Papers/arxiv_2510_14328/HedgingWitnesses.lean) | `Fin 9` neighbor calibration witness and `Fin 3` calibrated LP hedging & global optimal nomination witnesses |
