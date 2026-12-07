# Optimal Control Problems with Free Right End Point (`arXiv:2503.07134v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nico Tauchnitz's monograph *Steuerungsprobleme mit freiem rechten Endpunkt* (*Optimal control problems with free right end point*, `arXiv:2503.07134v1`, 2025-03-10).

The source monograph is written in German and compiled from `EinfacherBeweis.tex` (stopping at `\end{document}`, excluding uncompiled files `Vorwort`, `4-1-Vorbereitungen.tex`, `5-5-Interpretation.tex`, and `5-8-Fredholm.tex`). All Lean 4 identifiers, docstrings, and documentation are in English with 1-to-1 references to the original German labels (`SatzPMPeinfach`, `SatzHBPMP`, `SatzPMPeinfachMP`, `SatzHBMP`, `SatzPMPUHA`, `SatzHBPMPUH`, `SatzRetPMP`, `SatzPMPeinfachIGL2`, `SatzPMPeinfachIGL`, `SatzHBPMPIG2`, `SatzHBPMPIG1`, etc.).

## Source & Attribution

- **Title:** Optimal control problems with free right end point (*Steuerungsprobleme mit freiem rechten Endpunkt*)
- **Author:** Nico Tauchnitz
- **Source identifier:** `arXiv:2503.07134v1` (https://arxiv.org/abs/2503.07134)
- **License:** CC0 1.0 Universal Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code at https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Warranty disclaimer:** Provided without warranties of any kind (see CC0 1.0 §4(b)).
- **Adaptation notice:** AI-generated Lean 4 formalization adapted from the source monograph; no endorsement by the original author is implied.

## Module Overview

Standalone modules: 41 Lean 4 modules under `Papers/arxiv_2503_07134/` in `namespace Papers.arxiv_2503_07134`.

### Foundations & Appendices
- `Spaces.lean` — Appendix I (`I-Hilfsmittel.tex`) & Appendix III (`III-KonvexeFunktionen.tex`): `BoundedFun`, `LimitContinuousFun`, completeness (`LemmaBanachraum`), Weissinger and Banach fixed-point theorems (`SatzWeissinger`), operator norm (`LemmaOperatornorm`), Fréchet derivatives and implicit function theorem (`SatzImpliziteFunktionen`), separating hyperplane (`Trennungssatz`), epigraph/Jensen convexity, and continuity of convex functions (`SatzStetigkeitKonvexerFunktionen`).
- `PiecewiseSpaces.lean` — Section 0 (`0-Einleitung.tex`): `IsPiecewiseContinuousOn`, `pwDeriv`, bridge to `TauCeti.IsPiecewiseC1On`, indefinite integrals of piecewise-continuous functions, and non-completeness counterexamples for `PC([0, 2], ℝ)` and `PC₁([0, 2], ℝ)`.
- `HalfLineSpaces.lean` — Sections 0 & 5.1 (`0-Einleitung.tex`, `5-1-Vorbereitungen.tex`): `IsLocallyPiecewiseContinuousHalfLine`, `IsPiecewiseContinuousHalfLine`, `IsPiecewiseC1HalfLine`, `IsPiecewiseC1HalfOpen`.
- `Partitions.lean` — Section 2.1 (`2-1-Vorbereitungen.tex`): piecewise composite intervals, `PartitionK`, `partitionCompose`, and `partitionComposeDeriv`.
- `LinearIntegralEquations.lean` — Appendix II.1 (`II-Differentialgleichung.tex`): `IsContInTPiecewiseContInS` and `LemmaDGL1`–`LemmaDGL3`.
- `LinearHalfLineODE.lean` — Appendix II.1 (`II-Differentialgleichung.tex`): `LemmaDGL4`–`LemmaDGL6` including asymptotic limits at `∞`.
- `VolterraStieltjes.lean` — Section 5.1 (`5-1-Vorbereitungen.tex`): Stieltjes integral representation, tagged Riemann sums, and Stieltjes–Volterra Fubini theorem.
- `NonlinearIntegralEquations.lean` — Appendix II.2 (`II-Differentialgleichung.tex`): strip domains, uniform Lipschitz and `C¹` conditions, Volterra–Gronwall estimates.
- `VolterraExistence.lean` — Appendix II.2 (`II-Differentialgleichung.tex`): `SatzFixpunktlokal`, `SatzEElokal`, and `LemmaDGLFortsetzung` (with counterexamples and sharp repair).
- `VolterraGlobal.lean` — Appendix II.2 (`II-Differentialgleichung.tex`): `SatzEEglobal` global continuation and ODE continuation bridges.
- `VolterraDifferentiability.lean` — Appendix II.2 (`II-Differentialgleichung.tex`): Fréchet differentiability of the Volterra solution operator (`LemmaDGLDifferenzierbarkeit` counterexample + repair, `SatzDGLDifferenzierbarkeit`).

### Section 1: Standard Free-Right-Endpoint Problem
- `StandardProblemCore.lean`, `StandardProblem.lean` — Sections 1.0–1.3 & 1.7 (`1-0-Standardaufgabe.tex`, `1-1-PMP.tex`, `1-2-Beweis.tex`, `1-3-Interpretation.tex`, `1-7-Kapitalismusspiel.tex`): `StandardControlProblem`, `SatzPMPeinfach` (`pontryagin_maximum_principle`), needle variations, economic interpretations (`Interpretation1`, `Interpretation2`), and `DifferentialGameProblem` Nash PMP.
- `StandardArrow.lean` — Section 1.4 (`1-4-Arrow.tex`): `SatzHBPMP` (`arrow_sufficient_condition`, `arrow_sufficient_condition_global`).
- `StandardInvestmentExamples.lean` — Sections 1.1 & 1.4 (`1-1-PMP.tex`, `1-4-Arrow.tex`): `BeispielLinInv`, `BeispielKonInv`, and `Beispiel2Sektoren`.
- `StandardAppliedExamples.lean` — Sections 1.5 & 1.6 (`1-5-Instandhaltung.tex`, `1-6-Werbestrategien.tex`): maintenance management and optimal advertising strategies (zero-salvage and concave salvage cases).
- `CapitalismGame.lean` — Section 1.7 (`1-7-Kapitalismusspiel.tex`): Lancaster capitalism differential game, noncooperative Nash equilibrium, cooperative optimum, and `J_W + J_C < J_coop`.

### Section 2: Optimal Multiprocesses
- `MultiprocessDefs.lean`, `Multiprocesses.lean` — Sections 2.0, 2.2, 2.3 (`2-0-Multiprozesse.tex`, `2-2-PMP.tex`, `2-3-Beweis.tex`): `MultiprocessProblem` and `SatzPMPeinfachMP`.
- `MultiprocessArrow.lean` — Section 2.4 (`2-4-Arrow.tex`): `SatzHBMP`.
- `HybridMultiprocessSetup.lean`, `HybridMultiprocessCasesAB.lean`, `HybridMultiprocessExample.lean` — Sections 2.2 & 2.4 (`AbschnittBeispielhybrid`, `AbschnittBeispielhybrid1`): hybrid linear–concave investment multiprocess across Cases `(a)`–`(d)`, including explicit needle-and-mode variation refuting strong local optimality in Case `(d)`.

### Section 3: Infinite-Horizon Problems
- `InfiniteHorizonPathologies.lean` — Section 3.1 (`3-1-Vorbereitungen.tex`): `BeispielInvestmentUH`, general multiplier Pontryagin functions, Halkin counterexamples 1 & 2, and needle blow-up example.
- `InfiniteHorizon.lean`, `InfiniteHorizonPMP.lean` — Sections 3.0 & 3.2 (`3-0-UnendlicherHorizont.tex`, `3-2-PMP.tex`): `InfiniteHorizonControlProblem`, adjoint existence/uniqueness, refutation of literal `SatzPMPUHA`, and repaired conditional and uniform-`L¹` maximum principles.
- `InfiniteHorizonArrow.lean` — Section 3.4 (`3-4-Arrow.tex`): `SatzHBPMPUH`.
- `InfiniteHorizonExamples.lean` — Sections 3.3 & 3.4 (`3-3-Fischerei.tex`, `3-4-Arrow.tex`): `BeispielDockner` fishery differential game and `BeispielRegler1` / `BeispielRegler2` LQ regulators.

### Section 4: Time-Delayed (Retarded) Systems
- `RetardedDefs.lean`, `RetardedVariation.lean`, `RetardedNeedle.lean`, `RetardedSystems.lean` — Sections 4.0, 4.2, 4.3 (`4-0-RetardierteSysteme.tex`, `4-2-PMP.tex`, `4-3-Beweis.tex`): `RetardedControlProblem`, time-shift adjoints, needle variations, and `SatzRetPMP`.
- `RetardedArrow.lean` — Section 4.4 (`4-4-Arrow.tex`): counterexample to literal retarded Arrow theorem and repaired joint-maximization / coupled-separable Arrow sufficiency theorems.
- `RetardedExamples.lean` — Sections 4.2 & 4.4 (`4-2-PMP.tex`, `4-4-Arrow.tex`): `BeispielInvDelay` delayed investment model.

### Section 5: Volterra Integral Equations
- `VolterraControlDefs.lean`, `VolterraControlGradients.lean`, `VolterraControl.lean`, `VolterraAdjoint.lean`, `VolterraControlPMP.lean` — Sections 5.0–5.4 (`5-0-Integralgleichungen.tex`–`5-4-Beweis.tex`): `VolterraControlProblem`, Stieltjes and continuous-adjoint Pontryagin functions `H^ℐ` and `H₀^ℐ`, Section 5.3 reduction to ODEs, and `SatzPMPeinfachIGL2` / `SatzPMPeinfachIGL`.
- `VolterraArrow.lean` — Section 5.6 (`5-6-Arrow.tex`): `SatzHBPMPIG2` and `SatzHBPMPIG1`.
- `VolterraAdvertising.lean` — Section 5.7 (`5-7-Werbestrategien.tex`): equivalence with the ODE advertising model (`1-6-Werbestrategien.tex`), explicit Volterra adjoint `q`, and full PMP/Arrow optimality.

## Formalization Notes

Every compiled source statement and proof has been formalized. Where a printed formula or literal theorem hypothesis in `arXiv:2503.07134v1` fails as stated, the exact statement is refuted under all standing hypotheses and paired with a sharp repair and full downstream proofs:

1. **Two-sector objective typo (`1-1-PMP.tex:282`, `arXiv:2503.07134v1`)**: The printed objective value `y₀ T + (1/2)(T - t - 2)^2 x₀ e^{T-2}` contains an unbound `t`; the sharp value is `y₀ T + 2 x₀ e^{T-2}`. Refuted and repaired in `Papers.arxiv_2503_07134.twoSector_l282_objective_erratum`.
2. **Global Arrow Hamiltonian on `ℝ` vs. `ℝ_{>0}` (`1-4-Arrow.tex:120-122, 130, 140-143`, `arXiv:2503.07134v1`)**: In `BeispielLinInv` and `Beispiel2Sektoren`, the maximized Hamiltonians fail global concavity on `ℝ` / `ℝ²` and require positivity of capital; additionally `1-4-Arrow.tex:130` omits the second adjoint component `q`. Formalized in `Papers.arxiv_2503_07134.linInv_arrow_l120_l122_hamiltonian_erratum` and `Papers.arxiv_2503_07134.twoSector_arrow_l130_l140_hamiltonian_erratum`.
3. **Zero-salvage advertising control range (`1-6-Werbestrategien.tex:61`, `arXiv:2503.07134v1`)**: The text states `u_*(t) ∈ [0, 1)`, which fails whenever `ψ(0) < μ'(1)`. Refuted with an explicit globally optimal witness and sharp range `[0, u_*(0)]` in `Papers.arxiv_2503_07134.advertisingZeroScrap_l61_erratum`.
4. **Capitalism game cooperative terminal control (`1-7-Kapitalismusspiel.tex:185`, `arXiv:2503.07134v1`)**: On `[T - 1, T]`, the optimal cooperative control is `w_*(t) = 0` rather than `w_*(t) = b` (and `0 ∉ [T - 1, T]` for `T > 1/(1-b)`). Refuted and repaired in `Papers.arxiv_2503_07134.capCoop_l185_terminal_control_erratum`.
5. **Hybrid multiprocess switching inequalities and Hamiltonian (`2-2-PMP.tex:100, 103`, `arXiv:2503.07134v1`)**: Line 100 omits `+ 1` in the Hamiltonian display, and line 103 transposes `p(t) < 1` and `p(t) > 1` for `u_* = 1` vs `u_* = 0`. Refuted and repaired in `Papers.arxiv_2503_07134.hybridControl_switching_erratum_2_2_pmp`.
6. **Literal infinite-horizon PMP (`SatzPMPUHA`, `3-2-PMP.tex:46-69`, `arXiv:2503.07134v1`)**: As acknowledged in the remark at `3-2-PMP.tex:72-77`, strip-plus-limit regularity alone does not imply global existence or uniform convergence of needle-varied trajectories on `[0, ∞)`. Refuted in `Papers.arxiv_2503_07134.satzPMPUHA_counterexample` and repaired in `InfiniteHorizonPMP.lean` (`infinite_horizon_pmp_of_needle`, `infinite_horizon_pmp_uniform_L1`).
7. **Fishery game asymptotic limit (`3-3-Fischerei.tex:77`, `arXiv:2503.07134v1`)**: The right-hand equality omits `/ r` on `(α - 1 / (c₁ + c₂))`, failing for `r ≠ 1`. Refuted and repaired in `Papers.arxiv_2503_07134.fisheryDockner_limit_erratum_3_3_77`.
8. **Regulator concavity terminology (`3-4-Arrow.tex:59, 66`, `arXiv:2503.07134v1`)**: The text writes `"konvex"` where concavity holds under the maximization sign convention (`Papers.arxiv_2503_07134.regulator_hamiltonian_concaveOn`).
9. **Delayed investment adjoint shift and state branch (`4-2-PMP.tex:154, 168`, `arXiv:2503.07134v1`)**: Line 154 claims `p(t + 1) > 2` on `[0, T - 2)`, which fails on `(max(0, T - 3), T - 2)` where `p(t + 1) = T - (t + 1) < 2` (the sharp bounds on `[0, T - 2)` are `p(t) > 2` and `p(t + 1) > 1`), and line 168 prints `2 K₀ + K₀(t - 2) + (1/2) K₀ ((t - 1)² - 1)` on `[2, 3)` instead of `2 K₀ + K₀(t - 2) + (1/2) K₀ (t - 2)²` (on `[2, min(3, T - 1)]` for `T > 3`). Both are refuted and sharply repaired in `Papers.arxiv_2503_07134.invDelay_l154_adjoint_shift_erratum` and `Papers.arxiv_2503_07134.invDelay_l168_claimed_state_erratum`.
10. **Literal retarded Arrow sufficiency (`4-4-Arrow.tex:14-25`, `arXiv:2503.07134v1`)**: The coupled PMP maximum condition (`SatzRetPMP3`) together with concavity of the unshifted maximized Hamiltonian `ℋ^Z(t, x, y, p(t)) = sup_{u, v ∈ U} H^Z(t, x, y, u, v, p(t))` does not imply joint maximization `H^Z[t] = ℋ^Z[t]` (`4-4-Arrow.tex:90-91`) or strong local optimality when `u(t)` and `u(t - Δ)` appear jointly. Refuted in `Papers.arxiv_2503_07134.retarded_arrow_counterexample` and repaired in `RetardedArrow.lean` via explicit joint maximization (`retarded_arrow_sufficient_of_joint_max`) or separable dynamics/cost with concavity of the shifted coupled Hamiltonian (`retarded_arrow_sufficient_coupled`, `retarded_arrow_sufficient_coupled_on`).
11. **Volterra admissibility state space (`5-2-PMP.tex:8, 14`, `arXiv:2503.07134v1`)**: The problem formulation assumes `x ∈ PC₁([t₀, t₁], ℝⁿ)` while strip regularity `𝒜^ℐ_Lip` requires only joint continuity of `φ(t, s, x, u)` without `∂_t φ`. Admissible trajectories under `𝒜^ℐ_Lip` need not lie in `PC₁([t₀, t₁], ℝⁿ)` (`Papers.arxiv_2503_07134.volterra_pc1_admissibility_counterexample`), and both literal `SatzPMPeinfachIGL2` and `SatzPMPeinfachIGL` fail over `PC₁`-admissible trajectories even when `(x_*, u_*) ∈ PC₁ × PC` (`Papers.arxiv_2503_07134.volterra_pc1_pmp_counterexample`). Thus `VolterraControlProblem.IsAdmissible` uses `ContinuousOn x (Icc t₀ t₁)` (bridged from `TauCeti.IsPiecewiseC1On` by `VolterraControlProblem.IsAdmissible.of_isPiecewiseC1On`).
12. **Volterra advertising adjoint equation sign (`5-7-Werbestrategien.tex:24`, `arXiv:2503.07134v1`)**: Equation `(WerbungIGL5)` prints `+ π e^{-ϱ t}` instead of `- π e^{-ϱ t}` (and `q'(s)` on the left-hand side); line 67 uses the true `- π e^{-ϱ t}` sign. Refuted in `Papers.arxiv_2503_07134.volterraAdvertising_l24_adjoint_sign_erratum` and proved with the true sign in `VolterraAdvertising.lean`.
13. **Volterra continuation interiority (`LemmaDGLFortsetzung`, `II-Differentialgleichung.tex:289-306`, `arXiv:2503.07134v1`)**: The remark on naive restart (`II-Differentialgleichung.tex:289-294`) is formalized in `Papers.arxiv_2503_07134.lemmaDGLFortsetzung_counterexample`, and endpoint-only interiority `(t₁, t₁, x(t₁)) ∈ interior R` in `LemmaDGLFortsetzung` (`II-Differentialgleichung.tex:296-306`) is refuted for `t`-dependent strips in `Papers.arxiv_2503_07134.lemmaDGLFortsetzung_interior_at_endpoint_counterexample` and repaired in `VolterraExistence.lean` and `VolterraGlobal.lean`.
14. **Volterra Fréchet operator formula (`LemmaDGLDifferenzierbarkeit`, `II-Differentialgleichung.tex:434, 438`, `arXiv:2503.07134v1`)**: Displays `x(t₀) - ∫ φ` and `∫ φ_x y` rather than the identity-minus-integral operator `x(t) - ∫ φ` and derivative `y(t) - ∫ φ_x y` used in `SatzDGLDifferenzierbarkeit` (lines 482, 485). Refuted in `Papers.arxiv_2503_07134.lemmaDGLDifferenzierbarkeit_counterexample` and repaired in `VolterraDifferentiability.lean`.
15. **Real-valued supremum Hamiltonians in Arrow sufficiency (`1-4-Arrow.tex`, `2-4-Arrow.tex`, `3-4-Arrow.tex`, `4-4-Arrow.tex`, `5-6-Arrow.tex`, `arXiv:2503.07134v1`)**: Because Lean's `sSup` on `ℝ` totalizes unbounded-above sets to `0`, the Arrow sufficiency theorems (`arrow_sufficient_condition`, `arrow_sufficient_condition_global`, `multiprocess_arrow_sufficient_condition`, `infinite_horizon_arrow_sufficient`, `infinite_horizon_arrow_sufficient_global`, `retarded_arrow_sufficient_of_joint_max`, `retarded_arrow_sufficient_coupled_on`, `retarded_arrow_sufficient_coupled`, `volterra_arrow_sufficient_stieltjes`, `volterra_arrow_sufficient`, and `volterra_arrow_sufficient_global`) include explicit `BddAbove` hypotheses on the Pontryagin function over the control set on the spatial tube/domain so that `sSup` agrees with the finite real supremum assumed in the source.
16. **Bochner totalization guard in `BeispielInvestmentUH` (`3-1-Vorbereitungen.tex:15-29`, `arXiv:2503.07134v1`)**: Because Lean's Bochner integral on `ℝ` totalizes non-integrable functions to `0`, `Papers.arxiv_2503_07134.investmentLimit_isGlobalMin_integral` explicitly assumes `IntegrableOn` on the competing discounted integrand, and `Papers.arxiv_2503_07134.investmentLimit_isGlobalMin_lintegral` provides the unconditional `ENNReal` (`∫⁻`) comparison.
17. **Improper-integral convergence guard in infinite-horizon objectives (`3-0-UnendlicherHorizont.tex`, `3-2-PMP.tex`, `3-4-Arrow.tex`, `arXiv:2503.07134v1`)**: Because `Filter.limUnder atTop` on `ℝ` totalizes non-convergent improper integrals to `0`, `InfiniteHorizonControlProblem.IsStrongLocalMin` and the infinite-horizon Arrow sufficiency theorems use `InfiniteHorizonControlProblem.HasObjective` to explicitly require convergence of `∫_0^T e^{-ϱ t} f(t, x(t), u(t)) dt` as `T → ∞`.
