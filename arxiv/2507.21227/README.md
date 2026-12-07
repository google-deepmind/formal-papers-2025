# Elastic Rigid Rod in an Expanding Universe (`arXiv:2507.21227v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Simão Correia, José Natário, and Jorge Drumond Silva,
> *"Elastic rigid rod in an expanding universe"*,
> [`arXiv:2507.21227v1`](https://arxiv.org/abs/2507.21227) (`gr-qc`, 2025).

Compiled source file: `Expanding_rod.tex` (1,126 compiled lines, with Figures 1–4 inspected from `Domain.eps.png`, `Pen_dS.eps.png`, `Domain2.eps.png`, `Domain3.eps.png`). All declarations live in `namespace Papers.arxiv_2507_21227` and are re-exported by [`Papers/arxiv-2507.21227.lean`](Papers/arxiv_2507_21227/).

## Formalization Notes

The notes below record mathematical statement and proof discrepancies identified in the compiled LaTeX source `Expanding_rod.tex` of Simão Correia, José Natário, and Jorge Drumond Silva, *"Elastic rigid rod in an expanding universe"* (`arXiv:2507.21227v1`). Each discrepancy is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with an explicit counterexample or disproof theorem satisfying all standing hypotheses, alongside the adjusted formulations used in the main development.

1. **Appendix B, Theorem B.1 (`Expanding_rod.tex:855-857`): `C²` Regularity at `τ = 0` for the Dirichlet IBVP (Eq. (16))**
   - *Source statement*: Theorem B.1 asserts that both the free-endpoint Dirichlet IBVP (Eq. (16)) and the tethered-galaxy Robin IBVP (Eq. (82)) admit unique globally `C²` classical solutions on `[0, T) × [0, 1]`.
   - *Discrepancy*: For the Dirichlet IBVP (Eq. (16): `u(0, λ) = u̇(0, λ) = 0`, `u(τ, 0) = u(τ, 1) = 0`), any `C²` solution on `[0, T) × [0, 1]` satisfies `ü(0, 0) = ü(0, 1) = 0` and `u''(0, 0) = u''(0, 1) = 0`, so evaluating the PDE `-ü + u'' = K e^{-2u}` at `(0, 0)` and `(0, 1)` forces the corner compatibility condition `K(0, 0) = K(0, 1) = 0` (`Papers.arxiv_2507_21227.corner_curvature_zero_of_isC2SolutionIBVP` in [`CharacteristicRegularityC2.lean`](Papers/arxiv_2507_21227/CharacteristicRegularityC2.lean)). Smooth curvature profiles used throughout Sections 3–4 (in particular constant positive curvature `K ≡ 1`) violate `K(0, 0) = K(0, 1) = 0`.
   - *Disproof theorem*: `Papers.arxiv_2507_21227.not_exists_isC2SolutionIBVP_const_one` in [`MaximalSolution.lean`](Papers/arxiv_2507_21227/MaximalSolution.lean) proves `¬ ∃ (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ), IsC2SolutionIBVP (fun _ ↦ 1) T u`.
   - *Repairs and standing witnesses*:
     - Maximal existence, uniqueness, and the `L^∞` blow-up alternative hold unconditionally for all continuous `K` on `[0, ∞) × [0, 1]` in the `C¹` characteristic formulation `IsSolutionIBVP` (`Papers.arxiv_2507_21227.exists_isMaximalSolutionIBVP`, `isMaximalSolutionIBVP_blowup_alternative` in [`MaximalSolutionIBVP.lean`](Papers/arxiv_2507_21227/MaximalSolutionIBVP.lean)), including the witness `K ≡ 1` (`Papers.arxiv_2507_21227.exists_isSolutionIBVP_const_one` in [`MaximalSolution.lean`](Papers/arxiv_2507_21227/MaximalSolution.lean)).
     - Whenever `K ∈ C¹` satisfies `K(0, 0) = K(0, 1) = 0`, every `C¹` characteristic solution upgrades to a `C²` classical solution (`Papers.arxiv_2507_21227.isC2SolutionIBVP_of_isSolutionIBVP`, `exists_isMaximal_isC2SolutionIBVP_of_corner_zero`).
     - For Eq. (82), zero initial data already satisfies second-order Robin compatibility (`compatSecondOrder_robin_zero`), so global `C²` maximal existence holds without extra hypotheses (`Papers.arxiv_2507_21227.exists_isMaximalSolutionIBVP2` in [`MaximalSolutionIBVP2.lean`](Papers/arxiv_2507_21227/MaximalSolutionIBVP2.lean)).

2. **Section 4, Proof of Theorem 4.1 (`Expanding_rod.tex:611`): Invalid `(t + 6t³, t, 3t)` Parameter Choice**
   - *Source statement*: To realize `0 < K < π²` and the comparison inequalities `SatisfiesXYZSystem x y z` (which reduce to `x < y(1 - x²/2 + y²/2 + z²/2) + O(r⁴)` as written in `Expanding_rod.tex:603`, Eq. (73), since `x < y + E + O(r⁴)`), `Expanding_rod.tex:611` selects `(x, y, z) = (t + 6t³, t, 3t)` for small `t > 0`.
   - *Discrepancy*: Expanding `E(x, y, z) = sin y (cosh z / cos x - cos y / cos² x)` around `0` yields `y(-x²/2 + y²/2 + z²/2) + O(r⁵)`. For `(x, y, z) = (t + 6t³, t, 3t)`, we have `E(t + 6t³, t, 3t) = (9/2)t³ + O(t⁵) < 6t³`, so `x - y - E(x, y, z) = (3/2)t³ + O(t⁵) > 0` for all sufficiently small `t > 0`. This reverses the inequality `x - y - E < 0` required for `√K = π + 2(x - y - E) < π` (`K < π²`).
   - *Disproof theorem*: `Papers.arxiv_2507_21227.not_eventually_6t3_satisfiesXYZ` in [`ConstantCurvature.lean`](Papers/arxiv_2507_21227/ConstantCurvature.lean) proves `¬ ∃ t₀ > 0, ∀ t ∈ Set.Ioo 0 t₀, SatisfiesXYZSystem (t + 6 * t ^ 3) t (3 * t)`.
   - *Repair and witness*: Choosing any coefficient strictly between `10/3` and `9/2`—specifically `(x, y, z) = (t + 4t³, t, 3t)`—satisfies the full nonlinear inequality system `SatisfiesXYZSystem`, verified explicitly at `t = 1/50` in `Papers.arxiv_2507_21227.satisfiesXYZ_4t3_at_one_div_fifty`, yielding the constant-curvature blow-up parameters `exists_constantCurvature_blowup_params` and the complete Section 4 theorems `exists_constantCurvature_lt_pi_sq_blowup` and `exists_constantCurvature_lt_pi_sq_blowup_sol` in [`ConstantCurvature.lean`](Papers/arxiv_2507_21227/ConstantCurvature.lean).

3. **Section 4, Remark 4.3 (`Expanding_rod.tex:631-641`): Steady-State Decomposition at Resonance `K = π²/2` for Eq. (75)**
   - *Source statement*: Remark 4.3 writes the solution of the linearized Klein–Gordon IBVP Eq. (75) (`-ü + u'' = K(1 - 2u)`, zero initial and Dirichlet boundary data) as `u(τ, λ) = u₀(λ) + ∑_{n=1}^{+∞} c_n(τ) sin(nπλ)` with `u₀'' + 2Ku₀ = K`, `u₀(0) = u₀(1) = 0` and `c̈_n + (n²π² - 2K)c_n = 0`, before concluding boundedness for `K < π²/2` and unboundedness for `K ≥ π²/2`.
   - *Discrepancy*: At the first Dirichlet resonance `K = π²/2` (and more generally at `K = (2k+1)² π² / 2`), multiplying `u₀'' + π² u₀ = π²/2` by `sin(πλ)` and integrating by parts over `[0, 1]` yields `0 = π` (or `0 = 2π` with the factor of `2` from the normalized sine projection), so no `C²` steady-state solution `u₀` exists with `u₀(0) = u₀(1) = 0`. Instead, the first mode solves `A₁'' = -2π`, growing quadratically as `-π τ² sin(πλ)`.
   - *Disproof theorem*: `Papers.arxiv_2507_21227.no_steady_state_at_half_pi_sq` in [`LinearizedKleinGordon.lean`](Papers/arxiv_2507_21227/LinearizedKleinGordon.lean) proves the nonexistence of any `C²` steady state `u₀` on `[0, 1]` solving `u₀'' + π² u₀ = π²/2` with `u₀(0) = u₀(1) = 0`.
   - *Repair and witness*: Formalizing the full forced modal Fourier sine series `kgSeries` (`Papers.arxiv_2507_21227.kgSeries_modal_kleinGordon`) recovers the steady-state plus oscillatory separation for `K < π²/2` (`kgSeries_eq_steady_add_oscillatory`, `kgSteadyState_ode`, `kgOscCoeff_ode`), captures the resonant quadratic growth at `K = π²/2` (`kgModeCoeff_of_even_zero`, `kgSeries_unbdd_of_half_pi_sq_le`), and establishes the sharp boundedness dichotomy across all `K ∈ ℝ` (`kgSeries_bounded_iff` in [`LinearizedKleinGordon.lean`](Papers/arxiv_2507_21227/LinearizedKleinGordon.lean)).

4. **Section 5, Proof of Theorem 5.1 (`Expanding_rod.tex:718`): Squared `L^∞` Exponent Typo for `K ≤ 0`**
   - *Source statement*: In the `K ≤ 0` branch of the proof of Theorem 5.1, `Expanding_rod.tex:718` displays `‖u‖²_{L^∞} ≤ H(0)/(4σ) + H(0)^{1/2}`.
   - *Discrepancy*: Line 714 immediately above proves the unsquared estimate `‖u‖_{L^∞} ≤ (H(0) + ∫_0^1 K e^{-2u} dλ)/(4σ) + (H(0) + ∫_0^1 K e^{-2u} dλ)^{1/2}`. For `K ≤ 0`, this implies `‖u‖_{L^∞} ≤ H(0)/(4σ) + H(0)^{1/2}`, whereas the squared left-hand side `‖u‖²_{L^∞}` can strictly exceed `H(0)/(4σ) + H(0)^{1/2}`.
   - *Disproof theorem*: `Papers.arxiv_2507_21227.tetheredGalaxy_l718_counterexample` in [`TetheredGalaxy.lean`](Papers/arxiv_2507_21227/TetheredGalaxy.lean) constructs an explicit witness (`σ = 10000`, constant `K ≡ -10000 ≤ 0`, `IsTimeMonotoneCurvature K`, maximal solution `IsMaximalSolutionIBVP2 σ K ⊤ u`, evaluated at `τ = 1/2`) where `u(τ, λ) = log(cosh(100 τ))` on `cauchyDevInit`, yielding `‖u(1/2, ·)‖²_{L^∞} > 2401` while `H_σ(0)/(4σ) + √(H_σ(0)) = 5/4 + √50000 < 227`.
   - *Repair*: Theorem 5.1 holds as stated using the unsquared linear bound `spatialSupNorm u τ ≤ H_σ(0)/(4σ) + √(H_σ(0))` proved in `Papers.arxiv_2507_21227.tetheredGalaxy_global_of_nonpos` and `exists_global_tetheredGalaxy_of_nonpos` in [`TetheredGalaxy.lean`](Papers/arxiv_2507_21227/TetheredGalaxy.lean).

For minor typographical conventions in Appendix A (`Expanding_rod.tex:798, 821`, omitting the leading minus sign in `ds² = (ω⁰)² + (ω¹)²` while computing throughout with `-(ω⁰)² + (ω¹)²`), see [`README.md`](README.md).

## Source & Attribution

- **Title**: *Elastic rigid rod in an expanding universe*
- **Author(s)**: Simão Correia, José Natário, Jorge Drumond Silva
- **Copyright**: Copyright © 2025 Simão Correia, José Natário, Jorge Drumond Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.21227 (`arXiv:2507.21227v1`); arXiv gr-qc (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axioms**: Every module compiles with zero `sorry`s under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, external literature megatheorems, or open-conjecture hypotheses are used.
- **Scope**: Formalizes all compiled mathematical definitions, constructions, lemmas, theorems, geometric calculations, and explicit analytical remarks across Sections 1–5 and Appendices A–B of `Expanding_rod.tex` (including the characteristic domains illustrated in Figures 1–4), together with end-to-end joint FLRW witnesses (shifted Einstein–de Sitter `a(t) = (1 + t)^{2/3}` and de Sitter `a(t) = e^{Ht}`).
- **Source Notes and Repairs**: Four local mathematical discrepancies in `Expanding_rod.tex` are formally disproved on genuine carriers under all standing assumptions and repaired so that all downstream results hold in full (see `## Formalization Notes`):
  1. **Appendix B, Theorem B.1 (`Expanding_rod.tex:855-857`)**: Global `C²` regularity up to `τ = 0` for the Dirichlet IBVP (Eq. (16)) requires corner compatibility `K(0, 0) = K(0, 1) = 0` (`not_exists_isC2SolutionIBVP_const_one` disproves `C²` existence for `K ≡ 1`). Maximal existence, uniqueness, and the `L^∞` blow-up alternative hold unconditionally in `C¹` characteristic form (`exists_isMaximalSolutionIBVP`, `isMaximalSolutionIBVP_blowup_alternative`), upgrading to `C²` when `K(0, 0) = K(0, 1) = 0` (`isC2SolutionIBVP_of_isSolutionIBVP`).
  2. **Section 4, Proof of Theorem 4.1 (`Expanding_rod.tex:611`)**: The ansatz `(x, y, z) = (t + 6t³, t, 3t)` yields `K > π²` rather than `K < π²` (`not_eventually_6t3_satisfiesXYZ`). Replacing `6t³` by `4t³` at `t = 1/50` (`satisfiesXYZ_4t3_at_one_div_fifty`) yields the full blow-up theorem for some constant `0 < K < π²` (`exists_constantCurvature_lt_pi_sq_blowup`).
  3. **Section 4, Remark 4.3 (`Expanding_rod.tex:631-641`)**: For the linearized Klein–Gordon IBVP Eq. (75), the steady-state equation `u₀'' + 2Ku₀ = K` with `u₀(0) = u₀(1) = 0` has no `C²` solution at `K = π²/2` (`no_steady_state_at_half_pi_sq`). The exact modal Fourier sine series `kgSeries` yields the steady-state plus oscillatory decomposition for `K < π²/2` (`kgSeries_eq_steady_add_oscillatory`), quadratic resonant growth at `K = π²/2`, and the sharp boundedness dichotomy (`kgSeries_bounded_iff`).
  4. **Section 5, Proof of Theorem 5.1 (`Expanding_rod.tex:718`)**: The intermediate display for `K ≤ 0` writes `‖u‖²_{L^∞} ≤ H(0)/(4σ) + H(0)^{1/2}` (`tetheredGalaxy_l718_counterexample` for `σ = 10000`, `K ≡ -10000` at `τ = 1/2`), whereas the unsquared inequality from line 714 holds and suffices to prove Theorem 5.1 (`tetheredGalaxy_global_of_nonpos`).
- **Typographical and Empirical Remarks**:
  - Appendix A (`Expanding_rod.tex:798, 821`) omits the leading minus sign on `(ω⁰)²` when writing `ds² = (ω⁰)² + (ω¹)²`, whereas Eq. (3), Eq. (12), and the Cartan structure derivations (`Expanding_rod.tex:803-848`) compute with the Lorentzian metric `ds² = -(ω⁰)² + (ω¹)²`. The formalization uses the Lorentzian metrics `flrw2DMetric` and `conformalRodMetric`.
  - Section 4, Remark (`Expanding_rod.tex:616-618`) records numerical observations (`K ≳ 1.5`, blow-up in `ℬ` for `K ≳ 4.4`) and is an empirical numerical comment rather than a mathematical theorem.

## Source-to-Lean Correspondence

| Paper Item (`Expanding_rod.tex`) | Formal Declarations (`Papers.arxiv_2507_21227`) | Module |
|:--- |:--- |:--- |
| Section 1 (L126–150): FLRW models, Eq. (2), `Λ ≥ 0`, `K̇ ≥ 0`, `K → Λ/3` | `IsFLRWScaleFactor`, `flrwCurvature`, `flrw_density_const`, `flrw_cosmological_const_nonneg`, `flrw_curvature_monotone`, `flrw_curvature_deriv_nonneg`, `flrw_curvature_tendsto`, `deSitterScaleFactor`, `einsteinDeSitterScaleFactor` | `CosmologyEMT.lean` |
| Section 2 (L156–199): rigid elastic rod `μ, p`, Eq. (10), `∇·T = 0 ↔ □_g λ = 0`, harmonic coordinates Eq. (12) | `rodEnergyDensity`, `rodPressure`, `deriv_rodPressure_div_deriv_rodEnergyDensity`, `perfectFluidEMT`, `rodScalarEMTBilin`, `perfectFluidEMT_eq_rodScalarEMTBilin`, `divBilin_rodScalarEMTBilin`, `divBilin_rodScalarEMTBilin_eq_zero_iff_of_spacelike` | `CosmologyEMT.lean`, `RodMetricGeometry.lean` |
| Appendix A (L794–849): Cartan moving frames, `K = ä/a`, `K = e^{2u}(-ü + u'')`, `∇_{E₀} E₀ = -u' e^u E₁` | `flrw2DMetric`, `flrw2DFrame`, `connectionForm_flrw2DFrame`, `mextDeriv_connectionForm_flrw2DFrame`, `sectionalCurvature_flrw2DMetric_eq_flrwCurvature`, `conformalRodMetric`, `conformalRodFrame`, `connectionForm_conformalRodFrame`, `sectionalCurvature_conformalRodMetric_eq_iff_pde`, `rodProperAccel_eq` | `FLRWMetricGeometry.lean`, `RodMetricGeometry.lean` |
| Appendix B (L851–1048): Theorem B.1 (Eq. (16), Eq. (82)) and local/maximal characteristic existence, uniqueness, blow-up alternative, `C²` compatibility | `charOp`, `localFixedPoint`, `fixedPoint_unique`, `contDiffOn_one_of_isFixedPt`, `contDiffOn_two_of_isFixedPt`, `exists_isMaximalSolutionIBVP`, `isMaximalSolutionIBVP_blowup_alternative`, `exists_isMaximalSolutionIBVP2`, `isMaximalSolutionIBVP2_blowup_alternative`, `isC2SolutionIBVP_of_isSolutionIBVP`, `not_exists_isC2SolutionIBVP_const_one`, `exists_isSolutionIBVP_const_one` | `CharSpace.lean`, `CharacteristicOperator.lean`, `ContractionFixedPoint.lean`, `CharacteristicUniqueness.lean`, `CharacteristicRegularityC1.lean`, `CharacteristicRegularityC2.lean`, `CharacteristicExtension.lean`, `CharacteristicNullBounds.lean`, `MaximalSolutionIBVP.lean`, `MaximalSolutionIBVP2.lean`, `MaximalSolution.lean` |
| Section 3 (L202–237): IBVP (Eq. (16)), energy `H(τ)`, Eq. (18), `Ḣ ≤ 0` | `IsSolutionIBVP`, `IsC2SolutionIBVP`, `rodEnergy`, `rodEnergy_sub_rodEnergy_eq`, `rodEnergy_antitone`, `rodEnergy_zero_eq` | `Basic.lean`, `EnergyFreeRod.lean`, `FreeRod.lean` |
| Section 3, Theorem 3.1 (L239–256): global existence & boundedness for `K ≤ 0` | `spatialSupNorm_sq_le_rodEnergy_zero_add`, `freeRod_global_of_nonpos`, `exists_global_freeRod_of_nonpos` | `FreeRod.lean` |
| Section 3, Theorem 3.2 (L260–286) & Footnote 2: global existence for `0 ≤ K ≤ κ < e^{-2}` | `freeRod_global_of_lt_exp_neg_two`, `exists_global_freeRod_of_lt_exp_neg_two`, `exp_neg_two_sharpness` | `FreeRod.lean` |
| Section 3, Theorem 3.3 (L292–385) & Figure 1: blow-up before `τ = 1/2` for `K ≥ κ > π²` | `cauchyDevInit`, `picardV`, `picardW`, `characteristic_le_ode_on_cauchyDevOn`, `not_mem_timeInterval_of_ge_pi_sq`, `freeRod_blowup_of_gt_pi_sq`, `exists_blowup_freeRod_of_gt_pi_sq` | `Defs.lean`, `PicardComparison.lean`, `FreeRod.lean` |
| Section 4, Figure 2 (L393–404): de Sitter cosmological horizon `π R < 1 ↔ K > π²` | `deSitterHorizonDiameter_lt_one_iff`, `deSitterHorizonDiameter_flrw_lt_one_iff` | `ConstantCurvatureEstimates.lean` |
| Section 4, Theorem 4.1 (L408–614) & Figures 3–4: blow-up for some constant `0 < K < π²` | `regionB`, `segmentL`, `cauchyDevL`, `eqOn_cauchyDevInit_log_cos`, `nullPlusOn_le_on_regionB`, `le_hyperbolicODE_on_cauchyDevL`, `SatisfiesXYZSystem`, `not_eventually_6t3_satisfiesXYZ`, `satisfiesXYZ_4t3_at_one_div_fifty`, `exists_constantCurvature_lt_pi_sq_blowup`, `exists_constantCurvature_lt_pi_sq_blowup_sol` | `Defs.lean`, `CharacteristicDoD.lean`, `ConstantCurvatureEstimates.lean`, `ConstantCurvature.lean` |
| Section 4, Remark 4.3 & Eq. (75) (L620–642): linearized Klein–Gordon IBVP stability dichotomy | `kgModeCoeff`, `kgSeries`, `kgSeries_modal_kleinGordon`, `kgSteadyState_ode`, `no_steady_state_at_half_pi_sq`, `kgSeries_eq_steady_add_oscillatory`, `kgSeries_bounded_iff` | `LinearizedKleinGordon.lean` |
| Section 5 (L646–685): boundary force balance `∓F = m A`, IBVP (Eq. (82)), modified energy `H(τ)`, `Ḣ ≤ 0` | `tethered_force_balance_left`, `tethered_force_balance_right`, `isSolutionIBVP2_iff_conformalRod_force_balance`, `tetheredEnergy`, `tetheredEnergy_antitone`, `tetheredEnergy_zero_eq` | `Basic.lean`, `EnergyTethered.lean`, `RodMetricGeometry.lean`, `TetheredGalaxy.lean` |
| Section 5, Theorem 5.1 (L687–750): global existence for Eq. (82) (`K ≤ 0` and small `0 ≤ K ≤ κ`) | `tetheredGalaxy_global_of_nonpos`, `exists_global_tetheredGalaxy_of_nonpos`, `tetheredGalaxy_l718_counterexample`, `tetheredSmallCurvatureThreshold`, `tetheredGalaxy_global_of_small_nonneg`, `tetheredGalaxy_global_of_arbitrary_bound` | `TetheredGalaxy.lean` |
| Section 5, Theorem 5.3 (L758–760): blow-up before `τ = 1/2` for Eq. (82) when `K ≥ κ > π²` | `tetheredGalaxy_blowup_of_gt_pi_sq`, `exists_blowup_tetheredGalaxy_of_gt_pi_sq` | `TetheredGalaxy.lean` |
| Section 5, Theorem 5.4 (L764–781): blow-up for Eq. (82) at some constant `0 < K < π²` | `tetheredGalaxy_bdry_left_nonpos`, `tetheredGalaxy_constCurvature_blowup`, `exists_tetheredGalaxy_constCurvature_blowup` | `TetheredGalaxy.lean` |
| Sections 1–5 joint FLRW non-vacuity benchmarks | `shiftedEinsteinDeSitterScaleFactor`, `shiftedEinsteinDeSitter_global_freeRod_and_tetheredGalaxy`, `deSitter_global_freeRod_and_tetheredGalaxy`, `deSitter_blowup_freeRod_and_tetheredGalaxy` | `TetheredGalaxy.lean` |

## Module Architecture

- [`Papers/arxiv-2507.21227.lean`](Papers/arxiv_2507_21227/) — Public re-export module.
- [`Defs.lean`](Papers/arxiv_2507_21227/Defs.lean) — Spatial/time domains, characteristic triangles `𝒟`, `ℬ`, `ℒ`, `𝒟'`, slice derivatives, null operators `L^±`.
- [`Basic.lean`](Papers/arxiv_2507_21227/Basic.lean) — Spatial `L^∞` norm, `BlowsUpAt`, characteristic/classical wave PDEs, `IsSolutionIBVP`, `IsC2SolutionIBVP`, `IsSolutionIBVP2`, energy functionals.
- [`CharSpace.lean`](Papers/arxiv_2507_21227/CharSpace.lean) — Dirichlet/Robin boundary parameterization, compatibility conditions, Banach space `LocalCharSpace τ₀ τ₁`, clamped extensions.
- [`CharacteristicFubini.lean`](Papers/arxiv_2507_21227/CharacteristicFubini.lean) — Characteristic Fubini identities along `λ ± τ = const` on triangles and rectangles.
- [`CharacteristicDoD.lean`](Papers/arxiv_2507_21227/CharacteristicDoD.lean) — Gronwall domain-of-dependence uniqueness on `cauchyDevOn`.
- [`CharacteristicOperator.lean`](Papers/arxiv_2507_21227/CharacteristicOperator.lean) — Boundary reflection traces `uLeft`, `uRight`, `vLeft`, `wRight` and integral operator `charOp`.
- [`ContractionFixedPoint.lean`](Papers/arxiv_2507_21227/ContractionFixedPoint.lean) — Closed-ball invariance, Lipschitz contraction, and Banach fixed point `localFixedPoint`.
- [`CharacteristicUniqueness.lean`](Papers/arxiv_2507_21227/CharacteristicUniqueness.lean) — Slice restrictions and subinterval-splitting uniqueness for fixed points.
- [`CharacteristicRegularityC1.lean`](Papers/arxiv_2507_21227/CharacteristicRegularityC1.lean) — `C¹` potential upgrade (`L⁺u = v`, `L⁻u = w`) and converse fixed-point representation.
- [`EnergyFreeRod.lean`](Papers/arxiv_2507_21227/EnergyFreeRod.lean) — Characteristic energy identity and monotonicity `rodEnergy_antitone` for Eq. (16).
- [`EnergyTethered.lean`](Papers/arxiv_2507_21227/EnergyTethered.lean) — Mixed partials symmetry, tethered energy monotonicity `tetheredEnergy_antitone`, and `L^∞`/`L²` spatial bounds.
- [`CharacteristicRegularityC2.lean`](Papers/arxiv_2507_21227/CharacteristicRegularityC2.lean) — `C²` regularity upgrade under Eq. (116) or corner compatibility, and `K(0, 0) = K(0, 1) = 0`.
- [`CharacteristicExtension.lean`](Papers/arxiv_2507_21227/CharacteristicExtension.lean) — Global strip uniqueness, raw Dirichlet contraction continuation, and `C¹`/`C²` time gluing.
- [`CharacteristicNullBounds.lean`](Papers/arxiv_2507_21227/CharacteristicNullBounds.lean) — Uniform null-derivative bounds and non-blow-up `L^∞` estimates for maximal extension.
- [`MaximalSolutionIBVP.lean`](Papers/arxiv_2507_21227/MaximalSolutionIBVP.lean) — Maximal `C¹` characteristic existence, uniqueness, and blow-up alternative for Eq. (16).
- [`MaximalSolutionIBVP2.lean`](Papers/arxiv_2507_21227/MaximalSolutionIBVP2.lean) — Maximal `C²` classical existence, uniqueness, and blow-up alternative for Eq. (82).
- [`MaximalSolution.lean`](Papers/arxiv_2507_21227/MaximalSolution.lean) — Sharp `C²` corner-compatibility theorem and Appendix B `K ≡ 1` formalization note disproof/repair.
- [`PicardComparison.lean`](Papers/arxiv_2507_21227/PicardComparison.lean) — Monotone Picard iteration `(picardV, picardW)` and ODE comparison on `cauchyDevOn`.
- [`CosmologyEMT.lean`](Papers/arxiv_2507_21227/CosmologyEMT.lean) — FLRW Friedmann equations, de Sitter / Einstein–de Sitter models, and rigid-rod EMT divergence identity.
- [`FLRWMetricGeometry.lean`](Papers/arxiv_2507_21227/FLRWMetricGeometry.lean) — 2D Lorentzian moving frames, Cartan forms, and 2D FLRW sectional curvature `K = ä/a`.
- [`RodMetricGeometry.lean`](Papers/arxiv_2507_21227/RodMetricGeometry.lean) — Conformal rod metric `e^{-2u}(-dτ² + dλ²)`, harmonicity `□_g λ = 0`, curvature-PDE bridge, and `∓F = m A`.
- [`FreeRod.lean`](Papers/arxiv_2507_21227/FreeRod.lean) — Section 3 Theorems 3.1, 3.2, and 3.3.
- [`ConstantCurvatureEstimates.lean`](Papers/arxiv_2507_21227/ConstantCurvatureEstimates.lean) — De Sitter horizon condition, propagation across `ℬ` and `ℒ`, and hyperbolic comparison on `𝒟'`.
- [`ConstantCurvature.lean`](Papers/arxiv_2507_21227/ConstantCurvature.lean) — Section 4 Theorem 4.1, `(t + 6t³, t, 3t)` disproof, and `(t + 4t³, t, 3t)` repair.
- [`LinearizedKleinGordon.lean`](Papers/arxiv_2507_21227/LinearizedKleinGordon.lean) — Remark 4.3 and Eq. (75) Fourier sine series, `K = π²/2` resonance, and boundedness dichotomy.
- [`TetheredGalaxy.lean`](Papers/arxiv_2507_21227/TetheredGalaxy.lean) — Section 5 Theorems 5.1, 5.3, 5.4, line-718 disproof, and joint FLRW benchmarks.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_21227'
lake exe axioms --module 'Papers.arxiv_2507_21227'
```
