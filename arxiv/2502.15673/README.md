# Formalization of `arXiv:2502.15673`: Blow-Up Rate of Solution to Generalised Blasius Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of:

> **Guillaume Blanc and Alice Contat**, *Blow-up rate of solution to generalised Blasius equation*,
> `arXiv:2502.15673` (`blasiusVbis.tex`).

## Formalization Notes

All formalizable theorems, propositions, claims, corollaries, and named equations in
`blasiusVbis.tex` hold verbatim. Four minor typographical slips strictly inside source proof
prose are handled directly in the Lean proofs:
- line 225 (`sec:poisson`): fire speed `1/2` gives `B_{‖·‖₁}(z, ε / 2) ⊆ B` rather than
  `B_{‖·‖₁}(z, ε) ⊆ B` (`ball_half_subset_eventuallyBurned_of_mem_burnedByTime`, multiplying the
  covering bound by `2^d`);
- line 750 (`prop:lessbasic`): dummy summation variable `w_i(s)` for `w_j(s)`;
- line 832 (`prop:hofbauer`): `\delta` for `\delta_i`;
- line 870 (Jansen's theorem): `w_i(t)` for `w_i(t_n)`.

## Source & Attribution

- **Title**: *Blow-up rate of solution to generalised Blasius equation*
- **Author(s)**: Guillaume Blanc, Alice Contat
- **Copyright**: Copyright © 2025 Guillaume Blanc, Alice Contat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15673 (`arXiv:2502.15673v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv-2502.15673/BlasiusCauchy.lean`](Papers/arxiv_2502_15673/BlasiusCauchy.lean) (`1,084` LOC):
  Generalized Blasius Cauchy problem `y^(d+1) = y * y^(d)` (`eq:cauchy`), companion vector
  fields `ODE.blasiusVF` and `ODE.blasiusXVF`, local Lipschitz continuity and uniqueness,
  Cauchy–Lipschitz global-or-finite-blow-up dichotomy, explicit `d = 1` solution
  `√2 * tan(t / √2)`, absolute monotonicity (`prop:absmon`), exponential integration-by-parts
  identity `ODE.integral_blasius_ibp`, and primitive ODE `x^(d+1) = exp x` (`eq:cauchyx`).
- [`Papers/arxiv-2502.15673/BlasiusBlowup.lean`](Papers/arxiv_2502_15673/BlasiusBlowup.lean) (`783` LOC):
  Finite-time blow-up (`prop:blowup`) for all `d ≥ 1`, upper rate `limsup ≤ d + 1`, and rough
  blow-up bounds near `T⁻` (`prop:roughbounds`).
- [`Papers/arxiv-2502.15673/LotkaVolterra.lean`](Papers/arxiv_2502_15673/LotkaVolterra.lean) (`1,488` LOC):
  Generalized Blasius Lotka–Volterra system (`eq:lotkavolterra`), matrix `A = lvMatrix d`,
  equilibrium `w^* = A⁻¹ b` (`lvEqPt d`), global forward invariance and uniform bounds
  (`prop:basic`), Goh's Lyapunov theorem (`goh_tendsto_of_posDef`), and the explicit symmetric
  positive-definite certificate (`eq:onemillion`) for all `1 ≤ d ≤ 10`.
- [`Papers/arxiv-2502.15673/Permanence.lean`](Papers/arxiv_2502_15673/Permanence.lean) (`1,104` LOC):
  Compact-box Lipschitz continuous dependence, Hofbauer's average Lyapunov function theorem
  (`prop:hofbauer`), Jansen's permanence theorem, and all-dimension permanence plus Cesàro
  convergence `t⁻¹ ∫_0^t w(s) ds → w^*` (`prop:lessbasic`), with a `d = 11` witness strictly
  beyond Goh's barrier.
- [`Papers/arxiv-2502.15673/Reduction.lean`](Papers/arxiv_2502_15673/Reduction.lean) (`864` LOC):
  Section 3 reduction via ratio variables `blasiusU0` / `blasiusU` (`claim:1`, `eq:systemu`),
  exponential time change `blasiusPhi` (`claim:2`, `eq:systemv`, `eq:v0`), Lotka–Volterra time
  change `blasiusPsi` (`claim:3`, `eq:w`, `eq:systemw`), and asymptotic/integral bridge lemmas.
- [`Papers/arxiv-2502.15673/MainTheorem.lean`](Papers/arxiv_2502_15673/MainTheorem.lean) (`543` LOC):
  Section 3 climax (`prop:climax`), strong blow-up rate `eq:goalstrong` for `1 ≤ d ≤ 10`, general-`d`
  `Θ((T - t)^{-(i+1)})` bounds, mean time-change limit (`eq:meanchi`), logarithmic integral rate
  `eq:goal`, and the unconditional main theorem (`thm:main`) with `d = 1` and `d = 11` witnesses.
- [`Papers/arxiv-2502.15673/PoissonianBurning.lean`](Papers/arxiv_2502_15673/PoissonianBurning.lean) (`869` LOC):
  Canonical `ℓ¹` Lebesgue measure `ProbabilityTheory.l1Volume` on `PiLp 1 (fun _ : Fin d ↦ ℝ)`
  and exact closed-ball volume `(2^d / d!) * r^d`, space–time Poisson intensity
  `ProbabilityTheory.burningIntensity d T y` (`dx ⊗ y^(d)(t) dt`), exact point non-coverage and
  intensity compensation, sub-polynomial decay (`eq:goalweak`), finite `ℓ¹`-ball cover, and
  Corollary `cor:probabilistic` with joint `(burningIntensity d T y).poissonLaw` witnesses.
- [`Papers/arxiv-2502.15673.lean`](Papers/arxiv_2502_15673/): umbrella re-export.

## Source Correspondence

| Source Item (`blasiusVbis.tex`) | Lean Declaration(s) |
|---|---|
| `eq:cauchy` & dichotomy (lines 51–58) | `ODE.IsBlasiusSolIco`, `ODE.IsBlasiusSolGlobal`, `ODE.IsMaximalBlasiusSol`, `ODE.exists_isBlasiusSolGlobal_or_isMaximalBlasiusSol` |
| `d = 1` explicit solution (lines 59–62) | `ODE.blasiusSolOne`, `ODE.isMaximalBlasiusSol_one`, `ODE.tendsto_blasiusSolOne_mul_sub`, `ODE.isEquivalent_blasiusSolOne` |
| `thm:main` (lines 91–106, `eq:goalstrong`, `eq:goal`) | `ODE.IsMaximalBlasiusSol.main`, `ODE.thm_main`, `ODE.IsMaximalBlasiusSol.isEquivalent_iteratedDeriv_of_le_ten`, `ODE.IsMaximalBlasiusSol.theta_iteratedDeriv`, `ODE.IsMaximalBlasiusSol.isEquivalent_integral` |
| Intensity compensation (lines 112–144, 155–158) | `ProbabilityTheory.l1Volume_closedBall`, `ProbabilityTheory.burningIntensity_hittingLocus_burningGrainAt`, `ProbabilityTheory.prob_notMem_burnedByTime`, `ProbabilityTheory.iteratedDerivWithin_mul_probReal_notMem_burnedByTime` |
| `cor:probabilistic` (lines 150–153) & `sec:poisson` (`eq:goalweak`, lines 209–246) | `ProbabilityTheory.iUnion_burnedByTime_eq_eventuallyBurned`, `ProbabilityTheory.exists_tendsto_zero_exp_neg_integral_eq_rpow`, `ProbabilityTheory.ae_eventuallyBurned_eq_univ`, `ProbabilityTheory.ae_iUnion_burnedByTime_eq_univ` |
| `prop:absmon` (lines 261–289) | `ODE.IsBlasiusSolIco.iteratedDerivWithin_nonneg_of_lt`, `ODE.IsBlasiusSolIco.one_le_iteratedDerivWithin_last`, `ODE.IsBlasiusSolIco.strictMonoOn_iteratedDerivWithin` |
| `eq:cauchyx` (lines 298–308) | `ODE.IsBlasiusXSolIco`, `ODE.IsBlasiusSolIco.to_isBlasiusXSolIco`, `ODE.IsBlasiusXSolIco.to_isBlasiusSolIco` |
| `prop:blowup` (lines 310–349) | `ODE.not_exists_isBlasiusSolGlobal`, `ODE.exists_isMaximalBlasiusSol`, `ODE.blasiusBlowup_limsup_le` |
| `prop:roughbounds` (lines 355–400) | `ODE.IsMaximalBlasiusSol.tendsto_iteratedDeriv_atTop`, `ODE.IsMaximalBlasiusSol.two_le_liminf_mul_sub`, `ODE.IsMaximalBlasiusSol.limsup_ratio_le_one`, `ODE.IsMaximalBlasiusSol.exists_uniform_bound_on_Ico` |
| `claim:1` / `eq:systemu` (lines 411–427) | `ODE.blasiusU0`, `ODE.blasiusU`, `ODE.claim1_blasiusU` |
| `claim:2` / `eq:systemv` / `eq:v0` (lines 428–463) | `ODE.blasiusPhi`, `ODE.blasiusV0`, `ODE.blasiusV`, `ODE.claim2_blasiusV` |
| `claim:3` / `eq:w` / `eq:systemw` (lines 465–489) | `ODE.blasiusPsiInv`, `ODE.blasiusPsi`, `ODE.blasiusW`, `ODE.claim3_blasiusW` |
| `prop:climax` & `eq:meanchi` (lines 494–555) | `ODE.IsMaximalBlasiusSol.prop_climax`, `ODE.IsMaximalBlasiusSol.tendsto_blasiusPsi_div` |
| `eq:lotkavolterra` & `prop:basic` (lines 559–614) | `ODE.lvField`, `ODE.lvPosOrthant`, `ODE.prop_basic` |
| `A`, `b`, `w^*`, Goh's theorem & `eq:onemillion` (lines 174–182, 617–714, 769–795) | `ODE.lvMatrix_inv_mulVec_lvVec`, `ODE.goh_tendsto_of_posDef`, `ODE.lam10`, `ODE.lvWeightedSym_le_ten_posDef`, `ODE.lv_tendsto_eqPt_of_le_ten` |
| `prop:lessbasic` (lines 655–756) | `ODE.prop_lessbasic_permanence`, `ODE.prop_lessbasic_cesaro`, `ODE.prop_lessbasic` |
| `prop:hofbauer` & Jansen's theorem (lines 799–914) | `ODE.lv_hofbauer_permanence`, `ODE.lv_jansen_permanence` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2502_15673'
```
