# Formalization of *Explosion and implosion of birth-and-death continuous-time random walks* (`arXiv:2511.11076`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Explosion and implosion of birth-and-death continuous-time random walks*
- **Author(s)**: Andrey Pilipenko, Vadym Tkachenko
- **Copyright**: Copyright © 2025 Andrey Pilipenko, Vadym Tkachenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11076 (`arXiv:2511.11076v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, constructions, lemmas, theorems, examples, and remarks in Sections 2–5 of `Pilipenko-Tkachenko-arXiv.tex` (`arXiv:2511.11076`). All theorems and examples are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or megatheorems.

A minor repairable index-shift discrepancy in Remark 5.4 and the proof of Lemma 5.6 (`Pilipenko-Tkachenko-arXiv.tex:491,495,560`, where the upward sum of $\eta_k$ starts at $k = i+1$ rather than $k = i$) is refuted by formal counterexamples under standard Lean axioms (`Papers.arxiv_2511_11076.altConstruction_explosion_shift_ne_dist` and `altConstruction_explosion_shift_ne_dist_example`) and repaired cleanly (`altConstruction_explosion_eq_dist`), with all downstream results proved in full; see [Formalization Notes](#formalization-notes).

## Shared Library Components

To build on canonical shared carriers without duplicating textbook machinery, the formalization reuses:
- `PaperLib.Analysis.Asymptotics.LaplaceRegularVariation` (Karamata Abelian asymptotics for Laplace transforms of regularly varying probability tails on $[0, \infty)$);
- `PaperLib.Probability.MarkovChain.BirthDeathScale` (canonical birth-and-death kernel, scale function, two-barrier exit probabilities, recurrence criterion, and Dynkin–Yushkevich Poisson profit identities);
- `PaperLib.Probability.SkorokhodSpace.HalfLine` (Skorokhod $J_1$ space `ProbabilityTheory.SkorokhodSpace` on $[0, \infty)$);
- `TauCeti.Probability` (discrete-time Markov chains, strong Markov / shift properties, infinite product measures, and exponential laws) and `Mathlib.Topology.Order.Cadlag` (`IsCadlag`).

## Module Inventory (`Papers.arxiv_2511_11076`)

| Module | Source Correspondence (`Pilipenko-Tkachenko-arXiv.tex`) | Key Formalized Declarations |
| :--- | :--- | :--- |
| [../arxiv-2511.11076.lean](Papers/arxiv_2511_11076/) | Root export umbrella | Re-exports all 17 leaf modules |
| [Defs.lean](Papers/arxiv_2511_11076/Defs.lean) | §2–§3 (`def of X`, `def of moment of exp`, `eqn: delta`, `eqn: nu`) | `BirthDeathRatesValid`, `WaitingLawsValid`, `ctrwJumpTime`, `ctrwPath`, `ctrwHitTime`, `ctrwExplosionTime`, `IsBirthDeathCTRW`, `CanonicalCtrwSpace`, `canonicalCtrwMeasure`, `ImplodesFromInfty`, `scaleStep`, `jumpLaplaceDefect`, `speedMeasure` |
| [SeriesCriteria.lean](Papers/arxiv_2511_11076/SeriesCriteria.lean) | §4 (`eqn: explosion change of order`–`eqn: Phi to 0`) | `ExplosionSeriesConv`, `ImplosionSeriesConv`, Fubini reorderings, `tendsto_jumpLaplaceDefect_zero_of_explosionOrImplosion` |
| [MarkovAndFiniteMeanExamples.lean](Papers/arxiv_2511_11076/MarkovAndFiniteMeanExamples.lean) | §4.1–§4.2 (`Markov case`, `waiting times with first moments`) | `homog_explosion_criterion_iff`, `homog_implosion_criterion_iff`, `explosionSeries_expMeasure_iff`, `implosionSeries_expMeasure_iff`, `explosionSeries_expMeasure_homog_iff`, `implosionSeries_expMeasure_homog_iff`, `explosionSeries_rescaled_finiteMean_iff_expMeasure`, `implosionSeries_rescaled_finiteMean_iff_expMeasure` |
| [DiffusionComparison.lean](Papers/arxiv_2511_11076/DiffusionComparison.lean) | §3 Remark & §3.1 (`eqn: explosion diffusion`, `eqn: implosion diffusion`) | `explosionSeriesConv_scaleWait_iff`, `implosionSeriesConv_scaleWait_iff`, `diffusionScale`, `diffusionSpeed`, `explosionSeriesConv_iff_diffusion`, `implosionSeriesConv_iff_diffusion` |
| [HeavyTailExamples.lean](Papers/arxiv_2511_11076/HeavyTailExamples.lean) | §4.3–§4.4 (`reg var tails`, `Stable waiting times`) + concrete models | `one_sub_laplace_rescaled_regVar`, `explosionSeries_regVar_iff`, `implosionSeries_regVar_iff`, `explosionSeries_stable_iff`, `implosionSeries_stable_iff`, `explosionSeries_stable_homog_iff`, `implosionSeries_stable_homog_iff`, `stable_criteria_rpow_one`, `exampleRatesExplosive`, `exampleRatesImplosive`, `exampleRatesGeom` |
| [AlternativeConstruction.lean](Papers/arxiv_2511_11076/AlternativeConstruction.lean) | §5.1, Figs. 1–2 (`eqn: Z_n`) | `AltCtrwFamilySpace`, `altCtrwFamilyMeasure`, `downwardHitTime`, `upwardHitTime`, `altImplosionTime`, `downwardPartialSum`, `joinedCtrwPath`, `joinedCtrwPath_eq_of_mem_Ico`, `joinedCtrwPath_eq_of_ge_sum` |
| [HitTimeDecomposition.lean](Papers/arxiv_2511_11076/HitTimeDecomposition.lean) | §5.1 (downward decomposition of $\sigma_l$) | `nearestNeighbor_intermediate`, `map_sum_coord_hitTime_eq`, `map_sum_downwardHitTime_eq` |
| [ScaleAndRecurrence.lean](Papers/arxiv_2511_11076/ScaleAndRecurrence.lean) | §5.1–§5.2 (`transience, recc and scale`, `eqn: scale`, `eqn: exit probabilities`) | `map_tsum_upwardHitTime_eq_map_canonicalCtrwExplosionTime`, `canonicalCtrwExplosionTime_lt_top_zero_or_one`, `canonicalScale`, `birthDeathKernel_hitBeforeProb_left_canonicalScale`, `birthDeathKernel_hitBeforeProb_right_canonicalScale`, `birthDeathKernel_recurrent_of_not_summable`, `birthDeathKernel_transient_of_summable` |
| [AltImplosion.lean](Papers/arxiv_2511_11076/AltImplosion.lean) | §5.1 (`alt def of implosion`, Kolmogorov 0–1, pointwise `Z_n → Z_∞`) | `AltImplodesFromInfty`, `altImplosionTime_lt_top_zero_or_one`, `implodesFromInfty_iff_altImplodesFromInfty`, `compactNatEmbed`, `compactNatDist`, `altLimitCtrwPath`, `ae_tendsto_compactNatDist_joinedCtrwPath` |
| [HitTimeLaplace.lean](Papers/arxiv_2511_11076/HitTimeLaplace.lean) | §5.3 (`eqn: system for f`, `eqn: system for F`) | `explosionLaplace`, `hitTimeLaplace`, `hitTimeLaplaceDefect`, `hitTimeLaplace_step`, `hitTimeLaplaceDefect_step` |
| [ExplosionLaplace.lean](Papers/arxiv_2511_11076/ExplosionLaplace.lean) | §5.3 (`lemma convergence of f`, `lemma Lap. transf. mom. of exp. link`, `eqn: system for y`, `lemma solution profit`–`lemma D-Y`) | `hitTimeLaplace_antitone_right`, `hitTimeLaplace_monotone_left`, `tendsto_hitTimeLaplace_explosionLaplace`, `explosionLaplace_dichotomy_pos`, `explosionLaplace_dichotomy_zero`, `poissonPartialSum`, `birthDeathSystem_unique`, `birthDeathSystem_mono`, `birthDeathSystem_eq_expected_profit` |
| [CtrwTransfer.lean](Papers/arxiv_2511_11076/CtrwTransfer.lean) | §2–§3 (`IsBirthDeathCTRW` law invariance) | `toCanonicalCtrwSpace`, `IsBirthDeathCTRW.map_eq_canonicalCtrwMeasure`, `IsBirthDeathCTRW.map_ctrwHitTime`, `IsBirthDeathCTRW.map_ctrwExplosionTime` |
| [TwoBarrierPoisson.lean](Papers/arxiv_2511_11076/TwoBarrierPoisson.lean) | §5.5 (`eqn: system for F^lr`, `eqn: system for G^lr`, Green-kernel comparison) | `twoBarrierHitTime`, `twoBarrierLaplaceDefect`, `twoBarrierPoissonSum`, `twoBarrierSystem_unique`, `twoBarrierSystem_mono`, `twoBarrierLaplaceDefect_le_twoBarrierPoissonSum` |
| [ExplosionTheorem.lean](Papers/arxiv_2511_11076/ExplosionTheorem.lean) | §3 (`explosion theorem`), §5.4 (`regularity proof`), Case-1 erratum + examples | `ctrw_explosion_prob_eq_one_iff`, `ctrw_explosion_prob_eq_zero_iff`, `ctrw_explosion_prob_scaleMul_eq_one_iff`, `altConstruction_explosion_shift_ne_dist`, `altConstruction_explosion_shift_ne_dist_example`, `altConstruction_explosion_eq_dist`, `exampleExplosive_explosion_prob_eq_one`, `exampleImplosive_non_explosion_prob_eq_one` |
| [ImplosionTheorem.lean](Papers/arxiv_2511_11076/ImplosionTheorem.lean) | §3 (`implosion theorem`), §5.5 (`implosion proof`), corollaries + examples | `implodesFromInfty_iff_implosionSeriesConv`, `altImplodesFromInfty_iff_implosionSeriesConv`, `altImplosionTime_lt_top_eq_zero_iff_not_implosionSeriesConv`, `ctrw_implodesFromInfty_iff`, `implodesFromInfty_scaleMul_iff`, `implodesFromInfty_iff_diffusion`, `implodesFromInfty_exampleRatesImplosive`, `not_implodesFromInfty_exampleRatesExplosive`, `altImplosionTime_lt_top_exampleRatesExplosive` |
| [AltImplosionCadlag.lean](Papers/arxiv_2511_11076/AltImplosionCadlag.lean) | §5.1 Remark L483–486 (part 1: compactified metric, jump divergence, càdlàg `Z_n`) | `CompactNat`, `compactNat_dist_eq`, `compactNatDist_le_two_mul`, `ae_altCtrwFamily_jumpTime_unbdd`, `ctrwPath_isCadlag`, `joinedCtrwPath_isCadlag` |
| [AltImplosionSkorokhod.lean](Papers/arxiv_2511_11076/AltImplosionSkorokhod.lean) | §5.1 Remark L483–486 (part 2: càdlàg `Z_∞` and Skorokhod $J_1$ convergence) | `altLimitCtrwPath_isCadlag`, `tendsto_skorokhodSpace_joinedCtrwPath`, `ae_tendsto_skorokhodSpace_joinedCtrwPath` |

## Verification

On the frozen repository state, run:
```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2511_11076'
lake exe axioms --module 'Papers.arxiv_2511_11076'
```

## Formalization Notes

Reference source: Andrey Pilipenko and Vadym Tkachenko, *Explosion and implosion of birth-and-death continuous-time random walks*, `arXiv:2511.11076` (`Pilipenko-Tkachenko-arXiv.tex`).

### 1. Upward Hitting-Time Sum Starting Index (Repairable Statement Discrepancy)

- **Location in source**:
  - `Pilipenko-Tkachenko-arXiv.tex:491,495` (Remark 5.4): defines $\eta_n = \inf\{t \ge 0 \mid Y_n(t) = n + 1\}$ for $n \ge 1$ and states that, conditioned on $X(0) = i$,
    $$\sigma_\infty = \lim_{n \to \infty} \sigma_n = \lim_{n \to \infty} \sum_{k = i+1}^n (\sigma_k - \sigma_{k-1}) \overset{d}{=} \lim_{n \to \infty} \sum_{k = i+1}^n \eta_k = \sum_{k = i+1}^\infty \eta_k.$$
  - `Pilipenko-Tkachenko-arXiv.tex:560` (proof of Lemma 5.6): uses the same shifted index in writing $f_i = \mathsf{E}_i \mathrm{e}^{-\sigma_\infty} = \mathsf{E} \mathrm{e}^{-\sum_{k=i+1}^\infty \eta_k}$.
- **Discrepancy**: Starting from $X(0) = i$, the first upward increment $\sigma_{i+1} - \sigma_i = \sigma_{i+1}$ is the hitting time of $i + 1$ from $i$, which is distributed as $\eta_i$ (the hitting time of $i + 1$ for $Y_i$ starting at $Y_i(0) = i$). Starting the sum at $k = i + 1$ omits $\eta_i$, and restricting the definition of $\eta_n$ at line 491 to $n \ge 1$ omits $\eta_0$ when $i = 0$ (even though line 489 defines $Y_n$ for $n \ge 0$). Because every waiting time is almost surely strictly positive, $\mathsf{E}\mathrm{e}^{-\eta_i} = f_i^{i+1} < 1$, and whenever the explosion series converges we have $f_{i+1} > 0$, whence
  $$f_i = f_i^{i+1} f_{i+1} < f_{i+1} = \mathsf{E}\mathrm{e}^{-\sum_{k=i+1}^\infty \eta_k}.$$
  Hence the printed sum $\sum_{k=i+1}^\infty \eta_k$ does not have the same distribution as $\sigma_\infty$ under $\mathsf{P}_i$.
- **Verified counterexamples (under standard Lean axioms and all standing hypotheses)**:
  - `Papers.arxiv_2511_11076.altConstruction_explosion_shift_ne_dist`: for any valid transition rates (`BirthDeathRatesValid p`), positive waiting-time laws (`WaitingLawsValid μPlus μMinus`) satisfying `ExplosionSeriesConv p μPlus μMinus`, and every $i \in \mathbb{N}$, the pushforward law of $\sum_{k=0}^\infty \eta_{i+1+k}$ differs from the law of $\sigma_\infty$ under $\mathsf{P}_i$.
  - `Papers.arxiv_2511_11076.altConstruction_explosion_shift_ne_dist_example`: unconditional concrete counterexample at $i = 0$ for the explosive geometric Markov birth-and-death CTRW ($p_j = 3/4$, $a_j = 2^j$), whose standing admissibility conditions are verified by `birthDeathRatesValid_exampleRatesExplosive` and `waitingLawsValid_exampleRatesGeom`.
- **Sharp repair and downstream restoration**:
  - Defining $\eta_n$ for all $n \ge 0$ (`Papers.arxiv_2511_11076.upwardHitTime`) and indexing the sum from $k = i$ yields the exact distributional identity $\sigma_\infty \overset{d}{=} \sum_{k=i}^\infty \eta_k$ (`Papers.arxiv_2511_11076.altConstruction_explosion_eq_dist`) together with the product identity $f_i = f_i^{i+1} f_{i+1}$ (`Papers.arxiv_2511_11076.explosionLaplace_eq_hitTimeLaplace_mul_succ`). All downstream arguments, including Lemma 5.6 and Theorem 3.1, hold with this repaired indexing.
