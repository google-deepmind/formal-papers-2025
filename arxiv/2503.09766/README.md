# Frog model on $\mathbb{Z}$ with random survival parameter (`arXiv:2503.09766`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gustavo O. de Carvalho and Fábio P. Machado, *"Frog model on $\mathbb{Z}$ with random survival parameter"* (`arXiv:2503.09766`, DOI [`10.1016/j.spa.2025.104856`](https://doi.org/10.1016/j.spa.2025.104856), *Stochastic Processes and their Applications*), compiled from `beta-ressubmissao_SPA-02Out.tex`.

## Source & Attribution

- **Title**: *Frog model on Z with random survival parameter*
- **Author(s)**: Gustavo O. de Carvalho, Fábio P. Machado
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.09766 (`arXiv:2503.09766v2`); DOI: https://doi.org/10.1016/j.spa.2025.104856; *Stochastic Processes and their Applications*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source manuscript. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate lemmas, propositions, theorems, and corollaries of `beta-ressubmissao_SPA-02Out.tex` (plus the canonical product-space existence construction `betaFrogMeasure` and joint non-vacuity checks across all parameter regimes) are proved inside `namespace Papers.arxiv_2503_09766` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with no open-conjecture axioms and no external axiomatic assumptions.
- All cited background theorems used in the paper — Alves–Machado–Popov (2002, Equation (1.2)), Junior–Machado–Zuluaga (2011, Lemma 2.1(i)), Bertacchi–Zucca (2013, Lemma 2.3), and Lebensztayn–Machado–Popov (2005, Lemma 2.4) — are proved directly from first principles.

## Module Structure

- [`Papers/arxiv-2503.09766.lean`](Papers/arxiv_2503_09766/): top-level umbrella re-exporting all modules below.
- [`Defs.lean`](Papers/arxiv_2503_09766/Defs.lean): deterministic frog dynamics (`frogReachSet`, `frogVisitedAt`, `frogActivationTime`, `frogActiveParticlesAt`), survival and oriented percolation (`FrogSurvives`, `FrogOrientedPercolates`, `frogSurvives_iff_orientedPercolates`), origin visits and recurrence (`frogRootVisits`, `IsFrogRecurrent`, `frogRecurrent_le_survival`), displacements (`frogRightDisp`, `frogLeftDisp`, `frogMaxDisp`), and probabilistic model classes (`IsFrogProcess`, `IsGeomFrogProcess`, `IsBetaFrogProcess`).
- [`EulerBetaLimits.lean`](Papers/arxiv_2503_09766/EulerBetaLimits.lean): `frogRightTailBase`, critical threshold `frogBetaCritAlpha`, Beta density integrals, and Lemma 2.5 (`euler_beta_limits`).
- [`BetaTailAsymptotics.lean`](Papers/arxiv_2503_09766/BetaTailAsymptotics.lean): Beta-integral tail asymptotics for `β > 1/2`, `0 < β < 1/2`, and `β = 1/2` with `α > α₀(E(η))`.
- [`FireworkProcess.lean`](Papers/arxiv_2503_09766/FireworkProcess.lean): deterministic dynamics and couplings for `BFW(I)`, `FW(I)`, and mirrored `BFW^*(I)`.
- [`Firework.lean`](Papers/arxiv_2503_09766/Firework.lean): `iIndepFun_slices` and Lemma 2.1 (`fw_percolates_pos_iff_summable`, `bfw_percolates_pos_of_summable`, `bfw_percolates_zero_of_not_summable_sq`).
- [`FireworkSpreader.lean`](Papers/arxiv_2503_09766/FireworkSpreader.lean): compound spreader radius `spreaderRadius`, distribution identity, and Lemma 2.3(i)–(ii).
- [`FireworkSpreaderPos.lean`](Papers/arxiv_2503_09766/FireworkSpreaderPos.lean): Lemma 2.3(iii) (`fw_and_bfw_spreader_percolates_pos`).
- [`GeomWalkDisp.lean`](Papers/arxiv_2503_09766/GeomWalkDisp.lean): geometric lifetime laws, nearest-neighbor walk trajectory properties, and single-particle Lemma 2.4.
- [`GeomFrogBarrier.lean`](Papers/arxiv_2503_09766/GeomFrogBarrier.lean): Borel–Cantelli and block-independence barrier helpers for constant-parameter extinction.
- [`ConstGeomExtinction.lean`](Papers/arxiv_2503_09766/ConstGeomExtinction.lean): Equation (1.2) (`geomFrog_const_extinction`) and bounded-parameter extinction (`geomFrog_extinction_of_prob_Icc_eq_one`).
- [`GeomDisp.lean`](Papers/arxiv_2503_09766/GeomDisp.lean): lifted Lemma 2.4 (`geomFrog_rightDisp_tail`, `betaFrog_rightDisp_tail`) and trivial `P(π = 1) > 0` survival (`geomFrog_survives_of_prob_one_pos`).
- [`BetaWitness.lean`](Papers/arxiv_2503_09766/BetaWitness.lean): canonical `Measure.infinitePi` product construction `BetaFrogSpace` / `betaFrogMeasure` satisfying `IsBetaFrogProcess`, together with finite-mean (`Measure.dirac 1`) and infinite-mean (`heavyTailNatMeasure`) witnesses and `frogBetaCritAlpha 1 < 2`.
- [`FrogWalkProps.lean`](Papers/arxiv_2503_09766/FrogWalkProps.lean): measurability (`measurableSet_frogSurvives`, `measurableSet_frogRootVisits_eq_top`), site-bundle and displacement i.i.d. properties, reflection symmetry (`eq:d*/2`), nearest-neighbor walk IVT, `walkLaw_ae_unbounded`, deterministic FW/BFW-frog couplings, visit intervals, and recurrence triggers.
- [`SurvivalProp.lean`](Papers/arxiv_2503_09766/SurvivalProp.lean): Proposition 1.2 (`frogProcess_survives_zero_of_limsup_lt`, `frogProcess_pos_survives_of_lt_liminf`) and zero-expectation extinction.
- [`SurvivalRecurrence.lean`](Papers/arxiv_2503_09766/SurvivalRecurrence.lean): Theorem 1.7 (`frogProcess_cond_rootVisits_of_survives`, `frogProcess_recurrent_of_survives_pos`), `P(V₀ = ∞) = P(survives)` (`frogProcess_rootVisits_eq_survival`), non-recurrence under zero survival, and Remark 1.8 for `BFW(I)` (`bfw_rootVisits_ae_of_percolates`, `bfw_cond_rootVisits_of_percolates`).
- [`BetaPhaseTransition.lean`](Papers/arxiv_2503_09766/BetaPhaseTransition.lean): Theorems 1.4 (`betaFrog_extinction`) and 1.5 (`betaFrog_survives_of_lt_half`, `betaFrog_survives_of_eq_half_crit`, `betaFrog_survives`), infinite-mean boundary remark (`α₀(∞) = 0`), Beta recurrence phase-diagram corollaries (`betaFrog_rootVisits_eq_survival`, `betaFrog_not_recurrent_of_gt_half`, `betaFrog_recurrent_and_cond_rootVisits`), and joint non-vacuity checks on `BetaFrogSpace`.

## Source Correspondence

| Source item (`beta-ressubmissao_SPA-02Out.tex`) | Lean declaration(s) |
|:--- |:--- |
| Definition 1.1 & oriented percolation (ll. 98–109) | `FrogSurvives`, `FrogOrientedPercolates`, `frogSurvives_iff_orientedPercolates` |
| Equation (1.1) displacements (`eq:d->`, ll. 111–125) | `frogRightDisp`, `frogLeftDisp`, `frogMaxDisp`, `frogProcess_{iIndepFun,identDistrib}_{rightDisp,maxDisp}` |
| Proposition 1.2(i) (`prop:bz13`, ll. 128–129, 354–358) | `frogProcess_survives_zero_of_limsup_lt`, `frogProcess_survives_zero_of_expectation_zero` |
| Proposition 1.2(ii) (`prop:bz13`, ll. 130–131, 361–365) | `frogProcess_pos_survives_of_lt_liminf` |
| Geometric setup & Equation (1.2) (`eq:amp02`, ll. 135–145) | `IsGeomFrogProcess`, `geomFrog_const_extinction` |
| Trivial survival & bounded-`π` extinction (ll. 148–149) | `geomFrog_survives_of_prob_one_pos`, `geomFrog_extinction_of_prob_Icc_eq_one` |
| Definition 1.3 (`Beta(α, β)`, ll. 152–158) | `IsBetaFrogProcess`, `beta_eq_integral_Ioo`, `isBetaFrogProcess_betaFrogMeasure` |
| Theorem 1.4 (`teo:>1`, ll. 165–168, 390–426) | `betaFrog_extinction` |
| Theorem 1.5 (`teo:<0.5`, ll. 170–180, 428–466) | `frogBetaCritAlpha`, `betaFrog_survives_of_lt_half`, `betaFrog_survives_of_eq_half_crit`, `betaFrog_survives` |
| Infinite-mean boundary remark & Figure 1 (ll. 182–188) | `frogBetaCritAlpha_top`, `betaFrog_critAlpha_eq_zero_of_infinite_mean`, `betaFrog_survives_of_eq_half_infinite_mean` |
| Definition 1.6 & non-recurrence (ll. 192–203) | `frogRootVisits`, `IsFrogRecurrent`, `frogRecurrent_le_survival`, `not_isFrogRecurrent_of_survival_zero` |
| Theorem 1.7 (`teo:recor`, ll. 207–210, 468–508) | `frogProcess_cond_rootVisits_of_survives`, `frogProcess_recurrent_of_survives_pos` |
| Remark 1.8 (`BFW(I)` recurrence, ll. 212–215) | `bfw_rootVisits_ae_of_percolates`, `bfw_cond_rootVisits_of_percolates` |
| Visit/survival probability identity (ll. 217–218) | `frogProcess_rootVisits_eq_survival` |
| Beta recurrence phase diagram (l. 228) | `betaFrog_rootVisits_eq_survival`, `betaFrog_not_recurrent_of_gt_half`, `betaFrog_recurrent_and_cond_rootVisits` |
| Equations (2.1)–(2.3) & Lemma 2.1 (`lem:fire_bifire`, ll. 239–316) | `bfwAware`, `fwAware`, `BfwPercolates`, `FwPercolates`, `BfwStarPercolates`, `fw_percolates_pos_iff_summable`, `bfw_percolates_pos_of_summable`, `bfw_percolates_zero_of_not_summable_sq` |
| Equation (2.4)–(2.5) & Lemma 2.3 (`lem:liminf_limsup`, ll. 323–346) | `spreaderRadius`, `fw_spreader_percolates_zero`, `bfw_spreader_percolates_zero`, `fw_and_bfw_spreader_percolates_pos` |
| Lemma 2.4 (`lem:dist_d`, ll. 370–372) | `singleWalk_rightDisp_tail`, `geomFrog_rightDisp_tail`, `betaFrog_rightDisp_tail` |
| Lemma 2.5 (`lema:euler`, ll. 378–386) | `euler_beta_limits` |
| Equations (2.6)–(2.7) (`eq:d*/2`, `eq:2_integr`, ll. 393–425) | `frogProcess_maxDisp_tail_le_two_mul`, `tendsto_natCast_mul_integral_frogRightTailBase_pow_betaMeasure` |
