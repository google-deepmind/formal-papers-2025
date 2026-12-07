# Formalization of arXiv:2510.14020 (`Papers.arxiv_2510_14020`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Rohan Shenoy, *The discrete renewal theorem with bounded interevent times* (`arXiv:2510.14020v1`, November 2021; published in *The Mathematical Gazette* 107(569), 2023).  
**Status**: `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under **standard Lean axioms** of all definitions, identities, observations, generating functions, Markov chain links, and sharp repaired convergence theorems, together with formal disproofs under standard Lean axioms of the two unguarded convergence statements that lack aperiodicity (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *The discrete renewal theorem with bounded interevent times*
- **Author(s)**: Rohan Shenoy
- **Copyright**: Copyright © 2025 Rohan Shenoy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14020 (`arXiv:2510.14020v1`); DOI: https://doi.org/10.1017/mag.2023.73; The Mathematical Gazette. 2023;107(569):343-348
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Two convergence statements in `arXiv:2510.14020v1` lack the necessary **aperiodicity** hypothesis ($\gcd\{j > 0 \mid f_j > 0\} = 1$, formalized as `Papers.arxiv_2510_14020.IsAperiodicJump`). Additional hypotheses beyond the literal source text are introduced only where the literal statement fails under all standing hypotheses; each case is backed by compiling Lean counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with sharp necessary-and-sufficient repaired theorems (all downstream results are proved in full under the sharp repaired hypotheses, with zero conditional wrappers).

### 1. Missing Aperiodicity Hypothesis in Eq. (1) and Theorem 2

- **Exact source locations** (`arXiv:2510.14020v1`): `1.Probabilistic_Sequence.tex:14-17` (Assumption 1 and Eq. (1)) and `2.Convergence.tex:2-7` (Theorem 2), which assert under bounded jump support alone ($\forall j > S,\, f_j = 0$) that $\lim_{n \to \infty} u_n = 1 / \mathrm{E}\langle X \rangle$.
- **Counterexamples**:
  - *Deterministic period-2 jumps* ($f_2 = 1$, $S = 2$, $\mathrm{E}[X] = 2$): $u_{2k} = 1$ and $u_{2k+1} = 0$ for all $k \ge 0$, so $(u_n)$ oscillates and diverges (`Papers.arxiv_2510_14020.erratum_theorem2_periodic_deterministic` at `PeriodicCounterexamples.lean:264`).
  - *Nondeterministic period-2 jumps* ($f_2 = f_4 = 1/2$, $S = 4$, $\mathrm{E}[X] = 3$): non-degenerate bounded-support i.i.d. jumps with $u_{2k+1} = 0$ and $u_{2k} \to 2/3$ (`Papers.arxiv_2510_14020.erratum_theorem2_periodic_nondeterministic` at `PeriodicCounterexamples.lean:463`), plus the universally quantified refutation for everywhere strictly positive jumps (`Papers.arxiv_2510_14020.not_theorem2_without_aperiodicity` at `PeriodicCounterexamples.lean:495`).
- **Sharp repairs** (`Theorem2.lean`): `Papers.arxiv_2510_14020.theorem2_repaired` (`Theorem2.lean:233`) proves convergence under `IsAperiodicJump P X`, while `Papers.arxiv_2510_14020.exists_tendsto_renewalProb_iff_isAperiodicJump_of_hasBoundedJumpSupport` (`Theorem2.lean:339`) and `Papers.arxiv_2510_14020.theorem2_iff_isAperiodicJump` (`Theorem2.lean:376`) establish that aperiodicity is both necessary and sufficient under bounded jump support. `Papers.arxiv_2510_14020.theorem2_elementary_of_pos_Icc` (`Theorem2.lean:115`) carries out Shenoy's elementary real-analysis proof (without Blackwell) under $\forall j \in \{1,\dots,S\},\, f_j > 0$, witnessed on the fair die in `Papers.arxiv_2510_14020.fairDie_tendsto_two_sevenths` (`Theorem2.lean:390`) and `Papers.arxiv_2510_14020.fairDie_joint_witness` (`Theorem2.lean:400`).

### 2. Missing Aperiodicity Hypothesis in the Unbounded Erdős–Feller–Pollard Extension

- **Exact source location** (`arXiv:2510.14020v1`): `3.Background_and_History.tex:1-5`, which states that Theorem 2 holds without Assumption 1 (with limit `0` when $\mathrm{E}\langle X \rangle = \infty$).
- **Counterexample**: *Unbounded periodic geometric jumps* ($f_{2m} = 2^{-m}$ for $m \ge 1$, $f_{2m+1} = 0$) have unbounded support and finite mean $\mathrm{E}[X] = 4$, yet $u_{2k+1} = 0$ and $u_{2k} \to 1/2$, so $(u_n)$ diverges (`Papers.arxiv_2510_14020.erratum_efp_periodic` at `EfpCounterexamples.lean:264` and `Papers.arxiv_2510_14020.not_erdos_feller_pollard_without_aperiodicity` at `EfpCounterexamples.lean:296`).
- **Sharp repairs** (`Background.lean`): `Papers.arxiv_2510_14020.erdos_feller_pollard_repaired` (`Background.lean:139`) and `Papers.arxiv_2510_14020.erdos_feller_pollard_finite_mean` (`Background.lean:157`) prove convergence under `IsAperiodicJump P X`, while `Papers.arxiv_2510_14020.erdos_feller_pollard_infinite_mean` (`Background.lean:256`) proves $u_n \to 0$ whenever $\mathrm{E}\langle X \rangle = \infty$ without assuming aperiodicity (holding for both aperiodic and periodic infinite-mean distributions, witnessed by `Papers.arxiv_2510_14020.heavyTail_tendsto_zero` at `EfpCounterexamples.lean:580` and `Papers.arxiv_2510_14020.periodicEvenHeavyTail_tendsto_zero` / `periodicEvenHeavyTail_witness` at `EfpCounterexamples.lean:720,728`). `Papers.arxiv_2510_14020.erdos_feller_pollard_iff_isAperiodicJump_of_finiteMean` (`Background.lean:279`) proves equivalence with aperiodicity whenever the mean is finite, and `Papers.arxiv_2510_14020.exists_tendsto_renewalProb_iff` (`Background.lean:319`) and `Papers.arxiv_2510_14020.erdos_feller_pollard_iff` (`Background.lean:335`) characterize convergence globally by `jumpMeanENN P X = ⊤ ∨ IsAperiodicJump P X`.

### 3. Local Proof-Step Hypotheses in `2.Convergence.tex`

Two local steps inside the proof of Theorem 2 (`2.Convergence.tex:11-39`, `arXiv:2510.14020v1`) require strictly positive jump probabilities on $\{1,\dots,S\}$ rather than merely non-constancy of $(u_n)$:

- **Strict window inequalities** $u_n < M_n$ and $m_n < u_n < M_n$ (`2.Convergence.tex:11-14`, Eq. (2), line 38): non-constancy of $(u_n)$ alone does not prevent $u_n = M_n$, both for periodic jumps (`Papers.arxiv_2510_14020.periodicDet_hits_windowMax` at `PeriodicCounterexamples.lean:252`, where $u_2 = \max(u_0, u_1) = 1$) and for aperiodic uniform jumps on $\{2, 3\}$ (`Papers.arxiv_2510_14020.twoThree_proof_gap_strict_window_lt` at `Theorem2.lean:563`, where $u_5 = M_5 = 1/2$ while $u_n \to 2/5$ via `twoThree_tendsto_two_fifths`). Under $2 \le S$ and $\forall j \in \{1,\dots,S\},\, f_j > 0$, `Papers.arxiv_2510_14020.theorem2_strict_lt_windowMax` (`WindowBounds.lean:414`) and `Papers.arxiv_2510_14020.theorem2_windowMin_strict_lt` (`WindowBounds.lean:438`) establish the strict bounds (with the constant-$1$ boundary case $S = 1$ verified in `Papers.arxiv_2510_14020.renewalProb_constantOne` at `EfpCounterexamples.lean:424`).
- **Uniform multiplier** $k f_j > 1$ for all $1 \le j \le S$ (`2.Convergence.tex:20-21,29-34`): fails whenever some $f_j = 0$, as witnessed for $\{2, 4\}$ (`Papers.arxiv_2510_14020.periodicTwoFour_jumpProb_one_eq_zero` at `PeriodicCounterexamples.lean:448`) and aperiodic $\{2, 3\}$ (`Papers.arxiv_2510_14020.twoThree_proof_gap_no_common_multiplier` at `Theorem2.lean:585`). Requiring $\forall j \in \{1,\dots,S\},\, f_j > 0$ validates Shenoy's elementary contraction argument (`theorem2_elementary_of_pos_Icc`), while general aperiodic bounded-support laws are handled by `theorem2_repaired`.

### 4. Summary of Counterexamples and Sharp Repairs

- **Eq. (1) (`1.Probabilistic_Sequence.tex:15-17`, `arXiv:2510.14020v1`) and Theorem 2 (`2.Convergence.tex:2-7`, `arXiv:2510.14020v1`) without aperiodicity**: disproved by `Papers.arxiv_2510_14020.erratum_theorem2_periodic_deterministic`, `Papers.arxiv_2510_14020.erratum_theorem2_periodic_nondeterministic`, and `Papers.arxiv_2510_14020.not_theorem2_without_aperiodicity`; sharp necessary-and-sufficient repaired theorems proved in `Papers.arxiv_2510_14020.theorem2_repaired`, `Papers.arxiv_2510_14020.exists_tendsto_renewalProb_iff_isAperiodicJump_of_hasBoundedJumpSupport`, `Papers.arxiv_2510_14020.theorem2_iff_isAperiodicJump`, and `Papers.arxiv_2510_14020.theorem2_elementary_of_pos_Icc`.
- **Unbounded Erdős–Feller–Pollard claim (`3.Background_and_History.tex:1-5`, `arXiv:2510.14020v1`) without aperiodicity**: finite-mean claim disproved by `Papers.arxiv_2510_14020.erratum_efp_periodic` and `Papers.arxiv_2510_14020.not_erdos_feller_pollard_without_aperiodicity`; sharp repaired theorems proved in `Papers.arxiv_2510_14020.erdos_feller_pollard_repaired`, `Papers.arxiv_2510_14020.erdos_feller_pollard_finite_mean`, `Papers.arxiv_2510_14020.erdos_feller_pollard_infinite_mean` (without aperiodicity), `Papers.arxiv_2510_14020.erdos_feller_pollard_iff_isAperiodicJump_of_finiteMean`, `Papers.arxiv_2510_14020.exists_tendsto_renewalProb_iff`, and `Papers.arxiv_2510_14020.erdos_feller_pollard_iff`.
- **Complete downstream coverage**: All definitions, identities, observations, generating-function relations (Eq. (5)), Markov countdown links, and sharp repaired convergence theorems are formalized in full under the sharp repaired hypotheses (zero conditional wrappers).

## Module Structure

| Module | LOC | Mathematical Scope |
| :--- | ---: | :--- |
| [Defs.lean](Papers/arxiv_2510_14020/Defs.lean) | 228 | Pathwise `jumpSum`, `hitsSquare`, `renewalProb`, `jumpProb`, `jumpTailProb`, `nnrealJumpLaw`, `HasBoundedJumpSupport`, `IsAperiodicJump`, `jumpMeanENN` |
| [Setup.lean](Papers/arxiv_2510_14020/Setup.lean) | 681 | Summability, tail-sum expectation formulas, bridges to `TauCeti` (`nnrealJumpLaw`, `renewalMeasure`, `IsLatticeSpan`) & `PaperLib` (`IsProperDiscreteRenewalKernel`, `discreteRenewalMeasure`, `discreteRenewalConv`, `discreteRenewalSurvival`) |
| [ProductSpace.lean](Papers/arxiv_2510_14020/ProductSpace.lean) | 317 | Canonical i.i.d. product realization (`pmfProductMeasure`), fair cubical die (`fairDie*`), periodic product helpers |
| [Theorem1.lean](Papers/arxiv_2510_14020/Theorem1.lean) | 493 | Theorem 1(a) & 1(b) (`theorem1_a`, `theorem1_a_range`, `theorem1_b_range`, `theorem1_b`) and Observations 1–3 (`obs1_*`, `obs2_*`, `obs3_*`) |
| [WindowBounds.lean](Papers/arxiv_2510_14020/WindowBounds.lean) | 462 | Sliding-window extrema (`windowMax`, `windowMin`), monotone convergence (`tendsto_windowMax`, `tendsto_windowMin`), strict bounds (`theorem2_strict_lt_windowMax`, `theorem2_windowMin_strict_lt`) |
| [Theorem2.lean](Papers/arxiv_2510_14020/Theorem2.lean) | 593 | Elementary proof without Blackwell (`theorem2_elementary_of_pos_Icc`), sharp repaired theorem & IFF (`theorem2_repaired`, `theorem2_iff_isAperiodicJump`), fair die `2/7` (`fairDie_joint_witness`) & `{2, 3}` `2/5` witnesses |
| [Background.lean](Papers/arxiv_2510_14020/Background.lean) | 718 | Repaired Erdős–Feller–Pollard theorem (`erdos_feller_pollard_repaired`, `_finite_mean`, `_infinite_mean`, `_iff_isAperiodicJump_of_finiteMean`, `_iff`), discrete generating functions (`jumpDGF`, `renewalDGF`), power series (`jumpPowerSeries`, `renewalPowerSeries`), bounded-support polynomial (`oneSubJumpPoly`), Markov countdown kernel link (`renewalProb_eq_countdownKernel_pow`) |
| [PeriodicCounterexamples.lean](Papers/arxiv_2510_14020/PeriodicCounterexamples.lean) | 551 | Bounded-support periodic product-space counterexamples (`periodicDet*`, `periodicTwoFour*`, `erratum_theorem2_periodic_deterministic`, `erratum_theorem2_periodic_nondeterministic`, `not_theorem2_without_aperiodicity`) |
| [EfpCounterexamples.lean](Papers/arxiv_2510_14020/EfpCounterexamples.lean) | 742 | Unbounded periodic geometric counterexample (`periodicEvenGeom*`, `erratum_efp_periodic`, `not_erdos_feller_pollard_without_aperiodicity`), constant-`1` witness (`constantOne*`), aperiodic & periodic infinite-mean `uₙ → 0` witnesses (`heavyTail_tendsto_zero`, `periodicEvenHeavyTail_witness`) |

## Key Theorems & Source Correspondence

- **First-step & last-visit renewal equations** (`1.Probabilistic_Sequence.tex`, Theorem 1(a),(b)): `Papers.arxiv_2510_14020.theorem1_a`, `Papers.arxiv_2510_14020.theorem1_a_range`, `Papers.arxiv_2510_14020.theorem1_b_range`, `Papers.arxiv_2510_14020.theorem1_b`.
- **Observations 1–3** (`1.Probabilistic_Sequence.tex`): `Papers.arxiv_2510_14020.obs1_renewalProb_eq_of_recurrence`, `Papers.arxiv_2510_14020.obs1_existsUnique_of_isProperDiscreteRenewalKernel`, `Papers.arxiv_2510_14020.obs1_renewalProb_pos_of_pos_one`, `Papers.arxiv_2510_14020.obs2_convolution_nat`, `Papers.arxiv_2510_14020.obs2_renewalConv`, `Papers.arxiv_2510_14020.obs3_theorem1_a_bounded_support`, `Papers.arxiv_2510_14020.obs3_theorem1_b_bounded_support`, `Papers.arxiv_2510_14020.obs3_theorem1_b_range_bounded_support`.
- **Bounded-support convergence** (`2.Convergence.tex`, Theorem 2 & Eq. (1)):
  - Elementary proof (zero Blackwell): `Papers.arxiv_2510_14020.theorem2_elementary_of_pos_Icc`, `Papers.arxiv_2510_14020.fairDie_tendsto_two_sevenths`, `Papers.arxiv_2510_14020.fairDie_joint_witness`.
  - Sharp repaired theorem & necessity/sufficiency of aperiodicity: `Papers.arxiv_2510_14020.theorem2_repaired`, `Papers.arxiv_2510_14020.exists_tendsto_renewalProb_iff_isAperiodicJump_of_hasBoundedJumpSupport`, `Papers.arxiv_2510_14020.theorem2_iff_isAperiodicJump`, `Papers.arxiv_2510_14020.twoThree_tendsto_two_fifths`.
- **Unbounded convergence, generating functions & Markov chains** (`3.Background_and_History.tex`):
  - Erdős–Feller–Pollard theorem: `Papers.arxiv_2510_14020.erdos_feller_pollard_repaired`, `Papers.arxiv_2510_14020.erdos_feller_pollard_finite_mean`, `Papers.arxiv_2510_14020.erdos_feller_pollard_infinite_mean`, `Papers.arxiv_2510_14020.erdos_feller_pollard_iff_isAperiodicJump_of_finiteMean`, `Papers.arxiv_2510_14020.exists_tendsto_renewalProb_iff`, `Papers.arxiv_2510_14020.erdos_feller_pollard_iff`, `Papers.arxiv_2510_14020.heavyTail_tendsto_zero`, `Papers.arxiv_2510_14020.periodicEvenHeavyTail_tendsto_zero`, `Papers.arxiv_2510_14020.periodicEvenHeavyTail_witness`.
  - Generating functions (Eq. (5)): `Papers.arxiv_2510_14020.one_sub_jumpPowerSeries_mul_renewalPowerSeries`, `Papers.arxiv_2510_14020.renewalPowerSeries_eq_inv`, `Papers.arxiv_2510_14020.renewalDGF_eq_one_div_one_sub_jumpDGF`, `Papers.arxiv_2510_14020.oneSubJumpPoly_eval_eq_one_sub_jumpDGF`, `Papers.arxiv_2510_14020.renewalDGF_eq_one_div_oneSubJumpPoly_eval`.
  - Markov countdown kernel: `Papers.arxiv_2510_14020.renewalProb_eq_countdownKernel_pow`, `Papers.arxiv_2510_14020.tendsto_countdownKernel_of_isAperiodicJump`.

## Verification Commands

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system
```
