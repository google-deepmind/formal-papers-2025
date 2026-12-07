# Variational Principles for BS Dimension under Amenable Group Actions (`arXiv:2507.00703v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhongxuan Yang, *Variational principles for BS dimension under amenable group actions* (`1.tex`, `arXiv:2507.00703v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across 15 modular files under `Papers/arxiv_2507_00703/` and exported by `Papers/arxiv_2507_00703.lean`.

## Formalization Notes

All discrepancies below concern compiled statements and proofs in Zhongxuan Yang, *Variational principles for BS dimension under amenable group actions* (`1.tex`, `arXiv:2507.00703v2`). Every item is proved under standard Lean axioms, together with explicit compact dynamical counterexamples on canonical shift spaces showing why the omitted hypotheses or repairs are necessary.

### 1. Statement Discrepancies and Adjusted formulations

#### 1.1 Bowen's equations (`Theorem \ref{bowen}`, `1.tex:320-322`; `Theorem \ref{packing}`, `1.tex:1229-1231`)

- **Note**: Both theorems state that for any positive continuous function `Φ : X → ℝ` and subset `H ⊆ X`, `dim_H^{BS}(F, Φ) = t` (respectively `dim_H^{BSP}(F, Φ) = t`) where `t` is the unique root of `P_H^B(F, -tΦ) = 0` (respectively `P_H^P(F, -tΦ) = 0`), omitting two required hypotheses: nonemptiness of `H` and finiteness of the dimension (`< ⊤`).
  - When `H = ∅`, both `pesinPitskelPressure` and `packingPressure` evaluate to `⊥` (`-∞`) for every `t : ℝ`, so neither equation has a real root.
  - When `H` is nonempty and compact but has infinite BS or BS packing dimension (`= ⊤`), no real root `t` exists (`packingPressure` is `⊤` for all `t : ℝ`, and `pesinPitskelPressure` is never `0`).
- **Counterexamples (`Papers.arxiv_2507_00703` in `BowenErrataCounterexamples.lean`)**:
  - `empty_bsDim_and_pesinPitskelPressure` and `empty_bsPackingDim_and_packingPressure` on `(Multiplicative ℤ, ShiftSeq Bool)` with `stdFolner`, `Φ = 1`, and `H = ∅`.
  - `shiftSeq_unitInterval_bsDim_eq_top` and `shiftSeq_unitInterval_bsPackingDim_eq_top` on `(Multiplicative ℤ, ShiftSeq unitInterval)` with `stdFolner`, `Φ = 1`, and `H = Set.univ` (compact and nonempty).
- **Adjusted formulations (`BasicBS.lean`, `PackingBS.lean`)**:
  - `pesinPitskelPressure_neg_smul_eq_zero_iff` and `packingPressure_neg_smul_eq_zero_iff` characterize real roots under `H.Nonempty` as `0 ≤ t ∧ dim = ENNReal.ofReal t`.
  - `existsUnique_pesinPitskelPressure_eq_zero`, `bsDim_eq_ofReal_of_pesinPitskelPressure_eq_zero`, `existsUnique_packingPressure_eq_zero`, and `bsPackingDim_eq_ofReal_of_packingPressure_eq_zero` establish unique root existence under `H.Nonempty` and `bsDim F Φ H < ⊤` (respectively `bsPackingDim F Φ H < ⊤`). A finite positive witness with unique root `Real.log 2` is established in `shiftSeq_bool_variational_nonvacuous` (`PackingVariational.lean`).

#### 1.2 Fixed-scale supremum-evaluated Katok BS threshold (`Remark \ref{rem2.8}(2)`, `1.tex:481-483`)

- **Note**: `Remark \ref{rem2.8}(2)` states that at any fixed scale `ε > 0`, replacing center-evaluated orbit potential sums `\Phi_{F_{n_i}}(x_i)` by supremum-evaluated sums `\sup_{y ∈ B_{F_{n_i}}(x_i, ε)} \Phi_{F_{n_i}}(y)` yields the same Katok scale dimension `dim_μ^{\widetilde{K}}(F, Φ, ε) = lim_{δ → 0} \widetilde{Λ}_ε(μ, F, Φ, δ)` (also containing a typographical duplication `\lim_{δ→0}\lim_{δ→0}` in `1.tex:483`). Unlike covers of a target set `H`, arbitrary `(1 - δ)`-measure covers can place centers outside the support of `μ` where `Φ` takes larger values on the Bowen ball than at the support, creating a strict gap at fixed `ε > 0`.
- **Counterexample (`BowenErrataCounterexamples.lean`)**: `exists_fixedScale_counterexample_rem28` constructs `(Multiplicative ℤ, ShiftSeq Bool × unitInterval)` with `stdFolner`, a positive continuous potential `remPot`, and a Borel probability measure `remMeas` concentrated on `ShiftSeq Bool × {0}` such that at `ε = 3 / 4`,
  `katokBSScaleDim stdFolner remPot remMeas (3 / 4) ≥ ENNReal.ofReal (Real.log 2) > ENNReal.ofReal (Real.log 2 / 2) ≥ ⨆ δ ∈ Set.Ioo 0 1, altKatokBSScaleThreshold stdFolner remPot remMeas (3 / 4) δ`.
- **Adjusted formulations (`BowenErrataCounterexamples.lean`, `MeasureBS.lean`)**:
  - `katokBSDim_eq_iSup_altKatokBSScaleThreshold` proves that the supremum-evaluated Katok threshold agrees with `katokBSDim F Φ μ` upon taking the global scale limit `ε → 0⁺`.
  - Downstream `Proposition \ref{prop 2.5}` (`lowerMeasureBSDim_le_katokBSDim` in `MeasureBS.lean`), whose informal proof (`1.tex:581`) invoked `Remark \ref{rem2.8}`, is proved directly in terms of center-evaluated `katokBSScaleThreshold` without passing through fixed-scale `altKatokBSScaleThreshold`.

#### 1.3 Superlogarithmic Følner growth in BS Billingsley and variational theorems (`Theorem \ref{billing-1}(1)`, `1.tex:1053`; `Theorem \ref{thm3.5}`, `1.tex:844-849`; `Theorem \ref{main thm1}`, `1.tex:137-145, 854-861`)

- **Note**: `Theorem \ref{billing-1}(1)`, `Theorem \ref{thm3.5}`, and `Theorem \ref{main thm1}` (`= \ref{m1}`) assume only that `F` is a Følner sequence with `|F_n| → ∞`, omitting the superlogarithmic growth hypothesis `|F_n| / log n → ∞` explicitly required in `Proposition \ref{equality-1}` (`1.tex:639-643`), `Theorem \ref{billing-2}` (`1.tex:1309`), and `Theorem \ref{thm 1.1}` (`1.tex:159, 1411`). Without `|F_n| / log n → ∞`, polynomial tail weights `1 / ((n + 1)(n + 2))` or `n`-indexed exponential series `∑ e^{-s |F_n|}` need not converge against `e^{-θ |F_n|}`, allowing countable/slow-growing Bowen balls at large indices to collapse all measure-theoretic dimensions while keeping positive topological BS dimension.
- **Counterexample (`SlowFolnerCounterexamples.lean`)**: `exists_compact_slowFolner_counterexample_billing1_and_m1` constructs a Følner sequence `slowFolner` on `Multiplicative ℤ` of logarithmic block length (`¬ (|F n| / log n → ∞)`), a nonempty compact subset `slowSet ⊆ ShiftSeq Bool`, and `μ₀ = Measure.dirac zeroShift` concentrated on `slowSet` such that:
  - `∀ x ∈ slowSet, lowerLocalMeasureBS slowFolner 1 μ₀ x = 0`, yet `ENNReal.ofReal (Real.log 2) ≤ bsDim slowFolner 1 slowSet` (disproving unguarded `Theorem \ref{billing-1}(1)`);
  - for every Borel probability measure `μ` with `μ slowSet = 1`, `lowerMeasureBSDim slowFolner 1 μ = 0`, `measureBSDim slowFolner 1 μ = 0`, and `katokBSDim slowFolner 1 μ = 0`, so all three variational suprema vanish strictly below `bsDim slowFolner 1 slowSet` (disproving unguarded `Theorem \ref{thm3.5}` and `Theorem \ref{main thm1}` / `\ref{m1}`).
- **Adjusted formulations (`VariationalBS.lean`)**:
  - `bsDim_le_of_lowerLocalMeasureBS_le`, `bsDim_eq_of_lowerLocalMeasureBS_eq`, `bsDim_eq_iSup_lowerMeasureBSDim`, `bsDim_eq_iSup_measureBSDim`, `bsDim_eq_iSup_katokBSDim`, `variational_principle_bsDim`, and `variational_principle_bsDim_one` add `Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop`.
  - The lower Billingsley bound `Theorem \ref{billing-1}(2)` (`le_bsDim_of_le_lowerLocalMeasureBS`) requires only `∀ n, (F n).Nonempty` and needs no superlogarithmic growth rate.

#### 1.4 Superlogarithmic Følner growth in `Proposition \ref{prop 2.13}` (`1.tex:1385-1388`)

- **Note**: The statement of `Proposition \ref{prop 2.13}` (`\overline{P}_μ^{BK}(F, Φ) ≤ dim_μ^{KP}(F, Φ)`) omits `|F_n| / log n → ∞`, even though its own proof (`1.tex:1399`) directly invokes `Theorem \ref{billing-2}`, which assumes `|F_n| / log n → ∞` (`1.tex:1309`).
- **Counterexample (`SlowFolnerCounterexamples.lean`)**: `exists_slowFolner_counterexample_prop213` constructs a Følner sequence `packFolner` on `Multiplicative ℤ` with logarithmic block length and an independent one-bit-per-block Bernoulli product measure `packMeas` on `ShiftSeq Bool` satisfying `katokBSPackingDim packFolner 1 packMeas = 0` while `1 ≤ upperMeasureBSDim packFolner 1 packMeas`.
- **Adjusted formulations (`MeasureBSPacking.lean`)**: `upperMeasureBSDim_le_katokBSPackingDim` and `upperMeasureBSDim_le_measureBSPackingDim` add `Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop`.

### 2. Minor Typesetting and Proof-Step Formalization Notes

- **Cross-branch Bowen-ball separation in the Cantor tree (`1.tex:1515, 1548`)**: In Steps 2 and 3 of the upper bound proof of `Theorem \ref{thm 1.1}`, `1.tex` constructs `E_{p+1}(x)` independently for each `x ∈ K_p` and then asserts that `{\overline{B}_{F_{m_{p+1}(y)}}(y, ε) : y ∈ K_{p+1}}` are pairwise disjoint across distinct parent branches `x ≠ x'`. Without nested Følner sets (`F_n ⊆ F_{n+1}`), Bowen balls centered at points from different branches and different Følner horizons `m_{p+1}(y)` need not be disjoint. In `PackingTreeLevel.lean`, `exists_next_packingLevel_list` resolves this by extracting branches sequentially and pruning sub-packings via pigeonhole to enforce center-exclusion separation (`y₂ ∉ actionBowenClosedBall (F (m_{p+1} y₁)) y₁ ε`), which suffices for small-ball separation and potential isolation in `exists_pos_pairwise_separated_closedBall_and_potential`.
- **Stray scale argument in `Theorem \ref{m3}` / `Theorem \ref{thm 1.1}` (`1.tex:163, 1415`)**: The middle line writes `dim_μ^{\widetilde{BSP}}(\{F_n\}, Φ, ε)` with an extraneous `, ε`; as stated in `1.tex:1426`, the theorem holds for the scale-limit measure BS packing dimension `measureBSPackingDim F Φ μ` (`bsPackingDim_eq_iSup_measureBSPackingDim` in `PackingVariational.lean`).
- **Typographical sign in `Lemma \ref{lem 3.1}` proof (`1.tex:1438, 1440`)**: The proof prints `e^{|F_{N_1}| \hat{Φ} s}` instead of `e^{-|F_{N_1}| \hat{Φ} s}`; the statement of `Lemma \ref{lem 3.1}` (`1.tex:1432-1436`) is sound (`exists_finset_disjoint_altBSPack_sum_mem_Ioo` and `exists_finset_disjoint_bsPack_sum_mem_Ioo` in `PackingTreeCore.lean`).
- **Borel `G_δ` hulls without assuming measure completeness (`Theorem \ref{inverse}`, `1.tex:934-943`; `Theorem \ref{inverse-packing}`, `1.tex:1617-1626`)**: Before taking countable intersections over full-measure subsets `H_j`, `MeasureBS.lean` and `MeasureBSPacking.lean` replace each `H_j` by a measurable superset of equal scale dimension (`exists_measurableSet_superset_bsScaleDim_eq`, `exists_measurableSet_superset_bsPackingScaleDim_eq`), avoiding any completeness assumption on `μ`.
- **LaTeX structural typo (`1.tex:1407-1420`)**: `\section{Variational principle for BS packing dimension under amenable group actions}` and `Theorem \ref{thm 1.1}` appear inside the unclosed `\begin{proof}...\end{proof}` of `Proposition \ref{prop 2.13}`; all statements are separated cleanly in the Lean modules.

## Source & Attribution

- **Title**: *Variational principles for BS dimension under amenable group actions*
- **Author**: Zhongxuan Yang (College of Mathematics and Statistics, Chongqing University)
- **Source**: [https://arxiv.org/abs/2507.00703](https://arxiv.org/abs/2507.00703) (`arXiv:2507.00703v2`, `math.DS`, 2025-07-07)
- **Source Paper License**: CC0 1.0 Universal (Public Domain Dedication) — [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) ([legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)). No copyright restrictions are retained by the original author on the source manuscript.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see Section 4(b) of CC0 1.0 Universal, [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization in `Papers/arxiv_2507_00703.lean` and `Papers/arxiv_2507_00703/*.lean`, together with `README.md`, is an AI-generated adaptation derived from `arXiv:2507.00703v2`. No endorsement by or affiliation with the original author is implied.

## Scope and Repaired Statement Conditions

All definitions, propositions, lemmas, and theorems in `1.tex` (`arXiv:2507.00703v2`) are formalized under standard Lean axioms, incorporating the sharp missing hypotheses documented with explicit compact shift counterexamples in `## Formalization Notes`:

- **Bowen's equations (`Theorem \ref{bowen}`, `Theorem \ref{packing}`)**: formalized as full root characterizations (`pesinPitskelPressure_neg_smul_eq_zero_iff`, `packingPressure_neg_smul_eq_zero_iff`) and unique existence under `H.Nonempty` and finite dimension (`< ⊤`).
- **Fixed-scale vs. scale-limit Katok threshold (`Remark \ref{rem2.8}(2)`)**: disproved at fixed scale `ε = 3 / 4` (`exists_fixedScale_counterexample_rem28`), amended in the `ε → 0⁺` limit (`katokBSDim_eq_iSup_altKatokBSScaleThreshold`), and avoided in `Proposition \ref{prop 2.5}` (`lowerMeasureBSDim_le_katokBSDim`).
- **Superlogarithmic Følner growth (`|F n| / log n → ∞`)**: required and enforced in `Theorem \ref{billing-1}(1)`, `Theorem \ref{thm3.5}`, `Theorem \ref{main thm1}` (`= \ref{m1}`), `Proposition \ref{prop 2.13}`, `Theorem \ref{billing-2}`, and `Theorem \ref{thm 1.1}` (`= \ref{m3}`), with slow-Følner counterexamples proved for the unguarded BS Billingsley/variational statements and `Proposition \ref{prop 2.13}`.
- **Generalization to monoid actions**: most results depend only on continuous `[Monoid G]` actions (`MulAction G X`, `[ContinuousConstSMul G X]`) together with the relevant explicit Følner growth conditions (`∀ n, (F n).Nonempty`, `Tendsto (fun n ↦ (F n).card) atTop atTop`, or `Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop`), strictly generalizing `[Group G]` + `IsFolnerSeq F`. In addition, `IsFolnerSeq.tendsto_card` (`Defs.lean`) and `IsFolnerSeq.isFoelner` (`MeasureBS.lean`) bridge `IsFolnerSeq` to infinite-group cardinality growth and Mathlib's `Group.IsFoelner`.
- **Non-vacuity on intended dynamical domains**: `shiftSeq_bool_variational_nonvacuous` (`PackingVariational.lean`) verifies that `(Multiplicative ℤ, ShiftSeq Bool)` with `stdFolner`, unit potential `1`, and `H = Set.univ` jointly satisfies every standing and amended hypothesis (`IsFolnerSeq`, `|F n| / log n → ∞`, `IsCompact`, `AnalyticSet`, `Nonempty`, `0 < bsDim = bsPackingDim = ENNReal.ofReal (Real.log 2) < ⊤`, and unique Bowen roots).

## Module Map (`Papers.arxiv_2507_00703`)

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Definitions `§1–§5` (`\ref{bs}`, `\ref{weighted}`, `\ref{def 2.6}`, `\ref{def 2.7}`, `\ref{def 5.5}`, `\ref{def 5.6}`) | `IsFolnerSeq`, `actionBowenClosedBall`, `orbitPotentialSum`, `pesinPitskelPressure`, `packingPressure`, `bsDim`, `altBSDim`, `bsPackingDim`, `altBSPackingDim`, `lowerLocalMeasureBS`, `upperLocalMeasureBS`, `lowerMeasureBSDim`, `upperMeasureBSDim`, `katokBSDim`, `measureBSDim`, `katokBSPackingDim`, `measureBSPackingDim`, `weightedBSDim` |
| `BasicBS.lean` | `Proposition \ref{inter}`, `Proposition \ref{prop 2.21}`, `Theorem \ref{bowen}`, `Lemma \ref{cover}` | `exists_finset_ball_five_cover`, `bsDim_eq_altBSDim`, `bsDim_mono`, `bsDim_iUnion_eq_iSup`, `pesinPitskelPressure_neg_smul_eq_zero_iff`, `existsUnique_pesinPitskelPressure_eq_zero` |
| `WeightedDim.lean` | `Proposition \ref{inter-1}`, `Proposition \ref{equality-1}`, dynamical Frostman lemma | `weightedBSDim_eq_altWeightedBSDim`, `bsDim_eq_weightedBSDim`, `exists_probabilityMeasure_actionBowenBall_le_of_weightedBSPremeasure_pos` |
| `MeasureBS.lean` | `Remark \ref{rem2.8}(1)`, `Theorem \ref{equ}`, `Proposition \ref{prop 2.5}`, `Theorem \ref{inverse}` (`= \ref{m2}`) | `IsFolnerSeq.isFoelner`, `measureBSDim_eq_iSup_bsScaleDim`, `measureBSDim_eq_katokBSDim`, `lowerMeasureBSDim_le_katokBSDim`, `iSup_iInf_bsScaleDim_eq_measureBSDim`, `measureBSDim_eq_iInf_bsDim`, `inverse_variational_principle_bsDim` |
| `VariationalBS.lean` | `Theorem \ref{billing-1}`, `Theorem \ref{thm3.5}`, `Theorem \ref{main thm1}` (`= \ref{m1}`), `Φ = 1` remark | `bsDim_le_of_lowerLocalMeasureBS_le`, `le_bsDim_of_le_lowerLocalMeasureBS`, `bsDim_eq_of_lowerLocalMeasureBS_eq`, `bsDim_eq_iSup_lowerMeasureBSDim`, `bsDim_eq_iSup_measureBSDim`, `bsDim_eq_iSup_katokBSDim`, `variational_principle_bsDim`, `variational_principle_bsDim_one` |
| `PackingBS.lean` | `Proposition \ref{inter-1-1}`, `Proposition \ref{prop 5.2}`, `Proposition \ref{prop 2.211}`, `Theorem \ref{packing}` | `bsPackingDim_eq_altBSPackingDim`, `bsDim_le_bsPackingDim`, `bsPackingDim_mono`, `bsPackingDim_iUnion_eq_iSup`, `packingPressure_neg_smul_eq_zero_iff`, `existsUnique_packingPressure_eq_zero` |
| `MeasureBSPacking.lean` | `Proposition \ref{prop 2.10}`, `Theorem \ref{billing-2}`, `Proposition \ref{prop 2.13}`, `Theorem \ref{inverse-packing}` (`= \ref{m4}`) | `katokBSPackingScaleDim_eq_measureBSPackingScaleDim`, `measureBSPackingDim_eq_katokBSPackingDim`, `bsPackingDim_eq_of_upperLocalMeasureBS_eq`, `upperMeasureBSDim_le_katokBSPackingDim`, `upperMeasureBSDim_le_measureBSPackingDim`, `inverse_variational_principle_bsPackingDim` |
| `ShiftSpace.lean` | Shift dynamical carriers and Følner intervals | `ShiftSeq`, `shiftSeqHomeomorph`, `stdFolner`, `isFolnerSeq_stdFolner`, `tendsto_card_stdFolner_div_log` |
| `BowenErrataCounterexamples.lean` | Counterexamples and scale-limit repair (`## Formalization Notes` §§1.1–1.2) | `empty_bsDim_and_pesinPitskelPressure`, `empty_bsPackingDim_and_packingPressure`, `shiftSeq_unitInterval_bsDim_eq_top`, `shiftSeq_unitInterval_bsPackingDim_eq_top`, `exists_fixedScale_counterexample_rem28`, `katokBSDim_eq_iSup_altKatokBSScaleThreshold` |
| `SlowFolnerCounterexamples.lean` | Slow-Følner counterexamples (`## Formalization Notes` §§1.3–1.4) | `exists_compact_slowFolner_counterexample_billing1_and_m1`, `exists_slowFolner_counterexample_prop213` |
| `PackingTreeCore.lean` | `Lemma \ref{lem 3.1}`, Lindelöf core, separation preliminaries | `exists_finset_disjoint_altBSPack_sum_mem_Ioo`, `exists_finset_disjoint_bsPack_sum_mem_Ioo`, `exists_lindelof_core_altBSPackingOuterMeasure` |
| `PackingTreeLevel.lean` | Sequential center-exclusion branch extraction | `exists_pos_pairwise_separated_closedBall_and_potential`, `exists_next_packingLevel_list` |
| `PackingTreeBuilder.lean` | Analytic-set Cantor tree construction | `exists_packingTree_levels` |
| `PackingTree.lean` | Weak-* Frostman limit measure on analytic subsets | `exists_compact_subset_measure_upperMeasureBSDim_ge` |
| `PackingVariational.lean` | `Theorem \ref{thm 1.1}` (`= \ref{m3}`), `Φ = 1` remark, joint non-vacuity witness | `bsPackingDim_eq_iSup_upperMeasureBSDim`, `bsPackingDim_eq_iSup_measureBSPackingDim`, `bsPackingDim_eq_iSup_katokBSPackingDim`, `variational_principle_bsPackingDim`, `variational_principle_bsPackingDim_one`, `shiftSeq_bool_variational_nonvacuous` |
