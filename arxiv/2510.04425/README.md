# Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness (`arXiv:2510.04425`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Bo Li, Ankang Sun, Zunyu Wang, and Yu Zhou,
*Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness* (`arXiv:2510.04425`).
All main theorems, lemmas, propositions, claims, observations, algorithms, and the Lone Divider
counterexample are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness*
- **Author(s)**: Bo Li, Ankang Sun, Zunyu Wang, Yu Zhou
- **Copyright**: Copyright © 2025 Bo Li, Ankang Sun, Zunyu Wang, Yu Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.04425 (`arXiv:2510.04425v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- `CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`:
  `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` (`IsComplete`, `completeAllocations`,
  `ofAssignment`, `allocatedGoods`) and `Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation`
  (`bundleVal`, `roundRobin`, `isComplete_roundRobin`, `rrTurns`, `rrPick`, `rrRemaining`, `bestGood`).
- `Mathlib.Combinatorics.Hall.Finite`: `Finset.all_card_le_biUnion_card_iff_existsInjective'`
  (finite Hall marriage theorem, used for envy-free bipartite matchings in Algorithm 1).

## Module Layout

All declarations live in `namespace Papers.arxiv_2510_04425` and are re-exported by
[`Papers/arxiv_2510_04425.lean`](Papers/arxiv_2510_04425/):

- [`Defs.lean`](Papers/arxiv_2510_04425/Defs.lean): fair allocation instances (`FairAllocationInstance`), bin covering and
  bin packing feasibility/valuations/MMS (`CanCover`, `CanPack`, `coverVal`, `packCost`,
  `coverMMS`, `packMMS`), Definitions 1–4, identical ordering (`IsIDO`), Lemma 1 (IDO reductions),
  Observation 1, and the index-exchange pair-refinement lemma.
- [`CoveringCardinal.lean`](Papers/arxiv_2510_04425/CoveringCardinal.lean): Section 3 — finite Hall envy-free matchings,
  snake `n`-arrangement, Algorithm 1, Lemmas 2–3, exact-1 rescaling, and Theorem 1 (`2 / 3`-CMMS
  for bin covering).
- [`CoveringOrdinalBase.lean`](Papers/arxiv_2510_04425/CoveringOrdinalBase.lean),
  [`CoveringOrdinalWeight.lean`](Papers/arxiv_2510_04425/CoveringOrdinalWeight.lean), and
  [`CoveringOrdinal.lean`](Papers/arxiv_2510_04425/CoveringOrdinal.lean): Section 4 — large/medium/small classification,
  Round-Robin on IDO instances, Algorithm 2 (`synthesizedItems`), Claims 1–3, continuous
  piecewise-linear threshold weight analysis, and Theorem 2 (`(3 / 4, 7 / 4)`-OMMS for bin covering).
- [`PackingOrdinalAlg.lean`](Papers/arxiv_2510_04425/PackingOrdinalAlg.lean) and
  [`PackingOrdinal.lean`](Papers/arxiv_2510_04425/PackingOrdinal.lean): Section 5 — heavy/small decomposition, column
  `n`-arrangement, Algorithm 3 (`packingOrdinalRounds`, `packingOrdinalAlloc`), Propositions 1–2,
  Lemmas 4–5, and Theorem 3 (`(4 / 3, 4 / 3)`-OMMS for bin packing).
- [`Witnesses.lean`](Papers/arxiv_2510_04425/Witnesses.lean): Section 3 Lone Divider failure example (`main.tex:547-555`)
  and concrete non-degenerate heterogeneous non-vacuity witnesses for Theorems 1–3.

## Correspondence with `main.tex`

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2510_04425.*`) | Module |
| :--- | :--- | :--- |
| Definition 1 (`250-256`): `α`-CMMS (bin covering) | `FairAllocationInstance.IsCoveringCMMS` | `Defs.lean` |
| Definition 2 (`def:goods:ordinal`, `258-262`): `(α, c)`-OMMS (bin covering) | `FairAllocationInstance.IsCoveringOMMS` | `Defs.lean` |
| Definition 3 (`281-287`): `α`-CMMS (bin packing) | `FairAllocationInstance.IsPackingCMMS` | `Defs.lean` |
| Definition 4 (`def:chores:ordinal`, `289-293`): `(α, c)`-OMMS (bin packing) | `FairAllocationInstance.IsPackingOMMS` | `Defs.lean` |
| Lemma 1 (`306-309`): IDO reduction | `exists_coveringCMMS_of_ido`, `exists_coveringOMMS_of_ido`, `exists_packingCMMS_of_ido`, `exists_packingOMMS_of_ido` | `Defs.lean` |
| Theorem 1 (`thm:cover:cardinal`, `319-322`): `2 / 3`-CMMS (bin covering) | `exists_two_thirds_coveringCMMS` | `CoveringCardinal.lean` |
| Algorithm 1 (`alg:2/3-cardinal-goods`, `362-384`) | `exists_two_thirds_coveringCMMS_of_ido_exactOne` | `CoveringCardinal.lean` |
| Lemma 2 (`lem::cardinal-goods-l-1`, `389-391`): first-round parts | `first_round_parts_exists` | `CoveringCardinal.lean` |
| Observation 1 (`obs::cardinal-goods-H`, `400-402`): mirror pairing | `paired_antitone_sum_le_one` | `Defs.lean` |
| Lemma 3 (`lem::cardinal-goods-l-2`, `503-506`): subsequent-round parts | `subsequent_round_parts_exists` | `CoveringCardinal.lean` |
| Lone Divider failure example (`547-555`) | `lone_divider_fails_two_thirds_cmms` | `Witnesses.lean` |
| Theorem 2 (`thm:cover:ordinal`, `564-567`): `(3 / 4, 7 / 4)`-OMMS (bin covering) | `exists_three_quarters_coveringOMMS` | `CoveringOrdinal.lean` |
| Algorithm 2 (`alg:goods:synthesized`, `586-610`): synthesized items | `synthesizedItems`, `synthesizedItems_spec` | `CoveringOrdinalBase.lean` |
| Claim 1 (`clm:goods:case1:enough_small`, `648-661`) | `claim1_case1_enough_small` | `CoveringOrdinalBase.lean` |
| Claim 2 (`clm:goods:case2:large_medium_An`, `692-698`) | `claim2_case2_large_medium_le` | `CoveringOrdinalBase.lean` |
| Claim 3 (`clm:goods:case2:small`, `712-738`) | `claim3_case2_small_ge` | `CoveringOrdinalBase.lean` |
| Theorem 3 (`thm::4/3-chore`, `808-811`): `(4 / 3, 4 / 3)`-OMMS (bin packing) | `exists_four_thirds_packingOMMS` | `PackingOrdinal.lean` |
| Algorithm 3 (`alg:bin-packing-4/3`, `822-844`) | `packingOrdinalRounds`, `packingOrdinalAlloc` | `PackingOrdinalAlg.lean` |
| Proposition 1 (`prop:ak-add1`, `849-855`) | `prop_last_small_bound` | `PackingOrdinalAlg.lean` |
| Proposition 2 (`prop:ak-add2`, `857-859`) | `prop_earlier_bundle_gt` | `PackingOrdinalAlg.lean` |
| Lemma 4 (`lem::ak-add1`, `863-873`): completeness of Algorithm 3 | `packingOrdinalAlloc_isComplete` | `PackingOrdinalAlg.lean` |
| Lemma 5 (`lem::ak-llllast-1`, `883-900`): heavy-item cost `≤ κ_i + 2` | `packCost_bundle_heavy_le` | `PackingOrdinal.lean` |

## Proof Architecture

- **Explicit additive constants in OMMS definitions**: Definitions 2 and 4 (`IsCoveringOMMS` and
  `IsPackingOMMS`) take the multiplicative ratio `α` and additive constant `c` as explicit
  instance-independent parameters (`α = 3 / 4, c = 7 / 4` in Theorem 2 and `α = 4 / 3, c = 4 / 3`
  in Theorem 3), capturing the paper's constant-loss ordinal approximation guarantees without
  instance-dependent quantification.
- **Section 3 (Theorem 1)**: Zero-MMS agents (`κ_i = 0`) are separated before exact-1 bin
  rescaling (`exists_exactOne_rescaling`) and IDO reduction (`exists_coveringCMMS_of_ido`), so that
  exact-1 bins survive the IDO permutation. Lemma 2 is proved uniformly via the odd-sum parity
  identity of the snake `n`-arrangement (`snakePos_add_of_odd`) and Observation 1.
- **Section 4 (Theorem 2)**: Algorithm 2 and Claims 1–3 are formalized directly as stated. To
  obtain a uniform proof of Theorem 2 (`v_i(A_i) ≥ (3 / 4) κ_i - 7 / 4`) for Round-Robin on every
  IDO instance without assuming positivity of intermediate case denominators, we introduce the
  parameterized continuous piecewise-linear weight function `weightFn t` (`0 < t ≤ 1 / 3`), prove
  monotonicity, symmetry `W_t(x) + W_t(1 - x) = 1`, and superadditivity on unit-covered bins
  (`one_le_sum_weightFn_of_one_le_sum`), and establish the threshold weight theorem
  (`exists_threshold_weight_le_four_thirds_coverVal`) by walking across single-item threshold
  transitions.
- **Section 5 (Theorem 3)**: Algorithm 3 is formalized with explicit column-prefix and
  heavy-cleared invariants (`ColPrefixInv`, `HeavyClearedInv`), handling empty rounds and the
  small-MMS boundary cases `κ_i = 0` and `κ_i = 1` alongside the main Step 1–2 and reassignment
  argument.
