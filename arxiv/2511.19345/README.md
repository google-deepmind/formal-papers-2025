# Formalization of *An optimization-based approach to ranking aggregation with weak order outputs*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Juan A. Aledo, Concepción Domínguez, Juan de Dios Jaime-Alcántara, and Mercedes Landete, *An optimization-based approach to ranking aggregation with weak order outputs* (`arXiv:2511.19345v2`).

## Formalization Notes

Notes on source discrepancies encountered while formalizing Juan A. Aledo, Concepción Domínguez, Juan de Dios Jaime-Alcántara, and Mercedes Landete, *An optimization-based approach to ranking aggregation with weak order outputs* (`arXiv:2511.19345v2`, `main.tex`).

### 1. Example 4 Unconstrained OBOP Objective Value (`main.tex:750`)

- **Location**: `main.tex:750` in Example 4 (§4.2, `arXiv:2511.19345v2`).
- **Source statement**: For the 10-item pair order matrix `C` (`ex4Mat` / `ex4C`), the text states that solving the unconstrained OBOP yields two optimal weak orders, `6 | 9 | 5 | 3 7 | 1 | 4 | 2 | 10 | 8` (`ex4Opt1`) and `6 | 9 | 5 | 3 | 7 | 1 | 4 | 2 | 10 | 8` (`ex4Opt2`), "both with objective value `13.14`."
- **Note**: Under the paper's OBOP objective
  $$D(B, C) = \sum_{r=1}^n \sum_{s=1}^n |b_{rs} - c_{rs}| = 2 \sum_{1 \le r < s \le n} |b_{rs} - c_{rs}|$$
  (§3; Eq. (2) in Proposition 1), both `ex4Opt1` and `ex4Opt2` have objective value `26.26`, not `13.14` (and `26.26 / 2 = 13.13`, whereas all other objectives reported in Example 4—`28.9`, `29.1`, `30.1`, `31.38`, and `32.06`—follow the full `D(B, C)` normalization with the factor of `2`).
- **Formal disproof and adjusted formulation** (in [Papers/arxiv_2511_19345/Counterexamples.lean](Papers/arxiv_2511_19345/Counterexamples.lean), under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`):
  - `Papers.arxiv_2511_19345.ex4_obopDist_ge`: `∀ B : BucketOrder 10, 26.26 ≤ obopDist B.bucketMatrix ex4C`.
  - `Papers.arxiv_2511_19345.ex4_claimed_value_false`: `∀ B : BucketOrder 10, obopDist B.bucketMatrix ex4C ≠ 13.14`.
  - `Papers.arxiv_2511_19345.ex4Opt1_obopDist` and `Papers.arxiv_2511_19345.ex4Opt2_obopDist`: both `ex4Opt1` and `ex4Opt2` evaluate to `26.26`.
  - `Papers.arxiv_2511_19345.ex4Opt1_isOBOPOptimal`, `Papers.arxiv_2511_19345.ex4Opt2_isOBOPOptimal`, and `Papers.arxiv_2511_19345.ex4_all_optima`: `26.26` is the true unconstrained global minimum of `obopDist · ex4C`, and `ex4Opt1` and `ex4Opt2` are the exact and unique global optima.
- **Downstream status**: All remaining values and optimality claims in Example 4 (`28.9` for `ex4TCU6`, `29.1` for `ex4Trunc1`/`ex4Trunc2` and every tail matching `ex4TruncTail`, `30.1` for `ex4TCU3`, `31.38` for `ex4TwoBkt3`, and `32.06` for `ex4Split3`) hold verbatim under `D(B, C)` and are proved in full.

## Source & Attribution

- **Title**: *An optimization-based approach to ranking aggregation with weak order outputs*
- **Author(s)**: Juan A. Aledo, Concepción Domínguez, Juan de Dios Jaime-Alcántara, Mercedes Landete
- **Copyright**: Copyright © 2025 Juan A. Aledo, Concepción Domínguez, Juan de Dios Jaime-Alcántara, Mercedes Landete (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.19345 (`arXiv:2511.19345v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, integer and mixed-integer linear programming formulations, structural equivalences, remarks, and illustrative examples compiled in `main.tex` are formalized inside `namespace Papers.arxiv_2511_19345` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero extra axioms.

- **Example 4 objective value discrepancy (`main.tex:750`)**: In Example 4 (§4.2), the source preprint lists the unconstrained optimal OBOP objective value as `13.14`, whereas under the paper's distance `D(B, C)` both unique global optima `ex4Opt1` and `ex4Opt2` attain `26.26`. We formally refute `13.14` (`Papers.arxiv_2511_19345.ex4_claimed_value_false`) and prove the sharp minimum `26.26` and exact uniqueness of `{ex4Opt1, ex4Opt2}` (`ex4Opt1_obopDist`, `ex4Opt2_obopDist`, `ex4_all_optima`), while verifying all remaining Example 4 comparisons (`28.9`, `29.1`, `30.1`, `31.38`, `32.06`) in full. See `## Formalization Notes`.
- **Empirical figures (§5.2)**: Figures 1–3 plot computational experiment outcomes on `BOX-42-*` benchmark instances and do not enter any mathematical definitions, theorems, or proofs.

## Indexing Convention & Canonical Carriers

In `main.tex`, items are `1`-indexed (`1, …, n`). In Lean, items are represented canonically by `Fin n` (`0`-indexed, so item `r` in the text corresponds to `r - 1 : Fin n`). Weak orders are modeled both via binary precedence-or-tie matrices `Matrix (Fin n) (Fin n) ℝ`, bridged to `IsPreorder` / `Std.Total`, `Order.IsPreferenceRel` (`PaperLib.Order.Extension.PreferenceContour`), `GameTheory.WeakOrderPref (Fin n)` (`PaperLib.Optimization.GameTheory.SocialChoice`), and `Antisymmetrization`, and via `BucketOrder n`, bridged to `Finpartition (Finset.univ : Finset (Fin n))` and `Composition n`.

## Module Map

- [Papers/arxiv_2511_19345.lean](Papers/arxiv_2511_19345/): umbrella module importing all twelve submodules.
- [Papers/arxiv_2511_19345/Defs.lean](Papers/arxiv_2511_19345/Defs.lean): binary weak-order feasibility (`IsWeakOrderFeasible`), `IsPreorder` / `Std.Total` / `GameTheory.WeakOrderPref` correspondence (`weakOrderRel`, `weakOrderMatrixOfRel`, `IsWeakOrderFeasible.toWeakOrderPref`), linear-order specialization (`IsLinearOrderFeasible`), and Hamming-distance solution-exclusion cuts (`exclusionCutSum`, `one_le_exclusionCutSum_iff`, `forall_le_exclusionCutSum_iff`).
- [Papers/arxiv_2511_19345/BucketOrder.lean](Papers/arxiv_2511_19345/BucketOrder.lean): ordered bucket partitions (`BucketOrder`), bridges to `Finpartition` and `Composition n`, and canonical equivalence with off-diagonal classes of feasible weak-order matrices (`BucketOrder.ofWeakOrderFeasible`).
- [Papers/arxiv_2511_19345/OBOPFormulation.lean](Papers/arxiv_2511_19345/OBOPFormulation.lean): bucket matrices (`BucketOrder.bucketMatrix`), pair order matrices (`IsPairOrderMatrix`, `pairwiseCountMatrix`, `empiricalPairOrderMatrix`), OBOP distance (`obopDist`), Proposition 1 and Eq. (2) (`obopDist_eq_obopObjectiveUpperSum`), exactness of the MILP (`isOBOPMILPOptimal_iff`), scaling invariance (`isOBOPMILPOptimal_iff_unscaled`), affine linearization (`obopDist_eq_obopLinearForm`), and lazy branch-and-cut exactness (`lazy_branch_and_cut_certifies_optimal`).
- [Papers/arxiv_2511_19345/FixedBuckets.lean](Papers/arxiv_2511_19345/FixedBuckets.lean): assignment-based (`IsPBucketAssignFeasible`, `IsPrescribedSizeAssignFeasible`) and representative-based (`IsPBucketRepFeasible`, `IsPBucketRepAltFeasible`, `IsEqualSizeRepFeasible`) `p`-bucket models, continuous-`x` relaxation exactness, valid inequalities, MILP optimality (`IsPBucketOBOPOptimal`, `IsPrescribedSizeOBOPOptimal`, `IsPBucketRepFeasible.isPBucketOBOPOptimal_of_milp`, `IsEqualSizeRepFeasible.isPrescribedSizeOBOPOptimal_of_milp`), and canonical three-bucket sizes (`threeBucketSizes_spec`).
- [Papers/arxiv_2511_19345/TailAndFairness.lean](Papers/arxiv_2511_19345/TailAndFairness.lean): Tail-Collapsed Upper-`k` feasibility (`IsTCUFeasible`, `BucketOrder.HasTailSize`, `isTCUFeasible_iff_exists_bucketOrder`), OBOP-to-TCU transfer (`IsOBOPOptimal.isTCUOBOPOptimal_lastBucket`), cumulative prefix fairness (`HasIntegerPrefixFairness`, `BucketOrder.HasPrefixFairness`), parameter consistency (`prefix_fairness_parameter_consistency`), exact integer linearization (`HasLinearizedFairness`, `hasIntegerPrefixFairness_iff_hasLinearizedFairness`), `n`-bucket fairness MILP exactness (`isFairnessModelFeasible_iff_exists_bucketOrder`, `fairOBOP_eq_obop_iff`), combined variants (`IsPBucketFairFeasible`, `IsPrescribedSizeFairFeasible`, `isPrescribedSizeFairFeasible_iff_exists_bucketOrder`, `IsTCUFairFeasible`), and §5.2.4 group partitions (`globalPropBounds`, `indexThresholdPartition`, `residueModThreePartition`).
- [Papers/arxiv_2511_19345/DualCertificates.lean](Papers/arxiv_2511_19345/DualCertificates.lean): integer (`×100`) scaling (`scaledMatrix`, `IsNatPairOrder`), computable cost evaluation (`natCostOfIdx`, `obopDist_bucketMatrix_scaledMatrix_eq`), and LP dual lower-bound and strict uniqueness verifiers (`checkDual`, `obopDist_ge_of_checkDual`, `checkDualStrict`, `bucketIdx_le_iff_of_checkDualStrict`).
- [Papers/arxiv_2511_19345/SubsetBounds.lean](Papers/arxiv_2511_19345/SubsetBounds.lean): bitmask subset arithmetic (`finsetMask`, `submasks`, `maskPairLB`), prefix-suffix bounds (`prefix_suffix_cost_ge`), TCU-`k` submatrix dual verifiers (`checkTCUTailsWithDuals`, `checkTCUTails3`), and two-bucket prescribed-size verifier (`checkTwoBucketSizes`).
- [Papers/arxiv_2511_19345/BranchAndBound.lean](Papers/arxiv_2511_19345/BranchAndBound.lean): bitmask branch-and-bound verifiers and soundness proofs for fixed-`p` OBOP (`checkPBucketBnB`, `pBucket_obopDist_ge_of_checkBnB`), prescribed-size OBOP (`checkSizesBnB`, `sizes_obopDist_ge_of_checkBnB`), and balanced half-proportion Fair OBOP (`checkFairBnB`, `fair_obopDist_ge_of_checkBnB`, `fair_unique_of_checkBnB`).
- [Papers/arxiv_2511_19345/RunningExampleCerts.lean](Papers/arxiv_2511_19345/RunningExampleCerts.lean): `8 × 8` matrix `ex1Mat` and decidable LP dual, TCU-`k`, and branch-and-bound certificates for Examples 1, 2, 3, and 6.
- [Papers/arxiv_2511_19345/RunningExample.lean](Papers/arxiv_2511_19345/RunningExample.lean): exact optimality and uniqueness proofs for Example 1 (`ex1Opt`, `ex1Opt_isOBOPOptimal`, `ex1Opt_unique`), Example 2 (`ex2P2`, `ex2P5`, `ex2Eq24`, `ex2Eq42`, `ex2Q134`, `ex2Q1223`), Example 3 (`ex3K4`, `ex3K7`, `ex3K6_isTCUOBOPOptimal`), and Example 6 (`ex6Groups`, `ex6Opt`, `ex6Opt_isFairOBOPOptimal`, `ex6Opt_unique`, `ex1Opt_not_fair`).
- [Papers/arxiv_2511_19345/CounterexamplesCerts.lean](Papers/arxiv_2511_19345/CounterexamplesCerts.lean): integer matrices `ex4Mat` and `ex7Mat` and decidable optimality/lower-bound certificates for Examples 4 and 7.
- [Papers/arxiv_2511_19345/Counterexamples.lean](Papers/arxiv_2511_19345/Counterexamples.lean): Example 4 disproof and repair (`ex4_claimed_value_false`, `ex4_all_optima`, `ex4TCU6_isTCUOBOPOptimal`, `ex4TruncTail_obopDist_ge`, `ex4TCU3_isTCUOBOPOptimal`, `ex4TwoBkt3_isPrescribedSizeOBOPOptimal`, `ex4Split3_obopDist`), Example 5 fairness rounding and cumulative vs. per-bucket separation (`ex5OddPrefix_hasPrefixFairness`, `ex5OddPrefix_unrounded_ne`, `ex5PerBucket_local_fair`, `ex5PerBucket_not_hasPrefixFairness`, `ex5CumFair_hasPrefixFairness`), and Example 7 non-unimodality (`ex7P1`–`ex7P4`, `ex7_nonconsecutive_numBuckets`).

## Source Correspondence

| Source item (`main.tex`) | Description | Lean declaration(s) |
|:--- |:--- |:--- |
| §2 (Model (1), L321–360) | Weak-order IP, `WeakOrderPref` bridge, linear orders, exclusion cuts | `IsWeakOrderFeasible`, `weakOrderRel`, `IsWeakOrderFeasible.toWeakOrderPref`, `IsLinearOrderFeasible`, `one_le_exclusionCutSum_iff`, `forall_le_exclusionCutSum_iff` |
| §3 (Prop. 1, Eq. (2), Model (5), Remark 1) | Bucket orders, `D(B, C)`, pairwise reduction, exact MILP, scaling invariance | `BucketOrder`, `IsPairOrderMatrix`, `obopDist_eq_obopObjectiveUpperSum`, `isOBOPMILPOptimal_iff`, `isOBOPMILPOptimal_iff_unscaled` |
| §3.1 Example 1 (L462–482) | 8-item unconstrained OBOP optimum `10.78` and uniqueness | `ex1Opt_obopDist`, `ex1Opt_isOBOPOptimal`, `ex1Opt_unique` |
| §4.1 (Model (6), Props. 2–3, Model (8), Props. 4–5) | Assignment & representative `p`-bucket and prescribed/equal-size models & MILP exactness | `IsPBucketAssignFeasible`, `isPBucketAssignRelaxed_iff_isPBucketAssignFeasible`, `IsPrescribedSizeAssignFeasible`, `IsPBucketRepFeasible`, `IsPBucketRepFeasible.isPBucketOBOPOptimal_of_milp`, `isPBucketRepAltFeasible_iff_isPBucketRepFeasible`, `IsEqualSizeRepFeasible`, `IsEqualSizeRepFeasible.isPrescribedSizeOBOPOptimal_of_milp` |
| §4.1 Example 2 (L647–671) | Fixed-`p`, equal-size, and prescribed-size OBOP solutions | `ex2P2_isPBucketOBOPOptimal`, `ex2P4_isPBucketOBOPOptimal`, `ex2P5_isPBucketOBOPOptimal`, `ex2Eq24_isPrescribedSizeOBOPOptimal`, `ex2Eq42_isPrescribedSizeOBOPOptimal`, `ex2Q134_isPrescribedSizeOBOPOptimal`, `ex2Q1223_isPrescribedSizeOBOPOptimal`, `ex2Q2312_isPrescribedSizeOBOPOptimal` |
| §4.2 (Model (11), §5.2.3) | Tail-Collapsed Upper-`k` model and OBOP-to-TCU transfer | `IsTCUFeasible`, `isTCUFeasible_iff_exists_bucketOrder`, `IsOBOPOptimal.isTCUOBOPOptimal_lastBucket`, `IsTCUFeasible.isTCUOBOPOptimal_of_milp` |
| §4.2 Example 3 (L714–722) | TCU-`4` (`12.66`), TCU-`6` (`10.78`), TCU-`7` (`11.58`) optima | `ex3K4_isTCUOBOPOptimal`, `ex3K6_isTCUOBOPOptimal`, `ex3K7_isTCUOBOPOptimal` |
| §4.2 Example 4 (L726–781) | 10-item TCU vs. truncation/coarsening & Remark (`13.14` repaired to `26.26`) | `ex4_claimed_value_false`, `ex4_all_optima`, `ex4TCU6_isTCUOBOPOptimal`, `ex4TruncTail_obopDist_ge`, `ex4TCU3_isTCUOBOPOptimal`, `ex4TwoBkt3_isPrescribedSizeOBOPOptimal`, `ex4Split3_obopDist` |
| §4.3 Example 5 (L808–834) | Fairness rounding necessity & per-bucket vs. cumulative prefix separation | `ex5OddPrefix_hasPrefixFairness`, `ex5OddPrefix_unrounded_ne`, `ex5PerBucket_local_fair`, `ex5PerBucket_not_hasPrefixFairness`, `ex5CumFair_hasPrefixFairness` |
| §4.3 (Lemma 1, Eq. (13), Model (14), L836–969) | Parameter consistency, integer linearization, `n`-bucket Fair OBOP & variants | `prefix_fairness_parameter_consistency`, `hasIntegerPrefixFairness_iff_hasLinearizedFairness`, `isFairnessModelFeasible_iff_exists_bucketOrder`, `isPBucketFairFeasible_iff_exists_bucketOrder`, `isPrescribedSizeFairFeasible_iff_exists_bucketOrder`, `isTCUFairFeasible_iff_exists_bucketOrder` |
| §4.3 Example 6 (L934–946) | Balanced half-proportion Fair OBOP optimum `11.86`, uniqueness, `ex1Opt` infeasible | `ex6Opt_isFairOBOPOptimal`, `ex6Opt_unique`, `ex1Opt_not_fair` |
| §5.1–§5.2 (Example 7, §5.2.1–§5.2.4) | Lazy cut exactness, empirical matrix, `threeBucketSizes`, non-unimodality, group partitions, Fair OBOP inequality | `lazy_branch_and_cut_certifies_optimal`, `isPairOrderMatrix_empiricalPairOrderMatrix_pairwiseCount`, `threeBucketSizes_spec`, `ex7_nonconsecutive_numBuckets`, `indexThresholdPartition_isPartition`, `residueModThreePartition_isPartition`, `fairOBOP_eq_obop_iff` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
```
