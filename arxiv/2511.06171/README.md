# Halfspaces Are Hard to Test with Relative Error (`arXiv:2511.06171`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Xi Chen, Anindya De, Yizhi Huang, Shivam Nadimpalli,
Rocco A. Servedio, and Tianqi Yang, *"Halfspaces are hard to test with relative error"*
(`arXiv:2511.06171`).

## Source & Attribution

- **Title**: *Halfspaces are hard to test with relative error*
- **Author(s)**: Xi Chen, Anindya De, Yizhi Huang, Shivam Nadimpalli, Rocco A. Servedio, Tianqi Yang
- **Copyright**: Copyright © 2026 Xi Chen, Anindya De, Yizhi Huang, Shivam Nadimpalli, Rocco A. Servedio, Tianqi Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06171 (`arXiv:2511.06171v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2511_06171.lean`: top-level re-export umbrella.
- `Papers/arxiv_2511_06171/Defs.lean`: Boolean hypercube operations (`BitString`, `xorBitString`, `hammingSphere`, `hammingBall`), relative-error distance (`relDist`, `relDistToClass`), halfspace class (`IsHalfspace`, reusing `Cslib.Circuits.Boolean.WeightedThreshold.IsLTF`), non-adaptive and adaptive relative-error testers (`DetNonAdaptiveTester`, `DetAdaptiveTester`, `IsRelativeErrorTester`, `IsAdaptiveRelativeErrorTester`, and adaptive-to-non-adaptive simulation), concrete parameters (`deltaParam`, `radiusParam`, `sampleParam`, `hyperplaneParam`, `queryParam`), and the yes-/no-distributions (`yesDist`, `noDist`).
- `Papers/arxiv_2511_06171/Params.lean`: asymptotic growth and decay estimates for all parameters.
- `Papers/arxiv_2511_06171/NoDistFar.lean`: Section 3.1 (good and violating 4-tuples, Claim 4, Claim 3, and Lemma 2 showing `Pr_{g ~ D_no}[reldist(g, LTF) ≥ 1 / 6400] ≥ 0.12`).
- `Papers/arxiv_2511_06171/SampleBasics.lean`: Section 3.2 sample distributions (`u`, `v`, `w`, `v*`, `w*`), sphere density (`eq:uv-close`), hypergeometric overlap tail, and small-overlap Rademacher separation.
- `Papers/arxiv_2511_06171/SampleCoupling.lean`: Section 3.2 rejection-sampling conditioning identities (`v*`, `w*`), XOR-invariance, and asymptotic decay of `sampleGoodEventError`.
- `Papers/arxiv_2511_06171/SampleIndist.lean`: Section 3.2 (Claim 6, Claim 7, and Lemma 5 proving `eq:uv-close` and `eq:vw-close`).
- `Papers/arxiv_2511_06171/TypicalTuples.lean`: Section 3.4 Part 1 (Definitions 9–10 for good pairs and typical tuples, binomial-flip conditioning, and Lemma 11).
- `Papers/arxiv_2511_06171/HypergeomBound.lean`: Section 3.4 Part 2 (Claim 13 hypergeometric point-mass bound and Case-2 four-binomial window stability).
- `Papers/arxiv_2511_06171/QueryHardness.lean`: Section 3.4 Part 2 (Lemma 12 Cases 1–2 and Lemma 8).
- `Papers/arxiv_2511_06171/MainTheorem.lean`: Section 3.3 coupling and indistinguishability (`detNonAdaptive_indistinguishable`), Theorem 1 (`theorem_boolean_ltf_lower_bound`), adaptive corollary (`corollary_boolean_ltf_adaptive_lower_bound`), and unconditional non-degenerate non-vacuity witnesses.

## Formalized Results Correspondence

| Paper Item | Source Location (`arXiv:2511.06171`) | Lean Declaration (`namespace Papers.arxiv_2511_06171`) |
|---|---|---|
| Theorem 1 (`thm:Boolean-lower`) | `sections/intro.tex:142-144` | `theorem_boolean_ltf_lower_bound` |
| Adaptive Corollary | `sections/intro.tex:146` | `corollary_boolean_ltf_adaptive_lower_bound` |
| Lemma 2 (`claim:no-LTF`) | `sections/Boolean-lower-bound.tex:161-165` | `prob_noDist_far_from_halfspace` |
| Claim 3 (`claim:prob-no-function-makes-4-tuple-violating`) | `sections/Boolean-lower-bound.tex:222-227` | `prob_good_four_tuple_violating` (`prob_good_four_tuple_violating_strong`) |
| Claim 4 (`claim:Omega-1-disjoint-good-4-tuples`) | `sections/Boolean-lower-bound.tex:228-231` | `exists_disjoint_good_four_tuples` |
| Lemma 5 (`claim:samp-distribution-similar`) | `sections/Boolean-lower-bound.tex:407-433` | `lemma_samp_distribution_similar` (`dist_uDist_vDist_le`) |
| Claim 6 (`claim:hehe2`) | `sections/Boolean-lower-bound.tex:519-528` | `claim_hehe2_dist`, `claim_hehe2_wellSeparated` |
| Claim 7 | `sections/Boolean-lower-bound.tex:596-598` | `claim_vStar_wStar_dist` |
| Lemma 8 (`lemma:maintechlower`) | `sections/Boolean-lower-bound.tex:765-774` | `lemma_maintechlower` |
| Definition 9 (`def:good`) | `sections/Boolean-lower-bound.tex:906-940` | `IsGoodTriple`, `IsGoodPair` |
| Definition 10 (`def:typical`) | `sections/Boolean-lower-bound.tex:942-947` | `IsTypical` |
| Lemma 11 (`lemma:easy1`) | `sections/Boolean-lower-bound.tex:1005-1009` | `prob_not_isTypical_le` (`prob_not_isTypical_superpoly`) |
| Lemma 12 (`lemma:easy2`) | `sections/Boolean-lower-bound.tex:1169-1177` | `prob_query_hits_sphere_and_good_le` |
| Claim 13 (`claim:simple1`) | `sections/Boolean-lower-bound.tex:1265-1267` | `hypergeom_point_mass_le` |
