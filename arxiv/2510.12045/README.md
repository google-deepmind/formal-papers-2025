# Over-Threshold Multiparty Private Set Intersection for Collaborative Network Intrusion Detection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Over-Threshold Multiparty Private Set Intersection for Collaborative Network Intrusion Detection*
- **Author(s)**: Onur Eren Arpaci, Raouf Boutaba, Florian Kerschbaum
- **Copyright**: Copyright © 2025 Onur Eren Arpaci, Raouf Boutaba, Florian Kerschbaum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12045v1 (`arXiv:2510.12045v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, algebraic primitives, hashing failure-probability analysis, computational and communication complexity theorems, and formal security analysis of Arpaci, Boutaba, and Kerschbaum (`arXiv:2510.12045v1`) in Lean 4 (`v4.36.0`) under `namespace Papers.arxiv_2510_12045`.

All positive results of the paper — Sections 2–5, Theorems 3–6, the two-party and full-threshold Corollary of Theorem 3, the Section 6.4 binomial bounds, and all four hashing optimization bounds of Appendix A — are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The two semi-honest security theorems (**Theorem 1** and **Theorem 2**) are formally refuted against the paper's ideal functionality $\mathcal{F}_{\mathrm{OT\text{-}MP\text{-}PSI}}$ (Figure 3) with explicit concrete, asymptotic, PRF-instantiated, and participant-side disproofs and standing-hypothesis non-vacuity witnesses.

## Axioms

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Proof hygiene**: Zero `sorry`, `admit`, or `native_decide`.

## Formalization Notes

1. **Semi-honest security of the OT-MP-PSI protocol (Theorems 1 & 2, §6.1, `main.tex:377-392`, `arXiv:2510.12045v1`)**:
   Both **Theorem 1** (`main.tex:377-380`, non-interactive deployment `k = 0`) and **Theorem 2** (`main.tex:389-392`, collusion-safe deployment `k ≥ 1`) are refuted against $\mathcal{F}_{\mathrm{OT\text{-}MP\text{-}PSI}}$ under zero collusion (honest-but-curious Aggregator or participant acting alone, all `k` key holders honest), equal public set sizes `|S_i| = M = 2`, and `|I| = 1`. No downstream results are omitted due to these refutations: Theorems 3–6, the Corollary of Theorem 3, the Section 5 / Appendix A hashing analysis, and the Section 6.4 binomial remarks are mathematically independent of Theorems 1–2 and are formalized in full.
   - **Aggregator view leakage (`main.tex:386`)**: In the proof of Theorem 1 (`main.tex:386`), the Aggregator simulator `SIM_A(r, B)` pads simulated participant sets with fresh independent dummy elements and asserts that *"the simulated `Shares` tables have the same probability distribution of successful reconstructions as the real ones."* When `t ≥ 3`, however, under-threshold overlap among non-intersection elements correlates hash-bin collisions across participants and changes the exact probability that an over-threshold element `0 ∈ I` survives unblocked in a given sub-table. Specifically, for `N = 3, t = 3, M = 2` on `Fin 4`, the profiles `aggSetsOverlap` (`S_0 = S_1 = {0, 1}, S_2 = {0, 2}`) and `aggSetsDisjoint` (`S_0 = {0, 1}, S_1 = {0, 3}, S_2 = {0, 2}`) have identical set sizes `|S_i| = 2`, identical over-threshold set `I = {0}`, and identical ideal outputs for every party under `otmppsiFunctionality` (`otmppsiFunctionality_agg_eq`, covering both set `B` and multiset `B`), yet the `O(1)` distinguisher `aggSubtable0Distinguisher` separates their real Aggregator views by at least `25 * (R - 1) / (432 * R) - 6 / q` (single insertion: `Papers.arxiv_2510_12045.refute_security_aggregator_single`, `Papers.arxiv_2510_12045.refute_security_aggregator_single_const`, giving `max Adv ≥ 1 / 120` for `R ≥ 2, q ≥ 500`) and `25 * (R - 1) / (2592 * R) - 6 / q` (double insertion: `Papers.arxiv_2510_12045.refute_security_aggregator_double`). Because the leakage occurs purely in the Step-3 `Shares` tables sent to an honest-but-curious Aggregator acting alone, it applies equally to the non-interactive protocol (`k = 0`, Theorem 1) and the collusion-safe protocol (`k ≥ 1`, Theorem 2), persists asymptotically (`Papers.arxiv_2510_12045.refute_security_aggregator_asymptotic`, `¬ Cslib.Crypto.Negligible`), and transfers to any keyed PRF replacing the random oracle (`Papers.arxiv_2510_12045.refute_security_aggregator_prf`, `Cslib.Crypto.PRF.advantage`), with concrete standing-hypothesis non-vacuity witness `Papers.arxiv_2510_12045.aggregator_refutation_nonvacuity`.
   - **Participant view leakage (`main.tex:384`)**: In the proof of Theorem 1 (`main.tex:384`), the participant simulator `SIM_{P_i}` outputs all bin indexes of `Shares_i` containing elements of `I ∩ S_i`, asserting that these are identical to the indexes returned by the Aggregator in Step 4 (`main.tex:316`). In reality, the Aggregator only returns `(y, x)` when at least `t` participants simultaneously place the element unblocked in bin `(y, x)`. Thus:
     - Even at `N = t = 2, M = 2` (`S_0 = {0, 1}, S_1 = {0, 2}`), `P_0` places `0` while `P_1` is blocked by `2` with probability `≥ 3 * (R - 1) / (32 * R)`, separating the authors' explicit `SIM_{P_0}` from the real Step-4 view by `≥ 3 * (R - 1) / (32 * R) - 1 / q` (`Papers.arxiv_2510_12045.refute_authors_participant_simulator`).
     - At `N = 3, t = 2, M = 2`, the profiles `partSetsThreeHolders` (`S_0 = {0, 1}, S_1 = {0, 2}, S_2 = {0, 3}`) and `partSetsTwoHolders` (`S_0 = {0, 1}, S_1 = {0, 2}, S_2 = {3, 4}`) give `P_0` the exact same input `{0, 1}` and ideal output `{0}` (`partSets_same_p0_input_output`), yet the probability that `(0, h 0)` appears in `P_0`'s Step-4 message differs by `≥ 9 * (R - 1) / (128 * R) - 2 / q` (`Papers.arxiv_2510_12045.refute_security_participant_multiplicity`), ruling out any participant simulator `SIM_{P_0}` against $\mathcal{F}_{\mathrm{OT\text{-}MP\text{-}PSI}}$ (Figure 3). Standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2510_12045.participant_refutation_nonvacuity`.
2. **Exact non-asymptotic strengthening of Section 5 and Appendix A (`main.tex:327-370, 721-783`)**:
   - The paper uses the heuristic approximation `(1 - p / (M * t)) ^ M ≈ exp (-p / t)` for `M > 50` (`main.tex:355, 741`). Keeping the exact blocker count `m = |⋃_{k ∈ T} (S_k \ {s})| ≤ t * (M - 1)` together with the elementary inequality `exp (-x) ≤ (1 - x / M) ^ (M - 1)` (`exp_neg_le_one_sub_div_pow_pred`) and exact discrete negative correlation (via binomial expansion and Chebyshev's monotone–antitone sum inequality `chebyshev_mono_anti_sum_le`), all four failure-probability bounds (`28`, `26`, `22`, and `20` tables `< 2^{-40}`) are proved unconditionally for **all** `M ≥ 1`, `t ≥ 2`, and arbitrary overlapping sets.
3. **Upstream library reuse**:
   - Builds directly on `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir` (`Shamir.Params`, `Shamir.share`, `Shamir.reconstruct`, `Shamir.authorized`, `Shamir.uniformOfFintype_map_restrict_share`, `Shamir.Polynomial.*`), `CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman` (`uniformOfFintype_bind_units_smul_of_ne_zero`), `CslibFrontier.Crypto.Protocols.MPC.{Basic,Advantage}` (`Protocol`, `IdealWorld`, `CoalitionSimulator`, `semiHonestAdvantage`, `realJoint`, `idealJoint`), `CslibFrontier.Crypto.Primitives.PRF.Finite` (`PRF.Adversary`, `PRF.realExperiment`, `PRF.idealExperiment`, `PRF.advantage`), `CslibFrontier.Crypto.Game` (`Game.advantage`, `Game.succProbability`), `CslibFrontier.Crypto.Negligible.Basic` (`Negligible`, `not_negligible_const`), and `Mathlib` (`Asymptotics.IsBigO`, `intervalIntegral`, `ZMod`, `Nat.choose`).

## Module Overview

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2510_12045.lean`](Papers/arxiv_2510_12045/) | Public umbrella re-exporting all six submodules |
| [`Defs.lean`](Papers/arxiv_2510_12045/Defs.lean) | Shamir parameters & Lagrange weights, OPRF/OPR-SS, $\mathcal{F}_{\mathrm{OT\text{-}MP\text{-}PSI}}$, bin selectors, table builders, reconstruction soundness, non-vacuity witness |
| [`HashingAnalysis.lean`](Papers/arxiv_2510_12045/HashingAnalysis.lean) | Exact `PMF` hashing bridge, exponential & discrete negative-correlation bounds, exact `[0, 1]` integrals, `< 2^{-40}` bounds for 28/26/22/20 tables |
| [`Complexity.lean`](Papers/arxiv_2510_12045/Complexity.lean) | Theorems 3–6, Corollary of Theorem 3, `5`-round collusion-safe communication count, Section 6.4 binomial bounds & unimodality |
| [`AggregatorProtocol.lean`](Papers/arxiv_2510_12045/AggregatorProtocol.lean) | Full `Cslib.Crypto.Protocols.MPC.Protocol` models (single & double insertion, `k = 0` & `k ≥ 1`), counterexample profiles, view marginalization |
| [`AggregatorSecurityRefutation.lean`](Papers/arxiv_2510_12045/AggregatorSecurityRefutation.lean) | Aggregator-side disproofs of Theorems 1 & 2 (concrete, constant, double-insertion, asymptotic `¬ Negligible`, PRF transfer) & non-vacuity witness |
| [`ParticipantSecurityRefutation.lean`](Papers/arxiv_2510_12045/ParticipantSecurityRefutation.lean) | Participant-side disproofs of Theorems 1 & 2 (`N = 3, t = 2` impossibility & `N = t = 2` direct `SIM_{P_0}` refutation) & non-vacuity witness |

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Status | Lean Declaration (`Papers.arxiv_2510_12045.*`) |
| :--- | :--- | :--- | :--- |
| Shamir `(t, N)` threshold parameters & authorization | §2.2 (`main.tex:124-133`) | Proved | `shamirParams`, `authorized_shamirParams_iff`, `shamirParams_point`, `below_threshold_shares_uniform` |
| Lagrange weight formula (Eq. 3) | §2.2 (Eq. 3, `main.tex:132`) | Proved | `lagrangeWeightAtZero_eq_prod` |
| Multi-key 2HashDH OPRF correctness & sender privacy | §2.3 (`main.tex:137-155`) | Proved | `twoHashDHUnblind_respond_blind`, `multiKeyOPRF_sum_eq`, `twoHashDHBlind_law` |
| OPR-SS functionality & reconstruction | §2.4 (Figure 2, `main.tex:158-184`) | Proved | `oprssShare`, `oprssShare_eq_shamir_share`, `reconstruct_oprssShare_eq_secret` |
| Ideal functionality $\mathcal{F}_{\mathrm{OT\text{-}MP\text{-}PSI}}$ | §3 (Figure 3, `main.tex:203-239`) | Defined & verified | `OTMPPSIIn`, `OTMPPSIOut`, `overThresholdSet`, `aggregatorOutputSet`, `aggregatorOutputMultiset`, `participantOutput`, `otmppsiFunctionality` |
| Non-interactive polynomial share & reconstruction | §4.2–4.3 (Eq. 4, `main.tex:272-318`) | Proved | `nonInteractivePolyEval`, `reconstruct_nonInteractivePolyEval_eq_zero`, `reconstruct_update_uniform_eq_zero` |
| Table insertion, Aggregator reconstruction & soundness | §4.3 (Eq. 5, `main.tex:304-318`) | Proved | `pickBinElement`, `pickBinElementDouble`, `buildSubtableSingle`, `buildSubtableDouble`, `aggregatorValidIndexes`, `aggregator_reconstructs_of_common_placement`, `defs_nonvacuity_witness` |
| Basic hashing failure bound & `28` tables `< 2^{-40}` | §5 (`main.tex:347-365`) | Proved (all `M ≥ 1, t ≥ 1`) | `uniform_not_blocked_finset_prob`, `singleTableFailProb_le`, `integral_single_table_bound`, `hashing_single_table_28_bound` |
| Reversed ordering & `26` tables `< 2^{-40}` | App. A.1 (`main.tex:723-734`) | Proved (all `M ≥ 1, t ≥ 1`) | `revPairFailProb_le`, `integral_rev_pair_bound`, `hashing_rev_pair_26_bound` |
| Double insertion & `22` tables `< 2^{-40}` | App. A.2 (`main.tex:736-760`) | Proved (all `M ≥ 1, t ≥ 2`) | `doubleInsFailProb_le`, `integral_double_ins_bound`, `hashing_double_ins_22_bound` |
| Combined optimizations & `20` tables `< 2^{-40}` | App. A.2 (`main.tex:762-782`) | Proved (all `M ≥ 1, t ≥ 2`) | `condDoubleInsFail_mono`, `chebyshev_mono_anti_sum_le`, `combinedPairFailProb_le`, `integral_combined_pair_bound`, `hashing_combined_20_bound`, `odd_tables_bound` |
| **Theorem 1** (Semi-honest security, non-interactive) | §6.1 (`main.tex:377-380`) | **Refuted** | `refute_security_aggregator_single`, `refute_security_aggregator_single_const`, `refute_security_aggregator_double`, `refute_security_aggregator_asymptotic`, `refute_security_aggregator_prf`, `refute_security_participant_multiplicity`, `refute_authors_participant_simulator`, `aggregator_refutation_nonvacuity`, `participant_refutation_nonvacuity` |
| **Theorem 2** (Semi-honest security, collusion-safe) | §6.1 (`main.tex:389-392`) | **Refuted** | `refute_security_aggregator_single`, `refute_security_aggregator_single_const`, `refute_security_aggregator_double`, `refute_security_aggregator_asymptotic`, `refute_security_aggregator_prf`, `refute_security_participant_multiplicity`, `aggregator_refutation_nonvacuity`, `participant_refutation_nonvacuity` |
| **Theorem 3** (Aggregator complexity `O(t^2 M C(N,t))`) | §6.2 (`main.tex:406-413`) | Proved | `aggregatorCompCost_eq`, `aggregatorCompCost_le`, `le_aggregatorCompCost`, `theorem_aggregator_comp_complexity` |
| **Corollary of Theorem 3** (`N = t = 2` & `N = t`) | §6.2 (`main.tex:415`) | Proved | `corollary_aggregator_comp_two_party`, `corollary_aggregator_comp_full_threshold` |
| **Theorem 4** (Participant complexity `O(t M)`) | §6.2 (`main.tex:417-423`) | Proved | `participantCompCost_eq`, `theorem_participant_comp_complexity` |
| **Theorem 5** (Non-interactive comm. `O(t M N)`) | §6.2 (`main.tex:426-432`) | Proved | `nonInteractiveCommCost_eq`, `theorem_nonInteractive_comm_complexity` |
| **Theorem 6** (Collusion-safe comm. `O(t k M N)`, `5` rounds) | §6.2 (`main.tex:434-441`) | Proved | `collusionSafeCommCost_le`, `collusionSafeRounds_eq_five`, `theorem_collusionSafe_comm_complexity` |
| Binomial scalability bound & unimodality | §6.4 (`main.tex:558, 585`) | Proved | `choose_lt_exp_mul_div_pow`, `choose_mono_le_half`, `choose_anti_ge_half` |
