# Online 3-Taxi on General Metrics (`arXiv:2510.25861`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a complete, `sorry`-free Lean 4 formalization of Christian Coester and
Tze-Yang Poon, *Online 3-Taxi on General Metrics* (`arXiv:2510.25861`), proving that the
deterministic online algorithm `TripodTracker` achieves a universal $O(1)$ competitive ratio
for the hard $3$-taxi problem on arbitrary metric spaces, entirely under standard Lean axioms.

## Source & Attribution

- **Title**: *Online 3-Taxi on General Metrics*
- **Author(s)**: Christian Coester, Tze-Yang Poon
- **Copyright**: Copyright © 2025 Christian Coester, Tze-Yang Poon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25861 (`arXiv:2510.25861v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2510_25861` and are re-exported by
`Papers/arxiv_2510_25861.lean`:

- `Papers/arxiv_2510_25861/Defs.lean`: Hard $k$-taxi problem definitions on arbitrary metric
  spaces (`Config`, `matchDist`, `Serves`, `scheduleCost`, `optCost`, `OnlineAlgorithm`,
  `IsCompetitive`), the lazy single-taxi offline reduction (`exists_lazy_offline_le`), and the
  virtual-to-real movement deferral theorem (`deferredOnlineAlg_cost_le`).
- `Papers/arxiv_2510_25861/Tripod.lean`: Bridges (`IsBridge`), tripods (`IsTripodCenter`,
  `arm`), Lemma `lemma:deformBridges`, straight-line bridges in real normed spaces
  (`moveToward`), and explicit tripod centers (`tripodCenter`) in
  `BoundedContinuousFunction S ℝ`, reusing `TauCeti.kuratowskiEmbedding`.
- `Papers/arxiv_2510_25861/Algorithm.lean`: Algorithm 1 (`TripodTracker`), exact piecewise-linear
  continuous movement (`movePhaseWith`, `movePhase`), reorganization (`reorgPhase`), relocation
  (`relocPhase`), Claim `cl:intervalInvariant`, and the induced online algorithm
  `tripodTrackerAlg` on any metric space.
- `Papers/arxiv_2510_25861/Potential.lean`: Constant hierarchy (`AnalysisParams`,
  `defaultParams`, `AnalysisParams.kappa`), potential function $\Phi = \alpha M + \beta \Sigma$
  with literal Bochner path-integral equivalence (`pairCost_eq_intervalIntegral`), Lemma
  `lemma:branchingPointOrder`, Lemma `lemma:offlineMovement`, and Lemma `lemma:bridgeChanges`.
- `Papers/arxiv_2510_25861/Movement.lean`: Real-analysis monotonicity helper
  (`antitone_of_locally_right_le`), Corollary `cor:passiveMovingAwayMatching` (both finite-
  increment and `HasDerivAt` rate forms), Claim `claim:onlineMovement`, and the full movement-
  phase bound `(5)` (`movementCondition_le`).
- `Papers/arxiv_2510_25861/Main.lean`: Reorganization and relocation analysis (Claim
  `claim:x2NotMatchedTor`, Lemma `lemma:nonMovementCases`, `reorg_sigma_le`,
  `reloc_potential_le`), single-request amortization (`single_request_amortized`), main
  competitiveness theorems (`tripodTracker_isCompetitive`, `exists_competitive_threeTaxi`),
  and a concrete intended-domain witness on $\mathbb{R} \times \mathbb{R}$
  (`nonvacuity_euclideanPlane`).

## Correspondence with Source Paper (`arXiv:2510.25861`)

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2510_25861.*`) |
| :--- | :--- |
| Section 1, Theorem (`L81-83`) | `exists_competitive_threeTaxi` |
| Section 2, Lemma `lemma:deformBridges` (`L107-109`) | `deformBridges`, `deformBridges_arm` |
| Section 3.3, Algorithm 1 `TripodTracker` (`L195-233`) | `tripodTrackerRunner`, `tripodTrackerAlg` |
| Section 3.3, Claim `cl:intervalInvariant` (`L244-246`) | `intervalInvariant_tripodPath`, `phaseITraj_valid`, `phaseIITraj2_valid`, `phaseIITraj3_valid`, `reorgPhase_valid` |
| Section 3.3.1, Path-integral potential $M$ (`L275-284`) | `pairCost`, `pairCost_eq_intervalIntegral`, `matchingPotential`, `sigmaPotential`, `potential` |
| Section 3.3.1, Lemma `lemma:branchingPointOrder` (`L315-317`) | `branchingPointOrder_iff`, `branchingPointOrder_iff_arm` |
| Section 3.3.1, Lemma `lemma:offlineMovement` (`L334-336`) | `offlineMovement_potential_le`, `offlineMovement_moveOne_le` |
| Section 3.3.1, Claim `claim:onlineMovement` (`L345-350`) | `claim_onlineMovement` |
| Section 3.3.1, Lemma `lemma:bridgeChanges` (`L355-360`) | `bridgeChanges_hasDerivAt`, `arm_nonincreasing_toward_each_other` |
| Section 3.3.1, Corollary `cor:passiveMovingAwayMatching` (`L365-367`) | `cor_passiveMovingAwayMatching2_deriv_le`, `cor_passiveMovingAwayMatching3_deriv_le`, `passiveMovingAway_pairCost2_le`, `passiveMovingAway_pairCost3_le` |
| Section 3.3.1, Movement inequality `(5)` (`L328-330`) | `movementCondition_le` |
| Section 3.3.2, Reorganization $\Sigma$ Lemma (`L407-409`) | `reorg_sigma_le` |
| Section 3.3.2, Lemma `lemma:nonMovementCases` (`L415-417`) | `reorg_matching_le`, `reorg_potential_le` |
| Section 3.3.2, Claim `claim:x2NotMatchedTor` (`L429-431`) | `claim_x2NotMatchedToR` |
| Section 3.3.2, Reorganization $x_2$ Claim (`L441-443`) | `claim_reorg_stay_pairCost_le` |
| Section 3.3.2, Relocation Lemma (`L470-472`) | `reloc_potential_le` |
| Section 3.3.2, Theorem (`L481-483`) | `tripodTracker_isCompetitive`, `tripodTracker_cost_le_opt` |

## Implementation Notes

- **Hyperconvex ambient space for bridges and tripods**: Rather than dynamically adjoining
  virtual points to $(S, d)$, the formalization embeds any metric space $(S, d)$ isometrically
  into `BoundedContinuousFunction S ℝ` via `TauCeti.kuratowskiEmbedding`. Because
  `BoundedContinuousFunction S ℝ` is a real normed space (providing straight-line isometric
  bridges `moveToward`) and is hyperconvex (every triple admits an explicit tripod center
  `tripodCenter`), all virtual bridges and tripods exist simultaneously. Virtual trajectories
  are deferred back to $S$ via `deferredOnlineAlg_cost_le`.
- **Derivative-free online movement analysis**: In infinite-dimensional `BoundedContinuousFunction S ℝ`,
  distances along straight lines are convex and Lipschitz continuous rather than necessarily
  piecewise linear. To formalize Claim `claim:onlineMovement` without assuming finitely many
  matching switches or differentiability at kinks, `Movement.lean` proves that the sum of
  running cost and potential is locally right-nonincreasing at every time $t \in [0, \tau)$
  and concludes monotonicity across each constant-speed segment via
  `antitone_of_locally_right_le`. Both the finite-increment bounds and the exact `HasDerivAt`
  statements of Lemma `lemma:bridgeChanges` and Corollary `cor:passiveMovingAwayMatching` are
  formalized.
- **Explicit constants**: The analysis is parameterized over any `AnalysisParams` tuple
  satisfying the explicit non-asymptotic inequalities corresponding to equation `(3)` and
  equation `(6)`, and instantiated by `defaultParams` using footnote 2 with $\varepsilon = 1/10$
  ($a = 10^{-4}$, $b = 10^{-2}$, $\psi = 10^{-1}$, $\beta = 10^2$, $\alpha = 10^5$), yielding
  strict competitiveness with additive constant $c = 0$.
