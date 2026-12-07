# Composing Quantum Algorithms (`arXiv:2502.09240`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the self-contained mathematical definitions, equations, and
proofs in Stacey Jeffery, *"Composing Quantum Algorithms"* (`arXiv:2502.09240`, ACM SIGACT News
Complexity Theory Column, DOI `10.1145/3710795.3710801`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `Cslib`, and
`CslibFrontier` carriers.

## Source & Attribution

- **Title**: *Composing Quantum Algorithms*
- **Author(s)**: Stacey Jeffery
- **Copyright**: Copyright © 2025 Stacey Jeffery (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09240 (`arXiv:2502.09240v1`); DOI: https://doi.org/10.1145/3710795.3710801
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source article is an expository column presenting classical composition theorems, the
Buhrman–de Wolf impossibility of zero-error quantum query composition via Deutsch–Jozsa composed
with a Las Vegas search inner problem, electrical networks and the commute time theorem, and the
weighted line-graph quantum walk purifier toy model. All self-contained mathematical definitions,
identities, inequalities, and proofs developed in Sections 1–4 of `main.tex` are formalized and
verified in Lean 4 under `namespace Papers.arxiv_2502_09240`. External literature results cited
only for expository context without proof in the column—specifically Reichardt's span-program
composition (Eq. (4)), the Blais–Brody bounded-error log-factor lower bound, the unproved
background self-lowness remarks `BPP^BPP = BPP` and `ZPP^ZPP = ZPP` (stated alongside `P^P = P`
at `main.tex:163`), the oracle-relative separations for `ZQP`, and the general
Belovs–Jeffery–Yolcu transducer compilation framework—are omitted as out of scope.

## Modules

- `Papers/arxiv_2502_09240.lean`: umbrella entry point re-exporting all five paper modules.
- `Papers/arxiv_2502_09240/ClassicalComposition.lean`: deterministic, zero-error randomized, and
  bounded-error randomized query composition; Las Vegas to Monte Carlo Markov truncation; majority
  voting amplification; expected-time average vs. worst-case comparison; tree probability-flow
  tail-sum identity; and self-lowness of `P`.
- `Papers/arxiv_2502_09240/DeutschJozsaInner.lean`: outer Deutsch–Jozsa promise problem `g`
  (1-query QFT quantum algorithm for every even `m ≥ 2` and classical exact/Las Vegas lower and
  upper bounds `R₀(g) = D(g) = m / 2 + 1`) and inner Las Vegas promise problem `h` (uniform
  permutation pair-probing algorithm with zero error, worst-case cost `≤ m + 2`, expected cost
  `< 4`, and exact worst-case probability `(Nat.choose m (m / 2))⁻¹`).
- `Papers/arxiv_2502_09240/ZeroErrorImpossibility.lean`: composed promise problem `g ∘ h`,
  Buhrman–de Wolf multilinear polynomial vanishing lemma, fixed-query and adaptive Las Vegas
  quantum query lower bounds `Q₀(g ∘ h) ≥ m / 2 + 1`, the concrete `m = 4` early-stopping
  non-cancellation analysis, and non-degenerate witnesses.
- `Papers/arxiv_2502_09240/ElectricalNetworks.lean`: finite weighted graphs, total weight `𝒲(G)`,
  unit `st`-flows, flow energy, effective resistance `ℛ_{s,t}(G)`, weighted random walks,
  Thomson's principle, the commute time theorem `ℋ_{s,t}(G) + ℋ_{t,s}(G) = 2 𝒲(G) ℛ_{s,t}(G)`,
  quantum walk star/flow/weight vectors and inner products, and the electric-network complexity
  comparison (with counterexample and sharp repair for `main.tex:551`).
- `Papers/arxiv_2502_09240/Purifier.lean`: biased quantum coin flip, classical line-walk
  transition probabilities and majority equivalence, weighted purifier line graph `G_D(p₀)`,
  quantum step-state proportionality, unique path flow, boundary weight decay, constant `O(1)`
  electric-network walk complexity `(1 - ε) / (1 - 2 ε)` independent of `D`, opposite-case
  exponential blowup, and a concrete non-degenerate instantiation witness.

## Formalized Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2502_09240.*`) | Upstream carriers reused |
| :--- | :--- | :--- |
| §1 (`135–138`), `D(g ∘ h) ≤ D(g) · D(h)` | `blockCompose`, `deterministic_composition` | `Cslib.DecisionTree`, `Cslib.DecisionTree.complexity_blockCompose_le_mul` |
| §1 (`142–146`, Eq. (1)), `R₀(g ∘ h) ≤ R₀(g) · R₀(h)` | `composeRandomized`, `zeroError_composition` | `Cslib.RandomizedDecisionTree`, `Cslib.QueryComplexity.zeroErrorComplexity` |
| §1 (`148`), Las Vegas → Monte Carlo truncation | `truncateTree`, `randomizedComplexity_le_floor_three_mul_zeroError` | `Cslib.QueryComplexity.randomizedComplexity` |
| §1 (`151–159`, Eqs. (2)–(3)), majority voting | `majorityBool`, `majorityAmplify`, `errorProb_majorityAmplify_le`, `boundedError_composition`, `boundedError_composition_log_outer` | `Cslib.sum_prod_le_of_card_filter_le` |
| §1 (`163`), `P^P = P` | `P_oracle_P_eq_P` | `Cslib.Complexity.PWithOracle_eq_P` |
| §1–2 (`186–196`, `282`, Eqs. (5), (6), (8)) | `expected_time_avg_le_max` | `Mathlib` finite sums |
| §2 (`250` fn.), probability flow sum = expected cost | `tailProb`, `sum_tailProb_eq_expectedCost` | `Cslib.RandomizedDecisionTree.expectedCost` |
| §3 (`327–339`), outer Deutsch–Jozsa `g` (`Q_E(g) = 1`, `R₀(g) = D(g) = m/2 + 1`) | `IsDJInput`, `qftUnitary`, `deutschJozsaQFT`, `deutschJozsaQFT_exact`, `deutschJozsa_powerOfTwo_separation`, `zeroError_deutschJozsa_lower`, `deutschJozsa_upper` | `Cslib.Quantum`, `Cslib.Quantum.deutschJozsa_separation`, `Cslib.BitString.weight` |
| §3 (`342–359`), inner problem `h` (`R₀(h) < 4`, worst `≤ m + 2`) | `IsInnerOne`, `IsInnerZero`, `innerPairTree`, `innerLasVegas`, `innerLasVegas_zeroError`, `innerLasVegas_worstCost_le`, `innerLasVegas_expectedCost_lt_four`, `innerLasVegas_worstPairSteps_prob` | `Cslib.DecisionTree`, `Cslib.RandomizedDecisionTree`, `Equiv.Perm` |
| §3 (`316`, `361–362`), Buhrman–de Wolf `Q₀(g ∘ h) ≥ m/2 + 1` | `IsComposedOne`, `IsComposedZero`, `lowDegree_vanish_composedOne_of_composedZero`, `quantum_zeroError_composed_lower_bound`, `LasVegasQuantumAlg`, `lasVegas_quantum_composed_lower_bound` | `Cslib.Quantum.amplitude_mem_lowDegree`, `Cslib.BitString.lowDegree_reconstruction` |
| §3 (`366–385`), `m = 4` early-stopping non-cancellation | `earlyStopExample`, `earlyStopExample_isComposedZero`, `earlyStop_nonCancellation` | `Cslib.BitString.weight` |
| §4 (`484–498`, Eq. (13)), electrical networks & commute time | `totalWeight`, `UnitFlow`, `flowEnergy`, `effectiveResistance`, `weightedWalk`, `harmonicFlow`, `thomson_principle`, `commute_time_eq` | `SimpleGraph.WeightedGraph`, `Cslib.Probability.MarkovChain`, `hittingTime` |
| §4 (`541–554`, Eqs. (14)–(15)), walk vectors & comparison | `starState`, `weightVector`, `flowVector`, `inner_weightVector_flowVector`, `electricWalkComplexity`, `electricWalkComplexity_not_le_max_prod`, `electricWalkComplexity_le_sqrt_max_mul_max`, `electricWalkComplexity_le_sqrt_max_commute` | `EuclideanSpace ℂ` |
| §4 (`415–424`, `470–482`, Eq. (11)), biased coin & classical line walk | `biasedCoinState`, `norm_biasedCoinState`, `coinCases_disjoint`, `lineEdgeWeight`, `classicalWalk_transition_probs`, `walkPosition`, `walkPosition_sign_iff_majority` | `EuclideanSpace ℂ` |
| §4 (`560–629`, Eqs. (16)–(18)), purifier line walk | `purifierStep_proportional`, `pathSimpleGraph`, `purifierLineGraph`, `totalWeight_purifierLineGraph`, `path_unitFlow_val_succ`, `effectiveResistance_purifierLineGraph`, `boundaryWeight_le`, `purifier_rejecting_totalWeight_le`, `purifier_accepting_effectiveResistance_le`, `purifier_electricWalkComplexity_le`, `purifier_rejecting_effectiveResistance_ge`, `purifier_accepting_totalWeight_ge`, `purifier_witness_quarter` | `SimpleGraph.WeightedGraph`, `EuclideanSpace ℂ` |

## Formalization Notes

- **Worst-case pair-step probability for the inner problem `h` (`main.tex:357`, `arXiv:2502.09240`)**:
  Section 3 (`main.tex:357`) states in prose that the uniform-permutation Las Vegas algorithm for
  the inner promise problem `h` incurs the maximum `m / 2 + 1` pair steps with probability
  `Θ(2^{-m})`. On a worst-case input of weight `m / 2`, the exact probability of probing all
  `m / 2` zero-pairs before the first `1`-pair is `(Nat.choose m (m / 2))⁻¹`, which by Stirling's
  approximation scales as `Θ(√m · 2^{-m})` (the prose omits the `√m` Stirling factor).
  `Papers.arxiv_2502_09240.innerLasVegas_worstPairSteps_prob` proves the exact probability
  `(Nat.choose m (m / 2))⁻¹` for every even `m ≥ 2`.

- **Unnormalized electric-network commute-time comparison (`main.tex:551`, `arXiv:2502.09240`)**:
  Section 4 (`main.tex:550–554`) remarks that the electric-network walk complexity
  `√(max_{f(x)=0} 𝒲(G_x) · max_{f(x)=1} ℛ_{s,t}(G_x))` (Eq. (14)) is bounded above by
  `√(max_x (𝒲(G_x) · ℛ_{s,t}(G_x))) = √(max_x (ℋ_{s,t}(G_x) + ℋ_{t,s}(G_x)) / 2)`. Without a
  weight normalization across inputs `x`, this comparison does not hold in general: rescaling the
  edge weights of `G_x` by an `x`-dependent positive scalar `c_x` leaves the product
  `𝒲(G_x) · ℛ_{s,t}(G_x)` invariant while changing `𝒲(G_{x₀}) · ℛ_{s,t}(G_{x₁})` by `c_{x₀} / c_{x₁}`.
  `Papers.arxiv_2502_09240.electricWalkComplexity_not_le_max_prod` formalizes a two-vertex `K₂`
  counterexample (weights `2` on the rejecting input and `1 / 2` on the accepting input, giving
  walk complexity `2 > 1 = √(max_x (𝒲(G_x) · ℛ_{s,t}(G_x)))`). Two sharp valid upper bounds are
  proved alongside it: unconditionally,
  `Papers.arxiv_2502_09240.electricWalkComplexity_le_sqrt_max_mul_max` bounds Eq. (14) by
  `√((max_x 𝒲(G_x)) · (max_x ℛ_{s,t}(G_x)))`; and whenever rejecting graphs have total weight at
  most accepting graphs (`∀ x₀ x₁, f x₀ = false → f x₁ = true → 𝒲(G_{x₀}) ≤ 𝒲(G_{x₁})`, in
  particular whenever `𝒲(G_x)` is constant across `x`),
  `Papers.arxiv_2502_09240.electricWalkComplexity_le_sqrt_max_commute` recovers the stated bound
  `√(max_x (ℋ_{s,t}(G_x) + ℋ_{t,s}(G_x)) / 2)`.
