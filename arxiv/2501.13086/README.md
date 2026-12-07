# Information Degradation and Misinformation in Gossip Networks (`arXiv:2501.13086v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the paper:

* **Title**: *Information Degradation and Misinformation in Gossip Networks*
* **Authors**: Thomas Jacob Maranzatto, Arunabh Srivastava, and Sennur Ulukus
* **Source**: [arXiv:2501.13086v1](https://arxiv.org/abs/2501.13086) (submitted 22 January 2025)

---

## Scope

Every sound definition, lemma, and theorem of `arXiv:2501.13086v1` is formalized inside
`namespace Papers.arxiv_2501_13086` on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`SimpleGraph.completeGraph`, `SimpleGraph.cycleGraph`, `Matrix.rowStochastic`,
`ProbabilityTheory.expMeasure`, `TauCeti.Probability.IsPoissonRandomMeasure`,
`SimpleGraph.uniformRecursiveTreeMeasure`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Verified in full:** Theorem 2 (eq. (4)) via continuous-time forward
  Poisson point-process flooding (`hasLaw_forwardAgeProcess`); the `none` ("no packet received")
  and zero-degradation `QualityChain.idChain` branches of Theorem 1; Footnote 1 monotone coupling;
  Observation 1; Section IV, eq. (9)
  convergence to `limitingTruthfulProp` plus unconditional 1-hop lower bounds on both
  `limitingTruthfulProp` and `forwardExpectedTruthfulProp`; the Bhamidi–van der Hofstad–Hooghiemstra
  asymptotic `log n + γ - 1` and Dijkstra–URRT coupling on $K_n$; genuine two-sided fixed-$p$
  Theorem 3 bounds directly on `limitingTruthfulProp (completeGraph (Fin n)) rate p` (together with
  a uniform-in-$p$ exponent caveat); and Lemma 1 (eq. (11))
  $\Theta(\sqrt{n})$ bounds on `expectedAuxHopCount (cycleGraph n) rate i`.
- **Counterexample results:** Theorem 1 (eq. (3)) is negated on the
  `some s` branch in **both** the finite-$\lambda_e$ version-counter model (`K_2`) and the
  fresh-timestamp ($\lambda_e = \infty$) limit (`triLeafGraph`), and Theorem 4 (eq. (24)) is
  negated for fixed $p \in (0, 1)$ in both the auxiliary FPP equilibrium model and the continuous-time
  forward gossip model. See `## Formalization Notes` below for the
  explicit disproof theorems, standing-hypothesis non-vacuity witnesses, and the affected
  forward-limit identifications (never wrapped in false conditional assumptions).

---

## Section-to-Module Mapping

All public declarations belong to `namespace Papers.arxiv_2501_13086`.

| Paper Section / Result | Lean 4 Module(s) | Key Declarations (`Papers.arxiv_2501_13086`) |
|:--- |:--- |:--- |
| **Section II-A**: Gossip rates, quality chain $M$, quality update rule | `Model.lean` | `gossipSourceRate`, `gossipEdgeRate`, `sum_neighborFinset_gossipEdgeRate`, `gossipEdgeRate_ne_symm_of_degree_ne`, `QualityChain`, `QualityChain.qualityDist`, `QualityChain.qualityPMF`, `QualityChain.idChain`, `gossipQualityStepDist` |
| **Section II-B** (eqs. (1)–(2)): Auxiliary graph $G'$, reversed weights, $T(i, n_0)$, $H(i, n_0)$ | `Model.lean`, `CompetingExponentials.lean`, `ReversedPercolation.lean` | `AuxVertex`, `AuxEdge`, `auxEdgeRate`, `auxWeightMeasure`, `iIndepFun_auxEdgeWeight`, `hasLaw_auxEdgeWeight`, `AuxWalk`, `AuxSourcePath`, `auxPassageTime`, `auxMinimizingPath`, `auxHopCount`, `auxPassageTime_le_auxWalkTime`, `auxHopCount_const_mul_of_unique` |
| **Section II-A / III Forward Process & Uniformization**: Continuous-time Poisson gossip model and Poisson series | `ForwardProcess.lean`, `ForwardQuality.lean`, `PoissonTools.lean`, `Uniformization.lean` | `FwdEdge`, `fwdEdgeRate`, `forwardPoissonMeasure`, `freshRun`, `freshQualityRun`, `forwardAgeProcess`, `forwardQualityProb`, `forwardQualityProb_eq_tsum_poisson`, `eq_of_poisson_series_eq` |
| **Section II-B, Theorem 1** (eq. (3)) — **Valid `none`/`idChain` branches** | `PercolationEquivalence.lean`, `Theorem1FreshSeries.lean` | `condGossipQualityProb`, `gossipQualityProb`, `sum_gossipQualityProb_eq_one`, `gossipQualityProb_none`, `gossipQualityProb_some`, `forwardQualityProb_none_eq_gossipQualityProb_none`, `forwardQualityProb_idChain_eq_gossipQualityProb`, `gossipQualityProb_eq_tsum_revCut` |
| **Section II-B, Theorem 1** (eq. (3)) — **Finite-$\lambda_e$ and fresh-timestamp refutations** | `FiniteVersionModel.lean`, `Theorem1K2Finite.lean`, `Theorem1FreshTrieKernel.lean`, `Theorem1FreshTrie.lean`, `Theorem1FreshRefutation.lean` | `finiteQualityProb`, `finiteQualityProbZeroStep`, `not_thm_general_finiteRate`, `not_thm_general_finiteRate_zeroStep`, `standingHypotheses_nonvacuous_K2`, `forwardDiscreteQualityCoeff_triLeaf_six`, `revCutDiscreteCoeff_triLeaf_six`, `thm_general_false_fresh`, `not_thm_general_fresh`, `standingHypotheses_nonvacuous_triLeaf_fresh` |
| **Section II-B, Footnote 1**: Timeliness-prevails vs truth-prevails monotone coupling | `Footnote1Coupling.lean` | `misinfoMatrix`, `misinfoChain`, `timelinessRun`, `truthPrevailsRun`, `timelinessRun_le_truthPrevailsRun`, `forwardTruthfulProb_le_truthPrevailsTruthfulProb` |
| **Section III, Theorem 2** (eqs. (4)–(8)): Continuous AoI equivalence | `ReversedCutVolterra.lean`, `DijkstraCoupling.lean`, `ForwardSubsetRecurrence.lean`, `SubsetFlooding.lean`, `ForwardShiftCoupling.lean`, `PercolationEquivalence.lean` | `freshestPacketTimestamp`, `continuousAgeProcess`, `continuousAgeProcess_eq_min`, `hasLaw_continuousAgeProcess`, `hasLaw_forwardAgeProcess`, `hasLaw_forwardAgeProcess_continuousAgeProcess`, `hasLaw_cutInf_auxEdgeWeight`, `auxCutSurvProb_volterra`, `fwdCutSurvProb_eq_auxCutSurvProb` |
| **Section IV, Observation 1**, **eq. (9)**, Jensen & 1-hop bounds | `MisinformationBase.lean`, `Footnote1Coupling.lean` | `misinfoChain_qualityDist_true`, `misinfoChain_qualityDist_false`, `expectedTruthfulProp`, `limitingTruthfulProp`, `forwardExpectedTruthfulProp`, `tendsto_expectedTruthfulProp_atTop`, `rpow_expectedHopCount_le_limitingTruthfulProp`, `div_card_add_one_le_limitingTruthfulProp`, `div_card_add_one_mul_le_forwardExpectedTruthfulProp` |
| **Section IV, Theorem 3** (eq. (10)): Complete network $K_n$ (`SimpleGraph.completeGraph`) | `CompleteHopCount.lean`, `MisinformationComplete.lean` | `bhamidiExpectedHopCount`, `tendsto_bhamidiExpectedHopCount_sub_log`, `expectedAuxHopCount_completeGraph`, `integral_pow_auxHopCount_completeGraph`, `limitingTruthfulProp_completeGraph_eq`, `expectedAuxHopCount_completeGraph_bounds`, `limitingTruthfulProp_completeGraph_lower`, `limitingTruthfulProp_completeGraph_upper`, `limitingTruthfulProp_completeGraph_rpow_bounds`, `not_limitingTruthfulProp_completeGraph_le_rpow_uniform_c`, `limitingTruthfulProp_completeGraph_ge_of_threshold`, `rpow_neg_gt_one_of_mem_Ioo` |
| **Section IV, Lemma 1** (eqs. (11)–(23)) & **Theorem 4** (eq. (24)): Cycle network $C_n$ (`SimpleGraph.cycleGraph`) | `CycleHopCount.lean`, `MisinformationCycle.lean` | `measureReal_cycleInternalPairMin_lt_sourceCutMin`, `cycleCompetingExp_ne_paperTransitionProb`, `prod_one_sub_div_le_exp_neg_sum`, `sum_range_div_eq`, `integral_Ioi_sq_mul_exp_neg_sq`, `cycleExpectedHopCount`, `cycleExpectedHopCount_bounds`, `auxHopCount_cycleGraph_bounds`, `expectedAuxHopCount_cycleGraph_bounds`, `cycleTruthfulProb`, `cycleTruthfulProb_le_add_pow`, `limitingTruthfulProp_cycleGraph_lower`, `limitingTruthfulProp_cycleGraph_ge_of_threshold`, `eventually_rpow_sqrt_lt_limitingTruthfulProp_cycleGraph`, `not_thm4_limitingTruthfulProp_fixed_p`, `eventually_rpow_sqrt_lt_forwardExpectedTruthfulProp_cycleGraph`, `not_thm4_forwardExpectedTruthfulProp_fixed_p` |

---

## Formalization Notes

The notes below record the mathematical divergences and discrepancies encountered while
formalizing **arXiv:2501.13086v1** (*"Information Degradation and Misinformation in Gossip
Networks"*, by Thomas Jacob Maranzatto, Arunabh Srivastava, and Sennur Ulukus, submitted
2025-01-22) in Lean 4, together with the corresponding Lean counterexample theorems and amended
results.

### 1. Theorem 1 (eq. (3)) and Section II-A Lag Inequality

* **Source location (`arXiv:2501.13086v1`)**: Section II-A, Section II-B (Theorem 1, eq. (3)), and
  Section III.
* **Mathematical note**:
  - *Section II-A lag inequality*: the displayed condition
    $X_i(t^-) < X_j(t^-)$ for version lag $X_j$ is opposite to the accompanying prose (*"if $i$
    receives a newer packet, it immediately accepts it"*), which requires sender lag
    $X_j(t^-) < X_i(t^-)$ (or fresher source generation timestamp $N_j(t^-) > N_i(t^-)$); the
    formalization uses the intended fresher-packet acceptance rule (`Model.lean`:
    `gossipQualityStepDist`; `ForwardProcess.lean`: `freshStep`; `FiniteVersionModel.lean`:
    `finiteStep`).
  - *Theorem 1 (eq. (3))* asserts that at every time $t$ and node $i$,
    the quality $S_i(t)$ in the forward gossip network equals $M_0(H(i, n_0))$ when
    $T(i, n_0) \le t$ (and $-1$ otherwise).
  1. When the external source update rate $\lambda_e$ is finite (Section II-A), nodes can
     hold stale version counters and overwrite/interact across paths differently than in the
     source-fresh auxiliary graph $G'$: on $K_2$ (`completeGraph (Fin 2)`) at $\lambda = \lambda_e = 1$,
     the forward and FPP probabilities already diverge at $O(t^4 / 96)$ in both the 1-step and
     0-step source mutation rules (`Papers.arxiv_2501_13086.thm_general_false_finiteRate_oneStep`,
     `Papers.arxiv_2501_13086.thm_general_false_finiteRate_zeroStep`,
     `Papers.arxiv_2501_13086.not_thm_general_finiteRate`,
     `Papers.arxiv_2501_13086.not_thm_general_finiteRate_zeroStep`, with non-vacuity witness
     `Papers.arxiv_2501_13086.standingHypotheses_nonvacuous_K2`).
  2. Even in the fresh-timestamp limit ($\lambda_e = \infty$, Section III), where Theorem 2
     (eq. (4)) holds unconditionally (`hasLaw_forwardAgeProcess`), the forward
     quality distribution on general connected undirected graphs depends on age-ordered tie-breaking
     of competing packet timestamps rather than reversed-cut Dijkstra hop counts alone. On the
     4-vertex connected non-regular graph `triLeafGraph` (triangle `0-1-2` plus leaf `0-3`), at
     target vertex `1`, the $6$-th uniformized Poisson coefficients differ by
     $$\mathrm{forwardDiscreteQualityCoeff} - \mathrm{revCutDiscreteCoeff}
       = \frac{M_0(3)_s - M_0(2)_s}{2700000}$$
     (`forwardDiscreteQualityCoeff_sub_revCutDiscreteCoeff_triLeaf_six`), yielding
     `Papers.arxiv_2501_13086.thm_general_false_fresh`,
     `Papers.arxiv_2501_13086.thm_general_false_fresh_misinfoChain`,
     `Papers.arxiv_2501_13086.not_thm_general_fresh_triLeaf`, and
     `Papers.arxiv_2501_13086.not_thm_general_fresh` (with non-vacuity witness
     `Papers.arxiv_2501_13086.standingHypotheses_nonvacuous_triLeaf_fresh`) by analytic
     uniqueness of Poisson generating functions (`eq_of_poisson_series_eq`).
  3. The `none` ("no packet received") and zero-degradation `QualityChain.idChain` specializations
     remain universally true (`forwardQualityProb_none_eq_gossipQualityProb_none`,
     `forwardQualityProb_idChain_eq_gossipQualityProb`).
  4. Downstream results not formalized (depend on Theorem 1): identifying
     $\lim_{t \to \infty} \mathbb{E}[P_{G,\mathrm{fwd}}(t)]$ with
     `Papers.arxiv_2501_13086.limitingTruthfulProp` in eq. (9) and lifting auxiliary FPP upper
     bounds of eq. (10) / eq. (24) to $\lim_{t \to \infty} \mathbb{E}[P_{G,\mathrm{fwd}}(t)]$.

### 2. Competing Exponential Probability and Absorbing-Chain Sums on $C'_n$ (Lemma 1)

* **Source location (`arXiv:2501.13086v1`)**: Section IV, Proof of Lemma 1, eqs. (12)–(15) and
  eqs. (20)–(21).
* **Mathematical note**:
  For independent $\mathrm{Exp}(1)$ and $\mathrm{Exp}(i/n)$ ($1 \le i \le n - 1$),
  $\mathbb{P}[\mathrm{Exp}(1) < \mathrm{Exp}(i/n)] = \frac{1}{1 + i/n} = \frac{n}{n + i}$, whereas
  eqs. (12) and (15) display $\frac{n - i}{n + 1}$, and $\frac{n}{n + i} - \frac{n - i}{n + 1} =
  \frac{n + i^2}{(n + i)(n + 1)} > 0$ (`cycleCompetingExp_ne_paperTransitionProb`). Likewise, the
  sum in eqs. (20)–(21) is $\sum_{i = 0}^{j - 2} \frac{i}{n} = \frac{(j - 1)(j - 2)}{2n}$
  (`sum_range_div_eq`), carrying factor $\frac{1}{2n}$ rather than $\frac{1}{n}$. Using the true
  boundary rates $\frac{n}{n + i}$ and coupling Dijkstra exploration on `SimpleGraph.cycleGraph n`
  with cyclic-arc peeling still yields the claimed $\Theta(\sqrt{n})$ expected hopcount of Lemma 1:
  $\frac{1}{16}\sqrt{n} \le \mathbb{E}[H(i, n_0)] \le 3\sqrt{n}$ for all $n \ge 3$
  (`auxHopCount_cycleGraph_bounds`, `expectedAuxHopCount_cycleGraph_bounds`).

### 3. Expectation of $p^{H(i, n_0)}$ vs $p^{\mathbb{E}[H(i, n_0)]}$ in Theorems 3 and 4

* **Source location (`arXiv:2501.13086v1`)**: Section IV, eq. (9), Theorem 3 (eq. (10)), and
  Theorem 4 (eq. (24)).
* **Mathematical note**:
  By convexity of $x \mapsto p^x$, Jensen's inequality gives $\mathbb{E}[p^{H(i, n_0)}] \ge
  p^{\mathbb{E}[H(i, n_0)]}$. However, on any $d$-regular connected gossip network ($d \ge 1$) of
  $n$ vertices, the 1-hop direct-source edge $(i, n_0)$ beats all $d$ outgoing internal edges with
  probability $\frac{1}{n + 1}$, yielding $P_{G'}(G) \ge \frac{p}{n + 1} = \Theta(n^{-1})$
  (`div_card_add_one_le_limitingTruthfulProp`) and
  $\mathbb{E}[P_{G, \mathrm{fwd}}(t)] \ge \frac{p}{n + 1}(1 - e^{-\frac{n + 1}{n}\lambda t})$
  (`div_card_add_one_mul_le_forwardExpectedTruthfulProp`).
  - **On $K_n$ (Theorem 3)**: Since $n^{-1}$ decays polynomially like $p^{\Theta(\log n)}$, for
    every fixed $p \in (0, 1)$, two-sided bounds $p^{2 \log n} \le
    \mathrm{limitingTruthfulProp}\ (K_n)\ \mathrm{rate}\ p \le
    p^{\frac{1 - p}{4(-\log p)} \log n}$ do hold for all large $n$
    (`limitingTruthfulProp_completeGraph_rpow_bounds`), though no single constant $c > 0$ works
    uniformly across all $p \in (0, 1)$ (`not_limitingTruthfulProp_completeGraph_le_rpow_uniform_c`).
  - **On $C_n$ (Theorem 4)**: For every fixed $p \in (0, 1)$ and every constant
    $c > 0$, $p^{c \sqrt{n}}$ decays sub-exponentially faster than $\frac{p}{n + 1}$ (resp.
    $\frac{p}{2(n + 1)}$ for $t \ge \frac{\log 2}{\lambda}$), so the literal bound
    $P(C_n) \le p^{c \sqrt{n}}$ admits a counterexample in both the auxiliary FPP equilibrium model
    (`Papers.arxiv_2501_13086.eventually_rpow_sqrt_lt_limitingTruthfulProp_cycleGraph`,
    `Papers.arxiv_2501_13086.not_thm4_limitingTruthfulProp_fixed_p`) and the continuous-time
    forward gossip model
    (`Papers.arxiv_2501_13086.eventually_rpow_sqrt_lt_forwardExpectedTruthfulProp_cycleGraph`,
    `Papers.arxiv_2501_13086.not_thm4_forwardExpectedTruthfulProp_fixed_p`; non-vacuity witness:
    `Papers.arxiv_2501_13086.cycle_standingHypotheses_nonvacuous`). The upper bound
    $p^{\Theta(\sqrt{n})}$ holds for the proxy $p^{\mathbb{E}[H(i, n_0)]}$
    (`rpow_expectedAuxHopCount_cycleGraph_bounds`) and in the high-reliability regime
    $1 - p = O(n^{-1/2})$ via `cycleTruthfulProb_le_add_pow`. No downstream results beyond the
    fixed-$p$ upper bound itself depend on this bound (the constant-fraction threshold following
    Theorem 4 requires only lower bounds and is proved in repaired form as
    `Papers.arxiv_2501_13086.limitingTruthfulProp_cycleGraph_ge_of_threshold`).

### 4. Sign and Reciprocal in the Constant-Fraction Thresholds for $K_n$ and $C_n$

* **Source location (`arXiv:2501.13086v1`)**: Section IV, constant-fraction threshold remarks
  following Theorem 3 and Theorem 4.
* **Mathematical note**:
  For $C \in (0, 1)$ and $a > 0$, $C^{-a} > 1$ (`rpow_neg_gt_one_of_mem_Ioo`), so $p = C^{-O(\log n)}$
  and $p = C^{-O(\sqrt{n})}$ cannot lie in $[0, 1]$. Inverting $p^{\mathbb{E}[H(i, n_0)]} \ge C$
  correctly yields the reciprocal positive exponents $p \ge C^{1 / (1 + \log n)}$ on $K_n$
  (`limitingTruthfulProp_completeGraph_ge_of_threshold`) and $p \ge C^{1 / (3 \sqrt{n})}$ on $C_n$
  (`limitingTruthfulProp_cycleGraph_ge_of_threshold`).

---

## Source & Attribution

* **Title**: *Information Degradation and Misinformation in Gossip Networks*
* **Authors / Creators**: Thomas Jacob Maranzatto, Arunabh Srivastava, and Sennur Ulukus
* **Copyright Notice**: Copyright © 2025 Thomas Jacob Maranzatto, Arunabh Srivastava, and Sennur
  Ulukus, retained under the Creative Commons Attribution 4.0 International license.
* **Source Preprint**: [https://arxiv.org/abs/2501.13086](https://arxiv.org/abs/2501.13086)
  (formalized version: `arXiv:2501.13086v1`)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/);
  full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
* **Disclaimer of Warranties**: Pursuant to Section 5 of the Creative Commons Attribution 4.0
  International Public License, the original work is provided "as-is" and "as-available", without
  any representations or warranties of any kind.
* **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv_2501_13086.lean` and
  `Papers/arxiv_2501_13086/*.lean`, together with this `README.md`, constitute an
  AI-generated formalization adapted from `arXiv:2501.13086v1` by translating the mathematical
  definitions, statements, and proofs into the Lean 4 theorem prover.
* **Non-Endorsement Notice**: Nothing in this formalization constitutes or may be construed as
  permission to assert or imply that the original authors or any attribution parties endorse this
  adaptation or its use.
