# Voter Model on Heterogeneous Directed Networks (`arXiv:2506.12169v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Luca Avena, Federico Capannoli, Diego Garlaschelli, and Rajat Subhra
Hazra**, *Voter model on heterogeneous directed networks*, `arXiv:2506.12169v3` (`2025-06-18`), in
`namespace Papers.arxiv_2506_12169` (exported via [`Papers/arxiv_2506_12169.lean`](Papers/arxiv_2506_12169/)).

## Formalization Notes

The notes below record minor typographical and normalization discrepancies encountered in the compiled
source `main.tex` of Luca Avena, Federico Capannoli, Diego
Garlaschelli, and Rajat Subhra Hazra, *Voter model on heterogeneous directed networks*
(`arXiv:2506.12169v3`, 2025), together with the corresponding Lean 4 witnesses and repaired
statements in `namespace Papers.arxiv_2506_12169`.

### 1. Out-degree normalization and single-site update display in Section II.A

- **Source location (`arXiv:2506.12169v3`, `main.tex`, Section II.A, lines 740–749)**:
  1. Equation `(2)` (`\eqref{eq:VM rates}`, lines 740–742) defines the random-walk transition rates
     on a directed multigraph as $q(x, y) = A(x, y) / d_x^+$ where
     $A(x, y) \coloneqq |\{e \in E \mid e = (x, y)\}|$ counts parallel directed edges from $x$ to
     $y$, while the inline sentence defines $d_x^+$ as "the number of vertices connected to $x$ via
     an outgoing edge." On multigraphs with parallel edges (as produced by the Configuration Model
     and Directed Configuration Model in Section II.B, lines 788–795, where $d_x^+$ is defined as
     the total number of outgoing directed edges), dividing $A(x, y)$ by the cardinality of the
     distinct out-neighbor set fails to normalize row sums to $1$.
  2. The unnumbered display on lines 744–748 writes the post-update configuration $\eta^{x \to y}$
     as
     $$\eta^{x \to y}(z) = \begin{cases} \eta(y), & \text{if } z = x, \\ \eta(x), & \text{otherwise}, \end{cases}$$
     printing $\eta(x)$ rather than $\eta(z)$ in the `otherwise` branch (whereas the prose on line
     750 specifies that only vertex $x$ adopts the opinion of vertex $y$).
- **Lean 4 witnesses (`Papers/arxiv_2506_12169/VoterModel.lean`)**:
  - `Papers.arxiv_2506_12169.outNeighbors_card_lt_outDeg_fin_two`: on the loopless, strongly
    connected, $2$-bi-regular two-vertex multigraph `doubleEdgeFinTwo` ($A(0, 1) = A(1, 0) = 2$),
    `|(outNeighbors 0)| = 1 < 2 = outDeg 0` and $\sum_y A(0, y) / |(outNeighbors 0)| = 2 \ne 1$.
  - `Papers.arxiv_2506_12169.literalPaperVoterUpdate_discrepancy_fin_three`: on the loopless,
    strongly connected, $2$-bi-regular three-vertex bidirectional cycle `biCycleFinThree`,
    `literalPaperVoterUpdate` overwrites the opinion of the uninvolved vertex $z = 2$.
- **Amended formalization (`Papers/arxiv_2506_12169/VoterModel.lean`)**:
  - `DirectedMultigraph.outDeg` defines $d_x^+ = \sum_{y \in V} A(x, y)$, for which
    `DirectedMultigraph.rwRate_sum_eq_one` proves $\sum_{y \in V} q(x, y) = 1$ whenever $d_x^+ > 0$.
  - `voterUpdate` defines $\eta^{x \to y}(z) = \eta(y)$ if $z = x$ and $\eta(z)$ otherwise
    (`Function.update η x (η y)`).

### 2. Inline consensus exponent for $1 < \alpha < 2$ (Section I) and $\beta$ row of Table II (Section III.B)

- **Source location (`arXiv:2506.12169v3`, `main.tex`, Section I line 690 and Section III.B Table II line 1248)**:
  1. In Section I (line 690), the inline summary of the Sood–Redner power-law scaling for
     $1 < \alpha < 2$ prints $n^{2 - \alpha/\alpha}$ (which evaluates to $n^{1}$) instead of the
     parenthesized exponent $n^{2(\alpha - 1)/\alpha}$ given in Section III.A Table I (line 910).
  2. In Section III.B, equation `(14)` (`\eqref{eq:def-rho-gamma-delta-beta}`, lines 1100–1104)
     defines $\beta = \frac{1}{m}\sum_{x \in [n]} (d_x^-)^2 = \hat{m}_2^- / \hat{m}_1^-$. Using the
     truncated Pareto moments on lines 863–879 ($m_1^- \sim \log n$ at $\alpha = 1$,
     $m_1^- \sim n^{(1 - \alpha)/\alpha}$ for $0 < \alpha < 1$, $m_2^- \sim n$ at $\alpha = 1$, and
     $m_2^- \sim n^{(2 - \alpha)/\alpha}$ for $0 < \alpha < 1$), the ratio $\beta = m_2^- / m_1^-$
     has order $\Theta(n / \log n)$ at $\alpha = 1$ and $\Theta(n^{1/\alpha})$ for $0 < \alpha < 1$.
     In Table II (`\label{tab:delta and beta}`, line 1248), the $\beta$ row instead lists the
     unnormalized second-moment orders $n$ (for $\alpha = 1$) and $n^{(2 - \alpha)/\alpha}$ (for
     $0 < \alpha < 1$); the $\vartheta$ row directly below (line 1250) already uses the divided
     orders $\log^2(n)\,n^{-1}$ and $n^{-1}$.
- **Lean 4 witnesses (`Papers/arxiv_2506_12169/DegreeAsymptotics.lean`)**:
  - `Papers.arxiv_2506_12169.not_isTheta_truncConsensusPred_inline_exp`: at $\alpha = 3/2 \in (1, 2)$,
    $x_{\min} = 2$, $Y = 1$, $u = 1/2$, disproves `truncConsensusPred =Θ[atTop] n ^ (2 - α / α)` and
    proves `truncConsensusPred =Θ[atTop] n ^ (2 * (α - 1) / α)`.
  - `Papers.arxiv_2506_12169.not_isTheta_truncBeta_alpha_one_linear`: at $\alpha = 1$,
    $x_{\min} = 2$, $Y = 1$, disproves `truncBeta =Θ[atTop] n` and proves
    `truncBeta =Θ[atTop] (n / log n)`.
  - `Papers.arxiv_2506_12169.not_isTheta_truncBeta_alpha_half_rawSecondMoment`: at
    $\alpha = 1/2 \in (0, 1)$, $x_{\min} = 2$, $Y = 1$, disproves
    `truncBeta =Θ[atTop] n ^ ((2 - α) / α)` and proves `truncBeta =Θ[atTop] n ^ (1 / α)`.
- **Amended formalization (`Papers/arxiv_2506_12169/DegreeAsymptotics.lean`)**:
  - `isTheta_truncConsensusPred`, `isTheta_truncBeta_one`, `isTheta_truncBeta_of_lt_one`, and
    `isTheta_truncThetaOrder` establish the exact asymptotic orders across all five tail regimes.

### 3. Complete-graph PQV prefactor in Section V and factor of $2$ in $\frac{1}{\chi} \sim 2 m_\pi \pi_\Delta$ in Section VI

- **Source location (`arXiv:2506.12169v3`, `main.tex`, Section V line 1437 and Section VI lines 1546–1553)**:
  1. Section V (line 1437) states that on the complete graph $K_n$, the empirical opinion density
     $\mathcal{O}_n(t)$ has predictable quadratic variation derivative
     $\frac{n}{n - 1}\mathcal{O}_n(t)(1 - \mathcal{O}_n(t))$, and that speeding up time by $n$
     ("which is the leading order of the consensus and of $2 m_\pi$ in this setting") yields the
     standard Wright–Fisher generator $\frac{x(1 - x)}{2}\frac{d^2}{dx^2}$. Evaluating equation
     `(25)` (`\eqref{PQV}`, line 1452) on the loopless complete graph $K_n$ ($\pi(x) = 1/n$,
     $q(x, y) = \frac{1}{n - 1}\mathbf{1}_{x \ne y}$) gives the unrescaled PQV derivative
     $$\frac{d}{dt}\langle \mathcal{O}_n \rangle_t = \frac{2}{n - 1}\,\mathcal{O}_n(t)(1 - \mathcal{O}_n(t));$$
     speeding up time by $m_\pi(K_n) = \frac{(n - 1)^2}{2n} \sim \frac{n}{2}$ produces the prefactor
     $\frac{n}{2} \cdot \frac{2}{n - 1} = \frac{n}{n - 1} \to 1$ corresponding to
     $dY_t = \sqrt{Y_t(1 - Y_t)}\,dW_t$ (generator $\frac{1}{2}x(1 - x)f''(x)$), whereas speeding up
     by $n \sim 2 m_\pi$ multiplies the PQV derivative by $2$.
  2. Section VI equation `(28)` (`\eqref{eq:chi}`, line 1547) writes
     $\frac{1}{\chi} \sim m_\pi \pi_\Delta$ and line 1553 illustrates this on $K_n$ via
     "$\pi(x) = 1/n$ and it is known that $m_\pi \sim n$, giving $m_\pi \pi_\Delta \approx 1$ and
     thus $\chi = 1$." Under the continuous-time random walk `(4)` (`\eqref{CTRW}`), two independent
     walkers on $K_n$ each jump at rate $1$, so off-diagonal pairs meet at rate $\frac{2}{n - 1}$
     and $m_\pi(K_n) = \frac{(n - 1)^2}{2n} \sim \frac{n}{2}$ (matching line 1437 and equation
     `(21)` `m_\pi \sim n \vartheta / 2` on line 1361). With $\pi_\Delta(K_n) = 1/n$ and
     $\chi(K_n) = \sqrt{1 - \frac{1}{n - 1}} \to 1$ from `(29)` (`\eqref{eq: chi DCM}`), the
     unscaled product $m_\pi(K_n)\,\pi_\Delta(K_n)\,\chi(K_n)$ converges to $1/2$ rather than $1$.
     Including the factor of $2$ from the discordant-edge product expectation
     $\mathbf{E}_{\mathrm{Bern}(u)^{\otimes V}}[\mathrm{pqvRate}_G] = 2 \pi_\Delta u(1 - u)$ gives
     $$\frac{1}{\chi} \sim 2\,m_\pi\,\pi_\Delta \qquad (2\,m_\pi\,\pi_\Delta\,\chi \to 1),$$
     which holds on $K_n$ and reconciles $m_\pi \sim n \vartheta / 2$ with the $d$-regular identity
     $\chi \cdot \vartheta = 1$.
- **Lean 4 witnesses (`Papers/arxiv_2506_12169/WrightFisherDiffusion.lean` & `EnsembleConjectures.lean`)**:
  - `Papers.arxiv_2506_12169.pqvRate_complete_three_ne_printed`: on $K_3$ at $\eta = (1, 0, 0)$
    ($\mathcal{O}_3 = 1/3$), proves $\mathrm{pqvRate}_{K_3}(\eta) = 2/9 \ne 1/3$, while
    $\frac{3}{2}\,\mathrm{pqvRate}_{K_3}(\eta) = \frac{3}{3 - 1}\mathcal{O}_3(1 - \mathcal{O}_3) = 1/3$.
  - `Papers.arxiv_2506_12169.tendsto_unscaled_meeting_diag_chi_completeDigraph_half` and
    `Papers.arxiv_2506_12169.not_tendsto_unscaled_meeting_diag_chi_completeDigraph_one`: along
    $K_{n+3}$, prove $m_\pi(K_{n+3})\,\pi_\Delta(K_{n+3})\,\chi(K_{n+3}) \to 1/2$ and disprove
    convergence to $1$.
- **Amended formalization (`WrightFisherDiffusion.lean`, `CompleteStarBenchmarks.lean`, `EnsembleConjectures.lean`)**:
  - `pqvRate_complete_eq`, `pqvRate_rescaled_complete_eq`, `integral_bernoulliHomMeasure_pqvRate`,
    `stationaryMeetingTime_completeDigraph`, `DcmEffectiveDiffusionConjecture`, and
    `tendsto_completeDigraph_meeting_and_diffusion`.

### 4. Logarithmic coupon-collector lower bound on full absorption vs. $O(1)$ hub scale for $0 < \alpha < 1$

- **Source location (`arXiv:2506.12169v3`, `main.tex`, Section I line 690, Section III.A Table I lines 906–916, and Section III.B lines 1112 & 1250)**:
  - Section I (line 690) and Section III.A Table I (lines 906–916) state that for infinite-mean
    power-law tails $0 < \alpha < 1$, the expected consensus time $\mathbf{E}[\tau^u_{\mathrm{cons}}]$
    scales as $O(1)$ ("constant time as $n$ increases"), and Section III.B equation `(16)`
    (`\eqref{eq: conjecture genereal expected consensus}`, line 1112) together with Table II (line
    1250, $\vartheta \sim n^{-1}$) similarly predicts $H(u)\,\vartheta\,n = \Theta(1)$ for full
    monochromatic absorption $\tau^u_{\mathrm{cons}} = \inf\{t \ge 0 : \eta_t \in \{\bar{0}, \bar{1}\}\}$
    defined in equation `(3)` (`\eqref{eq: consenus time def}`, line 754).
  - Under the unit-rate pull voter generator `(1)` (`\eqref{eq:generator VM}`, line 736), each
    vertex updates its opinion at rate at most $1$, so reducing a minority opinion of size $k$ to
    $0$ across all $n$ vertices requires at least coupon-collector time $\frac{1}{2} H_k \ge
    \frac{1}{2}\log(k + 1)$. Consequently, for every interior initial density $u \in (0, 1)$,
    $\mathbf{E}_u[\tau^u_{\mathrm{cons}}(G_n)] \to +\infty$ (at least logarithmically in $n$) along
    every sequence of strongly connected directed multigraphs $G_n$ on $n$ vertices; the $O(1)$
    Sood–Redner / $H(u)\,\vartheta\,n$ scale in the $0 < \alpha < 1$ (and star-graph) regime
    captures hub / $\pi$-weighted opinion fixation prior to the logarithmic leaf-absorption tail
    (whereas for $\alpha \ge 1$, the predicted $(\log n)^a n^b \ge (\log n)^2$ scales dominate the
    $\Omega(\log n)$ coupon-collector phase).
- **Lean 4 witnesses (`Papers/arxiv_2506_12169/EnsembleConjectures.lean`)**:
  - `Papers.arxiv_2506_12169.expectedConsensusTimeFrom_ge_minorityHarmonicPotential`: proves
    $\mathbf{E}_\eta[\tau_{\mathrm{cons}}(G)] \ge \frac{1}{2} H_{\min(k_0(\eta), k_1(\eta))}$ on
    every finite strongly connected directed multigraph $G$ with positive out-degrees.
  - `Papers.arxiv_2506_12169.tendsto_expectedConsensusTime_atTop_of_isStronglyConnected` and
    `Papers.arxiv_2506_12169.not_isBigO_one_expectedConsensusTime_of_isStronglyConnected`: prove
    that for every $u \in (0, 1)$ and every eventually strongly connected network sequence $G_n$ on
    `Fin n` with positive out-degrees (inhabited e.g. by `completeDigraph (n + 2)` and
    `starDigraph (n + 1)`), $\mathbf{E}_u[\tau^u_{\mathrm{cons}}(G_n)] \to +\infty$ and is not
    $O(1)$.
  - `Papers.arxiv_2506_12169.not_dcmConsensusConjecture_of_isBigO_one` and
    `Papers.arxiv_2506_12169.not_dcmRelativeConsensusConjecture_of_isBigO_one`: prove that
    whenever $\vartheta_n n = O(1)$ and $u \in (0, 1)$, neither `DcmConsensusConjecture` nor
    `DcmRelativeConsensusConjecture` can hold for full $n$-vertex absorption.
- **Amended formalization (`DegreeAsymptotics.lean`, `CompleteStarBenchmarks.lean`, `EnsembleConjectures.lean`)**:
  - The $O(1)$ Sood–Redner, stationary-meeting, and $\vartheta_n n$ prefactor asymptotics for
    $0 < \alpha < 1$ and $K_{1,m}$ are proved directly on the degree/meeting functionals
    (`isTheta_truncConsensusPred`, `isTheta_truncThetaOrder`, `tendsto_soodRednerScale_starDigraph`,
    `tendsto_stationaryMeetingTime_starDigraph`), paired with the exact universal harmonic lower
    bound on $\mathbf{E}_u[\tau^u_{\mathrm{cons}}]$ and the bounded-scale obstruction theorems above.

## Source & Attribution

- **Title**: *Voter model on heterogeneous directed networks*
- **Author(s)**: Luca Avena, Federico Capannoli, Diego Garlaschelli, Rajat Subhra Hazra
- **Copyright**: Copyright © 2025 Luca Avena, Federico Capannoli, Diego Garlaschelli, Rajat Subhra Hazra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12169 (`arXiv:2506.12169v3`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Proved results vs. `Prop`-formalized ensemble conjectures**:
  - All deterministic and probabilistic definitions, generator/semigroup identities, invariant
    measure classifications, coalescing-walk dualities, truncated Pareto and DCM prefactor $\vartheta$
    asymptotics (Tables I and II), Configuration Model and Directed Configuration Model stub-pairing
    laws, Fréchet maximum-degree convergence, Kingman exponential series expectations
    ($\mathbf{E}[\sum_{k > K_u} Z_k] = 2 H(u)$), complete-graph ($K_n$ Moran model) and star-graph
    ($K_{1,m}$) benchmarks, opinion-density martingale and predictable quadratic variation
    identities, Wright–Fisher generator and effective parameter $\chi$ properties, disconnected
    component consensus factorizations, universal coupon-collector harmonic lower bounds, and
    inter-conjecture implications are proved under standard Lean axioms.
  - Random-graph scaling laws that `arXiv:2506.12169v3` states as conjectures, heuristic
    predictions, or background expectations on the CM, DCM, $\alpha$-CM, and $\alpha$-DCM ensembles
    (`CmLogMixingConjecture`, `AlphaCmAnnealedConsensusConjecture`,
    `AlphaCmQuenchedConsensusConjecture`, `DcmConsensusConjecture`,
    `DcmRelativeConsensusConjecture`, `AlphaDcmConsensusConjecture`,
    `AlphaDcmRelativeConsensusConjecture`, `LccConsensusConjecture`, `LsccConsensusConjecture`,
    `LsccRelativeConsensusConjecture`, `DcmMeetingTimeConjecture`, and
    `DcmEffectiveDiffusionConjecture`) are formalized as explicit `Prop` predicates in
    `EnsembleConjectures.lean` directly on the constructed ensemble probability measures
    (`cmGraphMeasure`, `dcmGraphMeasure`, `alphaCmMeasure`, `alphaDcmMeasure`).
  - Empirical simulation box plots and scatter plots (Figures 1–7) are outside formal scope.
- **Source notes**: Minor typographical and normalization discrepancies in `arXiv:2506.12169v3` are
  documented with Lean counterexample witnesses and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2506.12169v3`) | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| Sec. I & II.A (`\ref{sec:VoterDef}`) | [`VoterModel.lean`](Papers/arxiv_2506_12169/VoterModel.lean) | Finite `DirectedMultigraph`, out-/in-degrees, `rwRate`, `rwGenerator`, unique `rwStationaryDist`, `rwMixingTime`, pull `voterUpdate` & `voterGenerator`, monochromatic invariant-measure classification on strongly connected graphs, `consensusSurvival`, exponential tail decay, and Poisson-equation consensus time formula |
| Sec. I, II.A & IV | [`CoalescingDuality.lean`](Papers/arxiv_2506_12169/CoalescingDuality.lean) | Subset coalescing random walk (`coalescingStep`, `coalescingRate`, `coalescingGenerator`), generator and semigroup duality `P_t(1_{A-ones})(η) = Q_t(1_{⊆ supp η})(A)`, and consensus survival identity `consensusSurvivalFrom_eq_one_sub_coalescing` |
| Sec. I & III (`\ref{DirectedConsesus}`, Tables I & II) | [`DegreeAsymptotics.lean`](Papers/arxiv_2506_12169/DegreeAsymptotics.lean) | Binary `voterEntropy` $H(u)$, `soodRednerScale` & Cauchy–Schwarz regularity iff, `truncParetoMoment` & `truncConsensusPred` across all 5 heavy-tail regimes (Table I), DCM functionals `dcmDelta`, `dcmBeta`, `dcmRho`, `dcmGamma`, `dcmTheta`, deterministic $\Theta((m_1^-)^2 / m_2^-)$ sandwich, $d$-regular $\sqrt{d/(d-1)}$, and Table II regimes |
| Sec. II.B (`\ref{subsection:CM defs}`) | [`ConfigurationModels.lean`](Papers/arxiv_2506_12169/ConfigurationModels.lean) | Undirected CM multigraph `cmToMultigraph` & deterministic reversible stationary law, DCM stub bijection `DCMConfig` (`m!` count, `dcmToMultigraph`, Eulerian deterministic vs. non-Eulerian realization-dependent stationary law), permutation-coupled Pareto bi-degrees, `WithHighProbability`, and Fréchet `maxRealDeg` limit |
| Sec. IV (`\ref{sec: MFtheory: Coalescence}`) | [`MeanFieldCoalescence.lean`](Papers/arxiv_2506_12169/MeanFieldCoalescence.lean) | Kingman exponential series `kingmanSeriesMeasure`, mixed-geometric ancestor count `oliAncestorMeasure`, exact expectation $\mathbf{E}[\sum_{k > K_u} Z_k] = 2 H(u)$, pairwise `stationaryMeetingTime` $m_\pi$, `expectedCoalescenceTime`, domination $\mathbf{E}_u[\tau_{\mathrm{cons}}] \le \mathbf{E}[\tau_{\mathrm{coal}}]$, and `HasReversibleMeanFieldMixing` / `HasDirectedMeanFieldMixing` |
| Sec. I, IV & VI | [`CompleteStarBenchmarks.lean`](Papers/arxiv_2506_12169/CompleteStarBenchmarks.lean) | Complete-graph Moran benchmark `completeDigraph` ($t_{\mathrm{mix}} \le \log 4$, $m_\pi(K_n) = (n-1)^2/(2n)$, exact `moranProfile`, $\mathbf{E}_u[\tau_{\mathrm{cons}}(K_n)] / n \to H(u)$) and star-graph `starDigraph` breakdown ($\pi_\Delta \to 1/4$, failure of directed mean-field mixing, $m_\pi(K_{1,m}) = (5m-3)/(4(m+1)) \to 5/4$, Sood–Redner scale $\to 4 H(u)$) |
| Sec. V (`\ref{sec: MFtheory: diffusions}`) | [`WrightFisherDiffusion.lean`](Papers/arxiv_2506_12169/WrightFisherDiffusion.lean) | `empOpinionDensity` (martingale iff doubly stochastic / regular), `weightedOpinionDensity` $M_n$ (universal zero drift, jump bound $\le \pi_{\max}$, fixation probability $M_n(\eta)$), carré du champ / `pqvRate` identity, `outDiscordantEdges` & `normWeightedDiscordance`, product-measure expectation $2 \pi_\Delta u(1 - u)$, and $K_n$ PQV formulas |
| Sec. V & VI | [`WrightFisherParameter.lean`](Papers/arxiv_2506_12169/WrightFisherParameter.lean) | `wrightFisherGenerator` & `scaledWrightFisherGenerator` on $[0, 1]$, Itô SDE & Kingman moment action $\binom{k}{2}(x^{k-1} - x^k)$, absorbing-boundary martingale problem, and effective DCM parameter `dcmChi` ($\frac{1}{2} \le 1 - \frac{1}{\delta} < \chi < 1 - \frac{1}{2\delta} < 1$, $d$-regular $\chi \cdot \vartheta = 1$, and `truncChi` heavy-tail limits) |
| Sec. III.B.1 (`Connectivity`) | [`DisconnectedConsensus.lean`](Papers/arxiv_2506_12169/DisconnectedConsensus.lean) | Component-local consensus `IsComponentConsensus` & `expectedLocalConsensusTime`, disjoint-union multigraph factorization `disjointSum`, two-component global-vs-local survival separation, induced `IsLargestWeakComponent` (LCC) & `IsLargestStrongComponent` (LSCC), and `localSoodRednerScale` / `localDcmTheta` |
| Sec. I, II.B, III, IV & VI | [`EnsembleConjectures.lean`](Papers/arxiv_2506_12169/EnsembleConjectures.lean) | Universal coupon-collector harmonic lower bound `expectedConsensusTimeFrom_ge_minorityHarmonicPotential` ($\mathbf{E}_u[\tau_{\mathrm{cons}}(G)] \to \infty$ across all strongly connected networks), ensemble laws (`cmGraphMeasure`, `dcmGraphMeasure`, `alphaCmMeasure`, `alphaDcmMeasure`), `Prop` conjectures, logical implications, and $K_{n+3}$ verifications |
