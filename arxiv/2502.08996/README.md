# Masked Modulation: High-Throughput Half-Duplex ISAC Transmission Waveform Design (`arXiv:2502.08996v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yifeng Xiong, Junsheng Mu, Shuangyang Li, Marco Lops, and Jianhua Zhang,
*Masked Modulation: High-Throughput Half-Duplex ISAC Transmission Waveform Design*,
`arXiv:2502.08996v2` (`cs.IT` / `math.IT`, 2025).

## Scope

- Every compiled definition, lemma, proposition, corollary, and Singer difference-set example
  (Table II) in `main.tex` (`arXiv:2502.08996v2`) is formalized in
  `namespace Papers.arxiv_2502_08996` under **standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Section V (*Numerical Results*, Figs. 3–13) presents Monte Carlo and radar imaging plots
  illustrating the analytical theorems proved in Sections II–IV; all analytical claims and Table II
  Singer difference-set parameters are proved formally.
- Three equations in `arXiv:2502.08996v2`—the random-mask expected ARGI formula in Proposition 4,
  the mainlobe-to-AESL ratio and its asymptotic form in Section IV-C, and the slow-time 2D sidelobe
  formula in Corollary 2—contain algebraic or boundary omissions under the paper's standing
  assumptions (alongside minor cyclic modulo and summation-index typos in Proposition 8 and
  Corollary 2). Each is formalized with its sharp corrected formula alongside compiling
  counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2502_08996/ErrataCounterexamples.lean) and documented in
  [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2502_08996.lean](Papers/arxiv_2502_08996/): top-level export importing all seven
  paper modules.
- [Defs.lean](Papers/arxiv_2502_08996/Defs.lean): binary transmission masks (`IsBinaryMask`), duty cycle (`dutyCycle`),
  periodic autocorrelation (`periodicACF`), mask cross-correlation (`maskCrossCorr`), triple
  correlation (`maskTripleCorr`), sidelobe matrix (`sidelobeMatrix`), unit-power rotationally
  symmetric constellations (`IsUnitPowerConstellation`, `IsRotationallySymmetricConstellation`,
  `IsValidConstellation`, Assumptions 1–2), range glint index (`rgi`, `argi`), sidelobe metrics
  (`isl`, `aesl`, `pesl`), energy accumulation efficiency (`energyAccumulationEfficiency`),
  communication throughput (`commThroughput`), and slow-time MASM definitions (`slowTimeMask`,
  `slowTimeSidelobe`, `slowTimeBlindZone`).
- [RangeGlint.lean](Papers/arxiv_2502_08996/RangeGlint.lean): algebraic properties of `argi` (`argi_neg`,
  `argi_add_const`, Proposition 1), energy efficiency bound
  `energyAccumulationEfficiency_le_quarter` and equality characterization, Fourier fourth-norm
  representation (`argi_cyclicMainlobe_eq`, `argi_maskCrossCorr_eq`, Proposition 2), power spectral
  variance identity (`argi_cyclicMainlobe_eq_powerSpectralVariance`), time-domain variance identity
  (`eargi_alternative`, Lemma 1), `(0,1)`-to-`(+1,-1)` autocorrelation relation
  (`one_sub_two_mul_mem_pm_one`, `periodicACF_one_sub_two_mul`, `argi_periodicACF_one_sub_two_mul`,
  Lemma 2), and equivalence of mainlobe-fluctuation-ideal masks with cyclic difference sets
  (`isMainlobeFluctuationIdeal_iff_exists_isDifferenceSet`).
- [Expectation.lean](Papers/arxiv_2502_08996/Expectation.lean): fourth-order constellation moment identity
  (`integral_four_constellation`), expected partial RGI (`expected_partial_rgi_eq`,
  `expected_partial_rgi_ideal`, Lemma 3), expected ARGI (`expected_argi_eq`,
  `expected_argi_eq_of_ideal`, Proposition 3), monotonicity in $\mu_4$
  (`expected_argi_mono_fourthMoment`), expected sidelobe levels (`sidelobeMatrix_eq_dft`,
  `expected_correlatorOutput_norm_sq`, Proposition 5), constant AESL
  (`aesl_expected_correlatorOutput_eq`, Proposition 6), PESL lower bound
  (`ceildiv_le_pesl_expected_correlatorOutput`, `pesl_expected_correlatorOutput_eq_of_isPESLIdeal`,
  Corollary 1), and half-duplex vs. full-duplex dynamic range comparison
  (`halfDuplex_mainlobe_div_aesl_eq_of_ideal`, `tendsto_halfDuplex_mainlobe_div_aesl_sub_linear`).
- [SingerIdeal.lean](Papers/arxiv_2502_08996/SingerIdeal.lean): Singer difference-set masks from $\mathrm{PG}(n, q)$
  hyperplane intersections (`dutyCycle_singerMask`,
  `singer_isMainlobeFluctuationIdeal_and_isPESLIdeal`, Proposition 7), explicit verifications of all
  four rows of the Singer CDS examples table (Table II in `main.tex`:
  `singer_pg_two_two_ideal`, `singer_pg_two_three_ideal`, `singer_pg_three_two_ideal`,
  `singer_pg_three_three_ideal`), and a joint QPSK + $\mathrm{PG}(2, 2)$ non-vacuity witness
  (`qpsk_pg_two_two_joint_witness`).
- [SlowTime.lean](Papers/arxiv_2502_08996/SlowTime.lean): piecewise-constant slow-time MASM cross-correlation formula
  (`slowTime_maskCrossCorr_eq`, Proposition 8), off-blind-zone first-order mainlobe-fluctuation
  ideality (`slowTime_firstOrder_ideal_off_blindZone`), and piecewise-bilinear 2D sidelobe level
  formula (`slowTime_sidelobeMatrix_eq`, `slowTime_sidelobeMatrix_eq_linear_of_zero_crossDiff`,
  `slowTime_expected_correlatorOutput_eq`, Corollary 2).
- [RandomMasks.lean](Papers/arxiv_2502_08996/RandomMasks.lean): exact expected ARGI for i.i.d. Bernoulli random
  transmission masks (`expected_argi_random_bernoulli_mask`, Proposition 4).
- [ErrataCounterexamples.lean](Papers/arxiv_2502_08996/ErrataCounterexamples.lean): compiling counterexamples to the three
  source equation inaccuracies documented in Formalization Notes
  (`erratum_random_masks_odd_counterexample`, `erratum_random_masks_n_two_counterexample`,
  `erratum_atmr_counterexample`, and `erratum_slowTime_sidelobe_counterexample`).
- [PaperLib/Analysis/Complex/IsValidConstellation/Basic.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/IsValidConstellation/Basic.lean):
  paper-independent rotationally symmetric unit-power complex constellation predicates, fourth-order
  mixed moments (`IsRotSymUnitConstellation.integral_four_mul`), QPSK product realizations, and
  cyclic `{0, 1}` unitary DFT / Wiener–Khinchin / power spectral variance identities.
- [PaperLib/Combinatorics/DifferenceSet/SingerHyperplane.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/DifferenceSet/SingerHyperplane.lean):
  paper-independent triple hyperplane intersection trichotomy (`card_inf_inf_eq_or`) and Singer
  difference-set construction in $\mathrm{PG}(n, q)$.

## Formalization Notes

The notes below record mathematical inaccuracies and index typos found in `main.tex`
(`arXiv:2502.08996v2`) under the paper's standing assumptions, together with compiling
counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2502_08996/ErrataCounterexamples.lean) and sharp corrected
formulas in [RandomMasks.lean](Papers/arxiv_2502_08996/RandomMasks.lean), [Expectation.lean](Papers/arxiv_2502_08996/Expectation.lean), and
[SlowTime.lean](Papers/arxiv_2502_08996/SlowTime.lean).

### 1. Expected ARGI of Random Bernoulli Masks (Proposition 4, `main.tex:445-449`)

- **Source statement (Proposition 4, `main.tex:443-449`)**:
  For i.i.d. $\mathrm{Bern}(\rho)$ transmission masks of length $N$ and unit-power rotationally
  symmetric constellation symbols with fourth moment $\mu_4$, the paper states
  $$\mathbb{E}\{\overline{g}(\mathbf{r}_{\mathrm{m}})\}
    = \frac{\rho^2(1-\rho)^2 N(N-2)}{N-1}
      + (\mu_4 - 1)\frac{\rho(1-\rho)N^2(\rho N - 1)}{(N-1)^2}.$$
- **Why it does not hold under standing assumptions**:
  1. In the deterministic (first) term, the appendix derivation (`main.tex:889-911`) assumes that
     for each $p \in \mathbb{Z}_N$ and $k \neq 0$, the shifts $p + k$ and $p - k$ are always
     distinct in $\mathbb{Z}_N$, which fails when $N$ is even and $k = N/2$ (the unique order-2
     element of $\mathbb{Z}_N$). Consequently, the numerator factor is $N(N-2)$ only for even $N$,
     and is $N(N-3)$ for odd $N$.
  2. In the constellation-dependent (second) term, taking the expectation of
     $\frac{1}{(N-1)^2} S(N - S)(S - 1)$ where $S = \sum_{n=0}^{N-1} m_{\mathrm{t},n} \sim
     \mathrm{Bin}(N, \rho)$ yields
     $\mathbb{E}[S(N-S)(S-1)] = N(N-1)(N-2)\rho^2(1-\rho)$, so dividing by $(N-1)^2$ gives
     $(\mu_4 - 1)\frac{\rho^2(1-\rho)N(N-2)}{N-1}$ rather than
     $(\mu_4 - 1)\frac{\rho(1-\rho)N^2(\rho N - 1)}{(N-1)^2}$ (which simply substitutes
     $\mathbb{E}[S] = \rho N$ into the deterministic formula instead of taking the expectation of
     the cubic polynomial).
- **Counterexamples**:
  - `erratum_random_masks_odd_counterexample` (`N = 3`, `ρ = 1/2`, QPSK with `μ₄ = 1`): every
    binary sequence of length $3$ has constant off-zero periodic autocorrelation, so the true
    expected ARGI is `0`, whereas the formula in Proposition 4 yields `3/32`.
  - `erratum_random_masks_n_two_counterexample` (`N = 2`, `ρ = 1/4`, `μ₄ = 2`): with $N - 1 = 1$
    non-zero delay bin ($k = 1$), the sample variance is identically `0`, whereas the formula in
    Proposition 4 yields `-3/8 < 0`.
- **Adjusted formulation** (`expected_argi_random_bernoulli_mask` in [RandomMasks.lean](Papers/arxiv_2502_08996/RandomMasks.lean)):
  $$\mathbb{E}\{\overline{g}(\mathbf{r}_{\mathrm{m}})\}
    = \begin{cases}
        \dfrac{\rho^2(1-\rho)^2 N(N-2)}{N-1}
        + (\mu_4 - 1)\dfrac{\rho^2(1-\rho)N(N-2)}{N-1}, & N \text{ even}, \\[8pt]
        \dfrac{\rho^2(1-\rho)^2 N(N-3)}{N-1}
        + (\mu_4 - 1)\dfrac{\rho^2(1-\rho)N(N-2)}{N-1}, & N \text{ odd}.
      \end{cases}$$

### 2. Mainlobe-to-AESL Ratio (Section IV-C, `main.tex:599-605`)

- **Source statement (Section IV-C, `main.tex:599-605`)**:
  For mainlobe-fluctuation-ideal transmission masks, the paper writes
  $$\frac{\mathbb{E}\{|r_{k,k}|^2\}}{\mathbb{E}\{|r_{k,l}|^2\}}
    = \frac{\rho(1-\rho)(N-1)(N-2)}{\rho N - 1} + (\mu_4 - 1)\frac{N-2}{N-1}$$
  and deduces the large-$N$ asymptotic $(1-\rho)N + \mu_4 + 1$.
- **Why it does not hold under standing assumptions**:
  Dividing the true expected squared mainlobe level $\rho^2 N^2 + (\mu_4 - 1)\rho N$ (from the
  diagonal second moment at `main.tex:927`, with $a_k = \rho(1-\rho)N^2/(N-1)$) by the true AESL
  $\frac{\rho(1-\rho)N^2(\rho N - 1)}{(N-1)(N-2)}$ (Proposition 6, `main.tex:516`) gives
  $$\frac{\rho(1-\rho)N^2(N-2)}{(N-1)(\rho N - 1)} + (\mu_4 - 1)\frac{N-2}{\rho N - 1}.$$
  The finite-$N$ ratio formula (`main.tex:599-602`) omits a factor of $N/(N-1)$ in the first term
  and replaces the denominator $\rho N - 1$ by $N - 1$ in the second term; consequently the
  asymptotic expansion (`main.tex:605`) gives constant offset $\mu_4 + 1$ instead of
  $\frac{\mu_4 + \rho^2 - 2\rho}{\rho}$.
- **Counterexample** (`erratum_atmr_counterexample`):
  - For the $\mathrm{PG}(2, 2)$ Singer difference-set mask (`N = 7`, `ρ = 3/7`) with QPSK symbols
    (`μ₄ = 1`), the true mainlobe-to-AESL ratio is `5`, whereas the paper's finite-$N$ ratio
    formula gives `180/49`.
  - For `ρ = 1/2` and `μ₄ = 2`, the true large-$N$ offset is
    $\frac{2 + (1/2)^2 - 2(1/2)}{1/2} = \frac{5}{2}$, whereas the paper's asymptotic expression gives
    $2 + 1 = 3$.
- **Adjusted formulation** (`halfDuplex_mainlobe_div_aesl_eq_of_ideal` and
  `tendsto_halfDuplex_mainlobe_div_aesl_sub_linear` in [Expectation.lean](Papers/arxiv_2502_08996/Expectation.lean)):
  $$\frac{\mathbb{E}\{|r_{k,k}|^2\}}{\mathrm{AESL}}
    = \frac{\rho(1-\rho)N^2(N-2)}{(N-1)(\rho N - 1)} + (\mu_4 - 1)\frac{N-2}{\rho N - 1}
    = (1-\rho)N + \frac{\mu_4 + \rho^2 - 2\rho}{\rho} + O(N^{-1}).$$

### 3. Slow-Time 2D Sidelobe Formula and Index Conventions (Proposition 8 and Corollary 2, `main.tex:648-692`)

- **Source statement (Corollary 2, `main.tex:677-692`)**:
  For piecewise-constant slow-time masks $\mathbf{m}_{\mathrm{t}} = \widetilde{\mathbf{m}}_{\mathrm{t}}
  \otimes \mathbf{1}_T$ with $N = LT$, the paper states
  $$\mathbb{E}\{|r_{k_1 T + l_1, k_2 T + l_2}|^2\}
    = T\widetilde{a}_{k_1, k_2} + l_1 d^{(1)}_{k_1, k_2} + l_2 d^{(2)}_{k_1, k_2}$$
  for $0 \le l_1, l_2 < T$ with $k_1 T + l_1 \neq 0$ and $k_2 T + l_2 \neq 0$.
- **Why the three-term formula does not hold for $l_1, l_2 > 0$**:
  Expanding each block of $T$ fast-time samples into its overlap intervals of lengths
  $T - \max(l_1, l_2)$, $|l_1 - l_2|$, and $\min(l_1, l_2)$ produces a piecewise-bilinear
  interpolation with four corner weights $(T - l_1)(T - l_2)/T$, $l_1(T - l_2)/T$,
  $(T - l_1)l_2/T$, and $l_1 l_2 / T$, which simplifies to
  $$T\widetilde{a}_{k_1, k_2} + l_1 d^{(1)}_{k_1, k_2} + l_2 d^{(2)}_{k_1, k_2}
    + \min(l_1, l_2)\bigl(\widetilde{a}_{k_1+1, k_2+1} - \widetilde{a}_{k_1+1, k_2}
      - \widetilde{a}_{k_1, k_2+1} + \widetilde{a}_{k_1, k_2}\bigr).$$
  The formula in Corollary 2 (`main.tex:683-685`) omits the bilinear cross-difference term whenever
  both $l_1 > 0$ and $l_2 > 0$.
- **Cyclic modulo and index typos in Proposition 8 (`main.tex:656`, `1087`) and Corollary 2 (`main.tex:679-692`)**:
  - In **Proposition 8** (`main.tex:656`), the cyclic difference is written
    $d_k = \widetilde{a}_{(k+1)\bmod N} - \widetilde{a}_k$ with `bmod N` instead of `bmod L` (and
    its proof in Appendix D, `main.tex:1087`, writes $k = 0, \dots, N-1$ instead of $k = 0, \dots,
    L-1$). Because the slow-time mask $\widetilde{\mathbf{m}}_{\mathrm{t}} \in \{0, 1\}^L$ has
    period $L$ rather than $N = LT$, the index $(k+1)$ must be reduced modulo $L$; this is
    formalized as `((k + 1 : ℕ) : ZMod L)` in `slowTime_maskCrossCorr_eq`.
  - In **Corollary 2** (`main.tex:679-692`), the slow-time sidelobe sum writes $\sum_{n=1}^N$
    instead of $\sum_{n=1}^L$, the differences $d^{(1)}_{k_1, k_2}$ and $d^{(2)}_{k_1, k_2}$
    likewise write `bmod N` instead of `bmod L`, and the condition $k_1 T + l_1 \neq 0$,
    $k_2 T + l_2 \neq 0$ omits the off-diagonal sidelobe requirement
    $k_1 T + l_1 \neq k_2 T + l_2$. These conventions are clarified in `slowTimeSidelobe`,
    `slowTime_sidelobeMatrix_eq`, and `slowTime_expected_correlatorOutput_eq`.
- **Counterexample** (`erratum_slowTime_sidelobe_counterexample`):
  For $L = 3$, $T = 2$, slow-time mask $\widetilde{\mathbf{m}}_{\mathrm{t}} = (1, 0, 0)$, and
  $(k_1, l_1) = (0, 1)$, $(k_2, l_2) = (1, 1)$, the true slow-time sidelobe is `0`, whereas the
  paper's three-term formula evaluates to `1`.
- **Adjusted formulation** (`slowTime_sidelobeMatrix_eq` and `slowTime_expected_correlatorOutput_eq` in
  [SlowTime.lean](Papers/arxiv_2502_08996/SlowTime.lean)):
  $$\mathbb{E}\{|r_{k_1 T + l_1, k_2 T + l_2}|^2\}
    = T\widetilde{a}_{k_1, k_2} + l_1 d^{(1)}_{k_1, k_2} + l_2 d^{(2)}_{k_1, k_2}
      + \min(l_1, l_2)\bigl(\widetilde{a}_{k_1+1, k_2+1} - \widetilde{a}_{k_1+1, k_2}
        - \widetilde{a}_{k_1, k_2+1} + \widetilde{a}_{k_1, k_2}\bigr).$$

## Source & Attribution

- **Title**: Masked Modulation: High-Throughput Half-Duplex ISAC Transmission Waveform Design
- **Authors / Creators**: Yifeng Xiong, Junsheng Mu, Shuangyang Li, Marco Lops, Jianhua Zhang
- **Retained Copyright Notice**: Copyright © 2025 Yifeng Xiong, Junsheng Mu, Shuangyang Li,
  Marco Lops, Jianhua Zhang
- **Source Location**: <https://arxiv.org/abs/2502.08996> (`arXiv:2502.08996v2`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an
  AI-generated adapted work translating the mathematical definitions, theorem statements, and
  proofs from `arXiv:2502.08996v2`.
- **Warranty Disclaimer**: As provided under Section 5 of the CC BY 4.0 license, the original
  work and this adaptation are provided on an "as-is" basis without warranties or conditions of
  any kind, either express or implied.
- **No Endorsement**: As provided under Section 2(a)(5)(B) of the CC BY 4.0 license, neither the
  original authors nor arXiv endorse this adaptation.
