# Phasor Notation of Dynamic Mode Decomposition (`arXiv:2509.03183v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, exact analytical benchmark decompositions, and
multi-resolution band-weighted phasor expressions from *"Phasor notation of Dynamic Mode
Decomposition"* (`arXiv:2509.03183v1`).

## Source & Attribution

* **Title**: Phasor notation of Dynamic Mode Decomposition
* **Authors**: Karl Lapo, Samuele Mosso, and J. Nathan Kutz
* **Copyright**: Copyright © 2025 Karl Lapo, Samuele Mosso, J. Nathan Kutz (retained under the
  source license)
* **Source**: https://arxiv.org/abs/2509.03183 (formalized version: `arXiv:2509.03183v1`,
  submitted 2025-09-03)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is provided under CC BY 4.0 without warranties
  of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International
  Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2509_03183/`,
  `Papers/arxiv_2509_03183.lean`, and the accompanying `README.md` file are an
  AI-generated formal mathematical adaptation of the source preprint in Lean 4, translating the
  paper's definitions, equations, analytical examples, and derivations into machine-checked
  declarations and proofs. No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Mathematical Scope

* **Formalized**: All mathematical definitions, Euler and harmonic-addition identities,
  conjugate-pair cancellation and complex-to-phasor equivalence theorems, single-mode imaginary
  non-cancellation, odd-rank self-conjugate mode existence, time-delay embedding invariances,
  exact rank-4 conjugate-pair realization and spatial/symmetry analysis of the Section 3 uniscale
  benchmark (`f_1`, `f_2`, `\hat{f}_1`, `\hat{f}_2`), analytical properties of the Section 4.2
  multiscale dynamical components (FitzHugh–Nagumo unique equilibrium and high-amplitude
  dissipation, unforced Duffing Hamiltonian conservation and boundedness, 40-dimensional orthogonal
  spatial mixing, and translating Gaussian wave-packet extrema and midpoint dropout), and
  Section 4.1/4.3 `mrCOSTS` band-weighted phasor identities, convex/scaling bounds, exact
  covariance discrepancy formula, slow-variation error bound, two-window exponential decay
  crossover and asymptotic dominance, and local frozen-envelope transient wave-packet separation.
* **Outside formal scope (empirical solver runs)**: Numerical fits produced by the `PyDMD`
  variable-projection optimizer and discrete sliding-window `mrCOSTS` algorithm, together with
  the plotted visual comparisons and empirical relative reconstruction error percentages reported
  in Figures 1–4 (`1.5 × 10⁻⁷` in Section 3 and `3.6%`–`6.8%` / `4.5%` in Section 4.3), are
  numerical experiments rather than formal theorems and are not formalized.

## Paper-to-Module Mapping

| Paper section (`arXiv:2509.03183v1`) | Lean module | Key formalized results |
| :--- | :--- | :--- |
| Sections 1, 2 & 4 (`eq:DMD-model`, `eq:DMD-phasor-notation`, `eq:phase-shift-single-mode`, `eq:DMD-waveform`, `eq:DMD-spatial-pattern`) | `Papers/arxiv_2509_03183/Defs.lean` | Core DMD mode structure `Papers.arxiv_2509_03183.DmdMode`, complex evaluation `Papers.arxiv_2509_03183.DmdMode.eval` and `Papers.arxiv_2509_03183.dmdEval`, conjugation `Papers.arxiv_2509_03183.DmdMode.conj`, `Papers.arxiv_2509_03183.IsConjugatePaired`, real trigonometric sum `Papers.arxiv_2509_03183.dmdRealSum`, phasor shift `Papers.arxiv_2509_03183.DmdMode.phaseShift` (built on canonical `Real.arctan2` from `PaperLib.Geometry.Euclidean.AnnularSector`), waveform `Papers.arxiv_2509_03183.DmdMode.waveform`, spatial pattern `Papers.arxiv_2509_03183.DmdMode.spatialPattern`, phasor evaluation `Papers.arxiv_2509_03183.dmdPhasorEval`, time-delay shift `Papers.arxiv_2509_03183.DmdMode.timeDelay`, and amplitude scaling `Papers.arxiv_2509_03183.DmdMode.scaleAmplitude`. |
| Sections 1 & 2 (`\label{sect:dmd-phasor-notation}`, Eqs. `eq:DMD-model`–`eq:recon_single-conj-pair`) | `Papers/arxiv_2509_03183/PhasorNotation.lean` | Harmonic-addition identities `Papers.arxiv_2509_03183.mul_cos_add_mul_sin` and `Papers.arxiv_2509_03183.mul_cos_sub_mul_sin`; Euler expansions and conjugate-pair cancellation `Papers.arxiv_2509_03183.DmdMode.eval_add_conj_eval`; odd-rank self-conjugate mode theorems `Papers.arxiv_2509_03183.DmdMode.conj_eq_self_iff` and `Papers.arxiv_2509_03183.IsConjugatePaired.exists_self_conj_of_odd`; unconditional conjugation invariance `Papers.arxiv_2509_03183.DmdMode.conj_spatialPattern` and `Papers.arxiv_2509_03183.DmdMode.conj_waveform`; equivalence `Papers.arxiv_2509_03183.IsConjugatePaired.dmdEval_eq_dmdPhasorEval`; time-delay embedding invariances `Papers.arxiv_2509_03183.DmdMode.timeDelay_spatialPattern` and `Papers.arxiv_2509_03183.DmdMode.timeDelay_waveform_sub`. |
| Section 3 (`\label{sect:uniscale-results}`, `f_1`, `f_2`, `\hat{f}_1`, `\hat{f}_2`) | `Papers/arxiv_2509_03183/UniscaleExample.lean` | Benchmark signals `Papers.arxiv_2509_03183.uniscaleF1` and `Papers.arxiv_2509_03183.uniscaleF2` (built on canonical `Real.sech` from `PaperLib.Analysis.SpecialFunctions.HyperbolicSecant`) and target spatial patterns `Papers.arxiv_2509_03183.uniscaleSpatialPattern1` and `Papers.arxiv_2509_03183.uniscaleSpatialPattern2`; exact rank-4 conjugate-paired realization `Papers.arxiv_2509_03183.uniscaleModes` (`Papers.arxiv_2509_03183.uniscaleModes_dmdEval`, `Papers.arxiv_2509_03183.uniscaleModes_dmdPhasorEval`); exact recovery of `\hat{f}_1` and `\hat{f}_2` via `2 b \lvert\boldsymbol{\phi}\rvert` (`Papers.arxiv_2509_03183.two_mul_uniscaleMode1_spatialPattern`, `Papers.arxiv_2509_03183.two_mul_uniscaleMode2_spatialPattern`) contrasted with interior nodes and sign reversals of classical `2 b \boldsymbol{\phi}^R` on `[-5, 5]`; absorption of the `\tanh` sign flip into `waveform` and alternating spatial evenness and oddness across time (`Papers.arxiv_2509_03183.uniscaleMode2_waveform_even_iff`, `Papers.arxiv_2509_03183.uniscaleMode2_waveform_odd_on_ne_zero_iff`). |
| Subsection 4.2 (`\label{eq:slow-mode}`, orthogonal mixing) | `Papers/arxiv_2509_03183/MultiscaleDynamics.lean` | FitzHugh–Nagumo vector field `Papers.arxiv_2509_03183.fitzhughNagumoField`, unique equilibrium `Papers.arxiv_2509_03183.existsUnique_fitzhughNagumoField_eq_zero`, and dissipative divergence `Papers.arxiv_2509_03183.fitzhughNagumoDivergence_neg`; unforced Duffing vector field `Papers.arxiv_2509_03183.duffingField`, conserved Hamiltonian `Papers.arxiv_2509_03183.duffingEnergy` (`Papers.arxiv_2509_03183.duffingEnergy_eq_of_hasDerivAt`), and uniform trajectory bounds; 40-dimensional stacking and `O(40)` mixing `Papers.arxiv_2509_03183.multiscaleOscillatorSignal` with exact Euclidean energy identity `Papers.arxiv_2509_03183.sum_multiscaleOscillatorSignal_sq`. |
| Subsections 4.2 & 4.3 | `Papers/arxiv_2509_03183/TransientWavePacket.lean` | Translating Gaussian wave packet `Papers.arxiv_2509_03183.transientWavePacket`, full 40-grid signal `Papers.arxiv_2509_03183.multiscaleTotalSignal`, spatial peak trajectory `Papers.arxiv_2509_03183.transientSigmaX_eq_one_iff`, temporal maxima `Papers.arxiv_2509_03183.transientSigmaT_eq_one_iff_of_mem_Icc`, midpoint vanishing `Papers.arxiv_2509_03183.transientWavePacket_half`, and concrete parameter summary `Papers.arxiv_2509_03183.paperBenchmark_summary`. |
| Sections 4.1 & 4.3 (`\label{sect:mrCOSTS-phasor-notation}`, Eqs. `eq:mrCOSTS-summed`–`eq:summed-waveform`) | `Papers/arxiv_2509_03183/MrCostsBands.lean` | Band superposition `Papers.arxiv_2509_03183.bandEval`, phasor sum `Papers.arxiv_2509_03183.bandPhasorSum`, positive band amplitude `Papers.arxiv_2509_03183.bandAmplitude` (`Papers.arxiv_2509_03183.bandAmplitude_pos`), weighted spatial pattern `Papers.arxiv_2509_03183.bandSpatialPattern`, and weighted waveform `Papers.arxiv_2509_03183.bandWaveform` bounded in `[-1, 1]` (`Papers.arxiv_2509_03183.abs_bandWaveform_le_one`) and invariant under uniform positive amplitude scaling; conjugate-pair band equivalence `Papers.arxiv_2509_03183.IsBandConjugatePaired.bandEval_eq_bandPhasorSum`; exact covariance discrepancy identity `Papers.arxiv_2509_03183.bandPhasorSum_sub_mul_eq_double_sum_div` and slow-variation error bound `Papers.arxiv_2509_03183.abs_bandPhasorSum_sub_mul_le`. |
| Subsections 4.1 & 4.3 (two-window dominance & transient band decomposition) | `Papers/arxiv_2509_03183/MrCostsAsymptotics.lean` | Concrete two-window non-exactness witness `Papers.arxiv_2509_03183.nonExactModes_bandPhasorSum_ne_mul`; overlapping-window exponential decay crossover `Papers.arxiv_2509_03183.DmdMode.exp_mul_amplitude_lt_iff` and `t \to \infty` dominance (`Papers.arxiv_2509_03183.tendsto_bandSpatialPattern_twoWindowBand_atTop`, `Papers.arxiv_2509_03183.tendsto_bandWaveform_twoWindowBand_sub_atTop`); local frozen-envelope separation of `transientWavePacket` (`Papers.arxiv_2509_03183.transientBandModes_mul_eq_transientWavePacket`). |

## Formalization Notes

1. **Intermediate Sign in Harmonic-Addition Display (`main_article_arxiv.tex:180-182`, `arXiv:2509.03183v1`)**:
   In Section 2.2, `\label{eq:DMD-phasor-notation-as-sum}` (line 171) writes each summand as
   $b_j e^{\mu_j t} (\boldsymbol{\phi}_j^R \cos(\omega_j t) - \boldsymbol{\phi}_j^I \sin(\omega_j t))$,
   and `\label{eq:trig-id_linear-sum}` (line 177) gives $a \cos(\theta) + b \sin(\theta) = \sqrt{a^2 + b^2}\,\cos(\theta - \mathrm{atan2}(b, a))$.
   Setting $a = \boldsymbol{\phi}_j^R$ and $b = -\boldsymbol{\phi}_j^I$ yields $+\mathrm{atan2}(\boldsymbol{\phi}_j^I, \boldsymbol{\phi}_j^R)$ directly (`Papers.arxiv_2509_03183.mul_cos_sub_mul_sin`). The unnumbered intermediate display on lines 180–182 prints $-\mathrm{atan2}(\boldsymbol{\phi}_j^I, \boldsymbol{\phi}_j^R)$ before lines 183–185 restore the `+` sign in `\label{eq:DMD-phasor-notation}`, which is used consistently thereafter.
   - **Disproof under standing paper assumptions**: `Papers.arxiv_2509_03183.erratumConjPairModes_minus_sum_ne_dmdRealSum` (with non-vacuity theorems `Papers.arxiv_2509_03183.erratumConjPairModes_isConjugatePaired`, `Papers.arxiv_2509_03183.erratumConjPairModes_amplitude_pos`, `Papers.arxiv_2509_03183.erratumConjPairModes_zero_ne_one`, `Papers.arxiv_2509_03183.erratumConjPairModes_spatialMode_ne_zero`) proves that for the rank-2 conjugate-pair family with $\boldsymbol{\phi}_1(x) = i$, $\lambda_1 = i$, $b_1 = 1$ at $t = \pi/2$, the complex superposition, real sine-cosine sum, and `\label{eq:DMD-phasor-notation}` evaluate to $-2$, whereas the intermediate `-` expression evaluates to $+2$.
   - **Verified resolution**: `Papers.arxiv_2509_03183.mul_cos_sub_mul_sin`, `Papers.arxiv_2509_03183.dmdPhasorEval_eq_dmdRealSum`, and `Papers.arxiv_2509_03183.IsConjugatePaired.dmdEval_eq_dmdPhasorEval` establish `\label{eq:DMD-phasor-notation}` identically.

2. **Minor Notational Typos (`main_article_arxiv.tex:297` and `main_article_arxiv.tex:322`, `arXiv:2509.03183v1`)**:
   - In `\label{eq:summed-waveform}` (line 297), `\cos(\omega{j, k, \ell}t + \boldsymbol{\varphi}_{j, k, \ell})` omits the subscript underscore before `{j, k, \ell}`; formalized as `(modes m).angularFreq * t + (modes m).phaseShift x` in `Papers.arxiv_2509_03183.bandWaveform`.
   - In the unnumbered stacked row vector on lines 319–324 (line 322), `u & v & \cdots & u & v` stands for the ten stacked copies of the FitzHugh–Nagumo state pair `[v, w]` defined in `\label{eq:slow-mode}` and specified on line 317; formalized via `Papers.arxiv_2509_03183.stackSlow v w`.
