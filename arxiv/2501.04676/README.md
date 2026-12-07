# Discrete $\mu$-Dichotomy Spectrum: Beyond Uniformity and New Insights

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Álvaro Castañeda, Claudio A. Gallegos, and Néstor Jara, *"Discrete
$\mu$-dichotomy spectrum: beyond uniformity and new insights"* (`arXiv:2501.04676v1`). Every
definition, lemma, proposition, theorem, corollary, conjecture, and concrete example across
Sections 1–5 of the source paper is formalized and verified from **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.

## Source & Attribution

- **Title**: *Discrete $\mu$-dichotomy spectrum: beyond uniformity and new insights*
- **Author(s)**: Álvaro Castañeda, Claudio A. Gallegos, Néstor Jara
- **Copyright**: Copyright © 2025 Álvaro Castañeda, Claudio A. Gallegos, Néstor Jara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04676 (`arXiv:2501.04676`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Architecture

Root umbrella: `Papers/arxiv_2501_04676.lean`

| Module | Scope |
|---|---|
| `Papers/arxiv_2501_04676/TrigDensity.lean` | Irrational-rotation density of $(\cos n, \sin n)$ along positive and negative integer subsequences. |
| `Papers/arxiv_2501_04676/CosOscillation.lean` | Scalar cosine-oscillation difference system on $\mathbb{Z}$, transition operator, forward/backward/growth bounds, unbounded trajectories, and sharp dichotomy exponent bounds. |
| `Papers/arxiv_2501_04676/Dichotomy.lean` | Section 2: linear difference systems on $\mathbb{Z}$, invariant projectors (general and nonsingular), discrete growth rates $\mu$, uniform ($\mu\mathrm{D}$), nonuniform ($\mathrm{N}\mu\mathrm{D}$), and slow nonuniform ($\mathrm{sN}\mu\mathrm{D}$) dichotomies, and equivalence with multiplicative exponential dichotomy. |
| `Papers/arxiv_2501_04676/Manifolds.lean` | Subsection 2.1: invariant manifolds, stable and unstable manifolds $\mathcal{S}$ and $\mathcal{U}$, Whitney sum $\mathcal{S} \oplus \mathcal{U}$, Lemma 2.6, Definition 2.7 ($\mathrm{USP}$, $\mathrm{UPP}$), Lemma 2.9, and unconditional splitting under $\mathrm{sN}\mu\mathrm{D} + \mathrm{USP}$ (Lemma 2.17). |
| `Papers/arxiv_2501_04676/SlowDichotomy.lean` | Subsections 2.1–2.2: Examples 2.10, 2.12, and 2.14, plus formal statements, $\mathrm{N}\mu\mathrm{D}$ verification, and general counterexamples to Conjectures 2.15 and 2.16. |
| `Papers/arxiv_2501_04676/Spectrum.lean` | Section 3: $\gamma$-weighted systems, four dichotomy spectra and resolvent sets ($\Sigma_{\mu\mathrm{D}}$, $\Sigma_{\mathrm{N}\mu\mathrm{D}}$, $\Sigma_{\mathrm{sN}\mu\mathrm{D}}$, $\Sigma_{\mathrm{sN}\mu\mathrm{D}}^{\mathrm{UPP}}$), openness/closedness (Lemma 3.3), $(\mathrm{N}\mu, \varepsilon)$-bounded growth (Definition 3.5), spectral boundedness (Lemma 3.7), and Lemmas 3.8–3.9. |
| `Papers/arxiv_2501_04676/SpectralTheorem.lean` | Section 3: **Theorem 3.11** — Spectral Theorem for $\mathrm{N}\mu\mathrm{D}$ (and its uniform specialization `spectral_theorem_muD`). |
| `Papers/arxiv_2501_04676/SlowSpectrum.lean` | Subsections 3.1–3.2: spectral/resolvent inclusions, Example 3.13, Example 3.14, Remark 3.15 (`fourSpectraStep_strict_chain`), local constancy of `uppDimMap` (Lemma 3.17), and `HasWeightedUSPP`. |
| `Papers/arxiv_2501_04676/USPPSpectrum.lean` | Subsection 3.2: Lemmas 3.19 and 3.20, and **Theorem 3.21** — Spectral Theorem for $\mathrm{sN}\mu\mathrm{D}$ verifying $\mathrm{UPP}$. |
| `Papers/arxiv_2501_04676/OptimalRatios.lean` | Section 4: parameter regions $\mathrm{St}_P$ and $\mathrm{Un}_P$ (Definition 4.1, Proposition 4.3, Remark 4.4), optimal ratios $\mathfrak{st}_P$ and $\mathfrak{un}_P$, Lemma 4.6, Remark 4.7, Proposition 4.9, Theorem 4.10, and Remark 4.11. |
| `Papers/arxiv_2501_04676/KinematicSimilarity.lean` | Section 5: continuous nonuniform kinematic similarity (Definition 5.1, Lemma 5.2), discrete weak kinematic similarity (Definitions 5.4 and 5.6, Remark 5.5), Example 5.8 refuting Corollary 5.7 (Chu et al., Cor. 3.9), Lemmas 5.9 and 5.10, and near-spectrum obstruction to Eq. (5.9). |

---

## Theorem-to-Lean Correspondence

| Paper Item (`arXiv:2501.04676v1`) | Lean Declaration (`Papers.arxiv_2501_04676.*`) | Module |
|---|---|---|
| Eq. (1.1), transition operator $\Phi(k, n)$ | `IsSolution`, `fwdEvol`, `evolOp`, `evolOp_comp` | `Dichotomy.lean` |
| Invariant projector (general & nonsingular) | `IsInvariantProjector`, `bwdComplEvol`, `IsInvariantProjector.comm_evolOp` | `Dichotomy.lean` |
| Def. 2.1 & Eq. (2.1) (discrete growth rate $\mu$, quadratic rate $\mathrm{q}$) | `DiscreteGrowthRate`, `expGrowthRate`, `polyGrowthRate`, `quadGrowthRate` | `Dichotomy.lean` |
| Def. 2.2 ($\mu\mathrm{D}$, $\mathrm{N}\mu\mathrm{D}$, $\mathrm{sN}\mu\mathrm{D}$) | `HasDichotomyBounds`, `AdmitsMuDWith`, `AdmitsNMuDWith`, `AdmitsSNMuDWith`, `AdmitsMuD`, `AdmitsNMuD`, `AdmitsSNMuD` | `Dichotomy.lean` |
| Rem. 2.4 (Eq. (2.2)) & Rem. 2.5 | `expGrowthRate_dichotomyBounds_iff_multiplicative`, `chu_parameter_cone_ssubset` | `Dichotomy.lean` |
| Subsec. 2.1 & Lem. 2.6 (invariant, stable & unstable manifolds; $\mathrm{im}\,P \subseteq \mathcal{S}$, $\ker P \subseteq \mathcal{U}$) | `IsInvariantManifold`, `stableManifold`, `unstableManifold`, `IsWhitneySum`, `projector_manifolds_subset_of_sNmuD` | `Manifolds.lean` |
| Def. 2.7 ($\mathrm{USP}$ and $\mathrm{UPP}$) | `HasUSP`, `hasUSP_iff_whitneySum`, `HasUPP` | `Manifolds.lean` |
| Lem. 2.9 ($\mathrm{N}\mu\mathrm{D}$ / $\mu\mathrm{D} \Rightarrow \mathcal{S} \oplus \mathcal{U}, \mathrm{USP}, \mathrm{UPP}$) | `splitting_and_usp_upp_of_nmuD`, `splitting_and_usp_upp_of_muD` | `Manifolds.lean` |
| Ex. 2.10 ($x(n+1) = e^{-2n-1}x(n)$) & Rem. 2.11 | `quadDecayStep`, `quadDecay_sNED_and_not_NED`, `quadDecay_not_hasUSP`, `quadDecay_hasUPP` | `SlowDichotomy.lean` |
| Ex. 2.12 (piecewise exponential; disproof + repair) | `piecewiseExpLiteral_not_fundamental`, `piecewiseExpLiteral_bwd_bound_one_false`, `piecewiseExp_sNED_and_not_NED` | `SlowDichotomy.lean` |
| Ex. 2.14 (cosine oscillation: $\mathrm{sNED}$, $\neg\mathrm{NED}$, $\mathrm{USP}$, $\mathrm{UPP}$) | `cosOsc_sNED_and_not_NED_and_usp_upp` | `SlowDichotomy.lean` |
| Conj. 2.15 (USPP) & Conj. 2.16 (projector commutation) ($\mathrm{N}\mu\mathrm{D}$ validity & general refutations) | `USPPConjecture`, `ProjCommConjecture`, `satisfiesUSPPEquiv_and_projComm_of_nmuD`, `not_usppConjecture`, `not_projCommConjecture` | `SlowDichotomy.lean` |
| Lem. 2.17 (unconditional repair: $\mathrm{sN}\mu\mathrm{D} + \mathrm{USP} \Rightarrow \mathrm{UPP}$ and splitting) | `upp_and_splitting_of_sNmuD_of_usp`, `upp_and_splitting_of_projComm_of_sNmuD_of_usp` | `Manifolds.lean` / `SlowDichotomy.lean` |
| Def. 3.1, Eqs. (3.1)–(3.2) (weighted system & shift formulas) | `weightedSystem`, `fwdEvol_weightedSystem_shift`, `bwdComplEvol_weightedSystem_shift`, `isInvariantProjector_weightedSystem_iff` | `Spectrum.lean` |
| Def. 3.2 & Def. 3.12 (four spectra & resolvents) | `muSpectrum`, `nmuSpectrum`, `sNmuSpectrum`, `uppSNmuSpectrum`, `muResolvent`, `nmuResolvent`, `sNmuResolvent`, `uppSNmuResolvent` | `Spectrum.lean` |
| Lem. 3.3 (openness of resolvent sets / closedness of spectra) | `isOpen_muResolvent`, `isOpen_nmuResolvent`, `isOpen_sNmuResolvent`, `isClosed_spectra` | `Spectrum.lean` |
| Def. 3.5 & Rem. 3.6 ($(\mathrm{N}\mu, \varepsilon)$-bounded growth) | `HasBoundedGrowthWith`, `HasNMuBoundedGrowth`, `HasMuBoundedGrowth`, `expGrowthRate_boundedGrowth_iff_multiplicative` | `Spectrum.lean` |
| Lem. 3.7 (boundedness of $\Sigma_{\mathrm{N}\mu\mathrm{D}}$ and $\Sigma_{\mu\mathrm{D}}$ under bounded growth) | `isBounded_nmuSpectrum_of_hasNMuBoundedGrowth`, `isBounded_muSpectrum_of_hasMuBoundedGrowth` | `Spectrum.lean` |
| Lem. 3.8 & Lem. 3.9 (constancy on intervals; 5-way TFAE on $\mathcal{S}_\zeta \cap \mathcal{U}_\gamma$) | `manifolds_eq_of_interval_subset_nmuResolvent`, `manifolds_eq_of_interval_subset_muResolvent`, `nmu_manifold_inter_spectrum_rank_tfae`, `mu_manifold_inter_spectrum_rank_tfae` | `Spectrum.lean` |
| Thm. 3.11 (Spectral Theorem for $\mathrm{N}\mu\mathrm{D}$ and $\mu\mathrm{D}$) | `spectral_theorem_nmuD`, `spectral_theorem_muD` | `SpectralTheorem.lean` |
| Subsec. 3.1 & Eqs. (3.3)–(3.5) (spectral inclusions & gap inclusions) | `spectrum_inclusions`, `resolvent_inclusions`, `connectedComponentIn_nmuResolvent_subset_uppSNmuResolvent` | `SlowSpectrum.lean` |
| Ex. 3.13 (quadratic-decay spectra; disproof of $\Sigma_{\mathrm{qD}} = \mathbb{R}$ + exact $[-1, 1]$) | `quadDecay_sNmuSpectrum`, `quadDecay_uppSNmuSpectrum`, `quadDecay_nmuSpectrum`, `quadDecay_muSpectrum_ne_univ`, `quadDecay_muSpectrum` | `SlowSpectrum.lean` |
| Ex. 3.14 (cosine-oscillation spectra) | `cosOsc_spectra` | `SlowSpectrum.lean` |
| Rem. 3.15 (strict separation $\Sigma_{\mathrm{sNED}} \subsetneq \Sigma_{\mathrm{sNED}}^{\mathrm{UPP}} \subsetneq \Sigma_{\mathrm{NED}} \subsetneq \Sigma_{\mathrm{ED}}$) | `fourSpectraStep`, `fourSpectraStep_strict_chain` | `SlowSpectrum.lean` |
| Def. 3.16 & Lem. 3.17 (dimension map $\dim_A$ & local constancy) | `uppDimMap`, `isLocallyConstant_uppDimMap`, `uppDimMap_eq_of_connectedComponentIn_eq` | `SlowSpectrum.lean` |
| Subsec. 3.2 (weighted USPP hypothesis & cosine-oscillation witness) | `HasWeightedUSPP`, `hasWeightedUSPP_of_usppConjecture`, `cosOsc_hasWeightedUSPP` | `SlowSpectrum.lean` |
| Lem. 3.19 & Lem. 3.20 (repaired under `HasWeightedUSPP`) | `eq_proj_of_uppDimMap_eq`, `connectedComponentIn_uppSNmuResolvent_eq_of_proj_eq` | `USPPSpectrum.lean` |
| Thm. 3.21 (Spectral Theorem for $\mathrm{sN}\mu\mathrm{D}$ verifying $\mathrm{UPP}$, repaired under `HasWeightedUSPP`) | `spectral_theorem_uppSNmuD` | `USPPSpectrum.lean` |
| Sec. 4 & Def. 4.1 (parameter perturbations; $\mathrm{St}_P$ and $\mathrm{Un}_P$) | `AdmitsSNMuDWith.mono_params`, `AdmitsNMuDWith.mono_params`, `stableRegion`, `unstableRegion` | `OptimalRatios.lean` |
| Prop. 4.3 & Rem. 4.4 | `stableRegion_subset_of_boundedGrowth`, `unstableRegion_subset_of_boundedGrowth`, `sNmuRegions_bounds_and_unbounded` | `OptimalRatios.lean` |
| Def. 4.5, Lem. 4.6, Rem. 4.7, Def. 4.8 ($\mathfrak{st}_P^\gamma$, $\mathfrak{un}_P^\gamma$) | `optimalStableRatio`, `optimalUnstableRatio`, `hasBoundedGrowthWith_weightedSystem`, `weighted_regions_uniform_subset_on_Ioo`, `weightedOptimalStableRatio`, `weightedOptimalUnstableRatio` | `OptimalRatios.lean` |
| Prop. 4.9 (monotonicity, $1$-Lipschitz bounds, and continuity) | `weightedOptimalUnstableRatio_bounds`, `weightedOptimalStableRatio_bounds`, `antitoneOn_and_continuousOn_weightedOptimalUnstableRatio`, `antitoneOn_and_continuousOn_weightedOptimalStableRatio` | `OptimalRatios.lean` |
| Thm. 4.10 (endpoint and $\pm\infty$ limits of $\mathfrak{st}_P^\gamma$ & $\mathfrak{un}_P^\gamma$) | `tendsto_weightedOptimalUnstableRatio_left_zero`, `tendsto_weightedOptimalStableRatio_right_zero`, `tendsto_neg_weightedOptimalStableRatio_one_atTop`, `tendsto_weightedOptimalUnstableRatio_zero_atBot` | `OptimalRatios.lean` |
| Rem. 4.11 (characterization of spectral boundary points) | `eq_left_endpoint_of_tendsto_unstable_zero`, `eq_right_endpoint_of_tendsto_stable_zero` | `OptimalRatios.lean` |
| Def. 5.1, Lem. 5.2 (Silva, Lem. 13), Rem. 5.3 | `ContinuousGrowthRate`, `contExpGrowthRate`, `IsNonuniformLyapunovMatrix`, `AreContKinematicallySimilar`, `cont_kinematic_similarity_tfae` | `KinematicSimilarity.lean` |
| Def. 5.4, Rem. 5.5, Def. 5.6 | `IsWeaklyNondegenerate`, `IsMuWeaklyNondegenerate`, `isMuWeaklyNondegenerate_expGrowthRate_iff`, `AreWeaklyKinematicallySimilar`, `AreMuWeaklyKinematicallySimilar` | `KinematicSimilarity.lean` |
| Cor. 5.7 (Chu et al., Cor. 3.9) & Ex. 5.8 (Claims 1–4) + Rem. 5.11 | `cosOsc_hasBoundedGrowthWith`, `cosOsc_nmuSpectrum_and_optimalRatios`, `cosOsc_shift_weaklyKinematicallySimilar`, `cosOsc_shift_spectra_noninvariance`, `ChuWeakKSInvarianceClaim`, `not_chuWeakKSInvarianceClaim` | `KinematicSimilarity.lean` |
| Lem. 5.9 (Eq. (5.9)) & Lem. 5.10 | `admitsNMuDWith_of_muWeaklyKinematicallySimilar`, `muWeaklyKinematicallySimilar_weightedSystem` | `KinematicSimilarity.lean` |
| Subsec. 5.3 (near-spectrum obstruction to Lem. 5.9; disproof + repair) | `not_weightedOptimalUnstableRatio_add_three_mul_neg`, `near_spectrum_lemma_5_9_obstruction` | `KinematicSimilarity.lean` |

---

## Formalization Notes

This section records minor mathematical discrepancies identified in the preprint
Álvaro Castañeda, Claudio A. Gallegos, and Néstor Jara, *"Discrete $\mu$-dichotomy spectrum:
beyond uniformity and new insights"*, `arXiv:2501.04676v1`
(`Newintroresumida.tex`), together with the corresponding
machine-checked counterexamples and repaired theorems proved under standard Lean axioms.

---

### 1. Piecewise threshold index in Example 2.12 (`Newintroresumida.tex:472–499`)

- **Source statement (`Newintroresumida.tex:472–499`)**: Defines the scalar difference equation
  $x(n + 1) = A(n) x(n)$ with piecewise multiplier
  $$A(n) = \begin{cases} e^{-1} & \text{if } n \ge -1, \\ e^{1} & \text{if } n < -1, \end{cases}$$
  and states that $X(n) = e^{-\lvert n\rvert}$ is a fundamental matrix satisfying unit-constant
  slow exponential dichotomy bounds $\Phi(k, n) \le e^{-(k - n)} e^{2\lvert n\rvert}$ ($k \ge n$)
  and $\Phi(k, n) \le e^{k - n} e^{2\lvert n\rvert}$ ($k \le n$).
- **Discrepancy**: At $n = -1$, the literal formula gives $A(-1) = e^{-1}$, so
  $A(-1) X(-1) = e^{-1} \cdot e^{-1} = e^{-2} \neq 1 = X(0)$, and the actual transition value
  $\Phi(-1, 0) = A(-1)^{-1} = e^{1}$ violates the unit-constant backward bound
  $\Phi(-1, 0) \le e^{-1} \cdot e^{0} = e^{-1}$.
  - **Lean disproofs** (`Papers/arxiv_2501_04676/SlowDichotomy.lean`):
    - `Papers.arxiv_2501_04676.piecewiseExpLiteral_not_fundamental`
    - `Papers.arxiv_2501_04676.piecewiseExpLiteral_bwd_bound_one_false`
- **Natural repair**: Shifting the threshold by one step to $n \ge 0$ vs. $n < 0$
  (`piecewiseExpStep`: $A(n) = e^{-1}$ for $n \ge 0$ and $A(n) = e^{1}$ for $n < 0$) makes
  $X(n) = e^{-\lvert n\rvert}$ an exact fundamental solution for all $n \in \mathbb{Z}$ and
  satisfies every unit-constant slow exponential dichotomy bound and non-`NED` property in
  Example 2.12.
  - **Lean repaired theorem** (`Papers/arxiv_2501_04676/SlowDichotomy.lean`):
    - `Papers.arxiv_2501_04676.piecewiseExp_sNED_and_not_NED`

---

### 2. Uniform quadratic spectrum in Example 3.13 (`Newintroresumida.tex:786–810`)

- **Source statement (`Newintroresumida.tex:809`)**: For the scalar system
  $x(n + 1) = e^{-2n - 1} x(n)$ with quadratic discrete growth rate
  $\mathrm{q}(n) = e^{\mathrm{sgn}(n) n^2}$, the concluding display writes
  $$\emptyset = \Sigma_{\mathrm{sNqD}} \subset (-1, 1) = \Sigma_{\mathrm{sNqD}}^{\mathrm{UPP}}
    \subset [-1, 1] = \Sigma_{\mathrm{NqD}} \subset \mathbb{R} = \Sigma_{\mathrm{qD}}.$$
- **Discrepancy**: Because the exact transition operator is $\Phi(k, n) = e^{-(k^2 - n^2)}$ and
  $$-(k^2 - n^2) \le \mathrm{sgn}(k - n)\bigl(\mathrm{sgn}(k) k^2 - \mathrm{sgn}(n) n^2\bigr)$$
  for all $k, n \in \mathbb{Z}$, the system actually satisfies **uniform** $\mathrm{q}$-bounded
  growth ($\varepsilon = 0$) with constants $\widehat{K} = 1$ and $a = 1$. Consequently, for every
  $\gamma > 1$ (with $P = \mathrm{Id}$) and every $\gamma < -1$ (with $P = 0$), the
  $\gamma$-weighted system admits uniform $\mathrm{q}$-dichotomy ($\theta = \nu = 0$), so
  $\Sigma_{\mathrm{qD}} = [-1, 1] \neq \mathbb{R}$. Meanwhile, the other three spectra in
  Example 3.13 ($\Sigma_{\mathrm{sNqD}} = \emptyset$, $\Sigma_{\mathrm{sNqD}}^{\mathrm{UPP}} =
  (-1, 1)$, and $\Sigma_{\mathrm{NqD}} = [-1, 1]$) hold exactly as stated.
  - **Lean disproof and exact evaluation** (`Papers/arxiv_2501_04676/SlowSpectrum.lean`):
    - `Papers.arxiv_2501_04676.quadDecay_hasBoundedGrowthWith_zero`
    - `Papers.arxiv_2501_04676.quadDecay_hasMuBoundedGrowth`
    - `Papers.arxiv_2501_04676.quadDecay_muSpectrum_ne_univ`
    - `Papers.arxiv_2501_04676.quadDecay_muSpectrum` (`= Set.Icc (-1) 1`)
- **Confirmation of Remark 3.15 (`Newintroresumida.tex:828–831`)**: Although Example 3.13 has
  $\Sigma_{\mathrm{NqD}} = \Sigma_{\mathrm{qD}} = [-1, 1]$, Remark 3.15's observation that a single
  scalar system can exhibit all four dichotomy spectra strictly distinct is **true**: on
  $\mu = \exp$, the scalar multiplier $A(n) = e^{-3}$ ($n \ge 0$), $A(n) = e^{3 + 2(\lvert n + 1
  \rvert\cos(n + 1) - \lvert n\rvert\cos n - \sin(n + 1) + \sin n)}$ ($n < 0$) satisfies
  $$\emptyset = \Sigma_{\mathrm{sNED}} \subsetneq (-3, 3) = \Sigma_{\mathrm{sNED}}^{\mathrm{UPP}}
    \subsetneq \Sigma_{\mathrm{NED}} \subsetneq \mathbb{R} = \Sigma_{\mathrm{ED}}.$$
  - **Lean theorem** (`Papers/arxiv_2501_04676/SlowSpectrum.lean`):
    - `Papers.arxiv_2501_04676.fourSpectraStep_strict_chain`

---

### 3. Sign slip in near-endpoint prose in Subsection 5.3 (`Newintroresumida.tex:1431`)

- **Source statement (`Newintroresumida.tex:1431–1438`)**: In explaining why condition
  $\min\{-\alpha, \beta\} > 4\theta$ (Eq. (5.9)) of Lemma 5.9 fails near endpoints of
  $\Sigma_{\mathrm{N}\mu\mathrm{D}}(A)$ when $\theta > 0$, line 1431 writes that by Theorem 4.10
  one can choose $\gamma$ close to $\Sigma_{\mathrm{N}\mu\mathrm{D}}(A)$ such that
  $\mathfrak{st}_{\mathcal{P}_i}^\gamma + 3\theta > 0$ and
  $\mathfrak{un}_{\mathcal{P}_i}^\gamma + 3\theta < 0$, and then on line 1437 uses
  $\beta - \theta \le \mathfrak{un}_{\mathcal{P}_i}^\gamma$ to conclude $\beta - 4\theta < 0$.
- **Discrepancy**: On any spectral gap with $\mathcal{P}_i \neq \mathrm{Id}$, one has
  $\mathfrak{un}_{\mathcal{P}_i}^\gamma > 0$, so for $\theta > 0$ the literal inequality
  $\mathfrak{un}_{\mathcal{P}_i}^\gamma + 3\theta < 0$ cannot hold. Replacing $+$ by $-$ gives
  $\mathfrak{un}_{\mathcal{P}_i}^\gamma - 3\theta < 0$ (which holds as $\gamma \to a_{i + 1}^-$ by
  Theorem 4.10 since $\lim_{\gamma \to a_{i + 1}^-} \mathfrak{un}_{\mathcal{P}_i}^\gamma = 0$),
  immediately yielding $\beta - 4\theta = (\beta - \theta) - 3\theta \le
  \mathfrak{un}_{\mathcal{P}_i}^\gamma - 3\theta < 0$ on line 1437.
  - **Lean disproof and repaired theorem** (`Papers/arxiv_2501_04676/KinematicSimilarity.lean`):
    - `Papers.arxiv_2501_04676.not_weightedOptimalUnstableRatio_add_three_mul_neg`
    - `Papers.arxiv_2501_04676.near_spectrum_lemma_5_9_obstruction`

---

### 4. Note on Author-Posed Open Conjectures (Subsection 2.2)

Conjecture 2.15 (the USPP conjecture: equivalence $\mathrm{USP} \leftrightarrow \mathrm{UPP}$ on
systems admitting $\mathrm{sN}\mu\mathrm{D}$) and Conjecture 2.16 (commutation and dichotomy
(i)–(ii) for $\mathrm{sN}\mu\mathrm{D}$ projectors) are explicitly posed as open conjectures by
the authors rather than asserted as theorems. In `SlowDichotomy.lean`, we prove that both hold on
all systems admitting $\mathrm{N}\mu\mathrm{D}$
(`Papers.arxiv_2501_04676.satisfiesUSPPEquiv_and_projComm_of_nmuD`), while both universal
conjectures admit elementary counterexamples over general slow-dichotomy systems:

- **Conjecture 2.15 (USPP conjecture)**: the $1 \times 1$ scalar system `halfDecayExpStep` admits
  $\mathrm{sNED}$ with unique projector $P = 1$ (`HasUPP`), yet possesses the nontrivial bounded
  solution `halfDecayExpFund` on $\mathbb{Z}$ (`¬ HasUSP`)
  (`Papers.arxiv_2501_04676.not_usppConjecture`).
- **Conjecture 2.16 (projector commutation / dichotomy)**: the $1 \times 1$ quadratic-decay system
  `quadDecayStep` of Example 2.10 admits $\mathrm{sNqD}$ with both $P = 0$ and $Q = 1$, which
  falsifies the dichotomy (i)–(ii) of Conjecture 2.16
  (`Papers.arxiv_2501_04676.not_projCommConjecture`).

Meanwhile, Lemma 2.17 (`Papers.arxiv_2501_04676.upp_and_splitting_of_sNmuD_of_usp`) holds
unconditionally without Conjecture 2.16, and Subsection 3.2 (Lemmas 3.19–3.20 and Theorem 3.21 in
`USPPSpectrum.lean`) holds unconditionally for every system satisfying the local weighted property
`HasWeightedUSPP μ A`, which is inhabited on the cosine-oscillation family
(`Papers.arxiv_2501_04676.cosOsc_hasWeightedUSPP`).
