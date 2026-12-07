# Relativistic BGK Model for Reactive Gas Mixtures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2509.02037v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

## Formalization Notes

All proposition, lemma, remark, and theorem statements in `arXiv:2509.02037v1` (*Relativistic BGK model for reactive gas mixtures*, `relativistic_BGK_model_gas_mixtures_07_04_2024.tex`) hold as stated. During the formalization of the proof of Proposition 3.2, three intermediate display/proof-step discrepancies were identified and resolved so that the formal proof covers all mass-defect signs unconditionally. Each item below cites the exact compiled source lines in `arXiv:2509.02037v1` and is paired with a compiling Lean verification on genuine relativistic momentum distributions.

### 1. Prefactor in the $K_1$ Formula for $\widetilde{M}_i(\widetilde{\beta})$ (Section 3, Proof of Proposition 3.2, Line 439)

- **Compiled source location (`arXiv:2509.02037v1`)**: `relativistic_BGK_model_gas_mixtures_07_04_2024.tex`, lines 438–440 (inside the proof of Proposition 3.2):
  \[
    \widetilde{M}_i(\widetilde{\beta})
      = 2\pi (m_i c)^2 \bigl\{ K_2(m_i c^2 \widetilde{\beta}) - K_0(m_i c^2 \widetilde{\beta}) \bigr\}
      = \frac{2\pi (m_i c)}{c \widetilde{\beta}} K_1(m_i c^2 \widetilde{\beta}).
  \]
- **Note**: Line 438 holds verbatim (`mTildeIntegral_eq_besselK_sub`), whereas applying the modified Bessel recurrence $K_2(z) - K_0(z) = \frac{2}{z} K_1(z)$ with $z = m_i c^2 \widetilde{\beta}$ gives an additional factor of $2$ on line 439:
  \[
    \widetilde{M}_i(\widetilde{\beta})
      = \frac{4\pi m_i}{\widetilde{\beta}} K_1(m_i c^2 \widetilde{\beta})
      = 2 \cdot \frac{2\pi (m_i c)}{c \widetilde{\beta}} K_1(m_i c^2 \widetilde{\beta}).
  \]
  Because $M_i(\widetilde{\beta}) = \frac{4\pi (m_i c)^2}{c \widetilde{\beta}} K_2(m_i c^2 \widetilde{\beta})$ on line 437 carries the factor $4\pi$, the subsequent ratio identity on line 450 ($\frac{M_i}{\widetilde{M}_i} = \frac{2}{c \widetilde{\beta}} + m_i c \frac{K_0(m_i c^2 \widetilde{\beta})}{K_1(m_i c^2 \widetilde{\beta})}$) uses the true $4\pi$ prefactor and holds without change (`mRatio_eq_besselK`).
- **Lean counterexample and amended identity**:
  - `Papers.arxiv_2509_02037.errata_line439_mTildeIntegral_factor_two_false` (`Papers/arxiv_2509_02037/MainTheorems.lean`) proves that for all $c > 0$, $m > 0$, and $\widetilde{\beta} > 0$, `mTildeIntegral c m β ≠ 2 * π * (m * c) / (c * β) * K_1(m * c² * β)` and equals twice that expression.
  - `Papers.arxiv_2509_02037.mTildeIntegral_eq_besselK_one` (`Papers/arxiv_2509_02037/BesselMoments.lean`) proves the exact formula `mTildeIntegral c m β = 4 * π * m / β * Real.besselK 1 (m * c ^ 2 * β)`.

### 2. Sign of $C_\infty$ and Endpoint Behavior for Negative Mass Defect $\Delta m < 0$ (Section 3, Proof of Proposition 3.2, Lines 469–476, 504–507, and 544–556)

- **Compiled source location (`arXiv:2509.02037v1`)**: `relativistic_BGK_model_gas_mixtures_07_04_2024.tex`, lines 469–476, 504–507, and 544–556 (inside the proof of Proposition 3.2).
- **Note**:
  1. Line 469 states that for $\Delta m \neq 0$, the large-$\widetilde{\beta}$ limit $C_\infty := \lim_{\widetilde{\beta} \to \infty} \frac{Z - \Sigma}{\xi}(\widetilde{\beta})$ is a positive constant. Since $\lim_{\widetilde{\beta} \to \infty}(Z - \Sigma) = Z - c \sum_{i=1}^4 m_i \nu_i \int_{\mathbb{R}^3} f_i \frac{dp_i}{p_i^0} > 0$ (`sum_mul_nu_reducedDensity_lt_zInvariant`) and $\lim_{\widetilde{\beta} \to \infty} \xi(\widetilde{\beta}) = c \Delta m$ (`tendsto_xiFun_atTop`), the limit displayed on lines 474–475 equals
     \[
       C_\infty = \frac{Z - c \sum_{i=1}^4 m_i \nu_i \int_{\mathbb{R}^3} f_i \frac{dp_i}{p_i^0}}{c \Delta m},
     \]
     which is strictly positive when $\Delta m > 0$ and strictly **negative** when $\Delta m < 0$.
  2. In Case 2 of parts (i) and (iii) ($\mathcal{D}_\beta = (\beta_l, \infty)$, lines 504–507 and 544–556), the proof sets $\Delta m > 0$ without loss of generality and writes $\lim_{\widetilde{\beta} \to \beta_l^+} \Phi(\widetilde{\beta}) = 0$ and $L_1 = \lim_{\widetilde{\beta} \to \infty} \frac{\widetilde{M}_3 \widetilde{M}_4}{\widetilde{M}_1 \widetilde{M}_2} = \infty$. Because reactants $(1, 2)$ appear in the numerator of $\Phi$ with $+\frac{Z - \Sigma}{\nu_i \xi}$ while products $(3, 4)$ appear in the denominator with $-\frac{Z - \Sigma}{\nu_i \xi}$, swapping $(1, 2) \leftrightarrow (3, 4)$ inverts $\Phi$: an unbounded domain $\mathcal{D}_\beta = (\beta_l, \infty)$ also occurs for endothermic mixtures with $\Delta m < 0$ and $\xi(\beta^\#) < 0$, where $\frac{Z - \Sigma}{\xi}$ is strictly decreasing on $(\beta_l, \infty)$ with range $(C_\infty, \min\{\nu_3 \int f_3 / p_3^0, \nu_4 \int f_4 / p_4^0\})$, $\lim_{\widetilde{\beta} \to \beta_l^+} \Phi(\widetilde{\beta}) = +\infty$, and $L_1 = \lim_{\widetilde{\beta} \to \infty} \frac{\widetilde{M}_3 \widetilde{M}_4}{\widetilde{M}_1 \widetilde{M}_2} = 0$ so $\lim_{\widetilde{\beta} \to \infty} \Phi(\widetilde{\beta}) = 0$. The image $\Phi(\mathcal{D}_\beta)$ is still $(0, \infty)$ in both cases, so Proposition 3.2 and Theorem 3.3 remain completely valid.
- **Lean counterexample and repaired proofs**:
  - `Papers.arxiv_2509_02037.errata_line469_550_negative_massDefect_signs` (`Papers/arxiv_2509_02037/MainTheorems.lean`) constructs an explicit smooth, positive, integrable 3D mixture (`c = 1`, `m = ![1, 1, 2, 2]`, $\Delta m = -2 < 0$) satisfying all standing assumptions of Proposition 3.1/3.2 with $\xi(\beta^\#) < 0$, $\mathcal{D}_\beta = (\inf \mathcal{D}_\beta, \infty)$ unbounded above, $C_\infty < 0$, and `mTildeProdRatio 1 m → 0` (so `¬ Tendsto (mTildeProdRatio 1 m) atTop atTop`), while confirming `phiFun 1 m τ f '' D_β = Ioi 0` and unique solvability on $\mathcal{D}_\beta$.
  - `Papers.arxiv_2509_02037.tendsto_phiFun_nhdsGT_sInf_of_massDefect_neg`, `tendsto_phiFun_atTop_of_massDefect_neg`, `range_phiFun_eq_Ioi`, and `proposition_JF2` (`Papers/arxiv_2509_02037/PropositionJF2.lean`) prove both the $\Delta m > 0$ and $\Delta m < 0$ branches explicitly.

### 3. Mass-Ratio Factor and $c^2$ Exponent in the Large-$\widetilde{\beta}$ Asymptotic of $\widetilde{M}_3 \widetilde{M}_4 / (\widetilde{M}_1 \widetilde{M}_2)$ (Section 3, Proof of Proposition 3.2, Line 553)

- **Compiled source location (`arXiv:2509.02037v1`)**: `relativistic_BGK_model_gas_mixtures_07_04_2024.tex`, lines 551–555:
  \[
    L_1 = \lim_{\widetilde{\beta} \to \infty} \frac{\widetilde{M}_3 \widetilde{M}_4}{\widetilde{M}_1 \widetilde{M}_2}
        = \lim_{\widetilde{\beta} \to \infty} \left(\frac{m_1 m_2}{m_3 m_4}\right)^{1/2} e^{c \widetilde{\beta}(m_1 + m_2 - m_3 - m_4)}.
  \]
- **Note**: Since $\widetilde{M}_i(\widetilde{\beta}) = \frac{4\pi m_i}{\widetilde{\beta}} K_1(m_i c^2 \widetilde{\beta})$ and $K_1(z) \sim \sqrt{\frac{\pi}{2 z}}\, e^{-z}$ as $z \to \infty$, each $\widetilde{M}_i(\widetilde{\beta})$ scales proportionally to $m_i^{1/2} e^{-m_i c^2 \widetilde{\beta}}$ (rather than $m_i^{-1/2} e^{-m_i c \widetilde{\beta}}$). Consequently, the quotient $\frac{\widetilde{M}_3 \widetilde{M}_4}{\widetilde{M}_1 \widetilde{M}_2}$ is asymptotic to
  \[
    \left(\frac{m_3 m_4}{m_1 m_2}\right)^{1/2} e^{c^2 \widetilde{\beta}(m_1 + m_2 - m_3 - m_4)}
  \]
  rather than $\left(\frac{m_1 m_2}{m_3 m_4}\right)^{1/2} e^{c \widetilde{\beta}(m_1 + m_2 - m_3 - m_4)}$. For $\Delta m > 0$ both expressions diverge to $+\infty$, so the qualitative conclusion on line 554 holds for $\Delta m > 0$.
- **Lean counterexample and repaired asymptotic**:
  - `Papers.arxiv_2509_02037.tendsto_mTildeProdRatio_mul_exp_atTop` (`Papers/arxiv_2509_02037/BesselMoments.lean`) proves `(M̃_3 M̃_4 / (M̃_1 M̃_2)) * exp(-c² Δm β̃) → √(m_3 m_4 / (m_1 m_2))` as $\widetilde{\beta} \to \infty$.
  - `Papers.arxiv_2509_02037.errata_line553_mTildeProdRatio_inverted_mass_false` (`Papers/arxiv_2509_02037/BesselMoments.lean`) proves that whenever $m_1 m_2 \neq m_3 m_4$, the rescaled ratio does not converge to the inverted factor $\sqrt{m_1 m_2 / (m_3 m_4)}$.

## Source & Attribution

- **Title**: *Relativistic BGK model for reactive gas mixtures*
- **Author(s)**: Seung-Yeon Cho, Byung-Hoon Hwang, Myeong-Su Lee, Seok-Bae Yun
- **Copyright**: Copyright © 2025 Seung-Yeon Cho, Byung-Hoon Hwang, Myeong-Su Lee, Seok-Bae Yun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02037 (`arXiv:2509.02037v1`); DOI: https://doi.org/10.3934/krm.2026018; *Kinetic and Related Models* (AIMS)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2509.02037v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, lemmas, propositions, remarks, theorems, and analytical conservation/entropy laws of `arXiv:2509.02037v1` inside `namespace Papers.arxiv_2509_02037` under standard Lean axioms:

- **Section 2**: Minkowski 4-vectors `FourVec := ℝ × EuclideanSpace ℝ (Fin 3)` with signature `(+,-,-,-)` Lorentz pairing `lorentzInner a b = -TauCeti.lorentzForm a b`, on-shell particle 4-momenta `fourMom`, partial and mixture particle 4-flows, energy-momentum tensors, Eckart particle number densities `eckartNumberDensity` and normalized future-timelike 4-velocities `eckartFourVelocity`, and entropy 4-flows.
- **Section 3**:
  - **Jüttner attractors and Marle-type BGK operator**: `juttner`, `bgkRelaxation`, the chemical mass-action law `MassActionLaw` (Eq. (3.2)), and the pairwise particle-number and total 4-momentum conservation constraints `ConservationConstraints` (Eq. (3.3)).
  - **Proposition 3.1**: both forward (`proposition_JF1`) and converse/equivalence (`conservationConstraints_of_JF1`, `conservationConstraints_iff_JF1`) characterizations of the BGK conservation constraints in terms of the explicit mixture 4-velocity `Ũ = Z⁻¹ ∑ ν_i n_i U_i`, pairwise chemical-potential relations (Eq. (3.5)), and temperature relation `ν_1 (M̃_1 A_1 - ∫ f_1 / p_1⁰) ξ = Z - Σ` (Eq. (3.6)), together with the mass-action equivalence (Eqs. (3.13) and (3.18)).
  - **Lemma 3.1**: strict Minkowski Cauchy–Schwarz lower bound `c ∑ m_i ν_i ∫ f_i / p_i⁰ < Z` (`sum_mul_nu_reducedDensity_lt_zInvariant`), modified Bessel (`Real.besselK`) representations, strict antitonicity `(M_i / M̃_i)' < 0`, small- and large-`β` limits (Eq. (3.14)), and unique root existence `existsUnique_betaSharp` (`betaSharp`).
  - **Proposition 3.2**: interval characterization of `D_β` and constant sign of `ξ` on `D_β` (`feasibleBetaDomain_eq_interval`, `xiFun_const_sign_on_feasibleBetaDomain`), logarithmic derivative and strict monotonicity/antitonicity of `Φ` (`hasDerivAt_phiFun`, `strictMonoOn_phiFun_of_xiFun_pos`, `strictAntiOn_phiFun_of_xiFun_neg`), surjectivity `Φ(D_β) = (0, ∞)` across both bounded and unbounded domains (`Δm > 0` and `Δm < 0`, `range_phiFun_eq_Ioi`), and unique solvability `proposition_JF2`.
  - **Remark 3.2 & Theorem 3.3**: solvability on `D_μ` in the non-generic case `ξ(β#) = 0` (`remark_nonGeneric_existsUnique_on_betaSharp`, `remark_nonGeneric_exists`), unique solvability of the coupled `(μ̃_0, β̃)` system on `D` when `ξ(β#) ≠ 0` (`generic_existsUnique_coupledSystem`), and the full existence and classification theorem for the reactive Jüttner attractor (`theorem_JF3_generic`, `theorem_JF3_nonGeneric_on_betaSharp`, `theorem_JF3`).
  - **Theorem 3.4**: relativistic reactive BGK H-theorem (`theorem_htheorem2` for almost-everywhere equality `f_i =ᵐ J_i`, and `theorem_htheorem2_continuous_eq_iff` for pointwise equality on continuous positive distributions), together with concrete 3D relativistic mixture witnesses exhibiting strict entropy dissipation in both generic and non-generic regimes.
- **Section 4**: analytical time-derivative conservation of species pairs (`ode1D_pair_conservation`, Eq. (4.2)), total energy and momentum (`ode1D_energy_momentum_conservation`, Eq. (4.3)), and entropy dissipation (`ode1D_entropy_dissipation`, Eq. (4.4)) along solutions of the one-dimensional spatially homogeneous BGK equation (Eq. (4.1)). The fourth-order Runge–Kutta numerical trajectories and empirical plots in Subsections 4.1–4.2 (Figures 1–10) are numerical illustrations outside the formal theorem scope.

### Formalization Conventions

- **Species indexing**: the four reactive species `1, 2, 3, 4` in `1 + 2 ↔ 3 + 4` are indexed by `Fin 4` (`0, 1, 2, 3`), so the conserved reaction pairs `(1, 3), (1, 4), (2, 4)` are `(0, 2), (0, 3), (1, 3)` and the mass defect is `massDefect m = m 0 + m 1 - m 2 - m 3`.
- **Standard domain guards**: in Lean, real division and logarithms are totalized (`x / 0 = 0`, `Real.log 0 = 0`) and Bochner integrals return `0` on non-integrable functions. Accordingly, `feasibleBetaDomain` explicitly includes `0 < β` and `xiFun c m β ≠ 0`; future-timelike 4-velocities include `0 < U.1` alongside `TauCeti.minkowskiNormSq U = c ^ 2`; and the H-theorem (`theorem_htheorem2`) makes explicit `∀ i, ∀ᵐ p, 0 < f i p` and integrability of `C̃_i(p) log(h³ f_i(p) / g_i)`. In Proposition 3.1 through Theorem 3.3, `Integrable (f i)` already implies integrability of `f_i / p_i⁰` and `(f_i / p_i⁰) • p_i^μ` (`integrable_f_div_energy`, `integrable_fourMom_smul_f_div_energy`), so no separate second-moment `T_i^{μν}` hypothesis is needed.

## Section-to-Module Mapping

| Source section / result (`arXiv:2509.02037v1`) | Module | Key declarations |
|:--- |:--- |:--- |
| Sec. 2–3 core carriers, moments & domains | `Papers/arxiv_2509_02037/Defs.lean` | `Mom3`, `FourVec`, `lorentzInner`, `energy`, `fourMom`, `eckartNumberDensity`, `eckartFourVelocity`, `juttner`, `bgkRelaxation`, `MassActionLaw`, `ConservationConstraints`, `mIntegral`, `mTildeIntegral`, `xiFun`, `sigmaFun`, `zInvariant`, `feasibleDomain`, `feasibleBetaDomain`, `feasibleMuDomain`, `phiFun` |
| Sec. 3 Lorentz invariance of Jüttner moments | `Papers/arxiv_2509_02037/LorentzInvariance.lean` | `integrable_juttner`, `integral_exp_neg_lorentzInner_div`, `integral_fourMom_smul_exp_neg_lorentzInner_div`, `integral_juttner_div_energy`, `integral_fourMom_smul_juttner_div_energy` |
| Sec. 3 Bessel representations & asymptotics | `Papers/arxiv_2509_02037/BesselMoments.lean` | `mIntegral_eq_besselK_two`, `mTildeIntegral_eq_besselK_sub`, `mTildeIntegral_eq_besselK_one`, `mRatio_eq_besselK`, `xiFun_eq_besselK`, `deriv_mRatio_neg`, `tendsto_xiFun_nhdsGT_zero`, `tendsto_xiFun_atTop`, `tendsto_mTildeProdRatio_mul_exp_atTop` |
| Sec. 2 Eckart frame & Prop. 3.1 | `Papers/arxiv_2509_02037/PropositionJF1.lean` | `partialParticleFourFlow_mem_futureCone`, `eckartNumberDensity_pos`, `minkowskiNormSq_eckartFourVelocity`, `proposition_JF1`, `conservationConstraints_iff_JF1`, `muRelLHS_eq_of_massActionLaw`, `massActionLaw_of_muRelLHS`, `phiFun_eq_muRelLHS` |
| Lemma 3.1 & Prop. 3.2(i) (`D_β`) | `Papers/arxiv_2509_02037/RootLemmaAndDomain.lean` | `sum_mul_nu_reducedDensity_lt_zInvariant`, `existsUnique_betaSharp`, `betaSharp`, `kAuxFun_pos`, `hasDerivAt_zSubSigma_div_xiFun`, `feasibleBetaDomain_eq_interval`, `xiFun_const_sign_on_feasibleBetaDomain` |
| Prop. 3.2(ii)–(iii) & Prop. 3.2 | `Papers/arxiv_2509_02037/PropositionJF2.lean` | `hasDerivAt_phiFun`, `strictMonoOn_phiFun_of_xiFun_pos`, `strictAntiOn_phiFun_of_xiFun_neg`, `range_phiFun_eq_Ioi`, `proposition_JF2` |
| Theorem 3.4 & Sec. 4 1D ODEs | `Papers/arxiv_2509_02037/HTheorem.lean` | `integral_bgkRelaxation_mul_log_juttner_eq_zero`, `theorem_htheorem2`, `theorem_htheorem2_continuous_eq_iff`, `ode1D_pair_conservation`, `ode1D_energy_momentum_conservation`, `ode1D_entropy_dissipation` |
| Remark 3.2, Thm. 3.3 & witnesses | `Papers/arxiv_2509_02037/MainTheorems.lean` | `remark_nonGeneric_existsUnique_on_betaSharp`, `remark_nonGeneric_exists`, `generic_existsUnique_coupledSystem`, `theorem_JF3`, `intended_domain_generic_strict_dissipation_witness`, `intended_domain_nonGeneric_strict_dissipation_witness` |
| Re-export umbrella | `Papers/arxiv_2509_02037.lean` | Public re-export of all eight modules |
