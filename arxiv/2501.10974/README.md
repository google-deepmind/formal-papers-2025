# Sequential Change Detection for Learning in Piecewise Stationary Bandit Environments

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yu-Han Huang and Venugopal V. Veeravalli**, *Sequential Change Detection
for Learning in Piecewise Stationary Bandit Environments*, `arXiv:2501.10974v3` (cs.IT, 2025).

## Formalization Notes

- **Section 4, Theorem 2 (`\label{thm:pre-post-unknown}`, equations `(23)`–`(24)`, `arxiv.tex` lines 280–287)**:
  Equation `(23)` (`\eqref{eq:m}`) states the pre-change window condition with a non-strict
  inequality,
  `m ≥ (8 σ² / Δ²) β(T, δ_F)`,
  whereas equation `(24)` (`\eqref{eq:d}`) defines the latency bound `d` with denominator
  `Δ² m - 8 σ² β(T, δ_F)`, which vanishes when equality `Δ² m = 8 σ² β(T, δ_F)` holds.
  - **Counterexample witness**: `Papers.arxiv_2501_10974.errata_thm_pre_post_unknown_equality_boundary`
    (`Papers/arxiv_2501_10974/UnknownPrePost.lean`) constructs a non-degenerate shifted-Rademacher
    product probability space on `Ω = ℕ → ℝ` (`Nontrivial Ω`) with `T = 2`, `m = 1`,
    `δ_F = δ_D = 1 / 2`, `σ = 1`, `μ₀ = 0`, and `μ₁ = √(8 β̃_GLR(2, 1 / 2))` jointly satisfying
    `IsPreChangeSeq`, `IsChangePointSeq` across `{1, ..., T}`, and `m ≥ (8 σ² / Δ²) β̃_GLR(T, δ_F)`
    with equality `Δ² m = 8 σ² β̃_GLR(T, δ_F)`, proving simultaneously that:
    1. the numerator `8 σ² m β̃_GLR(T, δ_F)` in equation `(24)` is strictly positive while the
       denominator `Δ² m - 8 σ² β̃_GLR(T, δ_F)` equals `0`,
    2. the quadratic separation inequality `Δ² ≥ 8 σ² (1 / m + 1 / d') β̃_GLR(T, δ_F)` in Appendix B
       (`arxiv.tex` lines 653–656) fails for every finite `d' ≥ 1`, and
    3. under totalized division (`d = 0`), the admissible change-point interval
       `{m + 1, ..., T - d} = {2}` is nonempty and `IsFeasibleQCD` fails for the unknown pre- and
       post-change GLR detector (`ℙ_2(τ̃_GLR ≥ 2) = 1 > 1 / 2 = δ_D`).
  - **Resolution**: Consistent with the proof in Appendix B (`arxiv.tex` lines 623 and 696), which
    explicitly assumes the strict inequality `m > (8 σ² / Δ²) β(T, δ_F)`, Theorem 2 is formalized in
    `Papers.arxiv_2501_10974.thm_pre_post_unknown` (as well as `glrUnknownPrePost_delay_le` and
    `gsrUnknownPrePost_delay_le`) under `8 * σ ^ 2 * β T δF < (changeGap μ₀ μ₁) ^ 2 * (m : ℝ)`. In
    Corollary 1 (`cor_m_d`), `m = ⌈(16 σ² / Δ²) β(T, δ_F) + log(1 / δ_D)⌉` satisfies this strict
    inequality unconditionally via `delayBoundUnknownPrePost_le_windowBound`.

## Source & Attribution

- **Title**: *Sequential Change Detection for Learning in Piecewise Stationary Bandit Environments*
- **Author(s)**: Yu-Han Huang, Venugopal V. Veeravalli
- **Copyright**: Copyright © 2025 Yu-Han Huang, Venugopal V. Veeravalli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10974 (`arXiv:2501.10974v3`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, and proofs in `arXiv:2501.10974v3` (Sections 2–4
and Appendices A–B) are formalized inside `namespace Papers.arxiv_2501_10974` and verified under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
megatheorems and zero open-conjecture or preprint hypotheses. Section 5 (*Experimental Results*)
consists solely of Monte Carlo simulation descriptions and empirical latency plots
(`GLR_test_T.png`, `GLR_test_delta.png`) and contains no mathematical claims to formalize.

## Module Map

- `Papers/arxiv_2501_10974.lean` — Top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2501_10974/Defs.lean` — Sub-Gaussian pre-change (`IsPreChangeSeq`) and change-point
  (`IsChangePointSeq`) observation models, Gaussian KL divergence (`gaussianKL`), finite-horizon
  quickest change detection (`thresholdStoppingTime`, `qcdLatency`, `IsFeasibleQCD`), logarithmic
  latency growth (`HasLogarithmicLatency`, `HasLogarithmicLatencyOfLe`), TVT-CuSum and
  Shiryaev–Roberts statistics (`cusumStat`, `tvtCusumThreshold`, `srStat` via
  `ProbabilityTheory.shiryaevRobertsProcess`), and unknown post-change and unknown pre-/post-change
  GLR and GSR detectors, thresholds, and latency expressions.
- `Papers/arxiv_2501_10974/LikelihoodAlgebra.lean` — Closed-form CuSum and Shiryaev–Roberts
  identities (`cusumStat_eq_sup'`, `srStat_eq_sum_prod`), exact Gaussian likelihood supremum
  (`sSup_prod_gaussianPDFReal_eq`), Lemma 1 (`log_blockGaussianLRUnknownPost_eq`,
  `glrUnknownPostStat_eq`), Lemma 4 (`log_blockGaussianLRUnknownPrePost_eq`,
  `glrUnknownPrePostStat_eq`), quadratic split and two-sample identities, deterministic GLR/GSR
  stopping-time ordering, and `IsStoppingTime` measurability along `Filtration.natural`.
- `Papers/arxiv_2501_10974/MixtureMartingale.lean` — Geometric-grid tilts (`kkGridEta`), Basel
  weights (`kkGridWeight`), infinite-series MGF-normalized mixture martingale
  (`kkMixtureMartingale`, `martingale_kkMixtureMartingale`) and supermartingale
  (`kkMixtureSupermartingale`, `supermartingale_kkMixtureSupermartingale`) along
  `ProbabilityTheory.prefixFiltration`, Lemma 3 (`kaufmann_koolen_lemma13`, Kaufmann and Koolen
  2021, Lemma 13), and Lemma 2 (`mix_martin_bound`, `mix_martin_bound_gt`,
  `mix_martin_bound_shift`).
- `Papers/arxiv_2501_10974/Concentration.lean` — Convergent series bound
  `tsum_nat_add_one_rpow_neg_three_halves_le_three`, single-block sub-Gaussian Hoeffding bound
  (`subgaussian_empMean_abs_ge_le`), and standalone and change-point forms of Lemma 5
  (`besson_two_sample_subgaussian_diff_le`, `besson_two_sample_subgaussian_diff_gt_le`,
  `subgaussian_two_sample_diff_le`, `subgaussian_two_sample_diff_gt_le`, Besson et al. 2022,
  Lemma 10).
- `Papers/arxiv_2501_10974/UnknownPost.lean` — False-alarm and delay bounds, Theorem 1
  (`thm_unknown_post`), `qcdLatency` bounds (`qcdLatency_glrUnknownPost_le`,
  `qcdLatency_gsrUnknownPost_le`), and Property 1 logarithmic latency
  (`glrUnknownPost_hasLogarithmicLatency`, `gsrUnknownPost_hasLogarithmicLatency`).
- `Papers/arxiv_2501_10974/UnknownPrePost.lean` — False-alarm and delay bounds, Theorem 2
  (`thm_pre_post_unknown`), `qcdLatency` bounds (`qcdLatency_glrUnknownPrePost_le`,
  `qcdLatency_gsrUnknownPrePost_le`), Corollary 1 (`cor_m_d`,
  `unknownPrePost_hasLogarithmicLatency`), genuine-carrier equality-boundary counterexample
  (`errata_thm_pre_post_unknown_equality_boundary`), and joint Rademacher/Bernoulli witnesses on
  `ℕ → Bool` (`exists_nontrivial_qcd_witness`, `exists_nontrivial_qcd_horizon_witness`).

## Paper-to-Lean Correspondence

| Source item (`arXiv:2501.10974v3`) | Lean declaration (`Papers.arxiv_2501_10974`) |
| --- | --- |
| Sec. 2 `(1)`–`(3)`, Property 1 | `IsPreChangeSeq`, `IsChangePointSeq`, `qcdLatency`, `IsFeasibleQCD`, `HasLogarithmicLatency`, `HasLogarithmicLatencyOfLe` |
| Sec. 3 `(4)`–`(9)` (CuSum & SR) | `cusumStat`, `cusumStat_eq_sup'`, `tvtCusumThreshold`, `tvtCusumStoppingTime`, `srStat`, `srStat_eq_shiryaevRobertsProcess`, `srStat_eq_sum_prod` |
| Sec. 3 `(10)`–`(15)` (GLR & GSR, unknown post) | `glrUnknownPostStat`, `betaGLRUnknownPost`, `glrUnknownPostStoppingTime`, `gsrUnknownPostStat`, `betaGSRUnknownPost`, `gsrUnknownPostStoppingTime` |
| **Theorem 1** (`thm:unknown-post`, `(16)`) & Property 1 | `thm_unknown_post`, `qcdLatency_glrUnknownPost_le`, `qcdLatency_gsrUnknownPost_le`, `glrUnknownPost_hasLogarithmicLatency`, `gsrUnknownPost_hasLogarithmicLatency` |
| Sec. 4 `(17)`–`(22)` (GLR & GSR, unknown pre & post) | `glrUnknownPrePostStat`, `betaGLRUnknownPrePost`, `glrUnknownPrePostStoppingTime`, `gsrUnknownPrePostStat`, `betaGSRUnknownPrePost`, `gsrUnknownPrePostStoppingTime` |
| **Theorem 2** (`thm:pre-post-unknown`, `(23)`–`(24)`) | `thm_pre_post_unknown`, `qcdLatency_glrUnknownPrePost_le`, `qcdLatency_gsrUnknownPrePost_le`, `errata_thm_pre_post_unknown_equality_boundary` |
| **Corollary 1** (`cor:m.d`, `(25)`) & Property 1 | `delayBoundUnknownPrePost_le_windowBound`, `cor_m_d`, `unknownPrePost_hasLogarithmicLatency` |
| App. A **Lemma 1** (`lem:GLR-kl-unknown-post`) | `log_blockGaussianLRUnknownPost_eq`, `glrUnknownPostStat_eq`, `gsrUnknownPostStat_eq` |
| App. A **Lemma 2** (`lem:mix_martin`) | `mix_martin_bound`, `mix_martin_bound_gt`, `mix_martin_bound_shift` |
| App. A **Lemma 3** (Kaufmann–Koolen 2021, Lemma 13) | `kkMixtureMartingale`, `martingale_kkMixtureMartingale`, `kkMixtureSupermartingale`, `kaufmann_koolen_lemma13` |
| App. B **Lemma 4** (`lem:GLR-kl-unknown-pre-post`) | `log_blockGaussianLRUnknownPrePost_eq`, `glrUnknownPrePostStat_eq`, `gsrUnknownPrePostStat_eq` |
| App. B **Lemma 5** (`lem:sub_Gaussian_diff`, Besson et al. 2022, Lemma 10) | `besson_two_sample_subgaussian_diff_le`, `besson_two_sample_subgaussian_diff_gt_le`, `subgaussian_two_sample_diff_le`, `subgaussian_two_sample_diff_gt_le` |
