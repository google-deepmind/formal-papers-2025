# Formalization of *On harmonic approximation of Lipschitz functions on compacts in $\mathbb{R}^d$*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following statement discrepancies appear in the compiled source `AP_RD.tex` (`arXiv:2508.02798v2`, Nikolai A. Shirokov and Andrei V. Vasin, *"On harmonic approximation of Lipschitz functions on compacts in $\mathbb{R}^d$"*) under the paper's standing assumptions. Both are accompanied by compiling counterexamples in `Papers/arxiv_2508_02798/ErrataCounterexamples.lean` and repaired in the formalization.

1. **Section 2.1, items (1)–(3) (`AP_RD.tex`, lines 189–192) — Compact support versus seminorm bound for nonzero constants**:
   - *Source statement*: For any compact $K \subset \mathbb{R}^d$, continuity modulus $\omega$, and $f \in \mathrm{Lip}_\omega(K)$, the paper states that the Whitney extension $\widetilde{f}$ satisfies simultaneously (1) $\widetilde{f} = f$ on $K$, (2) $\mathrm{supp}\,\widetilde{f} \subset R_0$ (compact support), and (3) $\|\widetilde{f}\|_\omega \le C \|f\|_\omega$ with $C > 0$ depending only on $K$.
   - *Counterexample*: Take $d = 3$, $K = \{0, e_0\}$ (a non-singleton porous compact subset of $\mathbb{R}^3$, where $e_0 = (1, 0, 0)$ so the difference-quotient set in Definition `\ref{df1}` is nonempty), $\omega(t) = t$, and the constant function $f(x) \equiv 1$ on $K$. Then $\|f\|_{\omega, K} = 0$ genuinely via difference quotients, so (3) forces $\|\widetilde{f}\|_\omega = 0$ and hence $\widetilde{f}(y) = \widetilde{f}(0) = 1$ for all $y \in \mathbb{R}^3$, contradicting compact support (2). Formalized in `Papers.arxiv_2508_02798.erratum_sec2_1_whitney_compact_support_constant`.
   - *Repair*: Subtract a basepoint value $f(x_0)$ ($x_0 \in K$) before applying compactly supported smooth approximation (`Metric.exists_contDiff_extension_sub_approx` and `Papers.arxiv_2508_02798.exists_smooth_compact_approx`), and add back the harmonic constant $f(x_0)$ in Section 2.3 (`Papers.arxiv_2508_02798.hasHarmonicApproxWith_of_small_scale_smooth_approx`).

2. **Lemma `\ref{ldif}`, equation `\eqref{efe}` (`AP_RD.tex`, lines 536–542; equation at line 540) — Zeroth multi-index $\alpha = 0$**:
   - *Source statement*: Lemma `\ref{ldif}` states the derivative bound
     $$\left|\partial^\alpha \frac{1}{|t|^{d-2}}\right| \le C_d \alpha! \, |\alpha|^{\frac{d-1}{2}} \left(\frac{2d}{|t|}\right)^{|\alpha| + d - 2}$$
     for multi-indices $\alpha$ without excluding $\alpha = 0$ (whereas Section 3.5, line 732 writes $|\alpha|^{\frac{1+d}{2}}$ when summing over $|\alpha| \ge 2$).
   - *Counterexample*: At $d = 3$, $\alpha = 0$, and $t = e_0 \in \mathbb{R}^3$, $|\alpha|^{(d-1)/2} = 0^1 = 0$, so the right-hand side vanishes whereas the left-hand side equals $|t|^{2-d} = 1 > 0$. Formalized in `Papers.arxiv_2508_02798.erratum_lemma_ldif_efe_at_zero` (specializing `PotentialTheory.not_norm_euclideanPartialDeriv_rpow_two_sub_le_at_zero`).
   - *Repair*: Restrict `\eqref{efe}` to $|\alpha| \ge 1$ or omit the $|\alpha|^{(d-1)/2}$ factor (`PotentialTheory.norm_euclideanPartialDeriv_newtonianKernel_le`, `PotentialTheory.norm_euclideanPartialDeriv_rpow_two_sub_le_of_ne_zero`).

## Source & Attribution

- **Title**: *On harmonic approximation of Lipschitz functions on compacts in $\mathbb{R}^d$*
- **Author(s)**: Nikolai A. Shirokov, Andrei V. Vasin
- **Copyright**: Copyright © 2025 Nikolai A. Shirokov, Andrei V. Vasin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02798 (`arXiv:2508.02798v2`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, remarks, lemmas, propositions, and theorems of Shirokov and Vasin (`arXiv:2508.02798v2`, `AP_RD.tex`) in Euclidean space $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) for $d \ge 3$, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor statement discrepancies in the source preprint (Section 2.1's constant-function compact-support norm bound and the $\alpha = 0$ case of `\eqref{efe}` in Lemma `\ref{ldif}`) are documented with explicit counterexamples in `## Formalization Notes` and `Papers/arxiv_2508_02798/ErrataCounterexamples.lean`, and repaired cleanly in the proofs of Theorem 2 and Proposition 1.

### Main Results

- **Theorem 2 (`Papers.arxiv_2508_02798.theorem_t2`, `theorem_t2_necessity`, `AP_RD.tex:145-156`)**: For $d \ge 3$ and a porous compact set $K \subseteq \mathbb{R}^d$ (`IsPorousCompact K`):
  1. **Uniform-constant necessity**: There exist constants $C_1, C_2 \ge 0$ depending only on $(d, K)$ (independent of $\omega$, $f$, and $\delta$) such that every continuity modulus $\omega$ (`IsContinuityModulus ω`) and every $f \in \mathrm{Lip}_\omega(K)$ satisfy `HasHarmonicApproxWith (C₁ * lipOmegaSeminormOn ω f K) (C₂ * lipOmegaSeminormOn ω f K) ω K f`.
  2. **Uncircular characterization**: For every non-trivial modulus of continuity $\omega$ (`IsPositiveContinuityModulus ω`, ensuring $\omega(t) > 0$ for $t > 0$ so Definition `\ref{df1}`'s difference quotient $|f(x) - f(y)| / \omega(|x - y|)$ is well-defined) and every continuous function $f$ on $K$,
     $$f \in \mathrm{Lip}_\omega(K) \iff \exists M_1, M_2 \ge 0,\ \text{HasHarmonicApproxWith}\ M_1\ M_2\ \omega\ K\ f,$$
     where `HasHarmonicApproxWith M₁ M₂ ω K f` states that $M_1, M_2 \ge 0$ and for every $\delta > 0$ there is a harmonic function $\mathcal{F}_\delta$ on $K_\delta$ (`Metric.thickening δ K`) with $\sup_{x \in K} |f(x) - \mathcal{F}_\delta(x)| \le M_1\,\omega(\delta)$ and $\sup_{z \in K_\delta} \|\nabla \mathcal{F}_\delta(z)\| \le M_2\,\omega(\delta)/\delta$.
- **Proposition 1 (`proposition_pr1_ball`, `proposition_pr1_cube`, `AP_RD.tex:237-243`)**: Quantitative small-scale uniform harmonic approximation of smooth compactly supported functions $f \in C^\infty_c(\mathbb{R}^d)$ on $K_\delta$ with error $O(\|f\|_\omega\,\omega(\delta))$.
- **Sufficiency / Remark 2 (`HasC1SmallScaleApproxWith.isLipOmegaOn`, `HasHarmonicApproxWith.isLipOmegaOn`, `AP_RD.tex:161-164`)**: Quantitative $C^1$-smooth approximation on small neighborhoods $K_\delta$ implies $f \in \mathrm{Lip}_\omega(K)$.
- **Ahlfors–David Regularity (`ahlforsDavidRegular_isPorousCompact`, Remark 1, `AP_RD.tex:122-130`)**: Every Ahlfors–David $\theta$-regular compact set ($0 < \theta < d$) is volume-porous.

## Module Architecture

### Paper Modules (`Papers/arxiv_2508_02798/`)

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2508_02798.lean` | Umbrella re-exporting all paper modules |
| `Papers/arxiv_2508_02798/Definitions.lean` | Porous compacts (`IsPorousCompact`), Ahlfors–David regularity corollary, continuity moduli, $\mathrm{Lip}_\omega(K)$ seminorm, `HasHarmonicApproxWith`, and `HasC1SmallScaleApproxWith` |
| `Papers/arxiv_2508_02798/Preliminaries.lean` | Anchored Whitney extension (`IsSteinWhitneyExtension`, `exists_isSteinWhitneyExtension`), mollifier regularization (`mollifyReg`, `exists_mollifyReg_iteratedFDeriv_le`), $C^\infty_c$ approximation (`exists_smooth_compact_approx`), interior gradient estimates (`exists_norm_fderiv_le_of_harmonic_approx_two_mul`), and dyadic porous covering (`porous_dyadic_covering_lemma`) |
| `Papers/arxiv_2508_02798/Reduction.lean` | Remark 2 sufficiency (`HasC1SmallScaleApproxWith.isLipOmegaOn`, `HasHarmonicApproxWith.isLipOmegaOn`), Remark 3 dyadic upgrade (`exists_harmonic_approx_all_scales_of_dyadic_seq`), and Section 2.3 reduction (`hasHarmonicApproxWith_of_small_scale_smooth_approx`) |
| `Papers/arxiv_2508_02798/MultipoleApprox.lean` | Local two-term multipole approximant $F_Q$ (`localMultipoleApprox`), harmonicity off the pole (`harmonicOnNhd_localMultipoleApprox`), near-field bound, and far-field multipole Taylor remainder bound |
| `Papers/arxiv_2508_02798/Approximation.lean` | Hole-ball pole selection (`holeBallCenter`), global multipole sum $F_\ell$ and outer Vitushkin tail $O_\ell$, dyadic shell sum $I_1 + I_2$, and Proposition 1 (`proposition_pr1_ball`, `proposition_pr1_cube`) |
| `Papers/arxiv_2508_02798/Main.lean` | Uniform-constant necessity (`theorem_t2_necessity`) and full characterization (`theorem_t2`) of Theorem 2 |
| `Papers/arxiv_2508_02798/ErrataCounterexamples.lean` | Compiling counterexamples on genuine carriers for the two formalization notes in `## Formalization Notes` |

### Reusable Foundation Modules (`PaperLib/`)

| Module | Contents |
|:--- |:--- |
| `PaperLib/Analysis/Approximation/ContinuityModulus.lean` | Continuity moduli (`Real.IsContinuityModulus`), $\mathrm{Lip}_\omega$ spaces and seminorms, Remark 2 converse, and anchored smooth compact extension |
| `PaperLib/Analysis/Approximation/WhitneySmoothExtension.lean` | Stein–Whitney smooth extension on closed and compact subsets (`Metric.exists_contDiffOn_compl_extension_of_isModulusLipschitzOn`, `Metric.exists_hasCompactSupport_contDiffOn_compl_extension_sub`) |
| `PaperLib/Analysis/PDE/NewtonianDerivatives.lean` | Euclidean multi-index partial derivatives (`PotentialTheory.euclideanPartialDeriv`), holomorphic extension of $|x|^{2-d}$, Cauchy derivative bounds, and unconditional multivariate Taylor expansion of the Newtonian kernel |
| `PaperLib/Topology/MetricSpace/PorousCovering/DyadicCube.lean` | Dyadic coordinate cubes (`Metric.axisCube`, `Metric.gridCube`), $2$-dilations, lattice ball-intersection bounds, and $\delta$-thickening coverings |
| `PaperLib/Topology/MetricSpace/PorousCovering/Covering.lean` | Volume porosity (`Metric.IsVolumePorous`), Ahlfors–David regularity porosity, Assouad-type dyadic subcube covering bound, and hole-ball selection |
| `PaperLib/Analysis/PDE/VitushkinLocalization.lean` | Smooth dyadic partitions of unity (`PotentialTheory.dyadicBump`), exterior maximum principle, Vitushkin localization operator (`PotentialTheory.vitushkinLocalization`), and Paramonov's $\omega(2^{-j})$ localization bound |
| `PaperLib/Analysis/PDE/VitushkinMultipole.lean` | Multipole coefficients (`PotentialTheory.vitushkinCoeff`), far-field Taylor expansion of `vitushkinLocalization`, and $\omega(2^{-j}) \ell^{|\alpha|+d-2}$ multipole coefficient estimates |

## Source Correspondence

| Source (`AP_RD.tex`, `arXiv:2508.02798v2`) | Lean Declaration |
|:--- |:--- |
| Definition (Porous set, lines 118–121) | `Papers.arxiv_2508_02798.IsPorousCompact`, `Metric.IsVolumePorous` |
| Remark 1 (Ahlfors–David regular sets, lines 122–130) | `Papers.arxiv_2508_02798.ahlforsDavidRegular_isPorousCompact` |
| Definition `\ref{df1}` (Modulus of continuity and $\mathrm{Lip}_\omega(K)$, lines 131–140) | `Papers.arxiv_2508_02798.IsContinuityModulus`, `IsLipOmegaOn`, `lipOmegaSeminormOn` |
| Theorem `\ref{t2}` (Main characterization, lines 145–156) | `Papers.arxiv_2508_02798.theorem_t2`, `theorem_t2_necessity`, `HasHarmonicApproxWith` |
| Remark 2 ($C^1$ sufficiency, lines 161–164) | `Papers.arxiv_2508_02798.HasC1SmallScaleApproxWith`, `HasC1SmallScaleApproxWith.isLipOmegaOn`, `HasHarmonicApproxWith.isLipOmegaOn` |
| Section 2.1 (Whitney extension, lines 183–197; repaired) | `Papers.arxiv_2508_02798.IsSteinWhitneyExtension`, `exists_isSteinWhitneyExtension`, `exists_smooth_compact_approx`, `Metric.exists_hasCompactSupport_contDiffOn_compl_extension_sub`, `Metric.exists_contDiff_extension_sub_approx` |
| Section 2.2 (Regularization $f_\varepsilon$, lines 198–234) | `Papers.arxiv_2508_02798.mollifyReg`, `contDiff_mollifyReg`, `norm_mollifyReg_sub_le`, `modulusLipSeminorm_mollifyReg_le`, `norm_iteratedFDeriv_mollifyReg_le`, `exists_mollifyReg_iteratedFDeriv_le` |
| Proposition `\ref{pr1}` (Smooth compact harmonic approximation, lines 237–243) | `Papers.arxiv_2508_02798.proposition_pr1_ball`, `proposition_pr1_cube` |
| Section 2.3 (Interior gradient estimate and reduction, lines 244–272) | `Papers.arxiv_2508_02798.exists_norm_fderiv_le_of_harmonic_approx_two_mul`, `hasHarmonicApproxWith_of_small_scale_smooth_approx` |
| Remark 3 (Dyadic sequence upgrade, lines 273–275) | `Papers.arxiv_2508_02798.exists_harmonic_approx_all_scales_of_dyadic_seq` |
| Lemma `\ref{l_cov}` (Dyadic covering of porous sets, lines 313–320) | `Papers.arxiv_2508_02798.porous_dyadic_covering_lemma`, `Metric.IsVolumePorous.exists_dyadicCoverFinset_card_le` |
| Section 3.1 (Dyadic partition of unity, lines 376–402) | `PotentialTheory.dyadicBump`, `contDiff_dyadicBump`, `sum_dyadicBump_eq_one_of_subset`, `norm_iteratedFDeriv_dyadicBump_le` |
| Section 3.2 & Lemma `\ref{lloc1}` (Vitushkin localization and Paramonov bound, lines 403–505) | `PotentialTheory.vitushkinLocalization`, `sum_vitushkinLocalization_gridCubeDilatedCoverFinset_eq`, `exists_norm_vitushkinLocalization_dyadicBump_le` |
| Section 3.3 & Lemma `\ref{ldif}` (Derivatives of $|x|^{2-d}$, multipole Taylor series, and coefficient bounds, lines 516–627; `\eqref{efe}` repaired) | `PotentialTheory.norm_euclideanPartialDeriv_newtonianKernel_le`, `PotentialTheory.vitushkinCoeff`, `hasSum_vitushkinLocalization_taylor`, `exists_norm_vitushkinCoeff_dyadicBump_le` |
| Section 3.4 (Local and global two-term multipole approximants $F_Q, F_\ell$, lines 628–653) | `Papers.arxiv_2508_02798.localMultipoleApprox`, `globalMultipoleApprox`, `harmonicOnNhd_globalMultipoleApprox` |
| Section 3.5 (Proof of Proposition `\ref{pr1}` via $I_\ell + O_\ell$ and $I_1 + I_2$, lines 654–815) | `Papers.arxiv_2508_02798.innerVitushkinSum_add_outerVitushkinSum_eq`, `exists_dyadic_harmonic_approx_bound` |
