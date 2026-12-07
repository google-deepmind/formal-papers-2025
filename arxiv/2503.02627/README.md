# Asymptotic Fluctuations of Smooth Linear Statistics of Independently Perturbed Lattices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Gabriel Mastrilli, *Asymptotic fluctuations of smooth linear
statistics of independently perturbed lattices* (`arXiv:2503.02627v1`).

All definitions, intermediate lemmas, propositions, theorems, corollaries, and proofs are
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *Asymptotic fluctuations of smooth linear statistics of independently perturbed lattices*
- **Author(s)**: Gabriel Mastrilli
- **Copyright**: Copyright © 2025 Gabriel Mastrilli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.02627 (`arXiv:2503.02627v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: 100% of compiled definitions, lemmas, propositions, corollaries, and theorems in
  `main.tex` (Sections 1–6 and Appendices A–B), together with the
  non-zero mean extension of Remark 8 and compiling
  counterexamples for the six mathematical discrepancies documented under
  [Formalization Notes](#formalization-notes).
- **Canonical carriers**: Built on Mathlib, TauCeti, and PaperLib shared carriers
  (`EuclideanSpace ℝ (Fin d)`, `SchwartzMap`, `Fourier.fourierIntegralInv`,
  `MeasureTheory.charFun`, `MeasureTheory.convolution`, `MeasureTheory.TendstoInDistribution`,
  `ProbabilityTheory.gaussianReal`, `TauCeti.Probability.stableMeasure`,
  `ProbabilityTheory.diagCumulant`, `ProbabilityTheory.IsMomentDeterminate`,
  `Asymptotics.IsSlowlyVaryingAtZero`), plus the reusable Marcinkiewicz / Soshnikov eventual
  cumulant CLT leaf `PaperLib/Probability/CentralLimitTheorem/MarcinkiewiczCumulantExt.lean`.

## Formalization Notes

The following six discrepancies were identified in `main.tex`
(`arXiv:2503.02627v1`); each has a compiling counterexample and a sharp repaired theorem in
`Papers/arxiv_2503_02627/`:

1. **Missing $4\pi^2$ factor in the $L^2$ dimension-$2$ limiting variance** (Theorem 1.1(2),
   `main.tex:105-106`, Theorem 3.2, `main.tex:377-390`, and Eq. (10), `main.tex:303`): under the
   paper's characteristic-function convention $\varphi(t) = \mathbb{E}[e^{2\pi i t \cdot \xi_0}]$
   (Section 1.4, `main.tex:159`),
   $1 - |\varphi(x/r)|^2 = 2\,\mathbb{E}[\sin^2(\pi(\xi - \xi')\cdot x / r)]$ rather than
   $2\,\mathbb{E}[\sin^2((\xi - \xi')\cdot x / (2r))]$ (`main.tex:303,384`), giving limiting variance
   coefficient $2\pi^2$ rather than $1/2$.
   - Counterexample: `Papers.arxiv_2503_02627.not_thm_tcl_var_bouded_half_coeff`
     (`Papers/arxiv_2503_02627/GaussianDimTwoL2.lean`, with $f(x) = e^{-\|x\|^2}$ and
     $\xi_x = (G_x, 0)$, $G_x \sim \mathcal{N}(0, 1)$).
   - Repaired statements: `Papers.arxiv_2503_02627.thm_tcl_var_bouded`,
     `Papers.arxiv_2503_02627.thm_cv_stat_dim_two_L2`, `Papers.arxiv_2503_02627.thm_synthese_2`.

2. **Missing factor of $2$ in the regularly varying CLT limiting variance** (Theorem 1.1(4),
   `main.tex:114-115`, and Theorem 3.4, `main.tex:541-551`): when $1 - \varphi(x) \sim L(|x|)|x|^\alpha$
   as $|x| \to 0$, $1 - |\varphi(x)|^2 = (1 - \varphi(x))\overline{\varphi(x)} + (1 - \overline{\varphi(x)})
   \sim 2 L(|x|)|x|^\alpha$, so the limiting Gaussian variance carries an extra factor of $2$.
   - Counterexample: `Papers.arxiv_2503_02627.not_thm_tcl_var_unbounded_2_factor_one`
     (`Papers/arxiv_2503_02627/GaussianRegVar.lean`, with $f(x) = e^{-\|x\|^2}$ and
     $\xi_x \sim \mathcal{N}(0, I_2)$).
   - Repaired statements: `Papers.arxiv_2503_02627.thm_tcl_var_unbounded_2_gen`,
     `Papers.arxiv_2503_02627.thm_tcl_var_unbounded_2`,
     `Papers.arxiv_2503_02627.thm_cv_stat_regVar_gen`,
     `Papers.arxiv_2503_02627.thm_cv_stat_regVar`, `Papers.arxiv_2503_02627.thm_synthese_4`.

3. **Omitted non-null assumption on $f$ in the heavy-tailed subsequence CLT** (Theorem 3.3,
   `main.tex:520-523`): unlike Theorem 1.1 (`main.tex:99`) and Lemma 3.3 (`main.tex:493`),
   Theorem 3.3 omits $\exists x_0,\, f(x_0) \neq 0$; when $f \equiv 0$, $T_r^0 \equiv 0$ cannot
   converge in distribution to $\mathcal{N}(0, 1)$.
   - Counterexample: `Papers.arxiv_2503_02627.not_thm_tcl_var_unbounded_2_ss_of_zero`
     (`Papers/arxiv_2503_02627/GaussianDimThreeHeavyTail.lean`, with $f \equiv 0$ and
     $\xi_x = (S_x, 0)$, $S_x \sim \mathrm{Cauchy}(0, 1)$).
   - Repaired statements: `Papers.arxiv_2503_02627.thm_tcl_var_unbounded_2_ss`,
     `Papers.arxiv_2503_02627.thm_cv_stat_dim_two_heavy_tail`,
     `Papers.arxiv_2503_02627.thm_synthese_3`.

4. **Missing large-$r$ threshold in the $\alpha$-stable main-term approximation lemma** (Lemma 4.1,
   `main.tex:680-687`): unlike Lemma 4.2 ($r^\gamma > 2$), Lemma 4.1 omits a lower bound on $r$;
   for $0 < r < 1$, $\{x \in \mathbb{Z} : |x| \le r^\gamma\} = \{0\}$ has cardinality $1$ rather
   than $O(r^\gamma)$, so the bound fails as $r \to 0^+$.
   - Counterexample: `Papers.arxiv_2503_02627.not_lemma_al_big_main_term_near_zero`
     (`Papers/arxiv_2503_02627/AlphaStableTailBounds.lean`).
   - Repaired statements: `Papers.arxiv_2503_02627.lemma_al_big_main_term`,
     `Papers.arxiv_2503_02627.lemma_al_big_main_term_of_integrable` (for all $r \ge 1$).

5. **Omitted non-degeneracy assumptions in the stationary $L^2$-coupling lemma** (Lemma 5.2,
   `main.tex:847-852`): unlike Theorem 1.1 (`main.tex:99`) and Lemma 3.1 (`main.tex:288`),
   Lemma 5.2 omits $\exists x_0,\, f(x_0) \neq 0$ (which ensures $\mathrm{Var}[T_r^0] > 0$ for the
   ratio $\mathbb{E}[(T_r^0 - T_r^1)^2] / \mathrm{Var}[T_r^0]$) and non-degeneracy
   $\neg \exists c,\, \xi_0 = c\text{ a.s.}$; when $\xi_x \equiv 0$, $d = 1$, and
   $f(x) = e^{-\pi \|x\|^2}$, $\mathrm{Var}[T_r^0] = 0$ while $\mathbb{E}[(T_r^0 - T_r^1)^2] > 0$.
   - Counterexample: `Papers.arxiv_2503_02627.not_lemma_diff_non_stat_stat_of_const`
     (`Papers/arxiv_2503_02627/StationarySlutsky.lean`).
   - Repaired statement: `Papers.arxiv_2503_02627.lemma_diff_non_stat_stat`.

6. **Omitted non-negativity condition $\mu \ge 0$ in the characteristic-function moment lemma**
   (Lemma A.1, `main.tex:1015-1017`): Lemma A.1 states $\mathbb{E}[|X|^\mu] < \infty$ for all
   $\mu < \alpha$ without $\mu \ge 0$, which fails for $\mu < 0$ (e.g., $\mu = -1$ for
   $X \sim \mathcal{N}(0, 1)$).
   - Counterexample: `Papers.arxiv_2503_02627.not_integrable_norm_rpow_neg_one_gaussian`
     (`Papers/arxiv_2503_02627/Appendix.lean`).
   - Repaired statements: `Papers.arxiv_2503_02627.lemma_char_and_moment`,
     `Papers.arxiv_2503_02627.lemma_char_and_moment_perturbationCharFun` ($0 \le \mu < \alpha$).

Minor formalization adjustments:
- **Unused parameter in Lemma 4.2** (`main.tex:704`): the statement lists an unused parameter
  $t \in \mathbb{R}$, which is omitted in `Papers.arxiv_2503_02627.lemma_al_sup_1remainder_term`
  (`Papers/arxiv_2503_02627/AlphaStableTailBounds.lean`).
- **Measurability in Karamata's representation** (Proposition B.1, `main.tex:1036-1045`):
  `Papers.arxiv_2503_02627.prop_slwy` (`Papers/arxiv_2503_02627/Appendix.lean`) includes the
  standard Borel measurability hypothesis `Measurable L` required by Karamata's representation
  theorem; `Papers/arxiv_2503_02627/GaussianRegVarCumulants.lean` constructs a measurable
  surrogate $L_1 \sim L$ from `HasCharFunRadialAsymptotic` so Theorems 1.1(4) and 3.4 do not
  require measurability of $L$.

## Module Map

| Module | Contents |
| --- | --- |
| `FourierCharFun.lean` | Lattice embedding $\mathbb{Z}^d \hookrightarrow \mathbb{R}^d$, uniform cube measure, $2\pi$-Fourier transform $\mathcal{F}[f]$, perturbation characteristic function $\varphi$, Schwartz dilations/powers, and iterated convolutions. |
| `Defs.lean` | Non-stationary and stationary linear statistics $T_r^0, T_r^1, T_r^i$, dimension-$1$ Euclidean/Schwartz equivalences, symmetric $\alpha$-stable law $S_\alpha$, and block-count cumulant partition identity. |
| `Appendix.lean` | Appendix A (`prop_lim_al`, `lemma_char_and_moment`, and counterexample `not_integrable_norm_rpow_neg_one_gaussian`) and Appendix B (`prop_slwy`). |
| `PoissonSummation.lean` | Section 6 Poisson summation (`thm_poisson`), Fourier convolution identity (`lemma_fourier_convol`), and multi-factor Poisson lattice formula (`lemma_poisson_k`). |
| `LatticeMomentsTail.lean` | Section 6 moment finiteness (`lemma_moment`), a.s. summability, $L^k$ integrability of $T_r^0$ and $T_r^1$, and dilated non-zero lattice tail decay (`lemma_tail`). |
| `IteratedConvExpand.lean` | Fourier-domain convolution identities, $(\varphi_r - 1)$ binomial expansion, Young bounds, and singleton/pair convolution evaluations. |
| `PartitionCombinatorics.lean` | Section 3.2.1 combinatorial partition identities (`lemma_cmb`, Equations (13)–(15)). |
| `Cumulants.lean` | Section 2 cumulant expansion (`lemma_poisson_k_0`, `lemma_tail_0`, `prop_kappa`), expectation/variance asymptotics (`cor_expec_var`), and uniform cumulant growth bounds. |
| `VarianceAsymptotics.lean` | Section 2 regularly varying variance equivalence (`prop_var`, `prop_var_of_hasCharFunRadialAsymptotic`). |
| `GaussianDimThreeHeavyTail.lean` | Section 3.1 ($d \ge 3$: `lemma_var_d3`, `thm_tcl_var_unbouded`) and Section 3.2.2 ($d = 2$ heavy-tailed: `lemma_var_wtr_tail`, `thm_tcl_var_unbounded_2_ss`, and counterexample `not_thm_tcl_var_unbounded_2_ss_of_zero`). |
| `GaussianDimTwoL2Taylor.lean` | Section 3.2.1 $L^2$ Taylor expansion of $\varphi(x/r)$ and limiting variance of $T_r^0$ in $d = 2$. |
| `GaussianDimTwoL2Cumulants.lean` | Section 3.2.1 vanishing of higher cumulants $\kappa_m(T_r^0) \to 0$ ($m \ge 3$) in $d = 2$. |
| `GaussianDimTwoL2.lean` | Section 3.2.1 bounded-variance $d = 2$ CLT (`thm_tcl_var_bouded`, counterexample `not_thm_tcl_var_bouded_half_coeff`) and converse (`prop_var_bounded`). |
| `GaussianRegVarCumulants.lean` | Section 3.2.3 slowly varying measurability and $O(L(1/r))$ cumulant bounds for $\alpha = d$. |
| `GaussianRegVar.lean` | Section 3.2.3 regularly varying CLTs (`thm_tcl_var_unbounded_2_gen`, `thm_tcl_var_unbounded_2`, and counterexample `not_thm_tcl_var_unbounded_2_factor_one`). |
| `NonGaussianAlphaOne.lean` | Section 4.1 non-Gaussian moment-determinate limit for $d = \alpha = 1$ (`thm_no_clt_alpha_1`, `thm_no_clt_alpha_1_dim_one`). |
| `AlphaStableTailBounds.lean` | Section 4.2 local Taylor approximation (`lemma_al_big_main_term`, counterexample `not_lemma_al_big_main_term_near_zero`), remainder bound (`lemma_al_sup_1remainder_term`), and parameter choice (`lemma_numero`). |
| `AlphaStableLimits.lean` | Section 4.2 Riemann sum convergence (`lemma_riemann_f_alpha`) and $\alpha$-stable limit theorem (`thm_cv_alpha_stable`, `thm_cv_alpha_stable_dim_one`). |
| `StationaryExpectation.lean` | Section 5 shifted Schwartz Fourier identities, measurability of $T_r^1$, and exact expectation $\mathbb{E}[T_r^1] = r^d \int f$ (`lemma_exp_exp_stat`). |
| `StationaryL2Bound.lean` | Section 5 $L^2$ coupling upper bound on $\mathbb{E}[(T_r^0 - T_r^1)^2]$ and $d \le 2$ vanishing. |
| `StationaryCoupling.lean` | Section 5 relative $L^2$ negligibility (`lemma_diff_non_stat_stat`) and $O(r^{d - 2 - \alpha})$ coupling bounds. |
| `StationarySlutsky.lean` | Section 5 Slutsky transfer lemmas and degenerate-perturbation counterexample (`not_lemma_diff_non_stat_stat_of_const`). |
| `StationarySynthesis.lean` | Section 5 variance ratio equivalence, Theorem 5.1 (`thm_cv_stat_*`), Remark 8 (`*_non_centered`), and unified Theorem 1.1 (`thm_synthese_1`–`thm_synthese_6`). |

## Main Result Correspondence

| Source (`arXiv:2503.02627v1`) | Lean 4 Declaration (`Papers.arxiv_2503_02627.*`) |
| --- | --- |
| Theorem 1.1(1)–(6) (`thm_synthese`) | `thm_synthese_1` – `thm_synthese_6` (`StationarySynthesis.lean`) |
| Lemma 2.1 (`lemma_poisson_k_0`), Lemma 2.2 (`lemma_tail_0`) | `lemma_poisson_k_0`, `lemma_tail_0` (`Cumulants.lean`) |
| Proposition 2.1 (`prop_kappa`), Corollary 2.1 (`cor_expec_var`) | `prop_kappa`, `cor_expec_var` (`Cumulants.lean`) |
| Proposition 2.2 (`prop_var`) | `prop_var` (`VarianceAsymptotics.lean`) |
| Lemma 3.1 (`lemma_var_d3`), Theorem 3.1 (`thm_tcl_var_unbouded`) | `lemma_var_d3`, `thm_tcl_var_unbouded` (`GaussianDimThreeHeavyTail.lean`) |
| Lemma 3.2 (`lemma_cmb`) | `lemma_cmb` (`PartitionCombinatorics.lean`) |
| Theorem 3.2 (`thm_tcl_var_bouded`), Proposition 3.1 (`prop_var_bounded`) | `thm_tcl_var_bouded`, `prop_var_bounded` (`GaussianDimTwoL2.lean`) |
| Lemma 3.3 (`lemma_var_wtr_tail`), Theorem 3.3 (`thm_tcl_var_unbounded_2_ss`) | `lemma_var_wtr_tail`, `thm_tcl_var_unbounded_2_ss` (`GaussianDimThreeHeavyTail.lean`) |
| Theorem 3.4 (`thm_tcl_var_unbounded_2`) | `thm_tcl_var_unbounded_2`, `thm_tcl_var_unbounded_2_gen` (`GaussianRegVar.lean`) |
| Theorem 4.1 (`thm_no_clt_alpha_1`) | `thm_no_clt_alpha_1`, `thm_no_clt_alpha_1_dim_one` (`NonGaussianAlphaOne.lean`) |
| Theorem 4.2 (`thm_cv_alpha_stable`), Lemma 4.4 (`lemma_riemann_f_alpha`) | `thm_cv_alpha_stable`, `lemma_riemann_f_alpha` (`AlphaStableLimits.lean`) |
| Lemmas 4.1–4.3 (`lemma_al_big_main_term`, `lemma_al_sup_1remainder_term`, `lemma_numero`) | `lemma_al_big_main_term`, `lemma_al_sup_1remainder_term`, `lemma_numero` (`AlphaStableTailBounds.lean`) |
| Theorem 5.1 (`thm_cv_stat`), Remark 8 (`rmk_non_centered_rv`) | `thm_cv_stat_*`, `thm_tcl_var_unbounded_2_non_centered`, `thm_cv_alpha_stable_non_centered` (`StationarySynthesis.lean`) |
| Lemma 5.1 (`lemma_exp_exp_stat`), Lemma 5.2 (`lemma_diff_non_stat_stat`) | `lemma_exp_exp_stat` (`StationaryExpectation.lean`), `lemma_diff_non_stat_stat` (`StationaryCoupling.lean`) |
| Lemma 6.1 (`lemma_fourier_convol`), Theorem 6.1 (`thm_poisson`), Lemma 6.2 (`lemma_poisson_k`) | `lemma_fourier_convol`, `thm_poisson`, `lemma_poisson_k` (`PoissonSummation.lean`) |
| Lemma 6.3 (`lemma_moment`), Lemma 6.4 (`lemma_tail`) | `lemma_moment`, `lemma_tail` (`LatticeMomentsTail.lean`) |
| Proposition A.1 (`prop_lim_al`), Lemma A.1 (`lemma_char_and_moment`), Proposition B.1 (`prop_slwy`) | `prop_lim_al`, `lemma_char_and_moment`, `prop_slwy` (`Appendix.lean`) |
