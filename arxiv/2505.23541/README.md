# Formalization of Cvetković–Lie (`arXiv:2505.23541`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2505.23541`, dated `2025-06-16` in `SOURCE_LICENSE.txt`; no `arxiv_metadata.json` is staged), strictly prior to `\end{document}` (`L2311`). Every item is paired with a formalized Lean 4 counterexample on genuine probability spaces satisfying all stated standing and local assumptions of the paper, together with the repaired Lean theorem in the corresponding section module.

### Summary of Discrepancies

#### 1. Example 2.2 ($p = \infty$ limit of log-likelihood differences)

- **Source location**: `L343–350` (Example 2.2).
- **Note**: For $1 \le p < \infty$, $\lVert M \mathbb{I}_{S_n} - \log Z_{\Phi_1,\mu} + \log Z_{\Phi_n,\mu} \rVert_{L^p_\mu} \to 0$ holds because $S_n \uparrow \Theta$ and $\mu(S_n^\complement) \to 0$. For $p = \infty$, however, $\mu(S_n^\complement) > 0$ typically holds for every $n$ (or if $\mu(S_n^\complement) = 0$ for large $n$ then $\lVert \Phi_n - \Phi_1 \rVert_{L^\infty_\mu} = 0$ on the complement), and wherever $\mu(S_n^\complement) > 0$ for all $n$, the essential supremum norm equals $\max(|M - \log(Z_1/Z_n)|, |\log(Z_1/Z_n)|) \to M > 0$ rather than $0$.
- **Lean counterexample**: `Papers.arxiv_2505_23541.erratum_ex2_2_linf_limit_fails` (`Errata.lean`), taking $\mu = \mathrm{vol}|_{[0,1]}$, $\Phi_1 = 0$, $M = 1$, and $S_n = [1 - \frac{1}{n+2}, 1)^\complement$, giving $L^\infty_\mu$-norm $\to 1 \neq 0$.
- **Amended formalization**: `Noninjectivity.example_misfit_to_log_likelihood_not_locally_invertible` proves the convergence for $1 \le p < \infty$, while `Noninjectivity.lpNorm_top_sub_const_pos_and_log_gibbsDensity_eq_zero` and `Noninjectivity.not_exists_lip_bound_log_gibbsDensity` establish the failure of the $L^\infty_\mu$ lower-bound desideratum (2.1) via constant shifts.

#### 2. Omitted nonnegativity hypotheses in evidence level-set bi-Lipschitz inequalities (TV and Hellinger)

- **Source locations**: `L572–574` (TV misfit level set), `L638–640` (TV prior level set), `L756–758` (Hellinger misfit level set, where `L758` also prints $\lVert \Phi_1 \rVert_{L^\infty_\mu}$ twice in place of $\lVert \Phi_1 \rVert_{L^\infty_\mu}$ and $\lVert \Phi_2 \rVert_{L^\infty_\mu}$), and `L761–763` (Hellinger prior level set).
- **Note**: The upper bounds $Z^{-1} \lVert \Phi_1 - \Phi_2 \rVert_{L^1_\mu}$ (TV), $Z^{-1} d_{\TV}(\mu_1,\mu_2)$ (TV prior), $Z^{-1/2} \lVert \Phi_1 - \Phi_2 \rVert_{L^2_\mu}$ (Hellinger), and $Z^{-1/2} d_{\Hel}(\mu_1,\mu_2)$ (Hellinger prior) are stated assuming only $\Phi_i \in L^\infty_\mu(\Theta, \mathbb{R})$ (respectively $\Phi \in L^\infty_{\mu_i}(\Theta, \mathbb{R})$) and $Z_1 = Z_2$. Without nonnegativity ($\Phi_i \ge 0$ a.e. or $\essinf \Phi_i \ge 0$), shifting a negative misfit by a large negative constant sends $Z \to \infty$ while leaving the posteriors invariant, making $1/Z$ or $1/\sqrt{Z}$ arbitrarily small and violating the upper bounds.
- **Lean counterexamples**:
  - `Errata.erratum_tv_misfit_level_set_missing_nonneg` (`Errata.lean`)
  - `Errata.erratum_tv_prior_level_set_missing_nonneg` (`Errata.lean`)
  - `ErrataHellinger.erratum_hellinger_misfit_level_set_missing_nonneg` (`ErrataHellinger.lean`)
  - `ErrataHellinger.erratum_hellinger_prior_level_set_missing_nonneg` (`ErrataHellinger.lean`)
- **Amended formalizations**: `TotalVariation.tvDist_gibbsPosterior_level_set_biLipschitz`, `TotalVariation.tvDist_gibbsPosterior_prior_level_set_biLipschitz`, `Hellinger.hellingerDist_gibbsPosterior_level_set_biLipschitz`, and `Hellinger.hellingerDist_gibbsPosterior_prior_level_set_biLipschitz` include the explicit nonnegativity hypotheses `0 ≤ᵐ Φᵢ` / `0 ≤ᵐ Φ`.

#### 3. Proposition 3.7 converse equality characterization

- **Source location**: `L603` (Proposition 3.7).
- **Note**: The proposition states that equality holds in both the upper and lower bounds if and only if $d_{\TV}(\mu_1, \mu_2) = 0$. The forward implication ("if $d_{\TV}(\mu_1, \mu_2) = 0$, then equality holds") is valid, whereas the converse fails: for $\Phi \equiv 0$, $Z_{\Phi,\mu_1} = Z_{\Phi,\mu_2} = 1$, $(\mu_i)_\Phi = \mu_i$, and both bounds hold with equality for any distinct $\mu_1, \mu_2$ with $d_{\TV}(\mu_1, \mu_2) > 0$.
- **Lean counterexample**: `Errata.erratum_prop3_3_converse_equality_fails` (`Errata.lean`, with $\mu_1 = \mathrm{Ber}(1/4)$, $\mu_2 = \mathrm{Ber}(3/4)$, $\Phi \equiv 0$).
- **Amended formalization**: `TotalVariation.tvDist_gibbsPosterior_prior_eq_bounds_of_tvDist_eq_zero` proves equality from $d_{\TV}(\mu_1,\mu_2) = 0$, and `TotalVariation.abs_gibbsPartition_prior_sub_eq_tvDist_iff` proves the sharp characterization $|Z_{\Phi,\mu_2} - Z_{\Phi,\mu_1}| = \mathrm{tvDist}(\mu_1,\mu_2) \iff \mathrm{tvDist}(\mu_1,\mu_2) = 0$ (where $\mathrm{tvDist} = 2 d_{\TV}$ in the paper's $[0,1]$ normalization) under `(hnn₁ : 0 ≤ᵐ[μ₁] Φ)` and `(hnn₂ : 0 ≤ᵐ[μ₂] Φ)` (together with `IsProbabilityMeasure (gibbsPosterior μᵢ Φ)`).

#### 4. Proposition 3.9(ii) missing reciprocal on Radon–Nikodym norm

- **Source location**: `L625` and `L1618` (Proposition 3.9).
- **Note**: The lower bound writes $\lVert (\rd\mu_2/\rd\mu_1)^{-1} \rVert_{L^\infty_{\mu_1}}$ instead of its reciprocal $\lVert (\rd\mu_2/\rd\mu_1)^{-1} \rVert_{L^\infty_{\mu_1}}^{-1} = \essinf_{\mu_1}(\rd\mu_2/\rd\mu_1)$. Since $0 < c \le \rd\mu_2/\rd\mu_1 \le C$, omitting the reciprocal can inflate the right-hand side above $d_{\TV}((\mu_1)_\Phi, (\mu_2)_\Phi)$.
- **Lean counterexample**: `Errata.erratum_prop3_4_missing_reciprocal` (`Errata.lean`, with $\mu_1 = \mathrm{Ber}(1/2)$, $\mu_2 = \mathrm{Ber}(3/4)$, $\Phi \equiv 0$).
- **Amended formalization**: `TotalVariation.tvDist_gibbsPosterior_prior_ge_lip_of_memLp_top` states and proves the lower bound with `(lpNorm (fun θ ↦ ((μ₂.rnDeriv μ₁ θ).toReal)⁻¹) ∞ μ₁)⁻¹`.

#### 5. Section 4 Le Cam normalization mismatch

- **Source location**: `L657` and `L660`.
- **Note**: The paper normalizes $d_{\TV} \in [0, 1]$ (`L435`) and $d_{\Hel} \in [0, \sqrt{2}]$ (`L650`), but quotes `d_H^2 \le d_TV \le 2 d_H` from `\cite[Lemma B.1]{GhosalvanderVaart2017}` (which uses $d_{\TV}^{\mathrm{GvdV}} = 2 d_{\TV} \in [0, 2]$) and deduces `d_TV < 1 \implies d_H < 1` (`L660`). Under the paper's definitions, the sharp relation is $\frac{1}{2} d_{\Hel}^2(\mu_1,\mu_2) \le d_{\TV}(\mu_1,\mu_2) \le d_{\Hel}(\mu_1,\mu_2)$ (`2` and `1/2` normalization difference), and $d_{\TV} < 1$ implies $d_{\Hel} < \sqrt{2}$ rather than $d_{\Hel} < 1$.
- **Lean counterexamples**: `ErrataHellinger.erratum_le_cam_hellinger_sq_le_tv_fails` (for `L657`) and `ErrataHellinger.erratum_le_cam_lt_one_impl_fails` (for `L660`) (`ErrataHellinger.lean`).
- **Amended formalization**: `Hellinger.half_sq_hellingerDist_le_half_tvDist`, `Hellinger.half_tvDist_le_hellingerDist`, and `Hellinger.hellingerDist_lt_sqrt_two_of_half_tvDist_lt_one`.

#### 6. Proposition 4.1 sign of log-evidence ratio

- **Source location**: `L678`, `L685`, and `L688` (Proposition 4.1).
- **Note**: Both the upper bound (`L678`) and lower bound (`L685`), together with the equality equivalence (`L688`), write $\lVert \Phi_1 - \Phi_2 + \log(Z_{\Phi_2,\mu}/Z_{\Phi_1,\mu}) \rVert_{L^2_\mu}$. Because $\log(\ell_{\Phi_1,\mu}/\ell_{\Phi_2,\mu}) = -(\Phi_1 - \Phi_2) - \log(Z_{\Phi_1,\mu}/Z_{\Phi_2,\mu})$, the term inside the $L^2_\mu$ norm must be $\Phi_1 - \Phi_2 + \log(Z_{\Phi_1,\mu}/Z_{\Phi_2,\mu})$ (opposite sign on the logarithm, matching Proposition 3.1). With the printed sign, the lower bound (`L685`) fails for $\Phi_1 - \Phi_2 = c \neq 0$, and the equality characterization (`L688`) fails for both bounds.
- **Lean counterexample**: `ErrataHellinger.erratum_prop4_1_log_ratio_sign` (`ErrataHellinger.lean`, on `Unit` with $\mu = \delta_{()}$, $\Phi_1 \equiv 1$, $\Phi_2 \equiv 0$).
- **Amended formalization**: `Hellinger.hellingerDist_gibbsPosterior_le_of_nonneg`, `Hellinger.hellingerDist_gibbsPosterior_eq_upper_iff_of_nonneg`, `Hellinger.hellingerDist_gibbsPosterior_ge_of_memLp_top`, and `Hellinger.hellingerDist_gibbsPosterior_eq_lower_iff_of_memLp_top`.

#### 7. Proposition 4.2 equality characterization

- **Source location**: `L698` (Proposition 4.2).
- **Note**: The equality condition for the first triangle-inequality upper bound (`L696`) is stated as $\Phi_1 = \Phi_2$ $\mu$-a.e. In fact, equality holds whenever $Z_{\Phi_1,\mu} = Z_{\Phi_2,\mu}$, even when $\Phi_1 \neq \Phi_2$ on sets of positive measure.
- **Lean counterexample**: `ErrataHellinger.erratum_prop4_2_equality_iff_fails` (`ErrataHellinger.lean`, on `Bool` with uniform prior, $\Phi_1 = (0, 1)$, $\Phi_2 = (1, 0)$).
- **Amended formalization**: `Hellinger.hellingerDist_gibbsPosterior_eq_triangle_iff` proves equality in `L696` holds if and only if $Z_{\Phi_1,\mu} = Z_{\Phi_2,\mu}$ (whenever $Z_{\Phi_1,\mu} > 0$, $Z_{\Phi_2,\mu} > 0$).

#### 8. Proposition 4.3 converse equality characterization

- **Source location**: `L730` (for the posterior bound `L726`) and `L737` (for `L735`) (Proposition 4.3).
- **Note**: Both parts claim that equality holds in the posterior Hellinger bounds (`L726`, `L735`) if and only if $\mu_1 = \mu_2$. (Note that the auxiliary inequality `|Z_{\Phi,\mu_2}^{1/2} - Z_{\Phi,\mu_1}^{1/2}| \le d_\Hel(\mu_1,\mu_2)` at `L729` holds by itself, whereas the posterior bounds `L726` and `L735` admit non-equal priors achieving equality.) Specifically, for $\Phi \equiv 0$ and any $\mu_1 \neq \mu_2$, $Z_{\Phi,\mu_1} = Z_{\Phi,\mu_2} = 1$, $(\mu_i)_\Phi = \mu_i$, and both `L726` and `L735` hold with equality.
- **Lean counterexample**: `ErrataHellinger.erratum_prop4_3_equality_iff_fails` (`ErrataHellinger.lean`, with $\mu_1 = \mathrm{Ber}(1/4)$, $\mu_2 = \mathrm{Ber}(3/4)$, $\Phi \equiv 0$).
- **Amended formalization**: `Hellinger.hellingerDist_gibbsPosterior_prior_le`, `Hellinger.hellingerDist_gibbsPosterior_prior_ge`, and `Hellinger.abs_sqrt_gibbsPartition_prior_sub_eq_hellingerDist_iff`.

#### 9. Proposition 5.1(i) evidence log-ratio denominator

- **Source location**: `L799` vs proof `L1892` (Proposition 5.1).
- **Note**: The statement (`L799`) writes $Z_{\Phi_1,\mu_2} \wedge Z_{\Phi_2,\mu_2}$ as the denominator of the second term $\sqrt{2 d_{\KL}(\mu_1\Vert\mu_2)} / (Z_{\Phi_1,\mu_2} \wedge Z_{\Phi_2,\mu_2})$, whereas the proof (`L1892`) correctly derives $Z_{\Phi_1,\mu_1} \wedge Z_{\Phi_1,\mu_2}$ from $\lvert \log(Z_{\Phi_1,\mu_2}/Z_{\Phi_1,\mu_1}) \rvert$. When $Z_{\Phi_1,\mu_1}$ is much smaller than $Z_{\Phi_1,\mu_2} = Z_{\Phi_2,\mu_2}$, the printed denominator gives a bound strictly smaller than $\lvert \log(Z_{\Phi_2,\mu_2}/Z_{\Phi_1,\mu_1}) \rvert$.
- **Lean counterexample**: `ErrataKL.erratum_prop5_1_i_denominator` (`ErrataKL.lean`, with $\mu_1 = \mathrm{Ber}(1/1000)$, $\mu_2 = \mathrm{Ber}(1/2)$, $\Phi_1 = \Phi_2 = (0 \text{ on true}, 10 \text{ on false})$).
- **Amended formalization**: `KullbackLeibler.abs_log_gibbsPartition_div_le` uses $Z_{\Phi_1,\mu_1} \wedge Z_{\Phi_1,\mu_2}$ in the second denominator (and matches `L1892`).

#### 10. Proposition 5.1(ii) intermediate inequality and two-regime KL misfit lower bound

- **Source location**: `L806` (Proposition 5.1) and `L855`.
- **Note**: Line `L806` inserts the intermediate quantity $Z_{\Phi_1,\mu_1}^{-1} \exp(-\lVert \Phi_1 \rVert_{L^\infty_{\mu_1}}) (\int |\Phi_2-\Phi_1|\,\rd\mu_1 + |\log(Z_{\Phi_2,\mu_2}/Z_{\Phi_1,\mu_1})| + \int |\log(\rd\mu_1/\rd\mu_2)|\,\rd\mu_1)$ between the valid lower bound (`L804`) and $d_{\KL} + \sqrt{2 d_{\KL}}$ (`L808`), reversing the triangle inequality. The same replacement propagates into the two-regime misfit lower bound (`L855`), replacing $|\int (\Phi_2-\Phi_1)\,\rd\mu + \log(Z_{\Phi_2,\mu}/Z_{\Phi_1,\mu})|$ by $\lVert \Phi_2-\Phi_1 \rVert_{L^1_\mu} + |\log(Z_{\Phi_2,\mu}/Z_{\Phi_1,\mu})|$. Whenever $\Phi_2 - \Phi_1$ is a nonzero constant (e.g., $0$ vs $1$), $(\mu_1)_{\Phi_1} = (\mu_2)_{\Phi_2}$ so $d_{\KL} = 0$, while both `L806` and `L855` are strictly positive.
- **Lean counterexample**: `ErrataKL.erratum_prop5_1_ii_and_two_regime_kl_lower` (`ErrataKL.lean`, on `Unit` with $\Phi_1 \equiv 0$, $\Phi_2 \equiv 1$).
- **Amended formalization**: `KullbackLeibler.klDiv_gibbsPosterior_ge` proves the direct bound `L804 ≤ L808`, and `KullbackLeibler.klDiv_gibbsPosterior_misfit_two_regime` proves the two-regime lower bound with $\lvert \int (\Phi_2-\Phi_1)\,\rd\mu + \log(Z_{\Phi_2,\mu}/Z_{\Phi_1,\mu}) \rvert$.

#### 11. Two-regime KL misfit upper bound missing nonnegativity

- **Source location**: `L857` (from hypotheses at `L853`).
- **Note**: Line `L853` assumes only $\Phi_i \in L^\infty_\mu(\Theta, \mathbb{R})$ without $\essinf_\mu \Phi_1 = 0$ (or $0 \le \Phi_1$ a.e.), yet `L857` omits $\exp(-\inf_\mu \Phi_1)$ and uses $Z_{\Phi_1,\mu}^{-1}$ directly (inherited from Proposition 5.1(i), which requires $\essinf_{\mu_1} \Phi_1 = 0$). For negative misfits, $Z_{\Phi_1,\mu}$ can be arbitrarily large while the KL divergence remains fixed.
- **Lean counterexample**: `ErrataKL.erratum_kl_misfit_two_regime_upper_missing_nonneg` (`ErrataKL.lean`, on `Bool` with uniform prior and misfits $(-11,-10)$, $(-10,-11)$).
- **Amended formalization**: `KullbackLeibler.klDiv_gibbsPosterior_misfit_two_regime` assumes `(hnn₁ : 0 ≤ᵐ[μ] Φ₁)` (together with `MemLp Φ₁ ∞ μ` and `MemLp Φ₂ ∞ μ`).

#### 12. Two-regime KL prior upper bound missing $Z_{\Phi,\mu_1}^{-1}$ (and nonnegativity)

- **Source location**: `L864` (from `L860`).
- **Note**: Applying Proposition 5.1(i) (`L795`) together with the two-regime envelope for $x + \sqrt{2x}$ (`L841–845`) yields $Z_{\Phi,\mu_1}^{-1} \cdot 2\sqrt{2}\,(d_{\KL}(\mu_1\Vert\mu_2))^\xi$ in the second term (assuming $\essinf_{\mu_1} \Phi = 0$, also omitted at `L860`). Line `L864` omits the factor $Z_{\Phi,\mu_1}^{-1}$, which can be arbitrarily large when $Z_{\Phi,\mu_1} \ll 1$.
- **Lean counterexample**: `ErrataKL.erratum_kl_prior_two_regime_upper_missing_inv_Z` (`ErrataKL.lean`, on `Fin 3` with $\Phi = (20, 0, 0) \ge 0$ and $\essinf_{\mu_i} \Phi = 0$, giving $Z_1 = Z_2 < 11/1000$ and violating `L864`).
- **Amended formalization**: `KullbackLeibler.klDiv_gibbsPosterior_prior_two_regime` includes `(hnn₁ : 0 ≤ᵐ[μ₁] Φ)` (alongside `hkl : klDiv μ₁ μ₂ ≠ ∞`, `MemLp Φ ∞ μ₁`, `MemLp Φ ∞ μ₂`) and the factor `(gibbsPartition μ₁ Φ)⁻¹`.

#### 13. Lemma 7.2 $L^2_\mu$-subsequence extraction from weak-$L^2_\mu$ convergence

- **Source location**: `L1100–1104`, proof `L2251–2273` (Lemma 7.2).
- **Note**: In the proof (`L2261–2266`), weak convergence $\mu_{\Phi_n} \rightharpoonup \mu_\Phi$ implies $\int (\ell_{\Phi_m,\mu} - \ell_{\Phi,\mu})(\ell_{\Phi_n,\mu} - \ell_{\Phi,\mu})\,\rd\mu \to 0$ as $n \to \infty$ for each fixed $m$, which does not yield an $n_k$ with $\lVert \ell_{\Phi_{n_k},\mu} - \ell_{\Phi,\mu} \rVert_{L^2_\mu}^2 \le a_k^2$ without strong norm convergence or compactness (a weakly convergent sequence in $L^2_\mu$ need not have a norm-convergent subsequence). Indeed, for any $1 \le p < \infty$ on $\Theta = \mathbb{R}$ with $\mu = \mathrm{vol}|_{[0,1]}$, uniformly bounded continuous nonnegative misfits $\Phi_n(\theta) = \log\frac{3}{2 + \cos(2\pi(n+1)\theta)}$ and $\Phi(\theta) = \log(3/2)$ satisfy $Z_{\Phi_n,\mu} = Z_{\Phi,\mu} = 2/3$ and $W_p(\mu_{\Phi_n}, \mu_\Phi) \to 0$ by the Riemann–Lebesgue lemma, while $\lVert \ell_{\Phi_n,\mu} - \ell_{\Phi,\mu} \rVert_{L^2_\mu} = \sqrt{1/8}$ and $\lVert \Phi_n - \Phi \rVert_{L^2_\mu} \ge \frac{2}{3}\sqrt{1/8}$ for every $n$.
- **Lean counterexample**: `ErrataContinuity.erratum_lemma7_2_subsequence_convergence_fails` (`ErrataContinuity.lean`).
- **Amended formalizations**: `WassersteinContinuity.tendsto_integral_mul_gibbsDensity_sub_of_tendsto_wassersteinEDist` and `tendsto_integral_gibbsDensity_sub_mul_self_of_tendsto_wassersteinEDist` prove the valid weak-$L^2_\mu$ convergence (`L2261`), while `tendsto_lpNorm_two_gibbsDensity_sub_of_tendsto_wassersteinEDist` and `tendsto_lpNorm_two_sub_of_tendsto_wassersteinEDist` prove strong $L^2_\mu$ convergence under the additional $L^2_\mu$-norm convergence hypothesis `Tendsto (fun n ↦ ∫ θ, (gibbsDensity μ (Φ_n n) θ) ^ 2 ∂μ) atTop (𝓝 (∫ θ, (gibbsDensity μ Φ θ) ^ 2 ∂μ))`.

## Source & Attribution

- **Title**: *Upper and lower bounds for local Lipschitz stability of Bayesian posteriors*
- **Author(s)**: Nada Cvetković, Han Cheng Lie
- **Copyright**: Copyright © 2025 Nada Cvetković, Han Cheng Lie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.23541 (`arXiv:2505.23541v1`, dated `2025-06-16`; arXiv math.ST (2025); compiled TeX `main.tex`, note no `arxiv_metadata.json` is staged)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Nada Cvetković and Han Cheng Lie's paper *Upper and lower bounds for local Lipschitz stability of Bayesian posteriors* (`arXiv:2505.23541`, `main.tex`) in Lean 4 inside `namespace Papers.arxiv_2505_23541`, building on `Mathlib`, `TauCeti`, and `PaperLib`.

- **Axioms & completeness**: Every result in `Papers/arxiv-2505.23541.lean` and its 12 submodules—together with all supporting `PaperLib` theorems added for this formalization—is formally proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiom pillars, and zero open-conjecture hypotheses.
- **Coverage**: Covers all formalizable compiled mathematical definitions, lemmas, propositions, remarks, examples, and appendix proofs of `main.tex` (Section 1.2, Sections 2–7, and Appendices A–G).
- **Formalization notes & repairs**: Thirteen statement and proof discrepancies identified in the compiled preprint are documented with exact line citations, formalized Lean counterexamples on genuine probability spaces, and repaired Lean theorems in `## Formalization Notes` and the `Errata*.lean` modules.

## Shared Mathematical Libraries Used

- `PaperLib.Statistics.Bayesian.GibbsPosterior`: canonical `gibbsPartition`, `gibbsDensity`, `gibbsPosterior`, `hellingerDist`, and `hellingerSq` APIs.
- `PaperLib.InformationTheory.KullbackLeibler.AbsLogRatio`: real-valued total-variation Pinsker bounds, Giné–Nickl's $L^1(\mu)$ absolute log-likelihood ratio bound (`integral_abs_llr_le_toReal_klDiv_add_sqrt`), and two-regime quadratic-root envelope inequalities (`piecewise_add_sqrt_two_mul_le`, `eighth_mul_rpow_le_toReal_klDiv`).
- `PaperLib.MeasureTheory.OptimalTransport.RubinsteinAttainment`: metric $c$-concavity equivalences, Polish Kantorovich–Rubinstein attainment (`exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one`), subset Lipschitz seminorms (`lipOnENorm`, `lipOnNorm`), exponential sandwich bounds, and support-restricted duality (`abs_integral_sub_integral_le_lipOnNorm_support_mul_wassersteinEDist_one`).
- `PaperLib.MeasureTheory.OptimalTransport.MomentConvergence`: $p$-Wasserstein convergence from convergence against continuous test functions of $p$-growth (`tendsto_wassersteinEDist_of_forall_tendsto_integral_p_growth`).
- `TauCeti.InformationTheory.KullbackLeibler` (`Pinsker`, `ChangeOfReference`, `Finite`) and `TauCeti.MeasureTheory.OptimalTransport.Wasserstein` (`KantorovichRubinstein`, `Moment`), together with Mathlib's `TotalVariation`, `LpNorm`, Radon–Nikodym, and Bochner integration libraries.

## Module Inventory

| Module | Paper Scope | Summary of Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2505_23541` | Root export | Publicly re-exports all 12 submodules |
| `Papers.arxiv_2505_23541.Preliminaries` | Section 1.2 (`L245–296`) | Scalar `log`/`exp` Lipschitz bounds, Gibbs Radon–Nikodym/LLR identities, $L^p$ representations |
| `Papers.arxiv_2505_23541.AppendixA` | Appendix A (`L1133–1334`) | `essSup`/`essInf` monotonicity & additivity, $p$-th root bounds, evidence strict-triangle laws, subset Lipschitz bounds |
| `Papers.arxiv_2505_23541.Noninjectivity` | Section 2, Appendix B (`L297–427`, `L1336–1394`) | Noninjectivity of evidence maps, failure of $L^p$ local invertibility (`1 ≤ p < ∞`), $D(\nu)$ injectivity, $\mathbb{R}$ Lebesgue examples |
| `Papers.arxiv_2505_23541.TotalVariation` | Section 3, Appendix C (`L429–643`, `L1398–1623`) | TV misfit and prior upper/lower bounds via Lipschitz and triangle methods, equality cases, evidence level-set bi-Lipschitz bounds |
| `Papers.arxiv_2505_23541.Hellinger` | Section 4, Appendix D (`L644–766`, `L1626–1825`) | Repaired Le Cam inequalities, Hellinger misfit/prior bounds, Sprungk comparisons, level-set bi-Lipschitz bounds |
| `Papers.arxiv_2505_23541.KullbackLeibler` | Section 5, Appendix E (`L768–869`, `L1827–1913`) | Joint perturbation KL identity, upper/lower bounds, Sprungk Theorems 11–12 comparisons, two-regime bounds |
| `Papers.arxiv_2505_23541.WassersteinOne` | Section 6, Appendix F (`L870–1083`, `L1916–2201`) | Bounded-support moments, $W_1$ misfit/prior bounds via attainment & support duality, Sprungk comparisons, level-set bi-Lipschitz bounds |
| `Papers.arxiv_2505_23541.WassersteinContinuity` | Section 7, Appendix G (`L1084–1111`, `L2203–2308`) | $W_p$-continuity of misfit-to-posterior and inverse prior-to-posterior maps, weak-$L^2_\mu$ and norm-repaired strong-$L^2_\mu$ inverse misfit continuity |
| `Papers.arxiv_2505_23541.Errata` | Sections 2–3 discrepancies | Counterexamples for Example 2.2 ($p = \infty$), TV level sets, Proposition 3.7 converse, and Proposition 3.9(ii) reciprocal |
| `Papers.arxiv_2505_23541.ErrataHellinger` | Section 4 discrepancies | Counterexamples for Le Cam factors, Proposition 4.1 log-ratio sign, Propositions 4.2–4.3 equalities, and Hellinger level sets |
| `Papers.arxiv_2505_23541.ErrataKL` | Section 5 discrepancies | Counterexamples for Proposition 5.1(i) denominator, Proposition 5.1(ii) & two-regime KL lower bound, and two-regime KL upper bounds |
| `Papers.arxiv_2505_23541.ErrataContinuity` | Section 7 discrepancy | Riemann–Lebesgue counterexample to Lemma 7.2 $L^2_\mu$-subsequence extraction |

## Source Correspondence

| Paper Section / Result | Main Lean Declarations |
|:--- |:--- |
| Section 1.2 (Equations (1.4)–(1.5)) | `abs_log_sub_log_ge_and_le`, `abs_exp_sub_exp_ge_and_le`, `gibbsPosterior_ac_prior`, `llr_gibbsPosterior_gibbsPosterior` |
| Section 2 (Lemma 2.1–Example 2.6) | `exists_memLp_ne_ae_gibbsPartition_eq`, `example_misfit_to_log_likelihood_not_locally_invertible`, `exists_ne_mem_domMeasures_gibbsPartition_eq`, `gibbsPosterior_eq_gibbsPosterior_iff`, `example_prior_to_evidence_noninjective`, `example_prior_to_posterior_noninjective` |
| Section 3 (Example 3.1, Props. 3.2, 3.5, 3.7, 3.9) | `example_translated_uniform_measure`, `tvDist_gibbsPosterior_le_of_nonneg_integrable`, `tvDist_gibbsPosterior_ge_of_memLp_top`, `tvDist_gibbsPosterior_le_triangle`, `tvDist_gibbsPosterior_gt_piecewise`, `tvDist_gibbsPosterior_prior_le_of_essInf_eq_zero`, `tvDist_gibbsPosterior_prior_ge_of_memLp_top`, `tvDist_gibbsPosterior_prior_le_lip_of_essInf_eq_zero`, `tvDist_gibbsPosterior_prior_ge_lip_of_memLp_top`, `tvDist_gibbsPosterior_level_set_biLipschitz`, `tvDist_gibbsPosterior_prior_level_set_biLipschitz` |
| Section 4 (Le Cam, Props. 4.1–4.3) | `half_sq_hellingerDist_le_half_tvDist`, `half_tvDist_le_hellingerDist`, `hellingerDist_gibbsPosterior_le_of_nonneg`, `hellingerDist_gibbsPosterior_ge_of_memLp_top`, `hellingerDist_gibbsPosterior_le_triangle`, `hellingerDist_gibbsPosterior_le_min_lpNorm_one_two`, `hellingerDist_gibbsPosterior_prior_le`, `hellingerDist_gibbsPosterior_prior_ge`, `hellingerDist_gibbsPosterior_level_set_biLipschitz`, `hellingerDist_gibbsPosterior_prior_level_set_biLipschitz` |
| Section 5 (Prop. 5.1, Sprungk Thms. 11–12, two-regime bounds) | `klDiv_gibbsPosterior_ne_top_and_eq`, `klDiv_gibbsPosterior_le`, `abs_log_gibbsPartition_div_le`, `klDiv_gibbsPosterior_ge`, `klDiv_gibbsPosterior_misfit_le_sprungk`, `klDiv_gibbsPosterior_prior_le_sprungk`, `klDiv_gibbsPosterior_misfit_two_regime`, `klDiv_gibbsPosterior_prior_two_regime` |
| Section 6 (Props. 6.1, 6.4, 6.5, Sprungk Thms. 14–15) | `wassersteinEDist_one_gibbsPosterior_le`, `wassersteinEDist_one_gibbsPosterior_eq_sSup_and_exists`, `le_wassersteinEDist_one_gibbsPosterior_of_memLp_top`, `wassersteinEDist_one_gibbsPosterior_prior_le`, `sprungk_prefactor_le_of_diam_le`, `exists_lipschitzWith_one_wassersteinEDist_one_prior_eq`, `wassersteinEDist_one_gibbsPosterior_prior_two_sided_of_gibbsPartition_eq` |
| Section 7 (Lemmas 7.1–7.3) | `tendsto_gibbsPartition_and_wassersteinEDist_gibbsPosterior_of_tendsto_ae`, `tendsto_integral_mul_gibbsDensity_sub_of_tendsto_wassersteinEDist`, `tendsto_lpNorm_two_gibbsDensity_sub_of_tendsto_wassersteinEDist`, `tendsto_lpNorm_two_sub_of_tendsto_wassersteinEDist`, `tendsto_gibbsPartition_and_wassersteinEDist_prior_of_tendsto_gibbsPosterior` |
| Appendix A (`L1136–1310`) | `essSup_le_of_ac`, `le_essInf_of_ac`, `ae_abs_rpow_gibbsDensity_sub_le`, `ae_abs_rpow_gibbsDensity_sub_ge`, `abs_gibbsPartition_sub_lt_integral_iff`, `abs_gibbsPartition_sub_lt_integral_exp_neg_iff`, `lipOnNorm_exp_neg_sandwich` |
