# On the Commutativity of the Berezin Transform (`arXiv:2510.07887v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 of *On the Commutativity of the Berezin Transform* by Alexander Borichev, Gérard Fantolini, and El-Hassan Youssfi.

## Formalization Notes

Formalization notes for Alexander Borichev, Gérard Fantolini, and El-Hassan Youssfi, *On the Commutativity of the Berezin Transform* (`arXiv:2510.07887v1`, 2025; published in *Archiv der Mathematik*, 2026, DOI: `10.1007/s00013-026-02222-5`; compiled source `BFY6.tex`).

None. Every compiled definition, intermediate calculation, lemma, and main theorem (Theorem A) in `BFY6.tex` holds and was verified under its stated hypotheses.

## Source & Attribution

- **Title**: *On the Commutativity of the Berezin Transform*
- **Author(s)**: Alexander Borichev, Gérard Fantolini, El-Hassan Youssfi
- **Copyright**: Copyright © 2025–2026 Alexander Borichev, Gérard Fantolini, El-Hassan Youssfi (2025 arXiv preprint `2510.07887v1`; 2026 published version in *Archiv der Mathematik*; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07887 (`arXiv:2510.07887v1`, 2025); published in *Archiv der Mathematik* (2026), DOI: https://doi.org/10.1007/s00013-026-02222-5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate calculations, lemmas, and the main theorem (referred to as Theorem A in the proof) from the compiled source `BFY6.tex` are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axiomatized theorems, and zero open-conjecture assumptions.

All paper-specific declarations live inside `namespace Papers.arxiv_2510_07887`, built on shared reproducing-kernel Hilbert space, Bargmann–Fock, Mittag-Leffler, binomial series, and polar-coordinate libraries.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2510_07887.lean`](Papers/arxiv_2510_07887/) | Umbrella module re-exporting the full formalization |
| [`WeightedFock.lean`](Papers/arxiv_2510_07887/WeightedFock.lean) | Planar radial Gamma integrals (`0 < p`), normalized measure $\mu_{\alpha,m}$, Stieltjes moments $s_n(\alpha,m)$, entire series $S_{\alpha,m}$, Hilbert space $F_{\alpha,m}^2(\mathbb{C})$ (`CompleteSpace`, `RKHS`), projection $P_+$, monomial basis, reproducing kernel $K_{\alpha,m}$ |
| [`BerezinTransform.lean`](Papers/arxiv_2510_07887/BerezinTransform.lean) | Toeplitz operators $T_f$, operator/function Berezin transforms $B_{\alpha,m}$ on $L^\infty(\mathbb{C})$, radial exponential test functions $f_\delta$, moment series (2.1)–(2.5), and classical $m = 2$ Gaussian convolution semigroup |
| [`NonEvenExponent.lean`](Papers/arxiv_2510_07887/NonEvenExponent.lean) | Asymptotic moment matching for $0 \le n < m/2$ (Lemma 2.1, Equation (2.6)) and non-commutativity when $m \notin 2\mathbb{Z}_+$ and $\alpha \ne \beta$ (Lemma 2.2, Equation (2.9)) |
| [`EvenMoments.lean`](Papers/arxiv_2510_07887/EvenMoments.lean) | Binomial coefficient extraction (2.10)–(2.15), parametric differentiation (2.16)–(2.18), Schwarz mixed-partial symmetry (2.19), Laplace asymptotics, and Lemma 2.3 ($m = 2$) |
| [`MainTheorem.lean`](Papers/arxiv_2510_07887/MainTheorem.lean) | Equivalence of (1)–(4) in the Main Theorem / Theorem A (`berezinTransform_comm_tfae`), derived characterizations, and non-vacuity checks at $m = 2, 3, 4$ |

## Result Correspondence

| Source Reference (`BFY6.tex`) | Lean Declaration (`Papers.arxiv_2510_07887.`) |
|:--- |:--- |
| Section 1 ($d\mu_{\alpha,m}$, $F_{\alpha,m}^2$, $P_+$, $T_f$, $B_{\alpha,m}$) | `weightedFockMeasure`, `WeightedFockSpace`, `weightedFockProjection`, `weightedFockToeplitz`, `berezinTransformOp`, `berezinTransformFun`, `berezinTransform` |
| Section 1, Main Theorem (unnumbered; Theorem A) | `berezinTransform_comm_tfae`, `berezinTransform_comm_iff_eq_two` |
| Section 2 ($\|z^n\|_{\alpha,m}^2$, $s_n(\alpha,m)$, $S_{\alpha,m}$, $K_{\alpha,m}$) | `norm_pow_sq_weightedFockMeasure`, `stieltjesMoment`, `stieltjesSeries`, `weightedFockKernel_apply`, `hasSum_norm_stieltjesSeries_sq` |
| Section 2, Equations (2.1)–(2.5) and (2.7)–(2.8) | `berezinTransformFun_zero`, `berezinTransformFun_radialExpTest`, `berezinTransformFun_comp_radialExpLp_zero_eq_tsum_integral`, `exists_berezinMomentIntegral_le`, `berezinTransformFun_comp_radialExpLp_zero`, `tsum_berezinMomentIntegral_eq_of_comm_zero`, `tsum_berezinMomentIntegral_pow_succ_eq` |
| Section 2, Lemma 2.1, Equation (2.6) | `berezinMomentIntegral_eq_of_comm_zero` |
| Section 2, Lemma 2.2, Equation (2.9) | `not_comm_zero_of_not_even` |
| Section 2, Lemma 2.3, Equations (2.10)–(2.19) | `even_eq_two_of_comm_zero` (with `berezinMomentIntegral_zero_eq` through `berezinMomentIntegral_one_rel`, `hasDerivAt_berezinMomentIntegral_snd`, `berezinMomentIntegral_mixedPartial_eq`) |
| Sections 1–2, classical $m = 2$ commutativity | `berezinTransform_two_comp`, `berezinTransform_two_comm` |
