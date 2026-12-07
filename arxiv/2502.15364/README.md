# Universality of the zeta function in short intervals (`arXiv:2502.15364v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Universality of the zeta function in short intervals*
- **Author(s)**: Yoonbok Lee, Łukasz Pańkowski
- **Copyright**: Copyright © 2025 Yoonbok Lee, Łukasz Pańkowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15364 (`arXiv:2502.15364v1`); DOI: https://doi.org/10.1007/s11139-025-01144-0; The Ramanujan Journal
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes all auxiliary lemmas and both main theorems of `main.tex` (`arXiv:2502.15364v1`, *The Ramanujan Journal*, 2025):

- **Unconditional results**: **Theorem 1.2** (`universality_shortInterval_uncond`), **Lemma 2.3** (`exists_riemannZetaLog_shortDirichletPoly_uncond`), the Granville–Soundararajan zero-free rectangle bounds (**Lemma 2.1**), Titchmarsh's zero-density estimate (`exists_zetaZeroCount_le_titchmarsh`, `exists_zetaZeroCountUpper_le`), Karatsuba–Voronin denseness (**Lemma 2.4**), short-interval Kronecker–Weyl and curve ergodicity (**Lemmas 2.5–2.6**), and the enlarged-disc radius counterexample (`not_paper_enlargedDisc_subset_critStrip`) are proved unconditionally under standard Lean axioms.
- **Conditional RH results**: Every RH-conditional result (**Theorem 1.1**, **Lemma 2.2**, and both non-vanishing sharpness theorems) is proved under explicit `(hRH : RiemannHypothesis)` and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), via `universality_shortInterval_of_rh` / `universality_shortInterval`, `exists_riemannZetaLog_shortDirichletPoly_of_rh` / `exists_riemannZetaLog_shortDirichletPoly`, `not_universality_shortInterval_of_rh_without_nonvanishing` / `not_universality_shortInterval_without_nonvanishing`, and `not_universality_shortInterval_uncond_without_nonvanishing_of_rh` / `not_universality_shortInterval_uncond_without_nonvanishing`.
- **Formalization notes accounted for upfront**: Theorems 1.1 and 1.2 in `main.tex` omit the non-vanishing assumption $f(s) \neq 0$ on $D_r(s_0)$, which is required when taking $\log f(s)$ in the proof; both formalized theorems include `(hf_ne : ∀ s ∈ closedBall s₀ r, f s ≠ 0)`, and the necessity of this hypothesis (under `RiemannHypothesis`) together with the enlarged-disc radius adjustment `enlargedDiscRadius` in Section 3 is formalized and documented in [Formalization Notes](#formalization-notes).
- Literature background Theorem A (quoting Laurinčikas) in the introduction is cited motivation and not part of the proofs of Theorems 1.1–1.2.

## Axiom Dependencies

All public declarations in `Papers.arxiv_2502_15364` — including **Theorem 1.1** (`universality_shortInterval_of_rh`, `universality_shortInterval`), **Theorem 1.2** (`universality_shortInterval_uncond`), **Lemma 2.2** (`exists_riemannZetaLog_shortDirichletPoly_of_rh`, `exists_riemannZetaLog_shortDirichletPoly`), **Lemma 2.3** (`exists_riemannZetaLog_shortDirichletPoly_uncond`), Titchmarsh's zero-density lemmas, `not_paper_enlargedDisc_subset_critStrip`, and the non-vanishing sharpness counterexamples — depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `RiemannHypothesis` passed as an explicit hypothesis `(hRH : RiemannHypothesis)` wherever assumed.

## Module and Source Mapping

| Source Item (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1: $\mathcal{U}$, $D_r(s_0)$, $\log\zeta$ continuation, Bergman $L^2$ | [Defs.lean](Papers/arxiv_2502_15364/Defs.lean) | `critStrip`, `enlargedDiscRadius`, `riemannZetaLog`, `pi_mul_sub_sq_mul_norm_sq_le_setIntegral_closedBall`, `IsJordanMeasurable`, `IsUnifDistModOneShort`, `phaseAlignSet`, `phaseTorusSet` |
| Section 1 (Eq. (3)): Titchmarsh zero density $N(\sigma, T) \ll T^{3/2 - \sigma}(\log T)^5$ | [MollifierMeanSquare.lean](Papers/arxiv_2502_15364/MollifierMeanSquare.lean), [ZeroDensityLocal.lean](Papers/arxiv_2502_15364/ZeroDensityLocal.lean), [ZeroDensity.lean](Papers/arxiv_2502_15364/ZeroDensity.lean) | `exists_integral_norm_mollifiedPsi_strip_sq_le`, `exists_integral_norm_mollifiedPsi_half_sq_le`, `exists_integral_norm_mollifiedPsi_three_halves_sq_le`, `exists_zetaZeroCount_le_titchmarsh`, `exists_zetaZeroCountUpper_le` |
| Section 1 (Theorem 1.1), Section 3 | [PhaseApproxBridge.lean](Papers/arxiv_2502_15364/PhaseApproxBridge.lean), [MainConditional.lean](Papers/arxiv_2502_15364/MainConditional.lean) | `exists_phaseAlignSet_log_approx_subset`, `universality_shortInterval`, `universality_shortInterval_of_rh`, `not_universality_shortInterval_without_nonvanishing`, `not_universality_shortInterval_of_rh_without_nonvanishing`, `not_paper_enlargedDisc_subset_critStrip` |
| Section 1 (Theorem 1.2), Section 4 | [MainUnconditional.lean](Papers/arxiv_2502_15364/MainUnconditional.lean) | `universality_shortInterval_uncond`, `not_universality_shortInterval_uncond_without_nonvanishing`, `not_universality_shortInterval_uncond_without_nonvanishing_of_rh` |
| Section 2 (Lemma 2.1, Eq. (4), Lemma 2.2) | [ShortDirichletPoly.lean](Papers/arxiv_2502_15364/ShortDirichletPoly.lean) | `exists_norm_riemannZetaLog_le_of_zeroFree_rect`, `exists_norm_riemannZetaLog_sub_vonMangoldt_sum_le`, `exists_norm_sum_prime_eulerLog_sub_vonMangoldt_le`, `exists_riemannZetaLog_shortDirichletPoly`, `exists_riemannZetaLog_shortDirichletPoly_of_rh` |
| Section 2 (Lemma 2.3) | [UncondShortDirichletPoly.lean](Papers/arxiv_2502_15364/UncondShortDirichletPoly.lean) | `exists_zeroFree_block_shortDirichletPoly`, `exists_riemannZetaLog_shortDirichletPoly_uncond` |
| Section 2 (Lemma 2.4) | [DiscLogarithm.lean](Papers/arxiv_2502_15364/DiscLogarithm.lean), [VoroninDenseness.lean](Papers/arxiv_2502_15364/VoroninDenseness.lean) | `exists_continuousOn_log_of_differentiableOn_interior_of_ne_zero`, `exists_prime_eulerLog_approx_on_closedBall` |
| Section 2 (Eq. (6) asymptotic for $C(\delta, M, T)$, linear-flow criterion for Lemma 2.5) | [KroneckerWeyl.lean](Papers/arxiv_2502_15364/KroneckerWeyl.lean) | `isUnifDistModOneShort_linear`, `tendsto_shortInterval_phaseAlignSet` |
| Section 2 (Lemma 2.5 Kronecker–Weyl theorem, Lemma 2.6 curve ergodicity) | [CurveErgodic.lean](Papers/arxiv_2502_15364/CurveErgodic.lean) | `tendsto_shortInterval_of_isUnifDistModOneShort_of_isJordanMeasurable`, `tendsto_shortInterval_kroneckerWeyl`, `tendstoUniformlyOn_shortInterval_curve_integral` |
| Section 3 (Torus $L^2$ orthogonality & Montgomery–Vaughan tail bound) | [TorusEulerL2.lean](Papers/arxiv_2502_15364/TorusEulerL2.lean), [ShortIntervalDirichletL2.lean](Papers/arxiv_2502_15364/ShortIntervalDirichletL2.lean) | `integral_phaseTorusSet_norm_sum_eulerLog_sq_le`, `exists_integral_norm_prime_eulerLog_tail_sq_le`, `exists_setIntegral_phaseAlignSet_closedBall_prime_eulerLog_tail_sq_le` |

## Formalization Notes

This section records places where literal statements or auxiliary constructions in `main.tex` (`arXiv:2502.15364v1`, published `2025-07-19` in *The Ramanujan Journal* (2025)) require explicit hypotheses or slight adjustments to hold as stated.

### 1. Omitted Non-Vanishing Assumption on $f$ in Theorems 1.1 and 1.2

- **Source location**: `main.tex` (`arXiv:2502.15364v1`), Theorem 1.1 (lines 86–91) and Theorem 1.2 (lines 100–105).
- **Discrepancy**: Both theorems state that $f(s)$ is continuous on $D = D_r(s_0) \subset \mathcal{U}$ and analytic in the interior of $D$, without stating $f(s) \neq 0$ on $D$ (in contrast to Voronin's theorem at line 63 and Theorem A at line 75, and even though Section 3 at line 223 sets $g(s) = \log f(s)$).
- **Lean verification**: Assuming `RiemannHypothesis` (which is already a standing hypothesis of Theorem 1.1), Rouché's theorem (`TauCeti.rouche_exists_eq_zero_iff`) applied to $f(s) = s - \frac{3}{4}$ on $D = \overline{B}(3/4, 1/8) \subset \mathcal{U}$ with $\varepsilon = 1/16$ implies that any holomorphic function on $B(3/4, 1/8)$ approximating $f$ within $\varepsilon$ on $D$ must have a zero in $B(3/4, 1/8)$, whereas $\zeta(s + i\tau)$ is zero-free there under the Riemann Hypothesis. Hence the approximation set is empty for every $T \in \mathbb{R}$, refuting the literal statements without non-vanishing under standard Lean axioms (with explicit `hRH : RiemannHypothesis`):
  - `MainConditional.lean`: `not_universality_shortInterval_of_rh_without_nonvanishing` and `not_universality_shortInterval_without_nonvanishing` (standard Lean axioms, explicit `hRH`), at $B = 9 > 8$;
  - `MainUnconditional.lean`: `not_universality_shortInterval_uncond_without_nonvanishing_of_rh` and `not_universality_shortInterval_uncond_without_nonvanishing` (standard Lean axioms, explicit `hRH`), at $B = 17 > 16$.
- **Formalization repair**: `universality_shortInterval_of_rh`, `universality_shortInterval`, and `universality_shortInterval_uncond` all include the explicit hypothesis `(hf_ne : ∀ s ∈ closedBall s₀ r, f s ≠ 0)`.

### 2. Auxiliary Concentric Radius $R$ in the Section 3 Proof

- **Source location**: `main.tex` (`arXiv:2502.15364v1`), Section 3 (line 234).
- **Discrepancy**: The proof defines $D' = D_R(s_0) \subset \mathcal{U}$ with $R = \frac{1}{2}(\sigma_0 + r - \frac{1}{2}) > r$. While $R > r$ holds whenever $D_r(s_0) \subset \mathcal{U}$, the inclusion $D_R(s_0) \subset \mathcal{U}$ can fail when $\sigma_0 + r$ is close to $1$.
- **Lean verification**: `not_paper_enlargedDisc_subset_critStrip` in `MainConditional.lean` (standard Lean axioms) exhibits $s_0 = \frac{7}{8}$ and $r = \frac{1}{16}$, for which $\overline{B}(7/8, 1/16) \subset \mathcal{U}$ holds ($\frac{1}{2} < \frac{13}{16}$ and $\frac{15}{16} < 1$), yet $R = \frac{7}{32}$ gives $s_0 + R = \frac{35}{32} \in \overline{B}(s_0, R)$ with $\mathrm{Re}(s_0 + R) > 1$.
- **Formalization repair**: `Defs.lean` defines `enlargedDiscRadius s₀ r := r + min (s₀.re - r - 1 / 2) (1 - (s₀.re + r)) / 2`, which satisfies both $r < R$ (`lt_enlargedDiscRadius`) and $\overline{B}(s_0, R) \subset \mathcal{U}$ (`closedBall_enlargedDiscRadius_subset_critStrip`) for all closed discs $\overline{B}(s_0, r) \subset \mathcal{U}$ ($r \ge 0$).
