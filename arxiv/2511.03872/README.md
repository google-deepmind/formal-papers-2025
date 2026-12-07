# Complex Analytic Proofs of Two Probabilistic Theorems (`arXiv:2511.03872v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of **Greg Markowsky and Clayton McDonald**, *Complex analytic proofs of two probabilistic theorems* (`arXiv:2511.03872v1`, submitted 2025-11-05), verified entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

## Scope & Verification Summary

- **Complete paper coverage**: Every mathematical definition, lemma, theorem, corollary, sharpness example, and infinite product identity in the paper is formalized faithfully inside `namespace Papers.arxiv_2511_03872` and re-exported by `Papers/arxiv_2511_03872.lean`.
- **Axioms**: All declarations in `Papers.arxiv_2511_03872` and all supporting `PaperLib.Analysis.Complex.DomainHardy.*` modules depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Expository probabilistic motivation**: Section 4 includes background motivation comparing the classical analytic Green's function (Definition 1) with the killed Brownian motion Green's function $G_\tau(a, z)$ before proving Theorem 3 purely analytically without Brownian motion; only the analytic definitions, proofs, and theorems are formalized, matching the paper's stated objective.
- **Formalization notes**: Two minor slips in the source paper (the sign in the Koebe function's slit-plane image in the remark preceding Corollary 1, and the monotonicity direction of the circle arc measure $\mathcal{A}_{r,W}$ after Eq. (2.2)) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2511_03872/`)

| Module | Paper Section | Main Formalized Results |
|:--- |:--- |:--- |
| `PhragmenLindelof.lean` | Sections 2–3 (Eq. (2.1), Theorem 1, Corollary 1, Lemma 1, Eq. (3.3)) | Conformal domain Hardy norm `conformalHardyNorm`, `basedHardyNorm`, rotational & basepoint-finiteness invariance (`basedHardyNorm_eq_conformalHardyNorm_of_riemannMap`, `basedHardyNorm_lt_top_iff_of_mem`); Lemma 1 (`subharmonic_le_of_inDomainHardySpace`) via radial limits, Hardy–Littlewood radial maximal domination, and dominated convergence; `logPlus` (Eq. (3.3)) and Theorem 1 (`phragmenLindelof_of_inDomainHardySpace`); Corollary 1 (`phragmenLindelof_simplyConnected`) via Prawitz's $p < 1/2$ criterion; Koebe sharpness (`koebeFun_inHardySpace_iff`, `koebeFun_image_sharp`, `koebeFun_image_ne_pos_quarter_slit`). |
| `SpiralApplications.lean` | Section 2 (Eq. (2.2), Theorem 2, Corollaries 2–4) | Repaired arc-measure antitonicity and counterexamples to monotonicity (`maxAngularArcMeasure_antitone_of_isSpirallike`, `not_monotoneOn_maxAngularArcMeasure_halfPlane`, `not_monotoneOn_maxAngularArcMeasure_unitBall`); Theorem 2 / Hansen's theorem (`inDomainHardySpace_of_isSpirallike_iff`, `inDomainHardySpace_of_isSpirallike_iff_lt_div`); Corollary 2 (`phragmenLindelof_of_isSpirallike`); Corollary 3 & convex specialization (`phragmenLindelof_of_isStarlike`, `phragmenLindelof_of_convex`); Corollary 4 (`phragmenLindelof_openAngleSector`); sharpness via $f(z) = e^{z^{\pi/\alpha}}$ (`wedgeSharpnessFun_sharp`, `not_inDomainHardySpace_openAngleSector_critical`); joint non-vacuity witness (`phragmenLindelof_nonvacuous_witness`). |
| `DiskGreen.lean` | Section 4 (Definition 1, Theorem 3, Eq. (4.3)) | Classical Green's function predicate `IsGreenFunctionOn` with Riemann-sphere boundary in `OnePoint ℂ`; verification and uniqueness of `diskGreen` on `Metric.ball (0 : ℂ) 1` (`isGreenFunctionOn_diskGreen`, `eqOn_of_isGreenFunctionOn_ball`); branch-independent doubly-infinite series expansion in Theorem 3 / Eq. (4.3) (`hasSum_diskGreenTerm_of_exp_eq`, `diskGreen_eq_tsum`, `eq_diskGreenSeries_of_isGreenFunctionOn`) proved directly via monotone Harnack harmonicity, boundary vanishing, uniform boundedness near `0`, removable harmonic singularity, and Green's function uniqueness. |
| `InfiniteProducts.lean` | Section 5 (Eqs. (5.1)–(5.6)) | Mirror infinite product identity, Eq. (5.2) (`hasProd_mirror_identity`, `tprod_mirror_identity`) derived directly from `hasSum_diskGreenTerm_of_exp_eq`; hyperbolic sine ratio identity at $b = 0$, Eq. (5.3) (`tprod_sinh_ratio_identity`, `hasProd_sinh_ratio_identity`); `sinh` infinite product via $c \to r$, Eq. (5.4) (`hasProd_sinh_div_real`, `sinh_eq_mul_tprod`); `cosh` infinite product via $b = \pi, c = r$, Eq. (5.5) (`hasProd_cosh_real`, `cosh_eq_tprod`); analytic continuation to $\mathbb{C}$ via locally uniform convergence and the identity principle (`complex_sinh_eq_mul_tprod`, `complex_cosh_eq_tprod`); Euler's `sin` and `cos` infinite products, Eq. (5.6) (`sin_eq_mul_tprod`, `cos_eq_tprod`, `complex_sin_eq_mul_tprod`, `complex_cos_eq_tprod`). |

### Supporting Reusable Library Modules (`PaperLib/Analysis/Complex/DomainHardy/`)

- `PaperLib.Analysis.Complex.DomainHardy.Maximal`: unit-disc radial maximal function `Complex.diskRadialMax` and the Hardy–Littlewood radial maximal theorem (`Complex.lintegral_diskRadialMax_rpow_le`, `Complex.integrableOn_diskRadialMax_rpow`) for all $0 < p < \infty$.
- `PaperLib.Analysis.Complex.DomainHardy.SubharmonicPullback`: circle sub-mean-value inequality, holomorphic pullback of planar subharmonic functions, and subharmonicity of $\max(\log |f|, 0)$ and $|f|^p$.
- `PaperLib.Analysis.Complex.DomainHardy.DomainNorm`: rotational and Möbius invariance of disc Hardy spaces, `Complex.domainHardyNormPow`, `Complex.basedDomainHardyNormPow`, `Complex.InDomainHardySpace`, Prawitz's $p < 1/2$ criterion, exact angular-sector threshold $p < \pi/\alpha$, and the Koebe slit-plane image.
- `PaperLib.Analysis.Complex.DomainHardy.SpirallikeArc`: spiral-like and star-like planar sets, contractibility and simple connectivity, circle arc measures `Complex.maxAngularArcMeasure` and `Complex.asymptoticArcMeasure`, inward spiral transport and antitonicity, component attainment, and the rotated logarithmic-spiral harmonic sector model.
- `PaperLib.Analysis.Complex.DomainHardy.Hansen`: harmonic majorant characterization (`Complex.inDomainHardySpace_iff_exists_harmonicMajorant`) and Hansen's (1971) characterization of domain Hardy spaces for spiral-like and star-like planar domains (`Complex.inDomainHardySpace_isSpirallike_iff`, `Complex.inDomainHardySpace_isStarlike_iff`).

## Source-to-Lean Correspondence

| Paper Item | Lean Declaration(s) (`Papers.arxiv_2511_03872.*`) |
|:--- |:--- |
| Conformal Hardy norm, Eq. (2.1) | `conformalHardyNorm`, `basedHardyNorm`, `basedHardyNorm_eq_conformalHardyNorm_of_riemannMap`, `basedHardyNorm_lt_top_iff_of_mem` |
| Theorem 1 & Eq. (3.3) | `logPlus`, `phragmenLindelof_of_inDomainHardySpace` |
| Prawitz remark & Koebe sharpness (Section 2, preceding Corollary 1) | `koebeFun_inHardySpace_iff`, `koebeFun_image_sharp`, `not_inDomainHardySpace_koebeFun_image_half`, `koebeFun_image_ne_pos_quarter_slit` |
| Corollary 1 | `phragmenLindelof_simplyConnected` |
| Arc measure, Eq. (2.2) & monotonicity | `Complex.maxAngularArcMeasure`, `Complex.asymptoticArcMeasure`, `maxAngularArcMeasure_antitone_of_isSpirallike`, `tendsto_maxAngularArcMeasure_asymptoticArcMeasure_of_isSpirallike`, `not_monotoneOn_maxAngularArcMeasure_halfPlane` |
| Theorem 2 | `inDomainHardySpace_of_isSpirallike_iff`, `inDomainHardySpace_of_isSpirallike_iff_lt_div`, `inDomainHardySpace_of_isSpirallike_of_mem_iff` |
| Corollary 2 | `phragmenLindelof_of_isSpirallike`, `phragmenLindelof_of_isSpirallike_lt_div`, `phragmenLindelof_of_isSpirallike_of_mem` |
| Corollary 3 & convex remark | `phragmenLindelof_of_isStarlike`, `phragmenLindelof_of_isStarlike_lt_div`, `phragmenLindelof_of_convex` |
| Corollary 4 & sharpness | `openAngleSector_eq_polar`, `phragmenLindelof_openAngleSector`, `wedgeSharpnessFun`, `wedgeSharpnessFun_sharp` |
| Lemma 1 | `subharmonic_le_of_inDomainHardySpace` |
| Definition 1 | `IsGreenFunctionOn`, `isGreenFunctionOn_iff`, `isGreenFunctionOn_ball_iff` |
| Unit-disk Green's function & uniqueness (Section 4, preceding Theorem 3) | `diskGreen`, `isGreenFunctionOn_diskGreen`, `eqOn_of_isGreenFunctionOn_ball` |
| Theorem 3 & Eq. (4.3) | `diskGreenTerm`, `diskGreenSeries`, `hasSum_diskGreenTerm_of_exp_eq`, `diskGreen_eq_tsum`, `eq_diskGreenSeries_of_isGreenFunctionOn` |
| Mirror infinite product, Eq. (5.2) | `exp_mirror_ne_iff`, `hasProd_mirror_identity`, `tprod_mirror_identity` |
| Hyperbolic sine ratio ($b = 0$), Eq. (5.3) | `tprod_sinh_ratio_identity`, `hasProd_sinh_ratio_identity` |
| Hyperbolic sine product ($c \to r$), Eq. (5.4) | `hasProd_sinh_div_real`, `sinh_eq_mul_tprod`, `complex_sinh_eq_mul_tprod` |
| Hyperbolic cosine product ($b = \pi, c = r$), Eq. (5.5) | `hasProd_cosh_real`, `cosh_eq_tprod`, `complex_cosh_eq_tprod` |
| Sine and cosine infinite products, Eq. (5.6) | `hasProd_sin_div_real`, `sin_eq_mul_tprod`, `hasProd_cos_real`, `cos_eq_tprod`, `complex_sin_eq_mul_tprod`, `complex_cos_eq_tprod` |

## Formalization Notes

The notes below record factual discrepancies identified in Greg Markowsky and Clayton McDonald, *Complex analytic proofs of two probabilistic theorems* (`arXiv:2511.03872v1`), together with compiling counterexamples and amended statements proved under standard Lean axioms.

### 1. Sign in the Slit-Plane Image of the Koebe Function

- **Location**: Section 2, remark preceding Corollary 1.
- **Source statement**: The text states that the Koebe function $f(z) = \frac{z}{(1 - z)^2}$ maps $\mathbb{D}$ conformally onto $\mathbb{C} \setminus (-\infty, 1/4]$.
- **Note**: Evaluating at $z = 0 \in \mathbb{D}$ gives $f(0) = 0$, which lies in $(-\infty, 1/4]$ and therefore is excluded from $\mathbb{C} \setminus (-\infty, 1/4]$; more generally, every real $w > -1/4$ lies in $f(\mathbb{D})$, while $f(z) = \frac{1}{4}\bigl(\bigl(\frac{1 + z}{1 - z}\bigr)^2 - 1\bigr)$ omits $(-\infty, -1/4]$.
- **Counterexample in Lean**: `Papers.arxiv_2511_03872.koebeFun_image_ne_pos_quarter_slit` in `Papers/arxiv_2511_03872/PhragmenLindelof.lean` proves
  `Complex.koebeFun '' Metric.ball (0 : ℂ) 1 ≠ {w : ℂ | ¬ (w.im = 0 ∧ w.re ≤ (1 / 4 : ℝ))}` using `0 = Complex.koebeFun 0`.
- **Formalized statement**: The conformal image of $\mathbb{D}$ under $f(z) = \frac{z}{(1 - z)^2}$ is $\mathbb{C} \setminus (-\infty, -1/4]$, proved in `Papers.arxiv_2511_03872.koebeFun_image_sharp` (re-exporting `Complex.koebeFun_image_eq` in `PaperLib/Analysis/Complex/DomainHardy/DomainNorm.lean`). Since domain Hardy membership is translation-invariant, the sharpness conclusion (`f ∈ H^p(𝔻) ↔ p < 1/2` and `f(𝔻) ∉ H^{1/2}`) holds unchanged (`koebeFun_inHardySpace_iff`, `not_inDomainHardySpace_koebeFun_image_half`).

### 2. Monotonicity Direction of the Maximal Circle Arc Measure $\mathcal{A}_{r, W}$

- **Location**: Section 2, immediately after Eq. (2.2) and preceding Theorem 2.
- **Source statement**: The text states that spiral-likeness of $W$ implies that $\mathcal{A}_{r, W}$ is *nondecreasing* in $r$, so that $\mathcal{A}_W = \lim_{r \nearrow \infty} \mathcal{A}_{r, W}$ exists.
- **Note**: For a spiral-like domain $W$ of order $\sigma$ ($|\sigma| < \pi/2$) with center $0$, inward spiral transport maps $W \cap \{|z| = r_2\}$ into $W \cap \{|z| = r_1\}$ by an angle rotation whenever $0 < r_1 \le r_2$. Consequently $\mathcal{A}_{r, W}$ is *nonincreasing* (antitone), not nondecreasing, in $r > 0$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2511_03872.not_monotoneOn_maxAngularArcMeasure_halfPlane` in `Papers/arxiv_2511_03872/SpiralApplications.lean` exhibits the unbounded convex star-like (hence spiral-like of order $0$) proper simply connected domain $W = \{z \in \mathbb{C} : \mathrm{Re}\, z > -1\}$ containing $0$, for which $\mathcal{A}_{1, W} = 2\pi > 4\pi/3 = \mathcal{A}_{2, W}$ (with $\mathcal{A}_W = \pi$).
  - `Papers.arxiv_2511_03872.not_monotoneOn_maxAngularArcMeasure_unitBall` exhibits the bounded convex spiral-like unit disk $\mathbb{D} = \{|z| < 1\}$ (for every $|\sigma| < \pi/2$), for which $\mathcal{A}_{1/2, \mathbb{D}} = 2\pi > 0 = \mathcal{A}_{1, \mathbb{D}}$ (with $\mathcal{A}_{\mathbb{D}} = 0$).
- **Formalized statement**: For any spiral-like domain $W$ of order $\sigma$ ($|\sigma| < \pi/2$) with center $0$, $r \mapsto \mathcal{A}_{r, W}$ is nonincreasing on $(0, \infty)$ (`Papers.arxiv_2511_03872.maxAngularArcMeasure_antitone_of_isSpirallike`, from `Complex.maxAngularArcMeasure_antitone`), and therefore converges as $r \to +\infty$ to $\mathcal{A}_W = \inf_{r > 0} \mathcal{A}_{r, W}$ (`tendsto_maxAngularArcMeasure_asymptoticArcMeasure_of_isSpirallike`). Hansen's theorem (Theorem 2) and Corollaries 2–4 hold with this limit $\mathcal{A}_W$.

## Source & Attribution

- **Title**: *Complex analytic proofs of two probabilistic theorems*
- **Author(s)**: Greg Markowsky, Clayton McDonald
- **Copyright**: Copyright © 2025 Greg Markowsky, Clayton McDonald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03872 (`arXiv:2511.03872v1`, submitted 2025-11-05); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
