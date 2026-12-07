# Non-Archimedean Kelvin Transformation (`arXiv:2511.02858`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Non-Archimedean Kelvin Transformation*
- **Author(s)**: Alexandra V. Antoniouk, Anatoly N. Kochubei
- **Copyright**: Copyright © 2025 Alexandra V. Antoniouk, Anatoly N. Kochubei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02858 (`arXiv:2511.02858v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, constructions, equations, theorems, and corollaries of
Alexandra V. Antoniouk and Anatoly N. Kochubei, *Non-Archimedean Kelvin Transformation*
(`arXiv:2511.02858`, `kelvin_transform-9.tex`), together with formal counterexamples and sharp
repairs for five statement discrepancies documented under `## Formalization Notes` below. All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Modules

- [`Papers/arxiv_2511_02858.lean`](Papers/arxiv_2511_02858/): top-level umbrella module exporting
  both paper modules under `namespace Papers.arxiv_2511_02858`.
- [`Papers/arxiv_2511_02858/VladimirovAndSobolev.lean`](Papers/arxiv_2511_02858/VladimirovAndSobolev.lean): Sections 1–3
  (Vladimirov–Taibleson operator $D^{\alpha,n}$ on $K^n$, Eq. `(1-3)` constant counterexample and
  Fourier-multiplier repair, unramified extensions $L/K$ and canonical integral bases, rank-zero
  characters, Fourier transform and inversion on $\mathcal{D}(K^n)$, Sobolev Hilbert spaces
  $\mathcal{H}_\ell(K^n)$, Fréchet space $\mathcal{H}_\infty(K^n) \hookrightarrow C_0(K^n)$, and
  continuity/injectivity/non-surjectivity/non-bicontinuity of $D^{\alpha,n}$ on $\mathcal{H}_\infty$).
- [`Papers/arxiv_2511_02858/KelvinTransform.lean`](Papers/arxiv_2511_02858/KelvinTransform.lean): Section 2 Eq. `(2-1)`
  operator reduction $D^{\alpha,n} \leftrightarrow D_L^{\alpha/n}$, Section 4 conformal inversion
  $\mathcal{J}$ and Kelvin transformation $\mathcal{K}$, Riesz potential $D^{-\gamma}$ and Eq.
  `(29-2a)` (counterexample on $\mathbf{1}_{\mathcal{O}_L}$ and sharp repairs), sharp repaired
  main Kelvin invariance theorem (`kelvin_transform_theorem`, `kelvin_transform_theorem_mul`,
  `kelvin_transform_theorem_real`), harmonicity corollaries (`kelvin_transform_corollary_pointwise`,
  `kelvin_transform_corollary_sobolev`), counterexamples to the literal uninverted theorem and
  $G \ni 0$ corollary, and concrete non-vacuity witnesses on $\mathbb{Q}_2^2$ and
  $\mathbb{Q}_2(\zeta_3)$.

Reusable paper-independent local-field harmonic analysis and Sobolev theory is organized in:
- `PaperLib.Analysis.HarmonicAnalysis.LocalField.{VectorNormHaar,RankZeroCharacter,UnramifiedCoordinates,FourierDuality,InversionJacobian,RiemannLebesgue}`
- `PaperLib.Analysis.Sobolev.LocalField.{WeightedHilbert,FrechetSpace,ContinuousEmbedding,VladimirovOperator,UnramifiedReduction}`

## Formalization Notes

Five minor typographical and regularity discrepancies in `kelvin_transform-9.tex`
(`arXiv:2511.02858`) are formally disproved on concrete instances (`K = ℚ_[2]`, `L = ℚ_2(ζ_3)`,
`n = 2`, `α = 2`) and proved in sharp repaired form under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `Papers.arxiv_2511_02858`:

### 1. Normalizing Constant in Eq. `(1-3)` (`kelvin_transform-9.tex:209`)

- **Compiled statement:** Eq. `(1-3)` (`kelvin_transform-9.tex:205-211`) writes
  $$c_{n,\alpha} = \frac{q - 1}{1 - q^{-\alpha - n}}, \quad \alpha > 0.$$
- **Discrepancy:** With $q - 1$ in the numerator instead of $q^\alpha - 1$, the singular integral
  operator $D^{\alpha,n}$ disagrees with Section 2 Eq. `(2-1)` ($\gamma = \alpha / n$, where the
  factor $1 - q^{n\gamma} = 1 - q^\alpha$ appears) and with the Section 3 Fourier multiplier
  $\mathcal{F}^{-1}(\|\xi\|_{K^n}^\alpha \widehat{\varphi}(\xi))$ whenever $\alpha \ne 1$.
  On $K = \mathbb{Q}_2$ ($q = 2$), $n = 2$, $\alpha = 2$, and $u = \mathbf{1}_{\mathbb{Z}_2^2} \in
  \mathcal{D}(\mathbb{Q}_2^2)$, the printed constant evaluates to $16/15$ and gives
  $(D^{2,2}_{\mathrm{printed}} u)(0) = 4/15$, whereas the true normalizing constant is $16/5$ and
  $\mathcal{F}^{-1}(\|\xi\|^2 \widehat{u})(0) = 4/5$.
- **Counterexample & Sharp Repair:**
  - `Papers.arxiv_2511_02858.paperPrintedConst_ne_vladimirovConst_padic_two`
  - `Papers.arxiv_2511_02858.paperPrintedVladimirovOp_ne_fourier_padic_two`
  - `Papers.arxiv_2511_02858.vladimirovOp_eq_fourier_localSchwartz` (sharp repair with
    $c_{n,\alpha} = (q^\alpha - 1) / (1 - q^{-\alpha - n})$ for all $n \ge 1$ and $\alpha > 0$).

### 2. Surjectivity and Bicontinuity of $D^{\alpha,n}$ on $\mathcal{H}_\infty(K^n)$ (`kelvin_transform-9.tex:281`)

- **Compiled statement:** Section 3 (`kelvin_transform-9.tex:281`) states: *"The mapping
  $D^{\alpha,n}$ is a bicontinuous automorphism of $\mathcal{H}_\infty(K^n)$."*
- **Discrepancy:** For every $n \ge 1$ and $\alpha > 0$, the Fourier multiplier
  $\widehat{u}(\xi) \mapsto \|\xi\|_{K^n}^\alpha \widehat{u}(\xi)$ defines a continuous, injective
  linear endomorphism of $\mathcal{H}_\infty(K^n)$, because $\|\xi\|_{K^n}^\alpha \le \langle \xi \rangle_{K^n}^{\lceil \alpha \rceil}$
  and $\|\xi\|_{K^n}^\alpha > 0$ a.e. However:
  1. $D^{\alpha,n}$ is **not surjective** onto $\mathcal{H}_\infty(K^n)$: any element $v = D^{\alpha,n} u$
     must satisfy $\|\xi\|_{K^n}^{-\alpha} \widehat{v}(\xi) \in L^2(K^n)$, which fails near
     $\xi = 0$ (for example, $\mathbf{1}_{\mathcal{O}_K^n} \in \mathcal{D}(K^n) \subset \mathcal{H}_\infty(K^n)$
     has constant Fourier transform $\mathbf{1}_{\mathcal{O}_K^n}$ and does not lie in the range
     of $D^{\alpha,n}$ whenever $n \le 2\alpha$, and radial frequency profiles
     $\|\xi\|_{K^n}^{\alpha - n/2} \mathbf{1}_{\mathcal{O}_K^n}$ obstruct surjectivity for all
     $\alpha > 0$).
  2. $D^{\alpha,n}$ is **not bicontinuous** even onto its range equipped with the subspace topology:
     unit $L^2$-normalized functions supported on shrinking low-frequency shells $S_K^n(k)$
     ($k \to \infty$, so $\|\xi\|_{K^n} = q^{-k} \le 1$ and $\langle \xi \rangle_{K^n} = 1$) satisfy
     $\|u_k\|_{\mathcal{H}_\ell} = 1$ for every $\ell \in \mathbb{N}$ (hence $d_\infty(u_k, 0) = 1$),
     while $\|D^{\alpha,n} u_k\|_{\mathcal{H}_\ell} = q^{-k\alpha} \to 0$.
- **Verified Results & Counterexamples:**
  - `Papers.arxiv_2511_02858.vladimirovSmoothOp_continuous` (continuity on $\mathcal{H}_\infty(K^n)$)
  - `Papers.arxiv_2511_02858.vladimirovSmoothOp_injective` (injectivity on $\mathcal{H}_\infty(K^n)$)
  - `Papers.arxiv_2511_02858.vladimirovSmoothOp_not_surjective` (non-surjectivity for all $n \ge 1, \alpha > 0$)
  - `Papers.arxiv_2511_02858.indicator_integerBox_notMem_range` ($\mathbf{1}_{\mathcal{O}_K^n} \notin \mathrm{range}(D^{\alpha,n})$ for $n \le 2\alpha$)
  - `Papers.arxiv_2511_02858.vladimirovSmoothOp_not_bicontinuous_on_range` (discontinuity of any global or range-restricted inverse at $0$).

### 3. Regularity Hypothesis in Riesz-Potential Inversion Eq. `(29-2a)` (`kelvin_transform-9.tex:295-310`)

- **Compiled statement:** Section 4 (`kelvin_transform-9.tex:295-310`) computes $(D^{-\gamma} f^*)(x^*)$
  in Eq. `(29-2a)` for $x \ne 0$ and $\gamma \ne 1$ under the example hypothesis $f \in \mathcal{H}_\infty(L)$.
- **Discrepancy:** For any local field $L$, any $\gamma > 0$, and any $x \ne 0$, the indicator
  $f = \mathbf{1}_{\mathcal{O}_L}$ belongs to $\mathcal{D}(L) \subset \mathcal{H}_\infty(L)$, yet the
  integrand $|z|_L^{-\gamma - 1} |x^* z - 1|_L^{\gamma - 1} |f(z)|$ behaves like $|z|_L^{-\gamma - 1}$
  near $z = 0$ and fails to be $\mu_L$-integrable (as does the inverted integrand
  $|x^* - y|_L^{\gamma - 1} f(y^{-1})$).
- **Counterexample & Sharp Repairs:**
  - `Papers.arxiv_2511_02858.rieszPotential_kelvin_not_integrable_indicator`
  - `Papers.arxiv_2511_02858.rieszPotential_kelvin_eq` (sharp Eq. `(29-2a)` whenever $x \ne 0$ and
    $z \mapsto |z|_L^{-(1+\gamma)} |x^{-1} z - 1|_L^{\gamma - 1} f(z)$ is integrable)
  - `Papers.arxiv_2511_02858.rieszPotential_kelvin_eq_of_puncturedLocalSchwartz` (unconditional
    Eq. `(29-2a)` for all $\gamma > 0$, $\gamma \ne 1$, $x \ne 0$, and $f \in \mathcal{D}(L \setminus \{0\})$).

### 4. Missing Inversion $\mathcal{J}(x)$ in Eq. `(4-1a)` and the Main Theorem (`kelvin_transform-9.tex:320, 325-328`)

- **Compiled statement:** Eq. `(4-1a)` (`kelvin_transform-9.tex:320`) and the Theorem in Section 4
  (`kelvin_transform-9.tex:325-328`) print
  $$(D^{\gamma} u)(x) = |x|_L^{\gamma + 1} D^{\gamma}\big(|\cdot|_L^{\gamma - 1} u((\cdot)^*)\big)(x), \qquad
    (D^{\alpha,n} u)(x) = \|x\|^{\alpha + n} D^{\alpha,n}(\mathcal{K} u)(x)$$
  for all $u \in \mathcal{H}_\infty(K^n)$ without restricting to $x \ne 0$ or evaluating the
  left-hand side at $x^*$ / $\mathcal{J}(x)$.
- **Discrepancy:** In the derivation immediately preceding Eq. `(4-1a)`, substituting $f = D^\gamma u$
  yields $(D^\gamma u)(x^*) = |x|_L^{\gamma + 1} D^\gamma(|\cdot|_L^{\gamma - 1} u((\cdot)^*))(x)$
  for $x \ne 0$, so the left-hand side must be evaluated at $\mathcal{J}(x)$ (and $x \ne 0$).
  On $K = \mathbb{Q}_2$, $L = \mathbb{Q}_2(\zeta_3)$, $n = 2$, $\alpha = 2$, and
  $u = \mathbf{1}_{\mathbb{Z}_2^2}$, the literal formula gives $4/5 = 0$ at $x = 0$, and at
  $x = (2, 0)$ ($\|x\| = 1/2$) gives $(D^{2,2} u)(x) = 4/5$ whereas
  $\|x\|^4 (D^{2,2}(\mathcal{K} u))(x) = (1/16)(-16/5) = -1/5 = (D^{2,2} u)(\mathcal{J} x)$.
- **Counterexample & Sharp Repairs:**
  - `Papers.arxiv_2511_02858.literal_kelvin_theorem_false`
  - `Papers.arxiv_2511_02858.kelvin_transform_theorem`
  - `Papers.arxiv_2511_02858.kelvin_transform_theorem_mul`
  - `Papers.arxiv_2511_02858.kelvin_transform_theorem_real` (real-valued case of the Abstract).

### 5. Origin Hypothesis and Sobolev Membership in the Section 4 Corollary (`kelvin_transform-9.tex:332-333`)

- **Compiled statement:** The Corollary in Section 4 (`kelvin_transform-9.tex:332-333`) prints:
  *"Let $u$ be $\alpha$-harmonic function on $G$, $G \ni 0$. Then the function $\mathcal{K}$ is
  $\alpha$-harmonic on the set $\{\mathcal{J}(x) : x \in G\}$."*
- **Discrepancy:**
  1. "$G \ni 0$" is a typographical inversion of $0 \notin G$ (matching the classical statement
     $\Omega \subset \mathbb{R}^n \setminus \{0\}$ in Section 1, `kelvin_transform-9.tex:201`, and
     the condition $x \ne 0$ in the Kelvin transformation). On $\mathbb{Q}_2^2$ with $\alpha = 2$,
     $u_{\mathrm{harm}} = \mathbf{1}_{\mathbb{Z}_2^2} + \frac{4}{3} \mathbf{1}_{S_{\mathbb{Q}_2}^2(-1)}
     \in \mathcal{D}(\mathbb{Q}_2^2)$ is $2$-harmonic on $\mathbb{Z}_2^2 \ni 0$, yet
     $(D^{2,2}(\mathcal{K} u_{\mathrm{harm}}))(0) = -16 \ne 0$.
  2. Even when $0 \notin G$, for $\alpha \ge n / 2$ the Kelvin transform $\mathcal{K} u$ of a
     smooth function $u \in \mathcal{H}_\infty(K^n)$ with $u(0) \ne 0$ decays like $\|x\|_K^{\alpha - n}$
     at infinity and need not lie in $L^2(K^n)$ (hence not in $\mathcal{H}_\infty(K^n)$), so
     $\alpha$-harmonicity of $\mathcal{K} u$ on $\mathcal{J}(G)$ holds in the pointwise hypersingular
     integral sense unconditionally for all $G \subseteq K^n \setminus \{0\}$, and in the
     $\mathcal{H}_\infty(K^n)$ sense whenever $\mathcal{K} u \in \mathcal{H}_\infty(K^n)$ (in
     particular whenever $u \in \mathcal{D}(K^n \setminus \{0\})$).
- **Counterexamples & Sharp Repairs:**
  - `Papers.arxiv_2511_02858.literal_kelvin_corollary_at_zero_false`
  - `Papers.arxiv_2511_02858.kelvinTransform_not_mem_L2_of_alpha_ge_half_dim`
  - `Papers.arxiv_2511_02858.kelvin_transform_corollary_pointwise` (unconditional pointwise
    $\alpha$-harmonicity on $\mathcal{J}(G)$ for all $G \subseteq K^n \setminus \{0\}$)
  - `Papers.arxiv_2511_02858.kelvin_transform_sobolev_of_puncturedLocalSchwartz` and
    `Papers.arxiv_2511_02858.kelvin_transform_corollary_sobolev` ($\mathcal{H}_\infty(K^n)$
    $\alpha$-harmonicity on $\mathcal{J}(G)$).

## Formalization Mapping

| Paper Item (`kelvin_transform-9.tex`) | Lean Declaration (`Papers.arxiv_2511_02858`) | Notes |
| :--- | :--- | :--- |
| Eq. `(1-3)` (`L205-211`) | `vladimirovConst`, `vladimirovOp`, `vladimirovOp_eq_fourier_localSchwartz` | Sharp constant $(q^\alpha - 1)/(1 - q^{-\alpha - n})$; counterexamples in `paperPrintedConst_ne_vladimirovConst_padic_two`, `paperPrintedVladimirovOp_ne_fourier_padic_two` |
| Section 2 unramified extensions (`L237-244`) | `exists_unramifiedExtension`, `unique_unramifiedExtension`, `residueCard_unramified`, `isSeparable_unramified` | Degree-$n$ unramified extension $L/K$, residue cardinality $q^n$, separability |
| Section 2 Eq. `(28)` & orthogonality (`L239-244`) | `exists_canonicalBasis`, `coordIsom`, `norm_coordIsom_eq`, `norm_coordIsom_rpow_eq`, `orthogonality_canonicalBasis` | Residue-lifted $\mathcal{O}_K$-basis $B$, $\lvert\mathcal{U}(x)\rvert_L = \Vert x\Vert_K^n$, non-Archimedean orthogonality |
| Section 2 Haar product & Eq. `(2-1)` (`L245-248`) | `map_coordIsom_localVecHaar`, `haar_pullback_coordIsom_eq_pi`, `fieldVladimirovOp`, `vladimirovOp_eq_fieldVladimirovOp` | $dx = dx_1 \cdots dx_n$ and $(D^{\alpha,n} u)(x) = (D_L^{\alpha/n}(u \circ \mathcal{U}^{-1}))(\mathcal{U} x)$ |
| Section 3 Fourier analysis (`L255-270`) | `exists_rankZeroChar`, `bruhatSchwartz`, `fourierTransform`, `fourierTransformInv`, `fourierTransformInv_fourierTransform`, `vladimirovOp_bruhatSchwartz` | Rank-zero $\chi$, $\mathcal{F}_\chi$ invariance/inversion on $\mathcal{D}(K^n)$, symbol $\Vert\xi\Vert_K^\alpha$ |
| Section 3 Eq. `(3-1)` Sobolev spaces (`L272-281`) | `SobolevSpace`, `sobolevInner_bruhatSchwartz_eq_integral`, `sobolevIncl`, `sobolevSpace_zero_equiv_L2`, `SmoothSobolevSpace`, `smoothSobolevToC0` | $\mathcal{H}_\ell(K^n)$, $\mathcal{H}_0 \simeq L^2$, $\mathcal{H}_\infty = \bigcap_\ell \mathcal{H}_\ell \hookrightarrow C_0(K^n)$ |
| Section 3 automorphism claim (`L281`) | `vladimirovSmoothOp`, `vladimirovSmoothOp_continuous`, `vladimirovSmoothOp_injective`, `vladimirovSmoothOp_not_surjective`, `vladimirovSmoothOp_not_bicontinuous_on_range` | Continuous & injective on $\mathcal{H}_\infty$; non-surjectivity & non-bicontinuity proved |
| Section 4 Eq. `(4-1)` & Kelvin transform (`L285-293`) | `kelvinInversion`, `kelvinInversion_invol`, `localVecNorm_kelvinInversion`, `kelvinTransform`, `kelvinTransform_invol_of_ne_zero` | Conformal inversion $\mathcal{J} = \mathcal{U}^{-1} \Delta \mathcal{U}$ and $(\mathcal{K} u)(x) = \Vert x\Vert_K^{\alpha - n} u(\mathcal{J} x)$ |
| Section 4 Eq. `(29-2a)` Riesz potential (`L297-310`) | `rieszPotentialConst`, `rieszPotential`, `rieszPotential_kelvin_not_integrable_indicator`, `rieszPotential_kelvin_eq`, `rieszPotential_kelvin_eq_of_puncturedLocalSchwartz` | Disproved for $\mathbf{1}_{\mathcal{O}_L}$; proved under weighted integrability & on $\mathcal{D}(L \setminus \{0\})$ |
| Section 4 Eq. `(4-1a)` & Theorem (`L319-328`) | `kelvin_transform_theorem`, `kelvin_transform_theorem_mul`, `kelvin_transform_theorem_real`, `literal_kelvin_theorem_false` | Repaired identity $(D^{\alpha,n} u)(\mathcal{J} x) = \Vert x\Vert_K^{\alpha+n} (D^{\alpha,n}(\mathcal{K} u))(x)$ for $x \ne 0$ (complex & real) |
| Section 4 $\alpha$-harmonicity & Corollary (`L330-333`) | `IsAlphaHarmonic`, `IsAlphaHarmonicPointwise`, `kelvin_transform_corollary_pointwise`, `kelvin_transform_sobolev_of_puncturedLocalSchwartz`, `kelvin_transform_corollary_sobolev`, `literal_kelvin_corollary_at_zero_false`, `kelvinTransform_not_mem_L2_of_alpha_ge_half_dim` | Repaired pointwise and Sobolev $\alpha$-harmonicity on $\mathcal{J}(G)$ for $G \subseteq K^n \setminus \{0\}$ |
| Concrete joint witnesses | `padic_two_sections_one_to_three_witness`, `unramifiedQuadratic_kelvin_joint_witness` | Non-vacuity and explicit numerical verification on $\mathbb{Q}_2^2$ and $\mathbb{Q}_2(\zeta_3)$ |
