# Formalization of `arXiv:2511.16489v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without non-tangential limits*
- **Author(s)**: Mario P. Maletzki
- **Copyright**: Copyright © 2025 Mario P. Maletzki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.16489 (`arXiv:2511.16489v1`, submitted 2025-11-20); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, lemmas, propositions, theorems, and remarks of
`elsarticle-template-harv.tex` (`arXiv:2511.16489v1`), including the
full arbitrary-dimension polydisk adaptation on $\mathbb{D}^n$ (Remark, lines 285--287), compiled
with zero `sorry`s.

All declarations live in `namespace Papers.arxiv_2511_16489` on shared canonical carriers:
- $H^\infty(\mathbb{D})$ and $H^\infty(\mathbb{D}^n)$ are formalized via
  `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`
  (`PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra`) and
  `Complex.HInftyAlg (Metric.ball (0 : Fin n → ℂ) 1)`
  (`PaperLib.Analysis.SeveralComplexVariables.HolomorphicAlgebra`).
- $L^1(\mathbb{T})$ and $L^\infty(\mathbb{T})$ are formalized as
  `MeasureTheory.Lp ℂ 1 (TauCeti.Probability.uniformSphereMeasure ℂ)` and
  `MeasureTheory.Lp ℂ ∞ (TauCeti.Probability.uniformSphereMeasure ℂ)` (and on $\mathbb{T}^n$ via
  the product Haar probability measure `torusCircleMeasure n`), equipped with the commutative
  C\*-algebra structure from `TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra` and the
  $(L^1)^* \cong L^\infty$ duality equivalence from `PaperLib.MeasureTheory.Function.Lp.Dual`.
- Two statement discrepancies in the preprint are documented with machine-checked counterexamples
  and repaired formulations in [Errata.lean](Papers/arxiv_2511_16489/Errata.lean) and
  [PolydiskIsomorphism.lean](Papers/arxiv_2511_16489/PolydiskIsomorphism.lean) (see `## Formalization Notes` below):
  (1) boundary evaluation $u(a + R e^{it})$ rather than $u(e^{it})$ on a general disk $D(a, R)$,
  and (2) the surjective complex-linear isometry $h^\infty_{\mathbb{C}}(\mathbb{D})
  \simeqₗᵢ[\mathbb{C}] L^\infty(\mathbb{T})$ (and $h^\infty_{\mathbb{C}}(\mathbb{D}^n)
  \simeqₗᵢ[\mathbb{C}] L^\infty(\mathbb{T}^n)$), which restricts to an algebra homomorphism on
  $H^\infty$ and preserves complex conjugation rather than forming an algebra isomorphism on all
  bounded harmonic functions.

## Formalization Notes

All line and label references below refer to the compiled LaTeX source
`elsarticle-template-harv.tex` (`arXiv:2511.16489v1`).
Machine-checked counterexamples and repaired statements are compiled under standard Lean axioms in
[Errata.lean](Papers/arxiv_2511_16489/Errata.lean) and [PolydiskIsomorphism.lean](Papers/arxiv_2511_16489/PolydiskIsomorphism.lean); no downstream
results in the preprint depend on either unedited literal formulation.

1. **Boundary Evaluation in the General-Disk Poisson Formula (Eq. `(1)`, lines 200--201)**:
   - *Preprint statement*: For a harmonic function $u$ on a disk $D(a, R)$ continuous on
     $\overline{D(a, R)}$ and $z = a + \rho e^{i\sigma} \in D(a, R)$, the displayed formula writes
     $$u(z) = \frac{1}{2\pi}\int_{-\pi}^{\pi} u(e^{it}) P_{\rho / R}(\sigma - t)\,dt.$$
   - *Formalization divergence*: Evaluating $u$ at $e^{it} \in \partial\mathbb{D}$ omits the center
     translation $a$ and radius scaling $R$ of $\partial D(a, R) = \{a + R e^{it} : t \in [-\pi,
     \pi]\}$ whenever $(a, R) \neq (0, 1)$ (and $u$ need not be defined outside
     $\overline{D(a, R)}$).
   - *Machine-checked counterexamples and repair*:
     - `Papers.arxiv_2511_16489.poisson_integral_unscaled_re_radius_two_counterexample`: for
       $u(w) = \mathrm{Re}(w)$ on $D(0, 2)$ ($a = 0$, $R = 2$, $\rho = 1$, $\sigma = 0$, $z = 1$),
       the unscaled integral evaluates to $1/2 \neq 1 = u(1)$.
     - `Papers.arxiv_2511_16489.poisson_integral_unscaled_re_center_two_counterexample`: for
       $u(w) = \mathrm{Re}(w)$ on $D(2, 1)$ ($a = 2$, $R = 1$, $\rho = 0$, $\sigma = 0$, $z = 2$),
       the unscaled integral evaluates to $0 \neq 2 = u(2)$.
     - `Papers.arxiv_2511_16489.exists_harmonicContOnCl_ne_unscaled_poisson_integral`,
       `Papers.arxiv_2511_16489.not_forall_harmonicContOnCl_eq_unscaled_poisson_integral`, and
       `Papers.arxiv_2511_16489.not_forall_harmonicContOnCl_complex_eq_unscaled_poisson_integral`:
       existential witness and full negations of the universally quantified unscaled formula for
       real- and complex-valued harmonic functions.
     - `Papers.arxiv_2511_16489.eq_poisson_integral_disk_center_radius`,
       `Papers.arxiv_2511_16489.harmonicContOnCl_poissonIntegral_real`, and
       `Papers.arxiv_2511_16489.harmonicContOnCl_poissonIntegral_complex`: repaired general-disk
       Poisson integral formulas with boundary factor $u(a + R e^{it})$.

2. **Linear vs. Algebra Structure in Theorem 2 (Theorem 2, lines 249--256 and 281--283)**:
   - *Preprint statement*: The boundary-value map $f \mapsto f^*$ is described as extending to an
     isometric algebra embedding on $h^\infty_{\mathbb{C}}(\mathbb{D})$ and defining an "isometric
     algebra isomorphism from $h^\infty(\mathbb{D})$ onto $L^\infty(\mathbb{T})$".
   - *Formalization divergence*: Unlike $H^\infty(\mathbb{D})$, the space
     $h^\infty_{\mathbb{C}}(\mathbb{D})$ of bounded complex-valued harmonic functions on $\mathbb{D}$
     is not closed under pointwise multiplication, and pointwise products in
     $h^\infty_{\mathbb{C}}(\mathbb{D})$ do not correspond to Poisson extensions of products in
     $L^\infty(\mathbb{T})$. Instead, $f \mapsto f^*$ is a surjective complex-linear isometry
     (`LinearIsometryEquiv`) that preserves complex conjugation and restricts to the isometric
     $\mathbb{C}$-algebra homomorphism $H^\infty(\mathbb{D}) \hookrightarrow L^\infty(\mathbb{T})$.
   - *Machine-checked counterexamples, non-vacuity, and repair*:
     - `Papers.arxiv_2511_16489.bounded_harmonicOnNhd_id_and_star_mul_not_harmonic` (via
       `Papers.arxiv_2511_16489.not_harmonicAt_mul_star_zero`) and
       `Papers.arxiv_2511_16489.not_exists_boundedHarmonicDisk_eq_coord_mul_conj`:
       `boundedHarmonicDisk_coord` ($z \mapsto z$) and `boundedHarmonicDisk_conjCoord`
       ($z \mapsto \overline{z}$) are elements of `BoundedHarmonicDisk` ($h^\infty_{\mathbb{C}}(\mathbb{D})$)
       bounded by $1$, whereas their pointwise product $z \mapsto z \overline{z} = |z|^2$ is not
       harmonic at $0$ and is not represented by any element of `BoundedHarmonicDisk` (similarly
       `Papers.arxiv_2511_16489.bounded_harmonicOnNhd_re_sq_not_harmonic` for $(\mathrm{Re}\,z)^2$).
     - `Papers.arxiv_2511_16489.poisson_integral_unitCircleCoordLp_mul_ne_mul_star`,
       `Papers.arxiv_2511_16489.angular_poisson_integral_unitCircleCoordLp_mul_ne_mul_star`, and
       `Papers.arxiv_2511_16489.hInftyHarmonicBoundaryEquiv_symm_mul_ne_mul` (together with the
       bidisk witness `Papers.arxiv_2511_16489.hInftyPolydiskHarmonicBoundaryEquiv_two_symm_mul_ne_mul`):
       `unitCircleCoordLp` ($\zeta \mapsto \zeta$) and `unitCircleConjLp`
       ($\zeta \mapsto \overline{\zeta}$) in $L^\infty(\mathbb{T})$ have Poisson integrals $z$ and
       $\overline{z}$ on $\mathbb{D}$, while their product in $L^\infty(\mathbb{T})$ is `1`, whose
       Poisson integral is $1 \neq z \overline{z}$ at every $z \in \mathbb{D}$.
     - `Papers.arxiv_2511_16489.harmonicBoundaryLinearIsometry`,
       `Papers.arxiv_2511_16489.hInftyHarmonicBoundaryEquiv`,
       `Papers.arxiv_2511_16489.hInftyHarmonicBoundaryEquiv_star`,
       `Papers.arxiv_2511_16489.hInftyHarmonicBoundaryEquiv_comp_hInftyToBoundedHarmonic`, and
       `Papers.arxiv_2511_16489.boundedHarmonic_boundary_isometry` (and on $\mathbb{D}^n$:
       `Papers.arxiv_2511_16489.hInftyPolydiskHarmonicBoundaryEquiv` and
       `Papers.arxiv_2511_16489.boundedNHarmonicPolydisk_boundary_isometry`): establish the
       surjective complex-linear isometry $h^\infty_{\mathbb{C}}(\mathbb{D}) \simeqₗᵢ[\mathbb{C}]
       L^\infty(\mathbb{T})$, compatibility with complex conjugation, and restriction to
       `hInftyBoundaryHom` on $H^\infty(\mathbb{D})$.

3. **Minor Typographical Notes**:
   - Line 213 of `elsarticle-template-harv.tex` writes `ie^{it}\,dw` instead of `ie^{it}\,dt` in the
     change-of-variables display inside Lemma 1's proof; the statement
     (`holomorphic_poissonIntegral_of_differentiableOn_ball_one_add`) is unaffected.
   - Line 242 writes `-` before the second integral in the splitting display inside Theorem 1's
     proof where the triangle inequality on the following line uses `+`.
   - Line 272 writes `-r^2` instead of `+r^2` in the intermediate denominator expansion
     `1 - re^{-i(t-\sigma)} - re^{-i(\sigma-t)} - r^2` inside Proposition 1's proof, though the
     immediately following expression `1 - 2r\cos(\sigma - t) + r^2` has the correct sign.
   - Line 217 writes $r < \rho < 1$ in the Remark after Lemma 1 and line 189 writes
     $0 < \sigma < \pi$ in property $(iii)$; `holomorphic_poissonIntegral_radial_dilation` and
     `unitDiskPoissonKernel_neg` establish these in the natural generalities $0 \le r < \rho < 1$
     and $\sigma \in \mathbb{R}$.

## Module Overview

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv-2511.16489.lean](Papers/arxiv_2511_16489/) | Public umbrella re-exporting all ten paper modules |
| [PoissonKernel.lean](Papers/arxiv_2511_16489/PoissonKernel.lean) | Circle measure bridge, kernel properties $(i)$--$(v)$, $L^1(\mathbb{T})$ approximate identity, Lemma 1, radial dilation remark, and repaired harmonic Poisson formula |
| [HardyEmbedding.lean](Papers/arxiv_2511_16489/HardyEmbedding.lean) | $h^\infty_{\mathbb{C}}(\mathbb{D})$ Banach subspace, Lemma 2 (density of $\{P_z\}_{z \in \mathbb{D}}$), weak-$*$ sequential compactness, and Theorem 1 ($H^\infty(\mathbb{D}) \hookrightarrow L^\infty(\mathbb{T})$) |
| [HarmonicIsomorphism.lean](Papers/arxiv_2511_16489/HarmonicIsomorphism.lean) | Herglotz--Riesz kernel, Fubini--Morera harmonicity (Proposition 1), Theorem 2 ($h^\infty_{\mathbb{C}}(\mathbb{D}) \simeqₗᵢ[\mathbb{C}] L^\infty(\mathbb{T})$), and polydisk $\mathbb{D}^n$ kernel |
| [PolydiskEmbedding.lean](Papers/arxiv_2511_16489/PolydiskEmbedding.lean) | Product torus measure $\sigma_n$ on $\mathbb{T}^n$, polydisk Poisson kernel $P_z \in L^1(\mathbb{T}^n)$, radial-dilation $L^1$ convergence, and $L^1(\mathbb{T}^n)$ approximate identity |
| [PolydiskDefs.lean](Papers/arxiv_2511_16489/PolydiskDefs.lean) | $n$-harmonic Banach subspace $h^\infty_{\mathbb{C}}(\mathbb{D}^n)$, inclusion $H^\infty(\mathbb{D}^n) \hookrightarrow h^\infty_{\mathbb{C}}(\mathbb{D}^n)$, conjugation, and polydisk Poisson integrals |
| [PolydiskRadial.lean](Papers/arxiv_2511_16489/PolydiskRadial.lean) | Density of $\mathrm{span}\{P_z\}_{z \in \mathbb{D}^n}$ in $L^1(\mathbb{T}^n)$, coordinate-induction radial-dilation Poisson formula, and radial slices in $L^\infty(\mathbb{T}^n)$ |
| [PolydiskHarmonicity.lean](Papers/arxiv_2511_16489/PolydiskHarmonicity.lean) | Coordinate disintegration (`polydiskSliceMarginal`), $n$-harmonicity of polydisk Poisson integrals (Polydisk Proposition 1), and joint continuity on $\mathbb{D}^n$ |
| [PolydiskBoundary.lean](Papers/arxiv_2511_16489/PolydiskBoundary.lean) | Weak-$*$ boundary extraction, linear isometry $h^\infty_{\mathbb{C}}(\mathbb{D}^n) \toₗᵢ[\mathbb{C}] L^\infty(\mathbb{T}^n)$, algebra embedding $H^\infty(\mathbb{D}^n) \toₐ[\mathbb{C}] L^\infty(\mathbb{T}^n)$, and Polydisk Lemma 1 |
| [PolydiskIsomorphism.lean](Papers/arxiv_2511_16489/PolydiskIsomorphism.lean) | Surjective conjugation-preserving linear isometry $h^\infty_{\mathbb{C}}(\mathbb{D}^n) \simeqₗᵢ[\mathbb{C}] L^\infty(\mathbb{T}^n)$ (Polydisk Theorem 2) and $\mathbb{D}^2$ non-multiplicativity witness |
| [Errata.lean](Papers/arxiv_2511_16489/Errata.lean) | Counterexamples and repaired statements for Eq. `(1)` and `Theorem 2` |

## Source Correspondence

| Source item (`elsarticle-template-harv.tex`) | Lean declarations (`Papers.arxiv_2511_16489`) |
| :--- | :--- |
| Sec. 1, $P_r(\theta)$ and $P_z$ (L182, L219) | `unitDiskPoissonKernel`, `unitDiskPoissonKernel_eq_div_norm_sq`, `diskPoissonKernelAngle`, `diskPoissonKernelCircle`, `diskPoissonKernelL1` |
| Sec. 1, properties $(i)$--$(v)$ & approximate identity (L182--192) | `strictAntiOn_unitDiskPoissonKernel_Ioo`, `unitDiskPoissonKernel_nonneg`, `unitDiskPoissonKernel_neg`, `intervalIntegral_unitDiskPoissonKernel`, `tendsto_sSup_unitDiskPoissonKernel_eq_zero`, `tendsto_norm_unitCirclePoissonConvL1_sub` |
| Sec. 1, Eq. `(1)` (L200--201, repaired) | `harmonicContOnCl_poissonIntegral_real`, `harmonicContOnCl_poissonIntegral_complex`, `eq_poisson_integral_disk_center_radius` |
| Sec. 1, Lemma 1 & radial-dilation remark (L203--218) | `holomorphic_poissonIntegral_of_differentiableOn_ball_one_add`, `holomorphic_poissonIntegral_of_analyticOnNhd_ball_one_add`, `holomorphic_poissonIntegral_radial_dilation`, `harmonicOnNhd_unitDisk_poissonIntegral_radial_dilation` |
| Sec. 2, Lemma 2 (L230--235) | `topologicalClosure_span_diskPoissonKernelL1_eq_top` |
| Sec. 2, Theorem 1 (L225--245) | `hInftyBoundaryHom`, `norm_hInftyBoundaryHom`, `isometry_hInftyBoundaryHom`, `intervalIntegral_hInftyBoundaryHom`, `existsUnique_boundaryLinfty_of_hInfty` |
| Sec. 3, Poisson integral of $f \in L^1(\mathbb{T})$ (L258) | `poissonIntegralCircle`, `poissonIntegralReal`, `poissonIntegralCircle_eq_intervalIntegral`, `poissonIntegralReal_eq_intervalIntegral` |
| Sec. 3, Proposition 1 (L264--275) | `herglotzKernelAngle`, `re_herglotzKernelAngle_eq`, `herglotzIntegralL1`, `differentiableOn_herglotzIntegralL1`, `harmonicOnNhd_poissonIntegralReal`, `harmonicOnNhd_poissonIntegralCircle` |
| Sec. 3, Theorem 2 (L249--256, 281--283, repaired) | `BoundedHarmonicDisk`, `poissonIntegralBoundedHarmonic`, `surjective_harmonicBoundaryLinearIsometry`, `hInftyHarmonicBoundaryEquiv`, `hInftyHarmonicBoundaryEquiv_star`, `hInftyHarmonicBoundaryEquiv_comp_hInftyToBoundedHarmonic`, `boundedHarmonic_boundary_isometry`, `not_exists_boundedHarmonicDisk_eq_coord_mul_conj`, `hInftyHarmonicBoundaryEquiv_symm_mul_ne_mul` |
| Sec. 3, Polydisk $\mathbb{D}^n$ remark (L285--287) | `polydiskPoissonKernel`, `polydiskPoissonKernelCircle`, `integral_polydiskPoissonKernelCircle_eq_one`, `polydiskPoissonConvL1`, `tendsto_norm_polydiskPoissonConvL1_sub`, `BoundedNHarmonicPolydisk`, `topologicalClosure_span_polydiskPoissonKernelL1_eq_top`, `polydisk_harmonic_radial_dilation_integral`, `polydisk_hInfty_radial_dilation_integral`, `harmonicOnNhd_polydiskPoissonIntegral`, `harmonicOnNhd_polydiskPoissonIntegralReal`, `hInftyPolydiskBoundaryHom`, `existsUnique_boundaryLinfty_of_hInftyPolydisk`, `polydisk_holomorphic_poissonIntegral_of_differentiableOn_ball_one_add`, `hInftyPolydiskHarmonicBoundaryEquiv`, `boundedNHarmonicPolydisk_boundary_isometry`, `hInftyPolydiskHarmonicBoundaryEquiv_two_symm_mul_ne_mul` |
