# Borderline Regularity in Singular Free Boundary Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Borderline regularity in singular free boundary problems* (`arXiv:2508.14736v1`, source file `ASTU4-FINAL.tex`).

## Formalization Notes

This file records minor compiled-source discrepancies identified during the Lean 4 formalization of Damião J. Araújo, Aelson Sobral, Eduardo V. Teixeira, and José Miguel Urbano, *Borderline regularity in singular free boundary problems*, `arXiv:2508.14736v1` (`ASTU4-FINAL.tex`). All discrepancies below are repairable; every main result of the paper is proved in sharp amended form in `Papers/arxiv-2508.14736/` under standard Lean axioms.

### 1. Unshifted Affine Term in Lemma 2.1 (`ASTU4-FINAL.tex:246`, `arXiv:2508.14736v1`)

- **Compiled statement**: Lemma 2.1 defines $v(x) := b^{-1}(u - \ell)(x_0 + ax)$ for $x_0 \in B_1$ and an affine function $\ell$, and asserts that $v$ is a local minimizer for $\sigma_*(x, t) := b^{-2}a^2 \sigma(x_0 + ax, bt + \ell(ax))$.
- **Note**: Substituting $u(x_0 + ax) = bv(x) + \ell(x_0 + ax)$ yields $\ell(x_0 + ax)$ rather than $\ell(ax)$ whenever $\ell(x_0) \neq \ell(0)$.
- **Machine-checked counterexample**: `Papers.arxiv_2508_14736.not_lemma21_literal_unshifted_affine` (`ErrataCounterexamples.lean`) constructs a bounded continuous potential $\sigma(t) = \min(1, (t - 1)^2)$, constant local minimizer $u \equiv 1$ on $B_{1/2}(x_0)$ with $x_0 = \frac{1}{2} e_0$, and linear $\ell(y) = 2\langle e_0, y\rangle$, proving that $v$ fails to be a local minimizer for $(a/b)^2 \sigma(bt + \ell(ax))$.
- **Formalized statement**: `Papers.arxiv_2508_14736.isLocalEnergyMinimizer_affineSubRescale_iff` (`AffineTranslation.lean`) proves the equivalence with the shifted potential $(a/b)^2 \sigma(x_0 + ax, bt + \ell(x_0 + ax))$.

### 2. Omitted Potential Norm in Homogeneous Interior Estimates (`ASTU4-FINAL.tex:303, 314, 420`, `arXiv:2508.14736v1`)

- **Compiled statements**: Lemma 2.4 (line 303), Proposition 3.1 (line 314), and Proposition 3.2 (line 420) state homogeneous bounds controlled solely by $C \|u\|_{L^2(B_1)}$ without an additive potential term $+ \sqrt{\|\sigma\|_{L^\infty}}$ (although a universal constant depending on $\|\sigma\|_{L^\infty}$ does not save the homogeneous inequality when $\|u\|_{L^2(B_1)} \to 0$ with $\|\sigma\|_{L^\infty} \le 1$ fixed).
- **Note**: Because the variational functional $\int \frac{1}{2}|Du|^2 + \sigma(u)\,dx$ is not homogeneous under $u \mapsto \lambda u$ when $\sigma \neq 0$, a small-amplitude local minimizer can have arbitrarily large $C^{0,\alpha}$ or Log-Lipschitz quotient relative to $\|u\|_{L^2(B_1)}$ while $\|\sigma\|_{L^\infty} \le 1$.
- **Machine-checked counterexamples**: Using a calibrated $1$-Lipschitz tent-potential family (`exists_tent_localMinimizer` in `ErrataCounterexamples.lean`), `Papers.arxiv_2508_14736.not_prop31_homogeneous_holder_without_potential_term` and `Papers.arxiv_2508_14736.not_prop32_homogeneous_logLipschitz_without_potential_term` disprove the homogeneous right-hand sides in Propositions 3.1 and 3.2 for every constant $C \in \mathbb{R}$.
- **Amended theorems**: `exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_autonomous` (`L2ToLInfty.lean`), `exists_holderOnWith_preciseRepresentative_autonomous` (`TwoPhaseHolder.lean`), and `exists_logLipschitz_closedBall_half_two_div_autonomous` (`LogLipschitz.lean`) prove the sharp inhomogeneous estimates with $(\|u\|_{L^2(B_1)} + \sqrt{\|\sigma\|_{L^\infty}})$.

### 3. Logarithmic Factor on Full $B_{1/2}$ in Proposition 3.2 (`ASTU4-FINAL.tex:420`, `arXiv:2508.14736v1`)

- **Compiled statement**: Proposition 3.2 states $|u(x) - u(y)| \le C\|u\|_{L^2(B_1)} |x - y| \ln(|x - y|^{-1})$ for all $x, y \in B_{1/2}$.
- **Note**: For $x, y \in B_{1/2}$, the distance $|x - y|$ can approach $1^-$, where $\ln(|x - y|^{-1}) \to 0^+$. Thus even a nonconstant affine harmonic function ($\sigma \equiv 0$) violates the literal bound for every constant $C$.
- **Machine-checked counterexample**: `Papers.arxiv_2508_14736.not_forall_logLipschitz_ball_half_literal_w1p` (`LogLipschitz.lean`) exhibits a nonconstant affine local minimizer for $\sigma \equiv 0$ on $B_1$ violating the literal inequality on $B_{1/2}$ for every $C \in \mathbb{R}$.
- **Amended theorems**: `LogLipschitz.lean` proves all standard amended forms on $B_{1/2}$ and $B_{1/4}$: `exists_logLipschitz_closedBall_half_two_div_autonomous` (with $\ln(2/|x - y|)$), `exists_logLipschitz_closedBall_half_one_add_autonomous` (with $1 + |\ln|x - y||$), `exists_logLipschitz_ball_half_of_dist_le_half_autonomous` (literal $\ln(|x - y|^{-1})$ for $|x - y| \le 1/2$), and `exists_logLipschitz_ball_quarter_autonomous` (literal $\ln(|x - y|^{-1})$ on $B_{1/4}$).

### 4. Omitted Potential Seminorm and Dimension/Exponent Ranges in Proposition 3.3 (`ASTU4-FINAL.tex:474, 495, 503`, `arXiv:2508.14736v1`)

- **Compiled statement and proof**: Proposition 3.3 states $\|u\|_{C^{1,\alpha}(B_{1/2})} \le C\|u\|_{L^\infty(B_1)}$ for Hölder-continuous $\sigma$ (line 474); the proof applies the Sobolev exponent $2^* = 2n/(n - 2)$ (line 495) and sets $\epsilon = \gamma/(2 - \gamma) \in (0, 1)$ (line 503).
- **Note**:
  1. Without the additive potential Hölder term $[\sigma]_{C^{0,\gamma}}^{1/(2-\gamma)}$, the homogeneous bound $\|u\|_{C^{1,\alpha}(B_{1/2})} \le C\|u\|_{L^\infty(B_1)}$ fails already at the gradient level $\|\nabla u\|_{L^\infty(B_{1/2})}$.
  2. The Sobolev conjugate $2^* = 2n/(n - 2)$ is only defined for $n \ge 3$, whereas applying Hölder's inequality directly with the $L^2$ Poincaré inequality on balls yields the exact same decay exponent $n + 2\gamma/(2 - \gamma)$ in all dimensions $n \ge 1$.
  3. The condition $\gamma/(2 - \gamma) < 1$ requires $\gamma \in (0, 1)$.
- **Machine-checked counterexample**: `Papers.arxiv_2508_14736.not_prop33_homogeneous_c1alpha_without_potential_term` (`ErrataCounterexamples.lean`) uses the $1$-Lipschitz (hence $\gamma$-Hölder) tent-potential family to disprove the homogeneous gradient bound on $B_{1/2}$ for every $\gamma \in (0, 1)$ and every $C \in \mathbb{R}$.
- **Formalized statement**: `Papers.arxiv_2508_14736.exists_contDiffOn_one_holderOnWith_gradient_of_holder_potential` (`HolderPotentialC1Alpha.lean`) proves the full interior $C^{1,\alpha}(B_{1/2})$ estimate with $\alpha = \gamma/(2 - \gamma)$ and right-hand side $C (M_u + K_\sigma^{1/(2-\gamma)})$ for all dimensions $d = n + 1 \ge 1$ and all $\gamma \in (0, 1)$.

### 5. Rescaling Domain in the Proofs of Theorems 4.1 and 5.1 (`ASTU4-FINAL.tex:556, 606`, `arXiv:2508.14736v1`)

- **Compiled proofs**: For $x_0 \in \partial\{u > 0\} \cap B_{1/2}$, both proofs define $v(x) := u(x_0 + 2^{-1} x) / (\|u\|_{L^\infty(B_{3/4})} + \sqrt{\delta^{-1}\|\sigma\|_{L^\infty}})$ for $x \in B_1$ and assert $0 \le v \le 1$ on $B_1$.
- **Note**: For $x_0 \in B_{1/2}$ and $x \in B_1$, the point $x_0 + 2^{-1} x$ can leave $B_{3/4}$ (reaching radius $< 1$), so $\|u\|_{L^\infty(B_{3/4})}$ does not bound $u(x_0 + 2^{-1} x)$ on all of $B_1$.
- **Machine-checked counterexample**: `Papers.arxiv_2508_14736.exists_rescaling_point_exits_ball_three_quarters` (`ErrataCounterexamples.lean`) exhibits $x_0 = \frac{3}{8} e_0 \in B_{1/2}$ and $x = \frac{7}{8} e_0 \in B_1$ with $x_0 + \frac{1}{2} x \notin B_{3/4}$.
- **Resolution**: Both Theorem 4.1 and Theorem 5.1 remain completely valid as stated on $B_{1/4}(x_0)$ with the $\|u\|_{L^\infty(B_{3/4})}$ norm, by rescaling with radius $a = 1/4$ (so $B_{1/4}(x_0) \subset B_{3/4}$) to obtain the dyadic decay on $B_{1/4}(x_0)$. This is proved in `exists_lipschitz_at_freeBoundary` (`FlatnessAndLipschitz.lean`) and `exists_c1_regularity_at_freeBoundary` (`C1Regularity.lean`).

### 6. Minor Typographical and Proof-Construction Notes

- **Equation (2.1) (`ASTU4-FINAL.tex:187`)**: The integrand in $\mathcal{J}(v, \Omega)$ writes $\sigma(x, u)$ instead of $\sigma(x, v)$; formalized with $\sigma(x, v)$ in `dirichletPotentialEnergy` (`EnergySetup.lean`).
- **Renormalization construction in Theorem 5.1, Remark 5.1, and Proposition 5.1 (`ASTU4-FINAL.tex:644, 661–680, 713, 740, 755–769`)**:
  - At line 644, a modulus of continuity need not be strictly increasing, so $\sigma(2^{-1}) \le \sigma(1)$ rather than strict inequality; defining each step $\mu_{k+1}$ as the infimum of admissible $t \in [1/2, 1]$ (`renormStep` in `C1Renormalization.lean`) handles non-strict monotonicity and removes the unnecessary constraint $\mu_{k+1} \ge \mu_k$ (lines 661–680).
  - Because the rescaled potential depends on the normalization constant $K = \|u\|_{L^\infty(B_{3/4})} + \sqrt{\delta^{-1}\|\sigma\|_{L^\infty}}$, taking the uniform majorant over $K \ge \sqrt{\|\sigma\|_{L^\infty}/\delta}$ (`c1UniformPotential` in `C1Renormalization.lean`, `c2SlopeModulus` in `C2Renormalization.lean`) yields a modulus $\omega$ genuinely independent of $u$.
  - Replacing the discontinuous floor step function at line 713 with its continuous piecewise-linear upper envelope (`dyadicModulus` in `ModulusOfContinuity.lean`) ensures $\omega$ is a genuine continuous modulus of continuity.
  - In Remark 5.1 (line 740), $\mu_1 = 2^{-\gamma/(2-\gamma)} \in [1/2, 1)$ holds for $0 < \gamma \le 1$ (`c1RenormFactors_rpow_eq`); for $\gamma > 1$, the renormalization step hits the floor $\mu_k = 1/2$ (`c1RenormFactors_rpow_of_one_lt`).
  - In Proposition 5.1 (lines 755–769), ensuring $f(1) \le \delta$ from $\sigma(t) = o(t)$ requires first zooming in to a scale $r_0 = 2^{-k_0}$ (`exists_pow_half_c2SlopeModulus_le` in `C2Renormalization.lean`), after which the $C^2$ renormalization yields Proposition 5.1 (`exists_c2_regularity_at_freeBoundary` in `C2Regularity.lean`).

## Source & Attribution

- **Title**: *Borderline regularity in singular free boundary problems*
- **Author(s)**: Damião J. Araújo, Aelson Sobral, Eduardo V. Teixeira, José Miguel Urbano
- **Copyright**: Copyright © 2026 Damião J. Araújo, Aelson Sobral, Eduardo V. Teixeira, José Miguel Urbano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.14736 (`arXiv:2508.14736v1`); DOI: https://doi.org/10.1080/03605302.2026.2704981; Communications in Partial Differential Equations (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Canonical Carriers

All declarations reside strictly in `namespace Papers.arxiv_2508_14736` and are exported through `Papers/arxiv-2508.14736.lean`. Every numbered definition, lemma, proposition, theorem, and remark in `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`) is formalized with complete, self-contained proofs under standard Lean axioms on canonical `Mathlib` and `TauCeti` carriers:

- Ambient Euclidean space: `EuclideanSpace ℝ (Fin (n + 1))` (`n : ℕ`, covering all dimensions $d = n + 1 \ge 1$) with Lebesgue measure `volume` and open balls `ballOpen x₀ r : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))`.
- Sobolev spaces: `TauCeti.W1p volume Ω 2`, zero-trace subspace `TauCeti.w1p0Submodule volume Ω 2`, and `TauCeti.W1p0 volume Ω 2`.
- Pointwise canonical representative: `TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)`.
- Harmonic functions and strong maximum principle: `HarmonicOnNhd`, `TauCeti.WeaklyHarmonicOn`, and `TauCeti.eq_zero_on_of_harmonicOnNhd_of_nonneg_of_eq_zero_of_isOpen`.

Several minor compiled-source discrepancies in `ASTU4-FINAL.tex` (such as omitted inhomogeneous potential norms in interior two-phase estimates, the unshifted affine term in Lemma 2.1, and the logarithmic factor on $B_{1/2}$ in Proposition 3.2) are documented with machine-checked counterexamples and sharp amended statements in `## Formalization Notes`.

## Paper-to-Lean Correspondence

| Source item (`ASTU4-FINAL.tex`) | Lean module | Main declarations in `Papers.arxiv_2508_14736` |
| --- | --- | --- |
| Sec. 2.1, Eq. (2.1) (L186–201): functional, global & local minimizers | `EnergySetup.lean` | `dirichletPotentialEnergy`, `IsEnergyMinimizer`, `IsLocalEnergyMinimizer`, `IsEnergyMinimizer.isLocalEnergyMinimizer`, `IsLocalEnergyMinimizer.isEnergyMinimizer`, `IsLocalEnergyMinimizer.mono` |
| Sec. 2.2, Eq. (2.2) (L207–233): scaling invariance | `AffineScaling.lean` | `rescaleW1p`, `dirichletPotentialEnergy_eq_rescaleW1p`, `isEnergyMinimizer_rescaleW1p_iff`, `isLocalEnergyMinimizer_rescaleW1p_iff`, `abs_rescaledPotential_le_of_rpow` |
| Lemma 2.1 (L237–267): affine translation & scaling | `AffineTranslation.lean` | `affineW1p`, `isEnergyMinimizer_sub_affineW1p_iff`, `isLocalEnergyMinimizer_sub_affineW1p_iff`, `isLocalEnergyMinimizer_affineSubRescale_iff`, `isLocalEnergyMinimizer_affineSubRescale_zero_iff` |
| Sec. 2.3, Eq. (2.4) (L273–280): harmonic replacement & maximum principle | `HarmonicReplacement.lean` | `IsHarmonicReplacement`, `existsUnique_isHarmonicReplacement_of_subset_ball`, `IsHarmonicReplacement.ae_abs_value_le_const_of_subset_ball`, `IsHarmonicReplacement.abs_le_const_of_harmonicOnNhd` |
| Lemma 2.2 (L282–287): harmonic replacement energy gap | `HarmonicReplacement.lean` | `IsHarmonicReplacement.setIntegral_norm_gradient_sub_sq_eq`, `harmonicReplacement_energy_le` |
| Lemma 2.3 (L289–296): gradient oscillation decay | `HarmonicDecay.lean` | `harmonicReplacement_gradient_oscillation_decay_sq`, `harmonicReplacement_gradient_oscillation_decay` |
| Lemma 2.4 (L300–305): interior $L^2 \to L^\infty$ estimate | `OnePhaseTruncation.lean`, `L2ToLInfty.lean` | `exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_of_ball`, `exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_ball_one`, `exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_autonomous` |
| Proposition 3.1 (L311–366): interior $C^{0,\alpha}$ regularity | `CampanatoDecay.lean`, `TwoPhaseHolderStep.lean`, `TwoPhaseHolder.lean` | `exists_holderOnWith_preciseRepresentative_ball_half`, `exists_holderOnWith_preciseRepresentative_autonomous`, `holderOnWith_preciseRepresentative_closedBall_of_ballOpen_le`, `continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer` |
| Lemma 3.1 (L372–413): affine $L^2$ approximation | `LogLipschitzStep.lean` | `exists_affine_approx_of_ae_abs_le_one`, `exists_affine_approx_of_l2_le`, `exists_dyadic_affine_approx` |
| Proposition 3.2 (L417–459): interior Log-Lipschitz regularity | `LogLipschitzBridge.lean`, `LogLipschitzPointwise.lean`, `LogLipschitz.lean` | `exists_logLipschitz_closedBall_of_isLocalEnergyMinimizer`, `exists_logLipschitz_closedBall_half_two_div_autonomous`, `exists_logLipschitz_closedBall_half_one_add_autonomous`, `exists_logLipschitz_ball_half_of_dist_le_half_autonomous`, `exists_logLipschitz_ball_quarter_autonomous` |
| Remark 3.1 (L461–467): pre-compactness of two-phase Alt–Phillips families | `LogLipschitzCompactness.lean` | `altPhillipsPotential`, `clampedAltPhillipsPotential`, `exists_logLipschitz_closedBall_half_altPhillips`, `exists_subseq_tendstoUniformlyOn_closedBall_half_altPhillips` |
| Proposition 3.3 (L471–510): interior $C^{1,\alpha}$ regularity for Hölder $\sigma$ | `HolderPotentialOscillation.lean`, `HolderPotentialC1Alpha.lean` | `exists_contDiffOn_one_holderOnWith_gradient_of_holder_potential`, `exists_contDiffOn_one_holderOnWith_gradient_of_bounded_holder_potential` |
| Lemma 4.1 (L516–541): flatness lemma for nonnegative minimizers | `FlatnessAndLipschitz.lean` | `exists_delta_flatness_of_nonneg_minimizer`, `exists_delta_flatness_autonomous` |
| Theorem 4.1 (L545–577): Lipschitz regularity at free boundary points | `FlatnessAndLipschitz.lean` | `exists_lipschitz_at_zero_point`, `exists_lipschitz_at_freeBoundary` |
| Theorem 5.1 (L595–719): $C^1$ regularity at free boundary points | `ModulusOfContinuity.lean`, `C1Renormalization.lean`, `C1Regularity.lean` | `IsModulusOfContinuity`, `c1RenormProd`, `c1Modulus`, `exists_c1_regularity_at_zero_point`, `exists_c1_regularity_at_freeBoundary`, `hasFDerivAt_zero_of_c1_regularity_at_freeBoundary` |
| Remark 5.1 (L721–751): Alt–Phillips Hölder modulus $t^{\gamma/(2-\gamma)}$ | `C1Renormalization.lean`, `C1Regularity.lean` | `c1RenormFactors_rpow_eq`, `c1RenormProd_rpow_eq`, `c1RenormFactors_rpow_of_one_lt`, `exists_c1_holder_growth_at_freeBoundary` |
| Proposition 5.1 (L755–769): $C^2$ regularity at free boundary points for $o(t)$ potentials | `C2Renormalization.lean`, `C2Regularity.lean` | `c2SlopeModulus`, `c2RenormProd`, `c2Modulus`, `exists_c2_regularity_at_zero_point`, `exists_c2_regularity_at_freeBoundary_ball_three_quarters`, `exists_c2_regularity_at_freeBoundary`, `hasFDerivAt_zero_and_isLittleO_sq_at_freeBoundary` |
| Non-degenerate free-boundary witnesses | `CalibrationWitnesses.lean` | `isLocalEnergyMinimizer_of_oneDim_calibration`, `exists_nonneg_freeBoundary_c1_witness`, `exists_nonneg_freeBoundary_c2_witness` |
| Discrepancy counterexamples | `ErrataCounterexamples.lean`, `LogLipschitz.lean` | `not_lemma21_literal_unshifted_affine`, `not_prop31_homogeneous_holder_without_potential_term`, `not_prop32_homogeneous_logLipschitz_without_potential_term`, `not_forall_logLipschitz_ball_half_literal_w1p`, `not_prop33_homogeneous_c1alpha_without_potential_term`, `exists_rescaling_point_exits_ball_three_quarters` |

## Module Structure

- `Papers/arxiv-2508.14736.lean`: Root umbrella module exporting all 25 submodules.
- `Papers/arxiv-2508.14736/EnergySetup.lean`: Variational functional, integrability of bounded potentials, global vs. local minimizer equivalence, and nontriviality witnesses.
- `Papers/arxiv-2508.14736/AffineScaling.lean`: Affine coordinate maps, $W^{1,2}$ pullback, change of variables, and scaling equivalence of local minimizers.
- `Papers/arxiv-2508.14736/AffineTranslation.lean`: Affine functions in $W^{1,2}$, integration-by-parts invariance of Dirichlet energy under affine shifts, and Lemma 2.1.
- `Papers/arxiv-2508.14736/HarmonicReplacement.lean`: Existence, uniqueness, smooth harmonic representatives, $L^\infty$ maximum principle, and Lemma 2.2 energy gap identity.
- `Papers/arxiv-2508.14736/HarmonicDecay.lean`: Lemma 2.3 gradient oscillation decay, Poincaré inequality on balls, and harmonic Taylor bounds.
- `Papers/arxiv-2508.14736/OnePhaseTruncation.lean`, `Papers/arxiv-2508.14736/L2ToLInfty.lean`: Caccioppoli truncation estimates and De Giorgi iteration proving Lemma 2.4.
- `Papers/arxiv-2508.14736/CampanatoDecay.lean`, `Papers/arxiv-2508.14736/TwoPhaseHolderStep.lean`, `Papers/arxiv-2508.14736/TwoPhaseHolder.lean`: Dyadic Campanato iteration and Proposition 3.1 interior $C^{0,\alpha}$ regularity.
- `Papers/arxiv-2508.14736/LogLipschitzBridge.lean`, `Papers/arxiv-2508.14736/LogLipschitzPointwise.lean`, `Papers/arxiv-2508.14736/LogLipschitzStep.lean`, `Papers/arxiv-2508.14736/LogLipschitz.lean`: Lemma 3.1 affine approximation, dyadic iteration, and Proposition 3.2 interior Log-Lipschitz estimates.
- `Papers/arxiv-2508.14736/LogLipschitzCompactness.lean`: Arzelà–Ascoli uniform pre-compactness for bounded-potential local minimizers and Remark 3.1 for two-phase Alt–Phillips families.
- `Papers/arxiv-2508.14736/HolderPotentialOscillation.lean`, `Papers/arxiv-2508.14736/HolderPotentialC1Alpha.lean`: Gradient Campanato decay and Proposition 3.3 interior $C^{1,\alpha}$ regularity for Hölder-continuous potentials.
- `Papers/arxiv-2508.14736/FlatnessAndLipschitz.lean`: Compactness-based flatness lemma (Lemma 4.1) and Theorem 4.1 Lipschitz regularity at free boundary points.
- `Papers/arxiv-2508.14736/ModulusOfContinuity.lean`, `Papers/arxiv-2508.14736/C1Renormalization.lean`, `Papers/arxiv-2508.14736/C1Regularity.lean`: Moduli of continuity, nonlinear dyadic renormalization, Theorem 5.1 $C^1$ regularity at free boundary points, and Remark 5.1 Hölder specialization.
- `Papers/arxiv-2508.14736/C2Renormalization.lean`, `Papers/arxiv-2508.14736/C2Regularity.lean`: Uniform $o(t)$ slope modulus, pre-zoom renormalization, and Proposition 5.1 $C^2$ regularity at free boundary points.
- `Papers/arxiv-2508.14736/CalibrationWitnesses.lean`: One-dimensional calibration method constructing nontrivial non-degenerate free-boundary minimizers $u(x) = (x_0)_+^2$ and $u(x) = (x_0)_+^3$ witnessing the joint hypotheses of Theorems 4.1, 5.1, and Proposition 5.1.
- `Papers/arxiv-2508.14736/ErrataCounterexamples.lean`: Scaled tent-potential calibrated minimizer family and machine-checked counterexamples for compiled-source discrepancies.
