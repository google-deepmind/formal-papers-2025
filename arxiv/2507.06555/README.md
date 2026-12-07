# Landau Theory for Lattice Higher Gauge Theory and Kramers–Wannier Duality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kiyoharu Kawana, *"Landau theory for lattice higher gauge theory and Kramers-Wannier duality"*, `arXiv:2507.06555v1`.

## Source & Attribution

- **Title**: *Landau theory for lattice higher gauge theory and Kramers-Wannier duality*
- **Author(s)**: Kiyoharu Kawana
- **Copyright**: Copyright © 2025 Kiyoharu Kawana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.06555 (`arXiv:2507.06555v1`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, and theorems across the ten modules in [`Papers/arxiv_2507_06555/`](Papers/arxiv_2507_06555/) live inside `namespace Papers.arxiv_2507_06555`, compile with zero `sorry`s, and depend strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — with zero imported external megatheorems and zero open-conjecture axioms.

Six statement discrepancies identified in `arXiv_ver1.tex` (plus the Figure 2 self-avoiding vs. self-intersecting check, lower-dimensional branching witness, and finite-`a` nonlinear discrete area-derivative witnesses) are documented in [Formalization Notes](#formalization-notes), proved false as literally written in [`ErrataCounterexamples.lean`](Papers/arxiv_2507_06555/ErrataCounterexamples.lean), and given sharp repairs across [`HubbardStratonovich.lean`](Papers/arxiv_2507_06555/HubbardStratonovich.lean), [`ContinuumLandau.lean`](Papers/arxiv_2507_06555/ContinuumLandau.lean), [`PhasesAndDefects.lean`](Papers/arxiv_2507_06555/PhasesAndDefects.lean), [`KramersWannierDuality.lean`](Papers/arxiv_2507_06555/KramersWannierDuality.lean), and [`GeneralDualityWeb.lean`](Papers/arxiv_2507_06555/GeneralDualityWeb.lean). Finite-dimensional lattice integrals use explicit periodic lattice size bounds (`2 ≤ L` / `3 ≤ L`), Hubbard–Stratonovich shift regularization (`k₀ > |OPlaq|`), and either massive (`m ≠ 0`) or canonical zero-mean orthogonal-complement (`zeroMeanSubspace`) 3D lattice Laplacian inversion, while continuum differential-form actions and area derivatives are built on `TauCeti`'s smooth differential forms, Hodge star, codifferential, and smooth singular Stokes machinery. Heuristic path-integral measures and numerical defect plots (`global_vortex.pdf`, `plot_defect.pdf`) are represented via their underlying exact variational, differential-form, and finite-volume identities.

## Module Architecture

| Module | Sections / Topics Covered | Key Declarations |
| :--- | :--- | :--- |
| [`LatticeComplex.lean`](Papers/arxiv_2507_06555/LatticeComplex.lean) | Sec. 2, 3.1, 5.1 (`lattice.pdf`): periodic lattice complex $\Lambda_D(L)$, incidence, `ChainComplex`, plaquettes, self-avoiding surfaces $\Gamma_p$ (codimension-1 & lower-dimensional link connectivity), dual cell equivalence | `HypercubicCell`, `inc`, `bdry`, `cobdry`, `hypercubicChainComplex`, `plaquette`, `IsCellFace`, `LinkAdj`, `IsNonBranching`, `IsSelfAvoidingSurface`, `dualCell`, `dualCell_inc` |
| [`LatticeSurface.lean`](Papers/arxiv_2507_06555/LatticeSurface.lean) | Sec. 2, 3.1: shifted-plaquette self-avoiding surface admissibility helpers on $\Lambda_D(L)$ ($3 \le L$) | `plaquette_shift_cancel`, `plaquette_shift_overlap`, `plaquette_add_shift_nonBranching` |
| [`GaugeTheory.lean`](Papers/arxiv_2507_06555/GaugeTheory.lean) | Sec. 2.1–2.2, 3.1, 5.1 (`operator_relation.pdf`, `surface_sum.pdf`): Wilson surfaces, $p$-form gauge invariance, Wilson action, $p=0$ Ising reduction, global shift Ward identities | `wilsonSurface`, `wilsonSurface_surfaceSum_circle`, `gaugeTransform`, `wilsonAction`, `finitePartitionFun`, `u1PartitionFun`, `finiteExpectation_wilsonSurface_eq_zero_of_flat` |
| [`HubbardStratonovich.lean`](Papers/arxiv_2507_06555/HubbardStratonovich.lean) | Sec. 3.1–3.2, App. D: surface operator $\hat{H}$, normalized weights, $\hat{H}_{\mathrm{sym}}$ & $\|C_p\|$-weighted self-adjointness, finite-abelian HS integral, linear & $a \to 0$ nonlinear discrete area derivatives, gauged HS | `surfaceOperator`, `IsNormalizedWeight`, `exists_pos_const_normalizedWeight`, `surfaceSymMatrix`, `surfaceWeightedInner_symAdjSurfaceOperator`, `finitePartitionFun_eq_hsIntegral`, `discreteAreaDeriv_perm_linear`, `discreteAreaDeriv_perm_nonlinear_tendsto`, `covariantDiscreteAreaDeriv_gaugeCovariant` |
| [`KramersWannierDuality.lean`](Papers/arxiv_2507_06555/KramersWannierDuality.lean) | Sec. 5.1, App. C (`KW_duality.pdf`): finite-abelian & $\mathrm{U}(1)$ KW dualities, $\mathbb{Z}_2$ self-duality (2D Ising, 4D gauge, general $(D,p)$), 3D Villain Poisson resummation, massive & massless zero-mean-complement monopole Gaussian, zero-mode non-integrability | `boltzmannFourier`, `gaugedDualPartitionFun`, `finitePartitionFun_eq_gaugedDual`, `u1PartitionFun_eq_dualBdry_zero`, `z2_kw_duality`, `z2_ising_2d_duality`, `z2_gauge_4d_duality`, `poissonResummation_quadratic`, `latticeMonopoleGas_3d_massive`, `latticeMonopoleGas_3d_massless`, `latticeMonopoleGas_3d_zeroMode_not_integrable` |
| [`ContinuumLandau.lean`](Papers/arxiv_2507_06555/ContinuumLandau.lean) | Sec. 3.2–3.3, 5.2, App. A–B: induced metric, Nambu bracket, Maxwell & BF actions, Stückelberg gauging, functional area derivatives, Wilson-cone composite sign repair, isotropic frame averaging, critical dimensions | `inducedMetric`, `nambuBracket`, `maxwellAction`, `bfAction`, `exp_lagrangeMultiplierAction_shift`, `chainAreaDeriv_chainPairing`, `covChainAreaDeriv_gaugeTransform`, `wilsonConeFactor`, `wilsonConeFactor_gaugeTransform`, `isotropicPlaneKinetic_eq`, `upperCriticalDim`, `hausdorff_random_surface_scaling` |
| [`PhasesAndDefects.lean`](Papers/arxiv_2507_06555/PhasesAndDefects.lean) | Sec. 4.1–4.4 (`vortex.pdf`, `defect.pdf`, `monopole.pdf`): strong-coupling area law, quartic phase dichotomy, $p + 2 < D$ IR threshold, BF kinetic positivity repair, $\mathrm{U}(1)$/$\mathbb{Z}_N$ defects & $N^{1/(p+1)}$ scaling, CMW monopole-gas gap | `areaLawProfile_solves_ode`, `noncompact_ir_integrable_iff`, `bf_kinetic_elim_pos`, `u1VortexEnergy_eulerLagrange_integral`, `znDefectODE_volumeCoord`, `znDefectODE_scale_elim`, `monopoleGas_fugacity_resummation`, `monopoleQuadraticMassPos` |
| [`DualityWeb.lean`](Papers/arxiv_2507_06555/DualityWeb.lean) | Fig. 1 (duality web), Sec. 3.1–3.2, 4.1, 5.2, App. C–D: $\mathrm{U}(1)$ & gauged HS integrals, $\mathbb{Z}_2$ 4-corner duality web, exponential-volume weights, transverse plaquette cancellation, Neumann resolvent, spherical contraction `p(z) = 1`, Schwartz Poisson summation | `u1PartitionFun_eq_hsIntegral`, `gaugedDualPartitionFun_eq_hsIntegral`, `kw_hs_duality_web_z2`, `transversePlaquettePair_linear_cancel`, `expVolumeWeight_plaquette_mul_star`, `resolvent_neumann_truncation`, `sphericalProjectionNormSq_eq_one`, `schwartz_poissonSummation_eq` |
| [`GeneralDualityWeb.lean`](Papers/arxiv_2507_06555/GeneralDualityWeb.lean) | Fig. 1, Sec. 3.2, 5.2, App. D: multi-mode HS duality & general finite abelian 4-corner KW/HS duality square, `ZMod 3` non-vacuity witness, nonlinear $a \to 0$ transverse-plaquette 1st/2nd-order scaling limits | `realGroupFourier_cos_expansion`, `multiHsPartitionFun`, `gaugedMultiHsPartitionFun`, `kw_hs_duality_web`, `kw_hs_duality_web_zmod3_nonvacuous`, `transversePlaquettePair_nonlinear_firstOrder_tendsto`, `transversePlaquettePair_nonlinear_secondOrder_tendsto` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2507_06555/ErrataCounterexamples.lean) | Verified counterexamples & witnesses for Eq. (25)/(26), Fig. 2 & lower-dim branching, finite-`a` nonlinear area derivs, compiled Eq. (94) BF sign, Sec. 4.3 scaling, Eq. (135) factor 2, Eq. (170) Wilson-cone sign, and App. C Eq. (205) | `surfaceOperator_not_unweighted_selfAdjoint`, `disconnected_sharesLink_asymmetric`, `isNonBranching_figureEight_false`, `two_cubes_vertex_touching_not_selfAvoiding`, `discreteAreaDeriv_perm_nonlinear_counterexample`, `transversePlaquettePair_nonlinear_counterexample`, `wilsonConeFactor_paper_sign_witness`, `bf_kinetic_paper_sign_negative_sphere`, `znDefectODE_paper_scaling_no_factor`, `monopoleGas_paper_factor_two_witness`, `coulombPairKernel_eq` |

## Formalization Notes

This section records the statement discrepancies and technical modeling details identified when
formalizing Kiyoharu Kawana, *"Landau theory for lattice higher gauge theory and Kramers-Wannier duality"*,
`arXiv:2507.06555v1` (`arXiv_ver1.tex`), together with the verified counterexamples (under standard
Lean axioms) in [`ErrataCounterexamples.lean`](Papers/arxiv_2507_06555/ErrataCounterexamples.lean)
and the corresponding sharp repaired theorems.

### 1. Self-Adjointness of $\hat{H}$ and Disconnected-Surface Symmetry (Section 3.1, Eqs. (25)–(26))

- **Source location**: `arXiv_ver1.tex:636–649` (labels `self adjointness` and following equation, compiled Eqs. (25)–(26)).
- **Source claim**: Eqs. (25)–(26) assert that the surface kinetic operator $\hat{H}$ satisfies
  $\hat{H}^\dagger = \hat{H}$ on unweighted $\ell^2(\Gamma_p)$ by replacing the prefactor
  $\frac{1}{2(D-p)|C_p|}$ with $\frac{1}{2(D-p)|C_p'|}$ (where $C_p' = C_p + \mathrm{P}_p$)
  and assuming the link-sharing condition $C_p \cap \mathrm{P}_p \neq \emptyset$ is symmetric
  under $(C_p, \mathrm{P}_p) \mapsto (C_p', \mathrm{P}_p^{-1})$.
- **Discrepancy**: Two independent obstructions prevent unweighted self-adjointness of $\hat{H}$:
  1. *Surface-weight mismatch ($|C_p| \neq |C_p'|$)*: For adjacent surfaces $C_1$ and
     $C_2 = C_1 + \mathrm{P}_p \in \Gamma_p$, their $p$-link counts $|C_1|$ and $|C_2|$ generally
     differ, yielding asymmetric matrix entries
     $H_{C_1, C_2} = \frac{1}{2(D-p)|C_1|} \neq \frac{1}{2(D-p)|C_2|} = H_{C_2, C_1}$.
  2. *Disconnected-surface link asymmetry*: When $C_1 = Q - P$ is a union of two disjoint
     plaquettes and $C_2 = Q = C_1 + P \in \Gamma_p$, $C_1$ shares links with $P$ so
     $H_{C_1, C_2} \neq 0$, whereas $C_2$ shares no links with $P^{-1}$ so $H_{C_2, C_1} = 0$.
- **Verified counterexamples**:
  - `Papers.arxiv_2507_06555.surfaceOperator_not_unweighted_selfAdjoint` constructs an explicit
    $(D = 2, L = 3, p = 1)$ witness with $|C_1| = 4$, $|C_2| = 6$,
    `surfaceOperatorMatrix 2 3 1 C₁ C₂ = 1 / 8`, and `surfaceOperatorMatrix 2 3 1 C₂ C₁ = 1 / 12`.
  - `Papers.arxiv_2507_06555.disconnected_sharesLink_asymmetric` constructs an explicit
    $(D = 2, L = 4, p = 1)$ disconnected-surface witness satisfying `SharesLink C₁.1 P` and
    `C₁.1 + P.toChain = C₂.1`, while `¬ SharesLink C₂.1 P.rev` and
    `surfaceOperatorMatrix 2 4 1 C₁ C₂ ≠ 0 = surfaceOperatorMatrix 2 4 1 C₂ C₁`.
  - Related Figure 2 (`lattice.pdf`, `arXiv_ver1.tex:246–264`) self-intersection checks:
    `Papers.arxiv_2507_06555.isNonBranching_figureEight_false` confirms in $(D = 2, L = 4, p = 1)$
    that `IsNonBranching` rejects two diagonally adjacent plaquettes sharing a $0$-link vertex, and
    `Papers.arxiv_2507_06555.two_cubes_vertex_touching_not_selfAvoiding` exhibits two vertex-touching
    cubes in $(D = 3, L = 4, p = 2)$ that satisfy the codimension-1 `(p-1)`-cell degree bound `≤ 2`
    everywhere yet fail `IsNonBranching` (and `IsSelfAvoidingSurface`) at their shared `0`-cell
    via the lower-dimensional `q < p` link-connectivity condition (`LinkAdj`).
- **Sharp repairs**:
  - `Papers.arxiv_2507_06555.isHermitian_surfaceSymMatrix`: proves strict Hermiticity of the
    symmetrized matrix $\hat{H}_{\mathrm{sym}} = \frac{1}{2}(\hat{H} + \hat{H}^\dagger)$, which
    preserves the quadratic Wilson identity (`wilsonAction_eq_surfaceSymQuadratic`) and positive
    definiteness under the diagonal shift $k_0 > |\mathrm{OPlaq}|$
    (`posDef_shiftAdd_surfaceMatrix`).
  - `Papers.arxiv_2507_06555.surfaceWeightedInner_symAdjSurfaceOperator`: proves exact
    self-adjointness of `symAdjSurfaceOperator` (using symmetric adjacency
    `SharesLink C₁ P ∨ SharesLink C₂ P.rev`) with respect to the $|C_p|$-weighted inner product
    `surfaceWeightedInner`.

### 2. Villain/BF Effective Kinetic Sign (Section 4.2, compiled Eq. (94))

- **Source location**: `arXiv_ver1.tex:1384–1387` (compiled Eq. (94), also referenced by internal label order).
- **Source claim**: Eliminating the auxiliary $p$-form $f_p$ in the $\mathbb{Z}_N$ Villain-type
  effective action produces the dualized kinetic term
  $$+\frac{N^2 (-1)^{D - p}}{8\pi^2 \lambda_2} \int_{\Sigma_D} dB_{D-p-1} \wedge \star dB_{D-p-1}.$$
- **Discrepancy**: Whenever $D - p$ is odd, $(-1)^{D - p} = -1$, giving a negative-definite
  kinetic term for $dB_{D-p-1} \neq 0$. Expanding the real part of the complexified Villain/BF
  action at the saddle $f_p / N = A_p + i c \star dB_{D-p-1}$ actually combines $(-1)$ from
  $i^2$ (canceling the relative minus sign in $-\frac{\lambda_2}{2} \int \Delta_I \wedge \star \Delta_I$)
  with two factors of $(-1)^{q+1}$ (where $q = D - p - 1$) from Hodge duality and integration by
  parts, so $((-1)^{q+1})^2 = +1$ independently of $D$ and $p$.
- **Verified counterexamples**:
  - `Papers.arxiv_2507_06555.bf_kinetic_paper_sign_negative` shows that for any compact oriented
    boundaryless Riemannian manifold with `Odd (D - p)` and `dB ≠ 0`, the paper's kinetic term is
    strictly negative while `(villainAuxAction ...).re` is strictly positive.
  - `Papers.arxiv_2507_06555.bf_kinetic_paper_sign_negative_sphere` gives a concrete non-vacuity
    witness on $S^2$ ($D = 2, p = 1, q = 0$) via the coordinate $0$-form $B(x) = x_0$.
- **Sharp repair**:
  - `Papers.arxiv_2507_06555.bf_kinetic_elim_pos` proves that for all $(D, p, q)$ with
    $p + (q + 1) = D$, eliminating $f_p$ gives
    `+(N^2 / (8π^2 λ₂)) ∫ dB ∧ ⋆ dB ≥ 0` (strictly positive iff `dB ≠ 0`).

### 3. $\mathbb{Z}_N$ Topological Defect ODE Scaling Exponent (Section 4.3)

- **Source location**: `arXiv_ver1.tex:1731` (see compiled Eqs. (122)–(124), lines 1715–1726).
- **Source claim**: In the dimensionless $\mathbb{Z}_N$ defect equation
  $\frac{1}{y^p}\frac{d}{dy}\left(\frac{1}{y^p}\frac{df}{dy}\right) - \bar{\lambda} N \sin(N f) = 0$,
  the $N$ dependence is claimed to be eliminated by $N f \to f$ and $N^{1/p} y \to y$.
- **Discrepancy**: Each differential operator $y^{-p}\frac{d}{dy}$ scales by $\alpha^{p+1}$ under
  $y = \alpha \tilde{y}$, so the second-order operator scales by $\alpha^{2(p+1)}$ rather than
  $\alpha^{2p}$ (and $N^{1/p}$ is moreover undefined at $p = 0$). Matching $N \alpha^{2(p+1)} = N^{-1}$
  against the potential derivative $N \sin(N f)$ requires $\alpha = N^{-1/(p+1)}$, i.e., $N^{1/(p+1)} y \to y$.
- **Verified counterexamples**:
  - `Papers.arxiv_2507_06555.znDefectODE_paper_scaling_counterexample` exhibits the explicit point
    mismatch at $p = 1, N = 2, \bar{\lambda} = 1, f = \mathrm{id}, y = 1$ ($-1 - \sin 1 \neq -4 - \sin 1$).
  - `Papers.arxiv_2507_06555.znDefectODE_paper_scaling_no_factor` rules out any constant
    rescaling multiplier $c \in \mathbb{R}$ for the $N^{1/p}$ substitution.
- **Sharp repair**:
  - `Papers.arxiv_2507_06555.znDefectODE_scale_elim` proves for all $p \in \mathbb{N}$ (including
    $p = 0$) and $N > 0$ that $g(y) = N f(N^{-1/(p+1)} y)$ satisfies
    `znDefectODE p (znCosPotentialDeriv 1 lam) g y = (N : ℝ)⁻¹ * znDefectODE p (znCosPotentialDeriv N lam) f (N ^ (-1 / (p + 1)) * y)`.

### 4. Monopole-Gas Fugacity Factor of $2$ (Section 4.4, compiled Eqs. (134)–(135))

- **Source location**: `arXiv_ver1.tex:1843–1846, 1851` (compiled Eqs. (134)–(135)).
- **Source claim**: Compiled Eq. (134) evaluates
  $$\sum_{N=0}^{\infty}\frac{(\xi/2)^N}{N!}\left(\prod_{k=1}^N\sum_{q_k\in \pm 1}\int d^D x_k\right) e^{i q_k \varphi(x_k)} = \sum_{N=0}^{\infty}\frac{\xi^N}{N!}\left(\int d^D x \, 2\cos(\varphi(x))\right)^N = \exp\left[2\xi \int_{\Sigma_D}\cos(\varphi(x))\star 1\right],$$
  while the subsequent action Eq. (135) omits the factor of $2$ and writes $-\xi\cos(\varphi)\star 1$.
- **Discrepancy**: Because $\sum_{q \in \{-1, 1\}} e^{i q \varphi} = 2\cos\varphi$, the factor $2^N$
  cancels the $1/2^N$ inside $(\xi/2)^N$ once rather than persisting in the exponent; the
  intermediate expression $\frac{\xi^N}{N!} (2 \int \cos\varphi)^N$ counts the factor of $2$ twice.
  Thus the fugacity series equals $\exp\left(\xi \int \cos\varphi\right)$, reconciling it with Eq. (135).
- **Verified counterexamples**:
  - `Papers.arxiv_2507_06555.monopoleGas_paper_factor_two_mismatch` proves
    $\exp(\xi \int \cos\varphi) \neq \exp(2\xi \int \cos\varphi)$ whenever $\xi \neq 0$ and
    $\int \cos\varphi \neq 0$.
  - `Papers.arxiv_2507_06555.monopoleGas_paper_factor_two_witness` instantiates this on
    `volume.restrict (Set.Icc (0 : ℝ) 1)` at $\xi = 1, \varphi = 0$ ($\exp 1 \neq \exp 2$).
- **Sharp repair**:
  - `Papers.arxiv_2507_06555.monopoleGas_fugacity_resummation` proves exact `HasSum` convergence
    to `Complex.exp ((ξ : ℂ) * ∫ x, Real.cos (φ x) ∂μ)` for every finite measure space.

### 5. Wilson-Cone Composite Gauge-Invariance Sign (Section 5.2, compiled Eqs. (169)–(170))

- **Source location**: `arXiv_ver1.tex:2190, 2197, 2201` (compiled Eqs. (169)–(170)).
- **Source claim**: Under the $(D-p-2)$-form gauge transformation
  $\phi[C] \mapsto e^{+i \int_C \Lambda} \phi[C]$ (Eq. (169)) paired with $A \mapsto A + d\Lambda$,
  Eq. (170) writes the gauge-invariant Wilson-cone composite in the potential $U$ as
  $e^{+i \int_M A} \phi[\partial M]$.
- **Discrepancy**: By Stokes' theorem $\int_M d\Lambda = \int_{\partial M} \Lambda$, transforming
  $A \mapsto A + d\Lambda$ multiplies $e^{+i \int_M A}$ by $e^{+i \int_{\partial M} \Lambda}$, which
  doubles rather than cancels the phase $e^{+i \int_{\partial M} \Lambda}$ from $\phi[\partial M]$,
  leaving an uncancelled factor $e^{2i \int_{\partial M} \Lambda}$. Replacing $+i$ by $-i$ in the
  surface exponential ($e^{-i \int_M A} \phi[\partial M]$) cancels the boundary phase exactly.
- **Verified counterexamples**:
  - `Papers.arxiv_2507_06555.wilsonConeFactorPaperSign_gaugeTransform` proves that for arbitrary
    $(M, q, A, \Lambda, M_{\mathrm{chain}}, \Psi)$, the paper's `+I` composite satisfies
    `wilsonConeFactorPaperSign (A + dΛ) (e^{i ∫ Λ} Ψ) = exp(2 * I * ∫_{∂M} Λ) * wilsonConeFactorPaperSign A Ψ`.
  - `Papers.arxiv_2507_06555.wilsonConeFactor_paper_sign_witness` constructs an explicit smooth
    1-chain witness on $M = \mathbb{R}$ ($q = 0$, $\gamma(t) = \frac{\pi}{2} t$, $\Lambda = x$) where
    `wilsonConeFactor` is invariant (`1 = 1`) while `wilsonConeFactorPaperSign` flips sign (`-1 ≠ 1`).
- **Sharp repair**:
  - `Papers.arxiv_2507_06555.wilsonConeFactor` uses `exp (-I * ∫_M A) * Ψ[∂M]`, and
    `Papers.arxiv_2507_06555.wilsonConeFactor_gaugeTransform` proves exact gauge invariance under
    `A ↦ A + dΛ` and `Ψ[C] ↦ exp (+I * ∫_C Λ) Ψ[C]`.

### 6. 3D Monopole-Gas Coulomb Pair Prefactor (Appendix C, compiled Eq. (205))

- **Source location**: `arXiv_ver1.tex:2593–2605` (compiled Eqs. (203), (205)).
- **Source claim**: Starting from $\exp\left(\frac{\beta}{2} \sum_{\hat{i}} n_{\hat{i}} \Box^{-1} n_{\hat{i}}\right)$
  with the 3D Green's function $\Box^{-1} = -\frac{1}{4\pi|x|}$ (line 2602), compiled Eq. (205) writes the
  distinct-pair Coulomb exponent as $-\frac{\pi\beta}{4} \sum_{i < j} \frac{q_i q_j}{|x_i - x_j|}$.
- **Discrepancy**: Doubling the $i < j$ pair sum against $\frac{\beta}{2} \cdot \left(-\frac{1}{4\pi r}\right)$
  places $\pi$ in the denominator rather than the numerator:
  $\frac{\beta}{2} \cdot 2 \cdot \frac{1}{4\pi r} = \frac{\beta}{4\pi r} \neq \frac{\pi\beta}{4r}$.
- **Verified proof & separation**:
  - `Papers.arxiv_2507_06555.coulombPairKernel_eq` proves both the exact coefficient identity
    `(β / 2) * (2 * (1 / (4 * Real.pi * r))) = β / (4 * Real.pi * r)` and its inequality with
    `Real.pi * β / (4 * r)` whenever `β ≠ 0` and `r ≠ 0`.

### Standing Regularizations and Modeling Notes

- **Periodic lattice size & non-branching surfaces**: Finite lattice sums and Hubbard–Stratonovich
  Gaussian integrals are formulated on the periodic hypercubic lattice
  $\Lambda_D(L) = (\mathbb{Z}/L\mathbb{Z})^D$ with $2 \le L$ or $3 \le L$ where required for
  plaquette/coface non-overlap, and diagonal shift $k_0 > |\mathrm{OPlaq}|$ ensuring strict positive
  definiteness of $k_0 I \pm \hat{H}_{\mathrm{sym}}$ and $k_0 I \pm \hat{H}_{M,\mathrm{sym}}$.
  `IsNonBranching` enforces both the codimension-1 `(p-1)`-cell degree bound `≤ 2` and the
  lower-dimensional `q < p` `LinkAdj` connectivity condition for `p ≥ 2` (`two_cubes_vertex_touching_not_selfAvoiding`
  shows why the `q < p` condition is essential).
- **Discrete area derivatives (finite `a` vs. `a → 0` scaling limit)**: At finite lattice spacing
  `a ≠ 0`, exact permutation antisymmetry (`discreteAreaDeriv_perm_linear`) and exact opposite-side
  transverse-plaquette cancellation (`transversePlaquettePair_linear_cancel`) require additive
  functionals `ψ : (HypercubicCell D L p → ℤ) →+ ℂ` (as witnessed by the finite-`a = 1` quadratic
  counterexamples `discreteAreaDeriv_perm_nonlinear_counterexample` and
  `transversePlaquettePair_nonlinear_counterexample`). For arbitrary $C^1$ / $C^2$ nonlinear
  functionals `f (x₀ + a^(p+1) * Φ C)`, the exact paper scaling limits as `a → 0` are proved in
  `discreteAreaDeriv_perm_nonlinear_tendsto` (`HubbardStratonovich.lean`),
  `transversePlaquettePair_nonlinear_firstOrder_tendsto`, and
  `transversePlaquettePair_nonlinear_secondOrder_tendsto` (`GeneralDualityWeb.lean`).
- **3D finite-torus lattice Laplacian (massive & massless)**: Because the massless 3D periodic
  lattice Laplacian `(-Δ_lat)` has a 1-dimensional constant zero mode (`latticeLaplacian_ker_eq_const`),
  the naive unregularized full-space integral diverges (`latticeMonopoleGas_3d_zeroMode_not_integrable`).
  Both the massive regulator `m ≠ 0` (`latticeMonopoleGas_3d_massive`) and the exact massless
  integral restricted to the orthogonal complement `zeroMeanSubspace` of constant modes
  (`latticeMonopoleGas_3d_massless`, `latticeMonopoleGas_3d_massless_canonical`, projecting `n`
  onto `zeroMeanSubspace`—which preserves `n` identically on the neutral sector `∑ i, n i = 0`)
  are formalized in `KramersWannierDuality.lean`.
- **General finite abelian 4-corner duality web**: In addition to the single-mode `G = ZMod 2`
  square `kw_hs_duality_web_z2` (`DualityWeb.lean`), `GeneralDualityWeb.lean` proves the general
  four-corner commuting KW/HS duality square `kw_hs_duality_web` for arbitrary finite abelian
  groups `[AddCommGroup G] [Fintype G]` and even actions `F` with `(boltzmannFourier β F χ).re > 0`,
  along with a non-`ZMod 2` witness `kw_hs_duality_web_zmod3_nonvacuous` at `G = ZMod 3`.
- **Heuristic path-integral expressions**: Formal functional measures $\int \mathcal{D}\phi$,
  renormalization-group flow remarks in Section 5.2, and numerical plots `global_vortex.pdf` /
  `plot_defect.pdf` are represented via their underlying exact finite-dimensional lattice integral
  identities, variational Euler–Lagrange equations, differential-form actions, and scaling relations.
