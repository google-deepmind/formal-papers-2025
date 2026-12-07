# Efficient Uncertainty Propagation with Guarantees in Wasserstein Distance

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, and benchmark dynamical-system
properties from Eduardo Figueiredo, Steven Adams, Peyman Mohajerin Esfahani, and Luca Laurenti,
*Efficient Uncertainty Propagation with Guarantees in Wasserstein Distance* (`arXiv:2506.08689v2`).

## Source & Attribution

- **Title**: *Efficient Uncertainty Propagation with Guarantees in Wasserstein Distance*
- **Author(s)**: Eduardo Figueiredo, Steven Adams, Peyman Mohajerin Esfahani, Luca Laurenti
- **Copyright**: Copyright © 2025 Eduardo Figueiredo, Steven Adams, Peyman Mohajerin Esfahani, Luca Laurenti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08689 (`arXiv:2506.08689v2`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Scope

All formalized declarations live inside `namespace Papers.arxiv_2506_08689` and are verified
solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
axiomatized pillars or unproved conjecture hypotheses.

- **Formalized scope** (following the compiled section, theorem, remark, footnote, and equation
  numbering of `arXiv:2506.08689v2`, where Section 2 is *Related Works*):
  - **Sections 3–4 & Appendix A.1 (`Quantization.lean`)**: probability simplex weights
    (`MeasureTheory.IsWeightVec` / `Convexity.StdSimplex`), measurable partitions, finite-moment
    probability distributions (`TauCeti.HasFiniteMoment`), real and extended $\rho$-Wasserstein
    distances (`TauCeti.wassersteinEDist`, `wassersteinDist`, Definition 1 and eq. (1)) and
    their pushforward coupling-infimum integral identities (`wassersteinEDist_map_eq_iInf`,
    `wassersteinDist_map_eq_sInf_integral`, eq. (3)), Wasserstein
    ambiguity balls (`ChanceConstrained.wassersteinAmbiguityBall`), discrete probability
    distributions $\mathcal{D}_N(\mathcal{X})$ (`MeasureTheory.finiteProbMeasure`), quantization
    operators $\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}}$ and quantized pushforward measures
    (Definition 2), transport coupling optimality on Voronoi partitions (Lemma A.1 and
    Proposition 3.1), product-measure hyperrectangle and finite-support formulas (Remark 1), and
    Problem 1 together with its $\theta = 0$ specialization and robust pushforward
    over-approximation (Footnote 3).
  - **Section 5 & Appendix A.2–A.3 (`ErrorBounds.lean`)**: worst-case coupling relaxations
    $S_\theta(\mathbb{T})$, Lagrangian duality relaxation (Proposition A.2), ambiguity-set
    pushforward propagation bounds under global norm linearizations (Theorem 5.1) with global
    Lipschitz and continuous affine specializations (Remark 3 & Footnote 4), zero-ambiguity
    propagation bounds under cellwise local norm linearizations (Subsection 5.1, Theorem 5.2), and
    right-continuity at $\theta = 0$ alongside the two-dimensional $L_\rho$ conservatism-gap
    witness (Subsection 5.2 & Footnote 5).
  - **Section 6 & Appendix A.4–A.5 (`NormApproximation.lean`, `Convergence.lean`)**: coordinatewise
    linear and constant bound-propagation certificates on $L_\rho$ spaces (Subsection 6.1), binary
    $(\alpha_k, 0)$ vs. $(0, \beta_k)$ selection, soundness and global $2^N$-subset optimality of
    repaired Algorithm 1 (plus the analogous $\theta = 0$ binary optimization and eq. (24)
    comparison), worst-case pushforward stability (Subsection 6.2, Lemma 6.1), explicit
    tail-augmented uniform hypercube partitions and quantitative convergence rates on
    $\mathbb{R}^d$ (Theorem 6.2), and normalizing-flow pushforward bounds (Remark 4 & Footnote 7).
  - **Section 7, Figure 4 & Appendix A.6 (`DynamicalSystems.lean`)**: $L_\rho$ product state-noise
    spaces, exact and quantized multi-step state-distribution trajectories matching Figure 4,
    finite-horizon inductive error dynamics (Theorem 7.1(i)), contractive fixed-point and
    asymptotic $\limsup$ / conditional-limit bounds when $\mathcal{L}_f < 1$ (Theorem 7.1(ii)),
    separable additive convolution decoupling (Remark 5), and first-step propagation under
    ambiguous initial and noise distributions (Remark 6).
  - **Example 2, Section 8 & Appendix B (`Benchmarks.lean`, `Experiments.lean`)**: Mathlib
    logistic sigmoid (`Real.sigmoid`) and coordinatewise clamping operators, verification of all
    three norm-linearization coefficient pairs around $c = 5$ in Example 2, formalization of all
    Appendix B benchmark maps (Bounded Linear, Quadruple-Tank, 10D and 3D Neural Network Layers,
    Mountain Car, Dubins Car, and $d \in \{1,2,3,4\}$ clamped diagonal maps) with proofs of their
    Lipschitz constants, global contractions, separable and joint multi-step error convergence,
    non-contractive/expanding witnesses, large-$\theta$ saturation, Theorem 5.1 vs. Theorem 5.2
    $\theta \downarrow 0$ gap witness, and continuous non-atomic joint instantiations on
    $[0, 1]^2$ and $[0, 1]^3$.
  - **Statement discrepancies (`Counterexamples.lean`)**: Counterexamples on canonical
    measure-theoretic and $L_\rho$ normed-space carriers documenting minor formula, exponent,
    algorithmic, and asymptotic-limit discrepancies in `arXiv:2506.08689v2` paired with their
    repaired statements (detailed in `## Formalization Notes`).
- **Empirical evaluations vs. analytical guarantees**: Section 8 and Appendix B report Monte Carlo
  simulations ($5 \times 10^3$ and $5 \times 10^5$ sample runs), empirical plots (Figures 3 and
  5–7), numerical benchmark tables (Tables 1–2), and heuristic location-selection calls to Algorithm 2
  of Adams et al. (2024); all underlying benchmark systems, contraction/Lipschitz bounds, and error
  propagation guarantees are formalized in `Benchmarks.lean` and `Experiments.lean`. (Note also
  that Remark 4 Footnote 7 in `method_discretization.tex:120` applies for globally
  $\mathcal{L}_g$-Lipschitz maps `g`, and Subsection 8.2 in `experiments.tex:49` writes
  $\theta_d = 0.1$ where the preceding sentence specifies ambiguity radius $\theta = 0.1$.)

## Formalization Notes

All theorems in `arXiv:2506.08689v2` hold in their repaired formulations and are formalized under
standard Lean axioms (no compiled main claim is unrepairably false). The following minor statement
and notation discrepancies in `arXiv:2506.08689v2` are accompanied by explicit counterexample
witnesses on canonical carriers and their repaired Lean 4 statements:

1. **Product-measure hyperrectangle index in Remark 1 (`preliminaries.tex:96`)**:
   For $\mathbb{P} = \prod_{m=1}^d \mathbb{P}_m$ under the $L_\rho$ norm on hyperrectangles
   $\mathcal{R}_k = \prod_{m=1}^d r_k^{(m)}$, the displayed formula writes
   $\prod_{j \neq m} \mathbb{P}_j(r_k^{(m)})$ instead of $\prod_{j \neq m} \mathbb{P}_j(r_k^{(j)})$.
   When factors have disjoint coordinate intervals (e.g., $[0, 1] \times [2, 3]$), the literal
   right-hand side vanishes while $\theta_d^2 = 1/4$
   (`Papers.arxiv_2506_08689.productMeasure_hyperrectangle_index_counterexample`); indexing by
   $r_k^{(j)}$ yields the exact identity (`Papers.arxiv_2506_08689.quantizationError_piLp_prod_eq`).
2. **Lipschitz slope exponent in Remark 3 Footnote 4 (`method_error_bounds.tex:27`), Theorem 6.2 proof (`method_discretization.tex:112`, `appendix_proofs.tex:140`), Theorem 7.1 prose (`dynamical_systems.tex:59`), and Section 8 (`experiments.tex:81,89,103`)**:
   These passages write $(\alpha_k, \beta_k) = (\mathcal{L}_f, 0)$ for eq. (9)
   (`\|f(x) - f(c_k)\|^\rho \le \alpha_k \|x - c_k\|^\rho + \beta_k`), which fails when $\rho > 1$
   and $\mathcal{L}_f > 1$ (e.g., $\rho = 2$, $f(x) = 2x$:
   `Papers.arxiv_2506_08689.lipschitz_unpowered_alpha_counterexample`). Taking
   $(\alpha_k, \beta_k) = (\mathcal{L}_f^\rho, 0)$ yields the stated bound
   $\mathcal{L}_f(\theta + \theta_d)$ (`Papers.arxiv_2506_08689.ambiguityBall_pushforward_bound_of_lipschitz`).
3. **Outer $1/\rho$ exponent in eqs. (16)–(17) and marginal ordering in Footnote 5 (`method_error_bounds.tex:76-90`)**:
   Equations (16)–(17) (and line 76) omit the $1/\rho$ exponent on the transport integral/supremum
   (whereas `appendix_proofs.tex:64,114` include `^\rho` on the left-hand side), and Footnote 5
   writes $\tilde{\gamma} = \delta_{(0,\theta_d)\times(\theta_d,\theta_d)} \in S_{\theta_d}(\delta_{(0,\theta_d)})$
   despite its second marginal being $\delta_{(\theta_d,\theta_d)} \neq \delta_{(0,\theta_d)}$.
   Both discrepancies are witnessed in
   `Papers.arxiv_2506_08689.zeroAmbiguity_missing_rpow_counterexample` and
   `Papers.arxiv_2506_08689.worstCaseCoupling_swapped_marginal_counterexample`; restoring the
   $1/\rho$ power and taking $\tilde{\gamma} = \delta_{((\theta_d,\theta_d),(0,\theta_d))}$ yields
   `Papers.arxiv_2506_08689.wassersteinEDist_map_le_iSup_worstCaseCouplingSet`,
   `Papers.arxiv_2506_08689.wassersteinDist_map_le_integral_quantizeCoupling`, and
   `Papers.arxiv_2506_08689.conservatism_gap_2d_witness`.
4. **Voronoi pushforward equality remark in Appendix A.3 (`appendix_proofs.tex:122`)**:
   Line 122 states that for a Voronoi partition, eq. (34) holds with equality by Lemma A.1(ii); for
   non-injective 1-Lipschitz maps such as $f(x) = |x|$ on $\mathbb{R}$, the pushforward Wasserstein
   distance can be strictly smaller than the domain coupling integral
   (`Papers.arxiv_2506_08689.voronoi_pushforward_equality_counterexample`), while Theorem 5.2
   (`Papers.arxiv_2506_08689.zeroAmbiguity_pushforward_bound`) relies only on the upper bound and
   holds unconditionally.
5. **Coordinatewise $L_\rho$ bound propagation in eqs. (20)–(21) (`method_discretization.tex:25-30`)**:
   The $\max(\|\check{A}_k\|^\rho, \|\hat{A}_k\|^\rho)$ and $\max(\|\check{b}_k\|^\rho, \|\hat{b}_k\|^\rho)$
   formulas hold in output dimension $q = 1$
   (`Papers.arxiv_2506_08689.piLp_norm_rpow_le_max_of_sandwich_fin1`) but can underestimate the
   $L_\rho$ norm for $q \ge 2$ when upper and lower bounds have opposite signs
   (`Papers.arxiv_2506_08689.bound_propagation_max_counterexample`). Replacing `max` by the sum
   $\|\check{v}\|_\rho^\rho + \|\hat{v}\|_\rho^\rho$ holds in all dimensions $q$
   (`Papers.arxiv_2506_08689.piLp_norm_rpow_le_sum_of_sandwich`,
   `Papers.arxiv_2506_08689.hasGlobalNormLinearization_of_linearBounds`,
   `Papers.arxiv_2506_08689.hasGlobalNormLinearization_of_constBounds`).
6. **Initial exponent, boundary index, and early termination in Algorithm 1 (`method_discretization.tex:71,76-84`)**:
   Line 4 omits the $1/\rho$ power on $\alpha_{\max}$
   (`Papers.arxiv_2506_08689.alg1InitialBound_lt_worstCasePushforwardDist_witness`), line 8
   accesses $\bar{\alpha}_{\mathrm{sorted}, k+1}$ at $k = |\bm{\mathcal{C}}|$ (requiring zero-padding
   at index $N$), and lines 9–12 break at the first non-decreasing candidate step whereas the
   sequence is non-unimodal (`Papers.arxiv_2506_08689.alg1EarlyBreak_suboptimal_witness`).
   Minimizing $\big(\alpha_{\mathrm{ext}}(k)(\theta + \theta_d)^\rho + b_k\big)^{1/\rho}$ over all
   $k \in \{0, \dots, N\}$ is sound and globally optimal over all $2^N$ binary selections
   (`Papers.arxiv_2506_08689.worstCasePushforwardDist_le_repairedAlg1Bound`,
   `Papers.arxiv_2506_08689.repairedAlg1Bound_eq_sInf_subset`,
   `Papers.arxiv_2506_08689.alg1OptBound`,
   `Papers.arxiv_2506_08689.worstCasePushforwardDist_le_alg1OptBound`,
   `Papers.arxiv_2506_08689.alg1OptBound_eq_sInf_subset`).
7. **Asymptotic $\limsup$ vs. limit existence in Theorem 7.1(ii) (`dynamical_systems.tex:52-53`)**:
   Because time-varying partitions $(\bm{\mathcal{R}}_t, \bm{\mathcal{C}}_t)$ may oscillate inside
   the $\epsilon$-budget, $\mathbb{W}_\rho(\mathbb{P}_{x_t}, \hat{\mathbb{P}}_{x_t})$ need not
   have a limit in $\mathbb{R}$ even when $\mathcal{L}_f < 1$
   (`Papers.arxiv_2506_08689.contractiveDynamics_limit_oscillation_counterexample`). The sharp
   asymptotic bound holds for $\limsup_{t \to \infty}$
   (`Papers.arxiv_2506_08689.dynamicalSystem_limsup_bound`), together with the nonasymptotic
   geometric bound (`Papers.arxiv_2506_08689.dynamicalSystem_lipschitz_nonasymptotic`) and the
   conditional limit bound whenever the limit exists
   (`Papers.arxiv_2506_08689.dynamicalSystem_tendsto_bound`).
8. **Nominal vs. true quantization target in Remark 6 (`dynamical_systems.tex:78`)**:
   Applying $\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}}$ to the unknown true joint law
   $\mathbb{P}_{x_0} \times \mathbb{P}_\omega$ rather than the known nominal joint law
   $\tilde{\mathbb{P}} \times \tilde{\mathbb{T}}$ can violate the nominal Theorem 5.1 bound
   (`Papers.arxiv_2506_08689.ambiguousInitialNoise_trueQuantization_counterexample`,
   `Papers.arxiv_2506_08689.ambiguousInitialNoise_trueQuantization_posRadii_counterexample`).
   Quantizing the nominal joint law $\tilde{\mathbb{P}} \times \tilde{\mathbb{T}}$ yields the
   tractable Theorem 5.1 bound (`Papers.arxiv_2506_08689.ambiguousInitialNoise_firstStep_bound`,
   `Papers.arxiv_2506_08689.ambiguousInitialNoise_firstStep_dist_le`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2506.08689.lean` | Top-level umbrella re-exporting all formalization modules |
| `Papers/arxiv-2506.08689/Quantization.lean` | Sections 3–4 & Appendix A.1: $\rho$-Wasserstein distance, quantization operators, Voronoi optimality, Remark 1, Problem 1 |
| `Papers/arxiv-2506.08689/ErrorBounds.lean` | Section 5 & Appendix A.2–A.3: Proposition A.2 duality, Theorem 5.1, Remark 3, Theorem 5.2, Subsection 5.2 conservatism |
| `Papers/arxiv-2506.08689/NormApproximation.lean` | Subsection 6.1: coordinatewise $L_\rho$ bound propagation, binary choice, repaired Algorithm 1 soundness & subset optimality |
| `Papers/arxiv-2506.08689/Convergence.lean` | Subsection 6.2 & Appendix A.4–A.5: Lemma 6.1 stability, Theorem 6.2 hypercube convergence rate, Remark 4 normalizing flows |
| `Papers/arxiv-2506.08689/DynamicalSystems.lean` | Section 7, Figure 4 & Appendix A.6: multi-step stochastic dynamical systems, Theorem 7.1(i)–(ii), Remarks 5 & 6 |
| `Papers/arxiv-2506.08689/Benchmarks.lean` | Example 2, Figure 2 & Appendix B: `Real.sigmoid` triples at $c = 5$, clamping, benchmark maps/contractions/expansions |
| `Papers/arxiv-2506.08689/Experiments.lean` | Section 8: separable & joint multi-step benchmark convergence, divergence vs. hybrid boundedness, saturation, continuous 2D/3D instantiations |
| `Papers/arxiv-2506.08689/Counterexamples.lean` | Counterexample witnesses on canonical carriers documented in `## Formalization Notes` |
