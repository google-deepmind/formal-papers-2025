# Formalization of *Optimizing Mixed Quantum Channels via Projected Gradient Dynamics*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Optimizing Mixed Quantum Channels via Projected Gradient Dynamics*
- **Author(s)**: Matthew M. Lin, Bing-Ze Lu
- **Copyright**: Copyright © 2025 Matthew M. Lin, Bing-Ze Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.21830v1 (`arXiv:2506.21830v1`); DOI: https://doi.org/10.1007/s11128-025-04995-0; arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All compiled mathematical definitions, gradient identities, projected gradient flows, Algorithm 1 rank-dropping restarts, monotonicity and equilibrium theorems, Sommese–Wampler parameter continuation and real Zariski density results, Lyapunov and Kurdyka–Łojasiewicz convergence results, channel density preservation, qubit depolarizing channel identities, quantum fidelity bounds, Choi matrix representation equivalence, and multi-pair descent monotonicity from `arXiv:2506.21830v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with explicit Hermiticity, feasibility, LaSalle, and parameter-space dimension hypotheses where repaired. Five mathematical discrepancies in the compiled preprint—each accompanied by a verified counterexample on intended-domain objects and a sharp repaired theorem—are documented in [Formalization Notes](#formalization-notes).
- **Out of formal scope**: Empirical MATLAB (`ode15s`) trajectories, random-seed simulations, and plot statistics (`Figures 1–5` of Section 4) are numerical experiments and are not executed or formalized; the mathematical channel models and multi-pair optimization properties underlying Examples 1–2 are formalized in [`ChannelModels.lean`](Papers/arxiv_2506_21830/ChannelModels.lean).

## Module Structure

- [`Papers/arxiv_2506_21830.lean`](Papers/arxiv_2506_21830/): Root entry module exporting all paper modules.
- [`Defs.lean`](Papers/arxiv_2506_21830/Defs.lean): Real Frobenius inner product, skew-Hermitian projection, mixed-unitary channels, channel objectives (`channelObj`, `multiChannelObj`, `unitarySurrogateObj`), gradient formulas (`paperGradU`, `paperGradP`), and the projected gradient flow (`flowField`, `IsDescentFlowSolution`, `IsEquilibrium`) on `Convexity.StdSimplex` and `Matrix.unitaryGroup`.
- [`GradientFormula.lean`](Papers/arxiv_2506_21830/GradientFormula.lean): Wirtinger calculus (`TauCeti.wirtingerDeriv`, `TauCeti.conjWirtingerDeriv`) for `unitarySurrogateObj`, unconstrained `channelObj` Fréchet derivatives (`trueGradU`, `trueGradP`), counterexamples to the literal unconstrained and non-Hermitian gradient statements, Riemannian projection agreement, steepest descent characterization, and curve chain rule.
- [`MonotonicityAndEquilibria.lean`](Papers/arxiv_2506_21830/MonotonicityAndEquilibria.lean): Sum-to-constant and unitary-group flow invariants, global forward existence and uniqueness (`existsUnique_globalForward_flow`), Algorithm 1 finite rank-dropping restarts (`algorithm1_terminates`), dissipation identity, objective monotonicity (`channelObj_antitone_along_flow`), equilibrium characterization (`channelObj_deriv_eq_zero_iff_flowField_eq_zero`), and a counterexample to the intermediate simplex Cauchy–Schwarz step.
- [`ParameterContinuation.lean`](Papers/arxiv_2506_21830/ParameterContinuation.lean): Sommese–Wampler parameter continuation (`parameterContinuation_isolated`) built on Mumford's complex Euclidean density theorem (`PaperLib.AlgebraicGeometry.Variety.ComplexEuclideanDensity`), a counterexample to the literal `n - 1` exceptional-set dimension bound, Zariski density of `ℝ^m` in `ℂ^m`, and real regular root-count non-constancy.
- [`LyapunovAndGauge.lean`](Papers/arxiv_2506_21830/LyapunovAndGauge.lean): Concrete 2D spiral counterexample to the literal Lyapunov lemma (`exists_counterexample_literal_mainasymp`), repaired LaSalle convergence theorem (`asymptotic_convergence_of_lyapunov_isolated`), and `U(1)^r` phase-rotation gauge non-isolation of equilibria (`not_isolated_equilibria_flow`, witnessed on maximally mixed states by `exists_feasible_equilibrium_gaugeOrbit`).
- [`SemialgebraicEmbedding.lean`](Papers/arxiv_2506_21830/SemialgebraicEmbedding.lean): Euclidean coordinate identification `stateToE` / `eToState`, polynomial lifting and semialgebraicity of the invariant manifold `{∑ p_k = c} × U(n)^r`, local subdifferential Kurdyka–Łojasiewicz property (`hasLocalSubdiffKLAt_φ_E`), limiting subdifferential inclusion (`neg_flowField_mem_limitingSubdiff_phiE`), and limit-point equilibrium identification.
- [`AsymptoticConvergence.lean`](Papers/arxiv_2506_21830/AsymptoticConvergence.lean): Deterministic global Kurdyka–Łojasiewicz convergence for every projected gradient trajectory with an `ω`-limit point (`tendsto_omegaLimitPoint_of_isDescentFlowSolution`), every simplex-feasible flow (`tendsto_equilibrium_of_feasible_simplex`), and Algorithm 1 (`algorithm1_converges_to_equilibrium`).
- [`ChannelModels.lean`](Papers/arxiv_2506_21830/ChannelModels.lean): Density-matrix preservation, qubit depolarizing channel on `TauCeti.pauli` (`depolarizingChannel`, `Example 2`), quantum fidelity (`channelFidelity_self_eq_one`, `channelFidelity_unitary_conj`, `channelFidelity_le_mul_trace`), Choi matrix equivalence via `Matrix.vec` (`choiMatrix_eq_iff_channel_eq`), and multi-pair projected gradient flow invariants and monotonicity.
- [`PaperLib/AlgebraicGeometry/Variety/ComplexEuclideanDensity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/Variety/ComplexEuclideanDensity.lean): Paper-independent algebraic-geometry prerequisite proving Euclidean closedness of complex Zariski zero loci, Mumford's Euclidean density theorem for Zariski-open subsets of irreducible varieties over `ℂ`, coincidence of Euclidean and Zariski closures for complex constructible sets, and real nodal-cubic sharpness witnesses.

## Formalization Notes

### Statement and Proof Discrepancies (`arXiv:2506.21830v1`)

This note records mathematical discrepancies between the compiled source preprint
(`arXiv:2506.21830v1`) and what holds under standard mathematical definitions, together with
Lean 4 counterexamples on intended-domain objects and the repaired statements formalized in this
repository.

1. **Off-unitary gradient term and unstated Hermiticity in Theorem 2.1 (Eq. (2.2), Eq. (2.3))**
   - *Source statement*: Theorem 2.1 writes the partial derivatives of
     `f(p, U₁, ..., U_r) = (1 / 2) ‖σ - ∑ k, p_k U_k ρ U_k^*‖_F^2` with respect to `U_k^\mathfrak{R}`
     and `U_k^\mathfrak{I}` as `2 Re(p_k (𝒜_k - σ) U_k ρ)` and `2 Im(p_k (𝒜_k - σ) U_k ρ)`, without
     requiring `ρ` and `σ` to be Hermitian and by substituting the unitary identity Eq. (2.3)
     (which replaces `‖U_k ρ U_k^*‖_F^2` with `‖ρ‖_F^2`) before differentiating in the ambient space
     `ℂ^{n×n}`.
   - *Discrepancy & counterexample*: In the ambient Euclidean space `ℂ^{n×n}`, the true unconstrained
     `U_k`-gradient carries the additional cubic term `2 p_k^2 U_k ρ (U_k)^* U_k ρ` (which equals
     `2 p_k^2 U_k ρ^2` at unitary `U_k`), and even for `unitarySurrogateObj` the Wirtinger formula
     relies on Hermiticity of `ρ` and `σ`. For `n = 1, r = 1, ρ = 1, σ = 1, p = ![1], U = ![1]`
     (both `ρ, σ` density matrices), `Papers.arxiv_2506_21830.exists_counterexample_literal_thm_gradient`
     shows that the ambient directional derivative along `1` is `0`, whereas `paperGradU` evaluates to
     `-2`. Likewise, for non-Hermitian `ρ = i · 1`,
     `Papers.arxiv_2506_21830.exists_counterexample_nonHermitian_gradU` shows `paperGradU` differs
     from the Fréchet gradient of `unitarySurrogateObj`.
   - *Repaired formalization*: `hasFDerivAt_unitarySurrogateObj`, `wirtingerDeriv_unitarySurrogateObj_apply`,
     and `conjWirtingerDeriv_unitarySurrogateObj_apply` establish Eq. (2.2) for the
     unitary surrogate `unitarySurrogateObj` under `ρ.IsHermitian` and `σ.IsHermitian`;
     `hasFDerivAt_channelObj_U` establishes the exact ambient gradient `trueGradU`; and
     `skewPart_trueGradU_eq_paperGradU` proves that on `Matrix.unitaryGroup (Fin n) ℂ` with
     Hermitian `ρ, σ`, the Riemannian tangent projection `skewPart (U_k^* ·)` annihilates the extra
     term `2 p_k^2 ρ^2`, so the projected flow Eq. (2.11) is unaffected.

2. **Sign/Cauchy–Schwarz reversal and gradient deduction in the proof of Theorem 3.1 and Corollary 3.2 (Eq. (3.2))**
   - *Source statement*: Eq. (3.2) drops the leading minus sign on `∂f/∂p_k` in its first line
     and asserts `-(∑ ‖∂f/∂p_ℓ‖^2 - (1 / r) (∑ ∂f/∂p_ℓ)^2) ≤ -(1 - 1 / r) ∑ ‖∂f/∂p_ℓ‖^2` in its
     final line, which reverses the Cauchy–Schwarz inequality `(∑ g_ℓ)^2 ≤ r ∑ g_ℓ^2`. In the
     proof of Corollary 3.2, vanishing of `∑ k, (∂f/∂p_k)(dp_k/dt)` is used to deduce
     `∂f/∂p_ℓ = 0` for all `ℓ`.
   - *Discrepancy & counterexample*: For any `r ≥ 2` and equal nonzero partial gradients `g = ![1, ..., 1]`,
     the simplex flow vector `dp_k/dt = -g_k + (1/r) ∑ g_ℓ` vanishes identically while `g_k ≠ 0` and
     the reversed inequality fails (`0 ≤ -(1 - 1/2) · 2 = -1`). In
     `Papers.arxiv_2506_21830.exists_counterexample_coral_proof_p`, this is realized explicitly on
     density matrices `ρ = diag(1, 0)`, `σ = diag(0, 1)`, `p = ![1/2, 1/2]`, `U = ![1, 1]`, giving a
     feasible equilibrium with `paperGradP ρ σ p U = ![1, 1]`.
   - *Repaired formalization*: `sum_paperGradP_mul_flowFieldP` proves the exact identity
     `∑ k, paperGradP ρ σ p U k * flowFieldP ρ σ p U k = -∑ k, (flowFieldP ρ σ p U k) ^ 2 ≤ 0`,
     yielding both Theorem 3.1 (`channelObj_antitone_along_flow`) and Corollary 3.2
     (`channelObj_deriv_eq_zero_iff_flowField_eq_zero`).

3. **Missing LaSalle `ω`-limit hypothesis in Lemma 3.3**
   - *Source statement*: Lemma 3.3 assumes `(dφ/dt)|_{tHat} = 0 ↔ (dx/dt)|_{tHat} = 0`
     at a time `tHat` along the trajectory `x(t)` (together with `dφ/dt ≤ 0`, compact trajectory, and
     isolated equilibria), while the proof evaluates `⟨∇φ(x̂), h(x̂)⟩ = 0` at an
     `ω`-limit point `x̂` and treats `ω`-limit points in `ℝ^n` as endpoints of a
     1-dimensional interval `[x̂₁, x̂₂]`.
   - *Discrepancy & counterexample*: Without a LaSalle/invariance hypothesis relating `⟨∇φ(y), h(y)⟩ = 0`
     to `h(y) = 0` on `ω`-limit points (even if `dφ/dt = 0 ↔ dx/dt = 0` holds at every `tHat ≥ 0`
     along the trajectory), `x(t)` can approach a periodic orbit avoiding all equilibria.
     `Papers.arxiv_2506_21830.exists_counterexample_literal_mainasymp` constructs a `C¹` radial-angular
     flow `x(t) = r(t) (cos t, sin t)` on `ℝ²` (`r(t) = (1 - (1/2) e^{-2t})^{-1/2}`, Lyapunov function
     `φ(y) = (‖y‖² - 1)² ≥ 0`, isolated equilibrium set `{0}`, compact trajectory closure, and strict
     descent `φ'(x(t))(h(x(t))) < 0` for all `t ≥ 0`) that spirals onto the unit circle and does not
     converge.
   - *Repaired formalization*: `asymptotic_convergence_of_lyapunov_isolated` adds the LaSalle
     condition `∀ y ∈ ODE.omegaLimitSet x, φ' y (h y) = 0 → h y = 0` and proves convergence via
     Barbalat-style uniform-continuity convergence (`ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt`)
     and connectedness of `ODE.omegaLimitSet x`.

4. **Exceptional-set dimension `n - 1` vs. `m - 1` in Lemma 3.4**
   - *Source statement*: Item (3) of Lemma 3.4 asserts that for a polynomial system
     `P(z; q)` with state variables `z ∈ ℂ^n` and parameters `q ∈ ℂ^m`, the exceptional locus
     `{q ∈ ℂ^m | 𝒩(q) < 𝒩}` is contained in an affine algebraic set of dimension `n - 1`.
   - *Discrepancy & counterexample*: The exceptional locus lies in the parameter space `ℂ^m`, so its
     maximal Zariski codimension-one bound is `m - 1` rather than `n - 1`. For `n = 1, m = 2`, and
     `P(z; q₀, q₁) = q₀ z - 1`, `Papers.arxiv_2506_21830.exists_counterexample_literal_lem_isolated_dim`
     verifies `𝒩 = 1` on `{q₀ ≠ 0}`, while the exceptional set `{q₀ = 0} ⊆ ℂ²` is isomorphic to `ℂ¹`
     with topological Krull dimension `1 = m - 1 > 0 = n - 1` and cannot be contained in any subset
     of dimension at most `n - 1`.
   - *Repaired formalization*: `parameterContinuation_isolated` proves `topologicalKrullDim Uᶜ < m`
     (hence `≤ m - 1` when `1 ≤ m`).

5. **Non-isolation of equilibria under `U(1)^r` gauge symmetry in the proof strategy of Theorem 3.5**
   - *Source statement*: Theorem 3.5 invokes Lemma 3.4 and Lemma 3.3 (which presupposes isolated
     equilibria) to infer almost-sure convergence of Eq. (2.11).
   - *Discrepancy & counterexample*: Every channel term `U_k ρ U_k^*` and the equilibrium condition
     Eq. (2.11) are strictly invariant under independent phase rotations
     `U_k ↦ exp(i θ_k) U_k` (`gaugeRotate_isEquilibrium_iff`). Whenever `1 ≤ n` and `1 ≤ r`,
     `Papers.arxiv_2506_21830.not_isolated_equilibria_flow` proves that no equilibrium in
     `stdSimplexSet r × U(n)^r` is isolated (and `exists_feasible_equilibrium_gaugeOrbit` realizes this
     explicitly on maximally mixed density matrices `ρ = σ = (n : ℝ)⁻¹ • 1`, `p_k = 1 / r`, `U_k = 1`).
     Moreover, as remarked immediately after Lemma 3.4, real regular solution counts need not remain
     constant on Zariski-dense real parameter subsets (`exists_nonconstant_real_solCount` via `z² - q`).
   - *Repaired formalization*: Instead of isolated equilibria or complex parameter continuation,
     `tendsto_omegaLimitPoint_of_isDescentFlowSolution`, `tendsto_equilibrium_of_feasible_simplex`, and
     `algorithm1_converges_to_equilibrium` prove deterministic convergence for every trajectory (and
     Algorithm 1 restart trajectory) under standard Lean axioms (`propext`, `Classical.choice`,
     `Quot.sound`) via the nonsmooth semialgebraic Kurdyka–Łojasiewicz inequality
     (`PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL`) on the real-algebraic
     manifold `{∑ p_k = c} × U(n)^r`.
