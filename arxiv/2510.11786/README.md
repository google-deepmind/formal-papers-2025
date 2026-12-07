# Krylov Polynomials and Quantum Query Complexity (`arXiv:2510.11786`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kiran Adhikari, *Krylov Polynomials and Quantum Query Complexity*
(manuscript title: *Quantum State-Aware Query Complexity: Krylov Compression and Polynomial Query
Duality*, `arXiv:2510.11786`), verified unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Krylov Polynomials and Quantum Query Complexity*
- **Author(s)**: Kiran Adhikari
- **Copyright**: Copyright © 2025 Kiran Adhikari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.11786 (`arXiv:2510.11786`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a bounded self-adjoint Hamiltonian `H` on a complex Hilbert space `E` (finite- or
infinite-dimensional) and an initial unit state `|ψ₀⟩`, the formalization builds:

1. **Spectral measure & dynamical transforms (`SpectralMeasure.lean`)**: pushes `TauCeti`'s
   diagonal spectral measure `ContinuousLinearMap.diagMeasure` forward to a probability measure
   `μ_{H, ψ₀}` on `ℝ` supported on `spectrum ℝ H`, connects it to `TauCeti`'s bounded Borel
   functional calculus (`borelOp`), proves moment uniqueness, the Schrödinger equation, the
   survival-amplitude Fourier transform and Taylor series, the partition function (Laplace
   transform), and the Green's function (Stieltjes transform).
2. **Krylov subspaces, Lanczos algorithm & Favard polynomials (`Lanczos.lean`)**: defines the
   Lanczos recursion `(a_n, b_n, |K_n⟩)`, proves the exact three-term recurrence, orthonormality,
   span equality and Gram–Schmidt equivalence with `{H^n |ψ₀⟩}`, and constructs the orthonormal
   Favard polynomials `{P_n}` satisfying `|K_n⟩ = P_n(H) |ψ₀⟩`.
3. **Krylov dimension, Hilbert basis, Jacobi chain & continued fractions (`JacobiChain.lean`)**:
   establishes the `ℕ∞`-valued Krylov dimension, constructs the orthonormal `HilbertBasis` of the
   closed Krylov subspace uniformly in finite and infinite dimensions, proves Favard measure
   uniqueness on `spectrum ℝ H`, defines the Hermitian tridiagonal Krylov matrix `J`, proves the
   tight-binding Krylov chain ODE and mean-position bounds, and proves the exact Schur-complement
   continued-fraction formula for `((z I - J)⁻¹)_{0,0}`.
4. **Operational compression & correlators (`Operational.lean`)**: constructs the Krylov isometry
   `V : ℂ^m →ₗᵢ[ℂ] E` (`V† V = I_m`, `V V† = starProjection 𝒦_m`) and compressed operator
   `J = V† H V`, proves polynomial, continuous functional calculus (via `TauCeti`'s
   `ContinuousLinearMap.comp_cfc_eq_cfc_comp`), Borel, and unitary intertwining `f(H) V = V f(J)`,
   deduces the exact finite continued fraction for `G(z)`, proves single-time Heisenberg
   expectation reduction for arbitrary bounded observables, and gives both a counterexample and
   sharp Krylov-invariance repair for multi-time / two-time correlators.
5. **Favard optimality, QSVT circuit lower bound & Query Duality (`QueryDuality.lean`)**: proves
   the norm-convergent Favard expansion `f(H) |ψ₀⟩ = ∑ c_n |K_n⟩`, Parseval tail identity
   `‖(f(H) - p_d(H)) ψ₀‖² = ‖f - p_d‖_{L²(μ)}² = ∑_{n > d} |c_n|²`, and Pythagorean `L²(μ)`
   optimality; constructs an explicit unitary block-encoding `W_H` on `E ⊕₂ E` for Hermitian
   contractions and proves that every `q`-query QSVT alternating phase-modulation circuit has
   degree-`≤ q` top-left polynomial block, yielding a circuit-level lower bound `q ≥ n_μ(f, ε)`;
   proves **Theorem (Krylov–Favard Query Duality)**, **Algorithm 1** correctness, and the
   finite-Krylov atomic-measure interpolation characterization.
6. **State-aware HHL (`StateAwareHHL.lean`)**: constructs explicit Chebyshev polynomial
   approximations for `1/x` on positive intervals `[a, b]` and two-sided symmetric intervals
   `[-b, -a] ∪ [a, b]`, proving `O(√κ_eff log(2/(aε)))` (hence `O(κ_eff log(2/(aε)))`) and
   `O(κ_eff log(2b/(a²ε)))` upper bounds, matching Chebyshev-measure lower bounds (via `TauCeti`'s
   `Polynomial.Chebyshev.measureT` orthogonality), and a point-spectrum counterexample.
7. **Families of initial states & non-vacuity witnesses (`StateFamilies.lean`)**: formalizes the
   joint Krylov subspace `𝒦_fam(H, 𝒮)`, dimension subadditivity `m_fam ≤ ∑ m_j`, joint isometric
   compression `H_fam`, family spectral measure `μ_fam`, family query duality
   `Q_opt^fam(f, ε) = n_{μ_fam}(f, ε)`, finite-support interpolation bound and degenerate-spectrum
   counterexample, plus concrete finite-dimensional (`ℂ^3`, `krylovDim = 2`) and
   infinite-dimensional (`ℓ²(ℕ, ℂ)`, `krylovDim = ⊤`) non-vacuity witnesses.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Schrödinger eq. & series (`main.tex:199,203`) | `hasDerivAt_timeEvolution_apply`, `hasSum_timeEvolution_apply` |
| Krylov subspaces & Gram–Schmidt (`main.tex:176,205-210`) | `krylovSubspace`, `krylovClosure`, `krylovDim`, `span_krylovVec_eq_krylovSubspace`, `krylovVec_eq_gramSchmidtNormed`, `krylovHilbertBasis` |
| Lanczos recurrence & Jacobi matrix (`main.tex:214-240`) | `krylovVec`, `lanczosA`, `lanczosB`, `lanczos_recurrence`, `inner_krylovVec_eq_ite`, `krylovMatrix`, `krylovMatrix_apply_eq_inner` |
| Krylov chain ODE & mean position (`main.tex:243-254`) | `krylovAmp`, `hasDerivAt_krylovAmp`, `meanPosition` |
| Moments, survival amplitude, Laplace & Stieltjes transforms (`main.tex:259-312`) | `spectralMeasure`, `inner_borelOp_self`, `moment_eq_integral`, `survivalAmplitude_eq_integral`, `hasSum_survivalAmplitude`, `iteratedDeriv_survivalAmplitude_zero`, `iteratedDeriv_survivalAmplitudeConj_zero`, `partitionFunction_eq_integral`, `greensFunction_eq_integral`, `greensFunction_eq_jacobiContFrac` |
| Favard polynomials & `L²(μ)` optimality (`main.tex:317-365`) | `favardPoly`, `favardPoly_recurrence`, `aeval_favardPolyC_recurrence`, `aeval_favardPolyC_apply`, `favardPoly_orthonormal`, `eq_spectralMeasure_of_favard_ortho`, `favardTruncation`, `integral_norm_sq_sub_pythagoras`, `favardTruncation_optimal`, `favardTruncation_unique_ae` |
| Operational compression & intertwining (`main.tex:371-428`) | `krylovIsometry`, `krylovIsometryCLM_adjoint_comp_self`, `krylovIsometryCLM_comp_adjoint`, `krylovCompression`, `intertwine_H`, `intertwine_pow`, `intertwine_poly`, `intertwine_cfc`, `intertwine_borelOp`, `intertwine_timeEvolution`, `intertwine_timeEvolution_initial` |
| Heisenberg correlators (`main.tex:431-448`) | `singleTime_correlator_eq`, `multitime_correlator_eq`, `twotime_correlator_eq`, `twotime_correlator_counterexample` |
| Block-encoding, QSVT lower bound, Krylov–Favard Query Duality & Algorithm 1 (`main.tex:465-589`) | `blockEncoding`, `blockEncoding_isUnitary`, `qsvtCircuit_exists_poly`, `qsvtCircuit_query_lower_bound`, `stateAwareDegree`, `polyQueryComplexity`, `norm_sq_borelOp_sub_aeval`, `norm_sq_favardResidual_eq_tsum`, `krylovFavardQueryDuality`, `algorithm1_correctness`, `spectralMeasure_eq_sum_dirac`, `finiteKrylov_interpolation` |
| State-aware HHL (`main.tex:592-614`, `subsec:state-aware-hhl`) | `effCondNumber`, `chebyshevInvPoly`, `stateAwareHHL_posInterval_upper_sqrt`, `stateAwareHHL_posInterval_upper_kappa`, `stateAwareHHL_twoSided_upper`, `chebyshevIntervalMeasure_inv_lower_sq`, `chebyshevTwoSidedMeasure_inv_lower_sq`, `stateAwareHHL_lower_counterexample_point` |
| Family of initial states (`main.tex:616-641`, `sec:family`) | `jointKrylovSubspace`, `finrank_jointKrylovSubspace_le`, `exists_jointKrylovCompression`, `familySpectralMeasure`, `familyQueryComplexity_eq_stateAwareDegree`, `familyQueryComplexity_zero_le_finrank_sub_one`, `family_query_degenerate_counterexample` |

## Formalization Notes

During formalization of `arXiv:2510.11786` (`main.tex`), four
statement-level clarifications arose where the literal printed equations omit a factor or
hypothesis; in each case, we prove both a concrete counterexample to the literal statement under
standard Lean axioms and the sharp repaired theorem:

1. **Survival-amplitude derivative factor and conjugation convention (`main.tex:263,267-271,290`)**:
   Line 263 defines `S(t) = ⟨ψ(t)|ψ₀⟩ = ⟨ψ₀|e^{iHt}|ψ₀⟩`, whereas line 290 writes
   `S(t) = ⟨ψ₀|e^{-iHt}|ψ₀⟩`; these are complex conjugates and differ whenever `H` has nonzero odd
   moments (`survivalAmplitude_conj_ne_counterexample` at `H = id`, `ψ₀ = 1`, `t = π / 2`).
   Moreover, line 271 writes `(d^n/dt^n) S(t)|_{t=0} = ⟨K₀|(iH)^n|K₀⟩ = M_k`, omitting the factor
   `i^n` (or `(-i)^n` for `e^{-iHt}`) and mixing indices `n` and `k`. We formalize the exact
   identities `iteratedDeriv_survivalAmplitude_zero` (`(-i)^n M_n`) and
   `iteratedDeriv_survivalAmplitudeConj_zero` (`i^n M_n`), together with the counterexample
   `survivalAmplitude_deriv_ne_moment_counterexample`.
2. **Multi-time and two-time Heisenberg correlators (`main.tex:438-448`)**:
   While the single-time expectation identity `⟨ψ₀|A(t)|ψ₀⟩ = ⟨e₀|e^{iJt} Ã e^{-iJt}|e₀⟩`
   (`main.tex:432-435`) holds for every bounded operator `A` (`singleTime_correlator_eq`), the
   multi-time and two-time products (`main.tex:439,445`) require that intermediate observables do
   not map states out of the Krylov subspace `𝒦_m(H, |ψ₀⟩)`. Without invariance,
   `twotime_correlator_counterexample` constructs `H = diag(0, 1, 2)` on `ℂ^3`, unit state
   `|ψ₀⟩ = (|0⟩ + |1⟩) / √2` (`m = 2`), and Hermitian observable `A = |0⟩⟨2| + |2⟩⟨0|` at
   `t = s = 0` where LHS `= 1/2 ≠ 0 =` RHS. When the intermediate observables preserve
   `𝒦_m(H, |ψ₀⟩)`, both identities hold unconditionally (`multitime_correlator_eq`,
   `twotime_correlator_eq`).
3. **State-aware HHL complexity scaling (`main.tex:604-610`)**:
   Line 604–608 states that `S_b ⊆ [λ_min^eff, λ_max^eff]` yields
   `q_opt = Θ(κ_eff log(1/ε))`. Support inclusion alone yields an upper bound rather than a lower
   bound (`stateAwareHHL_lower_counterexample_point` exhibits a unit eigenstate supported at
   `b ∈ [a, b]` with `q_opt = 0` for every `ε ≥ 0`). Furthermore, on a single positive interval
   `[a, b]` (`0 < a < b`), Chebyshev approximation yields the sharper upper bound
   `O(√κ_eff log(2/(aε)))` (`stateAwareHHL_posInterval_upper_sqrt`, matching the Chebyshev-measure
   lower bound `chebyshevIntervalMeasure_inv_lower_sq` of order `Ω(√κ_eff log(1/ε))`), whereas on
   a two-sided symmetric spectrum `[-b, -a] ∪ [a, b]` (general indefinite Hermitian `A`), odd
   Chebyshev approximation yields `O(κ_eff log(2b/(a²ε)))` (`stateAwareHHL_twoSided_upper`),
   matched by the two-sided Chebyshev-measure lower bound `chebyshevTwoSidedMeasure_inv_lower_sq`
   of order `Ω(κ_eff log(1/ε))`.
4. **Finite-support family query count (`main.tex:632`)**:
   For a family `𝒮 = {|ψ^(1)⟩, ..., |ψ^(r)⟩}` with finite joint Krylov dimension `m_fam`,
   `Q_opt^fam(f, 0)` is bounded by `|spec(H|_{𝒦_fam})| - 1 ≤ m_fam - 1`
   (`familyQueryComplexity_zero_le_finrank_sub_one`). Unlike the single-state cyclic case (where
   all `m` eigenvalues of the unreduced Jacobi matrix `J` are simple), `H|_{𝒦_fam}` may possess
   degenerate eigenvalues when `r ≥ 2`, making `Q_opt^fam(f, 0)` strictly smaller than `m_fam - 1`
   for every function `f`: `family_query_degenerate_counterexample` proves this for `H = I_2` on
   `ℂ^2` with `𝒮 = {|e₀⟩, |e₁⟩}` (`m_fam = 2`, while `Q_opt^fam(f, 0) = 0` for all `f`).
5. **Standing operator and query-model conventions**:
   Throughout the formalization, `H` is a bounded self-adjoint operator on a complex Hilbert space
   `E` (`IsSelfAdjoint H`, matching the power-series evolution `main.tex:203,416` and
   block-encoding `main.tex:465`), initial states are normalized (`‖ψ₀‖ = 1`), and degree
   functionals take values in `ℕ∞` (yielding finite `ℕ` values whenever `ε > 0` or the Krylov
   dimension is finite). The polynomial query model (`main.tex:179,468`) is formalized alongside
   an explicit unitary block-encoding and QSVT alternating phase-modulation circuit lower bound
   (`qsvtCircuit_exists_poly`, `qsvtCircuit_query_lower_bound`).
