# Formalization of `arXiv:2503.08403`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the deductive mathematical definitions, reductions, identities,
and theorems in:

> Ben Priestley and Petros Wallden, *"A Practically Scalable Approach to the Closest Vector Problem
> for Sieving via QAOA with Fixed Angles"*, `arXiv:2503.08403`,
> DOI: `10.1088/2058-9565/ae4cc6`.

## Source & Attribution

- **Title**: *A Practically Scalable Approach to the Closest Vector Problem for Sieving via QAOA with Fixed Angles*
- **Author(s)**: Ben Priestley, Petros Wallden
- **Copyright**: Copyright © 2025 Ben Priestley, Petros Wallden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.08403 (`arXiv:2503.08403v1`); DOI: https://doi.org/10.1088/2058-9565/ae4cc6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every deductive mathematical definition, algebraic reduction, spectral
identity, and theorem** in `main.tex` (Sections 2.1–2.3, 3, 4.1–4.2,
5.2–5.3 mathematical definitions, and Appendices A–B), including a self-contained unconditional proof
of Farhi–Goldstone–Gutmann's QAOA asymptotic optimality theorem (Equation 8) via Perron–Frobenius
spectral-gap analysis, discrete adiabatic perturbation theory, and Lie–Trotter discretization.

The paper is predominantly an empirical quantum-optimization study; the following non-deductive
parts are outside formal proof scope and are not axiomatized:

- **Section 4.3 (Algorithm 1), Section 5.1, Sections 5.3–5.4 numerical fits, and Appendices C–D**:
  Cirq / FPyLLL simulation data, pre-training schedules, hyperparameter sweeps, plots, and empirical
  scaling regressions such as $q(n) \approx 1 / 2^{0.225 n}$. The exact underlying mathematical
  objects—the refinement set (`refinementSet`), refinement sampling probability (`refinementProb`),
  and expected geometric query identity $\sum_{k=0}^\infty (k + 1)(1 - q)^k q = 1 / q$
  (`tsum_geometric_expected_queries`)—are formalized and proved.
- **Appendix B heuristic density claim (`main.tex:699–705`)**: As discussed in Section 3.1 and
  Appendix B.2 of the source paper itself, Schnorr's random-lattice relative-density assumption is
  a disputed heuristic rather than an established theorem. We formalize Minkowski's first theorem
  (Eq. 14), the relative density $\mathrm{rd}(\mathcal{L})$ (Eq. 15), and the exact algebraic
  implication from Eq. (16) to Eq. (17) (`relativeDensity_le_of_schnorr_assumption`) without
  assuming Schnorr's heuristic as an axiom.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2503_08403.Sieving` | Section 2.1: integer factorization, prime basis $P_n$, $p_n$-smoothness, smooth relation pairs, Eqs. (1)–(4), $\mathbb{F}_2$ kernel existence, and `N = 35` witness. |
| `Papers.arxiv_2503_08403.Lattices` | Section 2.2, Section 4.1, Appendices A–B: Euclidean lattices, successive minima, Minkowski's first theorem, Hermite constant, SVP/CVP, Babai's $\sqrt{2}^n$ and $2(2/\sqrt{3})^n$ bounds, QR/LLL characterization, and relative density. |
| `Papers.arxiv_2503_08403.PrimeLattice` | Section 3: Schnorr's prime lattice $B_{n,c}$, target $\mathbf{t}$, objective decomposition, smooth-relation extraction, and `N = 35` witness. |
| `Papers.arxiv_2503_08403.QAOA` | Section 2.3: Pauli operators, cost and mixer Hamiltonians, mixer factorization (Eq. 6), $p$-layer QAOA ansatz (Eq. 7), and variational infimum `qaoaInfExpect`. |
| `Papers.arxiv_2503_08403.AdiabaticSpectrum` | Diagonal operators in orthonormal bases, Banach-algebra exponential & Lie–Trotter bounds, Perron–Frobenius ground-state uniqueness on $[0, 1)$, and uniform spectral gap. |
| `Papers.arxiv_2503_08403.AdiabaticResolvent` | Ground/excited spectral projectors, reduced and discrete resolvents, symmetric discrete commutator inversion, and projector/resolvent Lipschitz and Taylor estimates. |
| `Papers.arxiv_2503_08403.AdiabaticQAOA` | Abel summation, discrete adiabatic bound (`discrete_adiabatic_bound`), Lie–Trotter comparison, and unconditional proof of Eq. (8) (`tendsto_qaoaInfExpect`). |
| `Papers.arxiv_2503_08403.CVPRefinement` | Sections 4.2 & 5.2–5.3: Babai rounding sign `babaiSign`, unit-neighborhood vectors (Eq. 11), QUBO cost (Eq. 12), Pauli-$Z$ CVP Hamiltonian (Eq. 13), Ising expansion, asymptotic convergence, refinement probability, geometric query count $1/q$, strict improvement over Babai's bound, and 2-qubit witness. |
| `Papers.arxiv_2503_08403` | Thin umbrella re-exporting all eight submodules. |

## Upstream Declarations Reused

The formalization directly builds on canonical carriers and theorems from `Mathlib`, `TauCeti`,
`Cslib`, and `CslibFrontier` without duplicating them:

- **`Cslib`**: `Cslib.BitString.bitVal`, `Cslib.Quantum.ket`, `Cslib.Quantum.ket_apply`,
  `Cslib.Quantum.norm_ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.pauliX`,
  `Cslib.Quantum.pauliZ`, `Cslib.Quantum.pauliOp`, `Cslib.Quantum.pauliOp_isHermitian`,
  `Cslib.Quantum.pauliOp_mul_self`, `Cslib.Quantum.pauliOp_commute`.
- **`CslibFrontier`**: `Cslib.Algorithms.LatticeReduction.IsReduced`,
  `Cslib.Algorithms.LatticeReduction.IsNearestPlane`,
  `Cslib.Algorithms.LatticeReduction.IsNearestPlane.norm_le_sqrt_two_pow_mul`,
  `Cslib.Algorithms.LatticeReduction.IsNearestPlane.norm_sq_le`,
  `Cslib.Algorithms.LatticeReduction.gramSchmidtCoeff_rat_of_int`,
  `Cslib.Crypto.SVP.IsSolution`, `Cslib.Crypto.SVP.exists_isSolution_one`,
  `Cslib.Crypto.HSVP.IsSolution`, `Cslib.Crypto.SVP.IsSolution.hsvp`,
  `ZLattice.successiveMinimum`, `ZLattice.minimum`, `ZLattice.minkowski_first_theorem`.
- **`TauCeti`**: `Matrix.toEuclideanCLM`, `Matrix.adjoint_toEuclideanCLM`,
  `Matrix.continuous_toEuclideanCLM_symm`, `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`.
- **`Mathlib`**: `Nat.nth`, `Nat.smoothNumbers`, `ZMod`, `LinearMap.exists_ne_zero_mem_ker_of_finrank_lt`,
  `EuclideanSpace`, `ZLattice.covolume`, `InnerProductSpace.gramSchmidt`,
  `InnerProductSpace.starProjection`, `Metric.infDist`, `LinearMap.IsSymmetric.eigenvectorBasis`,
  `NormedSpace.exp`, `Matrix.gram`, `hasSum_geometric_of_lt_one`,
  `hasSum_coe_mul_geometric_of_norm_lt_one`.

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2503_08403.*`) |
| :--- | :--- |
| Def. 2.1 (`main.tex:136–138`), integer factorization | `IsFactorisationSolution`, `isFactorisationSolution_composite_gt_two`, `exists_odd_composite_no_distinct_prime_pair` |
| Prime basis $P_n$ (`main.tex:140`) & Def. 2.2 (`main.tex:142–144`), $p_n$-smoothness | `nthPrime`, `primeBasisElem`, `IsSmoothNat`, `IsSmoothInt`, `isSmoothNat_iff_prime_dvd`, `isSmoothNat_succ_iff_mem_smoothNumbers` |
| Def. 2.3 & Eq. (1) (`main.tex:146–151`), smooth relation pair | `IsSmoothRelationPair`, `isSmoothRelationPair_of_smooth`, `isSmoothRelationPair_iff` |
| Eqs. (2)–(4) (`main.tex:155–170`), mod-2 sieving & difference of squares | `sr_pair_quotient_mod_eq_one`, `diff_of_squares_of_mod_two_solution`, `nontrivial_factors_of_sq_mod_eq_one`, `semiprime_solution_of_sq_mod_eq_one`, `exists_nontrivial_mod_two_solution_of_add_two`, `exists_nontrivial_mod_two_solution_of_not_isSquare`, `sieving_nonvacuity_witness_35` |
| Def. 2.4 (`main.tex:174–185`), Euclidean lattice & determinant | `discreteTopology_iff_exists_pos_sep`, `matrixCols`, `latticeOfMatrix`, `discreteTopology_latticeOfMatrix`, `isZLattice_latticeOfMatrix`, `latticeDet`, `covolume_latticeOfMatrix_eq_latticeDet` |
| Def. 2.5 (`main.tex:186–188`), successive minima | `successiveMinimum`, `successiveMinimum_one_eq_minimum` |
| Def. 2.6 (`main.tex:192–194`), Hermite constant $\gamma_n$ | `hermiteConstant`, `one_le_hermiteConstant`, `hermiteConstant_le`, `minimum_sq_le_hermiteConstant`, `hermiteConstant_le_of_forall`, `hermiteConstant_one` |
| Def. 2.7 (`main.tex:198–204`), SVP, $\alpha$-SVP, $r$-Hermite SVP | `IsSVPSolution`, `IsApproxSVPSolution`, `IsHermiteSVPSolution`, `isSVPSolution_iff`, `exists_isSVPSolution`, `isHermiteSVPSolution_of_approxSVP` |
| Def. 2.8 (`main.tex:206–248`), CVP, $\alpha$-CVP, $r$-AbsCVP | `latticeDist`, `IsCVPSolution`, `IsApproxCVPSolution`, `IsAbsCVPSolution`, `isCVPSolution_iff_forall_le`, `exists_isCVPSolution`, `isCVPSolution_iff_starProjection` |
| Sec. 2.3, Eqs. (5)–(7) (`main.tex:254–276`), QAOA operators & ansatz | `sigmaX`, `sigmaZ`, `bitOp`, `costHamiltonian`, `costUnitary`, `costUnitary_costHamiltonian`, `mixerHamiltonian`, `mixerUnitary`, `mixerUnitary_eq_prod`, `uniformState`, `norm_uniformState`, `qaoaUnitary`, `qaoaState`, `qaoaExpect`, `qaoaExpect_eq_sum` |
| Sec. 2.3, Eq. (8) (`main.tex:277–280`), asymptotic QAOA optimality | `minCost`, `qaoaInfExpect`, `exists_uniform_spectral_gap`, `discrete_adiabatic_bound`, `tendsto_qaoaInfExpect` |
| Sec. 3, Eqs. (9)–(10) (`main.tex:294–318`), prime lattice $B_{n,c}$ & target $\mathbf{t}$ | `primeDiagWeight`, `primeLatticeMatrix`, `primeLattice`, `primeTarget`, `linearIndependent_cols_primeLatticeMatrix`, `discreteTopology_primeLattice`, `one_le_minimum_primeLattice`, `norm_sq_primeLattice_sub_target`, `card_primeDiagProfiles_le` |
| Sec. 3.1 (`main.tex:320–336`), approximate CVP to sr-pairs | `posSmoothProd`, `negSmoothProd`, `logApproxErr`, `coprime_posSmoothProd_negSmoothProd`, `log_posSmoothProd_div_negSmoothProd`, `abs_log_div_eq_logApproxErr`, `sub_mul_eq_exp_sub_one`, `abs_sub_mul_le_exp_logApproxErr`, `logApproxErr_le_div_scale`, `isSmoothRelationPair_of_primeLattice_coeff`, `primeLattice_nonvacuity_and_sign_note_35` |
| Sec. 4.1 (`main.tex:355–361`), Babai nearest-plane approximation | `isApproxCVPSolution_of_isNearestPlane_three_fourths`, `isApproxCVPSolution_of_isNearestPlane_one`, `unupdated_babai_fails_isNearestPlane` |
| Sec. 4.2, Eqs. (10)–(13) (`main.tex:363–449`), CVP refinement, QUBO & Ising Hamiltonian | `babaiSign`, `abs_babaiSign_le_one`, `round_bracket_babaiSign`, `refinementVector`, `refinementVector_mem_lattice`, `refinementCost`, `cvpHamiltonian`, `cvpHamiltonian_eq_costHamiltonian`, `toEuclideanCLM_cvpHamiltonian_ket`, `cvpHamiltonian_ground_energy`, `refinementCost_eq_qubo`, `qubo_to_ising_hamiltonian`, `cvpHamiltonian_eq_ising`, `tendsto_qaoaInfExpect_cvp` |
| Sec. 5.2–5.3 (`main.tex:584–598`), refinement probability & expected queries | `refinementSet`, `refinementProb`, `refinementProb_zero_angles`, `tsum_geometric_expected_queries`, `refinement_strictly_improves_babai`, `cvpRefinement_nonvacuity_witness_2d` |
| App. A, Defs. A.1–A.2 (`main.tex:661–671`), QR & LLL characterization | `IsQRDecomposition`, `existsUnique_qrDecomposition`, `qr_entries_eq_gramSchmidt`, `gramSchmidtCoeff_rat_of_int`, `isReduced_iff_qr`, `lattice_nonvacuity_witness_2d` |
| App. B, Eqs. (14)–(17) (`main.tex:679–698`), Minkowski bound & relative density | `minkowski_first_theorem`, `relativeDensity`, `relativeDensity_pos`, `relativeDensity_le_one`, `relativeDensity_le_of_schnorr_assumption` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2503.08403`), we noted
the following minor textual discrepancies in the source text and resolved each cleanly with
explicit Lean witnesses:

1. **Definition 2.1 (`main.tex:136–138`, `arXiv:2503.08403`)**: The statement defines integer
   factorization for an arbitrary *"odd composite integer $N > 2$"* by asking for distinct primes
   $p < q$ with $N = pq$. Not every odd composite integer $N > 2$ is a product of two distinct
   primes (for example, $N = 9 = 3^2$). We formalize the semiprime relation verbatim in
   `Papers.arxiv_2503_08403.IsFactorisationSolution`, prove the converse direction for distinct
   odd primes (`isFactorisationSolution_composite_gt_two`), and record the $N = 9$ witness in
   `Papers.arxiv_2503_08403.exists_odd_composite_no_distinct_prime_pair`.
2. **Section 2.3 initial state normalization (`main.tex:268`, `arXiv:2503.08403`)**: The prose
   writes the $n$-qubit uniform superposition as $|s\rangle = \frac{1}{\sqrt{2}} \sum_z |z\rangle$
   instead of $\frac{1}{2^{n/2}} \sum_z |z\rangle$. We formalize the normalized state
   `Papers.arxiv_2503_08403.uniformState` (`norm_uniformState`) and witness the unnormalized
   expression's non-unit norm at $n = 2$ in
   `Papers.arxiv_2503_08403.unnormalized_initial_state_norm_ne_one`.
3. **Definition 2.8 vs. Section 3 prime-lattice target (`main.tex:207, 300–318`,
   `arXiv:2503.08403`)**: Definition 2.8 restricts CVP targets to $\mathbf{t} \in \mathrm{Span}(B)$,
   whereas the prime lattice matrix $B_{n,c} \in \mathbb{R}^{(n+1) \times n}$ has rank $n$ and the
   target $\mathbf{t} = (0, \dots, 0, N^c \ln N)^\top \in \mathbb{R}^{n+1}$ does not lie in
   $\mathrm{Span}(B_{n,c})$ whenever $N > 1$ and the precision scale is nonzero. We prove this in
   `Papers.arxiv_2503_08403.primeTarget_not_mem_span`, define CVP for arbitrary ambient targets
   (`IsCVPSolution`), and bridge to the in-span convention via orthogonal projection
   (`isCVPSolution_iff_starProjection`).
4. **Section 3.1 smooth-relation extraction sign and index notation (`main.tex:325–329`,
   `arXiv:2503.08403`)**: Equation (9) (`eq:form-of-solution-to-CVP`) prints $\ln p_n$ inside the
   sum over $j$ in place of $\ln p_j$, and line 329 prints $v = \prod_{e_j > 0} p_j^{-e_j}$ (in
   place of $e_j < 0$), $\ln |u / (vN)| = \varepsilon$ (in place of $|\ln(u / (vN))| = \varepsilon$),
   and $u - vN = vN(e^\varepsilon - 1)$ without accounting for the sign of
   $\delta = \sum_{j=1}^n e_j \ln p_j - \ln N$ when $u < vN$. We formalize the exact definitions
   `posSmoothProd`, `negSmoothProd`, and `logApproxErr`, prove the exact sign-preserving identity
   `sub_mul_eq_exp_sub_one` and bound `abs_sub_mul_le_exp_logApproxErr`, and provide the concrete
   $N = 35$, $u = 32 < 35 = vN$ witness
   `Papers.arxiv_2503_08403.primeLattice_nonvacuity_and_sign_note_35`.
5. **Section 4.1 Babai nearest-plane update summary (`main.tex:359`, `arXiv:2503.08403`)**: The
   prose summary of Babai's nearest-plane loop computes $\mu_j = \langle \mathbf{t}, \tilde{\mathbf{d}}_j \rangle / \langle \tilde{\mathbf{d}}_j, \tilde{\mathbf{d}}_j \rangle$
   against the fixed target $\mathbf{t}$ and subtracts $c_j \mathbf{d}_j$ from
   $\mathbf{b}_{\mathrm{op}}$ initialized to $\mathbf{t}$. Computing all coefficients against the
   un-updated $\mathbf{t}$ can violate the nearest-plane invariant
   $|\langle \mathbf{t} - \mathbf{b}_{\mathrm{op}}, \tilde{\mathbf{d}}_j \rangle| \le \|\tilde{\mathbf{d}}_j\|^2 / 2$,
   as witnessed on the $(3/4)$-LLL reduced lattice $D = \begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$
   by `Papers.arxiv_2503_08403.unupdated_babai_fails_isNearestPlane`. The formalization works
   with the canonical invariant `Cslib.Algorithms.LatticeReduction.IsNearestPlane` and proves both
   Babai approximation factors (`isApproxCVPSolution_of_isNearestPlane_three_fourths` and
   `isApproxCVPSolution_of_isNearestPlane_one`).
6. **Section 4.2 QUBO-to-Ising prose and Appendix A Definition A.2 (`main.tex:437, 668`,
   `arXiv:2503.08403`)**: The informal prose before Eq. (13) writes $\sum_{i<j} J_i z_i z_j$ and
   $-\sum_i h_i \sigma_i^z - \sum_{i<j} J_i \sigma_i^2 \sigma_j^z$ and omits the constant offset
   and $1/2$ scaling/linear-field shift arising from $z_j = (1 - \sigma_j^z)/2$ (while Eq. (13)
   itself is exact), witnessed on 1 qubit by
   `Papers.arxiv_2503_08403.qubo_naive_ising_ne_costHamiltonian`. Likewise, Definition A.2
   (`main.tex:668`) omits $\le 1/2$ in the size-reduction clause $|\mu_{i,j}|$ with swapped indices
   relative to line 665. The exact QUBO and Ising expansions are proved in
   `refinementCost_eq_qubo`, `qubo_to_ising_hamiltonian`, and `cvpHamiltonian_eq_ising`, and LLL
   reduction is formalized via `Cslib.Algorithms.LatticeReduction.IsReduced` and bridged to QR
   factors in `isReduced_iff_qr`.
