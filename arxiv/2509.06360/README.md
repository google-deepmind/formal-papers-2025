# Subspace Variational Quantum Simulation: Fidelity Lower Bounds as Measures of Training Success (`arXiv:2509.06360`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Seung Park, Dongkeun Lee, Jeongho Bang,
Hoon Ryu, and Kyunghyun Baek, *Subspace Variational Quantum Simulation: Fidelity Lower Bounds
as Measures of Training Success* (`arXiv:2509.06360`). Every formalized theorem is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry` declarations and zero external `megatheorem` axioms, inside
`namespace Papers.arxiv_2509_06360`.

## Source & Attribution

- **Title**: *Subspace Variational Quantum Simulation: Fidelity Lower Bounds as Measures of Training Success*
- **Author(s)**: Seung Park, Dongkeun Lee, Jeongho Bang, Hoon Ryu, Kyunghyun Baek
- **Copyright**: Copyright © 2025 Seung Park, Dongkeun Lee, Jeongho Bang, Hoon Ryu, Kyunghyun Baek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06360 (`arXiv:2509.06360v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, propositions, and theorems in Sections 2–4
and Appendix B (`main.tex`, compiled through `\end{document}`):

- **Section 2–3 (Framework & Fidelity Lower Bounds)**: subspace training cost Eq. (3),
  **Proposition 1** (`prop:lb_m`, Eq. (5)), QCQP Eq. (7) and semidefinite relaxation Eq. (11)
  (`eq:sdr`, with constraint matrices Eq. (8)–(10) and additional constraints Eq. (13)–(14)),
  exactness at perfect training (`F_α = F_β⁺ = 1`), and **Theorem 1** (`thm:lb`): exact matrix
  dimension `N = d²`, constraint count `m = 5d - 2`, explicit `≤ 155 d⁷` (`O(d⁷)`) bound on the
  Alizadeh–Haeberly–Overton per-iteration arithmetic formula, unconditional deterministic
  multi-tape Turing-machine polynomial-time solver `solveSdp` (`ComputableInPolyTime`,
  `solveSdp_spec`, `exists_polyTime_sdp_approx_of_lt_one`) via rational ellipsoid and Bareiss PSD
  separation, strict Slater feasibility, and strong duality with primal and dual attainment.
- **Section 4 & Appendix B (Barren-Plateau-Free Warm-Start Regions)**: Pauli-generated PQC
  unitaries `U(φ) = ∏_{i=1}^M W_i U_i(φ_i)` in right-to-left circuit order, uniform hypercube
  measures `𝒟(φ̄, r)`, trigonometric moments `c₊, c₋, c₀, k₊, k₋`, **Proposition 2**
  (`prop:var`, Eq. (18)), **Theorem 2** (`thm:var`, `main.tex:501–515`), its quantitative
  polynomial-scaling consequences (`main.tex:516, 574`), and sharpness counterexamples showing
  necessity of the quantitative `δt` margin and `Θ(√(η/M))` radius scaling.
- **Sections 5 & Appendix A (Demonstrations)**: hardware experiments on IBMQ Eagle (2-qubit
  Ising model) and 10-qubit numerical simulations contain empirical benchmarks rather than formal
  theorems. The 2-qubit Ising Hamiltonian Eq. (15) (`N = 2, J = g = h = 1`) and target subspace
  `{|00⟩, |11⟩}` are formalized in `Witnesses.lean` to provide concrete non-degenerate
  intended-domain witnesses for Proposition 1, Theorem 1, Proposition 2, and Theorem 2.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2509_06360/Defs.lean) | State fidelity, Bures angle, superposition states, subspace cost `C_m`, iterative lower bound, Hermitian inner product, QCQP/SDP objective & constraint matrices, primal/dual SDP feasibility and optima |
| [FidelityBounds.lean](Papers/arxiv_2509_06360/FidelityBounds.lean) | Bures-angle triangle inequality, **Proposition 1** (`prop_lb_m`, `prop_lb_m_matrix`), QCQP/SDR soundness, transpose equivalence for Eq. (7), conjugation counterexample, perfect-training exactness |
| [SdpRealification.lean](Papers/arxiv_2509_06360/SdpRealification.lean) | Exact real coordinates `hermOfVec` / `vecOfHerm` / `dualVecOfHerm` on `ℝ^{d⁴}`, `(2d²) × (2d²)` symmetric rational realification `realifyOfRatList`, negative-quadratic hyperplane lifter `psdCutVec`, and Slater matrix lemmas |
| [SdpPsdOracle.lean](Papers/arxiv_2509_06360/SdpPsdOracle.lean) | Polynomial-time symmetric PSD separation oracle `psdSep` via iterative Schur-complement elimination (`Cslib.LinearAlgebra.ratSolve`), proving `ComputableInPolyTime` and exact PSD soundness/completeness |
| [SdpConstraints.lean](Papers/arxiv_2509_06360/SdpConstraints.lean) | Polynomial-time generalized separation oracle `sdpCutSep` for Eq. (11) feasibility and objective cutoffs, outer ball bound (`d² + 1`), and explicit Slater ball containment inside the sublevel set |
| [SdpSolver.lean](Papers/arxiv_2509_06360/SdpSolver.lean) | Deterministic multi-tape TM polynomial-time solver `solveSdp` combining `sdpCutSep`, rational ellipsoid (`PaperLib`), and binary search; `solveSdp_computableInPolyTime`, `solveSdp_spec`, and `exists_polyTime_sdp_approx_of_lt_one` |
| [SdpDuality.lean](Papers/arxiv_2509_06360/SdpDuality.lean) | Weak duality, strict Slater witness & counterexample to the paper's unperturbed diagonal Slater matrix, Hahn–Banach strong duality, compactness primal attainment, `O(d⁷)` AHO scaling, **Theorem 1** (`thm_lb` including `solveSdp`) |
| [TrigBounds.lean](Papers/arxiv_2509_06360/TrigBounds.lean) | Uniform interval & hypercube probability measures, translation invariance, sequential variance contraction, exact closed forms and global bounds for `k₊(r)` and `c₊(r) - k₊(r)²`, 1D trigonometric variance lower bound |
| [WarmStart.lean](Papers/arxiv_2509_06360/WarmStart.lean) | Pauli rotation gates (`rotGate`), exact Hamiltonian evolution (`timeEvol`), PQC product (`pqcUnitary`), `warmStartCost`, `deltaBar`, `maxAbsEigenvalue`, `sigmaOverlapAvg`, **Proposition 2** (`prop_var`) |
| [WarmStartBounds.lean](Papers/arxiv_2509_06360/WarmStartBounds.lean) | First- and second-order Taylor remainder bounds (`deltaBar_ge`), **Theorem 2** (`thm_var`, `thm_var_of_lt_div`), quantitative polynomial scaling (`thm_var_poly_scaling`, `thm_var_const_gap_poly_scaling`, `thm_var_poly_scaling_of_margin`, `thm_var_asymptotic_poly_scaling`), and sharpness counterexamples (`thm_var_delta_margin_necessary`, `thm_var_radius_theta_sqrt_eta_necessary`) |
| [Witnesses.lean](Papers/arxiv_2509_06360/Witnesses.lean) | Concrete 2-qubit Ising Hamiltonian Eq. (15) and non-degenerate intended-domain joint-hypothesis witnesses for Proposition 1, Theorem 1, Proposition 2, and Theorem 2 |

## Theorem Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2509_06360.*`) |
| :--- | :--- |
| Cost function Eq. (3) (`L109–111`) | `subspaceCost`, `subspaceCost_nonneg`, `subspaceCost_le_one` |
| **Proposition 1** (`prop:lb_m`, Eq. (5), `L136–150`) | `prop_lb_m`, `prop_lb_m_matrix` |
| QCQP / SDR soundness Eq. (7)–(11) (`L156–186`) | `hermInner_rankOne_objMatrix_eq_stateFidelity`, `rankOne_isSdpFeasible`, `sdpPrimalOpt_le_stateFidelity`, `sdpPrimalOpt_objMatrixLiteral_eq`, `sdpPrimalOpt_objMatrixLiteral_le_stateFidelity` |
| Additional constraints Eq. (13)–(14) (`L226–236`) | `generalSuperposConstraintMatrix`, `hermInner_rankOne_generalSuperposConstraint` |
| Exactness at perfect training (`L206–207`) | `fidelity_eq_one_of_perfect_training`, `sdp_exact_at_perfect_training` |
| **Theorem 1** (`thm:lb`, Eq. (11), `L187–204`) | `thm_lb`, `solveSdp`, `solveSdp_computableInPolyTime`, `solveSdp_spec`, `exists_polyTime_sdp_approx_of_lt_one`, `exists_strictlyFeasible_of_lt_one`, `sdp_strong_duality_of_strictlyFeasible`, `exists_primalOpt_attained`, `card_sdpConstraintIdx`, `sdp_aho_iteration_cost_le`, `sdp_aho_iteration_cost_isBigO` |
| **Proposition 2** (`prop:var`, Eq. (18), `L405–419`) | `prop_var` |
| **Theorem 2** (`thm:var`, `L501–515`) | `thm_var`, `thm_var_of_lt_div`, `deltaBar_ge` |
| Theorem 2 polynomial scaling & sharpness (`L516, 574`) | `thm_var_poly_scaling`, `thm_var_const_gap_poly_scaling`, `thm_var_poly_scaling_of_margin`, `exists_delta_margin_of_gap`, `thm_var_asymptotic_poly_scaling`, `thm_var_delta_margin_necessary`, `thm_var_radius_theta_sqrt_eta_necessary` |
| 2-qubit Ising model Eq. (15) & witnesses (`L259, 277`) | `isingHamiltonian2Q`, `witness_prop_lb_m`, `witness_thm_lb`, `witness_prop_var`, `witness_thm_var` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2509.06360v1`), two local construction adjustments and two
quantitative formalization refinements of asymptotic clauses were documented and verified:

1. **Objective matrix conjugation in Eq. (7) (`main.tex:160`, `arXiv:2509.06360v1`)**:
   The text defines overlaps $f_{ij} = \langle \Phi_i | \Psi_j \rangle$ and writes the objective
   matrix entries as $[C]_{ij, kq} = c_i^* c_j c_k c_q^*$ so that
   $f^\dagger C f = |\langle \Phi | \Psi \rangle|^2$. Under the standard Dirac convention
   (conjugate-linear in the bra, linear in the ket),
   $\langle \Phi | \Psi \rangle = \sum_{i,j} c_i^* c_j f_{ij}$, so
   $|\langle \Phi | \Psi \rangle|^2 = f^\dagger C_{\mathrm{true}} f$ holds with the transposed
   (entrywise-conjugated) matrix $[C_{\mathrm{true}}]_{ij, kq} = c_i c_j^* c_k^* c_q$.
   The literal matrix $C^{\mathrm{lit}}$ does not satisfy $\mathrm{Tr}[(f f^\dagger) C^{\mathrm{lit}}] = |\langle \Phi | \Psi \rangle|^2$
   in general, as witnessed by `Papers.arxiv_2509_06360.objMatrixLiteral_qcqp_counterexample`
   (for $d = 2$, $\Phi = (|0\rangle, |1\rangle)$, $\Psi = (i|1\rangle, |0\rangle)$, and
   $c = (1/\sqrt{2}, e^{i\pi/4}/\sqrt{2})$, giving $|\langle \Phi | \Psi \rangle|^2 = 1$ while
   $\mathrm{Re}\,\mathrm{Tr}[(f f^\dagger) C^{\mathrm{lit}}] = 0$). However, because every
   constraint matrix in Eq. (8)–(10) (used in Eq. (11)) is real symmetric, transposition $F \mapsto F^\top$ preserves
   SDP feasibility (`Papers.arxiv_2509_06360.isSdpFeasible_transpose_iff`), so the SDP
   optima coincide: `Papers.arxiv_2509_06360.sdpPrimalOpt_objMatrixLiteral_eq` proves
   $\mathrm{sdpPrimalOpt}(C^{\mathrm{lit}}) = \mathrm{sdpPrimalOpt}(C_{\mathrm{true}}) \le |\langle \Phi | \Psi \rangle|^2$.

2. **Slater witness positive-definiteness in the proof of Theorem 1 (`main.tex:195–202`, `arXiv:2509.06360v1`)**:
   To verify Slater's condition under $F_\alpha, F_\beta^+ < 1$, the proof sets
   $F_{\max} = \max(F_\alpha, F_\beta^+)$, places $F_{\max}$ on the diagonal-block diagonal
   entries, places $F_{\max} - \varepsilon$ on the diagonal-block off-diagonal entries, and sets
   all other diagonal entries to $\varepsilon$, stating that any
   $0 < \varepsilon < (1 - F_{\max})/(d - 1)$ yields a strictly feasible $F \succ 0$.
   The diagonal $d \times d$ block has the form $\varepsilon I_d + (F_{\max} - \varepsilon)\mathbf{1}\mathbf{1}^\top$,
   whose eigenvalue on the all-ones vector is $d F_{\max} - (d - 1)\varepsilon$, which is
   non-positive whenever $\varepsilon \ge d F_{\max} / (d - 1)$ (in particular for every
   $\varepsilon > 0$ when $F_{\max} = 0$). This is witnessed by
   `Papers.arxiv_2509_06360.slaterMatrix_paper_counterexample` ($d = 2$, $F_{\max} = 1/10$,
   $\varepsilon = 1/2$, which satisfies $0 < \varepsilon < (1 - F_{\max})/(d - 1) = 9/10$ yet has
   $e_{\mathrm{diag}}^\dagger F e_{\mathrm{diag}} = -3/5 < 0$, so $F$ is not positive definite;
   in addition, $\mathrm{Tr}[F C_\alpha] = F_{\max}$ is non-strict at the maximizing index).
   Replacing $F_{\max}$ by $M_0 = (1 + \max(0, F_{\max})) / 2 \in (\max(0, F_{\max}), 1)$ and
   choosing $0 < \varepsilon \le \min(M_0 / 2, (1 - M_0) / (2(d - 1)))$ yields a strictly
   positive-definite matrix $F = \varepsilon I + (M_0 - \varepsilon) e_{\mathrm{diag}} e_{\mathrm{diag}}^\dagger \succ 0$
   satisfying every inequality of Eq. (11) strictly for all $d \ge 1$
   (`Papers.arxiv_2509_06360.exists_strictlyFeasible_of_lt_one`), establishing Theorem 1 in full
   (`Papers.arxiv_2509_06360.thm_lb`).

3. **Polynomial-time SDP solvability in Theorem 1 (`main.tex:187–193`, `arXiv:2509.06360v1`)**:
   Theorem 1 states that the SDP Eq. (11) can be solved efficiently using resources scaling
   polynomially in $d$, citing primal-dual interior-point methods with $O(d^7)$ arithmetic
   operations per iteration. Both the algebraic scaling and an unconditional algorithmic solver
   certificate are formalized under standard Lean axioms:
   - *AHO arithmetic scaling*: Exact matrix order $N = d^2$, constraint count $m = 5d - 2$
     (`card_sdpConstraintIdx`), and the explicit bound $mN^3 + m^2 N^2 + m^3 \le 155 d^7$
     (`sdp_aho_iteration_cost_le`, `sdp_aho_iteration_cost_isBigO`).
   - *Unconditional deterministic Turing-machine polynomial-time solver*: Over the $d^4$-dimensional
     real coordinate space of Hermitian $d^2 \times d^2$ matrices (`SdpRealification.lean`),
     a $(2d^2) \times (2d^2)$ rational Schur-complement PSD separation oracle using Bareiss elimination (`SdpPsdOracle.lean`) and
     exact linear constraint separator form a polynomial-time generalized separation oracle `sdpCutSep`
     (`SdpConstraints.lean`). Combining `sdpCutSep` with finite-precision rational ellipsoid and
     binary search yields the deterministic solver `solveSdp` (`SdpSolver.lean`), proved unconditionally
     polynomial-time computable on multi-tape Turing machines (`solveSdp_computableInPolyTime`) and
     certified to return an exact Eq. (11)-feasible $\varepsilon$-optimal rational matrix for every
     well-posed instance and every real instance with $F_\alpha, F_\beta^+ < 1$ (`solveSdp_spec`,
     `exists_polyTime_sdp_approx_of_lt_one`). Both `solveSdp_computableInPolyTime` and
     `exists_polyTime_sdp_approx_of_lt_one` are incorporated directly into `thm_lb`.

4. **Quantitative $\delta t$ margin and $\Theta(\sqrt{\eta/M})$ radius scaling in Theorem 2 (`main.tex:501–516, 574`, `arXiv:2509.06360v1`)**:
   Theorem 2's "Furthermore" clause states informally that for sufficiently small $\delta t$ and an
   overlap gap $|\langle \psi_j | \sigma_1 | \psi_j \rangle| < 1 - \mathcal{O}(1/\mathrm{poly}(n))$
   for some $j$, the variance is $\Omega(1/(M^2\,\mathrm{poly}(n)))$ within $r \in \Theta(1/\sqrt{M})$
   (while Appendix B notes that $r \in \Theta(M^{-1/2})$ fails when all three states satisfy
   $\mathrm{Tr}[\sigma_1 \rho_j \sigma_1 \rho_j] > 1 - \mathcal{O}(1/a^n)$). Formalizing this
   quantitatively makes two sharp requirements explicit:
   - *Quantitative small-$\delta t$ margin*: Satisfying only the strict threshold
     $2|E_m|\delta t < \sqrt{3 - 2T} - 1$ (`main.tex:505`) allows $A = 1 - T - 2|E_m|\delta t - 2E_m^2\delta t^2$
     to be arbitrarily close to $0$, making the variance lower bound arbitrarily small even for $T = 0$
     (`thm_var_delta_margin_necessary`). Imposing a margin $2|E_m|\delta t + 2E_m^2\delta t^2 \le (1-\alpha)(1-T)$
     with $\alpha \in (0, 1]$ (default $\alpha = 1/2$, i.e. $\le (1-T)/2$, always satisfiable by
     some $\delta t > 0$ via `exists_delta_margin_of_gap`) yields the explicit polynomial lower bound
     (`thm_var_poly_scaling`, `thm_var_poly_scaling_of_margin`, `thm_var_asymptotic_poly_scaling`).
   - *Gap-dependent perturbation radius $r \in \Theta(\sqrt{\eta/M})$*: The upper radius bound in
     Theorem 2 scales as $r_{\max}^2 \propto A / (M - 1) \asymp \eta / M$. For an inverse-polynomial
     gap $\eta(n) = 1/\mathrm{poly}(n)$, any constant-multiple radius $r = c / \sqrt{M}$ violates
     Theorem 2's radius hypothesis for sufficiently large $n$ (`thm_var_radius_theta_sqrt_eta_necessary`);
     instead the admissible radius scales as $\Theta(\sqrt{\eta/M})$ (`thm_var_poly_scaling`,
     `thm_var_poly_scaling_of_margin`), reducing to $r = \sqrt{\eta_0 / (16 M)} \in \Theta(1/\sqrt{M})$
     when a constant gap $\eta_0 \in (0, 1]$ holds (`thm_var_const_gap_poly_scaling`).
