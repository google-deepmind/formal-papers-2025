# Non-Unitary Enhanced Transfer Efficiency in Quantum Walk Search on Complex Networks

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, dynamical equations, symmetries, asymptotic
convergence theorems, entropy and coherence properties, and analytical graph-topology metrics of
`arXiv:2503.01762`.

## Source & Attribution

- **Title**: *Non-unitary enhanced transfer efficiency in quantum walk search on complex networks*
- **Author(s)**: Ugo Nzongani, Andrea Simonetto, Giuseppe Di Molfetta
- **Copyright**: Copyright © 2025 Ugo Nzongani, Andrea Simonetto, Giuseppe Di Molfetta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.01762 (`arXiv:2503.01762v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, master equations, conservation and positivity theorems, invariance
results, asymptotic sink-absorption theorems, Von Neumann entropy and $\ell_1$-norm coherence
properties, Table 1 graph-family formulas, and Appendix B.2 ring-lattice transition results from
`main.tex` are formalized and proved in Lean 4 (`v4.36.0`) under
standard Lean axioms with zero `sorry`.

The paper's numerical simulation plots (Figs. 2 and 4–13, generated externally with QuTiP and
NetworkX) and the empirically sampled maze ($M_{73}$) and glued small-world ($SW_{66}$) graph
instances in Table 1 are numerical experiments rather than mathematical theorems and lie outside
the scope of formal proof.

## Modules

All declarations live in `namespace Papers.arxiv_2503_01762` across the concrete modules in
[`Papers/arxiv_2503_01762/`](Papers/arxiv_2503_01762/):

- [`Defs.lean`](Papers/arxiv_2503_01762/Defs.lean): Continuous-time random walks (`ctrwEvolution`), continuous-time quantum
  walks (`ctqwOperator`, `ctqwState`), spatial search Hamiltonian (`searchHamiltonian`), normalized
  Laplacian (`normalizedLaplacian`), GKSL/QSW/SQWS superoperators (`gkslGenerator`, `qswGenerator`,
  `sqwsGenerator`, `lindbladSemigroup`), absorbing Laplacians (`literalAbsorbingLaplacian`,
  `absorbingLaplacian`), SQWS state (`sqwsState`), transfer efficiency (`transferEfficiency`),
  no-sink success probability (`noSinkSuccessProb`), $\ell_1$-norm coherence (`l1Coherence`),
  global density (`graphDensity`), normalized degree centrality (`normalizedDegreeCentrality`),
  and vertex-transitivity (`IsVertexTransitive`).
- [`Walks.lean`](Papers/arxiv_2503_01762/Walks.lean): Matrix exponential calculus and Lie–Trotter product formula
  (`tendsto_lieTrotter_matrix`), CTRW probability preservation (`isProbDist_ctrwEvolution`), CTQW
  unitarity (`ctqwOperator_mem_unitaryGroup`, `norm_ctqwState`), search Hamiltonian Hermiticity and
  time-rescaling identity (`ctqwOperator_searchHamiltonian_time_rescaling`), normalized Laplacian
  spectrum in $[0, 1]$ (`normalizedLaplacian_eigenvalues_mem_Icc`), and absorbing Laplacian
  column-sum analysis and repair (`literalAbsorbingLaplacian_exp_not_isProbDist_K3`,
  `isProbDist_exp_neg_smul_absorbingLaplacian`).
- [`Lindblad.lean`](Papers/arxiv_2503_01762/Lindblad.lean): GKSL semigroup properties, trace and Hermiticity preservation,
  positivity and density-matrix preservation via Lie–Trotter (`posSemidef_lindbladSemigroup_gksl`,
  `isDensityMatrix_lindbladSemigroup_gksl`, `isDensityMatrix_lindbladSemigroup_qsw`), and exact
  diagonal master equations (`ctrw_dissipator_diag_eq`, `sqws_dissipator_diag_eq`).
- [`SQWS.lean`](Papers/arxiv_2503_01762/SQWS.lean): SQWS density-matrix evolution (`isDensityMatrix_sqwsState`), sink fixed
  point (`sqwsGenerator_sinkProjector_eq_zero`, `lindbladSemigroup_sqwsGenerator_sinkProjector`),
  sink population rate and monotonicity (`hasDerivAt_sinkPop_sqws`, `monotoneOn_sinkPop_sqws`),
  transfer efficiency bounds including strict Footnote 2 upper bound (`transferEfficiency_nonneg`,
  `transferEfficiency_lt_one`, `transferEfficiency_eq_zero_iff`), no-sink limit and Appendix A
  Eq. (13) analysis (`noSinkSuccessProb_omega_zero_eq_ctqwSearchProb`,
  `hasDerivAt_noSinkSuccessProb_eq_literal_eq13`), graph-isomorphism and vertex-transitivity
  invariance (`transferEfficiency_iso`, `IsVertexTransitive.transferEfficiency_literalRate_eq`),
  and $\omega = 0$ dark-state sharpness witness (`exists_darkState_omega_zero_K3`).
- [`Convergence.lean`](Papers/arxiv_2503_01762/Convergence.lean): LaSalle compactness and full asymptotic sink absorption
  ($\rho(t) \to |\phi\rangle\langle\phi|$, $p_\phi(t) \to 1$, $E(\omega, \gamma, t) \to 1$) for
  all $\omega > 0$ from arbitrary initial density matrices
  (`tendsto_sqws_sinkProjector_of_omega_pos`) and for all $\omega \ge 0$ from `sqwsInitialState V`
  (`tendsto_sqwsState_sinkProjector`, `tendsto_sinkPop_sqwsState_one`,
  `tendsto_transferEfficiency_one`).
- [`Entropy.lean`](Papers/arxiv_2503_01762/Entropy.lean): Von Neumann entropy via `Matrix.vonNeumannEntropy` from
  `TauCeti.Analysis.Matrix.Entropy` (`vonNeumannEntropy_eq_zero_iff_isPure`,
  `exists_zeroEntropy_ne_sink`), $\ell_1$-norm coherence (`l1Coherence_sqwsInitialState`,
  `isPure_and_zeroCoherence_iff_basisProjector`), asymptotic decay of both to zero
  (`tendsto_l1Coherence_sqwsState_zero`, `tendsto_vonNeumannEntropy_sqwsState_zero`), and existence
  of a finite maximum-entropy time $t_S \ge 0$ (`exists_max_vonNeumannEntropy_sqwsState`).
- [`GraphMetrics.lean`](Papers/arxiv_2503_01762/GraphMetrics.lean): Regular and vertex-transitive density/centrality
  equality (`IsVertexTransitive.graphDensity_eq_normalizedDegreeCentrality`), counterexample to the
  literal `main.tex:244` wording (`vertexTransitive_density_ne_eccent_counterexample`), and exact
  Table 1 density, degree centrality, and eccentricity formulas for $K_N$, $C_N$, $Q_d$, $S_{N-1}$,
  $W_{m+1}$, $PBT_d$, $P_N$, and 2D grid $G_{s \times s}$.
- [`TopologyFamilies.lean`](Papers/arxiv_2503_01762/TopologyFamilies.lean): Exact Table 1 density, degree centrality, and
  eccentricity formulas for lollipop $L_{M,N}$ and tadpole $T_{M,N}$ graphs, exact ring-lattice
  $RL_{N,k}$ transition theorems (`ringLattice_two_eq_cycleGraph`, `ringLattice_eq_top_of_half_le`,
  `degree_ringLattice_even`, `eccent_ringLattice_even`, `graphDensity_ringLattice_mono`,
  `eccent_ringLattice_anti`), positivity of `sqwsLiteralRate` on nontrivial connected graphs
  (`sqwsLiteralRate_pos_of_connected`), and a non-degenerate intended-domain joint witness on $C_4$
  (`sqws_cycle4_intended_domain_witness`).

## Upstream Declarations Reused

- `Mathlib`: `SimpleGraph`, `SimpleGraph.adjMatrix`, `SimpleGraph.lapMatrix`, `SimpleGraph.degMatrix`,
  `SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.starGraph`,
  `SimpleGraph.boxProd`, `Matrix.PosSemidef`, `Matrix.IsHermitian`, `NormedSpace.exp`,
  `intervalIntegral`.
- `TauCeti`: `Matrix.vonNeumannEntropy` and `Matrix.continuousOn_vonNeumannEntropy`
  (`TauCeti.Analysis.Matrix.Entropy`), matrix spectral lemmas (`TauCeti.Analysis.Matrix.Spectrum`),
  matrix exponential API (`TauCeti.Analysis.Normed.Algebra.MatrixExponential`), monotone convergence
  (`TauCeti.Topology.Order.MonotoneConvergence`), and cycle-graph adjacency lemmas
  (`TauCeti.Combinatorics.SimpleGraph.CycleGraph`).
- `CslibFrontier`: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, and pure-state
  density-matrix lemmas (`CslibFrontier.Foundations.Quantum.DensityMatrix`).
- `PaperLib`: `SimpleGraph.eccent`, `SimpleGraph.wheelGraph`, `SimpleGraph.cycleDist`,
  `SimpleGraph.eccent_cycleGraph`, `SimpleGraph.eccent_hypercubeGraph`,
  `SimpleGraph.eccent_pathGraph`, `SimpleGraph.dist_pathGraph_eq_natDist`,
  `SimpleGraph.dist_cycleGraph_cycleAntipodeIso` (`PaperLib.Combinatorics.VertexSpan.Metric`), and
  `SimpleGraph.perfectBinaryTree`, `SimpleGraph.eccent_perfectBinaryTree`
  (`PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree`).

## Formalization Notes

1. **Vertex-transitive density vs. degree centrality (`main.tex:244`, `arXiv:2503.01762`)**:
   The prose at `main.tex:244` writes that *"density and eccentricity are equal quantities for
   vertex transitive graphs"*. As Table 1 (`main.tex:256-257`) itself reflects (for $C_{64}$,
   density and normalized degree centrality both equal $2/63 \approx 0.0317$, whereas eccentricity
   equals $32$), the identity holds between global density and normalized degree centrality rather
   than eccentricity. We prove the counterexample to the literal wording on $C_4$ and $C_{64}$ in
   `Papers.arxiv_2503_01762.vertexTransitive_density_ne_eccent_counterexample` and establish the
   repaired theorem for all regular and vertex-transitive graphs in
   `Papers.arxiv_2503_01762.graphDensity_eq_normalizedDegreeCentrality_of_isRegular` and
   `Papers.arxiv_2503_01762.IsVertexTransitive.graphDensity_eq_normalizedDegreeCentrality`.

2. **Absorbing Laplacian column sum and SQWS diagonal cancellation (`main.tex:126, 161`,
   `arXiv:2503.01762`)**:
   At `main.tex:126`, the absorbing Laplacian is defined as $\hat{L} = (D - \hat{A})/\|D - \hat{A}\|_2$
   where $\hat{A}$ replaces column $m$ of $A$ by $\vec{e}_m$. For any marked vertex $m$ with
   $\deg(m) \neq 1$, the $m$-th column of $D - \hat{A}$ sums to $\deg(m) - 1 \neq 0$
   (`Papers.arxiv_2503_01762.literalAbsorbingLaplacianUnnorm_col_sum_marked`, witnessed on $K_3$
   in `Papers.arxiv_2503_01762.literalAbsorbingLaplacian_not_probPreserving_K3` and for the
   normalized matrix exponential in
   `Papers.arxiv_2503_01762.literalAbsorbingLaplacian_exp_not_isProbDist_K3`), so $D - \hat{A}$
   does not preserve probability mass as a CTRW rate matrix unless column $m$ of $D - A$ is zeroed.
   We formalize the exact column-zero absorbing Laplacian as `absorbingLaplacian` and prove its
   column-sum, stationarity, and probability-preservation properties in
   `absorbingLaplacian_col_sum_eq_zero`, `absorbingLaplacian_mulVec_single_marked`, and
   `isProbDist_exp_neg_smul_absorbingLaplacian`. Remarkably, inside the SQWS Lindblad dissipator
   (`main.tex:161`), the $(m,m)$ diagonal jump term cancels identically on diagonal populations
   (`Papers.arxiv_2503_01762.sqws_dissipator_diag_eq`), so the literal off-diagonal jump rates
   yield a valid completely positive trace-preserving Lindblad generator whose normalization factor
   `sqwsLiteralRate G m` is strictly positive on every nontrivial connected graph
   (`sqwsLiteralRate_pos_of_connected`).

3. **Appendix A Eq. (13) generator symbol (`main.tex:367`, `arXiv:2503.01762`)**:
   Appendix A (`main.tex:367`) prints the no-sink success probability as
   $P(\omega,\gamma,t) = \mathrm{Tr}(\mathcal{E}[\rho(t)]|m\rangle\langle m|)$ using the generator
   symbol $\mathcal{E}$ from Eq. (9) (`main.tex:157-158`). Because $\mathcal{E}[\rho(t)] =
   \frac{d}{dt}\rho(t)$, this literal formula gives the time derivative $\frac{d}{dt}P(\omega,
   \gamma,t)$ (`Papers.arxiv_2503_01762.hasDerivAt_noSinkSuccessProb_eq_literal_eq13`) and
   evaluates to $0 \neq 1/|V|$ at $t = 0, \omega = 0$
   (`Papers.arxiv_2503_01762.literal_eq13_ne_noSinkSuccessProb_at_zero`). The intended overlap
   $\mathrm{Tr}(\rho(t)|m\rangle\langle m|)$ is formalized as `noSinkSuccessProb` and proved to
   recover the CTQW search probability at $\omega = 0$ in
   `noSinkSuccessProb_omega_zero_eq_ctqwSearchProb`.

4. **Asymptotic convergence hypotheses and Laplacian conventions (`main.tex:136-138, 300`,
   `arXiv:2503.01762`)**:
   At `main.tex:300`, the paper states that as $t \to \infty$, the walker converges to the sink
   state $|\phi\rangle\langle\phi|$ with probability $1$. Making the standing hypotheses explicit,
   for every finite connected graph (`G.Connected`), nonzero classical rate (`rate ≠ 0`), positive
   sink coupling (`Γ > 0`), and $\omega > 0$, this holds for *any* initial density matrix
   (`tendsto_sqws_sinkProjector_of_omega_pos`). At $\omega = 0$ (purely coherent walk with sink),
   asymptotic absorption holds from the paper's uniform initial state `sqwsInitialState V`
   (`tendsto_sqwsState_sinkProjector_of_omega_zero`, unified in `tendsto_sqwsState_sinkProjector`),
   while arbitrary initial states need not converge due to antisymmetric dark eigenstates supported
   off $m$, witnessed on $K_3$ in `Papers.arxiv_2503_01762.exists_darkState_omega_zero_K3`.
   For the search Hamiltonian, `sqwsGenerator` uses analytical Eq. (6)'s unnormalized Laplacian
   $H_{m,\gamma} = L - \gamma|m\rangle\langle m|$ (`main.tex:136`), while Footnote 1's simulation
   normalization $I - L/\lambda_{\max}$ (`main.tex:138`) and its $[0, 1]$ spectrum are formalized
   separately via `normalizedLaplacian` and `normalizedLaplacian_eigenvalues_mem_Icc`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2503_01762` |
| :--- | :--- |
| Sec. II.A.1, Eqs. (1)–(2) (`main.tex:87-98`): CTRW & probability preservation | `IsProbDist`, `ctrwEvolution`, `isProbDist_ctrwEvolution` |
| Sec. II.A.2, Eq. (3) (`main.tex:103-106`): CTQW & unitarity | `ctqwOperator`, `ctqwState`, `ctqwOperator_mem_unitaryGroup`, `norm_ctqwState` |
| Sec. II.A.3, Eq. (4) (`main.tex:111-120`): QSW / GKSL master equation & $\omega \in \{0,1\}$ limits | `gkslGenerator`, `qswGenerator`, `qswGenerator_zero`, `qswGenerator_one`, `isDensityMatrix_lindbladSemigroup_qsw`, `ctrw_dissipator_diag_eq` |
| Sec. II.B.1, Eq. (5) (`main.tex:126-130`): Absorbing Laplacian & uniform distribution | `uniformDistribution`, `literalAbsorbingLaplacian`, `literalAbsorbingLaplacian_not_probPreserving_K3`, `literalAbsorbingLaplacian_exp_not_isProbDist_K3`, `absorbingLaplacian`, `isProbDist_exp_neg_smul_absorbingLaplacian` |
| Sec. II.B.2, Eqs. (6)–(7) & fn. 1 (`main.tex:135-142`): Search Hamiltonian, time rescaling & normalized Laplacian | `searchHamiltonian`, `searchHamiltonian_isHermitian`, `ctqwOperator_searchHamiltonian_time_rescaling`, `normalizedLaplacian`, `normalizedLaplacian_eigenvalues_mem_Icc`, `uniformSuperposition`, `ctqwSearchProb` |
| Sec. III.A.1, Eqs. (8)–(9) & fn. 2 (`main.tex:151-161`): Sink operator, SQWS master equation & density-matrix evolution | `sinkJumpOp`, `sinkSuperop`, `sqwsJumpOp`, `sqwsLiteralRate`, `sqwsGenerator`, `sqwsState`, `isDensityMatrix_sqwsState`, `sqws_dissipator_diag_eq`, `sqwsLiteralRate_pos_of_connected` |
| Sec. III.A.1, Eq. (10) & fn. 3 (`main.tex:165-168`): Transfer efficiency bounds & monotonicity | `sinkPop`, `transferEfficiency`, `monotoneOn_sinkPop_sqws`, `transferEfficiency_nonneg`, `transferEfficiency_lt_one`, `transferEfficiency_eq_zero_iff` |
| Sec. III.A.2 (`main.tex:238`): Vertex-transitivity invariance of SQWS | `IsVertexTransitive`, `transferEfficiency_iso`, `IsVertexTransitive.transferEfficiency_eq`, `IsVertexTransitive.transferEfficiency_literalRate_eq` |
| Sec. III.A.2 (`main.tex:244`): Regular/vertex-transitive metric identity & counterexample | `graphDensity`, `normalizedDegreeCentrality`, `IsVertexTransitive.graphDensity_eq_normalizedDegreeCentrality`, `vertexTransitive_density_ne_eccent_counterexample` |
| Table 1 (`main.tex:255-275`): Exact metrics for $K_N$, $C_N$, $Q_d$, $G_{s\times s}$, $S_{N-1}$, $W_{m+1}$, $PBT_d$, $P_N$, $L_{M,N}$, $T_{M,N}$ | `graphDensity_*`, `normalizedDegreeCentrality_*`, `eccent_*` in `GraphMetrics.lean` and `TopologyFamilies.lean` |
| Sec. III.A.3, Eqs. (11)–(12) (`main.tex:298-304, 332`): Asymptotic sink convergence, Von Neumann entropy, $t_S$, and $\ell_1$-coherence | `tendsto_sqwsState_sinkProjector`, `tendsto_sinkPop_sqwsState_one`, `tendsto_transferEfficiency_one`, `vonNeumannEntropy_eq_zero_iff_isPure`, `exists_zeroEntropy_ne_sink`, `l1Coherence`, `l1Coherence_sqwsInitialState`, `tendsto_l1Coherence_sqwsState_zero`, `tendsto_vonNeumannEntropy_sqwsState_zero`, `exists_max_vonNeumannEntropy_sqwsState` |
| Appendix A, Eq. (13) (`main.tex:365-369`): No-sink SQWS limit & Eq. (13) analysis | `noSinkSuccessProb`, `noSinkSuccessProb_omega_zero_eq_ctqwSearchProb`, `hasDerivAt_noSinkSuccessProb_eq_literal_eq13`, `literal_eq13_ne_noSinkSuccessProb_at_zero` |
| Appendix B.2 (`main.tex:430-453`): Ring-lattice transition $RL_{N,k}$ | `ringLattice`, `isVertexTransitive_ringLattice`, `ringLattice_two_eq_cycleGraph`, `ringLattice_eq_top_of_half_le`, `degree_ringLattice_even`, `eccent_ringLattice_even`, `graphDensity_ringLattice_mono`, `eccent_ringLattice_anti` |
| Intended-domain joint non-vacuity witness | `sqws_cycle4_intended_domain_witness` |
