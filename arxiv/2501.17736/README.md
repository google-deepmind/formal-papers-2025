# Winning Rates of $(n,k)$ Quantum Coset Monogamy Games (`arXiv:2501.17736v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Missing global phase $(-1)^{x \cdot z}$ in Hadamard dual identity (`Allerton2025.tex:159`, `arXiv:2501.17736v2`, Section 2)**:
   - **Original statement**: $H^{\otimes n}\ket{W_{x,z}} = \ket{(W^\perp)_{z,x}}$.
   - **Corrected identity**: $H^{\otimes n}\ket{W_{x,z}} = (-1)^{x \cdot z}\ket{(W^\perp)_{z,x}}$ (formalized as `Papers.arxiv_2501_17736.hadamardOp_cosetState` in `Papers/arxiv_2501_17736/CosetStates.lean`), because $H^{\otimes n}(X^x Z^z \ket{W}) = (Z^x X^z) H^{\otimes n}\ket{W} = (-1)^{x \cdot z} X^z Z^x \ket{W^\perp}$.
   - **Counterexample**: For $n = 1$, $k = 0$, $W = \{0\}$, and $x = z = (1)$, $x \cdot z = 1$ gives $H\ket{W_{(1),(1)}} = -\ket{(W^\perp)_{(1),(1)}} \neq \ket{(W^\perp)_{(1),(1)}}$ (formalized as `Papers.arxiv_2501_17736.hadamardOp_cosetState_counterexample` in `Papers/arxiv_2501_17736/CosetStates.lean`).
   - **Impact**: None on density-operator identities or main results. Conjugating the rank-one coset projector cancels the global sign ($H^{\otimes n}\ket{W_{x,z}}\bra{W_{x,z}}H^{\otimes n} = \ket{(W^\perp)_{z,x}}\bra{(W^\perp)_{z,x}}$, `hadamardOp_conj_rankOne_cosetState`), so the duality symmetry $p_{n-k, n} = p_{k, n}$ (`optCosetGameWinProb_symm`) and Theorems 1–2 hold unchanged.

## Source & Attribution

- **Title**: *Winning Rates of $(n,k)$ Quantum Coset Monogamy Games*
- **Author(s)**: Michael Schleppy, Emina Soljanin
- **Copyright**: Copyright © 2025 Michael Schleppy, Emina Soljanin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17736 (`arXiv:2501.17736v2`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers **all** sections, definitions, lemmas, and main theorems of Michael Schleppy and Emina Soljanin, *"Winning Rates of $(n,k)$ Quantum Coset Monogamy Games"* (`arXiv:2501.17736v2`, compiled source `Allerton2025.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

1. **Binary Grassmannians, Coset Representatives, and Subspace Permutations (`SubspacePermutations.lean`)**:
   - Models $\mathrm{Gr}_2(n, k)$ as `BinSubspace n k`, the standard dot-product bilinear form on $\mathbb{F}_2^n$, the dual subspace $W^\perp \in \mathrm{Gr}_2(n, n - k)$ (`dualSubspace`), and coset representative sets $\mathrm{CS}(W)$ (`cosetReps`).
   - Proves the subspace intersection enumeration formula $f(n, k, m) = 2^{(k-m)^2}\binom{n-k}{k-m}_2\binom{k}{m}_2$ (`card_binSubspace_finrank_inf_eq`, Lemma 3), the existence of $f(n, k, m)$ mutually orthogonal permutations on $\mathrm{Gr}_2(n, k)$ with the $m$-intersection property via Petersen's $2$-factorization (`exists_orthogonal_perms_m_intersection`, Lemma 4), and the full partition into $\binom{n}{k}_2$ mutually orthogonal permutations (`exists_orthogonal_perms_all`).

2. **Hilbert-Space Operator Norm Inequalities (`OperatorNormSum.lean`)**:
   - Proves orthogonal-block operator norm bounds (`norm_sum_le_of_pairwise_orthogonal_range_domain`, `norm_sum_le_of_orthogonal_blocks`), Loewner monotonicity of projection products (`norm_comp_le_of_isStarProjection_le`), and the Tomamichel–Fehr norm-of-sum inequality (`norm_sum_le_of_mutuallyOrthogonalPerms` and `norm_sum_le_of_isStarProjection_of_mutuallyOrthogonalPerms`, Lemma 1).

3. **$n$-Qubit Coset States, Hadamard Duality, and Coset Projector Overlap (`CosetStates.lean`)**:
   - Constructs the $n$-qubit state space `QubitVec n`, computational basis `compKet`, Pauli operators `pauliX`, `pauliZ`, subspace states $\ket{W}$ (`subspaceState`), and coset states $\ket{W_{x,z}}$ (`cosetState`), proving the Pauli representation (Eq. 2), general inner-product magnitude formula $|\langle V_{x,z} \mid W_{x',z'} \rangle|$ (`norm_inner_cosetState`, Eq. 3), and orthonormality (`cosetBasis`).
   - Defines the $n$-qubit Hadamard operator `hadamardOp`, proves self-adjointness, involutivity, and the Hadamard dual identity $H^{\otimes n}\ket{W_{x,z}} = (-1)^{x \cdot z}\ket{(W^\perp)_{z,x}}$ (`hadamardOp_cosetState`).
   - Proves the projector product norm bound $\|\sum_{x \in \mathrm{CS}(V)} \ket{V_{x,z}}\bra{V_{x,z}} \sum_{z' \in \mathrm{CS}(W^\perp)} \ket{W_{x',z'}}\bra{W_{x',z'}}\| \le \sqrt{2^{\dim(V \cap W) - k}}$ (`norm_sum_rankOne_cosetState_mul_le`, Lemma 2).

4. **Combinatorial Winning-Probability Sums & Asymptotic Winning-Rate Decay (`WinningRateBounds.lean`)**:
   - Defines $g(n, k)$ (`cosetWinBoundSum`), the unentangled value expression (`unentangledWinProbVal`), and the winning rate $\omega(R)$ (`winningRate`), establishing $k \leftrightarrow n - k$ duality symmetry (`cosetWinBoundSum_symm`), the consecutive-term ratio bound $9 f(n, k, k-m) \le 2 f(n, k, k-m-1)$ (`nine_mul_winTerm_le_two_mul_winTerm_succ`), exponential decay bounds (`cosetWinBoundSum_le_const_mul`, `unentangledWinProbVal_le_const_mul`), and the asymptotic winning-rate inequality $\omega(R) \le 2^{-\frac{1}{2} R^*}$ (`winningRate_le`).

5. **Finite-Dimensional Quantum Channels, Choi–Jamiołkowski, Purification & Naimark Dilation (`QuantumDilation.lean`)**:
   - Formalizes density operators (`IsDensityOp`), POVMs (`IsPOVM`), PVMs (`IsPVM`), and CPTP quantum channels (`IsQuantumChannel`), proving the Choi–Jamiołkowski expectation identity on coset states (`choiJamiolkowski_coset_eq`), finite-dimensional purification (`exists_purification`), and unitary Naimark dilation (`exists_unitary_naimark_dilation`).

6. **$(n,k)$ Coset Monogamy Game & Pure-State PVM Reduction (`CosetMonogamyGame.lean`)**:
   - Formalizes Protocol 1 (`CosetMonogamyStrategy`, `cosetGameWinProb`), its equivalence with the uniform-sampling procedure (`cosetGameWinProb_eq_protocol_expectation`) and the extended non-local game (`cosetGameWinProb_eq_extendedGameWinProb`), and the purification and Naimark dilation reduction (`extendedGameWinProb_eq_purePVMGameWinProb`).

7. **Projector Norm Bounds & Finite-$(n,k)$ Upper Bound (`ProjectorNormBounds.lean`)**:
   - Constructs the tripartite projectors $\Pi^W, P^V, Q^W$ (`piOp`, `pOp`, `qOp`), proves projection monotonicity (`piOp_le_pOp`, `piOp_le_qOp`), subspace-intersection norm bounds (`norm_pOp_comp_qOp_le`, `norm_piOp_comp_piOp_le`), and the finite-$(n,k)$ upper bound $p_{\mathrm{win}}(S) \le g(n,k)$ (`cosetGameWinProb_le_cosetWinBoundSum`, `cosetGameWinProb_le_one`).

8. **Explicit Strategies & Lower Bounds (`ConcreteStrategies.lean`)**:
   - Constructs the trivial depolarizing strategy achieving $2^{-n}$ (`trivialStrategy`, `cosetGameWinProb_trivialStrategy`) and the computational-basis strategy achieving $2^{-k}$ (`compBasisStrategy`, `cosetGameWinProb_compBasisStrategy`).

9. **Optimal Winning Probability, Duality & Theorem 1 (`OptimalWinProbability.lean`)**:
   - Defines $p_{k,n}$ (`optCosetGameWinProb`), establishes $2^{-\min\{k, n-k\}} \le p_{k,n} \le g(n,k)$, proves Hadamard–SWAP duality symmetry $p_{n-k,n} = p_{k,n}$ (`dualStrategy`, `cosetGameWinProb_dualStrategy`, `optCosetGameWinProb_symm`), proves **Theorem 1** ($\omega(R) \le 2^{-\frac{1}{2} R^*}$, `cosetGame_winningRate_le`), and derives the $R = 1/2$ specialization bounds $2^{-k} \le p_{k, 2k} \le C \cdot 2^{-k/2}$ (`optCosetGameWinProb_half_bounds`).

10. **Deterministic Unentangled Strategies & Theorem 2 (`UnentangledStrategies.lean`)**:
    - Defines deterministic unentangled strategies (`unentangledStrategyOp`, `unentangledStrategyWinProb`, `optUnentangledWinProb`), proves explicit achievability at $f = g = 0$ via the eigenvector $\sum_{W \in \mathrm{Gr}_2(n, k)} \ket{W}$ (`unentangledZeroEigenvec`, `unentangledStrategyWinProb_zero_zero`), and proves **Theorem 2** ($p_{\mathrm{opt}}^u(n,k) = \frac{1}{N}\sum_{m=0}^k 2^{m^2}\binom{n-k}{m}_2\binom{k}{m}_2 2^{-m} \le \frac{23}{5}\cdot 2^{-\min\{k, n-k\}}$, `optUnentangledWinProb_eq` and `optUnentangledWinProb_bound`).

11. **Separable Extended Non-Local Game Strategies (`SeparableExtendedGame.lean`)**:
    - Defines separable tripartite states across the $A \mid BC$ cut (`IsSeparableTripartiteState`), proves that every separable extended-game strategy is bounded above by $p_{\mathrm{opt}}^u(n, k)$ (`extendedGameWinProb_separable_le`), and establishes equality of the separable extended-game optimum and the deterministic unentangled optimum (`optSeparableExtendedWinProb_eq`).

## Section-to-Module Mapping

| Source Location (`Allerton2025.tex`) | Formalized Declarations | Lean Module |
| --- | --- | --- |
| Sec. 2, Lemma 3 | `BinSubspace`, `dualSubspace`, `cosetReps`, `card_binSubspace_finrank_inf_eq` | [`SubspacePermutations.lean`](Papers/arxiv_2501_17736/SubspacePermutations.lean) |
| Sec. 2, Lemma 4 | `exists_orthogonal_perms_m_intersection`, `exists_orthogonal_perms_all` | [`SubspacePermutations.lean`](Papers/arxiv_2501_17736/SubspacePermutations.lean) |
| Sec. 2, Lemma 1, Eq. (4) & Sec. 4 | `norm_sum_le_of_mutuallyOrthogonalPerms`, `norm_comp_le_of_isStarProjection_le`, `norm_sum_le_of_orthogonal_blocks` | [`OperatorNormSum.lean`](Papers/arxiv_2501_17736/OperatorNormSum.lean) |
| Sec. 2, Eqs. (1)–(3), Hadamard dual, Lemma 2 | `subspaceState`, `cosetState`, `norm_inner_cosetState`, `hadamardOp_cosetState`, `hadamardOp_cosetState_counterexample`, `norm_sum_rankOne_cosetState_mul_le` | [`CosetStates.lean`](Papers/arxiv_2501_17736/CosetStates.lean) |
| Sec. 4 & Sec. 5: $g(n,k)$, ratio & decay bounds, $\omega(R)$ | `cosetWinBoundSum`, `nine_mul_winTerm_le_two_mul_winTerm_succ`, `cosetWinBoundSum_le_const_mul`, `winningRate_le` | [`WinningRateBounds.lean`](Papers/arxiv_2501_17736/WinningRateBounds.lean) |
| Sec. 3–4: CPTP channels, Choi–Jamiołkowski (Eq. 6), purification, Naimark dilation | `IsQuantumChannel`, `choiState`, `choiJamiolkowski_coset_eq`, `exists_purification`, `exists_unitary_naimark_dilation` | [`QuantumDilation.lean`](Papers/arxiv_2501_17736/QuantumDilation.lean) |
| Sec. 3, Eqs. (5)–(6): strategy & PVM reduction | `CosetMonogamyStrategy`, `cosetGameWinProb`, `cosetGameWinProb_eq_protocol_expectation`, `extendedGameWinProb_eq_purePVMGameWinProb` | [`CosetMonogamyGame.lean`](Papers/arxiv_2501_17736/CosetMonogamyGame.lean) |
| Sec. 3–4, Eqs. (7)–(9): projector norms & finite-$(n,k)$ bound | `piOp`, `pOp`, `qOp`, `norm_pOp_comp_qOp_le`, `cosetGameWinProb_le_cosetWinBoundSum`, `cosetGameWinProb_le_one` | [`ProjectorNormBounds.lean`](Papers/arxiv_2501_17736/ProjectorNormBounds.lean) |
| Sec. 3 & Sec. 6: explicit strategies achieving $2^{-n}$ and $2^{-k}$ | `trivialStrategy`, `cosetGameWinProb_trivialStrategy`, `compBasisStrategy`, `cosetGameWinProb_compBasisStrategy` | [`ConcreteStrategies.lean`](Papers/arxiv_2501_17736/ConcreteStrategies.lean) |
| Sec. 4–6: $p_{k,n}$, duality $p_{n-k,n} = p_{k,n}$, Theorem 1, $R=1/2$ bounds | `optCosetGameWinProb`, `optCosetGameWinProb_symm`, `cosetGame_winningRate_le`, `optCosetGameWinProb_half_bounds` | [`OptimalWinProbability.lean`](Papers/arxiv_2501_17736/OptimalWinProbability.lean) |
| Sec. 5, Eq. (10) & Theorem 2 | `unentangledStrategyOp`, `unentangledStrategyWinProb_zero_zero`, `optUnentangledWinProb_eq`, `optUnentangledWinProb_bound` | [`UnentangledStrategies.lean`](Papers/arxiv_2501_17736/UnentangledStrategies.lean) |
| Sec. 5: separable tripartite states & extended-game optimality | `IsSeparableTripartiteState`, `extendedGameWinProb_separable_le`, `optSeparableExtendedWinProb_eq` | [`SeparableExtendedGame.lean`](Papers/arxiv_2501_17736/SeparableExtendedGame.lean) |

See `## Formalization Notes` for the minor global-phase clarification at `Allerton2025.tex:159`.
