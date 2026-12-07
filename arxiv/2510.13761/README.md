# Reduced Constant-Cost Implementations of Clifford Operations Using Global Interactions (`arXiv:2510.13761`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonathan Nemirovsky, Lee Peleg, Amit Ben Kish, and Yotam Shapira,
*"Reduced constant-cost implementations of Clifford operations using global interactions"*
(`arXiv:2510.13761`).

All analytical results in `main.tex` are formalized and verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
Three minor formula/notation discrepancies in the source text are
recorded with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes),
together with a scope note separating the numerical simulations of Fig. 1 from the formally proved
nuclear-norm identities and analytical upper bounds.

## Source & Attribution

- **Title**: *Reduced constant-cost implementations of Clifford operations using global interactions*
- **Author(s)**: Jonathan Nemirovsky, Lee Peleg, Amit Ben Kish, Yotam Shapira
- **Copyright**: Copyright © 2025 Jonathan Nemirovsky, Lee Peleg, Amit Ben Kish, Yotam Shapira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.13761 (`arXiv:2510.13761v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

The formalization organizes all declarations inside `namespace Papers.arxiv_2510_13761` across
seven leaf modules under `Papers/arxiv_2510_13761/` and reuses canonical upstream carriers from
`Mathlib` (`Matrix.symplecticGroup`, `Matrix.unitaryGroup`, `Matrix.IsHermitian.eigenvalues`, `GL`)
and `PaperLib` (`PaperLib.InformationTheory.Coding.StabilizerCode.Defs`,
`PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2510_13761/TausskyFactorization.lean` | Unconditional Taussky–Zassenhaus factorization over any field `K`, `ZMod 2` specialization, and symmetrizer characterization. |
| `Papers/arxiv_2510_13761/SymplecticDecomposition.lean` | Symplectic blocks (`sympZ`, `sympX`, `sympCX`, `sympCNOT`, `sympHadLayer`), 5-gate `XZXZX`/`ZXZXZ` identities, 3-gate symmetric reduction, Bravyi–Maslov factorization, 6-gate symplectic Clifford decomposition, and `n = 2` counterexamples. |
| `Papers/arxiv_2510_13761/CliffordGroup.lean` | `cliffordGroup n` on `PauliOp (Fin n)`, symplectic homomorphism `symplecticHom`, Pauli commutation criterion, and uniqueness up to single-qubit Pauli layers and unit-modulus global phase. |
| `Papers/arxiv_2510_13761/SingleQubitGates.lean` | Single-qubit embeddings (`singleQubitUnitary`), Hadamard layers (`hadLayerGate`), `R_Z^{1/2}`/`R_X^{1/2}` gates (`rotZHalfGate`, `rotXHalfGate`), and single-qubit Pauli-layer decompositions. |
| `Papers/arxiv_2510_13761/MultiqubitGates.lean` | Two-qubit `R_{ZZ}^{1/2}` and `CZ` gates, global Ising gates (`pureIsingZGate`), repaired `gczGate`/`gcxGate` satisfying Eq. (8), and counterexamples for literal Eqs. (1) and (6). |
| `Papers/arxiv_2510_13761/LinearReversibleGates.lean` | Linear reversible `-CX-` gates (`cxGate`), `cnotGate`, symplectic representations, and `≤ n²` CNOT synthesis via Gaussian elimination over `ZMod 2`. |
| `Papers/arxiv_2510_13761/MainTheorems.lean` | Native gate model (`NativeGate`, `evalCircuit`, `mqGateCount`), 5-gate `-CX-` / CNOT-sequence theorems, 3-gate symmetric `-CX-` theorem, 6-gate Clifford and Clifford-sequence theorems, nuclear-norm identities and `O(n^{3/2})` upper bounds, and non-degenerate `n = 2` witnesses. |

## Source-to-Formalization Map

| Source reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2510_13761` |
| :--- | :--- |
| Global multiqubit Clifford gates, Eq. (1) (`main.tex:82`) | `pureIsingZGate`, `gczGate`, `gcxGate`, `literalUmqZGate`, `literal_eqUmq_eqSUMQ_counterexample_one`, `literal_eqUmq_eqSUMQ_counterexample_two` |
| Bravyi–Maslov `-L-CX-CZ-L-CZ-L-` decomposition, Eq. (2) (`main.tex:91`) | `exists_symp_bravyiMaslov_decomp`, `clifford_bravyiMaslov_decomp` |
| Arbitrary Clifford / Clifford-sequence realization with `≤ 6` MQ gates (`main.tex:69, 93, 223`) | `exists_symp_six_mq_decomp`, `clifford_circuit_six_mq`, `clifford_sequence_six_mq`, `clifford_circuit_four_mq_of_symm_cx` |
| Linear reversible `-CX-` realization by `≤ n²` CNOT gates (`main.tex:95`) | `exists_cnot_list_eq_gl`, `exists_cnot_list_eq_cxGate` |
| Symplectic encoding & uniqueness up to Pauli layer, Eq. (3) (`main.tex:101-103`) | `pauliSympVec`, `cliffordGroup`, `symplecticHom`, `eq_mul_pauliLayer_of_symplecticHom_eq` |
| Symplectic form `Ω` & commutation condition, Eqs. (4)–(5) (`main.tex:107-116`) | `sympOmega`, `pauli_commute_iff_sympOmega`, `mem_symplecticGroup_iff_transpose_mul_sympOmega_mul`, `symplecticMat_mem_symplecticGroup` |
| Two-qubit `R_{Z_i Z_j}^{1/2}` & single-qubit `R_{Z_i}^{1/2}`, `R_{X_i}^{1/2}`, Eqs. (6)–(7) (`main.tex:125-146`) | `symplecticHom_rotZZHalfGate`, `symplecticHom_czGate`, `literal_eqSzz_counterexample`, `symplecticHom_rotZHalfGate`, `symplecticHom_rotXHalfGate` |
| Symplectic matrices of `U_MQ^{(Z)}(ξ)` and `U_MQ^{(X)}(ξ)`, Eq. (8) (`main.tex:151-160`) | `symplecticHom_gczGate`, `symplecticHom_gcxGate` |
| Symplectic matrices of `CNOT` & `-CX-`, Eqs. (9)–(10), (12) (`main.tex:165-188`) | `symplecticHom_cnotGate`, `symplecticHom_cxGate`, `sympCX_mem_symplecticGroup_iff` |
| Taussky–Zassenhaus factorization `B = S₂ S₁`, Eq. (19) (`main.tex:190, 287-292`) | `exists_isUnit_isSymm_mul_isSymm`, `exists_isSymm_isUnit_mul_of_isUnit`, `exists_symm_factorization_zmod_two`, `main_text_order_B_eq_S1_S2_counterexample` |
| 5-gate symplectic `-CX-` identities, Eqs. (13)–(14) (`main.tex:191-205, 294-555`) | `sympCX_eq_five_XZXZX`, `sympCX_eq_five_ZXZXZ`, `exists_sympCX_five_XZXZX`, `exists_sympCX_five_ZXZXZ` |
| 5-gate unitary `-CX-` & CNOT-sequence realizations, Eqs. (15)–(16) (`main.tex:70, 207-220`) | `cxGate_five_mq_XZXZX`, `cxGate_five_mq_ZXZXZ`, `cxGate_circuit_five_mq`, `cnot_sequence_five_mq`, `literal_eqMagic2_swapped_S2_counterexample`, `literal_eqMagic2_alter_swapped_S2_counterexample` |
| Symmetric `B` reduction to `≤ 3` MQ gates (`main.tex:225`) | `sympCX_eq_three_entangling_of_isSymm`, `cxGate_circuit_three_mq_of_isSymm` |
| Nuclear norm as `L¹` norm of eigenvalues, symmetrizer freedoms, permutation invariance & `O(n^{3/2})` analytical bounds (`main.tex:227-238`) | `nuclearNorm_eq_sum_abs_eigenvalues_of_isHermitian`, `symm_factorization_iff_symmetrizer`, `nuclearNorm_binaryMatrixReal_perm_conj`, `nuclearNorm_binaryMatrixReal_le`, `totalNuclearNormFive_le` |
| Non-degenerate `n = 2` witnesses | `nonSymm_cx_fin_two_witness`, `symm_swap_fin_two_witness`, `bell_clifford_fin_two_witness`, `nuclearNorm_fin_two_witness` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2510.13761`), we
identified three minor formula/notation discrepancies in the compiled source text, each of which
admits a clean repair preserving all main gate-count claims (5 multiqubit gates for any `-CX-` /
CNOT circuit, 3 when symmetric, and 6 for any Clifford operation):

1. **Diagonal rotation angle in Eq. (1) (`main.tex:82`) and diagonal entries in Eq. (6) (`main.tex:125`)**:
   - Conjugating $X_i$ by $R_{Z_i Z_j}^{1/2} = \exp(-i\frac{\pi}{4} Z_i Z_j)$ ($i \neq j$) maps
     $X_i \mapsto Y_i Z_j$, whose symplectic vector has both $Z_i$ and $Z_j$ components equal to $1$.
     Consequently, the lower-left block of $S(R_{Z_i Z_j}^{1/2})$ is
     $E_{i,i} + E_{j,j} + E_{i,j} + E_{j,i}$, whereas the matrix with lower-left block
     $E_{i,j} + E_{j,i}$ in Eq. (6) is the symplectic representation of $\mathrm{CZ}_{i,j}$
     (`symplecticHom_czGate`). This difference is witnessed by
     `Papers.arxiv_2510_13761.literal_eqSzz_counterexample`.
   - In literal Eq. (1) (`main.tex:82`), the diagonal terms use angle $\frac{\pi}{2}$:
     $\exp(-i\frac{\pi}{2} \xi_{kk} Z_k) = (-i Z_k)^{\xi_{kk}}$, which is a Pauli operator and
     therefore acts trivially on the symplectic representation. Thus the literal operator
     `literalUmqZGate ξ` has lower-left symplectic diagonal $\sum_{j \neq k} \xi_{kj} \pmod{2}$
     rather than $\xi_{kk}$ (`symplecticHom_literalUmqZGate`), as witnessed by
     `Papers.arxiv_2510_13761.literal_eqUmq_eqSUMQ_counterexample_one` ($n = 1$) and
     `Papers.arxiv_2510_13761.literal_eqUmq_eqSUMQ_counterexample_two` ($n = 2$).
   - **Repair**: As noted in the prose directly below Eq. (1) (`main.tex:85`), the generalized
     $\mathrm{CZ}$ gate `gczGate ξ` differs from the pure Ising gate `pureIsingZGate ξ` solely by a
     single-qubit $R_{Z_k}^{1/2}$ layer (`gczSingleQubitLayer ξ`, with per-qubit bit
     $\xi_{kk} + \sum_{j \neq k} \xi_{kj} \pmod{2}$), and `gcxGate ξ` is its Hadamard conjugate.
     These repaired gates satisfy Eq. (8) identically (`symplecticHom_gczGate`,
     `symplecticHom_gcxGate`) and require at most one multiqubit entangling gate each (`0` when
     $\xi$ is diagonal).

2. **Factor order `B = S₁ S₂` (`main.tex:190`) vs. `B = S₂ S₁` (`main.tex:287`)**:
   - The main text at `main.tex:190` writes $B = S_1 S_2$, whereas the Supplemental Material at
     `main.tex:287` writes $B = S_2 S_1$. Both five-gate symplectic formulas in Eqs. (13)
     and (14) (`main.tex:191-205`) evaluate to
     $\operatorname{diag}(S_2^{-1} S_1^{-1}, S_2 S_1)$, matching $B = S_2 S_1$. Because symmetric
     matrices over $\mathbb{F}_2$ need not commute, taking $B = S_1 S_2$ does not match the
     right-hand side of Eq. (13), as witnessed by
     `Papers.arxiv_2510_13761.main_text_order_B_eq_S1_S2_counterexample`.
   - **Repair**: We adopt the Supplemental Material convention $B = S_2 S_1$ (`main.tex:287`),
     under which both Eqs. (13) and (14) hold unconditionally
     (`sympCX_eq_five_XZXZX`, `sympCX_eq_five_ZXZXZ`).

3. **Swapped `S₂` and `S₂⁻¹` in literal Eqs. (15) and (16) (`main.tex:209`, `main.tex:217`) and cross-reference typos (`main.tex:93, 223`)**:
   - Relative to the verified symplectic identities in Eqs. (13) and (14), the
     first two gate arguments in literal Eq. (15) (`main.tex:209`) swap $S_2^{-1}$ and
     $S_2$, and similarly literal Eq. (16) (`main.tex:217`) swaps $S_2$ and $S_2^{-1}$.
     Both literal forms fail at the symplectic level for non-involutory symmetric $S_2$, as
     witnessed by `Papers.arxiv_2510_13761.literal_eqMagic2_swapped_S2_counterexample` and
     `Papers.arxiv_2510_13761.literal_eqMagic2_alter_swapped_S2_counterexample`. In addition,
     `main.tex:93` cites Eq. (3) where Eq. (2) is intended, and
     `main.tex:223` cites Eq. (15) where Eq. (16) is the
     decomposition ending with $U_{\mathrm{MQ}}^{(Z)}$.
   - **Repair**: Restoring the argument order from Eqs. (13) and (14) and
     including the unit-modulus global phase $\omega$ ($\|\omega\| = 1$) yields exact unitary
     equalities (`cxGate_five_mq_XZXZX`, `cxGate_five_mq_ZXZXZ`) and the headline 5-gate `-CX-`
     and 6-gate Clifford circuit bounds (`cxGate_circuit_five_mq`, `clifford_circuit_six_mq`).

4. **Scope of the Fig. 1 numerical study (`main.tex:227-238`)**:
   - Fig. 1 reports empirical total nuclear norms $\Omega_{\mathrm{nuc}}$ obtained by running a
     heuristic graph-walker search on random linear reversible instances ($3 \le n \le 63$) and
     fitting a power law $\Omega_{\mathrm{nuc}} \propto n^\beta$. Those randomized experimental
     measurements are outside deductive formalization; instead, we formally prove the mathematical
     properties discussed in `main.tex:227-231`: equality of the nuclear norm and the $L^1$ norm of
     eigenvalues for real symmetric matrices (`nuclearNorm_eq_sum_abs_eigenvalues_of_isHermitian`),
     invariance of the nuclear norm under virtual qubit permutations
     (`nuclearNorm_binaryMatrixReal_perm_conj`), the symmetrizer characterization of factorization
     degrees of freedom (`symm_factorization_iff_symmetrizer`), and the rigorous worst-case
     analytical upper bounds $\|\xi\|_* \le n\sqrt{n}$ (`nuclearNorm_binaryMatrixReal_le`) and
     $\sum_{k=0}^{4} \|\xi_k\|_* \le 5 n\sqrt{n}$ (`totalNuclearNormFive_le`).
