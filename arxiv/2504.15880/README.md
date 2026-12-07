# On Key Exchange Protocol Based on Two-Side Multiplication Action

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alvaro Otero Sanchez, *On key exchange protocol based on Two-side
multiplication action* (`arXiv:2504.15880v2`).

## Source & Attribution

- **Title**: *On key exchange protocol based on Two-side multiplication action*
- **Author(s)**: Alvaro Otero Sanchez
- **Copyright**: Copyright © 2025 Alvaro Otero Sanchez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.15880 (`arXiv:2504.15880v2`); arXiv cs.CR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This formalization covers all definitions, cryptographic protocols, hardness problems, lemmas,
propositions, and theorems of `arXiv:2504.15880v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **General linear cryptanalysis of two-sided semiring action key exchange (Section 1)**:
   - Left and right semimodules over a semiring $S$ (Definition 1.1) and their equivalence with
     Mathlib's `Module S M` and `Module Sᵐᵒᵖ M` (`moduleOfIsLeftSemimoduleAction`,
     `moduleOfIsRightSemimoduleAction`).
   - Two-sided action key exchange over commutative subsets $T_1, T_2 \subseteq S$ (Protocol 1.2),
     including the central polynomial commutative sets $C[M_0] = \{\sum_{j=0}^{m-1} r_j M_0^j :
     r_j \in Z(S)\}$ and shared-key agreement
     $A_1 pk_2 A_2 = A_1 B_1 M B_2 A_2 = B_1 A_1 M A_2 B_2 = B_1 pk_1 B_2$.
   - The Semiring Action Problem (SAP, Problem 1.3), the Diffie-Hellman problem over a semiring
     (Problem 1.4), and the decisional problem over a semiring (Problem 1.5), together with the
     reduction from Diffie-Hellman shared-key recovery to SAP.
   - The general bilinear expansion, existence of a central solution, and key-recovery attack over
     the center `Subsemiring.center S` (Equations (1)–(7)), proving that any central solution
     $z_{ij} \in Z(S)$ of $A_1 M A_2 = \sum_{i, j} z_{ij} L_i^1 M L_j^2$ recovers the shared secret
     key via $\sum_{i, j} z_{ij} L_i^1 V L_j^2 = B_1 A_1 M A_2 B_2 = A_1 B_1 M B_2 A_2$, together
     with a non-commutative $2 \times 2$ matrix non-vacuity witness.

2. **Cryptanalysis of the digital semiring circulant key exchange (Section 2.1)**:
   - The digits semiring $(W, \oplus, \otimes)$ on $W = \mathbb{N} \cup \{\infty\}$ with base-10
     digit sum $\delta$ (Definition 2.1), its induced linear order $\leq_W$, `CommSemiring` and
     `AddIdempSemiring` instances, and the inequality $a \otimes b \leq_W a, b$ (Lemma 2.9).
   - Matrix semirings $\mathrm{Mat}_n(R)$ (Definition 2.2), circulant matrices $\mathrm{Circ}_n(R)$
     (Definition 2.3), commutativity of $\mathrm{Circ}_n(R)$ (Theorem 2.4), the canonical circulant
     basis $C_i = \mathrm{Circ}(e_i)$, Protocol 2.5, the Matrix Action Problem (Problem 2.6), and
     its equivalence with a quadratic polynomial system over $W$ (Proposition 2.7 and Equation (8)).
   - Maximal solutions of linear systems over additively idempotent semirings (Definition 2.8 and
     Theorem 2.10), the explicit closed-form maximum
     `digitsComponentMax` of each component upper-bound set $T_i$ in $W$, the closed-form
     shared-key recovery theorem (`digital_attack_key_recovery`), and a $2 \times 2$ non-vacuity
     witness over $W$.

3. **Cryptanalysis of twisted group ring and dihedral group algebra key exchange (Section 2.2)**:
   - Right and left adjoint maps on subsets of a semigroup (Definition 2.11) and the Extended
     Diffie-Hellman key exchange protocol for a semigroup action (Protocol 2.12).
   - Normalized $2$-cocycles (Definition 2.13), twisted group rings $K^\alpha G$ (Definition 2.14)
     modeled on `TauCeti.twistedMonoidAlgebra`, commutativity and commutative subalgebra/ring
     structure of $T_1 = K C$ (Lemma 2.15), base-field bases $\{v_i \overline{g}\}$ of $K C$,
     Protocol 2.16, and the linear key-recovery attack with an adjoint operator (Equations (11)–(12)).
   - The dihedral twisted group ring $K^\alpha D_{2m}$ on Mathlib's `DihedralGroup m` with cocycle
     $\alpha(x^i, x^j y^k) = 1$ and $\alpha(x^i y, x^j y^k) = t^j$ for an $m$-th root of unity
     $t \in K^\times$, the $K$-linear star operator $h^*$ (Definition 2.17), the submodules
     $R_1, R_2, A_1, A_2$, the internal direct-sum decomposition $R = R_1 \oplus R_2$
     (`isCompl_dihedralR1_dihedralR2`), all three identities of Proposition 2.18, the dihedral key
     exchange protocol, explicit $K$-bases and $\mathbb{F}_p$-bases of $R_1$ and $A_2$ for both odd
     and even $m$ (Equations (13)–(15)), end-to-end linear cryptanalysis
     (`dihedral_full_cryptanalysis_odd`, `dihedral_full_cryptanalysis_even`), and concrete
     finite-field `AdjoinRoot` non-vacuity witnesses over $\mathbb{F}_4$ ($m = 3$) and
     $\mathbb{F}_9$ ($m = 4$).

## Section-to-Module Mapping

| Paper Section (`arXiv:2504.15880v2`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1: General attack against two-side action | `Papers/arxiv_2504_15880/TwoSidedAction.lean` | `IsLeftSemimoduleAction`, `IsRightSemimoduleAction`, `moduleOfIsLeftSemimoduleAction`, `moduleOfIsRightSemimoduleAction`, `IsCommutativeSet`, `centralPolynomialSet`, `isCommutativeSet_centralPolynomialSet`, `twoSidedPublicKey`, `aliceSharedKey_eq_bobSharedKey`, `IsSAPSolution`, `IsSemiringDiffieHellmanKey`, `SemiringDecisionalProblem`, `diffieHellman_of_isSAPSolution`, `twoSidedPublicKey_centerLinearComb`, `general_attack_key_recovery`, `general_attack_exists_solution`, `exists_nontrivial_matrix_twoSidedAttack` |
| Section 2.1: Digital semiring and circulant matrices | `Papers/arxiv_2504_15880/DigitalSemiring.lean` | `natDigitSum`, `DigitsSemiring`, `DigitsSemiring.add_eq_ite`, `DigitsSemiring.mul_eq_ite`, `DigitsSemiring.mul_le_left`, `DigitsSemiring.mul_le_right`, `circulantSubsemiring`, `circulantSubsemiring_mul_comm`, `circulantBasis`, `circulant_eq_sum_smul_circulantBasis` |
| Section 2.1: Digital protocol, maximal solutions, and cryptanalysis | `Papers/arxiv_2504_15880/DigitalProtocol.lean` | `digitalKeyExchange_agreement`, `IsMAPSolution`, `MatrixActionProblem`, `map_iff_quadratic_system`, `IsMaximalLinearSolution`, `isMaximalLinearSolution_iff_natLE`, `isMaximalLinearSolution_of_componentMax`, `isMaximalLinearSolution_of_addIdempSemiring`, `digitsComponentMax`, `digitsComponentMax_isMaximalLinearSolution`, `errata_digitSum_tie_not_upper_bound`, `errata_unfiltered_min_not_solution`, `digital_attack_key_recovery`, `exists_nontrivial_digital_attack` |
| Section 2.2: Adjoint operators and twisted group rings | `Papers/arxiv_2504_15880/TwistedGroupRing.lean` | `IsRightAdjointOn`, `IsLeftAdjointOn`, `extendedDH_key_agreement`, `IsNormalizedTwoCocycle`, `isNormalizedTwoCocycle_iff_isFactorSet`, `twistedTerm_mul_twistedTerm`, `twistedSpan_mul_comm`, `twistedSubalgebra`, `commRingTwistedSubalgebra_of_subset_center`, `twistedSpanBasis`, `twistedGroupRing_key_agreement`, `adjoint_attack_key_recovery`, `exists_adjointBilinearExpansion_eq` |
| Section 2.2: Dihedral twisted group ring, direct sum, and Proposition 2.18 | `Papers/arxiv_2504_15880/DihedralProtocol.lean` | `dihedralCocycle`, `instIsFactorSetDihedralCocycle`, `dihedralStar`, `dihedralR1Submodule`, `dihedralR2Submodule`, `dihedralA1Submodule`, `dihedralA2Submodule`, `isCompl_dihedralR1_dihedralR2`, `dihedralR1Subalgebra`, `commRingDihedralR1Subalgebra`, `dihedralR1_mul_comm`, `dihedralA2_mul_star_comm`, `dihedralA2_star_mul_comm`, `dihedralA1_mul_dihedralA2`, `dihedralKeyExchange_agreement`, `dihedral_attack_key_recovery` |
| Section 2.2: Explicit $K$- and $\mathbb{F}_p$-bases (Equations (13)–(15)) and end-to-end dihedral attack | `Papers/arxiv_2504_15880/DihedralBasis.lean` | `dihedralSymRefl`, `dihedralR1KBasis`, `dihedralA2KBasisOdd`, `dihedralA2KBasisEven`, `dihedralR1FBasis`, `dihedralA2FBasisOdd`, `dihedralA2FBasisEven`, `powerBasisOfPrimitiveRoot`, `dihedral_attack_exists_solution_odd`, `dihedral_full_cryptanalysis_odd`, `dihedral_attack_exists_solution_even`, `dihedral_full_cryptanalysis_even` |
| Section 2.2: Basis-formula counterexamples and finite-field witnesses ($\mathbb{F}_4, \mathbb{F}_9$) | `Papers/arxiv_2504_15880/DihedralExamples.lean` | `errata_dihedralA2_missing_y`, `errata_dihedralA2_even_missing_midpoint`, `errata_dihedralA2_odd_swapped_formula`, `F4Poly`, `irreducible_F4Poly`, `tF4`, `exists_nontrivial_dihedral_attack_odd`, `F9Poly`, `irreducible_F9Poly`, `tF9`, `exists_nontrivial_dihedral_attack_even` |
| Umbrella module | `Papers/arxiv_2504_15880.lean` | Re-exports all seven modules |

## Formalization Notes

Three minor statement slips in `Arkiv.tex` (`arXiv:2504.15880v2`) are
repaired in the formalization while proving every downstream cryptanalysis theorem in full:

1. **Digit-sum tie condition in Section 2.1 (`Arkiv.tex:267`, `arXiv:2504.15880v2`)**:
   - The prose on line 267 states that if $\delta(a) \leq \delta(y)$, then $x \otimes a \leq_W y$
     for all $x \in W$. In the tie case $\delta(a) = \delta(y)$ with $y <_N a$, the tie-breaking
     rule of Definition 2.1 yields $y <_W a$, so taking $x = \infty$ gives $x \otimes a = a
     \not\leq_W y$.
   - **Counterexample**: `Papers.arxiv_2504_15880.errata_digitSum_tie_not_upper_bound` in
     `Papers/arxiv_2504_15880/DigitalProtocol.lean` (with $a = 10_W$, $y = 1_W$, $x = \infty$).
   - **Repaired condition**: The exact necessary and sufficient condition for
     $\forall x \in W,\, x \otimes a \leq_W y$ is $a \leq_W y$, formalized in
     `Papers.arxiv_2504_15880.DigitsSemiring.mul_le_iff` and
     `Papers.arxiv_2504_15880.mul_add_eq_right_iff_le_digitsCoordBound`.

2. **Active-coordinate minimum in $\max T_i$ over the digits semiring $W$ (`Arkiv.tex:269-274`, `arXiv:2504.15880v2`)**:
   - For a linear system $X H = Y$ over $W = \mathbb{N} \cup \{\infty\}$ and
     $T_i = \{x \in W : x \otimes H_i \oplus Y = Y\}$, the displayed formula on lines 269–273 writes
     $\max T_i = \infty$ if $H_i \leq_W Y$ and $\min_W Y$ otherwise. For a single scalar equation
     ($Y \in W$), $\min_W Y = Y$ matches $\max T_i$ (`Papers.arxiv_2504_15880.digitsComponentMax_unit`).
     For a multi-coordinate vector or matrix system $H_i, Y \in W^\kappa$, only the active
     coordinates $\{k \in \kappa : Y_k <_W H_{i,k}\}$ constrain $x$, so an inactive small entry
     (such as $Y_0 = 0_W$ where $H_{i,0} = 0_W \leq_W Y_0$) makes the unfiltered minimum
     $\min_{k \in \kappa} Y_k$ strictly smaller than $\max T_i$, and it need not solve $X H = Y$.
   - **Counterexample**: `Papers.arxiv_2504_15880.errata_unfiltered_min_not_solution` in
     `Papers/arxiv_2504_15880/DigitalProtocol.lean` (with $H_0 = (0_W, 3_W)$ and
     $Y = 2_W \otimes H_0 = (0_W, 2_W)$, where $\max T_0 = 2_W$ solves $x_0 \otimes H_0 = Y$ while
     $\min_W Y = 0_W$ yields $0_W \otimes H_0 = (0_W, 0_W) \neq Y$).
   - **Repaired characterization and downstream attack**:
     `Papers.arxiv_2504_15880.digitsComponentMax`
     ($\inf_{k \in \kappa}^{\leq_W} \mathrm{digitsCoordBound}(H_{i,k}, Y_k)$),
     `Papers.arxiv_2504_15880.mem_componentUpperSet_iff_le_digitsComponentMax`,
     `Papers.arxiv_2504_15880.digitsComponentMax_isMaximalLinearSolution`, and
     `Papers.arxiv_2504_15880.digital_attack_key_recovery`.

3. **Explicit $\mathbb{F}_p$-bases of $A_2$ in Section 2.2 (`Arkiv.tex:446-454`, Equations (14)–(15), `arXiv:2504.15880v2`)**:
   - The displayed basis sets for $A_2 \leq R_2 = K^\alpha C_m y$ in Equations (14) and (15) omit
     the right reflection factor $y$ (writing elements in $R_1 = K C_m$ instead of $R_2$) and swap
     the parity labels ("if $m$ is even" vs. "if $m$ is odd"), placing the midpoint term
     $t^i x^{m/2}$ in the odd-$m$ branch instead of the even-$m$ branch.
   - **Counterexamples**:
     - `Papers.arxiv_2504_15880.errata_dihedralA2_missing_y` in
       `Papers/arxiv_2504_15880/DihedralExamples.lean` ($1 = t^0 x^0 \in R_1 \setminus R_2$, hence
       $1 \notin A_2$).
     - `Papers.arxiv_2504_15880.errata_dihedralA2_even_missing_midpoint` (for even $m = 4$,
       $x^2 y \in A_2$ lies outside the $K$-span of the $y$-restored literal "even" formula
       $\{y, (x + x^3) y\}$).
     - `Papers.arxiv_2504_15880.errata_dihedralA2_odd_swapped_formula` (for odd $m = 3$,
       integer division $3 / 2 = 1$ gives $x y \notin A_2$, while dropping $x^{m/2}$ leaves only
       $\{y\}$, which omits $(x + x^2) y \in A_2$).
   - **Repaired bases and downstream attack**: Multiplying every generator on the right by $y$ and
     matching each branch to its true parity yields exact $\mathbb{F}_p$-bases
     `Papers.arxiv_2504_15880.dihedralA2FBasisOdd` (for odd $m$:
     $\{t^i y\} \cup \{t^i (x^j + x^{m-j}) y : 1 \le j \le \lfloor (m-1)/2 \rfloor\}$) and
     `Papers.arxiv_2504_15880.dihedralA2FBasisEven` (for even $m$:
     $\{t^i y, t^i x^{m/2} y\} \cup \{t^i (x^j + x^{m-j}) y : 1 \le j \le \lfloor (m-2)/2 \rfloor\}$),
     establishing the full end-to-end cryptanalysis in
     `Papers.arxiv_2504_15880.dihedral_full_cryptanalysis_odd` and
     `Papers.arxiv_2504_15880.dihedral_full_cryptanalysis_even`.
