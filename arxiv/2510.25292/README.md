# Identifying Kronecker Product Factorizations (`arXiv:2510.25292`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Identifying Kronecker product factorizations*
- **Author(s)**: Yannis Voet, Leonardo De Novellis
- **Copyright**: Copyright © 2026 Yannis Voet, Leonardo De Novellis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25292 (`arXiv:2510.25292v1`); DOI: https://doi.org/10.1016/j.laa.2026.07.016; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, worked examples,
and application theorems from `Article.tex` (`arXiv:2510.25292`)
are formalized in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), using canonical upstream carriers (`BoolSemifield`, `Matrix.kroneckerReindex`,
`Matrix.supportPattern`, `Matrix.nnz`, `Nat.divisorsAntidiagonal`, `Nat.multinomial`,
`ProbabilityTheory.bernoulliMeasure`, `GenContFract.wordPerms`, `Quiver`, `Matrix.IsBanded`,
`SimpleGraph.tensorProd`, `SimpleGraph.adjMatrix`, `Matrix.unitaryGroup`,
`QuantumInformation.hadamardMat`, and `QuantumInformation.{pauliXMatC, pauliYMat, pauliZMatC}`).
Discrepancies found in six compiled statements or prose claims of `Article.tex` are proved as
repaired statements and recorded in [Formalization Notes](#formalization-notes). Empirical MATLAB/GMRES solver
benchmarks in Section 5.1 (Table 5.1 and residual/iteration counts) are computational experiments
rather than mathematical claims and lie outside the formalization.

## Module Map

| Module | Source Coverage (`Article.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2510_25292/Defs.lean) | §§1–3 (L135–224, 354–389, 605–640) | `sparsityPattern`, `coe_sparsityPattern_eq_supportPattern`, `nnz_eq_card_sparsityPattern`, `toBinaryMatrix`, `basisMatrix`, `kronProd`, `IsDecomposable`, `IsPrimeMatrix`, `IsPrimeFactorization`, `compatiblePairs`, `IsMaximalMatrix`, `factorPairs`, `leftIndices`, `branchesOf`, `IsBranch`, `sizesOfBranch` |
| [UniquenessAndProb.lean](Papers/arxiv_2510_25292/UniquenessAndProb.lean) | §§2–3 (L220–408, L506) | `isPrimeMatrix_of_prime`, `hasPairFactorization_unique`, `hasFactorization_unique`, `real_kronecker_nonunique`, `card_compatiblePairs`, `card_compatiblePairs_le_two_mul_sqrt`, `erratum_compatiblePairs_not_le_sqrt`, `iidBernoulliMatrixMeasure`, `card_hasPairFactorization`, `random_matrix_factorizability`, `erratum_random_matrix_fin_four`, `identity_isMaximalMatrix`, `allOnes_isMaximalMatrix`, `maximal_basis_matrix` |
| [AlgorithmAndCombining.lean](Papers/arxiv_2510_25292/AlgorithmAndCombining.lean) | §3 (L410–718) | `linIndex`, `invLinIndex`, `splitPairSet`, `equivalency_cartesian`, `vanLoanRearrange`, `pairFactorization_field_iff_vanLoan_rank_le_one`, `exMatrixDiag3`, `exMatrixBlockL`, `twoFact_to_threeFact`, `twoFact_to_threeFact_field`, `cor_fact1`, `cor_fact2`, `mem_branchesOf_iff`, `hasFactorization_sizesOfBranch`, `primality_1_right`, `primality_1_left`, `erratum_primality1_proper_divisor`, `erratum_primality1_zero_matrix`, `cor_primality_2`, `exists_branch_of_isPrimeFactorization`, `erratum_zero_matrix_branch_incomplete`, `maximal_mat_theorem`, `factorization_length_le_sum_exponents` |
| [DecompositionGraph.lean](Papers/arxiv_2510_25292/DecompositionGraph.lean) | §§2–4 (L255–348, 623–645, 719–865) | `recoverRightFactor`, `recoverLeftFactor`, `recoverBranchFactors_isFactorization`, `DecompVertex`, `DecompGraph`, `DecompArrow`, `arrowWeight`, `branchPath`, `decompGraph_branch_length_and_product`, `decompGraph_isolated_vertex_iff`, `decompGraph_branches_card_eq_primeFactorizations`, `erratum_zero_matrix_decompGraph`, `exMaxMat12`, `exNonMaxMat12`, `exMaxMat24Branches`, `exSixBySixMaximal`, `exMat36` |
| [Applications.lean](Papers/arxiv_2510_25292/Applications.lean) | §5 (L868–1112, `circuit.pdf`) | `spaceTimeSystemMatrix`, `toBinaryMatrix_spaceTimeSystemMatrix_le`, `toBinaryMatrix_spaceTimeSystemMatrix_eq_of_nonneg`, `isBanded_toBinaryMatrix`, `isBanded_toBinaryMatrix_add`, `simpleGraphAdjMatrix_tensorProd`, `erratum_kroneckerGraph_edgeSet`, `circleNode`, `shiftedRotation`, `hierPos`, `hierPos_injective_of_gap`, `exAdj12`, `leskovecArrowheadCube`, `hsInner`, `hsNorm`, `cnotGate_entangling`, `pauliKron_orthonormal`, `pauliKron_expansion`, `separable_iff_pauliCoeff_rank_le_one`, `unitary_kronecker_factors_normalized`, `circuitV`, `factorPairs_circuitV`, `branchesOf_circuitV`, `circuitV_primeFactorization_card`, `circuitV_unique_prime_factorization` |
| [../arxiv_2510_25292.lean](Papers/arxiv_2510_25292/) | Full package umbrella | Re-exports all five modules inside `Papers.arxiv_2510_25292` |

## Formalization Notes

All discrepancies below refer strictly to the compiled text of `Article.tex` (`arXiv:2510.25292`). Each item includes a compiled Lean 4 counterexample satisfying the standing assumptions and a repaired formalization proved under standard Lean axioms.

1. **Exponent typo in random binary matrix factorizability (Lemma 3.1, `Article.tex:368, 372`)**
   - **Original text**: States the bound with numerator $2^{n_1^1 + n_2^2}$ and claims the number of $(n_1, n_2)$-factorizable $n \times n$ binary matrices is $2^{n_1^1 + n_2^2}$.
   - **Discrepancy**: An $n_1 \times n_1$ binary factor has $n_1^2$ entries (not $n_1^1$), so the exact count of $(n_1, n_2)$-factorizable binary matrices is $1 + (2^{n_1^2} - 1)(2^{n_2^2} - 1) \le 2^{n_1^2 + n_2^2}$. For $n = 4$ with unique compatible pair $(2, 2)$, the literal numerator gives $2^{2^1 + 2^2} / 2^{16} = 64 / 65536$, whereas the true factorizability probability under the i.i.d. $\mathrm{Be}(1/2)$ measure is $(1 + (2^4 - 1)(2^4 - 1)) / 2^{16} = 226 / 65536 > 64 / 65536$.
   - **Lean counterexample & repair**: `Papers.arxiv_2510_25292.erratum_random_matrix_fin_four` (`UniquenessAndProb.lean`), `card_hasPairFactorization`, `random_matrix_factorizability`, and `random_matrix_factorizability_real`.

2. **Bound on the number of compatible pairs (Section 3, `Article.tex:506`)**
   - **Original text**: Claims in prose that "the number of compatible pairs is bounded by $\sqrt{n}$".
   - **Discrepancy**: Excluding $(1, n)$ and $(n, 1)$, the number of compatible pairs equals $d(n) - 2$, which can exceed $\sqrt{n}$ whenever enough divisors lie below and above $\sqrt{n}$ simultaneously. At $n = 12$, $\mathcal{C} = \{(2, 6), (3, 4), (4, 3), (6, 2)\}$ has $|\mathcal{C}| = 4 > \sqrt{12} \approx 3.464$.
   - **Lean counterexample & repair**: `Papers.arxiv_2510_25292.erratum_compatiblePairs_not_le_sqrt` (`UniquenessAndProb.lean`); sharp general bound $d(n) - 2 \le d(n) \le 2\lfloor\sqrt{n}\rfloor$ proved in `card_compatiblePairs_le_two_mul_sqrt`.

3. **Missing proper-divisor and nonzero hypotheses in factor primality (Lemma 3.13, `Article.tex:650-653`)**
   - **Original text**: States that the right (resp. left) factor of an $(n_1, n_2)$ factorization of $A \in \mathbb{B}^{n \times n}$ is decomposable iff there exists an $(\hat{n}_1, \hat{n}_2)$ factorization where $\hat{n}_2 \mid n_2$ (resp. $\hat{n}_1 \mid n_1$).
   - **Discrepancy**:
     1. *Proper divisor omission*: Because $n_2 \mid n_2$, the given $(n_1, n_2)$ factorization itself trivially satisfies $\hat{n}_2 \mid n_2$ even when the right factor is prime (e.g., $I_6 = I_2 \otimes I_3$, where $I_3$ is prime since $3$ is prime, yet $(2, 3) \in \mathcal{F}$ with $3 \mid 3$).
     2. *Zero-matrix omission*: When $A = 0$, $0_{12} = 0_3 \otimes \mathrm{diag}(1, 1, 1, 0)_4$ has a prime $4 \times 4$ right factor, yet $0_{12} = 0_6 \otimes 0_2$ supplies a $(6, 2)$ factorization with $2 \mid 4$ and $2 < 4$.
   - **Lean counterexamples & repairs**: `erratum_primality1_proper_divisor` and `erratum_primality1_zero_matrix` (`AlgorithmAndCombining.lean`); repaired biconditionals requiring $A \neq 0$ and strict divisibility ($\hat{n}_2 < n_2$, resp. $\hat{n}_1 < n_1$) proved in `primality_1_right` and `primality_1_left`.

4. **Edge-set condition for Kronecker product graphs (Section 5.2, `Article.tex:967`)**
   - **Original text**: Writes the edge set of $G_1 \otimes G_2$ as $E(G) = \{((u, v), (u', v')) : (u, u') \in E(G_1),\, (v, v') \in V(G_2)\}$.
   - **Discrepancy**: Writing $(v, v') \in V(G_2)$ (i.e., arbitrary pairs in $V(G_2) \times V(G_2)$) rather than $(v, v') \in E(G_2)$ joins $((u, v), (u', v))$ whenever $(u, u') \in E(G_1)$, contradicting $A(G_1 \otimes G_2) = A(G_1) \otimes A(G_2)$ when $G_2$ is edgeless (for $G_1 = K_2$ and $G_2 = E_2$ on 2 vertices, $((0, 0), (1, 0))$ satisfies $(0, 1) \in E(G_1)$ and $(0, 0) \in V(G_2) \times V(G_2)$, yet $A_1 \otimes A_2 = 0$).
   - **Lean counterexample & repair**: `Papers.arxiv_2510_25292.erratum_kroneckerGraph_edgeSet` and `simpleGraphAdjMatrix_tensorProd` on `SimpleGraph.tensorProd` (`Applications.lean`).

5. **Missing nonzero assumption in prime-factorization branch completeness (Section 3, `Article.tex:691`)**
   - **Original text**: Treats the branch construction as exhausting the prime factorizations of $A$ ("distinct branches lead to distinct prime factorizations") without assuming $A \neq 0$.
   - **Discrepancy**: For $A = 0_{12}$, every compatible pair admits $0_{12} = 0_{n_1} \otimes 0_{n_2}$, so $0_{12}$ is maximal and every branch in `branchesOf (leftIndices 0₁₂)` has $3$ factors ($[2, 2, 3]$, $[2, 3, 2]$, $[3, 2, 2]$). Yet choosing the prime $4 \times 4$ matrix `exMatrixDiag3` yields a valid length-$2$ prime factorization $0_{12} = 0_3 \otimes \mathrm{diag}(1, 1, 1, 0)_4$ of sizes $[3, 4]$, matching no branch.
   - **Lean counterexample & repair**: `Papers.arxiv_2510_25292.erratum_zero_matrix_branch_incomplete` (`AlgorithmAndCombining.lean`); repaired completeness under $A \neq 0$ proved in `exists_branch_of_isPrimeFactorization`.

6. **Missing nonzero assumption in decomposition-graph isolated vertices and branch count (Section 4, `Article.tex:827-828`)**
   - **Original text**: States without $A \neq 0$ that isolated vertices correspond to prime length-$2$ factorizations and that the number of branches equals the number of prime factorizations.
   - **Discrepancy**: At $A = 0_{12}$, $0_3 \otimes \mathrm{diag}(1, 1, 1, 0)_4$ is a prime length-$2$ factorization at vertex $3$, yet vertex $3$ is not isolated in `DecompGraph (leftIndices 0₁₂)` (since $[3, 6]$ is a branch with edge $3 \to 6$), and $0_{12}$ has at least $4$ prime factorizations against only $3$ branches.
   - **Lean counterexample & repair**: `Papers.arxiv_2510_25292.erratum_zero_matrix_decompGraph` (`DecompositionGraph.lean`); repaired equivalences under $A \neq 0$ proved in `decompGraph_isolated_iff_prime_pair`, `primeFactorizationEquivBranch`, and `decompGraph_branches_card_eq_primeFactorizations`.
