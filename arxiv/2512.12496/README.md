# Counting Cholesky Factorizations of the Zero Matrix over $\mathbb{F}_2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hays Whitlatch and Joshua Cooper**, *Counting Cholesky factorizations of the zero matrix over $\mathbb{F}_2$* (`arXiv:2512.12496`).

## Formalization Notes

The following two minor statement discrepancies were noted in Corollary 2 of the compiled LaTeX source (`main.tex`) of Hays Whitlatch and Joshua Cooper, *Counting Cholesky factorizations of the zero matrix over $\mathbb{F}_2$* (`arXiv:2512.12496`, 2025-12-13). Neither affects the main zero-matrix theorems (Observation 1, Theorems 1–3, and Corollary 1).

### 1. Trailing-Block Count $|\mathcal{C}_{n-r}|$ vs Rank-Slice Count $|\mathcal{C}_n(n-r)|$ in Corollary 2

- **Source location**: `arXiv:2512.12496`, Section 2, Corollary 2 (`main.tex`, lines 335–337; compare Section 1, line 211 and Section 4, line 468).
- **Note**: Corollary 2 states that for an $n \times n$ matrix $A$ over $\mathbb{F}_2$ of rank $r$ in leading principal minors (LPN) form, the number of distinct Cholesky factorizations of $A$ is $|\mathcal{C}_n(n-r)|$ (the number of $n \times n$ Cholesky roots of $O_n$ of fixed rank $n - r$). However, the proof on lines 339–369 shows that writing $B = \bigl(\begin{smallmatrix} B_{1,1} & B_{1,2} \\ O & B_{2,2} \end{smallmatrix}\bigr)$ uniquely fixes the $r \times r$ upper-triangular block $B_{1,1} = V_{1,1}$ and the $r \times (n-r)$ block $B_{1,2} = V_{1,2}$, while allowing the $(n-r) \times (n-r)$ upper-triangular trailing block $B_{2,2}$ to range freely over all Cholesky roots of the $(n-r) \times (n-r)$ zero matrix $O_{n-r}$. Thus the count proved by the argument—and stated explicitly in Section 1 (line 211) and Section 4 (line 468)—is $|\mathcal{C}_{n-r}|$, whereas $|\mathcal{C}_n(n-r)|$ differs whenever $r < n$ (for instance, at $n = 3, r = 2$, $|\mathcal{C}_{3-2}| = |\mathcal{C}_1| = 1$ whereas $|\mathcal{C}_3(3-2)| = |\mathcal{C}_3(1)| = 5$; and at $r = 0, n \ge 1$, $|\mathcal{C}_n| \ge 1$ whereas $|\mathcal{C}_n(n)| = 0$).
- **Lean witnesses**: `Papers.arxiv_2512_12496.corollary_factorization_rank_slice_counterexample` (`Papers/arxiv_2512_12496/PressingAndLPN.lean`) and `Papers.arxiv_2512_12496.card_choleskyRootFinset_ne_choleskyZeroRankFinset_counterexample` (`Papers/arxiv_2512_12496/Asymptotics.lean`) verify on the symmetric $3 \times 3$ LPN matrix $A = \mathrm{diag}(1, 1, 0)$ of rank $2$ over $\mathbb{F}_2$ that $A$ has $1 = |\mathcal{C}_1|$ Cholesky factorization whereas $|\mathcal{C}_3(1)| = 5 \neq 1$.
- **Amended statements**: `Papers.arxiv_2512_12496.choleskyEquivZeroOfIsLPNForm` and `Papers.arxiv_2512_12496.cholesky_card_eq_of_isLPNForm` (`Papers/arxiv_2512_12496/PressingAndLPN.lean`), together with `Papers.arxiv_2512_12496.card_choleskyRootFinset_eq_choleskyZeroFinset_of_isLPNForm` (`Papers/arxiv_2512_12496/Asymptotics.lean`), establish the bijection and exact count $|\mathcal{C}_{n-r}|$.

### 2. Tacit Symmetry Assumption in Corollary 2

- **Source location**: `arXiv:2512.12496`, Section 2, LPN definition and Corollary 2 (`main.tex`, lines 330 and 335–337; compare Definition 2, line 234).
- **Note**: Definition 2 (line 234) and the full-rank discussion (line 331) restrict Cholesky factorizations to symmetric matrices over $\mathbb{F}_2$, whereas the LPN definition on line 330 ($\det(M_k) = 1$ for $k \le \mathrm{rank}(M)$ and $0$ for $\mathrm{rank}(M) < k \le n$) and the statement of Corollary 2 on line 336 quantify over $A \in \mathbb{F}_2^{n \times n}$ without repeating symmetry explicitly. Any non-symmetric matrix satisfying the determinant condition—such as $A = \bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\bigr) \in \mathbb{F}_2^{2 \times 2}$ of rank $2$, which has $\det(A_1) = \det(A_2) = 1$—admits $0$ factorizations $B^T B = A$ because $B^T B$ is always symmetric, whereas $|\mathcal{C}_{2-2}| = |\mathcal{C}_0| = 1$.
- **Lean witness**: `Papers.arxiv_2512_12496.corollary_factorization_nonsymmetric_counterexample` (`Papers/arxiv_2512_12496/PressingAndLPN.lean`).
- **Amended statements**: `Papers.arxiv_2512_12496.cholesky_card_eq_of_isLPNForm` (`Papers/arxiv_2512_12496/PressingAndLPN.lean`) and `Papers.arxiv_2512_12496.card_choleskyRootFinset_eq_choleskyZeroFinset_of_isLPNForm` (`Papers/arxiv_2512_12496/Asymptotics.lean`) include `A.IsSymm` explicitly; for pressable graphs (`Papers.arxiv_2512_12496.card_choleskyRootFinset_bicoloredAdjMatrix_of_isPressableGraph`), symmetry holds automatically since augmented adjacency matrices of bicolored simple graphs are symmetric.

## Source & Attribution

- **Title**: *Counting Cholesky factorizations of the zero matrix over $\mathbb{F}_2$*
- **Author(s)**: Hays Whitlatch, Joshua Cooper
- **Copyright**: Copyright © 2025 Hays Whitlatch, Joshua Cooper (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2512.12496](https://arxiv.org/abs/2512.12496) (`arXiv:2512.12496v1`, posted 2025-12-13); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2512_12496.lean` and `Papers/arxiv_2512_12496/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, and corollaries in the preprint are formalized and proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions. All paper-specific declarations live inside `namespace Papers.arxiv_2512_12496`:

- **Section 1 — Bicolored Graph Pressing and Example 1**:
  - Bicolored simple graphs (`BicoloredGraph V`), closed neighborhoods, vertex pressing (`BicoloredGraph.pressVertex`), valid and successful pressing sequences (`IsValidPressingSeq`, `IsSuccessfulPressingSeq`), finiteness/no-repeat bounds (`IsValidPressingSeq.nodup`, `IsValidPressingSeq.length_le_card`), augmented binary adjacency matrices (`bicoloredAdjMatrix`), the rank-1 pressing update identity (`bicoloredAdjMatrix_pressVertex`), and pressable graphs (`IsPressableGraph`).
  - Complete formal verification of the 5-vertex TikZ pressing sequence in Example 1 (`pressingExampleGraph` through `pressingExampleGraph4`) and both distinct $5 \times 5$ Cholesky factorizations $M = U^T U = V^T V$.
- **Section 2 — Cholesky Roots over $\mathbb{F}_2$, Rank Equinumerosity, Ekhad–Zeilberger Formulas, and LPN Factorizations**:
  - Uniqueness of the Cholesky factorization of the complex zero matrix $O_n^{\mathbb{C}}$ (`eq_zero_of_mul_conjTranspose_eq_zero_complex`, `unique_complex_choleskyRoot_zero`).
  - General Cholesky roots and factorizations (`IsCholeskyRoot`, `HasCholeskyFactorization`, equivalence with lower-triangular $L L^T = M$) and the $\mathbb{F}_2$ matrix families $\mathcal{U}_n(r)$, $\mathcal{A}_n(r)$, $\mathcal{A}_n$, $\mathcal{B}_n(r)$, $\mathcal{B}_n$, $\mathcal{C}_n(r)$, and $\mathcal{C}_n$.
  - Observation 1 (`upperSqZeroEquivInvolution`, `card_upperInvolutionFinset_eq_card_upperSqZeroFinset`: $|\mathcal{A}_n| = |\mathcal{B}_n|$ via $X \mapsto X + I_n$) and Theorem 1 (`card_upperSqZeroRankFinset_eq_card_choleskyZeroRankFinset`: $|\mathcal{B}_n(r)| = |\mathcal{C}_n(r)|$ for all $n, r$ via principal-border block recurrences).
  - Self-contained proof of Theorem 2 (Ekhad–Zeilberger 1996, Theorem 1 specialized to $q = 2$: `card_upperSqZeroFinset_even`, `card_upperSqZeroFinset_odd`) and the unified floor/ceiling Corollary 1 (`card_upperInvolution_eq_upperSqZero_eq_choleskyZero_eq_unified`) via the Gaussian $q$-binomial rank closed form and Franklin's involution for Schur's finite pentagonal $q$-identity.
  - Leading principal non-singular (LPN) form (`IsLPNForm`), full-rank Cholesky uniqueness (`cholesky_unique_of_det_eq_one`, `exists_unique_cholesky_of_isLPNForm_fullRank`), instructional Cholesky existence (`exists_instructional_cholesky_of_isLPNForm`), equivalence between pressable graphs and LPN form (`isPressableGraph_iff_isLPNForm`), and Corollary 2 (`choleskyEquivZeroOfIsLPNForm`, `card_choleskyRootFinset_eq_choleskyZeroFinset_of_isLPNForm`, `card_choleskyRootFinset_bicoloredAdjMatrix_of_isPressableGraph`).
- **Section 3 & Section 4 — Asymptotics, Near-Miss Inequality, and Non-LPN Counterexample**:
  - Asymptotic series constants $\alpha$, $\beta$, and $\beta' = 2^{-1/4}\beta$ (`alphaConst`, `betaConst`, `betaPrimeConst`), series summability, strict positivity, and rigorous tail bounds verifying $7 \cdot 10^{-7} < |\beta' - \alpha| < 8 \cdot 10^{-7}$ (`abs_betaPrimeConst_sub_alphaConst_bounds`).
  - Stirling central binomial and local Gaussian approximations, Tannery's dominated convergence theorem on two-sided $\mathbb{Z}$-sums, the main asymptotic theorem (`isEquivalent_card_upperSqZeroFinset_asymptoticLeadTerm`, `isEquivalent_card_choleskyZeroFinset_asymptoticLeadTerm`, `theorem3_asymptotic_decomposition`), vanishing density in $M_n(\mathbb{F}_2)$ and in upper-triangular binary matrices (`tendsto_card_upperSqZeroFinset_div_two_pow_sq`, `tendsto_card_upperSqZeroFinset_div_card_upperTriFinset`), and the Section 4 non-LPN $2 \times 2$ example (`non_lpn_two_cholesky_roots_example`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2512.12496`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2512_12496.lean` | Re-exports all five modules below |
| §1 Bicolored graph pressing & Example 1; §2 LPN form & Corollary 2; §4 non-LPN example | `Papers/arxiv_2512_12496/PressingAndLPN.lean` | `BicoloredGraph`, `BicoloredGraph.pressVertex`, `BicoloredGraph.IsSuccessfulPressingSeq`, `BicoloredGraph.bicoloredAdjMatrix_pressVertex`, `pressingExample_isSuccessful`, `IsLPNForm`, `exists_unique_cholesky_of_isLPNForm_fullRank`, `exists_instructional_cholesky_of_isLPNForm`, `isPressableGraph_iff_isLPNForm`, `choleskyEquivZeroOfIsLPNForm`, `cholesky_card_eq_of_isLPNForm`, `non_lpn_two_cholesky_roots_example` |
| §2 Cholesky roots over $\mathbb{C}$ & $\mathbb{F}_2$, Observation 1, and Theorem 1 | `Papers/arxiv_2512_12496/CholeskyRoots.lean` | `unique_complex_choleskyRoot_zero`, `IsCholeskyRoot`, `HasCholeskyFactorization`, `choleskyRootFinset`, `upperInvolutionFinset`, `upperSqZeroRankFinset`, `choleskyZeroRankFinset`, `upperSqZeroEquivInvolution`, `zeroRootRankCount`, `card_upperSqZeroRankFinset_eq_card_choleskyZeroRankFinset` |
| §2 Schur's finite pentagonal $q$-identity via Franklin's involution | `Papers/arxiv_2512_12496/SchurPentagonal.lean` | `schurPentagonalSum`, `schurPentagonalAux`, `schurPentagonalSum_three_mul`, `schurPentagonalSum_three_mul_add_one`, `schurPentagonalSum_three_mul_add_two` |
| §2 Theorem 2 (Ekhad–Zeilberger at $q = 2$) & Corollary 1 | `Papers/arxiv_2512_12496/EkhadZeilberger.lean` | `intChoose`, `catalanDiff`, `upperSqZeroPolyRec`, `upperSqZeroPolyRec_eq_rankFormula`, `card_upperSqZeroFinset_even`, `card_upperSqZeroFinset_odd`, `card_upperInvolution_eq_upperSqZero_eq_choleskyZero_eq_unified` |
| §3 Asymptotics, near-miss bounds, density remarks, and LPN `Finset` bridges | `Papers/arxiv_2512_12496/Asymptotics.lean` | `card_choleskyRootFinset_eq_choleskyZeroFinset_of_isLPNForm`, `alphaConst`, `betaConst`, `betaPrimeConst`, `abs_betaPrimeConst_sub_alphaConst_bounds`, `isEquivalent_intChoose_div_two_pow_local_gaussian`, `isEquivalent_card_upperSqZeroFinset_asymptoticLeadTerm`, `theorem3_asymptotic_decomposition`, `tendsto_card_upperSqZeroFinset_div_card_upperTriFinset` |

See `## Formalization Notes` for two minor statement discrepancies noted in Corollary 2 (`arXiv:2512.12496`).
