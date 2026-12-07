# Projected Spread Models (`arXiv:2501.01091v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Projected Spread Models** by Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai, and Yu-Liang Wu (`arXiv:2501.01091v1`, `arXiv math.DS (2025)`). Every mathematical definition, proposition, lemma, theorem, and worked numerical example from the paper (together with the pattern tables and probabilities in the figures of Sections 3 and 4) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms.

## Formalization Notes

This section records mathematical discrepancies found while formalizing `arXiv:2501.01091v1`. Every item below is paired with an explicit counterexample or discrepancy theorem proved under standard Lean axioms in `Papers/arxiv_2501_01091/Errata.lean` (within `namespace Papers.arxiv_2501_01091`) together with its sharp amended theorem in the main formalization.

---

### 1. Signed-Denominator Counterexamples to Ratio Combination and Stolz–Cesàro Summation (Lemma 2.2)

- **Source location**: Section 2.1, Lemma 2.2 (citing Ban et al. [2023]).
- **Note**: Lemma 2.2 assumes only that $\{a_n\}_{n=1}^\infty$ and $\{b_n\}_{n=1}^\infty$ are real sequences while $\{c_n\}_{n=1}^\infty$ and $\{d_n\}_{n=1}^\infty$ are positive real sequences, omitting positivity of $\{b_n\}$. Without $b_n > 0$ (even if $b_n \ne 0$, $b_n + d_n > 0$, $\sum_{j=1}^n b_j > 0$ for all $n$, and $\sum_{j=1}^n b_j \to \infty$), neither conclusion holds:
  1. $a_n / b_n \to 0$ and $c_n / d_n \to 0$ do not imply $(a_n + c_n)/(b_n + d_n) \to 0$: taking $a_n = 0$, $b_n = -1 + 1/(n+2) < 0$, $c_n = 1/(n+2)$, $d_n = 1$ yields $(a_n + c_n)/(b_n + d_n) = 1 \not\to 0$.
  2. $a_n / b_n \to 0$ with $0 < \sum_{j \le n} b_j \to \infty$ does not imply $(\sum_{j \le n} a_j)/(\sum_{j \le n} b_j) \to 0$: alternating $b_{2m} = (m+1)^2 + 1$, $b_{2m+1} = -(m+1)^2$, $a_{2m} = m+1$, $a_{2m+1} = 0$ yields $a_n/b_n \to 0$ and $\sum_{j < 2m} b_j = m \to \infty$, while $(\sum_{j < 2m+2} a_j)/(\sum_{j < 2m+2} b_j) \ge 1$.
- **Lean witnesses and repair**:
  - Disproofs (`Errata.lean`): `Papers.arxiv_2501_01091.exists_ratio_add_counterexample_signed_denom` and `Papers.arxiv_2501_01091.exists_cesaro_sum_counterexample_signed_denom`.
  - Amended lemmas (`Topological.lean`, assuming $b_n > 0$): `Papers.arxiv_2501_01091.tendsto_add_div_add_of_tendsto_div`, `Papers.arxiv_2501_01091.tendsto_sum_div_sum_of_tendsto_div`, and `Papers.arxiv_2501_01091.tendsto_windowSum_div_windowSum`.

---

### 2. Primitivity Requirement in Topological and Random Spread-Rate Theorems

- **Source locations** (`arXiv:2501.01091v1`):
  - Topological models: Theorem 2.1 (Section 2.1), Theorem 2.3 (Section 2.1), Theorem 2.5 (Section 2.2), Theorem 2.6 (Section 2.3), Theorem 2.7 (Section 2.3), Theorem 2.8 (Sections 2.4.1–2.4.2), and Theorem 2.9 (Section 2.4.3).
  - Random models: Proposition 3.1 (Section 3), Theorem 3.2 (Section 3.1), and Theorem 3.6 (Section 3.2).
- **Note**: Each theorem assumes the maximal eigenvalue $\rho > 1$ (in the random case) and a positive normalized left eigenvector $w$, without explicitly stating primitivity of the associated $\xi$-matrix (respectively, offspring mean matrix). When the matrix is irreducible with Perron root $\rho > 1$ and unique positive normalized left eigenvector $w$, but periodic (period $> 1$), the theorems fail for the admissible unit window sequence $k_n = 1$:
  - **Topological counterexample**: The root-bijective binary $1$-spread model $\{(0; 1, 1), (1; 0, 0)\}$ (`periodicSpreadS`) has irreducible non-primitive $\xi$-matrix $\bigl(\begin{smallmatrix} 0 & 2 \\ 2 & 0 \end{smallmatrix}\bigr)$ with Perron root $2$ and positive normalized left eigenvector $(1/2, 1/2)$, yet for $k_n = 1$ the shell occurrence ratio of type $0$ alternates between $1$ (at even depths) and $0$ (at odd depths), so no spread rate, $0$-block projected rate, or $1$-block projected rate exists.
  - **Random counterexample**: The canonical two-type non-singular supercritical branching process (`periodicRandProcess`) with deterministic bipartite offspring $(0, 2)$ from type $0$ and $(2, 0)$ from type $1$ satisfies the $L \log L$ moment bound, has irreducible non-primitive offspring mean matrix $\bigl(\begin{smallmatrix} 0 & 2 \\ 2 & 0 \end{smallmatrix}\bigr)$, Perron root $2 > 1$, positive normalized left eigenvector $(1/2, 1/2)$, and sure non-extinction, yet both $Z_{t,0}/2^t$ and $Z_{t,0}/(Z_{t,0} + Z_{t,1})$ alternate between $1$ and $0$ on every sample path.
- **Lean witnesses and repair**:
  - Disproofs (`Errata.lean`): `Papers.arxiv_2501_01091.periodicSpreadS_not_hasSpreadRate` (supported by `periodicSpreadS_rootBijective`, `periodicSpreadS_isSpreadModel`, `xiMatrix_periodicSpreadS_isIrreducible`, `xiMatrix_periodicSpreadS_not_isPrimitive`, `xiMatrix_periodicSpreadS_perronRoot`, `xiMatrix_periodicSpreadS_leftEigvec`, `spreadRateRatio_periodicSpreadS_even`, `spreadRateRatio_periodicSpreadS_odd`) and `Papers.arxiv_2501_01091.periodicRandom_counterexample`.
  - Amended theorems (`Topological.lean`, `HigherSpread.lean`, `RandomSpread.lean`): all topological and random limit theorems include explicit `IsPrimitive` hypotheses on the relevant incidence or offspring mean matrix.

---

### 3. Root-Bijectivity Requirement in Lemma 2.4 ($M = \mathbf{M}^{[k+1]}$)

- **Source location**: Section 2.2, Lemma 2.4, together with the definition of $1$-spread models in Section 2.
- **Note**: Lemma 2.4 asserts $M = \mathbf{M}^{[k+1]}$ for any $1$-spread model $\mathcal{S}$ over $\mathcal{B}$, proving $|\mathcal{B}| = |\mathbf{B}^{[k]}|$ by associating to each symbol $c \in \mathcal{B}$ a unique pattern $q \in \mathcal{S}$ with $q(\epsilon) = c$. The literal definition of a $1$-spread model in Section 2 enforces uniqueness of the successor pattern matching each occurring child symbol $p(g)$, which does not prevent either omitted roots in $\mathcal{B}$ or multiple patterns in $\mathcal{S}$ sharing the same root:
  1. `nonRootBijectiveS` (`{(0; 0, 0)}` over `Fin 2`) is a valid $1$-spread model with $|\mathbf{B}^{[1]}| = 1 \ne 2 = |\mathcal{B}|$.
  2. `nonRootInjectiveThreeS` (`{(0; 0, 0), (1; 0), (1; 0, 0)}` over `Fin 2`) is a root-surjective valid $1$-spread model with $|\mathbf{B}^{[1]}| = 3 \ne 2 = |\mathcal{B}|$.
- **Lean witnesses and repair**:
  - Disproofs (`Errata.lean`): `Papers.arxiv_2501_01091.nonRootBijectiveS_counterexample` and `Papers.arxiv_2501_01091.nonRootInjectiveThreeS_counterexample`.
  - Amended statements (`HigherSpread.lean`): `Papers.arxiv_2501_01091.card_eq_card_inducedIterAlphabet` and `Papers.arxiv_2501_01091.reindex_xiMatrix_eq_iterXiMatrix` (assuming `RootBijective S`; note also `IsSpreadModel.rootBijective_of_isPrimitive` in `Topological.lean` proves that `RootBijective S` follows automatically whenever `xiMatrix S` is primitive, and the proof of Lemma 2.4 has a typographical repeat $\mathbf{M}^{[k+1]}(\tau_p^k, \tau_p^k) = 1$ for $(\tau_p^k, \tau_q^k)$).

---

### 4. Worked Topological `(m, k) = (1, 0)` Model: Sign of `(2, 2)` Entry of `P⁻¹`

- **Source location**: Section 4.1.1.
- **Note**: In the explicit matrix factorization $M = P D P^{-1}$, the $(2, 2)$ entry ($0$-indexed $(1, 1)$ entry) of $P^{-1}$ is printed as $-1/2$ rather than $1/2$. With $-1/2$, the $(1, 2)$ ($0$-indexed $(0, 1)$) entry of $P P^{-1}$ equals $1 \ne 0$, so $P P^{-1} \ne I$. Replacing $(1, 1)$ with $1/2$ makes $P P^{-1} = P^{-1} P = I$ and recovers $M = P D P^{-1}$.
- **Lean witnesses**:
  - Discrepancy proof (`Errata.lean`): `Papers.arxiv_2501_01091.ex411PinvPrinted` and `Papers.arxiv_2501_01091.ex411_printed_pinv_not_inv`.
  - Exact diagonalization (`Examples.lean`): `ex411P`, `ex411Pinv`, `ex411P_mul_ex411Pinv`, `ex411Pinv_mul_ex411P`, `ex411Matrix_diag`, `ex411_spreadRate_tendsto`.

---

### 5. Worked Topological `(m, k) = (1, 1)` Model: Printed Entry Formula in $(\mathbf{M}^{[2]})^n$

- **Source location**: Section 4.1.2.
- **Note**: In the ratio expansion for $a^1$ and $a^2$, the second numerator reads $\frac{2^n}{3} - \frac{1}{2} + \frac{-(-1)^n}{6}$, whereas the exact $(3, 2)$ entry ($0$-indexed $(2, 1)$ entry) of $(\mathbf{M}^{[2]})^n$ is $\frac{2^n}{3} - \frac{1}{2} + \frac{(-1)^n}{6}$. The printed expression differs from $(\mathbf{M}^{[2]})^n_{2,1}$ for every odd $n = 2m + 1$ (for instance giving $1/3$ instead of $0$ at $n = 1$), though the asymptotic $n \to \infty$ limit $1/3 + 1/3 = 2/3$ is unaffected.
- **Lean witnesses**:
  - Discrepancy proof (`Errata.lean`): `Papers.arxiv_2501_01091.ex412_printed_num_discrepancy`.
  - Exact matrix power formulas (`Examples.lean`): `ex412Matrix_pow_row2_entries`, `ex412_spreadRate_tendsto`.

---

### 6. Worked Random `0`-Block Model (Section 4.2.1): `(2, 2)` Entry of the Offspring Mean Matrix `M`

- **Source location**: Section 4.2.1.
- **Note**: From the offspring probabilities for $A_2$ in Section 4.2.1,
  $p^{(A_2)}(1,2,0,1,0) = p^{(A_2)}(2,0,1,1,0) = p^{(A_2)}(0,0,2,0,1) = 1/3$,
  the expected number of $A_2$-offspring from $A_2$ is $(1/3)\cdot 2 + (1/3)\cdot 0 + (1/3)\cdot 0 = 2/3$, whereas the printed matrix in Section 4.2.1 has $2/5$ in entry $(2, 2)$ ($0$-indexed $(1, 1)$) of $M$. The printed matrix (`ex421MeanPrinted`) has Perron root $\rho \in (4.38367, 4.38369)$ (`≈ 4.38368`, matching the paper's numerical values), whereas the offspring mean matrix induced by the probabilities (`ex421MeanTrue`) has Perron root $\rho \in (4.407, 4.408)$.
- **Lean witnesses**:
  - Discrepancy proof (`Errata.lean`): `Papers.arxiv_2501_01091.ex421_printed_mean_discrepancy`.
  - Formalized exact and printed analysis (`Examples.lean`, `RandomExamples.lean`): `ex421MeanTrue_eq_offspringMeanMatrix`, `ex421MeanTrue_perronRoot_bounds`, `ex421MeanPrinted_perronRoot_bounds`, `ex421EigvecApproxPaper_properties`, `ex421_random_spread_rates`.

---

### 7. Worked Random `1`-Block Model (Examples 3.3–3.4 and Section 4.2.2): Base and Induced Mean Matrices

- **Source locations**: Examples 3.3 and 3.4 (Section 3.2) and Section 4.2.2.
- **Discrepancies**:
  1. For the two-type distribution in Example 3.3 ($p^{(b_1)}(1,1) = 1/3$, $p^{(b_1)}(2,1) = 2/3$, $p^{(b_2)}(1,0) = 1/2$, $p^{(b_2)}(1,1) = 1/2$), the offspring mean matrix is $M = \bigl(\begin{smallmatrix} 5/3 & 1 \\ 1 & 1/2 \end{smallmatrix}\bigr)$ (with Perron root $(13 + \sqrt{193})/12 \approx 2.24148$), whereas Section 4.2.2 prints $\bigl(\begin{smallmatrix} 3/5 & 2/3 \\ 1 & 1/2 \end{smallmatrix}\bigr)$.
  2. In Example 3.4, $p^{(\mathbf{b}_4)}(0, 1, 1, 0) = 1/3$ is printed twice while $p^{(\mathbf{b}_4)}(0, 1, 0, 1) = 1/3$ is omitted. Using the intended distribution with $p^{(\mathbf{b}_4)}(0, 1, 0, 1) = 1/3$, the fourth row of the induced $4 \times 4$ mean matrix $\mathbf{M}^{[2]}$ is $(1/3, 2/3, 1/2, 1/2)$ (`ex422MeanTrue`, whose Perron root equals $(13 + \sqrt{193})/12$), rather than $(1/3, 2/3, 5/6, 1/6)$ printed in Section 4.2.2 (`ex422MeanPrinted`, which gives the printed numerical value $\mathbf{\rho}^{[1]} \approx 2.22521$).
- **Lean witnesses**:
  - Discrepancy proof (`Errata.lean`): `Papers.arxiv_2501_01091.ex422_printed_mean_discrepancy`.
  - Exact tree realization, exact rates, and printed matrix bounds (`Examples.lean`, `InducedRandomTree.lean`, `RandomExamples.lean`): `exR1Mean_eq_offspringMeanMatrix`, `exR1Mean_perronRoot`, `offspringMeanMatrix_exR1_induced_eq`, `ex422MeanTrue_perronRoot`, `ex422EigvecApproxPaper_properties`, `ex422_randomTree_kBlock_rates`.

## Source & Attribution

- **Title**: *Projected Spread Models*
- **Author(s)**: Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai, Yu-Liang Wu
- **Copyright**: Copyright © 2025 Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai, Yu-Liang Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01091 (`arXiv:2501.01091v1`, `arXiv:2501.01091`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of Sections 2, 3, and 4 of `arXiv:2501.01091v1`:
  - **Topological projected spread models (Section 2)**: `d`-tree shells and annuli, prefix-closed `k`-patterns, `m`-spread models, infinite induced trees, incidence `ξ`-matrices, sequence ratio and Stolz–Cesàro lemmas (Lemma 2.2), `1`-spread and `0`-block/`k`-block spread-rate theorems (Theorems 2.1, 2.3, 2.5 and Lemma 2.4), `m`-spread and `0`-block spread-rate theorems (Theorems 2.6 and 2.7), and all three general `(m, k)` regimes ($m - 1 = k$, $m - 1 < k$, $m - 1 > k$ in Theorems 2.8 and 2.9).
  - **Random projected spread models (Section 3)**: canonical Ulam–Harris random `d`-tree realizations, `L log L` Kesten–Stigum convergence, matrix-power expectation formulas `m^{(n)}_{ij} = E(Z_{n,j} | Z_0 = 1_{b_i})`, induced `1`-spread models `Z^{[k]}_n` over potential `k`-patterns, bounded-degree `j log j` integrability (Lemma 3.5), and almost-sure projected spread-rate theorems (Proposition 3.1, Theorem 3.2, and Theorem 3.6).
  - **Worked examples and numerical checks (Section 4 & Examples 3.3–3.4)**: complete algebraic and Perron–Frobenius proofs for all topological examples (`(1,0)`, `(1,1)`, `(2,0)`) and end-to-end stochastic tree instantiations for all random examples (Section 4.2.1 `5`-type `0`-block, Section 4.2.2 `2`-type/`4`-type `1`-block, Section 4.2.3 `12`-type `2`-block with all `12` potential `2`-patterns), alongside verified Collatz–Wielandt numerical brackets for the paper's 6-digit numerical estimates. (Monte-Carlo simulation plots in Section 4 are empirical visualizations of these proved theorems.)
- **Source repairs**: Mathematical discrepancies in the source preprint (omitted positivity $b_n > 0$ in Lemma 2.2, omitted primitivity hypotheses in the Section 2–3 limit theorems, omitted root-bijectivity in Lemma 2.4, and matrix/formula typos in Section 4) are documented with explicit counterexamples in [Formalization Notes](#formalization-notes) and [`Papers/arxiv_2501_01091/Errata.lean`](Papers/arxiv_2501_01091/Errata.lean), and repaired in the main theorems.

## Paper Module Map

All paper declarations live inside `namespace Papers.arxiv_2501_01091`, re-exported by [`Papers/arxiv_2501_01091.lean`](Papers/arxiv_2501_01091/).

| Module | Contents & Key Declarations |
|:--- |:--- |
| [`Patterns.lean`](Papers/arxiv_2501_01091/Patterns.lean) | Tree shells/balls/annuli (`wordLen`, `sigmaShell`, `deltaLt`, `deltaLe`, `deltaAnnulus`), `TreePattern`, `IsSpreadModel`, `RootInjective`, `RootBijective`, `inducedWalk`/`inducedInf`/`inducedIter`, `HasSpreadRate`, `HasProjectedSpreadRate`, `HasProjectedKSpreadRate`, `xiMatrix`, `xiMatrix_pow_apply_eq_occCount`, `inducedOneSpread`, `inducedLowerSpread`. |
| [`Topological.lean`](Papers/arxiv_2501_01091/Topological.lean) | `IsValidWindowSeq`, repaired Lemma 2.2 (`tendsto_add_div_add_of_tendsto_div`, `tendsto_sum_div_sum_of_tendsto_div`), Perron–Frobenius projective convergence (`tendsto_weighted_rowRatio_of_isPrimitive`, `IsSpreadModel.rootBijective_of_isPrimitive`), Section 2.1 `hasSpreadRate_oneSpread` (Theorem 2.1), `hasProjectedSpreadRate_oneSpread_zeroBlock` (Theorem 2.3), finset restriction API, and Section 4.1.1 model (`witnessS411_hasProjectedSpreadRate`). |
| [`HigherSpread.lean`](Papers/arxiv_2501_01091/HigherSpread.lean) | Section 2.2 `iterXiMatrix`, `reindex_xiMatrix_eq_iterXiMatrix` (Lemma 2.4), `hasProjectedKSpreadRate_oneSpread_kBlock` (Theorem 2.5); Section 2.3 `mSpreadXiMatrix`, `hasSpreadRate_mSpread` (Theorem 2.6), `hasProjectedSpreadRate_mSpread_zeroBlock` (Theorem 2.7); Section 2.4 `hasProjectedKSpreadRate_mSpread_eq` / `hasProjectedKSpreadRate_succSpread_eq` / `hasProjectedKSpreadRate_mSpread_lt` (Theorem 2.8), `hasProjectedKSpreadRate_mSpread_gt` (Theorem 2.9); and Sections 4.1.2–4.1.3 models (`witnessS412_hasProjectedKSpreadRate`, `witnessS413_hasProjectedSpreadRate`). |
| [`RandomTree.lean`](Papers/arxiv_2501_01091/RandomTree.lean) | Canonical Ulam–Harris space `RandomTreeSample`, `randomTreeFiltration`, `randomTreeMeasure`, `realizedLabel`, `realizedSubpatternOpt`, `patternOccurProb`, `IsPotentialPattern`, `PotentialPattern`, `PotentialPatternAt`, `card_potentialPattern_eq_sum`, `treePop`, and `isStochasticSubstitutionProcess_treePop`. |
| [`InducedRandomTree.lean`](Papers/arxiv_2501_01091/InducedRandomTree.lean) | `inducedTreePop`, `inducedProjectedTreePop`, `inducedChoicePMF`, `inducedSpreadOffspring`, `isStochasticSubstitutionProcess_inducedTreePop`, `offspringMeanMatrix_inducedOne_apply`, `condIntegral_inducedTreePop_one_mul_log_eq` / `_le`, conservation identities (`ae_sum_inducedTreePop_eq_sum_treePop`, `ae_treePop_zero_iff_existsUnique_potentialPatternAt`), and `exR1TreeProbs` / `exR1Pot1Equiv` / `exR1Good2` / `exR1Bad2` (Examples 3.3–3.4). |
| [`RandomSpread.lean`](Papers/arxiv_2501_01091/RandomSpread.lean) | `condIntegral_single_eq_pow`, `integral_treePop_eq_pow`, `prop_rand_oneSpread` (Proposition 3.1), `thm_random_oneSpread_zeroBlock` (Theorem 3.2), `integrable_inducedTreePop_one_mul_log` (Lemma 3.5), `offspringMeanMatrix_induced_apply`, `thm_random_oneSpread_kBlock` (Theorem 3.6), and survival criteria (`ae_surv_of_pos_offspring`, `ae_surv_treePop_of_pos_children`). |
| [`Examples.lean`](Papers/arxiv_2501_01091/Examples.lean) | Explicit matrices, diagonalizations, exact eigenvalues/Perron vectors, `PMF`s, offspring mean matrices, and Collatz–Wielandt numerical brackets for Sections 4.1.1–4.1.3 and Sections 4.2.1–4.2.3 (`ex411*`, `ex412*`, `ex413*`, `ex421*`, `exR1*`, `exR2*`, `ex422*`, `ex423*`). |
| [`RandomExamples.lean`](Papers/arxiv_2501_01091/RandomExamples.lean) | End-to-end stochastic instantiations: `ex421_ae_surv` & `ex421_random_spread_rates` (Section 4.2.1), `exR1_treePop_rates` & `ex422_randomTree_kBlock_rates` (Section 4.2.2, Examples 3.3–3.4), and `ex423_canonical_rates`, `ex423Pot2Equiv`, `patternOccurProb_ex423Pat`, `offspringMeanMatrix_ex423_induced_eq`, `ex423_randomTree_kBlock_rates` (Section 4.2.3). |
| [`Errata.lean`](Papers/arxiv_2501_01091/Errata.lean) | Explicit counterexamples and algebraic discrepancy proofs for all `## Formalization Notes` items. |

## Supporting Reusable Library Modules

The random spread-rate proofs reuse canonical `PaperLib` modules in `namespace ProbabilityTheory`:

- `PaperLib/Dynamics/SymbolicDynamics/TreeShift.lean`: word length, shells `wordsOfLength`, balls `wordsLt`, and prefix-closed tree shifts.
- `PaperLib/LinearAlgebra/Matrix/PerronPrimitive.lean` & `PerronReducible.lean`: primitivity, irreducibility, Perron roots, and Collatz–Wielandt bounds.
- `PaperLib/Probability/BranchingProcess/MultitypeSubstitution.lean`: finite-choice `IsStochasticSubstitutionProcess` and `offspringMeanMatrix`.
- `PaperLib/Probability/BranchingProcess/CountableSubstitution.lean`: general `[∀ i, Countable (κ i)]` offspring mean matrix `countableOffspringMeanMatrix`, moment/PGF/variance bounds, and canonical process construction.
- `PaperLib/Probability/BranchingProcess/CountableLimit.lean`: countable Kesten–Stigum martingale, $L^1$/$L^2$ convergence, extinction multiplicativity, and positivity on survival.
- `PaperLib/Probability/BranchingProcess/CountableTruncation.lean`: exponential truncation bounds and full-vector convergence under first-moment summability.
- `PaperLib/Probability/BranchingProcess/CountableKestenStigum.lean`: countable $L \log L$ non-degeneracy, survival positivity, and almost-sure empirical type proportion limits (`ae_tendsto_sum_atTop_and_ratio_of_llogL`).

## Notation and Source Conventions

- **Ball and annulus conventions**: Section 2 writes both $\Delta_n = \bigcup_{i=0}^{n-1} \Sigma^i$ (`deltaLt`) and $1$-patterns supported in $\{g : |g| \le 1\}$ (`deltaLe`), while proofs such as Theorem 2.3 identify $\Delta_n^{n+1}(F_{\tau_p}) = F_{\tau_p} \cap \Sigma^n$. The formalization distinguishes `deltaLt d n` ($\{g : |g| < n\}$), `deltaLe d n` ($\{g : |g| \le n\}$), `deltaAnnulus d m n` ($\{g : m \le |g| < n\}$, so `deltaAnnulus d n (n + 1) = sigmaShell d n`), and `deltaAnnulusLe d m n` ($\{g : m < |g| \le n\}$).
- **Positive-integer window sequences**: The source writes $\{k_n\}_{n=1}^\infty \subseteq \mathbb{N}$ with $k_n = k$ or $k_n \to \infty$ using the positive-integer convention $\mathbb{N} = \{1, 2, \dots\}$. In Lean (`ℕ = {0, 1, ...}`), `IsValidWindowSeq kseq` requires `1 ≤ k` in the constant branch so windows $\Delta_{s_n}^{s_{n+1}}$ are non-empty.
- **Minor typographical slips in the preprint** (non-mathematical notation slips whose intended meaning is unambiguous from context): Section 2.4.1 reads "$(m-1)$-spread model" for $m$-spread model; Section 4.1.2 writes $\Phi^{[k]}, \mathcal{B}^{[k]}$ for $\Phi^{[1]}, \mathcal{B}^{[1]}$; Section 4.1.3 writes $\theta_a$ and $w(c)$ for $\theta_c$ and $\mathbf{w}(\mathbf{c})$; Section 4.2.1 writes $\Phi(C_1) = \Phi(A_2) = C$ for $\Phi(C_1) = C$; and Section 4.2.2 writes $a_1, a_2$ for $a, b$.
