# Lean 4 Formalization of `arXiv:2507.15471v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Multiple Hypothesis Testing To Estimate The Number Of Communities in Stochastic Block Models*
- **Author(s)**: Chetkar Jha, Mingyao Li, Ian Barnett
- **Copyright**: Copyright © 2026 Chetkar Jha, Mingyao Li, Ian Barnett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15471 (`arXiv:2507.15471v2`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the compiled mathematical definitions, probability measures, algorithm
statistics, structural lemmas, and theoretical claims of `arXiv:2507.15471v2`
(`main.tex`) strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero
conjecture axioms.

All sound model definitions, distributional bridges (`sbmMeasure`, `sbmPmf`, `sbmLogLikelihood`,
mutual edge independence, induced block subgraph distributions, complement symmetry), Weyl
perturbation bounds, Hoeffding and Chebyshev concentration inequalities, correlation-thresholding
monotonicity (Section 5, Eq. 15), genuine graph-only community recovery consistency
(`commonNeighborEstimator_isConsistent`), and joint non-vacuity witnesses
(`exists_nondegenerate_assortative_sbm`, `exists_consistent_community_estimator`) are proved in
Lean 4. Empirical simulation tables (Section 4, Tables 1–7), biological dataset analyses (Section 5,
Tables 8–9 and empirical t-SNE plot in Figure 1, `A_17_65_ggplot3_new_24Aug_4.pdf`), and the
prose conclusion (Section 6) carry no additional mathematical theorems.

Five key asymptotic claims in `arXiv:2507.15471v2` (Theorem 2.1, Theorem 3.1,
Corollary 3.2, Theorem 3.3, and Corollary 3.4) are mathematically refuted as
compiled under all standing hypotheses; each is disproved directly under standard Lean axioms in
`Papers.arxiv_2507_15471`, and no positive or conditional proofs of those refuted claims are
included (see [Formalization Notes](#formalization-notes)).

## Module Map

- [`Papers/arxiv_2507_15471.lean`](Papers/arxiv_2507_15471/): Root module re-exporting all paper
  modules.
- [`Papers/arxiv_2507_15471/Defs.lean`](Papers/arxiv_2507_15471/Defs.lean): SBM definitions (`IsBlockProbMatrix`, `IsAssortative`, `sbmEdgeProb`,
  `sbmMeasure`, `sbmPmf`, `sbmLogLikelihood`, `IsBalancedPartition`,
  `IsConsistentCommunityEstimator`), induced block subgraphs, scaled adjacency matrices, `secondEigenvalue`,
  `blockTestStat`, `smtTestStat`, `smtEstimateK` (Eq. 12), and `corrThresholdGraph` (Section 5, Eq. 15).
- [`Papers/arxiv_2507_15471/Measures.lean`](Papers/arxiv_2507_15471/Measures.lean): Exact singleton PMF bridge, homogeneous Erdős–Rényi reduction,
  edge marginals, mutual independence of edges (`iIndepFun`), graph complement duality, and induced
  block subgraph laws.
- [`Papers/arxiv_2507_15471/Properties.lean`](Papers/arxiv_2507_15471/Properties.lean): Log-likelihood identity, edge-sum expectations, variances, and
  Chebyshev concentration, Weyl perturbation bounds, sequential minimality of `smtEstimateK`,
  correlation-threshold monotonicity, and balanced assortative SBM non-vacuity (`exists_nondegenerate_assortative_sbm`).
- [`Papers/arxiv_2507_15471/ConsistencyWitness.lean`](Papers/arxiv_2507_15471/ConsistencyWitness.lean): Mutual-independence Hoeffding tail bounds
  and permutation-equivariant degree-thresholding non-vacuity witness
  `exists_consistent_community_estimator`.
- [`Papers/arxiv_2507_15471/SpectralBounds.lean`](Papers/arxiv_2507_15471/SpectralBounds.lean): Real Hermitian eigenvalue identities, rank-1 + PSD
  Cauchy–Weyl interlacing, degree-bounded adjacency operator norm bound, inhomogeneous Wigner edge
  bounds (`exists_N0_spectral_edge_bound_inhomogeneous`), and anti-concentration divergence criterion.
- [`Papers/arxiv_2507_15471/Counterexamples.lean`](Papers/arxiv_2507_15471/Counterexamples.lean): Explicit dense balanced assortative 2-community
  SBM family (`gAlt`, `G_dense`) and shared probability helpers.
- [`Papers/arxiv_2507_15471/TWRefutation.lean`](Papers/arxiv_2507_15471/TWRefutation.lean): Standard-Lean-axiom refutation `refutes_TW_thm` of
  Theorem 2.1.
- [`Papers/arxiv_2507_15471/NullBlockHelpers.lean`](Papers/arxiv_2507_15471/NullBlockHelpers.lean): Modulo partitions, equi-assortative block
  matrices (`equiAssortativeMatrix`), `estNullBlockStat`, and density/spectral algebraic helpers.
- [`Papers/arxiv_2507_15471/NullDivergence.lean`](Papers/arxiv_2507_15471/NullDivergence.lean): Shared null-divergence theorem
  `estScaledAdjMatrix_block_tendsto_atBot` and uniform empirical density concentration.
- [`Papers/arxiv_2507_15471/CommunityRecovery.lean`](Papers/arxiv_2507_15471/CommunityRecovery.lean): Disjoint-edge product independence and
  graph-only common-neighbor community recovery consistency (`commonNeighborEstimator_isConsistent`).
- [`Papers/arxiv_2507_15471/RecoveryRates.lean`](Papers/arxiv_2507_15471/RecoveryRates.lean): Growth-rate bounds for constant, `O(log n)`, and
  `O(n^(1/4 - τ))` community counts.
- [`Papers/arxiv_2507_15471/NullRefutations.lean`](Papers/arxiv_2507_15471/NullRefutations.lean): Standard-Lean-axiom refutations
  `refutes_est_TW_thm` and `refutes_cor_est_TW`.
- [`Papers/arxiv_2507_15471/PowerRefutations.lean`](Papers/arxiv_2507_15471/PowerRefutations.lean): Standard-Lean-axiom refutations
  `refutes_asm_power` and `refutes_hatk_dense`.
- [Formalization Notes](#formalization-notes): Detailed statement discrepancies and minor source notation notes.

## Formalization Notes

Statement discrepancies and formalization notes recorded during the Lean 4 formalization of
Chetkar Jha, Mingyao Li, and Ian Barnett, *"Multiple Hypothesis Testing To Estimate The Number Of
Communities in Stochastic Block Models"* (`arXiv:2507.15471v2`,
`main.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Non-vacuity of the standing stochastic block model assumptions (`IsBlockProbMatrix`,
`IsAssortative`, `IsBalancedPartition`, entries in `(0, 1)`, and genuine graph-based
`IsConsistentCommunityEstimator`) is established on non-degenerate 2-community SBMs in
`Papers.arxiv_2507_15471.exists_nondegenerate_assortative_sbm`,
`Papers.arxiv_2507_15471.exists_consistent_community_estimator`, and
`Papers.arxiv_2507_15471.commonNeighborEstimator_isConsistent`, as well as explicitly inside
each refutation theorem below.

### Statement Discrepancies (Refuted Claims)

1. **Theorem 2.1 (`main.tex:266-274`, Eq. (2) and Eq. (3),
   `arXiv:2507.15471v2`)**
   - *Compiled claim*: For an Erdős–Rényi graph $A_\star^{(i)}$ on $N_i$ nodes with
     $N_i p_{ii} \ge N_i^{1/3}$ and $\mu_i = N_i p_{ii}$, the uncentered scaled adjacency matrix
     $M^{(i)}$ of Eq. (2) (`main.tex:254-259`) — whose entries are
     $(N_i p_{ii} (1 - p_{ii}))^{-1/2}$ on edges and $0$ on non-edges and on the diagonal —
     satisfies $N_i^{2/3}(\lambda_2(M^{(i)}) - 2 - 1/\mu_i) \xrightarrow{D} TW_1(\cdot)$.
   - *Discrepancy*: For the uncentered zero-diagonal matrix $M^{(i)}$ literal to
     Eq. (2), on $G(N, 1/2)$ (which satisfies $N p_{ii} = N/2 \ge N^{1/3}$ for all
     $N \ge 3$ and $N(1 - p_{ii}) = N/2 \ge N^{1/3}$), subtracting the rank-1 mean matrix
     $N^{-1/2} \mathbf{1}\mathbf{1}^\top$ leaves a zero-diagonal centered Wigner matrix $W$ minus
     the diagonal shift $N^{-1/2} I$. By rank-1 Cauchy–Weyl interlacing,
     $\lambda_2(M) \le \lambda_1(W) - N^{-1/2}$. Since $\lambda_1(W) \le 2 + N^{-7/12}$ with
     probability at least $1 - 1/N$ for large $N$, the rescaled statistic satisfies
     $N^{2/3}(\lambda_2(M) - 2 - 1/\mu) \le N^{1/12} - N^{1/6} \to -\infty$ in probability and
     cannot converge in distribution to any probability measure. (Compare Lee and Schnelli, *Ann.
     Appl. Probab.* 26(6), 2016, and centered Erdős–Rényi edge
     universality results where the edge expectation $p_{ii}$ is subtracted off the off-diagonal
     entries.)
   - *Formalization*: Disproved under standard Lean axioms in
     `Papers.arxiv_2507_15471.refutes_TW_thm`. Downstream results not formalized (depend on
     Theorem 2.1, and independently disproved below): Theorem 3.1, Corollary 3.2, Theorem 3.3,
     Corollary 3.4.

2. **Theorem 3.1 (`main.tex:348-356`, Eq. (10),
   `arXiv:2507.15471v2`)**
   - *Compiled claim*: Under Assumption A1 (balanced communities), for a consistent
     community estimator $\hat{g}$ and $K_\star^{(n)} = O(\log n)$, whenever
     $\hat{G}_{\rho_n}(i,i) \ge (n/K_\star^{(n)})^{-2/3}$ for all $i$, the plug-in statistic
     $(n/K_\star^{(n)})^{2/3}(\lambda_2(\hat{M}^{(i)}) - 2 - 1/\hat{\mu}_i)$ converges in
     distribution to $TW_1(\cdot)$.
   - *Discrepancy*: For the uncentered plug-in matrix $\hat{M}^{(i)}$ (Eq. (4),
     `main.tex:291-295`), the same $-N_i^{-1/2}$ diagonal bias persists whenever $p_{ii}$ is
     bounded away from $0$. Constructing the balanced assortative SBM with $K_\star^{(n)} = O(\log n)$,
     within-block edge probability $1/2$, and between-block probability $1/4$, the empirical
     densities $\hat{G}_{\rho_n}(i,i)$ lie uniformly in $[1/4, 3/4]$ (exceeding
     $((n + 1)/K_\star^{(n)})^{-2/3}$ for large $n$) with probability tending to $1$, a genuine
     graph-only consistent community estimator (`commonNeighborEstimator`) exists, and for *every*
     consistent community estimator $\hat{g}$ the statistic `estNullBlockStat` diverges to $-\infty$
     in probability and fails to converge in distribution to any probability law.
   - *Formalization*: Disproved under standard Lean axioms in
     `Papers.arxiv_2507_15471.refutes_est_TW_thm`. Downstream results not formalized (depend on
     Theorem 3.1, and independently disproved below): Corollary 3.2, Theorem 3.3, Corollary 3.4.

3. **Corollary 3.2 (`main.tex:364-371`, Eq. (11), `arXiv:2507.15471v2`)**
   - *Compiled claim*: For dense graphs ($\hat{G}_{\rho_n}(i,i) = O(1)$) with
     $K_\star^{(n)} = O(n^{1/4 - \tau})$ ($\tau > 0$), the same plug-in statistic
     $(n/K_\star^{(n)})^{2/3}(\lambda_2(\hat{M}^{(i)}) - 2 - 1/\hat{\mu}_i)$ converges in
     distribution to $TW_1(\cdot)$.
   - *Discrepancy*: For every $\tau \in (0, 1/4)$, the balanced assortative SBM with
     $K_\star^{(n)} = \max(2, \lfloor (n+1)^{1/4 - \tau} \rfloor)$ and edge probabilities
     $G(i,i) = 1/2$, $G(i,j) = 1/4$ ($i \neq j$) satisfies all standing assumptions, admits a
     genuine graph-only consistent community estimator (`commonNeighborEstimator`), and has all
     empirical diagonal densities in $[1/4, 3/4]$ with probability tending to $1$, yet for *every*
     consistent community estimator $\hat{g}$ the statistic `estNullBlockStat` diverges to $-\infty$
     in probability and cannot converge in distribution to any probability measure.
   - *Formalization*: Disproved under standard Lean axioms in
     `Papers.arxiv_2507_15471.refutes_cor_est_TW`. Downstream results not formalized (depend on
     Corollary 3.2, and independently disproved below): Theorem 3.3, Corollary 3.4.

4. **Theorem 3.3 (`main.tex:380-386`, Eq. (13), `arXiv:2507.15471v2`)**
   - *Compiled claim*: When testing at an under-fitted block count $K < K_\star^{(n)}$, the
     asymptotic power $P_{H_1}(T_{n,K} \ge t_{1 - \alpha/K})$ converges to $1$.
   - *Discrepancy*: In Step 6 of Algorithm 1 (`main.tex:319-324`), whenever $\hat{G}(i,i) > 0.5$,
     the statistic evaluates $\lambda_2(\hat{M}_c^{(i)})$ on the *complement* block subgraph. On
     the dense balanced assortative 2-community SBM with $G_{\text{dense}} = \begin{pmatrix} 0.9 & 0.6 \\ 0.6 & 0.9 \end{pmatrix}$
     (so $0.6 < 0.9$, strictly assortative, where `commonNeighborEstimator` consistently recovers
     `gAlt` at $K = 2$) tested at $K = 1 < 2$, the overall edge density concentrates around
     $3/4 > 1/2$, triggering the complement branch with probability tending to $1$. However, the
     complement SBM has block probability matrix
     $1 - G_{\text{dense}} = \begin{pmatrix} 0.1 & 0.4 \\ 0.4 & 0.1 \end{pmatrix}$, which is
     *disassortative*: its rank-1 community signal enters with a negative sign (`-Q` in the
     spectral decomposition), leaving $\lambda_2(\hat{M}_c^{(0)}) \le 1.9 < 2$ with high
     probability. Consequently, $T_{n,1} \to -\infty$ in probability, so for *every* threshold
     $t \in \mathbb{R}$ and *every* estimator $\hat{g}$, the rejection probability
     $P(T_{n,1} \ge t) \to 0$ instead of $1$.
   - *Formalization*: Disproved under standard Lean axioms in
     `Papers.arxiv_2507_15471.refutes_asm_power`. Downstream results not formalized (depend on
     Theorem 3.3, and independently disproved below): Corollary 3.4.

5. **Corollary 3.4 (`main.tex:432-437`, Eq. (14), `arXiv:2507.15471v2`)**
   - *Compiled claim*: The sequential estimator $\hat{K}$ of Eq. (12) satisfies
     $P(\hat{K} = K_\star^{(n)}) \to 1$ under Assumption A1 whenever a consistent
     community estimator exists at $K_\star^{(n)}$ and either
     (i) $K_\star^{(n)} = O(n^{1/4 - \tau})$ with $G_{\rho_n}(i,i) = O(1)$, or
     (ii) $K_\star^{(n)} = O(\log n)$ with $G_{\rho_n}(i,i) = O((n/K_\star^{(n)})^{-2/3})$.
   - *Discrepancy (Regime (i))*: On the dense balanced assortative 2-community SBM with
     $G_{\text{dense}}$ (`0.9` within-block, `0.6` between-block), $K_\star^{(n)} = 2 =
     O(n^{1/4 - \tau})$, $G_{\rho_n}(i,i) = O(1)$, and `commonNeighborEstimator` provides a genuine
     graph-only consistent estimator at $K = 2$. Yet by the complement-sign reversal at $k = 1$,
     $T_{n,1} \to -\infty$ in probability, so for every reference law $\mu_{TW}$, significance level
     $\alpha$, and sequence of community estimators $\hat{g}$, Algorithm 1 immediately accepts at
     $k = 1$, yielding $P(\hat{K} = 1) \to 1$ and $P(\hat{K} = 2) \to 0$. (Regime (ii) additionally
     relies directly on the refuted Theorem 3.1 and Theorem 3.3.)
   - *Formalization*: Disproved under standard Lean axioms in
     `Papers.arxiv_2507_15471.refutes_hatk_dense`. Downstream results not formalized (depend on
     Corollary 3.4): None (no subsequent compiled theorems or corollaries in `main.tex`).

### Formalization Notes (Minor Source Typographical Discrepancies)

The following typographical slips in `main.tex` are disambiguated
from the surrounding mathematical prose when formalizing the definitions and algorithms:
- In Eq. (5) (`main.tex:296-299`), both cases of $\hat{M}_c^{(i)}(u,v)$ print
  `A_{\star}^{(i)}(u,v) = 0` and denote the vertex count by $N_{c,i}$; Section 2.4 prose
  (`main.tex:287`) specifies that the complement connects non-edges (`A = 0` with $u \neq v$) and
  disconnects edges (`A = 1`) on the same $N_i$ vertices with no self-loops, formalized as
  `estComplScaledAdjMatrix` via `(blockSubgraph A gHat k)ᶜ`.
- In Eq. (6) of Algorithm 1 (`main.tex:322`), the complement branch prints `\lambda_2(\hat{M})^{(i)}`
  for `\lambda_2(\hat{M}_c^{(i)})` (referenced in `main.tex:313`); `blockTestStat` uses
  `estComplScaledAdjMatrix A gHat k` in the `1 / 2 < p_k` branch.
- In Eq. (9) (`main.tex:333`), $H_1$ prints "$\exists$ at least one block that is
  Erdős Rényi" for "not Erdős Rényi"; Algorithm 1 Step 8 (`main.tex:335`) and Eq. (12)
  (`main.tex:375`) define acceptance explicitly via the inequality
  $T_{n,k} \le t_{1-\alpha/k}$, which `smtEstimateK` follows directly.
- In Theorem 3.3 (`main.tex:381`), "when the true number of blocks $K < K_\star^{(n)}$"
  refers to a tested candidate count $K < K_\star^{(n)}$ (as clarified in the discussion of the
  under-fitted model at `main.tex:388`).
- In Corollary 3.4 (`main.tex:433`), condition (ii) prints
  $G_{\rho_n}(i,i) = O((n/K_\star^{(n)})^{-2/3})$ without restating the lower sparsity bound
  $G_{\rho_n}(i,i) \ge (n/K_\star^{(n)})^{-2/3}$ from Theorem 3.1 (`main.tex:354`,
  `439`) and Theorem 2.1 (`main.tex:267`).
- In Section 5 (`main.tex:611, 627`), the correlation thresholding graphs are defined with strict
  inequality `R(i,j) > q_κ`, whereas the Section 5.2 summary prose (`main.tex:676`) prints `≥ κ`;
  `corrThresholdGraph` matches the formal display definitions (`main.tex:611, 627`).
