# Extreme Vulnerability to Intruder Attacks Destabilizes Network Dynamics (`arXiv:2502.08552v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, theorems, propositions, corollaries,
asymptotic expansions, mean-slope scaling law, and network-dynamics application results from
Amirhossein Nazerian, Sahand Tangerami, Malbor Asllani, David Phillips, Hernan Makse, and
Francesco Sorrentino, *Extreme vulnerability to intruder attacks destabilizes network dynamics*
(`arXiv:2502.08552v5`, source `Revised_final_NComm.tex`).

## Scope

- **Formalized analytical content**:
  - Directed algebraic connectivity $f(L)$ (Eq. (2)), transverse orthonormal bases of
    $\mathbf{1}^\perp$, and equivalence with `SimpleGraph.algebraicConnectivity` on undirected
    graphs.
  - Linear-system spectral abscissa $\alpha(M)$ and reactivity $\xi(M)$ (Methods IV.A,
    Theorem 8, Remark 3, Proposition 9, Corollary 10) on canonical `Matrix`
    spectral-abscissa and reactivity carriers.
  - Bidirectional and unidirectional intruder-attack augmented Laplacians $L_{\mathrm{aug}}^b$
    and $L_{\mathrm{aug}}^u$ (Eqs. (4)–(5)) and Propositions 2–5 (single-node budget
    concentration and nonpositivity / strict negativity for $c > 0$).
  - First-order perturbation expansions for small-budget balanced digraphs and large-budget
    general and balanced digraphs (Sections II.A–II.B, Methods IV.F–IV.G), including exact
    finite-$N$ unidirectional slope and intercept formulas and large-$c$ optimality results.
  - The unidirectional mean-slope scaling relation $\langle df/dc \rangle = -1/N$ for general
    digraphs with a simple ground eigenvalue of $V^\top \frac{\tilde{L} + \tilde{L}^\top}{2} V$
    and automatically for all balanced digraphs with $f(L) > 0$ (Section II.B, Methods IV.H).
  - Analytical properties of the three Section II.C applications: synchronous-manifold invariance
    for coupled oscillators (Eqs. (1), (11)–(12)) and attack-induced transverse/asymptotic
    consensus instability; the anti-phase sine sign-reversal identity (Eq. (14)) and linearized
    modal instability of the swing equation; and spectral mapping, Kronecker lifting, and
    attack-induced instability for Morbidi distributed formation control $F(L) = I - \exp(-3L)$
    (Eq. (15)).
  - Explicit Lean counterexamples and amended statements for six compiled-text discrepancies
    catalogued in `## Formalization Notes`.
- **Out of scope**: Numerical ODE trajectory simulations (Figs. 1, 4–6), empirical KONECT network
  dataset computations (Fig. 3), and uncompiled commented-out draft passages in
  `Revised_final_NComm.tex` (as well as unprovided Supplementary Notes referenced in the text).

## Module Map

| Source Section (`Revised_final_NComm.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2502_08552`) |
|:--- |:--- |:--- |
| Sec. II Eq. (2) (`eq:algeb`), digraph Laplacians & balance | [`Basic.lean`](Papers/arxiv_2502_08552/Basic.lean) | `symPart`, `IsZeroRowSum`, `IsBalanced`, `IsTransverseBasis`, `exists_isTransverseBasis`, `algConn`, `algConn_eq_minEigenvalue`, `algConn_eq_sInf_rayleigh`, `algConn_lapMatrix_eq_simpleGraph` |
| Matrix perturbation framework on $\mathbf{1}^\perp$ | [`Perturbation.lean`](Papers/arxiv_2502_08552/Perturbation.lean) | `algConn_perturbation_bounds`, `tendsto_algConn_add_smul_sub_div_nhdsGT`, `tendsto_algConn_smul_add_sub_atTop` |
| Methods IV.A (Thm 8, Rem 3, Prop 9, Cor 10) | [`TransverseReactivity.lean`](Papers/arxiv_2502_08552/TransverseReactivity.lean) | `reactivity_eq_maxEigenvalue_symPart`, `inst_growth_rate_eq_rayleigh`, `theorem_1_spectralAbscissa_le_reactivity`, `spectralAbscissa_eq_reactivity_of_isSymm`, `transverse_consensus_ode`, `remark_2_charpoly_eq_X_mul_transverse`, `remark_2_spectrum_eq_union_zero`, `prop_5_algConn_eq_neg_reactivity_neg`, `cor_1_transverse_spectralAbscissa_le_reactivity`, `erratum1Matrix_*`, `erratum2Matrix_*` |
| Sec. II Eqs. (4)–(5), Props 2–5, Methods IV.B–IV.E | [`AttackModels.lean`](Papers/arxiv_2502_08552/AttackModels.lean) | `padLaplacian`, `augBi`, `augUni`, `singleAttackVec`, `attackMatBi`, `attackMatUni`, `IsFeasibleAttack`, `prop1_bi_single_node_optimal`, `prop2_bi_le_neg_ratio`, `prop2_bi_nonpos`, `prop3_uni_single_node_optimal`, `prop4_uni_le_neg_div`, `prop4_uni_nonpos`, `erratum3_*` |
| Sec. II.A–II.B, Methods IV.F–IV.G (small-$c$ & large-$c$ asymptotics) | [`Asymptotics.lean`](Papers/arxiv_2502_08552/Asymptotics.lean) | `small_c_uni_tendsto`, `small_c_bi_tendsto`, `algConn_augUni_unique`, `algConn_augBi_unique`, `large_c_bi_tendsto`, `large_c_bi_lowest_indegree_optimal`, `uniScale`, `uniSlope`, `uniIntercept`, `large_c_uni_tendsto`, `large_c_uni_lowest_degree_optimal_of_isBalanced`, `tendsto_uniSlope_atTop`, `tendsto_uniBalancedCoeff_atTop`, `erratum4_small_c_k2`, `erratum5_*` |
| Sec. II.B–II.C, Methods IV.H (mean slope & applications) | [`MeanSlopeAndApps.lean`](Papers/arxiv_2502_08552/MeanSlopeAndApps.lean) | `meanAttackSymm`, `dotProduct_meanAttackSymm_mulVec_eq_neg_dotProduct`, `transverse_conj_meanAttackSymm_eq_neg_one`, `mean_slope_tendsto_neg_inv_card`, `mean_slope_of_isBalanced`, `erratum6_*`, `sync_manifold_invariance`, `attack_transverse_reactivity_pos_{bi,uni}`, `attack_asymptotic_instability_{bi,uni}_of_isSymm`, `swing_antiphase_coupling_{add,sub}_pi`, `swing_modal_unstable_root`, `morbidiMatrix`, `formationControlMatrix`, `formationControl_attack_instability` |
| Umbrella re-export | [`../arxiv-2502.08552.lean`](Papers/arxiv_2502_08552/) | Re-exports all six submodules |

## Formalization Notes

All entries below refer exclusively to the compiled text of `arXiv:2502.08552v5`
(`Revised_final_NComm.tex`, excluding commented-out draft passages). Each
discrepancy is accompanied by a machine-checked Lean 4 counterexample on canonical carriers
satisfying the paper's standing assumptions, together with the corresponding amended statement.

### 1. Equality Criterion in Theorem 8 (Methods IV.A, `Revised_final_NComm.tex`)

- **Source passage**: Following Theorem 8, the text states that equality
  $\xi(M) = \alpha(M)$ holds when the left and right eigenvectors of $M$ associated with the
  dominant eigenvalue $\lambda_1$ coincide, making $\mathbf{v}_1$ the maximizer of the symmetric
  Rayleigh quotient.
- **Note**: Coincidence of left and right eigenvectors for $\lambda_1$ implies that
  $\mathbf{v}_1$ is an eigenvector of $S = (M + M^\top)/2$ with eigenvalue $\operatorname{Re}(\lambda_1)$,
  but does not prevent a non-normal block orthogonal to $\mathbf{v}_1$ from producing a strictly
  larger eigenvalue of $S$.
- **Lean counterexample**: `Papers.arxiv_2502_08552.erratum1Matrix` in
  `TransverseReactivity.lean` uses
  $M = \begin{bmatrix} 2 & 0 & 0 \\ 0 & 0 & 10 \\ 0 & 0 & 0 \end{bmatrix}$. Its unique dominant
  eigenvalue is $2 = \alpha(M)$ with coincident unit left and right eigenvector $e_1 = [1,0,0]^\top$
  (`erratum1Matrix_dominant_left_right_eigenvector`), yet $\xi(M) = 5 > 2 = \alpha(M)$
  (`erratum1Matrix_spectralAbscissa`, `erratum1Matrix_reactivity`,
  `erratum1Matrix_spectralAbscissa_lt_reactivity`).
- **Formalized statement**: `spectralAbscissa_eq_reactivity_of_isSymm` proves $\alpha(M) = \xi(M)$
  when $M$ is symmetric (while Theorem 8 itself, $\alpha(M) \le \xi(M)$, holds unconditionally).

### 2. Intermediate Identity $L = V A V^\top$ in the Proof of Proposition 9 (Methods IV.A, `Revised_final_NComm.tex`)

- **Source passage**: In the proof of $f(L) = -\xi(-A)$ for a general asymmetric Laplacian $L$
  with $A = V^\top L V$, the text asserts $L = V A V^\top$.
- **Note**: Since $V V^\top = I - \frac{1}{N}\mathbf{1}\mathbf{1}^\top$ and
  $L \mathbf{1} = \mathbf{0}$, one has $V A V^\top = L - \frac{1}{N} \mathbf{1}(\mathbf{1}^\top L)$,
  which equals $L$ if and only if $\mathbf{1}^\top L = \mathbf{0}^\top$ (i.e., $L$ is balanced).
- **Lean counterexample**: `erratum2Matrix` in `TransverseReactivity.lean` takes the proper
  directed two-node Laplacian $L = \begin{bmatrix} 1 & -1 \\ 0 & 0 \end{bmatrix}$ (zero row sums,
  spectrum $\{0, 1\}$) and proves `erratum2Matrix_mul_transverseMatrix_mul_transpose_ne`:
  $V (V^\top L V) V^\top \neq L$ for every transverse orthonormal basis $V$.
- **Formalized statement**: `mul_transverseMatrix_mul_transpose_eq_self_iff` characterizes
  $V A V^\top = L \iff \mathrm{IsBalanced}\;L$. Proposition 9 itself
  (`prop_5_algConn_eq_neg_reactivity_neg`, $f(L) = -\xi(-A)$) holds without requiring $L = V A V^\top$
  because $\mathbf{z}^\top A \mathbf{z} = (V \mathbf{z})^\top L (V \mathbf{z})$ directly.

### 3. Index Ordering of the Test Vector $\mathbf{X}_0$ in Propositions 3 and 5 (Methods IV.C and IV.E, `Revised_final_NComm.tex`)

- **Source passage**: Both proofs take $\mathbf{X}_0 = [N, -1, -1, \dots, -1]^\top$ and assert
  that its Rayleigh quotient equals $-\frac{(N+1)^2 c}{N^2 + N}$ for $L_{\mathrm{aug}}^b$ (Eq. (4))
  and $-\frac{(N+1) c}{N^2 + N}$ for $L_{\mathrm{aug}}^u$ (Eq. (5)).
- **Note**: Because Eqs. (4)–(5) place the intruder at the last coordinate $N+1$ rather than
  the first coordinate, $[N, -1, \dots, -1]^\top$ places $N$ on an original network node and can
  yield a strictly positive Rayleigh quotient.
- **Lean counterexample**: `erratum3_bi_paperX0_rayleigh` and `erratum3_uni_paperX0_rayleigh` in
  `AttackModels.lean` evaluate `paperX0` ($[2, -1, -1]^\top$) on the connected undirected graph
  $K_2$ (`L = (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ`) under a single-node attack on node 2 with
  arbitrary budget $c$, obtaining Rayleigh quotient $3/2 > 0$ in both cases.
- **Formalized statement**: Using `intruderTestVec` $[-1, \dots, -1, N]^\top$ (placing $N$ on the
  intruder coordinate) recovers the exact claimed Rayleigh quotients $-\frac{N+1}{N} c$ and
  $-\frac{c}{N}$, proving Propositions 3 and 5 (`prop2_bi_le_neg_ratio`, `prop2_bi_nonpos`,
  `prop4_uni_le_neg_div`, `prop4_uni_nonpos`).

### 4. Small-Budget Slopes Evaluated at Fixed $N = 10$ (Section II.A, Fig. 2, Methods IV.F–IV.G, `Revised_final_NComm.tex`)

- **Source passage**: For a general $N$-node balanced directed graph in the small-budget limit, the
  text reports $f(L_{\mathrm{aug}}^u) = -0.1 c$ and $f(L_{\mathrm{aug}}^b) = -1.1 c$.
- **Note**: Evaluating $\mathbf{y}_0^\top \frac{P_i + P_i^\top}{2} \mathbf{y}_0$ at
  $\mathbf{y}_0 = \frac{1}{\sqrt{N(N+1)}} [1, \dots, 1, -N]^\top$ yields $-1/N$ (unidirectional)
  and $-(N+1)/N$ (bidirectional); the constants $-0.1$ and $-1.1$ correspond specifically to
  $N = 10$.
- **Lean counterexample**: `erratum4_small_c_k2` in `Asymptotics.lean` verifies on the connected
  undirected graph $K_2$ ($N = 2$, balanced, $f(L) = 2 > 0$) that the exact right-derivatives at
  $c = 0^+$ are $-1/2 \neq -0.1$ (unidirectional) and $-3/2 \neq -1.1$ (bidirectional).
- **Formalized statement**: `small_c_uni_bounds`, `small_c_uni_tendsto`, `small_c_bi_bounds`, and
  `small_c_bi_tendsto` prove the general-$N$ expansions $-c/N + O(c^2)$ and
  $-\frac{N+1}{N} c + O(c^2)$ for every balanced digraph with $f(L) > 0$ (together with exact
  $N = 1$ identities `algConn_augUni_unique` and `algConn_augBi_unique`).

### 5. Large-Budget Unidirectional Slope, Intercept, and Indegree-Only Dependence (Section II.A–II.B, Fig. 2, Methods IV.F, `Revised_final_NComm.tex`)

- **Source passage**: For large budget $c$ under a unidirectional attack on node $i$ in a balanced
  or general digraph, the text reports
  $f(L_{\mathrm{aug}}^u) = -\frac{\sqrt{2}+1}{2} c + (3 + 2\sqrt{2}) L_{ii}$ using the vector
  $\mathbf{y}_0^i = [0, \dots, 0, \sqrt{2}+1, 0, \dots, 0, -1]^\top \in \operatorname{range}(V)$,
  and concludes in Section II.B that in any directed graph at large $c$, $f(L_{\mathrm{aug}}^u)$ is
  determined by the indegree $L_{ii}$ of the targeted node.
- **Note**:
  1. The vector $\mathbf{y}_0^i$ has entry sum $\sqrt{2} \neq 0$ (so it does not lie in
     $\mathbf{1}^\perp = \operatorname{range}(V)$) and squared norm $4 + 2\sqrt{2} \neq 1$.
  2. Restricting $\frac{P_i^u + (P_i^u)^\top}{2}$ to $\mathbf{1}^\perp \subset \mathbb{R}^{N+1}$
     yields exact minimum eigenvalue $-\frac{1 + s}{2}$ with $s = \sqrt{\frac{2N}{N+1}} < \sqrt{2}$,
     and exact $O(1)$ intercept
     $$\frac{1 + s/2}{s(1+s)}\left[\left(1 + \frac{s}{2}\right) L_{ii} - \frac{1}{N+1} \sum_{k=1}^N L_{ki}\right].$$
     Even for balanced digraphs ($\sum_k L_{ki} = 0$), the $L_{ii}$ coefficient converges as
     $N \to \infty$ to $\frac{2 + \sqrt{2}}{4} \approx 0.8536$ rather than
     $3 + 2\sqrt{2} \approx 5.8284$.
  3. For non-balanced digraphs, the column-sum term $-\frac{1}{N+1}\sum_k L_{ki} =
     \frac{d_i^{\mathrm{out}} - d_i^{\mathrm{in}}}{N+1}$ introduces explicit outdegree dependence,
     so a higher-indegree node can be strictly more vulnerable than a lower-indegree node at large
     $c$.
- **Lean counterexamples**: In `Asymptotics.lean`:
  - `erratum5_paper_eigenvector_not_transverse` verifies $\sum_k (\mathbf{y}_0^i)_k = \sqrt{2} \neq 0$
    and $\|\mathbf{y}_0^i\|^2 = 4 + 2\sqrt{2} \neq 1$.
  - `erratum5_uni_slope_and_balanced_coeff_ne_paper` proves $-\frac{\sqrt{2}+1}{2} < \mathrm{uniSlope}\;N$
    for every $N \ge 1$ and $\frac{2+\sqrt{2}}{4} \neq 3 + 2\sqrt{2}$.
  - `erratum5_nonbalanced_higher_indegree_more_vulnerable` constructs the 3-node strongly connected
    positive-weight digraph `erratum5Adj` with $L_{00} = 1 < 2 = L_{11}$ and proves
    $f(L_{\mathrm{aug}}^u(\text{node } 1)) < f(L_{\mathrm{aug}}^u(\text{node } 0))$ for all
    sufficiently large $c$.
- **Formalized statement**: `large_c_uni_upper` and `large_c_uni_tendsto` prove the exact finite-$N$
  expansion for all zero-row-sum Laplacians; `large_c_uni_lowest_degree_optimal_of_isBalanced`
  confirms lowest-degree optimality for balanced digraphs; and `tendsto_uniSlope_atTop` /
  `tendsto_uniBalancedCoeff_atTop` establish the $N \to \infty$ limits $-\frac{1+\sqrt{2}}{2}$ and
  $\frac{2+\sqrt{2}}{4}$.

### 6. Difference-Quotient Sign in Eq. (8) and $\bar{P}$-Eigenspace Claim (Section II.B, Methods IV.H, `Revised_final_NComm.tex`)

- **Source passages**:
  1. Eq. (8) defines
     $\frac{df}{dc} := \lim_{c \to 0^-} \frac{\tilde{f} - f_{\mathrm{new}}}{c}$ for budget
     $c \ge 0$.
  2. Methods IV.H argues that the $N - 1$ eigenvectors of $\bar{P}$
     with eigenvalue $-1$ form a basis for $\mathbf{y}_0 \in \mathbf{1}^\perp \subset \mathbb{R}^{N+1}$,
     yielding $\mathbf{y}_0^\top \bar{P} \mathbf{y}_0 = -1$.
- **Discrepancies**:
  1. Because $c \ge 0$ and the numerator is $\tilde{f} - f_{\mathrm{new}}$ rather than
     $f_{\mathrm{new}} - \tilde{f}$, Eq. (8) gives the opposite sign $+1/N$ instead of $-1/N$ (and
     takes $c \to 0^-$ instead of $c \to 0^+$).
  2. The transverse subspace $\mathbf{1}^\perp \subset \mathbb{R}^{N+1}$ has dimension $N$, so
     $N - 1$ eigenvectors cannot span it; every $-1$-eigenvector of $\bar{P}$ in $\mathbf{1}^\perp$
     has last coordinate $0$, so the balanced ground mode $\mathbf{y}_0$ is orthogonal to that
     entire eigenspace and is not an eigenvector of $\bar{P}$.
- **Lean counterexamples**: In `MeanSlopeAndApps.lean`:
  - `erratum6_eq8_sign_counterexample` proves on the 1-node network $L = [0]$ that
    $(\tilde{f} - f_{\mathrm{new}})/c = 1$ for every $c \neq 0$, hence in both limits $c \to 0^+$
    and $c \to 0^-$, whereas $-1/N = -1$.
  - `erratum6_meanAttackSymm_not_eigenvector` proves for $N = 2$ and
    $\mathbf{y}_0 = [1, 1, -2]^\top \in \mathbf{1}^\perp$ that $\bar{P}\mathbf{y}_0 \neq -\mathbf{y}_0$
    and that $\mathbf{y}_0$ is orthogonal to every $-1$-eigenvector of $\bar{P}$ in $\mathbf{1}^\perp$.
- **Formalized statement**: `dotProduct_meanAttackSymm_mulVec_eq_neg_dotProduct` proves directly that
  $\mathbf{y}^\top \bar{P} \mathbf{y} = -\mathbf{y}^\top \mathbf{y}$ for every
  $\mathbf{y} \in \mathbf{1}^\perp$ (equivalently $V^\top \bar{P} V = -I_N$ in
  `transverse_conj_meanAttackSymm_eq_neg_one`), and `mean_slope_tendsto_neg_inv_card` /
  `mean_slope_of_isBalanced` establish the exact right-derivative mean-slope relation
  $\lim_{c \to 0^+} \frac{1}{N} \sum_{i=1}^N \frac{f(L_{\mathrm{aug}}^u(L, -c\mathbf{e}_i)) - f(\tilde{L})}{c} = -\frac{1}{N}$.

## Source & Attribution

- **Title**: *Extreme vulnerability to intruder attacks destabilizes network dynamics*
- **Author(s)**: Amirhossein Nazerian, Sahand Tangerami, Malbor Asllani, David Phillips, Hernan Makse, Francesco Sorrentino
- **Copyright**: Copyright © 2026 Amirhossein Nazerian, Sahand Tangerami, Malbor Asllani, David Phillips, Hernan Makse, Francesco Sorrentino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08552 (`arXiv:2502.08552v5`); arXiv nlin.AO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
