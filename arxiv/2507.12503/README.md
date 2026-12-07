# Lean 4 Formalization of `arXiv:2507.12503v2`: Complex Non-Backtracking Matrix for Directed Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Keishi Sando and
Hideitsu Hino, *"Complex non-backtracking matrix for directed graphs"*, `arXiv:2507.12503v2`
(`main.tex`, DOI `10.1093/comnet/cnaf012`), together with
machine-checked counterexamples on intended-domain carriers and sharp amended statements.

---

### 1. Unlabelled Corollary in Section 3.2 (`main.tex`, lines 561–565)

#### Statement in `arXiv:2507.12503v2`

Section 3.2 (`main.tex`, lines 561–565) states without qualification:

> **Corollary.** Let $(\lambda, \bm{u}) \in \mathbb{C} \times \mathbb{C}^{2m}$ be an eigenpair
> for $B_\alpha$. Then,
> $(\lambda, \begin{pmatrix} \bm{u}_\alpha^{\mathrm{out}} \\ \bm{u}_\alpha^{\mathrm{in}} \end{pmatrix})$
> is an eigenpair for the matrix described in the right-hand side of Eq. (7).

#### Note

Theorem 1 (`inOutVector_complexNonBacktrackingMatrix_mulVec` in
`Papers/arxiv_2507_12503/InOutEigenpairs.lean`) unconditionally yields the linear equation
$$\begin{pmatrix} A_\alpha & -I \\ D - I & \mathbf{0} \end{pmatrix} \begin{pmatrix} \bm{u}_\alpha^{\mathrm{out}} \\ \bm{u}_\alpha^{\mathrm{in}} \end{pmatrix} = \lambda \begin{pmatrix} \bm{u}_\alpha^{\mathrm{out}} \\ \bm{u}_\alpha^{\mathrm{in}} \end{pmatrix}$$
(`inOutBlockMatrix_mulVec_inOutVector_of_mulVec_eq`). However, an eigenpair requires a **nonzero**
eigenvector, and the stacked vertex vector $(\bm{u}_\alpha^{\mathrm{out}}, \bm{u}_\alpha^{\mathrm{in}})^\top$
can vanish identically when $\lambda \in \{1, -1\}$. Moreover, $\lambda$ itself need not be an
eigenvalue of the $2n \times 2n$ block matrix $\begin{pmatrix} A_\alpha & -I \\ D - I & \mathbf{0} \end{pmatrix}$.

#### Machine-Checked Counterexample (`InOutEigenpairs.lean`)

On the loopless bidirectional complete digraph $K_4$ (`k4Digraph`, $n = 4$ vertices, $m = 6$
unoriented edges, $12$ darts) with $\alpha = i$ ($\|i\| = 1$, $i^4 = 1$), the explicit nonzero
dart vector `k4CounterexampleVec` (`+1` on $\{01, 23\}$, `-1` on $\{02, 13\}$, `0` on $\{03, 12\}$)
satisfies:

- `k4CounterexampleVec ≠ 0` and $B_i u = -u$ (`isMatrixEigenpair_k4CounterexampleVec`), so
  $(-1, u)$ is a genuine eigenpair of $B_i$;
- `outVector k4Digraph Complex.I k4CounterexampleVec = 0` and
  `inVector k4Digraph k4CounterexampleVec = 0`, hence
  `inOutVector k4Digraph Complex.I k4CounterexampleVec = 0`
  (`inOutVector_k4CounterexampleVec_eq_zero`,
  `not_isMatrixEigenpair_inOutVector_k4Counterexample`);
- $\det(\mathrm{inOutBlockMatrix}(K_4, i) - (-1)I) = 48 \neq 0$
  (`det_inOutBlockMatrix_k4Digraph_sub_neg_one`), so $-1$ admits no nonzero eigenvector at all
  in $\mathbb{C}^{2n}$ (`not_exists_isMatrixEigenpair_inOutBlockMatrix_k4`,
  `not_forall_isMatrixEigenpair_inOutBlockMatrix`).

#### Adjusted formulations (`InOutEigenpairs.lean`)

- **Exact characterization**: `isMatrixEigenpair_inOutBlockMatrix_iff` and
  `isMatrixEigenpair_inOutBlockMatrix_iff_or` prove that for any loopless digraph $G$, unit-modulus
  $\alpha$, and eigenpair $(\mu, u)$ of $B_\alpha$, $(\mu, (u_\alpha^{\mathrm{out}}, u_\alpha^{\mathrm{in}}))$
  is an eigenpair of the $2n \times 2n$ block matrix if and only if
  `inOutVector G α u ≠ 0` (equivalently `outVector G α u ≠ 0 ∨ inVector G u ≠ 0`).
- **Spectral exclusion repair**: `outVector_ne_zero_of_isMatrixEigenpair`,
  `isMatrixEigenpair_inOutBlockMatrix_of_sq_ne_one`, and
  `isMatrixEigenpair_inOutBlockMatrix_of_ne_one_of_ne_neg_one` prove that whenever $\mu^2 \neq 1$
  (equivalently $\mu \neq 1$ and $\mu \neq -1$), `outVector G α u ≠ 0` holds automatically and
  $(\mu, (u_\alpha^{\mathrm{out}}, u_\alpha^{\mathrm{in}}))$ is unconditionally an eigenpair of the
  $2n \times 2n$ block matrix (`isMatrixEigenpair_inOutBlockMatrix_nonvacuity`).

---

### 2. Lemma 3 on the Spectra of $T_1$ and $T_2$ (`main.tex`, lines 844–846 and 1068–1086)

#### Statement in `arXiv:2507.12503v2`

For cluster count $K$ and parameters $e \in (1/2, 1)$ and $f, g \in \mathbb{R}_+$ with $f > g$,
Lemma 3 (Section 4.4, lines 844–846) states:

> **Lemma 3.** The matrix $T_1$ has a single real eigenvalue and all remaining eigenvalues are
> purely imaginary. Similarly, the matrix $T_2$ has a single real eigenvalue, with the others
> denoted as $(f - g) \exp\left(\frac{2\pi\sqrt{-1}}{K} k\right)$, $k = 1, \dots, K - 1$.

#### Note

The circulant eigenvalue formulas computed in Appendix C (`main.tex`, lines 1079–1085) —
$\lambda_0 = K/2$ and $\lambda_k = i(2e - 1)\sin(2\pi k / K)$ for $T_1$, and
$\mu_0 = f + (K - 1)g$ and $\mu_k = (f - g)\exp(2\pi i k / K)$ for $T_2$ — are exact
(`cyclicImbalanceMatrix_mulVec_fourierMode`, `cyclicShiftAffinityMatrix_mulVec_fourierMode`).
However, whenever $K$ is **even** ($K \ge 4$ for $T_1$, $K \ge 2$ for $T_2$), setting $k = K/2$
yields a **second distinct real eigenvalue**:

- For $T_1$: $\lambda_{K/2} = i(2e - 1)\sin(\pi) = 0 \neq K/2$, which is real rather than purely
  imaginary with nonzero imaginary part;
- For $T_2$: $\mu_{K/2} = (f - g)\exp(\pi i) = g - f < 0 < f + (K - 1)g$, which is also real.

#### Machine-Checked Counterexamples (`CyclicClusterSpectra.lean`)

- **General even-$K$ counterexamples**:
  `cyclicImbalanceMatrix_even_two_real_eigenvalues` ($K \ge 4$, `Even K`) and
  `cyclicShiftAffinityMatrix_even_two_real_eigenvalues` ($K \ge 2$, `Even K`, $0 \le g < f$)
  exhibit explicit nonzero real eigenvectors for both distinct eigenvalues.
- **Concrete $K = 4$ counterexamples**:
  - `cyclicImbalanceMatrix_four_counterexample` proves that $T_1(4, 3/4)$ ($3/4 \in (1/2, 1)$)
    has two distinct real eigenvalues `2` and `0`, giving a counterexample to uniqueness of the real eigenvalue;
  - `cyclicShiftAffinityMatrix_four_counterexample` proves that $T_2(4, 2, 1)$ ($0 \le 1 < 2$)
    has two distinct real eigenvalues `5` and `-1`, giving a counterexample to uniqueness of the real eigenvalue.

#### Adjusted formulations (`CyclicClusterSpectra.lean`)

Under the standing parameter assumptions ($e \in (1/2, 1)$ with $K \ge 3$ for $T_1$, and
$0 \le g < f$ with $K \ge 2$ for $T_2$), uniqueness of the real eigenvalue holds **if and only if
`Odd K`**:

- `t1Eigenvalue_im_ne_zero_iff_odd`: every mode $k \neq 0$ of $T_1$ has $\mathrm{Re}(\lambda_k) = 0$
  and $\mathrm{Im}(\lambda_k) \neq 0$ if and only if `Odd K`;
- `t2Eigenvalue_im_ne_zero_iff_odd`: every mode $k \neq 0$ of $T_2$ has $\mathrm{Im}(\mu_k) \neq 0$
  if and only if `Odd K`;
- `existsUnique_real_eigenvalue_cyclicImbalanceMatrix_iff_odd`: $T_1$ has a unique real
  eigenvalue (namely $K/2$) if and only if `Odd K`;
- `existsUnique_real_eigenvalue_cyclicShiftAffinityMatrix_iff_odd`: $T_2$ has a unique real
  eigenvalue (namely $f + (K - 1)g$) if and only if `Odd K`.

---

### 3. Pairwise Log-Ratio Equation in Appendix B (`main.tex`, lines 1060–1066)

#### Statement in `arXiv:2507.12503v2`

Under uniform priors $\psi_u(a) = n_a = 1/K$, constant degree parameter $c = \sum_b c_{ab}$, and
linearized perturbations $\nu_{u\to v}(a) = n_a + \delta_{u\to v}(a)$, Appendix B (`main.tex`,
lines 1062–1064) writes the pairwise log-ratio equation for $a \neq b$ as:

$$\frac{\delta_{u\to v}(a)}{n_a} - \frac{\delta_{u\to v}(b)}{n_b} = -(h(a) - h(b)) + \sum_{w \in N_u \setminus \{v\}} \sum_d \frac{1}{c} (c_{ad} - c_{bd}) \delta_{w\to u}(d).$$

#### Note

Linearizing the neighbor sum inside Eq. (9) (`main.tex`, line 1053) around $n_d = 1/K$ gives
$$\sum_d c_{ad} \nu_{w\to u}(d) = \sum_d c_{ad} \left(\frac{1}{K} + \delta_{w\to u}(d)\right) = \frac{c}{K} + \sum_d c_{ad} \delta_{w\to u}(d).$$
Applying $\log(C + x) \approx \log C + x / C$ at $C = c / K$ therefore yields the coefficient
$\frac{K}{c} (c_{ad} - c_{bd}) \delta_{w\to u}(d)$ rather than the printed
$\frac{1}{c} (c_{ad} - c_{bd}) \delta_{w\to u}(d)$. Under the literal printed $1/c$ factor, summing
over $b \neq a$ produces an extra factor of $1/K$:
$$\delta_{u\to v}(a) = \frac{1}{K} \sum_{w \in N_u \setminus \{v\}} \sum_d \frac{c_{ad}}{c} \delta_{w\to u}(d)$$
(`bp_linearized_delta_eq_of_literal_pairwise_log_ratio`), which fails to recover the linearized
update (`main.tex`, line 798) and Eq. (8) (`main.tex`, line 818). Moreover, summing
$\sum_d (c_{ad} - c_{bd}) \delta_{w\to u}(d)$ over $b \neq a$ uses the constant column-sum
identity $\sum_b c_{bd} = c$ alongside the stated row-sum assumption $c = \sum_b c_{ab}$ (both hold
automatically for symmetric or circulant matrices such as $T_1$ and $T_2$); `BeliefPropagation.lean`
exposes both `hrow` and `hcol` explicitly.

#### Machine-Checked Counterexample and Adjusted Formulation (`BeliefPropagation.lean`)

- **Literal-equation discrepancy and counterexample**:
  `bp_linearized_delta_eq_of_literal_pairwise_log_ratio` derives the exact $1/K$-scaled equation from
  the literal printed $1/c$ formula, and `bp_literal_pairwise_log_ratio_counterexample` /
  `not_forall_bp_literal_pairwise_log_ratio_implies_kronecker_delta_eq` exhibit a concrete $K = 2$
  counterexample on $K_4$ with $C_{\mathrm{mat}} = \mathrm{diag}(2, 2)$, $c = 2$, and nonzero
  zero-sum $\delta_{\mathrm{msg}}$ satisfying the literal $1/c$ equation while violating Eq. (8).
- **Factor-$K$ repair**: `bp_linearized_delta_eq_of_pairwise_log_ratio`,
  `bp_linearized_delta_eq_of_bpExternalField`, and
  `bp_pairwise_log_ratio_implies_kronecker_delta_eq` restore the exact $(K / c)$ coefficient and
  recover Eq. (8) (`bp_pairwise_log_ratio_nonvacuity`).

## Source & Attribution

- **Title**: *Complex non-backtracking matrix for directed graphs*
- **Author(s)**: Keishi Sando, Hideitsu Hino
- **Copyright**: Copyright © 2025 Keishi Sando, Hideitsu Hino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.12503 (`arXiv:2507.12503v2`); DOI: https://doi.org/10.1093/comnet/cnaf012; Journal of Complex Networks, Volume 13, Issue 4, August 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory formalizes the mathematical definitions, lemmas, theorems, corollaries, algebraic
derivations, and concrete examples of Keishi Sando and Hideitsu Hino, *"Complex non-backtracking
matrix for directed graphs"* (`arXiv:2507.12503v2`, `main.tex`),
entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
external axiomatized theorems and zero open-conjecture hypotheses.

All declarations live strictly inside `namespace Papers.arxiv_2507_12503` and are built directly
on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`Digraph`,
`Digraph.adjMatrix`, `SimpleGraph.Walk`, `SimpleGraph.Walk.IsReduced`, `SimpleGraph.dartSymmEquiv`,
`Matrix.rowCirculant`, `PowerSeries.expand`, `RatFunc ℂ`).

### Formalized Scope vs. Non-Mathematical Experimental Sections

- **Formalized mathematical core**:
  - **Section 2.1**: directed-edge trichotomy (`BiAdj`, `StrictOutAdj`, `StrictInAdj`),
    directional neighborhoods and degrees, diagonal degree matrix $D$, mixed vs. directed walks,
    non-backtracking (`IsReduced`) walks, closed-walk powers, tails, primitivity, cyclic equivalence
    `#[C] = |C|`, modular rotation $r(W) \bmod R$, Hermitian adjacency $A_\alpha$ (Eq. (1)),
    standard NBT matrix $B$, complex non-backtracking matrix $B_\alpha = B\Lambda$ (Eq. (2)),
    directional decompositions, edge-to-vertex vectors $g_\alpha^{\mathrm{in}}, g_\alpha^{\mathrm{out}}$
    (Eqs. (3)–(4)), and walk-count matrices $P_{(k,r)}, r_k, Q_{(k,r)}, n_{(k,r)}$.
  - **Section 2.2**: recurrences for $P_{(2,r)}$ and $P_{(k,r)}$ ($k \ge 3$, Eq. (5)), Lemma 1
    ($r_k$), Lemma 2 ($Q_{(k,r)}$), Corollary 1 ($(B_\alpha)^k$), and the Section 3.1 trace
    identity $\mathrm{tr}(Q_{(k,r)}) = n_{(k,r)}$.
  - **Section 3.1**: formal power-series and complex analytic weighted Ihara zeta function
    $z_X(u;\alpha)$, Eq. (6), Jacobi trace-log derivation of $z_X(u;\alpha)^{-1} = \det(I - u B_\alpha)$,
    absolute Euler product convergence inside $\|u\| \cdot |V| < 1$, and Corollary 2 ($\det(I - u B_\alpha)
    = (1 - u^2)^{m-n} \det(I - u A_\alpha + u^2(D - I))$) over $\mathbb{C}[X]$, $\mathbb{C}(X)$, and $\mathbb{C}$.
  - **Section 3.2**: Theorem 1 (Eq. (7)) relating $B_\alpha g$ via $(g_\alpha^{\mathrm{out}}, g_\alpha^{\mathrm{in}})$
    to $\begin{pmatrix} A_\alpha & -I \\ D - I & \mathbf{0} \end{pmatrix}$, plus a counterexample
    and adjusted formulations for the unlabelled corollary (`## Formalization Notes`).
  - **Section 4.1–4.2**: spectral embedding and row normalization steps 1–6 of Algorithm 1
    (`CNBT-SC`) and exact algebraic identities for the circular DSBM/DCSBM orientation and expected
    degree parameters ($F_{a,b}$, $\Gamma_{\mathrm{correct}}, \Gamma_{\mathrm{reverse}}, \Gamma_{\mathrm{intra}}$).
  - **Section 4.4 & Appendices B–C**: linearized belief-propagation reshaping and
    Kronecker–Sylvester equivalence (Eq. (8)), explicit digraph $B$ and $B_\alpha$ bridges,
    external-field and pairwise log-ratio derivations (Appendix B, Eq. (9) and missing factor-of-$K$
    repair under `## Formalization Notes`), circulant spectral analysis of $T_1$ and $T_2$ (Lemma 3
    and Appendix C), parity counterexamples and sharp `Odd K` iff repairs (`## Formalization Notes`),
    and the BP eigenvector bridge to $B_i$ and $B_{\zeta_K}$.
  - **Appendix A**: full verification of Figure 1, exact $4\times 4$ $A_\alpha$ and $10\times 10$
    $B_\alpha$, all 9 Table 1 walks/cycles, diagonal uniqueness of $C_4$ in $Q_{(6,2)}$, and joint
    intended-domain non-vacuity theorems.
- **Outside the scope of formal deductive claims**:
  - Empirical ARI benchmark plots from randomized DSBM/DCSBM sampling runs (Section 4.2–4.3,
    Figures 1–2);
  - The heuristic K-means clustering post-processing step in Algorithm 1 step 7;
  - The informal large-graph $N \to \infty$ approximation narrative in Appendix B prior to the exact
    linearized algebraic equations (`bpExternalField`, `bp_linearized_delta_eq_of_pairwise_log_ratio`).

---

## Module Map

| Module | Source correspondence | Summary of contents |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2507_12503/Defs.lean) | Section 2.1 (lines 114–161) | Edge trichotomy, directional degrees/neighborhoods, $D$, mixed vs. directed walks, $2m$-dart pairing |
| [Cycles.lean](Papers/arxiv_2507_12503/Cycles.lean) | Section 2.1, 3.1 (lines 155–192, 442) | `IsReduced` walks, tails, primitivity, cyclic shift equivalence, `#[C] = |C|`, modular rotations |
| [Matrices.lean](Papers/arxiv_2507_12503/Matrices.lean) | Section 2.1 (lines 191–244, 258–273) | $A$, $A_\alpha$, $B$, $\Lambda$, $B_\alpha = B\Lambda$, directional decompositions, $g_\alpha^{\mathrm{in}}, g_\alpha^{\mathrm{out}}$ |
| [WalkMatrices.lean](Papers/arxiv_2507_12503/WalkMatrices.lean) | Section 2.1 (lines 245–257, 279–283) | $P_{(k,r)}, r_k, Q_{(k,r)}, n_{(k,r)}$ and `k = 0, 1` base identities |
| [WalkCounts.lean](Papers/arxiv_2507_12503/WalkCounts.lean) | Section 2.2, 3.1 (lines 284–391, 471–473) | $P_{(2,r)}$, Eq. (5), Lemma 1 ($r_k$), Lemma 2 ($Q_{(k,r)}$), Corollary 1 ($(B_\alpha)^k$), $\mathrm{tr}(Q_{(k,r)}) = n_{(k,r)}$ |
| [InOutEigenpairs.lean](Papers/arxiv_2507_12503/InOutEigenpairs.lean) | Section 3.2 (lines 486–569) | Theorem 1 (Eq. (7)), linear pushforward, $K_4$ counterexample, sharp `inOutVector ≠ 0` and $\lambda^2 \neq 1$ repairs |
| [BeliefPropagation.lean](Papers/arxiv_2507_12503/BeliefPropagation.lean) | Section 4.4, Appendix B (lines 776–822, 847–855, 1023–1066) | `bpMat`, Kronecker–Sylvester Eq. (8), digraph $B$/$B_\alpha$ bridges, external field & Appendix B log-ratio repair |
| [CyclicClusterSpectra.lean](Papers/arxiv_2507_12503/CyclicClusterSpectra.lean) | Section 4.4, Appendix C (lines 823–855, 1068–1086) | Circulant spectra of $T_1, T_2$, Lemma 3 even-$K$/`K = 4` counterexamples, sharp `Odd K` iff repairs, BP-to-$B_\alpha$ bridge |
| [IharaFormula.lean](Papers/arxiv_2507_12503/IharaFormula.lean) | Section 3.1 (lines 417–426) | Direct algebraic proof of Corollary 2 via Bass block matrices over $\mathbb{C}[X]$, $\mathbb{C}(X)$, and $\mathbb{C}$ |
| [WeightedZeta.lean](Papers/arxiv_2507_12503/WeightedZeta.lean) | Section 3.1 (lines 401–484) | Formal Euler product $z_X(u;\alpha)$, Eq. (6), Jacobi trace-log, $z_X(u;\alpha)^{-1} = \det(I - u B_\alpha)$ in `PowerSeries ℂ` |
| [AnalyticZeta.lean](Papers/arxiv_2507_12503/AnalyticZeta.lean) | Section 3.1 (lines 407–484) | Convergence of $z_X(u;\alpha)$ for $\|u\|\cdot|V| < 1$ and full three-way complex Corollary 2 |
| [Benchmark.lean](Papers/arxiv_2507_12503/Benchmark.lean) | Section 4.1–4.2, Appendix A (lines 597–673, 900–1021) | Appendix A 4-vertex digraph, Table 1 walks/cycles, Algorithm 1 steps 1–6, DSBM/DCSBM identities, joint non-vacuity |

---
