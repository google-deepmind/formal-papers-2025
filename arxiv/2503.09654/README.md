# Revisiting Products and Powers of $(m,p)$ and $(m,\infty)$-Isometries

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Mackey's paper *Revisiting products and powers of $(m,p)$ and
$(m,\infty)$-isometries* (`arXiv:2503.09654v2`).

## Formalization Notes

The notes below record five minor statement discrepancies encountered while formalizing Michael Mackey,
*Revisiting products and powers of $(m,p)$ and $(m,\infty)$-isometries*, `arXiv:2503.09654v2`
(`main.tex`), together with the corresponding counterexample
witnesses in `Papers/arxiv_2503_09654/Errata.lean` and the amended statements proved under
standard Lean axioms.

---

### 1. Shift Quantification in the Forward-Difference Definition of an $m$-Sequence

- **Compiled location**: Section 2, Remark 6 (`\label{rem:5}`, `main.tex` lines 383–386).
- **Source text**: Defines an $m$-sequence as any real sequence $(a_n)_{n \in \mathbb{N}^0}$
  satisfying $\sum_{k=0}^{m} (-1)^k \binom{m}{k} a_k = 0$, and states that this is equivalent to
  interpolation on $\mathbb{N}^0$ by a polynomial $q \in \mathcal{P}^{m-1}$ ($a_k = q(k)$ for all
  $k \in \mathbb{N}^0$).
- **Note**: For a linear operator orbit $a_k = \lVert T^k x \rVert^p$, vanishing at $n = 0$
  for every $x \in X$ automatically implies vanishing at every shifted starting index $n$ by
  substituting $T^n x$ for $x$. For a standalone real sequence $(a_n)_{n \in \mathbb{N}^0}$,
  however, the single unshifted relation $\sum_{k=0}^{m} (-1)^k \binom{m}{k} a_k = 0$ constrains
  only $(a_0, \dots, a_m)$ and leaves $a_n$ for $n > m$ unrestricted.
- **Counterexample and formalization**: `spikeSeq m` ($a_{m+1} = 1$ and $a_n = 0$ for $n \neq m + 1$)
  satisfies the unshifted sum (`unshiftedAltSumZero_spikeSeq`) for every $m$, yet admits no
  interpolating polynomial of degree $\le m - 1$ (`not_exists_polynomial_eval_eq_spikeSeq`,
  `not_isMPSequence_spikeSeq` in `Errata.lean`). Requiring the $m$-th forward difference
  $\sum_{k=0}^{m} (-1)^k \binom{m}{k} a_{n+k} = 0$ to vanish for all $n \in \mathbb{N}$
  (`IsMPSequence` in `Defs.lean`) restores exact equivalence with degree-$\le (m-1)$ polynomial
  interpolation (`isMPSequence_iff_exists_polynomial`).

---

### 2. Row and Column Degree Ordering in the Proof of Theorem 11

- **Compiled location**: Section 4, Proof of Theorem 11 (`\label{thm:prod}`, `main.tex` lines
  510–515).
- **Source text**: For commuting operators $T$ (an $(m,p)$-isometry) and $S$ (an $(n,p)$-isometry),
  the proof defines $a_{ij} = \lVert S^i T^j x \rVert^p$ and states that $A = (a_{ij})$ is an
  $(n-1, m-1)$-polynomial matrix because row $i$ is $(a_{ij})_j = (\lVert T^j(S^i x) \rVert^p)_j$,
  interpolated in $\mathcal{P}^{n-1}$, and each column is interpolated in $\mathcal{P}^{m-1}$.
- **Note**: Under the Section 3 definition (`main.tex` lines 412–421), an $(N, M)$-polynomial
  matrix has rows of degree $\le N$ and columns of degree $\le M$. Since $T$ is an
  $(m,p)$-isometry and $S$ is an $(n,p)$-isometry, row $i$ ($j \mapsto \lVert T^j(S^i x) \rVert^p$)
  has degree $\le m - 1$ while column $j$ ($i \mapsto \lVert S^i(T^j x) \rVert^p$) has degree
  $\le n - 1$; thus $A$ is an $(m-1, n-1)$-polynomial matrix rather than $(n-1, m-1)$.
- **Counterexample and formalization**: Taking $T_0 = I + N$ (`IsMPIsometry 3 2`) and $S = I$
  (`IsMPIsometry 1 2`) on `EuclideanSpace ℝ (Fin 2)` at $e_1 = (0, 1)$ gives
  $a_{ij} = j^2 + 1$, which satisfies `IsNatPolynomialMatrix (3 - 1) (1 - 1)` but fails
  `IsNatPolynomialMatrix (1 - 1) (3 - 1)`
  (`exists_commute_isMPIsometry_not_swapped_polynomialMatrix` in `Errata.lean`). Because
  $(m - 1) + (n - 1) = m + n - 2$ is symmetric, Corollary 10 still yields
  the exact theorem conclusion `IsMPIsometry (m + n - 1) p (T * S)` (`IsMPIsometry.mul_of_commute`
  in `MPProducts.lean`).

---

### 3. Shortest Nonconstant Cycle and Hamiltonian Walk Notation in Figure 1

- **Compiled location**: Section 5.1 (`main.tex` lines 688–690 and 729–730, referencing Figure 1
  `\label{fig:d1}`).
- **Source text**:
  1. Lines 688–690 state that apart from the self-loop $P_9 \to P_9$, the shortest cyclic paths in
     Figure 1 are the $4$-cycles $P_1 \to P_2 \to P_6 \to P_4 \to P_1$ and
     $P_7 \to P_5 \to P_3 \to P_8 \to P_7$.
  2. Lines 729–730 state that Figure 1 has a Hamiltonian cycle $P_{(1234567981)}$ giving the
     periodic $(3,\infty)$ sequence $(110011011110)$.
- **Note**:
  1. Figure 1 also contains the directed $3$-cycle $P_2 \to P_7 \to P_5 \to P_2$
     ($0110 \to 1101 \to 1011 \to 0110$), which is drawn in the TikZ figure (`main.tex` lines
     674–675 and 679) and generates the nonconstant period-$3$ $(3,\infty)$-sequence $(011)$.
  2. In the literal vertex order $P_1 \to P_2 \to P_3 \to \cdots$, there is no arc $P_2 \to P_3$
     ($0110 \not\to 0111$), and the $12$-bit periodic sequence $(110011011110)$ has period $12$
     and traverses $P_2, P_7, P_5$ twice each rather than forming a simple $9$-vertex cycle.
- **Counterexample and formalization**: In `Errata.lean`, `deBruijnAdj_threeCycle_vP2_vP7_vP5` and
  `isMInftySeq_periodThreeBinarySeq` verify the directed $3$-cycle $P_2 \to P_7 \to P_5 \to P_2$
  and its period-$3$ $(3,\infty)$-sequence, while `not_isDeBruijnWalk_writtenWalk1234567981` and
  `cyclicWindowsTwelveBit_repeats` show that $P_{(1234567981)}$ is not a directed walk and that
  $(110011011110)$ repeats vertices. In `TransitionGraphs.lean`, `threeCycle_fig1Digraph` proves
  the $3$-cycle on `fig1Digraph`, and `exists_hamiltonianCycle_fig1Digraph` together with
  `isMInftySeq_three_fig1Period9Seq` establishes the genuine directed $9$-vertex Hamiltonian cycle
  $P_1 \to P_3 \to P_9 \to P_8 \to P_7 \to P_5 \to P_2 \to P_6 \to P_4 \to P_1$ generating the
  period-$9$ binary $(3,\infty)$-sequence $(110011110)$.

---

### 4. Order Parameter for the Tribonacci $2n$-Bit Word Count $G_n^2$

- **Compiled location**: Section 5.2 (`main.tex` lines 844–851).
- **Source text**: Defines $G_n$ as the number of $n$-bit binary sequences with no $3$ consecutive
  zeros ($G_{n+1} = G_n + G_{n-1} + G_{n-2}$ with $G_0 = G_{-1} = 1, G_{-2} = 0$, so $G_1 = 2$,
  $G_2 = 4$, $G_3 = 7, \dots$), and writes on line 851: *"The number of $2n$-bit
  $(3,\infty)$-sequences is $G_n^2$."*
- **Note**: Interleaving two binary words without $m$ consecutive zeros characterizes
  non-zero finite $(2m - 1, \infty)$-words (of length $\ge 2m$). For $m = 3$, the order parameter
  is $2 \cdot 3 - 1 = 5$, not $3$: the number of non-zero $2n$-bit $(3,\infty)$-words is $F_n^2$
  (`main.tex` line 835), whereas $G_n^2$ counts non-zero $2n$-bit $(5,\infty)$-words for $n \ge 3$
  (for instance at $n = 3$, $F_3^2 = 25$ vs. $G_3^2 = 49$).
- **Counterexample and formalization**: `card_finiteThreeInfty_even_ne_tribonacciG_sq` and
  `card_all_finiteThreeInfty_even_ne_tribonacciG_sq` in `Errata.lean` prove that for every
  $n \ge 2$, neither the count of non-zero $2n$-bit $(3,\infty)$-words nor the count including
  $0^{2n}$ equals $G_n^2$. The amended identity for $2n$-bit $(5,\infty)$-words ($n \ge 3$) is
  proved as `card_finiteFiveInfty_even` in `BinaryWords.lean`.

---

### 5. Strengthened Power Order $\lceil m / k \rceil$ After Proposition 19

- **Compiled location**: Section 5.2 (`main.tex` lines 861–869, immediately following the
  norm-stabilization Proposition).
- **Source text**: Under $\lVert T^m x \rVert = \lVert T^{m-1} x \rVert$ and
  $\lVert T^m x \rVert \ge \lVert T^\ell x \rVert$ for all $\ell \in \{0, \dots, m - 2\}$ and
  $x \in X$ ($m \ge 2$), Proposition 19 proves that $T^k$ is an $(m,\infty)$-isometry for every
  $k \in \mathbb{N}$; lines 868–869 then remark that the conclusion strengthens to $T^k$ being a
  $(\lceil m / k \rceil, \infty)$-isometry.
- **Note**: In the prototype sequence $(0, \dots, 0, 1, 1, \dots)$ with $m - 1$ leading
  zeros, the $k$-regular subsequence $(a_{kn})_{n \ge 0}$ has $\lfloor (m - 2) / k \rfloor + 1$
  leading zeros (indices $0 \le n \le \lfloor (m - 2) / k \rfloor$ satisfy $kn \le m - 2 < m - 1$).
  For the initial window $[0, \mu]$ to contain `1` at both an even and an odd index, one needs
  $\mu \ge \lfloor (m - 2) / k \rfloor + 2$. Now
  $\lceil m / k \rceil = \lfloor (m - 1) / k \rfloor + 1$, which equals
  $\lfloor (m - 2) / k \rfloor + 2$ if and only if $k \mid (m - 1)$; whenever $k \nmid (m - 1)$,
  $\lceil m / k \rceil = \lfloor (m - 2) / k \rfloor + 1$ is strictly too small by $1$ (e.g.
  $m = 3, k = 3$ gives $\lceil 3/3 \rceil = 1$ while $(a_{3n}) = (0, 1, 1, \dots)$ is $(2,\infty)$
  and not $(1,\infty)$; $m = 4, k = 2$ gives $\lceil 4/2 \rceil = 2$ while
  $(a_{2n}) = (0, 0, 1, 1, \dots)$ is $(3,\infty)$ and not $(2,\infty)$).
- **Counterexample and formalization**: In `Errata.lean`, `stabilizingShiftCLM m` defines a bounded weighted
  unilateral right shift on $\ell^\infty(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) ⊤`) satisfying all
  hypotheses of Proposition 19 (`stabilizingShiftCLM_norm_stabilizes`), and
  `not_isMInftyIsometry_stabilizingShiftCLM_pow_le` together with
  `not_isMInftyIsometry_ceil_of_not_dvd` proves that for every $m \ge 2$ and $k \ge 1$ with
  $k \nmid (m - 1)$, $(T_m)^k$ is **not** a $(\lceil m / k \rceil, \infty)$-isometry. In
  `InftySequences.lean`, `IsMInftyIsometry.pow_of_norm_stabilizes_order` proves the sharp universal
  bound $\lfloor (m - 2) / k \rfloor + 2$ for all $m \ge 2, k \ge 1$,
  `stabilizedPowOrder_eq_ceil_iff` proves equivalence with $\lceil m / k \rceil$ iff
  $k \mid (m - 1)$, and `IsMInftyIsometry.pow_of_norm_stabilizes_ceil` proves the $\lceil m / k \rceil$
  bound under $k \mid (m - 1)$.

## Source & Attribution

- **Title**: *Revisiting products and powers of $(m,p)$ and $(m,\infty)$-isometries*
- **Author(s)**: Michael Mackey
- **Copyright**: Copyright © 2025 Michael Mackey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09654 (`arXiv:2503.09654v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, corollary, definition, example, remark, and directed transition
graph figure (`Figures 1–3`) in the compiled source of `arXiv:2503.09654v2` is formalized inside
`namespace Papers.arxiv_2503_09654` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). No external megatheorems or conditional conjecture hypotheses
are used. Minor statement discrepancies in the compiled preprint are documented alongside concrete
counterexamples and sharp amended statements in `## Formalization Notes` and `Errata.lean`.

## Module Overview

- `Papers/arxiv_2503_09654.lean`: top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2503_09654/Defs.lean`: core predicates and equivalences for $m$-sequences
  (`IsMPSequence`), $(m,p)$-isometries (`IsMPIsometry`), degree-bounded bivariate polynomials
  (`BivariatePolyBounded`), $1$-indexed and $0$-indexed $(n,m)$-polynomial matrices
  (`IsPolynomialMatrix`, `IsNatPolynomialMatrix`), $(m,\infty)$-sequences on $\mathbb{N}$ and
  $\mathbb{Z}$ (`IsMInftySeq`, `IsZInftySeq`), $(m,\infty)$-isometries (`IsMInftyIsometry`), and
  finite binary $(m,\infty)$-words (`IsFiniteMInftyWord`).
- `Papers/arxiv_2503_09654/PolynomialMatrices.lean`: Section 3 bivariate Lagrange interpolation of
  $(n,m)$-polynomial matrices (`exists_bivariatePolyBounded_of_isPolynomialMatrix`), Mackey's
  $(2,1)$-polynomial matrix example (`rExample`, `rExample_submatrix`), and degree-$(m+n)$
  diagonal polynomial interpolation (`IsPolynomialMatrix.exists_diag_polynomial`).
- `Papers/arxiv_2503_09654/MPPowers.lean`: Sections 1–2 polynomial characterization of
  $(m,p)$-isometries (`isMPIsometry_iff_exists_polynomial`), power closure (`IsMPIsometry.pow`),
  even-order reduction for invertible $(m,p)$-isometries (`IsMPIsometry.pred_of_even_inv`),
  common-order minimization (`IsMPIsometry.min_of_pow`), the root counterexample
  $T(x,y) = (2y, x/2)$ on $\mathbb{C}^2$ (`alternatingScaleCLM`), and GCD root extraction without
  invertibility (`IsMPIsometry.gcd_of_pow`).
- `Papers/arxiv_2503_09654/MPProducts.lean`: Section 4 product theorem for commuting $(m,p)$- and
  $(n,p)$-isometries (`IsMPIsometry.mul_of_commute`), the invertible Bézout proof of GCD root
  extraction (`IsMPIsometry.gcd_of_pow_of_isUnit`), the Remark 6 sequence/map generalization to
  arbitrary self-maps on normed types (`IsMPMap`), and non-degenerate commuting Jordan-shear
  witnesses (`jordanShearT₀`, `jordanShearS₀`).
- `Papers/arxiv_2503_09654/InftySequences.lean`: Section 5 properties of $(m,\infty)$-sequences,
  $(2,\infty)$ range-isometry and power-closure results
  (`isometry_on_range_of_isMInftyIsometry_two`, `IsMInftyIsometry.pow_two`), left extension to
  $\mathbb{Z}$-indexed $(2m,\infty)$-sequences (`isZInftySeq_four_nat_restrict_iff`) and
  even-order invertible $(m,\infty)$-isometry reduction (`IsMInftyIsometry.pred_of_even_inv`),
  tail-stabilizing $(m,\infty)$-isometries (`IsMInftyIsometry.pow_of_norm_stabilizes`,
  `IsMInftyIsometry.pow_of_norm_stabilizes_order`, `stabilizedPowOrder_eq_ceil_iff`), and the
  weighted cyclic shift counterexample on $\mathbb{R}^4$ (`cyclicWeightedCLM`).
- `Papers/arxiv_2503_09654/BinaryWords.lean`: Sections 5.1–5.2 binary maximum-indicator reduction
  (`maxIndicator`, `isMInftySeq_iff_maxIndicator`), interleaving characterization of binary
  $(2m-1,\infty)$-sequences and finite words (`isMInftySeq_odd_binary_iff`,
  `isFiniteMInftyWord_odd_iff_noConsecZeros`), and exact Fibonacci and Tribonacci word counts
  (`card_noConsecZeros_two`, `card_noConsecZeros_three`, `card_finiteThreeInfty_four_add`,
  `card_finiteFiveInfty_even`).
- `Papers/arxiv_2503_09654/TransitionGraphs.lean`: general $(m,\infty)$-maps (`IsMInftyMap`),
  sliding-window induced de Bruijn transition subdigraphs (`mInftyDigraph`,
  `mInftyDigraphWalkEquiv`), the $9$-vertex $(3,\infty)$ digraph of Figure 1 (`fig1Digraph`,
  `exists_hamiltonianCycle_fig1Digraph`), the $21$-vertex and boundary-pruned $15$-vertex
  $(4,\infty)$ digraphs of Figures 2–3 (`fig2Digraph`, `fig3Digraph`,
  `not_exists_hamiltonianCycle_fig3Digraph`), and periodic weighted shift realizations
  (`periodicWeightedCLM`).
- `Papers/arxiv_2503_09654/Errata.lean`: formal counterexample witnesses and sharpness proofs for
  the statement discrepancies recorded in `## Formalization Notes`.
