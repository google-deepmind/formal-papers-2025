# Bivariate Multiple Orthogonal Polynomials of Mixed Type on the Step-Line (`arXiv:2507.17694v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems,
corollaries, and concrete examples in *Bivariate multiple orthogonal polynomials of mixed type on
the step-line* (`bivariate_multiple_mixed_19_11.tex`,
`arXiv:2507.17694v2`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external axiomatized theorems and zero conjecture assumptions.

## Source & Attribution

- **Title**: *Bivariate multiple orthogonal polynomials of mixed type on the step-line*
- **Author(s)**: Manuel Mañas, Miguel Rojas, JianWen Wu
- **Copyright**: Copyright © 2025 Manuel Mañas, Miguel Rojas, JianWen Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.17694 (`arXiv:2507.17694v2`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source formalized**: All mathematical definitions, propositions, lemmas, theorems,
  corollaries, and analytical/algebraic case studies across Sections 2–6 of `arXiv:2507.17694v2`
  (`bivariate_multiple_mixed_19_11.tex`, lines 1–2105 up to `\end{document}`) are formalized
  inside `namespace Papers.arxiv_2507_17694` and exported via `Papers/arxiv_2507_17694.lean`.
- **Discrepancies**: Compiled statement discrepancies identified during formalization (sign/index
  typos, a cross-section $H^{-1}$ normalization switch, domain/hypothesis bounds, and printed
  example formulas) are documented with compiling counterexamples and repaired statements in
  `## Formalization Notes` below.
- **Non-theorem material**: References to external Maple/Python scripts, floating-point underflow
  observations around $10^{-324}$ in Section 6, and open future directions in the concluding
  outlook section are non-theorem prose and lie outside the formal theorem scope.

## Shared Matrix Factorization Foundations

- `PaperLib.LinearAlgebra.Matrix.FiniteGaussBorel`: Finite-dimensional nonsymmetric Gauss–Borel
  ($L D U$) factorization `Matrix.IsGaussBorel`, strict triangular nilpotency and Neumann inverses,
  uniqueness, truncation inheritance, explicit inverse formulas, bordered block factorization, and
  exact leading-principal-minor existence criteria.
- `PaperLib.LinearAlgebra.Matrix.InfiniteGaussBorel`: Support-finite rectangular matrix
  multiplication `Matrix.supportMul`, row/column-support finiteness, three associativity regimes,
  semi-infinite unitriangular inversion, projective-limit existence and uniqueness of
  `Matrix.IsSemiInfGaussBorel`, and the Aitken–Berg–Collar padded truncated inverse identity.
- Supporting `PaperLib` modules also imported in Section 6:
  `PaperLib.LinearAlgebra.Matrix.DiagDominant` (`IsStrictlyRowDiagDominant.det_ne_zero`) and
  `PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment`
  (`Real.jacobiTheta₃_one_eq_Gamma_one_fourth`).

## Paper Module Map (`Papers/arxiv_2507_17694/`)

1. **`GrlexMonomials.lean`** (Sec. 2 Part 1 & Prop. 4.8): Fixed and growing block decompositions,
   triangular numbers, graded-lexicographic index sequence $s$, $\mathcal{F}$ and
   $\mathcal{F}_k^\pm$ characterizations (including Proposition 4.8 on $x \ge -1/8$ and the
   $x = -1/16$ counterexample), and bivariate monomial matrices $X_{[r]}(\boldsymbol{x})$.
2. **`StepLineShifts.lean`** (Sec. 2 Part 2 & Def. 4.4): Step-line sequence $s_r$, erased row
   sets $J_{r;k}$, bijections $n_r^-$ and $n_{r;k}^+$ (with Proposition 2.11 inverse sign repair),
   Galois connection between $N_{r;k}^-$ and $n_{r;k}^+$, and shift matrices $\Lambda_{[r];k}$.
3. **`MomentMatrices.lean`** (Sec. 3 Part 1): Bivariate evaluation `evalBiv`, Jordan-decomposition
   signed-measure integration `signedIntegral`, `supportMul` bilinearity of `polyMatrixIntegral`,
   and mixed-type moment matrices $\mathscr{M}$ with Gauss–Borel factorization criteria.
4. **`BivariateDegrees.lean`** (Sec. 3 Part 2): Total degree, graded-lexicographic position
   `bivGrlexPos` and pair degree `bivGrlexDeg`, product additivity vs. scalar non-additivity,
   and finite grlex basis expansions.
5. **`OrthogonalPolynomials.lean`** (Sec. 3 Part 3): Mixed-type polynomial families under both
   Section 3 (`polyB`, `polyA`) and Sections 4–6 (`polyBMonic`, `polyANorm`) normalizations,
   `Matrix.diagonal` bridges, coefficient formulas, and fixed-block degree structure.
6. **`MixedOrthogonality.lean`** (Sec. 3 Part 4): Growing polynomial blocks $B_{[n]}$, $A_{[n]}$,
   $B_{[n]}^{\mathrm{II}}$, $A_{[n]}^{\mathrm{I}}$, mixed orthogonality against monomials, and
   matrix/entrywise biorthogonality.
7. **`RecurrenceMatrices.lean`** (Sec. 4 Part 1): Hankel-type shift symmetry, recurrence matrices
   $T_k$, dual representation, row/column support bands and boundary ratios, general recurrence
   relations for $(B^{\mathrm{II}}, A^{\mathrm{I}})$ (plus conjugated $H^{-1} T_k H$ relations
   for $(B, A)$), a non-vacuous moment-matrix normalization discrepancy witness, and the concrete
   $q = 1, p = 2$ example ($T_1$ rows 4–6 cancellation and $T_2$ discrepancy witnesses).
8. **`BlockRecurrences.lean`** (Sec. 4 Part 2): Growing blocks $a_{[i,j];k}$ and $b_{[i,j];k}$,
   band vanishing and $p/q = 3/2$ threshold sharpness, corner triangular structures, three-/four-term
   recurrences for $A_{[n]}^{\mathrm{I}}$, $(\alpha + 2)$-term recurrences for
   $B_{[n]}^{\mathrm{II}}$, and block-shape/label discrepancy witnesses.
9. **`ChristoffelDarboux.lean`** (Sec. 5): Christoffel–Darboux kernels $K^{[n]}(\boldsymbol{x},
   \boldsymbol{y})$ and normalization invariance, coordinate-projection form, reproduction and
   left/right projection theorems, active corner blocks and Christoffel–Darboux identities,
   concrete Example 5.6 and Example 5.8 $(p, q, k, n) = (2, 1, 0, 3)$ verifications and Section 5
   discrepancy witnesses, truncated LU inheritance, and the Aitken–Berg–Collar theorem.
10. **`JacobiPineiroIntegrals.lean`** (Sec. 6 Part 1): Open simplex triangle $\Delta$, weight
    densities, sharp pairwise integrability conditions (`-1 < γq b + γp a` and
    `-1 < βq b + βp a`), Euler Gamma moment evaluations, and the non-integrable parameter
    counterexample.
11. **`JacobiPineiroMeasures.lean`** (Sec. 6 Part 2): Weighted Borel measures and signed-measure
    matrices on $\Delta$ and its compact closure, closed-form moment blocks $m^{i,j}$, and
    admissibility of the $q = 2, p = 3$ mixed-type example.
12. **`JacobiPineiroExamples.lean`** (Sec. 6 Part 3): Concrete $10 \times 10$ Gauss–Borel
    factorization, explicit $B^{[10]}$ and $A^{[10]}$ polynomials, and biorthogonality for
    Example 1 ($q = 1, p = 2$), Example 1 parameter-swap verification, $q = 2, p = 2$ $(0, 0)$
    block factorization, and the Section 6 parameter non-integer-difference discrepancy witness.
13. **`JacobiPineiroMatrixCase.lean`** (Sec. 6 Part 4): Full $6 \times 6$ Gauss–Borel
    factorization, matrix polynomials $B_{(1,0)}, B_{(1,1)}, A_{(1,0)}, A_{(1,1)}$, $6 \times 6$
    biorthogonality, and Example 2 sign-correction verification ($q = 2, p = 2$).
14. **`JacobiPineiroBridge.lean`** (Sec. 6 Part 5): Bridges linking
    `jacobiPineiroSignedMeasureMatrix` on `closure bivariateTriangle` to the general semi-infinite
    `momentMatrix` theory, Example 1 and 2 semi-infinite truncation bridges, and a concrete
    nonsymmetric coercive $2 \times 2$ signed measure matrix on `closure bivariateTriangle` with
    unique Gauss–Borel factorization for every $n \in \mathbb{N}_0$.
15. **`JacobiPineiroMixedCase.lean`** (Sec. 6 Part 6): Unique `16 × 16` ($npq = 16$) Gauss–Borel
    factorization for Example 2 ($q = 2, p = 2, n = 4$), and full formalization of Example 3
    ($q = 2, p = 3, n = 2$, $npq = 12$): signed-measure matrix, moment matrix, closed-form
    Gamma/rational moment-block formula, and unique `12 × 12` Gauss–Borel factorization.

## Formalization Notes

The following discrepancies were identified when translating the compiled LaTeX source
(`bivariate_multiple_mixed_19_11.tex`, `arXiv:2507.17694v2`) into
Lean 4. Each item below cites the exact compiled location, summarizes the mathematical
discrepancy, and names the compiling counterexample and repaired theorem in
`Papers/arxiv_2507_17694/`.

### 1. Inverse Index Sign in Proposition 2.11

- **Source location**: Section 2, Proposition 2.11 (`\label{Prop: Biyection with N_0}`, line 401).
- **Discrepancy**: For $r \ge 1$ and $(i, j) \in s_r$ ($i \ge 1$, $0 \le j < ir$), the forward
  map is $n_r^-(i, j) = r \frac{i(i - 1)}{2} + j$, so the second inverse component is
  $j = n_r^- - r \frac{i(i - 1)}{2}$. Line 401 prints $j = n_r^- - r \frac{i(i + 1)}{2}$, which
  equals $j - ir < 0$ for all $r \ge 1$ and $(i, j) \in s_r$.
- **Lean verification and repair (`StepLineShifts.lean`)**:
  - `nMinus_inverse_paper_sign_erratum` proves that
    $(n_r^-(i, j) : \mathbb{Z}) - r \cdot \frac{i(i + 1)}{2} < 0$ for all $r \ge 1$ and
    $(i, j) \in s_r$, and `nMinus_inverse_paper_sign_erratum_example` evaluates it to $-1$ at
    $r = 1, (i, j) = (1, 0)$.
  - `stepSeqEquiv` and `stepSeqEquiv_symm_snd_int` formalize the repaired inverse formula
    $j = n_r^- - r \frac{i(i - 1)}{2}$.

### 2. Normalization Switch Across Sections 3, 4, 5, and 6

- **Source location**: Section 3, Definition 3.4 (`\label{Def: OrthogonalPoly}`, lines 672–680)
  versus Section 4, Theorem 4.7 (`\label{Recurrence Relation-GeneralCase}`, lines 1036–1050),
  Section 5 (lines 1479–1594), and Section 6 (lines 1771–1789).
- **Discrepancy**: Definition 3.4 defines left-normalized $B(\boldsymbol{x}) = H^{-1} S X_{[q]}$
  (`polyB`) and monic $A(\boldsymbol{x}) = X_{[p]}^\top \bar{S}^\top$ (`polyA`). However, the
  proof of Theorem 4.7 (line 1049: $A(\boldsymbol{x}) H \bar{S}^{-\top} = X_{[p]}^\top$),
  Theorem 5.7, and the explicit polynomial formulas in Section 6 (lines 1771 and 1788) instead
  place $H^{-1}$ on the type-I family via monic $B^{\mathrm{II}}(\boldsymbol{x}) = S X_{[q]}$
  (`polyBMonic`) and normalized $A^{\mathrm{I}}(\boldsymbol{x}) = X_{[p]}^\top \bar{S}^\top H^{-1}$
  (`polyANorm`). Under the Section 3 normalization with $T_k = S \Lambda_{[q];k} S^{-1}$, the
  identities $T_1 B(\boldsymbol{x}) = x_1 B(\boldsymbol{x})$ and
  $A(\boldsymbol{x}) T_1 = x_1 A(\boldsymbol{x})$ fail whenever $H_0 \neq H_q$ or $H_0 \neq H_p$,
  respectively; instead $B$ and $A$ satisfy the recurrence for the conjugated matrix
  $H^{-1} T_k H$. The Christoffel–Darboux kernel $K^{[n]}(\boldsymbol{x}, \boldsymbol{y})$ is
  identical under both normalizations.
- **Lean verification and repair (`OrthogonalPolynomials.lean`, `RecurrenceMatrices.lean`,
  `ChristoffelDarboux.lean`)**:
  - `recurrenceMatrix_supportMul_polyB_ne_smul` and `polyA_supportMul_recurrenceMatrix_ne_smul` establish
    failure of the unconjugated recurrences under `polyB` / `polyA` whenever $h_0 \neq h_q$ or
    $h_0 \neq h_p$, and `exists_momentMatrix_isSemiInfGaussBorel_recurrence_discrepancy` exhibits
    a compact Lebesgue-measure moment matrix on $[0, 1]^2$ with $h_0 = 1 \neq 1/12 = h_1$.
  - `recurrenceMatrix_supportMul_polyBMonic` and `polyANorm_supportMul_recurrenceMatrix` prove Theorem 4.7
    for `(polyBMonic, polyANorm)`, while
    `diag_inv_supportMul_recurrenceMatrix_supportMul_diag_supportMul_polyB` and
    `polyA_supportMul_diag_inv_supportMul_recurrenceMatrix_supportMul_diag` prove the conjugated Section 3
    recurrences for `(polyB, polyA)`.
  - `cdKernel_eq_cdKernelNorm` proves exact equality of the Christoffel–Darboux kernels under
    both normalizations.

### 3. Domain Restriction for Nonnegativity of $\mathcal{F}(x)$ in Proposition 4.8

- **Source location**: Section 4, Proposition 4.8 (`\label{Prop: Properties F}`, lines 1056–1058).
- **Discrepancy**: Lines 1056–1058 state that for all $x \in \mathbb{R}$, $\mathcal{F}(x) =
  \lfloor -\frac{1}{2} + \frac{1}{2}\sqrt{1 + 8x} \rfloor$ takes values in $\mathbb{N}_0$. On
  the real square-root domain $1 + 8x \ge 0$ ($x \ge -1/8$), $\mathcal{F}(x) \ge 0$ holds if and
  only if $x \ge 0$; for $-1/8 \le x < 0$ one has $\mathcal{F}(x) = -1 < 0$.
- **Lean verification and repair (`GrlexMonomials.lean`)**:
  - `specialF_neg_erratum_example` shows $1 + 8(-1/16) = 1/2 > 0$ and $\mathcal{F}(-1/16) = -1 < 0$.
  - `specialF_nonneg` and `specialF_nonneg_iff` formalize nonnegativity on $x \ge 0$ and the exact
    characterization on $x \ge -1/8$.

### 4. Section 4 $T_2$ Display, Matrix Multiplication Order, and Block Index Labels

- **Source location**: Section 4, unnumbered $q = 1, p = 2$ example (lines 941–959),
  Proposition 4.9 (`\label{Prop: RR for A - Matrix}`, lines 1077, 1100, 1104), and
  Proposition 4.10 (lines 1207 and 1220).
- **Discrepancy**:
  1. In the unnumbered $q = 1, p = 2$ example, the displayed matrix $T_2$ (lines 941–959)
     contains two coordinate-shift errors (in 0-based indexing):
     - Line 942 (row $0$) prints $(0, 1) = 1$ and $(0, 2) = 0$. Since $n_{1;2}^+(0) = 2$, the
       exact values are $T_{2; 0, 2} = 1$, $T_{2; 0, m} = 0$ for $m > 2$, and
       $T_{2; 0, 1} = (S^{-1})_{2, 1}$ (which is $0 \neq 1$ at $S = I$).
     - Lines 945–959 shift the $\boxed{\cdot}$ markers and trailing zeros up by one row,
       placing $\boxed{\cdot}$ at $(3, 0), (4, 1), (7, 2), (8, 3)$ and $0$ at $(4, 0), (5, 1),
       (8, 2), (9, 3)$. Since $n_{2;2}^+(0, 1, 2, 3) = (4, 5, 8, 9)$, the strictly nonzero
       $\boxed{\cdot}$ entries $H_n / H_m$ occur at $(4, 0), (5, 1), (8, 2), (9, 3)$, while
       $3, 7 \in J_{2;2}$ and the shifted coordinates $(3, 0), (4, 1), (7, 2), (8, 3)$ all vanish
       at $S = I$.
  2. In Proposition 4.9, $A_{[i]}(\boldsymbol{x})$ has shape $p \times (i + 1)p$ and
     $a_{[i, n]; k}$ has shape $(i + 1)p \times (n + 1)p$. Lines 1077, 1100, and 1104 print
     left-multiplied terms $a_{[i, n]; k} A_{[i]}(\boldsymbol{x})$, which are non-conformable for
     $a_{[n+1, n]; k} A_{[n+1]}(\boldsymbol{x})$ whenever $n \ge 1$ and produce a $2p \times 2p$
     matrix rather than a $p \times p$ matrix at $n = 0$; the recurrence $A(\boldsymbol{x}) T_k =
     x_k A(\boldsymbol{x})$ yields right multiplication $A_{[i]}(\boldsymbol{x}) a_{[i, n]; k}$
     of shape $p \times (n + 1)p$.
  3. In Proposition 4.10, the displayed $(n + 1)q \times (n + 2)q$ corner blocks in lines 1207 and
     1220 are labeled $b_{[n+1, n]; 1}$ and $b_{[n+1, n]; 2}$ rather than $b_{[n, n+1]; 1}$ and
     $b_{[n, n+1]; 2}$ (since $b_{[n+1, n]; k}$ has shape $(n + 2)q \times (n + 1)q$).
- **Lean verification and repair (`RecurrenceMatrices.lean`, `BlockRecurrences.lean`)**:
  - `recurrenceMatrix_ex_q1_p2_k1_ones`, `recurrenceMatrix_ex_q1_p2_k1_dual_bottom`,
    `recurrenceMatrix_ex_q1_p2_k1_erratum_row0`, and
    `recurrenceMatrix_ex_q1_p2_k1_erratum_boxed_shift` verify the exact support and boundary
    entries of $T_2$ and refute the shifted entries in lines 942–959.
  - `prop_4_9_left_mul_shape_discrepancy` and `prop_4_10_corner_label_shape_discrepancy` verify the
    dimension mismatches for $n \ge 1$ / $n = 0$ and $q \ge 1$.
  - `X_zero_smul_polyANormGrowing`, `X_one_smul_polyANormGrowing_three_term`,
    `X_one_smul_polyANormGrowing_four_term`, and `X_smul_polyBMonicGrowing` (along with the
    conjugated Section 3 analogues) establish the conformable growing-block recurrences.

### 5. Active Block Offsets, Dimensions, Corner Entry, and Example 5.6 Typos in Section 5

- **Source location**: Section 5, Example 5.6 (lines 1449–1453 and 1468), general active-block
  prose (line 1485), slices $\mathscr{A}^{[n;k]}$ and $\mathscr{B}^{[n;k]}$ (lines 1509–1513 and
  1528–1532), and Theorem 5.7 (`\label{KcomoT}`, line 1538).
- **Discrepancy**:
  1. In Theorem 5.7, $\mathscr{T}_k^{[>n, n]}$ has columns indexed by $[N_{p;k}^-(n + 1), n]$ and
     $\mathscr{T}_k^{[n, >n]}$ has rows indexed by $[N_{q;k}^-(n + 1), n]$, so conformable
     multiplication requires $\mathscr{B}^{[n;k]}$ (`cdSliceBMonicLower`) to start at
     $N_{p;k}^-(n + 1)$ and $\mathscr{A}^{[n;k]}$ (`cdSliceANormLower`) to start at
     $N_{q;k}^-(n + 1)$. Lines 1510–1512 and 1529–1531 swap $p$ and $q$; this coincides at
     $p = 2, q = 1, n = 3$ ($N_{2;1}^-(4) = 2 = N_{1;1}^-(4)$) but becomes non-conformable at
     $n = 4$ ($N_{2;1}^-(5) = 2 \neq 3 = N_{1;1}^-(5)$).
  2. Line 1485 states that the $(0, 0)$ entry of $\mathscr{T}_k^{[n, >n]}$ is always $1$. In fact
     entry $(0, 0)$ is $T_{k; N_{q;k}^-(n + 1), n + 1}$, which equals $1$ when $n + 1 \notin
     J_{q;k}$ but can equal $0$ when $n + 1 \in J_{q;k}$ (e.g., at $q = 2, k = 1, n = 0$ where
     $1 \in J_{2;1}$).
  3. Line 1485 prints the active block sizes as $(n_{p;k}^+ - n + 1) \times (n - (N+1)_{p;k}^- + 1)$
     (off by $+1$ in the row count) and $((N+1)_{q;k}^- - n + 1) \times (n_{q;k}^+ - n)$ (reversed
     sign in the row count, yielding $0$ at $n = 3$ and $-1$ at $n = 5$ for $q = 1, k = 1$). The
     exact dimensions are $(n_{p;k}^+(n) - n) \times (n - N_{p;k}^-(n + 1) + 1)$ and
     $(n - N_{q;k}^-(n + 1) + 1) \times (n_{q;k}^+(n) - n)$.
  4. In Example 5.6 ($p = 2, q = 1, k = 1, n = 3$), lines 1449–1453 print only $3$ rows for
     $T_1^{[3, >3]}$ instead of all $4$ rows ($0$ through $3$), omitting one of the two zero rows
     ($0 \in J_{1;1}$ and $1 \notin J_{1;1}$, and both rows $0$ and $1$ vanish identically for
     columns $j \ge 4$). In addition, line 1468 displays $\mathscr{T}_1^{[>3, 3]}$ in the
     lower-left corner of $T_1^{[3, >3]}$ instead of $\mathscr{T}_1^{[3, >3]}$.
- **Lean verification and repair (`ChristoffelDarboux.lean`)**:
  - `cdErratum_offset_swap_at_four`, `cdErratum_upper_topLeft_ne_one_identity`,
    `cdErratum_upper_topLeft_ne_one_momentMatrix`, `cdErratum_dim_formula_discrepancy`, and
    `cdExample_upperBlock_fourRows_and_zeroRows` exhibit the offset mismatch, zero $(0, 0)$ corner
    witnesses (both algebraic and on a genuine $2 \times 2$ Gauss–Borel moment matrix), dimension
    formula discrepancies, and the four-row / two-zero-row structure of $T_1^{[3, >3]}$.
  - `cdKernel_christoffel_darboux`, `cdActiveBlockUpper_topLeft_of_notMem`, and `cdExample_dims`
    formalize the repaired theorem, conditional corner entry, and exact active-block dimensions.

### 6. Section 6 Parameter Bounds, Non-Integer Differences, Example 1 Swap, and Example 2 Sign Typo

- **Source location**: Section 6 (lines 1649, 1693, 1721, and 1863).
- **Discrepancy**:
  1. Line 1649 states individual parameter bounds $\alpha, \beta_a^p, \beta_b^q, \gamma_a^p,
     \gamma_b^q > -1$. Because the $(b, a)$ density carries powers $y^{\gamma_b^q + \gamma_a^p}
     (1 - x - y)^{\beta_b^q + \beta_a^p}$, individual bounds permit non-integrable combinations such
     as $\gamma_1^q = \gamma_1^p = -3/4$ (where $\gamma_1^q + \gamma_1^p = -3/2 \le -1$). The
     sharp integrability condition is $-1 < \alpha$, $-1 < \gamma_b^q + \gamma_a^p$, and
     $-1 < \beta_b^q + \beta_a^p$ for all $b, a$.
  2. Line 1721 states that *"the parameters were chosen so that $\gamma_i^r - \gamma_j^r \notin
     \mathbb{Z}$ and $\beta_i^r - \beta_j^r \notin \mathbb{Z}$ for $r \in \{p, q\}$"*. Even for
     $i \neq j$, this fails on Example 1 ($\gamma_1^p - \gamma_2^p = 1 - 0 = 1 \in \mathbb{Z}$, and
     under the prose swap $\beta_1^p - \beta_2^p = 1 - 0 = 1 \in \mathbb{Z}$) and Example 2
     ($\beta_1^q - \beta_2^q = 0 - 1 = -1 \in \mathbb{Z}$), as well as trivially for $i = j$.
  3. In Example 1 (line 1693, $q = 1, p = 2$), the prose parameter list swaps $\beta^p$ and
     $\gamma^p$ ($\beta_1^p = 1, \beta_2^p = 0, \gamma_1^p = 1/2, \gamma_2^p = 1$), whereas the
     displayed measure $\begin{bmatrix} y\sqrt{1 - x - y} & 1 - x - y \end{bmatrix} dx\,dy$ and all
     matrices and polynomials in lines 1729–1820 use $\gamma^p = (1, 0)$ and $\beta^p = (1/2, 1)$.
  4. In Example 2 (line 1863, $q = 2, p = 2$), entry $(1, 2)$ (0-based `(0, 1)`) of $A_{(1, 1)}$
     prints $+ \mathscr{C}_4 \frac{135135}{32} \pi (225 \pi^2 - 1217 \pi + 1625)$ for its constant
     term instead of $- \mathscr{C}_4 \frac{135135}{32} \pi (225 \pi^2 - 1217 \pi + 1625)$. With
     the printed $+$ sign, its integral against row $1$ (0-based `0`) of $B_{(0, 0)}$ equals
     $\mathscr{C}_4 \frac{45045 \pi}{128} (225 \pi^2 - 1217 \pi + 1625) > 0$ rather than $0$.
- **Lean verification and repair (`JacobiPineiroIntegrals.lean`, `JacobiPineiroExamples.lean`,
  `JacobiPineiroMatrixCase.lean`)**:
  - `jacobiPineiro_erratum_individual_gt_neg_one` verifies divergence and negative formal Gamma
    quotient $-4 < 0$ at $\gamma_1^q = \gamma_1^p = -3/4$, while
    `integrableOn_jacobiPineiroDensity_iff` and `integral_monomial_mul_jacobiPineiroDensity` give
    the sharp pairwise-sum criterion and Gamma formula.
  - `jacobiPineiro_param_nonint_diff_erratum` verifies the integer parameter differences along
    $i = j$ and at distinct indices $0 \neq 1$ in Example 1 and Example 2.
  - `jacobiPineiro_ex1_prose_param_swap_erratum` contrasts the swapped parameter block `[8/315,
    1/12]` against `[32/945, 1/24]`, while `jacobiPineiroEx1_biorthogonality_closure` verifies
    full $10 \times 10$ biorthogonality under $\gamma^p = (1, 0), \beta^p = (1/2, 1)$.
  - `jacobiPineiroEx2_A11_const_sign_erratum` proves that the printed $+$ constant yields a
    strictly positive pairing while the repaired `jacobiPineiroEx2PolyA11` satisfies exact
    $6 \times 6$ biorthogonality in `jacobiPineiroEx2_biorthogonality_closure`.
