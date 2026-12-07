# Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Dinesh Kumar Keshari, Shubhankar Mandal, and Avijit Pal**,
*Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*,
`arXiv:2511.01648v1` (`arXiv:2511.01648`, 2025).

## Formalization Notes

The notes below record statement discrepancies in the compiled preprint
Dinesh Kumar Keshari, Shubhankar Mandal, and Avijit Pal,
*Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*,
`arXiv:2511.01648v1` (`Rich_Structure-2.tex`, compiled through
`\end{document}` at line 2055), together with the formal counterexamples and amended statements in
`namespace Papers.arxiv_2511_01648` (all proved under standard Lean axioms).

---

### Note on Coordinate Ordering for $\Gamma_{E(3;2;1,2)}$

In Section 1 (`Rich_Structure-2.tex`, lines 225–233), the quotient map onto $\Gamma_{E(3;2;1,2)}$
is defined in the coordinate order
$$\left(x_1 = a_{11},\ x_2 = M_{12} + M_{13},\ x_3 = \det A,\ y_1 = a_{22} + a_{33},\
  y_2 = M_{23}\right),$$
where $M_{12} = \det\left(\begin{smallmatrix} a_{11} & a_{12} \\ a_{21} & a_{22}
\end{smallmatrix}\right)$, $M_{13} = \det\left(\begin{smallmatrix} a_{11} & a_{13} \\ a_{31} &
a_{33} \end{smallmatrix}\right)$, and $M_{23} = \det\left(\begin{smallmatrix} a_{22} & a_{23} \\
a_{32} & a_{33} \end{smallmatrix}\right)$ are the $2 \times 2$ principal minors of $A$. In
Section 5 (`Rich_Structure-2.tex`, lines 1425, 1430, 1440), the formulas for $\mathcal{F}^{(z)}$,
$\Psi_{(3)}(\tilde{x}, z) = \frac{x_1 - x_3 z + x_5 z^2}{1 - x_2 z + x_4 z^2}$, and $p_{ij}^{(z)}$
instead use the degree-ordered $5$-tuple
$$\left(a_{11},\ a_{22} + a_{33},\ M_{12} + M_{13},\ M_{23},\ \det A\right),$$
since $\det(I_3 - \mathrm{diag}(0, z, z) A) = 1 - (a_{22} + a_{33}) z + M_{23} z^2$ places
$M_{23}$ in the $z^2$-coefficient of the denominator and $M_{12} + M_{13}$ in the $z$-coefficient
of the numerator. Both conventions are formalized in `Domains.lean` (`closedGamma32` following
Section 5's `gamma32Map`, `closedGamma32Intro` following Section 1's `gamma32IntroMap`) and linked
by the continuous linear equivalence `gamma32PermCLE` (`closedGamma32Intro_eq_image`) induced by
`gamma32Perm = ![0, 2, 4, 1, 3]` (whose inverse maps Section 5 coordinates $(s_0, s_1, s_2, s_3,
s_4)$ to Section 1 coordinates $(s_0, s_2, s_4, s_1, s_3)$).

In Section 1 (`Rich_Structure-2.tex`, line 240), $\mathcal{S}_3(\mathbb{C}, \mathbb{C})$ is also
written as $\mathcal{O}(\mathbb{D}^3, \mathbb{D})$, whereas Sections 2–4 (`Rich_Structure-2.tex`,
lines 314, 1173) use the standard Schur bound $\|f(p)\| \le 1$ on $\mathbb{D}^d$; `PolydiscSchur`
in `SchurLFT.lean` follows the $\le 1$ convention of Sections 2–4.

---

### 1. Section 3, Propositions 3.1–3.4 (lines 716–775)

- **Source statements**:
  - Proposition 3.1 (lines 716–722) states that if $F \in \mathcal{S}_1(\mathbb{C}^3,
    \mathbb{C}^3)$ satisfies $(F_{21}(\lambda), F_{31}(\lambda))^T \neq \mathbf{0}$, then the tuple
    $(N_F^{(1)}, N_F^{(2)}, N_F^{(3)})$ has $N_F^{(1)}, N_F^{(2)}$ of rank $1$ and belongs to
    $\tilde{\mathcal{R}}_{11}$ (so $K_{(N_F^{(1)}, N_F^{(2)}, N_F^{(3)})}$ also has rank $1$).
  - Proposition 3.2 (lines 740–746) makes the analogous claim on $\mathbb{D}^2$
    for $\tilde{\mathcal{S}}_{11}$ when $z_1 = z_2 = z$.
  - Propositions 3.3 and 3.4 (lines 747–775) state that when
    $(F_{21}, F_{31})^T \equiv \mathbf{0}$, the resulting tuple lies in $\tilde{\mathcal{R}}_1$
    (respectively $\tilde{\mathcal{S}}_1$), so $K$ has rank $1$.
- **Note**: In the authors' definition (Section 3, lines 331–333), a rank-$1$ kernel must be
  nonzero ($K(p, q) = \overline{f(q)} f(p)$ with $f \not\equiv 0$).
  1. Even when $(F_{21}, F_{31})^T \not\equiv \mathbf{0}$, one of the two components (say $F_{31}$
     together with $F_{32}$) may vanish identically, making $\tilde{\gamma}_2 \equiv 0$ and hence
     $N_F^{(2)} \equiv 0$ on $\mathbb{D}^3$ and $N_F^{(2)}|_{\mathbb{D}^2} \equiv 0$ on
     $\mathbb{D}^2$ (rank $0$, not rank $1$).
  2. Independently, $SE(F)(\lambda, z_1, z_2) = -\mathcal{G}_{F(\lambda)}(z_1, z_2)$ can vanish
     identically (for instance when the first row of $F$ is zero), making the defect kernel
     $K_{(N_F^{(1)}, N_F^{(2)}, N_F^{(3)})}(p, q) = \overline{SE(F)(q)}\,SE(F)(p)$ identically zero
     (rank $0$), both when $(F_{21}, F_{31})^T \not\equiv \mathbf{0}$ and when $F \equiv 0$.
- **Formal counterexamples (`AnalyticKernels.lean`)**:
  - `counterexample_prop31_rank_zero_entry`: constant $F \in \mathcal{S}_1(\mathbb{C}^3,
    \mathbb{C}^3)$ with $F_{21} = 1/2$ and all other entries $0$ (`constHalf21Schur`) satisfies
    `constHalf21Schur 0 1 0 ≠ 0`, yet both `upperKernel2 constHalf21Schur` (on $\mathbb{D}^3$)
    and `diagRestrict32 (upperKernel2 constHalf21Schur)` (on $\mathbb{D}^2$) are rank-$0$ kernels
    and not rank-$1$, while `upperE3 constHalf21Schur ∉ R1Tilde` and
    `upperE2 constHalf21Schur ∉ S1Tilde`. (See also `counterexample_prop46_unguarded` in
    `UpperWRightS.lean` for $F_{11} = F_{21} = 1/2$, where $SE(F) \not\equiv 0$ and `upperE3 F ∈
    R1Tilde` yet `upperE3 F ∉ R11Tilde`.)
  - `counterexample_prop31_zero_seMap`: constant $F \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$
    with $F_{21} = F_{31} = 1/2$ and all other entries $0$ (`constHalf2131Schur`) satisfies
    `IsRankOneKernel 3 (upperKernel1 F)` and `IsRankOneKernel 3 (upperKernel2 F)`, yet
    `upperE3 F ∉ R1Tilde`, `upperE3 F ∉ R11Tilde`, and `upperE2 F ∉ S1Tilde` because $SE(F)
    \equiv 0$.
  - `counterexample_prop33_zero_matrix`: $F \equiv 0$ (`zeroMatricialSchur3`) has
    $(F_{21}, F_{31})^T \equiv \mathbf{0}$, yet `upperE3 0 ∉ R1Tilde` and `upperE2 0 ∉ S1Tilde`.
- **Amended theorems (`AnalyticKernels.lean`)**:
  - Proposition 3.1: `upperE3_isAnalyticKernel`, `upperKernel1_isRankOne_iff`,
    `upperKernel2_isRankOne_iff`, `upperE3_mem_R1Tilde_iff`, and `upperE3_mem_R11Tilde_iff` give the
    exact iff criteria ($SE(F) \not\equiv 0$, $\tilde{\gamma}_1 \not\equiv 0$, $\tilde{\gamma}_2
    \not\equiv 0$).
  - Proposition 3.2: `upperE2_isAnalyticKernel`, `diagRestrict32_upperKernel1_isRankOne_iff`,
    `diagRestrict32_upperKernel2_isRankOne_iff`, `upperE2_mem_S1Tilde_iff`,
    `upperE2_canonical_mem_S11Tilde_iff`, and `upperE2_mem_S11Tilde_of_ne_zero` give the exact
    analyticity, $\mathbb{D}^2$ rank-$1$, $\tilde{\mathcal{S}}_1$, and canonical
    $\tilde{\mathcal{S}}_{11}$ criteria.
  - Propositions 3.3 and 3.4: `upperE3_of_col_zero` and `upperE2_of_col_zero` establish rank $0$ of
    $N_F^{(1)}, N_F^{(2)}$, analyticity of $N_F^{(3)}$, the explicit formulas for $N_F^{(3)}$ and
    the defect kernels (`defectKernel` and `defectKernel2`), and membership in $\tilde{\mathcal{R}}_1$
    (respectively $\tilde{\mathcal{S}}_1$) under the sharp condition $F_{00} \not\equiv 0$.

---

### 2. Section 4, Proposition 4.6 (lines 1070–1084; cf. lines 794–797)

- **Source statement**: For $F \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$ with
  $(F_{21}(\lambda), F_{31}(\lambda))^T \neq \mathbf{0}$,
  $$\mathrm{Upper}\,W \circ \mathrm{Upper}\,E(F) =
    \left\{ \mathrm{diag}(\eta_1, \eta_2, \eta_3)\, F\, \mathrm{diag}(1, \bar\eta_2, \bar\eta_3)
      : \eta_1, \eta_2, \eta_3 \in \mathbb{T} \right\}.$$
- **Note**: First, $\mathrm{Upper}\,W$ is defined on $\tilde{\mathcal{R}}_{11}$, and as shown
  in Item 1 above, $(F_{21}, F_{31})^T \neq \mathbf{0}$ alone does not force
  $\mathrm{Upper}\,E(F) \in \tilde{\mathcal{R}}_{11}$. Moreover, in the proof (lines 1147–1156) the
  authors deduce $\Xi(\lambda) = F(\lambda)$ from
  $(\Xi(\lambda) - F(\lambda))(1, z_1 f_1(\lambda, z), z_2 f_2(\lambda, z))^T = 0$ by invoking the
  nowhere-density of the zero sets of $f_1$ and $f_2$; if $f_2 \equiv 0$ (for example $F_{31} =
  F_{32} = 0$), the third coordinate $z_2 f_2$ vanishes identically and the third column of $F$ is
  unconstrained by $(1, z_1 f_1, 0)^T$.
- **Formal counterexample (`UpperWRightS.lean`)**: `counterexample_prop46_unguarded` exhibits an
  explicit $F \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$ (`constHalf0010Schur`, with $F_{11} =
  F_{21} = 1/2$, so $SE(F)(0) \neq 0$ and `upperE3 F ∈ R1Tilde`) for which `upperE3 F ∉ R11Tilde`
  and a second distinct $\Xi \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$ (`constHalf000210Schur`)
  satisfies `upperE3 Ξ = upperE3 F` while lying outside the diagonal $\mathbb{T}^3$ gauge orbit of
  $F$.
- **Amended theorem (`UpperWRightS.lean`)**: `upperW_upperE3_iff` proves that under the domain
  condition `upperE3 F ∈ R11Tilde` (equivalently $\tilde{\gamma}_1, \tilde{\gamma}_2, SE(F)
  \not\equiv 0$), $\Xi \in \mathrm{Upper}\,W(\mathrm{Upper}\,E(F))$ holds if and only if $\Xi$ lies
  in the diagonal $\mathbb{T}^3$ gauge orbit `MatricialSchur.diagGauge3 η₁ η₂ η₃ F`.

---

### 3. Section 5, Theorem 5.1 (lines 1298–1309)

- **Source statement**: For $x = (x_1, \ldots, x_7) \in \mathcal{O}(\mathbb{D},
  \Gamma_{E(3;3;1,1,1)})$, Theorem 5.1 asserts that there exists a unique family
  $\mathcal{F}^{(z_2)} \in \mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$ ($z_2 \in \mathbb{D}$)
  realizing the tetrablock slice of $x$ at $z_2$, subject to the boundary condition
  $$\sup_{|z_2| < 1} |F_{12}^{(z_2)}(\lambda)| = \sup_{|z_2| < 1} |F_{21}^{(z_2)}(\lambda)|
    \quad \text{a.e. on } \mathbb{T},$$
  with $F_{21}^{(z_2)}$ either identically $0$ or outer and $F_{21}^{(z_2)}(0) \ge 0$, and states the
  two-point defect identity for $\Psi^{(3)}(x(\lambda), z_1, z_2)$ for all $\mu, \lambda, z_1, z_2,
  w_1, w_2 \in \mathbb{D}$.
- **Note**: Taking the supremum over $z_2 \in \mathbb{D}$ before comparing boundary moduli
  allows the off-diagonal factorization $F_{12}^{(z_2)} F_{21}^{(z_2)} =
  F_{11}^{(z_2)} F_{22}^{(z_2)} - \det \mathcal{F}^{(z_2)}$ to be rescaled differently at an
  interior parameter $z_2$ without changing $\sup_{|z_2| < 1} |F_{12}^{(z_2)}|$ or
  $\sup_{|z_2| < 1} |F_{21}^{(z_2)}|$. As the proof itself uses (lines 1336–1345, applying the
  canonical tetrablock realization separately at each fixed $z_2 \in \mathbb{D}$), the intended
  uniqueness condition is the per-$z_2$ boundary-modulus balance $|F_{12}^{(z_2)}| =
  |F_{21}^{(z_2)}|$ a.e. on $\mathbb{T}$ for each $z_2 \in \mathbb{D}$. (In addition, as noted in the
  proof at line 1375, on boundary points of $\Gamma_{E(3;3;1,1,1)}$ where $|F_{22}^{(z_2)}(\lambda)|
  = 1$ the denominator $1 - F_{22}^{(z_2)}(\lambda) z_1$ requires the explicit nonvanishing guard
  when specialized at boundary-extreme slices, whereas for $z_1, w_1 \in \mathbb{D}$ it never
  vanishes.)
- **Formal counterexample (`Gamma33NevanlinnaPick.lean`)**: `counterexample_thm51_sup_uniqueness`
  constructs a holomorphic map $x : \mathbb{D} \to G_{E(3;3;1,1,1)}$ and two distinct families
  $F_1, F_2 : \mathbb{D} \to \mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$ satisfying all conditions of
  Theorem 5.1 with the $\sup_{|z_2|<1}$ boundary equality, yet $F_1(0)(0) \neq F_2(0)(0)$ (at $z_2 =
  0$ and $\lambda = 0$).
- **Amended theorems (`Gamma33NevanlinnaPick.lean`)**: `gamma33_schur_realization` proves existence
  and uniqueness on $\mathbb{D}$ under per-$z_2$ boundary-modulus equality a.e. on $\mathbb{T}$, and
  `gamma33_psi3_defect_identity` establishes the exact two-point defect formula whenever
  $1 - F_{22}^{(z_2)}(\lambda) z_1 \neq 0$ and $1 - F_{22}^{(w_2)}(\mu) w_1 \neq 0$.

---

### 4. Section 5, Theorem 5.2 (lines 1381–1390)

- **Source statement**: Given distinct nodes $\lambda_1, \ldots, \lambda_n \in \mathbb{D}$ and target
  points $x_j \in \Gamma_{E(3;3;1,1,1)}$, Theorem 5.2 asserts equivalence between:
  1. existence of a holomorphic map $x : \mathbb{D} \to \Gamma_{E(3;3;1,1,1)}$ with
     $x(\lambda_j) = x_j$ for $1 \le j \le n$; and
  2. for every $z_2 \in \mathbb{D}$, existence of off-diagonal data $b_j^{(z_2)}, c_j^{(z_2)}$ with
     $b_j^{(z_2)} c_j^{(z_2)} = x_{1j}^{(z_2)} x_{2j}^{(z_2)} - x_{3j}^{(z_2)}$ such that the
     $2 \times 2$ matricial Nevanlinna–Pick problem at $\lambda_j$ is solvable.
- **Note**: Implication `(1) → (2)` holds as stated. For `(2) → (1)`, the proof (lines
  1402–1419) constructs, independently for each fixed $z_2 \in \mathbb{D}$, a $2 \times 2$ Schur
  interpolant $\mathcal{F}^{(z_2)}$ whose tetrablock projection interpolates the $z_2$-slice targets
  $x_j^{(z_2)}$, without ensuring that these independently chosen $z_2$-slices assemble into the
  rational slices of a single $z_2$-independent holomorphic map $x: \mathbb{D} \to
  \Gamma_{E(3;3;1,1,1)}$.
- **Formal counterexample (`Gamma33NevanlinnaPick.lean`)**: `counterexample_thm52_reverse_unguarded`
  exhibits two distinct nodes $\lambda_1 = 0, \lambda_2 = 1/2 \in \mathbb{D}$ and two target points
  $x_1, x_2 \in G_{E(3;3;1,1,1)}$ for which condition `(2)` holds at every $z_2 \in \mathbb{D}$ (the
  slice data vanish identically, so $F \equiv 0$ solves the Pick problem), while no holomorphic map
  $x : \mathbb{D} \to \Gamma_{E(3;3;1,1,1)}$ satisfies $x(0) = x_1$ and $x(1/2) = x_2$ (by the
  Schwarz lemma on the coordinate $x_2$).
- **Amended theorems (`Gamma33NevanlinnaPick.lean`)**:
  - `gamma33_nevanlinnaPick_forward`: unconditional forward implication `(1) → (2)`.
  - `gamma33_nevanlinnaPick_slice_iff`: condition `(2)` for all $z_2 \in \mathbb{D}$ is equivalent
    to the existence, for each $z_2 \in \mathbb{D}$, of a holomorphic tetrablock map
    $y^{(z_2)} : \mathbb{D} \to \Gamma_{E(2;2;1,1)}$ interpolating $x_j^{(z_2)}$ at $\lambda_j$.
  - `gamma33_nevanlinnaPick_coherent_iff`: condition `(1)` is equivalent to `(2)` augmented with a
    holomorphic slice-coherence witness realizing the $z_2$-slices of a map $x: \mathbb{D} \to
    \mathbb{C}^7$ with $1 - z_2 x_2(\lambda) \neq 0$.

---

### 5. Section 5, Theorem 5.3 (lines 1423–1432)

- **Source statement**: For $\tilde{x} = (x_1, \ldots, x_5) \in \mathcal{O}(\mathbb{D},
  \Gamma_{E(3;2;1,2)})$ and $z \in \mathbb{D}$, the realization equation (Section 5, Theorem 5.3,
  line 1425) writes
  $$F_{11}^{(z)}(\lambda) = \frac{2 x_1(\lambda) - z x_3(\lambda)}{2 - x_2(\lambda) z}, \quad
    F_{22}^{(z)}(\lambda) = \frac{x_2(\lambda) - 2 z x_4(\lambda)}{2 - x_2(\lambda) z}, \quad
    \det(\mathcal{F}^{(z)}(\lambda)) = \frac{x_3(\lambda) - 2 z x_5(\lambda)}{1 - x_2(\lambda) z},$$
  line 1426 imposes $\sup_{|z| < 1} |F_{12}^{(z)}(\lambda)| = \sup_{|z| < 1}
  |F_{21}^{(z)}(\lambda)|$ a.e. on $\mathbb{T}$, and line 1428 writes $\overline{\tilde{\gamma}^{(w)}
  (\mu, w_1)}$ in the defect formula.
- **Discrepancies**:
  1. In the realization equation (line 1425), the denominator of $\det(\mathcal{F}^{(z)}(\lambda))$ is printed
     as $1 - x_2(\lambda) z$ rather than $2 - x_2(\lambda) z$ (cf. Theorem 5.4, line 1440, where
     $p_{3j}^{(z)}$ has denominator $2 - z x_{2j}$). With denominator $1 - x_2(\lambda) z$, the
     expression can have a pole inside $\mathbb{D}$ or modulus strictly greater than $1$ even on the
     open domain $G_{E(3;2;1,2)}$, whereas $|\det \mathcal{F}^{(z)}(\lambda)| \le 1$ is forced for
     every $\mathcal{F}^{(z)} \in \mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$.
  2. As in Theorem 5.1, the global $\sup_{|z|<1}$ boundary condition on line 1426 does not suffice
     for uniqueness without per-$z$ boundary-modulus equality.
  3. On line 1428, $w_1$ in $\overline{\tilde{\gamma}^{(w)}(\mu, w_1)}$ is a typographical holdover
     from Theorem 5.1 for $w$.
- **Formal counterexamples (`Gamma32NevanlinnaPick.lean`)**:
  - `counterexample_thm53_det_denom_typo`: at the scalar matrix $\frac{1}{2} I_3$ (whose image
    $\tilde{x} = (1/2, 1, 1/2, 1/4, 1/8)$ lies in $G_{E(3;2;1,2)}$) and $z = 4/5 \in \mathbb{D}$,
    $\left|\frac{x_3 - 2 z x_5}{1 - x_2 z}\right| = \frac{3}{2} > 1$, so no $2 \times 2$ contraction
    can have determinant equal to $\frac{x_3 - 2 z x_5}{1 - x_2 z}$.
  - `counterexample_thm53_sup_uniqueness`: exhibits a holomorphic map into $G_{E(3;2;1,2)}$ and two
    distinct Schur families $F_1, F_2$ satisfying the repaired determinant denominator $2 - x_2 z$
    together with the $\sup_{|z|<1}$ boundary equality, yet $F_1(1/2)(0) \neq F_2(1/2)(0)$ (at
    $z = 1/2$ and $\lambda = 0$).
- **Amended theorems (`Gamma32NevanlinnaPick.lean`)**: `gamma32_schur_realization` proves existence
  and uniqueness on $\mathbb{D}$ with denominator $2 - x_2(\lambda) z$ and per-$z$ boundary-modulus
  equality a.e. on $\mathbb{T}$, and `gamma32_psi_defect_identity` proves the two-point defect
  formula with $w$ in place of $w_1$.

---

### 6. Section 5, Theorem 5.4 (lines 1433–1442)

- **Source statement**: For distinct nodes $\lambda_1, \ldots, \lambda_n \in \mathbb{D}$ and targets
  $\tilde{x}_j = (x_{1j}, \ldots, x_{5j}) \in \Gamma_{E(3;2;1,2)}$, line 1440 defines the slice
  coordinates
  $$p_{1j}^{(z)} = \frac{2 x_{1j} - z x_{3j}}{2 - z x_{2j}}, \quad
    p_{2j}^{(z)} = \frac{x_{2j} - 2 z x_{3j}}{2 - z x_{2j}}, \quad
    p_{3j}^{(z)} = \frac{x_{3j} - 2 z x_{5j}}{2 - z x_{2j}}$$
  (and ends with a typographical `for all z_2 \in \mathbb D` for `z \in \mathbb D`), asserting
  equivalence between holomorphic interpolation into $\Gamma_{E(3;2;1,2)}$ and solvability of the
  $2 \times 2$ Pick problem (Section 5, Theorem 5.4, line 1440).
- **Discrepancies**:
  1. In $p_{2j}^{(z)}$, the numerator is printed as $x_{2j} - 2 z x_{3j}$ instead of
     $x_{2j} - 2 z x_{4j}$ (compare $F_{22}^{(z)}$ in Theorem 5.3, line 1425). With $x_{3j}$ in
     place of $x_{4j}$, $|p_{2j}^{(z)}|$ can exceed $1$ on $G_{E(3;2;1,2)}$, making even a $1$-point
     constant interpolation problem have no $2 \times 2$ Schur solution.
  2. Even with the repaired slice $p_{2j}^{(z)} = \frac{x_{2j} - 2 z x_{4j}}{2 - z x_{2j}}$, the
     converse `(2) → (1)` fails without slice coherence across $z \in \mathbb{D}$: per-$z$
     solvability yields independent tetrablock interpolants $y^{(z)}$, not a single $z$-independent
     holomorphic map into $\Gamma_{E(3;2;1,2)}$.
- **Formal counterexamples (`Gamma32NevanlinnaPick.lean`)**:
  - `counterexample_thm54_p2_typo`: exhibits an explicit $3 \times 3$ strict contraction ($\|A\| < 1$,
    so $\tilde{x}_1 = \pi_{3,2}(A) \in G_{E(3;2;1,2)}$) and $z = -3/4 \in \mathbb{D}$ for which
    $\left|\frac{x_{21} - 2 z x_{31}}{2 - z x_{21}}\right| = \frac{51}{50} > 1$, so no $F \in
    \mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$ can satisfy $F(0)_{22} = p_{21}^{(z)}$ as printed.
  - `counterexample_thm54_reverse_unguarded`: at $n = 2$ distinct nodes $\lambda_1 = 0, \lambda_2 =
    1/2 \in \mathbb{D}$ with targets $\tilde{x}_1 = (0, 0, -1/2, 0, 0)$ and $\tilde{x}_2 = (13/50,
    0, -1/2, 0, 0)$ in $G_{E(3;2;1,2)}$, condition `(2)` with the repaired `gamma32PickSlice` holds
    for every $z \in \mathbb{D}$ (via explicit Möbius $2 \times 2$ Schur interpolants), yet no
    holomorphic map $s : \mathbb{D} \to \Gamma_{E(3;2;1,2)}$ satisfies $s(0) = \tilde{x}_1$ and
    $s(1/2) = \tilde{x}_2$ (by applying the Schwarz lemma to $g(\lambda):= \Psi_{(3)}(s(\lambda),
    \lambda)$, which satisfies $g(0) = 0$ and $g(1/2) = 51/100 > 1/2$).
- **Amended theorems (`Gamma32NevanlinnaPick.lean`)**: Using the repaired slice `gamma32PickSlice`
  with $p_{2j}^{(z)} = \frac{x_{2j} - 2 z x_{4j}}{2 - z x_{2j}}$, we prove the exact domain
  characterization `mem_closedGamma32_iff_tetrablockSlice`, the unconditional forward direction
  `gamma32_nevanlinnaPick_forward`, the per-$z$ tetrablock equivalence
  `gamma32_nevanlinnaPick_slice_iff`, and the coherent holomorphic equivalence
  `gamma32_nevanlinnaPick_coherent_iff`.

## Source & Attribution

- **Title**: *Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*
- **Author(s)**: Dinesh Kumar Keshari, Shubhankar Mandal, Avijit Pal
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.01648 (`arXiv:2511.01648v1` / `arXiv:2511.01648`); arXiv math.FA (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, theorems, corollaries, and counterexamples in
`Papers.arxiv_2511_01648` are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms, no external megatheorems, and no
unproved conjecture hypotheses. Every declaration resides inside `namespace Papers.arxiv_2511_01648`
and is exported through `Papers/arxiv-2511.01648.lean`.

Several statements in `arXiv:2511.01648v1` (`Rich_Structure-2.tex`)
contain degenerate-rank edge cases, boundary-uniqueness quantifier slips, or typographical formula
discrepancies; see `## Formalization Notes` for a concise list of each discrepancy, its formal
counterexample in `Papers.arxiv_2511_01648`, and its amended theorem statement.

## Mathematical Overview & Module Map

The paper studies two $\mu$-synthesis quotient domains associated with structured singular values of
$3 \times 3$ complex matrices—the $7$-dimensional generalized tetrablock $G_{E(3;3;1,1,1)}$ (closure
$\Gamma_{E(3;3;1,1,1)}$) and the $5$-dimensional domain $G_{E(3;2;1,2)}$ (closure
$\Gamma_{E(3;2;1,2)}$)—constructing part of a Brown–Lykova–Young "rich structure" connecting the
matricial Schur class $\mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$, the polydisc Schur classes
$\mathcal{S}_3(\mathbb{C}, \mathbb{C})$ and $\mathcal{S}_2(\mathbb{C}, \mathbb{C})$, and the spaces
$\tilde{\mathcal{R}}_1, \tilde{\mathcal{R}}_{11}, \tilde{\mathcal{S}}_1, \tilde{\mathcal{S}}_{11}$
of analytic positive semidefinite kernels, followed by $2 \times 2$ matricial Schur realizations and
Nevanlinna–Pick interpolation reductions for both domains.

| Module | Contents & Main Results |
|:--- |:--- |
| `Domains.lean` | Unit disc/polydisc (`unitDisc`, `closedUnitDisc`, `unitPolydisc`), structured singular value `structuredSingularValue` ($\mu_E(A)$, norm/spectral-radius specializations, $\mu_E(A) \le 1$ and $\mu_E(A) < 1$ characterizations), block-diagonal subspaces (`diagSubspace2`, `diagSubspace3`, `blockDiagSubspace12`), quotient maps and open/closed domains (`tetrablockMap`, `closedTetrablock`, `openTetrablock`, `gamma33Map`, `closedGamma33`, `openGamma33`, `gamma32Map`, `closedGamma32`, `openGamma32`, `closedGamma32Intro`), and the continuous linear equivalence `gamma32PermCLE` reconciling the Section 1 and Section 5 coordinate conventions on $\Gamma_{E(3;2;1,2)}$. |
| `Tetrablock.lean` | Polynomial, Schur-function, defect-PSD, Abouhajar–White–Young, and rational pencil (`gamma33Pencil`, `gamma32Pencil`) characterizations of $\Gamma_{E(2;2;1,1)}$, $\Gamma_{E(3;3;1,1,1)}$, and $\Gamma_{E(3;2;1,2)}$. |
| `SchurLFT.lean` | Section 2: matricial Schur class `MatricialSchur k` ($\mathcal{S}_1(\mathbb{C}^k, \mathbb{C}^k)$), polydisc Schur class `PolydiscSchur d` ($\mathcal{S}_d(\mathbb{C}, \mathbb{C})$), $2 \times 2$ and $3 \times 3$ linear fractional maps (`lftValue2`, `lftValue3`, `lftGamma2`, `lftGamma3`, `lftEta2`, `lftEta3`), exact two-point defect identities (`lftDefectIdentity2`, `lftDefectIdentity3`), and the map $SE$ (`seMap`, `seMapDiag`, `seMap_eq_neg_topLeft_of_col_zero`, `seMap_eq_neg_topLeft_of_row_zero`, `seMap_diagGauge3`). |
| `MatricialPick.lean` | Hardy-space Toeplitz proof of matricial Szegő–Pick kernel positivity (`matricialPick_quadratic_nonneg`) for arbitrary $F \in \mathcal{S}_1(\mathbb{C}^k, \mathbb{C}^k)$. |
| `AnalyticKernels.lean` | Section 3: analytic positive semidefinite kernels on $\mathbb{D}^d$ (`IsAnalyticKernel`, `IsRankZeroKernel`, `IsRankOneKernel`), defect kernels (`defectKernel`, `defectKernel2`), kernel classes (`R1Tilde`, `S1Tilde`, `R11Tilde`, `S11Tilde`), the upper kernel tuples (`upperE3`, `upperE2`), exact membership criteria (`upperE3_isAnalyticKernel`, `upperE2_isAnalyticKernel`, `upperE3_mem_R1Tilde_iff`, `upperE3_mem_R11Tilde_iff`, `upperE2_mem_S1Tilde_iff`, `upperE2_canonical_mem_S11Tilde_iff`, `upperE2_mem_S11Tilde_of_ne_zero`, `upperE3_of_col_zero`, `upperE2_of_col_zero`), and degenerate-rank counterexamples (`counterexample_prop31_rank_zero_entry`, `counterexample_prop31_zero_seMap`, `counterexample_prop33_zero_matrix`). |
| `BlockColligation.lean` | Contractive block colligations on $\mathbb{C}^3 \oplus H$ (`ColligationSpace`), Redheffer transfer functions (`colligationTransfer`), and the lurking isometry contraction (`lurkingContraction`). |
| `ProcedureUW.lean` | Section 4 (first half): Procedure $UW$ on $\tilde{\mathcal{R}}_{11}$ and $\tilde{\mathcal{S}}_{11}$ (`procedureUW`, `procedureUW_S11`) via Kolmogorov state spaces, Cramer-rule factor recovery (`uw_factors_eq_lft`), and diagonal $\mathbb{T}^3$ gauge uniqueness (`uw_unique_of_same_factors`, `uw_gauge_unique_of_factors`, `uw_gauge_unique`). |
| `UpperWRightS.lean` | Section 4 (second half): set-valued maps `upperW`, `upperWS11`, and `rightS`, $\mathbb{T}^3$ and $\mathbb{T}$ orbit descriptions (`mem_upperW_iff_exists_diagGauge3`, `rightS_wellDefined_and_orbit`), right-inverse and left-composition theorems (`upperE3_of_mem_upperW`, `upperE2_of_mem_upperWS11`, `upperW_upperE3_iff`, `rightS_upperE3`, `rightS_eq_seMap_upperW`), counterexample `counterexample_prop46_unguarded`, and non-constant intended-domain witness `nonconstColSchur_mem_R11Tilde_and_S11Tilde`. |
| `HardyOuterFactor.lean` | Bounded holomorphic embedding into $H^\infty(\mathbb{D})$ (`toHInftyOfBounded`), Herglotz exponential representation (`outer_eq_smul_exp_herglotz`), outer uniqueness from boundary modulus (`outer_eq_of_ae_norm_eq`), outer square roots (`exists_outer_sqrt`), balanced inner–outer factorization (`exists_balanced_factorization`), and boundary defect control (`norm_le_one_of_ae_boundary_defect2`). |
| `TetrablockRealization.lean` | Canonical $2 \times 2$ matricial Schur realization (`IsCanonicalTetrablockRealization`, `exists_unique_tetrablock_schur_realization`) and finite Nevanlinna–Pick interpolation equivalence (`tetrablock_nevanlinnaPick_iff`) on the closed tetrablock $\Gamma_{E(2;2;1,1)}$. |
| `Gamma33NevanlinnaPick.lean` | Section 5 ($\Gamma_{E(3;3;1,1,1)}$): rational function `gamma33Psi3`, tetrablock slice `gamma33PickSlice`, canonical Schur realization (`gamma33_schur_realization`), two-point defect identity (`gamma33_psi3_defect_identity`), Nevanlinna–Pick reductions (`gamma33_nevanlinnaPick_forward`, `gamma33_nevanlinnaPick_slice_iff`, `gamma33_nevanlinnaPick_coherent_iff`), and counterexamples (`counterexample_thm51_sup_uniqueness`, `counterexample_thm52_reverse_unguarded`). |
| `Gamma32NevanlinnaPick.lean` | Section 5 ($\Gamma_{E(3;2;1,2)}$): Grace quadratic-polarization tetrablock-slice characterization (`mem_closedGamma32_iff_tetrablockSlice`, `mem_closedGamma32Intro_iff_tetrablockSlice`), canonical Schur realization (`gamma32_schur_realization`), two-point defect identity (`gamma32_psi_defect_identity`), Nevanlinna–Pick reductions (`gamma32_nevanlinnaPick_forward`, `gamma32_nevanlinnaPick_slice_iff`, `gamma32_nevanlinnaPick_coherent_iff`), counterexamples (`counterexample_thm53_det_denom_typo`, `counterexample_thm53_sup_uniqueness`, `counterexample_thm54_p2_typo`, `counterexample_thm54_reverse_unguarded`), and non-constant holomorphic witness `exists_nonconst_holomorphic_openGamma32`. |
