# Semi-Inner Product and Angles in Schatten Ideals (`arXiv:2512.00227v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Tamara Bottazzi and Cristian Conde, *"Semi-inner product and angles in Schatten ideals"*, `arXiv:2512.00227v1` (`Semi_inner_product_in_bp.tex`).

## Formalization Notes

This section records nine formula and computation discrepancies together with one infinite-dimensional domain convention identified while formalizing **Tamara Bottazzi and Cristian Conde**, *"Semi-inner product and angles in Schatten ideals"* (`arXiv:2512.00227v1`, `Semi_inner_product_in_bp.tex`). Each item cites the exact compiled-source location in `arXiv:2512.00227v1`, explains the mathematical point, points to any machine-checked counterexample or witness in `Papers/arxiv_2512_00227/`, and describes the formalized statement proved in Lean.

---

### 1. Left vs. Right Projector Identity in Polar Decomposition (`U^* U X = X` vs. `U U^* X = X`)

- **Source location (`arXiv:2512.00227v1`)**:
  - Section 2, Eq. (2.1) (`Semi_inner_product_in_bp.tex`, lines 181–183).
- **Note**:
  For a partial isometry $U$ in the polar decomposition $X = U|X|$ on a complex Hilbert space
  $\mathcal{H}$, $U^* U$ is the orthogonal projection onto $(\ker X)^\perp = \overline{\operatorname{ran}|X|}$
  (the initial space of $U$), whereas $U U^*$ is the orthogonal projection onto
  $\overline{\operatorname{ran} X}$ (the final space of $U$). Equation (2.1) prints the third
  identity as $U^* U X = X$, which holds only when $\operatorname{ran} X \subseteq (\ker X)^\perp$
  (e.g., for normal operators) and fails for general non-normal operators; the true third
  identity is $U U^* X = X$.
- **Lean counterexample**:
  `Papers.arxiv_2512_00227.erratum_polar_decomp_counterexample` in
  `Papers/arxiv_2512_00227/GeneralizedAngles.lean` constructs on $H = \mathbb{C}^2$ the nilpotent
  Jordan block $X = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ with modulus
  $|X| = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ and partial isometry $U = X$, verifying
  $U |X| = X$, $U^* U X = 0 \neq X$, and $U U^* X = X$.
- **Formalized statement**:
  `ContinuousLinearMap.polar_decomp_identities` (in
  `PaperLib/Analysis/OperatorIdeal/SchattenGeometry/PolarSpectral.lean`) and
  `Papers.arxiv_2512_00227.polar_decomp_identities_paper` (in
  `Papers/arxiv_2512_00227/SemiInnerProduct.lean`) establish the five valid polar decomposition
  identities $U^* X = |X|$, $U^* U |X| = |X|$, $U U^* X = X$, $X^* = |X| U^*$, and
  $|X^*| = U |X| U^*$.

---

### 2. Nonzero Trace Hypothesis Needed in Example 2.1 (`\operatorname{tr}(I D) \neq 0`)

- **Source location (`arXiv:2512.00227v1`)**:
  - Section 2, Example 2.1 (`Semi_inner_product_in_bp.tex`, lines 305–309).
- **Note**:
  For the rank-one projector $A = (1, 1, 1) \otimes (1, 1, 1) \in M_3(\mathbb{C})$ with cyclic
  permutation polar factors $U_1, U_2$, lines 305–308 state that *"if $D$ is any non-zero diagonal
  matrix, we observe that $\operatorname{tr}(U_1^* D) = \operatorname{tr}(U_2^* D) = 0$, but
  $\operatorname{tr}(I D) \neq 0$."* While $\operatorname{tr}(U_1^* D) = \operatorname{tr}(U_2^* D) = 0$
  holds for every diagonal matrix $D$, $\operatorname{tr}(I D) = \operatorname{tr}(D)$ vanishes
  whenever $D \neq 0$ has trace zero (such as $D = \operatorname{diag}(1, -1, 0)$).
- **Lean counterexample & amended theorem**:
  `Papers.arxiv_2512_00227.erratum_ex24_zero_trace_diag_counterexample` in
  `Papers/arxiv_2512_00227/MatrixExamples.lean` verifies $D \neq 0$ and $\operatorname{tr}(I D) = 0$
  for $D = \operatorname{diag}(1, -1, 0)$, while
  `Papers.arxiv_2512_00227.trace_class_polar_nonuniqueness_example` proves the separation for
  every diagonal matrix $D = \operatorname{diag}(d_0, d_1, d_2)$ with $\sum_{i=0}^2 d_i \neq 0$.

---

### 3. Modulus Placement in the Dragomir--Sándor Inequality (Eq. (3.2))

- **Source location (`arXiv:2512.00227v1`)**:
  - Section 3, Eq. (3.2) (`Semi_inner_product_in_bp.tex`, line 347).
- **Note**:
  In the proof of Lemma 3.1, Eq. (3.2) writes the right-hand side (the squared term) as
  \[
    \left( |\langle v, w \rangle| \|z\|^2 - \langle v, z \rangle \langle z, w \rangle \right)^2,
  \]
  placing the absolute-value bars only around $\langle v, w \rangle$ rather than around the entire
  difference $|\langle v, w \rangle \|z\|^2 - \langle v, z \rangle \langle z, w \rangle|^2$.
  When $\langle v, z \rangle \langle z, w \rangle$ has negative real part (or is non-real), the
  printed expression can strictly exceed
  $(\|v\|^2 \|z\|^2 - |\langle v, z \rangle|^2)(\|w\|^2 \|z\|^2 - |\langle w, z \rangle|^2)$.
- **Lean counterexample & amended formulation**:
  `Papers.arxiv_2512_00227.erratum_dragomir_sandor_abs_counterexample` (in
  `Papers/arxiv_2512_00227/SemiInnerProduct.lean`) evaluates $v = 1, w = -1, z = 1 \in \mathbb{C}$,
  where the upper bound is $0$, the printed squared term evaluates to
  $(|{-1}| \cdot 1^2 - 1 \cdot (-1))^2 = 4 > 0$, and the corrected outer-modulus expression
  $|\langle v, w \rangle \|z\|^2 - \langle v, z \rangle \langle z, w \rangle|^2$ evaluates to $0$.
  `Papers.arxiv_2512_00227.dragomir_sandor_inner_ineq` proves the valid outer-modulus inequality
  for all vectors $v, w, z$ in any complex inner product space.

---

### 4. Sign and Index-Shift Discrepancy in the Infinite-Dimensional Shift Example (Example 3.1 (2))

- **Source location (`arXiv:2512.00227v1`)**:
  - Section 3, Example 3.1 (2) (`Semi_inner_product_in_bp.tex`, lines 794 and 805).
- **Note**:
  Line 769 defines $Z e_n = \frac{(-1)^{n+1}}{n^\gamma} e_{n+1}$ ($1$-indexed, i.e.,
  $\frac{(-1)^{n+2}}{(n+1)^\gamma} e_{n+1}$ in $0$-indexed notation), while line 794 omits $+1$ in
  the exponent of $-1$ and line 805 writes the inner product
  $\langle Z, |X|^{\frac{p-1}{2}} U^* V |Y|^{\frac{1}{2}} \rangle_2$ as
  $\sum_{n=1}^\infty \frac{(-1)^{2n+1}}{n^\gamma} \frac{1}{n^{\alpha(p-1)/2}} \frac{1}{(n+1)^{\alpha/2}} < 0$.
  In fact:
  1. Using $Z e_n = \frac{(-1)^{n+1}}{n^\gamma} e_{n+1}$ from line 769 and $U e_n = (-1)^n e_n$ from
     line 724, at index $n+1$ one has $\overline{(-1)^{n+1}} (-1)^{n+1} = (-1)^{2n+2} = +1$
     (not $(-1)^{2n+1} = -1$).
  2. Since $V e_n = e_{n+1}$ and $|X|^{\frac{p-1}{2}} e_{n+1} = (n+1)^{-\alpha(p-1)/2} e_{n+1}$,
     the denominator factor is $(n+1)^{\alpha(p-1)/2}$ rather than $n^{\alpha(p-1)/2}$.
  Consequently, $\langle Z, |X|^{\frac{p-1}{2}} U^* V |Y|^{\frac{1}{2}} \rangle_2 > 0$ rather than
  $< 0$, which still establishes non-orthogonality
  $Z \notin \{|X|^{\frac{p-1}{2}} U^* V |Y|^{\frac{1}{2}}\}^\perp$.
- **Lean formalization**:
  `Papers.arxiv_2512_00227.hilbertBasis_diagonal_shift_refinement_example` in
  `Papers/arxiv_2512_00227/Examples.lean` formalizes the exact $0$-indexed operators from lines 724,
  741, and 769 and proves $0 < \operatorname{Re}\langle Z, |X|^{\frac{p-1}{2}} U^* V |Y|^{\frac{1}{2}} \rangle_2$
  and $\langle Z, |X|^{\frac{p-1}{2}} U^* V |Y|^{\frac{1}{2}} \rangle_2 \neq 0$.

---

### 5. Adjoint Order in the Finite-Dimensional Symmetry Characterization (`|Z| U^*` vs. `U |Z|` in Proposition 4.3 and Eq. (4.6))

- **Source location (`arXiv:2512.00227v1`)**:
  - Section 4, Subsection 4.1, Proposition 4.3 (`Semi_inner_product_in_bp.tex`, lines 1047–1069)
    and Eq. (4.6) (lines 1071–1074).
- **Note**:
  In the proof of Proposition 4.3 (line 1060), $[Z, I]_p = [I, Z]_p$ is correctly rewritten as
  $\operatorname{tr}(n^{\frac{2}{p}-1} Z - \|Z\|_p^{2-p} |Z|^{p-1} U^*) = 0$. Substituting the
  polar decomposition $Z = U|Z|$ yields
  $\operatorname{tr}(n^{\frac{2}{p}-1} U|Z| - \|Z\|_p^{2-p} |Z|^{p-1} U^*) = 0$ (and for
  $p \ge 2$, using $|Z|^{p-1} U^* = |Z|^{p-2}(|Z| U^*) = |Z|^{p-2} Z^*$,
  $\operatorname{tr}(n^{\frac{2}{p}-1} Z - \|Z\|_p^{2-p} |Z|^{p-2} Z^*) = 0$). Instead, line 1064
  factors $U^*$ on the right of the first term as well, printing
  $\operatorname{tr}\!\left(\left(n^{\frac{2}{p}-1}|Z| - \|Z\|_p^{2-p}|Z|^{p-1}\right) U^*\right) = 0$
  and Eq. (4.6) as
  $\operatorname{tr}\!\left(\left(n^{\frac{2}{p}-1} I - \|Z\|_p^{2-p}|Z|^{p-2}\right) Z\right) = 0$.
  Since $|Z| U^* = Z^*$ whereas $U|Z| = Z$, $\operatorname{tr}(|Z| U^*) = \overline{\operatorname{tr}(Z)} \neq \operatorname{tr}(Z)$
  for matrices with non-real trace.
- **Lean counterexample**:
  `Papers.arxiv_2512_00227.erratum_prop48_trace_symmetry_counterexample` in
  `Papers/arxiv_2512_00227/GeneralizedAngles.lean` evaluates both printed expressions on the
  invertible unitary matrix $Z = \operatorname{diag}(i, 1) \in M_2(\mathbb{C})$ at $p = 2$
  ($n = 2$, strictly positive modulus $|Z| = I$, $U = Z$, $\|Z\|_2 = \sqrt{2}$), verifying
  $(2^{2/2 - 1}|Z| - \|Z\|_2^{2 - 2}|Z|^{2 - 1}) U^* = 0$ and
  $(2^{2/2 - 1} I - \|Z\|_2^{2 - 2}|Z|^{2 - 2}) Z = 0$, whereas
  $[Z, I]_2 = 1 + i \neq 1 - i = [I, Z]_2$.
- **Formalized statement**:
  `Papers.arxiv_2512_00227.matrix_semiInner_one_symm_tfae` and
  `Papers.arxiv_2512_00227.matrix_semiInner_one_symm_iff_trace_two_le` (in
  `Papers/arxiv_2512_00227/SemiAngles.lean`) prove the equivalence with
  $\operatorname{tr}(n^{\frac{2}{p}-1} U|Z| - \|Z\|_p^{2-p} |Z|^{p-1} U^*) = 0$ (and Birkhoff--James
  orthogonality to $I$) for all $p > 1$, and
  $\operatorname{tr}(n^{\frac{2}{p}-1} Z - \|Z\|_p^{2-p} |Z|^{p-2} Z^*) = 0$ for all $p \ge 2$.

---

### 6. Norm Power Formulas in Example 4.1 (`\|I\|_p = n^{1/p}` vs. `n^{2/p - 1}` and `\|Z\|_p^{2-p}`)

- **Source location (`arXiv:2512.00227v1`)**:
  - Section 4, Subsection 4.1, Example 4.1 (`Semi_inner_product_in_bp.tex`, lines 1089 and 1096).
- **Note**:
  In Example 4.1, for $I \in M_n(\mathbb{C})$, $\|I\|_p = n^{1/p}$, so $\|I\|_p^{2-p} = n^{\frac{2}{p}-1}$
  (and for $Z = \operatorname{diag}(a, -a, \dots, a, -a)$ in even dimension $n$,
  $\|Z\|_p^{2-p} = n^{\frac{2}{p}-1} a^{2-p}$, whereas in odd dimension $n = 2m+1$ with
  $Z = \operatorname{diag}(a, -a, \dots, a, -a, 0)$, $\|Z\|_p^{2-p} = (n - 1)^{\frac{2}{p}-1} a^{2-p}$).
  Lines 1089 and 1096 write $\|I\|_p = n^{\frac{2}{p}-1}$ (which is $\|I\|_p^{2-p}$, not $\|I\|_p$,
  when $p \neq 2$) and write $\|Z\|_p^{2-p} = n^{\frac{2}{p}-1} a^{2-p}$ for odd $n$ (missing
  that only $n - 1$ diagonal entries are nonzero). Because the scalar factor $\|Z\|_p^{2-p}$ multiplies
  a trace-zero diagonal operator, the conclusion $[I, Z]_p = [Z, I]_p$ remains true for all $n \ge 1$
  and $p > 1$.
- **Lean counterexample & amended theorems**:
  `Papers.arxiv_2512_00227.erratum_ex49_norm_formulas_counterexample` in
  `Papers/arxiv_2512_00227/MatrixExamples.lean` verifies at $n = 3, p = 3, a = 1$ that
  $\|I\|_3 \neq 3^{\frac{2}{3}-1}$ and $\|Z\|_3^{2-3} \neq 3^{\frac{2}{3}-1} \cdot 1^{2-3}$,
  while `even_diag_semiInner_one_symm` and `odd_diag_semiInner_one_symm` prove $[Z, I]_p = [I, Z]_p$
  for all $m \ge 1$ and $p > 1$.

---

### 7. Polar Factorization, Sign Discrepancy, and `p = 2` Obstruction in Section 4.1 (`2 × 2` vs. `3 × 3`)

- **Source location (`arXiv:2512.00227v1`)**:
  - Section 4, Subsection 4.1, unnumbered trace-zero counterexample (`Semi_inner_product_in_bp.tex`,
    lines 1117–1165).
- **Note**:
  To show that $\operatorname{tr}(Z) = 0$ does not imply $[I, Z]_p = [Z, I]_p$ for $p > 1$, lines
  1120–1133 define
  \[
    Z = \begin{pmatrix}
      1 & 2 \\
      -2 & -1
    \end{pmatrix}
    = W |Z|
    = \begin{pmatrix}
      \frac{1}{\sqrt{5}} & \frac{2}{\sqrt{5}} \\
      -\frac{2}{\sqrt{5}} & -\frac{1}{\sqrt{5}}
    \end{pmatrix}
    \begin{pmatrix}
      \sqrt{5} & 0 \\
      0 & \sqrt{5}
    \end{pmatrix}.
  \]
  In fact, $Z^* Z = \begin{pmatrix} 5 & 4 \\ 4 & 5 \end{pmatrix} \neq 5I$, so:
  1. $W$ is **not** a partial isometry ($W W^* W \neq W$), and
     $|Z| = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix} \neq \sqrt{5} I$;
  2. the true polar decomposition of $Z$ is $Z = U |Z|$ with unitary
     $U = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ and positive modulus
     $|Z| = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$;
  3. line 1150 also flips the sign of $W^*_{22}$, printing $+1/\sqrt{5}$ instead of $-1/\sqrt{5}$
     to obtain $\operatorname{tr}(|Z|^{p-1} U^*) = 2(\sqrt{5})^{p-2} \neq 0$, whereas under the true
     polar decomposition $Z = U|Z|$ (as well as with the corrected matrix $W^*$), one has
     $[I, Z]_p = [Z, I]_p = 0$ for every $p > 1$;
  4. furthermore, line 1164 claims $[Z, I]_p \neq [I, Z]_p$ *"for any $p > 1$"*, whereas at $p = 2$,
     $[Z, I]_2 = \operatorname{tr}(Z) = 0 = \overline{\operatorname{tr}(Z)} = [I, Z]_2$ holds for
     **every** trace-zero matrix $Z \in M_n(\mathbb{C})$.
- **Lean counterexamples & amended formulation**:
  - `Papers.arxiv_2512_00227.erratum_ex410_two_by_two_zero_trace` in
    `Papers/arxiv_2512_00227/MatrixExamples.lean` verifies for
    $Z = \begin{pmatrix} 1 & 2 \\ -2 & -1 \end{pmatrix} \in M_2(\mathbb{C})$ that
    $\operatorname{tr}(Z) = 0$, $\neg W.\mathrm{IsPartialIsometry}$, $|Z| \neq \sqrt{5}\,I$, and
    $[Z, I]_p = [I, Z]_p = 0$ for every $p > 1$.
  - `Papers.arxiv_2512_00227.matrix_semiInner_one_symm_of_trace_zero_two` in
    `Papers/arxiv_2512_00227/SemiAngles.lean` proves that at $p = 2$, every trace-zero operator
    $Z \in \mathcal{B}_2(\mathcal{H})$ satisfies $[Z, I]_2 = [I, Z]_2 = 0$.
  - `Papers.arxiv_2512_00227.trace_zero_non_symm_three_by_three_example` in
    `Papers/arxiv_2512_00227/MatrixExamples.lean` exhibits
    $Z = \operatorname{diag}(1, 1, -2) \in M_3(\mathbb{C})$ for all $p > 1$ with $p \neq 2$,
    proving $\operatorname{tr}(Z) = 0$, $[Z, I]_p = 0$, and
    $[I, Z]_p = \|Z\|_p^{2 - p} (2 - 2^{p - 1}) \neq 0$.

---

### 8. Denominator Typo in the Weighted `p`-Angle $\angle_{p, w}(X, Y)$ (Eq. (4.14))

- **Source location (`arXiv:2512.00227v1`)**:
  - Section 4, Subsection 4.2, Eq. (4.14) (`Semi_inner_product_in_bp.tex`, line 1310), compared
    against Miličić's weighted angle Eq. (4.10) (line 1214).
- **Note**:
  Equation (4.14) introduces the modulus-based weighted $p$-angle $\angle_{p, w}(X, Y)$ by
  replacing $|\beta_{Y, X}|$ with $|\alpha_{Y, X}|$ in Eq. (4.10), but prints the denominator as
  $\|X\|_p^2 + \|X\|_p^2$ instead of $\|X\|_p^2 + \|Y\|_p^2$:
  \[
    \angle_{p, w}(X, Y)
    = \arccos\!\left(\frac{\|X\|_p^2 |\alpha_{Y, X}| + \|Y\|_p^2 |\alpha_{X, Y}|}
      {\|X\|_p^2 + \|Y\|_p^2}\right).
  \]
  With $\|X\|_p^2 + \|X\|_p^2 = 2\|X\|_p^2$ in the denominator, the fraction is no longer a
  convex combination of $|\alpha_{Y, X}|, |\alpha_{X, Y}| \in [0, 1]$ and can exceed $1$ whenever
  $\|Y\|_p > \|X\|_p$.
- **Lean counterexample**:
  `Papers.arxiv_2512_00227.erratum_weighted_angle_denom_counterexample` in
  `Papers/arxiv_2512_00227/GeneralizedAngles.lean` evaluates the printed fraction on
  $X = \operatorname{diag}(1, 0)$ and $Y = \operatorname{diag}(2, 0)$ in $\mathcal{B}_2(\mathbb{C}^2)$
  ($\|X\|_2 = 1$, $\|Y\|_2 = 2$, $|\alpha_{Y, X}| = |\alpha_{X, Y}| = 1$), obtaining
  $(1^2 \cdot 1 + 2^2 \cdot 1) / (1^2 + 1^2) = 5/2 > 1$, whereas the corrected denominator
  $\|X\|_2^2 + \|Y\|_2^2 = 5$ yields $1$.
- **Formalized statement**:
  `Papers.arxiv_2512_00227.weightedPAngle` (in `Papers/arxiv_2512_00227/GeneralizedAngles.lean`)
  uses $\|X\|_p^2 + \|Y\|_p^2$, and `weightedPAngle_bounds` proves
  $0 \le \angle_{p, w}(X, Y) \le \pi / 2$ for all $X, Y \in \mathcal{B}_p(\mathcal{H})$ ($p \ge 1$).

---

### 9. Omitted Normalization Factor $\frac{1}{2}$ in the Heinz Mean $H_t(a, b)$ and Angle $\angle_{p, H}(X, Y)$ (Eq. (4.17))

- **Source location (`arXiv:2512.00227v1`)**:
  - Section 4, Subsection 4.2, unnumbered Heinz-mean display (`Semi_inner_product_in_bp.tex`,
    line 1397) and Eq. (4.17) (lines 1405–1407).
- **Note**:
  The symmetric Heinz mean interpolating between the geometric mean $\mathrm{GM}(a, b) = \sqrt{ab}$
  at $t = 1/2$ and the arithmetic mean $\mathrm{AM}(a, b) = (a + b)/2$ at $t \in \{0, 1\}$ is
  $H_t(a, b) = \frac{1}{2}(a^t b^{1-t} + a^{1-t} b^t)$. Lines 1397 and 1406–1407 omit the
  factor $\frac{1}{2}$ and write $H_t(a, b) = a^t b^{1-t} + a^{1-t} b^t$; without the factor
  $\frac{1}{2}$, $H_0(a, b) = H_1(a, b) = a + b = 2\,\mathrm{AM}(a, b)$,
  $H_{1/2}(a, b) = 2\sqrt{ab} = 2\,\mathrm{GM}(a, b)$, idempotence $H_t(a, a) = a$ fails, and the
  argument of $\arccos$ in Eq. (4.17) reaches $2 > 1$ when $|\alpha_{Y, X}| = |\alpha_{X, Y}| = 1$.
- **Lean counterexample**:
  `Papers.arxiv_2512_00227.erratum_heinz_mean_factor_counterexample` in
  `Papers/arxiv_2512_00227/GeneralizedAngles.lean` verifies at $a = b = 1$ and $t = 1/2$ that
  $1^{1/2} \cdot 1^{1/2} + 1^{1/2} \cdot 1^{1/2} = 2 > 1 = \mathrm{AM}(1, 1) = \mathrm{GM}(1, 1)$,
  whereas `heinzMean (1 / 2) 1 1 = 1`.
- **Formalized statement**:
  `Papers.arxiv_2512_00227.heinzMean` and `Papers.arxiv_2512_00227.heinzPAngle` include the
  factor $\frac{1}{2}$, `isTwoVarMean_heinzMean` verifies all five two-variable mean axioms on
  $[0, \infty)$ for $t \in [0, 1]$, and `geomMean_le_heinzMean_le_arithMean` and
  `heinzPAngle_between_pAngle_and_ggPAngle` prove $\mathrm{GM}(a, b) \le H_t(a, b) \le \mathrm{AM}(a, b)$
  and $\angle_p(X, Y) \le \angle_{p, H}(X, Y) \le \angle_{gg, p}(X, Y)$ for all $t \in [0, 1]$.

---

### 10. Trace-Class and Hilbert--Schmidt Domain Hypotheses in Lemma 3.3

- **Source location (`arXiv:2512.00227v1`)**:
  - Section 3, Lemma 3.3 (`Semi_inner_product_in_bp.tex`, lines 519–533).
- **Note**:
  Lemma 3.3 states the equivalence of $\operatorname{tr}(AB) = 0$, $\|B^{1/2} A^{1/2}\|_2 = 0$,
  $B^{1/2} A^{1/2} = 0$, and $BA = 0$ ($AB = 0$) for all $A, B \in \mathcal{B}(\mathcal{H})^+$.
  On an infinite-dimensional Hilbert space $\mathcal{H}$, the trace $\operatorname{tr}(AB)$ and
  Hilbert--Schmidt norm $\|B^{1/2} A^{1/2}\|_2$ are finite only when
  $AB \in \mathcal{B}_1(\mathcal{H})$ and $B^{1/2} A^{1/2} \in \mathcal{B}_2(\mathcal{H})$
  (which holds automatically in the paper's application to $A = |X|^{p-1}$ and $B = |Y|$ for
  $X, Y \in \mathcal{B}_p(\mathcal{H})$, $p > 1$).
- **Formalized statement**:
  `Papers.arxiv_2512_00227.pos_operator_product_trace_equiv` (in
  `Papers/arxiv_2512_00227/SemiInnerProduct.lean`) makes these domain hypotheses explicit
  (`A ∘L B ∈ B_1(H)` and `(B^{1/2} ∘L A^{1/2}).IsHilbertSchmidt`) so that `operatorTrace` and
  the Hilbert--Schmidt norm are well-defined without silent truncation.

## Source & Attribution

- **Title**: *Semi-inner product and angles in Schatten ideals*
- **Author(s)**: Tamara Bottazzi (Universidad Nacional de Río Negro; CONICET), Cristian Conde (CONICET; Universidad Nacional de General Sarmiento)
- **Copyright**: Copyright © 2025 Tamara Bottazzi, Cristian Conde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.00227 (`arXiv:2512.00227v1`, submitted 2025-11-28, `Semi_inner_product_in_bp.tex`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical URL: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2512_00227.lean` and `Papers/arxiv_2512_00227/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint by translating its definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, lemma, proposition, theorem, corollary, and worked example in Sections 1–4 of `Semi_inner_product_in_bp.tex` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero extra axiomatic assumptions:

- **Reusable Schatten-ideal geometry (`PaperLib.Analysis.OperatorIdeal.SchattenGeometry.*`)**:
  - `PolarSpectral`: partial-isometry polar decomposition identities (`U† X = |X|`, `U† U |X| = |X|`, `U U† X = X`, `X† = |X| U†`, `|X†| = U |X| U†`), fractional modulus power intertwining, spectral power scaling `(A ^ r).singularValue n = A.singularValue n ^ r`, Schatten–Hölder factorizations into `B_2(H)` and `B_1(H)`, and operator-norm continuity of polar duality `Z ↦ Z.polarFactor ∘L (Z.modulus ^ r)`.
  - `PositiveTrace`: positive operator product vanishing equivalences `B^{1/2} A^{1/2} = 0 ↔ B A = 0` and `(A B).operatorTrace = 0 ↔ A B = 0` for trace-class products of positive operators.
  - `SemiInner`: the Giles–Lumer semi-inner product `[Y, X]_p = ‖X‖_p^{2-p} tr(|X|^{p-1} X.polarFactor† Y)` on `TauCeti.SchattenEnd ℂ H p hp` (`1 < p`), polar-factor independence, norm generation, sesquilinearity, Hilbert--Schmidt factorization, modulus Cauchy--Schwarz inequality, Dragomir--Sándor orthogonal refinement, and Giles--Lumer continuity.
  - `Orthogonality`: Birkhoff--James orthogonality `⊥_B` and `p`-norm parallelism `∥_N`, right-hand Gâteaux differentiability of the Schatten `p`-norm, characterization of `X ⊥_B Y ↔ [Y, X]_p = 0`, positive symmetry `X ⊥_B Y ↔ Y ⊥_B X`, Kittaneh's finite-dimensional trace-zero characterization `(one H p hp) ⊥_B Y ↔ tr(Y) = 0`, and `[BCMWZ]` Theorem 4.3 characterizing `X ∥_N Y`.
- **Paper-specific formalization (`Papers.arxiv_2512_00227.*`)**:
  - `SemiInnerProduct.lean`: Sections 1, 2, and 3 (the four Giles--Lumer SIPS axioms, polar identities, Birkhoff--James orthogonality and `p`-parallelism, Zamani--Moslehian counterexample, semi-inner product definition, uniqueness via Gâteaux differentiability, and properties, Dragomir--Sándor inner-product inequality and Eq. (3.2) modulus counterexample, Hilbert--Schmidt factorization, modulus Cauchy--Schwarz inequality and orthogonal refinement `δ_p(Z)`, positive product trace equivalence, orthogonal complement existence in arbitrary Hilbert spaces of dimension `≥ 2`, and strict refinement characterization).
  - `SemiAngles.lean`: Subsection 4.1 (normalized complex and real semi-angles `α_{Y, X}` and `β_{Y, X}`, scalar phase homogeneity, normalization, characterization of `|α_{Y, X}| = 1` and `α_{Y, X} = 0`, modulus Cauchy--Schwarz bounds, positive orthogonal symmetry, finite-dimensional symmetry `[Z, I]_p = [I, Z]_p`, and automatic symmetry for all trace-zero operators at `p = 2`).
  - `GeneralizedAngles.lean`: Subsection 4.2 (Gâteaux derivative of `‖·‖_p`, Miličić's `g`-functional, `∠(X, Y)` and `∠_g(X, Y)`, Nur--Gunawan's `∠_{gg}(X, Y)`, the Bottazzi--Conde `p`-angle `∠_p(X, Y)` and its geometric properties including non-linear-independence characterization, weighted and `gg`-variants `∠_{p, w}` and `∠_{gg, p}`, symmetric two-variable mean angles `∠_{p, M}` with explicit mean instances and equality characterizations, the Heinz-mean angle `∠_{p, H}`, and machine-checked counterexamples for four source display discrepancies).
  - `MatrixExamples.lean`: Finite-dimensional matrix examples (`p = 1` polar non-uniqueness in `M_3(ℂ)` and nonzero trace requirement, `2 × 2` strict Cauchy--Schwarz refinement, even- and odd-dimensional alternating diagonal matrices commuting with `I`, non-scalar symmetry witness for Corollary 4.1, `p = 3` norm-formula discrepancy in Example 4.1, verification of the invalid polar factorization and `[Z, I]_p = [I, Z]_p = 0` for the Section 4.1 `2 × 2` matrix, and the repaired `3 × 3` trace-zero non-symmetry example).
  - `Examples.lean`: Infinite-dimensional separable Hilbert-basis strict Cauchy--Schwarz refinement example (`hilbertBasis_diagonal_shift_refinement_example`, Example 3.1 (2)), re-exporting `MatrixExamples.lean`.

## Section-to-Module Mapping

| Source section (`Semi_inner_product_in_bp.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Section 1: Introduction | `SemiInnerProduct.lean` | `semiInner_sips_axioms`, `semiInner_def_paper`, `semiInner_two_eq`, `semiInner_polar_independent` |
| Section 2: Basic notions & preliminaries (Eqs. (2.1)–(2.5), Lemma 2.1, Remark 2.1, Definition 2.1, Example 2.1) | `SemiInnerProduct.lean`, `MatrixExamples.lean` | `polar_decomp_identities_paper`, `birkhoffOrthogonal_iff_paper`, `normParallel_iff_paper`, `normParallel_iff_trace_paper`, `normParallel_rescaling_lemma`, `moslehian_zamani_counterexample`, `semiInner_def_paper`, `semiInner_two_eq`, `semiInner_unique_of_sips`, `semiInner_polar_independent`, `semiInner_continuous_line`, `trace_class_polar_nonuniqueness_example`, `erratum_ex24_zero_trace_diag_counterexample` |
| Section 3: `B_p(H)` as semi-inner product space (Eqs. (3.1)–(3.5), Lemmas 3.1–3.3, Theorems 3.1–3.2, Remarks 3.1–3.2, Example 3.1) | `SemiInnerProduct.lean`, `MatrixExamples.lean`, `Examples.lean` | `dragomir_sandor_inner_ineq`, `erratum_dragomir_sandor_abs_counterexample`, `inner_cs_refinement`, `modulus_rpow_hs_identities`, `semiInner_modulus_cs`, `refinementDelta`, `semiInner_cs_refinement`, `pos_operator_product_trace_equiv`, `semiInner_refinement_zero_of_modulus_mul_eq_zero`, `exists_unit_orthogonal_complement`, `strict_refinement_iff_orth_diff_nonempty`, `matrix_two_refinement_example`, `hilbertBasis_diagonal_shift_refinement_example` |
| Subsection 4.1: Normalized semi-angles (Eqs. (4.1)–(4.6), Definition 4.1, Propositions 4.1–4.3, Theorems 4.1–4.2, Corollaries 4.1–4.2, Example 4.1) | `SemiAngles.lean`, `MatrixExamples.lean` | `semiAngleAlpha`, `semiAngleBeta`, `semiAngleAlpha_smul`, `smul_semiAngleAlpha`, `semiAngleAlpha_self`, `norm_semiAngleAlpha_le_one`, `semiAngleAlpha_eq_zero_iff_birkhoffOrthogonal`, `norm_semiAngleAlpha_eq_one_tfae`, `semiAngleAlpha_symm_of_real_smul`, `norm_semiAngleAlpha_sq_le`, `semiAngleBeta_sq_le`, `semiAngleAlpha_eq_zero_of_disjoint_support`, `semiAngleAlpha_eq_zero_iff_mutual_birkhoffOrthogonal`, `semiAngleAlpha_eq_zero_of_nonneg_birkhoffOrthogonal`, `matrix_semiInner_one_symm_tfae`, `matrix_semiInner_one_symm_iff_trace_two_le`, `matrix_semiInner_one_symm_of_trace_zero_two`, `even_diag_semiInner_one_symm`, `odd_diag_semiInner_one_symm`, `semiAngleAlpha_symm_not_scalar_multiple`, `erratum_ex49_norm_formulas_counterexample`, `erratum_ex410_two_by_two_zero_trace`, `trace_zero_non_symm_three_by_three_example` |
| Subsection 4.2: Generalized & mean-based angles (Eqs. (4.7)–(4.11), Definition 4.2, Eq. (4.12), Theorems 4.3–4.4, Eq. (4.13), Eqs. (4.14)–(4.17)) | `GeneralizedAngles.lean` | `schatten_norm_gateaux_deriv`, `gFunction`, `milicicAngle`, `milicicWeightedAngle`, `ggAngle`, `pAngle`, `pAngle_bounds`, `pAngle_symm`, `pAngle_smul`, `pAngle_eq_pi_div_two_iff`, `pAngle_eq_zero_of_normParallel`, `pAngle_eq_zero_of_linearDependent`, `pAngle_eq_zero_of_not_linearIndependent`, `pAngle_le_ggAngle`, `arccos_modulus_le_pAngle`, `weightedPAngle`, `weightedPAngle_bounds`, `weightedPAngle_symm`, `ggPAngle`, `IsTwoVarMean`, `arithMean`, `geomMean`, `harmMean`, `quadMean`, `hm_le_gm`, `gm_le_am`, `am_le_qm`, `hm_eq_gm_iff`, `gm_eq_am_iff`, `am_eq_qm_iff`, `isTwoVarMean_arithMean`, `isTwoVarMean_geomMean`, `isTwoVarMean_quadMean`, `isTwoVarMean_heinzMean`, `meanPAngle`, `meanPAngle_bounds`, `meanPAngle_symm`, `meanPAngle_smul`, `meanPAngle_anti_of_le`, `classical_meanPAngle_chain`, `heinzMean`, `heinzMean_zero`, `heinzMean_one`, `heinzMean_half`, `geomMean_le_heinzMean_le_arithMean`, `heinzPAngle`, `heinzPAngle_between_pAngle_and_ggPAngle` |
