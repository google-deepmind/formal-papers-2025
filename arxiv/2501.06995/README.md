# Generalized Numerical Radius Inequalities for Certain Operator Matrices (`arXiv:2501.06995v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, unconditional Lean 4 formalization of the mathematical preprint
*"Generalized numerical radius inequalities for certain operator matrices"* (`arXiv:2501.06995v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero
additional axioms or unproven hypotheses.

## Formalization Notes

Source: `main.tex`
(*"Generalized numerical radius inequalities for certain operator matrices"*, Satyajit Sahoo and
Narayan Behera, `arXiv:2501.06995v1`).

### 1. Subdiagonal Entry in Theorem 3.2

1. **Exact source location**: `main.tex`, Section 3, lines 420–459 (Theorem 3.2):
   > Let $T, S \in \mathcal{B}(\mathcal{H})$, $q\in (0, 1]$,
   > $\mathbb{P}=\begin{bmatrix} T & \alpha^{n-2}S & 0 & \cdots & 0\\ S & T & \alpha^{n-2}S & \cdots & \vdots\\ 0 & S & T & \ddots & 0\\ \vdots & \vdots & \ddots & \ddots & \alpha^{n-2}S \\ 0 & 0 & \cdots & S & T \end{bmatrix}$
   > be an $n\times n$ tridiagonal operator matrix, and let $\alpha=e^{\frac{\pi i}{2n}}$ (the
   > $n$-th root of the imaginary number $i$). Then
   > $$\max\left\{ w_q\left(T+(2\alpha^{n-1}\cos\frac{k\pi}{n+1})S\right)\right\}\leq w_q(\mathbb{P})\leq \frac{q+2\sqrt{1-q^2}}{q}\max\left\{ w_q\left(T+(2\alpha^{n-1}\cos\frac{k\pi}{n+1})S\right)\right\}, \quad k = 1, \dots, n.$$

2. **Explanation of the counterexample**: In the proof (lines 436–450), conjugating $\mathbb{P}$
   by $\mathbb{U} = \mathrm{diag}(I, \alpha I, \dots, \alpha^{n-1} I)$ multiplies the superdiagonal
   by $\alpha$ (giving $\alpha \cdot \alpha^{n-2} S = \alpha^{n-1} S$), while multiplying the
   subdiagonal by $\bar{\alpha} = \alpha^{-1}$. With subdiagonal $S$ as printed, the conjugated
   subdiagonal becomes $\alpha^{-1} S$ rather than $\alpha^{n-1} S = i \alpha^{-1} S$; obtaining
   $\alpha^{n-1} S$ requires subdiagonal $\alpha^n S = i S$. For $n = 2$, $\mathcal{H} = \mathbb{C}^2$,
   $T = I$, $S = I$, and $q = 1$, we have $\alpha = e^{\pi i / 4} = \frac{1 + i}{\sqrt{2}}$ and
   $\alpha^{n-2} = 1$, so the printed matrix $\mathbb{P} = \begin{bmatrix} I & I \\ I & I \end{bmatrix}$
   has classical numerical radius $w_1(\mathbb{P}) = 2$, whereas the stated bound evaluates to
   $\max_{k \in \{1, 2\}} w_1((1 + 2\alpha \cos(k\pi/3))I) = |1 + \alpha| = \sqrt{2 + \sqrt{2}} < 2$.

3. **Compiling Lean counterexample and amended theorem**: In `Papers/arxiv_2501_06995/TridiagonalVariants.lean`:
   - `Papers.arxiv_2501_06995.erratum_theorem_3_6_counterexample` proves on
     $H = \mathrm{EuclideanSpace}\ \mathbb{C}\ (\mathrm{Fin}\ 2)$ with $n = 2, T = 1, S = 1, q = 1$
     that `qNumericalRadius 1 (tridiagOp 2 1 ((α ^ ((2 : ℤ) - 2)) • 1) 1) = 2` while the printed
     `sup'` bound is strictly less than $2$.
   - `Papers.arxiv_2501_06995.qNumericalRadius_tridiagOp_rootOfI_bounds` and
     `Papers.arxiv_2501_06995.numericalRadius_tridiagOp_rootOfI_eq_sup'` prove the sharp
     amended Theorem 3.2 and its $q = 1$ equality with subdiagonal $i S = \alpha^n S$.

### 2. Variable Name Typo ($w_q(S)$ for $w_q(T)$) when $S = 0$ in Remark 3.3(ii) and Remark 3.6(ii) after Theorem 3.4

1. **Exact source locations**:
   - `main.tex`, Section 3, Remark 3.3(ii) (lines 372–375):
     > (ii) If $S=0$, then $w_q(S)\leq w_q(\mathbb{P})\leq \frac{q+2\sqrt{1-q^2}}{q}w_q(S)$.
   - `main.tex`, Section 3, Remark 3.6(ii) after Theorem 3.4 (lines 541–544):
     > (ii) If $S=0$, then $w_q(S)\leq w_q(\mathbb{P})\leq \frac{q+2\sqrt{1-q^2}}{q}w_q(S)$.

2. **Explanation of the counterexamples**: When $S = 0$, $w_q(S) = w_q(0) = 0$, whereas $\mathbb{P}$
   is diagonal with constant entry $T$ in Remark 3.3(ii) and anti-diagonal with constant entry $T$ in
   Remark 3.6(ii) after Theorem 3.4, so the bounds are governed by $w_q(T)$ rather than $w_q(S)$. For
   $n = 2$, $\mathcal{H} = \mathbb{C}^2$, $T = I$, $S = 0$, and $q = 1/2$, we have
   $w_{1/2}(\mathbb{P}_{\mathrm{tri}}) = 1/2 > 0$ and $w_{1/2}(\mathbb{P}_{\mathrm{atri}}) = 1 > 0$,
   violating the printed upper bound $0$.

3. **Compiling Lean counterexamples and amended theorems**:
   - `Papers.arxiv_2501_06995.erratum_remark_3_4_ii_counterexample` and
     `Papers.arxiv_2501_06995.qNumericalRadius_symTridiagOp_zero_right_bounds` in
     `Papers/arxiv_2501_06995/Tridiagonal.lean`.
   - `Papers.arxiv_2501_06995.erratum_remark_3_8_ii_counterexample` and
     `Papers.arxiv_2501_06995.qNumericalRadius_antiTridiagOp_zero_right_bounds` in
     `Papers/arxiv_2501_06995/TridiagonalVariants.lean`.

### 3. Exponent Sign ($1 - i$ vs $i - 1$) in Theorem 4.5

1. **Exact source location**: `main.tex`, Section 4, lines 840–843 (Theorem 4.5):
   > Let $S_i\in \mathcal{B}(\mathcal{H})$ for $1\leq i\leq n$ and $q\in (0, 1]$. Then
   > $$\max\left\{w_q\bigg(\sum_{i=1}^n(\beta\omega^k)^{1-i} S_i\bigg)\right\}\leq w_q(\mathbb{S}_{scirc_i})\leq \frac{q+2\sqrt{1-q^2}}{q}\max\left\{w_q\bigg(\sum_{i=1}^n(\beta\omega^k)^{1-i} S_i\bigg)\right\},$$
   > where $\beta=e^{\frac{-\pi i}{2n}}$, $k=0,1,\dots, n-1$ and $\omega =e^{2\pi i/n}$.

2. **Explanation of the counterexample**: Because $\beta^n = -i$ (line 846) and the subdiagonal
   entries of $\mathbb{S}_{\mathrm{scirc}_i}$ carry the factor $-i$ (lines 172–177 and 848–854),
   conjugating $\mathbb{S}_{\mathrm{scirc}_i}$ by $\mathbb{U} = \frac{1}{\sqrt{n}}[(\beta\omega^j)^k]_{j,k=0}^{n-1}$
   (lines 858–865) yields diagonal blocks $\sum_{i=1}^n (\beta\omega^k)^{i-1} S_i$ with positive
   exponent $i - 1$, matching Theorem 4.4 and Corollary 4.4 (lines 876–882, which uses
   $S_1 \pm \frac{1-i}{\sqrt{2}} S_2 = S_1 \pm \beta S_2$). With the printed negative exponent
   $1 - i$ (and since $\beta$ is not self-inverse: $\beta^{-1} = \bar{\beta} = e^{\pi i/(2n)} \neq \beta\omega^k$),
   for $n = 2$, $\mathcal{H} = \mathbb{C}^2$, $q = 1$, $S_1 = I$, and $S_2 = \frac{1+i}{\sqrt{2}} I$,
   the true classical numerical radius is $w_1(\mathbb{S}_{\mathrm{scirc}_i}) = 2$, whereas the
   printed negative-exponent lower bound evaluates to $\sqrt{2}$ (and the $q = 1$ equality also fails).

3. **Compiling Lean counterexample and amended theorem**: In `Papers/arxiv_2501_06995/SkewCirculant.lean`:
   - `Papers.arxiv_2501_06995.erratum_imagSkewCirculantOp_neg_exponent` proves on
     $H = \mathrm{EuclideanSpace}\ \mathbb{C}\ (\mathrm{Fin}\ 2)$ with $n = 2$, $q = 1$, and
     $S = ![1, ((1 + i)/\sqrt{2}) \cdot 1]$ that `qNumericalRadius 1 (imagSkewCirculantOp S) = 2`
     while the negative-exponent maximum equals $\sqrt{2}$.
   - `Papers.arxiv_2501_06995.qNumericalRadius_imagSkewCirculantOp_bounds` and
     `Papers.arxiv_2501_06995.qNumericalRadius_one_imagSkewCirculantOp` prove the sharp repaired
     Theorem 4.5 and its $q = 1$ equality with positive exponent $i - 1$.

### 4. Notation, Presentation Typos, and Explicit Dimension Hypothesis

- **Preamble macro `\C := {\mathbb R}`** (`main.tex`, line 34): standard complex field $\mathbb{C}$ is
  used throughout the text and formalized via Lean's `ℂ`.
- **Subscript typos $w_{\mathbb{A}}(\mathbb{P})$ and $\mathbb{T}_{scirc_i}$**: Theorem 3.4
  (line 512) prints $w_{\mathbb{A}}(\mathbb{P})$ for $w_q(\mathbb{P})$, and Theorem 4.5
  (lines 842 and 848) writes $\mathbb{S}_{scirc_i}$ in the statement and $\mathbb{T}_{scirc_i}$ in
  the proof; both are formalized on `qNumericalRadius` and `imagSkewCirculantOp`.
- **Explicit dimension hypothesis $1 < \dim_{\mathbb{C}} \mathcal{H}$ in $q$-numerical radius upper bounds**:
  In Lemmas 2.3–2.4 (citing Stanković et al. [36]) and consequently Theorems 3.1–3.4, 4.1, 4.2,
  4.4, 4.5 and Corollaries 4.1–4.4, $W_q(T)$ is empty for $q \in (0, 1)$ when
  $\dim_{\mathbb{C}} \mathcal{H} \le 1$ (since $|\langle x, y\rangle| = \|x\|\|y\| = 1$ by
  Cauchy–Schwarz on a $1$-dimensional space), whereas $W_q(\bigoplus_{i=1}^n T) \neq \emptyset$ for
  $n \ge 2$, so the upper bound factor $\frac{q + 2\sqrt{1 - q^2}}{q}\max_k w_q(D_k) = 0$ would fail on
  $\mathcal{H} = \mathbb{C}$ (`Papers.arxiv_2501_06995.qNumericalRadius_one_dim_counterexample` and
  `Papers.arxiv_2501_06995.not_qNumericalRadius_blockOp_diag_le_on_complex` in `Preliminaries.lean`).
  Including `(hH : 1 < Module.rank ℂ H)` (satisfied by every Hilbert space of dimension $\ge 2$,
  including $\mathbb{C}^d$ for $d \ge 2$ and $\ell^2(\mathbb{N})$) makes every upper bound
  unconditionally sound, while all lower bounds and classical $q = 1$ equalities hold without any
  rank restriction.

## Source & Attribution

- **Title**: *Generalized numerical radius inequalities for certain operator matrices*
- **Author(s)**: Satyajit Sahoo, Narayan Behera
- **Copyright**: Copyright © 2025 Satyajit Sahoo, Narayan Behera (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2501.06995> (`arXiv:2501.06995`, formalized version: `arXiv:2501.06995v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, corollary, worked example, and mathematical remark in
Sections 1–4 of `arXiv:2501.06995v1` is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Operator matrices and the $q$-numerical radius (Section 1)**:
   - Bounded operator matrices $[S_{ij}]$ on finite Hilbert direct sums $\bigoplus_{i=1}^n \mathcal{H}$ (`PiLp 2 (fun _ : Fin n ↦ H)`), Kronecker scalar matrix lifts $M \otimes I_{\mathcal{H}}$, block-diagonal direct sums $\bigoplus_{i=1}^n S_i$, $n \times n$ tridiagonal, anti-tridiagonal, circulant, skew circulant, imaginary circulant, and imaginary skew circulant operator matrices, together with isometric identification with $2 \times 2$ block operators (`ContinuousLinearMap.blockOp`).
   - The $q$-numerical range $W_q(S)$ and $q$-numerical radius $w_q(S)$, norm bounds, empty range for $|q| > 1$, unitary conjugation invariance, reduction to the classical numerical radius $w(S)$ when $|q| = 1$, sharpness of $\frac{1}{2}\|S\| \le w(S) \le \|S\|$ for square-zero and normal operators, and Berger's numerical radius power inequality $w(S^n) \le w(S)^n$.

2. **Preliminary $q$-numerical radius lemmas and Nakazato's $2 \times 2$ theorem (Section 2, Lemmas 2.1–2.5)**:
   - Homogeneity, subadditivity, unitary similarity invariance, and unimodular parameter rotation invariance $w_{\lambda q}(T) = w_q(T)$ for $|\lambda| = 1$ (Lemma 2.1).
   - Off-diagonal swap, phase rotation, and diagonal swap equalities for $2 \times 2$ block operator matrices (Lemma 2.2).
   - Two-sided $q$-numerical radius inequalities for infinite $\ell_2$-direct sums $\bigoplus_{n=1}^\infty T_n$ (Lemma 2.3) and $2 \times 2$ block-diagonal operators $\mathrm{diag}(T, S)$ (Lemma 2.4) for $q \in (0, 1]$ on Hilbert spaces of dimension $\dim_{\mathbb{C}} \mathcal{H} > 1$ (with a $1$-dimensional counterexample on $\mathbb{C}$ showing why $\dim_{\mathbb{C}} \mathcal{H} > 1$ is necessary).
   - Complete proof of Nakazato's unitary normal form for $2 \times 2$ complex matrices and exact elliptical characterization of $W_q(T)$ for $0 \le q \le 1$ (Lemma 2.5).

3. **Tridiagonal and anti-tridiagonal operator matrices (Section 3, Theorems 3.1–3.4, Remarks 3.1, 3.3–3.7, Example 3.2)**:
   - Unitarity of the $n \times n$ discrete sine transform matrix and unitary block-diagonalization of symmetric Toeplitz tridiagonal operator matrices, yielding two-sided $q$-numerical radius inequalities for $q \in (0, 1]$ and classical numerical radius equalities at $q = 1$ (Theorem 3.1).
   - Explicit $n = 3$ specialization (Remark 3.1), numerical bounds $(2 + \sqrt{2})q \le w_q(\mathbb{A}) \le (2 + \sqrt{2})(q + 2\sqrt{1 - q^2})$ for the $3 \times 3$ tridiagonal matrix with diagonal $2$ and off-diagonal $1$ (Example 3.2), and specializations for $T = 0$, $S = 0$, $T = S$, $S = iT$, and $n = 2$ (Remarks 3.3 and 3.4).
   - Phase-twisted tridiagonal operator matrices with $n$-th roots of $i$ (Theorem 3.2) and $n$-th roots of $1$ (Theorem 3.3), and $n \times n$ anti-tridiagonal operator matrices via reversal-permutation factorization and discrete sine transform diagonalization (Theorem 3.4 and subsequent Remarks 3.6–3.7).

4. **Circulant, skew circulant, imaginary circulant, and imaginary skew circulant operator matrices (Section 4, Theorems 4.1, 4.2, 4.4, 4.5, Corollaries 4.1–4.4, Examples 4.1 & 4.3, Remark 4.2)**:
   - Unitarity of the discrete Fourier matrix and block-diagonalization of $n \times n$ circulant operator matrices, yielding two-sided $q$-numerical radius inequalities for $q \in (0, 1]$ and classical equalities at $q = 1$ (Theorem 4.1), $2 \times 2$ symmetric block specialization (Corollary 4.1), exact elliptical $q$-numerical range and radius $w_q(\mathbb{A}) = \frac{1}{24} + \frac{q}{10}$ for $\mathbb{A} = \begin{bmatrix} 1/10 & 1/24 \\ 1/24 & 1/10 \end{bmatrix}$ (Example 4.1), equal-entry specialization (Remark 4.2), and exact evaluation $w_q(\mathrm{blockOp}(I, I, I, I)) = 1 + q$ (Example 4.3).
   - Unified diagonal phase reduction for $\zeta^n$-twisted circulant operator matrices ($|\zeta| = 1$) specializing to skew circulant ($\sigma = e^{\pi i / n}$, Theorem 4.2 & Corollary 4.2), imaginary circulant ($\alpha = e^{\pi i / (2n)}$, Theorem 4.4 & Corollary 4.3), and imaginary skew circulant ($\beta = e^{-\pi i / (2n)}$, Theorem 4.5 & Corollary 4.4) operator matrices.

*(Note: Numerical boundary plots and empirical algorithm curves in Figures 1–5 are non-theorem visualizations; all analytical formulas and bounds illustrated in Examples 3.2, 4.1, and 4.3 are proved unconditionally.)*

## Module Mapping

| Source section (`arXiv:2501.06995v1`) | Lean module | Key formalized declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. `(1.1)`–`(1.4)`) | `Defs.lean` | `opMatrix`, `scalarOpMatrix`, `blockDiagOp`, `tridiagOp`, `symTridiagOp`, `antiTridiagOp`, `twistedCirculantOp`, `circulantOp`, `skewCirculantOp`, `imagCirculantOp`, `imagSkewCirculantOp`, `piLpFinTwoEquiv`, `qNumericalRange`, `qNumericalRadius`, `half_opNorm_le_numericalRadius_and_le_opNorm`, `numericalRadius_pow_le_pow` |
| Section 2 (Lemmas 2.1–2.4) | `Preliminaries.lean` | `qNumericalRadius_smul`, `qNumericalRadius_add_le`, `qNumericalRadius_unitary_conj`, `qNumericalRadius_unit_mul_left`, `qNumericalRadius_blockOp_offDiag_swap`, `qNumericalRadius_blockOp_exp_smul`, `qNumericalRadius_blockOp_diag_swap`, `qNumericalRadius_mapCLM_bounds`, `qNumericalRadius_blockDiagOp_bounds`, `qNumericalRadius_blockOp_diag_bounds`, `qNumericalRadius_one_dim_counterexample` |
| Section 2 (Lemma 2.5) | `Nakazato.lean` | `nakazatoMatrix`, `exists_mem_unitaryOrbit_nakazatoMatrix`, `qNumericalRange_nakazatoMatrix`, `exists_nakazato_unitary_and_qNumericalRange`, `qNumericalRadius_nakazatoMatrix_real_symm` |
| Section 3 (Theorem 3.1, Remark 3.1, Example 3.2, Remarks 3.3–3.4) | `Tridiagonal.lean` | `sineTransformMatrix`, `sineTransformMatrix_mem_unitary`, `symTridiagOp_unitary_conj`, `qNumericalRadius_symTridiagOp_bounds`, `numericalRadius_symTridiagOp_eq_sup'`, `qNumericalRadius_symTridiagOp_three_bounds`, `example_3_3_bounds`, `qNumericalRadius_symTridiagOp_zero_left_bounds`, `qNumericalRadius_symTridiagOp_zero_right_bounds`, `qNumericalRadius_symTridiagOp_self_bounds`, `qNumericalRadius_symTridiagOp_I_smul_bounds`, `qNumericalRadius_blockOp_symm_bounds`, `numericalRadius_blockOp_symm_eq`, `erratum_remark_3_4_ii_counterexample` |
| Section 3 (Theorems 3.2–3.4 & remarks) | `TridiagonalVariants.lean` | `qNumericalRadius_tridiagOp_rootOfI_bounds`, `numericalRadius_tridiagOp_rootOfI_eq_sup'`, `erratum_theorem_3_6_counterexample`, `qNumericalRadius_tridiagOp_rootsOfUnity_bounds`, `numericalRadius_tridiagOp_rootsOfUnity_eq_sup'`, `revPermMatrix`, `antiTridiagOp_unitary_conj`, `qNumericalRadius_antiTridiagOp_signed_bounds`, `qNumericalRadius_antiTridiagOp_bounds`, `numericalRadius_antiTridiagOp_eq_sup'`, `qNumericalRadius_antiTridiagOp_zero_left_bounds`, `qNumericalRadius_antiTridiagOp_zero_right_bounds`, `qNumericalRadius_antiTridiagOp_self_bounds`, `qNumericalRadius_antiTridiagOp_I_smul_bounds`, `erratum_remark_3_8_ii_counterexample` |
| Section 4 (Theorem 4.1, Corollary 4.1, Example 4.1, Remark 4.2, Example 4.3) | `Circulant.lean` | `fourierRoot`, `fourierMatrix`, `fourierMatrix_mem_unitary`, `fourierMatrix_conj_circulantOp`, `qNumericalRadius_circulantOp_bounds`, `qNumericalRadius_circulantOp_pos_exp_bounds`, `qNumericalRadius_one_circulantOp`, `qNumericalRadius_blockOp_circulant_bounds`, `qNumericalRadius_one_blockOp_circulant`, `example_circulant_two_by_two_qNumericalRange`, `example_circulant_two_by_two_qNumericalRadius`, `example_circulant_two_by_two_bounds`, `qNumericalRadius_blockOp_self_circulant_bounds`, `qNumericalRadius_blockOp_one_all`, `example_blockOp_one_all_bounds` |
| Section 4 (Theorems 4.2, 4.4, 4.5 & Corollaries 4.2–4.4) | `SkewCirculant.lean` | `star_diagPhase_conj_twistedCirculantOp`, `qNumericalRadius_twistedCirculantOp_bounds`, `qNumericalRadius_one_twistedCirculantOp`, `skewCirculantRoot`, `qNumericalRadius_skewCirculantOp_bounds`, `qNumericalRadius_one_skewCirculantOp`, `qNumericalRadius_blockOp_skewCirculant_bounds`, `imagCirculantRoot`, `qNumericalRadius_imagCirculantOp_bounds`, `qNumericalRadius_one_imagCirculantOp`, `qNumericalRadius_blockOp_imagCirculant_bounds`, `imagSkewCirculantRoot`, `qNumericalRadius_imagSkewCirculantOp_bounds`, `qNumericalRadius_one_imagSkewCirculantOp`, `qNumericalRadius_blockOp_imagSkewCirculant_bounds`, `erratum_imagSkewCirculantOp_neg_exponent` |

All declarations above live inside `namespace Papers.arxiv_2501_06995` and are re-exported by `Papers/arxiv_2501_06995.lean`. See `## Formalization Notes` for verified formalization notes and their amended theorems.
