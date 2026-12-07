# Deformed Bivariate $q$-Appell Polynomials (`arXiv:2505.22500v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ronald Orozco López, *Deformed Bivariate $q$-Appell Polynomials*,
`arXiv:2505.22500v1` (<https://arxiv.org/abs/2505.22500>).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source
`main.tex` of Ronald Orozco López, *Deformed Bivariate $q$-Appell
Polynomials*, `arXiv:2505.22500v1` (<https://arxiv.org/abs/2505.22500>), together with the
compiling counterexamples in `Papers/arxiv-2505.22500/ErrataCounterexamples.lean` (evaluated at
$q = 1 / 2 \in \mathbb{C}$ and $u = 1 / 3 \in \mathbb{C}$, satisfying $\lVert q \rVert < 1$,
$q \ne 0$, $q \ne 1$, $\forall n,\, [n]_q! \ne 0$, and $u \ne 0$) and the corresponding repaired
theorems proved under standard Lean axioms.

---

### 1. Monomial Iterated $q$-Derivative Normalization (`main.tex`, Section 1, line 103)

- **Source (`arXiv:2505.22500v1`, line 103)**: Displays the unnumbered formula
  $$D_q^n x^k = \frac{(q; q)_k}{(q; q)_{k-n}} x^{k-n}.$$
- **Note**: With $[m]_q = \frac{1 - q^m}{1 - q}$ (line 70) and
  $(q; q)_m = \prod_{j=0}^{m-1} (1 - q^{j+1}) = (1 - q)^m [m]_q!$ (lines 150–154), iterating $D_q$
  $k$ times on $x^n$ (matching the index convention $D_q^k x^n$ used in Theorem 10(4) on line 391)
  multiplies by $\frac{[n]_q!}{[n-k]_q!} = (1 - q)^{-k} \frac{(q; q)_n}{(q; q)_{n-k}}$ for
  $k \le n$ and vanishes for $k > n$. Even at $n = k = 1$ and $x = 1$, $D_q(x) = 1$ whereas
  $\frac{(q; q)_1}{(q; q)_0} x^0 = 1 - q$.
- **Counterexample**: `Papers.arxiv_2505_22500.erratum1_monomial_qDeriv_counterexample` (at
  $q = 1 / 2 \in \mathbb{C}$, $k = 1$, $n = 1$, $x = 1$: LHS $= 1 \ne 1 / 2 =$ RHS).
- **Amended statements**: `Papers.arxiv_2505_22500.iterate_polyQDeriv_X_pow`,
  `Papers.arxiv_2505_22500.iterate_polyQDeriv_X_pow_eq_qPochhammer`,
  `Papers.arxiv_2505_22500.iterate_qDeriv_pow`, and
  `Papers.arxiv_2505_22500.iterate_qDeriv_pow_eq_qPochhammer`.

---

### 2. Scaling Expansion Argument $a y$ and Closed Form of $\mathrm{A}_{3,q}(a; u)$ (`main.tex`, Section 2.1, Theorem 8, lines 302, 324–325, 333; Section 4, lines 668, 717, 766)

- **Source (`arXiv:2505.22500v1`, Theorem 8, line 302; line 333; lines 668, 717, 766)**:
  1. Theorem 8 (line 302, and its specializations on lines 668, 717, 766) writes
     $$\mathrm{P}_{n,q}^{(\alpha)}(x, y; u) = \sum_{k=0}^n \binom{n}{k}_q u^{\binom{k}{2}} \mathrm{A}_{k,q}(a; u) y^k \mathrm{P}_{n-k,q}^{(\alpha)}(x, y; u),$$
     with unscaled second argument $y$ in $\mathrm{P}_{n-k,q}^{(\alpha)}(x, y; u)$ on the
     right-hand side.
  2. Line 333 lists the $n = 3$ value of $\mathrm{A}_{n,q}(a; u)$ as
     $$\mathrm{A}_{3,q}(a; u) = 1 - [3]_q u^{-2} a - q [3]_q u^{-2} a^2 (1 - a) - [3]_q u^{-2} a^3.$$
- **Note**:
  1. Line 315 of the proof factors $(\mathcal{A}_q(t))^\alpha \mathrm{e}_q(x t) \mathrm{e}_q(y t, u)
     = \frac{\mathrm{e}_q(y t, u)}{\mathrm{e}_q(a y t, u)} \cdot (\mathcal{A}_q(t))^\alpha
     \mathrm{e}_q(x t) \mathrm{e}_q(a y t, u)$, whose second factor generates
     $\mathrm{P}_{n-k,q}^{(\alpha)}(x, a y; u)$ rather than $\mathrm{P}_{n-k,q}^{(\alpha)}(x, y; u)$
     (and requires $u \ne 0$ whenever negative powers of $u$ appear in the recursion on line 310).
  2. Solving the recursion $\sum_{k=0}^3 \binom{3}{k}_q u^{k(k-3)} a^k \mathrm{A}_{3-k,q}(a; u) = 1$
     (line 310) yields
     $$\mathrm{A}_{3,q}(a; u) = 1 - [3]_q u^{-2} a + [3]_q ([2]_q u^{-3} - u^{-2}) a^2 + \bigl(([3]_q - [3]_q [2]_q) u^{-3} - 1\bigr) a^3.$$
     At $u = 1$ and $a = 1$, $\mathrm{A}_{3,q}(1; 1) = (1; q)_3 = 0$ (matching line 335), whereas
     the expression printed on line 333 evaluates to $1 - 2 [3]_q \ne 0$ at $q = 1 / 2$.
- **Counterexamples**: `Papers.arxiv_2505_22500.erratum2a_seqA_scaling_unscaled_counterexample`
  and `Papers.arxiv_2505_22500.erratum2b_seqA_three_printed_counterexample`.
- **Amended statements**: `Papers.arxiv_2505_22500.deformedBivariateQAppell_eq_sum_seqA`,
  `Papers.arxiv_2505_22500.seqA_three_nat`,
  `Papers.arxiv_2505_22500.deformedBivariateQBernoulli_eq_sum_seqA`,
  `Papers.arxiv_2505_22500.deformedBivariateQEuler_eq_sum_seqA`, and
  `Papers.arxiv_2505_22500.deformedBivariateQGenocchi_eq_sum_seqA`.

---

### 3. Order-Addition Deformation Parameter $v$ vs. $u$ (`main.tex`, Section 2.1, Theorem 9, lines 341, 347; Section 4, lines 688, 737, 786)

- **Source (`arXiv:2505.22500v1`, Theorem 9, line 341; lines 688, 737, 786)**: Prints
  $$\mathrm{P}_{n,q}^{(\alpha + \beta)}(x, y; u) = \sum_{k=0}^n \binom{n}{k}_q \mathrm{P}_{k,q}^{(\alpha)}(x) \mathrm{P}_{n-k,q}^{(\beta)}(y; v)$$
  (and similarly with $v$ on lines 688, 737, and 786).
- **Note**: The symbol $v$ does not appear on the left-hand side; factoring
  $(\mathcal{A}_q(t))^{\alpha+\beta} \mathrm{e}_q(t x) \mathrm{e}_q(t y, u) =
  \bigl((\mathcal{A}_q(t))^\alpha \mathrm{e}_q(t x)\bigr)
  \bigl((\mathcal{A}_q(t))^\beta \mathrm{e}_q(t y, u)\bigr)$ (as on line 348 of the proof) requires
  $v = u$.
- **Counterexample**: `Papers.arxiv_2505_22500.erratum3_order_add_mismatched_param_counterexample`
  (on $\mathrm{E}_{2, 1/2}^{(1+1)}(0, 1; 1/3)$ with $v = 1 / 2 \ne 1 / 3 = u$).
- **Amended statements**: `Papers.arxiv_2505_22500.deformedBivariateQAppell_add_order`,
  `Papers.arxiv_2505_22500.deformedBivariateQAppellOrder_add`,
  `Papers.arxiv_2505_22500.deformedBivariateQBernoulli_add`,
  `Papers.arxiv_2505_22500.deformedBivariateQEuler_add`, and
  `Papers.arxiv_2505_22500.deformedBivariateQGenocchi_add`.

---

### 4. Generating-Function Characterization Factor $\mathrm{e}_q(t x, u)$ (`main.tex`, Section 2.2, Theorem 10(3), line 383)

- **Source (`arXiv:2505.22500v1`, Theorem 10(3), line 383)**: Item 3 of Theorem 10 states
  that $\{\mathrm{P}_{n,q}(x; u)\}_{n=0}^\infty$ is a sequence of $u$-deformed $q$-Appell
  polynomials if and only if it is generated by
  $$(\mathcal{A}_q(t))^\alpha \mathrm{e}_q(t x) = \sum_{n=0}^\infty \mathrm{P}_{n,q}^{(\alpha)}(x; u) \frac{t^n}{[n]_q!}.$$
- **Note**: Using the undeformed exponential $\mathrm{e}_q(t x)$ characterizes undeformed
  ($u = 1$) $q$-Appell sequences; for $u \ne 1$, lines 413 and 417 of the proof use the deformed
  exponential $\mathrm{e}_q(x t, u)$. (In addition, line 404 of the proof substitutes
  $x \mapsto u^{-1} x$, which assumes $u \ne 0$, whereas the equivalence of items (1)–(4) holds for
  all $u$—including $u = 0$—over any infinite field with $\forall n,\, [n]_q! \ne 0$.)
- **Counterexample**: `Papers.arxiv_2505_22500.erratum4_charac_undeformed_qExp_counterexample`
  (showing that $\mathrm{E}_{n, 1/2}^{(1)}(X; 1/3)$ satisfies `IsDeformedQAppellSeq`, yet no series
  $B \in \mathbb{C}\llbracket t \rrbracket$ generates it against $\mathrm{e}_{1/2}(t x)$).
- **Amended statements**: `Papers.arxiv_2505_22500.isDeformedQAppellSeq_iff_exists_qEGF`,
  `Papers.arxiv_2505_22500.deformedQAppellSeq_tfae`, and
  `Papers.arxiv_2505_22500.isDeformedQAppellSeq_monic_iff_psComplexPow`.

---

### 5. Deformed Umbral Multiplication $*_u$ and Group Identity in $\mathfrak{A}(q; u)$ (`main.tex`, Section 2.3, lines 439, 446, 456–492)

- **Source (`arXiv:2505.22500v1`, Section 2.3, lines 439, 446, and Theorem 12)**:
  Defines $(f * g)_n(x) = \sum_{k=0}^n f(n, k) g_k(x)$ for $f_n(x) = \sum_{k=0}^n f(n, k) x^k$
  (line 439), states that $I = \{x^n\}$ belongs to $\mathfrak{A}(q; u)$ with determining function
  $1$ (line 446), and states in Theorem 12 and Corollary 3 (lines 456–492) that
  $(\mathfrak{A}(q; u), *)$ is a commutative group in which $f * g$ has determining series
  $\mathcal{A}_q(t) \mathcal{B}_q(t)$.
- **Note**: For $u \ne 1$:
  1. The monomial sequence $\{x^n\}$ does not satisfy $D_q P_n(x) = [n]_q P_{n-1}(u x)$ (at $n = 2$,
     $D_q(x^2) = [2]_q x \ne [2]_q u x$); the sequence with determining series $1$ is
     `deformedAppellId u` $= \{u^{\binom{n}{2}} x^n\}$.
  2. In the proof of Theorem 12, line 468 writes $f(n, k) = \binom{n}{k}_q u^{\binom{k}{2}} a_{n-k}^{(\alpha)}$
     (printed there with exponent $\binom{n-k}{2}$ on the second sum), while line 476 omits the
     $u$-power when forming $\sum_{k=0}^n \binom{n}{k}_q a_{n-k}^{(\alpha)} \mathrm{Q}_{k,q}^{(\beta)}(x; u)$.
     Consequently, $\mathfrak{A}(q; u)$ is not closed under the unweighted umbral product
     `umbralMul` when $u \ne 1$. Weighting the $k$-th coefficient by $u^{-\binom{k}{2}}$ for
     $u \ne 0$, i.e. $(f *_u g)_n(x) = \sum_{k=0}^n u^{-\binom{k}{2}} f(n, k) g_k(x)$
     (`deformedUmbralMul u`, which coincides with `umbralMul` at $u = 1$), restores exact
     agreement with line 476 and makes $(\mathfrak{A}(q; u), *_u)$ an abelian group with identity
     $\{u^{\binom{n}{2}} x^n\}$ isomorphic to $(K\llbracket t \rrbracket)^\times$.
- **Counterexamples**:
  `Papers.arxiv_2505_22500.erratum5a_monomial_not_deformedQAppell_counterexample` and
  `Papers.arxiv_2505_22500.erratum5b_undeformed_umbralMul_not_closed_counterexample`.
- **Amended statements**: `Papers.arxiv_2505_22500.isDeformedQAppellSeq_deformedAppellId`,
  `Papers.arxiv_2505_22500.isDeformedQAppellSeq_deformedUmbralMul`,
  `Papers.arxiv_2505_22500.hasDeterminingSeries_deformedUmbralMul`,
  `Papers.arxiv_2505_22500.determiningSeriesMulEquiv`,
  `Papers.arxiv_2505_22500.deformedUmbralMul_two_of_three`, and
  `Papers.arxiv_2505_22500.deformedUmbralMul_one`.

---

### 6. Quasi-$q$-Appell Partial $q$-Derivative and Comparison Identities (`main.tex`, Section 3, lines 524, 530, 531)

- **Source (`arXiv:2505.22500v1`, Section 3, lines 524, 530, 531)**: Prints
  1. $D_{q,x} \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u) = [n]_q y \mathrm{Q}_{n-1,q}^{(\alpha)}(x, y, z; u)$ (line 524),
  2. $\mathrm{P}_{n,q}^{(\alpha)}(x; u) = u^{\binom{n}{2}} \mathrm{Q}_{n,q}^{(\alpha)}(x, u^{1-2n}; u)$ (line 530),
  3. $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u) = \mathrm{Q}_{n,q}^{(\alpha)}(x, 1, y; u)$ (line 531).
- **Note**:
  1. Differentiating $\mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u) = \sum_{k=0}^n \binom{n}{k}_q
     \mathrm{P}_{k,q}^{(\alpha)}(x; u) y^k z^{n-k}$ with respect to $x$ uses
     $D_{q,x} \mathrm{P}_{k,q}^{(\alpha)}(x; u) = [k]_q \mathrm{P}_{k-1,q}^{(\alpha)}(u x; u)$,
     giving $[n]_q y \mathrm{Q}_{n-1,q}^{(\alpha)}(u x, y, z; u)$.
  2. By $\binom{n-k}{2} = \binom{n}{2} + \binom{k}{2} + k(1 - n)$ (line 147),
     $u^{\binom{n}{2}} \mathrm{Q}_{n,q}^{(\alpha)}(x, u^{1-n}; u) = \mathrm{P}_{n,q}^{(\alpha)}(x; u)$
     for $u \ne 0$, with exponent $1 - n$ rather than $1 - 2 n$.
  3. Comparing $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u) = \sum_{k=0}^n \binom{n}{k}_q
     \mathrm{P}_{k,q}^{(\alpha)}(y; u) x^{n-k}$ (line 206) with Definition 4 Eq. (34)
     (line 514) interchanges $x$ and $y$, giving
     $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u) = \mathrm{Q}_{n,q}^{(\alpha)}(y, 1, x; u)$.
- **Counterexamples**: `Papers.arxiv_2505_22500.erratum6a_trivariate_qDeriv_x_counterexample`,
  `Papers.arxiv_2505_22500.erratum6b_quasi_exponent_counterexample`, and
  `Papers.arxiv_2505_22500.erratum6c_quasi_bivariate_swap_counterexample`.
- **Amended statements**: `Papers.arxiv_2505_22500.qDeriv_trivariateQuasiQAppell_x`,
  `Papers.arxiv_2505_22500.deformedQAppellPoly_eq_homogQuasiQAppell`, and
  `Papers.arxiv_2505_22500.deformedBivariateQAppell_eq_trivariateQuasiQAppell`.

---

### 7. Trivariate Generating Function Factor and Mehler's Formula Argument (`main.tex`, Section 3, Theorems 14 & 16, lines 550, 560, 583, 587, 612)

- **Source (`arXiv:2505.22500v1`, Section 3, lines 550, 560, 583, 587, 612)**:
  1. Theorem 14 (lines 550 and 560) writes
     $\sum_{n=0}^\infty \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u) \frac{t^n}{[n]_q!} =
     \mathrm{e}_q(z t) \mathcal{A}_q^\alpha(y t) \mathrm{e}_q(x y t s, u)$ with an unbound symbol $s$.
  2. Theorem 16 (Mehler's formula, lines 583 and 612) writes the final factor as
     $\mathrm{e}_q(q^i u^k y w z t, u)$ (with $z$ instead of $x$), and line 587 writes
     $\mathcal{A}_{q,k}^\beta(t) = \sum_{n=0}^\infty a_{n+k}^{(\alpha)} \frac{t^n}{[n]_q!}$.
- **Note**:
  1. Line 559 evaluates $\mathrm{e}_q(z t) \sum_{k=0}^\infty \mathrm{P}_{k,q}^{(\alpha)}(x; u)
     \frac{(t y)^k}{[k]_q!}$, which equals $\mathrm{e}_q(z t) \mathcal{A}_q^\alpha(y t)
     \mathrm{e}_q(x y t, u)$ without $s$.
  2. In the proof of Theorem 16, line 611 has $\mathrm{e}_q(q^i u^{k-i} y w x t, u)$; reindexing
     $k \mapsto k + i$ yields $\mathrm{e}_q(q^i u^k y w x t, u)$ (with $x$, not $z$), and each
     shifted series $\mathcal{A}_{q,k}^\gamma(t)$ uses the coefficients $a_{n+k}^{(\gamma)}$ of its
     own order $\gamma \in \{\alpha, \beta\}$.
- **Counterexamples**:
  `Papers.arxiv_2505_22500.erratum7a_trivariate_gf_extraneous_s_counterexample` and
  `Papers.arxiv_2505_22500.erratum7b_mehler_printed_z_counterexample`.
- **Amended statements**: `Papers.arxiv_2505_22500.qEGF_trivariateQuasiQAppell`,
  `Papers.arxiv_2505_22500.qEGF_trivariateQuasiQAppellOrder`,
  `Papers.arxiv_2505_22500.mehler_formula`, and
  `Papers.arxiv_2505_22500.mehler_formula_order`.

---

### 8. $q$-Genocchi Non-Invertibility at $t = 0$ and Negative-Order Convolution (`main.tex`, Section 4.3, lines 746, 754, 758, 762, 771)

- **Source (`arXiv:2505.22500v1`, Section 4.3, lines 746–772)**: Defines $\mathrm{G}_{n,q}^{(\alpha)}$
  and $\mathrm{G}_{n,q}^{(\alpha)}(x, y; u)$ for all $\alpha \in \mathbb{C}$ via
  $\bigl(\frac{2 t}{\mathrm{e}_q(t) + 1}\bigr)^\alpha$ in $\mathbb{C}\llbracket t \rrbracket$ and
  states on line 771 that for $n \ge 0$,
  $$\mathrm{R}_n(x, y; u \mid q) = \sum_{k=0}^n \binom{n}{k}_q \mathrm{G}_{k,q}^{(\alpha)}(x) \mathrm{G}_{n-k,q}^{(-\alpha)}(y; u).$$
- **Note**: Because $\mathcal{G}_q(t) = \frac{2 t}{\mathrm{e}_q(t) + 1} = t \mathcal{E}_q(t)$
  has constant term $0$ at $t = 0$, it is not a unit in $\mathbb{C}\llbracket t \rrbracket$, so
  negative powers $\mathcal{G}_q(t)^{-\alpha}$ have a pole of order $\alpha$ at $t = 0$ rather than
  defining a Taylor series in $\mathbb{C}\llbracket t \rrbracket$. Consequently, the formal power
  series $\mathcal{G}_q(t)^m$ is defined for non-negative integer orders $m \in \mathbb{N}$, where
  $\mathrm{G}_{k,q}^{(m)} = 0$ for all $k < m$; in particular, at $n = 0$ and $m = 1$,
  $\mathrm{R}_0(x, y; u \mid q) = 1$ whereas $\binom{0}{0}_q \mathrm{G}_{0,q}^{(1)}(x) H_0(y) = 0$
  for any polynomial sequence $H$. Multiplying $\mathcal{G}_q(t)^m = t^m \mathcal{E}_q(t)^m$ by
  $\mathcal{E}_q(t)^{-m}$ yields the exact identity for $m \le n$:
  $$\sum_{k=0}^n \binom{n}{k}_q \mathrm{G}_{k,q}^{(m)}(x) \mathrm{E}_{n-k,q}^{(-m)}(y; u) = \frac{[n]_q!}{[n-m]_q!} \mathrm{R}_{n-m}(x, y; u \mid q).$$
- **Counterexample**:
  `Papers.arxiv_2505_22500.erratum8_genocchi_not_unit_and_zero_deg_counterexample`.
- **Amended statements**: `Papers.arxiv_2505_22500.qEGF_qGenocchiNum`,
  `Papers.arxiv_2505_22500.qEGF_deformedQGenocchiPoly`,
  `Papers.arxiv_2505_22500.qEGF_deformedBivariateQGenocchi`, and
  `Papers.arxiv_2505_22500.sum_qGenocchiPoly_deformedQEulerPoly_neg`.

## Source & Attribution

- **Title**: *Deformed Bivariate $q$-Appell Polynomials*
- **Author(s)**: Ronald Orozco López
- **Copyright**: Copyright © 2025 Ronald Orozco López (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2505.22500> (`arXiv:2505.22500`, version `arXiv:2505.22500v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Sections covered**: Sections 1, 2.1, 2.2, 2.3, 3, 4.1, 4.2, and 4.3 of `arXiv:2505.22500v1`
  (all definitions, theorems, corollaries, operator identities, Mehler and Rogers formulas, and
  Bernoulli/Euler/Genocchi specializations).
- **Namespace**: Every declaration resides in `namespace Papers.arxiv_2505_22500` and is exported
  through `Papers/arxiv-2505.22500.lean`.
- **Shared mathematical carriers**: Built on `QAnalogue.qInt`, `QAnalogue.qFactorial`,
  `QAnalogue.qBinom`, `QAnalogue.polyQDeriv`, `TauCeti.qPochhammer`, `QCalculus.qDeriv`,
  `QCalculus.littleQExp`, `QCalculus.bigQExp` (`PaperLib.Analysis.QCalculus.QExponential`),
  `Polynomial`, `PowerSeries`, `PowerSeries.exp`, `PowerSeries.logOf`, `(PowerSeries K)ˣ`, and
  `MvPowerSeries (Fin 2) K`.
- **Formalization notes & repairs**: Eight statement discrepancies in `arXiv:2505.22500v1` (such as missing
  $(1 - q)^{-k}$ or $u$-scaling factors, swapped variables, the $u$-weighted umbral product $*_u$
  for $u \ne 1$, and non-invertibility of the $q$-Genocchi base series at $t = 0$) are documented
  in `## Formalization Notes` with compiling counterexamples at $q = 1 / 2 \in \mathbb{C}$,
  $u = 1 / 3 \in \mathbb{C}$ in `Papers/arxiv-2505.22500/ErrataCounterexamples.lean`.

## Module Mapping

| Source section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1 (lines 69–160) | `Papers/arxiv-2505.22500/DeformedQExp.lean` | Analytic $u$-deformed $q$-exponential `deformedQExp`, Exton (`extonQExp`) and Rogers–Ramanujan (`rogersRamanujanFun`) specializations, summability bounds, iterated Jackson $q$-derivatives, and the $q$-Leibniz rule (`iterated_qDeriv_mul`). |
| Sections 1–3 formal $q$-series | `Papers/arxiv-2505.22500/FormalQSeries.lean` | Iterated monomial formulas for `QAnalogue.polyQDeriv` on `Polynomial R` and `QCalculus.qDeriv`, formal $q$-EGF `qEGF` / `seqOfQEGF`, `deformedQExpSeries`, `psQDeriv`, formal $q$-Leibniz rule (`iterate_psQDeriv_mul`), and `psQPochhammer` shift identities. |
| Section 2.1, Defs. 1–2, Thms. 1–5, seq. Thm. 9 & Cors. 1–2 (lines 166–265, 338–368) | `Papers/arxiv-2505.22500/Bivariate.lean` | `deformedQAppellPoly`, `qAppellPoly`, `deformedHomogPoly`, `deformedBivariateQAppell`, operator $\mathrm{T}(y D_q \mid u)$ (`deformedHomogOp`, `psDeformedHomogOp`), generating series, bivariate expansions, and sequence-level order convolution. |
| Section 2.1, Thms. 6–7, complex-order Thm. 9 & Cors. 1–2 (lines 267–298, 338–368) | `Papers/arxiv-2505.22500/OrderIdentities.lean` | Formal complex powers `psUnitPow` and `psComplexPow` ($\mathcal{A}(t)^\alpha$ for $\alpha \in \mathbb{C}$), `deformedBivariateQAppellOrder`, complex-order addition/doubling/negation identities, and partial & iterated Jackson $q$-derivatives. |
| Section 2.1, Thm. 8 (lines 300–336) | `Papers/arxiv-2505.22500/SeqA.lean` | Auxiliary sequence `seqA` ($\mathrm{A}_{n,q}(a; u)$), defining recursion `sum_seqA_rec`, closed forms for $n \le 3$, scaling expansion `deformedBivariateQAppell_eq_sum_seqA`, and $q$-Pochhammer specializations `seqA_one_param` and `seqA_self_param`. |
| Sections 2.2–2.3, Thms. 10–12 & Cor. 3 (lines 371–492) | `Papers/arxiv-2505.22500/AlgebraicStructure.lean` | `IsDeformedQAppellSeq`, 4-way equivalence `deformedQAppellSeq_tfae`, addition closure, $u$-deformed umbral product `deformedUmbralMul`, `CommGroup (DeformedQAppellElem K q u)`, isomorphism `determiningSeriesMulEquiv` with `(PowerSeries K)ˣ`, and `deformedUmbralMul_two_of_three`. |
| Section 3, Defs. 3–4, Thms. 13–15 (lines 494–578) | `Papers/arxiv-2505.22500/Operators.lean` | `psFormalSumX`, `homogQuasiQAppell`, `trivariateQuasiQAppell`, deformed $q$-Appell operators (`deformedQAppellOp`, `deformedBivariateQAppellOp`, `psDeformedBivariateQAppellOpZ`), all 5 partial $q$-derivatives, non-Appell witnesses, comparison relations, and generating series. |
| Section 3, Thms. 16–17 (lines 580–636) | `Papers/arxiv-2505.22500/MehlerRogers.lean` | Shifted $q$-EGF `shiftedQEGF` / `shiftedQEGFOrder`, Mehler's formula (`mehler_formula`, `mehler_formula_order`), bivariate formal $q$-EGF `mvQEGF2` on `MvPowerSeries (Fin 2) K`, and the Rogers formula (`rogers_formula`, `rogers_formula_order`). |
| Section 4.1–4.3 (lines 642–789) | `Papers/arxiv-2505.22500/Examples.lean` | $u$-deformed $q$-Bernoulli (`qBernoulliNum`, `deformedBivariateQBernoulli`), $q$-Euler (`qEulerNum`, `deformedBivariateQEuler`), and $q$-Genocchi (`qGenocchiNum`, `deformedBivariateQGenocchi`) families, all displayed identities, and intended-domain witnesses (`intended_domain_nonvacuity_one_half_one_third`). |
| Compiled-source counterexamples | `Papers/arxiv-2505.22500/ErrataCounterexamples.lean` | Concrete disproofs on genuine carriers ($q = 1 / 2 \in \mathbb{C}$, $u = 1 / 3 \in \mathbb{C}$) for each item in `## Formalization Notes`. |
