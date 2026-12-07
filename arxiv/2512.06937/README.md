# Continued Fraction Expansions of Complex Numbers, Lagrange's Theorem, and Badly Approximable Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **S. G. Dani and Ojas Sahasrabudhe**, *"Continued fraction expansions of complex numbers, Lagrange's theorem, and badly approximable numbers"*, `arXiv:2512.06937v1` (`Lagrange.tex`).

## Formalization Notes

Formalization notes for S. G. Dani and Ojas Sahasrabudhe, *"Continued fraction expansions of complex numbers, Lagrange's theorem, and badly approximable numbers"*, `arXiv:2512.06937v1` (`Lagrange.tex`).

All numbered theorems, propositions, lemmas, and corollaries in `arXiv:2512.06937v1` hold as stated. Two minor typographical slips in auxiliary formulas—one in an intermediate display inside the proof of Theorem 3.1 and one in Remark 3.8—were noted during formalization and are recorded below together with compiling witnesses over the Gaussian integers $\Gamma = \mathbb{Z}[i]$ (`Papers.arxiv_2512_06937.gaussianIntSubring`) and the corresponding amended formulas.

---

### 1. Remark 3.8 (`Lagrange.tex`, line 469): Circle Radius-Squared Denominator $a^2$ vs. $a$

- **Compiled source location (`arXiv:2512.06937v1`)**: Section 3.3, Remark 3.8 (`Lagrange.tex`, line 469):
  > *"Let $P(z) = a z \bar{z} + b \bar{z} + \bar{b} z + c$ where $a, b, c \in \Gamma$ and $a, c \in \mathbb{R}$ be a Hermitian quadratic polynomial. If $a \neq 0$ then the set of roots of $P$ consists of the circle $|z + \frac{b}{a}|^2 = (|b|^2 - ac)/a$ (note that $(|b|^2 - ac)/a \in \mathbb{Q}$) if the latter is nonnegative (a degenerate circle with a single point if it is zero), and is empty if it is negative."*
- **Note**: Completing the square in $a |z|^2 + b \bar{z} + \bar{b} z + c = 0$ after dividing by $a \in \mathbb{R} \setminus \{0\}$ yields
  $$\left|z + \frac{b}{a}\right|^2 = \frac{|b|^2 - ac}{a^2},$$
  with denominator $a^2$ rather than $a$. When $a < 0$ and $|b|^2 - ac > 0$ (for example, $a = -1$, $b = 0$, $c = 2 \in \mathbb{Z}[i]$, where $P(z) = -|z|^2 + 2$ vanishes on the circle $|z|^2 = 2$, including $z = \sqrt{2} \in \mathbb{C} \setminus \mathbb{Q}(i)$), the printed quantity $(|b|^2 - ac)/a = -2$ is negative even though the root locus is nonempty; similarly, when $|a| > 1$, $(|b|^2 - ac)/a$ differs from the squared radius by a factor of $a$. Notice also that the nonnegativity, vanishing, and negativity trichotomy of $(|b|^2 - ac)/a^2$ depends only on the sign of the numerator $|b|^2 - ac$ because $a^2 > 0$.
- **Lean counterexample under all standing assumptions**: `Papers.arxiv_2512_06937.remark38_denom_gaussianInt_counterexample` in `Papers/arxiv_2512_06937/MatrixTheorem.lean` (see also `Papers.arxiv_2512_06937.hermitianQuadPoly_remark_denom_counterexample` in `Papers/arxiv_2512_06937/SigmaForms.lean`), instantiated on $\Gamma = \mathbb{Z}[i]$ (`Papers.arxiv_2512_06937.gaussianIntSubring`) with $a = -1$, $b = 0$, $c = 2$, and $z = \sqrt{2} \notin \mathbb{Q}(i)$.
- **Amended statements**: `Papers.arxiv_2512_06937.hermitianQuadPoly_eq_zero_iff_of_ne_zero`, `Papers.arxiv_2512_06937.setOf_hermitianQuadPoly_eq_zero_eq_empty_iff`, `Papers.arxiv_2512_06937.setOf_hermitianQuadPoly_eq_zero_eq_singleton_iff`, and `Papers.arxiv_2512_06937.norm_le_of_hermitianQuadPoly_eq_zero` in `Papers/arxiv_2512_06937/SigmaForms.lean`.

---

### 2. Proof of Theorem 3.1 (`Lagrange.tex`, line 392): Quadratic Error Term $|A|\,|\delta_{n-1}|^2$ vs. $|Az|\,|\delta_{n-1}|^2$

- **Compiled source location (`arXiv:2512.06937v1`)**: Section 3.1, proof of Theorem 3.1 (`Lagrange.tex`, line 392):
  > *"Also, $|D_n| = |f(p_{n-1}, q_{n-1})| \leq (|2Az| + |B| + |C|)\,|\delta_{n-1}| + |Az|\,|\delta_{n-1}|^2$, for all $n \geq 0$."*
- **Note**: Comparing with the bound for $|A_n| = |f(p_n, q_n)|$ two lines earlier (`line 390`: $|A_n| \le (|2Az| + |B| + |C|)|\delta_n| + |A|\,|\delta_n|^2$), the quadratic relative-error coefficient in $|f(p_{n-1}, q_{n-1})|$ for $n \ge 1$ is $|A|$ rather than $|Az|$ (and at $n = 0$, $D_0 = f(1, 0) = A$ is a single constant while $\delta_{-1}$ is not defined). When $|z| < 1$, $|Az| < |A|$ can make the printed right-hand side strictly smaller than $|D_n|$: for $\Gamma = \mathbb{Z}[i]$, $\sigma = \mathrm{id}$, $X = \mathrm{diag}(50, -1)$, $z = \sqrt{2}/10 \notin \mathbb{Q}(i)$ (a root of $50 z^2 - 1 = 0$), and a continued fraction expansion over $\mathbb{Z}[i]$ starting with $a_0 = 1$ ($0 < |z - 1| = 1 - \sqrt{2}/10 < 1$), at $n = 1$ one has $|D_1| = |f(1, 1)| = 49$, whereas $(|2Az| + |B| + |C|)|\delta_0| + |Az|\,|\delta_0|^2 < 15\sqrt{2} < 49$. Theorem 3.1 itself is completely unaffected because replacing $|Az|$ with $|A|$ yields the intended uniform bound on neat subsets.
- **Lean counterexample under all standing assumptions**: `Papers.arxiv_2512_06937.finmat_proof_line392_counterexample` in `Papers/arxiv_2512_06937/MatrixTheorem.lean`.
- **Formalized statement**: `Papers.arxiv_2512_06937.norm_sigmaForm_le_of_zero` in `Papers/arxiv_2512_06937/SigmaForms.lean` (used in `Papers.arxiv_2512_06937.norm_sigmaCongr_cfMatrix_le_sigmaCongrEntryBound`, `Papers.arxiv_2512_06937.isBounded_sigmaCongr_cfMatrix_of_isNeatSubset`, and `Papers.arxiv_2512_06937.finite_sigmaCongr_cfMatrix_of_isNeatSubset` in `Papers/arxiv_2512_06937/MatrixTheorem.lean`).

## Source & Attribution

- **Title**: Continued fraction expansions of complex numbers, Lagrange's theorem, and badly approximable numbers
- **Authors**: S. G. Dani and Ojas Sahasrabudhe
- **Copyright**: Copyright © 2025 S. G. Dani and Ojas Sahasrabudhe (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2512.06937 (`arXiv:2512.06937v1`, `Lagrange.tex`, submitted 2025-12-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 without warranties of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2512_06937/*.lean`, together with `README.md`, are an AI-generated formalization adapted from `arXiv:2512.06937v1` by translating and formalizing its mathematical definitions, statements, and proofs in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, proposition, lemma, theorem, corollary, and formalizable remark in `arXiv:2512.06937v1`—along with the cited prerequisite results on norm-Euclidean imaginary quadratic subrings of $\mathbb{C}$, the iterate-norm $\limsup$ bound $\limsup_{n \to \infty} \|z_n\| > 1$ (`[D-lazy]`, Theorem 2.1; `[DN]`, Proposition 3.6), and the partial-quotient criterion for strict denominator monotonicity (`[D-gen]`, Theorem 3.2)—is formalized and proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses.

Two minor typographical slips in intermediate formulas of `Lagrange.tex` (`arXiv:2512.06937v1`)—the coefficient $|Az|$ vs. $|A|$ in the proof display of Theorem 3.1 (`line 392`) and the denominator $a$ vs. $a^2$ in the circle equation of Remark 3.8 (`line 469`)—are documented in `## Formalization Notes` with compiling counterexamples over $\mathbb{Z}[i]$ and amended formulas.

## Module Structure & Section Mapping

| Source section (`Lagrange.tex`) | Lean module | Main results formalized |
|:--- |:--- |:--- |
| §2 opening | `Papers/arxiv_2512_06937/EuclideanSubring.lean` | Discrete Euclidean subrings $\Gamma \le \mathbb{C}$, quotient subfields $K$, covering radius $r_0(\Gamma) < 1$, the five norm-Euclidean orders ($\mathbb{Z}[i]$, $\mathbb{Z}[\sqrt{2}\,i]$, $\mathbb{Z}[\frac{1}{2}(1+\sqrt{3}\,i)]$, $\mathbb{Z}[\frac{1}{2}(1+\sqrt{7}\,i)]$, $\mathbb{Z}[\frac{1}{2}(1+\sqrt{11}\,i)]$), and canonical ring equivalences to `GaussianInt` and `QuadraticAlgebra.EisensteinInt` |
| §2 opening | `Papers/arxiv_2512_06937/EuclideanSubringClassification.lean` | Complete five-ring classification (`isDiscreteEuclideanSubring_iff`), $r_0(\Gamma) < 1$, conjugation closure, integer squared norms, finite closed-ball intersections, nearest lattice points, and density of $K$ in $\mathbb{C}$ |
| §3.4 norm arithmetic | `Papers/arxiv_2512_06937/EuclideanSubringNorms.lean` | `EuclideanDomain Γ`, coprime norm-ratio descent (`exists_mem_normSq_eq_of_coprime_div`), and quadratic non-residue norm obstructions modulo $8, 3, 7, 11$, and $1848$ |
| §2.1–2.2, §3 matrix setup | `Papers/arxiv_2512_06937/ContinuedFraction.lean` | Iteration sequences, general and algorithmic continued fraction expansions, nearest-integer and farthest-within-$r$ algorithms, $\mathcal{Q}$-pairs $(p_n, q_n)$, convergent matrices $g_n \in \mathrm{GL}(2, \Gamma)$, Proposition 2.1, Proposition 2.2 ($\|q_n\| \to \infty$ and $p_n / q_n \to z$), relative errors $\delta_n$, Proposition 2.3, neat subsets, and Corollary 2.4 |
| §2.2 | `Papers/arxiv_2512_06937/NeatSubsets.lean` | Iterate-norm bound $\limsup_{n \to \infty} \|z_n\| > 1$, Proposition 2.5 (existence of infinite neat subsets under $\limsup \|z_n - a_n\| < 1$ or monotone $\|q_n\|$), Remark 2.6 (fundamental-set and nearest-integer criteria), and Proposition 2.7 (strict denominator monotonicity $\|q_{n-1}\| < \|q_n\|$) |
| §3 opening, §3.1 bounds, §3.3 | `Papers/arxiv_2512_06937/SigmaForms.lean` | $\sigma$-symmetric $2 \times 2$ matrices and binary $\sigma$-forms ($\sigma \in \{\mathrm{id}, \mathrm{conj}\}$), matrix $\sigma$-congruence $X_{g,\sigma} = (g^t)^\sigma X g$, quantitative entry bound `Papers.arxiv_2512_06937.sigmaCongrEntryBound`, additive subgroups $\mathrm{M}(2, \Gamma)$ and $\mathrm{M}(2, k^{-1}\Gamma)$, and Hermitian quadratic polynomials with circle/singleton/empty/affine-line zero sets |
| §3.1, §3.2 (Corollary 3.4, converse, Remark 3.6) | `Papers/arxiv_2512_06937/MatrixTheorem.lean` | Nontrivial zeroes of $\sigma$-forms, Theorem 3.1 (boundedness in $\mathrm{M}(2, \mathbb{C})$ and finiteness in $\mathrm{M}(2, k^{-1}\Gamma)$ along neat subsets), Remark 3.2, Lemma 3.3, quadratic surds, Corollary 3.4, converse from eventual periodicity, non-eventually-periodic expansions of $\sqrt{2}$, and Gaussian-integer formalization notes counterexamples |
| §3.2 (Corollary 3.5, Remark 3.7), §3.3 | `Papers/arxiv_2512_06937/LagrangeHermitian.lean` | Corollary 3.5 (infinite repetition of $(z_n, a_n)$, eventual periodicity of algorithmic expansions, and finiteness when $r < 1$ and $\|q_n\|$ is monotone), Remark 3.7 (farthest-within-$r$ periodicity), Corollary 3.9 (convergent-root vs. bounded-partial-quotient dichotomy and explicit $(a, b, c, M)$-bound), and circle-disjointness bridge |
| §3.3, §3.4 | `Papers/arxiv_2512_06937/BadlyApproximableCircles.lean` | Badly approximable and well-approximable complex numbers, Hermitian realization of rational-radius circles $C(\zeta, r)$ over $K$, Remark 3.8 rationality of radius squared and $K$-density on degenerate affine lines, Corollary 3.11 (coprime norm-ratio characterization), Remark 3.12 (modulo $1848$ circle families), Remark 3.13 (circle separation of distinct points), and Corollary 3.14 (total disconnectedness of well-approximable numbers) |
