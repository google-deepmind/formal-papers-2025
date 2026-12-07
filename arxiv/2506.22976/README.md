# Homogeneous Linear Calculus of Order 1 and a $\lambda$-Taylor Formula

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ronald Orozco López, *"Homogeneous Linear Calculus of Order 1 and a
$\lambda$-Taylor Formula"* (`arXiv:2506.22976v1`).

## Formalization Notes

The notes below record the mathematical statement discrepancies identified while formalizing
Ronald Orozco López, *"Homogeneous Linear Calculus of Order 1 and a $\lambda$-Taylor Formula"*
(`arXiv:2506.22976v1`, compiled source `main.tex`), together with
the compiling Lean 4 counterexamples and amended theorems in `Papers/arxiv_2506_22976/`.

---

### 1. Section 4, Theorem 3 (Eq. (27)): Poles and Global Punctured-Domain Obstruction

* **Source statement (`arXiv:2506.22976v1`, Section 4, Theorem 3, Eq. (27))**:
  For $\lambda > 1$, the solution of the second proportional functional equation
  $$a f(x) = x f(x) - x f(\lambda x), \qquad f(\infty) = 1$$
  is stated unconditionally as $f(x) = (a/x; \lambda^{-1})_\infty^{-1} = \mathrm{e}_{1/\lambda}(a/x)$
  without restricting $x$ away from the poles $x = a / \lambda^k$ ($k \in \mathbb{N}$) or the series
  convergence disk $\lvert x \rvert > \lvert a \rvert$.
* **Note**:
  1. The series $\mathrm{e}_{1/\lambda}(a/x) = \sum_{n=0}^\infty \frac{(a/x)^n}{(\lambda^{-1}; \lambda^{-1})_n}$
     converges only for $\lvert a / x \rvert < 1$ ($\lvert x \rvert > \lvert a \rvert$), and the infinite
     product $(a/x; \lambda^{-1})_\infty = \prod_{k=0}^\infty (1 - a / (\lambda^k x))$ vanishes at
     $x = a / \lambda^k$ ($k \in \mathbb{N}$).
  2. When $a \ne 0$ and $\lVert \lambda \rVert > 1$, no total function $f$ on the punctured space
     $\mathbb{k} \setminus \{0\}$ with $f(x) \to 1$ as $x \to \infty$ can satisfy
     $a f(x) = x f(x) - x f(\lambda x)$ for all $x \ne 0$: setting $x = a$ gives $a f(\lambda a) = 0$,
     and induction gives $f(\lambda^{n+1} a) = 0$ for all $n \in \mathbb{N}$, contradicting
     $\lim_{n \to \infty} f(\lambda^{n+1} a) = 1$.
* **Lean counterexamples (`Papers/arxiv_2506_22976/ProportionalEquations.lean`)**:
  * `Papers.arxiv_2506_22976.not_exists_punctured_sol_proportional_eq_second` (over any normed
    field `𝕜` with $1 < \lVert \lambda \rVert$ and $a \ne 0$).
  * `Papers.arxiv_2506_22976.not_exists_punctured_sol_proportional_eq_second_real` (over $\mathbb{R}$
    with $1 < \lambda$ and $a > 0$).
* **Amended formalization (`Papers/arxiv_2506_22976/ProportionalEquations.lean`)**:
  Restricting the domain to $\lVert a \rVert < \lVert x \rVert$ (or $\lvert a \rvert < x$ on $\mathbb{R}$)
  yields existence and uniqueness in `qExpFirst_inv_eq_inv_qPochhammerInf`,
  `inv_qPochhammerInf_satisfies_proportional_eq_second`,
  `qExpFirst_inv_satisfies_proportional_eq_second`, `unique_sol_proportional_eq_second`, and
  `unique_sol_proportional_eq_second_real`.

---

### 2. Section 7, Eq. (42): Sign of the Exponent in $(a - a)_\lambda^{\pm i}$

* **Source statement (`arXiv:2506.22976v1`, Section 7, Eq. (42))**:
  Eq. (42) writes
  $$(a - a)_\lambda^i = \frac{1}{(\lambda; \lambda)_i}.$$
* **Note**:
  For positive integers $i \ge 1$ and $a \ne 0$, the product
  $(a - a)_\lambda^i = \prod_{k=0}^{i-1} \left(1 - \frac{a}{\lambda^k a}\right)$
  contains the $k = 0$ factor $1 - a / a = 0$ and therefore vanishes (`lambdaSubPow_self_succ`).
  The reciprocal $q$-Pochhammer identity is applied in the proof of Theorem 4 (Eq. (49)) to
  $(a - a)_\lambda^{k - i}$ with $k \le i$ (non-positive exponent $k - i = -(i - k) \le 0$), where
  $$(a - a)_\lambda^{-i} = \frac{1}{(\lambda^{-i} a - a)_\lambda^i} = \frac{1}{(\lambda; \lambda)_i}$$
  by Eq. (41).
* **Lean counterexample (`Papers/arxiv_2506_22976/LambdaTaylor.lean`)**:
  * `Papers.arxiv_2506_22976.lambdaSubPow_self_counterexample`: at $i = 1$, $a = 1$, $\lambda = 2$
    on $\mathbb{R}$, $(1 - 1)_2^1 = 0 \ne -1 = (2; 2)_1^{-1}$.
* **Amended formalization (`Papers/arxiv_2506_22976/LambdaTaylor.lean`)**:
  * `lambdaSubPow_self_succ`: $(a - a)_\lambda^{m + 1} = 0$ for $a \ne 0$ and $m \in \mathbb{N}$.
  * `lambdaSubZPow_self_neg` and `lambdaSubZPow_self_sub`: $(a - a)_\lambda^{-i} = (\lambda; \lambda)_i^{-1}$
    and $(a - a)_\lambda^{k - i} = (\lambda; \lambda)_{i - k}^{-1}$ for $k \le i$, $\lambda \ne 0$,
    and $a \ne 0$.

---

### 3. Section 7, Theorem 4 (Eqs. (43), (45), and (50)): Coefficient $c_0$ Notation and Missing $i = 0$ Term in $c_n$

* **Source statement (`arXiv:2506.22976v1`, Section 7, Theorem 4)**:
  For $F(x) = P(x^{-1})$ with $P$ a polynomial of degree $n$ and $a \ne 0$, Theorem 4 (Eq. (43),
  rewritten as Eq. (45) in the proof) writes
  $$F(x) = \sum_{k=0}^n c_k (x - a)_\lambda^k$$
  with $c_0 = f(x)$ and, for $n \ge 2$,
  $$c_n = \frac{\lambda^{\binom{n+1}{2}} (\widehat{\mathrm{I}}_\lambda^n f)(a)}{a^n (\lambda; \lambda)_n} - \sum_{i=1}^{n-1} \frac{c_i}{(\lambda; \lambda)_{n - i}}.$$
* **Note**:
  1. Theorem 4 uses the symbol $f$ for both the polynomial $P(x)$ and the expanded function
     $F(x) = P(x^{-1})$ to which $\widehat{\mathrm{I}}_\lambda^k$ is applied, and prints
     $c_0 = f(x)$ in place of $c_0 = F(a)$ (the center evaluation used in the proof and in the
     first row of the linear system Eq. (50)).
  2. In the forward-substitution formula for $c_n$, the subtracted sum starts at
     $i = 1$ rather than $i = 0$, omitting the first-column term $c_0 / (\lambda; \lambda)_n$ of the
     triangular system Eq. (50). In addition, $(\lambda; \lambda)_n \ne 0$
     is required so the denominators $(\lambda; \lambda)_k$ do not vanish (e.g. at roots of unity).
* **Lean counterexample (`Papers/arxiv_2506_22976/LambdaTaylor.lean`)**:
  * `Papers.arxiv_2506_22976.lambdaTaylor_erratum_counterexample`: for $n = 2$, $F(x) = 1$
    (degree-$0$ polynomial $P = 1$), $a = 1$, $\lambda = 2$, and $x = 3$ on $\mathbb{R}$, omitting
    $i = 0$ gives $c_0 = 1$, $c_1 = 0$, and $c_{2,\mathrm{bad}} = 1/3$ instead of $c_2 = 0$, yielding
    $\sum_{k=0}^2 c_{k,\mathrm{bad}} (3 - 1)_2^k = 32/27 \ne 1 = F(3)$.
* **Amended formalization (`Papers/arxiv_2506_22976/LambdaTaylor.lean`)**:
  * `lambdaTaylorCoeff` defines $c_0 = F(a)$ and includes the full sum
    $\sum_{i=0}^m c_i / (\lambda; \lambda)_{m+1-i}$.
  * `iterate_lambdaIntegral_lambdaTaylor_system`, `lambdaTaylorCoeff_eq_of_expansion`,
    `lambdaTaylor_expansion`, `lambdaTaylor_expansion_inv`, and `lambdaTaylor_expansion_real` prove
    the triangular system, coefficient recovery, and exact polynomial expansion under
    $(\lambda; \lambda)_n \ne 0$.

---

### 4. Section 7, Theorem 7 (Eq. (52)): Spurious $(-1)^k$ Sign Factor in $(x - b)_\lambda^n$ Connection Formula

* **Source statement (`arXiv:2506.22976v1`, Section 7, Theorem 7, Eq. (52))**:
  Theorem 7 states
  $$(x - b)_\lambda^n = \sum_{k=0}^n \binom{n}{k}_\lambda (-1)^k \lambda^{2\binom{k}{2}} (\lambda^{1-n} b / a)^k (a - b)_\lambda^{n-k} (x - a)_\lambda^k.$$
* **Note**:
  In the proof of Theorem 7 (Eq. (53)), the $q$-binomial expansion of $(x - b)_\lambda^n = (b / x; \lambda^{-1})_n$
  via Eq. (4) omitted the factor $(-1)^k$ from $(w; q)_n = \sum_{k=0}^n \binom{n}{k}_q q^{\binom{k}{2}} (-1)^k w^k$.
  Combining that $(-1)^i$ with the $(-1)^k$ from Theorem 6 gives
  $(-1)^{i+k} = (-1)^{j + 2k} = (-1)^j$ (where $i = j + k$), which supplies the exact alternating
  sign $(-1)^j$ needed to reconstruct $(a - b)_\lambda^{n-k}$ without any remaining factor of $(-1)^k$.
* **Lean counterexample (`Papers/arxiv_2506_22976/LambdaTaylor.lean`)**:
  * `Papers.arxiv_2506_22976.lambdaSubPow_connection_counterexample`: at $n = 1$, $x = 3$, $a = 1$,
    $b = 1$, $\lambda = 2$ on $\mathbb{R}$, $(3 - 1)_2^1 = 2/3$, whereas the sum with $(-1)^k$
    evaluates to $-2/3$.
* **Amended formalization (`Papers/arxiv_2506_22976/LambdaTaylor.lean`)**:
  * `lambdaSubPow_connection` proves the exact base-change formula without $(-1)^k$.

---

### 5. Section 7, Eq. (56): Retained $\binom{n}{k}_\lambda$ Prefactor and $\lambda^2 a^{-1}$ Argument in the Stieltjes--Wigert Connection Formula

* **Source statement (`arXiv:2506.22976v1`, Section 7, Eq. (56))**:
  For the Stieltjes--Wigert polynomials $\mathrm{S}_n(x \mid \lambda) = \frac{1}{(\lambda; \lambda)_n} \sum_{k=0}^n \binom{n}{k}_\lambda \lambda^{k^2} x^k$ (Eq. (6)), Eq. (56) states
  $$\mathrm{S}_n(x^{-1} \mid \lambda) = \sum_{k=0}^n \binom{n}{k}_\lambda (-1)^k \lambda^{\frac{k(3k-1)}{2}} a^{-k} \mathrm{S}_{n-k}(\lambda^2 a^{-1} \mid \lambda) (x - a)_\lambda^k.$$
* **Note**:
  Substituting $c_i = \frac{1}{(\lambda; \lambda)_n} \binom{n}{i}_\lambda \lambda^{i^2}$ into
  Theorem 6 and reindexing $i = j + k$ produces two differences from Eq. (56):
  1. Using $\binom{n}{j+k}_\lambda \binom{j+k}{k}_\lambda = \binom{n}{k}_\lambda \binom{n-k}{j}_\lambda$
     and $\frac{1}{(\lambda; \lambda)_n} \binom{n}{k}_\lambda = \frac{1}{(\lambda; \lambda)_k} \cdot \frac{1}{(\lambda; \lambda)_{n-k}}$,
     the factor $\frac{1}{(\lambda; \lambda)_{n-k}}$ is absorbed into the normalizing prefactor of
     $\mathrm{S}_{n-k}$, leaving $\frac{1}{(\lambda; \lambda)_k}$ in place of $\binom{n}{k}_\lambda$.
  2. The $\lambda$-exponent is $\binom{k}{2} + (j + k)^2 = \frac{k(3k - 1)}{2} + j^2 + 2 k j$,
     so the evaluation point of $\mathrm{S}_{n-k}$ is $\lambda^{2k} a^{-1}$ rather than $\lambda^2 a^{-1}$.
* **Lean counterexamples (`Papers/arxiv_2506_22976/LambdaTaylor.lean`)**:
  * `Papers.arxiv_2506_22976.stieltjesWigert_inv_connection_counterexample`: refutes Eq. (56) as
    printed at $n = 1$, $a = 1$, $\lambda = 2$, $x = 3$ on $\mathbb{R}$, where
    $\mathrm{S}_1(3^{-1} \mid 2) = -5/3$ while the paper's formula gives $-31/3$.
  * `Papers.arxiv_2506_22976.stieltjesWigert_inv_connection_prefactor_counterexample`:
    independently refutes retaining $\binom{n}{k}_\lambda$ in place of $(\lambda; \lambda)_k^{-1}$ even
    with $\lambda^{2k} a^{-1}$ corrected, at $n = 2$, $a = 1$, $\lambda = 2$, $x = 3$ on $\mathbb{R}$
    (where $\binom{2}{1}_2 = 3 \ne -1 = (2; 2)_1^{-1}$, giving $\mathrm{S}_2(3^{-1} \mid 2) = 43/27$
    vs. $553/9$).
* **Amended formalization (`Papers/arxiv_2506_22976/LambdaTaylor.lean`)**:
  * `stieltjesWigert_inv_connection` proves the amended identity
    $$\mathrm{S}_n(x^{-1} \mid \lambda) = \sum_{k=0}^n \frac{(-1)^k \lambda^{k(3k-1)/2} a^{-k}}{(\lambda; \lambda)_k} \mathrm{S}_{n-k}(\lambda^{2k} a^{-1} \mid \lambda) (x - a)_\lambda^k$$
    for $\lambda \ne 0$, $a \ne 0$, $x \ne 0$, and $(\lambda; \lambda)_n \ne 0$.

## Source & Attribution

- **Title**: *Homogeneous Linear Calculus of Order 1 and a $\lambda$-Taylor Formula*
- **Author(s)**: Ronald Orozco López
- **Copyright**: Copyright © 2025 Ronald Orozco López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22976 (`arXiv:2506.22976v1`, publication date 2025-06-28; arXiv `math.CO`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all definitions, propositions, examples, theorems, and connection formulas
in Sections 1–7 of `arXiv:2506.22976v1` (`main.tex`). All
declarations are verified in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
only, without custom axioms, `sorry` placeholders, or external megatheorems.

Where statements in `arXiv:2506.22976v1` omit domain hypotheses (such as avoiding poles at
$x = a / \lambda^k$ or roots of unity $(\lambda; \lambda)_n = 0$) or contain algebraic sign/factor
discrepancies, the formalization proves both the exact amended statements and explicit Lean
counterexamples refuting the literal unguarded formulas; see `## Formalization Notes`.

---

## Module Architecture & Section Mapping

### Paper Modules (`Papers/arxiv_2506_22976/`)

* **[`Papers/arxiv_2506_22976.lean`](Papers/arxiv_2506_22976/)**:
  Top-level umbrella module exporting `Calculus`, `ProportionalEquations`, `LambdaBinomial`, and
  `LambdaTaylor`.
* **[`Calculus.lean`](Papers/arxiv_2506_22976/Calculus.lean)** (Sections 1 & 3):
  - Homogeneous linear difference equation $\psi_{n+1} - \lambda \psi_n = 0$
    (`geom_seq_sub_mul_eq_zero`, `seq_eq_pow_of_sub_mul_eq_zero`).
  - $\lambda$-dilation operator $\widehat{\mathrm{M}}_\lambda$ (`lambdaDilation`,
    `iterate_lambdaDilation`) and $\lambda$-differential operator $\mathbf{D}_\lambda$
    (`lambdaDeriv`, `qDeriv_eq_sub_lambdaDeriv_of_ne_zero`, `qDeriv_eq_sub_lambdaDeriv_at_zero`).
  - Linearity, constant and integer/natural power rules, product and quotient $\lambda$-rules,
    iterated $\lambda$-derivatives $\mathbf{D}_\lambda^n$, real/complex power examples, and the
    Leibniz $\lambda$-rule (`iterate_lambdaDeriv`, `iterate_lambdaDeriv_mul`).
  - $\lambda$-integral operator $\widehat{\mathrm{I}}_\lambda$ (`lambdaIntegral`), definite
    $\lambda$-integrals (`definiteLambdaIntegral`), iterated $\lambda$-integrals
    (`iterate_lambdaIntegral`), sequence spaces $\mathcal{L}_\lambda^p[\alpha, \beta]$ and
    $\mathcal{L}_\lambda^\infty[\alpha, \beta]$ (`MemLambdaLp`, `MemLambdaLInf`,
    `MemLambdaLInf.memLambdaLp`), and both Fundamental Theorems of $\lambda$-calculus
    (`lambdaDeriv_definiteLambdaIntegral`, `definiteLambdaIntegral_lambdaDeriv`).
* **[`ProportionalEquations.lean`](Papers/arxiv_2506_22976/ProportionalEquations.lean)** (Section 4):
  - $\mathbf{D}_\lambda$ reformulations of both proportional equations
    (`proportional_eq_first_iff_lambdaDeriv`, `proportional_eq_second_iff_lambdaDeriv`).
  - First proportional equation $x f(\lambda x) = x f(x) + a f(\lambda x)$ with $f(\infty) = 1$:
    solution $(a/x; \lambda^{-1})_\infty = \mathrm{E}_{1/\lambda}(-a/x)$, asymptotic boundary limits,
    and uniqueness over complete normed fields and $\mathbb{R}$ (`unique_sol_proportional_eq_first`,
    `unique_sol_proportional_eq_first_real`).
  - Second proportional equation $a f(x) = x f(x) - x f(\lambda x)$ with $f(\infty) = 1$:
    solution $(a/x; \lambda^{-1})_\infty^{-1} = \mathrm{e}_{1/\lambda}(a/x)$ and uniqueness on
    $\lVert a \rVert < \lVert x \rVert$ (`unique_sol_proportional_eq_second`,
    `unique_sol_proportional_eq_second_real`), together with the punctured-domain obstruction when
    $a \ne 0$ (`not_exists_punctured_sol_proportional_eq_second`).
  - Iterated $\lambda$-derivatives and $\lambda$-integrals of $(ax; \lambda)_\infty^{\pm 1}$
    (`iterate_lambdaDeriv_qPochhammerInf`, `iterate_lambdaDeriv_inv_qPochhammerInf`,
    `iterate_lambdaIntegral_qPochhammerInf`, `iterate_lambdaIntegral_inv_qPochhammerInf`).
* **[`LambdaBinomial.lean`](Papers/arxiv_2506_22976/LambdaBinomial.lean)** (Sections 5 & 6):
  - Finite $\lambda$-binomial $(x - a)_\lambda^n$ (`lambdaSubPow`) for $n \in \mathbb{N}$:
    product formula, recurrences, vanishing criterion, iterated $\lambda$-derivative, iterated
    $\lambda$-integral, and additive exponent law `lambdaSubPow_add`.
  - Integer $\lambda$-binomial $(x - a)_\lambda^n$ (`lambdaSubZPow`) for $n \in \mathbb{Z}$:
    negation and addition laws (`lambdaSubZPow_neg_int`, `lambdaSubZPow_add`), iterated
    $\lambda$-derivative, iterated $\lambda$-integral, and reciprocal iterated $\lambda$-derivative.
  - Complex $\lambda$-binomial $(x - a)_\lambda^\alpha$ (`lambdaSubInf`, `lambdaSubCPow`) for
    $\alpha \in \mathbb{C}$: bridge to `QCalculus.complexQPochhammer`, complex exponent addition
    `lambdaSubCPow_add`, and iterated $\lambda$-derivatives of $(x - a)_\lambda^{\pm \alpha}$.
* **[`LambdaTaylor.lean`](Papers/arxiv_2506_22976/LambdaTaylor.lean)** (Section 7):
  - Boundary evaluations at $x = \lambda^{-i} a$ and $x = a$ (`lambdaSubPow_self_inv_pow`,
    `lambdaSubPow_self_succ`, `lambdaSubZPow_self_neg`, `lambdaSubZPow_self_sub`, and
    `lambdaSubPow_self_counterexample`).
  - Recursive $\lambda$-Taylor coefficients `lambdaTaylorCoeff`, triangular linear system
    `iterate_lambdaIntegral_lambdaTaylor_system`, coefficient recovery
    `lambdaTaylorCoeff_eq_of_expansion`, polynomial expansion theorems `lambdaTaylor_expansion`,
    `lambdaTaylor_expansion_inv`, and `lambdaTaylor_expansion_real`, and counterexample
    `lambdaTaylor_erratum_counterexample`.
  - Connection formulas for $x^{-n}$ (`inv_pow_eq_sum_lambdaSubPow`), Laurent polynomials
    (`sum_inv_pow_eq_sum_lambdaSubPow`), $(x - b)_\lambda^n$ (`lambdaSubPow_connection` and
    `lambdaSubPow_connection_counterexample`), $(x^{-1}; \lambda)_n$ (`qPochhammer_inv_connection`),
    Rogers--Szegő polynomials (`rogersSzego_inv_connection`), and Stieltjes--Wigert polynomials
    (`stieltjesWigert_inv_connection`, `stieltjesWigert_inv_connection_counterexample`, and
    `stieltjesWigert_inv_connection_prefactor_counterexample`).

### Supporting Reusable Modules (`PaperLib/Analysis/QCalculus/`)

* **[`PaperLib.Analysis.QCalculus.EulerQExponential`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/QCalculus/EulerQExponential.lean)**
  (building on [`PaperLib.Analysis.QCalculus.Hahn`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/QCalculus/Hahn.lean),
  [`PaperLib.Analysis.QCalculus.Laguerre`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/QCalculus/Laguerre.lean),
  and [`PaperLib.Analysis.QCalculus.QGauss`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/QCalculus/QGauss.lean)):
  Characteristic-free Gaussian $q$-binomial product identity (`QAnalogue.qBinom_mul_qBinom`),
  base-inversion formula (`QCalculus.qBinom_inv`), Euler's $q$-exponential series
  `QCalculus.qExpFirst` and `QCalculus.qExpSecond` with infinite-product representations and
  first-order $q$-difference equations, extensions of homogeneous Rogers--Szegő polynomials
  `QCalculus.rogersSzego` (specialization `QCalculus.rogersSzego_one_right`, $q = 1$ binomial law,
  functoriality, continuity, and three-term recurrence), and the Gaussian $q$-binomial expansion
  of sign-reversed Stieltjes--Wigert polynomials (`QCalculus.stieltjesWigert_neg_eq_sum_qBinom`).

---

## Non-Vacuity Benchmark Witnesses

Concrete non-degenerate witnesses on $\mathbb{Q}$, $\mathbb{R}$, and $\mathbb{C}$ verify joint
satisfiability of all hypotheses and explicit numerical values across every module:

* `Papers.arxiv_2506_22976.lambdaCalculus_benchmark_witness_real` and
  `Papers.arxiv_2506_22976.lambdaCalculus_benchmark_witness_spaces` (`Calculus.lean`).
* `Papers.arxiv_2506_22976.proportionalEq_benchmark_witness_real`,
  `Papers.arxiv_2506_22976.proportionalEq_benchmark_witness_complex`,
  `Papers.arxiv_2506_22976.qPochhammerInf_iterate_witness_real`, and
  `Papers.arxiv_2506_22976.qPochhammerInf_iterate_witness_complex` (`ProportionalEquations.lean`).
* `Papers.arxiv_2506_22976.lambdaBinomial_witness_rat` and
  `Papers.arxiv_2506_22976.lambdaBinomial_witness_complex` (`LambdaBinomial.lean`).
* `Papers.arxiv_2506_22976.lambdaTaylor_witness_real` and
  `Papers.arxiv_2506_22976.lambdaConnection_witness_real` (`LambdaTaylor.lean`).
* `QCalculus.rogersSzego_two_witness` and `QCalculus.qExpSecond_half_one_witness`
  (`PaperLib/Analysis/QCalculus/EulerQExponential.lean`).
