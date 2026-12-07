# Bernoulli Partitions (`arXiv:2502.09633`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bernoulli Partitions* by Thomas L. Curtright (`arXiv:2502.09633`). Every
result is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero external megatheorems or conditional conjecture assumptions.

## Source & Attribution

- **Title**: *Bernoulli Partitions*
- **Author(s)**: Thomas L. Curtright
- **Copyright**: Copyright © 2025 Thomas L. Curtright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09633 (`arXiv:2502.09633v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, algebraic identities, recurrences, asymptotic formulas,
and partitions of unity in `arXiv:2502.09633` inside `namespace Papers.arxiv_2502_09633` under
standard Lean axioms:

1. **Scattering Sinc Series, Trinomial Bernoulli Sums & Even Zeta Bridge (`SincIdentity.lean`)**:
   - The scale-invariant scattering sinc identity (Equation `(1)`):
     $$\mathrm{sinc}(\pi x) + 2 \sum_{l=1}^{\infty} (-1)^l \mathrm{sinc}\!\left(\pi \sqrt{l^2 + x^2}\right) = 1 \qquad (x \in \mathbb{R}),$$
     proved via pointwise convergence of the $2$-periodic Fourier series of the kernel $G_x(t)$ at
     $t = 1$ (`hasSum_sinc_sqrt_identity`, `tsum_sinc_sqrt_identity`,
     `sin_div_pi_mul_add_two_mul_tsum_eq_one`).
   - Divided Bernoulli numbers $\beta_m = B_m / m$, odd-index vanishing $B_{2n+1} = 0$,
     phase-magnitude alternation $B_{2n} = (-1)^{n+1} |B_{2n}|$, the finite trinomial Bernoulli sum
     identity (Equation `(2)`, `finite_bernoulli_trinomial_identity`), and Euler's even-zeta
     formula (Equation `(3)`, `abs_bernoulli_two_mul_eq_zeta_re`).
2. **Lower-Triangular Matrix System & Explicit Inverse (`PartitionMatrix.lean`, `ConcretePartitions.lean`)**:
   - The infinite lower-triangular rational matrix $\mathbf{M}_{m, n} = 2(-1)^{m+1} \binom{2n-1}{m} \binom{2m+1}{2n}$,
     principal $N \times N$ blocks `partitionMatrixFin N`, and $\mathbf{1} = \mathbf{M} \cdot \mathbf{B}$
     (`partitionMatrix_mul_bernoulli_eq_one`, `partitionMatrixFin_mulVec_bernoulli`).
   - Exact inverse entries `partitionMatrixInvEntry`, two-sided matrix inverse theorems
     $\mathbf{M}_N \mathbf{M}_N^{-1} = I = \mathbf{M}_N^{-1} \mathbf{M}_N$, and
     $\mathbf{B} = \mathbf{M}^{-1} \cdot \mathbf{1}$ (`partitionMatrixInv_mul_one_eq_bernoulli`).
   - Explicit rational verification of the leading $6 \times 6$ blocks $\mathbf{M}_6$ and
     $\mathbf{M}_6^{-1}$ and the first ten Bernoulli partitions $|B_2|, \dots, |B_{20}|$
     (`partitionMatrixFin_six_entries`, `partitionMatrixInvFin_six_entries`,
     `abs_bernoulli_first_ten_partitions`).
3. **Diagonal Formula, Three-Term Column Recurrence, Monotonicity & Recurrence Polynomials (`PartitionRecurrence.lean`, `RecurrencePolynomials.lean`)**:
   - Diagonal closed form $|\mathbf{M}_{n, n}^{-1}| = (n!)^2 / (2n + 1)!$, three-term column
     recurrence, uniform row-sign identity $b_m(n) = (-1)^{m+1} \mathbf{M}_{m, n}^{-1}$, positivity
     $b_m(n) > 0$, exact column ratio $b_m(3) = \frac{3}{7} b_m(2)$, strict row decay
     $2 b_m(n + 1) < b_m(n)$, subtotal domination $\sum_{j=n+1}^m b_m(j) < b_m(n)$, and Equation
     `(4)` ($|B_{2m}| = \sum_{n=2}^m b_m(n)$).
   - Recurrence polynomials $q_l(X) \in \mathbb{Q}[X]$ of exact degree $\deg q_l = l$ (Equations
     `(6)`–`(7)`), extended sequence $q_k(x)$ ($k \ge -1$), unified closed form (Equation `(5)`),
     and first and second sub-diagonal formulas (`bernoulliPartition_subdiag_one`,
     `bernoulliPartition_subdiag_two_factored`).
4. **Asymptotic Polynomials $p_n(x)$, ${}_2F_3$ Representation & Spherical Bessel Forms (`AsymptoticBessel.lean`)**:
   - Polynomials $p_n(X) \in \mathbb{R}[X]$ (Equation `(9)`), Gamma-ratio and footnote product
     forms, low-degree evaluations $p_0, \dots, p_5$, homogeneous second-order recurrence and
     uniqueness (Equation `(10)`), terminating ${}_2F_3$ hypergeometric representation and
     large-$n$ sinc limit (Equations `(11)`–`(12)`), spherical Bessel closed forms (Equation
     `(13)`), and positivity and strict monotonic decrease of $p_n(\pi^2)$ for $n \ge 2$.
5. **Exact Zeta-Ratio Identity, Proof of the Asymptotic Ratio Conjecture & Partitions of Unity (`AsymptoticRatios.lean`)**:
   - Added Note exact ratio formula expressing $b_m(n) / |B_{2m}|$ via monomial replacement
     $x^d \mapsto \pi^{2d} \zeta(2m - 2d) / \zeta(2m)$ in $p_n(x)$ (Equation `(9)`) for all
     $2 \le n \le m$.
   - Proof under standard Lean axioms of the asymptotic ratio conjecture (Equations `(8)`–`(9)`)
     $\lim_{m \to \infty} b_m(n) / |B_{2m}| = p_n(\pi^2)$ for all $n \ge 2$, unbounded growth
     $b_m(n) \to +\infty$, asymptotic approximant equivalence (Equation `(14)`), and strict
     row-index monotonicity of $m \mapsto b_m(n) / |B_{2m}|$ for the four highlighted columns
     $n \in \{2, 3, 4, 5\}$ (higher columns $n \ge 6$ are noted only as an empirical observation
     in the preprint).
   - Finite and infinite partitions of unity $\sum_{n=2}^m b_m(n)/|B_{2m}| = 1$ and
     $\sum_{n=2}^\infty p_n(\pi^2) = 1$, normalization uniqueness characterizing $x = \pi^2$ as the
     unique parameter with $0 \le p_n(x) \le 1$ ($n \ge 2$) and $\sum_{n=2}^\infty p_n(x) = 1$,
     the spherical Bessel series identity $\sum_{n=0}^\infty \frac{(2\pi)^n J_{n-1/2}(\pi) n!}{(2n+1)!} = 0$,
     and progressive two-sided rational bounds on $|B_{2m}|$.
   - Introductory quantum-mechanical motivation ($V = \kappa / r^2$ scattering cross-section prose)
     and floating-point decimal comparison tables are non-theorem exposition; the underlying exact
     rational entries and asymptotic approximants are formalized directly.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2502_09633.lean` | Top-level umbrella re-exporting all modules |
| `Papers/arxiv_2502_09633/SincIdentity.lean` | Equations `(1)`–`(3)`: sinc series identity, finite trinomial Bernoulli identity, and even-zeta formula |
| `Papers/arxiv_2502_09633/PartitionMatrix.lean` | Lower-triangular matrix $\mathbf{M}$, explicit inverse $\mathbf{M}^{-1}$, and $\mathbf{B} = \mathbf{M}^{-1} \cdot \mathbf{1}$ |
| `Papers/arxiv_2502_09633/ConcretePartitions.lean` | Explicit $6 \times 6$ matrices $\mathbf{M}_6, \mathbf{M}_6^{-1}$ and first ten partitions $|B_2|, \dots, |B_{20}|$ |
| `Papers/arxiv_2502_09633/PartitionRecurrence.lean` | Diagonal formula, three-term column recurrence, row-sign law, Equation `(4)`, positivity, row monotonicity, and subtotal domination |
| `Papers/arxiv_2502_09633/RecurrencePolynomials.lean` | Polynomials $q_l(X)$, extended $q_k(x)$ ($k \ge -1$), Equations `(5)`–`(7)`, and sub-diagonal closed forms |
| `Papers/arxiv_2502_09633/AsymptoticBessel.lean` | Polynomials $p_n(X)$, Equations `(9)`–`(13)`, recurrence uniqueness, ${}_2F_3$ & sinc limit, and Bessel positivity/monotonicity |
| `Papers/arxiv_2502_09633/AsymptoticRatios.lean` | Added Note exact zeta-ratio identity, Equation `(8)` & asymptotic ratio theorem, Equation `(14)`, row-index monotonicity ($n \in \{2, 3, 4, 5\}$), partitions of unity, normalization uniqueness, and progressive bounds |
