# Further Classes of Series Involving Central Binomial Coefficients (`arXiv:2511.00109v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karl Dilcher and Christophe Vignat, *Further Classes of Series Involving
Central Binomial Coefficients*, `arXiv:2511.00109v1` (source file:
`further6.tex`).

## Source & Attribution

- **Title**: *Further Classes of Series Involving Central Binomial Coefficients*
- **Author(s)**: Karl Dilcher, Christophe Vignat
- **Copyright**: Copyright © 2025 Karl Dilcher, Christophe Vignat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00109 (`arXiv:2511.00109v1`); arXiv math.NT (2025-10-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, example, and remark across Sections 1–7 of `arXiv:2511.00109v1` (`further6.tex`, lines 1–1230) is formalized in Lean 4 inside `namespace Papers.arxiv_2511_00109` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Where printed formulas in `arXiv:2511.00109v1` contain typos, sign errors, convention mismatches, or omitted convergence hypotheses (9 items across `(2.4)`, `(3.2)`, `(4.22)`, `(5.2)`, `(5.8)`, `(5.12)`, the Section 5 Remark, `(6.1)`, `(6.2)`, `(6.7)`, and Subsection 7.4 Example 1), the main modules state and prove the sharp mathematically valid versions, while [`Papers/arxiv_2511_00109/Errata.lean`](Papers/arxiv_2511_00109/Errata.lean) proves explicit counterexamples on genuine carriers under the paper's standing assumptions; see [Formalization Notes](#formalization-notes) for full details.

## Module Architecture

| Module | Source Coverage | Key Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2511_00109.lean`](Papers/arxiv_2511_00109/) | Root umbrella | Re-exports all 10 submodules |
| [`Basic.lean`](Papers/arxiv_2511_00109/Basic.lean) | §§1–2 (`(1.1a)`–`(2.9)`) | Central binomial generating series, Wallis bounds, analytic extension to `ℂ \ {-1, -3, ...}`, `thm:1.1`, `thm:2.1`, `cor:2.2`, `cor:2.3`, `y → 0` limit |
| [`MissingAndPowers.lean`](Papers/arxiv_2511_00109/MissingAndPowers.lean) | §3 (`(3.1)`–`(3.14)`) | Digamma/Gamma evaluations, punctured series `thm:3.1` at `z = -2m - 1`, `m = 0, 1, 2, 3` cases |
| [`SquaresAndCubes.lean`](Papers/arxiv_2511_00109/SquaresAndCubes.lean) | §4 (`(4.1)`–`(4.24)`) | Termwise differentiation for `(2k + 1 + z)^(-2)` and `(2k + 1 + z)^(-3)`, `cor:4.1`–`cor:4.5`, negative even limits |
| [`TransformIntegrals.lean`](Papers/arxiv_2511_00109/TransformIntegrals.lean) | §§4, 6, 7 (`lem:4.6`, `(6.1)`, `(6.3)`, `(6.8)`, `(6.11)`, `(6.14)`) | Digamma–trigamma residues, Boyadzhiev's binomial transform, log-power integrals, Euler Beta binomial series |
| [`BellPolygamma.lean`](Papers/arxiv_2511_00109/BellPolygamma.lean) | §5 (`(5.1)`–`(5.6)`, `(5.12)`–`(5.26)`, `(5.33)`, Table 1) | Complete Bell polynomials, `gDeriv`, `lem:5.2`, `cor:5.3`, zeta values, `∂/∂x₁ B_{p+1}` |
| [`LinearZeta.lean`](Papers/arxiv_2511_00109/LinearZeta.lean) | §5 Remark (`ZetaPoly` ideal decomposition) | Multivariate `ℚ[L, Z₀, Z₁, ...]` decomposition modulo `zetaVarsIdeal ^ 2`, exact linear-in-zeta coefficients |
| [`BellSeries.lean`](Papers/arxiv_2511_00109/BellSeries.lean) | §5 (`thm:5.1`, `(5.5)`, `(5.27)`–`(5.32)`, `cor:5.4`–`cor:5.5`) | Arbitrary-power series via Bell polynomials, `z = 0, 1` evaluations, Remark series corollaries |
| [`IntegralReps.lean`](Papers/arxiv_2511_00109/IntegralReps.lean) | §6 (`thm:6.1`, `arcsin` ex., `cor:6.2`, `thm:6.3`) | Integral representations `(6.2)`, `(6.9)`, `cor:6.2` (`(6.5)`), `meromorphicBetaHalf`, Beta generating series `(6.6)`–`(6.7)` |
| [`BetaVariants.lean`](Papers/arxiv_2511_00109/BetaVariants.lean) | §7 (`(6.10)`, `(6.12)`–`(6.18)`, `cor:6.4`, §§7.4–7.5) | Fubini/duplication proofs of `(6.7)`/`(6.10)`, shifted odd-product variants and derivatives, `(2k + 1)`-weighted series |
| [`Errata.lean`](Papers/arxiv_2511_00109/Errata.lean) | Source discrepancies | Compiling genuine-carrier counterexamples for all confirmed statement discrepancies |

## Canonical Carriers & Mathlib / TauCeti / PaperLib Reuse

All theorems are stated directly on canonical shared mathematical types:
- `Nat.centralBinom` (Mathlib) and `Real.centralBinomHalf` (`PaperLib.Analysis.SpecialFunctions.CentralBinom`)
- `Complex.Gamma`, `Real.Gamma`, `Complex.betaIntegral`, `ProbabilityTheory.beta`, `Complex.digamma`, `Real.digamma`, `Complex.polygamma`, `Real.polygamma` (Mathlib & `TauCeti`)
- `Combinatorics.completeBellPoly`, `PowerSeries.completeBellSeries`, `PowerSeries.expGenSeries` (`PaperLib.Combinatorics.Enumerative.ExponentialBell` & `TauCeti.RingTheory.PowerSeries.Substitution`)
- `harmonic`, `Harmonic.genHarmonic` (Mathlib & `PaperLib.NumberTheory.Harmonic.Defs`)
- `riemannZeta`, `SelbergClass.hurwitzZetaNat` (Mathlib & `PaperLib.NumberTheory.SelbergClass.HurwitzChebyshev`)
- `TauCeti.Contour.residue` (`TauCeti.Analysis.Contour.Residue.Basic`)

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2511_00109'
lake exe axioms --module 'Papers.arxiv_2511_00109'
```

## Formalization Notes

All references below are to `further6.tex` (`arXiv:2511.00109v1`, Karl Dilcher and Christophe Vignat, *Further Classes of Series Involving Central Binomial Coefficients*). Every discrepancy listed here has a compiling genuine-carrier disproof in [`Papers/arxiv_2511_00109/Errata.lean`](Papers/arxiv_2511_00109/Errata.lean) under the paper's standing assumptions, alongside the sharp repaired theorem in the corresponding main module.

### 1. Equation `(2.4)` (Section 2, line 179)

- **Printed statement**:
  $$\frac{1}{2}\int_0^1 w^{\frac{z}{2} - \frac{1}{2}}(1 - w)^{-\frac{1}{2}}\,dw = \frac{\Gamma(\frac{z}{2} - \frac{1}{2})\,\Gamma(\frac{1}{2})}{2\,\Gamma(\frac{1}{2} + 1)}.$$
- **Discrepancy**: Substituting $a - 1 = \frac{z}{2} - \frac{1}{2}$ gives $a = \frac{z}{2} + \frac{1}{2}$ (not $\frac{z}{2} - \frac{1}{2}$) and $a + b = \frac{z}{2} + 1$ (not $\frac{1}{2} + 1$). At $z = 2$ (where $-1 < z$ and $0 < \frac{z}{2} - \frac{1}{2}$, so every Gamma argument is strictly positive), the integral equals $\pi/4$ while the printed RHS equals $\sqrt{\pi}$.
- **Disproof & repair**: [`erratum_eq_2_4_rhs_false`](Papers/arxiv_2511_00109/Errata.lean) disproves the printed RHS at $z = 2$; [`Basic.integral_rpow_div_sqrt_one_sub_sq`](Papers/arxiv_2511_00109/Basic.lean) proves the corrected Beta evaluation $\frac{\sqrt{\pi}}{2}\frac{\Gamma((z+1)/2)}{\Gamma((z+2)/2)}$.

### 2. Equations `(3.2)` and `(5.12)` (`H_0 := 1` and `H_0^{(k)} := 1`, lines 275 and 756)

- **Printed statement**: Equations `(3.2)` and `(5.12)` define $H_0 := 1$ and $H_0^{(k)} := 1$.
- **Discrepancy**: Every subsequent identity in the paper using $m = 0$ — namely `(3.5)` ($\psi(1) = H_0 - \gamma$), `(3.14)` ($P'(-1) = (-2)^{-1} 0! H_0 = 0$), `(5.13)` ($g^{(1)}(0) = -\log 2$), `(5.15)` ($k \ge 2, m = 0$), and `(5.20)` ($\zeta(k, 1) = \zeta(k) - H_0^{(k)}$) — requires the standard empty-sum convention $H_0 = 0$ and $H_0^{(k)} = 0$.
- **Disproof & repair**: [`erratum_eq_3_2_harmonic_zero_false`](Papers/arxiv_2511_00109/Errata.lean), [`erratum_eq_5_12_genHarmonic_zero_false`](Papers/arxiv_2511_00109/Errata.lean), and [`erratum_eq_5_12_lemma_5_2_false`](Papers/arxiv_2511_00109/Errata.lean) show that $H_0 = 1$ and $H_0^{(k)} = 1$ contradict `(3.5)`, `(5.20)`, and `(5.15)` at $m = 0$. All main modules use Mathlib's `harmonic` (`harmonic 0 = 0`) and `Harmonic.genHarmonic` (`Harmonic.genHarmonic 0 k = 0`).

### 3. Equation `(4.22)` (Proof of Corollary 4.5, lines 593–598)

- **Printed statement**: For $\mu$ in a neighborhood of $m$, `(4.22)` states that the RHS of `(4.15)` at $z = -2\mu$ equals
  $$\frac{\sqrt{\pi}}{16}\Gamma(\tfrac{1}{2} - \mu)\left(-2\psi(\tfrac{1}{2} - \mu)\frac{\psi(1 - \mu)}{\Gamma(1 - \mu)} + \frac{\psi(1 - \mu)^2 - \psi'(1 - \mu)}{\Gamma(1 - \mu)}\right).$$
- **Discrepancy**: Expanding $(\psi(\frac{1}{2} - \mu) - \psi(1 - \mu))^2 + \psi'(\frac{1}{2} - \mu) - \psi'(1 - \mu)$ produces an additional term $(\psi(\frac{1}{2} - \mu)^2 + \psi'(\frac{1}{2} - \mu))/\Gamma(1 - \mu)$, which vanishes in the limit $\mu \to m$ (since $\Gamma(1 - \mu)^{-1} \to 0$) but is nonzero at non-integer $\mu$ arbitrarily close to $m = 1$.
- **Disproof & repair**: [`erratum_eq_4_22_punctured_nhd_false`](Papers/arxiv_2511_00109/Errata.lean) constructs $\mu \ne 1$ in every punctured neighborhood of $m = 1$ where `(4.22)` differs from `(4.15)` at $z = -2\mu$; [`SquaresAndCubes.gamma_digamma_polygamma_ratio_neg_two_mul_eq`](Papers/arxiv_2511_00109/SquaresAndCubes.lean) records the exact algebraic identity with the extra regular term retained before taking the limit in `hasSum_centralBinom_div_neg_even_cube`.

### 4. Equation `(5.2)` (Section 5, line 640)

- **Printed statement**:
  $$B_n(x_1,\ldots,x_n) = n! \sum \frac{1}{j_1\, j_2! \cdots j_n!}\left(\frac{x_1}{1!}\right)^{j_1}\cdots\left(\frac{x_n}{n!}\right)^{j_n}.$$
- **Discrepancy**: The denominator prints $j_1$ instead of $j_1!$. When $j_1 = 0$ (e.g. $(j_1, j_2, j_3) = (0, 0, 1)$ at $n = 3$) this introduces division by zero, and even restricting to partitions with $j_1 \ge 1$ at $n = 3, x = (1, 0, 0, \dots)$ evaluates to $2$ instead of $B_3(1, 0, 0) = 1$.
- **Disproof & repair**: [`erratum_eq_5_2_bell_missing_factorial_false`](Papers/arxiv_2511_00109/Errata.lean); [`BellPolygamma.completeBellPoly_eq_factorial_mul_sum_field`](Papers/arxiv_2511_00109/BellPolygamma.lean) proves the corrected Comtet multinomial expansion with $j_1!$.

### 5. Equation `(5.8)` (Proof of Theorem 5.1, lines 710–711)

- **Printed statement**:
  $$g(z + w) := \log f(z + w) = \log\sqrt{\pi} + \log\Gamma\left(\frac{z+w+1}{2}\right) + \log\Gamma\left(\frac{z+w+2}{2}\right).$$
- **Discrepancy**: Since $f(z + w) = \sqrt{\pi}\,\Gamma(\frac{z+w+1}{2}) / \Gamma(\frac{z+w+2}{2})$, the final term must carry a minus sign ($-\log\Gamma(\frac{z+w+2}{2})$), as in `(5.9)` (`+` vs `-` inside the difference of polygamma functions). At $z = 1, w = 0$, the true value is $\log 2$, while the printed RHS gives $\log(\pi/2) < \log 2$.
- **Disproof**: [`erratum_eq_5_8_log_sign_false`](Papers/arxiv_2511_00109/Errata.lean).

### 6. Section 5 Remark: Linear-in-Zeta Coefficients (lines 915 and 925)

- **Printed statement**: In the expressions for $(-1)^p / p!\, B_p(g^{(1)}(1), \dots, g^{(p)}(1))$ and $(-1)^p\pi/(2p!)\, B_p(g^{(1)}(0), \dots, g^{(p)}(0))$ modulo products of zeta values, lines 915 and 925 print the coefficients $-\frac{j - 1}{2^j}$ and $+\frac{\pi}{8}$, respectively.
- **Discrepancy**: Because $g^{(j)}(1) = (-1)^j (j - 1)! (1 - (1 - 2^{1-j})\zeta(j))$ contributes $\frac{(-1)^j g^{(j)}(1)}{j!} = \frac{1}{j} - \frac{1 - 2^{1-j}}{j}\zeta(j)$ in the generating-series exponent (and likewise $g^{(j)}(0)$ contributes $+\frac{1 - 2^{1-j}}{j}\zeta(j)$), the exact linear-in-zeta coefficients for $j \ge 2$ are $-\frac{1 - 2^{1-j}}{j}$ (not $-\frac{j - 1}{2^j}$) and $\frac{\pi}{2}\frac{1 - 2^{1-j}}{j}$ (not $\frac{\pi}{8}$). The printed formulas agree for $j = 2, 3$ (matching `(4.4)`, `(4.16)`, `(5.28)`, `(5.31)`) but disagree starting at $j = 4$: $-\frac{7}{32} \ne -\frac{3}{16}$ (also visible in `(5.32)` itself, which gives $-\frac{7\zeta(4)}{32}$!) and $\frac{7\pi}{64} \ne \frac{\pi}{8}$.
- **Disproof & repair**: [`erratum_sec5_remark_bellOne_false`](Papers/arxiv_2511_00109/Errata.lean) and [`erratum_sec5_remark_bellZero_false`](Papers/arxiv_2511_00109/Errata.lean); exact universal decompositions are proved in [`LinearZeta`](Papers/arxiv_2511_00109/LinearZeta.lean) and propagated to series evaluations in [`BellSeries`](Papers/arxiv_2511_00109/BellSeries.lean).

### 7. Equation `(6.1)` (Boyadzhiev's Binomial Transform, lines 940–946)

- **Printed statement**: States that `(6.1)` holds "for all complex $z$ with $|z| < 1$, and where $a_0, a_1, \dots$ is a bounded sequence."
- **Discrepancy**: For $a_k = 1$ (bounded) and $z = -2/3$ ($|z| = 2/3 < 1$), we have $z/(z + 1) = -2$ and $\sum_{k=0}^n \binom{n}{k} = 2^n$, so the $n$-th term on the RHS simplifies to $(-1)^n \binom{2n}{n}$, whose modulus is $\binom{2n}{n} \ge 1$ and diverges. The exact disk of absolute convergence of the binomial-transform series is $\|2z / (z + 1)\| < 1$ (equivalently the open disk $|z - 1/3| < 2/3$, intersecting $\mathbb{R}$ in $(-1/3, 1)$, inside which $|z / (z + 1)| < 1/2$ holds).
- **Disproof & repair**: [`erratum_eq_6_1_boyadzhiev_false`](Papers/arxiv_2511_00109/Errata.lean); [`TransformIntegrals.hasSum_boyadzhiev`](Papers/arxiv_2511_00109/TransformIntegrals.lean) proves `(6.1)` under `z + 1 ≠ 0` and `‖2 * z / (z + 1)‖ < 1`.

### 8. Theorems 6.1 (`(6.2)`) and 6.3 (`(6.7)`) (Omitted Convergence Conditions on `z`, lines 953–957 and 1029–1033)

- **Printed statements**: Theorem 6.1 states `(6.2)` "For any integer $p \ge 0$" without bounding $z$, and Theorem 6.3 states `(6.7)` "For any $w \in \mathbb{C} \setminus \{0, -2, -4, \dots\}$" without bounding $z$.
- **Discrepancy**:
  - For `(6.2)` at $p = 0$ and $z = -4$, the RHS integral $\int_0^1 (1 + 4x^2)^{-1/2}\,dx$ is finite and strictly positive, whereas the LHS terms $(-1)^k \binom{2k}{k} / (2k + 1)$ have modulus $\ge 1$ for $k \ge 2$ and diverge. Convergence requires $|z| \le 1$ (or $|z| < 1$ when $p = 0$).
  - For `(6.7)` at $w = 1$ and $z = -3/2$, $\mathrm{Re}(w - z) = 5/2 > 0$ so the RHS $\frac{1}{2}B(\frac{1}{2}, \frac{5}{4})$ is finite and nonzero, whereas each inner series in $k$ is $\ge 1$ and multiplying by $(-3/2)^p$ makes the outer $p$-series diverge. Convergence requires $|z| < \inf_{k \ge 0} |2k + w|$.
- **Disproofs & repairs**: [`erratum_thm_6_1_false`](Papers/arxiv_2511_00109/Errata.lean) and [`erratum_thm_6_3_false`](Papers/arxiv_2511_00109/Errata.lean); [`IntegralReps`](Papers/arxiv_2511_00109/IntegralReps.lean) and [`BetaVariants`](Papers/arxiv_2511_00109/BetaVariants.lean) prove `(6.2)`, `(6.7)`, and `(6.9)` under explicit `‖z‖ < 1` and `∀ k : ℕ, ‖z‖ < ‖2 * k + w‖` bounds.

### 9. Subsection 7.4, Example 1 (lines 1169–1170)

- **Printed statement**: At $z = 1, \nu = 1$,
  $$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (k + 1)^2 (2k - 1)} = \frac{4\log 2}{3} - \frac{4}{9}.$$
- **Discrepancy**: Evaluating `(6.18)` at $z = 1, \nu = 1$ gives
  $$-\frac{2}{3}\left(\psi\big(\tfrac{5}{2}\big) - \psi(1)\right) = -\frac{2}{3}\left(\frac{8}{3} - 2\log 2\right) = \frac{4\log 2}{3} - \frac{16}{9},$$
  rather than $\frac{4\log 2}{3} - \frac{4}{9}$ (missing a factor of $4$ from $\frac{2}{3} \cdot \frac{8}{3} = \frac{16}{9}$).
- **Disproof & repair**: [`erratum_sec7_4_ex1_false`](Papers/arxiv_2511_00109/Errata.lean); [`BetaVariants.hasSum_centralBinom_div_succ_sq_mul_two_mul_sub_one`](Papers/arxiv_2511_00109/BetaVariants.lean) proves the exact sum `4 * Real.log 2 / 3 - 16 / 9`.
