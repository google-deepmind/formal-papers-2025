# Formalization of `arXiv:2510.24271v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of P. L. Krapivsky and J. M. Luck, *"Regularized products of Gauss and
Eisenstein integers and primes"* (`arXiv:2510.24271v2`), in namespace
`Papers.arxiv_2510_24271` under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Regularized products of Gauss and Eisenstein integers and primes*
- **Author(s)**: P. L. Krapivsky, J. M. Luck
- **Copyright**: Copyright © 2025 P. L. Krapivsky, J. M. Luck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.24271v2 (`arXiv:2510.24271v2`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, intermediate identities, and main theorems
from Sections 1–4 of `1.tex`:

1. **Natural integers and primes (§1 eqs. (1)–(3), §2)**:
   Regularized integer product $P = \sqrt{2\pi}$ (`naturalIntRegProd_eq`), Muñoz García–Pérez-Marco
   Artin–Hasse / Möbius–Euler product and logarithmic-derivative identities (`hasProd_rpow_neg_moebius_div`,
   `hasProd_riemannZeta_re_rpow_moebius_div`, `hasSum_moebius_mul_logDeriv_riemannZeta`), and
   regularized prime product $\Pi = 4\pi^2 = P^4$ (`naturalPrimeRegProd_eq`,
   `naturalPrimeRegProd_eq_pow_four`).
2. **Gaussian integers and primes (§1 eqs. (4)–(5), §3)**:
   $4$-element unit orbits (`card_unit_mul_orbit`), Gaussian Dedekind zeta factorization
   $\zeta_4(s) = 4\zeta(s)L_4(s)$ (`zeta4Sum_eq_zeta4`), Hurwitz zeta and Lerch evaluation at
   $s = 0$ (`dirichletBeta_zero_eq`, `deriv_dirichletBeta_zero`, `zeta4_zero_eq`, `deriv_zeta4_zero`),
   regularized Gaussian integer modulus $|P_4| = \Gamma(1/4)^2 / (2\sqrt{\pi})$
   (`gaussIntRegProdAbs_eq`), Gaussian prime trichotomy and fiber multiplicities ($4, 8, 4$)
   (`gaussianPrime_classification`, `card_gaussianPrimeBase_fiber_*`), Euler product
   $\mathbf{Z}_4(s) = (\zeta_4(s)/4)^4$ (`boldZ4_eq_zeta4_div_four_pow`), Möbius–Euler logarithmic
   derivative identity (`hasSum_moebius_mul_logDeriv_boldZ4`), and regularized Gaussian prime
   modulus $|\Pi_4| = |P_4|^8 = \Gamma(1/4)^{16} / (256\pi^4)$ (`gaussPrimeRegProdAbs_eq`,
   `gaussPrimeRegProdAbs_eq_gamma`).
3. **Eisenstein integers and primes (§1 eqs. (6)–(7), §4)**:
   Coordinate bridge `eisensteinCoordEquiv` sending $(a, b) \mapsto \langle a - b, b\rangle$ in
   `QuadraticAlgebra.EisensteinInt` with norm $a^2 - ab + b^2$, $6$-element orbits under
   $\rho = 1 + \omega_{\mathrm{tex}}$ (`card_mulByRho_orbit_of_ne_zero`), Dedekind zeta
   factorization $\zeta_3(s) = 6\zeta(s)L_3(s)$ (`zeta3Sum_eq_zeta3`), Hurwitz zeta and Lerch
   evaluation at $s = 0$ (`L3_zero_eq`, `deriv_L3_zero`, `zeta3_zero_eq`, `deriv_zeta3_zero`),
   regularized Eisenstein integer modulus $|P_3| = 3^{1/4}\Gamma(1/3)^3 / (2\pi)$
   (`eisensteinIntRegProdAbs_eq`), Eisenstein prime trichotomy and fiber multiplicities ($6, 12, 6$)
   (`card_eisensteinPrimeFiber_*`), Euler product $\mathbf{Z}_3(s) = (\zeta_3(s)/6)^6$
   (`boldZ3_eq_zeta3_div_six_pow`), Möbius–Euler logarithmic derivative identity
   (`hasSum_moebius_mul_logDeriv_boldZ3`), and regularized Eisenstein prime modulus
   $|\Pi_3| = |P_3|^{12} = 27\Gamma(1/3)^{36} / (4096\pi^{12})$ (`eisensteinPrimeRegProdAbs_eq`,
   `eisensteinPrimeRegProdAbs_eq_gamma`).

Every theorem in this project compiles strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero extra axioms and zero `sorry`s.

### Statement Discrepancies & Repairs

The compiled source prints `\sum` instead of `\prod` in the definitions of $\mathbf{Z}_4(s)$
(Eq. (47), `1.tex:388`) and $\mathbf{Z}_3(s)$ (Eq. (73), `1.tex:565`). Both literal series diverge for all
$\mathrm{Re}(s) > 0$, as proved in `not_summable_boldZ4_literal_sum` and
`not_summable_boldZ3_literal_sum`. The formalization repairs both expressions to the intended
Euler products (`boldZ4` and `boldZ3`) and proves all downstream theorems cleanly; see
[Formalization Notes](#formalization-notes).

## Module Map

- Module directory: [`Papers/arxiv_2510_24271/`](Papers/arxiv_2510_24271/)
- [`Natural.lean`](Papers/arxiv_2510_24271/Natural.lean) —
  Sections 1–2: natural integer and prime zeta regularization (`P`, `Π`, `P⁴`).
- [`GaussZeta.lean`](Papers/arxiv_2510_24271/GaussZeta.lean) —
  Section 3.1 & eq. (4): Gaussian integer orbits, `ζ₄`, `L₄`, partial prime zeta `ζ₄,₁`,
  `ζ₄,₃`, and `|P₄|`.
- [`GaussPrimeZeta.lean`](Papers/arxiv_2510_24271/GaussPrimeZeta.lean) —
  Section 3.2 (first part): Gaussian prime classification, fiber cardinalities, `Z₄`,
  `not_summable_boldZ4_literal_sum`, and Euler product `boldZ4`.
- [`GaussPrimes.lean`](Papers/arxiv_2510_24271/GaussPrimes.lean) —
  Section 3.2 (second part) & eq. (5): Möbius–Euler bridge for `Z₄`/`boldZ4`, analytic
  continuation `boldZ4Cont`, and `|Π₄| = |P₄|⁸`.
- [`EisensteinZeta.lean`](Papers/arxiv_2510_24271/EisensteinZeta.lean) —
  Section 4.1 & eq. (6): Eisenstein integer coordinate bridge, 6-orbits, `ζ₃`, `L₃`, partial
  prime zeta `ζ₃,₁`, `ζ₃,₂`, and `|P₃|`.
- [`EisensteinPrimes.lean`](Papers/arxiv_2510_24271/EisensteinPrimes.lean) —
  Section 4.2 & eq. (7): Eisenstein prime classification, `Z₃`,
  `not_summable_boldZ3_literal_sum`, Euler product `boldZ3`, Möbius–Euler bridge, analytic
  continuation `boldZ3Cont`, and `|Π₃| = |P₃|¹²`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2510_24271
lake exe axioms --root Papers
```

## Formalization Notes

Source: `1.tex` (P. L. Krapivsky and J. M. Luck,
*"Regularized products of Gauss and Eisenstein integers and primes"*, `arXiv:2510.24271v2`).

Both entries below are minor typographical discrepancies in `1.tex` where `\sum` is printed
in place of `\prod` in the Euler products $\mathbf{Z}_4(s)$ (Eq. (47)) and $\mathbf{Z}_3(s)$ (Eq. (73)). Both literal
series diverge on the entire half-plane $\mathrm{Re}(s) > 0$; replacing `\sum` with the Euler
product `\prod` recovers the factorizations and all downstream results proved in this
formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. $\mathbf{Z}_4(s)$ printed as a sum instead of an Euler product (Eq. (47), `1.tex:388`, §3.2)

- **Compiled statement (Eq. (47), `1.tex:388`)**:
  $$\mathbf{Z}_4(s) = \sum_{a+b\mathrm{i}\ \mathrm{prime}} (1 - (a^2 + b^2)^{-s})^{-1}.$$
- **Discrepancy**: For every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$ and every Gaussian prime
  $z$ (since $\mathrm{Nm}(z) \ge 2$), we have $\|\mathrm{Nm}(z)^{-s}\| < 1$ and hence
  $\|(1 - \mathrm{Nm}(z)^{-s})^{-1}\| > 1/2$. Because $\mathbb{Z}[i]$ has infinitely many primes,
  the general term does not converge to $0$ along the cofinite filter, so the literal infinite
  series diverges for every $\mathrm{Re}(s) > 0$. By comparison with the Euler product for
  $\zeta(s)$ (Eq. (9), `1.tex:127`) and with the partial-product factorization (Eq. (48), `1.tex:412`), the intended
  object is the infinite Euler product
  $\prod_{z \in \mathbb{Z}[i]\ \mathrm{prime}} (1 - \mathrm{Nm}(z)^{-s})^{-1}$.
- **Formalized disproof (standard Lean axioms)**:
  - `Papers.arxiv_2510_24271.infinite_gaussianPrimes` in
    [`GaussPrimeZeta.lean`](Papers/arxiv_2510_24271/GaussPrimeZeta.lean)
    establishes infinitude of Gaussian primes.
  - `Papers.arxiv_2510_24271.not_summable_boldZ4_literal_sum` in
    [`GaussPrimeZeta.lean`](Papers/arxiv_2510_24271/GaussPrimeZeta.lean)
    proves `¬ Summable (fun z : {z : GaussianInt // Prime z} ↦ (1 - (z.1.norm : ℂ) ^ (-s))⁻¹)`
    for all `0 < s.re`.
- **Repaired formulation and downstream proofs**:
  `Papers.arxiv_2510_24271.boldZ4` in
  [`GaussPrimeZeta.lean`](Papers/arxiv_2510_24271/GaussPrimeZeta.lean)
  defines the Euler product
  `∏' z : {z : GaussianInt // Prime z}, (1 - (z.1.norm : ℂ) ^ (-s))⁻¹`, proves its convergence
  (`hasProd_boldZ4`), partial prime factorization (`boldZ4_eq_partial`), Dedekind zeta identities
  (`boldZ4_eq_riemannZeta_mul_dirichletBeta`, `boldZ4_eq_zeta4_div_four_pow`), and all
  downstream Gaussian prime results in
  [`GaussPrimes.lean`](Papers/arxiv_2510_24271/GaussPrimes.lean)
  (`hasSum_moebius_div_mul_logBoldZ4`, `hasSum_moebius_mul_logDeriv_boldZ4`,
  `gaussPrimeRegProdAbs_eq`, `gaussPrimeRegProdAbs_eq_gamma`).

### 2. $\mathbf{Z}_3(s)$ printed as a sum instead of an Euler product (Eq. (73), `1.tex:565`, §4.2)

- **Compiled statement (Eq. (73), `1.tex:565`)**:
  $$\mathbf{Z}_3(s) = \sum_{a+b\omega\ \mathrm{prime}} (1 - (a^2 - ab + b^2)^{-s})^{-1}.$$
- **Discrepancy**: For every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$ and every Eisenstein prime
  $z$ (since $\mathrm{Nm}(z) \ge 2$), $\|\mathrm{Nm}(z)^{-s}\| < 1$ and
  $\|(1 - \mathrm{Nm}(z)^{-s})^{-1}\| > 1/2$. Because $\mathbb{Z}[\omega]$ has infinitely many
  primes, the literal infinite series diverges for every $\mathrm{Re}(s) > 0$. By comparison with
  the partial-product factorization (Eq. (74), `1.tex:588`), the intended object is the Euler product
  $\prod_{z \in \mathbb{Z}[\omega]\ \mathrm{prime}} (1 - \mathrm{Nm}(z)^{-s})^{-1}$.
- **Formalized disproof (standard Lean axioms)**:
  - `Papers.arxiv_2510_24271.infinite_eisensteinPrimes` in
    [`EisensteinPrimes.lean`](Papers/arxiv_2510_24271/EisensteinPrimes.lean)
    establishes infinitude of Eisenstein primes.
  - `Papers.arxiv_2510_24271.not_summable_boldZ3_literal_sum` in
    [`EisensteinPrimes.lean`](Papers/arxiv_2510_24271/EisensteinPrimes.lean)
    proves `¬ Summable (fun z : {z : EisensteinInt // Prime z} ↦ (1 - (z.1.natNorm : ℂ) ^ (-s))⁻¹)`
    for all `0 < s.re`.
- **Repaired formulation and downstream proofs**:
  `Papers.arxiv_2510_24271.boldZ3` defines the Euler product
  `∏' z : {z : EisensteinInt // Prime z}, (1 - (z.1.natNorm : ℂ) ^ (-s))⁻¹`, proves its
  convergence (`hasProd_boldZ3`), partial prime factorization (`boldZ3_eq_partial`), Dedekind
  zeta identities (`boldZ3_eq_riemannZeta_mul_L3`, `boldZ3_eq_zeta3_div_six_pow`), and all
  downstream Eisenstein prime results in
  [`EisensteinPrimes.lean`](Papers/arxiv_2510_24271/EisensteinPrimes.lean)
  (`hasSum_moebius_div_mul_neg_log_eisensteinPrime`, `hasProd_exp_moebius_div_log_boldZ3`,
  `hasSum_moebius_mul_logDeriv_boldZ3`, `eisensteinPrimeRegProdAbs_eq`,
  `eisensteinPrimeRegProdAbs_eq_gamma`).
