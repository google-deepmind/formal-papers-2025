# Formalization of `arXiv:2509.05664v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nico M. Temme, *Asymptotic analysis of the normal inverse Gaussian
cumulative distribution* (`arXiv:2509.05664v2`; ETNA, Volume 63, pp. 357–367, 2025).

## Formalization Context

All mathematical definitions, integral transformations, complex contour shifts, Bessel-$K_1$
equivalences, series expansions, Appendix recurrences, Theorem 3.1, Theorem 4.1, Corollary 4.2,
Observations 1–5, local discrepancy counterexamples and amendments, and Table 1 parameter
witnesses from `arXiv:2509.05664v2` (`NIG03arXivRev1_.tex`) are proved under standard Lean axioms,
with no external megatheorem axioms and no open-conjecture hypotheses.

Three local sign, algebraic, and domain discrepancies remaining in `arXiv:2509.05664v2`
(Eq. (3.7), Eq. (4.5), and the missing $\nu + \tau < \pi$ condition in Eq. (4.13)/line 548/Theorem
4.1/Corollary 4.2 under Observation 5's $\xi < 0$ extension; the `v1` sign typo $e^{-2\gamma\delta}$
vs. $e^{+2\gamma\delta}$ in Eqs. (4.13) and (4.15) was corrected by the author in `v2`, along with
writing $e^{-\zeta_+^2}$ and $2\gamma\delta = \zeta_-^2 - \zeta_+^2$) are formally disproved and
amended; see [Formalization Notes](#formalization-notes). Figure 1 and the numerical Maple table
values in Table 1 are illustrative numerical evaluations of the asymptotic formulas; the
corresponding Table 1 parameter tuples and joint hypothesis non-vacuity witnesses are formalized
explicitly.

## Module Structure

- `Papers/arxiv_2509_05664.lean`: Umbrella re-export module for `Papers.arxiv_2509_05664`.
- `Papers/arxiv_2509_05664/Defs.lean`: Core standing hypotheses (`ValidNIGParams`), derived
  parameters ($\gamma, \xi, \xi_0, x_0, \omega, z, \tau, \nu, \phi(t), s_\pm, \sigma_\pm, w, \zeta_\pm$),
  Bessel-$K_1$ and elementary integral representations (`nigPDFBessel`, `nigCDFBessel`,
  `nigComplementaryBessel`, `nigComplementaryElem`, `nigCDFElemNeg`), transformed integrals,
  pole-regularized components (`nigFPlus`, `nigFMinus`, `nigF`, `nigG`, `nigGPlus`), coefficients
  (`pochhammer`, `nigCoeffU`, `nigCoeffB`, `nigCoeffC`, `nigCoeffA`, `nigCoeffD`), and asymptotic
  partial sums.
- `Papers/arxiv_2509_05664/Transformations.lean`: Sections 1–3 parameter and angle identities,
  substitution $r = \alpha\sinh(t)$ (Eqs. (2.1)–(2.7)), pole classification (Eqs. (2.11)–(2.13)),
  real/imaginary decomposition and substitution $\sigma = \sinh(s/2)$ (Eqs. (3.1)–(3.9)), and
  Theorem 3.1 (Eqs. (3.10)–(3.11)).
- `Papers/arxiv_2509_05664/ContourShift.lean`: Complex rectangular contour shift from
  $\operatorname{Im} t = 0$ to $\operatorname{Im} t = \nu$ across the simple pole $t_+ = i\tau$
  (Eqs. (2.8)–(2.10)), Fourier cosine/sine integrals for modified Bessel functions $K_0$ and $K_1$,
  equivalence of the upper-tail Bessel-$K_1$ integral with `nigComplementaryElem` (Eq. (1.4)),
  negative-$\xi$ equivalence with `nigCDFElemNeg` (Eq. (1.6)), and global $L^1$ integrability of
  `nigPDFBessel`.
- `Papers/arxiv_2509_05664/Coefficients.lean`: Pochhammer identities
  (`pochhammer_eq_gamma_div_gamma`), explicit coefficients $u_0, u_1, u_2$ (Eq. (4.3)) and
  $d_0, d_1, d_2, d_3, d_4$ (Eq. (4.19)), Maclaurin expansions and uniform global Taylor remainder
  bounds for $1/((\sigma^2 - \rho^2)\sqrt{1+\sigma^2})$ and $g(\sigma, \rho)$ (Eqs. (4.1),
  (4.6)–(4.7), (4.9)), and Section 5 Appendix recurrences (`nigCoeffB`, `nigCoeffC`, `nigCoeffA`,
  Eqs. (5.1)–(5.5), and the `dkproc` recursion).
- `Papers/arxiv_2509_05664/Asymptotics.lean`: Gaussian even-moment formula, non-uniform Laplace
  expansion of $U(\rho, z)$ (Eq. (4.2)), Cauchy-Gaussian and Faddeeva integral representations
  (Eqs. (4.4)–(4.5)), uniform `erfc` decomposition and expansion of $U(\rho, z)$ (Eqs. (4.8),
  (4.10)), simplifications (Eqs. (4.13), (4.16), including $2\gamma\delta = \zeta_-^2 - \zeta_+^2$),
  Theorem 4.1 (`thm02_uniform_asymp_FPlus`, `thm02_uniform_asymp_FPlusSimplified`,
  `thm02_uniform_asymp_FMinus`, `thm02_uniform_asymp_FMinusSimplified`), Corollary 4.2
  (`cor01_nigG_eq_sub`, `cor01_uniform_asymp_GPlus`), Observations 1–5, counterexamples for Eqs.
  (3.7) and (4.5), and Table 1 parameter / joint non-vacuity witnesses
  (`exists_joint_witness_thm01_thm02`, `exists_negative_xi_witness_thm02`).
- `Papers/arxiv_2509_05664/Main.lean`: Global continuity of `nigCDFBessel`, `nigFMinus`, `nigF`,
  and `nigG`; NIG probability density normalization (`integral_nigPDFBessel_eq_one`); exact
  equivalences for Eq. (1.4) on $\xi = x - \mu > 0$ (`nigComplementaryBessel_eq_nigComplementaryElem`,
  since the integrand is only conditionally convergent at $\xi = 0$) and Eq. (1.6)
  (`nigCDFBessel_eq_one_sub_neg`); end-to-end Theorem 3.1 (`thm01_nigCDFBessel_eq_add`,
  `thm01_nigCDFBessel_eq_integral_add`); combined Theorem 4.1 / Corollary 4.2 uniform asymptotic
  bounds directly for `nigCDFBessel` and `nigComplementaryBessel`
  (`thm02_uniform_asymp_nigCDFBessel`, `cor01_uniform_asymp_nigComplementaryBessel`); and
  counterexample theorems showing the necessity of $\nu + \tau < \pi$ when $\xi < 0$
  (`nigW_nigSigmaMinus_ne_cos_of_pi_lt`, `not_thm02_*`, `not_cor01_*`).

## Formalization Notes

The following local sign, algebraic, and domain discrepancies were identified in the compiled
LaTeX source (`NIG03arXivRev1_.tex`, `arXiv:2509.05664v2`; ETNA, Vol. 63, pp. 357–367,
2025) under the paper's standing parameter assumptions `ValidNIGParams` ($\alpha > 0$,
$-\alpha < \beta < \alpha$, $\delta > 0$). Each discrepancy is local and repairable; every
downstream theorem and corollary is formally proved under standard Lean axioms. (The `v1` sign
typo $-2\gamma\delta$ vs. $+2\gamma\delta$ in Eqs. (4.13) and (4.15) was fixed by the author in
`arXiv:2509.05664v2`.)

### 1. Sign of the Faddeeva Argument in Eq. (4.5)

- **Source location**: `NIG03arXivRev1_.tex:378-380` (Eq. (4.5)).
- **Printed statement**:
  $V(\rho, z) = \int_{-\infty}^\infty e^{-z\sigma^2} \frac{d\sigma}{\sigma^2 - \rho^2} = \frac{\pi}{i\rho} w(\rho\sqrt{z}) = \frac{\pi}{i\sigma_\pm} e^{-z\sigma_\pm^2} \operatorname{erfc}(i\sigma_\pm\sqrt{z})$
  for $\rho = \sigma_\pm$ with $\operatorname{Im} \rho < 0$, using $w(z) = e^{-z^2} \operatorname{erfc}(-iz)$
  from Eq. (4.4).
- **Discrepancy and repair**: Because $\operatorname{Im} \rho < 0$, the argument $\rho\sqrt{z}$ lies
  in the lower half-plane and gives $w(\rho\sqrt{z}) = e^{-z\rho^2} \operatorname{erfc}(-i\rho\sqrt{z})$
  with negative error-function argument $-i\rho\sqrt{z} < 0$, which strictly disagrees with the
  right-hand side $\frac{\pi}{i\rho} e^{-z\rho^2} \operatorname{erfc}(i\rho\sqrt{z})$. Evaluating the
  Faddeeva function at $-\rho\sqrt{z}$ (which satisfies $\operatorname{Im}(-\rho\sqrt{z}) > 0$)
  yields the exact identity $V(\rho, z) = \frac{\pi}{i\rho} w(-\rho\sqrt{z})$ and matches the
  right-hand `erfc` formula used downstream.
- **Lean 4 counterexample and formalization**:
  - Disproofs of literal Eq. (4.5): `Papers.arxiv_2509_05664.nigIntegralV_ne_faddeevaW_literal`
    and `Papers.arxiv_2509_05664.nigIntegralV_ne_faddeevaW_literal_of_im_neg`.
  - Amended identities: `Papers.arxiv_2509_05664.nigIntegralV_eq_erfc` and
    `Papers.arxiv_2509_05664.nigIntegralV_eq_faddeevaW_neg`.

### 2. Intermediate Trigonometric Expression in Eq. (3.7)

- **Source location**: `NIG03arXivRev1_.tex:296` (Eq. (3.7)).
- **Printed statement**:
  $\sigma_\pm = \sinh\bigl(\frac{1}{2} s_\pm\bigr) = i\sin\bigl(\frac{1}{2} s_\pm\bigr) = -i\sin\bigl(\frac{1}{2}(\nu \mp \tau)\bigr)$
  where $s_\pm = -i(\nu \mp \tau)$.
- **Discrepancy and repair**: While the first and last expressions agree
  ($\sinh(\frac{1}{2} s_\pm) = -i\sin(\frac{1}{2}(\nu \mp \tau))$ since $\sinh(iy) = i\sin(y)$),
  the intermediate term $i\sin(\frac{1}{2} s_\pm)$ evaluates to
  $\sinh(\frac{1}{2}(\nu \mp \tau)) \in \mathbb{R}$, which differs from $\sigma_\pm$ (in particular,
  for $s_-$ under `ValidNIGParams`, $\operatorname{Re}(i\sin(\frac{1}{2} s_-)) = \sinh(\frac{1}{2}(\nu + \tau)) > 0$
  whereas $\operatorname{Re}(\sigma_-) = 0$).
- **Lean 4 counterexample and formalization**:
  - Disproof of literal middle equality: `Papers.arxiv_2509_05664.nigSigmaMinus_ne_I_mul_sin_half_poleSMinus`.
  - Exact identities: `Papers.arxiv_2509_05664.nigSigmaPlus_eq_sinh_half_nigPoleSPlus` and
    `Papers.arxiv_2509_05664.nigSigmaMinus_eq_sinh_half_nigPoleSMinus`.

### 3. Domain Condition $\nu + \tau < \pi$ in Eq. (4.13), Theorem 4.1, and Corollary 4.2

- **Source location**: `NIG03arXivRev1_.tex:433-490` (Eq. (4.13), Theorem 4.1, and Corollary 4.2),
  `NIG03arXivRev1_.tex:528-530` (Observation 5), and `NIG03arXivRev1_.tex:548`
  ($w = \sqrt{1 + \sigma_\pm^2} = \cos(\frac{1}{2}(\nu \mp \tau))$).
- **Printed statement**: Theorem 4.1 states that the expansions of $F^\pm$ hold for large $z$
  and $|\sigma_\pm| \le \frac{1}{2}$, Observation 5 states that the asymptotic approximations apply
  to $\xi < 0$, and line 548 states $w = \cos(\frac{1}{2}(\nu \mp \tau))$.
- **Discrepancy and repair**: When $\xi > 0$ ($\nu \in (0, \pi/2)$ as in Eq. (3.11)) and
  $|\sigma_-| \le \frac{1}{2}$, the bound $\nu + \tau < \pi$ holds automatically
  (`Papers.arxiv_2509_05664.nigNu_add_nigTau_lt_pi_of_xi_pos_of_norm_le_half`). However, when
  extending to $\xi < 0$ with $\beta < 0$ so that $\nu + \tau \in [\frac{5\pi}{3}, 2\pi)$, both
  $|\sigma_+| \le \frac{1}{2}$ and $|\sigma_-| \le \frac{1}{2}$ remain valid for arbitrarily large
  $z$, yet $\cos(\frac{1}{2}(\nu + \tau)) < 0$ while the principal branch satisfies
  $\sqrt{1 + \sigma_-^2} = |\cos(\frac{1}{2}(\nu + \tau))| = -\cos(\frac{1}{2}(\nu + \tau)) > 0$.
  This flips the sign in Eq. (4.13) and line 548 for $\sigma_-$ and causes the unguarded uniform
  asymptotic bounds of Theorem 4.1 and Corollary 4.2 to fail for large $z$ (e.g., along
  $\nu = \tau = \pi - \arcsin(1/\sqrt{z})$ where $F^+ = \frac{1}{2}$, $F^- \le 0$, and the
  `erfc` leading term of $F^-$ approaches $\frac{1}{2} e \operatorname{erfc}(1) > 0$). Adding
  the sharp side condition $\nu + \tau < \pi$ (`nigNu x μ δ + nigTau α β < Real.pi`) restores
  Theorem 4.1 and Corollary 4.2 uniformly while preserving the entire $\xi > 0$ domain and all
  $\xi < 0$ regions with $\nu + \tau < \pi$ (including the $F^+$ and $G^+$ expansions globally).
- **Lean 4 counterexample and formalization**:
  - Inhabited parameter regime witness: `Papers.arxiv_2509_05664.exists_validNIGParams_norm_le_half_pi_lt`.
  - Disproof of $w(\sigma_-) = \cos(\frac{1}{2}(\nu + \tau))$ for $\nu + \tau > \pi$:
    `Papers.arxiv_2509_05664.nigW_nigSigmaMinus_ne_cos_of_pi_lt`.
  - Disproofs of unguarded $O(e^{z\sigma_+^2} / \sqrt{\pi z})$ bounds without $\nu + \tau < \pi$
    (at $N = 0$ for every threshold $Z_0 \in \mathbb{R}$):
    `Papers.arxiv_2509_05664.not_thm02_uniform_asymp_FMinus_without_nu_add_tau_lt_pi`,
    `Papers.arxiv_2509_05664.not_thm02_uniform_asymp_FMinusSimplified_without_nu_add_tau_lt_pi`,
    `Papers.arxiv_2509_05664.not_thm02_uniform_asymp_nigCDFBessel_without_nu_add_tau_lt_pi`, and
    `Papers.arxiv_2509_05664.not_cor01_uniform_asymp_nigComplementaryBessel_without_nu_add_tau_lt_pi`.
  - Repaired bounds with $\nu + \tau < \pi$:
    `Papers.arxiv_2509_05664.thm02_uniform_asymp_FMinus`,
    `Papers.arxiv_2509_05664.thm02_uniform_asymp_FMinusSimplified`,
    `Papers.arxiv_2509_05664.thm02_uniform_asymp_nigCDFBessel`, and
    `Papers.arxiv_2509_05664.cor01_uniform_asymp_nigComplementaryBessel`.

## Source & Attribution

- **Title**: *Asymptotic analysis of the normal inverse Gaussian cumulative distribution*
- **Author(s)**: Nico M. Temme
- **Copyright**: Copyright © 2025 Nico M. Temme (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05664 (`arXiv:2509.05664v2`); ETNA, Volume 63, pp.357-367, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
