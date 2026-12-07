# Consistent Rational Approximations of Power Series, Trigonometric Series and Series of Chebyshev Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. P. Starovoitov, I. V. Kruglikov, and T. M. Osnach,
*"Consistent rational approximations of power series, trigonometric series and series of Chebyshev
polynomials"* (`arXiv:2507.15672v1`), in `namespace Papers.arxiv_2507_15672`.

## Source & Attribution

- **Title**: *Consistent rational approximations of power series, trigonometric series and series of Chebyshev polynomials*
- **Author(s)**: A. P. Starovoitov, I. V. Kruglikov, T. M. Osnach
- **Copyright**: Copyright © 2025 A. P. Starovoitov, I. V. Kruglikov, T. M. Osnach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15672v1 (`arXiv:2507.15672v1`, 2025); Journal of the Belarusian State University. Mathematics and Informatics. 2024;3:6-21
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Axioms**: Every definition, construction, lemma, theorem, corollary, example, remark, and
  counterexample is proved in Lean 4 strictly under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- **Completeness with sharp repairs**: All mathematical content of Sections 1–3 (`StarovoitovKruglikovOsnach.tex`, `arXiv:2507.15672v1`) is formalized faithfully across 15 leaf modules re-exported by `Papers/arxiv_2507_15672.lean`. Seven minor statement discrepancies in the source text (detailed in [Formalization Notes](#formalization-notes)) are accompanied by both formal counterexamples to the literal unrestricted phrasing and sharp repaired theorems:
  - Example 2 (line 399): non-real-proportional complex parameters `(1, i)` also solve Problem $\mathbf{A}^t$.
  - Section 2.3 (line 709): $G_\gamma(x;\lambda) = \operatorname{Re}(E_\gamma(\lambda e^{ix}))$ rather than $\operatorname{Re}(E_\gamma(e^{i\lambda x}))$.
  - Theorem 4 (line 722): the Laplace integral formula for $\widehat{Q}^t_m(x;\mathbf{G}_{k,\gamma})$ requires $\cos x > 0$ (and diverges for $\cos x \le 0$ when $n + m + \gamma \ge 1$).
  - Eq. (32) (line 790): exact leading cosine residual coefficient is $\alpha^j_{n+1} = b_m b_0\,\tilde{a}^j_{n+m+1}$ (without the factor $2$).
  - Theorem 5 (lines 923–927) & Corollary 5 (lines 938–941): weak normality / weak perfection of $\tilde{\mathbf{f}}^t$ is sufficient but not necessary for uniqueness of Problem $\mathbf{A}^{ch}$; the sharp criterion is full rank of `chebHMatrix`, with direct determinantal polynomials `(chebPPoly, chebQPoly)`.
  - Theorem 6 (line 1002): Laplace integral uses the Aptekarev weight $U_\gamma(t)$ (not $T_\gamma(t)$) and requires $0 < x \le 1$ (diverging on $[-1, 0]$ when $n + m + \gamma \ge 1$).

## Module Map & Source Correspondence

| Module | Source section | Key formalized declarations (`Papers.arxiv_2507_15672`) |
| :--- | :--- | :--- |
| `PowerSeriesPade.lean` | Sec. 1.1–1.2 (Thm. 1, Ex. 1, Rem. 1) | `jacobiHankelDet`, `jacobi_padeJacobi_exists_and_eq_frobenius`, `hermiteJacobi_isHermitePade`, `example1Series`, `example1_isHermitePadeApprox`, `example1_not_exists_hermiteJacobi` |
| `MultipleJacobi.lean` | Sec. 1.2 (Thm. 2, Def. 4, Cor. 1) | `multipleHadamardDet`, `multipleHadamardDet_eq_sign_mul_hermiteHadamardDet`, `hermite_jacobi_exists_and_eq_pade`, `hermiteJacobi_zero_mVec`, `IsQuitePerfect`, `hermiteHadamardDet_ne_zero_of_isQuitePerfect`, `isHermiteJacobiApprox_of_isQuitePerfect` |
| `MittagLefflerPade.lean` | Sec. 1.3 (Eqs. (7), (10)) | `NonNegIntFree`, `mittagLefflerSeries`, `systemE`, `lamPoly`, `aptekarevWeight`, `aptekarevDenPolyReal`, `aptekarevDenPoly`, `aptekarevNumPolyReal`, `aptekarevNumPoly` |
| `MittagLefflerUniqueness.lean` | Sec. 1.3 (Hermite–Jacobi & uniqueness for $\mathbf{E}_{k,\gamma}$) | `isHermiteJacobiApprox_aptekarev`, `hermitePade_eq_smul_aptekarev`, `hermiteHadamardDet_systemE_ne_zero`, `aptekarevDenPoly_numPoly_no_common_root` |
| `MittagLefflerIntegrals.lean` | Sec. 1.3 (Eqs. (8), (9), (11)) | `coeff_aptekarev_remainder_succ`, `coeff_aptekarev_remainder_succ_ne_zero_of_min`, `aptekarevDenPoly_eq_laplace_integral`, `aptekarev_remainder_eq_integral`, `exists_aptekarevDenPoly_ne_zero_closedBall`, `aptekarev_closedBall_hasSum_remainder` |
| `TrigonometricSeries.lean` | Sec. 2.1 (Eqs. (12), (14)–(15), `Real.TrigPoly` bridge) | `TrigSeries`, `TrigSeries.ConvergesTo`, `TrigSeries.fourierCoeff`, `IsHermitianCoeff`, `TrigDegLE`, `evalTrig`, `trigMulCoeff`, `hasSum_trigMulCoeff_of_convergesTo`, `toRealTrigPoly`, `ofRealTrigPoly` |
| `TrigonometricHermitePadeDefs.lean` | Sec. 2.1–2.2 (Problem $\mathbf{A}^t$, Defs. 5–8, Ex. 2) | `IsTrigHermitePadeApprox`, `HasUniqueTrigHermitePade`, `trigHermitePadeRatio`, `example2_solution_iff`, `example2_complex_nonproportional_to_real`, `example2_pi1_pi2_ne`, `not_hasUniqueTrigHermitePade_example2`, `trigHMatrix`, `trigQPoly`, `trigPPoly`, `trigDeltaDet`, `IsWeaklyNormal`, `IsWeaklyPerfect` |
| `TrigonometricHermitePade.lean` | Sec. 2.1–2.2 (Thm. 3, Eqs. (17)–(19), Rems. 2–4, Cors. 2–3) | `exists_isTrigHermitePadeApprox`, `hasUniqueTrigHermitePade_iff_isWeaklyNormal`, `hasSum_evalTrig_trigQPoly_sub_trigPPoly`, `isWeaklyNormal_of_trigDeltaDet_ne_zero`, `trigQPoly_congr_of_mVec_eq_zero`, `hasUniqueTrigHermitePade_zero`, `exists_realTrigPoly_hermitePade_of_isWeaklyNormal`, `forall_hasUniqueTrigHermitePade_iff_isWeaklyPerfect`, `trigQPoly_example2_eq_zero` |
| `TrigonometricHermiteJacobiDefs.lean` | Sec. 2.3 (Def. 9, $\mathbf{G}_{k,\gamma}$, Rem. 6 trig part, Thm. 4 Laplace) | `IsTrigHermiteJacobiApprox`, `trigMittagLefflerSeries`, `systemGSeries`, `systemG`, `not_trigMittagLefflerVal_eq_eval_exp_lam_mul_I`, `trigMLDenPoly`, `trigMLNumPoly`, `trigML_ratio_eq_re_div`, `trigMLDenPoly_eq_laplace_integral`, `not_t8_laplace_integral_at_pi` |
| `TrigonometricHermiteJacobiResidual.lean` | Sec. 2.3 (Thm. 4 Part 1, Eq. (32)) | `trigML_isTrigHermiteJacobiApprox`, `trigML_residual_hasSum`, `trigML_residual_coeff_succ`, `trigML_residual_coeff_succ_ne_two_mul`, `trigML_not_isTrigHermitePadeApprox` |
| `TrigonometricHermiteJacobi.lean` | Sec. 2.3 (Thm. 4 Part 2 & combined) | `trigML_hermitePade_ne_hermiteJacobi`, `theorem_t8` |
| `ChebyshevSeries.lean` | Sec. 3.1 (Problem $\mathbf{A}^{ch}$, Def. 10, rank split) | `ChebSeries`, `ChebSeries.toTrigSeries`, `chebToEvenLaurent`, `evenLaurentToCheb`, `IsChebHermitePadeApprox`, `HasUniqueChebHermitePade`, `exists_isChebHermitePadeApprox`, `hasUniqueChebHermitePade_zero`, `rank_trigHMatrix_eq_rank_chebHMatrix_add_rank_chebOddMatrix`, `isWeaklyNormal_toTrigSeries_iff` |
| `LinearHermiteChebyshev.lean` | Sec. 3.1 (Eqs. (38)–(40), Thm. 5, Rem. 5, Cors. 4–6) | `chebTrigQPoly`, `chebTrigPPoly`, `hasSum_chebTrigQPoly_sub_chebTrigPPoly`, `chebQPoly`, `chebPPoly`, `hasUniqueChebHermitePade_iff_rank_chebHMatrix`, `isChebHermitePadeApprox_chebPPoly_chebQPoly_of_rank_eq`, `hasUniqueChebHermitePade_of_isWeaklyNormal`, `chebHermitePadeRatio_unique_of_isWeaklyNormal`, `forall_hasUniqueChebHermitePade_iff_forall_rank_chebHMatrix`, `chebTrig_analyticContinuation_unique` |
| `LinearHermiteChebyshevErrata.lean` | Sec. 3.1 (Thm. 5 & Cor. 5 counterexamples) | `t6CounterexCheb`, `t6Counterex_hasUniqueChebHermitePade`, `t6Counterex_not_isWeaklyNormal`, `t6Counterex_chebTrigQPoly_eq_zero`, `not_t6_necessity`, `not_t6_eq47_of_unique`, `cor5H`, `cor5CounterexSeries`, `forall_hasUniqueChebHermitePade_cor5`, `not_isWeaklyPerfect_cor5`, `not_cor5_necessity` |
| `NonlinearHermiteChebyshev.lean` | Sec. 3.2 (Def. 11, $\mathbf{F}_{k,\gamma}$, Thm. 6, Rem. 6 Cheb part) | `IsChebHermiteJacobiApprox`, `systemFSeries`, `systemF`, `chebMLDenPolyReal`, `chebMLNumPolyReal`, `chebMLNumPolyReal_eval_re`, `chebMLDenPoly_eq_laplace_integral`, `not_t10_laplace_integral_at_neg_one`, `chebML_isChebHermiteJacobiApprox`, `chebML_hermitePade_ne_hermiteJacobi`, `theorem_t10` |

## Formalization Notes

This section records statement discrepancies identified between the compiled LaTeX source
(`StarovoitovKruglikovOsnach.tex`, `arXiv:2507.15672v1`) of A. P. Starovoitov, I. V. Kruglikov, and
T. M. Osnach, *"Consistent rational approximations of power series, trigonometric series and series
of Chebyshev polynomials"*, and their precise mathematical equivalents proved in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In each case below, the formalization provides both a formal counterexample/disproof to the literal
unrestricted statement and a sharp repaired theorem supporting all downstream proofs.

---

### 1. Example 2 (`StarovoitovKruglikovOsnach.tex:377–400`, line 399)

- **Source text**: Describes the general solution to Problem $\mathbf{A}^t$ for
  $f(x) = 2\cos x + 2\cos 2x + 4\cos 3x + 2\cos 4x + \sum_{l>4} \frac{1}{l!}\cos lx$ at
  $k = 1, n = 2, m = 1$ as $(\lambda Q^t_1, \lambda P^t_1)$ with $\lambda \in \mathbb{C}\setminus\{0\}$
  and parameters *"in which $a$ and $b$ are arbitrary real numbers that are not equal to zero
  simultaneously"*.
- **Discrepancy**: Problem $\mathbf{A}^t$ explicitly permits complex polynomial coefficients
  (`StarovoitovKruglikovOsnach.tex:369, 442`), and every nonzero complex pair $(a, b) \in \mathbb{C}^2 \setminus \{(0, 0)\}$ yields a valid solution $(P^t_1(a,b), Q^t_1(a,b))$. Choosing $(a, b) = (1, i)$ produces a genuine solution that is not a complex scalar multiple of any real-parameter pair $(a, b) \in \mathbb{R}^2$.
- **Lean formalization (`TrigonometricHermitePadeDefs.lean`)**:
  - Complete characterization over $\mathbb{C}$: `Papers.arxiv_2507_15672.example2_solution_iff`.
  - Non-real-proportional solution witness:
    `Papers.arxiv_2507_15672.example2_complex_nonproportional_to_real`.

---

### 2. Argument of $E_\gamma$ in $\mathbf{G}_{k,\gamma}$ (`StarovoitovKruglikovOsnach.tex:703–709`, line 709)

- **Source text**: Defines $G_\gamma(x;\lambda) = \sum_{l=0}^{\infty} \frac{\lambda^l}{(\gamma)_l} \cos lx$
  and writes that $G_\gamma(x;\lambda)$ is the real part of $E_\gamma(e^{i\lambda x})$.
- **Discrepancy**: Since $\cos lx = \operatorname{Re}(e^{ilx})$, matching the series term-by-term gives
  $$G_\gamma(x;\lambda) = \operatorname{Re}\bigl(E_\gamma(\lambda e^{ix})\bigr)$$
  (as used later in the proof of Theorem 4 at line 727), not $\operatorname{Re}(E_\gamma(e^{i\lambda x}))$.
  At $\gamma = 1, \lambda = 2, x = 0$, $G_1(0; 2) = e^2 \neq e = \operatorname{Re}(E_1(e^{2i\cdot 0}))$.
- **Lean formalization (`TrigonometricHermiteJacobiDefs.lean`)**:
  - Repaired evaluation identity: `Papers.arxiv_2507_15672.trigMittagLefflerVal_eq_re` and
    pointwise convergence `Papers.arxiv_2507_15672.trigMittagLefflerSeries_convergesTo`.
  - Counterexamples to line 709: `Papers.arxiv_2507_15672.not_trigMittagLefflerVal_eq_eval_exp_lam_mul_I`,
    `Papers.arxiv_2507_15672.not_forall_trigMittagLefflerVal_eq_eval_exp_lam_mul_I`.

---

### 3. Theorem 4 Laplace Integral Convergence Domain (`StarovoitovKruglikovOsnach.tex:721–723`, line 722)

- **Source text**: States without restriction on $x \in \mathbb{R}$ that
  $$\widehat{Q}^t_m(x; \mathbf{G}_{k,\gamma}) = \frac{1}{\Gamma^2(n+m+\gamma)} \left| \int_0^{+\infty} U_\gamma(t)\, e^{-t(\cos x + i\sin x)}\, dt \right|^2.$$
- **Discrepancy**: Because $|e^{-t(\cos x + i\sin x)}| = e^{-t\cos x}$ and
  $|U_\gamma(t)| \sim t^{n+m+\gamma-1}$ as $t \to +\infty$, the improper Laplace integral
  converges when $\cos x > 0$ (and $n + \gamma > 0$), but fails to be Lebesgue integrable on
  $(0, +\infty)$ whenever $\cos x \le 0$ and $n + m + \gamma \ge 1$. At $x = \pi$,
  $\widehat{Q}^t_m(\pi; \mathbf{G}_{k,\gamma}) > 0$ for large $n$ whereas the Lebesgue integral
  is undefined (zero under Mathlib's `integral_undef`).
- **Lean formalization (`TrigonometricHermiteJacobiDefs.lean`)**:
  - Sharp repair on $\cos x > 0$: `Papers.arxiv_2507_15672.trigMLDenPoly_eq_laplace_integral`.
  - Non-integrability and counterexample at $x = \pi$:
    `Papers.arxiv_2507_15672.not_integrableOn_trigML_laplace_of_cos_nonpos`,
    `Papers.arxiv_2507_15672.not_t8_laplace_integral_at_pi`.

---

### 4. Spurious Factor of $2$ in Eq. (32) (`StarovoitovKruglikovOsnach.tex:785–795`, line 790)

- **Source text**: Writes the $(n+1)$-st cosine coefficient of the product remainder
  $\widetilde{Q}^t_m(x) G_\gamma(x;\lambda_j) - \widetilde{P}^t_j(x) = \alpha^j_{n+1}\cos(n+1)x + \dots$
  as $\alpha^j_{n+1} = 2 b_m b_0\,\tilde{a}^j_{n+m+1}$.
- **Discrepancy**: Expanding $\widetilde{Q}^t_m(x) = b_0^2 + \dots + 2 b_m b_0 \cos(mx)$ and applying
  $2\cos(mx)\cos\bigl((n+m+1)x\bigr) = \cos\bigl((n+1)x\bigr) + \cos\bigl((n+2m+1)x\bigr)$ cancels
  the factor of $2$: the exact leading cosine coefficient is $\alpha^j_{n+1} = b_m b_0\,\tilde{a}^j_{n+m+1}$
  (half of the stated expression). Since $b_m \neq 0$, $b_0 = 1$, and $\tilde{a}^1_{n+m+1} \neq 0$
  for $0 < \lambda_1 < \dots < \lambda_k$, the conclusion $\alpha^1_{n+1} \neq 0$ and the remainder
  of Theorem 4 still hold.
- **Lean formalization (`TrigonometricHermiteJacobiResidual.lean`)**:
  - Exact repaired coefficient formula: `Papers.arxiv_2507_15672.trigML_residual_coeff_succ`.
  - Nonvanishing and distinction from $2 b_m b_0\,\tilde{a}^j_{n+m+1}$:
    `Papers.arxiv_2507_15672.trigML_residual_coeff_succ_ne_two_mul`.

---

### 5. Theorem 5 Literal Necessity and Eq. (38) (`StarovoitovKruglikovOsnach.tex:923–927`)

- **Source text**: Asserts that Problem $\mathbf{A}^{ch}$ for $\mathbf{f}^{ch}$ at $(n, \overrightarrow{m})$
  ($\overrightarrow{m} \neq 0$) has a unique solution (up to a nonzero scalar) *if and only if*
  $(n, \overrightarrow{m})$ is weakly normal for $\tilde{\mathbf{f}}^t = \mathbf{f}^{ch} \circ \cos$,
  and that under uniqueness the determinantal formulas (38)–(40) represent
  the solution.
- **Discrepancy**: By decomposing the trigonometric matrix $H^t_{n,\overrightarrow{m}}$ via even and
  odd combinations of columns, its rank splits cleanly as
  $$\operatorname{rank} H^t_{n,\overrightarrow{m}}(\tilde{\mathbf{f}}^t)
    = \operatorname{rank} H^{ch}_{n,\overrightarrow{m}}(\mathbf{f}^{ch})
    + \operatorname{rank} H^{\mathrm{odd}}_{n,\overrightarrow{m}}(\mathbf{f}^{ch}),$$
  where $H^{ch}$ is the $m \times (m+1)$ Toeplitz-plus-Hankel matrix governing Problem $\mathbf{A}^{ch}$
  and $H^{\mathrm{odd}}$ is the $m \times m$ Toeplitz-minus-Hankel matrix. Thus weak normality of
  $\tilde{\mathbf{f}}^t$ requires **both** $\operatorname{rank} H^{ch} = m$ and
  $\det H^{\mathrm{odd}} \neq 0$, whereas uniqueness of Problem $\mathbf{A}^{ch}$ is equivalent solely
  to $\operatorname{rank} H^{ch}_{n,\overrightarrow{m}}(\mathbf{f}^{ch}) = m$.
  For $k = 1$, $n = 0$, $m = 1$, and $f(x) = 1 + 2T_2(x)$, $H^{ch} = [0,\; 2]$ has rank $1$ (unique
  solution $Q^{ch}_1(x) = T_0(x)$), while $\det H^{\mathrm{odd}} = [1 - 1] = 0$, so $(0, (1))$ is not
  weakly normal for $\tilde{f}^t$ and the Eq. (38) determinant vanishes identically.
- **Lean formalization (`ChebyshevSeries.lean`, `LinearHermiteChebyshev.lean`, `LinearHermiteChebyshevErrata.lean`)**:
  - Rank decomposition: `Papers.arxiv_2507_15672.rank_trigHMatrix_eq_rank_chebHMatrix_add_rank_chebOddMatrix`
    and `Papers.arxiv_2507_15672.isWeaklyNormal_toTrigSeries_iff`.
  - Sharp necessary and sufficient criterion & direct Chebyshev determinantal solution:
    `Papers.arxiv_2507_15672.hasUniqueChebHermitePade_iff_rank_chebHMatrix`,
    `Papers.arxiv_2507_15672.isChebHermitePadeApprox_chebPPoly_chebQPoly_of_rank_eq`,
    `Papers.arxiv_2507_15672.chebHermitePade_eq_smul_chebPPoly_chebQPoly_of_rank_eq`.
  - Sufficiency (weak normality implies uniqueness and Eqs. (38)–(40)):
    `Papers.arxiv_2507_15672.hasUniqueChebHermitePade_of_isWeaklyNormal`.
  - Refutations of literal necessity and Eq. (38) under uniqueness:
    `Papers.arxiv_2507_15672.not_t6_necessity`,
    `Papers.arxiv_2507_15672.not_t6_eq47_of_unique` (using `t6CounterexCheb`).

---

### 6. Corollary 5 Literal Necessity (`StarovoitovKruglikovOsnach.tex:938–941`)

- **Source text**: Asserts that Problem $\mathbf{A}^{ch}$ has a unique solution for *every*
  multi-index $(n, \overrightarrow{m})$ if and only if $\tilde{\mathbf{f}}^t$ is weakly perfect.
- **Discrepancy**: Weak perfection of $\tilde{\mathbf{f}}^t$ is sufficient but not necessary. Choosing
  $h_0 = 1$, $h_1 = 0$, $h_2 = 1$ forces $\det H^{\mathrm{odd}}_{0,(1)} = h_0 - h_2 = 0$ (so
  $\tilde{f}^t$ is not weakly perfect), while recursively choosing $h_p \in (0, 2^{-p}]$ for $p \ge 3$
  to avoid the finitely many roots of all $m \times m$ bottom-right-deleted minors of $H^{ch}_{n,(m)}$
  with $n + 2m = p$ yields an absolutely convergent Chebyshev series
  $f(x) = 1 + 2T_2(x) + \sum_{l=3}^{\infty} 2h_l T_l(x)$ for which Problem $\mathbf{A}^{ch}$ has a
  unique solution at every multi-index $(n, m)$.
- **Lean formalization (`LinearHermiteChebyshev.lean`, `LinearHermiteChebyshevErrata.lean`)**:
  - Sufficiency and sharp necessary-and-sufficient criterion:
    `Papers.arxiv_2507_15672.forall_hasUniqueChebHermitePade_of_isWeaklyPerfect`,
    `Papers.arxiv_2507_15672.forall_hasUniqueChebHermitePade_iff_forall_rank_chebHMatrix`.
  - Refutation of literal necessity via `cor5CounterexSeries`:
    `Papers.arxiv_2507_15672.forall_hasUniqueChebHermitePade_cor5`,
    `Papers.arxiv_2507_15672.not_isWeaklyPerfect_cor5`,
    `Papers.arxiv_2507_15672.not_cor5_necessity`.

---

### 7. Theorem 6 Integrand Typo and Laplace Convergence Domain (`StarovoitovKruglikovOsnach.tex:994–1005`, line 1002)

- **Source text**: Writes the Laplace representation for $\widehat{Q}^{ch}_m(x; \mathbf{F}_{k,\gamma})$
  without restricting $x$ as
  $$\widehat{Q}^{ch}_m(x; \mathbf{F}_{k,\gamma})
    = \frac{1}{\Gamma^2(n+m+\gamma)} \left| \int_0^{+\infty} T_\gamma(t)\, e^{-t(x + i\sqrt{1-x^2})}\, dt \right|^2.$$
- **Discrepancies**:
  1. The integrand weight $T_\gamma(t)$ is a typographical slip for the Aptekarev weight $U_\gamma(t)$
     from Eq. (10) (since $T_l$ denotes Chebyshev polynomials in Section 3).
  2. Under the substitution $x \mapsto \arccos x$, $\cos(\arccos x) = x$, so the Laplace integral
     converges on $0 < x \le 1$ (for $n + \gamma > 0$) and fails to be integrable for $-1 \le x \le 0$
     when $n + m + \gamma \ge 1$; in particular, at $x = -1$ the identity fails for all large $n$.
- **Lean formalization (`NonlinearHermiteChebyshev.lean`)**:
  - Sharp repair with `aptekarevWeight` ($U_\gamma$) on $0 < x \le 1$:
    `Papers.arxiv_2507_15672.chebMLDenPoly_eq_laplace_integral` and
    `Papers.arxiv_2507_15672.theorem_t10`.
  - Non-integrability on $[-1, 0]$ and counterexample at $x = -1$:
    `Papers.arxiv_2507_15672.not_integrableOn_chebML_laplace_of_nonpos`,
    `Papers.arxiv_2507_15672.not_t10_laplace_integral_at_neg_one`.

## Verification

- Build all modules: `lake build`
- Verify linter and module system: `lake exe runLinter --no-build` and `lake exe module-system 'Papers.arxiv_2507_15672'`
- Verify axioms: `lake exe axioms --module 'Papers.arxiv_2507_15672'`
