# Normal Ordering and Bessel Numbers with Integral Operators (`arXiv:2511.09817v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Abdelhay Benmoussa, *"Normal Ordering and Bessel Numbers with Integral Operators"*, `arXiv:2511.09817v2`.

## Source & Attribution

- **Title**: *Normal Ordering and Bessel Numbers with Integral Operators*
- **Author**: Abdelhay Benmoussa (School District Ansis, Unit Alanfoukt, Agadir Ida Outanane, Tiqqi 80324, Morocco)
- **Copyright**: Copyright © 2025–2026 Abdelhay Benmoussa, retained under the license below.
- **Source**: `arXiv:2511.09817v2` (`arXiv:2511.09817v2`, `math.CO`, staged `2026-02-05` TeX source `bnmssa3.tex`) — https://arxiv.org/abs/2511.09817
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed "as-is" and provided without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2511_09817.lean` and `Papers/arxiv_2511_09817/*.lean`, together with `Papers/arxiv_2511_09817/README.md`, are an AI-generated formalization adapted from the source preprint by translating and proving its mathematical definitions, theorems, and examples in Lean 4. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope & Verification

Every definition, theorem, proof step, application, and algebraic generalization in Sections 1–4 of `bnmssa3.tex` is formalized strictly inside `namespace Papers.arxiv_2511_09817` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero conditional or open-conjecture hypotheses:

1. **Analytic Volterra normal ordering (Sections 1 & 2)**: Over any scalar field `𝕜` satisfying `[RCLike 𝕜]` (simultaneously covering `ℝ` and `ℂ`), the definite Volterra integral operator $(I f)(x) = \int_0^x f(t)\,dt$ (`Papers.arxiv_2511_09817.volterraEnd`) and the coordinate multiplication operator $(x f)(x) = x f(x)$ (`Papers.arxiv_2511_09817.mulXEnd`) are formalized as genuine continuous-function endomorphisms in the non-commutative algebra `Module.End 𝕜 C(ℝ, 𝕜)`, alongside their function-level counterparts `Papers.arxiv_2511_09817.volterraIntegral` and `Papers.arxiv_2511_09817.mulCoord` on `ℝ → 𝕜`. Evaluating the iterated coordinate-simplex integral over $t \le x_1 \le \cdots \le x_{n-1} \le x$ (`Papers.arxiv_2511_09817.iteratedCoordSimplex_eq`) and combining with Cauchy's repeated integration formula (`Papers.arxiv_2511_09817.volterraEnd_pow_eq_cauchy`) yields the Bessel normal-ordering formula
   $$(x I)^n = \sum_{k=0}^{n-1} (-1)^k a(n - 1, k)\, x^{n - k} I^{n + k}$$
   for all $n \ge 1$ (`Papers.arxiv_2511_09817.mulXEnd_mul_volterraEnd_pow`), where $a(n, k) = [x^k]\,y_n(x)$ is the canonical Bessel number `Nat.besselNumber` of the Krall–Frink Bessel polynomial `Polynomial.besselPoly`.
2. **Power and exponential applications (Section 3)**:
   - *Power functions (Section 3.1)*: For $\alpha > 0$ and $x \ge 0$ (including $0 < \alpha < 1$ where $t^{\alpha - 1}$ has an integrable singularity at $t = 0$), both the direct polynomial-kernel evaluation via Euler Beta and Gamma functions and the normal-ordered Bessel series expansion of $(x I)^{n+1}(t^{\alpha - 1})(x)$ are proved, yielding the rational generating-function identity
     $$\frac{1}{\alpha(\alpha + 2)\cdots(\alpha + 2n)} = \sum_{k=0}^{n} \frac{(-1)^k a(n, k)}{\alpha(\alpha + 1)\cdots(\alpha + n + k)}$$
     (`Papers.arxiv_2511_09817.inv_prod_add_two_mul_eq_sum_besselNumber`).
   - *Exponential function (Section 3.2)*: Applying $(x I)^{n+1}$ to $e^t$ (`Papers.arxiv_2511_09817.expMap : C(ℝ, ℝ)`) gives the lower incomplete Gamma expansion on $x \ge 0$, the truncated exponential double-sum identity on $\mathbb{R}$, Rosengren's collapse of the Bessel factorial double sum to the alternating double-factorial odd polynomial (`Papers.arxiv_2511_09817.sum_besselNumber_div_factorial_eq_sum_doubleFactorial`), the closed form $x^{n+1} e^x y_n(-1/x) - \sum_{k=0}^n (-1)^{n-k} \frac{(2(n-k)-1)!!}{(2k)!!} x^{2k+1}$ for $x \ne 0$ (`Papers.arxiv_2511_09817.mulXEnd_mul_volterraEnd_pow_expMap_eq_besselPoly`), and the Dobiński-type evaluation at $x = 1$ for $a(n) = y_n(-1)$ (OEIS A000806, `Papers.arxiv_2511_09817.eval_neg_one_besselPoly_eq` and `Papers.arxiv_2511_09817.signedBesselValue_eq_inv_exp_mul`).
3. **Mansour–Schork algebra $\mathscr{A}_{s; h}$ and Volterra realization (Section 4)**: The Mansour–Schork generalized Stirling numbers $\mathfrak{S}_{s; h}(n, k)$ (`Papers.arxiv_2511_09817.mansourSchork`) and the universal two-generator associative algebra $\mathscr{A}_{s; h}$ (`Papers.arxiv_2511_09817.MansourSchorkAlgebra R s h`, realized as the canonical generalized $q$-Weyl algebra `QWeylAlgebra R 1 (-h) s` from `PaperLib.RingTheory.QWeylAlgebra.Basic` with $U V - V U = h U^s$) are formalized over arbitrary commutative rings `R` with explicit `ℂ` specializations. Normal ordering of $(V U)^n$ is proved both for arbitrary Mansour–Schork pairs (`Papers.arxiv_2511_09817.IsMansourSchorkPair.v_mul_u_pow`) and in $\mathscr{A}_{s; h}$ (`Papers.arxiv_2511_09817.MansourSchorkAlgebra.V_mul_U_pow`, `Papers.arxiv_2511_09817.MansourSchorkAlgebra.V_mul_U_pow_complex`). Furthermore, the commutation identity $I x - x I = -I^2$ (`Papers.arxiv_2511_09817.volterraEnd_mul_mulXEnd_sub`) induces faithful algebra isomorphisms $\mathscr{A}_{2; -1} = W_{1, 1, 2}(\mathbb{K}) \simeq_{\mathbb{K}} \mathbb{K}\langle I, x \rangle \subseteq \mathrm{End}_{\mathbb{K}}(C(\mathbb{R}, \mathbb{K}))$ (`Papers.arxiv_2511_09817.volterraSubalgebraAlgEquiv`, `Papers.arxiv_2511_09817.volterraQWeylSubalgebraAlgEquiv`), recovering the Volterra normal-ordering theorem directly from the general Mansour–Schork theorem (`Papers.arxiv_2511_09817.mulXEnd_mul_volterraEnd_pow_of_mansourSchork`).

## Module Structure

| Module | Paper Section(s) | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2511_09817.lean` | Sections 1–4 | Top-level umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2511_09817/Defs.lean` | Sections 1, 2, 4 | Shared definitions: Volterra integral `volterraIntegral`, coordinate multiplier `mulCoord`, coordinate simplex integral `iteratedCoordSimplex`, endomorphisms `volterraEnd` and `mulXEnd`, Mansour–Schork numbers `mansourSchork`, pair predicate `IsMansourSchorkPair` (`IsQWeylPair 1 (-h) s`), and universal algebra `MansourSchorkAlgebra` (`QWeylAlgebra R 1 (-h) s`). |
| `Papers/arxiv_2511_09817/VolterraNormalOrder.lean` | Sections 1, 2, 4 | Simplex integral evaluation, Bessel polynomial coefficient formula, Cauchy repeated integration, Bessel normal ordering of $(x I)^n$, and commutator $I x - x I = -I^2$. |
| `Papers/arxiv_2511_09817/PowerApplication.lean` | Section 3.1 | Power-function evaluations on $t^{\alpha - 1}$ via Euler Beta and Gamma functions and rational generating function Eq. (2). |
| `Papers/arxiv_2511_09817/ExponentialApplication.lean` | Section 3.2 | Exponential evaluations via lower incomplete Gamma, Rosengren's double-sum collapse, Bessel-polynomial closed form, and Dobiński-type identity Eq. (3) for $y_n(-1)$. |
| `Papers/arxiv_2511_09817/MansourSchork.lean` | Sections 1, 4 | Mansour–Schork numbers $\mathfrak{S}_{s; h}(n, k)$, Stirling/Bessel specializations, Weyl differential normal ordering, universal property and normal ordering of $(V U)^n$ in `QWeylAlgebra R 1 (-h) s`, and PBW non-commutativity. |
| `Papers/arxiv_2511_09817/VolterraAlgebra.lean` | Section 4 | Poincaré–Birkhoff–Witt spanning of $\mathscr{A}_{s; h}$, linear independence of $x^j I^m$ on $C(\mathbb{R}, \mathbb{K})$, faithful algebra isomorphisms $\mathscr{A}_{2; -1} = W_{1, 1, 2}(\mathbb{K}) \simeq_{\mathbb{K}} \mathbb{K}\langle I, x \rangle$, and algebraic derivation of $(x I)^n$ normal ordering. |

## Source-to-Lean Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2511_09817`.

| Source Location (`bnmssa3.tex`) | Mathematical Statement / Object | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 1 (lines 60–63) | Classical Stirling normal ordering of $(v u)^n$ under $u v - v u = 1$ | `v_mul_u_pow_eq_sum_stirlingSecond`, `weyl_mulX_derivative_pow`, `mansourSchork_zero_one` |
| Section 1 (line 66) | Volterra integral operator $(I f)(x) = \int_0^x f(t)\,dt$ | `volterraIntegral`, `volterraEnd` |
| Section 1 (line 70) | Bessel numbers $a(n, k) = [x^k]\,y_n(x) = \frac{(n+k)!}{2^k k!(n-k)!}$ | `Nat.besselNumber`, `Polynomial.besselPoly`, `coeff_besselPoly_eq_factorial_div` |
| Section 2, Theorem 2.1, Eq. (1) (lines 79–84, 114) | Normal ordering $(x I)^n = \sum_{k=0}^{n-1} (-1)^k a(n-1, k) x^{n-k} I^{n+k}$ ($n \ge 1$) | `mulXEnd_mul_volterraEnd_pow`, `mulXEnd_mul_volterraEnd_pow_apply` |
| Section 2, Proof (lines 88–111) | Coordinate-simplex integral $\frac{(x^2 - t^2)^{n-1}}{2^{n-1}(n-1)!}$, $(x+t)^{n-1}$ expansion, and Cauchy repeated integration | `iteratedCoordSimplex_eq`, `mulXEnd_mul_volterraEnd_pow_eq_kernel`, `add_pow_eq_sum_sub`, `volterraEnd_pow_eq_cauchy` |
| Section 3.1 (lines 120–151) | Direct Beta/Gamma/rising-product and Bessel-series evaluations of $(x I)^{n+1}(t^{\alpha - 1})(x)$ ($\alpha > 0$, $x \ge 0$) | `mulCoord_volterraIntegral_iterate_succ_rpow_eq_beta`, `mulCoord_volterraIntegral_iterate_succ_rpow_eq_Gamma`, `mulCoord_volterraIntegral_iterate_succ_rpow`, `mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_prod` |
| Section 3.1, Eq. (2) (lines 153–155) | Rational generating function $\frac{1}{\alpha(\alpha+2)\cdots(\alpha+2n)} = \sum_{k=0}^n \frac{(-1)^k a(n, k)}{\alpha(\alpha+1)\cdots(\alpha+n+k)}$ | `inv_prod_add_two_mul_eq_sum_besselNumber` |
| Section 3.2 (lines 158–183) | Exponential evaluations via $\gamma(n+k+1, x)$, Rosengren's double-sum collapse, and Bessel polynomial $y_n(-1/x)$ | `integral_sub_pow_mul_exp`, `mulXEnd_mul_volterraEnd_pow_expMap_eq_lowerIncompleteGamma`, `sum_besselNumber_div_factorial_eq_sum_doubleFactorial`, `mulXEnd_mul_volterraEnd_pow_expMap_eq_besselPoly` |
| Section 3.2, Eq. (3) (lines 184–196) | Dobiński-type identity for $a(n) = y_n(-1)$ (OEIS A000806) at $x = 1$ | `signedBesselValue`, `eval_neg_one_besselPoly_eq`, `signedBesselValue_eq_inv_exp_mul` |
| Section 4 (lines 198–208) | Algebra $\mathscr{A}_{s; h}$ ($U V - V U = h U^s$), Volterra commutator $I x - x I = -I^2$, faithful realization $\mathscr{A}_{2; -1} \simeq \mathbb{K}\langle I, x \rangle$, and deduction of Theorem 2.1 | `MansourSchorkAlgebra`, `volterraEnd_mul_mulXEnd_sub`, `volterraSubalgebraAlgEquiv`, `mulXEnd_mul_volterraEnd_pow_of_mansourSchork` |
| Section 4, Theorem 4.1, Eq. (4) & Proof (lines 209–276) | Normal ordering $(V U)^n = \sum_{k=1}^n \mathfrak{S}_{s; h}(n, k) V^k U^{s(n-k)+k}$ ($n \ge 1$) and inductive identities | `mansourSchork`, `IsMansourSchorkPair.u_pow_mul_v`, `IsMansourSchorkPair.u_pow_mul_v_mul_u`, `IsMansourSchorkPair.v_mul_u_pow`, `MansourSchorkAlgebra.V_mul_U_pow`, `MansourSchorkAlgebra.V_mul_U_pow_complex` |

## Formalization Notes

None.
