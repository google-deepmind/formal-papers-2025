# Arnol'd's Limit and the Lagrange Inversion (`arXiv:2507.22743v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Martin Klazar, *Arnol'd's limit and the Lagrange
inversion* (`arXiv:2507.22743v1`).

## Formalization Notes

None.

All mathematical statements and constructions in `limiLagr.tex` (`arXiv:2507.22743v1`, lines 1–205 up to `\end{document}`) hold faithfully as stated and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Note on informal proof prose (`arXiv:2507.22743v1`):
- In the proof of Theorem 2.2 (`\label{thm_main}`, `limiLagr.tex:125–155`), the geometric-series expansion of $(x / f(x))^n$ is written over a finite truncation $\sum_{j=0}^{n-1}$ modulo $x^n$ when extracting $[x^{n-1}]$, and for $n = k$ the leading term is separated cleanly; in Lean (`Papers/arxiv_2507_22743/LagrangeInversion.lean`), the algebraic quotient $u^{-1} - v^{-1} = -(u^{-1} v^{-1})(u - v)$ in `K⟦X⟧` carries out the exact same cancellation across all degrees `< k - 1` and at degree `k - 1` without needing truncation remainders.
- For real functions `arcsin` and `arctan` in Section 2 (`limiLagr.tex:162–168`), Klazar treats $\arcsin(\arctan x)$ and $\arctan(\arcsin x)$ as germs near $0$, where $|\arctan x| \le 1$ and $|x| \le 1$ hold on an open neighborhood of $0$, making the formal compositional inverse identities exact at the Taylor-series level (`Papers.arxiv_2507_22743.sin_tan_arctan_arcsin_eventuallyEq`, `Papers.arxiv_2507_22743.tan_sin_arcsin_arctan_eventuallyEq`).

## Source & Attribution

- **Title**: *Arnol'd's limit and the Lagrange inversion*
- **Author**: Martin Klazar
- **Copyright**: Copyright © 2025 Martin Klazar (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2507.22743> (`arXiv:2507.22743v1`, `math.CA`, July 30, 2025;
  compiled source `limiLagr.tex`; `SOURCE_LICENSE.txt` records the
  source metadata and license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in
  [`Papers/arxiv_2507_22743.lean`](Papers/arxiv_2507_22743/) and
  [`Papers/arxiv_2507_22743/`](.) together with `README.md` are an AI-generated
  formalization adapted from `arXiv:2507.22743v1`, translating the formal power series definitions,
  theorems, proofs, and real-analytic limit derivations into Lean 4. No endorsement by or affiliation
  with the original author or copyright holder is implied.

## Formalization Scope

- **Umbrella module**: [`Papers/arxiv_2507_22743.lean`](Papers/arxiv_2507_22743/)
  (`'Papers.arxiv_2507_22743'`), with every declaration scoped inside
  `namespace Papers.arxiv_2507_22743`.
- **Coverage**: Covers all mathematical definitions, theorems, and derivations in the compiled
  source `limiLagr.tex` (`lines 1–205` up to `\end{document}`):
  1. **Formal Lagrange Inversion & Main Order/Leading-Coefficient Theorem
     (`LagrangeInversion.lean`)**:
     Formalizes compositionally regular series (`Papers.arxiv_2507_22743.IsCompRegular`),
     existence and uniqueness of the compositional inverse $f^{\langle -1 \rangle}$
     (`Papers.arxiv_2507_22743.compInv`,
     `Papers.arxiv_2507_22743.existsUnique_isCompRegular_subst_eq_X`), the Lagrange inversion
     formula both in division-free ring form (`Papers.arxiv_2507_22743.nsmul_coeff_compInv`) and
     as a formal Laurent series coefficient identity over characteristic-zero fields and
     $\mathbb{C}$ (`Papers.arxiv_2507_22743.coeff_compInv_eq_inv_mul_laurentCoeff`,
     `Papers.arxiv_2507_22743.coeff_compInv_eq_inv_mul_laurentCoeff_complex`), the initial
     nonzero coefficient $m(f) = [X^{\mathrm{ord}(f)}] f$
     (`Papers.arxiv_2507_22743.initialCoeff`), and Klazar's main theorem equating
     $\mathrm{ord}(f - g) = \mathrm{ord}(g^{\langle -1 \rangle} - f^{\langle -1 \rangle})$ and
     $m(f - g) = m(g^{\langle -1 \rangle} - f^{\langle -1 \rangle}) \neq 0$ for distinct regular
     series with linear coefficient $1$
     (`Papers.arxiv_2507_22743.order_and_initialCoeff_sub_eq_compInv_sub`,
     `Papers.arxiv_2507_22743.order_and_initialCoeff_sub_eq_compInv_sub_complex`), together with
     the sign-reversal identity `Papers.arxiv_2507_22743.initialCoeff_compInv_sub_eq_neg` and a
     concrete polynomial non-vacuity witness
     (`Papers.arxiv_2507_22743.complex_quadratic_compInv_order_and_initialCoeff_witness`).
  2. **Analytic Taylor Composition, Distinctness at $\pi/2$, and Degree-7 Coefficients
     (`TrigTaylor.lean`)**: Establishes one-variable formal Taylor series composition at $0$
     (`Papers.arxiv_2507_22743.taylorSeries_comp_zero`) and equal-order quotient limits
     (`Papers.arxiv_2507_22743.tendsto_div_of_taylorSeries_order_eq`); real-analyticity of
     $\tan$, $\arcsin$, $\arctan$, and their compositions at $0$ and on $(-\pi/2, \pi/2)$;
     Klazar's boundary-limit argument showing $\lim_{x \to (\pi/2)^-} \tan(\sin x) = \tan 1$ while
     $\sin(\tan x)$ has no limit as $x \to (\pi/2)^-$
     (`Papers.arxiv_2507_22743.not_exists_tendsto_sin_comp_tan_nhdsLT_pi_div_two`), hence
     distinctness of the Taylor series of $\sin(\tan x)$ and $\tan(\sin x)$ at $0$ via the identity
     principle (`Papers.arxiv_2507_22743.taylorSeries_sin_comp_tan_ne_taylorSeries_tan_comp_sin`);
     and the explicit degree-$7$ Taylor expansion
     $\sin(\tan x) - \tan(\sin x) = -\frac{1}{30} x^7 + o(x^7)$
     (`Papers.arxiv_2507_22743.order_taylorSeries_sin_tan_sub_tan_sin`,
     `Papers.arxiv_2507_22743.coeff_seven_taylorSeries_sin_tan_sub_tan_sin`).
  3. **Arnol'd's Limit & Degree-7 Asymptotics (`ArnoldLimit.lean`)**: Identifies the formal Taylor
     series of $\arctan(\arcsin x)$ and $\arcsin(\arctan x)$ at $0$ with the compositional inverses
     of those of $\sin(\tan x)$ and $\tan(\sin x)$
     (`Papers.arxiv_2507_22743.arctanArcsinSeries_eq_compInv`,
     `Papers.arxiv_2507_22743.arcsinArctanSeries_eq_compInv`), proves equality of order and
     nonzero leading coefficient for Arnol'd's numerator and denominator purely from Lagrange
     inversion and the $\pi/2$ distinctness argument
     (`Papers.arxiv_2507_22743.taylorSeries_sin_tan_sub_tan_sin_order_and_initialCoeff_eq`),
     deduces Arnol'd's limit
     $\lim_{x \to 0} \frac{\sin(\tan x) - \tan(\sin x)}{\arcsin(\arctan x) - \arctan(\arcsin x)} = 1$
     (`Papers.arxiv_2507_22743.tendsto_arnold_quotient`), and derives the matching
     $-\frac{1}{30} x^7 + o(x^7)$ little-$o$ asymptotics for both numerator and denominator
     (`Papers.arxiv_2507_22743.isLittleO_sin_tan_sub_tan_sin_sub_neg_one_div_thirty`,
     `Papers.arxiv_2507_22743.isLittleO_arcsin_arctan_sub_arctan_arcsin_sub_neg_one_div_thirty`).

## Module Overview

| Module | Source section (`limiLagr.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2507_22743.lean`](Papers/arxiv_2507_22743/) | Umbrella module | Re-exports all three sub-modules |
| [`LagrangeInversion.lean`](Papers/arxiv_2507_22743/LagrangeInversion.lean) | Section 2 (`lines 76–160`), `\label{thm_main}` | `Papers.arxiv_2507_22743.IsCompRegular`, `Papers.arxiv_2507_22743.compInv`, `Papers.arxiv_2507_22743.existsUnique_isCompRegular_subst_eq_X`, `Papers.arxiv_2507_22743.divXUnit`, `Papers.arxiv_2507_22743.nsmul_coeff_compInv`, `Papers.arxiv_2507_22743.coeff_compInv_eq_inv_mul_laurentCoeff`, `Papers.arxiv_2507_22743.coeff_compInv_eq_inv_mul_laurentCoeff_complex`, `Papers.arxiv_2507_22743.initialCoeff`, `Papers.arxiv_2507_22743.order_sub_eq_order_compInv_sub`, `Papers.arxiv_2507_22743.initialCoeff_sub_eq_initialCoeff_compInv_sub`, `Papers.arxiv_2507_22743.order_and_initialCoeff_sub_eq_compInv_sub`, `Papers.arxiv_2507_22743.order_and_initialCoeff_sub_eq_compInv_sub_complex`, `Papers.arxiv_2507_22743.initialCoeff_compInv_sub_eq_neg`, `Papers.arxiv_2507_22743.complex_quadratic_compInv_order_and_initialCoeff_witness` |
| [`TrigTaylor.lean`](Papers/arxiv_2507_22743/TrigTaylor.lean) | Section 1 (`lines 63–67`), Section 2 (`lines 162–168`) | `Papers.arxiv_2507_22743.taylorSeries_comp_zero`, `Papers.arxiv_2507_22743.isLittleO_sub_coeff_order_mul_pow_of_taylorSeries_ne_zero`, `Papers.arxiv_2507_22743.tendsto_div_of_taylorSeries_order_eq`, `Papers.arxiv_2507_22743.analyticAt_arcsin_zero`, `Papers.arxiv_2507_22743.analyticAt_arctan_zero`, `Papers.arxiv_2507_22743.analyticOnNhd_sin_comp_tan_Ioo`, `Papers.arxiv_2507_22743.analyticOnNhd_tan_comp_sin_Ioo`, `Papers.arxiv_2507_22743.tendsto_tan_comp_sin_pi_div_two`, `Papers.arxiv_2507_22743.not_exists_tendsto_sin_comp_tan_nhdsLT_pi_div_two`, `Papers.arxiv_2507_22743.taylorSeries_sin_comp_tan_ne_taylorSeries_tan_comp_sin`, `Papers.arxiv_2507_22743.order_taylorSeries_sin_tan_sub_tan_sin`, `Papers.arxiv_2507_22743.coeff_seven_taylorSeries_sin_tan_sub_tan_sin` |
| [`ArnoldLimit.lean`](Papers/arxiv_2507_22743/ArnoldLimit.lean) | Abstract (`lines 41–46`), Section 1 (`lines 57–67`), Section 2 (`lines 161–168`) | `Papers.arxiv_2507_22743.sinTanSeries`, `Papers.arxiv_2507_22743.tanSinSeries`, `Papers.arxiv_2507_22743.arctanArcsinSeries`, `Papers.arxiv_2507_22743.arcsinArctanSeries`, `Papers.arxiv_2507_22743.arctanArcsinSeries_eq_compInv`, `Papers.arxiv_2507_22743.arcsinArctanSeries_eq_compInv`, `Papers.arxiv_2507_22743.taylorSeries_sin_tan_sub_tan_sin_order_and_initialCoeff_eq`, `Papers.arxiv_2507_22743.eventually_arcsin_arctan_sub_arctan_arcsin_ne_zero`, `Papers.arxiv_2507_22743.tendsto_arnold_quotient`, `Papers.arxiv_2507_22743.order_taylorSeries_arcsin_arctan_sub_arctan_arcsin`, `Papers.arxiv_2507_22743.coeff_seven_taylorSeries_arcsin_arctan_sub_arctan_arcsin`, `Papers.arxiv_2507_22743.isLittleO_sin_tan_sub_tan_sin_sub_neg_one_div_thirty`, `Papers.arxiv_2507_22743.isLittleO_arcsin_arctan_sub_arctan_arcsin_sub_neg_one_div_thirty` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2507_22743'
```
