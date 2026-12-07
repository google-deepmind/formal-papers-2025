# Formalization of `arXiv:2512.14251`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nat Sothanaphan, *"An improved lower bound to Erdos' problem concerning products of distances for fixed diameter"* (`arXiv:2512.14251`, `2025-12-16`), resolving Erdős–Herzog–Piranian's product-of-distances problem (Erdős Problem #1045) for fixed diameter $2$ in even degrees $n = 2m$:

$$\liminf_{m \to \infty} \frac{\Delta_{\max}(2m)}{(2m)^{2m}} \geq C = \exp\!\left(-I \frac{\pi^2}{128}\right) > 1.037 > 1,$$

where

$$I = \int_0^{2\pi} \int_0^{2\pi} \frac{\bigl((1 - \frac{x}{\pi})e^{ix/2} - (1 - \frac{y}{\pi})e^{iy/2}\bigr)^2 (e^{ix} + e^{iy})}{(e^{ix} - e^{iy})^2}\,dx\,dy < 0,$$

achieved by an explicit family of monic degree-$2m$ polynomials of root-set diameter $2$ with $\Delta = C (2m)^{2m} (1 + O(1/m))$.

## Formalization Notes

Source inspected: `main.tex` (`arXiv:2512.14251`, `2025-12-16`), Nat Sothanaphan, *"An improved lower bound to Erdos' problem concerning products of distances for fixed diameter"*.

No mathematical discrepancies were identified in the compiled LaTeX source (`main.tex`); every statement and proof step formalized in `Papers/arxiv_2512_14251/` matches the source directly.

## Source & Attribution

- **Title**: *An improved lower bound to Erdos' problem concerning products of distances for fixed diameter*
- **Author(s)**: Nat Sothanaphan
- **Copyright**: Copyright © 2025 Nat Sothanaphan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.14251 (`arXiv:2512.14251v1`, version `2025-12-16`); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2512_14251` and are exported through `Papers/arxiv_2512_14251.lean`.
- Every result is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- Rather than appealing to an external computer algebra system for $I < 0$ and $C > 1.037$, `IntegralBounds.lean` reduces $I$ to a folded 1D integral on $[0, \pi/4]$ and establishes $\mathrm{Re}(I) < 0$ and $1.037 < C$ via a rigorous $C^2$ midpoint quadrature bound.

## Module Architecture & Source Correspondence

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction, lines 32–41) | `Papers/arxiv_2512_14251/Discriminant.lean` | `polyDiscrAbs`, `polyRootDiam`, `rootFamilyPoly`, `deltaMax`, `polyDiscrAbs_regVertex_even`, `polyDiscrAbs_oddRegVertex`, `tendsto_polyDiscrAbs_oddRegVertex` |
| Section 1 (`prop:lowerBd`, lines 42–51) | `Papers/arxiv_2512_14251/IntegralConstant.lean` | `erdosIntegrand`, `erdosIntegral`, `erdosConst`, `erdosIntegral_im`, `erdosIntegral_re_eq_reduced`, `erdosIntegral_re_eq_cot` |
| Section 1 (`prop:lowerBd`) & Section 4.3.1 | `Papers/arxiv_2512_14251/IntegralBounds.lean` | `erdosIntegral_re_lt_zero`, `one_lt_erdosConst`, `erdosConst_gt_1037`, `erdosSmoothIntegrand`, `exists_riemannSum_erdosIntegrand_bound` |
| Section 3.1 (lines 79–92) & Section 4.1–4.2 (lines 109–124) | `Papers/arxiv_2512_14251/VectorFieldFlow.lean` | `pushAmount`, `deformedVertex`, `erdosVectorField`, `erdosVectorField_neg`, `erdosVectorField_conj`, `flowVertex`, `flowVertex_eq_deformedVertex`, `norm_erdosVectorField_sub_le`, `vertexRatio`, `norm_vertexRatio_le_two` |
| Section 3.1 (line 89) & Section 4.3.3 (lines 159–168) | `Papers/arxiv_2512_14251/FlowDiameter.lean` | `tLowerBound`, `tLowerBound_pos`, `norm_flowVertex_sub_sq`, `norm_flowVertex_zero_sub_half`, `polyRootDiam_flowVertex_eq_two`, `polyRootDiam_deformedVertex_eq_two` |
| Section 4.2 (lines 119–136) & Section 4.3.1–4.3.2 (lines 141–158) | `Papers/arxiv_2512_14251/FlowExpansion.lean` | `log_norm_one_add_approx`, `antipodalIdx`, `vertexRatio_antipodalIdx`, `sum_vertexRatio_eq_zero`, `sum_vertexRatio_cube_eq_zero`, `log_polyDiscrAbs_flowVertex_approx`, `sum_vertexRatio_sq_eq`, `exists_sum_vertexRatio_sq_re_bound` |
| Section 1 (`prop:lowerBd`) & Section 4.3.4 (lines 169–174) | `Papers/arxiv_2512_14251/LowerBound.lean` | `explicit_even_construction_asymptotic`, `tendsto_explicit_even_construction`, `liminf_deltaMax_even_ge`, `proposition_1_lower_bound` (with `liminf` in `EReal`) |
