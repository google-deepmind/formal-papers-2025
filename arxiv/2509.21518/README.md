# Some series equivalent to the extended Riemann hypothesis for Dedekind zeta functions

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Vincent Nguyen's preprint *"Some series equivalent to the extended Riemann hypothesis for Dedekind zeta functions"* (`arXiv:2509.21518v3`, dated `2025-10-22`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Some series equivalent to the extended Riemann hypothesis for Dedekind zeta functions*
- **Author(s)**: Vincent Nguyen
- **Copyright**: Copyright © 2025 Vincent Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.21518 (`arXiv:2509.21518v3`, dated `2025-10-22`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Faithfulness

Every theorem, lemma, corollary, remark, and target-paper numbered equation (`(1)`, `(3)`–`(6)`; Eq. `(2)` is an external integral of Hu cited in Section 1 for context) in the compiled source (`main.tex`, `arXiv:2509.21518v3`, dated `2025-10-22`) is formalized in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external axioms or unproved hypotheses beyond the conjecture `NumberField.RiemannHypothesis K` (and `_root_.RiemannHypothesis` for $K = \mathbb{Q}$) appearing inside the equivalences. As in Theorem 1 of the paper, `main_result`, `main_result_sigma`, `main_result_dedekindZetaC`, and `main_result_dedekindZetaC_sigma` require no nonvanishing hypothesis at $s = \frac{1}{2}$ because $(s - \frac{1}{2})^{-m}$ in $\mathscr{X}_K(s)$ already cancels any zero at $s = \frac{1}{2}$, whereas `corollary`, `corollary_sigma`, `corollary_dedekindZetaC`, and `corollary_dedekindZetaC_sigma` (Corollary 4) assume $\zeta_K(\frac{1}{2}) \neq 0$ when passing directly to $\xi_K$.

All paper definitions and proofs use canonical types (`NumberField.dedekindXi`, `TauCeti.LFunctions.dedekindZetaC`, `NumberField.RiemannHypothesis`, `riemannXi`, `riemannZeta`, and Hadamard canonical products `Complex.canonicalProduct`), prove exact preservation of zero multiplicities between $\zeta_K$ and $\xi_K$ / $\mathscr{X}_K$ (and between $\zeta$ and $\xi$ for $K = \mathbb{Q}$), and witness the nonvanishing hypothesis of `corollary` on $K = \mathbb{Q}$ (`dedekindZetaC_rat_half_ne_zero`).

## Section-to-Module Mapping

All paper-specific declarations live inside `namespace Papers.arxiv_2509_21518`.

| Paper section / item | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 1, Eq. (1) (functional equation of $\zeta_K$) | `Papers/arxiv_2509_21518/Basic.lean` | `dedekindZetaC_one_sub` |
| Section 1, Eq. (3) (Riemann xi function $\xi$) | `Papers/arxiv_2509_21518/Main.lean` | `riemannXi_eq_formula`, `analyticOrderNatAt_riemannXi_eq_riemannZeta`, `nonzeroZeroDivisor_riemannXi_eq` |
| Section 1, Eq. (5) (Dedekind xi function $\xi_K$) | `Papers/arxiv_2509_21518/Basic.lean` | `dedekindXiFormula`, `dedekindXi_eq_dedekindXiFormula` |
| Section 2: definition, analyticity & zero multiplicities of $\mathscr{X}_K$ | `Papers/arxiv_2509_21518/Basic.lean` | `halfZeroOrder`, `halfZeroOrder_eq_zero_iff`, `halfZeroOrder_eq_analyticOrderNatAt_dedekindZetaC`, `scrX`, `differentiable_scrX`, `scrX_half_ne_zero`, `scrX_zero_ne_zero`, `scrX_eq_zero_iff`, `scrX_eq_zero_iff_dedekindZetaC`, `analyticOrderNatAt_scrX`, `analyticOrderNatAt_dedekindXi_eq_dedekindZetaC`, `nonzeroZeroDivisor_dedekindXi_eq`, `nonzeroZeroDivisor_scrX_eq`, `orderLE_scrX_one` |
| Section 2, Lemma 2 | `Papers/arxiv_2509_21518/Basic.lean` | `even_halfZeroOrder`, `scrX_one_sub`, `scrX_half_sub`, `deriv_scrX_half` |
| Section 2, Lemma 3 | `Papers/arxiv_2509_21518/Basic.lean` | `scrX_conj`, `iteratedDeriv_scrX_conj`, `iteratedDeriv_scrX_im_eq_zero`, `scrX_ofReal_im_eq_zero`, `deriv_deriv_scrX_half_im_eq_zero` |
| Section 2, Eq. (6) (Hadamard product for $\mathscr{X}_K$) | `Papers/arxiv_2509_21518/Hadamard.lean` | `scrX_hadamard_factorization`, `scrX_hadamard_hasProdLocallyUniformlyOn`, `summable_scrX_inv_norm_sq`, `summable_scrX_inv_half_sub_sq` |
| Section 3, logarithmic derivative & series split | `Papers/arxiv_2509_21518/Hadamard.lean` | `exists_hasSum_logDeriv_scrX`, `hasSum_deriv_logDeriv_scrX`, `deriv_logDeriv_scrX_eq`, `deriv_logDeriv_scrX_half`, `deriv_deriv_scrX_half_div_eq_neg_tsum`, `deriv_deriv_scrX_half_div_re_eq_tsum`, `summable_scrX_off_critical_error` |
| Sections 1 & 3, Theorem 1 & Eq. (4) | `Papers/arxiv_2509_21518/Main.lean` | `riemannHypothesis_iff_tsum_inv_norm_sq_eq_scrX_re`, `main_result`, `main_result_sigma`, `main_result_dedekindZetaC`, `main_result_dedekindZetaC_sigma` |
| Section 3, Corollary 4 | `Papers/arxiv_2509_21518/Main.lean` | `corollary`, `corollary_sigma`, `corollary_dedekindZetaC`, `corollary_dedekindZetaC_sigma` |
| Section 3, Remark 5 ($K = \mathbb{Q}$, Suman–Das) | `Papers/arxiv_2509_21518/Main.lean` | `dedekindZetaC_rat_half_ne_zero`, `remark_rat`, `remark_rat_sigma`, `remark_rat_riemannZeta`, `remark_rat_riemannZeta_sigma` |
| Umbrella re-export | `Papers/arxiv_2509_21518.lean` | Imports and re-exports `Basic`, `Hadamard`, and `Main` |

## Companion Complex-Analytic Infrastructure

The paper's logarithmic-derivative differentiation argument uses reusable genus-`1` Hadamard logarithmic-derivative theorems placed in `PaperLib/Analysis/Complex/HadamardFactorization/LogDeriv.lean`, providing locally uniform convergence of logarithmic derivatives of holomorphic infinite products and partial-fraction expansions for order-at-most-`1` entire functions.

## Formalization Notes

None (`arXiv:2509.21518v3`, `main.tex`).
