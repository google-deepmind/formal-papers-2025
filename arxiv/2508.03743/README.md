# On a BBP-type formula for $\pi^2$ in the golden ratio base

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a BBP-type formula for $\pi^2$ in the golden ratio base*
- **Author(s)**: Benoit Cloitre
- **Copyright**: Copyright © 2025 Benoit Cloitre (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03743 (`arXiv:2508.03743v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository entry formalizes all definitions, intermediate lemmas, main theorems, remarks, and appendix evaluations in `arXiv:2508.03743v1` (`BBP_golden_V19.tex`, lines 1–359) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2508_03743` and are formulated directly on canonical upstream types:
- `Real.goldenRatio` (`Mathlib.NumberTheory.Real.GoldenRatio`) for $\phi = \frac{1+\sqrt{5}}{2}$,
- `riemannZeta` (`Mathlib.NumberTheory.LSeries.RiemannZeta`) for $\zeta(3)$, and
- `TauCeti.Polylog.polylog` (`TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic`) for $\mathrm{Li}_s(z)$.

### Main Formalized Results

1. **BBP-type formula for $\pi^2$ (Theorem 1, Eq. (3))**:
   $$\frac{\pi^2}{50} = \sum_{k=0}^{\infty} \frac{1}{\phi^{5k}} \left( \frac{\phi^{-2}}{(5k+1)^2} - \frac{\phi^{-1}}{(5k+2)^2} - \frac{\phi^{-2}}{(5k+3)^2} + \frac{\phi^{-5}}{(5k+4)^2} + \frac{2\phi^{-5}}{(5k+5)^2} \right)$$
   (`Papers.arxiv_2508_03743.bbp_formula_pi_sq`).

2. **Machin-like formula for $\zeta(3)$ (Theorem 2)**:
   $$\zeta(3) = \frac{5}{4}M_3(\phi^{-2}) + \Big( M_2(\phi^{-1}) + M_2(\phi^{-2}) \Big) M_1(\phi^{-2}) + \frac{7}{6} \Big( M_1(\phi^{-2}) \Big)^3$$
   where $M_s(w) = \sum_{j=0}^{\infty} 5^{-sj} \sum_{r=1}^{4} \sum_{k=0}^{\infty} \frac{(w^{5^j})^{5k+r}}{(5k+r)^s}$ for $\lVert w \rVert < 1$ (`Papers.arxiv_2508_03743.machin_formula_riemannZeta_three`).

## Section-to-Module Mapping

| Paper Section (`BBP_golden_V19.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Polylogarithm & dilogarithm functional equations, Lemma 1, Eqs. (1)–(2)) | `Papers.arxiv_2508_03743.Preliminaries` | `polylog_eq_tsum`, `dilogarithm_landen`, `dilogarithm_inversion` |
| Section 2.2 (Golden ratio & regular pentagon, Figure 1) | `Papers.arxiv_2508_03743.Preliminaries` | `pentagonRoot`, `keyPentagonPoint`, `cos_pi_div_five`, `cos_two_pi_div_five` |
| Section 3 (Theorem 1, Eq. (3)) & Section 4 (Lemma 2, Figure 2, Lemma 3 / Eq. (4), Table 1, Remark) | `Papers.arxiv_2508_03743.PiSquaredBBP` | `one_sub_keyPentagonPoint`, `norm_one_sub_keyPentagonPoint`, `arg_one_sub_keyPentagonPoint`, `tsum_cos_two_pi_mul_div_five_div_goldenRatio_pow_mul_sq`, `cos_two_pi_mul_five_residues`, `bbpPiSqTerm`, `bbp_formula_pi_sq`, `bbp_fifth_term_eq_polylog_two` |
| Section 3 (Theorem 2), Section 5 (Lemma 4, Lemma 5), & Appendix A (Eqs. (5)–(6)) | `Papers.arxiv_2508_03743.Preliminaries`, `Papers.arxiv_2508_03743.ZetaThreeMachin` | `polylog_one_inv_goldenRatio_sq`, `polylog_two_inv_goldenRatio_sq`, `polylog_two_inv_goldenRatio`, `pi_sq_eq_polylog_goldenRatio`, `hierarchicalSeries`, `polylog_eq_hierarchicalSeries`, `polylog_three_inv_goldenRatio_sq`, `machin_formula_riemannZeta_three` |

## Formalization Notes

- **Exact slit-plane domains in Lemma 1 (`dilogarithm_landen`, `dilogarithm_inversion`)**: In Section 2.1, Lemma 1 states Landen's reflection identity (Eq. (1)) and the inversion formula (Eq. (2)) informally for $|z| \le 1$ with $z \neq 0, 1$. In Lean, `Papers.arxiv_2508_03743.dilogarithm_landen` and `Papers.arxiv_2508_03743.dilogarithm_inversion` replace this informal condition with the exact slit-plane domains where the principal branches of $\mathrm{Li}_2$ and $\ln$ are analytic:
  - `z ∈ Complex.slitPlane` and `1 - z ∈ Complex.slitPlane` (i.e., $z, 1 - z \in \mathbb{C} \setminus (-\infty, 0]$) for `dilogarithm_landen`, and
  - `-z ∈ Complex.slitPlane` (i.e., $-z \in \mathbb{C} \setminus (-\infty, 0]$, equivalently $z \in \mathbb{C} \setminus [0, \infty)$) for `dilogarithm_inversion`.

  This formulation generalizes both identities beyond the closed unit disk $|z| \le 1$ while excluding the real principal-branch cut intervals $[-1, 0)$ (where $1 - z \in (1, 2]$ lies on the branch cut of $\mathrm{Li}_2$ and $z$ lies on the branch cut of $\ln$) and $(0, 1)$ (where $1/z \in (1, \infty)$ lies on the branch cut of $\mathrm{Li}_2$ and $-z$ lies on the branch cut of $\ln$). Downstream proofs only invoke `dilogarithm_landen` at $z = \phi^{-1} e^{2\pi i / 5}$ and its conjugate $\bar{z}$, both of which lie strictly in `Complex.slitPlane` together with $1 - z$ and $1 - \bar{z}$.
- **Self-contained proof of the trilogarithm evaluation (Lemma 5, item 1)**: Whereas the paper cites Lewin for $\mathrm{Li}_3(\phi^{-2}) = \frac{4}{5}\zeta(3) + \frac{2}{3}(\ln \phi)^3 - \frac{2}{15}\pi^2 \ln \phi$, the formalization proves `Papers.arxiv_2508_03743.polylog_three_inv_goldenRatio_sq` from scratch via Landen's trilogarithm functional equation and trilogarithm duplication.
