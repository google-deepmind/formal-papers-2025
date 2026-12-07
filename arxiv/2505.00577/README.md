# Topologically Conjugate Classification of Diagonal Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Topologically conjugate classification of diagonal operators*
- **Author(s)**: Yue Xin, Bingzhe Hou
- **Copyright**: Copyright © 2025 Yue Xin, Bingzhe Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00577 (`arXiv:2505.00577v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete formalization in Lean 4 of Yue Xin and Bingzhe Hou, *Topologically conjugate classification of diagonal operators* (`arXiv:2505.00577`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For $1 \le p < \infty$, let $\ell^p = \ell^p(\mathbb{N}, \mathbb{C})$ (`lp (fun _ : ℕ ↦ ℂ) p` with `[Fact (1 ≤ p)]` and `p ≠ ⊤`), and let $D_{\mathfrak{W}} : \ell^p \to \ell^p$ be the bounded diagonal operator induced by a bounded sequence $\mathfrak{W} = \{w_n\}_{n \ge 0}$ of complex numbers. The formalization establishes:

1. **A class of nonlinear self-homeomorphisms on $\ell^p$** (`Section 2`): For any bounded real sequence $\mathfrak{S} = \{s_n\}$ with $s_n \ge 1$, the map
   $$(h^{\mathfrak{S}}_p(x))_n = \frac{x_n}{|x_n|} \left(\left(\sum_{k=n}^{\infty} |x_k|^p\right)^{s_n} - \left(\sum_{k=n+1}^{\infty} |x_k|^p\right)^{s_n}\right)^{1/p}$$
   is a well-defined homeomorphism from $\ell^p$ onto itself (`nonlinearHomeomorph`), intertwining $\rho I$ with $D_{\{\rho^{s_n}\}}$ for $\rho > 0$.
2. **Modulus reduction** (`Lemma rotation`): If $|w_n| \neq 1$ for every $n$, then $D_{\mathfrak{W}}$ is topologically conjugate to $D_{|\mathfrak{W}|}$ via the coordinatewise radial phase twist $F_{\mathfrak{W}}$, whereas at $|w_n| = 1$ conjugacy can fail (illustrated by $w_n = -1$).
3. **Topological conjugacy classification** (`Theorem TCCD`, `Corollary TCCD01`, `Proposition NTC`):
   - If $\inf_n |w_n| > 1$, then $D_{\mathfrak{W}}$ is topologically conjugate to $2I$.
   - If $\inf_n |w_n| > 0$ and $\sup_n |w_n| < 1$, then $D_{\mathfrak{W}}$ is topologically conjugate to $\frac{1}{2}I$.
   - If $\inf_n |w_n| = 1$ and $\inf_n |t_n| > 1$, then $D_{\mathfrak{W}}$ and $D_{\mathfrak{T}}$ are not topologically conjugate (in particular, $D_{\mathfrak{W}}$ for $w_n = 1 + 1/(n+1)$ is not topologically conjugate to $2I$).

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2505_00577` and are re-exported by [`Papers/arxiv_2505_00577.lean`](Papers/arxiv_2505_00577/):

| Source Section / Statement | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`§1`, topological conjugacy & $D_{\mathfrak{W}}$) | [`Defs.lean`](Papers/arxiv_2505_00577/Defs.lean) | `IsTopologicallyConjugate`, `isTopologicallyConjugate_iff_comp_symm`, `diagonalOp`, `absSeq`, `tailSum`, `unitPhase`, `nonlinearCoord` |
| Section 2 (`Lemma guji`, `Lemma yasuo`, `Lemma welldefined`) | [`NonlinearEstimates.lean`](Papers/arxiv_2505_00577/NonlinearEstimates.lean) | `rpow_sub_rpow_bounds`, `rpow_add_rpow_lipschitz`, `IsValidExponentSeq`, `nonlinearMap`, `norm_nonlinearMap_le_of_norm_rpow_le_half`, `norm_nonlinearMap_ge_of_norm_rpow_le_half`, `norm_nonlinearMap_bounds_of_norm_rpow_gt_half` |
| Section 2 (`Lemma continuous`, `Lemma CtoC`, `Key Lemma`) | [`Homeomorphism.lean`](Papers/arxiv_2505_00577/Homeomorphism.lean) | `continuous_nonlinearMap`, `cauchySeq_of_cauchySeq_nonlinearMap`, `nonlinearMap_bijective`, `nonlinearHomeomorph`, `isTopologicallyConjugate_rpow_smul_diagonalOp_absSeq` |
| Section 3 (`Lemma rotation` & Remark) | [`RotationConjugacy.lean`](Papers/arxiv_2505_00577/RotationConjugacy.lean) | `radialPhaseTwist`, `rotationHomeomorph`, `isTopologicallyConjugate_diagonalOp_absSeq`, `not_isTopologicallyConjugate_neg_one_smul_id` |
| Section 3 (`Theorem TCCD`, Remark 3.4, `Corollary TCCD01`, `Proposition NTC`, Example) | [`Classification.lean`](Papers/arxiv_2505_00577/Classification.lean) | `isTopologicallyConjugate_two_smul_of_one_lt_iInf`, `coordSq_memℓp`, `coordSqMap`, `not_surjective_coordSq_on_lp`, `isTopologicallyConjugate_half_smul_of_pos_iInf_of_iSup_lt_one`, `not_isTopologicallyConjugate_of_iInf_eq_one`, `example_not_isTopologicallyConjugate_two_smul` |

## Formalization Notes

- **0-based sequence indexing**: The source paper indexes sequences in $\ell^p$ starting at $n = 1$ ($\{w_n\}_{n=1}^{\infty}$), whereas Mathlib's `lp (fun _ : ℕ ↦ ℂ) p` uses 0-based `ℕ`-indexing. All statements translate canonically under this shift (for example, the Section 3 Example sequence $w_n = 1 + 1/n$ for $n \ge 1$ is formalized as $w_n = 1 + 1/(n + 1)$ for $n \in \mathbb{N}$ in `example_not_isTopologicallyConjugate_two_smul`).
- **Section 3 Remark 3.4 (`coordSqMap` and `not_surjective_coordSq_on_lp`)**: Remark 3.4 observes that the naive coordinatewise power map $\pi_n(h(x)) = (x_n/|x_n|)|x_n|^{s_n}$ does not furnish a topological conjugacy on infinite-dimensional $\ell^p$, commenting that $h$ is not continuous on $\ell^p$. For bounded exponents $s_n \ge 1$ (exemplified here by $s_n = 2$), the coordinatewise map actually preserves $\ell^p$ (`coordSq_memℓp`, packaged as `coordSqMap : lp (fun _ : ℕ ↦ ℂ) p → lp (fun _ : ℕ ↦ ℂ) p`), and the obstruction to being a self-homeomorphism is failure of surjectivity onto $\ell^p$ (`not_surjective_coordSq_on_lp`; equivalently, its formal inverse with exponents $1/s_n$ does not map $\ell^p$ into $\ell^p$).
- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
