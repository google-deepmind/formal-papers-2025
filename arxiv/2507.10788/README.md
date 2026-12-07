# Formalization of `arXiv:2507.10788v1`: *A note on the Muckenhoupt class $A_1(\mathbb{R})$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on the Muckenhoupt class $A_1(\mathbb{R})$*
- **Author(s)**: Eleftherios N. Nikolidakis, Andreas G. Tolias
- **Copyright**: Copyright © 2025 Eleftherios N. Nikolidakis, Andreas G. Tolias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10788 (`arXiv:2507.10788v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Eleftherios N. Nikolidakis and Andreas G. Tolias, *"A note on the Muckenhoupt class $A_1(\mathbb{R})$"* (`arXiv:2507.10788v1`, `weights.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper establishes the sharp reverse Hölder inequality for one-dimensional Muckenhoupt $A_1$ weights: for every $c > 1$, every positive integrable weight $\varphi \in A_1((0, 1), c)$, every non-degenerate subinterval $I \subseteq (0, 1)$, and every exponent $p \in [1, \frac{c}{c - 1})$,
$$\frac{1}{|I|} \int_I \varphi(x)^p\,dx \le \frac{1}{c^{p - 1}(c + p - c p)} \left(\frac{1}{|I|} \int_I \varphi(x)\,dx\right)^p,$$
and shows that both the constant and the integrability exponent threshold $\frac{c}{c - 1}$ are best possible via the extremal weight $\varphi_c(t) = t^{-1 + 1/c}$. (Equation (1.4) in Section 1 is background from Bojarski–Sbordone–Wik [2] on decreasing rearrangements, which the paper's direct proof bypasses.)

## Module Map

| Module | Contents | Source Reference |
|:--- |:--- |:--- |
| `Papers.arxiv_2507_10788.Basic` | Interval Hardy–Littlewood maximal function $\mathcal{M}_J\varphi$, $A_1(J, c)$ definitions (over open and general order-connected subintervals), equivalence with `MeasureTheory.IsMuckenhouptOneWith` and $\mathcal{M}_J\varphi \le c\varphi$ a.e., attainment of the minimum constant $[\varphi]_{A_1}^J$, and affine rescaling on subintervals. | Section 1, Equations (1.1)–(1.3) |
| `Papers.arxiv_2507_10788.LevelSetBound` | Openness of superlevel sets $E_\lambda = \{x \in (0, 1) : \mathcal{M}\varphi(x) > \lambda\}$, decomposition into countably many open connected components, and the sharp bound $\int_{E_\lambda} \varphi(x)\,dx \le \lambda |E_\lambda|$. | Section 2, Equation (2.1) |
| `Papers.arxiv_2507_10788.MaximalCalculus` | Calculus lower bound for $h_y(t) = p y t^{p - 1} - (p - 1) t^p$ and Lebesgue differentiation inequalities $\varphi(x) \le \mathcal{M}\varphi(x) \le c \varphi(x)$ almost everywhere on $(0, 1)$. | Section 2, Equations (2.7) and (2.8) |
| `Papers.arxiv_2507_10788.MaximalLayerCake` | Truncated layer-cake identity and Tonelli/Fubini superlevel identity for $\min(\mathcal{M}\varphi(x), N)$, yielding $\int_0^1 h_{\varphi(x)}(\min(\mathcal{M}\varphi(x), N))\,dx \le (\int_0^1 \varphi)^p$. | Section 2, Equations (2.2)–(2.6) |
| `Papers.arxiv_2507_10788.Sharpness` | Exact $A_1$ constant $[\varphi_c]_{A_1} = c$, exact $L^p$ equality and best-constant optimality for $p < \frac{c}{c - 1}$, and non-integrability for $p \ge \frac{c}{c - 1}$ for $\varphi_c(t) = t^{-1 + 1/c}$. | Section 1, Equation (1.5) & Section 2 |
| `Papers.arxiv_2507_10788.ReverseHolder` | Passage to the limit $N \to \infty$ via Fatou's lemma, affine rescaling to all non-degenerate subintervals $I \subseteq (0, 1)$, Theorem 1.1 (`muckenhouptOne_reverseHolder_and_sharpness`), and an explicit non-vacuity witness (`nonvacuity_reverseHolder`). | Section 1, Theorem 1.1 (Equation (1.5)) & Section 2, Equation (2.9) |
| `Papers.arxiv_2507_10788` | Root entry point re-exporting all modules above. | Entire paper |

## Main Declarations

- `Papers.arxiv_2507_10788.isEssInfA1On_iff_isMuckenhouptOneWith`, `Papers.arxiv_2507_10788.isEssInfA1On_iff_ae_intervalMaximalFunction_le`, `Papers.arxiv_2507_10788.isEssInfA1On_iff_ordConnected`, and `Papers.arxiv_2507_10788.isEssInfA1On_essInfA1Const`: equivalence between the essential-infimum $A_1$ condition (Equation (1.1) over open or general order-connected subintervals) and the maximal-function characterization (Equation (1.3)), together with attainment of the minimum constant $[\varphi]_{A_1}$.
- `Papers.arxiv_2507_10788.setIntegral_superlevelSet_le`: the key level-set estimate $\int_{E_\lambda} \varphi(x)\,dx \le \lambda |E_\lambda|$ (Equation (2.1)).
- `Papers.arxiv_2507_10788.integral_auxWeightPoly_truncMaximal_le`: the truncated integral inequality (Equation (2.6)).
- `Papers.arxiv_2507_10788.sharpness_reverseHolder`, `Papers.arxiv_2507_10788.best_constant_reverseHolder`, and `Papers.arxiv_2507_10788.not_integrableOn_extremalWeight_rpow_of_ge`: sharpness of the constant and exponent range on $\varphi_c(t) = t^{-1 + 1/c}$.
- `Papers.arxiv_2507_10788.reverseHolder_Ioo_sub`, `Papers.arxiv_2507_10788.reverseHolder_ordConnected_sub`, `Papers.arxiv_2507_10788.muckenhouptOne_reverseHolder_and_sharpness`, and `Papers.arxiv_2507_10788.nonvacuity_reverseHolder`: Theorem 1.1 (establishing Equation (1.5)), combining the sharp reverse Hölder inequality on all non-degenerate subintervals $I \subseteq (0, 1)$, extremal sharpness and constant optimality, optimal $L^p$-integrability range, and a concrete non-constant witness.
