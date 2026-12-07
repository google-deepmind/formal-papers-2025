# On the Eigenvectors of the 5D Discrete Fourier Transform Number Operator in Newtonian Basis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below apply to the compiled source of Natig Atakishiyev, *"On the eigenvectors of the 5D discrete Fourier transform number operator in Newtonian basis"*, `arXiv:2501.00148v1` (2024-12-30).

---

### 1. Normalization constant in Eq. `(\ref{f4})` (Section 3, Step $5^\circ$)

- **Source location**: Section 3, Step $5^\circ$, Eq. `(\ref{f4})`, `arXiv:2501.00148v1`.
- **Note**: Eq. `(\ref{f4})` writes
  $$f_4 = \frac{1}{\sqrt{\lambda_2 \lambda_4}}\,\bigl(2,\, c_2 - 2 s_1,\, 2 s_1 - c_2 + 2 c_1,\, 2 s_1 - c_2 + 2 c_1,\, c_2 - 2 s_1\bigr)^{\intercal}$$
  and states that $f_4$ is of unit length. Because
  $$4 + 2(c_2 - 2s_1)^2 + 2(2s_1 - c_2 + 2c_1)^2 = 16\,\lambda_2\lambda_4,$$
  the vector written in Eq. `(\ref{f4})` has Euclidean norm $4$ (squared norm $16$), missing a factor of $4$ in the denominator.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2501_00148.errata_f4_paper_norm` in [`Section3Errata.lean`](Papers/arxiv_2501_00148/Section3Errata.lean) proves `f₄PaperRaw = (4 : ℂ) • f₄` and `star f₄PaperRaw ⬝ᵥ f₄PaperRaw = 16`.
  - Sharp amended statement: `Papers.arxiv_2501_00148.f₄` (with prefactor $(4\sqrt{\lambda_2\lambda_4})^{-1}$) satisfies `inner_f₄_f₄ : star f₄ ⬝ᵥ f₄ = 1` and `vVec_eq_sqrt_eigval_four_smul_f₄ : vVec = (Real.sqrt (eigval 4) : ℂ) • f₄`.

---

### 2. Normalization constants and $f_2$ sign in Remark 1, Eq. `(\ref{f0-3})` (Section 3)

- **Source location**: Section 3, Remark 1, Eq. `(\ref{f0-3})`, `arXiv:2501.00148v1`.
- **Note**: Eq. `(\ref{f0-3})` writes the four unit-length eigenvectors $f_0, f_1, f_2, f_3$ as
  $$f_0 = \frac{2}{\sqrt{\lambda_2\lambda_4}}(s_1 - 2c_2, 1+s_2, 1, 1, 1+s_2)^{\intercal},\qquad f_1 = \frac{1}{\sqrt{2\lambda_2}}(0, s_1 - c_2, 1, -1, c_2 - s_1)^{\intercal},$$
  $$f_2 = \frac{1}{\sqrt{\lambda_2\lambda_3}}(2, c_2, c_2, c_2, c_2)^{\intercal},\qquad f_3 = \frac{1}{\sqrt{2\lambda_3}}(0, -(s_1 + c_2), 1, -1, s_1 + c_2)^{\intercal}.$$
  Their squared Euclidean norms are $16, 4, 16, 4$ (norms $4, 2, 4, 2 \ne 1$), respectively; the denominators are missing factors of $4, 2, 4, 2$. Moreover, since $c_1 c_2 = -1$ and $2\sqrt{\lambda_2\lambda_3} = s_1$, the expression for $f_2$ in Eq. `(\ref{f0-3})` equals $-4\,f_2$ for the vector $f_2 = (2s_2)^{-1}(-2c_1, 1, 1, 1, 1)^{\intercal}$ of Eq. `(\ref{f2})` (reversing the overall sign in addition to the factor of $4$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2501_00148.errata_f03_paper_norms` in [`Section3Errata.lean`](Papers/arxiv_2501_00148/Section3Errata.lean) proves that the four raw vectors in Eq. `(\ref{f0-3})` have squared inner products $16, 4, 16, 4$ (with `f₂Paper = (-4 : ℂ) • f₂`).
  - Sharp amended statements: `f₀_def`, `f₁_eq_eigval_form`, `f₂_eq_eigval_form` (using $-(4\sqrt{\lambda_2\lambda_3})^{-1}$), and `f₃_eq_eigval_form` in [`HigherEigenvectors.lean`](Papers/arxiv_2501_00148/HigherEigenvectors.lean) give `(f_k, f_l) = δ_{k,l}` (`eigenvec_orthonormal`).

---

### 3. Intermediate matrix entry $(4, 3)$ and scalar prefactor in Eq. `(\ref{A(int)f3F})` (Section 3, Step $5^\circ$)

- **Source location**: Section 3, Step $5^\circ$, Eq. `(\ref{A(int)f3F})`, `arXiv:2501.00148v1`.
- **Note**: Eq. `(\ref{A(int)f3F})` contains two typographical discrepancies when rewriting $\frac{1}{\sqrt{2}}(X_5 + s_2^{-1}\mathcal{B}^{(a)}) f_3 = v$:
  1. In the fifth row, fourth column (0-indexed entry $(4, 3)$) of the intermediate $5\times 5$ matrix $s_2 X_5 + \mathcal{B}^{(a)}$, Eq. `(\ref{A(int)f3F})` prints $-1$ instead of $+1$ (whereas $\mathcal{B}^{(a)}_{4, 3} = 1$ in Eq. `(\ref{macABa})`), breaking $P_d$-symmetry of the resulting vector.
  2. Eq. `(\ref{A(int)f3F})` writes the scalar prefactor before the matrix as $(2 c_1 s_2 \sqrt{2\lambda_3})^{-1}$ while equating the product to $v$ (`\ref{v}`). Since $f_3 = (2\sqrt{s_2(s_2-1)})^{-1}(0, 1-s_2, c_1, -c_1, s_2-1)^{\intercal}$ and $2 c_1^2 \lambda_3 = s_2(s_2 - 1)$, one has $2\sqrt{s_2(s_2-1)} = 2\sqrt{2}\,c_1\sqrt{\lambda_3}$, so combining with $1/\sqrt{2}$ in Eq. `(\ref{A(int)f3})` yields $(4 c_1 s_2 \sqrt{\lambda_3})^{-1}$ rather than $(2 c_1 s_2 \sqrt{2\lambda_3})^{-1}$ (differing by a factor of $\sqrt{2}$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2501_00148.errata_A5_transpose_f3_prefactor` in [`Section3Errata.lean`](Papers/arxiv_2501_00148/Section3Errata.lean) proves both that the printed expression in Eq. `(\ref{A(int)f3F})` is not $P_d$-symmetric (`¬ IsPdSymmetric (...)` and `≠ vVec`) and that after correcting entry $(4, 3)$ from $-1$ to $+1$, the printed prefactor $(2 c_1 s_2 \sqrt{2\lambda_3})^{-1}$ yields `(Real.sqrt 2 : ℂ) • vVec ≠ vVec`.
  - Sharp amended statement: `A₅_transpose_mulVec_f₃` in [`HigherEigenvectors.lean`](Papers/arxiv_2501_00148/HigherEigenvectors.lean) establishes $A_5^{\intercal} f_3 = v$.

---

### 4. Scalar factor in Eqs. `(\ref{A5g2})` and `(\ref{lambda4})` (Section 3, Step $5^\circ$)

- **Source location**: Section 3, Step $5^\circ$, Eqs. `(\ref{A5g2})` and `(\ref{lambda4})`, `arXiv:2501.00148v1`.
- **Note**: Eq. `(\ref{A5g2})` writes $A_5 v = \frac{1}{\sqrt{2}}(7 - c_1 - c_1 s_2)\,f_3$ and Eq. `(\ref{lambda4})` deduces $A_5^{\intercal} A_5 v = \frac{1}{\sqrt{2}}(7 - c_1 - c_1 s_2)\,v = \lambda_4 v$ with $\lambda_4 = [7 - c_1(1 + s_2)]/2$. Because $\frac{1}{\sqrt{2}}(7 - c_1 - c_1 s_2) = \sqrt{2}\,\lambda_4 \ne \lambda_4$, the factor $1/\sqrt{2}$ in Eqs. `(\ref{A5g2})` and `(\ref{lambda4})` should be $1/2$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2501_00148.errata_A5_v_prefactor` in [`Section3Errata.lean`](Papers/arxiv_2501_00148/Section3Errata.lean) proves `((Real.sqrt 2 : ℝ)⁻¹) * (7 - c 1 - c 1 * s 2) = Real.sqrt 2 * eigval 4` and `((Real.sqrt 2 : ℝ)⁻¹) * (7 - c 1 - c 1 * s 2) ≠ eigval 4`.
  - Sharp amended statements: `A₅_mulVec_vVec : A₅.mulVec vVec = (eigval 4 : ℂ) • f₃` and `N₅_mulVec_vVec : N₅.mulVec vVec = (eigval 4 : ℂ) • vVec` in [`HigherEigenvectors.lean`](Papers/arxiv_2501_00148/HigherEigenvectors.lean).

---

### 5. Numerical factor in the eigenvalue formula for $\eta$ (Section 4, Step $1^\circ$)

- **Source location**: Section 4, Step $1^\circ$, inline formula immediately following Eq. `(\ref{gn})`, `arXiv:2501.00148v1`.
- **Note**: Following $\eta = \cos\varphi = 4/\sqrt{21 - 5c_2}$ in Eq. `(\ref{gn})`, the text states $\eta = 8 s_2 / \sqrt{\lambda_1 \lambda_4}$. Since $4\lambda_1\lambda_4 = s_2^2(21 - 5c_2)$, one has $\sqrt{\lambda_1\lambda_4} = \frac{1}{2} s_2 \sqrt{21 - 5c_2}$, so $8 s_2 / \sqrt{\lambda_1\lambda_4} = 16/\sqrt{21 - 5c_2} = 4\eta \ne \eta$. The true identity is $\eta = 2 s_2 / \sqrt{\lambda_1\lambda_4}$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2501_00148.errata_η_prefactor` in [`CompanionBasis.lean`](Papers/arxiv_2501_00148/CompanionBasis.lean) proves `8 * s 2 / Real.sqrt (eigval 1 * eigval 4) = 4 * η` and `≠ η`.
  - Sharp amended statement: `η_eq_two_s_two_div_sqrt : η = 2 * s 2 / Real.sqrt (eigval 1 * eigval 4)` in [`CompanionBasis.lean`](Papers/arxiv_2501_00148/CompanionBasis.lean).

---

### 6. Boundary normalization $d_0$ at $k = 0$ in Eqs. `(\ref{fng})` and `(\ref{PnOrt})` (Section 4, Step $3^\circ$)

- **Source location**: Section 4, Step $3^\circ$, Eqs. `(\ref{fng})` and `(\ref{PnOrt})`, `arXiv:2501.00148v1`.
- **Note**: Eq. `(\ref{fng})` defines $d_n = \eta \prod_{k=1}^n (2\lambda_k)^{1/2}$ for $n = 1, 2, 3, 4$, and Eq. `(\ref{PnOrt})` writes $(\mathcal{P}_k(X_5) f_0, \mathcal{P}_l(X_5) f_0) = d_k^2 \delta_{kl}$ without specifying $d_0$ separately. Evaluating the product formula at $k = 0$ (empty product) gives $d_0 = \eta$ with $d_0^2 = \eta^2 = 16/(21 - 5c_2) \ne 1$, whereas $\mathcal{P}_0(X_5) = 1$ gives $(\mathcal{P}_0(X_5) f_0, \mathcal{P}_0(X_5) f_0) = (f_0, f_0) = 1$ (so $d_0 = 1$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2501_00148.errata_newton_zero_scale` in [`NewtonianBasis.lean`](Papers/arxiv_2501_00148/NewtonianBasis.lean) proves `η ^ 2 ≠ 1` and `star ((newtonPoly 0).mulVec f₀) ⬝ᵥ ((newtonPoly 0).mulVec f₀) = 1`.
  - Sharp amended statements: `newtonScale` (`newtonScale 0 = 1`, `newtonScale n = η ∏_{k=1}^n √(2λ_k)` for $n = 1, 2, 3, 4$), `eigenvec_eq_newtonPoly_mulVec_f₀`, and `newtonPoly_mulVec_f₀_orthogonal` in [`NewtonianBasis.lean`](Papers/arxiv_2501_00148/NewtonianBasis.lean).

## Source & Attribution

- **Title**: *On the eigenvectors of the 5D discrete Fourier transform number operator in Newtonian basis*
- **Author(s)**: Natig Atakishiyev
- **Copyright**: Copyright © 2024 Natig Atakishiyev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00148 (`arXiv:2501.00148v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This repository formalizes the mathematical definitions, constructions, propositions, recurrence relations, and spectral decompositions of Natig Atakishiyev's paper *"On the eigenvectors of the 5D discrete Fourier transform number operator in Newtonian basis"* (`arXiv:2501.00148v1`), verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In five dimensions, the discrete Fourier transform matrix $\Phi_5$ has degenerate eigenvalues $\{1, i, -1, -i\}$ with multiplicities $(2, 1, 1, 1)$. Introducing the discrete coordinate matrix $X_5$, momentum matrix $Y_5 = -i D_5$, and ladder operators $A_5 = \frac{1}{\sqrt{2}}(X_5 + D_5)$ and $A_5^{\intercal} = \frac{1}{\sqrt{2}}(X_5 - D_5)$, the symmetric positive-semidefinite discrete number operator $\mathcal{N}_5 = A_5^{\intercal} A_5$ commutes with $\Phi_5$ and possesses five strictly distinct eigenvalues $0 = \lambda_0 < \lambda_3 < \lambda_4 < \lambda_2 < \lambda_1$. Its unique orthonormal eigenbasis $\{f_0, f_1, f_2, f_3, f_4\}$ lifts the eigenvalue degeneracy of $\Phi_5$ ($\Phi_5 f_k = i^k f_k$) and admits an explicit representation in terms of Newtonian basis matrix polynomials $\mathcal{P}_k(X_5)$ acting on the ground state $f_0$.

## Scope

- **Covered**: All mathematical definitions, identities, Proposition 1 (sparsealization of $\Phi_5 X_5$ on $P_d$-symmetric and $P_d$-antisymmetric subspaces), the spectral decomposition and orthonormality of $\mathcal{N}_5$ and $\Phi_5$ (Sections 2–3), the companion number operator $\mathcal{N}_5^{(s)} = A_5 A_5^{\intercal}$ and rotated eigenbasis $g_0, \dots, g_4$, the raising-power formula, the three-term and four-term recurrence relations, and the orthogonal Newtonian basis matrix polynomials $\mathcal{P}_0(X_5), \dots, \mathcal{P}_4(X_5)$ (Section 4).
- **Corrections & Counterexamples**: Six minor scalar prefactor typos in `arXiv:2501.00148v1` (in Eqs. `(\ref{f4})`, `(\ref{f0-3})`, `(\ref{A(int)f3F})`, `(\ref{A5g2})`, the inline formula for $\eta$ after Eq. `(\ref{gn})`, and the $k = 0$ boundary case of Eqs. `(\ref{fng})` and `(\ref{PnOrt})`) are formalized with explicit Lean counterexamples and sharp corrected theorems in `## Formalization Notes`.
- **Axioms**: Verified exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Mapping

| Paper Section | Source Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections 1–2 (DFT & discrete reflection) | `(\ref{DFT})`, `(\ref{ev})`, `(\ref{Pd})`, `(\ref{spX5})`, `(\ref{d_Phi_e})` | [`Papers/arxiv_2501_00148/Basic.lean`](Papers/arxiv_2501_00148/Basic.lean) | `q5`, `isPrimitiveRoot_q5`, `s`, `c`, `dftMatrix`, `discreteTrigVec`, `discreteTrigOrthonormalBasis`, `Φ₅`, `Φ₅_mem_unitaryGroup`, `C₅`, `J₅`, `Pd`, `Φ₅_sq_eq_Pd`, `Φ₅_pow_four`, `Φ₅_eigenvalue_mem`, `commute_Φ₅_Pd` |
| Sections 1–2 (Intertwining & Proposition 1) | `(\ref{Pd})`, `(\ref{inter})`, `(\ref{intop})`, `(\ref{spX5})`, `(\ref{X5ev})`, `(\ref{Y5ev})`, `(\ref{X5epsn})`, `(\ref{Y5en})`, `(\ref{X5D5})`, `(\ref{Ipart})`, `(\ref{IIpart})`, `(\ref{phi5x5})`, `(\ref{macABs})`, `(\ref{macABa})` | [`Papers/arxiv_2501_00148/Intertwining.lean`](Papers/arxiv_2501_00148/Intertwining.lean) | `X₅`, `D₅`, `Y₅`, `A₅`, `N₅`, `s_fin5_injective`, `A₅_intertwines_Φ₅`, `commute_N₅_Φ₅`, `IsPdSymmetric`, `IsPdAntisymmetric`, `isPdSymmetric_or_isPdAntisymmetric_of_Φ₅_eigenvector`, `proposition_1_symmetric`, `proposition_1_antisymmetric`, `trace_Φ₅_mul_X₅`, `card_support_ℬ_sym`, `card_support_ℬ_anti` |
| Section 3 (Eigenvalues $\lambda_0, \dots, \lambda_4$) | `(\ref{lambda1})`–`(\ref{lambda4})` | [`Papers/arxiv_2501_00148/Eigenvalues.lean`](Papers/arxiv_2501_00148/Eigenvalues.lean) | `eigval`, `eigval_pos`, `eigval_two_mul_eigval_three`, `eigval_three_eq_s_two_div_c_one_sq`, `eigval_injective` |
| Section 3, Steps $1^\circ$–$3^\circ$ | `(\ref{f0ex})`–`(\ref{lambda2})` | [`Papers/arxiv_2501_00148/Eigenvectors.lean`](Papers/arxiv_2501_00148/Eigenvectors.lean) | `ξ₀`, `ξ₁`, `f₀Unnorm`, `A₅_mulVec_f₀Unnorm`, `A₅_mulVec_eq_zero_iff`, `f₁`, `inner_f₁_f₁`, `A₅_mulVec_f₁`, `f₂`, `inner_f₂_f₂`, `A₅_transpose_mulVec_f₁`, `A₅_mulVec_f₂` |
| Section 3, Steps $4^\circ$–$5^\circ$ & Remark 1 | `(\ref{A(int)f2})`–`(\ref{ortno})` | [`Papers/arxiv_2501_00148/HigherEigenvectors.lean`](Papers/arxiv_2501_00148/HigherEigenvectors.lean) | `f₃`, `inner_f₃_f₃`, `vVec`, `f₄`, `inner_f₄_f₄`, `f₀`, `inner_f₀_f₀`, `f₁_eq_eigval_form`, `f₂_eq_eigval_form`, `f₃_eq_eigval_form`, `eigenvec`, `N₅_mulVec_eigenvec`, `Φ₅_mulVec_eigenvec`, `eigenvec_orthonormal`, `eigenvecOrthonormalBasis` |
| Section 3 formalization notes counterexamples | `(\ref{f4})`, `(\ref{f0-3})`, `(\ref{A(int)f3F})`, `(\ref{A5g2})`, `(\ref{lambda4})` | [`Papers/arxiv_2501_00148/Section3Errata.lean`](Papers/arxiv_2501_00148/Section3Errata.lean) | `f₄PaperRaw`, `errata_f4_paper_norm`, `errata_f03_paper_norms`, `errata_A5_transpose_f3_prefactor`, `errata_A5_v_prefactor` |
| Section 4, Steps $1^\circ$–$2^\circ$ | `(\ref{N{s}})`–`(\ref{4RR})` | [`Papers/arxiv_2501_00148/CompanionBasis.lean`](Papers/arxiv_2501_00148/CompanionBasis.lean) | `N₅Sym`, `mixAngle`, `η`, `companionEigenvec`, `companionOrthonormalBasis`, `N₅Sym_mulVec_companionEigenvec`, `eigenvec_eq_prod_A₅_transpose_pow_f₀`, `three_term_recurrence`, `four_term_recurrence_one` |
| Section 4, Step $3^\circ$ | `(\ref{f1P1})`–`(\ref{PnOrt})` | [`Papers/arxiv_2501_00148/NewtonianBasis.lean`](Papers/arxiv_2501_00148/NewtonianBasis.lean) | `newtonNode`, `newtonPoly`, `newtonPoly_succ`, `newtonScale`, `newtonScale_eq_prod`, `eigenvec_eq_newtonPoly_mulVec_f₀`, `newtonPoly_mulVec_f₀_orthogonal`, `inner_f₄_X₅_mulVec_f₁_ne_zero` |
| Umbrella entry point | Sections 1–4 | [`Papers/arxiv_2501_00148.lean`](Papers/arxiv_2501_00148/) | Re-exports all eight modules |
