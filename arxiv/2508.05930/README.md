# Formalization of *Nonexistence of positive radial solutions for semipositone $\phi$-Laplacian problems with superlinear reaction term* (`arXiv:2508.05930`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: Nonexistence of positive radial solutions for semipositone $\phi$-Laplacian problems with superlinear reaction term
- **Authors**: Sigifredo Herrón, Emer Lopera, and Diana Sánchez
- **Copyright**: Copyright © 2025 Sigifredo Herrón, Emer Lopera, and Diana Sánchez (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2508.05930 (`arXiv:2508.05930v1`, `HLS_Nonexistence-phi-Laplace.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source work is provided under CC BY 4.0 without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2508_05930.lean` and `Papers/arxiv_2508_05930/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, lemmas, remarks, and theorems into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the results of Herrón, Lopera, and Sánchez (`arXiv:2508.05930`, `HLS_Nonexistence-phi-Laplace.tex`) unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using no external megatheorem axioms and assuming no open conjectures:

1. **Standing Hypotheses, Inverse Bounds, and Reaction Primitive (Section 1)**:
   We define the odd weight product $\varphi(s) = \phi(s)s$ (`PhiLaplace.phiProd`), the weight conditions $(\boldsymbol{\varphi})$ (`PhiLaplace.IsPhiWeight`), the semipositone hypothesis $(\boldsymbol{f_1})$ (`PhiLaplace.IsSemipositoneF1`), the critical Sobolev exponent $p^*$ (`PhiLaplace.criticalSobolevExp`), and the superlinear subcritical growth hypothesis $(\boldsymbol{f_2})$ (`PhiLaplace.IsSuperlinearF2`). We construct the global order isomorphism `phiProdEquiv` and inverse $\varphi^{-1}$ (`PhiLaplace.phiProdInv`), prove the power bounds (4) and submultiplicativity (5), analyze the reaction primitive $F(u) = \int_0^u f(s)\,ds$ and its unique positive zero $U_0 > u_0$ (`PhiLaplace.energyZero`), prove the superlinear lower bound (6) away from zero, and exhibit explicit joint witnesses for both $p = 2$ and genuinely nonlinear $p = 3$ weights in all dimensions $N > 1$.
2. **Radial PDE/ODE Formulation and Equivalence (Section 2)**:
   On the unit ball $B_1(0) \subset \mathbb{R}^N$ (`EuclideanSpace ℝ (Fin N)`, $N > 1$), we define the pointwise $\phi$-Laplacian $\Delta_\phi U = \mathrm{div}(\phi(\|\nabla U\|)\nabla U)$ (`PhiLaplace.phiLaplacian`), radial PDE solutions (`PhiLaplace.IsRadialPDESol`, `PhiLaplace.IsPositiveRadialPDESol`), and radial $C^1([0, 1])$ ODE solutions (`PhiLaplace.IsRadialODESol`, `PhiLaplace.IsPositiveRadialODESol`). We prove equivalence with the expanded radial equation (9), establish the integral representation (8) up to $r = 1$, and prove full PDE–ODE correspondence (`toODE` and `toPDE`, including automatic $C^1$ regularity at $r = 1$) together with explicit quadratic radial witnesses.
3. **Energy Functional and Central Lower Bound (Section 2–3, Remarks 1–2 & Lemma 1)**:
   We formalize $\Phi(t) = \int_0^t \varphi(s)\,ds$ (`PhiLaplace.phiPrimitive`) and the radial energy functional $E(r) = \lambda F(u(r)) + \varphi(u'(r))u'(r) - \Phi(u'(r))$ (`PhiLaplace.radialEnergy`). Using direct difference-quotient limits at critical points $u'(r) = 0$ and the inverse-function theorem away from critical points, we prove $E'(r) = -\frac{N-1}{r}\varphi(u'(r))u'(r) \le 0$ for all $r \in (0, 1]$, deduce $E(r) \ge E(1) \ge 0$ on $[0, 1]$, and prove Lemma 1 (`PhiLaplace.energyZero_le_eval_zero`, `PhiLaplace.energyZero_le_eval_zero_pde`): $u(0) \ge U_0$ for all $\lambda > 0$.
4. **Level-Crossing Estimates and Main Nonexistence Theorem (Section 3, Lemmas 2–3 & Theorem 1)**:
   We prove Lemma 2 (`PhiLaplace.exists_pos_exists_mem_Ioc_eq_midpoint`, crossing $(u_0 + U_0)/2$ in $(0, 1/2]$), Lemma 3 (`PhiLaplace.exists_pos_exists_mem_Ico_eq_div`, crossing $u_0/c$ in $[3/4, 1)$ uniformly for $c > 2$), strict decay $u'(r) < 0$ on $(0, 1)$ (`PhiLaplace.IsPositiveRadialODESol.deriv_neg_of_mem_Ioo`), and Theorem 1 in both ODE (`PhiLaplace.exists_pos_no_positiveRadialODESol`) and PDE (`PhiLaplace.exists_pos_no_positiveRadialPDESol`) forms: there exists $\lambda_0 > 0$ such that for all $\lambda > \lambda_0$, the Dirichlet problem has no positive radially symmetric solution.

## Module Structure & Source Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2508_05930.PhiLaplace`.

| Module | Source Location (`HLS_Nonexistence-phi-Laplace.tex`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2508_05930/Hypotheses.lean` | §1 $(\boldsymbol{\varphi})$, (2), (3), (4), (5), $(\boldsymbol{f_1})$, $(\boldsymbol{f_2})$, (6) | `PhiLaplace.phiProd`, `PhiLaplace.IsPhiWeight`, `PhiLaplace.phiProdInv`, `PhiLaplace.phiProdInv_bounds`, `PhiLaplace.phiProdInv_mul_bounds`, `PhiLaplace.IsSemipositoneF1`, `PhiLaplace.criticalSobolevExp`, `PhiLaplace.IsSuperlinearF2`, `PhiLaplace.reactionPrimitive`, `PhiLaplace.energyZero`, `PhiLaplace.exists_pos_mul_rpow_le_f`, `PhiLaplace.exists_joint_hypotheses_laplacian_witness`, `PhiLaplace.exists_joint_hypotheses_nonlinear_witness` |
| `Papers/arxiv_2508_05930/RadialSolutions.lean` | §1 (1), §2 (7), Definition 1, (8), (9) | `PhiLaplace.phiLaplacian`, `PhiLaplace.IsRadialPDESol`, `PhiLaplace.IsPositiveRadialPDESol`, `PhiLaplace.IsRadialODESol`, `PhiLaplace.IsPositiveRadialODESol`, `PhiLaplace.isRadialODESol_iff_edradial`, `PhiLaplace.IsRadialODESol.deriv_eq_neg_phiProdInv_integral`, `PhiLaplace.phiLaplacian_radial`, `PhiLaplace.IsRadialPDESol.toODE`, `PhiLaplace.IsRadialODESol.toPDE`, `PhiLaplace.isPositiveRadialPDESol_quadratic_witness` |
| `Papers/arxiv_2508_05930/Energy.lean` | §2 (10), Remark 1, (11), Remark 2, §3 Lemma 1 | `PhiLaplace.phiPrimitive`, `PhiLaplace.phiPrimitive_le_phiProd_mul_self`, `PhiLaplace.radialEnergy`, `PhiLaplace.hasDerivWithinAt_radialEnergy_Ioc`, `PhiLaplace.antitoneOn_radialEnergy`, `PhiLaplace.radialEnergy_nonneg`, `PhiLaplace.energyZero_le_eval_zero`, `PhiLaplace.energyZero_le_eval_zero_pde` |
| `Papers/arxiv_2508_05930/Nonexistence.lean` | §3 Lemma 2, Lemma 3, Theorem 1 | `PhiLaplace.exists_pos_exists_mem_Ioc_eq_midpoint`, `PhiLaplace.exists_pos_exists_mem_Ico_eq_div`, `PhiLaplace.IsPositiveRadialODESol.deriv_neg_of_mem_Ioo`, `PhiLaplace.exists_pos_no_positiveRadialODESol`, `PhiLaplace.exists_pos_no_positiveRadialPDESol` |
| `Papers/arxiv_2508_05930.lean` | Paper umbrella re-exporting all submodules | Re-exports all modules above |
