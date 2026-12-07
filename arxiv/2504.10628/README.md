# Formalization of *On the well-posedness of some model with the cubed Laplacian arising in the Mathematical Biology* (`arXiv:2504.10628`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Function Space in Corollary 1.4 (`main.tex:394-400`, `main.tex:1059-1067`)

- **Source location**: `main.tex` (`arXiv:2504.10628`), Section 1 (lines 394–400) and Section 2 (lines 1059–1067), Corollary 1.4.
- **Note**: Corollary 1.4 states that problem admits a unique solution $w(x, t) \in W^{1,(6,2)}(\mathbb{R} \times \mathbb{R}^+)$, where $W^{1,(6,2)}(\Omega)$ denotes functions in $L^2(\Omega)$ with weak derivatives $\partial_x^6 w, \partial_t w \in L^2(\Omega)$. The proof iterates the local contraction result (Theorem 1.3) on successive time slabs $[nT, (n+1)T]$ ($n \in \mathbb{N}$), which yields $w \in W^{1,(6,2)}(\mathbb{R} \times [0, T'])$ for every finite $T' > 0$, i.e., $w \in W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$, rather than global square-integrability on $\mathbb{R} \times \mathbb{R}^+$.
- **Counterexample (`erratum_corollary_1_4_not_global_L2` in `Papers/arxiv_2504_10628/WitnessesAndErrata.lean`)**:
  Take $a = 0$, $b = 0$, $T = 1$, $G(x) = e^{-x^2/2}$, $u_0 = 0 \in H^6(\mathbb{R})$, and time-independent forcing $F(u, x) = \frac{1}{4q} e^{-x^2/2}$ where $q = \sqrt{\|G\|_{L^1(\mathbb{R})}^2 + \|G^{(6)}\|_{L^1(\mathbb{R})}^2} > 0$. All hypotheses of Theorem 1.3 and Corollary 1.4 hold (with contraction constant $\frac{\sqrt{5}}{4} < 1$), and the unique global solution $u(x, t)$ in $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ has spatial Fourier transform
  $$\widehat{u}(p, t) = \frac{\sqrt{2\pi}}{4q} e^{-p^2} \frac{1 - e^{-p^6 t}}{p^6} \qquad (p \neq 0,\ t > 0).$$
  For every $t \ge 1$ and $p \in [\frac{1}{2}, 1]$, $\widehat{u}(p, t) \ge \frac{\sqrt{2\pi}}{4q} e^{-1}\bigl(1 - e^{-2^{-6}}\bigr) > 0$, so $\|u(\cdot, t)\|_{L^2(\mathbb{R})} \ge c_0 > 0$ uniformly for all $t \ge 1$. Consequently $\int_0^\infty \|u(\cdot, t)\|_{L^2(\mathbb{R})}^2 \, dt = +\infty$, so $u \notin L^2(\mathbb{R} \times \mathbb{R}^+)$ (`¬ IsGlobalW162 u u6 ut`), and by uniqueness no global solution $(u', u_6', u_t')$ satisfies `IsGlobalW162 u' u6' ut'`.
- **Amended statement (`corollary_1_4` in `Papers/arxiv_2504_10628/Corollary14.lean`)**:
  Replacing $W^{1,(6,2)}(\mathbb{R} \times \mathbb{R}^+)$ by $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ (`IsGlobalSolution` / `IsGlobalW162Loc`), Corollary 1.4 holds unconditionally under the hypotheses of Theorem 1.3: global existence, almost-everywhere uniqueness on $\mathbb{R} \times \mathbb{R}^+$, and non-vanishing whenever $\mathrm{supp}\widehat{F(0, \cdot)} \cap \mathrm{supp}\widehat{G}$ has positive Lebesgue measure.

## Source & Attribution

- **Title**: *On the well-posedness of some model with the cubed Laplacian arising in the Mathematical Biology*
- **Author(s)**: Messoud Efendiev, Vitali Vougalter
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2504.10628 (`arXiv:2504.10628v1`); arXiv math.AP (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, hypotheses, intermediate estimates, and main well-posedness results of `arXiv:2504.10628` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s:

- **Nonlocal reaction-diffusion initial-value problem**:
  $$\frac{\partial u}{\partial t} = \frac{\partial^6 u}{\partial x^6} + b \frac{\partial u}{\partial x} + a u + \int_{-\infty}^{\infty} G(x - y) F(u(y, t), y)\,dy, \quad u(x, 0) = u_0(x),$$
  with $a \ge 0$, $b \in \mathbb{R}$, $u_0 \in H^6(\mathbb{R})$, $G, G^{(6)} \in L^1(\mathbb{R})$ (`Assumption11`), and Carathéodory–Lipschitz nonlinearity $F(u, x)$ (`Assumption12`).
- **Function spaces & norms**: Sobolev space $H^6(\mathbb{R})$ (`SpaceH6`), anisotropic space-time Sobolev space $W^{1,(6,2)}(\mathbb{R} \times [0, T])$ (`W162 T`) with norm $\|w\|_{W^{1,(6,2)}(\mathbb{R} \times [0, T])} = \sqrt{\|w\|_{L^2}^2 + \|\partial_x^6 w\|_{L^2}^2 + \|\partial_t w\|_{L^2}^2}$, and local space $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ (`IsGlobalW162Loc`).
- **Local well-posedness on $\mathbb{R} \times [0, T]$ (Theorem 1.3)**: strict contraction of the Duhamel operator $t_{a,b}$ (`duhamelOp`) under the explicit smallness condition $q l \sqrt{T^2 e^{2aT}(1 + 2(a + |b| + 1)^2) + 2} < 1$, equivalence between fixed points of $t_{a,b}$ and weak solutions of, and existence and uniqueness in $W^{1,(6,2)}(\mathbb{R} \times [0, T])$ (`theorem_1_3`).
- **Global well-posedness and non-vanishing on $\mathbb{R} \times \mathbb{R}^+$ (Corollary 1.4)**: time-slab concatenation across $[nT, (n+1)T]$ yielding existence and almost-everywhere uniqueness in $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ (`isGlobalSolution_globalSol`, `globalSolution_ae_eq`), together with non-vanishing when $\mathrm{supp}\widehat{F(0, \cdot)} \cap \mathrm{supp}\widehat{G}$ has positive Lebesgue measure on $\mathbb{R}$ (`corollary_1_4`). As documented in `## Formalization Notes` and proved in `erratum_corollary_1_4_not_global_L2`, the global space on $\mathbb{R} \times \mathbb{R}^+$ is $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ rather than global $W^{1,(6,2)}(\mathbb{R} \times \mathbb{R}^+)$.

## Section-to-Module Mapping

| Source Location (`main.tex`) | Lean Module | Key Declarations |
|---|---|---|
| Section 1, weak-derivative infrastructure for Assumption 1.1 and `\label{fub1}` | `Papers/arxiv_2504_10628/WeakDerivatives1D.lean` | `HasWeakIterDeriv1D`, `hasWeakIterDeriv1D_zero_iff`, `hasWeakIterDeriv1D_succ_iff`, `ContDiff.hasWeakIterDeriv1D`, `integrable_first_weakDeriv_of_iter_integrable` |
| Section 1, `\label{hf}` | `Papers/arxiv_2504_10628/FourierEstimates.lean` | `fourier1D`, `fourier1DReal`, `fourier1DRealLp`, `norm_fourier1DReal_le`, `norm_pow_six_mul_fourier1DReal_le`, `realConvLp`, `coeFn_fourier1DRealLp_realConv_ae` |
| Section 1, `\label{142n}` | `Papers/arxiv_2504_10628/FunctionSpaces.lean` | `SpaceH6`, `W162`, `IsGlobalW162Loc`, `IsGlobalW162` |
| Section 1, Assumptions 1.1–1.2, `\label{sch2}` | `Papers/arxiv_2504_10628/AssumptionsAndNemytskii.lean` | `Assumption11`, `kernelQ`, `kernelQ_pos`, `Assumption12`, `nemytskiiSliceLp`, `norm_nemytskiiSliceLp_le`, `norm_nemytskiiSliceLp_sub_le`, `stripSliceLp`, `invFourierRealSlice` |
| Section 2, space-time lifting from $L^2((0, T]; L^2(\mathbb{R}))$ to $L^2(\mathbb{R} \times [0, T])$ | `Papers/arxiv_2504_10628/StripLifting.lean` | `liftSliceLp`, `norm_sq_liftSliceLp`, `liftSliceLp_sub`, `integral_liftSliceLp_mul` |
| Section 2, slice measurability on $(0, T]$ | `Papers/arxiv_2504_10628/StripSliceMeasurability.lean` | `aestronglyMeasurable_stripSliceLp`, `stripSliceLp_add`, `stripSliceLp_smul`, `stripSliceLp_sub` |
| Section 2, semigroup & Duhamel slices | `Papers/arxiv_2504_10628/DuhamelOperator.lean` | `symbol`, `semigroupOp`, `kernelMultOp`, `kernelDx6MultOp`, `duhamelUHat`, `duhamelU6Hat`, `duhamelUtHat`, `duhamelUSlice`, `duhamelU6Slice`, `duhamelUtSlice` |
| Section 2, space-time Duhamel lifts & weak $\partial_x^6$ | `Papers/arxiv_2504_10628/PDEEquivalence.lean` | `memLp_duhamelUSlice`, `memLp_duhamelU6Slice`, `memLp_duhamelUtSlice`, `duhamelU`, `duhamelU6`, `duhamelUt`, `weak_dx6_duhamelU` |
| Section 2, frequency-space Bochner identity | `Papers/arxiv_2504_10628/DuhamelFixedPoint.lean` | `intervalIntegrable_duhamelUtHat`, `duhamelUHat_eq_add_intervalIntegral` |
| Section 2, operator $t_{a,b}$ & strip IVP | `Papers/arxiv_2504_10628/DuhamelOperatorEq.lean` | `duhamelUSlice_eq_add_intervalIntegral`, `weak_dt_duhamelU`, `duhamelOp`, `IsSolutionOnStrip`, `stripSliceLp_liftSliceLp_ae`, `eq_of_stripSliceLp_ae_eq`, `ae_fourier1DRealLp_dx6_eq` |
| Section 2, Fourier-space Duhamel uniqueness | `Papers/arxiv_2504_10628/IVPEquivalence.lean` | `duhamel_uniqueness_fourier` |
| Sections 1–2, Theorem 1.3 | `Papers/arxiv_2504_10628/LocalWellPosedness.lean` | `duhamelOp_fixedPoint_iff_isSolutionOnStrip`, `contractionConst`, `duhamelOp_sub_norm_le`, `contractingWith_duhamelOp`, `theorem_1_3` |
| Sections 1–2, terminal $H^6(\mathbb{R})$ trace & slab setup | `Papers/arxiv_2504_10628/GlobalWellPosedness.lean` | `existsUnique_spaceH6_of_fourier_pow_six`, `duhamelTerminalH6`, `contractionConst_mono_T`, `IsGlobalSolution`, `slabState`, `slabSol`, `globalSolVal`, `globalSolDx6`, `globalSolDt` |
| Sections 1–2, global existence on $\mathbb{R} \times \mathbb{R}^+$ | `Papers/arxiv_2504_10628/GlobalExistence.lean` | `isGlobalSolution_globalSol` |
| Sections 1–2, Corollary 1.4 | `Papers/arxiv_2504_10628/Corollary14.lean` | `globalSolution_ae_eq`, `corollary_1_4` |
| Sections 1–2, non-vacuity witness & Corollary 1.4 counterexample | `Papers/arxiv_2504_10628/WitnessesAndErrata.lean` | `gaussianKernel`, `assumption11_gaussianKernel`, `exists_intended_domain_witness`, `erratum_corollary_1_4_not_global_L2` |
| Root re-export | `Papers/arxiv_2504_10628.lean` | Re-exports all modules in `Papers.arxiv_2504_10628` |
