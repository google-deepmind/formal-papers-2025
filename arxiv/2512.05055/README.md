# `Papers/arxiv-2512.05055`: A Nehari manifold method for nonvariational problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Radu Precup and Andrei Stan, *"A Nehari manifold method for
nonvariational problems"* (`arXiv:2512.05055v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *A Nehari manifold method for nonvariational problems*
- **Author(s)**: Radu Precup, Andrei Stan
- **Copyright**: Copyright © 2025 Radu Precup, Andrei Stan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.05055 (`arXiv:2512.05055v2`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

All formalized results hold under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms, compiled against `arXiv:2512.05055v2`.
The modules cover every formalizable definition, lemma, proposition, theorem, corollary,
remark, and example in `sn-article.tex`, including sharp
admissibility repairs and explicit counterexamples documented in
[Formalization Notes](#formalization-notes).

## Module Map

Root entry point: [`Papers/arxiv-2512.05055.lean`](Papers/arxiv_2512_05055/).

| Module | Source Coverage (`sn-article.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [`VitaliConvergence.lean`](Papers/arxiv_2512_05055/VitaliConvergence.lean) | Sec. 1 (L294–306): Vitali convergence theorem | `vitali_memLp_tendsto_iff`, `vitali_lp_tendsto_iff` |
| [`NonlinearAlternative.lean`](Papers/arxiv_2512_05055/NonlinearAlternative.lean) | Sec. 1 & 2.1 (L326–339, L359–373): Cones, complete continuity, nonlinear alternative (Theorem 3) | `IsCompletelyContinuousOn`, `IsNondegenerateCone`, `nonlinear_alternative`, `nonlinear_alternative_closed` |
| [`KrasnoselskiiLadyzhenskii.lean`](Papers/arxiv_2512_05055/KrasnoselskiiLadyzhenskii.lean) | Sec. 1 (L313–324): Krasnoselskii–Ladyzhenskii (Theorem 2), Birkhoff–Kellogg, finite-dim counterexample | `krasnoselskii_ladyzhenskii`, `krasnoselskii_ladyzhenskii_of_pointed`, `birkhoff_kellogg`, `not_krasnoselskii_ladyzhenskii_real_univ` |
| [`NehariGeometry.lean`](Papers/arxiv_2512_05055/NehariGeometry.lean) | Sec. 2.1 (L363–557): Radial energy, `(h1)`, Lemmas 1–2, Remarks 1–2 | `radialEnergy`, `HasUniqueRadialMax`, `nehariSublevelSet`, `nehariManifold`, `continuousOn_radialMaxPoint`, `closure_diff_nehariSublevelSet_eq` |
| [`NehariFixedPoint.lean`](Papers/arxiv_2512_05055/NehariFixedPoint.lean) | Sec. 2.1 (L564–721): `(h2)`–`(h7)`, Theorems 4–6, `(h1*)` | `HasNehariFixedPointConditions`, `nehari_fixedPt_in_manifold`, `nehari_fixedPt_in_closure`, `HasUniqueRadialMin`, `nehari_min_fixedPt_in_manifold`, `nehari_multiplicity_fin`, `nehari_multiplicity_nat_increasing`, `nehari_multiplicity_nat_decreasing`, `not_nehari_fixedPt_real_univ` |
| [`VariationalRecovery.lean`](Papers/arxiv_2512_05055/VariationalRecovery.lean) | Sec. 2.2 (L733–876): Duality mappings, variational recovery, Corollary 1 | `IsNormalizationFunction`, `IsSingleValuedDualityHomeomorph`, `variationalOperator`, `variationalPotential`, `radialEnergy_variational`, `variational_nehari_critical_point`, `not_variational_nehari_without_compactness` |
| [`PLaplaceSpace.lean`](Papers/arxiv_2512_05055/PLaplaceSpace.lean) | Sec. 3.1 (L894–937): $W_0^{1,p}(0, 1)$, sharp $\lambda_p, c_p$, compact $L^q \hookrightarrow W_0^{-1,q}$, $J_p$ | `W1p0UnitInterval`, `contRepr`, `valueLpL`, `firstEigenvalue1D`, `sobolevConst1D`, `lpDualEmbedding`, `pLaplaceHomeomorph` |
| [`PLaplaceCone.lean`](Papers/arxiv_2512_05055/PLaplaceCone.lean) | Sec. 3.1 (L940–950, L1013–1114): Harnack cone, Lemmas 3–5 | `harnackWeight`, `pLaplaceCone`, `contRepr_pLaplaceInv_nonneg`, `contRepr_pLaplaceInv_symm`, `concaveOn_contRepr_pLaplaceInv`, `harnack_ineq_pLaplaceInv`, `pLaplaceInv_mem_pLaplaceCone` |
| [`PLaplaceNemytskii.lean`](Papers/arxiv_2512_05055/PLaplaceNemytskii.lean) | Sec. 3.1 (L953–997, L1116–1214): `(H1)`, Nemytskii operator $N_f$, Lemmas 6–8 | `HasNemytskiiH1`, `nemytskiiOp`, `continuousOn_nemytskiiOp`, `pLaplaceNehariOp`, `mapsTo_pLaplaceNehariOp_pLaplaceCone`, `isCompletelyContinuousOn_pLaplaceNehariOp` |
| [`PLaplaceNehari.lean`](Papers/arxiv_2512_05055/PLaplaceNehari.lean) | Sec. 3.1 (L961–987, L1216–1366): `(H2)`–`(H3)`, Theorem 7, Remark 5, Example 1 | `HasNemytskiiH2`, `HasNemytskiiH3`, `pLaplace_nehari_existence`, `pLaplace_nehari_dual_min_existence`, `example1Kernel` |
| [`HammersteinCubic.lean`](Papers/arxiv_2512_05055/HammersteinCubic.lean) | Sec. 3.2 (L1380–1577): Green's kernel, quadratic $f$, Hammerstein operator, moments, cubic profile | `greenKernel`, `hammersteinOp`, `hammersteinCone`, `hammersteinPotential`, `kernelMoment`, `cubicProfile`, `cubicMinRoot`, `cubicMaxRoot` |
| [`TwoCriticalPoints.lean`](Papers/arxiv_2512_05055/TwoCriticalPoints.lean) | Sec. 3.2 (L1369–1578): Two critical points per direction and localized Hammerstein fixed point | `radialEnergy_hammerstein_eq_cubicProfile`, `positiveCriticalPoints_radialEnergy_hammerstein`, `exists_hammerstein_nehari_fixedPt` |

## Upstream Carrier Dependencies

- **`Mathlib`**: `Lp`, `MemLp`, `eLpNorm`, `UnifIntegrable`, `ContinuousLinearMap.lpPairing`,
  `C(Icc 0 1, ℝ)`, `ArzelaAscoli`, `ConcaveOn`.
- **`TauCeti`**: `TauCeti.D1p0`, `TauCeti.W1p0`, `TauCeti.W1p.intervalRepresentativeL`,
  `TauCeti.W1p.intervalTraceL`, `TauCeti.W1p0.valueL`, `TauCeti.PDE.pLaplaceVec`,
  `TauCeti.PDE.pLaplacePairing`, `TauCeti.PDE.existsUnique_isWeakPLaplaceDirichletSol`.
- **`PaperLib`**: `PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.{Variational,Vector,WeakSolution}`,
  `PaperLib.Analysis.Sobolev.Duality.Basic`, `PaperLib.Analysis.Variational.DirectMethod`,
  `PaperLib.Topology.FixedPoint.FanGlicksberg`.

## Formalization Notes

This document records mathematical discrepancies found in the compiled LaTeX source
`sn-article.tex` (`arXiv:2512.05055v2`) under its stated
standing assumptions, together with formalized counterexamples and sharp repairs proved under
standard Lean axioms.

1. **Allowance of $K = X$ in finite-dimensional cones (Theorem 2, lines 313–324; Theorem 4, lines 601–608; lines 359–362)**
   - **Source text**: Lines 359–362 define a nondegenerate cone (wedge) $K \subseteq X$ as a
     closed convex cone with $K \setminus \{0\} \neq \emptyset$ and explicitly remark *"Note
     that, in particular, one may take $K = X$"*. Under this convention, Theorem 2
     (Krasnoselskii–Ladyzhenskii, lines 313–324) and Theorem 4 (lines 601–608) omit the
     requirement that either $K$ omit some opposite ray
     ($\exists v \in K,\ -v \notin K$, which holds automatically for every pointed cone
     $K \cap (-K) = \{0\}$) or $\mathrm{span}_{\mathbb{R}}(K)$ be infinite-dimensional (as in
     the Birkhoff–Kellogg theorem when $K = X$).
   - **Counterexamples**:
     - `KrasnoselskiiLadyzhenskii.lean` (`not_krasnoselskii_ladyzhenskii_real_univ`): on
       $X = \mathbb{R}$, $K = \mathbb{R}$, $U = (-1, 1)$, and $T(x) = -x$, all stated hypotheses
       under the wedge convention hold with $\inf_{x \in K \cap \partial U} |T(x)| = 1 > 0$, yet
       $x_0 = \lambda_0 (-x_0)$ has no solution with $\lambda_0 > 0$ and $|x_0| = 1$.
     - `NehariFixedPoint.lean` (`not_nehari_fixedPt_real_univ`): on $X = \mathbb{R}$,
       $K = \mathbb{R}$, $(r, R) = (0, \infty)$, $T(u) = -u$, and
       $\mathcal{F}(x, y, w) = (yw - xw)\max(xw, 0) + (1 - yw)\max(-xw, 0)$, all stated
       conditions `(h1)`–`(h7)` hold (with $t_v = 1$ on $K_1 = \{-1, 1\}$ and radial energy
       $t^2 / 2 - t^3 / 3$), whereas $T$ has no fixed point in `nehariManifold`.
   - **Repair**: Adding the sharp admissibility disjunction
     $(\exists v \in K,\ -v \notin K) \lor \neg \mathrm{FiniteDimensional}_{\mathbb{R}}(\mathrm{span}_{\mathbb{R}}(K))$
     makes `krasnoselskii_ladyzhenskii` and `nehari_fixedPt_in_manifold` hold unconditionally;
     the specialization `*_of_pointed` holds in all dimensions for pointed cones.

2. **Complete continuity of $T$ in Corollary 1 (lines 813–828)**
   - **Source text**: Lines 813–828 state Corollary 1 assuming that $E \in C^1(X)$
     with $E(0) = 0$ and $J^{-1}(Ju - E'(u))(K) \subseteq K$, relying implicitly on the global
     assumption (line 365) that $T(u) = J^{-1}(Ju - E'(u))$ is completely continuous on $K$,
     without repeating it in the corollary statement.
   - **Counterexample**: `VariationalRecovery.lean` (`not_variational_nehari_without_compactness`)
     constructs $H = L^2(0, 1)$, $\theta = \mathrm{id}$, Riesz duality $J$, $(Mu)(x) = (2 + x)u(x)$,
     and $E(u) = \frac{1}{2}\langle Mu, u\rangle - \frac{1}{4}\|u\|^4$ on $K = H$, $(r, R) = (0, \infty)$.
     All explicit hypotheses (including `HasUniqueRadialMax`) hold, yet $u = 0$ is the unique
     critical point of $E$ because $T$ fails to be completely continuous.
   - **Repair**: `variational_nehari_critical_point` explicitly includes
     `IsCompletelyContinuousOn (variationalOperator J E) K` (and removes any cone-admissibility
     assumption via a finite-dimensional compact maximization fallback).

3. **Evaluations of $f_0$ and $f_\infty$ in Example 1 (line 1353)**
   - **Source text**: For $f(x, y) = x^p\bigl(1 + \frac{1}{1 + |y|}\bigr)$ ($x \in \mathbb{R}_+$,
     $y \in \mathbb{R}$), line 1353 writes *"Moreover, $f_0(x) = |x|^p$ and $f_\infty(x) = 2|x|^p$"*.
   - **Discrepancy**: With $f_0(x) = f(x, 0)$ and $f_\infty(x) = \lim_{y \to \infty} f(x, y)$ as
     defined on line 963, the two formulas are swapped: $f_0(x) = 2x^p$ and $f_\infty(x) = x^p$ for
     $x \ge 0$ (`example1_f0_eq`, `example1_fInf_eq`, `not_example1_f0_eq_paper` in
     `PLaplaceNehari.lean`). Both asymptotic limits at $0$ and $\infty$ and the existence of $(r, R)$
     satisfying `(H1)`–`(H3)` still hold as claimed.

4. **Arithmetic evaluations in Section 3.2 (lines 1450 and 1560–1565)**
   - **Line 1450**: Evaluates $\int_{1/4}^{3/4}\int_{1/4}^{3/4} k(t, s)\,ds\,dt = \frac{1}{32}$.
     The exact value of this double integral is $\frac{1}{24} > \frac{1}{32}$
     (`integral_integral_greenKernel_Icc_quarter` in `HammersteinCubic.lean`). Since the estimate
     requires only a lower bound, $\alpha_v(k) \ge \frac{1}{32}\cdot 4^{-(k+1)}$ and the uniform
     coefficient estimates in Section 3.2 still hold
     (`one_div_32_le_integral_integral_greenKernel_Icc_quarter`, `kernelMoment_bounds_of_mem_hammersteinCone`).
   - **Lines 1560–1565**: Write $a_0 \max_{t \in [0, 1]} \frac{t(1 - t)}{2} = \frac{a_0}{4}$ and
     deduce $\inf_{u \in U_b} |T(u)|_\infty \ge \frac{a_0}{4} > 0$. Since
     $\max_{t \in [0, 1]} t(1 - t) = \frac{1}{4}$ at $t = \frac{1}{2}$, the exact value is
     $\frac{a_0}{8} = \frac{1}{8} > 0$ (`one_eighth_le_norm_hammersteinOp` in `HammersteinCubic.lean`).
     Because $\frac{1}{8} > 0$, condition `(h2)` and the Section 3.2 existence conclusion on line
     1578 remain valid (`hasPositiveManifoldInf_hammerstein`, `exists_hammerstein_nehari_fixedPt`).
