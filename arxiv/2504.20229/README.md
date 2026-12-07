# Formalization of `arXiv:2504.20229v2`: An Improved Bound for the Ground State Energy of a Schrödinger Operator on a Loop

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to compiled LaTeX in `main.tex` from `arXiv:2504.20229v2` (Helmut Linde, *An improved bound for the ground state energy of a Schrödinger operator on a loop*).

### Note

#### 1. Left endpoint of the positivity interval in Lemma 3.2 (`lem:lower_bounb_variation_f`, `main.tex:213–214`)

- **Compiled source (`arXiv:2504.20229v2`, Section 3.3, `main.tex:213–217`)**: The displayed conditions of Lemma 3.2 simultaneously assume
  $$\hat f(\tau_1) = \hat f(\tau_2) = 0, \qquad \hat f(t) > 0 \text{ for } t \in \left[\tau_2, \frac{\pi}{2}\right),$$
  with $0 < \tau_1 < \tau_2 < \frac{\pi}{2}$.
- **Note**: Because $\tau_2 < \frac{\pi}{2}$, the left endpoint $\tau_2$ belongs to $[\tau_2, \frac{\pi}{2})$, so requiring both $\hat f(\tau_2) = 0$ and $\hat f(t) > 0$ for all $t \in [\tau_2, \frac{\pi}{2})$ is mutually inconsistent. In Section 6 (`main.tex:899`), the proof uses strict positivity on the open-left interval $(\tau_2, \frac{\pi}{2}]$ instead.
- **Lean counterexample**: `Papers.arxiv_2504_20229.erratum_lower_bound_closed_interval_unsatisfiable` in [`TotalVariationBound.lean`](Papers/arxiv_2504_20229/TotalVariationBound.lean) proves that no function $f : \mathbb{R} \to \mathbb{R}$ (and in particular no smooth or $W^{1,1}$ $\pi$-anti-periodic function with vanishing first Fourier coefficients) can satisfy both $f(\tau_2) = 0$ and $\forall t \in [\tau_2, \pi/2),\, 0 < f(t)$ when $\tau_2 < \pi/2$.
- **Amended statement and non-vacuity witness**: `lower_bound_variation_f`, `lower_bound_variation_w1p`, `relaxed_lower_bound_variation_f`, and `dual_use_corollary` replace $[\tau_2, \pi/2)$ with the open interval $(\tau_2, \pi/2)$ (`Ioo τ₂ (Real.pi / 2)`), matching the proof in Section 6 and the application in Section 4.3 (`main.tex:541–555`). Joint satisfiability of all amended hypotheses together with $V(f) \le 2\pi$ is certified on an explicit smooth odd-harmonic trigonometric polynomial in `exists_witness_lower_bound_variation_f`.

### Minor Typographical Notes in Proof Prose

The following minor typographical slips appear inside proof prose in `arXiv:2504.20229v2` without affecting any theorem, lemma, or corollary statement:

- **Section 3.3 (`main.tex:231`)**: In the informal derivation of $\sin((\tau_1 + \tau_2)/2 + \pi/4) \ge \sin((\tau_2 - \tau_1)/2 + \pi/4)$ before Corollary 3.3, the arguments $\tau_1$ and $\tau_2$ are swapped in the simplified difference $2\cos(\tau_1/2 + \pi/4)\sin(\tau_2/2)$. The exact identity
  $$\sin\!\left(\frac{\tau_1 + \tau_2}{2} + \frac{\pi}{4}\right) - \sin\!\left(\frac{\tau_2 - \tau_1}{2} + \frac{\pi}{4}\right) = 2\cos\!\left(\frac{\tau_2}{2} + \frac{\pi}{4}\right)\sin\!\left(\frac{\tau_1}{2}\right)$$
  is proved in `sin_half_add_sub_sin_half_sub` and remains positive for $0 < \tau_1 < \tau_2 < \pi/2$.
- **Section 5 (`main.tex:775`)**: The tangent bound for $H(\Delta)$ writes $D'(k/3)(\Delta - k/3) + D(k/3)$ where $H'(k/3)(\Delta - k/3) + H(k/3)$ is meant (the variable $D$ is introduced later at `main.tex:796`). The resulting displayed inequality `eq:estimate_D_tangent`, $H(\Delta) \le \frac{36}{k}\Delta - 1$, is unaffected and proved in `H_le_linear`.
- **Section 6.4 (`main.tex:1033–1042`)**: In checking the upper-right corner $(\nu_3, \nu_4) = (1, 1)$ for $f_2$, the text writes $\nu_1 = \nu_2 = 1$ and $s_1(1,1)$ where $\nu_3 = \nu_4 = 1$ and the balanced value $s_1(\nu_1, \nu_2) = 0$ are intended. The corner inequality $s_2(1,1) \le 0$ (and the resulting existence of balanced parameters $(\nu_3, \nu_4) \in [0, 1]^2$) holds and is proved in `TotalVariationBound.lean`.

## Source & Attribution

- **Title**: *An improved bound for the ground state of a Schrödinger operator on a loop*
- **Author(s)**: Helmut Linde
- **Copyright**: Copyright © 2025 Helmut Linde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20229 (`arXiv:2504.20229v2`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: the manuscript LaTeX title in `main.tex` reads "An improved bound for the ground state energy of a Schrödinger operator on a loop"; the arXiv metadata title above omits the word "energy".)*

## Mathematical Overview & Scope

Let $\Gamma$ be a smooth, strictly convex, closed planar curve of length $2\pi$ with curvature $\kappa(s)$, and consider the periodic Schrödinger operator
$$H_\Gamma = -\frac{d^2}{ds^2} + \kappa(s)^2$$
acting on $2\pi$-periodic functions on $\mathbb{R} / 2\pi\mathbb{Z}$, with ground state energy $\lambda_\Gamma = \inf_{\psi \not\equiv 0} E(\phi, \psi)$. Motivated by the Ovals Conjecture ($\lambda_\Gamma \ge 1$, with equality only on the circle), the paper establishes an improved uniform lower bound on $\lambda_\Gamma$:

1. **Theorem 2.1** (`theorem_main_results`):
   $$\lambda_\Gamma > \inf_{\substack{\tilde\nu \in [0, 1] \\ \Delta \in (0, \pi/2)}} \max\bigl(B_1(\tilde\nu, \Delta), B_2(\tilde\nu, \Delta)\bigr).$$
2. **Theorem 2.2** (`theorem_main_result2`):
   $$\lambda_\Gamma > 0.81.$$
3. **Section 2 crude bound** (`theorem_crude_bound`):
   $$\lambda_\Gamma > \frac{3 + 2\sqrt{2}}{8} \approx 0.7285.$$

All definitions, intermediate lemmas, corollaries, and main theorems of `arXiv:2504.20229v2` are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external axiomatized theorems. The informal computer-evaluated remark $\lambda_\Gamma > 0.8246\text{ (numerically)}$ in Section 2 (`main.tex:100`) is a numerical illustration rather than a proved theorem in the source and is not claimed as a formalized theorem; all analytical results of the paper are proved formally.

One statement discrepancy in Lemma 3.2 (`main.tex:213–214`, where the left-closed interval $[\tau_2, \pi/2)$ conflicts with $\hat f(\tau_2) = 0$) is documented and repaired to the open interval $(\tau_2, \pi/2)$ in [Formalization Notes](#formalization-notes), matching the proof in Section 6.

## Canonical Mathematical Modeling

All declarations live in `namespace Papers.arxiv_2504_20229` and are stated directly on canonical mathematical types:

- **Smooth strictly convex closed loops**: modeled as $C^\infty$ arc-length parametrized $2\pi$-periodic simple planar curves $\gamma : \mathbb{R} \to \mathbb{C}$ with nonvanishing signed curvature `curvature γ := TauCeti.angleDeriv (deriv γ)` (`IsSmoothStrictlyConvexLoop`), bridged to canonical support-parametrized strictly convex curves `Geometry.SupportConvexCurve` of perimeter $2\pi$ (`exists_loop_of_supportConvexCurve`, `theorem_main_results_supportConvexCurve`) and linked to Hopf's Umlaufsatz (`TauCeti.turningIntegral_eq_two_pi_mul_jordanSign`).
- **Ground state existence & regularity**: proved via the direct method of the calculus of variations in the Sobolev space `TauCeti.W1p` on $(0, 2\pi)$, weak-derivative / Du Bois–Reymond bootstrapping to $C^2$ periodic eigenfunctions, and Sturm–Liouville uniqueness (`ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn`) for strict positivity (`exists_pos_groundState`).
- **Total variation & Wirtinger estimates**: Lemma 3.6 applies the interval Wirtinger inequality (`TauCeti.integral_sq_le_wirtinger_of_hasDerivAt`), and Lemma 3.2 is proved both directly for absolutely continuous functions (`lower_bound_variation_f`) and on `TauCeti.W1p volume ⟨Ioo 0 (2 * π), isOpen_Ioo⟩ 1` (`lower_bound_variation_w1p`).
- **Non-vacuity & benchmark witnesses**: `Witnesses.lean` and `MainBound.lean` prove `loopGroundEnergy unitCircleLoop = 1` on the unit circle and verify all hypotheses and conclusions of Theorems 2.1 and 2.2 on an explicit non-circular, non-centrally-symmetric smooth oval with support function $h(\psi) = 1 + \frac{1}{20}\cos(3\psi)$ (`exists_noncircular_oval_satisfying_main_theorems`).

## Module Structure & Source Correspondence

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2504_20229/Defs.lean) | Sections 1, 2, 3.1–3.2, 3.4–3.6 | `G`, `B1`, `B2`, `boundDomain`, `mainLowerBound`, `curvature`, `IsSmoothStrictlyConvexLoop`, `IsTangentAngle`, `energyFunctional`, `groundStateEnergy`, `loopGroundEnergy`, `IsPeriodicEigenfunction`, `evenComponent`, `oddComponent`, `totalVariation`, `IsCriticalPoint`, `IsCriticalAngle`, `coordX`, `coordY`, `projH`, `xyEnergy`, `energyProj`, `vecX`, `vecXHat`, `vecV`, `vecN`, `dot3` |
| [`GroundState.lean`](Papers/arxiv_2504_20229/GroundState.lean) | Section 1, Section 3.1 | `groundStateEnergy_le_energyFunctional`, `groundStateEnergy_nonneg`, `energyFunctional_eq_of_isPeriodicEigenfunction`, `exists_pos_groundState` |
| [`CurvePrelims.lean`](Papers/arxiv_2504_20229/CurvePrelims.lean) | Sections 3.1–3.5 | `exists_isTangentAngle_of_isSmoothStrictlyConvexLoop`, `IsTangentAngle.exists_inv`, `upper_bound_variation_f` (Lemma 3.1), `at_least_six_critical_points` (Lemma 3.5), `bound_on_I_from_f` (Lemma 3.6), `facts_about_I` (Lemma 3.8) |
| [`TotalVariationBound.lean`](Papers/arxiv_2504_20229/TotalVariationBound.lean) | Section 3.3, Section 6 | `lower_bound_variation_f` & `lower_bound_variation_w1p` (Lemma 3.2, repaired open left endpoint), `relaxed_lower_bound_variation_f` (Corollary 3.3), `dual_use_corollary` (Corollary 3.4), `erratum_lower_bound_closed_interval_unsatisfiable`, `exists_witness_lower_bound_variation_f` |
| [`ThreeAngles.lean`](Papers/arxiv_2504_20229/ThreeAngles.lean) | Sections 4.1–4.3 | `three_angles_lemma` (Lemma 4.1), `two_angles_corollary` (Corollary 4.2), `two_angles_equal_I_corollary` (Corollary 4.3), `one_sub_threeAnglesC_lt_xyEnergy`, `three_angles_min_le_xyEnergy`, `le_xyEnergy_of_Icc_cover`, `le_xyEnergy_of_Ico_cover`, `le_xyEnergy_of_finset_Icc_cover_two_pi` |
| [`NumericalBound.lean`](Papers/arxiv_2504_20229/NumericalBound.lean) | Section 2, Section 5 | `crude_lower_bound`, `deltaMin`, `levelSetL`, `reduction_to_levelSetL`, `B2_on_L`, `F_le_tangent`, `inv_G_ge_sq`, `H_le_linear`, `B2_on_L_ge_linear`, `cardanoD0`, `cubicPoly_cardanoD0`, `fTilde_cardanoD0_le`, `fTilde_cardanoD0_gt_081`, `mainLowerBound_gt_081`, `theorem_main_result2_of_main_result` |
| [`Witnesses.lean`](Papers/arxiv_2504_20229/Witnesses.lean) | Non-vacuity & canonical bridge | `exists_loop_of_supportConvexCurve`, `unitCircleLoop`, `loopGroundEnergy_unitCircleLoop`, `ovalSupportCurve`, `not_isCentrallySymmetric_ovalSupportCurve`, `not_isCircle_ovalSupportCurve`, `exists_noncircular_smoothStrictlyConvexLoop` |
| [`MainBound.lean`](Papers/arxiv_2504_20229/MainBound.lean) | Section 2, Section 3.5, Sections 4.2–4.3 | `evenly_distributed_critical_angles` & `evenly_distributed_critical_angles_loop` (Lemma 3.7), `estimate_lambda_interval` & `estimate_lambda_interval_loop` (Lemma 4.4), `main_result_tangentAngle`, `theorem_main_results` (Theorem 2.1), `theorem_main_result2` (Theorem 2.2), `theorem_crude_bound`, `theorem_main_results_supportConvexCurve`, `exists_noncircular_oval_satisfying_main_theorems` |
| [`../arxiv_2504_20229.lean`](Papers/arxiv_2504_20229/) | Entrypoint | Re-exports all eight modules above |
