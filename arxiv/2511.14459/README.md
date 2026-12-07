# Hölder Regularity in Bang-Bang Type Affine Optimal Control Problems (`arXiv:2511.14459v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Alberto Domínguez Corella and Vladimir M. Veliov,
*Hölder Regularity in Bang-Bang Type Affine Optimal Control Problems* (`arXiv:2511.14459v1`,
compiled source `Sozopol_rev1.tex`).

## Formalization Notes

Formalization notes and compiled-source statement discrepancies recorded during the Lean 4
formalization of Alberto Domínguez Corella and Vladimir M. Veliov, *Hölder Regularity in Bang-Bang
Type Affine Optimal Control Problems* (`arXiv:2511.14459v1`, compiled file
`Sozopol_rev1.tex`).

### 1. Theorem 2.1 Display Exponent (line 387)

- **Source statement**: In Theorem 2.1 (line 387), the displayed inequality prints
  \[
    d_{\mathcal{Y}}(y, \hat y) \le \kappa\, d_{\mathcal{Z}}(z, \hat z)^{-\nu^2},
  \]
  whereas the immediately following sentence (line 390) states that $\Phi$ is Hölder strongly
  metrically subregular with exponent $1/\nu^2$, and the proof (lines 497–499) establishes
  $d_{\mathcal{Y}}(y, \hat y) \le \kappa\, \|z\|_{\mathcal{Z}}^{1/\nu^2}$ (for $\hat z = 0$).
- **Mathematical note**: For $\nu \ge 1$ and $0 < d_{\mathcal{Z}}(z, \hat z) < 1$, one has
  $d_{\mathcal{Z}}(z, \hat z)^{-\nu^2} > 1$ (diverging to $+\infty$ as $z \to \hat z$), so the
  negative exponent yields a vacuous bound rather than Hölder strong metric subregularity (which
  requires a positive exponent $\theta > 0$ so that $d_{\mathcal{Z}}(z, \hat z)^\theta \to 0$).
- **Formalization**: `holder_subregularity_of_l1_bound` and
  `isHolderStronglyMetricallySubregularAt_optimalityMap` in
  `Papers/arxiv_2511_14459/MainTheorem.lean` formalize the intended and proved positive exponent
  $1/\nu^2$.

### 2. Residual Space Codomain Dimension & Normal Cone Interval (lines 300, 315)

- **Source statement**: On line 300, the codomain space $\mathcal{Z}$ is printed as
  $L^1([0, T]; \mathbb{R}^n) \times \mathbb{R}^n \times L^1([0, T]; \mathbb{R}^n) \times
  \mathbb{R}^n \times L^\infty([0, T]; \mathbb{R}^n)$, while the fifth component of $\Phi$
  (lines 231, 312–315) is $\nabla_u H(\cdot, x, p) + N_{\mathcal{U}}(u) \subseteq
  L^\infty([0, T]; \mathbb{R}^m)$ where $U \subseteq \mathbb{R}^m$. In addition, line 315 writes
  `for a.e. t \in [\tau, T]` instead of `[0, T]` in the definition of $N_{\mathcal{U}}(u)$.
- **Formalization**: `ResidualSpace` and `controlNormalCone` in
  `Papers/arxiv_2511_14459/Spaces.lean` use control dimension `m` (`EuclideanSpace ℝ (Fin m)`) and
  the full interval `[0, T]`.

### 3. Implicit Continuity of $\hat\sigma$ and Constant $\kappa_1$ (lines 416, 432, 497)

- **Source statement**:
  1. In Lemma 2 (line 416), the proof sets
     $\delta := \inf \{|\hat\sigma_e(t)| : e \in E,\; t \in \Sigma(\tau)\} > 0$. Under Assumption 1
     alone, the coefficients $B(t, x)$ and $s(t, x)$ are measurable in $t$, so $\hat\sigma(t) =
     B(t, \hat x(t))^\top \hat p(t) + s(t, \hat x(t))$ is bounded measurable rather than necessarily
     continuous on the compact set $\Sigma(\tau)$.
  2. Without continuity of $\hat\sigma$ on $[0, T]$, Lemma 1, Lemma 2, Lemma 3, and Theorem 2.1 can
     all fail:
     - `discontinuousProblem` in `Papers/arxiv_2511_14459/Counterexamples.lean` ($T = 2$,
       $U = [0, 1]$, $\alpha = 0$, $\beta(t) = t$ on $[0, 1]$ and $\beta(t) = t - 1$ on $(1, 2]$)
       is formally proved to satisfy Assumption 1, $0 \in \Phi(0, 0, 0)$, Assumption 3 ($\nu = 1$),
       and Assumption 2 ($\nu = 1$), yet violates Lemma 2 (`discontinuousProblem_not_lemma2`),
       Lemma 3 (`discontinuousProblem_not_lemma3`), and Theorem 2.1
       (`discontinuousProblem_not_theorem1_l1`).
     - `flatJumpProblem` in `Papers/arxiv_2511_14459/Counterexamples.lean` ($T = 2$,
       $U = [0, 1]$, $\alpha = 0$, $\beta(t) = t$ on $[0, 1]$ and $\beta(t) = (t - 1)^2$ on
       $(1, 2]$) satisfies Assumption 1, $0 \in \Phi(0, 0, 0)$, and Assumption 3 ($\nu = 1$), yet
       violates Lemma 1's growth estimate (`flatJumpProblem_not_lemma1_growth`).
  3. In Lemma 3 (line 432), the bound on $\|\hat\sigma - \sigma\|_\infty$ is
     written $\rho_0$ in the statement and $\rho_1$ in the proof (line 456); in the proof of
     Theorem 2.1 (line 497), the factor $\kappa_1$ from Lemma 3 is omitted when substituting
     $\varepsilon = \kappa_1 \|\sigma - \hat\sigma\|_\infty^{1/\nu}$ into $d^*(\tilde u, \hat u)
     \le \varepsilon$.
- **Formalization**: `exists_pos_abs_inner_switching_ge_mul_rpow`,
  `exists_piecewise_const_vertex_ae_eq`, `exists_pos_integral_switching_ge_l1_rpow`,
  `lemma1_bangBang_and_growth`, `exists_pos_ae_eq_offZeroSet_of_norm_sub_le`,
  `exists_pos_bangBangDist_le_of_norm_sub_le`, `holder_subregularity_of_l1_bound`, and
  `isHolderStronglyMetricallySubregularAt_optimalityMap` take
  `ContinuousOn σHat (Icc 0 P.T)` explicitly, unify $\rho_1$, and track the exact constant
  $\kappa = \kappa_1 c_\sigma^{1/\nu} + c_{w,1,1}$.

### 4. Section 4 Example Regularity Notes (lines 510–511)

- **Source statement**: Line 510 assumes $\alpha : [0, +\infty) \to \mathbb{R}$ is differentiable
  with Lipschitz derivative, attains its minimum at $0$, and satisfies $\alpha'(x) \ge 0$ on
  $[0, +\infty)$, giving $\alpha(x) = x^2$ and $\alpha(x) = 1 - e^{-x^2}$ as examples (line 511),
  and concludes $(\hat x, \hat p, \hat u) = (0, 0, 0)$ satisfies $\dot p(t) + \alpha'(x(t)) = 0$
  with $p(T) = 0$.
- **Mathematical note**:
  1. For $\hat p = 0$ and $\hat x = 0$ to solve $\dot p(t) + \alpha'(x(t)) = 0$, one needs
     $\alpha'(0) = 0$ (which follows from differentiability at $0$ when $\alpha$ is defined on an
     open neighborhood of $0$ and minimized at $0$, as for both $x^2$ and $1 - e^{-x^2}$).
  2. Globally on $\mathbb{R}$, $\alpha(x) = x^2$ has unbounded derivative $\alpha'(x) = 2x$ and is
     therefore globally Lipschitz only on a bounded state region (consistent with the commented
     compact state invariant set $X \subset \mathbb{R}^n$ in lines 192–193), whereas
     $\alpha(x) = 1 - e^{-x^2}$ has bounded derivative $2 x e^{-x^2}$ and satisfies Assumption 1
     globally on $\mathbb{R}$.
- **Formalization**: `section4_zero_mem_optimalityMap` in `Papers/arxiv_2511_14459/Example.lean`
  includes `deriv α 0 = 0` explicitly, and `gaussianExample_joint_theorem1_witness` instantiates
  Theorem 2.1 globally on $\mathbb{R}$ using $\alpha(x) = 1 - e^{-x^2}$.

## Source & Attribution

- **Title**: *Hölder Regularity in Bang-Bang Type Affine Optimal Control Problems*
- **Author(s)**: Alberto Domínguez Corella, Vladimir M. Veliov
- **Copyright**: Copyright © 2022–2025 Alberto Domínguez Corella, Vladimir M. Veliov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.14459v1 (`arXiv:2511.14459v1`, submitted 2025-11-18); DOI: https://doi.org/10.1007/978-3-030-97549-4_35; *Large-Scale Scientific Computing*, Lecture Notes in Comput. Sci. 13127 (2022), 306–313
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper establishes Hölder Strong Metric Subregularity (HSMs-R) with exponent $1/\nu^2$ for the
Pontryagin optimality map $\Phi : \mathcal{Y} \rightrightarrows \mathcal{Z}$ of an affine-in-control
optimal control problem on $[0, T]$ with a compact convex polytope control set $U \subset \mathbb{R}^m$,
where the control space $\mathcal{U}$ is equipped with a bang-bang shift-invariant metric $d^*$
measuring proximity away from the switching zero set $\hat Z$ of the reference switching function
$\hat\sigma$.

All definitions, intermediate lemmas, the main theorem, and the Section 4 example are formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Reusable mathematical foundations**:
  - `PaperLib.Geometry.Convex.Polytope.EdgeDirections`: adjacent vertices, unit edge directions
    $E(P)$ and $E_P(v)$ of convex polytopes, finiteness of edge directions, vertex edge-cone
    generation, strict vertex optimality, and quantitative edge-margin minimality.
  - `PaperLib.Optimization.MetricRegularity.HolderSubregularity`: Hölder strong metric
    subregularity (HSMs-R) and Lipschitz strong metric subregularity (SMs-R) of set-valued maps on
    pseudometric spaces (Definition 1).
- **Paper formalization (`namespace Papers.arxiv_2511_14459`)**:
  - `Papers/arxiv_2511_14459/Spaces.lean`: bang-bang metric $d^*$ (`bangBangDist`) and `MetricSpace`
    on `AdmissibleControl`, $W^{1,1}([0, T]; \mathbb{R}^n)$ (`W11Interval`) and `MetricSpace`,
    product spaces `StateAdjointControl` ($\mathcal{Y}$) and `ResidualSpace` ($\mathcal{Z}$),
    control normal cone `controlNormalCone`, `AffineControlProblem`, Hamiltonian, optimality map
    `optimalityMap`, and Assumptions 1 and 3 (`SatisfiesAssumption1`, `SatisfiesAssumption3`).
  - `Papers/arxiv_2511_14459/SwitchingLemmas.lean`: finiteness of $\hat Z$ (`finite_switchingZeroSet`),
    Lemma 2 (`exists_pos_abs_inner_switching_ge_mul_rpow`), Lemma 1 (`lemma1_bangBang_and_growth`,
    proved directly from `EdgeDirections` and Assumption 3), Lemma 3
    (`exists_pos_ae_eq_offZeroSet_of_norm_sub_le` and `exists_pos_bangBangDist_le_of_norm_sub_le`),
    and sufficiency of equation `(10)` (`assumption2_of_switching_perturbation_bound`).
  - `Papers/arxiv_2511_14459/GronwallBounds.lean`: exact state-adjoint solution predicate
    `IsStateAdjointSolution`, Assumption 2 (`SatisfiesAssumption2`), and uniform Grönwall bounds
    (`exists_state_adjoint_gronwall_bounds`).
  - `Papers/arxiv_2511_14459/MainTheorem.lean`: Theorem 2.1 (`holder_subregularity_of_l1_bound` and
    `isHolderStronglyMetricallySubregularAt_optimalityMap`) with exponent $1/\nu^2$.
  - `Papers/arxiv_2511_14459/Example.lean`: Section 4 example (`section4Problem`), uniqueness of
    $(0, 0, 0)$, general verification of Assumption 3 at $\nu$ and its failure at $\nu - 1$ for
    arbitrary $\nu$-times differentiable $\beta : [0, T] \to \mathbb{R}$
    (`section4_assumption3_of_iteratedDerivWithin`,
    `section4_not_assumption3_pred_of_iteratedDerivWithin`, `section4_assumption3_of_contDiffOn`,
    `section4_not_assumption3_pred_of_contDiffOn`), verification of Assumption 2
    (`section4_assumption2_of_assumption3`, `section4_assumption2_of_iteratedDerivWithin`),
    polynomial specialization $\beta(t) = t^\nu$, and a concrete globally Lipschitz non-quadratic
    witness (`gaussianExampleProblem` with $\alpha(x) = 1 - e^{-x^2}$, $\beta(t) = t^2$, $\nu = 2$,
    exponent $1/4$).
  - `Papers/arxiv_2511_14459/Counterexamples.lean`: explicit counterexamples (`discontinuousProblem`,
    `flatJumpProblem`) proving that continuity of $\hat\sigma$ on $[0, T]$ is mathematically
    necessary for Lemma 1, Lemma 2, Lemma 3, and Theorem 2.1.

See `## Formalization Notes` for minor compiled-source statement discrepancies.
