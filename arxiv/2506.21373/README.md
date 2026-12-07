# Proximal Aiming in Weak KAM Theory with Nonsmooth Lagrangian (`arXiv:2506.21373v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yurii Averboukh, *"Proximal aiming in weak KAM theory with nonsmooth Lagrangian"* (`th49_aiming_weak_KAM_en_ba.tex`, `arXiv:2506.21373v2`), verified under standard Lean axioms.

## Formalization Notes

Formalization notes documenting minor statement discrepancies identified in the compiled LaTeX source `th49_aiming_weak_KAM_en_ba.tex` (`arXiv:2506.21373v2`), together with compiling counterexamples and amended statements.

### 1. Upper Moreau–Yosida Supergradient Scaling in `(K4)` (`\label{lower:prop:superdiff}`, line 261)

- **Source statement**: In `arXiv:2506.21373v2` (`th49_aiming_weak_KAM_en_ba.tex:253–267`), the upper Moreau–Yosida sup-convolution $\phi^\varkappa$ is defined with penalty $\frac{1}{2\varkappa}|v|^2$ (replacing $\frac{1}{2\varkappa^2}|v|^2$ from v1), and `(K2)` and `(K6)` are updated accordingly, but property `(K4)` (`\label{lower:prop:superdiff}`, line 261) retains the v1 formula
  $$p^\varkappa[x] \triangleq \varkappa^{-2}(b^\varkappa[x])^\top \in \partial_P^+\phi(x + b^\varkappa[x]).$$
- **Counterexample**: Theorem `upperMoreauSupergrad_inv_sq_counterexample` in [`Counterexamples.lean`](Papers/arxiv_2506_21373/Counterexamples.lean) shows that for the $1$-Lipschitz function $\phi(y) = -\rho_{\mathbb{T}^1}(y, 0)$ on `UnitAddTorus (Fin 1)`, $x = \frac{1}{4} \pmod{1}$, and $\varkappa = \frac{1}{10}$, the displacement $b = -\frac{1}{10}$ is an upper Moreau–Yosida maximizer (`IsUpperMoreauMaximizer`), yet $\varkappa^{-2} b^\top$ neither lies in $\partial_P^+\phi(x + b)$ (`proximalSuperdiff`) nor satisfies the `(K5)` norm bound $\|p^\varkappa[x]\| \le 1$.
- **Formalized statement**: [`LowerBound.lean`](Papers/arxiv_2506_21373/LowerBound.lean) defines `upperMoreauSupergrad` as $\varkappa^{-1} b^\top$, establishing both `(K4)` (`upperMoreauSupergrad_mem_proximalSuperdiff`) and `(K5)` (`norm_upperMoreauSupergrad_le`) as well as `(K6)` (`upperMoreauYosida_torusShift_ge`).

### 2. Outer Limit vs. Upper Limit in Long-Time Averaged Action (`\label{weak:corollary:averaged}`, line 451)

- **Source statement**: Corollary 5.2 (`\label{weak:corollary:averaged}`, `th49_aiming_weak_KAM_en_ba.tex:450–451`) writes that for every $\varepsilon > 0$ there exists $\varkappa_0 > 0$ such that for all $\varkappa \in (0, \varkappa_0]$ and $y \in \mathbb{T}^d$,
  $$\lim_{r \to +\infty} \limsup_{d(\Delta) \downarrow 0} \frac{1}{r} \int_0^r L(x_{y,\varkappa,r,\Delta}(t), v_{y,\varkappa,r,\Delta}(t))\,dt \le -\overline{H} + \varepsilon.$$
  For a fixed parameter $\varkappa > 0$, dividing Theorem 5.1 by $r$ bounds $\limsup_{r \to +\infty}$, without implying existence of $\lim_{r \to +\infty}$.
- **Counterexample**: Theorems `exists_feedback_avg_action_not_tendsto` (`EReal`) and `exists_feedback_avg_action_real_not_tendsto` (`ℝ`) in [`AveragedCounterexample.lean`](Papers/arxiv_2506_21373/AveragedCounterexample.lean) construct a `C¹` potential $\varphi$ and a globally Lipschitz $90^\circ$-rotation-equivariant four-saddle heteroclinic vector field $f$ on `UnitAddTorus (Fin 2)` with continuous superlinear Lagrangian $L(x, v) = \frac{1}{2}|v - f(x)|^2 - \nabla\varphi(x) v$ and viscosity solution $(\varphi, 0)$, such that for every $\varkappa_0 > 0$ there exist $\varkappa \in (0, \varkappa_0]$ and $y \in \mathbb{T}^2$ for which $\limsup_{d(\Delta)\downarrow 0} \frac{1}{r}\int_0^r L\,dt$ oscillates between at least $35\varkappa^2$ and at most $10\varkappa^2$ as $r \to +\infty$, so $\lim_{r \to +\infty}$ does not exist.
- **Formalized statement**: [`WeakKAM.lean`](Papers/arxiv_2506_21373/WeakKAM.lean) proves the valid upper-limit inequality via `Filter.limsup ... atTop` in `limsup_atTop_feedback_avg_action_le`.

### 3. Nonnegativity of Smoothing Kernels in Subsolution Mollification (`\label{mather:lm:subsol}`, line 486)

- **Source statement**: Lemma 6.4 (`\label{mather:lm:subsol}`, `th49_aiming_weak_KAM_en_ba.tex:485–489`) defines a smoothing kernel $\eta \in C^\infty(\mathbb{R}^d)$ by the conditions that $\eta$ vanishes outside $\mathbb{B}_1$ and satisfies $\int_{\mathbb{B}_1} \eta(v)\,dv = 1$ (without requiring $\eta \ge 0$), and defines $\varphi^{(\delta)}(x) \triangleq \int_{\mathbb{B}_1} \varphi(x - w)\eta_\delta(w)\,dw$. The proof at line 507 multiplies the almost-everywhere Hamilton–Jacobi subsolution inequality by $\eta_\delta(w)$ and integrates over $\mathbb{B}_\delta$, which requires $\eta \ge 0$ (and integration over $\mathbb{B}_\delta$ or $\mathbb{R}^d$ when $\delta > 1$).
- **Counterexample**: Theorem `exists_signed_kernel_not_isSubsolution` in [`Mollification.lean`](Papers/arxiv_2506_21373/Mollification.lean) (re-exported as `signed_smoothing_kernel_counterexample` in [`Counterexamples.lean`](Papers/arxiv_2506_21373/Counterexamples.lean)) constructs an explicit smooth compactly supported unit-integral signed kernel $\eta \in C^\infty(\mathbb{R}^1)$, a continuous superlinear Lagrangian $L$, and a Lipschitz viscosity subsolution $(\varphi, \frac{1}{2})$ on `UnitAddTorus (Fin 1)` for which $(\varphi^{(\delta)}, \frac{1}{2} + \omega_{C_3}(\delta))$ at $\delta = \frac{1}{2}$ fails to be a viscosity subsolution.
- **Formalized statement**: [`Mollification.lean`](Papers/arxiv_2506_21373/Mollification.lean) includes `∀ v, 0 ≤ η v` in `IsSmoothingKernel` and integrates over `EuclideanSpace ℝ (Fin d)` in `mollifyTorus` (which coincides with the integral over `closedBall 0 δ` for all $\delta > 0$ by `mollifyTorus_eq_setIntegral_closedBall_delta` and over `closedBall 0 1` for $0 < \delta \le 1$ by `mollifyTorus_eq_setIntegral_closedBall_one`), proving `isSubsolution_mollifyTorus`.

### 4. Mañé Critical Value Symbol in Theorem 6.3 (`\label{mather:th:mather}`, line 479)

- **Source statement**: Theorem 6.3 (`\label{mather:th:mather}`, `th49_aiming_weak_KAM_en_ba.tex:479–480`) writes "Moreover, if $H$ is a Mañé critical value, then $\int_{\mathbb{T}^d \times \mathbb{R}^d} L(x, v)\,\mu(d(x, v)) = -\overline{H}$," where $H$ is a typographical slip for the constant $\overline{H}$. [`Mather.lean`](Papers/arxiv_2506_21373/Mather.lean) formalizes this via `IsManeCriticalValue L H_bar` in `integral_eq_neg_maneCriticalValue`.

## Source & Attribution

- **Title**: *Proximal aiming in weak KAM theory with nonsmooth Lagrangian*
- **Author(s)**: Yurii Averboukh
- **Copyright**: Copyright © 2025 Yurii Averboukh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.21373 (`arXiv:2506.21373v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

On the $d$-dimensional flat torus $\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$ (`UnitAddTorus (Fin d)`) with tangent space $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), consider a continuous Lagrangian $L : \mathbb{T}^d \times \mathbb{R}^d \to \mathbb{R}$ satisfying uniform superlinear velocity growth (`IsSuperlinearLagrangian`):
$$\lim_{|v| \to \infty} \inf_{x \in \mathbb{T}^d} \frac{L(x, v)}{|v|} = +\infty,$$
without assuming differentiability or convexity of $L$. Let $H(x, p) = \sup_{v \in \mathbb{R}^d} (p v - L(x, v))$ (`legendreHamiltonian`) denote the Legendre–Fenchel Hamiltonian, and consider the stationary Hamilton–Jacobi equation
$$H(x, -\nabla \varphi(x)) = \overline{H}.$$

Using the lower Moreau–Yosida infimal convolution $\varphi_\varkappa(x) = \inf_{v \in \mathbb{R}^d} \bigl(\varphi(x + v) + \frac{1}{2\varkappa}|v|^2\bigr)$ (`moreauYosida`), proximal aiming feedback selections $\mathbbm{v}_\varkappa[x] \in \operatorname{Argmax}_{v \in \mathbb{R}^d} [-p_\varkappa[x] v - L(x + b_\varkappa[x], v)]$ (`proximalAimingFeedback`), and Krasovskii–Subbotin step-by-step Euler motions (`eulerTrajectory`, `eulerControl`), the formalization proves:

1. **Upper action bound for Lipschitz viscosity supersolutions** (`Feedback`): for every Lipschitz viscosity supersolution $(\varphi, \overline{H})$ and $\varepsilon > 0$, there exist $\varkappa_0 > 0$ and $\delta : (0, \varkappa_0] \to (0, \infty)$ such that for all $r > 0$, $\varkappa \in (0, \varkappa_0]$, partitions $\Delta$ with fineness $d(\Delta) \le \delta(\varkappa)$, and initial states $y \in \mathbb{T}^d$,
   $$\varphi(x_{y,\varkappa,r,\Delta}(r)) + \int_0^r L(x_{y,\varkappa,r,\Delta}(t), v_{y,\varkappa,r,\Delta}(t))\,dt \le \varphi(y) - \overline{H}r + (r + 1)\varepsilon.$$
2. **Global lower action bound for Lipschitz viscosity subsolutions** (`LowerBound`): via the upper Moreau–Yosida sup-convolution $\varphi^\varkappa$ and properties `(K1)`–`(K6)`, for every Lipschitz viscosity subsolution $(\varphi, \overline{H})$, $r > 0$, and admissible controlled process $(x, v)$ on $[0, r]$,
   $$\varphi(x(r)) + \int_0^r L(x(t), v(t))\,dt \ge \varphi(x(0)) - \overline{H}r.$$
3. **Nonsmooth weak KAM theorem and averaged payoff convergence** (`WeakKAM`): existence and uniqueness of a continuous viscosity solution $(\varphi, \overline{H})$ (Lions–Papanicolaou–Varadhan vanishing discount and periodic Perron construction), the forward Lax–Oleinik semigroup identity $T^+_r \varphi = \varphi - r\overline{H}$ (`laxOleinik_eq_sub_mul`), asymptotic mesh-refinement realization (`feedback_limsup_real_le`), and convergence of minimal long-time averaged action to $-\overline{H}$ (`tendsto_minimalAvgAction`, `limsup_atTop_feedback_avg_action_le`).
4. **Existence of Mather measures and Mañé critical value identity** (`Mollification`, `Mather`): quantitative viscosity subsolution stability under smooth convolution mollification (`isSubsolution_mollifyTorus`), Prokhorov compactness of time-averaged occupation measures along proximal aiming trajectories (`exists_isHolonomicMeasure_integral_le`), unconditional existence of a Mather minimizing holonomic probability measure $\mu$ (`exists_isMatherMeasure`), and the identity $\int_{\mathbb{T}^d \times \mathbb{R}^d} L(x, v)\,d\mu(x, v) = -\overline{H}$ (`integral_eq_neg_maneCriticalValue`, `mather_existence_and_mane_critical_value`).

## Module Structure

- [`Papers/arxiv_2506_21373.lean`](Papers/arxiv_2506_21373/): Root umbrella importing and re-exporting all modules below.
- [`Papers/arxiv_2506_21373/Preliminaries.lean`](Papers/arxiv_2506_21373/Preliminaries.lean): Torus translations (`torusShift`), Euclidean quotient metric (`torusDist`, `minDisp`), `IsTorusLipschitz`, controlled processes (`IsControlledProcess`), extended-real curve action (`curveActionEReal`), Hadamard and proximal sub- and superdifferentials (`hadamardSubdiff`, `hadamardSuperdiff`, `proximalSubdiff`, `proximalSuperdiff`), and equivalence with smooth test-function viscosity sub- and supersolutions.
- [`Papers/arxiv_2506_21373/MoreauYosida.lean`](Papers/arxiv_2506_21373/MoreauYosida.lean): Superlinear Lagrangians (`IsSuperlinearLagrangian`), Legendre Hamiltonian (`legendreHamiltonian`), viscosity solution predicates (`IsSubsolution`, `IsSupersolution`, `IsViscositySolution`), automatic Lipschitz regularity of continuous subsolutions (`exists_isTorusLipschitz_of_isSubsolution`), and Moreau–Yosida infimal convolution properties (`moreauYosida`, `IsMoreauMinimizer`, `moreauMinimizer`, `moreauSubgrad`, `O(κ)` displacement and uniform approximation bounds, Lipschitz preservation, proximal subgradient inclusion, and quadratic Taylor bounds).
- [`Papers/arxiv_2506_21373/Feedback.lean`](Papers/arxiv_2506_21373/Feedback.lean): Configuration modulus of continuity (`lagrangianModulus`), proximal aiming feedback (`IsProximalAimingVelocity`, `proximalAimingFeedback`) and uniform velocity bound (`feedbackBound`), Krasovskii–Subbotin partition trajectories (`TimePartition`, `eulerNodes`, `eulerTrajectory`, `eulerControl`), and the upper action estimate (`feedback_action_le_explicit`, `feedback_upper_estimate`).
- [`Papers/arxiv_2506_21373/LowerBound.lean`](Papers/arxiv_2506_21373/LowerBound.lean): Upper Moreau–Yosida sup-convolution (`upperMoreauYosida`), negation duality, properties `(K1)`–`(K6)`, and the global viscosity subsolution lower estimate (`subsolution_lower_estimate_ereal`, `subsolution_lower_estimate`).
- [`Papers/arxiv_2506_21373/WeakKAM.lean`](Papers/arxiv_2506_21373/WeakKAM.lean): Forward Lax–Oleinik semigroup (`laxOleinikEReal`, `laxOleinik`), nonsmooth weak KAM theorem (`weak_kam_nonsmooth`), averaged action convergence (`tendsto_minimalAvgAction`, `limsup_atTop_feedback_avg_action_le`), periodic viscosity existence and Mañé critical value uniqueness (`exists_isViscositySolution`, `exists_unique_isManeCriticalValue`), and the non-differentiable model Lagrangian witness (`nonsmoothModelLagrangian_joint_witness`).
- [`Papers/arxiv_2506_21373/Mollification.lean`](Papers/arxiv_2506_21373/Mollification.lean): $C^1$ torus gradients (`IsC1Torus`, `torusGrad`), holonomic and Mather probability measures (`IsHolonomicMeasure`, `IsMatherMeasure`), smooth convolution mollification (`IsSmoothingKernel`, `mollifyTorus`, `isSubsolution_mollifyTorus`), and variational lower/upper measure bounds.
- [`Papers/arxiv_2506_21373/Mather.lean`](Papers/arxiv_2506_21373/Mather.lean): Unconditional existence of Mather measures (`exists_isMatherMeasure`), Mañé critical value action identity (`integral_eq_neg_maneCriticalValue`, `mather_existence_and_mane_critical_value`), and explicit Mather measure witness on `nonsmoothModelLagrangian`.
- [`Papers/arxiv_2506_21373/Counterexamples.lean`](Papers/arxiv_2506_21373/Counterexamples.lean): Compiling counterexamples on `UnitAddTorus (Fin 1)` for `(K4)` (`upperMoreauSupergrad_inv_sq_counterexample`) and Lemma 6.4 (`signed_smoothing_kernel_counterexample`).
- [`Papers/arxiv_2506_21373/AveragedCounterexample.lean`](Papers/arxiv_2506_21373/AveragedCounterexample.lean): Four-saddle heteroclinic cycle counterexample on `UnitAddTorus (Fin 2)` refuting the literal `\lim_{r \to +\infty}` claim in Corollary 5.2 (`exists_feedback_avg_action_not_tendsto`, `exists_feedback_avg_action_real_not_tendsto`).

## Scope & Verification Notes

- All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.
- Minor statement discrepancies between the literal formulas in `arXiv:2506.21373v2` and their corrected formulations are documented with compiling counterexamples in `## Formalization Notes`.
