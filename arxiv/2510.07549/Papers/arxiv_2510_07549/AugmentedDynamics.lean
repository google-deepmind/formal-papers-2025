module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Qifan Chen, Zhongshu Xu, Jinjin Zhang, Dongbin Xiu, "Targeted Digital Twin via Flow
Map Learning and Its Application to Fluid Dynamics", arXiv:2510.07549 (v1),
https://arxiv.org/abs/2510.07549v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_07549.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Augmented Dynamics and Memory-Based Flow Map Learning (`arXiv:2510.07549`)

Formalization of Section 2.4 (Flow Map Learning for incomplete dynamical equations) and
Section 3.1 (Mathematical Motivation for Targeted Digital Twins) from Qifan Chen, Zhongshu Xu,
Jinjin Zhang, and Dongbin Xiu, *Targeted Digital Twin via Flow Map Learning and Its Application
to Fluid Dynamics* (`arXiv:2510.07549v1`, `main.tex` lines
270–380).

## Main declarations

* `Papers.arxiv_2510_07549.literalSourceQoIDeriv`,
  `Papers.arxiv_2510_07549.literalSourceAugmentedRHS`: the literal quantity-of-interest derivative
  $D_u \mathcal{H}(u; \beta) \cdot \mathcal{F}(u; \beta)$ and augmented vector field written in
  Eqs. (9)–(10) of `arXiv:2510.07549v1` (`main.tex` lines 354–373).
* `Papers.arxiv_2510_07549.erratum_eq9_eq10_false_in_general`: explicit 1-dimensional
  counterexample showing that $v_t = D_u \mathcal{H}(u; \beta) \cdot \mathcal{F}(u; \beta)$ fails
  whenever $\mathcal{F}(u; \alpha) \neq \mathcal{F}(u; \beta)$ and
  $D_u \mathcal{H}(u; \beta) \neq 0$.
* `Papers.arxiv_2510_07549.repairedQoIDeriv`, `Papers.arxiv_2510_07549.repairedAugmentedRHS`,
  `Papers.arxiv_2510_07549.repaired_qoi_deriv`,
  `Papers.arxiv_2510_07549.repaired_continuousTwin_qoi_deriv`,
  `Papers.arxiv_2510_07549.repaired_augmented_ode`: chain-rule derivative
  $v_t = D_u \mathcal{H}(u; \beta) \cdot \mathcal{F}(u; \alpha)$, its specialization to
  `ContinuousFullTwin` and `ContinuousQoIMap`, and autonomous first-order ODE for
  $z(t) = (u(t), v(t), \alpha, \beta)$ with $\alpha_t = 0$ and $\beta_t = 0$.
* `Papers.arxiv_2510_07549.intrinsicAugmentedRHS`,
  `Papers.arxiv_2510_07549.intrinsic_param_autonomous_embedding`,
  `Papers.arxiv_2510_07549.intrinsic_param_euclidean_embedding`: autonomous state-space embedding
  of a time-dependent intrinsic parameter $\theta(t)$ obeying $\theta_t = g(u, \theta)$.
* `Papers.arxiv_2510_07549.delayEmbedding`,
  `Papers.arxiv_2510_07549.exists_exact_memory_map_of_observable_injective`,
  `Papers.arxiv_2510_07549.exists_exact_memoryForecaster_of_observable_injective`: exact
  existence of a deterministic $(n_M + 1)$-lag memory closure
  $V_{n+1} = G(V_n, \dots, V_{n - n_M}; \gamma)$ (`MemoryForecaster`) whenever the
  delay-coordinate map $(U_{n - n_M}, p, q) \mapsto (V_n, \dots, V_{n - n_M}; \gamma)$ is
  injective on an invariant domain.
* `Papers.arxiv_2510_07549.cayley_hamilton_scalar_qoi_recurrence`,
  `Papers.arxiv_2510_07549.cayley_hamilton_memory_closure`: exact memory-$(N_U - 1)$ linear
  recurrence for any scalar linear observable $V_n = c \cdot U_n$ of $U_{n+1} = A U_n$ via
  Cayley–Hamilton.
* `Papers.arxiv_2510_07549.exists_no_memoryless_exact_map_of_oscillator`: 2-dimensional rotation
  witness demonstrating that no memoryless ($n_M = 0$) rule $G(V_n)$ can reproduce $V_{n+1}$,
  whereas an explicit $n_M = 1$ memory rule $G(V_n, V_{n-1})$ is exact for all $n \ge 1$.

## Source correspondence

* Section 2.4, memoryless FML (`Eq. (7)`, `main.tex` lines 294–296) and memory-based FML
  for partially observed states (`Eq. (8)`, `main.tex` lines 307–311):
  `Papers.arxiv_2510_07549.delayEmbedding`,
  `Papers.arxiv_2510_07549.exists_exact_memory_map_of_observable_injective`,
  `Papers.arxiv_2510_07549.exists_exact_memoryForecaster_of_observable_injective`,
  `Papers.arxiv_2510_07549.exists_no_memoryless_exact_map_of_oscillator`.
* Section 3.1, continuous full DT (`Eq. (1)`, `main.tex` line 188) and QoI (`Eq. (3)`,
  `main.tex` line 216), Eqs. (9)–(10) (`main.tex` lines 354–373):
  `Papers.arxiv_2510_07549.literalSourceQoIDeriv`,
  `Papers.arxiv_2510_07549.literalSourceAugmentedRHS`,
  `Papers.arxiv_2510_07549.erratum_eq9_eq10_false_in_general`,
  `Papers.arxiv_2510_07549.repairedQoIDeriv`, `Papers.arxiv_2510_07549.repairedAugmentedRHS`,
  `Papers.arxiv_2510_07549.repaired_qoi_deriv`,
  `Papers.arxiv_2510_07549.repaired_continuousTwin_qoi_deriv`,
  `Papers.arxiv_2510_07549.repaired_augmented_ode`.
* Section 3.1, intrinsic time-dependent parameter augmentation (`main.tex` line 374):
  `Papers.arxiv_2510_07549.intrinsicAugmentedRHS`,
  `Papers.arxiv_2510_07549.intrinsic_param_autonomous_embedding`,
  `Papers.arxiv_2510_07549.intrinsic_param_euclidean_embedding`.
* Section 3.1, Mori–Zwanzig / delay-coordinate QoI elimination (`main.tex` lines 376–380):
  `Papers.arxiv_2510_07549.exists_exact_memory_map_of_observable_injective`,
  `Papers.arxiv_2510_07549.exists_exact_memoryForecaster_of_observable_injective`,
  `Papers.arxiv_2510_07549.cayley_hamilton_scalar_qoi_recurrence`,
  `Papers.arxiv_2510_07549.cayley_hamilton_memory_closure`.

## Formalization Notes

In `arXiv:2510.07549v1` (`main.tex` lines 354–373, Eqs. (9)–(10)),
differentiating $v(t) = \mathcal{H}(u(t); \beta)$ along $u_t = \mathcal{F}(u; \alpha)$ with
time-independent parameters $\alpha, \beta$ yields
$v_t = D_u \mathcal{H}(u; \beta) \cdot \mathcal{F}(u; \alpha)$, whereas Eqs. (9)–(10) write
$v_t = \nabla_u \mathcal{H} \cdot \mathcal{F}(u; \beta)$ (evaluating $\mathcal{F}$ at the QoI
parameter $\beta$ rather than the state-evolution parameter $\alpha$). Theorem
`Papers.arxiv_2510_07549.erratum_eq9_eq10_false_in_general` gives a 1-dimensional counterexample
and Theorems `Papers.arxiv_2510_07549.repaired_qoi_deriv` and
`Papers.arxiv_2510_07549.repaired_augmented_ode` establish the repaired chain-rule identity and
autonomous augmented ODE.
-/

public section

namespace Papers.arxiv_2510_07549

open scoped Matrix

/-! ### Continuous Augmented ODE and Chain-Rule Repair (Section 3.1, Eqs. (9)–(10)) -/

/-- Literal quantity-of-interest derivative $D_u \mathcal{H}(u; \beta) \cdot \mathcal{F}(u; \beta)$
written in Eq. (9) of `arXiv:2510.07549v1` (`main.tex` line 355). -/
@[expose] noncomputable def literalSourceQoIDeriv {U V P : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℱ : U → P → U) (ℋ : U → P → V) (u : U) (β : P) : V :=
  fderiv ℝ (fun x ↦ ℋ x β) u (ℱ u β)

/-- Definitional unfolding of `literalSourceQoIDeriv`. -/
theorem literalSourceQoIDeriv_def {U V P : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℱ : U → P → U) (ℋ : U → P → V) (u : U) (β : P) :
    literalSourceQoIDeriv ℱ ℋ u β = fderiv ℝ (fun x ↦ ℋ x β) u (ℱ u β) :=
  rfl

@[simp, grind =]
theorem literalSourceQoIDeriv_apply {U V P : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℱ : U → P → U) (ℋ : U → P → V) (u : U) (β : P) :
    literalSourceQoIDeriv ℱ ℋ u β = fderiv ℝ (fun x ↦ ℋ x β) u (ℱ u β) :=
  rfl

/-- Literal augmented vector field
$(\mathcal{F}(u; \alpha), D_u \mathcal{H}(u; \beta) \cdot \mathcal{F}(u; \beta), 0, 0)$
written in Eq. (10) of `arXiv:2510.07549v1` (`main.tex` lines 360–373). -/
@[expose] noncomputable def literalSourceAugmentedRHS {U V P : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Zero P] (ℱ : U → P → U) (ℋ : U → P → V) (z : U × V × P × P) : U × V × P × P :=
  (ℱ z.1 z.2.2.1, literalSourceQoIDeriv ℱ ℋ z.1 z.2.2.2, 0, 0)

/-- Definitional unfolding of `literalSourceAugmentedRHS`. -/
theorem literalSourceAugmentedRHS_def {U V P : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Zero P] (ℱ : U → P → U) (ℋ : U → P → V) (z : U × V × P × P) :
    literalSourceAugmentedRHS ℱ ℋ z =
      (ℱ z.1 z.2.2.1, literalSourceQoIDeriv ℱ ℋ z.1 z.2.2.2, 0, 0) :=
  rfl

@[simp, grind =]
theorem literalSourceAugmentedRHS_apply {U V P : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Zero P] (ℱ : U → P → U) (ℋ : U → P → V) (z : U × V × P × P) :
    literalSourceAugmentedRHS ℱ ℋ z =
      (ℱ z.1 z.2.2.1, literalSourceQoIDeriv ℱ ℋ z.1 z.2.2.2, 0, 0) :=
  rfl

/-- Repaired quantity-of-interest derivative
$D_u \mathcal{H}(u; \beta) \cdot \mathcal{F}(u; \alpha)$ obtained from
$v(t) = \mathcal{H}(u(t); \beta)$ and $u_t = \mathcal{F}(u; \alpha)$. -/
@[expose] noncomputable def repairedQoIDeriv {U V P Q : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℱ : U → P → U) (ℋ : U → Q → V) (u : U) (α : P) (β : Q) : V :=
  fderiv ℝ (fun x ↦ ℋ x β) u (ℱ u α)

/-- Definitional unfolding of `repairedQoIDeriv`. -/
theorem repairedQoIDeriv_def {U V P Q : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℱ : U → P → U) (ℋ : U → Q → V) (u : U) (α : P) (β : Q) :
    repairedQoIDeriv ℱ ℋ u α β = fderiv ℝ (fun x ↦ ℋ x β) u (ℱ u α) :=
  rfl

@[simp, grind =]
theorem repairedQoIDeriv_apply {U V P Q : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℱ : U → P → U) (ℋ : U → Q → V) (u : U) (α : P) (β : Q) :
    repairedQoIDeriv ℱ ℋ u α β = fderiv ℝ (fun x ↦ ℋ x β) u (ℱ u α) :=
  rfl

/-- When $\mathcal{F}(u; \beta) = \mathcal{F}(u; \alpha)$ (in particular when $\alpha = \beta$),
the literal expression in Eqs. (9)–(10) coincides with `repairedQoIDeriv`. -/
theorem literalSourceQoIDeriv_eq_repairedQoIDeriv_of_rhs_eq {U V P : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℱ : U → P → U) (ℋ : U → P → V) (u : U) (α β : P) (hF : ℱ u β = ℱ u α) :
    literalSourceQoIDeriv ℱ ℋ u β = repairedQoIDeriv ℱ ℋ u α β := by
  simp only [literalSourceQoIDeriv_apply, repairedQoIDeriv_apply, hF]

/-- Repaired autonomous augmented vector field
$(\mathcal{F}(u; \alpha), D_u \mathcal{H}(u; \beta) \cdot \mathcal{F}(u; \alpha), 0, 0)$
on $z = (u, v, \alpha, \beta)$. -/
@[expose] noncomputable def repairedAugmentedRHS {U V P Q : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Zero P] [Zero Q] (ℱ : U → P → U) (ℋ : U → Q → V) (z : U × V × P × Q) : U × V × P × Q :=
  (ℱ z.1 z.2.2.1, repairedQoIDeriv ℱ ℋ z.1 z.2.2.1 z.2.2.2, 0, 0)

/-- Definitional unfolding of `repairedAugmentedRHS`. -/
theorem repairedAugmentedRHS_def {U V P Q : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Zero P] [Zero Q] (ℱ : U → P → U) (ℋ : U → Q → V) (z : U × V × P × Q) :
    repairedAugmentedRHS ℱ ℋ z =
      (ℱ z.1 z.2.2.1, repairedQoIDeriv ℱ ℋ z.1 z.2.2.1 z.2.2.2, 0, 0) :=
  rfl

@[simp, grind =]
theorem repairedAugmentedRHS_apply {U V P Q : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Zero P] [Zero Q] (ℱ : U → P → U) (ℋ : U → Q → V) (z : U × V × P × Q) :
    repairedAugmentedRHS ℱ ℋ z =
      (ℱ z.1 z.2.2.1, repairedQoIDeriv ℱ ℋ z.1 z.2.2.1 z.2.2.2, 0, 0) :=
  rfl

/-- Explicit 1-dimensional counterexample to Eqs. (9)–(10) of `arXiv:2510.07549v1`
(`main.tex` lines 354–373): for $u_t = \alpha$, $v = u$, $\alpha = e_0$, and $\beta = 0$ on
$\mathbb{R}^1$, the trajectory satisfies $u_t = \mathcal{F}(u; \alpha)$ and
$v(t) = \mathcal{H}(u(t); \beta)$ everywhere with smooth $\mathcal{F}, \mathcal{H}$, yet
$v_t(t) = e_0 \neq 0 = D_u \mathcal{H}(u(t); \beta) \cdot \mathcal{F}(u(t); \beta)$. -/
theorem erratum_eq9_eq10_false_in_general :
    ∃ (ℱ ℋ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1))
      (u v : ℝ → EuclideanSpace ℝ (Fin 1))
      (α β : EuclideanSpace ℝ (Fin 1)),
      (∀ p, ContDiff ℝ 1 (fun x ↦ ℋ x p)) ∧
      (∀ t, HasDerivAt u (ℱ (u t) α) t) ∧
      (∀ t, v t = ℋ (u t) β) ∧
      (∀ t, deriv v t ≠ literalSourceQoIDeriv ℱ ℋ (u t) β) ∧
      (∀ t, deriv (fun s ↦ (u s, v s, α, β)) t ≠
        literalSourceAugmentedRHS ℱ ℋ (u t, v t, α, β)) := by
  let ℱ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ p ↦ p
  let ℋ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x _ ↦ x
  let α : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let β : EuclideanSpace ℝ (Fin 1) := 0
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • α
  let v : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ ℋ (u t) β
  have hα_ne : α ≠ 0 := by
    intro h
    have h0 : α 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun x ↦ x 0) h
    simp [α] at h0
  have hu_deriv : ∀ t, HasDerivAt u (ℱ (u t) α) t := by
    intro t
    have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    simpa [u, ℱ] using hid.smul_const α
  have hv_deriv : ∀ t, HasDerivAt v α t := by
    intro t
    simpa [v, ℋ, ℱ] using hu_deriv t
  have hlit : ∀ t, literalSourceQoIDeriv ℱ ℋ (u t) β = 0 := by
    intro t
    simp [literalSourceQoIDeriv, ℱ, ℋ, β]
  refine ⟨ℱ, ℋ, u, v, α, β, fun _ ↦ contDiff_id, hu_deriv, fun _ ↦ rfl, ?_, ?_⟩
  · intro t
    rw [(hv_deriv t).deriv, hlit t]
    exact hα_ne
  · intro t
    have hz : HasDerivAt (fun s ↦ (u s, v s, α, β)) (α, α, 0, 0) t :=
      (hu_deriv t).prodMk ((hv_deriv t).prodMk
        ((hasDerivAt_const t α).prodMk (hasDerivAt_const t β)))
    rw [hz.deriv]
    simp only [literalSourceAugmentedRHS_apply, hlit t, ℱ]
    intro h
    exact hα_ne (congrArg (fun p ↦ p.2.1) h)

/-- Chain-rule time derivative of $v(t) = \mathcal{H}(u(t); \beta)$ along
$u_t = \mathcal{F}(u; \alpha)$ for time-independent parameters $\alpha, \beta$ on general normed
state/QoI spaces `U, V`. -/
theorem repaired_qoi_deriv {U V P Q : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℱ : U → P → U) (ℋ : U → Q → V) (u : ℝ → U) (α : P) (β : Q) (t : ℝ)
    (hu : HasDerivAt u (ℱ (u t) α) t)
    (hℋ : DifferentiableAt ℝ (fun x ↦ ℋ x β) (u t)) :
    HasDerivAt (fun s ↦ ℋ (u s) β)
      (fderiv ℝ (fun x ↦ ℋ x β) (u t) (ℱ (u t) α)) t :=
  hℋ.hasFDerivAt.comp_hasDerivAt t hu

/-- Specialization of `repaired_qoi_deriv` to `ContinuousFullTwin` and `ContinuousQoIMap`: along
any classical trajectory `u` of `twin` at parameter `α`, the QoI trajectory
`s ↦ qoi.eval (u s) β` has derivative `repairedQoIDeriv twin.rhs qoi.eval (u t) α β` at `t`. -/
theorem repaired_continuousTwin_qoi_deriv {U V P Q : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (twin : ContinuousFullTwin U P) (qoi : ContinuousQoIMap U V Q)
    (α : P) (β : Q) (u : ℝ → U) (t : ℝ)
    (hu : IsContinuousTrajectory twin α u)
    (hℋ : DifferentiableAt ℝ (fun x ↦ qoi.eval x β) (u t)) :
    HasDerivAt (fun s ↦ qoi.eval (u s) β) (repairedQoIDeriv twin.rhs qoi.eval (u t) α β) t :=
  repaired_qoi_deriv twin.rhs qoi.eval u α β t (hu t) hℋ

/-- Autonomous first-order ODE satisfied by the augmented state trajectory
$z(t) = (u(t), v(t), \alpha, \beta)$ when $u_t = \mathcal{F}(u; \alpha)$,
$v(t) = \mathcal{H}(u(t); \beta)$, and $\alpha, \beta$ are time independent on general normed
spaces `U, V, P, Q`. -/
theorem repaired_augmented_ode {U V P Q : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (ℱ : U → P → U) (ℋ : U → Q → V) (u : ℝ → U) (v : ℝ → V) (α : P) (β : Q) (t : ℝ)
    (hu : HasDerivAt u (ℱ (u t) α) t)
    (hv : ∀ s, v s = ℋ (u s) β)
    (hℋ : DifferentiableAt ℝ (fun x ↦ ℋ x β) (u t)) :
    HasDerivAt (fun s ↦ (u s, v s, α, β))
      (repairedAugmentedRHS ℱ ℋ (u t, v t, α, β)) t := by
  have hv_eq : v = fun s ↦ ℋ (u s) β := funext hv
  have hv_deriv : HasDerivAt v (repairedQoIDeriv ℱ ℋ (u t) α β) t := by
    rw [hv_eq]
    exact repaired_qoi_deriv ℱ ℋ u α β t hu hℋ
  have hα : HasDerivAt (fun _ ↦ α) 0 t := hasDerivAt_const t α
  have hβ : HasDerivAt (fun _ ↦ β) 0 t := hasDerivAt_const t β
  simpa [repairedAugmentedRHS_apply] using hu.prodMk (hv_deriv.prodMk (hα.prodMk hβ))

/-! ### Intrinsic Time-Dependent Parameter Augmentation (Section 3.1, `main.tex:374`) -/

/-- Autonomous vector field on $(u, \theta) \in U \times \Theta$
obtained by absorbing an intrinsic time-dependent parameter $\theta(t)$ obeying
$\theta_t = g(u, \theta)$ into the state vector. -/
@[expose] def intrinsicAugmentedRHS {U Θ P : Type*}
    (ℱ : U → Θ → P → U) (g : U → Θ → Θ) (w : U × Θ) (α : P) : U × Θ :=
  (ℱ w.1 w.2 α, g w.1 w.2)

/-- Definitional unfolding of `intrinsicAugmentedRHS`. -/
theorem intrinsicAugmentedRHS_def {U Θ P : Type*}
    (ℱ : U → Θ → P → U) (g : U → Θ → Θ) (w : U × Θ) (α : P) :
    intrinsicAugmentedRHS ℱ g w α = (ℱ w.1 w.2 α, g w.1 w.2) :=
  rfl

@[simp, grind =]
theorem intrinsicAugmentedRHS_apply {U Θ P : Type*}
    (ℱ : U → Θ → P → U) (g : U → Θ → Θ) (w : U × Θ) (α : P) :
    intrinsicAugmentedRHS ℱ g w α = (ℱ w.1 w.2 α, g w.1 w.2) :=
  rfl

/-- When a time-dependent parameter $\theta(t)$ obeys an intrinsic physical law
$\theta_t = g(u, \theta)$ coupled with $u_t = \mathcal{F}(u, \theta; \alpha)$, the combined
state $t \mapsto (u(t), \theta(t))$ solves an autonomous ODE parameterized solely by the
time-independent parameter $\alpha$. -/
theorem intrinsic_param_autonomous_embedding {U Θ P : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ℱ : U → Θ → P → U) (g : U → Θ → Θ) (u : ℝ → U) (θ : ℝ → Θ) (α : P) (t : ℝ)
    (hu : HasDerivAt u (ℱ (u t) (θ t) α) t)
    (hθ : HasDerivAt θ (g (u t) (θ t)) t) :
    HasDerivAt (fun s ↦ (u s, θ s)) (intrinsicAugmentedRHS ℱ g (u t, θ t) α) t := by
  simpa [intrinsicAugmentedRHS_apply] using hu.prodMk hθ

/-- Euclidean space $\mathbb{R}^{N_U + N_\theta}$ realization of intrinsic parameter
augmentation via `EuclideanSpace.finAddEquivProd`, yielding a single trajectory- and
parameter-independent autonomous vector field `ℱaug`. -/
theorem intrinsic_param_euclidean_embedding {N_U N_θ N_α : ℕ}
    (ℱ : EuclideanSpace ℝ (Fin N_U) → EuclideanSpace ℝ (Fin N_θ) →
      EuclideanSpace ℝ (Fin N_α) → EuclideanSpace ℝ (Fin N_U))
    (g : EuclideanSpace ℝ (Fin N_U) → EuclideanSpace ℝ (Fin N_θ) →
      EuclideanSpace ℝ (Fin N_θ)) :
    ∃ ℱaug : EuclideanSpace ℝ (Fin (N_U + N_θ)) → EuclideanSpace ℝ (Fin N_α) →
        EuclideanSpace ℝ (Fin (N_U + N_θ)),
      ∀ (u : ℝ → EuclideanSpace ℝ (Fin N_U))
        (θ : ℝ → EuclideanSpace ℝ (Fin N_θ))
        (α : EuclideanSpace ℝ (Fin N_α)) (t : ℝ),
        HasDerivAt u (ℱ (u t) (θ t) α) t →
        HasDerivAt θ (g (u t) (θ t)) t →
        HasDerivAt
          (fun s ↦ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N_U) (m := N_θ)).symm
            (u s, θ s))
          (ℱaug
            ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N_U) (m := N_θ)).symm (u t, θ t))
            α)
          t := by
  refine ⟨fun w a ↦ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N_U) (m := N_θ)).symm
      (intrinsicAugmentedRHS ℱ g (EuclideanSpace.finAddEquivProd w) a), ?_⟩
  intro u θ α t hu hθ
  have hprod : HasDerivAt (fun s ↦ (u s, θ s))
      (intrinsicAugmentedRHS ℱ g (u t, θ t) α) t :=
    intrinsic_param_autonomous_embedding ℱ g u θ α t hu hθ
  have he := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N_U)
    (m := N_θ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hprod
  simpa [Function.comp_def] using he

/-! ### Delay-Coordinate Observability and Cayley–Hamilton Closure (Section 2.4 & 3.1) -/

/-- Discrete $(n_M + 1)$-lag delay-coordinate embedding mapping $(U_0, p, q)$ to the
observable history $(H(F^{[n_M]}(U_0; p); q), \dots, H(U_0; q))$ paired with explicit
parameters $\gamma(p, q)$. -/
@[expose] def delayEmbedding {N_U N_v N_p N_q N_γ : ℕ}
    (F : EuclideanSpace ℝ (Fin N_U) → EuclideanSpace ℝ (Fin N_p) →
      EuclideanSpace ℝ (Fin N_U))
    (H : EuclideanSpace ℝ (Fin N_U) → EuclideanSpace ℝ (Fin N_q) →
      EuclideanSpace ℝ (Fin N_v))
    (γ : EuclideanSpace ℝ (Fin N_p) → EuclideanSpace ℝ (Fin N_q) →
      EuclideanSpace ℝ (Fin N_γ))
    (n_M : ℕ)
    (state : EuclideanSpace ℝ (Fin N_U) × EuclideanSpace ℝ (Fin N_p) ×
      EuclideanSpace ℝ (Fin N_q)) :
    (Fin (n_M + 1) → EuclideanSpace ℝ (Fin N_v)) × EuclideanSpace ℝ (Fin N_γ) :=
  (fun k ↦ H ((fun x ↦ F x state.2.1)^[n_M - k.1] state.1) state.2.2,
    γ state.2.1 state.2.2)

/-- Definitional unfolding of `delayEmbedding`. -/
theorem delayEmbedding_def {N_U N_v N_p N_q N_γ : ℕ}
    (F : EuclideanSpace ℝ (Fin N_U) → EuclideanSpace ℝ (Fin N_p) →
      EuclideanSpace ℝ (Fin N_U))
    (H : EuclideanSpace ℝ (Fin N_U) → EuclideanSpace ℝ (Fin N_q) →
      EuclideanSpace ℝ (Fin N_v))
    (γ : EuclideanSpace ℝ (Fin N_p) → EuclideanSpace ℝ (Fin N_q) →
      EuclideanSpace ℝ (Fin N_γ))
    (n_M : ℕ)
    (state : EuclideanSpace ℝ (Fin N_U) × EuclideanSpace ℝ (Fin N_p) ×
      EuclideanSpace ℝ (Fin N_q)) :
    delayEmbedding F H γ n_M state =
      (fun k ↦ H ((fun x ↦ F x state.2.1)^[n_M - k.1] state.1) state.2.2,
        γ state.2.1 state.2.2) :=
  rfl

@[simp, grind =]
theorem delayEmbedding_apply {N_U N_v N_p N_q N_γ : ℕ}
    (F : EuclideanSpace ℝ (Fin N_U) → EuclideanSpace ℝ (Fin N_p) →
      EuclideanSpace ℝ (Fin N_U))
    (H : EuclideanSpace ℝ (Fin N_U) → EuclideanSpace ℝ (Fin N_q) →
      EuclideanSpace ℝ (Fin N_v))
    (γ : EuclideanSpace ℝ (Fin N_p) → EuclideanSpace ℝ (Fin N_q) →
      EuclideanSpace ℝ (Fin N_γ))
    (n_M : ℕ)
    (state : EuclideanSpace ℝ (Fin N_U) × EuclideanSpace ℝ (Fin N_p) ×
      EuclideanSpace ℝ (Fin N_q)) :
    delayEmbedding F H γ n_M state =
      (fun k ↦ H ((fun x ↦ F x state.2.1)^[n_M - k.1] state.1) state.2.2,
        γ state.2.1 state.2.2) :=
  rfl

private lemma trajectory_iterate_eq {N_U N_p : ℕ}
    (F : EuclideanSpace ℝ (Fin N_U) → EuclideanSpace ℝ (Fin N_p) →
      EuclideanSpace ℝ (Fin N_U))
    (U : ℕ → EuclideanSpace ℝ (Fin N_U))
    (p : EuclideanSpace ℝ (Fin N_p))
    (hU : ∀ m, U (m + 1) = F (U m) p) (m : ℕ) :
    ∀ d, U (m + d) = (fun x ↦ F x p)^[d] (U m) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, hU (m + d), ih, Function.iterate_succ_apply']

/-- Exact delay-coordinate observability theorem (`Eq. (8)`, `main.tex:307`,
`arXiv:2510.07549v1`): if the $(n_M + 1)$-lag delay-embedding
`(U_{n - n_M}, p, q) ↦ (V_n, ..., V_{n - n_M}; γ)` is injective on a forward-invariant domain `S`,
then there exists a single deterministic memory map `G` satisfying
`V_{n+1} = G(V_n, ..., V_{n - n_M}; γ)` for all `n ≥ n_M` across every trajectory starting in
`S`. -/
theorem exists_exact_memory_map_of_observable_injective {N_U N_v N_p N_q N_γ : ℕ}
    (F : EuclideanSpace ℝ (Fin N_U) → EuclideanSpace ℝ (Fin N_p) →
      EuclideanSpace ℝ (Fin N_U))
    (H : EuclideanSpace ℝ (Fin N_U) → EuclideanSpace ℝ (Fin N_q) →
      EuclideanSpace ℝ (Fin N_v))
    (γ : EuclideanSpace ℝ (Fin N_p) → EuclideanSpace ℝ (Fin N_q) →
      EuclideanSpace ℝ (Fin N_γ))
    (n_M : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin N_U) × EuclideanSpace ℝ (Fin N_p) ×
      EuclideanSpace ℝ (Fin N_q)))
    (hS_inv : ∀ x p q, (x, p, q) ∈ S → (F x p, p, q) ∈ S)
    (hS_inj : Set.InjOn (delayEmbedding F H γ n_M) S) :
    ∃ G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin N_v)) →
        EuclideanSpace ℝ (Fin N_γ) → EuclideanSpace ℝ (Fin N_v),
      ∀ (U : ℕ → EuclideanSpace ℝ (Fin N_U)) (V : ℕ → EuclideanSpace ℝ (Fin N_v))
        (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)),
        (U 0, p, q) ∈ S →
        (∀ m, U (m + 1) = F (U m) p) →
        (∀ m, V m = H (U m) q) →
        ∀ n, n_M ≤ n →
          V (n + 1) = G (fun k : Fin (n_M + 1) ↦ V (n - k.1)) (γ p q) := by
  classical
  let G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin N_v)) →
      EuclideanSpace ℝ (Fin N_γ) → EuclideanSpace ℝ (Fin N_v) :=
    fun w g_val ↦
      if h : ∃ state ∈ S, delayEmbedding F H γ n_M state = (w, g_val) then
        H ((fun x ↦ F x h.choose.2.1)^[n_M + 1] h.choose.1) h.choose.2.2
      else 0
  refine ⟨G, ?_⟩
  intro U V p q hU0 hU hV n hn
  have hmem : ∀ m, (U m, p, q) ∈ S := by
    intro m
    induction m with
    | zero => exact hU0
    | succ m ih =>
      rw [hU m]
      exact hS_inv (U m) p q ih
  let state₀ := (U (n - n_M), p, q)
  have hstate₀_mem : state₀ ∈ S := hmem (n - n_M)
  have hemb : delayEmbedding F H γ n_M state₀ =
      (fun k : Fin (n_M + 1) ↦ V (n - k.1), γ p q) := by
    ext k
    · simp only [delayEmbedding_apply, state₀]
      rw [hV (n - k.1)]
      have hidx : (n - n_M) + (n_M - k.1) = n - k.1 := by omega
      rw [← hidx, trajectory_iterate_eq F U p hU (n - n_M) (n_M - k.1)]
    · simp [delayEmbedding_apply, state₀]
  have hex : ∃ state ∈ S, delayEmbedding F H γ n_M state =
      (fun k : Fin (n_M + 1) ↦ V (n - k.1), γ p q) :=
    ⟨state₀, hstate₀_mem, hemb⟩
  have hchoose_mem : hex.choose ∈ S := hex.choose_spec.1
  have hchoose_emb : delayEmbedding F H γ n_M hex.choose = delayEmbedding F H γ n_M state₀ :=
    hex.choose_spec.2.trans hemb.symm
  have hchoose_eq : hex.choose = state₀ := hS_inj hchoose_mem hstate₀_mem hchoose_emb
  simp only [G, hex, ↓reduceDIte]
  rw [hchoose_eq]
  have hidx_next : (n - n_M) + (n_M + 1) = n + 1 := by omega
  rw [hV (n + 1), ← hidx_next, trajectory_iterate_eq F U p hU (n - n_M) (n_M + 1)]

/-- Specialization of `exists_exact_memory_map_of_observable_injective` to `DiscreteFullTwin`,
`DiscreteQoIMap`, and `MemoryForecaster`: if `delayEmbedding twin.step qoi.eval γ n_M` is
injective on a forward-invariant set `S`, then there exists an exact `MemoryForecaster`
reproducing `inducedQoISequence twin qoi u₀ p q (n + 1)` for all `(u₀, p, q) ∈ S` and
`n ≥ n_M`. -/
theorem exists_exact_memoryForecaster_of_observable_injective {N_U N_v N_p N_q N_γ : ℕ}
    (n_M : ℕ)
    (twin : DiscreteFullTwin N_U N_p)
    (qoi : DiscreteQoIMap N_U N_v N_q)
    (γ : EuclideanSpace ℝ (Fin N_p) → EuclideanSpace ℝ (Fin N_q) →
      EuclideanSpace ℝ (Fin N_γ))
    (S : Set (EuclideanSpace ℝ (Fin N_U) × EuclideanSpace ℝ (Fin N_p) ×
      EuclideanSpace ℝ (Fin N_q)))
    (hS_inv : ∀ x p q, (x, p, q) ∈ S → (twin.step x p, p, q) ∈ S)
    (hS_inj : Set.InjOn (delayEmbedding twin.step qoi.eval γ n_M) S) :
    ∃ fc : MemoryForecaster N_v n_M N_γ,
      ∀ u₀ p q, (u₀, p, q) ∈ S → ∀ n, n_M ≤ n →
        inducedQoISequence twin qoi u₀ p q (n + 1) =
          fc.step (fun k : Fin (n_M + 1) ↦ inducedQoISequence twin qoi u₀ p q (n - k.val))
            (γ p q) := by
  obtain ⟨G, hG⟩ := exists_exact_memory_map_of_observable_injective
    twin.step qoi.eval γ n_M S hS_inv hS_inj
  refine ⟨⟨G⟩, ?_⟩
  intro u₀ p q hu₀ n hn
  exact hG (twin.orbit u₀ p) (inducedQoISequence twin qoi u₀ p q) p q
    hu₀ (fun _ ↦ rfl) (fun _ ↦ rfl) n hn

private lemma matrix_iterate_mulVec_eq {N_U : ℕ} (A : Matrix (Fin N_U) (Fin N_U) ℝ)
    (U₀ : Fin N_U → ℝ) (U : ℕ → Fin N_U → ℝ)
    (hU0 : U 0 = U₀) (hU : ∀ m, U (m + 1) = A *ᵥ U m) :
    ∀ m, U m = (A ^ m) *ᵥ U₀ := by
  intro m
  induction m with
  | zero => simp [hU0]
  | succ m ih =>
    rw [hU m, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Exact Cayley–Hamilton linear recurrence for scalar observables $V_n = c \cdot U_n$ of a
linear discrete full digital twin $U_{n+1} = A U_n$: for every $n \in \mathbb{N}$,
$V_{n + N_U} = -\sum_{k=0}^{N_U - 1} \mathrm{coeff}_k(\chi_A) V_{n + k}$, independent of $U_0$
and $n$. -/
theorem cayley_hamilton_scalar_qoi_recurrence {N_U : ℕ}
    (A : Matrix (Fin N_U) (Fin N_U) ℝ)
    (U₀ : Fin N_U → ℝ)
    (U : ℕ → Fin N_U → ℝ)
    (c : Fin N_U → ℝ)
    (V : ℕ → ℝ)
    (hU0 : U 0 = U₀)
    (hU : ∀ m, U (m + 1) = A *ᵥ U m)
    (hV : ∀ m, V m = c ⬝ᵥ U m)
    (n : ℕ) :
    V (n + N_U) = - ∑ k : Fin N_U, (A.charpoly.coeff k.1) * V (n + k.1) := by
  have hdeg : A.charpoly.natDegree = N_U := by
    simp [Matrix.charpoly_natDegree_eq_dim]
  have hmonic : A.charpoly.coeff N_U = 1 :=
    (congrArg A.charpoly.coeff hdeg.symm).trans (Matrix.charpoly_monic A).leadingCoeff
  have haeval : (∑ i ∈ Finset.range N_U, A.charpoly.coeff i • A ^ i) + A ^ N_U = 0 := by
    have hch := Matrix.aeval_self_charpoly A
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hmonic, one_smul] at hch
    exact hch
  have hpowN : A ^ N_U = - ∑ i ∈ Finset.range N_U, A.charpoly.coeff i • A ^ i :=
    eq_neg_of_add_eq_zero_right haeval
  have hpow_shift : A ^ (n + N_U) =
      - ∑ i ∈ Finset.range N_U, A.charpoly.coeff i • A ^ (n + i) := by
    rw [pow_add, hpowN, Matrix.mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, pow_add]
  have hU_shift : U (n + N_U) =
      - ∑ i ∈ Finset.range N_U, A.charpoly.coeff i • U (n + i) := by
    rw [matrix_iterate_mulVec_eq A U₀ U hU0 hU (n + N_U), hpow_shift, Matrix.neg_mulVec,
      Matrix.sum_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, matrix_iterate_mulVec_eq A U₀ U hU0 hU (n + i)]
  have hsum : ∑ i ∈ Finset.range N_U, c ⬝ᵥ A.charpoly.coeff i • U (n + i) =
      ∑ i ∈ Finset.range N_U, A.charpoly.coeff i * V (n + i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, hV (n + i)]
  rw [hV (n + N_U), hU_shift, dotProduct_neg, dotProduct_sum, hsum,
    ← Fin.sum_univ_eq_sum_range]

/-- Exact memory-$(N_U - 1)$ functional closure for any $N_U \ge 1$ linear discrete system
$(A, c)$: there exists a fixed linear functional $G : \mathbb{R}^{N_U} \to \mathbb{R}$
(depending only on the characteristic polynomial of $A$) such that
$V_{m+1} = G(V_m, V_{m-1}, \dots, V_{m - (N_U - 1)})$ for all $m \ge N_U - 1$ and every
initial state $U_0$. -/
theorem cayley_hamilton_memory_closure {N_U : ℕ} (hN : 1 ≤ N_U)
    (A : Matrix (Fin N_U) (Fin N_U) ℝ) (c : Fin N_U → ℝ) :
    ∃ G : (Fin ((N_U - 1) + 1) → ℝ) → ℝ,
      ∀ (U₀ : Fin N_U → ℝ) (U : ℕ → Fin N_U → ℝ) (V : ℕ → ℝ),
        U 0 = U₀ →
        (∀ m, U (m + 1) = A *ᵥ U m) →
        (∀ m, V m = c ⬝ᵥ U m) →
        ∀ m, N_U - 1 ≤ m →
          V (m + 1) = G (fun k : Fin ((N_U - 1) + 1) ↦ V (m - k.1)) := by
  let G : (Fin ((N_U - 1) + 1) → ℝ) → ℝ := fun w ↦
    - ∑ k : Fin N_U, (A.charpoly.coeff k.1) *
      w ⟨(N_U - 1) - k.1, by omega⟩
  refine ⟨G, ?_⟩
  intro U₀ U V hU0 hU hV m hm
  have hN1 : (N_U - 1) + 1 = N_U := Nat.sub_add_cancel hN
  have hshift : (m - (N_U - 1)) + N_U = m + 1 := by
    rw [← hN1]
    omega
  have hrec := cayley_hamilton_scalar_qoi_recurrence A U₀ U c V hU0 hU hV (m - (N_U - 1))
  rw [hshift] at hrec
  rw [hrec]
  simp only [G]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_idx : (m - (N_U - 1)) + k.1 = m - ((N_U - 1) - k.1) := by omega
  rw [hk_idx]

/-- Concrete 2-dimensional rotation witness ($N_U = 2$): for $A = \begin{pmatrix} 0 & -1 \\
1 & 0 \end{pmatrix}$, $U_0 = (1, 0)$, and $V_n = (U_n)_0$, the observable trajectory
$1, 0, -1, 0, 1, \dots$ admits no memoryless ($n_M = 0$) map $G(V_n) = V_{n+1}$, whereas the
explicit $n_M = 1$ memory rule $G(V_n, V_{n-1}) = -V_{n-1}$ is exact for all $n \ge 1$. -/
theorem exists_no_memoryless_exact_map_of_oscillator :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (U₀ c : Fin 2 → ℝ)
      (U : ℕ → Fin 2 → ℝ) (V : ℕ → ℝ),
      U 0 = U₀ ∧
      (∀ n, U (n + 1) = A *ᵥ U n) ∧
      (∀ n, V n = c ⬝ᵥ U n) ∧
      (¬ ∃ G : ℝ → ℝ, ∀ n, V (n + 1) = G (V n)) ∧
      (¬ ∃ G : (Fin 1 → ℝ) → ℝ, ∀ n, V (n + 1) = G (fun k : Fin 1 ↦ V (n - k.1))) ∧
      (∃ G : (Fin 2 → ℝ) → ℝ, ∀ n, 1 ≤ n →
        V (n + 1) = G (fun k : Fin 2 ↦ V (n - k.1))) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  let U₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let U : ℕ → Fin 2 → ℝ := fun n ↦ (A ^ n) *ᵥ U₀
  let V : ℕ → ℝ := fun n ↦ c ⬝ᵥ U n
  have hU0 : U 0 = U₀ := by simp [U]
  have hU : ∀ n, U (n + 1) = A *ᵥ U n := by
    intro n
    simp [U, pow_succ', Matrix.mulVec_mulVec]
  have hV : ∀ n, V n = c ⬝ᵥ U n := fun _ ↦ rfl
  have hA2 : A * A = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply]
  have hU_step2 : ∀ m, U (m + 2) = - U m := by
    intro m
    have h1 := hU m
    have h2 := hU (m + 1)
    rw [h2, h1, Matrix.mulVec_mulVec (U m) A A, hA2, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hV_step2 : ∀ m, V (m + 2) = - V m := by
    intro m
    rw [hV (m + 2), hU_step2 m, dotProduct_neg, hV m]
  have hV0 : V 0 = 1 := by
    simp [V, U, c, U₀, dotProduct]
  have hV1 : V 1 = 0 := by
    simp [V, U, c, A, U₀, dotProduct, Matrix.mulVec]
  have hV2 : V 2 = -1 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, hV_step2 0, hV0]
  have hV3 : V 3 = 0 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, hV_step2 1, hV1, neg_zero]
  have hV4 : V 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, hV_step2 2, hV2, neg_neg]
  have hno_lag0 : ¬ ∃ G : (Fin 1 → ℝ) → ℝ, ∀ n, V (n + 1) = G (fun k : Fin 1 ↦ V (n - k.1)) := by
    rintro ⟨G, hG⟩
    have h1 : V 2 = G (fun _ ↦ V 1) := by simpa using hG 1
    have h3 : V 4 = G (fun _ ↦ V 3) := by simpa using hG 3
    rw [hV1] at h1
    rw [hV3] at h3
    have hcontra : (-1 : ℝ) = 1 := by
      calc
        (-1 : ℝ) = V 2 := hV2.symm
        _ = G (fun _ ↦ 0) := h1
        _ = V 4 := h3.symm
        _ = 1 := hV4
    norm_num at hcontra
  refine ⟨A, U₀, c, U, V, hU0, hU, hV, ?_, hno_lag0, ?_⟩
  · rintro ⟨G, hG⟩
    exact hno_lag0 ⟨fun w ↦ G (w 0), fun n ↦ hG n⟩
  · refine ⟨fun w ↦ - w 1, ?_⟩
    intro n hn
    have hpred : (n - 1) + 2 = n + 1 := by omega
    rw [← hpred, hV_step2 (n - 1)]
    rfl

attribute [nolint defsWithUnderscore]
  literalSourceQoIDeriv literalSourceAugmentedRHS repairedQoIDeriv
  repairedAugmentedRHS intrinsicAugmentedRHS delayEmbedding

end Papers.arxiv_2510_07549

end
