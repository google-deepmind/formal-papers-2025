module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Haejoon Lee, Tamas G. Molnar,
   Dimitra Panagou, Aaron D. Ames, "Combinatorial Control Barrier Functions: Nested Boolean and
   p-choose-r Compositions of Safety Constraints", arXiv:2509.10716 (v2),
   https://arxiv.org/abs/2509.10716, DOI: https://doi.org/10.1109/LCSYS.2025.3640191. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.OptimalDecayBarrier
public import PaperLib.Analysis.ODE.ZeroingControlBarrier
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Section II: Control Barrier Functions and Matrix Control Barrier Functions

Formalizes Section II (Background) of Ong, Lee, Molnar, Panagou, and Ames (`arXiv:2509.10716v2`)
using canonical `PaperLib` carriers (`ODE.IsExtendedClassK`, `ODE.IsExtendedClassKOn`,
`ODE.superlevelSafeSet`, `ODE.lieDeriv`, `ODE.controlAffineField`):

1. **Extended class-$\mathcal{K}$ functions ($\mathcal{K}^{\rm e}$, Footnote 1)** and
   **control-affine systems (Eq. (1))**:
   - Bridge between global `ODE.IsExtendedClassK` and local `ODE.IsExtendedClassKOn α (Ioo (-b) a)`
     on $(-b, a)$ ($a, b > 0$).
   - Control-affine dynamics
     $\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}) + \mathbf{g}(\mathbf{x})\mathbf{u}$
     (`ctrlAffineSys`, defined via `ODE.controlAffineField`) and closed-loop field
     (`closedLoopField`).
   - Control-affine barrier derivative $\dot{h}(\mathbf{x}, \mathbf{u}) \triangleq
     L_{\mathbf{f}} h(\mathbf{x}) + \sum_{i=1}^m L_{\mathbf{g}_i} h(\mathbf{x}) u_i$
     (`barrierDeriv`, Eq. (3)), using canonical `ODE.lieDeriv`.
2. **Control Barrier Functions (Definition 1), CBF-QP (Eq. (4)), and AND/OR Sets (Eqs. (5)–(6))**:
   - Safe set $\mathcal{C} = \{\mathbf{x} \in \mathbb{R}^n \mid h(\mathbf{x}) \ge 0\}$
     (`ODE.superlevelSafeSet h`, Eq. (2)).
   - Definition 1 (`IsControlBarrierFunction`, Eq. (3)).
   - Multi-constraint conjunctive CBF-QP feasible set (`cbfQPFeasibleSet`) and quadratic objective
     $\|\mathbf{u} - \mathbf{k}_{\rm d}(\mathbf{x})\|^2$ (`cbfQPObj`, Eq. (4)).
   - Conjunctive (AND) safe-set intersection identity $\bigcap_{k=1}^p \mathcal{C}_k =
     \{\mathbf{x} \mid \min_k h_k(\mathbf{x}) \ge 0\}$ (Eq. (5)) and disjunctive (OR) safe-set
     union identity $\bigcup_{k=1}^p \mathcal{C}_k =
     \{\mathbf{x} \mid \max_k h_k(\mathbf{x}) \ge 0\}$ (Eq. (6)).
3. **Matrix Control Barrier Functions (Section II-B, Definitions 2 and 3, Eqs. (7)–(10))**:
   - Elementwise matrix Lie derivative $\mathbf{L}_{\mathbf{f}}\mathbf{H}(\mathbf{x})$
     (`matrixLieDeriv`, Footnote 1) and matrix barrier derivative
     $\dot{\mathbf{H}}(\mathbf{x}, \mathbf{u})$ (`matrixBarrierDeriv`, Eq. (8)).
   - Semidefinite safe set $\mathcal{C} = \{\mathbf{x} \mid \mathbf{H}(\mathbf{x}) \succeq 0\}$
     (`matrixSafeSetAnd`, Eq. (7)) and spectral functional calculus
     $\boldsymbol{\alpha}(\mathbf{H}) = \mathrm{cfc}\ \alpha\ \mathbf{H}$ (`cfc_diagonal`).
   - Definition 2 (`IsMatrixCBF`, Eq. (8)) and exact diagonal equivalence with conjunctive scalar
     CBF inequalities (`diagonal_matrixSafeSetAnd_eq_iInter`, `diagonal_mcbf_cond_iff`,
     `isMatrixCBF_diagonal_iff`).
   - Indefinite safe set $\mathcal{C} = \{\mathbf{x} \mid \mathbf{H}(\mathbf{x}) \not\prec 0\} =
     \{\mathbf{x} \mid \lambda_p(\mathbf{x}) \ge 0\}$ (`matrixSafeSetOr`,
     `mem_matrixSafeSetOr_iff_maxEigenvalue_nonneg`, Eq. (9)).
   - Definition 3 (`IsIndefiniteMatrixCBF`, Eq. (10)) and exact diagonal reduction to $p$ scalar
     QP inequalities (`diagonal_indefinite_mcbf_cond_iff`).
-/

public section

namespace Papers.arxiv_2509_10716

noncomputable section

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix

/-! ## 1. Extended Class-$\mathcal{K}$ Bridges ($\mathcal{K}^{\rm e}$, Footnote 1) -/

section ExtendedClassKBridges

/-- Characterization of `ODE.IsExtendedClassKOn α (Ioo (-b) a)` on an open interval $(-b, a)$
as stated in Footnote 1: $a, b > 0$, continuous on $(-b, a)$, strictly increasing on $(-b, a)$,
and $\alpha(0) = 0$. -/
theorem isExtendedClassKOn_Ioo_iff {b a : ℝ} {α : ℝ → ℝ} :
    ODE.IsExtendedClassKOn α (Ioo (-b) a) ↔
      0 < b ∧ 0 < a ∧ ContinuousOn α (Ioo (-b) a) ∧ StrictMonoOn α (Ioo (-b) a) ∧ α 0 = 0 := by
  rw [ODE.isExtendedClassKOn_def]
  simp only [mem_Ioo, neg_lt_zero]
  tauto

/-- Every global extended class-$\mathcal{K}$ function (`ODE.IsExtendedClassK`) restricts to a
local extended class-$\mathcal{K}$ function on $(-b, a)$ for any $a, b > 0$. -/
theorem isExtendedClassKOn_Ioo_of_isExtendedClassK {α : ℝ → ℝ} (h : ODE.IsExtendedClassK α)
    {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    ODE.IsExtendedClassKOn α (Ioo (-b) a) :=
  isExtendedClassKOn_Ioo_iff.mpr
    ⟨hb, ha, h.continuous.continuousOn, h.strictMono.strictMonoOn _, h.map_zero⟩

theorem extendedClassK_pos_iff {α : ℝ → ℝ} (h : ODE.IsExtendedClassK α) {s : ℝ} :
    0 < α s ↔ 0 < s := by
  conv_lhs => rw [← h.map_zero]
  exact h.strictMono.lt_iff_lt

theorem extendedClassK_nonneg_iff {α : ℝ → ℝ} (h : ODE.IsExtendedClassK α) {s : ℝ} :
    0 ≤ α s ↔ 0 ≤ s := by
  conv_lhs => rw [← h.map_zero]
  exact h.strictMono.le_iff_le

theorem extendedClassK_neg_iff {α : ℝ → ℝ} (h : ODE.IsExtendedClassK α) {s : ℝ} :
    α s < 0 ↔ s < 0 := by
  conv_lhs => rw [← h.map_zero]
  exact h.strictMono.lt_iff_lt

theorem extendedClassK_nonpos_iff {α : ℝ → ℝ} (h : ODE.IsExtendedClassK α) {s : ℝ} :
    α s ≤ 0 ↔ s ≤ 0 := by
  conv_lhs => rw [← h.map_zero]
  exact h.strictMono.le_iff_le

theorem extendedClassK_eq_zero_iff {α : ℝ → ℝ} (h : ODE.IsExtendedClassK α) {s : ℝ} :
    α s = 0 ↔ s = 0 := by
  conv_lhs => rw [← h.map_zero]
  exact h.strictMono.injective.eq_iff

end ExtendedClassKBridges

/-! ## 2. Control-Affine Systems, Lie Derivatives, and Control Barrier Functions (Section II-A) -/

section ControlAffineAndCBF

variable {n m p : ℕ}

/-- Control-affine system vector field (Eq. (1)):
$\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}) + \mathbf{g}(\mathbf{x})\mathbf{u} =
\mathbf{f}(\mathbf{x}) + \sum_{i=1}^m u_i \mathbf{g}_i(\mathbf{x})$, defined directly via the
canonical `ODE.controlAffineField`. -/
def ctrlAffineSys (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  ODE.controlAffineField f g u.ofLp x

theorem ctrlAffineSys_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ctrlAffineSys f g x u = f x + ∑ i : Fin m, u.ofLp i • g i x := by
  simp [ctrlAffineSys]

/-- Closed-loop autonomous vector field $\mathbf{x} \mapsto \mathbf{f}(\mathbf{x}) +
\mathbf{g}(\mathbf{x})\mathbf{k}(\mathbf{x})$ under a state-feedback controller
$\mathbf{k} : \mathbb{R}^n \to \mathbb{R}^m$. -/
def closedLoopField (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ctrlAffineSys f g x (k x)

theorem closedLoopField_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopField f g k x = f x + ∑ i : Fin m, (k x).ofLp i • g i x := by
  simp [closedLoopField, ctrlAffineSys_def]

/-- Control-affine barrier time derivative (Eq. (3)):
$\dot{h}(\mathbf{x}, \mathbf{u}) \triangleq L_{\mathbf{f}} h(\mathbf{x}) +
\sum_{i=1}^m L_{\mathbf{g}_i} h(\mathbf{x}) u_i$, using canonical `ODE.lieDeriv`. -/
def barrierDeriv (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ODE.lieDeriv f h x + ∑ i : Fin m, ODE.lieDeriv (g i) h x * u.ofLp i

theorem barrierDeriv_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    barrierDeriv f g h x u =
      ODE.lieDeriv f h x + ∑ i : Fin m, ODE.lieDeriv (g i) h x * u.ofLp i := by rfl

/-- Linearity of `fderiv` identifies $\dot{h}(\mathbf{x}, \mathbf{u})$ with the directional
derivative of $h$ along $\mathbf{f}(\mathbf{x}) + \mathbf{g}(\mathbf{x})\mathbf{u}$. -/
theorem barrierDeriv_eq_fderiv_ctrlAffineSys
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    barrierDeriv f g h x u = fderiv ℝ h x (ctrlAffineSys f g x u) := by
  simp only [barrierDeriv_def, ODE.lieDeriv_def, ctrlAffineSys_def, map_add, map_sum, map_smul,
    smul_eq_mul, mul_comm]

/-- Inner-product representation of $\dot{h}(\mathbf{x}, \mathbf{u})$ via the Riesz gradient
$\nabla h(\mathbf{x})$. -/
theorem barrierDeriv_eq_inner_gradient
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hh : DifferentiableAt ℝ h x) (u : EuclideanSpace ℝ (Fin m)) :
    barrierDeriv f g h x u = ⟪gradient h x, ctrlAffineSys f g x u⟫_ℝ := by
  have hfg := hh.hasGradientAt.hasFDerivAt.fderiv
  rw [barrierDeriv_eq_fderiv_ctrlAffineSys, hfg, InnerProductSpace.toDual_apply_apply]

/-- Along any curve $\mathbf{x} : \mathbb{R} \to \mathbb{R}^n$ with derivative
$\dot{\mathbf{x}}(t) = \mathbf{f}(\mathbf{x}(t)) + \mathbf{g}(\mathbf{x}(t))\mathbf{u}(t)$, the
composite $t \mapsto h(\mathbf{x}(t))$ has derivative $\dot{h}(\mathbf{x}(t), \mathbf{u}(t))$. -/
theorem hasDerivAt_comp_of_ctrlAffineSys
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hh : DifferentiableAt ℝ h (x t))
    (hx : HasDerivAt x (ctrlAffineSys f g (x t) u) t) :
    HasDerivAt (h ∘ x) (barrierDeriv f g h (x t) u) t := by
  rw [barrierDeriv_eq_fderiv_ctrlAffineSys]
  exact hh.hasFDerivAt.comp_hasDerivAt t hx

/-- Along any curve $\mathbf{x} : \mathbb{R} \to \mathbb{R}^n$ with derivative within
$s \subseteq \mathbb{R}$ equal to $\mathbf{f}(\mathbf{x}(t)) +
\mathbf{g}(\mathbf{x}(t))\mathbf{u}(t)$, $t \mapsto h(\mathbf{x}(t))$ has derivative within $s$
equal to $\dot{h}(\mathbf{x}(t), \mathbf{u}(t))$. -/
theorem hasDerivWithinAt_comp_of_ctrlAffineSys
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} {s : Set ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h (x t))
    (hx : HasDerivWithinAt x (ctrlAffineSys f g (x t) u) s t) :
    HasDerivWithinAt (h ∘ x) (barrierDeriv f g h (x t) u) s t := by
  rw [barrierDeriv_eq_fderiv_ctrlAffineSys]
  exact hh.hasFDerivAt.comp_hasDerivWithinAt t hx

/-- When $h$ is continuous, the safe set $\mathcal{C} = \{\mathbf{x} \mid h(\mathbf{x}) \ge 0\}$
(`ODE.superlevelSafeSet h`, Eq. (2)) is closed. -/
theorem isClosed_superlevelSafeSet {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Continuous h) :
    IsClosed (ODE.superlevelSafeSet h) :=
  isClosed_Ici.preimage hh

/-- **Definition 1 (Control Barrier Function, Eq. (3))**:
A continuously differentiable function $h : \mathbb{R}^n \to \mathbb{R}$ is a *control barrier
function* (CBF) for system (1) if there exists $\alpha \in \mathcal{K}^{\rm e}$ such that for every
$\mathbf{x} \in \mathcal{C}$, there exists $\mathbf{u} \in \mathbb{R}^m$ satisfying
$\dot{h}(\mathbf{x}, \mathbf{u}) > -\alpha(h(\mathbf{x}))$. -/
def IsControlBarrierFunction (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧
    ∀ x ∈ ODE.superlevelSafeSet h, ∃ u : EuclideanSpace ℝ (Fin m),
      -α (h x) < barrierDeriv f g h x u

theorem isControlBarrierFunction_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsControlBarrierFunction f g h =
      (ContDiff ℝ 1 h ∧ ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧
        ∀ x ∈ ODE.superlevelSafeSet h, ∃ u : EuclideanSpace ℝ (Fin m),
          -α (h x) < barrierDeriv f g h x u) := by
  rfl

/-- Conjunctive CBF-QP feasible input set at state $\mathbf{x}$ for $p$ primitive CBFs
$\{h_k\}_{k=1}^p$ (Eq. (4)):
$\{\mathbf{u} \in \mathbb{R}^m \mid \forall k \in [p], \dot{h}_k(\mathbf{x}, \mathbf{u}) \ge
-\alpha(h_k(\mathbf{x}))\}$. -/
def cbfQPFeasibleSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ k : Fin p, -α (h k x) ≤ barrierDeriv f g (h k) x u}

theorem cbfQPFeasibleSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    cbfQPFeasibleSet f g h α x =
      {u | ∀ k : Fin p, -α (h k x) ≤ barrierDeriv f g (h k) x u} := by rfl

@[simp, grind =]
theorem mem_cbfQPFeasibleSet_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ cbfQPFeasibleSet f g h α x ↔
      ∀ k : Fin p, -α (h k x) ≤ barrierDeriv f g (h k) x u := by rfl

/-- CBF-QP quadratic objective $\|\mathbf{u} - \mathbf{k}_{\rm d}(\mathbf{x})\|^2$ (Eqs. (4) and
(18)). -/
def cbfQPObj (k_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖u - k_des x‖ ^ 2

theorem cbfQPObj_def (k_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    cbfQPObj k_des x u = ‖u - k_des x‖ ^ 2 := by rfl

/-- **Conjunctive (AND) combination of safety constraints (Eq. (5))**:
For $p > 0$ constraints $\{h_k\}_{k=1}^p$ with safe sets $\mathcal{C}_k = \{h_k \ge 0\}$,
$\bigcap_{k=1}^p \mathcal{C}_k = \{\mathbf{x} \in \mathbb{R}^n \mid
\min_{k \in [p]} h_k(\mathbf{x}) \ge 0\}$. -/
theorem iInter_safeSet_eq_safeSet_inf' [NeZero p]
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) :
    (⋂ k : Fin p, ODE.superlevelSafeSet (h k)) =
      ODE.superlevelSafeSet
        (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x)) := by
  ext x
  simp only [mem_iInter, ODE.mem_superlevelSafeSet_iff, Finset.le_inf'_iff, Finset.mem_univ,
    forall_true_left]

/-- **Disjunctive (OR) combination of safety constraints (Eq. (6))**:
For $p > 0$ constraints $\{h_k\}_{k=1}^p$ with safe sets $\mathcal{C}_k = \{h_k \ge 0\}$,
$\bigcup_{k=1}^p \mathcal{C}_k = \{\mathbf{x} \in \mathbb{R}^n \mid
\max_{k \in [p]} h_k(\mathbf{x}) \ge 0\}$. -/
theorem iUnion_safeSet_eq_safeSet_sup' [NeZero p]
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) :
    (⋃ k : Fin p, ODE.superlevelSafeSet (h k)) =
      ODE.superlevelSafeSet
        (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ h k x)) := by
  ext x
  simp only [mem_iUnion, ODE.mem_superlevelSafeSet_iff, Finset.le_sup'_iff, Finset.mem_univ,
    true_and]

end ControlAffineAndCBF

/-! ## 3. Matrix Control Barrier Functions (Section II-B, Definitions 2 & 3, Eqs. (7)–(10)) -/

section MatrixControlBarrier

variable {n m p : ℕ}

/-- Elementwise matrix Lie derivative $\mathbf{L}_{\mathbf{v}}\mathbf{H}(\mathbf{x})$ (Footnote 1):
$(\mathbf{L}_{\mathbf{v}}\mathbf{H}(\mathbf{x}))_{jk} =
\frac{\partial H_{jk}}{\partial \mathbf{x}}(\mathbf{x}) \cdot \mathbf{v}(\mathbf{x})$. -/
def matrixLieDeriv (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ ODE.lieDeriv v (fun y ↦ H y j k) x

theorem matrixLieDeriv_apply (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j k : Fin p) :
    matrixLieDeriv v H x j k = ODE.lieDeriv v (fun y ↦ H y j k) x := by rfl

/-- Control-affine matrix barrier time derivative (Eq. (8)):
$\dot{\mathbf{H}}(\mathbf{x}, \mathbf{u}) \triangleq \mathbf{L}_{\mathbf{f}}\mathbf{H}(\mathbf{x})
+ \sum_{i=1}^m \mathbf{L}_{\mathbf{g}_i}\mathbf{H}(\mathbf{x}) u_i$. -/
def matrixBarrierDeriv
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin p) (Fin p) ℝ :=
  matrixLieDeriv f H x + ∑ i : Fin m, u.ofLp i • matrixLieDeriv (g i) H x

theorem matrixBarrierDeriv_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (j k : Fin p) :
    matrixBarrierDeriv f g H x u j k = barrierDeriv f g (fun y ↦ H y j k) x u := by
  simp only [matrixBarrierDeriv, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    matrixLieDeriv_apply, smul_eq_mul, mul_comm, barrierDeriv_def]

/-- For a diagonal matrix-valued function $\mathbf{H}(\mathbf{x}) = \mathrm{diag}(h_1(\mathbf{x}),
\dots, h_p(\mathbf{x}))$, the matrix barrier derivative is the diagonal matrix of scalar barrier
derivatives $\mathrm{diag}(\dot{h}_1(\mathbf{x}, \mathbf{u}), \dots,
\dot{h}_p(\mathbf{x}, \mathbf{u}))$. -/
theorem matrixBarrierDeriv_diagonal
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    matrixBarrierDeriv f g (fun y ↦ Matrix.diagonal (fun k ↦ h k y)) x u =
      Matrix.diagonal (fun k ↦ barrierDeriv f g (h k) x u) := by
  ext j k
  rw [matrixBarrierDeriv_apply]
  by_cases hjk : j = k
  · subst hjk; simp [Matrix.diagonal]
  · simp [Matrix.diagonal, hjk, barrierDeriv_def]

/-- Semidefinite safe set of a symmetric matrix-valued function
$\mathbf{H} : \mathbb{R}^n \to \mathbb{S}^p$ (Eq. (7)):
$\mathcal{C} = \{\mathbf{x} \in \mathbb{R}^n \mid \mathbf{H}(\mathbf{x}) \succeq 0\}$. -/
def matrixSafeSetAnd (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (H x).PosSemidef}

theorem matrixSafeSetAnd_def (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ) :
    matrixSafeSetAnd H = {x | (H x).PosSemidef} := by rfl

@[simp, grind =]
theorem mem_matrixSafeSetAnd_iff {H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ matrixSafeSetAnd H ↔ (H x).PosSemidef := by rfl

/-- By `Matrix.IsHermitian.posSemidef_iff_minEigenvalue_nonneg`, a symmetric matrix
$\mathbf{H}(\mathbf{x})$ lies in the semidefinite safe set (7) if and only if all of its ascending
eigenvalues $\lambda_1(\mathbf{x}) \le \dots \le \lambda_p(\mathbf{x})$ are nonnegative. -/
theorem mem_matrixSafeSetAnd_iff_eigenvaluesInc_nonneg [NeZero p]
    {H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hH : (H x).IsHermitian) :
    x ∈ matrixSafeSetAnd H ↔
      ∀ i : Fin (Fintype.card (Fin p)), 0 ≤ hH.eigenvaluesInc i := by
  rw [mem_matrixSafeSetAnd_iff, hH.posSemidef_iff_minEigenvalue_nonneg,
    IsHermitian.minEigenvalue_def]
  exact ⟨fun h i ↦ h.trans (hH.eigenvaluesInc_mono (Fin.zero_le i)), fun h ↦ h _⟩

/-- The continuous functional calculus
$\boldsymbol{\alpha}(\mathbf{H}) = \mathrm{cfc}\ \alpha\ \mathbf{H}$ of a diagonal matrix
$\mathrm{diag}(d_1, \dots, d_p)$ applies $\alpha$ entrywise to the diagonal:
$\boldsymbol{\alpha}(\mathrm{diag}(d)) = \mathrm{diag}(\alpha \circ d)$. -/
theorem cfc_diagonal (α : ℝ → ℝ) (d : Fin p → ℝ) :
    cfc α (Matrix.diagonal d) = Matrix.diagonal (fun k ↦ α (d k)) := by
  have hD : (Matrix.diagonal d).IsHermitian := by
    rw [isHermitian_iff_isSymm]; exact isSymm_diagonal d
  ext j i
  have heig : toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.single i (1 : ℝ)) =
      (d i : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp only [toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single, PiLp.toLp_apply,
      PiLp.smul_apply, smul_eq_mul, diagonal_mulVec_single, mul_one, Pi.single_apply]
    split_ifs with hki
    · subst hki; ring
    · simp
  have h1 := congrFun (congrArg WithLp.ofLp
    (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul α heig)) j
  simp only [toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.diagonal_apply] at h1 ⊢
  split_ifs at h1 ⊢ with hji
  · subst hji; simpa only [mul_one, RCLike.ofReal_real_eq_id, id_eq] using h1
  · simpa only [mul_zero] using h1

/-- **Definition 2 (Matrix Control Barrier Function, Eq. (8))**:
A continuously differentiable symmetric-matrix-valued function
$\mathbf{H} : \mathbb{R}^n \to \mathbb{S}^p$ is a *matrix control barrier function* (MCBF) for
system (1) if there exists $\alpha \in \mathcal{K}^{\rm e}$ such that for every
$\mathbf{x} \in \mathcal{C} = \{\mathbf{x} \mid \mathbf{H}(\mathbf{x}) \succeq 0\}$, there exists
$\mathbf{u} \in \mathbb{R}^m$ satisfying
$\dot{\mathbf{H}}(\mathbf{x}, \mathbf{u}) \succ -\boldsymbol{\alpha}(\mathbf{H}(\mathbf{x}))$. -/
def IsMatrixCBF (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  (∀ x, (H x).IsSymm) ∧ (∀ j k, ContDiff ℝ 1 (fun x ↦ H x j k)) ∧
    ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧
      ∀ x ∈ matrixSafeSetAnd H, ∃ u : EuclideanSpace ℝ (Fin m),
        (matrixBarrierDeriv f g H x u + cfc α (H x)).PosDef

theorem isMatrixCBF_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ) :
    IsMatrixCBF f g H =
      ((∀ x, (H x).IsSymm) ∧ (∀ j k, ContDiff ℝ 1 (fun x ↦ H x j k)) ∧
        ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧
          ∀ x ∈ matrixSafeSetAnd H, ∃ u : EuclideanSpace ℝ (Fin m),
            (matrixBarrierDeriv f g H x u + cfc α (H x)).PosDef) := by
  rfl

/-- A real diagonal matrix $\mathrm{diag}(d_1, \dots, d_p)$ is positive definite if and only if
every diagonal entry is strictly positive ($d_k > 0$ for all $k$). -/
theorem posDef_diagonal_iff {d : Fin p → ℝ} :
    (Matrix.diagonal d).PosDef ↔ ∀ k : Fin p, 0 < d k := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro h k
    have hq := h.2 (x := Pi.single k 1) (by
      intro h0
      have := congrFun h0 k
      simp at this)
    simpa [diagonal_mulVec_single, dotProduct_single] using hq
  · intro h
    exact Matrix.posDef_iff_dotProduct_mulVec.mp (Matrix.PosDef.diagonal h)

/-- For a diagonal matrix $\mathbf{H}(\mathbf{x}) = \mathrm{diag}(h_1(\mathbf{x}), \dots,
h_p(\mathbf{x}))$, the semidefinite safe set (7) equals the intersection of the $p$ scalar safe
sets $\bigcap_{k=1}^p \mathcal{C}_k$ (Section II-B, p. 2). -/
theorem diagonal_matrixSafeSetAnd_eq_iInter (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) :
    matrixSafeSetAnd (fun x ↦ Matrix.diagonal (fun k ↦ h k x)) =
      ⋂ k : Fin p, ODE.superlevelSafeSet (h k) := by
  ext x
  simp only [mem_matrixSafeSetAnd_iff, posSemidef_diagonal_iff, mem_iInter,
    ODE.mem_superlevelSafeSet_iff]

/-- For a diagonal matrix $\mathbf{H}(\mathbf{x}) = \mathrm{diag}(h_1(\mathbf{x}), \dots,
h_p(\mathbf{x}))$, the strict MCBF inequality (8) is equivalent to the conjunctive scalar CBF
inequalities $\dot{h}_k(\mathbf{x}, \mathbf{u}) > -\alpha(h_k(\mathbf{x}))$ for all $k \in [p]$,
and the nonstrict SDP inequality is equivalent to the CBF-QP inequalities in (4). -/
theorem diagonal_mcbf_cond_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ((matrixBarrierDeriv f g (fun y ↦ Matrix.diagonal (fun k ↦ h k y)) x u +
        cfc α (Matrix.diagonal (fun k ↦ h k x))).PosDef ↔
      ∀ k : Fin p, -α (h k x) < barrierDeriv f g (h k) x u) ∧
    ((matrixBarrierDeriv f g (fun y ↦ Matrix.diagonal (fun k ↦ h k y)) x u +
        cfc α (Matrix.diagonal (fun k ↦ h k x))).PosSemidef ↔
      u ∈ cbfQPFeasibleSet f g h α x) := by
  have hsum : Matrix.diagonal (fun k ↦ barrierDeriv f g (h k) x u) +
      Matrix.diagonal (fun k ↦ α (h k x)) =
      Matrix.diagonal (fun k ↦ barrierDeriv f g (h k) x u + α (h k x)) := by
    ext j k; by_cases hjk : j = k <;> simp [Matrix.diagonal, hjk]
  rw [matrixBarrierDeriv_diagonal, cfc_diagonal, hsum, posDef_diagonal_iff,
    posSemidef_diagonal_iff, mem_cbfQPFeasibleSet_iff]
  exact ⟨forall_congr' fun k ↦ by constructor <;> intro hk <;> linarith,
    forall_congr' fun k ↦ by constructor <;> intro hk <;> linarith⟩

/-- A diagonal matrix $\mathbf{H}(\mathbf{x}) = \mathrm{diag}(\{h_k(\mathbf{x})\}_{k=1}^p)$ is a
Matrix CBF (Definition 2) if and only if each $h_k$ is $C^1$ and there exists
$\alpha \in \mathcal{K}^{\rm e}$ such that the $p$ scalar CBF conditions hold simultaneously at
every $\mathbf{x} \in \bigcap_{k=1}^p \mathcal{C}_k$. -/
theorem isMatrixCBF_diagonal_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsMatrixCBF f g (fun x ↦ Matrix.diagonal (fun k ↦ h k x)) ↔
      (∀ k, ContDiff ℝ 1 (h k)) ∧ ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧
        ∀ x ∈ ⋂ k : Fin p, ODE.superlevelSafeSet (h k), ∃ u : EuclideanSpace ℝ (Fin m),
          ∀ k : Fin p, -α (h k x) < barrierDeriv f g (h k) x u := by
  simp only [isMatrixCBF_def, isSymm_diagonal, implies_true, true_and,
    diagonal_matrixSafeSetAnd_eq_iInter]
  refine and_congr ?_ (exists_congr fun α ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ exists_congr fun u ↦ (diagonal_mcbf_cond_iff f g h α x u).1)
  constructor
  · intro hcd k; simpa [Matrix.diagonal] using hcd k k
  · intro hcd j k
    by_cases hjk : j = k
    · subst hjk; simpa [Matrix.diagonal] using hcd j
    · have h0 : (fun x ↦ Matrix.diagonal (fun l ↦ h l x) j k) = fun _ ↦ 0 := by
        ext x; simp [Matrix.diagonal, hjk]
      rw [h0]; exact contDiff_const

/-- Indefinite matrix safe set (Eq. (9)):
$\mathcal{C} = \{\mathbf{x} \in \mathbb{R}^n \mid \mathbf{H}(\mathbf{x}) \not\prec 0\}$, where
$\mathbf{H}(\mathbf{x}) \prec 0$ means $(-\mathbf{H}(\mathbf{x})).\mathrm{PosDef}$. -/
def matrixSafeSetOr (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ¬ (-H x).PosDef}

theorem matrixSafeSetOr_def (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ) :
    matrixSafeSetOr H = {x | ¬ (-H x).PosDef} := by rfl

@[simp, grind =]
theorem mem_matrixSafeSetOr_iff {H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ matrixSafeSetOr H ↔ ¬ (-H x).PosDef := by rfl

/-- **Characterization of the indefinite safe set via the maximal eigenvalue (Eq. (9))**:
For any symmetric matrix $\mathbf{H}(\mathbf{x}) \in \mathbb{S}^p$ ($p > 0$),
$\mathbf{H}(\mathbf{x}) \not\prec 0 \iff \lambda_p(\mathbf{x}) \ge 0$, where
$\lambda_p(\mathbf{x}) = \mathrm{maxEigenvalue}(\mathbf{H}(\mathbf{x}))$ is the largest ascending
eigenvalue $\lambda_1(\mathbf{x}) \le \dots \le \lambda_p(\mathbf{x})$. -/
theorem mem_matrixSafeSetOr_iff_maxEigenvalue_nonneg [NeZero p]
    {H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hH : (H x).IsHermitian) :
    x ∈ matrixSafeSetOr H ↔ 0 ≤ hH.maxEigenvalue := by
  rw [mem_matrixSafeSetOr_iff, hH.neg.posDef_iff_minEigenvalue_pos, hH.minEigenvalue_neg,
    not_lt, neg_nonpos]

/-- **Definition 3 (Indefinite-MCBF, Eq. (10))**:
A continuously differentiable function $\mathbf{H} : \mathbb{R}^n \to \mathbb{S}^p$ ($p > 0$) is an
*indefinite matrix control barrier function* (Indefinite-MCBF) for system (1) if there exist
$\alpha \in \mathcal{K}^{\rm e}$ and $c_\perp \ge 0$ such that for each $\mathbf{x}$ in the set
$\mathcal{C}$ in (9), there exists $\mathbf{u} \in \mathbb{R}^m$ satisfying
$\dot{\mathbf{H}}(\mathbf{x}, \mathbf{u}) \succ -\alpha(\lambda_p(\mathbf{x}))\mathbf{I}_p -
c_\perp(\lambda_p(\mathbf{x})\mathbf{I}_p - \mathbf{H}(\mathbf{x}))$. -/
def IsIndefiniteMatrixCBF [NeZero p]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∃ hSymm : ∀ x, (H x).IsHermitian,
    (∀ j k, ContDiff ℝ 1 (fun x ↦ H x j k)) ∧
    ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧ ∃ c_perp : ℝ, 0 ≤ c_perp ∧
      ∀ x ∈ matrixSafeSetOr H, ∃ u : EuclideanSpace ℝ (Fin m),
        (matrixBarrierDeriv f g H x u +
          ((α (hSymm x).maxEigenvalue) • (1 : Matrix (Fin p) (Fin p) ℝ) +
            c_perp • ((hSymm x).maxEigenvalue • (1 : Matrix (Fin p) (Fin p) ℝ) - H x))).PosDef

theorem isIndefiniteMatrixCBF_def [NeZero p]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ) :
    IsIndefiniteMatrixCBF f g H =
      (∃ hSymm : ∀ x, (H x).IsHermitian,
        (∀ j k, ContDiff ℝ 1 (fun x ↦ H x j k)) ∧
        ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧ ∃ c_perp : ℝ, 0 ≤ c_perp ∧
          ∀ x ∈ matrixSafeSetOr H, ∃ u : EuclideanSpace ℝ (Fin m),
            (matrixBarrierDeriv f g H x u +
              ((α (hSymm x).maxEigenvalue) • (1 : Matrix (Fin p) (Fin p) ℝ) +
                c_perp • ((hSymm x).maxEigenvalue • (1 : Matrix (Fin p) (Fin p) ℝ) -
                  H x))).PosDef) := by
  rfl

/-- For a diagonal matrix $\mathrm{diag}(d_1, \dots, d_p)$ ($p > 0$), its maximal eigenvalue
$\lambda_p$ equals $\max_{k \in [p]} d_k$. -/
theorem maxEigenvalue_diagonal_eq_sup' [NeZero p] (d : Fin p → ℝ) :
    (isHermitian_iff_isSymm.mpr (isSymm_diagonal d)).maxEigenvalue =
      Finset.univ.sup' Finset.univ_nonempty d := by
  set hD : (Matrix.diagonal d).IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_diagonal d)
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := hD.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hi]
    have hv := hD.mulVec_eigenvectorBasis i
    have hnorm := hD.eigenvectorBasis.norm_eq_one i
    obtain ⟨k, hk⟩ : ∃ k : Fin p, (hD.eigenvectorBasis i).ofLp k ≠ 0 := by
      by_contra hnot; push Not at hnot
      have h0 : hD.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 (funext hnot)
      rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
    have hk_eq := congrFun hv k
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk_eq
    have heig : hD.eigenvalues i = d k := mul_right_cancel₀ hk hk_eq.symm
    rw [heig]
    exact Finset.le_sup' d (Finset.mem_univ k)
  · refine Finset.sup'_le Finset.univ_nonempty d fun k _ ↦ ?_
    have hle := hD.re_inner_le_maxEigenvalue_mul_norm_sq (EuclideanSpace.single k (1 : ℝ))
    have hnorm1 : ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin p))‖ = 1 := by simp
    have hinner : ⟪(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin p)),
        (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.single k (1 : ℝ))⟫_ℝ = d k := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, EuclideanSpace.single,
        dotProduct_single]
    rw [hnorm1, RCLike.re_to_real, hinner] at hle
    linarith

/-- For a diagonal matrix $\mathbf{H}(\mathbf{x}) = \mathrm{diag}(\{h_k(\mathbf{x})\}_{k=1}^p)$,
the indefinite safe set (9) equals the union of the $p$ scalar safe sets
$\bigcup_{k=1}^p \mathcal{C}_k$, and the Indefinite-MCBF condition (10) is equivalent to the $p$
scalar QP inequalities $\dot{h}_k(\mathbf{x}, \mathbf{u}) > -\alpha(h_{\max}(\mathbf{x})) -
c_\perp(h_{\max}(\mathbf{x}) - h_k(\mathbf{x}))$ (Section II-B, p. 2). -/
theorem diagonal_indefinite_mcbf_cond_iff [NeZero p]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (c_perp : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    let hMax := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ h k x)
    let hSymm : (Matrix.diagonal (fun k ↦ h k x)).IsHermitian :=
      isHermitian_iff_isSymm.mpr (isSymm_diagonal _)
    (x ∈ matrixSafeSetOr (fun y ↦ Matrix.diagonal (fun k ↦ h k y)) ↔
      x ∈ ⋃ k : Fin p, ODE.superlevelSafeSet (h k)) ∧
    ((matrixBarrierDeriv f g (fun y ↦ Matrix.diagonal (fun k ↦ h k y)) x u +
        ((α hSymm.maxEigenvalue) • (1 : Matrix (Fin p) (Fin p) ℝ) +
          c_perp • (hSymm.maxEigenvalue • (1 : Matrix (Fin p) (Fin p) ℝ) -
            Matrix.diagonal (fun k ↦ h k x)))).PosDef ↔
      ∀ k : Fin p,
        -α hMax - c_perp * (hMax - h k x) < barrierDeriv f g (h k) x u) := by
  intro hMax hSymm
  have hmax_eq : hSymm.maxEigenvalue = hMax := maxEigenvalue_diagonal_eq_sup' (fun k ↦ h k x)
  constructor
  · rw [mem_matrixSafeSetOr_iff_maxEigenvalue_nonneg hSymm, hmax_eq,
      iUnion_safeSet_eq_safeSet_sup', ODE.mem_superlevelSafeSet_iff]
  · have hmat : matrixBarrierDeriv f g (fun y ↦ Matrix.diagonal (fun k ↦ h k y)) x u +
        ((α hSymm.maxEigenvalue) • (1 : Matrix (Fin p) (Fin p) ℝ) +
          c_perp • (hSymm.maxEigenvalue • (1 : Matrix (Fin p) (Fin p) ℝ) -
            Matrix.diagonal (fun k ↦ h k x))) =
        Matrix.diagonal (fun k ↦ barrierDeriv f g (h k) x u +
          (α hMax + c_perp * (hMax - h k x))) := by
      rw [matrixBarrierDeriv_diagonal, hmax_eq]
      ext j k
      by_cases hjk : j = k
      · subst hjk; simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hjk]
    rw [hmat, posDef_diagonal_iff]
    exact forall_congr' fun k ↦ by constructor <;> intro hk <;> linarith

end MatrixControlBarrier

end

end Papers.arxiv_2509_10716
