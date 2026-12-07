module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damola Ajeyemi, Saber Jafarpour, Emiliano
   Dall'Anese, "Neural Network-assisted Interval Reachability for Systems with Control Barrier
   Function-Based Safe Controllers", arXiv:2504.08249 (v1), https://arxiv.org/abs/2504.08249.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08249.Preliminaries
public import PaperLib.Analysis.ODE.Reachability
public import PaperLib.Analysis.ODE.CompactExit

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Optimization-Based Control Barrier Function Safety Filters

Formalization in Lean under standard Lean axioms of the control-affine dynamical system, nominal
stabilizing controllers, control barrier functions (Definition 1), composite safe sets, and the
optimization-based safety filter from Section 2.2 of Ajeyemi, Jafarpour, and Dall'Anese, *Neural
Network-assisted Interval Reachability for Systems with Control Barrier Function-Based Safe
Controllers* (`arXiv:2504.08249v1`).

## Main declarations

- **Control-affine system and nominal stabilizing controller**: `ControlAffineSystem`,
  `ControlAffineSystem.IsC1`, `ControlAffineSystem.field`,
  `ControlAffineSystem.field_eq_controlAffineField`, `ControlAffineSystem.nominalField`,
  `IsNominalStabilizing`, `isNominalStabilizing_of_quadratic_lyapunov`.
- **Control barrier functions and safe set**: `IsControlBarrierFunction`, `cbfSafeSet`,
  `mem_cbfSafeSet_iff`, `isClosed_cbfSafeSet`, `cbfSafeSet_eq_iInter`.
- **Optimization-based safety filter**: `cbfFeasibleSet`, `convex_cbfFeasibleSet`,
  `isClosed_cbfFeasibleSet`, `IsCbfFilterMinimizer`, `existsUnique_cbfFilter_minimizer`,
  `cbfFilter`, `cbfFilter_mem_feasibleSet`, `cbfFilter_half_norm_sq_le`,
  `eq_cbfFilter_of_min_half_norm_sq`, `cbfFilter_eq_of_min_half_norm_sq`, `filteredField`,
  `filteredField_eq_field`, `filteredField_cbf_ineq`, `cbfFilter_perf_ineq`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 2.2 (Main setup and
  problem statement, lines 137–173):
  - Control-affine system Eq. (1) and nominal controller
    $\kappa$: `ControlAffineSystem`, `ControlAffineSystem.IsC1`, `ControlAffineSystem.field`,
    `ControlAffineSystem.field_eq_controlAffineField`, `ControlAffineSystem.nominalField`,
    `IsNominalStabilizing`.
  - Control Barrier Function (Definition 1, lines 150–155) and composite safe set
    $\mathcal{S} = \bigcap_{i=1}^N \mathcal{S}_i$: `IsControlBarrierFunction`, `cbfSafeSet`,
    `isClosed_cbfSafeSet`.
  - Filtered dynamical system Eq. (2) and optimization-based
    safety filter Eq. (3): `cbfFeasibleSet`,
    `existsUnique_cbfFilter_minimizer`, `cbfFilter`, `filteredField`.
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Pointwise

namespace Papers.arxiv_2504_08249

/-! ### 1. Control-Affine Dynamical System and Nominal Stabilizing Controller -/

section ControlAffineSystem

/-- A control-affine dynamical system $\dot{x} = f(x) + g(x) u$ with state $x \in \mathbb{R}^n$
and control input $u \in \mathbb{R}^m$. -/
@[ext]
structure ControlAffineSystem (n m : ℕ) where
  /-- Drift vector field $f : \mathbb{R}^n \to \mathbb{R}^n$. -/
  drift : (Fin n → ℝ) → (Fin n → ℝ)
  /-- Control input matrix map $g : \mathbb{R}^n \to \mathbb{R}^{n \times m}$. -/
  inputMatrix : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ

/-- Continuous differentiability ($C^1$) of the drift and input matrix maps of a control-affine
system. -/
def ControlAffineSystem.IsC1 {n m : ℕ} (sys : ControlAffineSystem n m) : Prop :=
  ContDiff ℝ 1 sys.drift ∧ ContDiff ℝ 1 sys.inputMatrix

/-- Definitional unfolding of `ControlAffineSystem.IsC1`. -/
theorem ControlAffineSystem.isC1_def {n m : ℕ} (sys : ControlAffineSystem n m) :
    sys.IsC1 = (ContDiff ℝ 1 sys.drift ∧ ContDiff ℝ 1 sys.inputMatrix) := by rfl

@[grind =]
theorem ControlAffineSystem.isC1_iff {n m : ℕ} {sys : ControlAffineSystem n m} :
    sys.IsC1 ↔ ContDiff ℝ 1 sys.drift ∧ ContDiff ℝ 1 sys.inputMatrix := Iff.rfl

private def matrixEntryLinearIsometryEquiv (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ ≃ₗᵢ[ℝ] (Fin n → Fin m → ℝ) where
  toFun A i j := A i j
  invFun f := Matrix.of f
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' A := (Matrix.norm_def A).symm

/-- Entrywise characterization of `ControlAffineSystem.IsC1`, independent of matrix norm scope. -/
theorem ControlAffineSystem.isC1_iff_entries {n m : ℕ} {sys : ControlAffineSystem n m} :
    sys.IsC1 ↔
      ContDiff ℝ 1 sys.drift ∧ ∀ i j, ContDiff ℝ 1 (fun x ↦ sys.inputMatrix x i j) := by
  rw [ControlAffineSystem.isC1_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← (matrixEntryLinearIsometryEquiv n m).toContinuousLinearEquiv.comp_contDiff_iff]
  change ContDiff ℝ 1 (fun x i j ↦ sys.inputMatrix x i j) ↔ _
  rw [contDiff_pi]
  exact forall_congr' fun i ↦ contDiff_pi

/-- Continuous differentiability of the drift vector field under `ControlAffineSystem.IsC1`. -/
theorem ControlAffineSystem.IsC1.contDiff_drift {n m : ℕ} {sys : ControlAffineSystem n m}
    (h : sys.IsC1) : ContDiff ℝ 1 sys.drift := h.1

/-- Continuous differentiability of the input matrix map under `ControlAffineSystem.IsC1`. -/
theorem ControlAffineSystem.IsC1.contDiff_inputMatrix {n m : ℕ} {sys : ControlAffineSystem n m}
    (h : sys.IsC1) : ContDiff ℝ 1 sys.inputMatrix := h.2

/-- Local Lipschitz continuity of the drift vector field under `ControlAffineSystem.IsC1`. -/
theorem ControlAffineSystem.IsC1.locallyLipschitz_drift {n m : ℕ} {sys : ControlAffineSystem n m}
    (h : sys.IsC1) : LocallyLipschitz sys.drift :=
  h.contDiff_drift.locallyLipschitz

/-- Local Lipschitz continuity of the input matrix map under `ControlAffineSystem.IsC1`. -/
theorem ControlAffineSystem.IsC1.locallyLipschitz_inputMatrix {n m : ℕ}
    {sys : ControlAffineSystem n m} (h : sys.IsC1) : LocallyLipschitz sys.inputMatrix :=
  h.contDiff_inputMatrix.locallyLipschitz

/-- Controlled vector field `f(x) + g(x) u` evaluated at input `u` and state `x`. -/
def ControlAffineSystem.field {n m : ℕ} (sys : ControlAffineSystem n m)
    (u : Fin m → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  sys.drift x + sys.inputMatrix x *ᵥ u

/-- Definitional unfolding of `ControlAffineSystem.field`. -/
theorem ControlAffineSystem.field_def {n m : ℕ} (sys : ControlAffineSystem n m)
    (u : Fin m → ℝ) (x : Fin n → ℝ) :
    sys.field u x = sys.drift x + sys.inputMatrix x *ᵥ u := by rfl

@[simp, grind =]
theorem ControlAffineSystem.field_apply {n m : ℕ} (sys : ControlAffineSystem n m)
    (u : Fin m → ℝ) (x : Fin n → ℝ) :
    sys.field u x = sys.drift x + sys.inputMatrix x *ᵥ u := by rfl

/-- Bridge identifying `sys.field u x` with `ODE.controlAffineField` on the column vector fields of
`sys.inputMatrix`. -/
theorem ControlAffineSystem.field_eq_controlAffineField {n m : ℕ} (sys : ControlAffineSystem n m)
    (u : Fin m → ℝ) (x : Fin n → ℝ) :
    sys.field u x = ODE.controlAffineField sys.drift (fun j z i ↦ sys.inputMatrix z i j) u x := by
  ext i
  rw [ControlAffineSystem.field_apply, ODE.controlAffineField_apply, Pi.add_apply, Pi.add_apply,
    Finset.sum_apply, Matrix.mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (sys.inputMatrix x i j) (u j)

/-- Continuous differentiability of `x ↦ sys.field u x` for a constant control input `u`. -/
theorem ControlAffineSystem.IsC1.contDiff_field {n m : ℕ} {sys : ControlAffineSystem n m}
    (h : sys.IsC1) (u : Fin m → ℝ) : ContDiff ℝ 1 (sys.field u) := by
  have hent := (ControlAffineSystem.isC1_iff_entries.mp h).2
  refine h.contDiff_drift.add (contDiff_pi.mpr fun i ↦ ?_)
  change ContDiff ℝ 1 (fun x ↦ ∑ j : Fin m, sys.inputMatrix x i j * u j)
  exact ContDiff.sum fun j _ ↦ (hent i j).mul contDiff_const

/-- Local Lipschitz continuity of `x ↦ sys.field u x` for a constant control input `u`. -/
theorem ControlAffineSystem.IsC1.locallyLipschitz_field {n m : ℕ} {sys : ControlAffineSystem n m}
    (h : sys.IsC1) (u : Fin m → ℝ) : LocallyLipschitz (sys.field u) :=
  (h.contDiff_field u).locallyLipschitz

/-- Nominal closed-loop vector field $\tilde{f}(x) := f(x) + g(x)\kappa(x)$ under a feedback
controller $\kappa : \mathbb{R}^n \to \mathbb{R}^m$. -/
def ControlAffineSystem.nominalField {n m : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  sys.field (κ x) x

/-- Definitional unfolding of `ControlAffineSystem.nominalField`. -/
theorem ControlAffineSystem.nominalField_def {n m : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    sys.nominalField κ x = sys.field (κ x) x := by rfl

@[simp, grind =]
theorem ControlAffineSystem.nominalField_apply {n m : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    sys.nominalField κ x = sys.field (κ x) x := by rfl

/-- Expanded formula `sys.drift x + sys.inputMatrix x *ᵥ κ x` for `sys.nominalField κ x`. -/
theorem ControlAffineSystem.nominalField_eq {n m : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    sys.nominalField κ x = sys.drift x + sys.inputMatrix x *ᵥ κ x := by rfl

/-- Predicate asserting that $\kappa : \mathbb{R}^n \to \mathbb{R}^m$ is a locally Lipschitz
nominal controller for which the origin is the unique equilibrium of $\dot{x} = \tilde{f}(x)$ and
is globally asymptotically stable. -/
def IsNominalStabilizing {n m : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  LocallyLipschitz κ ∧
    (∀ x, sys.nominalField κ x = 0 ↔ x = 0) ∧
    ODE.IsAsympStableOn (sys.nominalField κ) Set.univ 0 ∧
    ∀ x₀ : Fin n → ℝ, ∀ x : ℝ → Fin n → ℝ,
      ODE.IsGlobalForwardODESol (sys.nominalField κ) Set.univ x₀ x →
        Tendsto x atTop (𝓝 0)

/-- Definitional unfolding of `IsNominalStabilizing`. -/
theorem isNominalStabilizing_def {n m : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsNominalStabilizing sys κ =
      (LocallyLipschitz κ ∧
        (∀ x, sys.nominalField κ x = 0 ↔ x = 0) ∧
        ODE.IsAsympStableOn (sys.nominalField κ) Set.univ 0 ∧
        ∀ x₀ : Fin n → ℝ, ∀ x : ℝ → Fin n → ℝ,
          ODE.IsGlobalForwardODESol (sys.nominalField κ) Set.univ x₀ x →
            Tendsto x atTop (𝓝 0)) := by rfl

@[grind =]
theorem isNominalStabilizing_iff {n m : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} :
    IsNominalStabilizing sys κ ↔
      LocallyLipschitz κ ∧
        (∀ x, sys.nominalField κ x = 0 ↔ x = 0) ∧
        ODE.IsAsympStableOn (sys.nominalField κ) Set.univ 0 ∧
        ∀ x₀ : Fin n → ℝ, ∀ x : ℝ → Fin n → ℝ,
          ODE.IsGlobalForwardODESol (sys.nominalField κ) Set.univ x₀ x →
            Tendsto x atTop (𝓝 0) := Iff.rfl

/-- Local Lipschitz continuity of a nominal stabilizing controller. -/
theorem IsNominalStabilizing.locallyLipschitz_controller {n m : ℕ}
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    (h : IsNominalStabilizing sys κ) : LocallyLipschitz κ := h.1

/-- Uniqueness of the equilibrium at the origin under a nominal stabilizing controller. -/
theorem IsNominalStabilizing.eq_zero_iff {n m : ℕ}
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    (h : IsNominalStabilizing sys κ) (x : Fin n → ℝ) :
    sys.nominalField κ x = 0 ↔ x = 0 := h.2.1 x

/-- Vanishing of the nominal closed-loop vector field at the origin. -/
theorem IsNominalStabilizing.nominalField_zero {n m : ℕ}
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    (h : IsNominalStabilizing sys κ) :
    sys.nominalField κ 0 = 0 := (h.eq_zero_iff 0).mpr rfl

/-- Local asymptotic stability of the origin under the nominal closed-loop dynamics. -/
theorem IsNominalStabilizing.isAsympStableOn {n m : ℕ}
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    (h : IsNominalStabilizing sys κ) :
    ODE.IsAsympStableOn (sys.nominalField κ) Set.univ 0 := h.2.2.1

/-- Global attractivity of the origin under the nominal closed-loop dynamics. -/
theorem IsNominalStabilizing.tendsto_zero {n m : ℕ}
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    (h : IsNominalStabilizing sys κ) {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ODE.IsGlobalForwardODESol (sys.nominalField κ) Set.univ x₀ x) :
    Tendsto x atTop (𝓝 0) :=
  h.2.2.2 x₀ x hx

/-- Global quadratic Lyapunov sufficient condition for `IsNominalStabilizing`. -/
theorem isNominalStabilizing_of_quadratic_lyapunov {n m : ℕ}
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    (hlip : LocallyLipschitz κ) (heq : ∀ x, sys.nominalField κ x = 0 ↔ x = 0)
    (V : (Fin n → ℝ) → ℝ) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hV_cont : Continuous V)
    (hbounds : ∀ z : Fin n → ℝ, c₁ * ‖z‖ ^ 2 ≤ V z ∧ V z ≤ c₂ * ‖z‖ ^ 2)
    (hdec : ∀ x₀ : Fin n → ℝ, ∀ x : ℝ → Fin n → ℝ,
      ODE.IsGlobalForwardODESol (sys.nominalField κ) Set.univ x₀ x →
        ∀ t : ℝ, 0 ≤ t → ∃ d : ℝ, HasDerivWithinAt (V ∘ x) d (Set.Ici t) t ∧ d ≤ -c₃ * ‖x t‖ ^ 2) :
    IsNominalStabilizing sys κ := by
  have hexp : ODE.IsExpStableOn (sys.nominalField κ) Set.univ 0 :=
    ODE.isExpStableOn_of_quadratic_lyapunov (V := V) (r₀ := 1) zero_lt_one hc₁ hc₂ hc₃
      hV_cont.continuousOn
      (fun z _ _ ↦ by simpa only [dist_zero_right] using hbounds z)
      (fun x₀ _ x hx t ht _ ↦ by simpa only [dist_zero_right] using hdec x₀ x hx t ht)
  refine ⟨hlip, heq, hexp.isAsympStableOn, fun x₀ x hx ↦ ?_⟩
  classical
  choose V' hV' using fun s : Set.Ici (0 : ℝ) ↦ hdec x₀ x hx s.1 s.2
  let V'ext : ℝ → ℝ := fun s ↦ if hs : s ∈ Set.Ici (0 : ℝ) then V' ⟨s, hs⟩ else 0
  have hneg : Tendsto (fun t : ℝ ↦ -(c₃ / (2 * c₂)) * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) tendsto_id
  have htend : Tendsto (fun t : ℝ ↦ Real.sqrt (c₂ / c₁) * ‖x 0‖ *
      Real.exp (-(c₃ / (2 * c₂)) * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg).const_mul (Real.sqrt (c₂ / c₁) * ‖x 0‖)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hq := (ODE.quadraticLyapunov_exp_decay (p := x) (V := fun s ↦ V (x s)) (V' := V'ext)
    (a := 0) hc₁ hc₂ hc₃.le (hV_cont.comp_continuousOn hx.continuousOn)
    (fun s hs ↦ by dsimp only [V'ext]; rw [dite_eq_left hs]; exact (hV' ⟨s, hs⟩).1)
    (fun s _ ↦ (hbounds (x s)).1)
    (fun s _ ↦ (hbounds (x s)).2)
    (fun s hs ↦ by dsimp only [V'ext]; rw [dite_eq_left hs]; exact (hV' ⟨s, hs⟩).2) ht).2
  simpa only [sub_zero] using hq

end ControlAffineSystem

/-! ### 2. Control Barrier Functions and Safe Set -/

section ControlBarrierFunction

/-- A continuously differentiable function $h_i : \mathbb{R}^n \to \mathbb{R}$ is a Control
Barrier Function (CBF) of $\mathcal{S}_i$ for `sys` if $\mathcal{S}_i = \{x \mid h_i(x) \geq 0\}$,
$\partial \mathcal{S}_i = \{x \mid h_i(x) = 0\}$, and there exists an extended class
$\mathcal{K}_\infty$ function $\alpha_i$ such that for all $x \in \mathcal{S}_i$, some control
$u \in \mathbb{R}^m$ satisfies $\nabla h_i(x)^\top (f(x) + g(x) u) + \alpha_i(h_i(x)) \geq 0$. -/
def IsControlBarrierFunction {n m : ℕ} (sys : ControlAffineSystem n m)
    (S_i : Set (Fin n → ℝ)) (h_i : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 h_i ∧
    S_i = {x | 0 ≤ h_i x} ∧
    frontier S_i = {x | h_i x = 0} ∧
    ∃ α : ℝ → ℝ, IsExtendedClassKInf α ∧
      ∀ x ∈ S_i, ∃ u : Fin m → ℝ, fderiv ℝ h_i x (sys.field u x) + α (h_i x) ≥ 0

/-- Definitional unfolding of `IsControlBarrierFunction`. -/
theorem isControlBarrierFunction_def {n m : ℕ} (sys : ControlAffineSystem n m)
    (S_i : Set (Fin n → ℝ)) (h_i : (Fin n → ℝ) → ℝ) :
    IsControlBarrierFunction sys S_i h_i =
      (ContDiff ℝ 1 h_i ∧
        S_i = {x | 0 ≤ h_i x} ∧
        frontier S_i = {x | h_i x = 0} ∧
        ∃ α : ℝ → ℝ, IsExtendedClassKInf α ∧
          ∀ x ∈ S_i, ∃ u : Fin m → ℝ, fderiv ℝ h_i x (sys.field u x) + α (h_i x) ≥ 0) := by rfl

@[grind =]
theorem isControlBarrierFunction_iff {n m : ℕ} {sys : ControlAffineSystem n m}
    {S_i : Set (Fin n → ℝ)} {h_i : (Fin n → ℝ) → ℝ} :
    IsControlBarrierFunction sys S_i h_i ↔
      ContDiff ℝ 1 h_i ∧
        S_i = {x | 0 ≤ h_i x} ∧
        frontier S_i = {x | h_i x = 0} ∧
        ∃ α : ℝ → ℝ, IsExtendedClassKInf α ∧
          ∀ x ∈ S_i, ∃ u : Fin m → ℝ, fderiv ℝ h_i x (sys.field u x) + α (h_i x) ≥ 0 := Iff.rfl

/-- Continuous differentiability of a control barrier function. -/
theorem IsControlBarrierFunction.contDiff {n m : ℕ} {sys : ControlAffineSystem n m}
    {S_i : Set (Fin n → ℝ)} {h_i : (Fin n → ℝ) → ℝ}
    (h : IsControlBarrierFunction sys S_i h_i) : ContDiff ℝ 1 h_i := h.1

/-- Superlevel-set representation `S_i = {x | 0 ≤ h_i x}` of a control barrier function. -/
theorem IsControlBarrierFunction.set_eq {n m : ℕ} {sys : ControlAffineSystem n m}
    {S_i : Set (Fin n → ℝ)} {h_i : (Fin n → ℝ) → ℝ}
    (h : IsControlBarrierFunction sys S_i h_i) : S_i = {x | 0 ≤ h_i x} := h.2.1

/-- Zero-level-set representation `frontier S_i = {x | h_i x = 0}` of a control barrier function. -/
theorem IsControlBarrierFunction.frontier_eq {n m : ℕ} {sys : ControlAffineSystem n m}
    {S_i : Set (Fin n → ℝ)} {h_i : (Fin n → ℝ) → ℝ}
    (h : IsControlBarrierFunction sys S_i h_i) : frontier S_i = {x | h_i x = 0} := h.2.2.1

/-- Closedness of the superlevel set `S_i` associated with a control barrier function. -/
theorem IsControlBarrierFunction.isClosed {n m : ℕ} {sys : ControlAffineSystem n m}
    {S_i : Set (Fin n → ℝ)} {h_i : (Fin n → ℝ) → ℝ}
    (h : IsControlBarrierFunction sys S_i h_i) : IsClosed S_i := by
  rw [h.set_eq]
  exact isClosed_Ici.preimage h.contDiff.continuous

/-- Extraction of the extended class $\mathcal{K}_\infty$ witness function from a CBF. -/
theorem IsControlBarrierFunction.exists_extendedClassKInf {n m : ℕ}
    {sys : ControlAffineSystem n m} {S_i : Set (Fin n → ℝ)} {h_i : (Fin n → ℝ) → ℝ}
    (h : IsControlBarrierFunction sys S_i h_i) :
    ∃ α : ℝ → ℝ, IsExtendedClassKInf α ∧
      ∀ x ∈ S_i, ∃ u : Fin m → ℝ, fderiv ℝ h_i x (sys.field u x) + α (h_i x) ≥ 0 := h.2.2.2

/-- The composite safe set
$\mathcal{S} := \bigcap_{i=1}^N \{x \in \mathbb{R}^n \mid h_i(x) \geq 0\}$
determined by $N$ barrier functions. -/
def cbfSafeSet {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  ⋂ i, {x | 0 ≤ h i x}

/-- Definitional unfolding of `cbfSafeSet`. -/
theorem cbfSafeSet_def {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ) :
    cbfSafeSet h = ⋂ i, {x | 0 ≤ h i x} := by rfl

@[grind =]
theorem mem_cbfSafeSet_iff {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} :
    x ∈ cbfSafeSet h ↔ ∀ i, 0 ≤ h i x := by
  simp [cbfSafeSet_def]

/-- Closedness of `cbfSafeSet h` when every barrier function `h i` is continuous. -/
theorem isClosed_cbfSafeSet {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ}
    (hh : ∀ i, Continuous (h i)) : IsClosed (cbfSafeSet h) := by
  rw [cbfSafeSet_def]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (hh i)

/-- Rewriting `cbfSafeSet h` as `⋂ i, S i` when `S i = {x | 0 ≤ h i x}`. -/
theorem cbfSafeSet_eq_iInter {n N : ℕ} {S : Fin N → Set (Fin n → ℝ)}
    {h : Fin N → (Fin n → ℝ) → ℝ} (hS : ∀ i, S i = {x | 0 ≤ h i x}) :
    cbfSafeSet h = ⋂ i, S i := by
  rw [cbfSafeSet_def]
  exact iInter_congr fun i ↦ (hS i).symm

end ControlBarrierFunction

/-! ### 3. Optimization-Based CBF Safety Filter -/

section SafetyFilter

variable {n m N L : ℕ} (sys : ControlAffineSystem n m)
  (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
  (α : Fin N → ℝ → ℝ) (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)

/-- Feasible set in `EuclideanSpace ℝ (Fin m)` of the optimization-based safety filter at state
`x`: all $\theta \in \mathbb{R}^m$ satisfying $\ell_j(\theta, x) \leq 0$ for $j = 1, \ldots, L$
and $\nabla h_i(x)(\tilde{f}(x) + g(x)\theta) + \alpha_i(h_i(x)) \geq 0$ for $i = 1, \ldots, N$. -/
noncomputable def cbfFeasibleSet (x : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {θ : EuclideanSpace ℝ (Fin m) |
    (∀ j : Fin L, ℓ j θ.ofLp x ≤ 0) ∧
    (∀ i : Fin N, fderiv ℝ (h i) x (sys.field (κ x + θ.ofLp) x) + α i (h i x) ≥ 0)}

/-- Definitional unfolding of `cbfFeasibleSet`. -/
theorem cbfFeasibleSet_def (x : Fin n → ℝ) :
    cbfFeasibleSet sys κ h α ℓ x =
      {θ : EuclideanSpace ℝ (Fin m) |
        (∀ j : Fin L, ℓ j θ.ofLp x ≤ 0) ∧
        (∀ i : Fin N, fderiv ℝ (h i) x (sys.field (κ x + θ.ofLp) x) + α i (h i x) ≥ 0)} := by rfl

@[grind =]
theorem mem_cbfFeasibleSet_iff {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {θ : EuclideanSpace ℝ (Fin m)} :
    θ ∈ cbfFeasibleSet sys κ h α ℓ x ↔
      (∀ j : Fin L, ℓ j θ.ofLp x ≤ 0) ∧
      (∀ i : Fin N, fderiv ℝ (h i) x (sys.field (κ x + θ.ofLp) x) + α i (h i x) ≥ 0) := Iff.rfl

private lemma field_convexComb (u₁ u₂ : Fin m → ℝ) (x : Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    sys.field (a • u₁ + b • u₂) x = a • sys.field u₁ x + b • sys.field u₂ x := by
  simp only [ControlAffineSystem.field_apply, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
  have hdrift : sys.drift x = a • sys.drift x + b • sys.drift x := by
    rw [← add_smul, hab, one_smul]
  conv_lhs => rw [hdrift]
  abel

/-- Convexity of `cbfFeasibleSet sys κ h α ℓ x` when each performance constraint `θ ↦ ℓ j θ x` is
convex on `Set.univ`. -/
theorem convex_cbfFeasibleSet (x : Fin n → ℝ)
    (hℓ : ∀ j : Fin L, ConvexOn ℝ Set.univ (fun θ : Fin m → ℝ ↦ ℓ j θ x)) :
    Convex ℝ (cbfFeasibleSet sys κ h α ℓ x) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  rw [mem_cbfFeasibleSet_iff] at hθ₁ hθ₂ ⊢
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have hconv := (hℓ j).2 (Set.mem_univ θ₁.ofLp) (Set.mem_univ θ₂.ofLp) ha hb hab
    have hcomb : (a • θ₁ + b • θ₂).ofLp = a • θ₁.ofLp + b • θ₂.ofLp := rfl
    rw [hcomb]
    calc ℓ j (a • θ₁.ofLp + b • θ₂.ofLp) x
      _ ≤ a * ℓ j θ₁.ofLp x + b * ℓ j θ₂.ofLp x := hconv
      _ ≤ a * 0 + b * 0 := add_le_add (mul_le_mul_of_nonneg_left (hθ₁.1 j) ha)
          (mul_le_mul_of_nonneg_left (hθ₂.1 j) hb)
      _ = 0 := by ring
  · have hκ : κ x + (a • θ₁ + b • θ₂).ofLp =
        a • (κ x + θ₁.ofLp) + b • (κ x + θ₂.ofLp) := by
      have hcomb : (a • θ₁ + b • θ₂).ofLp = a • θ₁.ofLp + b • θ₂.ofLp := rfl
      rw [hcomb]
      have hκ_split : a • κ x + b • κ x = κ x := by rw [← add_smul, hab, one_smul]
      rw [smul_add, smul_add]
      calc κ x + (a • θ₁.ofLp + b • θ₂.ofLp)
        _ = (a • κ x + b • κ x) + (a • θ₁.ofLp + b • θ₂.ofLp) := by rw [hκ_split]
        _ = (a • κ x + a • θ₁.ofLp) + (b • κ x + b • θ₂.ofLp) := by abel
    have hα_split : a * α i (h i x) + b * α i (h i x) = α i (h i x) := by
      rw [← add_mul, hab, one_mul]
    rw [hκ, field_convexComb sys _ _ x hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc (0 : ℝ)
      _ = a * 0 + b * 0 := by ring
      _ ≤ a * (fderiv ℝ (h i) x (sys.field (κ x + θ₁.ofLp) x) + α i (h i x)) +
            b * (fderiv ℝ (h i) x (sys.field (κ x + θ₂.ofLp) x) + α i (h i x)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hθ₁.2 i) ha)
            (mul_le_mul_of_nonneg_left (hθ₂.2 i) hb)
      _ = a * fderiv ℝ (h i) x (sys.field (κ x + θ₁.ofLp) x) +
            b * fderiv ℝ (h i) x (sys.field (κ x + θ₂.ofLp) x) +
            (a * α i (h i x) + b * α i (h i x)) := by ring
      _ = a * fderiv ℝ (h i) x (sys.field (κ x + θ₁.ofLp) x) +
            b * fderiv ℝ (h i) x (sys.field (κ x + θ₂.ofLp) x) + α i (h i x) := by rw [hα_split]

/-- Closedness of `cbfFeasibleSet sys κ h α ℓ x` when each performance constraint `θ ↦ ℓ j θ x` is
continuous. -/
theorem isClosed_cbfFeasibleSet (x : Fin n → ℝ)
    (hℓ : ∀ j : Fin L, Continuous (fun θ : Fin m → ℝ ↦ ℓ j θ x)) :
    IsClosed (cbfFeasibleSet sys κ h α ℓ x) := by
  have h_eq : cbfFeasibleSet sys κ h α ℓ x =
      (⋂ j : Fin L, {θ : EuclideanSpace ℝ (Fin m) | ℓ j θ.ofLp x ≤ 0}) ∩
      (⋂ i : Fin N, {θ : EuclideanSpace ℝ (Fin m) |
        0 ≤ fderiv ℝ (h i) x (sys.field (κ x + θ.ofLp) x) + α i (h i x)}) := by
    ext θ; simp [mem_cbfFeasibleSet_iff]
  rw [h_eq]
  refine IsClosed.inter (isClosed_iInter fun j ↦ ?_) (isClosed_iInter fun i ↦ ?_)
  · exact isClosed_Iic.preimage ((hℓ j).comp (PiLp.continuous_ofLp 2 _))
  · have hmul : Continuous (fun u : Fin m → ℝ ↦ sys.inputMatrix x *ᵥ u) :=
      (Matrix.mulVecLin (sys.inputMatrix x)).continuous_of_finiteDimensional
    have hfield_cont : Continuous (fun θ : EuclideanSpace ℝ (Fin m) ↦
        sys.field (κ x + θ.ofLp) x) := by
      simp only [ControlAffineSystem.field_apply]
      exact continuous_const.add
        (hmul.comp (continuous_const.add (PiLp.continuous_ofLp 2 _)))
    exact isClosed_Ici.preimage (((fderiv ℝ (h i) x).continuous.comp hfield_cont).add
      continuous_const)

/-- Predicate asserting that `θStar` is a global minimizer of $\frac{1}{2} \|\theta\|^2$ over
`cbfFeasibleSet sys κ h α ℓ x`. -/
def IsCbfFilterMinimizer (x : Fin n → ℝ) (θStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  θStar ∈ cbfFeasibleSet sys κ h α ℓ x ∧
    ∀ θ ∈ cbfFeasibleSet sys κ h α ℓ x,
      (1 / 2 : ℝ) * ‖θStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖θ‖ ^ 2

/-- Definitional unfolding of `IsCbfFilterMinimizer`. -/
theorem isCbfFilterMinimizer_def (x : Fin n → ℝ) (θStar : EuclideanSpace ℝ (Fin m)) :
    IsCbfFilterMinimizer sys κ h α ℓ x θStar =
      (θStar ∈ cbfFeasibleSet sys κ h α ℓ x ∧
        ∀ θ ∈ cbfFeasibleSet sys κ h α ℓ x,
          (1 / 2 : ℝ) * ‖θStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖θ‖ ^ 2) := by rfl

@[grind =]
theorem isCbfFilterMinimizer_iff {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {θStar : EuclideanSpace ℝ (Fin m)} :
    IsCbfFilterMinimizer sys κ h α ℓ x θStar ↔
      θStar ∈ cbfFeasibleSet sys κ h α ℓ x ∧
        ∀ θ ∈ cbfFeasibleSet sys κ h α ℓ x,
          (1 / 2 : ℝ) * ‖θStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖θ‖ ^ 2 := Iff.rfl

private lemma unique_half_norm_sq_minimizer {K : Set (EuclideanSpace ℝ (Fin m))}
    (hconv : Convex ℝ K) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)}
    (h₁ : θ₁ ∈ K ∧ ∀ θ ∈ K, (1 / 2 : ℝ) * ‖θ₁‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖θ‖ ^ 2)
    (h₂ : θ₂ ∈ K ∧ ∀ θ ∈ K, (1 / 2 : ℝ) * ‖θ₂‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖θ‖ ^ 2) :
    θ₁ = θ₂ := by
  have h12 : ‖θ₁‖ ^ 2 ≤ ‖θ₂‖ ^ 2 := by linarith [h₁.2 θ₂ h₂.1]
  have h21 : ‖θ₂‖ ^ 2 ≤ ‖θ₁‖ ^ 2 := by linarith [h₂.2 θ₁ h₁.1]
  have heq : ‖θ₁‖ ^ 2 = ‖θ₂‖ ^ 2 := le_antisymm h12 h21
  have hmid_mem : (1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂ ∈ K :=
    hconv h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hmid_le : ‖θ₁‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂‖ ^ 2 := by
    linarith [h₁.2 _ hmid_mem]
  have hmid_norm : ‖(1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂‖ ^ 2 = (1 / 4 : ℝ) * ‖θ₁ + θ₂‖ ^ 2 := by
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hpar := parallelogram_law_with_norm_mul ℝ θ₁ θ₂
  have hpar' : ‖θ₁ + θ₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2 = 2 * (‖θ₁‖ ^ 2 + ‖θ₂‖ ^ 2) := by
    simpa only [sq] using hpar
  have hdiff_sq : ‖θ₁ - θ₂‖ ^ 2 ≤ 0 := by linarith [hmid_le, hmid_norm, hpar', heq]
  have hdiff_zero : ‖θ₁ - θ₂‖ = 0 := by
    nlinarith [norm_nonneg (θ₁ - θ₂), sq_nonneg ‖θ₁ - θ₂‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)

private lemma exists_half_norm_sq_minimizer {K : Set (EuclideanSpace ℝ (Fin m))}
    (hne : K.Nonempty) (hconv : Convex ℝ K) (hcl : IsClosed K) :
    ∃ θStar ∈ K, ∀ θ ∈ K, (1 / 2 : ℝ) * ‖θStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖θ‖ ^ 2 := by
  obtain ⟨θStar, hθStar_mem, hθStar_inf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv 0
  refine ⟨θStar, hθStar_mem, fun θ hθ ↦ ?_⟩
  have hle : ‖θStar‖ ≤ ‖θ‖ := by
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin m)) - θStar‖ ≤
        ‖(0 : EuclideanSpace ℝ (Fin m)) - (⟨θ, hθ⟩ : K)‖ := by
      rw [hθStar_inf]
      exact ciInf_le (f := fun w : K ↦ ‖(0 : EuclideanSpace ℝ (Fin m)) - w‖)
        ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨θ, hθ⟩
    simpa only [zero_sub, norm_neg] using h0
  have hsq : ‖θStar‖ ^ 2 ≤ ‖θ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  linarith

/-- Existence and uniqueness of the optimal safety-filter solution minimizing
$\frac{1}{2} \|\theta\|^2$ over a nonempty, closed, convex feasible set in
`EuclideanSpace ℝ (Fin m)`. -/
theorem existsUnique_cbfFilter_minimizer (x : Fin n → ℝ)
    (hne : (cbfFeasibleSet sys κ h α ℓ x).Nonempty)
    (hconv : Convex ℝ (cbfFeasibleSet sys κ h α ℓ x))
    (hcl : IsClosed (cbfFeasibleSet sys κ h α ℓ x)) :
    ∃! θStar : EuclideanSpace ℝ (Fin m),
      θStar ∈ cbfFeasibleSet sys κ h α ℓ x ∧
        ∀ θ ∈ cbfFeasibleSet sys κ h α ℓ x,
          (1 / 2 : ℝ) * ‖θStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖θ‖ ^ 2 := by
  obtain ⟨θStar, hθStar_mem, hmin⟩ := exists_half_norm_sq_minimizer hne hconv hcl
  exact ⟨θStar, ⟨hθStar_mem, hmin⟩,
    fun y hy ↦ unique_half_norm_sq_minimizer hconv hy ⟨hθStar_mem, hmin⟩⟩

/-- The optimization-based CBF safety filter $v(x) \in \mathbb{R}^m$ solving the quadratic program
for the additive correction $\theta$ to the nominal controller $\kappa(x)$ (defaulting to a
feasible point or `0` outside the regular feasible regime). -/
noncomputable def cbfFilter (x : Fin n → ℝ) : Fin m → ℝ :=
  @dite (Fin m → ℝ) (∃ θStar, IsCbfFilterMinimizer sys κ h α ℓ x θStar) (Classical.propDecidable _)
    (fun hex ↦ (Classical.choose hex).ofLp)
    (fun _ ↦ @dite (Fin m → ℝ) (cbfFeasibleSet sys κ h α ℓ x).Nonempty (Classical.propDecidable _)
      (fun hne ↦ (Classical.choose hne).ofLp)
      (fun _ ↦ 0))

/-- Definitional unfolding of `cbfFilter`. -/
theorem cbfFilter_def (x : Fin n → ℝ) :
    cbfFilter sys κ h α ℓ x =
      @dite (Fin m → ℝ) (∃ θStar, IsCbfFilterMinimizer sys κ h α ℓ x θStar)
        (Classical.propDecidable _)
        (fun hex ↦ (Classical.choose hex).ofLp)
        (fun _ ↦ @dite (Fin m → ℝ) (cbfFeasibleSet sys κ h α ℓ x).Nonempty
          (Classical.propDecidable _)
          (fun hne ↦ (Classical.choose hne).ofLp)
          (fun _ ↦ 0)) := by rfl

/-- Feasibility of `cbfFilter sys κ h α ℓ x` whenever `cbfFeasibleSet sys κ h α ℓ x` is nonempty. -/
theorem cbfFilter_mem_feasibleSet (x : Fin n → ℝ)
    (hne : (cbfFeasibleSet sys κ h α ℓ x).Nonempty) :
    WithLp.toLp 2 (cbfFilter sys κ h α ℓ x) ∈ cbfFeasibleSet sys κ h α ℓ x := by
  by_cases hex : ∃ θStar, IsCbfFilterMinimizer sys κ h α ℓ x θStar
  · rw [cbfFilter_def, dite_eq_left hex]
    exact (Classical.choose_spec hex).1
  · rw [cbfFilter_def, dite_eq_right hex, dite_eq_left hne]
    exact Classical.choose_spec hne

/-- Optimality of `cbfFilter sys κ h α ℓ x` with respect to $\frac{1}{2} \|\theta\|^2$ when the
feasible set is nonempty, convex, and closed. -/
theorem cbfFilter_half_norm_sq_le (x : Fin n → ℝ)
    (hne : (cbfFeasibleSet sys κ h α ℓ x).Nonempty)
    (hconv : Convex ℝ (cbfFeasibleSet sys κ h α ℓ x))
    (hcl : IsClosed (cbfFeasibleSet sys κ h α ℓ x)) :
    ∀ θ ∈ cbfFeasibleSet sys κ h α ℓ x,
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (cbfFilter sys κ h α ℓ x)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖θ‖ ^ 2 := by
  obtain ⟨θStar, hθStar, _⟩ := existsUnique_cbfFilter_minimizer sys κ h α ℓ x hne hconv hcl
  have hex : ∃ θStar, IsCbfFilterMinimizer sys κ h α ℓ x θStar :=
    ⟨θStar, isCbfFilterMinimizer_iff.mpr hθStar⟩
  rw [cbfFilter_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

/-- Characterization of `cbfFilter` by unique optimality: any feasible `θ` attaining the minimum
value of $\frac{1}{2} \|\cdot\|^2$ over a convex feasible set coincides with `cbfFilter`. -/
theorem eq_cbfFilter_of_min_half_norm_sq (x : Fin n → ℝ)
    (hconv : Convex ℝ (cbfFeasibleSet sys κ h α ℓ x))
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ cbfFeasibleSet sys κ h α ℓ x)
    (hmin : ∀ w ∈ cbfFeasibleSet sys κ h α ℓ x,
      (1 / 2 : ℝ) * ‖θ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2) :
    WithLp.toLp 2 (cbfFilter sys κ h α ℓ x) = θ := by
  have hex : ∃ θStar, IsCbfFilterMinimizer sys κ h α ℓ x θStar :=
    ⟨θ, isCbfFilterMinimizer_iff.mpr ⟨hθ, hmin⟩⟩
  rw [cbfFilter_def, dite_eq_left hex]
  exact unique_half_norm_sq_minimizer hconv (Classical.choose_spec hex) ⟨hθ, hmin⟩

/-- Coordinate form of `eq_cbfFilter_of_min_half_norm_sq`. -/
theorem cbfFilter_eq_of_min_half_norm_sq (x : Fin n → ℝ)
    (hconv : Convex ℝ (cbfFeasibleSet sys κ h α ℓ x))
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ cbfFeasibleSet sys κ h α ℓ x)
    (hmin : ∀ w ∈ cbfFeasibleSet sys κ h α ℓ x,
      (1 / 2 : ℝ) * ‖θ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2) :
    cbfFilter sys κ h α ℓ x = θ.ofLp :=
  congrArg WithLp.ofLp
    (eq_cbfFilter_of_min_half_norm_sq sys κ h α ℓ x hconv hθ hmin)

/-- Fallback value `0` of `cbfFilter` when the feasible set is empty. -/
theorem cbfFilter_eq_zero_of_not_nonempty (x : Fin n → ℝ)
    (hne : ¬ (cbfFeasibleSet sys κ h α ℓ x).Nonempty) :
    cbfFilter sys κ h α ℓ x = 0 := by
  have hex : ¬ ∃ θStar, IsCbfFilterMinimizer sys κ h α ℓ x θStar :=
    fun ⟨θStar, hθStar⟩ ↦ hne ⟨θStar, hθStar.1⟩
  rw [cbfFilter_def, dite_eq_right hex, dite_eq_right hne]

/-- The CBF-filtered closed-loop vector field $\tilde{f}(x) + g(x) v(x)$. -/
noncomputable def filteredField (x : Fin n → ℝ) : Fin n → ℝ :=
  sys.nominalField κ x + sys.inputMatrix x *ᵥ cbfFilter sys κ h α ℓ x

/-- Definitional unfolding of `filteredField`. -/
theorem filteredField_def (x : Fin n → ℝ) :
    filteredField sys κ h α ℓ x =
      sys.nominalField κ x + sys.inputMatrix x *ᵥ cbfFilter sys κ h α ℓ x := by rfl

@[simp, grind =]
theorem filteredField_apply (x : Fin n → ℝ) :
    filteredField sys κ h α ℓ x =
      sys.nominalField κ x + sys.inputMatrix x *ᵥ cbfFilter sys κ h α ℓ x := by rfl

/-- Equivalence `filteredField sys κ h α ℓ x = sys.field (κ x + cbfFilter sys κ h α ℓ x) x`. -/
theorem filteredField_eq_field (x : Fin n → ℝ) :
    filteredField sys κ h α ℓ x = sys.field (κ x + cbfFilter sys κ h α ℓ x) x := by
  rw [filteredField_apply, ControlAffineSystem.nominalField_apply, ControlAffineSystem.field_apply,
    ControlAffineSystem.field_apply, Matrix.mulVec_add, add_assoc]

/-- The filtered vector field satisfies the CBF inequality for every barrier index `i` whenever
`cbfFeasibleSet` is nonempty at `x`. -/
theorem filteredField_cbf_ineq {x : Fin n → ℝ}
    (hne : (cbfFeasibleSet sys κ h α ℓ x).Nonempty) (i : Fin N) :
    fderiv ℝ (h i) x (filteredField sys κ h α ℓ x) + α i (h i x) ≥ 0 := by
  rw [filteredField_eq_field]
  exact (mem_cbfFeasibleSet_iff.mp (cbfFilter_mem_feasibleSet sys κ h α ℓ x hne)).2 i

/-- The safety filter satisfies every performance constraint `ℓ j (cbfFilter ...) x ≤ 0` whenever
`cbfFeasibleSet` is nonempty at `x`. -/
theorem cbfFilter_perf_ineq {x : Fin n → ℝ}
    (hne : (cbfFeasibleSet sys κ h α ℓ x).Nonempty) (j : Fin L) :
    ℓ j (cbfFilter sys κ h α ℓ x) x ≤ 0 :=
  (mem_cbfFeasibleSet_iff.mp (cbfFilter_mem_feasibleSet sys κ h α ℓ x hne)).1 j

end SafetyFilter

end Papers.arxiv_2504_08249
