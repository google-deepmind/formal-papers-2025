module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dorodnitsyn, Roman Kozlov, Sergey
   Meleshko, "Symmetry Approach to Integration of Ordinary Differential Equations with Retarded
   Argument", arXiv:2510.25391 (v3), https://arxiv.org/abs/2510.25391, DOI:
   https://doi.org/10.46298/ocnmp.16819. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Defs
public import Papers.arxiv_2510_25391.TwoDelayFirstIntegrals
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Delay Ordinary Differential Equations with One Delay

This module formalizes Section 2 (Subsections 2.1–2.3) of Dorodnitsyn, Kozlov, and Meleshko,
*Symmetry Approach to Integration of Ordinary Differential Equations with Retarded Argument*
(`arXiv:2510.25391v3`), under standard Lean axioms.

## Main declarations

* Subsection 2.1 (First-order DODEs and illustrating symmetry reduction):
  `IsFirstOrderOneDelaySolution`, `IsNondegenerateFirstOrderDelayRHS`,
  `IsNonconstantFirstOrderDelayMap`, `delayDelta`, `HasConstantDelay`,
  `IsIllustratingFirstOrderSolution`, `illustratingGroupX1`, `illustratingGroupX2`,
  `illustratingPointX3`, `illustratingGroupX3`, `tMinusX3`, `illustratingAnsatz`,
  `illustratingDelayAnsatz`, `pos_sub_one_add_exp_neg`, `illustratingCoeffA`,
  `isIllustratingFirstOrderSolution_ansatz_iff`.
* Subsection 2.2 (Second-order DODEs and linear superposition):
  `IsSecondOrderOneDelaySolution`, `IsNondegenerateSecondOrderDelayRHS`,
  `IsNonconstantSecondOrderDelayMap`, `secondOrderDelayDelta`,
  `IsLinearSecondOrderOneDelaySolution`, `IsLinearHomogeneousSecondOrderOneDelaySolution`,
  `linearHomogeneousSecondOrderSubmodule`,
  `isLinearSecondOrderOneDelaySolution_add_smul_homogeneous`.
* Subsection 2.3 ($N$-th order DODEs, $N = 1, 2$ consistency, and linear superposition):
  `jetUpToOrder`, `IsNthOrderOneDelaySolution`, `IsNondegenerateNthOrderDelayRHS`,
  `IsNonconstantNthOrderDelayMap`, `isNthOrderOneDelaySolution_one_iff`,
  `isNthOrderOneDelaySolution_two_iff`, `linearNthOrderDelayRHS`,
  `IsLinearNthOrderOneDelaySolution`, `IsLinearHomogeneousNthOrderOneDelaySolution`,
  `linearHomogeneousNthOrderSubmodule`, `isLinearNthOrderOneDelaySolution_add_smul_homogeneous`.

## Source correspondence

* Subsection 2.1: `IsFirstOrderOneDelaySolution` through
  `isIllustratingFirstOrderSolution_illustratingCoeffA`.
* Subsection 2.2:
  `IsSecondOrderOneDelaySolution` through
  `isLinearSecondOrderOneDelaySolution_add_smul_homogeneous`.
* Subsection 2.3: `jetUpToOrder` through
  `isLinearNthOrderOneDelaySolution_add_smul_homogeneous`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2510_25391

/-! ### Subsection 2.1: First-Order DODEs with One Delay -/

/-- Solution predicate for the first-order DODS $\dot{u}(t) = f(t, u(t), u(t_-(t)))$,
$t_-(t) = g(t, u(t), u(t_-(t)))$, $t_-(t) < t$ on $I \subseteq \mathbb{R}$. -/
def IsFirstOrderOneDelaySolution (f g : ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) (u tMinus : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, deriv u t = f t (u t) (u (tMinus t)) ∧
    tMinus t = g t (u t) (u (tMinus t)) ∧ tMinus t < t
@[simp, grind =]
theorem isFirstOrderOneDelaySolution_iff (f g : ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) (u tMinus : ℝ → ℝ) :
    IsFirstOrderOneDelaySolution f g I u tMinus ↔ ∀ t ∈ I, deriv u t = f t (u t) (u (tMinus t)) ∧
      tMinus t = g t (u t) (u (tMinus t)) ∧ tMinus t < t := by rfl

/-- Nondegeneracy condition $\partial f / \partial u_- \not\equiv 0$ for $f(t, u, u_-)$. -/
def IsNondegenerateFirstOrderDelayRHS (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ t u uMinus : ℝ, deriv (fun s ↦ f t u s) uMinus ≠ 0
@[simp, grind =] theorem isNondegenerateFirstOrderDelayRHS_iff (f : ℝ → ℝ → ℝ → ℝ) :
    IsNondegenerateFirstOrderDelayRHS f ↔ ∃ t u uMinus : ℝ, deriv (fun s ↦ f t u s) uMinus ≠ 0 := by
  rfl

/-- Non-constancy condition $g(t, u, u_-) \not\equiv \mathrm{const}$ on the delay map $g$. -/
def IsNonconstantFirstOrderDelayMap (g : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ t₁ u₁ um₁ t₂ u₂ um₂ : ℝ, g t₁ u₁ um₁ ≠ g t₂ u₂ um₂
@[simp, grind =] theorem isNonconstantFirstOrderDelayMap_iff (g : ℝ → ℝ → ℝ → ℝ) :
    IsNonconstantFirstOrderDelayMap g ↔ ∃ t₁ u₁ um₁ t₂ u₂ um₂ : ℝ, g t₁ u₁ um₁ ≠ g t₂ u₂ um₂ := by
  rfl

/-- Delay magnitude $\tilde{g}(t, u, u_-) = t - g(t, u, u_-)$ associated with $g$. -/
def delayDelta (g : ℝ → ℝ → ℝ → ℝ) (t u uMinus : ℝ) : ℝ := t - g t u uMinus
theorem delayDelta_def (g : ℝ → ℝ → ℝ → ℝ) : delayDelta g = fun t u um ↦ t - g t u um := by rfl
@[simp, grind =] theorem delayDelta_apply (g : ℝ → ℝ → ℝ → ℝ) (t u uMinus : ℝ) :
    delayDelta g t u uMinus = t - g t u uMinus := by rfl

/-- Equivalence between $t_-(t) = g(t, u, u_-)$ and $\Delta t = t - t_-(t) = \tilde{g}(t, u, u_-)$.
-/
theorem sub_tMinus_eq_delayDelta_iff (g : ℝ → ℝ → ℝ → ℝ) (u tMinus : ℝ → ℝ) (t : ℝ) :
    t - tMinus t = delayDelta g t (u t) (u (tMinus t)) ↔ tMinus t = g t (u t) (u (tMinus t)) := by
  simp only [delayDelta_apply]; constructor <;> intro h <;> linarith

/-- Strict retardation $g(t, u, u_-) < t$ holds iff $\tilde{g}(t, u, u_-) > 0$. -/
@[grind =] theorem delayDelta_pos_iff (g : ℝ → ℝ → ℝ → ℝ) (t u uMinus : ℝ) :
    0 < delayDelta g t u uMinus ↔ g t u uMinus < t := by simp only [delayDelta_apply, sub_pos]

/-- Rewriting a first-order DODS solution in terms of the positive delay magnitude $\tilde{g} > 0$.
-/
theorem isFirstOrderOneDelaySolution_iff_delayDelta
    (f g : ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) (u tMinus : ℝ → ℝ) :
    IsFirstOrderOneDelaySolution f g I u tMinus ↔
      ∀ t ∈ I, deriv u t = f t (u t) (u (tMinus t)) ∧
        t - tMinus t = delayDelta g t (u t) (u (tMinus t)) ∧
        0 < delayDelta g t (u t) (u (tMinus t)) := by
  simp only [isFirstOrderOneDelaySolution_iff, sub_tMinus_eq_delayDelta_iff, delayDelta_pos_iff]
  exact forall₂_congr fun t _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hEq, hLt⟩ ↦ ⟨hEq, hEq ▸ hLt⟩, fun ⟨hEq, hLt⟩ ↦ ⟨hEq, hEq.symm ▸ hLt⟩⟩

/-- Constant positive delay $\Delta t = t - t_-(t) = \tau > 0$ on $\mathbb{R}$. -/
def HasConstantDelay (τ : ℝ) (tMinus : ℝ → ℝ) : Prop := 0 < τ ∧ ∀ t : ℝ, t - tMinus t = τ
@[simp, grind =] theorem hasConstantDelay_iff (τ : ℝ) (tMinus : ℝ → ℝ) :
    HasConstantDelay τ tMinus ↔ 0 < τ ∧ ∀ t : ℝ, t - tMinus t = τ := by rfl

theorem tMinus_eq_sub_of_hasConstantDelay {τ : ℝ} {tMinus : ℝ → ℝ}
    (hDelay : HasConstantDelay τ tMinus) (t : ℝ) : tMinus t = t - τ := by
  have ht := hDelay.2 t; linarith

theorem tMinus_lt_of_hasConstantDelay {τ : ℝ} {tMinus : ℝ → ℝ}
    (hDelay : HasConstantDelay τ tMinus) (t : ℝ) : tMinus t < t := by
  have hτ := hDelay.1; have ht := hDelay.2 t; linarith

theorem isNonconstantFirstOrderDelayMap_sub_const (τ : ℝ) :
    IsNonconstantFirstOrderDelayMap (fun t _ _ ↦ t - τ) := ⟨0, 0, 0, 1, 0, 0, by linarith⟩

/-! ### Illustrating Constant-Delay First-Order DODE and Symmetry Reduction -/

/-- Solution predicate for $\dot{u}(t) = \frac{u(t) - u(t_-(t))}{t - t_-(t)} + C_1 e^t$,
$t - t_-(t) = C_2$ on $\mathbb{R}$. -/
def IsIllustratingFirstOrderSolution (C1 C2 : ℝ) (u tMinus : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, deriv u t = (u t - u (tMinus t)) / (t - tMinus t) + C1 * Real.exp t ∧ t - tMinus t = C2
@[simp, grind =] theorem isIllustratingFirstOrderSolution_iff (C1 C2 : ℝ) (u tMinus : ℝ → ℝ) :
    IsIllustratingFirstOrderSolution C1 C2 u tMinus ↔ ∀ t : ℝ,
      deriv u t = (u t - u (tMinus t)) / (t - tMinus t) + C1 * Real.exp t ∧ t - tMinus t = C2 := by
  rfl

/-- Equivalence of `IsIllustratingFirstOrderSolution` ($C_2 > 0$) with the general first-order DODS.
-/
theorem isIllustratingFirstOrderSolution_iff_isFirstOrderOneDelaySolution {C1 C2 : ℝ}
    (hC2 : 0 < C2) (u tMinus : ℝ → ℝ) :
    IsIllustratingFirstOrderSolution C1 C2 u tMinus ↔
      IsFirstOrderOneDelaySolution (fun t u um ↦ (u - um) / C2 + C1 * Real.exp t)
        (fun t _ _ ↦ t - C2) Set.univ u tMinus := by
  simp only [isIllustratingFirstOrderSolution_iff, isFirstOrderOneDelaySolution_iff, Set.mem_univ,
    forall_true_left]
  refine forall_congr' fun t ↦ ⟨fun ⟨hEq, hD⟩ ↦ ⟨hD ▸ hEq, by linarith, by linarith⟩, ?_⟩
  rintro ⟨hEq, hD, _⟩; have hSub : t - tMinus t = C2 := by linarith
  exact ⟨hSub.symm ▸ hEq, hSub⟩

/-- Nondegeneracy in $u_-$ of the illustrating constant-delay right-hand side for $C_2 \neq 0$. -/
theorem isNondegenerateFirstOrderDelayRHS_illustrating {C1 C2 : ℝ} (hC2 : C2 ≠ 0) :
    IsNondegenerateFirstOrderDelayRHS (fun t u um ↦ (u - um) / C2 + C1 * Real.exp t) := by
  refine ⟨0, 0, 0, ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ (0 - s) / C2 + C1 * Real.exp 0) ((0 - 1) / C2) 0 :=
    (((hasDerivAt_const (0 : ℝ) (0 : ℝ)).sub (hasDerivAt_id 0)).div_const C2).add_const _
  rw [hd.deriv]; exact div_ne_zero (by norm_num) hC2

/-- One-parameter Lie group $\bar{u}(t) = u(t) + \varepsilon$ generated by $X_1 = \partial_u$. -/
def illustratingGroupX1 (ε : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := u t + ε
theorem illustratingGroupX1_def (ε : ℝ) (u : ℝ → ℝ) :
    illustratingGroupX1 ε u = fun t ↦ u t + ε := by rfl
@[simp, grind =] theorem illustratingGroupX1_apply (ε : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    illustratingGroupX1 ε u t = u t + ε := by rfl
@[simp] theorem illustratingGroupX1_zero (u : ℝ → ℝ) : illustratingGroupX1 0 u = u := by ext t; simp
theorem illustratingGroupX1_add (ε₁ ε₂ : ℝ) (u : ℝ → ℝ) :
    illustratingGroupX1 (ε₁ + ε₂) u = illustratingGroupX1 ε₂ (illustratingGroupX1 ε₁ u) := by
  ext t; simp [add_assoc]

theorem hasDerivAt_illustratingGroupX1 (u : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun ε ↦ illustratingGroupX1 ε u t) 1 0 := by
  have h : (fun ε ↦ illustratingGroupX1 ε u t) = fun ε ↦ u t + ε := by ext ε; simp
  rw [h]; exact (hasDerivAt_id (0 : ℝ)).const_add (u t)

/-- One-parameter Lie group $\bar{u}(t) = u(t) + \varepsilon t$ generated by $X_2 = t \partial_u$.
-/
def illustratingGroupX2 (ε : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := u t + ε * t
theorem illustratingGroupX2_def (ε : ℝ) (u : ℝ → ℝ) :
    illustratingGroupX2 ε u = fun t ↦ u t + ε * t := by rfl
@[simp, grind =] theorem illustratingGroupX2_apply (ε : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    illustratingGroupX2 ε u t = u t + ε * t := by rfl
@[simp] theorem illustratingGroupX2_zero (u : ℝ → ℝ) : illustratingGroupX2 0 u = u := by ext t; simp
theorem illustratingGroupX2_add (ε₁ ε₂ : ℝ) (u : ℝ → ℝ) :
    illustratingGroupX2 (ε₁ + ε₂) u = illustratingGroupX2 ε₂ (illustratingGroupX2 ε₁ u) := by
  ext t; simp; ring

theorem hasDerivAt_illustratingGroupX2 (u : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun ε ↦ illustratingGroupX2 ε u t) t 0 := by
  have h : (fun ε ↦ illustratingGroupX2 ε u t) = fun ε ↦ u t + ε * t := by ext ε; simp
  rw [h]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const t).const_add (u t)

/-- Point transformation $(\bar{t}, \bar{u}) = (t + \varepsilon, e^\varepsilon u)$ on
$\mathbb{R} \times \mathbb{R}$ generated by $X_3 = \partial_t + u \partial_u$. -/
noncomputable def illustratingPointX3 (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + ε, Real.exp ε * p.2)
theorem illustratingPointX3_def (ε : ℝ) :
    illustratingPointX3 ε = fun p ↦ (p.1 + ε, Real.exp ε * p.2) := by rfl
@[simp, grind =] theorem illustratingPointX3_apply (ε : ℝ) (p : ℝ × ℝ) :
    illustratingPointX3 ε p = (p.1 + ε, Real.exp ε * p.2) := by rfl
theorem illustratingPointX3_zero (p : ℝ × ℝ) : illustratingPointX3 0 p = p := by ext <;> simp
theorem illustratingPointX3_add (ε₁ ε₂ : ℝ) (p : ℝ × ℝ) :
    illustratingPointX3 (ε₁ + ε₂) p = illustratingPointX3 ε₂ (illustratingPointX3 ε₁ p) := by
  ext <;> simp only [illustratingPointX3_apply, Real.exp_add] <;> ring

/-- Infinitesimal time generator $\left.\frac{d\bar{t}}{d\varepsilon}\right|_{\varepsilon=0} = 1$
of `illustratingPointX3`. -/
theorem hasDerivAt_illustratingPointX3_fst (p : ℝ × ℝ) :
    HasDerivAt (fun ε ↦ (illustratingPointX3 ε p).1) 1 0 := by
  have h : (fun ε ↦ (illustratingPointX3 ε p).1) = fun ε ↦ p.1 + ε := by ext ε; simp
  rw [h]; exact (hasDerivAt_id (0 : ℝ)).const_add p.1

/-- Infinitesimal state generator $\left.\frac{d\bar{u}}{d\varepsilon}\right|_{\varepsilon=0} = u$
of `illustratingPointX3`. -/
theorem hasDerivAt_illustratingPointX3_snd (p : ℝ × ℝ) :
    HasDerivAt (fun ε ↦ (illustratingPointX3 ε p).2) p.2 0 := by
  have h : (fun ε ↦ (illustratingPointX3 ε p).2) = fun ε ↦ Real.exp ε * p.2 := by ext ε; simp
  rw [h]; simpa using (Real.hasDerivAt_exp 0).mul_const p.2

/-- Trajectory action $\bar{u}(\bar{t}) = e^\varepsilon u(\bar{t} - \varepsilon)$ induced by
$X_3 = \partial_t + u \partial_u$. -/
noncomputable def illustratingGroupX3 (ε : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp ε * u (t - ε)
theorem illustratingGroupX3_def (ε : ℝ) (u : ℝ → ℝ) :
    illustratingGroupX3 ε u = fun t ↦ Real.exp ε * u (t - ε) := by rfl
@[simp, grind =] theorem illustratingGroupX3_apply (ε : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    illustratingGroupX3 ε u t = Real.exp ε * u (t - ε) := by rfl
@[simp] theorem illustratingGroupX3_zero (u : ℝ → ℝ) : illustratingGroupX3 0 u = u := by ext t; simp
theorem illustratingGroupX3_add (ε₁ ε₂ : ℝ) (u : ℝ → ℝ) :
    illustratingGroupX3 (ε₁ + ε₂) u = illustratingGroupX3 ε₂ (illustratingGroupX3 ε₁ u) := by
  ext t; simp only [illustratingGroupX3_apply, Real.exp_add]; ring_nf

/-- Evolutionary generator $\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
e^\varepsilon u(t - \varepsilon) = u(t) - \dot{u}(t)$ of $X_3 = \partial_t + u \partial_u$. -/
theorem hasDerivAt_illustratingGroupX3 {u : ℝ → ℝ} {t : ℝ} (hu : DifferentiableAt ℝ u t) :
    HasDerivAt (fun ε ↦ illustratingGroupX3 ε u t) (u t - deriv u t) 0 := by
  have hfun : (fun ε ↦ illustratingGroupX3 ε u t) = fun ε ↦ Real.exp ε * u (t - ε) := by
    ext ε; simp
  rw [hfun]
  have hsub : HasDerivAt (fun ε : ℝ ↦ t - ε) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub t
  have hu0 : HasDerivAt u (deriv u t) (t - 0) := by rw [sub_zero]; exact hu.hasDerivAt
  refine ((Real.hasDerivAt_exp 0).mul (HasDerivAt.comp (0 : ℝ) hu0 hsub)).congr_deriv ?_
  simp only [Real.exp_zero, Function.comp_apply, sub_zero]; ring

/-- Transformed delayed-time map $\bar{t}_-(\bar{t}) = t_-(\bar{t} - \varepsilon) + \varepsilon$
induced by $\bar{t} = t + \varepsilon$ under $X_3$. -/
def tMinusX3 (ε : ℝ) (tMinus : ℝ → ℝ) (t : ℝ) : ℝ := tMinus (t - ε) + ε
theorem tMinusX3_def (ε : ℝ) (tMinus : ℝ → ℝ) :
    tMinusX3 ε tMinus = fun t ↦ tMinus (t - ε) + ε := by rfl
@[simp, grind =] theorem tMinusX3_apply (ε : ℝ) (tMinus : ℝ → ℝ) (t : ℝ) :
    tMinusX3 ε tMinus t = tMinus (t - ε) + ε := by rfl
@[simp] theorem tMinusX3_zero (tMinus : ℝ → ℝ) : tMinusX3 0 tMinus = tMinus := by ext t; simp
theorem tMinusX3_add (ε₁ ε₂ : ℝ) (tMinus : ℝ → ℝ) :
    tMinusX3 (ε₁ + ε₂) tMinus = tMinusX3 ε₂ (tMinusX3 ε₁ tMinus) := by
  ext t; simp only [tMinusX3_apply]; ring_nf

/-- Invariance of the illustrating first-order DODE under `illustratingGroupX1`. -/
theorem isIllustratingFirstOrderSolution_illustratingGroupX1 {C1 C2 : ℝ} {u tMinus : ℝ → ℝ}
    (ε : ℝ) (hSol : IsIllustratingFirstOrderSolution C1 C2 u tMinus) :
    IsIllustratingFirstOrderSolution C1 C2 (illustratingGroupX1 ε u) tMinus := fun t ↦ by
  obtain ⟨hDeriv, hDelay⟩ := hSol t
  refine ⟨?_, hDelay⟩
  have hDerivShift : deriv (fun s ↦ u s + ε) t = deriv u t := deriv_add_const ε
  rw [illustratingGroupX1_def, hDerivShift, hDeriv]; ring

/-- Invariance of the illustrating first-order DODE ($C_2 \neq 0$) under `illustratingGroupX2`. -/
theorem isIllustratingFirstOrderSolution_illustratingGroupX2 {C1 C2 : ℝ} {u tMinus : ℝ → ℝ}
    (ε : ℝ) (hC2 : C2 ≠ 0) (hu : Differentiable ℝ u)
    (hSol : IsIllustratingFirstOrderSolution C1 C2 u tMinus) :
    IsIllustratingFirstOrderSolution C1 C2 (illustratingGroupX2 ε u) tMinus := fun t ↦ by
  obtain ⟨hDeriv, hDelay⟩ := hSol t
  refine ⟨?_, hDelay⟩
  have hLin : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by simpa using (hasDerivAt_id t).const_mul ε
  have hAdd : HasDerivAt (fun s : ℝ ↦ u s + ε * s) (deriv u t + ε) t := (hu t).hasDerivAt.add hLin
  rw [illustratingGroupX2_def, hAdd.deriv, hDeriv]
  have hSubNe : t - tMinus t ≠ 0 := by rw [hDelay]; exact hC2
  have hAlg : (u t + ε * t - (u (tMinus t) + ε * tMinus t)) / (t - tMinus t) =
      (u t - u (tMinus t)) / (t - tMinus t) + ε := by field_simp [hSubNe]; ring
  linarith

/-- Invariance of the illustrating first-order DODE under `illustratingGroupX3` and `tMinusX3`. -/
theorem isIllustratingFirstOrderSolution_illustratingGroupX3 {C1 C2 : ℝ} {u tMinus : ℝ → ℝ}
    (ε : ℝ) (hu : Differentiable ℝ u)
    (hSol : IsIllustratingFirstOrderSolution C1 C2 u tMinus) :
    IsIllustratingFirstOrderSolution C1 C2 (illustratingGroupX3 ε u) (tMinusX3 ε tMinus) :=
  fun t ↦ by
  obtain ⟨hDeriv, hDelay⟩ := hSol (t - ε)
  refine ⟨?_, by simp only [tMinusX3_apply]; linarith⟩
  have hComp : HasDerivAt (fun s : ℝ ↦ u (s - ε)) (deriv u (t - ε)) t :=
    (HasDerivAt.comp t (hu (t - ε)).hasDerivAt ((hasDerivAt_id t).sub_const ε)).congr_deriv
      (mul_one _)
  rw [illustratingGroupX3_def, (hComp.const_mul (Real.exp ε)).deriv, hDeriv]
  simp only [tMinusX3_apply]
  have hExp : Real.exp ε * Real.exp (t - ε) = Real.exp t := by rw [← Real.exp_add]; ring_nf
  rw [show t - (tMinus (t - ε) + ε) = t - ε - tMinus (t - ε) by ring,
    show tMinus (t - ε) + ε - ε = tMinus (t - ε) by ring]
  linear_combination C1 * hExp

/-- Invariance of the illustrating DODE under `illustratingGroupX3` with unshifted `tMinus`. -/
theorem isIllustratingFirstOrderSolution_illustratingGroupX3_same_delay {C1 C2 : ℝ}
    {u tMinus : ℝ → ℝ} (ε : ℝ) (hu : Differentiable ℝ u)
    (hSol : IsIllustratingFirstOrderSolution C1 C2 u tMinus) :
    IsIllustratingFirstOrderSolution C1 C2 (illustratingGroupX3 ε u) tMinus := by
  have hEq : tMinusX3 ε tMinus = tMinus := by
    ext t; have h1 := (hSol (t - ε)).2; have h2 := (hSol t).2; simp only [tMinusX3_apply]; linarith
  simpa only [hEq] using isIllustratingFirstOrderSolution_illustratingGroupX3 ε hu hSol

/-- The $X_3$-invariant exponential solution ansatz $u(t) = A e^t$. -/
noncomputable def illustratingAnsatz (A t : ℝ) : ℝ := A * Real.exp t
theorem illustratingAnsatz_def (A : ℝ) : illustratingAnsatz A = fun t ↦ A * Real.exp t := by rfl
@[simp, grind =] theorem illustratingAnsatz_apply (A t : ℝ) :
    illustratingAnsatz A t = A * Real.exp t := by rfl

/-- The $X_3$-invariant constant-shift delay ansatz $t_-(t) = t - B$. -/
def illustratingDelayAnsatz (B t : ℝ) : ℝ := t - B
theorem illustratingDelayAnsatz_def (B : ℝ) : illustratingDelayAnsatz B = fun t ↦ t - B := by rfl
@[simp, grind =] theorem illustratingDelayAnsatz_apply (B t : ℝ) :
    illustratingDelayAnsatz B t = t - B := by rfl

@[simp] theorem illustratingGroupX3_ansatz (ε A : ℝ) :
    illustratingGroupX3 ε (illustratingAnsatz A) = illustratingAnsatz A := by
  ext t; simp only [illustratingGroupX3_apply, illustratingAnsatz_apply]
  rw [show Real.exp ε * (A * Real.exp (t - ε)) = A * (Real.exp ε * Real.exp (t - ε)) by ring,
    ← Real.exp_add]
  ring_nf

@[simp] theorem tMinusX3_delayAnsatz (ε B : ℝ) :
    tMinusX3 ε (illustratingDelayAnsatz B) = illustratingDelayAnsatz B := by
  ext t; simp only [tMinusX3_apply, illustratingDelayAnsatz_apply]; ring

/-- For $C_2 > 0$, the denominator $C_2 - 1 + e^{-C_2}$ is strictly positive. -/
theorem pos_sub_one_add_exp_neg {C2 : ℝ} (hC2 : 0 < C2) : 0 < C2 - 1 + Real.exp (-C2) := by
  have hexp : -C2 + 1 < Real.exp (-C2) := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hC2))
  linarith

/-- Amplitude $A = \frac{C_1 C_2}{C_2 - 1 + e^{-C_2}}$ of the $X_3$-invariant solution. -/
noncomputable def illustratingCoeffA (C1 C2 : ℝ) : ℝ := (C1 * C2) / (C2 - 1 + Real.exp (-C2))
theorem illustratingCoeffA_def (C1 C2 : ℝ) :
    illustratingCoeffA C1 C2 = (C1 * C2) / (C2 - 1 + Real.exp (-C2)) := by rfl
@[simp, grind =] theorem illustratingCoeffA_apply (C1 C2 : ℝ) :
    illustratingCoeffA C1 C2 = (C1 * C2) / (C2 - 1 + Real.exp (-C2)) := by rfl

/-- For $C_2 > 0$, the $X_3$-invariant ansatz $u(t) = A e^t$, $t_-(t) = t - B$ solves the
illustrating first-order DODE iff $B = C_2$ and $A = \frac{C_1 C_2}{C_2 - 1 + e^{-C_2}}$. -/
theorem isIllustratingFirstOrderSolution_ansatz_iff {C1 C2 A B : ℝ} (hC2 : 0 < C2) :
    IsIllustratingFirstOrderSolution C1 C2 (illustratingAnsatz A) (illustratingDelayAnsatz B) ↔
      B = C2 ∧ A = illustratingCoeffA C1 C2 := by
  have hDenomNe : C2 - 1 + Real.exp (-C2) ≠ 0 := ne_of_gt (pos_sub_one_add_exp_neg hC2)
  have hC2Ne : C2 ≠ 0 := ne_of_gt hC2
  have hDeriv : ∀ A₀ t : ℝ, deriv (illustratingAnsatz A₀) t = A₀ * Real.exp t := fun A₀ t ↦ by
    rw [illustratingAnsatz_def]; exact ((Real.hasDerivAt_exp t).const_mul A₀).deriv
  constructor
  · intro hSol
    obtain ⟨hEq0, hDelay0⟩ := hSol 0
    have hB : B = C2 := by simp only [illustratingDelayAnsatz_apply] at hDelay0; linarith
    refine ⟨hB, ?_⟩
    rw [hDeriv A 0] at hEq0
    simp only [illustratingAnsatz_apply, illustratingDelayAnsatz_apply, Real.exp_zero, mul_one,
      zero_sub, sub_neg_eq_add, zero_add, hB] at hEq0
    rw [illustratingCoeffA_def]; apply (eq_div_iff hDenomNe).mpr
    have hMul := congrArg (· * C2) hEq0
    have hDiv : (A - A * Real.exp (-C2)) / C2 * C2 = A * (1 - Real.exp (-C2)) := by
      rw [div_mul_cancel₀ _ hC2Ne]; ring
    linarith
  · rintro ⟨rfl, rfl⟩ t
    refine ⟨?_, by simp only [illustratingDelayAnsatz_apply]; ring⟩
    rw [hDeriv (illustratingCoeffA C1 B) t]
    simp only [illustratingAnsatz_apply, illustratingDelayAnsatz_apply, illustratingCoeffA_apply]
    have hExpSub : Real.exp (t - B) = Real.exp t * Real.exp (-B) := by rw [← Real.exp_add]; ring_nf
    rw [show t - (t - B) = B by ring, hExpSub]; field_simp [hDenomNe, hC2Ne]; ring

/-- Explicit $X_3$-invariant particular solution of the illustrating DODE for $C_2 > 0$. -/
theorem isIllustratingFirstOrderSolution_illustratingCoeffA {C1 C2 : ℝ} (hC2 : 0 < C2) :
    IsIllustratingFirstOrderSolution C1 C2
      (illustratingAnsatz (illustratingCoeffA C1 C2)) (illustratingDelayAnsatz C2) :=
  (isIllustratingFirstOrderSolution_ansatz_iff hC2).mpr ⟨rfl, rfl⟩

/-! ### Internal Linearity Helpers for Iterated Derivatives -/

private theorem iteratedDeriv_add_of_contDiff {N k : ℕ} (hk : k ≤ N) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : ContDiff ℝ N u₁) (hu₂ : ContDiff ℝ N u₂) (x : ℝ) :
    iteratedDeriv k (u₁ + u₂) x = iteratedDeriv k u₁ x + iteratedDeriv k u₂ x :=
  iteratedDeriv_add ((hu₁.of_le (by exact_mod_cast hk)).contDiffAt)
    ((hu₂.of_le (by exact_mod_cast hk)).contDiffAt)

private theorem iteratedDeriv_smul_eq (k : ℕ) (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (c • u) x = c * iteratedDeriv k u x := by
  rw [iteratedDeriv_const_smul_field, smul_eq_mul]

private theorem iteratedDeriv_two_eq_deriv_deriv (u : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 u x = deriv (deriv u) x := by rw [iteratedDeriv_succ, iteratedDeriv_one]

/-! ### Subsection 2.2: Second-Order DODEs with One Delay -/

/-- Solution predicate for the second-order DODS
$\ddot{u}(t) = f(t, u(t), u(t_-(t)), \dot{u}(t), \dot{u}(t_-(t)))$,
$t_-(t) = g(t, u(t), u(t_-(t)), \dot{u}(t), \dot{u}(t_-(t)))$, $t_-(t) < t$ on $I$. -/
def IsSecondOrderOneDelaySolution (f g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (I : Set ℝ)
    (u tMinus : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, deriv (deriv u) t = f t (u t) (u (tMinus t)) (deriv u t) (deriv u (tMinus t)) ∧
    tMinus t = g t (u t) (u (tMinus t)) (deriv u t) (deriv u (tMinus t)) ∧ tMinus t < t
@[simp, grind =] theorem isSecondOrderOneDelaySolution_iff (f g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (I : Set ℝ) (u tMinus : ℝ → ℝ) :
    IsSecondOrderOneDelaySolution f g I u tMinus ↔ ∀ t ∈ I,
      deriv (deriv u) t = f t (u t) (u (tMinus t)) (deriv u t) (deriv u (tMinus t)) ∧
        tMinus t = g t (u t) (u (tMinus t)) (deriv u t) (deriv u (tMinus t)) ∧ tMinus t < t := by
  rfl

/-- Nondegeneracy $(\partial f / \partial u_-)^2 + (\partial f / \partial \dot{u}_-)^2 \not\equiv 0$
for $f(t, u, u_-, \dot{u}, \dot{u}_-)$. -/
def IsNondegenerateSecondOrderDelayRHS (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ t u um du dum : ℝ,
    (deriv (fun s ↦ f t u s du dum) um) ^ 2 + (deriv (fun s ↦ f t u um du s) dum) ^ 2 ≠ 0
@[simp, grind =] theorem isNondegenerateSecondOrderDelayRHS_iff (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsNondegenerateSecondOrderDelayRHS f ↔ ∃ t u um du dum : ℝ,
      (deriv (fun s ↦ f t u s du dum) um) ^ 2 + (deriv (fun s ↦ f t u um du s) dum) ^ 2 ≠ 0 := by
  rfl

/-- Second-order delay nondegeneracy holds iff $\partial f / \partial u_-$ or
$\partial f / \partial \dot{u}_-$ is nonzero at some jet point. -/
theorem isNondegenerateSecondOrderDelayRHS_iff_or (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsNondegenerateSecondOrderDelayRHS f ↔
      ∃ t u um du dum : ℝ,
        deriv (fun s ↦ f t u s du dum) um ≠ 0 ∨ deriv (fun s ↦ f t u um du s) dum ≠ 0 := by
  simp only [isNondegenerateSecondOrderDelayRHS_iff]
  refine exists_congr fun t ↦ exists_congr fun u ↦ exists_congr fun um ↦
    exists_congr fun du ↦ exists_congr fun dum ↦ ⟨fun hne ↦ ?_, ?_⟩
  · by_contra h; push Not at h; exact hne (by rw [h.1, h.2]; norm_num)
  · rintro (h1 | h2)
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2))

/-- Non-constancy $g(t, u, u_-, \dot{u}, \dot{u}_-) \not\equiv \mathrm{const}$ for $g$. -/
def IsNonconstantSecondOrderDelayMap (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ t₁ u₁ um₁ du₁ dum₁ t₂ u₂ um₂ du₂ dum₂ : ℝ, g t₁ u₁ um₁ du₁ dum₁ ≠ g t₂ u₂ um₂ du₂ dum₂
@[simp, grind =] theorem isNonconstantSecondOrderDelayMap_iff (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsNonconstantSecondOrderDelayMap g ↔ ∃ t₁ u₁ um₁ du₁ dum₁ t₂ u₂ um₂ du₂ dum₂ : ℝ,
      g t₁ u₁ um₁ du₁ dum₁ ≠ g t₂ u₂ um₂ du₂ dum₂ := by rfl

/-- Delay magnitude $\tilde{g} = t - g(t, u, u_-, \dot{u}, \dot{u}_-)$ for a second-order DODS. -/
def secondOrderDelayDelta (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t u uMinus du duMinus : ℝ) : ℝ :=
  t - g t u uMinus du duMinus
theorem secondOrderDelayDelta_def (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    secondOrderDelayDelta g = fun t u um du dum ↦ t - g t u um du dum := by rfl
@[simp, grind =] theorem secondOrderDelayDelta_apply (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t u uMinus du duMinus : ℝ) :
    secondOrderDelayDelta g t u uMinus du duMinus = t - g t u uMinus du duMinus := by rfl

theorem sub_tMinus_eq_secondOrderDelayDelta_iff (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u tMinus : ℝ → ℝ) (t : ℝ) :
    t - tMinus t =
        secondOrderDelayDelta g t (u t) (u (tMinus t)) (deriv u t) (deriv u (tMinus t)) ↔
      tMinus t = g t (u t) (u (tMinus t)) (deriv u t) (deriv u (tMinus t)) := by
  simp only [secondOrderDelayDelta_apply]; constructor <;> intro h <;> linarith

@[grind =] theorem secondOrderDelayDelta_pos_iff (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t u uMinus du duMinus : ℝ) :
    0 < secondOrderDelayDelta g t u uMinus du duMinus ↔ g t u uMinus du duMinus < t := by
  simp only [secondOrderDelayDelta_apply, sub_pos]

/-- Linear inhomogeneous second-order DODE with solution-independent delay $t_-(t) = g(t) < t$:
$\ddot{u}(t) = a_0(t) u(t) + a_1(t) \dot{u}(t) + b_0(t) u(g(t)) + b_1(t) \dot{u}(g(t)) + h(t)$. -/
def IsLinearSecondOrderOneDelaySolution (a0 a1 b0 b1 h g : ℝ → ℝ) (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, deriv (deriv u) t =
    a0 t * u t + a1 t * deriv u t + b0 t * u (g t) + b1 t * deriv u (g t) + h t ∧ g t < t
@[simp, grind =] theorem isLinearSecondOrderOneDelaySolution_iff (a0 a1 b0 b1 h g : ℝ → ℝ)
    (I : Set ℝ) (u : ℝ → ℝ) : IsLinearSecondOrderOneDelaySolution a0 a1 b0 b1 h g I u ↔ ∀ t ∈ I,
      deriv (deriv u) t =
        a0 t * u t + a1 t * deriv u t + b0 t * u (g t) + b1 t * deriv u (g t) + h t ∧ g t < t := by
  rfl

/-- Linear homogeneous second-order DODE with solution-independent delay $t_-(t) = g(t) < t$. -/
def IsLinearHomogeneousSecondOrderOneDelaySolution (a0 a1 b0 b1 g : ℝ → ℝ) (I : Set ℝ)
    (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, deriv (deriv u) t =
    a0 t * u t + a1 t * deriv u t + b0 t * u (g t) + b1 t * deriv u (g t) ∧ g t < t
@[simp, grind =] theorem isLinearHomogeneousSecondOrderOneDelaySolution_iff (a0 a1 b0 b1 g : ℝ → ℝ)
    (I : Set ℝ) (u : ℝ → ℝ) :
    IsLinearHomogeneousSecondOrderOneDelaySolution a0 a1 b0 b1 g I u ↔ ∀ t ∈ I,
      deriv (deriv u) t =
        a0 t * u t + a1 t * deriv u t + b0 t * u (g t) + b1 t * deriv u (g t) ∧ g t < t := by rfl

theorem isLinearSecondOrderOneDelaySolution_iff_isSecondOrderOneDelaySolution
    (a0 a1 b0 b1 h g : ℝ → ℝ) (I : Set ℝ) (u : ℝ → ℝ) :
    IsLinearSecondOrderOneDelaySolution a0 a1 b0 b1 h g I u ↔
      IsSecondOrderOneDelaySolution
        (fun t u um du dum ↦ a0 t * u + a1 t * du + b0 t * um + b1 t * dum + h t)
        (fun t _ _ _ _ ↦ g t) I u g := by
  simp [isLinearSecondOrderOneDelaySolution_iff, isSecondOrderOneDelaySolution_iff]

/-- The $C^2$ solutions of a linear homogeneous second-order DODE with solution-independent delay
$g(t) < t$ on $I$ form a `Submodule ℝ (ℝ → ℝ)`. -/
def linearHomogeneousSecondOrderSubmodule (a0 a1 b0 b1 g : ℝ → ℝ) (I : Set ℝ)
    (hg : ∀ t ∈ I, g t < t) : Submodule ℝ (ℝ → ℝ) where
  carrier :=
    {u : ℝ → ℝ | ContDiff ℝ 2 u ∧ IsLinearHomogeneousSecondOrderOneDelaySolution a0 a1 b0 b1 g I u}
  zero_mem' := ⟨contDiff_const, fun t ht ↦ ⟨by simp, hg t ht⟩⟩
  add_mem' := by
    rintro u₁ u₂ ⟨hu₁, hSol₁⟩ ⟨hu₂, hSol₂⟩
    refine ⟨hu₁.add hu₂, fun t ht ↦ ⟨?_, (hSol₁ t ht).2⟩⟩
    have hd2 := iteratedDeriv_add_of_contDiff (N := 2) (k := 2) le_rfl hu₁ hu₂ t
    have hd1 := iteratedDeriv_add_of_contDiff (N := 2) (k := 1) (by decide) hu₁ hu₂ t
    have hd1g := iteratedDeriv_add_of_contDiff (N := 2) (k := 1) (by decide) hu₁ hu₂ (g t)
    simp only [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_one] at hd2 hd1 hd1g
    rw [hd2, (hSol₁ t ht).1, (hSol₂ t ht).1, hd1, hd1g]; simp only [Pi.add_apply]; ring
  smul_mem' := by
    rintro c u ⟨hu, hSol⟩
    refine ⟨hu.const_smul c, fun t ht ↦ ⟨?_, (hSol t ht).2⟩⟩
    have hd2 := iteratedDeriv_smul_eq 2 c u t
    have hd1 := iteratedDeriv_smul_eq 1 c u t
    have hd1g := iteratedDeriv_smul_eq 1 c u (g t)
    simp only [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_one] at hd2 hd1 hd1g
    rw [hd2, (hSol t ht).1, hd1, hd1g]; simp only [Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem mem_linearHomogeneousSecondOrderSubmodule_iff (a0 a1 b0 b1 g : ℝ → ℝ) (I : Set ℝ)
    (hg : ∀ t ∈ I, g t < t) (u : ℝ → ℝ) :
    u ∈ linearHomogeneousSecondOrderSubmodule a0 a1 b0 b1 g I hg ↔
      ContDiff ℝ 2 u ∧ IsLinearHomogeneousSecondOrderOneDelaySolution a0 a1 b0 b1 g I u := by rfl

/-- Superposition symmetry for linear second-order DODEs with solution-independent delay. -/
theorem isLinearSecondOrderOneDelaySolution_add_smul_homogeneous
    {a0 a1 b0 b1 h g : ℝ → ℝ} {I : Set ℝ} {u up : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hup : ContDiff ℝ 2 up)
    (hSol : IsLinearSecondOrderOneDelaySolution a0 a1 b0 b1 h g I u)
    (hHom : IsLinearHomogeneousSecondOrderOneDelaySolution a0 a1 b0 b1 g I up) (ε : ℝ) :
    IsLinearSecondOrderOneDelaySolution a0 a1 b0 b1 h g I (u + ε • up) := fun t ht ↦ by
  refine ⟨?_, (hSol t ht).2⟩
  have hε : ContDiff ℝ 2 (ε • up) := hup.const_smul ε
  have hd2 : deriv (deriv (u + ε • up)) t = deriv (deriv u) t + ε * deriv (deriv up) t := by
    have hadd := iteratedDeriv_add_of_contDiff (N := 2) (k := 2) le_rfl hu hε t
    have hsm := iteratedDeriv_smul_eq 2 ε up t
    simp only [iteratedDeriv_two_eq_deriv_deriv] at hadd hsm; rw [hadd, hsm]
  have hd1 : ∀ x : ℝ, deriv (u + ε • up) x = deriv u x + ε * deriv up x := fun x ↦ by
    have hadd := iteratedDeriv_add_of_contDiff (N := 2) (k := 1) (by decide) hu hε x
    have hsm := iteratedDeriv_smul_eq 1 ε up x
    simp only [iteratedDeriv_one] at hadd hsm; rw [hadd, hsm]
  rw [hd2, (hSol t ht).1, (hHom t ht).1, hd1 t, hd1 (g t)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ### Subsection 2.3: Higher-Order ($N$-th Order) DODEs with One Delay -/

/-- Jet vector $(u(t), \dot{u}(t), \dots, u^{(N-1)}(t)) \in (\mathrm{Fin}\,N \to \mathbb{R})$ at
time $t$. -/
noncomputable def jetUpToOrder (N : ℕ) (u : ℝ → ℝ) (t : ℝ) : Fin N → ℝ :=
  fun k ↦ iteratedDeriv k.val u t
theorem jetUpToOrder_def (N : ℕ) (u : ℝ → ℝ) (t : ℝ) :
    jetUpToOrder N u t = fun k ↦ iteratedDeriv k.val u t := by rfl
@[simp, grind =] theorem jetUpToOrder_apply (N : ℕ) (u : ℝ → ℝ) (t : ℝ) (k : Fin N) :
    jetUpToOrder N u t k = iteratedDeriv k.val u t := by rfl

/-- Solution predicate for the $N$-th order DODS
$u^{(N)}(t) = f(t, (u^{(k)}(t))_{k < N}, (u^{(k)}(t_-(t)))_{k < N})$,
$t_-(t) = g(t, (u^{(k)}(t))_{k < N}, (u^{(k)}(t_-(t)))_{k < N})$, $t_-(t) < t$ on $I$. -/
def IsNthOrderOneDelaySolution (N : ℕ) (f g : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (I : Set ℝ) (u tMinus : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, iteratedDeriv N u t = f t (jetUpToOrder N u t) (jetUpToOrder N u (tMinus t)) ∧
    tMinus t = g t (jetUpToOrder N u t) (jetUpToOrder N u (tMinus t)) ∧ tMinus t < t
@[simp, grind =] theorem isNthOrderOneDelaySolution_iff (N : ℕ)
    (f g : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (I : Set ℝ) (u tMinus : ℝ → ℝ) :
    IsNthOrderOneDelaySolution N f g I u tMinus ↔ ∀ t ∈ I,
      iteratedDeriv N u t = f t (jetUpToOrder N u t) (jetUpToOrder N u (tMinus t)) ∧
        tMinus t = g t (jetUpToOrder N u t) (jetUpToOrder N u (tMinus t)) ∧ tMinus t < t := by rfl

/-- Nondegeneracy condition $\sum_{k=0}^{N-1} (\partial f / \partial u_-^{(k)})^2 \not\equiv 0$
for an $N$-th order one-delay right-hand side $f$. -/
def IsNondegenerateNthOrderDelayRHS (N : ℕ) (f : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) : Prop :=
  ∃ (t : ℝ) (uJet uMinusJet : Fin N → ℝ),
    ∑ k : Fin N, (deriv (fun s ↦ f t uJet (Function.update uMinusJet k s)) (uMinusJet k)) ^ 2 ≠ 0
@[simp, grind =] theorem isNondegenerateNthOrderDelayRHS_iff (N : ℕ)
    (f : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) : IsNondegenerateNthOrderDelayRHS N f ↔
      ∃ (t : ℝ) (uJet uMinusJet : Fin N → ℝ), ∑ k : Fin N,
        (deriv (fun s ↦ f t uJet (Function.update uMinusJet k s)) (uMinusJet k)) ^ 2 ≠ 0 := by rfl

/-- $N$-th order delay nondegeneracy holds iff some retarded partial derivative
$\partial f / \partial u_-^{(k)}$ ($k < N$) is nonzero. -/
theorem isNondegenerateNthOrderDelayRHS_iff_exists (N : ℕ)
    (f : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) :
    IsNondegenerateNthOrderDelayRHS N f ↔
      ∃ (t : ℝ) (uJet uMinusJet : Fin N → ℝ) (k : Fin N),
        deriv (fun s ↦ f t uJet (Function.update uMinusJet k s)) (uMinusJet k) ≠ 0 := by
  simp only [isNondegenerateNthOrderDelayRHS_iff]
  refine ⟨fun ⟨t, uJ, umJ, hsum⟩ ↦ ?_, fun ⟨t, uJ, umJ, k, hk⟩ ↦ ⟨t, uJ, umJ, ne_of_gt ?_⟩⟩
  · obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact ⟨t, uJ, umJ, k, fun h0 ↦ hk (by rw [h0]; norm_num)⟩
  · have hpos := sq_pos_of_ne_zero hk
    have hle := Finset.single_le_sum
      (f := fun j : Fin N ↦ (deriv (fun s ↦ f t uJ (Function.update umJ j s)) (umJ j)) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
    linarith

/-- Non-constancy condition $g \not\equiv \mathrm{const}$ for an $N$-th order delay map $g$. -/
def IsNonconstantNthOrderDelayMap (N : ℕ) (g : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) : Prop :=
  ∃ (t₁ : ℝ) (u₁ um₁ : Fin N → ℝ) (t₂ : ℝ) (u₂ um₂ : Fin N → ℝ), g t₁ u₁ um₁ ≠ g t₂ u₂ um₂
@[simp, grind =] theorem isNonconstantNthOrderDelayMap_iff (N : ℕ)
    (g : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) : IsNonconstantNthOrderDelayMap N g ↔
      ∃ (t₁ : ℝ) (u₁ um₁ : Fin N → ℝ) (t₂ : ℝ) (u₂ um₂ : Fin N → ℝ),
        g t₁ u₁ um₁ ≠ g t₂ u₂ um₂ := by rfl

/-- Consistency of `IsNthOrderOneDelaySolution` at $N = 1$ with `IsFirstOrderOneDelaySolution`. -/
theorem isNthOrderOneDelaySolution_one_iff (f g : ℝ → ℝ → ℝ → ℝ) (I : Set ℝ)
    (u tMinus : ℝ → ℝ) :
    IsNthOrderOneDelaySolution 1
        (fun t uJ umJ ↦ f t (uJ 0) (umJ 0)) (fun t uJ umJ ↦ g t (uJ 0) (umJ 0)) I u tMinus ↔
      IsFirstOrderOneDelaySolution f g I u tMinus := by
  simp [isNthOrderOneDelaySolution_iff, isFirstOrderOneDelaySolution_iff, iteratedDeriv_one]

/-- Consistency of `IsNthOrderOneDelaySolution` at $N = 2$ with `IsSecondOrderOneDelaySolution`. -/
theorem isNthOrderOneDelaySolution_two_iff (f g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (I : Set ℝ)
    (u tMinus : ℝ → ℝ) :
    IsNthOrderOneDelaySolution 2
        (fun t uJ umJ ↦ f t (uJ 0) (umJ 0) (uJ 1) (umJ 1))
        (fun t uJ umJ ↦ g t (uJ 0) (umJ 0) (uJ 1) (umJ 1)) I u tMinus ↔
      IsSecondOrderOneDelaySolution f g I u tMinus := by
  simp [isNthOrderOneDelaySolution_iff, isSecondOrderOneDelaySolution_iff,
    iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_one]

theorem isNondegenerateNthOrderDelayRHS_one_iff (f : ℝ → ℝ → ℝ → ℝ) :
    IsNondegenerateNthOrderDelayRHS 1 (fun t uJ umJ ↦ f t (uJ 0) (umJ 0)) ↔
      IsNondegenerateFirstOrderDelayRHS f := by
  rw [isNondegenerateNthOrderDelayRHS_iff_exists, isNondegenerateFirstOrderDelayRHS_iff]
  refine ⟨?_, fun ⟨t, u, um, hne⟩ ↦ ⟨t, ![u], ![um], 0, by simpa using hne⟩⟩
  rintro ⟨t, uJ, umJ, k, hk⟩
  have hk0 : k = 0 := Subsingleton.elim k 0
  subst hk0
  exact ⟨t, uJ 0, umJ 0, by simpa using hk⟩

theorem isNondegenerateNthOrderDelayRHS_two_iff (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsNondegenerateNthOrderDelayRHS 2 (fun t uJ umJ ↦ f t (uJ 0) (umJ 0) (uJ 1) (umJ 1)) ↔
      IsNondegenerateSecondOrderDelayRHS f := by
  simp only [isNondegenerateNthOrderDelayRHS_iff, isNondegenerateSecondOrderDelayRHS_iff,
    Fin.sum_univ_two]
  constructor
  · rintro ⟨t, uJ, umJ, hne⟩
    have h0 : (fun s ↦ f t (uJ 0) (Function.update umJ 0 s 0) (uJ 1) (Function.update umJ 0 s 1)) =
        fun s ↦ f t (uJ 0) s (uJ 1) (umJ 1) := by ext s; simp
    have h1 : (fun s ↦ f t (uJ 0) (Function.update umJ 1 s 0) (uJ 1) (Function.update umJ 1 s 1)) =
        fun s ↦ f t (uJ 0) (umJ 0) (uJ 1) s := by ext s; simp
    exact ⟨t, uJ 0, umJ 0, uJ 1, umJ 1, by rwa [h0, h1] at hne⟩
  · rintro ⟨t, u, um, du, dum, hne⟩
    have h0 : (fun s ↦ f t (![u, du] 0) (Function.update ![um, dum] 0 s 0)
        (![u, du] 1) (Function.update ![um, dum] 0 s 1)) = fun s ↦ f t u s du dum := by ext s; simp
    have h1 : (fun s ↦ f t (![u, du] 0) (Function.update ![um, dum] 1 s 0)
        (![u, du] 1) (Function.update ![um, dum] 1 s 1)) = fun s ↦ f t u um du s := by ext s; simp
    exact ⟨t, ![u, du], ![um, dum], by rw [h0, h1]; simpa using hne⟩

/-- Right-hand side $\sum_{k < N} a_k(t) u^{(k)} + \sum_{k < N} b_k(t) u_-^{(k)} + h(t)$ of a
linear $N$-th order DODE. -/
def linearNthOrderDelayRHS (N : ℕ) (a b : Fin N → ℝ → ℝ) (h : ℝ → ℝ)
    (t : ℝ) (uJet uMinusJet : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, a k t * uJet k) + (∑ k : Fin N, b k t * uMinusJet k) + h t
theorem linearNthOrderDelayRHS_def (N : ℕ) (a b : Fin N → ℝ → ℝ) (h : ℝ → ℝ) :
    linearNthOrderDelayRHS N a b h = fun t uJ umJ ↦
      (∑ k : Fin N, a k t * uJ k) + (∑ k : Fin N, b k t * umJ k) + h t := by rfl
@[simp, grind =] theorem linearNthOrderDelayRHS_apply (N : ℕ) (a b : Fin N → ℝ → ℝ) (h : ℝ → ℝ)
    (t : ℝ) (uJet uMinusJet : Fin N → ℝ) : linearNthOrderDelayRHS N a b h t uJet uMinusJet =
      (∑ k : Fin N, a k t * uJet k) + (∑ k : Fin N, b k t * uMinusJet k) + h t := by rfl

/-- Linear inhomogeneous $N$-th order DODE with solution-independent delay $t_-(t) = g(t) < t$:
$u^{(N)}(t) = \sum_{k < N} a_k(t) u^{(k)}(t) + \sum_{k < N} b_k(t) u^{(k)}(g(t)) + h(t)$. -/
def IsLinearNthOrderOneDelaySolution (N : ℕ) (a b : Fin N → ℝ → ℝ) (h g : ℝ → ℝ)
    (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, iteratedDeriv N u t = (∑ k : Fin N, a k t * iteratedDeriv k.val u t) +
    (∑ k : Fin N, b k t * iteratedDeriv k.val u (g t)) + h t ∧ g t < t
@[simp, grind =] theorem isLinearNthOrderOneDelaySolution_iff (N : ℕ) (a b : Fin N → ℝ → ℝ)
    (h g : ℝ → ℝ) (I : Set ℝ) (u : ℝ → ℝ) :
    IsLinearNthOrderOneDelaySolution N a b h g I u ↔ ∀ t ∈ I,
      iteratedDeriv N u t = (∑ k : Fin N, a k t * iteratedDeriv k.val u t) +
        (∑ k : Fin N, b k t * iteratedDeriv k.val u (g t)) + h t ∧ g t < t := by rfl

/-- Linear homogeneous $N$-th order DODE with solution-independent delay $t_-(t) = g(t) < t$. -/
def IsLinearHomogeneousNthOrderOneDelaySolution (N : ℕ) (a b : Fin N → ℝ → ℝ) (g : ℝ → ℝ)
    (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, iteratedDeriv N u t = (∑ k : Fin N, a k t * iteratedDeriv k.val u t) +
    (∑ k : Fin N, b k t * iteratedDeriv k.val u (g t)) ∧ g t < t
@[simp, grind =] theorem isLinearHomogeneousNthOrderOneDelaySolution_iff (N : ℕ)
    (a b : Fin N → ℝ → ℝ) (g : ℝ → ℝ) (I : Set ℝ) (u : ℝ → ℝ) :
    IsLinearHomogeneousNthOrderOneDelaySolution N a b g I u ↔ ∀ t ∈ I,
      iteratedDeriv N u t = (∑ k : Fin N, a k t * iteratedDeriv k.val u t) +
        (∑ k : Fin N, b k t * iteratedDeriv k.val u (g t)) ∧ g t < t := by rfl

theorem isLinearNthOrderOneDelaySolution_iff_isNthOrderOneDelaySolution
    (N : ℕ) (a b : Fin N → ℝ → ℝ) (h g : ℝ → ℝ) (I : Set ℝ) (u : ℝ → ℝ) :
    IsLinearNthOrderOneDelaySolution N a b h g I u ↔
      IsNthOrderOneDelaySolution N (linearNthOrderDelayRHS N a b h) (fun t _ _ ↦ g t) I u g := by
  simp [isLinearNthOrderOneDelaySolution_iff, isNthOrderOneDelaySolution_iff]

/-- The $C^N$ solutions of a linear homogeneous $N$-th order DODE with solution-independent delay
$g(t) < t$ on $I$ form a `Submodule ℝ (ℝ → ℝ)`. -/
def linearHomogeneousNthOrderSubmodule (N : ℕ) (a b : Fin N → ℝ → ℝ) (g : ℝ → ℝ) (I : Set ℝ)
    (hg : ∀ t ∈ I, g t < t) : Submodule ℝ (ℝ → ℝ) where
  carrier :=
    {u : ℝ → ℝ | ContDiff ℝ N u ∧ IsLinearHomogeneousNthOrderOneDelaySolution N a b g I u}
  zero_mem' := ⟨contDiff_const, fun t ht ↦ ⟨by simp, hg t ht⟩⟩
  add_mem' := by
    rintro u₁ u₂ ⟨hu₁, hSol₁⟩ ⟨hu₂, hSol₂⟩
    refine ⟨hu₁.add hu₂, fun t ht ↦ ⟨?_, (hSol₁ t ht).2⟩⟩
    rw [iteratedDeriv_add_of_contDiff le_rfl hu₁ hu₂ t, (hSol₁ t ht).1, (hSol₂ t ht).1]
    have hs : ∀ (c : Fin N → ℝ → ℝ) (x : ℝ),
        (∑ k : Fin N, c k t * iteratedDeriv k.val (u₁ + u₂) x) =
          (∑ k : Fin N, c k t * iteratedDeriv k.val u₁ x) +
            ∑ k : Fin N, c k t * iteratedDeriv k.val u₂ x := fun c x ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [iteratedDeriv_add_of_contDiff (Nat.le_of_lt k.isLt) hu₁ hu₂ x, mul_add]
    rw [hs a t, hs b (g t)]; ring
  smul_mem' := by
    rintro c u ⟨hu, hSol⟩
    refine ⟨hu.const_smul c, fun t ht ↦ ⟨?_, (hSol t ht).2⟩⟩
    rw [iteratedDeriv_smul_eq N c u t, (hSol t ht).1]
    have hs : ∀ (d : Fin N → ℝ → ℝ) (x : ℝ),
        (∑ k : Fin N, d k t * iteratedDeriv k.val (c • u) x) =
          c * ∑ k : Fin N, d k t * iteratedDeriv k.val u x := fun d x ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_smul_eq k.val c u x]; ring
    rw [hs a t, hs b (g t)]; ring

@[simp] theorem mem_linearHomogeneousNthOrderSubmodule_iff (N : ℕ) (a b : Fin N → ℝ → ℝ)
    (g : ℝ → ℝ) (I : Set ℝ) (hg : ∀ t ∈ I, g t < t) (u : ℝ → ℝ) :
    u ∈ linearHomogeneousNthOrderSubmodule N a b g I hg ↔
      ContDiff ℝ N u ∧ IsLinearHomogeneousNthOrderOneDelaySolution N a b g I u := by rfl

/-- Infinite-dimensional linear superposition symmetry for $N$-th order linear DODEs with
solution-independent delay: adding $\varepsilon \cdot u_p$ for any $C^N$ homogeneous solution $u_p$
preserves solutions of the inhomogeneous equation. -/
theorem isLinearNthOrderOneDelaySolution_add_smul_homogeneous
    {N : ℕ} {a b : Fin N → ℝ → ℝ} {h g : ℝ → ℝ} {I : Set ℝ} {u up : ℝ → ℝ}
    (hu : ContDiff ℝ N u) (hup : ContDiff ℝ N up)
    (hSol : IsLinearNthOrderOneDelaySolution N a b h g I u)
    (hHom : IsLinearHomogeneousNthOrderOneDelaySolution N a b g I up) (ε : ℝ) :
    IsLinearNthOrderOneDelaySolution N a b h g I (u + ε • up) := fun t ht ↦ by
  refine ⟨?_, (hSol t ht).2⟩
  have hε : ContDiff ℝ N (ε • up) := hup.const_smul ε
  rw [iteratedDeriv_add_of_contDiff le_rfl hu hε t, iteratedDeriv_smul_eq N ε up t,
    (hSol t ht).1, (hHom t ht).1]
  have hs : ∀ (c : Fin N → ℝ → ℝ) (x : ℝ),
      (∑ k : Fin N, c k t * iteratedDeriv k.val (u + ε • up) x) =
        (∑ k : Fin N, c k t * iteratedDeriv k.val u x) +
          ε * ∑ k : Fin N, c k t * iteratedDeriv k.val up x := fun c x ↦ by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [iteratedDeriv_add_of_contDiff (Nat.le_of_lt k.isLt) hu hε x,
        iteratedDeriv_smul_eq k.val ε up x]; ring
  rw [hs a t, hs b (g t)]; ring

end Papers.arxiv_2510_25391
