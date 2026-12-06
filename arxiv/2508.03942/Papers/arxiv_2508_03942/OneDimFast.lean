module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kowalczyk, Jan Sieber, "Dynamics of
   singularly perturbed sliding flow in Filippov systems", arXiv:2508.03942,
   https://arxiv.org/abs/2508.03942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03942.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Fast Variable with Repelling Sliding: Setup, Period-1 Equations & Return Map

Formalizes Section 6.1 and the half-return travel times and Poincaré return
map of Section 6.2 of `arXiv:2508.03942` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Normalized 1D fast-variable setup (`m = 1`, `F = ℝ`, `g_y^0 = -1`, `h_y^0 = 1`)**:
   `OneDimFastData`, its slow-manifold and tangency levels `yslPlus`, `yslMinus`, `TPlus`, `TMinus`,
   and its canonical bridge `OneDimFastData.toLinearized : LinearizedSlowFast E ℝ` in the repelling
   sliding regime `S_- < T_- < T_+ < S_+`.
2. **Period-1 cycle equations & exact drift (Eqs. (64)–(73))**: equivalence of period-1
   switching conditions with Eqs. (67)–(70), exact time ratio
   `t₁ / (t₁ + t₂) = α_{rd}^0` (Eq. (71)), and exact slow drift equal to `f_{rd,s}^0`.
3. **Half-return travel times `t₁(y₀)`, `t₂(y₁)`, and return map `returnMap1D`**: existence and
   uniqueness of positive switching times via strict convexity/concavity and the Intermediate Value
   Theorem, explicit exponential formula Eq. (75), and invariance
   `MapsTo returnMap1D (Ioc TMinus yslPlus) (Ioo TPlus yslPlus)` (continued with derivative and
   stable fixed-point analysis in `Papers.arxiv_2508_03942.OneDimStableCycle`).

## Main declarations

* `Papers.arxiv_2508_03942.OneDimFastData`, `OneDimFastData.toLinearized`,
  `OneDimFastData.toLinearized_isRepellingSlidingCase`.
* `Papers.arxiv_2508_03942.OneDimFastData.IsPeriodOneCycle`,
  `OneDimFastData.isPeriodOneCycle_iff_equations`,
  `OneDimFastData.periodOne_time_ratio_eq_alphaRd`,
  `OneDimFastData.periodOne_drift_eq_frds₀`.
* `Papers.arxiv_2508_03942.OneDimFastData.phiMinus`, `OneDimFastData.phiPlus`,
  `OneDimFastData.t₁`, `OneDimFastData.y₁`, `OneDimFastData.t₂`, `OneDimFastData.y₂`,
  `OneDimFastData.returnMap1D`, `OneDimFastData.returnMap1D_eq_exp_formula`,
  `OneDimFastData.mapsTo_returnMap1D`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 6 (Eqs. (64)–(75)).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2508_03942

/-! ### 1. Normalized 1D Fast-Variable Setup (`m = 1`, `g_y^0 = -1`, `h_y^0 = 1`) -/

/-- Normalized linearized slow-fast Filippov data with one-dimensional fast variable (`F = ℝ`),
rescaled time (`g_y^0 = -1`), and unit fast switching sensitivity (`h_y^0 = 1`) in the repelling
sliding regime `y_{sl,-} < T_- < T_+ < y_{sl,+}` (`main.tex:1008–1020`, `1037`). -/
structure OneDimFastData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- Limiting positive-side slow vector field `f_+^0`. -/
  fPlus₀ : E
  /-- Limiting negative-side slow vector field `f_-^0`. -/
  fMinus₀ : E
  /-- Slow-variable fast-subsystem derivative `g_x^0 : E →L[ℝ] ℝ`. -/
  gx₀ : E →L[ℝ] ℝ
  /-- Reduced switching differential `h_{rd,x}^0 : E →L[ℝ] ℝ`. -/
  hrdx₀ : E →L[ℝ] ℝ
  /-- Repelling sliding hierarchy `y_{sl,-} < T_- < T_+ < y_{sl,+}` (`S_- < T_- < T_+ < S_+`). -/
  repelling_sliding :
    -gx₀ fMinus₀ < hrdx₀ fMinus₀ - gx₀ fMinus₀ ∧
    hrdx₀ fMinus₀ - gx₀ fMinus₀ < hrdx₀ fPlus₀ - gx₀ fPlus₀ ∧
    hrdx₀ fPlus₀ - gx₀ fPlus₀ < -gx₀ fPlus₀

namespace OneDimFastData

section Setup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positive-side slow-manifold level `y_{sl,+} = -g_x^0 f_+^0`. -/
def yslPlus (D : OneDimFastData E) : ℝ := -D.gx₀ D.fPlus₀

/-- Negative-side slow-manifold level `y_{sl,-} = -g_x^0 f_-^0`. -/
def yslMinus (D : OneDimFastData E) : ℝ := -D.gx₀ D.fMinus₀

/-- Positive-side tangency level `T_+ = h_{rd,x}^0 f_+^0 + y_{sl,+}`. -/
def TPlus (D : OneDimFastData E) : ℝ := D.hrdx₀ D.fPlus₀ + D.yslPlus

/-- Negative-side tangency level `T_- = h_{rd,x}^0 f_-^0 + y_{sl,-}`. -/
def TMinus (D : OneDimFastData E) : ℝ := D.hrdx₀ D.fMinus₀ + D.yslMinus

theorem yslPlus_def (D : OneDimFastData E) : D.yslPlus = -D.gx₀ D.fPlus₀ := by
  dsimp [yslPlus]

theorem yslMinus_def (D : OneDimFastData E) : D.yslMinus = -D.gx₀ D.fMinus₀ := by
  dsimp [yslMinus]

theorem TPlus_def (D : OneDimFastData E) : D.TPlus = D.hrdx₀ D.fPlus₀ + D.yslPlus := by
  dsimp [TPlus]

theorem TMinus_def (D : OneDimFastData E) : D.TMinus = D.hrdx₀ D.fMinus₀ + D.yslMinus := by
  dsimp [TMinus]

theorem yslMinus_lt_TMinus (D : OneDimFastData E) : D.yslMinus < D.TMinus := by
  simpa only [yslMinus, TMinus, sub_eq_add_neg] using D.repelling_sliding.1

theorem TMinus_lt_TPlus (D : OneDimFastData E) : D.TMinus < D.TPlus := by
  simpa only [yslMinus, yslPlus, TMinus, TPlus, sub_eq_add_neg] using D.repelling_sliding.2.1

theorem TPlus_lt_yslPlus (D : OneDimFastData E) : D.TPlus < D.yslPlus := by
  simpa only [yslPlus, TPlus, sub_eq_add_neg] using D.repelling_sliding.2.2

theorem yslMinus_lt_TPlus (D : OneDimFastData E) : D.yslMinus < D.TPlus :=
  D.yslMinus_lt_TMinus.trans D.TMinus_lt_TPlus

theorem TMinus_lt_yslPlus (D : OneDimFastData E) : D.TMinus < D.yslPlus :=
  D.TMinus_lt_TPlus.trans D.TPlus_lt_yslPlus

theorem yslMinus_lt_yslPlus (D : OneDimFastData E) : D.yslMinus < D.yslPlus :=
  D.yslMinus_lt_TMinus.trans D.TMinus_lt_yslPlus

theorem hrdx₀_fPlus₀_eq (D : OneDimFastData E) : D.hrdx₀ D.fPlus₀ = D.TPlus - D.yslPlus := by
  rw [TPlus_def]; ring

theorem hrdx₀_fMinus₀_eq (D : OneDimFastData E) : D.hrdx₀ D.fMinus₀ = D.TMinus - D.yslMinus := by
  rw [TMinus_def]; ring

theorem hrdx₀_fPlus₀_neg (D : OneDimFastData E) : D.hrdx₀ D.fPlus₀ < 0 := by
  linarith [D.hrdx₀_fPlus₀_eq, D.TPlus_lt_yslPlus]

theorem hrdx₀_fMinus₀_pos (D : OneDimFastData E) : 0 < D.hrdx₀ D.fMinus₀ := by
  linarith [D.hrdx₀_fMinus₀_eq, D.yslMinus_lt_TMinus]

theorem hrdx₀_sub_pos (D : OneDimFastData E) : 0 < D.hrdx₀ (D.fMinus₀ - D.fPlus₀) := by
  rw [map_sub]; linarith [D.hrdx₀_fPlus₀_neg, D.hrdx₀_fMinus₀_pos]

private lemma gyInvEquiv_neg_id_symm_apply (y : ℝ) :
    (gyInvEquiv (-(ContinuousLinearMap.id ℝ ℝ))
      ContinuousLinearMap.isHurwitzStable_neg_id).symm y = -y := by
  have h1 : (gyInvEquiv (-(ContinuousLinearMap.id ℝ ℝ))
      ContinuousLinearMap.isHurwitzStable_neg_id) (-y) = y := by
    rw [gyInvEquiv_apply]; simp
  conv_lhs => rw [← h1]
  exact (gyInvEquiv _ _).symm_apply_apply (-y)

/-- Canonical embedding of `OneDimFastData E` into `LinearizedSlowFast E ℝ` with `g_y^0 = -1`,
`h_y^0 = 1`, and `h_x^0 = h_{rd,x}^0 - g_x^0`. -/
noncomputable def toLinearized (D : OneDimFastData E) : LinearizedSlowFast E ℝ where
  fPlus₀ := D.fPlus₀
  fMinus₀ := D.fMinus₀
  gx₀ := D.gx₀
  gy₀ := -ContinuousLinearMap.id ℝ ℝ
  hx₀ := D.hrdx₀ - D.gx₀
  hy₀ := ContinuousLinearMap.id ℝ ℝ
  gy₀_hurwitz := ContinuousLinearMap.isHurwitzStable_neg_id
  reduced_sliding := by
    rw [ODE.isFilippovAttracting_iff]
    have hmap : ∀ x : E,
        ((D.hrdx₀ - D.gx₀) - (ContinuousLinearMap.id ℝ ℝ).comp
          ((gyInvEquiv (-(ContinuousLinearMap.id ℝ ℝ))
            ContinuousLinearMap.isHurwitzStable_neg_id).symm.toContinuousLinearMap.comp
            D.gx₀)).toLinearMap x = D.hrdx₀ x := fun x ↦ by
      simp [gyInvEquiv_neg_id_symm_apply]
    rw [hmap, hmap]
    exact ⟨D.hrdx₀_fPlus₀_neg, D.hrdx₀_fMinus₀_pos⟩

@[simp]
theorem toLinearized_gyInv (D : OneDimFastData E) (y : ℝ) : D.toLinearized.gyInv y = -y := by
  have h : D.toLinearized.gy₀ (-y) = y := by
    change (-(ContinuousLinearMap.id ℝ ℝ)) (-y) = y
    simp
  conv_lhs => rw [← h]
  exact LinearizedSlowFast.gyInv_gy₀ D.toLinearized (-y)

@[simp]
theorem toLinearized_hrdx₀ (D : OneDimFastData E) : D.toLinearized.hrdx₀ = D.hrdx₀ := by
  ext x
  rw [LinearizedSlowFast.hrdx₀_apply, toLinearized_gyInv]
  change (D.hrdx₀ - D.gx₀) x - (ContinuousLinearMap.id ℝ ℝ) (-D.gx₀ x) = D.hrdx₀ x
  simp

@[simp]
theorem toLinearized_yslPlus (D : OneDimFastData E) : D.toLinearized.yslPlus = D.yslPlus := by
  rw [LinearizedSlowFast.yslPlus_def, toLinearized_gyInv]
  change -D.gx₀ D.fPlus₀ = D.yslPlus
  rw [yslPlus_def]

@[simp]
theorem toLinearized_yslMinus (D : OneDimFastData E) : D.toLinearized.yslMinus = D.yslMinus := by
  rw [LinearizedSlowFast.yslMinus_def, toLinearized_gyInv]
  change -D.gx₀ D.fMinus₀ = D.yslMinus
  rw [yslMinus_def]

@[simp]
theorem toLinearized_TPlus (D : OneDimFastData E) : D.toLinearized.TPlus = D.TPlus := by
  rw [LinearizedSlowFast.TPlus_def]
  change (D.hrdx₀ - D.gx₀) D.fPlus₀ = D.TPlus
  simp [TPlus_def, yslPlus_def, sub_eq_add_neg]

@[simp]
theorem toLinearized_TMinus (D : OneDimFastData E) : D.toLinearized.TMinus = D.TMinus := by
  rw [LinearizedSlowFast.TMinus_def]
  change (D.hrdx₀ - D.gx₀) D.fMinus₀ = D.TMinus
  simp [TMinus_def, yslMinus_def, sub_eq_add_neg]

@[simp]
theorem toLinearized_SPlus (D : OneDimFastData E) : D.toLinearized.SPlus = D.yslPlus := by
  rw [LinearizedSlowFast.SPlus_def, toLinearized_yslPlus]
  change (ContinuousLinearMap.id ℝ ℝ) D.yslPlus = D.yslPlus
  simp

@[simp]
theorem toLinearized_SMinus (D : OneDimFastData E) : D.toLinearized.SMinus = D.yslMinus := by
  rw [LinearizedSlowFast.SMinus_def, toLinearized_yslMinus]
  change (ContinuousLinearMap.id ℝ ℝ) D.yslMinus = D.yslMinus
  simp

theorem toLinearized_isRepellingSlidingCase (D : OneDimFastData E) :
    D.toLinearized.IsRepellingSlidingCase := by
  rw [LinearizedSlowFast.isRepellingSlidingCase_def, toLinearized_SMinus, toLinearized_TMinus,
    toLinearized_TPlus, toLinearized_SPlus]
  exact ⟨D.yslMinus_lt_TMinus, D.TMinus_lt_TPlus, D.TPlus_lt_yslPlus⟩

theorem toLinearized_switchFun (D : OneDimFastData E) (x : E) (y : ℝ) :
    D.toLinearized.switchFun x y = D.hrdx₀ x + y := by
  rw [LinearizedSlowFast.switchFun_apply, toLinearized_hrdx₀, toLinearized_gyInv]
  change D.hrdx₀ x - (ContinuousLinearMap.id ℝ ℝ) (-y) = D.hrdx₀ x + y
  simp [sub_neg_eq_add]

@[simp]
theorem toLinearized_flowYPlus (D : OneDimFastData E) (t y : ℝ) :
    D.toLinearized.flowYPlus t y = D.yslPlus + Real.exp (-t) * (y - D.yslPlus) := by
  let f : ℝ → ℝ := fun s ↦
    (D.toLinearized.flowYPlus s y - (D.yslPlus + Real.exp (-s) * (y - D.yslPlus))) * Real.exp s
  have hderiv : ∀ s : ℝ, deriv f s = 0 := fun s ↦ by
    have hf1 : HasDerivAt (fun r ↦ D.toLinearized.flowYPlus r y)
        (-(D.toLinearized.flowYPlus s y) + D.yslPlus) s := by
      simpa [toLinearized, yslPlus_def, sub_eq_add_neg] using
        D.toLinearized.hasDerivAt_flowYPlus y s
    have hf2 : HasDerivAt (fun r ↦ D.yslPlus + Real.exp (-r) * (y - D.yslPlus))
        (-Real.exp (-s) * (y - D.yslPlus)) s := by
      simpa using (((hasDerivAt_neg s).exp.mul_const (y - D.yslPlus)).const_add D.yslPlus)
    exact ((hf1.sub hf2).mul (Real.hasDerivAt_exp s)).congr_deriv
      (by simp only [Pi.sub_apply]; ring) |>.deriv
  have hconst : f t = f 0 := is_const_of_deriv_eq_zero (fun s ↦ by
    have hf1 : DifferentiableAt ℝ (fun r ↦ D.toLinearized.flowYPlus r y) s :=
      (D.toLinearized.hasDerivAt_flowYPlus y s).differentiableAt
    have hf2 : DifferentiableAt ℝ (fun r ↦ D.yslPlus + Real.exp (-r) * (y - D.yslPlus)) s := by
      fun_prop
    exact (hf1.sub hf2).mul (Real.differentiable_exp s)) hderiv t 0
  have hf0 : f 0 = 0 := by
    simp [f, LinearizedSlowFast.flowYPlus_zero]
  rw [hf0] at hconst
  have hexp_ne : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have hdiff0 : D.toLinearized.flowYPlus t y - (D.yslPlus + Real.exp (-t) * (y - D.yslPlus)) = 0 :=
    (mul_eq_zero.mp hconst).resolve_right hexp_ne
  linarith

@[simp]
theorem toLinearized_flowYMinus (D : OneDimFastData E) (t y : ℝ) :
    D.toLinearized.flowYMinus t y = D.yslMinus + Real.exp (-t) * (y - D.yslMinus) := by
  let f : ℝ → ℝ := fun s ↦
    (D.toLinearized.flowYMinus s y - (D.yslMinus + Real.exp (-s) * (y - D.yslMinus))) * Real.exp s
  have hderiv : ∀ s : ℝ, deriv f s = 0 := fun s ↦ by
    have hf1 : HasDerivAt (fun r ↦ D.toLinearized.flowYMinus r y)
        (-(D.toLinearized.flowYMinus s y) + D.yslMinus) s := by
      simpa [toLinearized, yslMinus_def, sub_eq_add_neg] using
        D.toLinearized.hasDerivAt_flowYMinus y s
    have hf2 : HasDerivAt (fun r ↦ D.yslMinus + Real.exp (-r) * (y - D.yslMinus))
        (-Real.exp (-s) * (y - D.yslMinus)) s := by
      simpa using (((hasDerivAt_neg s).exp.mul_const (y - D.yslMinus)).const_add D.yslMinus)
    exact ((hf1.sub hf2).mul (Real.hasDerivAt_exp s)).congr_deriv
      (by simp only [Pi.sub_apply]; ring) |>.deriv
  have hconst : f t = f 0 := is_const_of_deriv_eq_zero (fun s ↦ by
    have hf1 : DifferentiableAt ℝ (fun r ↦ D.toLinearized.flowYMinus r y) s :=
      (D.toLinearized.hasDerivAt_flowYMinus y s).differentiableAt
    have hf2 : DifferentiableAt ℝ (fun r ↦ D.yslMinus + Real.exp (-r) * (y - D.yslMinus)) s := by
      fun_prop
    exact (hf1.sub hf2).mul (Real.differentiable_exp s)) hderiv t 0
  have hf0 : f 0 = 0 := by
    simp [f, LinearizedSlowFast.flowYMinus_zero]
  rw [hf0] at hconst
  have hexp_ne : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have hdiff0 :
      D.toLinearized.flowYMinus t y - (D.yslMinus + Real.exp (-t) * (y - D.yslMinus)) = 0 :=
    (mul_eq_zero.mp hconst).resolve_right hexp_ne
  linarith

@[simp]
theorem toLinearized_flowXPlus (D : OneDimFastData E) (t : ℝ) (x : E) :
    D.toLinearized.flowXPlus t x = x + t • D.fPlus₀ := by
  let f : ℝ → E := fun s ↦ D.toLinearized.flowXPlus s x - (x + s • D.fPlus₀)
  have hderiv : ∀ s : ℝ, deriv f s = 0 := fun s ↦ by
    have hf1 : HasDerivAt (fun r ↦ D.toLinearized.flowXPlus r x) D.fPlus₀ s :=
      D.toLinearized.hasDerivAt_flowXPlus x s
    have hf2 : HasDerivAt (fun r ↦ x + r • D.fPlus₀) D.fPlus₀ s := by
      simpa using ((hasDerivAt_id s).smul_const D.fPlus₀).const_add x
    exact (hf1.sub hf2).congr_deriv (sub_self D.fPlus₀) |>.deriv
  have hconst : f t = f 0 := is_const_of_deriv_eq_zero (fun s ↦ by
    have hf1 : DifferentiableAt ℝ (fun r ↦ D.toLinearized.flowXPlus r x) s :=
      (D.toLinearized.hasDerivAt_flowXPlus x s).differentiableAt
    have hf2 : DifferentiableAt ℝ (fun r ↦ x + r • D.fPlus₀) s := by fun_prop
    exact hf1.sub hf2) hderiv t 0
  have hf0 : f 0 = 0 := by simp [f, LinearizedSlowFast.flowXPlus_zero]
  rw [hf0] at hconst
  exact sub_eq_zero.mp hconst

@[simp]
theorem toLinearized_flowXMinus (D : OneDimFastData E) (t : ℝ) (x : E) :
    D.toLinearized.flowXMinus t x = x + t • D.fMinus₀ := by
  let f : ℝ → E := fun s ↦ D.toLinearized.flowXMinus s x - (x + s • D.fMinus₀)
  have hderiv : ∀ s : ℝ, deriv f s = 0 := fun s ↦ by
    have hf1 : HasDerivAt (fun r ↦ D.toLinearized.flowXMinus r x) D.fMinus₀ s :=
      D.toLinearized.hasDerivAt_flowXMinus x s
    have hf2 : HasDerivAt (fun r ↦ x + r • D.fMinus₀) D.fMinus₀ s := by
      simpa using ((hasDerivAt_id s).smul_const D.fMinus₀).const_add x
    exact (hf1.sub hf2).congr_deriv (sub_self D.fMinus₀) |>.deriv
  have hconst : f t = f 0 := is_const_of_deriv_eq_zero (fun s ↦ by
    have hf1 : DifferentiableAt ℝ (fun r ↦ D.toLinearized.flowXMinus r x) s :=
      (D.toLinearized.hasDerivAt_flowXMinus x s).differentiableAt
    have hf2 : DifferentiableAt ℝ (fun r ↦ x + r • D.fMinus₀) s := by fun_prop
    exact hf1.sub hf2) hderiv t 0
  have hf0 : f 0 = 0 := by simp [f, LinearizedSlowFast.flowXMinus_zero]
  rw [hf0] at hconst
  exact sub_eq_zero.mp hconst

/-! ### 2. Switching Functionals `phiMinus`, `phiPlus` and Period-1 Cycle Equations -/

/-- Switching functional along `F_-` starting from `(x₀, y₀) ∈ ℋ₀` (Eq. (72)). -/
noncomputable def phiMinus (D : OneDimFastData E) (y₀ t : ℝ) : ℝ :=
  -y₀ + (D.TMinus - D.yslMinus) * t + Real.exp (-t) * (y₀ - D.yslMinus) + D.yslMinus

/-- Switching functional along `F_+` starting from `(x₁, y₁) ∈ ℋ₀`. -/
noncomputable def phiPlus (D : OneDimFastData E) (y₁ t : ℝ) : ℝ :=
  -y₁ + (D.TPlus - D.yslPlus) * t + Real.exp (-t) * (y₁ - D.yslPlus) + D.yslPlus

theorem phiMinus_def (D : OneDimFastData E) (y₀ t : ℝ) :
    D.phiMinus y₀ t =
      -y₀ + (D.TMinus - D.yslMinus) * t + Real.exp (-t) * (y₀ - D.yslMinus) + D.yslMinus := by
  dsimp [phiMinus]

theorem phiPlus_def (D : OneDimFastData E) (y₁ t : ℝ) :
    D.phiPlus y₁ t =
      -y₁ + (D.TPlus - D.yslPlus) * t + Real.exp (-t) * (y₁ - D.yslPlus) + D.yslPlus := by
  dsimp [phiPlus]

@[simp]
theorem phiMinus_zero (D : OneDimFastData E) (y₀ : ℝ) : D.phiMinus y₀ 0 = 0 := by
  rw [phiMinus_def]; simp; ring

@[simp]
theorem phiPlus_zero (D : OneDimFastData E) (y₁ : ℝ) : D.phiPlus y₁ 0 = 0 := by
  rw [phiPlus_def]; simp; ring

@[simp]
theorem toLinearized_switchAlongMinus (D : OneDimFastData E) (t y : ℝ) :
    D.toLinearized.switchAlongMinus t y = D.phiMinus y t := by
  let f : ℝ → ℝ := fun s ↦ D.toLinearized.switchAlongMinus s y - D.phiMinus y s
  have hderiv : ∀ s : ℝ, deriv f s = 0 := fun s ↦ by
    have hf1 : HasDerivAt (fun r ↦ D.toLinearized.switchAlongMinus r y)
        (D.TMinus - (D.yslMinus + Real.exp (-s) * (y - D.yslMinus))) s := by
      have h0 := D.toLinearized.hasDerivAt_switchAlongMinus y s
      rw [toLinearized_TMinus, toLinearized_flowYMinus] at h0
      exact h0
    have hf2 : HasDerivAt (fun r ↦ D.phiMinus y r)
        ((D.TMinus - D.yslMinus) - Real.exp (-s) * (y - D.yslMinus)) s := by
      have h : HasDerivAt (fun r : ℝ ↦ -y + (D.TMinus - D.yslMinus) * r +
          Real.exp (-r) * (y - D.yslMinus) + D.yslMinus)
          ((D.TMinus - D.yslMinus) - Real.exp (-s) * (y - D.yslMinus)) s := by
        exact (((hasDerivAt_const s (-y)).add
          ((hasDerivAt_id s).const_mul (D.TMinus - D.yslMinus))).add
          ((hasDerivAt_neg s).exp.mul_const (y - D.yslMinus))).add_const D.yslMinus
          |>.congr_deriv (by ring)
      simpa [phiMinus_def] using h
    exact (hf1.sub hf2).congr_deriv (by ring) |>.deriv
  have hconst : f t = f 0 := is_const_of_deriv_eq_zero (fun s ↦ by
    have hf1 : DifferentiableAt ℝ (fun r ↦ D.toLinearized.switchAlongMinus r y) s :=
      (D.toLinearized.hasDerivAt_switchAlongMinus y s).differentiableAt
    have hf2 : DifferentiableAt ℝ (fun r ↦ D.phiMinus y r) s := by
      unfold phiMinus; fun_prop
    exact hf1.sub hf2) hderiv t 0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hconst
  linarith [show f t = D.toLinearized.switchAlongMinus t y - D.phiMinus y t from rfl]

@[simp]
theorem toLinearized_switchAlongPlus (D : OneDimFastData E) (t y : ℝ) :
    D.toLinearized.switchAlongPlus t y = D.phiPlus y t := by
  let f : ℝ → ℝ := fun s ↦ D.toLinearized.switchAlongPlus s y - D.phiPlus y s
  have hderiv : ∀ s : ℝ, deriv f s = 0 := fun s ↦ by
    have hf1 : HasDerivAt (fun r ↦ D.toLinearized.switchAlongPlus r y)
        (D.TPlus - (D.yslPlus + Real.exp (-s) * (y - D.yslPlus))) s := by
      have h0 := D.toLinearized.hasDerivAt_switchAlongPlus y s
      rw [toLinearized_TPlus, toLinearized_flowYPlus] at h0
      exact h0
    have hf2 : HasDerivAt (fun r ↦ D.phiPlus y r)
        ((D.TPlus - D.yslPlus) - Real.exp (-s) * (y - D.yslPlus)) s := by
      have h : HasDerivAt (fun r : ℝ ↦ -y + (D.TPlus - D.yslPlus) * r +
          Real.exp (-r) * (y - D.yslPlus) + D.yslPlus)
          ((D.TPlus - D.yslPlus) - Real.exp (-s) * (y - D.yslPlus)) s := by
        exact (((hasDerivAt_const s (-y)).add
          ((hasDerivAt_id s).const_mul (D.TPlus - D.yslPlus))).add
          ((hasDerivAt_neg s).exp.mul_const (y - D.yslPlus))).add_const D.yslPlus
          |>.congr_deriv (by ring)
      simpa [phiPlus_def] using h
    exact (hf1.sub hf2).congr_deriv (by ring) |>.deriv
  have hconst : f t = f 0 := is_const_of_deriv_eq_zero (fun s ↦ by
    have hf1 : DifferentiableAt ℝ (fun r ↦ D.toLinearized.switchAlongPlus r y) s :=
      (D.toLinearized.hasDerivAt_switchAlongPlus y s).differentiableAt
    have hf2 : DifferentiableAt ℝ (fun r ↦ D.phiPlus y r) s := by
      unfold phiPlus; fun_prop
    exact hf1.sub hf2) hderiv t 0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hconst
  linarith [show f t = D.toLinearized.switchAlongPlus t y - D.phiPlus y t from rfl]

/-- Period-1 switching cycle starting at `(x₀, y₀)` with positive excursion times `t₁, t₂ > 0`
along `F_-` and `F_+` (`main.tex:1011–1020`, Eqs. (64)–(66)). -/
def IsPeriodOneCycle (D : OneDimFastData E) (x₀ : E) (y₀ t₁ t₂ : ℝ) : Prop :=
  0 < t₁ ∧ 0 < t₂ ∧ D.toLinearized.switchFun x₀ y₀ = 0 ∧
  let x₁ := D.toLinearized.flowXMinus t₁ x₀
  let y₁ := D.toLinearized.flowYMinus t₁ y₀
  let x₂ := D.toLinearized.flowXPlus t₂ x₁
  let y₂ := D.toLinearized.flowYPlus t₂ y₁
  D.toLinearized.switchFun x₁ y₁ = 0 ∧ D.toLinearized.switchFun x₂ y₂ = 0 ∧
    D.hrdx₀ x₂ = D.hrdx₀ x₀ ∧ y₂ = y₀

/-- Equivalence of period-1 switching and periodicity with Eqs. (67)–(70)
for positive excursion times `t₁, t₂ > 0` (`main.tex:1021–1026`). -/
theorem isPeriodOneCycle_iff_equations (D : OneDimFastData E) (x₀ : E) (y₀ t₁ t₂ : ℝ)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    D.IsPeriodOneCycle x₀ y₀ t₁ t₂ ↔
      D.hrdx₀ x₀ + y₀ = 0 ∧
      D.phiMinus y₀ t₁ = 0 ∧
      t₁ + t₂ * (D.hrdx₀ D.fPlus₀ / D.hrdx₀ D.fMinus₀) = 0 ∧
      y₀ - D.yslPlus =
        Real.exp (-(t₁ + t₂)) * (y₀ - D.yslMinus) +
          Real.exp (-t₂) * (D.yslMinus - D.yslPlus) := by
  have hfm_ne : D.hrdx₀ D.fMinus₀ ≠ 0 := ne_of_gt D.hrdx₀_fMinus₀_pos
  have hx₂_eq : D.hrdx₀ (D.toLinearized.flowXPlus t₂ (D.toLinearized.flowXMinus t₁ x₀)) =
      D.hrdx₀ x₀ ↔ t₁ + t₂ * (D.hrdx₀ D.fPlus₀ / D.hrdx₀ D.fMinus₀) = 0 := by
    rw [toLinearized_flowXMinus, toLinearized_flowXPlus]
    simp only [map_add, map_smul, smul_eq_mul]
    constructor
    · intro h
      have hlin : t₁ * D.hrdx₀ D.fMinus₀ + t₂ * D.hrdx₀ D.fPlus₀ = 0 := by linarith
      calc
        t₁ + t₂ * (D.hrdx₀ D.fPlus₀ / D.hrdx₀ D.fMinus₀)
            = (t₁ * D.hrdx₀ D.fMinus₀ + t₂ * D.hrdx₀ D.fPlus₀) / D.hrdx₀ D.fMinus₀ := by
              field_simp
        _ = 0 := by rw [hlin, zero_div]
    · intro h
      have hlin : t₁ * D.hrdx₀ D.fMinus₀ + t₂ * D.hrdx₀ D.fPlus₀ = 0 := by
        have hmul := congrArg (· * D.hrdx₀ D.fMinus₀) h
        simp only [zero_mul] at hmul
        calc
          t₁ * D.hrdx₀ D.fMinus₀ + t₂ * D.hrdx₀ D.fPlus₀
              = (t₁ + t₂ * (D.hrdx₀ D.fPlus₀ / D.hrdx₀ D.fMinus₀)) * D.hrdx₀ D.fMinus₀ := by
                field_simp
          _ = 0 := hmul
      linarith
  have hy₂_eq : D.toLinearized.flowYPlus t₂ (D.toLinearized.flowYMinus t₁ y₀) = y₀ ↔
      y₀ - D.yslPlus =
        Real.exp (-(t₁ + t₂)) * (y₀ - D.yslMinus) +
          Real.exp (-t₂) * (D.yslMinus - D.yslPlus) := by
    rw [toLinearized_flowYPlus, toLinearized_flowYMinus]
    have hexp : Real.exp (-(t₁ + t₂)) = Real.exp (-t₂) * Real.exp (-t₁) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    constructor <;> intro h <;> linarith
  dsimp [IsPeriodOneCycle]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  · rcases h with ⟨_, _, hH0, hH1, _, hx2, hy2⟩
    have hH1' : D.phiMinus y₀ t₁ = 0 := by
      rwa [D.toLinearized.switchFun_flowMinus_eq, hH0, zero_add,
        toLinearized_switchAlongMinus] at hH1
    rw [toLinearized_switchFun] at hH0
    exact ⟨hH0, hH1', hx₂_eq.1 hx2, hy₂_eq.1 hy2⟩
  · have hH0 : D.toLinearized.switchFun x₀ y₀ = 0 := by
      rw [toLinearized_switchFun]; exact h1
    have hH1 : D.toLinearized.switchFun (D.toLinearized.flowXMinus t₁ x₀)
        (D.toLinearized.flowYMinus t₁ y₀) = 0 := by
      rw [D.toLinearized.switchFun_flowMinus_eq, hH0, zero_add, toLinearized_switchAlongMinus]
      exact h2
    have hx2 := hx₂_eq.2 h3
    have hy2 := hy₂_eq.2 h4
    have hH2 : D.toLinearized.switchFun
        (D.toLinearized.flowXPlus t₂ (D.toLinearized.flowXMinus t₁ x₀))
        (D.toLinearized.flowYPlus t₂ (D.toLinearized.flowYMinus t₁ y₀)) = 0 := by
      rw [toLinearized_switchFun, hx2, hy2]
      exact h1
    exact ⟨ht₁, ht₂, hH0, hH1, hH2, hx2, hy2⟩

/-- Exact occupation-time ratio `t₁ / (t₁ + t₂) = α_{rd}^0` (Eq. (71),
`main.tex:1031–1034`). -/
theorem periodOne_time_ratio_eq_alphaRd (D : OneDimFastData E) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hswitch : D.hrdx₀ (t₁ • D.fMinus₀ + t₂ • D.fPlus₀) = 0) :
    t₁ / (t₁ + t₂) = D.toLinearized.alphaRd := by
  have hsum_pos : 0 < t₁ + t₂ := add_pos ht₁ ht₂
  have hsum_ne : t₁ + t₂ ≠ 0 := ne_of_gt hsum_pos
  have hlin : t₁ * D.hrdx₀ D.fMinus₀ + t₂ * D.hrdx₀ D.fPlus₀ = 0 := by
    simpa only [map_add, map_smul, smul_eq_mul] using hswitch
  rw [LinearizedSlowFast.alphaRd_eq, toLinearized_hrdx₀]
  have hdiff_ne : D.hrdx₀ (D.toLinearized.fMinus₀ - D.toLinearized.fPlus₀) ≠ 0 := by
    change D.hrdx₀ (D.fMinus₀ - D.fPlus₀) ≠ 0
    exact ne_of_gt D.hrdx₀_sub_pos
  have hdiff : D.hrdx₀ (D.toLinearized.fMinus₀ - D.toLinearized.fPlus₀) =
      D.hrdx₀ D.fMinus₀ - D.hrdx₀ D.fPlus₀ := by
    change D.hrdx₀ (D.fMinus₀ - D.fPlus₀) = _
    exact map_sub _ _ _
  rw [hdiff] at hdiff_ne ⊢
  change t₁ / (t₁ + t₂) = -D.hrdx₀ D.fPlus₀ / (D.hrdx₀ D.fMinus₀ - D.hrdx₀ D.fPlus₀)
  field_simp
  linarith

/-- Exact period-1 slow drift `(t₁ f_-^0 + t₂ f_+^0) / (t₁ + t₂) = f_{rd,s}^0`
(`main.tex:1005`, `1035`). -/
theorem periodOne_drift_eq_frds₀ (D : OneDimFastData E) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hswitch : D.hrdx₀ (t₁ • D.fMinus₀ + t₂ • D.fPlus₀) = 0) :
    (t₁ + t₂)⁻¹ • (t₁ • D.fMinus₀ + t₂ • D.fPlus₀) = D.toLinearized.frds₀ := by
  have hsum_ne : t₁ + t₂ ≠ 0 := ne_of_gt (add_pos ht₁ ht₂)
  have halpha : t₁ / (t₁ + t₂) = D.toLinearized.alphaRd :=
    D.periodOne_time_ratio_eq_alphaRd ht₁ ht₂ hswitch
  have hbeta : t₂ / (t₁ + t₂) = 1 - D.toLinearized.alphaRd := by
    rw [← halpha]
    field_simp
    ring
  rw [LinearizedSlowFast.frds₀_eq, smul_add, smul_smul, smul_smul,
    ← div_eq_inv_mul, ← div_eq_inv_mul, halpha, hbeta]
  change D.toLinearized.alphaRd • D.fMinus₀ + (1 - D.toLinearized.alphaRd) • D.fPlus₀ =
    D.fPlus₀ + D.toLinearized.alphaRd • (D.fMinus₀ - D.fPlus₀)
  module

/-! ### 3. Half-Return Travel Times `t₁(y₀)`, `t₂(y₁)` and 1D Return Map `returnMap1D` -/

/-- Existence and uniqueness of the positive first-excursion switching time `t₁ > 0` for
`y₀ > T_-` (Eq. (72)). -/
theorem existsUnique_pos_phiMinus (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    ∃! t₁ : ℝ, 0 < t₁ ∧ D.phiMinus y₀ t₁ = 0 := by
  let f : ℝ → ℝ := fun t ↦ D.phiMinus y₀ t
  let f' : ℝ → ℝ := fun t ↦ (D.TMinus - D.yslMinus) - Real.exp (-t) * (y₀ - D.yslMinus)
  have hy_pos : 0 < y₀ - D.yslMinus := by linarith [D.yslMinus_lt_TMinus, hy₀]
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have h : HasDerivAt (fun r : ℝ ↦ -y₀ + (D.TMinus - D.yslMinus) * r +
        Real.exp (-r) * (y₀ - D.yslMinus) + D.yslMinus) (f' t) t :=
      (((hasDerivAt_const t (-y₀)).add
        ((hasDerivAt_id t).const_mul (D.TMinus - D.yslMinus))).add
        ((hasDerivAt_neg t).exp.mul_const (y₀ - D.yslMinus))).add_const D.yslMinus
        |>.congr_deriv (by dsimp [f']; ring)
    simpa [f, phiMinus_def] using h
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hf_deriv t).continuousAt
  have hf'_strictMono : StrictMono f' := fun a b hab ↦ by
    have hexp : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.2 (neg_lt_neg hab)
    dsimp [f']
    nlinarith
  have hf_zero : f 0 = 0 := D.phiMinus_zero y₀
  have hrolle : ∀ t > 0, f t = 0 → ∃ c ∈ Ioo 0 t, f' c = 0 := fun t ht hft ↦ by
    obtain ⟨c, hc, hfc⟩ := exists_deriv_eq_zero ht hf_cont.continuousOn (hf_zero.trans hft.symm)
    rw [(hf_deriv c).deriv] at hfc
    exact ⟨c, hc, hfc⟩
  have huniq : ∀ t₁ t₂ : ℝ, 0 < t₁ ∧ f t₁ = 0 → 0 < t₂ ∧ f t₂ = 0 → t₁ = t₂ := by
    intro t₁ t₂ ⟨ht₁, hft₁⟩ ⟨ht₂, hft₂⟩
    by_contra hne
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · obtain ⟨c₁, hc₁, hfc₁⟩ := hrolle t₁ ht₁ hft₁
      obtain ⟨c₂, hc₂, hfc₂⟩ := exists_deriv_eq_zero hlt hf_cont.continuousOn
        (hft₁.trans hft₂.symm)
      rw [(hf_deriv c₂).deriv] at hfc₂
      have hlt' : f' c₁ < f' c₂ := hf'_strictMono (hc₁.2.trans hc₂.1)
      linarith
    · exact hne rfl
    · obtain ⟨c₁, hc₁, hfc₁⟩ := hrolle t₂ ht₂ hft₂
      obtain ⟨c₂, hc₂, hfc₂⟩ := exists_deriv_eq_zero hgt hf_cont.continuousOn
        (hft₂.trans hft₁.symm)
      rw [(hf_deriv c₂).deriv] at hfc₂
      have hlt' : f' c₁ < f' c₂ := hf'_strictMono (hc₁.2.trans hc₂.1)
      linarith
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * f t) (𝓝[>] 0) (𝓝 (f' 0)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 (hf_deriv 0)).mono_left (nhdsGT_le_nhdsNE 0)
    refine h1.congr fun t ↦ ?_
    simp [slope_def_field, hf_zero, div_eq_inv_mul]
  have hf'_zero_neg : f' 0 < 0 := by
    dsimp [f']
    simp only [neg_zero, Real.exp_zero, one_mul]
    linarith
  have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * f t < 0 := hslope (Iio_mem_nhds hf'_zero_neg)
  obtain ⟨δ, hδ_neg, hδ_pos⟩ := (hev_neg.and self_mem_nhdsWithin).exists
  have hfδ : f δ < 0 := by
    have hinv : 0 < δ⁻¹ := inv_pos.2 hδ_pos
    nlinarith
  have hf_atTop : Tendsto f atTop atTop := by
    have hlin : Tendsto (fun t : ℝ ↦ -y₀ + (D.TMinus - D.yslMinus) * t) atTop atTop :=
      tendsto_const_nhds.add_atTop
        (tendsto_id.const_mul_atTop (by linarith [D.yslMinus_lt_TMinus]))
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t) * (y₀ - D.yslMinus) + D.yslMinus)
        atTop (𝓝 (0 * (y₀ - D.yslMinus) + D.yslMinus)) :=
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const _).add_const _
    simpa [f, phiMinus_def, add_assoc] using hlin.atTop_add hexp
  obtain ⟨M, hδM, hfM⟩ := ((eventually_gt_atTop δ).and (hf_atTop (eventually_gt_atTop 1))).exists
  change 1 < f M at hfM
  have h0_mem : (0 : ℝ) ∈ Icc (f δ) (f M) := ⟨le_of_lt hfδ, by linarith⟩
  obtain ⟨t₁, ht₁_mem, hft₁⟩ := intermediate_value_Icc (le_of_lt hδM) hf_cont.continuousOn h0_mem
  refine ⟨t₁, ⟨lt_of_lt_of_le hδ_pos ht₁_mem.1, hft₁⟩,
    fun t ht ↦ huniq t t₁ ht ⟨lt_of_lt_of_le hδ_pos ht₁_mem.1, hft₁⟩⟩

/-- Existence and uniqueness of the positive second-excursion switching time `t₂ > 0` for
`y₁ < T_+`. -/
theorem existsUnique_pos_phiPlus (D : OneDimFastData E) {y₁ : ℝ} (hy₁ : y₁ < D.TPlus) :
    ∃! t₂ : ℝ, 0 < t₂ ∧ D.phiPlus y₁ t₂ = 0 := by
  let f : ℝ → ℝ := fun t ↦ D.phiPlus y₁ t
  let f' : ℝ → ℝ := fun t ↦ (D.TPlus - D.yslPlus) - Real.exp (-t) * (y₁ - D.yslPlus)
  have hy_neg : y₁ - D.yslPlus < 0 := by linarith [D.TPlus_lt_yslPlus, hy₁]
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have h : HasDerivAt (fun r : ℝ ↦ -y₁ + (D.TPlus - D.yslPlus) * r +
        Real.exp (-r) * (y₁ - D.yslPlus) + D.yslPlus) (f' t) t :=
      (((hasDerivAt_const t (-y₁)).add
        ((hasDerivAt_id t).const_mul (D.TPlus - D.yslPlus))).add
        ((hasDerivAt_neg t).exp.mul_const (y₁ - D.yslPlus))).add_const D.yslPlus
        |>.congr_deriv (by dsimp [f']; ring)
    simpa [f, phiPlus_def] using h
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hf_deriv t).continuousAt
  have hf'_strictAnti : StrictAnti f' := fun a b hab ↦ by
    have hexp : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.2 (neg_lt_neg hab)
    dsimp [f']
    nlinarith
  have hf_zero : f 0 = 0 := D.phiPlus_zero y₁
  have hrolle : ∀ t > 0, f t = 0 → ∃ c ∈ Ioo 0 t, f' c = 0 := fun t ht hft ↦ by
    obtain ⟨c, hc, hfc⟩ := exists_deriv_eq_zero ht hf_cont.continuousOn (hf_zero.trans hft.symm)
    rw [(hf_deriv c).deriv] at hfc
    exact ⟨c, hc, hfc⟩
  have huniq : ∀ t₁ t₂ : ℝ, 0 < t₁ ∧ f t₁ = 0 → 0 < t₂ ∧ f t₂ = 0 → t₁ = t₂ := by
    intro t₁ t₂ ⟨ht₁, hft₁⟩ ⟨ht₂, hft₂⟩
    by_contra hne
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · obtain ⟨c₁, hc₁, hfc₁⟩ := hrolle t₁ ht₁ hft₁
      obtain ⟨c₂, hc₂, hfc₂⟩ := exists_deriv_eq_zero hlt hf_cont.continuousOn
        (hft₁.trans hft₂.symm)
      rw [(hf_deriv c₂).deriv] at hfc₂
      have hlt' : f' c₂ < f' c₁ := hf'_strictAnti (hc₁.2.trans hc₂.1)
      linarith
    · exact hne rfl
    · obtain ⟨c₁, hc₁, hfc₁⟩ := hrolle t₂ ht₂ hft₂
      obtain ⟨c₂, hc₂, hfc₂⟩ := exists_deriv_eq_zero hgt hf_cont.continuousOn
        (hft₂.trans hft₁.symm)
      rw [(hf_deriv c₂).deriv] at hfc₂
      have hlt' : f' c₂ < f' c₁ := hf'_strictAnti (hc₁.2.trans hc₂.1)
      linarith
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * f t) (𝓝[>] 0) (𝓝 (f' 0)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 (hf_deriv 0)).mono_left (nhdsGT_le_nhdsNE 0)
    refine h1.congr fun t ↦ ?_
    simp [slope_def_field, hf_zero, div_eq_inv_mul]
  have hf'_zero_pos : 0 < f' 0 := by
    dsimp [f']
    simp only [neg_zero, Real.exp_zero, one_mul]
    linarith
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ * f t := hslope (Ioi_mem_nhds hf'_zero_pos)
  obtain ⟨δ, hδ_pos', hδ_pos⟩ := (hev_pos.and self_mem_nhdsWithin).exists
  have hfδ : 0 < f δ := by
    have hinv : 0 < δ⁻¹ := inv_pos.2 hδ_pos
    nlinarith
  have hf_atBot : Tendsto f atTop atBot := by
    have hlin : Tendsto (fun t : ℝ ↦ -y₁ + (D.TPlus - D.yslPlus) * t) atTop atBot :=
      tendsto_const_nhds.add_atBot
        (tendsto_id.const_mul_atTop_of_neg (by linarith [D.TPlus_lt_yslPlus]))
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t) * (y₁ - D.yslPlus) + D.yslPlus)
        atTop (𝓝 (0 * (y₁ - D.yslPlus) + D.yslPlus)) :=
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const _).add_const _
    simpa [f, phiPlus_def, add_assoc] using hlin.atBot_add hexp
  obtain ⟨M, hδM, hfM⟩ :=
    ((eventually_gt_atTop δ).and (hf_atBot (eventually_lt_atBot (-1)))).exists
  change f M < -1 at hfM
  have h0_mem : (0 : ℝ) ∈ Icc (f M) (f δ) := ⟨by linarith, le_of_lt hfδ⟩
  obtain ⟨t₂, ht₂_mem, hft₂⟩ := intermediate_value_Icc' (le_of_lt hδM) hf_cont.continuousOn h0_mem
  refine ⟨t₂, ⟨lt_of_lt_of_le hδ_pos ht₂_mem.1, hft₂⟩,
    fun t ht ↦ huniq t t₂ ht ⟨lt_of_lt_of_le hδ_pos ht₂_mem.1, hft₂⟩⟩

/-- First-excursion travel time `t₁(y₀) > 0` for `y₀ > T_-` (`0` otherwise). -/
noncomputable def t₁ (D : OneDimFastData E) (y₀ : ℝ) : ℝ :=
  if hy₀ : D.TMinus < y₀ then Classical.choose (D.existsUnique_pos_phiMinus hy₀).exists else 0

theorem t₁_pos (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) : 0 < D.t₁ y₀ := by
  dsimp [t₁]
  rw [dite_eq_left hy₀]
  exact (Classical.choose_spec (D.existsUnique_pos_phiMinus hy₀).exists).1

theorem phiMinus_t₁_eq_zero (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    D.phiMinus y₀ (D.t₁ y₀) = 0 := by
  dsimp [t₁]
  rw [dite_eq_left hy₀]
  exact (Classical.choose_spec (D.existsUnique_pos_phiMinus hy₀).exists).2

theorem t₁_eq_of_pos_of_phiMinus_eq_zero (D : OneDimFastData E) {y₀ t : ℝ} (hy₀ : D.TMinus < y₀)
    (ht : 0 < t) (hphi : D.phiMinus y₀ t = 0) : D.t₁ y₀ = t :=
  ((D.existsUnique_pos_phiMinus hy₀).unique ⟨D.t₁_pos hy₀, D.phiMinus_t₁_eq_zero hy₀⟩
    ⟨ht, hphi⟩)

/-- Fast coordinate `y₁(y₀) = y_{sl,-} + e^{-t₁(y₀)}(y₀ - y_{sl,-})` at the first switch. -/
noncomputable def y₁ (D : OneDimFastData E) (y₀ : ℝ) : ℝ :=
  D.yslMinus + Real.exp (-D.t₁ y₀) * (y₀ - D.yslMinus)

theorem y₁_def (D : OneDimFastData E) (y₀ : ℝ) :
    D.y₁ y₀ = D.yslMinus + Real.exp (-D.t₁ y₀) * (y₀ - D.yslMinus) := by
  dsimp [y₁]

theorem y₁_mem_Ioo (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    D.y₁ y₀ ∈ Ioo D.yslMinus D.TMinus := by
  have hy_pos : 0 < y₀ - D.yslMinus := by linarith [D.yslMinus_lt_TMinus, hy₀]
  have ht₁ : 0 < D.t₁ y₀ := D.t₁_pos hy₀
  refine ⟨?_, ?_⟩
  · rw [y₁_def]
    have : 0 < Real.exp (-D.t₁ y₀) * (y₀ - D.yslMinus) := mul_pos (Real.exp_pos _) hy_pos
    linarith
  · let f : ℝ → ℝ := fun t ↦ D.phiMinus y₀ t
    let f' : ℝ → ℝ := fun t ↦ (D.TMinus - D.yslMinus) - Real.exp (-t) * (y₀ - D.yslMinus)
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
      have h : HasDerivAt (fun r : ℝ ↦ -y₀ + (D.TMinus - D.yslMinus) * r +
          Real.exp (-r) * (y₀ - D.yslMinus) + D.yslMinus) (f' t) t :=
        (((hasDerivAt_const t (-y₀)).add
          ((hasDerivAt_id t).const_mul (D.TMinus - D.yslMinus))).add
          ((hasDerivAt_neg t).exp.mul_const (y₀ - D.yslMinus))).add_const D.yslMinus
          |>.congr_deriv (by dsimp [f']; ring)
      simpa [f, phiMinus_def] using h
    have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hf_deriv t).continuousAt
    obtain ⟨c, hc, hfc⟩ := exists_deriv_eq_zero ht₁ hf_cont.continuousOn
      ((D.phiMinus_zero y₀).trans (D.phiMinus_t₁_eq_zero hy₀).symm)
    rw [(hf_deriv c).deriv] at hfc
    have hexp_lt : Real.exp (-D.t₁ y₀) < Real.exp (-c) := Real.exp_lt_exp.2 (neg_lt_neg hc.2)
    have hpos : 0 < f' (D.t₁ y₀) := by
      dsimp [f'] at hfc ⊢
      nlinarith
    rw [y₁_def]
    dsimp [f'] at hpos
    linarith

theorem y₁_lt_TPlus (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    D.y₁ y₀ < D.TPlus :=
  (D.y₁_mem_Ioo hy₀).2.trans D.TMinus_lt_TPlus

/-- Second-excursion travel time `t₂(y₁) > 0` for `y₁ < T_+` (`0` otherwise). -/
noncomputable def t₂ (D : OneDimFastData E) (y₁ : ℝ) : ℝ :=
  if hy₁ : y₁ < D.TPlus then Classical.choose (D.existsUnique_pos_phiPlus hy₁).exists else 0

theorem t₂_pos (D : OneDimFastData E) {y₁ : ℝ} (hy₁ : y₁ < D.TPlus) : 0 < D.t₂ y₁ := by
  dsimp [t₂]
  rw [dite_eq_left hy₁]
  exact (Classical.choose_spec (D.existsUnique_pos_phiPlus hy₁).exists).1

theorem phiPlus_t₂_eq_zero (D : OneDimFastData E) {y₁ : ℝ} (hy₁ : y₁ < D.TPlus) :
    D.phiPlus y₁ (D.t₂ y₁) = 0 := by
  dsimp [t₂]
  rw [dite_eq_left hy₁]
  exact (Classical.choose_spec (D.existsUnique_pos_phiPlus hy₁).exists).2

theorem t₂_eq_of_pos_of_phiPlus_eq_zero (D : OneDimFastData E) {y₁ t : ℝ} (hy₁ : y₁ < D.TPlus)
    (ht : 0 < t) (hphi : D.phiPlus y₁ t = 0) : D.t₂ y₁ = t :=
  ((D.existsUnique_pos_phiPlus hy₁).unique ⟨D.t₂_pos hy₁, D.phiPlus_t₂_eq_zero hy₁⟩
    ⟨ht, hphi⟩)

/-- Fast coordinate `y₂(y₁) = y_{sl,+} + e^{-t₂(y₁)}(y₁ - y_{sl,+})` at the second switch. -/
noncomputable def y₂ (D : OneDimFastData E) (y₁ : ℝ) : ℝ :=
  D.yslPlus + Real.exp (-D.t₂ y₁) * (y₁ - D.yslPlus)

theorem y₂_def (D : OneDimFastData E) (y₁ : ℝ) :
    D.y₂ y₁ = D.yslPlus + Real.exp (-D.t₂ y₁) * (y₁ - D.yslPlus) := by
  dsimp [y₂]

theorem y₂_mem_Ioo (D : OneDimFastData E) {y₁ : ℝ} (hy₁ : y₁ < D.TPlus) :
    D.y₂ y₁ ∈ Ioo D.TPlus D.yslPlus := by
  have hy_neg : y₁ - D.yslPlus < 0 := by linarith [D.TPlus_lt_yslPlus, hy₁]
  have ht₂ : 0 < D.t₂ y₁ := D.t₂_pos hy₁
  refine ⟨?_, ?_⟩
  · let f : ℝ → ℝ := fun t ↦ D.phiPlus y₁ t
    let f' : ℝ → ℝ := fun t ↦ (D.TPlus - D.yslPlus) - Real.exp (-t) * (y₁ - D.yslPlus)
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
      have h : HasDerivAt (fun r : ℝ ↦ -y₁ + (D.TPlus - D.yslPlus) * r +
          Real.exp (-r) * (y₁ - D.yslPlus) + D.yslPlus) (f' t) t :=
        (((hasDerivAt_const t (-y₁)).add
          ((hasDerivAt_id t).const_mul (D.TPlus - D.yslPlus))).add
          ((hasDerivAt_neg t).exp.mul_const (y₁ - D.yslPlus))).add_const D.yslPlus
          |>.congr_deriv (by dsimp [f']; ring)
      simpa [f, phiPlus_def] using h
    have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hf_deriv t).continuousAt
    obtain ⟨c, hc, hfc⟩ := exists_deriv_eq_zero ht₂ hf_cont.continuousOn
      ((D.phiPlus_zero y₁).trans (D.phiPlus_t₂_eq_zero hy₁).symm)
    rw [(hf_deriv c).deriv] at hfc
    have hexp_lt : Real.exp (-D.t₂ y₁) < Real.exp (-c) := Real.exp_lt_exp.2 (neg_lt_neg hc.2)
    have hneg : f' (D.t₂ y₁) < 0 := by
      dsimp [f'] at hfc ⊢
      nlinarith
    rw [y₂_def]
    dsimp [f'] at hneg
    linarith
  · rw [y₂_def]
    have : Real.exp (-D.t₂ y₁) * (y₁ - D.yslPlus) < 0 :=
      mul_neg_of_pos_of_neg (Real.exp_pos _) hy_neg
    linarith

/-- One-dimensional Poincaré return map `R(y₀) = y₂(y₁(y₀))` on `ℋ₀` (Eq. (75)). -/
noncomputable def returnMap1D (D : OneDimFastData E) (y₀ : ℝ) : ℝ :=
  D.y₂ (D.y₁ y₀)

theorem returnMap1D_def (D : OneDimFastData E) (y₀ : ℝ) :
    D.returnMap1D y₀ = D.y₂ (D.y₁ y₀) := by
  dsimp [returnMap1D]

/-- Explicit exponential representation of `returnMap1D` (Eq. (75),
`main.tex:1072`). -/
theorem returnMap1D_eq_exp_formula (D : OneDimFastData E) (y₀ : ℝ) :
    D.returnMap1D y₀ =
      Real.exp (-(D.t₁ y₀ + D.t₂ (D.y₁ y₀))) * (y₀ - D.yslMinus) +
        Real.exp (-D.t₂ (D.y₁ y₀)) * (D.yslMinus - D.yslPlus) + D.yslPlus := by
  have hexp : Real.exp (-(D.t₁ y₀ + D.t₂ (D.y₁ y₀))) =
      Real.exp (-D.t₂ (D.y₁ y₀)) * Real.exp (-D.t₁ y₀) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [returnMap1D_def, y₂_def, hexp, y₁_def]
  ring

theorem returnMap1D_mem_Ioo (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    D.returnMap1D y₀ ∈ Ioo D.TPlus D.yslPlus := by
  rw [returnMap1D_def]
  exact D.y₂_mem_Ioo (D.y₁_lt_TPlus hy₀)

/-- Invariance of `I₀ = (T_-, y_{sl,+}]` into `I₂ = (T_+, y_{sl,+})` under `returnMap1D`
(`main.tex:1122`). -/
theorem mapsTo_returnMap1D (D : OneDimFastData E) :
    MapsTo D.returnMap1D (Ioc D.TMinus D.yslPlus) (Ioo D.TPlus D.yslPlus) :=
  fun _ hy₀ ↦ D.returnMap1D_mem_Ioo hy₀.1

end Setup

end OneDimFastData

end Papers.arxiv_2508_03942
