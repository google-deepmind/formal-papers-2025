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

public import PaperLib.Analysis.ODE.Filippov
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Core Definitions for Singularly Perturbed Sliding Flow in Filippov Systems

Defines the nonlinear slow-fast Filippov differential equation system, its linearization at a
point `(x₀, y_c(x₀))` on the reduced switching manifold `ℋ_rd = ℋ₀ ∩ ℳ₀`, the reduced Filippov
sliding vector field `f_{rd,s}`, the characteristic tangency and slow-manifold levels `T_±, S_±`,
the coordinate-shifted truncated system in moving fast coordinates, the switching functional,
and the explicit affine flows `F_±` along with their differentiation and switching-function APIs.

## Main declarations

* `Papers.arxiv_2508_03942.gyInvEquiv`: continuous linear equivalence induced by a Hurwitz-stable
  operator on a finite-dimensional real normed space.
* `Papers.arxiv_2508_03942.LinearizedSlowFast`: leading-order linearized slow-fast Filippov data
  `(f_+^0, f_-^0, g_x^0, g_y^0, h_x^0, h_y^0)` with Hurwitz-stable `g_y^0` and reduced attracting
  sliding.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.hrdx₀`, `LinearizedSlowFast.yslPlus`,
  `LinearizedSlowFast.yslMinus`, `LinearizedSlowFast.TPlus`, `LinearizedSlowFast.TMinus`,
  `LinearizedSlowFast.SPlus`, `LinearizedSlowFast.SMinus`, `LinearizedSlowFast.alphaRd`,
  `LinearizedSlowFast.frds₀`: reduced switching functional, slow-manifold equilibrium offsets,
  characteristic scalars, Filippov weight, and reduced sliding vector field.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.switchFun`, `LinearizedSlowFast.H0`,
  `LinearizedSlowFast.HPlus`, `LinearizedSlowFast.HMinus`, `LinearizedSlowFast.H0Plus`,
  `LinearizedSlowFast.H0yPlus`, `LinearizedSlowFast.H0su`: switching functional and phase-space
  submanifolds in moving fast coordinates.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.flowXPlus`, `LinearizedSlowFast.flowXMinus`,
  `LinearizedSlowFast.flowYPlus`, `LinearizedSlowFast.flowYMinus`: explicit affine flows of the
  truncated full system and their switching-function identities.
* `Papers.arxiv_2508_03942.SlowFastFilippovSystem`: nonlinear `C^2` slow-fast Filippov ODE system
  `(f_+, f_-, g, h)` near `(x₀, y_c(x₀), 0)` together with its linearization `toLinearized`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 2
  (Eqs. (4)–(10), Assumptions 1–3) and Section 3 (Eqs. (16)–(43)).

## Formalization notes

- In `main.tex:837` (Eq. (55)), the switching function along the truncated flow is printed with
  `+ h_y^0 [g_y^0]^{-1} [e^{t g_y^0} - I][y - y_{sl,±}]`; because
  `ℋ₀ = {h_{rd,x}^0 x - h_y^0 [g_y^0]^{-1} y = 0}`, the exact sign is minus, matching the derivative
  formula Eq. (56) at `main.tex:841`.
  See `Papers/arxiv_2508_03942/README.md`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2508_03942

section HurwitzInvertible

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private lemma injective_of_isHurwitzStable {A : F →L[ℝ] F} (hA : A.IsHurwitzStable) :
    Function.Injective A := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  obtain ⟨K, α, _, hα, hdecay⟩ := hA.exists_exp_decay
  have hexp : ∀ t : ℝ, NormedSpace.exp (t • A) v = v := fun t ↦
    ContinuousLinearMap.exp_apply_of_apply_eq_zero (by simp [hv])
  have hlim : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖v‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hα) tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul K).mul_const ‖v‖
  have hle : ∀ᶠ t : ℝ in atTop, ‖v‖ ≤ K * Real.exp (-α * t) * ‖v‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    calc
      ‖v‖ = ‖NormedSpace.exp (t • A) v‖ := by rw [hexp t]
      _ ≤ ‖NormedSpace.exp (t • A)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * Real.exp (-α * t) * ‖v‖ := by gcongr; exact hdecay t ht
  exact hv0 (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle))

private lemma bijective_of_isHurwitzStable {A : F →L[ℝ] F} (hA : A.IsHurwitzStable) :
    Function.Bijective (A : F →ₗ[ℝ] F) :=
  have hinj : Function.Injective A := injective_of_isHurwitzStable hA
  ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- Every Hurwitz-stable operator `A : F →L[ℝ] F` on a finite-dimensional real normed space is
bijective and hence induces a continuous linear equivalence `F ≃L[ℝ] F`. -/
noncomputable def gyInvEquiv (A : F →L[ℝ] F) (hA : A.IsHurwitzStable) : F ≃L[ℝ] F :=
  (LinearEquiv.ofBijective (A : F →ₗ[ℝ] F)
    (bijective_of_isHurwitzStable hA)).toContinuousLinearEquiv

@[simp]
theorem gyInvEquiv_apply (A : F →L[ℝ] F) (hA : A.IsHurwitzStable) (y : F) :
    gyInvEquiv A hA y = A y :=
  LinearEquiv.ofBijective_apply (A : F →ₗ[ℝ] F) (hf := bijective_of_isHurwitzStable hA) y

@[simp]
theorem gyInvEquiv_apply_symm_apply (A : F →L[ℝ] F) (hA : A.IsHurwitzStable) (y : F) :
    A ((gyInvEquiv A hA).symm y) = y := by
  rw [← gyInvEquiv_apply A hA]
  exact (gyInvEquiv A hA).apply_symm_apply y

@[simp]
theorem gyInvEquiv_symm_apply_apply (A : F →L[ℝ] F) (hA : A.IsHurwitzStable) (y : F) :
    (gyInvEquiv A hA).symm (A y) = y := by
  rw [← gyInvEquiv_apply A hA]
  exact (gyInvEquiv A hA).symm_apply_apply y

end HurwitzInvertible

/-- Leading-order linearized data of a slow-fast Filippov system at a point `(x₀, y_c(x₀))`
on the reduced switching manifold `ℋ_rd = ℋ₀ ∩ ℳ₀`, satisfying transversal exponential stability
of `g_y^0` (Assumption 1) and attracting sliding of the reduced Filippov system (Assumption 2). -/
structure LinearizedSlowFast (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] where
  /-- Limiting positive-side slow vector field `f_+^0 = f_+(x₀, y_c(x₀), 0)`. -/
  fPlus₀ : E
  /-- Limiting negative-side slow vector field `f_-^0 = f_-(x₀, y_c(x₀), 0)`. -/
  fMinus₀ : E
  /-- Slow-variable derivative `g_x^0 = D_x g(x₀, y_c(x₀), 0)`. -/
  gx₀ : E →L[ℝ] F
  /-- Fast-variable derivative `g_y^0 = D_y g(x₀, y_c(x₀), 0)`. -/
  gy₀ : F →L[ℝ] F
  /-- Slow-variable switching differential `h_x^0 = D_x h(x₀, y_c(x₀), 0)`. -/
  hx₀ : E →L[ℝ] ℝ
  /-- Fast-variable switching differential `h_y^0 = D_y h(x₀, y_c(x₀), 0)`. -/
  hy₀ : F →L[ℝ] ℝ
  /-- Transversal exponential stability of the fast subsystem (Assumption 1). -/
  gy₀_hurwitz : gy₀.IsHurwitzStable
  /-- Attracting sliding condition `h_{rd,x}^0 f_+^0 < 0 < h_{rd,x}^0 f_-^0` (Assumption 2). -/
  reduced_sliding : ODE.IsFilippovAttracting
    (hx₀ - hy₀.comp ((gyInvEquiv gy₀ gy₀_hurwitz).symm.toContinuousLinearMap.comp gx₀)).toLinearMap
    fPlus₀ fMinus₀

namespace LinearizedSlowFast

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Continuous inverse `[g_y^0]^{-1} : F →L[ℝ] F`. -/
noncomputable def gyInv (L : LinearizedSlowFast E F) : F →L[ℝ] F :=
  (gyInvEquiv L.gy₀ L.gy₀_hurwitz).symm.toContinuousLinearMap

@[simp]
theorem gy₀_gyInv (L : LinearizedSlowFast E F) (y : F) : L.gy₀ (L.gyInv y) = y := by
  dsimp [gyInv]
  exact gyInvEquiv_apply_symm_apply L.gy₀ L.gy₀_hurwitz y

@[simp]
theorem gyInv_gy₀ (L : LinearizedSlowFast E F) (y : F) : L.gyInv (L.gy₀ y) = y := by
  dsimp [gyInv]
  exact gyInvEquiv_symm_apply_apply L.gy₀ L.gy₀_hurwitz y

/-- Reduced switching differential `h_{rd,x}^0 = h_x^0 - h_y^0 [g_y^0]^{-1} g_x^0`
(Eq. (23)). -/
noncomputable def hrdx₀ (L : LinearizedSlowFast E F) : E →L[ℝ] ℝ :=
  L.hx₀ - L.hy₀.comp (L.gyInv.comp L.gx₀)

theorem hrdx₀_def (L : LinearizedSlowFast E F) :
    L.hrdx₀ = L.hx₀ - L.hy₀.comp (L.gyInv.comp L.gx₀) := by
  dsimp [hrdx₀]

@[simp]
theorem hrdx₀_apply (L : LinearizedSlowFast E F) (x : E) :
    L.hrdx₀ x = L.hx₀ x - L.hy₀ (L.gyInv (L.gx₀ x)) := by
  dsimp [hrdx₀]; simp [sub_apply]

/-- Positive-side slow-manifold offset `y_{sl,+} = [g_y^0]^{-1} g_x^0 f_+^0`
(Eq. (38)). -/
noncomputable def yslPlus (L : LinearizedSlowFast E F) : F :=
  L.gyInv (L.gx₀ L.fPlus₀)

/-- Negative-side slow-manifold offset `y_{sl,-} = [g_y^0]^{-1} g_x^0 f_-^0`
(Eq. (38)). -/
noncomputable def yslMinus (L : LinearizedSlowFast E F) : F :=
  L.gyInv (L.gx₀ L.fMinus₀)

theorem yslPlus_def (L : LinearizedSlowFast E F) : L.yslPlus = L.gyInv (L.gx₀ L.fPlus₀) := by
  dsimp [yslPlus]

theorem yslMinus_def (L : LinearizedSlowFast E F) : L.yslMinus = L.gyInv (L.gx₀ L.fMinus₀) := by
  dsimp [yslMinus]

/-- Positive-side tangency level `T_+ = h_x^0 f_+^0` (Eq. (10)). -/
def TPlus (L : LinearizedSlowFast E F) : ℝ := L.hx₀ L.fPlus₀

/-- Negative-side tangency level `T_- = h_x^0 f_-^0` (Eq. (10)). -/
def TMinus (L : LinearizedSlowFast E F) : ℝ := L.hx₀ L.fMinus₀

/-- Positive-side slow-manifold level `S_+ = h_y^0 [g_y^0]^{-1} g_x^0 f_+^0`
(Eq. (10)). -/
noncomputable def SPlus (L : LinearizedSlowFast E F) : ℝ := L.hy₀ L.yslPlus

/-- Negative-side slow-manifold level `S_- = h_y^0 [g_y^0]^{-1} g_x^0 f_-^0`
(Eq. (10)). -/
noncomputable def SMinus (L : LinearizedSlowFast E F) : ℝ := L.hy₀ L.yslMinus

theorem TPlus_def (L : LinearizedSlowFast E F) : L.TPlus = L.hx₀ L.fPlus₀ := by
  dsimp [TPlus]

theorem TMinus_def (L : LinearizedSlowFast E F) : L.TMinus = L.hx₀ L.fMinus₀ := by
  dsimp [TMinus]

theorem SPlus_def (L : LinearizedSlowFast E F) : L.SPlus = L.hy₀ L.yslPlus := by
  dsimp [SPlus]

theorem SMinus_def (L : LinearizedSlowFast E F) : L.SMinus = L.hy₀ L.yslMinus := by
  dsimp [SMinus]

theorem hrdx₀_fPlus₀_eq (L : LinearizedSlowFast E F) :
    L.hrdx₀ L.fPlus₀ = L.TPlus - L.SPlus := by
  dsimp [hrdx₀, TPlus, SPlus, yslPlus]; simp [sub_apply]

theorem hrdx₀_fMinus₀_eq (L : LinearizedSlowFast E F) :
    L.hrdx₀ L.fMinus₀ = L.TMinus - L.SMinus := by
  dsimp [hrdx₀, TMinus, SMinus, yslMinus]; simp [sub_apply]

theorem hrdx₀_fPlus₀_neg (L : LinearizedSlowFast E F) : L.hrdx₀ L.fPlus₀ < 0 :=
  L.reduced_sliding.1

theorem hrdx₀_fMinus₀_pos (L : LinearizedSlowFast E F) : 0 < L.hrdx₀ L.fMinus₀ :=
  L.reduced_sliding.2

theorem TPlus_lt_SPlus (L : LinearizedSlowFast E F) : L.TPlus < L.SPlus := by
  have := L.hrdx₀_fPlus₀_neg
  rw [L.hrdx₀_fPlus₀_eq] at this
  linarith

theorem SMinus_lt_TMinus (L : LinearizedSlowFast E F) : L.SMinus < L.TMinus := by
  have := L.hrdx₀_fMinus₀_pos
  rw [L.hrdx₀_fMinus₀_eq] at this
  linarith

theorem hrdx₀_sub_pos (L : LinearizedSlowFast E F) :
    0 < L.hrdx₀ (L.fMinus₀ - L.fPlus₀) := by
  rw [map_sub]
  linarith [L.hrdx₀_fPlus₀_neg, L.hrdx₀_fMinus₀_pos]

/-- Transversality `h_{rd,x}^0 ≠ 0` (Assumption 3) follows automatically from Assumption 2. -/
theorem hrdx₀_ne_zero (L : LinearizedSlowFast E F) : L.hrdx₀ ≠ 0 := by
  intro h0
  have := L.hrdx₀_fMinus₀_pos
  simp [h0] at this

/-- Reduced Filippov sliding weight `α_{rd}^0 = -h_{rd,x}^0 f_+^0 / h_{rd,x}^0(f_-^0 - f_+^0)`
(Eq. (32)). -/
noncomputable def alphaRd (L : LinearizedSlowFast E F) : ℝ :=
  1 - ODE.filippovWeight L.hrdx₀.toLinearMap L.fPlus₀ L.fMinus₀

theorem alphaRd_eq (L : LinearizedSlowFast E F) :
    L.alphaRd = -(L.hrdx₀ L.fPlus₀) / L.hrdx₀ (L.fMinus₀ - L.fPlus₀) := by
  have hne : L.hrdx₀.toLinearMap L.fPlus₀ ≠ L.hrdx₀.toLinearMap L.fMinus₀ := by
    have hsub : 0 < L.hrdx₀.toLinearMap L.fMinus₀ - L.hrdx₀.toLinearMap L.fPlus₀ := by
      simpa [map_sub] using L.hrdx₀_sub_pos
    exact ne_of_lt (by linarith)
  simpa [alphaRd, map_sub] using ODE.one_sub_filippovWeight hne

theorem alphaRd_mem_Ioo (L : LinearizedSlowFast E F) : L.alphaRd ∈ Ioo 0 1 := by
  obtain ⟨h0, h1⟩ := ODE.filippovWeight_mem_Ioo_of_sliding L.reduced_sliding.isFilippovSliding
  change 0 < ODE.filippovWeight L.hrdx₀.toLinearMap L.fPlus₀ L.fMinus₀ at h0
  change ODE.filippovWeight L.hrdx₀.toLinearMap L.fPlus₀ L.fMinus₀ < 1 at h1
  dsimp [alphaRd]
  exact ⟨by linarith, by linarith⟩

/-- Reduced Filippov sliding vector field `f_{rd,s}^0 = f_+^0 + α_{rd}^0 (f_-^0 - f_+^0)`
(Eqs. (9), (31)). -/
noncomputable def frds₀ (L : LinearizedSlowFast E F) : E :=
  ODE.filippovSlidingVec L.hrdx₀.toLinearMap L.fPlus₀ L.fMinus₀

theorem frds₀_eq (L : LinearizedSlowFast E F) :
    L.frds₀ = L.fPlus₀ + L.alphaRd • (L.fMinus₀ - L.fPlus₀) := by
  rw [frds₀, ODE.filippovSlidingVec_def, alphaRd]
  module

theorem hrdx₀_frds₀_eq_zero (L : LinearizedSlowFast E F) : L.hrdx₀ L.frds₀ = 0 :=
  L.reduced_sliding.isFilippovSliding.map_filippovSlidingVec_eq_zero

/-- The repelling sliding regime `S_- < T_- < T_+ < S_+` (Eq. (52)). -/
def IsRepellingSlidingCase (L : LinearizedSlowFast E F) : Prop :=
  L.SMinus < L.TMinus ∧ L.TMinus < L.TPlus ∧ L.TPlus < L.SPlus

theorem isRepellingSlidingCase_def (L : LinearizedSlowFast E F) :
    L.IsRepellingSlidingCase = (L.SMinus < L.TMinus ∧ L.TMinus < L.TPlus ∧ L.TPlus < L.SPlus) := by
  dsimp [IsRepellingSlidingCase]

/-- Switching functional `H(x, y) = h_{rd,x}^0 x - h_y^0 [g_y^0]^{-1} y` in moving fast
coordinates `y_{new} = -g_y^0 y_{old} - g_x^0 x` (Eq. (37)). -/
noncomputable def switchFun (L : LinearizedSlowFast E F) (x : E) (y : F) : ℝ :=
  L.hrdx₀ x - L.hy₀ (L.gyInv y)

@[simp]
theorem switchFun_apply (L : LinearizedSlowFast E F) (x : E) (y : F) :
    L.switchFun x y = L.hrdx₀ x - L.hy₀ (L.gyInv y) := by
  dsimp [switchFun]

/-- Switching hyperplane `ℋ₀ = {(x, y) : h_{rd,x}^0 x - h_y^0 [g_y^0]^{-1} y = 0}`. -/
def H0 (L : LinearizedSlowFast E F) : Set (E × F) :=
  {p | L.switchFun p.1 p.2 = 0}

/-- Positive switching half-space `ℋ_+ = {(x, y) : H(x, y) > 0}`. -/
def HPlus (L : LinearizedSlowFast E F) : Set (E × F) :=
  {p | 0 < L.switchFun p.1 p.2}

/-- Negative switching half-space `ℋ_- = {(x, y) : H(x, y) < 0}`. -/
def HMinus (L : LinearizedSlowFast E F) : Set (E × F) :=
  {p | L.switchFun p.1 p.2 < 0}

/-- Return-map domain `ℋ₀⁺ = {(x, y) ∈ ℋ₀ : h_y^0 y ≥ h_x^0 f_+^0}` (Section 5). -/
def H0Plus (L : LinearizedSlowFast E F) : Set (E × F) :=
  {p ∈ L.H0 | L.TPlus ≤ L.hy₀ p.2}

/-- Fast-variable projection `ℋ_{0,y}^+ = {y ∈ F : h_y^0 y ≥ h_x^0 f_+^0}` (Section 5). -/
def H0yPlus (L : LinearizedSlowFast E F) : Set F :=
  {y | L.TPlus ≤ L.hy₀ y}

/-- Repelling sliding segment `ℋ_{0,su} = {(x, y) ∈ ℋ₀ : h_y^0 y ∈ [T_-, T_+]}`
(Corollary 2). -/
def H0su (L : LinearizedSlowFast E F) : Set (E × F) :=
  {p ∈ L.H0 | L.TMinus ≤ L.hy₀ p.2 ∧ L.hy₀ p.2 ≤ L.TPlus}

/-- Tangency subspaces `ℋ_{tan,±} = {(x, y) ∈ ℋ₀ : h_y^0 y = T_±}`
(Eq. (43)). -/
def HtanPlus (L : LinearizedSlowFast E F) : Set (E × F) :=
  {p ∈ L.H0 | L.hy₀ p.2 = L.TPlus}

/-- Negative tangency subspace `ℋ_{tan,-} = {(x, y) ∈ ℋ₀ : h_y^0 y = T_-}`. -/
def HtanMinus (L : LinearizedSlowFast E F) : Set (E × F) :=
  {p ∈ L.H0 | L.hy₀ p.2 = L.TMinus}

/-- Planar projection `P(x, y) = (h_{rd,x}^0 x - h_y^0 [g_y^0]^{-1} y, h_y^0 y)`
(Section 4). -/
noncomputable def projP (L : LinearizedSlowFast E F) (p : E × F) : ℝ × ℝ :=
  (L.switchFun p.1 p.2, L.hy₀ p.2)

/-- Slow-variable flow `X_+^t(x) = x + t f_+^0` of `F_+` (Eq. (53)). -/
def flowXPlus (L : LinearizedSlowFast E F) (t : ℝ) (x : E) : E :=
  x + t • L.fPlus₀

/-- Slow-variable flow `X_-^t(x) = x + t f_-^0` of `F_-` (Eq. (53)). -/
def flowXMinus (L : LinearizedSlowFast E F) (t : ℝ) (x : E) : E :=
  x + t • L.fMinus₀

/-- Fast-variable flow `Y_+^t(y) = y_{sl,+} + e^{t g_y^0}(y - y_{sl,+})` of `F_+`
(Eq. (53)). -/
noncomputable def flowYPlus (L : LinearizedSlowFast E F) (t : ℝ) (y : F) : F :=
  L.yslPlus + NormedSpace.exp (t • L.gy₀) (y - L.yslPlus)

/-- Fast-variable flow `Y_-^t(y) = y_{sl,-} + e^{t g_y^0}(y - y_{sl,-})` of `F_-`
(Eq. (53)). -/
noncomputable def flowYMinus (L : LinearizedSlowFast E F) (t : ℝ) (y : F) : F :=
  L.yslMinus + NormedSpace.exp (t • L.gy₀) (y - L.yslMinus)

@[simp]
theorem flowXPlus_zero (L : LinearizedSlowFast E F) (x : E) : L.flowXPlus 0 x = x := by
  simp [flowXPlus]

@[simp]
theorem flowXMinus_zero (L : LinearizedSlowFast E F) (x : E) : L.flowXMinus 0 x = x := by
  simp [flowXMinus]

@[simp]
theorem flowYPlus_zero (L : LinearizedSlowFast E F) (y : F) : L.flowYPlus 0 y = y := by
  simp [flowYPlus]

@[simp]
theorem flowYMinus_zero (L : LinearizedSlowFast E F) (y : F) : L.flowYMinus 0 y = y := by
  simp [flowYMinus]

theorem hasDerivAt_flowXPlus (L : LinearizedSlowFast E F) (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ L.flowXPlus s x) L.fPlus₀ t := by
  simpa [flowXPlus] using ((hasDerivAt_id t).smul_const L.fPlus₀).const_add x

theorem hasDerivAt_flowXMinus (L : LinearizedSlowFast E F) (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ L.flowXMinus s x) L.fMinus₀ t := by
  simpa [flowXMinus] using ((hasDerivAt_id t).smul_const L.fMinus₀).const_add x

theorem hasDerivAt_flowYPlus (L : LinearizedSlowFast E F) (y : F) (t : ℝ) :
    HasDerivAt (fun s ↦ L.flowYPlus s y) (L.gy₀ (L.flowYPlus t y) - L.gx₀ L.fPlus₀) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L.gy₀))
      (L.gy₀ * NormedSpace.exp (t • L.gy₀)) t :=
    hasDerivAt_exp_smul_const' L.gy₀ t
  have happ : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L.gy₀) (y - L.yslPlus))
      ((L.gy₀ * NormedSpace.exp (t • L.gy₀)) (y - L.yslPlus)) t := by
    simpa using hexp.clm_apply (hasDerivAt_const t (y - L.yslPlus))
  have hval : (L.gy₀ * NormedSpace.exp (t • L.gy₀)) (y - L.yslPlus) =
      L.gy₀ (L.flowYPlus t y) - L.gx₀ L.fPlus₀ := by
    change L.gy₀ ((NormedSpace.exp (t • L.gy₀)) (y - L.yslPlus)) = _
    simp [flowYPlus, yslPlus, map_add]
  simpa [flowYPlus, hval] using happ.const_add L.yslPlus

theorem hasDerivAt_flowYMinus (L : LinearizedSlowFast E F) (y : F) (t : ℝ) :
    HasDerivAt (fun s ↦ L.flowYMinus s y) (L.gy₀ (L.flowYMinus t y) - L.gx₀ L.fMinus₀) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L.gy₀))
      (L.gy₀ * NormedSpace.exp (t • L.gy₀)) t :=
    hasDerivAt_exp_smul_const' L.gy₀ t
  have happ : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L.gy₀) (y - L.yslMinus))
      ((L.gy₀ * NormedSpace.exp (t • L.gy₀)) (y - L.yslMinus)) t := by
    simpa using hexp.clm_apply (hasDerivAt_const t (y - L.yslMinus))
  have hval : (L.gy₀ * NormedSpace.exp (t • L.gy₀)) (y - L.yslMinus) =
      L.gy₀ (L.flowYMinus t y) - L.gx₀ L.fMinus₀ := by
    change L.gy₀ ((NormedSpace.exp (t • L.gy₀)) (y - L.yslMinus)) = _
    simp [flowYMinus, yslMinus, map_add]
  simpa [flowYMinus, hval] using happ.const_add L.yslMinus

/-- Switching function `h_+(t; y)` along a trajectory of `F_+` starting in `ℋ₀`
(Eq. (55)). -/
noncomputable def switchAlongPlus (L : LinearizedSlowFast E F) (t : ℝ) (y : F) : ℝ :=
  t * L.hrdx₀ L.fPlus₀ -
    L.hy₀ (L.gyInv ((NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslPlus)))

/-- Switching function `h_-(t; y)` along a trajectory of `F_-` starting in `ℋ₀`
(Eq. (55)). -/
noncomputable def switchAlongMinus (L : LinearizedSlowFast E F) (t : ℝ) (y : F) : ℝ :=
  t * L.hrdx₀ L.fMinus₀ -
    L.hy₀ (L.gyInv ((NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslMinus)))

@[simp]
theorem switchAlongPlus_zero (L : LinearizedSlowFast E F) (y : F) :
    L.switchAlongPlus 0 y = 0 := by
  simp [switchAlongPlus]

@[simp]
theorem switchAlongMinus_zero (L : LinearizedSlowFast E F) (y : F) :
    L.switchAlongMinus 0 y = 0 := by
  simp [switchAlongMinus]

theorem switchFun_flowPlus_eq (L : LinearizedSlowFast E F) (x : E) (y : F) (t : ℝ) :
    L.switchFun (L.flowXPlus t x) (L.flowYPlus t y) =
      L.switchFun x y + L.switchAlongPlus t y := by
  have hy : L.flowYPlus t y = y + (NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslPlus) := by
    simp only [flowYPlus, sub_apply, one_apply_eq_self]
    abel
  simp only [switchFun_apply, flowXPlus, hy, map_add, map_smul, smul_eq_mul, switchAlongPlus]
  ring

theorem switchFun_flowMinus_eq (L : LinearizedSlowFast E F) (x : E) (y : F) (t : ℝ) :
    L.switchFun (L.flowXMinus t x) (L.flowYMinus t y) =
      L.switchFun x y + L.switchAlongMinus t y := by
  have hy : L.flowYMinus t y = y + (NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslMinus) := by
    simp only [flowYMinus, sub_apply, one_apply_eq_self]
    abel
  simp only [switchFun_apply, flowXMinus, hy, map_add, map_smul, smul_eq_mul, switchAlongMinus]
  ring

theorem switchFun_flowPlus_of_mem_H0 (L : LinearizedSlowFast E F) {x : E} {y : F}
    (hxy : (x, y) ∈ L.H0) (t : ℝ) :
    L.switchFun (L.flowXPlus t x) (L.flowYPlus t y) = L.switchAlongPlus t y := by
  rw [L.switchFun_flowPlus_eq, show L.switchFun x y = 0 from hxy, zero_add]

theorem switchFun_flowMinus_of_mem_H0 (L : LinearizedSlowFast E F) {x : E} {y : F}
    (hxy : (x, y) ∈ L.H0) (t : ℝ) :
    L.switchFun (L.flowXMinus t x) (L.flowYMinus t y) = L.switchAlongMinus t y := by
  rw [L.switchFun_flowMinus_eq, show L.switchFun x y = 0 from hxy, zero_add]

theorem hasDerivAt_switchAlongPlus (L : LinearizedSlowFast E F) (y : F) (t : ℝ) :
    HasDerivAt (fun s ↦ L.switchAlongPlus s y) (L.TPlus - L.hy₀ (L.flowYPlus t y)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L.gy₀))
      (L.gy₀ * NormedSpace.exp (t • L.gy₀)) t :=
    hasDerivAt_exp_smul_const' L.gy₀ t
  have happ : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • L.gy₀) - 1) (y - L.yslPlus))
      ((L.gy₀ * NormedSpace.exp (t • L.gy₀)) (y - L.yslPlus)) t := by
    simpa using (hexp.sub_const 1).clm_apply (hasDerivAt_const t (y - L.yslPlus))
  have h1 : HasDerivAt
      (fun s : ℝ ↦ L.hy₀ (L.gyInv ((NormedSpace.exp (s • L.gy₀) - 1) (y - L.yslPlus))))
      (L.hy₀ (L.gyInv ((L.gy₀ * NormedSpace.exp (t • L.gy₀)) (y - L.yslPlus)))) t :=
    (L.hy₀.comp L.gyInv).hasFDerivAt.comp_hasDerivAt t happ
  have h2 : HasDerivAt (fun s : ℝ ↦ s * L.hrdx₀ L.fPlus₀) (L.hrdx₀ L.fPlus₀) t := by
    simpa using (hasDerivAt_id t).mul_const (L.hrdx₀ L.fPlus₀)
  have hval : L.hrdx₀ L.fPlus₀ -
      L.hy₀ (L.gyInv ((L.gy₀ * NormedSpace.exp (t • L.gy₀)) (y - L.yslPlus))) =
      L.TPlus - L.hy₀ (L.flowYPlus t y) := by
    change L.hrdx₀ L.fPlus₀ -
      L.hy₀ (L.gyInv (L.gy₀ ((NormedSpace.exp (t • L.gy₀)) (y - L.yslPlus)))) = _
    rw [L.gyInv_gy₀, L.hrdx₀_fPlus₀_eq]
    simp [flowYPlus, SPlus, map_add]
    ring
  rw [← hval]
  exact h2.sub h1

theorem hasDerivAt_switchAlongMinus (L : LinearizedSlowFast E F) (y : F) (t : ℝ) :
    HasDerivAt (fun s ↦ L.switchAlongMinus s y) (L.TMinus - L.hy₀ (L.flowYMinus t y)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L.gy₀))
      (L.gy₀ * NormedSpace.exp (t • L.gy₀)) t :=
    hasDerivAt_exp_smul_const' L.gy₀ t
  have happ : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • L.gy₀) - 1) (y - L.yslMinus))
      ((L.gy₀ * NormedSpace.exp (t • L.gy₀)) (y - L.yslMinus)) t := by
    simpa using (hexp.sub_const 1).clm_apply (hasDerivAt_const t (y - L.yslMinus))
  have h1 : HasDerivAt
      (fun s : ℝ ↦ L.hy₀ (L.gyInv ((NormedSpace.exp (s • L.gy₀) - 1) (y - L.yslMinus))))
      (L.hy₀ (L.gyInv ((L.gy₀ * NormedSpace.exp (t • L.gy₀)) (y - L.yslMinus)))) t :=
    (L.hy₀.comp L.gyInv).hasFDerivAt.comp_hasDerivAt t happ
  have h2 : HasDerivAt (fun s : ℝ ↦ s * L.hrdx₀ L.fMinus₀) (L.hrdx₀ L.fMinus₀) t := by
    simpa using (hasDerivAt_id t).mul_const (L.hrdx₀ L.fMinus₀)
  have hval : L.hrdx₀ L.fMinus₀ -
      L.hy₀ (L.gyInv ((L.gy₀ * NormedSpace.exp (t • L.gy₀)) (y - L.yslMinus))) =
      L.TMinus - L.hy₀ (L.flowYMinus t y) := by
    change L.hrdx₀ L.fMinus₀ -
      L.hy₀ (L.gyInv (L.gy₀ ((NormedSpace.exp (t • L.gy₀)) (y - L.yslMinus)))) = _
    rw [L.gyInv_gy₀, L.hrdx₀_fMinus₀_eq]
    simp [flowYMinus, SMinus, map_add]
    ring
  rw [← hval]
  exact h2.sub h1

theorem tendsto_switchAlongPlus_div (L : LinearizedSlowFast E F) (y : F) :
    Tendsto (fun t : ℝ ↦ L.switchAlongPlus t y / t) atTop (𝓝 (L.TPlus - L.SPlus)) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := L.gy₀_hurwitz.exists_exp_decay
  let C : ℝ := ‖L.hy₀.comp L.gyInv‖ * (K + 1) * ‖y - L.yslPlus‖
  have hbound : ∀ᶠ t : ℝ in atTop,
      |L.switchAlongPlus t y / t - (L.TPlus - L.SPlus)| ≤ C / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hdiff : L.switchAlongPlus t y / t - (L.TPlus - L.SPlus) =
        -(L.hy₀ (L.gyInv ((NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslPlus)))) / t := by
      rw [switchAlongPlus, L.hrdx₀_fPlus₀_eq, sub_div, mul_div_cancel_left₀ _ ht0]
      ring
    rw [hdiff, abs_div, abs_of_pos ht]
    gcongr
    have hexp_le : ‖NormedSpace.exp (t • L.gy₀)‖ ≤ K := by
      calc
        ‖NormedSpace.exp (t • L.gy₀)‖ ≤ K * Real.exp (-α * t) := hdecay t (le_of_lt ht)
        _ ≤ K * 1 := by
          gcongr
          exact Real.exp_le_one_iff.2 (by nlinarith)
        _ = K := mul_one K
    have hsub_le : ‖NormedSpace.exp (t • L.gy₀) - 1‖ ≤ K + 1 := by
      calc
        ‖NormedSpace.exp (t • L.gy₀) - 1‖ ≤ ‖NormedSpace.exp (t • L.gy₀)‖ + ‖(1 : F →L[ℝ] F)‖ :=
          norm_sub_le _ _
        _ ≤ K + 1 := add_le_add hexp_le ContinuousLinearMap.norm_id_le
    calc
      |-(L.hy₀ (L.gyInv ((NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslPlus))))|
          = ‖(L.hy₀.comp L.gyInv) ((NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslPlus))‖ := by
            rw [abs_neg, Real.norm_eq_abs]; rfl
      _ ≤ ‖L.hy₀.comp L.gyInv‖ * ‖(NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslPlus)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖L.hy₀.comp L.gyInv‖ * (‖NormedSpace.exp (t • L.gy₀) - 1‖ * ‖y - L.yslPlus‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖L.hy₀.comp L.gyInv‖ * ((K + 1) * ‖y - L.yslPlus‖) := by gcongr
      _ = C := by dsimp [C]; ring
  have hC : Tendsto (fun t : ℝ ↦ C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [hbound] with t ht
  simpa [Real.norm_eq_abs] using ht

theorem tendsto_switchAlongMinus_div (L : LinearizedSlowFast E F) (y : F) :
    Tendsto (fun t : ℝ ↦ L.switchAlongMinus t y / t) atTop (𝓝 (L.TMinus - L.SMinus)) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := L.gy₀_hurwitz.exists_exp_decay
  let C : ℝ := ‖L.hy₀.comp L.gyInv‖ * (K + 1) * ‖y - L.yslMinus‖
  have hbound : ∀ᶠ t : ℝ in atTop,
      |L.switchAlongMinus t y / t - (L.TMinus - L.SMinus)| ≤ C / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hdiff : L.switchAlongMinus t y / t - (L.TMinus - L.SMinus) =
        -(L.hy₀ (L.gyInv ((NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslMinus)))) / t := by
      rw [switchAlongMinus, L.hrdx₀_fMinus₀_eq, sub_div, mul_div_cancel_left₀ _ ht0]
      ring
    rw [hdiff, abs_div, abs_of_pos ht]
    gcongr
    have hexp_le : ‖NormedSpace.exp (t • L.gy₀)‖ ≤ K := by
      calc
        ‖NormedSpace.exp (t • L.gy₀)‖ ≤ K * Real.exp (-α * t) := hdecay t (le_of_lt ht)
        _ ≤ K * 1 := by
          gcongr
          exact Real.exp_le_one_iff.2 (by nlinarith)
        _ = K := mul_one K
    have hsub_le : ‖NormedSpace.exp (t • L.gy₀) - 1‖ ≤ K + 1 := by
      calc
        ‖NormedSpace.exp (t • L.gy₀) - 1‖ ≤ ‖NormedSpace.exp (t • L.gy₀)‖ + ‖(1 : F →L[ℝ] F)‖ :=
          norm_sub_le _ _
        _ ≤ K + 1 := add_le_add hexp_le ContinuousLinearMap.norm_id_le
    calc
      |-(L.hy₀ (L.gyInv ((NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslMinus))))|
          = ‖(L.hy₀.comp L.gyInv) ((NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslMinus))‖ := by
            rw [abs_neg, Real.norm_eq_abs]; rfl
      _ ≤ ‖L.hy₀.comp L.gyInv‖ * ‖(NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslMinus)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖L.hy₀.comp L.gyInv‖ * (‖NormedSpace.exp (t • L.gy₀) - 1‖ * ‖y - L.yslMinus‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖L.hy₀.comp L.gyInv‖ * ((K + 1) * ‖y - L.yslMinus‖) := by gcongr
      _ = C := by dsimp [C]; ring
  have hC : Tendsto (fun t : ℝ ↦ C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [hbound] with t ht
  simpa [Real.norm_eq_abs] using ht

end

end LinearizedSlowFast

/-- Nonlinear slow-fast Filippov ODE system `\dot x = f_±(x, y, ε)`, `ε \dot y = g(x, y, ε)`
with switching function `h(x, y, ε)` and slow-manifold equilibrium map `y_c(x)` near a point
`(x₀, y_c(x₀)) ∈ ℋ_rd = ℋ₀ ∩ ℳ₀` (Section 2, Eq. (4)). -/
structure SlowFastFilippovSystem (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] where
  /-- Positive-side vector field `f_+(x, y, ε)`. -/
  fPlus : E → F → ℝ → E
  /-- Negative-side vector field `f_-(x, y, ε)`. -/
  fMinus : E → F → ℝ → E
  /-- Fast-subsystem vector field `g(x, y, ε)`. -/
  g : E → F → ℝ → F
  /-- Switching function `h(x, y, ε)`. -/
  h : E → F → ℝ → ℝ
  /-- Slow-manifold equilibrium map `y_c : E → F` satisfying `g(x, y_c(x), 0) = 0`. -/
  yc : E → F
  /-- Base point `x₀ ∈ E` on the reduced switching manifold. -/
  x₀ : E
  /-- Open neighborhood `U` of `(x₀, y_c(x₀), 0)` where the system is `C^2`. -/
  U : Set (E × F × ℝ)
  /-- Openness of `U`. -/
  isOpen_U : IsOpen U
  /-- Base point membership `(x₀, y_c(x₀), 0) ∈ U`. -/
  mem_U : (x₀, yc x₀, 0) ∈ U
  /-- Slow-manifold equilibrium equation `g(x₀, y_c(x₀), 0) = 0`
  (Eq. (5)). -/
  g_yc_zero : g x₀ (yc x₀) 0 = 0
  /-- Switching-manifold equation `h(x₀, y_c(x₀), 0) = 0` (`(x₀, y_c(x₀)) ∈ ℋ_rd`). -/
  h_yc_zero : h x₀ (yc x₀) 0 = 0
  /-- `C^2` regularity of `f_+` on `U`. -/
  contDiffOn_fPlus : ContDiffOn ℝ 2 (fun p : E × F × ℝ ↦ fPlus p.1 p.2.1 p.2.2) U
  /-- `C^2` regularity of `f_-` on `U`. -/
  contDiffOn_fMinus : ContDiffOn ℝ 2 (fun p : E × F × ℝ ↦ fMinus p.1 p.2.1 p.2.2) U
  /-- `C^2` regularity of `g` on `U`. -/
  contDiffOn_g : ContDiffOn ℝ 2 (fun p : E × F × ℝ ↦ g p.1 p.2.1 p.2.2) U
  /-- `C^2` regularity of `h` on `U`. -/
  contDiffOn_h : ContDiffOn ℝ 2 (fun p : E × F × ℝ ↦ h p.1 p.2.1 p.2.2) U
  /-- Transversal exponential stability of `g_y(x₀, y_c(x₀), 0)` (Assumption 1). -/
  gy₀_hurwitz : (fderiv ℝ (fun y ↦ g x₀ y 0) (yc x₀)).IsHurwitzStable
  /-- Attracting sliding of the reduced Filippov system at `x₀` (Assumption 2). -/
  reduced_sliding : ODE.IsFilippovAttracting
    ((fderiv ℝ (fun x ↦ h x (yc x₀) 0) x₀) -
      (fderiv ℝ (fun y ↦ h x₀ y 0) (yc x₀)).comp
        ((gyInvEquiv (fderiv ℝ (fun y ↦ g x₀ y 0) (yc x₀))
          gy₀_hurwitz).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fun x ↦ g x (yc x₀) 0) x₀))).toLinearMap
    (fPlus x₀ (yc x₀) 0) (fMinus x₀ (yc x₀) 0)

namespace SlowFastFilippovSystem

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Linearized slow-fast data extracted from `S` at `(x₀, y_c(x₀), 0)`. -/
noncomputable def toLinearized (S : SlowFastFilippovSystem E F) : LinearizedSlowFast E F where
  fPlus₀ := S.fPlus S.x₀ (S.yc S.x₀) 0
  fMinus₀ := S.fMinus S.x₀ (S.yc S.x₀) 0
  gx₀ := fderiv ℝ (fun x ↦ S.g x (S.yc S.x₀) 0) S.x₀
  gy₀ := fderiv ℝ (fun y ↦ S.g S.x₀ y 0) (S.yc S.x₀)
  hx₀ := fderiv ℝ (fun x ↦ S.h x (S.yc S.x₀) 0) S.x₀
  hy₀ := fderiv ℝ (fun y ↦ S.h S.x₀ y 0) (S.yc S.x₀)
  gy₀_hurwitz := S.gy₀_hurwitz
  reduced_sliding := S.reduced_sliding

@[simp]
theorem toLinearized_fPlus₀ (S : SlowFastFilippovSystem E F) :
    S.toLinearized.fPlus₀ = S.fPlus S.x₀ (S.yc S.x₀) 0 := by rfl

@[simp]
theorem toLinearized_fMinus₀ (S : SlowFastFilippovSystem E F) :
    S.toLinearized.fMinus₀ = S.fMinus S.x₀ (S.yc S.x₀) 0 := by rfl

@[simp]
theorem toLinearized_gx₀ (S : SlowFastFilippovSystem E F) :
    S.toLinearized.gx₀ = fderiv ℝ (fun x ↦ S.g x (S.yc S.x₀) 0) S.x₀ := by rfl

@[simp]
theorem toLinearized_gy₀ (S : SlowFastFilippovSystem E F) :
    S.toLinearized.gy₀ = fderiv ℝ (fun y ↦ S.g S.x₀ y 0) (S.yc S.x₀) := by rfl

@[simp]
theorem toLinearized_hx₀ (S : SlowFastFilippovSystem E F) :
    S.toLinearized.hx₀ = fderiv ℝ (fun x ↦ S.h x (S.yc S.x₀) 0) S.x₀ := by rfl

@[simp]
theorem toLinearized_hy₀ (S : SlowFastFilippovSystem E F) :
    S.toLinearized.hy₀ = fderiv ℝ (fun y ↦ S.h S.x₀ y 0) (S.yc S.x₀) := by rfl

/-- Parameter derivative `g_ε^0 = D_ε g(x₀, y_c(x₀), 0)`. -/
noncomputable def gε₀ (S : SlowFastFilippovSystem E F) : F :=
  deriv (fun ε ↦ S.g S.x₀ (S.yc S.x₀) ε) 0

theorem gε₀_def (S : SlowFastFilippovSystem E F) :
    S.gε₀ = deriv (fun ε ↦ S.g S.x₀ (S.yc S.x₀) ε) 0 := by
  dsimp [gε₀]

/-- Parameter derivative `h_ε^0 = D_ε h(x₀, y_c(x₀), 0)`. -/
noncomputable def hε₀ (S : SlowFastFilippovSystem E F) : ℝ :=
  deriv (fun ε ↦ S.h S.x₀ (S.yc S.x₀) ε) 0

theorem hε₀_def (S : SlowFastFilippovSystem E F) :
    S.hε₀ = deriv (fun ε ↦ S.h S.x₀ (S.yc S.x₀) ε) 0 := by
  dsimp [hε₀]

/-- Coordinate shift `δ_x` orthogonal to `ker(h_{rd,x}^0)` eliminating `h_ε^0` and `g_ε^0`
(Section 3.2). -/
noncomputable def shiftX (S : SlowFastFilippovSystem E F) : E :=
  let L := S.toLinearized
  let v := (InnerProductSpace.toDual ℝ E).symm L.hrdx₀
  ((L.hy₀ (L.gyInv S.gε₀) - S.hε₀) / ‖v‖ ^ 2) • v

/-- Coordinate shift `δ_y = -[g_y^0]^{-1}(g_x^0 δ_x + g_ε^0)` eliminating `g_ε^0`
(Section 3.2). -/
noncomputable def shiftY (S : SlowFastFilippovSystem E F) : F :=
  -S.toLinearized.gyInv (S.toLinearized.gx₀ S.shiftX + S.gε₀)

theorem shift_eliminates_g (S : SlowFastFilippovSystem E F) :
    S.toLinearized.gx₀ S.shiftX + S.toLinearized.gy₀ S.shiftY + S.gε₀ = 0 := by
  have hinv : S.toLinearized.gy₀ (-S.shiftY) =
      S.toLinearized.gx₀ S.shiftX + S.gε₀ := by
    dsimp [shiftY]
    rw [neg_neg, LinearizedSlowFast.gy₀_gyInv]
  rw [map_neg] at hinv
  calc
    S.toLinearized.gx₀ S.shiftX + S.toLinearized.gy₀ S.shiftY + S.gε₀
        = (S.toLinearized.gx₀ S.shiftX + S.gε₀) + S.toLinearized.gy₀ S.shiftY := by abel
    _ = -S.toLinearized.gy₀ S.shiftY + S.toLinearized.gy₀ S.shiftY := by rw [← hinv]
    _ = 0 := neg_add_cancel _

theorem shift_eliminates_h (S : SlowFastFilippovSystem E F) :
    S.toLinearized.hx₀ S.shiftX + S.toLinearized.hy₀ S.shiftY + S.hε₀ = 0 := by
  let L := S.toLinearized
  let v := (InnerProductSpace.toDual ℝ E).symm L.hrdx₀
  have hv_ne : v ≠ 0 := by
    intro h0
    apply L.hrdx₀_ne_zero
    ext x
    have := congrArg (InnerProductSpace.toDual ℝ E) h0
    simp only [v, LinearIsometryEquiv.apply_symm_apply, map_zero] at this
    simp [this]
  have hv_apply : L.hrdx₀ v = ‖v‖ ^ 2 := by
    have : L.hrdx₀ v = (InnerProductSpace.toDual ℝ E v) v := by
      simp [v]
    rw [this, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hnorm_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv_ne)
  have hrd_shift : L.hrdx₀ S.shiftX = L.hy₀ (L.gyInv S.gε₀) - S.hε₀ := by
    dsimp [shiftX]
    rw [map_smul, smul_eq_mul, hv_apply, div_mul_cancel₀ _ hnorm_ne]
  have hy_term : L.hy₀ S.shiftY =
      -L.hy₀ (L.gyInv (L.gx₀ S.shiftX)) - L.hy₀ (L.gyInv S.gε₀) := by
    dsimp [shiftY]
    rw [map_neg, map_add, map_add]
    ring
  rw [hy_term]
  have hcomb : L.hx₀ S.shiftX - L.hy₀ (L.gyInv (L.gx₀ S.shiftX)) = L.hrdx₀ S.shiftX := rfl
  linarith

end

end SlowFastFilippovSystem

end Papers.arxiv_2508_03942
