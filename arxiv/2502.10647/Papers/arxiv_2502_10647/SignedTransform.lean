module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan T. Barron, "A Power Transform",
   arXiv:2502.10647 (v1), https://arxiv.org/abs/2502.10647. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2502_10647.Defs
public import Papers.arxiv_2502_10647.PowerTransform
public import Papers.arxiv_2502_10647.PowerTransformLimits

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Signed Power Transform and Activation Functions (`arXiv:2502.10647v1`)

Formalizes Section 6 (`sec:neg_act`, L282–316, Figures `sign.pdf` and `yeo_johnson.pdf`) and
Section 9 `f_pm` (L458) of Jonathan T. Barron's *A Power Transform* under standard Lean axioms:
signed domain, symmetries, monotonicity, bijection, `C¹`/`C²` regularity, Yeo-Johnson curvature
comparison, Eq. (28) activation identities, and ReLU disproofs/repairs (MLP equivalence is
formalized in `ActivationNetwork`).

## Formalization notes

* `not_relu_eq_signedPowerTransform`, `not_relu_eq_signedPowerTransform_of_pos`, and
  `not_relu_eq_powerTransform` refute the unrestricted ReLU claims in Eq. (28) and L317;
  `relu_eq_signedPowerTransform_of_pos`, `relu_eq_powerTransform_of_pos`, and
  `tendsto_clamped_relu_eq` give the sharp domain and clamping repairs.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_10647

open Real Set Filter
open scoped Topology

/-! ### 1. Signed Domain, Symmetries, Monotonicity, and Bijection (L285–297) -/

/-- Maximal open real domain `(-D₊(λ₋), D₊(λ₊))` of `x ↦ signedPowerTransform x λ₊ λ₋`. -/
@[nolint defsWithUnderscore]
def MemSignedDom (x : ℝ) (lamPos lamNeg : EReal) : Prop :=
  if 0 ≤ x then MemDomain x lamPos else MemDomain (-x) lamNeg

/-- Definitional unfolding of `MemSignedDom`. -/
theorem memSignedDom_def (x : ℝ) (lamPos lamNeg : EReal) :
    MemSignedDom x lamPos lamNeg ↔
      if 0 ≤ x then MemDomain x lamPos else MemDomain (-x) lamNeg := by rfl

@[simp] theorem memSignedDom_of_nonneg {x : ℝ} (hx : 0 ≤ x) (lamPos lamNeg : EReal) :
    MemSignedDom x lamPos lamNeg ↔ MemDomain x lamPos := by simp [memSignedDom_def, hx]

@[simp] theorem memSignedDom_of_neg {x : ℝ} (hx : x < 0) (lamPos lamNeg : EReal) :
    MemSignedDom x lamPos lamNeg ↔ MemDomain (-x) lamNeg := by
  simp [memSignedDom_def, not_le.mpr hx]

/-- Every `(λ₊, λ₋)` includes `0` in `MemSignedDom`. -/
theorem memSignedDom_zero_left (lamPos lamNeg : EReal) : MemSignedDom 0 lamPos lamNeg := by simp

/-- Domain symmetry under input negation `(x, λ₊, λ₋) ↦ (-x, λ₋, λ₊)`. -/
theorem memSignedDom_neg_input (x : ℝ) (lamPos lamNeg : EReal) :
    MemSignedDom (-x) lamPos lamNeg ↔ MemSignedDom x lamNeg lamPos := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [memSignedDom_of_nonneg (neg_pos.mpr hx).le, memSignedDom_of_neg hx]
  · simp
  · rw [memSignedDom_of_neg (neg_lt_zero.mpr hx), neg_neg, memSignedDom_of_nonneg hx.le]

/-- At `x = 0`, `signedPowerTransform 0 λ₊ λ₋ = 0`. -/
theorem signedPowerTransform_zero_left (lamPos lamNeg : EReal) :
    signedPowerTransform 0 lamPos lamNeg = 0 := by simp

/-- Output symmetry under input negation: `f_±(-x, λ₊, λ₋) = -f_±(x, λ₋, λ₊)`. -/
theorem signedPowerTransform_neg_input (x : ℝ) (lamPos lamNeg : EReal) :
    signedPowerTransform (-x) lamPos lamNeg = -signedPowerTransform x lamNeg lamPos := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedPowerTransform_of_nonneg (neg_pos.mpr hx).le, signedPowerTransform_of_neg hx,
      neg_neg]
  · simp
  · rw [signedPowerTransform_of_neg (neg_lt_zero.mpr hx), neg_neg,
      signedPowerTransform_of_nonneg hx.le]

/-- Blue diagonal in Figure `sign`: `f_±(x, λ, λ) = sgn(x) · f(|x|, λ)` (L297). -/
theorem signedPowerTransform_diag (x : ℝ) (lam : EReal) :
    signedPowerTransform x lam lam = Real.sign x * powerTransform |x| lam := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedPowerTransform_of_neg hx, Real.sign_of_neg hx, abs_of_neg hx, neg_one_mul]
  · simp
  · rw [signedPowerTransform_of_nonneg hx.le, Real.sign_of_pos hx, abs_of_pos hx, one_mul]

/-- `signedPowerTransform · λ₊ λ₋` is strictly increasing on `{x | MemSignedDom x λ₊ λ₋}`. -/
theorem strictMonoOn_signedPowerTransform (lamPos lamNeg : EReal) :
    StrictMonoOn (fun x ↦ signedPowerTransform x lamPos lamNeg)
      {x | MemSignedDom x lamPos lamNeg} := by
  intro x hx y hy hxy
  dsimp only
  change MemSignedDom x lamPos lamNeg at hx; change MemSignedDom y lamPos lamNeg at hy
  rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
  · rw [signedPowerTransform_of_nonneg hx0, signedPowerTransform_of_nonneg hy0]
    exact strictMonoOn_powerTransform lamPos
      ((memSignedDom_of_nonneg hx0 _ _).mp hx) ((memSignedDom_of_nonneg hy0 _ _).mp hy) hxy
  · linarith
  · rw [signedPowerTransform_of_neg hx0, signedPowerTransform_of_nonneg hy0]
    have hneg := powerTransform_pos_of_pos (neg_pos.mpr hx0) ((memSignedDom_of_neg hx0 _ _).mp hx)
    have hnn := powerTransform_nonneg_of_memNonnegDom
      (memNonnegDom_iff_nonneg_and_memDomain.mpr ⟨hy0, (memSignedDom_of_nonneg hy0 _ _).mp hy⟩)
    linarith
  · rw [signedPowerTransform_of_neg hx0, signedPowerTransform_of_neg hy0]
    have hlt := strictMonoOn_powerTransform lamNeg
      ((memSignedDom_of_neg hy0 _ _).mp hy) ((memSignedDom_of_neg hx0 _ _).mp hx) (by linarith)
    linarith

/-- Forward domain mapping into `MemSignedDom · (-λ₊) (-λ₋)`. -/
theorem memSignedDom_signedPowerTransform_neg {x : ℝ} {lamPos lamNeg : EReal}
    (hx : MemSignedDom x lamPos lamNeg) :
    MemSignedDom (signedPowerTransform x lamPos lamNeg) (-lamPos) (-lamNeg) := by
  rcases le_or_gt 0 x with hx0 | hx0
  · have hx' := (memSignedDom_of_nonneg hx0 _ _).mp hx
    have hnn := powerTransform_nonneg_of_memNonnegDom
      (memNonnegDom_iff_nonneg_and_memDomain.mpr ⟨hx0, hx'⟩)
    rw [signedPowerTransform_of_nonneg hx0, memSignedDom_of_nonneg hnn]
    exact memDomain_powerTransform_neg hx'
  · have hx' := (memSignedDom_of_neg hx0 _ _).mp hx
    rw [signedPowerTransform_of_neg hx0,
      memSignedDom_of_neg (neg_lt_zero.mpr (powerTransform_pos_of_pos (neg_pos.mpr hx0) hx')),
      neg_neg]
    exact memDomain_powerTransform_neg hx'

/-- Self-inverse property: `f_±(f_±(x, λ₊, λ₋), -λ₊, -λ₋) = x` on `MemSignedDom`. -/
theorem signedPowerTransform_self_inverse {x : ℝ} {lamPos lamNeg : EReal}
    (hx : MemSignedDom x lamPos lamNeg) :
    signedPowerTransform (signedPowerTransform x lamPos lamNeg) (-lamPos) (-lamNeg) = x := by
  rcases le_or_gt 0 x with hx0 | hx0
  · have hx' := (memSignedDom_of_nonneg hx0 _ _).mp hx
    have hnn := powerTransform_nonneg_of_memNonnegDom
      (memNonnegDom_iff_nonneg_and_memDomain.mpr ⟨hx0, hx'⟩)
    rw [signedPowerTransform_of_nonneg hx0, signedPowerTransform_of_nonneg hnn,
      powerTransform_powerTransform_neg hx']
  · have hx' := (memSignedDom_of_neg hx0 _ _).mp hx
    rw [signedPowerTransform_of_neg hx0,
      signedPowerTransform_of_neg
        (neg_lt_zero.mpr (powerTransform_pos_of_pos (neg_pos.mpr hx0) hx')),
      neg_neg, powerTransform_powerTransform_neg hx', neg_neg]

/-- `signedPowerTransform · λ₊ λ₋` is a bijection onto `{y | MemSignedDom y (-λ₊) (-λ₋)}`. -/
theorem bijOn_signedPowerTransform (lamPos lamNeg : EReal) :
    Set.BijOn (fun x ↦ signedPowerTransform x lamPos lamNeg)
      {x | MemSignedDom x lamPos lamNeg} {y | MemSignedDom y (-lamPos) (-lamNeg)} :=
  ⟨fun _ hx ↦ memSignedDom_signedPowerTransform_neg hx,
    (strictMonoOn_signedPowerTransform lamPos lamNeg).injOn,
    fun y hy ↦ ⟨signedPowerTransform y (-lamPos) (-lamNeg),
      by simpa using memSignedDom_signedPowerTransform_neg hy,
      by simpa using signedPowerTransform_self_inverse hy⟩⟩

/-! ### 2. First and Second Derivatives of `signedPowerTransform` (L285–297) -/

/-- Derivative of `signedPowerTransform · λ₊ λ₋` at `x > 0` in `MemDomain x λ₊`. -/
theorem hasDerivAt_signedPowerTransform_of_pos {x : ℝ} {lamPos lamNeg : EReal}
    (hx0 : 0 < x) (hx : MemDomain x lamPos) :
    HasDerivAt (fun z ↦ signedPowerTransform z lamPos lamNeg) (powerTransformDeriv x lamPos) x :=
  (hasDerivAt_powerTransform hx).congr_of_eventuallyEq
    ((eventually_gt_nhds hx0).mono fun _ hz ↦ signedPowerTransform_of_nonneg hz.le _ _)

/-- Evaluation of `deriv (signedPowerTransform · λ₊ λ₋) x` for `x > 0`. -/
theorem deriv_signedPowerTransform_of_pos {x : ℝ} {lamPos lamNeg : EReal}
    (hx0 : 0 < x) (hx : MemDomain x lamPos) :
    deriv (fun z ↦ signedPowerTransform z lamPos lamNeg) x = powerTransformDeriv x lamPos :=
  (hasDerivAt_signedPowerTransform_of_pos hx0 hx).deriv

/-- Derivative of `signedPowerTransform · λ₊ λ₋` at `x < 0` in `MemDomain (-x) λ₋`. -/
theorem hasDerivAt_signedPowerTransform_of_neg {x : ℝ} {lamPos lamNeg : EReal}
    (hx0 : x < 0) (hx : MemDomain (-x) lamNeg) :
    HasDerivAt (fun z ↦ signedPowerTransform z lamPos lamNeg)
      (powerTransformDeriv (-x) lamNeg) x := by
  have hd : HasDerivAt (fun z ↦ -powerTransform (-z) lamNeg) (powerTransformDeriv (-x) lamNeg)
      x := by simpa using ((hasDerivAt_powerTransform hx).comp x (hasDerivAt_id' x).neg).fun_neg
  exact hd.congr_of_eventuallyEq
    ((eventually_lt_nhds hx0).mono fun _ hz ↦ signedPowerTransform_of_neg hz _ _)

/-- Evaluation of `deriv (signedPowerTransform · λ₊ λ₋) x` for `x < 0`. -/
theorem deriv_signedPowerTransform_of_neg {x : ℝ} {lamPos lamNeg : EReal}
    (hx0 : x < 0) (hx : MemDomain (-x) lamNeg) :
    deriv (fun z ↦ signedPowerTransform z lamPos lamNeg) x = powerTransformDeriv (-x) lamNeg :=
  (hasDerivAt_signedPowerTransform_of_neg hx0 hx).deriv

/-- At `x = 0`, `signedPowerTransform` is differentiable with derivative `1` for all `λ₊, λ₋`. -/
theorem hasDerivAt_signedPowerTransform_zero (lamPos lamNeg : EReal) :
    HasDerivAt (fun z ↦ signedPowerTransform z lamPos lamNeg) 1 0 := by
  have hRight : HasDerivWithinAt (fun z ↦ signedPowerTransform z lamPos lamNeg) 1 (Ici 0) 0 := by
    have hp : HasDerivWithinAt (fun z ↦ powerTransform z lamPos) 1 (Ici 0) 0 := by
      simpa using (hasDerivAt_powerTransform (memDomain_zero_left lamPos)).hasDerivWithinAt
    exact hp.congr_of_mem (fun _ hz ↦ signedPowerTransform_of_nonneg (mem_Ici.mp hz) _ _)
      (by simp)
  have hLeft : HasDerivWithinAt (fun z ↦ signedPowerTransform z lamPos lamNeg) 1 (Iic 0) 0 := by
    have h0 : HasDerivAt (fun z ↦ powerTransform z lamNeg) 1 (-(0 : ℝ)) := by
      simpa using hasDerivAt_powerTransform (memDomain_zero_left lamNeg)
    have hcomp : HasDerivAt (fun z ↦ -powerTransform (-z) lamNeg) 1 (0 : ℝ) := by
      simpa using (h0.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg).fun_neg
    refine hcomp.hasDerivWithinAt.congr_of_mem (fun z hz ↦ ?_) (by simp)
    rcases eq_or_lt_of_le (mem_Iic.mp hz) with rfl | hlt
    · simp
    · exact signedPowerTransform_of_neg hlt _ _
  exact (hLeft.union hRight).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)

@[simp] theorem deriv_signedPowerTransform_zero (lamPos lamNeg : EReal) :
    deriv (fun z ↦ signedPowerTransform z lamPos lamNeg) 0 = 1 :=
  (hasDerivAt_signedPowerTransform_zero lamPos lamNeg).deriv

/-- Right-hand derivative of `∂_x f_±(·, λ₊, λ₋)` at `0` equals `erealSign λ₊`. -/
theorem hasDerivWithinAt_deriv_signedPowerTransform_Ici (lamPos lamNeg : EReal) :
    HasDerivWithinAt (deriv (fun z ↦ signedPowerTransform z lamPos lamNeg))
      (erealSign lamPos) (Ici 0) 0 := by
  have hev : deriv (fun z ↦ signedPowerTransform z lamPos lamNeg) =ᶠ[𝓝[Ici 0] 0]
      fun z ↦ powerTransformDeriv z lamPos := by
    filter_upwards [nhdsWithin_le_nhds ((isOpen_memDomain lamPos).mem_nhds
      (memDomain_zero_left lamPos)), self_mem_nhdsWithin] with z hdom hz
    rcases eq_or_lt_of_le (mem_Ici.mp hz) with rfl | hlt
    · simp
    · exact deriv_signedPowerTransform_of_pos hlt hdom
  exact ((hasDerivAt_powerTransformDeriv_zero lamPos).hasDerivWithinAt
    (s := Ici 0)).congr_of_eventuallyEq_of_mem hev (by simp)

/-- Left-hand derivative of `∂_x f_±(·, λ₊, λ₋)` at `0` equals `-erealSign λ₋`. -/
theorem hasDerivWithinAt_deriv_signedPowerTransform_Iic (lamPos lamNeg : EReal) :
    HasDerivWithinAt (deriv (fun z ↦ signedPowerTransform z lamPos lamNeg))
      (-erealSign lamNeg) (Iic 0) 0 := by
  have h0 : HasDerivAt (fun z ↦ powerTransformDeriv z lamNeg) (erealSign lamNeg) (-(0 : ℝ)) := by
    simpa using hasDerivAt_powerTransformDeriv_zero lamNeg
  have hcomp : HasDerivAt (fun z ↦ powerTransformDeriv (-z) lamNeg) (-erealSign lamNeg) 0 := by
    simpa [Function.comp_def] using h0.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg
  have hneg : {z : ℝ | MemDomain (-z) lamNeg} ∈ 𝓝 (0 : ℝ) :=
    (continuous_neg (G := ℝ)).continuousAt.preimage_mem_nhds
      (show {x : ℝ | MemDomain x lamNeg} ∈ 𝓝 (-(0 : ℝ)) by
        simpa using (isOpen_memDomain lamNeg).mem_nhds (memDomain_zero_left lamNeg))
  have hev : deriv (fun z ↦ signedPowerTransform z lamPos lamNeg) =ᶠ[𝓝[Iic 0] 0]
      fun z ↦ powerTransformDeriv (-z) lamNeg := by
    filter_upwards [nhdsWithin_le_nhds hneg, self_mem_nhdsWithin] with z hdom hz
    rcases eq_or_lt_of_le (mem_Iic.mp hz) with rfl | hlt
    · simp
    · exact deriv_signedPowerTransform_of_neg hlt hdom
  exact hcomp.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev (by simp)

/-- `f_±(·, λ₊, λ₋)` is twice differentiable at `0` iff `erealSign λ₋ = -erealSign λ₊`. -/
theorem differentiableAt_deriv_signedPowerTransform_zero_iff (lamPos lamNeg : EReal) :
    DifferentiableAt ℝ (deriv (fun z ↦ signedPowerTransform z lamPos lamNeg)) 0 ↔
      erealSign lamNeg = -erealSign lamPos := by
  constructor
  · intro hd
    have eqR := (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      ((hasDerivWithinAt_deriv_signedPowerTransform_Ici lamPos lamNeg).derivWithin
        (uniqueDiffWithinAt_Ici 0))
    have eqL := (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      ((hasDerivWithinAt_deriv_signedPowerTransform_Iic lamPos lamNeg).derivWithin
        (uniqueDiffWithinAt_Iic 0))
    linarith
  · intro hsign
    have hL := hasDerivWithinAt_deriv_signedPowerTransform_Iic lamPos lamNeg
    rw [hsign, neg_neg] at hL
    exact ((hL.union (hasDerivWithinAt_deriv_signedPowerTransform_Ici lamPos lamNeg)).hasDerivAt
      (by rw [Iic_union_Ici]; exact univ_mem)).differentiableAt

/-- Red antidiagonal (`λ₋ = -λ₊`): `f_±'(·, λ, -λ)` is differentiable at `0` with derivative
`erealSign λ` (L297). -/
theorem hasDerivAt_deriv_signedPowerTransform_antidiag (lam : EReal) :
    HasDerivAt (deriv (fun z ↦ signedPowerTransform z lam (-lam))) (erealSign lam) 0 := by
  have hL := hasDerivWithinAt_deriv_signedPowerTransform_Iic lam (-lam)
  rw [erealSign_neg, neg_neg] at hL
  exact (hL.union (hasDerivWithinAt_deriv_signedPowerTransform_Ici lam (-lam))).hasDerivAt
    (by rw [Iic_union_Ici]; exact univ_mem)

/-- Second derivative at `0` along `λ₋ = -λ₊` equals `erealSign λ ∈ {-1, 0, 1}`. -/
@[simp] theorem secondDeriv_signedPowerTransform_antidiag_zero (lam : EReal) :
    deriv (deriv (fun z ↦ signedPowerTransform z lam (-lam))) 0 = erealSign lam :=
  (hasDerivAt_deriv_signedPowerTransform_antidiag lam).deriv

/-- The second derivative at `0` on the antidiagonal `λ₋ = -λ₊` is bounded in `[-1, 1]`. -/
theorem abs_secondDeriv_signedPowerTransform_antidiag_le_one (lam : EReal) :
    |deriv (deriv (fun z ↦ signedPowerTransform z lam (-lam))) 0| ≤ 1 := by
  rw [secondDeriv_signedPowerTransform_antidiag_zero, erealSign_def]; split_ifs <;> norm_num

/-- Blue diagonal (`λ₋ = λ₊ ≠ 0`): `f_±(·, λ, λ)` is `C¹` at `0` but not twice differentiable at
`0` (L297). -/
theorem not_differentiableAt_deriv_signedPowerTransform_diag {lam : EReal} (hlam : lam ≠ 0) :
    ¬ DifferentiableAt ℝ (deriv (fun z ↦ signedPowerTransform z lam lam)) 0 := by
  rw [differentiableAt_deriv_signedPowerTransform_zero_iff]
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · rw [erealSign_of_neg hneg]; norm_num
  · exact absurd rfl hlam
  · rw [erealSign_of_pos hpos]; norm_num

/-! ### 3. Special Cases (`sign.pdf`) and Yeo-Johnson Comparison (L292–303) -/

/-- `(λ₊ = 0, λ₋ = -∞)` yields the ELU activation `Real.elu 1` (L296, Figure `sign`). -/
theorem signedPowerTransform_elu (x : ℝ) :
    signedPowerTransform x (0 : EReal) ⊥ = Real.elu 1 x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [signedPowerTransform_of_nonneg hx, powerTransform_zero_param, Real.elu_of_nonneg hx]
  · rw [signedPowerTransform_of_neg hx, powerTransform_bot, neg_sub, Real.elu_of_neg hx, one_mul,
      neg_neg]

/-- `(λ₊ = 1, λ₋ = -∞)` yields `exp(x) - 1` (L296, Figure `sign`). -/
theorem signedPowerTransform_exp_sub_one (x : ℝ) :
    signedPowerTransform x (1 : EReal) ⊥ = Real.exp x - 1 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [signedPowerTransform_of_nonneg hx, powerTransform_one]
  · rw [signedPowerTransform_of_neg hx, powerTransform_bot, neg_sub, neg_neg]

/-- Domain characterization for `(λ₊ = -1, λ₋ = +∞)`: `MemSignedDom x (-1) ⊤ ↔ -1 < x`. -/
theorem memSignedDom_neg_one_top (x : ℝ) : MemSignedDom x (-1 : EReal) ⊤ ↔ -1 < x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [memSignedDom_of_nonneg hx, memDomain_neg_one]
  · rw [memSignedDom_of_neg hx, memDomain_top]; constructor <;> intro h <;> linarith

/-- `(λ₊ = -1, λ₋ = +∞)` yields `log(1 + x)` (L296, Figure `sign`). -/
theorem signedPowerTransform_log_one_add (x : ℝ) :
    signedPowerTransform x (-1 : EReal) ⊤ = Real.log (1 + x) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [signedPowerTransform_of_nonneg hx, powerTransform_neg_one]
  · rw [signedPowerTransform_of_neg hx, powerTransform_top, neg_neg, sub_neg_eq_add]

/-- On its true domain `-1 < x`, `signedPowerTransform · (-1) ⊤` differentiates as `log (1 + x)`. -/
theorem hasDerivAt_signedPowerTransform_neg_one_top {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun z ↦ signedPowerTransform z (-1 : EReal) ⊤) (1 + x)⁻¹ x := by
  simp_rw [signedPowerTransform_log_one_add]
  simpa using ((hasDerivAt_id' x).const_add 1).log (by linarith)

/-- `(λ₊ = 0, λ₋ = 0)` yields the identity `x` (Figure `sign`). -/
theorem signedPowerTransform_id (x : ℝ) : signedPowerTransform x (0 : EReal) (0 : EReal) = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [signedPowerTransform_of_nonneg hx, powerTransform_zero_param]
  · rw [signedPowerTransform_of_neg hx, powerTransform_zero_param, neg_neg]

/-- Yeo-Johnson power transform `ψ(x, λ)` (L298–302, Figure `yeo_johnson`). -/
@[nolint defsWithUnderscore]
def yeoJohnson (x lam : ℝ) : ℝ :=
  if 0 ≤ x then
    if lam = 0 then Real.log (1 + x) else ((1 + x) ^ lam - 1) / lam
  else
    if lam = 2 then -Real.log (1 - x) else -((1 - x) ^ (2 - lam) - 1) / (2 - lam)

/-- Definitional unfolding of `yeoJohnson`. -/
theorem yeoJohnson_def (x lam : ℝ) :
    yeoJohnson x lam =
      if 0 ≤ x then if lam = 0 then Real.log (1 + x) else ((1 + x) ^ lam - 1) / lam
      else if lam = 2 then -Real.log (1 - x) else -((1 - x) ^ (2 - lam) - 1) / (2 - lam) := by
  rfl

@[simp] theorem yeoJohnson_zero_left (lam : ℝ) : yeoJohnson 0 lam = 0 := by
  simp only [yeoJohnson_def, le_refl, ↓reduceIte, add_zero, Real.log_one, Real.one_rpow, sub_self,
    zero_div, ite_self]

theorem yeoJohnson_nonneg_zero {x : ℝ} (hx : 0 ≤ x) : yeoJohnson x 0 = Real.log (1 + x) := by
  simp [yeoJohnson_def, hx]

theorem yeoJohnson_nonneg_ne_zero {x lam : ℝ} (hx : 0 ≤ x) (hlam : lam ≠ 0) :
    yeoJohnson x lam = ((1 + x) ^ lam - 1) / lam := by simp [yeoJohnson_def, hx, hlam]

theorem yeoJohnson_neg_two {x : ℝ} (hx : x < 0) : yeoJohnson x 2 = -Real.log (1 - x) := by
  simp [yeoJohnson_def, not_le.mpr hx]

theorem yeoJohnson_neg_ne_two {x lam : ℝ} (hx : x < 0) (hlam : lam ≠ 2) :
    yeoJohnson x lam = -((1 - x) ^ (2 - lam) - 1) / (2 - lam) := by
  simp [yeoJohnson_def, not_le.mpr hx, hlam]

/-- At `λ = 1`, Yeo-Johnson reduces to the identity `yeoJohnson x 1 = x` (Figure `yeo_johnson`). -/
@[simp] theorem yeoJohnson_one (x : ℝ) : yeoJohnson x 1 = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [yeoJohnson_nonneg_ne_zero hx one_ne_zero]; norm_num
  · rw [yeoJohnson_neg_ne_two hx (by norm_num)]; norm_num

private lemma hasDerivAt_one_add_rpow (x p : ℝ) (hx : 0 < 1 + x) :
    HasDerivAt (fun z ↦ (1 + z) ^ p) (p * (1 + x) ^ (p - 1)) x := by
  simpa using (((hasDerivAt_id' x).const_add 1).rpow_const (Or.inl hx.ne')).congr_deriv (by ring)

private lemma hasDerivAt_one_sub_rpow (x p : ℝ) (hx : 0 < 1 - x) :
    HasDerivAt (fun z ↦ (1 - z) ^ p) (-p * (1 - x) ^ (p - 1)) x :=
  (by simpa using ((hasDerivAt_id' x).const_sub 1).rpow_const (Or.inl hx.ne') :
    HasDerivAt (fun z ↦ (1 - z) ^ p) (p * (1 - x) ^ (p - 1) * (-1)) x).congr_deriv (by ring)

/-- Derivative of `yeoJohnson · lam` at `x > 0` equals `(1 + x) ^ (lam - 1)`. -/
theorem hasDerivAt_yeoJohnson_of_pos {x : ℝ} (hx : 0 < x) (lam : ℝ) :
    HasDerivAt (fun z ↦ yeoJohnson z lam) ((1 + x) ^ (lam - 1)) x := by
  by_cases h0 : lam = 0
  · subst h0
    have hd : HasDerivAt (fun z ↦ Real.log (1 + z)) ((1 + x) ^ ((0 : ℝ) - 1)) x := by
      rw [zero_sub, Real.rpow_neg_one]
      simpa using ((hasDerivAt_id' x).const_add 1).log (by linarith)
    exact hd.congr_of_eventuallyEq
      ((eventually_gt_nhds hx).mono fun _ hz ↦ yeoJohnson_nonneg_zero hz.le)
  · exact ((((hasDerivAt_one_add_rpow x lam (by linarith)).sub_const 1).div_const lam).congr_deriv
      (by field_simp [h0])).congr_of_eventuallyEq
        ((eventually_gt_nhds hx).mono fun _ hz ↦ yeoJohnson_nonneg_ne_zero hz.le h0)

/-- Derivative of `yeoJohnson · lam` at `x < 0` equals `(1 - x) ^ (1 - lam)`. -/
theorem hasDerivAt_yeoJohnson_of_neg {x : ℝ} (hx : x < 0) (lam : ℝ) :
    HasDerivAt (fun z ↦ yeoJohnson z lam) ((1 - x) ^ (1 - lam)) x := by
  by_cases h2 : lam = 2
  · subst h2
    have hd : HasDerivAt (fun z ↦ -Real.log (1 - z)) ((1 - x) ^ ((1 : ℝ) - 2)) x := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      exact ((((hasDerivAt_id' x).const_sub 1).log (by linarith)).fun_neg).congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq ((eventually_lt_nhds hx).mono fun _ hz ↦ yeoJohnson_neg_two hz)
  · have hne : 2 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have hd : HasDerivAt (fun z ↦ -((1 - z) ^ (2 - lam) - 1) / (2 - lam))
        ((1 - x) ^ (1 - lam)) x := by
      refine ((((hasDerivAt_one_sub_rpow x (2 - lam) (by linarith)).sub_const 1).fun_neg).div_const
        (2 - lam)).congr_deriv ?_
      rw [show 2 - lam - 1 = 1 - lam by ring]; field_simp [hne]
    exact hd.congr_of_eventuallyEq
      ((eventually_lt_nhds hx).mono fun _ hz ↦ yeoJohnson_neg_ne_two hz h2)

/-- First derivative of `yeoJohnson` at `0` equals `1`. -/
theorem hasDerivAt_yeoJohnson_zero (lam : ℝ) : HasDerivAt (fun z ↦ yeoJohnson z lam) 1 0 := by
  have hR : HasDerivWithinAt (fun z ↦ yeoJohnson z lam) 1 (Ici 0) 0 := by
    by_cases h0 : lam = 0
    · subst h0
      exact (by simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num) :
        HasDerivAt (fun z ↦ Real.log (1 + z)) 1 0).hasDerivWithinAt.congr_of_mem
          (fun z hz ↦ yeoJohnson_nonneg_zero (mem_Ici.mp hz)) (by simp)
    · exact ((((hasDerivAt_one_add_rpow 0 lam (by norm_num)).sub_const 1).div_const
        lam).congr_deriv (by simp [h0])).hasDerivWithinAt.congr_of_mem
          (fun z hz ↦ yeoJohnson_nonneg_ne_zero (mem_Ici.mp hz) h0) (by simp)
  have hL : HasDerivWithinAt (fun z ↦ yeoJohnson z lam) 1 (Iic 0) 0 := by
    by_cases h2 : lam = 2
    · subst h2
      refine (by simpa using (((hasDerivAt_id' (0 : ℝ)).const_sub 1).log
        (by norm_num)).fun_neg :
          HasDerivAt (fun z ↦ -Real.log (1 - z)) 1 0).hasDerivWithinAt.congr_of_mem
            (fun z hz ↦ ?_) (by simp)
      rcases eq_or_lt_of_le (mem_Iic.mp hz) with rfl | hlt <;> [simp; exact yeoJohnson_neg_two hlt]
    · refine (((((hasDerivAt_one_sub_rpow 0 (2 - lam) (by norm_num)).sub_const
        1).fun_neg).div_const (2 - lam)).congr_deriv
          (by simp [sub_ne_zero.mpr (Ne.symm h2)])).hasDerivWithinAt.congr_of_mem
            (fun z hz ↦ ?_) (by simp)
      rcases eq_or_lt_of_le (mem_Iic.mp hz) with rfl | hlt
      · simp
      · exact yeoJohnson_neg_ne_two hlt h2
  exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)

@[simp] theorem deriv_yeoJohnson_zero (lam : ℝ) : deriv (fun z ↦ yeoJohnson z lam) 0 = 1 :=
  (hasDerivAt_yeoJohnson_zero lam).deriv

/-- Derivative of `∂_x yeoJohnson(·, λ)` at `0` equals `λ - 1` (unnormalized, L302). -/
theorem hasDerivAt_deriv_yeoJohnson_zero (lam : ℝ) :
    HasDerivAt (deriv (fun z ↦ yeoJohnson z lam)) (lam - 1) 0 := by
  have hR : HasDerivWithinAt (deriv (fun z ↦ yeoJohnson z lam)) (lam - 1) (Ici 0) 0 := by
    refine (by simpa using hasDerivAt_one_add_rpow 0 (lam - 1) (by norm_num) :
      HasDerivAt (fun z ↦ (1 + z) ^ (lam - 1)) (lam - 1) 0).hasDerivWithinAt.congr_of_mem
        (fun z hz ↦ ?_) (by simp)
    rcases eq_or_lt_of_le (mem_Ici.mp hz) with rfl | hlt <;>
      [simp; exact (hasDerivAt_yeoJohnson_of_pos hlt lam).deriv]
  have hL : HasDerivWithinAt (deriv (fun z ↦ yeoJohnson z lam)) (lam - 1) (Iic 0) 0 := by
    refine (by simpa [show -(1 - lam) = lam - 1 by ring] using
      hasDerivAt_one_sub_rpow 0 (1 - lam) (by norm_num) :
        HasDerivAt (fun z ↦ (1 - z) ^ (1 - lam)) (lam - 1) 0).hasDerivWithinAt.congr_of_mem
          (fun z hz ↦ ?_) (by simp)
    rcases eq_or_lt_of_le (mem_Iic.mp hz) with rfl | hlt <;>
      [simp; exact (hasDerivAt_yeoJohnson_of_neg hlt lam).deriv]
  exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)

/-- Second derivative of Yeo-Johnson at `0` is `λ - 1` (not normalized to `{-1, 0, 1}`). -/
@[simp] theorem secondDeriv_yeoJohnson_zero (lam : ℝ) :
    deriv (deriv (fun z ↦ yeoJohnson z lam)) 0 = lam - 1 :=
  (hasDerivAt_deriv_yeoJohnson_zero lam).deriv

/-- Unlike `signedPowerTransform`, `|ψ''(0, λ)| → +∞` as `λ → +∞` (L302, `yeo_johnson.pdf`). -/
theorem tendsto_abs_secondDeriv_yeoJohnson_zero_atTop :
    Tendsto (fun lam : ℝ ↦ |deriv (deriv (fun z ↦ yeoJohnson z lam)) 0|) atTop atTop := by
  simp_rw [secondDeriv_yeoJohnson_zero]
  exact tendsto_abs_atTop_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)

/-- Unlike `signedPowerTransform`, `|ψ''(0, λ)| → +∞` as `λ → -∞` (L302, `yeo_johnson.pdf`). -/
theorem tendsto_abs_secondDeriv_yeoJohnson_zero_atBot :
    Tendsto (fun lam : ℝ ↦ |deriv (deriv (fun z ↦ yeoJohnson z lam)) 0|) atBot atTop := by
  simp_rw [secondDeriv_yeoJohnson_zero]
  exact tendsto_abs_atBot_atTop.comp (tendsto_id.atBot_add tendsto_const_nhds)

/-! ### 4. Activation Function Identities (Equation 28, L307–316) -/

/-- Softplus identity via `signedPowerTransform`, valid for all `x : ℝ` and `lamNeg : EReal`. -/
theorem softplus_eq_signedPowerTransform (x : ℝ) (lamNeg : EReal) :
    Real.softplus x =
      signedPowerTransform (signedPowerTransform x (1 : EReal) ⊥ + 1) (-1 : EReal) lamNeg := by
  rw [signedPowerTransform_exp_sub_one, sub_add_cancel,
    signedPowerTransform_of_nonneg (Real.exp_pos x).le, powerTransform_neg_one, Real.softplus_def,
    add_comm]

/-- Softplus identity via `powerTransform`, valid for all `x : ℝ` (Eq. 28, right column). -/
theorem softplus_eq_powerTransform (x : ℝ) :
    Real.softplus x = powerTransform (1 + powerTransform x (1 : EReal)) (-1 : EReal) := by
  rw [powerTransform_one, show 1 + (Real.exp x - 1) = Real.exp x by ring,
    powerTransform_neg_one, Real.softplus_def, add_comm]

private lemma sigmoid_exp_algebra (x : ℝ) :
    Real.sigmoid x = (1 / 2 : ℝ) * (2 * (2 * Real.exp x) / (2 * Real.exp x + 2)) := by
  rw [Real.sigmoid_def, Real.exp_neg]; field_simp [(Real.exp_pos x).ne']

/-- Sigmoid identity via `signedPowerTransform`, valid for all `x : ℝ` and `lamNeg : EReal`. -/
theorem sigmoid_eq_signedPowerTransform (x : ℝ) (lamNeg : EReal) :
    Real.sigmoid x = (1 / 2 : ℝ) * signedPowerTransform
      (signedPowerTransform (x + Real.log 2) (1 : EReal) ⊥ + 1) (-2 : EReal) lamNeg := by
  have hexp : Real.exp (x + Real.log 2) = 2 * Real.exp x := by
    rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm]
  have hpos : 0 < 2 * Real.exp x := mul_pos (by norm_num) (Real.exp_pos x)
  rw [signedPowerTransform_exp_sub_one, sub_add_cancel, hexp,
    signedPowerTransform_of_nonneg hpos.le, powerTransform_neg_two (by linarith),
    ← sigmoid_exp_algebra]

/-- Sigmoid identity via `powerTransform`, valid for all `x : ℝ` (Eq. 28, right column). -/
theorem sigmoid_eq_powerTransform (x : ℝ) :
    Real.sigmoid x =
      (1 / 2 : ℝ) * powerTransform (1 + powerTransform (x + Real.log 2) (1 : EReal)) (-2 : EReal) :=
  by
  have hexp : Real.exp (x + Real.log 2) = 2 * Real.exp x := by
    rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm]
  have hpos : 0 < 2 * Real.exp x := mul_pos (by norm_num) (Real.exp_pos x)
  rw [powerTransform_one, show 1 + (Real.exp (x + Real.log 2) - 1) = 2 * Real.exp x by linarith,
    powerTransform_neg_two (by linarith), ← sigmoid_exp_algebra]

private lemma tanh_exp_algebra (x : ℝ) :
    Real.tanh x = (1 / 2 : ℝ) * (2 * (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1)) := by
  rw [Real.tanh_eq, show 2 * x = x + x by ring, Real.exp_add, Real.exp_neg]
  field_simp [(Real.exp_pos x).ne']

/-- Hyperbolic tangent identity via `signedPowerTransform`, valid for all `x : ℝ` (Eq. 28). -/
theorem tanh_eq_signedPowerTransform (x : ℝ) :
    Real.tanh x = (1 / 2 : ℝ) *
      signedPowerTransform (signedPowerTransform (2 * x) (1 : EReal) ⊥) (-2 : EReal) (2 : EReal) :=
  by
  rw [signedPowerTransform_exp_sub_one]
  rcases le_or_gt 0 x with hx | hx
  · rw [signedPowerTransform_of_nonneg (by linarith [Real.one_le_exp (by linarith : 0 ≤ 2 * x)]),
      powerTransform_neg_two (by linarith [Real.exp_pos (2 * x)]),
      show Real.exp (2 * x) - 1 + 2 = Real.exp (2 * x) + 1 by ring, ← tanh_exp_algebra]
  · rw [signedPowerTransform_of_neg
        (by linarith [Real.exp_lt_one_iff.mpr (by linarith : 2 * x < 0)]), neg_sub,
      powerTransform_two (by linarith [Real.exp_pos (2 * x)]),
      show 2 - (1 - Real.exp (2 * x)) = Real.exp (2 * x) + 1 by ring, tanh_exp_algebra]
    ring

/-- Hyperbolic tangent identity via `powerTransform`, valid for all `x : ℝ` (Eq. 28). -/
theorem tanh_eq_powerTransform (x : ℝ) :
    Real.tanh x =
      (1 / 2 : ℝ) * powerTransform (powerTransform (2 * x) (1 : EReal)) (-2 : EReal) := by
  rw [powerTransform_one, powerTransform_neg_two (by linarith [Real.exp_pos (2 * x)]),
    show Real.exp (2 * x) - 1 + 2 = Real.exp (2 * x) + 1 by ring, ← tanh_exp_algebra]

/-! ### 5. ReLU Equation (28) Counterexamples and Sharp Repairs (L313–317) -/

/-- Counterexample (Eq. 28, middle column): ReLU does not agree unconditionally with
`2 - f_±(f_±(2 - x, 2, λ₋), -2, -λ₋)` (witness `x = -1`, `λ₋ = 0`; avoids `/ 0`). -/
theorem not_relu_eq_signedPowerTransform :
    ∃ x : ℝ, ∃ lamNeg : EReal, Real.relu x ≠
      2 - signedPowerTransform (signedPowerTransform (2 - x) (2 : EReal) lamNeg)
        (-2 : EReal) (-lamNeg) := by
  refine ⟨-1, (0 : EReal), ?_⟩
  have h1 : signedPowerTransform ((2 : ℝ) - -1) (2 : EReal) (0 : EReal) = -6 := by
    rw [signedPowerTransform_of_nonneg (by norm_num), powerTransform_two (by norm_num)]; norm_num
  rw [Real.relu_of_nonpos (by norm_num), h1, signedPowerTransform_of_neg (by norm_num), neg_zero,
    powerTransform_zero_param]
  norm_num

/-- Counterexample (L317): even restricted to `0 < x`, the middle column of Eq. (28)
does NOT hold for every `λ₋` (witness `x = 5`, `λ₋ = 2`; avoids `/ 0`). -/
theorem not_relu_eq_signedPowerTransform_of_pos :
    ∃ x : ℝ, 0 < x ∧ ∃ lamNeg : EReal, Real.relu x ≠
      2 - signedPowerTransform (signedPowerTransform (2 - x) (2 : EReal) lamNeg)
        (-2 : EReal) (-lamNeg) := by
  refine ⟨5, by norm_num, (2 : EReal), ?_⟩
  have h1 : signedPowerTransform ((2 : ℝ) - 5) (2 : EReal) (2 : EReal) = 6 := by
    rw [signedPowerTransform_of_neg (by norm_num), show -((2 : ℝ) - 5) = 3 by norm_num,
      powerTransform_two (by norm_num)]
    norm_num
  rw [Real.relu_of_nonneg (by norm_num), h1, signedPowerTransform_of_nonneg (by norm_num),
    powerTransform_neg_two (by norm_num)]
  norm_num

/-- Counterexample (Eq. 28, right column): ReLU does not agree unconditionally with
`2 - f(f(2 - x, 2), -2)` (witness `x = -1`; avoids `/ 0`). -/
theorem not_relu_eq_powerTransform :
    ∃ x : ℝ, Real.relu x ≠
      2 - powerTransform (powerTransform (2 - x) (2 : EReal)) (-2 : EReal) := by
  refine ⟨-1, ?_⟩
  have h1 : powerTransform ((2 : ℝ) - -1) (2 : EReal) = -6 := by
    rw [powerTransform_two (by norm_num)]; norm_num
  rw [Real.relu_of_nonpos (by norm_num), h1, powerTransform_neg_two (by norm_num)]
  norm_num

/-- Sharp repair (Eq. 28, middle column): holds for `0 < x` whenever `x ≤ 2` or
`MemDomain (x - 2) λ₋`. -/
theorem relu_eq_signedPowerTransform_of_pos {x : ℝ} {lamNeg : EReal}
    (hx : 0 < x) (hdom : x ≤ 2 ∨ MemDomain (x - 2) lamNeg) :
    Real.relu x =
      2 - signedPowerTransform (signedPowerTransform (2 - x) (2 : EReal) lamNeg)
        (-2 : EReal) (-lamNeg) := by
  have hmem : MemSignedDom (2 - x) (2 : EReal) lamNeg := by
    rcases le_or_gt x 2 with hx2 | hx2
    · rw [memSignedDom_of_nonneg (sub_nonneg.mpr hx2),
        show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
        memDomain_coe_pos_ne_one (by norm_num) (by norm_num)]
      linarith
    · rw [memSignedDom_of_neg (sub_neg.mpr hx2), neg_sub]
      exact hdom.resolve_left (not_le.mpr hx2)
  rw [signedPowerTransform_self_inverse hmem, Real.relu_of_nonneg hx.le]; ring

/-- Corollary: for any `λ₋ ≤ 1`, the middle-column ReLU identity holds for all `0 < x`. -/
theorem relu_eq_signedPowerTransform_of_pos_of_le_one {x : ℝ} {lamNeg : EReal}
    (hx : 0 < x) (hlam : lamNeg ≤ 1) :
    Real.relu x =
      2 - signedPowerTransform (signedPowerTransform (2 - x) (2 : EReal) lamNeg)
        (-2 : EReal) (-lamNeg) := by
  refine relu_eq_signedPowerTransform_of_pos hx ?_
  rcases le_or_gt x 2 with hx2 | hx2
  · exact Or.inl hx2
  · refine Or.inr (memDomain_of_memNonnegDom
      ((memNonnegDom_iff _ _).mpr ⟨sub_nonneg.mpr hx2.le, ?_⟩))
    rw [nonnegUpperBound_of_le_one hlam]; exact EReal.coe_lt_top (x - 2)

/-- Sharp repair (Eq. 28, right column): holds for all `0 < x` since `(-∞, 2) = MemDomain · 2`. -/
theorem relu_eq_powerTransform_of_pos {x : ℝ} (hx : 0 < x) :
    Real.relu x = 2 - powerTransform (powerTransform (2 - x) (2 : EReal)) (-2 : EReal) := by
  have hdom : MemDomain (2 - x) (2 : EReal) := by
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
      memDomain_coe_pos_ne_one (by norm_num) (by norm_num)]
    linarith
  rw [powerTransform_powerTransform_neg hdom, Real.relu_of_nonneg hx.le]; ring

/-- As `y → +∞`, `2 - f(y, -2) → 0`. -/
theorem tendsto_two_sub_powerTransform_neg_two_atTop :
    Tendsto (fun y : ℝ ↦ 2 - powerTransform y (-2 : EReal)) atTop (𝓝 0) := by
  have hev : (fun y : ℝ ↦ 2 - powerTransform y (-2 : EReal)) =ᶠ[atTop]
      fun y : ℝ ↦ 4 * (y + 2)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [powerTransform_neg_two (by linarith)]; field_simp [(by linarith : y + 2 ≠ 0)]; ring
  refine Tendsto.congr' hev.symm ?_
  simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
    (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds))

/-- As `u → 2⁻`, `2 - f(f(u, 2), -2) → 0`. -/
theorem tendsto_relu_powerTransform_nhdsLT_two :
    Tendsto (fun u : ℝ ↦ 2 - powerTransform (powerTransform u (2 : EReal)) (-2 : EReal))
      (𝓝[<] 2) (𝓝 0) := by
  have h2 : (2 : ℝ) / ((2 : ℝ) - 1) = 2 := by norm_num
  exact tendsto_two_sub_powerTransform_neg_two_atTop.comp
    (h2 ▸ tendsto_powerTransform_nhdsLT_of_one_lt (by norm_num : (1 : ℝ) < 2))

/-- Clamping recovery for all `x : ℝ`: clamping `min (2 - x) c` with `c → 2⁻` recovers
`Real.relu x` everywhere (mirroring Section 9's domain clamping, L428). -/
theorem tendsto_clamped_relu_eq (x : ℝ) :
    Tendsto
      (fun c : ℝ ↦ 2 - powerTransform (powerTransform (min (2 - x) c) (2 : EReal)) (-2 : EReal))
      (𝓝[<] 2) (𝓝 (Real.relu x)) := by
  rcases lt_or_ge 0 x with hx | hx
  · refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
    filter_upwards [Ioo_mem_nhdsLT (by linarith : 2 - x < 2)] with c hc
    rw [min_eq_left hc.1.le, ← relu_eq_powerTransform_of_pos hx]
  · rw [Real.relu_of_nonpos hx]
    refine tendsto_relu_powerTransform_nhdsLT_two.congr' (EventuallyEq.symm ?_)
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [min_eq_right (le_trans (mem_Iio.mp hc).le (by linarith))]

end Papers.arxiv_2502_10647
