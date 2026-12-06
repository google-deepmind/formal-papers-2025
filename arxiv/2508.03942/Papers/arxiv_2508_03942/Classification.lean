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
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate Transformation, Full Sliding Flow, and Six-Case Switching Classification

Formalizes the moving fast coordinate transformation `y_{new} = -g_y^0 y_{old} - g_x^0 x`, the
truncated full vector fields `F_±` and affine sliding vector field `F_s(x, y) = b_s + A_s (x, y)`
on the switching hyperplane `ℋ₀`, the characterization of attracting versus repelling sliding in
terms of `(T_+, T_-)`, and the six-case switching signature classification of Table 1 together with
`+`/`-` duality and concrete planar-slow / scalar-fast realizations for all six cases.

## Main declarations

* `Papers.arxiv_2508_03942.LinearizedSlowFast.exists_switchFun_eq_zero`: every `y ∈ F` admits a
  slow coordinate `x ∈ E` with `H(x, y) = 0`.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.toMovingFast`,
  `LinearizedSlowFast.fromMovingFast`, `LinearizedSlowFast.hasDerivAt_toMovingFast`: inverse
  moving fast coordinate maps and ODE transformation into Eq. (37).
* `Papers.arxiv_2508_03942.LinearizedSlowFast.isFilippovAttracting_truncated_iff`,
  `LinearizedSlowFast.isFilippovEscaping_truncated_iff`: attracting and repelling sliding
  conditions Eq. (41) and Eq. (42) on `ℋ₀`.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.fullSlidingAlpha`,
  `LinearizedSlowFast.fullSlidingVec`, `LinearizedSlowFast.fullSlidingVec_eq_affine`,
  `LinearizedSlowFast.switchFun_fullSlidingVec_eq_zero`,
  `LinearizedSlowFast.fullSlidingLin_apply_fst_zero`: full truncated Filippov sliding weight,
  affine decomposition Eq. (45), tangency to `ℋ₀`, and `n`-dimensional
  nullspace `{(x, 0) : x ∈ E}` of `A_s`.
* `Papers.arxiv_2508_03942.SwitchingSignature`,
  `Papers.arxiv_2508_03942.LinearizedSlowFast.existsUnique_switchingSignature`,
  `Papers.arxiv_2508_03942.LinearizedSlowFast.swapPlusMinus`: six-case classification of
  Table 1, uniqueness under non-degeneracy, `+`/`-` symmetry, and explicit realizations.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 3 (Eqs. (37)–(45)), Section 4
  (Eq. (51) and Table 1), and Section 5 (`main.tex:924`).
-/

public section

namespace Papers.arxiv_2508_03942

/-- Six possible vertical orderings of the tangency levels `T_±` and slow-manifold levels `S_±`
compatible with reduced attracting sliding (`T_+ < S_+` and `S_- < T_-`), classifying the local
switching topologies near `ℋ₀` (Table 1, Section 4). -/
inductive SwitchingSignature where
  /-- `S_- < T_- < T_+ < S_+` (Table 1, row 1): repelling sliding segment; switches `+-`, `-+`. -/
  | repellingPM
  /-- `S_- < T_+ < T_- < S_+` (Table 1, row 2): attracting sliding segment; all switches. -/
  | attractingFull
  /-- `T_+ < S_- < T_- < S_+` (Table 1, row 3): attracting sliding with `-`-side excursions. -/
  | attractingMinus
  /-- `T_+ < S_- < S_+ < T_-` (Table 1, row 4): permanent attracting sliding (`S_- < S_+`). -/
  | attractingCenterOuter
  /-- `T_+ < S_+ < S_- < T_-` (Table 1, row 5): permanent attracting sliding (`S_+ < S_-`). -/
  | attractingCenterInner
  /-- `S_- < T_+ < S_+ < T_-` (Table 1, row 6): attracting sliding with `+`-side excursions. -/
  | attractingPlus
  deriving DecidableEq, Repr

namespace SwitchingSignature

/-- Whether the sliding segment between `T_+` and `T_-` is repelling (middle column of Table 1). -/
def isRepelling : SwitchingSignature → Bool
  | repellingPM => true
  | attractingFull => false
  | attractingMinus => false
  | attractingCenterOuter => false
  | attractingCenterInner => false
  | attractingPlus => false

@[simp]
theorem isRepelling_repellingPM : repellingPM.isRepelling = true := by
  dsimp [isRepelling]

@[simp]
theorem isRepelling_attractingFull : attractingFull.isRepelling = false := by
  dsimp [isRepelling]

@[simp]
theorem isRepelling_attractingMinus : attractingMinus.isRepelling = false := by
  dsimp [isRepelling]

@[simp]
theorem isRepelling_attractingCenterOuter : attractingCenterOuter.isRepelling = false := by
  dsimp [isRepelling]

@[simp]
theorem isRepelling_attractingCenterInner : attractingCenterInner.isRepelling = false := by
  dsimp [isRepelling]

@[simp]
theorem isRepelling_attractingPlus : attractingPlus.isRepelling = false := by
  dsimp [isRepelling]

theorem isRepelling_eq_true_iff (s : SwitchingSignature) :
    s.isRepelling = true ↔ s = repellingPM := by
  cases s <;> simp

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Strict ordering condition on `(T_+, T_-, S_+, S_-)` defining each of the six rows of
Table 1. -/
def holds (L : LinearizedSlowFast E F) : SwitchingSignature → Prop
  | repellingPM => L.SMinus < L.TMinus ∧ L.TMinus < L.TPlus ∧ L.TPlus < L.SPlus
  | attractingFull => L.SMinus < L.TPlus ∧ L.TPlus < L.TMinus ∧ L.TMinus < L.SPlus
  | attractingMinus => L.TPlus < L.SMinus ∧ L.SMinus < L.TMinus ∧ L.TMinus < L.SPlus
  | attractingCenterOuter => L.TPlus < L.SMinus ∧ L.SMinus < L.SPlus ∧ L.SPlus < L.TMinus
  | attractingCenterInner => L.TPlus < L.SPlus ∧ L.SPlus < L.SMinus ∧ L.SMinus < L.TMinus
  | attractingPlus => L.SMinus < L.TPlus ∧ L.TPlus < L.SPlus ∧ L.SPlus < L.TMinus

@[simp]
theorem holds_repellingPM (L : LinearizedSlowFast E F) :
    repellingPM.holds L ↔ L.SMinus < L.TMinus ∧ L.TMinus < L.TPlus ∧ L.TPlus < L.SPlus := by
  dsimp [holds]; exact Iff.rfl

@[simp]
theorem holds_attractingFull (L : LinearizedSlowFast E F) :
    attractingFull.holds L ↔ L.SMinus < L.TPlus ∧ L.TPlus < L.TMinus ∧ L.TMinus < L.SPlus := by
  dsimp [holds]; exact Iff.rfl

@[simp]
theorem holds_attractingMinus (L : LinearizedSlowFast E F) :
    attractingMinus.holds L ↔ L.TPlus < L.SMinus ∧ L.SMinus < L.TMinus ∧ L.TMinus < L.SPlus := by
  dsimp [holds]; exact Iff.rfl

@[simp]
theorem holds_attractingCenterOuter (L : LinearizedSlowFast E F) :
    attractingCenterOuter.holds L ↔
      L.TPlus < L.SMinus ∧ L.SMinus < L.SPlus ∧ L.SPlus < L.TMinus := by
  dsimp [holds]; exact Iff.rfl

@[simp]
theorem holds_attractingCenterInner (L : LinearizedSlowFast E F) :
    attractingCenterInner.holds L ↔
      L.TPlus < L.SPlus ∧ L.SPlus < L.SMinus ∧ L.SMinus < L.TMinus := by
  dsimp [holds]; exact Iff.rfl

@[simp]
theorem holds_attractingPlus (L : LinearizedSlowFast E F) :
    attractingPlus.holds L ↔ L.SMinus < L.TPlus ∧ L.TPlus < L.SPlus ∧ L.SPlus < L.TMinus := by
  dsimp [holds]; exact Iff.rfl

end General

end SwitchingSignature

namespace LinearizedSlowFast

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Switching-manifold preimage -/

/-- Because `h_{rd,x}^0 ≠ 0`, for every fast state `y ∈ F` there exists a slow state `x ∈ E`
satisfying `H(x, y) = 0` (`main.tex:924`). -/
theorem exists_switchFun_eq_zero (L : LinearizedSlowFast E F) (y : F) :
    ∃ x : E, L.switchFun x y = 0 := by
  let v := (InnerProductSpace.toDual ℝ E).symm L.hrdx₀
  have hv_ne : v ≠ 0 := by
    intro h0
    apply L.hrdx₀_ne_zero
    ext x
    have := congrArg (InnerProductSpace.toDual ℝ E) h0
    simp only [v, LinearIsometryEquiv.apply_symm_apply, map_zero] at this
    simp [this]
  have hv_apply : L.hrdx₀ v = ‖v‖ ^ 2 := by
    have h1 : L.hrdx₀ v = (InnerProductSpace.toDual ℝ E v) v := by simp [v]
    rw [h1, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hnorm_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv_ne)
  refine ⟨(L.hy₀ (L.gyInv y) / ‖v‖ ^ 2) • v, ?_⟩
  rw [switchFun_apply, map_smul, smul_eq_mul, hv_apply, div_mul_cancel₀ _ hnorm_ne, sub_self]

/-! ### Moving fast coordinates -/

/-- Moving fast coordinate transformation `y_{new} = -g_y^0 y_{old} - g_x^0 x` eliminating
the `x`-dependence in `\dot y` (`main.tex:515`, Eq. (37)). -/
noncomputable def toMovingFast (L : LinearizedSlowFast E F) (x : E) (yOld : F) : F :=
  -L.gy₀ yOld - L.gx₀ x

/-- Inverse moving fast coordinate transformation
`y_{old} = -[g_y^0]^{-1}(y_{new} + g_x^0 x)` (`main.tex:515`). -/
noncomputable def fromMovingFast (L : LinearizedSlowFast E F) (x : E) (yNew : F) : F :=
  -L.gyInv (yNew + L.gx₀ x)

theorem toMovingFast_def (L : LinearizedSlowFast E F) (x : E) (yOld : F) :
    L.toMovingFast x yOld = -L.gy₀ yOld - L.gx₀ x := by
  dsimp [toMovingFast]

@[simp]
theorem toMovingFast_apply (L : LinearizedSlowFast E F) (x : E) (yOld : F) :
    L.toMovingFast x yOld = -L.gy₀ yOld - L.gx₀ x := by
  dsimp [toMovingFast]

theorem fromMovingFast_def (L : LinearizedSlowFast E F) (x : E) (yNew : F) :
    L.fromMovingFast x yNew = -L.gyInv (yNew + L.gx₀ x) := by
  dsimp [fromMovingFast]

@[simp]
theorem fromMovingFast_apply (L : LinearizedSlowFast E F) (x : E) (yNew : F) :
    L.fromMovingFast x yNew = -L.gyInv (yNew + L.gx₀ x) := by
  dsimp [fromMovingFast]

theorem fromMovingFast_toMovingFast (L : LinearizedSlowFast E F) (x : E) (yOld : F) :
    L.fromMovingFast x (L.toMovingFast x yOld) = yOld := by
  simp only [fromMovingFast_apply, toMovingFast_apply, sub_add_cancel, map_neg, neg_neg,
    L.gyInv_gy₀]

theorem toMovingFast_fromMovingFast (L : LinearizedSlowFast E F) (x : E) (yNew : F) :
    L.toMovingFast x (L.fromMovingFast x yNew) = yNew := by
  simp only [toMovingFast_apply, fromMovingFast_apply, map_neg, neg_neg, L.gy₀_gyInv,
    add_sub_cancel_right]

/-- The original linearized switching function `h_x^0 x + h_y^0 y_{old}` transforms to
`H(x, y_{new}) = h_{rd,x}^0 x - h_y^0 [g_y^0]^{-1} y_{new}` (Eq. (37)). -/
theorem hx₀_add_hy₀_eq_switchFun (L : LinearizedSlowFast E F) (x : E) (yOld : F) :
    L.hx₀ x + L.hy₀ yOld = L.switchFun x (L.toMovingFast x yOld) := by
  have hgy : L.gyInv (-L.gy₀ yOld - L.gx₀ x) = -yOld - L.gyInv (L.gx₀ x) := by
    rw [sub_eq_add_neg, map_add, ← map_neg, L.gyInv_gy₀, map_neg, sub_eq_add_neg]
  simp only [switchFun_apply, toMovingFast_apply, hrdx₀_apply, hgy, map_sub, map_neg]
  ring

/-- Differential transformation under `y_{new} = -g_y^0 y_{old} - g_x^0 x`: if `\dot x = f` and
`\dot y_{old} = g_x^0 x + g_y^0 y_{old}`, then `\dot y_{new} = g_y^0 y_{new} - g_x^0 f`
(Eq. (37)). -/
theorem hasDerivAt_toMovingFast (L : LinearizedSlowFast E F) {x : ℝ → E} {yOld : ℝ → F}
    {f : E} {t : ℝ} (hx : HasDerivAt x f t)
    (hy : HasDerivAt yOld (L.gx₀ (x t) + L.gy₀ (yOld t)) t) :
    HasDerivAt (fun s ↦ L.toMovingFast (x s) (yOld s))
      (L.gy₀ (L.toMovingFast (x t) (yOld t)) - L.gx₀ f) t := by
  have h1 : HasDerivAt (fun s ↦ -(L.gy₀ (yOld s)))
      (-(L.gy₀ (L.gx₀ (x t) + L.gy₀ (yOld t)))) t :=
    (L.gy₀.hasFDerivAt.comp_hasDerivAt t hy).neg
  have h2 : HasDerivAt (fun s ↦ L.gx₀ (x s)) (L.gx₀ f) t :=
    L.gx₀.hasFDerivAt.comp_hasDerivAt t hx
  have hval : -(L.gy₀ (L.gx₀ (x t) + L.gy₀ (yOld t))) - L.gx₀ f =
      L.gy₀ (L.toMovingFast (x t) (yOld t)) - L.gx₀ f := by
    simp only [toMovingFast_apply, map_add, map_sub, map_neg, neg_add]
    abel
  rw [← hval]
  exact h1.sub h2

/-! ### Full truncated sliding vector field -/

/-- Continuous linear switching functional `(x, y) ↦ h_{rd,x}^0 x - h_y^0 [g_y^0]^{-1} y` on
`E × F`. -/
noncomputable def switchCLM (L : LinearizedSlowFast E F) : (E × F) →L[ℝ] ℝ :=
  L.hrdx₀.comp (ContinuousLinearMap.fst ℝ E F) -
    (L.hy₀.comp L.gyInv).comp (ContinuousLinearMap.snd ℝ E F)

@[simp]
theorem switchCLM_apply (L : LinearizedSlowFast E F) (p : E × F) :
    L.switchCLM p = L.switchFun p.1 p.2 := by
  dsimp [switchCLM]
  simp [switchFun_apply]

/-- Positive-side truncated vector field `F_+(x, y) = (f_+^0, g_y^0 y - g_x^0 f_+^0)`
(Eq. (37)). -/
def vecFieldPlus (L : LinearizedSlowFast E F) (y : F) : E × F :=
  (L.fPlus₀, L.gy₀ y - L.gx₀ L.fPlus₀)

/-- Negative-side truncated vector field `F_-(x, y) = (f_-^0, g_y^0 y - g_x^0 f_-^0)`
(Eq. (37)). -/
def vecFieldMinus (L : LinearizedSlowFast E F) (y : F) : E × F :=
  (L.fMinus₀, L.gy₀ y - L.gx₀ L.fMinus₀)

@[simp]
theorem vecFieldPlus_apply (L : LinearizedSlowFast E F) (y : F) :
    L.vecFieldPlus y = (L.fPlus₀, L.gy₀ y - L.gx₀ L.fPlus₀) := by
  dsimp [vecFieldPlus]

@[simp]
theorem vecFieldMinus_apply (L : LinearizedSlowFast E F) (y : F) :
    L.vecFieldMinus y = (L.fMinus₀, L.gy₀ y - L.gx₀ L.fMinus₀) := by
  dsimp [vecFieldMinus]

/-- Lie derivative of `H` along `F_+` equals `T_+ - h_y^0 y` (`main.tex:553`). -/
theorem switchFun_vecFieldPlus (L : LinearizedSlowFast E F) (y : F) :
    L.switchFun L.fPlus₀ (L.gy₀ y - L.gx₀ L.fPlus₀) = L.TPlus - L.hy₀ y := by
  simp only [switchFun_apply, hrdx₀_apply, TPlus_def, map_sub, L.gyInv_gy₀]
  ring

/-- Lie derivative of `H` along `F_-` equals `T_- - h_y^0 y` (`main.tex:553`). -/
theorem switchFun_vecFieldMinus (L : LinearizedSlowFast E F) (y : F) :
    L.switchFun L.fMinus₀ (L.gy₀ y - L.gx₀ L.fMinus₀) = L.TMinus - L.hy₀ y := by
  simp only [switchFun_apply, hrdx₀_apply, TMinus_def, map_sub, L.gyInv_gy₀]
  ring

/-- Attracting sliding condition `T_+ < h_y^0 y < T_-` for `(F_+, F_-)` on `ℋ₀`
(Eq. (41)). -/
theorem isFilippovAttracting_truncated_iff (L : LinearizedSlowFast E F) (y : F) :
    ODE.IsFilippovAttracting L.switchCLM.toLinearMap (L.vecFieldPlus y) (L.vecFieldMinus y) ↔
      L.TPlus < L.hy₀ y ∧ L.hy₀ y < L.TMinus := by
  rw [ODE.isFilippovAttracting_iff]
  change L.switchCLM (L.vecFieldPlus y) < 0 ∧ 0 < L.switchCLM (L.vecFieldMinus y) ↔ _
  rw [switchCLM_apply, vecFieldPlus_apply, switchFun_vecFieldPlus,
    switchCLM_apply, vecFieldMinus_apply, switchFun_vecFieldMinus]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Repelling (escaping) sliding condition `T_- < h_y^0 y < T_+` for `(F_+, F_-)` on `ℋ₀`
(Eq. (42)). -/
theorem isFilippovEscaping_truncated_iff (L : LinearizedSlowFast E F) (y : F) :
    ODE.IsFilippovEscaping L.switchCLM.toLinearMap (L.vecFieldPlus y) (L.vecFieldMinus y) ↔
      L.TMinus < L.hy₀ y ∧ L.hy₀ y < L.TPlus := by
  rw [ODE.isFilippovEscaping_iff]
  change 0 < L.switchCLM (L.vecFieldPlus y) ∧ L.switchCLM (L.vecFieldMinus y) < 0 ↔ _
  rw [switchCLM_apply, vecFieldPlus_apply, switchFun_vecFieldPlus,
    switchCLM_apply, vecFieldMinus_apply, switchFun_vecFieldMinus]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Full-system Filippov convex combination weight `\alpha(y) = (T_+ - h_y^0 y) / (T_+ - T_-)`
(Eq. (44)). -/
noncomputable def fullSlidingAlpha (L : LinearizedSlowFast E F) (y : F) : ℝ :=
  (L.TPlus - L.hy₀ y) / (L.TPlus - L.TMinus)

theorem fullSlidingAlpha_def (L : LinearizedSlowFast E F) (y : F) :
    L.fullSlidingAlpha y = (L.TPlus - L.hy₀ y) / (L.TPlus - L.TMinus) := by
  dsimp [fullSlidingAlpha]

@[simp]
theorem fullSlidingAlpha_apply (L : LinearizedSlowFast E F) (y : F) :
    L.fullSlidingAlpha y = (L.TPlus - L.hy₀ y) / (L.TPlus - L.TMinus) := by
  dsimp [fullSlidingAlpha]

/-- Connection between `fullSlidingAlpha` and `ODE.filippovWeight` when `T_+ ≠ T_-`. -/
theorem fullSlidingAlpha_eq_one_sub_filippovWeight (L : LinearizedSlowFast E F)
    (hne : L.TPlus ≠ L.TMinus) (y : F) :
    L.fullSlidingAlpha y =
      1 - ODE.filippovWeight L.switchCLM.toLinearMap (L.vecFieldPlus y) (L.vecFieldMinus y) := by
  have hmap : L.switchCLM.toLinearMap (L.vecFieldPlus y) ≠
      L.switchCLM.toLinearMap (L.vecFieldMinus y) := by
    change L.switchCLM (L.vecFieldPlus y) ≠ L.switchCLM (L.vecFieldMinus y)
    rw [switchCLM_apply, vecFieldPlus_apply, switchFun_vecFieldPlus,
      switchCLM_apply, vecFieldMinus_apply, switchFun_vecFieldMinus]
    intro heq
    exact hne (by linarith)
  rw [ODE.one_sub_filippovWeight hmap]
  change (L.TPlus - L.hy₀ y) / (L.TPlus - L.TMinus) =
    -(L.switchCLM (L.vecFieldPlus y)) /
      (L.switchCLM (L.vecFieldMinus y) - L.switchCLM (L.vecFieldPlus y))
  rw [switchCLM_apply, vecFieldPlus_apply, switchFun_vecFieldPlus,
    switchCLM_apply, vecFieldMinus_apply, switchFun_vecFieldMinus]
  have hd1 : L.TPlus - L.TMinus ≠ 0 := sub_ne_zero.2 hne
  have hd2 : (L.TMinus - L.hy₀ y) - (L.TPlus - L.hy₀ y) ≠ 0 := by
    intro h0; exact hd1 (by linarith)
  field_simp [hd1, hd2]
  ring

/-- Full truncated Filippov sliding vector field `F_s(x, y) = F_+ + \alpha(y)(F_- - F_+)`
(Eq. (45)). -/
noncomputable def fullSlidingVec (L : LinearizedSlowFast E F) (_x : E) (y : F) : E × F :=
  (L.fPlus₀ + L.fullSlidingAlpha y • (L.fMinus₀ - L.fPlus₀),
    L.gy₀ y - L.gx₀ L.fPlus₀ - L.fullSlidingAlpha y • L.gx₀ (L.fMinus₀ - L.fPlus₀))

theorem fullSlidingVec_def (L : LinearizedSlowFast E F) (x : E) (y : F) :
    L.fullSlidingVec x y =
      (L.fPlus₀ + L.fullSlidingAlpha y • (L.fMinus₀ - L.fPlus₀),
        L.gy₀ y - L.gx₀ L.fPlus₀ - L.fullSlidingAlpha y • L.gx₀ (L.fMinus₀ - L.fPlus₀)) := by
  dsimp [fullSlidingVec]

@[simp]
theorem fullSlidingVec_apply (L : LinearizedSlowFast E F) (x : E) (y : F) :
    L.fullSlidingVec x y =
      (L.fPlus₀ + L.fullSlidingAlpha y • (L.fMinus₀ - L.fPlus₀),
        L.gy₀ y - L.gx₀ L.fPlus₀ - L.fullSlidingAlpha y • L.gx₀ (L.fMinus₀ - L.fPlus₀)) := by
  dsimp [fullSlidingVec]

/-- Constant affine drift `b_s` of the full truncated sliding vector field `F_s`
(Eq. (45)). -/
noncomputable def fullSlidingConst (L : LinearizedSlowFast E F) : E × F :=
  let c₀ := L.TPlus / (L.TPlus - L.TMinus)
  (L.fPlus₀ + c₀ • (L.fMinus₀ - L.fPlus₀),
    -L.gx₀ L.fPlus₀ - c₀ • L.gx₀ (L.fMinus₀ - L.fPlus₀))

@[simp]
theorem fullSlidingConst_apply (L : LinearizedSlowFast E F) :
    L.fullSlidingConst =
      (L.fPlus₀ + (L.TPlus / (L.TPlus - L.TMinus)) • (L.fMinus₀ - L.fPlus₀),
        -L.gx₀ L.fPlus₀ - (L.TPlus / (L.TPlus - L.TMinus)) • L.gx₀ (L.fMinus₀ - L.fPlus₀)) := by
  dsimp [fullSlidingConst]

/-- Linear part `A_s` of the full truncated sliding vector field `F_s`
(Eq. (45)). -/
noncomputable def fullSlidingLin (L : LinearizedSlowFast E F) : (E × F) →L[ℝ] (E × F) :=
  let row1 : (E × F) →L[ℝ] E :=
    ((-1 / (L.TPlus - L.TMinus)) • (L.hy₀.comp (ContinuousLinearMap.snd ℝ E F))).smulRight
      (L.fMinus₀ - L.fPlus₀)
  let row2 : (E × F) →L[ℝ] F :=
    L.gy₀.comp (ContinuousLinearMap.snd ℝ E F) +
      ((1 / (L.TPlus - L.TMinus)) • (L.hy₀.comp (ContinuousLinearMap.snd ℝ E F))).smulRight
        (L.gx₀ (L.fMinus₀ - L.fPlus₀))
  row1.prod row2

@[simp]
theorem fullSlidingLin_apply (L : LinearizedSlowFast E F) (p : E × F) :
    L.fullSlidingLin p =
      ((-L.hy₀ p.2 / (L.TPlus - L.TMinus)) • (L.fMinus₀ - L.fPlus₀),
        L.gy₀ p.2 + (L.hy₀ p.2 / (L.TPlus - L.TMinus)) • L.gx₀ (L.fMinus₀ - L.fPlus₀)) := by
  dsimp [fullSlidingLin]
  ext <;> simp [div_eq_mul_inv] <;> module

/-- Affine decomposition `F_s(x, y) = b_s + A_s(x, y)` (Eq. (45)). -/
theorem fullSlidingVec_eq_affine (L : LinearizedSlowFast E F) (x : E) (y : F) :
    L.fullSlidingVec x y = L.fullSlidingConst + L.fullSlidingLin (x, y) := by
  have halpha : L.fullSlidingAlpha y =
      L.TPlus / (L.TPlus - L.TMinus) + (-L.hy₀ y) / (L.TPlus - L.TMinus) := by
    rw [fullSlidingAlpha_apply, ← add_div, sub_eq_add_neg]
  ext
  · simp only [fullSlidingVec_apply, fullSlidingConst_apply, fullSlidingLin_apply, Prod.fst_add,
      halpha, add_smul]
    module
  · simp only [fullSlidingVec_apply, fullSlidingConst_apply, fullSlidingLin_apply, Prod.snd_add,
      halpha, add_smul]
    module

/-- Tangency of `F_s(x, y)` to the switching hyperplane `ℋ₀` whenever `T_+ ≠ T_-`. -/
theorem switchFun_fullSlidingVec_eq_zero (L : LinearizedSlowFast E F)
    (hne : L.TPlus ≠ L.TMinus) (x : E) (y : F) :
    L.switchFun (L.fullSlidingVec x y).1 (L.fullSlidingVec x y).2 = 0 := by
  have hlin : L.fullSlidingVec x y =
      L.vecFieldPlus y + L.fullSlidingAlpha y • (L.vecFieldMinus y - L.vecFieldPlus y) := by
    ext
    · simp
    · simp only [fullSlidingVec_apply, vecFieldPlus_apply, vecFieldMinus_apply, Prod.snd_add,
        Prod.snd_sub, Prod.smul_snd, map_sub]
      module
  have hadd : L.switchCLM (L.fullSlidingVec x y) =
      L.switchCLM (L.vecFieldPlus y) +
        L.fullSlidingAlpha y *
          (L.switchCLM (L.vecFieldMinus y) - L.switchCLM (L.vecFieldPlus y)) := by
    rw [hlin, map_add, map_smul, map_sub, smul_eq_mul]
  rw [← switchCLM_apply, hadd, switchCLM_apply, vecFieldPlus_apply, switchFun_vecFieldPlus,
    switchCLM_apply, vecFieldMinus_apply, switchFun_vecFieldMinus, fullSlidingAlpha_apply]
  have hd : L.TPlus - L.TMinus ≠ 0 := sub_ne_zero.2 hne
  field_simp [hd]
  ring

/-- The linear operator `A_s` vanishes identically on the `n`-dimensional subspace
`{(x, 0) : x ∈ E}` (`main.tex:649`). -/
theorem fullSlidingLin_apply_fst_zero (L : LinearizedSlowFast E F) (x : E) :
    L.fullSlidingLin (x, 0) = 0 := by
  simp [fullSlidingLin_apply]

/-- `A_s(x, y)` depends only on `y`. -/
theorem fullSlidingLin_apply_eq_snd (L : LinearizedSlowFast E F) (x : E) (y : F) :
    L.fullSlidingLin (x, y) = L.fullSlidingLin (0, y) := by
  simp [fullSlidingLin_apply]

/-! ### Six-case switching signature classification (Table 1) -/

/-- `SwitchingSignature.repellingPM` is equivalent to `L.IsRepellingSlidingCase`. -/
theorem repellingPM_iff_isRepellingSlidingCase (L : LinearizedSlowFast E F) :
    SwitchingSignature.repellingPM.holds L ↔ L.IsRepellingSlidingCase := by
  rw [SwitchingSignature.holds_repellingPM, isRepellingSlidingCase_def]

/-- Every linearized slow-fast Filippov system whose characteristic scalars `(T_+, T_-, S_+, S_-)`
have no degeneracies (`T_+ ≠ T_-`, `S_+ ≠ S_-`, `T_+ ≠ S_-`, `T_- ≠ S_+`) realizes a unique
switching signature from the six cases of Table 1. -/
theorem existsUnique_switchingSignature (L : LinearizedSlowFast E F)
    (hTT : L.TPlus ≠ L.TMinus) (hSS : L.SPlus ≠ L.SMinus)
    (hTS : L.TPlus ≠ L.SMinus) (hST : L.TMinus ≠ L.SPlus) :
    ∃! s : SwitchingSignature, s.holds L := by
  have hTpSp : L.TPlus < L.SPlus := L.TPlus_lt_SPlus
  have hSmTm : L.SMinus < L.TMinus := L.SMinus_lt_TMinus
  have hex : ∃ s : SwitchingSignature, s.holds L := by
    rcases lt_or_gt_of_ne hTT with hTpTm | hTmTp
    · rcases lt_or_gt_of_ne hTS with hTpSm | hSmTp
      · rcases lt_or_gt_of_ne hST with hTmSp | hSpTm
        · exact ⟨.attractingMinus, hTpSm, hSmTm, hTmSp⟩
        · rcases lt_or_gt_of_ne hSS with hSpSm | hSmSp
          · exact ⟨.attractingCenterInner, hTpSp, hSpSm, hSmTm⟩
          · exact ⟨.attractingCenterOuter, hTpSm, hSmSp, hSpTm⟩
      · rcases lt_or_gt_of_ne hST with hTmSp | hSpTm
        · exact ⟨.attractingFull, hSmTp, hTpTm, hTmSp⟩
        · exact ⟨.attractingPlus, hSmTp, hTpSp, hSpTm⟩
    · exact ⟨.repellingPM, hSmTm, hTmTp, hTpSp⟩
  obtain ⟨s, hs⟩ := hex
  refine ⟨s, hs, fun s' hs' ↦ ?_⟩
  cases s <;> cases s' <;>
    simp only [SwitchingSignature.holds_repellingPM, SwitchingSignature.holds_attractingFull,
      SwitchingSignature.holds_attractingMinus, SwitchingSignature.holds_attractingCenterOuter,
      SwitchingSignature.holds_attractingCenterInner,
      SwitchingSignature.holds_attractingPlus] at hs hs' <;>
    first | rfl | linarith

private lemma reduced_sliding_swapPlusMinus (L : LinearizedSlowFast E F) :
    ODE.IsFilippovAttracting
      ((-L.hx₀) - (-L.hy₀).comp
        ((gyInvEquiv L.gy₀ L.gy₀_hurwitz).symm.toContinuousLinearMap.comp L.gx₀)).toLinearMap
      L.fMinus₀ L.fPlus₀ := by
  rw [ODE.isFilippovAttracting_iff]
  have hgy : ∀ w : F, (gyInvEquiv L.gy₀ L.gy₀_hurwitz).symm w = L.gyInv w := by
    intro w
    have h0 := gyInvEquiv_apply_symm_apply L.gy₀ L.gy₀_hurwitz w
    calc
      (gyInvEquiv L.gy₀ L.gy₀_hurwitz).symm w
          = L.gyInv (L.gy₀ ((gyInvEquiv L.gy₀ L.gy₀_hurwitz).symm w)) :=
            (L.gyInv_gy₀ _).symm
      _ = L.gyInv w := by rw [h0]
  have h1 : ((-L.hx₀) - (-L.hy₀).comp
      ((gyInvEquiv L.gy₀ L.gy₀_hurwitz).symm.toContinuousLinearMap.comp L.gx₀)).toLinearMap
      L.fMinus₀ = -(L.hrdx₀ L.fMinus₀) := by
    simp [hrdx₀_apply, hgy]
    ring
  have h2 : ((-L.hx₀) - (-L.hy₀).comp
      ((gyInvEquiv L.gy₀ L.gy₀_hurwitz).symm.toContinuousLinearMap.comp L.gx₀)).toLinearMap
      L.fPlus₀ = -(L.hrdx₀ L.fPlus₀) := by
    simp [hrdx₀_apply, hgy]
    ring
  rw [h1, h2]
  exact ⟨neg_lt_zero.2 L.hrdx₀_fMinus₀_pos, neg_pos.2 L.hrdx₀_fPlus₀_neg⟩

/-- Duality transformation interchanging the `+` and `-` vector fields (`f_+^0 ↔ f_-^0`) and
reversing the sign of the switching function (`h_x^0 ↦ -h_x^0`, `h_y^0 ↦ -h_y^0`)
(`main.tex:760`). -/
noncomputable def swapPlusMinus (L : LinearizedSlowFast E F) : LinearizedSlowFast E F where
  fPlus₀ := L.fMinus₀
  fMinus₀ := L.fPlus₀
  gx₀ := L.gx₀
  gy₀ := L.gy₀
  hx₀ := -L.hx₀
  hy₀ := -L.hy₀
  gy₀_hurwitz := L.gy₀_hurwitz
  reduced_sliding := reduced_sliding_swapPlusMinus L

@[simp]
theorem swapPlusMinus_fPlus₀ (L : LinearizedSlowFast E F) :
    L.swapPlusMinus.fPlus₀ = L.fMinus₀ := by
  dsimp [swapPlusMinus]

@[simp]
theorem swapPlusMinus_fMinus₀ (L : LinearizedSlowFast E F) :
    L.swapPlusMinus.fMinus₀ = L.fPlus₀ := by
  dsimp [swapPlusMinus]

@[simp]
theorem swapPlusMinus_gx₀ (L : LinearizedSlowFast E F) :
    L.swapPlusMinus.gx₀ = L.gx₀ := by
  dsimp [swapPlusMinus]

@[simp]
theorem swapPlusMinus_gy₀ (L : LinearizedSlowFast E F) :
    L.swapPlusMinus.gy₀ = L.gy₀ := by
  dsimp [swapPlusMinus]

@[simp]
theorem swapPlusMinus_hx₀ (L : LinearizedSlowFast E F) :
    L.swapPlusMinus.hx₀ = -L.hx₀ := by
  dsimp [swapPlusMinus]

@[simp]
theorem swapPlusMinus_hy₀ (L : LinearizedSlowFast E F) :
    L.swapPlusMinus.hy₀ = -L.hy₀ := by
  dsimp [swapPlusMinus]

@[simp]
theorem swapPlusMinus_gyInv (L : LinearizedSlowFast E F) (y : F) :
    L.swapPlusMinus.gyInv y = L.gyInv y := by
  have h1 : L.gy₀ (L.swapPlusMinus.gyInv y) = y := by
    simpa [swapPlusMinus_gy₀] using L.swapPlusMinus.gy₀_gyInv y
  calc
    L.swapPlusMinus.gyInv y = L.gyInv (L.gy₀ (L.swapPlusMinus.gyInv y)) :=
      (L.gyInv_gy₀ _).symm
    _ = L.gyInv y := by rw [h1]

@[simp]
theorem swapPlusMinus_TPlus (L : LinearizedSlowFast E F) :
    L.swapPlusMinus.TPlus = -L.TMinus := by
  simp [TPlus_def, TMinus_def]

@[simp]
theorem swapPlusMinus_TMinus (L : LinearizedSlowFast E F) :
    L.swapPlusMinus.TMinus = -L.TPlus := by
  simp [TPlus_def, TMinus_def]

@[simp]
theorem swapPlusMinus_SPlus (L : LinearizedSlowFast E F) :
    L.swapPlusMinus.SPlus = -L.SMinus := by
  simp [SPlus_def, SMinus_def, yslPlus_def, yslMinus_def]

@[simp]
theorem swapPlusMinus_SMinus (L : LinearizedSlowFast E F) :
    L.swapPlusMinus.SMinus = -L.SPlus := by
  simp [SPlus_def, SMinus_def, yslPlus_def, yslMinus_def]

/-- Interchanging `+` and `-` swaps `attractingMinus` and `attractingPlus` while preserving the
remaining four switching signatures (`main.tex:760`). -/
theorem holds_swapPlusMinus_iff (L : LinearizedSlowFast E F) (s : SwitchingSignature) :
    s.holds L.swapPlusMinus ↔
      (match s with
      | .attractingMinus => SwitchingSignature.attractingPlus
      | .attractingPlus => SwitchingSignature.attractingMinus
      | other => other).holds L := by
  cases s <;>
    simp only [SwitchingSignature.holds_repellingPM, SwitchingSignature.holds_attractingFull,
      SwitchingSignature.holds_attractingMinus, SwitchingSignature.holds_attractingCenterOuter,
      SwitchingSignature.holds_attractingCenterInner,
      SwitchingSignature.holds_attractingPlus,
      swapPlusMinus_TPlus, swapPlusMinus_TMinus, swapPlusMinus_SPlus, swapPlusMinus_SMinus] <;>
    constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith⟩

end General

/-! ### Concrete planar-slow / scalar-fast witnesses for all six signatures -/

section Examples

private abbrev Plan2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def coordCLM (i : Fin 2) : Plan2 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma coordCLM_single_self (i : Fin 2) :
    coordCLM i (EuclideanSpace.single i 1) = 1 := by
  simp [coordCLM]

private lemma coordCLM_single_ne {i j : Fin 2} (h : i ≠ j) :
    coordCLM i (EuclideanSpace.single j 1) = 0 := by
  simp [coordCLM, h]

private lemma reduced_sliding_example (tPlus tMinus sPlus sMinus : ℝ)
    (hPlus : tPlus < sPlus) (hMinus : sMinus < tMinus) :
    ODE.IsFilippovAttracting
      ((tPlus • coordCLM 0 + tMinus • coordCLM 1) -
        (ContinuousLinearMap.id ℝ ℝ).comp
          ((gyInvEquiv (-(ContinuousLinearMap.id ℝ ℝ))
            ContinuousLinearMap.isHurwitzStable_neg_id).symm.toContinuousLinearMap.comp
            ((-sPlus) • coordCLM 0 + (-sMinus) • coordCLM 1))).toLinearMap
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  rw [ODE.isFilippovAttracting_iff]
  have hgy : ∀ r : ℝ,
      (gyInvEquiv (-(ContinuousLinearMap.id ℝ ℝ))
        ContinuousLinearMap.isHurwitzStable_neg_id).symm r = -r := by
    intro r
    have h1 := gyInvEquiv_apply_symm_apply (-(ContinuousLinearMap.id ℝ ℝ))
      ContinuousLinearMap.isHurwitzStable_neg_id r
    simp only [neg_apply, ContinuousLinearMap.id_apply] at h1
    linarith
  have hv0 : ((tPlus • coordCLM 0 + tMinus • coordCLM 1) -
      (ContinuousLinearMap.id ℝ ℝ).comp
        ((gyInvEquiv (-(ContinuousLinearMap.id ℝ ℝ))
          ContinuousLinearMap.isHurwitzStable_neg_id).symm.toContinuousLinearMap.comp
          ((-sPlus) • coordCLM 0 + (-sMinus) • coordCLM 1))).toLinearMap
      (EuclideanSpace.single 0 1) = tPlus - sPlus := by
    change (tPlus • coordCLM 0 + tMinus • coordCLM 1) (EuclideanSpace.single 0 1) -
      (gyInvEquiv (-(ContinuousLinearMap.id ℝ ℝ))
        ContinuousLinearMap.isHurwitzStable_neg_id).symm
        (((-sPlus) • coordCLM 0 + (-sMinus) • coordCLM 1) (EuclideanSpace.single 0 1)) = _
    rw [hgy]
    simp [coordCLM_single_self, coordCLM_single_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hv1 : ((tPlus • coordCLM 0 + tMinus • coordCLM 1) -
      (ContinuousLinearMap.id ℝ ℝ).comp
        ((gyInvEquiv (-(ContinuousLinearMap.id ℝ ℝ))
          ContinuousLinearMap.isHurwitzStable_neg_id).symm.toContinuousLinearMap.comp
          ((-sPlus) • coordCLM 0 + (-sMinus) • coordCLM 1))).toLinearMap
      (EuclideanSpace.single 1 1) = tMinus - sMinus := by
    change (tPlus • coordCLM 0 + tMinus • coordCLM 1) (EuclideanSpace.single 1 1) -
      (gyInvEquiv (-(ContinuousLinearMap.id ℝ ℝ))
        ContinuousLinearMap.isHurwitzStable_neg_id).symm
        (((-sPlus) • coordCLM 0 + (-sMinus) • coordCLM 1) (EuclideanSpace.single 1 1)) = _
    rw [hgy]
    simp [coordCLM_single_self, coordCLM_single_ne (by decide : (0 : Fin 2) ≠ 1)]
  rw [hv0, hv1]
  exact ⟨by linarith, by linarith⟩

/-- Parameterized family of linearized slow-fast systems on `ℝ² × ℝ` realizing prescribed
levels `(T_+, T_-, S_+, S_-)` whenever `T_+ < S_+` and `S_- < T_-`. -/
noncomputable def exampleLinearized (tPlus tMinus sPlus sMinus : ℝ)
    (hPlus : tPlus < sPlus) (hMinus : sMinus < tMinus) :
    LinearizedSlowFast (EuclideanSpace ℝ (Fin 2)) ℝ where
  fPlus₀ := EuclideanSpace.single 0 1
  fMinus₀ := EuclideanSpace.single 1 1
  gx₀ := (-sPlus) • coordCLM 0 + (-sMinus) • coordCLM 1
  gy₀ := -(ContinuousLinearMap.id ℝ ℝ)
  hx₀ := tPlus • coordCLM 0 + tMinus • coordCLM 1
  hy₀ := ContinuousLinearMap.id ℝ ℝ
  gy₀_hurwitz := ContinuousLinearMap.isHurwitzStable_neg_id
  reduced_sliding := reduced_sliding_example tPlus tMinus sPlus sMinus hPlus hMinus

private lemma exampleLinearized_gyInv (tPlus tMinus sPlus sMinus : ℝ)
    (hPlus : tPlus < sPlus) (hMinus : sMinus < tMinus) (y : ℝ) :
    (exampleLinearized tPlus tMinus sPlus sMinus hPlus hMinus).gyInv y = -y := by
  have h1 := (exampleLinearized tPlus tMinus sPlus sMinus hPlus hMinus).gy₀_gyInv y
  change (-(ContinuousLinearMap.id ℝ ℝ))
    ((exampleLinearized tPlus tMinus sPlus sMinus hPlus hMinus).gyInv y) = y at h1
  simp only [neg_apply, ContinuousLinearMap.id_apply] at h1
  linarith

@[simp]
theorem exampleLinearized_TPlus (tPlus tMinus sPlus sMinus : ℝ)
    (hPlus : tPlus < sPlus) (hMinus : sMinus < tMinus) :
    (exampleLinearized tPlus tMinus sPlus sMinus hPlus hMinus).TPlus = tPlus := by
  rw [TPlus_def]
  change (tPlus • coordCLM 0 + tMinus • coordCLM 1) (EuclideanSpace.single 0 1) = tPlus
  simp [coordCLM_single_self, coordCLM_single_ne (by decide : (1 : Fin 2) ≠ 0)]

@[simp]
theorem exampleLinearized_TMinus (tPlus tMinus sPlus sMinus : ℝ)
    (hPlus : tPlus < sPlus) (hMinus : sMinus < tMinus) :
    (exampleLinearized tPlus tMinus sPlus sMinus hPlus hMinus).TMinus = tMinus := by
  rw [TMinus_def]
  change (tPlus • coordCLM 0 + tMinus • coordCLM 1) (EuclideanSpace.single 1 1) = tMinus
  simp [coordCLM_single_self, coordCLM_single_ne (by decide : (0 : Fin 2) ≠ 1)]

@[simp]
theorem exampleLinearized_SPlus (tPlus tMinus sPlus sMinus : ℝ)
    (hPlus : tPlus < sPlus) (hMinus : sMinus < tMinus) :
    (exampleLinearized tPlus tMinus sPlus sMinus hPlus hMinus).SPlus = sPlus := by
  rw [SPlus_def, yslPlus_def]
  change (exampleLinearized tPlus tMinus sPlus sMinus hPlus hMinus).gyInv
    (((-sPlus) • coordCLM 0 + (-sMinus) • coordCLM 1) (EuclideanSpace.single 0 1)) = sPlus
  rw [exampleLinearized_gyInv]
  simp [coordCLM_single_self, coordCLM_single_ne (by decide : (1 : Fin 2) ≠ 0)]

@[simp]
theorem exampleLinearized_SMinus (tPlus tMinus sPlus sMinus : ℝ)
    (hPlus : tPlus < sPlus) (hMinus : sMinus < tMinus) :
    (exampleLinearized tPlus tMinus sPlus sMinus hPlus hMinus).SMinus = sMinus := by
  rw [SMinus_def, yslMinus_def]
  change (exampleLinearized tPlus tMinus sPlus sMinus hPlus hMinus).gyInv
    (((-sPlus) • coordCLM 0 + (-sMinus) • coordCLM 1) (EuclideanSpace.single 1 1)) = sMinus
  rw [exampleLinearized_gyInv]
  simp [coordCLM_single_self, coordCLM_single_ne (by decide : (0 : Fin 2) ≠ 1)]

/-- Concrete witness for Table 1, row 1 (`repellingPM`: `S_- < T_- < T_+ < S_+`). -/
noncomputable def witnessRepellingPM : LinearizedSlowFast (EuclideanSpace ℝ (Fin 2)) ℝ :=
  exampleLinearized (-1) (-2) 2 (-3) (by norm_num) (by norm_num)

theorem witnessRepellingPM_holds : SwitchingSignature.repellingPM.holds witnessRepellingPM := by
  simp [witnessRepellingPM]
  norm_num

/-- Concrete witness for Table 1, row 2 (`attractingFull`: `S_- < T_+ < T_- < S_+`). -/
noncomputable def witnessAttractingFull : LinearizedSlowFast (EuclideanSpace ℝ (Fin 2)) ℝ :=
  exampleLinearized (-2) (-1) 2 (-3) (by norm_num) (by norm_num)

theorem witnessAttractingFull_holds :
    SwitchingSignature.attractingFull.holds witnessAttractingFull := by
  simp [witnessAttractingFull]
  norm_num

/-- Concrete witness for Table 1, row 3 (`attractingMinus`: `T_+ < S_- < T_- < S_+`). -/
noncomputable def witnessAttractingMinus : LinearizedSlowFast (EuclideanSpace ℝ (Fin 2)) ℝ :=
  exampleLinearized (-3) (-1) 2 (-2) (by norm_num) (by norm_num)

theorem witnessAttractingMinus_holds :
    SwitchingSignature.attractingMinus.holds witnessAttractingMinus := by
  simp [witnessAttractingMinus]
  norm_num

/-- Concrete witness for Table 1, row 4 (`attractingCenterOuter`: `T_+ < S_- < S_+ < T_-`). -/
noncomputable def witnessAttractingCenterOuter : LinearizedSlowFast (EuclideanSpace ℝ (Fin 2)) ℝ :=
  exampleLinearized (-3) 2 1 (-2) (by norm_num) (by norm_num)

theorem witnessAttractingCenterOuter_holds :
    SwitchingSignature.attractingCenterOuter.holds witnessAttractingCenterOuter := by
  simp [witnessAttractingCenterOuter]
  norm_num

/-- Concrete witness for Table 1, row 5 (`attractingCenterInner`: `T_+ < S_+ < S_- < T_-`). -/
noncomputable def witnessAttractingCenterInner : LinearizedSlowFast (EuclideanSpace ℝ (Fin 2)) ℝ :=
  exampleLinearized (-3) 2 (-2) 1 (by norm_num) (by norm_num)

theorem witnessAttractingCenterInner_holds :
    SwitchingSignature.attractingCenterInner.holds witnessAttractingCenterInner := by
  simp [witnessAttractingCenterInner]
  norm_num

/-- Concrete witness for Table 1, row 6 (`attractingPlus`: `S_- < T_+ < S_+ < T_-`). -/
noncomputable def witnessAttractingPlus : LinearizedSlowFast (EuclideanSpace ℝ (Fin 2)) ℝ :=
  exampleLinearized (-2) 2 1 (-3) (by norm_num) (by norm_num)

theorem witnessAttractingPlus_holds :
    SwitchingSignature.attractingPlus.holds witnessAttractingPlus := by
  simp [witnessAttractingPlus]
  norm_num

end Examples

end LinearizedSlowFast

end Papers.arxiv_2508_03942
