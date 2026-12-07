module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vrabel, "Piecewise Linear
   Approximation and PID Control Optimization for Nonlinear Systems", arXiv:2501.00820,
   https://arxiv.org/abs/2501.00820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2501_00820.Preliminaries

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Exponentially Weighted Space, Picard Contraction, Section 5 Errata, and Section 6 Convergence

Formalizes Sections 5 and 6 of `arXiv:2501.00820` (`ms.tex`, lines 341–600):
- Exponentially weighted Banach space `ExpWeightedCont r E` (for `r = 2 * \tilde L`, matching
  `\mathcal{C}_{\tilde L}`), linear isometric equivalence to `ℝ →ᵇ E`, completeness,
  evaluation/norm bounds, and constant-function membership (`0 ≤ r` vs `r < 0`).
- Picard contraction `picardOp` on `ExpWeightedCont (2 * \tilde L) E` for `0 < \tilde L` in both
  forward (`t ≥ 0`) and backward (`t < 0`) time directions, yielding existence, uniqueness, and
  `exp (2 * \tilde L * |t|)` growth for the repaired Section 5 nonlinear `n`-th order IVP.
- Formalized counterexamples to the two Section 5 source discrepancies (`ms.tex`, lines 341–353):
  omitted weighted growth condition `u ∈ \mathcal{C}_{\tilde L}` (`y(t) = e^{t^2} - 1`), and
  overlooked degenerate case `n = 1, L = 0` (`\tilde L = 0`, `y(t) = t`).
- Section 6 quantitative Grönwall difference bound and uniform convergence on `[0, T]` for both
  `0 < \tilde L` and `\tilde L = 0`, proved via `gronwall_differential_ineq` and compact-image
  evaluation along the limit trajectory.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_00820

/-! ### Section 5.1: Exponentially Weighted Function Space `\mathcal{C}_{\tilde L}` -/

section WeightedSpace

/-- Predicate asserting that `g : ℝ → E` is continuous and satisfies the exponential growth bound
`‖g t‖ ≤ K * Real.exp (r * |t|)` for some `K : ℝ`. -/
@[expose] def IsExpWeightedBound {E : Type*} [NormedAddCommGroup E] (r : ℝ) (g : ℝ → E) : Prop :=
  Continuous g ∧ ∃ K : ℝ, ∀ t : ℝ, ‖g t‖ ≤ K * Real.exp (r * |t|)

theorem isExpWeightedBound_def {E : Type*} [NormedAddCommGroup E] (r : ℝ) (g : ℝ → E) :
    IsExpWeightedBound r g ↔ Continuous g ∧ ∃ K : ℝ, ∀ t : ℝ, ‖g t‖ ≤ K * Real.exp (r * |t|) :=
  Iff.rfl

theorem isExpWeightedBound_iff_exists_nonneg {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (g : ℝ → E) :
    IsExpWeightedBound r g ↔
      Continuous g ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖g t‖ ≤ K * Real.exp (r * |t|) := by
  constructor
  · rintro ⟨hg, K, hK⟩
    refine ⟨hg, max K 0, le_max_right _ _, fun t ↦ (hK t).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · rintro ⟨hg, K, _, hK⟩
    exact ⟨hg, K, hK⟩

theorem isExpWeightedBound_companionInput_iff {n : ℕ} (hn : 0 < n) (r : ℝ) (u : ℝ → ℝ) :
    IsExpWeightedBound r (companionInput n u) ↔ IsExpWeightedBound r u := by
  constructor
  · rintro ⟨hcont, K, hK⟩
    have huc : Continuous u := by
      have hproj :=
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n)).continuous
      have hfun : u = fun t ↦ companionInput n u t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
        ext t; simp [companionInput_apply_last hn]
      rw [hfun]
      exact hproj.comp hcont
    refine ⟨huc, K, fun t ↦ ?_⟩
    simpa only [Real.norm_eq_abs, norm_companionInput hn] using hK t
  · rintro ⟨hcont, K, hK⟩
    refine ⟨continuous_companionInput hcont, K, fun t ↦ ?_⟩
    simpa only [norm_companionInput hn, Real.norm_eq_abs] using hK t

/-- Space of continuous functions `y : ℝ → E` with finite weighted supremum norm
`‖y‖ = sup_{t ∈ ℝ} exp (-r * |t|) * ‖y t‖` (`ms.tex` lines 360–365, 437–450). -/
structure ExpWeightedCont (r : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying function `ℝ → E`. -/
  toFun : ℝ → E
  /-- Continuity of the underlying function. -/
  continuous_toFun : Continuous toFun
  /-- Exponential growth bound `‖y t‖ ≤ K * exp (r * |t|)`. -/
  weighted_bound' : ∃ K : ℝ, ∀ t : ℝ, ‖toFun t‖ ≤ K * Real.exp (r * |t|)

namespace ExpWeightedCont

variable {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instFunLike : FunLike (ExpWeightedCont r E) ℝ E where
  coe y := y.toFun
  coe_injective x y h := by
    obtain ⟨_, _, _⟩ := x
    obtain ⟨_, _, _⟩ := y
    congr

@[ext]
theorem ext {x y : ExpWeightedCont r E} (h : ∀ t : ℝ, x t = y t) : x = y :=
  DFunLike.ext x y h

@[simp]
theorem coe_mk (f : ℝ → E) (hc : Continuous f)
    (hb : ∃ K : ℝ, ∀ t : ℝ, ‖f t‖ ≤ K * Real.exp (r * |t|)) :
    ⇑(mk f hc hb) = f := rfl

protected theorem continuous (y : ExpWeightedCont r E) : Continuous y :=
  y.continuous_toFun

theorem weighted_bound (y : ExpWeightedCont r E) :
    ∃ K : ℝ, ∀ t : ℝ, ‖y t‖ ≤ K * Real.exp (r * |t|) :=
  y.weighted_bound'

theorem isExpWeightedBound (y : ExpWeightedCont r E) : IsExpWeightedBound r y :=
  ⟨y.continuous, y.weighted_bound⟩

/-- Construct an element of `ExpWeightedCont r E` from an `IsExpWeightedBound` proof. -/
@[expose] def ofBound {g : ℝ → E} (hg : IsExpWeightedBound r g) : ExpWeightedCont r E :=
  ⟨g, hg.1, hg.2⟩

@[simp]
theorem ofBound_apply {g : ℝ → E} (hg : IsExpWeightedBound r g) (t : ℝ) :
    ofBound hg t = g t := rfl

instance instZero : Zero (ExpWeightedCont r E) where
  zero := ⟨0, continuous_zero, ⟨0, fun _ ↦ by simp⟩⟩

@[simp]
theorem zero_apply (t : ℝ) : (0 : ExpWeightedCont r E) t = 0 := rfl

instance instInhabited : Inhabited (ExpWeightedCont r E) := ⟨0⟩

instance instAdd : Add (ExpWeightedCont r E) where
  add x y :=
    { toFun := fun t ↦ x t + y t
      continuous_toFun := x.continuous.add y.continuous
      weighted_bound' := by
        obtain ⟨K₁, hK₁⟩ := x.weighted_bound
        obtain ⟨K₂, hK₂⟩ := y.weighted_bound
        refine ⟨K₁ + K₂, fun t ↦ (norm_add_le _ _).trans ?_⟩
        linarith [hK₁ t, hK₂ t] }

@[simp]
theorem add_apply (x y : ExpWeightedCont r E) (t : ℝ) : (x + y) t = x t + y t := rfl

instance instNeg : Neg (ExpWeightedCont r E) where
  neg x :=
    { toFun := fun t ↦ -x t
      continuous_toFun := x.continuous.neg
      weighted_bound' := by
        obtain ⟨K, hK⟩ := x.weighted_bound
        exact ⟨K, fun t ↦ by simpa only [norm_neg] using hK t⟩ }

@[simp]
theorem neg_apply (x : ExpWeightedCont r E) (t : ℝ) : (-x) t = -x t := rfl

instance instSub : Sub (ExpWeightedCont r E) where
  sub x y :=
    { toFun := fun t ↦ x t - y t
      continuous_toFun := x.continuous.sub y.continuous
      weighted_bound' := by
        obtain ⟨K₁, hK₁⟩ := x.weighted_bound
        obtain ⟨K₂, hK₂⟩ := y.weighted_bound
        refine ⟨K₁ + K₂, fun t ↦ (norm_sub_le _ _).trans ?_⟩
        linarith [hK₁ t, hK₂ t] }

@[simp]
theorem sub_apply (x y : ExpWeightedCont r E) (t : ℝ) : (x - y) t = x t - y t := rfl

instance instSMulReal : SMul ℝ (ExpWeightedCont r E) where
  smul c x :=
    { toFun := fun t ↦ c • x t
      continuous_toFun := continuous_const.smul x.continuous
      weighted_bound' := by
        obtain ⟨K, hK⟩ := x.weighted_bound
        refine ⟨|c| * K, fun t ↦ ?_⟩
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK t) (abs_nonneg c) }

@[simp]
theorem smul_apply (c : ℝ) (x : ExpWeightedCont r E) (t : ℝ) : (c • x) t = c • x t := rfl

instance instAddCommGroup : AddCommGroup (ExpWeightedCont r E) where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  add_assoc x y z := ext fun t ↦ add_assoc (x t) (y t) (z t)
  zero_add x := ext fun t ↦ zero_add (x t)
  add_zero x := ext fun t ↦ add_zero (x t)
  neg_add_cancel x := ext fun t ↦ neg_add_cancel (x t)
  add_comm x y := ext fun t ↦ add_comm (x t) (y t)
  sub_eq_add_neg x y := ext fun t ↦ sub_eq_add_neg (x t) (y t)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleReal : Module ℝ (ExpWeightedCont r E) where
  smul := (· • ·)
  one_smul x := ext fun t ↦ one_smul ℝ (x t)
  mul_smul a b x := ext fun t ↦ mul_smul a b (x t)
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a x y := ext fun t ↦ smul_add a (x t) (y t)
  add_smul a b x := ext fun t ↦ add_smul a b (x t)
  zero_smul x := ext fun t ↦ zero_smul ℝ (x t)

variable (r E) in
/-- Linear map `y ↦ (t ↦ exp (-r * |t|) • y t)` embedding `ExpWeightedCont r E` into `ℝ →ᵇ E`. -/
@[expose] def toWeightedBCF : ExpWeightedCont r E →ₗ[ℝ] (ℝ →ᵇ E) where
  toFun y :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : ℝ ↦ Real.exp (-(r * |t|)) • y t)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).smul y.continuous)
      (max (Classical.choose y.weighted_bound) 0)
      fun t ↦ by
        have hK := Classical.choose_spec y.weighted_bound t
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-(r * |t|)) * ‖y t‖
            ≤ Real.exp (-(r * |t|)) * (Classical.choose y.weighted_bound * Real.exp (r * |t|)) :=
              mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le
          _ = Classical.choose y.weighted_bound *
                (Real.exp (-(r * |t|)) * Real.exp (r * |t|)) := by ring
          _ = Classical.choose y.weighted_bound := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ max (Classical.choose y.weighted_bound) 0 := le_max_left _ _
  map_add' x y := by
    ext t
    change Real.exp (-(r * |t|)) • (x t + y t) =
      Real.exp (-(r * |t|)) • x t + Real.exp (-(r * |t|)) • y t
    rw [smul_add]
  map_smul' c x := by
    ext t
    change Real.exp (-(r * |t|)) • (c • x t) = c • (Real.exp (-(r * |t|)) • x t)
    rw [smul_comm]

private lemma toWeightedBCF_apply_eq (y : ExpWeightedCont r E) (t : ℝ) :
    toWeightedBCF r E y t = Real.exp (-(r * |t|)) • y t := rfl

theorem toWeightedBCF_injective : Function.Injective (toWeightedBCF r E) := by
  intro x y hxy
  ext t
  have ht := congrArg (fun g : ℝ →ᵇ E ↦ g t) hxy
  simp only [toWeightedBCF_apply_eq] at ht
  have hsmul := congrArg (fun v : E ↦ Real.exp (r * |t|) • v) ht
  simpa only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] using hsmul

variable (r E) in
/-- Inverse linear map `g ↦ (t ↦ exp (r * |t|) • g t)` from `ℝ →ᵇ E` to `ExpWeightedCont r E`. -/
@[expose] def ofWeightedBCF : (ℝ →ᵇ E) →ₗ[ℝ] ExpWeightedCont r E where
  toFun g :=
    { toFun := fun t ↦ Real.exp (r * |t|) • g t
      continuous_toFun :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).smul g.continuous
      weighted_bound' := ⟨‖g‖, fun t ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm t) (Real.exp_pos _).le⟩ }
  map_add' g₁ g₂ := by
    ext t
    change Real.exp (r * |t|) • (g₁ t + g₂ t) =
      Real.exp (r * |t|) • g₁ t + Real.exp (r * |t|) • g₂ t
    rw [smul_add]
  map_smul' c g := by
    ext t
    change Real.exp (r * |t|) • (c • g t) = c • (Real.exp (r * |t|) • g t)
    rw [smul_comm]

private lemma ofWeightedBCF_apply_eq (g : ℝ →ᵇ E) (t : ℝ) :
    ofWeightedBCF r E g t = Real.exp (r * |t|) • g t := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (ExpWeightedCont r E) :=
  NormedAddCommGroup.induced (ExpWeightedCont r E) (ℝ →ᵇ E)
    (toWeightedBCF r E).toAddMonoidHom toWeightedBCF_injective

instance instNormedSpace : NormedSpace ℝ (ExpWeightedCont r E) where
  __ := instModuleReal
  norm_smul_le c y := by
    change ‖toWeightedBCF r E (c • y)‖ ≤ ‖c‖ * ‖toWeightedBCF r E y‖
    rw [map_smul]
    exact norm_smul_le c (toWeightedBCF r E y)

variable (r E) in
/-- Isometric linear equivalence `ExpWeightedCont r E ≃ₗᵢ[ℝ] (ℝ →ᵇ E)` sending
`y ↦ (t ↦ Real.exp (-(r * |t|)) • y t)`. -/
@[expose] def toWeightedBCFEquiv : ExpWeightedCont r E ≃ₗᵢ[ℝ] (ℝ →ᵇ E) where
  toLinearMap := toWeightedBCF r E
  invFun := ofWeightedBCF r E
  left_inv y := by
    ext t
    simp [ofWeightedBCF_apply_eq, toWeightedBCF_apply_eq, smul_smul, ← Real.exp_add]
  right_inv g := by
    ext t
    simp [ofWeightedBCF_apply_eq, toWeightedBCF_apply_eq, smul_smul, ← Real.exp_add]
  norm_map' _ := rfl

@[simp]
theorem toWeightedBCFEquiv_apply (y : ExpWeightedCont r E) (t : ℝ) :
    toWeightedBCFEquiv r E y t = Real.exp (-(r * |t|)) • y t := rfl

@[simp]
theorem toWeightedBCFEquiv_symm_apply (g : ℝ →ᵇ E) (t : ℝ) :
    (toWeightedBCFEquiv r E).symm g t = Real.exp (r * |t|) • g t := rfl

instance instCompleteSpace [CompleteSpace E] : CompleteSpace (ExpWeightedCont r E) :=
  complete_of_cauchySeq_tendsto fun y hy ↦ by
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
      ((toWeightedBCFEquiv r E).isometry.uniformContinuous.comp_cauchySeq hy)
    refine ⟨(toWeightedBCFEquiv r E).symm g, ?_⟩
    rw [(toWeightedBCFEquiv r E).isometry.tendsto_nhds_iff]
    simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using hg

theorem norm_eq_weightedBCF (y : ExpWeightedCont r E) :
    ‖y‖ = ‖toWeightedBCFEquiv r E y‖ := rfl

@[simp]
theorem norm_apply_le_mul_exp (y : ExpWeightedCont r E) (t : ℝ) :
    ‖y t‖ ≤ ‖y‖ * Real.exp (r * |t|) := by
  have hle := (toWeightedBCFEquiv r E y).norm_coe_le_norm t
  rw [toWeightedBCFEquiv_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (r * |t|)).le
  rw [mul_comm (Real.exp (-(r * |t|))) ‖y t‖, mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one] at hmul
  exact hmul

theorem dist_apply_le_mul_exp (x y : ExpWeightedCont r E) (t : ℝ) :
    dist (x t) (y t) ≤ dist x y * Real.exp (r * |t|) := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_apply_le_mul_exp (x - y) t

theorem norm_le_of_forall_le {y : ExpWeightedCont r E} {K : ℝ} (hK : 0 ≤ K)
    (hy : ∀ t : ℝ, ‖y t‖ ≤ K * Real.exp (r * |t|)) :
    ‖y‖ ≤ K := by
  rw [norm_eq_weightedBCF, BoundedContinuousFunction.norm_le hK]
  intro t
  rw [toWeightedBCFEquiv_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-(r * |t|)) * ‖y t‖
      ≤ Real.exp (-(r * |t|)) * (K * Real.exp (r * |t|)) :=
        mul_le_mul_of_nonneg_left (hy t) (Real.exp_pos _).le
    _ = K * (Real.exp (-(r * |t|)) * Real.exp (r * |t|)) := by ring
    _ = K := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem norm_le_iff {y : ExpWeightedCont r E} {K : ℝ} (hK : 0 ≤ K) :
    ‖y‖ ≤ K ↔ ∀ t : ℝ, ‖y t‖ ≤ K * Real.exp (r * |t|) :=
  ⟨fun h t ↦ (norm_apply_le_mul_exp y t).trans
      (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le),
    norm_le_of_forall_le hK⟩

theorem dist_le_of_forall_le {x y : ExpWeightedCont r E} {K : ℝ} (hK : 0 ≤ K)
    (hxy : ∀ t : ℝ, dist (x t) (y t) ≤ K * Real.exp (r * |t|)) :
    dist x y ≤ K := by
  rw [dist_eq_norm]
  refine norm_le_of_forall_le hK fun t ↦ ?_
  simpa only [sub_apply, dist_eq_norm] using hxy t

/-- Constant functions belong to `ExpWeightedCont r E` whenever `0 ≤ r` (`ms.tex` line 364). -/
@[expose] def const {r : ℝ} (hr : 0 ≤ r) (c : E) : ExpWeightedCont r E where
  toFun := fun _ ↦ c
  continuous_toFun := continuous_const
  weighted_bound' := ⟨‖c‖, fun t ↦ le_mul_of_one_le_right (norm_nonneg c)
    (Real.one_le_exp (mul_nonneg hr (abs_nonneg t)))⟩

@[simp]
theorem const_apply {r : ℝ} (hr : 0 ≤ r) (c : E) (t : ℝ) : const hr c t = c := rfl

@[simp]
theorem norm_const {r : ℝ} (hr : 0 ≤ r) (c : E) : ‖const hr c‖ = ‖c‖ := by
  refine le_antisymm (norm_le_of_forall_le (norm_nonneg c) fun t ↦
    le_mul_of_one_le_right (norm_nonneg c) (Real.one_le_exp (mul_nonneg hr (abs_nonneg t)))) ?_
  have h0 := norm_apply_le_mul_exp (const hr c) 0
  simpa only [const_apply, abs_zero, mul_zero, Real.exp_zero, mul_one] using h0

omit [NormedSpace ℝ E] in
/-- When `r < 0`, nonzero constant functions fail to lie in the `r`-weighted space. -/
theorem not_isExpWeightedBound_const {r : ℝ} (hr : r < 0) {c : E} (hc : c ≠ 0) :
    ¬ IsExpWeightedBound r (fun _ : ℝ ↦ c) := by
  rintro ⟨_, K, hK⟩
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  by_cases hK0 : K ≤ 0
  · have h0 := hK 0
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    linarith
  · push Not at hK0
    have hlim : Tendsto (fun t : ℝ ↦ K * Real.exp (r * |t|)) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ r * |t|) atTop atBot := by
        have hid : Tendsto (fun t : ℝ ↦ |t|) atTop atTop :=
          tendsto_abs_atTop_atTop.comp tendsto_id
        exact Tendsto.const_mul_atTop_of_neg hr hid
      simpa only [Function.comp_def, mul_zero] using
        tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hc_pos))
    linarith [hK T, hT T le_rfl]

end ExpWeightedCont

end WeightedSpace

/-! ### Section 5.2: Picard Contraction on `ExpWeightedCont (2 * \tilde L) E` -/

section PicardContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponentially weighted integral estimate on `0..t` for both `t ≥ 0` and `t < 0`
(`ms.tex` lines 404–427, 474–483). -/
theorem norm_integral_zero_le_exp_weighted {g : ℝ → E} {r M : ℝ} (hr : 0 < r) (_hM : 0 ≤ M)
    (_hg_cont : Continuous g) (hg_le : ∀ τ : ℝ, ‖g τ‖ ≤ M * Real.exp (r * |τ|)) (t : ℝ) :
    ‖∫ τ in (0 : ℝ)..t, g τ‖ ≤ (M / r) * (Real.exp (r * |t|) - 1) := by
  rcases le_total 0 t with ht | ht
  · have hnorm : ‖∫ τ in (0 : ℝ)..t, g τ‖ ≤ ∫ τ in (0 : ℝ)..t, M * Real.exp (r * τ) :=
      intervalIntegral.norm_integral_le_of_norm_le ht
        (Eventually.of_forall fun τ hτ ↦ by
          simpa only [abs_of_nonneg hτ.1.le] using hg_le τ)
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
          |>.intervalIntegrable 0 t)
    have heval : ∫ τ in (0 : ℝ)..t, M * Real.exp (r * τ) =
        (M / r) * (Real.exp (r * t) - 1) := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ ↦ (M / r) * Real.exp (r * τ))
        (f' := fun τ ↦ M * Real.exp (r * τ))
        (fun τ _ ↦ by
          have hd := ((hasDerivAt_id τ).const_mul r).exp.const_mul (M / r)
          simp only [id_eq] at hd
          convert hd using 1
          field_simp [hr.ne'])
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
          |>.intervalIntegrable 0 t)
      rw [hint, mul_zero, Real.exp_zero, mul_one, mul_sub, mul_one]
    simpa only [heval, abs_of_nonneg ht] using hnorm
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hnorm : ‖∫ τ in t..0, g τ‖ ≤ ∫ τ in t..0, M * Real.exp (-r * τ) :=
      intervalIntegral.norm_integral_le_of_norm_le ht
        (Eventually.of_forall fun τ hτ ↦ by
          have habs : |τ| = -τ := abs_of_nonpos hτ.2
          simpa only [habs, mul_neg, neg_mul] using hg_le τ)
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
          |>.intervalIntegrable t 0)
    have heval : ∫ τ in t..0, M * Real.exp (-r * τ) =
        (M / r) * (Real.exp (r * (-t)) - 1) := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ ↦ -(M / r) * Real.exp (-r * τ))
        (f' := fun τ ↦ M * Real.exp (-r * τ))
        (fun τ _ ↦ by
          have hd := ((hasDerivAt_id τ).const_mul (-r)).exp.const_mul (-(M / r))
          simp only [id_eq] at hd
          convert hd using 1
          field_simp [hr.ne'])
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
          |>.intervalIntegrable t 0)
      rw [hint]
      simp only [mul_zero, Real.exp_zero, mul_one]
      have hneg : -r * t = r * (-t) := by ring
      rw [hneg]
      ring
    simpa only [heval, abs_of_nonpos ht] using hnorm

theorem norm_integral_zero_le_div_mul_exp {g : ℝ → E} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hg_cont : Continuous g) (hg_le : ∀ τ : ℝ, ‖g τ‖ ≤ M * Real.exp (r * |τ|)) (t : ℝ) :
    ‖∫ τ in (0 : ℝ)..t, g τ‖ ≤ (M / r) * Real.exp (r * |t|) :=
  (norm_integral_zero_le_exp_weighted hr hM hg_cont hg_le t).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (div_nonneg hM hr.le))

omit [NormedSpace ℝ E] in
theorem continuous_of_lipschitz {F : E → E} {Ltilde : ℝ}
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ Ltilde * ‖x - y‖) : Continuous F := by
  have hlip : LipschitzWith (Real.toNNReal (max Ltilde 0)) F :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal _ (le_max_right _ _), dist_eq_norm, dist_eq_norm]
      exact (hF x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact hlip.continuous

/-- Post-composition `τ ↦ F (y τ)` inside `ExpWeightedCont (2 * Ltilde) E` for a globally
`Ltilde`-Lipschitz map `F : E → E` with `0 < Ltilde` (`ms.tex` line 463). -/
@[expose] def compLip (F : E → E) {Ltilde : ℝ} (hLtilde : 0 < Ltilde)
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ Ltilde * ‖x - y‖)
    (y : ExpWeightedCont (2 * Ltilde) E) : ExpWeightedCont (2 * Ltilde) E where
  toFun := fun t ↦ F (y t)
  continuous_toFun := (continuous_of_lipschitz hF).comp y.continuous
  weighted_bound' := by
    refine ⟨‖F 0‖ + Ltilde * ‖y‖, fun t ↦ ?_⟩
    have htri : ‖F (y t)‖ ≤ ‖F (y t) - F 0‖ + ‖F 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (F (y t) - F 0) (F 0)
    have hlip : ‖F (y t) - F 0‖ ≤ Ltilde * ‖y t‖ := by
      simpa only [sub_zero] using hF (y t) 0
    have hyb := y.norm_apply_le_mul_exp t
    have hexp1 : 1 ≤ Real.exp (2 * Ltilde * |t|) :=
      Real.one_le_exp (mul_nonneg (by positivity) (abs_nonneg t))
    calc ‖F (y t)‖
        ≤ Ltilde * ‖y t‖ + ‖F 0‖ := by linarith
      _ ≤ Ltilde * (‖y‖ * Real.exp (2 * Ltilde * |t|)) +
            ‖F 0‖ * Real.exp (2 * Ltilde * |t|) := by
          gcongr
          exact le_mul_of_one_le_right (norm_nonneg _) hexp1
      _ = (‖F 0‖ + Ltilde * ‖y‖) * Real.exp (2 * Ltilde * |t|) := by ring

@[simp]
theorem compLip_apply (F : E → E) {Ltilde : ℝ} (hLtilde : 0 < Ltilde)
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ Ltilde * ‖x - y‖)
    (y : ExpWeightedCont (2 * Ltilde) E) (t : ℝ) :
    compLip F hLtilde hF y t = F (y t) := rfl

theorem norm_compLip_le (F : E → E) {Ltilde : ℝ} (hLtilde : 0 < Ltilde)
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ Ltilde * ‖x - y‖)
    (y : ExpWeightedCont (2 * Ltilde) E) :
    ‖compLip F hLtilde hF y‖ ≤ ‖F 0‖ + Ltilde * ‖y‖ := by
  refine ExpWeightedCont.norm_le_of_forall_le (by positivity) fun t ↦ ?_
  have htri : ‖F (y t)‖ ≤ ‖F (y t) - F 0‖ + ‖F 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (F (y t) - F 0) (F 0)
  have hlip : ‖F (y t) - F 0‖ ≤ Ltilde * ‖y t‖ := by
    simpa only [sub_zero] using hF (y t) 0
  have hyb := y.norm_apply_le_mul_exp t
  have hexp1 : 1 ≤ Real.exp (2 * Ltilde * |t|) :=
    Real.one_le_exp (mul_nonneg (by positivity) (abs_nonneg t))
  calc ‖compLip F hLtilde hF y t‖ = ‖F (y t)‖ := rfl
    _ ≤ Ltilde * ‖y t‖ + ‖F 0‖ := by linarith
    _ ≤ Ltilde * (‖y‖ * Real.exp (2 * Ltilde * |t|)) +
          ‖F 0‖ * Real.exp (2 * Ltilde * |t|) := by
        gcongr
        exact le_mul_of_one_le_right (norm_nonneg _) hexp1
    _ = (‖F 0‖ + Ltilde * ‖y‖) * Real.exp (2 * Ltilde * |t|) := by ring

/-- Picard integral operator `(picardOp F hLtilde hF v y)(t) = ∫ τ in 0..t, (F (y τ) + v τ)`
acting on `ExpWeightedCont (2 * Ltilde) E` (`ms.tex` lines 366–488). -/
@[expose] def picardOp (F : E → E) {Ltilde : ℝ} (hLtilde : 0 < Ltilde)
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ Ltilde * ‖x - y‖)
    (v y : ExpWeightedCont (2 * Ltilde) E) : ExpWeightedCont (2 * Ltilde) E where
  toFun := fun t ↦ ∫ τ in (0 : ℝ)..t, (F (y τ) + v τ)
  continuous_toFun := by
    have hcont : Continuous fun τ : ℝ ↦ F (y τ) + v τ :=
      ((continuous_of_lipschitz hF).comp y.continuous).add v.continuous
    exact intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0
  weighted_bound' := by
    let Fy := compLip F hLtilde hF y
    have hcont : Continuous fun τ : ℝ ↦ F (y τ) + v τ :=
      ((continuous_of_lipschitz hF).comp y.continuous).add v.continuous
    refine ⟨(‖Fy‖ + ‖v‖) / (2 * Ltilde), fun t ↦ ?_⟩
    refine norm_integral_zero_le_div_mul_exp (by positivity) (by positivity) hcont (fun τ ↦ ?_) t
    exact (norm_add_le _ _).trans (by
      have h1 := Fy.norm_apply_le_mul_exp τ
      have h2 := v.norm_apply_le_mul_exp τ
      rw [compLip_apply] at h1
      linarith)

@[simp]
theorem picardOp_apply (F : E → E) {Ltilde : ℝ} (hLtilde : 0 < Ltilde)
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ Ltilde * ‖x - y‖)
    (v y : ExpWeightedCont (2 * Ltilde) E) (t : ℝ) :
    picardOp F hLtilde hF v y t = ∫ τ in (0 : ℝ)..t, (F (y τ) + v τ) := rfl

/-- Weighted norm estimate `‖P(y)‖ ≤ (‖F ∘ y‖_w + ‖v‖_w) / (2 * \tilde L)`
(`ms.tex` eq. lines 485–486). -/
theorem norm_picardOp_le (F : E → E) {Ltilde : ℝ} (hLtilde : 0 < Ltilde)
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ Ltilde * ‖x - y‖)
    (v y : ExpWeightedCont (2 * Ltilde) E) :
    ‖picardOp F hLtilde hF v y‖ ≤ (‖compLip F hLtilde hF y‖ + ‖v‖) / (2 * Ltilde) := by
  let Fy := compLip F hLtilde hF y
  have hcont : Continuous fun τ : ℝ ↦ F (y τ) + v τ :=
    ((continuous_of_lipschitz hF).comp y.continuous).add v.continuous
  refine ExpWeightedCont.norm_le_of_forall_le (by positivity) fun t ↦ ?_
  exact norm_integral_zero_le_div_mul_exp (by positivity) (by positivity) hcont (fun τ ↦
    (norm_add_le _ _).trans (by
      have h1 := Fy.norm_apply_le_mul_exp τ
      have h2 := v.norm_apply_le_mul_exp τ
      rw [compLip_apply] at h1
      linarith)) t

/-- Contraction estimate `dist (P x) (P y) ≤ (1 / 2) * dist x y` on
`ExpWeightedCont (2 * \tilde L) E` (`ms.tex` lines 429–433). -/
theorem dist_picardOp_le (F : E → E) {Ltilde : ℝ} (hLtilde : 0 < Ltilde)
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ Ltilde * ‖x - y‖)
    (v x y : ExpWeightedCont (2 * Ltilde) E) :
    dist (picardOp F hLtilde hF v x) (picardOp F hLtilde hF v y) ≤ (1 / 2 : ℝ) * dist x y := by
  refine ExpWeightedCont.dist_le_of_forall_le (by positivity) fun t ↦ ?_
  rw [dist_eq_norm, picardOp_apply, picardOp_apply]
  have hcx : Continuous fun τ : ℝ ↦ F (x τ) + v τ :=
    ((continuous_of_lipschitz hF).comp x.continuous).add v.continuous
  have hcy : Continuous fun τ : ℝ ↦ F (y τ) + v τ :=
    ((continuous_of_lipschitz hF).comp y.continuous).add v.continuous
  rw [← intervalIntegral.integral_sub (hcx.intervalIntegrable 0 t) (hcy.intervalIntegrable 0 t)]
  have hsub : (fun τ : ℝ ↦ F (x τ) + v τ - (F (y τ) + v τ)) = fun τ ↦ F (x τ) - F (y τ) := by
    ext τ; abel
  rw [hsub]
  have hcdiff : Continuous fun τ : ℝ ↦ F (x τ) - F (y τ) :=
    ((continuous_of_lipschitz hF).comp x.continuous).sub
      ((continuous_of_lipschitz hF).comp y.continuous)
  have hbound := norm_integral_zero_le_div_mul_exp (r := 2 * Ltilde) (M := Ltilde * dist x y)
    (by positivity) (mul_nonneg hLtilde.le dist_nonneg) hcdiff (fun τ ↦ by
      refine (hF (x τ) (y τ)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using ExpWeightedCont.dist_apply_le_mul_exp x y τ)
        hLtilde.le) t
  have hcoeff : Ltilde * dist x y / (2 * Ltilde) = (1 / 2 : ℝ) * dist x y := by
    field_simp [hLtilde.ne']
  simpa only [hcoeff] using hbound

section CompletePicard

variable [CompleteSpace E]

/-- Existence and uniqueness of the fixed point of `picardOp` in `ExpWeightedCont (2 * \tilde L) E`
via `banach_contraction_principle`. -/
theorem existsUnique_fixedPoint_picardOp (F : E → E) {Ltilde : ℝ} (hLtilde : 0 < Ltilde)
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ Ltilde * ‖x - y‖) (v : ExpWeightedCont (2 * Ltilde) E) :
    ∃! Y : ExpWeightedCont (2 * Ltilde) E, picardOp F hLtilde hF v Y = Y :=
  banach_contraction_principle (c := 1 / 2) (by norm_num) (by norm_num)
    (dist_picardOp_le F hLtilde hF v)

private theorem ode_of_fixedPoint_picardOp (F : E → E) {Ltilde : ℝ} (hLtilde : 0 < Ltilde)
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ Ltilde * ‖x - y‖)
    {v Y : ExpWeightedCont (2 * Ltilde) E} (hfix : picardOp F hLtilde hF v Y = Y) :
    Y 0 = 0 ∧ ∀ t : ℝ, HasDerivAt Y (F (Y t) + v t) t := by
  refine ⟨?_, fun t ↦ ?_⟩
  · have h0 := congrArg (fun g : ExpWeightedCont (2 * Ltilde) E ↦ g 0) hfix
    simpa only [picardOp_apply, intervalIntegral.integral_same] using h0.symm
  · have hcont : Continuous fun τ : ℝ ↦ F (Y τ) + v τ :=
      ((continuous_of_lipschitz hF).comp Y.continuous).add v.continuous
    have hd := (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hfun : (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, (F (Y τ) + v τ)) = Y := by
      ext s
      exact congrArg (fun g : ExpWeightedCont (2 * Ltilde) E ↦ g s) hfix
    rwa [hfun] at hd

omit [CompleteSpace E] in
private theorem eq_of_hasDerivAt_lip {F : E → E} {L : ℝ}
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) {v : ℝ → E}
    {Y₁ Y₂ : ℝ → E} (hY₁0 : Y₁ 0 = 0) (hY₂0 : Y₂ 0 = 0)
    (hY₁ : ∀ t : ℝ, HasDerivAt Y₁ (F (Y₁ t) + v t) t)
    (hY₂ : ∀ t : ℝ, HasDerivAt Y₂ (F (Y₂ t) + v t) t) :
    Y₁ = Y₂ := by
  ext t
  have hcont : Continuous (fun s ↦ Y₁ s - Y₂ s) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hY₁ s).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun s ↦ (hY₂ s).continuousAt)
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun s ↦ Y₁ s - Y₂ s) (f' := fun s ↦ F (Y₁ s) - F (Y₂ s))
    (a := min 0 t) (b := max 0 t) (t₀ := 0) (δ := 0) (K := L) (ε := 0)
    ⟨min_le_left _ _, le_max_left _ _⟩ hcont.continuousOn
    (fun s _ ↦ by
      have hd := (hY₁ s).sub (hY₂ s)
      convert hd using 1
      abel)
    (by simp [hY₁0, hY₂0])
    (fun s _ ↦ by simpa only [add_zero] using hF (Y₁ s) (Y₂ s))
    t ⟨min_le_right _ _, le_max_right _ _⟩
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- Global existence and uniqueness of solutions `Y : ℝ → E` to `Y'(t) = F (Y t) + v t` with
`Y 0 = 0`, together with membership in `ExpWeightedCont (2 * \tilde L) E` (`0 < \tilde L`). -/
theorem existsUnique_companion_ode_expWeighted (F : E → E) {Ltilde : ℝ} (hLtilde : 0 < Ltilde)
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ Ltilde * ‖x - y‖) (v : ExpWeightedCont (2 * Ltilde) E) :
    ∃ Yw : ExpWeightedCont (2 * Ltilde) E,
      ((Yw : ℝ → E) 0 = 0 ∧ ∀ t : ℝ, HasDerivAt Yw (F (Yw t) + v t) t) ∧
      (∀ Z : ℝ → E, Z 0 = 0 → (∀ t : ℝ, HasDerivAt Z (F (Z t) + v t) t) → Z = Yw) := by
  obtain ⟨Yw, hfix, _⟩ := existsUnique_fixedPoint_picardOp F hLtilde hF v
  obtain ⟨h0, hd⟩ := ode_of_fixedPoint_picardOp F hLtilde hF hfix
  exact ⟨Yw, ⟨h0, hd⟩, fun Z hZ0 hZd ↦ eq_of_hasDerivAt_lip hF hZ0 h0 hZd hd⟩

end CompletePicard

end PicardContraction

/-! ### Section 5.3: Repaired Section 5 Nonlinear `n`-th Order Theorem -/

section RepairedSection5

private lemma lipschitz_continuous_scalar {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf_lip : ∀ x y : EuclideanSpace ℝ (Fin n), |f x - f y| ≤ L * ‖x - y‖) :
    Continuous f := by
  have hlip : LipschitzWith (Real.toNNReal (max L 0)) f :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal _ (le_max_right _ _), Real.dist_eq, dist_eq_norm]
      exact (hf_lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact hlip.continuous

/-- **Repaired Section 5 Existence & Uniqueness** (`ms.tex` lines 341–353):
assuming `0 < n`, `1 < n ∨ 0 < L` (so `\tilde L > 0`), `f` globally `L`-Lipschitz, and
`u ∈ \mathcal{C}_{\tilde L}` (`IsExpWeightedBound (2 * companionLipConst n L) u`), the IVP
`y^(n)(t) + f(ȳ(t)) = u(t)` with `y^(k)(0) = 0` (`k < n`) has a unique global `C^n` solution on
`ℝ`. -/
theorem scalar_ode_expWeighted_existsUnique {n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf_lip : ∀ x y : EuclideanSpace ℝ (Fin n), |f x - f y| ≤ L * ‖x - y‖)
    (hdeg : 1 < n ∨ 0 < L)
    {u : ℝ → ℝ} (hu : IsExpWeightedBound (2 * companionLipConst n L) u) :
    ∃! y : ℝ → ℝ, ContDiff ℝ n y ∧
      (∀ k : ℕ, k < n → iteratedDeriv k y 0 = 0) ∧
      (∀ t : ℝ, iteratedDeriv n y t + f (stateJet n y t) = u t) := by
  let Ltilde := companionLipConst n L
  have hLtilde : 0 < Ltilde := companionLipConst_pos hdeg
  have hv : IsExpWeightedBound (2 * Ltilde) (companionInput n u) :=
    (isExpWeightedBound_companionInput_iff hn (2 * Ltilde) u).mpr hu
  let vw : ExpWeightedCont (2 * Ltilde) (EuclideanSpace ℝ (Fin n)) :=
    ExpWeightedCont.ofBound hv
  obtain ⟨Yw, ⟨hY0, hYd⟩, hYuniq⟩ :=
    existsUnique_companion_ode_expWeighted (companionField n f) hLtilde
      (lipschitzWith_companionField hn hf_lip) vw
  have hf_cont : Continuous f := lipschitz_continuous_scalar hf_lip
  have hu_cont : Continuous u := hu.1
  have hsc := scalar_ode_of_companion_ode hn hf_cont hu_cont hY0 hYd
  let y : ℝ → ℝ := fun t ↦ Yw t ⟨0, hn⟩
  refine ⟨y, ⟨hsc.1, hsc.2.1, hsc.2.2.2⟩, ?_⟩
  rintro y₂ ⟨hy₂_cd, hy₂_0, hy₂_ode⟩
  have hcomp := companion_ode_of_scalar_ode hn hy₂_cd hy₂_0 hy₂_ode
  have hYeq : stateJet n y₂ = Yw := hYuniq (stateJet n y₂) hcomp.1 hcomp.2
  ext t
  have hpt := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩)
    (congrFun hYeq t)
  simpa only [stateJet_apply, iteratedDeriv_zero, y] using hpt

/-- **Repaired Section 5 Exponential Growth Bound** (`ms.tex` line 351):
every `C^n` solution `y` under the repaired Section 5 hypotheses satisfies
`stateJet n y ∈ ExpWeightedCont (2 * companionLipConst n L) _` and hence
`‖stateJet n y t‖ ≤ K * Real.exp (2 * companionLipConst n L * |t|)` and
`|y t| ≤ K * Real.exp (2 * companionLipConst n L * |t|)` for some `K ≥ 0`. -/
theorem scalar_ode_expWeighted_growth {n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf_lip : ∀ x y : EuclideanSpace ℝ (Fin n), |f x - f y| ≤ L * ‖x - y‖)
    (hdeg : 1 < n ∨ 0 < L)
    {u : ℝ → ℝ} (hu : IsExpWeightedBound (2 * companionLipConst n L) u)
    {y : ℝ → ℝ} (hy_cd : ContDiff ℝ n y)
    (hy_0 : ∀ k : ℕ, k < n → iteratedDeriv k y 0 = 0)
    (hy_ode : ∀ t : ℝ, iteratedDeriv n y t + f (stateJet n y t) = u t) :
    IsExpWeightedBound (2 * companionLipConst n L) (stateJet n y) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
        ‖stateJet n y t‖ ≤ K * Real.exp (2 * companionLipConst n L * |t|) ∧
        |y t| ≤ K * Real.exp (2 * companionLipConst n L * |t|) := by
  let Ltilde := companionLipConst n L
  have hLtilde : 0 < Ltilde := companionLipConst_pos hdeg
  have hv : IsExpWeightedBound (2 * Ltilde) (companionInput n u) :=
    (isExpWeightedBound_companionInput_iff hn (2 * Ltilde) u).mpr hu
  let vw : ExpWeightedCont (2 * Ltilde) (EuclideanSpace ℝ (Fin n)) :=
    ExpWeightedCont.ofBound hv
  obtain ⟨Yw, ⟨hY0, hYd⟩, hYuniq⟩ :=
    existsUnique_companion_ode_expWeighted (companionField n f) hLtilde
      (lipschitzWith_companionField hn hf_lip) vw
  have hcomp := companion_ode_of_scalar_ode hn hy_cd hy_0 hy_ode
  have hYeq : stateJet n y = Yw := hYuniq (stateJet n y) hcomp.1 hcomp.2
  refine ⟨?_, ‖Yw‖, norm_nonneg Yw, fun t ↦ ?_⟩
  · rw [hYeq]
    exact Yw.isExpWeightedBound
  · have hjet : ‖stateJet n y t‖ ≤ ‖Yw‖ * Real.exp (2 * Ltilde * |t|) := by
      rw [hYeq]
      exact Yw.norm_apply_le_mul_exp t
    have hy_le : |y t| ≤ ‖stateJet n y t‖ := by
      have hcoord := PiLp.norm_apply_le (stateJet n y t) ⟨0, hn⟩
      simpa only [stateJet_apply, iteratedDeriv_zero, Real.norm_eq_abs] using hcoord
    exact ⟨hjet, hy_le.trans hjet⟩

/-- Combined repaired Section 5 existence, global `C^n` uniqueness, and exponential growth
theorem (`ms.tex` lines 341–353). -/
theorem sec5_nonlinear_ode_existsUnique_bound {n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf_lip : ∀ x y : EuclideanSpace ℝ (Fin n), |f x - f y| ≤ L * ‖x - y‖)
    (hdeg : 1 < n ∨ 0 < L)
    {u : ℝ → ℝ} (hu : IsExpWeightedBound (2 * companionLipConst n L) u) :
    ∃ y : ℝ → ℝ,
      (ContDiff ℝ n y ∧
        (∀ k : ℕ, k < n → iteratedDeriv k y 0 = 0) ∧
        (∀ t : ℝ, iteratedDeriv n y t + f (stateJet n y t) = u t)) ∧
      (∀ y' : ℝ → ℝ, ContDiff ℝ n y' →
        (∀ k : ℕ, k < n → iteratedDeriv k y' 0 = 0) →
        (∀ t : ℝ, iteratedDeriv n y' t + f (stateJet n y' t) = u t) → y' = y) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
        ‖stateJet n y t‖ ≤ K * Real.exp (2 * companionLipConst n L * |t|) ∧
        |y t| ≤ K * Real.exp (2 * companionLipConst n L * |t|)) := by
  obtain ⟨y, hy, huniq⟩ := scalar_ode_expWeighted_existsUnique hn hf_lip hdeg hu
  obtain ⟨_, K, hK0, hK⟩ :=
    scalar_ode_expWeighted_growth hn hf_lip hdeg hu hy.1 hy.2.1 hy.2.2
  exact ⟨y, hy, fun y' hc h0 hode ↦ huniq y' ⟨hc, h0, hode⟩, K, hK0, hK⟩

end RepairedSection5

/-! ### Section 5.4: Source Discrepancy Counterexamples (`ms.tex` lines 341–353) -/

section Section5Errata

/-- **Section 5 Source Erratum A (`ms.tex` lines 341–353)**:
the source statement omits the growth hypothesis `u ∈ \mathcal{C}_{\tilde L}` (used on
`ms.tex` lines 450, 460). For `n = 1, L = 1`, `f(y) = y` (`C^∞`, `1`-Lipschitz), and continuous
forcing `u(t) = (2t + 1) e^{t^2} - 1`, the unique `C^1` solution `y(t) = e^{t^2} - 1` violates
`|y(t)| ≤ K e^{2 \tilde L |t|}` for every `K : ℝ`. -/
theorem erratum_sec5_omitted_weighted_input_bound :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let u : ℝ → ℝ := fun t ↦ (2 * t + 1) * Real.exp (t ^ 2) - 1
    let y : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2) - 1
    ContDiff ℝ 2 f ∧
      (∀ x z : EuclideanSpace ℝ (Fin 1), |f x - f z| ≤ 1 * ‖x - z‖) ∧
      Continuous u ∧
      ContDiff ℝ 1 y ∧
      (∀ k : ℕ, k < 1 → iteratedDeriv k y 0 = 0) ∧
      (∀ t : ℝ, iteratedDeriv 1 y t + f (stateJet 1 y t) = u t) ∧
      (¬ IsExpWeightedBound (2 * companionLipConst 1 1) u) ∧
      (¬ ∃ K : ℝ, ∀ t : ℝ, |y t| ≤ K * Real.exp (2 * companionLipConst 1 1 * |t|)) := by
  intro f u y
  have hf_cd : ContDiff ℝ 2 f :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hf_lip : ∀ x z : EuclideanSpace ℝ (Fin 1), |f x - f z| ≤ 1 * ‖x - z‖ := fun x z ↦ by
    rw [one_mul]
    simpa only [f, ← PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) 0
  have hu_cont : Continuous u := by fun_prop
  have hy_cd : ContDiff ℝ 1 y :=
    ((contDiff_id.pow 2).exp).sub contDiff_const
  have hy_0 : ∀ k : ℕ, k < 1 → iteratedDeriv k y 0 = 0 := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [y]
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (2 * t * Real.exp (t ^ 2)) t := fun t ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    simpa only [mul_comm] using (hpow.exp.sub_const (1 : ℝ))
  have hy_ode : ∀ t : ℝ, iteratedDeriv 1 y t + f (stateJet 1 y t) = u t := fun t ↦ by
    rw [iteratedDeriv_one, (hy_deriv t).deriv]
    simp only [f, stateJet_apply, Fin.val_zero, iteratedDeriv_zero, y, u]
    ring
  have hL1 : companionLipConst 1 1 = 1 := companionLipConst_one 1 zero_le_one
  have hy_nobound : ¬ ∃ K : ℝ, ∀ t : ℝ, |y t| ≤ K * Real.exp (2 * companionLipConst 1 1 * |t|) := by
    rintro ⟨K, hK⟩
    let t : ℝ := max 3 (K + 1)
    have ht3 : 3 ≤ t := le_max_left _ _
    have htK : K + 1 ≤ t := le_max_right _ _
    have ht0 : 0 ≤ t := by linarith
    have hexp_sq_ge1 : 1 ≤ Real.exp (t ^ 2) := Real.one_le_exp (sq_nonneg t)
    have hexp_2t_ge1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have hquad : t ≤ t ^ 2 - 2 * t := by nlinarith
    have hexp_diff : K + 2 ≤ Real.exp (t ^ 2 - 2 * t) := by
      have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
      have h2 : Real.exp t ≤ Real.exp (t ^ 2 - 2 * t) := Real.exp_le_exp.mpr hquad
      linarith
    have hmul : (K + 2) * Real.exp (2 * t) ≤ Real.exp (t ^ 2) := by
      have heq : Real.exp (t ^ 2 - 2 * t) * Real.exp (2 * t) = Real.exp (t ^ 2) := by
        rw [← Real.exp_add, sub_add_cancel]
      calc (K + 2) * Real.exp (2 * t)
          ≤ Real.exp (t ^ 2 - 2 * t) * Real.exp (2 * t) :=
            mul_le_mul_of_nonneg_right hexp_diff (Real.exp_pos _).le
        _ = Real.exp (t ^ 2) := heq
    have hbound_t := hK t
    rw [hL1, mul_one, abs_of_nonneg ht0] at hbound_t
    have hy_nonneg : 0 ≤ y t := by simp only [y]; linarith
    rw [abs_of_nonneg hy_nonneg] at hbound_t
    dsimp only [y] at hbound_t
    linarith
  have hu_nobound : ¬ IsExpWeightedBound (2 * companionLipConst 1 1) u := by
    rintro ⟨_, K, hK⟩
    let t : ℝ := max 3 (K + 2)
    have ht3 : 3 ≤ t := le_max_left _ _
    have htK : K + 2 ≤ t := le_max_right _ _
    have ht0 : 0 ≤ t := by linarith
    have hexp_2t_ge1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have hexp_sq_ge1 : 1 ≤ Real.exp (t ^ 2) := Real.one_le_exp (sq_nonneg t)
    have hquad : t ≤ t ^ 2 - 2 * t := by nlinarith
    have hexp_diff : K + 3 ≤ Real.exp (t ^ 2 - 2 * t) := by
      have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
      have h2 : Real.exp t ≤ Real.exp (t ^ 2 - 2 * t) := Real.exp_le_exp.mpr hquad
      linarith
    have hmul : (K + 3) * Real.exp (2 * t) ≤ Real.exp (t ^ 2) := by
      have heq : Real.exp (t ^ 2 - 2 * t) * Real.exp (2 * t) = Real.exp (t ^ 2) := by
        rw [← Real.exp_add, sub_add_cancel]
      calc (K + 3) * Real.exp (2 * t)
          ≤ Real.exp (t ^ 2 - 2 * t) * Real.exp (2 * t) :=
            mul_le_mul_of_nonneg_right hexp_diff (Real.exp_pos _).le
        _ = Real.exp (t ^ 2) := heq
    have h2t1 : 1 ≤ 2 * t + 1 := by linarith
    have hu_ge : Real.exp (t ^ 2) - 1 ≤ u t := by
      dsimp only [u]
      nlinarith
    have hu_nonneg : 0 ≤ u t := by linarith
    have hbound_t := hK t
    rw [hL1, mul_one, Real.norm_eq_abs, abs_of_nonneg hu_nonneg, abs_of_nonneg ht0] at hbound_t
    linarith
  exact ⟨hf_cd, hf_lip, hu_cont, hy_cd, hy_0, hy_ode, hu_nobound, hy_nobound⟩

/-- **Section 5 Source Erratum B (`ms.tex` lines 341–353)**:
when `n = 1` and `L = 0`, we have `\tilde L = 0` (violating `0 < \tilde L` on `ms.tex` lines
366, 415, 481, 485). For `f ≡ 0` (`C^∞`, `0`-Lipschitz) and constant forcing
`u ≡ 1 ∈ \mathcal{C}_0`, the unique `C^1` solution `y(t) = t` violates
`|y(t)| ≤ K e^{2 \tilde L |t|} = K`. -/
theorem erratum_sec5_degenerate_zero_lip :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let u : ℝ → ℝ := fun _ ↦ 1
    let y : ℝ → ℝ := fun t ↦ t
    ContDiff ℝ 2 f ∧
      (∀ x z : EuclideanSpace ℝ (Fin 1), |f x - f z| ≤ 0 * ‖x - z‖) ∧
      companionLipConst 1 0 = 0 ∧
      IsExpWeightedBound (2 * companionLipConst 1 0) u ∧
      ContDiff ℝ 1 y ∧
      (∀ k : ℕ, k < 1 → iteratedDeriv k y 0 = 0) ∧
      (∀ t : ℝ, iteratedDeriv 1 y t + f (stateJet 1 y t) = u t) ∧
      (¬ ∃ K : ℝ, ∀ t : ℝ, |y t| ≤ K * Real.exp (2 * companionLipConst 1 0 * |t|)) := by
  intro f u y
  have hL0 : companionLipConst 1 0 = 0 := companionLipConst_one 0 le_rfl
  refine ⟨contDiff_const, fun _ _ ↦ by simp [f], hL0, ?_, contDiff_id, ?_, ?_, ?_⟩
  · refine ⟨continuous_const, 1, fun t ↦ ?_⟩
    simp [u, hL0]
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [y]
  · intro t
    simp [y, f, u]
  · rintro ⟨K, hK⟩
    have ht := hK (max 0 K + 1)
    rw [hL0, mul_zero, zero_mul, Real.exp_zero, mul_one] at ht
    have hpos : 0 ≤ max 0 K + 1 := by positivity
    dsimp only [y] at ht
    rw [abs_of_nonneg hpos] at ht
    linarith [le_max_right (0 : ℝ) K]

end Section5Errata

/-! ### Section 6: Uniform Convergence of Piecewise Linear ODE Solutions on `[0, T]` -/

section Section6Convergence

/-- Uniform limit on compact sets of globally `L`-Lipschitz functions is globally `L`-Lipschitz. -/
theorem lipschitz_of_tendstoUniformlyOn_compact {n : ℕ} {L : ℝ}
    {f_h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_lip : ∀ h : ℕ, ∀ x z : EuclideanSpace ℝ (Fin n), |f_h h x - f_h h z| ≤ L * ‖x - z‖)
    (hf_conv : ∀ D : Set (EuclideanSpace ℝ (Fin n)), IsCompact D →
      TendstoUniformlyOn f_h f atTop D) :
    ∀ x z : EuclideanSpace ℝ (Fin n), |f x - f z| ≤ L * ‖x - z‖ := by
  intro x z
  let D : Set (EuclideanSpace ℝ (Fin n)) := {x, z}
  have hD : IsCompact D := (Set.Finite.insert x (Set.finite_singleton z)).isCompact
  have htu := hf_conv D hD
  have hx : Tendsto (fun h ↦ f_h h x) atTop (𝓝 (f x)) :=
    htu.tendsto_at (by simp [D])
  have hz : Tendsto (fun h ↦ f_h h z) atTop (𝓝 (f z)) :=
    htu.tendsto_at (by simp [D])
  exact le_of_tendsto (hx.sub hz).abs (Eventually.of_forall fun h ↦ hf_lip h x z)

/-- Global existence and uniqueness of `C^n` solutions to `y^(n) + f(ȳ) = u` with zero initial
conditions for every `0 < n`, globally `L`-Lipschitz `f` (including `\tilde L = 0`), and
continuous `u : ℝ → ℝ`. -/
theorem existsUnique_scalar_ode_global {n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf_lip : ∀ x y : EuclideanSpace ℝ (Fin n), |f x - f y| ≤ L * ‖x - y‖)
    {u : ℝ → ℝ} (hu_cont : Continuous u) :
    ∃! y : ℝ → ℝ, ContDiff ℝ n y ∧
      (∀ k : ℕ, k < n → iteratedDeriv k y 0 = 0) ∧
      (∀ t : ℝ, iteratedDeriv n y t + f (stateJet n y t) = u t) := by
  have hf_cont : Continuous f := lipschitz_continuous_scalar hf_lip
  let F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t x ↦ companionField n f x + companionInput n u t
  have hF_cont : Continuous (uncurry F) :=
    (continuous_companionField hf_cont).comp continuous_snd |>.add
      ((continuous_companionInput hu_cont).comp continuous_fst)
  have hF_lip : ∀ τ : ℝ, ∀ x z : EuclideanSpace ℝ (Fin n),
      ‖F τ x - F τ z‖ ≤ companionLipConst n L * ‖x - z‖ := fun τ x z ↦ by
    simpa only [F, add_sub_add_right_eq_sub] using lipschitzWith_companionField hn hf_lip x z
  let Y : ℝ → EuclideanSpace ℝ (Fin n) := ODE.nonautFlowGlobal F 0 0
  have hY0 : Y 0 = 0 := ODE.nonautFlowGlobal_init F 0 0
  have hYd : ∀ t : ℝ, HasDerivAt Y (F t (Y t)) t := fun t ↦
    ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 0 t
  have hsc := scalar_ode_of_companion_ode hn hf_cont hu_cont hY0 hYd
  refine ⟨fun t ↦ Y t ⟨0, hn⟩, ⟨hsc.1, hsc.2.1, hsc.2.2.2⟩, ?_⟩
  rintro y₂ ⟨hy₂_cd, hy₂_0, hy₂_ode⟩
  have hcomp := companion_ode_of_scalar_ode hn hy₂_cd hy₂_0 hy₂_ode
  have hYeq : ∀ t : ℝ, stateJet n y₂ t = Y t := fun t ↦
    ODE.eq_nonautFlowGlobal_of_hasDerivAt hF_cont hF_lip hcomp.1 hcomp.2 t
  ext t
  have hpt := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) (hYeq t)
  simpa only [stateJet_apply, iteratedDeriv_zero] using hpt

private lemma norm_companionField_sub_companionField {n : ℕ} (hn : 0 < n)
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖companionField n f₁ x - companionField n f₂ x‖ = |f₁ x - f₂ x| := by
  have hsq : ‖companionField n f₁ x - companionField n f₂ x‖ ^ 2 = |f₁ x - f₂ x| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin n,
        ‖companionField n f₁ x i - companionField n f₂ x i‖ ^ 2 =
          if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then |f₁ x - f₂ x| ^ 2 else 0 := by
      intro i
      by_cases hi : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      · subst hi
        simp [companionField_apply_last hn, Real.norm_eq_abs, sq_abs]
        ring
      · have hlt : i.1 + 1 < n := by
          have hne : i.1 ≠ n - 1 := fun heq ↦ hi (Fin.ext heq)
          omega
        simp [hi, companionField_apply_lt _ _ hlt]
    have hsum : ∑ i : Fin n, ‖(companionField n f₁ x - companionField n f₂ x) i‖ ^ 2 =
        ∑ i : Fin n,
          if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then |f₁ x - f₂ x| ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by simpa only [PiLp.sub_apply] using hterm i
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hsum
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (abs_nonneg _)]

/-- Quantitative Grönwall norm bound on `[0, T]` derived directly via `gronwall_differential_ineq`
applied to the smooth regularization `w(t) = √(‖Z t‖² + δ²)` as `δ → 0⁺` (`ms.tex` lines
569–576), covering both `0 < Ltilde` and `Ltilde = 0`. -/
private theorem gronwall_euclidean_norm_of_zero {n : ℕ} {T Ltilde ε : ℝ} (hT : 0 ≤ T)
    (hL : 0 ≤ Ltilde) (_hε : 0 ≤ ε)
    {Z Z' : ℝ → EuclideanSpace ℝ (Fin n)} (hZ0 : Z 0 = 0)
    (hZ : ∀ t : ℝ, HasDerivAt Z (Z' t) t)
    (hbound : ∀ t ∈ Icc 0 T, ‖Z' t‖ ≤ Ltilde * ‖Z t‖ + ε) :
    ∀ t ∈ Icc 0 T,
      ‖Z t‖ ≤ if Ltilde = 0 then ε * t else ε * ((Real.exp (Ltilde * t) - 1) / Ltilde) := by
  intro t ht
  have hδ_bound : ∀ δ : ℝ, 0 < δ →
      ‖Z t‖ ≤ δ * Real.exp (Ltilde * t) +
        (if Ltilde = 0 then ε * t else ε * ((Real.exp (Ltilde * t) - 1) / Ltilde)) := by
    intro δ hδ
    let w : ℝ → ℝ := fun s ↦ Real.sqrt (‖Z s‖ ^ 2 + δ ^ 2)
    let w' : ℝ → ℝ := fun s ↦ ⟪Z s, Z' s⟫ / w s
    have hw_pos : ∀ s : ℝ, 0 < w s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun s ↦ (hZ s).continuousAt
    have hw_cont : ContinuousOn w (Icc 0 T) :=
      (Real.continuous_sqrt.comp ((hZc.norm.pow 2).add continuous_const)).continuousOn
    have hw_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt w (w' s) s := fun s _ ↦ by
      have hsq : HasDerivAt (fun r ↦ ‖Z r‖ ^ 2 + δ ^ 2) (2 * ⟪Z s, Z' s⟫) s := by
        have hin : HasDerivAt (fun r ↦ ⟪Z r, Z r⟫) (⟪Z s, Z' s⟫ + ⟪Z' s, Z s⟫) s :=
          (hZ s).inner ℝ (hZ s)
        have hfun : (fun r ↦ ‖Z r‖ ^ 2 + δ ^ 2) = fun r ↦ ⟪Z r, Z r⟫ + δ ^ 2 := by
          ext r; rw [real_inner_self_eq_norm_sq]
        rw [hfun]
        convert (hin.add_const (δ ^ 2)) using 1
        rw [real_inner_comm (Z' s) (Z s), two_mul]
      have hrt := hsq.sqrt (by positivity)
      convert hrt using 1
      dsimp only [w', w]
      have hwne : Real.sqrt (‖Z s‖ ^ 2 + δ ^ 2) ≠ 0 := (hw_pos s).ne'
      field_simp [hwne]
    have hw_ineq : ∀ s ∈ Ioo 0 T, w' s ≤ Ltilde * w s + ε := fun s hs ↦ by
      have hnorm_le_w : ‖Z s‖ ≤ w s := by
        dsimp only [w]
        conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (Z s))]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
      have hcs : w' s ≤ ‖Z' s‖ := by
        dsimp only [w']
        rw [div_le_iff₀ (hw_pos s)]
        calc ⟪Z s, Z' s⟫ ≤ |⟪Z s, Z' s⟫| := le_abs_self _
          _ ≤ ‖Z s‖ * ‖Z' s‖ := abs_real_inner_le_norm _ _
          _ ≤ w s * ‖Z' s‖ := mul_le_mul_of_nonneg_right hnorm_le_w (norm_nonneg (Z' s))
          _ = ‖Z' s‖ * w s := mul_comm _ _
      calc w' s ≤ ‖Z' s‖ := hcs
        _ ≤ Ltilde * ‖Z s‖ + ε := hbound s (Ioo_subset_Icc_self hs)
        _ ≤ Ltilde * w s + ε := by gcongr
    have hgr := gronwall_differential_ineq hT hw_cont hw_deriv
      continuousOn_const continuousOn_const hw_ineq t ht
    have hw0 : w 0 = δ := by
      simp only [w, hZ0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, Real.sqrt_sq hδ.le]
    have hnorm_le_wt : ‖Z t‖ ≤ w t := by
      dsimp only [w]
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (Z t))]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    have hint1 : ∫ _s in (0 : ℝ)..t, Ltilde = Ltilde * t := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    have hint2 : ∫ s in (0 : ℝ)..t, ε * Real.exp (∫ _τ in s..t, Ltilde) =
        if Ltilde = 0 then ε * t else ε * ((Real.exp (Ltilde * t) - 1) / Ltilde) := by
      have hcongr : ∫ s in (0 : ℝ)..t, ε * Real.exp (∫ _τ in s..t, Ltilde) =
          ∫ s in (0 : ℝ)..t, ε * Real.exp (Ltilde * (t - s)) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) Ltilde]
      rw [hcongr]
      by_cases hL0 : Ltilde = 0
      · subst hL0
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      · simp only [ite_eq_right hL0]
        have hLpos : 0 < Ltilde := lt_of_le_of_ne hL (Ne.symm hL0)
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s ↦ -(ε / Ltilde) * Real.exp (Ltilde * (t - s)))
          (f' := fun s ↦ ε * Real.exp (Ltilde * (t - s)))
          (fun s _ ↦ by
            have hlin : HasDerivAt (fun r ↦ Ltilde * (t - r)) (-Ltilde) s := by
              simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul Ltilde
            convert hlin.exp.const_mul (-(ε / Ltilde)) using 1
            field_simp [hLpos.ne'])
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 t)
        rw [heval, sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
        ring
    rw [hw0, hint1, hint2] at hgr
    exact hnorm_le_wt.trans hgr
  set B : ℝ := if Ltilde = 0 then ε * t else ε * ((Real.exp (Ltilde * t) - 1) / Ltilde)
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (‖Z t‖ - B) / (2 * Real.exp (Ltilde * t))
  have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
  have hbad := hδ_bound δ hδpos
  have hcalc : δ * Real.exp (Ltilde * t) = (‖Z t‖ - B) / 2 := by
    simp only [δ]
    have hexpne : Real.exp (Ltilde * t) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexpne]
  change ‖Z t‖ ≤ δ * Real.exp (Ltilde * t) + B at hbad
  rw [hcalc] at hbad
  linarith

/-- **Section 6 Quantitative Grönwall Difference Bound** (`ms.tex` eq. line 575):
for two `C^n` solutions `y₁, y₂` with zero initial conditions on `[0, T]`, if `f₁` is globally
`L`-Lipschitz, `|f₁(ȳ₂(t)) - f₂(ȳ₂(t))| ≤ ε_f`, and `|u₁(t) - u₂(t)| ≤ ε_u` on `[0, T]`, then
both `‖stateJet n y₁ t - stateJet n y₂ t‖` and `|y₁ t - y₂ t|` are bounded by
`(ε_f + ε_u) * (exp (\tilde L * t) - 1) / \tilde L` (or `(ε_f + ε_u) * t` if `\tilde L = 0`). -/
theorem norm_stateJet_sub_le_of_ode_diff {n : ℕ} (hn : 0 < n) {T L εf εu : ℝ}
    (hT : 0 ≤ T) (hεf : 0 ≤ εf) (hεu : 0 ≤ εu)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {u₁ u₂ y₁ y₂ : ℝ → ℝ}
    (hf₁_lip : ∀ x z : EuclideanSpace ℝ (Fin n), |f₁ x - f₁ z| ≤ L * ‖x - z‖)
    (hy₁_cd : ContDiff ℝ n y₁) (hy₁_0 : ∀ k : ℕ, k < n → iteratedDeriv k y₁ 0 = 0)
    (hy₁_ode : ∀ t : ℝ, iteratedDeriv n y₁ t + f₁ (stateJet n y₁ t) = u₁ t)
    (hy₂_cd : ContDiff ℝ n y₂) (hy₂_0 : ∀ k : ℕ, k < n → iteratedDeriv k y₂ 0 = 0)
    (hy₂_ode : ∀ t : ℝ, iteratedDeriv n y₂ t + f₂ (stateJet n y₂ t) = u₂ t)
    (hf_diff : ∀ t ∈ Icc 0 T, |f₁ (stateJet n y₂ t) - f₂ (stateJet n y₂ t)| ≤ εf)
    (hu_diff : ∀ t ∈ Icc 0 T, |u₁ t - u₂ t| ≤ εu) :
    ∀ t ∈ Icc 0 T,
      ‖stateJet n y₁ t - stateJet n y₂ t‖ ≤
        (if companionLipConst n L = 0 then (εf + εu) * t
        else (εf + εu) * ((Real.exp (companionLipConst n L * t) - 1) / companionLipConst n L)) ∧
      |y₁ t - y₂ t| ≤
        (if companionLipConst n L = 0 then (εf + εu) * t
        else (εf + εu) * ((Real.exp (companionLipConst n L * t) - 1) / companionLipConst n L)) := by
  have hc₁ := companion_ode_of_scalar_ode hn hy₁_cd hy₁_0 hy₁_ode
  have hc₂ := companion_ode_of_scalar_ode hn hy₂_cd hy₂_0 hy₂_ode
  let Z : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ stateJet n y₁ t - stateJet n y₂ t
  let Z' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    (companionField n f₁ (stateJet n y₁ t) + companionInput n u₁ t) -
    (companionField n f₂ (stateJet n y₂ t) + companionInput n u₂ t)
  have hZ0 : Z 0 = 0 := by simp [Z, hc₁.1, hc₂.1]
  have hZd : ∀ t : ℝ, HasDerivAt Z (Z' t) t := fun t ↦ (hc₁.2 t).sub (hc₂.2 t)
  have hbound : ∀ t ∈ Icc 0 T, ‖Z' t‖ ≤ companionLipConst n L * ‖Z t‖ + (εf + εu) := by
    intro t ht
    have hsplit : Z' t =
        (companionField n f₁ (stateJet n y₁ t) - companionField n f₁ (stateJet n y₂ t)) +
        (companionField n f₁ (stateJet n y₂ t) - companionField n f₂ (stateJet n y₂ t)) +
        (companionInput n u₁ t - companionInput n u₂ t) := by
      dsimp only [Z']
      abel
    rw [hsplit]
    have h1 : ‖companionField n f₁ (stateJet n y₁ t) - companionField n f₁ (stateJet n y₂ t)‖ ≤
        companionLipConst n L * ‖Z t‖ :=
      lipschitzWith_companionField hn hf₁_lip (stateJet n y₁ t) (stateJet n y₂ t)
    have h2 : ‖companionField n f₁ (stateJet n y₂ t) - companionField n f₂ (stateJet n y₂ t)‖ ≤
        εf := by
      rw [norm_companionField_sub_companionField hn f₁ f₂ (stateJet n y₂ t)]
      exact hf_diff t ht
    have h3 : ‖companionInput n u₁ t - companionInput n u₂ t‖ ≤ εu := by
      have hinp : companionInput n u₁ t - companionInput n u₂ t =
          companionInput n (fun s ↦ u₁ s - u₂ s) t := by
        ext i
        by_cases hi : i.1 + 1 < n
        · simp [companionInput_apply_of_lt hn _ _ hi]
        · have hilast : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
            have hilt : i.1 < n := i.isLt
            refine Fin.ext ?_
            simp only
            omega
          subst hilast
          simp [companionInput_apply_last hn]
      rw [hinp, norm_companionInput hn]
      exact hu_diff t ht
    calc ‖(companionField n f₁ (stateJet n y₁ t) - companionField n f₁ (stateJet n y₂ t)) +
            (companionField n f₁ (stateJet n y₂ t) - companionField n f₂ (stateJet n y₂ t)) +
            (companionInput n u₁ t - companionInput n u₂ t)‖
        ≤ ‖(companionField n f₁ (stateJet n y₁ t) - companionField n f₁ (stateJet n y₂ t)) +
            (companionField n f₁ (stateJet n y₂ t) - companionField n f₂ (stateJet n y₂ t))‖ +
            ‖companionInput n u₁ t - companionInput n u₂ t‖ := norm_add_le _ _
      _ ≤ (‖companionField n f₁ (stateJet n y₁ t) - companionField n f₁ (stateJet n y₂ t)‖ +
            ‖companionField n f₁ (stateJet n y₂ t) - companionField n f₂ (stateJet n y₂ t)‖) +
            ‖companionInput n u₁ t - companionInput n u₂ t‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (companionLipConst n L * ‖Z t‖ + εf) + εu := by linarith
      _ = companionLipConst n L * ‖Z t‖ + (εf + εu) := by ring
  have hgr := gronwall_euclidean_norm_of_zero hT (companionLipConst_nonneg n L)
    (add_nonneg hεf hεu) hZ0 hZd hbound
  intro t ht
  have hjet := hgr t ht
  have hy_le : |y₁ t - y₂ t| ≤ ‖Z t‖ := by
    have hcoord := PiLp.norm_apply_le (Z t) ⟨0, hn⟩
    simpa only [Z, PiLp.sub_apply, stateJet_apply, iteratedDeriv_zero, Real.norm_eq_abs]
      using hcoord
  exact ⟨hjet, hy_le.trans hjet⟩

/-- **Section 6 Uniform Convergence (for Given Solutions)** (`ms.tex` lines 579–600):
for any `0 < n` and `0 ≤ T` (covering both `0 < \tilde L` and `\tilde L = 0`), if `f_h` is
uniformly globally `L`-Lipschitz, `f_h → f` uniformly on compact sets, and `u_h → u` uniformly on
`[0, T]`, then the state jets `stateJet n (y_h h)` and scalar solutions `y_h h` converge
uniformly on `[0, T]` to `stateJet n y` and `y`. -/
theorem sec6_uniform_convergence_of_solutions {n : ℕ} (hn : 0 < n) {T L : ℝ} (hT : 0 ≤ T)
    {f_h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {u_h : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {y_h : ℕ → ℝ → ℝ} {y : ℝ → ℝ}
    (hf_lip : ∀ h : ℕ, ∀ x z : EuclideanSpace ℝ (Fin n), |f_h h x - f_h h z| ≤ L * ‖x - z‖)
    (hf_conv : ∀ D : Set (EuclideanSpace ℝ (Fin n)), IsCompact D →
      TendstoUniformlyOn f_h f atTop D)
    (hu_conv : TendstoUniformlyOn u_h u atTop (Icc 0 T))
    (hy_h_cd : ∀ h : ℕ, ContDiff ℝ n (y_h h))
    (hy_h_0 : ∀ h : ℕ, ∀ k : ℕ, k < n → iteratedDeriv k (y_h h) 0 = 0)
    (hy_h_ode : ∀ h : ℕ, ∀ t : ℝ,
      iteratedDeriv n (y_h h) t + f_h h (stateJet n (y_h h) t) = u_h h t)
    (hy_cd : ContDiff ℝ n y)
    (hy_0 : ∀ k : ℕ, k < n → iteratedDeriv k y 0 = 0)
    (hy_ode : ∀ t : ℝ, iteratedDeriv n y t + f (stateJet n y t) = u t) :
    TendstoUniformlyOn (fun h t ↦ stateJet n (y_h h) t) (stateJet n y) atTop (Icc 0 T) ∧
      TendstoUniformlyOn y_h y atTop (Icc 0 T) := by
  have hy_comp := companion_ode_of_scalar_ode hn hy_cd hy_0 hy_ode
  have hy_jet_cont : Continuous (stateJet n y) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy_comp.2 t).continuousAt
  let D : Set (EuclideanSpace ℝ (Fin n)) := (stateJet n y) '' Icc 0 T
  have hD_compact : IsCompact D := isCompact_Icc.image hy_jet_cont
  have hf_on_D := hf_conv D hD_compact
  let Ltilde := companionLipConst n L
  have hLtilde_nn : 0 ≤ Ltilde := companionLipConst_nonneg n L
  let C : ℝ := if Ltilde = 0 then T + 1 else (Real.exp (Ltilde * T) - 1) / Ltilde + 1
  have hC_pos : 0 < C := by
    dsimp only [C]
    split_ifs with hL0
    · linarith
    · have hLpos : 0 < Ltilde := lt_of_le_of_ne hLtilde_nn (Ne.symm hL0)
      have hexp1 : 1 ≤ Real.exp (Ltilde * T) := Real.one_le_exp (mul_nonneg hLpos.le hT)
      have hdiv : 0 ≤ (Real.exp (Ltilde * T) - 1) / Ltilde :=
        div_nonneg (sub_nonneg.mpr hexp1) hLpos.le
      linarith
  have hjet_unif :
      TendstoUniformlyOn (fun h t ↦ stateJet n (y_h h) t) (stateJet n y) atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * C)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hf_ev : ∀ᶠ h in atTop, ∀ x ∈ D, dist (f x) (f_h h x) < δ :=
      (Metric.tendstoUniformlyOn_iff.mp hf_on_D) δ hδ_pos
    have hu_ev : ∀ᶠ h in atTop, ∀ t ∈ Icc 0 T, dist (u t) (u_h h t) < δ :=
      (Metric.tendstoUniformlyOn_iff.mp hu_conv) δ hδ_pos
    filter_upwards [hf_ev, hu_ev] with h hf_h hu_h
    intro t ht
    have hgr := norm_stateJet_sub_le_of_ode_diff hn hT hδ_pos.le hδ_pos.le (hf_lip h)
      (hy_h_cd h) (hy_h_0 h) (hy_h_ode h) hy_cd hy_0 hy_ode
      (fun s hs ↦ by
        have hmem : stateJet n y s ∈ D := ⟨s, hs, rfl⟩
        have hlt := hf_h (stateJet n y s) hmem
        rw [Real.dist_eq, abs_sub_comm] at hlt
        exact hlt.le)
      (fun s hs ↦ by
        have hlt := hu_h s hs
        rw [Real.dist_eq, abs_sub_comm] at hlt
        exact hlt.le)
      t ht
    have hbound_le : (if Ltilde = 0 then (δ + δ) * t
        else (δ + δ) * ((Real.exp (Ltilde * t) - 1) / Ltilde)) ≤ (δ + δ) * C := by
      dsimp only [C]
      split_ifs with hL0
      · exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
      · have hLpos : 0 < Ltilde := lt_of_le_of_ne hLtilde_nn (Ne.symm hL0)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hexp_le : Real.exp (Ltilde * t) ≤ Real.exp (Ltilde * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hLpos.le)
        have hdiv_le : (Real.exp (Ltilde * t) - 1) / Ltilde ≤
            (Real.exp (Ltilde * T) - 1) / Ltilde :=
          div_le_div_of_nonneg_right (sub_le_sub_right hexp_le 1) hLpos.le
        linarith
    have h2δC : (δ + δ) * C < ε := by
      have heq : (δ + δ) * C = ε / 2 := by
        dsimp only [δ]
        field_simp [hC_pos.ne']
        ring
      rw [heq]
      linarith
    rw [dist_comm, dist_eq_norm]
    exact ((hgr.1).trans hbound_le).trans_lt h2δC
  have hscalar_unif : TendstoUniformlyOn y_h y atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hjet_unif) ε hε] with h hh
    intro t ht
    have hcoord := PiLp.norm_apply_le (stateJet n y t - stateJet n (y_h h) t) ⟨0, hn⟩
    simp only [PiLp.sub_apply, stateJet_apply, iteratedDeriv_zero, Real.norm_eq_abs] at hcoord
    rw [Real.dist_eq]
    exact hcoord.trans_lt (by simpa only [dist_eq_norm] using hh t ht)
  exact ⟨hjet_unif, hscalar_unif⟩

/-- **Section 6 Full Existence, Uniqueness, and Uniform Convergence Theorem** (`ms.tex` lines
579–600), valid for both `0 < \tilde L` and `\tilde L = 0`. -/
theorem sec6_pwl_existsUnique_and_uniform_convergence {n : ℕ} (hn : 0 < n) {T L : ℝ} (hT : 0 ≤ T)
    {f_h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {u_h : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (hf_lip : ∀ h : ℕ, ∀ x z : EuclideanSpace ℝ (Fin n), |f_h h x - f_h h z| ≤ L * ‖x - z‖)
    (hf_conv : ∀ D : Set (EuclideanSpace ℝ (Fin n)), IsCompact D →
      TendstoUniformlyOn f_h f atTop D)
    (hu_h_cont : ∀ h : ℕ, Continuous (u_h h))
    (hu_cont : Continuous u)
    (hu_conv : TendstoUniformlyOn u_h u atTop (Icc 0 T)) :
    ∃ y_h : ℕ → ℝ → ℝ, ∃ y : ℝ → ℝ,
      (∀ h : ℕ,
        ContDiff ℝ n (y_h h) ∧
        (∀ k : ℕ, k < n → iteratedDeriv k (y_h h) 0 = 0) ∧
        (∀ t : ℝ, iteratedDeriv n (y_h h) t + f_h h (stateJet n (y_h h) t) = u_h h t) ∧
        (∀ y' : ℝ → ℝ, ContDiff ℝ n y' →
          (∀ k : ℕ, k < n → iteratedDeriv k y' 0 = 0) →
          (∀ t : ℝ, iteratedDeriv n y' t + f_h h (stateJet n y' t) = u_h h t) → y' = y_h h)) ∧
      (ContDiff ℝ n y ∧
        (∀ k : ℕ, k < n → iteratedDeriv k y 0 = 0) ∧
        (∀ t : ℝ, iteratedDeriv n y t + f (stateJet n y t) = u t) ∧
        (∀ y' : ℝ → ℝ, ContDiff ℝ n y' →
          (∀ k : ℕ, k < n → iteratedDeriv k y' 0 = 0) →
          (∀ t : ℝ, iteratedDeriv n y' t + f (stateJet n y' t) = u t) → y' = y)) ∧
      TendstoUniformlyOn (fun h t ↦ stateJet n (y_h h) t) (stateJet n y) atTop (Icc 0 T) ∧
      TendstoUniformlyOn y_h y atTop (Icc 0 T) := by
  have hf_lim_lip : ∀ x z : EuclideanSpace ℝ (Fin n), |f x - f z| ≤ L * ‖x - z‖ :=
    lipschitz_of_tendstoUniformlyOn_compact hf_lip hf_conv
  have hsol_h : ∀ h : ℕ, ∃! yh : ℝ → ℝ,
      ContDiff ℝ n yh ∧
      (∀ k : ℕ, k < n → iteratedDeriv k yh 0 = 0) ∧
      (∀ t : ℝ, iteratedDeriv n yh t + f_h h (stateJet n yh t) = u_h h t) := fun h ↦
    existsUnique_scalar_ode_global hn (hf_lip h) (hu_h_cont h)
  obtain ⟨y, hy_prop, hy_uniq⟩ := existsUnique_scalar_ode_global hn hf_lim_lip hu_cont
  let y_h : ℕ → ℝ → ℝ := fun h ↦ Classical.choose (hsol_h h)
  have hy_h_prop : ∀ h : ℕ,
      ContDiff ℝ n (y_h h) ∧
      (∀ k : ℕ, k < n → iteratedDeriv k (y_h h) 0 = 0) ∧
      (∀ t : ℝ, iteratedDeriv n (y_h h) t + f_h h (stateJet n (y_h h) t) = u_h h t) :=
    fun h ↦ (Classical.choose_spec (hsol_h h)).1
  have hy_h_uniq : ∀ h : ℕ, ∀ y' : ℝ → ℝ, ContDiff ℝ n y' →
      (∀ k : ℕ, k < n → iteratedDeriv k y' 0 = 0) →
      (∀ t : ℝ, iteratedDeriv n y' t + f_h h (stateJet n y' t) = u_h h t) → y' = y_h h :=
    fun h y' hc h0 hode ↦ (Classical.choose_spec (hsol_h h)).2 y' ⟨hc, h0, hode⟩
  have hconv := sec6_uniform_convergence_of_solutions hn hT hf_lip hf_conv hu_conv
    (fun h ↦ (hy_h_prop h).1) (fun h ↦ (hy_h_prop h).2.1) (fun h ↦ (hy_h_prop h).2.2)
    hy_prop.1 hy_prop.2.1 hy_prop.2.2
  refine ⟨y_h, y, fun h ↦ ?_, ⟨hy_prop.1, hy_prop.2.1, hy_prop.2.2, ?_⟩, hconv.1, hconv.2⟩
  · exact ⟨(hy_h_prop h).1, (hy_h_prop h).2.1, (hy_h_prop h).2.2, hy_h_uniq h⟩
  · exact fun y' hc h0 hode ↦ hy_uniq y' ⟨hc, h0, hode⟩

/-- **Section 6 Exponentially Weighted Variant** (`ms.tex` lines 579–600):
under `1 < n ∨ 0 < L` and `u_h, u ∈ \mathcal{C}_{\tilde L}`, the unique global solutions `y_h`
and `y` also satisfy exponential growth bounds `K * exp (2 * \tilde L * |t|)` on `ℝ` and converge
uniformly on `[0, T]`. -/
theorem sec6_pwl_expWeighted_uniform_convergence {n : ℕ} (hn : 0 < n) {T L : ℝ} (hT : 0 ≤ T)
    (hdeg : 1 < n ∨ 0 < L)
    {f_h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {u_h : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (hf_lip : ∀ h : ℕ, ∀ x z : EuclideanSpace ℝ (Fin n), |f_h h x - f_h h z| ≤ L * ‖x - z‖)
    (hf_conv : ∀ D : Set (EuclideanSpace ℝ (Fin n)), IsCompact D →
      TendstoUniformlyOn f_h f atTop D)
    (hu_h : ∀ h : ℕ, IsExpWeightedBound (2 * companionLipConst n L) (u_h h))
    (hu : IsExpWeightedBound (2 * companionLipConst n L) u)
    (hu_conv : TendstoUniformlyOn u_h u atTop (Icc 0 T)) :
    ∃ y_h : ℕ → ℝ → ℝ, ∃ y : ℝ → ℝ,
      (∀ h : ℕ,
        ContDiff ℝ n (y_h h) ∧
        (∀ k : ℕ, k < n → iteratedDeriv k (y_h h) 0 = 0) ∧
        (∀ t : ℝ, iteratedDeriv n (y_h h) t + f_h h (stateJet n (y_h h) t) = u_h h t) ∧
        IsExpWeightedBound (2 * companionLipConst n L) (stateJet n (y_h h))) ∧
      (ContDiff ℝ n y ∧
        (∀ k : ℕ, k < n → iteratedDeriv k y 0 = 0) ∧
        (∀ t : ℝ, iteratedDeriv n y t + f (stateJet n y t) = u t) ∧
        IsExpWeightedBound (2 * companionLipConst n L) (stateJet n y)) ∧
      TendstoUniformlyOn (fun h t ↦ stateJet n (y_h h) t) (stateJet n y) atTop (Icc 0 T) ∧
      TendstoUniformlyOn y_h y atTop (Icc 0 T) := by
  have hf_lim_lip : ∀ x z : EuclideanSpace ℝ (Fin n), |f x - f z| ≤ L * ‖x - z‖ :=
    lipschitz_of_tendstoUniformlyOn_compact hf_lip hf_conv
  obtain ⟨y_h, y, hyh, hy, hjet, hscal⟩ :=
    sec6_pwl_existsUnique_and_uniform_convergence hn hT hf_lip hf_conv
      (fun h ↦ (hu_h h).1) hu.1 hu_conv
  have hbw_h : ∀ h : ℕ, IsExpWeightedBound (2 * companionLipConst n L) (stateJet n (y_h h)) :=
    fun h ↦ (scalar_ode_expWeighted_growth hn (hf_lip h) hdeg (hu_h h)
      (hyh h).1 (hyh h).2.1 (hyh h).2.2.1).1
  have hbw : IsExpWeightedBound (2 * companionLipConst n L) (stateJet n y) :=
    (scalar_ode_expWeighted_growth hn hf_lim_lip hdeg hu hy.1 hy.2.1 hy.2.2.1).1
  exact ⟨y_h, y, fun h ↦ ⟨(hyh h).1, (hyh h).2.1, (hyh h).2.2.1, hbw_h h⟩,
    ⟨hy.1, hy.2.1, hy.2.2.1, hbw⟩, hjet, hscal⟩

end Section6Convergence

end Papers.arxiv_2501_00820

end
