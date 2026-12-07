module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bernardi, Antonio Canale, Marco
   Stefanucci, "Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
   Penalties", arXiv:2511.21595 (v3), https://arxiv.org/abs/2511.21595. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.DegreesOfFreedom
public import Papers.arxiv_2511_21595.Defs
public import Papers.arxiv_2511_21595.GroupPenalty
public import Papers.arxiv_2511_21595.TechnicalLemmas

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Rat.Encodable
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.IntervalCases
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Topology.Instances.Matrix

/-!
# Degrees of Freedom of Fixed-Weight Group Lasso

Pointwise Fréchet differentiability, Stein divergence formulas, unconditional Gaussian Stein
unbiasedness, universal deterministic bounds, continuity along the regularization path, and
orthonormal and singleton-group closed-form specializations for fixed-weight Group Lasso from
Section 2.2 (`secs/2_theory.tex`) and Appendices A and B (`secs/5_appendix_A.tex`,
`secs/6_appendix_B.tex`) of Mauro Bernardi, Antonio Canale, and Marco Stefanucci, *"Degrees of
Freedom in Penalized Regression: Model Selection with Adaptive Penalties"*, `arXiv:2511.21595v3`,
proved under standard Lean axioms.

## Source correspondence

- `\label{th:df_glasso_ortho}` (`secs/2_theory.tex:93-106`, `secs/5_appendix_A.tex:137-224`):
  `thm_df_glasso_ortho_hasFDerivAt`, `thm_df_glasso_ortho_fderiv`, `thm_df_glasso_ortho_unbiased`.
- `\label{th:df_glasso_nonortho}` (`secs/2_theory.tex:110-123`, `secs/5_appendix_A.tex:229-279`):
  `thm_df_glasso_nonortho_hasFDerivAt`, `thm_df_glasso_nonortho_fderiv`,
  `effectiveDegreesOfFreedom_groupLassoFitted`, `thm_df_glasso_nonortho_unbiased`.
- `\label{coro:bounds_df_glasso}` (`secs/2_theory.tex:131-136`, `secs/5_appendix_A.tex:284-303`):
  `coro_bounds_df_glasso`, `coro_bounds_df_glasso_activeVars`, `coro_bounds_df_glasso_empty`,
  `coro_bounds_df_glasso_zero_gamma`, `coro_bounds_df_glasso_zero_gamma_full`,
  `coro_continuousAt_df_glasso_gamma`, `coro4_active_vars_bound_counterexample`,
  `coro4_zero_gamma_lt_p_counterexample`.
- `\label{coro:similarexpressions}` (`secs/6_appendix_B.tex:58-83`):
  `coro_similarexpressions_add`, `coro_similarexpressions_sub`,
  `coro_similarexpressions_activeVars`.
- `\label{coro:group1}` (`secs/6_appendix_B.tex:88-94`): `coro_group1`.

## Formalization notes

See `Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`) for the distinction between
$\sum_{g \in \mathcal{A}_G} n_g$ and $|\mathcal{A}_p|$ in Corollaries 4 and 11
(`coro4_active_vars_bound_counterexample`) and $\widehat{df}_0 < p$
(`coro4_zero_gamma_lt_p_counterexample`).
-/

public section

namespace Papers.arxiv_2511_21595

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal RealInnerProductSpace Topology

/-! ### 1. Active-Set Stability, Matrix Reductions, and Active KKT Calculus -/

section ActiveSetAndCalculus

variable {n G : ℕ} {nGroup : Fin G → ℕ}

private theorem injective_of_gramMatrix_eq_one {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) : Function.Injective X.mulVec := fun u v huv ↦ calc
  u = (Xᵀ * X) *ᵥ u := by rw [← gramMatrix_def, hortho, Matrix.one_mulVec]
  _ = Xᵀ *ᵥ (X *ᵥ v) := by rw [← Matrix.mulVec_mulVec, huv]
  _ = v := by rw [Matrix.mulVec_mulVec, ← gramMatrix_def, hortho, Matrix.one_mulVec]
private theorem continuousAt_finset_sum_aux {α ι : Type*} [TopologicalSpace α] {a₀ : α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) a₀) :
    ContinuousAt (fun a ↦ ∑ i ∈ s, f i a) a₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem vecNorm_eq_sqrt_sum_sq {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    vecNorm v = Real.sqrt (∑ k : κ, v k ^ 2) := by
  rw [← vecNorm_sq, Real.sqrt_sq (vecNorm_nonneg v)]
private theorem lipschitz_groupLassoEst_euclid {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (groupLassoEst X y.ofLp γ w)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_lipschitz_groupLassoEst hX
  refine ⟨NNReal.mk C hC_pos.le, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  have hb := hC y₁.ofLp y₂.ofLp γ γ w w hγ hγ hw hw
  simp only [sub_self, abs_zero, Finset.sum_const_zero, add_zero] at hb
  rw [vecNorm_apply, vecNorm_apply, WithLp.toLp_sub, WithLp.toLp_sub, WithLp.toLp_ofLp,
    WithLp.toLp_ofLp] at hb
  simpa [dist_eq_norm] using hb
private theorem continuous_groupLassoEst_y {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {γ : ℝ}
    {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) :
    Continuous (fun y : Fin n → ℝ ↦ groupLassoEst X y γ w) := by
  obtain ⟨K, hK⟩ := lipschitz_groupLassoEst_euclid hX hγ hw
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : GroupIdx nGroup ↦ ℝ)).continuous.comp
    (hK.continuous.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous)

private theorem continuousAt_groupLassoEst_gamma {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (y : Fin n → ℝ) {γ₀ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ₀ : 0 < γ₀)
    (hw : ∀ g, 0 ≤ w g) : ContinuousAt (fun γ : ℝ ↦ groupLassoEst X y γ w) γ₀ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_lipschitz_groupLassoEst hX
  suffices hE : ContinuousAt (fun γ : ℝ ↦ WithLp.toLp 2 (groupLassoEst X y γ w)) γ₀ from
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : GroupIdx nGroup ↦ ℝ)).continuous.continuousAt.comp hE
  rw [Metric.continuousAt_iff]; intro ε hε
  set W : ℝ := (∑ g : Fin G, w g) + 1
  have hCW : 0 < C * W :=
    mul_pos hC_pos (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun g _ ↦ hw g) zero_lt_one)
  refine ⟨min (γ₀ / 2) (ε / (C * W)), lt_min (half_pos hγ₀) (div_pos hε hCW), fun {γ} hγ ↦ ?_⟩
  rw [Real.dist_eq] at hγ
  have hγ_nn : 0 ≤ γ := by linarith [abs_lt.mp (lt_of_lt_of_le hγ (min_le_left _ _))]
  have hlip := hC y y γ γ₀ w w hγ_nn hγ₀.le hw hw
  simp only [sub_self, vecNorm_zero, zero_add] at hlip
  have hsum : (∑ g : Fin G, |γ * w g - γ₀ * w g|) = |γ - γ₀| * ∑ g : Fin G, w g := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [← sub_mul, abs_mul, abs_of_nonneg (hw g)]
  rw [dist_eq_norm, ← WithLp.toLp_sub, ← vecNorm_apply]
  calc
    vecNorm (groupLassoEst X y γ w - groupLassoEst X y γ₀ w)
        ≤ C * (|γ - γ₀| * ∑ g : Fin G, w g) := by rwa [hsum] at hlip
    _ ≤ (C * W) * |γ - γ₀| := by dsimp [W]; nlinarith [abs_nonneg (γ - γ₀), hC_pos.le]
    _ < (C * W) * (ε / (C * W)) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hγ (min_le_right _ _)) hCW
    _ = ε := mul_div_cancel₀ ε hCW.ne'

private theorem eventually_groupActiveSet_eq_param {α : Type*} [TopologicalSpace α] {a₀ : α}
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y_fn : α → Fin n → ℝ} {γ_fn : α → ℝ}
    {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hw : ∀ g, 0 ≤ w g)
    (hy_cont : ContinuousAt y_fn a₀) (hγ_cont : ContinuousAt γ_fn a₀)
    (hγ_ev : ∀ᶠ a in 𝓝 a₀, 0 ≤ γ_fn a)
    (hβ_cont : ContinuousAt (fun a ↦ groupLassoEst X (y_fn a) (γ_fn a) w) a₀)
    (hreg : IsRegularGroupLasso X (y_fn a₀) (γ_fn a₀) w) :
    ∀ᶠ a in 𝓝 a₀, groupActiveSet (groupLassoEst X (y_fn a) (γ_fn a) w) =
      groupActiveSet (groupLassoEst X (y_fn a₀) (γ_fn a₀) w) := by
  have hfit_cont : ContinuousAt (fun a ↦ groupLassoFitted X (y_fn a) (γ_fn a) w) a₀ := by
    simp only [groupLassoFitted_def]
    exact (LinearMap.toContinuousLinearMap (Matrix.toLin' X)).continuous.continuousAt.comp hβ_cont
  refine (eventually_all.mpr fun g : Fin G ↦ ?_).mono fun a ha ↦ Finset.ext ha
  have hslice_cont :
      ContinuousAt (fun a ↦ groupSlice (groupLassoEst X (y_fn a) (γ_fn a) w) g) a₀ :=
    continuousAt_pi.mpr fun k ↦ by
      simp only [groupSlice_apply]
      exact (continuous_apply (⟨g, k⟩ : GroupIdx nGroup)).continuousAt.comp hβ_cont
  by_cases hg : g ∈ groupActiveSet (groupLassoEst X (y_fn a₀) (γ_fn a₀) w)
  · have hne₀ := mem_groupActiveSet_iff.mp hg
    exact (hslice_cont.eventually_ne hne₀).mono fun a ha ↦ by
      simp [mem_groupActiveSet_iff, ha, hne₀]
  · have hzero₀ : groupSlice (groupLassoEst X (y_fn a₀) (γ_fn a₀) w) g = 0 := by
      simpa [mem_groupActiveSet_iff] using hg
    have hslack₀ := (isRegularGroupLasso_iff X (y_fn a₀) (γ_fn a₀) w).mp hreg g hzero₀
    have hdual_cont : ContinuousAt (fun a ↦ vecNorm
        (groupSlice (Xᵀ *ᵥ (y_fn a - groupLassoFitted X (y_fn a) (γ_fn a) w)) g)) a₀ := by
      simp_rw [vecNorm_eq_sqrt_sum_sq, groupSlice_apply]
      exact Real.continuous_sqrt.continuousAt.comp
        (continuousAt_finset_sum_aux Finset.univ fun k _ ↦
          (((continuous_apply (⟨g, k⟩ : GroupIdx nGroup)).continuousAt.comp
            ((LinearMap.toContinuousLinearMap (Matrix.toLin' Xᵀ)).continuous.continuousAt.comp
              (hy_cont.sub hfit_cont))).pow 2))
    have hev_lt := (hdual_cont.sub (hγ_cont.mul continuousAt_const)).eventually
      (Iio_mem_nhds (sub_neg.mpr hslack₀)) |>.mono fun a ha ↦ sub_neg.mp ha
    filter_upwards [hev_lt, hγ_ev] with a hlt hγa
    simp [mem_groupActiveSet_iff, groupSlice_groupLassoEst_eq_zero_of_dual_lt hX hγa hw hlt,
      hzero₀]

private theorem eventually_groupActiveSet_eq_of_isRegular
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y₀ : Fin n → ℝ} {γ : ℝ} {w : Fin G → ℝ}
    (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g)
    (hreg : IsRegularGroupLasso X y₀ γ w) :
    ∀ᶠ y in 𝓝 y₀,
      groupActiveSet (groupLassoEst X y γ w) = groupActiveSet (groupLassoEst X y₀ γ w) :=
  eventually_groupActiveSet_eq_param hX hw continuousAt_id continuousAt_const
    (Eventually.of_forall fun _ ↦ hγ) (continuous_groupLassoEst_y hX hγ hw).continuousAt hreg

private theorem eventually_groupActiveSet_eq_gamma_of_isRegular
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y : Fin n → ℝ} {γ₀ : ℝ} {w : Fin G → ℝ}
    (hX : Function.Injective X.mulVec) (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g)
    (hreg : IsRegularGroupLasso X y γ₀ w) :
    ∀ᶠ γ in 𝓝 γ₀,
      groupActiveSet (groupLassoEst X y γ w) = groupActiveSet (groupLassoEst X y γ₀ w) :=
  eventually_groupActiveSet_eq_param hX hw continuousAt_const continuousAt_id
    (Filter.eventually_of_mem (Ioi_mem_nhds hγ₀) fun _ h ↦ h.le)
    (continuousAt_groupLassoEst_gamma y hX hγ₀ hw) hreg

private theorem mul_one_add_smul_groupShrink_inv {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    {γ : ℝ} {w : Fin G → ℝ} {β : GroupIdx nGroup → ℝ} {S : Finset (Fin G)}
    (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g ∈ S, 0 ≤ w g)
    (hβ : ∀ g ∈ S, groupSlice β g ≠ 0) :
    groupActiveDesign X S *
        (gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix w β S)⁻¹ *
        (groupActiveDesign X S)ᵀ =
      ((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X w β S)⁻¹ *
        groupHatMatrix X S := by
  have hpush := one_add_smul_inv_mul_eq (injective_groupActiveDesign hX S)
    (posSemidef_groupPiMatrix hw hβ) hγ
  dsimp only at hpush
  rw [groupShrinkMatrix_def, groupHatMatrix_def, ← Matrix.mul_assoc _ _ (groupActiveDesign X S)ᵀ,
    hpush]

private theorem groupLassoDofEst_eq_trace_gram {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (y : Fin n → ℝ) {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g) :
    let βhat := groupLassoEst X y γ w
    let S := groupActiveSet βhat
    let X_S := groupActiveDesign X S
    groupLassoDofEst X γ w y =
      ((gramMatrix X_S + γ • groupPiMatrix w βhat S)⁻¹ * gramMatrix X_S).trace := by
  intro βhat S X_S
  have hG : (gramMatrix X_S).PosDef := posDef_gramMatrix_groupActiveDesign hX S
  have hG_det : IsUnit (gramMatrix X_S).det := isUnit_det_gramMatrix_groupActiveDesign hX S
  have hG_inv_symm : ((gramMatrix X_S)⁻¹)ᵀ = (gramMatrix X_S)⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG.inv.isHermitian
  let M_S := X_S * (gramMatrix X_S)⁻¹
  have hMtX : M_Sᵀ * X_S = 1 := by
    rw [show M_Sᵀ * X_S = ((gramMatrix X_S)⁻¹)ᵀ * (X_Sᵀ * X_S) by
      simp [M_S, Matrix.transpose_mul, Matrix.mul_assoc],
      hG_inv_symm, ← gramMatrix_def, Matrix.nonsing_inv_mul _ hG_det]
  have hhat : groupHatMatrix X S = M_S * gramMatrix X_S * M_Sᵀ := calc
    groupHatMatrix X S = X_S * ((gramMatrix X_S)⁻¹ * gramMatrix X_S) *
        ((gramMatrix X_S)⁻¹)ᵀ * X_Sᵀ := by
      rw [groupHatMatrix_def, Matrix.nonsing_inv_mul _ hG_det, Matrix.mul_one, hG_inv_symm]
    _ = M_S * gramMatrix X_S * M_Sᵀ := by simp [M_S, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [groupLassoDofEst_apply]
  change (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X w βhat S)⁻¹ *
      groupHatMatrix X S).trace = _
  rw [hhat, groupShrinkMatrix_def]
  exact trace_one_add_smul_inv_mul_eq (injective_groupActiveDesign hX S)
    (posSemidef_groupPiMatrix (fun g _ ↦ hw g) (fun g hg ↦ mem_groupActiveSet_iff.mp hg))
    hγ (gramMatrix X_S) hMtX

private theorem hasFDerivAt_activeSubgrad {w : Fin G → ℝ} {β₀ : GroupIdx nGroup → ℝ}
    {S : Finset (Fin G)} (hβ₀ : ∀ g ∈ S, groupSlice β₀ g ≠ 0) :
    HasFDerivAt
      (fun (z : ActiveGroupIdx nGroup S → ℝ) (idx : ActiveGroupIdx nGroup S) ↦
        (w idx.1.1 / Real.sqrt (∑ k : Fin (nGroup idx.1.1), z ⟨idx.1, k⟩ ^ 2)) * z idx)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (groupPiMatrix w β₀ S)))
      (fun idx ↦ β₀ ⟨idx.1.1, idx.2⟩) := by
  let z₀ : ActiveGroupIdx nGroup S → ℝ := fun idx ↦ β₀ ⟨idx.1.1, idx.2⟩
  let L_Pi := LinearMap.toContinuousLinearMap (Matrix.toLin' (groupPiMatrix w β₀ S))
  have hcoord : ∀ idx : ActiveGroupIdx nGroup S,
      HasFDerivAt (fun z : ActiveGroupIdx nGroup S → ℝ ↦
        (w idx.1.1 / Real.sqrt (∑ k : Fin (nGroup idx.1.1), z ⟨idx.1, k⟩ ^ 2)) * z idx)
        ((ContinuousLinearMap.proj idx).comp L_Pi) z₀ := fun ⟨g, k⟩ ↦ by
    let proj_g : (ActiveGroupIdx nGroup S → ℝ) → (Fin (nGroup g.1) → ℝ) := fun z k' ↦ z ⟨g, k'⟩
    have hproj_z₀ : proj_g z₀ = groupSlice β₀ g.1 := by
      ext k'; simp [proj_g, z₀, groupSlice_apply]
    have hu_g : proj_g z₀ ≠ 0 := hproj_z₀ ▸ hβ₀ g.1 g.2
    let Dproj_g : (ActiveGroupIdx nGroup S → ℝ) →L[ℝ] (Fin (nGroup g.1) → ℝ) :=
      ContinuousLinearMap.pi fun k' ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ActiveGroupIdx nGroup S ↦ ℝ) ⟨g, k'⟩
    have hproj_fd : HasFDerivAt proj_g Dproj_g z₀ := hasFDerivAt_pi.mpr fun k' ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ActiveGroupIdx nGroup S ↦ ℝ)
        ⟨g, k'⟩).hasFDerivAt
    have hunit_g := ((hasFDerivAt_unitVec hu_g).comp z₀ hproj_fd).const_smul (w g.1)
    have hfun_eq : (fun z : ActiveGroupIdx nGroup S → ℝ ↦
        (w g.1 / Real.sqrt (∑ k' : Fin (nGroup g.1), z ⟨g, k'⟩ ^ 2)) * z ⟨g, k⟩) =
        fun z ↦ (w g.1 • ((1 / ‖WithLp.toLp 2 (proj_g z)‖) • proj_g z)) k := funext fun z ↦ by
      have hsqrt : Real.sqrt (∑ k' : Fin (nGroup g.1), z ⟨g, k'⟩ ^ 2) =
          ‖WithLp.toLp 2 (proj_g z)‖ := by rw [← vecNorm_apply, vecNorm_eq_sqrt_sum_sq]
      simp [proj_g, hsqrt, div_eq_mul_inv, mul_assoc]
    rw [hfun_eq]
    refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (nGroup g.1) ↦ ℝ)
      k).hasFDerivAt.comp z₀ hunit_g).congr_fderiv (ContinuousLinearMap.ext fun dz ↦ ?_)
    have hrhs_pi : (groupPiMatrix w β₀ S *ᵥ dz) ⟨g, k⟩ =
        (groupPiBlock (w g.1) (groupSlice β₀ g.1) *ᵥ fun k' ↦ dz ⟨g, k'⟩) k := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]; rw [Finset.sum_eq_single g]
      · simp [groupPiMatrix_apply_same]
      · exact fun g' _ hg' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [groupPiMatrix_apply_of_ne w β₀ S hg'.symm, zero_mul]
      · exact fun hg ↦ absurd (Finset.mem_univ g) hg
    have hDp : Dproj_g dz = fun k' ↦ dz ⟨g, k'⟩ := rfl
    simp only [L_Pi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, hDp, hrhs_pi, hproj_z₀,
      groupPiBlock_def, vecNorm_apply, Matrix.smul_mulVec, Pi.smul_apply]
  exact (hasFDerivAt_pi.mpr hcoord).congr_fderiv (by ext dz idx; rfl)

private theorem active_kkt_subgrad_eq {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {z : Fin n → ℝ}
    {γ : ℝ} {w : Fin G → ℝ} {S : Finset (Fin G)} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g) (hz : ∀ g : S, groupSlice (groupLassoEst X z γ w) g.1 ≠ 0) :
    let actZ : ActiveGroupIdx nGroup S → ℝ := fun idx ↦ groupLassoEst X z γ w ⟨idx.1.1, idx.2⟩
    (groupActiveDesign X S)ᵀ *ᵥ (z - groupLassoFitted X z γ w) =
      fun idx ↦ γ * ((w idx.1.1 / Real.sqrt (∑ k : Fin (nGroup idx.1.1), actZ ⟨idx.1, k⟩ ^ 2)) *
        actZ idx) := by
  intro actZ
  have hkkt := (isGroupLassoKKT_iff X z γ w _).mp
    ((eq_groupLassoEst_iff_kkt (y := z) hX hγ hw _).mp rfl)
  ext ⟨g, k⟩
  have hact := congrFun (hkkt.1 g.1 (hz g)) k
  rw [← groupLassoFitted_def] at hact
  have hlhs : ((groupActiveDesign X S)ᵀ *ᵥ (z - groupLassoFitted X z γ w)) ⟨g, k⟩ =
      groupSlice (Xᵀ *ᵥ (z - groupLassoFitted X z γ w)) g.1 k := by
    simp [groupSlice_apply, Matrix.mulVec, dotProduct, groupActiveDesign_apply]
  have hsqrt : Real.sqrt (∑ k' : Fin (nGroup g.1), actZ ⟨g, k'⟩ ^ 2) =
      vecNorm (groupSlice (groupLassoEst X z γ w) g.1) := by
    rw [vecNorm_eq_sqrt_sum_sq]; simp [actZ, groupSlice_apply]
  have hak : actZ ⟨g, k⟩ = groupSlice (groupLassoEst X z γ w) g.1 k :=
    (groupSlice_apply _ _ _).symm
  simp only [hlhs, hact, hsqrt, hak, Pi.smul_apply, smul_eq_mul]; ring

private theorem hasFDerivAt_groupLassoFitted_of_diff_and_inactive_zero
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y₀ : Fin n → ℝ} {γ : ℝ} {w : Fin G → ℝ}
    (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g)
    (hdiff : DifferentiableAt ℝ (fun z ↦ groupLassoEst X z γ w) y₀)
    (hinact : ∀ g ∉ groupActiveSet (groupLassoEst X y₀ γ w), ∀ k : Fin (nGroup g),
      fderiv ℝ (fun z ↦ groupLassoEst X z γ w ⟨g, k⟩) y₀ = 0) :
    let βhat := groupLassoEst X y₀ γ w
    let S := groupActiveSet βhat
    HasFDerivAt (fun z ↦ groupLassoFitted X z γ w)
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X w βhat S)⁻¹ *
          groupHatMatrix X S))) y₀ := by
  intro βhat S
  set X_S := groupActiveDesign X S
  set G_S := gramMatrix X_S
  set Pi_S := groupPiMatrix w βhat S
  let Dβ : (Fin n → ℝ) →L[ℝ] (GroupIdx nGroup → ℝ) := fderiv ℝ (fun z ↦ groupLassoEst X z γ w) y₀
  have hDβ : HasFDerivAt (fun z ↦ groupLassoEst X z γ w) Dβ y₀ := hdiff.hasFDerivAt
  have hcoord_fd (idx : GroupIdx nGroup) : HasFDerivAt (fun z ↦ groupLassoEst X z γ w idx)
      ((ContinuousLinearMap.proj idx).comp Dβ) y₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GroupIdx nGroup ↦ ℝ) idx).hasFDerivAt.comp
      y₀ hDβ
  let actSol : (Fin n → ℝ) → (ActiveGroupIdx nGroup S → ℝ) :=
    fun z idx ↦ groupLassoEst X z γ w ⟨idx.1.1, idx.2⟩
  let Dβ_S : (Fin n → ℝ) →L[ℝ] (ActiveGroupIdx nGroup S → ℝ) := ContinuousLinearMap.pi fun idx ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GroupIdx nGroup ↦ ℝ)
      ⟨idx.1.1, idx.2⟩).comp Dβ
  have hact_fd : HasFDerivAt actSol Dβ_S y₀ :=
    hasFDerivAt_pi.mpr fun idx ↦ hcoord_fd ⟨idx.1.1, idx.2⟩
  have hXS_mul (h : Fin n → ℝ) : X_S *ᵥ (Dβ_S h) = X *ᵥ (Dβ h) :=
    groupActiveDesign_mulVec_of_support X (S := S) (β := Dβ h) fun g hg ↦ funext fun k ↦ by
      rw [groupSlice_apply, Pi.zero_apply]
      have hfd := (hcoord_fd ⟨g, k⟩).fderiv; rw [hinact g hg k] at hfd
      simpa using congrFun (congrArg DFunLike.coe hfd.symm) h
  have hfit_raw : HasFDerivAt (fun z ↦ groupLassoFitted X z γ w)
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' X)).comp Dβ) y₀ := by
    simp only [groupLassoFitted_def]
    exact (LinearMap.toContinuousLinearMap (Matrix.toLin' X)).hasFDerivAt.comp y₀ hDβ
  have hev_act : ∀ᶠ z in 𝓝 y₀, ∀ g : S, groupSlice (groupLassoEst X z γ w) g.1 ≠ 0 :=
    eventually_all.mpr fun g ↦ (continuousAt_pi.mpr fun k ↦ by
      simp only [groupSlice_apply]; exact (hcoord_fd ⟨g.1, k⟩).continuousAt).eventually_ne
      (mem_groupActiveSet_iff.mp g.2)
  let lhsS : (Fin n → ℝ) → (ActiveGroupIdx nGroup S → ℝ) :=
    fun z ↦ X_Sᵀ *ᵥ (z - groupLassoFitted X z γ w)
  let rhsS : (Fin n → ℝ) → (ActiveGroupIdx nGroup S → ℝ) := fun z idx ↦
    γ * ((w idx.1.1 / Real.sqrt (∑ k : Fin (nGroup idx.1.1), actSol z ⟨idx.1, k⟩ ^ 2)) *
      actSol z idx)
  have heq_nhds : lhsS =ᶠ[𝓝 y₀] rhsS := hev_act.mono fun z hz ↦ active_kkt_subgrad_eq hX hγ hw hz
  have hlhs_fd : HasFDerivAt lhsS
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' X_Sᵀ)).comp
        (ContinuousLinearMap.id ℝ (Fin n → ℝ) -
          (LinearMap.toContinuousLinearMap (Matrix.toLin' X)).comp Dβ)) y₀ :=
    (LinearMap.toContinuousLinearMap (Matrix.toLin' X_Sᵀ)).hasFDerivAt.comp y₀
      ((hasFDerivAt_id y₀).sub hfit_raw)
  have hrhs_fd : HasFDerivAt rhsS
      (γ • ((LinearMap.toContinuousLinearMap (Matrix.toLin' Pi_S)).comp Dβ_S)) y₀ :=
    ((hasFDerivAt_activeSubgrad (w := w) (β₀ := βhat) (S := S)
      (fun g hg ↦ mem_groupActiveSet_iff.mp hg)).comp y₀ hact_fd).const_smul γ
  have hfd_eq := (hrhs_fd.congr_of_eventuallyEq heq_nhds).unique hlhs_fd
  have hkkt_deriv (h : Fin n → ℝ) : (G_S + γ • Pi_S) *ᵥ (Dβ_S h) = X_Sᵀ *ᵥ h :=
    funext fun idx ↦ by
      have hidx := congrFun (congrFun (congrArg DFunLike.coe hfd_eq) h) idx
      simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        ← hXS_mul h, Matrix.mulVec_sub, Matrix.mulVec_mulVec] at hidx
      change (γ • (Pi_S *ᵥ (Dβ_S h))) idx = (X_Sᵀ *ᵥ h - G_S *ᵥ (Dβ_S h)) idx at hidx
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hidx ⊢
      linarith
  have hdet : IsUnit (G_S + γ • Pi_S).det := isUnit_iff_isUnit_det _ |>.mp
    (posDef_gramMatrix_add_smul (injective_groupActiveDesign hX S)
      (posSemidef_groupPiMatrix (fun g _ ↦ hw g) (fun g hg ↦ mem_groupActiveSet_iff.mp hg))
      hγ).isUnit
  have hDβS_eq (h : Fin n → ℝ) : Dβ_S h = (G_S + γ • Pi_S)⁻¹ *ᵥ (X_Sᵀ *ᵥ h) := by
    rw [← hkkt_deriv h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hmat_eq := mul_one_add_smul_groupShrink_inv (β := βhat) (S := S) hX hγ
    (fun g _ ↦ hw g) (fun g hg ↦ mem_groupActiveSet_iff.mp hg)
  refine hfit_raw.congr_fderiv ?_; ext h i
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, ← hXS_mul h, hDβS_eq h, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    X_S, G_S, Pi_S, hmat_eq]

private theorem steinDivergence_of_hasFDerivAt_fitted
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {M : Matrix (Fin n) (Fin n) ℝ} {y₀ : Fin n → ℝ}
    (hfd : HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) y₀) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (g y.ofLp))
        (WithLp.toLp 2 y₀) ∧
      steinDivergence (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (g y.ofLp))
        (WithLp.toLp 2 y₀) = M.trace := by
  let eLp := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let L_euclid : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    eLp.symm.toContinuousLinearMap.comp
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' M)).comp eLp.toContinuousLinearMap)
  have hg_euclid : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (g y.ofLp)) L_euclid (WithLp.toLp 2 y₀) :=
    eLp.symm.toContinuousLinearMap.hasFDerivAt.comp (WithLp.toLp 2 y₀)
      (hfd.comp (WithLp.toLp 2 y₀) eLp.toContinuousLinearMap.hasFDerivAt)
  refine ⟨hg_euclid.differentiableAt, ?_⟩
  rw [steinDivergence_apply, hg_euclid.fderiv, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he_single : eLp (EuclideanSpace.single i (1 : ℝ)) = Pi.single i 1 := by
    ext j; simp [eLp, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
  simp only [L_euclid, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he_single,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_single_one,
    Matrix.diag_apply]; rfl

end ActiveSetAndCalculus

/-! ### 2. Theorems 2 and 3: Pointwise Divergence and Unconditional Stein Unbiasedness -/

section Theorems2And3

variable {n G : ℕ} {nGroup : Fin G → ℕ}

private theorem differentiableAt_groupLassoEst_of_isRegular
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y₀ : Fin n → ℝ} {γ : ℝ} {w : Fin G → ℝ}
    (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g)
    (hreg : IsRegularGroupLasso X y₀ γ w) :
    DifferentiableAt ℝ (fun y ↦ groupLassoEst X y γ w) y₀ ∧
      ∀ g ∉ groupActiveSet (groupLassoEst X y₀ γ w), ∀ k : Fin (nGroup g),
        fderiv ℝ (fun z ↦ groupLassoEst X z γ w ⟨g, k⟩) y₀ = 0 := by
  set β₀ := groupLassoEst X y₀ γ w
  set S := groupActiveSet β₀
  set X_S := groupActiveDesign X S
  set G_S := gramMatrix X_S
  set Pi_S := groupPiMatrix w β₀ S
  let z₀ : ActiveGroupIdx nGroup S → ℝ := fun idx ↦ β₀ ⟨idx.1.1, idx.2⟩
  let u : (Fin n → ℝ) × (ActiveGroupIdx nGroup S → ℝ) := (y₀, z₀)
  let fstL := ContinuousLinearMap.fst ℝ (Fin n → ℝ) (ActiveGroupIdx nGroup S → ℝ)
  let sndL := ContinuousLinearMap.snd ℝ (Fin n → ℝ) (ActiveGroupIdx nGroup S → ℝ)
  let projS (idx : ActiveGroupIdx nGroup S) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ActiveGroupIdx nGroup S ↦ ℝ) idx
  let subgradS : (ActiveGroupIdx nGroup S → ℝ) → (ActiveGroupIdx nGroup S → ℝ) := fun z idx ↦
    (w idx.1.1 / Real.sqrt (∑ k : Fin (nGroup idx.1.1), z ⟨idx.1, k⟩ ^ 2)) * z idx
  let F : (Fin n → ℝ) × (ActiveGroupIdx nGroup S → ℝ) → (ActiveGroupIdx nGroup S → ℝ) :=
    fun p ↦ -(X_Sᵀ *ᵥ (p.1 - X_S *ᵥ p.2)) + γ • subgradS p.2
  have hcdf : ContDiffAt ℝ 1 F u := by
    rw [contDiffAt_pi]; intro ⟨g, k⟩
    have hlin : ContDiffAt ℝ 1 (fun p : (Fin n → ℝ) × (ActiveGroupIdx nGroup S → ℝ) ↦
        (-(X_Sᵀ *ᵥ (p.1 - X_S *ᵥ p.2))) ⟨g, k⟩) u :=
      ((projS ⟨g, k⟩).comp (-(LinearMap.toContinuousLinearMap (Matrix.toLin' X_Sᵀ)).comp
        (fstL - (LinearMap.toContinuousLinearMap (Matrix.toLin' X_S)).comp
          sndL))).contDiff.contDiffAt
    have hsq : ContDiffAt ℝ 1 (fun p : (Fin n → ℝ) × (ActiveGroupIdx nGroup S → ℝ) ↦
        ∑ k' : Fin (nGroup g.1), p.2 ⟨g, k'⟩ ^ 2) u :=
      ContDiffAt.sum fun k' _ ↦ (((projS ⟨g, k'⟩).comp sndL).contDiff.contDiffAt).pow 2
    have hsq_pos : (∑ k' : Fin (nGroup g.1), u.2 ⟨g, k'⟩ ^ 2) ≠ 0 := by
      have heq_sq : (∑ k' : Fin (nGroup g.1), u.2 ⟨g, k'⟩ ^ 2) =
          vecNorm (groupSlice β₀ g.1) ^ 2 := by rw [vecNorm_sq]; simp [u, z₀, groupSlice_apply]
      rw [heq_sq]; exact pow_ne_zero 2 (vecNorm_pos_iff.mpr (mem_groupActiveSet_iff.mp g.2)).ne'
    have hnorm := (Real.contDiffAt_sqrt hsq_pos).comp u hsq
    have hnorm_ne : Real.sqrt (∑ k' : Fin (nGroup g.1), u.2 ⟨g, k'⟩ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        hsq_pos.symm)).ne'
    exact hlin.add (contDiffAt_const.mul ((contDiffAt_const.div hnorm hnorm_ne).mul
      (((projS ⟨g, k⟩).comp sndL).contDiff.contDiffAt)))
  let L_inl : (Fin n → ℝ) →L[ℝ] (ActiveGroupIdx nGroup S → ℝ) :=
    -(LinearMap.toContinuousLinearMap (Matrix.toLin' X_Sᵀ))
  let L_inr : (ActiveGroupIdx nGroup S → ℝ) →L[ℝ] (ActiveGroupIdx nGroup S → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (G_S + γ • Pi_S))
  have hF_fd : HasFDerivAt F (L_inl.coprod L_inr) u := by
    let L_lin := -(LinearMap.toContinuousLinearMap (Matrix.toLin' X_Sᵀ)).comp
      (fstL - (LinearMap.toContinuousLinearMap (Matrix.toLin' X_S)).comp sndL)
    have hsub_fd := ((hasFDerivAt_activeSubgrad (w := w) (β₀ := β₀) (S := S)
      (fun g hg ↦ mem_groupActiveSet_iff.mp hg)).comp u sndL.hasFDerivAt).const_smul γ
    refine (L_lin.hasFDerivAt.add hsub_fd).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dy, dz⟩ ↦ funext fun idx ↦ ?_)
    simp [L_lin, L_inl, L_inr, fstL, sndL, Matrix.mulVec_mulVec, ← gramMatrix_def, G_S, Pi_S]
    ring
  have hdet : IsUnit (G_S + γ • Pi_S).det := isUnit_iff_isUnit_det _ |>.mp
    (posDef_gramMatrix_add_smul (injective_groupActiveDesign hX S)
      (posSemidef_groupPiMatrix (fun g _ ↦ hw g) (fun g hg ↦ mem_groupActiveSet_iff.mp hg))
      hγ).isUnit
  have hif₂ : (fderiv ℝ F u ∘L
      ContinuousLinearMap.inr ℝ (Fin n → ℝ) (ActiveGroupIdx nGroup S → ℝ)).IsInvertible := by
    rw [show fderiv ℝ F u ∘L
        ContinuousLinearMap.inr ℝ (Fin n → ℝ) (ActiveGroupIdx nGroup S → ℝ) = L_inr by
      rw [hF_fd.fderiv]; exact ContinuousLinearMap.ext fun dz ↦ funext fun idx ↦ by simp [L_inr]]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := LinearMap.toContinuousLinearMap (Matrix.toLin' (G_S + γ • Pi_S)⁻¹))
      (ContinuousLinearMap.ext fun dz ↦ ?_) (ContinuousLinearMap.ext fun dz ↦ ?_)
    · change (G_S + γ • Pi_S) *ᵥ ((G_S + γ • Pi_S)⁻¹ *ᵥ dz) = dz
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    · change (G_S + γ • Pi_S)⁻¹ *ᵥ ((G_S + γ • Pi_S) *ᵥ dz) = dz
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  let ψ := hcdf.implicitFunction (by decide : (1 : ℕ∞ω) ≠ 0) hif₂
  have hψ_diff : DifferentiableAt ℝ ψ y₀ :=
    (hcdf.hasStrictFDerivAt_implicitFunction (by decide : (1 : ℕ∞ω) ≠ 0)
      hif₂).hasFDerivAt.differentiableAt
  let actSol : (Fin n → ℝ) → (ActiveGroupIdx nGroup S → ℝ) :=
    fun y idx ↦ groupLassoEst X y γ w ⟨idx.1.1, idx.2⟩
  have hcont_actSol : ContinuousAt actSol y₀ := continuousAt_pi.mpr fun idx ↦
    (continuous_apply (⟨idx.1.1, idx.2⟩ : GroupIdx nGroup)).continuousAt.comp
      (continuous_groupLassoEst_y hX hγ hw).continuousAt
  have hev_S := eventually_groupActiveSet_eq_of_isRegular hX hγ hw hreg
  have hF_zero_of_S (y : Fin n → ℝ) (hyS : groupActiveSet (groupLassoEst X y γ w) = S) :
      F (y, actSol y) = 0 := by
    have hmul : X_S *ᵥ actSol y = groupLassoFitted X y γ w := by
      rw [groupLassoFitted_def]
      exact groupActiveDesign_mulVec_of_support X fun g hg ↦ by
        rw [← hyS, mem_groupActiveSet_iff, not_not] at hg; exact hg
    have hkkt_eq := active_kkt_subgrad_eq (S := S) hX hγ hw (z := y) fun g ↦
      mem_groupActiveSet_iff.mp (hyS.symm ▸ g.2)
    dsimp only [F, subgradS]; rw [hmul]; ext idx
    have hidx := congrFun hkkt_eq idx
    change -((X_Sᵀ *ᵥ (y - groupLassoFitted X y γ w)) idx) +
        γ * ((w idx.1.1 / Real.sqrt (∑ k : Fin (nGroup idx.1.1), actSol y ⟨idx.1, k⟩ ^ 2)) *
          actSol y idx) = 0
    linarith
  have hFu_zero : F u = 0 := hF_zero_of_S y₀ rfl
  have hev_pull : ∀ᶠ y in 𝓝 y₀, F (y, actSol y) = F u ↔ ψ y = actSol y :=
    (continuousAt_id.prodMk hcont_actSol).eventually
      (hcdf.eventually_apply_eq_iff_implicitFunction (by decide : (1 : ℕ∞ω) ≠ 0) hif₂)
  have hact_diff : DifferentiableAt ℝ actSol y₀ := hψ_diff.congr_of_eventuallyEq (by
    filter_upwards [hev_S, hev_pull] with y hyS hiff
    exact (hiff.mp (by rw [hF_zero_of_S y hyS, hFu_zero])).symm)
  have hinact_fd : ∀ g, g ∉ S → ∀ k : Fin (nGroup g),
      HasFDerivAt (fun z ↦ groupLassoEst X z γ w ⟨g, k⟩) (0 : (Fin n → ℝ) →L[ℝ] ℝ) y₀ :=
    fun g hg k ↦ (hasFDerivAt_const (0 : ℝ) y₀).congr_of_eventuallyEq (by
      filter_upwards [hev_S] with y hyS
      have hg' : g ∉ groupActiveSet (groupLassoEst X y γ w) := fun hmem ↦
        hg (by simpa [S, β₀, hyS] using hmem)
      have h0 : groupSlice (groupLassoEst X y γ w) g = 0 := by
        simpa [mem_groupActiveSet_iff] using hg'
      simpa only [groupSlice_apply, Pi.zero_apply] using congrFun h0 k)
  refine ⟨differentiableAt_pi.mpr fun ⟨g, k⟩ ↦ ?_, fun g hg k ↦ (hinact_fd g hg k).fderiv⟩
  by_cases hg : g ∈ S
  · exact (differentiableAt_pi.mp hact_diff) ⟨⟨g, hg⟩, k⟩
  · exact (hinact_fd g hg k).differentiableAt

/-- **Theorem 3 (Pointwise Fréchet Derivative, General Design)**: at any non-transition response
`y₀` satisfying `IsRegularGroupLasso X y₀ γ w` under full column rank, `groupLassoFitted X · γ w`
has Fréchet derivative `(I_n + γ B)⁻¹ A` at `y₀`. -/
theorem thm_df_glasso_nonortho_hasFDerivAt {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    {y₀ : Fin n → ℝ} {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y₀ γ w) :
    let βhat := groupLassoEst X y₀ γ w
    let S := groupActiveSet βhat
    HasFDerivAt (fun y ↦ groupLassoFitted X y γ w)
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X w βhat S)⁻¹ *
          groupHatMatrix X S))) y₀ := by
  obtain ⟨hdiff, hinact⟩ := differentiableAt_groupLassoEst_of_isRegular hX hγ hw hreg
  exact hasFDerivAt_groupLassoFitted_of_diff_and_inactive_zero hX hγ hw hdiff hinact

/-- **Theorem 3 (Pointwise Divergence Formula, General Design)** (`\label{th:df_glasso_nonortho}`,
`secs/2_theory.tex:110-123`): under full column rank and `IsRegularGroupLasso X y₀ γ w`, the
Euclidean Group Lasso fitted map is Fréchet differentiable at `y₀` and its Stein divergence equals
`groupLassoDofEst X γ w y₀ = trace((I_n + γ B)⁻¹ A)`. -/
theorem thm_df_glasso_nonortho_fderiv {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    {y₀ : Fin n → ℝ} {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y₀ γ w) :
    DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (groupLassoFitted X y.ofLp γ w))
        (WithLp.toLp 2 y₀) ∧
      steinDivergence
        (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (groupLassoFitted X y.ofLp γ w))
        (WithLp.toLp 2 y₀) = groupLassoDofEst X γ w y₀ := by
  have hst := steinDivergence_of_hasFDerivAt_fitted
    (thm_df_glasso_nonortho_hasFDerivAt hX hγ hw hreg)
  exact ⟨hst.1, hst.2.trans (groupLassoDofEst_apply X γ w y₀).symm⟩

/-- **Theorem 2 (Pointwise Fréchet Derivative, Orthonormal Design)**: under `gramMatrix X = 1` and
`IsRegularGroupLasso X y₀ γ w`, `groupLassoFitted X · γ w` has Fréchet derivative
`(I_n + γ (X_S Π_S X_Sᵀ))⁻¹ (X_S X_Sᵀ)` at `y₀`. -/
theorem thm_df_glasso_ortho_hasFDerivAt {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    {y₀ : Fin n → ℝ} {γ : ℝ} {w : Fin G → ℝ} (hortho : gramMatrix X = 1) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y₀ γ w) :
    let βhat := groupLassoEst X y₀ γ w; let S := groupActiveSet βhat
    let X_S := groupActiveDesign X S
    HasFDerivAt (fun y ↦ groupLassoFitted X y γ w) (LinearMap.toContinuousLinearMap (Matrix.toLin'
      (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • (X_S * groupPiMatrix w βhat S * X_Sᵀ))⁻¹ *
        (X_S * X_Sᵀ)))) y₀ := by
  have hfd :=
    thm_df_glasso_nonortho_hasFDerivAt (injective_of_gramMatrix_eq_one hortho) hγ hw hreg
  dsimp only at hfd ⊢
  rwa [groupShrinkMatrix_of_orthonormal hortho, groupHatMatrix_of_orthonormal hortho] at hfd

/-- **Theorem 2 (Pointwise Divergence Formula, Orthonormal Design)**
(`\label{th:df_glasso_ortho}`, `secs/2_theory.tex:93-106`): under `gramMatrix X = 1` and
`IsRegularGroupLasso X y₀ γ w`, the Euclidean Group Lasso fitted map is Fréchet differentiable at
`y₀` with Stein divergence `trace((I_n + γ (X_S Π_S X_Sᵀ))⁻¹ (X_S X_Sᵀ)) = groupLassoDofEst X γ w
y₀`. -/
theorem thm_df_glasso_ortho_fderiv {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    {y₀ : Fin n → ℝ} {γ : ℝ} {w : Fin G → ℝ} (hortho : gramMatrix X = 1) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y₀ γ w) :
    let βhat := groupLassoEst X y₀ γ w; let S := groupActiveSet βhat
    let X_S := groupActiveDesign X S
    DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (groupLassoFitted X y.ofLp γ w))
        (WithLp.toLp 2 y₀) ∧
      steinDivergence
        (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (groupLassoFitted X y.ofLp γ w))
        (WithLp.toLp 2 y₀) =
        (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • (X_S * groupPiMatrix w βhat S * X_Sᵀ))⁻¹ *
          (X_S * X_Sᵀ)).trace ∧
      steinDivergence
        (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (groupLassoFitted X y.ofLp γ w))
        (WithLp.toLp 2 y₀) = groupLassoDofEst X γ w y₀ := by
  intro βhat S X_S
  have hnon := thm_df_glasso_nonortho_fderiv (injective_of_gramMatrix_eq_one hortho) hγ hw hreg
  refine ⟨hnon.1, ?_, hnon.2⟩
  rw [hnon.2, groupLassoDofEst_apply]
  change (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X w βhat S)⁻¹ *
      groupHatMatrix X S).trace = _
  rw [groupShrinkMatrix_of_orthonormal hortho, groupHatMatrix_of_orthonormal hortho]

private theorem countable_zero_and_deriv_ne_zero (φ : ℝ → ℝ) :
    Set.Countable {t : ℝ | φ t = 0 ∧ DifferentiableAt ℝ φ t ∧ deriv φ t ≠ 0} := by
  set B := {t : ℝ | φ t = 0 ∧ DifferentiableAt ℝ φ t ∧ deriv φ t ≠ 0}
  have hiso : ∀ t : B, ∃ δ > 0, ∀ s : ℝ, |s - t.1| < δ → s ≠ t.1 → φ s ≠ 0 := by
    rintro ⟨t, ht0, htdiff, htne⟩
    have hev := htdiff.hasDerivAt.tendsto_slope.eventually_ne htne
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    exact ⟨δ, hδ_pos, fun s hs hne hφs ↦
      hδ (by simpa [Real.dist_eq] using hs) hne (by simp [slope_def_field, hφs, ht0])⟩
  choose δ hδ_pos hδ_spec using hiso
  choose q₁ hq₁_low hq₁_up using fun t : B ↦
    exists_rat_btwn (show t.1 - δ t < t.1 by linarith [hδ_pos t])
  choose q₂ hq₂_low hq₂_up using fun t : B ↦
    exists_rat_btwn (show t.1 < t.1 + δ t by linarith [hδ_pos t])
  rw [← Set.countable_coe_iff]
  refine Function.Injective.countable (f := fun t : B ↦ (q₁ t, q₂ t)) fun t₁ t₂ heq ↦ ?_
  have hlt1 : (q₁ t₁ : ℝ) < t₂.1 := (Prod.mk.inj heq).1 ▸ hq₁_up t₂
  have hlt2 : t₂.1 < (q₂ t₁ : ℝ) := (Prod.mk.inj heq).2 ▸ hq₂_low t₂
  have habs : |t₂.1 - t₁.1| < δ t₁ :=
    abs_lt.mpr ⟨by linarith [hq₁_low t₁, hlt1], by linarith [hq₂_up t₁, hlt2]⟩
  by_contra hne
  exact hδ_spec t₁ t₂.1 habs (fun hv ↦ hne (Subtype.ext hv.symm)) t₂.2.1

private theorem ae_fderiv_coord_zero_of_eq_zero (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ}
    (hσ : 0 < σ) {f : (Fin n → ℝ) → ℝ} (hf_meas : Measurable f) (i : Fin n) :
    ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      f y.ofLp = 0 → fderiv ℝ f y.ofLp (Pi.single i 1) = 0 := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv_ne : v ≠ 0 := fun h0 ↦ (pow_ne_zero 2 hσ.ne') (congrArg NNReal.toReal h0)
  let ν : Fin n → Measure ℝ := fun j ↦ gaussianReal (μ j) v
  let eLp := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let M : Set (Fin n → ℝ) := {x | f x = 0 ∧ fderiv ℝ f x (Pi.single i 1) ≠ 0}
  have hmLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by fun_prop
  have hmOfLp : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) := by fun_prop
  have hD_meas : Measurable (fun x : Fin n → ℝ ↦ fderiv ℝ f x (Pi.single i 1)) := by
    let fE : EuclideanSpace ℝ (Fin n) → ℝ := f ∘ eLp
    have heq : (fun x : Fin n → ℝ ↦ fderiv ℝ f x (Pi.single i 1)) =
        fun x ↦ fderiv ℝ fE (WithLp.toLp 2 x) (EuclideanSpace.single i 1) := funext fun x ↦ by
      by_cases hdiff : DifferentiableAt ℝ f x
      · have hcomp : HasFDerivAt f ((fderiv ℝ fE (WithLp.toLp 2 x)).comp
            eLp.symm.toContinuousLinearMap) x :=
          (hdiff.comp (WithLp.toLp 2 x) eLp.differentiableAt).hasFDerivAt.comp x
            eLp.symm.toContinuousLinearMap.hasFDerivAt
        have hsingle : eLp.symm (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1 := by
          ext j; simp [eLp, EuclideanSpace.single, PiLp.single_apply]
        rw [hcomp.fderiv]; simp [hsingle]
      · have hndiffE : ¬ DifferentiableAt ℝ fE (WithLp.toLp 2 x) := fun hE ↦
          hdiff (hE.comp x eLp.symm.differentiableAt)
        rw [fderiv_zero_of_not_differentiableAt hdiff,
          fderiv_zero_of_not_differentiableAt hndiffE]; simp
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ))).continuous.measurable.comp
      (measurable_fderiv ℝ fE)).comp hmLp
  have hM_meas : MeasurableSet M := ((measurableSet_singleton (0 : ℝ)).preimage hf_meas).inter
    ((measurableSet_singleton (0 : ℝ)).compl.preimage hD_meas)
  have hM_pi_zero : (Measure.pi ν) M = 0 := by
    have hmp := TauCeti.measurePreserving_update_prod_pi ν i
    rw [← hmp.measure_preimage hM_meas.nullMeasurableSet,
      Measure.prod_apply (hM_meas.preimage measurable_update')]
    have hslice_zero (x : Fin n → ℝ) :
        (ν i) ((Prod.mk x) ⁻¹' ((fun q : (Fin n → ℝ) × ℝ ↦ Function.update q.1 i q.2) ⁻¹' M)) =
          0 := by
      let φ : ℝ → ℝ := fun s ↦ f (Function.update x i s)
      have hsub : (Prod.mk x) ⁻¹' ((fun q : (Fin n → ℝ) × ℝ ↦ Function.update q.1 i q.2) ⁻¹' M) ⊆
          {t : ℝ | φ t = 0 ∧ DifferentiableAt ℝ φ t ∧ deriv φ t ≠ 0} := fun t ⟨ht0, htne⟩ ↦ by
        have hdiff_y : DifferentiableAt ℝ f (Function.update x i t) := by
          by_contra hnd; exact htne (by simp [fderiv_zero_of_not_differentiableAt hnd])
        have hline : (fun s : ℝ ↦ Function.update x i s) =
            fun s ↦ Function.update x i 0 + s • Pi.single i (1 : ℝ) := funext fun s ↦ by
          ext j; simp only [Function.update_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
            smul_eq_mul]; split_ifs <;> simp
        have hupd : HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i 1) t := by
          rw [hline]; simpa using
            ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add (Function.update x i 0)
        have hφ_deriv := hdiff_y.hasFDerivAt.comp_hasDerivAt t hupd
        exact ⟨ht0, hφ_deriv.differentiableAt, hφ_deriv.deriv.symm ▸ htne⟩
      have : NullSingletonClass (ν i) := nullSingletonClass_gaussianReal hv_ne
      exact measure_mono_null hsub ((countable_zero_and_deriv_ne_zero φ).measure_zero (ν i))
    simp_rw [hslice_zero]; simp
  rw [multivariateGaussian_sq_smul_one_eq_map_pi μ σ, ae_iff]
  have hset : {y : EuclideanSpace ℝ (Fin n) |
      ¬ (f y.ofLp = 0 → fderiv ℝ f y.ofLp (Pi.single i 1) = 0)} = WithLp.ofLp ⁻¹' M := by
    ext y; simp [M]
  rw [hset, Measure.map_apply hmLp (hM_meas.preimage hmOfLp)]; exact hM_pi_zero

private theorem ae_all_finite {α ι : Type*} [MeasurableSpace α] [Finite ι] {ν : Measure α}
    {P : ι → α → Prop} (h : ∀ i, ∀ᵐ y ∂ν, P i y) : ∀ᵐ y ∂ν, ∀ i, P i y :=
  eventually_all.mpr h

private theorem ae_differentiableAt_groupLassoEst {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ : 0 ≤ γ) {w : Fin G → ℝ}
    (hw : ∀ g, 0 ≤ w g) (hX : Function.Injective X.mulVec) :
    ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      DifferentiableAt ℝ (fun z ↦ groupLassoEst X z γ w) y.ofLp := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Eventually.of_forall fun y ↦ (funext fun z : Fin 0 → ℝ ↦
      congrArg (fun u ↦ groupLassoEst X u γ w) (Subsingleton.elim z y.ofLp)) ▸
      differentiableAt_const _
  · obtain ⟨K, hβ_lip⟩ := lipschitz_groupLassoEst_euclid (γ := γ) (w := w) hX hγ hw
    let i₀ : Fin n := ⟨0, hn⟩
    let eIn := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
    refine (ae_all_finite fun idx : GroupIdx nGroup ↦ ?_).mono fun _ hy ↦
      differentiableAt_pi.mpr hy
    let g_idx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun z ↦ WithLp.toLp 2 (Pi.single i₀ (groupLassoEst X z.ofLp γ w idx))
    have hg_lip : LipschitzWith K g_idx := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      have hsingle : dist (g_idx z₁) (g_idx z₂) =
          |groupLassoEst X z₁.ofLp γ w idx - groupLassoEst X z₂.ofLp γ w idx| := by
        rw [dist_eq_norm, ← WithLp.toLp_sub, ← Pi.single_sub, ← vecNorm_apply,
          vecNorm_eq_sqrt_sum_sq]; simp [Pi.single_apply, Real.sqrt_sq_eq_abs]
      have hle : |groupLassoEst X z₁.ofLp γ w idx - groupLassoEst X z₂.ofLp γ w idx| ≤
          dist (WithLp.toLp 2 (groupLassoEst X z₁.ofLp γ w))
            (WithLp.toLp 2 (groupLassoEst X z₂.ofLp γ w)) := by
        rw [dist_eq_norm, ← WithLp.toLp_sub, ← vecNorm_apply, vecNorm_eq_sqrt_sum_sq,
          ← Real.sqrt_sq_eq_abs, ← Pi.sub_apply]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ idx))
      exact (hsingle.trans_le hle).trans (hβ_lip.dist_le_mul z₁ z₂)
    filter_upwards [ae_differentiableAt_of_locallyLipschitz_multivariateGaussian μ hσ
      hg_lip.locallyLipschitz] with y hy
    have hy_in : DifferentiableAt ℝ g_idx (eIn.symm y.ofLp) := hy
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀).comp
      eIn.toContinuousLinearMap).differentiableAt.comp y.ofLp
        (hy_in.comp y.ofLp eIn.symm.differentiableAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [g_idx, eIn])

private theorem ae_steinDivergence_groupLassoFitted_eq {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ : 0 ≤ γ) {w : Fin G → ℝ}
    (hw : ∀ g, 0 ≤ w g) (hX : Function.Injective X.mulVec) :
    (steinDivergence fun y : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (groupLassoFitted X y.ofLp γ w)) =ᵐ[
      multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))]
      fun y ↦ groupLassoDofEst X γ w y.ofLp := by
  have hae_inact : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      ∀ (idx : GroupIdx nGroup) (i : Fin n), groupLassoEst X y.ofLp γ w idx = 0 →
        fderiv ℝ (fun z ↦ groupLassoEst X z γ w idx) y.ofLp (Pi.single i 1) = 0 :=
    ae_all_finite fun idx ↦ ae_all_finite fun i ↦ ae_fderiv_coord_zero_of_eq_zero μ hσ
      (((continuous_apply idx).comp (continuous_groupLassoEst_y hX hγ hw)).measurable) i
  filter_upwards [ae_differentiableAt_groupLassoEst μ hσ hγ hw hX, hae_inact] with y hdiff hz0
  have hinact : ∀ g ∉ groupActiveSet (groupLassoEst X y.ofLp γ w), ∀ k : Fin (nGroup g),
      fderiv ℝ (fun z ↦ groupLassoEst X z γ w ⟨g, k⟩) y.ofLp = 0 := fun g hg k ↦ by
    have hg0 : groupSlice (groupLassoEst X y.ofLp γ w) g = 0 := by
      simpa [mem_groupActiveSet_iff] using hg
    have hk0 : groupLassoEst X y.ofLp γ w ⟨g, k⟩ = 0 := by
      simpa [groupSlice_apply] using congrFun hg0 k
    ext h
    rw [show h = ∑ i : Fin n, h i • Pi.single i (1 : ℝ) by ext j; simp [Pi.single_apply], map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hz0 ⟨g, k⟩ i hk0, smul_zero]
  exact (steinDivergence_of_hasFDerivAt_fitted
    (hasFDerivAt_groupLassoFitted_of_diff_and_inactive_zero hX hγ hw hdiff hinact)).2.trans
    (groupLassoDofEst_apply X γ w y.ofLp).symm

/-- **Unconditional Gaussian Stein Unbiasedness for Group Lasso** (general mean vector `μ`):
under $Y \sim \mathcal{N}(\mu, \sigma^2 I_n)$ with $0 < \sigma$, full column rank, $0 \le \gamma$,
and $w \ge 0$, the effective degrees of freedom of `groupLassoFitted` equals the Gaussian
expectation of `groupLassoDofEst X γ w` without any additional regularity hypotheses. -/
theorem effectiveDegreesOfFreedom_groupLassoFitted {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ : 0 ≤ γ) {w : Fin G → ℝ}
    (hw : ∀ g, 0 ≤ w g) (hX : Function.Injective X.mulVec) :
    effectiveDegreesOfFreedom μ σ
        (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (groupLassoFitted X y.ofLp γ w)) =
      ∫ y, groupLassoDofEst X γ w y.ofLp
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  have hFit_lip : LipschitzWith 1
      (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (groupLassoFitted X y.ofLp γ w)) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      have hb := vecNorm_groupLassoFitted_sub_le y₁.ofLp y₂.ofLp hX hγ hw
      rw [vecNorm_apply, vecNorm_apply, WithLp.toLp_sub, WithLp.toLp_sub, WithLp.toLp_ofLp,
        WithLp.toLp_ofLp] at hb
      simpa [NNReal.coe_one, one_mul, dist_eq_norm] using hb
  rw [effectiveDegreesOfFreedom_eq_integral_steinDivergence_of_lipschitzWith μ hσ hFit_lip]
  exact integral_congr_ae (ae_steinDivergence_groupLassoFitted_eq μ hσ hγ hw hX)

/-- **Theorem 3 (Unconditional Gaussian Stein Unbiasedness, General Design)**
(`\label{th:df_glasso_nonortho}`, `secs/2_theory.tex:110-123`): under $Y \sim
\mathcal{N}(X \beta_0, \sigma^2 I_n)$ with $0 < \sigma$, full column rank, $0 \le \gamma$, and
$w \ge 0$, `groupLassoDofEst X γ w` is an unbiased estimator of the effective degrees of freedom
of Group Lasso. -/
theorem thm_df_glasso_nonortho_unbiased {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (β₀ : GroupIdx nGroup → ℝ) {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ : 0 ≤ γ) {w : Fin G → ℝ}
    (hw : ∀ g, 0 ≤ w g) (hX : Function.Injective X.mulVec) :
    effectiveDegreesOfFreedom (WithLp.toLp 2 (X *ᵥ β₀)) σ
        (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (groupLassoFitted X y.ofLp γ w)) =
      ∫ y, groupLassoDofEst X γ w y.ofLp
        ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀))
          ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
  effectiveDegreesOfFreedom_groupLassoFitted (WithLp.toLp 2 (X *ᵥ β₀)) hσ hγ hw hX

/-- **Theorem 2 (Unconditional Gaussian Stein Unbiasedness, Orthonormal Design)**
(`\label{th:df_glasso_ortho}`, `secs/2_theory.tex:93-106`): under `gramMatrix X = 1`,
$0 < \sigma$, $0 \le \gamma$, and $w \ge 0$, `groupLassoDofEst X γ w` (and its simplified
orthonormal form `trace((I_n + γ (X_S Π_S X_Sᵀ))⁻¹ (X_S X_Sᵀ))`) is an unbiased estimator of the
effective degrees of freedom under $Y \sim \mathcal{N}(X \beta_0, \sigma^2 I_n)$. -/
theorem thm_df_glasso_ortho_unbiased {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (β₀ : GroupIdx nGroup → ℝ) {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ : 0 ≤ γ) {w : Fin G → ℝ}
    (hw : ∀ g, 0 ≤ w g) (hortho : gramMatrix X = 1) :
    let ν := multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀))
      ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
    effectiveDegreesOfFreedom (WithLp.toLp 2 (X *ᵥ β₀)) σ
        (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (groupLassoFitted X y.ofLp γ w)) =
      ∫ y, groupLassoDofEst X γ w y.ofLp ∂ν ∧
    effectiveDegreesOfFreedom (WithLp.toLp 2 (X *ᵥ β₀)) σ
        (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (groupLassoFitted X y.ofLp γ w)) =
      ∫ y, (let βhat := groupLassoEst X y.ofLp γ w; let S := groupActiveSet βhat
        let X_S := groupActiveDesign X S
        (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • (X_S * groupPiMatrix w βhat S * X_Sᵀ))⁻¹ *
          (X_S * X_Sᵀ)).trace) ∂ν := by
  intro ν
  have hunb := thm_df_glasso_nonortho_unbiased β₀ hσ hγ hw (injective_of_gramMatrix_eq_one hortho)
  refine ⟨hunb, hunb.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))⟩
  dsimp only
  rw [groupLassoDofEst_apply, groupShrinkMatrix_of_orthonormal hortho,
    groupHatMatrix_of_orthonormal hortho]

end Theorems2And3

/-! ### 3. Spectral Trace Helpers and Corollary 4 Bounds, Continuity, and Counterexample -/

section Corollary4

variable {n G : ℕ} {nGroup : Fin G → ℕ}

private theorem mul_transpose_eq_one_of_orthonormal {κ : Type*} [Fintype κ] [DecidableEq κ]
    {v : κ → EuclideanSpace ℝ κ} (hv : Orthonormal ℝ v) :
    let U : Matrix κ κ ℝ := Matrix.of fun k i ↦ (v i).ofLp k
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 := by
  intro U
  have hUtU : Uᵀ * U = 1 := Matrix.ext fun i j ↦ by
    have h := orthonormal_iff_ite.mp hv i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    simpa only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, dotProduct] using h
  exact ⟨hUtU, mul_eq_one_comm.mp hUtU⟩

private theorem mul_eigenvectorMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) :
    A * Matrix.of (fun k i ↦ (hA.eigenvectorBasis i).ofLp k) =
      Matrix.of (fun k i ↦ (hA.eigenvectorBasis i).ofLp k) * Matrix.diagonal hA.eigenvalues :=
  Matrix.ext fun k i ↦ by
    rw [Matrix.mul_diagonal]
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, mul_comm (hA.eigenvalues i)] using congrFun (hA.mulVec_eigenvectorBasis i) k

private theorem trace_one_add_smul_inv_eq_sum_eigenvalues {κ : Type*} [Fintype κ]
    [DecidableEq κ] {P : Matrix κ κ ℝ} (hP : P.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) :
    (((1 : Matrix κ κ ℝ) + γ • P)⁻¹).trace =
      ∑ i : κ, (1 + γ * hP.isHermitian.eigenvalues i)⁻¹ := by
  let hPH := hP.isHermitian
  let U : Matrix κ κ ℝ := Matrix.of fun k i ↦ (hPH.eigenvectorBasis i).ofLp k
  obtain ⟨hUtU, hUUt⟩ := mul_transpose_eq_one_of_orthonormal hPH.eigenvectorBasis.orthonormal
  let d : κ → ℝ := fun i ↦ 1 + γ * hPH.eigenvalues i
  have hd_ne (i : κ) : d i ≠ 0 := by have := hP.eigenvalues_nonneg i; dsimp [d]; positivity
  have hMU : ((1 : Matrix κ κ ℝ) + γ • P) * U = U * Matrix.diagonal d := by
    rw [Matrix.add_mul, Matrix.one_mul, Algebra.smul_mul_assoc, mul_eigenvectorMatrix hPH]
    ext k i; simp [U, d, Matrix.mul_diagonal]; ring
  have hright : ((1 : Matrix κ κ ℝ) + γ • P) * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) = 1 :=
    calc
      ((1 : Matrix κ κ ℝ) + γ • P) * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ)
          = (((1 : Matrix κ κ ℝ) + γ • P) * U) *
              (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Uᵀ := by
            rw [hMU]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ 1 from
              funext fun i ↦ mul_inv_cancel₀ (hd_ne i), Matrix.diagonal_one, Matrix.mul_one, hUUt]
  rw [Matrix.inv_eq_left_inv (mul_eq_one_comm.mp hright), Matrix.trace_mul_comm _ Uᵀ,
    ← Matrix.mul_assoc, hUtU, Matrix.one_mul, Matrix.trace_diagonal]

private theorem trace_gram_resolvent_bounds {κ α : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype α] {G_q Pi_q : Matrix κ κ ℝ} (hGq : G_q.PosDef) (hPiq : Pi_q.PosSemidef)
    {γ : ℝ} (hγ : 0 ≤ γ) {eKer : α → κ → ℝ} (hli : LinearIndependent ℝ eKer)
    (hker : ∀ a : α, Pi_q *ᵥ eKer a = 0) :
    (Fintype.card α : ℝ) ≤ ((G_q + γ • Pi_q)⁻¹ * G_q).trace ∧
      ((G_q + γ • Pi_q)⁻¹ * G_q).trace ≤ (Fintype.card κ : ℝ) := by
  let hGH := hGq.isHermitian
  let Q : Matrix κ κ ℝ := Matrix.of fun k i ↦ (hGH.eigenvectorBasis i).ofLp k
  let d : κ → ℝ := hGH.eigenvalues
  have hd_pos (i : κ) : 0 < d i := hGq.eigenvalues_pos i
  obtain ⟨_, hQQt⟩ := mul_transpose_eq_one_of_orthonormal hGH.eigenvectorBasis.orthonormal
  have hGQ : G_q * Q = Q * Matrix.diagonal d := mul_eigenvectorMatrix hGH
  let D_half : Matrix κ κ ℝ := Matrix.diagonal fun i ↦ Real.sqrt (d i)
  let D_inv : Matrix κ κ ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹
  have hD_mul : D_half * D_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
  have hD_sq : D_half * D_half = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hd_pos i).le
  let L : Matrix κ κ ℝ := Q * D_half; let L_inv : Matrix κ κ ℝ := D_inv * Qᵀ
  have hL_mul : L * L_inv = 1 := by
    rw [show L * L_inv = Q * (D_half * D_inv) * Qᵀ by simp [L, L_inv, Matrix.mul_assoc],
      hD_mul, Matrix.mul_one, hQQt]
  have hLinv_mul : L_inv * L = 1 := mul_eq_one_comm.mp hL_mul
  have hLLt : L * Lᵀ = G_q := calc
    L * Lᵀ = Q * (D_half * D_half) * Qᵀ := by
      dsimp only [L]
      rw [Matrix.transpose_mul, show D_halfᵀ = D_half from Matrix.diagonal_transpose _]
      simp only [Matrix.mul_assoc]
    _ = G_q := by rw [hD_sq, ← hGQ, Matrix.mul_assoc, hQQt, Matrix.mul_one]
  let H : Matrix κ κ ℝ := L_inv * Pi_q * L_invᵀ
  have hH_psd : H.PosSemidef := by
    simpa [H, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPiq.mul_mul_conjTranspose_same L_inv
  have hdet_H : IsUnit ((1 : Matrix κ κ ℝ) + γ • H).det :=
    isUnit_iff_isUnit_det _ |>.mp (Matrix.PosDef.one.add_posSemidef (hH_psd.smul hγ)).isUnit
  have hLinvt_Lt : L_invᵀ * Lᵀ = 1 := by rw [← Matrix.transpose_mul, hL_mul, Matrix.transpose_one]
  have hLt_Linvt : Lᵀ * L_invᵀ = 1 := mul_eq_one_comm.mp hLinvt_Lt
  have hinv_decomp : (G_q + γ • Pi_q)⁻¹ = L_invᵀ * ((1 : Matrix κ κ ℝ) + γ • H)⁻¹ * L_inv := by
    refine Matrix.inv_eq_left_inv ?_
    have hdecomp : G_q + γ • Pi_q = L * ((1 : Matrix κ κ ℝ) + γ • H) * Lᵀ := calc
      G_q + γ • Pi_q = L * Lᵀ + γ • ((L * L_inv) * Pi_q * (L_invᵀ * Lᵀ)) := by
        rw [hLLt, hL_mul, hLinvt_Lt, Matrix.one_mul, Matrix.mul_one]
      _ = L * Lᵀ + L * (γ • H) * Lᵀ := by
        dsimp [H]; rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; simp [Matrix.mul_assoc]
      _ = L * ((1 : Matrix κ κ ℝ) + γ • H) * Lᵀ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    rw [hdecomp, show (L_invᵀ * ((1 : Matrix κ κ ℝ) + γ • H)⁻¹ * L_inv) *
        (L * ((1 : Matrix κ κ ℝ) + γ • H) * Lᵀ) =
      L_invᵀ * (((1 : Matrix κ κ ℝ) + γ • H)⁻¹ * (L_inv * L) *
        ((1 : Matrix κ κ ℝ) + γ • H)) * Lᵀ by simp only [Matrix.mul_assoc],
      hLinv_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet_H, Matrix.mul_one, hLinvt_Lt]
  have htr_H : ((G_q + γ • Pi_q)⁻¹ * G_q).trace = (((1 : Matrix κ κ ℝ) + γ • H)⁻¹).trace := by
    rw [hinv_decomp, ← hLLt, show (L_invᵀ * ((1 : Matrix κ κ ℝ) + γ • H)⁻¹ * L_inv) * (L * Lᵀ) =
        (L_invᵀ * ((1 : Matrix κ κ ℝ) + γ • H)⁻¹) * (L_inv * L) * Lᵀ by simp [Matrix.mul_assoc],
      hLinv_mul, Matrix.mul_one, Matrix.trace_mul_comm _ Lᵀ, ← Matrix.mul_assoc, hLt_Linvt,
      Matrix.one_mul]
  rw [htr_H, trace_one_add_smul_inv_eq_sum_eigenvalues hH_psd hγ]
  let hHH := hH_psd.isHermitian; let μ_eig : κ → ℝ := hHH.eigenvalues
  have hμ_nn (i : κ) : 0 ≤ μ_eig i := hH_psd.eigenvalues_nonneg i
  refine ⟨?_, (Finset.sum_le_sum fun i _ ↦
    inv_le_one_of_one_le₀ (by linarith [mul_nonneg hγ (hμ_nn i)])).trans (by simp)⟩
  let T : Finset κ := Finset.univ.filter (fun i ↦ μ_eig i = 0)
  have hsum_ge_T : (T.card : ℝ) ≤ ∑ i : κ, (1 + γ * μ_eig i)⁻¹ := by
    have h1 : ∀ i ∈ T, (1 + γ * μ_eig i)⁻¹ = (1 : ℝ) := fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2, mul_zero, add_zero, inv_one]
    rw [show (T.card : ℝ) = ∑ i ∈ T, (1 + γ * μ_eig i)⁻¹ by
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun i _ _ ↦
      inv_nonneg.mpr (by linarith [mul_nonneg hγ (hμ_nn i)])
  let wVec : α → (κ → ℝ) := fun a ↦ Lᵀ *ᵥ eKer a
  have hwVec_ker (a : α) : H *ᵥ wVec a = 0 := by
    dsimp only [H, wVec]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc L_inv Pi_q L_invᵀ,
      Matrix.mul_assoc L_inv (Pi_q * L_invᵀ) Lᵀ, Matrix.mul_assoc Pi_q L_invᵀ Lᵀ,
      hLinvt_Lt, Matrix.mul_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hker a, Matrix.mulVec_zero, Matrix.mulVec_zero]
  let projT : α → (T → ℝ) := fun a j ↦ (hHH.eigenvectorBasis j.1).ofLp ⬝ᵥ wVec a
  have hli_T : LinearIndependent ℝ projT := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let z : κ → ℝ := ∑ a : α, c a • wVec a
    have hHz : H *ᵥ z = 0 := by simp [z, Matrix.mulVec_sum, Matrix.mulVec_smul, hwVec_ker]
    have hz_orth (i : κ) : (hHH.eigenvectorBasis i).ofLp ⬝ᵥ z = 0 := by
      by_cases hi : i ∈ T
      · simpa [projT, z, dotProduct_sum, dotProduct_smul, smul_eq_mul] using congrFun hc ⟨i, hi⟩
      · have hμ_ne : μ_eig i ≠ 0 := by simpa [T] using hi
        have hsymm : Hᵀ = H := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hHH
        have hmul_z : μ_eig i * ((hHH.eigenvectorBasis i).ofLp ⬝ᵥ z) = 0 := calc
          μ_eig i * ((hHH.eigenvectorBasis i).ofLp ⬝ᵥ z)
              = (H *ᵥ (hHH.eigenvectorBasis i).ofLp) ⬝ᵥ z := by
                rw [hHH.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul]
          _ = (hHH.eigenvectorBasis i).ofLp ⬝ᵥ (H *ᵥ z) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
          _ = 0 := by rw [hHz, dotProduct_zero]
        exact (mul_eq_zero.mp hmul_z).resolve_left hμ_ne
    let V : Matrix κ κ ℝ := Matrix.of fun k i ↦ (hHH.eigenvectorBasis i).ofLp k
    have hVVt : V * Vᵀ = 1 :=
      (mul_transpose_eq_one_of_orthonormal hHH.eigenvectorBasis.orthonormal).2
    have hVtz : Vᵀ *ᵥ z = 0 := funext fun i ↦ by
      simpa [V, Matrix.mulVec, dotProduct] using hz_orth i
    have hz_zero : z = 0 := by
      rw [← Matrix.one_mulVec z, ← hVVt, ← Matrix.mulVec_mulVec, hVtz, Matrix.mulVec_zero]
    have h1 : L_invᵀ *ᵥ z = 0 := by rw [hz_zero, Matrix.mulVec_zero]
    exact Fintype.linearIndependent_iff.mp hli c (by
      simpa only [z, wVec, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        hLinvt_Lt, Matrix.one_mulVec] using h1)
  have hcard_le : Fintype.card α ≤ T.card := by
    simpa [Module.finrank_pi, Fintype.card_coe] using hli_T.fintype_card_le_finrank
  exact (Nat.cast_le.mpr hcard_le).trans hsum_ge_T

private theorem trace_one_add_smul_groupPiMatrix_inv {w : Fin G → ℝ} {β : GroupIdx nGroup → ℝ}
    {S : Finset (Fin G)} {γ : ℝ} (hγ : 0 ≤ γ) (hw : ∀ g ∈ S, 0 ≤ w g)
    (hβ : ∀ g ∈ S, groupSlice β g ≠ 0) :
    (((1 : Matrix (ActiveGroupIdx nGroup S) (ActiveGroupIdx nGroup S) ℝ) +
        γ • groupPiMatrix w β S)⁻¹).trace =
      (S.card : ℝ) +
        ∑ g ∈ S, ((nGroup g : ℝ) - 1) / (1 + γ * (w g / vecNorm (groupSlice β g))) := by
  let M : ∀ g : S, Matrix (Fin (nGroup g.1)) (Fin (nGroup g.1)) ℝ := fun g ↦
    1 + γ • groupPiBlock (w g.1) (groupSlice β g.1)
  let Minv : ∀ g : S, Matrix (Fin (nGroup g.1)) (Fin (nGroup g.1)) ℝ := fun g ↦ (M g)⁻¹
  have hblock_eq : (1 : Matrix (ActiveGroupIdx nGroup S) (ActiveGroupIdx nGroup S) ℝ) +
      γ • groupPiMatrix w β S = Matrix.blockDiagonal' M := Matrix.ext fun ⟨g₁, k₁⟩ ⟨g₂, k₂⟩ ↦ by
    by_cases h : g₁ = g₂
    · subst h; simp [M, groupPiMatrix_def, Matrix.blockDiagonal'_apply, Matrix.one_apply]
    · have hidx : (⟨g₁, k₁⟩ : ActiveGroupIdx nGroup S) ≠ ⟨g₂, k₂⟩ :=
        fun heq ↦ h (congrArg Sigma.fst heq)
      simp [M, groupPiMatrix_def, Matrix.blockDiagonal'_apply, h, hidx]
  have hmul_inv : Matrix.blockDiagonal' Minv * Matrix.blockDiagonal' M = 1 := by
    rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun g : S ↦ Minv g * M g) = 1 := funext fun g ↦
      Matrix.nonsing_inv_mul (M g) (isUnit_iff_isUnit_det _ |>.mp
        (Matrix.PosDef.one.add_posSemidef
          ((posSemidef_groupPiBlock (hw g.1 g.2) (hβ g.1 g.2)).smul hγ)).isUnit)
    rw [h1, Matrix.blockDiagonal'_one]
  rw [hblock_eq, Matrix.inv_eq_left_inv hmul_inv, Matrix.trace_blockDiagonal']
  have hblock_tr (g : S) : (Minv g).trace =
      1 + ((nGroup g.1 : ℝ) - 1) / (1 + γ * (w g.1 / vecNorm (groupSlice β g.1))) := by
    have hu_g : groupSlice β g.1 ≠ 0 := hβ g.1 g.2
    have hm_pos : 1 ≤ nGroup g.1 := Nat.pos_of_ne_zero fun h0 ↦
      hu_g (funext fun k ↦ Fin.elim0 (h0 ▸ k))
    have hP := posSemidef_groupPiBlock (hw g.1 g.2) hu_g
    dsimp only [Minv, M]
    rw [groupPiBlock_def, vecNorm_apply] at hP ⊢
    rw [trace_one_add_smul_inv_eq_sum_eigenvalues hP hγ]
    have hms := eigenvalues_smul_unitVecProj (w g.1) hu_g hP.isHermitian
    have hsum_ms : (∑ i : Fin (nGroup g.1), (1 + γ * hP.isHermitian.eigenvalues i)⁻¹) =
        ((Multiset.map hP.isHermitian.eigenvalues Finset.univ.val).map
          (fun lam : ℝ ↦ (1 + γ * lam)⁻¹)).sum := by rw [Multiset.map_map]; rfl
    rw [hsum_ms, hms, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
      Multiset.sum_singleton, Multiset.map_replicate, Multiset.sum_replicate, mul_zero, add_zero,
      inv_one, nsmul_eq_mul, Nat.cast_sub hm_pos, Nat.cast_one, ← vecNorm_apply]
    simp only [div_eq_mul_inv]
  simp_rw [hblock_tr]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_one, Finset.sum_coe_sort S
      (fun g ↦ ((nGroup g : ℝ) - 1) / (1 + γ * (w g / vecNorm (groupSlice β g))))]

private theorem card_activeGroupIdx_eq_sum (S : Finset (Fin G)) :
    Fintype.card (ActiveGroupIdx nGroup S) = ∑ g ∈ S, nGroup g := by
  rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]; exact Finset.sum_coe_sort S nGroup

private theorem card_groupActiveVars_eq_sum_of_no_zero {β : GroupIdx nGroup → ℝ}
    (hno_zero : ∀ g ∈ groupActiveSet β, ∀ k : Fin (nGroup g), β ⟨g, k⟩ ≠ 0) :
    (groupActiveVars β).card = ∑ g ∈ groupActiveSet β, nGroup g := by
  have heq : groupActiveVars β = (groupActiveSet β).sigma (fun _ ↦ Finset.univ) := by
    ext ⟨g, k⟩
    simp only [mem_groupActiveVars_iff, Finset.mem_sigma, mem_groupActiveSet_iff,
      Finset.mem_univ, and_true]
    exact ⟨fun hne h0 ↦ hne (by simpa [groupSlice_apply] using congrFun h0 k),
      fun hg ↦ hno_zero g (mem_groupActiveSet_iff.mpr hg) k⟩
  rw [heq, Finset.card_sigma]; exact Finset.sum_congr rfl fun g _ ↦ Finset.card_fin (nGroup g)

private theorem groupPiMatrix_mulVec_single_block {w : Fin G → ℝ} {β : GroupIdx nGroup → ℝ}
    {S : Finset (Fin G)} (g : S) (hβ : groupSlice β g.1 ≠ 0) :
    groupPiMatrix w β S *ᵥ
        (fun idx : ActiveGroupIdx nGroup S ↦ if h : idx.1 = g then β ⟨g.1, h ▸ idx.2⟩ else 0) =
      0 := by
  ext ⟨g', k'⟩; simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Pi.zero_apply]
  rw [Finset.sum_eq_single g]
  · simp only [↓reduceDIte]
    by_cases hgg : g' = g
    · subst hgg
      simpa only [groupPiMatrix_apply_same, Matrix.mulVec, dotProduct, groupSlice_apply,
        Pi.zero_apply] using congrFun (groupPiBlock_mulVec_self (w g'.1) hβ) k'
    · exact Finset.sum_eq_zero fun k _ ↦ by rw [groupPiMatrix_apply_of_ne w β S hgg, zero_mul]
  · exact fun g'' _ hg'' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hg'']
  · exact fun hg ↦ absurd (Finset.mem_univ g) hg

/-- **Corollary 4 (Universal Active-Group Bounds)** (`\label{coro:bounds_df_glasso}`,
`secs/2_theory.tex:131-136`): for any full-column-rank design `X`, `0 ≤ γ`, `w ≥ 0`, and response
`y`, `groupLassoDofEst X γ w y` lies between the active-group count `|S|` and the total active
group dimension `∑_{g ∈ S} n_g`. -/
theorem coro_bounds_df_glasso {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (y : Fin n → ℝ)
    {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) :
    let βhat := groupLassoEst X y γ w
    let S := groupActiveSet βhat
    (S.card : ℝ) ≤ groupLassoDofEst X γ w y ∧
      groupLassoDofEst X γ w y ≤ ((∑ g ∈ S, nGroup g : ℕ) : ℝ) := by
  intro βhat S
  rw [groupLassoDofEst_eq_trace_gram y hX hγ hw]
  let eBlock : S → (ActiveGroupIdx nGroup S → ℝ) := fun g idx ↦
    if h : idx.1 = g then βhat ⟨g.1, h ▸ idx.2⟩ else 0
  have heBlock_li : LinearIndependent ℝ eBlock := by
    rw [Fintype.linearIndependent_iff]; intro c hc g
    have hex_k : ∃ k : Fin (nGroup g.1), βhat ⟨g.1, k⟩ ≠ 0 := by
      by_contra hall; push Not at hall
      exact mem_groupActiveSet_iff.mp g.2 (funext fun k ↦ by simp [groupSlice_apply, hall])
    obtain ⟨k, hk⟩ := hex_k
    have hval := congrFun hc ⟨g, k⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, eBlock] at hval
    rw [Finset.sum_eq_single g] at hval
    · simp only [↓reduceDIte] at hval; exact (mul_eq_zero.mp hval).resolve_right hk
    · intro g' _ hg'; simp [hg'.symm]
    · intro hg'; exact absurd (Finset.mem_univ g) hg'
  have hb := trace_gram_resolvent_bounds (posDef_gramMatrix_groupActiveDesign hX S)
    (posSemidef_groupPiMatrix (fun g _ ↦ hw g) (fun g hg ↦ mem_groupActiveSet_iff.mp hg))
    hγ heBlock_li (fun g ↦ groupPiMatrix_mulVec_single_block g (mem_groupActiveSet_iff.mp g.2))
  exact ⟨by simpa only [Fintype.card_coe] using hb.1,
    hb.2.trans_eq (by exact_mod_cast card_activeGroupIdx_eq_sum S)⟩

/-- **Corollary 4 (Active-Variable Specialization)**: when every active group has no zero
individual coordinates, `∑_{g ∈ S} n_g = (groupActiveVars βhat).card` and
`|S| ≤ groupLassoDofEst X γ w y ≤ |𝒜_p|`. -/
theorem coro_bounds_df_glasso_activeVars {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (y : Fin n → ℝ) {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g)
    (hno_zero : ∀ g ∈ groupActiveSet (groupLassoEst X y γ w), ∀ k : Fin (nGroup g),
      groupLassoEst X y γ w ⟨g, k⟩ ≠ 0) :
    let βhat := groupLassoEst X y γ w
    let S := groupActiveSet βhat
    (∑ g ∈ S, nGroup g) = (groupActiveVars βhat).card ∧
      (S.card : ℝ) ≤ groupLassoDofEst X γ w y ∧
      groupLassoDofEst X γ w y ≤ ((groupActiveVars βhat).card : ℝ) := by
  intro βhat S
  have hcard := (card_groupActiveVars_eq_sum_of_no_zero hno_zero).symm
  have hb := coro_bounds_df_glasso y hX hγ hw
  exact ⟨hcard, hb.1, hb.2.trans_eq (by exact_mod_cast hcard)⟩

/-- **Corollary 4 (Empty Active-Set Boundary)**: if there are no active groups (`S = ∅`), then
`groupLassoDofEst X γ w y = 0` and `(groupActiveVars βhat).card = 0`. -/
theorem coro_bounds_df_glasso_empty {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (y : Fin n → ℝ)
    (γ : ℝ) (w : Fin G → ℝ) (hempty : groupActiveSet (groupLassoEst X y γ w) = ∅) :
    groupLassoDofEst X γ w y = 0 ∧ (groupActiveVars (groupLassoEst X y γ w)).card = 0 := by
  refine ⟨?_, Finset.card_eq_zero.mpr
    (Finset.eq_empty_iff_forall_notMem.mpr fun ⟨g, k⟩ hmem ↦ ?_)⟩
  · rw [groupLassoDofEst_apply, hempty,
      show groupHatMatrix X (∅ : Finset (Fin G)) = 0 by
        rw [groupHatMatrix_def]; ext i j; simp [Matrix.mul_apply],
      Matrix.mul_zero, Matrix.trace_zero]
  · have hne := mem_groupActiveVars_iff.mp hmem
    have hg : g ∈ groupActiveSet (groupLassoEst X y γ w) :=
      mem_groupActiveSet_iff.mpr fun h0 ↦ hne (by simpa [groupSlice_apply] using congrFun h0 k)
    rw [hempty] at hg; exact Finset.notMem_empty g hg

/-- **Corollary 4 (Unpenalized `γ = 0` Boundary)**: under full column rank, at `γ = 0`,
`groupLassoEst X y 0 w = multipleOlsEstimate X y` and `groupLassoDofEst X 0 w y` equals the total
dimension of OLS-nonzero groups. -/
theorem coro_bounds_df_glasso_zero_gamma {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (y : Fin n → ℝ) (w : Fin G → ℝ) (hX : Function.Injective X.mulVec) :
    groupLassoEst X y 0 w = multipleOlsEstimate X y ∧
      groupLassoDofEst X 0 w y =
        ((∑ g ∈ groupActiveSet (multipleOlsEstimate X y), nGroup g : ℕ) : ℝ) := by
  have hest := groupLassoEst_zero_gamma y w hX
  refine ⟨hest, ?_⟩
  rw [groupLassoDofEst_apply, hest, zero_smul, add_zero, inv_one, Matrix.one_mul,
    groupHatMatrix_def]
  set S := groupActiveSet (multipleOlsEstimate X y)
  set X_S := groupActiveDesign X S
  rw [Matrix.trace_mul_comm (X_S * (gramMatrix X_S)⁻¹) X_Sᵀ, ← Matrix.mul_assoc,
    ← gramMatrix_def, Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix_groupActiveDesign hX S),
    Matrix.trace_one, card_activeGroupIdx_eq_sum S]

/-- **Corollary 4 (Unpenalized `γ = 0` Full-Support Limit)**: when every group of
`multipleOlsEstimate X y` is nonzero under full column rank, `groupLassoDofEst X 0 w y = p`
(`Fintype.card (GroupIdx nGroup)`). -/
theorem coro_bounds_df_glasso_zero_gamma_full {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (y : Fin n → ℝ) (w : Fin G → ℝ) (hX : Function.Injective X.mulVec)
    (hfull : ∀ g : Fin G, groupSlice (multipleOlsEstimate X y) g ≠ 0) :
    groupLassoDofEst X 0 w y = (Fintype.card (GroupIdx nGroup) : ℝ) := by
  rw [(coro_bounds_df_glasso_zero_gamma y w hX).2,
    show groupActiveSet (multipleOlsEstimate X y) = Finset.univ by
      ext g; simp [mem_groupActiveSet_iff, hfull g]]
  have hcard : Fintype.card (GroupIdx nGroup) = ∑ g : Fin G, nGroup g := by
    rw [Fintype.card_sigma]; simp
  exact_mod_cast hcard.symm

/-- **Corollary 4 (Continuity in `γ` on Non-Transition Intervals)**
(`\label{coro:bounds_df_glasso}`, `secs/2_theory.tex:133`): at any `γ₀ > 0` satisfying
`IsRegularGroupLasso X y γ₀ w` under full column rank and `w ≥ 0`, `γ ↦ groupLassoDofEst X γ w y`
is continuous at `γ₀`. -/
theorem coro_continuousAt_df_glasso_gamma {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (y : Fin n → ℝ) {γ₀ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ₀ : 0 < γ₀)
    (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w) :
    ContinuousAt (fun γ ↦ groupLassoDofEst X γ w y) γ₀ := by
  set β₀ := groupLassoEst X y γ₀ w
  set S := groupActiveSet β₀
  have hev_S := eventually_groupActiveSet_eq_gamma_of_isRegular hX hγ₀ hw hreg
  have hcont_β := continuousAt_groupLassoEst_gamma y hX hγ₀ hw
  have hcont_Pi : ContinuousAt (fun γ : ℝ ↦ groupPiMatrix w (groupLassoEst X y γ w) S) γ₀ := by
    refine continuousAt_pi.mpr fun ⟨g₁, k₁⟩ ↦ continuousAt_pi.mpr fun ⟨g₂, k₂⟩ ↦ ?_
    by_cases hgg : g₁ = g₂
    · subst hgg; simp_rw [groupPiMatrix_apply_same, groupPiBlock_apply]
      have hr_ne : vecNorm (groupSlice β₀ g₁.1) ≠ 0 :=
        (vecNorm_pos_iff.mpr (mem_groupActiveSet_iff.mp g₁.2)).ne'
      have hcont_r :
          ContinuousAt (fun γ : ℝ ↦ vecNorm (groupSlice (groupLassoEst X y γ w) g₁.1)) γ₀ := by
        simp_rw [vecNorm_eq_sqrt_sum_sq, groupSlice_apply]
        exact Real.continuous_sqrt.continuousAt.comp
          (continuousAt_finset_sum_aux Finset.univ fun k _ ↦
            ((continuous_apply (⟨g₁.1, k⟩ : GroupIdx nGroup)).continuousAt.comp hcont_β).pow 2)
      have hcoord (k : Fin (nGroup g₁.1)) :
          ContinuousAt (fun γ : ℝ ↦ groupSlice (groupLassoEst X y γ w) g₁.1 k) γ₀ := by
        simp only [groupSlice_apply]
        exact (continuous_apply (⟨g₁.1, k⟩ : GroupIdx nGroup)).continuousAt.comp hcont_β
      exact continuousAt_const.mul
        (((continuousAt_const.div hcont_r hr_ne).mul continuousAt_const).sub
          ((continuousAt_const.div (hcont_r.pow 3) (pow_ne_zero 3 hr_ne)).mul
            ((hcoord k₁).mul (hcoord k₂))))
    · simp_rw [groupPiMatrix_apply_of_ne w _ S hgg]; exact continuousAt_const
  let M_S := groupActiveDesign X S * (gramMatrix (groupActiveDesign X S))⁻¹
  let B_fixed : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun γ ↦ groupShrinkMatrix X w (groupLassoEst X y γ w) S
  have hcont_B : ContinuousAt B_fixed γ₀ :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ by
      rw [show (fun γ : ℝ ↦ B_fixed γ i j) =
          fun γ ↦ ∑ a : ActiveGroupIdx nGroup S, ∑ b : ActiveGroupIdx nGroup S,
            M_S i a * groupPiMatrix w (groupLassoEst X y γ w) S a b * M_Sᵀ b j by
        ext γ; simp only [B_fixed, groupShrinkMatrix_def, M_S, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]]
      exact continuousAt_finset_sum_aux Finset.univ fun a _ ↦
        continuousAt_finset_sum_aux Finset.univ fun b _ ↦
          (continuousAt_const.mul (continuousAt_pi.mp (continuousAt_pi.mp hcont_Pi a) b)).mul
            continuousAt_const
  let M_mat : ℝ → Matrix (Fin n) (Fin n) ℝ := fun γ ↦ 1 + γ • B_fixed γ
  have hPD_M₀ : (M_mat γ₀).PosDef := by
    simpa [M_mat, B_fixed, groupShrinkMatrix_def] using
      posDef_one_add_smul_proj_perturbation (groupActiveDesign X S)
        (posSemidef_groupPiMatrix (fun g _ ↦ hw g) (fun g hg ↦ mem_groupActiveSet_iff.mp hg))
        hγ₀.le
  have hcont_Minv : ContinuousAt (fun γ : ℝ ↦ (M_mat γ)⁻¹) γ₀ :=
    (continuousAt_const.add (continuousAt_id.smul hcont_B)).matrix_inv
      (isUnit_iff_ne_zero.mp (isUnit_iff_isUnit_det _ |>.mp hPD_M₀.isUnit))
  let fFixed : ℝ → ℝ := fun γ ↦ ((M_mat γ)⁻¹ * groupHatMatrix X S).trace
  have hcont_fixed : ContinuousAt fFixed γ₀ := by
    rw [show fFixed = fun γ ↦ ∑ i : Fin n, ∑ k : Fin n,
        (M_mat γ)⁻¹ i k * groupHatMatrix X S k i by
      ext γ; simp [fFixed, Matrix.trace, Matrix.mul_apply]]
    exact continuousAt_finset_sum_aux Finset.univ fun i _ ↦
      continuousAt_finset_sum_aux Finset.univ fun k _ ↦
        (continuousAt_pi.mp (continuousAt_pi.mp hcont_Minv i) k).mul continuousAt_const
  exact hcont_fixed.congr (hev_S.mono fun γ hS_eq ↦ by
    dsimp only [fFixed, M_mat, B_fixed, S, β₀]; rw [groupLassoDofEst_apply, hS_eq])

/-- **Corollary 4 Genuine-Carrier Counterexample**: on `n = 3`, `G = 1`, `nGroup = ![2]`
(`p = 2 < 3`), orthonormal design `X`, `w = ![1]`, and `y = ![2, 0, 0]`, group `0` is active with
a single nonzero coordinate (`groupLassoEst X y 1 w = fun idx ↦ if idx.2.1 = 0 then 1 else 0`), so
`(groupActiveVars βhat).card = 1` whereas `groupLassoDofEst X 1 w y = 3 / 2 > 1` (and at `γ = 0`,
`groupLassoDofEst X 0 w y = 2 ≠ 1 = (groupActiveVars (groupLassoEst X y 0 w)).card`). -/
theorem coro4_active_vars_bound_counterexample :
    let nGroup : Fin 1 → ℕ := ![2]
    let X : Matrix (Fin 3) (GroupIdx nGroup) ℝ :=
      Matrix.of fun i idx ↦ if i.1 = idx.2.1 then 1 else 0
    let w : Fin 1 → ℝ := ![1]; let y : Fin 3 → ℝ := ![2, 0, 0]
    gramMatrix X = 1 ∧ Function.Injective X.mulVec ∧ IsRegularGroupLasso X y 1 w ∧
      (∀ idx : GroupIdx nGroup, groupLassoEst X y 1 w idx = if idx.2.1 = 0 then 1 else 0) ∧
      (groupActiveSet (groupLassoEst X y 1 w)).card = 1 ∧
      (groupActiveVars (groupLassoEst X y 1 w)).card = 1 ∧
      (∑ g ∈ groupActiveSet (groupLassoEst X y 1 w), nGroup g) = 2 ∧
      groupLassoDofEst X 1 w y = 3 / 2 ∧
      ((groupActiveVars (groupLassoEst X y 1 w)).card : ℝ) < groupLassoDofEst X 1 w y ∧
      (groupLassoDofEst X 0 w y = 2 ∧ (groupActiveVars (groupLassoEst X y 0 w)).card = 1) := by
  intro nGroup X w y
  have hortho : gramMatrix X = 1 := by
    ext ⟨g₁, ⟨k₁, hk₁⟩⟩ ⟨g₂, ⟨k₂, hk₂⟩⟩
    obtain rfl := Subsingleton.elim g₁ 0; obtain rfl := Subsingleton.elim g₂ 0
    change k₁ < 2 at hk₁; change k₂ < 2 at hk₂
    by_cases hk : k₁ = k₂
    · subst hk; interval_cases k₁ <;> simp [gramMatrix_apply, X, Fin.sum_univ_three]
    · have hne : (⟨k₁, hk₁⟩ : Fin (nGroup 0)) ≠ ⟨k₂, hk₂⟩ := fun h ↦ hk (congrArg Fin.val h)
      interval_cases k₁ <;> interval_cases k₂ <;>
        simp [gramMatrix_apply, X, Fin.sum_univ_three, hne]
  have hX : Function.Injective X.mulVec := injective_of_gramMatrix_eq_one hortho
  have hw : ∀ g : Fin 1, 0 ≤ w g := fun g ↦ by rw [Subsingleton.elim g 0]; norm_num [w]
  let k₀ : Fin (nGroup 0) := ⟨0, by decide⟩
  let βc (c : ℝ) : GroupIdx nGroup → ℝ := fun idx ↦ if idx.2.1 = 0 then c else 0
  have hslice_ne {c : ℝ} (hc : c ≠ 0) : groupSlice (βc c) 0 ≠ 0 := fun h0 ↦
    hc (by simpa [βc, k₀, groupSlice_apply] using congrFun h0 k₀)
  have hXβ (c : ℝ) : X *ᵥ βc c = ![c, 0, 0] := by
    ext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_one]
    change (∑ x : Fin 2, X i ⟨0, x⟩ * βc c ⟨0, x⟩) = ![c, 0, 0] i
    rw [Fin.sum_univ_two]; fin_cases i <;> norm_num [X, βc]
  have hvars_c {c : ℝ} (hc : c ≠ 0) : groupActiveVars (βc c) = {⟨0, k₀⟩} := by
    ext ⟨g, ⟨kv, hkv⟩⟩; obtain rfl := Subsingleton.elim g 0; change kv < 2 at hkv
    interval_cases kv
    · simp [mem_groupActiveVars_iff, βc, k₀, hc]
    · have hne : (⟨1, hkv⟩ : Fin (nGroup 0)) ≠ k₀ := fun h ↦ by cases congrArg Fin.val h
      simp [mem_groupActiveVars_iff, βc, hne]
  have hnorm_β₁ : vecNorm (groupSlice (βc 1) 0) = 1 :=
    (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by
      rw [vecNorm_sq]; simp only [groupSlice_apply]
      change (∑ k : Fin 2, (if k.1 = 0 then (1 : ℝ) else 0) ^ 2) = 1 ^ 2
      rw [Fin.sum_univ_two]; norm_num)
  have hXt_res : groupSlice (Xᵀ *ᵥ (y - X *ᵥ βc 1)) 0 = groupSlice (βc 1) 0 := by
    ext ⟨kv, hkv⟩; rw [groupSlice_apply, groupSlice_apply]; change kv < 2 at hkv
    rw [hXβ 1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    interval_cases kv <;> norm_num [X, y, βc]
  have hest : groupLassoEst X y 1 w = βc 1 := by
    symm; rw [eq_groupLassoEst_iff_kkt hX zero_le_one hw, isGroupLassoKKT_iff]
    refine ⟨fun g _ ↦ ?_, fun g hg0 ↦ absurd (Subsingleton.elim g 0 ▸ hg0) (hslice_ne one_ne_zero)⟩
    obtain rfl := Subsingleton.elim g 0; rw [hXt_res, hnorm_β₁]; ext k; norm_num [w]
  have hreg : IsRegularGroupLasso X y 1 w := by
    rw [isRegularGroupLasso_iff, hest]; intro g hg0
    exact absurd (Subsingleton.elim g 0 ▸ hg0) (hslice_ne one_ne_zero)
  have hS_eq : groupActiveSet (groupLassoEst X y 1 w) = {0} := by
    rw [hest]; ext g; rw [Subsingleton.elim g 0]
    simp [mem_groupActiveSet_iff, hslice_ne one_ne_zero]
  have hvars_eq := hest ▸ hvars_c one_ne_zero
  have hdof : groupLassoDofEst X 1 w y = 3 / 2 := by
    rw [groupLassoDofEst_eq_trace_gram y hX zero_le_one hw,
      gramMatrix_groupActiveDesign_of_orthonormal hortho, Matrix.mul_one,
      trace_one_add_smul_groupPiMatrix_inv zero_le_one (fun g _ ↦ hw g)
        (fun g hg ↦ mem_groupActiveSet_iff.mp hg), hS_eq, hest]
    simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton, hnorm_β₁]
    norm_num [nGroup, w]
  have hest₀ : groupLassoEst X y 0 w = βc 2 := by
    symm; rw [eq_groupLassoEst_iff_kkt hX le_rfl hw, isGroupLassoKKT_iff]
    refine ⟨fun _ _ ↦ by ext k; simp [hXβ 2, y, groupSlice_apply], fun g _ ↦ ?_⟩
    rw [hXβ 2, show y - ![2, 0, 0] = 0 from sub_self y, Matrix.mulVec_zero, zero_mul,
      show groupSlice (0 : GroupIdx nGroup → ℝ) g = 0 by ext k; simp [groupSlice_apply],
      vecNorm_zero]
  have hS₀ : groupActiveSet (multipleOlsEstimate X y) = {0} := by
    rw [← (coro_bounds_df_glasso_zero_gamma y w hX).1, hest₀]; ext g; rw [Subsingleton.elim g 0]
    simp [mem_groupActiveSet_iff, hslice_ne (by norm_num : (2 : ℝ) ≠ 0)]
  have hdof₀ : groupLassoDofEst X 0 w y = 2 := by
    rw [(coro_bounds_df_glasso_zero_gamma y w hX).2, hS₀, Finset.sum_singleton]; norm_num [nGroup]
  have hvars₀ := hest₀ ▸ hvars_c (by norm_num : (2 : ℝ) ≠ 0)
  exact ⟨hortho, hX, hreg, fun idx ↦ by rw [hest], by rw [hS_eq]; rfl, by rw [hvars_eq]; rfl,
    by rw [hS_eq]; norm_num [nGroup], hdof, by rw [hvars_eq, hdof]; norm_num, hdof₀,
    by rw [hvars₀]; rfl⟩

/-- **Corollary 4 `γ = 0` Partial-Support Counterexample**: on `n = 3`, `G = 2`, `nGroup = ![1, 1]`
(`p = 2 < 3`), orthonormal `X`, `w = ![1, 1]`, and `y = ![2, 0, 0]`, group `1` of
`multipleOlsEstimate X y` vanishes (`βLS = ![2, 0]`), so `groupLassoDofEst X 0 w y = 1 < 2 = p`. -/
theorem coro4_zero_gamma_lt_p_counterexample :
    let nGroup : Fin 2 → ℕ := ![1, 1]
    let X : Matrix (Fin 3) (GroupIdx nGroup) ℝ :=
      Matrix.of fun i idx ↦ if i.1 = idx.1.1 then 1 else 0
    let w : Fin 2 → ℝ := ![1, 1]; let y : Fin 3 → ℝ := ![2, 0, 0]
    gramMatrix X = 1 ∧ Function.Injective X.mulVec ∧
      (∀ idx : GroupIdx nGroup, multipleOlsEstimate X y idx = if idx.1.1 = 0 then 2 else 0) ∧
      groupActiveSet (multipleOlsEstimate X y) = {0} ∧ Fintype.card (GroupIdx nGroup) = 2 ∧
      groupLassoDofEst X 0 w y = 1 ∧
      groupLassoDofEst X 0 w y < (Fintype.card (GroupIdx nGroup) : ℝ) := by
  intro nGroup X w y
  have hk_zero : ∀ {g : Fin 2} (k : Fin (nGroup g)), k.1 = 0 := fun {g} k ↦ by
    fin_cases g <;> exact Nat.lt_one_iff.mp k.2
  have hortho : gramMatrix X = 1 := by
    ext ⟨g₁, k₁⟩ ⟨g₂, k₂⟩; rw [gramMatrix_apply, Matrix.one_apply]
    by_cases hg : g₁ = g₂
    · subst hg; have hk : k₁ = k₂ := Fin.ext ((hk_zero k₁).trans (hk_zero k₂).symm); subst hk
      fin_cases g₁ <;> simp [X, Fin.sum_univ_three]
    · have hne : (⟨g₁, k₁⟩ : GroupIdx nGroup) ≠ ⟨g₂, k₂⟩ := fun h ↦ hg (congrArg Sigma.fst h)
      fin_cases g₁ <;> fin_cases g₂ <;> simp_all [X, Fin.sum_univ_three]
  have hX := injective_of_gramMatrix_eq_one hortho
  have hLS : multipleOlsEstimate X y = fun idx ↦ if idx.1.1 = 0 then 2 else 0 := by
    rw [multipleOlsEstimate_def, hortho, inv_one, Matrix.one_mulVec]; ext ⟨g, k⟩
    fin_cases g <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, X, y]
  have hS : groupActiveSet (multipleOlsEstimate X y) = {0} := by
    ext g; rw [mem_groupActiveSet_iff, Finset.mem_singleton]
    rcases (by fin_cases g <;> simp : g = 0 ∨ g = 1) with rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ h0 ↦ by
        have := congrFun h0 ⟨0, by decide⟩; norm_num [groupSlice_apply, hLS] at this⟩
    · exact ⟨fun hne ↦ absurd (funext fun k ↦ by simp [groupSlice_apply, hLS]) hne,
        fun h10 ↦ absurd h10 (by decide)⟩
  have hcard : Fintype.card (GroupIdx nGroup) = 2 := by rw [Fintype.card_sigma]; decide
  have hdof : groupLassoDofEst X 0 w y = 1 := by
    rw [(coro_bounds_df_glasso_zero_gamma y w hX).2, hS, Finset.sum_singleton]; norm_num [nGroup]
  exact ⟨hortho, hX, fun idx ↦ by rw [hLS], hS, hcard, hdof, by rw [hdof, hcard]; norm_num⟩

end Corollary4

/-! ### 4. Appendix B Corollaries 11 and 12: Orthonormal & Singleton-Group Expressions -/

section Corollaries11And12

variable {n G : ℕ} {nGroup : Fin G → ℕ}

/-- **Corollary 11 (Orthonormal Closed-Form Additive Expression)**
(`\label{coro:similarexpressions}`, `secs/6_appendix_B.tex:58-75`): under `gramMatrix X = 1`,
`0 ≤ γ`, and `w ≥ 0`, `groupLassoDofEst X γ w y` equals
`|S| + ∑_{g ∈ S} (n_g - 1) / (1 + γ (w_g / ‖β̂_g‖₂))`. -/
theorem coro_similarexpressions_add {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (y : Fin n → ℝ)
    {γ : ℝ} {w : Fin G → ℝ} (hortho : gramMatrix X = 1) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) :
    let βhat := groupLassoEst X y γ w
    let S := groupActiveSet βhat
    groupLassoDofEst X γ w y = (S.card : ℝ) +
      ∑ g ∈ S, ((nGroup g : ℝ) - 1) / (1 + γ * (w g / vecNorm (groupSlice βhat g))) := by
  intro βhat S
  rw [groupLassoDofEst_eq_trace_gram y (injective_of_gramMatrix_eq_one hortho) hγ hw,
    gramMatrix_groupActiveDesign_of_orthonormal hortho S, Matrix.mul_one]
  exact trace_one_add_smul_groupPiMatrix_inv hγ (fun g _ ↦ hw g)
    (fun g hg ↦ mem_groupActiveSet_iff.mp hg)

/-- **Corollary 11 (Orthonormal Closed-Form Subtractive Expression)**
(`\label{coro:similarexpressions}`, `secs/6_appendix_B.tex:64,77-81`): under `gramMatrix X = 1`,
`0 ≤ γ`, and `w ≥ 0`, `groupLassoDofEst X γ w y` equals
`(∑_{g ∈ S} n_g) - ∑_{g ∈ S} (n_g - 1) ((γ w_g / ‖β̂_g‖₂) / (1 + γ w_g / ‖β̂_g‖₂))`. -/
theorem coro_similarexpressions_sub {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (y : Fin n → ℝ)
    {γ : ℝ} {w : Fin G → ℝ} (hortho : gramMatrix X = 1) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) :
    let βhat := groupLassoEst X y γ w; let S := groupActiveSet βhat
    groupLassoDofEst X γ w y = (∑ g ∈ S, (nGroup g : ℝ)) -
      ∑ g ∈ S, ((nGroup g : ℝ) - 1) * ((γ * w g / vecNorm (groupSlice βhat g)) /
        (1 + γ * w g / vecNorm (groupSlice βhat g))) := by
  intro βhat S
  rw [coro_similarexpressions_add y hortho hγ hw, show (S.card : ℝ) = ∑ _ ∈ S, (1 : ℝ) by simp,
    ← Finset.sum_add_distrib, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  set α : ℝ := γ * w g / vecNorm (groupSlice βhat g)
  have hr_pos : 0 < vecNorm (groupSlice βhat g) :=
    vecNorm_pos_iff.mpr (mem_groupActiveSet_iff.mp hg)
  have hden_ne : 1 + α ≠ 0 := by linarith [div_nonneg (mul_nonneg hγ (hw g)) hr_pos.le]
  rw [show γ * (w g / vecNorm (groupSlice βhat g)) = α from (mul_div_assoc _ _ _).symm]
  field_simp [hden_ne]; ring

/-- **Corollary 11 (Active-Variable Subtractive Specialization)**: when active groups contain no
zero individual coordinates, `(∑_{g ∈ S} n_g)` coincides with `(groupActiveVars βhat).card`. -/
theorem coro_similarexpressions_activeVars {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (y : Fin n → ℝ) {γ : ℝ} {w : Fin G → ℝ} (hortho : gramMatrix X = 1) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g)
    (hno_zero : ∀ g ∈ groupActiveSet (groupLassoEst X y γ w), ∀ k : Fin (nGroup g),
      groupLassoEst X y γ w ⟨g, k⟩ ≠ 0) :
    let βhat := groupLassoEst X y γ w; let S := groupActiveSet βhat
    groupLassoDofEst X γ w y = ((groupActiveVars βhat).card : ℝ) -
      ∑ g ∈ S, ((nGroup g : ℝ) - 1) * ((γ * w g / vecNorm (groupSlice βhat g)) /
        (1 + γ * w g / vecNorm (groupSlice βhat g))) := by
  intro βhat S; rw [coro_similarexpressions_sub y hortho hγ hw,
    show ((groupActiveVars βhat).card : ℝ) = ∑ g ∈ S, (nGroup g : ℝ) from by
      exact_mod_cast card_groupActiveVars_eq_sum_of_no_zero hno_zero]

/-- **Corollary 12 (Singleton-Group Reduction to Lasso Active-Set Size)** (`\label{coro:group1}`,
`secs/6_appendix_B.tex:88-94`): when every group has size `nGroup g = 1` under full column rank,
`groupPiMatrix` and `groupShrinkMatrix` vanish identically and `groupLassoDofEst X γ w y` equals
`|S| = |𝒜_p|`. -/
theorem coro_group1 {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin G → ℝ) (hX : Function.Injective X.mulVec) (h1 : ∀ g : Fin G, nGroup g = 1) :
    let βhat := groupLassoEst X y γ w; let S := groupActiveSet βhat
    groupPiMatrix w βhat S = 0 ∧ groupShrinkMatrix X w βhat S = 0 ∧
      groupLassoDofEst X γ w y = (S.card : ℝ) ∧
      groupLassoDofEst X γ w y = ((groupActiveVars βhat).card : ℝ) := by
  intro βhat S
  have hPi0 : groupPiMatrix w βhat S = 0 := Matrix.ext fun ⟨g₁, k₁⟩ ⟨g₂, k₂⟩ ↦ by
    by_cases hgg : g₁ = g₂
    · subst hgg; have hk : k₁ = k₂ := by have := h1 g₁.1; omega
      subst hk; rw [groupPiMatrix_apply_same, Matrix.zero_apply]
      let eFin : Fin (nGroup g₁.1) ≃ Fin 1 := finCongr (h1 g₁.1)
      have h0 := congrFun (congrFun
        (groupPiBlock_fin_one (w g₁.1) (groupSlice βhat g₁.1 ∘ eFin.symm)) (eFin k₁)) (eFin k₁)
      rw [groupPiBlock_apply, Matrix.zero_apply] at h0; rw [groupPiBlock_apply]
      have hnorm : vecNorm (groupSlice βhat g₁.1 ∘ eFin.symm) = vecNorm (groupSlice βhat g₁.1) :=
        (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp (by
          rw [vecNorm_sq, vecNorm_sq]
          exact eFin.symm.sum_comp (fun k ↦ groupSlice βhat g₁.1 k ^ 2))
      rw [hnorm] at h0
      simpa only [↓reduceIte, Function.comp_apply, Equiv.symm_apply_apply] using h0
    · rw [groupPiMatrix_apply_of_ne w βhat S hgg, Matrix.zero_apply]
  have hB0 : groupShrinkMatrix X w βhat S = 0 := by
    rw [groupShrinkMatrix_def, hPi0, Matrix.mul_zero, Matrix.zero_mul]
  have htr_hat : (groupHatMatrix X S).trace = (S.card : ℝ) := by
    set X_S := groupActiveDesign X S
    rw [groupHatMatrix_def, Matrix.trace_mul_comm (X_S * (gramMatrix X_S)⁻¹) X_Sᵀ,
      ← Matrix.mul_assoc, ← gramMatrix_def,
      Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix_groupActiveDesign hX S),
      Matrix.trace_one, card_activeGroupIdx_eq_sum S]; simp [h1]
  have hdof_S : groupLassoDofEst X γ w y = (S.card : ℝ) := by
    rw [groupLassoDofEst_apply]
    change (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X w βhat S)⁻¹ *
        groupHatMatrix X S).trace = _
    rw [hB0, smul_zero, add_zero, inv_one, Matrix.one_mul, htr_hat]
  have hvars_S : (groupActiveVars βhat).card = S.card := by
    have hno_zero : ∀ g ∈ S, ∀ k : Fin (nGroup g), βhat ⟨g, k⟩ ≠ 0 := fun g hg k hk0 ↦
      mem_groupActiveSet_iff.mp hg (funext fun k' ↦ by
        have hkk' : k' = k := by have := h1 g; omega
        rw [hkk', groupSlice_apply, hk0, Pi.zero_apply])
    simpa [h1, S] using card_groupActiveVars_eq_sum_of_no_zero hno_zero
  exact ⟨hPi0, hB0, hdof_S, hdof_S.trans (by exact_mod_cast hvars_S.symm)⟩

end Corollaries11And12

end Papers.arxiv_2511_21595
