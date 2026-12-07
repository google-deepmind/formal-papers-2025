module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Ye-Chao Liu, Sebastian Pokutta,
   "Convex semidefinite tensor optimization and quantum entanglement", arXiv:2511.05258,
   https://arxiv.org/abs/2511.05258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05258.IterativeRefinement

import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory

/-!
# Active-Set Pruning, Cardinality Bounds, and IR Non-Vacuity Witnesses

Formalization of the active-set cardinality analysis and non-vacuity witnesses for
`paperv2.tex` (`arXiv:2511.05258`, Section 3.2, `L793`,
`L801–806`):
- **Two-step non-vacuity witnesses**: unconditional witnesses `witness_isIRStepReal_two_steps` and
  `witness_isIRStepHerm_two_steps` for two consecutive `IsIRStepReal`/`IsIRStepHerm` iterations
  with distinct LADMM and cutting-plane iterates (`z'₁ ≠ z_mid`, `z'₂ ≠ z_next`), nonempty active
  sets, and strong duality.
- **Basic Carathéodory active-set pruning (`Prop L801–806`)**: `exists_basic_active_subset`,
  `card_union_realActiveRays_le`, `card_union_hermActiveRays_le` (`|P'_k| ≤ D + r ≤ 3D + 1 ≤
  4D + 2`), and the explicit `D = 1` counterexample
  `counterexample_nonbasic_active_set_exceeds_4D_plus_2` showing `|P_2| = 7 > 6` without basic
  pruning.

## Main declarations

- `Papers.arxiv_2511_05258.witness_isIRStepReal_two_steps`,
  `Papers.arxiv_2511_05258.witness_isIRStepHerm_two_steps`.
- `Papers.arxiv_2511_05258.exists_basic_active_subset`,
  `Papers.arxiv_2511_05258.card_le_finrank_of_linearIndependent_subset_cone`,
  `Papers.arxiv_2511_05258.card_union_realActiveRays_le`,
  `Papers.arxiv_2511_05258.card_union_hermActiveRays_le`,
  `Papers.arxiv_2511_05258.counterexample_nonbasic_active_set_exceeds_4D_plus_2`.

## Formalization notes

- `paperv2.tex` (`arXiv:2511.05258`, `L793`, `L801–806`): Step 8 retains
  `{p ∈ P''_k | λ''_p > 0}` without basic (Carathéodory) pruning, allowing non-basic optimal
  multipliers to accumulate arbitrarily many positive rays
  (`counterexample_nonbasic_active_set_exceeds_4D_plus_2`, `D = 1`, `|P_2| = 7 > 6`).
-/

public section

namespace Papers.arxiv_2511_05258

section OneDimHelpers

private lemma realId_one_smul_ray {c : ℝ} (hc : 0 < c) :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    c • realId d =
      realProdTensor (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 1) (Real.sqrt c)) := by
  intro d; ext σ τ
  have hσ : σ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (σ k)
  have hτ : τ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (τ k)
  subst hσ hτ
  simp [toMatrix_realProdTensor_apply, Real.mul_self_sqrt hc.le]

private lemma realId_one_ne_zero : realId (fun _ : Fin 1 ↦ 1) ≠ 0 := by
  intro h0
  have h := congrArg (fun M : RealTensorSpace (fun _ : Fin 1 ↦ 1) ↦
    M.toMatrix (fun _ ↦ 0) (fun _ ↦ 0)) h0
  simp [toMatrix_realId] at h

private lemma inner_realId_one_nonneg {z : RealTensorSpace (fun _ : Fin 1 ↦ 1)}
    (hz : z ∈ realPsdtCone (fun _ : Fin 1 ↦ 1)) :
    0 ≤ inner ℝ (realId (fun _ : Fin 1 ↦ 1)) z := by
  rw [inner_realId_left, Matrix.trace]
  exact Finset.sum_nonneg fun _ _ ↦ (realPsdtCone_le_psdCone _ hz).diag_nonneg

private lemma inner_realId_one_self :
    inner ℝ (realId (fun _ : Fin 1 ↦ 1)) (realId (fun _ : Fin 1 ↦ 1)) = 1 := by
  rw [inner_realId_left, toMatrix_realId, Matrix.trace_one, card_tensorIdx_eq, ambientDim_def]
  simp

private lemma realTensor_one_eq_smul (z : RealTensorSpace (fun _ : Fin 1 ↦ 1)) :
    z = (inner ℝ (realId (fun _ : Fin 1 ↦ 1)) z) • realId (fun _ : Fin 1 ↦ 1) := by
  ext σ τ
  have hσ : σ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (σ k)
  have hτ : τ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (τ k)
  subst hσ hτ
  rw [inner_realId_left, Matrix.trace]
  simp [toMatrix_realId]

private lemma hermId_one_smul_ray {c : ℝ} (hc : 0 < c) :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    c • hermId d =
      hermProdTensor (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 1) (Real.sqrt c : ℂ)) := by
  intro d; ext σ τ
  have hσ : σ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (σ k)
  have hτ : τ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (τ k)
  subst hσ hτ
  simp [toMatrix_hermProdTensor_apply, toMatrix_hermId, Complex.real_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]

private lemma hermId_one_ne_zero : hermId (fun _ : Fin 1 ↦ 1) ≠ 0 := by
  intro h0
  have h := congrArg (fun M : HermTensorSpace (fun _ : Fin 1 ↦ 1) ↦
    M.toMatrix (fun _ ↦ 0) (fun _ ↦ 0)) h0
  simp [toMatrix_hermId] at h

private lemma inner_hermId_one_nonneg {z : HermTensorSpace (fun _ : Fin 1 ↦ 1)}
    (hz : z ∈ hermPsdtCone (fun _ : Fin 1 ↦ 1)) :
    0 ≤ inner ℝ (hermId (fun _ : Fin 1 ↦ 1)) z := by
  rw [real_inner_comm]
  exact ProperCone.mem_innerDual.mp
    (hermPsdtCone_le_innerDual _ (hermId_mem_hermPsdtCone _)) hz

private lemma inner_hermId_one_self :
    inner ℝ (hermId (fun _ : Fin 1 ↦ 1)) (hermId (fun _ : Fin 1 ↦ 1)) = 1 := by
  rw [inner_hermId_left, toMatrix_hermId, Matrix.trace_one, card_tensorIdx_eq, ambientDim_def]
  simp

private lemma hermTensor_one_eq_smul (z : HermTensorSpace (fun _ : Fin 1 ↦ 1)) :
    z = (inner ℝ (hermId (fun _ : Fin 1 ↦ 1)) z) • hermId (fun _ : Fin 1 ↦ 1) := by
  ext σ τ
  have hσ : σ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (σ k)
  have hτ : τ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (τ k)
  subst hσ hτ
  have him : (z.toMatrix (fun _ ↦ 0) (fun _ ↦ 0)).im = 0 := by
    have hst : star (z.toMatrix (fun _ ↦ 0) (fun _ ↦ 0)) =
        z.toMatrix (fun _ ↦ 0) (fun _ ↦ 0) := by
      simpa using congrArg (fun M ↦ M (fun _ ↦ 0) (fun _ ↦ 0)) z.isHermitian_toMatrix.eq
    have hi := congrArg Complex.im hst
    simp only [RCLike.star_def, Complex.conj_im] at hi; linarith
  rw [inner_hermId_left, Matrix.trace]
  have h0 : (Finset.univ : Finset (TensorIdx (fun _ : Fin 1 ↦ 1))) = {fun _ ↦ 0} := by
    ext x; simp [funext_iff, Fin.eq_zero]
  simp only [h0, Finset.sum_singleton, Matrix.diag_apply, map_smul, Matrix.smul_apply,
    toMatrix_hermId, Matrix.one_apply_eq, Complex.real_smul, mul_one]
  exact Complex.ext rfl him

private lemma augLagrangian_unit_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : H} (he : inner ℝ e e = 1) (t s u : ℝ) :
    augLagrangian (fun z ↦ inner ℝ e z) (.id ℝ H) e 1 (t • e) (s • e) (u • e) =
      t + (t + 1 - s) * u + (1 / 2 : ℝ) * (t + 1 - s) ^ 2 := by
  have hnorm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he]
    nlinarith [norm_nonneg e]
  have hres : (t • e) + e - (s • e) = (t + 1 - s) • e := by
    rw [sub_smul, add_smul, one_smul]
  rw [augLagrangian_apply, ContinuousLinearMap.id_apply, hres, inner_smul_right, inner_smul_left,
    inner_smul_right, he, norm_smul, Real.norm_eq_abs, hnorm]
  simp only [mul_one, sq_abs, conj_trivial]

end OneDimHelpers

/-! ### 1. Two-step non-vacuity witnesses for `IsIRStepReal` and `IsIRStepHerm` -/

section IRStepWitnesses

private lemma isLADMMNextStep_oneD_step1 {H M : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : ProperCone ℝ H} {e : H} {Ψ : M → H} {x₁ : M}
    (he_mem : e ∈ K) (he_self : inner ℝ e e = 1) (h1d : ∀ w : H, w = (inner ℝ e w) • e)
    (hx₁ : Ψ x₁ = (3 : ℝ) • e) :
    IsLADMMNextStep (fun z ↦ inner ℝ e z) (K : Set H) id Ψ (.id ℝ H) e 1
      ((2 : ℝ) • e) 0 e x₁ (-e) := by
  rw [isLADMMNextStep_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isLADMMXStep_iff]; intro x
    have hlhs := augLagrangian_unit_eq he_self 2 3 0
    have hrhs := augLagrangian_unit_eq he_self 2 (inner ℝ e (Ψ x)) 0
    simp only [zero_smul] at hlhs hrhs
    rw [← h1d (Ψ x)] at hrhs
    rw [id_eq, id_eq, hx₁, hlhs, hrhs]
    linarith [sq_nonneg (inner ℝ e (Ψ x) - 3)]
  · rw [isLADMMZStep_iff]; refine ⟨he_mem, fun z _ ↦ ?_⟩
    have hlhs := augLagrangian_unit_eq he_self 1 3 0
    have hrhs := augLagrangian_unit_eq he_self (inner ℝ e z) 3 0
    simp only [one_smul, zero_smul] at hlhs hrhs
    rw [← h1d z] at hrhs
    rw [id_eq, hx₁, hlhs, hrhs]
    linarith [sq_nonneg (inner ℝ e z - 1)]
  · rw [isLADMMDualUpdate_iff, id_eq, hx₁, ContinuousLinearMap.id_apply]; module

private lemma isLADMMNextStep_oneD_step2 {H M : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : ProperCone ℝ H} {e : H} {Ψ : M → H} {x₀ : M}
    (he_mem : e ∈ K) (he_self : inner ℝ e e = 1) (h1d : ∀ w : H, w = (inner ℝ e w) • e)
    (hnn : ∀ w ∈ K, 0 ≤ inner ℝ e w) (hΨ_mem : ∀ x, Ψ x ∈ K) (hx₀ : Ψ x₀ = 0) :
    IsLADMMNextStep (fun z ↦ inner ℝ e z) (K : Set H) id Ψ (.id ℝ H) e 1
      0 ((-3 : ℝ) • e) e x₀ (-e) := by
  rw [isLADMMNextStep_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isLADMMXStep_iff]; intro x
    have hs : 0 ≤ inner ℝ e (Ψ x) := hnn _ (hΨ_mem x)
    have hlhs := augLagrangian_unit_eq he_self 0 0 (-3)
    have hrhs := augLagrangian_unit_eq he_self 0 (inner ℝ e (Ψ x)) (-3)
    simp only [zero_smul] at hlhs hrhs
    rw [← h1d (Ψ x)] at hrhs
    rw [id_eq, id_eq, hx₀, hlhs, hrhs]
    nlinarith
  · rw [isLADMMZStep_iff]; refine ⟨he_mem, fun z _ ↦ ?_⟩
    have hlhs := augLagrangian_unit_eq he_self 1 0 (-3)
    have hrhs := augLagrangian_unit_eq he_self (inner ℝ e z) 0 (-3)
    simp only [one_smul, zero_smul] at hlhs hrhs
    rw [← h1d z] at hrhs
    rw [id_eq, hx₀, hlhs, hrhs]
    linarith [sq_nonneg (inner ℝ e z - 1)]
  · rw [isLADMMDualUpdate_iff, id_eq, hx₀, ContinuousLinearMap.id_apply]; module

private lemma strongDuality_oneD {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : ProperCone ℝ H} {e : H} {𝒞 : Finset H}
    (he_mem : e ∈ K) (he_dual : K ≤ ProperCone.innerDual (K : Set H))
    (hnn : ∀ w ∈ K, 0 ≤ inner ℝ e w) (he𝒞 : e ∈ 𝒞)
    (h0_feas : (0 : H) ∈ (⟨K, K, .id ℝ H, e, e⟩ : ConicTensorProgram H H).dualRelaxedPrimalFeasible
      𝒞) :
    (⟨K, K, .id ℝ H, e, e⟩ : ConicTensorProgram H H).relaxedDualOptVal 𝒞 =
      (⟨K, K, .id ℝ H, e, e⟩ : ConicTensorProgram H H).dualRelaxedOptVal 𝒞 := by
  let P : ConicTensorProgram H H := ⟨K, K, .id ℝ H, e, e⟩
  have hdual0 : P.dualRelaxedOptVal 𝒞 = (0 : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [ConicTensorProgram.dualRelaxedOptVal_def]
      exact (sInf_le (Set.mem_image_of_mem _ h0_feas)).trans_eq (by simp)
    · rw [ConicTensorProgram.dualRelaxedOptVal_def, le_sInf_iff, Set.forall_mem_image]
      intro z' hz'; rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff] at hz'
      rw [EReal.coe_nonneg]; exact hnn z' hz'.1
  have hy0 : (0 : H) ∈ P.relaxedDualFeasible 𝒞 := by
    rw [ConicTensorProgram.mem_relaxedDualFeasible_iff]
    refine ⟨fun _ _ ↦ by simp, ?_⟩
    dsimp [P]; rw [map_zero, neg_zero, zero_add]; exact he_dual he_mem
  have hrel0 : P.relaxedDualOptVal 𝒞 = (0 : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [ConicTensorProgram.relaxedDualOptVal_def, sSup_le_iff, Set.forall_mem_image]
      intro yStar hyStar
      rw [ConicTensorProgram.mem_relaxedDualFeasible_iff] at hyStar
      have hge := hyStar.1 e he𝒞
      change (inner ℝ (-e) yStar : EReal) ≤ 0
      rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff, inner_neg_left,
        real_inner_comm]
      linarith
    · rw [ConicTensorProgram.relaxedDualOptVal_def]
      exact (by simp : (0 : EReal) = (inner ℝ (-P.offset) (0 : H) : EReal)) ▸
        le_sSup ⟨0, hy0, rfl⟩
  exact hrel0.trans hdual0.symm

/-- Unconditional two-step non-vacuity witness for `IsIRStepReal.dualRelaxedOptVal_le` and
`IsIRStepReal.relaxedDualOptVal_le_of_strongDuality` on `RealTensorSpace ![1]` with distinct
LADMM iterates `z'₁, z'₂ = realId ≠ 0 = z_mid, z_next`, nonempty active sets, and strong duality.
-/
theorem witness_isIRStepReal_two_steps :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let P : ConicTensorProgram (RealTensorSpace d) (RealTensorSpace d) :=
      ⟨realPsdtCone d, realPsdtCone d, .id ℝ _, realId d, realId d⟩
    let v : Fin 1 → ∀ k : Fin 1, EuclideanSpace ℝ (Fin (d k)) :=
      fun _ _ ↦ EuclideanSpace.single (0 : Fin 1) 1
    let x₁ : RealLiftSpace d 1 := realReconstructLift v (fun _ ↦ 3)
    let x₂ : RealLiftSpace d 1 := realReconstructLift v (fun _ ↦ 1)
    let P₁ : Finset (RealTensorSpace d) := {realId d}
    let P_mid : Finset (RealTensorSpace d) := {realId d}
    let P₂ : Finset (RealTensorSpace d) := {realId d}
    let z'₁ : RealTensorSpace d := realId d
    let z_mid : RealTensorSpace d := 0
    let z'₂ : RealTensorSpace d := realId d
    let z_next : RealTensorSpace d := 0
    (by classical
      exact
        let P'₁ : Finset (RealTensorSpace d) := {realId d, (3 : ℝ) • realId d}
        let P''₁ : Finset (RealTensorSpace d) := P'₁
        let lam''₁ : RealTensorSpace d → ℝ := fun p ↦ if p = realId d then 1 else 0
        IsIRStepReal P 1 P₁ ((2 : ℝ) • realId d) (fun _ ↦ 3) 0 x₁
            z'₁ x₁ (-(realId d)) P'₁ P''₁ lam''₁ z_mid P_mid ∧
          IsIRStepReal P 1 P_mid z_mid lam''₁ ((-3 : ℝ) • realId d) x₂
            z'₂ 0 (-(realId d)) P_mid P_mid lam''₁ z_next P₂ ∧
          z'₁ ≠ z_mid ∧ z'₂ ≠ z_next ∧
          P₁.Nonempty ∧ P_mid.Nonempty ∧ P₂.Nonempty ∧
          P.relaxedDualOptVal P''₁ = P.dualRelaxedOptVal P''₁) := by
  classical
  intro d P v x₁ x₂ P₁ P_mid P₂ z'₁ z_mid z'₂ z_next P'₁ P''₁ lam''₁
  have hv0 : realProdTensor (v 0) = realId d := by
    simpa [v, Real.sqrt_one] using (realId_one_smul_ray one_pos).symm
  have hx1_lift : realLiftMap d 1 x₁ = (3 : ℝ) • realId d := by
    rw [realLiftMap_realReconstructLift one_pos v (fun _ ↦ by norm_num), Fin.sum_univ_one, hv0]
  have hx2_lift : realLiftMap d 1 x₂ = realId d := by
    rw [realLiftMap_realReconstructLift one_pos v (fun _ ↦ by norm_num), Fin.sum_univ_one, hv0,
      one_smul]
  have hray1 : realLiftRays d 1 x₁ 0 = (3 : ℝ) • realId d := by
    have hsum := sum_realLiftRays_eq_realLiftMap d 1 x₁
    rw [Fin.sum_univ_one] at hsum; exact hsum.trans hx1_lift
  have hray0 : realLiftRays d 1 (0 : RealLiftSpace d 1) 0 = 0 := by
    rw [realLiftRays_apply]; exact realProdTensor_zero one_pos
  have hx0_lift : realLiftMap d 1 (0 : RealLiftSpace d 1) = 0 := by
    rw [← sum_realLiftRays_eq_realLiftMap, Fin.sum_univ_one]; exact hray0
  have hne3 : (3 : ℝ) • realId d ≠ realId d := by
    intro h
    have h31 : (3 : ℝ) = 1 :=
      smul_left_injective ℝ realId_one_ne_zero (h.trans (one_smul ℝ _).symm)
    norm_num at h31
  have hsum_P''₁ : ∑ p ∈ P''₁, lam''₁ p • p = realId d := by
    have hne' : realId d ≠ (3 : ℝ) • realId d := hne3.symm
    simp [P''₁, P'₁, Finset.sum_pair hne', lam''₁, hne3]
  have hstep1 : IsIRStepReal P 1 P₁ ((2 : ℝ) • realId d) (fun _ ↦ 3) 0 x₁
      z'₁ x₁ (-(realId d)) P'₁ P''₁ lam''₁ z_mid P_mid := by
    rw [isIRStepReal_iff]
    refine ⟨fun _ _ ↦ by norm_num,
      ⟨v, fun _ ↦ 3, fun _ ↦ by norm_num, rfl, by simp [P₁, hx1_lift]⟩,
      isLADMMNextStep_oneD_step1 (realId_mem_realPsdtCone d) inner_realId_one_self
        realTensor_one_eq_smul hx1_lift,
      fun p ↦ ?_, Finset.Subset.refl _, (realPsdtCone d).zero_mem,
      fun p _ ↦ by dsimp [lam''₁]; split_ifs <;> norm_num,
      by simp [P, z_mid, hsum_P''₁],
      fun z' hz' ↦ by
        rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff] at hz'
        simp only [P, z_mid, inner_zero_right]; exact inner_realId_one_nonneg hz'.1,
      fun p ↦ ?_⟩
    · simp only [P'₁, P₁, Finset.mem_insert, Finset.mem_singleton, mem_realActiveRays_iff]
      refine or_congr_right ⟨fun hp ↦ hp ▸ ⟨smul_ne_zero (by norm_num) realId_one_ne_zero, 0,
        hray1⟩, fun ⟨_, i, hi⟩ ↦ by rw [Fin.eq_zero i, hray1] at hi; exact hi.symm⟩
    · simp only [P_mid, P''₁, P'₁, Finset.mem_insert, Finset.mem_singleton, lam''₁]
      constructor
      · intro hp; subst hp; simp
      · rintro ⟨rfl | rfl, hpos⟩
        · rfl
        · simp [hne3] at hpos
  have hstep2 : IsIRStepReal P 1 P_mid z_mid lam''₁ ((-3 : ℝ) • realId d) x₂
      z'₂ 0 (-(realId d)) P_mid P_mid lam''₁ z_next P₂ := by
    rw [isIRStepReal_iff]
    refine ⟨fun p _ ↦ by dsimp [lam''₁]; split_ifs <;> norm_num,
      ⟨v, fun _ ↦ 1, fun _ ↦ by norm_num, rfl, by simp [P_mid, lam''₁, hx2_lift]⟩,
      isLADMMNextStep_oneD_step2 (realId_mem_realPsdtCone d) inner_realId_one_self
        realTensor_one_eq_smul (fun _ hw ↦ inner_realId_one_nonneg hw)
        (fun x ↦ realLiftMap_mem_realPsdtCone d 1 x) hx0_lift,
      fun p ↦ ?_, Finset.Subset.refl _, (realPsdtCone d).zero_mem,
      fun p _ ↦ by dsimp [lam''₁]; split_ifs <;> norm_num,
      by simp [P, z_next, P_mid, lam''₁],
      fun z' hz' ↦ by
        rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff] at hz'
        simp only [P, z_next, inner_zero_right]; exact inner_realId_one_nonneg hz'.1,
      fun p ↦ ⟨fun hp ↦ ⟨hp, by rw [Finset.mem_singleton.mp hp]; simp [lam''₁]⟩, fun h ↦ h.1⟩⟩
    simp only [mem_realActiveRays_iff]
    exact ⟨.inl, fun h ↦ h.elim id fun ⟨hne, i, hi⟩ ↦ by
      rw [Fin.eq_zero i, hray0] at hi; exact absurd hi.symm hne⟩
  have h0_feas : z_mid ∈ P.dualRelaxedPrimalFeasible P''₁ := by
    rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff]
    refine ⟨(realPsdtCone d).zero_mem, fun p ↦ lam''₁ p.1,
      fun p ↦ by dsimp [lam''₁]; split_ifs <;> norm_num, ?_⟩
    exact (by simp [P, z_mid, hsum_P''₁] : P.linMap z_mid + P.offset =
      ∑ p ∈ P''₁, lam''₁ p • p).trans (Finset.sum_coe_sort P''₁ (fun p ↦ lam''₁ p • p)).symm
  refine ⟨hstep1, hstep2, realId_one_ne_zero, realId_one_ne_zero,
    Finset.singleton_nonempty _, Finset.singleton_nonempty _, Finset.singleton_nonempty _,
    strongDuality_oneD (realId_mem_realPsdtCone d) (realPsdtCone_le_innerDual d)
      (fun _ hw ↦ inner_realId_one_nonneg hw) (Finset.mem_insert_self _ _) h0_feas⟩

/-- Unconditional two-step non-vacuity witness for `IsIRStepHerm.dualRelaxedOptVal_le` and
`IsIRStepHerm.relaxedDualOptVal_le_of_strongDuality` on `HermTensorSpace ![1]` with distinct
LADMM iterates `z'₁, z'₂ = hermId ≠ 0 = z_mid, z_next`, nonempty active sets, and strong duality.
-/
theorem witness_isIRStepHerm_two_steps :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let P : ConicTensorProgram (HermTensorSpace d) (HermTensorSpace d) :=
      ⟨hermPsdtCone d, hermPsdtCone d, .id ℝ _, hermId d, hermId d⟩
    let v : Fin 1 → ∀ k : Fin 1, EuclideanSpace ℂ (Fin (d k)) :=
      fun _ _ ↦ EuclideanSpace.single (0 : Fin 1) 1
    let x₁ : HermLiftSpace d 1 := hermReconstructLift v (fun _ ↦ 3)
    let x₂ : HermLiftSpace d 1 := hermReconstructLift v (fun _ ↦ 1)
    let P₁ : Finset (HermTensorSpace d) := {hermId d}
    let P_mid : Finset (HermTensorSpace d) := {hermId d}
    let P₂ : Finset (HermTensorSpace d) := {hermId d}
    let z'₁ : HermTensorSpace d := hermId d
    let z_mid : HermTensorSpace d := 0
    let z'₂ : HermTensorSpace d := hermId d
    let z_next : HermTensorSpace d := 0
    (by classical
      exact
        let P'₁ : Finset (HermTensorSpace d) := {hermId d, (3 : ℝ) • hermId d}
        let P''₁ : Finset (HermTensorSpace d) := P'₁
        let lam''₁ : HermTensorSpace d → ℝ := fun p ↦ if p = hermId d then 1 else 0
        IsIRStepHerm P 1 P₁ ((2 : ℝ) • hermId d) (fun _ ↦ 3) 0 x₁
            z'₁ x₁ (-(hermId d)) P'₁ P''₁ lam''₁ z_mid P_mid ∧
          IsIRStepHerm P 1 P_mid z_mid lam''₁ ((-3 : ℝ) • hermId d) x₂
            z'₂ 0 (-(hermId d)) P_mid P_mid lam''₁ z_next P₂ ∧
          z'₁ ≠ z_mid ∧ z'₂ ≠ z_next ∧
          P₁.Nonempty ∧ P_mid.Nonempty ∧ P₂.Nonempty ∧
          P.relaxedDualOptVal P''₁ = P.dualRelaxedOptVal P''₁) := by
  classical
  intro d P v x₁ x₂ P₁ P_mid P₂ z'₁ z_mid z'₂ z_next P'₁ P''₁ lam''₁
  have hv0 : hermProdTensor (v 0) = hermId d := by
    simpa [v, Real.sqrt_one] using (hermId_one_smul_ray one_pos).symm
  have hx1_lift : hermLiftMap d 1 x₁ = (3 : ℝ) • hermId d := by
    rw [hermLiftMap_hermReconstructLift one_pos v (fun _ ↦ by norm_num), Fin.sum_univ_one, hv0]
  have hx2_lift : hermLiftMap d 1 x₂ = hermId d := by
    rw [hermLiftMap_hermReconstructLift one_pos v (fun _ ↦ by norm_num), Fin.sum_univ_one, hv0,
      one_smul]
  have hray1 : hermLiftRays d 1 x₁ 0 = (3 : ℝ) • hermId d := by
    have hsum := sum_hermLiftRays_eq_hermLiftMap d 1 x₁
    rw [Fin.sum_univ_one] at hsum; exact hsum.trans hx1_lift
  have hray0 : hermLiftRays d 1 (0 : HermLiftSpace d 1) 0 = 0 := by
    rw [hermLiftRays_apply]; exact hermProdTensor_zero one_pos
  have hx0_lift : hermLiftMap d 1 (0 : HermLiftSpace d 1) = 0 := by
    rw [← sum_hermLiftRays_eq_hermLiftMap, Fin.sum_univ_one]; exact hray0
  have hne3 : (3 : ℝ) • hermId d ≠ hermId d := by
    intro h
    have h31 : (3 : ℝ) = 1 :=
      smul_left_injective ℝ hermId_one_ne_zero (h.trans (one_smul ℝ _).symm)
    norm_num at h31
  have hsum_P''₁ : ∑ p ∈ P''₁, lam''₁ p • p = hermId d := by
    have hne' : hermId d ≠ (3 : ℝ) • hermId d := hne3.symm
    simp [P''₁, P'₁, Finset.sum_pair hne', lam''₁, hne3]
  have hstep1 : IsIRStepHerm P 1 P₁ ((2 : ℝ) • hermId d) (fun _ ↦ 3) 0 x₁
      z'₁ x₁ (-(hermId d)) P'₁ P''₁ lam''₁ z_mid P_mid := by
    rw [isIRStepHerm_iff]
    refine ⟨fun _ _ ↦ by norm_num,
      ⟨v, fun _ ↦ 3, fun _ ↦ by norm_num, rfl, by simp [P₁, hx1_lift]⟩,
      isLADMMNextStep_oneD_step1 (hermId_mem_hermPsdtCone d) inner_hermId_one_self
        hermTensor_one_eq_smul hx1_lift,
      fun p ↦ ?_, Finset.Subset.refl _, (hermPsdtCone d).zero_mem,
      fun p _ ↦ by dsimp [lam''₁]; split_ifs <;> norm_num,
      by simp [P, z_mid, hsum_P''₁],
      fun z' hz' ↦ by
        rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff] at hz'
        simp only [P, z_mid, inner_zero_right]; exact inner_hermId_one_nonneg hz'.1,
      fun p ↦ ?_⟩
    · simp only [P'₁, P₁, Finset.mem_insert, Finset.mem_singleton, mem_hermActiveRays_iff]
      refine or_congr_right ⟨fun hp ↦ hp ▸ ⟨smul_ne_zero (by norm_num) hermId_one_ne_zero, 0,
        hray1⟩, fun ⟨_, i, hi⟩ ↦ by rw [Fin.eq_zero i, hray1] at hi; exact hi.symm⟩
    · simp only [P_mid, P''₁, P'₁, Finset.mem_insert, Finset.mem_singleton, lam''₁]
      constructor
      · intro hp; subst hp; simp
      · rintro ⟨rfl | rfl, hpos⟩
        · rfl
        · simp [hne3] at hpos
  have hstep2 : IsIRStepHerm P 1 P_mid z_mid lam''₁ ((-3 : ℝ) • hermId d) x₂
      z'₂ 0 (-(hermId d)) P_mid P_mid lam''₁ z_next P₂ := by
    rw [isIRStepHerm_iff]
    refine ⟨fun p _ ↦ by dsimp [lam''₁]; split_ifs <;> norm_num,
      ⟨v, fun _ ↦ 1, fun _ ↦ by norm_num, rfl, by simp [P_mid, lam''₁, hx2_lift]⟩,
      isLADMMNextStep_oneD_step2 (hermId_mem_hermPsdtCone d) inner_hermId_one_self
        hermTensor_one_eq_smul (fun _ hw ↦ inner_hermId_one_nonneg hw)
        (fun x ↦ hermLiftMap_mem_hermPsdtCone d 1 x) hx0_lift,
      fun p ↦ ?_, Finset.Subset.refl _, (hermPsdtCone d).zero_mem,
      fun p _ ↦ by dsimp [lam''₁]; split_ifs <;> norm_num,
      by simp [P, z_next, P_mid, lam''₁],
      fun z' hz' ↦ by
        rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff] at hz'
        simp only [P, z_next, inner_zero_right]; exact inner_hermId_one_nonneg hz'.1,
      fun p ↦ ⟨fun hp ↦ ⟨hp, by rw [Finset.mem_singleton.mp hp]; simp [lam''₁]⟩, fun h ↦ h.1⟩⟩
    simp only [mem_hermActiveRays_iff]
    exact ⟨.inl, fun h ↦ h.elim id fun ⟨hne, i, hi⟩ ↦ by
      rw [Fin.eq_zero i, hray0] at hi; exact absurd hi.symm hne⟩
  have h0_feas : z_mid ∈ P.dualRelaxedPrimalFeasible P''₁ := by
    rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff]
    refine ⟨(hermPsdtCone d).zero_mem, fun p ↦ lam''₁ p.1,
      fun p ↦ by dsimp [lam''₁]; split_ifs <;> norm_num, ?_⟩
    exact (by simp [P, z_mid, hsum_P''₁] : P.linMap z_mid + P.offset =
      ∑ p ∈ P''₁, lam''₁ p • p).trans (Finset.sum_coe_sort P''₁ (fun p ↦ lam''₁ p • p)).symm
  refine ⟨hstep1, hstep2, hermId_one_ne_zero, hermId_one_ne_zero,
    Finset.singleton_nonempty _, Finset.singleton_nonempty _, Finset.singleton_nonempty _,
    strongDuality_oneD (hermId_mem_hermPsdtCone d) (hermPsdtCone_le_innerDual d)
      (fun _ hw ↦ inner_hermId_one_nonneg hw) (Finset.mem_insert_self _ _) h0_feas⟩

end IRStepWitnesses

/-! ### 2. Basic Carathéodory active-set pruning and `≤ 4D + 2` bound (`Prop L801–806`) -/

section ActiveSetPruning

/-- **Basic Carathéodory active-set pruning** via
`PointedCone.exists_linearIndependent_pos_sum_of_mem_hull`: any nonnegative conic combination over
`P'' ⊆ K` inside a finite-dimensional cone `K` (`D = dim(span ℝ K)`) reduces to a linearly
independent active subset `P_basic ⊆ P''` of cardinality `≤ D` with strictly positive weights. -/
theorem exists_basic_active_subset {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
    [FiniteDimensional ℝ H] (K : ProperCone ℝ H) (P'' : Finset H)
    (hP'' : (P'' : Set H) ⊆ (K : Set H)) {lam : H → ℝ} (hlam : ∀ p ∈ P'', 0 ≤ lam p) :
    ∃ (P_basic : Finset H) (lam_basic : H → ℝ),
      P_basic ⊆ P'' ∧ P_basic.card ≤ Module.finrank ℝ (Submodule.span ℝ (K : Set H)) ∧
      LinearIndependent ℝ ((↑) : ↥(P_basic : Set H) → H) ∧
      (∀ p ∈ P_basic, 0 < lam_basic p) ∧ ∑ p ∈ P_basic, lam_basic p • p = ∑ p ∈ P'', lam p • p := by
  classical
  let W : Submodule ℝ H := Submodule.span ℝ (K : Set H)
  let y : H := ∑ p ∈ P'', lam p • p
  have hyW : y ∈ W := Submodule.subset_span
    (Submodule.sum_mem K.toPointedCone fun p hp ↦ K.smul_mem (hP'' hp) (hlam p hp))
  let yW : W := ⟨y, hyW⟩
  have hy_hull : yW ∈ PointedCone.hull ℝ (W.subtype ⁻¹' (P'' : Set H)) := by
    have heq : yW = ∑ p ∈ P''.attach, lam p.1 • (⟨p.1, Submodule.subset_span (hP'' p.2)⟩ : W) := by
      apply Subtype.ext
      simp only [yW, y, Submodule.coe_sum, SetLike.val_smul]
      rw [Finset.sum_attach P'' (fun p ↦ lam p • p)]
    rw [heq]
    exact Submodule.sum_mem (PointedCone.hull ℝ _) fun p _ ↦
      PointedCone.smul_mem _ (hlam p.1 p.2) (PointedCone.subset_hull p.2)
  obtain ⟨k, hk, c, v, hc_pos, hv_mem, hli, hsum⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull hy_hull
  have vinj : Function.Injective (fun i : Fin k ↦ (v i : H)) :=
    Subtype.val_injective.comp hli.injective
  let P_basic : Finset H := Finset.univ.image fun i : Fin k ↦ (v i : H)
  let lam_basic : H → ℝ := fun p ↦ ∑ i : Fin k, if (v i : H) = p then c i else 0
  let e : Fin k ≃ ↥(P_basic : Set H) := Equiv.ofBijective
    (fun i ↦ ⟨(v i : H), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ vinj (by simpa using congrArg Subtype.val h), fun ⟨p, hp⟩ ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp; exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨P_basic, lam_basic, fun p hp ↦ ?_, ?_, ?_, fun p hp ↦ ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hv_mem i
  · rw [Finset.card_image_of_injective _ vinj, Finset.card_fin]; exact hk
  · exact (linearIndependent_equiv e).mp (hli.map' W.subtype (Submodule.ker_subtype W))
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    dsimp [lam_basic]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [vinj.ne hji])
      (fun hm ↦ False.elim (hm (Finset.mem_univ i)))]
    simp [hc_pos i]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ vinj h)]
    have ht : ∀ i : Fin k, lam_basic (v i : H) • (v i : H) = c i • (v i : H) := fun i ↦ by
      dsimp [lam_basic]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [vinj.ne hji])
        (fun hm ↦ False.elim (hm (Finset.mem_univ i)))]
      simp
    simp_rw [ht]
    simpa [yW] using congrArg W.subtype hsum

theorem card_le_finrank_of_linearIndependent_subset_cone {H : Type*} [AddCommGroup H] [Module ℝ H]
    [TopologicalSpace H] [FiniteDimensional ℝ H] (K : ProperCone ℝ H) (P_k : Finset H)
    (hP : (P_k : Set H) ⊆ (K : Set H))
    (hli : LinearIndependent ℝ ((↑) : ↥(P_k : Set H) → H)) :
    P_k.card ≤ Module.finrank ℝ (Submodule.span ℝ (K : Set H)) := by
  let W : Submodule ℝ H := Submodule.span ℝ (K : Set H)
  let f : ↥(P_k : Set H) → W := fun p ↦ ⟨p.1, Submodule.subset_span (hP p.2)⟩
  have hcard := (hli.of_comp W.subtype : LinearIndependent ℝ f).fintype_card_le_finrank
  simpa [Fintype.card_coe] using hcard

/-- **Repaired Proposition `L801–806` cardinality bound (real case)**: if `P_k` is a linearly
independent (basic) subset of `realPsdtCone d`, `D = dim(span ℝ (realPsdtCone d))`, and
`r ≤ 2 * D + 1`, then `|P'_k| = |P_k ∪ R(x'_k)| ≤ D + r ≤ 3 * D + 1 ≤ 4 * D + 2`. -/
theorem card_union_realActiveRays_le {m : ℕ} {d : Fin m → ℕ} [DecidableEq (RealTensorSpace d)]
    {r D : ℕ} {P_k : Finset (RealTensorSpace d)}
    (hP : (P_k : Set (RealTensorSpace d)) ⊆ (realPsdtCone d : Set (RealTensorSpace d)))
    (hli : LinearIndependent ℝ ((↑) : ↥(P_k : Set (RealTensorSpace d)) → RealTensorSpace d))
    (hD : Module.finrank ℝ (Submodule.span ℝ (realPsdtCone d : Set (RealTensorSpace d))) = D)
    (hr : r ≤ 2 * D + 1) (x'_k : RealLiftSpace d r) :
    let P'_k : Finset (RealTensorSpace d) := P_k ∪ realActiveRays d r x'_k
    P'_k.card ≤ D + r ∧ P'_k.card ≤ 3 * D + 1 ∧ P'_k.card ≤ 4 * D + 2 := by
  have hcardP : P_k.card ≤ D := hD ▸ card_le_finrank_of_linearIndependent_subset_cone
    (realPsdtCone d) P_k hP hli
  have hcardR : (realActiveRays d r x'_k).card ≤ r := realActiveRays_card_le d r x'_k
  have hunion := Finset.card_union_le P_k (realActiveRays d r x'_k)
  dsimp only
  exact ⟨by omega, by omega, by omega⟩

/-- **Repaired Proposition `L801–806` cardinality bound (Hermitian case)**: if `P_k` is a
linearly independent (basic) subset of `hermPsdtCone d`, `D = dim(span ℝ (hermPsdtCone d))`, and
`r ≤ 2 * D + 1`, then `|P'_k| = |P_k ∪ R(x'_k)| ≤ D + r ≤ 3 * D + 1 ≤ 4 * D + 2`. -/
theorem card_union_hermActiveRays_le {m : ℕ} {d : Fin m → ℕ} [DecidableEq (HermTensorSpace d)]
    {r D : ℕ} {P_k : Finset (HermTensorSpace d)}
    (hP : (P_k : Set (HermTensorSpace d)) ⊆ (hermPsdtCone d : Set (HermTensorSpace d)))
    (hli : LinearIndependent ℝ ((↑) : ↥(P_k : Set (HermTensorSpace d)) → HermTensorSpace d))
    (hD : Module.finrank ℝ (Submodule.span ℝ (hermPsdtCone d : Set (HermTensorSpace d))) = D)
    (hr : r ≤ 2 * D + 1) (x'_k : HermLiftSpace d r) :
    let P'_k : Finset (HermTensorSpace d) := P_k ∪ hermActiveRays d r x'_k
    P'_k.card ≤ D + r ∧ P'_k.card ≤ 3 * D + 1 ∧ P'_k.card ≤ 4 * D + 2 := by
  have hcardP : P_k.card ≤ D := hD ▸ card_le_finrank_of_linearIndependent_subset_cone
    (hermPsdtCone d) P_k hP hli
  have hcardR : (hermActiveRays d r x'_k).card ≤ r := hermActiveRays_card_le d r x'_k
  have hunion := Finset.card_union_le P_k (hermActiveRays d r x'_k)
  dsimp only
  exact ⟨by omega, by omega, by omega⟩

/-- **Explicit counterexample showing the necessity of basic pruning (`L793`, `L801–806`)**:
on `RealTensorSpace ![1]` (`D = 1`, `r = 1 ≤ 2D + 1` compact), an explicit `IsIRStepReal` step
from `P_1 = ∅` with non-basic optimal multipliers on `{1•I, ..., 7•I}` yields
`|P_2| = 7 > 6 = 4 * D + 2`. -/
theorem counterexample_nonbasic_active_set_exceeds_4D_plus_2 :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let D : ℕ := Module.finrank ℝ (Submodule.span ℝ (realPsdtCone d : Set (RealTensorSpace d)))
    let P : ConicTensorProgram (RealTensorSpace d) (RealTensorSpace d) :=
      ⟨realPsdtCone d, realPsdtCone d, -(.id ℝ _), (28 : ℝ) • realId d, realId d⟩
    let x'₁ : RealLiftSpace d 1 :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ EuclideanSpace.single (0 : Fin 1) (Real.sqrt 28)
    let P'₁ : Finset (RealTensorSpace d) := {(28 : ℝ) • realId d}
    (by classical
      exact
        let S₇ : Finset (RealTensorSpace d) :=
          Finset.univ.image fun k : Fin 7 ↦ ((k.1 + 1 : ℕ) : ℝ) • realId d
        let P''₁ : Finset (RealTensorSpace d) := insert ((28 : ℝ) • realId d) S₇
        let lam''₁ : RealTensorSpace d → ℝ := fun p ↦ if p ∈ S₇ then 1 else 0
        let P₂ : Finset (RealTensorSpace d) := P''₁.filter (fun p ↦ 0 < lam''₁ p)
        D = 1 ∧ IsCompactFactorizationSizeReal d 1 ∧ (1 : ℕ) ≤ 2 * D + 1 ∧
          (∀ p ∈ P''₁, IsExtremeRay (realPsdtCone d) p) ∧
          IsIRStepReal P 1 ∅ 0 (fun _ ↦ 0) 0 0 0 x'₁ 0 P'₁ P''₁ lam''₁ 0 P₂ ∧
          P₂ = S₇ ∧ P₂.card = 7 ∧ 4 * D + 2 < P₂.card ∧
          ∀ x'₂ : RealLiftSpace d 1,
            4 * D + 2 < (P₂ ∪ realActiveRays d 1 x'₂).card) := by
  classical
  intro d D P x'₁ P'₁ S₇ P''₁ lam''₁ P₂
  have hD_top : Submodule.span ℝ (realPsdtCone d : Set (RealTensorSpace d)) = ⊤ := by
    refine le_antisymm le_top fun M _ ↦ ?_
    have hM_eq : M = (M.toMatrix (fun _ ↦ 0) (fun _ ↦ 0)) • realId d := by
      ext σ τ
      have hσ : σ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (σ k)
      have hτ : τ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (τ k)
      subst hσ; subst hτ; simp
    rw [hM_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (realId_mem_realPsdtCone d))
  have hfin : Module.finrank ℝ (RealTensorSpace d) = 1 := by
    let e : RealTensorSpace d ≃ₗ[ℝ] ℝ :=
      { toFun M := M.toMatrix (fun _ ↦ 0) (fun _ ↦ 0), map_add' _ _ := rfl,
        map_smul' _ _ := rfl, invFun t := t • realId d,
        left_inv M := by
          ext σ τ
          have hσ : σ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (σ k)
          have hτ : τ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (τ k)
          subst hσ; subst hτ; simp
        right_inv t := by simp [toMatrix_realId] }
    rw [e.finrank_eq, Module.finrank_self]
  have hD : D = 1 := by
    change Module.finrank ℝ (Submodule.span ℝ (realPsdtCone d : Set (RealTensorSpace d))) = 1
    rw [hD_top, finrank_top, hfin]
  have hr_comp : IsCompactFactorizationSizeReal d 1 := by
    convert isCompactFactorizationSizeReal_finrank (by decide : 0 < 1) d using 1; exact hD.symm
  have hext_smul : ∀ {c : ℝ}, 0 < c → IsExtremeRay (realPsdtCone d) (c • realId d) := by
    intro c hc; rw [realId_one_smul_ray hc]
    refine isExtremeRay_realProdTensor fun k hk ↦ ?_
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hk
    simp only [PiLp.ofLp_single, Pi.single_apply, ↓reduceIte, WithLp.ofLp_zero,
      Pi.zero_apply] at h0
    linarith [Real.sqrt_eq_zero'.mp h0]
  have hext_P'' : ∀ p ∈ P''₁, IsExtremeRay (realPsdtCone d) p := by
    intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpS
    · exact hext_smul (by norm_num)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpS; exact hext_smul (by positivity)
  have hx'₁_lift : realLiftMap d 1 x'₁ = (28 : ℝ) • realId d := by
    rw [realLiftMap_def, Fin.sum_univ_one]
    exact (realId_one_smul_ray (by norm_num : (0 : ℝ) < 28)).symm
  have hR_x'₁ : ∀ p, p ∈ P'₁ ↔ p ∈ (∅ : Finset (RealTensorSpace d)) ∨
      p ∈ realActiveRays d 1 x'₁ := by
    have hray : realLiftRays d 1 x'₁ 0 = (28 : ℝ) • realId d := by
      rw [realLiftRays_apply]; exact (realId_one_smul_ray (by norm_num : (0 : ℝ) < 28)).symm
    have hne : (28 : ℝ) • realId d ≠ 0 := smul_ne_zero (by norm_num) realId_one_ne_zero
    intro p; simp only [P'₁, Finset.mem_singleton, Finset.notMem_empty, false_or,
      mem_realActiveRays_iff]
    exact ⟨fun hp ↦ hp ▸ ⟨hne, 0, hray⟩,
      fun ⟨_, i, hi⟩ ↦ by rw [Fin.eq_zero i, hray] at hi; exact hi.symm⟩
  have hx_step : IsLADMMXStep (fun z ↦ inner ℝ P.cost z)
      id (realLiftMap d 1) P.linMap P.offset 1 0 0 x'₁ := by
    rw [isLADMMXStep_iff]; intro x
    simp only [augLagrangian_apply, id_eq, P, neg_apply, ContinuousLinearMap.id_apply, neg_zero,
      zero_add, hx'₁_lift, sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero,
      add_zero]
    positivity
  have hz_step : IsLADMMZStep (fun z ↦ inner ℝ P.cost z) (P.coneZ : Set (RealTensorSpace d))
      P.linMap P.offset 1 (realLiftMap d 1 x'₁) 0 0 := by
    rw [isLADMMZStep_iff]; refine ⟨(realPsdtCone d).zero_mem, fun z hz ↦ ?_⟩
    simp only [augLagrangian_apply, hx'₁_lift, P, neg_apply, ContinuousLinearMap.id_apply,
      neg_zero, zero_add, sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero,
      add_zero]
    have hpen : 0 ≤ (1 / 2 : ℝ) *
        ‖-(z : RealTensorSpace d) + (28 : ℝ) • realId d - (28 : ℝ) • realId d‖ ^ 2 := by
      positivity
    linarith [inner_realId_one_nonneg hz]
  have hdual_upd : IsLADMMDualUpdate P.linMap P.offset 1 0 (realLiftMap d 1 x'₁) 0 0 := by
    rw [isLADMMDualUpdate_iff]
    simp [P, ContinuousLinearMap.id_apply, hx'₁_lift]
  have hkinj : Function.Injective (fun k : Fin 7 ↦ ((k.1 + 1 : ℕ) : ℝ) • realId d) := by
    intro a b hab
    have hnat : a.1 + 1 = b.1 + 1 := by exact_mod_cast smul_left_injective ℝ realId_one_ne_zero hab
    exact Fin.ext (by omega)
  have hS₇_card : S₇.card = 7 := by rw [Finset.card_image_of_injective _ hkinj, Finset.card_fin]
  have hsum_S₇ : ∑ p ∈ S₇, lam''₁ p • p = (28 : ℝ) • realId d := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hkinj h)]
    have ht : ∀ k : Fin 7,
        lam''₁ (((k.1 + 1 : ℕ) : ℝ) • realId d) • (((k.1 + 1 : ℕ) : ℝ) • realId d) =
          ((k.1 + 1 : ℕ) : ℝ) • realId d := fun k ↦ by
      have hm : ((k.1 + 1 : ℕ) : ℝ) • realId d ∈ S₇ := Finset.mem_image_of_mem _ (Finset.mem_univ k)
      rw [show lam''₁ (((k.1 + 1 : ℕ) : ℝ) • realId d) = 1 from ite_eq_left hm, one_smul]
    simp_rw [ht, ← Finset.sum_smul]; congr 1; simp [Fin.sum_univ_succ]; norm_num
  have hsum_P'' : ∑ p ∈ P''₁, lam''₁ p • p = (28 : ℝ) • realId d := by
    have hnot : (28 : ℝ) • realId d ∉ S₇ := by
      intro hm; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
      have hnat : k.1 + 1 = 28 := by exact_mod_cast smul_left_injective ℝ realId_one_ne_zero hk
      omega
    rw [Finset.sum_insert hnot,
      show lam''₁ ((28 : ℝ) • realId d) = 0 from ite_eq_right hnot, zero_smul, zero_add, hsum_S₇]
  have hP₂_eq : P₂ = S₇ := by
    ext p; simp only [P₂, Finset.mem_filter, P''₁, Finset.mem_insert, lam''₁]
    exact ⟨fun ⟨_, hp⟩ ↦ by by_contra hnot; simp [hnot] at hp,
      fun hs ↦ ⟨.inr hs, by simp [hs]⟩⟩
  have hstep : IsIRStepReal P 1 ∅ 0 (fun _ ↦ 0) 0 0 0 x'₁ 0 P'₁ P''₁ lam''₁ 0 P₂ := by
    rw [isIRStepReal_iff]
    refine ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h), ⟨0, 0, fun _ ↦ le_rfl, ?_, ?_⟩,
      isLADMMNextStep_iff.mpr ⟨hx_step, hz_step, hdual_upd⟩, hR_x'₁,
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), (realPsdtCone d).zero_mem,
      fun p _ ↦ by dsimp [lam''₁]; split_ifs <;> norm_num,
      by change -(0 : RealTensorSpace d) + (28 : ℝ) • realId d = _
         rw [neg_zero, zero_add, hsum_P''],
      fun z' hz' ↦ by
        rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff] at hz'
        simp only [inner_zero_right, P]; exact inner_realId_one_nonneg hz'.1,
      fun p ↦ by rw [Finset.mem_filter]⟩
    · ext j k i; simp [realReconstructLift_apply]
    · simp only [realLiftMap_def, Finset.sum_empty]
      exact Finset.sum_eq_zero fun i _ ↦ realProdTensor_zero (by decide : 0 < 1)
  refine ⟨hD, hr_comp, by omega, hext_P'', hstep, hP₂_eq, hP₂_eq ▸ hS₇_card,
    by rw [hP₂_eq, hS₇_card, hD]; omega, fun x'₂ ↦ ?_⟩
  have hle := Finset.card_le_card (Finset.subset_union_left (s₁ := P₂)
    (s₂ := realActiveRays d 1 x'₂))
  rw [hP₂_eq, hS₇_card] at hle; rw [hP₂_eq, hD]; omega

end ActiveSetPruning

end Papers.arxiv_2511_05258
