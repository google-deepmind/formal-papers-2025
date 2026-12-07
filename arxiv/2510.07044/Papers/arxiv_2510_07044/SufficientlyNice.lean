module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Bernd Zarucha, Peter Jung, Giuseppe
   Caire, "Robustness of Covariance Estimators with Application in Activity Detection",
   arXiv:2510.07044 (v2), https://arxiv.org/abs/2510.07044. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07044.Defs

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Robustness of Covariance Estimators for Sufficiently Nice Tuples

Spectral bounds, sublevel-set compactness, minimizer existence, quantitative objective continuity,
and operator-norm estimation-error stability for sufficiently nice tuples in `arXiv:2510.07044v2`.

## Main declarations

* `Papers.arxiv_2510_07044.levelSet_ev_bound_one`, `isCompact_covEstimator_levelSet_left`,
  `exists_covEstimator_minimizer`, `levelSet_ev_bound_two`, `isCompact_covEstimator_levelSet_right`.
* `Papers.arxiv_2510_07044.opNormBall_ev_bound`, `isCompact_posDef_opNormBall`,
  `isCompact_posDef_subtype_opNormBall`, `niceDelta3`, `covEstimatorObj_le_of_opNorm_le_niceDelta3`,
  `exists_covEstimatorObj_continuity_modulus`.
* `Papers.arxiv_2510_07044.niceRobustDelta`, `opNorm_sub_le_of_niceRobustDelta`,
  `exists_robust_modulus_of_sufficientlyNice`.

## Source correspondence

* `Sections/proof_sufficiently_nice.tex`:
  `\label{Lemma:level_set_compact1}`, `\label{Equation:Theorem:tuple_nice:delta_def}`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_07044

open Filter Matrix Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

section InternalHelpers

variable {M : ℕ}

private lemma norm_mul3_le (A B C : Matrix (Fin M) (Fin M) ℂ) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
private lemma norm_mul4_le (A B C D : Matrix (Fin M) (Fin M) ℂ) :
    ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul3_le A B C) (norm_nonneg _))

private lemma isUnit_sqrt_of_posDef {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef) :
    IsUnit (CFC.sqrt W) := by
  have : 0 ≤ W := hW.posSemidef.nonneg
  exact isUnit_of_mul_isUnit_left (by rw [CFC.sqrt_mul_sqrt_self W]; exact hW.isUnit)
private lemma sqrt_mul_inv_sqrt {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef) :
    CFC.sqrt W * (CFC.sqrt W)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef hW))
private lemma inv_sqrt_mul_sqrt {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef) :
    (CFC.sqrt W)⁻¹ * CFC.sqrt W = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef hW))
private lemma conjTranspose_sqrt_of_posDef {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef) :
    (CFC.sqrt W)ᴴ = CFC.sqrt W := by
  have : 0 ≤ W := hW.posSemidef.nonneg; exact (CFC.sqrt_nonneg W).posSemidef.isHermitian.eq
private lemma conjTranspose_inv_sqrt_of_posDef {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef) :
    ((CFC.sqrt W)⁻¹)ᴴ = (CFC.sqrt W)⁻¹ := by
  rw [hW.posSemidef.inv_sqrt]; exact conjTranspose_sqrt_of_posDef hW.inv
private lemma inv_sqrt_mul_inv_sqrt {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef) :
    (CFC.sqrt W)⁻¹ * (CFC.sqrt W)⁻¹ = W⁻¹ := by
  have : 0 ≤ W⁻¹ := hW.inv.posSemidef.nonneg
  rw [hW.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self W⁻¹]

private lemma inv_sandwichMatrix {Z W : Matrix (Fin M) (Fin M) ℂ} (hZ : Z.PosDef) (hW : W.PosDef) :
    (sandwichMatrix Z W)⁻¹ = (CFC.sqrt W)⁻¹ * Z * (CFC.sqrt W)⁻¹ := by
  have hS_det := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_sandwichMatrix hZ hW).isUnit
  have hZ_det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ.isUnit
  have hmul : sandwichMatrix Z W * ((CFC.sqrt W)⁻¹ * Z * (CFC.sqrt W)⁻¹) = 1 := by
    rw [sandwichMatrix_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt W) (CFC.sqrt W)⁻¹, sqrt_mul_inv_sqrt hW, Matrix.one_mul,
      ← Matrix.mul_assoc Z⁻¹ Z, Matrix.nonsing_inv_mul Z hZ_det, Matrix.one_mul,
      sqrt_mul_inv_sqrt hW]
  rw [← Matrix.mul_one (sandwichMatrix Z W)⁻¹, ← hmul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]

private lemma covEstimatorObj_ge_card_mul_one {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {Z W : Matrix (Fin M) (Fin M) ℂ}
    (hZ : Z.PosDef) (hW : W.PosDef) : (M : ℝ) * g 1 ≤ covEstimatorObj g Z W := by
  rw [covEstimatorObj_of_isHermitian g (isHermitian_sandwichMatrix hZ.isHermitian W),
    show (M : ℝ) * g 1 = ∑ _m : Fin M, g 1 by simp]
  exact Finset.sum_le_sum fun m _ ↦
    hg.apply_ge_one (sortedEig_pos_of_posDef (posDef_sandwichMatrix hZ hW) m)

private def totalSortedEig (m : Fin M) (S : Matrix (Fin M) (Fin M) ℂ) : ℝ := by
  classical exact if h : S.IsHermitian then sortedEig h m else 0
private lemma totalSortedEig_of_isHermitian (m : Fin M) {S : Matrix (Fin M) (Fin M) ℂ}
    (h : S.IsHermitian) : totalSortedEig m S = sortedEig h m := by unfold totalSortedEig; simp [h]

private lemma continuousOn_sum_g_posDef {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioi 0)) :
    ContinuousOn (fun S : Matrix (Fin M) (Fin M) ℂ ↦
      ∑ m : Fin M, g (totalSortedEig m S)) {S | S.PosDef} := by
  have hterm : ∀ m : Fin M,
      ContinuousOn (fun S : Matrix (Fin M) (Fin M) ℂ ↦ g (totalSortedEig m S)) {S | S.PosDef} := by
    intro m
    have heig : ContinuousOn (totalSortedEig m) {S : Matrix (Fin M) (Fin M) ℂ | S.PosDef} := by
      intro S₀ hS₀; rw [Metric.continuousWithinAt_iff]
      refine fun ε hε ↦ ⟨ε, hε, fun S hS hdist ↦ ?_⟩
      rw [Real.dist_eq, totalSortedEig_of_isHermitian m hS.isHermitian,
        totalSortedEig_of_isHermitian m hS₀.isHermitian]
      exact (abs_sortedEig_sub_le_l2_opNorm hS.isHermitian hS₀.isHermitian m).trans_lt
        (by simpa [dist_eq_norm] using hdist)
    exact hg_cont.comp heig fun S hS ↦ by
      rw [mem_Ioi, totalSortedEig_of_isHermitian m hS.isHermitian]
      exact sortedEig_pos_of_posDef hS m
  classical
  refine Finset.induction_on Finset.univ (by simpa using continuousOn_const) fun m s hm ih ↦ ?_
  exact ((hterm m).add ih).congr fun _ _ ↦ by simp only [Finset.sum_insert hm, Pi.add_apply]

private lemma continuousOn_covEstimatorObj_right {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioi 0))
    {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) :
    ContinuousOn (fun W : Matrix (Fin M) (Fin M) ℂ ↦ covEstimatorObj g X W) {W | W.PosDef} := by
  have hsqrt : ContinuousOn (fun W : Matrix (Fin M) (Fin M) ℂ ↦ CFC.sqrt W) {W | W.PosDef} :=
    CFC.continuousOn_sqrt.mono fun _ hW ↦ hW.posSemidef.nonneg
  have hsand : ContinuousOn (fun W : Matrix (Fin M) (Fin M) ℂ ↦ sandwichMatrix X W)
      {W | W.PosDef} := by
    simp only [sandwichMatrix_def]; exact (hsqrt.mul continuousOn_const).mul hsqrt
  refine ((continuousOn_sum_g_posDef hg_cont).comp hsand
    fun _ hW ↦ posDef_sandwichMatrix hX hW).congr fun W _ ↦ ?_
  have hS := isHermitian_sandwichMatrix hX.isHermitian W
  rw [covEstimatorObj_of_isHermitian g hS]
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp; rw [totalSortedEig_of_isHermitian m hS]

private lemma isClosed_preimage_posDef_le {f : Matrix (Fin M) (Fin M) ℂ → ℝ}
    (hf : ContinuousOn f {A | A.PosDef}) (c : ℝ) :
    IsClosed ((Subtype.val : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} → _) ⁻¹'
      {A | A.PosDef ∧ f A ≤ c}) := by
  convert (isClosed_Iic (a := c)).preimage
    (hf.comp_continuous continuous_subtype_val fun A ↦ A.2) using 1
  ext A; simp only [mem_preimage, mem_ofPred_eq, mem_Iic, Function.comp_apply,
    and_iff_right_iff_imp]; exact fun _ ↦ A.2

variable [NeZero M]

private lemma norm_sqrt_eq_sqrt_maxEigenvalue {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef) :
    ‖CFC.sqrt W‖ = Real.sqrt hW.isHermitian.maxEigenvalue := by
  rw [CFC.norm_sqrt W hW.posSemidef.nonneg, hW.posSemidef.l2_opNorm_eq_maxEigenvalue]
private lemma norm_inv_sqrt_eq_inv_sqrt_minEigenvalue {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosDef) : ‖(CFC.sqrt W)⁻¹‖ = (Real.sqrt hW.isHermitian.minEigenvalue)⁻¹ := by
  rw [hW.posSemidef.inv_sqrt, CFC.norm_sqrt W⁻¹ hW.inv.posSemidef.nonneg,
    hW.l2_opNorm_inv_eq_inv_minEigenvalue, Real.sqrt_inv]

private lemma apply_sortedEig_le_of_covEstimatorObj_le {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {Z W : Matrix (Fin M) (Fin M) ℂ}
    (hZ : Z.PosDef) (hW : W.PosDef) {γ : ℝ} (hle : covEstimatorObj g Z W ≤ γ) (m : Fin M) :
    g (sortedEig (isHermitian_sandwichMatrix hZ.isHermitian W) m) ≤ γ - ((M : ℝ) - 1) * g 1 := by
  have hS := isHermitian_sandwichMatrix hZ.isHermitian W
  rw [covEstimatorObj_of_isHermitian g hS] at hle
  have hsplit := Finset.add_sum_erase Finset.univ (fun m' ↦ g (sortedEig hS m')) (Finset.mem_univ m)
  have hcard : ((Finset.univ.erase m).card : ℝ) = (M : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)), Nat.cast_one]
  have hrest : ((M : ℝ) - 1) * g 1 ≤ ∑ m' ∈ Finset.univ.erase m, g (sortedEig hS m') := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun m' _ ↦
      hg.apply_ge_one (sortedEig_pos_of_posDef (posDef_sandwichMatrix hZ hW) m')
  linarith

private lemma sandwichMatrix_eig_bounds_of_covEstimatorObj_le {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {Z W : Matrix (Fin M) (Fin M) ℂ}
    (hZ : Z.PosDef) (hW : W.PosDef) {γ : ℝ} (hγ : (M : ℝ) * g 1 ≤ γ)
    (hle : covEstimatorObj g Z W ≤ γ) (m : Fin M) :
    g₁ (γ - ((M : ℝ) - 1) * g 1) ≤ sortedEig (isHermitian_sandwichMatrix hZ.isHermitian W) m ∧
      sortedEig (isHermitian_sandwichMatrix hZ.isHermitian W) m ≤ g₂ (γ - ((M : ℝ) - 1) * g 1) := by
  have hy : g 1 ≤ γ - ((M : ℝ) - 1) * g 1 := by linarith
  have hgm := apply_sortedEig_le_of_covEstimatorObj_le hg hZ hW hle m
  exact ⟨hg.g₁_le_of_apply_le (sortedEig_pos_of_posDef (posDef_sandwichMatrix hZ hW) m) hy hgm,
    hg.le_g₂_of_apply_le hy hgm⟩

private lemma continuousOn_inv_posDef :
    ContinuousOn (fun Z : Matrix (Fin M) (Fin M) ℂ ↦ Z⁻¹) {Z | Z.PosDef} := by
  intro Z₀ hZ₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hlam : 0 < hZ₀.isHermitian.minEigenvalue := hZ₀.minEigenvalue_pos
  refine ⟨min ((1 / 2 : ℝ) * hZ₀.isHermitian.minEigenvalue)
    (ε * ((1 / 4 : ℝ) * hZ₀.isHermitian.minEigenvalue ^ 2)),
    lt_min (by positivity) (by positivity), fun Z hZ hdist ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev] at hdist; rw [dist_eq_norm]
  refine (hZ₀.l2_opNorm_inv_sub_inv_le hZ.isHermitian (by norm_num : (1 / 2 : ℝ) < 1)
    (le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _)))).trans_lt ?_
  refine (div_lt_div_of_pos_right (lt_of_lt_of_le hdist (min_le_right _ _))
    (by positivity)).trans (lt_of_eq_of_lt (by field_simp; ring) (half_lt_self hε))

private lemma continuousOn_covEstimatorObj_left {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioi 0))
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef) :
    ContinuousOn (fun Z : Matrix (Fin M) (Fin M) ℂ ↦ covEstimatorObj g Z W) {Z | Z.PosDef} := by
  have hsand : ContinuousOn (fun Z : Matrix (Fin M) (Fin M) ℂ ↦ sandwichMatrix Z W)
      {Z | Z.PosDef} := by
    simp only [sandwichMatrix_def]
    exact (continuousOn_const.mul continuousOn_inv_posDef).mul continuousOn_const
  refine ((continuousOn_sum_g_posDef hg_cont).comp hsand
    fun _ hZ ↦ posDef_sandwichMatrix hZ hW).congr fun Z hZ ↦ ?_
  have hS := isHermitian_sandwichMatrix hZ.isHermitian W
  rw [covEstimatorObj_of_isHermitian g hS]
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp; rw [totalSortedEig_of_isHermitian m hS]

private lemma isCompact_of_closed_in_posDef_of_eig_bounds {K : Set (Matrix (Fin M) (Fin M) ℂ)}
    (hK_pos : ∀ A ∈ K, A.PosDef)
    (hK_closed : IsClosed ((Subtype.val : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} → _) ⁻¹' K))
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo)
    (hlo : ∀ (A : Matrix (Fin M) (Fin M) ℂ) (hAK : A ∈ K),
      c_lo ≤ (hK_pos A hAK).isHermitian.minEigenvalue)
    (hhi : ∀ (A : Matrix (Fin M) (Fin M) ℂ) (hAK : A ∈ K),
      (hK_pos A hAK).isHermitian.maxEigenvalue ≤ c_hi) : IsCompact K := by
  have : ProperSpace (Matrix (Fin M) (Fin M) ℂ) :=
    FiniteDimensional.proper_rclike (K := ℂ) (E := Matrix (Fin M) (Fin M) ℂ)
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨c_hi, fun A hAK ↦ ?_⟩)
  · obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp hK_closed
    have hcl_F : closure K ⊆ F := closure_minimal (fun A hAK ↦ by
      have hm : (⟨A, hK_pos A hAK⟩ : {B : Matrix (Fin M) (Fin M) ℂ | B.PosDef}) ∈
          Subtype.val ⁻¹' K := hAK; rwa [← hF_eq] at hm) hF_closed
    have hcl_herm := closure_minimal (fun A hAK ↦ (hK_pos A hAK).isHermitian.eq)
      (isClosed_eq continuous_star continuous_id)
    refine isClosed_of_closure_subset fun B hB_cl ↦ ?_
    have hB_herm : B.IsHermitian := hcl_herm hB_cl
    obtain ⟨A, hAK, hdist⟩ := Metric.mem_closure_iff.mp hB_cl (c_lo / 2) (half_pos hc_lo)
    have hweyl := hB_herm.abs_minEigenvalue_sub_le_l2_opNorm (hK_pos A hAK).isHermitian
    rw [← dist_eq_norm] at hweyl
    have hB_pd := hB_herm.posDef_iff_minEigenvalue_pos.mpr
      (by linarith [(abs_le.mp hweyl).1, hlo A hAK])
    have hm : (⟨B, hB_pd⟩ : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef}) ∈
        Subtype.val ⁻¹' F := hcl_F hB_cl
    rwa [hF_eq] at hm
  · rw [Metric.mem_closedBall, dist_zero_right,
      (hK_pos A hAK).posSemidef.l2_opNorm_eq_maxEigenvalue]; exact hhi A hAK

end InternalHelpers

section SufficientlyNiceResults

variable {M : ℕ} [NeZero M]

/-! ### 1. Left Level-Set Spectral Bounds, Compactness, and Minimizer Existence -/

/-- Spectral sandwich on the left sublevel set $\{Z \in \mathcal{H} : f(Z, W) \le \gamma\}$ for
$\gamma \ge M g(1)$. -/
theorem levelSet_ev_bound_one {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ} (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂)
    {H : Set (Matrix (Fin M) (Fin M) ℂ)} (hH_sub : H ⊆ {A | A.PosDef})
    {W Z : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef) {γ : ℝ} (hγ : (M : ℝ) * g 1 ≤ γ)
    (hZ : Z ∈ H) (hle : covEstimatorObj g Z W ≤ γ) (m : Fin M) :
    hW.isHermitian.minEigenvalue / g₂ (γ - ((M : ℝ) - 1) * g 1) ≤
        sortedEig (hH_sub hZ).isHermitian m ∧
      sortedEig (hH_sub hZ).isHermitian m ≤
        hW.isHermitian.maxEigenvalue / g₁ (γ - ((M : ℝ) - 1) * g 1) := by
  have hZ_pd : Z.PosDef := hH_sub hZ
  have hS := isHermitian_sandwichMatrix hZ_pd.isHermitian W
  have hS_pd := posDef_sandwichMatrix hZ_pd hW
  have hy : g 1 ≤ γ - ((M : ℝ) - 1) * g 1 := by linarith
  have hg₁_pos : 0 < g₁ (γ - ((M : ℝ) - 1) * g 1) := (hg.g₁_mem hy).1
  have hW_min_pos : 0 < hW.isHermitian.minEigenvalue := hW.minEigenvalue_pos
  have hW_max_nn := le_trans hW_min_pos.le hW.isHermitian.minEigenvalue_le_maxEigenvalue
  have hS_max_pos := lt_of_lt_of_le hS_pd.minEigenvalue_pos hS.minEigenvalue_le_maxEigenvalue
  have hS_lo : g₁ (γ - ((M : ℝ) - 1) * g 1) ≤ hS.minEigenvalue :=
    sortedEig_zero hS ▸ (sandwichMatrix_eig_bounds_of_covEstimatorObj_le hg hZ_pd hW hγ hle 0).1
  have hS_hi : hS.maxEigenvalue ≤ g₂ (γ - ((M : ℝ) - 1) * g 1) :=
    sortedEig_last hS ▸ (sandwichMatrix_eig_bounds_of_covEstimatorObj_le hg hZ_pd hW hγ hle _).2
  constructor
  · have hZinv_eq : Z⁻¹ = (CFC.sqrt W)⁻¹ * sandwichMatrix Z W * (CFC.sqrt W)⁻¹ := by
      rw [sandwichMatrix_def]; simp only [Matrix.mul_assoc]
      rw [sqrt_mul_inv_sqrt hW, Matrix.mul_one, ← Matrix.mul_assoc, inv_sqrt_mul_sqrt hW,
        Matrix.one_mul]
    have hZinv_norm : hZ_pd.isHermitian.minEigenvalue⁻¹ ≤
        (hW.isHermitian.minEigenvalue / hS.maxEigenvalue)⁻¹ := by
      rw [← hZ_pd.l2_opNorm_inv_eq_inv_minEigenvalue, hZinv_eq, inv_div]
      refine (norm_mul3_le _ _ _).trans_eq ?_
      rw [norm_inv_sqrt_eq_inv_sqrt_minEigenvalue hW, hS_pd.posSemidef.l2_opNorm_eq_maxEigenvalue]
      exact ((by ring : (Real.sqrt hW.isHermitian.minEigenvalue)⁻¹ * hS.maxEigenvalue *
        (Real.sqrt hW.isHermitian.minEigenvalue)⁻¹ = hS.maxEigenvalue /
        (Real.sqrt hW.isHermitian.minEigenvalue * Real.sqrt hW.isHermitian.minEigenvalue))).trans
        (by rw [Real.mul_self_sqrt hW_min_pos.le])
    exact (div_le_div_of_nonneg_left hW_min_pos.le hS_max_pos hS_hi).trans
      (((inv_le_inv₀ hZ_pd.minEigenvalue_pos (div_pos hW_min_pos hS_max_pos)).mp hZinv_norm).trans
        (minEigenvalue_le_sortedEig hZ_pd.isHermitian m))
  · have hZ_eq : Z = CFC.sqrt W * (sandwichMatrix Z W)⁻¹ * CFC.sqrt W := by
      rw [inv_sandwichMatrix hZ_pd hW]; simp only [Matrix.mul_assoc]
      rw [inv_sqrt_mul_sqrt hW, Matrix.mul_one, ← Matrix.mul_assoc, sqrt_mul_inv_sqrt hW,
        Matrix.one_mul]
    have hmaxZ : hZ_pd.isHermitian.maxEigenvalue ≤
        hW.isHermitian.maxEigenvalue / hS.minEigenvalue := by
      rw [← hZ_pd.posSemidef.l2_opNorm_eq_maxEigenvalue]; conv_lhs => rw [hZ_eq]
      refine (norm_mul3_le _ _ _).trans_eq ?_
      rw [norm_sqrt_eq_sqrt_maxEigenvalue hW, hS_pd.l2_opNorm_inv_eq_inv_minEigenvalue]
      exact ((by ring : Real.sqrt hW.isHermitian.maxEigenvalue * hS.minEigenvalue⁻¹ *
        Real.sqrt hW.isHermitian.maxEigenvalue = (Real.sqrt hW.isHermitian.maxEigenvalue *
        Real.sqrt hW.isHermitian.maxEigenvalue) / hS.minEigenvalue)).trans
        (by rw [Real.mul_self_sqrt hW_max_nn])
    exact (sortedEig_le_maxEigenvalue hZ_pd.isHermitian m).trans
      (hmaxZ.trans (div_le_div_of_nonneg_left hW_max_nn hg₁_pos hS_lo))

/-- For a sufficiently nice tuple and $\mathcal{H} \subseteq \mathbb{HPD}^M$ closed in
$\mathbb{HPD}^M$, every sublevel set $\{Z \in \mathcal{H} : f(Z, W) \le \gamma\}$ is compact. -/
theorem isCompact_covEstimator_levelSet_left {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {H : Set (Matrix (Fin M) (Fin M) ℂ)}
    (hH_sub : H ⊆ {A | A.PosDef})
    (hH_closed : IsClosed ((Subtype.val : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} → _) ⁻¹' H))
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef) (γ : ℝ) :
    IsCompact {Z ∈ H | covEstimatorObj g Z W ≤ γ} := by
  rcases lt_or_ge γ ((M : ℝ) * g 1) with hlt | hγ
  · rw [show {Z ∈ H | covEstimatorObj g Z W ≤ γ} = ∅ by
      ext Z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hZ _ ↦ by linarith [covEstimatorObj_ge_card_mul_one hg (hH_sub hZ) hW]]
    exact isCompact_empty
  · have hy : g 1 ≤ γ - ((M : ℝ) - 1) * g 1 := by linarith
    have hcont := (continuousOn_covEstimatorObj_left hg.continuousOn hW).comp_continuous
      continuous_subtype_val fun Z : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} ↦ Z.2
    refine isCompact_of_closed_in_posDef_of_eig_bounds (fun Z hZ ↦ hH_sub hZ.1)
      (hH_closed.inter ((isClosed_Iic (a := γ)).preimage hcont))
      (hW.isHermitian.minEigenvalue / g₂ (γ - ((M : ℝ) - 1) * g 1))
      (hW.isHermitian.maxEigenvalue / g₁ (γ - ((M : ℝ) - 1) * g 1))
      (div_pos hW.minEigenvalue_pos (lt_of_lt_of_le zero_lt_one (hg.g₂_mem hy)))
      (fun _ hZ ↦ sortedEig_zero (hH_sub hZ.1).isHermitian ▸
        (levelSet_ev_bound_one hg hH_sub hW hγ hZ.1 hZ.2 0).1)
      (fun _ hZ ↦ sortedEig_last (hH_sub hZ.1).isHermitian ▸
        (levelSet_ev_bound_one hg hH_sub hW hγ hZ.1 hZ.2 _).2)

/-- For a sufficiently nice tuple, nonempty $\mathcal{H} \subseteq \mathbb{HPD}^M$ closed in
$\mathbb{HPD}^M$, and $W \in \mathbb{HPD}^M$, $\min_{Z \in \mathcal{H}} f(Z, W)$ has a minimizer. -/
theorem exists_covEstimator_minimizer {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {H : Set (Matrix (Fin M) (Fin M) ℂ)}
    (hH_sub : H ⊆ {A | A.PosDef})
    (hH_closed : IsClosed ((Subtype.val : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} → _) ⁻¹' H))
    (hH_ne : H.Nonempty) {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef) :
    ∃ Z ∈ H, IsMinOn (fun Z' ↦ covEstimatorObj g Z' W) H Z := by
  obtain ⟨Z₀, hZ₀⟩ := hH_ne; set γ : ℝ := covEstimatorObj g Z₀ W
  obtain ⟨Z, hZG, hZ_minG⟩ := (isCompact_covEstimator_levelSet_left hg hH_sub hH_closed hW
    γ).exists_isMinOn ⟨Z₀, hZ₀, le_rfl⟩
      ((continuousOn_covEstimatorObj_left hg.continuousOn hW).mono fun Z hZ ↦ hH_sub hZ.1)
  exact ⟨Z, hZG.1, fun Z' hZ' ↦ (le_or_gt (covEstimatorObj g Z' W) γ).elim
    (fun hle ↦ hZ_minG ⟨hZ', hle⟩) fun hgt ↦ le_trans hZG.2 hgt.le⟩

/-! ### 2. Right Level-Set Spectral Bounds and Compactness -/

/-- Spectral sandwich on the right sublevel set $\{W \in \mathbb{HPD}^M : f(X, W) \le \gamma\}$
for $\gamma \ge M g(1)$. -/
theorem levelSet_ev_bound_two {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ} (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂)
    {X W : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) (hW : W.PosDef) {γ : ℝ}
    (hγ : (M : ℝ) * g 1 ≤ γ) (hle : covEstimatorObj g X W ≤ γ) (m : Fin M) :
    hX.isHermitian.minEigenvalue * g₁ (γ - ((M : ℝ) - 1) * g 1) ≤ sortedEig hW.isHermitian m ∧
      sortedEig hW.isHermitian m ≤ hX.isHermitian.maxEigenvalue * g₂ (γ - ((M : ℝ) - 1) * g 1) := by
  have hS := isHermitian_sandwichMatrix hX.isHermitian W
  have hS_pd := posDef_sandwichMatrix hX hW
  have hX_min_pos := hX.minEigenvalue_pos
  have hX_max_nn := le_trans hX_min_pos.le hX.isHermitian.minEigenvalue_le_maxEigenvalue
  have hW_min_pos := hW.minEigenvalue_pos
  have hW_max_nn := le_trans hW_min_pos.le hW.isHermitian.minEigenvalue_le_maxEigenvalue
  have hS_lo : g₁ (γ - ((M : ℝ) - 1) * g 1) ≤ hS.minEigenvalue :=
    sortedEig_zero hS ▸ (sandwichMatrix_eig_bounds_of_covEstimatorObj_le hg hX hW hγ hle 0).1
  have hS_hi : hS.maxEigenvalue ≤ g₂ (γ - ((M : ℝ) - 1) * g 1) :=
    sortedEig_last hS ▸ (sandwichMatrix_eig_bounds_of_covEstimatorObj_le hg hX hW hγ hle _).2
  constructor
  · set B : Matrix (Fin M) (Fin M) ℂ := CFC.sqrt X * (CFC.sqrt W)⁻¹
    have hB_sq : ‖B‖ * ‖B‖ = hS.minEigenvalue⁻¹ := by
      have : 0 ≤ X := hX.posSemidef.nonneg
      rw [← CStarRing.norm_star_mul_self, show star B * B = (sandwichMatrix X W)⁻¹ by
        dsimp only [B]; rw [Matrix.star_eq_conjTranspose, conjTranspose_mul,
          conjTranspose_inv_sqrt_of_posDef hW, conjTranspose_sqrt_of_posDef hX,
          inv_sandwichMatrix hX hW, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt X),
          CFC.sqrt_mul_sqrt_self X, Matrix.mul_assoc], hS_pd.l2_opNorm_inv_eq_inv_minEigenvalue]
    have hW_inv_sqrt : (CFC.sqrt W)⁻¹ = (CFC.sqrt X)⁻¹ * B := by
      simp only [B, ← Matrix.mul_assoc, inv_sqrt_mul_sqrt hX, Matrix.one_mul]
    have hW_inv_le : hW.isHermitian.minEigenvalue⁻¹ ≤
        (hX.isHermitian.minEigenvalue * hS.minEigenvalue)⁻¹ := by
      have hsq := mul_self_le_mul_self (norm_nonneg _)
        (hW_inv_sqrt ▸ norm_mul_le (CFC.sqrt X)⁻¹ B)
      have hW_n : ‖(CFC.sqrt W)⁻¹‖ * ‖(CFC.sqrt W)⁻¹‖ = hW.isHermitian.minEigenvalue⁻¹ := by
        rw [norm_inv_sqrt_eq_inv_sqrt_minEigenvalue hW, ← mul_inv, Real.mul_self_sqrt hW_min_pos.le]
      have hX_n : ‖(CFC.sqrt X)⁻¹‖ * ‖(CFC.sqrt X)⁻¹‖ = hX.isHermitian.minEigenvalue⁻¹ := by
        rw [norm_inv_sqrt_eq_inv_sqrt_minEigenvalue hX, ← mul_inv, Real.mul_self_sqrt hX_min_pos.le]
      rw [mul_inv, ← hW_n, ← hX_n, ← hB_sq]; linarith
    exact (mul_le_mul_of_nonneg_left hS_lo hX_min_pos.le).trans
      (((inv_le_inv₀ hW_min_pos (mul_pos hX_min_pos hS_pd.minEigenvalue_pos)).mp hW_inv_le).trans
        (minEigenvalue_le_sortedEig hW.isHermitian m))
  · set A : Matrix (Fin M) (Fin M) ℂ := (CFC.sqrt X)⁻¹ * CFC.sqrt W
    have hA_sq : ‖A‖ * ‖A‖ = hS.maxEigenvalue := by
      rw [← CStarRing.norm_star_mul_self, show star A * A = sandwichMatrix X W by
        dsimp only [A]; rw [Matrix.star_eq_conjTranspose, conjTranspose_mul,
          conjTranspose_sqrt_of_posDef hW, conjTranspose_inv_sqrt_of_posDef hX, sandwichMatrix_def,
          Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt X)⁻¹, inv_sqrt_mul_inv_sqrt hX,
          Matrix.mul_assoc], hS_pd.posSemidef.l2_opNorm_eq_maxEigenvalue]
    have hW_sqrt : CFC.sqrt W = CFC.sqrt X * A := by
      simp only [A, ← Matrix.mul_assoc, sqrt_mul_inv_sqrt hX, Matrix.one_mul]
    have hmaxW : hW.isHermitian.maxEigenvalue ≤
        hX.isHermitian.maxEigenvalue * hS.maxEigenvalue := by
      have hsq := mul_self_le_mul_self (norm_nonneg _) (hW_sqrt ▸ norm_mul_le (CFC.sqrt X) A)
      have hW_n : ‖CFC.sqrt W‖ * ‖CFC.sqrt W‖ = hW.isHermitian.maxEigenvalue := by
        rw [norm_sqrt_eq_sqrt_maxEigenvalue hW, Real.mul_self_sqrt hW_max_nn]
      have hX_n : ‖CFC.sqrt X‖ * ‖CFC.sqrt X‖ = hX.isHermitian.maxEigenvalue := by
        rw [norm_sqrt_eq_sqrt_maxEigenvalue hX, Real.mul_self_sqrt hX_max_nn]
      rw [← hW_n, ← hX_n, ← hA_sq]; linarith
    exact (sortedEig_le_maxEigenvalue hW.isHermitian m).trans
      (hmaxW.trans (mul_le_mul_of_nonneg_left hS_hi hX_max_nn))

/-- For a sufficiently nice tuple and $X \in \mathbb{HPD}^M$, every right sublevel set
$\{W \in \mathbb{HPD}^M : f(X, W) \le \gamma\}$ is compact. -/
theorem isCompact_covEstimator_levelSet_right {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {X : Matrix (Fin M) (Fin M) ℂ}
    (hX : X.PosDef) (γ : ℝ) :
    IsCompact {W : Matrix (Fin M) (Fin M) ℂ | W.PosDef ∧ covEstimatorObj g X W ≤ γ} := by
  rcases lt_or_ge γ ((M : ℝ) * g 1) with hlt | hγ
  · rw [show {W : Matrix (Fin M) (Fin M) ℂ | W.PosDef ∧ covEstimatorObj g X W ≤ γ} = ∅ by
      ext W; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hW _ ↦ by linarith [covEstimatorObj_ge_card_mul_one hg hX hW]]
    exact isCompact_empty
  · have hy : g 1 ≤ γ - ((M : ℝ) - 1) * g 1 := by linarith
    refine isCompact_of_closed_in_posDef_of_eig_bounds (fun _ hW ↦ hW.1)
      (isClosed_preimage_posDef_le (continuousOn_covEstimatorObj_right hg.continuousOn hX) γ)
      (hX.isHermitian.minEigenvalue * g₁ (γ - ((M : ℝ) - 1) * g 1))
      (hX.isHermitian.maxEigenvalue * g₂ (γ - ((M : ℝ) - 1) * g 1))
      (mul_pos hX.minEigenvalue_pos (hg.g₁_mem hy).1)
      (fun _ hW ↦ sortedEig_zero hW.1.isHermitian ▸ (levelSet_ev_bound_two hg hX hW.1 hγ hW.2 0).1)
      (fun _ hW ↦ sortedEig_last hW.1.isHermitian ▸ (levelSet_ev_bound_two hg hX hW.1 hγ hW.2 _).2)

/-! ### 3. Compact Operator-Norm Neighborhoods in $\mathbb{HPD}^M$ -/

/-- Spectral perturbation bounds on $\{Z \in \mathbb{HPD}^M : \|Z - X\|_{2 \to 2} \le \beta\}$. -/
theorem opNormBall_ev_bound {X Z : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) (hZ : Z.PosDef)
    {β : ℝ} (hZX : ‖Z - X‖ ≤ β) (m : Fin M) :
    hX.isHermitian.minEigenvalue - β ≤ sortedEig hZ.isHermitian m ∧
      sortedEig hZ.isHermitian m ≤ hX.isHermitian.maxEigenvalue + β := by
  have hweyl := abs_sortedEig_sub_le_l2_opNorm hZ.isHermitian hX.isHermitian m
  have hmin := minEigenvalue_le_sortedEig hX.isHermitian m
  exact ⟨by linarith [(abs_le.mp hweyl).1],
    by linarith [(abs_le.mp hweyl).2, sortedEig_le_maxEigenvalue hX.isHermitian m]⟩

/-- For $X \in \mathbb{HPD}^M$ and $\beta < \lambda_1(X)$, the ball
$\{Z \in \mathbb{HPD}^M : \|Z - X\|_{2 \to 2} \le \beta\}$ is compact. -/
theorem isCompact_posDef_opNormBall {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) {β : ℝ}
    (hβ : β < hX.isHermitian.minEigenvalue) :
    IsCompact {Z : Matrix (Fin M) (Fin M) ℂ | Z.PosDef ∧ ‖Z - X‖ ≤ β} :=
  isCompact_of_closed_in_posDef_of_eig_bounds (fun _ hZ ↦ hZ.1)
    (isClosed_preimage_posDef_le ((continuous_id.sub continuous_const).norm.continuousOn) β)
    (hX.isHermitian.minEigenvalue - β) (hX.isHermitian.maxEigenvalue + β) (sub_pos.mpr hβ)
    (fun _ hZ ↦ sortedEig_zero hZ.1.isHermitian ▸ (opNormBall_ev_bound hX hZ.1 hZ.2 0).1)
    (fun _ hZ ↦ sortedEig_last hZ.1.isHermitian ▸ (opNormBall_ev_bound hX hZ.1 hZ.2 _).2)

/-- Subspace formulation: for $X \in \mathbb{HPD}^M$ and $\beta < \lambda_1(X)$, the ball
$\{Z \in \mathbb{HPD}^M : \|Z - X\|_{2 \to 2} \le \beta\}$ is compact in $\mathbb{HPD}^M$. -/
theorem isCompact_posDef_subtype_opNormBall {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef)
    {β : ℝ} (hβ : β < hX.isHermitian.minEigenvalue) :
    IsCompact {Z : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} | ‖Z.1 - X‖ ≤ β} := by
  rw [Subtype.isCompact_iff, show Subtype.val ''
      {Z : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} | ‖Z.1 - X‖ ≤ β} =
      {Z : Matrix (Fin M) (Fin M) ℂ | Z.PosDef ∧ ‖Z - X‖ ≤ β} by
    ext Z; simp only [mem_image, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨A, hA, hAX, hAZ⟩ ↦ hAZ ▸ ⟨hA, hAX⟩, fun ⟨hZ, hZX⟩ ↦ ⟨Z, hZ, hZX, rfl⟩⟩]
  exact isCompact_posDef_opNormBall hX hβ

/-! ### 4. Quantitative Continuity of the Objective in $W$ -/

private lemma sqrt_cond_mul_ratio_le_one {X W : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef)
    (hW : W.PosDef) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue)
    (hWX : ‖W - X‖ ≤ β) :
    Real.sqrt (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) *
      Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) ≤ 1 := by
  have hW_min := hW.minEigenvalue_pos
  have hW_max := le_trans hW_min.le hW.isHermitian.minEigenvalue_le_maxEigenvalue
  have hadd := add_pos (lt_of_lt_of_le hX.minEigenvalue_pos
    hX.isHermitian.minEigenvalue_le_maxEigenvalue) hβ_pos
  have hW_lo : hX.isHermitian.minEigenvalue - β ≤ hW.isHermitian.minEigenvalue :=
    sortedEig_zero hW.isHermitian ▸ (opNormBall_ev_bound hX hW hWX 0).1
  have hW_hi : hW.isHermitian.maxEigenvalue ≤ hX.isHermitian.maxEigenvalue + β :=
    sortedEig_last hW.isHermitian ▸ (opNormBall_ev_bound hX hW hWX _).2
  rw [← Real.sqrt_mul (div_nonneg hW_max hW_min.le), ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by
    rw [div_mul_div_comm, div_le_one (mul_pos hW_min hadd), mul_comm hW.isHermitian.minEigenvalue]
    exact mul_le_mul hW_hi hW_lo (sub_pos.mpr hβ_lt).le hadd.le)

/-- Explicit perturbation modulus
$\delta_3(\varepsilon) := \min\{\lambda_1(X)\sqrt{(\lambda_1(X) - \beta)/(\lambda_M(X) + \beta)}\,
\delta_1(\varepsilon / M),\, \beta\}$ controlling $f(X, W) \le M g(1) + \varepsilon$. -/
def niceDelta3 (δ₁ : ℝ → ℝ) {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) (β ε : ℝ) : ℝ :=
  min (hX.isHermitian.minEigenvalue *
    Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
    δ₁ (ε / (M : ℝ))) β

theorem niceDelta3_def (δ₁ : ℝ → ℝ) {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) (β ε : ℝ) :
    niceDelta3 δ₁ hX β ε = min (hX.isHermitian.minEigenvalue *
      Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
      δ₁ (ε / (M : ℝ))) β := by rfl

/-- Positivity of `niceDelta3` when $0 < \beta < \lambda_1(X)$ and $\varepsilon > 0$. -/
theorem niceDelta3_pos {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ} (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂)
    {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) {β ε : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue) (hε : 0 < ε) :
    0 < niceDelta3 δ₁ hX β ε := by
  rw [niceDelta3_def]
  have hX_max := lt_of_lt_of_le hX.minEigenvalue_pos hX.isHermitian.minEigenvalue_le_maxEigenvalue
  exact lt_min (mul_pos (mul_pos hX.minEigenvalue_pos
    (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hβ_lt) (add_pos hX_max hβ_pos))))
    (hg.δ₁_pos (div_pos hε (Nat.cast_pos.mpr (NeZero.pos M))))) hβ_pos

/-- Quantitative continuity of $W \mapsto f(X, W)$ around $X$: whenever $W \in \mathbb{HPD}^M$
satisfies $\|X - W\|_{2 \to 2} \le \delta_3(\varepsilon)$, $f(X, W) \le M g(1) + \varepsilon$. -/
theorem covEstimatorObj_le_of_opNorm_le_niceDelta3 {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {X W : Matrix (Fin M) (Fin M) ℂ}
    (hX : X.PosDef) (hW : W.PosDef) {β ε : ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < hX.isHermitian.minEigenvalue) (hε : 0 < ε)
    (hXW : ‖X - W‖ ≤ niceDelta3 δ₁ hX β ε) : covEstimatorObj g X W ≤ (M : ℝ) * g 1 + ε := by
  rw [niceDelta3_def] at hXW
  have hWX_β : ‖W - X‖ ≤ β := norm_sub_rev X W ▸ le_trans hXW (min_le_right _ _)
  set r : ℝ := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
  have hXW_1 : ‖X - W‖ ≤ hX.isHermitian.minEigenvalue * r * δ₁ (ε / (M : ℝ)) :=
    le_trans hXW (min_le_left _ _)
  have hX_min := hX.minEigenvalue_pos
  have hW_max := le_trans hW.minEigenvalue_pos.le hW.isHermitian.minEigenvalue_le_maxEigenvalue
  have hfac : 1 - sandwichMatrix X W = CFC.sqrt W * X⁻¹ * (X - W) * (CFC.sqrt W)⁻¹ := by
    have hX_det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
    have : 0 ≤ W := hW.posSemidef.nonneg; symm
    calc CFC.sqrt W * X⁻¹ * (X - W) * (CFC.sqrt W)⁻¹
        = CFC.sqrt W * (X⁻¹ * X - X⁻¹ * (CFC.sqrt W * CFC.sqrt W)) * (CFC.sqrt W)⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self W]; simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = 1 - sandwichMatrix X W := by
            rw [Matrix.nonsing_inv_mul X hX_det, sandwichMatrix_def]
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc,
              sqrt_mul_inv_sqrt hW]
  have hnorm_sand : ‖1 - sandwichMatrix X W‖ ≤
      Real.sqrt (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) *
        hX.isHermitian.minEigenvalue⁻¹ * ‖X - W‖ := by
    rw [hfac]; refine (norm_mul4_le _ _ _ _).trans_eq ?_
    rw [norm_sqrt_eq_sqrt_maxEigenvalue hW, hX.l2_opNorm_inv_eq_inv_minEigenvalue,
      norm_inv_sqrt_eq_inv_sqrt_minEigenvalue hW, Real.sqrt_div hW_max, div_eq_mul_inv]; ring
  have hr_mul := sqrt_cond_mul_ratio_le_one hX hW hβ_pos hβ_lt hWX_β
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hnorm_le_δ₁ : ‖1 - sandwichMatrix X W‖ ≤ δ₁ (ε / (M : ℝ)) := by
    refine (hnorm_sand.trans (mul_le_mul_of_nonneg_left hXW_1 (by positivity))).trans ?_
    have hinv := inv_mul_cancel₀ hX_min.ne'
    rw [show Real.sqrt (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) *
        hX.isHermitian.minEigenvalue⁻¹ * (hX.isHermitian.minEigenvalue * r * δ₁ (ε / (M : ℝ))) =
        (Real.sqrt (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) * r) *
          δ₁ (ε / (M : ℝ)) by linear_combination (Real.sqrt (hW.isHermitian.maxEigenvalue /
            hW.isHermitian.minEigenvalue) * r * δ₁ (ε / (M : ℝ))) * hinv]
    exact (mul_le_mul_of_nonneg_right hr_mul (hg.δ₁_pos (div_pos hε hM_pos)).le).trans_eq
      (one_mul _)
  have hS := isHermitian_sandwichMatrix hX.isHermitian W
  rw [covEstimatorObj_of_isHermitian g hS]
  refine (Finset.sum_le_sum fun m _ ↦ (show g (sortedEig hS m) ≤ g 1 + ε / (M : ℝ) from by
    have heig : |sortedEig hS m - 1| ≤ δ₁ (ε / (M : ℝ)) := by
      rw [← sortedEig_one m, abs_sub_comm]
      exact (abs_sortedEig_sub_le_l2_opNorm isHermitian_one hS m).trans hnorm_le_δ₁
    linarith [(abs_le.mp (hg.cont_around_one (div_pos hε hM_pos)
      (sortedEig_pos_of_posDef (posDef_sandwichMatrix hX hW) m) heig)).2])).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp

/-- Existential perturbation-modulus formulation for $W \mapsto f(X, W)$ around
$X \in \mathbb{HPD}^M$. -/
theorem exists_covEstimatorObj_continuity_modulus {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) :
    ∃ δ₃ : ℝ → ℝ, (∀ ε > 0, 0 < δ₃ ε) ∧
      ∀ ε > 0, ∀ W : Matrix (Fin M) (Fin M) ℂ, W.PosDef →
        ‖X - W‖ ≤ δ₃ ε → covEstimatorObj g X W ≤ (M : ℝ) * g 1 + ε :=
  ⟨fun ε ↦ niceDelta3 δ₁ hX (hX.isHermitian.minEigenvalue / 2) ε,
    fun _ hε ↦ niceDelta3_pos hg hX (half_pos hX.minEigenvalue_pos)
      (half_lt_self hX.minEigenvalue_pos) hε,
    fun _ hε _ hW hXW ↦ covEstimatorObj_le_of_opNorm_le_niceDelta3 hg hX hW
      (half_pos hX.minEigenvalue_pos) (half_lt_self hX.minEigenvalue_pos) hε hXW⟩

/-! ### 5. Robustness of Covariance Estimators for Sufficiently Nice Tuples -/

private lemma maxEigenvalue_congr_aux {A B : Matrix (Fin M) (Fin M) ℂ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl
private lemma opNorm_sub_one_le_of_abs_sortedEig_sub_one_le {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.IsHermitian) {c : ℝ} (h : ∀ m : Fin M, |sortedEig hS m - 1| ≤ c) : ‖S - 1‖ ≤ c := by
  have hI : (1 : Matrix (Fin M) (Fin M) ℂ).IsHermitian := isHermitian_one; have hS1 := hS.sub hI
  have hmin_eq : hS1.minEigenvalue = sortedEig hS 0 - 1 := by
    rw [sortedEig_zero]; refine le_antisymm ?_ ?_
    · have hle := hS1.le_minEigenvalue_add hI
      rw [(hS1.add hI).minEigenvalue_congr (sub_add_cancel S 1) hS,
        IsHermitian.minEigenvalue_one] at hle; linarith
    · have hle := hS.le_minEigenvalue_add hI.neg
      rw [(hS.add hI.neg).minEigenvalue_congr (sub_eq_add_neg S 1).symm hS1,
        hI.minEigenvalue_neg, IsHermitian.maxEigenvalue_one] at hle; linarith
  have hmax_eq : hS1.maxEigenvalue =
      sortedEig hS ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ - 1 := by
    rw [sortedEig_last]; refine le_antisymm ?_ ?_
    · have hle := hS.maxEigenvalue_add_le hI.neg
      rw [maxEigenvalue_congr_aux (sub_eq_add_neg S 1).symm (hS.add hI.neg) hS1,
        hI.maxEigenvalue_neg, IsHermitian.minEigenvalue_one] at hle; linarith
    · have hle := hS1.maxEigenvalue_add_le hI
      rw [maxEigenvalue_congr_aux (sub_add_cancel S 1) (hS1.add hI) hS,
        IsHermitian.maxEigenvalue_one] at hle; linarith
  rw [hS1.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, hmin_eq, hmax_eq]
  exact max_le (h 0) (h _)

/-- Explicit robustness modulus $\delta(\varepsilon)$ for $(g, g_1, g_2, \delta_1, \delta_2)$,
$X \in \mathbb{HPD}^M$, $0 < \beta < \lambda_1(X)$, and $\eta > 0$. -/
def niceRobustDelta (g g₁ g₂ δ₁ δ₂ : ℝ → ℝ) {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef)
    (β η ε : ℝ) : ℝ :=
  let r := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
  min (min (hX.isHermitian.minEigenvalue * r *
      δ₁ ((M : ℝ)⁻¹ * δ₂ ((1 / (2 * hX.isHermitian.maxEigenvalue)) * r *
        (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε))) ((1 / 2 : ℝ) * ε))
    (min (hX.isHermitian.minEigenvalue * r * δ₁ (η / (M : ℝ))) β)

theorem niceRobustDelta_def (g g₁ g₂ δ₁ δ₂ : ℝ → ℝ) {X : Matrix (Fin M) (Fin M) ℂ}
    (hX : X.PosDef) (β η ε : ℝ) :
    niceRobustDelta g g₁ g₂ δ₁ δ₂ hX β η ε =
      let r := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
      min (min (hX.isHermitian.minEigenvalue * r *
          δ₁ ((M : ℝ)⁻¹ * δ₂ ((1 / (2 * hX.isHermitian.maxEigenvalue)) * r *
            (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε))) ((1 / 2 : ℝ) * ε))
        (min (hX.isHermitian.minEigenvalue * r * δ₁ (η / (M : ℝ))) β) := by rfl

/-- Positivity of `niceRobustDelta` for $0 < \beta < \lambda_1(X)$, $\eta > 0$, and
$\varepsilon > 0$. -/
theorem niceRobustDelta_pos {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ} (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂)
    {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) {β η ε : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue) (hη : 0 < η) (hε : 0 < ε) :
    0 < niceRobustDelta g g₁ g₂ δ₁ δ₂ hX β η ε := by
  rw [niceRobustDelta_def]
  have hX_min := hX.minEigenvalue_pos
  have hX_max := lt_of_lt_of_le hX_min hX.isHermitian.minEigenvalue_le_maxEigenvalue
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M); have hy : g 1 ≤ g 1 + η := by linarith
  have hr := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hβ_lt) (add_pos hX_max hβ_pos))
  have hg₁ := (hg.g₁_mem hy).1; have hg₂ := lt_of_lt_of_le zero_lt_one (hg.g₂_mem hy)
  have hδ₂ := hg.δ₂_pos (show 0 < (1 / (2 * hX.isHermitian.maxEigenvalue)) *
    Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
    (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε by positivity)
  exact lt_min (lt_min (mul_pos (mul_pos hX_min hr) (hg.δ₁_pos (by positivity))) (by positivity))
    (lt_min (mul_pos (mul_pos hX_min hr) (hg.δ₁_pos (div_pos hη hM))) hβ_pos)

/-- Quantitative estimation-error bound for sufficiently nice tuples: if $X \in \mathcal{H}
\subseteq \mathbb{HPD}^M$, $0 < \beta < \lambda_1(X)$, $\eta > 0$, $\varepsilon > 0$, and
$\|W - X\|_{2 \to 2} \le \delta(\varepsilon)$, every minimizer $Z \in \mathcal{H}$ of
$Z' \mapsto f(Z', W)$ over $\mathcal{H}$ obeys $\|X - Z\|_{2 \to 2} \le \varepsilon$. -/
theorem opNorm_sub_le_of_niceRobustDelta {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {H : Set (Matrix (Fin M) (Fin M) ℂ)}
    (hH_sub : H ⊆ {A | A.PosDef}) {X W Z : Matrix (Fin M) (Fin M) ℂ} (hX_mem : X ∈ H)
    (hW : W.PosDef) {β η ε : ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < (hH_sub hX_mem).isHermitian.minEigenvalue) (hη : 0 < η) (hε : 0 < ε)
    (hWX : ‖W - X‖ ≤ niceRobustDelta g g₁ g₂ δ₁ δ₂ (hH_sub hX_mem) β η ε)
    (hZ_mem : Z ∈ H) (hZ_min : IsMinOn (fun Z' ↦ covEstimatorObj g Z' W) H Z) : ‖X - Z‖ ≤ ε := by
  set hX : X.PosDef := hH_sub hX_mem; have hZ : Z.PosDef := hH_sub hZ_mem
  set r : ℝ := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
  set ε' : ℝ := (1 / (2 * hX.isHermitian.maxEigenvalue)) * r * (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε
  have hX_max := lt_of_lt_of_le hX.minEigenvalue_pos hX.isHermitian.minEigenvalue_le_maxEigenvalue
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hβ_lt) (add_pos hX_max hβ_pos))
  have hy_η : g 1 ≤ g 1 + η := by linarith
  have hg₁_pos := (hg.g₁_mem hy_η).1; have hg₂_pos := lt_of_lt_of_le zero_lt_one (hg.g₂_mem hy_η)
  have hε'_pos : 0 < ε' := by positivity
  rw [niceRobustDelta_def] at hWX
  have hXW_1 : ‖X - W‖ ≤ hX.isHermitian.minEigenvalue * r * δ₁ ((M : ℝ)⁻¹ * δ₂ ε') :=
    norm_sub_rev W X ▸ le_trans hWX (le_trans (min_le_left _ _) (min_le_left _ _))
  have hXW_half : ‖X - W‖ ≤ (1 / 2 : ℝ) * ε :=
    norm_sub_rev W X ▸ le_trans hWX (le_trans (min_le_left _ _) (min_le_right _ _))
  have hXW_η : ‖X - W‖ ≤ hX.isHermitian.minEigenvalue * r * δ₁ (η / (M : ℝ)) :=
    norm_sub_rev W X ▸ le_trans hWX (le_trans (min_le_right _ _) (min_le_left _ _))
  have hWX_β : ‖W - X‖ ≤ β := le_trans hWX (le_trans (min_le_right _ _) (min_le_right _ _))
  have hXW_β : ‖X - W‖ ≤ β := norm_sub_rev X W ▸ hWX_β
  have hfZW_ε' : covEstimatorObj g Z W ≤ (M : ℝ) * g 1 + δ₂ ε' :=
    (hZ_min hX_mem).trans (covEstimatorObj_le_of_opNorm_le_niceDelta3 hg hX hW hβ_pos hβ_lt
      (hg.δ₂_pos hε'_pos)
      (by rw [niceDelta3_def, ← inv_mul_eq_div (M : ℝ) (δ₂ ε')]; exact le_min hXW_1 hXW_β))
  have hnorm_S1 : ‖sandwichMatrix Z W - 1‖ ≤ ε' :=
    opNorm_sub_one_le_of_abs_sortedEig_sub_one_le (isHermitian_sandwichMatrix hZ.isHermitian W)
      fun m ↦ hg.explicit_minimizer hε'_pos
        (sortedEig_pos_of_posDef (posDef_sandwichMatrix hZ hW) m)
        (by linarith [apply_sortedEig_le_of_covEstimatorObj_le hg hZ hW hfZW_ε' m])
  have hWZ_fac : W - Z = Z * (CFC.sqrt W)⁻¹ * (sandwichMatrix Z W - 1) * CFC.sqrt W := by
    have hZ_det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ.isUnit
    have : 0 ≤ W := hW.posSemidef.nonneg; symm
    rw [sandwichMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc Z (CFC.sqrt W)⁻¹ (CFC.sqrt W), inv_sqrt_mul_sqrt hW, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt W)⁻¹, inv_sqrt_mul_sqrt hW, Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self W, ← Matrix.mul_assoc Z Z⁻¹, Matrix.mul_nonsing_inv Z hZ_det,
      Matrix.one_mul]
  have hW_max := le_trans hW.minEigenvalue_pos.le hW.isHermitian.minEigenvalue_le_maxEigenvalue
  have hWZ_1 : ‖W - Z‖ ≤ hZ.isHermitian.maxEigenvalue *
      Real.sqrt (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) * ε' := by
    rw [hWZ_fac]; refine (norm_mul4_le _ _ _ _).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnorm_S1 (by positivity)) (norm_nonneg _)).trans_eq ?_)
    rw [hZ.posSemidef.l2_opNorm_eq_maxEigenvalue, norm_inv_sqrt_eq_inv_sqrt_minEigenvalue hW,
      norm_sqrt_eq_sqrt_maxEigenvalue hW, Real.sqrt_div hW_max, div_eq_mul_inv]; ring
  have hr_mul := sqrt_cond_mul_ratio_le_one hX hW hβ_pos hβ_lt hWX_β
  have hZ_max_nn := le_trans hZ.minEigenvalue_pos.le hZ.isHermitian.minEigenvalue_le_maxEigenvalue
  have hWZ_2 : ‖W - Z‖ ≤ (1 / 2 : ℝ) *
      (hZ.isHermitian.maxEigenvalue / hX.isHermitian.maxEigenvalue) *
      (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε :=
    (hWZ_1.trans_eq (by dsimp only [ε']; ring : hZ.isHermitian.maxEigenvalue *
      Real.sqrt (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) * ε' =
      (Real.sqrt (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) * r) *
        ((1 / 2 : ℝ) * (hZ.isHermitian.maxEigenvalue / hX.isHermitian.maxEigenvalue) *
          (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε))).trans
      ((mul_le_mul_of_nonneg_right hr_mul (by positivity)).trans_eq (one_mul _))
  have hfXW_η := covEstimatorObj_le_of_opNorm_le_niceDelta3 hg hX hW hβ_pos hβ_lt hη
    (le_min hXW_η hXW_β)
  have hγ_η : (M : ℝ) * g 1 ≤ (M : ℝ) * g 1 + η := by linarith
  have hγ_sub : (M : ℝ) * g 1 + η - ((M : ℝ) - 1) * g 1 = g 1 + η := by ring
  have hZ_hi : hZ.isHermitian.maxEigenvalue ≤ hW.isHermitian.maxEigenvalue / g₁ (g 1 + η) := by
    rw [← sortedEig_last hZ.isHermitian, ← hγ_sub]
    exact (levelSet_ev_bound_one hg hH_sub hW hγ_η hZ_mem ((hZ_min hX_mem).trans hfXW_η) _).2
  have hW_hi_η : hW.isHermitian.maxEigenvalue ≤ hX.isHermitian.maxEigenvalue * g₂ (g 1 + η) := by
    rw [← sortedEig_last hW.isHermitian, ← hγ_sub]
    exact (levelSet_ev_bound_two hg hX hW hγ_η hfXW_η _).2
  have hZ_X_bound := hZ_hi.trans
    ((div_le_div_of_nonneg_right hW_hi_η hg₁_pos.le).trans_eq (mul_div_assoc _ _ _))
  have hWZ_half : ‖W - Z‖ ≤ (1 / 2 : ℝ) * ε := by
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hZ_X_bound hX_max.le)
      (show 0 ≤ (1 / 2 : ℝ) * (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε by positivity)
    have hsimp : ((hX.isHermitian.maxEigenvalue * (g₂ (g 1 + η) / g₁ (g 1 + η))) /
        hX.isHermitian.maxEigenvalue) *
        ((1 / 2 : ℝ) * (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε) = (1 / 2 : ℝ) * ε := by field_simp
    linarith
  exact (norm_sub_le_norm_sub_add_norm_sub X W Z).trans
    ((add_le_add hXW_half hWZ_half).trans_eq (by ring))

/-- Existential robustness theorem for sufficiently nice tuples on $\mathcal{H} \subseteq
\mathbb{HPD}^M$ closed in $\mathbb{HPD}^M$. -/
theorem exists_robust_modulus_of_sufficientlyNice {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {H : Set (Matrix (Fin M) (Fin M) ℂ)}
    (hH_sub : H ⊆ {A | A.PosDef})
    (hH_closed : IsClosed ((Subtype.val : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} → _) ⁻¹' H))
    {X : Matrix (Fin M) (Fin M) ℂ} (hX_mem : X ∈ H) {β η : ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < (hH_sub hX_mem).isHermitian.minEigenvalue) (hη : 0 < η) :
    ∃ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) ∧
      ∀ ε > 0, ∀ W : Matrix (Fin M) (Fin M) ℂ, W.PosDef → ‖W - X‖ ≤ δ ε →
        (∃ Z ∈ H, IsMinOn (fun Z' ↦ covEstimatorObj g Z' W) H Z) ∧
        ∀ Z ∈ H, IsMinOn (fun Z' ↦ covEstimatorObj g Z' W) H Z → ‖X - Z‖ ≤ ε :=
  ⟨fun ε ↦ niceRobustDelta g g₁ g₂ δ₁ δ₂ (hH_sub hX_mem) β η ε,
    fun _ hε ↦ niceRobustDelta_pos hg (hH_sub hX_mem) hβ_pos hβ_lt hη hε,
    fun _ hε _ hW hWX ↦ ⟨exists_covEstimator_minimizer hg hH_sub hH_closed ⟨X, hX_mem⟩ hW,
      fun _ hZ_mem hZ_min ↦ opNorm_sub_le_of_niceRobustDelta hg hH_sub hX_mem hW hβ_pos hβ_lt hη hε
        hWX hZ_mem hZ_min⟩⟩

end SufficientlyNiceResults
end Papers.arxiv_2510_07044
