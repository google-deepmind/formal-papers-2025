module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "Universal Solution to
   Kronecker Product Decomposition", arXiv:2509.22373, https://arxiv.org/abs/2509.22373.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding
import Mathlib.Algebra.Order.Chebyshev

/-!
# Real Segre Cone Closedness, Alternating Least Squares, and Greedy Rank-One Deflation

Real analytical and optimization layer for best rank-one tensor approximation (NKP), stepwise
vector approximation (SVA / ALS), and greedy rank-one deflation inside `namespace Matrix`, reusing
`Matrix.outerProd`, `Matrix.modeContract`, `Matrix.frobeniusInner`, `Matrix.frobeniusNorm`,
`Matrix.lexVecEquiv`, and `Matrix.iteratedSemiTensorVec`.

## Main declarations

* `Matrix.isClosed_range_outerProd_real`, `Matrix.isClosed_range_iteratedSemiTensorVec_real`,
  `Matrix.exists_best_outerProd_approx`, `Matrix.exists_best_iteratedSemiTensorVec_approx`:
  closedness of the real Segre cone and unconditional existence of best rank-one approximations.
* `Matrix.modeOtherSqNorm`, `Matrix.modeDesignMatrix`, `Matrix.svaResidualSq`,
  `Matrix.svaModeUpdate`, `Matrix.svaPartialSweep`, `Matrix.svaSweep`, `Matrix.svaIter`,
  `Matrix.normal_eq_iff_isModeMinimizer`, `Matrix.tendsto_svaResidualSq_svaIter`,
  `Matrix.tendsto_frobeniusNorm_svaIter_sub_zero`: exact modewise least-squares normal equations
  and unconditional convergence of cyclic SVA / ALS.
* `Matrix.bestOuterProdFactor`, `Matrix.greedyResidual`, `Matrix.greedyFactor`,
  `Matrix.sq_frobeniusNorm_greedyResidual_le`, `Matrix.tendsto_frobeniusNorm_greedyResidual_zero`:
  greedy rank-one deflation with geometric squared-norm decay and convergence to zero.

tex`, Section
`\label{sec:la-stp}`, Subsection `\label{subsec:la-stp-alternating-ls}` (Daizhan Cheng, *A
Numerical Solution to KPD*, `arXiv:2603.14612`):
* `\label{thm:la-stp-segre-closed}`: `isClosed_range_outerProd_real`,
  `isClosed_range_iteratedSemiTensorVec_real`, `exists_best_outerProd_approx`,
  `exists_best_iteratedSemiTensorVec_approx`, `exists_best_iteratedSemiTensorVec_sqrt_approx`.
* `\label{def:la-stp-sva}`: `modeOtherSqNorm`, `modeDesignMatrix`, `svaResidualSq`,
  `svaModeUpdate`, `svaPartialSweep`, `svaSweep`, `svaIter`.
* `\label{prop:la-stp-mode-opt}`: `modeDesignMatrix_mulVec_eq`, `modeDesignMatrix_mulVec_self`,
  `transpose_modeDesignMatrix_mul_self`, `transpose_modeDesignMatrix_mulVec_eq_modeContract`,
  `svaResidualSq_eq_sq_frobeniusNorm`, `svaResidualSq_update_eq`,
  `svaResidualSq_update_eq_add_sqNorm`, `svaResidualSq_sub_svaModeUpdate`,
  `svaResidualSq_svaModeUpdate_le`, `svaResidualSq_svaModeUpdate_le_update`,
  `normal_eq_iff_isModeMinimizer`, `svaModeUpdate_eq_self_iff`,
  `isModeMinimizer_iff_eq_svaModeUpdate_of_ne_zero`.
* `\label{thm:la-stp-sva-convergence}`: `svaResidualSq_sub_svaSweep`, `svaResidualSq_svaSweep_le`,
  `sqNorm_svaSweep_sub_le`, `antitone_svaResidualSq_svaIter`, `tendsto_svaResidualSq_svaIter`,
  `tendsto_sqNorm_svaIter_sub_zero`, `tendsto_frobeniusNorm_svaIter_sub_zero`,
  `exists_svaIter_step_frobeniusNorm_lt`.
* `\label{thm:la-stp-greedy-deflation}`: `frobeniusInner_sub_best_outerProd_eq_zero`,
  `sq_frobeniusNorm_sub_best_outerProd`, `sq_frobeniusNorm_sub_best_outerProd_le`,
  `bestOuterProdFactor`, `greedyResidual`, `greedyFactor`, `greedyResidual_eq_sub_sum`,
  `frobeniusInner_greedyResidual_succ`, `sq_frobeniusNorm_greedyResidual_succ`,
  `sq_frobeniusNorm_greedyResidual_le`, `tendsto_frobeniusNorm_greedyResidual_zero`,
  `exists_greedyResidual_frobeniusNorm_lt`.
* `\label{rem:la-stp-als-witnesses}`: `exists_svaSweep_exact_rank_one_fin_two`,
  `exists_svaSweep_strict_descent_rank_two_fin_two`, `exists_svaSweep_fixed_saddle_fin_two`,
  `exists_zero_dim_not_orthog_best_outerProd`.
-/
public section
namespace Matrix
open Filter Topology

/-! ### 1. Real Segre cone closedness and existence of best rank-one approximation -/
section SegreCone
private lemma continuous_frobeniusNorm {d : ℕ} {n : Fin d → ℕ} :
    Continuous (frobeniusNorm : (((s : Fin d) → Fin (n s)) → ℝ) → ℝ) := by
  rw [show (frobeniusNorm : (((s : Fin d) → Fin (n s)) → ℝ) → ℝ) = fun A ↦
    Real.sqrt (∑ i, A i * A i) from funext fun A ↦ by rw [frobeniusNorm_def, frobeniusInner_def]]
  exact Real.continuous_sqrt.comp <|
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_apply i)

private lemma continuous_outerProd {d : ℕ} {n : Fin d → ℕ} :
    Continuous (outerProd : ((s : Fin d) → Fin (n s) → ℝ) → ((s : Fin d) → Fin (n s)) → ℝ) := by
  rw [show (outerProd : ((s : Fin d) → Fin (n s) → ℝ) → _) = fun x θ ↦ ∏ s, x s (θ s) from
    funext fun x ↦ funext fun θ ↦ outerProd_apply x θ]
  exact continuous_pi fun θ ↦
    continuous_finsetProd _ fun s _ ↦ (continuous_apply (θ s)).comp (continuous_apply s)

private lemma dotProduct_self_nonneg_real {α : Type*} [Fintype α] (v : α → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma isCompact_unitSphere_real {m : ℕ} : IsCompact {v : Fin m → ℝ | v ⬝ᵥ v = 1} := by
  refine (isCompact_closedBall (0 : Fin m → ℝ) 1).of_isClosed_subset (isClosed_singleton.preimage <|
    continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul (continuous_apply j)) fun v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j; rw [Real.norm_eq_abs]
  have hsq : (v j) ^ 2 ≤ 1 := by
    rw [sq]; exact (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i))
      (Finset.mem_univ j)).trans_eq (Set.mem_ofPred_eq.mp hv)
  nlinarith [sq_abs (v j), abs_nonneg (v j)]

/-- Closedness of the real Segre cone `Set.range outerProd` for every `d : ℕ` and shape `n`. -/
theorem isClosed_range_outerProd_real {d : ℕ} (n : Fin d → ℕ) : IsClosed (Set.range
    (outerProd : ((s : Fin d) → Fin (n s) → ℝ) → ((s : Fin d) → Fin (n s)) → ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine (show Set.range (outerProd : ((s : Fin 0) → Fin (n s) → ℝ) → _) = {1} by
      ext A; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h ▸ funext fun _ ↦ by simp [outerProd_apply],
        fun hA ↦ ⟨fun s ↦ Fin.elim0 s, hA ▸ funext fun _ ↦ by simp [outerProd_apply]⟩⟩) ▸
      isClosed_singleton
  · refine IsSeqClosed.isClosed fun a A ha hlim ↦ ?_
    by_cases hA : A = 0
    · exact ⟨0, by rw [hA]; ext θ; simp [outerProd_apply, hd.ne']⟩
    · have hnormA : 0 < frobeniusNorm A := lt_of_le_of_ne (frobeniusNorm_nonneg A)
        (Ne.symm (by simpa [frobeniusNorm_eq_zero] using hA))
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((continuous_frobeniusNorm.continuousAt.tendsto.comp
        hlim).eventually (eventually_gt_nhds hnormA))
      choose x hx using fun k ↦ ha (k + N)
      have hfac_pos : ∀ k s, 0 < Real.sqrt (x k s ⬝ᵥ x k s) := fun k s ↦
        (Real.sqrt_nonneg _).lt_of_ne' fun h0 ↦ (hN (k + N) (Nat.le_add_left N k)).ne' <| by
          change frobeniusNorm (a (k + N)) = 0; rw [← hx k, frobeniusNorm_outerProd]
          exact Finset.prod_eq_zero (Finset.mem_univ s) h0
      let v : ℕ → (s : Fin d) → Fin (n s) → ℝ := fun k s ↦ (Real.sqrt (x k s ⬝ᵥ x k s))⁻¹ • x k s
      have hv_mem : ∀ k, v k ∈ Set.pi Set.univ fun s ↦ {w : Fin (n s) → ℝ | w ⬝ᵥ w = 1} :=
        fun k s _ ↦ by
          simp only [Set.mem_ofPred_eq, v, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          set r := Real.sqrt (x k s ⬝ᵥ x k s); have hr : r ≠ 0 := (hfac_pos k s).ne'
          have hsq : x k s ⬝ᵥ x k s = r * r :=
            (Real.mul_self_sqrt (dotProduct_self_nonneg_real (x k s))).symm
          rw [hsq]; field_simp [hr]
      obtain ⟨u, _, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_univ_pi fun _ ↦ isCompact_unitSphere_real).tendsto_subseq hv_mem
      have ha_sub : Tendsto (fun k ↦ a (φ k + N)) atTop (nhds A) :=
        ((tendsto_add_atTop_iff_nat N).mpr hlim).comp hφ_mono.tendsto_atTop
      have hscale : ∀ k, frobeniusNorm (a (k + N)) • outerProd (v k) = a (k + N) := fun k ↦ by
        ext θ; rw [← hx k]; simp only [Pi.smul_apply, smul_eq_mul, outerProd_apply,
          frobeniusNorm_outerProd, v, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun s _ ↦ by
          rw [← mul_assoc, mul_inv_cancel₀ (hfac_pos k s).ne', one_mul]
      have hsub_lim := ((continuous_frobeniusNorm.continuousAt.tendsto.comp ha_sub).smul
        (continuous_outerProd.continuousAt.tendsto.comp hφ_lim)).congr fun k ↦ hscale (φ k)
      exact ⟨Function.update u ⟨0, hd⟩ (frobeniusNorm A • u ⟨0, hd⟩), by
        rw [outerProd_update_smul, Function.update_eq_self, ← tendsto_nhds_unique ha_sub hsub_lim]⟩

/-- Closedness of the real vectorized Segre cone `Set.range iteratedSemiTensorVec`. -/
theorem isClosed_range_iteratedSemiTensorVec_real {d : ℕ} (n : Fin d → ℕ) : IsClosed (Set.range
    (iteratedSemiTensorVec : ((s : Fin d) → Fin (n s) → ℝ) → Fin (∏ s, n s) → ℝ)) := by
  have heq : Set.range (iteratedSemiTensorVec : ((s : Fin d) → Fin (n s) → ℝ) → _) =
      (lexVecEquiv n ℝ).symm ⁻¹' Set.range (outerProd : ((s : Fin d) → Fin (n s) → ℝ) → _) := by
    ext V; simp only [Set.mem_range, Set.mem_preimage]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx ▸ (lexVecEquiv_symm_iteratedSemiTensorVec x).symm⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, by rw [iteratedSemiTensorVec_def, hx, LinearEquiv.apply_symm_apply]⟩⟩
  refine heq ▸ (isClosed_range_outerProd_real n).preimage ?_
  rw [show ((lexVecEquiv n ℝ).symm : (Fin (∏ s, n s) → ℝ) → _) =
    fun v i ↦ v (lexMultiIndexEquiv n i) from
    funext fun v ↦ funext fun i ↦ lexVecEquiv_symm_apply n v i]
  exact continuous_pi fun i ↦ continuous_apply (lexMultiIndexEquiv n i)

/-- Unconditional existence of a best rank-one `outerProd` Frobenius approximation. -/
theorem exists_best_outerProd_approx {d : ℕ} {n : Fin d → ℕ} (A : ((s : Fin d) → Fin (n s)) → ℝ) :
    ∃ x : (s : Fin d) → Fin (n s) → ℝ, ∀ y : (s : Fin d) → Fin (n s) → ℝ,
      frobeniusNorm (A - outerProd x) ≤ frobeniusNorm (A - outerProd y) := by
  let R := frobeniusNorm (A - outerProd (0 : (s : Fin d) → Fin (n s) → ℝ))
  let K : Set (((s : Fin d) → Fin (n s)) → ℝ) :=
    Set.range (outerProd : ((s : Fin d) → Fin (n s) → ℝ) → _) ∩ {B | frobeniusNorm (A - B) ≤ R}
  have hcont : Continuous (fun B : ((s : Fin d) → Fin (n s)) → ℝ ↦ frobeniusNorm (A - B)) :=
    continuous_frobeniusNorm.comp (continuous_const.sub continuous_id)
  have h0K : outerProd (0 : (s : Fin d) → Fin (n s) → ℝ) ∈ K :=
    ⟨⟨0, rfl⟩, Set.mem_ofPred_eq.mpr le_rfl⟩
  have hK_sub : K ⊆ Metric.closedBall (0 : _) (frobeniusNorm A + R) := fun B hB ↦ by
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (add_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg _))]
    intro i; rw [Real.norm_eq_abs]
    have hBi : |B i| ≤ frobeniusNorm B := by
      have hsq : (B i) ^ 2 ≤ frobeniusNorm B ^ 2 := by
        rw [sq_frobeniusNorm, frobeniusInner_def, sq]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (B j)) (Finset.mem_univ i)
      nlinarith [sq_abs (B i), abs_nonneg (B i), frobeniusNorm_nonneg B]
    have htri : frobeniusNorm B ≤ frobeniusNorm A + frobeniusNorm (A - B) := by
      rw [← frobeniusNorm_neg (A - B)]; conv_lhs => rw [show B = A + -(A - B) by abel]
      exact frobeniusNorm_add_le _ _
    linarith [Set.mem_ofPred_eq.mp hB.2]
  obtain ⟨B, hBK, hBmin⟩ := ((isCompact_closedBall _ _).of_isClosed_subset
    ((isClosed_range_outerProd_real n).inter (isClosed_Iic.preimage hcont)) hK_sub).exists_isMinOn
    ⟨_, h0K⟩ hcont.continuousOn
  obtain ⟨x, rfl⟩ := hBK.1
  exact ⟨x, fun y ↦ if hy : frobeniusNorm (A - outerProd y) ≤ R then
    hBmin ⟨⟨y, rfl⟩, Set.mem_ofPred_eq.mpr hy⟩ else (hBmin h0K).trans (le_of_not_ge hy)⟩

/-- Unconditional existence of a best rank-one `iteratedSemiTensorVec` approximation minimizing
squared Euclidean distance. -/
theorem exists_best_iteratedSemiTensorVec_approx {d : ℕ} {n : Fin d → ℕ}
    (V : Fin (∏ s, n s) → ℝ) : ∃ x : (s : Fin d) → Fin (n s) → ℝ, ∀ y,
      (V - iteratedSemiTensorVec x) ⬝ᵥ (V - iteratedSemiTensorVec x) ≤
        (V - iteratedSemiTensorVec y) ⬝ᵥ (V - iteratedSemiTensorVec y) := by
  obtain ⟨x, hx⟩ := exists_best_outerProd_approx ((lexVecEquiv n ℝ).symm V)
  have hsq : ∀ z : (s : Fin d) → Fin (n s) → ℝ,
      (V - iteratedSemiTensorVec z) ⬝ᵥ (V - iteratedSemiTensorVec z) =
        frobeniusNorm ((lexVecEquiv n ℝ).symm V - outerProd z) ^ 2 := fun z ↦ by
    rw [sq_frobeniusNorm, ← lexVecEquiv_symm_iteratedSemiTensorVec z, ← map_sub,
      frobeniusInner_lexVecEquiv_symm]
  exact ⟨x, fun y ↦ by rw [hsq x, hsq y]; exact pow_le_pow_left₀ (frobeniusNorm_nonneg _) (hx y) 2⟩

/-- Unconditional existence of a best rank-one `iteratedSemiTensorVec` approximation minimizing
Euclidean (`Real.sqrt`) distance. -/
theorem exists_best_iteratedSemiTensorVec_sqrt_approx {d : ℕ} {n : Fin d → ℕ}
    (V : Fin (∏ s, n s) → ℝ) : ∃ x : (s : Fin d) → Fin (n s) → ℝ, ∀ y,
      Real.sqrt ((V - iteratedSemiTensorVec x) ⬝ᵥ (V - iteratedSemiTensorVec x)) ≤
        Real.sqrt ((V - iteratedSemiTensorVec y) ⬝ᵥ (V - iteratedSemiTensorVec y)) :=
  let ⟨x, hx⟩ := exists_best_iteratedSemiTensorVec_approx V; ⟨x, fun y ↦ Real.sqrt_le_sqrt (hx y)⟩
end SegreCone

/-! ### 2. Mode design matrix, Gram identity, and SVA/ALS normal equations -/
section ModeOptimality
variable {d : ℕ} {n : Fin d → ℕ}
section DesignMatrix
variable (x : (s : Fin d) → Fin (n s) → ℝ) (s : Fin d)
/-- Product of squared Euclidean norms of all inactive mode factors `k ≠ s`. -/
def modeOtherSqNorm : ℝ := ∏ k ∈ Finset.univ.erase s, (x k ⬝ᵥ x k)

theorem modeOtherSqNorm_def :
    modeOtherSqNorm x s = ∏ k ∈ Finset.univ.erase s, (x k ⬝ᵥ x k) := by rfl

theorem modeOtherSqNorm_nonneg : 0 ≤ modeOtherSqNorm x s :=
  Finset.prod_nonneg fun k _ ↦ dotProduct_self_nonneg_real (x k)

@[simp, grind =] theorem modeOtherSqNorm_update_self (u : Fin (n s) → ℝ) :
    modeOtherSqNorm (Function.update x s u) s = modeOtherSqNorm x s :=
  Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

@[simp, grind =] theorem modeOtherSqNorm_eq_zero_iff :
    modeOtherSqNorm x s = 0 ↔ ∃ k ≠ s, x k = 0 := by
  rw [modeOtherSqNorm_def, Finset.prod_eq_zero_iff]; simp [dotProduct_self_eq_zero]

theorem modeOtherSqNorm_pos_iff : 0 < modeOtherSqNorm x s ↔ ∀ k ≠ s, x k ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]; simp [modeOtherSqNorm_nonneg, modeOtherSqNorm_eq_zero_iff]

/-- Mode-`s` linear design matrix `M_s(x)` of size `(∏ k, n k) × n s`. -/
def modeDesignMatrix : Matrix (Fin (∏ k, n k)) (Fin (n s)) ℝ := Matrix.of fun i j ↦
  if (lexMultiIndexEquiv n).symm i s = j then
    ∏ k ∈ Finset.univ.erase s, x k ((lexMultiIndexEquiv n).symm i k) else 0

theorem modeDesignMatrix_def : modeDesignMatrix x s = Matrix.of fun i j ↦
    if (lexMultiIndexEquiv n).symm i s = j then
      ∏ k ∈ Finset.univ.erase s, x k ((lexMultiIndexEquiv n).symm i k) else 0 := by rfl

@[simp, grind =] theorem modeDesignMatrix_apply (i : Fin (∏ k, n k)) (j : Fin (n s)) :
    modeDesignMatrix x s i j = if (lexMultiIndexEquiv n).symm i s = j then
      ∏ k ∈ Finset.univ.erase s, x k ((lexMultiIndexEquiv n).symm i k) else 0 := by rfl

@[simp, grind =] theorem modeDesignMatrix_update_self (u : Fin (n s) → ℝ) :
    modeDesignMatrix (Function.update x s u) s = modeDesignMatrix x s := by
  ext i j; simp only [modeDesignMatrix_apply]
  exact if_congr Iff.rfl (Finset.prod_congr rfl fun k hk ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]) rfl

/-- Linear representation of rank-one updating: `modeDesignMatrix x s *ᵥ u` equals
`iteratedSemiTensorVec (Function.update x s u)`. -/
theorem modeDesignMatrix_mulVec_eq (u : Fin (n s) → ℝ) :
    modeDesignMatrix x s *ᵥ u = iteratedSemiTensorVec (Function.update x s u) := by
  ext i; simp only [mulVec, dotProduct, modeDesignMatrix_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, iteratedSemiTensorVec_apply]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ
    (fun k ↦ Function.update x s u k ((lexMultiIndexEquiv n).symm i k)) (Finset.mem_univ s)]
  rw [Function.update_self, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Applying `Matrix.modeDesignMatrix x s` to `x s` recovers `iteratedSemiTensorVec x`. -/
theorem modeDesignMatrix_mulVec_self : modeDesignMatrix x s *ᵥ x s = iteratedSemiTensorVec x := by
  rw [modeDesignMatrix_mulVec_eq, Function.update_eq_self]

/-- Mode-`s` Gram matrix identity: `(modeDesignMatrix x s)ᵀ * modeDesignMatrix x s = c • 1`. -/
theorem transpose_modeDesignMatrix_mul_self :
    (modeDesignMatrix x s)ᵀ * modeDesignMatrix x s =
      modeOtherSqNorm x s • (1 : Matrix (Fin (n s)) (Fin (n s)) ℝ) := by
  have hcol : ∀ j, (fun i ↦ modeDesignMatrix x s i j) =
      iteratedSemiTensorVec (Function.update x s (Pi.single j 1)) := fun j ↦ by
    rw [← modeDesignMatrix_mulVec_eq]; ext i
    simp [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero]
  ext j₁ j₂
  change (fun i ↦ modeDesignMatrix x s i j₁) ⬝ᵥ (fun i ↦ modeDesignMatrix x s i j₂) = _
  rw [hcol j₁, hcol j₂, dotProduct_iteratedSemiTensorVec,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self,
    Function.update_self, show (∏ k ∈ Finset.univ.erase s,
      (Function.update x s (Pi.single j₁ (1 : ℝ)) k ⬝ᵥ
        Function.update x s (Pi.single j₂ 1) k)) = modeOtherSqNorm x s from
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
          Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
  simp [Matrix.one_apply, dotProduct, Pi.single_apply, mul_comm, eq_comm]

/-- Bridge to `Matrix.modeContract`: `(modeDesignMatrix x s)ᵀ *ᵥ V` equals the mode-`s` contraction
of `(lexVecEquiv n ℝ).symm V` against the inactive factors of `x`. -/
theorem transpose_modeDesignMatrix_mulVec_eq_modeContract (V : Fin (∏ k, n k) → ℝ) :
    (modeDesignMatrix x s)ᵀ *ᵥ V = modeContract s x ((lexVecEquiv n ℝ).symm V) := by
  ext j; rw [mulVec, dotProduct, ← (lexMultiIndexEquiv n).sum_comp, modeContract_apply_ite]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  simp only [transpose_apply, modeDesignMatrix_apply, Equiv.symm_apply_apply,
    lexVecEquiv_symm_apply, star_trivial]; split_ifs <;> simp

/-- Action of `(modeDesignMatrix x s)ᵀ` on a rank-one mode-`s` vector recovers `c • u`. -/
theorem transpose_modeDesignMatrix_mulVec_iteratedSemiTensorVec (u : Fin (n s) → ℝ) :
    (modeDesignMatrix x s)ᵀ *ᵥ iteratedSemiTensorVec (Function.update x s u) =
      modeOtherSqNorm x s • u := by
  rw [← modeDesignMatrix_mulVec_eq, mulVec_mulVec, transpose_modeDesignMatrix_mul_self,
    smul_mulVec, one_mulVec]
end DesignMatrix

/-- If `modeOtherSqNorm x s = 0`, then `modeDesignMatrix x s = 0`. -/
theorem modeDesignMatrix_eq_zero_of_modeOtherSqNorm_eq_zero {x : (s : Fin d) → Fin (n s) → ℝ}
    {s : Fin d} (h : modeOtherSqNorm x s = 0) : modeDesignMatrix x s = 0 := by
  obtain ⟨k, hks, hk0⟩ := (modeOtherSqNorm_eq_zero_iff x s).mp h
  ext i j; simp only [modeDesignMatrix_apply, Matrix.zero_apply]; split_ifs
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hks, Finset.mem_univ k⟩) (by rw [hk0]; rfl)
  · rfl

section SvaStep
variable (V : Fin (∏ k, n k) → ℝ) (x : (s : Fin d) → Fin (n s) → ℝ)
/-- Squared Euclidean residual `‖V - iteratedSemiTensorVec x‖₂²` for rank-one approximation. -/
def svaResidualSq : ℝ := (V - iteratedSemiTensorVec x) ⬝ᵥ (V - iteratedSemiTensorVec x)

theorem svaResidualSq_def :
    svaResidualSq V x = (V - iteratedSemiTensorVec x) ⬝ᵥ (V - iteratedSemiTensorVec x) := by rfl

theorem svaResidualSq_nonneg : 0 ≤ svaResidualSq V x := dotProduct_self_nonneg_real _

@[simp, grind =] theorem svaResidualSq_eq_zero_iff :
    svaResidualSq V x = 0 ↔ iteratedSemiTensorVec x = V := by
  rw [svaResidualSq_def, dotProduct_self_eq_zero, sub_eq_zero, eq_comm]

/-- Bridge between `Matrix.svaResidualSq` and squared `Matrix.frobeniusNorm`. -/
theorem svaResidualSq_eq_sq_frobeniusNorm :
    svaResidualSq V x = frobeniusNorm ((lexVecEquiv n ℝ).symm V - outerProd x) ^ 2 := by
  rw [sq_frobeniusNorm, ← lexVecEquiv_symm_iteratedSemiTensorVec x, ← map_sub,
    frobeniusInner_lexVecEquiv_symm, svaResidualSq_def]

/-- Exact mode-`s` least-squares (SVA / ALS) update, leaving `x` fixed when
`modeOtherSqNorm x s = 0`. -/
noncomputable def svaModeUpdate (s : Fin d) : (k : Fin d) → Fin (n k) → ℝ :=
  if modeOtherSqNorm x s = 0 then x
  else Function.update x s ((modeOtherSqNorm x s)⁻¹ • ((modeDesignMatrix x s)ᵀ *ᵥ V))

theorem svaModeUpdate_def (s : Fin d) : svaModeUpdate V x s = if modeOtherSqNorm x s = 0 then x
    else Function.update x s ((modeOtherSqNorm x s)⁻¹ • ((modeDesignMatrix x s)ᵀ *ᵥ V)) := by rfl
end SvaStep

@[simp, grind =] theorem svaResidualSq_lexVecEquiv (A : ((s : Fin d) → Fin (n s)) → ℝ)
    (x : (s : Fin d) → Fin (n s) → ℝ) :
    svaResidualSq (lexVecEquiv n ℝ A) x = frobeniusNorm (A - outerProd x) ^ 2 := by
  rw [svaResidualSq_eq_sq_frobeniusNorm, LinearEquiv.symm_apply_apply]

theorem svaModeUpdate_of_modeOtherSqNorm_eq_zero {V : Fin (∏ k, n k) → ℝ}
    {x : (s : Fin d) → Fin (n s) → ℝ} {s : Fin d} (h : modeOtherSqNorm x s = 0) :
    svaModeUpdate V x s = x := by
  rw [svaModeUpdate_def, ite_eq_left_iff]; exact fun hn ↦ False.elim (hn h)

theorem svaModeUpdate_of_modeOtherSqNorm_ne_zero {V : Fin (∏ k, n k) → ℝ}
    {x : (s : Fin d) → Fin (n s) → ℝ} {s : Fin d} (h : modeOtherSqNorm x s ≠ 0) :
    svaModeUpdate V x s =
      Function.update x s ((modeOtherSqNorm x s)⁻¹ • ((modeDesignMatrix x s)ᵀ *ᵥ V)) := by
  rw [svaModeUpdate_def, ite_eq_right_iff]; exact fun h0 ↦ False.elim (h h0)

private lemma dotProduct_modeDesignMatrix_mulVec (x : (s : Fin d) → Fin (n s) → ℝ) (s : Fin d)
    (u : Fin (n s) → ℝ) (w : Fin (∏ k, n k) → ℝ) :
    (modeDesignMatrix x s *ᵥ u) ⬝ᵥ w = u ⬝ᵥ ((modeDesignMatrix x s)ᵀ *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← transpose_transpose (modeDesignMatrix x s),
    vecMul_transpose, transpose_transpose, dotProduct_comm]

private lemma svaResidualSq_update_expand (V : Fin (∏ k, n k) → ℝ)
    (x : (s : Fin d) → Fin (n s) → ℝ) (s : Fin d) (u : Fin (n s) → ℝ) :
    svaResidualSq V (Function.update x s u) =
      V ⬝ᵥ V - 2 * (u ⬝ᵥ ((modeDesignMatrix x s)ᵀ *ᵥ V)) + modeOtherSqNorm x s * (u ⬝ᵥ u) := by
  rw [svaResidualSq_def, ← modeDesignMatrix_mulVec_eq, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_comm V (modeDesignMatrix x s *ᵥ u),
    dotProduct_modeDesignMatrix_mulVec x s u V, dotProduct_modeDesignMatrix_mulVec,
    mulVec_mulVec, transpose_modeDesignMatrix_mul_self, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]; ring

section ModeEqs
variable (V : Fin (∏ k, n k) → ℝ) (x : (s : Fin d) → Fin (n s) → ℝ) (s : Fin d)
/-- Exact quadratic completion for the mode-`s` least-squares objective when `c ≠ 0`. -/
theorem svaResidualSq_update_eq (hc : modeOtherSqNorm x s ≠ 0) (u : Fin (n s) → ℝ) :
    svaResidualSq V (Function.update x s u) =
      svaResidualSq V (svaModeUpdate V x s) + modeOtherSqNorm x s *
        ((u - (modeOtherSqNorm x s)⁻¹ • ((modeDesignMatrix x s)ᵀ *ᵥ V)) ⬝ᵥ
          (u - (modeOtherSqNorm x s)⁻¹ • ((modeDesignMatrix x s)ᵀ *ᵥ V))) := by
  rw [svaModeUpdate_of_modeOtherSqNorm_ne_zero hc, svaResidualSq_update_expand,
    svaResidualSq_update_expand]
  set c := modeOtherSqNorm x s; set g := (modeDesignMatrix x s)ᵀ *ᵥ V
  have hsub : (u - c⁻¹ • g) ⬝ᵥ (u - c⁻¹ • g) =
      u ⬝ᵥ u - 2 * (u ⬝ᵥ (c⁻¹ • g)) + (c⁻¹ • g) ⬝ᵥ (c⁻¹ • g) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (c⁻¹ • g) u]; ring
  rw [hsub]; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; field_simp [hc]; ring

/-- Unconditional Pythagorean identity for mode-`s` least-squares residuals. -/
theorem svaResidualSq_update_eq_add_sqNorm (u : Fin (n s) → ℝ) :
    svaResidualSq V (Function.update x s u) = svaResidualSq V (svaModeUpdate V x s) +
      (iteratedSemiTensorVec (Function.update x s u) -
        iteratedSemiTensorVec (svaModeUpdate V x s)) ⬝ᵥ
      (iteratedSemiTensorVec (Function.update x s u) -
        iteratedSemiTensorVec (svaModeUpdate V x s)) := by
  by_cases hc : modeOtherSqNorm x s = 0
  · have h0 : ∀ w, iteratedSemiTensorVec (Function.update x s w) = 0 := fun w ↦ by
      rw [← modeDesignMatrix_mulVec_eq, modeDesignMatrix_eq_zero_of_modeOtherSqNorm_eq_zero hc,
        zero_mulVec]
    have hx0 : iteratedSemiTensorVec x = 0 := by rw [← Function.update_eq_self s x]; exact h0 (x s)
    rw [svaModeUpdate_of_modeOtherSqNorm_eq_zero hc, h0 u, hx0, sub_self, dotProduct_zero,
      add_zero, svaResidualSq_def, svaResidualSq_def, h0 u, hx0]
  · rw [svaResidualSq_update_eq V x s hc u, svaModeUpdate_of_modeOtherSqNorm_ne_zero hc,
      ← modeDesignMatrix_mulVec_eq, ← modeDesignMatrix_mulVec_eq, ← mulVec_sub,
      dotProduct_modeDesignMatrix_mulVec, mulVec_mulVec, transpose_modeDesignMatrix_mul_self,
      smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

/-- Exact one-mode residual drop equals the squared norm of the rank-one step difference. -/
theorem svaResidualSq_sub_svaModeUpdate :
    svaResidualSq V x - svaResidualSq V (svaModeUpdate V x s) =
      (iteratedSemiTensorVec (svaModeUpdate V x s) - iteratedSemiTensorVec x) ⬝ᵥ
        (iteratedSemiTensorVec (svaModeUpdate V x s) - iteratedSemiTensorVec x) := by
  have h := svaResidualSq_update_eq_add_sqNorm V x s (x s); rw [Function.update_eq_self] at h
  rw [show (iteratedSemiTensorVec x - iteratedSemiTensorVec (svaModeUpdate V x s)) ⬝ᵥ
      (iteratedSemiTensorVec x - iteratedSemiTensorVec (svaModeUpdate V x s)) =
    (iteratedSemiTensorVec (svaModeUpdate V x s) - iteratedSemiTensorVec x) ⬝ᵥ
      (iteratedSemiTensorVec (svaModeUpdate V x s) - iteratedSemiTensorVec x) by
    rw [← neg_sub (iteratedSemiTensorVec (svaModeUpdate V x s)), neg_dotProduct, dotProduct_neg,
      neg_neg]] at h; linarith

/-- One-mode optimality: `svaModeUpdate V x s` minimizes `svaResidualSq V` over mode `s`. -/
theorem svaResidualSq_svaModeUpdate_le_update (u : Fin (n s) → ℝ) :
    svaResidualSq V (svaModeUpdate V x s) ≤ svaResidualSq V (Function.update x s u) := by
  rw [svaResidualSq_update_eq_add_sqNorm V x s u]
  exact le_add_of_nonneg_right (dotProduct_self_nonneg_real _)

/-- One-mode monotone descent: `svaModeUpdate` never increases `svaResidualSq`. -/
theorem svaResidualSq_svaModeUpdate_le :
    svaResidualSq V (svaModeUpdate V x s) ≤ svaResidualSq V x := by
  simpa only [Function.update_eq_self] using svaResidualSq_svaModeUpdate_le_update V x s (x s)

/-- Fixed points of `Matrix.svaModeUpdate` are precisely solutions of the unnormalized mode-`s`
normal equation. -/
theorem svaModeUpdate_eq_self_iff :
    svaModeUpdate V x s = x ↔ modeOtherSqNorm x s • x s = (modeDesignMatrix x s)ᵀ *ᵥ V := by
  by_cases hc : modeOtherSqNorm x s = 0
  · simp [svaModeUpdate_of_modeOtherSqNorm_eq_zero hc, hc,
      modeDesignMatrix_eq_zero_of_modeOtherSqNorm_eq_zero hc]
  · rw [svaModeUpdate_of_modeOtherSqNorm_ne_zero hc]; constructor
    · intro h; have hxs : (modeOtherSqNorm x s)⁻¹ • ((modeDesignMatrix x s)ᵀ *ᵥ V) = x s := by
        simpa only [Function.update_self] using congrFun h s
      rw [← hxs, smul_smul, mul_inv_cancel₀ hc, one_smul]
    · intro h; rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul, Function.update_eq_self]

/-- Unconditional normal-equation characterization of mode-`s` optimality (no nonvanishing
hypothesis required). -/
theorem normal_eq_iff_isModeMinimizer :
    modeOtherSqNorm x s • x s = (modeDesignMatrix x s)ᵀ *ᵥ V ↔
      ∀ u : Fin (n s) → ℝ, svaResidualSq V x ≤ svaResidualSq V (Function.update x s u) := by
  rw [← svaModeUpdate_eq_self_iff]; constructor
  · intro hx u; calc svaResidualSq V x = svaResidualSq V (svaModeUpdate V x s) := by rw [hx]
      _ ≤ svaResidualSq V (Function.update x s u) := svaResidualSq_svaModeUpdate_le_update V x s u
  · intro hmin; by_cases hc : modeOtherSqNorm x s = 0
    · exact svaModeUpdate_of_modeOtherSqNorm_eq_zero hc
    · have hc_pos : 0 < modeOtherSqNorm x s :=
        lt_of_le_of_ne (modeOtherSqNorm_nonneg x s) (Ne.symm hc)
      let uStar := (modeOtherSqNorm x s)⁻¹ • ((modeDesignMatrix x s)ᵀ *ᵥ V)
      have hle := hmin uStar
      have hupd : svaResidualSq V x = svaResidualSq V (svaModeUpdate V x s) +
          modeOtherSqNorm x s * ((x s - uStar) ⬝ᵥ (x s - uStar)) := by
        simpa only [Function.update_eq_self] using svaResidualSq_update_eq V x s hc (x s)
      rw [← svaModeUpdate_of_modeOtherSqNorm_ne_zero hc] at hle
      have hzero : (x s - uStar) ⬝ᵥ (x s - uStar) = 0 := by
        nlinarith [dotProduct_self_nonneg_real (x s - uStar)]
      have heq : x s = uStar := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzero)
      dsimp only [uStar] at heq
      rw [svaModeUpdate_of_modeOtherSqNorm_ne_zero hc, ← heq, Function.update_eq_self]
end ModeEqs

/-- Under nonvanishing inactive factors `∀ k ≠ s, x k ≠ 0`, mode-`s` minimality holds iff `x s`
equals the closed-form normalized contraction. -/
theorem isModeMinimizer_iff_eq_svaModeUpdate_of_ne_zero {V : Fin (∏ k, n k) → ℝ}
    {x : (s : Fin d) → Fin (n s) → ℝ} {s : Fin d} (hne : ∀ k ≠ s, x k ≠ 0) :
    (∀ u : Fin (n s) → ℝ, svaResidualSq V x ≤ svaResidualSq V (Function.update x s u)) ↔
      x s = (modeOtherSqNorm x s)⁻¹ • ((modeDesignMatrix x s)ᵀ *ᵥ V) := by
  have hc : modeOtherSqNorm x s ≠ 0 := ((modeOtherSqNorm_pos_iff x s).mpr hne).ne'
  rw [← normal_eq_iff_isModeMinimizer]
  exact ⟨fun h ↦ by rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul],
    fun h ↦ by rw [h, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
end ModeOptimality

/-! ### 3. Cyclic SVA/ALS sweeps and unconditional convergence -/
section CyclicSweep
variable {d : ℕ} {n : Fin d → ℕ}
section SweepDefs
variable (V : Fin (∏ k, n k) → ℝ) (x : (s : Fin d) → Fin (n s) → ℝ)
/-- Partial cyclic SVA/ALS sweep sequentially updating modes `0, 1, ..., m - 1` (`m ≤ d`). -/
noncomputable def svaPartialSweep : (m : ℕ) → m ≤ d → (s : Fin d) → Fin (n s) → ℝ
  | 0, _ => x
  | m + 1, hm => svaModeUpdate V (svaPartialSweep m (Nat.le_of_succ_le hm)) ⟨m, hm⟩

@[simp, grind =] theorem svaPartialSweep_zero (h0 : 0 ≤ d) :
    svaPartialSweep V x 0 h0 = x := by rfl

@[simp, grind =] theorem svaPartialSweep_succ (m : ℕ) (hm : m + 1 ≤ d) :
    svaPartialSweep V x (m + 1) hm =
      svaModeUpdate V (svaPartialSweep V x m (Nat.le_of_succ_le hm)) ⟨m, hm⟩ := by rfl

/-- Full cyclic SVA/ALS sweep updating all modes `0, 1, ..., d - 1` sequentially. -/
noncomputable def svaSweep : (s : Fin d) → Fin (n s) → ℝ := svaPartialSweep V x d le_rfl

theorem svaSweep_def : svaSweep V x = svaPartialSweep V x d le_rfl := by rfl

/-- `k`-th cyclic SVA/ALS iterate starting from `x`. -/
noncomputable def svaIter (k : ℕ) : (s : Fin d) → Fin (n s) → ℝ := (svaSweep V)^[k] x

theorem svaIter_def (k : ℕ) : svaIter V x k = (svaSweep V)^[k] x := by rfl

@[simp, grind =] theorem svaIter_zero : svaIter V x 0 = x := by rfl

@[simp, grind =] theorem svaIter_succ (k : ℕ) :
    svaIter V x (k + 1) = svaSweep V (svaIter V x k) :=
  Function.iterate_succ_apply' (svaSweep V) k x

private lemma svaResidualSq_sub_svaPartialSweep : ∀ (m : ℕ) (hm : m ≤ d),
    svaResidualSq V x - svaResidualSq V (svaPartialSweep V x m hm) = ∑ j : Fin m,
      (iteratedSemiTensorVec (svaPartialSweep V x (j.val + 1) (lt_of_lt_of_le j.isLt hm)) -
        iteratedSemiTensorVec (svaPartialSweep V x j.val (lt_of_lt_of_le j.isLt hm).le)) ⬝ᵥ
      (iteratedSemiTensorVec (svaPartialSweep V x (j.val + 1) (lt_of_lt_of_le j.isLt hm)) -
        iteratedSemiTensorVec (svaPartialSweep V x j.val (lt_of_lt_of_le j.isLt hm).le)) := by
  intro m; induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hstep := svaResidualSq_sub_svaModeUpdate V
      (svaPartialSweep V x m (Nat.le_of_succ_le hm)) ⟨m, hm⟩
    have hprev := ih (Nat.le_of_succ_le hm)
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [svaPartialSweep_succ V x m hm] at *; linarith

/-- Exact telescoping drop of `Matrix.svaResidualSq` across one full cyclic SVA/ALS sweep. -/
theorem svaResidualSq_sub_svaSweep :
    svaResidualSq V x - svaResidualSq V (svaSweep V x) = ∑ s : Fin d,
      (iteratedSemiTensorVec (svaPartialSweep V x (s.val + 1) s.isLt) -
        iteratedSemiTensorVec (svaPartialSweep V x s.val s.isLt.le)) ⬝ᵥ
      (iteratedSemiTensorVec (svaPartialSweep V x (s.val + 1) s.isLt) -
        iteratedSemiTensorVec (svaPartialSweep V x s.val s.isLt.le)) :=
  svaResidualSq_sub_svaPartialSweep V x d le_rfl

/-- Full cyclic sweep monotonicity: `svaSweep` never increases `Matrix.svaResidualSq`. -/
theorem svaResidualSq_svaSweep_le : svaResidualSq V (svaSweep V x) ≤ svaResidualSq V x := by
  have hnn : 0 ≤ svaResidualSq V x - svaResidualSq V (svaSweep V x) := by
    rw [svaResidualSq_sub_svaSweep]; exact Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg_real _
  linarith

private lemma iteratedSemiTensorVec_svaPartialSweep_sub : ∀ (m : ℕ) (hm : m ≤ d),
    iteratedSemiTensorVec (svaPartialSweep V x m hm) - iteratedSemiTensorVec x = ∑ j : Fin m,
      (iteratedSemiTensorVec (svaPartialSweep V x (j.val + 1) (lt_of_lt_of_le j.isLt hm)) -
        iteratedSemiTensorVec (svaPartialSweep V x j.val (lt_of_lt_of_le j.isLt hm).le)) := by
  intro m; induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (Nat.le_of_succ_le hm)]; abel

/-- Cauchy–Schwarz bound relating the squared step size of a sweep to its residual drop. -/
theorem sqNorm_svaSweep_sub_le :
    (iteratedSemiTensorVec (svaSweep V x) - iteratedSemiTensorVec x) ⬝ᵥ
      (iteratedSemiTensorVec (svaSweep V x) - iteratedSemiTensorVec x) ≤
      (d : ℝ) * (svaResidualSq V x - svaResidualSq V (svaSweep V x)) := by
  let w : Fin d → Fin (∏ k, n k) → ℝ := fun s ↦
    iteratedSemiTensorVec (svaPartialSweep V x (s.val + 1) s.isLt) -
      iteratedSemiTensorVec (svaPartialSweep V x s.val s.isLt.le)
  rw [svaSweep_def, iteratedSemiTensorVec_svaPartialSweep_sub V x d le_rfl,
    ← svaSweep_def, svaResidualSq_sub_svaSweep]
  simp only [dotProduct, Finset.sum_apply]
  calc ∑ i, (∑ s : Fin d, w s i) * (∑ s : Fin d, w s i)
      ≤ ∑ i, (d : ℝ) * ∑ s : Fin d, w s i * w s i := Finset.sum_le_sum fun i _ ↦ by
        simpa [sq, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s : Fin d ↦ w s i)
    _ = (d : ℝ) * ∑ i, ∑ s : Fin d, w s i * w s i := by rw [Finset.mul_sum]
    _ = (d : ℝ) * ∑ s : Fin d, ∑ i, w s i * w s i := by rw [Finset.sum_comm]

/-- Antitonicity of squared residuals along cyclic SVA/ALS iterates. -/
theorem antitone_svaResidualSq_svaIter : Antitone fun k ↦ svaResidualSq V (svaIter V x k) :=
  antitone_nat_of_succ_le fun k ↦ by rw [svaIter_succ]; exact svaResidualSq_svaSweep_le V _

/-- Unconditional convergence of squared residuals along cyclic SVA/ALS iterates to `L ≥ 0`. -/
theorem tendsto_svaResidualSq_svaIter :
    ∃ L ≥ 0, Tendsto (fun k ↦ svaResidualSq V (svaIter V x k)) atTop (nhds L) :=
  ⟨⨅ k, svaResidualSq V (svaIter V x k), le_ciInf fun k ↦ svaResidualSq_nonneg V _,
    tendsto_atTop_ciInf (antitone_svaResidualSq_svaIter V x)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact svaResidualSq_nonneg V _⟩⟩

/-- Unconditional vanishing of successive squared rank-one vector differences along SVA/ALS. -/
theorem tendsto_sqNorm_svaIter_sub_zero : Tendsto (fun k ↦
    (iteratedSemiTensorVec (svaIter V x (k + 1)) - iteratedSemiTensorVec (svaIter V x k)) ⬝ᵥ
    (iteratedSemiTensorVec (svaIter V x (k + 1)) - iteratedSemiTensorVec (svaIter V x k)))
    atTop (nhds 0) := by
  obtain ⟨L, _, hL⟩ := tendsto_svaResidualSq_svaIter V x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [sub_self, mul_zero] using
      (hL.sub ((tendsto_add_atTop_iff_nat 1).mpr hL)).const_mul (d : ℝ))
    (fun _ ↦ dotProduct_self_nonneg_real _) fun k ↦ by
      rw [svaIter_succ]; exact sqNorm_svaSweep_sub_le V _

/-- Unconditional vanishing of successive Frobenius norm step differences along SVA/ALS. -/
theorem tendsto_frobeniusNorm_svaIter_sub_zero : Tendsto (fun k ↦
    frobeniusNorm (outerProd (svaIter V x (k + 1)) - outerProd (svaIter V x k)))
    atTop (nhds 0) := by
  rw [show (fun k ↦ frobeniusNorm (outerProd (svaIter V x (k + 1)) - outerProd (svaIter V x k))) =
    fun k ↦ Real.sqrt (
      (iteratedSemiTensorVec (svaIter V x (k + 1)) - iteratedSemiTensorVec (svaIter V x k)) ⬝ᵥ
      (iteratedSemiTensorVec (svaIter V x (k + 1)) - iteratedSemiTensorVec (svaIter V x k))) from
    funext fun k ↦ by
      rw [← lexVecEquiv_symm_iteratedSemiTensorVec (svaIter V x (k + 1)),
        ← lexVecEquiv_symm_iteratedSemiTensorVec (svaIter V x k), ← map_sub,
        frobeniusNorm_lexVecEquiv_symm]]
  simpa only [Real.sqrt_zero] using (tendsto_sqNorm_svaIter_sub_zero V x).sqrt

/-- Finite-step `ε`-stopping criterion for successive rank-one differences in cyclic SVA/ALS. -/
theorem exists_svaIter_step_frobeniusNorm_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, frobeniusNorm (outerProd (svaIter V x (k + 1)) - outerProd (svaIter V x k)) < ε :=
  ((tendsto_frobeniusNorm_svaIter_sub_zero V x).eventually (eventually_lt_nhds hε)).exists
end SweepDefs

/-- Any tuple fixed by every individual mode update is fixed by `Matrix.svaSweep`. -/
theorem svaSweep_eq_self_of_forall_modeUpdate {V : Fin (∏ k, n k) → ℝ}
    {x : (s : Fin d) → Fin (n s) → ℝ} (h : ∀ s : Fin d, svaModeUpdate V x s = x) :
    svaSweep V x = x := by
  have hpart : ∀ (m : ℕ) (hm : m ≤ d), svaPartialSweep V x m hm = x := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro hm; rw [svaPartialSweep_succ, ih (Nat.le_of_succ_le hm), h ⟨m, hm⟩]
  exact hpart d le_rfl

/-- Fixed points of `Matrix.svaSweep` remain stationary under `Matrix.svaIter`. -/
theorem svaIter_eq_self_of_sweep {V : Fin (∏ k, n k) → ℝ} {x₀ : (s : Fin d) → Fin (n s) → ℝ}
    (h : svaSweep V x₀ = x₀) (k : ℕ) : svaIter V x₀ k = x₀ := by
  induction k with | zero => rfl | succ k ih => rw [svaIter_succ, ih, h]
end CyclicSweep

/-! ### 4. Greedy rank-one deflation (matching pursuit) -/
section GreedyDeflation
variable {d : ℕ} {n : Fin d → ℕ}
private lemma frobeniusInner_sub_smul_self (R P : ((s : Fin d) → Fin (n s)) → ℝ) (t : ℝ) :
    frobeniusInner (R - t • P) (R - t • P) =
      frobeniusInner R R - 2 * t * frobeniusInner R P + t ^ 2 * frobeniusInner P P := by
  rw [frobeniusInner_sub_left, frobeniusInner_sub_right, frobeniusInner_sub_right,
    frobeniusInner_smul_left, frobeniusInner_smul_right, frobeniusInner_smul_left,
    frobeniusInner_smul_right, frobeniusInner_comm P R]; ring

/-- Scale-optimality orthogonality of a best rank-one approximation for `0 < d`. -/
theorem frobeniusInner_sub_best_outerProd_eq_zero (hd : 0 < d)
    {A : ((s : Fin d) → Fin (n s)) → ℝ} {xStar : (s : Fin d) → Fin (n s) → ℝ}
    (hmin : ∀ y, frobeniusNorm (A - outerProd xStar) ≤ frobeniusNorm (A - outerProd y)) :
    frobeniusInner (A - outerProd xStar) (outerProd xStar) = 0 := by
  by_cases hP : outerProd xStar = 0
  · rw [hP, frobeniusInner_zero_right]
  · have hPP_pos : 0 < frobeniusInner (outerProd xStar) (outerProd xStar) :=
      lt_of_le_of_ne (frobeniusInner_self_nonneg _)
        (Ne.symm (by simpa [frobeniusInner_self_eq_zero] using hP))
    have hquad : ∀ t : ℝ, 2 * t * frobeniusInner (A - outerProd xStar) (outerProd xStar) ≤
        t ^ 2 * frobeniusInner (outerProd xStar) (outerProd xStar) := fun t ↦ by
      let y := Function.update xStar ⟨0, hd⟩ ((1 + t) • xStar ⟨0, hd⟩)
      have hdiff : A - outerProd y = (A - outerProd xStar) - t • outerProd xStar := by
        rw [show outerProd y = (1 + t) • outerProd xStar by
          simp only [y, outerProd_update_smul, Function.update_eq_self]]
        ext θ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hsq := hdiff ▸ pow_le_pow_left₀ (frobeniusNorm_nonneg _) (hmin y) 2
      rw [sq_frobeniusNorm, sq_frobeniusNorm, frobeniusInner_sub_smul_self] at hsq; linarith
    set c := frobeniusInner (A - outerProd xStar) (outerProd xStar)
    set p := frobeniusInner (outerProd xStar) (outerProd xStar)
    have hdiv : c ^ 2 / p ≤ 0 := by
      have hid : 2 * (c / p) * c - (c / p) ^ 2 * p = c ^ 2 / p := by field_simp [hPP_pos.ne']; ring
      linarith [hquad (c / p)]
    exact sq_eq_zero_iff.mp (le_antisymm
      ((div_nonpos_iff.mp hdiv).elim (fun ⟨_, hle⟩ ↦ absurd hle hPP_pos.not_ge) (·.1))
      (sq_nonneg _))

/-- Pythagorean squared-norm identity for a best rank-one approximation when `0 < d`. -/
theorem sq_frobeniusNorm_sub_best_outerProd (hd : 0 < d)
    {A : ((s : Fin d) → Fin (n s)) → ℝ} {xStar : (s : Fin d) → Fin (n s) → ℝ}
    (hmin : ∀ y, frobeniusNorm (A - outerProd xStar) ≤ frobeniusNorm (A - outerProd y)) :
    frobeniusNorm (A - outerProd xStar) ^ 2 =
      frobeniusNorm A ^ 2 - frobeniusNorm (outerProd xStar) ^ 2 := by
  have horth := frobeniusInner_sub_best_outerProd_eq_zero hd hmin
  have hA : A = (A - outerProd xStar) - (-1 : ℝ) • outerProd xStar := by
    ext θ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hexp : frobeniusNorm A ^ 2 =
      frobeniusNorm (A - outerProd xStar) ^ 2 + frobeniusNorm (outerProd xStar) ^ 2 := by
    conv_lhs => rw [hA]
    rw [sq_frobeniusNorm, sq_frobeniusNorm, sq_frobeniusNorm, frobeniusInner_sub_smul_self, horth]
    ring
  linarith

/-- Single-step energy decay bound for a best rank-one approximation (`0 < d`, `0 < ∏ s, n s`). -/
theorem sq_frobeniusNorm_sub_best_outerProd_le (hd : 0 < d) (hprod : 0 < ∏ s, n s)
    {A : ((s : Fin d) → Fin (n s)) → ℝ} {xStar : (s : Fin d) → Fin (n s) → ℝ}
    (hmin : ∀ y, frobeniusNorm (A - outerProd xStar) ≤ frobeniusNorm (A - outerProd y)) :
    frobeniusNorm (A - outerProd xStar) ^ 2 ≤
      (1 - 1 / (∏ s, n s : ℝ)) * frobeniusNorm A ^ 2 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ (A i) ^ 2)
    ⟨(lexMultiIndexEquiv n).symm ⟨0, hprod⟩, Finset.mem_univ _⟩
  have hsum_le : frobeniusNorm A ^ 2 ≤ (∏ s, n s : ℝ) * (A i₀) ^ 2 := by
    rw [sq_frobeniusNorm, frobeniusInner_def]
    calc ∑ i, A i * A i ≤ ∑ _i : (s : Fin d) → Fin (n s), (A i₀) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by rw [← sq]; exact hi₀ i (Finset.mem_univ i)
      _ = (∏ s, n s : ℝ) * (A i₀) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_pi]
  let e : (s : Fin d) → Fin (n s) → ℝ := fun s ↦ Pi.single (i₀ s) 1
  let y₀ := Function.update e ⟨0, hd⟩ (A i₀ • e ⟨0, hd⟩)
  have hres_y₀ : frobeniusNorm (A - outerProd y₀) ^ 2 = frobeniusNorm A ^ 2 - (A i₀) ^ 2 := by
    rw [show outerProd y₀ = A i₀ • (Pi.single i₀ 1 : _) by
      simp only [y₀, outerProd_update_smul, Function.update_eq_self, e, outerProd_single_one],
      sq_frobeniusNorm, sq_frobeniusNorm, frobeniusInner_sub_smul_self,
      show frobeniusInner A (Pi.single i₀ 1) = A i₀ by simp [frobeniusInner_def, Pi.single_apply],
      show frobeniusInner (Pi.single i₀ (1 : ℝ)) (Pi.single i₀ (1 : ℝ)) = 1 by
        simp [frobeniusInner_def, Pi.single_apply]]; ring
  have hN_pos : (0 : ℝ) < (∏ s, n s : ℝ) := by exact_mod_cast hprod
  have hopt := hres_y₀ ▸ pow_le_pow_left₀ (frobeniusNorm_nonneg _) (hmin y₀) 2
  have hdiv : frobeniusNorm A ^ 2 / (∏ s, n s : ℝ) ≤ (A i₀) ^ 2 := by
    rwa [div_le_iff₀ hN_pos, mul_comm]
  linarith [(by ring : (1 - 1 / (∏ s, n s : ℝ)) * frobeniusNorm A ^ 2 =
    frobeniusNorm A ^ 2 - frobeniusNorm A ^ 2 / (∏ s, n s : ℝ))]

/-- Chosen best rank-one `outerProd` factor tuple minimizing `frobeniusNorm (A - outerProd x)`. -/
noncomputable def bestOuterProdFactor (A : ((s : Fin d) → Fin (n s)) → ℝ) :
    (s : Fin d) → Fin (n s) → ℝ := Classical.choose (exists_best_outerProd_approx A)

/-- Optimality specification of `Matrix.bestOuterProdFactor`. -/
theorem bestOuterProdFactor_spec (A : ((s : Fin d) → Fin (n s)) → ℝ)
    (y : (s : Fin d) → Fin (n s) → ℝ) :
    frobeniusNorm (A - outerProd (bestOuterProdFactor A)) ≤ frobeniusNorm (A - outerProd y) :=
  Classical.choose_spec (exists_best_outerProd_approx A) y

/-- Greedy rank-one deflation residual sequence `R₀ = A`, `R_{k+1} = R_k - outerProd (x_k)`. -/
noncomputable def greedyResidual (A : ((s : Fin d) → Fin (n s)) → ℝ) :
    ℕ → (((s : Fin d) → Fin (n s)) → ℝ)
  | 0 => A
  | k + 1 => greedyResidual A k - outerProd (bestOuterProdFactor (greedyResidual A k))

/-- `k`-th rank-one factor tuple extracted by greedy deflation of `A`. -/
noncomputable def greedyFactor (A : ((s : Fin d) → Fin (n s)) → ℝ) (k : ℕ) :
    (s : Fin d) → Fin (n s) → ℝ := bestOuterProdFactor (greedyResidual A k)

theorem greedyFactor_def (A : ((s : Fin d) → Fin (n s)) → ℝ) (k : ℕ) :
    greedyFactor A k = bestOuterProdFactor (greedyResidual A k) := by rfl

@[simp, grind =] theorem greedyResidual_zero (A : ((s : Fin d) → Fin (n s)) → ℝ) :
    greedyResidual A 0 = A := by rfl

@[simp, grind =] theorem greedyResidual_succ (A : ((s : Fin d) → Fin (n s)) → ℝ) (k : ℕ) :
    greedyResidual A (k + 1) = greedyResidual A k - outerProd (greedyFactor A k) := by rfl

/-- Exact telescoping decomposition `A = (∑ j < k, outerProd (greedyFactor A j)) + R_k`. -/
theorem greedyResidual_eq_sub_sum (A : ((s : Fin d) → Fin (n s)) → ℝ) (k : ℕ) :
    A = (∑ j : Fin k, outerProd (greedyFactor A j)) + greedyResidual A k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, greedyResidual_succ]; ext θ
    have hθ := congrFun ih θ
    simp only [Pi.add_apply, Pi.sub_apply, Fin.val_castSucc, Fin.val_last] at hθ ⊢; linarith

/-- Orthogonality of each greedy residual step to its extracted rank-one term (`0 < d`). -/
theorem frobeniusInner_greedyResidual_succ (hd : 0 < d) (A : ((s : Fin d) → Fin (n s)) → ℝ)
    (k : ℕ) : frobeniusInner (greedyResidual A (k + 1)) (outerProd (greedyFactor A k)) = 0 :=
  frobeniusInner_sub_best_outerProd_eq_zero hd (bestOuterProdFactor_spec _)

/-- Pythagorean squared-norm identity along greedy rank-one deflation steps (`0 < d`). -/
theorem sq_frobeniusNorm_greedyResidual_succ (hd : 0 < d) (A : ((s : Fin d) → Fin (n s)) → ℝ)
    (k : ℕ) : frobeniusNorm (greedyResidual A (k + 1)) ^ 2 =
      frobeniusNorm (greedyResidual A k) ^ 2 - frobeniusNorm (outerProd (greedyFactor A k)) ^ 2 :=
  sq_frobeniusNorm_sub_best_outerProd hd (bestOuterProdFactor_spec _)

/-- Geometric squared-norm decay of the greedy rank-one residual (`0 < d`, `0 < ∏ s, n s`). -/
theorem sq_frobeniusNorm_greedyResidual_le (hd : 0 < d) (hprod : 0 < ∏ s, n s)
    (A : ((s : Fin d) → Fin (n s)) → ℝ) (k : ℕ) :
    frobeniusNorm (greedyResidual A k) ^ 2 ≤
      (1 - 1 / (∏ s, n s : ℝ)) ^ k * frobeniusNorm A ^ 2 := by
  have h1 : (1 : ℝ) ≤ (∏ s, n s : ℝ) := by exact_mod_cast hprod
  induction k with
  | zero => simp
  | succ k ih =>
    rw [greedyResidual_succ, greedyFactor_def]; conv_rhs => rw [pow_succ', mul_assoc]
    exact (sq_frobeniusNorm_sub_best_outerProd_le hd hprod (bestOuterProdFactor_spec _)).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (div_le_one_of_le₀ h1 (by positivity))))

/-- Convergence of `frobeniusNorm (greedyResidual A k)` to `0` whenever `0 < d`. -/
theorem tendsto_frobeniusNorm_greedyResidual_zero (hd : 0 < d)
    (A : ((s : Fin d) → Fin (n s)) → ℝ) :
    Tendsto (fun k ↦ frobeniusNorm (greedyResidual A k)) atTop (nhds 0) := by
  rcases Nat.eq_zero_or_pos (∏ s, n s) with h0 | hprod
  · have hempty : IsEmpty ((s : Fin d) → Fin (n s)) := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_pi]; simpa using h0
    simp_rw [show ∀ k, frobeniusNorm (greedyResidual A k) = 0 from fun k ↦
      (frobeniusNorm_eq_zero _).mpr (funext fun θ ↦ hempty.elim θ)]
    exact tendsto_const_nhds
  · have h1 : (1 : ℝ) ≤ (∏ s, n s : ℝ) := by exact_mod_cast hprod
    have hN : (0 : ℝ) < (∏ s, n s : ℝ) := by positivity
    have hsq : Tendsto (fun k ↦ frobeniusNorm (greedyResidual A k) ^ 2) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (sub_nonneg.mpr (div_le_one_of_le₀ h1 hN.le))
          (sub_lt_self 1 (one_div_pos.mpr hN))).mul_const (frobeniusNorm A ^ 2))
        (fun _ ↦ sq_nonneg _) (sq_frobeniusNorm_greedyResidual_le hd hprod A)
    rw [show (fun k ↦ frobeniusNorm (greedyResidual A k)) =
      fun k ↦ Real.sqrt (frobeniusNorm (greedyResidual A k) ^ 2) from
      funext fun k ↦ (Real.sqrt_sq (frobeniusNorm_nonneg _)).symm]
    simpa only [Real.sqrt_zero] using hsq.sqrt

/-- Finite-step `ε`-termination of greedy rank-one deflation for every `ε > 0` (`0 < d`). -/
theorem exists_greedyResidual_frobeniusNorm_lt (hd : 0 < d) (A : ((s : Fin d) → Fin (n s)) → ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, frobeniusNorm (greedyResidual A k) < ε :=
  ((tendsto_frobeniusNorm_greedyResidual_zero hd A).eventually (eventually_lt_nhds hε)).exists
end GreedyDeflation

/-! ### 5. Non-vacuity and sharpness witnesses -/
section Witnesses
private lemma sum_fin2_fun (f : (Fin 2 → Fin 2) → ℝ) :
    (∑ θ : Fin 2 → Fin 2, f θ) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun θ := (θ 0, θ 1), invFun p := ![p.1, p.2]
      left_inv θ := funext fun i ↦ by fin_cases i <;> rfl, right_inv _ := rfl }
  rw [Fintype.sum_equiv e f (fun p ↦ f ![p.1, p.2]) fun θ ↦ by congr 1; exact (e.left_inv θ).symm,
    Fintype.sum_prod_type]; simp only [Fin.sum_univ_two]; ring

private lemma frobeniusNorm_sq_fin2 (A : (Fin 2 → Fin 2) → ℝ) (x : (s : Fin 2) → Fin 2 → ℝ) :
    frobeniusNorm (A - outerProd x) ^ 2 = (A ![0, 0] - x 0 0 * x 1 0) ^ 2 +
      (A ![0, 1] - x 0 0 * x 1 1) ^ 2 + (A ![1, 0] - x 0 1 * x 1 0) ^ 2 +
      (A ![1, 1] - x 0 1 * x 1 1) ^ 2 := by
  rw [sq_frobeniusNorm, frobeniusInner_def, sum_fin2_fun]
  simp [outerProd_apply, Fin.prod_univ_two, sq]

private lemma modeContract_fin2_zero (x : (s : Fin 2) → Fin 2 → ℝ) (A : (Fin 2 → Fin 2) → ℝ) :
    modeContract 0 x A =
      ![x 1 0 * A ![0, 0] + x 1 1 * A ![0, 1], x 1 0 * A ![1, 0] + x 1 1 * A ![1, 1]] := by
  ext j; rw [modeContract_apply_ite, sum_fin2_fun]
  fin_cases j <;> simp [show Finset.univ.erase (0 : Fin 2) = {1} by decide]

private lemma modeContract_fin2_one (x : (s : Fin 2) → Fin 2 → ℝ) (A : (Fin 2 → Fin 2) → ℝ) :
    modeContract 1 x A =
      ![x 0 0 * A ![0, 0] + x 0 1 * A ![1, 0], x 0 0 * A ![0, 1] + x 0 1 * A ![1, 1]] := by
  ext j; rw [modeContract_apply_ite, sum_fin2_fun]
  fin_cases j <;> simp [show Finset.univ.erase (1 : Fin 2) = {0} by decide]

private lemma modeOtherSqNorm_fin2_zero (x : (s : Fin 2) → Fin 2 → ℝ) :
    modeOtherSqNorm (n := fun _ : Fin 2 ↦ 2) x 0 = x 1 0 * x 1 0 + x 1 1 * x 1 1 := by
  rw [modeOtherSqNorm_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    Finset.prod_singleton, dotProduct, Fin.sum_univ_two]

private lemma modeOtherSqNorm_fin2_one (x : (s : Fin 2) → Fin 2 → ℝ) :
    modeOtherSqNorm (n := fun _ : Fin 2 ↦ 2) x 1 = x 0 0 * x 0 0 + x 0 1 * x 0 1 := by
  rw [modeOtherSqNorm_def, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
    Finset.prod_singleton, dotProduct, Fin.sum_univ_two]

private lemma svaSweep_fin2_eq (A : (Fin 2 → Fin 2) → ℝ) (x₀ : (s : Fin 2) → Fin 2 → ℝ)
    (u₀ u₁ : Fin 2 → ℝ) (c₀ c₁ : ℝ) (hc₀ : modeOtherSqNorm (n := fun _ : Fin 2 ↦ 2) x₀ 0 = c₀)
    (hc₀_ne : c₀ ≠ 0) (hu₀ : c₀⁻¹ • modeContract 0 x₀ A = u₀)
    (hc₁ : modeOtherSqNorm (n := fun _ : Fin 2 ↦ 2) (Function.update x₀ 0 u₀) 1 = c₁)
    (hc₁_ne : c₁ ≠ 0) (hu₁ : c₁⁻¹ • modeContract 1 (Function.update x₀ 0 u₀) A = u₁) :
    svaSweep (n := fun _ : Fin 2 ↦ 2) (lexVecEquiv (fun _ : Fin 2 ↦ 2) ℝ A) x₀ =
      Function.update (Function.update x₀ 0 u₀) 1 u₁ := by
  have h1 : svaModeUpdate (n := fun _ : Fin 2 ↦ 2) (lexVecEquiv _ ℝ A) x₀ 0 =
      Function.update x₀ 0 u₀ := by
    rw [svaModeUpdate_of_modeOtherSqNorm_ne_zero (hc₀.symm ▸ hc₀_ne), hc₀,
      transpose_modeDesignMatrix_mulVec_eq_modeContract, LinearEquiv.symm_apply_apply, hu₀]
  have h2 : svaModeUpdate (n := fun _ : Fin 2 ↦ 2) (lexVecEquiv _ ℝ A) (Function.update x₀ 0 u₀) 1 =
      Function.update (Function.update x₀ 0 u₀) 1 u₁ := by
    rw [svaModeUpdate_of_modeOtherSqNorm_ne_zero (hc₁.symm ▸ hc₁_ne), hc₁,
      transpose_modeDesignMatrix_mulVec_eq_modeContract, LinearEquiv.symm_apply_apply, hu₁]
  rw [svaSweep_def, svaPartialSweep_succ, svaPartialSweep_succ, svaPartialSweep_zero]
  exact (congrArg (fun z ↦ svaModeUpdate _ z 1) h1).trans h2

/-- Concrete `Fin 2 × Fin 2` witness: on a rank-one tensor, one cyclic `svaSweep` reduces the
squared residual strictly from `9` to `0`. -/
theorem exists_svaSweep_exact_rank_one_fin_two :
    ∃ (V : Fin (∏ _s : Fin 2, 2) → ℝ) (x₀ : (s : Fin 2) → Fin 2 → ℝ),
      svaResidualSq (n := fun _ : Fin 2 ↦ 2) V x₀ = 9 ∧
        svaResidualSq (n := fun _ : Fin 2 ↦ 2) V
          (svaSweep (n := fun _ : Fin 2 ↦ 2) V x₀) = 0 := by
  let A : (Fin 2 → Fin 2) → ℝ := outerProd ![(![1, 2] : Fin 2 → ℝ), ![1, 1]]
  let x₀ : (s : Fin 2) → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  refine ⟨lexVecEquiv (fun _ : Fin 2 ↦ 2) ℝ A, x₀, ?_, ?_⟩
  · rw [svaResidualSq_lexVecEquiv, frobeniusNorm_sq_fin2]
    simp [A, x₀, outerProd_apply, Fin.prod_univ_two]; norm_num
  · rw [svaSweep_fin2_eq A x₀ ![1, 2] ![1, 1] 1 5
      (by rw [modeOtherSqNorm_fin2_zero]; simp [x₀]) (by norm_num)
      (by rw [modeContract_fin2_zero]; ext j; fin_cases j <;>
        simp [A, x₀, outerProd_apply, Fin.prod_univ_two])
      (by rw [modeOtherSqNorm_fin2_one]; simp [x₀]; norm_num) (by norm_num)
      (by rw [modeContract_fin2_one]; ext j; fin_cases j <;>
        (simp [A, x₀, outerProd_apply, Fin.prod_univ_two]; norm_num)),
      svaResidualSq_lexVecEquiv, frobeniusNorm_sq_fin2]
    simp [A, x₀, outerProd_apply, Fin.prod_univ_two]

/-- Concrete `Fin 2 × Fin 2` witness: on the rank-two tensor `2 e₀⊗e₀ + e₁⊗e₁`, one cyclic
`svaSweep` strictly reduces the squared residual from `3` to `8 / 5`. -/
theorem exists_svaSweep_strict_descent_rank_two_fin_two :
    ∃ (V : Fin (∏ _s : Fin 2, 2) → ℝ) (x₀ : (s : Fin 2) → Fin 2 → ℝ),
      svaResidualSq (n := fun _ : Fin 2 ↦ 2) V x₀ = 3 ∧
        svaResidualSq (n := fun _ : Fin 2 ↦ 2) V
          (svaSweep (n := fun _ : Fin 2 ↦ 2) V x₀) = (8 : ℝ) / 5 := by
  let A : (Fin 2 → Fin 2) → ℝ := fun θ ↦ if θ = ![0, 0] then 2 else if θ = ![1, 1] then 1 else 0
  let x₀ : (s : Fin 2) → Fin 2 → ℝ := fun _ ↦ ![1, 1]
  refine ⟨lexVecEquiv (fun _ : Fin 2 ↦ 2) ℝ A, x₀, ?_, ?_⟩
  · rw [svaResidualSq_lexVecEquiv, frobeniusNorm_sq_fin2]; simp [A, x₀]; norm_num
  · rw [svaSweep_fin2_eq A x₀ ![(1 : ℝ), 1 / 2] ![(8 : ℝ) / 5, 2 / 5] 2 ((5 : ℝ) / 4)
      (by rw [modeOtherSqNorm_fin2_zero]; simp [x₀]; norm_num) (by norm_num)
      (by rw [modeContract_fin2_zero]; ext j; fin_cases j <;> simp [A, x₀])
      (by rw [modeOtherSqNorm_fin2_one]; simp [x₀]; norm_num) (by norm_num)
      (by rw [modeContract_fin2_one]; ext j; fin_cases j <;> (simp [A, x₀]; norm_num)),
      svaResidualSq_lexVecEquiv, frobeniusNorm_sq_fin2]
    simp [A, x₀]; norm_num

/-- Concrete `Fin 2 × Fin 2` saddle-point fixed-point witness: on `2 e₀⊗e₀ + e₁⊗e₁`, the nonzero
tuple `x = (e₁, e₁)` is fixed by `svaSweep` (and all `svaIter`), achieves squared residual `4`
strictly worse than `1`, and is not a local minimum of `svaResidualSq V`. -/
theorem exists_svaSweep_fixed_saddle_fin_two :
    ∃ (V : Fin (∏ _s : Fin 2, 2) → ℝ) (x : (s : Fin 2) → Fin 2 → ℝ),
      (∀ s, x s ≠ 0) ∧ svaSweep (n := fun _ : Fin 2 ↦ 2) V x = x ∧
        (∀ k, svaIter (n := fun _ : Fin 2 ↦ 2) V x k = x) ∧
        svaResidualSq (n := fun _ : Fin 2 ↦ 2) V x = 4 ∧
        (∃ y, svaResidualSq (n := fun _ : Fin 2 ↦ 2) V y = 1) ∧
        ¬ IsLocalMin (svaResidualSq (n := fun _ : Fin 2 ↦ 2) V) x := by
  let A : (Fin 2 → Fin 2) → ℝ := fun θ ↦ if θ = ![0, 0] then 2 else if θ = ![1, 1] then 1 else 0
  let V := lexVecEquiv (fun _ : Fin 2 ↦ 2) ℝ A; let x : (s : Fin 2) → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  have hsweep : svaSweep (n := fun _ : Fin 2 ↦ 2) V x = x :=
    svaSweep_eq_self_of_forall_modeUpdate fun s ↦ by
      rw [svaModeUpdate_eq_self_iff, transpose_modeDesignMatrix_mulVec_eq_modeContract,
        LinearEquiv.symm_apply_apply]
      fin_cases s
      · change modeOtherSqNorm (n := fun _ : Fin 2 ↦ 2) x 0 • x 0 = modeContract 0 x A
        rw [modeOtherSqNorm_fin2_zero, modeContract_fin2_zero]; ext j; fin_cases j <;> simp [A, x]
      · change modeOtherSqNorm (n := fun _ : Fin 2 ↦ 2) x 1 • x 1 = modeContract 1 x A
        rw [modeOtherSqNorm_fin2_one, modeContract_fin2_one]; ext j; fin_cases j <;> simp [A, x]
  have hres : svaResidualSq (n := fun _ : Fin 2 ↦ 2) V x = 4 := by
    rw [svaResidualSq_lexVecEquiv, frobeniusNorm_sq_fin2]; simp [A, x]; norm_num
  refine ⟨V, x, fun s h ↦ by simpa [x] using congrFun h 1, hsweep, svaIter_eq_self_of_sweep hsweep,
    hres, ⟨![(![2, 0] : Fin 2 → ℝ), ![1, 0]], by
      rw [svaResidualSq_lexVecEquiv, frobeniusNorm_sq_fin2]; simp [A]⟩, ?_⟩
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]; rintro ⟨ε, hε, hball⟩
  let t : ℝ := min (ε / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hε) zero_lt_one
  have ht_lt : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hdist : dist (fun _ : Fin 2 ↦ ![t, 1]) x < ε := by
    rw [dist_pi_lt_iff hε]; intro _; rw [dist_pi_lt_iff hε]; intro j
    fin_cases j
    · simp [x, abs_of_pos ht_pos, ht_lt]
    · simp [x, hε]
  have hle := hball hdist
  have hy_res : svaResidualSq (n := fun _ : Fin 2 ↦ 2) V (fun _ ↦ ![t, 1]) =
      4 - 2 * t ^ 2 + t ^ 4 := by
    rw [svaResidualSq_lexVecEquiv, frobeniusNorm_sq_fin2]; simp [A]; ring
  rw [hres, hy_res] at hle
  have ht_le : t ≤ 1 := min_le_right _ _
  have hsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hsq_le : t ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- Sharpness witness for `hd : 0 < d` in `frobeniusInner_sub_best_outerProd_eq_zero`. -/
theorem exists_zero_dim_not_orthog_best_outerProd :
    ∃ (n : Fin 0 → ℕ) (A : ((s : Fin 0) → Fin (n s)) → ℝ) (x : (s : Fin 0) → Fin (n s) → ℝ),
      (∀ y, frobeniusNorm (A - outerProd x) ≤ frobeniusNorm (A - outerProd y)) ∧
        frobeniusInner (A - outerProd x) (outerProd x) ≠ 0 :=
  ⟨Fin.elim0, 0, fun s ↦ Fin.elim0 s, fun y ↦ by
    rw [show outerProd (fun s : Fin 0 ↦ (Fin.elim0 s : Fin (Fin.elim0 s) → ℝ)) = outerProd y by
      ext θ; simp [outerProd_apply]], by simp [frobeniusInner_def, outerProd_apply]⟩
end Witnesses
end Matrix
