module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Liu, Rahul Mazumder, "MOSS:
   Multi-Objective Optimization for Stable Rule Sets", arXiv:2506.08030 (v2),
   https://arxiv.org/abs/2506.08030. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08030.Defs
public import Papers.arxiv_2506_08030.StabilityAndKnapsack
public import Papers.arxiv_2506_08030.BinaryReformulation
public import Papers.arxiv_2506_08030.ConvexityAndGradient
public import Papers.arxiv_2506_08030.CuttingPlaneAndPareto
public import Papers.arxiv_2506_08030.CoordinateDescent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Non-Vacuity Witness for MOSS

Constructs a concrete, non-degenerate multi-rule regression problem (`n = 3` observations, `m = 4`
candidate rules including a correlated rule column, sparsity budget `k = 2`, ridge parameter
`γ = 1`, strictly decreasing selection proportions `π ∈ (0, 1)⁴`) and verifies jointly that all
main theorems of the MOSS formalization are simultaneously satisfied on this instance:

- Binary integer reformulation and Woodbury evaluation (`proposition1_binary_reformulation`),
- Convexity of `H₂` on `[0, 1]⁴` and exact cutting-plane validity
  (`proposition2_inSampleLoss_convexOn_unitCube`, `hasGradientAt_inSampleLoss`,
  `cuttingPlaneVal_le_inSampleLoss`),
- Top-`k` knapsack optimality and strict accuracy–stability trade-off
  (`topKVec_isMaxOn_inSampleStability`, `mossFeasibleSet_nonempty_iff_le_epsMax`),
- Finite cutting-plane convergence and multi-stage EPM correctness
  (`exists_cuttingPlaneRun_zero_init`, `corollary1_cuttingPlane_convergence_empty_init`,
  `epm_sequence_correctness`),
- Nonzero coordinatewise local minimum of the coordinate-descent Lagrangian
  (`isCoordMinimizer_of_cdCoordStep_fixed`, `isLocalMin_of_isCoordMinimizer`).

## Source correspondence

- `KDD2025/MOSS_arxiv.tex` (`arXiv:2506.08030v2`), Sections 2–3 and Appendices A–B (joint
  intended-domain witness).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_08030

open scoped InnerProductSpace Matrix

noncomputable section

/-- Concrete `3 × 4` prediction matrix with four candidate rules, where column `3` correlates
observations `0` and `1`. -/
def exampleM : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 2
    | 0, 3 => 1
    | 1, 3 => 1
    | _, _ => 0

lemma exampleM_def :
    exampleM = Matrix.of fun r c ↦
      match r, c with
      | 0, 0 => 1
      | 1, 1 => 1
      | 2, 2 => 2
      | 0, 3 => 1
      | 1, 3 => 1
      | _, _ => 0 := by
  rfl

/-- Concrete response vector `y = (1, 1, 2) ∈ ℝ³`. -/
def exampleY : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 1, 2]

lemma exampleY_def : exampleY = WithLp.toLp 2 ![1, 1, 2] := by
  rfl

/-- Strictly decreasing selection proportions `π = (9/10, 4/5, 1/2, 1/5) ∈ (0, 1)⁴`. -/
def examplePi : Fin 4 → ℝ :=
  ![9 / 10, 4 / 5, 1 / 2, 1 / 5]

lemma examplePi_def : examplePi = ![9 / 10, 4 / 5, 1 / 2, 1 / 5] := by
  rfl

private lemma examplePi_mem_Icc (i : Fin 4) : examplePi i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> simp [examplePi_def] <;> norm_num

private lemma examplePi_nonneg (i : Fin 4) : 0 ≤ examplePi i :=
  (examplePi_mem_Icc i).1

private lemma exampleZTop_loss :
    inSampleLoss exampleM exampleY 1 (binaryIndicator ({0, 1} : Finset (Fin 4))) = 5 / 2 := by
  set z : EuclideanSpace ℝ (Fin 4) := binaryIndicator ({0, 1} : Finset (Fin 4))
  let Ainv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1 / 2, 1 / 2, (1 : ℝ)]
  have hmul : gramMatrix exampleM 1 z * Ainv = 1 := by
    ext r s
    simp only [Matrix.mul_apply, gramMatrix_apply, Matrix.one_apply, Ainv]
    fin_cases r <;> fin_cases s <;>
      simp [z, exampleM_def, binaryIndicator_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;>
      norm_num
  have hinv : (gramMatrix exampleM 1 z)⁻¹ = Ainv := Matrix.inv_eq_right_inv hmul
  have hAy : Ainv.toEuclideanLin exampleY = WithLp.toLp 2 ![1 / 2, 1 / 2, (2 : ℝ)] := by
    ext r
    fin_cases r <;>
      simp [Ainv, exampleY_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  rw [inSampleLoss_def, hinv, hAy]
  simp [exampleY_def, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num

private lemma exampleZAcc_loss :
    inSampleLoss exampleM exampleY 1 (binaryIndicator ({2, 3} : Finset (Fin 4))) = 11 / 15 := by
  set z : EuclideanSpace ℝ (Fin 4) := binaryIndicator ({2, 3} : Finset (Fin 4))
  let Ainv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r s ↦
      if r = 0 ∧ s = 0 then (2 / 3 : ℝ)
      else if r = 0 ∧ s = 1 then -1 / 3
      else if r = 1 ∧ s = 0 then -1 / 3
      else if r = 1 ∧ s = 1 then 2 / 3
      else if r = 2 ∧ s = 2 then 1 / 5
      else 0
  have hmul : gramMatrix exampleM 1 z * Ainv = 1 := by
    ext r s
    simp only [Matrix.mul_apply, gramMatrix_apply, Matrix.one_apply, Ainv]
    fin_cases r <;> fin_cases s <;>
      simp [z, exampleM_def, binaryIndicator_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;>
      norm_num
  have hinv : (gramMatrix exampleM 1 z)⁻¹ = Ainv := Matrix.inv_eq_right_inv hmul
  have hAy : Ainv.toEuclideanLin exampleY = WithLp.toLp 2 ![1 / 3, 1 / 3, (2 / 5 : ℝ)] := by
    ext r
    change ∑ s : Fin 3, Ainv r s * exampleY s =
      (WithLp.toLp 2 ![1 / 3, 1 / 3, (2 / 5 : ℝ)]) r
    fin_cases r <;>
      simp [Ainv, exampleY_def, Fin.sum_univ_three] <;> norm_num
  rw [inSampleLoss_def, hinv, hAy]
  simp [exampleY_def, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num

private lemma exampleEpsMax_eq : epsMax examplePi 2 = 17 / 10 := by
  have htop : topKVec examplePi 2 ∈ sparsityFeasibleSet 4 2 :=
    topKVec_mem_sparsityFeasibleSet examplePi 2
  have hmax := topKVec_isMaxOn_inSampleStability (k := 2) examplePi_nonneg
  have hz01_mem : binaryIndicator ({0, 1} : Finset (Fin 4)) ∈ sparsityFeasibleSet 4 2 := by
    rw [binaryIndicator_mem_sparsityFeasibleSet_iff]
    decide
  have hge : 17 / 10 ≤ epsMax examplePi 2 := by
    have hle : inSampleStability examplePi (binaryIndicator ({0, 1} : Finset (Fin 4))) ≤
        inSampleStability examplePi (topKVec examplePi 2) := hmax hz01_mem
    rw [inSampleStability_binaryIndicator] at hle
    have hsum : ∑ i ∈ ({0, 1} : Finset (Fin 4)), examplePi i = 17 / 10 := by
      simp [examplePi_def]
      norm_num
    rw [epsMax_def]
    linarith
  have hle : epsMax examplePi 2 ≤ 17 / 10 := by
    rw [epsMax_def]
    obtain ⟨hbin, hc⟩ := mem_sparsityFeasibleSet_iff.mp htop
    have hcard : (activeSupport (topKVec examplePi 2)).card ≤ 2 := by
      rw [sum_eq_card_activeSupport hbin] at hc
      exact_mod_cast hc
    rw [inSampleStability_eq_sum_activeSupport examplePi hbin]
    set S := activeSupport (topKVec examplePi 2)
    by_cases h0 : (0 : Fin 4) ∈ S
    · have hS' : (S.erase 0).card ≤ 1 := by
        have := Finset.card_erase_of_mem h0
        omega
      rw [← Finset.add_sum_erase S examplePi h0]
      have h0val : examplePi 0 = 9 / 10 := by simp [examplePi_def]
      have herase_le : ∑ i ∈ S.erase 0, examplePi i ≤ 4 / 5 := by
        have hmem_le : ∀ i ∈ S.erase 0, examplePi i ≤ 4 / 5 := by
          intro i hi
          have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
          fin_cases i
          · exact absurd rfl hne
          · simp [examplePi_def]
          · simp [examplePi_def]; norm_num
          · simp [examplePi_def]; norm_num
        calc
          ∑ i ∈ S.erase 0, examplePi i ≤ ∑ _i ∈ S.erase 0, (4 / 5 : ℝ) :=
            Finset.sum_le_sum hmem_le
          _ = ((S.erase 0).card : ℝ) * (4 / 5) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (4 / 5) := by
            have h1 : ((S.erase 0).card : ℝ) ≤ 1 := by exact_mod_cast hS'
            linarith
          _ = 4 / 5 := one_mul _
      linarith
    · have hmem_le : ∀ i ∈ S, examplePi i ≤ 4 / 5 := by
        intro i hi
        have hne : i ≠ 0 := fun h ↦ h0 (h ▸ hi)
        fin_cases i
        · exact absurd rfl hne
        · simp [examplePi_def]
        · simp [examplePi_def]; norm_num
        · simp [examplePi_def]; norm_num
      calc
        ∑ i ∈ S, examplePi i ≤ ∑ _i ∈ S, (4 / 5 : ℝ) := Finset.sum_le_sum hmem_le
        _ = (S.card : ℝ) * (4 / 5) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (4 / 5) := by
          have h2 : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
          linarith
        _ ≤ 17 / 10 := by norm_num
  linarith

/-- Nonzero candidate weight vector `w* = (0, 0, 4/5, 0)` that is a fixed point of cyclic
coordinate descent on `(exampleM, exampleY, γ = 1, examplePi, lam₁ = 6/5, lam₂ = 1)`. -/
def exampleCDPoint : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, 0, 4 / 5, 0]

lemma exampleCDPoint_def : exampleCDPoint = WithLp.toLp 2 ![0, 0, 4 / 5, 0] := by
  rfl

private lemma exampleCDPoint_fixed (j : Fin 4) :
    cdCoordStep exampleM exampleY 1 examplePi (6 / 5) 1 exampleCDPoint j = exampleCDPoint := by
  have hval : cdCoordUpdateVal exampleM exampleY 1 examplePi (6 / 5) 1 exampleCDPoint j =
      exampleCDPoint j := by
    fin_cases j
    · change cdCoordUpdateVal exampleM exampleY 1 examplePi (6 / 5) 1 exampleCDPoint 0 =
        exampleCDPoint 0
      rw [cdCoordUpdateVal_def]
      dsimp only
      have hres : cdResidual exampleM exampleY exampleCDPoint 0 =
          WithLp.toLp 2 ![1, 1, 2 / 5] := by
        ext r
        rw [cdResidual_def]
        fin_cases r <;>
          simp [exampleM_def, exampleY_def, exampleCDPoint_def, colVec_apply,
            Fin.sum_univ_four] ; norm_num
      have hopt : cdUnconstrainedOpt exampleM exampleY 1 exampleCDPoint 0 = 1 / 2 := by
        rw [cdUnconstrainedOpt_def, hres]
        simp [exampleM_def, colVec_apply, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        norm_num
      rw [hopt, hres]
      have hsub : ¬ ((1 / 2 : ℝ) * ‖WithLp.toLp 2 ![1, 1, (2 / 5 : ℝ)] -
            (1 / 2 : ℝ) • colVec exampleM 0‖ ^ 2 +
          (1 / (2 * 1)) * (1 / 2 : ℝ) ^ 2 + (6 / 5 - examplePi 0 * 1) <
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 ![1, 1, (2 / 5 : ℝ)]‖ ^ 2) := by
        simp [exampleM_def, examplePi_def, colVec_apply, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        norm_num
      rw [ite_eq_right hsub]
      simp [exampleCDPoint_def]
    · change cdCoordUpdateVal exampleM exampleY 1 examplePi (6 / 5) 1 exampleCDPoint 1 =
        exampleCDPoint 1
      rw [cdCoordUpdateVal_def]
      dsimp only
      have hres : cdResidual exampleM exampleY exampleCDPoint 1 =
          WithLp.toLp 2 ![1, 1, 2 / 5] := by
        ext r
        rw [cdResidual_def]
        fin_cases r <;>
          simp [exampleM_def, exampleY_def, exampleCDPoint_def, colVec_apply,
            Fin.sum_univ_four] ; norm_num
      have hopt : cdUnconstrainedOpt exampleM exampleY 1 exampleCDPoint 1 = 1 / 2 := by
        rw [cdUnconstrainedOpt_def, hres]
        simp [exampleM_def, colVec_apply, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        norm_num
      rw [hopt, hres]
      have hsub : ¬ ((1 / 2 : ℝ) * ‖WithLp.toLp 2 ![1, 1, (2 / 5 : ℝ)] -
            (1 / 2 : ℝ) • colVec exampleM 1‖ ^ 2 +
          (1 / (2 * 1)) * (1 / 2 : ℝ) ^ 2 + (6 / 5 - examplePi 1 * 1) <
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 ![1, 1, (2 / 5 : ℝ)]‖ ^ 2) := by
        simp [exampleM_def, examplePi_def, colVec_apply, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        norm_num
      rw [ite_eq_right hsub]
      simp [exampleCDPoint_def]
    · change cdCoordUpdateVal exampleM exampleY 1 examplePi (6 / 5) 1 exampleCDPoint 2 =
        exampleCDPoint 2
      rw [cdCoordUpdateVal_def]
      dsimp only
      have hres : cdResidual exampleM exampleY exampleCDPoint 2 =
          WithLp.toLp 2 ![1, 1, 2] := by
        ext r
        rw [cdResidual_def]
        fin_cases r <;>
          simp [exampleM_def, exampleY_def, exampleCDPoint_def, Fin.sum_univ_four]
      have hopt : cdUnconstrainedOpt exampleM exampleY 1 exampleCDPoint 2 = 4 / 5 := by
        rw [cdUnconstrainedOpt_def, hres]
        simp [exampleM_def, colVec_apply, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        norm_num
      rw [hopt, hres]
      have hsub : (1 / 2 : ℝ) * ‖WithLp.toLp 2 ![1, 1, (2 : ℝ)] -
            (4 / 5 : ℝ) • colVec exampleM 2‖ ^ 2 +
          (1 / (2 * 1)) * (4 / 5 : ℝ) ^ 2 + (6 / 5 - examplePi 2 * 1) <
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 ![1, 1, (2 : ℝ)]‖ ^ 2 := by
        simp [exampleM_def, examplePi_def, colVec_apply, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        norm_num
      rw [ite_eq_left hsub]
      simp [exampleCDPoint_def]
    · change cdCoordUpdateVal exampleM exampleY 1 examplePi (6 / 5) 1 exampleCDPoint 3 =
        exampleCDPoint 3
      rw [cdCoordUpdateVal_def]
      dsimp only
      have hres : cdResidual exampleM exampleY exampleCDPoint 3 =
          WithLp.toLp 2 ![1, 1, 2 / 5] := by
        ext r
        rw [cdResidual_def]
        fin_cases r <;>
          simp [exampleM_def, exampleY_def, exampleCDPoint_def, colVec_apply,
            Fin.sum_univ_four] ; norm_num
      have hopt : cdUnconstrainedOpt exampleM exampleY 1 exampleCDPoint 3 = 2 / 3 := by
        rw [cdUnconstrainedOpt_def, hres]
        simp [exampleM_def, colVec_apply, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        norm_num
      rw [hopt, hres]
      have hsub : ¬ ((1 / 2 : ℝ) * ‖WithLp.toLp 2 ![1, 1, (2 / 5 : ℝ)] -
            (2 / 3 : ℝ) • colVec exampleM 3‖ ^ 2 +
          (1 / (2 * 1)) * (2 / 3 : ℝ) ^ 2 + (6 / 5 - examplePi 3 * 1) <
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 ![1, 1, (2 / 5 : ℝ)]‖ ^ 2) := by
        simp [exampleM_def, examplePi_def, colVec_apply, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        norm_num
      rw [ite_eq_right hsub]
      simp [exampleCDPoint_def]
  ext i
  by_cases hi : i = j
  · subst hi
    rw [cdCoordStep_apply_self, hval]
  · rw [cdCoordStep_apply_ne _ _ _ _ _ _ _ hi]

/-- Joint intended-domain non-vacuity witness demonstrating that the binary integer reformulation,
convexity on `[0, 1]⁴`, exact Fréchet gradient and cutting-plane validity, top-`k` knapsack
optimality with strict accuracy–stability trade-off, finite cutting-plane convergence, multi-stage
EPM Pareto recovery, and nonzero local optimality of cyclic coordinate descent are all jointly
satisfied on the concrete `3 × 4` MOSS instance `(exampleM, exampleY, γ = 1, examplePi, k = 2)`. -/
theorem moss_intended_domain_joint_witness :
    let zTop := binaryIndicator ({0, 1} : Finset (Fin 4))
    let zAcc := binaryIndicator ({2, 3} : Finset (Fin 4))
    (∀ i : Fin 4, examplePi i ∈ Set.Icc (0 : ℝ) 1) ∧
    IsLeast (ridgeLossObj exampleM exampleY 1 '' supportConstraintSet zAcc)
      (inSampleLoss exampleM exampleY 1 zAcc) ∧
    ConvexOn ℝ (unitCube 4) (inSampleLoss exampleM exampleY 1) ∧
    HasGradientAt (inSampleLoss exampleM exampleY 1)
      (inSampleLossGrad exampleM exampleY 1 zTop) zTop ∧
    cuttingPlaneVal exampleM exampleY 1 zTop zAcc ≤ inSampleLoss exampleM exampleY 1 zAcc ∧
    inSampleStability examplePi zAcc < inSampleStability examplePi zTop ∧
    inSampleLoss exampleM exampleY 1 zAcc < inSampleLoss exampleM exampleY 1 zTop ∧
    (∃ (cuts : ℕ → Finset (EuclideanSpace ℝ (Fin 4)))
      (zSeq : ℕ → EuclideanSpace ℝ (Fin 4)) (νSeq : ℕ → ℝ) (T : ℕ),
      IsCuttingPlaneRun exampleM exampleY 1 examplePi (7 / 10) 2 ∅ zTop 0 cuts zSeq νSeq ∧
      T ≤ (mossFeasibleSet examplePi (7 / 10) 2).ncard ∧
      IsMinOn (inSampleLoss exampleM exampleY 1) (mossFeasibleSet examplePi (7 / 10) 2) (zSeq T) ∧
      Multiobjective.IsWeaklyEfficient (sparsityFeasibleSet 4 2)
        (mossBiObj exampleM exampleY 1 examplePi) (zSeq T)) ∧
    (∃ (sols : Fin 3 → EuclideanSpace ℝ (Fin 4)),
      ∀ r : Fin 3,
        let eps : Fin 3 → ℝ := ![17 / 10, 7 / 5, 7 / 10]
        sols r ∈ mossFeasibleSet examplePi (eps r) 2 ∧
        IsMinOn (inSampleLoss exampleM exampleY 1) (mossFeasibleSet examplePi (eps r) 2) (sols r) ∧
        Multiobjective.IsWeaklyEfficient (sparsityFeasibleSet 4 2)
          (mossBiObj exampleM exampleY 1 examplePi) (sols r)) ∧
    exampleCDPoint ≠ 0 ∧
    IsLocalMin (cdLagrangian exampleM exampleY 1 examplePi (6 / 5) 1) exampleCDPoint := by
  intro zTop zAcc
  have hγ : (0 : ℝ) < 1 := by norm_num
  have hzTop_bin : isBinaryVec zTop := binaryIndicator_isBinaryVec _
  have hzAcc_bin : isBinaryVec zAcc := binaryIndicator_isBinaryVec _
  have hzTop_mem : zTop ∈ mossFeasibleSet examplePi (7 / 10) 2 := by
    rw [mem_mossFeasibleSet_iff]
    refine ⟨?_, ?_⟩
    · rw [binaryIndicator_mem_sparsityFeasibleSet_iff]; decide
    · simp only [zTop, inSampleStability_binaryIndicator, examplePi_def]
      norm_num
  have hstab_lt : inSampleStability examplePi zAcc < inSampleStability examplePi zTop := by
    simp only [zTop, zAcc, inSampleStability_binaryIndicator, examplePi_def]
    norm_num
  have hloss_lt :
      inSampleLoss exampleM exampleY 1 zAcc < inSampleLoss exampleM exampleY 1 zTop := by
    rw [exampleZAcc_loss, exampleZTop_loss]
    norm_num
  obtain ⟨cuts, zSeq, νSeq, hrun⟩ :=
    exists_cuttingPlaneRun_zero_init exampleM exampleY hγ examplePi (7 / 10) 2 hzTop_mem
  obtain ⟨T, hTle, _, hTmem, hTmin, _⟩ :=
    corollary1_cuttingPlane_convergence_empty_init hγ hrun
  let eps : Fin 3 → ℝ := ![17 / 10, 7 / 5, 7 / 10]
  have heps_anti : Antitone eps := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [eps] at hij ⊢ <;> norm_num
  have heps_le : ∀ r : Fin 3, eps r ≤ epsMax examplePi 2 := by
    intro r
    rw [exampleEpsMax_eq]
    fin_cases r <;> simp [eps] <;> norm_num
  obtain ⟨sols, _, _, _, _, _, hsol_props, _⟩ :=
    epm_sequence_correctness exampleM exampleY hγ examplePi 2 eps heps_anti heps_le
  have hpen : ∀ i : Fin 4, 0 ≤ (6 / 5 : ℝ) - examplePi i * 1 := by
    intro i
    fin_cases i <;> simp [examplePi_def] <;> norm_num
  have hcd_ne : exampleCDPoint ≠ 0 := by
    intro h
    have h2 : exampleCDPoint 2 = 0 := by rw [h]; rfl
    simp [exampleCDPoint_def] at h2
  refine ⟨examplePi_mem_Icc,
    proposition1_binary_reformulation exampleM exampleY hγ hzAcc_bin,
    proposition2_inSampleLoss_convexOn_unitCube exampleM exampleY hγ,
    hasGradientAt_inSampleLoss exampleM exampleY hγ (mem_nonnegOrthant_of_isBinaryVec hzTop_bin),
    cuttingPlaneVal_le_inSampleLoss exampleM exampleY hγ
      (mem_nonnegOrthant_of_isBinaryVec hzTop_bin) (mem_nonnegOrthant_of_isBinaryVec hzAcc_bin),
    hstab_lt,
    hloss_lt,
    ⟨cuts, zSeq, νSeq, T, hrun, hTle, hTmin,
      isWeaklyEfficient_of_isMinOn_mossFeasibleSet exampleM exampleY 1 examplePi (7 / 10) 2
        hTmem hTmin⟩,
    ⟨sols, hsol_props⟩,
    hcd_ne,
    isLocalMin_of_isCoordMinimizer exampleM exampleY hγ examplePi (6 / 5) 1 hpen
      (isCoordMinimizer_of_cdCoordStep_fixed exampleM exampleY hγ examplePi (6 / 5) 1 hpen
        exampleCDPoint_fixed)⟩

end

end Papers.arxiv_2506_08030
