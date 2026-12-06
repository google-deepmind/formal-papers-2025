module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Zhen Shao, Edward Tansley,
   "Random Subspace Cubic-Regularization Methods, with Applications to Low-Rank Functions",
   arXiv:2501.09734 (v1), https://arxiv.org/abs/2501.09734. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09734.GaussianSketching
public import Papers.arxiv_2501_09734.GenericFramework
public import Papers.arxiv_2501_09734.ModelCalculus

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Dynamic Sketching R-ARC-D Convergence (`arXiv:2501.09734v1`, §5)

This module formalizes Section 5 of `arXiv:2501.09734v1`, proving first-order convergence of the
dynamic sketch-dimension variant R-ARC-D under both linear sketch growth and the adaptive
sketched-Hessian-rank
update rule, together with
a joint intended-domain non-vacuity witness on an infinite product of scaled Gaussian matrix
spaces. All results are proved under standard Lean axioms.

## Main declarations

* Dynamic model decrease: `IsRARCDExecution.satisfiesModelDecrease_firstOrder`.
* Matrix rank measurability: `measurable_matrix_rank`.
* Dynamic conditional true-iteration probability bound:
  `IsRARCDExecution.measurableSet_firstOrderTrueIter`,
  `IsRARCDExecution.condExp_firstOrderTrue_ge_of_large_sketch`.
* Linear sketch growth:
  `measureReal_rarcd_burnIn_firstOrder_convergence`,
  `measureReal_rarcd_linear_firstOrder_convergence`.
* Adaptive sketch-size update:
  `IsRARCDExecution.ae_sketchedHessianRank_eq_min`, `ae_maxSketchedRank_lt_of_sketch_lt`,
  `measureReal_rarcd_adaptive_firstOrder_convergence`.
* Joint intended-domain non-vacuity witness: `exists_nontrivial_rarcd_adaptive_witness`.

## Source correspondence

* `main.tex` (`arXiv:2501.09734v1`):
  `\label{alg:R-ARC-D}` (`main.tex:820-844`),
  `\label{thm:low_rank_first_convergence_increase_sketch}` (`main.tex:848-882`),
  `\label{eq:l_k:update:step}` (`main.tex:895-900`),
  `\label{lem:lk:increases}` (`main.tex:942-947`),
  `\label{thm:efficient:dimension:increase}` (`main.tex:951-990`).

## Formalization Notes

* In `\label{thm:low_rank_first_convergence_increase_sketch}` (`main.tex:869-871`) and
  `\label{thm:efficient:dimension:increase}` (`main.tex:971-973`), the displayed iteration lower
  bounds contain the sketch-size expression `4 C_l (log 16 + r + 1)` in place of `τ_α` and place
  the burn-in / exception counts outside the `g(1 / 8, δ₁)` prefactor without accounting for
  step-size drift during those iterations. Both theorems are formalized here with the repaired
  iteration threshold `g(1 / 8, δ₁) * ((f(x₀) - f*) / h(...) + (τ_α + c B) / (1 + c))` and full
  tail exponent `-(7 δ₁² / 16) N` via `GenericFramework.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_09734

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### 1. Dynamic model-decrease assumption (`\label{eq:hEpsAlphaCB}` for R-ARC-D) -/

/-- Dynamic-sketch R-ARC-D satisfies the model-decrease condition with
`firstOrderDecreaseFn`. -/
theorem IsRARCDExecution.satisfiesModelDecrease_firstOrder {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {cfg : GenericAlgConfig d} {κT LH ε εS₂ sMax : ℝ}
    {μ : ∀ m : ℕ, Measure (Matrix (Fin m) (Fin d) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : ℕ → MeasurableSpace Ω}
    {l : ℕ → Ω → ℕ}
    {U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin d) ℝ}
    {sHat : ℕ → Ω → ∀ m : ℕ, EuclideanSpace ℝ (Fin m)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    (hexec : IsRARCDExecution P cfg κT μ f ℱ l U sHat x α)
    (hf : ContDiff ℝ 2 f) (hLH : TauCeti.HasLipschitzHessian LH f)
    (hLH_pos : 0 < LH) (hε : 0 ≤ ε) (hεS₂_lt : εS₂ < 1) (hsMax : 0 < sMax) :
    SatisfiesModelDecrease f (firstOrderCrit f x)
      (fun k ω ↦ IsFirstOrderTrueIter f (x k ω) (U k (l k ω) ω) εS₂ sMax)
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (U k (l k ω) ω) (sHat k ω (l k ω)))
      x (fun k ω ↦ (U k (l k ω) ω)ᵀ.toEuclideanLin (sHat k ω (l k ω))) α
      (firstOrderDecreaseFn cfg.θ cfg.αMax LH εS₂ sMax κT) ε := by
  have h1m : 0 < 1 - εS₂ := sub_pos.mpr hεS₂_lt
  have hθ := cfg.hθ_pos
  have hαMax := cfg.hαMax_pos
  have hκT := hexec.hκT_nonneg
  rw [satisfiesModelDecrease_iff]
  refine ⟨fun z₁ z₂ hz₁ hz₂ ↦ ?_, fun z₁ z₁' z₂ z₂' hz₁ hz₁' hz₂ hz₂' ↦ ?_,
    fun z₁ z₂ hz₁ hz₂ ↦ ?_, fun k ω htrue hsucc hbef ↦ ?_⟩
  · rw [firstOrderDecreaseFn_def]
    have hnn1 : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) / LH ^ ((3 : ℝ) / 2) := by positivity
    have hnn2 : 0 ≤ (Real.sqrt (1 - εS₂) / ((1 / z₂) * sMax + κT)) ^ ((3 : ℝ) / 2) := by
      have : 0 ≤ Real.sqrt (1 - εS₂) / ((1 / z₂) * sMax + κT) := by positivity
      exact Real.rpow_nonneg this _
    exact mul_nonneg (by positivity) (le_min hnn1 hnn2)
  · rw [firstOrderDecreaseFn_def, firstOrderDecreaseFn_def]
    have hz₁'_pos : 0 < z₁' := lt_of_lt_of_le hz₁ hz₁'
    have hz₂'_pos : 0 < z₂' := lt_of_lt_of_le hz₂ hz₂'
    have hpow1 : (z₁ / 2) ^ ((3 : ℝ) / 2) ≤ (z₁' / 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hden_le : (1 / z₂') * sMax + κT ≤ (1 / z₂) * sMax + κT := by
      have : 1 / z₂' ≤ 1 / z₂ := one_div_le_one_div_of_le hz₂ hz₂'
      nlinarith
    have hfrac : Real.sqrt (1 - εS₂) / ((1 / z₂) * sMax + κT) ≤
        Real.sqrt (1 - εS₂) / ((1 / z₂') * sMax + κT) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden_le
    have hmin_le :
        min ((2 : ℝ) ^ ((3 : ℝ) / 2) / LH ^ ((3 : ℝ) / 2))
            ((Real.sqrt (1 - εS₂) / ((1 / z₂) * sMax + κT)) ^ ((3 : ℝ) / 2)) ≤
        min ((2 : ℝ) ^ ((3 : ℝ) / 2) / LH ^ ((3 : ℝ) / 2))
            ((Real.sqrt (1 - εS₂) / ((1 / z₂') * sMax + κT)) ^ ((3 : ℝ) / 2)) :=
      min_le_min_left _ (Real.rpow_le_rpow (by positivity) hfrac (by norm_num))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hmin_le
      (le_min (by positivity) (by positivity)) (by positivity)
  · rw [firstOrderDecreaseFn_def]
    exact mul_pos (by positivity) (lt_min (by positivity) (by positivity))
  · have hcrit :
        ε < ‖gradient f (x k ω + (U k (l k ω) ω)ᵀ.toEuclideanLin (sHat k ω (l k ω)))‖ := by
      have h := beforeCriticality_iff.mp hbef k le_rfl
      rw [firstOrderCrit_apply, (hexec.hgen.hx_succ k ω).1 hsucc] at h
      exact h
    exact firstOrderDecreaseFn_le_sub hf hLH hθ hLH_pos (hexec.hgen.α_pos k ω)
      (hexec.hgen.α_le_αMax k ω) hκT hε hεS₂_lt hsMax (hexec.hstep k ω) hsucc htrue hcrit.le

/-! ### 2. Measurability of matrix rank and dynamic first-order true iterations -/

/-- Matrix rank `Matrix.rank : Matrix (Fin d) (Fin d) ℝ → ℕ` is Borel measurable: each sublevel
set `{A | A.rank ≤ p}` is closed by vanishing of all `(p + 1) × (p + 1)` minors. -/
theorem measurable_matrix_rank {d : ℕ} :
    Measurable (Matrix.rank : Matrix (Fin d) (Fin d) ℝ → ℕ) := by
  have hle_closed (p : ℕ) : IsClosed {A : Matrix (Fin d) (Fin d) ℝ | A.rank ≤ p} := by
    have hset : {A : Matrix (Fin d) (Fin d) ℝ | A.rank ≤ p} =
        ⋂ r : Fin (p + 1) ↪ Fin d, ⋂ c : Fin (p + 1) ↪ Fin d,
          {A : Matrix (Fin d) (Fin d) ℝ | (A.submatrix r c).det = 0} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    rw [hset]
    refine isClosed_iInter fun r ↦ isClosed_iInter fun c ↦ ?_
    have hcont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ (A.submatrix r c).det) :=
      Continuous.matrix_det (continuous_matrix fun i j ↦ continuous_apply_apply (r i) (c j))
    exact isClosed_eq hcont continuous_const
  have heq_meas (p : ℕ) : MeasurableSet {A : Matrix (Fin d) (Fin d) ℝ | A.rank = p} := by
    cases p with
    | zero =>
      have hset : {A : Matrix (Fin d) (Fin d) ℝ | A.rank = 0} =
          {A : Matrix (Fin d) (Fin d) ℝ | A.rank ≤ 0} := by
        ext A; simp
      rw [hset]
      exact (hle_closed 0).measurableSet
    | succ q =>
      have hset : {A : Matrix (Fin d) (Fin d) ℝ | A.rank = q + 1} =
          {A : Matrix (Fin d) (Fin d) ℝ | A.rank ≤ q + 1} \
            {A : Matrix (Fin d) (Fin d) ℝ | A.rank ≤ q} := by
        ext A; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
      rw [hset]
      exact (hle_closed (q + 1)).measurableSet.diff (hle_closed q).measurableSet
  intro s _
  have hpre : (Matrix.rank : Matrix (Fin d) (Fin d) ℝ → ℕ) ⁻¹' s =
      ⋃ p ∈ s, {A : Matrix (Fin d) (Fin d) ℝ | A.rank = p} := by
    ext A; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun p _ ↦ heq_meas p

private lemma continuous_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (gradient f) :=
  have hgrad : ContDiff ℝ 1 (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hf.fderiv_right (by norm_num))
  hgrad.continuous

private lemma continuous_hessianMatrix {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (hessianMatrix f) := by
  have hgrad : ContDiff ℝ 1 (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hf.fderiv_right (by norm_num))
  have hhess : Continuous (TauCeti.hessianOperator f) := by
    have heq : TauCeti.hessianOperator f = fderiv ℝ (gradient f) :=
      funext fun x ↦ (TauCeti.fderiv_gradient f x).symm
    exact heq ▸ hgrad.continuous_fderiv one_ne_zero
  have hlin : Continuous (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearMap
  have hcomp : hessianMatrix f =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm ∘ TauCeti.hessianOperator f :=
    funext fun x ↦ hessianMatrix_def f x
  rw [hcomp]
  exact hlin.comp hhess

private lemma continuous_gradHessAugMatrix {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (gradHessAugMatrix f) := by
  have hg := continuous_gradient hf
  have hH := continuous_hessianMatrix hf
  refine continuous_matrix fun i j ↦ ?_
  refine Fin.cases ?_ (fun j' ↦ ?_) j
  · have heq : (fun x ↦ gradHessAugMatrix f x i 0) = fun x ↦ (gradient f x).ofLp i :=
      funext fun x ↦ by simp
    rw [heq]
    exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hg)
  · have heq : (fun x ↦ gradHessAugMatrix f x i j'.succ) = fun x ↦ hessianMatrix f x i j' :=
      funext fun x ↦ by simp
    rw [heq]
    exact (continuous_apply_apply i j').comp hH

private def firstOrderTrueSet {m d : ℕ} (εS₂ sMax : ℝ) :
    Set (Matrix (Fin d) (Fin (d + 1)) ℝ × Matrix (Fin m) (Fin d) ℝ) :=
  {p | (∀ z : EuclideanSpace ℝ (Fin (d + 1)),
      (1 - εS₂) * ‖p.1.toEuclideanLin z‖ ^ 2 ≤ ‖(p.2 * p.1).toEuclideanLin z‖ ^ 2) ∧
    ‖p.2‖ ≤ sMax}

private lemma continuous_toEuclideanLin_eval {m n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.toEuclideanLin z) := by
  have hcomp : (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.toEuclideanLin z) =
      (WithLp.toLp 2) ∘ fun M i ↦ ∑ j : Fin n, M i j * z.ofLp j := by
    funext M
    apply WithLp.ofLp_injective 2
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hcomp]
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

private lemma isClosed_firstOrderTrueSet {m d : ℕ} (εS₂ sMax : ℝ) :
    IsClosed (firstOrderTrueSet (m := m) (d := d) εS₂ sMax) := by
  have hset : firstOrderTrueSet (m := m) (d := d) εS₂ sMax =
      (⋂ z : EuclideanSpace ℝ (Fin (d + 1)),
        {p : Matrix (Fin d) (Fin (d + 1)) ℝ × Matrix (Fin m) (Fin d) ℝ |
          (1 - εS₂) * ‖p.1.toEuclideanLin z‖ ^ 2 ≤ ‖(p.2 * p.1).toEuclideanLin z‖ ^ 2}) ∩
      {p : Matrix (Fin d) (Fin (d + 1)) ℝ × Matrix (Fin m) (Fin d) ℝ | ‖p.2‖ ≤ sMax} := by
    ext p; simp [firstOrderTrueSet]
  rw [hset]
  refine (isClosed_iInter fun z ↦ isClosed_le ?_ ?_).inter
    (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)
  · exact continuous_const.mul
      ((((continuous_toEuclideanLin_eval z).comp continuous_fst).norm).pow 2)
  · exact (((continuous_toEuclideanLin_eval z).comp
      (continuous_snd.matrix_mul continuous_fst)).norm).pow 2

private lemma rank_gradHessAugMatrix_le {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (gradHessAugMatrix f x).rank ≤ (hessianMatrix f x).rank + 1 := by
  set S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.range (hessianMatrix f x).toEuclideanLin
  set S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {gradient f x}
  have hsub : LinearMap.range (gradHessAugMatrix f x).toEuclideanLin ≤ S₁ ⊔ S₂ := by
    rintro _ ⟨z, rfl⟩
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ z.ofLp j.succ
    have hsplit : (gradHessAugMatrix f x).toEuclideanLin z =
        (hessianMatrix f x).toEuclideanLin v + z.ofLp 0 • gradient f x := by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
        gradHessAugMatrix_zero, gradHessAugMatrix_succ, v]
      ring
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨v, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  have hsup : Module.finrank ℝ ↥(S₁ ⊔ S₂) ≤ Module.finrank ℝ S₁ + Module.finrank ℝ S₂ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂; omega
  have hS₂ : Module.finrank ℝ S₂ ≤ 1 := by
    by_cases hg : gradient f x = 0
    · have hbot : S₂ = ⊥ := Submodule.span_singleton_eq_bot.mpr hg
      exact (Submodule.finrank_mono hbot.le).trans (by simp)
    · simp [S₂, finrank_span_singleton hg]
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact (Submodule.finrank_mono hsub).trans (hsup.trans (Nat.add_le_add_left hS₂ _))

private lemma slice_prob_firstOrderTrue_ge {m d lMin : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {sMax : ℝ}
    (hlMin : 1 ≤ lMin) (hm_ge : lMin ≤ m)
    (hsMax : 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (lMin : ℝ) ≤ sMax)
    (hsize : 4 * gaussianEmbeddingConst *
      (Real.log 16 + ((hessianMatrix f x).rank : ℝ) + 1) ≤ (m : ℝ)) :
    (7 / 8 : ℝ) ≤ (Matrix.scaledGaussianMatrixMeasure m d).real
      {S | (gradHessAugMatrix f x, S) ∈ firstOrderTrueSet (m := m) (d := d) (1 / 2) sMax} := by
  set μ := Matrix.scaledGaussianMatrixMeasure m d
  have hm1 : 1 ≤ m := hlMin.trans hm_ge
  have hS_id : IsScaledGaussianLaw (id : Matrix (Fin m) (Fin d) ℝ → Matrix (Fin m) (Fin d) ℝ) μ :=
    isScaledGaussianLaw_iff.mpr ⟨hm1, ⟨aemeasurable_id, Measure.map_id⟩⟩
  let E₁ : Set (Matrix (Fin m) (Fin d) ℝ) :=
    {S | ∀ z : EuclideanSpace ℝ (Fin (d + 1)),
      (1 - (1 / 2 : ℝ)) * ‖(gradHessAugMatrix f x).toEuclideanLin z‖ ^ 2 ≤
        ‖(S * gradHessAugMatrix f x).toEuclideanLin z‖ ^ 2}
  let E₂ : Set (Matrix (Fin m) (Fin d) ℝ) := {S | ‖S‖ ≤ sMax}
  have hE₁ : 1 - (1 / 16 : ℝ) ≤ μ.real E₁ := by
    have hemb := measureReal_scaledGaussian_oneSided_embedding hS_id (εS₂ := 1 / 2)
      (by norm_num) (by norm_num) (gradHessAugMatrix f x) (rank_gradHessAugMatrix_le f x)
    change 1 - Real.exp (-(m : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianEmbeddingConst +
      ((hessianMatrix f x).rank : ℝ) + 1) ≤ μ.real E₁ at hemb
    have hexp_le :
        Real.exp (-(m : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianEmbeddingConst +
          ((hessianMatrix f x).rank : ℝ) + 1) ≤ 1 / 16 := by
      have harg :
          -(m : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianEmbeddingConst +
            ((hessianMatrix f x).rank : ℝ) + 1 ≤ -Real.log 16 := by
        have hpos := gaussianEmbeddingConst_pos
        have hdiv : Real.log 16 + ((hessianMatrix f x).rank : ℝ) + 1 ≤
            (m : ℝ) / (4 * gaussianEmbeddingConst) :=
          (le_div_iff₀' (by positivity)).mpr hsize
        have heq : -(m : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianEmbeddingConst =
            -((m : ℝ) / (4 * gaussianEmbeddingConst)) := by
          field_simp [hpos.ne']; ring
        linarith
      calc Real.exp (-(m : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianEmbeddingConst +
              ((hessianMatrix f x).rank : ℝ) + 1)
          ≤ Real.exp (-Real.log 16) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log 16))⁻¹ := Real.exp_neg _
        _ = 1 / 16 := by rw [Real.exp_log (by norm_num), one_div]
    linarith
  have hE₂ : 1 - (1 / 16 : ℝ) ≤ μ.real E₂ := by
    have hop := measureReal_opNorm_scaledGaussian_le hS_id (δS₂ := 1 / 16) (by norm_num)
    have hsMax_m :
        1 + Real.sqrt ((d : ℝ) / (m : ℝ)) +
          Real.sqrt (2 * Real.log (1 / (1 / 16 : ℝ)) / (m : ℝ)) ≤ sMax := by
      have hlog_nn : 0 ≤ 2 * Real.log 16 :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
      have hsq_pos : 0 < Real.sqrt (lMin : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hlMin))
      have hsq_le : Real.sqrt (lMin : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hm_ge)
      have heq : 1 + Real.sqrt ((d : ℝ) / (m : ℝ)) +
            Real.sqrt (2 * Real.log (1 / (1 / 16 : ℝ)) / (m : ℝ)) =
          1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (m : ℝ) := by
        rw [show (1 / (1 / 16 : ℝ)) = 16 by norm_num, Real.sqrt_div (Nat.cast_nonneg d),
          Real.sqrt_div hlog_nn]
        ring
      rw [heq]
      have hdiv :
          (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (m : ℝ) ≤
            (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (lMin : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hsq_pos hsq_le
      linarith
    exact hop.trans (measureReal_mono fun S hS ↦ le_trans hS hsMax_m)
  have hE₂_meas : MeasurableSet E₂ :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hadd := measureReal_union_add_inter (μ := μ) (s := E₁) hE₂_meas
  have hle1 : μ.real (E₁ ∪ E₂) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
  have hinter : E₁ ∩ E₂ =
      {S | (gradHessAugMatrix f x, S) ∈ firstOrderTrueSet (m := m) (d := d) (1 / 2) sMax} := by
    ext S; simp [E₁, E₂, firstOrderTrueSet]
  rw [← hinter]
  linarith

private lemma ennreal_mul_measure_le_inter_of_indep {Ω X Y : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[m] A)
    {ξ : Ω → X} {η : Ω → Y} {μ : Measure Y} [IsProbabilityMeasure μ]
    (hξ : Measurable[m] ξ) (hη_meas : Measurable[mΩ] η) (hη_law : HasLaw η μ P)
    (hindep : Indep m (MeasurableSpace.comap η inferInstance) P)
    {G : Set (X × Y)} (hG : MeasurableSet G) {c : ℝ}
    (hslice : ∀ ω ∈ A, c ≤ μ.real {y | (ξ ω, y) ∈ G}) :
    ENNReal.ofReal c * P A ≤ P (A ∩ {ω | (ξ ω, η ω) ∈ G}) := by
  classical
  let φ : Ω → Bool × X := fun ω ↦ (decide (ω ∈ A), ξ ω)
  have hφ_m : Measurable[m] φ := Measurable.prodMk (fun s _ ↦ by
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · convert @MeasurableSet.univ Ω m; ext ω; by_cases h : ω ∈ A <;> simp [h, ht, hf]
    · convert hA; ext ω; by_cases h : ω ∈ A <;> simp [h, ht, hf]
    · convert hA.compl; ext ω; by_cases h : ω ∈ A <;> simp [h, ht, hf]
    · convert @MeasurableSet.empty Ω m; ext ω; by_cases h : ω ∈ A <;> simp [h, ht, hf]) hξ
  have hφ : Measurable[mΩ] φ := @Measurable.mono _ _ m mΩ _ _ _ hφ_m hm le_rfl
  have hmap := ProbabilityTheory.IndepFun.map_prod_eq_prod_map_map hφ.aemeasurable
    hη_meas.aemeasurable (ProbabilityTheory.indep_of_indep_of_le_left hindep hφ_m.comap_le)
  rw [hη_law.map_eq] at hmap
  let E : Set ((Bool × X) × Y) := {p | p.1.1 = true ∧ (p.1.2, p.2) ∈ G}
  have hE_meas : MeasurableSet E :=
    ((measurableSet_singleton true).preimage (measurable_fst.comp measurable_fst)).inter
      (hG.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hpre : A ∩ {ω | (ξ ω, η ω) ∈ G} = (fun ω ↦ (φ ω, η ω)) ⁻¹' E := by
    ext ω; simp [E, φ]
  rw [hpre, ← Measure.map_apply (hφ.prodMk hη_meas) hE_meas, hmap, Measure.prod_apply hE_meas,
    @lintegral_map _ _ mΩ _ P _ _ (measurable_measure_prodMk_left hE_meas) hφ,
    ← lintegral_indicator_const (hm A hA)]
  refine lintegral_mono fun ω ↦ ?_
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω,
      show Prod.mk (φ ω) ⁻¹' E = {y | (ξ ω, y) ∈ G} by ext y; simp [E, φ, hω],
      ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hslice ω hω)
  · rw [Set.indicator_of_notMem hω]; exact bot_le

/-- In a dynamic R-ARC-D execution on a `C²` function `f`, the dynamic first-order true-iteration
event `{ω | IsFirstOrderTrueIter f (x k ω) (U k (l k ω) ω) εS₂ sMax}` is `ℱ (k + 1)`-measurable. -/
theorem IsRARCDExecution.measurableSet_firstOrderTrueIter {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {cfg : GenericAlgConfig d} {κT εS₂ sMax : ℝ}
    {μ : ∀ m : ℕ, Measure (Matrix (Fin m) (Fin d) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : ℕ → MeasurableSpace Ω}
    {l : ℕ → Ω → ℕ}
    {U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin d) ℝ}
    {sHat : ℕ → Ω → ∀ m : ℕ, EuclideanSpace ℝ (Fin m)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    (hexec : IsRARCDExecution P cfg κT μ f ℱ l U sHat x α)
    (hf : ContDiff ℝ 2 f) (k : ℕ) :
    MeasurableSet[ℱ (k + 1)]
      {ω | IsFirstOrderTrueIter f (x k ω) (U k (l k ω) ω) εS₂ sMax} := by
  have hdecomp : {ω | IsFirstOrderTrueIter f (x k ω) (U k (l k ω) ω) εS₂ sMax} =
      ⋃ m : ℕ, {ω | l k ω = m} ∩
        (fun ω ↦ (gradHessAugMatrix f (x k ω), U k m ω)) ⁻¹'
          firstOrderTrueSet (m := m) (d := d) εS₂ sMax := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      firstOrderTrueSet, isFirstOrderTrueIter_iff]
    exact ⟨fun h ↦ ⟨l k ω, rfl, h⟩, fun ⟨_, hm, h⟩ ↦ hm ▸ h⟩
  rw [hdecomp]
  have hM_meas : Measurable[ℱ (k + 1)] (fun ω ↦ gradHessAugMatrix f (x k ω)) :=
    @Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _
      ((continuous_gradHessAugMatrix hf).measurable.comp (hexec.hgen.hx_meas k))
      (hexec.hgen.hℱ_mono k) le_rfl
  refine @MeasurableSet.iUnion Ω ℕ (ℱ (k + 1)) _ _ fun m ↦ ?_
  have hl_m : MeasurableSet[ℱ (k + 1)] {ω | l k ω = m} :=
    hexec.hgen.hℱ_mono k _ ((hexec.hl_meas k) (measurableSet_singleton m))
  have hpair : Measurable[ℱ (k + 1)] (fun ω ↦ (gradHessAugMatrix f (x k ω), U k m ω)) :=
    hM_meas.prodMk (hexec.hU_meas k m)
  exact hl_m.inter (hpair (isClosed_firstOrderTrueSet (m := m) (d := d) εS₂ sMax).measurableSet)

section GaussianRARCD

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {cfg : GenericAlgConfig d}
  {κT : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : ℕ → MeasurableSpace Ω}
  {l : ℕ → Ω → ℕ}
  {U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin d) ℝ}
  {sHat : ℕ → Ω → ∀ m : ℕ, EuclideanSpace ℝ (Fin m)}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}

private lemma condExp_firstOrderTrue_ge_aux {lMin : ℕ} {sMax : ℝ}
    (hexec : IsRARCDExecution P cfg κT (fun m ↦ Matrix.scaledGaussianMatrixMeasure m d)
      f ℱ l U sHat x α)
    (hf : ContDiff ℝ 2 f) (hlMin : 1 ≤ lMin)
    (hsMax : 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (lMin : ℝ) ≤ sMax)
    {k : ℕ} {E : Ω → Prop} (hE : MeasurableSet[ℱ k] {ω | E ω})
    (hlarge : ∀ ω, E ω → lMin ≤ l k ω ∧
      4 * gaussianEmbeddingConst * (Real.log 16 + ((hessianMatrix f (x k ω)).rank : ℝ) + 1) ≤
        (l k ω : ℝ)) :
    ∀ᵐ ω ∂P, E ω →
      (7 / 8 : ℝ) ≤ P[trueIndicator (fun j ω ↦
        IsFirstOrderTrueIter f (x j ω) (U j (l j ω) ω) (1 / 2) sMax) k | ℱ k] ω := by
  let isTrue : ℕ → Ω → Prop := fun j ω ↦
    IsFirstOrderTrueIter f (x j ω) (U j (l j ω) ω) (1 / 2) sMax
  set B : Set Ω := {ω | isTrue k ω}
  set S_E : Set Ω := {ω | E ω}
  have hm : ℱ k ≤ mΩ := hexec.hgen.hℱ_le k
  have hB_meas : MeasurableSet[mΩ] B :=
    hexec.hgen.hℱ_le (k + 1) _ (hexec.measurableSet_firstOrderTrueIter hf k)
  have hind_eq : trueIndicator isTrue k = B.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases h : isTrue k ω
    · rw [trueIndicator_of_true h, Set.indicator_of_mem h]
    · rw [trueIndicator_of_false h, Set.indicator_of_notMem h]
  have hind_int : Integrable (trueIndicator isTrue k) P := by
    rw [hind_eq]; exact (integrable_const (1 : ℝ)).indicator hB_meas
  let f₁ : Ω → ℝ := S_E.indicator (fun _ ↦ (7 / 8 : ℝ))
  let f₂ : Ω → ℝ := S_E.indicator (P[trueIndicator isTrue k | ℱ k])
  have hf₁_sm : StronglyMeasurable[ℱ k] f₁ := stronglyMeasurable_const.indicator hE
  have hf₂_sm : StronglyMeasurable[ℱ k] f₂ := stronglyMeasurable_condExp.indicator hE
  have hae_trim : f₁ ≤ᵐ[P.trim hm] f₂ := by
    refine ae_le_of_forall_setIntegral_le
      (((integrable_const (7 / 8 : ℝ)).indicator (hm _ hE)).trim hm hf₁_sm)
      ((integrable_condExp.indicator (hm _ hE)).trim hm hf₂_sm) fun A hA _ ↦ ?_
    rw [← setIntegral_trim hm hf₁_sm hA, ← setIntegral_trim hm hf₂_sm hA,
      setIntegral_indicator (hm _ hE), setIntegral_indicator (hm _ hE),
      setIntegral_const, smul_eq_mul, mul_comm,
      setIntegral_condExp hm hind_int (hA.inter hE),
      hind_eq, setIntegral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
    set C : Set Ω := A ∩ S_E
    have hC : MeasurableSet[ℱ k] C := hA.inter hE
    let Cm : ℕ → Set Ω := fun m ↦ C ∩ {ω | l k ω = m}
    have hCm_Fk : ∀ m, MeasurableSet[ℱ k] (Cm m) := fun m ↦
      hC.inter ((hexec.hl_meas k) (measurableSet_singleton m))
    have hCm_disj : Pairwise fun m₁ m₂ ↦ Disjoint (Cm m₁) (Cm m₂) := fun m₁ m₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    have hCm_union : C = ⋃ m : ℕ, Cm m := by
      ext ω; simp only [Cm, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨l k ω, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hCmB_union : C ∩ B = ⋃ m : ℕ, Cm m ∩ B := by
      rw [hCm_union, Set.iUnion_inter]
    have hCmB_disj : Pairwise fun m₁ m₂ ↦ Disjoint (Cm m₁ ∩ B) (Cm m₂ ∩ B) := fun m₁ m₂ hne ↦
      (hCm_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hslice_enn : ∀ m : ℕ, ENNReal.ofReal (7 / 8 : ℝ) * P (Cm m) ≤ P (Cm m ∩ B) := fun m ↦ by
      by_cases hne : (Cm m).Nonempty
      · rcases hne with ⟨ω₀, hω₀⟩
        have hm_ge : lMin ≤ m := hω₀.2 ▸ (hlarge ω₀ hω₀.1.2).1
        have hm1 : 1 ≤ m := hlMin.trans hm_ge
        have hBm : Cm m ∩ B = Cm m ∩ {ω | (gradHessAugMatrix f (x k ω), U k m ω) ∈
            firstOrderTrueSet (m := m) (d := d) (1 / 2) sMax} := by
          ext ω
          simp only [Set.mem_inter_iff, B, isTrue, Set.mem_ofPred_eq, firstOrderTrueSet,
            isFirstOrderTrueIter_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.2 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.2.symm ▸ h2⟩⟩
        rw [hBm]
        exact ennreal_mul_measure_le_inter_of_indep hm (hCm_Fk m)
          ((continuous_gradHessAugMatrix hf).measurable.comp (hexec.hgen.hx_meas k))
          (@Measurable.mono _ _ (ℱ (k + 1)) mΩ _ _ _ (hexec.hU_meas k m)
            (hexec.hgen.hℱ_le (k + 1)) le_rfl)
          (hexec.hU_law k m hm1) (hexec.hU_indep k m hm1)
          (isClosed_firstOrderTrueSet (m := m) (d := d) (1 / 2) sMax).measurableSet
          (fun ω hω ↦ slice_prob_firstOrderTrue_ge hlMin hm_ge hsMax
            (hω.2 ▸ (hlarge ω hω.1.2).2))
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.empty_inter, measure_empty, mul_zero]
    have henn : ENNReal.ofReal (7 / 8 : ℝ) * P C ≤ P (C ∩ B) := by
      rw [hCmB_union, hCm_union, measure_iUnion hCm_disj (fun m ↦ hm _ (hCm_Fk m)),
        measure_iUnion hCmB_disj (fun m ↦ (hm _ (hCm_Fk m)).inter hB_meas),
        ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum hslice_enn
    have hto := ENNReal.toReal_mono (measure_ne_top P _) henn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hto
    simpa [measureReal_def] using hto
  filter_upwards [ae_le_of_ae_le_trim hae_trim] with ω hω hEω
  simp only [f₁, f₂, S_E, Set.indicator_of_mem hEω] at hω
  exact hω

/-- **Dynamic conditional true-iteration probability bound:** in a scaled Gaussian R-ARC-D
execution on a `C²` function `f`, on any `ℱ k`-measurable event `E` where `l k ω ≥ lMin ≥ 1` and
`l k ω ≥ 4 C_l (log 16 + rank(∇²f(x_k ω)) + 1)`, the conditional probability of a
`(1 / 2, 1 + (√d + √(2 log 16)) / √lMin)`-true iteration given `ℱ k` is at least `7 / 8` almost
surely on `E`. -/
theorem IsRARCDExecution.condExp_firstOrderTrue_ge_of_large_sketch {lMin : ℕ}
    (hexec : IsRARCDExecution P cfg κT (fun m ↦ Matrix.scaledGaussianMatrixMeasure m d)
      f ℱ l U sHat x α)
    (hf : ContDiff ℝ 2 f) (hlMin : 1 ≤ lMin)
    {k : ℕ} {E : Ω → Prop} (hE : MeasurableSet[ℱ k] {ω | E ω})
    (hlarge : ∀ ω, E ω → lMin ≤ l k ω ∧
      4 * gaussianEmbeddingConst * (Real.log 16 + ((hessianMatrix f (x k ω)).rank : ℝ) + 1) ≤
        (l k ω : ℝ)) :
    let sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (lMin : ℝ)
    ∀ᵐ ω ∂P, E ω →
      (7 / 8 : ℝ) ≤ P[trueIndicator (fun j ω ↦
        IsFirstOrderTrueIter f (x j ω) (U j (l j ω) ω) (1 / 2) sMax) k | ℱ k] ω :=
  condExp_firstOrderTrue_ge_aux hexec hf hlMin le_rfl hE hlarge

/-! ### 3. Theorem 5.1: Linear growth -/

/-- Burn-in convergence theorem for scaled Gaussian R-ARC-D on a rank-`r` function: if
`l k ω ≥ L₀ = max 1 ⌈4 C_l (log 16 + r + 1)⌉₊` for all `k ≥ B`, then first-order `ε`-criticality
is reached within `N` iterations with probability at least `1 - exp (-(7 δ₁² / 16) N)` once
`N ≥ g(1 / 8, δ₁) * ((f(x₀) - f*) / h(ε, α₀ γ₁^{c + τ_α}) + (τ_α + c B) / (1 + c))`. -/
theorem measureReal_rarcd_burnIn_firstOrder_convergence {r B N : ℕ} {LH fStar ε δ₁ : ℝ}
    (heff : HasEffectiveRank f r) (hf : ContDiff ℝ 2 f) (hfStar : ∀ y, fStar ≤ f y)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH) (hε : 0 < ε)
    (hexec : IsRARCDExecution P cfg κT (fun m ↦ Matrix.scaledGaussianMatrixMeasure m d)
      f ℱ l U sHat x α)
    (hl_ge : ∀ k ω, B ≤ k →
      max 1 (Nat.ceil (4 * gaussianEmbeddingConst * (Real.log 16 + (r : ℝ) + 1))) ≤ l k ω)
    (hδS : (1 / 8 : ℝ) < (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2)
    (hδ₁ : 0 < δ₁) (hg_pos : 0 < iterationPrefactor cfg.c (1 / 8) δ₁)
    (hN :
      let sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) /
        Real.sqrt (4 * gaussianEmbeddingConst * (Real.log 16 + (r : ℝ) + 1))
      let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
      iterationPrefactor cfg.c (1 / 8) δ₁ *
        ((f cfg.x₀ - fStar) / firstOrderDecreaseFn cfg.θ cfg.αMax LH (1 / 2) sMax κT ε
          (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) +
          ((τ : ℝ) + (cfg.c : ℝ) * (B : ℝ)) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    1 - Real.exp (-(7 * δ₁ ^ 2 / 16) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (firstOrderCrit f x) ε N ω} := by
  set thresh : ℝ := 4 * gaussianEmbeddingConst * (Real.log 16 + (r : ℝ) + 1)
  set L₀ : ℕ := max 1 (Nat.ceil thresh)
  set sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt thresh
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hthresh_pos : 0 < thresh := by
    dsimp only [thresh]; have hC := gaussianEmbeddingConst_pos; positivity
  have hL₀_ge_one : 1 ≤ L₀ := le_max_left _ _
  have hthresh_le_L₀ : thresh ≤ (L₀ : ℝ) :=
    (Nat.le_ceil thresh).trans (by exact_mod_cast le_max_right 1 (Nat.ceil thresh))
  have hsMax_ge :
      1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (L₀ : ℝ) ≤ sMax := by
    dsimp only [sMax]
    have hdiv : (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (L₀ : ℝ) ≤
        (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt thresh :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hthresh_pos)
        (Real.sqrt_le_sqrt hthresh_le_L₀)
    linarith
  have hsMax_pos : 0 < sMax := by dsimp only [sMax]; positivity
  have hcond : ∀ k, B ≤ k → k < N →
      ∀ᵐ ω ∂P, 1 - (1 / 8 : ℝ) ≤ P[trueIndicator (fun j ω ↦
        IsFirstOrderTrueIter f (x j ω) (U j (l j ω) ω) (1 / 2) sMax) k | ℱ k] ω := fun k hk _ ↦ by
    have h := condExp_firstOrderTrue_ge_aux hexec hf hL₀_ge_one hsMax_ge (k := k)
      (E := fun _ ↦ True) (@MeasurableSet.univ Ω (ℱ k)) fun ω _ ↦ by
        refine ⟨hl_ge k ω hk, ?_⟩
        have hrank : ((hessianMatrix f (x k ω)).rank : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast hessianMatrix_rank_le_of_hasEffectiveRank heff hf (x k ω)
        have hle_thresh : 4 * gaussianEmbeddingConst *
            (Real.log 16 + ((hessianMatrix f (x k ω)).rank : ℝ) + 1) ≤ thresh := by
          dsimp only [thresh]; have hC := gaussianEmbeddingConst_pos.le; nlinarith
        exact hle_thresh.trans (hthresh_le_L₀.trans (by exact_mod_cast hl_ge k ω hk))
    filter_upwards [h] with ω hω
    rw [show (1 - (1 / 8 : ℝ)) = 7 / 8 by norm_num]
    exact hω trivial
  have hbound := measureReal_reachesCriticalityBy_after_burnIn (B := B)
    (δS := 1 / 8) hexec.hgen hfStar hε (by norm_num)
    ((δS_lt_one_fourth_of_lt_div_add_one_sq cfg.hc_pos hδS).trans (by norm_num))
    (hexec.measurableSet_firstOrderTrueIter hf) hcond
    (hexec.satisfiesSuccessBelowThreshold _ _ hLH hLH_pos)
    (hexec.satisfiesModelDecrease_firstOrder hf hLH hLH_pos hε.le (by norm_num) hsMax_pos)
    hexec.satisfiesMonotoneObjective hδ₁ hg_pos hN
  have hexp_eq : -(δ₁ ^ 2 / 2) * (1 - (1 / 8 : ℝ)) * (N : ℝ) = -(7 * δ₁ ^ 2 / 16) * (N : ℝ) := by
    ring
  rwa [hexp_eq] at hbound

/-- **Linear dynamic-sketch first-order convergence:** for a `C²` low-rank function `f` of
effective rank `r` with `L_H`-Lipschitz Hessian bounded below by `fStar`, running scaled Gaussian
R-ARC-D with linear sketch growth `l k ω = k + 1` achieves
`P(min_{k ≤ N} ‖∇f(x_{k+1})‖ ≤ ε) ≥ 1 - exp (-(7 δ₁² / 16) N)` once `N` exceeds the burn-in
iteration threshold with `B = max 1 ⌈4 C_l (log 16 + r + 1)⌉₊ - 1`. -/
theorem measureReal_rarcd_linear_firstOrder_convergence {r N : ℕ} {LH fStar ε δ₁ : ℝ}
    (heff : HasEffectiveRank f r) (hf : ContDiff ℝ 2 f) (hfStar : ∀ y, fStar ≤ f y)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH) (hε : 0 < ε)
    (hexec : IsRARCDExecution P cfg κT (fun m ↦ Matrix.scaledGaussianMatrixMeasure m d)
      f ℱ l U sHat x α)
    (hl_lin : ∀ k ω, l k ω = k + 1)
    (hδS : (1 / 8 : ℝ) < (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2)
    (hδ₁ : 0 < δ₁) (hg_pos : 0 < iterationPrefactor cfg.c (1 / 8) δ₁)
    (hN :
      let L₀ : ℕ := max 1 (Nat.ceil (4 * gaussianEmbeddingConst * (Real.log 16 + (r : ℝ) + 1)))
      let B : ℕ := L₀ - 1
      let sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) /
        Real.sqrt (4 * gaussianEmbeddingConst * (Real.log 16 + (r : ℝ) + 1))
      let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
      iterationPrefactor cfg.c (1 / 8) δ₁ *
        ((f cfg.x₀ - fStar) / firstOrderDecreaseFn cfg.θ cfg.αMax LH (1 / 2) sMax κT ε
          (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) +
          ((τ : ℝ) + (cfg.c : ℝ) * (B : ℝ)) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    1 - Real.exp (-(7 * δ₁ ^ 2 / 16) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (firstOrderCrit f x) ε N ω} := by
  set L₀ : ℕ := max 1 (Nat.ceil (4 * gaussianEmbeddingConst * (Real.log 16 + (r : ℝ) + 1)))
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  refine measureReal_rarcd_burnIn_firstOrder_convergence (B := L₀ - 1) heff hf hfStar hLH hLH_pos
    hε hexec (fun k ω hk ↦ ?_) hδS hδ₁ hg_pos hN
  rw [hl_lin k ω]
  omega

/-! ### 4. Lemma 5.4 and Theorem 5.5: Adaptive sketch-size update -/

private lemma adaptiveSketchUpdate_lower_bound {C D : ℝ} {rHat l : ℕ → ℕ}
    (hupd : ∀ k, l (k + 1) = adaptiveSketchUpdate C D rHat k (l k)) :
    ∀ k : ℕ, 1 ≤ k → C * (maxSketchedRank rHat (k - 1) : ℝ) + D ≤ (l k : ℝ) := by
  have hind : ∀ j : ℕ, C * (maxSketchedRank rHat j : ℝ) + D ≤ (l (j + 1) : ℝ) := by
    intro j
    induction j with
    | zero =>
      rw [hupd 0, adaptiveSketchUpdate_def]
      simp only [true_or, ↓reduceIte]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
    | succ j ih =>
      rw [hupd (j + 1), adaptiveSketchUpdate_def, Nat.add_sub_cancel]
      by_cases hlt : maxSketchedRank rHat j < maxSketchedRank rHat (j + 1)
      · simp only [hlt, or_true, ↓reduceIte]
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
      · have hcond : ¬ (j + 1 = 0 ∨ maxSketchedRank rHat j < maxSketchedRank rHat (j + 1)) := by
          omega
        simp only [hcond, ↓reduceIte]
        have hle : maxSketchedRank rHat j ≤ maxSketchedRank rHat (j + 1) := by
          rw [maxSketchedRank_succ]; exact le_max_left _ _
        have heq : maxSketchedRank rHat (j + 1) = maxSketchedRank rHat j := by omega
        rwa [heq]
  intro k hk
  simpa only [Nat.sub_add_cancel hk] using hind (k - 1)

/-- Almost-sure exact rank preservation for dynamic scaled Gaussian sketches in R-ARC-D:
at every iteration `k`, `rank(S_k ∇²f(x_k) S_kᵀ) = min (l_k, rank(∇²f(x_k)))` almost surely. -/
theorem IsRARCDExecution.ae_sketchedHessianRank_eq_min
    (hexec : IsRARCDExecution P cfg κT (fun m ↦ Matrix.scaledGaussianMatrixMeasure m d)
      f ℱ l U sHat x α)
    (hf : ContDiff ℝ 2 f) (k : ℕ) :
    ∀ᵐ ω ∂P, sketchedHessianRank f (x k ω) (U k (l k ω) ω) =
      min (l k ω) (hessianMatrix f (x k ω)).rank := by
  rw [ae_iff]
  have hsub : {ω | ¬ sketchedHessianRank f (x k ω) (U k (l k ω) ω) =
        min (l k ω) (hessianMatrix f (x k ω)).rank} ⊆
      ⋃ m : ℕ, {ω | l k ω = m ∧ 1 ≤ m ∧
        (U k m ω * hessianMatrix f (x k ω) * (U k m ω)ᵀ).rank ≠
          min m (hessianMatrix f (x k ω)).rank} := by
    intro ω hω
    refine Set.mem_iUnion.mpr ⟨l k ω, rfl, hexec.hl_pos k ω, ?_⟩
    simpa only [Set.mem_ofPred_eq, sketchedHessianRank_apply] using hω
  refine measure_mono_null hsub (measure_iUnion_null fun m ↦ ?_)
  by_cases hm : 1 ≤ m
  · let ξ : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ hessianMatrix f (x k ω)
    let η : Ω → Matrix (Fin m) (Fin d) ℝ := U k m
    let μm : Measure (Matrix (Fin m) (Fin d) ℝ) := Matrix.scaledGaussianMatrixMeasure m d
    have hξ_Fk : Measurable[ℱ k] ξ :=
      (continuous_hessianMatrix hf).measurable.comp (hexec.hgen.hx_meas k)
    have hξ : Measurable[mΩ] ξ := @Measurable.mono _ _ (ℱ k) mΩ _ _ _ hξ_Fk
      (hexec.hgen.hℱ_le k) le_rfl
    have hη : Measurable[mΩ] η := @Measurable.mono _ _ (ℱ (k + 1)) mΩ _ _ _ (hexec.hU_meas k m)
      (hexec.hgen.hℱ_le (k + 1)) le_rfl
    let BadSymm : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ) :=
      {p | p.1.IsSymm ∧ (p.2 * p.1 * p.2ᵀ).rank ≠ min m p.1.rank}
    have hBad_meas : MeasurableSet BadSymm := by
      have hsymm_meas : MeasurableSet
          {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ | p.1.IsSymm} := by
        have htr : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ ↦
            p.1ᵀ) :=
          continuous_matrix fun i j ↦ (continuous_apply_apply j i).comp continuous_fst
        exact (isClosed_eq htr continuous_fst).measurableSet
      have hconj : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ ↦
          p.2 * p.1 * p.2ᵀ) :=
        (continuous_snd.matrix_mul continuous_fst).matrix_mul
          (continuous_matrix fun i j ↦ (continuous_apply_apply j i).comp continuous_snd)
      have hφ₁ : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ ↦
          (p.2 * p.1 * p.2ᵀ).rank) := measurable_matrix_rank.comp hconj.measurable
      have hφ₂ : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ ↦
          min m p.1.rank) :=
        measurable_from_top.comp (measurable_matrix_rank.comp measurable_fst)
      have hne_meas : MeasurableSet
          {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ |
            (p.2 * p.1 * p.2ᵀ).rank ≠ min m p.1.rank} :=
        (hφ₁.prodMk hφ₂) (MeasurableSet.of_discrete (s := {q : ℕ × ℕ | q.1 ≠ q.2}))
      exact hsymm_meas.inter hne_meas
    have hsub_m : {ω | l k ω = m ∧ 1 ≤ m ∧
        (U k m ω * hessianMatrix f (x k ω) * (U k m ω)ᵀ).rank ≠
          min m (hessianMatrix f (x k ω)).rank} ⊆ (fun ω ↦ (ξ ω, η ω)) ⁻¹' BadSymm :=
      fun ω hω ↦ ⟨isSymm_hessianMatrix hf.contDiffAt, hω.2.2⟩
    refine measure_mono_null hsub_m ?_
    have hmap := ProbabilityTheory.IndepFun.map_prod_eq_prod_map_map hξ.aemeasurable
      hη.aemeasurable (ProbabilityTheory.indep_of_indep_of_le_left (hexec.hU_indep k m hm)
        hξ_Fk.comap_le)
    rw [(hexec.hU_law k m hm).map_eq] at hmap
    have _ : IsProbabilityMeasure (P.map ξ) :=
      (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance
    rw [← Measure.map_apply (hξ.prodMk hη) hBad_meas, hmap, Measure.prod_apply hBad_meas]
    have hzero : ∀ A : Matrix (Fin d) (Fin d) ℝ, μm (Prod.mk A ⁻¹' BadSymm) = 0 := fun A ↦ by
      by_cases hA : A.IsSymm
      · have hS_id : IsScaledGaussianLaw
            (id : Matrix (Fin m) (Fin d) ℝ → Matrix (Fin m) (Fin d) ℝ) μm :=
          isScaledGaussianLaw_iff.mpr ⟨hm, ⟨aemeasurable_id, Measure.map_id⟩⟩
        have hae := ae_rank_mul_symm_mul_transpose_scaledGaussian hA rfl hS_id
        rw [ae_iff] at hae
        change μm {S | (S * A * Sᵀ).rank ≠ min m A.rank} = 0 at hae
        have hpre : Prod.mk A ⁻¹' BadSymm = {S | (S * A * Sᵀ).rank ≠ min m A.rank} := by
          ext S; simp [BadSymm, hA]
        rw [hpre]; exact hae
      · have hempty : Prod.mk A ⁻¹' BadSymm = ∅ := by ext S; simp [BadSymm, hA]
        rw [hempty, measure_empty]
    change ∫⁻ A, μm (Prod.mk A ⁻¹' BadSymm) ∂P.map ξ = 0
    rw [lintegral_congr hzero, lintegral_zero]
  · have hempty : {ω | l k ω = m ∧ 1 ≤ m ∧
        (U k m ω * hessianMatrix f (x k ω) * (U k m ω)ᵀ).rank ≠
          min m (hessianMatrix f (x k ω)).rank} = ∅ := by
      ext ω; simp [hm]
    rw [hempty, measure_empty]

/-- **Strict growth of running maximum sketched rank:** under the
adaptive sketch-size update rule `\label{eq:l_k:update:step}` with `C, D ≥ 1`, at every iteration
`k ≥ 1`, whenever `l_k < C r_k + D` the running maximum sketched Hessian rank strictly increases
(`\hat{R}_{k-1} < \hat{R}_k`) almost surely. -/
theorem ae_maxSketchedRank_lt_of_sketch_lt {k : ℕ} {C D : ℝ}
    (hf : ContDiff ℝ 2 f) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hexec : IsRARCDExecution P cfg κT (fun m ↦ Matrix.scaledGaussianMatrixMeasure m d)
      f ℱ l U sHat x α)
    (hupd : ∀ j ω, l (j + 1) ω =
      adaptiveSketchUpdate C D
        (fun i ↦ sketchedHessianRank f (x i ω) (U i (l i ω) ω)) j (l j ω))
    (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P,
      (l k ω : ℝ) < C * ((hessianMatrix f (x k ω)).rank : ℝ) + D →
        maxSketchedRank (fun j ↦ sketchedHessianRank f (x j ω) (U j (l j ω) ω)) (k - 1) <
          maxSketchedRank (fun j ↦ sketchedHessianRank f (x j ω) (U j (l j ω) ω)) k := by
  filter_upwards [hexec.ae_sketchedHessianRank_eq_min hf k] with ω hrank_eq hlt
  set rHat : ℕ → ℕ := fun j ↦ sketchedHessianRank f (x j ω) (U j (l j ω) ω)
  have hlb : C * (maxSketchedRank rHat (k - 1) : ℝ) + D ≤ (l k ω : ℝ) :=
    adaptiveSketchUpdate_lower_bound (l := fun j ↦ l j ω) (fun j ↦ hupd j ω) k hk
  have hR_lt_rk : maxSketchedRank rHat (k - 1) < (hessianMatrix f (x k ω)).rank := by
    have hreal : (maxSketchedRank rHat (k - 1) : ℝ) < ((hessianMatrix f (x k ω)).rank : ℝ) := by
      nlinarith
    exact Nat.cast_lt.mp hreal
  have hR_lt_lk : maxSketchedRank rHat (k - 1) < l k ω := by
    have hreal : (maxSketchedRank rHat (k - 1) : ℝ) < (l k ω : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (maxSketchedRank rHat (k - 1))]
    exact Nat.cast_lt.mp hreal
  have hR_lt_rHat : maxSketchedRank rHat (k - 1) < rHat k := by
    dsimp only [rHat]
    rw [hrank_eq]
    exact lt_min hR_lt_lk hR_lt_rk
  have hsucc : maxSketchedRank rHat k = max (maxSketchedRank rHat (k - 1)) (rHat k) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [maxSketchedRank_succ, Nat.sub_add_cancel hk]
  rw [hsucc]
  exact lt_of_lt_of_le hR_lt_rHat (le_max_right _ _)

/-- **Adaptive dynamic-sketch first-order convergence:** for a `C²` low-rank function `f` of
effective rank
`r` with `L_H`-Lipschitz Hessian bounded below by `fStar`, running scaled Gaussian R-ARC-D from
`l₀ ≥ 1` with the adaptive update rule `\label{eq:l_k:update:step}` at `C = 4 C_l`,
`D = 4 C_l (log 16 + 1)` encounters at most `r + 1` undersized iterations almost surely and
achieves `P(min_{k ≤ N} ‖∇f(x_{k+1})‖ ≤ ε) ≥ 1 - exp (-(7 δ₁² / 16) N)` once `N` exceeds the
repaired iteration threshold with `B = r + 1` and `sMax = 1 + (√d + √(2 log 16)) / √l₀`. -/
theorem measureReal_rarcd_adaptive_firstOrder_convergence {r l₀ N : ℕ} {LH fStar ε δ₁ : ℝ}
    (hl₀ : 1 ≤ l₀) (heff : HasEffectiveRank f r) (hf : ContDiff ℝ 2 f)
    (hfStar : ∀ y, fStar ≤ f y) (hLH : TauCeti.HasLipschitzHessian LH f)
    (hLH_pos : 0 < LH) (hε : 0 < ε)
    (hexec : IsRARCDExecution P cfg κT (fun m ↦ Matrix.scaledGaussianMatrixMeasure m d)
      f ℱ l U sHat x α)
    (hl_init : ∀ ω, l 0 ω = l₀)
    (hupd : ∀ k ω, l (k + 1) ω =
      adaptiveSketchUpdate (4 * gaussianEmbeddingConst)
        (4 * gaussianEmbeddingConst * (Real.log 16 + 1))
        (fun j ↦ sketchedHessianRank f (x j ω) (U j (l j ω) ω)) k (l k ω))
    (hδS : (1 / 8 : ℝ) < (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2)
    (hδ₁ : 0 < δ₁) (hg_pos : 0 < iterationPrefactor cfg.c (1 / 8) δ₁)
    (hN :
      let sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (l₀ : ℝ)
      let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
      iterationPrefactor cfg.c (1 / 8) δ₁ *
        ((f cfg.x₀ - fStar) / firstOrderDecreaseFn cfg.θ cfg.αMax LH (1 / 2) sMax κT ε
          (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) +
          ((τ : ℝ) + (cfg.c : ℝ) * ((r + 1 : ℕ) : ℝ)) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    1 - Real.exp (-(7 * δ₁ ^ 2 / 16) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (firstOrderCrit f x) ε N ω} := by
  classical
  set C : ℝ := 4 * gaussianEmbeddingConst
  set D : ℝ := 4 * gaussianEmbeddingConst * (Real.log 16 + 1)
  set sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (l₀ : ℝ)
  have hC : 1 ≤ C := by dsimp only [C]; rw [gaussianEmbeddingConst_def]; norm_num
  have hD : 1 ≤ D := by
    dsimp only [D]
    have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)
    rw [gaussianEmbeddingConst_def]; linarith
  have hsMax_pos : 0 < sMax := by dsimp only [sMax]; positivity
  have hl_ge_l₀ : ∀ k ω, l₀ ≤ l k ω := fun k ω ↦ by
    induction k with
    | zero => rw [hl_init ω]
    | succ k ih => exact ih.trans (hexec.hl_mono k ω)
  let exc : ℕ → Ω → Prop := fun k ω ↦
    (l k ω : ℝ) < C * ((hessianMatrix f (x k ω)).rank : ℝ) + D
  have hexc_meas : ∀ k, MeasurableSet[ℱ k] {ω | exc k ω} := fun k ↦ by
    have hpair : Measurable[ℱ k] (fun ω ↦ (l k ω, (hessianMatrix f (x k ω)).rank)) :=
      (hexec.hl_meas k).prodMk (measurable_matrix_rank.comp
        ((continuous_hessianMatrix hf).measurable.comp (hexec.hgen.hx_meas k)))
    exact hpair (MeasurableSet.of_discrete (s := {q : ℕ × ℕ | (q.1 : ℝ) < C * (q.2 : ℝ) + D}))
  have hcond : ∀ k < N, ∀ᵐ ω ∂P, ¬ exc k ω →
      1 - (1 / 8 : ℝ) ≤ P[trueIndicator (fun j ω ↦
        IsFirstOrderTrueIter f (x j ω) (U j (l j ω) ω) (1 / 2) sMax) k | ℱ k] ω := fun k _ ↦ by
    have h := hexec.condExp_firstOrderTrue_ge_of_large_sketch hf hl₀ (k := k)
      (E := fun ω ↦ ¬ exc k ω) (hexc_meas k).compl fun ω hnot ↦ by
        refine ⟨hl_ge_l₀ k ω, ?_⟩
        have hge : C * ((hessianMatrix f (x k ω)).rank : ℝ) + D ≤ (l k ω : ℝ) := not_lt.mp hnot
        have heq : 4 * gaussianEmbeddingConst *
            (Real.log 16 + ((hessianMatrix f (x k ω)).rank : ℝ) + 1) =
            C * ((hessianMatrix f (x k ω)).rank : ℝ) + D := by
          dsimp only [C, D]; ring
        rwa [heq]
    filter_upwards [h] with ω hω hnot
    rw [show (1 - (1 / 8 : ℝ)) = 7 / 8 by norm_num]
    exact hω hnot
  have hae_inc : ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k → exc k ω →
      maxSketchedRank (fun j ↦ sketchedHessianRank f (x j ω) (U j (l j ω) ω)) (k - 1) <
        maxSketchedRank (fun j ↦ sketchedHessianRank f (x j ω) (U j (l j ω) ω)) k :=
    ae_all_iff.mpr fun k ↦
      if hk : 1 ≤ k then
        (ae_maxSketchedRank_lt_of_sketch_lt hf hC hD hexec hupd hk).mono fun _ hω _ ↦ hω
      else
        Eventually.of_forall fun _ h ↦ (hk h).elim
  have hB : ∀ᵐ ω ∂P, BeforeCriticality (firstOrderCrit f x) ε N ω →
      Set.ncard {k : ℕ | k < N ∧ exc k ω} ≤ r + 1 := by
    filter_upwards [hae_inc] with ω hω _
    let rHat : ℕ → ℕ := fun j ↦ sketchedHessianRank f (x j ω) (U j (l j ω) ω)
    let g : ℕ → ℕ := maxSketchedRank rHat
    have hrHat_le : ∀ j, rHat j ≤ r := fun j ↦ by
      dsimp only [rHat]
      rw [sketchedHessianRank_apply]
      exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
        (hessianMatrix_rank_le_of_hasEffectiveRank heff hf (x j ω))
    have hg_le : ∀ j, g j ≤ r := fun j ↦ by
      dsimp only [g]; rw [maxSketchedRank_def]
      exact Finset.sup'_le _ _ fun i _ ↦ hrHat_le i
    have hg_mono : Monotone g := monotone_nat_of_le_succ fun j ↦ by
      dsimp only [g]; rw [maxSketchedRank_succ]; exact le_max_left _ _
    let S₁ : Finset ℕ := (Finset.Ico 1 N).filter (fun k ↦ exc k ω)
    have hS₁_card : S₁.card ≤ r := by
      have hmaps : Set.MapsTo g (S₁ : Set ℕ) (Finset.Icc 1 r : Set ℕ) := by
        intro k hk
        simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_Ico] at hk
        simp only [Finset.mem_coe, Finset.mem_Icc]
        have hlt := hω k hk.1.1 hk.2
        exact ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt), hg_le k⟩
      have hinj : Set.InjOn g (S₁ : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · exfalso
          have h1 : g k₁ ≤ g (k₂ - 1) := hg_mono (by omega)
          have h2 : g (k₂ - 1) < g k₂ := hω k₂ hk₂.1.1 hk₂.2
          omega
        · rfl
        · exfalso
          have h1 : g k₂ ≤ g (k₁ - 1) := hg_mono (by omega)
          have h2 : g (k₁ - 1) < g k₁ := hω k₁ hk₁.1.1 hk₁.2
          omega
      exact (Finset.card_le_card_of_injOn g hmaps hinj).trans (by simp)
    have hsub : {k : ℕ | k < N ∧ exc k ω} ⊆ ((insert 0 S₁ : Finset ℕ) : Set ℕ) := by
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_insert, S₁, Finset.mem_filter, Finset.mem_Ico]
      by_cases h0 : k = 0
      · exact Or.inl h0
      · exact Or.inr ⟨⟨by omega, hk.1⟩, hk.2⟩
    calc Set.ncard {k : ℕ | k < N ∧ exc k ω}
        ≤ Set.ncard ((insert 0 S₁ : Finset ℕ) : Set ℕ) :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (insert 0 S₁).card := Set.ncard_coe_finset _
      _ ≤ S₁.card + 1 := Finset.card_insert_le 0 S₁
      _ ≤ r + 1 := Nat.add_le_add_right hS₁_card 1
  have hbound := measureReal_reachesCriticalityBy_with_predictable_exceptions
    (exc := exc) (B := r + 1) (δS := 1 / 8) hexec.hgen hfStar hε (by norm_num)
    ((δS_lt_one_fourth_of_lt_div_add_one_sq cfg.hc_pos hδS).trans (by norm_num))
    (hexec.measurableSet_firstOrderTrueIter hf) hexc_meas hcond hB
    (hexec.satisfiesSuccessBelowThreshold _ _ hLH hLH_pos)
    (hexec.satisfiesModelDecrease_firstOrder hf hLH hLH_pos hε.le (by norm_num) hsMax_pos)
    hexec.satisfiesMonotoneObjective hδ₁ hg_pos hN
  have hexp_eq : -(δ₁ ^ 2 / 2) * (1 - (1 / 8 : ℝ)) * (N : ℝ) = -(7 * δ₁ ^ 2 / 16) * (N : ℝ) := by
    ring
  rwa [hexp_eq] at hbound

end GaussianRARCD

/-! ### 5. Joint intended-domain non-vacuity witness -/

private lemma maxSketchedRank_congr {r₁ r₂ : ℕ → ℕ} {k : ℕ}
    (h : ∀ j ≤ k, r₁ j = r₂ j) : maxSketchedRank r₁ k = maxSketchedRank r₂ k := by
  rw [maxSketchedRank_def, maxSketchedRank_def]
  exact Finset.sup'_congr _ rfl fun j hj ↦ h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private def witnessL {Ω : Type*} (C D : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin 1) ℝ) : ℕ → Ω → ℕ
  | 0, _ => 1
  | k + 1, ω =>
    let rHat : ℕ → ℕ := fun j ↦
      if _ : j ≤ k then sketchedHessianRank f 0 (U j (witnessL C D f U j ω) ω) else 0
    adaptiveSketchUpdate C D rHat k (witnessL C D f U k ω)
termination_by k => k

private lemma witnessL_zero {Ω : Type*} (C D : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin 1) ℝ) (ω : Ω) :
    witnessL C D f U 0 ω = 1 := by
  rw [witnessL]

private lemma witnessL_succ {Ω : Type*} (C D : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin 1) ℝ) (k : ℕ) (ω : Ω) :
    witnessL C D f U (k + 1) ω =
      adaptiveSketchUpdate C D
        (fun j ↦ sketchedHessianRank f 0 (U j (witnessL C D f U j ω) ω))
        k (witnessL C D f U k ω) := by
  rw [witnessL, adaptiveSketchUpdate_def, adaptiveSketchUpdate_def]
  let r₁ : ℕ → ℕ := fun j ↦
    if _ : j ≤ k then sketchedHessianRank f 0 (U j (witnessL C D f U j ω) ω) else 0
  let r₂ : ℕ → ℕ := fun j ↦ sketchedHessianRank f 0 (U j (witnessL C D f U j ω) ω)
  have hcongr1 : maxSketchedRank r₁ (k - 1) = maxSketchedRank r₂ (k - 1) :=
    maxSketchedRank_congr fun j hj ↦ by
      have hjk : j ≤ k := hj.trans (Nat.sub_le k 1)
      dsimp only [r₁, r₂]; split_ifs; rfl
  have hcongr2 : maxSketchedRank r₁ k = maxSketchedRank r₂ k :=
    maxSketchedRank_congr fun j hj ↦ by
      dsimp only [r₁, r₂]; split_ifs; rfl
  change (if k = 0 ∨ maxSketchedRank r₁ (k - 1) < maxSketchedRank r₁ k then
      max (Nat.ceil (C * (maxSketchedRank r₁ k : ℝ) + D)) (witnessL C D f U k ω)
    else witnessL C D f U k ω) =
    (if k = 0 ∨ maxSketchedRank r₂ (k - 1) < maxSketchedRank r₂ k then
      max (Nat.ceil (C * (maxSketchedRank r₂ k : ℝ) + D)) (witnessL C D f U k ω)
    else witnessL C D f U k ω)
  rw [hcongr1, hcongr2]

private lemma witnessL_mono {Ω : Type*} (C D : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin 1) ℝ) (k : ℕ) (ω : Ω) :
    witnessL C D f U k ω ≤ witnessL C D f U (k + 1) ω := by
  rw [witnessL_succ, adaptiveSketchUpdate_def]
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

private lemma witnessL_pos {Ω : Type*} (C D : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin 1) ℝ) (k : ℕ) (ω : Ω) :
    1 ≤ witnessL C D f U k ω := by
  induction k with
  | zero => rw [witnessL_zero]
  | succ k ih => exact ih.trans (witnessL_mono C D f U k ω)

private lemma measurable_witnessL {Ω : Type*} (C D : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : ∀ k, ℱ k ≤ ℱ (k + 1))
    (U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin 1) ℝ)
    (hU_meas : ∀ k m, Measurable[ℱ (k + 1)] (U k m)) :
    ∀ k, Measurable[ℱ k] (witnessL C D f U k) := by
  have hℱ_le_of_le : ∀ {a b : ℕ}, a ≤ b → ℱ a ≤ ℱ b := fun {a b} hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hℱ_mono _)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have : witnessL C D f U 0 = fun _ ↦ 1 := funext (witnessL_zero C D f U)
      rw [this]
      exact measurable_const
    | succ k =>
      have hrHat_meas : ∀ j ≤ k,
          Measurable[ℱ (k + 1)]
            (fun ω ↦ sketchedHessianRank f 0 (U j (witnessL C D f U j ω) ω)) := fun j hj ↦ by
        intro s _
        have hpre : (fun ω ↦ sketchedHessianRank f 0 (U j (witnessL C D f U j ω) ω)) ⁻¹' s =
            ⋃ m : ℕ, {ω | witnessL C D f U j ω = m} ∩
              (fun ω ↦ sketchedHessianRank f 0 (U j m ω)) ⁻¹' s := by
          ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ ⟨witnessL C D f U j ω, rfl, h⟩, fun ⟨_, hm, h⟩ ↦ hm ▸ h⟩
        rw [hpre]
        refine @MeasurableSet.iUnion Ω ℕ (ℱ (k + 1)) _ _ fun m ↦ ?_
        have hl_j : MeasurableSet[ℱ (k + 1)] {ω | witnessL C D f U j ω = m} :=
          hℱ_le_of_le (Nat.le_succ_of_le hj) _
            ((ih j (Nat.lt_succ_of_le hj)) (measurableSet_singleton m))
        have hconj_m : Continuous (fun S : Matrix (Fin m) (Fin 1) ℝ ↦
            S * hessianMatrix f 0 * Sᵀ) :=
          (continuous_id.matrix_mul continuous_const).matrix_mul
            (continuous_matrix fun a b ↦ continuous_apply_apply b a)
        have hrk_m : Measurable[ℱ (k + 1)] (fun ω ↦ sketchedHessianRank f 0 (U j m ω)) := by
          have heq : (fun ω ↦ sketchedHessianRank f 0 (U j m ω)) =
              fun ω ↦ (U j m ω * hessianMatrix f 0 * (U j m ω)ᵀ).rank :=
            funext fun ω ↦ sketchedHessianRank_apply f 0 (U j m ω)
          rw [heq]
          exact measurable_matrix_rank.comp (hconj_m.measurable.comp
            (@Measurable.mono _ _ (ℱ (j + 1)) (ℱ (k + 1)) _ _ _ (hU_meas j m)
              (hℱ_le_of_le (Nat.succ_le_succ hj)) le_rfl))
        exact hl_j.inter (hrk_m (MeasurableSet.of_discrete (s := s)))
      have hmax_meas : ∀ n ≤ k,
          Measurable[ℱ (k + 1)] (fun ω ↦
            maxSketchedRank
              (fun j ↦ sketchedHessianRank f 0 (U j (witnessL C D f U j ω) ω)) n) := by
        intro n
        induction n with
        | zero =>
          intro h0
          simpa only [maxSketchedRank_zero] using hrHat_meas 0 h0
        | succ n ihn =>
          intro hnk
          have heq : (fun ω ↦
              maxSketchedRank (fun j ↦ sketchedHessianRank f 0 (U j (witnessL C D f U j ω) ω))
                (n + 1)) =
              (fun p : ℕ × ℕ ↦ max p.1 p.2) ∘ fun ω ↦
                (maxSketchedRank (fun j ↦ sketchedHessianRank f 0 (U j (witnessL C D f U j ω) ω))
                  n,
                 sketchedHessianRank f 0 (U (n + 1) (witnessL C D f U (n + 1) ω) ω)) :=
            funext fun _ ↦ maxSketchedRank_succ _ n
          rw [heq]
          intro s _
          exact ((ihn (Nat.le_of_succ_le hnk)).prodMk (hrHat_meas (n + 1) hnk))
            (MeasurableSet.of_discrete (s := (fun p : ℕ × ℕ ↦ max p.1 p.2) ⁻¹' s))
      have hl_k : Measurable[ℱ (k + 1)] (witnessL C D f U k) :=
        @Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _ (ih k (Nat.lt_succ_self k))
          (hℱ_mono k) le_rfl
      have hR1 := hmax_meas (k - 1) (Nat.sub_le k 1)
      have hR2 := hmax_meas k le_rfl
      let stepFn : (ℕ × ℕ) × ℕ → ℕ := fun p ↦
        if k = 0 ∨ p.1.1 < p.1.2 then max (Nat.ceil (C * (p.1.2 : ℝ) + D)) p.2 else p.2
      have hcomp : witnessL C D f U (k + 1) = stepFn ∘ fun ω ↦
          ((maxSketchedRank (fun j ↦ sketchedHessianRank f 0 (U j (witnessL C D f U j ω) ω))
              (k - 1),
            maxSketchedRank (fun j ↦ sketchedHessianRank f 0 (U j (witnessL C D f U j ω) ω)) k),
           witnessL C D f U k ω) := by
        funext ω
        simp only [Function.comp_apply, stepFn, witnessL_succ, adaptiveSketchUpdate_def]
      rw [hcomp]
      intro s _
      exact ((hR1.prodMk hR2).prodMk hl_k) (MeasurableSet.of_discrete (s := stepFn ⁻¹' s))

/-- Joint intended-domain non-vacuity witness for `\label{thm:efficient:dimension:increase}` on the
infinite product of scaled Gaussian matrix spaces (`d = r = l₀ = 1`, `N = 40`, `f(y) = ‖y‖² / 2`),
witnessing all hypotheses and the high-probability convergence conclusion simultaneously. -/
theorem exists_nontrivial_rarcd_adaptive_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (cfg : GenericAlgConfig 1) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (ℱ : ℕ → MeasurableSpace Ω) (l : ℕ → Ω → ℕ)
      (U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin 1) ℝ)
      (sHat : ℕ → Ω → ∀ m : ℕ, EuclideanSpace ℝ (Fin m))
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (α : ℕ → Ω → ℝ),
      HasEffectiveRank f 1 ∧ ContDiff ℝ 2 f ∧ (∀ y, (0 : ℝ) ≤ f y) ∧
        TauCeti.HasLipschitzHessian 1 f ∧
        IsRARCDExecution P cfg 1 (fun m ↦ Matrix.scaledGaussianMatrixMeasure m 1)
          f ℱ l U sHat x α ∧
        (∀ ω, l 0 ω = 1) ∧
        (∀ k ω, l (k + 1) ω =
          adaptiveSketchUpdate (4 * gaussianEmbeddingConst)
            (4 * gaussianEmbeddingConst * (Real.log 16 + 1))
            (fun j ↦ sketchedHessianRank f (x j ω) (U j (l j ω) ω)) k (l k ω)) ∧
        (1 / 8 : ℝ) < (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2 ∧
        0 < iterationPrefactor cfg.c (1 / 8) (1 / 10) ∧
        1 - Real.exp (-(7 * (1 / 10 : ℝ) ^ 2 / 16) * (40 : ℝ)) ≤
          P.real {ω | ReachesCriticalityBy (firstOrderCrit f x) (1 / 2) 40 ω} := by
  let Ω : Type := ∀ p : ℕ × ℕ, Matrix (Fin p.2) (Fin 1) ℝ
  let mΩ : MeasurableSpace Ω := inferInstance
  let μFam : ∀ p : ℕ × ℕ, Measure (Matrix (Fin p.2) (Fin 1) ℝ) :=
    fun p ↦ Matrix.scaledGaussianMatrixMeasure p.2 1
  let P : Measure Ω := Measure.infinitePi μFam
  have hP : IsProbabilityMeasure P := inferInstance
  let cfg : GenericAlgConfig 1 :=
    { γ₁ := 1 / 2, c := 1, θ := 1 / 2, αMax := 1, p := 1, x₀ := 0,
      hγ₁_pos := by norm_num, hγ₁_lt_one := by norm_num, hc_pos := le_rfl,
      hθ_pos := by norm_num, hθ_lt_one := by norm_num, hαMax_pos := by norm_num, hp_pos := le_rfl }
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin 1) ℝ := fun k m ω ↦ ω (k, m)
  let ℱ : ℕ → MeasurableSpace Ω :=
    fun k ↦ ⨆ p ∈ ({p : ℕ × ℕ | p.1 < k} : Set (ℕ × ℕ)),
      MeasurableSpace.comap (fun ω : Ω ↦ ω p) inferInstance
  let C : ℝ := 4 * gaussianEmbeddingConst
  let D : ℝ := 4 * gaussianEmbeddingConst * (Real.log 16 + 1)
  let l : ℕ → Ω → ℕ := witnessL C D f U
  let α : ℕ → Ω → ℝ := fun k _ ↦
    Nat.rec cfg.α₀ (fun _ prev ↦ min cfg.αMax (cfg.γ₂ * prev)) k
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let sHat : ℕ → Ω → ∀ m : ℕ, EuclideanSpace ℝ (Fin m) := fun _ _ _ ↦ 0
  have hf_cd : ContDiff ℝ 2 f := (contDiff_norm_sq ℝ).div_const 2
  have hf_lh : TauCeti.HasLipschitzHessian 1 f :=
    TauCeti.hasLipschitzHessian_half_norm_sq.mono zero_le_one
  have hf_eff : HasEffectiveRank f 1 := by
    rw [hasEffectiveRank_iff]
    refine ⟨hasSubspaceVariation_iff.mpr ⟨le_rfl, ⊤, by simp [finrank_euclideanSpace],
      fun xT _ xPerp hperp ↦ ?_⟩, fun q hq ↦ ?_⟩
    · rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hperp; simp [hperp]
    · by_contra hlt
      obtain ⟨_, T, hTdim, hTinv⟩ := hasSubspaceVariation_iff.mp ((show q = 0 by omega) ▸ hq)
      let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
      have hTbot : T = ⊥ := (Submodule.finrank_eq_zero (S := T)).mp hTdim
      have hfeq := hTinv 0 T.zero_mem e₀ (by rw [hTbot, Submodule.bot_orthogonal_eq_top]; trivial)
      have hne : f (0 + e₀) = 1 / 2 := by simp [f, e₀, EuclideanSpace.norm_sq_eq]
      have hf0 : f 0 = 0 := by simp [f]
      linarith
  have hℱ_mono : ∀ k, ℱ k ≤ ℱ (k + 1) := fun k ↦
    iSup₂_le fun p hp ↦ le_iSup₂_of_le p (Nat.lt_succ_of_lt hp) le_rfl
  have hℱ_le : ∀ k, ℱ k ≤ mΩ := fun k ↦
    iSup₂_le fun p _ ↦ (measurable_pi_apply p).comap_le
  have hU_meas : ∀ k m, Measurable[ℱ (k + 1)] (U k m) := fun k m ↦
    measurable_iff_comap_le.mpr (le_iSup₂_of_le (k, m) (Nat.lt_succ_self k) le_rfl)
  have hcoord_indep : iIndepFun (fun (p : ℕ × ℕ) (ω : Ω) ↦ ω p) P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := μFam)
      (X := fun _ ↦ (id : _ → _)) (fun _ ↦ measurable_id)
  have hexec : IsRARCDExecution P cfg 1 (fun m ↦ Matrix.scaledGaussianMatrixMeasure m 1)
      f ℱ l U sHat x α :=
    { hκT_nonneg := zero_le_one
      hl_pos := witnessL_pos C D f U
      hl_mono := witnessL_mono C D f U
      hl_meas := measurable_witnessL C D f ℱ hℱ_mono U hU_meas
      hU_meas := hU_meas
      hsHat_meas := fun _ _ ↦ measurable_const
      hU_law := fun k m _ ↦
        ⟨(measurable_pi_apply (k, m)).aemeasurable, Measure.infinitePi_map_eval μFam (k, m)⟩
      hU_indep := fun k m _ ↦ by
        have h := indep_iSup_of_disjoint (fun p ↦ (measurable_pi_apply p).comap_le) hcoord_indep
          (Set.disjoint_singleton_right.mpr
            (show (k, m) ∉ ({p : ℕ × ℕ | p.1 < k} : Set (ℕ × ℕ)) from lt_irrefl k))
        simpa [ℱ, U] using h
      hstep := fun k ω ↦ by
        rw [isRARCFirstOrderStep_iff]
        refine ⟨le_rfl, ?_⟩
        rw [gradient_cubicRegModel hf_cd.contDiffAt, cubicRegModelGradVec_def,
          show gradient f (x k ω) = 0 from TauCeti.gradient_half_norm_sq 0]
        simp [sHat, x]
      hgen :=
        { hℱ_mono := hℱ_mono
          hℱ_le := hℱ_le
          hx_meas := fun _ ↦ measurable_const
          hα_meas := fun _ ↦ measurable_const
          hs_meas := fun k ↦ by
            have : (fun ω ↦ (U k (l k ω) ω)ᵀ.toEuclideanLin (sHat k ω (l k ω))) = fun _ ↦ 0 := by
              funext ω; simp [sHat]
            rw [this]; exact measurable_const
          hsucc_meas := fun k ↦ by
            have : {ω | IsRARCSuccessful f cfg.θ (x k ω) (U k (l k ω) ω) (sHat k ω (l k ω))} =
                Set.univ := by
              ext ω; simp [x, sHat, isRARCSuccessful_iff]
            rw [this]; exact @MeasurableSet.univ Ω (ℱ (k + 1))
          hx_zero := fun _ ↦ rfl
          hα_zero := fun _ ↦ rfl
          hx_succ := fun k ω ↦ ⟨fun _ ↦ by simp [x, sHat], fun _ ↦ rfl⟩
          hα_succ := fun k ω ↦ ⟨fun _ ↦ rfl, fun h ↦
            (h (by simp [x, sHat, isRARCSuccessful_iff])).elim⟩ } }
  have hδS : (1 / 8 : ℝ) < (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2 := by
    dsimp only [cfg]; norm_num
  have hg_pos : 0 < iterationPrefactor cfg.c (1 / 8) (1 / 10) := by
    rw [iterationPrefactor_pos_iff]; dsimp only [cfg]; norm_num
  have hconv := measureReal_rarcd_adaptive_firstOrder_convergence (P := P) (cfg := cfg)
    (κT := 1) (LH := 1) (fStar := 0) (ε := 1 / 2) (δ₁ := 1 / 10) (l₀ := 1) (r := 1) (N := 40)
    le_rfl hf_eff hf_cd (fun y ↦ by dsimp [f]; positivity) hf_lh one_pos (by norm_num)
    hexec (witnessL_zero C D f U) (fun k ω ↦ witnessL_succ C D f U k ω) hδS (by norm_num)
    hg_pos (by
      dsimp only
      have hτ : tauAlpha cfg (rarcAlphaLow cfg.θ 1) = 1 := by
        rw [tauAlpha_def, rarcAlphaLow_def]
        have hmin : min (2 * (1 - cfg.θ) / 1 / cfg.α₀) (1 / cfg.γ₂) = 1 / 2 := by
          simp [cfg, GenericAlgConfig.α₀_def, GenericAlgConfig.γ₂_def]; norm_num
        rw [hmin, show cfg.γ₁ = (1 / 2 : ℝ) from rfl,
          div_self (ne_of_lt (Real.log_neg (by norm_num) (by norm_num)))]; norm_num
      rw [show f cfg.x₀ - 0 = 0 by simp [f, cfg], zero_div, zero_add, hτ, iterationPrefactor_def]
      dsimp only [cfg]; norm_num)
  exact ⟨Ω, mΩ, P, hP, cfg, f, ℱ, l, U, sHat, x, α, hf_eff, hf_cd,
    fun y ↦ by dsimp [f]; positivity, hf_lh, hexec, witnessL_zero C D f U,
    fun k ω ↦ witnessL_succ C D f U k ω, hδS, hg_pos, hconv⟩

end Papers.arxiv_2501_09734
