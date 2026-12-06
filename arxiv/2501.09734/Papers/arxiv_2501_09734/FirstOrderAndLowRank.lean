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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.HasLawExists

/-!
# First-Order Convergence of R-ARC and Low-Rank Specialization (`arXiv:2501.09734v1`, §§4.2–4.4)

This module formalizes Sections 4.2–4.4 of `arXiv:2501.09734v1`, proving that fixed-dimension
R-ARC with scaled Gaussian sketches satisfies Assumption 2.1
and achieves the optimal `O(ε^{-3/2})` high-probability iteration complexity to approximate
first-order critical points (`‖∇f(x_{k+1})‖₂ ≤ ε`), together with its specialization to low-rank
functions, a counterexample to the printed `N` lower bound, and a joint intended-domain
non-vacuity witness, all under standard Lean axioms.

## Main declarations

* Augmented matrix rank bound: `gradHessAugMatrix_rank_le`.
* Assumption 2.1:
  `IsRARCExecution.satisfiesTrueProbAssumption_firstOrder`.
* First-order complexity:
  `measureReal_rarc_firstOrder_convergence`,
  `measureReal_rarc_lowRank_firstOrder_convergence`.
* Counterexample to the printed `N` lower bound in `\label{thm:CBGN_subspace_first}` and
  `\label{cor:low_rank_first_convergence}`: `exists_counterexample_firstOrder_printed_N_bound`.
* Joint intended-domain non-vacuity witness: `exists_nontrivial_rarc_firstOrder_witness`.

## Source correspondence

* `main.tex` (`arXiv:2501.09734v1`):
  `\label{lem:arbitatratyDeltaS}` (`main.tex:582-601`),
  `\label{thm:CBGN_subspace_first}` (`main.tex:695-726`),
  `\label{cor:low_rank_first_convergence}` (`main.tex:777-811`).

## Formalization Notes

* In `\label{thm:CBGN_subspace_first}` (`main.tex:718`) and
  `\label{cor:low_rank_first_convergence}` (`main.tex:800`), the additive term inside the `N`
  lower bound is printed as `(4 C_l (\log 16 + r + 1)) / (1 + c)` instead of
  `\tau_\alpha / (1 + c)` from `\label{thm2}`. `exists_counterexample_firstOrder_printed_N_bound`
  refutes the printed bound for every `C_l > 0`, while the convergence theorems below state the
  repaired bound with `tauAlpha cfg (rarcAlphaLow cfg.θ LH) / (1 + cfg.c)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_09734

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### 1. Rank bound on the augmented gradient-Hessian matrix -/

/-- Augmenting the Hessian matrix `∇²f(x)` with the gradient column `∇f(x)` increases matrix
rank by at most `1`: `rank(gradHessAugMatrix f x) ≤ rank(hessianMatrix f x) + 1`. -/
theorem gradHessAugMatrix_rank_le {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (gradHessAugMatrix f x).rank ≤ (hessianMatrix f x).rank + 1 := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
  set G : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {gradient f x}
  set R : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.range (hessianMatrix f x).toEuclideanLin
  have hsub : LinearMap.range (gradHessAugMatrix f x).toEuclideanLin ≤ G ⊔ R := by
    rintro _ ⟨z, rfl⟩
    let zTail : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ z.ofLp j.succ
    have hsplit : (gradHessAugMatrix f x).toEuclideanLin z =
        z.ofLp 0 • gradient f x + (hessianMatrix f x).toEuclideanLin zTail := by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
        gradHessAugMatrix_zero, gradHessAugMatrix_succ, zTail]
      ring
    rw [hsplit]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem G _ (Submodule.subset_span (Set.mem_singleton _))) ⟨zTail, rfl⟩
  have hG : Module.finrank ℝ G ≤ 1 := by
    by_cases hg : gradient f x = 0
    · have hbot : G = ⊥ := by simp [G, hg]
      rw [hbot, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton hg]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq G R
  have hmono := Submodule.finrank_mono hsub
  omega

/-! ### 2. Measurability and Assumption 2.1 -/

private def firstOrderTrueSet {l d : ℕ} (εS₂ sMax : ℝ) :
    Set (Matrix (Fin d) (Fin (d + 1)) ℝ × Matrix (Fin l) (Fin d) ℝ) :=
  {p | (∀ z : EuclideanSpace ℝ (Fin (d + 1)),
      (1 - εS₂) * ‖p.1.toEuclideanLin z‖ ^ 2 ≤ ‖(p.2 * p.1).toEuclideanLin z‖ ^ 2) ∧
    ‖p.2‖ ≤ sMax}

private lemma continuous_norm_sq_toEuclideanLin {m n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ ‖A.toEuclideanLin z‖ ^ 2) := by
  have hsum : (fun A : Matrix (Fin m) (Fin n) ℝ ↦ ‖A.toEuclideanLin z‖ ^ 2) =
      fun A ↦ ∑ i : Fin m, (∑ j : Fin n, A i j * z.ofLp j) ^ 2 := by
    funext A
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs, sq_abs]
  rw [hsum]
  fun_prop

private lemma measurableSet_firstOrderTrueSet {l d : ℕ} (εS₂ sMax : ℝ) :
    MeasurableSet (firstOrderTrueSet (l := l) (d := d) εS₂ sMax) := by
  have h1 : IsClosed {p : Matrix (Fin d) (Fin (d + 1)) ℝ × Matrix (Fin l) (Fin d) ℝ |
      ∀ z : EuclideanSpace ℝ (Fin (d + 1)),
        (1 - εS₂) * ‖p.1.toEuclideanLin z‖ ^ 2 ≤ ‖(p.2 * p.1).toEuclideanLin z‖ ^ 2} := by
    rw [show {p : Matrix (Fin d) (Fin (d + 1)) ℝ × Matrix (Fin l) (Fin d) ℝ |
        ∀ z : EuclideanSpace ℝ (Fin (d + 1)),
          (1 - εS₂) * ‖p.1.toEuclideanLin z‖ ^ 2 ≤ ‖(p.2 * p.1).toEuclideanLin z‖ ^ 2} =
        ⋂ z : EuclideanSpace ℝ (Fin (d + 1)),
          {p | (1 - εS₂) * ‖p.1.toEuclideanLin z‖ ^ 2 ≤ ‖(p.2 * p.1).toEuclideanLin z‖ ^ 2} by
      ext; simp]
    refine isClosed_iInter fun z ↦ isClosed_le ?_ ?_
    · exact continuous_const.mul ((continuous_norm_sq_toEuclideanLin z).comp continuous_fst)
    · exact (continuous_norm_sq_toEuclideanLin z).comp (continuous_snd.matrix_mul continuous_fst)
  have h2 : IsClosed {p : Matrix (Fin d) (Fin (d + 1)) ℝ × Matrix (Fin l) (Fin d) ℝ |
      ‖p.2‖ ≤ sMax} :=
    isClosed_le (continuous_norm.comp continuous_snd) continuous_const
  exact (h1.inter h2).measurableSet

private lemma continuous_gradHessAugMatrix {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (gradHessAugMatrix f) := by
  have hgrad : ContDiff ℝ 1 (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hf.fderiv_right (by norm_num))
  have hhess : Continuous (TauCeti.hessianOperator f) := by
    have heq : TauCeti.hessianOperator f = fderiv ℝ (gradient f) :=
      funext fun x ↦ (TauCeti.fderiv_gradient f x).symm
    exact heq ▸ hgrad.continuous_fderiv one_ne_zero
  have hhessMat : Continuous (hessianMatrix f) := by
    have hlin : Continuous (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm :=
      LinearMap.continuous_of_finiteDimensional
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearMap
    have hcomp : hessianMatrix f =
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm ∘ TauCeti.hessianOperator f :=
      funext fun x ↦ hessianMatrix_def f x
    rw [hcomp]
    exact hlin.comp hhess
  refine continuous_matrix fun i j ↦ ?_
  refine Fin.cases ?_ (fun j' ↦ ?_) j
  · have hcol0 : (fun x ↦ gradHessAugMatrix f x i 0) = fun x ↦ (gradient f x).ofLp i :=
      funext fun x ↦ gradHessAugMatrix_zero f x i
    rw [hcol0]
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hgrad.continuous
  · have hcol : (fun x ↦ gradHessAugMatrix f x i j'.succ) = fun x ↦ hessianMatrix f x i j' :=
      funext fun x ↦ gradHessAugMatrix_succ f x i j'
    rw [hcol]
    exact (continuous_apply_apply i j').comp hhessMat

private lemma ae_le_condExp_indicator_of_indep {Ω X Y : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {ξ : Ω → X} {η : Ω → Y} {μ : Measure Y}
    [IsProbabilityMeasure μ] (hξ : Measurable[m] ξ) (hη_meas : Measurable[mΩ] η)
    (hη_law : HasLaw η μ P) (hindep : Indep m (MeasurableSpace.comap η inferInstance) P)
    {G : Set (X × Y)} (hG : MeasurableSet G) {c : ℝ}
    (hslice : ∀ ω, c ≤ μ.real {y | (ξ ω, y) ∈ G}) :
    ∀ᵐ ω ∂P, c ≤ P[Set.indicator {ω | (ξ ω, η ω) ∈ G} (fun _ ↦ (1 : ℝ)) | m] ω := by
  classical
  set B : Set Ω := {ω | (ξ ω, η ω) ∈ G}
  have hB_meas : MeasurableSet[mΩ] B :=
    hG.preimage ((@Measurable.mono _ _ m mΩ _ _ _ hξ hm le_rfl).prodMk hη_meas)
  have hind_int : Integrable (B.indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hB_meas
  suffices (fun _ ↦ c) ≤ᵐ[P.trim hm] P[B.indicator (fun _ ↦ (1 : ℝ)) | m] by
    exact ae_le_of_ae_le_trim this
  refine ae_le_of_forall_setIntegral_le
    ((integrable_const c).trim hm stronglyMeasurable_const)
    (integrable_condExp.trim hm stronglyMeasurable_condExp) fun A hA _ ↦ ?_
  rw [← setIntegral_trim hm stronglyMeasurable_const hA,
    ← setIntegral_trim hm stronglyMeasurable_condExp hA, setIntegral_condExp hm hind_int hA,
    setIntegral_const, smul_eq_mul, mul_comm, setIntegral_indicator hB_meas, setIntegral_const,
    smul_eq_mul, mul_one]
  by_cases hc : c ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc measureReal_nonneg).trans measureReal_nonneg
  · push Not at hc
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
    have hpre : A ∩ B = (fun ω ↦ (φ ω, η ω)) ⁻¹' E := by ext ω; simp [E, φ, B]
    have henn : ENNReal.ofReal c * P A ≤ P (A ∩ B) := by
      rw [hpre, ← Measure.map_apply (hφ.prodMk hη_meas) hE_meas, hmap, Measure.prod_apply hE_meas,
        @lintegral_map _ _ mΩ _ P _ _ (measurable_measure_prodMk_left hE_meas) hφ,
        ← lintegral_indicator_const (hm A hA)]
      refine lintegral_mono fun ω ↦ ?_
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω,
          show Prod.mk (φ ω) ⁻¹' E = {y | (ξ ω, y) ∈ G} by ext y; simp [E, φ, hω],
          ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal (hslice ω)
      · rw [Set.indicator_of_notMem hω]; exact bot_le
    have hto := ENNReal.toReal_mono (measure_ne_top P _) henn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at hto
    simpa [measureReal_def] using hto

/-- **Assumption 2.1 for first-order true iterations:**
if `1 ≤ l`, `f` is `C²`, `rank(∇²f(x_k)) ≤ r` for all `k, ω`, `εS₂ ∈ (0, 1)`, `0 < δS₂`, and
`δS₂ + exp (-l * εS₂² / gaussianEmbeddingConst + r + 1) < 1`, then fixed-dimension R-ARC with
scaled Gaussian sketches satisfies `SatisfiesTrueProbAssumption` with failure probability
`δS₂ + exp (-l * εS₂² / gaussianEmbeddingConst + r + 1)` and
`sMax = 1 + √(d / l) + √(2 * log (1 / δS₂) / l)`. -/
theorem IsRARCExecution.satisfiesTrueProbAssumption_firstOrder
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {l d r : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {cfg : GenericAlgConfig d}
    {κT εS₂ δS₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {ℱ : ℕ → MeasurableSpace Ω} {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ}
    {sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    (hl : 1 ≤ l) (hf : ContDiff ℝ 2 f)
    (hrank : ∀ k ω, (hessianMatrix f (x k ω)).rank ≤ r)
    (hε0 : 0 < εS₂) (hε1 : εS₂ < 1) (hδS₂0 : 0 < δS₂)
    (hδ_lt : δS₂ + Real.exp (-(l : ℝ) * εS₂ ^ 2 / gaussianEmbeddingConst + (r : ℝ) + 1) < 1)
    (hexec : IsRARCExecution P cfg κT (Matrix.scaledGaussianMatrixMeasure l d) f ℱ S sHat x α) :
    SatisfiesTrueProbAssumption P ℱ
      (fun k ω ↦ IsFirstOrderTrueIter f (x k ω) (S k ω) εS₂
        (1 + Real.sqrt ((d : ℝ) / (l : ℝ)) +
          Real.sqrt (2 * Real.log (1 / δS₂) / (l : ℝ))))
      (δS₂ + Real.exp (-(l : ℝ) * εS₂ ^ 2 / gaussianEmbeddingConst + (r : ℝ) + 1)) := by
  set sMax : ℝ := 1 + Real.sqrt ((d : ℝ) / (l : ℝ)) +
    Real.sqrt (2 * Real.log (1 / δS₂) / (l : ℝ))
  set δS₃ : ℝ := Real.exp (-(l : ℝ) * εS₂ ^ 2 / gaussianEmbeddingConst + (r : ℝ) + 1)
  set δS : ℝ := δS₂ + δS₃
  have hδS_pos : 0 < δS := add_pos hδS₂0 (Real.exp_pos _)
  have hG_meas := measurableSet_firstOrderTrueSet (l := l) (d := d) εS₂ sMax
  have hM_cont := continuous_gradHessAugMatrix hf
  have hslice : ∀ k ω, 1 - δS ≤ (Matrix.scaledGaussianMatrixMeasure l d).real
      {A | (gradHessAugMatrix f (x k ω), A) ∈ firstOrderTrueSet εS₂ sMax} := fun k ω ↦ by
    set μ := Matrix.scaledGaussianMatrixMeasure l d
    set M := gradHessAugMatrix f (x k ω)
    have hS_id : IsScaledGaussianLaw (id : Matrix (Fin l) (Fin d) ℝ → Matrix (Fin l) (Fin d) ℝ)
        μ := isScaledGaussianLaw_iff.mpr ⟨hl, ⟨aemeasurable_id, Measure.map_id⟩⟩
    have hMrank : M.rank ≤ r + 1 :=
      (gradHessAugMatrix_rank_le f (x k ω)).trans (Nat.add_le_add_right (hrank k ω) 1)
    let E₁ : Set (Matrix (Fin l) (Fin d) ℝ) := {A | ∀ z : EuclideanSpace ℝ (Fin (d + 1)),
      (1 - εS₂) * ‖M.toEuclideanLin z‖ ^ 2 ≤ ‖(A * M).toEuclideanLin z‖ ^ 2}
    let E₂ : Set (Matrix (Fin l) (Fin d) ℝ) := {A | ‖A‖ ≤ sMax}
    have hE₁ : 1 - δS₃ ≤ μ.real E₁ :=
      measureReal_scaledGaussian_oneSided_embedding hS_id hε0 hε1 M hMrank
    have hE₂ : 1 - δS₂ ≤ μ.real E₂ := measureReal_opNorm_scaledGaussian_le hS_id hδS₂0
    have hE₂_meas : MeasurableSet E₂ :=
      measurableSet_le continuous_norm.measurable measurable_const
    have hadd := measureReal_union_add_inter (μ := μ) (s := E₁) hE₂_meas
    have hle1 : μ.real (E₁ ∪ E₂) ≤ 1 := by
      calc μ.real (E₁ ∪ E₂) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp
    have hinter : E₁ ∩ E₂ = {A | (M, A) ∈ firstOrderTrueSet εS₂ sMax} := rfl
    rw [← hinter]
    dsimp only [δS]
    linarith
  rw [satisfiesTrueProbAssumption_iff]
  refine ⟨hδS_pos, hδ_lt, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hset_eq : {ω | IsFirstOrderTrueIter f (x k ω) (S k ω) εS₂ sMax} =
        (fun ω ↦ (gradHessAugMatrix f (x k ω), S k ω)) ⁻¹' firstOrderTrueSet εS₂ sMax := by
      ext ω; exact isFirstOrderTrueIter_iff
    rw [hset_eq]
    exact hG_meas.preimage
      ((@Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _
        (hM_cont.measurable.comp (hexec.hgen.hx_meas k))
        (hexec.hgen.hℱ_mono k) le_rfl).prodMk (hexec.hS_meas k))
  · have hind_eq : trueIndicator
        (fun k ω ↦ IsFirstOrderTrueIter f (x k ω) (S k ω) εS₂ sMax) k =
        Set.indicator {ω | (gradHessAugMatrix f (x k ω), S k ω) ∈ firstOrderTrueSet εS₂ sMax}
          (fun _ ↦ (1 : ℝ)) := by
      funext ω
      by_cases h : IsFirstOrderTrueIter f (x k ω) (S k ω) εS₂ sMax
      · rw [trueIndicator_of_true h, Set.indicator_of_mem (isFirstOrderTrueIter_iff.mp h)]
      · rw [trueIndicator_of_false h, Set.indicator_of_notMem
          (mt isFirstOrderTrueIter_iff.mpr h)]
    rw [hind_eq]
    exact ae_le_condExp_indicator_of_indep (hexec.hgen.hℱ_le k)
      (hM_cont.measurable.comp (hexec.hgen.hx_meas k))
      (@Measurable.mono _ _ (ℱ (k + 1)) mΩ _ _ _ (hexec.hS_meas k)
        (hexec.hgen.hℱ_le (k + 1)) le_rfl)
      (hexec.hS_law k) (hexec.hS_indep k) hG_meas (hslice k)

/-! ### 3. First-order complexity (`\label{thm:CBGN_subspace_first}` and low-rank corollary) -/

private lemma satisfiesTrueProbAssumption_mono {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {isTrue₁ isTrue₂ : ℕ → Ω → Prop} {δ₁ δ₂ : ℝ}
    (hℱ_le : ∀ k, ℱ k ≤ mΩ) (hAA2 : SatisfiesTrueProbAssumption P ℱ isTrue₁ δ₁)
    (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 1) (hδ_le : δ₁ ≤ δ₂)
    (himp : ∀ k ω, isTrue₁ k ω → isTrue₂ k ω)
    (hmeas₂ : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | isTrue₂ k ω}) :
    SatisfiesTrueProbAssumption P ℱ isTrue₂ δ₂ := by
  rw [satisfiesTrueProbAssumption_iff] at hAA2 ⊢
  refine ⟨hδ₂_pos, hδ₂_lt, hmeas₂, fun k ↦ ?_⟩
  have hind_eq : ∀ (p : ℕ → Ω → Prop), trueIndicator p k =
      Set.indicator {ω | p k ω} (fun _ ↦ (1 : ℝ)) := fun p ↦ by
    funext ω
    by_cases h : p k ω
    · rw [trueIndicator_of_true h, Set.indicator_of_mem h]
    · rw [trueIndicator_of_false h, Set.indicator_of_notMem h]
  have hint₁ : Integrable (trueIndicator isTrue₁ k) P := by
    rw [hind_eq]
    exact (integrable_const (1 : ℝ)).indicator (hℱ_le (k + 1) _ (hAA2.2.2.1 k))
  have hint₂ : Integrable (trueIndicator isTrue₂ k) P := by
    rw [hind_eq]
    exact (integrable_const (1 : ℝ)).indicator (hℱ_le (k + 1) _ (hmeas₂ k))
  have hle : trueIndicator isTrue₁ k ≤ᵐ[P] trueIndicator isTrue₂ k :=
    Filter.Eventually.of_forall fun ω ↦ by
      by_cases h1 : isTrue₁ k ω
      · rw [trueIndicator_of_true h1, trueIndicator_of_true (himp k ω h1)]
      · rw [trueIndicator_of_false h1]
        by_cases h2 : isTrue₂ k ω
        · rw [trueIndicator_of_true h2]; exact zero_le_one
        · rw [trueIndicator_of_false h2]
  have hmono := condExp_mono hint₁ hint₂ hle (m := ℱ k)
  filter_upwards [hAA2.2.2.2 k, hmono] with ω hω1 hωm
  linarith

section FirstOrderConvergence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {l d r N : ℕ}
  {P : Measure Ω} {cfg : GenericAlgConfig d}
  {κT LH fStar ε δ₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {ℱ : ℕ → MeasurableSpace Ω} {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ}
  {sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l)}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}

/-- **First-order high-probability iteration complexity of R-ARC
(`\label{thm:CBGN_subspace_first}`, with repaired `τ_α / (1 + c)` term):** for scaled Gaussian
sketches with `4 * gaussianEmbeddingConst * (Real.log 16 + r + 1) ≤ l`, `C²` objective `f`
bounded below by `fStar` with `LH`-Lipschitz Hessian and `rank(∇²f(x_k)) ≤ r`, and
`δS = 1 / 8 < c / (c + 1)²`, once
`N ≥ g(1/8, δ₁) * ((f(x₀) - f*) / h(ε, α₀ γ₁^{c + τ_α}) + τ_α / (1 + c))`, R-ARC reaches
`‖∇f(x_{k+1})‖ ≤ ε` for some `k ≤ N` with probability at least `1 - exp (-(7 δ₁² / 16) N)`. -/
theorem measureReal_rarc_firstOrder_convergence [IsProbabilityMeasure P]
    (hl : 1 ≤ l)
    (hl_ge : 4 * gaussianEmbeddingConst * (Real.log 16 + (r : ℝ) + 1) ≤ (l : ℝ))
    (hf : ContDiff ℝ 2 f) (hfStar : ∀ y, fStar ≤ f y)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH)
    (hrank : ∀ k ω, (hessianMatrix f (x k ω)).rank ≤ r)
    (hε : 0 < ε)
    (hexec : IsRARCExecution P cfg κT (Matrix.scaledGaussianMatrixMeasure l d) f ℱ S sHat x α)
    (hδS : (1 / 8 : ℝ) < (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2)
    (hδ₁ : 0 < δ₁)
    (hg_pos : 0 < iterationPrefactor cfg.c (1 / 8) δ₁)
    (hN :
      let sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) /
        Real.sqrt (4 * gaussianEmbeddingConst * (Real.log 16 + (r : ℝ) + 1))
      let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
      iterationPrefactor cfg.c (1 / 8) δ₁ *
        ((f cfg.x₀ - fStar) /
          firstOrderDecreaseFn cfg.θ cfg.αMax LH (1 / 2) sMax κT ε
            (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) +
          (τ : ℝ) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    1 - Real.exp (-(7 * δ₁ ^ 2 / 16) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (firstOrderCrit f x) ε N ω} := by
  set L₀ : ℝ := 4 * gaussianEmbeddingConst * (Real.log 16 + (r : ℝ) + 1)
  set sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt L₀
  set sMax_l : ℝ := 1 + Real.sqrt ((d : ℝ) / (l : ℝ)) +
    Real.sqrt (2 * Real.log (1 / (1 / 16 : ℝ)) / (l : ℝ))
  set δS₃ : ℝ := Real.exp (-(l : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianEmbeddingConst + (r : ℝ) + 1)
  have hlog16_pos : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
  have hL₀_pos : 0 < L₀ := by
    have hC := gaussianEmbeddingConst_pos
    dsimp only [L₀]; positivity
  have hδS₃_le : δS₃ ≤ 1 / 16 := by
    have hC := gaussianEmbeddingConst_pos
    have harg : -(l : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianEmbeddingConst + (r : ℝ) + 1 ≤
        -Real.log 16 := by
      have hdiv : Real.log 16 + (r : ℝ) + 1 ≤ (l : ℝ) / (4 * gaussianEmbeddingConst) :=
        (le_div_iff₀ (by positivity)).mpr (by dsimp only [L₀] at hl_ge; linarith)
      have heq : -(l : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianEmbeddingConst =
          -((l : ℝ) / (4 * gaussianEmbeddingConst)) := by ring
      linarith
    calc δS₃ ≤ Real.exp (-Real.log 16) := Real.exp_le_exp.mpr harg
      _ = (Real.exp (Real.log 16))⁻¹ := Real.exp_neg _
      _ = 1 / 16 := by rw [Real.exp_log (by norm_num), one_div]
  have hsMax_le : sMax_l ≤ sMax := by
    have hlog_nn : 0 ≤ 2 * Real.log (16 : ℝ) := by linarith
    have hsMax_l_eq : sMax_l = 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) /
        Real.sqrt (l : ℝ) := by
      dsimp only [sMax_l]
      rw [show (1 / (1 / 16 : ℝ)) = 16 by norm_num, Real.sqrt_div (Nat.cast_nonneg d),
        Real.sqrt_div hlog_nn]
      ring
    rw [hsMax_l_eq]
    dsimp only [sMax]
    have hsqrt_le : Real.sqrt L₀ ≤ Real.sqrt (l : ℝ) := Real.sqrt_le_sqrt hl_ge
    have hdiv_le := div_le_div_of_nonneg_left
      (add_nonneg (Real.sqrt_nonneg (d : ℝ)) (Real.sqrt_nonneg (2 * Real.log 16)))
      (Real.sqrt_pos.mpr hL₀_pos) hsqrt_le
    linarith
  have hδS₃_le' : Real.exp (-(l : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianEmbeddingConst + (r : ℝ) + 1) ≤
      1 / 16 := hδS₃_le
  have hAA2_raw := hexec.satisfiesTrueProbAssumption_firstOrder hl hf hrank
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 16) (by linarith)
  have hmeas_sMax : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | IsFirstOrderTrueIter f (x k ω) (S k ω) (1 / 2) sMax} := fun k ↦ by
    have hset_eq : {ω | IsFirstOrderTrueIter f (x k ω) (S k ω) (1 / 2) sMax} =
        (fun ω ↦ (gradHessAugMatrix f (x k ω), S k ω)) ⁻¹' firstOrderTrueSet (1 / 2) sMax := by
      ext ω; exact isFirstOrderTrueIter_iff
    rw [hset_eq]
    exact (measurableSet_firstOrderTrueSet (1 / 2) sMax).preimage
      ((@Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _
        ((continuous_gradHessAugMatrix hf).measurable.comp (hexec.hgen.hx_meas k))
        (hexec.hgen.hℱ_mono k) le_rfl).prodMk (hexec.hS_meas k))
  have hAA2 : SatisfiesTrueProbAssumption P ℱ
      (fun k ω ↦ IsFirstOrderTrueIter f (x k ω) (S k ω) (1 / 2) sMax) (1 / 8) :=
    satisfiesTrueProbAssumption_mono hexec.hgen.hℱ_le hAA2_raw (by norm_num)
      ((δS_lt_one_fourth_of_lt_div_add_one_sq cfg.hc_pos hδS).trans (by norm_num))
      (by linarith)
      (fun k ω h ↦ by
        rw [isFirstOrderTrueIter_iff] at h ⊢
        exact ⟨h.1, h.2.trans hsMax_le⟩)
      hmeas_sMax
  have hsMax_pos : 0 < sMax := by dsimp only [sMax]; positivity
  have hconv := measureReal_reachesCriticalityBy_generic hexec.hgen hfStar hε hAA2
    (hexec.satisfiesSuccessBelowThreshold (firstOrderCrit f x)
      (fun k ω ↦ IsFirstOrderTrueIter f (x k ω) (S k ω) (1 / 2) sMax) hLH hLH_pos)
    (hexec.satisfiesModelDecrease_firstOrder hf hLH hLH_pos hε.le (by norm_num) hsMax_pos)
    hexec.satisfiesMonotoneObjective hδ₁ hg_pos hN
  have hexp_eq : -(δ₁ ^ 2 / 2) * (1 - (1 / 8 : ℝ)) * (N : ℝ) = -(7 * δ₁ ^ 2 / 16) * (N : ℝ) := by
    ring
  rwa [hexp_eq] at hconv

/-- **Low-rank specialization of `\label{thm:CBGN_subspace_first}`
(`cor:low_rank_first_convergence`, `main.tex:777-811`):** if `f` has effective rank `r`, then
`rank(∇²f(x)) ≤ r` everywhere by `hessianMatrix_rank_le_of_hasEffectiveRank`, yielding the same
high-probability `O(ε^{-3/2})` first-order complexity bound with sketch dimension scaling in
`r`. -/
theorem measureReal_rarc_lowRank_firstOrder_convergence [IsProbabilityMeasure P]
    (hl : 1 ≤ l)
    (hl_ge : 4 * gaussianEmbeddingConst * (Real.log 16 + (r : ℝ) + 1) ≤ (l : ℝ))
    (heff : HasEffectiveRank f r)
    (hf : ContDiff ℝ 2 f) (hfStar : ∀ y, fStar ≤ f y)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH)
    (hε : 0 < ε)
    (hexec : IsRARCExecution P cfg κT (Matrix.scaledGaussianMatrixMeasure l d) f ℱ S sHat x α)
    (hδS : (1 / 8 : ℝ) < (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2)
    (hδ₁ : 0 < δ₁)
    (hg_pos : 0 < iterationPrefactor cfg.c (1 / 8) δ₁)
    (hN :
      let sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) /
        Real.sqrt (4 * gaussianEmbeddingConst * (Real.log 16 + (r : ℝ) + 1))
      let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
      iterationPrefactor cfg.c (1 / 8) δ₁ *
        ((f cfg.x₀ - fStar) /
          firstOrderDecreaseFn cfg.θ cfg.αMax LH (1 / 2) sMax κT ε
            (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) +
          (τ : ℝ) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    1 - Real.exp (-(7 * δ₁ ^ 2 / 16) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (firstOrderCrit f x) ε N ω} :=
  measureReal_rarc_firstOrder_convergence hl hl_ge hf hfStar hLH hLH_pos
    (fun k ω ↦ hessianMatrix_rank_le_of_hasEffectiveRank heff hf (x k ω))
    hε hexec hδS hδ₁ hg_pos hN

end FirstOrderConvergence

/-! ### 4. Counterexample to the printed `N` lower bound (`main.tex:718, 800`) -/

private def sinObj : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun y ↦ -Real.sin (2 * y.ofLp 0)

private lemma contDiff_sinObj : ContDiff ℝ 2 sinObj := by
  let coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcoord : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) := coord0.contDiff
  exact (Real.contDiff_sin.comp (contDiff_const.mul hcoord)).neg

private lemma hasGradientAt_sinObj (y : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt sinObj (WithLp.toLp 2 fun _ : Fin 1 ↦ -2 * Real.cos (2 * y.ofLp 0)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (y.ofLp 0) := by
    simpa using (hasDerivAt_id (y.ofLp 0)).const_mul 2
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.sin (2 * t)) (-2 * Real.cos (2 * y.ofLp 0))
      (y.ofLp 0) := by
    refine (((Real.hasDerivAt_sin (2 * y.ofLp 0)).comp (y.ofLp 0) hmul).neg).congr_deriv ?_
    ring
  have hcomp : HasFDerivAt ((fun t : ℝ ↦ -Real.sin (2 * t)) ∘ coord0)
      ((-2 * Real.cos (2 * y.ofLp 0)) • coord0) y :=
    h1.comp_hasFDerivAt y coord0.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp [coord0, PiLp.inner_apply]
  ring

private lemma gradient_sinObj (y : EuclideanSpace ℝ (Fin 1)) :
    gradient sinObj y = WithLp.toLp 2 fun _ : Fin 1 ↦ -2 * Real.cos (2 * y.ofLp 0) :=
  (hasGradientAt_sinObj y).gradient

private lemma hasFDerivAt_gradient_sinObj (y : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (gradient sinObj)
      ((4 * Real.sin (2 * y.ofLp 0)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y := by
  let coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (y.ofLp 0) := by
    simpa using (hasDerivAt_id (y.ofLp 0)).const_mul 2
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * Real.cos (2 * t)) (4 * Real.sin (2 * y.ofLp 0))
      (y.ofLp 0) := by
    refine (((Real.hasDerivAt_cos (2 * y.ofLp 0)).comp (y.ofLp 0) hmul).const_mul
      (-2)).congr_deriv ?_
    ring
  have hcomp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦
      (((fun t : ℝ ↦ -2 * Real.cos (2 * t)) ∘ coord0) u) • e₀)
      (((4 * Real.sin (2 * y.ofLp 0)) • coord0).smulRight e₀) y :=
    (h1.comp_hasFDerivAt y coord0.hasFDerivAt).smul_const e₀
  have hfun : (fun u : EuclideanSpace ℝ (Fin 1) ↦
      (((fun t : ℝ ↦ -2 * Real.cos (2 * t)) ∘ coord0) u) • e₀) = gradient sinObj := by
    funext u
    rw [gradient_sinObj]
    apply WithLp.ofLp_injective 2
    ext i
    simp [coord0, e₀]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v i
  fin_cases i
  simp [coord0, e₀]

private lemma hessianOperator_sinObj (y : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.hessianOperator sinObj y =
      (4 * Real.sin (2 * y.ofLp 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [← TauCeti.fderiv_gradient, (hasFDerivAt_gradient_sinObj y).fderiv]

private lemma hessianMatrix_sinObj (y : EuclideanSpace ℝ (Fin 1)) :
    hessianMatrix sinObj y = Matrix.of fun _ _ ↦ 4 * Real.sin (2 * y.ofLp 0) := by
  apply (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (hessianMatrix sinObj y) =
    Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (Matrix.of fun _ _ ↦ 4 * Real.sin (2 * y.ofLp 0))
  rw [toEuclideanCLM_hessianMatrix, hessianOperator_sinObj]
  ext v i
  fin_cases i
  simp [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]

private lemma hasLipschitzHessian_sinObj : TauCeti.HasLipschitzHessian 8 sinObj := by
  rw [TauCeti.hasLipschitzHessian_iff]
  refine ⟨by norm_num, contDiff_sinObj.differentiable two_ne_zero,
    fun y ↦ (hasFDerivAt_gradient_sinObj y).differentiableAt, fun x y ↦ ?_⟩
  rw [hessianOperator_sinObj, hessianOperator_sinObj, ← sub_smul]
  have h1 : ‖(4 * Real.sin (2 * x.ofLp 0) - 4 * Real.sin (2 * y.ofLp 0)) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ ≤
      |4 * Real.sin (2 * x.ofLp 0) - 4 * Real.sin (2 * y.ofLp 0)| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (abs_nonneg _)).trans_eq
      (mul_one _)
  have h2 : |Real.sin (2 * x.ofLp 0) - Real.sin (2 * y.ofLp 0)| ≤ |2 * x.ofLp 0 - 2 * y.ofLp 0| :=
    by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (2 * x.ofLp 0) (2 * y.ofLp 0)
  have h3 : |x.ofLp 0 - y.ofLp 0| = ‖x - y‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have h4 : |4 * Real.sin (2 * x.ofLp 0) - 4 * Real.sin (2 * y.ofLp 0)| =
      4 * |Real.sin (2 * x.ofLp 0) - Real.sin (2 * y.ofLp 0)| := by
    rw [show 4 * Real.sin (2 * x.ofLp 0) - 4 * Real.sin (2 * y.ofLp 0) =
      4 * (Real.sin (2 * x.ofLp 0) - Real.sin (2 * y.ofLp 0)) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h5 : |2 * x.ofLp 0 - 2 * y.ofLp 0| = 2 * |x.ofLp 0 - y.ofLp 0| := by
    rw [show 2 * x.ofLp 0 - 2 * y.ofLp 0 = 2 * (x.ofLp 0 - y.ofLp 0) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma hasEffectiveRank_sinObj : HasEffectiveRank sinObj 1 := by
  rw [hasEffectiveRank_iff]
  refine ⟨hasSubspaceVariation_iff.mpr ⟨le_rfl, ⊤, by simp [finrank_euclideanSpace],
    fun xT _ xPerp hperp ↦ ?_⟩, fun q hq ↦ ?_⟩
  · rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hperp; simp [hperp]
  · by_contra hlt
    obtain ⟨_, T, hTdim, hTinv⟩ := hasSubspaceVariation_iff.mp ((show q = 0 by omega) ▸ hq)
    let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ Real.pi / 4
    have hTbot : T = ⊥ := (Submodule.finrank_eq_zero (S := T)).mp hTdim
    have hfeq := hTinv 0 T.zero_mem w (by rw [hTbot, Submodule.bot_orthogonal_eq_top]; trivial)
    have h1 : sinObj (0 + w) = -1 := by
      simp [sinObj, w, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have h0 : sinObj 0 = 0 := by simp [sinObj]
    linarith

private def cubicStep1D (g H α : ℝ) : ℝ :=
  if g < 0 then (-H + Real.sqrt (H ^ 2 - 4 * g / α)) / (2 / α)
  else if 0 < g then (H - Real.sqrt (H ^ 2 + 4 * g / α)) / (2 / α)
  else if H < 0 then -α * H
  else 0

private lemma measurable_cubicStep1D :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ cubicStep1D p.1 p.2.1 p.2.2) := by
  have hm1 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 < 0} :=
    measurableSet_lt measurable_fst measurable_const
  have hm2 : MeasurableSet {p : ℝ × ℝ × ℝ | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hm3 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 < 0} :=
    measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const
  unfold cubicStep1D
  refine Measurable.ite hm1 (by fun_prop) (Measurable.ite hm2 (by fun_prop)
    (Measurable.ite hm3 (by fun_prop) measurable_const))

private lemma cubicStep1D_props {g H α : ℝ} (hα : 0 < α) :
    let u := cubicStep1D g H α
    g + H * u + (1 / α) * |u| * u = 0 ∧
      g * u + (1 / 2 : ℝ) * H * u ^ 2 + (1 / (3 * α)) * |u| ^ 3 ≤ 0 := by
  intro u
  have hstat_and_sign : g + H * u + (1 / α) * |u| * u = 0 ∧ g * u ≤ 0 := by
    dsimp only [u, cubicStep1D]
    split_ifs with hg_neg hg_pos hH_neg
    · set D := Real.sqrt (H ^ 2 - 4 * g / α)
      have hrad : H ^ 2 < H ^ 2 - 4 * g / α := by
        have : 4 * g / α < 0 := div_neg_of_neg_of_pos (by linarith) hα
        linarith
      have hD_sq : D ^ 2 = H ^ 2 - 4 * g / α := Real.sq_sqrt (by nlinarith [sq_nonneg H])
      have hD_gt : |H| < D := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg H) hrad
      have hu_pos : 0 < (-H + D) / (2 / α) :=
        div_pos (by linarith [(abs_lt.mp hD_gt).1, (abs_lt.mp hD_gt).2]) (by positivity)
      rw [abs_of_pos hu_pos]
      refine ⟨?_, by nlinarith⟩
      have hαne : α ≠ 0 := hα.ne'
      have hcalc : g + H * ((-H + D) / (2 / α)) + (1 / α) * ((-H + D) / (2 / α)) *
          ((-H + D) / (2 / α)) = g + (α / 4) * (D ^ 2 - H ^ 2) := by field_simp [hαne]; ring
      rw [hcalc, hD_sq]; field_simp [hαne]; ring
    · set D := Real.sqrt (H ^ 2 + 4 * g / α)
      have hrad : H ^ 2 < H ^ 2 + 4 * g / α := by
        have : 0 < 4 * g / α := div_pos (by linarith) hα
        linarith
      have hD_sq : D ^ 2 = H ^ 2 + 4 * g / α := Real.sq_sqrt (by nlinarith [sq_nonneg H])
      have hD_gt : |H| < D := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg H) hrad
      have hu_neg : (H - D) / (2 / α) < 0 :=
        div_neg_of_neg_of_pos (by linarith [(abs_lt.mp hD_gt).1, (abs_lt.mp hD_gt).2])
          (by positivity)
      rw [abs_of_neg hu_neg]
      refine ⟨?_, by nlinarith⟩
      have hαne : α ≠ 0 := hα.ne'
      have hcalc : g + H * ((H - D) / (2 / α)) + (1 / α) * -((H - D) / (2 / α)) *
          ((H - D) / (2 / α)) = g + (α / 4) * (H ^ 2 - D ^ 2) := by field_simp [hαne]; ring
      rw [hcalc, hD_sq]; field_simp [hαne]; ring
    · have hg0 : g = 0 := by linarith
      have hu_pos : 0 < -α * H := by nlinarith
      rw [hg0, abs_of_pos hu_pos]
      refine ⟨?_, by simp⟩
      field_simp [hα.ne']; ring
    · have hg0 : g = 0 := by linarith
      simp [hg0]
  refine ⟨hstat_and_sign.1, ?_⟩
  have hmul := congrArg (fun t ↦ (1 / 2 : ℝ) * u * t) hstat_and_sign.1
  have hcube : |u| * u ^ 2 = |u| ^ 3 := by rw [← sq_abs u]; ring
  have hval : g * u + (1 / 2 : ℝ) * H * u ^ 2 + (1 / (3 * α)) * |u| ^ 3 =
      (1 / 2 : ℝ) * (g * u) - (1 / (6 * α)) * |u| ^ 3 := by
    have hlin : (1 / 2 : ℝ) * (g * u) + (1 / 2 : ℝ) * H * u ^ 2 +
        (1 / (2 * α)) * (|u| * u ^ 2) = 0 := by
      have hlin' : (1 / 2 : ℝ) * u * (g + H * u + (1 / α) * |u| * u) =
          (1 / 2 : ℝ) * (g * u) + (1 / 2 : ℝ) * H * u ^ 2 + (1 / (2 * α)) * (|u| * u ^ 2) := by
        ring
      linarith
    rw [hcube] at hlin
    have hcoeff : (1 / (3 * α)) * |u| ^ 3 =
        (1 / (2 * α)) * |u| ^ 3 - (1 / (6 * α)) * |u| ^ 3 := by ring
    linarith
  rw [hval]
  have hnn : 0 ≤ (1 / (6 * α)) * |u| ^ 3 := by positivity
  linarith [hstat_and_sign.2]

private lemma cubicStep1D_neg_two_zero {α : ℝ} (hα : 0 < α) :
    cubicStep1D (-2) 0 α = Real.sqrt (2 * α) := by
  have hneg : (-2 : ℝ) < 0 := by norm_num
  simp only [cubicStep1D, hneg, ↓reduceIte, neg_zero, zero_pow two_ne_zero, zero_sub]
  have h8 : -(4 * (-2 : ℝ) / α) = 8 / α := by ring
  rw [h8]
  have hL : 0 ≤ Real.sqrt (8 / α) / (2 / α) := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hR : 0 ≤ Real.sqrt (2 * α) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (8 / α) / (2 / α)) ^ 2 = (Real.sqrt (2 * α)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hα.ne']; ring
  nlinarith [sq_nonneg (Real.sqrt (8 / α) / (2 / α) - Real.sqrt (2 * α))]

private def exactStep1D {l : ℕ} (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (S : Matrix (Fin l) (Fin 1) ℝ) (α : ℝ) :
    EuclideanSpace ℝ (Fin l) :=
  let v : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun i ↦ S i 0
  (cubicStep1D ((gradient f x).ofLp 0) (hessianMatrix f x 0 0) α / ‖v‖ ^ 2) • v

private lemma exactStep1D_isFirstOrderStep {l : ℕ} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hf : ContDiffAt ℝ 2 f x)
    (S : Matrix (Fin l) (Fin 1) ℝ) {α : ℝ} (hα : 0 < α) :
    IsRARCFirstOrderStep f x S α 0 (exactStep1D f x S α) := by
  let v : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun i ↦ S i 0
  set g : ℝ := (gradient f x).ofLp 0
  set H : ℝ := hessianMatrix f x 0 0
  set u₀ : ℝ := cubicStep1D g H α
  have hS_apply : ∀ y : EuclideanSpace ℝ (Fin 1), S.toEuclideanLin y = y.ofLp 0 • v := fun y ↦ by
    apply WithLp.ofLp_injective 2; ext i
    simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; ring
  have hST_apply : ∀ w : EuclideanSpace ℝ (Fin l),
      Sᵀ.toEuclideanLin w = WithLp.toLp 2 fun _ : Fin 1 ↦ ⟪v, w⟫_ℝ := fun w ↦ by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, PiLp.toLp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      v]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [isRARCFirstOrderStep_iff, cubicRegModel_zero, zero_mul]
  by_cases hv : v = 0
  · have hsH : exactStep1D f x S α = 0 := by simp [exactStep1D, v, hv]
    rw [hsH, cubicRegModel_zero, gradient_cubicRegModel hf S α 0, cubicRegModelGradVec_def,
      hS_apply, hv]
    simp
  · have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hinner_v : ⟪v, exactStep1D f x S α⟫_ℝ = u₀ := by
      change ⟪v, (u₀ / ‖v‖ ^ 2) • v⟫_ℝ = u₀
      rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hv_sq_pos.ne']
    have hprol : Sᵀ.toEuclideanLin (exactStep1D f x S α) = WithLp.toLp 2 fun _ : Fin 1 ↦ u₀ := by
      rw [hST_apply, hinner_v]
    have hnorm_prol : ‖Sᵀ.toEuclideanLin (exactStep1D f x S α)‖ = |u₀| := by
      rw [hprol, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have hH_apply : ∀ y : EuclideanSpace ℝ (Fin 1),
        (hessianMatrix f x).toEuclideanLin y = WithLp.toLp 2 fun _ : Fin 1 ↦ H * y.ofLp 0 := by
      intro y; apply WithLp.ofLp_injective 2; ext j; fin_cases j
      simp [H, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hprops := cubicStep1D_props (g := g) (H := H) hα
    refine ⟨?_, ?_⟩
    · rw [cubicRegModel_def, cubicTaylorModel_eq_taylor_prolonged, hnorm_prol, hprol,
        ← toEuclideanLin_hessianMatrix, hH_apply]
      have hg_in : ⟪gradient f x, WithLp.toLp 2 fun _ : Fin 1 ↦ u₀⟫_ℝ = g * u₀ := by
        rw [PiLp.inner_apply, Fin.sum_univ_one]
        simp only [RCLike.inner_apply, conj_trivial, g]
        ring
      have hH_in : ⟪WithLp.toLp 2 fun _ : Fin 1 ↦ H * u₀,
          WithLp.toLp 2 fun _ : Fin 1 ↦ u₀⟫_ℝ = H * u₀ ^ 2 := by
        simp [PiLp.inner_apply]; ring
      rw [hg_in, hH_in]
      linarith [hprops.2]
    · rw [gradient_cubicRegModel hf S α (exactStep1D f x S α), cubicRegModelGradVec_def,
        hnorm_prol]
      have hmat1 : (S * hessianMatrix f x * Sᵀ).toEuclideanLin (exactStep1D f x S α) =
          (H * u₀) • v := by
        have hcomp : (S * hessianMatrix f x * Sᵀ).toEuclideanLin (exactStep1D f x S α) =
            S.toEuclideanLin ((hessianMatrix f x).toEuclideanLin
              (Sᵀ.toEuclideanLin (exactStep1D f x S α))) := by
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hcomp, hprol, hH_apply, hS_apply]
      have hmat2 : (S * Sᵀ).toEuclideanLin (exactStep1D f x S α) = u₀ • v := by
        have hcomp : (S * Sᵀ).toEuclideanLin (exactStep1D f x S α) =
            S.toEuclideanLin (Sᵀ.toEuclideanLin (exactStep1D f x S α)) := by
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hcomp, hprol, hS_apply]
      rw [hS_apply, hmat1, hmat2, smul_smul, ← add_smul, ← add_smul]
      have hzero : g + H * u₀ + 1 / α * |u₀| * u₀ = 0 := hprops.1
      change ‖(g + H * u₀ + 1 / α * |u₀| * u₀) • v‖ ≤ 0
      rw [hzero, zero_smul, norm_zero]

private lemma firstOrderDecreaseFn_mono_α {θ αMax LH εS₂ sMax κT ε α₁ α₂ : ℝ}
    (hθ : 0 < θ) (hαMax : 0 < αMax) (hLH : 0 < LH) (hεS₂ : εS₂ < 1) (hsMax : 0 < sMax)
    (hκT : 0 ≤ κT) (hε : 0 < ε) (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    0 < firstOrderDecreaseFn θ αMax LH εS₂ sMax κT ε α₁ ∧
      firstOrderDecreaseFn θ αMax LH εS₂ sMax κT ε α₁ ≤
        firstOrderDecreaseFn θ αMax LH εS₂ sMax κT ε α₂ := by
  have h1m : 0 < 1 - εS₂ := sub_pos.mpr hεS₂
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ hle
  constructor
  · rw [firstOrderDecreaseFn_def]
    exact mul_pos (by positivity) (lt_min (by positivity) (by positivity))
  · rw [firstOrderDecreaseFn_def, firstOrderDecreaseFn_def]
    have hden : (1 / α₂) * sMax + κT ≤ (1 / α₁) * sMax + κT := by
      have := one_div_le_one_div_of_le hα₁ hle; nlinarith
    have hfrac : Real.sqrt (1 - εS₂) / ((1 / α₁) * sMax + κT) ≤
        Real.sqrt (1 - εS₂) / ((1 / α₂) * sMax + κT) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden
    exact mul_le_mul_of_nonneg_left
      (min_le_min_left _ (Real.rpow_le_rpow (by positivity) hfrac (by norm_num))) (by positivity)

/-- **Counterexample refuting the printed `N` lower bound in `\label{thm:CBGN_subspace_first}`
(`main.tex:718`) and `\label{cor:low_rank_first_convergence}` (`main.tex:800`):** for every
positive constant `Cl > 0`, there exist a probability space, sketch dimension
`l ≥ 4 * Cl * (log 16 + 2)`, iteration budget `N`, configuration `cfg`, `C²` rank-`1` objective
`f(y) = -sin(2 y₀)` bounded below by `-1` with `8`-Lipschitz Hessian, and a valid scaled-Gaussian
R-ARC execution (`κ_T = 0`) satisfying all printed hypotheses — including the printed bound with
`(4 * Cl * (log 16 + 1 + 1)) / (1 + c)` in place of `τ_α / (1 + c)` — yet reaching first-order
criticality `‖∇f(x_{k+1})‖ ≤ 1` within `N` iterations with probability
`0 < 1 - exp (-7 δ₁² N / 16)`. -/
theorem exists_counterexample_firstOrder_printed_N_bound (Cl : ℝ) (hCl : 0 < Cl) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (l N : ℕ) (cfg : GenericAlgConfig 1) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (ℱ : ℕ → MeasurableSpace Ω) (S : ℕ → Ω → Matrix (Fin l) (Fin 1) ℝ)
      (sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l))
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (α : ℕ → Ω → ℝ),
      1 ≤ l ∧
      4 * Cl * (Real.log 16 + (1 : ℝ) + 1) ≤ (l : ℝ) ∧
      HasEffectiveRank f 1 ∧
      ContDiff ℝ 2 f ∧
      (∀ y, (-1 : ℝ) ≤ f y) ∧
      TauCeti.HasLipschitzHessian 8 f ∧
      (∀ k ω, (hessianMatrix f (x k ω)).rank ≤ 1) ∧
      IsRARCExecution P cfg 0 (Matrix.scaledGaussianMatrixMeasure l 1) f ℱ S sHat x α ∧
      (1 / 8 : ℝ) < (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2 ∧
      0 < iterationPrefactor cfg.c (1 / 8) (1 / 100) ∧
      (let sMax : ℝ := 1 + (Real.sqrt (1 : ℝ) + Real.sqrt (2 * Real.log 16)) /
          Real.sqrt (4 * Cl * (Real.log 16 + (1 : ℝ) + 1))
       let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ 8)
       iterationPrefactor cfg.c (1 / 8) (1 / 100) *
         ((f cfg.x₀ - (-1)) /
           firstOrderDecreaseFn cfg.θ cfg.αMax 8 (1 / 2) sMax 0 1
             (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) +
           (4 * Cl * (Real.log 16 + (1 : ℝ) + 1)) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) ∧
      ¬ (1 - Real.exp (-(7 * (1 / 100 : ℝ) ^ 2 / 16) * (N : ℝ)) ≤
          P.real {ω | ReachesCriticalityBy (firstOrderCrit f x) 1 N ω}) := by
  classical
  have hlog16 : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
  let l : ℕ := max 1 (Nat.ceil (4 * Cl * (Real.log 16 + (1 : ℝ) + 1)))
  have hl1 : 1 ≤ l := le_max_left _ _
  have hl_ge : 4 * Cl * (Real.log 16 + (1 : ℝ) + 1) ≤ (l : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  let sMax : ℝ := 1 + (Real.sqrt (1 : ℝ) + Real.sqrt (2 * Real.log 16)) /
    Real.sqrt (4 * Cl * (Real.log 16 + (1 : ℝ) + 1))
  have hsMax_pos : 0 < sMax := by dsimp only [sMax]; positivity
  let B : ℝ := iterationPrefactor 1 (1 / 8) (1 / 100) *
    ((1 : ℝ) / firstOrderDecreaseFn (1 / 2) 4 8 (1 / 2) sMax 0 1 (1 / 32) +
      (4 * Cl * (Real.log 16 + (1 : ℝ) + 1)) / 2)
  let N : ℕ := max 1 (Nat.ceil B)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNB : B ≤ (N : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 _)
  let γ₁ : ℝ := max (1 / 2 : ℝ) (1 - 1 / (4 * ((N : ℝ) + 1)))
  have hγ₁_ge : (1 / 2 : ℝ) ≤ γ₁ := le_max_left _ _
  have hγ₁_pos : 0 < γ₁ := lt_of_lt_of_le (by norm_num) hγ₁_ge
  have hγ₁_lt : γ₁ < 1 :=
    max_lt (by norm_num) (sub_lt_self 1 (div_pos one_pos (by positivity)))
  let cfg : GenericAlgConfig 1 :=
    { γ₁ := γ₁, c := 1, θ := 1 / 2, αMax := 4, p := 1, x₀ := 0,
      hγ₁_pos := hγ₁_pos, hγ₁_lt_one := hγ₁_lt, hc_pos := le_rfl,
      hθ_pos := by norm_num, hθ_lt_one := by norm_num, hαMax_pos := by norm_num,
      hp_pos := le_rfl }
  obtain ⟨Ω, mΩ, P, S, hS_m, hS_law, hS_indep, hP⟩ :=
    ProbabilityTheory.exists_iid ℕ (Matrix.scaledGaussianMatrixMeasure l 1)
  let ℱ : ℕ → MeasurableSpace Ω :=
    fun k ↦ ⨆ j ∈ ({j : ℕ | j < k} : Set ℕ), MeasurableSpace.comap (S j) inferInstance
  have hℱ_mono : ∀ k, ℱ k ≤ ℱ (k + 1) := fun k ↦
    iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Nat.lt_succ_of_lt hj) le_rfl
  have hℱ_le : ∀ k, ℱ k ≤ mΩ := fun k ↦ iSup₂_le fun j _ ↦ (hS_m j).comap_le
  have hS_meas : ∀ k, Measurable[ℱ (k + 1)] (S k) := fun k ↦
    measurable_iff_comap_le.mpr (le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl)
  let stepFn : (EuclideanSpace ℝ (Fin 1) × ℝ) → Matrix (Fin l) (Fin 1) ℝ →
      EuclideanSpace ℝ (Fin 1) × ℝ := fun st M ↦
    let sH := exactStep1D sinObj st.1 M st.2
    if IsRARCSuccessful sinObj cfg.θ st.1 M sH then
      (st.1 + Mᵀ.toEuclideanLin sH, min cfg.αMax (cfg.γ₂ * st.2))
    else
      (st.1, cfg.γ₁ * st.2)
  let state : ℕ → Ω → EuclideanSpace ℝ (Fin 1) × ℝ := fun k ↦
    Nat.rec (fun _ ↦ (cfg.x₀, cfg.α₀)) (fun j prev ω ↦ stepFn (prev ω) (S j ω)) k
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ (state k ω).1
  let α : ℕ → Ω → ℝ := fun k ω ↦ (state k ω).2
  let sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l) :=
    fun k ω ↦ exactStep1D sinObj (x k ω) (S k ω) (α k ω)
  have hsHat_comp : ∀ {m : MeasurableSpace Ω} {x' : Ω → EuclideanSpace ℝ (Fin 1)}
      {M' : Ω → Matrix (Fin l) (Fin 1) ℝ} {α' : Ω → ℝ},
      Measurable[m] x' → Measurable[m] M' → Measurable[m] α' →
      Measurable[m] (fun ω ↦ exactStep1D sinObj (x' ω) (M' ω) (α' ω)) := by
    intro m x' M' α' hx' hM' hα'
    have hg' : Measurable[m] (fun ω ↦ (gradient sinObj (x' ω)).ofLp 0) := by
      have hcont : Continuous
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ (gradient sinObj y).ofLp 0) := by
        have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (gradient sinObj y).ofLp 0) =
            fun y ↦ -2 * Real.cos (2 * y.ofLp 0) := funext fun y ↦ by rw [gradient_sinObj]
        rw [heq]
        exact continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)))
      exact hcont.measurable.comp hx'
    have hH' : Measurable[m] (fun ω ↦ hessianMatrix sinObj (x' ω) 0 0) := by
      have hcont : Continuous
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ hessianMatrix sinObj y 0 0) := by
        have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ hessianMatrix sinObj y 0 0) =
            fun y ↦ 4 * Real.sin (2 * y.ofLp 0) :=
          funext fun y ↦ by rw [hessianMatrix_sinObj]; rfl
        rw [heq]
        exact continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)))
      exact hcont.measurable.comp hx'
    have hv' : Measurable[m] (fun ω ↦ (WithLp.toLp 2 fun i : Fin l ↦ M' ω i 0 :
        EuclideanSpace ℝ (Fin l))) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
        (Matrix.measurable_apply (i := i) (j := (0 : Fin 1))).comp hM')
    have hu' : Measurable[m] (fun ω ↦ cubicStep1D ((gradient sinObj (x' ω)).ofLp 0)
        (hessianMatrix sinObj (x' ω) 0 0) (α' ω)) :=
      measurable_cubicStep1D.comp (hg'.prodMk (hH'.prodMk hα'))
    exact (hu'.div (hv'.norm.pow_const 2)).smul hv'
  have hprol_meas : ∀ {m : MeasurableSpace Ω} {M' : Ω → Matrix (Fin l) (Fin 1) ℝ}
      {w' : Ω → EuclideanSpace ℝ (Fin l)},
      Measurable[m] M' → Measurable[m] w' →
      Measurable[m] (fun ω ↦ (M' ω)ᵀ.toEuclideanLin (w' ω)) := by
    intro m M' w' hM' hw'
    have heq : (fun ω ↦ (M' ω)ᵀ.toEuclideanLin (w' ω)) =
        (WithLp.toLp 2) ∘ fun ω (_ : Fin 1) ↦ ∑ i : Fin l, M' ω i 0 * (w' ω).ofLp i := by
      funext ω; apply WithLp.ofLp_injective 2; ext j; fin_cases j
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦
      Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact ((Matrix.measurable_apply (i := i) (j := (0 : Fin 1))).comp hM').mul
      ((PiLp.continuous_apply 2 (fun _ : Fin l ↦ ℝ) i).measurable.comp hw')
  have hsucc_meas_of : ∀ {m : MeasurableSpace Ω} {x' : Ω → EuclideanSpace ℝ (Fin 1)}
      {M' : Ω → Matrix (Fin l) (Fin 1) ℝ} {w' : Ω → EuclideanSpace ℝ (Fin l)},
      Measurable[m] x' → Measurable[m] M' → Measurable[m] w' →
      MeasurableSet[m] {ω | IsRARCSuccessful sinObj cfg.θ (x' ω) (M' ω) (w' ω)} := by
    intro m x' M' w' hx' hM' hw'
    have hcont_f : Continuous sinObj := contDiff_sinObj.continuous
    have hcont_g : Continuous (gradient sinObj) := by
      have heq : gradient sinObj = (WithLp.toLp 2) ∘
          fun y (_ : Fin 1) ↦ -2 * Real.cos (2 * y.ofLp 0) := by
        funext y; rw [gradient_sinObj]; rfl
      rw [heq]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 0))))
    have hcont_H : Continuous
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ hessianMatrix sinObj y 0 0) := by
      have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ hessianMatrix sinObj y 0 0) =
          fun y ↦ 4 * Real.sin (2 * y.ofLp 0) :=
        funext fun y ↦ by rw [hessianMatrix_sinObj]; rfl
      rw [heq]
      exact continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul (PiLp.continuous_apply 2 _ 0)))
    have hp := hprol_meas hM' hw'
    have hq_meas : Measurable[m] (fun ω ↦ cubicTaylorModel sinObj (x' ω) (M' ω) (w' ω)) := by
      have hq_eq : (fun ω ↦ cubicTaylorModel sinObj (x' ω) (M' ω) (w' ω)) =
          fun ω ↦ sinObj (x' ω) +
            ⟪gradient sinObj (x' ω), (M' ω)ᵀ.toEuclideanLin (w' ω)⟫_ℝ +
            (1 / 2 : ℝ) * (hessianMatrix sinObj (x' ω) 0 0 *
              ((M' ω)ᵀ.toEuclideanLin (w' ω)).ofLp 0 ^ 2) := by
        funext ω
        rw [cubicTaylorModel_eq_taylor_prolonged, ← toEuclideanLin_hessianMatrix]
        congr 2
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        ring
      rw [hq_eq]
      have hinner_m : Measurable[m]
          (fun ω ↦ ⟪gradient sinObj (x' ω), (M' ω)ᵀ.toEuclideanLin (w' ω)⟫_ℝ) :=
        (continuous_fst.inner continuous_snd).measurable.comp
          ((hcont_g.measurable.comp hx').prodMk hp)
      exact ((hcont_f.measurable.comp hx').add hinner_m).add
        (measurable_const.mul ((hcont_H.measurable.comp hx').mul
          (((PiLp.continuous_apply 2 _ 0).measurable.comp hp).pow_const 2)))
    have hset : {ω | IsRARCSuccessful sinObj cfg.θ (x' ω) (M' ω) (w' ω)} =
        {ω | cfg.θ * (sinObj (x' ω) - cubicTaylorModel sinObj (x' ω) (M' ω) (w' ω)) ≤
          sinObj (x' ω) - sinObj (x' ω + (M' ω)ᵀ.toEuclideanLin (w' ω))} := by
      ext ω; simp [isRARCSuccessful_iff]
    rw [hset]
    exact measurableSet_le (measurable_const.mul ((hcont_f.measurable.comp hx').sub hq_meas))
      ((hcont_f.measurable.comp hx').sub (hcont_f.measurable.comp (hx'.add hp)))
  have hstate_meas : ∀ k, Measurable[ℱ k] (state k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hx_k : Measurable[ℱ (k + 1)] (x k) :=
        @Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _ (measurable_fst.comp ih) (hℱ_mono k) le_rfl
      have hα_k : Measurable[ℱ (k + 1)] (α k) :=
        @Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _ (measurable_snd.comp ih) (hℱ_mono k) le_rfl
      have hsH_k : Measurable[ℱ (k + 1)] (sHat k) := hsHat_comp hx_k (hS_meas k) hα_k
      have hsucc_k := hsucc_meas_of hx_k (hS_meas k) hsH_k
      have hbr1 : Measurable[ℱ (k + 1)] (fun ω ↦ (x k ω + (S k ω)ᵀ.toEuclideanLin (sHat k ω),
          min cfg.αMax (cfg.γ₂ * α k ω))) :=
        (hx_k.add (hprol_meas (hS_meas k) hsH_k)).prodMk
          (measurable_const.min (measurable_const.mul hα_k))
      have hbr2 : Measurable[ℱ (k + 1)] (fun ω ↦ (x k ω, cfg.γ₁ * α k ω)) :=
        hx_k.prodMk (measurable_const.mul hα_k)
      exact Measurable.ite hsucc_k hbr1 hbr2
  have hgen : IsGenericExecution cfg ℱ x
      (fun k ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) α
      (fun k ω ↦ IsRARCSuccessful sinObj cfg.θ (x k ω) (S k ω) (sHat k ω)) :=
    { hℱ_mono := hℱ_mono
      hℱ_le := hℱ_le
      hx_meas := fun k ↦ measurable_fst.comp (hstate_meas k)
      hα_meas := fun k ↦ measurable_snd.comp (hstate_meas k)
      hs_meas := fun k ↦ hprol_meas (hS_meas k)
        (hsHat_comp (@Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _
            (measurable_fst.comp (hstate_meas k)) (hℱ_mono k) le_rfl)
          (hS_meas k)
          (@Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _
            (measurable_snd.comp (hstate_meas k)) (hℱ_mono k) le_rfl))
      hsucc_meas := fun k ↦ hsucc_meas_of
        (@Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _
          (measurable_fst.comp (hstate_meas k)) (hℱ_mono k) le_rfl)
        (hS_meas k)
        (hsHat_comp (@Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _
            (measurable_fst.comp (hstate_meas k)) (hℱ_mono k) le_rfl)
          (hS_meas k)
          (@Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _
            (measurable_snd.comp (hstate_meas k)) (hℱ_mono k) le_rfl))
      hx_zero := fun _ ↦ rfl
      hα_zero := fun _ ↦ rfl
      hx_succ := fun k ω ↦ ⟨fun h ↦ by simp only [x, α, state, stepFn, sHat, h, ↓reduceIte],
        fun h ↦ by simp only [x, α, state, stepFn, sHat, h, ↓reduceIte]⟩
      hα_succ := fun k ω ↦ ⟨fun h ↦ by simp only [x, α, state, stepFn, sHat, h, ↓reduceIte],
        fun h ↦ by simp only [x, α, state, stepFn, sHat, h, ↓reduceIte]⟩ }
  have hexec : IsRARCExecution P cfg 0 (Matrix.scaledGaussianMatrixMeasure l 1)
      sinObj ℱ S sHat x α :=
    { hκT_nonneg := le_rfl
      hS_meas := hS_meas
      hsHat_meas := fun k ↦ hsHat_comp
        (@Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _ (hgen.hx_meas k) (hℱ_mono k) le_rfl)
        (hS_meas k)
        (@Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _ (hgen.hα_meas k) (hℱ_mono k) le_rfl)
      hS_law := hS_law
      hS_indep := fun k ↦ by
        have h := indep_iSup_of_disjoint (fun j ↦ (hS_m j).comap_le) hS_indep
          (Set.disjoint_singleton_right.mpr (show k ∉ ({j : ℕ | j < k} : Set ℕ) from lt_irrefl k))
        simpa [ℱ] using h
      hstep := fun k ω ↦ exactStep1D_isFirstOrderStep contDiff_sinObj.contDiffAt (S k ω)
        (hgen.α_pos k ω)
      hgen := hgen }
  have hα_lb : ∀ k ω, 4 * γ₁ ^ (k + 1) ≤ α k ω := by
    intro k ω
    induction k with
    | zero =>
      rw [hgen.hα_zero ω, GenericAlgConfig.α₀_def]
    | succ k ih =>
      by_cases hs : IsRARCSuccessful sinObj cfg.θ (x k ω) (S k ω) (sHat k ω)
      · rw [(hgen.hα_succ k ω).1 hs]
        refine le_min ?_ ?_
        · have hpow : γ₁ ^ (k + 2) ≤ 1 := pow_le_one₀ hγ₁_pos.le hγ₁_lt.le
          dsimp only [cfg]; linarith
        · have h1lt : 1 ≤ cfg.γ₂ := cfg.one_lt_γ₂.le
          have hstep1 : 4 * γ₁ ^ (k + 2) ≤ 4 * γ₁ ^ (k + 1) := by
            rw [pow_succ]; nlinarith [pow_pos hγ₁_pos (k + 1)]
          have hstep2 : α k ω ≤ cfg.γ₂ * α k ω := by nlinarith [hgen.α_pos k ω]
          linarith
      · rw [(hgen.hα_succ k ω).2 hs]
        change 4 * γ₁ ^ (k + 2) ≤ γ₁ * α k ω
        rw [pow_succ]; nlinarith [hγ₁_pos]
  have hγ₁_pow_ge : (3 / 4 : ℝ) ≤ γ₁ ^ (N + 1) := by
    set a : ℝ := -(1 / (4 * ((N : ℝ) + 1)))
    have hdiv_le1 : 1 / (4 * ((N : ℝ) + 1)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    have ha : (-2 : ℝ) ≤ a := by dsimp only [a]; linarith
    have hbern := one_add_mul_le_pow ha (N + 1)
    have h1 : 1 + ((N + 1 : ℕ) : ℝ) * a = 3 / 4 := by
      dsimp only [a]; push_cast
      have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; ring
    have h2 : (1 + a) ^ (N + 1) ≤ γ₁ ^ (N + 1) := by
      refine pow_le_pow_left₀ (by dsimp only [a]; linarith) (le_max_right _ _) (N + 1)
    linarith
  have hx_zero : ∀ k ≤ N + 1, ∀ ω, x k ω = 0 := by
    intro k hk ω
    induction k with
    | zero => exact hgen.hx_zero ω
    | succ k ih =>
      have hkN : k ≤ N := Nat.le_of_succ_le_succ hk
      have hxk0 : x k ω = 0 := ih (Nat.le_of_succ_le hk)
      have hα_ge3 : (3 : ℝ) ≤ α k ω := by
        have hpow_le : γ₁ ^ (N + 1) ≤ γ₁ ^ (k + 1) :=
          pow_le_pow_of_le_one hγ₁_pos.le hγ₁_lt.le (Nat.add_le_add_right hkN 1)
        linarith [hα_lb k ω]
      let v : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun i ↦ S k ω i 0
      by_cases hv : v = 0
      · have hsH0 : sHat k ω = 0 := by simp [sHat, exactStep1D, v, hv]
        by_cases hs : IsRARCSuccessful sinObj cfg.θ (x k ω) (S k ω) (sHat k ω)
        · rw [(hgen.hx_succ k ω).1 hs, hxk0, hsH0, map_zero, add_zero]
        · rw [(hgen.hx_succ k ω).2 hs, hxk0]
      · have huns : ¬ IsRARCSuccessful sinObj cfg.θ (x k ω) (S k ω) (sHat k ω) := by
          rw [hxk0, isRARCSuccessful_iff, cubicTaylorModel_zero,
            cubicTaylorModel_eq_taylor_prolonged]
          have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
          have hg0 : (gradient sinObj 0).ofLp 0 = -2 := by simp [gradient_sinObj]
          have hH0 : hessianMatrix sinObj 0 0 0 = 0 := by simp [hessianMatrix_sinObj]
          have hu_eq : cubicStep1D ((gradient sinObj 0).ofLp 0) (hessianMatrix sinObj 0 0 0)
              (α k ω) = Real.sqrt (2 * α k ω) := by
            rw [hg0, hH0]; exact cubicStep1D_neg_two_zero (by linarith)
          have hprol : (S k ω)ᵀ.toEuclideanLin (sHat k ω) =
              WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sqrt (2 * α k ω) := by
            apply WithLp.ofLp_injective 2; ext j; fin_cases j
            change ((S k ω)ᵀ.toEuclideanLin (sHat k ω)).ofLp 0 = Real.sqrt (2 * α k ω)
            have h1 : ((S k ω)ᵀ.toEuclideanLin (sHat k ω)).ofLp 0 = ⟪v, sHat k ω⟫_ℝ := by
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
                Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, v]
              exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
            rw [h1]
            change ⟪v, (cubicStep1D ((gradient sinObj (x k ω)).ofLp 0)
              (hessianMatrix sinObj (x k ω) 0 0) (α k ω) / ‖v‖ ^ 2) • v⟫_ℝ = Real.sqrt (2 * α k ω)
            rw [hxk0, hu_eq, inner_smul_right, real_inner_self_eq_norm_sq,
              div_mul_cancel₀ _ hv_sq_pos.ne']
          rw [hprol, ← toEuclideanLin_hessianMatrix]
          have hH_zero : (hessianMatrix sinObj 0).toEuclideanLin
              (WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sqrt (2 * α k ω)) = 0 := by
            apply WithLp.ofLp_injective 2; ext j; fin_cases j
            simp [hessianMatrix_sinObj, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
              Matrix.mulVec, dotProduct]
          have hg_in : ⟪gradient sinObj 0,
              WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sqrt (2 * α k ω)⟫_ℝ =
              -2 * Real.sqrt (2 * α k ω) := by
            simp [gradient_sinObj, PiLp.inner_apply]; ring
          have hf0 : sinObj 0 = 0 := by simp [sinObj]
          have hf1 : sinObj (0 + WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sqrt (2 * α k ω)) =
              -Real.sin (2 * Real.sqrt (2 * α k ω)) := by simp [sinObj]
          rw [hH_zero, inner_zero_left, mul_zero, add_zero, hg_in, hf0, hf1]
          have hsin_le : Real.sin (2 * Real.sqrt (2 * α k ω)) ≤ 1 := Real.sin_le_one _
          have hsqrt_gt : (1 : ℝ) < Real.sqrt (2 * α k ω) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
          dsimp only [cfg]; linarith
        rw [(hgen.hx_succ k ω).2 huns, hxk0]
  have hα_tau_ge :
      (1 / 32 : ℝ) ≤ cfg.α₀ * cfg.γ₁ ^ (cfg.c + tauAlpha cfg (rarcAlphaLow cfg.θ 8)) := by
    set τ := tauAlpha cfg (rarcAlphaLow cfg.θ 8)
    have hlogγ₁ : Real.log γ₁ < 0 := Real.log_neg hγ₁_pos hγ₁_lt
    have hmin_eq : min (rarcAlphaLow cfg.θ 8 / cfg.α₀) (1 / cfg.γ₂) = 1 / (32 * γ₁) := by
      rw [rarcAlphaLow_def, GenericAlgConfig.α₀_def, GenericAlgConfig.γ₂_def]
      have h1 : 2 * (1 - (1 / 2 : ℝ)) / 8 / (4 * γ₁ ^ 1) = 1 / (32 * γ₁) := by
        field_simp [hγ₁_pos.ne']; ring
      have h2 : 1 / (1 / γ₁ ^ 1) = γ₁ := by field_simp [hγ₁_pos.ne']
      dsimp only [cfg]; rw [h1, h2]
      refine min_eq_left ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hratio_pos : 0 < Real.log (1 / (32 * γ₁)) / Real.log γ₁ :=
      div_pos_of_neg_of_neg
        (Real.log_neg (by positivity) (by rw [div_lt_one (by positivity)]; linarith)) hlogγ₁
    have hτ_lt : (τ : ℝ) < Real.log (1 / (32 * γ₁)) / Real.log γ₁ + 1 := by
      dsimp only [τ]; rw [tauAlpha_def, hmin_eq]
      exact Nat.ceil_lt_add_one hratio_pos.le
    have hlog_pow : Real.log (1 / 32 : ℝ) < Real.log (γ₁ ^ τ) := by
      have hmul := mul_lt_mul_of_neg_right hτ_lt hlogγ₁
      rw [add_mul, one_mul, div_mul_cancel₀ _ hlogγ₁.ne] at hmul
      rw [Real.log_pow]
      have hadd : Real.log (1 / (32 * γ₁)) + Real.log γ₁ = Real.log (1 / 32 : ℝ) := by
        rw [← Real.log_mul (by positivity) hγ₁_pos.ne']
        congr 1; field_simp [hγ₁_pos.ne']
      linarith
    have hγ₁_tau : (1 / 32 : ℝ) < γ₁ ^ τ :=
      (Real.log_lt_log_iff (by norm_num) (pow_pos hγ₁_pos τ)).mp hlog_pow
    rw [GenericAlgConfig.α₀_def]
    dsimp only [cfg]
    have hsq : (1 / 4 : ℝ) ≤ γ₁ ^ 2 := by nlinarith
    have heq : 4 * γ₁ ^ 1 * γ₁ ^ (1 + τ) = 4 * γ₁ ^ 2 * γ₁ ^ τ := by rw [pow_add]; ring
    rw [heq]; nlinarith
  have hdec_mono := firstOrderDecreaseFn_mono_α (θ := 1 / 2) (αMax := 4) (LH := 8)
    (εS₂ := 1 / 2) (sMax := sMax) (κT := 0) (ε := 1) (α₁ := 1 / 32)
    (α₂ := cfg.α₀ * cfg.γ₁ ^ (cfg.c + tauAlpha cfg (rarcAlphaLow cfg.θ 8)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsMax_pos le_rfl one_pos
    (by norm_num) hα_tau_ge
  have hg_pos : 0 < iterationPrefactor cfg.c (1 / 8) (1 / 100) := by
    rw [iterationPrefactor_pos_iff]; dsimp only [cfg]; norm_num
  have hN_printed :
      iterationPrefactor cfg.c (1 / 8) (1 / 100) *
        ((sinObj cfg.x₀ - (-1)) /
          firstOrderDecreaseFn cfg.θ cfg.αMax 8 (1 / 2) sMax 0 1
            (cfg.α₀ * cfg.γ₁ ^ (cfg.c + tauAlpha cfg (rarcAlphaLow cfg.θ 8))) +
          (4 * Cl * (Real.log 16 + (1 : ℝ) + 1)) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ) := by
    have hf0 : sinObj cfg.x₀ - (-1) = 1 := by simp [sinObj, cfg]
    have hdiv_le : (1 : ℝ) / firstOrderDecreaseFn (1 / 2) 4 8 (1 / 2) sMax 0 1
          (cfg.α₀ * cfg.γ₁ ^ (cfg.c + tauAlpha cfg (rarcAlphaLow cfg.θ 8))) ≤
        (1 : ℝ) / firstOrderDecreaseFn (1 / 2) 4 8 (1 / 2) sMax 0 1 (1 / 32) :=
      div_le_div_of_nonneg_left zero_le_one hdec_mono.1 hdec_mono.2
    rw [hf0]
    have hleB : iterationPrefactor 1 (1 / 8) (1 / 100) *
        ((1 : ℝ) / firstOrderDecreaseFn (1 / 2) 4 8 (1 / 2) sMax 0 1
          (cfg.α₀ * cfg.γ₁ ^ (cfg.c + tauAlpha cfg (rarcAlphaLow cfg.θ 8))) +
          (4 * Cl * (Real.log 16 + (1 : ℝ) + 1)) / 2) ≤ B := by
      dsimp only [B]
      exact mul_le_mul_of_nonneg_left (add_le_add hdiv_le le_rfl) hg_pos.le
    dsimp only [cfg] at hleB ⊢
    norm_num at hleB ⊢
    exact hleB.trans hNB
  have hprob0 : P.real {ω | ReachesCriticalityBy (firstOrderCrit sinObj x) 1 N ω} = 0 := by
    have hempty : {ω | ReachesCriticalityBy (firstOrderCrit sinObj x) 1 N ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, reachesCriticalityBy_iff, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and, not_le]
      intro k hk
      rw [firstOrderCrit_apply, hx_zero (k + 1) (Nat.add_le_add_right hk 1) ω, gradient_sinObj]
      have hnorm2 : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦
          -2 * Real.cos (2 * (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0))‖ = 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp
      linarith
    rw [hempty, measureReal_empty]
  have hnot : ¬ (1 - Real.exp (-(7 * (1 / 100 : ℝ) ^ 2 / 16) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (firstOrderCrit sinObj x) 1 N ω}) := by
    rw [hprob0, not_le, sub_pos]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hN1)
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  exact ⟨Ω, mΩ, P, hP, l, N, cfg, sinObj, ℱ, S, sHat, x, α, hl1, hl_ge, hasEffectiveRank_sinObj,
    contDiff_sinObj, fun y ↦ by dsimp [sinObj]; linarith [Real.sin_le_one (2 * y.ofLp 0)],
    hasLipschitzHessian_sinObj,
    fun k ω ↦ hessianMatrix_rank_le_of_hasEffectiveRank hasEffectiveRank_sinObj contDiff_sinObj _,
    hexec, by dsimp [cfg]; norm_num, hg_pos, hN_printed, hnot⟩

/-! ### 5. Joint intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness for `\label{thm:CBGN_subspace_first}` and
`\label{cor:low_rank_first_convergence}` on an i.i.d. scaled Gaussian probability space with
`d = r = 1`, `l = ⌈4 * 144 * (log 16 + 2)⌉₊`, and `f(y) = ‖y‖² / 2`. -/
theorem exists_nontrivial_rarc_firstOrder_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (l : ℕ) (cfg : GenericAlgConfig 1) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (ℱ : ℕ → MeasurableSpace Ω) (S : ℕ → Ω → Matrix (Fin l) (Fin 1) ℝ)
      (sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l))
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (α : ℕ → Ω → ℝ),
      1 ≤ l ∧
      4 * gaussianEmbeddingConst * (Real.log 16 + (1 : ℝ) + 1) ≤ (l : ℝ) ∧
      HasEffectiveRank f 1 ∧
      ContDiff ℝ 2 f ∧
      (∀ y, (0 : ℝ) ≤ f y) ∧
      TauCeti.HasLipschitzHessian 1 f ∧
      IsRARCExecution P cfg 1 (Matrix.scaledGaussianMatrixMeasure l 1) f ℱ S sHat x α ∧
      (1 / 8 : ℝ) < (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2 ∧
      0 < iterationPrefactor cfg.c (1 / 8) (1 / 10) ∧
      1 - Real.exp (-(7 * (1 / 10 : ℝ) ^ 2 / 16) * (100 : ℝ)) ≤
        P.real {ω | ReachesCriticalityBy (firstOrderCrit f x) (1 / 2) 100 ω} := by
  let l : ℕ := Nat.ceil (4 * 144 * (Real.log 16 + (2 : ℝ)))
  have hlog16 : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
  have hl_ge : 4 * gaussianEmbeddingConst * (Real.log 16 + (1 : ℝ) + 1) ≤ (l : ℝ) := by
    rw [gaussianEmbeddingConst_def, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
    exact Nat.le_ceil (4 * 144 * (Real.log 16 + (2 : ℝ)))
  have hl1 : 1 ≤ l := by
    by_contra h0
    have hl0 : l = 0 := by omega
    rw [hl0, Nat.cast_zero, gaussianEmbeddingConst_def] at hl_ge
    linarith
  obtain ⟨Ω, mΩ, P, S, hS_m, hS_law, hS_indep, hP⟩ :=
    ProbabilityTheory.exists_iid ℕ (Matrix.scaledGaussianMatrixMeasure l 1)
  let cfg : GenericAlgConfig 1 :=
    { γ₁ := 1 / 2, c := 1, θ := 1 / 2, αMax := 1, p := 1, x₀ := 0,
      hγ₁_pos := by norm_num, hγ₁_lt_one := by norm_num, hc_pos := le_rfl,
      hθ_pos := by norm_num, hθ_lt_one := by norm_num, hαMax_pos := by norm_num,
      hp_pos := le_rfl }
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let ℱ : ℕ → MeasurableSpace Ω :=
    fun k ↦ ⨆ j ∈ ({j : ℕ | j < k} : Set ℕ), MeasurableSpace.comap (S j) inferInstance
  let α : ℕ → Ω → ℝ := fun k _ ↦
    Nat.rec cfg.α₀ (fun _ prev ↦ min cfg.αMax (cfg.γ₂ * prev)) k
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l) := fun _ _ ↦ 0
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
  have hexec : IsRARCExecution P cfg 1 (Matrix.scaledGaussianMatrixMeasure l 1) f ℱ S sHat x α :=
    { hκT_nonneg := zero_le_one
      hS_meas := fun k ↦ measurable_iff_comap_le.mpr
        (le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl)
      hsHat_meas := fun _ ↦ measurable_const
      hS_law := hS_law
      hS_indep := fun k ↦ by
        have h := indep_iSup_of_disjoint (fun j ↦ (hS_m j).comap_le) hS_indep
          (Set.disjoint_singleton_right.mpr (show k ∉ ({j : ℕ | j < k} : Set ℕ) from lt_irrefl k))
        simpa [ℱ] using h
      hstep := fun k ω ↦ by
        rw [isRARCFirstOrderStep_iff]
        refine ⟨le_rfl, ?_⟩
        rw [gradient_cubicRegModel hf_cd.contDiffAt, cubicRegModelGradVec_def,
          show gradient f (x k ω) = 0 from TauCeti.gradient_half_norm_sq 0]
        simp [sHat, x]
      hgen :=
        { hℱ_mono := fun k ↦ iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Nat.lt_succ_of_lt hj) le_rfl
          hℱ_le := fun k ↦ iSup₂_le fun j _ ↦ (hS_m j).comap_le
          hx_meas := fun _ ↦ measurable_const
          hα_meas := fun _ ↦ measurable_const
          hs_meas := fun k ↦ by
            have : (fun ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) = fun _ ↦ 0 := by
              funext ω; simp [sHat]
            rw [this]; exact measurable_const
          hsucc_meas := fun k ↦ by
            have : {ω | IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω)} = Set.univ := by
              ext ω; simp [x, sHat, isRARCSuccessful_iff]
            rw [this]; exact @MeasurableSet.univ Ω (ℱ (k + 1))
          hx_zero := fun _ ↦ rfl
          hα_zero := fun _ ↦ rfl
          hx_succ := fun k ω ↦ ⟨fun _ ↦ by simp [x, sHat], fun _ ↦ rfl⟩
          hα_succ := fun k ω ↦ ⟨fun _ ↦ rfl, fun h ↦
            (h (by simp [x, sHat, isRARCSuccessful_iff])).elim⟩ } }
  have hδS_lt : (1 / 8 : ℝ) < (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2 := by dsimp only [cfg]; norm_num
  have hg_pos : 0 < iterationPrefactor cfg.c (1 / 8) (1 / 10) := by
    rw [iterationPrefactor_pos_iff]; dsimp only [cfg]; norm_num
  have hconv := measureReal_rarc_lowRank_firstOrder_convergence (P := P) (cfg := cfg)
    (κT := 1) (LH := 1) (fStar := 0) (ε := 1 / 2) (δ₁ := 1 / 10) (N := 100)
    hl1 (by simpa using hl_ge) hf_eff hf_cd (fun y ↦ by dsimp [f]; positivity) hf_lh one_pos
    (by norm_num) hexec hδS_lt (by norm_num) hg_pos (by
      dsimp only
      have hτ : tauAlpha cfg (rarcAlphaLow cfg.θ 1) = 1 := by
        rw [tauAlpha_def, rarcAlphaLow_def]
        have hmin : min (2 * (1 - cfg.θ) / 1 / cfg.α₀) (1 / cfg.γ₂) = 1 / 2 := by
          simp [cfg, GenericAlgConfig.α₀_def, GenericAlgConfig.γ₂_def]; norm_num
        rw [hmin, show cfg.γ₁ = (1 / 2 : ℝ) from rfl,
          div_self (ne_of_lt (Real.log_neg (by norm_num) (by norm_num)))]; norm_num
      rw [show f cfg.x₀ - 0 = 0 by simp [f, cfg], zero_div, zero_add, hτ, iterationPrefactor_def]
      dsimp only [cfg]; norm_num)
  exact ⟨Ω, mΩ, P, hP, l, cfg, f, ℱ, S, sHat, x, α, hl1, hl_ge, hf_eff, hf_cd,
    fun y ↦ by dsimp [f]; positivity, hf_lh, hexec, hδS_lt, hg_pos, hconv⟩

end Papers.arxiv_2501_09734
