module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Vladislav Trifonov,
   Alexander Rudikov, Ekaterina Muravleva, Ivan Oseledets, "Deep Learning for Subspace
   Regression", arXiv:2509.23249 (v4), https://arxiv.org/abs/2509.23249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2509_23249.GeodesicLemma

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import Papers.arxiv_2509_23249.LossFunctions

/-!
# Subspace Embedding Theorem (Theorem 2 & Appendix C Example)

This module formalizes Theorem 2 (`theorem2_subspace_embedding`, `subreg.tex:140-143`,
`475-491`) and its Appendix C sphere-curve witness (`theorem2_nonvacuity_witness`,
`subreg.tex:524-531`) of Fanaskov–Trifonov–Rudikov–Muravleva–Oseledets (*Deep Learning for
Subspace Regression*, `arXiv:2509.23249v4`).

## Main declarations

* `exists_orthogonal_horizontalization`: given a `C¹` orthonormal-column frame curve
  `V : ℝ → ℝ^{n × k}` on `[0, T]`, constructs a `C¹` orthogonal-matrix curve
  `U : ℝ → O(k)` solving `U'(t) = -(V(t)ᵀ V'(t)) U(t)` so that `V_hor(t) = V(t) U(t)`
  satisfies `V_hor(t)ᵀ V_hor'(t) = 0`.
* `theorem2_subspace_embedding`: constructs a uniform partition of `[0, T]`, embedded Grassmann
  geodesic pieces `W_pieces i` in `Gr(r, n)` (`k < r ≤ n`), and a piecewise continuous curve
  `W` satisfying `(W t)ᵀ W t = 1`, `loss1 (W t) (V t) < ε`, and speed reduction
  `‖W_pieces i '(t)‖_F^2 ≤ ‖V'(t)‖_F^2` (strict whenever `‖V'(t)‖_F^2 ≠ 0`).
* `theorem2_nonvacuity_witness`: verifies all hypotheses of `theorem2_subspace_embedding` on
  the explicit Appendix C spherical curve `γ₁` (`n = 3, k = 1, r = 2, T = 1/2, ε = 1/10`).

## Source correspondence

* Section 2.2.2 (`subreg.tex:140-143`, Theorem 2) & Appendix B (`subreg.tex:475-491`):
  `exists_orthogonal_horizontalization`, `theorem2_subspace_embedding`.
* Appendix C (`subreg.tex:524-531`): `theorem2_nonvacuity_witness`.

## Formalization notes

See `README.md#formalization-notes` and `GeodesicEmbedding.lean` (`frobeniusSq_proj_embedding_le`)
for the PSD cross-term justification of `subreg.tex:479` (where the paper applies triangle
inequality to the squared norm), and the minimizer-point selection `s_i` making speed reduction
hold unconditionally across all subintervals.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius NNReal
open Module Set

namespace Papers.arxiv_2509_23249

/-! ### 1. Matrix Norm, Topology Bridge, and Calculus Helpers -/

section MatrixCalculusBridge

private lemma continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (t : Set α) (hg : ∀ i ∈ s, ContinuousOn (g i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    convert (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) using 1
    ext x; exact Finset.sum_insert ha

private lemma frobenius_top_eq_pi_top {m n : Type*} [Fintype m] [Fintype n] :
    (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceMatrix := by
  let gF : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let tF : TopologicalSpace (Matrix m n ℝ) := gF.toUniformSpace.toTopologicalSpace
  have hcomp : ∀ (i : m) (j : n), @Continuous (Matrix m n ℝ) ℝ tF _ (fun A ↦ A i j) := by
    intro i j
    rw [@Metric.continuous_iff (Matrix m n ℝ) ℝ gF.toPseudoMetricSpace _]
    intro A ε hε
    refine ⟨ε, hε, fun B hB ↦ ?_⟩
    rw [@SeminormedAddCommGroup.dist_eq _ gF.toSeminormedAddCommGroup] at hB
    have hnorm : @norm (Matrix m n ℝ) gF.toNorm (B - A) < ε := by
      rw [← @norm_neg _ gF.toSeminormedAddCommGroup.toSeminormedAddGroup (B - A)]
      convert hB using 2
      ext r c; simp [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply]; ring
    calc dist (B i j) (A i j) = ‖(B - A) i j‖ := by
          rw [Real.dist_eq, Real.norm_eq_abs]; rfl
      _ ≤ @norm (Matrix m n ℝ) gF.toNorm (B - A) :=
          @Matrix.norm_apply_le_frobenius_norm m n ℝ _ _ _ (B - A) i j
      _ < ε := hnorm
  refine le_antisymm ?_ ?_
  · rw [← @continuous_id_iff_le _ tF instTopologicalSpaceMatrix]
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ hcomp i j
  · rw [← @continuous_id_iff_le _ instTopologicalSpaceMatrix tF,
      @continuous_iff_continuousAt _ _ instTopologicalSpaceMatrix tF]
    intro A
    rw [@Metric.continuousAt_iff' (Matrix m n ℝ) (Matrix m n ℝ)
      gF.toPseudoMetricSpace instTopologicalSpaceMatrix id A]
    intro ε hε
    have hcont : @Continuous (Matrix m n ℝ) ℝ instTopologicalSpaceMatrix _
        (fun B ↦ Real.sqrt (∑ i : m, ∑ j : n, (B i j - A i j) ^ 2)) := by
      have hcoord : ∀ (i : m) (j : n),
          @Continuous (Matrix m n ℝ) ℝ instTopologicalSpaceMatrix _ (fun B ↦ B i j) :=
        fun i j ↦ (continuous_apply j).comp (continuous_apply i)
      let _ : TopologicalSpace (Matrix m n ℝ) := instTopologicalSpaceMatrix
      refine Real.continuous_sqrt.comp (continuousOn_univ.mp ?_)
      refine continuousOn_finset_sum_real Finset.univ _ Set.univ fun i _ ↦ ?_
      refine continuousOn_finset_sum_real Finset.univ _ Set.univ fun j _ ↦ ?_
      exact (((hcoord i j).sub continuous_const).pow 2).continuousOn
    have h0 : Real.sqrt (∑ i : m, ∑ j : n, (A i j - A i j) ^ 2) < ε := by simpa using hε
    refine Filter.Eventually.mono
      ((@isOpen_Iio ℝ _ _ _ _).preimage hcont |>.mem_nhds h0) fun B hB ↦ ?_
    have hdist : @dist (Matrix m n ℝ) gF.toPseudoMetricSpace.toDist B A =
        Real.sqrt (∑ i : m, ∑ j : n, (B i j - A i j) ^ 2) := by
      rw [@SeminormedAddCommGroup.dist_eq _ gF.toSeminormedAddCommGroup,
        ← Real.sqrt_sq (@norm_nonneg _ gF.toSeminormedAddCommGroup.toSeminormedAddGroup _),
        ← frobeniusSq_eq_frobenius_norm_sq, frobeniusSq_def]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_)
      simp [Matrix.add_apply, Matrix.neg_apply]; ring
    exact hdist ▸ hB

private lemma hasDerivWithinAt_matrix_top_iff_frob {m n : Type*} [Fintype m] [Fintype n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ}
    {cF : @ContinuousSMul ℝ (Matrix m n ℝ) _ _
      (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace} :
    HasDerivWithinAt f f' s t ↔
      @HasDerivWithinAt ℝ _ (Matrix m n ℝ) _ _
        (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace
        cF f f' s t := by
  let gF : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let tF : TopologicalSpace (Matrix m n ℝ) := gF.toUniformSpace.toTopologicalSpace
  have ht : instTopologicalSpaceMatrix = tF := (@frobenius_top_eq_pi_top m n _ _).symm
  have hp : (PSigma.mk instTopologicalSpaceMatrix inferInstance :
      PSigma fun τ : TopologicalSpace (Matrix m n ℝ) ↦ @ContinuousSMul ℝ (Matrix m n ℝ) _ _ τ) =
      PSigma.mk tF cF :=
    PSigma.ext ht (Subsingleton.helim (congrArg _ ht) _ _)
  exact (congrArg (fun p ↦ @HasDerivWithinAt ℝ _ (Matrix m n ℝ) _ _ p.1 p.2 f f' s t) hp).to_iff

private lemma continuousOn_matrix_transpose {m n : Type*} {f : ℝ → Matrix m n ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) : ContinuousOn (fun t ↦ (f t)ᵀ) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (continuous_apply i).comp_continuousOn ((continuous_apply j).comp_continuousOn hf)

private lemma continuousOn_matrix_mul {l m n : Type*} [Fintype m]
    {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m n ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ f t * g t) s := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp_rw [Matrix.mul_apply]
  refine continuousOn_finset_sum_real Finset.univ _ s fun r _ ↦ ?_
  exact ((continuous_apply r).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)).mul
    ((continuous_apply j).comp_continuousOn ((continuous_apply r).comp_continuousOn hg))

private lemma contDiffOn_one_of_hasDerivWithinAt_continuousOn {m n : Type*}
    [Fintype m] [Fintype n] {f f' : ℝ → Matrix m n ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t) (hf' : ContinuousOn f' s) :
    ContDiffOn ℝ 1 f s := by
  let gF : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let sF : NormedSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusNormedSpace
  have cF : @ContinuousSMul ℝ (Matrix m n ℝ) _ _ gF.toUniformSpace.toTopologicalSpace :=
    (@frobenius_top_eq_pi_top m n _ _).symm ▸ (inferInstance : ContinuousSMul ℝ (Matrix m n ℝ))
  have hfF : ∀ t ∈ s, @HasDerivWithinAt ℝ _ (Matrix m n ℝ) _ _
      gF.toUniformSpace.toTopologicalSpace cF f (f' t) s t :=
    fun t ht ↦ (@hasDerivWithinAt_matrix_top_iff_frob m n _ _ f (f' t) s t cF).mp (hf t ht)
  have hdiff : DifferentiableOn ℝ f s := fun t ht ↦
    @HasDerivWithinAt.differentiableWithinAt ℝ _ (Matrix m n ℝ) gF sF f (f' t) t s
      (by convert hfF t ht)
  have hdeq : Set.EqOn
      (@derivWithin ℝ _ (Matrix m n ℝ) _ _ gF.toUniformSpace.toTopologicalSpace f s) f' s :=
    fun t ht ↦ @HasDerivWithinAt.derivWithin ℝ _ (Matrix m n ℝ) gF sF f (f' t) t s
      (by convert hfF t ht) (hs t ht)
  have hcontF : @ContinuousOn ℝ (Matrix m n ℝ) _ gF.toUniformSpace.toTopologicalSpace f' s :=
    (@frobenius_top_eq_pi_top m n _ _).symm ▸ hf'
  have hcontD : @ContinuousOn ℝ (Matrix m n ℝ) _ gF.toUniformSpace.toTopologicalSpace
      (@derivWithin ℝ _ (Matrix m n ℝ) _ _ gF.toUniformSpace.toTopologicalSpace f s) s :=
    hcontF.congr hdeq
  exact (contDiffOn_one_iff_derivWithin hs).mpr ⟨hdiff, hcontD⟩

private lemma derivWithin_matrix_singleton {m n : Type*} (f : ℝ → Matrix m n ℝ) (t : ℝ) :
    derivWithin f {t} t = 0 := by
  refine derivWithin_zero_of_not_accPt ?_
  rw [Filter.principal_singleton, AccPt, Filter.neBot_iff, not_not, Filter.inf_eq_bot_iff]
  exact ⟨{t}ᶜ, self_mem_nhdsWithin, {t}, Filter.mem_pure.mpr rfl, by ext; simp⟩

private lemma frobenius_norm_of_transpose_mul_self_eq_one {n k : ℕ}
    {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) : ‖Q‖ = Real.sqrt k := by
  have hsq : ‖Q‖ ^ 2 = (k : ℝ) := by
    rw [← frobeniusSq_eq_frobenius_norm_sq, frobeniusSq_eq_trace_transpose_mul_self, hQ,
      Matrix.trace_one, Fintype.card_fin]
  exact ((Real.sqrt_eq_iff_mul_self_eq (Nat.cast_nonneg k) (norm_nonneg Q)).mpr
    (by simpa [sq] using hsq.symm)).symm

end MatrixCalculusBridge

/-! ### 2. Orthogonal Horizontalization via Linear Matrix ODE -/

section Horizontalization

private lemma skew_of_orthonormal_derivWithin {n k : ℕ} {T : ℝ} (hT : 0 < T)
    {V : ℝ → Matrix (Fin n) (Fin k) ℝ} (hVc : ContDiffOn ℝ 1 V (Set.Icc 0 T))
    (hVorth : ∀ t ∈ Set.Icc 0 T, (V t)ᵀ * V t = 1) :
    ∀ t ∈ Set.Icc 0 T,
      (-((V t)ᵀ * derivWithin V (Set.Icc 0 T) t))ᵀ +
        (-((V t)ᵀ * derivWithin V (Set.Icc 0 T) t)) = 0 := by
  let I : Set ℝ := Set.Icc 0 T
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  intro t ht
  have hVt := contDiffOn_one_matrix_hasDerivWithinAt hVc hI ht
  have hprod := hasDerivWithinAt_matrix_mul (hasDerivWithinAt_matrix_transpose hVt) hVt
  have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (1 : Matrix (Fin k) (Fin k) ℝ)) 0 I t :=
    hasDerivWithinAt_matrix_iff.mpr fun _ _ ↦ hasDerivWithinAt_const t I _
  have hzero : HasDerivWithinAt (fun x ↦ (V x)ᵀ * V x) 0 I t :=
    hconst.congr (fun x hx ↦ hVorth x hx) (hVorth t ht)
  have hsum : (derivWithin V I t)ᵀ * V t + (V t)ᵀ * derivWithin V I t = 0 :=
    (hasDerivWithinAt_matrix_derivWithin hprod (hI t ht)).symm.trans
      (hasDerivWithinAt_matrix_derivWithin hzero (hI t ht))
  calc (-((V t)ᵀ * derivWithin V I t))ᵀ + (-((V t)ᵀ * derivWithin V I t))
      = -((derivWithin V I t)ᵀ * V t + (V t)ᵀ * derivWithin V I t) := by
        rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose]; abel
    _ = 0 := by rw [hsum, neg_zero]

private lemma horizontalization_step_ode {k : ℕ} {a b : ℝ} (hab : a < b)
    {G : ℝ → Matrix (Fin k) (Fin k) ℝ} (hGc : Continuous G)
    (hGskew : ∀ t : ℝ, (G t)ᵀ + G t = 0)
    {M_G : ℝ≥0} (hGbound : ∀ t : ℝ, ‖G t‖ ≤ M_G)
    {U_end : Matrix (Fin k) (Fin k) ℝ} (hU_orth : U_endᵀ * U_end = 1)
    (hstep : (M_G : ℝ) * (Real.sqrt k + 1) * (b - a) ≤ 1) :
    ∃ V_step : ℝ → Matrix (Fin k) (Fin k) ℝ,
      V_step a = U_end ∧
      (∀ t ∈ Set.Icc a b, (V_step t)ᵀ * V_step t = 1) ∧
      (∀ t ∈ Set.Icc a b, HasDerivWithinAt V_step (G t * V_step t) (Set.Icc a b) t) := by
  let E := Matrix (Fin k) (Fin k) ℝ
  let f : ℝ → E → E := fun t U ↦ G t * U
  let L : ℝ≥0 := M_G * (⟨Real.sqrt k, Real.sqrt_nonneg _⟩ + 1)
  have hU_norm : ‖U_end‖ = Real.sqrt k := frobenius_norm_of_transpose_mul_self_eq_one hU_orth
  have hGcF : Continuous G := (@frobenius_top_eq_pi_top (Fin k) (Fin k) _ _).symm ▸ hGc
  let t₀ : Set.Icc a b := ⟨a, le_rfl, hab.le⟩
  have hPL : IsPicardLindelof f t₀ U_end 1 0 L M_G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _
      refine LipschitzOnWith.of_dist_le_mul fun U₁ _ U₂ _ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖G t * U₁ - G t * U₂‖ = ‖G t * (U₁ - U₂)‖ := by rw [← Matrix.mul_sub]
        _ ≤ ‖G t‖ * ‖U₁ - U₂‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (M_G : ℝ) * ‖U₁ - U₂‖ := mul_le_mul_of_nonneg_right (hGbound t) (norm_nonneg _)
    · intro U _; exact (hGcF.mul continuous_const).continuousOn
    · intro t _ U hU
      have hU1 : ‖U - U_end‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hU
      have hUb : ‖U‖ ≤ Real.sqrt k + 1 := by
        calc ‖U‖ = ‖(U - U_end) + U_end‖ := by simp
          _ ≤ ‖U - U_end‖ + ‖U_end‖ := norm_add_le _ _
          _ ≤ 1 + Real.sqrt k := add_le_add hU1 (le_of_eq hU_norm)
          _ = Real.sqrt k + 1 := add_comm _ _
      calc ‖G t * U‖ ≤ ‖G t‖ * ‖U‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (M_G : ℝ) * (Real.sqrt k + 1) := mul_le_mul (hGbound t) hUb (norm_nonneg U) M_G.2
        _ = (L : ℝ) := rfl
    · have hmax : max (b - (t₀ : ℝ)) ((t₀ : ℝ) - a) = b - a := by
        change max (b - a) (a - a) = b - a
        rw [sub_self, max_eq_left (sub_nonneg.mpr hab.le)]
      have hL : (L : ℝ) = (M_G : ℝ) * (Real.sqrt k + 1) := rfl
      simpa [hL, hmax] using hstep
  obtain ⟨V_step, hVa, hVdF⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have cF : @ContinuousSMul ℝ E _ _ (@Matrix.frobeniusNormedAddCommGroup (Fin k) (Fin k)
      ℝ _ _ _).toUniformSpace.toTopologicalSpace :=
    (@frobenius_top_eq_pi_top (Fin k) (Fin k) _ _).symm ▸ (inferInstance : ContinuousSMul ℝ E)
  have hVd : ∀ t ∈ Set.Icc a b, HasDerivWithinAt V_step (G t * V_step t) (Set.Icc a b) t :=
    fun t ht ↦ (@hasDerivWithinAt_matrix_top_iff_frob (Fin k) (Fin k) _ _ V_step
      (G t * V_step t) (Set.Icc a b) t cF).mpr (by convert hVdF t ht)
  have hVorth : ∀ t ∈ Set.Icc a b, (V_step t)ᵀ * V_step t = 1 := by
    let Φ : ℝ → E := fun t ↦ (V_step t)ᵀ * V_step t
    have hΦd : ∀ t ∈ Set.Icc a b, HasDerivWithinAt Φ 0 (Set.Icc a b) t := fun t ht ↦ by
      have h3 := hasDerivWithinAt_matrix_mul (hasDerivWithinAt_matrix_transpose (hVd t ht))
        (hVd t ht)
      have h0 : (G t * V_step t)ᵀ * V_step t + (V_step t)ᵀ * (G t * V_step t) = 0 := by
        dsimp only [E] at *
        calc (G t * V_step t)ᵀ * V_step t + (V_step t)ᵀ * (G t * V_step t)
            = (V_step t)ᵀ * ((G t)ᵀ + G t) * V_step t := by
              rw [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
                Matrix.mul_assoc, Matrix.mul_assoc]
          _ = 0 := by rw [hGskew t, Matrix.mul_zero, Matrix.zero_mul]
      rwa [h0] at h3
    have hΦ_const : ∀ t ∈ Set.Icc a b, Φ t = Φ a := fun t ht ↦ by
      ext i j
      exact constant_of_has_deriv_right_zero
        (fun x hx ↦ ((hasDerivWithinAt_matrix_iff.mp (hΦd x hx)) i j).continuousWithinAt)
        (fun x hx ↦ ((hasDerivWithinAt_matrix_iff.mp
          (hΦd x (Set.Ico_subset_Icc_self hx))) i j).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hx)) t ht
    exact fun t ht ↦ (hΦ_const t ht).trans (by dsimp only [Φ]; rw [hVa, hU_orth])
  exact ⟨V_step, hVa, hVorth, hVd⟩

private lemma horizontalization_glue_steps {k m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T)
    {G : ℝ → Matrix (Fin k) (Fin k) ℝ} (hGc : Continuous G)
    (hGskew : ∀ t : ℝ, (G t)ᵀ + G t = 0)
    {M_G : ℝ≥0} (hGbound : ∀ t : ℝ, ‖G t‖ ≤ M_G)
    (hstep : (M_G : ℝ) * (Real.sqrt k + 1) * (T / m) ≤ 1) :
    ∀ N : ℕ, N ≤ m →
      ∃ U_N : ℝ → Matrix (Fin k) (Fin k) ℝ,
        U_N 0 = 1 ∧
        (∀ t ∈ Set.Icc 0 ((N : ℝ) * (T / m)), (U_N t)ᵀ * U_N t = 1) ∧
        (0 < N → ∀ t ∈ Set.Icc 0 ((N : ℝ) * (T / m)),
          HasDerivWithinAt U_N (G t * U_N t) (Set.Icc 0 ((N : ℝ) * (T / m))) t) := by
  let δ : ℝ := T / m
  have hδ : 0 < δ := div_pos hT (Nat.cast_pos.mpr hm)
  let tpt : ℕ → ℝ := fun i ↦ (i : ℝ) * δ
  intro N
  induction N with
  | zero => exact fun _ ↦ ⟨fun _ ↦ 1, rfl, fun _ _ ↦ by simp, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
  | succ N ih =>
    intro hNm
    obtain ⟨U_N, hU0, hUorth, hUd⟩ := ih (Nat.le_of_succ_le hNm)
    let a : ℝ := tpt N
    let b : ℝ := tpt (N + 1)
    have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg N) hδ.le
    have hab : a < b := by dsimp only [a, b, tpt]; push_cast; linarith
    have hba_eq : b - a = δ := by dsimp only [a, b, tpt]; push_cast; ring
    have ha_mem : a ∈ Set.Icc 0 a := ⟨ha0, le_rfl⟩
    obtain ⟨V_step, hVa, hVorth, hVd⟩ := horizontalization_step_ode hab hGc hGskew hGbound
      (hUorth a ha_mem) (by simpa [hba_eq] using hstep)
    by_cases hN0 : N = 0
    · subst hN0
      have ha_zero : a = 0 := by simp [a, tpt]
      have hb_eq : ((0 + 1 : ℕ) : ℝ) * (T / m) = b := by simp [b, tpt, δ]
      refine ⟨V_step, by rw [← ha_zero, hVa, ha_zero, hU0], fun t ht ↦ ?_, fun _ t ht ↦ ?_⟩
      · rw [hb_eq] at ht; exact hVorth t (by simpa [ha_zero] using ht)
      · rw [hb_eq] at ht ⊢; simpa [ha_zero] using hVd t (by simpa [ha_zero] using ht)
    · have hUd_pos := hUd (Nat.pos_of_ne_zero hN0)
      let U_next : ℝ → Matrix (Fin k) (Fin k) ℝ := fun t ↦ if t ≤ a then U_N t else V_step t
      have hleft : Set.EqOn U_next U_N (Set.Icc 0 a) := fun t ht ↦ by simp [U_next, ht.2]
      have hright : Set.EqOn U_next V_step (Set.Icc a b) := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · simp [U_next, hVa]
        · simp [U_next, not_le.mpr hlt]
      have hIcc_union : Set.Icc 0 a ∪ Set.Icc a b = Set.Icc 0 b :=
        Set.Icc_union_Icc_eq_Icc ha0 hab.le
      have hb_eq : ((N + 1 : ℕ) : ℝ) * (T / m) = b := rfl
      refine ⟨U_next, by simp [U_next, ha0, hU0], fun t ht ↦ ?_, fun _ t ht ↦ ?_⟩
      · rw [hb_eq, ← hIcc_union] at ht
        rcases ht with ht1 | ht2
        · rw [hleft ht1]; exact hUorth t ht1
        · rw [hright ht2]; exact hVorth t ht2
      · rw [hb_eq] at ht ⊢
        rcases lt_trichotomy t a with hlt | rfl | hgt
        · have hsub_mem : Set.Icc 0 a ∈ nhdsWithin t (Set.Icc 0 b) :=
            Filter.mem_of_superset (inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hlt))
              fun _ hx ↦ ⟨hx.1.1, hx.2.le⟩
          have h1 := (hUd_pos t ⟨ht.1, hlt.le⟩).congr hleft (hleft ⟨ht.1, hlt.le⟩)
          rw [← hleft ⟨ht.1, hlt.le⟩] at h1
          exact h1.mono_of_mem_nhdsWithin hsub_mem
        · have h1 := (hUd_pos a ha_mem).congr hleft (hleft ha_mem)
          have h2 := (hVd a ⟨le_rfl, hab.le⟩).congr hright (hright ⟨le_rfl, hab.le⟩)
          rw [← hleft ha_mem] at h1
          rw [← hright ⟨le_rfl, hab.le⟩] at h2
          rw [← hIcc_union]; exact h1.union h2
        · have hsub_mem : Set.Icc a b ∈ nhdsWithin t (Set.Icc 0 b) :=
            Filter.mem_of_superset (inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds hgt))
              fun _ hx ↦ ⟨hx.2.le, hx.1.2⟩
          have h2 := (hVd t ⟨hgt.le, ht.2⟩).congr hright (hright ⟨hgt.le, ht.2⟩)
          rw [← hright ⟨hgt.le, ht.2⟩] at h2
          exact h2.mono_of_mem_nhdsWithin hsub_mem

/-- **Orthogonal Horizontalization (`subreg.tex:484-491`)**: Given a `C¹` orthonormal-column
frame curve `V : ℝ → ℝ^{n × k}` on `[0, T]` (`T ≥ 0`), there exists a `C¹` orthogonal-matrix
curve `U : ℝ → O(k)` on `[0, T]` such that `V_hor(t) = V(t) U(t)` is horizontal on `[0, T]`:
`(V(t) U(t))ᵀ (V(t) U(t))' = 0`. -/
theorem exists_orthogonal_horizontalization {n k : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {V : ℝ → Matrix (Fin n) (Fin k) ℝ} (hVc : ContDiffOn ℝ 1 V (Set.Icc 0 T))
    (hVorth : ∀ t ∈ Set.Icc 0 T, (V t)ᵀ * V t = 1) :
    ∃ U : ℝ → Matrix (Fin k) (Fin k) ℝ,
      ContDiffOn ℝ 1 U (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, (U t)ᵀ * U t = 1) ∧
      (∀ t ∈ Set.Icc 0 T,
        (V t * U t)ᵀ * derivWithin (fun s ↦ V s * U s) (Set.Icc 0 T) t = 0) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · refine ⟨fun _ ↦ 1, contDiffOn_const, fun _ _ ↦ by simp, fun t ht ↦ ?_⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rw [Set.Icc_self, derivWithin_matrix_singleton, Matrix.mul_zero]
  · let I : Set ℝ := Set.Icc 0 T
    have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hTpos
    let G₀ : ℝ → Matrix (Fin k) (Fin k) ℝ := fun t ↦ -((V t)ᵀ * derivWithin V I t)
    let G : ℝ → Matrix (Fin k) (Fin k) ℝ := fun t ↦ G₀ (Set.projIcc 0 T hTpos.le t)
    have hVcont : ContinuousOn V I :=
      (@frobenius_top_eq_pi_top (Fin n) (Fin k) _ _) ▸ hVc.continuousOn
    have hVdcont : ContinuousOn (derivWithin V I) I :=
      contDiffOn_one_matrix_continuousOn_derivWithin hVc hI
    have hG₀cont : ContinuousOn G₀ I := continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
        (continuousOn_matrix_mul (continuousOn_matrix_transpose hVcont) hVdcont))).neg
    have hGcont : Continuous G :=
      hG₀cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun t ↦ (Set.projIcc 0 T hTpos.le t).2
    have hG₀skew := skew_of_orthonormal_derivWithin hTpos hVc hVorth
    have hGskew : ∀ t : ℝ, (G t)ᵀ + G t = 0 :=
      fun t ↦ hG₀skew (Set.projIcc 0 T hTpos.le t) (Set.projIcc 0 T hTpos.le t).2
    have hG₀norm : ContinuousOn (fun t ↦ ‖G₀ t‖) I :=
      ((@frobenius_top_eq_pi_top (Fin k) (Fin k) _ _).symm ▸ hG₀cont).norm
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hG₀norm
    let M_G : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
    have hGbound : ∀ t : ℝ, ‖G t‖ ≤ M_G := fun t ↦
      (hM₀ ⟨(Set.projIcc 0 T hTpos.le t : ℝ), (Set.projIcc 0 T hTpos.le t).2, rfl⟩).trans
        (le_max_left _ _)
    let L : ℝ := (M_G : ℝ) * (Real.sqrt k + 1)
    let m : ℕ := Nat.ceil (L * T) + 1
    have hm : 1 ≤ m := Nat.le_add_left 1 _
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hstep : (M_G : ℝ) * (Real.sqrt k + 1) * (T / m) ≤ 1 := by
      have hceil : L * T ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (L * T)))
      exact (show (M_G : ℝ) * (Real.sqrt k + 1) * (T / m) = (L * T) / m from by ring).trans_le
        ((div_le_div_of_nonneg_right hceil hm_pos.le).trans_eq (div_self hm_ne))
    obtain ⟨U, _, hUorth, hUd⟩ :=
      horizontalization_glue_steps hm hTpos hGcont hGskew hGbound hstep m le_rfl
    rw [mul_div_cancel₀ T hm_ne] at hUorth hUd
    have hUd_pos : ∀ t ∈ I, HasDerivWithinAt U (G t * U t) I t := hUd hm
    have hGUcont : ContinuousOn (fun t ↦ G t * U t) I :=
      continuousOn_matrix_mul hGcont.continuousOn fun t ht ↦ (hUd_pos t ht).continuousWithinAt
    refine ⟨U, contDiffOn_one_of_hasDerivWithinAt_continuousOn hI hUd_pos hGUcont, hUorth, ?_⟩
    intro t ht
    have hderiv_eq : derivWithin (fun s ↦ V s * U s) I t =
        derivWithin V I t * U t + V t * (G t * U t) :=
      hasDerivWithinAt_matrix_derivWithin (hasDerivWithinAt_matrix_mul
        (contDiffOn_one_matrix_hasDerivWithinAt hVc hI ht) (hUd_pos t ht)) (hI t ht)
    rw [hderiv_eq, show G t = -((V t)ᵀ * derivWithin V I t) by
      simp [G, G₀, Set.projIcc_of_mem hTpos.le ht]]
    calc (V t * U t)ᵀ * (derivWithin V I t * U t + V t * (-((V t)ᵀ * derivWithin V I t) * U t))
        = (U t)ᵀ * ((V t)ᵀ * derivWithin V I t) * U t -
            (U t)ᵀ * (((V t)ᵀ * V t) * ((V t)ᵀ * derivWithin V I t)) * U t := by
          simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_assoc]
          abel
      _ = 0 := by rw [hVorth t ht, Matrix.one_mul, sub_self]

end Horizontalization

/-! ### 3. Subspace Embedding Theorem (Theorem 2, `subreg.tex:140-143`, `475-491`) -/

section SubspaceEmbedding

private lemma contDiffOn_one_matrix_mul {l m n : ℕ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {V : ℝ → Matrix (Fin l) (Fin m) ℝ} {U : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hVc : ContDiffOn ℝ 1 V I) (hUc : ContDiffOn ℝ 1 U I) :
    ContDiffOn ℝ 1 (fun t ↦ V t * U t) I ∧
      ∀ t ∈ I, derivWithin (fun s ↦ V s * U s) I t =
        derivWithin V I t * U t + V t * derivWithin U I t := by
  have hVcont : ContinuousOn V I :=
    (@frobenius_top_eq_pi_top (Fin l) (Fin m) _ _) ▸ hVc.continuousOn
  have hUcont : ContinuousOn U I :=
    (@frobenius_top_eq_pi_top (Fin m) (Fin n) _ _) ▸ hUc.continuousOn
  have hVdcont : ContinuousOn (derivWithin V I) I :=
    contDiffOn_one_matrix_continuousOn_derivWithin hVc hI
  have hUdcont : ContinuousOn (derivWithin U I) I :=
    contDiffOn_one_matrix_continuousOn_derivWithin hUc hI
  have hprod_deriv : ∀ t ∈ I, HasDerivWithinAt (fun s ↦ V s * U s)
      (derivWithin V I t * U t + V t * derivWithin U I t) I t := fun t ht ↦
    hasDerivWithinAt_matrix_mul (contDiffOn_one_matrix_hasDerivWithinAt hVc hI ht)
      (contDiffOn_one_matrix_hasDerivWithinAt hUc hI ht)
  have hprod_cont : ContinuousOn (fun t ↦ derivWithin V I t * U t + V t * derivWithin U I t) I :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
        (continuousOn_matrix_mul hVdcont hUcont))).add
        ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
          (continuousOn_matrix_mul hVcont hUdcont)))
  exact ⟨contDiffOn_one_of_hasDerivWithinAt_continuousOn hI hprod_deriv hprod_cont,
    fun t ht ↦ hasDerivWithinAt_matrix_derivWithin (hprod_deriv t ht) (hI t ht)⟩

private lemma frobeniusSq_derivWithin_horizontal_le {n k : ℕ} {I : Set ℝ}
    {V : ℝ → Matrix (Fin n) (Fin k) ℝ} {U : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {t : ℝ} (hV : (V t)ᵀ * V t = 1) (hU : (U t)ᵀ * U t = 1)
    (hderiv_eq : derivWithin (fun s ↦ V s * U s) I t =
      derivWithin V I t * U t + V t * derivWithin U I t)
    (hhor : (V t * U t)ᵀ * derivWithin (fun s ↦ V s * U s) I t = 0) :
    frobeniusSq (derivWithin (fun s ↦ V s * U s) I t) ≤ frobeniusSq (derivWithin V I t) := by
  have hUU : U t * (U t)ᵀ = 1 := mul_eq_one_comm.mp hU
  have hVV : (V t * (V t)ᵀ) * derivWithin (fun s ↦ V s * U s) I t = 0 := by
    calc (V t * (V t)ᵀ) * derivWithin (fun s ↦ V s * U s) I t
        = V t * ((U t * (U t)ᵀ) * (V t)ᵀ) * derivWithin (fun s ↦ V s * U s) I t := by
          rw [hUU, Matrix.one_mul]
      _ = (V t * U t) * ((V t * U t)ᵀ * derivWithin (fun s ↦ V s * U s) I t) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hhor, Matrix.mul_zero]
  have hproj_eq : derivWithin (fun s ↦ V s * U s) I t =
      ((1 - V t * (V t)ᵀ) * derivWithin V I t) * U t := by
    calc derivWithin (fun s ↦ V s * U s) I t
        = (1 - V t * (V t)ᵀ) * derivWithin (fun s ↦ V s * U s) I t := by
          rw [Matrix.sub_mul, Matrix.one_mul, hVV, sub_zero]
      _ = (1 - V t * (V t)ᵀ) * (derivWithin V I t * U t + V t * derivWithin U I t) := by
          rw [hderiv_eq]
      _ = ((1 - V t * (V t)ᵀ) * derivWithin V I t) * U t +
            ((1 - V t * (V t)ᵀ) * V t) * derivWithin U I t := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = ((1 - V t * (V t)ᵀ) * derivWithin V I t) * U t := by
          have hPV : (1 - V t * (V t)ᵀ) * V t = 0 := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
          rw [hPV, Matrix.zero_mul, add_zero]
  rw [hproj_eq, frobeniusSq_mul_orthogonal_right _ hUU]
  exact frobeniusSq_orthogonal_compl_proj hV _

private lemma matrix_eq_mul_of_subspace_le {n k r : ℕ}
    {Z : Matrix (Fin n) (Fin k) ℝ} {W : Matrix (Fin n) (Fin r) ℝ}
    (hsub : subspaceOfMatrix Z ≤ subspaceOfMatrix W) :
    ∃ M : Matrix (Fin r) (Fin k) ℝ, Z = W * M := by
  classical
  have hcol : ∀ j : Fin k, ∃ α : Fin r → ℝ, W *ᵥ α = Z.col j := fun j ↦ by
    have hj : Z.col j ∈ subspaceOfMatrix Z := by
      rw [mem_subspaceOfMatrix_iff]
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
    exact (mem_subspaceOfMatrix_iff).mp (hsub hj)
  let M : Matrix (Fin r) (Fin k) ℝ := Matrix.of fun row j ↦ (hcol j).choose row
  refine ⟨M, ?_⟩
  ext i j
  have hc := congrFun (hcol j).choose_spec i
  simpa [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hc.symm

private lemma orthProjector_eq_mul_transpose_of_orthonormal {n k : ℕ}
    {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) :
    orthProjector Q = Q * Qᵀ := by
  rw [orthProjector_def, hQ, inv_one, Matrix.mul_one]

private lemma subinterval_piece_geodesic {n k r : ℕ} (hkr : k < r) (hrn : r ≤ n) {T a b : ℝ}
    (hT : 0 < T) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {V V_hor : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hVhor_c : ContDiffOn ℝ 1 V_hor (Set.Icc 0 T))
    (hVhor_orth : ∀ t ∈ Set.Icc 0 T, (V_hor t)ᵀ * V_hor t = 1)
    (hVhor_hor : ∀ t ∈ Set.Icc 0 T, (V_hor t)ᵀ * derivWithin V_hor (Set.Icc 0 T) t = 0)
    (hproj_eq : ∀ t ∈ Set.Icc 0 T, V_hor t * (V_hor t)ᵀ = V t * (V t)ᵀ)
    (hspeed_le : ∀ t ∈ Set.Icc 0 T,
      frobeniusSq (derivWithin V_hor (Set.Icc 0 T) t) ≤
        frobeniusSq (derivWithin V (Set.Icc 0 T) t))
    {M_V : ℝ} (hMV_nonneg : 0 ≤ M_V)
    (hMV : ∀ t ∈ Set.Icc 0 T, ‖derivWithin V_hor (Set.Icc 0 T) t‖ ≤ M_V) :
    ∃ (s : ℝ) (W_piece : ℝ → Matrix (Fin n) (Fin r) ℝ),
      s ∈ Set.Icc a b ∧
      IsGrassmannGeodesicAt s W_piece ∧
      (∀ t, (W_piece t)ᵀ * W_piece t = 1) ∧
      (∀ t ∈ Set.Icc a b,
        (1 / 2 : ℝ) * frobeniusSq (W_piece t * (W_piece t)ᵀ - V t * (V t)ᵀ) -
          ((r : ℝ) - (k : ℝ)) / 2 ≤ 8 * (k : ℝ) * M_V ^ 2 * (b - a) ^ 2) ∧
      (∀ t ∈ Set.Icc a b,
        frobeniusSq (deriv W_piece t) ≤ frobeniusSq (derivWithin V (Set.Icc 0 T) t)) ∧
      (∀ t ∈ Set.Icc a b,
        frobeniusSq (derivWithin V (Set.Icc 0 T) t) ≠ 0 →
          frobeniusSq (deriv W_piece t) < frobeniusSq (derivWithin V (Set.Icc 0 T) t)) := by
  let I : Set ℝ := Set.Icc 0 T
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  have hsubI : Set.Icc a b ⊆ I := fun t ht ↦ ⟨ha0.trans ht.1, ht.2.trans hbT⟩
  have hd_cont : ContinuousOn (fun t ↦ frobeniusSq (derivWithin V_hor I t)) (Set.Icc a b) := by
    have h1 := (contDiffOn_one_matrix_continuousOn_derivWithin hVhor_c hI).mono hsubI
    simp_rw [frobeniusSq_def]
    refine continuousOn_finset_sum_real (Finset.univ : Finset (Fin n)) _ _ fun i _ ↦
      continuousOn_finset_sum_real (Finset.univ : Finset (Fin k)) _ _ fun j _ ↦
        ((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn h1)).pow 2
  obtain ⟨s, hs_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩ hd_cont
  have hsI : s ∈ I := hsubI hs_mem
  obtain ⟨Z, hZ_geo, hZs, hZds⟩ :=
    exists_geodesic_of_horizontal (V_hor s) (derivWithin V_hor I s)
      (hVhor_orth s hsI) (hVhor_hor s hsI) s
  obtain ⟨W_piece, hW_geo, hW_orth, hW_sub, _, _, hW_speed_le, hW_speed_lt⟩ :=
    lemma1_geodesic_embedding hkr hrn hZ_geo
  have hZ_speed_eq : ∀ t, frobeniusSq (deriv Z t) = frobeniusSq (derivWithin V_hor I s) :=
    fun t ↦ by rw [hZ_geo.frobeniusSq_deriv_eq_at t, hZds]
  have hZ_norm_deriv : ∀ t, ‖deriv Z t‖ ≤ M_V := fun t ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (deriv Z t)), ← frobeniusSq_eq_frobenius_norm_sq,
      hZ_speed_eq t, frobeniusSq_eq_frobenius_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact hMV s hsI
  have cF : @ContinuousSMul ℝ (Matrix (Fin n) (Fin k) ℝ) _ _
      (@Matrix.frobeniusNormedAddCommGroup (Fin n) (Fin k) ℝ _ _ _
        ).toUniformSpace.toTopologicalSpace :=
    (@frobenius_top_eq_pi_top (Fin n) (Fin k) _ _).symm ▸
      (inferInstance : ContinuousSMul ℝ (Matrix (Fin n) (Fin k) ℝ))
  have hg_deriv : ∀ t ∈ Set.Icc a b,
      @HasDerivWithinAt ℝ _ (Matrix (Fin n) (Fin k) ℝ) _ _
        (@Matrix.frobeniusNormedAddCommGroup (Fin n) (Fin k) ℝ _ _ _
          ).toUniformSpace.toTopologicalSpace
        cF (fun x ↦ Z x - V_hor x) (deriv Z t - derivWithin V_hor I t) (Set.Icc a b) t :=
    fun t ht ↦ ((@hasDerivWithinAt_matrix_top_iff_frob (Fin n) (Fin k) _ _
        Z (deriv Z t) (Set.Icc a b) t cF).mp
        ((hZ_geo.contDiff.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)).sub
      ((@hasDerivWithinAt_matrix_top_iff_frob (Fin n) (Fin k) _ _
        V_hor (derivWithin V_hor I t) (Set.Icc a b) t cF).mp
        ((contDiffOn_one_matrix_hasDerivWithinAt hVhor_c hI (hsubI ht)).mono hsubI))
  have hg_bound : ∀ t ∈ Set.Icc a b, ‖deriv Z t - derivWithin V_hor I t‖ ≤ 2 * M_V := fun t ht ↦
    (norm_sub_le _ _).trans (by
      linarith [hZ_norm_deriv t, hMV t (hsubI ht)])
  refine ⟨s, W_piece, hs_mem, hW_geo, hW_orth, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht hne ↦ ?_⟩
  · have hdiff_norm : ‖Z t - V_hor t‖ ≤ 2 * M_V * (b - a) := by
      have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        hg_deriv hg_bound hs_mem ht
      rw [show Z s - V_hor s = 0 from sub_eq_zero.mpr hZs, sub_zero] at hmvt
      have hts : ‖t - s‖ ≤ b - a := by
        rw [Real.norm_eq_abs, abs_sub_le_iff]
        constructor <;> linarith [ht.1, ht.2, hs_mem.1, hs_mem.2]
      exact hmvt.trans (mul_le_mul_of_nonneg_left hts (by positivity))
    have hdiff_sq : frobeniusSq (Z t - V_hor t) ≤ 4 * M_V ^ 2 * (b - a) ^ 2 := by
      rw [frobeniusSq_eq_frobenius_norm_sq]
      exact (pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2).trans_eq (by ring)
    obtain ⟨M, hZW⟩ := matrix_eq_mul_of_subspace_le (hW_sub t)
    have h1 := frobeniusSq_proj_embedding_le (V := V_hor t)
      (hZ_geo.transpose_mul_self t) (hW_orth t) hZW
    have h2 := frobeniusSq_proj_diff_le_of_matrix_diff (hZ_geo.transpose_mul_self t)
      (hVhor_orth t (hsubI ht))
    calc (1 / 2 : ℝ) * frobeniusSq (W_piece t * (W_piece t)ᵀ - V t * (V t)ᵀ) -
          ((r : ℝ) - (k : ℝ)) / 2
        = (1 / 2 : ℝ) * frobeniusSq (W_piece t * (W_piece t)ᵀ - V_hor t * (V_hor t)ᵀ) -
            ((r : ℝ) - (k : ℝ)) / 2 := by rw [hproj_eq t (hsubI ht)]
      _ ≤ (1 / 2 : ℝ) * frobeniusSq (Z t * (Z t)ᵀ - V_hor t * (V_hor t)ᵀ) := h1
      _ ≤ (1 / 2 : ℝ) * (4 * (k : ℝ) * frobeniusSq (Z t - V_hor t)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 8 * (k : ℝ) * M_V ^ 2 * (b - a) ^ 2 := by nlinarith
  · exact (hW_speed_le t).trans ((hZ_speed_eq t).le.trans
      ((hs_min ht).trans (hspeed_le t (hsubI ht))))
  · by_cases hZ0 : frobeniusSq (deriv Z t) = 0
    · have hVpos : 0 < frobeniusSq (derivWithin V I t) :=
        lt_of_le_of_ne (frobeniusSq_nonneg _) hne.symm
      rw [← hZ0] at hVpos
      exact (hW_speed_le t).trans_lt hVpos
    · exact (hW_speed_lt t hZ0).trans_le ((hZ_speed_eq t).le.trans
        ((hs_min ht).trans (hspeed_le t (hsubI ht))))

/-- **Subspace Embedding Theorem (Theorem 2, `subreg.tex:140-143`, `475-491`)**: Given a `C¹`
orthonormal-column curve `V : ℝ → ℝ^{n × k}` on `[0, T]` (`1 ≤ k < r ≤ n`, `0 < T`) and
tolerance `ε > 0`, constructs a uniform partition of `[0, T]` into `m ≥ 1` subintervals,
horizontal SVD Grassmann geodesics `W_pieces i` in `Gr(r, n)` centered at `s i ∈ [t_i, t_{i+1}]`,
and a piecewise continuous curve `W : ℝ → ℝ^{n × r}` satisfying `(W t)ᵀ W t = 1`,
`loss1 (W t) (V t) < ε`, and speed reduction `‖W_pieces i '(t)‖_F^2 ≤ ‖V'(t)‖_F^2`
(strict whenever `‖V'(t)‖_F^2 ≠ 0`). -/
theorem theorem2_subspace_embedding {n k r : ℕ} (hk : 1 ≤ k) (hkr : k < r) (hrn : r ≤ n)
    {T : ℝ} (hT : 0 < T) {V : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hVc : ContDiffOn ℝ 1 V (Set.Icc 0 T))
    (hVorth : ∀ t ∈ Set.Icc 0 T, (V t)ᵀ * V t = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (W_pieces : Fin m → ℝ → Matrix (Fin n) (Fin r) ℝ)
      (s : Fin m → ℝ) (W : ℝ → Matrix (Fin n) (Fin r) ℝ),
      let tpt : ℕ → ℝ := fun i ↦ (i : ℝ) * (T / m)
      (∀ i : Fin m, IsGrassmannGeodesicAt (s i) (W_pieces i)) ∧
      (∀ i : Fin m, s i ∈ Set.Icc (tpt i.1) (tpt (i.1 + 1))) ∧
      (∀ i : Fin m, ∀ t ∈ Set.Ico (tpt i.1) (tpt (i.1 + 1)), W t = W_pieces i t) ∧
      (∀ i : Fin m, ContinuousOn W (Set.Ico (tpt i.1) (tpt (i.1 + 1)))) ∧
      W T = W_pieces ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ T ∧
      (∀ t, (W t)ᵀ * W t = 1) ∧
      (∀ i : Fin m, ∀ t, (W_pieces i t)ᵀ * W_pieces i t = 1) ∧
      (∀ t ∈ Set.Icc 0 T, loss1 (W t) (V t) < ε) ∧
      (∀ t ∈ Set.Icc 0 T,
        (1 / 2 : ℝ) * frobeniusSq (W t * (W t)ᵀ - V t * (V t)ᵀ) -
          ((r : ℝ) - (k : ℝ)) / 2 < ε) ∧
      (∀ i : Fin m, ∀ t ∈ Set.Icc (tpt i.1) (tpt (i.1 + 1)),
        frobeniusSq (deriv (W_pieces i) t) ≤ frobeniusSq (derivWithin V (Set.Icc 0 T) t)) ∧
      (∀ i : Fin m, ∀ t ∈ Set.Icc (tpt i.1) (tpt (i.1 + 1)),
        frobeniusSq (derivWithin V (Set.Icc 0 T) t) ≠ 0 →
          frobeniusSq (deriv (W_pieces i) t) < frobeniusSq (derivWithin V (Set.Icc 0 T) t)) ∧
      (∀ i : Fin m, ∀ t ∈ Set.Ioo (tpt i.1) (tpt (i.1 + 1)),
        deriv W t = deriv (W_pieces i) t) := by
  let I : Set ℝ := Set.Icc 0 T
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  obtain ⟨U, hUc, hUorth, hhor⟩ := exists_orthogonal_horizontalization hT.le hVc hVorth
  let V_hor : ℝ → Matrix (Fin n) (Fin k) ℝ := fun t ↦ V t * U t
  obtain ⟨hVhor_c, hVhor_deriv⟩ := contDiffOn_one_matrix_mul hI hVc hUc
  have hVhor_orth : ∀ t ∈ I, (V_hor t)ᵀ * V_hor t = 1 := fun t ht ↦ by
    dsimp only [V_hor]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V t)ᵀ,
      hVorth t ht, Matrix.one_mul, hUorth t ht]
  have hproj_eq : ∀ t ∈ I, V_hor t * (V_hor t)ᵀ = V t * (V t)ᵀ := fun t ht ↦ by
    dsimp only [V_hor]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U t),
      mul_eq_one_comm.mp (hUorth t ht), Matrix.one_mul]
  have hspeed_le : ∀ t ∈ I,
      frobeniusSq (derivWithin V_hor I t) ≤ frobeniusSq (derivWithin V I t) :=
    fun t ht ↦ frobeniusSq_derivWithin_horizontal_le (hVorth t ht) (hUorth t ht)
      (hVhor_deriv t ht) (hhor t ht)
  have hVd_norm : ContinuousOn (fun t ↦ ‖derivWithin V_hor I t‖) I :=
    ((@frobenius_top_eq_pi_top (Fin n) (Fin k) _ _).symm ▸
      contDiffOn_one_matrix_continuousOn_derivWithin hVhor_c hI).norm
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hVd_norm
  let M_V : ℝ := max M₀ 1
  have hMV_pos : 0 < M_V := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hMV_bound : ∀ t ∈ I, ‖derivWithin V_hor I t‖ ≤ M_V := fun t ht ↦
    (hM₀ ⟨t, ht, rfl⟩).trans (le_max_left M₀ 1)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let target : ℝ := 8 * (k : ℝ) * M_V ^ 2 * T ^ 2 / ε
  have htarget_pos : 0 < target := by positivity
  let m : ℕ := Nat.ceil (Real.sqrt target) + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let δ : ℝ := T / m
  have hδ : 0 < δ := div_pos hT hm_pos
  let tpt : ℕ → ℝ := fun i ↦ (i : ℝ) * δ
  have herr : 8 * (k : ℝ) * M_V ^ 2 * δ ^ 2 < ε := by
    have hlt_sqrt : Real.sqrt target < m :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    have hlt_sq : target < (m : ℝ) ^ 2 :=
      (Real.sq_sqrt htarget_pos.le).symm.trans_lt
        (pow_lt_pow_left₀ hlt_sqrt (Real.sqrt_nonneg _) (by norm_num))
    calc 8 * (k : ℝ) * M_V ^ 2 * δ ^ 2
        = (target * ε) / (m : ℝ) ^ 2 := by dsimp only [target, δ]; field_simp [hε.ne', hm_ne]
      _ < ((m : ℝ) ^ 2 * ε) / (m : ℝ) ^ 2 :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt_sq hε) (sq_pos_of_pos hm_pos)
      _ = ε := mul_div_cancel_left₀ ε (sq_pos_of_pos hm_pos).ne'
  have hpiece : ∀ i : Fin m, ∃ (s_i : ℝ) (W_i : ℝ → Matrix (Fin n) (Fin r) ℝ),
      s_i ∈ Set.Icc (tpt i.1) (tpt (i.1 + 1)) ∧
      IsGrassmannGeodesicAt s_i W_i ∧
      (∀ t, (W_i t)ᵀ * W_i t = 1) ∧
      (∀ t ∈ Set.Icc (tpt i.1) (tpt (i.1 + 1)),
        (1 / 2 : ℝ) * frobeniusSq (W_i t * (W_i t)ᵀ - V t * (V t)ᵀ) -
          ((r : ℝ) - (k : ℝ)) / 2 < ε) ∧
      (∀ t ∈ Set.Icc (tpt i.1) (tpt (i.1 + 1)),
        frobeniusSq (deriv W_i t) ≤ frobeniusSq (derivWithin V I t)) ∧
      (∀ t ∈ Set.Icc (tpt i.1) (tpt (i.1 + 1)),
        frobeniusSq (derivWithin V I t) ≠ 0 →
          frobeniusSq (deriv W_i t) < frobeniusSq (derivWithin V I t)) := by
    intro i
    have ha0 : 0 ≤ tpt i.1 := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hab : tpt i.1 ≤ tpt (i.1 + 1) := by dsimp only [tpt]; push_cast; linarith
    have hbT : tpt (i.1 + 1) ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast i.2 : ((i.1 + 1 : ℕ) : ℝ) ≤ m)
        hδ.le).trans_eq (mul_div_cancel₀ T hm_ne)
    obtain ⟨s_i, W_i, hs_mem, hW_geo, hW_orth, hW_err, hW_sle, hW_slt⟩ :=
      subinterval_piece_geodesic hkr hrn hT ha0 hab hbT hVhor_c hVhor_orth hhor hproj_eq
        hspeed_le hMV_pos.le hMV_bound
    have hdiff_tpt : tpt (i.1 + 1) - tpt i.1 = δ := by dsimp only [tpt]; push_cast; ring
    exact ⟨s_i, W_i, hs_mem, hW_geo, hW_orth,
      fun t ht ↦ (hdiff_tpt ▸ hW_err t ht).trans_lt herr, hW_sle, hW_slt⟩
  choose s W_pieces hs_mem hW_geo hW_orth hW_err hW_sle hW_slt using hpiece
  let idx : ℝ → Fin m := fun t ↦ ⟨min (Nat.floor (t / δ)) (m - 1), by omega⟩
  let W : ℝ → Matrix (Fin n) (Fin r) ℝ := fun t ↦ W_pieces (idx t) t
  have hW_Ico : ∀ i : Fin m, ∀ t ∈ Set.Ico (tpt i.1) (tpt (i.1 + 1)), W t = W_pieces i t := by
    intro i t ht
    have hdiv_ge : (i.1 : ℝ) ≤ t / δ := (le_div_iff₀ hδ).mpr ht.1
    have hdiv_lt : t / δ < (i.1 : ℝ) + 1 := (div_lt_iff₀ hδ).mpr (by simpa [tpt] using ht.2)
    have hfl : Nat.floor (t / δ) = i.1 :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hdiv_ge)).mpr ⟨hdiv_ge, hdiv_lt⟩
    have hidx : idx t = i := Fin.ext (by simp [idx, hfl]; omega)
    simp [W, hidx]
  have hW_T : W T = W_pieces ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ T := by
    have hdiv : T / δ = m := by dsimp only [δ]; field_simp [hm_ne]
    have hfl : Nat.floor (T / δ) = m := by rw [hdiv, Nat.floor_natCast]
    exact congrArg (fun j ↦ W_pieces j T) (Fin.ext (by simp [idx, hfl]))
  have hW_proj_bound : ∀ t ∈ I,
      (1 / 2 : ℝ) * frobeniusSq (W t * (W t)ᵀ - V t * (V t)ᵀ) -
        ((r : ℝ) - (k : ℝ)) / 2 < ε := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with htEq | htT
    · rw [htEq, hW_T]
      have hmT' : tpt m = T := mul_div_cancel₀ T hm_ne
      refine hW_err ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ T ⟨hmT' ▸
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) hδ.le, ?_⟩
      rw [Nat.sub_add_cancel hm, hmT']
    · have hj_lt : Nat.floor (t / δ) < m := (Nat.floor_lt (div_nonneg ht.1 hδ.le)).mpr
        ((div_lt_iff₀ hδ).mpr (htT.trans_eq (mul_div_cancel₀ T hm_ne).symm))
      let i : Fin m := ⟨Nat.floor (t / δ), hj_lt⟩
      have hmem_Ico : t ∈ Set.Ico (tpt i.1) (tpt (i.1 + 1)) := by
        refine ⟨(le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht.1 hδ.le)), ?_⟩
        dsimp only [tpt, i]; push_cast
        exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
      rw [hW_Ico i t hmem_Ico]
      exact hW_err i t (Set.Ico_subset_Icc_self hmem_Ico)
  refine ⟨m, hm, W_pieces, s, W, hW_geo, hs_mem, hW_Ico, ?_, hW_T, ?_, hW_orth,
    ?_, hW_proj_bound, hW_sle, hW_slt, ?_⟩
  · intro i
    exact (((@frobenius_top_eq_pi_top (Fin n) (Fin r) _ _) ▸
      (hW_geo i).contDiff.continuous.continuousOn)).congr fun t ht ↦ hW_Ico i t ht
  · exact fun t ↦ hW_orth (idx t) t
  · intro t ht
    rw [loss1_def, orthProjector_eq_mul_transpose_of_orthonormal (hW_orth (idx t) t),
      orthProjector_eq_mul_transpose_of_orthonormal (hVorth t ht)]
    have hsym : frobeniusSq (V t * (V t)ᵀ - W t * (W t)ᵀ) =
        frobeniusSq (W t * (W t)ᵀ - V t * (V t)ᵀ) := by
      simp only [frobeniusSq_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.sub_apply]; ring
    exact hsym ▸ hW_proj_bound t ht
  · exact fun i t ht ↦ Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht)
        fun x hx ↦ hW_Ico i x (Set.Ioo_subset_Ico_self hx))

end SubspaceEmbedding

/-! ### 4. Concrete Appendix C Sphere-Curve Witness (`subreg.tex:524-531`) -/

section NonvacuityWitness

/-- Joint non-vacuity witness for Theorem 2 (`theorem2_subspace_embedding`) using the explicit
spherical curve `γ₁(t)` from Appendix C (`subreg.tex:524-531`) with `n = 3, k = 1, r = 2`,
`T = 1/2`, and `ε = 1/10`, verifying `γ₁ ∈ C¹`, `γ₁(t)ᵀ γ₁(t) = 1`, and non-zero speed
`‖γ₁'(1/4)‖_F^2 ≠ 0`. -/
theorem theorem2_nonvacuity_witness :
    let θ : ℝ → ℝ := fun t ↦ 7 * Real.pi * Real.cos (2 * Real.pi * t)
    let φ : ℝ → ℝ := fun t ↦ Real.pi / 2 + (Real.pi / 4) * Real.cos (2 * Real.pi * t)
    let γ₁ : ℝ → Matrix (Fin 3) (Fin 1) ℝ := fun t ↦
      !![Real.sin (θ t) * Real.sin (φ t); Real.cos (θ t) * Real.sin (φ t); Real.cos (φ t)]
    ContDiffOn ℝ 1 γ₁ (Set.Icc 0 (1 / 2)) ∧
    (∀ t ∈ Set.Icc 0 (1 / 2), (γ₁ t)ᵀ * γ₁ t = 1) ∧
    frobeniusSq (derivWithin γ₁ (Set.Icc 0 (1 / 2)) (1 / 4)) ≠ 0 ∧
    ∃ (m : ℕ) (_ : 1 ≤ m) (W_pieces : Fin m → ℝ → Matrix (Fin 3) (Fin 2) ℝ)
      (s : Fin m → ℝ) (W : ℝ → Matrix (Fin 3) (Fin 2) ℝ),
      let tpt : ℕ → ℝ := fun i ↦ (i : ℝ) * ((1 / 2 : ℝ) / m)
      (∀ i : Fin m, IsGrassmannGeodesicAt (s i) (W_pieces i)) ∧
      (∀ i : Fin m, s i ∈ Set.Icc (tpt i.1) (tpt (i.1 + 1))) ∧
      (∀ i : Fin m, ∀ t ∈ Set.Ico (tpt i.1) (tpt (i.1 + 1)), W t = W_pieces i t) ∧
      (∀ t, (W t)ᵀ * W t = 1) ∧
      (∀ t ∈ Set.Icc 0 (1 / 2), loss1 (W t) (γ₁ t) < (1 / 10 : ℝ)) ∧
      (∀ i : Fin m, ∀ t ∈ Set.Icc (tpt i.1) (tpt (i.1 + 1)),
        frobeniusSq (deriv (W_pieces i) t) ≤
          frobeniusSq (derivWithin γ₁ (Set.Icc 0 (1 / 2)) t)) ∧
      (∀ i : Fin m, ∀ t ∈ Set.Icc (tpt i.1) (tpt (i.1 + 1)),
        frobeniusSq (derivWithin γ₁ (Set.Icc 0 (1 / 2)) t) ≠ 0 →
          frobeniusSq (deriv (W_pieces i) t) <
            frobeniusSq (derivWithin γ₁ (Set.Icc 0 (1 / 2)) t)) := by
  let θ : ℝ → ℝ := fun t ↦ 7 * Real.pi * Real.cos (2 * Real.pi * t)
  let φ : ℝ → ℝ := fun t ↦ Real.pi / 2 + (Real.pi / 4) * Real.cos (2 * Real.pi * t)
  let γ₁ : ℝ → Matrix (Fin 3) (Fin 1) ℝ := fun t ↦
    !![Real.sin (θ t) * Real.sin (φ t); Real.cos (θ t) * Real.sin (φ t); Real.cos (φ t)]
  have hθ_c : ContDiff ℝ 1 θ :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hφ_c : ContDiff ℝ 1 φ := contDiff_const.add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hγ_decomp : γ₁ = fun t ↦
      (Real.sin (θ t) * Real.sin (φ t)) • !![1; 0; 0] +
      (Real.cos (θ t) * Real.sin (φ t)) • !![0; 1; 0] +
      (Real.cos (φ t)) • !![0; 0; 1] := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp [γ₁]
  have hγ_cont : ContDiffOn ℝ 1 γ₁ (Set.Icc 0 (1 / 2)) := by
    rw [hγ_decomp]
    exact ((((Real.contDiff_sin.comp hθ_c).mul (Real.contDiff_sin.comp hφ_c)).smul
      contDiff_const).add (((Real.contDiff_cos.comp hθ_c).mul (Real.contDiff_sin.comp
      hφ_c)).smul contDiff_const) |>.add ((Real.contDiff_cos.comp hφ_c).smul
      contDiff_const)).contDiffOn
  have hγ_orth : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), (γ₁ t)ᵀ * γ₁ t = 1 := by
    intro t _; ext i j; fin_cases i; fin_cases j
    simp [γ₁, Matrix.mul_apply, Fin.sum_univ_three]
    have h1 := Real.sin_sq_add_cos_sq (θ t)
    have h2 := Real.sin_sq_add_cos_sq (φ t)
    nlinarith [sq (Real.sin (θ t)), sq (Real.cos (θ t)), sq (Real.sin (φ t)), sq (Real.cos (φ t))]
  have hspeed_nz : frobeniusSq (derivWithin γ₁ (Set.Icc 0 (1 / 2)) (1 / 4)) ≠ 0 := by
    have h14 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hI : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) := uniqueDiffOn_Icc (by norm_num)
    have hd_00 := (hasDerivWithinAt_matrix_iff.mp
      (contDiffOn_one_matrix_hasDerivWithinAt hγ_cont hI h14)) 0 0
    have harg : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) (1 / 4) := by
      simpa using (hasDerivAt_id (1 / 4 : ℝ)).const_mul (2 * Real.pi)
    have hcarg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    have hθ_d : HasDerivAt θ (-14 * Real.pi ^ 2) (1 / 4) := by
      have hc := ((Real.hasDerivAt_cos (2 * Real.pi * (1 / 4 : ℝ))).comp (1 / 4) harg).const_mul
        (7 * Real.pi)
      rw [hcarg, Real.sin_pi_div_two] at hc; exact hc.congr_deriv (by ring)
    have hφ_d : HasDerivAt φ (-(Real.pi ^ 2 / 2)) (1 / 4) := by
      have hc := (((Real.hasDerivAt_cos (2 * Real.pi * (1 / 4 : ℝ))).comp (1 / 4) harg).const_mul
        (Real.pi / 4)).const_add (Real.pi / 2)
      rw [hcarg, Real.sin_pi_div_two] at hc; exact hc.congr_deriv (by ring)
    have hθv : θ (1 / 4 : ℝ) = 0 := by simp only [θ, hcarg, Real.cos_pi_div_two, mul_zero]
    have hφv : φ (1 / 4 : ℝ) = Real.pi / 2 := by
      simp only [φ, hcarg, Real.cos_pi_div_two, mul_zero, add_zero]
    have hsinθ : HasDerivAt (fun x ↦ Real.sin (θ x)) (-14 * Real.pi ^ 2) (1 / 4) := by
      have hs := (Real.hasDerivAt_sin (θ (1 / 4))).comp (1 / 4) hθ_d
      rw [hθv, Real.cos_zero] at hs; exact hs.congr_deriv (by ring)
    have hsinφ : HasDerivAt (fun x ↦ Real.sin (φ x)) 0 (1 / 4) := by
      have hs := (Real.hasDerivAt_sin (φ (1 / 4))).comp (1 / 4) hφ_d
      rw [hφv, Real.cos_pi_div_two] at hs; exact hs.congr_deriv (by ring)
    have h00_at : HasDerivAt (fun x ↦ γ₁ x 0 0) (-14 * Real.pi ^ 2) (1 / 4) := by
      have hm := hsinθ.mul hsinφ
      change HasDerivAt (fun x ↦ Real.sin (θ x) * Real.sin (φ x))
        (-14 * Real.pi ^ 2 * Real.sin (φ (1 / 4)) + Real.sin (θ (1 / 4)) * 0) (1 / 4) at hm
      rw [hφv, Real.sin_pi_div_two, hθv, Real.sin_zero] at hm; exact hm.congr_deriv (by ring)
    have h00_eq : derivWithin γ₁ (Set.Icc 0 (1 / 2)) (1 / 4) 0 0 = -14 * Real.pi ^ 2 :=
      (hd_00.derivWithin (hI (1 / 4) h14)).symm.trans
        (h00_at.hasDerivWithinAt.derivWithin (hI (1 / 4) h14))
    have hpos : 0 < frobeniusSq (derivWithin γ₁ (Set.Icc 0 (1 / 2)) (1 / 4)) := by
      rw [frobeniusSq_def, Fin.sum_univ_three]; simp only [Fin.sum_univ_one, h00_eq]
      positivity [Real.pi_pos]
    exact hpos.ne'
  obtain ⟨m, hm, W_pieces, s, W, hgeo, hs, hIco, _, _, hWorth, _, hloss, _, hsle, hslt, _⟩ :=
    theorem2_subspace_embedding (n := 3) (k := 1) (r := 2)
      le_rfl (by omega) (by omega) (by norm_num : (0 : ℝ) < 1 / 2) hγ_cont hγ_orth
      (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨hγ_cont, hγ_orth, hspeed_nz, m, hm, W_pieces, s, W,
    hgeo, hs, hIco, hWorth, hloss, hsle, hslt⟩

end NonvacuityWitness

end Papers.arxiv_2509_23249
