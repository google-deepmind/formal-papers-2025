module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Junca, Esteban Leiva,
   "Apprenticeship learning with prior beliefs using inverse optimization", arXiv:2505.21639
   (v2), https://arxiv.org/abs/2505.21639, DOI: https://doi.org/10.1007/s10994-026-07019-9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21639.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Euclidean Saddle Representation and Exact Gradients of the RLfD Lagrangian

This module formalizes the Euclidean $\ell_\infty$-$\ell_1$ convex-concave saddle-point
representation of the regularized apprenticeship-learning Lagrangian $\mathcal{L}((c, u), \mu)$,
its exact primal and dual Fréchet gradients (`main.tex` lines 379–387), and the duality-gap
equivalence between `minmaxGap` and `rlfdGap`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.21639».rlfdEuclidObj`: Euclidean-space representation of `rlfdLagrangian` on
  `EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)`.
* `Papers.«arxiv-2505.21639».convexOn_rlfdEuclidObj_left`,
  `Papers.«arxiv-2505.21639».concaveOn_rlfdEuclidObj_right`,
  `Papers.«arxiv-2505.21639».isLinfL1ConvexConcaveProblem_rlfdEuclidObj`: convexity in $(c, u)$,
  concavity in $\mu$, and $\ell_\infty$-$\ell_1$ convex-concave structure (`eq:convconc`).
* `Papers.«arxiv-2505.21639».hasGradientAt_rlfdEuclidObj_left`,
  `Papers.«arxiv-2505.21639».gradient_rlfdEuclidObj_left`,
  `Papers.«arxiv-2505.21639».hasGradientAt_rlfdEuclidObj_right`,
  `Papers.«arxiv-2505.21639».neg_gradient_rlfdEuclidObj_right`,
  `Papers.«arxiv-2505.21639».minmaxSaddleOp_rlfdEuclidObj_fst`,
  `Papers.«arxiv-2505.21639».ofLp_minmaxSaddleOp_rlfdEuclidObj_snd`: exact primal and dual
  gradients $g^{(c,u)}$ and $g^\mu$ (`main.tex` lines 381–387).
* `Papers.«arxiv-2505.21639».packCU_mem_linfBox_one_iff`,
  `Papers.«arxiv-2505.21639».unpack_mem_rlfdPrimalSet_iff`,
  `Papers.«arxiv-2505.21639».minmaxGap_rlfdEuclidObj_eq_rlfdGap`: domain and duality-gap bridges
  between `rlfdLagrangian` and `rlfdEuclidObj`.

## Source correspondence

* `main.tex` lines 356–368: regularized Lagrangian $\mathcal{L}((c,u),\mu)$ and min-max problem
  (`eq:newproblem`).
* `main.tex` lines 379–387: exact gradients $g^{(c,u)}$ and $g^\mu$ of $\mathcal{L}$.
* `main.tex` lines 829–837: $\ell_\infty$-$\ell_1$ convex-concave min-max representation
  (`eq:convconc`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_21639

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

section EuclideanLagrangianAndGradients

variable {S A : Type*}

/-- Euclidean-space representation of the regularized Lagrangian $\mathcal{L}((c,u), \mu)$ on
`EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)`. -/
def rlfdEuclidObj [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (x : EuclideanSpace ℝ ((S × A) ⊕ S))
    (y : EuclideanSpace ℝ (S × A)) : ℝ :=
  rlfdLagrangian P γ α cHat μE (unpackC x, unpackU x) (WithLp.ofLp y)

theorem rlfdEuclidObj_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (x : EuclideanSpace ℝ ((S × A) ⊕ S))
    (y : EuclideanSpace ℝ (S × A)) :
    rlfdEuclidObj P γ α cHat μE x y =
      rlfdLagrangian P γ α cHat μE (unpackC x, unpackU x) (WithLp.ofLp y) := by rfl

@[simp]
theorem rlfdEuclidObj_apply [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (x : EuclideanSpace ℝ ((S × A) ⊕ S))
    (y : EuclideanSpace ℝ (S × A)) :
    rlfdEuclidObj P γ α cHat μE x y =
      rlfdLagrangian P γ α cHat μE (unpackC x, unpackU x) (WithLp.ofLp y) := by rfl

private lemma rlfdEuclidObj_eq_sums [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (x : EuclideanSpace ℝ ((S × A) ⊕ S))
    (y : EuclideanSpace ℝ (S × A)) :
    rlfdEuclidObj P γ α cHat μE x y =
      α * (∑ sa : S × A, (x (Sum.inl sa) - cHat sa) ^ 2) +
        (∑ sa : S × A, (μE sa - y sa) * x (Sum.inl sa)) +
        ∑ s : S, lagrangianGradU P γ μE (WithLp.ofLp y) s * x (Sum.inr s) := by
  rw [rlfdEuclidObj_apply, rlfdLagrangian_apply, EuclideanSpace.real_norm_sq_eq]
  simp only [Pi.sub_apply, unpackC_apply, unpackU_apply, dotProduct, mulVec,
    transpose_apply, lagrangianGradU_apply]
  have hterm :
      ∑ sa : S × A, (μE sa - y sa) *
          (x (Sum.inl sa) - ∑ s : S, mdpNormFlowMatrix P γ s sa * x (Sum.inr s)) =
        (∑ sa : S × A, (μE sa - y sa) * x (Sum.inl sa)) +
          ∑ s : S,
            ((∑ sa : S × A, mdpNormFlowMatrix P γ s sa * y sa) -
              ∑ sa : S × A, mdpNormFlowMatrix P γ s sa * μE sa) * x (Sum.inr s) := by
    have hsplit :
        ∑ sa : S × A, (μE sa - y sa) *
            (x (Sum.inl sa) - ∑ s : S, mdpNormFlowMatrix P γ s sa * x (Sum.inr s)) =
          (∑ sa : S × A, (μE sa - y sa) * x (Sum.inl sa)) -
            ∑ sa : S × A, (μE sa - y sa) *
              ∑ s : S, mdpNormFlowMatrix P γ s sa * x (Sum.inr s) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun sa _ ↦ by ring
    have hswap :
        ∑ sa : S × A, (μE sa - y sa) *
            ∑ s : S, mdpNormFlowMatrix P γ s sa * x (Sum.inr s) =
          ∑ s : S,
            ((∑ sa : S × A, mdpNormFlowMatrix P γ s sa * μE sa) -
              ∑ sa : S × A, mdpNormFlowMatrix P γ s sa * y sa) * x (Sum.inr s) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun sa _ ↦ by ring
    rw [hsplit, hswap, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hterm, add_assoc]

private lemma rlfdEuclidObj_eq_sub_sum_y [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (x : EuclideanSpace ℝ ((S × A) ⊕ S))
    (y : EuclideanSpace ℝ (S × A)) :
    rlfdEuclidObj P γ α cHat μE x y =
      (α * ‖WithLp.toLp 2 (unpackC x - cHat)‖ ^ 2 +
          μE ⬝ᵥ lagrangianGradMu P γ (unpackC x) (unpackU x)) -
        ∑ sa : S × A, y sa * lagrangianGradMu P γ (unpackC x) (unpackU x) sa := by
  rw [rlfdEuclidObj_apply, rlfdLagrangian_apply]
  simp only [lagrangianGradMu_apply, dotProduct, Pi.sub_apply]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun sa _ ↦ by ring

private def prodLpFstCLM (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℝ] E₁ :=
  { toFun := fun z ↦ z.fst
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂) }

private def prodLpSndCLM (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℝ] E₂ :=
  { toFun := fun z ↦ z.snd
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂) }

private lemma differentiable_rlfdEuclidObj [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) :
    Differentiable ℝ
      (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
        rlfdEuclidObj P γ α cHat μE z.fst z.snd) := by
  have hfst : ∀ i : (S × A) ⊕ S,
      Differentiable ℝ
        (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
          z.fst i) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (prodLpFstCLM _ _)).differentiable
  have hsnd : ∀ sa : S × A,
      Differentiable ℝ
        (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
          z.snd sa) := fun sa ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) sa).comp (prodLpSndCLM _ _)).differentiable
  have heq :
      (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
        rlfdEuclidObj P γ α cHat μE z.fst z.snd) =
      fun z ↦
        α * (∑ sa : S × A, (z.fst (Sum.inl sa) - cHat sa) ^ 2) +
          (∑ sa : S × A, (μE sa - z.snd sa) * z.fst (Sum.inl sa)) +
          ∑ s : S,
            ((∑ sa : S × A, mdpNormFlowMatrix P γ s sa * z.snd sa) -
              ∑ sa : S × A, mdpNormFlowMatrix P γ s sa * μE sa) * z.fst (Sum.inr s) := by
    ext z
    rw [rlfdEuclidObj_eq_sums]
    simp only [lagrangianGradU_apply, mulVec, dotProduct]
  rw [heq]
  refine ((Differentiable.const_mul ?_ α).add ?_).add ?_
  · exact Differentiable.fun_sum fun sa _ ↦
      ((hfst (Sum.inl sa)).sub (differentiable_const _)).pow 2
  · exact Differentiable.fun_sum fun sa _ ↦
      ((differentiable_const _).sub (hsnd sa)).mul (hfst (Sum.inl sa))
  · exact Differentiable.fun_sum fun s _ ↦
      ((Differentiable.fun_sum fun sa _ ↦ (hsnd sa).const_mul _).sub
        (differentiable_const _)).mul (hfst (Sum.inr s))

/-- Convexity of `rlfdEuclidObj` in the primal variable $x = (c, u)$ when $\alpha \ge 0$. -/
theorem convexOn_rlfdEuclidObj_left [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ)
    {α : ℝ} (hα : 0 ≤ α) (cHat μE : S × A → ℝ) (y : EuclideanSpace ℝ (S × A)) :
    ConvexOn ℝ Set.univ (fun x ↦ rlfdEuclidObj P γ α cHat μE x y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [rlfdEuclidObj_eq_sums, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsq : ∀ sa : S × A,
      (a * x₁ (Sum.inl sa) + b * x₂ (Sum.inl sa) - cHat sa) ^ 2 ≤
        a * (x₁ (Sum.inl sa) - cHat sa) ^ 2 + b * (x₂ (Sum.inl sa) - cHat sa) ^ 2 := by
    intro sa
    have hc : a * x₁ (Sum.inl sa) + b * x₂ (Sum.inl sa) - cHat sa =
        a * (x₁ (Sum.inl sa) - cHat sa) + b * (x₂ (Sum.inl sa) - cHat sa) := by
      calc
        a * x₁ (Sum.inl sa) + b * x₂ (Sum.inl sa) - cHat sa
          = a * x₁ (Sum.inl sa) + b * x₂ (Sum.inl sa) - (a + b) * cHat sa := by
            rw [hab, one_mul]
        _ = a * (x₁ (Sum.inl sa) - cHat sa) + b * (x₂ (Sum.inl sa) - cHat sa) := by ring
    rw [hc]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x₁ (Sum.inl sa) - x₂ (Sum.inl sa)))]
  have hsum_sq :
      ∑ sa : S × A, (a * x₁ (Sum.inl sa) + b * x₂ (Sum.inl sa) - cHat sa) ^ 2 ≤
        a * (∑ sa : S × A, (x₁ (Sum.inl sa) - cHat sa) ^ 2) +
          b * (∑ sa : S × A, (x₂ (Sum.inl sa) - cHat sa) ^ 2) := by
    calc
      ∑ sa : S × A, (a * x₁ (Sum.inl sa) + b * x₂ (Sum.inl sa) - cHat sa) ^ 2
        ≤ ∑ sa : S × A, (a * (x₁ (Sum.inl sa) - cHat sa) ^ 2 +
            b * (x₂ (Sum.inl sa) - cHat sa) ^ 2) := Finset.sum_le_sum fun sa _ ↦ hsq sa
      _ = a * (∑ sa : S × A, (x₁ (Sum.inl sa) - cHat sa) ^ 2) +
            b * (∑ sa : S × A, (x₂ (Sum.inl sa) - cHat sa) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hlin1 :
      ∑ sa : S × A, (μE sa - y sa) * (a * x₁ (Sum.inl sa) + b * x₂ (Sum.inl sa)) =
        a * (∑ sa : S × A, (μE sa - y sa) * x₁ (Sum.inl sa)) +
          b * (∑ sa : S × A, (μE sa - y sa) * x₂ (Sum.inl sa)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun sa _ ↦ by ring
  have hlin2 :
      ∑ s : S, lagrangianGradU P γ μE (WithLp.ofLp y) s *
          (a * x₁ (Sum.inr s) + b * x₂ (Sum.inr s)) =
        a * (∑ s : S, lagrangianGradU P γ μE (WithLp.ofLp y) s * x₁ (Sum.inr s)) +
          b * (∑ s : S, lagrangianGradU P γ μE (WithLp.ofLp y) s * x₂ (Sum.inr s)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hlin1, hlin2]
  nlinarith

/-- Concavity (in fact affinity) of `rlfdEuclidObj` in the dual variable $y = \mu$. -/
theorem concaveOn_rlfdEuclidObj_right [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (x : EuclideanSpace ℝ ((S × A) ⊕ S)) :
    ConcaveOn ℝ Set.univ (fun y ↦ rlfdEuclidObj P γ α cHat μE x y) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  simp only [rlfdEuclidObj_eq_sub_sum_y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlin :
      ∑ sa : S × A, (a * y₁ sa + b * y₂ sa) * lagrangianGradMu P γ (unpackC x) (unpackU x) sa =
        a * (∑ sa : S × A, y₁ sa * lagrangianGradMu P γ (unpackC x) (unpackU x) sa) +
          b * (∑ sa : S × A, y₂ sa * lagrangianGradMu P γ (unpackC x) (unpackU x) sa) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun sa _ ↦ by ring
  rw [hlin]
  set C := α * ‖WithLp.toLp 2 (unpackC x - cHat)‖ ^ 2 +
    μE ⬝ᵥ lagrangianGradMu P γ (unpackC x) (unpackU x)
  have hC : a * C + b * C = C := by rw [← add_mul, hab, one_mul]
  linarith

/-- `rlfdEuclidObj` defines an $\ell_\infty$-$\ell_1$ convex-concave min-max problem with box
radius $b = 1$ whenever $\alpha \ge 0$. -/
theorem isLinfL1ConvexConcaveProblem_rlfdEuclidObj [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (γ : ℝ) {α : ℝ} (hα : 0 ≤ α) (cHat μE : S × A → ℝ) :
    IsLinfL1ConvexConcaveProblem 1 (rlfdEuclidObj P γ α cHat μE) := by
  rw [isLinfL1ConvexConcaveProblem_iff]
  exact ⟨zero_le_one, differentiable_rlfdEuclidObj P γ α cHat μE,
    fun y ↦ convexOn_rlfdEuclidObj_left P γ hα cHat μE y,
    fun x ↦ concaveOn_rlfdEuclidObj_right P γ α cHat μE x⟩

/-- Exact primal Fréchet gradient $\nabla_{(c,u)} \mathcal{L}((c,u), \mu) = g^{(c,u)}((c,u), \mu)$
(`main.tex` lines 381–384). -/
theorem hasGradientAt_rlfdEuclidObj_left [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (x : EuclideanSpace ℝ ((S × A) ⊕ S))
    (y : EuclideanSpace ℝ (S × A)) :
    HasGradientAt (fun x' ↦ rlfdEuclidObj P γ α cHat μE x' y)
      (lagrangianGradCU P γ α cHat μE (unpackC x) (WithLp.ofLp y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq :
      HasFDerivAt
        (fun x' : EuclideanSpace ℝ ((S × A) ⊕ S) ↦ ∑ sa : S × A, (x' (Sum.inl sa) - cHat sa) ^ 2)
        (∑ sa : S × A, (2 * (x (Sum.inl sa) - cHat sa)) •
          EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl sa)) x :=
    HasFDerivAt.fun_sum fun sa _ ↦ by
      have hsub : HasFDerivAt
          (fun x' : EuclideanSpace ℝ ((S × A) ⊕ S) ↦ x' (Sum.inl sa) - cHat sa)
          (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl sa)) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl sa)).hasFDerivAt).sub_const (cHat sa)
      simpa [mul_comm] using hsub.pow 2
  have hsum1 := hsq.const_mul α
  have hsum2 :
      HasFDerivAt
        (fun x' : EuclideanSpace ℝ ((S × A) ⊕ S) ↦
          ∑ sa : S × A, (μE sa - y sa) * x' (Sum.inl sa))
        (∑ sa : S × A, (μE sa - y sa) • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl sa)) x :=
    HasFDerivAt.fun_sum fun sa _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl sa)).hasFDerivAt).const_mul (μE sa - y sa)
  have hsum3 :
      HasFDerivAt
        (fun x' : EuclideanSpace ℝ ((S × A) ⊕ S) ↦
          ∑ s : S, lagrangianGradU P γ μE (WithLp.ofLp y) s * x' (Sum.inr s))
        (∑ s : S, lagrangianGradU P γ μE (WithLp.ofLp y) s •
          EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr s)) x :=
    HasFDerivAt.fun_sum fun s _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr s)).hasFDerivAt).const_mul _
  have htot := (hsum1.add hsum2).add hsum3
  have hfun : (fun x' ↦ rlfdEuclidObj P γ α cHat μE x' y) =
      fun x' ↦
        α * (∑ sa : S × A, (x' (Sum.inl sa) - cHat sa) ^ 2) +
          (∑ sa : S × A, (μE sa - y sa) * x' (Sum.inl sa)) +
          ∑ s : S, lagrangianGradU P γ μE (WithLp.ofLp y) s * x' (Sum.inr s) :=
    funext fun x' ↦ rlfdEuclidObj_eq_sums P γ α cHat μE x' y
  rw [hfun]
  convert htot using 1
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fintype.sum_sum_type, add_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, smul_eq_mul, lagrangianGradCU_def,
    packCU_inl, packCU_inr, lagrangianGradC_apply, unpackC_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun sa _ ↦ by ring
  · exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Primal Euclidean gradient formula for `rlfdEuclidObj` (`main.tex` lines 381–384). -/
theorem gradient_rlfdEuclidObj_left [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (x : EuclideanSpace ℝ ((S × A) ⊕ S))
    (y : EuclideanSpace ℝ (S × A)) :
    gradient (fun x' ↦ rlfdEuclidObj P γ α cHat μE x' y) x =
      lagrangianGradCU P γ α cHat μE (unpackC x) (WithLp.ofLp y) :=
  (hasGradientAt_rlfdEuclidObj_left P γ α cHat μE x y).gradient

/-- Exact dual Fréchet gradient $\nabla_\mu \mathcal{L}((c,u), \mu) = -g^\mu((c,u), \mu)$
(`main.tex` lines 385–386). -/
theorem hasGradientAt_rlfdEuclidObj_right [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (x : EuclideanSpace ℝ ((S × A) ⊕ S))
    (y : EuclideanSpace ℝ (S × A)) :
    HasGradientAt (fun y' ↦ rlfdEuclidObj P γ α cHat μE x y')
      (-WithLp.toLp 2 (lagrangianGradMu P γ (unpackC x) (unpackU x))) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum :
      HasFDerivAt
        (fun y' : EuclideanSpace ℝ (S × A) ↦
          ∑ sa : S × A, y' sa * lagrangianGradMu P γ (unpackC x) (unpackU x) sa)
        (∑ sa : S × A,
          lagrangianGradMu P γ (unpackC x) (unpackU x) sa •
            EuclideanSpace.proj (𝕜 := ℝ) sa) y :=
    HasFDerivAt.fun_sum fun sa _ ↦ by
      simpa [mul_comm] using
        ((EuclideanSpace.proj (𝕜 := ℝ) sa).hasFDerivAt).const_mul
          (lagrangianGradMu P γ (unpackC x) (unpackU x) sa)
  have htot := (hasFDerivAt_const
    (α * ‖WithLp.toLp 2 (unpackC x - cHat)‖ ^ 2 +
      μE ⬝ᵥ lagrangianGradMu P γ (unpackC x) (unpackU x)) y).sub hsum
  have hfun : (fun y' ↦ rlfdEuclidObj P γ α cHat μE x y') =
      fun y' ↦
        (α * ‖WithLp.toLp 2 (unpackC x - cHat)‖ ^ 2 +
          μE ⬝ᵥ lagrangianGradMu P γ (unpackC x) (unpackU x)) -
          ∑ sa : S × A, y' sa * lagrangianGradMu P γ (unpackC x) (unpackU x) sa :=
    funext fun y' ↦ rlfdEuclidObj_eq_sub_sum_y P γ α cHat μE x y'
  rw [hfun]
  convert htot using 1
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, PiLp.neg_apply, zero_sub, ← Finset.sum_neg_distrib, FunLike.coe_sum,
    Finset.sum_apply, neg_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun sa _ ↦ by ring

/-- Dual descent direction $-\nabla_\mu \mathcal{L}((c,u), \mu) = g^\mu((c,u), \mu)$
(`main.tex` lines 385–386). -/
theorem neg_gradient_rlfdEuclidObj_right [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (x : EuclideanSpace ℝ ((S × A) ⊕ S))
    (y : EuclideanSpace ℝ (S × A)) :
    -gradient (fun y' ↦ rlfdEuclidObj P γ α cHat μE x y') y =
      WithLp.toLp 2 (lagrangianGradMu P γ (unpackC x) (unpackU x)) := by
  rw [(hasGradientAt_rlfdEuclidObj_right P γ α cHat μE x y).gradient, neg_neg]

/-- First block of `minmaxSaddleOp` for `rlfdEuclidObj` equals `lagrangianGradCU`. -/
theorem minmaxSaddleOp_rlfdEuclidObj_fst [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A))) :
    (minmaxSaddleOp (rlfdEuclidObj P γ α cHat μE) z).fst =
      lagrangianGradCU P γ α cHat μE (unpackC z.fst) (WithLp.ofLp z.snd) := by
  rw [minmaxSaddleOp_fst, gradient_rlfdEuclidObj_left]

/-- Second block of `minmaxSaddleOp` for `rlfdEuclidObj` equals `lagrangianGradMu`. -/
theorem ofLp_minmaxSaddleOp_rlfdEuclidObj_snd [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (γ α : ℝ) (cHat μE : S × A → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A))) :
    WithLp.ofLp (minmaxSaddleOp (rlfdEuclidObj P γ α cHat μE) z).snd =
      lagrangianGradMu P γ (unpackC z.fst) (unpackU z.fst) := by
  rw [minmaxSaddleOp_snd, neg_gradient_rlfdEuclidObj_right]

/-- Membership equivalence between `packCU c u ∈ linfBox _ 1` and `(c, u) ∈ rlfdPrimalSet`. -/
theorem packCU_mem_linfBox_one_iff [Fintype S] [Fintype A] (c : S × A → ℝ) (u : S → ℝ) :
    packCU c u ∈ linfBox ((S × A) ⊕ S) 1 ↔
      (c, u) ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) := by
  rw [mem_linfBox_iff, mem_rlfdPrimalSet_iff, Metric.mem_closedBall, Metric.mem_closedBall,
    dist_zero_right, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
    pi_norm_le_iff_of_nonneg zero_le_one]
  constructor
  · intro h
    exact ⟨fun sa ↦ by simpa [Real.norm_eq_abs] using h (Sum.inl sa),
      fun s ↦ by simpa [Real.norm_eq_abs] using h (Sum.inr s)⟩
  · rintro ⟨hc, hu⟩ i
    cases i with
    | inl sa => simpa [Real.norm_eq_abs] using hc sa
    | inr s => simpa [Real.norm_eq_abs] using hu s

/-- Membership equivalence between `(unpackC x, unpackU x) ∈ rlfdPrimalSet` and
`x ∈ linfBox _ 1`. -/
theorem unpack_mem_rlfdPrimalSet_iff [Fintype S] [Fintype A]
    (x : EuclideanSpace ℝ ((S × A) ⊕ S)) :
    (unpackC x, unpackU x) ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) ↔
      x ∈ linfBox ((S × A) ⊕ S) 1 := by
  simpa [packCU_unpack] using (packCU_mem_linfBox_one_iff (unpackC x) (unpackU x)).symm

/-- Exact identity bridging the Euclidean min-max duality gap `minmaxGap 1 (rlfdEuclidObj ...)`
and the RLfD duality gap `rlfdGap`. -/
theorem minmaxGap_rlfdEuclidObj_eq_rlfdGap [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (γ α : ℝ) (cHat μE c : S × A → ℝ) (u : S → ℝ) (μ : S × A → ℝ) :
    minmaxGap 1 (rlfdEuclidObj P γ α cHat μE)
        (WithLp.toLp 2 (packCU c u, WithLp.toLp 2 μ)) =
      rlfdGap P γ α cHat μE (c, u) μ := by
  rw [minmaxGap_def, rlfdGap_def]
  have hsup :
      (fun y' ↦ rlfdEuclidObj P γ α cHat μE (packCU c u) y') '' euclidSimplex (S × A) =
        rlfdLagrangian P γ α cHat μE (c, u) '' {μ' : S × A → ℝ | IsProbDist μ'} := by
    ext r
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact ⟨WithLp.ofLp y', mem_euclidSimplex_iff.mp hy', by simp⟩
    · rintro ⟨μ', hμ', rfl⟩
      exact ⟨WithLp.toLp 2 μ', mem_euclidSimplex_iff.mpr hμ', by simp⟩
  have hinf :
      (fun x' ↦ rlfdEuclidObj P γ α cHat μE x' (WithLp.toLp 2 μ)) ''
          linfBox ((S × A) ⊕ S) 1 =
        (fun cu' ↦ rlfdLagrangian P γ α cHat μE cu' μ) ''
          (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) := by
    ext r
    constructor
    · rintro ⟨x', hx', rfl⟩
      exact ⟨(unpackC x', unpackU x'), (unpack_mem_rlfdPrimalSet_iff x').mpr hx', by simp⟩
    · rintro ⟨⟨c', u'⟩, hcu', rfl⟩
      exact ⟨packCU c' u', (packCU_mem_linfBox_one_iff c' u').mpr hcu', by simp⟩
  change sSup ((fun y' ↦ rlfdEuclidObj P γ α cHat μE (packCU c u) y') '' euclidSimplex (S × A)) -
      sInf ((fun x' ↦ rlfdEuclidObj P γ α cHat μE x' (WithLp.toLp 2 μ)) ''
        linfBox ((S × A) ⊕ S) 1) = _
  rw [hsup, hinf]

end EuclideanLagrangianAndGradients

end Papers.arxiv_2505_21639

end
