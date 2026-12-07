module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Yuehaw Khoo, Lexing
   Ying, "Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State",
   arXiv:2512.03333 (v2), https://arxiv.org/abs/2512.03333. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03333.ClassicalShadowProtocol
public import Papers.arxiv_2512_03333.ShadowVariance

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Moments.Pi

/-!
# Local Observable Decompositions, Median-of-Means, and Sketch Estimation Accuracy

This module formalizes local-observable decompositions, Median-of-Means concentration, and the
classical
shadow sketch-estimation accuracy bound from
`arXiv:2512.03333v2` (`sn-article.tex:610–666`).

## Source correspondence

* `sn-article.tex`: `\label{assumption: sketch tensor assumption}` (L556–562),
  `\label{eqn: true sketch}` and `\label{eqn: approximated sketch}` (L586–607), and
  `\label{prop: classical shadow accuracy}` (L610–666).

## Implementation conventions

* `sn-article.tex:611` writes `W = 2 log(12 n r_max^2 / δ)` as a real formula; discrete sampling
  takes `W : ℕ` (`[NeZero W]`) with `(W : ℝ) ≥ 2 * Real.log (12 * n * r_max^2 / δ)`.
* `sn-article.tex:611` writes `B ≥ c_S / ε^2`; we additionally require `1 ≤ B` so sample means
  are nonempty even when `D₂ = 0` (`c_S = 0`).
-/

public section

namespace Papers.arxiv_2512_03333

open Matrix Complex MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Local observable decompositions and combined variance bound -/

section LocalDecomposition

/-- Decomposition of an observable `M` supported on `T` into a finite sum of `D₁`-local
Hermitian terms whose operator 2-norms sum to at most `D₂`. -/
def HasLocalDecomp {n : ℕ} (T : Finset (Fin n)) (D₁ : ℕ) (D₂ : ℝ)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : Prop :=
  ∃ (P : ℕ) (S : Fin P → Finset (Fin n))
    (O : ∀ l : Fin P, Matrix (S l → Fin 2) (S l → Fin 2) ℂ),
    M = ∑ l : Fin P, embedOn (S l) (O l) ∧
    (∀ l : Fin P, S l ⊆ T ∧ (S l).card ≤ D₁ ∧ (O l).IsHermitian) ∧
    ∑ l : Fin P, ‖Matrix.toEuclideanCLM (n := S l → Fin 2) (𝕜 := ℂ) (O l)‖ ≤ D₂

theorem hasLocalDecomp_def {n : ℕ} (T : Finset (Fin n)) (D₁ : ℕ) (D₂ : ℝ)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    HasLocalDecomp T D₁ D₂ M =
      ∃ (P : ℕ) (S : Fin P → Finset (Fin n))
        (O : ∀ l : Fin P, Matrix (S l → Fin 2) (S l → Fin 2) ℂ),
        M = ∑ l : Fin P, embedOn (S l) (O l) ∧
        (∀ l : Fin P, S l ⊆ T ∧ (S l).card ≤ D₁ ∧ (O l).IsHermitian) ∧
        ∑ l : Fin P, ‖Matrix.toEuclideanCLM (n := S l → Fin 2) (𝕜 := ℂ) (O l)‖ ≤ D₂ := by rfl

@[simp, grind =]
theorem hasLocalDecomp_iff {n : ℕ} (T : Finset (Fin n)) (D₁ : ℕ) (D₂ : ℝ)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    HasLocalDecomp T D₁ D₂ M ↔
      ∃ (P : ℕ) (S : Fin P → Finset (Fin n))
        (O : ∀ l : Fin P, Matrix (S l → Fin 2) (S l → Fin 2) ℂ),
        M = ∑ l : Fin P, embedOn (S l) (O l) ∧
        (∀ l : Fin P, S l ⊆ T ∧ (S l).card ≤ D₁ ∧ (O l).IsHermitian) ∧
        ∑ l : Fin P, ‖Matrix.toEuclideanCLM (n := S l → Fin 2) (𝕜 := ℂ) (O l)‖ ≤ D₂ := Iff.rfl

theorem hasLocalDecomp_one {n : ℕ} (T : Finset (Fin n)) (D₁ : ℕ) {D₂ : ℝ} (hD₂ : 1 ≤ D₂) :
    HasLocalDecomp T D₁ D₂ 1 := by
  refine ⟨1, fun _ ↦ ∅, fun _ ↦ 1, by simp,
    fun _ ↦ ⟨Finset.empty_subset T, by simp, isHermitian_one⟩, ?_⟩
  have h1 : ‖(1 : EuclideanSpace ℂ ((∅ : Finset (Fin n)) → Fin 2) →L[ℂ] _)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      change ‖x‖ ≤ 1 * ‖x‖; linarith [norm_nonneg x]
  simp only [Fin.sum_univ_one, map_one]; exact h1.trans hD₂

private lemma opNorm_toEuclideanCLM_submatrix {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℂ) :
    ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) (A.submatrix e e)‖ =
      ‖Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) A‖ := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hconj : Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) (A.submatrix e e) =
      (U.symm.toContinuousLinearEquiv : _ →L[ℂ] _).comp
        ((Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) A).comp
          (U.toContinuousLinearEquiv : _ →L[ℂ] _)) := by
    ext v p; simp only [ContinuousLinearMap.comp_apply, U,
      LinearIsometryEquiv.piLpCongrLeft_symm, Matrix.toEuclideanCLM_apply_apply, submatrix_apply]
    change ∑ q, A (e p) (e q) * v.ofLp q = ∑ a, A (e p) a * v.ofLp (e.symm a)
    exact Fintype.sum_equiv e _ _ fun q ↦ by simp
  rw [hconj, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

theorem hasLocalDecomp_pauliLift {n : ℕ} (k : Fin n) (i : Fin 4) :
    HasLocalDecomp ({k} : Finset (Fin n)) 1 (1 / Real.sqrt 2) (pauliLift k i) := by
  let S : Finset (Fin n) := {k}
  let A : Matrix (S → Fin 2) (S → Fin 2) ℂ := Matrix.piKronecker fun _ ↦ scaledPauli i
  let e : (S → Fin 2) ≃ Fin 2 :=
    { toFun := fun f ↦ f ⟨k, Finset.mem_singleton_self k⟩
      invFun := fun a _ ↦ a
      left_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hj; rfl
      right_inv := fun _ ↦ rfl }
  have hsub : A = (scaledPauli i).submatrix e e := by
    ext u v; simp only [A, Matrix.piKronecker_apply, submatrix_apply]
    exact Finset.prod_eq_single (⟨k, Finset.mem_singleton_self k⟩ : S)
      (fun b _ hb ↦ False.elim (hb (Subsingleton.elim b _)))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  have heq : pauliLift k i = embedOn S A := by
    ext x y; simp only [pauliLift_apply, embedOn_apply, hsub, submatrix_apply, e]
    by_cases h : ∀ j, j ≠ k → x j = y j <;> simp [h, S]
  refine ⟨1, fun _ ↦ S, fun _ ↦ A, by simpa using heq, fun _ ↦ ⟨le_rfl, by simp [S],
    Matrix.IsHermitian.piKronecker fun _ ↦ isHermitian_scaledPauli i⟩, ?_⟩
  simp [hsub, opNorm_toEuclideanCLM_submatrix]

private lemma opNorm_toEuclideanCLM_kronecker_one_le {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) :
    ‖Matrix.toEuclideanCLM (n := α × β) (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix β β ℂ))‖ ≤
      ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let slice : β → EuclideanSpace ℂ α := fun b ↦ WithLp.toLp 2 fun a ↦ x.ofLp (a, b)
  have hx : ‖x‖ ^ 2 = ∑ b : β, ‖slice b‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]; rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hy : ‖Matrix.toEuclideanCLM (n := α × β) (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix β β ℂ)) x‖ ^ 2 =
      ∑ b : β, ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A (slice b)‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]; rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hent : (Matrix.toEuclideanCLM (n := α × β) (𝕜 := ℂ)
        (A ⊗ₖ (1 : Matrix β β ℂ)) x).ofLp (a, b) =
        (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A (slice b)).ofLp a := by
      simp only [Matrix.toEuclideanCLM_apply_apply]
      change ∑ p : α × β, (A ⊗ₖ (1 : Matrix β β ℂ)) (a, b) p * x.ofLp p =
        ∑ a' : α, A a a' * (slice b).ofLp a'
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_eq_single b (fun b' _ hb ↦ by simp [hb.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ b)))]; simp [slice]
    rw [hent]
  have hsq : ‖Matrix.toEuclideanCLM (n := α × β) (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix β β ℂ)) x‖ ^ 2 ≤
      (‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A‖ * ‖x‖) ^ 2 := by
    rw [hy, mul_pow, hx, Finset.mul_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := α × β) (𝕜 := ℂ)
    (A ⊗ₖ (1 : Matrix β β ℂ)) x), norm_nonneg (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A),
    norm_nonneg x, mul_nonneg (norm_nonneg (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A))
      (norm_nonneg x)]

private lemma opNorm_toEuclideanCLM_kronecker_le {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    ‖Matrix.toEuclideanCLM (n := α × β) (𝕜 := ℂ) (A ⊗ₖ B)‖ ≤
      ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A‖ *
        ‖Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) B‖ := by
  have hswap : ((1 : Matrix α α ℂ) ⊗ₖ B) =
      (B ⊗ₖ (1 : Matrix α α ℂ)).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β) := by
    ext ⟨a, b⟩ ⟨a', b'⟩; simp [mul_comm]
  have hle2 : ‖Matrix.toEuclideanCLM (n := α × β) (𝕜 := ℂ) ((1 : Matrix α α ℂ) ⊗ₖ B)‖ ≤
      ‖Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) B‖ := by
    rw [hswap, opNorm_toEuclideanCLM_submatrix]; exact opNorm_toEuclideanCLM_kronecker_one_le B
  have hfac : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix β β ℂ)) * ((1 : Matrix α α ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hfac, map_mul]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (opNorm_toEuclideanCLM_kronecker_one_le A) hle2 (norm_nonneg _) (norm_nonneg _))

/-- Product of two `HasLocalDecomp` observables on disjoint site sets `T₁, T₂` satisfies
`HasLocalDecomp (T₁ ∪ T₂) (D₁ + D₁') (D₂ * D₂')`. -/
theorem hasLocalDecomp_mul_of_disjoint {n D₁ D₁' : ℕ} {D₂ D₂' : ℝ}
    {T₁ T₂ : Finset (Fin n)} (hdisj : Disjoint T₁ T₂)
    {M₁ M₂ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hM₁ : HasLocalDecomp T₁ D₁ D₂ M₁) (hM₂ : HasLocalDecomp T₂ D₁' D₂' M₂) :
    HasLocalDecomp (T₁ ∪ T₂) (D₁ + D₁') (D₂ * D₂') (M₁ * M₂) := by
  classical
  obtain ⟨P₁, S₁, O₁, rfl, h1, hnorm1⟩ := hM₁
  obtain ⟨P₂, S₂, O₂, rfl, h2, hnorm2⟩ := hM₂
  let idx := finProdFinEquiv (m := P₁) (n := P₂)
  let S : Fin (P₁ * P₂) → Finset (Fin n) := fun q ↦ S₁ (idx.symm q).1 ∪ S₂ (idx.symm q).2
  let ePair : ∀ l₁ l₂, ((S₁ l₁ ∪ S₂ l₂ : Finset (Fin n)) → Fin 2) ≃
      (S₁ l₁ → Fin 2) × (S₂ l₂ → Fin 2) := fun l₁ l₂ ↦
    { toFun := fun f ↦ (fun a ↦ f ⟨a.1, Finset.mem_union_left _ a.2⟩,
        fun b ↦ f ⟨b.1, Finset.mem_union_right _ b.2⟩)
      invFun := fun p a ↦ if h : a.1 ∈ S₁ l₁ then p.1 ⟨a.1, h⟩
        else p.2 ⟨a.1, (Finset.mem_union.mp a.2).resolve_left h⟩
      left_inv := fun f ↦ funext fun ⟨a, ha⟩ ↦ by by_cases h : a ∈ S₁ l₁ <;> simp [h]
      right_inv := fun p ↦ Prod.ext (funext fun ⟨a, ha⟩ ↦ by simp [ha])
        (funext fun ⟨b, hb⟩ ↦ by
          simp [Finset.disjoint_right.mp (hdisj.mono (h1 l₁).1 (h2 l₂).1) hb]) }
  let O : ∀ q : Fin (P₁ * P₂), Matrix (S q → Fin 2) (S q → Fin 2) ℂ := fun q ↦
    ((O₁ (idx.symm q).1) ⊗ₖ (O₂ (idx.symm q).2)).submatrix
      (ePair (idx.symm q).1 (idx.symm q).2) (ePair (idx.symm q).1 (idx.symm q).2)
  have hmul : ∀ l₁ l₂, embedOn (S₁ l₁) (O₁ l₁) * embedOn (S₂ l₂) (O₂ l₂) =
      embedOn (S₁ l₁ ∪ S₂ l₂)
        (((O₁ l₁) ⊗ₖ (O₂ l₂)).submatrix (ePair l₁ l₂) (ePair l₁ l₂)) := fun l₁ l₂ ↦ by
    have hd : Disjoint (S₁ l₁) (S₂ l₂) := hdisj.mono (h1 l₁).1 (h2 l₂).1
    ext x y
    simp only [Matrix.mul_apply, embedOn_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      submatrix_apply, kronecker_apply, ePair, Equiv.coe_fn_mk]
    by_cases hout : ∀ l ∉ S₁ l₁ ∪ S₂ l₂, x l = y l
    · let z : Fin n → Fin 2 := fun l ↦ if l ∈ S₁ l₁ then y l else x l
      rw [Finset.sum_eq_single z]
      · have hz1 : ∀ l ∉ S₁ l₁, x l = z l := fun l hl ↦ by simp [z, hl]
        have hz2 : ∀ l ∉ S₂ l₂, z l = y l := fun l hl ↦ by
          by_cases h1l : l ∈ S₁ l₁ <;> simp [z, h1l, hout, hl]
        have hf1 : (fun a : S₁ l₁ ↦ z a.1) = fun a : S₁ l₁ ↦ y a.1 :=
          funext fun a ↦ by simp [z, a.2]
        have hf2 : (fun b : S₂ l₂ ↦ z b.1) = fun b : S₂ l₂ ↦ x b.1 :=
          funext fun b ↦ by simp [z, Finset.disjoint_right.mp hd b.2]
        simp only [eq_true hz2, eq_true hz1, eq_true hout, ↓reduceIte, hf1, hf2]
      · intro w _ hw; split_ifs with hxw hwy
        · exfalso; apply hw; ext l
          by_cases h1l : l ∈ S₁ l₁
          · simp [z, h1l, (hxw l (Finset.disjoint_left.mp hd h1l)).symm]
          · simp [z, h1l, (hwy l h1l).symm]
        all_goals rfl
      · intro h; exact False.elim (h (Finset.mem_univ z))
    · simp only [eq_false hout, ↓reduceIte]
      push Not at hout; obtain ⟨l, hl, hne⟩ := hout
      simp only [Finset.mem_union, not_or] at hl
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      split_ifs with hxw hwy
      · exact False.elim (hne ((hwy l hl.1).trans (hxw l hl.2)))
      all_goals rfl
  refine ⟨P₁ * P₂, S, O, ?_, ?_, ?_⟩
  · rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type
      (f := fun p : Fin P₁ × Fin P₂ ↦ embedOn (S₁ p.1) (O₁ p.1) * embedOn (S₂ p.2) (O₂ p.2))]
    exact (Fintype.sum_equiv idx.symm (fun q ↦ embedOn (S q) (O q))
      (fun p ↦ embedOn (S₁ p.1) (O₁ p.1) * embedOn (S₂ p.2) (O₂ p.2))
      fun q ↦ (hmul (idx.symm q).1 (idx.symm q).2).symm).symm
  · intro q
    refine ⟨Finset.union_subset ((h1 _).1.trans Finset.subset_union_left)
        ((h2 _).1.trans Finset.subset_union_right),
      (Finset.card_union_le _ _).trans (Nat.add_le_add (h1 _).2.1 (h2 _).2.1), ?_⟩
    rw [IsHermitian, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
      (h1 _).2.2.eq, (h2 _).2.2.eq]
  · calc ∑ q : Fin (P₁ * P₂), ‖Matrix.toEuclideanCLM (n := S q → Fin 2) (𝕜 := ℂ) (O q)‖
        ≤ ∑ q : Fin (P₁ * P₂),
            ‖Matrix.toEuclideanCLM (n := S₁ (idx.symm q).1 → Fin 2) (𝕜 := ℂ) (O₁ (idx.symm q).1)‖ *
              ‖Matrix.toEuclideanCLM (n := S₂ (idx.symm q).2 → Fin 2) (𝕜 := ℂ)
                (O₂ (idx.symm q).2)‖ := Finset.sum_le_sum fun q _ ↦ by
            simpa only [O, opNorm_toEuclideanCLM_submatrix] using
              opNorm_toEuclideanCLM_kronecker_le (O₁ (idx.symm q).1) (O₂ (idx.symm q).2)
      _ = ∑ p : Fin P₁ × Fin P₂,
            ‖Matrix.toEuclideanCLM (n := S₁ p.1 → Fin 2) (𝕜 := ℂ) (O₁ p.1)‖ *
              ‖Matrix.toEuclideanCLM (n := S₂ p.2 → Fin 2) (𝕜 := ℂ) (O₂ p.2)‖ :=
          Fintype.sum_equiv idx.symm _ _ fun _ ↦ rfl
      _ = (∑ l₁, ‖Matrix.toEuclideanCLM (n := S₁ l₁ → Fin 2) (𝕜 := ℂ) (O₁ l₁)‖) *
            (∑ l₂, ‖Matrix.toEuclideanCLM (n := S₂ l₂ → Fin 2) (𝕜 := ℂ) (O₂ l₂)‖) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ ≤ D₂ * D₂' := mul_le_mul hnorm1 hnorm2 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          ((Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hnorm1)

/-- Variance bound for any observable admitting a `(D₁, D₂)`-local decomposition:
`Var[Re tr(M * shadowSnapshot)] ≤ 4 ^ D₁ * D₂ ^ 2`. -/
theorem variance_re_trace_mul_shadowSnapshot_of_hasLocalDecomp {n D₁ : ℕ} {D₂ : ℝ}
    {T : Finset (Fin n)} {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hM : HasLocalDecomp T D₁ D₂ M)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) :
    ProbabilityTheory.variance
        (fun x ↦ ((M * shadowSnapshot x.1 x.2).trace).re) (pauliOutcomePMF ρ hρ).toMeasure ≤
      (4 : ℝ) ^ D₁ * D₂ ^ 2 := by
  obtain ⟨P, S, O, rfl, hloc, hnorm⟩ := hM
  have hterm : ∀ l : Fin P,
      Real.sqrt (∫ x, ((embedOn (S l) (O l) * shadowSnapshot x.1 x.2).trace).re ^ 2
        ∂(pauliOutcomePMF ρ hρ).toMeasure) ≤
      (2 : ℝ) ^ D₁ * ‖Matrix.toEuclideanCLM (n := S l → Fin 2) (𝕜 := ℂ) (O l)‖ := fun l ↦ by
    have hle := expectation_sq_re_trace_mul_shadowSnapshot_embedOn_le hρ (hloc l).2.1 (hloc l).2.2
    have h4 : (4 : ℝ) ^ D₁ = ((2 : ℝ) ^ D₁) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4, ← mul_pow] at hle
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  have hsum_le :
      ∑ l : Fin P, Real.sqrt (∫ x, ((embedOn (S l) (O l) * shadowSnapshot x.1 x.2).trace).re ^ 2
          ∂(pauliOutcomePMF ρ hρ).toMeasure) ≤ (2 : ℝ) ^ D₁ * D₂ :=
    ((Finset.sum_le_sum fun l _ ↦ hterm l).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have hexp := (expectation_sq_re_trace_mul_shadowSnapshot_sum_le hρ
    (fun l ↦ embedOn (S l) (O l))).trans (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_le 2)
  have h4 : ((2 : ℝ) ^ D₁ * D₂) ^ 2 = (4 : ℝ) ^ D₁ * D₂ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm D₁ 2, pow_mul]; norm_num
  exact (ProbabilityTheory.variance_le_expectation_sq
    Measurable.of_discrete.aestronglyMeasurable).trans (hexp.trans_eq h4)


end LocalDecomposition

/-! ### 5. Median-of-Means concentration and `classical_shadow_accuracy` -/

section MedianOfMeansAccuracy

/-- Median-of-Means observable estimator over `W` independent shadow batches of size `B`. -/
noncomputable def momObservableEst {n W B : ℕ} [NeZero W]
    (O : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (batches : Fin W → Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) : ℝ :=
  ProbabilityTheory.medianOfMeans fun w j ↦
    ((O * shadowSnapshot (batches w j).1 (batches w j).2).trace).re

theorem momObservableEst_def {n W B : ℕ} [NeZero W]
    (O : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (momObservableEst (W := W) (B := B) O) = fun batches ↦ ProbabilityTheory.medianOfMeans
      fun w j ↦ ((O * shadowSnapshot (batches w j).1 (batches w j).2).trace).re := by rfl

@[simp, grind =]
theorem momObservableEst_apply {n W B : ℕ} [NeZero W]
    (O : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (batches : Fin W → Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) :
    momObservableEst O batches = ProbabilityTheory.medianOfMeans fun w j ↦
      ((O * shadowSnapshot (batches w j).1 (batches w j).2).trace).re := by rfl

theorem momObservableEst_eq_centralSampleMedian {n W B : ℕ} [NeZero W]
    (O : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (batches : Fin W → Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) :
    momObservableEst O batches =
      ProbabilityTheory.centralSampleMedian fun w ↦ ((O * shadowMean (batches w)).trace).re := by
  rw [momObservableEst_apply, ProbabilityTheory.medianOfMeans_apply]
  congr 1; ext w; exact (re_trace_mul_shadowMean_eq_sampleMean O (batches w)).symm

private lemma memLp_of_finite_prob {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν : Measure α} [IsProbabilityMeasure ν] (f : α → ℝ) :
    MemLp f 2 ν := by
  have := Fintype.ofFinite α
  exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ x : α, |f x|)
    (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using
        Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) (Finset.mem_univ x))

private lemma mom_pi_pi_exp_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {W B : ℕ} [NeZero W] (hB : 1 ≤ B) {f : Ω → ℝ}
    (hf : MemLp f 2 ν) (hfm : Measurable f) {σSq ε : ℝ} (hε : 0 < ε)
    (hvar : ProbabilityTheory.variance f ν ≤ σSq) (hB_ge : 34 * σSq / ε ^ 2 ≤ (B : ℝ)) :
    (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ ν).real
        {batches | ε < |ProbabilityTheory.medianOfMeans (fun w j ↦ f (batches w j)) -
          ∫ a, f a ∂ν|} ≤
      Real.exp (-(W : ℝ) / 2) := by
  have : Nonempty (Fin B) := ⟨⟨0, by omega⟩⟩
  have hpi : iIndepFun (fun w (batches : Fin W → Fin B → Ω) (j : Fin B) ↦ f (batches w j))
      (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ ν) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ ν)
      (X := fun _ (b : Fin B → Ω) (j : Fin B) ↦ f (b j))
      (fun _ ↦ (measurable_pi_iff.mpr fun j ↦ hfm.comp (measurable_pi_apply j)).aemeasurable)
  have hIndep := hpi.sampleMean
  have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin B) (ν := ν) hf hε
  have hg_meas : Measurable (fun b : Fin B → Ω ↦ sampleMean fun j ↦ f (b j)) :=
    measurable_sampleMean_fin.comp (measurable_pi_iff.mpr fun j ↦ hfm.comp (measurable_pi_apply j))
  have hp₀ : ∀ w : Fin W, (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ ν).real
      {batches | ε < |sampleMean (fun j ↦ f (batches w j)) - ∫ a, f a ∂ν|} ≤ 1 / 34 := by
    intro w
    have hpre : (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ ν)
          {batches | ε < |sampleMean (fun j ↦ f (batches w j)) - ∫ a, f a ∂ν|} =
        (Measure.pi fun _ : Fin B ↦ ν) {b | ε < |sampleMean (fun j ↦ f (b j)) - ∫ a, f a ∂ν|} :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ ν)
        w).measure_preimage (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (hg_meas.sub measurable_const))).nullMeasurableSet
    have hsub : {b : Fin B → Ω | ε < |sampleMean (fun j ↦ f (b j)) - ∫ a, f a ∂ν|} ⊆
        {b | ε ≤ |(∑ j : Fin B, f (b j)) / (Fintype.card (Fin B) : ℝ) - ∫ a, f a ∂ν|} :=
      fun b hb ↦ by rw [Set.mem_ofPred_eq, sampleMean_apply] at hb; exact hb.le
    have hreal : (Measure.pi fun _ : Fin B ↦ ν).real
          {b | ε < |sampleMean (fun j ↦ f (b j)) - ∫ a, f a ∂ν|} ≤
        Var[f; ν] / (Fintype.card (Fin B) : ℝ) / ε ^ 2 := by
      have hm := (measure_mono hsub).trans hcheb; rw [← div_div] at hm
      have hvn := ProbabilityTheory.variance_nonneg f ν
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hm
    have hdiv : Var[f; ν] / (Fintype.card (Fin B) : ℝ) / ε ^ 2 ≤ 1 / 34 := by
      have hBe : 0 < (B : ℝ) * ε ^ 2 := by positivity
      rw [Fintype.card_fin, div_div, div_le_div_iff₀ hBe (by norm_num)]
      have h34 : 34 * σSq ≤ (B : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hB_ge
      linarith [ProbabilityTheory.variance_nonneg f ν]
    rw [measureReal_def, hpre, ← measureReal_def]; exact hreal.trans hdiv
  have hmom := ProbabilityTheory.measureReal_lt_abs_medianOfMeans_sub_le_two_pow_mul_rpow hIndep hp₀
  have h2W : (2 : ℝ) ^ W * (1 / 34 : ℝ) ^ ((W : ℝ) / 2) = (2 / 17 : ℝ) ^ ((W : ℝ) / 2) := by
    have h4 : (2 : ℝ) ^ W = (4 : ℝ) ^ ((W : ℝ) / 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast]; congr 1; ring
    rw [h4, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hexp_le : (2 / 17 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact (by norm_num : (2 / 17 : ℝ) ≤ 1 / 3).trans
      (one_div_le_one_div_of_le (by positivity) Real.exp_one_lt_three.le)
  have hexp_pow : (2 / 17 : ℝ) ^ ((W : ℝ) / 2) ≤ Real.exp (-(W : ℝ) / 2) :=
    (Real.rpow_le_rpow (by norm_num) hexp_le (by positivity)).trans_eq
      (by rw [← Real.exp_mul]; congr 1; ring)
  exact hmom.trans ((by rw [show min (1 : ℝ) (1 / 34) = 1 / 34 by norm_num, h2W] :
    _ ≤ (2 / 17 : ℝ) ^ ((W : ℝ) / 2)).trans hexp_pow)

/-- **Single-observable Median-of-Means concentration** (`huang2020predicting` Thm 1). -/
theorem measureReal_lt_abs_momObservableEst_sub_le {n W B : ℕ} [NeZero W] (hB : 1 ≤ B)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    (O : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) {σSq ε : ℝ} (hε : 0 < ε)
    (hvar : ProbabilityTheory.variance
      (fun x ↦ ((O * shadowSnapshot x.1 x.2).trace).re) (pauliOutcomePMF ρ hρ).toMeasure ≤ σSq)
    (hB_ge : 34 * σSq / ε ^ 2 ≤ (B : ℝ)) :
    (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
        {batches | ε < |momObservableEst O batches - ((O * ρ).trace).re|} ≤
      Real.exp (-(W : ℝ) / 2) := by
  simpa [momObservableEst_apply, integral_re_trace_mul_shadowSnapshot hρ O] using
    mom_pi_pi_exp_le (pauliOutcomePMF ρ hρ).toMeasure (W := W) hB
      (memLp_of_finite_prob _) Measurable.of_discrete hε hvar hB_ge

/-- Joint Median-of-Means concentration over an arbitrary finite family `Q : ι → Matrix ...`. -/
theorem measureReal_forall_abs_sub_momObservableEst_le {n W B : ℕ} [NeZero W] (hB : 1 ≤ B)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    {ι : Type*} [Fintype ι] (Q : ι → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    {σSq ε δ : ℝ} (hε : 0 < ε)
    (hvar : ∀ q : ι, ProbabilityTheory.variance
      (fun x ↦ ((Q q * shadowSnapshot x.1 x.2).trace).re) (pauliOutcomePMF ρ hρ).toMeasure ≤ σSq)
    (hB_ge : 34 * σSq / ε ^ 2 ≤ (B : ℝ))
    (hW_ge : (Fintype.card ι : ℝ) * Real.exp (-(W : ℝ) / 2) ≤ δ) :
    1 - δ ≤
      (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
        {batches | ∀ q : ι, |((Q q * ρ).trace).re - momObservableEst (Q q) batches| ≤ ε} := by
  let μW := Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure
  have : IsProbabilityMeasure μW := inferInstance
  let S : Set (Fin W → Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) :=
    {batches | ∀ q : ι, |((Q q * ρ).trace).re - momObservableEst (Q q) batches| ≤ ε}
  have hcompl_eq : Sᶜ = ⋃ q ∈ (Finset.univ : Finset ι),
      {batches | ε < |momObservableEst (Q q) batches - ((Q q * ρ).trace).re|} := by
    ext batches; simp [S, Set.mem_iUnion, abs_sub_comm]
  have hunion : μW.real Sᶜ ≤ δ := by
    rw [hcompl_eq]
    exact (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun q _ ↦ measureReal_lt_abs_momObservableEst_sub_le hB hρ (Q q) hε
        (hvar q) hB_ge).trans ((by simp : ∑ _q : ι, Real.exp (-(W : ℝ) / 2) =
        (Fintype.card ι : ℝ) * Real.exp (-(W : ℝ) / 2)).trans_le hW_ge))
  rw [MeasureTheory.probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hunion; linarith

/-- Problem-independent sample-complexity constant `c_S = 68 * 16 ^ D₁ * D₂ ^ 4`. -/
def shadowConst (D₁ : ℕ) (D₂ : ℝ) : ℝ := 68 * (16 : ℝ) ^ D₁ * D₂ ^ 4

theorem shadowConst_def (D₁ : ℕ) (D₂ : ℝ) :
    shadowConst D₁ D₂ = 68 * (16 : ℝ) ^ D₁ * D₂ ^ 4 := by rfl

/-- **Classical shadow sketch-estimation accuracy** (`\label{prop: classical shadow accuracy}`,
`sn-article.tex:610–666`). -/
theorem classical_shadow_accuracy {n W B D₁ r_max : ℕ} [NeZero W] (hn : 1 ≤ n) (hr_max : 1 ≤ r_max)
    (hB : 1 ≤ B) {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    (r : Fin (n + 1) → ℕ) (hr_le : ∀ c : Fin (n + 1), r c ≤ r_max)
    (L : (c : Fin (n + 1)) → Fin (r c) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (R : (c : Fin (n + 1)) → Fin (r c) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    {D₂ ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hL : ∀ (c : Fin (n + 1)) (ζ : Fin (r c)), HasLocalDecomp (prefixSites n c.1) D₁ D₂ (L c ζ))
    (hR : ∀ (c : Fin (n + 1)) (μ : Fin (r c)), HasLocalDecomp (suffixSites n c.1) D₁ D₂ (R c μ))
    (hW_ge : 2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) ≤ (W : ℝ))
    (hB_ge : shadowConst D₁ D₂ / ε ^ 2 ≤ (B : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
        {batches |
          (∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → ∀ ζ' μ : Fin (r c),
            |((ρ * (L c ζ' * R c μ)).trace).re - momObservableEst (L c ζ' * R c μ) batches| ≤ ε) ∧
          (∀ (k : Fin n) (ζ : Fin (r k.castSucc)) (i_k : Fin 4) (μ : Fin (r k.succ)),
            |((ρ * (L k.castSucc ζ * pauliLift k i_k * R k.succ μ)).trace).re -
              momObservableEst (L k.castSucc ζ * pauliLift k i_k * R k.succ μ) batches| ≤ ε)} := by
  let ιZ := Σ c : {c : Fin (n + 1) // 0 < c.1 ∧ c.1 < n}, Fin (r c.1) × Fin (r c.1)
  let ιB := Σ k : Fin n, Fin (r k.castSucc) × Fin 4 × Fin (r k.succ)
  let Q : ιZ ⊕ ιB → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    Sum.elim (fun p ↦ L p.1.1 p.2.1 * R p.1.1 p.2.2)
      (fun p ↦ L p.1.castSucc p.2.1 * pauliLift p.1 p.2.2.1 * R p.1.succ p.2.2.2)
  let σSq : ℝ := 2 * (16 : ℝ) ^ D₁ * D₂ ^ 4
  have hvar : ∀ q : ιZ ⊕ ιB, ProbabilityTheory.variance
      (fun x ↦ ((Q q * shadowSnapshot x.1 x.2).trace).re) (pauliOutcomePMF ρ hρ).toMeasure ≤
      σSq := by
    rintro (⟨⟨c, _⟩, ζ', μ⟩ | ⟨k, ζ, i_k, μ⟩)
    · have hv := variance_re_trace_mul_shadowSnapshot_of_hasLocalDecomp
        (hasLocalDecomp_mul_of_disjoint (disjoint_prefixSites_suffixSites (le_refl c.1))
          (hL c ζ') (hR c μ)) hρ
      have hpow : (4 : ℝ) ^ (D₁ + D₁) * (D₂ * D₂) ^ 2 = (16 : ℝ) ^ D₁ * D₂ ^ 4 := by
        rw [← two_mul, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num]; ring
      rw [hpow] at hv
      exact hv.trans (by dsimp [σSq]; linarith [show 0 ≤ (16 : ℝ) ^ D₁ * D₂ ^ 4 by positivity])
    · have hv := variance_re_trace_mul_shadowSnapshot_of_hasLocalDecomp
        (hasLocalDecomp_mul_of_disjoint
          (Finset.disjoint_union_left.mpr
            ⟨disjoint_prefixSites_suffixSites (by simp : (k.castSucc : ℕ) ≤ k.succ),
              Finset.disjoint_singleton_left.mpr (by simp)⟩)
          (hasLocalDecomp_mul_of_disjoint (Finset.disjoint_singleton_right.mpr (by simp))
            (hL k.castSucc ζ) (hasLocalDecomp_pauliLift k i_k)) (hR k.succ μ)) hρ
      have hpow : (4 : ℝ) ^ (D₁ + 1 + D₁) * (D₂ * (1 / Real.sqrt 2) * D₂) ^ 2 = σSq := by
        rw [show D₁ + 1 + D₁ = 2 * D₁ + 1 by omega, pow_add, pow_mul,
          show (4 : ℝ) ^ 2 = 16 by norm_num, pow_one,
          show D₂ * (1 / Real.sqrt 2) * D₂ = (1 / Real.sqrt 2) * D₂ ^ 2 by ring, mul_pow,
          div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        dsimp [σSq]; ring
      exact hv.trans_eq hpow
  have hcard : Fintype.card (ιZ ⊕ ιB) ≤ 6 * n * r_max ^ 2 := by
    let inj : {c : Fin (n + 1) // 0 < c.1 ∧ c.1 < n} → Fin n := fun c ↦ ⟨c.1.1, c.2.2⟩
    have hc_Z : Fintype.card {c : Fin (n + 1) // 0 < c.1 ∧ c.1 < n} ≤ n := by
      simpa using Fintype.card_le_of_injective inj fun a b hab ↦
        Subtype.ext (Fin.ext (by simpa [inj] using congrArg Fin.val hab))
    have hZ : Fintype.card ιZ ≤ n * r_max ^ 2 := by
      simp only [ιZ, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
      exact (Finset.sum_le_sum (g := fun _ ↦ r_max ^ 2) fun c _ ↦ by
          rw [sq]; exact Nat.mul_le_mul (hr_le c.1) (hr_le c.1)).trans
        (by simpa using Nat.mul_le_mul_right (r_max ^ 2) hc_Z)
    have hB_card : Fintype.card ιB ≤ 4 * n * r_max ^ 2 := by
      simp only [ιB, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
      exact (Finset.sum_le_sum (g := fun _ ↦ 4 * r_max ^ 2) fun k _ ↦ by
        have := Nat.mul_le_mul (hr_le k.castSucc) (Nat.mul_le_mul_left 4 (hr_le k.succ))
        linarith [show r_max * (4 * r_max) = 4 * r_max ^ 2 by ring]).trans_eq (by simp; ring)
    rw [Fintype.card_sum]; linarith
  have hlog : (Fintype.card (ιZ ⊕ ιB) : ℝ) * Real.exp (-(W : ℝ) / 2) ≤ δ := by
    have hexp : Real.exp (-(W : ℝ) / 2) ≤ δ / (12 * (n : ℝ) * (r_max : ℝ) ^ 2) := by
      have hle : -(W : ℝ) / 2 ≤ Real.log (δ / (12 * (n : ℝ) * (r_max : ℝ) ^ 2)) := by
        rw [Real.log_div hδ.ne' (by positivity)]
        rw [Real.log_div (by positivity) hδ.ne'] at hW_ge; linarith
      simpa [Real.exp_log (div_pos hδ (by positivity) : 0 < δ / (12 * (n : ℝ) * (r_max : ℝ) ^ 2))]
        using Real.exp_le_exp.mpr hle
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr0 : (r_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcardR : (Fintype.card (ιZ ⊕ ιB) : ℝ) ≤ 6 * (n : ℝ) * (r_max : ℝ) ^ 2 := by
      exact_mod_cast hcard
    exact (mul_le_mul hcardR hexp (Real.exp_pos _).le (by positivity)).trans
      (by rw [show (6 * (n : ℝ) * (r_max : ℝ) ^ 2) * (δ / (12 * (n : ℝ) * (r_max : ℝ) ^ 2)) =
        δ / 2 by field_simp [hn0, hr0]; ring]; linarith)
  have hB_le : 34 * σSq / ε ^ 2 ≤ (B : ℝ) := by
    rwa [show 34 * σSq = shadowConst D₁ D₂ by dsimp [σSq, shadowConst]; ring]
  refine (measureReal_forall_abs_sub_momObservableEst_le hB hρ Q hε hvar hB_le hlog).trans_eq ?_
  refine congrArg _ (Set.ext fun batches ↦ ?_)
  simp only [Set.mem_ofPred_eq, Sum.forall, Q, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨hZ, hB_⟩ ↦ ⟨fun c hc1 hc2 ζ' μ ↦ ?_, fun k ζ i_k μ ↦ ?_⟩,
    fun ⟨hZ, hB_⟩ ↦ ⟨fun ⟨⟨c, hc1, hc2⟩, ζ', μ⟩ ↦ ?_, fun ⟨k, ζ, i_k, μ⟩ ↦ ?_⟩⟩
  · simpa [Matrix.trace_mul_comm ρ] using hZ ⟨⟨c, hc1, hc2⟩, ζ', μ⟩
  · simpa [Matrix.trace_mul_comm ρ] using hB_ ⟨k, ζ, i_k, μ⟩
  · simpa [Matrix.trace_mul_comm ρ] using hZ c hc1 hc2 ζ' μ
  · simpa [Matrix.trace_mul_comm ρ] using hB_ k ζ i_k μ

end MedianOfMeansAccuracy

end Papers.arxiv_2512_03333
