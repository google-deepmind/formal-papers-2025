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
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.Matrix.PosSemidefProjection
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Local Shadow Variance Bounds (HKP Proposition 3)

This module formalizes the elementary quadratic-form proof of the `k`-local second-moment and
variance bound (`huang2020predicting` Proposition 3) and the finite-sum `L^2` triangle inequality
under `pauliOutcomePMF`:

* Single-qubit and multi-qubit frame matrices `shadowFrameMat1` and `shadowFrameMat` with
  inductive quadratic-form bound `quadForm_shadowFrameMat_nonneg_and_le`.
* `expectation_sq_re_trace_mul_shadowSnapshot_embedOn_le` and
  `variance_re_trace_mul_shadowSnapshot_embedOn_le`: `k`-local bound `≤ 4^k ‖O_S‖_op^2`.
* `expectation_sq_re_trace_mul_shadowSnapshot_sum_le`: finite-sum `L^2` triangle inequality.
-/

public section

namespace Papers.arxiv_2512_03333

open Matrix Complex MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 4. HKP Proposition 3 (`k`-local variance bound) and local decompositions -/

section LocalVarianceBound

private def piProdEquivPi {ι : Type*} (α β : ι → Type*) :
    ((i : ι) → α i) × ((i : ι) → β i) ≃ ((i : ι) → α i × β i) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_sum_prod_eq_prod_sum {n : ℕ} (g : Fin n → Fin 3 → Fin 2 → ℂ) :
    (∑ b : Fin n → Fin 3, ∑ s : Fin n → Fin 2, ∏ l : Fin n, g l (b l) (s l)) =
      ∏ l : Fin n, ∑ b : Fin 3, ∑ s : Fin 2, g l b s := by
  rw [← Fintype.sum_prod_type (f := fun q : (Fin n → Fin 3) × (Fin n → Fin 2) ↦
    ∏ l : Fin n, g l (q.1 l) (q.2 l))]
  rw [Fintype.sum_equiv (piProdEquivPi (fun _ ↦ Fin 3) (fun _ ↦ Fin 2))
    (fun q : (Fin n → Fin 3) × (Fin n → Fin 2) ↦ ∏ l : Fin n, g l (q.1 l) (q.2 l))
    (fun p : Fin n → Fin 3 × Fin 2 ↦ ∏ l : Fin n, g l (p l).1 (p l).2) fun _ ↦ rfl]
  rw [← Fintype.prod_sum (fun l (q : Fin 3 × Fin 2) ↦ g l q.1 q.2)]
  exact Finset.prod_congr rfl fun l _ ↦ Fintype.sum_prod_type _


private lemma trace_mul_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) : ((A * B).trace).im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him; linarith


/-- Elementary `4 × 4` symmetric frame matrix `K_1` governing single-qubit shadow second moments. -/
def shadowFrameMat1 (i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 0 then 1 else if i = 0 ∨ j = 0 then 1 else if i = j then 3 else 0

theorem shadowFrameMat1_def (i j : Fin 4) : shadowFrameMat1 i j =
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∨ j = 0 then 1 else if i = j then 3 else 0 := by rfl

theorem shadowFrameMat1_nonneg (i j : Fin 4) : 0 ≤ shadowFrameMat1 i j := by
  fin_cases i <;> fin_cases j <;> simp [shadowFrameMat1_def]

private lemma bilinear_shadowFrameMat1 (x y : Fin 4 → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, x i * shadowFrameMat1 i j * y j =
      (1 / 3 : ℝ) * ∑ r : Fin 3, (x 0 + 3 * x r.succ) * (y 0 + 3 * y r.succ) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, shadowFrameMat1_def]; norm_num; ring

private lemma four_mul_dot_sub_bilinear_shadowFrameMat1 (x y : Fin 4 → ℝ) :
    4 * (∑ i : Fin 4, x i * y i) - ∑ i : Fin 4, ∑ j : Fin 4, x i * shadowFrameMat1 i j * y j =
      ∑ r : Fin 3, (x 0 - x r.succ) * (y 0 - y r.succ) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, shadowFrameMat1_def]; norm_num; ring

theorem quadForm_shadowFrameMat1 (v : Fin 4 → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, v i * shadowFrameMat1 i j * v j =
      (1 / 3 : ℝ) * ∑ r : Fin 3, (v 0 + 3 * v r.succ) ^ 2 := by
  simpa [sq] using bilinear_shadowFrameMat1 v v

theorem four_mul_sq_sub_quadForm_shadowFrameMat1 (v : Fin 4 → ℝ) :
    4 * (∑ i : Fin 4, v i ^ 2) - ∑ i : Fin 4, ∑ j : Fin 4, v i * shadowFrameMat1 i j * v j =
      ∑ r : Fin 3, (v 0 - v r.succ) ^ 2 := by
  simpa [sq] using four_mul_dot_sub_bilinear_shadowFrameMat1 v v

/-- Multi-qubit tensor-product frame matrix `K_k = K_1^{⊗ k}` on `Fin k → Fin 4`. -/
def shadowFrameMat (k : ℕ) (i j : Fin k → Fin 4) : ℝ :=
  ∏ l : Fin k, shadowFrameMat1 (i l) (j l)

theorem shadowFrameMat_def (k : ℕ) (i j : Fin k → Fin 4) :
    shadowFrameMat k i j = ∏ l : Fin k, shadowFrameMat1 (i l) (j l) := by rfl

/-- Elementary `K_k` quadratic form bound `0 ≤ v^T K_k v ≤ 4^k ‖v‖^2` by induction on `k`. -/
theorem quadForm_shadowFrameMat_nonneg_and_le (k : ℕ) :
    ∀ v : (Fin k → Fin 4) → ℝ,
      0 ≤ ∑ i, ∑ j, v i * shadowFrameMat k i j * v j ∧
        ∑ i, ∑ j, v i * shadowFrameMat k i j * v j ≤ 4 ^ k * ∑ i, v i ^ 2 := by
  induction k with
  | zero =>
    intro v
    have h0 : ∀ i j : Fin 0 → Fin 4, shadowFrameMat 0 i j = 1 := fun _ _ ↦ by
      simp [shadowFrameMat_def]
    simp_rw [h0]; rw [Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
    simp only [mul_one, pow_zero, one_mul, ← sq]; exact ⟨sq_nonneg _, le_rfl⟩
  | succ k ih =>
    intro v
    let e : (Fin 4 × (Fin k → Fin 4)) ≃ (Fin (k + 1) → Fin 4) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun i ↦ (i 0, Fin.tail i)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun i ↦ Fin.cons_self_tail i }
    let w : Fin 4 → (Fin k → Fin 4) → ℝ := fun a i' ↦ v (Fin.cons a i')
    have hsplit : ∀ f : Fin 4 → Fin 4 → ℝ,
        (∑ i, ∑ j, v i * (f (i 0) (j 0) * shadowFrameMat k (Fin.tail i) (Fin.tail j)) * v j) =
          ∑ i', ∑ j', shadowFrameMat k i' j' * (∑ a, ∑ b, w a i' * f a b * w b j') := fun f ↦ by
      rw [Fintype.sum_equiv e.symm _ (fun p ↦ ∑ j, v (e p) * (f (e p 0) (j 0) *
        shadowFrameMat k (Fin.tail (e p)) (Fin.tail j)) * v j) fun i ↦ by simp,
        Fintype.sum_prod_type]
      have hin : ∀ a i', (∑ j, v (e (a, i')) * (f (e (a, i') 0) (j 0) *
          shadowFrameMat k (Fin.tail (e (a, i'))) (Fin.tail j)) * v j) =
          ∑ b, ∑ j', shadowFrameMat k i' j' * (w a i' * f a b * w b j') := fun a i' ↦ by
        rw [Fintype.sum_equiv e.symm _ (fun q ↦ v (e (a, i')) * (f (e (a, i') 0) (e q 0) *
          shadowFrameMat k (Fin.tail (e (a, i'))) (Fin.tail (e q))) * v (e q)) fun j ↦ by simp,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        simp only [w, e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]; ring
      simp_rw [hin]
      conv_lhs => arg 2; ext a; arg 2; ext i'; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext i'; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    have hK_eq : ∑ i, ∑ j, v i * shadowFrameMat (k + 1) i j * v j =
        ∑ i', ∑ j', shadowFrameMat k i' j' * (∑ a, ∑ b, w a i' * shadowFrameMat1 a b * w b j') := by
      simpa [shadowFrameMat_def, Fin.prod_univ_succ, Fin.tail] using hsplit shadowFrameMat1
    have hnonneg : 0 ≤ ∑ i, ∑ j, v i * shadowFrameMat (k + 1) i j * v j := by
      rw [hK_eq]; simp_rw [bilinear_shadowFrameMat1, Finset.mul_sum]
      have hr : (∑ i', ∑ j', ∑ r : Fin 3, shadowFrameMat k i' j' *
            ((1 / 3 : ℝ) * ((w 0 i' + 3 * w r.succ i') * (w 0 j' + 3 * w r.succ j')))) =
          (1 / 3 : ℝ) * ∑ r : Fin 3, ∑ i', ∑ j',
            (w 0 i' + 3 * w r.succ i') * shadowFrameMat k i' j' * (w 0 j' + 3 * w r.succ j') := by
        rw [Finset.mul_sum]; conv_lhs => arg 2; ext i'; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by ring
      rw [hr]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ (ih _).1)
    have hdiff_nn : 0 ≤ 4 * (∑ a : Fin 4, ∑ i', ∑ j', w a i' * shadowFrameMat k i' j' * w a j') -
        ∑ i, ∑ j, v i * shadowFrameMat (k + 1) i j * v j := by
      have h4L : 4 * (∑ a : Fin 4, ∑ i', ∑ j', w a i' * shadowFrameMat k i' j' * w a j') =
          ∑ i', ∑ j', shadowFrameMat k i' j' * (4 * ∑ a : Fin 4, w a i' * w a j') := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext i'; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
          Finset.sum_congr rfl fun a _ ↦ by ring
      have h4_eq : 4 * (∑ a : Fin 4, ∑ i', ∑ j', w a i' * shadowFrameMat k i' j' * w a j') -
          ∑ i, ∑ j, v i * shadowFrameMat (k + 1) i j * v j =
          ∑ r : Fin 3, ∑ i', ∑ j',
            (w 0 i' - w r.succ i') * shadowFrameMat k i' j' * (w 0 j' - w r.succ j') := by
        rw [h4L, hK_eq, ← Finset.sum_sub_distrib]
        simp_rw [← Finset.sum_sub_distrib, ← mul_sub, four_mul_dot_sub_bilinear_shadowFrameMat1,
          Finset.mul_sum]
        conv_lhs => arg 2; ext i'; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i' _ ↦
          Finset.sum_congr rfl fun j' _ ↦ by ring
      rw [h4_eq]; exact Finset.sum_nonneg fun r _ ↦ (ih _).1
    have hsum_v : ∑ a : Fin 4, ∑ i' : Fin k → Fin 4, w a i' ^ 2 = ∑ i, v i ^ 2 := by
      rw [← Fintype.sum_prod_type (f := fun p : Fin 4 × (Fin k → Fin 4) ↦ w p.1 p.2 ^ 2)]
      exact Fintype.sum_equiv e (fun p ↦ w p.1 p.2 ^ 2) (fun i ↦ v i ^ 2) fun _ ↦ rfl
    have h2 : ∑ a : Fin 4, ∑ i', ∑ j', w a i' * shadowFrameMat k i' j' * w a j' ≤
        ∑ a : Fin 4, 4 ^ k * ∑ i', w a i' ^ 2 := Finset.sum_le_sum fun a _ ↦ (ih (w a)).2
    refine ⟨hnonneg, ?_⟩
    calc ∑ i, ∑ j, v i * shadowFrameMat (k + 1) i j * v j
        ≤ 4 * ∑ a : Fin 4, ∑ i', ∑ j', w a i' * shadowFrameMat k i' j' * w a j' := by linarith
      _ ≤ 4 * ∑ a : Fin 4, 4 ^ k * ∑ i', w a i' ^ 2 := by linarith
      _ = 4 ^ (k + 1) * ∑ i, v i ^ 2 := by rw [← hsum_v, ← Finset.mul_sum]; ring

theorem quadForm_shadowFrameMat_le (k : ℕ) (v : (Fin k → Fin 4) → ℝ) :
    ∑ i, ∑ j, v i * shadowFrameMat k i j * v j ≤ 4 ^ k * ∑ i, v i ^ 2 :=
  (quadForm_shadowFrameMat_nonneg_and_le k v).2

private lemma frobeniusNorm_sq_le_card_mul_opNorm_sq {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) :
    ‖A‖ ^ 2 ≤ (Fintype.card α : ℝ) * ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
  have hcol : ∀ j : α, ∑ i : α, Complex.normSq (A i j) ≤
      ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A‖ ^ 2 := fun j ↦ by
    let ej : EuclideanSpace ℂ α := EuclideanSpace.single j 1
    have hnorm : ∑ i : α, Complex.normSq (A i j) =
        ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A ej‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hentry : (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A ej).ofLp i = A i j := by
        simp only [Matrix.toEuclideanCLM_apply_apply]
        change ∑ k : α, A i k * ej.ofLp k = A i j; simp [ej, PiLp.single_apply]
      rw [hentry, Complex.normSq_eq_norm_sq]
    rw [hnorm]
    have hbd := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A) ej
    rw [show ‖ej‖ = 1 by simp [ej], mul_one] at hbd; exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans_eq (by simp)

private def snapCoeff (a : Fin 4) (b : Fin 3) (s : Fin 2) : ℝ :=
  if a.1 = 0 then 1 else if a.1 - 1 = b.1 then 3 * (if s = 0 then 1 else -1) else 0

private lemma trace_pauliUnscaled_mul_singleSnapshot (a : Fin 4) (b : Fin 3) (s : Fin 2) :
    (pauliUnscaled a * singleSnapshot b s).trace = (snapCoeff a b s : ℂ) := by
  fin_cases a <;> fin_cases b <;> fin_cases s <;>
    simp [snapCoeff, Matrix.trace, Matrix.diag_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      pauliUnscaled_zero, pauliUnscaled_one, pauliUnscaled_two, pauliUnscaled_three,
      singleSnapshot_eq, pauliAxis_zero, pauliAxis_one, pauliAxis_two] <;>
    ring_nf <;> simp [Complex.I_sq]

private def framePairIdx (a₁ a₂ : Fin 4) : Fin 4 :=
  if a₁ = 0 then a₂ else if a₂ = 0 then a₁ else 0

private lemma perSite_shadow_secondMoment (a₁ a₂ : Fin 4) :
    ∑ b : Fin 3, ∑ s : Fin 2,
      (((1 / 3 : ℝ) * (snapCoeff a₁ b s * snapCoeff a₂ b s) : ℝ) : ℂ) • singlePauliProj b s =
      (shadowFrameMat1 a₁ a₂ : ℂ) • pauliUnscaled (framePairIdx a₁ a₂) := by
  fin_cases a₁ <;> fin_cases a₂ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Fin.sum_univ_two, snapCoeff, shadowFrameMat1_def, framePairIdx,
      singlePauliProj_apply, pauliUnscaled_zero, pauliUnscaled_one, pauliUnscaled_two,
      pauliUnscaled_three, pauliAxis_zero, pauliAxis_one, pauliAxis_two] <;>
    ring_nf

private lemma abs_re_trace_mul_embedOn_pauliUnscaled_le_one {n : ℕ} (S : Finset (Fin n))
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) (c : S → Fin 4) :
    |((ρ * embedOn S (Matrix.piKronecker fun l ↦ pauliUnscaled (c l))).trace).re| ≤ 1 := by
  let U := embedOn S (Matrix.piKronecker fun l ↦ pauliUnscaled (c l))
  have hUherm : U.IsHermitian := (isHermitian_embedOn_iff S _).mpr
    (Matrix.IsHermitian.piKronecker fun l ↦ isHermitian_pauliUnscaled (c l))
  have hUsq : U * U = 1 := by
    simp only [U, ← embedOn_mul, Matrix.piKronecker_mul, pauliUnscaled_mul_self,
      Matrix.piKronecker_one, embedOn_one]
  have hpsd : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (1 + (σ : ℂ) • U).PosSemidef := fun σ hσ ↦ by
    have hσ2 : (σ : ℂ) * (σ : ℂ) = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hsq : (1 + (σ : ℂ) • U)ᴴ * (1 + (σ : ℂ) • U) = (2 : ℂ) • (1 + (σ : ℂ) • U) := by
      rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, hUherm.eq]
      simp only [add_mul, mul_add, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul, hUsq,
        smul_smul, hσ2, one_smul]
      ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [show 1 + (σ : ℂ) • U = ((1 / 2 : ℝ) : ℂ) • ((1 + (σ : ℂ) • U)ᴴ * (1 + (σ : ℂ) • U)) by
      rw [hsq, smul_smul]; norm_num]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.mpr (by norm_num))
  have h1 := hρ.posSemidef.re_frobenius_inner_nonneg (hpsd (-1) (Or.inr rfl))
  have h2 := hρ.posSemidef.re_frobenius_inner_nonneg (hpsd 1 (Or.inl rfl))
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hρ.isHermitian.eq, mul_add, Matrix.mul_one,
    Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul] at h1 h2
  change 0 ≤ (ρ.trace + ((-1 : ℝ) : ℂ) * (ρ * U).trace).re at h1
  change 0 ≤ (ρ.trace + ((1 : ℝ) : ℂ) * (ρ * U).trace).re at h2
  simp only [Complex.add_re, Complex.re_ofReal_mul, hρ.trace, Complex.one_re] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma prod_sub_eq_prod_univ {n : ℕ} (S : Finset (Fin n)) (g : S → ℂ) :
    (∏ l : S, g l) = ∏ l : Fin n, if hl : l ∈ S then g ⟨l, hl⟩ else 1 := by
  classical
  have h1 : (∏ l ∈ Finset.univ \ S, if hl : l ∈ S then g ⟨l, hl⟩ else (1 : ℂ)) = 1 :=
    Finset.prod_eq_one fun l hl ↦ by simp [(Finset.mem_sdiff.mp hl).2]
  rw [← Finset.prod_sdiff (Finset.subset_univ S), h1, one_mul,
    Finset.prod_subtype S (fun _ ↦ Iff.rfl) (fun l ↦ if hl : l ∈ S then g ⟨l, hl⟩ else 1)]
  exact Finset.prod_congr rfl fun l _ ↦ by simp [l.2]

private lemma trace_embedOn_mul_shadowSnapshot {n : ℕ} (S : Finset (Fin n))
    (O_S : Matrix (S → Fin 2) (S → Fin 2) ℂ) (b : Fin n → Fin 3) (s : Fin n → Fin 2) :
    (embedOn S O_S * shadowSnapshot b s).trace =
      (O_S * Matrix.piKronecker fun l : S ↦ singleSnapshot (b l.1) (s l.1)).trace := by
  let e : (Fin n → Fin 2) ≃ (S → Fin 2) × ({l : Fin n // l ∉ S} → Fin 2) :=
    { toFun := fun x ↦ (fun l ↦ x l.1, fun l ↦ x l.1)
      invFun := fun p l ↦ if h : l ∈ S then p.1 ⟨l, h⟩ else p.2 ⟨l, h⟩
      left_inv := fun x ↦ by ext l; by_cases h : l ∈ S <;> simp [h]
      right_inv := fun p ↦ by ext l <;> simp [l.2] }
  change ∑ x, (embedOn S O_S * shadowSnapshot b s) x x = _
  simp_rw [Matrix.mul_apply, embedOn_apply, shadowSnapshot_apply]
  rw [Fintype.sum_equiv e _ (fun p ↦ ∑ y : Fin n → Fin 2, (if ∀ l ∉ S, e.symm p l = y l then
    O_S (fun l ↦ e.symm p l.1) (fun l ↦ y l.1) else 0) *
    ∏ l : Fin n, singleSnapshot (b l) (s l) (y l) (e.symm p l)) fun x ↦ by simp [e]]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ (u₁ : S → Fin 2) (t₁ : {l : Fin n // l ∉ S} → Fin 2),
      (∑ y : Fin n → Fin 2, (if ∀ l ∉ S, e.symm (u₁, t₁) l = y l then
          O_S (fun l ↦ e.symm (u₁, t₁) l.1) (fun l ↦ y l.1) else 0) *
          ∏ l : Fin n, singleSnapshot (b l) (s l) (y l) (e.symm (u₁, t₁) l)) =
        (∑ u₂ : S → Fin 2, O_S u₁ u₂ * ∏ l : S, singleSnapshot (b l.1) (s l.1) (u₂ l) (u₁ l)) *
          (∏ l : {l : Fin n // l ∉ S}, singleSnapshot (b l.1) (s l.1) (t₁ l) (t₁ l)) :=
    fun u₁ t₁ ↦ by
      rw [Fintype.sum_equiv e _ (fun q ↦ (if t₁ = q.2 then O_S u₁ q.1 else 0) *
        ((∏ l : S, singleSnapshot (b l.1) (s l.1) (q.1 l) (u₁ l)) *
         ∏ l : {l : Fin n // l ∉ S}, singleSnapshot (b l.1) (s l.1) (q.2 l) (t₁ l)))
        fun y ↦ by
          have hiff : (∀ l ∉ S, e.symm (u₁, t₁) l = y l) ↔ t₁ = (e y).2 := by
            simp only [e, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, funext_iff, Subtype.forall]
            exact forall₂_congr fun l hl ↦ by simp [hl]
          have hu1 : (fun l : S ↦ e.symm (u₁, t₁) l.1) = u₁ := funext fun l ↦ by simp [e, l.2]
          have hp : (∏ l : Fin n, singleSnapshot (b l) (s l) (y l) (e.symm (u₁, t₁) l)) =
              (∏ l : S, singleSnapshot (b l.1) (s l.1) (y l.1) (u₁ l)) *
              ∏ l : {l : Fin n // l ∉ S}, singleSnapshot (b l.1) (s l.1) (y l.1) (t₁ l) := by
            rw [← Finset.prod_mul_prod_compl S]
            congr 1
            · rw [← Finset.prod_coe_sort S]
              exact Finset.prod_congr rfl fun l _ ↦ by simp [e, l.2]
            · rw [Finset.prod_subtype Sᶜ (fun _ ↦ Finset.mem_compl)]
              exact Finset.prod_congr rfl fun l _ ↦ by simp [e, l.2]
          by_cases ht : t₁ = (e y).2
          · simp only [eq_true ht, eq_true (hiff.mpr ht), ↓reduceIte, hu1, hp]; rfl
          · simp only [eq_false ht, eq_false (fun h ↦ ht (hiff.mp h)), ↓reduceIte, zero_mul]]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [Finset.sum_eq_single t₁ (fun t₂ _ ht ↦ by simp [ht.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
  rw [Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun t₁ _ ↦ hinner u₁ t₁]
  simp_rw [← Finset.mul_sum]
  have htr1 : ∑ t₁ : {l : Fin n // l ∉ S} → Fin 2,
      ∏ l : {l : Fin n // l ∉ S}, singleSnapshot (b l.1) (s l.1) (t₁ l) (t₁ l) = 1 := by
    rw [← Fintype.prod_sum fun (l : {l : Fin n // l ∉ S}) (sl : Fin 2) ↦
      singleSnapshot (b l.1) (s l.1) sl sl]
    exact Finset.prod_eq_one fun l _ ↦ by
      simpa [Matrix.trace, Matrix.diag_apply] using trace_singleSnapshot (b l.1) (s l.1)
  refine (Finset.sum_congr rfl fun _ _ ↦ (congrArg (_ * ·) htr1).trans (mul_one _)).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.piKronecker_apply]

/-- **HKP Proposition 3 (`k`-local second-moment bound)**: if `O_S` is Hermitian on `S` with
`S.card ≤ k`, then `E[(Re tr(embedOn S O_S * shadowSnapshot))^2] ≤ 4^k ‖O_S‖_op^2`. -/
theorem expectation_sq_re_trace_mul_shadowSnapshot_embedOn_le {n k : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    {S : Finset (Fin n)} (hSk : S.card ≤ k)
    {O_S : Matrix (S → Fin 2) (S → Fin 2) ℂ} (hOS : O_S.IsHermitian) :
    ∫ x, ((embedOn S O_S * shadowSnapshot x.1 x.2).trace).re ^ 2
        ∂(pauliOutcomePMF ρ hρ).toMeasure ≤
      (4 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ) O_S‖ ^ 2 := by
  classical
  let τ : (S → Fin 4) → Matrix (S → Fin 2) (S → Fin 2) ℂ :=
    fun i ↦ Matrix.piKronecker fun l ↦ pauliUnscaled (i l)
  let σ : (S → Fin 4) → Matrix (S → Fin 2) (S → Fin 2) ℂ :=
    fun i ↦ Matrix.piKronecker fun l ↦ scaledPauli (i l)
  let α : (S → Fin 4) → ℝ := fun i ↦ ((O_S * σ i).trace).re
  let β : (S → Fin 4) → ℝ := fun i ↦ (1 / Real.sqrt 2) ^ S.card * α i
  have hO_exp : O_S = ∑ i : S → Fin 4, (β i : ℂ) • τ i := by
    rw [← eq_sum_trace_mul_piKronecker_scaledPauli S O_S]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htr : (O_S * σ i).trace = (α i : ℂ) := Complex.ext rfl
      (trace_mul_im_eq_zero_of_isHermitian hOS
        (Matrix.IsHermitian.piKronecker fun l ↦ isHermitian_scaledPauli (i l)))
    have hτ : τ i = ((Real.sqrt 2 : ℝ) ^ S.card : ℂ) • σ i := by
      ext u v; simp only [τ, σ, Matrix.piKronecker_apply, scaledPauli_apply, Matrix.smul_apply,
        smul_eq_mul, one_div, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, ← Complex.ofReal_pow]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow,
        Complex.ofReal_one, one_mul]
    rw [htr, hτ, smul_smul]; congr 1; dsimp only [β]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]; congr 1
    rw [mul_right_comm, one_div, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
  have htr_eq : ∀ b : Fin n → Fin 3, ∀ s : Fin n → Fin 2,
      ((embedOn S O_S * shadowSnapshot b s).trace).re =
        ∑ i : S → Fin 4, β i * ∏ l : S, snapCoeff (i l) (b l.1) (s l.1) := fun b s ↦ by
    rw [trace_embedOn_mul_shadowSnapshot, hO_exp, Finset.sum_mul, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    dsimp only [τ]
    simp_rw [Matrix.piKronecker_mul, Matrix.trace_piKronecker,
      trace_pauliUnscaled_mul_singleSnapshot, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hsite_sum : ∀ i j : S → Fin 4,
      (∑ x : (Fin n → Fin 3) × (Fin n → Fin 2),
        ((1 / 3 : ℝ) ^ n * ((∏ l : S, snapCoeff (i l) (x.1 l.1) (x.2 l.1)) *
            (∏ l : S, snapCoeff (j l) (x.1 l.1) (x.2 l.1)))) *
          ((ρ * pauliMeasurementProj x.1 x.2).trace).re) =
      (∏ l : S, shadowFrameMat1 (i l) (j l)) *
        ((ρ * embedOn S (Matrix.piKronecker fun l : S ↦
          pauliUnscaled (framePairIdx (i l) (j l)))).trace).re := fun i j ↦ by
    have hmat :
        (∑ x : (Fin n → Fin 3) × (Fin n → Fin 2),
          (((1 / 3 : ℝ) ^ n * ((∏ l : S, snapCoeff (i l) (x.1 l.1) (x.2 l.1)) *
              (∏ l : S, snapCoeff (j l) (x.1 l.1) (x.2 l.1))) : ℝ) : ℂ) •
            pauliMeasurementProj x.1 x.2) =
        (∏ l : S, (shadowFrameMat1 (i l) (j l) : ℂ)) •
          embedOn S (Matrix.piKronecker fun l : S ↦ pauliUnscaled (framePairIdx (i l) (j l))) := by
      ext a c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliMeasurementProj_apply]
      rw [Fintype.sum_prod_type]
      let fsite : Fin n → Fin 3 → Fin 2 → ℂ := fun l b_l s_l ↦
        if hl : l ∈ S then (((1 / 3 : ℝ) * (snapCoeff (i ⟨l, hl⟩) b_l s_l *
            snapCoeff (j ⟨l, hl⟩) b_l s_l) : ℝ) : ℂ) * singlePauliProj b_l s_l (a l) (c l)
        else ((1 / 3 : ℝ) : ℂ) * singlePauliProj b_l s_l (a l) (c l)
      have hterm : ∀ (b : Fin n → Fin 3) (s : Fin n → Fin 2),
          (((1 / 3 : ℝ) ^ n * ((∏ l : S, snapCoeff (i l) (b l.1) (s l.1)) *
              (∏ l : S, snapCoeff (j l) (b l.1) (s l.1))) : ℝ) : ℂ) *
              ∏ l : Fin n, singlePauliProj (b l) (s l) (a l) (c l) =
            ∏ l : Fin n, fsite l (b l) (s l) := fun b s ↦ by
        have hc3 : (((1 / 3 : ℝ) ^ n : ℝ) : ℂ) = ∏ _l : Fin n, ((1 / 3 : ℝ) : ℂ) := by
          simp [Complex.ofReal_pow]
        rw [Complex.ofReal_mul, hc3, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod,
          prod_sub_eq_prod_univ S, prod_sub_eq_prod_univ S, ← Finset.prod_mul_distrib,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        by_cases hl : l ∈ S <;> simp [fsite, hl]
      simp_rw [hterm]
      rw [sum_sum_prod_eq_prod_sum fsite]
      have hsite_eval : ∀ l : Fin n, (∑ b : Fin 3, ∑ s : Fin 2, fsite l b s) =
          if hl : l ∈ S then (shadowFrameMat1 (i ⟨l, hl⟩) (j ⟨l, hl⟩) : ℂ) *
              pauliUnscaled (framePairIdx (i ⟨l, hl⟩) (j ⟨l, hl⟩)) (a l) (c l)
          else (1 : Matrix (Fin 2) (Fin 2) ℂ) (a l) (c l) := fun l ↦ by
        by_cases hl : l ∈ S
        · simp only [fsite, eq_true hl, ↓reduceDIte]
          simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
            congrFun₂ (perSite_shadow_secondMoment (i ⟨l, hl⟩) (j ⟨l, hl⟩)) (a l) (c l)
        · simp only [fsite, eq_false hl, ↓reduceDIte, ← Finset.mul_sum]
          have hb : ∑ b : Fin 3, ∑ s : Fin 2, singlePauliProj b s (a l) (c l) =
              ∑ _b : Fin 3, (1 : Matrix (Fin 2) (Fin 2) ℂ) (a l) (c l) :=
            Finset.sum_congr rfl fun b _ ↦ by
              simpa [Matrix.sum_apply] using congrFun₂ (sum_singlePauliProj b) (a l) (c l)
          rw [hb, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
          rw [show ((1 / 3 : ℝ) : ℂ) * ((3 : ℕ) : ℂ) = 1 by push_cast; norm_num, one_mul]
      simp_rw [hsite_eval, embedOn_piKronecker, Matrix.piKronecker_apply]
      rw [prod_sub_eq_prod_univ S (fun l ↦ (shadowFrameMat1 (i l) (j l) : ℂ)),
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ ↦ by by_cases hl : l ∈ S <;> simp [hl]
    have hre : (∑ x : (Fin n → Fin 3) × (Fin n → Fin 2),
        ((1 / 3 : ℝ) ^ n * ((∏ l : S, snapCoeff (i l) (x.1 l.1) (x.2 l.1)) *
            (∏ l : S, snapCoeff (j l) (x.1 l.1) (x.2 l.1)))) *
          ((ρ * pauliMeasurementProj x.1 x.2).trace).re) =
        ((ρ * ∑ x : (Fin n → Fin 3) × (Fin n → Fin 2),
          (((1 / 3 : ℝ) ^ n * ((∏ l : S, snapCoeff (i l) (x.1 l.1) (x.2 l.1)) *
              (∏ l : S, snapCoeff (j l) (x.1 l.1) (x.2 l.1))) : ℝ) : ℂ) •
            pauliMeasurementProj x.1 x.2).trace).re := by
      rw [Finset.mul_sum, trace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
    rw [hre, hmat, Matrix.mul_smul, trace_smul, smul_eq_mul, ← Complex.ofReal_prod,
      Complex.re_ofReal_mul]
  rw [PMF.integral_eq_sum]
  have hprob : ∀ x : (Fin n → Fin 3) × (Fin n → Fin 2),
      (pauliOutcomePMF ρ hρ x).toReal •
          ((embedOn S O_S * shadowSnapshot x.1 x.2).trace).re ^ 2 =
        pauliOutcomeProb ρ x * ((embedOn S O_S * shadowSnapshot x.1 x.2).trace).re ^ 2 := fun x ↦ by
    rw [pauliOutcomePMF_apply, ENNReal.toReal_ofReal (pauliOutcomeProb_nonneg hρ.posSemidef x),
      smul_eq_mul]
  simp_rw [hprob, htr_eq]
  conv_lhs => simp only [sq]
  have hexpand :
      (∑ x : (Fin n → Fin 3) × (Fin n → Fin 2),
        pauliOutcomeProb ρ x *
          ((∑ i : S → Fin 4, β i * ∏ l : S, snapCoeff (i l) (x.1 l.1) (x.2 l.1)) *
            (∑ j : S → Fin 4, β j * ∏ l : S, snapCoeff (j l) (x.1 l.1) (x.2 l.1)))) =
      ∑ i : S → Fin 4, ∑ j : S → Fin 4,
        β i * β j * (∏ l : S, shadowFrameMat1 (i l) (j l)) *
          ((ρ * embedOn S (Matrix.piKronecker fun l : S ↦
            pauliUnscaled (framePairIdx (i l) (j l)))).trace).re := by
    simp_rw [pauliOutcomeProb_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : (∑ x : (Fin n → Fin 3) × (Fin n → Fin 2),
        (1 / 3 : ℝ) ^ n * ((ρ * pauliMeasurementProj x.1 x.2).trace).re *
          (β i * (∏ l : S, snapCoeff (i l) (x.1 l.1) (x.2 l.1)) *
            (β j * ∏ l : S, snapCoeff (j l) (x.1 l.1) (x.2 l.1)))) =
        β i * β j * ∑ x : (Fin n → Fin 3) × (Fin n → Fin 2),
          ((1 / 3 : ℝ) ^ n * ((∏ l : S, snapCoeff (i l) (x.1 l.1) (x.2 l.1)) *
            (∏ l : S, snapCoeff (j l) (x.1 l.1) (x.2 l.1)))) *
            ((ρ * pauliMeasurementProj x.1 x.2).trace).re := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hm, hsite_sum i j]; ring
  rw [hexpand]
  let e4 : (S → Fin 4) ≃ (Fin S.card → Fin 4) := Equiv.piCongrLeft (fun _ ↦ Fin 4) S.equivFin
  let v : (Fin S.card → Fin 4) → ℝ := fun i ↦ |β (e4.symm i)|
  have hle_quad :
      (∑ i : S → Fin 4, ∑ j : S → Fin 4,
        β i * β j * (∏ l : S, shadowFrameMat1 (i l) (j l)) *
          ((ρ * embedOn S (Matrix.piKronecker fun l : S ↦
            pauliUnscaled (framePairIdx (i l) (j l)))).trace).re) ≤
      ∑ i : Fin S.card → Fin 4, ∑ j : Fin S.card → Fin 4,
        v i * shadowFrameMat S.card i j * v j := by
    calc _ ≤ ∑ i : S → Fin 4, ∑ j : S → Fin 4,
          |β i| * (∏ l : S, shadowFrameMat1 (i l) (j l)) * |β j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          have hK_nn : 0 ≤ ∏ l : S, shadowFrameMat1 (i l) (j l) :=
            Finset.prod_nonneg fun l _ ↦ shadowFrameMat1_nonneg _ _
          have htr_le := abs_re_trace_mul_embedOn_pauliUnscaled_le_one S hρ
            (fun l ↦ framePairIdx (i l) (j l))
          calc β i * β j * (∏ l : S, shadowFrameMat1 (i l) (j l)) *
                ((ρ * embedOn S _).trace).re
              ≤ |β i| * |β j| * (∏ l : S, shadowFrameMat1 (i l) (j l)) *
                  |((ρ * embedOn S _).trace).re| := (le_abs_self _).trans_eq
                (by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hK_nn])
            _ ≤ |β i| * |β j| * (∏ l : S, shadowFrameMat1 (i l) (j l)) * 1 :=
                mul_le_mul_of_nonneg_left htr_le (by positivity)
            _ = |β i| * (∏ l : S, shadowFrameMat1 (i l) (j l)) * |β j| := by ring
      _ = ∑ i : Fin S.card → Fin 4, ∑ j : Fin S.card → Fin 4,
          v i * shadowFrameMat S.card i j * v j := by
        refine Fintype.sum_equiv e4 _ _ fun i ↦ Fintype.sum_equiv e4 _ _ fun j ↦ ?_
        have hK_eq :
            ∏ l : S, shadowFrameMat1 (i l) (j l) = shadowFrameMat S.card (e4 i) (e4 j) := by
          rw [shadowFrameMat_def]
          convert Fintype.prod_equiv S.equivFin (fun l ↦ shadowFrameMat1 (i l) (j l))
            (fun m ↦ shadowFrameMat1 (e4 i m) (e4 j m)) fun l ↦ by simp [e4]
        simp only [v, Equiv.symm_apply_apply, hK_eq]
  have hparseval : ∑ i : Fin S.card → Fin 4, v i ^ 2 = (1 / 2 : ℝ) ^ S.card * ‖O_S‖ ^ 2 := by
    rw [Fintype.sum_equiv e4.symm _ (fun i ↦ β i ^ 2) fun i ↦ by simp [v, sq_abs]]
    let e2 : (Fin S.card → Fin 2) ≃ (S → Fin 2) :=
      Equiv.piCongrLeft' (fun _ ↦ Fin 2) S.equivFin.symm
    let O_S' : Matrix (Fin S.card → Fin 2) (Fin S.card → Fin 2) ℂ := O_S.submatrix e2 e2
    have hO_S' : O_S'.IsHermitian := by rw [IsHermitian, Matrix.conjTranspose_submatrix, hOS.eq]
    have hnorm_eq : ‖O_S'‖ ^ 2 = ‖O_S‖ ^ 2 := by
      simp only [Matrix.frobenius_norm_sq_eq_sum_normSq, O_S', submatrix_apply]
      exact (Fintype.sum_equiv e2 _ _ fun x ↦ Fintype.sum_equiv e2 _ _ fun y ↦ rfl)
    have hcoeff_eq : ∀ i : S → Fin 4, α i = coeffTensor O_S' (e4 i) := fun i ↦ by
      dsimp only [α, σ]; rw [coeffTensor_apply]; congr 1
      have hsub : (Matrix.piKronecker fun l : S ↦ scaledPauli (i l)).submatrix e2 e2 =
          pauliString S.card (e4 i) := by
        ext x y; simp only [submatrix_apply, Matrix.piKronecker_apply, pauliString_apply]
        exact Fintype.prod_equiv S.equivFin _ _ fun l ↦ by simp [e2, e4, Equiv.piCongrLeft']
      dsimp only [O_S']
      rw [← hsub, Matrix.submatrix_mul_equiv]
      simp only [Matrix.trace, Matrix.diag_apply, submatrix_apply]
      exact (Equiv.sum_comp e2 _).symm
    have hsum_α : ∑ i : S → Fin 4, α i ^ 2 = ‖O_S‖ ^ 2 := by
      simp_rw [hcoeff_eq]
      rw [Fintype.sum_equiv e4 _ (fun j ↦ coeffTensor O_S' j ^ 2) fun _ ↦ rfl,
        ← frobeniusNorm_sq_eq_sum_sq_coeffTensor hO_S', hnorm_eq]
    have hβsq : ∀ i : S → Fin 4, β i ^ 2 = (1 / 2 : ℝ) ^ S.card * α i ^ 2 := fun i ↦ by
      simp only [β, mul_pow, one_div, inv_pow, ← pow_mul]
      rw [mul_comm S.card 2, pow_mul, Real.sq_sqrt (by norm_num)]
    simp_rw [hβsq, ← Finset.mul_sum, hsum_α]
  have hnorm_bd : ‖O_S‖ ^ 2 ≤ (2 : ℝ) ^ S.card *
      ‖Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ) O_S‖ ^ 2 := by
    simpa [Fintype.card_fun, Fintype.card_coe] using frobeniusNorm_sq_le_card_mul_opNorm_sq O_S
  have h4k : (4 : ℝ) ^ S.card ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hSk
  calc _ ≤ ∑ i, ∑ j, v i * shadowFrameMat S.card i j * v j := hle_quad
    _ ≤ (4 : ℝ) ^ S.card * ∑ i, v i ^ 2 := quadForm_shadowFrameMat_le S.card v
    _ = (4 : ℝ) ^ S.card * ((1 / 2 : ℝ) ^ S.card * ‖O_S‖ ^ 2) := by rw [hparseval]
    _ ≤ (4 : ℝ) ^ S.card * ((1 / 2 : ℝ) ^ S.card * ((2 : ℝ) ^ S.card *
          ‖Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ) O_S‖ ^ 2)) := by gcongr
    _ ≤ (4 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ) O_S‖ ^ 2 := by
        rw [← mul_assoc ((1 / 2 : ℝ) ^ S.card), ← mul_pow,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul]
        exact mul_le_mul_of_nonneg_right h4k (sq_nonneg _)

/-- **HKP Proposition 3 (`k`-local variance bound)**: for `S.card ≤ k` and Hermitian `O_S`,
`Var[Re tr(embedOn S O_S * shadowSnapshot)] ≤ 4^k ‖O_S‖_op^2`. -/
theorem variance_re_trace_mul_shadowSnapshot_embedOn_le {n k : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    {S : Finset (Fin n)} (hSk : S.card ≤ k)
    {O_S : Matrix (S → Fin 2) (S → Fin 2) ℂ} (hOS : O_S.IsHermitian) :
    ProbabilityTheory.variance
        (fun x ↦ ((embedOn S O_S * shadowSnapshot x.1 x.2).trace).re)
        (pauliOutcomePMF ρ hρ).toMeasure ≤
      (4 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ) O_S‖ ^ 2 :=
  (ProbabilityTheory.variance_le_expectation_sq Measurable.of_discrete.aestronglyMeasurable).trans
    (expectation_sq_re_trace_mul_shadowSnapshot_embedOn_le hρ hSk hOS)

/-- Finite-sum `L^2` triangle inequality under `pauliOutcomePMF ρ hρ`:
`E[(∑ l, Re tr(O_l * shadowSnapshot))^2] ≤ (∑ l, √(E[(Re tr(O_l * shadowSnapshot))^2]))^2`. -/
theorem expectation_sq_re_trace_mul_shadowSnapshot_sum_le {n P : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    (O : Fin P → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    ∫ x, (((∑ l : Fin P, O l) * shadowSnapshot x.1 x.2).trace).re ^ 2
        ∂(pauliOutcomePMF ρ hρ).toMeasure ≤
      (∑ l : Fin P, Real.sqrt (∫ x, ((O l * shadowSnapshot x.1 x.2).trace).re ^ 2
        ∂(pauliOutcomePMF ρ hρ).toMeasure)) ^ 2 := by
  let f : Fin P → (Fin n → Fin 3) × (Fin n → Fin 2) → ℝ := fun l x ↦
    ((O l * shadowSnapshot x.1 x.2).trace).re
  have hsum : ∀ x, (((∑ l : Fin P, O l) * shadowSnapshot x.1 x.2).trace).re =
      ∑ l : Fin P, f l x := fun x ↦ by rw [Finset.sum_mul, trace_sum, Complex.re_sum]
  have hprob : ∀ g : ((Fin n → Fin 3) × (Fin n → Fin 2)) → ℝ,
      ∫ x, g x ∂(pauliOutcomePMF ρ hρ).toMeasure = ∑ x, pauliOutcomeProb ρ x * g x := fun g ↦ by
    rw [PMF.integral_eq_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pauliOutcomePMF_apply, ENNReal.toReal_ofReal (pauliOutcomeProb_nonneg hρ.posSemidef x),
      smul_eq_mul]
  have hcs : ∀ l₁ l₂ : Fin P,
      ∑ x, pauliOutcomeProb ρ x * (f l₁ x * f l₂ x) ≤
        Real.sqrt (∑ x, pauliOutcomeProb ρ x * f l₁ x ^ 2) *
          Real.sqrt (∑ x, pauliOutcomeProb ρ x * f l₂ x ^ 2) := fun l₁ l₂ ↦ by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x ↦ Real.sqrt (pauliOutcomeProb ρ x) * f l₁ x)
      (fun x ↦ Real.sqrt (pauliOutcomeProb ρ x) * f l₂ x)
    have hl : ∑ x, (Real.sqrt (pauliOutcomeProb ρ x) * f l₁ x) *
          (Real.sqrt (pauliOutcomeProb ρ x) * f l₂ x) =
        ∑ x, pauliOutcomeProb ρ x * (f l₁ x * f l₂ x) := Finset.sum_congr rfl fun x _ ↦ by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (pauliOutcomeProb_nonneg hρ.posSemidef x)]
    have hr : ∀ l, ∑ x, (Real.sqrt (pauliOutcomeProb ρ x) * f l x) ^ 2 =
        ∑ x, pauliOutcomeProb ρ x * f l x ^ 2 := fun l ↦ Finset.sum_congr rfl fun x _ ↦ by
      rw [mul_pow, Real.sq_sqrt (pauliOutcomeProb_nonneg hρ.posSemidef x)]
    rw [hl, hr l₁, hr l₂] at hsq
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq
      (Real.sqrt_mul (Finset.sum_nonneg fun x _ ↦
        mul_nonneg (pauliOutcomeProb_nonneg hρ.posSemidef x) (sq_nonneg _)) _)
  have hLHS : ∫ x, (((∑ l : Fin P, O l) * shadowSnapshot x.1 x.2).trace).re ^ 2
        ∂(pauliOutcomePMF ρ hρ).toMeasure =
      ∑ l₁ : Fin P, ∑ l₂ : Fin P, ∑ x, pauliOutcomeProb ρ x * (f l₁ x * f l₂ x) := by
    rw [hprob]
    have h1 : (∑ x, pauliOutcomeProb ρ x *
          (((∑ l : Fin P, O l) * shadowSnapshot x.1 x.2).trace).re ^ 2) =
        ∑ x, ∑ l₁ : Fin P, ∑ l₂ : Fin P, pauliOutcomeProb ρ x * (f l₁ x * f l₂ x) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [hsum x, sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l₁ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
    rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_comm
  have hterm_eq : ∀ l : Fin P, ∑ x, pauliOutcomeProb ρ x * f l x ^ 2 =
      ∫ x, ((O l * shadowSnapshot x.1 x.2).trace).re ^ 2 ∂(pauliOutcomePMF ρ hρ).toMeasure :=
    fun l ↦ (hprob _).symm
  have hRHS : (∑ l₁ : Fin P, ∑ l₂ : Fin P,
        Real.sqrt (∑ x, pauliOutcomeProb ρ x * f l₁ x ^ 2) *
          Real.sqrt (∑ x, pauliOutcomeProb ρ x * f l₂ x ^ 2)) =
      (∑ l : Fin P, Real.sqrt (∫ x, ((O l * shadowSnapshot x.1 x.2).trace).re ^ 2
        ∂(pauliOutcomePMF ρ hρ).toMeasure)) ^ 2 := by
    simp_rw [hterm_eq]
    refine (Finset.sum_congr rfl fun l₁ _ ↦ (Finset.mul_sum _ _ _).symm).trans ?_
    rw [← Finset.sum_mul, ← sq]
  rw [hLHS, ← hRHS]
  exact Finset.sum_le_sum fun l₁ _ ↦ Finset.sum_le_sum fun l₂ _ ↦ hcs l₁ l₂


end LocalVarianceBound

end Papers.arxiv_2512_03333
