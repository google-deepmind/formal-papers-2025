module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bernardi, Antonio Canale, Marco
   Stefanucci, "Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
   Penalties", arXiv:2511.21595 (v3), https://arxiv.org/abs/2511.21595. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.DegreesOfFreedom
public import Papers.arxiv_2511_21595.AdaptiveGroupLassoComparison
public import Papers.arxiv_2511_21595.Defs
public import Papers.arxiv_2511_21595.GroupPenalty
public import Papers.arxiv_2511_21595.TechnicalLemmas

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.IntervalCases

/-!
# Adaptive Group Lasso Counterexamples (Theorem 6 Proof Matrix and Corollary 8)

Genuine-carrier non-orthonormal counterexamples for Section 2.3 and Appendix A of Mauro Bernardi,
Antonio Canale, and Marco Stefanucci, *"Degrees of Freedom in Penalized Regression: Model Selection
with Adaptive Penalties"*, `arXiv:2511.21595v3`, proved under standard Lean axioms.

## Main declarations

- `thm6_nonortho_ols_deriv_counterexample`: witnesses that for a non-orthonormal full-column-rank
  design (`n = 3`, `G = 2`), differentiating the active group OLS block $\hat{\beta}_g^{\mathsf{LS}}
  = P_g^\top y$ gives $P_g^\top \neq X_g^\top$ and $M_S \Phi_S P_S^\top \neq M_S \Phi_S M_S^\top$,
  while `adaGroupLassoDofEst` stays invariant because $(I_n + \gamma B)^{-1}$ preserves the trace.
- `coro8_partial_active_counterexample`, `coro8_full_active_strict_counterexample`: genuine
  full-rank non-orthonormal counterexamples showing the unguarded Corollary 8 inequality can fail
  even with strictly decreasing weights, full active support, and strictly positive groupwise
  inner products.

## Source correspondence

- `\label{th:df_adaglasso_general_weights}` (`secs/5_appendix_A.tex:490,508`):
  `thm6_nonortho_ols_deriv_counterexample`.
- `\label{coro:bounds_df_adaglasso}` (`secs/2_theory.tex:226-230`, `secs/5_appendix_A.tex:538-548`):
  `coro8_partial_active_counterexample`, `coro8_full_active_strict_counterexample`.

## Formalization notes

See `Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2511_21595

open Matrix ProbabilityTheory Set
open scoped BigOperators

section Helpers

private lemma sum_fin_eq_two {m : ℕ} (hm : m = 2) (f : Fin m → ℝ) :
    (∑ k : Fin m, f k) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hm; exact Fin.sum_univ_two f

private lemma sum_fin_eq_one {m : ℕ} (hm : m = 1) (f : Fin m → ℝ) :
    (∑ k : Fin m, f k) = f ⟨0, by omega⟩ := by
  subst hm; exact Fin.sum_univ_one f

private lemma sum_groupIdx_two_one {nGroup : Fin 2 → ℕ} (h0 : nGroup 0 = 2) (h1 : nGroup 1 = 1)
    (f : GroupIdx nGroup → ℝ) :
    (∑ idx : GroupIdx nGroup, f idx) =
      f ⟨0, ⟨0, by omega⟩⟩ + f ⟨0, ⟨1, by omega⟩⟩ + f ⟨1, ⟨0, by omega⟩⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two, sum_fin_eq_two h0, sum_fin_eq_one h1]

private lemma sum_groupIdx_one_one {nGroup : Fin 2 → ℕ} (h0 : nGroup 0 = 1) (h1 : nGroup 1 = 1)
    (f : GroupIdx nGroup → ℝ) :
    (∑ idx : GroupIdx nGroup, f idx) =
      f ⟨0, ⟨0, by omega⟩⟩ + f ⟨1, ⟨0, by omega⟩⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two, sum_fin_eq_one h0, sum_fin_eq_one h1]

private lemma sum_active_singleton0 {nGroup : Fin 2 → ℕ} {S : Finset (Fin 2)} (hS : S = {0})
    (f : ActiveGroupIdx nGroup S → ℝ) :
    (∑ x : ActiveGroupIdx nGroup S, f x) =
      ∑ k : Fin (nGroup 0), f ⟨⟨0, hS ▸ Finset.mem_singleton_self 0⟩, k⟩ := by
  subst hS; rw [Fintype.sum_sigma, Fintype.sum_unique]
  have hdef : (default : ↥({0} : Finset (Fin 2))) = ⟨0, Finset.mem_singleton_self 0⟩ :=
    Subsingleton.elim _ _
  rw [hdef]

private lemma sum_active_univ_two {nGroup : Fin 2 → ℕ} {S : Finset (Fin 2)} (hS : S = Finset.univ)
    (f : ActiveGroupIdx nGroup S → ℝ) :
    (∑ x : ActiveGroupIdx nGroup S, f x) =
      (∑ k : Fin (nGroup 0), f ⟨⟨0, hS ▸ Finset.mem_univ 0⟩, k⟩) +
        ∑ k : Fin (nGroup 1), f ⟨⟨1, hS ▸ Finset.mem_univ 1⟩, k⟩ := by
  subst hS; rw [Fintype.sum_sigma]
  let e : ↥(Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
    { toFun := fun g ↦ g.1
      invFun := fun g ↦ ⟨g, Finset.mem_univ g⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp, Fin.sum_univ_two]; rfl

private theorem inv_vecNorm_strictAntiOn (c : ℝ) (hc : 0 ≤ c) :
    StrictAntiOn (fun r : ℝ ↦ 1 / (c + r)) (Set.Ioi 0) := by
  intro a ha b hb hab; rw [Set.mem_Ioi] at ha hb
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

end Helpers

section Theorem6Counterexample

/-- **Theorem 6 Proof-Matrix Witness** (`\label{th:df_adaglasso_general_weights}`,
`secs/5_appendix_A.tex:490,508`): on `n = 3`, `G = 2`, `nGroup = ![1, 1]`, full-column-rank
non-orthonormal `X = !![1, 1; 0, 1; 0, 0]`, `y = ![4, 1, 0]`, `γ = 3`, and reciprocal weights, the
active set is `S = {0}` with regular `β̂ = (3, 0)`. Differentiating `β̂_0^{LS} = P_0ᵀ y` wrt `y`
gives `P_0ᵀ ≠ X_0ᵀ` (`e_1 ↦ -1 ≠ 0`), and `M_S Φ_S P_Sᵀ ≠ M_S Φ_S M_Sᵀ` at `(0, 1)`, whereas the
trace against `(I_3 + γ B)⁻¹` matches `trace ((G_S + γ Π_S)⁻¹ Φ_S)`. -/
theorem thm6_nonortho_ols_deriv_counterexample :
    let nGroup : Fin 2 → ℕ := ![1, 1]
    let X : Matrix (Fin 3) (GroupIdx nGroup) ℝ :=
      Matrix.of fun i idx ↦
        if i.1 = 0 then 1 else if i.1 = 1 then (if idx.1.1 = 0 then 0 else 1) else 0
    let y : Fin 3 → ℝ := ![4, 1, 0]; let γ : ℝ := 3
    let wMag : Fin 2 → ℝ → ℝ := fun _ r ↦ 1 / r
    let wDeriv : Fin 2 → ℝ → ℝ := fun _ r ↦ -1 / r ^ 2
    let wFun : (Fin 3 → ℝ) → Fin 2 → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat
    let P : Matrix (Fin 3) (GroupIdx nGroup) ℝ := X * (gramMatrix X)⁻¹
    let M_S := groupActiveDesign X S * (gramMatrix (groupActiveDesign X S))⁻¹
    let Φ_S := groupPhiMatrix wDeriv βhat βLS S
    Function.Injective X.mulVec ∧ IsRegularGroupLasso X y γ (wFun y) ∧ S = {0} ∧
      fderiv ℝ (fun z ↦ groupSlice (multipleOlsEstimate X z) 0) y ![0, 1, 0] ≠
        groupSlice (Xᵀ *ᵥ ![0, 1, 0]) 0 ∧
      (M_S * Φ_S * (groupActiveDesign P S)ᵀ) 0 1 ≠
        (M_S * Φ_S * M_Sᵀ) 0 1 ∧
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) + γ • groupShrinkMatrix X (wFun y) βhat S)⁻¹ *
          (M_S * Φ_S * (groupActiveDesign P S)ᵀ)).trace =
        ((gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix (wFun y) βhat S)⁻¹ *
          Φ_S).trace := by
  intro nGroup X y γ wMag wDeriv wFun βLS βhat S P M_S Φ_S
  have hn0 : nGroup 0 = 1 := by simp [nGroup]
  have hn1 : nGroup 1 = 1 := by simp [nGroup]
  have hk0 : ∀ (k : Fin (nGroup 0)), k = ⟨0, by omega⟩ := fun ⟨kv, hkv⟩ ↦
    Fin.ext (by omega)
  have hk1 : ∀ (k : Fin (nGroup 1)), k = ⟨0, by omega⟩ := fun ⟨kv, hkv⟩ ↦
    Fin.ext (by omega)
  have hX : Function.Injective X.mulVec := by
    intro u v huv; have h := congrFun huv
    have h1 : u ⟨1, ⟨0, by omega⟩⟩ = v ⟨1, ⟨0, by omega⟩⟩ := by
      have hx := h 1; simp only [X, Matrix.mulVec, dotProduct,
        sum_groupIdx_one_one hn0 hn1, Matrix.of_apply] at hx
      norm_num at hx; exact hx
    have h0 : u ⟨0, ⟨0, by omega⟩⟩ + u ⟨1, ⟨0, by omega⟩⟩ =
        v ⟨0, ⟨0, by omega⟩⟩ + v ⟨1, ⟨0, by omega⟩⟩ := by
      have hx := h 0; simp only [X, Matrix.mulVec, dotProduct,
        sum_groupIdx_one_one hn0 hn1, Matrix.of_apply] at hx
      norm_num at hx; exact hx
    ext ⟨g, k⟩
    have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hg with rfl | rfl
    · rw [hk0 k]; linarith
    · rw [hk1 k]; exact h1
  let GinvMat : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 1]
  let Ginv : Matrix (GroupIdx nGroup) (GroupIdx nGroup) ℝ :=
    Matrix.of fun i j ↦ GinvMat i.1 j.1
  have hG_mul : Ginv * gramMatrix X = 1 := by
    ext ⟨g₁, k₁⟩ ⟨g₂, k₂⟩
    have hg₁ : g₁ = 0 ∨ g₁ = 1 := by fin_cases g₁ <;> simp
    have hg₂ : g₂ = 0 ∨ g₂ = 1 := by fin_cases g₂ <;> simp
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · rw [hk0 k₁, hk0 k₂, Matrix.mul_apply, sum_groupIdx_one_one hn0 hn1]
      simp [Ginv, GinvMat, gramMatrix_apply, X]; norm_num
    · rw [hk0 k₁, hk1 k₂, Matrix.mul_apply, sum_groupIdx_one_one hn0 hn1]
      simp_rw [gramMatrix_apply, Fin.sum_univ_three]
      simp [Ginv, GinvMat, X]; norm_num
    · rw [hk1 k₁, hk0 k₂, Matrix.mul_apply, sum_groupIdx_one_one hn0 hn1]
      simp [Ginv, GinvMat, gramMatrix_apply, X]
    · rw [hk1 k₁, hk1 k₂, Matrix.mul_apply, sum_groupIdx_one_one hn0 hn1]
      simp_rw [gramMatrix_apply, Fin.sum_univ_three]
      simp [Ginv, GinvMat, X]
  have hGinv : (gramMatrix X)⁻¹ = Ginv := Matrix.inv_eq_left_inv hG_mul
  have hβLS : βLS = fun idx ↦ if idx.1.1 = 0 then 3 else 1 := by
    dsimp [βLS]; rw [multipleOlsEstimate_def, hGinv]
    ext ⟨g, k⟩
    have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hg with rfl | rfl
    · rw [hk0 k]
      simp only [Matrix.mulVec, dotProduct, sum_groupIdx_one_one hn0 hn1,
        Matrix.transpose_apply, Fin.sum_univ_three]
      simp [Ginv, GinvMat, X, y]; norm_num
    · rw [hk1 k]
      simp only [Matrix.mulVec, dotProduct, sum_groupIdx_one_one hn0 hn1,
        Matrix.transpose_apply, Fin.sum_univ_three]
      simp [Ginv, GinvMat, X, y]
  have hnorm_LS0 : vecNorm (groupSlice βLS 0) = 3 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) (by norm_num)).mp ?_
    rw [vecNorm_sq, sum_fin_eq_one hn0]
    simp [groupSlice_apply, hβLS]
  have hnorm_LS1 : vecNorm (groupSlice βLS 1) = 1 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp ?_
    rw [vecNorm_sq, sum_fin_eq_one hn1]
    simp [groupSlice_apply, hβLS]
  have hw_nn : ∀ g, 0 ≤ wFun y g := fun g ↦ div_nonneg zero_le_one (vecNorm_nonneg _)
  have hw_y0 : wFun y 0 = 1 / 3 := by dsimp [wFun, wMag]; rw [hnorm_LS0]
  have hw_y1 : wFun y 1 = 1 := by dsimp [wFun, wMag]; rw [hnorm_LS1]; norm_num
  let β_cand : GroupIdx nGroup → ℝ := fun idx ↦ if idx.1.1 = 0 then 3 else 0
  have hnorm_hat0 : vecNorm (groupSlice β_cand 0) = 3 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) (by norm_num)).mp ?_
    rw [vecNorm_sq, sum_fin_eq_one hn0]
    simp [groupSlice_apply, β_cand]
  have hslice_ne0 : groupSlice β_cand 0 ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ⟨0, by omega⟩; norm_num [groupSlice_apply, β_cand] at this
  have hslice_eq1 : groupSlice β_cand 1 = 0 := funext fun k ↦ by
    rw [hk1 k]; simp [groupSlice_apply, β_cand]
  have hXβ : X *ᵥ β_cand = ![3, 0, 0] := by
    ext i; rw [Matrix.mulVec, dotProduct, sum_groupIdx_one_one hn0 hn1]
    fin_cases i <;> simp [X, β_cand]
  have hXt_res : ∀ (g : Fin 2) (k : Fin (nGroup g)),
      (Xᵀ *ᵥ (y - X *ᵥ β_cand)) ⟨g, k⟩ = if g.1 = 0 then 1 else 2 := by
    intro g k
    have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hg with rfl | rfl
    · rw [hk0 k, hXβ]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
      simp [X, y]; norm_num
    · rw [hk1 k, hXβ]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
      simp [X, y]; norm_num
  have hβhat : βhat = β_cand := by
    dsimp [βhat]; symm; rw [adaGroupLassoEst_apply,
      eq_groupLassoEst_iff_kkt hX (by norm_num [γ]) hw_nn, isGroupLassoKKT_iff]
    refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
      rcases hgd with rfl | rfl
      · ext k; rw [hk0 k, groupSlice_apply, Pi.smul_apply, smul_eq_mul, groupSlice_apply,
          hnorm_hat0, hw_y0, hXt_res]
        dsimp [β_cand, γ]; norm_num
      · exact (hg hslice_eq1).elim
    · have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
      rcases hgd with rfl | rfl
      · exact (hslice_ne0 hg).elim
      · change vecNorm (groupSlice (Xᵀ *ᵥ (y - X *ᵥ β_cand)) 1) ≤ γ * wFun y 1
        have h0 : vecNorm (groupSlice (Xᵀ *ᵥ (y - X *ᵥ β_cand)) 1) = 2 := by
          refine (sq_eq_sq₀ (vecNorm_nonneg _) (by norm_num)).mp ?_
          rw [vecNorm_sq, sum_fin_eq_one hn1]
          simp [groupSlice_apply, hXt_res]
        rw [h0, hw_y1]; norm_num [γ]
  have hreg : IsRegularGroupLasso X y γ (wFun y) := by
    rw [isRegularGroupLasso_iff, ← adaGroupLassoEst_apply X wFun γ y]
    change ∀ g, groupSlice βhat g = 0 → _
    rw [hβhat]; intro g hg
    have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hgd with rfl | rfl
    · exact (hslice_ne0 hg).elim
    · change vecNorm (groupSlice (Xᵀ *ᵥ (y - groupLassoFitted X y γ (wFun y))) 1) < γ * wFun y 1
      have h0 : vecNorm (groupSlice (Xᵀ *ᵥ (y - X *ᵥ β_cand)) 1) = 2 := by
        refine (sq_eq_sq₀ (vecNorm_nonneg _) (by norm_num)).mp ?_
        rw [vecNorm_sq, sum_fin_eq_one hn1]
        simp [groupSlice_apply, hXt_res]
      rw [groupLassoFitted_def, ← adaGroupLassoEst_apply X wFun γ y]
      change vecNorm (groupSlice (Xᵀ *ᵥ (y - X *ᵥ βhat)) 1) < _
      rw [hβhat, h0, hw_y1]; norm_num [γ]
  have hS : S = {0} := by
    ext g; rw [mem_groupActiveSet_iff, hβhat]
    have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hgd with rfl | rfl
    · simp [hslice_ne0]
    · simp [hslice_eq1]
  let L_lin : (Fin 3 → ℝ) →ₗ[ℝ] (Fin (nGroup 0) → ℝ) :=
    { toFun := fun z ↦ groupSlice (multipleOlsEstimate X z) 0
      map_add' := fun z₁ z₂ ↦ by
        ext k; simp only [groupSlice_apply, multipleOlsEstimate_def, Matrix.mulVec_add,
          Pi.add_apply]
      map_smul' := fun c z ↦ by
        ext k; simp only [groupSlice_apply, multipleOlsEstimate_def, Matrix.mulVec_smul,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin (nGroup 0) → ℝ) := L_lin.toContinuousLinearMap
  have hL_fderiv : fderiv ℝ (fun z ↦ groupSlice (multipleOlsEstimate X z) 0) y = L :=
    L.hasFDerivAt.fderiv
  have hfderiv_ne : fderiv ℝ (fun z ↦ groupSlice (multipleOlsEstimate X z) 0) y ![0, 1, 0] ≠
      groupSlice (Xᵀ *ᵥ ![0, 1, 0]) 0 := by
    rw [hL_fderiv]; intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    change groupSlice (multipleOlsEstimate X ![0, 1, 0]) 0 ⟨0, by omega⟩ =
      groupSlice (Xᵀ *ᵥ ![0, 1, 0]) 0 ⟨0, by omega⟩ at h0
    simp only [groupSlice_apply, multipleOlsEstimate_def, hGinv, Matrix.mulVec, dotProduct,
      sum_groupIdx_one_one hn0 hn1, Matrix.transpose_apply, Fin.sum_univ_three] at h0
    simp [Ginv, GinvMat, X] at h0
  have hP01 : P 1 ⟨0, ⟨0, by omega⟩⟩ = -1 := by
    dsimp [P]; rw [hGinv, Matrix.mul_apply, sum_groupIdx_one_one hn0 hn1]
    simp [X, Ginv, GinvMat]
  have hG_S : gramMatrix (groupActiveDesign X S) = 1 := by
    ext ⟨⟨g₁, hg₁⟩, k₁⟩ ⟨⟨g₂, hg₂⟩, k₂⟩
    have h1 : g₁ = 0 := Finset.mem_singleton.mp (hS ▸ hg₁)
    have h2 : g₂ = 0 := Finset.mem_singleton.mp (hS ▸ hg₂)
    subst h1; subst h2; rw [hk0 k₁, hk0 k₂]
    simp [gramMatrix_apply, X]
  have hC_ne : (M_S * Φ_S * (groupActiveDesign P S)ᵀ) 0 1 ≠ (M_S * Φ_S * M_Sᵀ) 0 1 := by
    intro heq
    have hM0 : ∀ hg k, M_S 0 ⟨⟨0, hg⟩, k⟩ = 1 := fun hg k ↦ by
      rw [hk0 k]; dsimp [M_S]; rw [hG_S, inv_one, Matrix.mul_one, groupActiveDesign_apply]
      simp [X]
    have hM1 : ∀ hg k, M_S 1 ⟨⟨0, hg⟩, k⟩ = 0 := fun hg k ↦ by
      rw [hk0 k]; dsimp [M_S]; rw [hG_S, inv_one, Matrix.mul_one, groupActiveDesign_apply]
      simp [X]
    have hPhi00 : ∀ hg₁ hg₂ k₁ k₂,
        Φ_S ⟨⟨0, hg₁⟩, k₁⟩ ⟨⟨0, hg₂⟩, k₂⟩ = -1 / 9 := fun hg₁ hg₂ k₁ k₂ ↦ by
      rw [hk0 k₁, hk0 k₂]; dsimp [Φ_S]; rw [groupPhiMatrix_apply_same, groupPhiBlock_apply]
      have hhat0 : vecNorm (groupSlice βhat 0) = 3 := by rw [hβhat]; exact hnorm_hat0
      rw [hhat0, hnorm_LS0, hβhat, hβLS]
      simp only [groupSlice_apply, β_cand, wDeriv]; norm_num
    have hP01' : ∀ hg k, groupActiveDesign P S 1 ⟨⟨0, hg⟩, k⟩ = -1 := fun hg k ↦ by
      rw [hk0 k, groupActiveDesign_apply]; exact hP01
    simp_rw [Matrix.mul_apply, sum_active_singleton0 hS, sum_fin_eq_one hn0] at heq
    simp only [Matrix.transpose_apply, hM0, hM1, hPhi00, hP01'] at heq
    norm_num at heq
  have hPtX : (groupActiveDesign P S)ᵀ * groupActiveDesign X S = 1 := by
    have hPX : Pᵀ * X = 1 := by
      have hG_pd : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
      have hG_unit : IsUnit (gramMatrix X).det := (isUnit_iff_isUnit_det _).mp hG_pd.isUnit
      have hsymm : ((gramMatrix X)⁻¹)ᵀ = (gramMatrix X)⁻¹ := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          hG_pd.inv.isHermitian
      dsimp [P]; rw [Matrix.transpose_mul, hsymm, Matrix.mul_assoc, ← gramMatrix_def,
        Matrix.nonsing_inv_mul _ hG_unit]
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    have ha := congrFun (congrFun hPX ⟨a.1.1, a.2⟩) ⟨b.1.1, b.2⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at ha
    have hiff : (⟨a.1.1, a.2⟩ : GroupIdx nGroup) = ⟨b.1.1, b.2⟩ ↔ a = b := by
      rcases a with ⟨⟨g₁, hg₁⟩, k₁⟩; rcases b with ⟨⟨g₂, hg₂⟩, k₂⟩
      constructor
      · intro h; have h1 : g₁ = g₂ := congrArg Sigma.fst h; subst h1
        exact Sigma.ext (Subtype.ext rfl) (Sigma.ext_iff.mp h).2
      · intro h; cases h; rfl
    simpa only [Matrix.transpose_apply, groupActiveDesign_apply, hiff] using ha
  have hPi_psd := posSemidef_groupPiMatrix (w := wFun y) (β := βhat) (S := S)
    (fun g _ ↦ hw_nn g) (fun g hg ↦ mem_groupActiveSet_iff.mp hg)
  have htr_eq :
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) + γ • groupShrinkMatrix X (wFun y) βhat S)⁻¹ *
          (M_S * Φ_S * (groupActiveDesign P S)ᵀ)).trace =
        ((gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix (wFun y) βhat S)⁻¹ *
          Φ_S).trace := by
    rw [groupShrinkMatrix_def]
    exact trace_one_add_smul_inv_mul_eq (injective_groupActiveDesign hX S) hPi_psd
      (by norm_num [γ]) Φ_S hPtX
  exact ⟨hX, hreg, hS, hfderiv_ne, hC_ne, htr_eq⟩

end Theorem6Counterexample

section Corollary8Counterexamples

/-- **Corollary 8 Non-Orthonormal Counterexample (Partial Active Set)**: on `n = 4`, `G = 2`,
`nGroup = ![2, 1]`, full-column-rank `X = !![10, -1, -24; 1, 0, -1; 0, 0, 1; 0, 0, 0]`,
`y = ![10, 2, 1, 0]`, `γ = 5`, and reciprocal decreasing weights `w_g(r) = 1 / r`, the regular
solution has `S = {0}` with `0 ≤ β̂_g ⬝ᵥ β̂_g^{LS}` on all groups yet
`adaGroupLassoDofEst - groupLassoDofEst = -1 / 75 < 0`. -/
theorem coro8_partial_active_counterexample :
    let nGroup : Fin 2 → ℕ := ![2, 1]
    let Xmat : Matrix (Fin 4) (Fin 3) ℝ := !![10, -1, -24; 1, 0, -1; 0, 0, 1; 0, 0, 0]
    let X : Matrix (Fin 4) (GroupIdx nGroup) ℝ := Matrix.of fun i idx ↦
      if idx.1.1 = 0 then (if idx.2.1 = 0 then Xmat i 0 else Xmat i 1) else Xmat i 2
    let y : Fin 4 → ℝ := ![10, 2, 1, 0]; let γ : ℝ := 5
    let wMag : Fin 2 → ℝ → ℝ := fun _ r ↦ 1 / r
    let wDeriv : Fin 2 → ℝ → ℝ := fun _ r ↦ -1 / r ^ 2
    let wFun : (Fin 4 → ℝ) → Fin 2 → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    Function.Injective X.mulVec ∧ (∀ g, StrictAntiOn (wMag g) (Set.Ioi 0)) ∧
      (∀ g r, 0 < r → HasDerivAt (wMag g) (wDeriv g r) r ∧ wDeriv g r < 0) ∧
      IsRegularGroupLasso X y γ (wFun y) ∧ groupActiveSet βhat = {0} ∧
      (∀ g : Fin 2, 0 ≤ groupSlice βhat g ⬝ᵥ groupSlice βLS g) ∧
      adaGroupLassoDofEst X wMag wDeriv γ y - groupLassoDofEst X γ (wFun y) y = -1 / 75 ∧
      adaGroupLassoDofEst X wMag wDeriv γ y < groupLassoDofEst X γ (wFun y) y := by
  intro nGroup Xmat X y γ wMag wDeriv wFun βLS βhat
  have hn0 : nGroup 0 = 2 := by simp [nGroup]
  have hn1 : nGroup 1 = 1 := by simp [nGroup]
  have hk0 : ∀ (k : Fin (nGroup 0)), k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ :=
    fun ⟨kv, hkv⟩ ↦ by rcases (by omega : kv = 0 ∨ kv = 1) with rfl | rfl <;> simp
  have hk1 : ∀ (k : Fin (nGroup 1)), k = ⟨0, by omega⟩ := fun ⟨kv, hkv⟩ ↦
    Fin.ext (by omega)
  have hX : Function.Injective X.mulVec := by
    intro u v huv; have h := congrFun huv
    have h2 : u ⟨1, ⟨0, by omega⟩⟩ = v ⟨1, ⟨0, by omega⟩⟩ := by
      have hx := h 2; simp only [Matrix.mulVec, dotProduct,
        sum_groupIdx_two_one hn0 hn1, X, Xmat] at hx
      norm_num at hx; exact hx
    have h1 : u ⟨0, ⟨0, by omega⟩⟩ - u ⟨1, ⟨0, by omega⟩⟩ =
        v ⟨0, ⟨0, by omega⟩⟩ - v ⟨1, ⟨0, by omega⟩⟩ := by
      have hx := h 1; simp only [Matrix.mulVec, dotProduct,
        sum_groupIdx_two_one hn0 hn1, X, Xmat] at hx
      norm_num at hx; exact hx
    have h0 : 10 * u ⟨0, ⟨0, by omega⟩⟩ - u ⟨0, ⟨1, by omega⟩⟩ -
        24 * u ⟨1, ⟨0, by omega⟩⟩ = 10 * v ⟨0, ⟨0, by omega⟩⟩ - v ⟨0, ⟨1, by omega⟩⟩ -
        24 * v ⟨1, ⟨0, by omega⟩⟩ := by
      have hx := h 0; simp only [Matrix.mulVec, dotProduct,
        sum_groupIdx_two_one hn0 hn1, X, Xmat] at hx
      norm_num at hx; exact hx
    ext ⟨g, k⟩
    have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hg with rfl | rfl
    · rcases hk0 k with rfl | rfl <;> linarith
    · rw [hk1 k]; exact h2
  let βLS_cand : GroupIdx nGroup → ℝ := fun ⟨g, k⟩ ↦
    if g.1 = 0 then (if k.1 = 0 then 3 else -4) else 1
  have hX_LS : X *ᵥ βLS_cand = y := by
    ext i; rw [Matrix.mulVec, dotProduct, sum_groupIdx_two_one hn0 hn1]
    fin_cases i <;> simp [X, Xmat, βLS_cand, y] <;> norm_num
  have hβLS : βLS = βLS_cand := by
    dsimp [βLS]; symm; rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate
      ((isUnit_det_gramMatrix_iff_injective X).mpr hX)]
    intro β _; simp only [olsObjective_apply, hX_LS, sub_self, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_LS0 : vecNorm (groupSlice βLS 0) = 5 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) (by norm_num)).mp ?_
    rw [vecNorm_sq, sum_fin_eq_two hn0]
    simp [groupSlice_apply, hβLS, βLS_cand]; norm_num
  have hnorm_LS1 : vecNorm (groupSlice βLS 1) = 1 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp ?_
    rw [vecNorm_sq, sum_fin_eq_one hn1]
    simp [groupSlice_apply, hβLS, βLS_cand]
  have hw_nn : ∀ g, 0 ≤ wFun y g := fun g ↦ div_nonneg zero_le_one (vecNorm_nonneg _)
  let β_cand : GroupIdx nGroup → ℝ := fun ⟨g, k⟩ ↦
    if g.1 = 0 then (if k.1 = 0 then 1 else 0) else 0
  have hnorm_hat0 : vecNorm (groupSlice β_cand 0) = 1 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp ?_
    rw [vecNorm_sq, sum_fin_eq_two hn0]
    simp [groupSlice_apply, β_cand]
  have hslice_hat0 : groupSlice β_cand 0 ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ⟨0, by omega⟩; norm_num [groupSlice_apply, β_cand] at this
  have hslice_hat1 : groupSlice β_cand 1 = 0 := funext fun k ↦ by
    rw [hk1 k]; simp [groupSlice_apply, β_cand]
  have hres : y - X *ᵥ β_cand = ![0, 1, 1, 0] := by
    ext i; rw [Pi.sub_apply, Matrix.mulVec, dotProduct, sum_groupIdx_two_one hn0 hn1]
    fin_cases i
    · simp [X, Xmat, β_cand, y]
    · simp [X, Xmat, β_cand, y]; norm_num
    · simp [X, Xmat, β_cand, y]
    · simp [X, Xmat, β_cand, y]
  have hXt_res : ∀ (g : Fin 2) (k : Fin (nGroup g)),
      (Xᵀ *ᵥ (y - X *ᵥ β_cand)) ⟨g, k⟩ = if g.1 = 0 then (if k.1 = 0 then 1 else 0) else 0 := by
    intro g k; rw [hres]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
    have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hgd with rfl | rfl
    · rcases hk0 k with rfl | rfl
      · simp [X, Xmat]
      · simp [X, Xmat]
    · rw [hk1 k]; simp [X, Xmat]
  have hw_y0 : wFun y 0 = 1 / 5 := by dsimp [wFun, wMag]; rw [hnorm_LS0]
  have hw_y1 : wFun y 1 = 1 := by dsimp [wFun, wMag]; rw [hnorm_LS1]; norm_num
  have hβhat : βhat = β_cand := by
    dsimp [βhat]; symm; rw [adaGroupLassoEst_apply,
      eq_groupLassoEst_iff_kkt hX (by norm_num [γ]) hw_nn, isGroupLassoKKT_iff]
    refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
      rcases hgd with rfl | rfl
      · ext k
        rw [groupSlice_apply, Pi.smul_apply, smul_eq_mul, groupSlice_apply, hnorm_hat0, hw_y0,
          hXt_res]
        rcases hk0 k with rfl | rfl
        · dsimp [β_cand, γ]; norm_num
        · simp [β_cand]
      · exact (hg hslice_hat1).elim
    · have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
      rcases hgd with rfl | rfl
      · exact (hslice_hat0 hg).elim
      · change vecNorm (groupSlice (Xᵀ *ᵥ (y - X *ᵥ β_cand)) 1) ≤ γ * wFun y 1
        have h0 : groupSlice (Xᵀ *ᵥ (y - X *ᵥ β_cand)) 1 = 0 := funext fun k ↦ by
          rw [hk1 k]; simp [groupSlice_apply, hXt_res]
        rw [h0, vecNorm_zero, hw_y1]; norm_num [γ]
  have hreg : IsRegularGroupLasso X y γ (wFun y) := by
    rw [isRegularGroupLasso_iff, ← adaGroupLassoEst_apply X wFun γ y]
    change ∀ g, groupSlice βhat g = 0 → _
    rw [hβhat]; intro g hg
    have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hgd with rfl | rfl
    · exact (hslice_hat0 hg).elim
    · change vecNorm (groupSlice (Xᵀ *ᵥ (y - groupLassoFitted X y γ (wFun y))) 1) < γ * wFun y 1
      have h0 : groupSlice (Xᵀ *ᵥ (y - X *ᵥ β_cand)) 1 = 0 := funext fun k ↦ by
        rw [hk1 k]; simp [groupSlice_apply, hXt_res]
      rw [groupLassoFitted_def, ← adaGroupLassoEst_apply X wFun γ y]
      change vecNorm (groupSlice (Xᵀ *ᵥ (y - X *ᵥ βhat)) 1) < _
      rw [hβhat, h0, vecNorm_zero, hw_y1]; norm_num [γ]
  have hS : groupActiveSet βhat = {0} := by
    ext g; rw [mem_groupActiveSet_iff, hβhat]
    have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hgd with rfl | rfl
    · simp [hslice_hat0]
    · simp [hslice_hat1]
  have hdot : ∀ g : Fin 2, 0 ≤ groupSlice βhat g ⬝ᵥ groupSlice βLS g := fun g ↦ by
    rw [hβhat, hβLS]
    have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hgd with rfl | rfl
    · rw [dotProduct, sum_fin_eq_two hn0]; simp [groupSlice_apply, β_cand, βLS_cand]
    · rw [hslice_hat1, zero_dotProduct]
  let S := groupActiveSet βhat
  let M : Matrix (ActiveGroupIdx nGroup S) (ActiveGroupIdx nGroup S) ℝ :=
    gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix (wFun y) βhat S
  let MinvMat : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 51, 5 / 51; 5 / 51, 101 / 102]
  let toFin2 : ActiveGroupIdx nGroup S → Fin 2 := fun i ↦
    if i.2.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  let Minv : Matrix (ActiveGroupIdx nGroup S) (ActiveGroupIdx nGroup S) ℝ :=
    Matrix.of fun i j ↦ MinvMat (toFin2 i) (toFin2 j)
  have hM_entry : ∀ (k₁ k₂ : Fin (nGroup 0)) (hg₁ : 0 ∈ S) (hg₂ : 0 ∈ S),
      M ⟨⟨0, hg₁⟩, k₁⟩ ⟨⟨0, hg₂⟩, k₂⟩ =
        (!![101, -10; -10, 2] : Matrix (Fin 2) (Fin 2) ℝ)
          (if k₁.1 = 0 then 0 else 1) (if k₂.1 = 0 then 0 else 1) := by
    intro k₁ k₂ hg₁ hg₂
    dsimp [M]; rw [gramMatrix_apply, groupPiMatrix_apply_same, groupPiBlock_apply, hβhat,
      hnorm_hat0, hw_y0]
    rcases hk0 k₁ with rfl | rfl <;> rcases hk0 k₂ with rfl | rfl <;>
      simp [groupActiveDesign_apply, X, Xmat, groupSlice_apply, β_cand, γ, Fin.sum_univ_four] <;>
      norm_num
  have hM_mul : Minv * M = 1 := by
    ext ⟨⟨g₁, hg₁⟩, k₁⟩ ⟨⟨g₂, hg₂⟩, k₂⟩
    have h1 : g₁ = 0 := Finset.mem_singleton.mp (hS ▸ hg₁)
    have h2 : g₂ = 0 := Finset.mem_singleton.mp (hS ▸ hg₂)
    subst h1; subst h2
    rw [Matrix.mul_apply, sum_active_singleton0 hS, sum_fin_eq_two hn0]
    simp only [Minv, Matrix.of_apply, toFin2, hM_entry]
    change _ = if (⟨⟨0, hg₁⟩, k₁⟩ : ActiveGroupIdx nGroup S) = ⟨⟨0, hg₂⟩, k₂⟩ then (1 : ℝ) else 0
    rcases hk0 k₁ with rfl | rfl <;> rcases hk0 k₂ with rfl | rfl <;>
      simp [MinvMat] <;> norm_num
  have hMinv : M⁻¹ = Minv := Matrix.inv_eq_left_inv hM_mul
  let minvFn : Fin 2 → Fin 2 → ℝ := ![![1 / 51, 5 / 51], ![5 / 51, 101 / 102]]
  have hMinv_entry : ∀ i j : ActiveGroupIdx nGroup S,
      M⁻¹ i j = minvFn (toFin2 i) (toFin2 j) := fun i j ↦ by
    rw [hMinv]; rfl
  let phiFn : Fin 2 → Fin 2 → ℝ := ![![-3 / 125, 4 / 125], ![0, 0]]
  have hPhi_entry : ∀ i j : ActiveGroupIdx nGroup S,
      groupPhiMatrix wDeriv βhat βLS S i j = phiFn (toFin2 i) (toFin2 j) := by
    intro ⟨⟨g₁, hg₁⟩, k₁⟩ ⟨⟨g₂, hg₂⟩, k₂⟩
    have h1 : g₁ = 0 := Finset.mem_singleton.mp (hS ▸ hg₁)
    have h2 : g₂ = 0 := Finset.mem_singleton.mp (hS ▸ hg₂)
    subst h1; subst h2
    rw [groupPhiMatrix_apply_same, groupPhiBlock_apply, hβhat, hβLS]
    have h0 : vecNorm (groupSlice β_cand 0) = 1 := hnorm_hat0
    have h1' : vecNorm (groupSlice βLS_cand 0) = 5 := by rw [← hβLS]; exact hnorm_LS0
    rw [h0, h1']
    rcases hk0 k₁ with rfl | rfl <;> rcases hk0 k₂ with rfl | rfl <;>
      simp [groupSlice_apply, β_cand, βLS_cand, wDeriv, toFin2, phiFn] <;> norm_num
  have hS' : S = {0} := hS
  have htr : (M⁻¹ * groupPhiMatrix wDeriv βhat βLS S).trace = 1 / 375 := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, hMinv_entry, hPhi_entry]
    rw [sum_active_singleton0 hS', sum_fin_eq_two hn0]
    simp_rw [sum_active_singleton0 hS', sum_fin_eq_two hn0]
    simp [toFin2, minvFn, phiFn]; norm_num
  have hdiff :
      adaGroupLassoDofEst X wMag wDeriv γ y - groupLassoDofEst X γ (wFun y) y = -1 / 75 := by
    rw [adaGroupLassoDofEst_sub_groupLassoDofEst_eq,
      trace_one_add_smul_shrink_mul_adapt hX wMag wDeriv (by norm_num [γ])
        (fun _ _ _ ↦ by positivity)]
    dsimp only; change -γ * (M⁻¹ * groupPhiMatrix wDeriv βhat βLS S).trace = -1 / 75
    rw [htr]; norm_num [γ]
  refine ⟨hX, fun _ ↦ ?_, fun _ r hr ↦ ⟨?_, ?_⟩, hreg, hS, hdot, hdiff, by linarith⟩
  · simpa only [wMag, zero_add] using inv_vecNorm_strictAntiOn 0 le_rfl
  · simpa [wMag, wDeriv, one_div, neg_div] using hasDerivAt_inv hr.ne'
  · dsimp [wDeriv]; exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hr)

/-- **Corollary 8 Non-Orthonormal Counterexample (Full Active Support, Strict Inner Products)**:
on `n = 4`, `G = 2`, `nGroup = ![2, 1]`, full-column-rank
`X = !![-20, 1, 44; 2, 0, 0; 0, 0, 5; 0, 0, 0]`, `y = ![12, 14, 20, 0]`, `γ = 100`, and strictly
decreasing positive weights `w_0(r) = 1 / r` and `w_1(r) = 2501 / (10000 + r)`, both groups are
strictly active (`S = Finset.univ`) with strictly positive inner products `42 > 0` and `12 > 0`,
yet `adaGroupLassoDofEst - groupLassoDofEst = -626333 / 457347500 < 0`. -/
theorem coro8_full_active_strict_counterexample :
    let nGroup : Fin 2 → ℕ := ![2, 1]
    let Xmat : Matrix (Fin 4) (Fin 3) ℝ := !![-20, 1, 44; 2, 0, 0; 0, 0, 5; 0, 0, 0]
    let X : Matrix (Fin 4) (GroupIdx nGroup) ℝ := Matrix.of fun i idx ↦
      if idx.1.1 = 0 then (if idx.2.1 = 0 then Xmat i 0 else Xmat i 1) else Xmat i 2
    let y : Fin 4 → ℝ := ![12, 14, 20, 0]; let γ : ℝ := 100
    let wMag : Fin 2 → ℝ → ℝ := fun g r ↦ if g.1 = 0 then 1 / r else 2501 / (10000 + r)
    let wDeriv : Fin 2 → ℝ → ℝ :=
      fun g r ↦ if g.1 = 0 then -1 / r ^ 2 else -2501 / (10000 + r) ^ 2
    let wFun : (Fin 4 → ℝ) → Fin 2 → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    Function.Injective X.mulVec ∧ (∀ g, StrictAntiOn (wMag g) (Set.Ioi 0)) ∧
      (∀ g r, 0 < r → HasDerivAt (wMag g) (wDeriv g r) r ∧ wDeriv g r < 0) ∧
      IsRegularGroupLasso X y γ (wFun y) ∧ groupActiveSet βhat = Finset.univ ∧
      (∀ g : Fin 2, 0 < groupSlice βhat g ⬝ᵥ groupSlice βLS g) ∧
      adaGroupLassoDofEst X wMag wDeriv γ y - groupLassoDofEst X γ (wFun y) y =
        -626333 / 457347500 ∧
      adaGroupLassoDofEst X wMag wDeriv γ y < groupLassoDofEst X γ (wFun y) y := by
  intro nGroup Xmat X y γ wMag wDeriv wFun βLS βhat
  have hn0 : nGroup 0 = 2 := by simp [nGroup]
  have hn1 : nGroup 1 = 1 := by simp [nGroup]
  have hk0 : ∀ (k : Fin (nGroup 0)), k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ :=
    fun ⟨kv, hkv⟩ ↦ by rcases (by omega : kv = 0 ∨ kv = 1) with rfl | rfl <;> simp
  have hk1 : ∀ (k : Fin (nGroup 1)), k = ⟨0, by omega⟩ := fun ⟨kv, hkv⟩ ↦
    Fin.ext (by omega)
  have hX : Function.Injective X.mulVec := by
    intro u v huv; have h := congrFun huv
    have h2 : u ⟨1, ⟨0, by omega⟩⟩ = v ⟨1, ⟨0, by omega⟩⟩ := by
      have hx := h 2; simp only [Matrix.mulVec, dotProduct,
        sum_groupIdx_two_one hn0 hn1, X, Xmat, Matrix.of_apply] at hx
      norm_num at hx; exact hx
    have h1 : u ⟨0, ⟨0, by omega⟩⟩ = v ⟨0, ⟨0, by omega⟩⟩ := by
      have hx := h 1; simp only [Matrix.mulVec, dotProduct,
        sum_groupIdx_two_one hn0 hn1, X, Xmat, Matrix.of_apply] at hx
      norm_num at hx; exact hx
    have h0 := h 0
    simp only [Matrix.mulVec, dotProduct, sum_groupIdx_two_one hn0 hn1, X, Xmat,
      Matrix.of_apply] at h0
    norm_num at h0
    ext ⟨g, k⟩
    have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hg with rfl | rfl
    · rcases hk0 k with rfl | rfl <;> linarith
    · rw [hk1 k]; exact h2
  let βLS_cand : GroupIdx nGroup → ℝ := fun ⟨g, k⟩ ↦
    if g.1 = 0 then (if k.1 = 0 then 7 else -24) else 4
  have hX_LS : X *ᵥ βLS_cand = y := by
    ext i; rw [Matrix.mulVec, dotProduct, sum_groupIdx_two_one hn0 hn1]
    fin_cases i
    · simp [X, Xmat, βLS_cand, y]; norm_num
    · simp [X, Xmat, βLS_cand, y]; norm_num
    · simp [X, Xmat, βLS_cand, y]; norm_num
    · simp [X, Xmat, βLS_cand, y]
  have hβLS : βLS = βLS_cand := by
    dsimp [βLS]; symm; rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate
      ((isUnit_det_gramMatrix_iff_injective X).mpr hX)]
    intro β _; simp only [olsObjective_apply, hX_LS, sub_self, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_LS0 : vecNorm (groupSlice βLS 0) = 25 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) (by norm_num)).mp ?_
    rw [vecNorm_sq, sum_fin_eq_two hn0]
    simp [groupSlice_apply, hβLS, βLS_cand]; norm_num
  have hnorm_LS1 : vecNorm (groupSlice βLS 1) = 4 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) (by norm_num)).mp ?_
    rw [vecNorm_sq, sum_fin_eq_one hn1]
    simp [groupSlice_apply, hβLS, βLS_cand]
  have hw_nn : ∀ g r, 0 ≤ r → 0 ≤ wMag g r := fun g r hr ↦ by
    fin_cases g <;> dsimp [wMag] <;> positivity
  have hw_y0 : wFun y 0 = 1 / 25 := by dsimp [wFun, wMag]; rw [hnorm_LS0]
  have hw_y1 : wFun y 1 = 1 / 4 := by dsimp [wFun, wMag]; rw [hnorm_LS1]; norm_num
  let β_cand : GroupIdx nGroup → ℝ := fun ⟨g, k⟩ ↦
    if g.1 = 0 then (if k.1 = 0 then 6 else 0) else 3
  have hnorm_hat0 : vecNorm (groupSlice β_cand 0) = 6 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) (by norm_num)).mp ?_
    rw [vecNorm_sq, sum_fin_eq_two hn0]
    simp [groupSlice_apply, β_cand]
  have hnorm_hat1 : vecNorm (groupSlice β_cand 1) = 3 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) (by norm_num)).mp ?_
    rw [vecNorm_sq, sum_fin_eq_one hn1]
    simp [groupSlice_apply, β_cand]
  have hslice_ne : ∀ g : Fin 2, groupSlice β_cand g ≠ 0 := fun g h0 ↦ by
    have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hgd with rfl | rfl
    · have hc := congrFun h0 ⟨0, by omega⟩; norm_num [groupSlice_apply, β_cand] at hc
    · have hc := congrFun h0 ⟨0, by omega⟩; norm_num [groupSlice_apply, β_cand] at hc
  have hres : y - X *ᵥ β_cand = ![0, 2, 5, 0] := by
    ext i; rw [Pi.sub_apply, Matrix.mulVec, dotProduct, sum_groupIdx_two_one hn0 hn1]
    fin_cases i
    · simp [X, Xmat, β_cand, y]; norm_num
    · simp [X, Xmat, β_cand, y]; norm_num
    · simp [X, Xmat, β_cand, y]; norm_num
    · simp [X, Xmat, β_cand, y]
  have hXt_res : ∀ (g : Fin 2) (k : Fin (nGroup g)),
      (Xᵀ *ᵥ (y - X *ᵥ β_cand)) ⟨g, k⟩ =
        if g.1 = 0 then (if k.1 = 0 then 4 else 0) else 25 := by
    intro g k; rw [hres]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
    have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hgd with rfl | rfl
    · rcases hk0 k with rfl | rfl
      · simp [X, Xmat]; norm_num
      · simp [X, Xmat]
    · rw [hk1 k]; simp [X, Xmat]; norm_num
  have hβhat : βhat = β_cand := by
    dsimp [βhat]; symm; rw [adaGroupLassoEst_apply, eq_groupLassoEst_iff_kkt hX (by norm_num [γ])
      (fun g ↦ hw_nn g _ (vecNorm_nonneg _)), isGroupLassoKKT_iff]
    refine ⟨fun g _ ↦ ?_, fun g hg ↦ (hslice_ne g hg).elim⟩
    have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hgd with rfl | rfl
    · ext k
      rw [groupSlice_apply, Pi.smul_apply, smul_eq_mul, groupSlice_apply, hnorm_hat0,
        show wMag 0 (vecNorm (groupSlice (multipleOlsEstimate X y) 0)) = 1 / 25 from hw_y0,
        hXt_res]
      rcases hk0 k with rfl | rfl
      · dsimp [β_cand, γ]; norm_num
      · simp [β_cand]
    · ext k; rw [hk1 k, groupSlice_apply, Pi.smul_apply, smul_eq_mul, groupSlice_apply,
        hnorm_hat1,
        show wMag 1 (vecNorm (groupSlice (multipleOlsEstimate X y) 1)) = 1 / 4 from hw_y1,
        hXt_res]
      dsimp [β_cand, γ]; norm_num
  have hS : groupActiveSet βhat = Finset.univ := by
    ext g; simp [mem_groupActiveSet_iff, hβhat, hslice_ne g]
  have hreg : IsRegularGroupLasso X y γ (wFun y) := by
    rw [isRegularGroupLasso_iff, ← adaGroupLassoEst_apply X wFun γ y]
    change ∀ g, groupSlice βhat g = 0 → _
    rw [hβhat]; intro g hg; exact (hslice_ne g hg).elim
  have hdot : ∀ g : Fin 2, 0 < groupSlice βhat g ⬝ᵥ groupSlice βLS g := fun g ↦ by
    rw [hβhat, hβLS]
    have hgd : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hgd with rfl | rfl
    · rw [dotProduct, sum_fin_eq_two hn0]; simp [groupSlice_apply, β_cand, βLS_cand]
    · rw [dotProduct, sum_fin_eq_one hn1]; simp [groupSlice_apply, β_cand, βLS_cand]
  let S := groupActiveSet βhat
  let M : Matrix (ActiveGroupIdx nGroup S) (ActiveGroupIdx nGroup S) ℝ :=
    gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix (wFun y) βhat S
  let flatIdx : ActiveGroupIdx nGroup S → Fin 3 := fun idx ↦
    if idx.1.1.1 = 0 then (if idx.2.1 = 0 then 0 else 1) else 2
  let MMat : Matrix (Fin 3) (Fin 3) ℝ :=
    !![404, -20, -880; -20, 5 / 3, 44; -880, 44, 1961]
  let minvFn : Fin 3 → Fin 3 → ℝ :=
    ![![3997 / 35988, 125 / 2999, 440 / 8997],
      ![125 / 2999, 4461 / 2999, -44 / 2999],
      ![440 / 8997, -44 / 2999, 205 / 8997]]
  let Minv : Matrix (ActiveGroupIdx nGroup S) (ActiveGroupIdx nGroup S) ℝ :=
    Matrix.of fun i j ↦ minvFn (flatIdx i) (flatIdx j)
  have hM_entry : ∀ i j : ActiveGroupIdx nGroup S, M i j = MMat (flatIdx i) (flatIdx j) := by
    intro ⟨⟨g₁, hg₁⟩, k₁⟩ ⟨⟨g₂, hg₂⟩, k₂⟩
    dsimp [M]; rw [gramMatrix_apply]
    have hgd₁ : g₁ = 0 ∨ g₁ = 1 := by fin_cases g₁ <;> simp
    have hgd₂ : g₂ = 0 ∨ g₂ = 1 := by fin_cases g₂ <;> simp
    rcases hgd₁ with rfl | rfl <;> rcases hgd₂ with rfl | rfl
    · rw [groupPiMatrix_apply_same, groupPiBlock_apply, hβhat, hnorm_hat0, hw_y0]
      rcases hk0 k₁ with rfl | rfl <;> rcases hk0 k₂ with rfl | rfl <;>
        simp [groupActiveDesign_apply, X, Xmat, groupSlice_apply, β_cand, γ, flatIdx, MMat,
          Fin.sum_univ_four] <;> norm_num
    · rw [groupPiMatrix_apply_of_ne _ _ _
        (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (congrArg Subtype.val h))]
      rw [hk1 k₂]
      rcases hk0 k₁ with rfl | rfl <;>
        simp [groupActiveDesign_apply, X, Xmat, flatIdx, MMat, Fin.sum_univ_four]; norm_num
    · rw [groupPiMatrix_apply_of_ne _ _ _
        (fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (congrArg Subtype.val h))]
      rw [hk1 k₁]
      rcases hk0 k₂ with rfl | rfl <;>
        simp [groupActiveDesign_apply, X, Xmat, flatIdx, MMat, Fin.sum_univ_four]; norm_num
    · rw [groupPiMatrix_apply_same, groupPiBlock_apply, hβhat, hnorm_hat1, hw_y1, hk1 k₁, hk1 k₂]
      simp [groupActiveDesign_apply, X, Xmat, groupSlice_apply, β_cand, γ, flatIdx, MMat,
        Fin.sum_univ_four]; norm_num
  have hM_mul : Minv * M = 1 := by
    ext ⟨⟨g₁, hg₁⟩, k₁⟩ ⟨⟨g₂, hg₂⟩, k₂⟩
    rw [Matrix.mul_apply, sum_active_univ_two hS, sum_fin_eq_two hn0, sum_fin_eq_one hn1]
    simp only [Minv, Matrix.of_apply, hM_entry]
    change _ = if (⟨⟨g₁, hg₁⟩, k₁⟩ : ActiveGroupIdx nGroup S) =
        ⟨⟨g₂, hg₂⟩, k₂⟩ then (1 : ℝ) else 0
    have hgd₁ : g₁ = 0 ∨ g₁ = 1 := by fin_cases g₁ <;> simp
    have hgd₂ : g₂ = 0 ∨ g₂ = 1 := by fin_cases g₂ <;> simp
    rcases hgd₁ with rfl | rfl <;> rcases hgd₂ with rfl | rfl
    · rcases hk0 k₁ with rfl | rfl <;> rcases hk0 k₂ with rfl | rfl <;>
        simp [flatIdx, minvFn, MMat] <;> norm_num
    · rw [hk1 k₂]; rcases hk0 k₁ with rfl | rfl <;>
        simp [flatIdx, minvFn, MMat] <;> norm_num
    · rw [hk1 k₁]; rcases hk0 k₂ with rfl | rfl <;>
        simp [flatIdx, minvFn, MMat] <;> norm_num
    · rw [hk1 k₁, hk1 k₂]
      simp [flatIdx, minvFn, MMat]; norm_num
  have hMinv : M⁻¹ = Minv := Matrix.inv_eq_left_inv hM_mul
  have hMinv_entry : ∀ i j : ActiveGroupIdx nGroup S,
      M⁻¹ i j = minvFn (flatIdx i) (flatIdx j) := fun i j ↦ by rw [hMinv]; rfl
  let phiFn : Fin 3 → Fin 3 → ℝ :=
    ![![-7 / 15625, 24 / 15625, 0], ![0, 0, 0], ![0, 0, -1 / 40016]]
  have hPhi_entry : ∀ i j : ActiveGroupIdx nGroup S,
      groupPhiMatrix wDeriv βhat βLS S i j = phiFn (flatIdx i) (flatIdx j) := by
    intro ⟨⟨g₁, hg₁⟩, k₁⟩ ⟨⟨g₂, hg₂⟩, k₂⟩
    have h0' : vecNorm (groupSlice β_cand 0) = 6 := hnorm_hat0
    have h1' : vecNorm (groupSlice β_cand 1) = 3 := hnorm_hat1
    have hl0 : vecNorm (groupSlice βLS_cand 0) = 25 := by rw [← hβLS]; exact hnorm_LS0
    have hl1 : vecNorm (groupSlice βLS_cand 1) = 4 := by rw [← hβLS]; exact hnorm_LS1
    have hgd₁ : g₁ = 0 ∨ g₁ = 1 := by fin_cases g₁ <;> simp
    have hgd₂ : g₂ = 0 ∨ g₂ = 1 := by fin_cases g₂ <;> simp
    rcases hgd₁ with rfl | rfl <;> rcases hgd₂ with rfl | rfl
    · rw [groupPhiMatrix_apply_same, groupPhiBlock_apply, hβhat, hβLS, h0', hl0]
      rcases hk0 k₁ with rfl | rfl <;> rcases hk0 k₂ with rfl | rfl <;>
        simp [groupSlice_apply, β_cand, βLS_cand, wDeriv, flatIdx, phiFn] <;> norm_num
    · rw [groupPhiMatrix_def, Matrix.blockDiagonal'_apply]; split_ifs with h
      · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (congrArg Subtype.val h))
      · rw [hk1 k₂]; rcases hk0 k₁ with rfl | rfl <;> simp [flatIdx, phiFn]
    · rw [groupPhiMatrix_def, Matrix.blockDiagonal'_apply]; split_ifs with h
      · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (congrArg Subtype.val h))
      · rw [hk1 k₁]; rcases hk0 k₂ with rfl | rfl <;> simp [flatIdx, phiFn]
    · rw [groupPhiMatrix_apply_same, groupPhiBlock_apply, hβhat, hβLS, h1', hl1, hk1 k₁, hk1 k₂]
      simp [groupSlice_apply, β_cand, βLS_cand, wDeriv, flatIdx, phiFn]; norm_num
  have hS' : S = Finset.univ := hS
  have htr : (M⁻¹ * groupPhiMatrix wDeriv βhat βLS S).trace = 626333 / 45734750000 := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, hMinv_entry, hPhi_entry]
    rw [sum_active_univ_two hS', sum_fin_eq_two hn0, sum_fin_eq_one hn1]
    simp_rw [sum_active_univ_two hS', sum_fin_eq_two hn0, sum_fin_eq_one hn1]
    simp [flatIdx, minvFn, phiFn]; norm_num
  have hdiff : adaGroupLassoDofEst X wMag wDeriv γ y - groupLassoDofEst X γ (wFun y) y =
      -626333 / 457347500 := by
    rw [adaGroupLassoDofEst_sub_groupLassoDofEst_eq,
      trace_one_add_smul_shrink_mul_adapt hX wMag wDeriv (by norm_num [γ]) hw_nn]
    dsimp only; change -γ * (M⁻¹ * groupPhiMatrix wDeriv βhat βLS S).trace = _
    rw [htr]; norm_num [γ]
  refine ⟨hX, fun g ↦ ?_, fun g r hr ↦ ?_, hreg, hS, hdot, hdiff, by linarith⟩
  · fin_cases g
    · dsimp [wMag]; simpa only [zero_add] using inv_vecNorm_strictAntiOn 0 le_rfl
    · intro a ha b hb hab; rw [Set.mem_Ioi] at ha hb
      dsimp [wMag]; exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  · fin_cases g <;> dsimp [wMag, wDeriv]
    · exact ⟨by simpa [one_div, neg_div] using hasDerivAt_inv hr.ne',
        div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hr)⟩
    · have hden : (10000 : ℝ) + r ≠ 0 := by linarith
      have hfd := ((hasDerivAt_id r).const_add 10000).inv hden
      refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (by linarith))⟩
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hfd.const_mul (2501 : ℝ)

end Corollary8Counterexamples

end Papers.arxiv_2511_21595
