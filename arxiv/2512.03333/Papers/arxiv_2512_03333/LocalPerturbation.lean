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

public import Papers.arxiv_2512_03333.SketchAlgorithm
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.LeastSquaresPerturbation

/-!
# Local Perturbation Bound for Sketch Tomography

Formalizes least-squares stability, the conditioning
constants `localConstZ` and `localConstG`, and both the deterministic and high-probability
component-wise error bounds for Sketch Tomography (`\label{prop:local-perturbation}`;
`arXiv:2512.03333v2`,
`sn-article.tex` §4.3 `sec: local error`, L674–745).

## Source correspondence

* `\label{lemma: Least-Squares stability}` (L696–702) -> `least_squares_stability`,
  `spectralNorm_pinv_eq_inv_singularValue`.
* `\label{eqn: component bound}` (L679–684) -> `localConstZ`, `localConstG`,
  `local_perturbation_bound`, `local_perturbation_bound_sketchTomographyTT`.
* `\label{eqn: component bound 2}` (L686–690) -> `local_perturbation_prob`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03333

open Matrix Complex MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Private Frobenius and Euclidean helpers -/

private lemma frobenius_norm_sq_eq_sum_sq {m' n' : Type*} [Fintype m'] [Fintype n']
    (M : Matrix m' n' ℝ) : ‖M‖ ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm

private lemma frobenius_norm_coreLeftMat_sq {rL rR : ℕ} (H : Fin rL → Fin 4 → Fin rR → ℝ) :
    ‖TensorTrain.coreLeftMat H‖ ^ 2 =
      ∑ p : Fin rL × Fin 4, ‖WithLp.toLp 2 (fun β : Fin rR ↦ H p.1 p.2 β)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun β _ ↦ by
    have hcore : TensorTrain.coreLeftMat H p β = H p.1 p.2 β :=
      TensorTrain.coreLeftMat_apply H p.1 p.2 β
    rw [hcore]
    simp [Real.norm_eq_abs, sq_abs]

private lemma frobenius_norm_coreLeftMat_le_of_entrywise {rL rR r_max : ℕ}
    (hrL : rL ≤ r_max) (hrR : rR ≤ r_max) (H : Fin rL → Fin 4 → Fin rR → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hH : ∀ α i β, |H α i β| ≤ ε) :
    ‖TensorTrain.coreLeftMat H‖ ≤ 2 * (r_max : ℝ) * ε := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq]
  calc ∑ p : Fin rL × Fin 4, ∑ β : Fin rR, (TensorTrain.coreLeftMat H p β) ^ 2
      ≤ ∑ _p : Fin rL × Fin 4, ∑ _β : Fin rR, ε ^ 2 := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun β _ ↦ ?_
        rw [TensorTrain.coreLeftMat_apply, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hH p.1 p.2 β) 2
    _ = ((rL : ℝ) * 4) * (rR : ℝ) * ε ^ 2 := by
        simp [Fintype.card_prod]; ring
    _ ≤ ((r_max : ℝ) * 4) * (r_max : ℝ) * ε ^ 2 := by
        have hrL' : (rL : ℝ) ≤ r_max := Nat.cast_le.mpr hrL
        have hrR' : (rR : ℝ) ≤ r_max := Nat.cast_le.mpr hrR
        gcongr
    _ = (2 * (r_max : ℝ) * ε) ^ 2 := by ring

private lemma spectralNorm_le_of_entrywise {r_dim r_max : ℕ} (hr : r_dim ≤ r_max)
    (M : Matrix (Fin r_dim) (Fin r_dim) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ i j, |M i j| ≤ ε) : Matrix.spectralNorm M ≤ (r_max : ℝ) * ε := by
  refine (Matrix.spectralNorm_le_frobenius_norm M).trans ?_
  refine (sq_le_sq₀ (norm_nonneg M) (by positivity)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq]
  calc ∑ i : Fin r_dim, ∑ j : Fin r_dim, (M i j) ^ 2
      ≤ ∑ _i : Fin r_dim, ∑ _j : Fin r_dim, ε ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
    _ = (r_dim : ℝ) * (r_dim : ℝ) * ε ^ 2 := by simp; ring
    _ ≤ (r_max : ℝ) * (r_max : ℝ) * ε ^ 2 := by
        have hr' : (r_dim : ℝ) ≤ r_max := Nat.cast_le.mpr hr
        gcongr
    _ = ((r_max : ℝ) * ε) ^ 2 := by ring

/-! ### 2. Least-squares stability -/

section LeastSquaresStability

/-- For `1 ≤ r`, any full-column-rank matrix `A : Matrix (Fin m) (Fin r) ℝ` has strictly
positive smallest singular value `0 < A.singularValue (r - 1)`. -/
theorem singularValue_pos_of_mulVec_injective {m r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin m) (Fin r) ℝ) (hA : Function.Injective A.mulVec) :
    0 < A.singularValue (r - 1) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hmin : A.minSingularValue = A.singularValue (r - 1) := by
    rw [Matrix.minSingularValue_def, Matrix.singularValue_def, Fintype.card_fin]
  rw [← hmin]
  exact (A.minSingularValue_pos_iff).mpr ⟨inferInstance, fun x y hxy ↦
    WithLp.ofLp_injective 2 (hA (congrArg WithLp.ofLp hxy))⟩

/-- Spectral norm of `A.pinv` for a full-column-rank real matrix (`1 ≤ r`) equals
`(A.singularValue (r - 1))⁻¹`. -/
theorem spectralNorm_pinv_eq_inv_singularValue {m r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin m) (Fin r) ℝ) (hA : Function.Injective A.mulVec) :
    Matrix.spectralNorm A.pinv = (A.singularValue (r - 1))⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  have hpos : 0 < A.singularValue (r - 1) := singularValue_pos_of_mulVec_injective hr A hA
  have hmin : A.minSingularValue = A.singularValue (r - 1) := by
    rw [Matrix.minSingularValue_def, Matrix.singularValue_def, Fintype.card_fin]
  exact eq_inv_of_mul_eq_one_left (by
    rw [Matrix.spectralNorm_eq_l2OpNorm,
      PaperLib.Matrix.l2_opNorm_pinv_eq_inv_minSingularValue_of_mulVec_injective hA, hmin,
      inv_mul_cancel₀ hpos.ne'])

/-- Least-squares perturbation stability: for
full-column-rank `A` and `‖A⁺‖₂ ‖ΔA‖₂ ≤ 1 / 2`, `(A + ΔA)⁺ (b + Δb)` is the unique least-squares
minimizer of `(A + ΔA, b + Δb)` and satisfies
`‖vhat - v‖ ≤ 2 ‖A⁺‖₂ (‖ΔA‖₂ ‖v‖ + ‖Δb‖)` whenever `A v = b`. -/
theorem least_squares_stability {m r : ℕ} (A ΔA : Matrix (Fin m) (Fin r) ℝ)
    (hA : Function.Injective A.mulVec)
    (hΔA : Matrix.spectralNorm A.pinv * Matrix.spectralNorm ΔA ≤ 1 / 2)
    (b Δb : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin r))
    (hb : A.toEuclideanLin v = b) :
    let vhat := (A + ΔA).pinv.toEuclideanLin (b + Δb)
    ((A + ΔA).IsLeastSquaresSol (b + Δb) vhat ∧
      ∀ y : EuclideanSpace ℝ (Fin r), (A + ΔA).IsLeastSquaresSol (b + Δb) y → y = vhat) ∧
    ‖vhat - v‖ ≤
      2 * Matrix.spectralNorm A.pinv * (Matrix.spectralNorm ΔA * ‖v‖ + ‖Δb‖) := by
  open scoped Matrix.Norms.L2Operator in
  have hlt : ‖A.pinv‖ * ‖ΔA‖ < 1 := by
    rw [← Matrix.spectralNorm_eq_l2OpNorm A.pinv, ← Matrix.spectralNorm_eq_l2OpNorm ΔA]
    linarith
  have huniq :=
    PaperLib.Matrix.existsUnique_isLeastSquaresSol_add_of_opNorm_mul_lt_one hA hlt b Δb
  have hpinv_b : A.pinv.toEuclideanLin b = v := by
    rw [← hb]
    apply WithLp.ofLp_injective 2
    apply hA
    change A *ᵥ (A.pinv *ᵥ (A *ᵥ v.ofLp)) = A *ᵥ v.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  have hstab :=
    PaperLib.Matrix.norm_pinv_add_sub_le_of_mulVec_injective hA hlt b Δb
  dsimp only at hstab
  rw [hpinv_b, hb, sub_self, norm_zero, mul_zero, add_zero] at hstab
  have hhalf : 1 / 2 ≤ 1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm ΔA := by linarith
  have hcoef :
      Matrix.spectralNorm A.pinv / (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm ΔA) ≤
        2 * Matrix.spectralNorm A.pinv := by
    have hden : 0 < 1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm ΔA := by linarith
    rw [div_le_iff₀ hden]
    nlinarith [Matrix.spectralNorm_nonneg A.pinv]
  rw [← Matrix.spectralNorm_eq_l2OpNorm A.pinv, ← Matrix.spectralNorm_eq_l2OpNorm ΔA] at hstab
  refine ⟨huniq, hstab.trans ?_⟩
  calc (Matrix.spectralNorm A.pinv / (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm ΔA)) *
        (‖Δb‖ + Matrix.spectralNorm ΔA * ‖v‖)
      ≤ (2 * Matrix.spectralNorm A.pinv) * (‖Δb‖ + Matrix.spectralNorm ΔA * ‖v‖) :=
        mul_le_mul_of_nonneg_right hcoef
          (add_nonneg (norm_nonneg _) (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _)))
    _ = 2 * Matrix.spectralNorm A.pinv * (Matrix.spectralNorm ΔA * ‖v‖ + ‖Δb‖) := by ring

end LeastSquaresStability

/-! ### 3. Conditioning constants `localConstZ` and `localConstG` -/

section Constants

/-- Sketch coupling conditioning constant `c_Z = max(1, max_{k ∈ [n-1]} 2 / s_{r_k}(Z_k))`
(`sn-article.tex:684`). -/
noncomputable def localConstZ {n : ℕ} {r : Fin (n + 1) → ℕ}
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (sk : SketchOps n r) : ℝ :=
  if h : 1 < n then
    max 1 ((Finset.univ : Finset (Fin (n - 1))).sup' ⟨⟨0, Nat.sub_pos_of_lt h⟩, Finset.mem_univ _⟩
      fun k ↦ 2 / (sketchZ ρ sk ⟨k.1 + 1, by omega⟩).singularValue (r ⟨k.1 + 1, by omega⟩ - 1))
  else 1

/-- Definitional expansion of `localConstZ`. -/
theorem localConstZ_def {n : ℕ} {r : Fin (n + 1) → ℕ}
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (sk : SketchOps n r) :
    localConstZ ρ sk =
      if h : 1 < n then
        max 1 ((Finset.univ : Finset (Fin (n - 1))).sup'
          ⟨⟨0, Nat.sub_pos_of_lt h⟩, Finset.mem_univ _⟩
          fun k ↦ 2 / (sketchZ ρ sk ⟨k.1 + 1, by omega⟩).singularValue
            (r ⟨k.1 + 1, by omega⟩ - 1))
      else 1 := by rfl

/-- Lower bound `1 ≤ localConstZ ρ sk`. -/
theorem one_le_localConstZ {n : ℕ} {r : Fin (n + 1) → ℕ}
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (sk : SketchOps n r) :
    1 ≤ localConstZ ρ sk := by
  rw [localConstZ_def]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- At every internal cut `k.1 + 1 < n`, `2 / s_{r_{k+1}}(Z_{k+1}) ≤ localConstZ ρ sk`. -/
theorem le_localConstZ_of_lt {n : ℕ} {r : Fin (n + 1) → ℕ}
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (sk : SketchOps n r)
    {k : Fin n} (hk : k.1 + 1 < n) :
    2 / (sketchZ ρ sk k.succ).singularValue (r k.succ - 1) ≤ localConstZ ρ sk := by
  have hn : 1 < n := by omega
  rw [localConstZ_def]
  split_ifs
  refine le_trans ?_ (le_max_right _ _)
  let k' : Fin (n - 1) := ⟨k.1, by omega⟩
  have hcut : k.succ = ⟨k'.1 + 1, by omega⟩ := Fin.ext rfl
  have hle := Finset.le_sup'
    (fun j : Fin (n - 1) ↦
      2 / (sketchZ ρ sk ⟨j.1 + 1, by omega⟩).singularValue (r ⟨j.1 + 1, by omega⟩ - 1))
    (Finset.mem_univ k')
  refine le_trans (le_of_eq ?_) hle
  rw [hcut]

/-- Tensor-train core Frobenius norm constant `c_G = max(1, max_{k ∈ [n]} ‖G_k‖_F)`
(`sn-article.tex:684`). -/
noncomputable def localConstG {n : ℕ} {r : Fin (n + 1) → ℕ}
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) : ℝ :=
  if h : 1 ≤ n then
    max 1 ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      fun k ↦ ‖TensorTrain.coreLeftMat (G.cores k)‖)
  else 1

/-- Definitional expansion of `localConstG`. -/
theorem localConstG_def {n : ℕ} {r : Fin (n + 1) → ℕ}
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) :
    localConstG G =
      if h : 1 ≤ n then
        max 1 ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
          fun k ↦ ‖TensorTrain.coreLeftMat (G.cores k)‖)
      else 1 := by rfl

/-- Lower bound `1 ≤ localConstG G`. -/
theorem one_le_localConstG {n : ℕ} {r : Fin (n + 1) → ℕ}
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) : 1 ≤ localConstG G := by
  rw [localConstG_def]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- Each core left-unfolding Frobenius norm is bounded by `localConstG G`. -/
theorem coreNorm_le_localConstG {n : ℕ} {r : Fin (n + 1) → ℕ}
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) (k : Fin n) :
    ‖TensorTrain.coreLeftMat (G.cores k)‖ ≤ localConstG G := by
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.isLt
  rw [localConstG_def]
  split_ifs
  exact le_trans
    (Finset.le_sup' (fun j : Fin n ↦ ‖TensorTrain.coreLeftMat (G.cores j)‖) (Finset.mem_univ k))
    (le_max_right _ _)

end Constants

/-! ### 4. Deterministic local perturbation bound -/

section DeterministicBound

/-- Deterministic local perturbation bound on each TT core (`\label{prop:local-perturbation}`,
L679–684). -/
theorem local_perturbation_bound {n : ℕ} {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    {r : Fin (n + 1) → ℕ} [∀ c, NeZero (r c)]
    (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n r) (hg : IsCanonicalSketchGauge hTT sk)
    (hinj : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → Function.Injective (sketchZ ρ sk c)ᵀ.mulVec)
    (Zhat : (c : Fin (n + 1)) → Matrix (Fin (r c)) (Fin (r c)) ℝ)
    (Bhat : (k : Fin n) → Fin (r k.castSucc) → Fin 4 → Fin (r k.succ) → ℝ)
    {ε₁ ε₂ : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₂0 : 0 ≤ ε₂)
    (hZ_err : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n →
      Matrix.spectralNorm (sketchZ ρ sk c - Zhat c) ≤ ε₁)
    (hB_err : ∀ k : Fin n,
      ‖TensorTrain.coreLeftMat (fun α i μ ↦ sketchB ρ sk k α i μ - Bhat k α i μ)‖ ≤ ε₂)
    (hε₁ : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n →
      ε₁ ≤ (1 / 2) * (sketchZ ρ sk c).singularValue (r c - 1)) :
    let Ghat : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ :=
      { cores k α i_k β := if k.1 + 1 < n then
          solveCoreRows (Zhat k.succ) (fun i μ ↦ Bhat k α i μ) i_k β
        else Bhat k α i_k β }
    ∀ k : Fin n, ‖TensorTrain.coreLeftMat (Ghat.cores k - hTT.G.cores k)‖ ^ 2 ≤
      2 * (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 * ε₁ ^ 2 + ε₂ ^ 2) := by
  intro Ghat k
  have hcZ1 : 1 ≤ localConstZ ρ sk := one_le_localConstZ ρ sk
  by_cases hk : k.1 + 1 < n
  · set Z := sketchZ ρ sk k.succ
    set Zh := Zhat k.succ
    let A : Matrix (Fin (r k.succ)) (Fin (r k.succ)) ℝ := Zᵀ
    let ΔA : Matrix (Fin (r k.succ)) (Fin (r k.succ)) ℝ := Zhᵀ - Zᵀ
    have hA_add : A + ΔA = Zhᵀ := add_sub_cancel _ _
    have hr_pos : 1 ≤ r k.succ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (r k.succ))
    have hA_inj : Function.Injective A.mulVec := hinj k.succ (Nat.succ_pos k.1) hk
    have hs_pos : 0 < Z.singularValue (r k.succ - 1) := by
      simpa only [A, Matrix.singularValue_transpose] using
        singularValue_pos_of_mulVec_injective hr_pos A hA_inj
    have hpinv_norm : Matrix.spectralNorm A.pinv = (Z.singularValue (r k.succ - 1))⁻¹ := by
      rw [spectralNorm_pinv_eq_inv_singularValue hr_pos A hA_inj]
      simp only [A, Matrix.singularValue_transpose]
    have hΔA_le : Matrix.spectralNorm ΔA ≤ ε₁ := by
      have hsub : ΔA = (Zh - Z)ᵀ := by simp [ΔA, Matrix.transpose_sub]
      rw [hsub, Matrix.spectralNorm_transpose, Matrix.spectralNorm_sub_rev]
      exact hZ_err k.succ (Nat.succ_pos k.1) hk
    have hcond_le : Matrix.spectralNorm A.pinv * Matrix.spectralNorm ΔA ≤ 1 / 2 := by
      rw [hpinv_norm]
      have hε1_c := hε₁ k.succ (Nat.succ_pos k.1) hk
      calc (Z.singularValue (r k.succ - 1))⁻¹ * Matrix.spectralNorm ΔA
          ≤ (Z.singularValue (r k.succ - 1))⁻¹ * ε₁ :=
            mul_le_mul_of_nonneg_left hΔA_le (inv_nonneg.mpr hs_pos.le)
        _ ≤ (Z.singularValue (r k.succ - 1))⁻¹ * ((1 / 2) * Z.singularValue (r k.succ - 1)) :=
            mul_le_mul_of_nonneg_left hε1_c (inv_nonneg.mpr hs_pos.le)
        _ = 1 / 2 := by field_simp [hs_pos.ne']
    have hslice (p : Fin (r k.castSucc) × Fin 4) :
        ‖WithLp.toLp 2 (fun β : Fin (r k.succ) ↦ (Ghat.cores k - hTT.G.cores k) p.1 p.2 β)‖ ^ 2 ≤
          2 * (2 / Z.singularValue (r k.succ - 1)) ^ 2 *
            (ε₁ ^ 2 * ‖WithLp.toLp 2 (fun β : Fin (r k.succ) ↦ hTT.G.cores k p.1 p.2 β)‖ ^ 2 +
              ‖WithLp.toLp 2
                (fun μ : Fin (r k.succ) ↦ Bhat k p.1 p.2 μ - sketchB ρ sk k p.1 p.2 μ)‖ ^ 2) := by
      let v : EuclideanSpace ℝ (Fin (r k.succ)) :=
        WithLp.toLp 2 (fun β ↦ hTT.G.cores k p.1 p.2 β)
      let b : EuclideanSpace ℝ (Fin (r k.succ)) :=
        WithLp.toLp 2 (fun μ ↦ sketchB ρ sk k p.1 p.2 μ)
      let Δb : EuclideanSpace ℝ (Fin (r k.succ)) :=
        WithLp.toLp 2 (fun μ ↦ Bhat k p.1 p.2 μ - sketchB ρ sk k p.1 p.2 μ)
      have hb : A.toEuclideanLin v = b := by
        apply WithLp.ofLp_injective 2; ext μ
        exact (sketchB_eq_core_mul_sketchZ hg hk p.1 p.2 μ).symm
      have hvhat : (A + ΔA).pinv.toEuclideanLin (b + Δb) - v =
          WithLp.toLp 2 (fun β : Fin (r k.succ) ↦ (Ghat.cores k - hTT.G.cores k) p.1 p.2 β) := by
        have hsum_b : b + Δb = WithLp.toLp 2 (fun μ ↦ Bhat k p.1 p.2 μ) :=
          WithLp.ofLp_injective 2 (funext fun μ ↦ by simp [b, Δb])
        rw [hA_add, hsum_b]
        apply WithLp.ofLp_injective 2; ext β
        simp [Ghat, hk, solveCoreRows_apply, v, Zh]
      have hls := (least_squares_stability A ΔA hA_inj hcond_le b Δb v hb).2
      rw [hvhat, hpinv_norm] at hls
      have hlin : ‖WithLp.toLp 2
            (fun β : Fin (r k.succ) ↦ (Ghat.cores k - hTT.G.cores k) p.1 p.2 β)‖ ≤
          (2 / Z.singularValue (r k.succ - 1)) * (ε₁ * ‖v‖ + ‖Δb‖) :=
        hls.trans (by rw [div_eq_mul_inv]; gcongr)
      have hsq1 : ‖WithLp.toLp 2
            (fun β : Fin (r k.succ) ↦ (Ghat.cores k - hTT.G.cores k) p.1 p.2 β)‖ ^ 2 ≤
          ((2 / Z.singularValue (r k.succ - 1)) * (ε₁ * ‖v‖ + ‖Δb‖)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity)
          (add_nonneg (mul_nonneg hε₁0 (norm_nonneg v)) (norm_nonneg Δb)))).mpr hlin
      have hsq2 : (ε₁ * ‖v‖ + ‖Δb‖) ^ 2 ≤ 2 * (ε₁ ^ 2 * ‖v‖ ^ 2 + ‖Δb‖ ^ 2) := by
        nlinarith [sq_nonneg (ε₁ * ‖v‖ - ‖Δb‖)]
      calc ‖WithLp.toLp 2 (fun β : Fin (r k.succ) ↦ (Ghat.cores k - hTT.G.cores k) p.1 p.2 β)‖ ^ 2
          ≤ (2 / Z.singularValue (r k.succ - 1)) ^ 2 * (ε₁ * ‖v‖ + ‖Δb‖) ^ 2 := by
            simpa only [mul_pow] using hsq1
        _ ≤ (2 / Z.singularValue (r k.succ - 1)) ^ 2 * (2 * (ε₁ ^ 2 * ‖v‖ ^ 2 + ‖Δb‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
        _ = 2 * (2 / Z.singularValue (r k.succ - 1)) ^ 2 * (ε₁ ^ 2 * ‖v‖ ^ 2 + ‖Δb‖ ^ 2) := by
            ring
    rw [frobenius_norm_coreLeftMat_sq]
    have hsum : ∑ p : Fin (r k.castSucc) × Fin 4,
          ‖WithLp.toLp 2 (fun β : Fin (r k.succ) ↦ (Ghat.cores k - hTT.G.cores k) p.1 p.2 β)‖ ^ 2 ≤
        2 * (2 / Z.singularValue (r k.succ - 1)) ^ 2 *
          (ε₁ ^ 2 * ‖TensorTrain.coreLeftMat (hTT.G.cores k)‖ ^ 2 +
            ‖TensorTrain.coreLeftMat (fun α i μ ↦ sketchB ρ sk k α i μ - Bhat k α i μ)‖ ^ 2) := by
      have hΔB_neg : ‖TensorTrain.coreLeftMat (fun α i μ ↦ Bhat k α i μ - sketchB ρ sk k α i μ)‖ =
          ‖TensorTrain.coreLeftMat (fun α i μ ↦ sketchB ρ sk k α i μ - Bhat k α i μ)‖ := by
        rw [← norm_neg]
        congr 1; ext ⟨α, i⟩ μ; simp [TensorTrain.coreLeftMat_apply]
      rw [← hΔB_neg, frobenius_norm_coreLeftMat_sq, frobenius_norm_coreLeftMat_sq]
      calc ∑ p : Fin (r k.castSucc) × Fin 4,
            ‖WithLp.toLp 2
              (fun β : Fin (r k.succ) ↦ (Ghat.cores k - hTT.G.cores k) p.1 p.2 β)‖ ^ 2
          ≤ ∑ p : Fin (r k.castSucc) × Fin 4, 2 * (2 / Z.singularValue (r k.succ - 1)) ^ 2 *
              (ε₁ ^ 2 * ‖WithLp.toLp 2 (fun β : Fin (r k.succ) ↦ hTT.G.cores k p.1 p.2 β)‖ ^ 2 +
                ‖WithLp.toLp 2 (fun μ : Fin (r k.succ) ↦
                  Bhat k p.1 p.2 μ - sketchB ρ sk k p.1 p.2 μ)‖ ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ hslice p
        _ = 2 * (2 / Z.singularValue (r k.succ - 1)) ^ 2 *
              (ε₁ ^ 2 * (∑ p : Fin (r k.castSucc) × Fin 4,
                ‖WithLp.toLp 2 (fun β : Fin (r k.succ) ↦ hTT.G.cores k p.1 p.2 β)‖ ^ 2) +
                ∑ p : Fin (r k.castSucc) × Fin 4,
                  ‖WithLp.toLp 2 (fun μ : Fin (r k.succ) ↦
                    Bhat k p.1 p.2 μ - sketchB ρ sk k p.1 p.2 μ)‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcZ_sq : (2 / Z.singularValue (r k.succ - 1)) ^ 2 ≤ (localConstZ ρ sk) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_localConstZ_of_lt ρ sk hk) 2
    have hG_sq : ‖TensorTrain.coreLeftMat (hTT.G.cores k)‖ ^ 2 ≤ (localConstG hTT.G) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (coreNorm_le_localConstG hTT.G k) 2
    have hB_sq :
        ‖TensorTrain.coreLeftMat (fun α i μ ↦ sketchB ρ sk k α i μ - Bhat k α i μ)‖ ^ 2 ≤
          ε₂ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hε₂0).mpr (hB_err k)
    refine hsum.trans ?_
    calc 2 * (2 / Z.singularValue (r k.succ - 1)) ^ 2 *
          (ε₁ ^ 2 * ‖TensorTrain.coreLeftMat (hTT.G.cores k)‖ ^ 2 +
            ‖TensorTrain.coreLeftMat (fun α i μ ↦ sketchB ρ sk k α i μ - Bhat k α i μ)‖ ^ 2)
        ≤ 2 * (localConstZ ρ sk) ^ 2 * (ε₁ ^ 2 * (localConstG hTT.G) ^ 2 + ε₂ ^ 2) := by gcongr
      _ = 2 * (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 * ε₁ ^ 2 + ε₂ ^ 2) := by ring
  · have hdiff : TensorTrain.coreLeftMat (Ghat.cores k - hTT.G.cores k) =
        -TensorTrain.coreLeftMat (fun α i μ ↦ sketchB ρ sk k α i μ - Bhat k α i μ) := by
      ext ⟨α, i⟩ β
      simp only [Matrix.neg_apply, TensorTrain.coreLeftMat_apply, Pi.sub_apply, Ghat, hk,
        ↓reduceIte, sketchB_eq_core_last hg hk α i β]
      ring
    have hnorm_le : ‖TensorTrain.coreLeftMat (Ghat.cores k - hTT.G.cores k)‖ ≤ ε₂ := by
      rw [hdiff, norm_neg]
      exact hB_err k
    have hsq_le : ‖TensorTrain.coreLeftMat (Ghat.cores k - hTT.G.cores k)‖ ^ 2 ≤ ε₂ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hε₂0).mpr hnorm_le
    have hcZ_sq : 1 ≤ (localConstZ ρ sk) ^ 2 := by nlinarith
    have h1 : ε₂ ^ 2 ≤ 2 * (localConstZ ρ sk) ^ 2 * ε₂ ^ 2 := by nlinarith [sq_nonneg ε₂]
    have h2 : 0 ≤ 2 * (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 * ε₁ ^ 2) := by positivity
    linarith

/-- Specialization of `local_perturbation_bound` to the empirical Sketch Tomography reconstruction
`sketchTomographyTT sk batches`. -/
theorem local_perturbation_bound_sketchTomographyTT {n W B : ℕ} [NeZero W]
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} {r : Fin (n + 1) → ℕ} [∀ c, NeZero (r c)]
    (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n r) (hg : IsCanonicalSketchGauge hTT sk)
    (hinj : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → Function.Injective (sketchZ ρ sk c)ᵀ.mulVec)
    (batches : Fin W → Fin B → (Fin n → Fin 3) × (Fin n → Fin 2))
    {ε₁ ε₂ : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₂0 : 0 ≤ ε₂)
    (hZ_err : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n →
      Matrix.spectralNorm (sketchZ ρ sk c - sketchZHat sk c batches) ≤ ε₁)
    (hB_err : ∀ k : Fin n, ‖TensorTrain.coreLeftMat
      (fun α i μ ↦ sketchB ρ sk k α i μ - sketchBHat sk k α i μ batches)‖ ≤ ε₂)
    (hε₁ : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n →
      ε₁ ≤ (1 / 2) * (sketchZ ρ sk c).singularValue (r c - 1)) :
    ∀ k : Fin n,
      ‖TensorTrain.coreLeftMat ((sketchTomographyTT sk batches).cores k - hTT.G.cores k)‖ ^ 2 ≤
        2 * (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 * ε₁ ^ 2 + ε₂ ^ 2) := by
  intro k
  have hcores : (sketchTomographyTT sk batches).cores k = fun α i_k β ↦
      if k.1 + 1 < n then
        solveCoreRows (sketchZHat sk k.succ batches) (fun i μ ↦ sketchBHat sk k α i μ batches)
          i_k β
      else sketchBHat sk k α i_k β batches := by
    ext α i_k β; split_ifs with hk
    · exact sketchTomographyTT_cores_lt sk batches hk α i_k β
    · exact sketchTomographyTT_cores_last sk batches hk α i_k β
  rw [hcores]
  exact local_perturbation_bound hTT sk hg hinj (fun c ↦ sketchZHat sk c batches)
    (fun k α i μ ↦ sketchBHat sk k α i μ batches) hε₁0 hε₂0 hZ_err hB_err hε₁ k

end DeterministicBound

/-! ### 5. High-probability local perturbation bound -/

section ProbabilisticBound

/-- High-probability component-wise error bound for Sketch Tomography
(`\label{prop:local-perturbation}`, L686–690). -/
theorem local_perturbation_prob {n W B D₁ r_max : ℕ} [NeZero W]
    (hn : 1 ≤ n) (hr_max : 1 ≤ r_max) (hB : 1 ≤ B)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    {r : Fin (n + 1) → ℕ} (hr_le : ∀ c : Fin (n + 1), r c ≤ r_max) [∀ c, NeZero (r c)]
    (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n r) {D₂ ε δ : ℝ}
    (hsk : IsLocalSketchOps sk D₁ D₂) (hg : IsCanonicalSketchGauge hTT sk)
    (hinj : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → Function.Injective (sketchZ ρ sk c)ᵀ.mulVec)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hW_ge : 2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) ≤ (W : ℝ))
    (hB_ge : 2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 * (localConstZ ρ sk) ^ 2 *
      ((localConstG hTT.G) ^ 2 + 4) / ε ^ 2 ≤ (B : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
        {batches | ∀ k : Fin n,
          ‖TensorTrain.coreLeftMat ((sketchTomographyTT sk batches).cores k - hTT.G.cores k)‖ ≤
            ε} := by
  let cZ := localConstZ ρ sk
  let cG := localConstG hTT.G
  have hcZ1 : 1 ≤ cZ := one_le_localConstZ ρ sk
  have hcG1 : 1 ≤ cG := one_le_localConstG hTT.G
  have hr_pos : (0 : ℝ) < r_max := Nat.cast_pos.mpr hr_max
  have hcZ_pos : 0 < cZ := zero_lt_one.trans_le hcZ1
  have hrad_ge : 1 ≤ 2 * (cG ^ 2 + 4) := by nlinarith
  have hsqrt_ge : 1 ≤ Real.sqrt (2 * (cG ^ 2 + 4)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hrad_ge
  have hsqrt_pos : 0 < Real.sqrt (2 * (cG ^ 2 + 4)) := zero_lt_one.trans_le hsqrt_ge
  let den := (r_max : ℝ) * cZ * Real.sqrt (2 * (cG ^ 2 + 4))
  have hden_pos : 0 < den := mul_pos (mul_pos hr_pos hcZ_pos) hsqrt_pos
  let εtilde := ε / den
  have hεtilde_pos : 0 < εtilde := div_pos hε0 hden_pos
  have hεtilde_sq :
      εtilde ^ 2 = ε ^ 2 / ((r_max : ℝ) ^ 2 * cZ ^ 2 * (2 * (cG ^ 2 + 4))) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hB_tilde : shadowConst D₁ D₂ / εtilde ^ 2 ≤ (B : ℝ) := by
    have heq : shadowConst D₁ D₂ / εtilde ^ 2 =
        2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 * cZ ^ 2 * (cG ^ 2 + 4) / ε ^ 2 := by
      rw [hεtilde_sq]
      field_simp [hε0.ne', hr_pos.ne', hcZ_pos.ne', (show 0 < cG ^ 2 + 4 by positivity).ne']
    rw [heq]; exact hB_ge
  have hacc := sketch_accuracy hn hr_max hB hρ hr_le sk hεtilde_pos hδ hsk hW_ge hB_tilde
  refine hacc.trans (measureReal_mono ?_)
  rintro batches ⟨hZ_entry, hB_entry⟩ k
  have hε₁_nn : 0 ≤ (r_max : ℝ) * εtilde := mul_nonneg hr_pos.le hεtilde_pos.le
  have hε₂_nn : 0 ≤ 2 * (r_max : ℝ) * εtilde := by positivity
  have hZ_spec : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n →
      Matrix.spectralNorm (sketchZ ρ sk c - sketchZHat sk c batches) ≤ (r_max : ℝ) * εtilde :=
    fun c hc0 hcn ↦ spectralNorm_le_of_entrywise (hr_le c) _ hεtilde_pos.le (hZ_entry c hc0 hcn)
  have hB_frob : ∀ j : Fin n, ‖TensorTrain.coreLeftMat
        (fun α i μ ↦ sketchB ρ sk j α i μ - sketchBHat sk j α i μ batches)‖ ≤
      2 * (r_max : ℝ) * εtilde :=
    fun j ↦ frobenius_norm_coreLeftMat_le_of_entrywise (hr_le j.castSucc) (hr_le j.succ) _
      hεtilde_pos.le (hB_entry j)
  have hε₁_cond : ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n →
      (r_max : ℝ) * εtilde ≤ (1 / 2) * (sketchZ ρ sk c).singularValue (r c - 1) := by
    intro c hc0 hcn
    let j : Fin n := ⟨c.1 - 1, by omega⟩
    have hj_succ : j.succ = c := Fin.ext (by simp [j]; omega)
    have hj_lt : j.1 + 1 < n := by simp [j]; omega
    have h2_le : 2 / (sketchZ ρ sk c).singularValue (r c - 1) ≤ cZ := by
      have hlt := le_localConstZ_of_lt ρ sk hj_lt
      rw [hj_succ] at hlt
      exact hlt
    have hr_c : 1 ≤ r c := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (r c))
    have hs_pos : 0 < (sketchZ ρ sk c).singularValue (r c - 1) := by
      simpa only [Matrix.singularValue_transpose] using
        singularValue_pos_of_mulVec_injective hr_c (sketchZ ρ sk c)ᵀ (hinj c hc0 hcn)
    have hcZ_inv : 1 / cZ ≤ (1 / 2) * (sketchZ ρ sk c).singularValue (r c - 1) := by
      rw [div_le_iff₀ hs_pos] at h2_le
      rw [div_le_iff₀ hcZ_pos]
      linarith
    have hrm_eq : (r_max : ℝ) * εtilde = ε / (cZ * Real.sqrt (2 * (cG ^ 2 + 4))) := by
      dsimp [εtilde, den]
      field_simp [hr_pos.ne', hcZ_pos.ne', hsqrt_pos.ne']
    have hdiv_le : ε / (cZ * Real.sqrt (2 * (cG ^ 2 + 4))) ≤ 1 / cZ := by
      refine div_le_div₀ zero_le_one hε1.le hcZ_pos ?_
      exact le_mul_of_one_le_right hcZ_pos.le hsqrt_ge
    exact (hrm_eq.le.trans hdiv_le).trans hcZ_inv
  have hdet := local_perturbation_bound_sketchTomographyTT hTT sk hg hinj batches hε₁_nn hε₂_nn
    hZ_spec hB_frob hε₁_cond k
  have hrhs :
      2 * cZ ^ 2 * (cG ^ 2 * ((r_max : ℝ) * εtilde) ^ 2 + (2 * (r_max : ℝ) * εtilde) ^ 2) =
        ε ^ 2 := by
    rw [mul_pow, mul_pow (2 * (r_max : ℝ)), hεtilde_sq]
    field_simp [hr_pos.ne', hcZ_pos.ne', (show 0 < cG ^ 2 + 4 by positivity).ne']
    ring
  rw [show 2 * (localConstZ ρ sk) ^ 2 *
      ((localConstG hTT.G) ^ 2 * ((r_max : ℝ) * εtilde) ^ 2 + (2 * (r_max : ℝ) * εtilde) ^ 2) =
      ε ^ 2 from hrhs] at hdet
  exact (sq_le_sq₀ (norm_nonneg _) hε0.le).mp hdet

end ProbabilisticBound

/-! ### 6. Joint non-vacuity witness -/

/-- Joint non-vacuity witness for `local_perturbation_prob` at `n = 2` (with an internal cut
`c = 1`), rank `r = 1`, `1`-local identity sketch operators, and positive probability lower bound
`1 - δ = 1 / 2`. -/
theorem exists_local_perturbation_witness :
    ∃ (n W B D₁ r_max : ℕ) (_ : NeZero W)
      (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hρ : ρ.IsDensityMatrix)
      (r : Fin (n + 1) → ℕ) (_ : ∀ c, NeZero (r c))
      (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n r) (D₂ ε δ : ℝ),
      1 ≤ n ∧ 1 < n ∧ 1 ≤ r_max ∧ 1 ≤ B ∧ (∀ c : Fin (n + 1), r c ≤ r_max) ∧
      IsLocalSketchOps sk D₁ D₂ ∧ IsCanonicalSketchGauge hTT sk ∧
      (∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → Function.Injective (sketchZ ρ sk c)ᵀ.mulVec) ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) ≤ (W : ℝ) ∧
      2 * shadowConst D₁ D₂ * (r_max : ℝ) ^ 2 * (localConstZ ρ sk) ^ 2 *
        ((localConstG hTT.G) ^ 2 + 4) / ε ^ 2 ≤ (B : ℝ) ∧
      1 - δ ≤
        (Measure.pi fun _ : Fin W ↦
          Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
          {batches | ∀ k : Fin n,
            ‖TensorTrain.coreLeftMat ((sketchTomographyTT sk batches).cores k - hTT.G.cores k)‖ ≤
              ε} := by
  let ψ : (Fin 2 → Fin 2) → ℂ := fun x ↦ if x = 0 then 1 else 0
  let ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := ketbra ψ
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_ketbra (by
    rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [ψ, hx]) (by simp)]; simp [ψ])
  let r : Fin 3 → ℕ := fun _ ↦ 1
  have hr_ne : ∀ c : Fin 3, NeZero (r c) := fun _ ↦ ⟨Nat.one_ne_zero⟩
  let G : TensorTrain.TTDecomposition 2 (fun _ ↦ 4) r ℝ := TensorTrain.TTDecomposition.ofOuterProd
    (fun _ i ↦ if i = 0 ∨ i = 3 then 1 / Real.sqrt 2 else 0)
  have hcoeff : ∀ i : Fin 2 → Fin 4, coeffTensor ρ i = G.eval i := fun i ↦ by
    rw [TensorTrain.TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply, coeffTensor_apply]
    have hprod : (ρ * pauliString 2 i).trace = ∏ l : Fin 2, scaledPauli (i l) 0 0 := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, ρ, ketbra_apply, ψ, pauliString_apply]
      rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [hx]) (by simp),
        Finset.sum_eq_single 0 (fun y _ hy ↦ by simp [hy]) (by simp)]; simp
    have hsite : ∀ j : Fin 4, scaledPauli j 0 0 =
        ((if j = 0 ∨ j = 3 then 1 / Real.sqrt 2 else (0 : ℝ) : ℝ) : ℂ) := fun j ↦ by
      fin_cases j <;> simp [scaledPauli_apply]
    rw [hprod]; simp_rw [hsite, ← Complex.ofReal_prod, Complex.ofReal_re]
  let hTT : HasRealTTCoeff ρ r := ⟨rfl, rfl, G, hcoeff⟩
  let sk : SketchOps 2 r :=
    { hr0 := rfl, hrn := rfl, leftLocal := fun _ _ ↦ 1, rightLocal := fun _ _ ↦ 1,
      leftLocal_hermitian := fun _ _ ↦ isHermitian_one,
      rightLocal_hermitian := fun _ _ ↦ isHermitian_one,
      leftLocal_zero := fun _ ↦ rfl, rightLocal_last := fun _ ↦ rfl }
  have hloc : IsLocalSketchOps sk 1 1 := (isLocalSketchOps_iff sk 1 1).mpr
    ⟨fun c _ ↦ by simpa [leftObs_def, sk] using hasLocalDecomp_one (prefixSites 2 c.1) 1 le_rfl,
     fun c _ ↦ by simpa [rightObs_def, sk] using hasLocalDecomp_one (suffixSites 2 c.1) 1 le_rfl⟩
  have hgauge : IsCanonicalSketchGauge hTT sk := (isCanonicalSketchGauge_iff hTT sk).mpr
    fun c _ _ ↦ by
      ext ζ α
      rw [Subsingleton.elim ζ 0, Subsingleton.elim α 0, sketchALeft_apply, one_apply_eq]
      have htr : ∀ j : Fin 4, (scaledPauli j).trace = if j = 0 then (Real.sqrt 2 : ℂ) else 0 :=
        fun j ↦ by
          fin_cases j
          · simp only [Matrix.trace_fin_two, scaledPauli_apply, Fin.zero_eta, Fin.isValue,
              ↓reduceIte, pauliUnscaled_zero, one_apply_eq, mul_one]
            rw [← Complex.ofReal_add]; norm_cast
            field_simp; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          · simp [Matrix.trace_fin_two, scaledPauli_apply]
          · simp [Matrix.trace_fin_two, scaledPauli_apply]
          · simp [Matrix.trace_fin_two, scaledPauli_apply]
      have hst : ∀ iL : prefixSites 2 c.1 → Fin 4, sketchTensorLeft sk c 0 iL =
          if iL = 0 then (Real.sqrt 2) ^ (prefixSites 2 c.1).card else 0 := fun iL ↦ by
        rw [sketchTensorLeft_apply]; dsimp [sk]; rw [Matrix.one_mul, Matrix.trace_piKronecker]
        by_cases hi : iL = 0
        · subst hi; simp [htr, ← Complex.ofReal_pow]
        · obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hi
          have hne : iL l₀ ≠ 0 := hl₀
          rw [Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [htr, hne]), Complex.zero_re,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      rw [Finset.sum_eq_single 0
        (fun iL _ hiL ↦ by rw [hst iL, ite_eq_right_iff.mpr fun h ↦ absurd h hiL, zero_mul])
        (by simp)]
      simp only [hst, ↓reduceIte, ttPrefixTensor_def, Pi.zero_apply]
      have hpref : ∀ (m : ℕ) (hm : m ≤ 2),
          G.prefixMat m hm (fun _ ↦ 0) 0 0 = (1 / Real.sqrt 2) ^ m := fun m hm ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply, Fin.sum_univ_one,
            ih (Nat.le_of_succ_le hm), TensorTrain.TTDecomposition.slice_apply]; simp [G, pow_succ]
      have hpm : hTT.G.prefixMat c.1 (Nat.le_of_lt_succ c.2)
          (fun l ↦ if h : l ∈ prefixSites 2 c.1 then (0 : Fin 4) else 0) ⟨0, by decide⟩ 0 =
          (1 / Real.sqrt 2) ^ c.1 := by
        convert hpref c.1 (Nat.le_of_lt_succ c.2) using 2; ext l; split_ifs <;> rfl
      have hcard : (prefixSites 2 c.1).card = c.1 :=
        Finset.card_eq_of_bijective (fun a ha ↦ (⟨a, by omega⟩ : Fin 2))
          (fun ⟨b, hb⟩ hm ↦ ⟨b, mem_prefixSites.mp hm, rfl⟩)
          (fun a ha ↦ mem_prefixSites.mpr ha) (fun _ _ _ _ h ↦ congrArg Fin.val h)
      rw [hpm, hcard, ← mul_pow, mul_one_div_cancel (by positivity), one_pow]
  have hinj : ∀ c : Fin 3, 0 < c.1 → c.1 < 2 → Function.Injective (sketchZ ρ sk c)ᵀ.mulVec :=
    fun c _ _ ↦ by
      have hZ1 : sketchZ ρ sk c = 1 := by
        ext ζ' μ; rw [Subsingleton.elim ζ' 0, Subsingleton.elim μ 0]
        simp [sketchZ_apply, leftObs_def, rightObs_def, sk, hρ.trace]
      rw [hZ1, Matrix.transpose_one]; exact fun x y h ↦ by simpa using h
  let W : ℕ := max 1 (Nat.ceil (2 * Real.log (12 * ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 / (1 / 2))))
  let B : ℕ := max 1 (Nat.ceil (2 * shadowConst 1 1 * ((1 : ℕ) : ℝ) ^ 2 *
    (localConstZ ρ sk) ^ 2 * ((localConstG hTT.G) ^ 2 + 4) / (1 / 2 : ℝ) ^ 2))
  have hW_ne : NeZero W := ⟨by simp [W]⟩
  have hW_ge : 2 * Real.log (12 * ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 / (1 / 2)) ≤ (W : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hB_ge : 2 * shadowConst 1 1 * ((1 : ℕ) : ℝ) ^ 2 * (localConstZ ρ sk) ^ 2 *
      ((localConstG hTT.G) ^ 2 + 4) / (1 / 2 : ℝ) ^ 2 ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hprob := local_perturbation_prob (W := W) (B := B) (D₁ := 1) (r_max := 1)
    (D₂ := 1) (ε := 1 / 2) (δ := 1 / 2)
    (by decide) le_rfl (le_max_left 1 _) hρ (fun _ ↦ le_rfl) hTT sk hloc hgauge hinj
    (by norm_num) (by norm_num) (by norm_num) hW_ge hB_ge
  exact ⟨2, W, B, 1, 1, hW_ne, ρ, hρ, r, hr_ne, hTT, sk, 1, 1 / 2, 1 / 2,
    by decide, by decide, le_rfl, le_max_left 1 _, fun _ ↦ le_rfl, hloc, hgauge, hinj,
    by norm_num, by norm_num, by norm_num, by norm_num, hW_ge, hB_ge, hprob⟩

end Papers.arxiv_2512_03333
