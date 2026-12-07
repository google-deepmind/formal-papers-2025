module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Baek, "Numerical Fragility in
   Transformers: A Layer-wise Theory for Risk Estimation and Selective Stabilization",
   arXiv:2510.21770 (v2), https://arxiv.org/abs/2510.21770. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Mathlib.Analysis.Matrix.Normed

/-!
# Matrix Norms, Condition Numbers, and Residual Stabilization

Frobenius/spectral norm compatibility inequalities, matrix condition numbers, and small-gain
residual stabilization bounds for linearizations of Transformer residual blocks
$x \mapsto x + f(x)$.

## Main declarations

- `Papers.arxiv_2510_21770.frobenius_mul_l2OpNorm_le`,
  `Papers.arxiv_2510_21770.l2OpNorm_mul_frobenius_le`,
  `Papers.arxiv_2510_21770.l2OpNorm_le_frobenius`: mixed submultiplicativity between the
  Frobenius norm `‖·‖` and Euclidean spectral norm `Matrix.l2OpNorm`.
- `Papers.arxiv_2510_21770.l2OpNorm_one_add_le`,
  `Papers.arxiv_2510_21770.isUnit_one_add_of_l2OpNorm_lt_one`,
  `Papers.arxiv_2510_21770.l2OpNorm_one_add_inv_le`,
  `Papers.arxiv_2510_21770.residual_stabilization`: small-gain invertibility and spectral
  condition-number (`Matrix.l2CondNumber`) bound
  $\kappa(I + J_f) \le (1 + \|J_f\|_2)/(1 - \|J_f\|_2)$ for $\|J_f\|_2 < 1$.
- `Papers.arxiv_2510_21770.depthwise_relaxation`,
  `Papers.arxiv_2510_21770.isBigO_one_add_div_one_sub_sub_linear`: depth-wise condition-number
  product bound across $L$ residual blocks and first-order expansion
  $(1 + \rho)/(1 - \rho) = 1 + 2\rho + O(\rho^2)$.

## Source correspondence

- `camera_ready.tex` (`arXiv:2510.21770v2`):
  - Section 3.1 (`\label{subsec:setup}`, lines 220–228): Frobenius norm, spectral norm, condition
    number $\kappa(T) := \|T\|_2 \|T^{-1}\|_2$ (`Matrix.l2CondNumber`), and
    $\|I + J_f\|_2 \le 1 + \rho_f$.
  - Theorem 2 (`\label{thm:residual}`, lines 332–344) & Appendix A.3(1)
    (`\label{app:residual-proof}`, lines 1648–1657): `residual_stabilization`.
  - Corollary 3 (`\label{cor:depth}`, lines 346–360) & Appendix A.3(2)
    (`\label{app:residual-proof}`, lines 1659–1677): `depthwise_relaxation` and
    `isBigO_one_add_div_one_sub_sub_linear`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_21770

open scoped Matrix Topology Filter

section MatrixNorms

open scoped Matrix.Norms.Frobenius

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- Frobenius norm squared of a real matrix equals the sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  simp only [Matrix.frobenius_norm_def, Real.norm_eq_abs]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, |A i j| ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
  norm_num [sq_abs]

/-- Transposition preserves the Frobenius norm of a real matrix. -/
theorem frobenius_norm_transpose (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.sum_comm]
  rfl

/-- The Euclidean spectral norm of a real matrix is bounded above by its Frobenius norm. -/
theorem l2OpNorm_le_frobenius [DecidableEq n] (A : Matrix m n ℝ) :
    Matrix.l2OpNorm A ≤ ‖A‖ := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, frobenius_norm_sq_eq_sum, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : m,
      ‖(Matrix.toEuclideanRectCLM A x).ofLp i‖ ^ 2 ≤
        (∑ j : n, A i j ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
    intro i
    have hval : (Matrix.toEuclideanRectCLM A x).ofLp i = ∑ j : n, A i j * x.ofLp j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hval, Real.norm_eq_abs, sq_abs]
    simpa [Real.norm_eq_abs, sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
        (fun j ↦ A i j) (fun j ↦ x.ofLp j))
  calc
    ∑ i : m, ‖(Matrix.toEuclideanRectCLM A x).ofLp i‖ ^ 2
        ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 :=
          (Finset.sum_mul _ _ _).symm

/-- Mixed Frobenius–spectral submultiplicativity `‖A * B‖ ≤ ‖A‖ * Matrix.l2OpNorm B`. -/
theorem frobenius_mul_l2OpNorm_le [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    ‖A * B‖ ≤ ‖A‖ * Matrix.l2OpNorm B := by
  let _ := Classical.decEq m
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg A) (Matrix.l2OpNorm_nonneg B))).mp ?_
  rw [frobenius_norm_sq_eq_sum, mul_pow, frobenius_norm_sq_eq_sum]
  have hrow : ∀ i : l,
      ∑ j : n, (A * B) i j ^ 2 ≤ Matrix.l2OpNorm B ^ 2 * ∑ k : m, A i k ^ 2 := by
    intro i
    let v : EuclideanSpace ℝ m := WithLp.toLp 2 (fun k ↦ A i k)
    have hmul : Matrix.toEuclideanRectCLM Bᵀ v = WithLp.toLp 2 (fun j ↦ (A * B) i j) := by
      ext j
      change (Bᵀ *ᵥ v.ofLp) j = (A * B) i j
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm, v]
    have hnorm : ‖Matrix.toEuclideanRectCLM Bᵀ v‖ ≤ Matrix.l2OpNorm B * ‖v‖ := by
      have h := (Matrix.toEuclideanRectCLM Bᵀ).le_opNorm v
      rwa [← Matrix.l2OpNorm_def, Matrix.l2OpNorm_transpose] at h
    have hsq := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Matrix.l2OpNorm_nonneg B) (norm_nonneg v))).mpr hnorm
    rw [hmul, EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs, v] using hsq
  calc
    ∑ i : l, ∑ j : n, (A * B) i j ^ 2
        ≤ ∑ i : l, Matrix.l2OpNorm B ^ 2 * ∑ k : m, A i k ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
    _ = Matrix.l2OpNorm B ^ 2 * ∑ i : l, ∑ k : m, A i k ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ = (∑ i : l, ∑ k : m, A i k ^ 2) * Matrix.l2OpNorm B ^ 2 := mul_comm _ _

/-- Mixed spectral–Frobenius submultiplicativity `‖A * B‖ ≤ Matrix.l2OpNorm A * ‖B‖`. -/
theorem l2OpNorm_mul_frobenius_le [DecidableEq m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    ‖A * B‖ ≤ Matrix.l2OpNorm A * ‖B‖ := by
  let _ := Classical.decEq l
  rw [← frobenius_norm_transpose (A * B), Matrix.transpose_mul]
  calc
    ‖Bᵀ * Aᵀ‖ ≤ ‖Bᵀ‖ * Matrix.l2OpNorm Aᵀ := frobenius_mul_l2OpNorm_le Bᵀ Aᵀ
    _ = Matrix.l2OpNorm A * ‖B‖ := by
      rw [Matrix.l2OpNorm_transpose, frobenius_norm_transpose, mul_comm]

end MatrixNorms

section ResidualStabilization

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Forward spectral norm bound `‖I + J‖₂ ≤ 1 + ‖J‖₂` (`Section 3.1`, `Appendix A.3(1)(a)`). -/
theorem l2OpNorm_one_add_le (J : Matrix m m ℝ) :
    Matrix.l2OpNorm (1 + J) ≤ 1 + Matrix.l2OpNorm J := by
  have h1 : Matrix.l2OpNorm (1 : Matrix m m ℝ) ≤ 1 := Matrix.l2OpNorm_one_le
  linarith [Matrix.l2OpNorm_add_le (1 : Matrix m m ℝ) J]

/-- Small-gain invertibility: if `‖J‖₂ < 1`, then `1 + J` is invertible (`Theorem 2`). -/
theorem isUnit_one_add_of_l2OpNorm_lt_one {J : Matrix m m ℝ} (hJ : Matrix.l2OpNorm J < 1) :
    IsUnit (1 + J) := by
  have hsub : (1 + J) - (1 : Matrix m m ℝ) = J := add_sub_cancel_left 1 J
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.isUnit_of_l2_opNorm_sub_one_lt_one (by rw [hsub]; exact hJ)

/-- Inverse spectral norm bound `‖(I + J)⁻¹‖₂ ≤ (1 - ‖J‖₂)⁻¹` for `‖J‖₂ < 1`
(`Appendix A.3(1)(b)`). -/
theorem l2OpNorm_one_add_inv_le {J : Matrix m m ℝ} (hJ : Matrix.l2OpNorm J < 1) :
    Matrix.l2OpNorm (1 + J)⁻¹ ≤ (1 - Matrix.l2OpNorm J)⁻¹ := by
  have hsub : (1 : Matrix m m ℝ) - (1 + J) = -J := sub_add_cancel_left 1 J
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_inv_le_of_l2_opNorm_sub_one_lt
    (by rw [hsub, norm_neg]; exact le_rfl) hJ

/-- **Theorem 2 (`thm:residual`)**: Under the small-gain condition `‖J_f‖₂ < 1`, the linearized
residual map `T = I + J_f` is invertible and satisfies
`κ(T) ≤ (1 + \|J_f\|_2) / (1 - \|J_f\|_2)`. -/
theorem residual_stabilization {J : Matrix m m ℝ} (hJ : Matrix.l2OpNorm J < 1) :
    IsUnit (1 + J) ∧
      (1 + J).l2CondNumber ≤ (1 + Matrix.l2OpNorm J) / (1 - Matrix.l2OpNorm J) := by
  refine ⟨isUnit_one_add_of_l2OpNorm_lt_one hJ, ?_⟩
  rw [Matrix.l2CondNumber_def, div_eq_mul_inv]
  exact mul_le_mul (l2OpNorm_one_add_le J) (l2OpNorm_one_add_inv_le hJ)
    (Matrix.l2OpNorm_nonneg _) (by linarith [Matrix.l2OpNorm_nonneg J])

private theorem isUnit_and_l2CondNumber_list_prod_le :
    ∀ (Js : List (Matrix m m ℝ)), (∀ J ∈ Js, Matrix.l2OpNorm J < 1) →
      IsUnit ((Js.map (fun J ↦ 1 + J)).prod) ∧
        ((Js.map (fun J ↦ 1 + J)).prod).l2CondNumber ≤
          (Js.map (fun J ↦ (1 + Matrix.l2OpNorm J) / (1 - Matrix.l2OpNorm J))).prod
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, isUnit_one, true_and, Matrix.l2CondNumber_def, inv_one]
    calc
      Matrix.l2OpNorm (1 : Matrix m m ℝ) * Matrix.l2OpNorm 1
          ≤ 1 * Matrix.l2OpNorm (1 : Matrix m m ℝ) :=
            mul_le_mul_of_nonneg_right Matrix.l2OpNorm_one_le (Matrix.l2OpNorm_nonneg _)
      _ ≤ 1 := by linarith [Matrix.l2OpNorm_one_le (𝕜 := ℝ) (n := m)]
  | J :: Js, hJs => by
    have hJ : Matrix.l2OpNorm J < 1 := hJs J (by simp)
    have hhead := residual_stabilization hJ
    have htail := isUnit_and_l2CondNumber_list_prod_le Js (fun K hK ↦ hJs K (by simp [hK]))
    simp only [List.map_cons, List.prod_cons]
    refine ⟨hhead.1.mul htail.1, ?_⟩
    have hhead_nonneg : 0 ≤ (1 + Matrix.l2OpNorm J) / (1 - Matrix.l2OpNorm J) :=
      div_nonneg (by linarith [Matrix.l2OpNorm_nonneg J]) (by linarith)
    exact (Matrix.l2CondNumber_mul_le _ _).trans
      (mul_le_mul hhead.2 htail.2 (Matrix.l2CondNumber_nonneg _) hhead_nonneg)

/-- **Corollary 3 (`cor:depth`)**: For a stack of `L` residual blocks with Jacobians `J ℓ`
satisfying `ρ_ℓ := ‖J ℓ‖₂ < 1`, the ordered linearized product `∏ ℓ, (I + J ℓ)` is invertible
and satisfies `κ(∏ ℓ, (I + J ℓ)) ≤ ∏ ℓ, (1 + ρ_ℓ) / (1 - ρ_ℓ)`. -/
theorem depthwise_relaxation {L : ℕ} (J : Fin L → Matrix m m ℝ)
    (hJ : ∀ ℓ : Fin L, Matrix.l2OpNorm (J ℓ) < 1) :
    IsUnit (((List.ofFn J).map (fun A ↦ 1 + A)).prod) ∧
      (((List.ofFn J).map (fun A ↦ 1 + A)).prod).l2CondNumber ≤
        ∏ ℓ : Fin L, (1 + Matrix.l2OpNorm (J ℓ)) / (1 - Matrix.l2OpNorm (J ℓ)) := by
  have h := isUnit_and_l2CondNumber_list_prod_le (List.ofFn J) (by
    intro A hA
    rw [List.mem_ofFn] at hA
    obtain ⟨ℓ, rfl⟩ := hA
    exact hJ ℓ)
  have hprod :
      ((List.ofFn J).map (fun A ↦ (1 + Matrix.l2OpNorm A) / (1 - Matrix.l2OpNorm A))).prod =
        ∏ ℓ : Fin L, (1 + Matrix.l2OpNorm (J ℓ)) / (1 - Matrix.l2OpNorm (J ℓ)) := by
    rw [List.map_ofFn, Function.comp_def, List.prod_ofFn]
  rwa [hprod] at h

/-- First-order expansion `(1 + ρ) / (1 - ρ) = 1 + 2ρ + O(ρ²)` as `ρ → 0⁺`
(`Appendix A.3(2)(c)`). -/
theorem isBigO_one_add_div_one_sub_sub_linear :
    (fun ρ : ℝ ↦ (1 + ρ) / (1 - ρ) - (1 + 2 * ρ)) =O[𝓝[≥] (0 : ℝ)] fun ρ : ℝ ↦ ρ ^ 2 := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with ρ hρ_lt hρ_nonneg
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : (1 : ℝ) / 2 ≤ 1 - ρ := by linarith
  have hid : (1 + ρ) / (1 - ρ) - (1 + 2 * ρ) = 2 * ρ ^ 2 / (1 - ρ) := by
    field_simp [h1.ne']
    ring
  rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos h1, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.norm_eq_abs]
  calc
    2 * |ρ ^ 2| / (1 - ρ) ≤ 2 * |ρ ^ 2| / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h2
    _ = 4 * |ρ ^ 2| := by ring

/-- Concrete non-vacuity witness on a nontrivial `2 × 2` non-diagonal residual Jacobian. -/
theorem exists_nontrivial_residual_stabilization :
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
      J ≠ 0 ∧ Matrix.l2OpNorm J < 1 ∧
        IsUnit (1 + J) ∧
        (1 + J).l2CondNumber ≤ (1 + Matrix.l2OpNorm J) / (1 - Matrix.l2OpNorm J) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 (1 / 2)
  have hnorm : Matrix.l2OpNorm J = 1 / 2 := by
    simp [J]
  have hlt : Matrix.l2OpNorm J < 1 := by linarith
  have hne : J ≠ 0 := by
    intro h0
    have := congr_fun (congr_fun h0 0) 1
    simp [J] at this
  exact ⟨J, hne, hlt, residual_stabilization hlt⟩

end ResidualStabilization

end Papers.arxiv_2510_21770
