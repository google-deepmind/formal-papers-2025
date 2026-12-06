module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim, "Rigorous Perturbation Bounds for the QX
Decomposition for Centrosymmetric Matrices", arXiv:2502.04698 (v1),
https://arxiv.org/abs/2502.04698 (DOI: 10.1080/03081087.2025.2464652). Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2502_04698.QXConditionNumbers

/-!
# Computable Condition Number Bounds, Source Discrepancies, and Example 4.3

This module proves the computable matrix upper bounds of Corollary 3.2 (`(3.4)`–`(3.7)`) for the
structured mixed and componentwise condition numbers defined in
`Papers.arxiv_2502_04698.QXConditionNumbers`, provides formal counterexamples for the four
Section 3 source discrepancies, and formalizes the ill-conditioned parametric `(5, 4)`
centrosymmetric matrix family from Section 4, Example 4.3 (`Table 5`).

All proofs are checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `qxPerturbMajorant`, `qxMixedCondXUpper`, `qxCompCondXUpper`, `qxMixedCondQUpper`,
  `qxCompCondQUpper`, `entryAbs_qxGX_mulVec_le`, `entryAbs_qxGQ_mulVec_le`,
  `qxMixedCondX_le_upper`, `qxCompCondX_le_upper`, `qxMixedCondQ_le_upper`,
  `qxCompCondQ_le_upper`: Corollary 3.2 computable matrix upper bounds (`(3.4)`–`(3.7)`).
- `erratum_thm32_mQ_vecQ_counterexample`, `erratum_thm31_unprojected_counterexample`,
  `erratum_cor33_cX_product_counterexample`, `erratum_cor33_rect_dim_counterexample`:
  counterexamples to the Section 3 source discrepancies.
- `ex43Matrix`, `ex43FactorQ`, `ex43FactorX`, `isQXFactorization_ex43Matrix`,
  `kappa2_ex43Matrix`, `tendsto_kappa2_ex43Matrix`, `qxMixedCondX_ex43Matrix_le`: Section 4,
  Example 4.3 parametric `(5, 4)` family with `κ_2(A) = 10^(2e) → ∞` and uniformly bounded `m_X`.

## Source correspondence

Corresponds to `arXiv:2502.04698v1` (`paper_2.tex`):
- Section 3, Corollary 3.2 (`(3.4)`–`(3.7)`, lines 806–828): `qxPerturbMajorant`,
  `qxMixedCondXUpper`, `qxCompCondXUpper`, `qxMixedCondQUpper`, `qxCompCondQUpper`, and
  `*_le_upper`.
- Section 4, Example 4.3 (Table 5, lines 970–1001): `ex43Matrix`, `ex43FactorQ`, `ex43FactorX`,
  `kappa2_ex43Matrix`, `tendsto_kappa2_ex43Matrix`, `qxMixedCondX_ex43Matrix_le`.

## Formalization Notes

See `README.md#formalization-notes` for full details and counterexamples:
1. In Theorem 3.1, Equations `(3.2)`–`(3.3)` omit the centrosymmetric subspace
   projector `involutionProjMatrix (centroInvolution m n)` and the `0 < n` non-degeneracy guard;
   `erratum_thm31_unprojected_counterexample` shows on `Fin 2 × Fin 2` (`Q = 1`,
   `X = !![2, 1; 1, 2]`, `A = Q * X`) that omitting the projector strictly inflates `m_X`
   (`5/3 > 1`), `c_X` (`7/3 > 1`), and `m_Q` (`4/3 > 0`).
2. In Theorem 3.1, Equation `(3.3)`, `m_Q` is printed with `vec(|Q|)` instead of
   `vec(|A|)`; `erratum_thm32_mQ_vecQ_counterexample` exhibits a `3 × 3` `QX` factorization with
   `X = 200 • 1, A = 200 • Q` where the printed expression is `< 1 / 5` while `1 / 4 ≤ m_Q`.
3. In Corollary 3.2, Equation `(3.5)`, `c_X^{upp}(A)` omits the `+` between the
   two triple products and divides by `‖X‖_max` instead of entrywise division by `|X|`;
   `erratum_cor33_cX_product_counterexample` shows that for `A = Q = X = I_2` the printed formula
   gives `1 / 2` while `1 ≤ c_X`.
4. In Corollary 3.2, Equations `(3.6)`–`(3.7)`, the leading term is printed as
   `|X⁻¹| |A|` instead of `|A| |X⁻¹|`, which is undefined whenever `m ≠ n`;
   `erratum_cor33_rect_dim_counterexample` records the dimension mismatch for `(m, n) = (4, 2)`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2502_04698

open Matrix
open scoped Kronecker

/-! ### 1. Corollary 3.2: Computable matrix upper bounds (`(3.4)`–`(3.7)`) -/

section Corollary33

/-- Common symmetric double-cone perturbation majorant
`upx (|X⁻¹ᵀ| |Aᵀ| |Q| + |Qᵀ| |A| |X⁻¹|)` appearing in Corollary 3.2 (`(3.4)`–`(3.7)`). -/
noncomputable def qxPerturbMajorant {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  upx (X⁻¹ᵀ.entryAbs * Aᵀ.entryAbs * Q.entryAbs + Qᵀ.entryAbs * A.entryAbs * X⁻¹.entryAbs)

/-- Definitional expansion of `qxPerturbMajorant`. -/
theorem qxPerturbMajorant_def {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    qxPerturbMajorant A Q X =
      upx (X⁻¹ᵀ.entryAbs * Aᵀ.entryAbs * Q.entryAbs + Qᵀ.entryAbs * A.entryAbs * X⁻¹.entryAbs) := by
  rfl

/-- Computable matrix upper bound `m_X^{upp}(A)` from Corollary 3.2, Equation `(3.4)`. -/
noncomputable def qxMixedCondXUpper {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (qxPerturbMajorant A Q X * X.entryAbs).maxNorm / X.maxNorm

/-- Definitional expansion of `qxMixedCondXUpper`. -/
theorem qxMixedCondXUpper_def {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    qxMixedCondXUpper A Q X = (qxPerturbMajorant A Q X * X.entryAbs).maxNorm / X.maxNorm := by
  rfl

/-- Repaired computable matrix upper bound `c_X^{upp}(A)` from Corollary 3.2, Equation `(3.5)`
(restoring the omitted `+` inside `upx` and entrywise division by `|X|`). -/
noncomputable def qxCompCondXUpper {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (matrixEntrywiseDiv (qxPerturbMajorant A Q X * X.entryAbs) X.entryAbs).maxNorm

/-- Definitional expansion of `qxCompCondXUpper`. -/
theorem qxCompCondXUpper_def {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    qxCompCondXUpper A Q X =
      (matrixEntrywiseDiv (qxPerturbMajorant A Q X * X.entryAbs) X.entryAbs).maxNorm := by
  rfl

/-- Repaired computable matrix upper bound `m_Q^{upp}(A)` from Corollary 3.2, Equation `(3.6)`
(with `|A| |X⁻¹|` in place of the dimension-mismatched `|X⁻¹| |A|`). -/
noncomputable def qxMixedCondQUpper {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (A.entryAbs * X⁻¹.entryAbs + Q.entryAbs * qxPerturbMajorant A Q X).maxNorm / Q.maxNorm

/-- Definitional expansion of `qxMixedCondQUpper`. -/
theorem qxMixedCondQUpper_def {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    qxMixedCondQUpper A Q X =
      (A.entryAbs * X⁻¹.entryAbs + Q.entryAbs * qxPerturbMajorant A Q X).maxNorm / Q.maxNorm := by
  rfl

/-- Repaired computable matrix upper bound `c_Q^{upp}(A)` from Corollary 3.2, Equation `(3.7)`
(with `|A| |X⁻¹|` in place of the dimension-mismatched `|X⁻¹| |A|`). -/
noncomputable def qxCompCondQUpper {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (matrixEntrywiseDiv
    (A.entryAbs * X⁻¹.entryAbs + Q.entryAbs * qxPerturbMajorant A Q X) Q.entryAbs).maxNorm

/-- Definitional expansion of `qxCompCondQUpper`. -/
theorem qxCompCondQUpper_def {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    qxCompCondQUpper A Q X =
      (matrixEntrywiseDiv
        (A.entryAbs * X⁻¹.entryAbs + Q.entryAbs * qxPerturbMajorant A Q X) Q.entryAbs).maxNorm := by
  rfl

private lemma entryAbs_nonneg {I J : Type*} (M : Matrix I J ℝ) (i : I) (j : J) :
    0 ≤ M.entryAbs i j := by
  rw [entryAbs_apply]; exact abs_nonneg _

private lemma abs_mul_apply_le {I J K : Type*} [Fintype J]
    (U : Matrix I J ℝ) (V : Matrix J K ℝ) (i : I) (k : K) :
    |(U * V) i k| ≤ (U.entryAbs * V.entryAbs) i k := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, entryAbs_apply, entryAbs_apply]

private lemma abs_mul_three_apply_le {I J K L : Type*} [Fintype J] [Fintype K]
    (U : Matrix I J ℝ) (V : Matrix J K ℝ) (W : Matrix K L ℝ) (i : I) (l : L) :
    |(U * V * W) i l| ≤ (U.entryAbs * V.entryAbs * W.entryAbs) i l := by
  refine (abs_mul_apply_le (U * V) W i l).trans ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [entryAbs_apply]
  exact mul_le_mul_of_nonneg_right (abs_mul_apply_le U V i k) (entryAbs_nonneg W k l)

private lemma abs_upx_apply_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |upx M i j| ≤ upx M.entryAbs i j := by
  rw [upx_apply, upx_apply, entryAbs_apply]
  split_ifs
  · exact le_rfl
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
  · simp

private lemma upx_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℝ) :
    upx (∑ i ∈ s, f i) = ∑ i ∈ s, upx (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp [upx_apply]
  | insert a s ha ih => simp [Finset.sum_insert ha, upx_add, ih]

private lemma sum_entryAbs_smul_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∑ p : Fin n × Fin m, A.entryAbs.vec p • Matrix.single p.2 p.1 (1 : ℝ) = A.entryAbs := by
  classical
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (j, i)]
  · simp
  · intro p _ hp
    have hij : ¬ (p.2 = i ∧ p.1 = j) := fun h ↦ hp (Prod.ext h.2 h.1)
    simp [hij]
  · intro hmem; exact absurd (Finset.mem_univ (j, i)) hmem

/-- Entrywise majorization of `|G_X| vec(|A|)` by `xvec(qxPerturbMajorant A Q X * |X|)`. -/
theorem entryAbs_qxGX_mulVec_le {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ij : DoubleConeIdx n) :
    ((qxGX Q X).entryAbs *ᵥ A.entryAbs.vec) ij ≤
      xvec (qxPerturbMajorant A Q X * X.entryAbs) ij := by
  classical
  rw [mulVec, dotProduct]
  have hcol : ∀ p : Fin n × Fin m,
      (qxGX Q X).entryAbs ij p * A.entryAbs.vec p ≤
        xvec (upx (Qᵀ.entryAbs * Matrix.single p.2 p.1 (1 : ℝ) * X⁻¹.entryAbs +
          X⁻¹ᵀ.entryAbs * (Matrix.single p.2 p.1 (1 : ℝ))ᵀ * Q.entryAbs) * X.entryAbs) ij *
          A.entryAbs.vec p := by
    intro p
    rw [entryAbs_apply]
    refine mul_le_mul_of_nonneg_right ?_ (entryAbs_nonneg A p.2 p.1)
    let E : Matrix (Fin m) (Fin n) ℝ := Matrix.single p.2 p.1 (1 : ℝ)
    have hE_abs : E.entryAbs = E := by
      ext r c; rw [entryAbs_apply]
      by_cases h : p.2 = r ∧ p.1 = c <;> simp [E, h]
    have hEntry : qxGX Q X ij p = xvec (upx (Qᵀ * E * X⁻¹ + X⁻¹ᵀ * Eᵀ * Q) * X) ij := by
      have hvec : (qxGX Q X *ᵥ E.vec) ij = qxGX Q X ij p := by
        rw [mulVec, dotProduct, Finset.sum_eq_single p]
        · change qxGX Q X ij p * E p.2 p.1 = qxGX Q X ij p
          simp [E]
        · intro q _ hqp
          have hq : ¬ (p.2 = q.2 ∧ p.1 = q.1) := fun h ↦ hqp (Prod.ext h.2.symm h.1.symm)
          change qxGX Q X ij q * E q.2 q.1 = 0
          simp [E, hq]
        · intro hmem; exact absurd (Finset.mem_univ p) hmem
      rw [← hvec, qxGX_mulVec_vec]
    rw [hEntry, xvec_apply, xvec_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, ← entryAbs_apply X k ij.1.1]
    refine mul_le_mul ?_ le_rfl (entryAbs_nonneg X k ij.1.1) ?_
    · refine (abs_upx_apply_le _ _ _).trans ?_
      rw [upx_apply, upx_apply]
      have hM : (Qᵀ * E * X⁻¹ + X⁻¹ᵀ * Eᵀ * Q).entryAbs ij.1.2 k ≤
          (Qᵀ.entryAbs * E * X⁻¹.entryAbs + X⁻¹ᵀ.entryAbs * Eᵀ * Q.entryAbs) ij.1.2 k := by
        rw [entryAbs_apply, Matrix.add_apply, Matrix.add_apply]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · simpa only [hE_abs] using abs_mul_three_apply_le Qᵀ E X⁻¹ ij.1.2 k
        · simpa only [entryAbs_transpose, hE_abs] using
            abs_mul_three_apply_le X⁻¹ᵀ Eᵀ Q ij.1.2 k
      split_ifs
      · exact hM
      · exact mul_le_mul_of_nonneg_left hM (by norm_num)
      · exact le_rfl
    · rw [upx_apply]
      have hnn : ∀ a b, 0 ≤ (Qᵀ.entryAbs * E * X⁻¹.entryAbs +
          X⁻¹ᵀ.entryAbs * Eᵀ * Q.entryAbs) a b := fun a b ↦ by
        rw [Matrix.add_apply]
        refine add_nonneg ?_ ?_
        · simp only [Matrix.mul_apply]
          exact Finset.sum_nonneg fun l _ ↦ mul_nonneg
            (Finset.sum_nonneg fun r _ ↦ mul_nonneg (entryAbs_nonneg _ _ _)
              (by by_cases h : p.2 = r ∧ p.1 = l <;> simp [E, h]))
            (entryAbs_nonneg _ _ _)
        · simp only [Matrix.mul_apply]
          exact Finset.sum_nonneg fun l _ ↦ mul_nonneg
            (Finset.sum_nonneg fun r _ ↦ mul_nonneg (entryAbs_nonneg _ _ _)
              (by by_cases h : p.2 = l ∧ p.1 = r <;> simp [E, h]))
            (entryAbs_nonneg _ _ _)
      split_ifs
      · exact hnn _ _
      · exact mul_nonneg (by norm_num) (hnn _ _)
      · exact le_rfl
  have hsum_eq :
      (∑ p : Fin n × Fin m,
        xvec (upx (Qᵀ.entryAbs * Matrix.single p.2 p.1 (1 : ℝ) * X⁻¹.entryAbs +
          X⁻¹ᵀ.entryAbs * (Matrix.single p.2 p.1 (1 : ℝ))ᵀ * Q.entryAbs) * X.entryAbs) ij *
          A.entryAbs.vec p) =
      xvec (upx (Qᵀ.entryAbs *
          (∑ p : Fin n × Fin m, A.entryAbs.vec p • Matrix.single p.2 p.1 (1 : ℝ)) *
          X⁻¹.entryAbs +
        X⁻¹ᵀ.entryAbs *
          (∑ p : Fin n × Fin m, A.entryAbs.vec p • Matrix.single p.2 p.1 (1 : ℝ))ᵀ *
          Q.entryAbs) * X.entryAbs) ij := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, transpose_sum, transpose_smul,
      Matrix.mul_smul, Matrix.smul_mul, upx_add, upx_sum, upx_smul,
      xvec_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (A.entryAbs.vec _)]
  calc (∑ p : Fin n × Fin m, (qxGX Q X).entryAbs ij p * A.entryAbs.vec p)
      ≤ ∑ p : Fin n × Fin m,
          xvec (upx (Qᵀ.entryAbs * Matrix.single p.2 p.1 (1 : ℝ) * X⁻¹.entryAbs +
            X⁻¹ᵀ.entryAbs * (Matrix.single p.2 p.1 (1 : ℝ))ᵀ * Q.entryAbs) * X.entryAbs) ij *
            A.entryAbs.vec p := Finset.sum_le_sum fun p _ ↦ hcol p
    _ = xvec (qxPerturbMajorant A Q X * X.entryAbs) ij := by
        rw [hsum_eq, sum_entryAbs_smul_single, ← entryAbs_transpose A,
          qxPerturbMajorant_def, add_comm]

/-- Entrywise majorization of `|G_Q| vec(|A|)` by
`vec(|A| |X⁻¹| + |Q| qxPerturbMajorant A Q X)`. -/
theorem entryAbs_qxGQ_mulVec_le {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (q : Fin n × Fin m) :
    ((qxGQ Q X).entryAbs *ᵥ A.entryAbs.vec) q ≤
      (A.entryAbs * X⁻¹.entryAbs + Q.entryAbs * qxPerturbMajorant A Q X).vec q := by
  classical
  rw [mulVec, dotProduct]
  have hcol : ∀ p : Fin n × Fin m,
      (qxGQ Q X).entryAbs q p * A.entryAbs.vec p ≤
        (Matrix.single p.2 p.1 (1 : ℝ) * X⁻¹.entryAbs +
          Q.entryAbs * upx (Qᵀ.entryAbs * Matrix.single p.2 p.1 (1 : ℝ) * X⁻¹.entryAbs +
            X⁻¹ᵀ.entryAbs * (Matrix.single p.2 p.1 (1 : ℝ))ᵀ * Q.entryAbs)).vec q *
          A.entryAbs.vec p := by
    intro p
    rw [entryAbs_apply]
    refine mul_le_mul_of_nonneg_right ?_ (entryAbs_nonneg A p.2 p.1)
    let E : Matrix (Fin m) (Fin n) ℝ := Matrix.single p.2 p.1 (1 : ℝ)
    have hE_abs : E.entryAbs = E := by
      ext r c; rw [entryAbs_apply]
      by_cases h : p.2 = r ∧ p.1 = c <;> simp [E, h]
    have hEntry : qxGQ Q X q p =
        (E * X⁻¹ - Q * upx (Qᵀ * E * X⁻¹ + X⁻¹ᵀ * Eᵀ * Q)).vec q := by
      have hvec : (qxGQ Q X *ᵥ E.vec) q = qxGQ Q X q p := by
        rw [mulVec, dotProduct, Finset.sum_eq_single p]
        · change qxGQ Q X q p * E p.2 p.1 = qxGQ Q X q p
          simp [E]
        · intro r _ hrp
          have hr : ¬ (p.2 = r.2 ∧ p.1 = r.1) := fun h ↦ hrp (Prod.ext h.2.symm h.1.symm)
          change qxGQ Q X q r * E r.2 r.1 = 0
          simp [E, hr]
        · intro hmem; exact absurd (Finset.mem_univ p) hmem
      rw [← hvec, qxGQ_mulVec_vec]
    rw [hEntry]
    change |(E * X⁻¹ - Q * upx (Qᵀ * E * X⁻¹ + X⁻¹ᵀ * Eᵀ * Q)) q.2 q.1| ≤
      (E * X⁻¹.entryAbs + Q.entryAbs * upx (Qᵀ.entryAbs * E * X⁻¹.entryAbs +
        X⁻¹ᵀ.entryAbs * Eᵀ * Q.entryAbs)) q.2 q.1
    rw [Matrix.sub_apply, Matrix.add_apply]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simpa only [hE_abs] using abs_mul_apply_le E X⁻¹ q.2 q.1
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, ← entryAbs_apply Q q.2 k]
      refine mul_le_mul le_rfl ((abs_upx_apply_le _ _ _).trans ?_) (abs_nonneg _)
        (entryAbs_nonneg Q q.2 k)
      rw [upx_apply, upx_apply]
      have hM : (Qᵀ * E * X⁻¹ + X⁻¹ᵀ * Eᵀ * Q).entryAbs k q.1 ≤
          (Qᵀ.entryAbs * E * X⁻¹.entryAbs + X⁻¹ᵀ.entryAbs * Eᵀ * Q.entryAbs) k q.1 := by
        rw [entryAbs_apply, Matrix.add_apply, Matrix.add_apply]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · simpa only [hE_abs] using abs_mul_three_apply_le Qᵀ E X⁻¹ k q.1
        · simpa only [entryAbs_transpose, hE_abs] using
            abs_mul_three_apply_le X⁻¹ᵀ Eᵀ Q k q.1
      split_ifs
      · exact hM
      · exact mul_le_mul_of_nonneg_left hM (by norm_num)
      · exact le_rfl
  have hsum_eq :
      (∑ p : Fin n × Fin m,
        (Matrix.single p.2 p.1 (1 : ℝ) * X⁻¹.entryAbs +
          Q.entryAbs * upx (Qᵀ.entryAbs * Matrix.single p.2 p.1 (1 : ℝ) * X⁻¹.entryAbs +
            X⁻¹ᵀ.entryAbs * (Matrix.single p.2 p.1 (1 : ℝ))ᵀ * Q.entryAbs)).vec q *
          A.entryAbs.vec p) =
      ((∑ p : Fin n × Fin m, A.entryAbs.vec p • Matrix.single p.2 p.1 (1 : ℝ)) * X⁻¹.entryAbs +
        Q.entryAbs * upx (Qᵀ.entryAbs *
            (∑ p : Fin n × Fin m, A.entryAbs.vec p • Matrix.single p.2 p.1 (1 : ℝ)) *
            X⁻¹.entryAbs +
          X⁻¹ᵀ.entryAbs *
            (∑ p : Fin n × Fin m, A.entryAbs.vec p • Matrix.single p.2 p.1 (1 : ℝ))ᵀ *
            Q.entryAbs)).vec q := by
    change ∑ p : Fin n × Fin m,
      ((Matrix.single p.2 p.1 (1 : ℝ) * X⁻¹.entryAbs) q.2 q.1 +
        (Q.entryAbs * upx (Qᵀ.entryAbs * Matrix.single p.2 p.1 (1 : ℝ) * X⁻¹.entryAbs +
          X⁻¹ᵀ.entryAbs * (Matrix.single p.2 p.1 (1 : ℝ))ᵀ * Q.entryAbs)) q.2 q.1) *
        A.entryAbs.vec p =
      ((∑ p : Fin n × Fin m, A.entryAbs.vec p • Matrix.single p.2 p.1 (1 : ℝ)) * X⁻¹.entryAbs)
        q.2 q.1 +
      (Q.entryAbs * upx (Qᵀ.entryAbs *
          (∑ p : Fin n × Fin m, A.entryAbs.vec p • Matrix.single p.2 p.1 (1 : ℝ)) *
          X⁻¹.entryAbs +
        X⁻¹ᵀ.entryAbs *
          (∑ p : Fin n × Fin m, A.entryAbs.vec p • Matrix.single p.2 p.1 (1 : ℝ))ᵀ *
          Q.entryAbs)) q.2 q.1
    simp only [add_mul, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul, transpose_sum,
      transpose_smul, Matrix.mul_smul, Matrix.smul_mul, upx_add, upx_sum, upx_smul,
      Matrix.mul_add, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      mul_comm (A.entryAbs.vec _)]
  calc (∑ p : Fin n × Fin m, (qxGQ Q X).entryAbs q p * A.entryAbs.vec p)
      ≤ ∑ p : Fin n × Fin m,
          (Matrix.single p.2 p.1 (1 : ℝ) * X⁻¹.entryAbs +
            Q.entryAbs * upx (Qᵀ.entryAbs * Matrix.single p.2 p.1 (1 : ℝ) * X⁻¹.entryAbs +
              X⁻¹ᵀ.entryAbs * (Matrix.single p.2 p.1 (1 : ℝ))ᵀ * Q.entryAbs)).vec q *
            A.entryAbs.vec p := Finset.sum_le_sum fun p _ ↦ hcol p
    _ = (A.entryAbs * X⁻¹.entryAbs + Q.entryAbs * qxPerturbMajorant A Q X).vec q := by
        rw [hsum_eq, sum_entryAbs_smul_single, ← entryAbs_transpose A,
          qxPerturbMajorant_def, add_comm (X⁻¹ᵀ.entryAbs * _ * _)]

/-- **Corollary 3.2, Equation `(3.4)`**: `m_X ≤ m_X^{upp}(A)`. -/
theorem qxMixedCondX_le_upper {m n : ℕ} (hn : 0 < n) {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxMixedCondX A ≤ qxMixedCondXUpper A Q X := by
  refine (qxMixedCondX_le_unstructured hn hQX).trans ?_
  rw [qxMixedCondXUpper_def, ← norm_vec_eq_maxNorm]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg X.vec)
  have hnorm_le : ‖(qxGX Q X).entryAbs *ᵥ A.entryAbs.vec‖ ≤
      ‖xvec (qxPerturbMajorant A Q X * X.entryAbs)‖ := by
    refine (pi_norm_le_iff_of_nonneg
      (norm_nonneg (xvec (qxPerturbMajorant A Q X * X.entryAbs)))).mpr fun ij ↦ ?_
    have hnn : 0 ≤ ((qxGX Q X).entryAbs *ᵥ A.entryAbs.vec) ij := by
      rw [mulVec, dotProduct]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (entryAbs_qxGX_mulVec_le A Q X ij).trans
      ((le_abs_self _).trans (norm_le_pi_norm (xvec (qxPerturbMajorant A Q X * X.entryAbs)) ij))
  exact hnorm_le.trans (norm_xvec_le_maxNorm _)

/-- **Corollary 3.2, repaired Equation `(3.5)`**: `c_X ≤ c_X^{upp}(A)`. -/
theorem qxCompCondX_le_upper {m n : ℕ} (hn : 0 < n) {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxCompCondX A ≤ qxCompCondXUpper A Q X := by
  refine (qxCompCondX_le_unstructured hn hQX).trans ?_
  rw [qxCompCondXUpper_def, maxNorm_matrixEntrywiseDiv]
  have hdiv_le : ‖entrywiseDiv ((qxGX Q X).entryAbs *ᵥ A.entryAbs.vec) (xvec X.entryAbs)‖ ≤
      ‖entrywiseDiv (xvec (qxPerturbMajorant A Q X * X.entryAbs)) (xvec X.entryAbs)‖ :=
    norm_entrywiseDiv_mono_of_nonneg
      (fun ij ↦ by
        rw [mulVec, dotProduct]
        exact Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _))
      (entryAbs_qxGX_mulVec_le A Q X)
      (fun ij ↦ by rw [xvec_apply]; exact entryAbs_nonneg _ _ _)
  refine hdiv_le.trans ((pi_norm_le_iff_of_nonneg
    (norm_nonneg (entrywiseDiv (qxPerturbMajorant A Q X * X.entryAbs).vec
      X.entryAbs.vec))).mpr fun ij ↦ ?_)
  have heq : entrywiseDiv (xvec (qxPerturbMajorant A Q X * X.entryAbs)) (xvec X.entryAbs) ij =
      entrywiseDiv (qxPerturbMajorant A Q X * X.entryAbs).vec X.entryAbs.vec ij.1 := by
    simp only [entrywiseDiv_apply, xvec_apply]
    rfl
  rw [heq]
  exact norm_le_pi_norm (entrywiseDiv (qxPerturbMajorant A Q X * X.entryAbs).vec X.entryAbs.vec)
    ij.1

/-- **Corollary 3.2, repaired Equation `(3.6)`**: `m_Q ≤ m_Q^{upp}(A)`. -/
theorem qxMixedCondQ_le_upper {m n : ℕ} (hn : 0 < n) {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxMixedCondQ A ≤ qxMixedCondQUpper A Q X := by
  refine (qxMixedCondQ_le_unstructured hn hQX).trans ?_
  conv_lhs => rw [← norm_vec_eq_maxNorm Q]
  conv_rhs =>
    rw [qxMixedCondQUpper_def,
      ← norm_vec_eq_maxNorm (A.entryAbs * X⁻¹.entryAbs + Q.entryAbs * qxPerturbMajorant A Q X),
      ← norm_vec_eq_maxNorm Q]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg Q.vec)
  rw [pi_norm_le_iff_of_nonneg
    (norm_nonneg (A.entryAbs * X⁻¹.entryAbs + Q.entryAbs * qxPerturbMajorant A Q X).vec)]
  intro q
  have hnn : 0 ≤ ((qxGQ Q X).entryAbs *ᵥ A.entryAbs.vec) q := by
    rw [mulVec, dotProduct]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (entryAbs_qxGQ_mulVec_le A Q X q).trans
    ((le_abs_self _).trans
      (norm_le_pi_norm (A.entryAbs * X⁻¹.entryAbs + Q.entryAbs * qxPerturbMajorant A Q X).vec q))

/-- **Corollary 3.2, repaired Equation `(3.7)`**: `c_Q ≤ c_Q^{upp}(A)`. -/
theorem qxCompCondQ_le_upper {m n : ℕ} (hn : 0 < n) {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxCompCondQ A ≤ qxCompCondQUpper A Q X := by
  refine (qxCompCondQ_le_unstructured hn hQX).trans ?_
  rw [qxCompCondQUpper_def, maxNorm_matrixEntrywiseDiv]
  exact norm_entrywiseDiv_mono_of_nonneg
    (fun q ↦ by
      rw [mulVec, dotProduct]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _))
    (entryAbs_qxGQ_mulVec_le A Q X)
    (fun q ↦ entryAbs_nonneg Q q.2 q.1)

end Corollary33

/-! ### 2. Section 3 source discrepancy counterexamples -/

section SourceErrataCounterexamples

/-- **Counterexample to printed `(3.3)` (`vec(|Q|)` instead of `vec(|A|)`)**: on `Fin 3 × Fin 3`
with perplectic orthogonal `Q`, `X = 200 • 1`, and `A = 200 • Q`, the printed formula
`‖|G_Q| vec(|Q|)‖_∞ / ‖Q‖_max` is `< 1 / 5`, whereas the true structured mixed condition number
`qxMixedCondQ A` satisfies `1 / 4 ≤ qxMixedCondQ A`. -/
theorem erratum_thm32_mQ_vecQ_counterexample :
    let s : ℝ := 1 / Real.sqrt 2
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1 / 2, s, -(1 / 2)], ![-s, 0, -s], ![-(1 / 2), s, 1 / 2]]
    let X : Matrix (Fin 3) (Fin 3) ℝ := (200 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let A : Matrix (Fin 3) (Fin 3) ℝ := (200 : ℝ) • Q
    (IsQXFactorization A) Q X ∧
      ‖(qxGQ Q X).entryAbs *ᵥ Q.entryAbs.vec‖ / Q.maxNorm < 1 / 5 ∧
      1 / 4 ≤ qxMixedCondQ A := by
  intro s Q X A
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hs_lt_one : s < 1 :=
    (sq_lt_sq₀ hs_pos.le zero_le_one).mp (by linarith)
  have hhalf_le_s : (1 / 2 : ℝ) ≤ s :=
    (sq_le_sq₀ (by norm_num) hs_pos.le).mp (by linarith)
  have hs_lt_three_quarters : s < 3 / 4 :=
    (sq_lt_sq₀ hs_pos.le (by norm_num)).mp (by linarith)
  have hQC : IsCentrosymmetric Q := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;> simp [Q, Fin.rev]
  have hQO : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hs_sq]
  have hQP : IsPerplecticCols Q :=
    isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr ⟨hQC, hQO⟩
  have hXX : IsXMatrix X := isXMatrix_one.smul 200
  have hXpos : HasPosConeDiag X :=
    (hasPosConeDiag_def X).mpr
      ⟨fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi; norm_num [X, Fin.rev],
       fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi; norm_num [X]⟩
  have hQX : (IsQXFactorization A) Q X :=
    (isQXFactorization_def A Q X).mpr
      ⟨hQP, hXX, hXpos, by dsimp [A, X]; rw [Matrix.mul_smul, Matrix.mul_one]⟩
  have hXinv : X⁻¹ = (1 / 200 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp [X]; rw [smul_mul_smul_comm, Matrix.mul_one]; norm_num
  have hQ_max_ge : s ≤ Q.maxNorm := by
    rw [← norm_vec_eq_maxNorm]
    simpa [Q, abs_of_pos hs_pos] using norm_le_pi_norm Q.vec (1, 0)
  have hGQ_entry_le : ∀ r c : Fin 3 × Fin 3, |(qxGQ Q X) r c| ≤ 7 / 400 := by
    intro r c
    let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single c.2 c.1 (1 : ℝ)
    have hEntry : qxGQ Q X r c =
        (E * X⁻¹ - Q * upx (Qᵀ * E * X⁻¹ + X⁻¹ᵀ * Eᵀ * Q)).vec r := by
      have hvec : (qxGQ Q X *ᵥ E.vec) r = qxGQ Q X r c := by
        rw [mulVec, dotProduct, Finset.sum_eq_single c]
        · change qxGQ Q X r c * E c.2 c.1 = qxGQ Q X r c
          simp [E]
        · intro q _ hqc
          have hq : ¬ (c.2 = q.2 ∧ c.1 = q.1) := fun h ↦ hqc (Prod.ext h.2.symm h.1.symm)
          change qxGQ Q X r q * E q.2 q.1 = 0
          simp [E, hq]
        · intro hmem; exact absurd (Finset.mem_univ c) hmem
      rw [← hvec, qxGQ_mulVec_vec]
    rw [hEntry]
    change |(E * X⁻¹ - Q * upx (Qᵀ * E * X⁻¹ + X⁻¹ᵀ * Eᵀ * Q)) r.2 r.1| ≤ 7 / 400
    rw [Matrix.sub_apply]
    have hEX : |(E * X⁻¹) r.2 r.1| ≤ 1 / 200 := by
      rw [hXinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 200)]
      have hE1 : |E r.2 r.1| ≤ 1 := by
        by_cases h : c.2 = r.2 ∧ c.1 = r.1 <;> simp [E, h]
      linarith
    have hQupx : |(Q * upx (Qᵀ * E * X⁻¹ + X⁻¹ᵀ * Eᵀ * Q)) r.2 r.1| ≤ 5 / 400 := by
      have hM : upx (Qᵀ * E * X⁻¹ + X⁻¹ᵀ * Eᵀ * Q) =
          (1 / 200 : ℝ) • upx (Qᵀ * E + Eᵀ * Q) := by
        rw [hXinv, transpose_smul, transpose_one, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, ← smul_add, upx_smul]
      rw [hM, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, abs_mul]
      have hupx_entry : ∀ a b : Fin 3, |upx (Qᵀ * E + Eᵀ * Q) a b| ≤ 2 * s := by
        intro a b
        have hE_frob : frobNorm E ≤ 1 := by
          refine (sq_le_sq₀ (frobNorm_nonneg E) zero_le_one).mp ?_
          rw [frobNorm_sq_eq_sum]; simp only [Fin.sum_univ_three]
          rcases c with ⟨c1, c2⟩
          fin_cases c1 <;> fin_cases c2 <;> simp [E]
        have hQE_entry : ∀ u v : Fin 3, |(Qᵀ * E) u v| ≤ 1 := fun u v ↦
          (abs_apply_le_frobNorm (Qᵀ * E) u v).trans
            ((frobNorm_mul_le_spectralNorm_mul_frobNorm Qᵀ E).trans
              (by rw [spectralNorm_transpose]
                  exact (mul_le_mul hQP.spectralNorm_le_one hE_frob (frobNorm_nonneg E)
                    zero_le_one).trans_eq (mul_one 1)))
        have hEQ_entry : ∀ u v : Fin 3, |(Eᵀ * Q) u v| ≤ 1 := fun u v ↦
          (abs_apply_le_frobNorm (Eᵀ * Q) u v).trans
            ((frobNorm_mul_le_frobNorm_mul_spectralNorm Eᵀ Q).trans
              (by rw [frobNorm_transpose]
                  exact (mul_le_mul hE_frob hQP.spectralNorm_le_one (spectralNorm_nonneg Q)
                    zero_le_one).trans_eq (mul_one 1)))
        rw [upx_apply]
        split_ifs with hlt heq
        · rw [Matrix.add_apply]
          have hQE_s : |(Qᵀ * E) a b| ≤ s := by
            rcases c with ⟨c1, c2⟩
            fin_cases a <;> fin_cases b <;> simp [coneDepth_def, Fin.rev] at hlt <;>
              fin_cases c1 <;> fin_cases c2 <;>
              simp [Q, E, Matrix.mul_apply, Fin.sum_univ_three, abs_of_pos hs_pos] <;>
              linarith
          have hEQ_s : |(Eᵀ * Q) a b| ≤ s := by
            rcases c with ⟨c1, c2⟩
            fin_cases a <;> fin_cases b <;> simp [coneDepth_def, Fin.rev] at hlt <;>
              fin_cases c1 <;> fin_cases c2 <;>
              simp [Q, E, Matrix.mul_apply, Fin.sum_univ_three, abs_of_pos hs_pos] <;>
              linarith
          exact (abs_add_le _ _).trans (by linarith)
        · rw [Matrix.add_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
          have := (abs_add_le _ _).trans (add_le_add (hQE_entry a b) (hEQ_entry a b))
          linarith
        · rw [abs_zero]; exact mul_nonneg zero_le_two hs_pos.le
      have hsub_le : |(Q * upx (Qᵀ * E + Eᵀ * Q)) r.2 r.1| ≤ 5 / 2 := by
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hrow_sum : ∑ k : Fin 3, |Q r.2 k| ≤ 1 + s := by
          rcases r with ⟨r1, r2⟩
          fin_cases r2 <;> simp [Q, Fin.sum_univ_three, abs_of_pos hs_pos] <;> linarith
        calc (∑ k : Fin 3, |Q r.2 k * upx (Qᵀ * E + Eᵀ * Q) k r.1|)
            = ∑ k : Fin 3, |Q r.2 k| * |upx (Qᵀ * E + Eᵀ * Q) k r.1| := by
              simp only [abs_mul]
          _ ≤ ∑ k : Fin 3, |Q r.2 k| * (2 * s) :=
              Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (hupx_entry k r.1) (abs_nonneg _)
          _ = (∑ k : Fin 3, |Q r.2 k|) * (2 * s) := (Finset.sum_mul _ _ _).symm
          _ ≤ (1 + s) * (2 * s) := mul_le_mul_of_nonneg_right hrow_sum (by positivity)
          _ = 2 * s + 2 * s ^ 2 := by ring
          _ ≤ 5 / 2 := by nlinarith [hs_sq, hs_lt_three_quarters]
      calc |(1 / 200 : ℝ)| * |(Q * upx (Qᵀ * E + Eᵀ * Q)) r.2 r.1|
          ≤ (1 / 200 : ℝ) * (5 / 2) := by
            rw [abs_of_pos (by norm_num)]
            exact mul_le_mul_of_nonneg_left hsub_le (by norm_num)
        _ = 5 / 400 := by ring
    exact (abs_sub _ _).trans (by linarith)
  have hprinted_lt : ‖(qxGQ Q X).entryAbs *ᵥ Q.entryAbs.vec‖ / Q.maxNorm < 1 / 5 := by
    have hQ_sum : ∑ c : Fin 3 × Fin 3, Q.entryAbs.vec c = 2 + 4 * s := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three]
      simp [entryAbs_apply, Q, abs_of_pos hs_pos]
      ring
    have hvec_le : ‖(qxGQ Q X).entryAbs *ᵥ Q.entryAbs.vec‖ ≤ 7 / 80 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun r ↦ ?_
      have hnn : 0 ≤ ((qxGQ Q X).entryAbs *ᵥ Q.entryAbs.vec) r := by
        rw [mulVec, dotProduct]
        exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, mulVec, dotProduct]
      calc (∑ c : Fin 3 × Fin 3, (qxGQ Q X).entryAbs r c * Q.entryAbs.vec c)
          ≤ ∑ c : Fin 3 × Fin 3, (7 / 400 : ℝ) * Q.entryAbs.vec c :=
            Finset.sum_le_sum fun c _ ↦ by
              rw [entryAbs_apply]
              exact mul_le_mul_of_nonneg_right (hGQ_entry_le r c) (entryAbs_nonneg _ _ _)
        _ = (7 / 400 : ℝ) * ∑ c : Fin 3 × Fin 3, Q.entryAbs.vec c := (Finset.mul_sum _ _ _).symm
        _ = (7 / 400 : ℝ) * (2 + 4 * s) := by rw [hQ_sum]
        _ ≤ 7 / 80 := by nlinarith [hs_lt_three_quarters]
    have hs_ge : (7 / 10 : ℝ) ≤ s :=
      (sq_le_sq₀ (by norm_num) hs_pos.le).mp (by linarith)
    calc ‖(qxGQ Q X).entryAbs *ᵥ Q.entryAbs.vec‖ / Q.maxNorm
        ≤ (7 / 80 : ℝ) / s := div_le_div₀ (by norm_num) hvec_le hs_pos hQ_max_ge
      _ ≤ (7 / 80 : ℝ) / (7 / 10 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_ge
      _ < 1 / 5 := by norm_num
  have htrue_ge : 1 / 4 ≤ qxMixedCondQ A := by
    rw [qxMixedCondQ_eq (by omega) hQX]
    let ΔA : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.single 0 0 100 + Matrix.single 2 2 100
    have hΔAC : IsCentrosymmetric ΔA := by
      rw [isCentrosymmetric_iff_apply]; intro i j
      fin_cases i <;> fin_cases j <;> simp [ΔA, Fin.rev]
    have hΔA_le : ∀ c : Fin 3 × Fin 3, |ΔA.vec c| ≤ A.entryAbs.vec c := by
      intro ⟨j, i⟩
      change |ΔA i j| ≤ A.entryAbs i j
      rw [entryAbs_apply]
      fin_cases i <;> fin_cases j <;>
        simp [ΔA, A, Q, abs_of_pos hs_pos] <;> linarith
    have hQ_max_le : Q.maxNorm ≤ s := by
      rw [← norm_vec_eq_maxNorm]
      refine (pi_norm_le_iff_of_nonneg hs_pos.le).mpr fun ⟨j, i⟩ ↦ ?_
      rw [Real.norm_eq_abs]
      change |Q i j| ≤ s
      fin_cases i <;> fin_cases j <;> simp [Q, abs_of_pos hs_pos] <;> linarith
    have hproj_eq : (qxGQ Q X * involutionProjMatrix (centroInvolution 3 3)) *ᵥ ΔA.vec =
        qxGQ Q X *ᵥ ΔA.vec := by
      rw [← mulVec_mulVec,
        involutionProjMatrix_mulVec_of_mem ((vec_mem_centroInvolutionFixedSet_iff ΔA).mpr hΔAC)]
    have h00_val : (qxGQ Q X *ᵥ ΔA.vec) (0, 0) = 1 / 4 := by
      rw [qxGQ_mulVec_vec]
      change (ΔA * X⁻¹ - Q * upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q)) 0 0 = 1 / 4
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Fin.sum_univ_three, upx_apply, coneDepth_def, Fin.rev]
      rw [hXinv]
      simp [Q, ΔA, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    have hnum_ge : 1 / 4 ≤
        ‖(qxGQ Q X * involutionProjMatrix (centroInvolution 3 3)).entryAbs *ᵥ A.entryAbs.vec‖ := by
      have hcoord := norm_le_pi_norm
        ((qxGQ Q X * involutionProjMatrix (centroInvolution 3 3)).entryAbs *ᵥ A.entryAbs.vec)
        (0, 0)
      have hnn : 0 ≤
          ((qxGQ Q X * involutionProjMatrix (centroInvolution 3 3)).entryAbs *ᵥ A.entryAbs.vec)
            (0, 0) := by
        rw [mulVec, dotProduct]
        exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hcoord
      have hbound : 1 / 4 ≤
          ((qxGQ Q X * involutionProjMatrix (centroInvolution 3 3)).entryAbs *ᵥ A.entryAbs.vec)
            (0, 0) := by
        calc (1 / 4 : ℝ)
            = |(qxGQ Q X *ᵥ ΔA.vec) (0, 0)| := by rw [h00_val]; norm_num
          _ = |((qxGQ Q X * involutionProjMatrix (centroInvolution 3 3)) *ᵥ ΔA.vec) (0, 0)| := by
              rw [hproj_eq]
          _ ≤ ∑ c : Fin 3 × Fin 3,
                |(qxGQ Q X * involutionProjMatrix (centroInvolution 3 3)) (0,
                  0) c| * |ΔA.vec c| := by
              rw [mulVec, dotProduct]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
              rw [abs_mul]
          _ ≤ ∑ c : Fin 3 × Fin 3,
                (qxGQ Q X * involutionProjMatrix (centroInvolution 3 3)).entryAbs (0, 0) c *
                  A.entryAbs.vec c :=
              Finset.sum_le_sum fun c _ ↦ by
                rw [entryAbs_apply]
                exact mul_le_mul_of_nonneg_left (hΔA_le c) (abs_nonneg _)
      exact hbound.trans hcoord
    calc (1 / 4 : ℝ) = (1 / 4 : ℝ) / 1 := by norm_num
      _ ≤ ‖(qxGQ Q X * involutionProjMatrix (centroInvolution 3 3)).entryAbs *ᵥ
            A.entryAbs.vec‖ / Q.maxNorm :=
          div_le_div₀ (by positivity) hnum_ge
            (lt_of_lt_of_le (by positivity) hQ_max_ge) (hQ_max_le.trans hs_lt_one.le)
  exact ⟨hQX, hprinted_lt, htrue_ge⟩

/-- **Counterexample to printed `(3.5)` (`c_X^{upp}(A)` product and scalar denominator)**: for
`A = Q = X = (1 : Matrix (Fin 2) (Fin 2) ℝ)`, the printed expression
`‖upx((|X⁻¹ᵀ||Aᵀ||Q|)(|Qᵀ||A||X⁻¹|))|X|‖_max / ‖X‖_max` equals `1 / 2`, whereas `1 ≤
  qxCompCondX A`. -/
theorem erratum_cor33_cX_product_counterexample :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    (IsQXFactorization I2) I2 I2 ∧
      (upx ((I2⁻¹ᵀ.entryAbs * I2ᵀ.entryAbs * I2.entryAbs) *
        (I2ᵀ.entryAbs * I2.entryAbs * I2⁻¹.entryAbs)) * I2.entryAbs).maxNorm / I2.maxNorm =
        1 / 2 ∧
      1 ≤ qxCompCondX I2 := by
  intro I2
  have hQX : (IsQXFactorization I2) I2 I2 :=
    (isQXFactorization_def I2 I2 I2).mpr
      ⟨isPerplecticCols_one, isXMatrix_one,
       (hasPosConeDiag_def I2).mpr
         ⟨fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi; norm_num [I2, Fin.rev],
          fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi⟩,
       (Matrix.mul_one I2).symm⟩
  have hmax_one : I2.maxNorm = 1 := by
    rw [← norm_vec_eq_maxNorm]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ⟨j, i⟩ ↦ ?_
      rw [Real.norm_eq_abs]
      change |I2 i j| ≤ 1
      fin_cases i <;> fin_cases j <;> simp [I2]
    · simpa [I2] using norm_le_pi_norm I2.vec (0, 0)
  have hprinted :
      (upx ((I2⁻¹ᵀ.entryAbs * I2ᵀ.entryAbs * I2.entryAbs) *
        (I2ᵀ.entryAbs * I2.entryAbs * I2⁻¹.entryAbs)) * I2.entryAbs).maxNorm / I2.maxNorm =
        1 / 2 := by
    have hup : upx I2 = (2 : ℝ)⁻¹ • I2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [I2, upx_apply, coneDepth_def, Fin.rev]
    simp only [I2, inv_one, transpose_one, entryAbs_one, Matrix.mul_one] at hup ⊢
    rw [hup, ← norm_vec_eq_maxNorm]
    have hsmul : ‖((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).vec‖ = 1 / 2 := by
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ⟨j, i⟩ ↦ ?_
        rw [Real.norm_eq_abs]
        change |((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ 1 / 2
        fin_cases i <;> fin_cases j <;> simp
      · have h00 := norm_le_pi_norm ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).vec (0, 0)
        rw [Real.norm_eq_abs] at h00
        change |((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0| ≤ _ at h00
        simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
        linarith
    rw [hsmul, hmax_one]; norm_num
  have htrue : 1 ≤ qxCompCondX I2 := by
    rw [qxCompCondX_eq (by omega) hQX]
    let ij₀ : DoubleConeIdx 2 := ⟨(0, 0), le_rfl⟩
    have hproj : (qxGX I2 I2 * involutionProjMatrix (centroInvolution 2 2)) *ᵥ I2.vec =
        qxGX I2 I2 *ᵥ I2.vec := by
      rw [← mulVec_mulVec,
        involutionProjMatrix_mulVec_of_mem
          ((vec_mem_centroInvolutionFixedSet_iff I2).mpr isCentrosymmetric_one)]
    have hgx_val : (qxGX I2 I2 *ᵥ I2.vec) ij₀ = 1 := by
      rw [qxGX_mulVec_vec, xvec_apply]
      have hup2 : upx ((2 : ℝ) • I2) = I2 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [I2, upx_apply, coneDepth_def, Fin.rev]
      have harg : I2ᵀ * I2 * I2⁻¹ + I2⁻¹ᵀ * I2ᵀ * I2 = (2 : ℝ) • I2 := by
        simp [I2, two_smul]
      rw [harg, hup2, Matrix.mul_one]; rfl
    have hcoord := norm_le_pi_norm
      (entrywiseDiv
        ((qxGX I2 I2 * involutionProjMatrix (centroInvolution 2 2)).entryAbs *ᵥ I2.entryAbs.vec)
        (xvec I2.entryAbs)) ij₀
    rw [entrywiseDiv_apply, xvec_apply, entryAbs_apply] at hcoord
    have hX00 : |I2 ij₀.1.2 ij₀.1.1| = 1 := by simp [I2, ij₀]
    have hnn : 0 ≤
        ((qxGX I2 I2 * involutionProjMatrix (centroInvolution 2 2)).entryAbs *ᵥ
          I2.entryAbs.vec) ij₀ := by
      rw [mulVec, dotProduct]
      exact Finset.sum_nonneg fun c _ ↦
        mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg I2 c.2 c.1)
    simp only [hX00, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, div_one,
      Real.norm_eq_abs, abs_of_nonneg hnn] at hcoord
    have hnum_ge : 1 ≤
        ((qxGX I2 I2 * involutionProjMatrix (centroInvolution 2 2)).entryAbs *ᵥ
          I2.entryAbs.vec) ij₀ := by
      calc (1 : ℝ)
          = |(qxGX I2 I2 *ᵥ I2.vec) ij₀| := by rw [hgx_val, abs_one]
        _ = |((qxGX I2 I2 * involutionProjMatrix (centroInvolution 2 2)) *ᵥ I2.vec) ij₀| := by
            rw [hproj]
        _ ≤ ∑ c : Fin 2 × Fin 2,
              |(qxGX I2 I2 * involutionProjMatrix (centroInvolution 2 2)) ij₀ c| * |I2.vec c| := by
            rw [mulVec, dotProduct]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
            rw [abs_mul]
        _ = ((qxGX I2 I2 * involutionProjMatrix (centroInvolution 2 2)).entryAbs *ᵥ
              I2.entryAbs.vec) ij₀ := by
            simp [mulVec, dotProduct, entryAbs_apply]
    exact hnum_ge.trans hcoord
  exact ⟨hQX, hprinted, htrue⟩

/-- **Dimension mismatch in printed `(3.6)`–`(3.7)` (`|X⁻¹| |A|` vs `|A| |X⁻¹|`)**: for
`(m, n) = (4, 2)`, `|X⁻¹|` has column index `Fin 2` while `|A|` has row index `Fin 4` (`2 ≠ 4`),
whereas the repaired product `A.entryAbs * X⁻¹.entryAbs` has matching inner index `Fin 2` and
output shape `Matrix (Fin 4) (Fin 2) ℝ`. -/
theorem erratum_cor33_rect_dim_counterexample :
    Fintype.card (Fin 2) ≠ Fintype.card (Fin 4) ∧
      ∀ (A : Matrix (Fin 4) (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ),
        (A.entryAbs * X⁻¹.entryAbs) 0 0 =
          |A 0 0| * |X⁻¹ 0 0| + |A 0 1| * |X⁻¹ 1 0| := by
  refine ⟨by simp, fun A X ↦ ?_⟩
  simp [Matrix.mul_apply, Fin.sum_univ_two, entryAbs_apply]

/-- **Necessity of the centrosymmetric subspace projector in Theorem 3.1 (Equations
`(3.2)`–`(3.3)`)**: on `Fin 2 × Fin 2` with `Q = 1`, `X = !![2, 1; 1, 2]`, and `A = Q * X`,
omitting `involutionProjMatrix (centroInvolution 2 2)` yields strictly larger formulas than the
true structured condition numbers: `m_X = 1 < 5 / 3`, `c_X = 1 < 7 / 3`, and `m_Q = 0 < 4 / 3`. -/
theorem erratum_thm31_unprojected_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Q * X
    (IsQXFactorization A) Q X ∧
      qxMixedCondX A = 1 ∧
      1 < ‖(qxGX Q X).entryAbs *ᵥ A.entryAbs.vec‖ / X.maxNorm ∧
      qxCompCondX A = 1 ∧
      1 < ‖entrywiseDiv ((qxGX Q X).entryAbs *ᵥ A.entryAbs.vec) (xvec X.entryAbs)‖ ∧
      qxMixedCondQ A = 0 ∧
      0 < ‖(qxGQ Q X).entryAbs *ᵥ A.entryAbs.vec‖ / Q.maxNorm := by
  intro Q X A
  have hXC : IsCentrosymmetric X := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Fin.rev]
  have hXD : IsDoubleCone X :=
    (isDoubleCone_def X).mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [coneDepth_def] at hij
  have hXpos : HasPosConeDiag X :=
    (hasPosConeDiag_def X).mpr
      ⟨fun i hi ↦ by
        fin_cases i
        · norm_num [X, Fin.rev]
        · simp [Fin.rev] at hi,
       fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi⟩
  have hQX : (IsQXFactorization A) Q X :=
    (isQXFactorization_def A Q X).mpr
      ⟨isPerplecticCols_one, (isXMatrix_def X).mpr ⟨hXC, hXD⟩, hXpos, rfl⟩
  have hXinv : X⁻¹ =
      Matrix.of ![![(2 / 3 : ℝ), -(1 / 3)], ![-(1 / 3), 2 / 3]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hX_max : X.maxNorm = 2 := by
    rw [← norm_vec_eq_maxNorm]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      rintro ⟨i, j⟩; rw [Real.norm_eq_abs]; fin_cases i <;> fin_cases j <;> norm_num [X]
    · have h0 := norm_le_pi_norm X.vec (0, 0)
      rw [Real.norm_eq_abs] at h0
      norm_num [X] at h0; exact h0
  have hQ_max : Q.maxNorm = 1 := by
    rw [← norm_vec_eq_maxNorm]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      rintro ⟨i, j⟩; rw [Real.norm_eq_abs]; fin_cases i <;> fin_cases j <;> simp [Q]
    · have h0 := norm_le_pi_norm Q.vec (0, 0)
      rw [Real.norm_eq_abs] at h0
      dsimp only [Q]; rw [norm_vec_eq_maxNorm]; simpa [Q] using h0
  have hinvProj_apply : ∀ (M : Matrix (DoubleConeIdx 2) (Fin 2 × Fin 2) ℝ) (r : DoubleConeIdx 2)
      (c : Fin 2 × Fin 2),
      (M * involutionProjMatrix (centroInvolution 2 2)) r c =
        (M r c + M r (centroInvolution 2 2 c)) / 2 := by
    intro M r c
    rw [Matrix.mul_apply]
    have hσ : ∀ k, (centroInvolution 2 2 k = c ↔ k = centroInvolution 2 2 c) := fun k ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [← h]; simp [centroInvolution_apply, Fin.rev_rev]
      · rw [h]; simp [centroInvolution_apply, Fin.rev_rev]
    simp only [involutionProjMatrix_apply, hσ, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hGX_entry : ∀ (r : DoubleConeIdx 2) (c : Fin 2 × Fin 2),
      qxGX Q X r c =
        ((Matrix.single c.2 c.1 (1 : ℝ) * X⁻¹ +
          X⁻¹ᵀ * (Matrix.single c.2 c.1 (1 : ℝ))ᵀ) * X) r.1.2 r.1.1 / 2 := by
    intro r c
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single c.2 c.1 (1 : ℝ)
    have hvec : (qxGX Q X *ᵥ E.vec) r = qxGX Q X r c := by
      rw [mulVec, dotProduct, Finset.sum_eq_single c]
      · change qxGX Q X r c * E c.2 c.1 = qxGX Q X r c; simp [E]
      · intro q _ hqc
        have hq : ¬ (c.2 = q.2 ∧ c.1 = q.1) := fun h ↦ hqc (Prod.ext h.2.symm h.1.symm)
        change qxGX Q X r q * E q.2 q.1 = 0; simp [E, hq]
      · intro hmem; exact absurd (Finset.mem_univ c) hmem
    rw [← hvec, qxGX_mulVec_vec, xvec_apply]
    have hupx : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, upx M = (2 : ℝ)⁻¹ • M := by
      intro M; ext i j
      fin_cases i <;> fin_cases j <;> simp [upx_apply, coneDepth_def]
    simp only [Q, transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hupx, Matrix.smul_mul]
    change (2 : ℝ)⁻¹ * _ = _
    ring
  have hA_eq : A = X := by dsimp [A, Q]; rw [Matrix.one_mul]
  have hmX : qxMixedCondX A = 1 := by
    rw [qxMixedCondX_eq (by omega) hQX, hX_max, hA_eq]
    have hvec_eq : ‖(qxGX Q X * involutionProjMatrix (centroInvolution 2 2)).entryAbs *ᵥ
        X.entryAbs.vec‖ = 2 := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        rintro ⟨⟨r1, r2⟩, hr⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          rw [mulVec, dotProduct]
          exact Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _))]
        rw [mulVec, dotProduct, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, entryAbs_apply, hinvProj_apply, hGX_entry,
          centroInvolution_apply, Fin.rev]
        rw [hXinv]
        fin_cases r1 <;> fin_cases r2 <;>
          (simp only [X, Matrix.mul_apply, Matrix.add_apply, transpose_apply,
            Matrix.single_apply, Matrix.of_apply, Fin.sum_univ_two]; norm_num)
      · have h0 := norm_le_pi_norm
          ((qxGX Q X * involutionProjMatrix (centroInvolution 2 2)).entryAbs *ᵥ X.entryAbs.vec)
          ⟨(0, 0), le_rfl⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          rw [mulVec, dotProduct]
          exact Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _))] at h0
        rw [mulVec, dotProduct, Fintype.sum_prod_type] at h0
        simp only [Fin.sum_univ_two, entryAbs_apply, hinvProj_apply, hGX_entry,
          centroInvolution_apply, Fin.rev] at h0
        rw [hXinv] at h0
        simp only [Q, X, Matrix.mul_apply, Matrix.add_apply, transpose_apply,
          Matrix.single_apply, Matrix.of_apply, Fin.sum_univ_two] at h0
        norm_num at h0
        exact h0
    rw [hvec_eq]; norm_num
  have hunproj_mX : 1 < ‖(qxGX Q X).entryAbs *ᵥ A.entryAbs.vec‖ / X.maxNorm := by
    rw [hX_max, hA_eq]
    have h0 := norm_le_pi_norm ((qxGX Q X).entryAbs *ᵥ X.entryAbs.vec) ⟨(0, 0), le_rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      rw [mulVec, dotProduct]
      exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _))] at h0
    rw [mulVec, dotProduct, Fintype.sum_prod_type] at h0
    simp only [Fin.sum_univ_two, entryAbs_apply, hGX_entry] at h0
    rw [hXinv] at h0
    simp only [Q, X, Matrix.mul_apply, Matrix.add_apply, transpose_apply,
      Matrix.single_apply, Matrix.of_apply, Fin.sum_univ_two] at h0
    norm_num at h0
    linarith
  have hcX : qxCompCondX A = 1 := by
    rw [qxCompCondX_eq (by omega) hQX, hA_eq]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      rintro ⟨⟨r1, r2⟩, hr⟩
      rw [entrywiseDiv_apply, xvec_apply, entryAbs_apply, Real.norm_eq_abs]
      have hnn : 0 ≤ ((qxGX Q X * involutionProjMatrix (centroInvolution 2 2)).entryAbs *ᵥ
          X.entryAbs.vec) ⟨(r1, r2), hr⟩ := by
        rw [mulVec, dotProduct]
        exact Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _)
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, entryAbs_apply, hinvProj_apply, hGX_entry,
        centroInvolution_apply, Fin.rev]
      rw [hXinv]
      fin_cases r1 <;> fin_cases r2 <;>
        (simp only [X, Matrix.mul_apply, Matrix.add_apply, transpose_apply,
          Matrix.single_apply, Matrix.of_apply, Fin.sum_univ_two]; norm_num)
    · have h0 := norm_le_pi_norm
        (entrywiseDiv
          ((qxGX Q X * involutionProjMatrix (centroInvolution 2 2)).entryAbs *ᵥ X.entryAbs.vec)
          (xvec X.entryAbs))
        ⟨(0, 0), le_rfl⟩
      rw [entrywiseDiv_apply, xvec_apply, entryAbs_apply, Real.norm_eq_abs, mulVec, dotProduct,
        Fintype.sum_prod_type] at h0
      simp only [Fin.sum_univ_two, entryAbs_apply, hinvProj_apply, hGX_entry,
        centroInvolution_apply, Fin.rev] at h0
      rw [hXinv] at h0
      simp only [Q, X, Matrix.mul_apply, Matrix.add_apply, transpose_apply,
        Matrix.single_apply, Matrix.of_apply, Fin.sum_univ_two] at h0
      norm_num at h0
      exact h0
  have hunproj_cX : 1 < ‖entrywiseDiv ((qxGX Q X).entryAbs *ᵥ A.entryAbs.vec)
      (xvec X.entryAbs)‖ := by
    rw [hA_eq]
    have h0 := norm_le_pi_norm
      (entrywiseDiv ((qxGX Q X).entryAbs *ᵥ X.entryAbs.vec) (xvec X.entryAbs))
      ⟨(1, 0), by simp [coneDepth_def]⟩
    rw [entrywiseDiv_apply, xvec_apply, entryAbs_apply, Real.norm_eq_abs, mulVec, dotProduct,
      Fintype.sum_prod_type] at h0
    simp only [Fin.sum_univ_two, entryAbs_apply, hGX_entry] at h0
    rw [hXinv] at h0
    simp only [Q, X, Matrix.mul_apply, Matrix.add_apply, transpose_apply,
      Matrix.single_apply, Matrix.of_apply, Fin.sum_univ_two] at h0
    norm_num at h0
    linarith
  have hGQ_entry : ∀ r c : Fin 2 × Fin 2,
      qxGQ Q X r c =
        (Matrix.single c.2 c.1 (1 : ℝ) * X⁻¹) r.2 r.1 -
          (Matrix.single c.2 c.1 (1 : ℝ) * X⁻¹ +
            X⁻¹ᵀ * (Matrix.single c.2 c.1 (1 : ℝ))ᵀ) r.2 r.1 / 2 := by
    intro r c
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single c.2 c.1 (1 : ℝ)
    have hvec : (qxGQ Q X *ᵥ E.vec) r = qxGQ Q X r c := by
      rw [mulVec, dotProduct, Finset.sum_eq_single c]
      · change qxGQ Q X r c * E c.2 c.1 = qxGQ Q X r c; simp [E]
      · intro q _ hqc
        have hq : ¬ (c.2 = q.2 ∧ c.1 = q.1) := fun h ↦ hqc (Prod.ext h.2.symm h.1.symm)
        change qxGQ Q X r q * E q.2 q.1 = 0; simp [E, hq]
      · intro hmem; exact absurd (Finset.mem_univ c) hmem
    rw [← hvec, qxGQ_mulVec_vec]
    have hupx : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, upx M = (2 : ℝ)⁻¹ • M := by
      intro M; ext i j
      fin_cases i <;> fin_cases j <;> simp [upx_apply, coneDepth_def]
    simp only [Q, transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hupx]
    simp only [E, Matrix.vec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hinvProjQ_apply : ∀ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (r c : Fin 2 × Fin 2),
      (M * involutionProjMatrix (centroInvolution 2 2)) r c =
        (M r c + M r (centroInvolution 2 2 c)) / 2 := by
    intro M r c
    rw [Matrix.mul_apply]
    have hσ : ∀ k, (centroInvolution 2 2 k = c ↔ k = centroInvolution 2 2 c) := fun k ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [← h]; simp [centroInvolution_apply, Fin.rev_rev]
      · rw [h]; simp [centroInvolution_apply, Fin.rev_rev]
    simp only [involutionProjMatrix_apply, hσ, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hmQ : qxMixedCondQ A = 0 := by
    rw [qxMixedCondQ_eq (by omega) hQX, hQ_max, div_one, hA_eq]
    have hzero : (qxGQ Q X * involutionProjMatrix (centroInvolution 2 2)).entryAbs *ᵥ
        X.entryAbs.vec = 0 := by
      ext ⟨r1, r2⟩
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, entryAbs_apply, hinvProjQ_apply, hGQ_entry,
        centroInvolution_apply, Fin.rev, Pi.zero_apply]
      rw [hXinv]
      fin_cases r1 <;> fin_cases r2 <;>
        (simp only [X, Matrix.mul_apply, Matrix.add_apply, transpose_apply,
          Matrix.single_apply, Matrix.of_apply, Fin.sum_univ_two]; norm_num)
    rw [hzero, norm_zero]
  have hunproj_mQ : 0 < ‖(qxGQ Q X).entryAbs *ᵥ A.entryAbs.vec‖ / Q.maxNorm := by
    rw [hQ_max, div_one, hA_eq]
    have h0 := norm_le_pi_norm ((qxGQ Q X).entryAbs *ᵥ X.entryAbs.vec) (1, 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      rw [mulVec, dotProduct]
      exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _))] at h0
    rw [mulVec, dotProduct, Fintype.sum_prod_type] at h0
    simp only [Fin.sum_univ_two, entryAbs_apply, hGQ_entry] at h0
    rw [hXinv] at h0
    simp only [Q, X, Matrix.mul_apply, Matrix.add_apply, transpose_apply,
      Matrix.single_apply, Matrix.of_apply, Fin.sum_univ_two] at h0
    norm_num at h0
    linarith
  exact ⟨hQX, hmX, hunproj_mX, hcX, hunproj_cX, hmQ, hunproj_mQ⟩

end SourceErrataCounterexamples

/-! ### 3. Section 4, Example 4.3: Ill-conditioned parametric `(5, 4)` family -/

section Example43

/-- Perplectic-column factor `Q : Matrix (Fin 5) (Fin 4) ℝ` for the parametric `(5, 4)` family of
Section 4, Example 4.3 (`Table 5`), constructed via Weaver blocks (`halfUp 5 = 3`, `halfUp 4 = 2`,
`halfDown 5 = 2`, `halfDown 4 = 2`). -/
noncomputable def ex43FactorQ : Matrix (Fin 5) (Fin 4) ℝ :=
  fromWeaverBlocks
    (Matrix.of fun (i : Fin (halfUp 5)) (j : Fin (halfUp 4)) ↦
      if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)
    (Matrix.of fun (i : Fin (halfDown 5)) (j : Fin (halfDown 4)) ↦
      if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)

/-- Definitional expansion of `ex43FactorQ`. -/
theorem ex43FactorQ_def :
    ex43FactorQ =
      fromWeaverBlocks
        (Matrix.of fun (i : Fin (halfUp 5)) (j : Fin (halfUp 4)) ↦
          if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)
        (Matrix.of fun (i : Fin (halfDown 5)) (j : Fin (halfDown 4)) ↦
          if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) := by
  rfl

/-- Diagonal `X`-type factor `X(e) = diag(10^e, 10^(-e), 10^(-e), 10^e)` for Example 4.3
(`e : ℝ`). -/
noncomputable def ex43FactorX (e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![(10 : ℝ) ^ e, (10 : ℝ) ^ (-e), (10 : ℝ) ^ (-e), (10 : ℝ) ^ e]

/-- Definitional expansion of `ex43FactorX`. -/
theorem ex43FactorX_def (e : ℝ) :
    ex43FactorX e =
      diagonal ![(10 : ℝ) ^ e, (10 : ℝ) ^ (-e), (10 : ℝ) ^ (-e), (10 : ℝ) ^ e] := by
  rfl

/-- Parametric `(5, 4)` centrosymmetric matrix `A(e) = ex43FactorQ * ex43FactorX e` illustrating
Example 4.3 (`Table 5`), whose `2`-norm condition number grows as `10^(2e)` while `m_X` remains
bounded. -/
noncomputable def ex43Matrix (e : ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  ex43FactorQ * ex43FactorX e

/-- Definitional expansion of `ex43Matrix`. -/
theorem ex43Matrix_def (e : ℝ) : ex43Matrix e = ex43FactorQ * ex43FactorX e := by
  rfl

private lemma isPerplecticCols_ex43FactorQ : IsPerplecticCols ex43FactorQ := by
  rw [ex43FactorQ_def, isPerplecticCols_iff_centrosymmetric_and_orthogonalCols]
  refine ⟨isCentrosymmetric_fromWeaverBlocks _ _, ?_⟩
  rw [fromWeaverBlocks_transpose, fromWeaverBlocks_mul, ← fromWeaverBlocks_one]
  congr 1
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    rw [halfUp_def] at hi hj
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ (if k = iv then (1 : ℝ) else 0) * (if k = jv then (1 : ℝ) else 0)), halfUp_def]
    interval_cases iv <;> interval_cases jv <;> simp
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    rw [halfDown_def] at hi hj
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ (if k = iv then (1 : ℝ) else 0) * (if k = jv then (1 : ℝ) else 0)), halfDown_def]
    interval_cases iv <;> interval_cases jv <;> simp

private lemma isXMatrix_ex43FactorX (e : ℝ) : IsXMatrix (ex43FactorX e) := by
  rw [ex43FactorX_def, isXMatrix_diagonal_iff]
  intro i; fin_cases i <;> simp [Fin.rev]

private lemma hasPosConeDiag_ex43FactorX (e : ℝ) : HasPosConeDiag (ex43FactorX e) := by
  rw [ex43FactorX_def, hasPosConeDiag_def]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> simp [Fin.rev] at hi <;> simp [Fin.rev, Real.rpow_pos_of_pos]
  · fin_cases i <;> simp [Fin.rev] at hi

/-- **Section 4, Example 4.3 (`IsQXFactorization` & full column rank)**: for every `e : ℝ`,
`ex43Matrix e` is centrosymmetric, has strict thin `QX` factorization
`(ex43FactorQ, ex43FactorX e)`, and has full column rank `4`. -/
theorem isQXFactorization_ex43Matrix (e : ℝ) :
    IsCentrosymmetric (ex43Matrix e) ∧
      (IsQXFactorization (ex43Matrix e)) ex43FactorQ (ex43FactorX e) ∧
      (ex43Matrix e).rank = 4 := by
  have hQX : (IsQXFactorization (ex43Matrix e)) ex43FactorQ (ex43FactorX e) :=
    (isQXFactorization_def _ _ _).mpr
      ⟨isPerplecticCols_ex43FactorQ, isXMatrix_ex43FactorX e,
       hasPosConeDiag_ex43FactorX e, ex43Matrix_def e⟩
  exact ⟨hQX.isCentrosymmetric, hQX, hQX.rank_eq⟩

private lemma ex43FactorX_inv (e : ℝ) :
    (ex43FactorX e)⁻¹ =
      diagonal ![(10 : ℝ) ^ (-e), (10 : ℝ) ^ e, (10 : ℝ) ^ e, (10 : ℝ) ^ (-e)] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [ex43FactorX_def, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]

/-- **Section 4, Example 4.3 (`κ_2(A(e)) = 10^(2e)` for `e ≥ 0`)**: the `2`-norm condition number
of `ex43Matrix e` grows exponentially with `e`. -/
theorem kappa2_ex43Matrix {e : ℝ} (he : 0 ≤ e) :
    kappa2 (ex43Matrix e) = (10 : ℝ) ^ (2 * e) := by
  obtain ⟨_, hQX, _⟩ := isQXFactorization_ex43Matrix e
  have h_le : (10 : ℝ) ^ (-e) ≤ (10 : ℝ) ^ e :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpos1 : 0 < (10 : ℝ) ^ e := Real.rpow_pos_of_pos (by norm_num) e
  have hpos2 : 0 < (10 : ℝ) ^ (-e) := Real.rpow_pos_of_pos (by norm_num) (-e)
  have hspecX : spectralNorm (ex43FactorX e) = (10 : ℝ) ^ e := by
    rw [ex43FactorX_def, spectralNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg hpos1.le).mpr fun i ↦ ?_
      fin_cases i <;> simp [abs_of_pos hpos1, abs_of_pos hpos2, h_le]
    · simpa [abs_of_pos hpos1] using
        norm_le_pi_norm ![(10 : ℝ) ^ e, (10 : ℝ) ^ (-e), (10 : ℝ) ^ (-e), (10 : ℝ) ^ e] 0
  have hspecXinv : spectralNorm (ex43FactorX e)⁻¹ = (10 : ℝ) ^ e := by
    rw [ex43FactorX_inv, spectralNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg hpos1.le).mpr fun i ↦ ?_
      fin_cases i <;> simp [abs_of_pos hpos1, abs_of_pos hpos2, h_le]
    · simpa [abs_of_pos hpos1] using
        norm_le_pi_norm ![(10 : ℝ) ^ (-e), (10 : ℝ) ^ e, (10 : ℝ) ^ e, (10 : ℝ) ^ (-e)] 1
  rw [hQX.kappa2_eq, l2CondNumber_def, ← spectralNorm_eq_l2_opNorm, ← spectralNorm_eq_l2_opNorm,
    hspecX, hspecXinv, ← Real.rpow_add (by norm_num : (0 : ℝ) < 10), two_mul]

/-- As `e → ∞`, `kappa2 (ex43Matrix e) → ∞`. -/
theorem tendsto_kappa2_ex43Matrix :
    Tendsto (fun e : ℝ ↦ kappa2 (ex43Matrix e)) atTop atTop := by
  have h_ev : (fun e : ℝ ↦ (10 : ℝ) ^ (2 * e)) =ᶠ[atTop]
      fun e : ℝ ↦ kappa2 (ex43Matrix e) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with e he
    exact (kappa2_ex43Matrix he).symm
  refine Tendsto.congr' h_ev ?_
  have h_rpow : (fun e : ℝ ↦ (10 : ℝ) ^ (2 * e)) =
      fun e : ℝ ↦ Real.exp (Real.log 10 * (2 * e)) := by
    ext e
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), mul_comm]
  rw [h_rpow]
  have hlog_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  exact Real.tendsto_exp_atTop.comp
    (Filter.Tendsto.const_mul_atTop hlog_pos
      (Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_id))

/-- **Section 4, Example 4.3 (`m_X` remains uniformly bounded as `e → ∞`)**: for all `e ≥ 0`,
`qxMixedCondX (ex43Matrix e) ≤ 10`, demonstrating that the mixed condition number of `X` is
insensitive to the severe ill-conditioning `κ_2(A(e)) = 10^(2e) → ∞`. -/
theorem qxMixedCondX_ex43Matrix_le {e : ℝ} (he : 0 ≤ e) :
    qxMixedCondX (ex43Matrix e) ≤ 10 := by
  obtain ⟨_, hQX, _⟩ := isQXFactorization_ex43Matrix e
  refine (qxMixedCondX_le_upper (by omega) hQX).trans ?_
  rw [qxMixedCondXUpper_def]
  have h_le : (10 : ℝ) ^ (-e) ≤ (10 : ℝ) ^ e :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpos1 : 0 < (10 : ℝ) ^ e := Real.rpow_pos_of_pos (by norm_num) e
  have hpos2 : 0 < (10 : ℝ) ^ (-e) := Real.rpow_pos_of_pos (by norm_num) (-e)
  have hX_max_ge : (10 : ℝ) ^ e ≤ (ex43FactorX e).maxNorm := by
    rw [← norm_vec_eq_maxNorm]
    simpa [ex43FactorX_def, abs_of_pos hpos1] using norm_le_pi_norm (ex43FactorX e).vec (0, 0)
  have hQ_entry_le : ∀ (i : Fin 5) (j : Fin 4), ex43FactorQ.entryAbs i j ≤ 1 := fun i j ↦ by
    rw [entryAbs_apply]
    exact (abs_apply_le_spectralNorm ex43FactorQ i j).trans
      isPerplecticCols_ex43FactorQ.spectralNorm_le_one
  let d : Fin 4 → ℝ := ![(10 : ℝ) ^ e, (10 : ℝ) ^ (-e), (10 : ℝ) ^ (-e), (10 : ℝ) ^ e]
  have hd_pos : ∀ j : Fin 4, 0 < d j := fun j ↦ by fin_cases j <;> simp [d, hpos1, hpos2]
  have hd_le : ∀ j : Fin 4, d j ≤ (10 : ℝ) ^ e := fun j ↦ by fin_cases j <;> simp [d, h_le]
  have hX_abs : (ex43FactorX e).entryAbs = diagonal d := by
    rw [ex43FactorX_def, entryAbs_diagonal]
    congr 1; ext j; exact abs_of_pos (hd_pos j)
  have hXinv_abs : (ex43FactorX e)⁻¹.entryAbs = diagonal fun j ↦ (d j)⁻¹ := by
    rw [ex43FactorX_inv, entryAbs_diagonal]
    congr 1; ext j
    fin_cases j <;> simp [d, abs_of_pos hpos1, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10)]
  have hA_entry_le : ∀ (i : Fin 5) (j : Fin 4), (ex43Matrix e).entryAbs i j ≤ d j := fun i j ↦ by
    rw [entryAbs_apply, ex43Matrix_def, ex43FactorX_def, Matrix.mul_diagonal, abs_mul,
      abs_of_pos (hd_pos j)]
    exact mul_le_of_le_one_left (hd_pos j).le
      (by simpa [entryAbs_apply] using hQ_entry_le i j)
  have hT1 : ∀ i j : Fin 4,
      ((ex43FactorX e)⁻¹ᵀ.entryAbs * (ex43Matrix e)ᵀ.entryAbs * ex43FactorQ.entryAbs) i j ≤
        5 * (10 : ℝ) ^ e * (d i)⁻¹ := by
    intro i j
    rw [entryAbs_transpose, entryAbs_transpose, hXinv_abs, diagonal_transpose,
      Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [transpose_apply]
    have hsum : ∑ r : Fin 5, (ex43Matrix e).entryAbs r i * ex43FactorQ.entryAbs r j ≤
        5 * (10 : ℝ) ^ e := by
      calc (∑ r : Fin 5, (ex43Matrix e).entryAbs r i * ex43FactorQ.entryAbs r j)
          ≤ ∑ _r : Fin 5, (10 : ℝ) ^ e * 1 :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul ((hA_entry_le r i).trans (hd_le i))
              (hQ_entry_le r j) (entryAbs_nonneg _ _ _) hpos1.le
        _ = 5 * (10 : ℝ) ^ e := by simp
    calc (d i)⁻¹ * ∑ r : Fin 5, (ex43Matrix e).entryAbs r i * ex43FactorQ.entryAbs r j
        ≤ (d i)⁻¹ * (5 * (10 : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (hd_pos i).le)
      _ = 5 * (10 : ℝ) ^ e * (d i)⁻¹ := by ring
  have hT2 : ∀ i j : Fin 4,
      (ex43FactorQᵀ.entryAbs * (ex43Matrix e).entryAbs * (ex43FactorX e)⁻¹.entryAbs) i j ≤ 5 := by
    intro i j
    rw [hXinv_abs, Matrix.mul_diagonal, Matrix.mul_apply]
    have hsum : ∑ r : Fin 5, ex43FactorQᵀ.entryAbs i r * (ex43Matrix e).entryAbs r j ≤ 5 * d j := by
      calc (∑ r : Fin 5, ex43FactorQᵀ.entryAbs i r * (ex43Matrix e).entryAbs r j)
          ≤ ∑ _r : Fin 5, 1 * d j :=
            Finset.sum_le_sum fun r _ ↦
              mul_le_mul (by simpa [entryAbs_apply] using hQ_entry_le r i)
                (hA_entry_le r j) (entryAbs_nonneg _ _ _) zero_le_one
        _ = 5 * d j := by simp
    calc (∑ r : Fin 5, ex43FactorQᵀ.entryAbs i r * (ex43Matrix e).entryAbs r j) * (d j)⁻¹
        ≤ (5 * d j) * (d j)⁻¹ := mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr (hd_pos j).le)
      _ = 5 := by field_simp [ne_of_gt (hd_pos j)]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    (ex43FactorX e)⁻¹ᵀ.entryAbs * (ex43Matrix e)ᵀ.entryAbs * ex43FactorQ.entryAbs +
      ex43FactorQᵀ.entryAbs * (ex43Matrix e).entryAbs * (ex43FactorX e)⁻¹.entryAbs
  have hM_nn : ∀ i j : Fin 4, 0 ≤ M i j := fun i j ↦ by
    dsimp [M]
    refine add_nonneg ?_ ?_
    · simp only [Matrix.mul_apply]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _))
        (entryAbs_nonneg _ _ _)
    · simp only [Matrix.mul_apply]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _))
        (entryAbs_nonneg _ _ _)
  have hM_bound : ∀ i j : Fin 4, (d i)⁻¹ * d j ≤ 1 → M i j * d j ≤ 10 * (10 : ℝ) ^ e := by
    intro i j hle_one
    dsimp [M]
    calc (((ex43FactorX e)⁻¹ᵀ.entryAbs * (ex43Matrix e)ᵀ.entryAbs * ex43FactorQ.entryAbs) i j +
            (ex43FactorQᵀ.entryAbs * (ex43Matrix e).entryAbs * (ex43FactorX e)⁻¹.entryAbs) i j) *
          d j
        ≤ (5 * (10 : ℝ) ^ e * (d i)⁻¹ + 5) * d j :=
          mul_le_mul_of_nonneg_right (add_le_add (hT1 i j) (hT2 i j)) (hd_pos j).le
      _ = 5 * (10 : ℝ) ^ e * ((d i)⁻¹ * d j) + 5 * d j := by ring
      _ ≤ 5 * (10 : ℝ) ^ e * 1 + 5 * (10 : ℝ) ^ e := by
          have := hd_le j; gcongr
      _ = 10 * (10 : ℝ) ^ e := by ring
  have hnum_entry : ∀ i j : Fin 4,
      |(qxPerturbMajorant (ex43Matrix e) ex43FactorQ (ex43FactorX e) *
        (ex43FactorX e).entryAbs) i j| ≤ 10 * (10 : ℝ) ^ e := by
    intro i j
    rw [qxPerturbMajorant_def, hX_abs, Matrix.mul_diagonal, abs_mul, abs_of_pos (hd_pos j),
      upx_apply]
    change |if coneDepth i < coneDepth j then M i j
      else if coneDepth i = coneDepth j then (2 : ℝ)⁻¹ * M i j else 0| * d j ≤ 10 * (10 : ℝ) ^ e
    split_ifs with hlt heq
    · have hle_one : (d i)⁻¹ * d j ≤ 1 := by
        fin_cases i <;> fin_cases j <;> simp [coneDepth_def, Fin.rev] at hlt <;>
          exact (mul_le_mul_of_nonneg_left h_le (inv_nonneg.mpr hpos1.le)).trans_eq
            (inv_mul_cancel₀ hpos1.ne')
      rw [abs_of_nonneg (hM_nn i j)]
      exact hM_bound i j hle_one
    · have hle_one : (d i)⁻¹ * d j ≤ 1 := by
        fin_cases i <;> fin_cases j <;> simp [coneDepth_def, Fin.rev] at heq <;>
          simp [d, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), abs_of_nonneg (hM_nn i j)]
      nlinarith [hM_bound i j hle_one, (hd_pos j).le]
    · rw [abs_zero, zero_mul]; exact mul_nonneg (by norm_num) hpos1.le
  have hmax_le :
      (qxPerturbMajorant (ex43Matrix e) ex43FactorQ (ex43FactorX e) *
        (ex43FactorX e).entryAbs).maxNorm ≤ 10 * (10 : ℝ) ^ e := by
    rw [← norm_vec_eq_maxNorm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨j, i⟩ ↦ ?_
    rw [Real.norm_eq_abs]
    exact hnum_entry i j
  calc (qxPerturbMajorant (ex43Matrix e) ex43FactorQ (ex43FactorX e) *
          (ex43FactorX e).entryAbs).maxNorm / (ex43FactorX e).maxNorm
      ≤ (10 * (10 : ℝ) ^ e) / (10 : ℝ) ^ e :=
        div_le_div₀ (by positivity) hmax_le hpos1 hX_max_ge
    _ = 10 := by field_simp [ne_of_gt hpos1]

end Example43

end Papers.arxiv_2502_04698
