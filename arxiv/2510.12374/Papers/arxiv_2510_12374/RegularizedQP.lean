module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zilong Cui and Ran Gu, "Heuristic Bundle Upper Bound Based Polyhedral Bundle Method for
Semidefinite Programming", arXiv:2510.12374 (v1), https://arxiv.org/abs/2510.12374.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

import Papers.arxiv_2510_12374.Complementarity
public import Papers.arxiv_2510_12374.Subproblem

/-!
# Regularized Polyhedral QP Dual ((2.14)–(2.15)), Algorithm 3.1, and Counterexamples

This module formalizes Section 2.5 ((2.14)–(2.15), `jcm_template.tex:297–312`) and Algorithm 3.1
(Section 3.1, `jcm_template.tex:384–396`) of `arXiv:2510.12374v1`, together with compiling `Fin 2`
counterexamples on strictly complementary, unique-primal-optimal, Slater-feasible SDPs documenting
the exact hypotheses required in (2.15) and the sign/constant shifts in (2.9), (2.10), and
line 287.

## Main declarations

- `Papers.arxiv_2510_12374.polyhedralDataMatrix`,
  `Papers.arxiv_2510_12374.regularizedMatrixQPObj`,
  `Papers.arxiv_2510_12374.dualRegularizedPolyhedralObj`,
  `Papers.arxiv_2510_12374.dualRegularizedPolyhedralConstraint`: matrix-form regularized QP
  ((2.14)) and its dual ((2.15)).
- `Papers.arxiv_2510_12374.isUnit_det_transpose_mul_iff_injective`,
  `Papers.arxiv_2510_12374.regularizedPolyhedralQP_weak_duality`,
  `Papers.arxiv_2510_12374.regularizedPolyhedralQP_strong_duality_of_fullColumnRank`,
  `Papers.arxiv_2510_12374.regularizedPolyhedralQP_strong_duality_of_inactive_simplex`: full
  column rank equivalence and weak/strong duality between the regularized QP ((2.14) over $u \ge 0$
  or on the simplex ball with inactive trace cap $\mathbf{1}^T u^\star < \rho$) and (2.15).
- `Papers.arxiv_2510_12374.exists_singular_BtB_of_duplicate_bundle`: strictly complementary,
  unique-primal-optimal, Slater-feasible `Fin 2` SDP counterexample with singular `Bᵀ * B`.
- `Papers.arxiv_2510_12374.regularizedPolyhedralQP_active_simplex_counterexample`: strictly
  complementary, unique-primal-optimal, Slater-feasible `Fin 2` SDP counterexample with full column
  rank `B` showing (2.15) fails when `1ᵀ u ≤ ρ` is active in (2.14).
- `Papers.arxiv_2510_12374.subproblem_literal_sign_shift_counterexample`: strictly complementary,
  unique-primal-optimal, Slater-feasible `Fin 2` SDP counterexample showing the literal unsigned /
  unshifted printed right-hand sides of (2.9), (2.10), and line 287 differ strictly from the
  proximal subproblem value.
- `Papers.arxiv_2510_12374.pvecMatrix`, `Papers.arxiv_2510_12374.alg2_a_eq_pvec_dot_C`,
  `Papers.arxiv_2510_12374.alg2_B_eq_Avec_mul_pvec`: algebraic correctness of Algorithm 3.1
  (`jcm_template.tex:384–396`).
- `Papers.arxiv_2510_12374.finTwo_subproblem_witness`: concrete nontrivial `Fin 2` witness
  validating $\mathcal{W}_3 \subset \mathcal{W}_4 \subset \mathcal{W}$, minorant property, and
  Algorithm 3.1.

## Source correspondence

- Section 2.5 (`jcm_template.tex:297–312`): `polyhedralDataMatrix`,
  `regularizedMatrixQPObj`, `dualRegularizedPolyhedralObj`, `dualRegularizedPolyhedralConstraint`,
  `regularizedPolyhedralQP_weak_duality`,
  `regularizedPolyhedralQP_strong_duality_of_fullColumnRank`,
  `regularizedPolyhedralQP_strong_duality_of_inactive_simplex`.
- Section 3.1 (Algorithm 3.1, `jcm_template.tex:384–396`): `pvecMatrix`,
  `pvecMatrix_col_eq_svec`, `alg2_a_eq_pvec_dot_C`, `alg2_B_eq_Avec_mul_pvec`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1–2) for the discrepancies in (2.9)/(2.10)/line 287 and
(2.15) witnessed by `subproblem_literal_sign_shift_counterexample`,
`exists_singular_BtB_of_duplicate_bundle`, and
`regularizedPolyhedralQP_active_simplex_counterexample`.
-/

public section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_12374

/-! ### 1. Regularized dual problem ((2.14)–(2.15)) -/

section DualSubproblem

variable {m n l : ℕ}

/-- Explicit `m × (l + 1)` matrix of `polyhedralDataOp A W P` with respect to canonical Euclidean
bases, used to write the normal matrix $B^T B$ in (2.15) (`jcm_template.tex:307–312`). -/
noncomputable def polyhedralDataMatrix
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (W : Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin (l + 1)) ℝ :=
  Matrix.of fun i j ↦ (polyhedralDataOp A W P (EuclideanSpace.single j (1 : ℝ))).ofLp i

/-- Dual formulation of the regularized subproblem ((2.15), `jcm_template.tex:307–312`) over
`z ∈ ℝ^m`: $\frac{1}{2 t} \|z - (y_k + t b)\|_2^2 +
\frac{\xi}{2 t^2} \|(B^T B)^{-1} B^T (z - (y_k + t b))\|_2^2$. -/
noncomputable def dualRegularizedPolyhedralObj {d : ℕ}
    (B : Matrix (Fin m) (Fin d) ℝ) (t ξ : ℝ)
    (y b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let r : Fin m → ℝ := (z - (y + t • b)).ofLp
  let w : Fin d → ℝ := (Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ r)
  (1 / (2 * t)) * ‖z - (y + t • b)‖ ^ 2 + (ξ / (2 * t ^ 2)) * ∑ j : Fin d, w j ^ 2

/-- Definitional formula for `Papers.arxiv_2510_12374.dualRegularizedPolyhedralObj`. -/
lemma dualRegularizedPolyhedralObj_def {d : ℕ}
    (B : Matrix (Fin m) (Fin d) ℝ) (t ξ : ℝ)
    (y b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin m)) :
    dualRegularizedPolyhedralObj B t ξ y b z =
      (1 / (2 * t)) * ‖z - (y + t • b)‖ ^ 2 +
        (ξ / (2 * t ^ 2)) *
          ∑ j : Fin d, (((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ (z - (y + t • b)).ofLp)) j) ^ 2 := by rfl

/-- Constraint residual of (2.15) (`jcm_template.tex:310`):
$B^T z + \frac{\xi}{t} (B^T B)^{-1} B^T (z - (y_k + t b)) - a$. -/
noncomputable def dualRegularizedPolyhedralConstraint {d : ℕ}
    (B : Matrix (Fin m) (Fin d) ℝ) (a : Fin d → ℝ) (t ξ : ℝ)
    (y b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin m)) : Fin d → ℝ :=
  Bᵀ *ᵥ z.ofLp + (ξ / t) • ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ (z - (y + t • b)).ofLp)) - a

/-- Definitional formula for `Papers.arxiv_2510_12374.dualRegularizedPolyhedralConstraint`. -/
lemma dualRegularizedPolyhedralConstraint_def {d : ℕ}
    (B : Matrix (Fin m) (Fin d) ℝ) (a : Fin d → ℝ) (t ξ : ℝ)
    (y b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin m)) :
    dualRegularizedPolyhedralConstraint B a t ξ y b z =
      Bᵀ *ᵥ z.ofLp + (ξ / t) • ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ (z - (y + t • b)).ofLp)) - a := by rfl

/-- When $B \in \mathbb{R}^{m \times d}$ has full column rank (`IsUnit (Bᵀ * B).det`), for any
primal-dual pair `(u, z)` related by `z = y + t (b - B u)` with `t ≠ 0`, the dual constraint
residual simplifies to the negated primal gradient of (2.14) (`jcm_template.tex:300–305`). -/
theorem dualRegularized_constraint_at_candidate {d : ℕ}
    {B : Matrix (Fin m) (Fin d) ℝ} (hB_unit : IsUnit (Bᵀ * B).det)
    (a : Fin d → ℝ) {t ξ : ℝ} (ht : t ≠ 0)
    (y b : EuclideanSpace ℝ (Fin m)) (u : Fin d → ℝ) :
    let z : EuclideanSpace ℝ (Fin m) := y + t • (b - WithLp.toLp 2 (B *ᵥ u))
    dualRegularizedPolyhedralConstraint B a t ξ y b z =
      -(t • ((Bᵀ * B) *ᵥ u) + ξ • u + (a - Bᵀ *ᵥ (y + t • b).ofLp)) := by
  dsimp only [dualRegularizedPolyhedralConstraint]
  have hlinv : (Bᵀ * B)⁻¹ * (Bᵀ * B) = 1 := Matrix.nonsing_inv_mul _ hB_unit
  have hr : (y + t • (b - WithLp.toLp 2 (B *ᵥ u)) - (y + t • b)).ofLp = (-t) • (B *ᵥ u) := by
    ext i
    simp [sub_eq_add_neg]
    ring
  have hmul : (Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ ((-t) • (B *ᵥ u))) = (-t) • u := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hlinv, Matrix.one_mulVec]
  rw [hr, hmul]
  ext j
  have hBz : (Bᵀ *ᵥ (y + t • (b - WithLp.toLp 2 (B *ᵥ u))).ofLp) j =
      (Bᵀ *ᵥ (y + t • b).ofLp) j - t * ((Bᵀ * B) *ᵥ u) j := by
    have hsplit : (y + t • (b - WithLp.toLp 2 (B *ᵥ u))).ofLp =
        (y + t • b).ofLp - t • (B *ᵥ u) := by
      ext i; simp; ring
    rw [hsplit, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    simp
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hBz]
  field_simp [ht]
  ring

/-- Matrix-form regularized QP objective ((2.14), `jcm_template.tex:300–305`):
$\frac{1}{2} u^T (t B^T B + \xi I) u + (a - B^T (y + t b))^T u$. -/
noncomputable def regularizedMatrixQPObj {d : ℕ}
    (B : Matrix (Fin m) (Fin d) ℝ) (a : Fin d → ℝ) (t ξ : ℝ)
    (y b : EuclideanSpace ℝ (Fin m)) (u : Fin d → ℝ) : ℝ :=
  (t / 2) * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) + (ξ / 2) * (u ⬝ᵥ u) +
    (a - Bᵀ *ᵥ (y + t • b).ofLp) ⬝ᵥ u

/-- Definitional formula for `Papers.arxiv_2510_12374.regularizedMatrixQPObj`. -/
lemma regularizedMatrixQPObj_def {d : ℕ}
    (B : Matrix (Fin m) (Fin d) ℝ) (a : Fin d → ℝ) (t ξ : ℝ)
    (y b : EuclideanSpace ℝ (Fin m)) (u : Fin d → ℝ) :
    regularizedMatrixQPObj B a t ξ y b u =
      (t / 2) * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) + (ξ / 2) * (u ⬝ᵥ u) +
        (a - Bᵀ *ᵥ (y + t • b).ofLp) ⬝ᵥ u := by rfl

/-- `polyhedralDataMatrix A W P` represents `polyhedralDataOp A W P` in standard coordinates. -/
lemma polyhedralDataMatrix_mulVec
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (W : Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin (l + 1))) :
    polyhedralDataMatrix A W P *ᵥ u.ofLp = (polyhedralDataOp A W P u).ofLp := by
  ext i
  have hu : u = ∑ j : Fin (l + 1), u.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hu, map_sum]
  simp only [Matrix.mulVec, dotProduct, polyhedralDataMatrix, Matrix.of_apply, WithLp.ofLp_sum,
    Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Coordinate agreement between `polyhedralQPObj` and `regularizedMatrixQPObj`. -/
lemma polyhedralQPObj_eq_regularizedMatrixQPObj
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C W : Matrix.SymmFrobenius (Fin n))
    (P : Fin l → EuclideanSpace ℝ (Fin n)) (t ξ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin (l + 1))) :
    polyhedralQPObj A b C W P t ξ y u =
      regularizedMatrixQPObj (polyhedralDataMatrix A W P) (polyhedralDataVec C W P).ofLp
        t ξ y b u.ofLp := by
  rw [polyhedralQPObj_def, regularizedMatrixQPObj_def, polyhedralDataMatrix_mulVec]
  have hnorm_Bu : ‖polyhedralDataOp A W P u‖ ^ 2 =
      (polyhedralDataOp A W P u).ofLp ⬝ᵥ (polyhedralDataOp A W P u).ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq, Real.norm_eq_abs]
  have hnorm_u : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq, Real.norm_eq_abs]
  have ha_dot : ⟪polyhedralDataVec C W P, u⟫_ℝ = (polyhedralDataVec C W P).ofLp ⬝ᵥ u.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hB_dot : ⟪polyhedralDataOp A W P u, y + t • b⟫_ℝ =
      ((polyhedralDataMatrix A W P)ᵀ *ᵥ (y + t • b).ofLp) ⬝ᵥ u.ofLp := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, polyhedralDataMatrix_mulVec]
    simp [PiLp.inner_apply, dotProduct]
  rw [hnorm_Bu, hnorm_u, ha_dot, hB_dot, sub_dotProduct]

/-- Full column rank equivalence: `Bᵀ * B` is invertible (`IsUnit (Bᵀ * B).det`) if and only if
`B.mulVec` is injective. -/
theorem isUnit_det_transpose_mul_iff_injective {d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    IsUnit (Bᵀ * B).det ↔ Function.Injective B.mulVec := by
  have hker : Function.Injective (Bᵀ * B).mulVec ↔ Function.Injective B.mulVec := by
    constructor
    · intro h u v huv
      exact h (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv])
    · intro h u v huv
      have hsub : (Bᵀ * B) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      have hdot : (B *ᵥ (u - v)) ⬝ᵥ (B *ᵥ (u - v)) = 0 := by
        calc (B *ᵥ (u - v)) ⬝ᵥ (B *ᵥ (u - v))
            = (u - v) ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ (u - v))) := by
                rw [dotProduct_comm (u - v), Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
          _ = (u - v) ⬝ᵥ ((Bᵀ * B) *ᵥ (u - v)) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hsub, dotProduct_zero]
      have hBuv : B *ᵥ (u - v) = 0 := by
        ext i
        have hsq : ∑ k : Fin m, (B *ᵥ (u - v)) k ^ 2 = 0 := by
          simpa [dotProduct, sq] using hdot
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsq i
          (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp h0
      have hzero : u - v = 0 := h (by simpa [Matrix.mulVec_zero] using hBuv)
      exact sub_eq_zero.mp hzero
  rw [← hker]
  constructor
  · intro hunit u v huv
    have hlinv : (Bᵀ * B)⁻¹ * (Bᵀ * B) = 1 := Matrix.nonsing_inv_mul _ hunit
    calc u = ((Bᵀ * B)⁻¹ * (Bᵀ * B)) *ᵥ u := by rw [hlinv, Matrix.one_mulVec]
      _ = (Bᵀ * B)⁻¹ *ᵥ ((Bᵀ * B) *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Bᵀ * B)⁻¹ *ᵥ ((Bᵀ * B) *ᵥ v) := by rw [huv]
      _ = ((Bᵀ * B)⁻¹ * (Bᵀ * B)) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = v := by rw [hlinv, Matrix.one_mulVec]
  · intro hinj
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv0, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hv0 (hinj (by simpa [Matrix.mulVec_zero] using hv_mul))

/-- Weak duality between the regularized QP ((2.14) over `u ≥ 0`) and its dual ((2.15))
for any `0 < t`, `0 ≤ ξ`. -/
theorem regularizedPolyhedralQP_weak_duality {d : ℕ}
    (B : Matrix (Fin m) (Fin d) ℝ)
    (a : Fin d → ℝ) {t ξ : ℝ} (ht : 0 < t) (hξ : 0 ≤ ξ)
    (y b : EuclideanSpace ℝ (Fin m))
    {u : Fin d → ℝ} (hu : ∀ j, 0 ≤ u j)
    {z : EuclideanSpace ℝ (Fin m)}
    (hz : ∀ j, dualRegularizedPolyhedralConstraint B a t ξ y b z j ≤ 0) :
    0 ≤ regularizedMatrixQPObj B a t ξ y b u + dualRegularizedPolyhedralObj B t ξ y b z := by
  let r : Fin m → ℝ := (z - (y + t • b)).ofLp
  let w : Fin d → ℝ := (Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ r)
  have hconstr : (Bᵀ *ᵥ r + (ξ / t) • w) ⬝ᵥ u ≤ (a - Bᵀ *ᵥ (y + t • b).ofLp) ⬝ᵥ u := by
    have hsub_nonneg : ∀ j, 0 ≤ -dualRegularizedPolyhedralConstraint B a t ξ y b z j :=
      fun j ↦ neg_nonneg.mpr (hz j)
    have hdot_nn : 0 ≤ (-dualRegularizedPolyhedralConstraint B a t ξ y b z) ⬝ᵥ u :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hsub_nonneg j) (hu j)
    have hsplit : -dualRegularizedPolyhedralConstraint B a t ξ y b z =
        (a - Bᵀ *ᵥ (y + t • b).ofLp) - (Bᵀ *ᵥ r + (ξ / t) • w) := by
      have hz_eq : z.ofLp = (y + t • b).ofLp + r := by
        ext i; simp [r]
      ext j
      simp only [dualRegularizedPolyhedralConstraint, r, w, hz_eq, Matrix.mulVec_add,
        Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit, sub_dotProduct] at hdot_nn
    linarith
  have hBr : (Bᵀ *ᵥ r) ⬝ᵥ u = r ⬝ᵥ (B *ᵥ u) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have hnorm_r : ‖z - (y + t • b)‖ ^ 2 = r ⬝ᵥ r := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [r, dotProduct, sq, Real.norm_eq_abs]
  have hsum_w : ∑ j : Fin d, w j ^ 2 = w ⬝ᵥ w := by simp [dotProduct, sq]
  have hsq1 : 0 ≤ (1 / (2 * t)) * ((t • (B *ᵥ u) + r) ⬝ᵥ (t • (B *ᵥ u) + r)) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact mul_self_nonneg _
  have hsq2 : 0 ≤ (ξ / 2) * ((u + (1 / t) • w) ⬝ᵥ (u + (1 / t) • w)) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_self_nonneg _
  have hexp1 : (1 / (2 * t)) * ((t • (B *ᵥ u) + r) ⬝ᵥ (t • (B *ᵥ u) + r)) =
      (t / 2) * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) + r ⬝ᵥ (B *ᵥ u) + (1 / (2 * t)) * (r ⬝ᵥ r) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (B *ᵥ u) r]
    field_simp [ht.ne']; ring
  have hexp2 : (ξ / 2) * ((u + (1 / t) • w) ⬝ᵥ (u + (1 / t) • w)) =
      (ξ / 2) * (u ⬝ᵥ u) + (ξ / t) * (w ⬝ᵥ u) + (ξ / (2 * t ^ 2)) * (w ⬝ᵥ w) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm u w]
    field_simp [ht.ne']; ring
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hBr] at hconstr
  rw [regularizedMatrixQPObj_def, dualRegularizedPolyhedralObj]
  dsimp only
  rw [hnorm_r, hsum_w]
  linarith

/-- **Strong duality of the regularized polyhedral QP ((2.14) ↔ (2.15)) under full column
rank of `B` and orthant minimization `u ≥ 0`**: if `B.mulVec` is injective (equivalently
`Bᵀ * B` is invertible), `0 < t`, `0 ≤ ξ`, and `uStar ≥ 0` minimizes the regularized QP over
`{u | ∀ j, 0 ≤ u j}` (matching (2.14) whenever the simplex cap `1ᵀ u ≤ ρ` is inactive), then
`zStar = y + t • (b - B uStar)` is feasible for (2.15), minimizes
`dualRegularizedPolyhedralObj B t ξ y b` over all (2.15)-feasible points, and achieves exact
zero duality gap `dualRegularizedPolyhedralObj ... zStar = -regularizedMatrixQPObj ... uStar`. -/
theorem regularizedPolyhedralQP_strong_duality_of_fullColumnRank {d : ℕ}
    {B : Matrix (Fin m) (Fin d) ℝ} (hB : Function.Injective B.mulVec)
    (a : Fin d → ℝ) {t ξ : ℝ} (ht : 0 < t) (hξ : 0 ≤ ξ)
    (y b : EuclideanSpace ℝ (Fin m))
    {uStar : Fin d → ℝ} (huStar : ∀ j, 0 ≤ uStar j)
    (hmin : ∀ u : Fin d → ℝ, (∀ j, 0 ≤ u j) →
      regularizedMatrixQPObj B a t ξ y b uStar ≤ regularizedMatrixQPObj B a t ξ y b u) :
    let zStar : EuclideanSpace ℝ (Fin m) := y + t • (b - WithLp.toLp 2 (B *ᵥ uStar))
    (∀ j, dualRegularizedPolyhedralConstraint B a t ξ y b zStar j ≤ 0) ∧
    (∀ z : EuclideanSpace ℝ (Fin m),
      (∀ j, dualRegularizedPolyhedralConstraint B a t ξ y b z j ≤ 0) →
      dualRegularizedPolyhedralObj B t ξ y b zStar ≤ dualRegularizedPolyhedralObj B t ξ y b z) ∧
    (dualRegularizedPolyhedralObj B t ξ y b zStar = -regularizedMatrixQPObj B a t ξ y b uStar) := by
  intro zStar
  have hB_unit : IsUnit (Bᵀ * B).det := (isUnit_det_transpose_mul_iff_injective B).mpr hB
  let grad : Fin d → ℝ := t • ((Bᵀ * B) *ᵥ uStar) + ξ • uStar + (a - Bᵀ *ᵥ (y + t • b).ofLp)
  have hvar : ∀ u : Fin d → ℝ, (∀ j, 0 ≤ u j) → 0 ≤ grad ⬝ᵥ (u - uStar) := by
    intro u hu
    have hstep : ∀ s : ℝ, 0 < s → s ≤ 1 →
        0 ≤ grad ⬝ᵥ (u - uStar) +
          s * ((t / 2) * ((B *ᵥ (u - uStar)) ⬝ᵥ (B *ᵥ (u - uStar))) +
            (ξ / 2) * ((u - uStar) ⬝ᵥ (u - uStar))) := by
      intro s hs0 hs1
      let us : Fin d → ℝ := uStar + s • (u - uStar)
      have hus : ∀ j, 0 ≤ us j := fun j ↦ by
        simp only [us, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        nlinarith [huStar j, hu j]
      have hle := hmin us hus
      have hexp : regularizedMatrixQPObj B a t ξ y b us -
          regularizedMatrixQPObj B a t ξ y b uStar =
          s * (grad ⬝ᵥ (u - uStar)) +
          s ^ 2 * ((t / 2) * ((B *ᵥ (u - uStar)) ⬝ᵥ (B *ᵥ (u - uStar))) +
            (ξ / 2) * ((u - uStar) ⬝ᵥ (u - uStar))) := by
        have hBu : B *ᵥ us = B *ᵥ uStar + s • (B *ᵥ (u - uStar)) := by
          simp only [us, Matrix.mulVec_add, Matrix.mulVec_smul]
        have hBtB : ((Bᵀ * B) *ᵥ uStar) ⬝ᵥ (u - uStar) = (B *ᵥ uStar) ⬝ᵥ (B *ᵥ (u - uStar)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        rw [regularizedMatrixQPObj_def, regularizedMatrixQPObj_def, hBu]
        simp only [us, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, grad, hBtB, dotProduct_comm (B *ᵥ (u - uStar)) (B *ᵥ uStar),
          dotProduct_comm (u - uStar) uStar]
        ring
      have hdiv : 0 ≤ (regularizedMatrixQPObj B a t ξ y b us -
          regularizedMatrixQPObj B a t ξ y b uStar) / s := div_nonneg (by linarith) hs0.le
      rw [hexp] at hdiv
      have hsimp : (s * (grad ⬝ᵥ (u - uStar)) +
          s ^ 2 * ((t / 2) * ((B *ᵥ (u - uStar)) ⬝ᵥ (B *ᵥ (u - uStar))) +
            (ξ / 2) * ((u - uStar) ⬝ᵥ (u - uStar)))) / s =
          grad ⬝ᵥ (u - uStar) +
            s * ((t / 2) * ((B *ᵥ (u - uStar)) ⬝ᵥ (B *ᵥ (u - uStar))) +
              (ξ / 2) * ((u - uStar) ⬝ᵥ (u - uStar))) := by
        field_simp [hs0.ne']
      rwa [hsimp] at hdiv
    let Q : ℝ := (t / 2) * ((B *ᵥ (u - uStar)) ⬝ᵥ (B *ᵥ (u - uStar))) +
      (ξ / 2) * ((u - uStar) ⬝ᵥ (u - uStar))
    have hQ : 0 ≤ Q := by
      have h1 : 0 ≤ (B *ᵥ (u - uStar)) ⬝ᵥ (B *ᵥ (u - uStar)) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have h2 : 0 ≤ (u - uStar) ⬝ᵥ (u - uStar) :=
        Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
      dsimp only [Q]; positivity
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let s := min 1 (ε / (Q + 1))
    have hs0 : 0 < s := lt_min zero_lt_one (div_pos hε (by linarith))
    have hs1 : s ≤ 1 := min_le_left _ _
    have hs2 : s ≤ ε / (Q + 1) := min_le_right _ _
    have hb : s * Q ≤ ε := by
      have h1 : s * (Q + 1) ≤ ε := (le_div_iff₀ (by linarith)).mp hs2
      have h2 : s * Q ≤ s * (Q + 1) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
      exact h2.trans h1
    dsimp only [Q] at hb
    linarith [hstep s hs0 hs1]
  have hgrad_nn : ∀ j, 0 ≤ grad j := fun j ↦ by
    have h := hvar (uStar + Pi.single j 1) (fun k ↦ by
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith [huStar k])
    have hsub : uStar + Pi.single j (1 : ℝ) - uStar = Pi.single j 1 := add_sub_cancel_left _ _
    rw [hsub, dotProduct_single, mul_one] at h
    exact h
  have hcompl : grad ⬝ᵥ uStar = 0 := by
    have hge : 0 ≤ grad ⬝ᵥ uStar := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hgrad_nn j) (huStar j)
    have hle : 0 ≤ -(grad ⬝ᵥ uStar) := by
      have h := hvar 0 (fun _ ↦ le_rfl)
      simpa [zero_sub, dotProduct_neg] using h
    linarith
  have hconstr_z : ∀ j, dualRegularizedPolyhedralConstraint B a t ξ y b zStar j ≤ 0 := by
    have heq := dualRegularized_constraint_at_candidate hB_unit a (ξ := ξ) ht.ne' y b uStar
    intro j
    have hj : dualRegularizedPolyhedralConstraint B a t ξ y b zStar j = -grad j := by
      simpa [zStar, grad] using congrFun heq j
    rw [hj]
    linarith [hgrad_nn j]
  have hgap0 : dualRegularizedPolyhedralObj B t ξ y b zStar =
      -regularizedMatrixQPObj B a t ξ y b uStar := by
    have hlinv : (Bᵀ * B)⁻¹ * (Bᵀ * B) = 1 := Matrix.nonsing_inv_mul _ hB_unit
    have hr : (zStar - (y + t • b)).ofLp = (-t) • (B *ᵥ uStar) := by
      ext i; simp [zStar, sub_eq_add_neg]; ring
    have hw : (Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ (zStar - (y + t • b)).ofLp) = (-t) • uStar := by
      rw [hr, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hlinv, Matrix.one_mulVec]
    have hnorm_r : ‖zStar - (y + t • b)‖ ^ 2 = t ^ 2 * ((B *ᵥ uStar) ⬝ᵥ (B *ᵥ uStar)) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hr, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sq_abs]
      ring
    have hsum_w : ∑ j : Fin d, (((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ (zStar - (y + t • b)).ofLp)) j) ^ 2 =
        t ^ 2 * (uStar ⬝ᵥ uStar) := by
      rw [hw]
      simp only [Pi.smul_apply, smul_eq_mul, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hBtB : ((Bᵀ * B) *ᵥ uStar) ⬝ᵥ uStar = (B *ᵥ uStar) ⬝ᵥ (B *ᵥ uStar) := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    have hlin_u : (a - Bᵀ *ᵥ (y + t • b).ofLp) ⬝ᵥ uStar =
        -(t * ((B *ᵥ uStar) ⬝ᵥ (B *ᵥ uStar)) + ξ * (uStar ⬝ᵥ uStar)) := by
      have hgrad_exp : grad ⬝ᵥ uStar =
          t * ((B *ᵥ uStar) ⬝ᵥ (B *ᵥ uStar)) + ξ * (uStar ⬝ᵥ uStar) +
            (a - Bᵀ *ᵥ (y + t • b).ofLp) ⬝ᵥ uStar := by
        simp only [grad, add_dotProduct, smul_dotProduct, smul_eq_mul, hBtB]
      linarith
    rw [dualRegularizedPolyhedralObj]
    dsimp only
    rw [hnorm_r, hsum_w, regularizedMatrixQPObj_def, hlin_u]
    field_simp [ht.ne']
    ring
  refine ⟨hconstr_z, fun z hz ↦ ?_, hgap0⟩
  have hweak := regularizedPolyhedralQP_weak_duality B a ht hξ y b huStar hz
  linarith

/-- **Strong duality of (2.14) ↔ (2.15) when the simplex cap `1ᵀ u ≤ ρ` is inactive**: if
`B.mulVec` is injective, `0 < t`, `0 ≤ ξ`, and `uStar` minimizes the regularized QP (2.14)
(`jcm_template.tex:300`) over `{u ≥ 0 | ∑ j, u j ≤ ρ}` with strictly inactive trace cap
`∑ j, uStar j < ρ`, then `zStar = y + t • (b - B uStar)` satisfies strong duality for (2.15)
(`jcm_template.tex:307`). -/
theorem regularizedPolyhedralQP_strong_duality_of_inactive_simplex {d : ℕ}
    {B : Matrix (Fin m) (Fin d) ℝ} (hB : Function.Injective B.mulVec)
    (a : Fin d → ℝ) {t ξ ρ : ℝ} (ht : 0 < t) (hξ : 0 ≤ ξ)
    (y b : EuclideanSpace ℝ (Fin m))
    {uStar : Fin d → ℝ} (huStar_nn : ∀ j, 0 ≤ uStar j) (huStar_lt : ∑ j : Fin d, uStar j < ρ)
    (hmin : ∀ u : Fin d → ℝ, (∀ j, 0 ≤ u j) → (∑ j : Fin d, u j ≤ ρ) →
      regularizedMatrixQPObj B a t ξ y b uStar ≤ regularizedMatrixQPObj B a t ξ y b u) :
    let zStar : EuclideanSpace ℝ (Fin m) := y + t • (b - WithLp.toLp 2 (B *ᵥ uStar))
    (∀ j, dualRegularizedPolyhedralConstraint B a t ξ y b zStar j ≤ 0) ∧
    (∀ z : EuclideanSpace ℝ (Fin m),
      (∀ j, dualRegularizedPolyhedralConstraint B a t ξ y b z j ≤ 0) →
      dualRegularizedPolyhedralObj B t ξ y b zStar ≤ dualRegularizedPolyhedralObj B t ξ y b z) ∧
    (dualRegularizedPolyhedralObj B t ξ y b zStar = -regularizedMatrixQPObj B a t ξ y b uStar) := by
  have hmin_orth : ∀ u : Fin d → ℝ, (∀ j, 0 ≤ u j) →
      regularizedMatrixQPObj B a t ξ y b uStar ≤ regularizedMatrixQPObj B a t ξ y b u := by
    intro u hu
    by_cases hsum : ∑ j : Fin d, u j ≤ ρ
    · exact hmin u hu hsum
    · push Not at hsum
      have hden : 0 < ∑ j : Fin d, u j - ∑ j : Fin d, uStar j := by linarith
      let s : ℝ := (ρ - ∑ j : Fin d, uStar j) / (∑ j : Fin d, u j - ∑ j : Fin d, uStar j)
      have hs0 : 0 < s := div_pos (by linarith) hden
      have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
      let us : Fin d → ℝ := (1 - s) • uStar + s • u
      have hus_nn : ∀ j, 0 ≤ us j := fun j ↦ by
        simp only [us, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) (huStar_nn j)) (mul_nonneg hs0.le (hu j))
      have hus_sum : ∑ j : Fin d, us j ≤ ρ := by
        have hsum_us : ∑ j : Fin d, us j =
            (1 - s) * ∑ j : Fin d, uStar j + s * ∑ j : Fin d, u j := by
          simp only [us, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        have hs_mul : s * (∑ j : Fin d, u j - ∑ j : Fin d, uStar j) = ρ - ∑ j : Fin d, uStar j :=
          div_mul_cancel₀ _ hden.ne'
        linarith
      have hle_us := hmin us hus_nn hus_sum
      have hconv_id : (1 - s) * regularizedMatrixQPObj B a t ξ y b uStar +
          s * regularizedMatrixQPObj B a t ξ y b u -
          regularizedMatrixQPObj B a t ξ y b us =
          s * (1 - s) * ((t / 2) * ((B *ᵥ (u - uStar)) ⬝ᵥ (B *ᵥ (u - uStar))) +
            (ξ / 2) * ((u - uStar) ⬝ᵥ (u - uStar))) := by
        have hBus : B *ᵥ us = (1 - s) • (B *ᵥ uStar) + s • (B *ᵥ u) := by
          simp only [us, Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [regularizedMatrixQPObj_def, regularizedMatrixQPObj_def, regularizedMatrixQPObj_def,
          hBus, Matrix.mulVec_sub]
        simp only [us, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm (B *ᵥ u) (B *ᵥ uStar), dotProduct_comm u uStar]
        ring
      have hquad_nn : 0 ≤ s * (1 - s) *
          ((t / 2) * ((B *ᵥ (u - uStar)) ⬝ᵥ (B *ᵥ (u - uStar))) +
            (ξ / 2) * ((u - uStar) ⬝ᵥ (u - uStar))) := by
        have h1 : 0 ≤ (B *ᵥ (u - uStar)) ⬝ᵥ (B *ᵥ (u - uStar)) :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        have h2 : 0 ≤ (u - uStar) ⬝ᵥ (u - uStar) :=
          Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
        have h3 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
        positivity
      have hconv_le : regularizedMatrixQPObj B a t ξ y b us ≤
          (1 - s) * regularizedMatrixQPObj B a t ξ y b uStar +
            s * regularizedMatrixQPObj B a t ξ y b u := by linarith
      nlinarith
  exact regularizedPolyhedralQP_strong_duality_of_fullColumnRank hB a ht hξ y b huStar_nn hmin_orth

end DualSubproblem

/-! ### 2. Counterexamples on strictly complementary, unique-primal-optimal Slater SDPs -/

section Counterexamples

/-- Helper: any PSD `2 × 2` symmetric matrix `X` with `X 0 0 = a > 0` and `X 1 1 = 0` satisfies
`X = a • E_{00}`. -/
private lemma eq_smul_symmSingle_zero_of_psd_diag {X : Matrix.SymmFrobenius (Fin 2)} {a : ℝ}
    (ha : 0 < a) (hpsd : X.toMatrix.PosSemidef) (h00 : X.toMatrix 0 0 = a)
    (h11 : X.toMatrix 1 1 = 0) :
    X = a • Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 := by
  have hsym : X.toMatrix 1 0 = X.toMatrix 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun X.transpose_toMatrix 0) 1
  have h01 : X.toMatrix 0 1 = 0 := by
    set c : ℝ := X.toMatrix 0 1
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ![c, -(a + 1)]
    rw [star_trivial] at hq
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h00, h11, hsym] at hq
    have hval : c * (a * c + c * -(a + 1)) + -(a + 1) * (c * c + 0 * -(a + 1)) =
        -(a + 2) * c ^ 2 := by ring
    rw [hval] at hq
    have hc2 : c ^ 2 = 0 := by nlinarith [sq_nonneg c]
    exact sq_eq_zero_iff.mp hc2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h00, h11, h01, hsym, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]

/-- Counterexample on a strictly complementary, unique-primal-optimal `Fin 2` SDP satisfying
linear independence of constraints and both Slater conditions (Assumptions 1.1–1.2) showing that
`B^T B` in (2.15) can be singular when two bundle columns generate the same constraint image:
here `A = ![E_{00}, E_{01} + E_{10}]`, `b = ![1, 0]`, `C = E_{11}` has unique primal optimum
`X* = E_{00}` (`rank 1`), dual optimum `(y* = 0, S* = E_{11})` (`rank 1`, strict complementarity
`1 + 1 = 2`), and bundle `W = E_{00}`, `P 0 = e_0` yields `(Bᵀ * B).det = 0`. -/
theorem exists_singular_BtB_of_duplicate_bundle :
    let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let A1 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 1
    let A := sdpConstraintOp ![A0, A1]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let XStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let SStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let W : Matrix.SymmFrobenius (Fin 2) := XStar
    let P : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1
    LinearIndependent ℝ ![A0, A1] ∧
      HasPrimalSlater A b ∧ HasDualSlater A C ∧
      IsPrimalOptimal A b C XStar ∧ (∀ X, IsPrimalOptimal A b C X → X = XStar) ∧
      IsDualOptimal A b C yStar SStar ∧ XStar.toMatrix.rank + SStar.toMatrix.rank = 2 ∧
      W.toMatrix.PosSemidef ∧ W.toMatrix.trace = 1 ∧ ‖P 0‖ = 1 ∧
      ((polyhedralDataMatrix A W P)ᵀ * polyhedralDataMatrix A W P).det = 0 := by
  let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let A1 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 1
  let A := sdpConstraintOp ![A0, A1]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let XStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let SStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let W : Matrix.SymmFrobenius (Fin 2) := XStar
  let P : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1
  have hI : (XStar + C).toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [XStar, C, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hli : LinearIndependent ℝ ![A0, A1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmat := congrArg Matrix.SymmFrobenius.toMatrix hc
    fin_cases i
    · have h00 := congrFun (congrFun hmat 0) 0
      simpa [Fin.sum_univ_two, A0, A1, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using h00
    · have h01 := congrFun (congrFun hmat 0) 1
      simpa [Fin.sum_univ_two, A0, A1, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using h01
  have hPsl : HasPrimalSlater A b := by
    refine ⟨XStar + C, ?_, by rw [hI]; exact Matrix.PosDef.one⟩
    ext i; fin_cases i
    · change (sdpConstraintOp ![A0, A1] (XStar + C)).ofLp 0 = b.ofLp 0
      rw [sdpConstraintOp_apply, Matrix.cons_val_zero, inner_add_right,
        Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.inner_symmSingle_self_left]
      simp [XStar, C, b, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    · change (sdpConstraintOp ![A0, A1] (XStar + C)).ofLp 1 = b.ofLp 1
      rw [sdpConstraintOp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, inner_add_right,
        Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      simp [XStar, C, b, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hDsl : HasDualSlater A C := by
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    refine ⟨y₀, sdpSlack A C y₀, rfl, ?_⟩
    have hS₀ : (sdpSlack A C y₀).toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [sdpSlack_def, adjoint_sdpConstraintOp_apply]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [y₀, A0, A1, C, Fin.sum_univ_two, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    rw [hS₀]
    exact Matrix.PosDef.one
  have hA_XStar : A XStar = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i
    · change (sdpConstraintOp ![A0, A1] XStar).ofLp 0 = 1
      rw [sdpConstraintOp_apply, Matrix.cons_val_zero,
        Matrix.SymmFrobenius.inner_symmSingle_self_left]
      simp [XStar]
    · change (sdpConstraintOp ![A0, A1] XStar).ofLp 1 = 0
      rw [sdpConstraintOp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      simp [XStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hXfeas : IsPrimalFeasible A b XStar :=
    ⟨hA_XStar, Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0⟩
  have hSfeas : IsDualFeasible A C yStar SStar := by
    refine ⟨?_, Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 1⟩
    rw [sdpSlack_def, adjoint_sdpConstraintOp_apply]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [yStar, C, SStar, A0, A1, Fin.sum_univ_two,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hdiagX : XStar.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![1, 0] *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [XStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hdiagS : SStar.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![0, 1] *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [SStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hcs : ∀ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i * (![0, 1] : Fin 2 → ℝ) i = 0 := by
    intro i; fin_cases i <;> norm_num
  have hxor : ∀ i : Fin 2, ((![1, 0] : Fin 2 → ℝ) i = 0) ≠ ((![0, 1] : Fin 2 → ℝ) i = 0) := by
    intro i; fin_cases i <;> norm_num
  have hopt := (isOptimal_iff_exists_orthogonal_diag_compl hPsl hDsl hXfeas hSfeas).mpr
    ⟨1, ![1, 0], ![0, 1], by simp, by simp, hdiagX, hdiagS, hcs⟩
  have hrank : XStar.toMatrix.rank + SStar.toMatrix.rank = 2 :=
    (strictComplementarity_iff_xor_zero (by simp) hdiagX hdiagS hcs).mpr hxor
  have huniq : ∀ X, IsPrimalOptimal A b C X → X = XStar := by
    intro X hX
    have h00 : X.toMatrix 0 0 = 1 := by
      have h0 := congrFun (congrArg WithLp.ofLp hX.1.1) 0
      simpa [A, b, sdpConstraintOp_apply, A0, Matrix.SymmFrobenius.inner_symmSingle_self_left]
        using h0
    have h11_le : X.toMatrix 1 1 ≤ 0 := by
      have hle := hX.2 XStar hXfeas
      rw [Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.inner_symmSingle_self_left] at hle
      simpa [XStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using hle
    have h11 : X.toMatrix 1 1 = 0 := le_antisymm h11_le hX.1.2.diag_nonneg
    simpa [XStar] using eq_smul_symmSingle_zero_of_psd_diag zero_lt_one hX.1.2 h00 h11
  have hWpsd : W.toMatrix.PosSemidef := Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0
  have hWtr : W.toMatrix.trace = 1 := by
    simp [W, XStar, Matrix.trace, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hPnorm : ‖P 0‖ = 1 := by simp [P, PiLp.norm_single]
  have houter : Matrix.SymmFrobenius.outerSelf (P 0) = XStar := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, XStar, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hB_col0 : polyhedralDataOp A W P (EuclideanSpace.single (0 : Fin 2) 1) =
      WithLp.toLp 2 ![1, 0] := by
    rw [polyhedralDataOp_apply_eq]
    have hmat : polyhedralBundleMatrix W P
        ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0)
        (fun j : Fin 1 ↦ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp j.succ) = XStar := by
      simp [polyhedralBundleMatrix_def, W]
    rw [hmat, hA_XStar]
  have hB_col1 : polyhedralDataOp A W P (EuclideanSpace.single (1 : Fin 2) 1) =
      WithLp.toLp 2 ![1, 0] := by
    rw [polyhedralDataOp_apply_eq]
    have hmat : polyhedralBundleMatrix W P
        ((EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0)
        (fun j : Fin 1 ↦ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp j.succ) = XStar := by
      simp [polyhedralBundleMatrix_def, houter]
    rw [hmat, hA_XStar]
  have hB_eq : polyhedralDataMatrix A W P = Matrix.of ![![1, 1], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [polyhedralDataMatrix, hB_col0, hB_col1]
  refine ⟨hli, hPsl, hDsl, hopt.1, huniq, hopt.2, hrank, hWpsd, hWtr, hPnorm, ?_⟩
  rw [hB_eq]
  simp [Matrix.det_fin_two]

/-- Counterexample on a strictly complementary, unique-primal-optimal, Slater-feasible `Fin 2` SDP
with exact penalty threshold $\rho = 2 > 1 = \mathrm{Tr}(X^\star)$ and full-column-rank matrix
$B = [1]$ (`l = 0`), showing that the dual (2.15) (which omits the multiplier for
$\mathbf{1}^T u \le \rho$) fails for Problem (2.14) when $\mathbf{1}^T u \le \rho$ is active:
at `y = ![10]`, `t = 1`, `ξ = 0`, the minimizer `uStar = ![2]` of (2.14) on `simplexBall 1 2`
yields `zStar = ![9]`, violating (2.15) feasibility (`9 > 0`) and strict strong duality
(`20 < 60.5 ≤ dualRegularizedPolyhedralObj ... z` for every (2.15)-feasible `z`). -/
theorem regularizedPolyhedralQP_active_simplex_counterexample :
    let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let A := sdpConstraintOp ![A0]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let XStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let SStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let W : Matrix.SymmFrobenius (Fin 2) := XStar
    let P : Fin 0 → EuclideanSpace ℝ (Fin 2) := Fin.elim0
    let B := polyhedralDataMatrix A W P
    let a := (polyhedralDataVec C W P).ofLp
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
    let uStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let zStar : EuclideanSpace ℝ (Fin 1) := y + (1 : ℝ) • (b - polyhedralDataOp A W P uStar)
    LinearIndependent ℝ ![A0] ∧
      HasPrimalSlater A b ∧ HasDualSlater A C ∧
      IsPrimalOptimal A b C XStar ∧ (∀ X, IsPrimalOptimal A b C X → X = XStar) ∧
      IsDualOptimal A b C yStar SStar ∧ XStar.toMatrix.rank + SStar.toMatrix.rank = 2 ∧
      (∀ X, IsPrimalOptimal A b C X → X.toMatrix.trace < 2) ∧
      W.toMatrix.PosSemidef ∧ W.toMatrix.trace = 1 ∧
      Function.Injective B.mulVec ∧
      uStar ∈ simplexBall 1 2 ∧
      (∀ u ∈ simplexBall 1 2,
        polyhedralQPObj A b C W P 1 0 y uStar ≤ polyhedralQPObj A b C W P 1 0 y u) ∧
      0 < dualRegularizedPolyhedralConstraint B a 1 0 y b zStar 0 ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        (∀ j, dualRegularizedPolyhedralConstraint B a 1 0 y b z j ≤ 0) →
        -regularizedMatrixQPObj B a 1 0 y b uStar.ofLp <
          dualRegularizedPolyhedralObj B 1 0 y b z) := by
  let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let A := sdpConstraintOp ![A0]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let XStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let SStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let W : Matrix.SymmFrobenius (Fin 2) := XStar
  let P : Fin 0 → EuclideanSpace ℝ (Fin 2) := Fin.elim0
  let B := polyhedralDataMatrix A W P
  let a := (polyhedralDataVec C W P).ofLp
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
  let uStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let zStar : EuclideanSpace ℝ (Fin 1) := y + (1 : ℝ) • (b - polyhedralDataOp A W P uStar)
  obtain ⟨hPsl, hDsl, hXopt, hSopt, _, hrank⟩ := finTwo_slater_kkt_strict_complementarity
  have hli : LinearIndependent ℝ ![A0] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h00 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hc) 0) 0
    simpa [A0, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using h00
  have huniq : ∀ X, IsPrimalOptimal A b C X → X = XStar := by
    intro X hX
    have h00 : X.toMatrix 0 0 = 1 := by
      have h0 := congrFun (congrArg WithLp.ofLp hX.1.1) 0
      simpa [A, b, sdpConstraintOp_apply, A0, Matrix.SymmFrobenius.inner_symmSingle_self_left]
        using h0
    have h11_le : X.toMatrix 1 1 ≤ 0 := by
      have hle := hX.2 XStar hXopt.1
      rw [Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.inner_symmSingle_self_left] at hle
      simpa [XStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using hle
    have h11 : X.toMatrix 1 1 = 0 := le_antisymm h11_le hX.1.2.diag_nonneg
    simpa [XStar] using eq_smul_symmSingle_zero_of_psd_diag zero_lt_one hX.1.2 h00 h11
  have htr_lt : ∀ X, IsPrimalOptimal A b C X → X.toMatrix.trace < 2 := by
    intro X hX
    rw [huniq X hX]
    simp [XStar, Matrix.trace, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hA_W : A W = WithLp.toLp 2 ![1] := by
    ext i; fin_cases i
    change (sdpConstraintOp ![A0] W).ofLp 0 = 1
    rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one,
      Matrix.SymmFrobenius.inner_symmSingle_self_left]
    simp [W, XStar]
  have hBop : ∀ u : EuclideanSpace ℝ (Fin 1), polyhedralDataOp A W P u = u := fun u ↦ by
    ext i; fin_cases i
    change (u.ofLp 0 • A W + ∑ j : Fin 0, _).ofLp 0 = u.ofLp 0
    simp [hA_W]
  have hB_eq : B = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [B, polyhedralDataMatrix, hBop]
  have hB_inj : Function.Injective B.mulVec := by
    rw [hB_eq]
    intro u v huv
    simpa using huv
  have ha_eq : a = 0 := by
    ext i; fin_cases i
    change (polyhedralDataVec C W P).ofLp 0 = 0
    rw [polyhedralDataVec_zero, Matrix.SymmFrobenius.inner_symmSingle_self_left]
    simp [W, XStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hQP_eq : ∀ u : EuclideanSpace ℝ (Fin 1),
      polyhedralQPObj A b C W P 1 0 y u = (1 / 2) * (u.ofLp 0) ^ 2 - 11 * u.ofLp 0 := fun u ↦ by
    rw [polyhedralQPObj_eq_regularizedMatrixQPObj]
    change regularizedMatrixQPObj B a 1 0 y b u.ofLp = _
    rw [regularizedMatrixQPObj_def, hB_eq, ha_eq]
    simp [dotProduct, y, b]
    ring
  have huStar_mem : uStar ∈ simplexBall 1 2 :=
    ⟨fun i ↦ by fin_cases i; norm_num [uStar], by simp [uStar]⟩
  have huStar_min : ∀ u ∈ simplexBall 1 2,
      polyhedralQPObj A b C W P 1 0 y uStar ≤ polyhedralQPObj A b C W P 1 0 y u := by
    intro u hu
    rw [hQP_eq uStar, hQP_eq u]
    have hu0 : 0 ≤ u.ofLp 0 := hu.1 0
    have hu2 : u.ofLp 0 ≤ 2 := by simpa using hu.2
    have hst : uStar.ofLp 0 = 2 := by simp [uStar]
    rw [hst]
    nlinarith
  have hzStar_eq : zStar = WithLp.toLp 2 ![9] := by
    ext i; fin_cases i
    simp [zStar, hBop, y, b, uStar]; norm_num
  have hconstr_pos : 0 < dualRegularizedPolyhedralConstraint B a 1 0 y b zStar 0 := by
    rw [dualRegularizedPolyhedralConstraint_def, hB_eq, ha_eq, hzStar_eq]
    simp
  have hgap_fail : ∀ z : EuclideanSpace ℝ (Fin 1),
      (∀ j, dualRegularizedPolyhedralConstraint B a 1 0 y b z j ≤ 0) →
      -regularizedMatrixQPObj B a 1 0 y b uStar.ofLp <
        dualRegularizedPolyhedralObj B 1 0 y b z := by
    intro z hz
    have hz0 : z.ofLp 0 ≤ 0 := by
      have h0 := hz 0
      rw [dualRegularizedPolyhedralConstraint_def, hB_eq, ha_eq] at h0
      simpa using h0
    have hprimal : regularizedMatrixQPObj B a 1 0 y b uStar.ofLp = -20 := by
      rw [← polyhedralQPObj_eq_regularizedMatrixQPObj, hQP_eq uStar]
      simp [uStar]; norm_num
    have hdual : dualRegularizedPolyhedralObj B 1 0 y b z = (1 / 2) * (z.ofLp 0 - 11) ^ 2 := by
      rw [dualRegularizedPolyhedralObj_def]
      simp only [zero_div, zero_mul, add_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [y, b, Real.norm_eq_abs, sq_abs]
      ring
    rw [hprimal, hdual]
    nlinarith
  refine ⟨hli, hPsl, hDsl, hXopt, huniq, hSopt, hrank, htr_lt,
    Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0,
    by simp [Matrix.trace, Matrix.SymmFrobenius.toMatrix_symmSingle_apply],
    hB_inj, huStar_mem, huStar_min, hconstr_pos, hgap_fail⟩

/-- Counterexample on a strictly complementary, unique-primal-optimal, Slater-feasible `Fin 2` SDP
satisfying the exact penalty threshold $\rho = 3 > 2 = \mathrm{Tr}(X^\star)$ witnessing the literal
sign and constant-shift discrepancies in (2.9) (`jcm_template.tex:252`), (2.10)
(`jcm_template.tex:269`), and `jcm_template.tex:287`: for `A0 = E_{00}`, `b = ![2]`, `C = E_{11}`,
`W = E_{00}`, `t = 1`, `y = ![1]`, `ρ = 3`, the proximal subproblem minimum value is `+1/2`, whereas
the unsigned RHS of (2.9)/(2.10) is `-1/2` and the unshifted QP objective of line 287 is
`-9/2` (with negated value `+9/2`). -/
theorem subproblem_literal_sign_shift_counterexample :
    let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let A := sdpConstraintOp ![A0]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let XStar : Matrix.SymmFrobenius (Fin 2) := (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 0 0
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let SStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let W : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let Pspec : Matrix (Fin 2) (Fin 0) ℝ := Matrix.of fun _ j ↦ Fin.elim0 j
    let Ppoly : Fin 0 → EuclideanSpace ℝ (Fin 2) := Fin.elim0
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let WStar : Matrix.SymmFrobenius (Fin 2) := (3 : ℝ) • W
    let uStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
    let zStar : EuclideanSpace ℝ (Fin 1) := y + (1 : ℝ) • (b - A WStar)
    LinearIndependent ℝ ![A0] ∧
      HasPrimalSlater A b ∧ HasDualSlater A C ∧
      IsPrimalOptimal A b C XStar ∧ (∀ X, IsPrimalOptimal A b C X → X = XStar) ∧
      IsDualOptimal A b C yStar SStar ∧ XStar.toMatrix.rank + SStar.toMatrix.rank = 2 ∧
      (∀ X, IsPrimalOptimal A b C X → X.toMatrix.trace < 3) ∧
      W.toMatrix.PosSemidef ∧ W.toMatrix.trace = 1 ∧ Pspecᵀ * Pspec = 1 ∧
      WStar ∈ spectralBundleSet2 W Pspec 3 ∧
      (∀ X ∈ spectralBundleSet2 W Pspec 3,
        (1 / 2 : ℝ) * ‖A WStar - b‖ ^ 2 + ⟪WStar, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ ≤
          (1 / 2 : ℝ) * ‖A X - b‖ ^ 2 + ⟪X, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ) ∧
      uStar ∈ simplexBall 1 3 ∧
      (∀ u ∈ simplexBall 1 3,
        polyhedralQPObj A b C W Ppoly 1 0 y uStar ≤ polyhedralQPObj A b C W Ppoly 1 0 y u) ∧
      (spectralLowerApproxModel A b C W Pspec 3 zStar + (1 / (2 * 1 : ℝ)) * ‖zStar - y‖ ^ 2 ≠
        (1 / 2 : ℝ) * ‖A WStar - b‖ ^ 2 + ⟪WStar, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ) ∧
      (lowerApproxModel A b C W Ppoly 3 zStar + (1 / (2 * 1 : ℝ)) * ‖zStar - y‖ ^ 2 ≠
        (1 / 2 : ℝ) * ‖A WStar - b‖ ^ 2 + ⟪WStar, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ) ∧
      (lowerApproxModel A b C W Ppoly 3 zStar + (1 / (2 * 1 : ℝ)) * ‖zStar - y‖ ^ 2 ≠
        polyhedralQPObj A b C W Ppoly 1 0 y uStar) ∧
      (lowerApproxModel A b C W Ppoly 3 zStar + (1 / (2 * 1 : ℝ)) * ‖zStar - y‖ ^ 2 ≠
        -polyhedralQPObj A b C W Ppoly 1 0 y uStar) := by
  let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let A := sdpConstraintOp ![A0]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let XStar : Matrix.SymmFrobenius (Fin 2) := (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 0 0
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let SStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let W : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let Pspec : Matrix (Fin 2) (Fin 0) ℝ := Matrix.of fun _ j ↦ Fin.elim0 j
  let Ppoly : Fin 0 → EuclideanSpace ℝ (Fin 2) := Fin.elim0
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let WStar : Matrix.SymmFrobenius (Fin 2) := (3 : ℝ) • W
  let uStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
  let zStar : EuclideanSpace ℝ (Fin 1) := y + (1 : ℝ) • (b - A WStar)
  have hli : LinearIndependent ℝ ![A0] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h00 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hc) 0) 0
    simpa [A0, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using h00
  have hPsl : HasPrimalSlater A b := by
    refine ⟨XStar + C, ?_, ?_⟩
    · ext i; fin_cases i
      change (sdpConstraintOp ![A0] (XStar + C)).ofLp 0 = b.ofLp 0
      rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one, inner_add_right, inner_smul_right,
        Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.inner_symmSingle_self_left]
      simp [C, b, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    · have hdiag : (XStar + C).toMatrix = Matrix.diagonal ![2, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [XStar, C, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      rw [hdiag]
      exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hDsl : HasDualSlater A C := finTwo_slater_kkt_strict_complementarity.2.1
  have hA_W : A W = WithLp.toLp 2 ![1] := by
    ext i; fin_cases i
    change (sdpConstraintOp ![A0] W).ofLp 0 = 1
    rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one,
      Matrix.SymmFrobenius.inner_symmSingle_self_left]
    simp [W]
  have hXfeas : IsPrimalFeasible A b XStar := by
    refine ⟨?_, (Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0).smul (by norm_num)⟩
    ext i; fin_cases i
    change (sdpConstraintOp ![A0] ((2 : ℝ) • W)).ofLp 0 = b.ofLp 0
    rw [map_smul, hA_W]
    simp [b]
  have hSfeas : IsDualFeasible A C yStar SStar :=
    finTwo_slater_kkt_strict_complementarity.2.2.2.1.1
  have hdiagX : XStar.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![2, 0] *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [XStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hdiagS : SStar.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![0, 1] *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [SStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hcs : ∀ i : Fin 2, (![2, 0] : Fin 2 → ℝ) i * (![0, 1] : Fin 2 → ℝ) i = 0 := by
    intro i; fin_cases i <;> norm_num
  have hxor : ∀ i : Fin 2, ((![2, 0] : Fin 2 → ℝ) i = 0) ≠ ((![0, 1] : Fin 2 → ℝ) i = 0) := by
    intro i; fin_cases i <;> norm_num
  have hopt := (isOptimal_iff_exists_orthogonal_diag_compl hPsl hDsl hXfeas hSfeas).mpr
    ⟨1, ![2, 0], ![0, 1], by simp, by simp, hdiagX, hdiagS, hcs⟩
  have hrank : XStar.toMatrix.rank + SStar.toMatrix.rank = 2 :=
    (strictComplementarity_iff_xor_zero (by simp) hdiagX hdiagS hcs).mpr hxor
  have huniq : ∀ X, IsPrimalOptimal A b C X → X = XStar := by
    intro X hX
    have h00 : X.toMatrix 0 0 = 2 := by
      have h0 := congrFun (congrArg WithLp.ofLp hX.1.1) 0
      simpa [A, b, sdpConstraintOp_apply, A0, Matrix.SymmFrobenius.inner_symmSingle_self_left]
        using h0
    have h11_le : X.toMatrix 1 1 ≤ 0 := by
      have hle := hX.2 XStar hXfeas
      rw [Matrix.SymmFrobenius.inner_symmSingle_self_left, inner_smul_right,
        Matrix.SymmFrobenius.inner_symmSingle_self_left] at hle
      simpa [Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using hle
    have h11 : X.toMatrix 1 1 = 0 := le_antisymm h11_le hX.1.2.diag_nonneg
    simpa [XStar] using eq_smul_symmSingle_zero_of_psd_diag (by norm_num) hX.1.2 h00 h11
  have htr_lt : ∀ X, IsPrimalOptimal A b C X → X.toMatrix.trace < 3 := by
    intro X hX
    rw [huniq X hX]
    simp [XStar, Matrix.trace, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    norm_num
  have hWpsd : W.toMatrix.PosSemidef := Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0
  have hWtr : W.toMatrix.trace = 1 := by
    simp [W, Matrix.trace, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hPspec : Pspecᵀ * Pspec = 1 := by ext i j; exact Fin.elim0 i
  have hCW : ⟪W, C⟫_ℝ = 0 := by
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
    simp [C, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hWStar_mem : WStar ∈ spectralBundleSet2 W Pspec 3 := by
    refine ⟨3, 0, by norm_num, Matrix.PosSemidef.zero, by simp, ?_⟩
    ext i j; simp [WStar, toMatrix_conjSymm]
  have hspec_obj : ∀ η : ℝ,
      (1 / 2 : ℝ) * ‖A (η • W) - b‖ ^ 2 + ⟪η • W, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ =
        (1 / 2) * (η - 2) ^ 2 - η + 2 := fun η ↦ by
    have hnorm : ‖A (η • W) - b‖ ^ 2 = (η - 2) ^ 2 := by
      rw [map_smul, hA_W, EuclideanSpace.norm_sq_eq]
      simp [b, Real.norm_eq_abs, sq_abs]
    have hadj : ⟪η • W, C - A.adjoint y⟫_ℝ = -η := by
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, hCW,
        ContinuousLinearMap.adjoint_inner_right A W y, hA_W]
      have hnorm1 : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      simp [y, hnorm1]
    have hby : ⟪b, y⟫_ℝ = 2 := by simp [b, y, PiLp.inner_apply]
    rw [hnorm, hadj, hby]
    ring
  have hWStar_min : ∀ X ∈ spectralBundleSet2 W Pspec 3,
      (1 / 2 : ℝ) * ‖A WStar - b‖ ^ 2 + ⟪WStar, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ ≤
        (1 / 2 : ℝ) * ‖A X - b‖ ^ 2 + ⟪X, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ := by
    rintro X ⟨η, S, hη, _, hsum, rfl⟩
    have hX_eq : η • W + conjSymm Pspec S = η • W := by
      ext i j; simp [toMatrix_conjSymm]
    have hη3 : η ≤ 3 := by simpa using hsum
    rw [hX_eq]
    change (1 / 2 : ℝ) * ‖A ((3 : ℝ) • W) - b‖ ^ 2 + ⟪(3 : ℝ) • W, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ ≤ _
    rw [hspec_obj 3, hspec_obj η]
    nlinarith
  have hBop : ∀ u : EuclideanSpace ℝ (Fin 1), polyhedralDataOp A W Ppoly u = u := fun u ↦ by
    ext i; fin_cases i
    change (u.ofLp 0 • A W + ∑ j : Fin 0, _).ofLp 0 = u.ofLp 0
    simp [hA_W]
  have ha0 : polyhedralDataVec C W Ppoly = 0 := by
    ext i; fin_cases i
    change (polyhedralDataVec C W Ppoly).ofLp 0 = 0
    rw [polyhedralDataVec_zero, real_inner_comm, hCW]
  have hQP_eq : ∀ u : EuclideanSpace ℝ (Fin 1),
      polyhedralQPObj A b C W Ppoly 1 0 y u = (1 / 2) * (u.ofLp 0) ^ 2 - 3 * u.ofLp 0 := fun u ↦ by
    rw [polyhedralQPObj_def, hBop u, ha0, inner_zero_left, zero_sub]
    have hnorm : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hin : ⟪u, y + (1 : ℝ) • b⟫_ℝ = 3 * u.ofLp 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_one, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, b, Matrix.cons_val_fin_one,
        RCLike.inner_apply, conj_trivial]
      ring
    rw [hnorm, hin]; ring
  have huStar_mem : uStar ∈ simplexBall 1 3 :=
    ⟨fun i ↦ by fin_cases i; norm_num [uStar], by simp [uStar]⟩
  have huStar_min : ∀ u ∈ simplexBall 1 3,
      polyhedralQPObj A b C W Ppoly 1 0 y uStar ≤ polyhedralQPObj A b C W Ppoly 1 0 y u := by
    intro u hu
    rw [hQP_eq uStar, hQP_eq u]
    have hu3 : u.ofLp 0 ≤ 3 := by simpa using hu.2
    have hst : uStar.ofLp 0 = 3 := by simp [uStar]
    rw [hst]
    nlinarith
  have hz_match : polyhedralDataOp A W Ppoly uStar = A WStar := by
    rw [hBop uStar]
    change uStar = A ((3 : ℝ) • W)
    rw [map_smul, hA_W]
    ext i; fin_cases i; simp [uStar]
  have hspec_saddle := (spectralMinimax_saddle_value zero_lt_one hWpsd hWtr.le hPspec
    hWStar_mem hWStar_min).2
  have hpoly_saddle := polyhedral_subproblem_min_eq_qp (by norm_num) zero_lt_one
    huStar_mem huStar_min
  have hQ_val : (1 / 2 : ℝ) * ‖A WStar - b‖ ^ 2 + ⟪WStar, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ =
      -(1 / 2) := by
    change (1 / 2 : ℝ) * ‖A ((3 : ℝ) • W) - b‖ ^ 2 + ⟪(3 : ℝ) • W, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ = _
    rw [hspec_obj 3]; norm_num
  have hQP_val : polyhedralQPObj A b C W Ppoly 1 0 y uStar = -(9 / 2) := by
    rw [hQP_eq uStar]; simp [uStar]; norm_num
  have hby : ⟪b, y⟫_ℝ = 2 := by simp [b, y, PiLp.inner_apply]
  have hb_sq : ‖b‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [b]; norm_num
  have hspec_val :
      spectralLowerApproxModel A b C W Pspec 3 zStar + (1 / (2 * 1 : ℝ)) * ‖zStar - y‖ ^ 2 =
        1 / 2 := by
    dsimp only [zStar]
    rw [hspec_saddle, hQ_val]; norm_num
  have hpoly_val :
      lowerApproxModel A b C W Ppoly 3 zStar + (1 / (2 * 1 : ℝ)) * ‖zStar - y‖ ^ 2 = 1 / 2 := by
    have hz_eq : zStar = y + (1 : ℝ) • (b - polyhedralDataOp A W Ppoly uStar) := by
      simp [zStar, hz_match]
    rw [hz_eq, hpoly_saddle, hby, hb_sq, hQP_val]
    norm_num
  refine ⟨hli, hPsl, hDsl, hopt.1, huniq, hopt.2, hrank, htr_lt, hWpsd, hWtr, hPspec,
    hWStar_mem, hWStar_min, huStar_mem, huStar_min, ?_, ?_, ?_, ?_⟩
  · rw [hspec_val, hQ_val]; norm_num
  · rw [hpoly_val, hQ_val]; norm_num
  · rw [hpoly_val, hQP_val]; norm_num
  · rw [hpoly_val, hQP_val]; norm_num

end Counterexamples

/-! ### 3. Algorithm 3.1 and concrete `Fin 2` witness -/

section Alg2AndWitness

variable {m n l : ℕ}

/-- Algorithm 3.1 (`jcm_template.tex:384–396`) column-vector matrix
`Pvec ∈ ℝ^{(n(n+1)/2) × l}` whose `j`-th column is `svec (outerSelf (P j))`. -/
noncomputable def pvecMatrix (P : Fin l → EuclideanSpace ℝ (Fin n)) :
    Matrix (Matrix.UpperTriIdx n) (Fin l) ℝ :=
  Matrix.of fun idx j ↦
    if idx.1.1 = idx.1.2 then (P j).ofLp idx.1.1 * (P j).ofLp idx.1.1
    else Real.sqrt 2 * ((P j).ofLp idx.1.1 * (P j).ofLp idx.1.2)

/-- Each column `j` of `pvecMatrix P` agrees entrywise with
`Matrix.svec (outerSelf (P j)).toMatrix`. -/
theorem pvecMatrix_col_eq_svec (P : Fin l → EuclideanSpace ℝ (Fin n)) (j : Fin l)
    (idx : Matrix.UpperTriIdx n) :
    pvecMatrix P idx j = (Matrix.SymmFrobenius.outerSelf (P j)).toMatrix.svec idx := by
  rw [Matrix.svec_apply]
  simp only [pvecMatrix, Matrix.of_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  split_ifs with h
  · rw [h]
  · ring

/-- **Algorithm 3.1 identity for $a$**: `(Pvec^T * svec(C))_j = ⟪C, v_j v_j^T⟫_ℝ`. -/
theorem alg2_a_eq_pvec_dot_C (C : Matrix.SymmFrobenius (Fin n))
    (P : Fin l → EuclideanSpace ℝ (Fin n)) (j : Fin l) :
    ((pvecMatrix P)ᵀ *ᵥ C.toMatrix.svec) j = ⟪C, Matrix.SymmFrobenius.outerSelf (P j)⟫_ℝ := by
  rw [inner_eq_dotProduct_svec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [pvecMatrix_col_eq_svec, mul_comm]

/-- **Algorithm 3.1 identity for $B$**: with `Avec` having `svec(A_i)` as columns,
`(Avec^T * Pvec)_{i, j} = (sdpConstraintOp A (v_j v_j^T))_i`. -/
theorem alg2_B_eq_Avec_mul_pvec
    (A : Fin m → Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n))
    (i : Fin m) (j : Fin l) :
    let Avec : Matrix (Matrix.UpperTriIdx n) (Fin m) ℝ :=
      Matrix.of fun idx k ↦ (A k).toMatrix.svec idx
    ((Avecᵀ * pvecMatrix P) i j) =
      (sdpConstraintOp A (Matrix.SymmFrobenius.outerSelf (P j))).ofLp i := by
  simp only [sdpConstraintOp_apply, inner_eq_dotProduct_svec, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, dotProduct]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [pvecMatrix_col_eq_svec]

/-- Concrete nontrivial `Fin 2` witness validating
$\mathcal{W}_3 \subset \mathcal{W}_4 \subset \mathcal{W}$,
minorant property `lowerApproxModel_le_dualPenalty`, and Algorithm 3.1 `alg2_a_eq_pvec_dot_C`. -/
theorem finTwo_subproblem_witness :
    let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let Aop := sdpConstraintOp ![A0]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let P : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (1 : Fin 2) 1
    (polyhedralBundleMatrix (0 : Matrix.SymmFrobenius (Fin 2)) P 0 (fun _ ↦ 1) ∈
      polyhedralBundleSet4 (Matrix.SymmFrobenius.symmSingle 0 0) P 2) ∧
    (polyhedralBundleMatrix (Matrix.SymmFrobenius.symmSingle 0 0) P 0 (fun _ ↦ 1) ∈
      penaltyTraceBall 2 2) ∧
    (∀ y : EuclideanSpace ℝ (Fin 1),
      lowerApproxModel Aop b C (Matrix.SymmFrobenius.symmSingle 0 0) P 2 y ≤
        dualPenalty Aop b C 2 y) ∧
    (((pvecMatrix P)ᵀ *ᵥ C.toMatrix.svec) 0 = 1) := by
  let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let Aop := sdpConstraintOp ![A0]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let P : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (1 : Fin 2) 1
  have hPnorm : ∀ j : Fin 1, ‖P j‖ ≤ 1 := fun j ↦ by
    simp [P, PiLp.norm_single]
  have hWpsd : (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix.PosSemidef :=
    Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0
  have hWtr : (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix.trace ≤ 1 := by
    simp [Matrix.trace, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact polyhedralBundleSet3_subset_four _ P 2 ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by norm_num, rfl⟩
  · exact polyhedralBundleSet4_subset_ball hWpsd hWtr hPnorm 2
      ⟨0, fun _ ↦ 1, le_rfl, fun _ ↦ zero_le_one, by norm_num, rfl⟩
  · exact fun y ↦ lowerApproxModel_le_dualPenalty (by norm_num) hWpsd hWtr hPnorm y
  · rw [alg2_a_eq_pvec_dot_C, real_inner_comm]
    rw [Matrix.SymmFrobenius.inner_outerSelf_left]
    simp [dotProduct, Matrix.mulVec, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]

end Alg2AndWitness

end Papers.arxiv_2510_12374
