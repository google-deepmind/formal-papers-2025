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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.HasLawExists

/-!
# Full-Space Second-Order Convergence of R-ARC (`arXiv:2501.09734v1`, §6.2)

This module formalizes Section 6.2 of `arXiv:2501.09734v1`, proving convergence of fixed-dimension
second-order R-ARC with scaled Gaussian sketches to approximate full-space
second-order critical points (`λ_min(∇²f(x_k)) ≥ -ε_H`), under standard Lean axioms.

## Main declarations

* Spectral rank-`r` decomposition: `SymmRankDecomposition.lam_last_eq_minSymmEigenvalue_of_neg`,
  `SymmRankDecomposition.min_zero_div_eq`, `exists_symmRankDecomposition_of_rank_le`,
  `exists_symmRankDecomposition_of_minSymmEigenvalue_lt`.
* Assumption 2.1 and erratum counterexample:
  `IsRARCSecondOrderExecution.satisfiesTrueProbAssumption_fullSpace`,
  `exists_counterexample_fullSpace_deltaS_typo`.
* Sketched negative curvature and curvature factor (`\label{lem:lambdaMinSketchedHess}`, Remark):
  `curvatureFactorM_pos_of_lamTop_le_zero`, `curvatureFactorM_nonneg_of_cond_le`,
  `minSymmEigenvalue_sketched_le_of_fullSpaceTrue`.
* Assumptions 2.2–2.3 and full-space convergence (`\label{tmp-2022-1-14-6}`, low-rank
  specialization):
  `IsRARCSecondOrderExecution.satisfiesSuccessBelowThreshold_fullSpace`,
  `fullSpaceSecondOrderDecreaseFn_le_sub`, `fullSpaceSecondOrderCappedDecreaseFn_eq_of_mul_le`,
  `fullSpaceSecondOrderCappedDecreaseFn_satisfiesModelDecrease`,
  `fullSpaceSecondOrderDecreaseFn_satisfiesModelDecrease_of_κS_eq_zero`,
  `measureReal_rarc_fullSpaceSecondOrder_convergence`,
  `measureReal_rarc_fullSpaceSecondOrder_convergence_of_κS_le`,
  `measureReal_rarc_lowRank_fullSpaceSecondOrder_convergence`,
  `exists_nontrivial_rarc_secondOrder_witness`.

## Formalization Notes

* In `\label{tmp-2022-1-14-4}` (`main.tex:1338-1340`), the union bound omits `1 -` on the first
  term; `exists_counterexample_fullSpace_deltaS_typo` refutes the printed formula, while the
  theorems below use `(1 - (9999 / 10000) ^ (r - 1) * (1 - 2 * exp (-l * εS² / C))) + δS₂`.
* When `κ_S > 0`, `fullSpaceSecondOrderDecreaseFn` decreases for large `α`;
  `fullSpaceSecondOrderCappedDecreaseFn` restores global monotonicity and agrees with
  `fullSpaceSecondOrderDecreaseFn` on `(0, α_max]` whenever `κ_S * α_max ≤ 4 S_max²`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_09734

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### 1. Deterministic spectral rank-`r` decomposition of symmetric matrices -/

private lemma inner_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, Aᵀ.toEuclideanLin v⟫_ℝ := by
  have h1 : ⟪A.toEuclideanLin u, v⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have h2 : ⟪u, Aᵀ.toEuclideanLin v⟫_ℝ = (Aᵀ *ᵥ v.ofLp) ⬝ᵥ u.ofLp := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma toEuclideanLin_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma dim_pos_of_symmRankDecomp {d r : ℕ} (hr : 1 ≤ r) {A : Matrix (Fin d) (Fin d) ℝ}
    (D : SymmRankDecomposition (r := r) A) : 0 < d := by
  by_contra h0
  have hd0 : d = 0 := by omega
  subst hd0
  have h := congrFun (congrFun D.hU_orth ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩)
    ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩
  simp [Matrix.mul_apply] at h

private lemma isHermitian_of_symmRankDecomp {d r : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (D : SymmRankDecomposition (r := r) A) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, D.hH_eq]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma norm_sq_transpose_mul_le_of_orth {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (y : EuclideanSpace ℝ (Fin d)) :
    ‖Uᵀ.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set z : EuclideanSpace ℝ (Fin r) := Uᵀ.toEuclideanLin y
  have hUz : ‖U.toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose, ← toEuclideanLin_mul, hU]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hinner : ⟪y, U.toEuclideanLin z⟫_ℝ = ‖z‖ ^ 2 := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_self_eq_norm_sq]
  have hsub := norm_sub_sq_real y (U.toEuclideanLin z)
  nlinarith [sq_nonneg ‖y - U.toEuclideanLin z‖]

private lemma inner_symmRankDecomp {d r : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (D : SymmRankDecomposition (r := r) A) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪y, A.toEuclideanLin y⟫_ℝ =
      ∑ i : Fin r, D.lam i * ((D.Uᵀ.toEuclideanLin y).ofLp i) ^ 2 := by
  conv_lhs => rw [D.hH_eq]
  rw [toEuclideanLin_mul (D.U * Matrix.diagonal D.lam) D.Uᵀ,
    toEuclideanLin_mul D.U (Matrix.diagonal D.lam), real_inner_comm,
    inner_toEuclideanLin_transpose, real_inner_comm, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec_diagonal]
  ring

private lemma rayleighQuotient_symmRankDecomp_col {d r : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (D : SymmRankDecomposition (r := r) A) (k : Fin r) :
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ D.U j k)
    u.ofLp ≠ 0 ∧ Matrix.rayleighQuotient A u.ofLp = D.lam k := by
  intro u
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    simpa [u, dotProduct, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun D.hU_orth k) k
  have hUTu : D.Uᵀ *ᵥ u.ofLp = Pi.single k (1 : ℝ) := by
    ext i
    simpa [u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply] using
      congrFun (congrFun D.hU_orth i) k
  have hAu : A *ᵥ u.ofLp = D.lam k • u.ofLp := by
    conv_lhs => rw [D.hH_eq]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUTu]
    ext j
    simp [u, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Pi.single_apply]
    ring
  refine ⟨fun h0 ↦ by simp [h0] at hu_dot, ?_⟩
  rw [Matrix.rayleighQuotient_def, hAu, dotProduct_smul, hu_dot, smul_eq_mul, mul_one, div_one]

private lemma exists_unit_eigenvector_eigenvaluesInc {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin d))) :
    ∃ y : EuclideanSpace ℝ (Fin d), ‖y‖ = 1 ∧
      ⟪y, A.toEuclideanLin y⟫_ℝ = hA.eigenvaluesInc i := by
  rw [Matrix.IsHermitian.eigenvaluesInc_def]
  set j : Fin d := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))) i.rev
  refine ⟨hA.eigenvectorBasis j, hA.eigenvectorBasis.orthonormal.1 j, ?_⟩
  have heig : A.toEuclideanLin (hA.eigenvectorBasis j) =
      (hA.eigenvalues j) • hA.eigenvectorBasis j := by
    ext a; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrFun (hA.mulVec_eigenvectorBasis j) a
  rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 j,
    one_pow, mul_one, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- For any rank-`r` spectral decomposition `D` (`1 ≤ r`) of `A` with `minSymmEigenvalue A < 0`,
the last stored eigenvalue `D.lam ⟨r - 1, _⟩` equals `minSymmEigenvalue A`. -/
theorem SymmRankDecomposition.lam_last_eq_minSymmEigenvalue_of_neg {d r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin d) (Fin d) ℝ} (D : SymmRankDecomposition (r := r) A)
    (hneg : minSymmEigenvalue A < 0) :
    D.lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = minSymmEigenvalue A := by
  have hd : 0 < d := dim_pos_of_symmRankDecomp hr D
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hA : A.IsHermitian := isHermitian_of_symmRankDecomp D
  set idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  have hge : minSymmEigenvalue A ≤ D.lam idxLast := by
    obtain ⟨hu_ne, hu_rq⟩ := rayleighQuotient_symmRankDecomp_col D idxLast
    rw [minSymmEigenvalue_eq_eigenvaluesInc hA hd, ← hu_rq]
    exact hA.eigenvaluesInc_zero_le_rayleighQuotient hu_ne
  obtain ⟨y, hy_norm, hy_eig⟩ := exists_unit_eigenvector_eigenvaluesInc hA ⟨0, by simpa using hd⟩
  rw [← minSymmEigenvalue_eq_eigenvaluesInc hA hd] at hy_eig
  set z : EuclideanSpace ℝ (Fin r) := D.Uᵀ.toEuclideanLin y
  have hz_le : ‖z‖ ^ 2 ≤ 1 := by
    simpa [hy_norm] using norm_sq_transpose_mul_le_of_orth D.hU_orth y
  have hsum_ge : D.lam idxLast * ‖z‖ ^ 2 ≤ minSymmEigenvalue A := by
    rw [← hy_eig, inner_symmRankDecomp D y, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (D.hlam_anti (Fin.mk_le_mk.mpr (by omega))) (sq_nonneg _)
  have hlam_neg : D.lam idxLast < 0 := by nlinarith [sq_nonneg ‖z‖]
  exact le_antisymm (by nlinarith) hge

/-- When `minSymmEigenvalue A < 0`, the ratio `κ_H = min 0 (λ₁ / λ_r)` is independent of the
choice of rank-`r` orthonormal spectral decomposition of `A`. -/
theorem SymmRankDecomposition.min_zero_div_eq {d r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin d) (Fin d) ℝ} (D₁ D₂ : SymmRankDecomposition (r := r) A)
    (hneg : minSymmEigenvalue A < 0) :
    let idx0 : Fin r := ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩
    let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
    min 0 (D₁.lam idx0 / D₁.lam idxLast) = min 0 (D₂.lam idx0 / D₂.lam idxLast) := by
  have hd : 0 < d := dim_pos_of_symmRankDecomp hr D₁
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hA : A.IsHermitian := isHermitian_of_symmRankDecomp D₁
  intro idx0 idxLast
  have hlast1 := D₁.lam_last_eq_minSymmEigenvalue_of_neg hr hneg
  have hlast2 := D₂.lam_last_eq_minSymmEigenvalue_of_neg hr hneg
  set idxTop : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set lamMax : ℝ := hA.eigenvaluesInc idxTop
  have htop_le : ∀ D : SymmRankDecomposition (r := r) A, D.lam idx0 ≤ lamMax := fun D ↦ by
    obtain ⟨hu_ne, hu_rq⟩ := rayleighQuotient_symmRankDecomp_col D idx0
    exact hu_rq ▸ hA.rayleighQuotient_le_eigenvaluesInc_last hu_ne
  by_cases hpos : 0 < lamMax
  · have htop_eq : ∀ D : SymmRankDecomposition (r := r) A, D.lam idx0 = lamMax := fun D ↦ by
      obtain ⟨y, hy_norm, hy_eig⟩ := exists_unit_eigenvector_eigenvaluesInc hA idxTop
      set z : EuclideanSpace ℝ (Fin r) := D.Uᵀ.toEuclideanLin y
      have hz_le : ‖z‖ ^ 2 ≤ 1 := by
        simpa [hy_norm] using norm_sq_transpose_mul_le_of_orth D.hU_orth y
      have hsum_le : lamMax ≤ D.lam idx0 * ‖z‖ ^ 2 := by
        rw [show lamMax = ⟪y, A.toEuclideanLin y⟫_ℝ from hy_eig.symm, inner_symmRankDecomp D y,
          EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (D.hlam_anti (Fin.mk_le_mk.mpr (Nat.zero_le _)))
          (sq_nonneg _)
      have h0 : 0 < D.lam idx0 := by nlinarith [sq_nonneg ‖z‖]
      exact le_antisymm (htop_le D) (by nlinarith)
    rw [htop_eq D₁, htop_eq D₂, hlast1, hlast2]
  · push Not at hpos
    rw [min_eq_left (div_nonneg_of_nonpos ((htop_le D₁).trans hpos) (hlast1.symm ▸ hneg.le)),
      min_eq_left (div_nonneg_of_nonpos ((htop_le D₂).trans hpos) (hlast2.symm ▸ hneg.le))]

/-- Every symmetric `d × d` real matrix `A` with `A.rank ≤ r ≤ d` admits an orthonormal
rank-`r` spectral decomposition `SymmRankDecomposition (r := r) A`. -/
theorem exists_symmRankDecomposition_of_rank_le {d r : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (hrank : A.rank ≤ r) (hrd : r ≤ d) :
    Nonempty (SymmRankDecomposition (r := r) A) := by
  classical
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  let V : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let ev : Fin d → ℝ := hH.eigenvalues
  have hV_orth : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hA_spec : A = V * Matrix.diagonal ev * Vᵀ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hH.spectral_theorem
  let nz : Finset (Fin d) := Finset.univ.filter fun i ↦ ev i ≠ 0
  have hnz_card : nz.card = A.rank := by
    rw [hH.rank_eq_rank_diagonal, Matrix.rank_diagonal]; simp [nz, ev, Fintype.card_subtype]
  have hcompl_card : r - nz.card ≤ nzᶜ.card := by
    have hsum := Finset.card_add_card_compl nz; rw [Fintype.card_fin] at hsum; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcompl_card
  let S : Finset (Fin d) := nz ∪ T
  have hS_card : S.card = r := by
    have hdisj : Disjoint nz T :=
      Finset.disjoint_left.mpr fun x hxz hxT ↦ (Finset.mem_compl.mp (hT_sub hxT)) hxz
    rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega
  let e₀ : Fin r ≃ {i : Fin d // i ∈ S} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let π : Equiv.Perm (Fin r) := Tuple.sortDesc fun k : Fin r ↦ ev (e₀ k).1
  let σ : Fin r → Fin d := fun k ↦ (e₀ (π k)).1
  have hσ_inj : Function.Injective σ :=
    Subtype.val_injective.comp (e₀.injective.comp π.injective)
  refine ⟨⟨Matrix.of fun i k ↦ V i (σ k), fun k ↦ ev (σ k), ?_,
    Tuple.antitone_sortDesc (fun k : Fin r ↦ ev (e₀ k).1), ?_⟩⟩
  · ext k₁ k₂
    simpa [Matrix.mul_apply, Matrix.one_apply, hσ_inj.eq_iff] using
      congrFun (congrFun hV_orth (σ k₁)) (σ k₂)
  · rw [hA_spec]; ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    symm
    calc ∑ k : Fin r, V i (σ k) * ev (σ k) * V j (σ k)
        = ∑ x : {m : Fin d // m ∈ S}, V i x.1 * ev x.1 * V j x.1 :=
          Fintype.sum_equiv (π.trans e₀) _ _ fun _ ↦ rfl
      _ = ∑ m ∈ S, V i m * ev m * V j m :=
          Finset.sum_coe_sort S (fun m ↦ V i m * ev m * V j m)
      _ = ∑ m : Fin d, V i m * ev m * V j m := by
          refine Finset.sum_subset (Finset.subset_univ S) fun m _ hm ↦ ?_
          have hev0 : ev m = 0 := by simpa [nz] using fun hc ↦ hm (Finset.mem_union_left T hc)
          simp [hev0]

/-- Every symmetric `d × d` real matrix `A` with `1 ≤ d` and `minSymmEigenvalue A < 0` has
`1 ≤ A.rank ≤ d` and admits a rank-`A.rank` spectral decomposition whose last eigenvalue equals
`minSymmEigenvalue A`. -/
theorem exists_symmRankDecomposition_of_minSymmEigenvalue_lt {d : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hneg : minSymmEigenvalue A < 0) :
    ∃ (hpos : 1 ≤ A.rank), A.rank ≤ d ∧
      ∃ D : SymmRankDecomposition (r := A.rank) A,
        D.lam ⟨A.rank - 1, Nat.sub_lt hpos zero_lt_one⟩ = minSymmEigenvalue A := by
  have hpos : 1 ≤ A.rank := by
    by_contra h0
    obtain ⟨D⟩ := exists_symmRankDecomposition_of_rank_le hA (by omega : A.rank ≤ 0) (Nat.zero_le d)
    have hA0 : A = 0 := by rw [D.hH_eq]; ext i j; simp [Matrix.mul_apply]
    have hH0 : (0 : Matrix (Fin d) (Fin d) ℝ).IsHermitian := by simp [Matrix.IsHermitian]
    have hd_pos : 0 < d := Nat.lt_of_lt_of_le zero_lt_one hd
    obtain ⟨y, _, hy⟩ := exists_unit_eigenvector_eigenvaluesInc hH0 ⟨0, by simpa using hd_pos⟩
    rw [← minSymmEigenvalue_eq_eigenvaluesInc hH0 hd_pos] at hy
    rw [hA0, ← hy] at hneg; simp at hneg
  obtain ⟨D⟩ := exists_symmRankDecomposition_of_rank_le hA le_rfl A.rank_le_height
  exact ⟨hpos, A.rank_le_height, D, D.lam_last_eq_minSymmEigenvalue_of_neg hpos hneg⟩

/-! ### 2. Measurability and Assumption 2.1 -/

private def fullSpaceTrueSet {l d : ℕ} (r : ℕ) (hr : 1 ≤ r) (εS sMax : ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin l) (Fin d) ℝ) :=
  {p | ‖p.2‖ ≤ sMax ∧
    ∃ D : SymmRankDecomposition (r := r) p.1,
      let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
      let w : Fin r → EuclideanSpace ℝ (Fin l) :=
        fun i ↦ p.2.toEuclideanLin (WithLp.toLp 2 (fun j ↦ D.U j i))
      (1 - εS ≤ ‖w idxLast‖ ^ 2 ∧ ‖w idxLast‖ ^ 2 ≤ 1 + εS) ∧
        ∀ i : Fin r, i ≠ idxLast → ⟪w i, w idxLast⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)}

private lemma continuous_hessianMatrix {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (hessianMatrix f) := by
  have hgrad : ContDiff ℝ 1 (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hf.fderiv_right (by norm_num))
  have hhess : Continuous (TauCeti.hessianOperator f) := by
    have heq : TauCeti.hessianOperator f = fderiv ℝ (gradient f) :=
      funext fun x ↦ (TauCeti.fderiv_gradient f x).symm
    exact heq ▸ hgrad.continuous_fderiv one_ne_zero
  have hlin : Continuous (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearMap
  have hcomp : hessianMatrix f =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm ∘ TauCeti.hessianOperator f :=
    funext fun x ↦ hessianMatrix_def f x
  rw [hcomp]
  exact hlin.comp hhess

private lemma abs_entry_le_sum_abs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m)
    (b : Fin n) : |A a b| ≤ ∑ a' : Fin m, ∑ b' : Fin n, |A a' b'| :=
  (Finset.single_le_sum (f := fun b' ↦ |A a b'|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a' ↦ ∑ b' : Fin n, |A a' b'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))

private lemma measurableSet_fullSpaceTrueSet {l d : ℕ} (r : ℕ) (hr : 1 ≤ r) (εS sMax : ℝ) :
    MeasurableSet (fullSpaceTrueSet (l := l) (d := d) r hr εS sMax) := by
  let Q := (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin l) (Fin d) ℝ) ×
    (Matrix (Fin d) (Fin r) ℝ × (Fin r → ℝ))
  let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  let wFn : Q → Fin r → EuclideanSpace ℝ (Fin l) :=
    fun q i ↦ q.1.2.toEuclideanLin (WithLp.toLp 2 (fun j ↦ q.2.1 j i))
  have hw_cont : ∀ i : Fin r, Continuous fun q : Q ↦ wFn q i := fun i ↦ by
    have hcomp : (fun q : Q ↦ wFn q i) =
        (WithLp.toLp 2) ∘ fun q a ↦ ∑ j : Fin d, q.1.2 a j * q.2.1 j i := by
      funext q; apply WithLp.ofLp_injective 2; ext a
      simp [wFn, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hcomp]
    exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  let closedRel : Set Q :=
    {q | ‖q.1.2‖ ≤ sMax ∧ q.2.1ᵀ * q.2.1 = 1 ∧ (∀ i j : Fin r, i ≤ j → q.2.2 j ≤ q.2.2 i) ∧
      q.1.1 = q.2.1 * Matrix.diagonal q.2.2 * q.2.1ᵀ ∧
      (1 - εS ≤ ‖wFn q idxLast‖ ^ 2 ∧ ‖wFn q idxLast‖ ^ 2 ≤ 1 + εS) ∧
      ∀ i : Fin r, i ≠ idxLast → ⟪wFn q i, wFn q idxLast⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)}
  have hclosed : IsClosed closedRel := by
    have hU : Continuous (fun q : Q ↦ q.2.1) := continuous_fst.comp continuous_snd
    have hUT : Continuous (fun q : Q ↦ q.2.1ᵀ) :=
      continuous_matrix fun i j ↦ (continuous_apply_apply j i).comp hU
    have hD : Continuous (fun q : Q ↦ Matrix.diagonal q.2.2) :=
      continuous_matrix fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq]; fun_prop
        · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const
    have h3 : IsClosed {q : Q | ∀ i j : Fin r, i ≤ j → q.2.2 j ≤ q.2.2 i} := by
      rw [show {q : Q | ∀ i j : Fin r, i ≤ j → q.2.2 j ≤ q.2.2 i} =
          ⋂ i : Fin r, ⋂ j : Fin r, ⋂ (_ : i ≤ j), {q : Q | q.2.2 j ≤ q.2.2 i} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (by fun_prop) (by fun_prop)
    have h6 : IsClosed {q : Q | ∀ i : Fin r, i ≠ idxLast →
        ⟪wFn q i, wFn q idxLast⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)} := by
      rw [show {q : Q | ∀ i : Fin r, i ≠ idxLast →
          ⟪wFn q i, wFn q idxLast⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)} =
          ⋂ i : Fin r, ⋂ (_ : i ≠ idxLast),
            {q : Q | ⟪wFn q i, wFn q idxLast⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_le (((hw_cont i).inner (hw_cont idxLast)).pow 2) continuous_const
    exact (isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_fst))
      continuous_const).inter ((isClosed_eq (hUT.matrix_mul hU) continuous_const).inter
        (h3.inter ((isClosed_eq (continuous_fst.comp continuous_fst)
          ((hU.matrix_mul hD).matrix_mul hUT)).inter
          (((isClosed_le continuous_const ((hw_cont idxLast).norm.pow 2)).inter
            (isClosed_le ((hw_cont idxLast).norm.pow 2) continuous_const)).inter h6))))
  let box : ℕ → Set Q := fun N ↦
    ((Set.univ.pi fun _ : Fin d ↦ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-(N : ℝ)) (N : ℝ)) ×ˢ
      (Set.univ.pi fun _ : Fin l ↦ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-(N : ℝ)) (N : ℝ))) ×ˢ
    ((Set.univ.pi fun _ : Fin d ↦ Set.univ.pi fun _ : Fin r ↦ Set.Icc (-1 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : Fin r ↦
        Set.Icc (-((d : ℝ) ^ 2 * (N : ℝ))) ((d : ℝ) ^ 2 * (N : ℝ))))
  have hbox_compact : ∀ N, IsCompact (box N) := fun N ↦
    ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hunion : fullSpaceTrueSet (l := l) (d := d) r hr εS sMax =
      ⋃ N : ℕ, Prod.fst '' (box N ∩ closedRel) := by
    ext ⟨H, S⟩
    constructor
    · rintro ⟨hS_le, D, hw_norm, hw_orth⟩
      let M : ℝ := (∑ a : Fin d, ∑ b : Fin d, |H a b|) + (∑ a : Fin l, ∑ b : Fin d, |S a b|)
      let N : ℕ := Nat.ceil M
      have hH_le : ∀ a b, |H a b| ≤ (N : ℝ) := fun a b ↦
        ((abs_entry_le_sum_abs H a b).trans (le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).trans
          (Nat.le_ceil M)
      have hS_coord : ∀ a b, |S a b| ≤ (N : ℝ) := fun a b ↦
        ((abs_entry_le_sum_abs S a b).trans (le_add_of_nonneg_left
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).trans
          (Nat.le_ceil M)
      have hU_coord : ∀ a k, |D.U a k| ≤ 1 := fun a k ↦ by
        have h := congrFun (congrFun D.hU_orth k) k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
        have hle := Finset.single_le_sum (fun a' _ ↦ mul_self_nonneg (D.U a' k)) (Finset.mem_univ a)
        nlinarith [sq_abs (D.U a k), abs_nonneg (D.U a k)]
      have hlam_coord : ∀ k, |D.lam k| ≤ (d : ℝ) ^ 2 * (N : ℝ) := fun k ↦ by
        have hdiag : D.Uᵀ * H * D.U = Matrix.diagonal D.lam := by
          calc D.Uᵀ * H * D.U = D.Uᵀ * (D.U * Matrix.diagonal D.lam * D.Uᵀ) * D.U := by
                congr 2; exact D.hH_eq
            _ = (D.Uᵀ * D.U) * Matrix.diagonal D.lam * (D.Uᵀ * D.U) := by simp [Matrix.mul_assoc]
            _ = Matrix.diagonal D.lam := by rw [D.hU_orth, Matrix.one_mul, Matrix.mul_one]
        have hk := congrFun (congrFun hdiag k) k
        simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.transpose_apply] at hk
        rw [← hk]
        calc |∑ b : Fin d, (∑ a : Fin d, D.U a k * H a b) * D.U b k|
            ≤ ∑ b : Fin d, |(∑ a : Fin d, D.U a k * H a b) * D.U b k| :=
              Finset.abs_sum_le_sum_abs ..
          _ ≤ ∑ b : Fin d, ∑ a : Fin d, (N : ℝ) := Finset.sum_le_sum fun b _ ↦ by
              rw [abs_mul]
              have hin : |∑ a : Fin d, D.U a k * H a b| ≤ ∑ a : Fin d, (N : ℝ) :=
                (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ ↦ by
                  rw [abs_mul]; exact (mul_le_mul (hU_coord a k) (hH_le a b) (abs_nonneg _)
                    zero_le_one).trans_eq (one_mul _))
              exact (mul_le_mul hin (hU_coord b k) (abs_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg N)).trans_eq (mul_one _)
          _ = (d : ℝ) ^ 2 * (N : ℝ) := by simp [Finset.sum_const]; ring
      exact mem_iUnion.mpr ⟨N, ((H, S), (D.U, D.lam)),
        ⟨⟨⟨fun a _ b _ ↦ abs_le.mp (hH_le a b), fun a _ b _ ↦ abs_le.mp (hS_coord a b)⟩,
          ⟨fun a _ k _ ↦ abs_le.mp (hU_coord a k), fun k _ ↦ abs_le.mp (hlam_coord k)⟩⟩,
          ⟨hS_le, D.hU_orth, fun _ _ hij ↦ D.hlam_anti hij, D.hH_eq, hw_norm, hw_orth⟩⟩, rfl⟩
    · rintro ⟨_, ⟨N, rfl⟩, ⟨⟨H', S'⟩, ⟨U, lam⟩⟩, ⟨_, hS_le, hU, hanti, hH, hw_norm, hw_orth⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨hS_le, ⟨U, lam, hU, fun _ _ hij ↦ hanti _ _ hij, hH⟩, hw_norm, hw_orth⟩
  rw [hunion]
  exact MeasurableSet.iUnion fun N ↦
    ((hbox_compact N).inter_right hclosed).image continuous_fst |>.isClosed.measurableSet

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

/-- **Assumption 2.1 for full-space second-order true iterations (`\label{tmp-2022-1-14-5}`,
with corrected complement in `\label{tmp-2022-1-14-4}`):** for `1 ≤ l`, `1 ≤ r ≤ d`,
`εS ∈ (0, 1)`, `0 < δS₂`, `f` `C²` with `rank(∇²f(x_k)) ≤ r`, and
`δS = (1 - (9999 / 10000) ^ (r - 1) * (1 - 2 * exp (-l * εS² / gaussianNormConst))) + δS₂ < 1`,
second-order R-ARC with scaled Gaussian sketches satisfies `SatisfiesTrueProbAssumption` with
parameter `δS` and `sMax = 1 + √(d / l) + √(2 * log (1 / δS₂) / l)`. -/
theorem IsRARCSecondOrderExecution.satisfiesTrueProbAssumption_fullSpace
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {l d r : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {cfg : GenericAlgConfig d}
    {κT κS εS δS₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {ℱ : ℕ → MeasurableSpace Ω} {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ}
    {sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    (hl : 1 ≤ l) (hr : 1 ≤ r) (hrd : r ≤ d)
    (hεS0 : 0 < εS) (hεS1 : εS < 1) (hδS₂ : 0 < δS₂)
    (hf : ContDiff ℝ 2 f) (hrank : ∀ k ω, (hessianMatrix f (x k ω)).rank ≤ r)
    (hexec : IsRARCSecondOrderExecution P cfg κT κS
      (Matrix.scaledGaussianMatrixMeasure l d) f ℱ S sHat x α)
    (hδS_lt :
      (1 - (9999 / 10000 : ℝ) ^ (r - 1) *
        (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + δS₂ < 1) :
    SatisfiesTrueProbAssumption P ℱ
      (fun k ω ↦ IsFullSpaceSecondOrderTrueIter f (x k ω) (S k ω) r hr εS
        (1 + Real.sqrt ((d : ℝ) / (l : ℝ)) +
          Real.sqrt (2 * Real.log (1 / δS₂) / (l : ℝ))))
      ((1 - (9999 / 10000 : ℝ) ^ (r - 1) *
        (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + δS₂) := by
  set sMax : ℝ := 1 + Real.sqrt ((d : ℝ) / (l : ℝ)) +
    Real.sqrt (2 * Real.log (1 / δS₂) / (l : ℝ))
  set δS : ℝ := (1 - (9999 / 10000 : ℝ) ^ (r - 1) *
    (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + δS₂
  have hδS_pos : 0 < δS := by
    have hpow : (9999 / 10000 : ℝ) ^ (r - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : 1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst) ≤ 1 := by
      linarith [Real.exp_pos (-(l : ℝ) * εS ^ 2 / gaussianNormConst)]
    have hfac : (9999 / 10000 : ℝ) ^ (r - 1) *
        (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by linarith)
    dsimp only [δS]; linarith
  have hG_meas := measurableSet_fullSpaceTrueSet (l := l) (d := d) r hr εS sMax
  have hH_cont := continuous_hessianMatrix hf
  have hslice : ∀ k ω, 1 - δS ≤ (Matrix.scaledGaussianMatrixMeasure l d).real
      {M | (hessianMatrix f (x k ω), M) ∈ fullSpaceTrueSet r hr εS sMax} := fun k ω ↦ by
    set μ := Matrix.scaledGaussianMatrixMeasure l d
    have hS_id : IsScaledGaussianLaw (id : Matrix (Fin l) (Fin d) ℝ → Matrix (Fin l) (Fin d) ℝ)
        μ := isScaledGaussianLaw_iff.mpr ⟨hl, ⟨aemeasurable_id, Measure.map_id⟩⟩
    obtain ⟨D⟩ := exists_symmRankDecomposition_of_rank_le
      (isSymm_hessianMatrix hf.contDiffAt) (hrank k ω) hrd
    let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
    let w : Fin r → Matrix (Fin l) (Fin d) ℝ → EuclideanSpace ℝ (Fin l) :=
      fun i M ↦ M.toEuclideanLin (WithLp.toLp 2 (fun j ↦ D.U j i))
    let E₁ : Set (Matrix (Fin l) (Fin d) ℝ) := {M | ‖M‖ ≤ sMax}
    let E₂ : Set (Matrix (Fin l) (Fin d) ℝ) :=
      {M | |‖w idxLast M‖ ^ 2 - 1| ≤ εS} ∩
        {M | ∀ i : Fin r, i ≠ idxLast → ⟪w i M, w idxLast M⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)}
    have hE₁ : 1 - δS₂ ≤ μ.real E₁ := measureReal_opNorm_scaledGaussian_le hS_id hδS₂
    have hE₂ : (9999 / 10000 : ℝ) ^ (r - 1) *
        (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst)) ≤ μ.real E₂ :=
      measureReal_norm_and_inner_sq_scaledGaussianCols hr hS_id D.hU_orth hεS0 hεS1
    have hE₂_meas : MeasurableSet E₂ := by
      have hw_m : ∀ i : Fin r, Continuous (w i) := fun i ↦ by
        have hcomp : w i = (WithLp.toLp 2) ∘ fun M a ↦ ∑ j : Fin d, M a j * D.U j i := by
          funext M; apply WithLp.ofLp_injective 2; ext a
          simp [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [hcomp]
        exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)
      refine (measurableSet_le (((hw_m idxLast).norm.pow 2).sub continuous_const).abs.measurable
        measurable_const).inter ?_
      rw [show {M | ∀ i : Fin r, i ≠ idxLast →
          ⟪w i M, w idxLast M⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)} =
          ⋂ i : Fin r, ⋂ (_ : i ≠ idxLast),
            {M | ⟪w i M, w idxLast M⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)} by ext; simp]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (((hw_m i).inner (hw_m idxLast)).pow 2).measurable measurable_const
    have hsub : E₁ ∩ E₂ ⊆ {M | (hessianMatrix f (x k ω), M) ∈ fullSpaceTrueSet r hr εS sMax} := by
      rintro M ⟨hM1, hM2a, hM2b⟩
      have habs := abs_sub_le_iff.mp (show |‖w idxLast M‖ ^ 2 - 1| ≤ εS from hM2a)
      exact ⟨hM1, D, ⟨by linarith, by linarith⟩, hM2b⟩
    have hadd := measureReal_union_add_inter (μ := μ) (s := E₁) hE₂_meas
    have hle1 : μ.real (E₁ ∪ E₂) ≤ 1 := by
      calc μ.real (E₁ ∪ E₂) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp
    exact (show 1 - δS ≤ μ.real (E₁ ∩ E₂) by dsimp only [δS]; linarith).trans
      (measureReal_mono hsub)
  rw [satisfiesTrueProbAssumption_iff]
  refine ⟨hδS_pos, hδS_lt, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hset_eq : {ω | IsFullSpaceSecondOrderTrueIter f (x k ω) (S k ω) r hr εS sMax} =
        (fun ω ↦ (hessianMatrix f (x k ω), S k ω)) ⁻¹' fullSpaceTrueSet r hr εS sMax := by
      ext ω; exact isFullSpaceSecondOrderTrueIter_iff
    rw [hset_eq]
    exact hG_meas.preimage
      ((@Measurable.mono _ _ (ℱ k) (ℱ (k + 1)) _ _ _
        (hH_cont.measurable.comp (hexec.hgen.hx_meas k))
        (hexec.hgen.hℱ_mono k) le_rfl).prodMk (hexec.hS_meas k))
  · have hind_eq : trueIndicator (fun k ω ↦ IsFullSpaceSecondOrderTrueIter f (x k ω) (S k ω) r hr
        εS sMax) k =
        Set.indicator {ω | (hessianMatrix f (x k ω), S k ω) ∈ fullSpaceTrueSet r hr εS sMax}
          (fun _ ↦ (1 : ℝ)) := by
      funext ω
      by_cases h : IsFullSpaceSecondOrderTrueIter f (x k ω) (S k ω) r hr εS sMax
      · rw [trueIndicator_of_true h, Set.indicator_of_mem (isFullSpaceSecondOrderTrueIter_iff.mp h)]
      · rw [trueIndicator_of_false h, Set.indicator_of_notMem
          (mt isFullSpaceSecondOrderTrueIter_iff.mpr h)]
    rw [hind_eq]
    exact ae_le_condExp_indicator_of_indep (hexec.hgen.hℱ_le k)
      (hH_cont.measurable.comp (hexec.hgen.hx_meas k))
      (@Measurable.mono _ _ (ℱ (k + 1)) mΩ _ _ _ (hexec.hS_meas k)
        (hexec.hgen.hℱ_le (k + 1)) le_rfl)
      (hexec.hS_law k) (hexec.hS_indep k) hG_meas (hslice k)

/-- **Counterexample to the omitted complement in `\label{tmp-2022-1-14-4}`
(`main.tex:1338-1340`):** for any `C ≥ 1`, the printed formula
`(9999 / 10000) ^ (r - 1) * (1 - 2 * exp (-l * εS² / C)) + δS₂` is negative at
`(1, 1, 1 / 100, 1 / 16)` (yielding `1 - δS > 1`, impossible for any probability),
and exceeds `1` at `(1, l, 1 / 2, 1 / 16)` for large `l`. -/
theorem exists_counterexample_fullSpace_deltaS_typo (C : ℝ) (hC : 1 ≤ C) :
    let printedDeltaS : ℕ → ℕ → ℝ → ℝ → ℝ := fun r l εS δS₂ ↦
      (9999 / 10000 : ℝ) ^ (r - 1) * (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / C)) + δS₂
    (printedDeltaS 1 1 (1 / 100) (1 / 16) < 1 ∧
      printedDeltaS 1 1 (1 / 100) (1 / 16) < 0 ∧
      ∀ E : Set (Matrix (Fin 1) (Fin 1) ℝ),
        ¬ (1 - printedDeltaS 1 1 (1 / 100) (1 / 16) ≤
          (Matrix.scaledGaussianMatrixMeasure 1 1).real E)) ∧
    (∃ l : ℕ, 1 ≤ l ∧ 1 < printedDeltaS 1 l (1 / 2) (1 / 16)) := by
  intro printedDeltaS
  have hneg : printedDeltaS 1 1 (1 / 100) (1 / 16) < 0 := by
    have hdiv : (1 / 10000 : ℝ) / C ≤ 1 / 10000 := div_le_self (by norm_num) hC
    have harg : (-1 / 10000 : ℝ) ≤ -(1 : ℝ) * (1 / 100 : ℝ) ^ 2 / C := by
      have heq : -(1 : ℝ) * (1 / 100 : ℝ) ^ 2 / C = -((1 / 10000 : ℝ) / C) := by ring
      linarith
    have hexp : (9999 / 10000 : ℝ) ≤ Real.exp (-(1 : ℝ) * (1 / 100 : ℝ) ^ 2 / C) :=
      (show (9999 / 10000 : ℝ) = (-1 / 10000 : ℝ) + 1 by norm_num).le.trans
        ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr harg))
    dsimp only [printedDeltaS]; norm_num at hexp ⊢; linarith
  refine ⟨⟨by linarith, hneg, fun E hle ↦ ?_⟩, ⟨max 1 (Nat.ceil (24 * C)), le_max_left _ _, ?_⟩⟩
  · have hle1 : (Matrix.scaledGaussianMatrixMeasure 1 1).real E ≤ 1 := by
      calc (Matrix.scaledGaussianMatrixMeasure 1 1).real E
          ≤ (Matrix.scaledGaussianMatrixMeasure 1 1).real Set.univ :=
            measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp
    linarith
  · set l : ℕ := max 1 (Nat.ceil (24 * C))
    have hl_ge : 24 * C ≤ (l : ℝ) :=
      (Nat.le_ceil (24 * C)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (24 * C)))
    have harg : -(l : ℝ) * (1 / 2 : ℝ) ^ 2 / C ≤ -6 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < C)]; linarith
    have hexp6 : (64 : ℝ) ≤ Real.exp 6 := by
      have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6
      rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
    have hexp : Real.exp (-(l : ℝ) * (1 / 2 : ℝ) ^ 2 / C) ≤ 1 / 64 := by
      calc Real.exp (-(l : ℝ) * (1 / 2 : ℝ) ^ 2 / C) ≤ Real.exp (-6 : ℝ) := Real.exp_le_exp.mpr harg
        _ = (Real.exp 6)⁻¹ := Real.exp_neg 6
        _ ≤ 1 / 64 := by rw [one_div]; exact inv_anti₀ (by norm_num) hexp6
    dsimp only [printedDeltaS]; norm_num at hexp ⊢; linarith

/-! ### 3. Sketched negative curvature and curvature factor -/

/-- Remark (`main.tex:1432-1434`, negative semidefinite case): if `λ₁ ≤ 0` and `λ_r < 0` with
`εS < 1`, then `κ_H = min 0 (λ₁ / λ_r) = 0` and `curvatureFactorM εS r l κ_H = 1 - εS > 0`. -/
theorem curvatureFactorM_pos_of_lamTop_le_zero {εS lam₁ lamR : ℝ} {r l : ℕ}
    (hεS1 : εS < 1) (hlam₁ : lam₁ ≤ 0) (hlamR : lamR < 0) :
    min 0 (lam₁ / lamR) = 0 ∧
      curvatureFactorM εS r l (min 0 (lam₁ / lamR)) = 1 - εS ∧
      0 < curvatureFactorM εS r l (min 0 (lam₁ / lamR)) := by
  have hmin : min 0 (lam₁ / lamR) = 0 := min_eq_left (div_nonneg_of_nonpos hlam₁ hlamR.le)
  rw [hmin, curvatureFactorM_def, mul_zero, add_zero]
  exact ⟨rfl, rfl, sub_pos.mpr hεS1⟩

/-- Remark (`main.tex:1432-1434`, indefinite case): if `λ₁ > 0`, `λ_r < 0`, `εS ∈ (0, 1)`, and
`|λ₁ / λ_r| * ((r - 1) / l) ≤ (1 - εS)² / (16 * (1 + εS))`, then
`0 ≤ curvatureFactorM εS r l (min 0 (λ₁ / λ_r))`. -/
theorem curvatureFactorM_nonneg_of_cond_le {εS lam₁ lamR : ℝ} {r l : ℕ}
    (hεS0 : 0 < εS) (hεS1 : εS < 1) (hlam₁ : 0 < lam₁) (hlamR : lamR < 0)
    (hcond : |lam₁ / lamR| * (((r - 1 : ℕ) : ℝ) / (l : ℝ)) ≤ (1 - εS) ^ 2 / (16 * (1 + εS))) :
    0 ≤ curvatureFactorM εS r l (min 0 (lam₁ / lamR)) := by
  have hdiv_neg : lam₁ / lamR < 0 := div_neg_of_pos_of_neg hlam₁ hlamR
  rw [min_eq_right hdiv_neg.le, curvatureFactorM_def]
  have h1m : 0 < 1 - εS := sub_pos.mpr hεS1
  have h1p : 0 < 1 + εS := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcond
    (show (0 : ℝ) ≤ 16 * (1 + εS) / (1 - εS) by positivity)
  have hcancel : (16 * (1 + εS) / (1 - εS)) * ((1 - εS) ^ 2 / (16 * (1 + εS))) = 1 - εS := by
    field_simp [h1m.ne', h1p.ne']
  rw [abs_of_neg hdiv_neg, hcancel] at hmul
  have hlhs : 16 * (((r - 1 : ℕ) : ℝ) / (l : ℝ)) * ((1 + εS) / (1 - εS)) * (lam₁ / lamR) =
      -((16 * (1 + εS) / (1 - εS)) * (-(lam₁ / lamR) * (((r - 1 : ℕ) : ℝ) / (l : ℝ)))) := by ring
  linarith

private lemma minSymmEigenvalue_sketched_of_symmRankDecomp {l d r : ℕ}
    (hl : 1 ≤ l) (hr : 1 ≤ r) {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin l) (Fin d) ℝ} {εS εH : ℝ} (hεS0 : 0 < εS) (hεS1 : εS < 1) (hεH : 0 < εH)
    (D : SymmRankDecomposition (r := r) (hessianMatrix f x))
    (hneg : minSymmEigenvalue (hessianMatrix f x) < -εH)
    (hw_norm : let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
      1 - εS ≤ ‖S.toEuclideanLin (WithLp.toLp 2 (fun j ↦ D.U j idxLast))‖ ^ 2)
    (hw_orth : let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
      ∀ i : Fin r, i ≠ idxLast →
        ⟪S.toEuclideanLin (WithLp.toLp 2 (fun j ↦ D.U j i)),
          S.toEuclideanLin (WithLp.toLp 2 (fun j ↦ D.U j idxLast))⟫_ℝ ^ 2 ≤
          16 * (l : ℝ)⁻¹ * (1 + εS))
    (hm : 0 ≤ curvatureFactorM εS r l
      (min 0 (D.lam ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩ /
        D.lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩))) :
    let idx0 : Fin r := ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩
    let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
    let m : ℝ := curvatureFactorM εS r l (min 0 (D.lam idx0 / D.lam idxLast))
    minSymmEigenvalue (S * hessianMatrix f x * Sᵀ) ≤ -εH * m ∧
      (0 < m → minSymmEigenvalue (S * hessianMatrix f x * Sᵀ) < -εH * m) := by
  classical
  have hl_pos : 0 < l := Nat.lt_of_lt_of_le zero_lt_one hl
  have : Nonempty (Fin l) := ⟨⟨0, hl_pos⟩⟩
  intro idx0 idxLast m
  have h1m : 0 < 1 - εS := sub_pos.mpr hεS1
  have hlamR_lt : D.lam idxLast < -εH :=
    (D.lam_last_eq_minSymmEigenvalue_of_neg hr (by linarith)).symm ▸ hneg
  have hlamR_neg : D.lam idxLast < 0 := by linarith
  let w : Fin r → EuclideanSpace ℝ (Fin l) :=
    fun i ↦ S.toEuclideanLin (WithLp.toLp 2 (fun j ↦ D.U j i))
  have hSHS_herm : (S * hessianMatrix f x * Sᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, D.hH_eq]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hw_pos : 0 < ‖w idxLast‖ ^ 2 := lt_of_lt_of_le h1m hw_norm
  have hw_ne : (w idxLast).ofLp ≠ 0 := fun h0 ↦ by
    have : w idxLast = 0 := WithLp.ofLp_injective 2 h0
    rw [this, norm_zero, zero_pow two_ne_zero] at hw_pos; exact lt_irrefl 0 hw_pos
  have hquad : ⟪(S * hessianMatrix f x * Sᵀ).toEuclideanLin (w idxLast), w idxLast⟫_ℝ =
      ∑ i : Fin r, D.lam i * ⟪w i, w idxLast⟫_ℝ ^ 2 := by
    have hfac : S * hessianMatrix f x * Sᵀ = (S * D.U) * Matrix.diagonal D.lam * (S * D.U)ᵀ := by
      conv_lhs => rw [D.hH_eq]
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hfac, toEuclideanLin_mul, toEuclideanLin_mul, inner_toEuclideanLin_transpose]
    set z : EuclideanSpace ℝ (Fin r) := (S * D.U)ᵀ.toEuclideanLin (w idxLast)
    have hz_eq : ∀ i : Fin r, z.ofLp i = ⟪w i, w idxLast⟫_ℝ := fun i ↦ by
      simp only [z, w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hz_eq i]; ring
  have hrq : minSymmEigenvalue (S * hessianMatrix f x * Sᵀ) ≤
      ‖w idxLast‖ ^ 2 * D.lam idxLast +
        (∑ i ∈ Finset.univ.erase idxLast, D.lam i * ⟪w i, w idxLast⟫_ℝ ^ 2) / ‖w idxLast‖ ^ 2 := by
    rw [minSymmEigenvalue_eq_eigenvaluesInc hSHS_herm hl_pos]
    refine (hSHS_herm.eigenvaluesInc_zero_le_rayleighQuotient hw_ne).trans_eq ?_
    rw [Matrix.rayleighQuotient_eq_re_inner_div_sq_norm, RCLike.re_to_real, hquad,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ idxLast), real_inner_self_eq_norm_sq, add_div]
    congr 1; field_simp [hw_pos.ne']
  have hterm1 : ‖w idxLast‖ ^ 2 * D.lam idxLast ≤ (1 - εS) * D.lam idxLast :=
    mul_le_mul_of_nonpos_right hw_norm hlamR_neg.le
  by_cases htop : D.lam idx0 ≤ 0
  · have hrest : ∑ i ∈ Finset.univ.erase idxLast, D.lam i * ⟪w i, w idxLast⟫_ℝ ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg
        ((D.hlam_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans htop) (sq_nonneg _)
    have hm_eq := (curvatureFactorM_pos_of_lamTop_le_zero (r := r) (l := l) hεS1 htop hlamR_neg).2.1
    have hdiv_le := div_nonpos_of_nonpos_of_nonneg hrest hw_pos.le
    have hstrict : minSymmEigenvalue (S * hessianMatrix f x * Sᵀ) < -εH * m := by
      dsimp only [m]; rw [hm_eq]; nlinarith
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  · push Not at htop
    have hsum_le : ∑ i ∈ Finset.univ.erase idxLast, D.lam i * ⟪w i, w idxLast⟫_ℝ ^ 2 ≤
        D.lam idx0 * (((r - 1 : ℕ) : ℝ) * (16 * (l : ℝ)⁻¹ * (1 + εS))) :=
      (Finset.sum_le_sum fun i hi ↦ mul_le_mul (D.hlam_anti (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        (hw_orth i (Finset.mem_erase.mp hi).1) (sq_nonneg _) htop.le).trans_eq (by
          simp [Finset.sum_const]; ring)
    have hterm2 : (∑ i ∈ Finset.univ.erase idxLast, D.lam i * ⟪w i, w idxLast⟫_ℝ ^ 2) /
        ‖w idxLast‖ ^ 2 ≤
        16 * (((r - 1 : ℕ) : ℝ) / (l : ℝ)) * ((1 + εS) / (1 - εS)) * D.lam idx0 :=
      ((div_le_div_of_nonneg_right hsum_le hw_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) h1m hw_norm)).trans_eq (by ring)
    have hfact : (1 - εS) * D.lam idxLast +
        16 * (((r - 1 : ℕ) : ℝ) / (l : ℝ)) * ((1 + εS) / (1 - εS)) * D.lam idx0 =
        D.lam idxLast * m := by
      dsimp only [m]
      rw [min_eq_right (div_neg_of_pos_of_neg htop hlamR_neg).le, curvatureFactorM_def]
      field_simp [hlamR_neg.ne]
    have hcomb : minSymmEigenvalue (S * hessianMatrix f x * Sᵀ) ≤ D.lam idxLast * m := by linarith
    exact ⟨hcomb.trans (by nlinarith), fun hm_pos ↦ hcomb.trans_lt (by nlinarith)⟩

/-- **Sketched negative curvature bound:**
on an `(εS, sMax)`-true full-space second-order iteration before criticality
(`minSymmEigenvalue (∇²f(x)) < -εH`), for any rank-`r` spectral decomposition `D` of `∇²f(x)` with
`m = curvatureFactorM εS r l (min 0 (D.lam 0 / D.lam (r - 1))) ≥ 0`, we have
`minSymmEigenvalue (S ∇²f(x) Sᵀ) ≤ -εH * m` (and strictly `< -εH * m` whenever `0 < m`). -/
theorem minSymmEigenvalue_sketched_le_of_fullSpaceTrue {l d r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin l) (Fin d) ℝ} {εS sMax εH : ℝ}
    (hεS0 : 0 < εS) (hεS1 : εS < 1) (hεH : 0 < εH)
    (htrue : IsFullSpaceSecondOrderTrueIter f x S r hr εS sMax)
    (hneg : minSymmEigenvalue (hessianMatrix f x) < -εH)
    (D : SymmRankDecomposition (r := r) (hessianMatrix f x))
    (hm : 0 ≤ curvatureFactorM εS r l
      (min 0 (D.lam ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩ /
        D.lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩))) :
    let idx0 : Fin r := ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩
    let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
    let m : ℝ := curvatureFactorM εS r l (min 0 (D.lam idx0 / D.lam idxLast))
    minSymmEigenvalue (S * hessianMatrix f x * Sᵀ) ≤ -εH * m ∧
      (0 < m → minSymmEigenvalue (S * hessianMatrix f x * Sᵀ) < -εH * m) := by
  obtain ⟨_, D', hw_norm, hw_orth⟩ := isFullSpaceSecondOrderTrueIter_iff.mp htrue
  have hκ_eq := D'.min_zero_div_eq hr D (by linarith)
  simpa only [hκ_eq] using minSymmEigenvalue_sketched_of_symmRankDecomp hl hr hεS0 hεS1 hεH D' hneg
    hw_norm.1 hw_orth (hκ_eq.symm ▸ hm)

/-! ### 4. Assumptions 2.2–2.3, Theorem 6.2, and low-rank specialization -/

private lemma stepRatio_eq {sMax κS α : ℝ} (hα : 0 < α) :
    (1 / α) * (2 * sMax ^ 2 / α + κS)⁻¹ ^ 3 = α ^ 2 / (2 * sMax ^ 2 + κS * α) ^ 3 := by
  have h1 : 2 * sMax ^ 2 / α + κS = (2 * sMax ^ 2 + κS * α) / α := by field_simp [hα.ne']
  rw [h1, inv_div, div_pow, one_div, div_eq_mul_inv, inv_mul_eq_div, div_eq_mul_inv]
  field_simp [hα.ne']

private lemma stepRatio_mono_of_mul_le {sMax κS a b : ℝ} (hsMax : 0 < sMax) (hκS : 0 ≤ κS)
    (ha : 0 < a) (hab : a ≤ b) (hb : κS * b ≤ 4 * sMax ^ 2) :
    a ^ 2 / (2 * sMax ^ 2 + κS * a) ^ 3 ≤ b ^ 2 / (2 * sMax ^ 2 + κS * b) ^ 3 := by
  set c : ℝ := 2 * sMax ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  rw [div_le_div_iff₀ (pow_pos (by positivity) 3) (pow_pos (by positivity) 3)]
  have hdiff : b ^ 2 * (c + κS * a) ^ 3 - a ^ 2 * (c + κS * b) ^ 3 =
      (b - a) * (c ^ 3 * (a + b) + 3 * c ^ 2 * κS * a * b - κS ^ 3 * a ^ 2 * b ^ 2) := by ring
  have hfac : 0 ≤ c ^ 3 * (a + b) + 3 * c ^ 2 * κS * a * b - κS ^ 3 * a ^ 2 * b ^ 2 := by
    by_cases hκ0 : κS = 0
    · rw [hκ0]; simp only [mul_zero, zero_mul, add_zero, zero_pow three_ne_zero, sub_zero]
      positivity
    · have hκp : 0 < κS := lt_of_le_of_ne hκS (Ne.symm hκ0)
      set A : ℝ := κS * a; set B : ℝ := κS * b
      have hA_le : A ≤ 2 * c := by dsimp [A, c]; nlinarith
      have hB_le : B ≤ 2 * c := by dsimp [B, c]; linarith
      have hAB : A * B ≤ 4 * c ^ 2 := by nlinarith [mul_pos hκp ha]
      have hlin : 0 ≤ c * A + c * B - A * B := by
        have : 2 * (c * A + c * B - A * B) = (2 * c - A) * B + (2 * c - B) * A := by ring
        nlinarith [mul_pos hκp ha, mul_pos hκp hb0]
      have heq : κS * (c ^ 3 * (a + b) + 3 * c ^ 2 * κS * a * b - κS ^ 3 * a ^ 2 * b ^ 2) =
          c ^ 2 * (c * A + c * B - A * B) + A * B * (4 * c ^ 2 - A * B) := by dsimp [A, B]; ring
      nlinarith [sq_nonneg c, mul_nonneg (mul_pos hκp ha).le (mul_pos hκp hb0).le]
  nlinarith

private lemma stepRatio_anti_of_le_mul {sMax κS b t : ℝ} (hsMax : 0 < sMax) (hκS : 0 ≤ κS)
    (hb0 : 0 < b) (hbt : b ≤ t) (hb : 4 * sMax ^ 2 ≤ κS * b) :
    t ^ 2 / (2 * sMax ^ 2 + κS * t) ^ 3 ≤ b ^ 2 / (2 * sMax ^ 2 + κS * b) ^ 3 := by
  set c : ℝ := 2 * sMax ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hκp : 0 < κS := by
    by_contra h0; rw [le_antisymm (not_lt.mp h0) hκS, zero_mul] at hb; linarith
  have ht0 : 0 < t := lt_of_lt_of_le hb0 hbt
  rw [div_le_div_iff₀ (pow_pos (by positivity) 3) (pow_pos (by positivity) 3)]
  have hdiff : b ^ 2 * (c + κS * t) ^ 3 - t ^ 2 * (c + κS * b) ^ 3 =
      (t - b) * (κS ^ 3 * b ^ 2 * t ^ 2 - c ^ 3 * (b + t) - 3 * c ^ 2 * κS * b * t) := by ring
  set B : ℝ := κS * b; set T : ℝ := κS * t
  have hB_ge : 2 * c ≤ B := by dsimp [B, c]; linarith
  have hT_ge : 2 * c ≤ T := by dsimp [T, c]; nlinarith
  have hBT : 4 * c ^ 2 ≤ B * T := by nlinarith
  have hlin : 0 ≤ B * T - c * B - c * T := by
    have : 2 * (B * T - c * B - c * T) = (B - 2 * c) * T + (T - 2 * c) * B := by ring
    nlinarith
  have heq : κS * (κS ^ 3 * b ^ 2 * t ^ 2 - c ^ 3 * (b + t) - 3 * c ^ 2 * κS * b * t) =
      c ^ 2 * (B * T - c * B - c * T) + B * T * (B * T - 4 * c ^ 2) := by dsimp [B, T]; ring
  have hfac : 0 ≤ κS ^ 3 * b ^ 2 * t ^ 2 - c ^ 3 * (b + t) - 3 * c ^ 2 * κS * b * t := by
    nlinarith [sq_nonneg c]
  nlinarith

/-- Pointwise full-space second-order model decrease: on a true successful second-order R-ARC
step before
criticality with curvature-factor lower bound `0 < curvatureFactorM εS r l κH`,
`fullSpaceSecondOrderDecreaseFn θ sMax κS εS r l κH εH α ≤ f x - f (x + Sᵀ ŝ)`. -/
theorem fullSpaceSecondOrderDecreaseFn_le_sub {l d r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin l) (Fin d) ℝ} {θ α κT κS εS sMax κH εH : ℝ}
    {sHat : EuclideanSpace ℝ (Fin l)}
    (hf : ContDiffAt ℝ 2 f x) (hθ : 0 < θ) (hα : 0 < α) (hκS : 0 ≤ κS)
    (hεS0 : 0 < εS) (hεS1 : εS < 1) (hsMax : 0 < sMax) (hεH : 0 < εH)
    (hm_pos : 0 < curvatureFactorM εS r l κH)
    (hstep : IsRARCSecondOrderStep f x S α κT κS sHat)
    (hsucc : IsRARCSuccessful f θ x S sHat)
    (htrue : IsFullSpaceSecondOrderTrueIter f x S r hr εS sMax)
    (hneg : minSymmEigenvalue (hessianMatrix f x) < -εH)
    (hm_le : ∀ D : SymmRankDecomposition (r := r) (hessianMatrix f x),
      curvatureFactorM εS r l κH ≤ curvatureFactorM εS r l
        (min 0 (D.lam ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩ /
          D.lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩))) :
    fullSpaceSecondOrderDecreaseFn θ sMax κS εS r l κH εH α ≤
      f x - f (x + Sᵀ.toEuclideanLin sHat) := by
  obtain ⟨hS_le, D, _⟩ := isFullSpaceSecondOrderTrueIter_iff.mp htrue
  have hD_pos := lt_of_lt_of_le hm_pos (hm_le D)
  have hsk_lt := (minSymmEigenvalue_sketched_le_of_fullSpaceTrue hl hr hεS0 hεS1 hεH htrue hneg D
    hD_pos.le).2 hD_pos
  have hsk_m : minSymmEigenvalue (S * hessianMatrix f x * Sᵀ) <
      -(εH * curvatureFactorM εS r l κH) := by
    have := mul_le_mul_of_nonneg_left (hm_le D) hεH.le; linarith
  have hstep_lb := norm_prolonged_step_ge_of_subspaceHess_neg hl hf hα hκS
    (mul_pos hεH hm_pos) hsMax hS_le hstep hsk_m
  have hdec := rarc_succ_step_decrease hθ.le (isRARCSecondOrderStep_iff.mp hstep).1 hsucc
  have hpow := pow_le_pow_left₀ (by positivity) hstep_lb 3
  rw [fullSpaceSecondOrderDecreaseFn_def]
  have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ θ / (3 * α) by positivity)
  have hlhs : (θ * εH ^ 3 * curvatureFactorM εS r l κH ^ 3 / (3 * α)) *
        (2 * sMax ^ 2 / α + κS)⁻¹ ^ 3 =
      (θ / (3 * α)) * (εH * curvatureFactorM εS r l κH * (2 * sMax ^ 2 / α + κS)⁻¹) ^ 3 := by ring
  linarith

/-- On `(0, αMax]`, `fullSpaceSecondOrderCappedDecreaseFn` agrees identically with
`fullSpaceSecondOrderDecreaseFn` whenever `κS * αMax ≤ 4 * sMax²`. -/
theorem fullSpaceSecondOrderCappedDecreaseFn_eq_of_mul_le {θ αMax sMax κS εS : ℝ} {r l : ℕ}
    {κH εH α : ℝ} (hθ : 0 < θ) (hsMax : 0 < sMax) (hκS : 0 ≤ κS) (hεH : 0 ≤ εH)
    (hm : 0 ≤ curvatureFactorM εS r l κH) (hα : 0 < α) (hα_le : α ≤ αMax)
    (hcap : κS * αMax ≤ 4 * sMax ^ 2) :
    fullSpaceSecondOrderCappedDecreaseFn θ αMax sMax κS εS r l κH εH α =
      fullSpaceSecondOrderDecreaseFn θ sMax κS εS r l κH εH α := by
  rw [fullSpaceSecondOrderCappedDecreaseFn_def, min_eq_left hα_le]
  refine min_eq_left ?_
  have hrew : ∀ t > 0, fullSpaceSecondOrderDecreaseFn θ sMax κS εS r l κH εH t =
      (θ * εH ^ 3 * curvatureFactorM εS r l κH ^ 3 / 3) *
        (t ^ 2 / (2 * sMax ^ 2 + κS * t) ^ 3) := fun t ht ↦ by
    rw [fullSpaceSecondOrderDecreaseFn_def, ← stepRatio_eq ht]; ring
  rw [hrew α hα, hrew αMax (lt_of_lt_of_le hα hα_le)]
  exact mul_le_mul_of_nonneg_left (stepRatio_mono_of_mul_le hsMax hκS hα hα_le hcap) (by positivity)

section FullSpaceConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {l d r : ℕ}
  {P : Measure Ω} {cfg : GenericAlgConfig d} {κT κS LH fStar εS sMax κH εH δ₁ : ℝ} {N : ℕ}
  {μ : Measure (Matrix (Fin l) (Fin d) ℝ)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {ℱ : ℕ → MeasurableSpace Ω} {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ}
  {sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l)}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}

/-- **Assumption 2.2 for full-space second-order R-ARC:**
when `f` has `L_H`-Lipschitz continuous Hessian (`L_H > 0`), second-order R-ARC satisfies
`SatisfiesSuccessBelowThreshold` with `α_low = 2 * (1 - θ) / L_H`. -/
theorem IsRARCSecondOrderExecution.satisfiesSuccessBelowThreshold_fullSpace (hr : 1 ≤ r)
    (hexec : IsRARCSecondOrderExecution P cfg κT κS μ f ℱ S sHat x α)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH) :
    SatisfiesSuccessBelowThreshold (fullSpaceSecondOrderCrit f x)
      (fun k ω ↦ IsFullSpaceSecondOrderTrueIter f (x k ω) (S k ω) r hr εS sMax)
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      α εH (rarcAlphaLow cfg.θ LH) :=
  hexec.satisfiesSuccessBelowThreshold _ _ hLH hLH_pos

/-- **Assumption 2.3 for full-space second-order R-ARC:**
for arbitrary `κS ≥ 0`, `fullSpaceSecondOrderCappedDecreaseFn` satisfies `SatisfiesModelDecrease`
whenever `0 < curvatureFactorM εS r l κH` lower-bounds the per-iteration curvature factors before
criticality. -/
theorem fullSpaceSecondOrderCappedDecreaseFn_satisfiesModelDecrease (hl : 1 ≤ l) (hr : 1 ≤ r)
    (hf : ContDiff ℝ 2 f) (hεS0 : 0 < εS) (hεS1 : εS < 1)
    (hsMax : 0 < sMax) (hεH : 0 < εH) (hm_pos : 0 < curvatureFactorM εS r l κH)
    (hexec : IsRARCSecondOrderExecution P cfg κT κS μ f ℱ S sHat x α)
    (hm_le : ∀ k ω, BeforeCriticality (fullSpaceSecondOrderCrit f x) εH k ω →
      ∀ D : SymmRankDecomposition (r := r) (hessianMatrix f (x k ω)),
        curvatureFactorM εS r l κH ≤ curvatureFactorM εS r l
          (min 0 (D.lam ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩ /
            D.lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩))) :
    SatisfiesModelDecrease f (fullSpaceSecondOrderCrit f x)
      (fun k ω ↦ IsFullSpaceSecondOrderTrueIter f (x k ω) (S k ω) r hr εS sMax)
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      x (fun k ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) α
      (fullSpaceSecondOrderCappedDecreaseFn cfg.θ cfg.αMax sMax κS εS r l κH) εH := by
  have hθ := cfg.hθ_pos; have hαMax := cfg.hαMax_pos; have hκS := hexec.hκS_nonneg
  have hrew : ∀ z₁ t, 0 < t →
      fullSpaceSecondOrderDecreaseFn cfg.θ sMax κS εS r l κH z₁ t =
        (cfg.θ * z₁ ^ 3 * curvatureFactorM εS r l κH ^ 3 / 3) *
          (t ^ 2 / (2 * sMax ^ 2 + κS * t) ^ 3) := fun z₁ t ht ↦ by
    rw [fullSpaceSecondOrderDecreaseFn_def, ← stepRatio_eq ht]; ring
  rw [satisfiesModelDecrease_iff]
  refine ⟨fun z₁ z₂ hz₁ hz₂ ↦ ?_, fun z₁ z₁' z₂ z₂' hz₁ hz₁' hz₂ hz₂' ↦ ?_,
    fun z₁ z₂ hz₁ hz₂ ↦ ?_, fun k ω htrue hsucc hbef ↦ ?_⟩
  · rw [fullSpaceSecondOrderCappedDecreaseFn_def, fullSpaceSecondOrderDecreaseFn_def,
      fullSpaceSecondOrderDecreaseFn_def]
    have hmin : 0 ≤ min z₂ cfg.αMax := le_min hz₂ hαMax.le
    exact le_min (by positivity) (by positivity)
  · rw [fullSpaceSecondOrderCappedDecreaseFn_def, fullSpaceSecondOrderCappedDecreaseFn_def]
    set a := min z₂ cfg.αMax; set b := min z₂' cfg.αMax
    have ha : 0 < a := lt_min hz₂ hαMax
    have hab : a ≤ b := min_le_min hz₂' le_rfl
    have hb0 : 0 < b := lt_of_lt_of_le ha hab
    have hz₁'_pos : 0 < z₁' := lt_of_lt_of_le hz₁ hz₁'
    have hpow : z₁ ^ 3 ≤ z₁' ^ 3 := pow_le_pow_left₀ hz₁.le hz₁' 3
    have h1 : fullSpaceSecondOrderDecreaseFn cfg.θ sMax κS εS r l κH z₁ cfg.αMax ≤
        fullSpaceSecondOrderDecreaseFn cfg.θ sMax κS εS r l κH z₁' cfg.αMax := by
      rw [hrew z₁ cfg.αMax hαMax, hrew z₁' cfg.αMax hαMax]
      exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
    have h2 : min (fullSpaceSecondOrderDecreaseFn cfg.θ sMax κS εS r l κH z₁ a)
        (fullSpaceSecondOrderDecreaseFn cfg.θ sMax κS εS r l κH z₁ cfg.αMax) ≤
        fullSpaceSecondOrderDecreaseFn cfg.θ sMax κS εS r l κH z₁' b := by
      by_cases hcase : κS * b ≤ 4 * sMax ^ 2
      · refine (min_le_left _ _).trans ?_
        rw [hrew z₁ a ha, hrew z₁' b hb0]
        exact mul_le_mul (by gcongr) (stepRatio_mono_of_mul_le hsMax hκS ha hab hcase)
          (by positivity) (by positivity)
      · push Not at hcase
        refine (min_le_right _ _).trans ?_
        rw [hrew z₁ cfg.αMax hαMax, hrew z₁' b hb0]
        exact mul_le_mul (by gcongr)
          (stepRatio_anti_of_le_mul hsMax hκS hb0 (min_le_right _ _) hcase.le)
          (by positivity) (by positivity)
    exact le_min h2 ((min_le_right _ _).trans h1)
  · have hm2 : 0 < min z₂ cfg.αMax := lt_min hz₂ hαMax
    rw [fullSpaceSecondOrderCappedDecreaseFn_def, hrew z₁ (min z₂ cfg.αMax) hm2,
      hrew z₁ cfg.αMax hαMax]
    exact lt_min (mul_pos (by positivity) (div_pos (sq_pos_of_pos hm2) (pow_pos (by positivity) 3)))
      (mul_pos (by positivity) (div_pos (sq_pos_of_pos hαMax) (pow_pos (by positivity) 3)))
  · have hneg : minSymmEigenvalue (hessianMatrix f (x k ω)) < -εH := by
      have h := beforeCriticality_iff.mp hbef k le_rfl
      rw [fullSpaceSecondOrderCrit_apply] at h; linarith
    have hraw := fullSpaceSecondOrderDecreaseFn_le_sub hl hr hf.contDiffAt hθ
      (hexec.hgen.α_pos k ω) hκS hεS0 hεS1 hsMax hεH hm_pos (hexec.hstep k ω) hsucc htrue hneg
      (hm_le k ω hbef)
    rw [fullSpaceSecondOrderCappedDecreaseFn_def, min_eq_left (hexec.hgen.α_le_αMax k ω)]
    exact (min_le_left _ _).trans hraw

/-- When `κS = 0`, the uncapped `fullSpaceSecondOrderDecreaseFn` directly satisfies
`SatisfiesModelDecrease` globally on `(0, ∞)`. -/
theorem fullSpaceSecondOrderDecreaseFn_satisfiesModelDecrease_of_κS_eq_zero (hl : 1 ≤ l)
    (hr : 1 ≤ r) (hf : ContDiff ℝ 2 f) (hεS0 : 0 < εS) (hεS1 : εS < 1)
    (hsMax : 0 < sMax) (hεH : 0 < εH) (hm_pos : 0 < curvatureFactorM εS r l κH)
    (hexec : IsRARCSecondOrderExecution P cfg κT 0 μ f ℱ S sHat x α)
    (hm_le : ∀ k ω, BeforeCriticality (fullSpaceSecondOrderCrit f x) εH k ω →
      ∀ D : SymmRankDecomposition (r := r) (hessianMatrix f (x k ω)),
        curvatureFactorM εS r l κH ≤ curvatureFactorM εS r l
          (min 0 (D.lam ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩ /
            D.lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩))) :
    SatisfiesModelDecrease f (fullSpaceSecondOrderCrit f x)
      (fun k ω ↦ IsFullSpaceSecondOrderTrueIter f (x k ω) (S k ω) r hr εS sMax)
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      x (fun k ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) α
      (fullSpaceSecondOrderDecreaseFn cfg.θ sMax 0 εS r l κH) εH := by
  have hθ := cfg.hθ_pos
  have hrew : ∀ z₁ t, 0 < t →
      fullSpaceSecondOrderDecreaseFn cfg.θ sMax 0 εS r l κH z₁ t =
        (cfg.θ * z₁ ^ 3 * curvatureFactorM εS r l κH ^ 3 / 3) *
          (t ^ 2 / (2 * sMax ^ 2) ^ 3) := fun z₁ t ht ↦ by
    have hsr := stepRatio_eq (sMax := sMax) (κS := 0) ht
    simp only [zero_mul, add_zero] at hsr
    rw [fullSpaceSecondOrderDecreaseFn_def, add_zero]; linear_combination
      (cfg.θ * z₁ ^ 3 * curvatureFactorM εS r l κH ^ 3 / 3) * hsr
  rw [satisfiesModelDecrease_iff]
  refine ⟨fun z₁ z₂ hz₁ hz₂ ↦ by rw [fullSpaceSecondOrderDecreaseFn_def]; positivity,
    fun z₁ z₁' z₂ z₂' hz₁ hz₁' hz₂ hz₂' ↦ ?_,
    fun z₁ z₂ hz₁ hz₂ ↦ by
      rw [hrew z₁ z₂ hz₂]
      exact mul_pos (by positivity) (div_pos (sq_pos_of_pos hz₂) (by positivity)),
    fun k ω htrue hsucc hbef ↦ ?_⟩
  · have hz₁'_pos : 0 < z₁' := lt_of_lt_of_le hz₁ hz₁'
    rw [hrew z₁ z₂ hz₂, hrew z₁' z₂' (lt_of_lt_of_le hz₂ hz₂')]
    exact mul_le_mul (by gcongr)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz₂.le hz₂' 2) (by positivity))
      (by positivity) (by positivity)
  · have hneg : minSymmEigenvalue (hessianMatrix f (x k ω)) < -εH := by
      have h := beforeCriticality_iff.mp hbef k le_rfl
      rw [fullSpaceSecondOrderCrit_apply] at h; linarith
    exact fullSpaceSecondOrderDecreaseFn_le_sub hl hr hf.contDiffAt hθ (hexec.hgen.α_pos k ω)
      le_rfl hεS0 hεS1 hsMax hεH hm_pos (hexec.hstep k ω) hsucc htrue hneg (hm_le k ω hbef)

/-- **Full-space second-order convergence of R-ARC (`\label{thm:second_order_fullspace}`,
`main.tex:1489-1525`, with corrected `δS` complement and globally monotone capped decrease
function):** under scaled Gaussian sketching (`δS₂ = 1 / 16`), `L_H`-Lipschitz Hessian,
`rank(∇²f(x_k)) ≤ r`, uniform positive curvature factor `curvatureFactorM εS r l κH > 0`, and
`δS < c / (c + 1)²`, R-ARC reaches `λ_min(∇²f(x_k)) ≥ -εH` within `N` iterations with probability
at least `1 - exp (-(δ₁² / 2) * (1 - δS) * N)`. -/
theorem measureReal_rarc_fullSpaceSecondOrder_convergence [IsProbabilityMeasure P]
    (hl : 1 ≤ l) (hr : 1 ≤ r) (hrd : r ≤ d)
    (hf : ContDiff ℝ 2 f) (hfStar : ∀ y, fStar ≤ f y)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH)
    (hrank : ∀ k ω, (hessianMatrix f (x k ω)).rank ≤ r)
    (hεS0 : 0 < εS) (hεS1 : εS < 1) (hεH : 0 < εH)
    (hm_pos : 0 < curvatureFactorM εS r l κH)
    (hm_le : ∀ k ω, BeforeCriticality (fullSpaceSecondOrderCrit f x) εH k ω →
      ∀ D : SymmRankDecomposition (r := r) (hessianMatrix f (x k ω)),
        curvatureFactorM εS r l κH ≤ curvatureFactorM εS r l
          (min 0 (D.lam ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩ /
            D.lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩)))
    (hexec : IsRARCSecondOrderExecution P cfg κT κS
      (Matrix.scaledGaussianMatrixMeasure l d) f ℱ S sHat x α)
    (hδS : (1 - (9999 / 10000 : ℝ) ^ (r - 1) *
      (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ) <
      (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2)
    (hδ₁ : 0 < δ₁)
    (hg_pos : 0 < iterationPrefactor cfg.c ((1 - (9999 / 10000 : ℝ) ^ (r - 1) *
      (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ)) δ₁)
    (hN :
      let sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (l : ℝ)
      let δS : ℝ := (1 - (9999 / 10000 : ℝ) ^ (r - 1) *
        (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ)
      let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
      iterationPrefactor cfg.c δS δ₁ *
        ((f cfg.x₀ - fStar) / fullSpaceSecondOrderCappedDecreaseFn cfg.θ cfg.αMax sMax κS εS r l
          κH εH (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) + (τ : ℝ) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    let δS : ℝ := (1 - (9999 / 10000 : ℝ) ^ (r - 1) *
      (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ)
    1 - Real.exp (-(δ₁ ^ 2 / 2) * (1 - δS) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (fullSpaceSecondOrderCrit f x) εH N ω} := by
  set sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (l : ℝ)
  have hsMax_eq : 1 + Real.sqrt ((d : ℝ) / (l : ℝ)) +
      Real.sqrt (2 * Real.log (1 / (1 / 16 : ℝ)) / (l : ℝ)) = sMax := by
    have hlog_nn : 0 ≤ 2 * Real.log 16 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)]
    rw [show (1 / (1 / 16 : ℝ)) = 16 by norm_num, Real.sqrt_div (Nat.cast_nonneg d),
      Real.sqrt_div hlog_nn]
    dsimp only [sMax]; ring
  have hAA2 := hexec.satisfiesTrueProbAssumption_fullSpace hl hr hrd hεS0 hεS1
    (by norm_num : (0 : ℝ) < 1 / 16) hf hrank
    ((δS_lt_one_fourth_of_lt_div_add_one_sq cfg.hc_pos hδS).trans (by norm_num))
  rw [hsMax_eq] at hAA2
  exact measureReal_reachesCriticalityBy_generic hexec.hgen hfStar hεH hAA2
    (hexec.satisfiesSuccessBelowThreshold_fullSpace hr hLH hLH_pos)
    (fullSpaceSecondOrderCappedDecreaseFn_satisfiesModelDecrease hl hr hf hεS0 hεS1
      (by dsimp only [sMax]; positivity) hεH hm_pos hexec hm_le)
    hexec.satisfiesMonotoneObjective hδ₁ hg_pos hN

/-- Specialization of `\label{thm:second_order_fullspace}` stated directly with the uncapped
decrease function `fullSpaceSecondOrderDecreaseFn` whenever `κS * cfg.αMax ≤ 4 * sMax²`. -/
theorem measureReal_rarc_fullSpaceSecondOrder_convergence_of_κS_le [IsProbabilityMeasure P]
    (hl : 1 ≤ l) (hr : 1 ≤ r) (hrd : r ≤ d)
    (hf : ContDiff ℝ 2 f) (hfStar : ∀ y, fStar ≤ f y)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH)
    (hrank : ∀ k ω, (hessianMatrix f (x k ω)).rank ≤ r)
    (hεS0 : 0 < εS) (hεS1 : εS < 1) (hεH : 0 < εH)
    (hm_pos : 0 < curvatureFactorM εS r l κH)
    (hm_le : ∀ k ω, BeforeCriticality (fullSpaceSecondOrderCrit f x) εH k ω →
      ∀ D : SymmRankDecomposition (r := r) (hessianMatrix f (x k ω)),
        curvatureFactorM εS r l κH ≤ curvatureFactorM εS r l
          (min 0 (D.lam ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩ /
            D.lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩)))
    (hexec : IsRARCSecondOrderExecution P cfg κT κS
      (Matrix.scaledGaussianMatrixMeasure l d) f ℱ S sHat x α)
    (hcap : κS * cfg.αMax ≤
      4 * (1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (l : ℝ)) ^ 2)
    (hδS : (1 - (9999 / 10000 : ℝ) ^ (r - 1) *
      (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ) <
      (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2)
    (hδ₁ : 0 < δ₁)
    (hg_pos : 0 < iterationPrefactor cfg.c ((1 - (9999 / 10000 : ℝ) ^ (r - 1) *
      (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ)) δ₁)
    (hN :
      let sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (l : ℝ)
      let δS : ℝ := (1 - (9999 / 10000 : ℝ) ^ (r - 1) *
        (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ)
      let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
      iterationPrefactor cfg.c δS δ₁ *
        ((f cfg.x₀ - fStar) / fullSpaceSecondOrderDecreaseFn cfg.θ sMax κS εS r l κH εH
          (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) + (τ : ℝ) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    let δS : ℝ := (1 - (9999 / 10000 : ℝ) ^ (r - 1) *
      (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ)
    1 - Real.exp (-(δ₁ ^ 2 / 2) * (1 - δS) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (fullSpaceSecondOrderCrit f x) εH N ω} := by
  set τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
  have hα_pos : 0 < cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ) :=
    mul_pos cfg.α₀_pos (pow_pos cfg.hγ₁_pos (cfg.c + τ))
  have hα_le : cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ) ≤ cfg.αMax :=
    (mul_le_mul_of_nonneg_left (pow_le_one₀ cfg.hγ₁_pos.le cfg.hγ₁_lt_one.le) cfg.α₀_pos.le).trans
      ((mul_one cfg.α₀).le.trans cfg.α₀_le_αMax)
  have heq := fullSpaceSecondOrderCappedDecreaseFn_eq_of_mul_le cfg.hθ_pos
    (by positivity) hexec.hκS_nonneg hεH.le hm_pos.le hα_pos hα_le hcap
  refine measureReal_rarc_fullSpaceSecondOrder_convergence hl hr hrd hf hfStar hLH hLH_pos hrank
    hεS0 hεS1 hεH hm_pos hm_le hexec hδS hδ₁ hg_pos ?_
  dsimp only at hN ⊢
  rwa [heq]

/-- **Low-rank specialization of `\label{thm:second_order_fullspace}` (`main.tex:1531`):**
if `f` has effective rank `r` (`1 ≤ r`), then `rank(∇²f(x)) ≤ r` everywhere by
`hessianMatrix_rank_le_of_hasEffectiveRank`, so full-space second-order convergence holds. -/
theorem measureReal_rarc_lowRank_fullSpaceSecondOrder_convergence [IsProbabilityMeasure P]
    (hl : 1 ≤ l) (hr : 1 ≤ r) (heff : HasEffectiveRank f r)
    (hf : ContDiff ℝ 2 f) (hfStar : ∀ y, fStar ≤ f y)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH)
    (hεS0 : 0 < εS) (hεS1 : εS < 1) (hεH : 0 < εH)
    (hm_pos : 0 < curvatureFactorM εS r l κH)
    (hm_le : ∀ k ω, BeforeCriticality (fullSpaceSecondOrderCrit f x) εH k ω →
      ∀ D : SymmRankDecomposition (r := r) (hessianMatrix f (x k ω)),
        curvatureFactorM εS r l κH ≤ curvatureFactorM εS r l
          (min 0 (D.lam ⟨0, Nat.lt_of_lt_of_le zero_lt_one hr⟩ /
            D.lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩)))
    (hexec : IsRARCSecondOrderExecution P cfg κT κS
      (Matrix.scaledGaussianMatrixMeasure l d) f ℱ S sHat x α)
    (hδS : (1 - (9999 / 10000 : ℝ) ^ (r - 1) *
      (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ) <
      (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2)
    (hδ₁ : 0 < δ₁)
    (hg_pos : 0 < iterationPrefactor cfg.c ((1 - (9999 / 10000 : ℝ) ^ (r - 1) *
      (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ)) δ₁)
    (hN :
      let sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (l : ℝ)
      let δS : ℝ := (1 - (9999 / 10000 : ℝ) ^ (r - 1) *
        (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ)
      let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
      iterationPrefactor cfg.c δS δ₁ *
        ((f cfg.x₀ - fStar) / fullSpaceSecondOrderCappedDecreaseFn cfg.θ cfg.αMax sMax κS εS r l
          κH εH (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) + (τ : ℝ) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    let δS : ℝ := (1 - (9999 / 10000 : ℝ) ^ (r - 1) *
      (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ)
    1 - Real.exp (-(δ₁ ^ 2 / 2) * (1 - δS) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (fullSpaceSecondOrderCrit f x) εH N ω} :=
  measureReal_rarc_fullSpaceSecondOrder_convergence hl hr
    (hasSubspaceVariation_iff.mp (hasEffectiveRank_iff.mp heff).1).1 hf hfStar hLH hLH_pos
    (fun k ω ↦ hessianMatrix_rank_le_of_hasEffectiveRank heff hf (x k ω))
    hεS0 hεS1 hεH hm_pos hm_le hexec hδS hδ₁ hg_pos hN

end FullSpaceConvergence

/-! ### 5. Joint intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness for `\label{thm:second_order_fullspace}` and its
low-rank specialization on an i.i.d. scaled Gaussian space (`d = r = 1`, `l = 300`). -/
theorem exists_nontrivial_rarc_secondOrder_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (cfg : GenericAlgConfig 1) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (ℱ : ℕ → MeasurableSpace Ω) (S : ℕ → Ω → Matrix (Fin 300) (Fin 1) ℝ)
      (sHat : ℕ → Ω → EuclideanSpace ℝ (Fin 300))
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (α : ℕ → Ω → ℝ),
      HasEffectiveRank f 1 ∧ ContDiff ℝ 2 f ∧ (∀ y, (0 : ℝ) ≤ f y) ∧
        TauCeti.HasLipschitzHessian 1 f ∧
        IsRARCSecondOrderExecution P cfg 1 0
          (Matrix.scaledGaussianMatrixMeasure 300 1) f ℱ S sHat x α ∧
        (1 - (9999 / 10000 : ℝ) ^ (1 - 1) *
          (1 - 2 * Real.exp (-(300 : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ) <
          (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2 ∧
        0 < iterationPrefactor cfg.c
          ((1 - (9999 / 10000 : ℝ) ^ (1 - 1) *
            (1 - 2 * Real.exp (-(300 : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ))
          (1 / 10) ∧
        1 - Real.exp (-((1 / 10 : ℝ) ^ 2 / 2) *
          (1 - ((1 - (9999 / 10000 : ℝ) ^ (1 - 1) *
            (1 - 2 * Real.exp (-(300 : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianNormConst))) +
            (1 / 16 : ℝ))) * (100 : ℝ)) ≤
          P.real {ω | ReachesCriticalityBy (fullSpaceSecondOrderCrit f x) (1 / 2) 100 ω} := by
  obtain ⟨Ω, mΩ, P, S, hS_m, hS_law, hS_indep, hP⟩ :=
    ProbabilityTheory.exists_iid ℕ (Matrix.scaledGaussianMatrixMeasure 300 1)
  let cfg : GenericAlgConfig 1 :=
    { γ₁ := 1 / 2, c := 1, θ := 1 / 2, αMax := 1, p := 1, x₀ := 0,
      hγ₁_pos := by norm_num, hγ₁_lt_one := by norm_num, hc_pos := le_rfl,
      hθ_pos := by norm_num, hθ_lt_one := by norm_num, hαMax_pos := by norm_num, hp_pos := le_rfl }
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let ℱ : ℕ → MeasurableSpace Ω :=
    fun k ↦ ⨆ j ∈ ({j : ℕ | j < k} : Set ℕ), MeasurableSpace.comap (S j) inferInstance
  let α : ℕ → Ω → ℝ := fun k _ ↦
    Nat.rec cfg.α₀ (fun _ prev ↦ min cfg.αMax (cfg.γ₂ * prev)) k
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let sHat : ℕ → Ω → EuclideanSpace ℝ (Fin 300) := fun _ _ ↦ 0
  have hf_cd : ContDiff ℝ 2 f := (contDiff_norm_sq ℝ).div_const 2
  have hf_lh : TauCeti.HasLipschitzHessian 1 f :=
    TauCeti.hasLipschitzHessian_half_norm_sq.mono zero_le_one
  have hhess0 : hessianMatrix f 0 = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).injective
    change Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (hessianMatrix f 0) =
      Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) 1
    rw [toEuclideanCLM_hessianMatrix, TauCeti.hessianOperator_half_norm_sq]
    ext v i; simp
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
  have hexec : IsRARCSecondOrderExecution P cfg 1 0
      (Matrix.scaledGaussianMatrixMeasure 300 1) f ℱ S sHat x α :=
    { hκT_nonneg := zero_le_one, hκS_nonneg := le_rfl
      hS_meas := fun k ↦ measurable_iff_comap_le.mpr
        (le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl)
      hsHat_meas := fun _ ↦ measurable_const, hS_law := hS_law
      hS_indep := fun k ↦ by
        have h := indep_iSup_of_disjoint (fun j ↦ (hS_m j).comap_le) hS_indep
          (Set.disjoint_singleton_right.mpr (show k ∉ ({j : ℕ | j < k} : Set ℕ) from lt_irrefl k))
        simpa [ℱ] using h
      hstep := fun k ω ↦ by
        rw [isRARCSecondOrderStep_iff, isRARCFirstOrderStep_iff]
        refine ⟨⟨le_rfl, ?_⟩, fun y ↦ ?_⟩
        · rw [gradient_cubicRegModel hf_cd.contDiffAt, cubicRegModelGradVec_def,
            show gradient f (x k ω) = 0 from TauCeti.gradient_half_norm_sq 0]
          simp [sHat, x]
        · have hs0 : (S k ω)ᵀ.toEuclideanLin (sHat k ω) = 0 := by simp [sHat]
          rw [hessianMatrix_cubicRegModel_of_eq_zero hf_cd.contDiffAt _ _ hs0,
            show hessianMatrix f (x k ω) = 1 from hhess0, Matrix.mul_one, toEuclideanLin_mul,
            real_inner_comm, inner_toEuclideanLin_transpose, real_inner_self_eq_norm_sq, hs0]
          simp
      hgen :=
        { hℱ_mono := fun k ↦ iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Nat.lt_succ_of_lt hj) le_rfl
          hℱ_le := fun k ↦ iSup₂_le fun j _ ↦ (hS_m j).comap_le
          hx_meas := fun _ ↦ measurable_const, hα_meas := fun _ ↦ measurable_const
          hs_meas := fun k ↦ by
            have : (fun ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) = fun _ ↦ 0 := by
              funext ω; simp [sHat]
            rw [this]; exact measurable_const
          hsucc_meas := fun k ↦ by
            have : {ω | IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω)} = Set.univ := by
              ext ω; simp [x, sHat, isRARCSuccessful_iff]
            rw [this]; exact @MeasurableSet.univ Ω (ℱ (k + 1))
          hx_zero := fun _ ↦ rfl, hα_zero := fun _ ↦ rfl
          hx_succ := fun k ω ↦ ⟨fun _ ↦ by simp [x, sHat], fun _ ↦ rfl⟩
          hα_succ := fun k ω ↦ ⟨fun _ ↦ rfl, fun h ↦
            (h (by simp [x, sHat, isRARCSuccessful_iff])).elim⟩ } }
  have hexp6 : (64 : ℝ) ≤ Real.exp 6 := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6
    rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
  have hδS_le : (1 - (9999 / 10000 : ℝ) ^ (1 - 1) *
      (1 - 2 * Real.exp (-(300 : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ) ≤
      3 / 32 := by
    rw [gaussianNormConst_def]
    have hexp : Real.exp (-(300 : ℝ) * (1 / 2 : ℝ) ^ 2 / 12) ≤ 1 / 64 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans
        ((Real.exp_neg 6).le.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hexp6))
    norm_num at hexp ⊢; linarith
  have hδS_lt : (1 - (9999 / 10000 : ℝ) ^ (1 - 1) *
      (1 - 2 * Real.exp (-(300 : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ) <
      (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2 := by dsimp only [cfg]; norm_num; linarith
  have hg_pos : 0 < iterationPrefactor cfg.c ((1 - (9999 / 10000 : ℝ) ^ (1 - 1) *
      (1 - 2 * Real.exp (-(300 : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ))
      (1 / 10) := by rw [iterationPrefactor_pos_iff]; dsimp only [cfg]; norm_num; linarith
  have hconv := measureReal_rarc_lowRank_fullSpaceSecondOrder_convergence (P := P) (cfg := cfg)
    (κT := 1) (κS := 0) (LH := 1) (fStar := 0) (εS := 1 / 2) (κH := 0) (εH := 1 / 2)
    (δ₁ := 1 / 10) (N := 100) (by decide : 1 ≤ 300) le_rfl hf_eff hf_cd
    (fun y ↦ by dsimp [f]; positivity) hf_lh one_pos (by norm_num) (by norm_num) (by norm_num)
    (by rw [curvatureFactorM_def]; norm_num)
    (fun k ω hbef _ ↦ by
      exfalso
      have hcrit := beforeCriticality_iff.mp hbef 0 (Nat.zero_le k)
      have hH1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by simp [Matrix.IsHermitian]
      obtain ⟨y, hy_norm, hy_eig⟩ := exists_unit_eigenvector_eigenvaluesInc hH1 ⟨0, by decide⟩
      rw [← minSymmEigenvalue_eq_eigenvaluesInc hH1 zero_lt_one] at hy_eig
      have h1 : minSymmEigenvalue (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
        rw [← hy_eig]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one, hy_norm]
      rw [fullSpaceSecondOrderCrit_apply, show hessianMatrix f (x 0 ω) = 1 from hhess0, h1] at hcrit
      linarith)
    hexec hδS_lt (by norm_num) hg_pos (by
      dsimp only
      have hτ : tauAlpha cfg (rarcAlphaLow cfg.θ 1) = 1 := by
        rw [tauAlpha_def, rarcAlphaLow_def]
        have hmin : min (2 * (1 - cfg.θ) / 1 / cfg.α₀) (1 / cfg.γ₂) = 1 / 2 := by
          simp [cfg, GenericAlgConfig.α₀_def, GenericAlgConfig.γ₂_def]; norm_num
        rw [hmin, show cfg.γ₁ = (1 / 2 : ℝ) from rfl,
          div_self (ne_of_lt (Real.log_neg (by norm_num) (by norm_num)))]; norm_num
      have hg_le : iterationPrefactor cfg.c ((1 - (9999 / 10000 : ℝ) ^ (1 - 1) *
          (1 - 2 * Real.exp (-(300 : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianNormConst))) + (1 / 16 : ℝ))
          (1 / 10) ≤ 16 := by
        rw [iterationPrefactor_def]
        have hden : (21 / 320 : ℝ) ≤ (1 - ((1 - (9999 / 10000 : ℝ) ^ (1 - 1) *
            (1 - 2 * Real.exp (-(300 : ℝ) * (1 / 2 : ℝ) ^ 2 / gaussianNormConst))) +
            (1 / 16 : ℝ))) * (1 - 1 / 10) - 1 + (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2 := by
          dsimp only [cfg]; norm_num; linarith
        exact (inv_anti₀ (by norm_num) hden).trans (by norm_num)
      rw [show f cfg.x₀ - 0 = 0 by simp [f, cfg], zero_div, zero_add, hτ]
      dsimp only [cfg] at hg_le ⊢; norm_num at hg_le ⊢; linarith)
  exact ⟨Ω, mΩ, P, hP, cfg, f, ℱ, S, sHat, x, α, hf_eff, hf_cd,
    fun y ↦ by dsimp [f]; positivity, hf_lh, hexec, hδS_lt, hg_pos, hconv⟩

end Papers.arxiv_2501_09734
