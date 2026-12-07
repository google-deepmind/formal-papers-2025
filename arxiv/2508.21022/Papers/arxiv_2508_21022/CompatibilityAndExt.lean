module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "A
   Sketch-and-Project Analysis of Subsampled Natural Gradient Algorithms", arXiv:2508.21022
   (v3), https://arxiv.org/abs/2508.21022v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2508_21022.SVSBounds

import PaperLib.LinearAlgebra.Matrix.AdjugateMinor
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Strong Compatibility Convergence and Smooth Strongly Convex Inconsistent Extension

This module formalizes the simultaneous orthogonal diagonalization of commuting Hessian and left
Gram operators (Lemma F.2), the compact-SVD expected projector characterization (Lemma F.3), the
accelerated strong-compatibility convergence rate for linear least-quadratics (Proposition F.1),
Bregman cocoercivity and range-constrained minimizer existence/uniqueness, the convergence theorem
for smooth strongly convex possibly inconsistent objectives (Theorem G.1), and concrete `Fin 2`
non-vacuity witnesses for `arXiv:2508.21022v3` under standard Lean axioms.

## Main declarations

1. **Lemma F.2 and Lemma F.3**:
   `exists_rankCompactSVD_proj_hessian_eq_diagonal`,
   `exists_rankCompactSVD_proj_hessian_eigenvalue_bounds`,
   `expectedProj_svsPMF_eq_compactSVD_and_posSemidef_sub_sketchRate`.
2. **Proposition F.1**:
   `sketchRate_svsPMF_le_one`, `svs_sng_llq_commute_convergence`.
3. **Co-coercivity, range minimizer, and Theorem G.1**:
   `two_mul_norm_grad_sub_sq_le_four_mul_bregman`,
   `existsUnique_isMinOn_range_transpose_of_strongConvexOn`,
   `transpose_mul_gradient_eq_zero_of_isMinOn_range_transpose`,
   `svs_sng_smooth_stronglyConvex_convergence`,
   `existsUnique_svs_sng_smooth_stronglyConvex_convergence`.
4. **Non-vacuity witnesses**: `compat_and_ext_fin_two_witness`.

## Source correspondence

- `arXiv:2508.21022v3`, Appendix F, Proposition F.1, Lemma F.2, and Lemma F.3.
- `arXiv:2508.21022v3`, Appendix G, Theorem G.1 and Garrigos–Gower (2023)
  Lemma 2.29.
-/

public section

namespace Papers.arxiv_2508_21022

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Finite-Support PMF & Matrix Helpers -/

private lemma sum_toReal_pmf_univ {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have htsum := congrArg ENNReal.toReal μ.tsum_coe
  rwa [tsum_fintype, ENNReal.toReal_sum fun a _ ↦ μ.apply_ne_top a, ENNReal.toReal_one] at htsum

private lemma integral_le_affine_of_support_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (hp : p.support.Finite) {f g : α → ℝ} (ρ c : ℝ)
    (hle : ∀ x ∈ p.support, f x ≤ ρ * g x + c) :
    ∫ x, f x ∂p.toMeasure ≤ ρ * (∫ x, g x ∂p.toMeasure) + c := by
  have hsum1 : ∑ a ∈ hp.toFinset, (p a).toReal = 1 := by
    have htsum : ∑' a : α, p a = 1 := p.tsum_coe
    rw [tsum_eq_sum fun a ha ↦ (p.apply_eq_zero_iff a).mpr fun hm ↦
      ha (hp.mem_toFinset.mpr hm)] at htsum
    have hreal := congrArg ENNReal.toReal htsum
    rwa [ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, ENNReal.toReal_one] at hreal
  rw [p.integral_toMeasure_eq_sum_of_support_finite hp f,
    p.integral_toMeasure_eq_sum_of_support_finite hp g]
  calc ∑ x ∈ hp.toFinset, (p x).toReal • f x
      ≤ ∑ x ∈ hp.toFinset, (p x).toReal * (ρ * g x + c) := Finset.sum_le_sum fun x hx ↦ by
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hle x (hp.mem_toFinset.mp hx)) ENNReal.toReal_nonneg
    _ = ρ * (∑ x ∈ hp.toFinset, (p x).toReal • g x) + c := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul,
          Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul]; ring

private lemma toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma inner_toEuclideanLin_left_local {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [real_inner_comm, ← inner_toEuclideanLin_transpose_left, real_inner_comm]

private lemma inner_diagonal_self_local {r : ℕ} (d : Fin r → ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    ⟪z, (Matrix.diagonal d).toEuclideanLin z⟫_ℝ = ∑ i : Fin r, d i * z.ofLp i ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Matrix.diagonal d *ᵥ z.ofLp) i * z.ofLp i = d i * z.ofLp i ^ 2
  rw [Matrix.mulVec_diagonal]; ring

private lemma eq_zero_of_mul_transpose_eq_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (h : M * Mᵀ = 0) : M = 0 := by
  ext i j
  have hdiag : (M * Mᵀ) i i = 0 := by rw [h]; rfl
  rw [Matrix.mul_apply] at hdiag
  simp only [Matrix.transpose_apply, ← sq] at hdiag
  exact sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (M i k)).mp hdiag j (Finset.mem_univ j)

/-- Any nonzero real matrix has strictly positive rank. -/
theorem rank_pos_of_ne_zero {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} (hJ : J ≠ 0) :
    0 < J.rank := by
  by_contra hr0
  have hz : J.rank = 0 := Nat.eq_zero_of_not_pos hr0
  have hD₀ := isRankCompactSVD_canonicalRankCompactSVD J
  apply hJ
  rw [hD₀.eq_eval]
  ext a b
  rw [Matrix.CompactSVD.eval_apply]
  exact Finset.sum_eq_zero fun r _ ↦ Fin.elim0 (hz ▸ r)

private lemma mul_V_mul_transpose_V {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    J * (D.V * D.Vᵀ) = J := by
  have hJeq : J = D.U * Matrix.diagonal D.s * D.Vᵀ :=
    hD.eq_eval.trans (Matrix.CompactSVD.eval_def D)
  calc J * (D.V * D.Vᵀ)
      = (D.U * Matrix.diagonal D.s * D.Vᵀ) * (D.V * D.Vᵀ) := congrArg (· * _) hJeq
    _ = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * D.Vᵀ := by simp only [Matrix.mul_assoc]
    _ = D.U * Matrix.diagonal D.s * D.Vᵀ := by rw [hD.V_transpose_mul_V, Matrix.mul_one]
    _ = J := hJeq.symm

private lemma inner_toEuclideanLin_le_l2_opNorm_mul_norm_sq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ⟪x, A.toEuclideanLin x⟫_ℝ ≤ ‖A‖ * ‖x‖ ^ 2 := by
  have hop : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin m)).trans
      LinearMap.toContinuousLinearMap A).le_opNorm x
  calc ⟪x, A.toEuclideanLin x⟫_ℝ
      ≤ |⟪x, A.toEuclideanLin x⟫_ℝ| := le_abs_self _
    _ ≤ ‖x‖ * ‖A.toEuclideanLin x‖ := abs_real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring

private lemma diagonal_eigenvalue_bounds {r : ℕ} [Nonempty (Fin r)] {Λ : Fin r → ℝ} {lo hi : ℝ}
    (hlo : ∀ i, lo ≤ Λ i) (hhi : ∀ i, Λ i ≤ hi) :
    lo ≤ (Matrix.isHermitian_diagonal Λ).minEigenvalue ∧
      (Matrix.isHermitian_diagonal Λ).maxEigenvalue ≤ hi := by
  let hL := Matrix.isHermitian_diagonal Λ
  have hquad_of : ∀ a : Fin r,
      ⟪hL.eigenvectorBasis a, (Matrix.diagonal Λ).toEuclideanLin (hL.eigenvectorBasis a)⟫_ℝ =
        hL.eigenvalues a ∧
      ∑ i : Fin r, (hL.eigenvectorBasis a).ofLp i ^ 2 = 1 := by
    intro a
    have hu_norm : ‖hL.eigenvectorBasis a‖ = 1 := hL.eigenvectorBasis.norm_eq_one a
    have heig : (Matrix.diagonal Λ).toEuclideanLin (hL.eigenvectorBasis a) =
        hL.eigenvalues a • hL.eigenvectorBasis a := by
      ext i
      simpa [Matrix.toEuclideanLin] using congrFun (hL.mulVec_eigenvectorBasis a) i
    refine ⟨?_, ?_⟩
    · rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    · have hns := EuclideanSpace.norm_sq_eq (hL.eigenvectorBasis a)
      rw [hu_norm, one_pow] at hns
      simpa [Real.norm_eq_abs, sq_abs] using hns.symm
  constructor
  · obtain ⟨a, ha⟩ := hL.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨hq, hsum⟩ := hquad_of a
    rw [← ha, ← hq, inner_diagonal_self_local]
    calc lo = lo * ∑ i : Fin r, (hL.eigenvectorBasis a).ofLp i ^ 2 := by rw [hsum, mul_one]
      _ = ∑ i : Fin r, lo * (hL.eigenvectorBasis a).ofLp i ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin r, Λ i * (hL.eigenvectorBasis a).ofLp i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _)
  · obtain ⟨a, ha⟩ := hL.isGreatest_range_eigenvalues_maxEigenvalue.1
    obtain ⟨hq, hsum⟩ := hquad_of a
    rw [← ha, ← hq, inner_diagonal_self_local]
    calc ∑ i : Fin r, Λ i * (hL.eigenvectorBasis a).ofLp i ^ 2
        ≤ ∑ i : Fin r, hi * (hL.eigenvectorBasis a).ofLp i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)
      _ = hi * ∑ i : Fin r, (hL.eigenvectorBasis a).ofLp i ^ 2 := by rw [Finset.mul_sum]
      _ = hi := by rw [hsum, mul_one]

private lemma norm_orthCols_toEuclideanLin {p r : ℕ} {Q : Matrix (Fin p) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (x : EuclideanSpace ℝ (Fin r)) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_toEuclideanLin_left_local, ← toEuclideanLin_mul_apply, hQ,
      Matrix.toLpLin_one, LinearMap.id_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma exists_nonzero_mem_range_transpose {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : J ≠ 0) :
    ∃ r : EuclideanSpace ℝ (Fin m), Jᵀ.toEuclideanLin r ≠ 0 := by
  have hJT_ne : Jᵀ ≠ 0 :=
    fun h0 ↦ hJ (by rw [← Matrix.transpose_transpose J, h0, Matrix.transpose_zero])
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, Jᵀ i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hJT_ne (Matrix.ext hall)
  refine ⟨EuclideanSpace.single j₀ (1 : ℝ), fun h0 ↦ ?_⟩
  have hcoord : Jᵀ i₀ j₀ = 0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i₀) h0
    change (Jᵀ *ᵥ (EuclideanSpace.single j₀ (1 : ℝ)).ofLp) i₀ = 0 at h1
    simpa only [Matrix.mulVec, dotProduct, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h1
  exact hij₀ hcoord

private lemma sngLinearIter_affine_recurrence {m n k : ℕ}
    (L : EuclideanSpace ℝ (Fin m) → ℝ) (J : Matrix (Fin m) (Fin n) ℝ) (lam η : ℝ)
    (μ : PMF (RowBatch m k)) {θ₀ : EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) {ρ c : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ θ ∈ LinearMap.range Jᵀ.toEuclideanLin,
      ∫ S, g (sngStep J (gradient L (J.toEuclideanLin θ)) lam η S θ) ∂μ.toMeasure ≤
        ρ * g θ + c) :
    ∀ t : ℕ,
      ∫ θ, g θ ∂(sngLinearIterPMF L J lam η μ θ₀ t).toMeasure ≤
        ρ ^ t * g θ₀ + c * ∑ j ∈ Finset.range t, ρ ^ j := by
  intro t
  induction t with
  | zero =>
    rw [sngLinearIterPMF_def, markovIterPMF_zero, integral_pure_toMeasure, pow_zero, one_mul,
      Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
  | succ s ih =>
    rw [sngLinearIterPMF_def,
      integral_markovIterPMF_succ θ₀ _
        (fun _ _ ↦ support_finite_map_of_support_finite μ (Set.toFinite _) _) s,
      ← sngLinearIterPMF_def]
    have hfin_s := support_finite_sngLinearIterPMF L J lam η μ θ₀ s
    calc ∫ θ, (∫ θ', g θ'
            ∂(μ.map (fun S ↦ sngStep J (gradient L (J.toEuclideanLin θ)) lam η S θ)).toMeasure)
          ∂(sngLinearIterPMF L J lam η μ θ₀ s).toMeasure
        ≤ ρ * (∫ θ, g θ ∂(sngLinearIterPMF L J lam η μ θ₀ s).toMeasure) + c := by
          refine integral_le_affine_of_support_finite _ hfin_s ρ c fun θ hθ ↦ ?_
          rw [integral_map_toMeasure_of_support_finite μ (Set.toFinite _)]
          exact hstep θ
            (mem_range_transpose_of_mem_support_sngLinearIterPMF L J lam η μ hθ₀ s hθ)
      _ ≤ ρ * (ρ ^ s * g θ₀ + c * ∑ j ∈ Finset.range s, ρ ^ j) + c := by gcongr
      _ = ρ ^ (s + 1) * g θ₀ + c * ∑ j ∈ Finset.range (s + 1), ρ ^ j := by
          have hgeom : ∑ j ∈ Finset.range (s + 1), ρ ^ j =
              1 + ρ * ∑ j ∈ Finset.range s, ρ ^ j := by
            rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; simp_rw [← pow_succ']; ring
          rw [hgeom, pow_succ']; ring

/-! ### 2. Lemma F.2 and Lemma F.3 -/

private lemma card_pos_eq_rank_of_diagonalize_mul_transpose {m n : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin m) ℝ} {q : Fin m → ℝ}
    (hUTU : Uᵀ * U = 1) (hq_nn : ∀ i, 0 ≤ q i) (hJJT : J * Jᵀ = U * Matrix.diagonal q * Uᵀ) :
    (Finset.univ.filter (fun i : Fin m ↦ 0 < q i)).card = J.rank := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ 0 < q i)
  have hU_inj : Function.Injective U.toEuclideanLin := fun x₁ x₂ hx ↦ by
    have h1 := congrArg Uᵀ.toEuclideanLin hx
    simpa only [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hUTU, Matrix.toLpLin_one,
      LinearMap.id_apply] using h1
  have hrange_JJT : LinearMap.range (J * Jᵀ).toEuclideanLin =
      LinearMap.range (U * Matrix.diagonal q).toEuclideanLin := by
    rw [hJJT]; ext y; constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Uᵀ.toEuclideanLin x, by rw [← toEuclideanLin_mul_apply]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨U.toEuclideanLin z, by
        rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, Matrix.mul_assoc, hUTU, Matrix.mul_one]⟩
  have hfin_lhs : Module.finrank ℝ (LinearMap.range (J * Jᵀ).toEuclideanLin) = s.card := by
    rw [hrange_JJT, Matrix.toLpLin_mul_same, LinearMap.range_comp,
      (Submodule.equivMapOfInjective U.toEuclideanLin hU_inj _).symm.finrank_eq]
    let f : {i : Fin m // i ∈ s} → EuclideanSpace ℝ (Fin m) :=
      fun i ↦ EuclideanSpace.single i.1 (1 : ℝ)
    have hspan : LinearMap.range (Matrix.diagonal q).toEuclideanLin =
        Submodule.span ℝ (Set.range f) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩
        have hdecomp : (Matrix.diagonal q).toEuclideanLin x =
            ∑ i ∈ s, (q i * x.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
          apply WithLp.ofLp_injective 2; ext a
          change (Matrix.diagonal q *ᵥ x.ofLp) a = _
          rw [Matrix.mulVec_diagonal, WithLp.ofLp_sum, Finset.sum_apply]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
          by_cases ha : a ∈ s
          · rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm]) (fun h ↦ absurd ha h)]
            simp
          · rw [le_antisymm (not_lt.mp (by simpa [s] using ha)) (hq_nn a), zero_mul]
            exact (Finset.sum_eq_zero fun b hb ↦ by
              simp [show a ≠ b from fun h ↦ ha (h ▸ hb)]).symm
        rw [hdecomp]
        exact Submodule.sum_mem _ fun i hi ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · intro hy
        refine Submodule.span_induction ?_ ⟨0, map_zero _⟩
          (fun _ _ _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, h₁, h₂]⟩)
          (fun c _ _ ⟨x, hx⟩ ↦ ⟨c • x, by rw [map_smul, hx]⟩) hy
        rintro _ ⟨⟨i, hi⟩, rfl⟩
        refine ⟨(q i)⁻¹ • EuclideanSpace.single i (1 : ℝ),
          WithLp.ofLp_injective 2 <| funext fun a ↦ ?_⟩
        change (Matrix.diagonal q *ᵥ ((q i)⁻¹ • EuclideanSpace.single i (1 : ℝ)).ofLp) a = _
        rw [Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          PiLp.single_apply]
        by_cases hai : a = i
        · subst hai; simp [mul_inv_cancel₀ (Finset.mem_filter.mp hi).2.ne']
        · simp [hai]
    have hli : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i.1) hg
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, f, PiLp.single_apply] at hcoord
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        simp [show i.1 ≠ j.1 from fun h ↦ hji (Subtype.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ i) h)] at hcoord
      simpa using hcoord
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
  have hfin_rhs : Module.finrank ℝ (LinearMap.range (J * Jᵀ).toEuclideanLin) = J.rank := by
    let D₀ := canonicalRankCompactSVD J
    have hD₀ := isRankCompactSVD_canonicalRankCompactSVD J
    have hU₀ : D₀.Uᵀ * D₀.U = 1 := hD₀.U_transpose_mul_U
    have hrange_D₀ : LinearMap.range (J * Jᵀ).toEuclideanLin =
        LinearMap.range D₀.U.toEuclideanLin := by
      rw [hD₀.mul_transpose_self]; ext y; constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(Matrix.diagonal (fun i ↦ D₀.s i ^ 2) * D₀.Uᵀ).toEuclideanLin x, by
          rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc]⟩
      · rintro ⟨z, rfl⟩
        refine ⟨(D₀.U * Matrix.diagonal (fun i ↦ (D₀.s i ^ 2)⁻¹)).toEuclideanLin z, ?_⟩
        rw [← toEuclideanLin_mul_apply]
        have hmul : (D₀.U * Matrix.diagonal (fun i ↦ D₀.s i ^ 2) * D₀.Uᵀ) *
            (D₀.U * Matrix.diagonal (fun i ↦ (D₀.s i ^ 2)⁻¹)) = D₀.U := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc D₀.Uᵀ, hU₀, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          have h1 : (fun i ↦ D₀.s i ^ 2 * (D₀.s i ^ 2)⁻¹) = fun _ ↦ (1 : ℝ) :=
            funext fun i ↦ mul_inv_cancel₀ (pow_ne_zero 2 (hD₀.s_pos i).ne')
          rw [h1, Matrix.diagonal_one, Matrix.mul_one]
        rw [hmul]
    have hinj : Function.Injective D₀.U.toEuclideanLin := fun x₁ x₂ hx ↦ by
      have h1 := congrArg D₀.Uᵀ.toEuclideanLin hx
      simpa only [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hU₀, Matrix.toLpLin_one,
        LinearMap.id_apply] using h1
    rw [hrange_D₀, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  exact hfin_lhs.symm.trans hfin_rhs

private lemma pos_iff_lt_rank_of_antitone {m r : ℕ} {q : Fin m → ℝ}
    (hanti : Antitone q) (hcard : (Finset.univ.filter (fun i : Fin m ↦ 0 < q i)).card = r)
    (i : Fin m) :
    0 < q i ↔ i.1 < r := by
  have hcard_lt : ∀ k ≤ m, (Finset.univ.filter (fun j : Fin m ↦ j.1 < k)).card = k := by
    intro k hk
    let emb : Fin k → Fin m := fun x ↦ ⟨x.1, lt_of_lt_of_le x.2 hk⟩
    have heq : Finset.univ.filter (fun j : Fin m ↦ j.1 < k) = Finset.univ.image emb := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ ⟨⟨j.1, h⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ ↦ by subst hx; exact x.2⟩
    have hinj : Function.Injective emb := fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  constructor
  · intro hqi
    have hle : (Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1 + 1)).card ≤ r :=
      (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, lt_of_lt_of_le hqi (hanti (Nat.lt_succ_iff.mp
          (Finset.mem_filter.mp hj).2))⟩).trans hcard.le
    rw [hcard_lt (i.1 + 1) i.2] at hle; omega
  · intro hir
    by_contra hnot
    have hle : r ≤ (Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1)).card :=
      hcard ▸ Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        by_contra hge
        exact hnot (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (hanti (not_lt.mp hge)))⟩
    rw [hcard_lt i.1 i.2.le] at hle; omega

/-- **Lemma F.2 (Projected Hessian)**: If `H ≻ 0` and `[H, J Jᵀ] = 0`,
there exist a rank-compact SVD `D` of `J` and positive diagonal entries `Λ : Fin J.rank → ℝ` such
that `J⁺ H J = D.V * diagonal Λ * D.Vᵀ`, `H * J = J * (J⁺ H J)`, and every `Λ i` lies in
`[λ_min(H), λ_max(H)]`. -/
theorem exists_rankCompactSVD_proj_hessian_eq_diagonal {m n : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) {J : Matrix (Fin m) (Fin n) ℝ}
    (hcomm : H * (J * Jᵀ) = (J * Jᵀ) * H) :
    ∃ (D : Matrix.CompactSVD m n J.rank) (Λ : Fin J.rank → ℝ),
      IsRankCompactSVD D J ∧
      J.pinv * H * J = D.V * Matrix.diagonal Λ * D.Vᵀ ∧
      H * J = J * (J.pinv * H * J) ∧
      (∀ i : Fin J.rank, 0 < Λ i) ∧
      (∀ [Nonempty (Fin m)] (i : Fin J.rank),
        hH.isHermitian.minEigenvalue ≤ Λ i ∧ Λ i ≤ hH.isHermitian.maxEigenvalue) := by
  have hJJTsymm : (J * Jᵀ)ᵀ = J * Jᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hHsymm : Hᵀ = H := by simpa [Matrix.IsHermitian] using hH.isHermitian
  obtain ⟨U_full, qJJ, qH, hUTU, hUUT, hanti, hJJT, hHdiag⟩ :=
    Matrix.exists_orthogonal_diagonalize_commute (J * Jᵀ) H hJJTsymm hHsymm hcomm.symm
  have hJJT_psd : (J * Jᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose J
  have hqJJ_nn : ∀ i : Fin m, 0 ≤ qJJ i := by
    intro i
    have hdiag_eq : Matrix.diagonal qJJ = U_fullᵀ * (J * Jᵀ) * U_full := by
      rw [hJJT]
      calc Matrix.diagonal qJJ
          = (U_fullᵀ * U_full) * Matrix.diagonal qJJ * (U_fullᵀ * U_full) := by
              rw [hUTU, Matrix.one_mul, Matrix.mul_one]
        _ = U_fullᵀ * (U_full * Matrix.diagonal qJJ * U_fullᵀ) * U_full := by
              simp only [Matrix.mul_assoc]
    have hdiag_psd : (Matrix.diagonal qJJ).PosSemidef := by
      rw [hdiag_eq]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        hJJT_psd.mul_mul_conjTranspose_same U_fullᵀ
    have hq := hdiag_psd.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
    simpa [star_trivial, Matrix.mulVec_diagonal, dotProduct, Pi.single_apply] using hq
  have hcard := card_pos_eq_rank_of_diagonalize_mul_transpose hUTU hqJJ_nn hJJT
  have hpos_iff : ∀ i : Fin m, 0 < qJJ i ↔ i.1 < J.rank :=
    pos_iff_lt_rank_of_antitone hanti hcard
  have hHU : H * U_full = U_full * Matrix.diagonal qH := by
    rw [hHdiag, Matrix.mul_assoc, hUTU, Matrix.mul_one]
  have hqH_pos : ∀ i : Fin m, 0 < qH i := fun i ↦ by
    let u : Fin m → ℝ := fun a ↦ U_full a i
    have hdot : u ⬝ᵥ u = 1 := by
      have h1 : (U_fullᵀ * U_full) i i = 1 := by rw [hUTU]; simp
      simpa [Matrix.mul_apply, dotProduct, u] using h1
    have hHu : H *ᵥ u = qH i • u := funext fun a ↦ by
      have hcol := congrFun (congrFun hHU a) i
      rw [Matrix.mul_diagonal] at hcol
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, u, mul_comm] using hcol
    have hpos := hH.dotProduct_mulVec_pos (x := u) fun h0 ↦ by
      rw [h0, dotProduct_zero] at hdot; norm_num at hdot
    rwa [star_trivial, hHu, dotProduct_smul, hdot, smul_eq_mul, mul_one] at hpos
  let D_U : Matrix (Fin m) (Fin J.rank) ℝ := U_full.submatrix id (Fin.castLE J.rank_le_height)
  let D_s : Fin J.rank → ℝ := fun i ↦ Real.sqrt (qJJ (Fin.castLE J.rank_le_height i))
  let D_V : Matrix (Fin n) (Fin J.rank) ℝ := Jᵀ * D_U * Matrix.diagonal (fun i ↦ (D_s i)⁻¹)
  let D : Matrix.CompactSVD m n J.rank := ⟨D_U, D_s, D_V⟩
  let Λ : Fin J.rank → ℝ := fun i ↦ qH (Fin.castLE J.rank_le_height i)
  have hDU_orth : D_Uᵀ * D_U = 1 := by
    ext a b
    have hab := congrFun (congrFun hUTU (Fin.castLE J.rank_le_height a))
      (Fin.castLE J.rank_le_height b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, D_U] at hab ⊢
    simpa only [(Fin.castLE_injective J.rank_le_height).eq_iff] using hab
  have hDs_pos : ∀ i : Fin J.rank, 0 < D_s i := fun i ↦
    Real.sqrt_pos.mpr ((hpos_iff (Fin.castLE J.rank_le_height i)).mpr i.2)
  have hDs_sq : ∀ i : Fin J.rank, D_s i ^ 2 = qJJ (Fin.castLE J.rank_le_height i) := fun i ↦
    Real.sq_sqrt (hqJJ_nn _)
  have hJJT_compact : J * Jᵀ = D_U * Matrix.diagonal (fun i ↦ D_s i ^ 2) * D_Uᵀ := by
    rw [hJJT]; ext a b
    change (∑ k : Fin m, (U_full * Matrix.diagonal qJJ) a k * U_full b k) =
      ∑ i : Fin J.rank, (D_U * Matrix.diagonal (fun r ↦ D_s r ^ 2)) a i * D_U b i
    simp_rw [Matrix.mul_diagonal]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin m ↦ k.1 < J.rank)
      (Finset.subset_univ _)]
    · symm
      exact Finset.sum_bij (fun i _ ↦ Fin.castLE J.rank_le_height i)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective J.rank_le_height h)
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ ↦ by
          change U_full a (Fin.castLE J.rank_le_height i) * D_s i ^ 2 *
              U_full b (Fin.castLE J.rank_le_height i) = _
          rw [hDs_sq i])
    · intro k _ hk
      have hqk : qJJ k = 0 :=
        le_antisymm (not_lt.mp fun hp ↦
          hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, (hpos_iff k).mp hp⟩)) (hqJJ_nn k)
      rw [hqk, mul_zero, zero_mul]
  have hDV_orth : D_Vᵀ * D_V = 1 := by
    dsimp only [D_V]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.transpose_transpose]
    have hmid : D_Uᵀ * (J * Jᵀ) * D_U = Matrix.diagonal (fun i ↦ D_s i ^ 2) := by
      rw [hJJT_compact]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D_Uᵀ D_U, hDU_orth, Matrix.one_mul, Matrix.mul_one]
    calc Matrix.diagonal (fun i ↦ (D_s i)⁻¹) * (D_Uᵀ * J) *
            (Jᵀ * D_U * Matrix.diagonal (fun i ↦ (D_s i)⁻¹))
        = Matrix.diagonal (fun i ↦ (D_s i)⁻¹) * (D_Uᵀ * (J * Jᵀ) * D_U) *
            Matrix.diagonal (fun i ↦ (D_s i)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [hmid, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            have h1 : (fun i ↦ (D_s i)⁻¹ * D_s i ^ 2 * (D_s i)⁻¹) = fun _ ↦ (1 : ℝ) :=
              funext fun i ↦ by have hs := (hDs_pos i).ne'; field_simp [hs]
            rw [h1, Matrix.diagonal_one]
  have hDU_proj_J : D_U * D_Uᵀ * J = J := by
    have hdiff_zero : (1 - D_U * D_Uᵀ) * J = 0 := by
      apply eq_zero_of_mul_transpose_eq_zero
      rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
      have hleft : (1 - D_U * D_Uᵀ) * (J * Jᵀ) = 0 := by
        rw [hJJT_compact, Matrix.sub_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc D_Uᵀ D_U, hDU_orth, Matrix.one_mul, sub_self]
      calc (1 - D_U * D_Uᵀ) * J * (Jᵀ * (1 - D_U * D_Uᵀ))
          = (1 - D_U * D_Uᵀ) * (J * Jᵀ) * (1 - D_U * D_Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hleft, Matrix.zero_mul]
    exact (sub_eq_zero.mp (by rwa [Matrix.sub_mul, Matrix.one_mul] at hdiff_zero)).symm
  have hJ_fac : J = D_U * Matrix.diagonal D_s * D_Vᵀ := by
    dsimp only [D_V]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.transpose_transpose]
    calc J = D_U * D_Uᵀ * J := hDU_proj_J.symm
      _ = D_U * (Matrix.diagonal D_s * Matrix.diagonal (fun i ↦ (D_s i)⁻¹)) * D_Uᵀ * J := by
            rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ D_s i * (D_s i)⁻¹) = fun _ ↦ (1 : ℝ)
              from funext fun i ↦ mul_inv_cancel₀ (hDs_pos i).ne', Matrix.diagonal_one,
              Matrix.mul_one]
      _ = D_U * Matrix.diagonal D_s * (Matrix.diagonal (fun i ↦ (D_s i)⁻¹) * (D_Uᵀ * J)) := by
            simp only [Matrix.mul_assoc]
  have hD : IsRankCompactSVD D J :=
    isRankCompactSVD_iff.mpr
      ⟨⟨Matrix.isOrthonormalCols_iff.mpr hDU_orth, Matrix.isOrthonormalCols_iff.mpr hDV_orth,
        fun i ↦ (hDs_pos i).le, hJ_fac.trans (Matrix.CompactSVD.eval_def D).symm⟩, rfl,
        fun _ _ hab ↦ Real.sqrt_le_sqrt (hanti (Fin.le_def.mpr hab)), hDs_pos⟩
  have hH_DU : H * D_U = D_U * Matrix.diagonal Λ := by
    ext a i
    have hcol := congrFun (congrFun hHU a) (Fin.castLE J.rank_le_height i)
    rw [Matrix.mul_diagonal] at hcol
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simpa [Matrix.mul_apply, Matrix.submatrix_apply, D_U, Λ] using hcol
  have hHJ_eq : H * J = D_U * Matrix.diagonal Λ * Matrix.diagonal D_s * D_Vᵀ := by
    calc H * J = (H * D_U) * Matrix.diagonal D_s * D_Vᵀ := by
          rw [congrArg (H * ·) hJ_fac]; simp only [Matrix.mul_assoc]
      _ = D_U * Matrix.diagonal Λ * Matrix.diagonal D_s * D_Vᵀ := by rw [hH_DU]
  have hHtilde : J.pinv * H * J = D.V * Matrix.diagonal Λ * D.Vᵀ := by
    rw [Matrix.mul_assoc, hHJ_eq, hD.pinv_eq]; dsimp only [D]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D_Uᵀ D_U, hDU_orth, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ (D_s i)⁻¹)), Matrix.diagonal_mul_diagonal,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ (D_s i)⁻¹ * Λ i * D_s i) = Λ :=
      funext fun i ↦ by have hs := (hDs_pos i).ne'; field_simp [hs]
    rw [h1, Matrix.mul_assoc]
  have hHJ_proj : H * J = J * (J.pinv * H * J) := by
    rw [hHtilde, hHJ_eq]; symm
    calc J * (D.V * Matrix.diagonal Λ * D.Vᵀ)
        = (D_U * Matrix.diagonal D_s * D_Vᵀ) * (D_V * Matrix.diagonal Λ * D_Vᵀ) :=
            congrArg (· * _) hJ_fac
      _ = D_U * (Matrix.diagonal D_s * (D_Vᵀ * D_V) * Matrix.diagonal Λ) * D_Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D_U * Matrix.diagonal Λ * Matrix.diagonal D_s * D_Vᵀ := by
            rw [hDV_orth, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              show (fun i ↦ D_s i * Λ i) = fun i ↦ Λ i * D_s i from funext fun i ↦ mul_comm _ _,
              ← Matrix.diagonal_mul_diagonal]; simp only [Matrix.mul_assoc]
  refine ⟨D, Λ, hD, hHtilde, hHJ_proj, fun i ↦ hqH_pos _, ?_⟩
  intro _ i
  let ei : EuclideanSpace ℝ (Fin m) :=
    U_full.toEuclideanLin (EuclideanSpace.single (Fin.castLE J.rank_le_height i) (1 : ℝ))
  have hei_norm : ‖ei‖ = 1 := by
    rw [norm_orthCols_toEuclideanLin hUTU, PiLp.norm_single, norm_one]
  have hHei : H.toEuclideanLin ei = Λ i • ei := by
    dsimp only [ei]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hHU, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, ← map_smul]
    congr 1; apply WithLp.ofLp_injective 2; ext a
    change (Matrix.diagonal qH *ᵥ
      (EuclideanSpace.single (Fin.castLE J.rank_le_height i) (1 : ℝ)).ofLp) a = _
    rw [Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases ha : a = Fin.castLE J.rank_le_height i
    · subst ha; simp [Λ]
    · simp [ha]
  have hinner : ⟪ei, H.toEuclideanLin ei⟫_ℝ = Λ i := by
    rw [hHei, real_inner_smul_right, real_inner_self_eq_norm_sq, hei_norm, one_pow, mul_one]
  have hlb := hH.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner ei
  have hub := hH.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq ei
  rw [RCLike.re_to_real, hinner, hei_norm, one_pow, mul_one] at hlb hub
  exact ⟨hlb, hub⟩

/-- **Lemma F.2 (`\label{lemma:proj_hess}`, extreme-eigenvalue form)**: When `J ≠ 0`, `Λ` in Lemma
F.2 satisfies `λ_min(H) ≤ λ_min(diagonal Λ) ≤ λ_max(diagonal Λ) ≤ λ_max(H)`. -/
theorem exists_rankCompactSVD_proj_hessian_eigenvalue_bounds {m n : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) {J : Matrix (Fin m) (Fin n) ℝ} (hJ : J ≠ 0)
    (hcomm : H * (J * Jᵀ) = (J * Jᵀ) * H) :
    have : Nonempty (Fin J.rank) := Fin.pos_iff_nonempty.mp (rank_pos_of_ne_zero hJ)
    have : Nonempty (Fin m) :=
      Fin.pos_iff_nonempty.mp (lt_of_lt_of_le (rank_pos_of_ne_zero hJ) J.rank_le_height)
    ∃ (D : Matrix.CompactSVD m n J.rank) (Λ : Fin J.rank → ℝ),
      IsRankCompactSVD D J ∧
      J.pinv * H * J = D.V * Matrix.diagonal Λ * D.Vᵀ ∧
      H * J = J * (J.pinv * H * J) ∧
      hH.isHermitian.minEigenvalue ≤ (Matrix.isHermitian_diagonal Λ).minEigenvalue ∧
      (Matrix.isHermitian_diagonal Λ).minEigenvalue ≤
        (Matrix.isHermitian_diagonal Λ).maxEigenvalue ∧
      (Matrix.isHermitian_diagonal Λ).maxEigenvalue ≤ hH.isHermitian.maxEigenvalue := by
  intro hneR hneM
  obtain ⟨D, Λ, hD, hHtilde, hHJ, _, hbounds⟩ :=
    exists_rankCompactSVD_proj_hessian_eq_diagonal hH hcomm
  have hdb := diagonal_eigenvalue_bounds (fun i ↦ (hbounds i).1) (fun i ↦ (hbounds i).2)
  exact ⟨D, Λ, hD, hHtilde, hHJ, hdb.1,
    (Matrix.isHermitian_diagonal Λ).minEigenvalue_le_maxEigenvalue, hdb.2⟩

/-- **Lemma F.3 (Expected projection)**: Under `S ∼ SVS(J, k, λ)` and
any rank-compact SVD `D` of `J`, `P̄ = D.V * diagonal Λ * D.Vᵀ` with `diagonal Λ - α • 1 ≽ 0`. -/
theorem expectedProj_svsPMF_eq_compactSVD_and_posSemidef_sub_sketchRate {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n J.rank}
    (hD : IsRankCompactSVD D J) (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) :
    ∃ Λ : Fin J.rank → ℝ,
      expectedProj (svsPMF J k lam hlam hpart) J lam = D.V * Matrix.diagonal Λ * D.Vᵀ ∧
      (Matrix.diagonal Λ -
        sketchRate (svsPMF J k lam hlam hpart) J lam •
          (1 : Matrix (Fin J.rank) (Fin J.rank) ℝ)).PosSemidef :=
  ⟨fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i,
    expectedProj_svsPMF_eq_compactSVD hD hk1 hlam hpart,
    posSemidef_diagonal_sub_sketchRate_svsPMF hD hk1 hlam hpart⟩

/-! ### 3. Proposition F.1: Strong Compatibility Convergence -/

private lemma posSemidef_regProj_sub_sq_local {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (S : RowBatch m k) :
    (regProj J lam S - regProj J lam S * regProj J lam S).PosSemidef := by
  let P := regProj J lam S
  have hP : P.PosSemidef := posSemidef_regProj J hlam S
  have h1P : (1 - P).PosSemidef := posSemidef_one_sub_regProj J hlam S
  let R := Matrix.posSemidefRpow (1 / 2) P
  have hRH : Rᴴ = R := (Matrix.isHermitian_posSemidefRpow (1 / 2) P).eq
  have hRR : R * R = P := by
    change Matrix.posSemidefRpow (1 / 2) P * Matrix.posSemidefRpow (1 / 2) P = P
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hP, add_halves,
      Matrix.posSemidefRpow_one hP.isHermitian]
  have hfac : P - P * P = R * (1 - P) * Rᴴ := by
    rw [hRH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hRR]
    calc P - P * P = P - (R * R) * (R * R) := by rw [hRR]
      _ = P - R * (R * R) * R := by simp only [Matrix.mul_assoc]
      _ = P - R * P * R := by rw [hRR]
  change (P - P * P).PosSemidef
  rw [hfac]
  exact h1P.mul_mul_conjTranspose_same R

/-- Upper bound `sketchRate ≤ 1` for the SVS expected projector when `0 ≤ lam`. -/
theorem sketchRate_svsPMF_le_one {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    sketchRate (svsPMF J k lam hlam hpart) J lam ≤ 1 := by
  by_cases hJ : J = 0
  · have hP0 : expectedProj (svsPMF J k lam hlam hpart) J lam = 0 := by
      rw [expectedProj_eq_transpose_mul_expectedWeight_mul,
        show Jᵀ = 0 from by rw [hJ, Matrix.transpose_zero], Matrix.zero_mul, Matrix.zero_mul]
    rw [sketchRate_def, hP0, Matrix.minPosSingularValue_zero]
    exact zero_le_one
  · let D := canonicalRankCompactSVD J
    have hD := isRankCompactSVD_canonicalRankCompactSVD J
    let i₀ : Fin J.rank := ⟨0, rank_pos_of_ne_zero hJ⟩
    let ν := svsPMF J k lam hlam hpart
    let P := expectedProj ν J lam
    have h1P : (1 - P).PosSemidef := by
      have hrew : (1 : Matrix (Fin n) (Fin n) ℝ) - P =
          ∑ S : RowBatch m k, (ν S).toReal • (1 - regProj J lam S) := by
        dsimp only [P]
        rw [expectedProj_eq_sum]
        simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sum_toReal_pmf_univ ν, one_smul]
      rw [hrew]
      have hsum_psd : ∀ s : Finset (RowBatch m k),
          (∑ S ∈ s, (ν S).toReal • (1 - regProj J lam S)).PosSemidef := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp [Matrix.PosSemidef.zero]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          exact ((posSemidef_one_sub_regProj J hlam a).smul ENNReal.toReal_nonneg).add ih
      exact hsum_psd Finset.univ
    let e₀ : EuclideanSpace ℝ (Fin J.rank) := EuclideanSpace.single i₀ (1 : ℝ)
    let v : EuclideanSpace ℝ (Fin n) := D.V.toEuclideanLin e₀
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_orthCols_toEuclideanLin hD.V_transpose_mul_V, PiLp.norm_single, norm_one]
    have hquad_le : ⟪v, P.toEuclideanLin v⟫_ℝ ≤ 1 := by
      have hq := matSeminormSq_nonneg h1P v
      rw [matSeminormSq_def, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply,
        inner_sub_right, real_inner_self_eq_norm_sq, hv_norm, one_pow] at hq
      linarith
    have hquad_eq : ⟪v, P.toEuclideanLin v⟫_ℝ = D.s i₀ ^ 2 * svsCompactDiagEntry J lam k i₀ := by
      dsimp only [P, v]
      rw [expectedProj_svsPMF_eq_compactSVD hD hk1 hlam hpart, Matrix.toLpLin_mul_same,
        Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
        ← inner_toEuclideanLin_transpose_left D.V, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, hD.V_transpose_mul_V, Matrix.toLpLin_one, LinearMap.id_apply,
        inner_diagonal_self_local]
      rw [Finset.sum_eq_single i₀]
      · simp [e₀, D]
      · intro b _ hbi; simp [e₀, hbi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    calc sketchRate ν J lam
        ≤ D.s i₀ ^ 2 * svsCompactDiagEntry J lam k i₀ :=
            sketchRate_svsPMF_le_diag hD hk1 hlam hpart i₀
      _ = ⟪v, P.toEuclideanLin v⟫_ℝ := hquad_eq.symm
      _ ≤ 1 := hquad_le

/-- **Proposition F.1 (Convergence under strong compatibility)**:
For a consistent LLQ problem with `H ≻ 0`, `[H, J Jᵀ] = 0`, `θ₀ ∈ range(Jᵀ)`, `S ∼ SVS(J, k, λ)`,
and `0 ≤ η ≤ 1 / ‖H‖`, the expected squared Euclidean error contracts as
`E[‖θ_t - θ*‖²] ≤ (1 - η * λ_min(H) * α)^t * ‖θ₀ - θ*‖²`. -/
theorem svs_sng_llq_commute_convergence {m n k : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) {J : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : IsConsistentLLQ H J b) (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam)
    (hcomm : H * (J * Jᵀ) = (J * Jᵀ) * H)
    {η : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / ‖H‖)
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin)
    (t : ℕ) :
    let ν := svsPMF J k lam hlam hpart
    let α := sketchRate ν J lam
    let θ_star := llqOptParam H J b
    have : Nonempty (Fin m) :=
      Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hk1 (le_of_svsPartition_pos hpart))
    ∫ θ, ‖θ - θ_star‖ ^ 2 ∂(sngLinearIterPMF (llqLoss H b) J lam η ν θ₀ t).toMeasure ≤
      (1 - η * hH.isHermitian.minEigenvalue * α) ^ t * ‖θ₀ - θ_star‖ ^ 2 := by
  intro ν α θ_star hm_ne
  have hH_norm_eq : ‖H‖ = hH.isHermitian.maxEigenvalue := hH.posSemidef.l2_opNorm_eq_maxEigenvalue
  have hmin_pos : 0 < hH.isHermitian.minEigenvalue := hH.minEigenvalue_pos
  have hmin_le_norm : hH.isHermitian.minEigenvalue ≤ ‖H‖ :=
    hH_norm_eq ▸ hH.isHermitian.minEigenvalue_le_maxEigenvalue
  have hH_norm_pos : 0 < ‖H‖ := lt_of_lt_of_le hmin_pos hmin_le_norm
  have hα_nn : 0 ≤ α := sketchRate_nonneg ν J lam
  have hrate_nn : 0 ≤ 1 - η * hH.isHermitian.minEigenvalue * α := by
    have h1 := mul_le_mul (mul_le_mul hη_le hmin_le_norm hmin_pos.le (by positivity))
      (sketchRate_svsPMF_le_one hk1 hlam hpart) hα_nn (by positivity)
    rw [one_div_mul_cancel hH_norm_pos.ne', mul_one] at h1; linarith
  obtain ⟨D, Λ_H, hD, hHtilde, hHJ, hΛH_pos, hΛH_bounds⟩ :=
    exists_rankCompactSVD_proj_hessian_eq_diagonal hH hcomm
  let H_tilde : Matrix (Fin n) (Fin n) ℝ := J.pinv * H * J
  let Λ_P : Fin J.rank → ℝ := fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i
  let P_bar : Matrix (Fin n) (Fin n) ℝ := expectedProj ν J lam
  have hP_bar : P_bar = D.V * Matrix.diagonal Λ_P * D.Vᵀ :=
    expectedProj_svsPMF_eq_compactSVD hD hk1 hlam hpart
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  have hHtilde_T : H_tildeᵀ = H_tilde := by
    change (J.pinv * H * J)ᵀ = J.pinv * H * J
    rw [hHtilde, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hHJ_star : H.toEuclideanLin (J.toEuclideanLin θ_star) = b :=
    mulVec_llqOptParam_eq_of_isConsistentLLQ hH hcons
  have hθ_star_mem : θ_star ∈ LinearMap.range Jᵀ.toEuclideanLin :=
    llqOptParam_mem_range hH.isHermitian J b
  have hPbar_Htilde : P_bar * H_tilde =
      D.V * Matrix.diagonal (fun i ↦ Λ_P i * Λ_H i) * D.Vᵀ := by
    rw [hP_bar, show H_tilde = D.V * Matrix.diagonal Λ_H * D.Vᵀ from hHtilde]
    calc (D.V * Matrix.diagonal Λ_P * D.Vᵀ) * (D.V * Matrix.diagonal Λ_H * D.Vᵀ)
        = D.V * (Matrix.diagonal Λ_P * (D.Vᵀ * D.V) * Matrix.diagonal Λ_H) * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun i ↦ Λ_P i * Λ_H i) * D.Vᵀ := by
            rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have hHPH : H_tilde * P_bar * H_tilde =
      D.V * Matrix.diagonal (fun i ↦ Λ_P i * Λ_H i ^ 2) * D.Vᵀ := by
    rw [Matrix.mul_assoc, hPbar_Htilde, show H_tilde =
      D.V * Matrix.diagonal Λ_H * D.Vᵀ from hHtilde]
    calc (D.V * Matrix.diagonal Λ_H * D.Vᵀ) *
            (D.V * Matrix.diagonal (fun i ↦ Λ_P i * Λ_H i) * D.Vᵀ)
        = D.V * (Matrix.diagonal Λ_H * (D.Vᵀ * D.V) *
            Matrix.diagonal (fun i ↦ Λ_P i * Λ_H i)) * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun i ↦ Λ_P i * Λ_H i ^ 2) * D.Vᵀ := by
            rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              show (fun i ↦ Λ_H i * (Λ_P i * Λ_H i)) = fun i ↦ Λ_P i * Λ_H i ^ 2 from
                funext fun i ↦ by ring]
  have hone_step : ∀ θ ∈ LinearMap.range Jᵀ.toEuclideanLin,
      ∫ S, ‖sngStep J (gradient (llqLoss H b) (J.toEuclideanLin θ)) lam η S θ - θ_star‖ ^ 2
          ∂ν.toMeasure ≤
        (1 - η * hH.isHermitian.minEigenvalue * α) * ‖θ - θ_star‖ ^ 2 := by
    intro θ hθ
    let δ : EuclideanSpace ℝ (Fin n) := θ - θ_star
    have hδ_mem : δ ∈ LinearMap.range Jᵀ.toEuclideanLin := Submodule.sub_mem _ hθ hθ_star_mem
    have hgrad : gradient (llqLoss H b) (J.toEuclideanLin θ) =
        (J * H_tilde).toEuclideanLin δ := by
      rw [gradient_llqLoss hH.isHermitian, ← hHJ_star, ← map_sub, ← map_sub,
        ← toEuclideanLin_mul_apply, hHJ]
    have hstep_eq : ∀ S : RowBatch m k,
        sngStep J (gradient (llqLoss H b) (J.toEuclideanLin θ)) lam η S θ - θ_star =
          δ - η • (regProj J lam S * H_tilde).toEuclideanLin δ := by
      intro S
      have hmat : regPinv (subMat S J) lam * subMat S (J * H_tilde) =
          regProj J lam S * H_tilde := by
        simp only [regProj_def, subMat_def, Matrix.mul_assoc]
      rw [sngStep_def, hgrad, subVec_toEuclideanLin, ← toEuclideanLin_mul_apply, hmat]
      dsimp only [δ]; abel
    have hpt_bound : ∀ S : RowBatch m k,
        ‖sngStep J (gradient (llqLoss H b) (J.toEuclideanLin θ)) lam η S θ - θ_star‖ ^ 2 ≤
          ‖δ‖ ^ 2 - 2 * η * ⟪δ, (regProj J lam S * H_tilde).toEuclideanLin δ⟫_ℝ +
            η ^ 2 * ⟪δ, (H_tilde * regProj J lam S * H_tilde).toEuclideanLin δ⟫_ℝ := by
      intro S
      rw [hstep_eq S, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη0, mul_pow,
        real_inner_smul_right]
      have hPS_symm : (regProj J lam S)ᵀ = regProj J lam S := by
        simpa [Matrix.IsHermitian] using (posSemidef_regProj J hlam S).isHermitian
      have hsq_le : ‖(regProj J lam S * H_tilde).toEuclideanLin δ‖ ^ 2 ≤
          ⟪δ, (H_tilde * regProj J lam S * H_tilde).toEuclideanLin δ⟫_ℝ := by
        let w : EuclideanSpace ℝ (Fin n) := H_tilde.toEuclideanLin δ
        have h1 : ‖(regProj J lam S * H_tilde).toEuclideanLin δ‖ ^ 2 =
            ⟪w, (regProj J lam S * regProj J lam S).toEuclideanLin w⟫_ℝ := by
          rw [toEuclideanLin_mul_apply, ← real_inner_self_eq_norm_sq,
            inner_toEuclideanLin_left_local, hPS_symm, ← toEuclideanLin_mul_apply]
        have h2 : ⟪δ, (H_tilde * regProj J lam S * H_tilde).toEuclideanLin δ⟫_ℝ =
            ⟪w, (regProj J lam S).toEuclideanLin w⟫_ℝ := by
          rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
            ← inner_toEuclideanLin_transpose_left H_tilde, hHtilde_T]
        have hq := matSeminormSq_nonneg (posSemidef_regProj_sub_sq_local J hlam S) w
        rw [matSeminormSq_def, map_sub, LinearMap.sub_apply, inner_sub_right] at hq
        linarith
      nlinarith [sq_nonneg η]
    have hexp_le :
        ∫ S, ‖sngStep J (gradient (llqLoss H b) (J.toEuclideanLin θ)) lam η S θ - θ_star‖ ^ 2
            ∂ν.toMeasure ≤
          ‖δ‖ ^ 2 - 2 * η * ⟪δ, (P_bar * H_tilde).toEuclideanLin δ⟫_ℝ +
            η ^ 2 * ⟪δ, (H_tilde * P_bar * H_tilde).toEuclideanLin δ⟫_ℝ := by
      rw [integral_rowBatch_eq_sum]
      calc ∑ S : RowBatch m k, (ν S).toReal •
              ‖sngStep J (gradient (llqLoss H b) (J.toEuclideanLin θ)) lam η S θ - θ_star‖ ^ 2
          ≤ ∑ S : RowBatch m k, (ν S).toReal *
              (‖δ‖ ^ 2 - 2 * η * ⟪δ, (regProj J lam S * H_tilde).toEuclideanLin δ⟫_ℝ +
                η ^ 2 * ⟪δ, (H_tilde * regProj J lam S * H_tilde).toEuclideanLin δ⟫_ℝ) :=
            Finset.sum_le_sum fun S _ ↦ by
              rw [smul_eq_mul]
              exact mul_le_mul_of_nonneg_left (hpt_bound S) ENNReal.toReal_nonneg
        _ = ‖δ‖ ^ 2 - 2 * η * ⟪δ, (P_bar * H_tilde).toEuclideanLin δ⟫_ℝ +
              η ^ 2 * ⟪δ, (H_tilde * P_bar * H_tilde).toEuclideanLin δ⟫_ℝ := by
            simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            have hterm1 : (∑ S : RowBatch m k, (ν S).toReal * ‖δ‖ ^ 2) = ‖δ‖ ^ 2 := by
              rw [← Finset.sum_mul, sum_toReal_pmf_univ ν, one_mul]
            have hterm2 : (∑ S : RowBatch m k,
                (ν S).toReal * (2 * η * ⟪δ, (regProj J lam S * H_tilde).toEuclideanLin δ⟫_ℝ)) =
                2 * η * ⟪δ, (P_bar * H_tilde).toEuclideanLin δ⟫_ℝ := by
              have hmat : P_bar * H_tilde =
                  ∑ S : RowBatch m k, (ν S).toReal • (regProj J lam S * H_tilde) := by
                simp only [P_bar, expectedProj_eq_sum, Matrix.sum_mul, Matrix.smul_mul]
              rw [hmat, map_sum, LinearMap.sum_apply, inner_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ ↦ by
                rw [map_smul, LinearMap.smul_apply, real_inner_smul_right]; ring
            have hterm3 : (∑ S : RowBatch m k,
                (ν S).toReal *
                  (η ^ 2 * ⟪δ, (H_tilde * regProj J lam S * H_tilde).toEuclideanLin δ⟫_ℝ)) =
                η ^ 2 * ⟪δ, (H_tilde * P_bar * H_tilde).toEuclideanLin δ⟫_ℝ := by
              have hmat : H_tilde * P_bar * H_tilde =
                  ∑ S : RowBatch m k, (ν S).toReal • (H_tilde * regProj J lam S * H_tilde) := by
                simp only [P_bar, expectedProj_eq_sum, Matrix.mul_sum, Matrix.sum_mul,
                  Matrix.mul_smul, Matrix.smul_mul]
              rw [hmat, map_sum, LinearMap.sum_apply, inner_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ ↦ by
                rw [map_smul, LinearMap.smul_apply, real_inner_smul_right]; ring
            rw [hterm1, hterm2, hterm3]
    let z : EuclideanSpace ℝ (Fin J.rank) := D.Vᵀ.toEuclideanLin δ
    have hz_norm : ‖z‖ = ‖δ‖ := (hD.mul_transpose_V_toEuclideanLin_of_mem_range hδ_mem).2
    have hδ_sq : ‖δ‖ ^ 2 = ∑ i : Fin J.rank, z.ofLp i ^ 2 := by
      rw [← hz_norm, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hquad1 : ⟪δ, (P_bar * H_tilde).toEuclideanLin δ⟫_ℝ =
        ∑ i : Fin J.rank, (Λ_P i * Λ_H i) * z.ofLp i ^ 2 := by
      rw [hPbar_Htilde, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        ← inner_toEuclideanLin_transpose_left D.V, inner_diagonal_self_local]
    have hquad2 : ⟪δ, (H_tilde * P_bar * H_tilde).toEuclideanLin δ⟫_ℝ =
        ∑ i : Fin J.rank, (Λ_P i * Λ_H i ^ 2) * z.ofLp i ^ 2 := by
      rw [hHPH, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        ← inner_toEuclideanLin_transpose_left D.V, inner_diagonal_self_local]
    refine hexp_le.trans ?_
    rw [hδ_sq, hquad1, hquad2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hΛP_ge : α ≤ Λ_P i := sketchRate_svsPMF_le_diag hD hk1 hlam hpart i
    have hΛP_pos : 0 < Λ_P i :=
      mul_pos (pow_pos (hD.s_pos i) 2) (svsCompactDiagEntry_pos hk1 hlam hpart i)
    have hηΛH_le : η * Λ_H i ≤ 1 := by
      calc η * Λ_H i ≤ (1 / ‖H‖) * ‖H‖ :=
            mul_le_mul hη_le (hH_norm_eq ▸ (hΛH_bounds i).2) (hΛH_pos i).le (by positivity)
        _ = 1 := one_div_mul_cancel hH_norm_pos.ne'
    have hcoeff_le :
        1 - 2 * η * (Λ_P i * Λ_H i) + η ^ 2 * (Λ_P i * Λ_H i ^ 2) ≤
          1 - η * hH.isHermitian.minEigenvalue * α := by
      have hquad_step : η ^ 2 * (Λ_P i * Λ_H i ^ 2) ≤ η * (Λ_P i * Λ_H i) := by
        rw [show η ^ 2 * (Λ_P i * Λ_H i ^ 2) = (η * (Λ_P i * Λ_H i)) * (η * Λ_H i) by ring]
        exact mul_le_of_le_one_right (mul_nonneg hη0 (mul_nonneg hΛP_pos.le (hΛH_pos i).le))
          hηΛH_le
      have hprod_ge : η * hH.isHermitian.minEigenvalue * α ≤ η * (Λ_P i * Λ_H i) := by
        have h1 := mul_le_mul_of_nonneg_left
          (mul_le_mul (hΛH_bounds i).1 hΛP_ge hα_nn (hΛH_pos i).le) hη0
        linarith
      linarith
    rw [show z.ofLp i ^ 2 - 2 * η * (Λ_P i * Λ_H i * z.ofLp i ^ 2) +
        η ^ 2 * (Λ_P i * Λ_H i ^ 2 * z.ofLp i ^ 2) =
      (1 - 2 * η * (Λ_P i * Λ_H i) + η ^ 2 * (Λ_P i * Λ_H i ^ 2)) * z.ofLp i ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
  simpa using sngLinearIter_affine_recurrence (llqLoss H b) J lam η ν hθ₀
    (fun θ ↦ ‖θ - θ_star‖ ^ 2) hrate_nn (c := 0) (fun θ hθ ↦ by simpa using hone_step θ hθ) t

/-! ### 4. Co-coercivity, Range Minimizer, and Theorem G.1 -/

private lemma convexOn_of_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} {f : E → ℝ} (hσ : 0 ≤ σ) (hf : StrongConvexOn Set.univ σ f) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsc := hf.2 hx hy ha hb hab
  have hnonneg : 0 ≤ a * b * (σ / 2) * ‖x - y‖ ^ 2 := by positivity
  simp only [smul_eq_mul] at hsc ⊢; linarith

/-- **Garrigos–Gower (2023) Lemma 2.29 (Bregman co-coercivity)**: For `0 < L_smooth`, `0 ≤ σ`,
`σ`-strongly convex (hence convex) `L`, and `L_smooth`-Lipschitz gradient `gradient L`,
`2 * ‖∇L(v) - ∇L(v*)‖² ≤ 4 * L_smooth * (L(v) - L(v*) - ⟪∇L(v*), v - v*⟫)`. -/
theorem two_mul_norm_grad_sub_sq_le_four_mul_bregman {m : ℕ} {L_smooth σ : ℝ}
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hLs : 0 < L_smooth) (hσ : 0 ≤ σ)
    (hL_strong : StrongConvexOn Set.univ σ L)
    (hL_smooth : TauCeti.HasLipschitzGrad L_smooth L (gradient L))
    (v v_star : EuclideanSpace ℝ (Fin m)) :
    2 * ‖gradient L v - gradient L v_star‖ ^ 2 ≤
      4 * L_smooth * (L v - L v_star - ⟪gradient L v_star, v - v_star⟫_ℝ) := by
  have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hLs
    (convexOn_of_strongConvexOn hσ hL_strong) hL_smooth.hasFDerivAt
    (fun u w ↦ hL_smooth.apply_le_add_inner_add_div_norm_sq u w) v_star v
  have hmul := mul_le_mul_of_nonneg_left hbreg (by positivity : 0 ≤ 4 * L_smooth)
  rwa [show 4 * L_smooth * (1 / (2 * L_smooth) * ‖gradient L v - gradient L v_star‖ ^ 2) =
      2 * ‖gradient L v - gradient L v_star‖ ^ 2 by field_simp [hLs.ne']; ring] at hmul

private lemma exists_global_isMinOn_of_strongConvexOn_continuous {r : ℕ} {μ : ℝ}
    {φ : EuclideanSpace ℝ (Fin r) → ℝ} (hμ : 0 < μ) (hφ_strong : StrongConvexOn Set.univ μ φ)
    (hφ_cont : Continuous φ) :
    ∃ z_star : EuclideanSpace ℝ (Fin r), IsMinOn φ Set.univ z_star := by
  obtain ⟨u₀, _, hu₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin r)) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hφ_cont.continuousOn
  let M : ℝ := φ u₀
  let R : ℝ := 1 + 2 * (|M - φ 0| + 1) / μ
  have hR_gt1 : 1 < R := by
    have : 0 < 2 * (|M - φ 0| + 1) / μ := by positivity
    linarith
  obtain ⟨z_star, _, hz_star⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin r)) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (by linarith)⟩ hφ_cont.continuousOn
  refine ⟨z_star, fun z _ ↦ ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) R
  · exact hz_star hz
  · have hnorm_gt : R < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hnorm_pos : 0 < ‖z‖ := by linarith
    have ha_pos : 0 < 1 / ‖z‖ := one_div_pos.mpr hnorm_pos
    have hb_pos : 0 < 1 - 1 / ‖z‖ := sub_pos.mpr ((div_lt_one hnorm_pos).mpr (by linarith))
    let u : EuclideanSpace ℝ (Fin r) :=
      (1 / ‖z‖) • z + (1 - 1 / ‖z‖) • (0 : EuclideanSpace ℝ (Fin r))
    have hu_norm : ‖u‖ = 1 := by
      rw [show u = (1 / ‖z‖) • z by simp [u], norm_smul, Real.norm_of_nonneg ha_pos.le,
        one_div_mul_cancel hnorm_pos.ne']
    have hM_le : M ≤ φ u := hu₀ (by rw [Metric.mem_closedBall, dist_zero_right, hu_norm])
    have hsc := hφ_strong.2 (Set.mem_univ z) (Set.mem_univ 0) ha_pos.le hb_pos.le (by ring)
    simp only [smul_eq_mul, sub_zero] at hsc
    rw [show 1 / ‖z‖ * (1 - 1 / ‖z‖) * (μ / 2 * ‖z‖ ^ 2) = μ / 2 * (‖z‖ - 1) by
      field_simp [hnorm_pos.ne']] at hsc
    have hstep1 : |M - φ 0| + 1 < μ / 2 * (‖z‖ - 1) := by
      have h2 := mul_lt_mul_of_pos_left (show 2 * (|M - φ 0| + 1) / μ < ‖z‖ - 1 by linarith)
        (by positivity : 0 < μ / 2)
      rw [show μ / 2 * (2 * (|M - φ 0| + 1) / μ) = |M - φ 0| + 1 by field_simp [hμ.ne']] at h2
      linarith
    have hM_abs : φ 0 - M ≤ |M - φ 0| := by linarith [neg_le_abs (M - φ 0)]
    have hφ0_lt : φ 0 < φ z :=
      sub_pos.mp (pos_of_mul_pos_right (by linarith : 0 < (1 / ‖z‖) * (φ z - φ 0)) ha_pos.le)
    exact (hz_star (Metric.mem_closedBall_self (by linarith))).trans hφ0_lt.le

/-- Existence and uniqueness of the minimizer of `θ ↦ L(J θ)` within `range(Jᵀ)` for a continuous
`σ`-strongly convex (`0 < σ`) function `L`, together with global optimality on `Set.univ`. -/
theorem existsUnique_isMinOn_range_transpose_of_strongConvexOn {m n : ℕ}
    {L : EuclideanSpace ℝ (Fin m) → ℝ} {J : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hL_strong : StrongConvexOn Set.univ σ L) (hL_cont : Continuous L) :
    ∃! θ_star : EuclideanSpace ℝ (Fin n),
      θ_star ∈ LinearMap.range Jᵀ.toEuclideanLin ∧
      IsMinOn (fun θ ↦ L (J.toEuclideanLin θ)) (LinearMap.range Jᵀ.toEuclideanLin) θ_star ∧
      IsMinOn (fun θ ↦ L (J.toEuclideanLin θ)) Set.univ θ_star := by
  by_cases hJ : J = 0
  · refine ⟨0, ⟨Submodule.zero_mem _, fun θ _ ↦ by simp [hJ], fun θ _ ↦ by simp [hJ]⟩, ?_⟩
    rintro θ ⟨⟨r, hr⟩, _, _⟩
    simpa [hJ] using hr.symm
  · let D := canonicalRankCompactSVD J
    have hD := isRankCompactSVD_canonicalRankCompactSVD J
    let i_last : Fin J.rank := ⟨J.rank - 1, Nat.sub_lt (rank_pos_of_ne_zero hJ) Nat.one_pos⟩
    let s_min : ℝ := D.s i_last
    have hs_min_pos : 0 < s_min := hD.s_pos i_last
    have hJV_eq : J * D.V = D.U * Matrix.diagonal D.s := by
      calc J * D.V = (D.U * Matrix.diagonal D.s * D.Vᵀ) * D.V :=
            congrArg (· * _) (hD.eq_eval.trans (Matrix.CompactSVD.eval_def D))
        _ = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
        _ = D.U * Matrix.diagonal D.s := by rw [hD.V_transpose_mul_V, Matrix.mul_one]
    have hJV_lb : ∀ z : EuclideanSpace ℝ (Fin J.rank),
        s_min ^ 2 * ‖z‖ ^ 2 ≤ ‖J.toEuclideanLin (D.V.toEuclideanLin z)‖ ^ 2 := by
      intro z
      have hnorm_U : ‖J.toEuclideanLin (D.V.toEuclideanLin z)‖ ^ 2 =
          ‖(Matrix.diagonal D.s).toEuclideanLin z‖ ^ 2 := by
        rw [← toEuclideanLin_mul_apply, hJV_eq, toEuclideanLin_mul_apply,
          ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left_local, ← toEuclideanLin_mul_apply,
          hD.U_transpose_mul_U, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
      rw [hnorm_U, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change s_min ^ 2 * ‖z.ofLp i‖ ^ 2 ≤ ‖(Matrix.diagonal D.s *ᵥ z.ofLp) i‖ ^ 2
      rw [Matrix.mulVec_diagonal, norm_mul, mul_pow, Real.norm_of_nonneg (hD.s_pos i).le]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hs_min_pos.le (hD.antitone_s (Nat.le_sub_one_of_lt i.2)) 2) (sq_nonneg _)
    let φ : EuclideanSpace ℝ (Fin J.rank) → ℝ :=
      fun z ↦ L (J.toEuclideanLin (D.V.toEuclideanLin z))
    have hφ_strong : StrongConvexOn Set.univ (σ * s_min ^ 2) φ := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      have hlin : J.toEuclideanLin (D.V.toEuclideanLin (a • z₁ + b • z₂)) =
          a • J.toEuclideanLin (D.V.toEuclideanLin z₁) +
            b • J.toEuclideanLin (D.V.toEuclideanLin z₂) := by simp only [map_add, map_smul]
      have hsc := hL_strong.2 (Set.mem_univ (J.toEuclideanLin (D.V.toEuclideanLin z₁)))
        (Set.mem_univ (J.toEuclideanLin (D.V.toEuclideanLin z₂))) ha hb hab
      rw [← hlin, ← map_sub, ← map_sub] at hsc
      have hmul : a * b * (σ * s_min ^ 2 / 2) * ‖z₁ - z₂‖ ^ 2 ≤
          a * b * (σ / 2) * ‖J.toEuclideanLin (D.V.toEuclideanLin (z₁ - z₂))‖ ^ 2 := by
        rw [show a * b * (σ * s_min ^ 2 / 2) * ‖z₁ - z₂‖ ^ 2 =
            a * b * (σ / 2) * (s_min ^ 2 * ‖z₁ - z₂‖ ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left (hJV_lb (z₁ - z₂)) (by positivity)
      simp only [φ, smul_eq_mul] at hsc ⊢; linarith
    have hφ_cont : Continuous φ :=
      hL_cont.comp ((J.toEuclideanLin.toContinuousLinearMap).continuous.comp
        (D.V.toEuclideanLin.toContinuousLinearMap).continuous)
    obtain ⟨z_star, hz_min⟩ :=
      exists_global_isMinOn_of_strongConvexOn_continuous (mul_pos hσ (pow_pos hs_min_pos 2))
        hφ_strong hφ_cont
    let θ_star : EuclideanSpace ℝ (Fin n) := D.V.toEuclideanLin z_star
    have hθ_mem : θ_star ∈ LinearMap.range Jᵀ.toEuclideanLin := by
      rw [← hD.range_V_eq_range_transpose]; exact ⟨z_star, rfl⟩
    have hθ_glob : IsMinOn (fun θ ↦ L (J.toEuclideanLin θ)) Set.univ θ_star := by
      intro θ _
      change L (J.toEuclideanLin θ_star) ≤ L (J.toEuclideanLin θ)
      rw [show J.toEuclideanLin θ = J.toEuclideanLin (D.V.toEuclideanLin (D.Vᵀ.toEuclideanLin θ)) by
        rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc,
          mul_V_mul_transpose_V hD]]
      exact hz_min (Set.mem_univ (D.Vᵀ.toEuclideanLin θ))
    refine ⟨θ_star, ⟨hθ_mem, fun θ _ ↦ hθ_glob (Set.mem_univ θ), hθ_glob⟩, ?_⟩
    rintro θ' ⟨hθ'_mem, hθ'_min, _⟩
    rw [← hD.range_V_eq_range_transpose] at hθ'_mem
    rcases hθ'_mem with ⟨z', rfl⟩
    have hle1 : φ z_star ≤ φ z' := hz_min (Set.mem_univ z')
    have hle2 : φ z' ≤ φ z_star := hθ'_min hθ_mem
    have hquad := hφ_strong.half_mul_norm_sub_sq_le_of_isMin hz_min z'
    have hzero : ‖z' - z_star‖ ^ 2 = 0 := by
      have hμ_pos : 0 < σ * s_min ^ 2 / 2 := by positivity
      nlinarith [sq_nonneg ‖z' - z_star‖]
    rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))]

/-- First-order optimality condition `Jᵀ ∇L(J θ*) = 0` for any range-constrained minimizer
`θ* ∈ range(Jᵀ)` when `L` is differentiable at `J θ*`. -/
theorem transpose_mul_gradient_eq_zero_of_isMinOn_range_transpose {m n : ℕ}
    {L : EuclideanSpace ℝ (Fin m) → ℝ} {J : Matrix (Fin m) (Fin n) ℝ}
    {θ_star : EuclideanSpace ℝ (Fin n)}
    (hθ_min : IsMinOn (fun θ ↦ L (J.toEuclideanLin θ)) (LinearMap.range Jᵀ.toEuclideanLin) θ_star)
    (hL_diff : DifferentiableAt ℝ L (J.toEuclideanLin θ_star)) :
    Jᵀ.toEuclideanLin (gradient L (J.toEuclideanLin θ_star)) = 0 := by
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hglob : IsMinOn (L ∘ J.toEuclideanLin) Set.univ θ_star := by
    intro θ _
    change L (J.toEuclideanLin θ_star) ≤ L (J.toEuclideanLin θ)
    have hmem : (D.V * D.Vᵀ).toEuclideanLin θ ∈ LinearMap.range Jᵀ.toEuclideanLin := by
      rw [← hD.range_V_eq_range_transpose]
      exact ⟨D.Vᵀ.toEuclideanLin θ, by rw [← toEuclideanLin_mul_apply]⟩
    have hle : L (J.toEuclideanLin θ_star) ≤
        L (J.toEuclideanLin ((D.V * D.Vᵀ).toEuclideanLin θ)) := hθ_min hmem
    rwa [← toEuclideanLin_mul_apply, mul_V_mul_transpose_V hD] at hle
  have hgrad0 : gradient (L ∘ J.toEuclideanLin) θ_star = 0 :=
    ext_inner_right ℝ fun h ↦ by
      rw [inner_gradient_left, (hglob.isLocalMin Filter.univ_mem).fderiv_eq_zero]; simp
  have hv_diff : DifferentiableAt ℝ J.toEuclideanLin θ_star :=
    J.toEuclideanLin.toContinuousLinearMap.differentiableAt
  have hchain := gradient_comp_eq_transpose_paramJacobian hv_diff hL_diff
  rw [paramJacobian_toEuclideanLin, paramResidual_def] at hchain
  rw [← hchain, hgrad0]

private lemma integral_matSeminormSq_pinv_sngPrecond_eq {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    ∫ S, matSeminormSq (sngPrecond μ J lam).pinv
        ((regPinv (subMat S J) lam).toEuclideanLin (subVec S r)) ∂μ.toMeasure =
      ⟪r, (secondMomentMat μ J lam).toEuclideanLin r⟫_ℝ := by
  let W := sngPrecond μ J lam
  rw [integral_rowBatch_eq_sum, secondMomentMat_eq_sum, map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, smul_eq_mul, matSeminormSq_def]
  congr 1
  let B : Matrix (Fin n) (Fin m) ℝ := regPinv (subMat S J) lam * batchSelect S
  have hmat_eq : (batchSelect S)ᵀ * (regPinv (subMat S J) lam)ᵀ * W.pinv *
      regPinv (subMat S J) lam * batchSelect S = Bᵀ * W.pinv * B := by
    simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
  have hBr : B.toEuclideanLin r = (regPinv (subMat S J) lam).toEuclideanLin (subVec S r) := by
    rw [subVec_def, ← toEuclideanLin_mul_apply]
  rw [hmat_eq, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    ← inner_toEuclideanLin_left_local B r, hBr]

private lemma secondMomentGamma_svsPMF_pos_of_ne_zero {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : J ≠ 0) (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    0 < secondMomentGamma (svsPMF J k lam hlam hpart) J lam := by
  let ν := svsPMF J k lam hlam hpart
  let W := sngPrecond ν J lam
  rw [secondMomentGamma_def, norm_pos_iff]
  intro hM0
  obtain ⟨r, hJTr_ne⟩ := exists_nonzero_mem_range_transpose hJ
  have hsum0 : ∑ S : RowBatch m k, (ν S).toReal *
      matSeminormSq W.pinv ((regPinv (subMat S J) lam).toEuclideanLin (subVec S r)) = 0 := by
    have heq := integral_matSeminormSq_pinv_sngPrecond_eq ν J lam r
    rw [integral_rowBatch_eq_sum, hM0, map_zero, LinearMap.zero_apply, inner_zero_right] at heq
    simpa only [smul_eq_mul] using heq
  have hWpinv_psd : W.pinv.PosSemidef := posSemidef_pinv (posSemidef_sngPrecond ν J hlam)
  have hterm_zero : ∀ S : RowBatch m k,
      (ν S).toReal • (regPinv (subMat S J) lam).toEuclideanLin (subVec S r) = 0 := by
    intro S
    have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun S' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (matSeminormSq_nonneg hWpinv_psd _)).mp hsum0 S
      (Finset.mem_univ S)
    rcases mul_eq_zero.mp hmul0 with hν0 | hsq0
    · rw [hν0, zero_smul]
    · have hu_mem : (regPinv (subMat S J) lam).toEuclideanLin (subVec S r) ∈
          LinearMap.range Jᵀ.toEuclideanLin := by
        refine ⟨((batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).pinv).toEuclideanLin
          (subVec S r), ?_⟩
        rw [← toEuclideanLin_mul_apply]; congr 1
        simp only [regPinv_def, subMat_def, Matrix.transpose_mul, Matrix.mul_assoc]
      have hu0 : (regPinv (subMat S J) lam).toEuclideanLin (subVec S r) = 0 := by
        by_contra hne
        linarith [matSeminormSq_pinv_sngPrecond_pos_of_mem_range hk1 hlam hpart hu_mem hne]
      rw [hu0, smul_zero]
  have hint0 : ∫ S, (regPinv (subMat S J) lam).toEuclideanLin (subVec S r) ∂ν.toMeasure = 0 := by
    rw [integral_rowBatch_eq_sum]; exact Finset.sum_eq_zero fun S _ ↦ hterm_zero S
  rw [integral_svsPMF_regPinv_subVec_eq hk1 hlam hpart r] at hint0
  have hcancel : Jᵀ.toEuclideanLin r = 0 := by
    have h1 := congrArg W.pinv.toEuclideanLin hint0
    rwa [map_zero, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
      pinv_sngPrecond_mul_sngPrecond_mul_transpose hk1 hlam hpart] at h1
  exact hJTr_ne hcancel

/-- **Theorem G.1 (Extension of Theorem 5.1)**: For a linear ansatz `v_θ = J θ`
with `J ≠ 0` and an `L_smooth`-smooth, `σ`-strongly convex (`0 < σ`) loss `L` with range minimizer
`θ* ∈ range(Jᵀ)`, under `S ∼ SVS(J, k, λ)` and `0 < η ≤ 1 / (2 γ L_smooth)` from `θ₀ ∈ range(Jᵀ)`,
`E[‖θ_t - θ*‖²_{W̃⁺}] ≤ (1 - η σ α)^t ‖θ₀ - θ*‖²_{W̃⁺} + (2 γ η / (σ α)) ‖r*‖²`. -/
theorem svs_sng_smooth_stronglyConvex_convergence {m n k : ℕ}
    (L : EuclideanSpace ℝ (Fin m) → ℝ) (J : Matrix (Fin m) (Fin n) ℝ)
    (hk1 : 1 ≤ k) (hJ : J ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) {L_smooth σ : ℝ} (hσ : 0 < σ)
    (hL_strong : StrongConvexOn Set.univ σ L)
    (hL_smooth : TauCeti.HasLipschitzGrad L_smooth L (gradient L))
    {θ_star : EuclideanSpace ℝ (Fin n)} (hθ_star_mem : θ_star ∈ LinearMap.range Jᵀ.toEuclideanLin)
    (hθ_star_min : IsMinOn (fun θ ↦ L (J.toEuclideanLin θ))
      (LinearMap.range Jᵀ.toEuclideanLin) θ_star)
    {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / (2 * secondMomentGamma (svsPMF J k lam hlam hpart) J lam * L_smooth))
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin)
    (t : ℕ) :
    let ν := svsPMF J k lam hlam hpart
    let α := sketchRate ν J lam
    let γ := secondMomentGamma ν J lam
    let r_star := gradient L (J.toEuclideanLin θ_star)
    ∫ θ, matSeminormSq (sngPrecond ν J lam).pinv (θ - θ_star)
        ∂(sngLinearIterPMF L J lam η ν θ₀ t).toMeasure ≤
      (1 - η * σ * α) ^ t * matSeminormSq (sngPrecond ν J lam).pinv (θ₀ - θ_star) +
        (2 * γ * η / (σ * α)) * ‖r_star‖ ^ 2 := by
  intro ν α γ r_star
  let W := sngPrecond ν J lam
  have hm_pos : 0 < m := lt_of_lt_of_le hk1 (le_of_svsPartition_pos hpart)
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := ⟨⟨0, EuclideanSpace.single ⟨0, hm_pos⟩ (1 : ℝ),
    fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp ⟨0, hm_pos⟩) h⟩⟩
  have hLs_pos : 0 < L_smooth := lt_of_lt_of_le hσ (hL_strong.le_of_hasLipschitzGrad hL_smooth)
  have hα_pos : 0 < α := sketchRate_svsPMF_pos_of_ne_zero hJ hk1 hlam hpart
  have hγ_pos : 0 < γ := secondMomentGamma_svsPMF_pos_of_ne_zero hJ hk1 hlam hpart
  have hWpinv_psd : W.pinv.PosSemidef := posSemidef_pinv (posSemidef_sngPrecond ν J hlam)
  have hWpinv_T : W.pinvᵀ = W.pinv := by simpa [Matrix.IsHermitian] using hWpinv_psd.isHermitian
  have hstat : Jᵀ.toEuclideanLin r_star = 0 :=
    transpose_mul_gradient_eq_zero_of_isMinOn_range_transpose hθ_star_min
      (hL_smooth.hasFDerivAt _).differentiableAt
  have hone_step : ∀ θ ∈ LinearMap.range Jᵀ.toEuclideanLin,
      ∫ S, matSeminormSq W.pinv
          (sngStep J (gradient L (J.toEuclideanLin θ)) lam η S θ - θ_star) ∂ν.toMeasure ≤
        (1 - η * σ * α) * matSeminormSq W.pinv (θ - θ_star) +
          2 * γ * η ^ 2 * ‖r_star‖ ^ 2 := by
    intro θ hθ
    let r : EuclideanSpace ℝ (Fin m) := gradient L (J.toEuclideanLin θ)
    let δ : EuclideanSpace ℝ (Fin n) := θ - θ_star
    have hexpand : ∀ S : RowBatch m k,
        matSeminormSq W.pinv (sngStep J r lam η S θ - θ_star) =
          matSeminormSq W.pinv δ -
            2 * η * ⟪δ, W.pinv.toEuclideanLin
              ((regPinv (subMat S J) lam).toEuclideanLin (subVec S r))⟫_ℝ +
            η ^ 2 * matSeminormSq W.pinv
              ((regPinv (subMat S J) lam).toEuclideanLin (subVec S r)) := by
      intro S
      let u := (regPinv (subMat S J) lam).toEuclideanLin (subVec S r)
      have hsub : sngStep J r lam η S θ - θ_star = δ - η • u := by
        rw [sngStep_def]; dsimp only [δ, u]; abel
      rw [hsub, matSeminormSq_def, matSeminormSq_def, matSeminormSq_def, map_sub, map_smul,
        inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_left]
      have hsymm : ⟪u, W.pinv.toEuclideanLin δ⟫_ℝ = ⟪δ, W.pinv.toEuclideanLin u⟫_ℝ := by
        rw [real_inner_comm, inner_toEuclideanLin_left_local W.pinv, hWpinv_T]
      rw [hsymm]; ring
    have herr_bound :
        ∫ S, matSeminormSq W.pinv (sngStep J r lam η S θ - θ_star) ∂ν.toMeasure ≤
          matSeminormSq W.pinv δ - 2 * η * ⟪δ, Jᵀ.toEuclideanLin r⟫_ℝ +
            γ * η ^ 2 * ‖r‖ ^ 2 := by
      have hlin_int :
          ∫ S, matSeminormSq W.pinv (sngStep J r lam η S θ - θ_star) ∂ν.toMeasure =
            matSeminormSq W.pinv δ - 2 * η * ⟪δ, Jᵀ.toEuclideanLin r⟫_ℝ +
              η ^ 2 * ∫ S, matSeminormSq W.pinv
                ((regPinv (subMat S J) lam).toEuclideanLin (subVec S r)) ∂ν.toMeasure := by
        simp_rw [hexpand]
        rw [integral_rowBatch_eq_sum]
        simp_rw [smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 : ∑ S : RowBatch m k, (ν S).toReal * matSeminormSq W.pinv δ =
            matSeminormSq W.pinv δ := by
          rw [← Finset.sum_mul, sum_toReal_pmf_univ ν, one_mul]
        have h2 : ∑ S : RowBatch m k, (ν S).toReal *
              (2 * η * ⟪δ, W.pinv.toEuclideanLin
                ((regPinv (subMat S J) lam).toEuclideanLin (subVec S r))⟫_ℝ) =
            2 * η * ⟪δ, Jᵀ.toEuclideanLin r⟫_ℝ := by
          have hint_u := integral_svsPMF_regPinv_subVec_eq hk1 hlam hpart r
          rw [integral_rowBatch_eq_sum] at hint_u
          have hWu : W.pinv.toEuclideanLin (∑ S : RowBatch m k,
              (ν S).toReal • (regPinv (subMat S J) lam).toEuclideanLin (subVec S r)) =
              Jᵀ.toEuclideanLin r := by
            rw [hint_u, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
              pinv_sngPrecond_mul_sngPrecond_mul_transpose hk1 hlam hpart]
          rw [← hWu, map_sum, inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ by rw [map_smul, real_inner_smul_right]; ring
        have h3 : ∑ S : RowBatch m k, (ν S).toReal *
              (η ^ 2 * matSeminormSq W.pinv
                ((regPinv (subMat S J) lam).toEuclideanLin (subVec S r))) =
            η ^ 2 * ∫ S, matSeminormSq W.pinv
              ((regPinv (subMat S J) lam).toEuclideanLin (subVec S r)) ∂ν.toMeasure := by
          rw [integral_rowBatch_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ by rw [smul_eq_mul]; ring
        rw [h1, h2, h3]
      rw [hlin_int]
      have hsec : ∫ S, matSeminormSq W.pinv
          ((regPinv (subMat S J) lam).toEuclideanLin (subVec S r)) ∂ν.toMeasure ≤
          γ * ‖r‖ ^ 2 := by
        rw [integral_matSeminormSq_pinv_sngPrecond_eq,
          show γ = ‖secondMomentMat ν J lam‖ from secondMomentGamma_def ν J lam]
        exact inner_toEuclideanLin_le_l2_opNorm_mul_norm_sq (secondMomentMat ν J lam) r
      nlinarith [sq_nonneg η]
    have hcross_bound :
        L (J.toEuclideanLin θ) - L (J.toEuclideanLin θ_star) +
            (σ * α / 2) * matSeminormSq W.pinv δ ≤
          ⟪δ, Jᵀ.toEuclideanLin r⟫_ℝ := by
      have hsc := hL_strong.add_inner_add_half_le_of_hasFDerivAt
        (hL_smooth.hasFDerivAt (J.toEuclideanLin θ)) (J.toEuclideanLin θ_star)
      have hinner_eq : ⟪r, J.toEuclideanLin δ⟫_ℝ = ⟪δ, Jᵀ.toEuclideanLin r⟫_ℝ := by
        rw [← inner_toEuclideanLin_transpose_left, real_inner_comm]
      rw [show J.toEuclideanLin θ_star - J.toEuclideanLin θ = -J.toEuclideanLin δ by
        rw [← map_sub]; dsimp only [δ]; rw [← neg_sub, map_neg],
        inner_neg_right, norm_neg, hinner_eq] at hsc
      have hnorm_Jδ : ‖J.toEuclideanLin δ‖ ^ 2 = matSeminormSq (Jᵀ * J) δ := by
        rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left_local,
          ← toEuclideanLin_mul_apply, matSeminormSq_def]
      have hσ_mul : σ / 2 * (α * matSeminormSq W.pinv δ) ≤ σ / 2 * ‖J.toEuclideanLin δ‖ ^ 2 := by
        rw [hnorm_Jδ]; exact mul_le_mul_of_nonneg_left
          (sketchRate_mul_matSeminormSq_pinv_sngPrecond_le hk1 hlam hpart δ) (by positivity)
      linarith
    have hr_bound :
        ‖r‖ ^ 2 ≤ 4 * L_smooth * (L (J.toEuclideanLin θ) - L (J.toEuclideanLin θ_star)) +
          2 * ‖r_star‖ ^ 2 := by
      have htri : ‖r‖ ^ 2 ≤ 2 * ‖r - r_star‖ ^ 2 + 2 * ‖r_star‖ ^ 2 := by
        have h1 : ‖r‖ ^ 2 = ‖(r - r_star) + r_star‖ ^ 2 := by rw [sub_add_cancel]
        have h2 : 0 ≤ ‖(r - r_star) - r_star‖ ^ 2 := sq_nonneg _
        rw [norm_add_sq_real] at h1; rw [norm_sub_sq_real] at h2; linarith
      have hcoc := two_mul_norm_grad_sub_sq_le_four_mul_bregman hLs_pos hσ.le hL_strong hL_smooth
        (J.toEuclideanLin θ) (J.toEuclideanLin θ_star)
      have horth : ⟪r_star, J.toEuclideanLin θ - J.toEuclideanLin θ_star⟫_ℝ = 0 := by
        rw [← map_sub, ← inner_toEuclideanLin_transpose_left, hstat, inner_zero_left]
      dsimp only [r, r_star] at htri horth ⊢
      rw [horth, sub_zero] at hcoc; linarith
    have hloss_nn : 0 ≤ L (J.toEuclideanLin θ) - L (J.toEuclideanLin θ_star) :=
      sub_nonneg.mpr (hθ_star_min hθ)
    have hcoef_np : 2 * γ * η * L_smooth - 1 ≤ 0 := by
      have hden_pos : 0 < 2 * γ * L_smooth := by positivity
      have h1 := mul_le_mul_of_nonneg_left hη_le hden_pos.le
      rw [mul_one_div_cancel hden_pos.ne'] at h1; linarith
    have hmid_np : 2 * η * (2 * γ * η * L_smooth - 1) *
        (L (J.toEuclideanLin θ) - L (J.toEuclideanLin θ_star)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcoef_np) hloss_nn
    have h1 := mul_le_mul_of_nonneg_left hcross_bound (by positivity : 0 ≤ 2 * η)
    have h2 := mul_le_mul_of_nonneg_left hr_bound (by positivity : 0 ≤ γ * η ^ 2)
    linarith
  have hrate_nn : 0 ≤ 1 - η * σ * α := by
    by_contra hneg; push Not at hneg
    obtain ⟨r₀, hy_ne⟩ := exists_nonzero_mem_range_transpose hJ
    let y : EuclideanSpace ℝ (Fin n) := Jᵀ.toEuclideanLin r₀
    have hy_mem : y ∈ LinearMap.range Jᵀ.toEuclideanLin := ⟨r₀, rfl⟩
    have hq_pos : 0 < matSeminormSq W.pinv y :=
      matSeminormSq_pinv_sngPrecond_pos_of_mem_range hk1 hlam hpart hy_mem hy_ne
    let c : ℝ := -(1 - η * σ * α)
    have hc_pos : 0 < c := by linarith
    let C : ℝ := 2 * γ * η ^ 2 * ‖r_star‖ ^ 2
    have hC_nn : 0 ≤ C := by positivity
    let N : ℝ := Real.sqrt ((C + 1) / (c * matSeminormSq W.pinv y)) + 1
    have hN_sq : (C + 1) / (c * matSeminormSq W.pinv y) < N ^ 2 := by
      have hsq := Real.sq_sqrt (show 0 ≤ (C + 1) / (c * matSeminormSq W.pinv y) by positivity)
      have hrt := Real.sqrt_nonneg ((C + 1) / (c * matSeminormSq W.pinv y))
      nlinarith
    let θ_N : EuclideanSpace ℝ (Fin n) := θ_star + N • y
    have hmat_N : matSeminormSq W.pinv (θ_N - θ_star) = N ^ 2 * matSeminormSq W.pinv y := by
      rw [show θ_N - θ_star = N • y by simp [θ_N], matSeminormSq_def, matSeminormSq_def,
        map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have hlhs_nn : 0 ≤ ∫ S, matSeminormSq W.pinv
        (sngStep J (gradient L (J.toEuclideanLin θ_N)) lam η S θ_N - θ_star) ∂ν.toMeasure := by
      rw [integral_rowBatch_eq_sum]
      exact Finset.sum_nonneg fun S _ ↦
        smul_nonneg ENNReal.toReal_nonneg (matSeminormSq_nonneg hWpinv_psd _)
    have hub := hone_step θ_N (Submodule.add_mem _ hθ_star_mem (Submodule.smul_mem _ N hy_mem))
    rw [hmat_N] at hub
    have hcq_pos : 0 < c * matSeminormSq W.pinv y := mul_pos hc_pos hq_pos
    have hmul_gt : C + 1 < c * matSeminormSq W.pinv y * N ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left hN_sq hcq_pos
      rwa [mul_div_cancel₀ _ hcq_pos.ne'] at h1
    have hrew : (1 - η * σ * α) * (N ^ 2 * matSeminormSq W.pinv y) =
        -(c * matSeminormSq W.pinv y * N ^ 2) := by dsimp only [c]; ring
    linarith
  have hmany := sngLinearIter_affine_recurrence L J lam η ν hθ₀
    (fun θ ↦ matSeminormSq W.pinv (θ - θ_star)) hrate_nn hone_step t
  have hgeom_le : ∑ j ∈ Finset.range t, (1 - η * σ * α) ^ j ≤ (η * σ * α)⁻¹ := by
    have hησα_pos : 0 < η * σ * α := by positivity
    have hmul_id : (∑ j ∈ Finset.range t, (1 - η * σ * α) ^ j) * (η * σ * α) =
        1 - (1 - η * σ * α) ^ t := by
      have h1 := geom_sum_mul (1 - η * σ * α) t
      rw [show (1 - η * σ * α) - 1 = -(η * σ * α) by ring] at h1; linarith
    have hle1 : (∑ j ∈ Finset.range t, (1 - η * σ * α) ^ j) * (η * σ * α) ≤ 1 := by
      rw [hmul_id]; linarith [pow_nonneg hrate_nn t]
    calc ∑ j ∈ Finset.range t, (1 - η * σ * α) ^ j
        = (∑ j ∈ Finset.range t, (1 - η * σ * α) ^ j) * (η * σ * α) * (η * σ * α)⁻¹ := by
            rw [mul_inv_cancel_right₀ hησα_pos.ne']
      _ ≤ 1 * (η * σ * α)⁻¹ := mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr hησα_pos.le)
      _ = (η * σ * α)⁻¹ := one_mul _
  refine hmany.trans ?_
  have htail_le :
      (2 * γ * η ^ 2 * ‖r_star‖ ^ 2) * ∑ j ∈ Finset.range t, (1 - η * σ * α) ^ j ≤
        (2 * γ * η / (σ * α)) * ‖r_star‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hgeom_le (by positivity)).trans_eq
      (by field_simp [hη_pos.ne', hσ.ne', hα_pos.ne'])
  linarith

/-- **Theorem G.1 (Extension of Theorem 5.1, existential-uniqueness form)**: For
a linear ansatz `v_θ = J θ` with `J ≠ 0` and an `L_smooth`-smooth, `σ`-strongly convex (`0 < σ`)
loss `L`, there exists a unique range-constrained minimizer `θ* ∈ range(Jᵀ)` (which is also a
global minimizer of `θ ↦ L(J θ)`), and under `S ∼ SVS(J, k, λ)` and `0 < η ≤ 1 / (2 γ L_smooth)`
from `θ₀ ∈ range(Jᵀ)`, every iterate `t : ℕ` satisfies
`E[‖θ_t - θ*‖²_{W̃⁺}] ≤ (1 - η σ α)^t ‖θ₀ - θ*‖²_{W̃⁺} + (2 γ η / (σ α)) ‖r*‖²`. -/
theorem existsUnique_svs_sng_smooth_stronglyConvex_convergence {m n k : ℕ}
    (L : EuclideanSpace ℝ (Fin m) → ℝ) (J : Matrix (Fin m) (Fin n) ℝ)
    (hk1 : 1 ≤ k) (hJ : J ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) {L_smooth σ : ℝ} (hσ : 0 < σ)
    (hL_strong : StrongConvexOn Set.univ σ L)
    (hL_smooth : TauCeti.HasLipschitzGrad L_smooth L (gradient L))
    {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / (2 * secondMomentGamma (svsPMF J k lam hlam hpart) J lam * L_smooth))
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin) :
    let ν := svsPMF J k lam hlam hpart
    let α := sketchRate ν J lam
    let γ := secondMomentGamma ν J lam
    ∃! θ_star : EuclideanSpace ℝ (Fin n),
      θ_star ∈ LinearMap.range Jᵀ.toEuclideanLin ∧
      IsMinOn (fun θ ↦ L (J.toEuclideanLin θ))
        (LinearMap.range Jᵀ.toEuclideanLin) θ_star ∧
      IsMinOn (fun θ ↦ L (J.toEuclideanLin θ)) Set.univ θ_star ∧
      ∀ t : ℕ,
        let r_star := gradient L (J.toEuclideanLin θ_star)
        ∫ θ, matSeminormSq (sngPrecond ν J lam).pinv (θ - θ_star)
            ∂(sngLinearIterPMF L J lam η ν θ₀ t).toMeasure ≤
          (1 - η * σ * α) ^ t * matSeminormSq (sngPrecond ν J lam).pinv (θ₀ - θ_star) +
            (2 * γ * η / (σ * α)) * ‖r_star‖ ^ 2 := by
  have hL_cont : Continuous L :=
    Differentiable.continuous fun v ↦ (hL_smooth.hasFDerivAt v).differentiableAt
  obtain ⟨θ_star, ⟨hθ_mem, hθ_min, hθ_glob⟩, huniq⟩ :=
    existsUnique_isMinOn_range_transpose_of_strongConvexOn hσ hL_strong hL_cont
  refine ⟨θ_star, ⟨hθ_mem, hθ_min, hθ_glob, fun t ↦
    svs_sng_smooth_stronglyConvex_convergence L J hk1 hJ hlam hpart hσ hL_strong hL_smooth
      hθ_mem hθ_min hη_pos hη_le hθ₀ t⟩, ?_⟩
  rintro θ' ⟨hθ'_mem, hθ'_min, hθ'_glob, _⟩
  exact huniq θ' ⟨hθ'_mem, hθ'_min, hθ'_glob⟩

/-! ### 5. Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness on `Fin 2` instantiating both Proposition F.1 (commuting LLQ with
`H = diag(1, 2)`, `J = I₂`) and Theorem G.1 on an inconsistent smooth strongly convex problem
(`m = 2`, `n = 1`, `J = [1, 1]ᵀ`, `L(v) = (1/2) ‖v - (1, 0)‖²`, `r* = (-1/2, 1/2) ≠ 0`). -/
theorem compat_and_ext_fin_two_witness :
    (let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
     let J : Matrix (Fin 2) (Fin 2) ℝ := 1
     let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
     ∃ (hH : H.PosDef) (hpart : 0 < svsPartition J 1 1),
       let ν := svsPMF J 1 1 zero_le_one hpart
       let α := sketchRate ν J 1
       let θ_star := llqOptParam H J b
       ∫ θ, ‖θ - θ_star‖ ^ 2
           ∂(sngLinearIterPMF (llqLoss H b) J 1 (1 / 2) ν 0 1).toMeasure ≤
         (1 - (1 / 2 : ℝ) * hH.isHermitian.minEigenvalue * α) ^ 1 * ‖0 - θ_star‖ ^ 2) ∧
    (let J : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
     let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
     let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v - v₀‖ ^ 2
     let θ_star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
     ∃ (hpart : 0 < svsPartition J 1 1),
       let ν := svsPMF J 1 1 zero_le_one hpart
       let α := sketchRate ν J 1
       let γ := secondMomentGamma ν J 1
       let η := 1 / (2 * γ * 1)
       let r_star := gradient L (J.toEuclideanLin θ_star)
       r_star ≠ 0 ∧
       ∫ θ, matSeminormSq (sngPrecond ν J 1).pinv (θ - θ_star)
           ∂(sngLinearIterPMF L J 1 η ν 0 1).toMeasure ≤
         (1 - η * 1 * α) ^ 1 * matSeminormSq (sngPrecond ν J 1).pinv (0 - θ_star) +
           (2 * γ * η / (1 * α)) * ‖r_star‖ ^ 2) := by
  constructor
  · let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let J : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    have hH : H.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
    have hpart : 0 < svsPartition J 1 1 := svsPartition_pos_of_lam_pos J (by decide) zero_lt_one
    have hcons : IsConsistentLLQ H J b := isConsistentLLQ_iff.mpr ⟨WithLp.toLp 2 ![1, 1],
      WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i <;> simp [H, J, b, Matrix.toLpLin_one, Matrix.mulVec_diagonal]⟩
    have hHnorm : ‖H‖ = 2 := by
      rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]; norm_num [Fin.sum_univ_two, Fin.univ_succ]
    exact ⟨hH, hpart, svs_sng_llq_commute_convergence hH hcons le_rfl zero_le_one hpart
      (by simp [J]) (by norm_num) (by rw [hHnorm]) (Submodule.zero_mem _) 1⟩
  · let J : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v - v₀‖ ^ 2
    let θ_star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    have hJ : J ≠ 0 := fun h0 ↦ by simpa [J] using congrFun (congrFun h0 0) 0
    have hpart : 0 < svsPartition J 1 1 := svsPartition_pos_of_lam_pos J (by decide) zero_lt_one
    have hγ_pos : 0 < secondMomentGamma (svsPMF J 1 1 zero_le_one hpart) J 1 :=
      secondMomentGamma_svsPMF_pos_of_ne_zero hJ le_rfl zero_le_one hpart
    have hderiv : ∀ v : EuclideanSpace ℝ (Fin 2), HasFDerivAt L (innerSL ℝ (v - v₀)) v := fun v ↦ by
      refine (((hasStrictFDerivAt_norm_sq (v - v₀)).hasFDerivAt.comp v
        ((hasFDerivAt_id v).sub_const v₀)).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
      ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply, smul_eq_mul]; ring
    have hgrad : ∀ v : EuclideanSpace ℝ (Fin 2), gradient L v = v - v₀ := fun v ↦
      ext_inner_right ℝ fun h ↦ by rw [inner_gradient_left, (hderiv v).fderiv, innerSL_apply_apply]
    have hL_smooth : TauCeti.HasLipschitzGrad 1 L (gradient L) := TauCeti.hasLipschitzGrad_iff.mpr
      ⟨zero_le_one, fun v ↦ by rw [hgrad v]; exact hderiv v, fun x y ↦ by
        rw [hgrad x, hgrad y, one_mul, sub_sub_sub_cancel_right]⟩
    have hL_strong : StrongConvexOn Set.univ (1 : ℝ) L := by
      have hbase := TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) 1
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hsc := hbase.2 (Set.mem_univ (x - v₀)) (Set.mem_univ (y - v₀)) ha hb hab
      rwa [show a • (x - v₀) + b • (y - v₀) = (a • x + b • y) - v₀ by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul],
        sub_sub_sub_cancel_right] at hsc
    have hθ_star_mem : θ_star ∈ LinearMap.range Jᵀ.toEuclideanLin :=
      ⟨WithLp.toLp 2 ![1 / 2, 0], WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i; change (Jᵀ *ᵥ ![1 / 2, 0]) 0 = (1 / 2 : ℝ)
        simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
    have hθ_star_min : IsMinOn (fun θ ↦ L (J.toEuclideanLin θ))
        (LinearMap.range Jᵀ.toEuclideanLin) θ_star := fun θ _ ↦ by
      have hnorm : ∀ w : EuclideanSpace ℝ (Fin 1),
          ‖J.toEuclideanLin w - v₀‖ ^ 2 = (w.ofLp 0 - 1) ^ 2 + w.ofLp 0 ^ 2 := fun w ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0 : (J.toEuclideanLin w - v₀).ofLp 0 = w.ofLp 0 - 1 := by
          change (J *ᵥ w.ofLp) 0 - 1 = w.ofLp 0 - 1; simp [J, Matrix.mulVec, dotProduct]
        have h1 : (J.toEuclideanLin w - v₀).ofLp 1 = w.ofLp 0 := by
          change (J *ᵥ w.ofLp) 1 - 0 = w.ofLp 0; simp [J, Matrix.mulVec, dotProduct]
        rw [h0, h1, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
      change (1 / 2 : ℝ) * ‖J.toEuclideanLin θ_star - v₀‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖J.toEuclideanLin θ - v₀‖ ^ 2
      rw [hnorm θ_star, hnorm θ]
      change (1 / 2 : ℝ) * ((1 / 2 - 1) ^ 2 + (1 / 2) ^ 2) ≤
        (1 / 2 : ℝ) * ((θ.ofLp 0 - 1) ^ 2 + θ.ofLp 0 ^ 2)
      nlinarith [sq_nonneg (θ.ofLp 0 - 1 / 2)]
    have hr_ne : gradient L (J.toEuclideanLin θ_star) ≠ 0 := by
      rw [hgrad]; intro h0
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
      change (J *ᵥ θ_star.ofLp) 0 - 1 = 0 at hc
      have hval : θ_star.ofLp 0 = (1 / 2 : ℝ) := rfl
      simp [J, Matrix.mulVec, dotProduct, hval] at hc; norm_num at hc
    exact ⟨hpart, hr_ne, svs_sng_smooth_stronglyConvex_convergence L J le_rfl hJ zero_le_one hpart
      zero_lt_one hL_strong hL_smooth hθ_star_mem hθ_star_min (by positivity) le_rfl
      (Submodule.zero_mem _) 1⟩

end Papers.arxiv_2508_21022
end
