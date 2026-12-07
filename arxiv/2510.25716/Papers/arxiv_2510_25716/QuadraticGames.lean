module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Vater, Katherine Rossella Foglia,
   Vittorio Colao, Alfio Borzì, "A Low-Rank Symplectic Gradient Adjustment Method for Computing
   Nash Equilibria", arXiv:2510.25716 (v2), https://arxiv.org/abs/2510.25716v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25716.GameBlockMatrices
public import Papers.arxiv_2510_25716.SkewCorrectedSGA
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Metric Properties of Skew-Preconditioned Hessians and Convergence on Quadratic Games

This module formalizes the cocoercivity and strong monotonicity bounds for linear skew-corrected
operators `(I - τ A) H` and the global linear convergence theorem for SGA on quadratic games from
Vater, Foglia, Colao, and Borzì, *A Low-Rank Symplectic Gradient Adjustment Method for Computing
Nash Equilibria* (`arXiv:2510.25716v2`, Section 4.3):

* Cocoercivity (`quadraticGame_skewPrecond_cocoercive`) and strong monotonicity
  (`quadraticGame_skewPrecond_stronglyMonotone`) of `z ↦ (I - τ A) H z` (`lma:metricproperties`).
* Existence and uniqueness of the stable Nash equilibrium and global linear convergence of SGA
  on quadratic games (`prop:quadratic`).

## Source correspondence

* `lma:metricproperties` (`main.tex:2132-2219`):
  `quadraticGame_skewPrecond_cocoercive`, `quadraticGame_skewPrecond_stronglyMonotone`.
* `prop:quadratic` (`main.tex:2225-2264`):
  `quadraticGame_sga_global_linear_convergence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25716

open Filter Topology
open scoped InnerProductSpace Matrix

private lemma toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin v).ofLp i = (A.mulVec v.ofLp) i :=
  rfl

private lemma mul_toEuclideanLin_apply {m n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) (v : EuclideanSpace ℝ k) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

private lemma one_toEuclideanLin_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin v = v := by
  ext i
  exact congrFun (Matrix.one_mulVec v.ofLp) i

private lemma add_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  ext i
  exact congrFun (Matrix.add_mulVec A B v.ofLp) i

private lemma sub_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  ext i
  exact congrFun (Matrix.sub_mulVec A B v.ofLp) i

private lemma smul_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
  ext i
  exact congrFun (Matrix.smul_mulVec c A v.ofLp) i

private lemma zero_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    (0 : Matrix m n ℝ).toEuclideanLin v = 0 := by
  ext i
  exact congrFun (Matrix.zero_mulVec v.ofLp) i

section QuadraticGameConvergence

/-- **Lemma (`lma:metricproperties`, Part (a))**: if `H : Matrix (Fin d) (Fin d) ℝ` is positive
semidefinite (`∀ z, 0 ≤ ⟪H.toEuclideanLin z, z⟫_ℝ`), `S = (1/2) • (H + Hᵀ)`,
`A = (1/2) • (H - Hᵀ)`, and `0 < τ < 2 / S.spectralNorm` when `S ≠ 0` (or `τ > 0` when `S = 0`),
then `z ↦ ((1 - τ • A) * H).toEuclideanLin z` is `κ`-cocoercive with
`κ = τ / (2 * (1 + τ² * A.spectralNorm²))`. -/
theorem quadraticGame_skewPrecond_cocoercive {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ}
    (hH_psd : ∀ z : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪H.toEuclideanLin z, z⟫_ℝ)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_ub : ((1 / 2 : ℝ) • (H + Hᵀ)) = 0 ∨
      τ < 2 / ((1 / 2 : ℝ) • (H + Hᵀ)).spectralNorm) :
    let A : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (H - Hᵀ)
    IsCocoerciveOnHilbert Set.univ (τ / (2 * (1 + τ ^ 2 * A.spectralNorm ^ 2)))
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ((1 - τ • A) * H).toEuclideanLin z) := by
  intro A
  set S : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (H + Hᵀ)
  set Jop : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap H.toEuclideanLin
  have hJ_adj : ContinuousLinearMap.adjoint Jop =
      LinearMap.toContinuousLinearMap Hᵀ.toEuclideanLin := by
    apply ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 : ⟪Hᴴ.toEuclideanLin x, y⟫_ℝ = ⟪x, H.toEuclideanLin y⟫_ℝ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    have hH_conj : Hᴴ = Hᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [hH_conj] at h1
    exact h1.symm
  have hS_eq :
      MonotoneEquation.symmPart Jop = LinearMap.toContinuousLinearMap S.toEuclideanLin := by
    ext z i
    simp [MonotoneEquation.symmPart_apply, Jop, S, hJ_adj, toEuclideanLin_apply]
  have hA_eq :
      MonotoneEquation.skewPart Jop = LinearMap.toContinuousLinearMap A.toEuclideanLin := by
    ext z i
    simp [MonotoneEquation.skewPart_apply, Jop, A, hJ_adj, toEuclideanLin_apply]
  have hS_psd : ∀ z : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪MonotoneEquation.symmPart Jop z, z⟫_ℝ := by
    intro z
    have hJ_split : MonotoneEquation.symmPart Jop + MonotoneEquation.skewPart Jop = Jop :=
      MonotoneEquation.symmPart_add_skewPart Jop
    have hskew0 : ⟪MonotoneEquation.skewPart Jop z, z⟫_ℝ = 0 :=
      skewAdjoint_inner_self_eq_zero (MonotoneEquation.adjoint_skewPart Jop) z
    have h1 : ⟪Jop z, z⟫_ℝ = ⟪MonotoneEquation.symmPart Jop z, z⟫_ℝ := by
      conv_lhs => rw [← hJ_split]
      rw [add_apply, inner_add_left, hskew0, add_zero]
    rw [← h1]
    exact hH_psd z
  have hS_norm : ‖MonotoneEquation.symmPart Jop‖ = S.spectralNorm := by
    rw [hS_eq, Matrix.spectralNorm_def]
  have hτ_ub' : S.spectralNorm = 0 ∨ τ < 2 / S.spectralNorm := by
    rcases hτ_ub with hS0 | hlt
    · left
      exact (congrArg Matrix.spectralNorm hS0).trans Matrix.spectralNorm_zero
    · right
      exact hlt
  have hF_c1 : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ Jop z) Set.univ :=
    Jop.contDiff.contDiffOn
  have hA_c1 : ContDiffOn ℝ 1
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ MonotoneEquation.skewPart Jop) Set.univ :=
    contDiffOn_const
  have hfderiv_eq : ∀ z : EuclideanSpace ℝ (Fin d), fderiv ℝ (fun u ↦ Jop u) z = Jop := fun z ↦
    Jop.hasFDerivAt.fderiv
  have hafderiv_eq : ∀ z : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ MonotoneEquation.skewPart Jop) z = 0 := fun z ↦
    (hasFDerivAt_const (MonotoneEquation.skewPart Jop) z).fderiv
  obtain ⟨hβ_pos, hcoco⟩ := cocoerciveOn_skewCorrectedOp_of_relativeBounds
    (sU := S.spectralNorm) (aU := A.spectralNorm) isOpen_univ hF_c1 hA_c1
    (fun z _ h ↦ by rw [hfderiv_eq]; exact hS_psd h)
    (fun z _ ↦ by rw [hfderiv_eq])
    (fun z _ ↦ by rw [hfderiv_eq, hS_norm])
    (fun z _ ↦ by rw [hA_eq, Matrix.spectralNorm_def])
    hτ_pos hτ_ub' zero_lt_one le_rfl
    (fun z _ h ↦ by simp [hafderiv_eq])
    (fun z _ h ↦ by simp [hafderiv_eq])
  have hlin_eq : ∀ z : EuclideanSpace ℝ (Fin d),
      ((1 - τ • A) * H).toEuclideanLin z =
        skewCorrectedOp (fun u ↦ Jop u) (fun _ ↦ MonotoneEquation.skewPart Jop) τ z := by
    intro z
    rw [mul_toEuclideanLin_apply]
    ext i
    simp [skewCorrectedOp_apply, hA_eq, Jop, toEuclideanLin_apply]
  have hβ_eq : ((1 - (0 : ℝ)) * τ) / (2 * (1 + (0 : ℝ)) ^ 2 * (1 + τ ^ 2 * A.spectralNorm ^ 2)) =
      τ / (2 * (1 + τ ^ 2 * A.spectralNorm ^ 2)) := by ring
  rw [← hβ_eq]
  refine ⟨hβ_pos, fun {z y} hz hy ↦ ?_⟩
  change ((1 - (0 : ℝ)) * τ) / (2 * (1 + (0 : ℝ)) ^ 2 * (1 + τ ^ 2 * A.spectralNorm ^ 2)) *
      ‖((1 - τ • A) * H).toEuclideanLin z - ((1 - τ • A) * H).toEuclideanLin y‖ ^ 2 ≤
    ⟪((1 - τ • A) * H).toEuclideanLin z - ((1 - τ • A) * H).toEuclideanLin y, z - y⟫_ℝ
  rw [hlin_eq z, hlin_eq y]
  exact hcoco (fun _ _ ↦ Set.mem_univ _)

/-- **Lemma (`lma:metricproperties`, Part (b))**: for `H : Matrix (Fin d) (Fin d) ℝ` (`1 ≤ d`),
if either `λ_{\min}(S) > 0` and `0 < τ < 2 λ_{\min}(S) / ‖S‖₂²`, or `S = 0`, `H` is
invertible, and `τ > 0`, then `z ↦ ((1 - τ • A) * H).toEuclideanLin z` is `h`-strongly monotone
with `h = (τ / 2) * σ_{\min}(H)² > 0`. -/
theorem quadraticGame_skewPrecond_stronglyMonotone {d : ℕ} (hd : 1 ≤ d)
    {H : Matrix (Fin d) (Fin d) ℝ}
    {τ : ℝ}
    (hcases :
      (∃ (hS_herm : ((1 / 2 : ℝ) • (H + Hᵀ)).IsHermitian),
        let _instNe : Nonempty (Fin d) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩⟩
        0 < hS_herm.minEigenvalue ∧
        0 < τ ∧
        τ < 2 * hS_herm.minEigenvalue / ((1 / 2 : ℝ) • (H + Hᵀ)).spectralNorm ^ 2) ∨
      (((1 / 2 : ℝ) • (H + Hᵀ)) = 0 ∧ IsUnit H ∧ 0 < τ)) :
    let A : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (H - Hᵀ)
    IsStronglyMonotoneOnHilbert Set.univ ((τ / 2) * (H.singularValue (d - 1)) ^ 2)
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ((1 - τ • A) * H).toEuclideanLin z) := by
  intro A
  let _instNe : Nonempty (Fin d) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩⟩
  set S : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (H + Hᵀ)
  have hA_skew : Aᵀ = -A := by
    ext i j
    simp [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply]
    ring
  have hA_conj : Aᴴ = -A := by
    ext i j
    have hA_ij : A j i = -A i j := by
      have h := congrFun (congrFun hA_skew i) j
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
    simp [Matrix.conjTranspose_apply, hA_ij]
  have hA_adj_inner : ∀ u v : EuclideanSpace ℝ (Fin d),
      ⟪A.toEuclideanLin u, v⟫_ℝ = -⟪u, A.toEuclideanLin v⟫_ℝ := by
    intro u v
    have h1 : ⟪Aᴴ.toEuclideanLin v, u⟫_ℝ = ⟪v, A.toEuclideanLin u⟫_ℝ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [hA_conj, map_neg, LinearMap.neg_apply, inner_neg_left] at h1
    have h2 : ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪v, A.toEuclideanLin u⟫_ℝ := real_inner_comm _ _
    have h3 : ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin v, u⟫_ℝ := real_inner_comm _ _
    linarith
  have hA_inner0 : ∀ w : EuclideanSpace ℝ (Fin d), ⟪A.toEuclideanLin w, w⟫_ℝ = 0 := by
    intro w
    have h1 := hA_adj_inner w w
    linarith [real_inner_comm (A.toEuclideanLin w) w]
  have hA2_inner : ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪(A * A).toEuclideanLin w, w⟫_ℝ = -‖A.toEuclideanLin w‖ ^ 2 := by
    intro w
    rw [mul_toEuclideanLin_apply, hA_adj_inner, real_inner_self_eq_norm_sq]
  have hAS_inner : ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪(A * S).toEuclideanLin w, w⟫_ℝ = -⟪S.toEuclideanLin w, A.toEuclideanLin w⟫_ℝ := by
    intro w
    rw [mul_toEuclideanLin_apply, hA_adj_inner]
  have hH_split : H = S + A := by
    ext i j
    simp [S, A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    ring
  have hid : ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪((1 - τ • A) * H).toEuclideanLin w, w⟫_ℝ =
        ⟪S.toEuclideanLin w, w⟫_ℝ + τ * ⟪S.toEuclideanLin w, A.toEuclideanLin w⟫_ℝ +
          τ * ‖A.toEuclideanLin w‖ ^ 2 := by
    intro w
    have hmat : (1 - τ • A) * H = (S + A) - τ • (A * S) - τ • (A * A) := by
      ext i j
      conv_lhs => rw [hH_split]
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hsm1 : ⟪(τ • (A * S)).toEuclideanLin w, w⟫_ℝ =
        τ * ⟪(A * S).toEuclideanLin w, w⟫_ℝ := by
      rw [smul_toEuclideanLin_apply, real_inner_smul_left]
    have hsm2 : ⟪(τ • (A * A)).toEuclideanLin w, w⟫_ℝ =
        τ * ⟪(A * A).toEuclideanLin w, w⟫_ℝ := by
      rw [smul_toEuclideanLin_apply, real_inner_smul_left]
    rw [hmat, sub_toEuclideanLin_apply, sub_toEuclideanLin_apply, add_toEuclideanLin_apply,
      inner_sub_left, inner_sub_left, inner_add_left, hsm1, hsm2,
      hA_inner0, hAS_inner, hA2_inner]
    ring
  have hlin_sub : ∀ z v : EuclideanSpace ℝ (Fin d),
      ⟪((1 - τ • A) * H).toEuclideanLin z - ((1 - τ • A) * H).toEuclideanLin v, z - v⟫_ℝ =
        ⟪((1 - τ • A) * H).toEuclideanLin (z - v), z - v⟫_ℝ := fun z v ↦ by
    rw [← map_sub]
  rcases hcases with ⟨hS_herm', hlam_pos, hτ_pos, hτ_lt⟩ | ⟨hS0, hH_inv, hτ_pos⟩
  · have hS_pd : S.PosDef := hS_herm'.posDef_iff_minEigenvalue_pos.mpr hlam_pos
    have hH_inv : IsUnit H := by
      rw [Matrix.isUnit_iff_isUnit_det H, isUnit_iff_ne_zero]
      intro hdet0
      obtain ⟨x, hx0, hHx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      set w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      have hw0 : w ≠ 0 := fun h ↦ hx0 (congrArg WithLp.ofLp h)
      have hHw : H.toEuclideanLin w = 0 := by
        ext i
        exact congrFun hHx i
      have h0 : ⟪H.toEuclideanLin w, w⟫_ℝ = 0 := by simp [hHw]
      have h1 : ⟪H.toEuclideanLin w, w⟫_ℝ = ⟪S.toEuclideanLin w, w⟫_ℝ := by
        rw [hH_split, add_toEuclideanLin_apply, inner_add_left, hA_inner0, add_zero]
      have hpos := mul_pos hlam_pos (sq_pos_of_pos (norm_pos_iff.mpr hw0 : (0 : ℝ) < ‖w‖))
      have hray := hS_herm'.minEigenvalue_mul_norm_sq_le_re_inner w
      rw [RCLike.re_to_real, real_inner_comm] at hray
      linarith
    have hσ_pos : 0 < H.singularValue (d - 1) := singularValue_min_pos_of_isUnit hd hH_inv
    refine ⟨by positivity, fun z _ v _ ↦ ?_⟩
    rw [hlin_sub]
    set w : EuclideanSpace ℝ (Fin d) := z - v
    have hH_norm_sq : ‖H.toEuclideanLin w‖ ^ 2 =
        ‖S.toEuclideanLin w‖ ^ 2 + 2 * ⟪S.toEuclideanLin w, A.toEuclideanLin w⟫_ℝ +
          ‖A.toEuclideanLin w‖ ^ 2 := by
      rw [hH_split, add_toEuclideanLin_apply, norm_add_sq_real]
    have hS_norm_le : ‖S.toEuclideanLin w‖ ^ 2 ≤ S.spectralNorm ^ 2 * ‖w‖ ^ 2 := by
      have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm S w
      nlinarith [norm_nonneg (S.toEuclideanLin w), norm_nonneg w, Matrix.spectralNorm_nonneg S]
    have hray : hS_herm'.minEigenvalue * ‖w‖ ^ 2 ≤ ⟪S.toEuclideanLin w, w⟫_ℝ := by
      have h := hS_herm'.minEigenvalue_mul_norm_sq_le_re_inner w
      rwa [RCLike.re_to_real, real_inner_comm] at h
    have hS_sn_pos : 0 < S.spectralNorm ^ 2 := by
      have hS_ne : S ≠ 0 := fun h0 ↦ by
        let idx₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
        have hv0 : (Pi.single idx₀ (1 : ℝ) : Fin d → ℝ) ≠ 0 := fun h ↦ by
          have := congrFun h idx₀
          simp at this
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hS_pd).2 hv0
        simp [h0] at hpos
      have hsn_pos : 0 < S.spectralNorm :=
        lt_of_le_of_ne (Matrix.spectralNorm_nonneg S) fun h ↦
          hS_ne ((Matrix.spectralNorm_eq_zero_iff S).mp h.symm)
      exact sq_pos_of_pos hsn_pos
    have hτ_mul : τ * S.spectralNorm ^ 2 < 2 * hS_herm'.minEigenvalue :=
      (lt_div_iff₀ hS_sn_pos).mp hτ_lt
    have hcoeff_pos : 0 ≤ hS_herm'.minEigenvalue - (τ / 2) * S.spectralNorm ^ 2 := by
      linarith
    have hH_sv : (H.singularValue (d - 1)) ^ 2 * ‖w‖ ^ 2 ≤ ‖H.toEuclideanLin w‖ ^ 2 := by
      have h1 := Matrix.singularValue_min_mul_norm_le_norm_apply hd H w
      have hsq : (H.singularValue (d - 1) * ‖w‖) ^ 2 ≤ ‖H.toEuclideanLin w‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg H (d - 1)) (norm_nonneg w)) h1 2
      linarith [show (H.singularValue (d - 1) * ‖w‖) ^ 2 =
        (H.singularValue (d - 1)) ^ 2 * ‖w‖ ^ 2 by ring]
    rw [hid w]
    have halg : ⟪S.toEuclideanLin w, w⟫_ℝ + τ * ⟪S.toEuclideanLin w, A.toEuclideanLin w⟫_ℝ +
        τ * ‖A.toEuclideanLin w‖ ^ 2 =
        (⟪S.toEuclideanLin w, w⟫_ℝ - (τ / 2) * ‖S.toEuclideanLin w‖ ^ 2) +
          (τ / 2) * ‖H.toEuclideanLin w‖ ^ 2 + (τ / 2) * ‖A.toEuclideanLin w‖ ^ 2 := by
      rw [hH_norm_sq]
      ring
    rw [halg]
    have h1 : (hS_herm'.minEigenvalue - (τ / 2) * S.spectralNorm ^ 2) * ‖w‖ ^ 2 ≤
        ⟪S.toEuclideanLin w, w⟫_ℝ - (τ / 2) * ‖S.toEuclideanLin w‖ ^ 2 := by
      nlinarith
    have h2 : 0 ≤ (hS_herm'.minEigenvalue - (τ / 2) * S.spectralNorm ^ 2) * ‖w‖ ^ 2 :=
      mul_nonneg hcoeff_pos (sq_nonneg _)
    have h3 : (τ / 2) * ((H.singularValue (d - 1)) ^ 2 * ‖w‖ ^ 2) ≤
        (τ / 2) * ‖H.toEuclideanLin w‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hH_sv (by positivity)
    have h4 : 0 ≤ (τ / 2) * ‖A.toEuclideanLin w‖ ^ 2 := by positivity
    linarith
  · have hσ_pos : 0 < H.singularValue (d - 1) := singularValue_min_pos_of_isUnit hd hH_inv
    refine ⟨by positivity, fun z _ v _ ↦ ?_⟩
    rw [hlin_sub]
    set w : EuclideanSpace ℝ (Fin d) := z - v
    have hHA : H = A := by rw [hH_split, hS0, zero_add]
    have hH_sv : (H.singularValue (d - 1)) ^ 2 * ‖w‖ ^ 2 ≤ ‖H.toEuclideanLin w‖ ^ 2 := by
      have h1 := Matrix.singularValue_min_mul_norm_le_norm_apply hd H w
      have hsq : (H.singularValue (d - 1) * ‖w‖) ^ 2 ≤ ‖H.toEuclideanLin w‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg H (d - 1)) (norm_nonneg w)) h1 2
      linarith [show (H.singularValue (d - 1) * ‖w‖) ^ 2 =
        (H.singularValue (d - 1)) ^ 2 * ‖w‖ ^ 2 by ring]
    rw [hid w, hS0, zero_toEuclideanLin_apply]
    simp only [inner_zero_left, mul_zero, zero_add]
    rw [← hHA]
    have h1 : (τ / 2) * ((H.singularValue (d - 1)) ^ 2 * ‖w‖ ^ 2) ≤
        (τ / 2) * ‖H.toEuclideanLin w‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hH_sv (by positivity)
    have h2 : (τ / 2) * ‖H.toEuclideanLin w‖ ^ 2 ≤ τ * ‖H.toEuclideanLin w‖ ^ 2 := by
      nlinarith [sq_nonneg ‖H.toEuclideanLin w‖]
    linarith

private lemma convexOn_and_min_of_fderiv2_nonneg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (h2_nn : ∀ x u : E, 0 ≤ fderiv ℝ (fderiv ℝ φ) x u u) :
    ConvexOn ℝ Set.univ φ ∧ ∀ x y : E, fderiv ℝ φ x = 0 → φ x ≤ φ y := by
  have hseg : ∀ x y : E,
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → φ (a • x + b • y) ≤ a * φ x + b * φ y) ∧
      (fderiv ℝ φ x = 0 → φ x ≤ φ y) := by
    intro x y
    let v : E := y - x
    let γ : ℝ → E := fun t ↦ x + t • v
    let ψ : ℝ → ℝ := fun t ↦ φ (γ t)
    let ψ' : ℝ → ℝ := fun t ↦ fderiv ℝ φ (γ t) v
    have hγ_der : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
      simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
    have hψ_der : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦
      (hφ_c2.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_der t)
    have hψ'_der : ∀ t : ℝ, HasDerivAt ψ' (fderiv ℝ (fderiv ℝ φ) (γ t) v v) t := fun t ↦
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ t)
        ((hφ_c2.fderiv_right (m := 1) (by decide)).differentiable
          (by decide) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_der t)
    have hψ'_mono : MonotoneOn ψ' (Set.Icc (0 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
        (fun t _ ↦ (hψ'_der t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hψ'_der t).differentiableAt.differentiableWithinAt)
        (fun t _ ↦ by rw [(hψ'_der t).deriv]; exact h2_nn (γ t) v)
    have hψ0 : ψ 0 = φ x := by simp [ψ, γ]
    have hψ1 : ψ 1 = φ y := by simp [ψ, γ, v]
    refine ⟨fun a b ha hb hab ↦ ?_, fun hx0 ↦ ?_⟩
    · have hcomb : a • x + b • y = γ b := by
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        dsimp [γ, v]
        module
      rw [hcomb, ← hψ0, ← hψ1]
      change ψ b ≤ a * ψ 0 + b * ψ 1
      by_cases hb0 : b = 0
      · subst hb0
        have ha1 : a = 1 := by linarith
        rw [ha1]
        ring_nf
        exact le_rfl
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        by_cases hb1 : b = 1
        · subst hb1
          have ha0 : a = 0 := by linarith
          rw [ha0]
          ring_nf
          exact le_rfl
        · have hb_lt1 : b < 1 := lt_of_le_of_ne (by linarith) hb1
          have ha_pos : 0 < a := by linarith
          obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope ψ ψ' hb_pos
            (fun t _ ↦ (hψ_der t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ_der t)
          obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope ψ ψ' hb_lt1
            (fun t _ ↦ (hψ_der t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ_der t)
          have hmono := hψ'_mono ⟨hc₁.1.le, hc₁.2.le.trans hb_lt1.le⟩
            ⟨hb_pos.le.trans hc₂.1.le, hc₂.2.le⟩ (hc₁.2.le.trans hc₂.1.le)
          rw [hslope₁, hslope₂, sub_zero, show (1 : ℝ) - b = a by linarith] at hmono
          have hmul : (ψ b - ψ 0) * a ≤ (ψ 1 - ψ b) * b := by
            have h1 := mul_le_mul_of_nonneg_right hmono (mul_nonneg hb_pos.le ha_pos.le)
            have h2 : (ψ b - ψ 0) / b * (b * a) = (ψ b - ψ 0) * a := by
              field_simp [hb_pos.ne']
            have h3 : (ψ 1 - ψ b) / a * (b * a) = (ψ 1 - ψ b) * b := by
              field_simp [ha_pos.ne']
            linarith
          have hmul_sum : ψ b = ψ b * a + ψ b * b := by rw [← mul_add, hab, mul_one]
          linarith
    · have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
          (fun t _ ↦ (hψ_der t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hψ_der t).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [(hψ_der t).deriv]
        have h0 : ψ' 0 = 0 := by simp [ψ', γ, hx0]
        rw [← h0]
        exact hψ'_mono (Set.left_mem_Icc.mpr zero_le_one) (interior_subset ht)
          (interior_subset ht).1
      rw [← hψ0, ← hψ1]
      exact hψ_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        zero_le_one
  exact ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ (hseg x y).1 a b ha hb hab⟩,
    fun x y hx0 ↦ (hseg x y).2 hx0⟩

/-- **Proposition (`prop:quadratic`)**: for a quadratic game `f, g` on `ℝ^m × ℝ^n` (`1 ≤ m + n`)
whose game gradient is affine `F(w) = H w + b` with positive semidefinite invertible game Hessian
`H` whose symmetric part `S` is either positive definite or zero:
1. There exists a unique Nash equilibrium `w_*`, and `w_*` is a stable Nash equilibrium
   (`DefSNEpoint`);
2. For any admissible `τ` from `lma:metricproperties`(b) and any stepsize
   `η ∈ (0, τ * σ_{\min}(H)² / ((1 + τ² * ‖A‖₂²) * ‖H‖₂²))`,
   the SGA iteration `z_{k+1} = z_k - η (I - τ A) F(z_k)` converges linearly to `w_*` from every
   initial point `z₀`. -/
theorem quadraticGame_sga_global_linear_convergence {m n : ℕ} (hmn : 1 ≤ m + n)
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {H : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hf_c2 : ContDiff ℝ 2 f) (hg_c2 : ContDiff ℝ 2 g)
    (hF_aff : ∀ w, sumEuclideanEquiv m n (gameGradient f g w) =
      H.toEuclideanLin (sumEuclideanEquiv m n w) + b)
    (hH_psd : ∀ z : EuclideanSpace ℝ (Fin m ⊕ Fin n), 0 ≤ ⟪H.toEuclideanLin z, z⟫_ℝ)
    (hH_inv : IsUnit H)
    {τ η : ℝ}
    (hτ_cond :
      (∃ (hS_herm : ((1 / 2 : ℝ) • (H + Hᵀ)).IsHermitian),
        let _instNe : Nonempty (Fin m ⊕ Fin n) :=
          ⟨finSumFinEquiv.symm ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hmn⟩⟩
        0 < hS_herm.minEigenvalue ∧
        0 < τ ∧
        τ < 2 * hS_herm.minEigenvalue /
          ((1 / 2 : ℝ) • (H + Hᵀ)).spectralNorm ^ 2) ∨
      (((1 / 2 : ℝ) • (H + Hᵀ)) = 0 ∧ 0 < τ))
    (hη0 : 0 < η)
    (hη_ub : η < (τ * (H.singularValue (m + n - 1)) ^ 2) /
      ((1 + τ ^ 2 * ((1 / 2 : ℝ) • (H - Hᵀ)).spectralNorm ^ 2) * H.spectralNorm ^ 2)) :
    let A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := (1 / 2 : ℝ) • (H - Hᵀ)
    let F_euc : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
      fun z ↦ sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm z))
    let A_op : EuclideanSpace ℝ (Fin m ⊕ Fin n) →
        EuclideanSpace ℝ (Fin m ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
      fun _ ↦ LinearMap.toContinuousLinearMap A.toEuclideanLin
    ∃ wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n),
      IsStableNashEquilibrium Set.univ Set.univ f g wStar ∧
      (∀ w, IsTwoPlayerNashEquilibrium f g w → w = wStar) ∧
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ z₀ : EuclideanSpace ℝ (Fin m ⊕ Fin n),
          (∀ k : ℕ, ‖(sgaStepOp F_euc A_op η τ)^[k] z₀ - sumEuclideanEquiv m n wStar‖ ≤
            q ^ k * ‖z₀ - sumEuclideanEquiv m n wStar‖) ∧
          Tendsto (fun k ↦ (sgaStepOp F_euc A_op η τ)^[k] z₀) atTop
            (𝓝 (sumEuclideanEquiv m n wStar)) := by
  intro A F_euc A_op
  set S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := (1 / 2 : ℝ) • (H + Hᵀ)
  have hH_eq : ∀ w, gameHessian f g w = H := by
    let L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
      (sumEuclideanCLE m n).symm.toContinuousLinearMap.comp
        ((LinearMap.toContinuousLinearMap H.toEuclideanLin).comp
          (sumEuclideanCLE m n).toContinuousLinearMap)
    let c : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
      (sumEuclideanCLE m n).symm b
    have hF_fun : gameGradient f g = fun u ↦ L u + c := by
      funext u
      have hu : gameGradient f g u =
          (sumEuclideanCLE m n).symm (H.toEuclideanLin (sumEuclideanCLE m n u) + b) := by
        calc gameGradient f g u
            = (sumEuclideanCLE m n).symm (sumEuclideanCLE m n (gameGradient f g u)) :=
              ((sumEuclideanCLE m n).symm_apply_apply _).symm
          _ = (sumEuclideanCLE m n).symm (H.toEuclideanLin (sumEuclideanCLE m n u) + b) := by
              rw [sumEuclideanCLE_apply, sumEuclideanCLE_apply, hF_aff u]
      rw [hu, map_add]
      rfl
    intro w
    have hfderiv_eq : fderiv ℝ (gameGradient f g) w = L := by
      rw [hF_fun]
      have hd := L.hasFDerivAt.add (hasFDerivAt_const c w)
      simp only [add_zero] at hd
      exact hd.fderiv
    ext i j
    rw [gameHessian_apply, hfderiv_eq]
    cases i with
    | inl i₁ =>
      cases j with
      | inl j₁ =>
        simp [L, toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          EuclideanSpace.single]
      | inr j₂ =>
        simp [L, toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          EuclideanSpace.single]
    | inr i₂ =>
      cases j with
      | inl j₁ =>
        simp [L, toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          EuclideanSpace.single]
      | inr j₂ =>
        simp [L, toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          EuclideanSpace.single]
  let _instNe_sum : Nonempty (Fin m ⊕ Fin n) :=
    ⟨finSumFinEquiv.symm ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hmn⟩⟩
  let _instNe_fin : Nonempty (Fin (m + n)) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hmn⟩⟩
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let eIso := finSumEucIso m n
  let H_fin : Matrix (Fin (m + n)) (Fin (m + n)) ℝ := H.reindex e e
  set zStar : EuclideanSpace ℝ (Fin m ⊕ Fin n) := -((H⁻¹).toEuclideanLin b)
  set wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    (sumEuclideanEquiv m n).symm zStar
  have hdet_u : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_inv
  have hdet_ne : H.det ≠ 0 := hdet_u.ne_zero
  have hF_euc_eq : ∀ z, F_euc z = H.toEuclideanLin z + b := fun z ↦ by
    simpa [F_euc] using hF_aff ((sumEuclideanEquiv m n).symm z)
  have hFzStar : F_euc zStar = 0 := by
    rw [hF_euc_eq]
    dsimp [zStar]
    rw [map_neg, ← mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv H hdet_u, one_toEuclideanLin_apply, neg_add_cancel]
  have hgrad_wStar : gameGradient f g wStar = 0 := by
    apply (sumEuclideanEquiv m n).injective
    rw [map_zero]
    simpa [F_euc, wStar] using hFzStar
  have hmin_f : ∀ x : EuclideanSpace ℝ (Fin m), f wStar ≤ f (x, wStar.2) := by
    intro x
    have hf_x : ContDiff ℝ 2 (fun x' : EuclideanSpace ℝ (Fin m) ↦ f (x', wStar.2)) :=
      hf_c2.comp (contDiff_id.prodMk contDiff_const)
    refine (convexOn_and_min_of_fderiv2_nonneg hf_x fun x' u ↦ ?_).2 wStar.1 x ?_
    · change 0 ≤ fderiv ℝ (fderiv ℝ (fun x'' ↦ f (x'', wStar.2))) x' u u
      rw [fderiv2_prod_left (w := (x', wStar.2)) hf_c2.contDiffAt u]
      have hu_sum : (u, (0 : EuclideanSpace ℝ (Fin n))) =
          ∑ i : Fin m, u.ofLp i •
            (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sum]
          ext k
          have hsum := map_sum (WithLp.linearEquiv 2 ℝ (Fin m → ℝ))
            (fun i : Fin m ↦ u.ofLp i • EuclideanSpace.single i (1 : ℝ)) Finset.univ
          change u.ofLp k =
            (∑ i : Fin m, u.ofLp i • EuclideanSpace.single i (1 : ℝ)).ofLp k
          rw [show (∑ i : Fin m, u.ofLp i • EuclideanSpace.single i (1 : ℝ)).ofLp =
              ∑ i : Fin m, (u.ofLp i • EuclideanSpace.single i (1 : ℝ)).ofLp from hsum]
          simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
        · simp [Prod.snd_sum]
      have hquad_eq : fderiv ℝ (fderiv ℝ f) (x', wStar.2) (u, 0) (u, 0) =
          ⟪H.toEuclideanLin (sumEuclideanEquiv m n (u, 0)),
            sumEuclideanEquiv m n (u, 0)⟫_ℝ := by
        have hlhs : fderiv ℝ (fderiv ℝ f) (x', wStar.2) (u, 0) (u, 0) =
            ∑ i : Fin m, ∑ j : Fin m,
              u.ofLp i * u.ofLp j *
                fderiv ℝ (fderiv ℝ f) (x', wStar.2)
                  (EuclideanSpace.single j 1, 0) (EuclideanSpace.single i 1, 0) := by
          conv_lhs => rw [hu_sum]
          simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hrhs : ⟪H.toEuclideanLin (sumEuclideanEquiv m n (u, 0)),
            sumEuclideanEquiv m n (u, 0)⟫_ℝ =
            ∑ i : Fin m, ∑ j : Fin m,
              u.ofLp i * u.ofLp j * H (Sum.inl i) (Sum.inl j) := by
          simp only [PiLp.inner_apply, toEuclideanLin_apply, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type, sumEuclideanEquiv_apply_inl, sumEuclideanEquiv_apply_inr,
            WithLp.ofLp_zero, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
            RCLike.inner_apply, conj_trivial]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hlhs, hrhs]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hH_eq (x', wStar.2),
          gameHessian_apply_of_contDiffAt hf_c2.contDiffAt hg_c2.contDiffAt
            (Sum.inl i) (Sum.inl j)]
        simp only [Sum.elim_inl]
      rw [hquad_eq]
      exact hH_psd _
    · have h1 : partialGradX f wStar = 0 := congrArg Prod.fst hgrad_wStar
      ext u
      have h2 : ⟪partialGradX f wStar, u⟫_ℝ = 0 := by simp [h1]
      rwa [inner_partialGradX_eq] at h2
  have hmin_g : ∀ y : EuclideanSpace ℝ (Fin n), g wStar ≤ g (wStar.1, y) := by
    intro y
    have hg_y : ContDiff ℝ 2 (fun y' : EuclideanSpace ℝ (Fin n) ↦ g (wStar.1, y')) :=
      hg_c2.comp (contDiff_const.prodMk contDiff_id)
    refine (convexOn_and_min_of_fderiv2_nonneg hg_y fun y' v ↦ ?_).2 wStar.2 y ?_
    · change 0 ≤ fderiv ℝ (fderiv ℝ (fun y'' ↦ g (wStar.1, y''))) y' v v
      rw [fderiv2_prod_right (w := (wStar.1, y')) hg_c2.contDiffAt v]
      have hv_sum : ((0 : EuclideanSpace ℝ (Fin m)), v) =
          ∑ j : Fin n, v.ofLp j •
            ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single j (1 : ℝ)) := by
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum]
        · simp only [Prod.snd_sum]
          ext k
          have hsum := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
            (fun j : Fin n ↦ v.ofLp j • EuclideanSpace.single j (1 : ℝ)) Finset.univ
          change v.ofLp k =
            (∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ)).ofLp k
          rw [show (∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ)).ofLp =
              ∑ j : Fin n, (v.ofLp j • EuclideanSpace.single j (1 : ℝ)).ofLp from hsum]
          simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
      have hquad_eq : fderiv ℝ (fderiv ℝ g) (wStar.1, y') (0, v) (0, v) =
          ⟪H.toEuclideanLin (sumEuclideanEquiv m n (0, v)),
            sumEuclideanEquiv m n (0, v)⟫_ℝ := by
        have hlhs : fderiv ℝ (fderiv ℝ g) (wStar.1, y') (0, v) (0, v) =
            ∑ i : Fin n, ∑ j : Fin n,
              v.ofLp i * v.ofLp j *
                fderiv ℝ (fderiv ℝ g) (wStar.1, y')
                  (0, EuclideanSpace.single j 1) (0, EuclideanSpace.single i 1) := by
          conv_lhs => rw [hv_sum]
          simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hrhs : ⟪H.toEuclideanLin (sumEuclideanEquiv m n (0, v)),
            sumEuclideanEquiv m n (0, v)⟫_ℝ =
            ∑ i : Fin n, ∑ j : Fin n,
              v.ofLp i * v.ofLp j * H (Sum.inr i) (Sum.inr j) := by
          simp only [PiLp.inner_apply, toEuclideanLin_apply, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type, sumEuclideanEquiv_apply_inl, sumEuclideanEquiv_apply_inr,
            WithLp.ofLp_zero, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
            RCLike.inner_apply, conj_trivial]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hlhs, hrhs]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hH_eq (wStar.1, y'),
          gameHessian_apply_of_contDiffAt hf_c2.contDiffAt hg_c2.contDiffAt
            (Sum.inr i) (Sum.inr j)]
        simp only [Sum.elim_inr]
      rw [hquad_eq]
      exact hH_psd _
    · have h1 : partialGradY g wStar = 0 := congrArg Prod.snd hgrad_wStar
      ext v
      have h2 : ⟪partialGradY g wStar, v⟫_ℝ = 0 := by simp [h1]
      rwa [inner_partialGradY_eq] at h2
  have hne_wStar : IsTwoPlayerNashEquilibrium f g wStar := ⟨hmin_f, hmin_g⟩
  have hsne_wStar : IsStableNashEquilibrium Set.univ Set.univ f g wStar := by
    refine ⟨isTwoPlayerNashEquilibriumOn_univ_iff.mpr hne_wStar, ?_, fun z ↦ ?_⟩
    · rw [hH_eq wStar]
      exact hH_inv
    · rw [hH_eq wStar]
      set zEuc : EuclideanSpace ℝ (Fin m ⊕ Fin n) := WithLp.toLp 2 z
      have hinner : ⟪H.toEuclideanLin zEuc, zEuc⟫_ℝ = dotProduct z (H.mulVec z) := by
        simp [zEuc, PiLp.inner_apply, dotProduct]
      rw [← hinner]
      exact hH_psd zEuc
  have huniq_ne : ∀ w, IsTwoPlayerNashEquilibrium f g w → w = wStar := by
    intro w hw
    have hg0 : gameGradient f g w = 0 :=
      gameGradient_eq_zero_of_isTwoPlayerNashEquilibriumOn
        (isTwoPlayerNashEquilibriumOn_univ_iff.mpr hw) (by simp)
        ((hf_c2.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide) w.1)
        ((hg_c2.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) w.2)
    have hHw : H.toEuclideanLin (sumEuclideanEquiv m n w) = H.toEuclideanLin zStar := by
      have h1 := hF_aff w
      rw [hg0, map_zero] at h1
      have h2 := hFzStar
      rw [hF_euc_eq] at h2
      have hsub : H.toEuclideanLin (sumEuclideanEquiv m n w) - H.toEuclideanLin zStar = 0 := by
        calc H.toEuclideanLin (sumEuclideanEquiv m n w) - H.toEuclideanLin zStar
            = (H.toEuclideanLin (sumEuclideanEquiv m n w) + b) -
                (H.toEuclideanLin zStar + b) := by
                abel
          _ = 0 - 0 := by rw [← h1, ← h2]
          _ = 0 := sub_self 0
      exact sub_eq_zero.mp hsub
    have hz_eq : sumEuclideanEquiv m n w = zStar := by
      calc sumEuclideanEquiv m n w
          = (H⁻¹ * H).toEuclideanLin (sumEuclideanEquiv m n w) := by
              rw [Matrix.nonsing_inv_mul H hdet_u, one_toEuclideanLin_apply]
        _ = (H⁻¹).toEuclideanLin (H.toEuclideanLin (sumEuclideanEquiv m n w)) :=
              mul_toEuclideanLin_apply _ _ _
        _ = (H⁻¹).toEuclideanLin (H.toEuclideanLin zStar) := by rw [hHw]
        _ = (H⁻¹ * H).toEuclideanLin zStar := (mul_toEuclideanLin_apply _ _ _).symm
        _ = zStar := by rw [Matrix.nonsing_inv_mul H hdet_u, one_toEuclideanLin_apply]
    exact (sumEuclideanEquiv m n).injective
      (hz_eq.trans ((sumEuclideanEquiv m n).apply_symm_apply zStar).symm)
  have hA_skew : Aᵀ = -A := by
    ext i j
    simp [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply]
    ring
  have hA_adj : ∀ z : EuclideanSpace ℝ (Fin m ⊕ Fin n),
      ContinuousLinearMap.adjoint (A_op z) = -A_op z := by
    intro _
    apply ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hA_conj : Aᴴ = -A := by
      ext i j
      have h := congrFun (congrFun hA_skew i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      simp [Matrix.conjTranspose_apply, h]
    have h1 : ⟪Aᴴ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [hA_conj, map_neg, LinearMap.neg_apply, inner_neg_left] at h1
    have h2 : ⟪x, A.toEuclideanLin y⟫_ℝ = -⟪A.toEuclideanLin x, y⟫_ℝ := h1.symm
    simpa [A_op, real_inner_comm] using h2
  let S_fin : Matrix (Fin (m + n)) (Fin (m + n)) ℝ := (1 / 2 : ℝ) • (H_fin + H_finᵀ)
  let A_fin : Matrix (Fin (m + n)) (Fin (m + n)) ℝ := (1 / 2 : ℝ) • (H_fin - H_finᵀ)
  have hS_fin_reindex : S_fin = S.reindex e e := by
    ext i j
    simp [S_fin, S, H_fin, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.transpose_apply]
  have hA_fin_reindex : A_fin = A.reindex e e := by
    ext i j
    simp [A_fin, A, H_fin, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.transpose_apply]
  have hS_fin_sn : S_fin.spectralNorm = S.spectralNorm := by
    rw [hS_fin_reindex]
    exact spectralNorm_reindex_self S
  have hH_fin_sv : H_fin.singularValue (m + n - 1) = H.singularValue (m + n - 1) :=
    singularValue_reindex_self H (m + n - 1)
  have hH_fin_inv : IsUnit H_fin := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
    exact hdet_u
  have hτ_fin :
      (∃ (hS_herm : S_fin.IsHermitian),
        0 < hS_herm.minEigenvalue ∧
        0 < τ ∧
        τ < 2 * hS_herm.minEigenvalue / S_fin.spectralNorm ^ 2) ∨
      (S_fin = 0 ∧ IsUnit H_fin ∧ 0 < τ) := by
    rcases hτ_cond with ⟨hS_herm, hlam_pos, hτ0, hτ_lt⟩ | ⟨hS0, hτ0⟩
    · left
      have hS_fin_herm : S_fin.IsHermitian := by
        ext i j
        simp [S_fin, H_fin, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.transpose_apply]
        ring
      have hS_re_herm : (S.reindex e e).IsHermitian := by
        simpa [← hS_fin_reindex] using hS_fin_herm
      have hlam_eq : hS_fin_herm.minEigenvalue = hS_herm.minEigenvalue := by
        have hre := isHermitian_minEigenvalue_reindex_self hmn hS_herm hS_re_herm
        simpa [hS_fin_reindex] using hre
      refine ⟨hS_fin_herm, ?_, hτ0, ?_⟩
      · rwa [hlam_eq]
      · rwa [hlam_eq, hS_fin_sn]
    · right
      have hS_fin0 : S_fin = 0 := by
        rw [hS_fin_reindex, hS0]
        ext i j
        simp
      exact ⟨hS_fin0, hH_fin_inv, hτ0⟩
  have hstrong_fin := quadraticGame_skewPrecond_stronglyMonotone hmn hτ_fin
  have hstrong_Γ : IsStronglyMonotoneOnHilbert Set.univ
      ((τ / 2) * (H.singularValue (m + n - 1)) ^ 2)
      (skewCorrectedOp F_euc A_op τ) := by
    rw [← hH_fin_sv]
    refine ⟨hstrong_fin.1, fun z _ v _ ↦ ?_⟩
    have hdiff_Γ : skewCorrectedOp F_euc A_op τ z - skewCorrectedOp F_euc A_op τ v =
        ((1 - τ • A) * H).toEuclideanLin (z - v) := by
      simp only [skewCorrectedOp_apply, F_euc, A_op, hF_euc_eq,
        LinearMap.coe_toContinuousLinearMap']
      rw [mul_toEuclideanLin_apply]
      ext i
      simp [toEuclideanLin_apply]
      ring
    have hfin_apply : ((1 - τ • A_fin) * H_fin).toEuclideanLin (eIso (z - v)) =
        eIso (((1 - τ • A) * H).toEuclideanLin (z - v)) := by
      rw [mul_toEuclideanLin_apply, mul_toEuclideanLin_apply]
      have h1 : H_fin.toEuclideanLin (eIso (z - v)) = eIso (H.toEuclideanLin (z - v)) := by
        rw [toEuclideanLin_reindex_self, eIso.symm_apply_apply]
      have hA_fin_lin : ∀ w : EuclideanSpace ℝ (Fin m ⊕ Fin n),
          A_fin.toEuclideanLin (eIso w) = eIso (A.toEuclideanLin w) := fun w ↦ by
        rw [hA_fin_reindex, toEuclideanLin_reindex_self, eIso.symm_apply_apply]
      have h2 : ∀ w : EuclideanSpace ℝ (Fin m ⊕ Fin n),
          (1 - τ • A_fin).toEuclideanLin (eIso w) = eIso ((1 - τ • A).toEuclideanLin w) := by
        intro w
        rw [sub_toEuclideanLin_apply (1 : Matrix _ _ ℝ) (τ • A_fin),
          one_toEuclideanLin_apply, smul_toEuclideanLin_apply τ A_fin,
          sub_toEuclideanLin_apply (1 : Matrix _ _ ℝ) (τ • A),
          one_toEuclideanLin_apply, smul_toEuclideanLin_apply τ A,
          hA_fin_lin, eIso.map_sub, eIso.map_smul]
      rw [h1, h2]
    have hsub_fin := hstrong_fin.2 (eIso (z - v)) (Set.mem_univ _)
      (0 : EuclideanSpace ℝ (Fin (m + n))) (Set.mem_univ _)
    simp only [map_zero, sub_zero, eIso.norm_map] at hsub_fin
    have hA_fin_def : A_fin = (1 / 2 : ℝ) • (H_fin - H_finᵀ) := rfl
    rw [← hA_fin_def, hfin_apply, eIso.inner_map_map] at hsub_fin
    rwa [hdiff_Γ]
  set LΓ : ℝ := Real.sqrt (1 + τ ^ 2 * A.spectralNorm ^ 2) * H.spectralNorm
  have hLΓ_pos : 0 < LΓ := by
    have hH_pos : 0 < H.spectralNorm :=
      lt_of_le_of_ne (Matrix.spectralNorm_nonneg H) fun h0 ↦ by
        have hH0 : H = 0 := (Matrix.spectralNorm_eq_zero_iff H).mp h0.symm
        simp [hH0] at hdet_ne
    positivity
  have hLΓ : IsLipschitzOnHilbert Set.univ LΓ (skewCorrectedOp F_euc A_op τ) := by
    refine ⟨hLΓ_pos.le, fun z _ v _ ↦ ?_⟩
    have hdiff_Γ : skewCorrectedOp F_euc A_op τ z - skewCorrectedOp F_euc A_op τ v =
        (H.toEuclideanLin (z - v)) - τ • (A_op 0) (H.toEuclideanLin (z - v)) := by
      simp only [skewCorrectedOp_apply, F_euc, A_op, hF_euc_eq,
        LinearMap.coe_toContinuousLinearMap']
      ext i
      simp [toEuclideanLin_apply]
      ring
    have hsq : ‖skewCorrectedOp F_euc A_op τ z - skewCorrectedOp F_euc A_op τ v‖ ^ 2 ≤
        (LΓ * ‖z - v‖) ^ 2 := by
      rw [hdiff_Γ, norm_sub_smul_skew_sq (hA_adj 0)]
      have h1 : ‖(A_op 0) (H.toEuclideanLin (z - v))‖ ≤
          A.spectralNorm * ‖H.toEuclideanLin (z - v)‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm A _
      have h2 : ‖H.toEuclideanLin (z - v)‖ ≤ H.spectralNorm * ‖z - v‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm H _
      have hA_sq : ‖(A_op 0) (H.toEuclideanLin (z - v))‖ ^ 2 ≤
          A.spectralNorm ^ 2 * ‖H.toEuclideanLin (z - v)‖ ^ 2 := by
        nlinarith [norm_nonneg ((A_op 0) (H.toEuclideanLin (z - v))),
          norm_nonneg (H.toEuclideanLin (z - v)), Matrix.spectralNorm_nonneg A]
      have hH_sq : ‖H.toEuclideanLin (z - v)‖ ^ 2 ≤ H.spectralNorm ^ 2 * ‖z - v‖ ^ 2 := by
        nlinarith [norm_nonneg (H.toEuclideanLin (z - v)), norm_nonneg (z - v),
          Matrix.spectralNorm_nonneg H]
      have hL_sq : (LΓ * ‖z - v‖) ^ 2 =
          (1 + τ ^ 2 * A.spectralNorm ^ 2) * H.spectralNorm ^ 2 * ‖z - v‖ ^ 2 := by
        dsimp [LΓ]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      calc ‖H.toEuclideanLin (z - v)‖ ^ 2 + τ ^ 2 * ‖(A_op 0) (H.toEuclideanLin (z - v))‖ ^ 2
          ≤ ‖H.toEuclideanLin (z - v)‖ ^ 2 +
              τ ^ 2 * (A.spectralNorm ^ 2 * ‖H.toEuclideanLin (z - v)‖ ^ 2) := by gcongr
        _ = (1 + τ ^ 2 * A.spectralNorm ^ 2) * ‖H.toEuclideanLin (z - v)‖ ^ 2 := by ring
        _ ≤ (1 + τ ^ 2 * A.spectralNorm ^ 2) * (H.spectralNorm ^ 2 * ‖z - v‖ ^ 2) := by gcongr
        _ = (LΓ * ‖z - v‖) ^ 2 := by rw [hL_sq]; ring
    nlinarith [norm_nonneg (skewCorrectedOp F_euc A_op τ z - skewCorrectedOp F_euc A_op τ v),
      mul_nonneg hLΓ_pos.le (norm_nonneg (z - v))]
  have hη_lt' : η < 2 * ((τ / 2) * (H.singularValue (m + n - 1)) ^ 2) / LΓ ^ 2 := by
    have hL_sq : LΓ ^ 2 = (1 + τ ^ 2 * A.spectralNorm ^ 2) * H.spectralNorm ^ 2 := by
      dsimp [LΓ]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hnum : 2 * ((τ / 2) * (H.singularValue (m + n - 1)) ^ 2) =
        τ * (H.singularValue (m + n - 1)) ^ 2 := by ring
    rw [hnum, hL_sq]
    exact hη_ub
  obtain ⟨p, hp_zero, _, q, hq0, hq1, hconv⟩ :=
    stronglyMonotone_forwardStep_tendsto Set.univ_nonempty isClosed_univ hLΓ
      hstrong_Γ hη0 hη_lt' (Set.mapsTo_univ _ _)
  have hp_eq : p = sumEuclideanEquiv m n wStar := by
    have hp0 : F_euc p = 0 := by
      rw [zeroSetOn_skewCorrectedOp_eq (fun z _ ↦ hA_adj z) τ] at hp_zero
      exact hp_zero.2
    have hHp : H.toEuclideanLin p = H.toEuclideanLin zStar := by
      have h1 := hp0
      rw [hF_euc_eq] at h1
      have h2 := hFzStar
      rw [hF_euc_eq] at h2
      exact sub_eq_zero.mp (by calc H.toEuclideanLin p - H.toEuclideanLin zStar
          = (H.toEuclideanLin p + b) - (H.toEuclideanLin zStar + b) := by abel
        _ = 0 - 0 := by rw [h1, h2]
        _ = 0 := sub_self 0)
    have hpz : p = zStar := by
      calc p = (H⁻¹ * H).toEuclideanLin p := by
              rw [Matrix.nonsing_inv_mul H hdet_u, one_toEuclideanLin_apply]
        _ = (H⁻¹).toEuclideanLin (H.toEuclideanLin p) := mul_toEuclideanLin_apply _ _ _
        _ = (H⁻¹).toEuclideanLin (H.toEuclideanLin zStar) := by rw [hHp]
        _ = (H⁻¹ * H).toEuclideanLin zStar := (mul_toEuclideanLin_apply _ _ _).symm
        _ = zStar := by rw [Matrix.nonsing_inv_mul H hdet_u, one_toEuclideanLin_apply]
    rw [hpz, show wStar = (sumEuclideanEquiv m n).symm zStar from rfl,
      (sumEuclideanEquiv m n).apply_symm_apply]
  subst hp_eq
  refine ⟨wStar, hsne_wStar, huniq_ne, q, hq0, hq1, fun z₀ ↦ ?_⟩
  simpa only [sgaStepOp_eq_forwardStepOp] using hconv z₀ (Set.mem_univ z₀)

end QuadraticGameConvergence

end Papers.arxiv_2510_25716
