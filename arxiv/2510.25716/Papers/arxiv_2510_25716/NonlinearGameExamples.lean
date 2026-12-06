module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Vater, Katherine Rossella Foglia,
   Vittorio Colao, Alfio Borzì, "A Low-Rank Symplectic Gradient Adjustment Method for Computing
   Nash Equilibria", arXiv:2510.25716 (v1), https://arxiv.org/abs/2510.25716v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25716.Examples
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonconvex Low-Dimensional and High-Dimensional Nonlinear Benchmark Games

This module formalizes the analytical characterizations of the two deterministic nonlinear test
games in Vater, Foglia, Colao, and Borzì, *A Low-Rank Symplectic Gradient Adjustment Method for
Computing Nash Equilibria* (`arXiv:2510.25716v1`, Sections 6.1 and 6.2):

* Low-dimensional nonconvex multi-equilibrium game (`subsec:low-dimensional-multiple-equilibria`,
  `main.tex:2705-2839`): exact classification of the three stationary points `E₀, E₁, E₂`, proof
  that `E₀` and `E₂` are isolated local Nash equilibria while `E₁` is not a local NE, and proof
  that neither `E₀` nor `E₂` is a stable Nash equilibrium.
* High-dimensional nonlinear game (`subsec:high-dimensional-known-equilibrium`,
  `main.tex:3050-3246`): explicit formulas for the game gradient `F` and block game Hessian
  `H_F(x, y)`, `0.3 ‖z‖²` coercivity lower bound on `S_F(0, 0)`, positive definiteness of
  `S_F(0, 0)`, invertibility of `H_F(0, 0)`, and certification that `(0, 0)` is an isolated
  stable Nash equilibrium.

## Source correspondence

* Section 6.1 (`main.tex:2705-2839`): `lowDimNonconvexF`, `lowDimNonconvexG`,
  `lowDimNonconvex_gameGradient`, `lowDimNonconvex_stationary_iff`,
  `lowDimNonconvex_gameHessian_entries`, `lowDimNonconvex_hessian_det`,
  `lowDimNonconvex_E0_isolatedLocalNE`, `lowDimNonconvex_E2_isolatedLocalNE`,
  `lowDimNonconvex_E1_not_localNE`, `lowDimNonconvex_E0_not_SNE`, `lowDimNonconvex_E2_not_SNE`.
* Section 6.2 (`main.tex:3050-3246`): `highDimNonlinearF`, `highDimNonlinearG`,
  `highDimNonlinear_gameGradient`, `highDimNonlinear_gameGradient_zero`,
  `highDimNonlinear_gameHessian`, `highDimNonlinear_symm_quadForm_lower_bound`,
  `highDimNonlinear_zero_isolatedLocalNE_and_SNE`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_25716

open Filter Topology
open scoped InnerProductSpace Matrix

private lemma nl_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin v).ofLp i = (A.mulVec v.ofLp) i :=
  rfl

section LowDimNonconvexExample

/-- Player 1 objective `f(x, y) = (1 - x)² + 100 (y - x²)²` of Section 6.1
(`main.tex:2714`). -/
@[nolint defsWithUnderscore]
noncomputable def lowDimNonconvexF
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 - w.1.ofLp 0) ^ 2 + 100 * (w.2.ofLp 0 - (w.1.ofLp 0) ^ 2) ^ 2

/-- Player 2 objective `g(x, y) = (x - 1)² + (y - 1)²` of Section 6.1
(`main.tex:2716`). -/
@[nolint defsWithUnderscore]
noncomputable def lowDimNonconvexG
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (w.1.ofLp 0 - 1) ^ 2 + (w.2.ofLp 0 - 1) ^ 2

/-- First stationary point `E₀ = ((-10 - 7√2)/20, 1)` (`main.tex:2745`). -/
@[nolint defsWithUnderscore]
noncomputable def lowDimE0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  mkPair1D ((-10 - 7 * Real.sqrt 2) / 20) 1

/-- Second stationary point `E₁ = ((-10 + 7√2)/20, 1)` (`main.tex:2748`). -/
@[nolint defsWithUnderscore]
noncomputable def lowDimE1 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  mkPair1D ((-10 + 7 * Real.sqrt 2) / 20) 1

/-- Third stationary point `E₂ = (1, 1)` (`main.tex:2751`). -/
@[nolint defsWithUnderscore]
noncomputable def lowDimE2 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  mkPair1D 1 1

theorem lowDimNonconvex_gameGradient
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    gameGradient lowDimNonconvexF lowDimNonconvexG w =
      mkPair1D (2 * (w.1.ofLp 0 - 1) - 400 * w.1.ofLp 0 * (w.2.ofLp 0 - (w.1.ofLp 0) ^ 2))
        (2 * (w.2.ofLp 0 - 1)) := by
  refine Prod.ext ?_ ?_
  · rw [gameGradient_fst]
    refine partialGradX_1D_eq ?_
    dsimp [lowDimNonconvexF]
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 + 100 * (w.2.ofLp 0 - t ^ 2) ^ 2)
        (2 * (1 - w.1.ofLp 0) ^ 1 * (0 - 1) +
          100 * (2 * (w.2.ofLp 0 - (w.1.ofLp 0) ^ 2) ^ 1 * (0 - 2 * (w.1.ofLp 0) ^ 1)))
        (w.1.ofLp 0) := by
      have hraw : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 + 100 * (w.2.ofLp 0 - t ^ 2) ^ 2) _
          (w.1.ofLp 0) :=
        (((hasDerivAt_const (w.1.ofLp 0) 1).fun_sub
          (hasDerivAt_id (w.1.ofLp 0))).fun_pow 2).fun_add
          ((((hasDerivAt_const (w.1.ofLp 0) (w.2.ofLp 0)).fun_sub
            (hasDerivAt_pow 2 (w.1.ofLp 0))).fun_pow 2).const_mul 100)
      convert hraw using 1
      dsimp only [id_eq]
      ring
    convert h1 using 1
    ring
  · rw [gameGradient_snd]
    refine partialGradY_1D_eq ?_
    dsimp [lowDimNonconvexG]
    have h1 : HasDerivAt (fun t : ℝ ↦ (w.1.ofLp 0 - 1) ^ 2 + (t - 1) ^ 2)
        (0 + 2 * (w.2.ofLp 0 - 1) ^ 1 * (1 - 0)) (w.2.ofLp 0) := by
      have hraw : HasDerivAt (fun t : ℝ ↦ (w.1.ofLp 0 - 1) ^ 2 + (t - 1) ^ 2) _
          (w.2.ofLp 0) :=
        (hasDerivAt_const (w.2.ofLp 0) ((w.1.ofLp 0 - 1) ^ 2)).fun_add
          (((hasDerivAt_id (w.2.ofLp 0)).sub_const 1).fun_pow 2)
      convert hraw using 1
      dsimp only [id_eq]
      ring
    convert h1 using 1
    ring

/-- **Stationary-point classification (`main.tex:2740-2753`)**: the game gradient `F(x, y)`
vanishes if and only if `(x, y) ∈ {E₀, E₁, E₂}`. -/
theorem lowDimNonconvex_stationary_iff
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    gameGradient lowDimNonconvexF lowDimNonconvexG w = 0 ↔
      w = lowDimE0 ∨ w = lowDimE1 ∨ w = lowDimE2 := by
  rw [lowDimNonconvex_gameGradient, eq_mkPair1D w, mkPair1D_zero, mkPair1D_eq_iff, lowDimE0,
    lowDimE1, lowDimE2, mkPair1D_eq_iff, mkPair1D_eq_iff, mkPair1D_eq_iff]
  simp only [mkPair1D_fst_apply, mkPair1D_snd_apply]
  constructor
  · rintro ⟨hx, hy⟩
    have hy1 : w.2.ofLp 0 = 1 := by linarith
    rw [hy1] at hx
    have hfac : 2 * (w.1.ofLp 0 - 1) * (200 * (w.1.ofLp 0) ^ 2 + 200 * w.1.ofLp 0 + 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · right; right
      exact ⟨by linarith, hy1⟩
    · have hsq : (20 * w.1.ofLp 0 + 10) ^ 2 = (7 * Real.sqrt 2) ^ 2 := by
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hm
      · right; left
        exact ⟨by linarith, hy1⟩
      · left
        exact ⟨by linarith, hy1⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
      rw [hx, hy] <;>
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num) <;>
      exact ⟨by nlinarith, by ring⟩

/-- Exact game Hessian entries for Section 6.1 (`main.tex:2775-2783`). -/
theorem lowDimNonconvex_gameHessian_entries
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    gameHessian lowDimNonconvexF lowDimNonconvexG w (Sum.inl 0) (Sum.inl 0) =
        2 - 400 * w.2.ofLp 0 + 1200 * (w.1.ofLp 0) ^ 2 ∧
      gameHessian lowDimNonconvexF lowDimNonconvexG w (Sum.inl 0) (Sum.inr 0) =
        -400 * w.1.ofLp 0 ∧
      gameHessian lowDimNonconvexF lowDimNonconvexG w (Sum.inr 0) (Sum.inl 0) = 0 ∧
      gameHessian lowDimNonconvexF lowDimNonconvexG w (Sum.inr 0) (Sum.inr 0) = 2 := by
  have h1 : (fun u ↦ (gameGradient lowDimNonconvexF lowDimNonconvexG u).1.ofLp 0) =
      fun u ↦ 2 * (u.1.ofLp 0 - 1) - 400 * u.1.ofLp 0 * (u.2.ofLp 0 - (u.1.ofLp 0) ^ 2) :=
    funext fun u ↦ by rw [lowDimNonconvex_gameGradient]; rfl
  have h2 : (fun u ↦ (gameGradient lowDimNonconvexF lowDimNonconvexG u).2.ofLp 0) =
      fun u ↦ 2 * (u.2.ofLp 0 - 1) :=
    funext fun u ↦ by rw [lowDimNonconvex_gameGradient]; rfl
  have hx := hasFDerivAt_fstCoord1D w
  have hy := hasFDerivAt_sndCoord1D w
  have hd1_aux := ((hx.sub_const 1).const_mul 2).sub ((hx.const_mul 400).mul (hy.sub (hx.pow 2)))
  have hd2_aux := (hy.sub_const 1).const_mul 2
  have hd1 : HasFDerivAt
      (fun u ↦ (gameGradient lowDimNonconvexF lowDimNonconvexG u).1.ofLp 0) _ w :=
    hd1_aux.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by rw [h1]; rfl)
  have hd2 : HasFDerivAt
      (fun u ↦ (gameGradient lowDimNonconvexF lowDimNonconvexG u).2.ofLp 0) _ w :=
    hd2_aux.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by rw [h2])
  obtain ⟨e11, e12, e21, e22⟩ := gameHessian_1D_entries hd1 hd2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e11]; simp; ring
  · rw [e12]; simp
  · rw [e21]; simp
  · rw [e22]; simp

/-- Exact determinant formula `det H_F(x, y) = 2 (2 - 400 y + 1200 x²)` (`main.tex:2798-2801`). -/
theorem lowDimNonconvex_hessian_det
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    (gameHessian lowDimNonconvexF lowDimNonconvexG w).det =
      2 * (2 - 400 * w.2.ofLp 0 + 1200 * (w.1.ofLp 0) ^ 2) := by
  obtain ⟨h11, h12, h21, h22⟩ := lowDimNonconvex_gameHessian_entries w
  rw [← Matrix.det_reindex_self (finSumFinEquiv (m := 1) (n := 1)), Matrix.det_fin_two]
  have hi0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := rfl
  have hi1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := rfl
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hi0, hi1, h11, h12, h21, h22]
  ring

/-- `E₁` is a stationary point (`F(E₁) = 0`) that is NOT a local Nash equilibrium
(`main.tex:2766, 2770-2772`), because `f_{xx}(E₁) = 196 - 420√2 < 0`. -/
theorem lowDimNonconvex_E1_not_localNE :
    ¬ IsLocalTwoPlayerNashEquilibrium Set.univ Set.univ
      lowDimNonconvexF lowDimNonconvexG lowDimE1 := by
  rintro ⟨U, hU, -, -, ⟨-, -, hminX, -⟩⟩
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨r, hr_pos, hball⟩ := hU
  let x₁ : ℝ := (-10 + 7 * Real.sqrt 2) / 20
  have hx₁_eq : lowDimE1.1.ofLp 0 = x₁ := rfl
  let t : ℝ := min (r / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  let x' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ x₁ + t)
  have hx'_mem : x' ∈ Set.univ ∩ U := by
    refine ⟨Set.mem_univ _, hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
      x', hx₁_eq, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos ht_pos,
      Real.sqrt_sq ht_pos.le]
    linarith [min_le_left (r / 2) (1 / 2)]
  have hle := hminX x' hx'_mem
  simp only [lowDimNonconvexF, lowDimE1, mkPair1D_fst_apply, mkPair1D_snd_apply, x'] at hle
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < (1.5 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiff : ((1 - (x₁ + t)) ^ 2 + 100 * (1 - (x₁ + t) ^ 2) ^ 2) -
      ((1 - x₁) ^ 2 + 100 * (1 - x₁ ^ 2) ^ 2) =
      t ^ 2 * ((98 - 210 * Real.sqrt 2) + t * (400 * x₁ + 100 * t)) := by
    dsimp [x₁]
    have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, hs2]
    ring_nf
    rw [hs3, hs2]
    ring
  have hcoeff_neg : (98 - 210 * Real.sqrt 2) + t * (400 * x₁ + 100 * t) < 0 := by
    have ht_le : t ≤ 1 / 2 := min_le_right _ _
    have h400 : 400 * x₁ + 100 * t < 60 := by
      dsimp [x₁]
      linarith
    have ht_bound : t * (400 * x₁ + 100 * t) ≤ t * 60 :=
      mul_le_mul_of_nonneg_left h400.le ht_pos.le
    linarith
  have hprod_neg : t ^ 2 * ((98 - 210 * Real.sqrt 2) + t * (400 * x₁ + 100 * t)) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos ht_pos) hcoeff_neg
  dsimp only [x₁] at hdiff hle hprod_neg
  linarith

/-- Neither `E₀` nor `E₂` is a stable Nash equilibrium (`main.tex:2830-2839`), because `S_F(E_i)`
is indefinite (`⟪v, H_F(E_i) v⟫ = -398 - 18800 x_i² < 0` for `v = (1, 100 x_i)`, while
`⟪w, H_F(E_i) w⟫ = 2 > 0` for `w = (0, 1)`). In particular, `S_F(E_i)` is not positive
semidefinite and `E_i` fails `IsStableNashEquilibrium` on every strategy domain `X × Y`
(including any local Nash equilibrium neighbourhood). -/
theorem lowDimNonconvex_E0_not_SNE :
    ¬ (gameHessianSymm lowDimNonconvexF lowDimNonconvexG lowDimE0).PosSemidef ∧
      (∃ z : Fin 1 ⊕ Fin 1 → ℝ,
        dotProduct z ((gameHessian lowDimNonconvexF lowDimNonconvexG lowDimE0).mulVec z) < 0) ∧
      (∃ z : Fin 1 ⊕ Fin 1 → ℝ,
        0 < dotProduct z ((gameHessian lowDimNonconvexF lowDimNonconvexG lowDimE0).mulVec z)) ∧
      (∀ X Y : Set (EuclideanSpace ℝ (Fin 1)),
        ¬ IsStableNashEquilibrium X Y lowDimNonconvexF lowDimNonconvexG lowDimE0) := by
  obtain ⟨h11, h12, h21, h22⟩ := lowDimNonconvex_gameHessian_entries lowDimE0
  let x₀ : ℝ := (-10 - 7 * Real.sqrt 2) / 20
  let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 100 * x₀)
  have hv_neg :
      dotProduct v ((gameHessian lowDimNonconvexF lowDimNonconvexG lowDimE0).mulVec v) < 0 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, v, Sum.elim_inl, Sum.elim_inr,
      h11, h12, h21, h22]
    simp only [lowDimE0, mkPair1D_fst_apply, mkPair1D_snd_apply]
    change 1 * ((2 - 400 * 1 + 1200 * x₀ ^ 2) * 1 + (-400 * x₀) * (100 * x₀)) +
      100 * x₀ * (0 * 1 + 2 * (100 * x₀)) < 0
    nlinarith [sq_nonneg x₀]
  let w : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hw_pos :
      0 < dotProduct w ((gameHessian lowDimNonconvexF lowDimNonconvexG lowDimE0).mulVec w) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, w, Sum.elim_inl, Sum.elim_inr, h22]
    norm_num
  refine ⟨fun hpsd ↦ ?_, ⟨v, hv_neg⟩, ⟨w, hw_pos⟩, fun X Y hSNE ↦ ?_⟩
  · have hq := hpsd.dotProduct_mulVec_nonneg v
    simp only [star_trivial, ← quadForm_gameHessian_eq_symm] at hq
    linarith
  · have hq := hSNE.2.2 v
    linarith

theorem lowDimNonconvex_E2_not_SNE :
    ¬ (gameHessianSymm lowDimNonconvexF lowDimNonconvexG lowDimE2).PosSemidef ∧
      (∃ z : Fin 1 ⊕ Fin 1 → ℝ,
        dotProduct z ((gameHessian lowDimNonconvexF lowDimNonconvexG lowDimE2).mulVec z) < 0) ∧
      (∃ z : Fin 1 ⊕ Fin 1 → ℝ,
        0 < dotProduct z ((gameHessian lowDimNonconvexF lowDimNonconvexG lowDimE2).mulVec z)) ∧
      (∀ X Y : Set (EuclideanSpace ℝ (Fin 1)),
        ¬ IsStableNashEquilibrium X Y lowDimNonconvexF lowDimNonconvexG lowDimE2) := by
  obtain ⟨h11, h12, h21, h22⟩ := lowDimNonconvex_gameHessian_entries lowDimE2
  let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 100)
  have hv_neg :
      dotProduct v ((gameHessian lowDimNonconvexF lowDimNonconvexG lowDimE2).mulVec v) < 0 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, v, Sum.elim_inl, Sum.elim_inr,
      h11, h12, h21, h22]
    simp only [lowDimE2, mkPair1D_fst_apply, mkPair1D_snd_apply]
    norm_num
  let w : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hw_pos :
      0 < dotProduct w ((gameHessian lowDimNonconvexF lowDimNonconvexG lowDimE2).mulVec w) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, w, Sum.elim_inl, Sum.elim_inr, h22]
    norm_num
  refine ⟨fun hpsd ↦ ?_, ⟨v, hv_neg⟩, ⟨w, hw_pos⟩, fun X Y hSNE ↦ ?_⟩
  · have hq := hpsd.dotProduct_mulVec_nonneg v
    simp only [star_trivial, ← quadForm_gameHessian_eq_symm] at hq
    linarith
  · have hq := hSNE.2.2 v
    linarith

private lemma lowDimNonconvex_contDiff :
    ContDiff ℝ 2 lowDimNonconvexF ∧
      ContDiff ℝ 2 lowDimNonconvexG ∧
      ContDiff ℝ 1 (gameGradient lowDimNonconvexF lowDimNonconvexG) := by
  have hx : ContDiff ℝ 2
      (fun w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ w.1.ofLp 0) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).comp contDiff_fst
  have hy : ContDiff ℝ 2
      (fun w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ w.2.ofLp 0) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).comp contDiff_snd
  refine ⟨?_, ?_, ?_⟩
  · exact ((contDiff_const.sub hx).pow 2).add (contDiff_const.mul ((hy.sub (hx.pow 2)).pow 2))
  · exact ((hx.sub contDiff_const).pow 2).add ((hy.sub contDiff_const).pow 2)
  · have hsum : gameGradient lowDimNonconvexF lowDimNonconvexG =
        fun u ↦ (2 * (u.1.ofLp 0 - 1) - 400 * u.1.ofLp 0 * (u.2.ofLp 0 - (u.1.ofLp 0) ^ 2)) •
          mkPair1D 1 0 + (2 * (u.2.ofLp 0 - 1)) • mkPair1D 0 1 := by
      ext u i <;> fin_cases i <;> simp [lowDimNonconvex_gameGradient]
    rw [hsum]
    have hx1 := hx.of_le one_le_two
    have hy1 := hy.of_le one_le_two
    have hc1 : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (2 * (u.1.ofLp 0 - 1) - 400 * u.1.ofLp 0 * (u.2.ofLp 0 - (u.1.ofLp 0) ^ 2)) •
          mkPair1D 1 0) :=
      ((((contDiff_const (c := (2 : ℝ))).mul (hx1.sub (contDiff_const (c := (1 : ℝ))))).sub
        (((contDiff_const (c := (400 : ℝ))).mul hx1).mul (hy1.sub (hx1.pow 2))))).smul
        (contDiff_const (c := mkPair1D 1 0))
    have hc2 : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (2 * (u.2.ofLp 0 - 1)) • mkPair1D 0 1) :=
      ((contDiff_const (c := (2 : ℝ))).mul (hy1.sub (contDiff_const (c := (1 : ℝ))))).smul
        (contDiff_const (c := mkPair1D 0 1))
    exact hc1.add hc2

private lemma lowDimNonconvex_isIsolatedLocalNE_of_pos {x : ℝ}
    (hgrad : gameGradient lowDimNonconvexF lowDimNonconvexG (mkPair1D x 1) = 0)
    (hfxx : 0 < 2 - 400 * (1 : ℝ) + 1200 * x ^ 2) :
    IsIsolatedLocalTwoPlayerNashEquilibrium Set.univ Set.univ
      lowDimNonconvexF lowDimNonconvexG (mkPair1D x 1) := by
  obtain ⟨hf_cd, hg_cd, hF_cd⟩ := lowDimNonconvex_contDiff
  have hloc : IsLocalTwoPlayerNashEquilibrium Set.univ Set.univ
      lowDimNonconvexF lowDimNonconvexG (mkPair1D x 1) := by
    refine isLocalTwoPlayerNashEquilibrium_of_strict_secondOrder
      (by simp)
      (hf_cd.contDiffAt.comp _ (contDiffAt_id.prodMk contDiffAt_const))
      (hg_cd.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id))
      hgrad (fun u hu ↦ ?_) (fun v hv ↦ ?_)
    · have hu0 : u.ofLp 0 ≠ 0 := fun h ↦ hu (by ext i; fin_cases i; exact h)
      have hfd : ∀ x' : EuclideanSpace ℝ (Fin 1),
          fderiv ℝ (fun t ↦ lowDimNonconvexF (t, (mkPair1D x 1).2)) x' =
            (2 * (x'.ofLp 0 - 1) - 400 * x'.ofLp 0 * (1 - (x'.ofLp 0) ^ 2)) •
              (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0) := by
        intro x'
        have hx1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 1 ↦ ℝ) x' 0
        have hd : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 + 100 * (1 - t ^ 2) ^ 2)
            (2 * (x'.ofLp 0 - 1) - 400 * x'.ofLp 0 * (1 - (x'.ofLp 0) ^ 2)) (x'.ofLp 0) := by
          have hraw : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 + 100 * (1 - t ^ 2) ^ 2) _
              (x'.ofLp 0) :=
            (((hasDerivAt_const (x'.ofLp 0) 1).fun_sub
              (hasDerivAt_id (x'.ofLp 0))).fun_pow 2).fun_add
              ((((hasDerivAt_const (x'.ofLp 0) 1).fun_sub
                (hasDerivAt_pow 2 (x'.ofLp 0))).fun_pow 2).const_mul 100)
          convert hraw using 1
          dsimp only [id_eq]
          ring
        have hcomp : (fun t : EuclideanSpace ℝ (Fin 1) ↦ lowDimNonconvexF (t, (mkPair1D x 1).2)) =
            (fun t : ℝ ↦ (1 - t) ^ 2 + 100 * (1 - t ^ 2) ^ 2) ∘ (fun t ↦ t.ofLp 0) := rfl
        rw [hcomp, (hd.hasFDerivAt.comp x' hx1).fderiv]
        ext w
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_apply, PiLp.proj_apply, smul_eq_mul]
        ring
      have hfd2 : HasFDerivAt
          (fderiv ℝ (fun t ↦ lowDimNonconvexF (t, (mkPair1D x 1).2)))
          ((2 - 400 * (1 : ℝ) + 1200 * x ^ 2) •
            ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).smulRight
              (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0))) (mkPair1D x 1).1 := by
        rw [funext hfd]
        have hx1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2)
          (E := fun _ : Fin 1 ↦ ℝ) (mkPair1D x 1).1 0
        have hd : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1) - 400 * t * (1 - t ^ 2))
            (2 - 400 * (1 : ℝ) + 1200 * x ^ 2) x := by
          have hraw : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1) - 400 * t * (1 - t ^ 2)) _ x :=
            (((hasDerivAt_id x).sub_const 1).const_mul 2).fun_sub
              (((hasDerivAt_id x).const_mul 400).fun_mul
                ((hasDerivAt_const x 1).fun_sub (hasDerivAt_pow 2 x)))
          convert hraw using 1
          dsimp only [id_eq]
          ring
        have hcomp := (hd.hasFDerivAt.comp (mkPair1D x 1).1 hx1).smul_const
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)
        have hderiv : ((ContinuousLinearMap.toSpanSingleton ℝ
            (2 - 400 * (1 : ℝ) + 1200 * x ^ 2)).comp
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)).smulRight
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) =
            (2 - 400 * (1 : ℝ) + 1200 * x ^ 2) •
              ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).smulRight
                (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)) := by
          ext w z
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
          ring
        rw [hderiv] at hcomp
        exact hcomp
      rw [hfd2.fderiv]
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.proj_apply, smul_eq_mul]
      exact mul_pos hfxx (mul_self_pos.mpr hu0)
    · have hv0 : v.ofLp 0 ≠ 0 := fun h ↦ hv (by ext i; fin_cases i; exact h)
      have hfd : ∀ y' : EuclideanSpace ℝ (Fin 1),
          fderiv ℝ (fun t ↦ lowDimNonconvexG ((mkPair1D x 1).1, t)) y' =
            (2 * (y'.ofLp 0 - 1)) • (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0) := by
        intro y'
        have hy1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 1 ↦ ℝ) y' 0
        have hd : HasDerivAt (fun t : ℝ ↦ (x - 1) ^ 2 + (t - 1) ^ 2)
            (2 * (y'.ofLp 0 - 1)) (y'.ofLp 0) := by
          have hraw : HasDerivAt (fun t : ℝ ↦ (x - 1) ^ 2 + (t - 1) ^ 2) _ (y'.ofLp 0) :=
            (hasDerivAt_const (y'.ofLp 0) ((x - 1) ^ 2)).fun_add
              (((hasDerivAt_id (y'.ofLp 0)).sub_const 1).fun_pow 2)
          convert hraw using 1
          dsimp only [id_eq]
          ring
        have hcomp : (fun t : EuclideanSpace ℝ (Fin 1) ↦ lowDimNonconvexG ((mkPair1D x 1).1, t)) =
            (fun t : ℝ ↦ (x - 1) ^ 2 + (t - 1) ^ 2) ∘ (fun t ↦ t.ofLp 0) := rfl
        rw [hcomp, (hd.hasFDerivAt.comp y' hy1).fderiv]
        ext w
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_apply, PiLp.proj_apply, smul_eq_mul]
        ring
      have hfd2 : HasFDerivAt
          (fderiv ℝ (fun t ↦ lowDimNonconvexG ((mkPair1D x 1).1, t)))
          ((2 : ℝ) • ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).smulRight
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0))) (mkPair1D x 1).2 := by
        rw [funext hfd]
        have hy1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2)
          (E := fun _ : Fin 1 ↦ ℝ) (mkPair1D x 1).2 0
        have hd : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1)) 2 1 := by
          have hraw : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1)) _ 1 :=
            ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul 2
          convert hraw using 1
          norm_num
        have hcomp := (hd.hasFDerivAt.comp (mkPair1D x 1).2 hy1).smul_const
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)
        have hderiv : ((ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ)).comp
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)).smulRight
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) =
            (2 : ℝ) • ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).smulRight
              (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)) := by
          ext w z
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
          ring
        rw [hderiv] at hcomp
        exact hcomp
      rw [hfd2.fderiv]
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.proj_apply, smul_eq_mul]
      exact mul_pos (by norm_num) (mul_self_pos.mpr hv0)
  have hinv : IsUnit (gameHessian lowDimNonconvexF lowDimNonconvexG (mkPair1D x 1)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, lowDimNonconvex_hessian_det]
    simp only [mkPair1D_fst_apply, mkPair1D_snd_apply]
    linarith
  have hf_diff : ∀ w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      DifferentiableAt ℝ (fun x ↦ lowDimNonconvexF (x, w.2)) w.1 := by
    intro w
    change DifferentiableAt ℝ (lowDimNonconvexF ∘ fun x ↦ (x, w.2)) w.1
    exact (hf_cd.differentiable (by simp) (w.1, w.2)).comp w.1
      (differentiableAt_id.prodMk (differentiableAt_const w.2))
  have hg_diff : ∀ w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      DifferentiableAt ℝ (fun y ↦ lowDimNonconvexG (w.1, y)) w.2 := by
    intro w
    change DifferentiableAt ℝ (lowDimNonconvexG ∘ fun y ↦ (w.1, y)) w.2
    exact (hg_cd.differentiable (by simp) (w.1, w.2)).comp w.2
      ((differentiableAt_const (c := w.1)).prodMk differentiableAt_id)
  exact isIsolatedLocalTwoPlayerNashEquilibrium_of_isUnit_gameHessian hloc (by simp)
    hF_cd.contDiffAt hinv
    (Filter.Eventually.of_forall hf_diff)
    (Filter.Eventually.of_forall hg_diff)

/-- `E₀` is an isolated local Nash equilibrium of the Section 6.1 game
(`main.tex:2764, 2804-2811`), since `f_{xx}(E₀) = 196 + 420√2 > 0` and `det H_F(E₀) > 0`. -/
theorem lowDimNonconvex_E0_isolatedLocalNE :
    IsIsolatedLocalTwoPlayerNashEquilibrium Set.univ Set.univ
      lowDimNonconvexF lowDimNonconvexG lowDimE0 := by
  have hgrad0 : gameGradient lowDimNonconvexF lowDimNonconvexG lowDimE0 = 0 :=
    (lowDimNonconvex_stationary_iff lowDimE0).mpr (Or.inl rfl)
  have hfxx : 0 < 2 - 400 * (1 : ℝ) + 1200 * (((-10 - 7 * Real.sqrt 2) / 20) ^ 2) := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  exact lowDimNonconvex_isIsolatedLocalNE_of_pos hgrad0 hfxx

/-- `E₂` is an isolated local Nash equilibrium of the Section 6.1 game
(`main.tex:2768-2771, 2804-2811`), since `f_{xx}(E₂) = 802 > 0` and `det H_F(E₂) = 1604`. -/
theorem lowDimNonconvex_E2_isolatedLocalNE :
    IsIsolatedLocalTwoPlayerNashEquilibrium Set.univ Set.univ
      lowDimNonconvexF lowDimNonconvexG lowDimE2 :=
  lowDimNonconvex_isIsolatedLocalNE_of_pos
    ((lowDimNonconvex_stationary_iff lowDimE2).mpr (Or.inr (Or.inr rfl)))
    (by norm_num)

end LowDimNonconvexExample

section HighDimNonlinearExample

/-- Player 1 objective of Section 6.2 (`main.tex:3057`):
`f(x, y) = (1/2) ∑ i, qx_i x_i² + α ∑ i, ∑ j, sin(ω x_i) C_{ij} sin(ω y_j)`. -/
@[nolint defsWithUnderscore]
noncomputable def highDimNonlinearF {d : ℕ} (qx : Fin d → ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (α ω : ℝ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, qx i * (w.1.ofLp i) ^ 2 +
    α * ∑ i : Fin d, ∑ j : Fin d, Real.sin (ω * w.1.ofLp i) * C i j * Real.sin (ω * w.2.ofLp j)

/-- Player 2 objective of Section 6.2 (`main.tex:3063`):
`g(x, y) = (1/2) ∑ j, qy_j y_j² + β ∑ j, ∑ i, sin(ω y_j) D_{ji} sin(ω x_i)`. -/
@[nolint defsWithUnderscore]
noncomputable def highDimNonlinearG {d : ℕ} (qy : Fin d → ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (β ω : ℝ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin d, qy j * (w.2.ofLp j) ^ 2 +
    β * ∑ j : Fin d, ∑ i : Fin d, Real.sin (ω * w.2.ofLp j) * D j i * Real.sin (ω * w.1.ofLp i)

/-- **Game gradient formula (`main.tex:3073-3084`)**: explicit expression for
`F(x, y) = (∂_x f(x, y), ∂_y g(x, y))` at every `(x, y) ∈ ℝ^d × ℝ^d`. -/
theorem highDimNonlinear_gameGradient {d : ℕ} (qx qy : Fin d → ℝ)
    (C D : Matrix (Fin d) (Fin d) ℝ) (α β ω : ℝ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    gameGradient (highDimNonlinearF qx C α ω) (highDimNonlinearG qy D β ω) w =
      (WithLp.toLp 2 (fun i ↦
          qx i * w.1.ofLp i +
            α * ω * Real.cos (ω * w.1.ofLp i) * ∑ j : Fin d, C i j * Real.sin (ω * w.2.ofLp j)),
        WithLp.toLp 2 (fun j ↦
          qy j * w.2.ofLp j +
            β * ω * Real.cos (ω * w.2.ofLp j) *
              ∑ i : Fin d, D j i * Real.sin (ω * w.1.ofLp i))) := by
  refine Prod.ext ?_ ?_
  · rw [gameGradient_fst]
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_partialGradX_eq]
    have hsum1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, qx i * (x.ofLp i) ^ 2)
        (∑ i : Fin d, (2 * qx i * w.1.ofLp i) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) w.1 := by
      refine HasFDerivAt.fun_sum (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) fun i _ ↦ ?_
      have hi := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin d ↦ ℝ) w.1 i
      have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (x.ofLp i) ^ 2)
          ((2 * w.1.ofLp i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) w.1 := by
        convert (hi.pow 2) using 1
        ext v
        simp only [smul_apply, PiLp.proj_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      convert hsq.const_mul (qx i) using 1
      ext v
      simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
    have hsum2 : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, ∑ j : Fin d, Real.sin (ω * x.ofLp i) * C i j * Real.sin (ω * w.2.ofLp j))
        (∑ i : Fin d,
          (ω * Real.cos (ω * w.1.ofLp i) * ∑ j : Fin d, C i j * Real.sin (ω * w.2.ofLp j)) •
            PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) w.1 := by
      refine HasFDerivAt.fun_sum (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) fun i _ ↦ ?_
      have hi := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin d ↦ ℝ) w.1 i
      have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sin (ω * x.ofLp i))
          ((ω * Real.cos (ω * w.1.ofLp i)) •
            PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) w.1 := by
        have hs := (Real.hasDerivAt_sin (ω * w.1.ofLp i)).comp_hasFDerivAt w.1 (hi.const_mul ω)
        rw [smul_smul, mul_comm (Real.cos (ω * w.1.ofLp i)) ω] at hs
        exact hs
      have hfact : (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∑ j : Fin d, Real.sin (ω * x.ofLp i) * C i j * Real.sin (ω * w.2.ofLp j)) =
          fun x ↦ Real.sin (ω * x.ofLp i) * ∑ j : Fin d, C i j * Real.sin (ω * w.2.ofLp j) := by
        ext x
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfact]
      convert hsin.mul_const (∑ j : Fin d, C i j * Real.sin (ω * w.2.ofLp j)) using 1
      ext v
      simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
    have hf : HasFDerivAt (fun x ↦ highDimNonlinearF qx C α ω (x, w.2))
        ((1 / 2 : ℝ) •
            (∑ i : Fin d, (2 * qx i * w.1.ofLp i) •
              PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) +
          α •
            (∑ i : Fin d,
              (ω * Real.cos (ω * w.1.ofLp i) * ∑ j : Fin d, C i j * Real.sin (ω * w.2.ofLp j)) •
                PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i))
        w.1 :=
      (hsum1.const_mul (1 / 2 : ℝ)).add (hsum2.const_mul α)
    rw [hf.fderiv]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, add_apply, smul_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, PiLp.proj_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL :
        1 / 2 * (2 * qx i * w.1.ofLp i * u.ofLp i) +
          α * ((∑ j : Fin d, ω * Real.cos (ω * w.1.ofLp i) *
            (C i j * Real.sin (ω * w.2.ofLp j))) * u.ofLp i) =
        u.ofLp i * (qx i * w.1.ofLp i) +
          ∑ j : Fin d, u.ofLp i * (α * ω * Real.cos (ω * w.1.ofLp i) *
            (C i j * Real.sin (ω * w.2.ofLp j))) :=
      congrArg₂ (· + ·) (by ring)
        (((congrArg (α * ·) (Finset.sum_mul _ _ _)).trans (Finset.mul_sum _ _ _)).trans
          (Finset.sum_congr rfl fun j _ ↦ by ring))
    have hR :
        u.ofLp i * (qx i * w.1.ofLp i +
          ∑ j : Fin d, α * ω * Real.cos (ω * w.1.ofLp i) *
            (C i j * Real.sin (ω * w.2.ofLp j))) =
        u.ofLp i * (qx i * w.1.ofLp i) +
          ∑ j : Fin d, u.ofLp i * (α * ω * Real.cos (ω * w.1.ofLp i) *
            (C i j * Real.sin (ω * w.2.ofLp j))) :=
      (mul_add _ _ _).trans (congrArg (_ + ·) (Finset.mul_sum _ _ _))
    exact hL.trans hR.symm
  · rw [gameGradient_snd]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_partialGradY_eq]
    have hsum1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, qy j * (y.ofLp j) ^ 2)
        (∑ j : Fin d, (2 * qy j * w.2.ofLp j) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j) w.2 := by
      refine HasFDerivAt.fun_sum (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) fun j _ ↦ ?_
      have hj := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin d ↦ ℝ) w.2 j
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp j) ^ 2)
          ((2 * w.2.ofLp j) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j) w.2 := by
        convert (hj.pow 2) using 1
        ext u
        simp only [smul_apply, PiLp.proj_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      convert hsq.const_mul (qy j) using 1
      ext u
      simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
    have hsum2 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          ∑ j : Fin d, ∑ i : Fin d, Real.sin (ω * y.ofLp j) * D j i * Real.sin (ω * w.1.ofLp i))
        (∑ j : Fin d,
          (ω * Real.cos (ω * w.2.ofLp j) * ∑ i : Fin d, D j i * Real.sin (ω * w.1.ofLp i)) •
            PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j) w.2 := by
      refine HasFDerivAt.fun_sum (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) fun j _ ↦ ?_
      have hj := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin d ↦ ℝ) w.2 j
      have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (ω * y.ofLp j))
          ((ω * Real.cos (ω * w.2.ofLp j)) •
            PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j) w.2 := by
        have hs := (Real.hasDerivAt_sin (ω * w.2.ofLp j)).comp_hasFDerivAt w.2 (hj.const_mul ω)
        rw [smul_smul, mul_comm (Real.cos (ω * w.2.ofLp j)) ω] at hs
        exact hs
      have hfact : (fun y : EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, Real.sin (ω * y.ofLp j) * D j i * Real.sin (ω * w.1.ofLp i)) =
          fun y ↦ Real.sin (ω * y.ofLp j) * ∑ i : Fin d, D j i * Real.sin (ω * w.1.ofLp i) := by
        ext y
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfact]
      convert hsin.mul_const (∑ i : Fin d, D j i * Real.sin (ω * w.1.ofLp i)) using 1
      ext u
      simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
    have hg : HasFDerivAt (fun y ↦ highDimNonlinearG qy D β ω (w.1, y))
        ((1 / 2 : ℝ) •
            (∑ j : Fin d, (2 * qy j * w.2.ofLp j) •
              PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j) +
          β •
            (∑ j : Fin d,
              (ω * Real.cos (ω * w.2.ofLp j) * ∑ i : Fin d, D j i * Real.sin (ω * w.1.ofLp i)) •
                PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j))
        w.2 :=
      (hsum1.const_mul (1 / 2 : ℝ)).add (hsum2.const_mul β)
    rw [hg.fderiv]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, add_apply, smul_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, PiLp.proj_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hL :
        1 / 2 * (2 * qy j * w.2.ofLp j * v.ofLp j) +
          β * ((∑ i : Fin d, ω * Real.cos (ω * w.2.ofLp j) *
            (D j i * Real.sin (ω * w.1.ofLp i))) * v.ofLp j) =
        v.ofLp j * (qy j * w.2.ofLp j) +
          ∑ i : Fin d, v.ofLp j * (β * ω * Real.cos (ω * w.2.ofLp j) *
            (D j i * Real.sin (ω * w.1.ofLp i))) :=
      congrArg₂ (· + ·) (by ring)
        (((congrArg (β * ·) (Finset.sum_mul _ _ _)).trans (Finset.mul_sum _ _ _)).trans
          (Finset.sum_congr rfl fun i _ ↦ by ring))
    have hR :
        v.ofLp j * (qy j * w.2.ofLp j +
          ∑ i : Fin d, β * ω * Real.cos (ω * w.2.ofLp j) *
            (D j i * Real.sin (ω * w.1.ofLp i))) =
        v.ofLp j * (qy j * w.2.ofLp j) +
          ∑ i : Fin d, v.ofLp j * (β * ω * Real.cos (ω * w.2.ofLp j) *
            (D j i * Real.sin (ω * w.1.ofLp i))) :=
      (mul_add _ _ _).trans (congrArg (_ + ·) (Finset.mul_sum _ _ _))
    exact hL.trans hR.symm

/-- **Game gradient at `(0, 0)` (`main.tex:3086-3092`)**: `F(0, 0) = 0`. -/
theorem highDimNonlinear_gameGradient_zero {d : ℕ} (qx qy : Fin d → ℝ)
    (C D : Matrix (Fin d) (Fin d) ℝ) (α β ω : ℝ) :
    gameGradient (highDimNonlinearF qx C α ω) (highDimNonlinearG qy D β ω) 0 = 0 := by
  rw [highDimNonlinear_gameGradient]
  refine Prod.ext ?_ ?_ <;> ext i <;> simp

/-- Smoothness (`C^∞`) of the Section 6.2 game gradient `F`. -/
theorem highDimNonlinear_gameGradient_contDiff {d : ℕ} (qx qy : Fin d → ℝ)
    (C D : Matrix (Fin d) (Fin d) ℝ) (α β ω : ℝ) :
    ContDiff ℝ ⊤
      (gameGradient (highDimNonlinearF qx C α ω) (highDimNonlinearG qy D β ω)) := by
  rw [funext (highDimNonlinear_gameGradient qx qy C D α β ω)]
  have hx : ∀ i : Fin d, ContDiff ℝ ⊤
      (fun w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ w.1.ofLp i) := fun i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i :
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff).comp contDiff_fst
  have hy : ∀ j : Fin d, ContDiff ℝ ⊤
      (fun w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ w.2.ofLp j) := fun j ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j :
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff).comp contDiff_snd
  let toEuc : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (fun i ↦ qx i * w.1.ofLp i +
        α * ω * Real.cos (ω * w.1.ofLp i) * ∑ j : Fin d, C i j * Real.sin (ω * w.2.ofLp j))) := by
    refine toEuc.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    exact (contDiff_const.mul (hx i)).add
      (((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul (hx i))))).mul
        (ContDiff.sum fun j _ ↦
          contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (hy j)))))
  have h2 : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (fun j ↦ qy j * w.2.ofLp j +
        β * ω * Real.cos (ω * w.2.ofLp j) * ∑ i : Fin d, D j i * Real.sin (ω * w.1.ofLp i))) := by
    refine toEuc.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
    exact (contDiff_const.mul (hy j)).add
      (((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul (hy j))))).mul
        (ContDiff.sum fun i _ ↦
          contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (hx i)))))
  exact h1.prodMk h2

/-- **Block game Hessian at every point `(x, y)` (`main.tex:3097-3145`)**: exact formulas for the
four blocks `H_{xx}`, `H_{xy}`, `H_{yx}`, and `H_{yy}`. -/
theorem highDimNonlinear_gameHessian {d : ℕ} (qx qy : Fin d → ℝ)
    (C D : Matrix (Fin d) (Fin d) ℝ) (α β ω : ℝ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    gameHessian (highDimNonlinearF qx C α ω) (highDimNonlinearG qy D β ω) w =
      Matrix.fromBlocks
        (Matrix.diagonal qx - (α * ω ^ 2) • Matrix.diagonal (fun i ↦
          Real.sin (ω * w.1.ofLp i) * ∑ j : Fin d, C i j * Real.sin (ω * w.2.ofLp j)))
        ((α * ω ^ 2) • Matrix.of fun i j ↦
          Real.cos (ω * w.1.ofLp i) * C i j * Real.cos (ω * w.2.ofLp j))
        ((β * ω ^ 2) • Matrix.of fun j i ↦
          Real.cos (ω * w.2.ofLp j) * D j i * Real.cos (ω * w.1.ofLp i))
        (Matrix.diagonal qy - (β * ω ^ 2) • Matrix.diagonal (fun j ↦
          Real.sin (ω * w.2.ofLp j) * ∑ i : Fin d, D j i * Real.sin (ω * w.1.ofLp i))) := by
  let F := gameGradient (highDimNonlinearF qx C α ω) (highDimNonlinearG qy D β ω)
  have hF_diff : DifferentiableAt ℝ F w :=
    (highDimNonlinear_gameGradient_contDiff qx qy C D α β ω).contDiffAt.differentiableAt
      (by simp)
  have hx : ∀ i : Fin d, HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u.1.ofLp i)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) w :=
    fun i ↦ (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin d ↦ ℝ) w.1 i).comp w
      hasFDerivAt_fst
  have hy : ∀ j : Fin d, HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u.2.ofLp j)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) w :=
    fun j ↦ (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin d ↦ ℝ) w.2 j).comp w
      hasFDerivAt_snd
  have hfst_comp : ∀ (i : Fin d) (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      (fderiv ℝ F w v).1.ofLp i = fderiv ℝ (fun u ↦ (F u).1.ofLp i) w v := by
    intro i v
    have hcomp : HasFDerivAt
        ((fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) ∘
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1) ∘ F)
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).comp
          (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))).comp
          (fderiv ℝ F w)) w :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin d ↦ ℝ)
        (F w).1 i).comp w (hasFDerivAt_fst.comp w hF_diff.hasFDerivAt)
    have hcomp' : HasFDerivAt (fun u ↦ (F u).1.ofLp i)
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).comp
          (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))).comp
          (fderiv ℝ F w)) w := hcomp
    rw [hcomp'.fderiv]
    rfl
  have hsnd_comp : ∀ (j : Fin d) (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      (fderiv ℝ F w v).2.ofLp j = fderiv ℝ (fun u ↦ (F u).2.ofLp j) w v := by
    intro j v
    have hcomp : HasFDerivAt
        ((fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp j) ∘
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2) ∘ F)
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))).comp
          (fderiv ℝ F w)) w :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin d ↦ ℝ)
        (F w).2 j).comp w (hasFDerivAt_snd.comp w hF_diff.hasFDerivAt)
    have hcomp' : HasFDerivAt (fun u ↦ (F u).2.ofLp j)
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))).comp
          (fderiv ℝ F w)) w := hcomp
    rw [hcomp'.fderiv]
    rfl
  have hF1 : ∀ i : Fin d, (fun u ↦ (F u).1.ofLp i) = fun u ↦
      qx i * u.1.ofLp i +
        α * ω * Real.cos (ω * u.1.ofLp i) * ∑ j : Fin d, C i j * Real.sin (ω * u.2.ofLp j) :=
    fun i ↦ funext fun u ↦ by simp [F, highDimNonlinear_gameGradient]
  have hF2 : ∀ j : Fin d, (fun u ↦ (F u).2.ofLp j) = fun u ↦
      qy j * u.2.ofLp j +
        β * ω * Real.cos (ω * u.2.ofLp j) * ∑ i : Fin d, D j i * Real.sin (ω * u.1.ofLp i) :=
    fun j ↦ funext fun u ↦ by simp [F, highDimNonlinear_gameGradient]
  ext p q
  cases p with
  | inl i =>
    have hcos := (Real.hasDerivAt_cos (ω * w.1.ofLp i)).comp_hasFDerivAt w ((hx i).const_mul ω)
    have hsum : HasFDerivAt (fun u ↦ ∑ j : Fin d, C i j * Real.sin (ω * u.2.ofLp j))
        (∑ j : Fin d, (C i j * (ω * Real.cos (ω * w.2.ofLp j))) •
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))) w := by
      refine HasFDerivAt.fun_sum (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (F := ℝ) fun j _ ↦ ?_
      have hs := ((Real.hasDerivAt_sin (ω * w.2.ofLp j)).comp_hasFDerivAt w
        ((hy j).const_mul ω)).const_mul (C i j)
      rw [smul_smul, smul_smul,
        show C i j * Real.cos (ω * w.2.ofLp j) * ω =
          C i j * (ω * Real.cos (ω * w.2.ofLp j)) by ring] at hs
      exact hs
    let hdF1_raw := ((hx i).const_mul (qx i)).fun_add ((hcos.const_mul (α * ω)).fun_mul hsum)
    have hF1_eq : (fun u ↦ (F u).1.ofLp i) =
        fun u ↦ qx i * u.1.ofLp i +
          (α * ω * (Real.cos ∘ fun y ↦ ω * y.1.ofLp i) u) *
            ∑ j : Fin d, C i j * Real.sin (ω * u.2.ofLp j) := by
      ext u
      exact congrFun (hF1 i) u
    cases q with
    | inl k =>
      simp only [gameHessian_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      change (fderiv ℝ F w (EuclideanSpace.single k 1, 0)).1.ofLp i = _
      rw [hfst_comp, hF1_eq, hdF1_raw.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply,
        EuclideanSpace.single, PiLp.single_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul,
        FunLike.coe_sum, Finset.sum_apply, Function.comp_apply, mul_zero,
        Finset.sum_const_zero]
      by_cases hik : i = k
      · subst hik; simp; ring
      · simp [hik]
    | inr k =>
      simp only [gameHessian_apply, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      change (fderiv ℝ F w (0, EuclideanSpace.single k 1)).1.ofLp i = _
      rw [hfst_comp, hF1_eq, hdF1_raw.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply,
        EuclideanSpace.single, PiLp.single_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul,
        FunLike.coe_sum, Finset.sum_apply, Function.comp_apply, mul_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk])
        (fun hk ↦ False.elim (hk (Finset.mem_univ _)))]
      simp only [↓reduceIte, mul_one]
      ring
  | inr j =>
    have hcos := (Real.hasDerivAt_cos (ω * w.2.ofLp j)).comp_hasFDerivAt w ((hy j).const_mul ω)
    have hsum : HasFDerivAt (fun u ↦ ∑ i : Fin d, D j i * Real.sin (ω * u.1.ofLp i))
        (∑ i : Fin d, (D j i * (ω * Real.cos (ω * w.1.ofLp i))) •
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))) w := by
      refine HasFDerivAt.fun_sum (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (F := ℝ) fun i _ ↦ ?_
      have hs := ((Real.hasDerivAt_sin (ω * w.1.ofLp i)).comp_hasFDerivAt w
        ((hx i).const_mul ω)).const_mul (D j i)
      rw [smul_smul, smul_smul,
        show D j i * Real.cos (ω * w.1.ofLp i) * ω =
          D j i * (ω * Real.cos (ω * w.1.ofLp i)) by ring] at hs
      exact hs
    let hdF2_raw := ((hy j).const_mul (qy j)).fun_add ((hcos.const_mul (β * ω)).fun_mul hsum)
    have hF2_eq : (fun u ↦ (F u).2.ofLp j) =
        fun u ↦ qy j * u.2.ofLp j +
          (β * ω * (Real.cos ∘ fun y ↦ ω * y.2.ofLp j) u) *
            ∑ i : Fin d, D j i * Real.sin (ω * u.1.ofLp i) := by
      ext u
      exact congrFun (hF2 j) u
    cases q with
    | inl k =>
      simp only [gameHessian_apply, Sum.elim_inl, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      change (fderiv ℝ F w (EuclideanSpace.single k 1, 0)).2.ofLp j = _
      rw [hsnd_comp, hF2_eq, hdF2_raw.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply,
        EuclideanSpace.single, PiLp.single_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul,
        FunLike.coe_sum, Finset.sum_apply, Function.comp_apply, mul_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk])
        (fun hk ↦ False.elim (hk (Finset.mem_univ _)))]
      simp only [↓reduceIte, mul_one]
      ring
    | inr k =>
      simp only [gameHessian_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      change (fderiv ℝ F w (0, EuclideanSpace.single k 1)).2.ofLp j = _
      rw [hsnd_comp, hF2_eq, hdF2_raw.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply,
        EuclideanSpace.single, PiLp.single_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul,
        FunLike.coe_sum, Finset.sum_apply, Function.comp_apply, mul_zero,
        Finset.sum_const_zero]
      by_cases hjk : j = k
      · subst hjk; simp; ring
      · simp [hjk]

/-- Game Hessian at `(0, 0)` (`main.tex:3168-3178`):
`H_F(0, 0) = [[diag(q_x), (α ω²) C], [(β ω²) D, diag(q_y)]]`. -/
theorem highDimNonlinear_gameHessian_zero {d : ℕ} (qx qy : Fin d → ℝ)
    (C D : Matrix (Fin d) (Fin d) ℝ) (α β ω : ℝ) :
    gameHessian (highDimNonlinearF qx C α ω) (highDimNonlinearG qy D β ω) 0 =
      Matrix.fromBlocks (Matrix.diagonal qx) ((α * ω ^ 2) • C) ((β * ω ^ 2) • D)
        (Matrix.diagonal qy) := by
  rw [highDimNonlinear_gameHessian]
  ext p q
  cases p <;> cases q <;> simp

/-- **Sharp quadratic-form coercivity lower bound (`main.tex:3193-3218`)**: when
`q_x(i), q_y(i) ≥ 1`, `‖C‖₂ ≤ 1`, `‖D‖₂ ≤ 1`, and `γ = 0.7`, the symmetric block matrix
`S_* = [[diag(q_x), (γ/2)(C + Dᵀ)], [(γ/2)(Cᵀ + D), diag(q_y)]]` satisfies
`⟨z, S_* z⟩ ≥ 0.3 ‖z‖²` for every `z ∈ ℝ^{2d}`. -/
theorem highDimNonlinear_symm_quadForm_lower_bound {d : ℕ}
    {qx qy : Fin d → ℝ} (hqx : ∀ i, 1 ≤ qx i) (hqy : ∀ i, 1 ≤ qy i)
    {C D : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.spectralNorm ≤ 1) (hD : D.spectralNorm ≤ 1)
    (z : Fin d ⊕ Fin d → ℝ) :
    (0.3 : ℝ) * (∑ k : Fin d ⊕ Fin d, (z k) ^ 2) ≤
      dotProduct z
        ((Matrix.fromBlocks
            (Matrix.diagonal qx) (((0.7 : ℝ) / 2) • (C + Dᵀ))
            (((0.7 : ℝ) / 2) • (Cᵀ + D)) (Matrix.diagonal qy)).mulVec z) := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ z (Sum.inl i))
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ z (Sum.inr j))
  have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin d, (z (Sum.inl i)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u]
  have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin d, (z (Sum.inr j)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v]
  have hqx_lb : ‖u‖ ^ 2 ≤ ∑ i : Fin d, z (Sum.inl i) * (qx i * z (Sum.inl i)) := by
    rw [hu_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := hqx i
    nlinarith [sq_nonneg (z (Sum.inl i))]
  have hqy_lb : ‖v‖ ^ 2 ≤ ∑ j : Fin d, z (Sum.inr j) * (qy j * z (Sum.inr j)) := by
    rw [hv_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := hqy j
    nlinarith [sq_nonneg (z (Sum.inr j))]
  have hcross_eq :
      ∑ i : Fin d, z (Sum.inl i) *
        ∑ j : Fin d, (((0.7 : ℝ) / 2) * (C i j + D j i)) * z (Sum.inr j) +
      ∑ j : Fin d, z (Sum.inr j) *
        ∑ i : Fin d, (((0.7 : ℝ) / 2) * (C i j + D j i)) * z (Sum.inl i) =
      (0.7 : ℝ) * ⟪u, (C + Dᵀ).toEuclideanLin v⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nl_toEuclideanLin_apply,
      Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.transpose_apply, u, v]
    have hswap :
        ∑ j : Fin d, z (Sum.inr j) *
          ∑ i : Fin d, (((0.7 : ℝ) / 2) * (C i j + D j i)) * z (Sum.inl i) =
        ∑ i : Fin d, z (Sum.inl i) *
          ∑ j : Fin d, (((0.7 : ℝ) / 2) * (C i j + D j i)) * z (Sum.inr j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap, ← two_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hCD_norm : (C + Dᵀ).spectralNorm ≤ 2 := by
    calc (C + Dᵀ).spectralNorm ≤ C.spectralNorm + Dᵀ.spectralNorm := Matrix.spectralNorm_add_le C Dᵀ
      _ = C.spectralNorm + D.spectralNorm := by rw [Matrix.spectralNorm_transpose]
      _ ≤ 1 + 1 := add_le_add hC hD
      _ = 2 := by norm_num
  have hinner_bd : |⟪u, (C + Dᵀ).toEuclideanLin v⟫_ℝ| ≤ 2 * (‖u‖ * ‖v‖) := by
    calc |⟪u, (C + Dᵀ).toEuclideanLin v⟫_ℝ|
        ≤ ‖u‖ * ‖(C + Dᵀ).toEuclideanLin v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * ((C + Dᵀ).spectralNorm * ‖v‖) := by
          gcongr
          exact Matrix.norm_toEuclideanLin_le_spectralNorm _ _
      _ ≤ ‖u‖ * (2 * ‖v‖) := by gcongr
      _ = 2 * (‖u‖ * ‖v‖) := by ring
  have hquad_exp :
      dotProduct z
        ((Matrix.fromBlocks
            (Matrix.diagonal qx) (((0.7 : ℝ) / 2) • (C + Dᵀ))
            (((0.7 : ℝ) / 2) • (Cᵀ + D)) (Matrix.diagonal qy)).mulVec z) =
      (∑ i : Fin d, z (Sum.inl i) * (qx i * z (Sum.inl i))) +
      (∑ j : Fin d, z (Sum.inr j) * (qy j * z (Sum.inr j))) +
      (0.7 : ℝ) * ⟪u, (C + Dᵀ).toEuclideanLin v⟫_ℝ := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← hcross_eq]
    refine Eq.trans (congrArg₂ (· + ·)
      ((Finset.sum_congr rfl fun x _ ↦ mul_add (z (Sum.inl x)) _ _).trans
        Finset.sum_add_distrib)
      ((Finset.sum_congr rfl fun x _ ↦ mul_add (z (Sum.inr x)) _ _).trans
        Finset.sum_add_distrib)) ?_
    ring
  rw [hquad_exp, Fintype.sum_sum_type, ← hu_sq, ← hv_sq]
  have habs_lo := (abs_le.mp hinner_bd).1
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma highDimNonlinearF_differentiableAt_fst {d : ℕ} (qx : Fin d → ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (α ω : ℝ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun x ↦ highDimNonlinearF qx C α ω (x, w.2)) w.1 := by
  have hx : ∀ i : Fin d,
      Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) := fun i ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i :
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiable
  have h1 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ∑ i : Fin d, qx i * (x.ofLp i) ^ 2) :=
    (Differentiable.fun_sum fun i _ ↦ ((hx i).fun_pow 2).const_mul (qx i)).const_mul (1 / 2 : ℝ)
  have h2 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦
      α * ∑ i : Fin d, ∑ j : Fin d,
        Real.sin (ω * x.ofLp i) * C i j * Real.sin (ω * w.2.ofLp j)) :=
    (Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
      (((Real.differentiable_sin.comp ((hx i).const_mul ω)).mul_const (C i j)).mul_const
        (Real.sin (ω * w.2.ofLp j)))).const_mul α
  exact (h1.fun_add h2) w.1

private lemma highDimNonlinearG_differentiableAt_snd {d : ℕ} (qy : Fin d → ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (β ω : ℝ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y ↦ highDimNonlinearG qy D β ω (w.1, y)) w.2 := by
  have hy : ∀ j : Fin d,
      Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp j) := fun j ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j :
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiable
  have h1 : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ∑ j : Fin d, qy j * (y.ofLp j) ^ 2) :=
    (Differentiable.fun_sum fun j _ ↦ ((hy j).fun_pow 2).const_mul (qy j)).const_mul (1 / 2 : ℝ)
  have h2 : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
      β * ∑ j : Fin d, ∑ i : Fin d,
        Real.sin (ω * y.ofLp j) * D j i * Real.sin (ω * w.1.ofLp i)) :=
    (Differentiable.fun_sum fun j _ ↦ Differentiable.fun_sum fun i _ ↦
      (((Real.differentiable_sin.comp ((hy j).const_mul ω)).mul_const (D j i)).mul_const
        (Real.sin (ω * w.1.ofLp i)))).const_mul β
  exact (h1.fun_add h2) w.2

/-- **Certification of `(0, 0)` as an isolated stable Nash equilibrium (`main.tex:3147-3246`)**:
with `α = β = 0.04375`, `ω = 4` (so `γ = α ω² = 0.7`), `q_x(i), q_y(i) ≥ 1`, and
`‖C‖₂, ‖D‖₂ ≤ 1`:
1. `H_F(0, 0) = [[diag(q_x), 0.7 C], [0.7 D, diag(q_y)]]`,
2. `S_F(0, 0)` is positive definite,
3. `H_F(0, 0)` is invertible (`IsUnit`),
4. `(0, 0)` is a two-player Nash equilibrium on `ℝ^d × ℝ^d`,
5. `(0, 0)` is a stable Nash equilibrium (`IsStableNashEquilibrium`), and
6. `(0, 0)` is an isolated local two-player Nash equilibrium. -/
theorem highDimNonlinear_zero_isolatedLocalNE_and_SNE {d : ℕ}
    {qx qy : Fin d → ℝ} (hqx : ∀ i, 1 ≤ qx i) (hqy : ∀ i, 1 ≤ qy i)
    {C D : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.spectralNorm ≤ 1) (hD : D.spectralNorm ≤ 1) :
    let f := highDimNonlinearF qx C (0.04375 : ℝ) (4 : ℝ)
    let g := highDimNonlinearG qy D (0.04375 : ℝ) (4 : ℝ)
    gameHessian f g 0 =
        Matrix.fromBlocks (Matrix.diagonal qx) ((0.7 : ℝ) • C) ((0.7 : ℝ) • D)
          (Matrix.diagonal qy) ∧
      (gameHessianSymm f g 0).PosDef ∧
      IsUnit (gameHessian f g 0) ∧
      IsTwoPlayerNashEquilibriumOn Set.univ Set.univ f g 0 ∧
      IsStableNashEquilibrium Set.univ Set.univ f g 0 ∧
      IsIsolatedLocalTwoPlayerNashEquilibrium Set.univ Set.univ f g 0 := by
  intro f g
  have hγ : (0.04375 : ℝ) * (4 : ℝ) ^ 2 = (0.7 : ℝ) := by norm_num
  have hH_eq : gameHessian f g 0 =
      Matrix.fromBlocks (Matrix.diagonal qx) ((0.7 : ℝ) • C) ((0.7 : ℝ) • D)
        (Matrix.diagonal qy) := by
    rw [highDimNonlinear_gameHessian_zero, hγ]
  have hS_eq : gameHessianSymm f g 0 =
      Matrix.fromBlocks (Matrix.diagonal qx) (((0.7 : ℝ) / 2) • (C + Dᵀ))
        (((0.7 : ℝ) / 2) • (Cᵀ + D)) (Matrix.diagonal qy) := by
    ext p q
    cases p with
    | inl i =>
      cases q with
      | inl k =>
        simp only [gameHessianSymm_apply, hH_eq, Matrix.fromBlocks_apply₁₁,
          Matrix.diagonal_apply]
        by_cases hik : i = k
        · subst hik; simp; ring
        · simp [hik, Ne.symm hik]
      | inr k =>
        simp only [gameHessianSymm_apply, hH_eq, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.add_apply,
          Matrix.transpose_apply, smul_eq_mul]
        ring
    | inr j =>
      cases q with
      | inl k =>
        simp only [gameHessianSymm_apply, hH_eq, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.add_apply,
          Matrix.transpose_apply, smul_eq_mul]
        ring
      | inr k =>
        simp only [gameHessianSymm_apply, hH_eq, Matrix.fromBlocks_apply₂₂,
          Matrix.diagonal_apply]
        by_cases hjk : j = k
        · subst hjk; simp; ring
        · simp [hjk, Ne.symm hjk]
  have hS_lb : ∀ z : Fin d ⊕ Fin d → ℝ,
      (0.3 : ℝ) * (∑ k : Fin d ⊕ Fin d, (z k) ^ 2) ≤
        dotProduct z ((gameHessianSymm f g 0).mulVec z) := by
    intro z
    rw [hS_eq]
    exact highDimNonlinear_symm_quadForm_lower_bound hqx hqy hC hD z
  have hS_pd : (gameHessianSymm f g 0).PosDef := by
    have hHerm : (gameHessianSymm f g 0).IsHermitian := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        gameHessianSymm_transpose f g 0
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun z hz ↦ ?_⟩
    have hne : ∃ k : Fin d ⊕ Fin d, z k ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    obtain ⟨k, hk⟩ := hne
    have hsum_pos : 0 < ∑ i : Fin d ⊕ Fin d, (z i) ^ 2 := by
      calc (0 : ℝ) < (z k) ^ 2 := sq_pos_iff.mpr hk
        _ ≤ ∑ i : Fin d ⊕ Fin d, (z i) ^ 2 :=
            Finset.single_le_sum (fun i _ ↦ sq_nonneg (z i)) (Finset.mem_univ k)
    have hlb := hS_lb z
    simp only [star_trivial]
    linarith
  have hH_pos : ∀ z : Fin d ⊕ Fin d → ℝ, z ≠ 0 →
      0 < dotProduct z ((gameHessian f g 0).mulVec z) := by
    intro z hz
    rw [quadForm_gameHessian_eq_symm]
    simpa only [star_trivial] using hS_pd.dotProduct_mulVec_pos hz
  have hinv : IsUnit (gameHessian f g 0) :=
    isUnit_of_dotProduct_mulVec_pos hH_pos
  have hne : IsTwoPlayerNashEquilibriumOn Set.univ Set.univ f g 0 := by
    refine ⟨Set.mem_univ _, Set.mem_univ _, fun x _ ↦ ?_, fun y _ ↦ ?_⟩
    · have hf0 : f 0 = 0 := by simp [f, highDimNonlinearF]
      have hfx : 0 ≤ f (x, 0) := by
        simp only [f, highDimNonlinearF, WithLp.ofLp_zero, Pi.zero_apply, mul_zero,
          Real.sin_zero, Finset.sum_const_zero, add_zero]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (by linarith [hqx i]) (sq_nonneg _))
      change f 0 ≤ f (x, 0)
      linarith
    · have hg0 : g 0 = 0 := by simp [g, highDimNonlinearG]
      have hgy : 0 ≤ g (0, y) := by
        simp only [g, highDimNonlinearG, WithLp.ofLp_zero, Pi.zero_apply, mul_zero,
          Real.sin_zero, Finset.sum_const_zero, add_zero]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (by linarith [hqy j]) (sq_nonneg _))
      change g 0 ≤ g (0, y)
      linarith
  have hsne : IsStableNashEquilibrium Set.univ Set.univ f g 0 := by
    refine ⟨hne, hinv, fun z ↦ ?_⟩
    rw [quadForm_gameHessian_eq_symm]
    have h0 : 0 ≤ (0.3 : ℝ) * ∑ k : Fin d ⊕ Fin d, (z k) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ sq_nonneg (z k))
    linarith [hS_lb z]
  have hloc : IsLocalTwoPlayerNashEquilibrium Set.univ Set.univ f g 0 :=
    ⟨Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, by simpa using hne⟩
  have hiso : IsIsolatedLocalTwoPlayerNashEquilibrium Set.univ Set.univ f g 0 :=
    isIsolatedLocalTwoPlayerNashEquilibrium_of_isUnit_gameHessian hloc (by simp)
      ((highDimNonlinear_gameGradient_contDiff qx qy C D
        (0.04375 : ℝ) (0.04375 : ℝ) (4 : ℝ)).of_le le_top).contDiffAt
      hinv
      (Filter.Eventually.of_forall fun w ↦
        highDimNonlinearF_differentiableAt_fst qx C (0.04375 : ℝ) (4 : ℝ) w)
      (Filter.Eventually.of_forall fun w ↦
        highDimNonlinearG_differentiableAt_snd qy D (0.04375 : ℝ) (4 : ℝ) w)
  exact ⟨hH_eq, hS_pd, hinv, hne, hsne, hiso⟩

end HighDimNonlinearExample

end Papers.arxiv_2510_25716
