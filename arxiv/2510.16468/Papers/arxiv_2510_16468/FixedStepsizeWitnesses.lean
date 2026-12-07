module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin,
   "Frank-Wolfe Algorithms for (L0, L1)-smooth functions", arXiv:2510.16468 (v5),
   https://arxiv.org/abs/2510.16468, DOI: https://doi.org/10.23952/jnva.10.2026.3.05. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2510_16468.FixedStepsize
public import Papers.arxiv_2510_16468.StronglyConvexSet

import Papers.arxiv_2510_16468.Smoothness
import Papers.arxiv_2510_16468.LinearConvergence
import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2510_16468.SmoothnessExamples
import TauCeti.Analysis.Calculus.Gradient

/-!
# 2D Witnesses and `min`-Rate Counterexamples for Fixed-Stepsize $(L_0, L_1)$-Frank–Wolfe

Explicit 2D `min`-rate counterexamples (confirming the necessity of `max {1 / 2, ...}` as in
Theorems 1–2 and Table 1 of `FW_L0,L1.tex`, `arXiv:2510.16468v5`) and joint intended-domain
witnesses for the regime-split linear convergence theorems of the fixed-parameter
$(L_0, L_1)$-Frank–Wolfe algorithm from A. A. Vyguzov and F. S. Stonyakin,
*Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions* (`arXiv:2510.16468v5`).

## Main declarations

- **Counterexamples confirming `min {1 / 2, ...}` contraction rates fail**:
  `Papers.arxiv_2510_16468.exists_not_min_rate_of_isStronglyConvexSet`,
  `Papers.arxiv_2510_16468.exists_not_min_rate_of_isPolyakLojasiewicz`.
- **Joint 2D intended-domain non-vacuity witnesses**:
  `Papers.arxiv_2510_16468.exists_theorem1_logistic_ball_witness`,
  `Papers.arxiv_2510_16468.exists_theorem2_pl_ball_witness`.

## Source correspondence

Read against `FW_L0,L1.tex` (`arXiv:2510.16468v5`), which states Theorems 1–2 and Table 1 with
`max {1 / 2, ...}`:

- Section 3.1, Theorem 1 (`FW_L0,L1.tex`, lines 331–340) and Section 2, Table 1
  (`FW_L0,L1.tex`, lines 120–163):
  `Papers.arxiv_2510_16468.exists_not_min_rate_of_isStronglyConvexSet` (confirms `min` fails at
  `k = 0` on `EuclideanSpace ℝ (Fin 2)`),
  `Papers.arxiv_2510_16468.exists_theorem1_logistic_ball_witness`.
- Section 3.2, Theorem 2 (`FW_L0,L1.tex`, lines 444–454) and Section 2, Table 1
  (`FW_L0,L1.tex`, lines 120–163):
  `Papers.arxiv_2510_16468.exists_not_min_rate_of_isPolyakLojasiewicz` (confirms `min` fails at
  `k = 0` on `EuclideanSpace ℝ (Fin 2)`),
  `Papers.arxiv_2510_16468.exists_theorem2_pl_ball_witness`.
-/

public section

namespace Papers.arxiv_2510_16468

open Optimization Filter Metric Set
open scoped Gradient InnerProductSpace RealInnerProductSpace

/-! ### Counterexamples to `min` rates and joint 2D intended-domain witnesses -/

section Witnesses

private lemma norm_single_zero_fin2 :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))]

private lemma inner_single_zero_self :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_single_zero_fin2, one_pow]

private lemma gradient_half_norm_sq_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (y : E) : gradient (fun z : E ↦ ‖z‖ ^ 2 / 2) y = y := by
  rw [show (fun z : E ↦ ‖z‖ ^ 2 / 2) = fun z ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0 by ext z; ring,
    TauCeti.gradient_mul_norm_sq_add 1 0 y, one_smul]

private lemma isLocalL0L1Smooth_half_norm_sq_one :
    IsLocalL0L1Smooth 1 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) :=
  IsLocalL0L1Smooth.of_hasLipschitzGrad
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2))) zero_le_one

private lemma isL0L1Smooth_half_norm_sq_one :
    IsL0L1Smooth 1 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) := by
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) =
    fun z ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 by ext z; ring]
  exact isL0L1Smooth_half_mul_norm_sq zero_le_one zero_le_one

private lemma isPolyakLojasiewicz_half_norm_sq :
    TauCeti.IsPolyakLojasiewicz 1 ((fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) 0)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2)
      (gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2)) := by
  refine ⟨one_pos, fun y ↦ ⟨by simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div]; positivity, ?_⟩⟩
  rw [gradient_half_norm_sq_eq]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_zero]; linarith

private lemma diam_closedBall_two :
    ∀ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      ∀ b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, ‖a - b‖ ≤ 4 := fun a ha b hb ↦
  (norm_sub_le a b).trans (by linarith [(by simpa using ha : ‖a‖ ≤ 2),
    (by simpa using hb : ‖b‖ ≤ 2)])

private lemma convexOn_half_norm_sq_closedBall_two :
    ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) (fun z ↦ ‖z‖ ^ 2 / 2) :=
  (isL0L1Smooth_half_norm_sq_one.convexOn).subset (subset_univ _) (convex_closedBall 0 2)

private lemma ball_one_subset_closedBall_two :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Metric.closedBall 0 2 :=
  Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))

private lemma min_half_of_lt_half {a : ℝ} (ha : a < 1 / 2) : min (1 / 2) (1 - a) = 1 / 2 :=
  min_eq_left (by linarith)

private lemma gradCount_one_of_le {E : Type*} [Norm E] {L₀ L₁ : ℝ} {g : ℕ → E}
    (h : L₀ ≤ L₁ * ‖g 0‖) : largeGradCount L₀ L₁ g 1 = 1 ∧ smallGradCount L₀ L₁ g 1 = 0 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, largeGradCount_succ_of_le h, largeGradCount_zero,
    smallGradCount_succ_of_le h, smallGradCount_zero]; exact ⟨rfl, rfl⟩

/-- **Counterexample to the literal `min` rate on strongly convex sets.** On
`EuclideanSpace ℝ (Fin 2)` with `Q = Metric.closedBall 0 1` and `lam = 1 / 8`, there exist a
smooth convex `(L₀, L₁)`-smooth function `f` with `‖gradient f y‖ > c > 0` on `Q` and an
`IsL0L1FWTraj` for which the literal `min` contraction bound fails strictly at `k = 0`. -/
theorem exists_not_min_rate_of_isStronglyConvexSet :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (L₀ L₁ c : ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (x s : ℕ → EuclideanSpace ℝ (Fin 2)),
      (let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
      let lam : ℝ := 1 / 8
      0 < L₀ ∧ 0 < L₁ ∧ 0 < c ∧ Convex ℝ Q ∧ IsCompact Q ∧
        IsStronglyConvexSet Q lam ∧ ConvexOn ℝ Q f ∧
        IsLocalL0L1Smooth L₀ L₁ f ∧ IsL0L1Smooth L₀ L₁ f ∧
        xStar ∈ Q ∧ IsMinOn f Q xStar ∧ (∀ y ∈ Q, c < ‖gradient f y‖) ∧
        IsL0L1FWTraj Q f L₀ L₁ x s ∧
        (f (x 0) - f xStar) *
          (min (1 / 2) (1 - lam / (2 * Real.exp 1 * L₁))) ^
            largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) 1 *
          (min (1 / 2) (1 - lam * c / (2 * Real.exp 1 * L₀))) ^
            smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) 1 <
        f (x 1) - f xStar) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_fin2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪e₀, y⟫_ℝ
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let L₀ : ℝ := 10; let L₁ : ℝ := 10; let lam : ℝ := 1 / 8; let c : ℝ := 1 / 2
  let xStar : EuclideanSpace ℝ (Fin 2) := -e₀
  let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e₀
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ Nat.recOn k 0 fun _ xk ↦ l0l1FWStep f L₀ L₁ xk (-e₀)
  have hgrad : ∀ y, gradient f y = e₀ := fun y ↦ (hasGradientAt_iff_hasFDerivAt.2
    ((innerSL ℝ e₀).hasFDerivAt.congr_fderiv (by ext v; simp))).gradient
  have hconv_univ : ConvexOn ℝ univ f := ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
    simp only [f, smul_eq_mul, inner_add_right, inner_smul_right]; ring_nf; rfl⟩
  have hxStar : xStar ∈ Q := by simp [Q, xStar, he₀]
  have hmin : IsMinOn f Q xStar := fun z hz ↦ by
    have hcs : |⟪e₀, z⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm e₀ z).trans (by rw [he₀, one_mul]; simpa [Q] using hz)
    have hval : f xStar = -1 := by simp [f, xStar, inner_neg_right, he₀]
    simpa [f, hval] using (abs_le.1 hcs).1
  have htraj : IsL0L1FWTraj Q f L₀ L₁ x s :=
    isL0L1FWTraj_iff.2 ⟨Metric.mem_closedBall_self zero_le_one, fun k ↦
      ⟨hxStar, fun z hz ↦ by simpa [hgrad (x k), f] using hmin hz, rfl⟩⟩
  refine ⟨f, L₀, L₁, c, xStar, x, s, by norm_num, by norm_num, by norm_num, convex_closedBall 0 1,
    isCompact_closedBall 0 1,
    by simpa [lam, Q] using isStronglyConvexSet_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_pos,
    hconv_univ.subset (subset_univ Q) (convex_closedBall 0 1),
    IsLocalL0L1Smooth.of_lipschitz_grad (by norm_num) (by norm_num) (innerSL ℝ e₀).differentiable
      (fun u v ↦ by simp only [hgrad, sub_self, norm_zero]; positivity),
    isL0L1Smooth_of_lipschitz_grad hconv_univ (innerSL ℝ e₀).differentiable
      (fun u v ↦ by simp only [hgrad, sub_self, norm_zero]; positivity) (by norm_num),
    hxStar, hmin, fun y _ ↦ by rw [hgrad y, he₀]; norm_num [c], htraj, ?_⟩
  obtain ⟨hlcnt, hscnt⟩ := gradCount_one_of_le (L₀ := L₀) (L₁ := L₁)
    (g := fun i ↦ gradient f (x i)) (by rw [hgrad (x 0), he₀]; norm_num [L₀, L₁])
  have hexp_gt2 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hα0 : l0l1FWStepSize f L₀ L₁ (x 0) (s 0) = (20 * Real.exp 1)⁻¹ := by
    rw [l0l1FWStepSize_def, show x 0 = 0 from rfl, show s 0 = -e₀ from rfl, hgrad 0, sub_zero,
      inner_neg_right, inner_single_zero_self, norm_neg, he₀,
      show -(-1) / ((L₀ + L₁ * 1) * 1 ^ 2 * Real.exp 1) = (20 * Real.exp 1)⁻¹ by
        simp [L₀, L₁]; ring, min_eq_right (inv_le_one_of_one_le₀ (by linarith))]
  have hx1_val : f (x 1) = -(20 * Real.exp 1)⁻¹ := by
    rw [show x 1 = x (0 + 1) from rfl, htraj.step_eq 0, l0l1FWStep_def, hα0,
      show x 0 = 0 from rfl, zero_add, show s 0 - 0 = -e₀ by simp [s]]
    simp [f, inner_smul_right, inner_neg_right, he₀]
  have hx0_val : f (x 0) = 0 := by rw [show x 0 = 0 from rfl]; simp [f]
  have hxStar_val : f xStar = -1 := by simp [f, xStar, inner_neg_right, he₀]
  have hmin_eq : min (1 / 2) (1 - lam / (2 * Real.exp 1 * L₁)) = 1 / 2 :=
    min_half_of_lt_half ((div_lt_iff₀ (by positivity)).2 (by norm_num [lam, L₁]; linarith))
  rw [hlcnt, hscnt, pow_one, pow_zero, mul_one, hmin_eq, hx1_val, hx0_val, hxStar_val]
  linarith [(inv_lt_iff_one_lt_mul₀ (by positivity)).2
    (by linarith : 1 < (1 / 40 : ℝ) * (20 * Real.exp 1))]

/-- **Counterexample to the literal `min` rate under the Polyak–Łojasiewicz condition.** On
`EuclideanSpace ℝ (Fin 2)` with `Q = Metric.closedBall 0 2`, `xStar = 0`, `r = 1`, `D = 4`,
`f x = ‖x‖ ^ 2 / 2` (`mu = 1`), and `L₀ = L₁ = 100`, there exists an `IsL0L1FWTraj` for which the
literal `min` contraction bound fails strictly at `k = 0`. -/
theorem exists_not_min_rate_of_isPolyakLojasiewicz :
    ∃ x s : ℕ → EuclideanSpace ℝ (Fin 2),
      (let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
      let xStar : EuclideanSpace ℝ (Fin 2) := 0
      let r : ℝ := 1; let D : ℝ := 4; let mu : ℝ := 1; let L₀ : ℝ := 100; let L₁ : ℝ := 100
      0 < L₀ ∧ 0 < L₁ ∧ 0 < r ∧ 0 < D ∧ Convex ℝ Q ∧ IsCompact Q ∧
        ConvexOn ℝ Q f ∧ IsLocalL0L1Smooth L₀ L₁ f ∧ IsL0L1Smooth L₀ L₁ f ∧
        TauCeti.IsPolyakLojasiewicz mu (f xStar) f (gradient f) ∧
        Metric.ball xStar r ⊆ Q ∧ (∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D) ∧
        IsL0L1FWTraj Q f L₀ L₁ x s ∧
        (f (x 0) - f xStar) *
          (min (1 / 2) (1 - r / (4 * Real.exp 1 * L₁ * D ^ 2))) ^
            largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) 1 *
          (min (1 / 2) (1 - r ^ 2 * mu / (2 * Real.exp 1 * L₀ * D ^ 2))) ^
            smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) 1 <
        f (x 1) - f xStar) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_fin2
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let r : ℝ := 1; let D : ℝ := 4; let mu : ℝ := 1; let L₀ : ℝ := 100; let L₁ : ℝ := 100
  let x₀ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀
  have hx₀ : x₀ ∈ Q := by simp [Q, x₀, norm_smul, he₀]
  obtain ⟨x, s, hx0_eq, htraj⟩ :=
    exists_isL0L1FWTraj_of_isCompact (isCompact_closedBall 0 2) f L₀ L₁ hx₀
  have hgrad := gradient_half_norm_sq_eq (EuclideanSpace ℝ (Fin 2))
  refine ⟨x, s, by norm_num, by norm_num, by norm_num, by norm_num, convex_closedBall 0 2,
    isCompact_closedBall 0 2, convexOn_half_norm_sq_closedBall_two,
    isLocalL0L1Smooth_half_norm_sq_one.mono (by norm_num) (by norm_num),
    isL0L1Smooth_half_norm_sq_one.mono (by norm_num) (by norm_num),
    isPolyakLojasiewicz_half_norm_sq, ball_one_subset_closedBall_two, diam_closedBall_two, htraj,
    ?_⟩
  have hx0_norm : ‖x 0‖ = 2 := by rw [hx0_eq]; simp [x₀, norm_smul, he₀]
  have hs0_eq : s 0 = (-2 : ℝ) • e₀ := by
    have hlmo0 := htraj.lmo 0 ((-2 : ℝ) • e₀) (by simp [norm_smul, he₀])
    rw [hgrad (x 0), hx0_eq] at hlmo0
    have hinner : ⟪x₀, s 0⟫_ℝ ≤ -4 := hlmo0.trans_eq (by rw [show x₀ = (2 : ℝ) • e₀ from rfl,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_single_zero_self]; norm_num)
    have h1 : ‖s 0‖ ≤ 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using htraj.s_mem 0
    have hs0_norm : ‖s 0‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (s 0)]
    have hx0_sq : ‖x₀‖ ^ 2 = 4 := by
      rw [show x₀ = (2 : ℝ) • e₀ from rfl, norm_smul, he₀]; norm_num
    have hsq : ‖s 0 + x₀‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq_real, real_inner_comm x₀ (s 0)]; linarith
    have hzero : s 0 + x₀ = 0 := norm_eq_zero.1 (le_antisymm
      ((sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))) ▸ le_rfl) (norm_nonneg _))
    rw [eq_neg_of_add_eq_zero_left hzero]; simp [x₀]
  obtain ⟨hlcnt, hscnt⟩ := gradCount_one_of_le (L₀ := L₀) (L₁ := L₁)
    (g := fun i ↦ gradient f (x i)) (by rw [hgrad (x 0), hx0_norm]; norm_num [L₀, L₁])
  have hexp_gt2 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hd0 : s 0 - x 0 = (-4 : ℝ) • e₀ := by rw [hs0_eq, hx0_eq]; simp only [x₀]; module
  have hα0 : l0l1FWStepSize f L₀ L₁ (x 0) (s 0) = (600 * Real.exp 1)⁻¹ := by
    rw [l0l1FWStepSize_def, hgrad (x 0), hx0_norm, hd0, hx0_eq, show -⟪x₀, (-4 : ℝ) • e₀⟫_ℝ = 8 by
      rw [show x₀ = (2 : ℝ) • e₀ from rfl, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, inner_single_zero_self]; norm_num,
      show ‖(-4 : ℝ) • e₀‖ = 4 by simp [norm_smul, he₀],
      show 8 / ((L₀ + L₁ * 2) * 4 ^ 2 * Real.exp 1) = (600 * Real.exp 1)⁻¹ by
        simp [L₀, L₁]; ring, min_eq_right (inv_le_one_of_one_le₀ (by linarith))]
  have hx1_val : f (x 1) = (2 - 4 * (600 * Real.exp 1)⁻¹) ^ 2 / 2 := by
    rw [htraj.step_eq 0, l0l1FWStep_def, hα0, hd0, hx0_eq, show x₀ + (600 * Real.exp 1)⁻¹ •
      (-4 : ℝ) • e₀ = (2 - 4 * (600 * Real.exp 1)⁻¹) • e₀ by simp only [x₀]; module]
    simp only [f, norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs]
  have hmin_eq : min (1 / 2) (1 - r / (4 * Real.exp 1 * L₁ * D ^ 2)) = 1 / 2 :=
    min_half_of_lt_half ((div_lt_iff₀ (by positivity)).2 (by norm_num [r, L₁, D]; linarith))
  change (f (x 0) - f xStar) * (min (1 / 2) (1 - r / (4 * Real.exp 1 * L₁ * D ^ 2))) ^
      largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) 1 *
    (min (1 / 2) (1 - r ^ 2 * mu / (2 * Real.exp 1 * L₀ * D ^ 2))) ^
      smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) 1 < f (x 1) - f xStar
  rw [hlcnt, hscnt, pow_one, pow_zero, mul_one, hmin_eq, hx1_val, show f (x 0) = 2 by
    simp [f, hx0_norm]; norm_num, show f xStar = 0 by simp [f, xStar]]
  have hinv_lt : (600 * Real.exp 1)⁻¹ < (1 / 1200 : ℝ) :=
    (inv_lt_iff_one_lt_mul₀ (by positivity)).2 (by linarith)
  have hinv_pos : 0 < (600 * Real.exp 1)⁻¹ := by positivity
  nlinarith

/-- **Joint 2D intended-domain witness for strongly convex set convergence.** On
`EuclideanSpace ℝ (Fin 2)` with `Q = Metric.closedBall 0 1`, the non-quadratic logistic loss
`f x = Real.log (1 + Real.exp (-⟪e₀, x⟫_ℝ))` jointly satisfies every hypothesis of the strongly
convex set convergence theorem with `f xStar < f (x 0)` and obeys the repaired `max` rate for
all `k : ℕ`. -/
theorem exists_theorem1_logistic_ball_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (L₀ L₁ lam c : ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (x s : ℕ → EuclideanSpace ℝ (Fin 2)),
      (let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
      0 < L₀ ∧ 0 < L₁ ∧ 0 < c ∧ Convex ℝ Q ∧ IsCompact Q ∧
        IsStronglyConvexSet Q lam ∧ ConvexOn ℝ Q f ∧
        IsLocalL0L1Smooth L₀ L₁ f ∧ IsL0L1Smooth L₀ L₁ f ∧
        xStar ∈ Q ∧ IsMinOn f Q xStar ∧ (∀ y ∈ Q, c ≤ ‖gradient f y‖) ∧
        IsL0L1FWTraj Q f L₀ L₁ x s ∧ f xStar < f (x 0) ∧
        ∀ k : ℕ, f (x (k + 1)) - f xStar ≤
          (f (x 0) - f xStar) *
            (max (1 / 2) (1 - lam / (2 * Real.exp 1 * L₁))) ^
              largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) *
            (max (1 / 2) (1 - lam * c / (2 * Real.exp 1 * L₀))) ^
              smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_fin2
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.log (1 + Real.exp (-⟪e₀, y⟫_ℝ))
  let L₀ : ℝ := 1; let L₁ : ℝ := 2; let lam : ℝ := 1 / 8; let c : ℝ := 1 / 4
  let xStar : EuclideanSpace ℝ (Fin 2) := e₀
  obtain ⟨x, s, hx0_eq, htraj⟩ := exists_isL0L1FWTraj_of_isCompact (isCompact_closedBall 0 1)
    f L₀ L₁ (Metric.mem_closedBall_self zero_le_one)
  have hQ_conv : Convex ℝ Q := convex_closedBall 0 1
  have hQ_sc : IsStronglyConvexSet Q lam := by
    simpa [lam, Q] using isStronglyConvexSet_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_pos
  have hconv_Q : ConvexOn ℝ Q f := (convexOn_logisticLoss e₀).subset (subset_univ Q) hQ_conv
  have hl0l1 : IsL0L1Smooth L₀ L₁ f :=
    (isL0L1Smooth_logisticLoss e₀).mono (by norm_num [L₀]) (by simp [he₀, L₁])
  have hxStar : xStar ∈ Q := by simp [Q, xStar, he₀]
  have hmin : IsMinOn f Q xStar := fun z hz ↦ by
    have hinner : ⟪e₀, z⟫_ℝ ≤ 1 :=
      (real_inner_le_norm e₀ z).trans (by rw [he₀, one_mul]; simpa [Q] using hz)
    have hstar : ⟪e₀, xStar⟫_ℝ = 1 := by simp [xStar, he₀]
    exact Real.log_le_log (by positivity)
      (by linarith [Real.exp_le_exp.2 (by linarith : -⟪e₀, xStar⟫_ℝ ≤ -⟪e₀, z⟫_ℝ)])
  have hgrad_f : ∀ y : EuclideanSpace ℝ (Fin 2),
      gradient f y = (-(1 + Real.exp ⟪e₀, y⟫_ℝ)⁻¹) • e₀ := fun y ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-⟪e₀, y⟫_ℝ)) ⟪e₀, y⟫_ℝ := by
      simpa using ((Real.hasDerivAt_exp (-⟪e₀, y⟫_ℝ)).comp _ (hasDerivAt_neg _)).const_add 1
    have h1 := (hd.log (add_pos zero_lt_one (Real.exp_pos _)).ne').congr_deriv
      (by rw [Real.exp_neg]; field_simp [(Real.exp_pos ⟪e₀, y⟫_ℝ).ne']; ring :
        (-Real.exp (-⟪e₀, y⟫_ℝ)) / (1 + Real.exp (-⟪e₀, y⟫_ℝ)) = -(1 + Real.exp ⟪e₀, y⟫_ℝ)⁻¹)
    have h2 : HasFDerivAt f ((-(1 + Real.exp ⟪e₀, y⟫_ℝ)⁻¹) • innerSL ℝ e₀) y := by
      simpa [f, Function.comp_def] using h1.comp_hasFDerivAt y (innerSL ℝ e₀).hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.2 (h2.congr_fderiv (by ext v; simp))).gradient
  have hgrad_lb : ∀ y ∈ Q, c ≤ ‖gradient f y‖ := fun y hy ↦ by
    have hinner : ⟪e₀, y⟫_ℝ ≤ 1 :=
      (real_inner_le_norm e₀ y).trans (by rw [he₀, one_mul]; simpa [Q] using hy)
    have hexp_le : 1 + Real.exp ⟪e₀, y⟫_ℝ ≤ 4 := by
      linarith [Real.exp_le_exp.2 hinner, Real.exp_one_lt_d9]
    rw [hgrad_f y, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.2 (add_pos zero_lt_one (Real.exp_pos _))), he₀, mul_one,
      show c = (4 : ℝ)⁻¹ by norm_num [c]]
    exact inv_anti₀ (by positivity) hexp_le
  have hstrict : f xStar < f (x 0) := by
    rw [hx0_eq]; refine Real.log_lt_log (by positivity) ?_
    have hexp := Real.exp_lt_exp.2 (by simp [xStar, he₀] :
      -⟪e₀, xStar⟫_ℝ < -⟪e₀, (0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
    linarith
  refine ⟨f, L₀, L₁, lam, c, xStar, x, s, by norm_num, by norm_num, by norm_num, hQ_conv,
    isCompact_closedBall 0 1, hQ_sc, hconv_Q, (isLocalL0L1Smooth_logisticLoss e₀).mono
      (by norm_num [L₀]) (by rw [he₀, mul_one]; linarith [Real.exp_one_lt_d9]),
    hl0l1, hxStar, hmin, hgrad_lb, htraj, hstrict, fun k ↦
      htraj.linear_rate_of_isStronglyConvexSet_of_isL0L1Smooth hl0l1 (by norm_num) (by norm_num)
        hQ_sc hQ_conv hxStar hmin (by norm_num [c])
        (fun j ↦ hgrad_lb (x j) (htraj.mem hQ_conv (by norm_num) (by norm_num) j)) k⟩

/-- **Joint 2D intended-domain witness for Polyak–Łojasiewicz convergence.** On
`EuclideanSpace ℝ (Fin 2)` with `Q = Metric.closedBall 0 2`, `r = 1`, and `xStar = 0`, all
hypotheses of the Polyak–Łojasiewicz convergence theorem hold jointly with `f xStar < f (x 0)` and
obey the repaired `max` rate for all `k : ℕ`. -/
theorem exists_theorem2_pl_ball_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (L₀ L₁ mu D : ℝ)
      (x s : ℕ → EuclideanSpace ℝ (Fin 2)),
      (let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
      let xStar : EuclideanSpace ℝ (Fin 2) := 0
      let r : ℝ := 1
      0 < L₀ ∧ 0 < L₁ ∧ 0 < r ∧ 0 < D ∧ Convex ℝ Q ∧ IsCompact Q ∧
        ConvexOn ℝ Q f ∧ IsLocalL0L1Smooth L₀ L₁ f ∧ IsL0L1Smooth L₀ L₁ f ∧
        TauCeti.IsPolyakLojasiewicz mu (f xStar) f (gradient f) ∧
        Metric.ball xStar r ⊆ Q ∧ (∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D) ∧
        IsL0L1FWTraj Q f L₀ L₁ x s ∧ f xStar < f (x 0) ∧
        ∀ k : ℕ, f (x (k + 1)) - f xStar ≤
          (f (x 0) - f xStar) *
            (max (1 / 2) (1 - r / (4 * Real.exp 1 * L₁ * D ^ 2))) ^
              largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) *
            (max (1 / 2) (1 - r ^ 2 * mu / (2 * Real.exp 1 * L₀ * D ^ 2))) ^
              smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_fin2
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let r : ℝ := 1; let D : ℝ := 4; let mu : ℝ := 1; let L₀ : ℝ := 1; let L₁ : ℝ := 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀
  have hx₀ : x₀ ∈ Q := by simp [Q, x₀, norm_smul, he₀]
  obtain ⟨x, s, hx0_eq, htraj⟩ :=
    exists_isL0L1FWTraj_of_isCompact (isCompact_closedBall 0 2) f L₀ L₁ hx₀
  have hstrict : f xStar < f (x 0) := by
    rw [hx0_eq]; simp only [f, xStar, x₀, norm_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀]; norm_num
  refine ⟨f, L₀, L₁, mu, D, x, s, by norm_num, by norm_num, by norm_num, by norm_num,
    convex_closedBall 0 2, isCompact_closedBall 0 2, convexOn_half_norm_sq_closedBall_two,
    isLocalL0L1Smooth_half_norm_sq_one, isL0L1Smooth_half_norm_sq_one,
    isPolyakLojasiewicz_half_norm_sq, ball_one_subset_closedBall_two, diam_closedBall_two, htraj,
    hstrict, fun k ↦ htraj.linear_rate_of_isPolyakLojasiewicz_of_isL0L1Smooth
      isL0L1Smooth_half_norm_sq_one (by norm_num) (by norm_num) isPolyakLojasiewicz_half_norm_sq
      (by norm_num) ball_one_subset_closedBall_two (by norm_num) diam_closedBall_two
      (convex_closedBall 0 2) k⟩

end Witnesses

end Papers.arxiv_2510_16468

end
