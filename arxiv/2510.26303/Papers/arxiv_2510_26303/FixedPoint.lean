module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beomhan Baek, Minhak Song, Chulhee Yun,
   "Implicit Bias of Per-sample Adam on Separable Data: Departure from the Full-batch Regime",
   arXiv:2510.26303 (v3), https://arxiv.org/abs/2510.26303. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2510_26303.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Sequences
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Fixed-Point Characterization of `P_Adam(c)` and Case Studies

Primal-dual existence and uniqueness, Karush–Kuhn–Tucker optimality, continuity of the primal and
dual solution maps, Brouwer fixed-point existence, fixed-point iteration, and analytical examples
for the parametric Mahalanobis quadratic program $P_{\mathrm{Adam}}(\mathbf{c})$ of
`arXiv:2510.26303v3`, proved completely under standard Lean axioms.

## Main declarations

- **Primal existence & uniqueness**: `mahalanobisDiag_pos`, `adamProgram_obj_hasGradientAt`,
  `adamProgram_ineqCon_hasGradientAt`, `adamProgram_obj_contDiff`, `adamProgram_ineqCon_contDiff`,
  `existsUnique_mem_adamPrimalSet`, `adamPrimal`, `adamPrimal_mem`, `eq_adamPrimal_of_mem`,
  `adamPrimal_ne_zero`.
- **Dual existence, uniqueness & KKT**: `adamProgram_hasLICQ_of_hasAdamLICQ`,
  `adamProgram_isKKTPoint_iff`, `mem_adamPrimalSet_of_isKKTPoint`,
  `isKKTPoint_iff_mem_adamPrimalSet_and_dual`, `existsUnique_mem_adamDualSet`, `adamDual`,
  `adamFixedPointMap`, `adamDual_nonneg`, `adamDual_sum_pos`, `adamDual_ne_zero`,
  `adamFixedPointMap_mem_probSimplex`, `adamDual_stationarity`, `adamDual_compl_slackness`.
- **Fixed-point theorem (parts (a)–(c))**: `thm_fixed_pt_part_a`, `thm_fixed_pt_part_b`,
  `thm_fixed_pt_part_c`.
- **Fixed-point iteration**: `fixedPointIter`, `fixedPointPrimalIter`,
  `fixedPointIter_mem_probSimplex`.
- **Examples**: `example_sr_mahalanobisDiag_const`, `example_sr_adamPrimal_eq_l2SVM`,
  `shiftedDiagData`, `shiftedDiagSol`, `basisZero`, `shiftedDiagData_isLinearlySeparable`,
  `shiftedDiagData_hasNonzeroCoords`, `example_shiftedDiag_lInf_min`,
  `example_shiftedDiag_lInf_unique`, `example_shiftedDiag_fixed_point`,
  `shiftedDiagData_hasAdamLICQ_of_strictDiagDom`.

## Source correspondence

Anchored to `arXiv:2510.26303v3` (`0_main_iclr2026.tex`, `1_appendix.tex`):
- Section 4 (`0_main_iclr2026.tex:336-359`) & Appendix F (`1_appendix.tex:748-799`):
  Theorem 2 (`thm:fixed_pt`) uniqueness and parts (a)–(c).
- Section 4 (`0_main_iclr2026.tex:366-381`): Algorithm 3 (`alg:fixed_point`).
- Section 4 (`0_main_iclr2026.tex:387-393`): Example 1 (Revisiting SR data).
- Section 4 (`0_main_iclr2026.tex:408-415`) & Appendix F (`1_appendix.tex:811-835`):
  Example 3 (`ex:coor_aligned`, Shifted-diagonal data).

## Formalization Notes

Sentence 1 of Theorem 2 (`0_main_iclr2026.tex:352`) omits Assumption 2 (`HasNonzeroCoords x`),
which is required for positive definiteness of $M(\mathbf{c})$ and primal uniqueness; all primal
uniqueness results below state `HasNonzeroCoords x` explicitly (see
`Papers/arxiv_2510_26303/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2510_26303

open Filter Topology
open scoped InnerProductSpace Gradient

/-! ### 1. Mahalanobis Positivity, Calculus, and Primal Uniqueness -/

private theorem sum_smul_euclidean_apply {ι : Type*} [Fintype ι] {d : ℕ} (a : ι → ℝ)
    (v : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ i : ι, a i • v i) k = ∑ i : ι, a i * v i k := by
  change (WithLp.ofLp (∑ i : ι, a i • v i)) k = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ rfl

/-- Every diagonal Mahalanobis weight is nonnegative. -/
theorem mahalanobisDiag_nonneg {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (k : Fin d) :
    0 ≤ mahalanobisDiag x c k := by
  rw [mahalanobisDiag_def]; exact Real.sqrt_nonneg _

/-- Under nonzero data coordinates, every diagonal Mahalanobis weight is strictly positive on
the probability simplex. -/
theorem mahalanobisDiag_pos {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hnz : HasNonzeroCoords x) {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ Convex.probSimplex (Fin N)) (k : Fin d) :
    0 < mahalanobisDiag x c k := by
  rw [mahalanobisDiag_def, Real.sqrt_pos]
  rw [Convex.mem_probSimplex_iff] at hc
  have hex : ∃ j : Fin N, 0 < c j := by
    by_contra h; push Not at h
    have hsum : ∑ j : Fin N, c j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (h j) (hc.1 j)
    linarith [hc.2]
  obtain ⟨j₀, hj₀⟩ := hex
  have hterm : 0 < (c j₀) ^ 2 * (x j₀ k) ^ 2 :=
    mul_pos (sq_pos_of_pos hj₀) (sq_pos_of_ne_zero ((hasNonzeroCoords_iff x).mp hnz j₀ k))
  have hle : (c j₀) ^ 2 * (x j₀ k) ^ 2 ≤ ∑ j : Fin N, (c j) ^ 2 * (x j k) ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin N ↦ (c j) ^ 2 * (x j k) ^ 2)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j₀)
  linarith

private theorem exists_pos_le_mahalanobisDiag {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) :
    ∃ m : ℝ, 0 < m ∧ ∀ c ∈ Convex.probSimplex (Fin N), ∀ k : Fin d,
      m ≤ mahalanobisDiag x c k := by
  by_cases hd : d = 0
  · subst hd; exact ⟨1, zero_lt_one, fun _ _ k ↦ Fin.elim0 k⟩
  · have : NeZero d := ⟨hd⟩
    have hne : (Finset.univ : Finset (Fin N × Fin d)).Nonempty := Finset.univ_nonempty
    let b : ℝ := Finset.univ.inf' hne (fun p : Fin N × Fin d ↦ |x p.1 p.2|)
    have hb : 0 < b :=
      (Finset.lt_inf'_iff hne).2 fun p _ ↦ abs_pos.mpr ((hasNonzeroCoords_iff x).mp hnz p.1 p.2)
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    refine ⟨(N : ℝ)⁻¹ * b, mul_pos (inv_pos.mpr hN) hb, fun c hc k ↦ ?_⟩
    rw [Convex.mem_probSimplex_iff] at hc
    have hex : ∃ j : Fin N, (N : ℝ)⁻¹ ≤ c j := by
      by_contra h; push Not at h
      have hlt : ∑ j : Fin N, c j < ∑ _j : Fin N, (N : ℝ)⁻¹ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ h j
      have hsum : ∑ _j : Fin N, (N : ℝ)⁻¹ = (1 : ℝ) := by simp [mul_inv_cancel₀ hN.ne']
      linarith [hc.2]
    obtain ⟨j₀, hj₀⟩ := hex
    have hprod : (N : ℝ)⁻¹ * b ≤ c j₀ * |x j₀ k| :=
      mul_le_mul hj₀ (Finset.inf'_le (fun p : Fin N × Fin d ↦ |x p.1 p.2|)
        (Finset.mem_univ (j₀, k))) hb.le (hc.1 j₀)
    have hsqrt : c j₀ * |x j₀ k| = Real.sqrt ((c j₀) ^ 2 * (x j₀ k) ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hc.1 j₀), Real.sqrt_sq_eq_abs]
    have hle : (c j₀) ^ 2 * (x j₀ k) ^ 2 ≤ ∑ j : Fin N, (c j) ^ 2 * (x j k) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin N ↦ (c j) ^ 2 * (x j k) ^ 2)
        (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j₀)
    rw [mahalanobisDiag_def]
    exact hprod.trans (hsqrt ▸ Real.sqrt_le_sqrt hle)

/-- Feasibility of `adamProgram x c` is equivalent to margin at least `1` on every sample. -/
theorem adamProgram_isFeasible_iff {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin d)) :
    (adamProgram x c).IsFeasible w ↔ ∀ i : Fin N, 1 ≤ ⟪w, x i⟫_ℝ := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  refine ⟨fun h i ↦ by have hi := h.2 i; rw [adamProgram_ineqCon] at hi; linarith,
    fun h ↦ ⟨fun e ↦ Empty.elim e, fun i ↦ by rw [adamProgram_ineqCon]; linarith [h i]⟩⟩

/-- The active inequality constraint set of `adamProgram x c` coincides with `supportSet x w`. -/
theorem adamProgram_activeSet_eq_supportSet {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin d)) :
    (adamProgram x c).activeSet w = supportSet x w := by
  ext i
  rw [Optimization.NonlinearProgram.mem_activeSet_iff, mem_supportSet_iff, adamProgram_ineqCon,
    sub_eq_zero]

/-- Continuity of `c ↦ mahalanobisDiag x c k`. -/
theorem continuous_mahalanobisDiag {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    Continuous (fun c : EuclideanSpace ℝ (Fin N) ↦ mahalanobisDiag x c k) := by
  have hfun : (fun c : EuclideanSpace ℝ (Fin N) ↦ mahalanobisDiag x c k) =
      fun c ↦ Real.sqrt (∑ j : Fin N, (c j) ^ 2 * (x j k) ^ 2) :=
    funext fun c ↦ mahalanobisDiag_def x c k
  rw [hfun]
  exact (continuous_finsetSum _ fun j _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).pow 2).mul continuous_const).sqrt

/-- Exact gradient of the parametric Mahalanobis quadratic objective. -/
theorem adamProgram_obj_hasGradientAt {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (adamProgram x c).obj
      (WithLp.toLp 2 (fun k ↦ mahalanobisDiag x c k * w k)) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ k : Fin d, HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin d) ↦ mahalanobisDiag x c k * (u k) ^ 2)
      ((mahalanobisDiag x c k * (2 * w k)) • EuclideanSpace.proj (𝕜 := ℝ) k) w := fun k ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w k) (w k) := by
      simpa using hasDerivAt_pow 2 (w k)
    have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ (u k) ^ 2)
        ((2 * w k) • EuclideanSpace.proj (𝕜 := ℝ) k) w := by
      have hc := hpow.comp_hasFDerivAt w (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
      exact hc
    simpa [smul_smul] using hsq.const_mul (mahalanobisDiag x c k)
  have hsum := (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k).const_mul (1 / 2 : ℝ)
  have hfun : (adamProgram x c).obj = fun u : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ∑ k : Fin d, mahalanobisDiag x c k * (u k) ^ 2 :=
    funext fun u ↦ by rw [adamProgram_obj, mahalanobisNormSq_def]
  have hder : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (fun k ↦ mahalanobisDiag x c k * w k)) =
      (1 / 2 : ℝ) • ∑ k : Fin d,
        (mahalanobisDiag x c k * (2 * w k)) • EuclideanSpace.proj (𝕜 := ℝ) k := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, inner_eq_sum]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (mahalanobisDiag x c k * w k) * v k =
      1 / 2 * (mahalanobisDiag x c k * (2 * w k) * v k)
    ring
  rw [hfun, hder]; exact hsum

/-- Gradient value of the parametric Mahalanobis objective. -/
theorem adamProgram_obj_gradient {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin d)) :
    ∇ (adamProgram x c).obj w = WithLp.toLp 2 (fun k ↦ mahalanobisDiag x c k * w k) :=
  (adamProgram_obj_hasGradientAt x c w).gradient

/-- Continuous differentiability (`C^1`) of the parametric Mahalanobis objective. -/
theorem adamProgram_obj_contDiff {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) : ContDiff ℝ 1 (adamProgram x c).obj := by
  have hfun : (adamProgram x c).obj = fun u : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ∑ k : Fin d, mahalanobisDiag x c k * (u k) ^ 2 :=
    funext fun u ↦ by rw [adamProgram_obj, mahalanobisNormSq_def]
  rw [hfun]
  exact contDiff_const.mul (ContDiff.sum fun k _ ↦
    contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).pow 2))

/-- Exact gradient of each affine inequality constraint of `adamProgram x c`. -/
theorem adamProgram_ineqCon_hasGradientAt {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt ((adamProgram x c).ineqCon i) (x i) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (adamProgram x c).ineqCon i = fun u ↦ innerSL ℝ (x i) u - 1 :=
    funext fun u ↦ by rw [adamProgram_ineqCon, innerSL_apply_apply, real_inner_comm]
  have hder : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (x i) = innerSL ℝ (x i) :=
    by ext u; simp [InnerProductSpace.toDual_apply_apply]
  rw [hfun, hder]
  exact (innerSL ℝ (x i)).hasFDerivAt.sub_const 1

/-- Gradient value of each affine inequality constraint of `adamProgram x c`. -/
theorem adamProgram_ineqCon_gradient {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    ∇ ((adamProgram x c).ineqCon i) w = x i :=
  (adamProgram_ineqCon_hasGradientAt x c i w).gradient

/-- Continuous differentiability (`C^1`) of each affine inequality constraint. -/
theorem adamProgram_ineqCon_contDiff {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (i : Fin N) : ContDiff ℝ 1 ((adamProgram x c).ineqCon i) := by
  have hfun : (adamProgram x c).ineqCon i = fun u ↦ innerSL ℝ (x i) u - 1 :=
    funext fun u ↦ by rw [adamProgram_ineqCon, innerSL_apply_apply, real_inner_comm]
  rw [hfun]; exact (innerSL ℝ (x i)).contDiff.sub contDiff_const

private theorem mahalanobisNormSq_midpoint {d : ℕ} (m : Fin d → ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNormSq m ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) +
        (1 / 4 : ℝ) * mahalanobisNormSq m (w₁ - w₂) =
      (1 / 2 : ℝ) * mahalanobisNormSq m w₁ + (1 / 2 : ℝ) * mahalanobisNormSq m w₂ := by
  simp only [mahalanobisNormSq_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem eq_zero_of_mahalanobisNormSq_le_zero {d : ℕ} {m : Fin d → ℝ}
    (hm : ∀ k, 0 < m k) {w : EuclideanSpace ℝ (Fin d)} (hw : mahalanobisNormSq m w ≤ 0) :
    w = 0 := by
  rw [mahalanobisNormSq_def] at hw
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin d)), 0 ≤ m k * (w k) ^ 2 :=
    fun k _ ↦ mul_nonneg (hm k).le (sq_nonneg _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hw (Finset.sum_nonneg hnn))
  ext k
  rcases mul_eq_zero.mp (hterm k (Finset.mem_univ k)) with hmk | hwk
  · exact absurd hmk (hm k).ne'
  · exact sq_eq_zero_iff.mp hwk

private theorem eq_of_mem_adamPrimalSet_of_pos {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin N)} (hm : ∀ k, 0 < mahalanobisDiag x c k)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (h₁ : w₁ ∈ adamPrimalSet x c)
    (h₂ : w₂ ∈ adamPrimalSet x c) : w₁ = w₂ := by
  rw [mem_adamPrimalSet_iff] at h₁ h₂
  have heq_obj : (adamProgram x c).obj w₁ = (adamProgram x c).obj w₂ :=
    le_antisymm (h₁.2 w₂ h₂.1) (h₂.2 w₁ h₁.1)
  let wmid : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂
  have hmid_feas : (adamProgram x c).IsFeasible wmid := by
    rw [adamProgram_isFeasible_iff] at h₁ h₂ ⊢
    intro i
    have hlin : ⟪wmid, x i⟫_ℝ = (1 / 2 : ℝ) * ⟪w₁, x i⟫_ℝ + (1 / 2 : ℝ) * ⟪w₂, x i⟫_ℝ := by
      simp [wmid, inner_add_left, real_inner_smul_left]
    linarith [h₁.1 i, h₂.1 i]
  have hmid_le := h₁.2 wmid hmid_feas
  rw [adamProgram_obj, adamProgram_obj] at heq_obj hmid_le
  have hdiff_le : mahalanobisNormSq (mahalanobisDiag x c) (w₁ - w₂) ≤ 0 := by
    linarith [mahalanobisNormSq_midpoint (mahalanobisDiag x c) w₁ w₂]
  exact sub_eq_zero.mp (eq_zero_of_mahalanobisNormSq_le_zero hm hdiff_le)

private theorem isClosed_adamProgram_feasibleSet {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin N)) :
    IsClosed (adamProgram x c).feasibleSet := by
  have heq : (adamProgram x c).feasibleSet =
      ⋂ i : Fin N, {w : EuclideanSpace ℝ (Fin d) | 1 ≤ ⟪w, x i⟫_ℝ} := by
    ext w
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, adamProgram_isFeasible_iff,
      Set.mem_iInter]
    rfl
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
  have hinner : (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, x i⟫_ℝ) = innerSL ℝ (x i) :=
    funext fun w ↦ by rw [innerSL_apply_apply, real_inner_comm]
  rw [hinner]; exact (innerSL ℝ (x i)).continuous

/-- Under linear separability and nonzero data coordinates, the parametric Mahalanobis quadratic
program admits a unique global primal minimizer at every point of the probability simplex. -/
theorem existsUnique_mem_adamPrimalSet {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ Convex.probSimplex (Fin N)) :
    ∃! w : EuclideanSpace ℝ (Fin d), w ∈ adamPrimalSet x c := by
  obtain ⟨w₀, hw₀⟩ := (isLinearlySeparable_iff x).mp hsep
  let γ : ℝ := minMargin x w₀
  have hγ : 0 < γ := by
    dsimp only [γ]; rw [minMargin_def, Finset.lt_inf'_iff]; exact fun i _ ↦ hw₀ i
  let u₀ : EuclideanSpace ℝ (Fin d) := γ⁻¹ • w₀
  have hu₀_feas : (adamProgram x c).IsFeasible u₀ := by
    rw [adamProgram_isFeasible_iff]
    intro i; rw [real_inner_smul_left]
    have hmul := mul_le_mul_of_nonneg_left (minMargin_le x w₀ i) (inv_nonneg.mpr hγ.le)
    rwa [inv_mul_cancel₀ hγ.ne'] at hmul
  obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_le_mahalanobisDiag hnz
  have hcoerc : ∀ w : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * m * ‖w‖ ^ 2 ≤ (adamProgram x c).obj w := fun w ↦ by
    rw [adamProgram_obj, mahalanobisNormSq_def, norm_sq_eq_sum, mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hm_le c hc k) (sq_nonneg _))
      (by norm_num)
  let R : ℝ := Real.sqrt (2 * (adamProgram x c).obj u₀ / m) + 1
  have hu₀_ball : u₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖u₀‖ ^ 2 ≤ 2 * (adamProgram x c).obj u₀ / m := by
      rw [le_div_iff₀ hm_pos]; linarith [hcoerc u₀]
    have hle : ‖u₀‖ ≤ Real.sqrt (2 * (adamProgram x c).obj u₀ / m) :=
      (Real.sqrt_sq (norm_nonneg u₀)).symm ▸ Real.sqrt_le_sqrt hsq
    linarith
  let K := (adamProgram x c).feasibleSet ∩ Metric.closedBall 0 R
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).inter_left
      (isClosed_adamProgram_feasibleSet x c)
  obtain ⟨w, hwK, hwmin⟩ := hK_compact.exists_isMinOn ⟨u₀, hu₀_feas, hu₀_ball⟩
    (adamProgram_obj_contDiff x c).continuous.continuousOn
  have hw_mem : w ∈ adamPrimalSet x c := by
    rw [mem_adamPrimalSet_iff]
    refine ⟨hwK.1, fun u hu ↦ ?_⟩
    by_cases hub : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hwmin ⟨hu, hub⟩
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hub
      have h0 : 0 ≤ 2 * (adamProgram x c).obj u₀ / m := by
        have hobj0 : 0 ≤ (adamProgram x c).obj u₀ :=
          le_trans (by positivity) (hcoerc u₀)
        exact div_nonneg (by linarith) hm_pos.le
      have hsqrt_nn : 0 ≤ Real.sqrt (2 * (adamProgram x c).obj u₀ / m) := Real.sqrt_nonneg _
      have hlt_sq : 2 * (adamProgram x c).obj u₀ / m < ‖u‖ ^ 2 := by
        calc 2 * (adamProgram x c).obj u₀ / m
            = (Real.sqrt (2 * (adamProgram x c).obj u₀ / m)) ^ 2 := (Real.sq_sqrt h0).symm
          _ < R ^ 2 := sq_lt_sq' (by dsimp [R]; linarith) (by dsimp [R]; linarith)
          _ < ‖u‖ ^ 2 := sq_lt_sq' (by dsimp [R]; linarith) hub
      have hu₀_lt : (adamProgram x c).obj u₀ < (adamProgram x c).obj u := by
        linarith [(div_lt_iff₀ hm_pos).mp hlt_sq, hcoerc u]
      exact (hwmin ⟨hu₀_feas, hu₀_ball⟩).trans hu₀_lt.le
  exact ⟨w, hw_mem, fun u hu ↦
    eq_of_mem_adamPrimalSet_of_pos (mahalanobisDiag_pos hnz hc) hu hw_mem⟩

/-- The unique primal minimizer $\mathbf{p}(\mathbf{c})$ of $P_{\mathrm{Adam}}(\mathbf{c})$
when it exists uniquely (and `0` otherwise). -/
noncomputable def adamPrimal {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin d) := by
  classical exact if h : ∃! w, w ∈ adamPrimalSet x c then h.choose else 0

/-- Membership of `adamPrimal x c` whenever `adamPrimalSet x c` has a unique element. -/
theorem adamPrimal_mem_of_existsUnique {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin N)} (h : ∃! w, w ∈ adamPrimalSet x c) :
    adamPrimal x c ∈ adamPrimalSet x c := by
  classical
  have heq : adamPrimal x c = h.choose := by simp only [adamPrimal, h, ↓reduceDIte]
  rw [heq]; exact h.choose_spec.1

/-- Uniqueness of `adamPrimal x c` whenever `adamPrimalSet x c` is a singleton. -/
theorem eq_adamPrimal_of_existsUnique {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin N)} (h : ∃! w, w ∈ adamPrimalSet x c)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ adamPrimalSet x c) :
    w = adamPrimal x c := by
  classical
  have heq : adamPrimal x c = h.choose := by simp only [adamPrimal, h, ↓reduceDIte]
  rw [heq]; exact h.choose_spec.2 w hw

/-- `adamPrimal x c` belongs to `adamPrimalSet x c` on the probability simplex. -/
theorem adamPrimal_mem {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ Convex.probSimplex (Fin N)) : adamPrimal x c ∈ adamPrimalSet x c :=
  adamPrimal_mem_of_existsUnique (existsUnique_mem_adamPrimalSet hsep hnz hc)

/-- Any global primal minimizer equals `adamPrimal x c`. -/
theorem eq_adamPrimal_of_mem {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ Convex.probSimplex (Fin N)) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ adamPrimalSet x c) : w = adamPrimal x c :=
  eq_adamPrimal_of_existsUnique (existsUnique_mem_adamPrimalSet hsep hnz hc) hw

/-- The primal minimizer `adamPrimal x c` is nonzero on the probability simplex. -/
theorem adamPrimal_ne_zero {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ Convex.probSimplex (Fin N)) : adamPrimal x c ≠ 0 := by
  intro hzero
  have hfeas := ((mem_adamPrimalSet_iff x c _).mp (adamPrimal_mem hsep hnz hc)).1
  have h0 := (adamProgram_isFeasible_iff x c _).mp hfeas 0
  rw [hzero, inner_zero_left] at h0; linarith

/-! ### 2. KKT Characterization, LICQ Bridge, and Dual Uniqueness -/

/-- `HasAdamLICQ x` implies the nonlinear-programming LICQ condition at every primal minimizer. -/
theorem adamProgram_hasLICQ_of_hasAdamLICQ {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hlicq : HasAdamLICQ x) {c : EuclideanSpace ℝ (Fin N)} (hc : c ∈ Convex.probSimplex (Fin N))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ adamPrimalSet x c) :
    (adamProgram x c).HasLICQ w := by
  rw [hasAdamLICQ_def] at hlicq
  rw [Optimization.NonlinearProgram.hasLICQ_iff_gradient]
  let e : Empty ⊕ {j : Fin N // (adamProgram x c).ineqCon j w = 0} → supportSet x w :=
    Sum.elim Empty.elim fun j ↦
      ⟨j.1, (mem_supportSet_iff x w j.1).mpr
        (sub_eq_zero.mp (by rw [← adamProgram_ineqCon x c j.1 w]; exact j.2))⟩
  have he_inj : Function.Injective e := by
    rintro (a | j₁) (b | j₂) h
    · exact Empty.elim a
    · exact Empty.elim a
    · exact Empty.elim b
    · dsimp only [e, Sum.elim_inr] at h
      exact congrArg Sum.inr
        (Subtype.ext (congrArg (Subtype.val : supportSet x w → Fin N) h))
  have hcomp : Sum.elim (fun i : Empty ↦ ∇ ((adamProgram x c).eqCon i) w)
      (fun j : {j : Fin N // (adamProgram x c).ineqCon j w = 0} ↦
        ∇ ((adamProgram x c).ineqCon j.1) w) = (fun i : supportSet x w ↦ x i.1) ∘ e := by
    funext k; cases k with
    | inl a => exact Empty.elim a
    | inr j => exact adamProgram_ineqCon_gradient x c j.1 w
  rw [hcomp]; exact (hlicq c hc w hw).comp e he_inj

/-- Coordinatewise characterization of KKT points for `adamProgram x c`. -/
theorem adamProgram_isKKTPoint_iff {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ) :
    (adamProgram x c).IsKKTPoint w Empty.elim lam ↔
      (∀ i : Fin N, 1 ≤ ⟪w, x i⟫_ℝ) ∧ (∀ i : Fin N, 0 ≤ lam i) ∧
      (∀ i : Fin N, lam i * (⟪w, x i⟫_ℝ - 1) = 0) ∧
      (∀ k : Fin d, mahalanobisDiag x c k * w k = ∑ i : Fin N, lam i * x i k) := by
  rw [Optimization.NonlinearProgram.isKKTPoint_iff_gradient, adamProgram_isFeasible_iff]
  simp only [adamProgram_ineqCon, adamProgram_obj_gradient, adamProgram_ineqCon_gradient,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero, sub_eq_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h k
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) h
    rw [sum_smul_euclidean_apply] at hk; exact hk
  · intro h; ext k
    rw [sum_smul_euclidean_apply]; exact h k

/-- KKT sufficiency for `adamProgram x c`: every KKT pair `(w, lam)` yields a global primal
minimizer `w ∈ adamPrimalSet x c` and dual solution `lam ∈ adamDualSet x c`. -/
theorem mem_adamPrimalSet_of_isKKTPoint {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin N)} {w : EuclideanSpace ℝ (Fin d)} {lam : Fin N → ℝ}
    (hkkt : (adamProgram x c).IsKKTPoint w Empty.elim lam) :
    w ∈ adamPrimalSet x c ∧ lam ∈ adamDualSet x c := by
  obtain ⟨hfeas, hlam_nn, hcs, hstat⟩ := (adamProgram_isKKTPoint_iff x c w lam).mp hkkt
  have hw_primal : w ∈ adamPrimalSet x c := by
    rw [mem_adamPrimalSet_iff]
    refine ⟨(adamProgram_isFeasible_iff x c w).mpr hfeas, fun u hu ↦ ?_⟩
    rw [adamProgram_isFeasible_iff] at hu
    have hquad : (adamProgram x c).obj u - (adamProgram x c).obj w =
        (∑ k : Fin d, (mahalanobisDiag x c k * w k) * (u k - w k)) +
          (1 / 2 : ℝ) * ∑ k : Fin d, mahalanobisDiag x c k * (u k - w k) ^ 2 := by
      simp only [adamProgram_obj, mahalanobisNormSq_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnn_quad :
        0 ≤ (1 / 2 : ℝ) * ∑ k : Fin d, mahalanobisDiag x c k * (u k - w k) ^ 2 :=
      mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mahalanobisDiag_nonneg x c k) (sq_nonneg _))
    have hlin : ∑ k : Fin d, (mahalanobisDiag x c k * w k) * (u k - w k) =
        ∑ i : Fin N, lam i * (⟪u, x i⟫_ℝ - 1) := by
      calc ∑ k : Fin d, (mahalanobisDiag x c k * w k) * (u k - w k)
          = ∑ k : Fin d, ∑ i : Fin N, lam i * (x i k * (u k - w k)) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [hstat k, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i : Fin N, ∑ k : Fin d, lam i * (x i k * (u k - w k)) := Finset.sum_comm
        _ = ∑ i : Fin N, (lam i * (⟪u, x i⟫_ℝ - 1) - lam i * (⟪w, x i⟫_ℝ - 1)) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← mul_sub, sub_sub_sub_cancel_right, inner_eq_sum, inner_eq_sum,
                ← Finset.sum_sub_distrib, ← Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i : Fin N, lam i * (⟪u, x i⟫_ℝ - 1) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hcs i, sub_zero]
    have hnn_lin : 0 ≤ ∑ i : Fin N, lam i * (⟪u, x i⟫_ℝ - 1) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam_nn i) (by linarith [hu i])
    linarith
  exact ⟨hw_primal, (mem_adamDualSet_iff x c lam).mpr ⟨w, hw_primal, hkkt⟩⟩

/-- Equivalence of KKT points with primal-dual membership under unique primal solutions. -/
theorem isKKTPoint_iff_mem_adamPrimalSet_and_dual {N d : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x)
    {c : EuclideanSpace ℝ (Fin N)} (hc : c ∈ Convex.probSimplex (Fin N))
    (w : EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ) :
    (adamProgram x c).IsKKTPoint w Empty.elim lam ↔
      w ∈ adamPrimalSet x c ∧ lam ∈ adamDualSet x c := by
  refine ⟨mem_adamPrimalSet_of_isKKTPoint, fun ⟨hw, hlam⟩ ↦ ?_⟩
  obtain ⟨w', hw', hkkt⟩ := (mem_adamDualSet_iff x c lam).mp hlam
  rwa [← eq_of_mem_adamPrimalSet_of_pos (mahalanobisDiag_pos hnz hc) hw' hw]

/-- Under linear separability, nonzero coordinates, and LICQ, `adamDualSet x c` has a unique
element at every point of the probability simplex. -/
theorem existsUnique_mem_adamDualSet {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x) {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ Convex.probSimplex (Fin N)) :
    ∃! lam : Fin N → ℝ, lam ∈ adamDualSet x c := by
  let w := adamPrimal x c
  have hw : w ∈ adamPrimalSet x c := adamPrimal_mem hsep hnz hc
  have hw' := (mem_adamPrimalSet_iff x c w).mp hw
  have hmin : IsLocalMinOn (adamProgram x c).obj (adamProgram x c).feasibleSet w :=
    IsMinOn.isLocalMinOn fun u hu ↦ hw'.2 u hu
  obtain ⟨⟨μ, lam⟩, hkkt, huniq⟩ :=
    (adamProgram x c).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hw'.1 hmin
      (adamProgram_obj_hasGradientAt x c w).differentiableAt (fun i ↦ Empty.elim i)
      (fun j ↦ (adamProgram_ineqCon_contDiff x c j).contDiffAt)
      (adamProgram_hasLICQ_of_hasAdamLICQ hlicq hc hw)
  have hμ : μ = Empty.elim := funext fun e ↦ Empty.elim e
  subst hμ
  refine ⟨lam, (mem_adamDualSet_iff x c lam).mpr ⟨w, hw, hkkt⟩, fun lam' hlam' ↦ ?_⟩
  obtain ⟨w', hw', hkkt'⟩ := (mem_adamDualSet_iff x c lam').mp hlam'
  rw [eq_adamPrimal_of_mem hsep hnz hc hw'] at hkkt'
  exact congrArg Prod.snd (huniq (Empty.elim, lam') hkkt')

/-- The unique dual multiplier vector $\mathbf{d}(\mathbf{c}) \in \mathbb{R}^N$ of
$P_{\mathrm{Adam}}(\mathbf{c})$ when it exists uniquely (and `0` otherwise). -/
noncomputable def adamDual {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) := by
  classical exact if h : ∃! lam, lam ∈ adamDualSet x c then WithLp.toLp 2 h.choose else 0

/-- Membership of `adamDual x c` whenever `adamDualSet x c` has a unique element. -/
theorem adamDual_mem_of_existsUnique {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin N)} (h : ∃! lam, lam ∈ adamDualSet x c) :
    (fun i : Fin N ↦ adamDual x c i) ∈ adamDualSet x c := by
  classical
  have heq : adamDual x c = WithLp.toLp 2 h.choose := by simp only [adamDual, h, ↓reduceDIte]
  rw [heq]; exact h.choose_spec.1

/-- Uniqueness of `adamDual x c` whenever `adamDualSet x c` is a singleton. -/
theorem eq_adamDual_of_existsUnique {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin N)} (h : ∃! lam, lam ∈ adamDualSet x c)
    {lam : Fin N → ℝ} (hlam : lam ∈ adamDualSet x c) :
    WithLp.toLp 2 lam = adamDual x c := by
  classical
  have heq : adamDual x c = WithLp.toLp 2 h.choose := by simp only [adamDual, h, ↓reduceDIte]
  rw [heq]; exact congrArg (WithLp.toLp 2) (h.choose_spec.2 lam hlam)

/-- `adamDual x c` belongs to `adamDualSet x c` on the probability simplex. -/
theorem adamDual_mem {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x)
    {c : EuclideanSpace ℝ (Fin N)} (hc : c ∈ Convex.probSimplex (Fin N)) :
    (fun i : Fin N ↦ adamDual x c i) ∈ adamDualSet x c :=
  adamDual_mem_of_existsUnique (existsUnique_mem_adamDualSet hsep hnz hlicq hc)

/-- Any dual KKT multiplier vector equals `adamDual x c`. -/
theorem eq_adamDual_of_mem {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x)
    {c : EuclideanSpace ℝ (Fin N)} (hc : c ∈ Convex.probSimplex (Fin N)) {lam : Fin N → ℝ}
    (hlam : lam ∈ adamDualSet x c) : WithLp.toLp 2 lam = adamDual x c :=
  eq_adamDual_of_existsUnique (existsUnique_mem_adamDualSet hsep hnz hlicq hc) hlam

/-- The pair `(adamPrimal x c, adamDual x c)` is a KKT point on the probability simplex. -/
theorem adamPrimal_adamDual_isKKTPoint {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x) {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ Convex.probSimplex (Fin N)) :
    (adamProgram x c).IsKKTPoint (adamPrimal x c) Empty.elim (fun i ↦ adamDual x c i) :=
  (isKKTPoint_iff_mem_adamPrimalSet_and_dual hnz hc _ _).mpr
    ⟨adamPrimal_mem hsep hnz hc,
      adamDual_mem_of_existsUnique (existsUnique_mem_adamDualSet hsep hnz hlicq hc)⟩

/-- Dual multipliers of `P_Adam(c)` are entrywise nonnegative. -/
theorem adamDual_nonneg {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x)
    {c : EuclideanSpace ℝ (Fin N)} (hc : c ∈ Convex.probSimplex (Fin N)) (i : Fin N) :
    0 ≤ adamDual x c i :=
  ((adamProgram_isKKTPoint_iff x c _ _).mp
    (adamPrimal_adamDual_isKKTPoint hsep hnz hlicq hc)).2.1 i

/-- Complementary slackness for `(adamPrimal x c, adamDual x c)`. -/
theorem adamDual_compl_slackness {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x)
    {c : EuclideanSpace ℝ (Fin N)} (hc : c ∈ Convex.probSimplex (Fin N)) (i : Fin N) :
    adamDual x c i * (⟪adamPrimal x c, x i⟫_ℝ - 1) = 0 :=
  ((adamProgram_isKKTPoint_iff x c _ _).mp
    (adamPrimal_adamDual_isKKTPoint hsep hnz hlicq hc)).2.2.1 i

/-- Dual multipliers vanish outside the support vector index set. -/
theorem adamDual_eq_zero_of_not_mem_supportSet {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x) {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ Convex.probSimplex (Fin N)) {i : Fin N}
    (hi : i ∉ supportSet x (adamPrimal x c)) : adamDual x c i = 0 := by
  rw [mem_supportSet_iff] at hi
  exact (mul_eq_zero.mp (adamDual_compl_slackness hsep hnz hlicq hc i)).resolve_right
    (sub_ne_zero.mpr hi)

/-- Stationarity $M(\mathbf{c})_{k,k} p(\mathbf{c})_k = \sum_i d_i(\mathbf{c}) x_i[k]$. -/
theorem adamDual_stationarity {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x)
    {c : EuclideanSpace ℝ (Fin N)} (hc : c ∈ Convex.probSimplex (Fin N)) (k : Fin d) :
    mahalanobisDiag x c k * adamPrimal x c k = ∑ i : Fin N, adamDual x c i * x i k :=
  ((adamProgram_isKKTPoint_iff x c _ _).mp
    (adamPrimal_adamDual_isKKTPoint hsep hnz hlicq hc)).2.2.2 k

/-- Exact quadratic duality identity: the sum of dual multipliers equals the squared Mahalanobis
norm of the primal solution. -/
theorem sum_adamDual_eq_mahalanobisNormSq {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x) {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ Convex.probSimplex (Fin N)) :
    ∑ i : Fin N, adamDual x c i =
      mahalanobisNormSq (mahalanobisDiag x c) (adamPrimal x c) := by
  have hstat := adamDual_stationarity hsep hnz hlicq hc
  have hcs := adamDual_compl_slackness hsep hnz hlicq hc
  calc ∑ i : Fin N, adamDual x c i
      = ∑ i : Fin N, ∑ k : Fin d, adamDual x c i * (adamPrimal x c k * x i k) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.mul_sum, ← inner_eq_sum]; linarith [hcs i]
    _ = ∑ k : Fin d, ∑ i : Fin N, adamDual x c i * (adamPrimal x c k * x i k) := Finset.sum_comm
    _ = ∑ k : Fin d, (mahalanobisDiag x c k * adamPrimal x c k) * adamPrimal x c k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [hstat k, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = mahalanobisNormSq (mahalanobisDiag x c) (adamPrimal x c) := by
        rw [mahalanobisNormSq_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The sum of dual multipliers is strictly positive on the probability simplex. -/
theorem adamDual_sum_pos {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x)
    {c : EuclideanSpace ℝ (Fin N)} (hc : c ∈ Convex.probSimplex (Fin N)) :
    0 < ∑ i : Fin N, adamDual x c i := by
  rw [sum_adamDual_eq_mahalanobisNormSq hsep hnz hlicq hc]
  by_contra hle; push Not at hle
  exact adamPrimal_ne_zero hsep hnz hc
    (eq_zero_of_mahalanobisNormSq_le_zero (mahalanobisDiag_pos hnz hc) hle)

/-- The dual multiplier vector is nonzero on the probability simplex. -/
theorem adamDual_ne_zero {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x)
    {c : EuclideanSpace ℝ (Fin N)} (hc : c ∈ Convex.probSimplex (Fin N)) :
    adamDual x c ≠ 0 := by
  intro hzero
  have hpos := adamDual_sum_pos hsep hnz hlicq hc
  rw [hzero] at hpos; simp at hpos

/-- Normalized dual map $T(\mathbf{c}) = \mathbf{d}(\mathbf{c}) / \|\mathbf{d}(\mathbf{c})\|_1$
on the probability simplex. -/
noncomputable def adamFixedPointMap {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (∑ i : Fin N, adamDual x c i)⁻¹ • adamDual x c

theorem adamFixedPointMap_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    adamFixedPointMap x = fun c ↦ (∑ i : Fin N, adamDual x c i)⁻¹ • adamDual x c := by rfl

@[simp]
theorem adamFixedPointMap_apply {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    adamFixedPointMap x c i = (∑ j : Fin N, adamDual x c j)⁻¹ * adamDual x c i := by rfl

/-- The normalized dual map sends the probability simplex into itself. -/
theorem adamFixedPointMap_mem_probSimplex {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x) {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ Convex.probSimplex (Fin N)) :
    adamFixedPointMap x c ∈ Convex.probSimplex (Fin N) := by
  rw [Convex.mem_probSimplex_iff]
  have hsum_pos := adamDual_sum_pos hsep hnz hlicq hc
  exact ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (adamDual_nonneg hsep hnz hlicq hc i),
    by simp only [adamFixedPointMap_apply, ← Finset.mul_sum]; exact inv_mul_cancel₀ hsum_pos.ne'⟩

/-! ### 3. Fixed-Point Theorem: Continuity and Brouwer Existence -/

private theorem continuous_adamProgram_obj_uncurry {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) ↦
      (adamProgram x p.2).obj p.1) := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) ↦
      (adamProgram x p.2).obj p.1) =
      fun p ↦ (1 / 2 : ℝ) * ∑ k : Fin d, mahalanobisDiag x p.2 k * (p.1 k) ^ 2 :=
    funext fun p ↦ by rw [adamProgram_obj, mahalanobisNormSq_def]
  rw [hfun]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    ((continuous_mahalanobisDiag x k).comp continuous_snd).mul
      ((((EuclideanSpace.proj (𝕜 := ℝ) k).continuous).comp continuous_fst).pow 2))

/-- Continuity of the primal solution map $\mathbf{p} : \Delta^{N-1} \to \mathbb{R}^d$. -/
theorem thm_fixed_pt_part_a {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) :
    ContinuousOn (adamPrimal x) (Convex.probSimplex (Fin N)) := by
  intro c₀ hc₀
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro cs hcs
  obtain ⟨hcs_lim, hcs_mem⟩ := tendsto_nhdsWithin_iff.mp hcs
  set w₀ := adamPrimal x c₀
  have hw₀ := (mem_adamPrimalSet_iff x c₀ w₀).mp (adamPrimal_mem hsep hnz hc₀)
  have hw₀_feas : ∀ c', (adamProgram x c').IsFeasible w₀ := fun c' ↦
    (adamProgram_isFeasible_iff x c' w₀).mpr ((adamProgram_isFeasible_iff x c₀ w₀).mp hw₀.1)
  obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_le_mahalanobisDiag hnz
  have hobj_lim : Tendsto (fun n ↦ (adamProgram x (cs n)).obj w₀) atTop
      (𝓝 ((adamProgram x c₀).obj w₀)) :=
    ((continuous_adamProgram_obj_uncurry x).tendsto (w₀, c₀)).comp
      (tendsto_const_nhds.prodMk_nhds hcs_lim)
  have hobj_ub : ∀ᶠ n in atTop,
      (adamProgram x (cs n)).obj w₀ ≤ (adamProgram x c₀).obj w₀ + 1 :=
    hobj_lim.eventually (Iic_mem_nhds (by linarith))
  let R : ℝ := Real.sqrt (2 * ((adamProgram x c₀).obj w₀ + 1) / m)
  have hball : ∀ᶠ n in atTop,
      adamPrimal x (cs n) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    filter_upwards [hcs_mem, hobj_ub] with n hcn hub
    rw [Metric.mem_closedBall, dist_zero_right]
    have hwn := (mem_adamPrimalSet_iff x (cs n) _).mp (adamPrimal_mem hsep hnz hcn)
    have hcoerc : (1 / 2 : ℝ) * m * ‖adamPrimal x (cs n)‖ ^ 2 ≤
        (adamProgram x (cs n)).obj (adamPrimal x (cs n)) := by
      rw [adamProgram_obj, mahalanobisNormSq_def, norm_sq_eq_sum, mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (hm_le (cs n) hcn k) (sq_nonneg _)
    have hsq : ‖adamPrimal x (cs n)‖ ^ 2 ≤ 2 * ((adamProgram x c₀).obj w₀ + 1) / m := by
      rw [le_div_iff₀ hm_pos]; linarith [hwn.2 w₀ (hw₀_feas (cs n))]
    exact (Real.sqrt_sq (norm_nonneg (adamPrimal x (cs n)))).symm ▸ Real.sqrt_le_sqrt hsq
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hcs_mem.and hball)
  have hfreq_all : ∃ᶠ n in atTop, cs n ∈ Convex.probSimplex (Fin N) ∧
      adamPrimal x (cs n) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∧
      ε ≤ dist (adamPrimal x (cs n)) w₀ := by
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨n, hn, hdist⟩ := hfreq (max M N₀)
    exact ⟨n, le_trans (le_max_left _ _) hn, (hN₀ n (le_trans (le_max_right _ _) hn)).1,
      (hN₀ n (le_trans (le_max_right _ _) hn)).2, hdist⟩
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq_all
  obtain ⟨w₁, _, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).tendsto_subseq fun k ↦ (hφ k).2.1
  have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
  have hc_sub : Tendsto (fun k ↦ cs (φ (ψ k))) atTop (𝓝 c₀) :=
    hcs_lim.comp hcomp_mono.tendsto_atTop
  have hw₁_feas : (adamProgram x c₀).IsFeasible w₁ := by
    refine (isClosed_adamProgram_feasibleSet x c₀).mem_of_tendsto hψ_lim
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hk := ((mem_adamPrimalSet_iff x (cs (φ (ψ k))) _).mp
      (adamPrimal_mem hsep hnz (hφ (ψ k)).1)).1
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, adamProgram_isFeasible_iff]
    exact (adamProgram_isFeasible_iff x (cs (φ (ψ k))) _).mp hk
  have hobj_sub_lhs : Tendsto
      (fun k ↦ (adamProgram x (cs (φ (ψ k)))).obj (adamPrimal x (cs (φ (ψ k)))))
      atTop (𝓝 ((adamProgram x c₀).obj w₁)) :=
    ((continuous_adamProgram_obj_uncurry x).tendsto (w₁, c₀)).comp (hψ_lim.prodMk_nhds hc_sub)
  have hobj_le : (adamProgram x c₀).obj w₁ ≤ (adamProgram x c₀).obj w₀ :=
    le_of_tendsto_of_tendsto' hobj_sub_lhs (hobj_lim.comp hcomp_mono.tendsto_atTop) fun k ↦
      ((mem_adamPrimalSet_iff x (cs (φ (ψ k))) _).mp (adamPrimal_mem hsep hnz (hφ (ψ k)).1)).2
        w₀ (hw₀_feas (cs (φ (ψ k))))
  have hw₁_eq : w₁ = w₀ := eq_adamPrimal_of_mem hsep hnz hc₀
    ((mem_adamPrimalSet_iff x c₀ w₁).mpr ⟨hw₁_feas, fun u hu ↦ hobj_le.trans (hw₀.2 u hu)⟩)
  have hdist_lim : Tendsto (fun k ↦ dist (adamPrimal x (cs (φ (ψ k)))) w₀)
      atTop (𝓝 (dist w₁ w₀)) := hψ_lim.dist tendsto_const_nhds
  rw [hw₁_eq, dist_self] at hdist_lim
  linarith [ge_of_tendsto' hdist_lim fun k ↦ (hφ (ψ k)).2.2]

/-- Continuity of the dual solution map $\mathbf{d} : \Delta^{N-1} \to \mathbb{R}^N$. -/
theorem continuousOn_adamDual {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x) :
    ContinuousOn (adamDual x) (Convex.probSimplex (Fin N)) := by
  classical
  intro c₀ hc₀
  set S : Set (EuclideanSpace ℝ (Fin N)) := Convex.probSimplex (Fin N)
  set w₀ : EuclideanSpace ℝ (Fin d) := adamPrimal x c₀
  set S₀ : Set (Fin N) := supportSet x w₀
  have hp_cont : ContinuousWithinAt (adamPrimal x) S c₀ := thm_fixed_pt_part_a hsep hnz c₀ hc₀
  have hsupp_evt : ∀ᶠ c in 𝓝[S] c₀,
      ∀ i : Fin N, i ∉ S₀ → i ∉ supportSet x (adamPrimal x c) := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    by_cases hi : i ∈ S₀
    · exact Filter.Eventually.of_forall fun _ hnot ↦ absurd hi hnot
    · have hfeas := ((mem_adamPrimalSet_iff x c₀ w₀).mp (adamPrimal_mem hsep hnz hc₀)).1
      rw [mem_supportSet_iff] at hi
      have hgt : 1 < ⟪w₀, x i⟫_ℝ :=
        lt_of_le_of_ne ((adamProgram_isFeasible_iff x c₀ w₀).mp hfeas i) (Ne.symm hi)
      have hinner_cont : ContinuousWithinAt (fun c ↦ ⟪adamPrimal x c, x i⟫_ℝ) S c₀ := by
        have hlin : (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x i⟫_ℝ) = innerSL ℝ (x i) :=
          funext fun u ↦ by rw [innerSL_apply_apply, real_inner_comm]
        have hc1 : ContinuousAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x i⟫_ℝ) w₀ := by
          rw [hlin]; exact (innerSL ℝ (x i)).continuous.continuousAt
        exact ContinuousAt.comp_continuousWithinAt
          (g := fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x i⟫_ℝ) hc1 hp_cont
      filter_upwards [hinner_cont.eventually (Ioi_mem_nhds hgt)] with c hc _
      rw [mem_supportSet_iff]; exact hc.ne'
  let L : (S₀ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ ∑ i : S₀, v i • x i.1
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hL_ker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro v hv
    rw [hasAdamLICQ_def] at hlicq
    have hlin := hlicq c₀ hc₀ w₀ (adamPrimal_mem hsep hnz hc₀)
    exact funext ((Fintype.linearIndependent_iff.mp hlin) v hv)
  obtain ⟨R, hRL⟩ := LinearMap.exists_leftInverse_of_injective L hL_ker
  have hR_cont : Continuous R := LinearMap.continuous_of_finiteDimensional R
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) :=
    fun y ↦ WithLp.toLp 2 (fun i : Fin N ↦ if hi : i ∈ S₀ then R y ⟨i, hi⟩ else 0)
  have hΦ_cont : Continuous Φ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      by_cases hi : i ∈ S₀
      · simp only [hi, ↓reduceDIte]; exact (continuous_apply ⟨i, hi⟩).comp hR_cont
      · simp only [hi, ↓reduceDIte]; exact continuous_const)
  let M : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d) :=
    fun c ↦ WithLp.toLp 2 (fun k ↦ mahalanobisDiag x c k * adamPrimal x c k)
  have hM_cont : ContinuousWithinAt M S c₀ :=
    (PiLp.continuous_toLp 2 _).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.mpr fun k ↦
        (continuous_mahalanobisDiag x k).continuousWithinAt.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.comp_continuousWithinAt
            hp_cont))
  have hrec : ∀ c ∈ S, (∀ i : Fin N, i ∉ S₀ → i ∉ supportSet x (adamPrimal x c)) →
      adamDual x c = Φ (M c) := by
    intro c hc hsub
    let v : S₀ → ℝ := fun i ↦ adamDual x c i.1
    have hMv : M c = L v := by
      ext k
      have hsum_sub : ∑ i : S₀, v i • x i.1 = ∑ i : Fin N, adamDual x c i • x i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i ∈ S₀)]
        have hout : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ∉ S₀),
            adamDual x c i • x i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [adamDual_eq_zero_of_not_mem_supportSet hsep hnz hlicq hc
              (hsub i (Finset.mem_filter.mp hi).2), zero_smul]
        rw [hout, add_zero]
        exact (Finset.sum_subtype (Finset.univ.filter (fun i : Fin N ↦ i ∈ S₀))
          (p := fun i : Fin N ↦ i ∈ S₀) (fun _ ↦ by simp) (fun i ↦ adamDual x c i • x i)).symm
      change mahalanobisDiag x c k * adamPrimal x c k = (∑ i : S₀, v i • x i.1) k
      rw [adamDual_stationarity hsep hnz hlicq hc k, hsum_sub, sum_smul_euclidean_apply]
    have hRM : R (M c) = v := by
      rw [hMv]; exact congrArg (fun f : (S₀ → ℝ) →ₗ[ℝ] (S₀ → ℝ) ↦ f v) hRL
    ext i
    change adamDual x c i = if hi : i ∈ S₀ then R (M c) ⟨i, hi⟩ else 0
    by_cases hi : i ∈ S₀
    · simp only [hi, ↓reduceDIte, hRM, v]
    · simp only [hi, ↓reduceDIte]
      exact adamDual_eq_zero_of_not_mem_supportSet hsep hnz hlicq hc (hsub i hi)
  exact (hΦ_cont.continuousAt.comp_continuousWithinAt hM_cont).congr_of_eventuallyEq
    (by filter_upwards [self_mem_nhdsWithin, hsupp_evt] with c hc hsub; exact hrec c hc hsub)
    (hrec c₀ hc₀ fun _ h ↦ h)

/-- Continuity of the normalized dual self-map $T : \Delta^{N-1} \to \Delta^{N-1}$. -/
theorem continuousOn_adamFixedPointMap {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x) :
    ContinuousOn (adamFixedPointMap x) (Convex.probSimplex (Fin N)) := by
  have hd_cont := continuousOn_adamDual hsep hnz hlicq
  have hsum_cont : ContinuousOn
      (fun c' : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, adamDual x c' i)
      (Convex.probSimplex (Fin N)) :=
    continuousOn_finsetSum _ fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hd_cont
  intro c hc
  rw [adamFixedPointMap_def]
  exact ((hsum_cont c hc).inv₀ (adamDual_sum_pos hsep hnz hlicq hc).ne').smul (hd_cont c hc)

/-- Combined continuity of the dual multiplier map $\mathbf{d}$ and the normalized self-map
$T$ on the probability simplex. -/
theorem thm_fixed_pt_part_b {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x) :
    ContinuousOn (adamDual x) (Convex.probSimplex (Fin N)) ∧
      ContinuousOn (adamFixedPointMap x) (Convex.probSimplex (Fin N)) :=
  ⟨continuousOn_adamDual hsep hnz hlicq, continuousOn_adamFixedPointMap hsep hnz hlicq⟩

/-- Existence of a fixed point of $T : \Delta^{N-1} \to \Delta^{N-1}$ via Brouwer's fixed-point
theorem. -/
theorem thm_fixed_pt_part_c {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x) :
    ∃ c ∈ Convex.probSimplex (Fin N), adamFixedPointMap x c = c :=
  TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (Convex.isCompact_probSimplex (Fin N)) (Convex.convex_probSimplex (Fin N))
    ⟨Convex.simplexBarycenter (Fin N), Convex.simplexBarycenter_mem_probSimplex⟩
    (thm_fixed_pt_part_b hsep hnz hlicq).2
    (fun _ hc ↦ adamFixedPointMap_mem_probSimplex hsep hnz hlicq hc)

/-! ### 4. Fixed-Point Iteration -/

/-- Dual simplex iterate $\mathbf{c}_{k+1} = T(\mathbf{c}_k)$ of the fixed-point iteration. -/
noncomputable def fixedPointIter {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c₀ : EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => c₀
  | k + 1 => adamFixedPointMap x (fixedPointIter x c₀ k)

@[simp]
theorem fixedPointIter_zero {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c₀ : EuclideanSpace ℝ (Fin N)) : fixedPointIter x c₀ 0 = c₀ := by rfl

theorem fixedPointIter_succ {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    fixedPointIter x c₀ (k + 1) = adamFixedPointMap x (fixedPointIter x c₀ k) := by rfl

/-- Primal iterate $\mathbf{w}_k = \mathbf{p}(\mathbf{c}_k)$ of the fixed-point iteration. -/
noncomputable def fixedPointPrimalIter {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  adamPrimal x (fixedPointIter x c₀ k)

theorem fixedPointPrimalIter_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    fixedPointPrimalIter x c₀ k = adamPrimal x (fixedPointIter x c₀ k) := by rfl

@[simp]
theorem fixedPointPrimalIter_zero {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c₀ : EuclideanSpace ℝ (Fin N)) : fixedPointPrimalIter x c₀ 0 = adamPrimal x c₀ := by rfl

theorem fixedPointPrimalIter_succ {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    fixedPointPrimalIter x c₀ (k + 1) =
      adamPrimal x (adamFixedPointMap x (fixedPointIter x c₀ k)) := by rfl

/-- Every iterate of `fixedPointIter` remains in the probability simplex. -/
theorem fixedPointIter_mem_probSimplex {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x) {c₀ : EuclideanSpace ℝ (Fin N)}
    (hc₀ : c₀ ∈ Convex.probSimplex (Fin N)) (k : ℕ) :
    fixedPointIter x c₀ k ∈ Convex.probSimplex (Fin N) := by
  induction k with
  | zero => exact hc₀
  | succ k ih =>
    rw [fixedPointIter_succ]
    exact adamFixedPointMap_mem_probSimplex hsep hnz hlicq ih

/-- Starting the fixed-point iteration at a fixed point leaves all iterates invariant. -/
theorem fixedPointIter_eq_of_fixed {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin N)} (hfix : adamFixedPointMap x c = c) (k : ℕ) :
    fixedPointIter x c k = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fixedPointIter_succ, ih, hfix]

/-! ### 5. Scaled Rademacher Data Case Study -/

/-- On scaled Rademacher data, the diagonal Mahalanobis matrix is a scalar multiple of the
identity for every $\mathbf{c}$. -/
theorem example_sr_mahalanobisDiag_const {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsr : IsScaledRademacher x) (c : EuclideanSpace ℝ (Fin N)) (k l : Fin d) :
    mahalanobisDiag x c k = mahalanobisDiag x c l := by
  have hsr' := (isScaledRademacher_iff x).mp hsr
  rw [mahalanobisDiag_def, mahalanobisDiag_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sq_abs (x j k), ← sq_abs (x j l), hsr'.1 j k l]

private theorem neZero_dim_of_isLinearlySeparable {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x) : NeZero d := by
  refine ⟨fun hd ↦ ?_⟩
  subst hd
  obtain ⟨w, hw⟩ := (isLinearlySeparable_iff x).mp hsep
  have h0 := hw 0; rw [inner_eq_sum] at h0; simp at h0

/-- On scaled Rademacher data, $P_{\mathrm{Adam}}(\mathbf{c})$ reduces to the standard
$\ell_2$-SVM problem independently of $\mathbf{c} \in \Delta^{N-1}$, and the normalized primal
minimizer attains the $\ell_2$ max-margin direction. -/
theorem example_sr_adamPrimal_eq_l2SVM {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsr : IsScaledRademacher x)
    {c : EuclideanSpace ℝ (Fin N)} (hc : c ∈ Convex.probSimplex (Fin N)) :
    adamPrimalSet x c =
      {w | (∀ i, 1 ≤ ⟪w, x i⟫_ℝ) ∧
        ∀ u, (∀ i, 1 ≤ ⟪u, x i⟫_ℝ) → ‖w‖ ^ 2 ≤ ‖u‖ ^ 2} ∧
      IsL2MaxMarginDir x (‖adamPrimal x c‖⁻¹ • adamPrimal x c) := by
  obtain ⟨_, hnz, hsep⟩ := (isScaledRademacher_iff x).mp hsr
  have : NeZero d := neZero_dim_of_isLinearlySeparable hsep
  let α : ℝ := mahalanobisDiag x c 0
  have hα_pos : 0 < α := mahalanobisDiag_pos hnz hc 0
  have hobj_eq : ∀ w : EuclideanSpace ℝ (Fin d),
      (adamProgram x c).obj w = ((1 / 2 : ℝ) * α) * ‖w‖ ^ 2 := fun w ↦ by
    rw [adamProgram_obj, mahalanobisNormSq_def, norm_sq_eq_sum, mul_assoc]
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [example_sr_mahalanobisDiag_const hsr c k 0]
  have hset_eq : adamPrimalSet x c =
      {w | (∀ i, 1 ≤ ⟪w, x i⟫_ℝ) ∧
        ∀ u, (∀ i, 1 ≤ ⟪u, x i⟫_ℝ) → ‖w‖ ^ 2 ≤ ‖u‖ ^ 2} := by
    ext w
    rw [mem_adamPrimalSet_iff, Set.mem_ofPred_eq, adamProgram_isFeasible_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_
    rw [adamProgram_isFeasible_iff, hobj_eq w, hobj_eq u]
    have hc_pos : 0 < (1 / 2 : ℝ) * α := by positivity
    exact ⟨fun h hu ↦ (mul_le_mul_iff_right₀ hc_pos).mp (h hu),
      fun h hu ↦ (mul_le_mul_iff_right₀ hc_pos).mpr (h hu)⟩
  refine ⟨hset_eq, ?_⟩
  set w := adamPrimal x c
  have hw_svm : (∀ i, 1 ≤ ⟪w, x i⟫_ℝ) ∧
      ∀ u, (∀ i, 1 ≤ ⟪u, x i⟫_ℝ) → ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hmem : w ∈ adamPrimalSet x c := adamPrimal_mem hsep hnz hc
    rwa [hset_eq] at hmem
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr (adamPrimal_ne_zero hsep hnz hc)
  set u := ‖w‖⁻¹ • w
  have hunorm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwnorm_pos),
      inv_mul_cancel₀ hwnorm_pos.ne']
  have hmin_ge : ‖w‖⁻¹ ≤ minMargin x u :=
    (le_minMargin_iff x u _).mpr fun i ↦ by
      rw [real_inner_smul_left]
      linarith [mul_le_mul_of_nonneg_left (hw_svm.1 i) (inv_nonneg.mpr hwnorm_pos.le)]
  have hmin_le : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 1 → minMargin x v ≤ ‖w‖⁻¹ := by
    intro v hv
    by_cases hpos : 0 < minMargin x v
    · let v' : EuclideanSpace ℝ (Fin d) := (minMargin x v)⁻¹ • v
      have hv'_feas : ∀ i, 1 ≤ ⟪v', x i⟫_ℝ := fun i ↦ by
        rw [real_inner_smul_left]
        have hmul := mul_le_mul_of_nonneg_left (minMargin_le x v i) (inv_nonneg.mpr hpos.le)
        rwa [inv_mul_cancel₀ hpos.ne'] at hmul
      have hv'_norm : ‖v'‖ ^ 2 ≤ (minMargin x v)⁻¹ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), mul_pow]
        have hvsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
        nlinarith [sq_nonneg (minMargin x v)⁻¹]
      have hle_inv : ‖w‖ ≤ (minMargin x v)⁻¹ := by
        have hsq := (hw_svm.2 v' hv'_feas).trans hv'_norm
        nlinarith [hwnorm_pos, inv_pos.mpr hpos]
      exact (le_inv_comm₀ hpos hwnorm_pos).mpr hle_inv
    · push Not at hpos; exact hpos.trans (inv_nonneg.mpr hwnorm_pos.le)
  have hmin_eq : minMargin x u = ‖w‖⁻¹ := le_antisymm (hmin_le u hunorm.le) hmin_ge
  have hu_ball : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hunorm.le
  have hl2_eq : l2MaxMargin x = ‖w‖⁻¹ := by
    rw [l2MaxMargin_def]
    refine le_antisymm
      (csSup_le ⟨minMargin x u, ⟨u, hu_ball, rfl⟩⟩ fun _ ⟨v, hv, he⟩ ↦
        he ▸ hmin_le v (by rwa [Metric.mem_closedBall, dist_zero_right] at hv)) ?_
    have hbdd : BddAbove
        (minMargin x '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⟨‖w‖⁻¹, fun _ ⟨v, hv, he⟩ ↦
        he ▸ hmin_le v (by rwa [Metric.mem_closedBall, dist_zero_right] at hv)⟩
    exact hmin_eq ▸ le_csSup hbdd ⟨u, hu_ball, rfl⟩
  rw [isL2MaxMarginDir_iff]; exact ⟨hunorm.le, hmin_eq.trans hl2_eq.symm⟩

/-- On scaled Rademacher data, `adamPrimal x c` is independent of
$\mathbf{c} \in \Delta^{N-1}$. -/
theorem example_sr_adamPrimal_indep {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsr : IsScaledRademacher x) {c₁ c₂ : EuclideanSpace ℝ (Fin N)}
    (hc₁ : c₁ ∈ Convex.probSimplex (Fin N)) (hc₂ : c₂ ∈ Convex.probSimplex (Fin N)) :
    adamPrimal x c₁ = adamPrimal x c₂ := by
  obtain ⟨_, hnz, hsep⟩ := (isScaledRademacher_iff x).mp hsr
  have hmem : adamPrimal x c₁ ∈ adamPrimalSet x c₂ := by
    rw [(example_sr_adamPrimal_eq_l2SVM hsr hc₂).1, ← (example_sr_adamPrimal_eq_l2SVM hsr hc₁).1]
    exact adamPrimal_mem hsep hnz hc₁
  exact eq_adamPrimal_of_mem hsep hnz hc₂ hmem

/-! ### 6. Shifted-Diagonal Data Case Study -/

/-- Shifted-diagonal dataset
$\mathbf{x}_i = a_i \mathbf{e}_i + \delta \sum_{j \ne i} \mathbf{e}_j$ in $\mathbb{R}^d$. -/
def shiftedDiagData {d : ℕ} (a : Fin d → ℝ) (δ : ℝ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ if k = i then a i else δ)

theorem shiftedDiagData_def {d : ℕ} (a : Fin d → ℝ) (δ : ℝ) (i : Fin d) :
    shiftedDiagData a δ i = WithLp.toLp 2 (fun k ↦ if k = i then a i else δ) := by rfl

@[simp]
theorem shiftedDiagData_apply {d : ℕ} (a : Fin d → ℝ) (δ : ℝ) (i k : Fin d) :
    shiftedDiagData a δ i k = if k = i then a i else δ := by rfl

/-- Constant-entry $\ell_\infty$-max-margin classifier for shifted-diagonal data:
$\hat{\mathbf{w}}_\infty = (a_0 + (d-1)\delta)^{-1} \mathbf{1}$. -/
noncomputable def shiftedDiagSol {d : ℕ} [NeZero d] (a : Fin d → ℝ) (δ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ (a 0 + ((d : ℝ) - 1) * δ)⁻¹)

theorem shiftedDiagSol_def {d : ℕ} [NeZero d] (a : Fin d → ℝ) (δ : ℝ) :
    shiftedDiagSol a δ = WithLp.toLp 2 (fun _ ↦ (a 0 + ((d : ℝ) - 1) * δ)⁻¹) := by rfl

@[simp]
theorem shiftedDiagSol_apply {d : ℕ} [NeZero d] (a : Fin d → ℝ) (δ : ℝ) (k : Fin d) :
    shiftedDiagSol a δ k = (a 0 + ((d : ℝ) - 1) * δ)⁻¹ := by rfl

/-- First standard basis vector $\mathbf{e}_0 = (1, 0, \dots, 0)$ in $\mathbb{R}^d$. -/
def basisZero {d : ℕ} [NeZero d] : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ if i = 0 then 1 else 0)

theorem basisZero_def {d : ℕ} [NeZero d] :
    (basisZero : EuclideanSpace ℝ (Fin d)) =
      WithLp.toLp 2 (fun i ↦ if i = 0 then 1 else 0) := by rfl

@[simp]
theorem basisZero_apply {d : ℕ} [NeZero d] (i : Fin d) :
    (basisZero : EuclideanSpace ℝ (Fin d)) i = if i = 0 then 1 else 0 := by rfl

private theorem sum_shiftedDiagData {d : ℕ} [NeZero d] (a : Fin d → ℝ) (δ : ℝ) (i : Fin d) :
    ∑ k : Fin d, shiftedDiagData a δ i k = a i + ((d : ℝ) - 1) * δ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hoff : ∑ k ∈ Finset.univ.erase i, shiftedDiagData a δ i k = ((d : ℝ) - 1) * δ := by
    have hconst : ∑ k ∈ Finset.univ.erase i, shiftedDiagData a δ i k =
        ∑ _k ∈ Finset.univ.erase i, δ :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [shiftedDiagData_apply, (Finset.mem_erase.mp hk).1]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub (NeZero.pos d), Nat.cast_one]
  have hdiag : shiftedDiagData a δ i i = a i := by simp
  rw [hdiag, hoff]

private theorem inner_const_shiftedDiagData {d : ℕ} [NeZero d] (a : Fin d → ℝ) (δ r : ℝ)
    (i : Fin d) :
    ⟪WithLp.toLp 2 (fun _ : Fin d ↦ r), shiftedDiagData a δ i⟫_ℝ =
      r * (a i + ((d : ℝ) - 1) * δ) := by
  rw [inner_eq_sum, ← sum_shiftedDiagData a δ i, Finset.mul_sum]

private theorem pos_of_strictMono {d : ℕ} [NeZero d] {a : Fin d → ℝ}
    (ha0 : 0 < a 0) (hmono : StrictMono a) (i : Fin d) : 0 < a i :=
  lt_of_lt_of_le ha0 (hmono.monotone (Fin.zero_le i))

private theorem denom_pos_shiftedDiag {d : ℕ} [NeZero d] {a : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (ha0 : 0 < a 0) : 0 < a 0 + ((d : ℝ) - 1) * δ := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  nlinarith

/-- Shifted-diagonal data with positive entries is linearly separable. -/
theorem shiftedDiagData_isLinearlySeparable {d : ℕ} [NeZero d] {a : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (ha0 : 0 < a 0) (hmono : StrictMono a) :
    IsLinearlySeparable (shiftedDiagData a δ) := by
  rw [isLinearlySeparable_iff]
  refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)), fun i ↦ ?_⟩
  rw [inner_const_shiftedDiagData, one_mul]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  nlinarith [pos_of_strictMono ha0 hmono i]

/-- Shifted-diagonal data with positive entries has all coordinates nonzero. -/
theorem shiftedDiagData_hasNonzeroCoords {d : ℕ} [NeZero d] {a : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (ha0 : 0 < a 0) (hmono : StrictMono a) :
    HasNonzeroCoords (shiftedDiagData a δ) := by
  rw [hasNonzeroCoords_iff]
  intro i k; rw [shiftedDiagData_apply]
  split_ifs
  · exact (pos_of_strictMono ha0 hmono i).ne'
  · exact hδ.ne'

/-- On shifted-diagonal data, `shiftedDiagSol a δ` minimizes both $\|w\|_\infty$ and
$\frac{1}{2}\|w\|_\infty^2$ over the margin-1 feasible set, and the $\ell_\infty$ max-margin
equals $a_0 + (d - 1)\delta$. -/
theorem example_shiftedDiag_lInf_min {d : ℕ} [NeZero d] {a : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (ha0 : 0 < a 0) (hmono : StrictMono a) :
    (∀ i, 1 ≤ ⟪shiftedDiagSol a δ, shiftedDiagData a δ i⟫_ℝ) ∧
    (∀ w, (∀ i, 1 ≤ ⟪w, shiftedDiagData a δ i⟫_ℝ) →
      lInfNorm (shiftedDiagSol a δ) ≤ lInfNorm w ∧
      (1 / 2 : ℝ) * (lInfNorm (shiftedDiagSol a δ)) ^ 2 ≤ (1 / 2 : ℝ) * (lInfNorm w) ^ 2) ∧
    lInfMaxMargin (shiftedDiagData a δ) = a 0 + ((d : ℝ) - 1) * δ := by
  set S : ℝ := a 0 + ((d : ℝ) - 1) * δ
  have hS : 0 < S := denom_pos_shiftedDiag hδ ha0
  have hfeas : ∀ i, 1 ≤ ⟪shiftedDiagSol a δ, shiftedDiagData a δ i⟫_ℝ := fun i ↦ by
    rw [shiftedDiagSol_def, inner_const_shiftedDiagData]
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [hmono.monotone (Fin.zero_le i)] : S ≤ a i + ((d : ℝ) - 1) * δ)
      (inv_nonneg.mpr hS.le)
    rwa [inv_mul_cancel₀ hS.ne'] at hmul
  have hl1_zero : lOneNorm (shiftedDiagData a δ 0) = S := by
    rw [lOneNorm_def]; dsimp only [S]; rw [← sum_shiftedDiagData a δ 0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [shiftedDiagData_apply]
    split_ifs
    · exact abs_of_pos ha0
    · exact abs_of_pos hδ
  have hsol_inf : lInfNorm (shiftedDiagSol a δ) = S⁻¹ := by
    refine le_antisymm
      ((lInfNorm_le_iff (inv_nonneg.mpr hS.le)).mpr fun k ↦ by
        rw [shiftedDiagSol_apply, abs_of_pos (inv_pos.mpr hS)]) ?_
    have h0 := abs_coord_le_lInfNorm (shiftedDiagSol a δ) 0
    rwa [shiftedDiagSol_apply, abs_of_pos (inv_pos.mpr hS)] at h0
  have hmin : ∀ w, (∀ i, 1 ≤ ⟪w, shiftedDiagData a δ i⟫_ℝ) →
      lInfNorm (shiftedDiagSol a δ) ≤ lInfNorm w ∧
      (1 / 2 : ℝ) * (lInfNorm (shiftedDiagSol a δ)) ^ 2 ≤ (1 / 2 : ℝ) * (lInfNorm w) ^ 2 := by
    intro w hw
    have h0 : (1 : ℝ) ≤ lInfNorm w * S :=
      (hw 0).trans ((le_abs_self _).trans
        (hl1_zero ▸ abs_inner_le_lInfNorm_mul_lOneNorm w (shiftedDiagData a δ 0)))
    have hle : lInfNorm (shiftedDiagSol a δ) ≤ lInfNorm w := by
      rw [hsol_inf]
      have hmul := mul_le_mul_of_nonneg_right h0 (inv_nonneg.mpr hS.le)
      rwa [one_mul, mul_assoc, mul_inv_cancel₀ hS.ne', mul_one] at hmul
    exact ⟨hle, by linarith [pow_le_pow_left₀ (lInfNorm_nonneg _) hle 2]⟩
  have hmargin : lInfMaxMargin (shiftedDiagData a δ) = S := by
    let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
    have hones_inf : lInfNorm ones ≤ 1 :=
      (lInfNorm_le_iff zero_le_one).mpr fun _ ↦ by change |(1 : ℝ)| ≤ 1; norm_num
    have hones_margin : minMargin (shiftedDiagData a δ) ones = S :=
      le_antisymm
        ((minMargin_le _ _ 0).trans (by rw [inner_const_shiftedDiagData, one_mul]))
        ((le_minMargin_iff _ _ _).mpr fun i ↦ by
          rw [inner_const_shiftedDiagData, one_mul]; linarith [hmono.monotone (Fin.zero_le i)])
    have hub : ∀ w, lInfNorm w ≤ 1 → minMargin (shiftedDiagData a δ) w ≤ S := fun w hw ↦
      calc minMargin (shiftedDiagData a δ) w
          ≤ |⟪w, shiftedDiagData a δ 0⟫_ℝ| := (minMargin_le _ _ 0).trans (le_abs_self _)
        _ ≤ lInfNorm w * S := hl1_zero ▸ abs_inner_le_lInfNorm_mul_lOneNorm w _
        _ ≤ 1 * S := mul_le_mul_of_nonneg_right hw hS.le
        _ = S := one_mul S
    rw [lInfMaxMargin_def]
    refine le_antisymm
      (csSup_le ⟨S, ⟨ones, hones_inf, hones_margin⟩⟩ fun _ ⟨w, hw, he⟩ ↦ he ▸ hub w hw) ?_
    exact le_csSup ⟨S, fun _ ⟨w, hw, he⟩ ↦ he ▸ hub w hw⟩ ⟨ones, hones_inf, hones_margin⟩
  exact ⟨hfeas, hmin, hmargin⟩

/-- Uniqueness of the $\ell_\infty$-max-margin minimizer on shifted-diagonal data: any
margin-1 feasible classifier $w$ achieving the minimal $\ell_\infty$-norm coincides with
`shiftedDiagSol a δ`. -/
theorem example_shiftedDiag_lInf_unique {d : ℕ} [NeZero d] {a : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (ha0 : 0 < a 0) (hmono : StrictMono a)
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ i, 1 ≤ ⟪w, shiftedDiagData a δ i⟫_ℝ)
    (hmin : ∀ u, (∀ i, 1 ≤ ⟪u, shiftedDiagData a δ i⟫_ℝ) → lInfNorm w ≤ lInfNorm u) :
    w = shiftedDiagSol a δ := by
  set S : ℝ := a 0 + ((d : ℝ) - 1) * δ
  have hS : 0 < S := denom_pos_shiftedDiag hδ ha0
  have hsol_le : lInfNorm (shiftedDiagSol a δ) ≤ S⁻¹ :=
    (lInfNorm_le_iff (inv_nonneg.mpr hS.le)).mpr fun k ↦ by
      rw [shiftedDiagSol_apply, abs_of_pos (inv_pos.mpr hS)]
  have hw_le : lInfNorm w ≤ S⁻¹ :=
    (hmin (shiftedDiagSol a δ) (example_shiftedDiag_lInf_min hδ ha0 hmono).1).trans hsol_le
  have hdiff_nn : ∀ k : Fin d, 0 ≤ S⁻¹ - w k := fun k ↦
    sub_nonneg.mpr ((le_abs_self (w k)).trans ((abs_coord_le_lInfNorm w k).trans hw_le))
  have hx0_pos : ∀ k : Fin d, 0 < shiftedDiagData a δ 0 k := fun k ↦ by
    rw [shiftedDiagData_apply]
    split_ifs
    · exact ha0
    · exact hδ
  have hsum_le : ∑ k : Fin d, (S⁻¹ - w k) * shiftedDiagData a δ 0 k ≤ 0 := by
    have h1 : ∑ k : Fin d, (S⁻¹ - w k) * shiftedDiagData a δ 0 k =
        S⁻¹ * (∑ k : Fin d, shiftedDiagData a δ 0 k) - ⟪w, shiftedDiagData a δ 0⟫_ℝ := by
      rw [inner_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h1, sum_shiftedDiagData a δ 0]
    change S⁻¹ * S - ⟪w, shiftedDiagData a δ 0⟫_ℝ ≤ 0
    rw [inv_mul_cancel₀ hS.ne']
    linarith [hw 0]
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ (S⁻¹ - w k) * shiftedDiagData a δ 0 k :=
    fun k _ ↦ mul_nonneg (hdiff_nn k) (hx0_pos k).le
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hsum_le (Finset.sum_nonneg hnn))
  ext k
  rw [shiftedDiagSol_apply]
  have hk0 := (mul_eq_zero.mp (hterm k (Finset.mem_univ k))).resolve_right (hx0_pos k).ne'
  exact (sub_eq_zero.mp hk0).symm

/-- On shifted-diagonal data, $\mathbf{e}_0 = (1, 0, \dots, 0)$ is a fixed point of $T$ whose
primal solution coincides with the $\ell_\infty$-max-margin classifier `shiftedDiagSol a δ`. -/
theorem example_shiftedDiag_fixed_point {d : ℕ} [NeZero d] {a : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (ha0 : 0 < a 0) (hmono : StrictMono a) :
    (basisZero : EuclideanSpace ℝ (Fin d)) ∈ Convex.probSimplex (Fin d) ∧
    adamPrimalSet (shiftedDiagData a δ) basisZero = {shiftedDiagSol a δ} ∧
    supportSet (shiftedDiagData a δ) (shiftedDiagSol a δ) = {0} ∧
    adamDualSet (shiftedDiagData a δ) basisZero =
      {fun i : Fin d ↦ if i = 0 then (a 0 + ((d : ℝ) - 1) * δ)⁻¹ else 0} ∧
    adamPrimal (shiftedDiagData a δ) basisZero = shiftedDiagSol a δ ∧
    adamFixedPointMap (shiftedDiagData a δ) basisZero = basisZero := by
  set S : ℝ := a 0 + ((d : ℝ) - 1) * δ
  have hS : 0 < S := denom_pos_shiftedDiag hδ ha0
  let x := shiftedDiagData a δ
  let w := shiftedDiagSol a δ
  let lam : Fin d → ℝ := fun i ↦ if i = 0 then S⁻¹ else 0
  have hb_mem : (basisZero : EuclideanSpace ℝ (Fin d)) ∈ Convex.probSimplex (Fin d) := by
    rw [Convex.mem_probSimplex_iff]
    exact ⟨fun i ↦ by rw [basisZero_apply]; split_ifs <;> norm_num, by simp [basisZero_apply]⟩
  have hdiag : ∀ k : Fin d, mahalanobisDiag x basisZero k = x 0 k := fun k ↦ by
    rw [mahalanobisDiag_def]
    have hsum : ∑ j : Fin d, ((basisZero : EuclideanSpace ℝ (Fin d)) j) ^ 2 * (x j k) ^ 2 =
        (x 0 k) ^ 2 := by
      have hterm : ∀ j : Fin d,
          ((basisZero : EuclideanSpace ℝ (Fin d)) j) ^ 2 * (x j k) ^ 2 =
            if j = 0 then (x 0 k) ^ 2 else 0 := fun j ↦ by
        rw [basisZero_apply]; split_ifs with hj <;> [subst hj; skip] <;> ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]; simp
    rw [hsum]
    have hx0_pos : 0 < x 0 k := by
      simp only [x, shiftedDiagData_apply]; split_ifs <;> [exact ha0; exact hδ]
    exact Real.sqrt_sq hx0_pos.le
  have hinner_0 : ⟪w, x 0⟫_ℝ = 1 := by
    rw [show w = WithLp.toLp 2 (fun _ : Fin d ↦ S⁻¹) from rfl, inner_const_shiftedDiagData]
    exact inv_mul_cancel₀ hS.ne'
  have hinner_gt : ∀ i : Fin d, i ≠ 0 → 1 < ⟪w, x i⟫_ℝ := fun i hi ↦ by
    rw [show w = WithLp.toLp 2 (fun _ : Fin d ↦ S⁻¹) from rfl, inner_const_shiftedDiagData]
    have hlt : S < a i + ((d : ℝ) - 1) * δ := by
      linarith [hmono (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi))]
    have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hS)
    rwa [inv_mul_cancel₀ hS.ne'] at hmul
  have hsupp : supportSet x w = {0} := by
    ext i; rw [mem_supportSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hi ↦ by_contra fun hne ↦ (hinner_gt i hne).ne' hi, fun hi ↦ hi ▸ hinner_0⟩
  have hkkt : (adamProgram x basisZero).IsKKTPoint w Empty.elim lam := by
    rw [adamProgram_isKKTPoint_iff]
    refine ⟨(example_shiftedDiag_lInf_min hδ ha0 hmono).1,
      fun i ↦ by dsimp [lam]; split_ifs <;> [exact inv_nonneg.mpr hS.le; exact le_rfl],
      fun i ↦ by
        dsimp [lam]
        split_ifs with hi
        · subst hi; rw [hinner_0]; ring
        · ring,
      fun k ↦ ?_⟩
    rw [hdiag k, shiftedDiagSol_apply]
    have hsum : ∑ i : Fin d, lam i * x i k = S⁻¹ * x 0 k := by
      have hterm : ∀ i : Fin d, lam i * x i k = if i = 0 then S⁻¹ * x 0 k else 0 := fun i ↦ by
        dsimp [lam]; split_ifs with hi <;> [subst hi; skip] <;> ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]; simp
    rw [hsum, mul_comm]
  have hprimal_mem : w ∈ adamPrimalSet x basisZero := (mem_adamPrimalSet_of_isKKTPoint hkkt).1
  have hnz := shiftedDiagData_hasNonzeroCoords hδ ha0 hmono
  have hsep := shiftedDiagData_isLinearlySeparable hδ ha0 hmono
  have hprimal_set : adamPrimalSet x basisZero = {w} := by
    ext u; rw [Set.mem_singleton_iff]
    exact ⟨fun hu ↦
        eq_of_mem_adamPrimalSet_of_pos (mahalanobisDiag_pos hnz hb_mem) hu hprimal_mem,
      fun hu ↦ hu ▸ hprimal_mem⟩
  have hdual_set : adamDualSet x basisZero = {lam} := by
    ext μ; rw [Set.mem_singleton_iff]
    refine ⟨fun hμ ↦ ?_, fun hμ ↦ hμ ▸ (mem_adamPrimalSet_of_isKKTPoint hkkt).2⟩
    have hkkt' := (adamProgram_isKKTPoint_iff x basisZero w μ).mp
      ((isKKTPoint_iff_mem_adamPrimalSet_and_dual hnz hb_mem w μ).mpr ⟨hprimal_mem, hμ⟩)
    have hμ_zero : ∀ i : Fin d, i ≠ 0 → μ i = 0 := fun i hi ↦
      (mul_eq_zero.mp (hkkt'.2.2.1 i)).resolve_right (sub_ne_zero.mpr (hinner_gt i hi).ne')
    have hstat0 := hkkt'.2.2.2 0
    rw [hdiag 0, shiftedDiagSol_apply] at hstat0
    have hsum0 : ∑ i : Fin d, μ i * x i 0 = μ 0 * a 0 := by
      have hterm : ∀ i : Fin d, μ i * x i 0 = if i = 0 then μ 0 * a 0 else 0 := fun i ↦ by
        split_ifs with hi
        · subst hi; simp [x]
        · rw [hμ_zero i hi, zero_mul]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]; simp
    rw [hsum0, show x 0 0 = a 0 by simp [x]] at hstat0
    have hμ0 : μ 0 = S⁻¹ := (mul_left_cancel₀ ha0.ne' (by linarith : a 0 * S⁻¹ = a 0 * μ 0)).symm
    ext i; dsimp [lam]; split_ifs with hi <;> [subst hi; skip] <;> [exact hμ0; exact hμ_zero i hi]
  have hdual_uniq : ∃! μ : Fin d → ℝ, μ ∈ adamDualSet x basisZero :=
    ⟨lam, hdual_set ▸ Set.mem_singleton lam, fun μ hμ ↦ Set.mem_singleton_iff.mp (hdual_set ▸ hμ)⟩
  have hdual_eq : adamDual x basisZero = WithLp.toLp 2 lam :=
    (eq_adamDual_of_existsUnique hdual_uniq (hdual_set ▸ Set.mem_singleton lam)).symm
  have hfix : adamFixedPointMap x basisZero = basisZero := by
    have hsum_lam : ∑ i : Fin d, adamDual x basisZero i = S⁻¹ := by rw [hdual_eq]; simp [lam]
    ext i
    rw [adamFixedPointMap_apply, hsum_lam, inv_inv, hdual_eq, basisZero_apply]
    change S * lam i = if i = 0 then 1 else 0
    dsimp [lam]; split_ifs <;> [exact mul_inv_cancel₀ hS.ne'; ring]
  exact ⟨hb_mem, hprimal_set, hsupp, hdual_set,
    (eq_adamPrimal_of_mem hsep hnz hb_mem hprimal_mem).symm, hfix⟩

/-- Global linear independence of shifted-diagonal vectors whenever $0 \le \delta$ and
$\delta < a_i$ for all $i$. -/
theorem shiftedDiagData_linearIndependent {d : ℕ} {a : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hlt : ∀ i : Fin d, δ < a i) :
    LinearIndependent ℝ (shiftedDiagData a δ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set T : ℝ := ∑ i : Fin d, g i
  have hcoord : ∀ k : Fin d, g k * (a k - δ) + δ * T = 0 := fun k ↦ by
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hg
    rw [sum_smul_euclidean_apply] at hk
    have h1 : ∑ i : Fin d, g i * shiftedDiagData a δ i k =
        ∑ i : Fin d, (g i * (if k = i then a i - δ else 0) + δ * g i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [shiftedDiagData_apply]; split_ifs <;> ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum] at hk
    have hdiag : ∑ i : Fin d, g i * (if k = i then a i - δ else 0) = g k * (a k - δ) := by
      have hterm : ∀ i : Fin d,
          g i * (if k = i then a i - δ else 0) = if i = k then g k * (a k - δ) else 0 :=
        fun i ↦ by
          by_cases hik : i = k
          · subst hik; simp
          · simp [hik, Ne.symm hik]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]; simp
    rw [hdiag] at hk; exact hk
  have hg_expr : ∀ k : Fin d, g k = -(δ / (a k - δ)) * T := fun k ↦ by
    have hpos : 0 < a k - δ := sub_pos.mpr (hlt k)
    have hck := hcoord k
    field_simp [hpos.ne']; linarith
  have hT_eq : (1 + ∑ k : Fin d, δ / (a k - δ)) * T = 0 := by
    have hsum : T = -(∑ k : Fin d, δ / (a k - δ)) * T :=
      calc T = ∑ k : Fin d, -(δ / (a k - δ)) * T := Finset.sum_congr rfl fun k _ ↦ hg_expr k
        _ = -(∑ k : Fin d, δ / (a k - δ)) * T := by rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    linarith
  have hfac_pos : 0 < 1 + ∑ k : Fin d, δ / (a k - δ) := by
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
      div_nonneg hδ (sub_pos.mpr (hlt k)).le]
  have hT_zero : T = 0 := (mul_eq_zero.mp hT_eq).resolve_left hfac_pos.ne'
  intro k; rw [hg_expr k, hT_zero, mul_zero]

/-- Shifted-diagonal data satisfies `HasAdamLICQ` whenever $0 \le \delta$ and $\delta < a_i$ for
every $i$ (covering in particular the concrete dataset $a = (1, 2, 4, 8), \delta = 0.1$). -/
theorem shiftedDiagData_hasAdamLICQ_of_strictDiagDom {d : ℕ} {a : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hlt : ∀ i : Fin d, δ < a i) : HasAdamLICQ (shiftedDiagData a δ) := by
  rw [hasAdamLICQ_def]
  intro _ _ _ _
  exact (shiftedDiagData_linearIndependent hδ hlt).comp Subtype.val Subtype.val_injective

end Papers.arxiv_2510_26303
