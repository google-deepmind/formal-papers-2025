module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.Flows

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.Gradient

/-!
# Feed-Forward Homogeneous Neural Networks and Zero-Preserving Subsets

Canonical carrier equivalence, evaluation, regularity, positive homogeneity, and zero-preserving
subset definitions for multi-layer feed-forward networks
$\mathcal{H}(x; W_1, \dots, W_M) = W_M \sigma(W_{M-1} \cdots \sigma(W_1 x) \cdots)$
from Section 4 of Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `polyLeakyReLU`, `polyLeakyReLU_posHomog`, `polyLeakyReLU_contDiff_one`,
  `polyLeakyReLU_deriv_locallyLipschitz`: polynomial Leaky ReLU activation
  $\sigma(x) = \max(x, \alpha x)^p$.
* `ffTotalDim`, `FFWeightIdx`, `ffIdxEquiv`, `ffPack`, `ffUnpack`: linear isometric equivalence
  between layer weight matrices $(W_1, \dots, W_M)$ and `EuclideanSpace ℝ (Fin (ffTotalDim dims))`.
* `ffLayerAct`, `ffSuffix`, `ffNet`, `ffHomogDeg`: recursive forward/suffix evaluation and exact
  positive homogeneity degree $\sum_{j=0}^{M-1} p^j$.
* `ffNet_contDiff_one`, `ffNet_grad_locallyLipschitz`, `ffNet_isPosHomogNetwork`: $C^1$ and
  locally Lipschitz gradient regularity and `IsPosHomogNetwork` instance.

## Source correspondence

* `sample.tex`:
  - Eq. `\label{L_layer_feed}`: `ffLayerAct`, `ffNet`.
  - Homogeneous activations $\sigma(x) = \max(x, \alpha x)^p$: `polyLeakyReLU`,
    `ffNet_isPosHomogNetwork`.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

/-! ### 1. Polynomial Leaky ReLU Activation & Regularity -/

section Activation

/-- Polynomial Leaky ReLU activation $\sigma_{\alpha, p}(x) = \max(x, \alpha x)^p$. -/
def polyLeakyReLU (α : ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  (max x (α * x)) ^ p

theorem polyLeakyReLU_def (α : ℝ) (p : ℕ) :
    polyLeakyReLU α p = fun x ↦ (max x (α * x)) ^ p := rfl

@[simp, grind =]
theorem polyLeakyReLU_apply (α : ℝ) (p : ℕ) (x : ℝ) :
    polyLeakyReLU α p x = (max x (α * x)) ^ p := rfl

theorem polyLeakyReLU_zero {α : ℝ} {p : ℕ} (hp : 1 ≤ p) :
    polyLeakyReLU α p 0 = 0 := by
  simp [polyLeakyReLU_apply, zero_pow (by omega : p ≠ 0)]

theorem polyLeakyReLU_smul_nonneg (α : ℝ) (p : ℕ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    polyLeakyReLU α p (c * x) = c ^ p * polyLeakyReLU α p x := by
  simp only [polyLeakyReLU_apply]
  have hmax : max (c * x) (α * (c * x)) = c * max x (α * x) := by
    by_cases h : x ≤ α * x
    · have hc' : c * x ≤ α * (c * x) := by
        calc c * x ≤ c * (α * x) := mul_le_mul_of_nonneg_left h hc
          _ = α * (c * x) := by ring
      rw [max_eq_right h, max_eq_right hc']; ring
    · have h' : α * x ≤ x := le_of_not_ge h
      have hc' : α * (c * x) ≤ c * x := by
        calc α * (c * x) = c * (α * x) := by ring
          _ ≤ c * x := mul_le_mul_of_nonneg_left h' hc
      rw [max_eq_left h', max_eq_left hc']
  rw [hmax, mul_pow]

theorem polyLeakyReLU_eq_of_nonneg (α : ℝ) (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    polyLeakyReLU α p x = (max 1 α) ^ p * x ^ p := by
  have h1 : max x (α * x) = max 1 α * x := by
    conv_lhs => lhs; rw [← one_mul x]
    rw [max_mul_of_nonneg 1 α hx]
  simp [polyLeakyReLU_apply, h1, mul_pow]

theorem polyLeakyReLU_eq_of_nonpos (α : ℝ) (p : ℕ) {x : ℝ} (hx : x ≤ 0) :
    polyLeakyReLU α p x = (min 1 α) ^ p * x ^ p := by
  have h1 : max x (α * x) = min 1 α * x := by
    by_cases hα : α ≤ 1
    · have hle : x ≤ α * x := by nlinarith only [hx, hα]
      rw [max_eq_right hle, min_eq_right hα]
    · have hα' : 1 ≤ α := le_of_not_ge hα
      have hle : α * x ≤ x := by nlinarith only [hx, hα']
      rw [max_eq_left hle, min_eq_left hα', one_mul]
  simp [polyLeakyReLU_apply, h1, mul_pow]

private lemma locallyLipschitz_piecewise_zero {f₁ f₂ : ℝ → ℝ}
    (hf₁ : LocallyLipschitz f₁) (hf₂ : LocallyLipschitz f₂)
    (h₁0 : f₁ 0 = 0) (h₂0 : f₂ 0 = 0) :
    LocallyLipschitz (fun x ↦ if 0 ≤ x then f₁ x else f₂ x) := fun x₀ ↦ by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then f₁ x else f₂ x
  rcases lt_trichotomy x₀ 0 with hlt | rfl | hgt
  · obtain ⟨K, t, ht, hL⟩ := hf₂ x₀
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (Iio_mem_nhds hlt))
    refine ⟨K, ball x₀ r, ball_mem_nhds x₀ hr, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have hx_neg : ¬ (0 ≤ x) := not_le.mpr (hsub hx).2
    have hy_neg : ¬ (0 ≤ y) := not_le.mpr (hsub hy).2
    simpa only [g, hx_neg, hy_neg, ↓reduceIte] using hL.dist_le_mul x (hsub hx).1 y (hsub hy).1
  · obtain ⟨K₁, t₁, ht₁, hL₁⟩ := hf₁ 0
    obtain ⟨K₂, t₂, ht₂, hL₂⟩ := hf₂ 0
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht₁ ht₂)
    have h0_mem : (0 : ℝ) ∈ t₁ ∩ t₂ := hsub (mem_ball_self hr)
    have hbd_le : ∀ x y, x ∈ ball (0 : ℝ) r → y ∈ ball (0 : ℝ) r → x ≤ y →
        dist (g x) (g y) ≤ ((K₁ : ℝ) + (K₂ : ℝ)) * dist x y := fun x y hx hy hxy ↦ by
      by_cases hx0 : 0 ≤ x <;> by_cases hy0 : 0 ≤ y
      · have hy_nn : 0 ≤ y := hx0.trans hxy
        simpa only [g, hx0, hy_nn, ↓reduceIte, NNReal.coe_add] using
          (hL₁.dist_le_mul x (hsub hx).1 y (hsub hy).1).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right K₂.coe_nonneg) dist_nonneg)
      · exact absurd (hx0.trans hxy) hy0
      · have hx_lt : x < 0 := lt_of_not_ge hx0
        have d1 : |f₁ y| ≤ (K₁ : ℝ) * y := by
          have h := hL₁.dist_le_mul y (hsub hy).1 0 h0_mem.1
          simpa only [Real.dist_eq, h₁0, sub_zero, abs_of_nonneg hy0] using h
        have d2 : |f₂ x| ≤ (K₂ : ℝ) * (-x) := by
          have h := hL₂.dist_le_mul 0 h0_mem.2 x (hsub hx).2
          simpa only [Real.dist_eq, h₂0, zero_sub, abs_neg, abs_of_neg hx_lt] using h
        simp only [g, hx0, hy0, ↓reduceIte, Real.dist_eq]
        calc |f₂ x - f₁ y| ≤ |f₂ x| + |f₁ y| := abs_sub _ _
          _ ≤ (K₂ : ℝ) * (-x) + (K₁ : ℝ) * y := add_le_add d2 d1
          _ ≤ ((K₁ : ℝ) + (K₂ : ℝ)) * (y - x) := by
              nlinarith only [K₁.coe_nonneg, K₂.coe_nonneg, hy0, hx_lt]
          _ = ((K₁ : ℝ) + (K₂ : ℝ)) * |x - y| := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
      · simpa only [g, hx0, hy0, ↓reduceIte, NNReal.coe_add] using
          (hL₂.dist_le_mul x (hsub hx).2 y (hsub hy).2).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left K₁.coe_nonneg) dist_nonneg)
    refine ⟨K₁ + K₂, ball 0 r, ball_mem_nhds 0 hr,
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rcases le_total x y with hxy | hyx
    · exact hbd_le x y hx hy hxy
    · rw [dist_comm (g x) (g y), dist_comm x y]
      exact hbd_le y x hy hx hyx
  · obtain ⟨K, t, ht, hL⟩ := hf₁ x₀
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (Ioi_mem_nhds hgt))
    refine ⟨K, ball x₀ r, ball_mem_nhds x₀ hr, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have hx_pos : 0 ≤ x := (hsub hx).2.le
    have hy_pos : 0 ≤ y := (hsub hy).2.le
    simpa only [g, hx_pos, hy_pos, ↓reduceIte] using hL.dist_le_mul x (hsub hx).1 y (hsub hy).1

theorem polyLeakyReLU_hasDerivAt_of_two_le (α : ℝ) {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (polyLeakyReLU α p)
      ((p : ℝ) * (if 0 ≤ x then (max 1 α) ^ p else (min 1 α) ^ p) * x ^ (p - 1)) x := by
  let g₁ : ℝ → ℝ := fun y ↦ (max 1 α) ^ p * y ^ p
  let g₂ : ℝ → ℝ := fun y ↦ (min 1 α) ^ p * y ^ p
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hlt_eq : polyLeakyReLU α p =ᶠ[𝓝 x] g₂ :=
      Filter.mem_of_superset (Iio_mem_nhds hlt) fun y hy ↦ polyLeakyReLU_eq_of_nonpos α p hy.le
    have hnot : ¬ (0 ≤ x) := not_le.mpr hlt
    have hd : HasDerivAt g₂ ((p : ℝ) * (min 1 α) ^ p * x ^ (p - 1)) x := by
      have h := ((hasDerivAt_pow p x).const_mul ((min 1 α) ^ p))
      refine h.congr_deriv ?_
      ring
    simpa only [hnot, ↓reduceIte] using hd.congr_of_eventuallyEq hlt_eq
  · have hp1 : 1 ≤ p - 1 := by omega
    have hz_eq : ((p : ℝ) * (if (0 : ℝ) ≤ 0 then (max 1 α) ^ p else (min 1 α) ^ p) *
        (0 : ℝ) ^ (p - 1)) = 0 := by
      rw [zero_pow (by omega : p - 1 ≠ 0), mul_zero]
    rw [hz_eq, hasDerivAt_iff_tendsto_slope]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    let M : ℝ := (max 1 |α|) ^ p
    have hM_nn : 0 ≤ M := by positivity
    have hbound : ∀ y : ℝ, y ≠ 0 →
        ‖slope (polyLeakyReLU α p) 0 y‖ ≤ M * |y| ^ (p - 1) := fun y hy ↦ by
      rw [slope_def_field, polyLeakyReLU_zero (by omega), sub_zero, sub_zero, Real.norm_eq_abs,
        abs_div, polyLeakyReLU_apply, abs_pow]
      have hmax_bd : |max y (α * y)| ≤ max 1 |α| * |y| := by
        rw [abs_le]
        have h1 : |y| ≤ max 1 |α| * |y| :=
          le_mul_of_one_le_left (abs_nonneg y) (le_max_left 1 |α|)
        have h2 : |α * y| ≤ max 1 |α| * |y| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_max_right 1 |α|) (abs_nonneg y)
        constructor
        · linarith [neg_abs_le y, le_max_left y (α * y), h1]
        · exact max_le ((le_abs_self y).trans h1) ((le_abs_self (α * y)).trans h2)
      have hpow : |max y (α * y)| ^ p ≤ M * |y| ^ p := by
        calc |max y (α * y)| ^ p ≤ (max 1 |α| * |y|) ^ p :=
              pow_le_pow_left₀ (abs_nonneg _) hmax_bd p
          _ = M * |y| ^ p := by rw [mul_pow]
      have hy_pos : 0 < |y| := abs_pos.mpr hy
      calc |max y (α * y)| ^ p / |y| ≤ (M * |y| ^ p) / |y| :=
            div_le_div_of_nonneg_right hpow hy_pos.le
        _ = M * (|y| ^ (p - 1) * |y|) / |y| := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        _ = M * |y| ^ (p - 1) := by field_simp [hy_pos.ne']
    have hlim : Tendsto (fun y : ℝ ↦ M * |y| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ ↦ M * |y| ^ (p - 1)) :=
        continuous_const.mul ((continuous_abs.pow (p - 1)))
      have h0 : M * |(0 : ℝ)| ^ (p - 1) = 0 := by
        rw [abs_zero, zero_pow (by omega : p - 1 ≠ 0), mul_zero]
      exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [h0])
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (mem_of_superset self_mem_nhdsWithin fun y hy ↦ hbound y hy)
  · have hgt_eq : polyLeakyReLU α p =ᶠ[𝓝 x] g₁ :=
      Filter.mem_of_superset (Ioi_mem_nhds hgt) fun y hy ↦ polyLeakyReLU_eq_of_nonneg α p hy.le
    have hle : 0 ≤ x := hgt.le
    have hd : HasDerivAt g₁ ((p : ℝ) * (max 1 α) ^ p * x ^ (p - 1)) x := by
      have h := ((hasDerivAt_pow p x).const_mul ((max 1 α) ^ p))
      refine h.congr_deriv ?_
      ring
    simpa only [hle, ↓reduceIte] using hd.congr_of_eventuallyEq hgt_eq

theorem polyLeakyReLU_deriv_locallyLipschitz {α : ℝ} {p : ℕ} (hp : 2 ≤ p ∨ (p = 1 ∧ α = 1)) :
    LocallyLipschitz (deriv (polyLeakyReLU α p)) := by
  rcases hp with hp2 | ⟨rfl, rfl⟩
  · have hder : deriv (polyLeakyReLU α p) =
        fun x ↦ if 0 ≤ x then (p : ℝ) * (max 1 α) ^ p * x ^ (p - 1) else
          (p : ℝ) * (min 1 α) ^ p * x ^ (p - 1) := by
      funext x
      have hd := (polyLeakyReLU_hasDerivAt_of_two_le α hp2 x).deriv
      rw [hd]
      split_ifs <;> rfl
    rw [hder]
    have hf₁ : LocallyLipschitz (fun x : ℝ ↦ (p : ℝ) * (max 1 α) ^ p * x ^ (p - 1)) :=
      (contDiff_const.mul (contDiff_id.pow (p - 1)) :
        ContDiff ℝ 1 (fun x : ℝ ↦ (p : ℝ) * (max 1 α) ^ p * x ^ (p - 1))).locallyLipschitz
    have hf₂ : LocallyLipschitz (fun x : ℝ ↦ (p : ℝ) * (min 1 α) ^ p * x ^ (p - 1)) :=
      (contDiff_const.mul (contDiff_id.pow (p - 1)) :
        ContDiff ℝ 1 (fun x : ℝ ↦ (p : ℝ) * (min 1 α) ^ p * x ^ (p - 1))).locallyLipschitz
    exact locallyLipschitz_piecewise_zero hf₁ hf₂
      (by rw [zero_pow (by omega : p - 1 ≠ 0), mul_zero])
      (by rw [zero_pow (by omega : p - 1 ≠ 0), mul_zero])
  · have hid : polyLeakyReLU 1 1 = id := by
      funext x; simp [polyLeakyReLU_apply]
    rw [hid]
    have hder : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := by funext x; simp
    rw [hder]
    exact fun _ ↦ ⟨0, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩

theorem polyLeakyReLU_contDiff_one {α : ℝ} {p : ℕ} (hp : 2 ≤ p ∨ (p = 1 ∧ α = 1)) :
    ContDiff ℝ 1 (polyLeakyReLU α p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ ?_, (polyLeakyReLU_deriv_locallyLipschitz hp).continuous⟩
  rcases hp with hp2 | ⟨rfl, rfl⟩
  · exact (polyLeakyReLU_hasDerivAt_of_two_le α hp2 x).differentiableAt
  · have hid : polyLeakyReLU 1 1 = id := by funext z; simp [polyLeakyReLU_apply]
    rw [hid]
    exact differentiableAt_id

end Activation

/-! ### 2. Feed-Forward Matrix Packing, Forward Evaluation, and Regularity -/

section FeedForwardArchitecture

/-- Total scalar parameter dimension $\sum_{l=1}^M k_l k_{l-1}$ of an $M$-layer feed-forward
network with layer widths `dims : Fin (M + 1) → ℕ`. -/
def ffTotalDim {M : ℕ} (dims : Fin (M + 1) → ℕ) : ℕ :=
  ∑ l : Fin M, dims l.succ * dims l.castSucc

theorem ffTotalDim_def {M : ℕ} (dims : Fin (M + 1) → ℕ) :
    ffTotalDim dims = ∑ l : Fin M, dims l.succ * dims l.castSucc := rfl

/-- Canonical triple index `(layer, row, col)` into the weight matrices of an $M$-layer
feed-forward network. -/
abbrev FFWeightIdx {M : ℕ} (dims : Fin (M + 1) → ℕ) : Type :=
  Σ l : Fin M, Fin (dims l.succ) × Fin (dims l.castSucc)

/-- Equivalence between `FFWeightIdx dims` and `Fin (ffTotalDim dims)`. -/
noncomputable def ffIdxEquiv {M : ℕ} (dims : Fin (M + 1) → ℕ) :
    FFWeightIdx dims ≃ Fin (ffTotalDim dims) :=
  Fintype.equivFinOfCardEq (by
    simp only [ffTotalDim_def, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin])

/-- Pack layer weight matrices `W l : Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ`
into a canonical parameter vector in `EuclideanSpace ℝ (Fin (ffTotalDim dims))`. -/
noncomputable def ffPack {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    EuclideanSpace ℝ (Fin (ffTotalDim dims)) :=
  WithLp.toLp 2 (fun idx : Fin (ffTotalDim dims) ↦
    let p := (ffIdxEquiv dims).symm idx
    W p.1 p.2.1 p.2.2)

/-- Unpack a Euclidean parameter vector `w : EuclideanSpace ℝ (Fin (ffTotalDim dims))` into the
sequence of layer weight matrices. -/
noncomputable def ffUnpack {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) (l : Fin M) :
    Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ :=
  Matrix.of fun i j ↦ w (ffIdxEquiv dims ⟨l, (i, j)⟩)

theorem ffUnpack_def {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) (l : Fin M) :
    ffUnpack dims w l = Matrix.of fun i j ↦ w (ffIdxEquiv dims ⟨l, (i, j)⟩) := rfl

@[simp, grind =]
theorem ffUnpack_apply {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) (l : Fin M)
    (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc)) :
    ffUnpack dims w l i j = w (ffIdxEquiv dims ⟨l, (i, j)⟩) := rfl

private lemma matrix_entry_sigma_congr {M : ℕ} {dims : Fin (M + 1) → ℕ}
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    {p q : FFWeightIdx dims} (h : p = q) :
    W p.1 p.2.1 p.2.2 = W q.1 q.2.1 q.2.2 := by
  subst h; rfl

theorem ffUnpack_ffPack {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (l : Fin M) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc)) :
    ffUnpack dims (ffPack dims W) l i j = W l i j := by
  simp only [ffUnpack, Matrix.of_apply, ffPack]
  exact matrix_entry_sigma_congr W (Equiv.symm_apply_apply (ffIdxEquiv dims) ⟨l, (i, j)⟩)

@[simp]
theorem ffPack_ffUnpack {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    ffPack dims (ffUnpack dims w) = w := by
  ext idx
  simp only [ffPack, ffUnpack, Matrix.of_apply]
  exact congrArg w (by rw [Prod.mk.eta, Sigma.eta, Equiv.apply_symm_apply])

theorem ffPack_apply {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (l : Fin M) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc)) :
    ffPack dims W (ffIdxEquiv dims ⟨l, (i, j)⟩) = W l i j := by
  simp only [ffPack]
  exact matrix_entry_sigma_congr W (Equiv.symm_apply_apply (ffIdxEquiv dims) ⟨l, (i, j)⟩)

@[simp]
theorem ffUnpack_smul {M : ℕ} (dims : Fin (M + 1) → ℕ) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) (l : Fin M) :
    ffUnpack dims (c • w) l = c • ffUnpack dims w l := by
  ext i j; simp [ffUnpack]

@[simp]
theorem ffUnpack_add {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin (ffTotalDim dims))) (l : Fin M) :
    ffUnpack dims (w₁ + w₂) l = ffUnpack dims w₁ l + ffUnpack dims w₂ l := by
  ext i j; simp [ffUnpack]

theorem inner_ffPack {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (W₁ W₂ : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    ⟪ffPack dims W₁, ffPack dims W₂⟫_ℝ =
      ∑ l : Fin M, ∑ i : Fin (dims l.succ), ∑ j : Fin (dims l.castSucc),
        W₁ l i j * W₂ l i j := by
  rw [PiLp.inner_apply]
  simp only [ffPack, RCLike.inner_apply, conj_trivial]
  have heq : (∑ idx : Fin (ffTotalDim dims),
        W₂ ((ffIdxEquiv dims).symm idx).1 ((ffIdxEquiv dims).symm idx).2.1
            ((ffIdxEquiv dims).symm idx).2.2 *
          W₁ ((ffIdxEquiv dims).symm idx).1 ((ffIdxEquiv dims).symm idx).2.1
            ((ffIdxEquiv dims).symm idx).2.2) =
      ∑ p : FFWeightIdx dims, W₁ p.1 p.2.1 p.2.2 * W₂ p.1 p.2.1 p.2.2 := by
    refine Fintype.sum_equiv (ffIdxEquiv dims).symm _ _ fun idx ↦ ?_
    exact mul_comm _ _
  rw [heq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_prod_type]

theorem norm_sq_ffPack {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    ‖ffPack dims W‖ ^ 2 =
      ∑ l : Fin M, ∑ i : Fin (dims l.succ), ∑ j : Fin (dims l.castSucc),
        (W l i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_ffPack]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ (sq _).symm

/-- Recursive layer activations of an $M$-layer feed-forward network from input `x`: layer `0` is
`x`, layers `1 ≤ l < M` apply `σ` coordinatewise after matrix multiplication `W_l ·`, and
layer `M` computes the linear output `W_M ·`. -/
def ffLayerAct {M : ℕ} {dims : Fin (M + 1) → ℕ} (σ : ℝ → ℝ)
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ∀ (l : ℕ) (hl : l ≤ M), (Fin (dims ⟨l, Nat.lt_succ_of_le hl⟩) → ℝ)
  | 0, _ => fun j ↦ x j
  | l' + 1, hl => fun i ↦
      let prev := ffLayerAct σ W x l' (Nat.le_of_succ_le hl)
      let pre := ∑ r : Fin (dims ⟨l', by omega⟩),
        W ⟨l', by omega⟩ i r * prev r
      if l' + 1 < M then σ pre else pre

@[simp]
theorem ffLayerAct_zero {M : ℕ} {dims : Fin (M + 1) → ℕ} (σ : ℝ → ℝ)
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) (hl : (0 : ℕ) ≤ M) (j : Fin (dims 0)) :
    ffLayerAct σ W x 0 hl j = x j := rfl

@[simp]
theorem ffLayerAct_succ {M : ℕ} {dims : Fin (M + 1) → ℕ} (σ : ℝ → ℝ)
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) {l' : ℕ} (hl : l' + 1 ≤ M)
    (i : Fin (dims ⟨l' + 1, Nat.lt_succ_of_le hl⟩)) :
    ffLayerAct σ W x (l' + 1) hl i =
      let pre := ∑ r : Fin (dims ⟨l', by omega⟩),
        W ⟨l', by omega⟩ i r * ffLayerAct σ W x l' (Nat.le_of_succ_le hl) r
      if l' + 1 < M then σ pre else pre := rfl

/-- Suffix evaluation from layer `k ≤ M` to the scalar output of the feed-forward network. -/
def ffSuffix {M : ℕ} {dims : Fin (M + 1) → ℕ} (hlast : dims (Fin.last M) = 1)
    (σ : ℝ → ℝ)
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    ∀ m : ℕ, (hm : m ≤ M) →
      (Fin (dims ⟨M - m, by omega⟩) → ℝ) → ℝ
  | 0, hm, z =>
      let hp : 0 < dims ⟨M - 0, Nat.lt_succ_of_le (by omega : M - 0 ≤ M)⟩ := by
        have h : dims ⟨M - 0, Nat.lt_succ_of_le (by omega : M - 0 ≤ M)⟩ = 1 := by
          simp only [Nat.sub_zero]; simpa [Fin.last] using hlast
        omega
      z ⟨0, hp⟩
  | m' + 1, hm, z =>
      let k : ℕ := M - (m' + 1)
      let kLayer : Fin M := ⟨k, by omega⟩
      let next : Fin (dims kLayer.succ) → ℝ := fun i ↦
        let pre := ∑ r : Fin (dims kLayer.castSucc), W kLayer i r * z r
        if k + 1 < M then σ pre else pre
      ffSuffix hlast σ W m' (Nat.le_of_succ_le hm) (fun i ↦
        next (Fin.cast (by congr 1; simp [kLayer, Fin.ext_iff]; omega) i))

/-- Scalar output of an $M$-layer feed-forward network on input `x` and packed weights `w`:
$\mathcal{H}(x; W_1, \dots, W_M) = W_M \sigma(W_{M-1} \cdots \sigma(W_1 x) \cdots)$. -/
noncomputable def ffNet {M : ℕ} {dims : Fin (M + 1) → ℕ}
    (hlast : dims (Fin.last M) = 1) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0)))
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) : ℝ :=
  ffLayerAct σ (ffUnpack dims w) x M le_rfl
    ⟨0, by simpa [Fin.last] using hlast.symm ▸ zero_lt_one⟩

theorem ffNet_def {M : ℕ} {dims : Fin (M + 1) → ℕ}
    (hlast : dims (Fin.last M) = 1) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ffNet hlast σ x = fun w ↦ ffLayerAct σ (ffUnpack dims w) x M le_rfl
      ⟨0, by simpa [Fin.last] using hlast.symm ▸ zero_lt_one⟩ := rfl

theorem ffNet_apply {M : ℕ} {dims : Fin (M + 1) → ℕ}
    (hlast : dims (Fin.last M) = 1) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0)))
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    ffNet hlast σ x w = ffLayerAct σ (ffUnpack dims w) x M le_rfl
      ⟨0, by simpa [Fin.last] using hlast.symm ▸ zero_lt_one⟩ := rfl

/-- Exact homogeneity degree $\sum_{j=0}^{M-1} p^j$ of an $M$-layer feed-forward network with
$p$-homogeneous activation. -/
def ffHomogDeg (M p : ℕ) : ℕ :=
  ∑ j ∈ Finset.range M, p ^ j

theorem ffHomogDeg_eq_two_of_two_one : ffHomogDeg 2 1 = 2 := by
  simp [ffHomogDeg]

theorem two_lt_ffHomogDeg_of_gt {M p : ℕ} (hM : 2 ≤ M) (hp : 1 ≤ p)
    (hgt : 2 < M ∨ 2 ≤ p) : 2 < ffHomogDeg M p := by
  rcases hgt with hM3 | hp2
  · have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ p ^ j)
      (Finset.range_mono hM3) (fun _ _ _ ↦ Nat.zero_le _)
    have hge : 3 ≤ ∑ j ∈ Finset.range 3, p ^ j := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        pow_one]
      nlinarith [one_le_pow₀ (n := 2) hp]
    exact lt_of_lt_of_le (by omega : 2 < 3) (hge.trans hsum)
  · have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ p ^ j)
      (Finset.range_mono hM) (fun _ _ _ ↦ Nat.zero_le _)
    have hge : 3 ≤ ∑ j ∈ Finset.range 2, p ^ j := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        pow_one]
      omega
    exact lt_of_lt_of_le (by omega : 2 < 3) (hge.trans hsum)

theorem two_le_ffHomogDeg {M p : ℕ} (hM : 2 ≤ M) (hp : 1 ≤ p) : 2 ≤ ffHomogDeg M p := by
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ p ^ j)
    (Finset.range_mono hM) (fun _ _ _ ↦ Nat.zero_le _)
  have hge : 2 ≤ ∑ j ∈ Finset.range 2, p ^ j := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one]
    omega
  exact hge.trans hsum

theorem ffLayerAct_smul {M : ℕ} {dims : Fin (M + 1) → ℕ}
    {α : ℝ} {p : ℕ} (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) {c : ℝ} (hc : 0 ≤ c) :
    ∀ (l : ℕ) (hl : l ≤ M),
      ffLayerAct (polyLeakyReLU α p) (fun m ↦ c • W m) x l hl =
        (if l < M then c ^ (p * ffHomogDeg l p) else c ^ (ffHomogDeg M p)) •
          ffLayerAct (polyLeakyReLU α p) W x l hl
  | 0, hl => by
      by_cases hM : (0 : ℕ) < M
      · simp only [ffLayerAct, ffHomogDeg, hM, ↓reduceIte, Finset.range_zero, Finset.sum_empty,
          mul_zero, pow_zero, one_smul]
      · have hM0 : M = 0 := by omega
        subst hM0
        simp only [ffLayerAct, ffHomogDeg, Finset.range_zero, Finset.sum_empty, pow_zero,
          lt_self_iff_false, ↓reduceIte, one_smul]
  | l' + 1, hl => by
      have ih := ffLayerAct_smul (α := α) (p := p) W x hc l' (Nat.le_of_succ_le hl)
      have hl'_lt : l' < M := by omega
      have hpre_eq : ∀ i : Fin (dims (Fin.succ ⟨l', hl'_lt⟩)),
          (∑ r : Fin (dims ⟨l', by omega⟩),
            (c • W ⟨l', hl'_lt⟩) i r *
              ffLayerAct (polyLeakyReLU α p) (fun m ↦ c • W m) x l' (Nat.le_of_succ_le hl) r) =
            c ^ (1 + p * ffHomogDeg l' p) *
              (∑ r : Fin (dims ⟨l', by omega⟩),
                W ⟨l', hl'_lt⟩ i r * ffLayerAct (polyLeakyReLU α p) W x l'
                  (Nat.le_of_succ_le hl) r) := fun i ↦ by
        simp only [ih, hl'_lt, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
        have hterm : ∀ r : Fin (dims ⟨l', by omega⟩),
            c * W ⟨l', hl'_lt⟩ i r * (c ^ (p * ffHomogDeg l' p) *
              ffLayerAct (polyLeakyReLU α p) W x l' (Nat.le_of_succ_le hl) r) =
            c ^ (1 + p * ffHomogDeg l' p) *
              (W ⟨l', hl'_lt⟩ i r *
                ffLayerAct (polyLeakyReLU α p) W x l' (Nat.le_of_succ_le hl) r) := fun r ↦ by
          rw [pow_add, pow_one]; ring
        simp_rw [hterm, ← Finset.mul_sum]
      have hdeg_step : 1 + p * ffHomogDeg l' p = ffHomogDeg (l' + 1) p := by
        dsimp [ffHomogDeg]
        rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
      have hdeg_succ : (1 + p * ffHomogDeg l' p) * p = p * ffHomogDeg (l' + 1) p := by
        rw [hdeg_step, mul_comm]
      ext i
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hlt : l' + 1 < M
      · simp only [ffLayerAct, hlt, ↓reduceIte, hpre_eq i]
        rw [polyLeakyReLU_smul_nonneg α p (pow_nonneg hc _), ← pow_mul, hdeg_succ]
      · have hM_eq : l' + 1 = M := by omega
        have hdeg_top : 1 + p * ffHomogDeg l' p = ffHomogDeg M p := hM_eq ▸ hdeg_step
        simp only [ffLayerAct, hlt, ↓reduceIte, hpre_eq i, hdeg_top]

theorem ffNet_posHomog {M : ℕ} {dims : Fin (M + 1) → ℕ}
    (_hM : 1 ≤ M) (hlast : dims (Fin.last M) = 1) (α : ℝ) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    IsPositivelyHomogeneous (ffHomogDeg M p : ℝ)
      (ffNet hlast (polyLeakyReLU α p) x) := fun c hc w ↦ by
  dsimp only [ffNet]
  have hsmul : ffUnpack dims (c • w) = fun l ↦ c • ffUnpack dims w l := by
    funext l; exact ffUnpack_smul dims c w l
  rw [hsmul, ffLayerAct_smul (ffUnpack dims w) x hc.le M le_rfl]
  simp [Real.rpow_natCast]

private noncomputable def coordCLM {N : ℕ} (idx : Fin N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  EuclideanSpace.proj idx

private lemma locallyLipschitz_smul_clm {E' F' : Type*} [NormedAddCommGroup E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {a : E' → ℝ} {v : E' → F'} (ha : LocallyLipschitz a) (hv : LocallyLipschitz v) :
    LocallyLipschitz (fun x ↦ a x • v x) := fun x ↦ by
  obtain ⟨Ka, ta, hta, hLa⟩ := ha x
  obtain ⟨Kv, tv, htv, hLv⟩ := hv x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hta htv)
  have ha_bdd : ∀ y ∈ ball x r, |a y| ≤ |a x| + (Ka : ℝ) * r := fun y hy ↦ by
    have h1 := hLa.dist_le_mul y (hball hy).1 x (hball (mem_ball_self hr)).1
    rw [Real.dist_eq, dist_eq_norm] at h1
    have hxy : ‖y - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    have h2 : |a y| - |a x| ≤ |a y - a x| := abs_sub_abs_le_abs_sub _ _
    have h3 : (Ka : ℝ) * ‖y - x‖ ≤ (Ka : ℝ) * r :=
      mul_le_mul_of_nonneg_left hxy.le Ka.coe_nonneg
    linarith
  have hv_bdd : ∀ y ∈ ball x r, ‖v y‖ ≤ ‖v x‖ + (Kv : ℝ) * r := fun y hy ↦ by
    have h1 := hLv.dist_le_mul y (hball hy).2 x (hball (mem_ball_self hr)).2
    rw [dist_eq_norm, dist_eq_norm] at h1
    have hxy : ‖y - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    have h2 : ‖v y‖ - ‖v x‖ ≤ ‖v y - v x‖ := norm_sub_norm_le _ _
    have h3 : (Kv : ℝ) * ‖y - x‖ ≤ (Kv : ℝ) * r :=
      mul_le_mul_of_nonneg_left hxy.le Kv.coe_nonneg
    linarith
  let M : ℝ := (|a x| + (Ka : ℝ) * r) * (Kv : ℝ) + (‖v x‖ + (Kv : ℝ) * r) * (Ka : ℝ)
  have hM : 0 ≤ M := by positivity
  refine ⟨⟨M, hM⟩, ball x r, ball_mem_nhds x hr, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsplit : a y • v y - a z • v z = a y • (v y - v z) + (a y - a z) • v z := by
    rw [smul_sub, sub_smul]; abel
  have hvyz : ‖v y - v z‖ ≤ (Kv : ℝ) * ‖y - z‖ := by
    simpa [dist_eq_norm] using hLv.dist_le_mul y (hball hy).2 z (hball hz).2
  have hayz : |a y - a z| ≤ (Ka : ℝ) * ‖y - z‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hLa.dist_le_mul y (hball hy).1 z (hball hz).1
  calc ‖a y • v y - a z • v z‖
      ≤ ‖a y • (v y - v z)‖ + ‖(a y - a z) • v z‖ := hsplit ▸ norm_add_le _ _
    _ = |a y| * ‖v y - v z‖ + |a y - a z| * ‖v z‖ := by simp [norm_smul]
    _ ≤ (|a x| + (Ka : ℝ) * r) * ((Kv : ℝ) * ‖y - z‖) +
          ((Ka : ℝ) * ‖y - z‖) * (‖v x‖ + (Kv : ℝ) * r) := by
        gcongr
        · exact ha_bdd y hy
        · exact hv_bdd z hz
    _ = M * ‖y - z‖ := by dsimp [M]; ring

private lemma locallyLipschitz_fin_sum_clm {E' F' ι : Type*} [PseudoMetricSpace E']
    [NormedAddCommGroup F'] (f : ι → E' → F') (s : Finset ι)
    (hf : ∀ i ∈ s, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ ↦ ⟨0, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def IsC1LocLipFDeriv {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ LocallyLipschitz (fun w ↦ fderiv ℝ f w)

private lemma isC1LocLipFDeriv_const {N : ℕ} (c : ℝ) :
    IsC1LocLipFDeriv (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) :=
  ⟨contDiff_const, fun _ ↦ ⟨0, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩⟩

private lemma isC1LocLipFDeriv_coord {N : ℕ} (idx : Fin N) :
    IsC1LocLipFDeriv (fun w : EuclideanSpace ℝ (Fin N) ↦ w idx) := by
  refine ⟨(coordCLM idx).contDiff, ?_⟩
  have hfd : (fun w ↦ fderiv ℝ (fun u : EuclideanSpace ℝ (Fin N) ↦ u idx) w) =
      fun _ ↦ coordCLM idx := by
    funext w; exact (coordCLM idx).hasFDerivAt.fderiv
  rw [hfd]
  exact fun _ ↦ ⟨0, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩

private lemma isC1LocLipFDeriv_mul {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsC1LocLipFDeriv f) (hg : IsC1LocLipFDeriv g) :
    IsC1LocLipFDeriv (fun w ↦ f w * g w) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  have hfd : (fun w ↦ fderiv ℝ (fun u ↦ f u * g u) w) =
      fun w ↦ f w • fderiv ℝ g w + g w • fderiv ℝ f w := by
    funext w
    have hdf := (hf.1.differentiable one_ne_zero w).hasFDerivAt
    have hdg := (hg.1.differentiable one_ne_zero w).hasFDerivAt
    exact (hdf.mul hdg).fderiv
  rw [hfd]
  exact (locallyLipschitz_smul_clm hf.1.locallyLipschitz hg.2).add
    (locallyLipschitz_smul_clm hg.1.locallyLipschitz hf.2)

private lemma isC1LocLipFDeriv_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ i ∈ s, IsC1LocLipFDeriv (f i)) :
    IsC1LocLipFDeriv (fun w ↦ ∑ i ∈ s, f i w) := by
  refine ⟨ContDiff.sum fun i hi ↦ (hf i hi).1, ?_⟩
  have hfd : (fun w ↦ fderiv ℝ (fun u ↦ ∑ i ∈ s, f i u) w) =
      fun w ↦ ∑ i ∈ s, fderiv ℝ (f i) w := by
    funext w
    exact (HasFDerivAt.fun_sum fun i hi ↦
      ((hf i hi).1.differentiable one_ne_zero w).hasFDerivAt).fderiv
  rw [hfd]
  exact locallyLipschitz_fin_sum_clm (fun i w ↦ fderiv ℝ (f i) w) s fun i hi ↦ (hf i hi).2

private lemma isC1LocLipFDeriv_comp {N : ℕ} {σ : ℝ → ℝ} (hσ_cd : ContDiff ℝ 1 σ)
    (hσ_lip : LocallyLipschitz (deriv σ)) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsC1LocLipFDeriv f) :
    IsC1LocLipFDeriv (fun w ↦ σ (f w)) := by
  refine ⟨hσ_cd.comp hf.1, ?_⟩
  have hfd : (fun w ↦ fderiv ℝ (fun u ↦ σ (f u)) w) =
      fun w ↦ deriv σ (f w) • fderiv ℝ f w := by
    funext w
    have hσ_d : HasDerivAt σ (deriv σ (f w)) (f w) :=
      (hσ_cd.differentiable one_ne_zero (f w)).hasDerivAt
    have hf_d : HasFDerivAt f (fderiv ℝ f w) w := (hf.1.differentiable one_ne_zero w).hasFDerivAt
    exact (hσ_d.comp_hasFDerivAt w hf_d).fderiv
  rw [hfd]
  exact locallyLipschitz_smul_clm (hσ_lip.comp hf.1.locallyLipschitz) hf.2

theorem ffLayerAct_contDiff_one {M : ℕ} {dims : Fin (M + 1) → ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ∀ (l : ℕ) (hl : l ≤ M) (i : Fin (dims ⟨l, Nat.lt_succ_of_le hl⟩)),
      ContDiff ℝ 1 (fun w ↦ ffLayerAct σ (ffUnpack dims w) x l hl i) := by
  intro l hl i
  induction l with
  | zero => exact contDiff_const
  | succ l' ih =>
      have hpre : ContDiff ℝ 1 (fun w ↦ ∑ r : Fin (dims ⟨l', by omega⟩),
          ffUnpack dims w ⟨l', by omega⟩ i r *
            ffLayerAct σ (ffUnpack dims w) x l' (Nat.le_of_succ_le hl) r) := by
        refine ContDiff.sum fun r _ ↦ ContDiff.mul ?_ (ih (Nat.le_of_succ_le hl) r)
        convert (coordCLM (ffIdxEquiv dims ⟨⟨l', by omega⟩, (i, r)⟩)).contDiff
        rfl
      by_cases hlt : l' + 1 < M
      · simp only [ffLayerAct_succ, hlt, ↓reduceIte]
        exact hσ.comp hpre
      · simp only [ffLayerAct_succ, hlt, ↓reduceIte]
        exact hpre

private lemma ffLayerAct_isC1LocLipFDeriv {M : ℕ} {dims : Fin (M + 1) → ℕ}
    {σ : ℝ → ℝ} (hσ_cd : ContDiff ℝ 1 σ) (hσ_lip : LocallyLipschitz (deriv σ))
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ∀ (l : ℕ) (hl : l ≤ M) (i : Fin (dims ⟨l, Nat.lt_succ_of_le hl⟩)),
      IsC1LocLipFDeriv (fun w ↦ ffLayerAct σ (ffUnpack dims w) x l hl i)
  | 0, _, _ => isC1LocLipFDeriv_const _
  | l' + 1, hl, i => by
      have ih : ∀ r, IsC1LocLipFDeriv (fun w ↦
          ffLayerAct σ (ffUnpack dims w) x l' (Nat.le_of_succ_le hl) r) :=
        fun r ↦ ffLayerAct_isC1LocLipFDeriv hσ_cd hσ_lip x l' (Nat.le_of_succ_le hl) r
      have hpre : IsC1LocLipFDeriv (fun w ↦ ∑ r : Fin (dims ⟨l', by omega⟩),
          ffUnpack dims w ⟨l', by omega⟩ i r *
            ffLayerAct σ (ffUnpack dims w) x l' (Nat.le_of_succ_le hl) r) := by
        refine isC1LocLipFDeriv_sum Finset.univ fun r _ ↦ isC1LocLipFDeriv_mul ?_ (ih r)
        simpa only [ffUnpack, Matrix.of_apply] using
          isC1LocLipFDeriv_coord (ffIdxEquiv dims ⟨⟨l', by omega⟩, (i, r)⟩)
      by_cases hlt : l' + 1 < M
      · simpa only [ffLayerAct, hlt, ↓reduceIte] using isC1LocLipFDeriv_comp hσ_cd hσ_lip hpre
      · simpa only [ffLayerAct, hlt, ↓reduceIte] using hpre

theorem ffNet_contDiff_one {M : ℕ} {dims : Fin (M + 1) → ℕ}
    (hlast : dims (Fin.last M) = 1) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ContDiff ℝ 1 (ffNet hlast σ x) :=
  ffLayerAct_contDiff_one hσ x M le_rfl _

theorem ffNet_grad_locallyLipschitz {M : ℕ} {dims : Fin (M + 1) → ℕ}
    (hlast : dims (Fin.last M) = 1) {σ : ℝ → ℝ} (hσ_cd : ContDiff ℝ 1 σ)
    (hσ_lip : LocallyLipschitz (deriv σ)) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    LocallyLipschitz (fun w ↦ ∇ (ffNet hlast σ x) w) := by
  have hcl := ffLayerAct_isC1LocLipFDeriv hσ_cd hσ_lip x M le_rfl
    ⟨0, by simpa [Fin.last] using hlast.symm ▸ zero_lt_one⟩
  let toDualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (ffTotalDim dims)))).symm
  have hgrad_eq : (fun w ↦ ∇ (ffNet hlast σ x) w) =
      fun w ↦ toDualInv (fderiv ℝ (ffNet hlast σ x) w) := by
    funext w
    dsimp only [toDualInv]
    rw [← toDual_gradient]
    exact (LinearIsometryEquiv.symm_apply_apply _ _).symm
  rw [hgrad_eq]
  exact toDualInv.toContinuousLinearEquiv.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
    hcl.2

/-- Full `IsPosHomogNetwork` instance for an $M$-layer feed-forward network ($M \ge 2$) with
polynomial Leaky ReLU activation $\sigma(z) = \max(z, \alpha z)^p$ ($p \ge 2$, or $p = 1$ and
$\alpha = 1$). -/
theorem ffNet_isPosHomogNetwork {M : ℕ} {dims : Fin (M + 1) → ℕ} (hM : 2 ≤ M)
    (hlast : dims (Fin.last M) = 1) (α : ℝ) {p : ℕ}
    (hp : 2 ≤ p ∨ (p = 1 ∧ α = 1)) :
    IsPosHomogNetwork (fun x w ↦ ffNet hlast (polyLeakyReLU α p) x w) (ffHomogDeg M p) where
  deg_ge_two := by
    norm_cast
    exact two_le_ffHomogDeg hM (by rcases hp with hp2 | ⟨rfl, _⟩ <;> omega)
  posHomog x := ffNet_posHomog (by omega) hlast α p x
  differentiable x :=
    (ffNet_contDiff_one hlast (polyLeakyReLU_contDiff_one hp) x).differentiable one_ne_zero
  locallyLipschitz_grad x :=
    ffNet_grad_locallyLipschitz hlast (polyLeakyReLU_contDiff_one hp)
      (polyLeakyReLU_deriv_locallyLipschitz hp) x

end FeedForwardArchitecture

end Papers.arxiv_2502_15952
