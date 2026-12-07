module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ToricTopology.PolytopeCorners
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2503_00446.FacetCollarDefs
public import Papers.arxiv_2503_00446.PolytopeCollars

import Papers.arxiv_2503_00446.PolytopeCollarFields
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gaifullin Rescaling Diffeomorphism and Multi-Collar Peeling (`arXiv:2503.00446`, Prop. 3.5)

Formalizes the 1D smooth rescaling maps (`collarSqrtMap`, `collarSqrtInv`, `collarSquareMap`),
multi-collar peeling (`peelCollar`), and the global two-sided inverse pair `gaifullinForward` and
`gaifullinInverse` on any compact simple $H$-polytope `P`, together with ambient $C^\infty$ local
extensions around every point in linear and quadratic vertex coordinates.

## Formalization notes

None in Proposition 3.5.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

section Rescaling1D

/-- Smooth 1D rescaling map `η` equal to `t` near `0` (`t ≤ δ / 10`) and `√t` for `t ≥ δ / 2`.
-/
def collarSqrtMap (δ t : ℝ) : ℝ :=
  if t ≤ δ / 20 then t
  else
    (1 - Real.smoothTransition ((t - δ / 10) / (δ / 2 - δ / 10))) * t +
      Real.smoothTransition ((t - δ / 10) / (δ / 2 - δ / 10)) * Real.sqrt t

lemma collarSqrtMap_def (δ : ℝ) :
    collarSqrtMap δ = fun t ↦
      if t ≤ δ / 20 then t
      else
        (1 - Real.smoothTransition ((t - δ / 10) / (δ / 2 - δ / 10))) * t +
          Real.smoothTransition ((t - δ / 10) / (δ / 2 - δ / 10)) * Real.sqrt t := by
  rfl

lemma collarSqrtMap_apply (δ t : ℝ) :
    collarSqrtMap δ t =
      if t ≤ δ / 20 then t
      else
        (1 - Real.smoothTransition ((t - δ / 10) / (δ / 2 - δ / 10))) * t +
          Real.smoothTransition ((t - δ / 10) / (δ / 2 - δ / 10)) * Real.sqrt t := by
  rfl

private lemma collarSqrtMap_eq_formula {δ t : ℝ} (_hδ : 0 < δ) (ht : δ / 20 < t) :
    collarSqrtMap δ t =
      (1 - Real.smoothTransition ((t - δ / 10) / (δ / 2 - δ / 10))) * t +
        Real.smoothTransition ((t - δ / 10) / (δ / 2 - δ / 10)) * Real.sqrt t := by
  rw [collarSqrtMap_apply, ite_eq_right_iff]
  intro h
  exact absurd h (not_le.mpr ht)

theorem collarSqrtMap_eq_self_of_le {δ t : ℝ} (_hδ : 0 < δ) (ht : t ≤ δ / 10) :
    collarSqrtMap δ t = t := by
  rw [collarSqrtMap_apply]
  split_ifs with h
  · rfl
  · have hden : 0 < δ / 2 - δ / 10 := by linarith
    have hnonpos : (t - δ / 10) / (δ / 2 - δ / 10) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hden.le
    rw [Real.smoothTransition.zero_of_nonpos hnonpos]; ring

theorem collarSqrtMap_eq_sqrt_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : δ / 2 ≤ t) :
    collarSqrtMap δ t = Real.sqrt t := by
  rw [collarSqrtMap_eq_formula hδ (by linarith)]
  have hden : 0 < δ / 2 - δ / 10 := by linarith
  have hone : 1 ≤ (t - δ / 10) / (δ / 2 - δ / 10) := (one_le_div hden).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hone]; ring

@[simp]
theorem collarSqrtMap_zero {δ : ℝ} (hδ : 0 < δ) : collarSqrtMap δ 0 = 0 :=
  collarSqrtMap_eq_self_of_le hδ (by linarith)

theorem collarSqrtMap_nonneg {δ t : ℝ} (_hδ : 0 < δ) (ht : 0 ≤ t) : 0 ≤ collarSqrtMap δ t := by
  rw [collarSqrtMap_apply]
  split_ifs
  · exact ht
  · have h0 := Real.smoothTransition.nonneg ((t - δ / 10) / (δ / 2 - δ / 10))
    have h1 := Real.smoothTransition.le_one ((t - δ / 10) / (δ / 2 - δ / 10))
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) ht) (mul_nonneg h0 (Real.sqrt_nonneg t))

theorem contDiff_collarSqrtMap {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (collarSqrtMap δ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (δ / 10) with ht | ht
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds ht] with x hx
    exact collarSqrtMap_eq_self_of_le hδ (le_of_lt hx)
  · have ht20 : δ / 20 < t := by linarith
    have hu : ContDiff ℝ ∞ (fun x : ℝ ↦ (x - δ / 10) / (δ / 2 - δ / 10)) :=
      (contDiff_id.sub contDiff_const).div_const _
    have hα : ContDiff ℝ ∞
        (fun x : ℝ ↦ Real.smoothTransition ((x - δ / 10) / (δ / 2 - δ / 10))) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hu
    have hsqrt : ContDiffAt ℝ ∞ Real.sqrt t := Real.contDiffAt_sqrt (by linarith)
    have hform : ContDiffAt ℝ ∞ (fun x : ℝ ↦
        (1 - Real.smoothTransition ((x - δ / 10) / (δ / 2 - δ / 10))) * x +
          Real.smoothTransition ((x - δ / 10) / (δ / 2 - δ / 10)) * Real.sqrt x) t :=
      (((contDiff_const.sub hα).contDiffAt).mul contDiffAt_id).add (hα.contDiffAt.mul hsqrt)
    refine hform.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht20] with x hx
    exact collarSqrtMap_eq_formula hδ hx

theorem deriv_collarSqrtMap_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) (t : ℝ) :
    0 < deriv (collarSqrtMap δ) t := by
  rcases lt_or_ge t (δ / 10) with ht | ht10
  · have heq : collarSqrtMap δ =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with x hx
      exact collarSqrtMap_eq_self_of_le hδ₀ hx.le
    rw [heq.deriv_eq, deriv_id']
    exact zero_lt_one
  · rcases lt_or_ge (δ / 2) t with ht5 | ht5
    · have heq : collarSqrtMap δ =ᶠ[𝓝 t] Real.sqrt := by
        filter_upwards [isOpen_Ioi.mem_nhds ht5] with x hx
        exact collarSqrtMap_eq_sqrt_of_ge hδ₀ hx.le
      rw [heq.deriv_eq, (Real.hasDerivAt_sqrt (by linarith)).deriv]
      have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
      positivity
    · have ht20 : δ / 20 < t := by linarith
      have ht_lt1 : t < 1 := by linarith
      let u : ℝ → ℝ := fun x ↦ (x - δ / 10) / (δ / 2 - δ / 10)
      have hden : 0 < δ / 2 - δ / 10 := by linarith
      have hu : HasDerivAt u (1 / (δ / 2 - δ / 10)) t := ((hasDerivAt_id t).sub_const _).div_const _
      have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u t)) (u t) :=
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
      have hα : HasDerivAt (fun x ↦ Real.smoothTransition (u x))
          (deriv Real.smoothTransition (u t) * (1 / (δ / 2 - δ / 10))) t := hst.comp t hu
      have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t :=
        Real.hasDerivAt_sqrt (by linarith)
      have hform : HasDerivAt (fun x ↦ (1 - Real.smoothTransition (u x)) * x +
          Real.smoothTransition (u x) * Real.sqrt x)
          ((-(deriv Real.smoothTransition (u t) * (1 / (δ / 2 - δ / 10)))) * t +
            (1 - Real.smoothTransition (u t)) * 1 +
            ((deriv Real.smoothTransition (u t) * (1 / (δ / 2 - δ / 10))) * Real.sqrt t +
              Real.smoothTransition (u t) * (1 / (2 * Real.sqrt t)))) t :=
        ((hα.const_sub 1).mul (hasDerivAt_id t)).add (hα.mul hsqrt)
      have heq : collarSqrtMap δ =ᶠ[𝓝 t] fun x ↦
          (1 - Real.smoothTransition (u x)) * x + Real.smoothTransition (u x) * Real.sqrt x := by
        filter_upwards [isOpen_Ioi.mem_nhds ht20] with x hx
        exact collarSqrtMap_eq_formula hδ₀ hx
      rw [heq.deriv_eq, hform.deriv]
      have hst_nn : 0 ≤ deriv Real.smoothTransition (u t) :=
        Real.smoothTransition.monotone.deriv_nonneg
      have hα_nn : 0 ≤ Real.smoothTransition (u t) := Real.smoothTransition.nonneg (u t)
      have hα_le1 : Real.smoothTransition (u t) ≤ 1 := Real.smoothTransition.le_one (u t)
      have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
      have hsqrt_lt1 : Real.sqrt t < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
      have ht_lt_sqrt : t < Real.sqrt t := by
        calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt (by linarith)).symm
          _ < Real.sqrt t * 1 := mul_lt_mul_of_pos_left hsqrt_lt1 hsqrt_pos
          _ = Real.sqrt t := mul_one _
      have hterm1 : 0 ≤ deriv Real.smoothTransition (u t) * (1 / (δ / 2 - δ / 10)) *
          (Real.sqrt t - t) :=
        mul_nonneg (mul_nonneg hst_nn (by positivity)) (sub_nonneg.mpr ht_lt_sqrt.le)
      have hterm2 : 0 < (1 - Real.smoothTransition (u t)) +
          Real.smoothTransition (u t) * (1 / (2 * Real.sqrt t)) := by
        by_cases h0 : Real.smoothTransition (u t) = 0
        · simp [h0]
        · have hpos : 0 < Real.smoothTransition (u t) := lt_of_le_of_ne hα_nn (Ne.symm h0)
          have : 0 < Real.smoothTransition (u t) * (1 / (2 * Real.sqrt t)) := by positivity
          linarith
      linarith

theorem strictMono_collarSqrtMap {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    StrictMono (collarSqrtMap δ) :=
  strictMono_of_deriv_pos (deriv_collarSqrtMap_pos hδ₀ hδ₁)

theorem collarSqrtMap_surjective {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    Function.Surjective (collarSqrtMap δ) := by
  intro y
  let a : ℝ := min y 0
  let b : ℝ := max ((|y| + 1) ^ 2) 1
  have hab : a ≤ b := le_trans (min_le_right y 0) (le_trans zero_le_one (le_max_right _ _))
  have ha : collarSqrtMap δ a ≤ y := by
    rw [collarSqrtMap_eq_self_of_le hδ₀ (le_trans (min_le_right y 0) (by linarith))]
    exact min_le_left y 0
  have hb : y ≤ collarSqrtMap δ b := by
    have hb1 : 1 ≤ b := le_max_right _ _
    rw [collarSqrtMap_eq_sqrt_of_ge hδ₀ (by linarith)]
    have hsq : |y| + 1 ≤ Real.sqrt b :=
      (Real.sqrt_sq (by positivity : 0 ≤ |y| + 1)) ▸ Real.sqrt_le_sqrt (le_max_left _ _)
    linarith [le_abs_self y]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab
    (contDiff_collarSqrtMap hδ₀).continuous.continuousOn ⟨ha, hb⟩
  exact ⟨t, ht⟩

/-- Global inverse of `collarSqrtMap δ`. -/
def collarSqrtInv (δ : ℝ) : ℝ → ℝ := Function.invFun (collarSqrtMap δ)

lemma collarSqrtInv_def (δ : ℝ) :
    collarSqrtInv δ = Function.invFun (collarSqrtMap δ) := by rfl

theorem collarSqrtInv_collarSqrtMap {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) (t : ℝ) :
    collarSqrtInv δ (collarSqrtMap δ t) = t :=
  Function.leftInverse_invFun (strictMono_collarSqrtMap hδ₀ hδ₁).injective t

theorem collarSqrtMap_collarSqrtInv {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) (s : ℝ) :
    collarSqrtMap δ (collarSqrtInv δ s) = s :=
  Function.rightInverse_invFun (collarSqrtMap_surjective hδ₀ hδ₁) s

theorem strictMono_collarSqrtInv {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    StrictMono (collarSqrtInv δ) := by
  intro a b hab
  by_contra hle
  have hba := (strictMono_collarSqrtMap hδ₀ hδ₁).monotone (not_lt.mp hle)
  rw [collarSqrtMap_collarSqrtInv hδ₀ hδ₁, collarSqrtMap_collarSqrtInv hδ₀ hδ₁] at hba
  linarith

theorem contDiff_collarSqrtInv {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    ContDiff ℝ ∞ (collarSqrtInv δ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let x := collarSqrtInv δ y
  have hf : ContDiffAt ℝ ∞ (collarSqrtMap δ) x := (contDiff_collarSqrtMap hδ₀).contDiffAt
  have hd_pos : 0 < deriv (collarSqrtMap δ) x := deriv_collarSqrtMap_pos hδ₀ hδ₁ x
  have hd : HasDerivAt (collarSqrtMap δ) (deriv (collarSqrtMap δ) x) x :=
    ((contDiff_collarSqrtMap hδ₀).differentiable (by simp) x).hasDerivAt
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
    (deriv (collarSqrtMap δ) x • ContinuousLinearMap.id ℝ ℝ)
    ((deriv (collarSqrtMap δ) x)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun v ↦ by simp [← mul_assoc, inv_mul_cancel₀ hd_pos.ne'])
    (fun v ↦ by simp [← mul_assoc, mul_inv_cancel₀ hd_pos.ne'])
  have hf' : HasFDerivAt (collarSqrtMap δ) (L : ℝ →L[ℝ] ℝ) x := by
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [L, mul_comm]
  have hloc := hf.to_localInverse hf' (by simp)
  have heq : collarSqrtInv δ =ᶠ[𝓝 (collarSqrtMap δ x)] hf.localInverse hf' (by simp) :=
    (hf.hasStrictFDerivAt hf' (by simp)).localInverse_unique
      (Eventually.of_forall (collarSqrtInv_collarSqrtMap hδ₀ hδ₁))
  have hy_eq : collarSqrtMap δ x = y := collarSqrtMap_collarSqrtInv hδ₀ hδ₁ y
  rw [hy_eq] at hloc heq
  exact hloc.congr_of_eventuallyEq heq

/-- Global homeomorphism `ℝ ≃ₜ ℝ` induced by `collarSqrtMap δ` and `collarSqrtInv δ`. -/
def collarSqrtEquiv {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) : ℝ ≃ₜ ℝ where
  toFun := collarSqrtMap δ
  invFun := collarSqrtInv δ
  left_inv := collarSqrtInv_collarSqrtMap hδ₀ hδ₁
  right_inv := collarSqrtMap_collarSqrtInv hδ₀ hδ₁
  continuous_toFun := (contDiff_collarSqrtMap hδ₀).continuous
  continuous_invFun := (contDiff_collarSqrtInv hδ₀ hδ₁).continuous

theorem collarSqrtInv_zero {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    collarSqrtInv δ 0 = 0 := by
  simpa [collarSqrtMap_zero hδ₀] using collarSqrtInv_collarSqrtMap hδ₀ hδ₁ 0

theorem collarSqrtInv_nonneg {δ s : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) (hs : 0 ≤ s) :
    0 ≤ collarSqrtInv δ s := by
  simpa [collarSqrtInv_zero hδ₀ hδ₁] using (strictMono_collarSqrtInv hδ₀ hδ₁).monotone hs

theorem collarSqrtInv_eq_self_of_le {δ s : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hs : s ≤ δ / 10) : collarSqrtInv δ s = s := by
  conv_lhs => rw [← collarSqrtMap_eq_self_of_le hδ₀ hs]
  exact collarSqrtInv_collarSqrtMap hδ₀ hδ₁ s

theorem collarSqrtInv_eq_sq_of_ge {δ s : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hs : Real.sqrt (δ / 2) ≤ s) : collarSqrtInv δ s = s ^ 2 := by
  have hs_nn : 0 ≤ s := le_trans (Real.sqrt_nonneg _) hs
  have hsq : δ / 2 ≤ s ^ 2 := by
    calc δ / 2 = (Real.sqrt (δ / 2)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ s ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (δ / 2)]) hs
  have hmap : collarSqrtMap δ (s ^ 2) = s := by
    rw [collarSqrtMap_eq_sqrt_of_ge hδ₀ hsq, Real.sqrt_sq hs_nn]
  conv_lhs => rw [← hmap]
  exact collarSqrtInv_collarSqrtMap hδ₀ hδ₁ (s ^ 2)

/-- Smooth 1D rescaling map `ξ(t) = (η(t))²` equal to `t²` for `t ≤ δ / 10` and `t` for
`t ≥ δ / 2`. -/
def collarSquareMap (δ t : ℝ) : ℝ := (collarSqrtMap δ t) ^ 2

lemma collarSquareMap_def (δ : ℝ) :
    collarSquareMap δ = fun t ↦ (collarSqrtMap δ t) ^ 2 := by rfl

lemma collarSquareMap_apply (δ t : ℝ) :
    collarSquareMap δ t = (collarSqrtMap δ t) ^ 2 := by rfl

theorem contDiff_collarSquareMap {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (collarSquareMap δ) := by
  rw [collarSquareMap_def]
  exact (contDiff_collarSqrtMap hδ).pow 2

theorem collarSquareMap_eq_sq_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ / 10) :
    collarSquareMap δ t = t ^ 2 := by
  rw [collarSquareMap_apply, collarSqrtMap_eq_self_of_le hδ ht]

theorem collarSquareMap_eq_self_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : δ / 2 ≤ t) :
    collarSquareMap δ t = t := by
  rw [collarSquareMap_apply, collarSqrtMap_eq_sqrt_of_ge hδ ht, Real.sq_sqrt (by linarith)]

theorem sqrt_collarSquareMap_of_nonneg {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    Real.sqrt (collarSquareMap δ t) = collarSqrtMap δ t := by
  rw [collarSquareMap_apply, Real.sqrt_sq (collarSqrtMap_nonneg hδ ht)]

theorem collarSquareMap_le_of_nonneg {δ t : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ δ / 2) : collarSquareMap δ t ≤ t := by
  have ht_le1 : t ≤ 1 := by linarith
  have hsqrt_le : t ≤ Real.sqrt t := by
    calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht0).symm
      _ ≤ 1 * Real.sqrt t := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr ht_le1)
          (Real.sqrt_nonneg t)
      _ = Real.sqrt t := one_mul _
  have hη_le : collarSqrtMap δ t ≤ Real.sqrt t := by
    rw [collarSqrtMap_apply]
    split_ifs
    · exact hsqrt_le
    · have h0 := Real.smoothTransition.nonneg ((t - δ / 10) / (δ / 2 - δ / 10))
      have h1 := Real.smoothTransition.le_one ((t - δ / 10) / (δ / 2 - δ / 10))
      calc (1 - Real.smoothTransition ((t - δ / 10) / (δ / 2 - δ / 10))) * t +
            Real.smoothTransition ((t - δ / 10) / (δ / 2 - δ / 10)) * Real.sqrt t
          ≤ (1 - Real.smoothTransition ((t - δ / 10) / (δ / 2 - δ / 10))) * Real.sqrt t +
              Real.smoothTransition ((t - δ / 10) / (δ / 2 - δ / 10)) * Real.sqrt t := by
            gcongr
        _ = Real.sqrt t := by ring
  rw [collarSquareMap_apply]
  calc (collarSqrtMap δ t) ^ 2 ≤ (Real.sqrt t) ^ 2 :=
      sq_le_sq' (by linarith [collarSqrtMap_nonneg hδ₀ ht0, Real.sqrt_nonneg t]) hη_le
    _ = t := Real.sq_sqrt ht0

end Rescaling1D

section GaifullinData

/-- Bundled consistent collar system, dual-slack vector fields, ambient inverses, and two-scale
thresholds `(δstar, δ₀)` on a compact simple $H$-polytope `P`. -/
structure GaifullinCollarData {F : Type*} [Fintype F] {n : ℕ} (P : GeomHPolytope F n) where
  /-- Uniform collar width of the consistent collar system. -/
  δ : ℝ
  /-- Facet collar family `φ f : ℝⁿ → ℝ → ℝⁿ`. -/
  φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ)
  hsys : IsConsistentCollarSystem P δ φ
  /-- Ambient open neighborhood of `P.facet f` on which `φ f` is `C^∞`. -/
  U : F → Set (Fin n → ℝ)
  /-- Ambient open neighborhood of `P.facet f` carrying the smooth inverse `ψ f`. -/
  Ω : F → Set (Fin n → ℝ)
  /-- Ambient smooth inverse `(x, t)` of `φ f` on `Ω f`. -/
  ψ : F → (Fin n → ℝ) → (Fin n → ℝ) × ℝ
  /-- Coherent dual-slack vector fields `e σ g` along face strata. -/
  e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ)
  /-- Common collar slack threshold `δ₀ ≤ min δ (1 / 2)`. -/
  δ₀ : ℝ
  /-- Inner peeling threshold `δstar < δ₀ / 2`. -/
  δstar : ℝ
  /-- Uniform norm bound on the vector fields `e σ g x`. -/
  M_e : ℝ
  /-- Uniform norm bound on the facet normals `P.normal g`. -/
  N_max : ℝ
  δ₀_pos : 0 < δ₀
  δ₀_le : δ₀ ≤ min δ (1 / 2)
  δstar_pos : 0 < δstar
  δstar_lt : δstar < δ₀ / 2
  M_e_pos : 0 < M_e
  N_max_pos : 0 < N_max
  U_open : ∀ f, IsOpen (U f)
  facet_sub_U : ∀ f, P.facet f ⊆ U f
  φ_contDiffOn : ∀ f, ContDiffOn ℝ ∞ (Function.uncurry (φ f)) (U f ×ˢ Ioo (-δ) δ)
  Ω_open : ∀ f, IsOpen (Ω f)
  facet_sub_Ω : ∀ f, P.facet f ⊆ Ω f
  φ_image : ∀ f, Function.uncurry (φ f) '' (P.facet f ×ˢ Ico 0 δ) = Ω f ∩ P.carrier
  ψ_contDiffOn : ∀ f, ContDiffOn ℝ ∞ (ψ f) (Ω f)
  ψ_mapsTo : ∀ f, Set.MapsTo (ψ f) (Ω f ∩ P.carrier) (P.facet f ×ˢ Ico 0 δ)
  ψ_left : ∀ f, ∀ x ∈ P.facet f, ∀ t ∈ Ico 0 δ, ψ f (φ f x t) = (x, t)
  ψ_right : ∀ f, ∀ y ∈ Ω f ∩ P.carrier, Function.uncurry (φ f) (ψ f y) = y
  mem_Ω_of_slack_lt : ∀ f y, y ∈ P.carrier → P.slack y f < δ₀ → y ∈ Ω f
  ψ_snd_eq_slack : ∀ f y, y ∈ Ω f ∩ P.carrier → (ψ f y).2 = P.slack y f
  slack_ψ_fst_eq : ∀ f g y, y ∈ P.carrier → P.slack y f < δ₀ → P.slack y g < δ₀ →
    g ≠ f → P.slack (ψ f y).1 g = P.slack y g
  multiCollar_eq : ∀ {k : ℕ} (ι : Fin k ↪ F) (σ : Finset F), σ ∈ P.geomNerve →
    (∀ s, ι s ∈ σ) → ∀ x ∈ P.faceSet σ, ∀ t : Fin k → ℝ, (∀ s, t s ∈ Ico 0 δ) →
    multiCollar φ ι x t = x + ∑ s : Fin k, t s • e σ (ι s) x
  slack_multiCollar_mem : ∀ (σ : Finset F), σ ∈ P.geomNerve → ∀ x ∈ P.faceSet σ,
    ∀ r : F → ℝ, (∀ f ∈ σ, r f ∈ Ico 0 δ) → ∀ f ∈ σ,
    P.slack (x + ∑ g ∈ σ, r g • e σ g x) f = r f
  e_norm_le : ∀ σ ∈ P.geomNerve, ∀ g ∈ σ, ∀ x ∈ P.faceSet σ, ‖e σ g x‖ ≤ M_e
  normal_norm_le : ∀ g : F, ‖P.normal g‖ ≤ N_max
  scale_bound : (n : ℝ) * (Fintype.card F : ℝ) * N_max * M_e * (δstar / 2) < δ₀ / 8

private lemma singleton_mem_geomNerve' {F : Type*} {n : ℕ} [Fintype F]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) (f : F) :
    ({f} : Finset F) ∈ P.geomNerve := by
  classical
  obtain ⟨x, hxP, hx_act⟩ := hP.irredundant f
  have hf_act : f ∈ P.activeFacets x := by rw [hx_act]; exact Finset.mem_singleton_self f
  exact GeomHPolytope.mem_geomNerve_iff.mpr ⟨x, by
    rw [GeomHPolytope.faceSet_singleton, GeomHPolytope.mem_facet_iff]
    exact ⟨hxP, GeomHPolytope.mem_activeFacets_iff.mp hf_act⟩⟩

private lemma abs_dotProduct_le' {n : ℕ} (u v : Fin n → ℝ) :
    |u ⬝ᵥ v| ≤ (n : ℝ) * ‖u‖ * ‖v‖ := by
  calc |u ⬝ᵥ v| ≤ ∑ i : Fin n, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
        (abs_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖u‖ * ‖v‖ := by simp [mul_assoc]

/-- Any compact simple $H$-polytope `P` admits a `GaifullinCollarData P`. -/
theorem exists_gaifullinCollarData {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) :
    Nonempty (GaifullinCollarData P) := by
  classical
  obtain ⟨δ, φ, hsys, _hdec, V, e, η, hcoh, hφ_eq, hmulti⟩ :=
    exists_consistentCollarSystem_with_fields hP
  have hcol := fun f : F ↦ (hsys.isCollar f).ambient_smooth_inverse
  choose U Ω ψ hU_op hU_sub hφ_diff hΩ_op hΩ_sub himg hψ_diff hψ_maps hleft hright using hcol
  have hε_ex : ∀ f : F, ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ P.carrier, P.slack y f ≤ ε → y ∈ Ω f :=
    fun f ↦ exists_pos_slack_le_imp_mem_open hP.isCompact (hΩ_op f) f fun y hyP hle ↦ by
      have h0 : P.slack y f = 0 :=
        le_antisymm hle (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hyP f)
      rw [GeomHPolytope.slack_apply, sub_eq_zero, eq_comm] at h0
      exact hΩ_sub f (GeomHPolytope.mem_facet_iff.mpr ⟨hyP, h0⟩)
  choose ε₁ hε₁_pos hε₁_mem using hε_ex
  have hMe_ex : ∀ p : Finset F × F, ∃ M : ℝ, 0 < M ∧
      (p.1 ∈ P.geomNerve → p.2 ∈ p.1 → ∀ x ∈ P.faceSet p.1, ‖e p.1 p.2 x‖ ≤ M) := by
    rintro ⟨σ, g⟩
    by_cases hcond : σ ∈ P.geomNerve ∧ g ∈ σ
    · have hcard : 1 ≤ σ.card := Finset.card_pos.mpr ⟨g, hcond.2⟩
      obtain ⟨O, M, _, hKO, _, hM_pos, hM_bnd⟩ := exists_open_norm_bound_of_compact
        (hP.isCompact_faceSet σ) (hcoh.open_nhd σ hcond.1 hcard)
        (hcoh.face_subset σ hcond.1 hcard)
        (hcoh.contDiff σ hcond.1 hcard g hcond.2).continuousOn
      exact ⟨M, hM_pos, fun _ _ x hx ↦ hM_bnd x (hKO hx)⟩
    · exact ⟨1, one_pos, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hcond⟩
  choose Mp hMp_pos hMp_bnd using hMe_ex
  let M_e : ℝ := ∑ p : Finset F × F, Mp p + 1
  have hMe_pos : 0 < M_e := by
    have : 0 ≤ ∑ p : Finset F × F, Mp p := Finset.sum_nonneg fun p _ ↦ (hMp_pos p).le
    linarith
  have he_bnd : ∀ σ ∈ P.geomNerve, ∀ g ∈ σ, ∀ x ∈ P.faceSet σ, ‖e σ g x‖ ≤ M_e :=
    fun σ hσ g hg x hx ↦ by
      have h1 := hMp_bnd (σ, g) hσ hg x hx
      have h2 : Mp (σ, g) ≤ ∑ p : Finset F × F, Mp p :=
        Finset.single_le_sum (fun p _ ↦ (hMp_pos p).le) (Finset.mem_univ (σ, g))
      linarith
  let N_max : ℝ := ∑ g : F, ‖P.normal g‖ + 1
  have hNmax_pos : 0 < N_max := by
    have : 0 ≤ ∑ g : F, ‖P.normal g‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hnorm_bnd : ∀ g : F, ‖P.normal g‖ ≤ N_max := fun g ↦ by
    have := Finset.single_le_sum (fun h _ ↦ norm_nonneg (P.normal h)) (Finset.mem_univ g)
    linarith
  let K_scale : ℝ := 2 * (1 + (n : ℝ) * N_max * M_e)
  have hKscale_pos : 0 < K_scale := by positivity
  let b_fac : F → ℝ := fun f ↦ min (ε₁ f) (η {f} / K_scale)
  have hb_fac_pos : ∀ f : F, 0 < b_fac f := fun f ↦
    lt_min (hε₁_pos f) (div_pos (hcoh.eta_pos {f} (singleton_mem_geomNerve' hP f) (by simp))
      hKscale_pos)
  let δ₀ : ℝ :=
    if hF : (Finset.univ : Finset F).Nonempty then
      min (min δ (1 / 2)) (Finset.univ.inf' hF b_fac)
    else min δ (1 / 2)
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]; split_ifs with hF
    · exact lt_min (lt_min hsys.delta_pos (by norm_num))
        ((Finset.lt_inf'_iff _).mpr fun f _ ↦ hb_fac_pos f)
    · exact lt_min hsys.delta_pos (by norm_num)
  have hδ₀_le : δ₀ ≤ min δ (1 / 2) := by
    dsimp only [δ₀]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hδ₀_bfac : ∀ f : F, δ₀ ≤ b_fac f := fun f ↦ by
    dsimp only [δ₀]; split_ifs with hF
    · exact (min_le_right _ _).trans (Finset.inf'_le b_fac (Finset.mem_univ f))
    · exact False.elim (hF ⟨f, Finset.mem_univ f⟩)
  let C_bnd : ℝ := (n : ℝ) * (Fintype.card F : ℝ) * N_max * M_e + 1
  have hCbnd_pos : 0 < C_bnd := by positivity
  let δstar : ℝ := δ₀ / (8 * C_bnd)
  have hδstar_pos : 0 < δstar := div_pos hδ₀_pos (by positivity)
  have hδstar_lt : δstar < δ₀ / 2 := by
    have h1 : (2 : ℝ) < 8 * C_bnd := by
      dsimp only [C_bnd]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (Fintype.card F : ℝ) * N_max * M_e by positivity]
    exact div_lt_div_of_pos_left hδ₀_pos (by norm_num) h1
  have hmem_Ω : ∀ f y, y ∈ P.carrier → P.slack y f < δ₀ → y ∈ Ω f := by
    intro f y hyP hlt
    exact hε₁_mem f y hyP (hlt.le.trans ((hδ₀_bfac f).trans (min_le_left _ _)))
  have hψ_snd : ∀ f y, y ∈ Ω f ∩ P.carrier → (ψ f y).2 = P.slack y f := by
    intro f y hy
    obtain ⟨hx_fac, ht_ico⟩ := hψ_maps f hy
    have hy_eq : φ f (ψ f y).1 (ψ f y).2 = y := hright f y hy
    have hdot : P.normal f ⬝ᵥ e {f} f (ψ f y).1 = -1 := by
      simpa using hcoh.dual {f} (singleton_mem_geomNerve' hP f) (by simp) (ψ f y).1
        (hcoh.face_subset {f} (singleton_mem_geomNerve' hP f) (by simp)
          ((GeomHPolytope.faceSet_singleton P f).symm ▸ hx_fac))
        f (Finset.mem_singleton_self f) f (Finset.mem_singleton_self f)
    have hsl0 : P.slack (ψ f y).1 f = 0 := by
      rw [GeomHPolytope.slack_apply, (GeomHPolytope.mem_facet_iff.mp hx_fac).2, sub_self]
    have hsy :
        P.slack y f = P.slack (ψ f y).1 f - (ψ f y).2 * (P.normal f ⬝ᵥ e {f} f (ψ f y).1) := by
      conv_lhs => rw [← hy_eq, hφ_eq f (ψ f y).1 (ψ f y).2]
      rw [GeomHPolytope.slack_apply, dotProduct_add, ← sub_sub, ← GeomHPolytope.slack_apply,
        dotProduct_smul, smul_eq_mul]
    rw [hdot, hsl0] at hsy
    linarith
  have hslack_fst : ∀ f g y, y ∈ P.carrier → P.slack y f < δ₀ → P.slack y g < δ₀ →
      g ≠ f → P.slack (ψ f y).1 g = P.slack y g := by
    intro f g y hyP hf_lt hg_lt hgf
    have hyf : y ∈ Ω f ∩ P.carrier := ⟨hmem_Ω f y hyP hf_lt, hyP⟩
    have hyg : y ∈ Ω g ∩ P.carrier := ⟨hmem_Ω g y hyP hg_lt, hyP⟩
    have hy_in : y ∈ ⋂ h ∈ ({f, g} : Finset F),
        Function.uncurry (φ h) '' (P.facet h ×ˢ Ico 0 δ) := by
      refine Set.mem_iInter₂.mpr fun h hh ↦ ?_
      rcases Finset.mem_insert.mp hh with heq | hh'
      · rw [heq, himg f]; exact hyf
      · rw [Finset.mem_singleton.mp hh', himg g]; exact hyg
    have hfg_nerve : insert g {f} ∈ P.geomNerve := by
      rw [show insert g ({f} : Finset F) = {f, g} from Finset.pair_comm g f]
      exact hsys.nerve_of_inter_images {f, g} ⟨y, hy_in⟩
    obtain ⟨hx_fac, ht_ico⟩ := hψ_maps f hyf
    have hxs : (ψ f y).1 ∈ P.faceSet {f} := (GeomHPolytope.faceSet_singleton P f).symm ▸ hx_fac
    have hts : (ψ f y).2 = P.slack y f := hψ_snd f y hyf
    have hy_eq : y = (ψ f y).1 + (ψ f y).2 • e {f} f (ψ f y).1 := by
      conv_lhs => rw [← hright f y hyf]; exact hφ_eq f (ψ f y).1 (ψ f y).2
    have hdot_le : |P.normal g ⬝ᵥ e {f} f (ψ f y).1| ≤ (n : ℝ) * N_max * M_e := by
      calc |P.normal g ⬝ᵥ e {f} f (ψ f y).1|
          ≤ (n : ℝ) * ‖P.normal g‖ * ‖e {f} f (ψ f y).1‖ := abs_dotProduct_le' _ _
        _ ≤ (n : ℝ) * N_max * M_e :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hnorm_bnd g) (Nat.cast_nonneg n))
            (he_bnd {f} (singleton_mem_geomNerve' hP f) f (Finset.mem_singleton_self f)
              (ψ f y).1 hxs)
            (norm_nonneg _) (by positivity)
    have hsy_g : P.slack y g =
        P.slack (ψ f y).1 g - (ψ f y).2 * (P.normal g ⬝ᵥ e {f} f (ψ f y).1) := by
      conv_lhs => rw [hy_eq, GeomHPolytope.slack_apply, dotProduct_add, ← sub_sub,
        ← GeomHPolytope.slack_apply, dotProduct_smul, smul_eq_mul]
    have hsl_x_g : P.slack (ψ f y).1 g < η {f} := by
      have ht_nn : 0 ≤ (ψ f y).2 := ht_ico.1
      have ht_lt : (ψ f y).2 < δ₀ := hts ▸ hf_lt
      have hmul : (ψ f y).2 * |P.normal g ⬝ᵥ e {f} f (ψ f y).1| ≤
          δ₀ * ((n : ℝ) * N_max * M_e) :=
        mul_le_mul ht_lt.le hdot_le (abs_nonneg _) hδ₀_pos.le
      have hmul_abs : (ψ f y).2 * (P.normal g ⬝ᵥ e {f} f (ψ f y).1) ≤
          (ψ f y).2 * |P.normal g ⬝ᵥ e {f} f (ψ f y).1| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ht_nn
      have hsub : δ₀ * (1 + (n : ℝ) * N_max * M_e) ≤ η {f} / 2 := by
        have hle := (hδ₀_bfac f).trans (min_le_right _ _)
        calc δ₀ * (1 + (n : ℝ) * N_max * M_e)
            ≤ (η {f} / K_scale) * (1 + (n : ℝ) * N_max * M_e) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = η {f} / 2 := by dsimp only [K_scale]; field_simp
      linarith [hcoh.eta_pos {f} (singleton_mem_geomNerve' hP f) (by simp)]
    have hdot0 := hcoh.small_slack_orth {f} (singleton_mem_geomNerve' hP f) (by simp)
      (ψ f y).1 (hcoh.face_subset {f} (singleton_mem_geomNerve' hP f) (by simp) hxs)
      g (by simp [hgf]) hfg_nerve hsl_x_g f (Finset.mem_singleton_self f)
    rw [hdot0, mul_zero, sub_zero] at hsy_g
    exact hsy_g.symm
  have hdual_sl : ∀ (σ : Finset F), σ ∈ P.geomNerve → ∀ x ∈ P.faceSet σ,
      ∀ r : F → ℝ, (∀ f ∈ σ, r f ∈ Ico 0 δ) → ∀ f ∈ σ,
      P.slack (x + ∑ g ∈ σ, r g • e σ g x) f = r f := by
    intro σ hσ x hx r _ f hf
    have hcard : 1 ≤ σ.card := Finset.card_pos.mpr ⟨f, hf⟩
    have hv := hcoh.dual σ hσ hcard x (hcoh.face_subset σ hσ hcard hx)
    have hsl := slack_add_sum_dual (P := P) (τ := σ) (A := σ) hv
      (faceSet_subset_faceAffine P σ hx) r hf
    simpa [hf] using hsl
  have hscale_bnd : (n : ℝ) * (Fintype.card F : ℝ) * N_max * M_e * (δstar / 2) < δ₀ / 8 := by
    have hnn : 0 ≤ (n : ℝ) * (Fintype.card F : ℝ) * N_max * M_e := by positivity
    have hlt : (n : ℝ) * (Fintype.card F : ℝ) * N_max * M_e < C_bnd := by
      dsimp only [C_bnd]; linarith
    have hpos : 0 < δstar / 2 := half_pos hδstar_pos
    calc (n : ℝ) * (Fintype.card F : ℝ) * N_max * M_e * (δstar / 2)
        < C_bnd * (δstar / 2) := mul_lt_mul_of_pos_right hlt hpos
      _ = δ₀ / 16 := by dsimp only [δstar]; field_simp; ring
      _ < δ₀ / 8 := by linarith
  exact ⟨⟨δ, φ, hsys, U, Ω, ψ, e, δ₀, δstar, M_e, N_max, hδ₀_pos, hδ₀_le, hδstar_pos,
    hδstar_lt, hMe_pos, hNmax_pos, hU_op, hU_sub, hφ_diff, hΩ_op, hΩ_sub, himg, hψ_diff,
    hψ_maps, hleft, hright, hmem_Ω, hψ_snd, hslack_fst, hmulti, hdual_sl, he_bnd, hnorm_bnd,
    hscale_bnd⟩⟩

/-- Canonical choice of `GaifullinCollarData P` for a compact simple $H$-polytope `P`. -/
def gaifullinCollarData {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) :
    GaifullinCollarData P :=
  Classical.choice (exists_gaifullinCollarData hP)

lemma GaifullinCollarData.δ₀_lt_δ {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (G : GaifullinCollarData P) : G.δ₀ ≤ G.δ :=
  G.δ₀_le.trans (min_le_left _ _)

lemma GaifullinCollarData.δ₀_le_half {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (G : GaifullinCollarData P) : G.δ₀ ≤ 1 / 2 :=
  G.δ₀_le.trans (min_le_right _ _)

lemma GaifullinCollarData.δstar_le_half {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (G : GaifullinCollarData P) : G.δstar ≤ 1 / 2 := by
  linarith [G.δstar_lt, G.δ₀_le_half]

lemma GaifullinCollarData.δstar_lt_δ₀ {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (G : GaifullinCollarData P) : G.δstar < G.δ₀ := by
  linarith [G.δstar_lt, G.δ₀_pos]

end GaifullinData

section PeelingAndMultiCollar

/-- Iteratively peels facet collars `(ψ f ·).1` along a list `L` of facets. -/
def peelCollar {F : Type*} {n : ℕ} (ψ : F → (Fin n → ℝ) → (Fin n → ℝ) × ℝ) :
    List F → (Fin n → ℝ) → Fin n → ℝ
  | [], y => y
  | f :: rest, y => peelCollar ψ rest (ψ f y).1

lemma peelCollar_def {F : Type*} {n : ℕ} (ψ : F → (Fin n → ℝ) → (Fin n → ℝ) × ℝ) :
    peelCollar ψ = fun L y ↦ match L with
      | [] => y
      | f :: rest => peelCollar ψ rest (ψ f y).1 := by
  funext L y; cases L <;> rfl

@[simp]
lemma peelCollar_nil {F : Type*} {n : ℕ} (ψ : F → (Fin n → ℝ) → (Fin n → ℝ) × ℝ)
    (y : Fin n → ℝ) : peelCollar ψ [] y = y := by
  rw [peelCollar_def]

@[simp]
lemma peelCollar_cons {F : Type*} {n : ℕ} (ψ : F → (Fin n → ℝ) → (Fin n → ℝ) × ℝ)
    (f : F) (rest : List F) (y : Fin n → ℝ) :
    peelCollar ψ (f :: rest) y = peelCollar ψ rest (ψ f y).1 := by
  conv_lhs => rw [peelCollar_def]

theorem slack_peelCollar_eq {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (G : GaifullinCollarData P) {y : Fin n → ℝ}
    (hy : y ∈ P.carrier) {L : List F} (hnd : L.Nodup)
    (hL : ∀ f ∈ L, P.slack y f < G.δ₀) {g : F} (hgL : g ∉ L) (hg : P.slack y g < G.δ₀) :
    P.slack (peelCollar G.ψ L y) g = P.slack y g := by
  induction L generalizing y with
  | nil => rw [peelCollar_nil]
  | cons f rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hf_lt : P.slack y f < G.δ₀ := hL f List.mem_cons_self
    have hy' : (G.ψ f y).1 ∈ P.carrier :=
      (GeomHPolytope.mem_facet_iff.mp
        (G.ψ_mapsTo f ⟨G.mem_Ω_of_slack_lt f y hy hf_lt, hy⟩).1).1
    have hgf : g ≠ f := fun heq ↦ hgL (heq ▸ List.mem_cons_self)
    have hrest : ∀ h ∈ rest, P.slack (G.ψ f y).1 h < G.δ₀ := fun h hh ↦ by
      have hne : h ≠ f := fun heq ↦ hnd'.1 (heq ▸ hh)
      rw [G.slack_ψ_fst_eq f h y hy hf_lt (hL h (List.mem_cons_of_mem _ hh)) hne]
      exact hL h (List.mem_cons_of_mem _ hh)
    have hg' : P.slack (G.ψ f y).1 g < G.δ₀ := by
      rw [G.slack_ψ_fst_eq f g y hy hf_lt hg hgf]; exact hg
    rw [peelCollar_cons, ih hy' hnd'.2 hrest (fun hc ↦ hgL (List.mem_cons_of_mem _ hc)) hg',
      G.slack_ψ_fst_eq f g y hy hf_lt hg hgf]

private lemma peelCollar_mem_faceSet_aux {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} (G : GaifullinCollarData P) :
    ∀ (L : List F) (τ : Finset F) (y : Fin n → ℝ), y ∈ P.faceSet τ → L.Nodup →
      (∀ f ∈ L, f ∉ τ) → (∀ f ∈ L, P.slack y f < G.δ₀) →
      peelCollar G.ψ L y ∈ P.faceSet (τ ∪ L.toFinset) := by
  intro L
  induction L with
  | nil => intro τ y hy _ _ _; simpa using hy
  | cons f rest ih =>
    intro τ y hy hnd havoid hL
    have hyP : y ∈ P.carrier := (GeomHPolytope.mem_faceSet_iff.mp hy).1
    have hnd' := List.nodup_cons.mp hnd
    have hf_lt : P.slack y f < G.δ₀ := hL f List.mem_cons_self
    have hyΩ : y ∈ G.Ω f ∩ P.carrier := ⟨G.mem_Ω_of_slack_lt f y hyP hf_lt, hyP⟩
    have hy'_fac : (G.ψ f y).1 ∈ P.facet f := (G.ψ_mapsTo f hyΩ).1
    have hy'_ins : (G.ψ f y).1 ∈ P.faceSet (insert f τ) := by
      rw [GeomHPolytope.mem_faceSet_iff]
      refine ⟨(GeomHPolytope.mem_facet_iff.mp hy'_fac).1, fun h hh ↦ ?_⟩
      rcases Finset.mem_insert.mp hh with rfl | hhτ
      · exact (GeomHPolytope.mem_facet_iff.mp hy'_fac).2
      · have hne : h ≠ f := fun heq ↦ havoid f List.mem_cons_self (heq ▸ hhτ)
        have hsy : P.slack y h = 0 := by
          rw [GeomHPolytope.slack_apply, (GeomHPolytope.mem_faceSet_iff.mp hy).2 h hhτ, sub_self]
        have hs' : P.slack (G.ψ f y).1 h = 0 := by
          rw [G.slack_ψ_fst_eq f h y hyP hf_lt (by rw [hsy]; exact G.δ₀_pos) hne, hsy]
        rwa [GeomHPolytope.slack_apply, sub_eq_zero, eq_comm] at hs'
    have hrest : ∀ h ∈ rest, P.slack (G.ψ f y).1 h < G.δ₀ := fun h hh ↦ by
      have hne : h ≠ f := fun heq ↦ hnd'.1 (heq ▸ hh)
      rw [G.slack_ψ_fst_eq f h y hyP hf_lt (hL h (List.mem_cons_of_mem _ hh)) hne]
      exact hL h (List.mem_cons_of_mem _ hh)
    have hrec := ih (insert f τ) (G.ψ f y).1 hy'_ins hnd'.2
      (fun h hh hc ↦ (Finset.mem_insert.mp hc).elim (fun heq ↦ hnd'.1 (heq ▸ hh))
        (havoid h (List.mem_cons_of_mem _ hh))) hrest
    rwa [show insert f τ ∪ rest.toFinset = τ ∪ (f :: rest).toFinset by
      ext h; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons,
        List.mem_toFinset]; tauto] at hrec

theorem peelCollar_mem_faceSet {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} (G : GaifullinCollarData P) {y : Fin n → ℝ}
    (hy : y ∈ P.carrier) {L : List F} (hnd : L.Nodup) (hL : ∀ f ∈ L, P.slack y f < G.δ₀) :
    peelCollar G.ψ L y ∈ P.faceSet L.toFinset := by
  simpa using peelCollar_mem_faceSet_aux G L ∅ y
    (GeomHPolytope.faceSet_empty P ▸ hy) hnd (fun _ _ ↦ Finset.notMem_empty _) hL

theorem multiCollarList_peelCollar_slack {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (G : GaifullinCollarData P) {y : Fin n → ℝ}
    (hy : y ∈ P.carrier) {L : List F} (hnd : L.Nodup) (hL : ∀ f ∈ L, P.slack y f < G.δ₀) :
    multiCollarList G.φ (peelCollar G.ψ L y) (L.map fun f ↦ (f, P.slack y f)) = y := by
  induction L generalizing y with
  | nil => simp
  | cons f rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hf_lt : P.slack y f < G.δ₀ := hL f List.mem_cons_self
    have hyΩ : y ∈ G.Ω f ∩ P.carrier := ⟨G.mem_Ω_of_slack_lt f y hy hf_lt, hy⟩
    have hy' : (G.ψ f y).1 ∈ P.carrier := (GeomHPolytope.mem_facet_iff.mp (G.ψ_mapsTo f hyΩ).1).1
    have hrest : ∀ g ∈ rest, P.slack (G.ψ f y).1 g < G.δ₀ := fun g hg ↦ by
      have hne : g ≠ f := fun heq ↦ hnd'.1 (heq ▸ hg)
      rw [G.slack_ψ_fst_eq f g y hy hf_lt (hL g (List.mem_cons_of_mem _ hg)) hne]
      exact hL g (List.mem_cons_of_mem _ hg)
    have hmap : rest.map (fun g ↦ (g, P.slack y g)) =
        rest.map (fun g ↦ (g, P.slack (G.ψ f y).1 g)) :=
      List.map_congr_left fun g hg ↦ by
        have hne : g ≠ f := fun heq ↦ hnd'.1 (heq ▸ hg)
        rw [G.slack_ψ_fst_eq f g y hy hf_lt (hL g (List.mem_cons_of_mem _ hg)) hne]
    rw [peelCollar_cons, List.map_cons, multiCollarList_cons, hmap, ih hy' hnd'.2 hrest,
      ← G.ψ_snd_eq_slack f y hyΩ]
    exact G.ψ_right f y hyΩ

theorem peelCollar_perm {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (G : GaifullinCollarData P) {y : Fin n → ℝ}
    {L₁ L₂ : List F} (hperm : L₁.Perm L₂) :
    y ∈ P.carrier → L₁.Nodup → (∀ f ∈ L₁, P.slack y f < G.δ₀) →
      peelCollar G.ψ L₁ y = peelCollar G.ψ L₂ y := by
  induction hperm generalizing y with
  | nil => intro _ _ _; rfl
  | cons f _ ih =>
    intro hy hnd hL
    have hnd' := List.nodup_cons.mp hnd
    have hf_lt := hL f List.mem_cons_self
    have hyΩ : y ∈ G.Ω f ∩ P.carrier := ⟨G.mem_Ω_of_slack_lt f y hy hf_lt, hy⟩
    have hy' : (G.ψ f y).1 ∈ P.carrier := (GeomHPolytope.mem_facet_iff.mp (G.ψ_mapsTo f hyΩ).1).1
    have hrest : ∀ g ∈ _, P.slack (G.ψ f y).1 g < G.δ₀ := fun g hg ↦ by
      have hne : g ≠ f := fun heq ↦ hnd'.1 (heq ▸ hg)
      rw [G.slack_ψ_fst_eq f g y hy hf_lt (hL g (List.mem_cons_of_mem _ hg)) hne]
      exact hL g (List.mem_cons_of_mem _ hg)
    exact ih hy' hnd'.2 hrest
  | swap f₂ f₁ rest =>
    intro hy hnd hL
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hne : f₁ ≠ f₂ := fun heq ↦ hnd1.1 (heq ▸ List.mem_cons_self)
    have hf₁_lt : P.slack y f₁ < G.δ₀ := hL f₁ List.mem_cons_self
    have hf₂_lt : P.slack y f₂ < G.δ₀ := hL f₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have ht₁_ico : P.slack y f₁ ∈ Ico 0 G.δ :=
      ⟨GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy f₁, hf₁_lt.trans_le G.δ₀_lt_δ⟩
    have ht₂_ico : P.slack y f₂ ∈ Ico 0 G.δ :=
      ⟨GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy f₂, hf₂_lt.trans_le G.δ₀_lt_δ⟩
    have hswap : (G.ψ f₂ (G.ψ f₁ y).1).1 = (G.ψ f₁ (G.ψ f₂ y).1).1 := by
      let z := (G.ψ f₂ (G.ψ f₁ y).1).1
      have hy₁Ω : y ∈ G.Ω f₁ ∩ P.carrier := ⟨G.mem_Ω_of_slack_lt f₁ y hy hf₁_lt, hy⟩
      have hy₁P : (G.ψ f₁ y).1 ∈ P.carrier :=
        (GeomHPolytope.mem_facet_iff.mp (G.ψ_mapsTo f₁ hy₁Ω).1).1
      have hy₁_sl₂ : P.slack (G.ψ f₁ y).1 f₂ = P.slack y f₂ :=
        G.slack_ψ_fst_eq f₁ f₂ y hy hf₁_lt hf₂_lt hne.symm
      have hy₁Ω₂ : (G.ψ f₁ y).1 ∈ G.Ω f₂ ∩ P.carrier :=
        ⟨G.mem_Ω_of_slack_lt f₂ (G.ψ f₁ y).1 hy₁P (hy₁_sl₂ ▸ hf₂_lt), hy₁P⟩
      have hz_f₂ : z ∈ P.facet f₂ := (G.ψ_mapsTo f₂ hy₁Ω₂).1
      have hz_sl₁ : P.slack z f₁ = 0 := by
        have h1 : P.slack (G.ψ f₁ y).1 f₁ = 0 := by
          rw [GeomHPolytope.slack_apply, (GeomHPolytope.mem_facet_iff.mp (G.ψ_mapsTo f₁ hy₁Ω).1).2,
            sub_self]
        have h2 := G.slack_ψ_fst_eq f₂ f₁ (G.ψ f₁ y).1 hy₁P (hy₁_sl₂ ▸ hf₂_lt)
          (h1 ▸ G.δ₀_pos) hne
        rw [h2, h1]
      have hz_f₁ : z ∈ P.facet f₁ := GeomHPolytope.mem_facet_iff.mpr
        ⟨(GeomHPolytope.mem_facet_iff.mp hz_f₂).1,
          by rwa [GeomHPolytope.slack_apply, sub_eq_zero, eq_comm] at hz_sl₁⟩
      have hz_int : z ∈ P.facet f₁ ∩ P.facet f₂ := ⟨hz_f₁, hz_f₂⟩
      have hy_eq₁ : G.φ f₁ (G.φ f₂ z (P.slack y f₂)) (P.slack y f₁) = y := by
        have h1 : G.φ f₂ z (P.slack y f₂) = (G.ψ f₁ y).1 := by
          rw [← hy₁_sl₂, ← G.ψ_snd_eq_slack f₂ _ hy₁Ω₂]; exact G.ψ_right f₂ _ hy₁Ω₂
        rw [h1, ← G.ψ_snd_eq_slack f₁ y hy₁Ω]
        exact G.ψ_right f₁ y hy₁Ω
      have hy_eq₂ : G.φ f₂ (G.φ f₁ z (P.slack y f₁)) (P.slack y f₂) = y := by
        rw [G.hsys.commute f₁ f₂ hne ⟨z, hz_int⟩ z hz_int (P.slack y f₁) ht₁_ico
          (P.slack y f₂) ht₂_ico]
        exact hy_eq₁
      have hw_f₂ : G.φ f₁ z (P.slack y f₁) ∈ P.facet f₂ := by
        rw [← GeomHPolytope.faceSet_singleton]
        have hz_21 : z ∈ P.faceSet {f₂} ∩ P.facet f₁ :=
          ⟨(GeomHPolytope.faceSet_singleton P f₂).symm ▸ hz_int.2, hz_int.1⟩
        exact (G.hsys.isCollar f₁).face_invariant {f₂} (Finset.notMem_singleton.mpr hne)
          ⟨z, hz_21⟩ z hz_21 (P.slack y f₁) ht₁_ico
      have hψ₂y : (G.ψ f₂ y).1 = G.φ f₁ z (P.slack y f₁) := by
        conv_lhs => rw [← hy_eq₂]
        rw [G.ψ_left f₂ _ hw_f₂ _ ht₂_ico]
      rw [hψ₂y, G.ψ_left f₁ z hz_f₁ _ ht₁_ico]
    simp only [peelCollar_cons, hswap]
  | trans h₁₂ h₂₃ ih₁₂ ih₂₃ =>
    intro hy hnd hL
    have hnd2 := h₁₂.nodup_iff.mp hnd
    exact (ih₁₂ hy hnd hL).trans (ih₂₃ hy hnd2 fun f hf ↦ hL f (h₁₂.mem_iff.mpr hf))

end PeelingAndMultiCollar

end Papers.arxiv_2503_00446
