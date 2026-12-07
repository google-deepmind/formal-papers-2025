module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Helper Theory for the Cauchy Principal Value of Example 2

Develops the branch calculus of `x - π / tan(π x)` on each period `(k, k + 1)` (`k : ℕ`),
its unique zeros `r_k ∈ (k, k + 1)`, branch symmetries and strict positivity of
`x_k(u) x_k'(u) - x_k(-u) x_k'(-u)` for `u > 0`, and `Real.csch` integrability bounds.

## Main declarations

- `Papers.«arxiv-2512.11910».example2InfMap`: the cotangent-shifted map `x ↦ x - π / tan(π x)`.
- `Papers.«arxiv-2512.11910».example2Branch`: inverse branch `x_k : ℝ → Ioo (k : ℝ) (k + 1)`.
- `Papers.«arxiv-2512.11910».example2Zero`: unique interior zero `r_k ∈ Ioo (k : ℝ) (k + 1)`.
- `Papers.«arxiv-2512.11910».example2Branch_mul_deriv_sub_pos`: positivity for `u > 0`.
- `Papers.«arxiv-2512.11910».integrableOn_example2Period_integrand`: periodwise integrability.

## Source correspondence

- `EIMT.tex` (`arXiv:2512.11910v1`), Section 1 and Section 3,
  Example 2 (`EIMT.tex:16, 33, 89–94`).
-/

namespace Papers.arxiv_2512_11910

open MeasureTheory Set Filter Topology Real

public section

/-! ### Branch calculus for `x - π / tan(π x)` -/

/-- The limiting meromorphic map `u∞(x) = x - π / tan(π x)` of Example 2 (`EIMT.tex:89`). -/
noncomputable def example2InfMap (x : ℝ) : ℝ :=
  x - Real.pi / Real.tan (Real.pi * x)

theorem example2InfMap_def (x : ℝ) :
    example2InfMap x = x - Real.pi / Real.tan (Real.pi * x) := by
  unfold example2InfMap; rfl

@[simp]
theorem example2InfMap_apply (x : ℝ) :
    example2InfMap x = x - Real.pi / Real.tan (Real.pi * x) := by
  unfold example2InfMap; rfl

theorem example2InfMap_neg (x : ℝ) : example2InfMap (-x) = -example2InfMap x := by
  simp only [example2InfMap_def, mul_neg, Real.tan_neg, div_neg]
  ring

theorem example2InfMap_shift (k : ℕ) (t : ℝ) :
    example2InfMap ((k : ℝ) + t) = (k : ℝ) + example2InfMap t := by
  simp only [example2InfMap_def]
  have harg : Real.pi * ((k : ℝ) + t) = Real.pi * t + (k : ℤ) * Real.pi := by
    push_cast; ring
  rw [harg, Real.tan_add_int_mul_pi]
  ring

theorem example2InfMap_one_sub (t : ℝ) :
    example2InfMap (1 - t) = 1 - example2InfMap t := by
  simp only [example2InfMap_def]
  have harg : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
  rw [harg, Real.tan_pi_sub, div_neg]
  ring

private lemma sin_pi_sub_pos {k : ℕ} {x : ℝ} (hx0 : (k : ℝ) < x) (hx1 : x < (k : ℝ) + 1) :
    0 < Real.sin (Real.pi * (x - k)) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr hx0))
    (by nlinarith [Real.pi_pos])

private lemma example2InfMap_eq_cot_shift (k : ℕ) (x : ℝ) :
    example2InfMap x =
      x - Real.pi * Real.cos (Real.pi * (x - k)) / Real.sin (Real.pi * (x - k)) := by
  simp only [example2InfMap_def]
  have harg : Real.pi * x = Real.pi * (x - k) + (k : ℤ) * Real.pi := by push_cast; ring
  rw [harg, Real.tan_add_int_mul_pi, Real.tan_eq_sin_div_cos, div_div_eq_mul_div]

/-- Derivative of `example2InfMap` on `(k, k + 1)` (`k : ℕ`). -/
theorem hasDerivAt_example2InfMap (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) :
    HasDerivAt example2InfMap (1 + Real.pi ^ 2 / Real.sin (Real.pi * (x - k)) ^ 2) x := by
  have hsin_pos : 0 < Real.sin (Real.pi * (x - k)) := sin_pi_sub_pos hx.1 hx.2
  have hsin_ne : Real.sin (Real.pi * (x - k)) ≠ 0 := hsin_pos.ne'
  have harg : HasDerivAt (fun t : ℝ => Real.pi * (t - k)) Real.pi x := by
    simpa using ((hasDerivAt_id x).sub_const (k : ℝ)).const_mul Real.pi
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * (t - k)))
      (-Real.sin (Real.pi * (x - k)) * Real.pi) x := (Real.hasDerivAt_cos _).comp x harg
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * (t - k)))
      (Real.cos (Real.pi * (x - k)) * Real.pi) x := (Real.hasDerivAt_sin _).comp x harg
  have hmain := (hasDerivAt_id x).sub ((hcos.const_mul Real.pi).div hsin hsin_ne)
  have heq : example2InfMap =ᶠ[𝓝 x]
      (id - (fun y => Real.pi * Real.cos (Real.pi * (y - k))) /
        fun t => Real.sin (Real.pi * (t - k))) :=
    Eventually.of_forall fun t => example2InfMap_eq_cot_shift k t
  refine (hmain.congr_of_eventuallyEq heq).congr_deriv ?_
  have htrig : Real.sin (Real.pi * (x - k)) ^ 2 + Real.cos (Real.pi * (x - k)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  field_simp
  linear_combination Real.pi ^ 2 * htrig

theorem continuousOn_example2InfMap (k : ℕ) :
    ContinuousOn example2InfMap (Ioo (k : ℝ) ((k : ℝ) + 1)) := fun _ hx =>
  (hasDerivAt_example2InfMap k hx).continuousAt.continuousWithinAt

theorem strictMonoOn_example2InfMap (k : ℕ) :
    StrictMonoOn example2InfMap (Ioo (k : ℝ) ((k : ℝ) + 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_example2InfMap k) ?_
  intro x hx
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_example2InfMap k hx).deriv]
  positivity

private lemma example2InfMap_le_of_quarter {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) :
    example2InfMap s ≤ s - 1 / (2 * s) := by
  have hpi0 : 0 ≤ Real.pi * s := mul_nonneg Real.pi_pos.le hs0.le
  have hpi4 : Real.pi * s ≤ Real.pi / 4 := by
    calc Real.pi * s ≤ Real.pi * (1 / 4) := mul_le_mul_of_nonneg_left hs1 Real.pi_pos.le
      _ = Real.pi / 4 := by ring
  have hpi_lt : Real.pi * s < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0) hpi_lt
  have hsin_le : Real.sin (Real.pi * s) ≤ Real.pi * s := Real.sin_le hpi0
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * s) := by
    have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * s) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hpi0 (by linarith [Real.pi_pos]) hpi4
    rw [Real.cos_pi_div_four] at h1
    have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  have h1 : Real.pi * (1 / 2) ≤ Real.pi * Real.cos (Real.pi * s) :=
    mul_le_mul_of_nonneg_left hcos_ge Real.pi_pos.le
  have h2 : Real.pi * (1 / 2) / (Real.pi * s) ≤
      Real.pi * Real.cos (Real.pi * s) / Real.sin (Real.pi * s) :=
    le_trans (div_le_div_of_nonneg_left (by positivity) hsin_pos hsin_le)
      (div_le_div_of_nonneg_right h1 hsin_pos.le)
  have hcalc : Real.pi * (1 / 2) / (Real.pi * s) = 1 / (2 * s) := by
    field_simp [Real.pi_ne_zero]
  rw [example2InfMap_eq_cot_shift 0 s]
  simp only [Nat.cast_zero, sub_zero]
  linarith

private lemma exists_le_and_ge_example2InfMap_zero (v : ℝ) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ t₂ ∈ Ioo (0 : ℝ) 1,
      t₁ ≤ t₂ ∧ example2InfMap t₁ ≤ v ∧ v ≤ example2InfMap t₂ := by
  let t₁ : ℝ := min (1 / 4 : ℝ) (1 / (2 * (|v| + 2)))
  have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (by positivity)
  have ht₁_le_q : t₁ ≤ 1 / 4 := min_le_left _ _
  have ht₁_le_r : t₁ ≤ 1 / (2 * (|v| + 2)) := min_le_right _ _
  have ht₁_mem : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨ht₁_pos, by linarith⟩
  have ht₁_inv : |v| + 2 ≤ 1 / (2 * t₁) := by
    have hmul : 2 * t₁ * (|v| + 2) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|v| + 2))).mp ht₁_le_r
      linarith
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t₁)).mpr (by linarith)
  have hu₁ : example2InfMap t₁ ≤ v := by
    have hle := example2InfMap_le_of_quarter ht₁_pos ht₁_le_q
    linarith [neg_abs_le v]
  let s : ℝ := min (1 / 4 : ℝ) (1 / (2 * (|1 - v| + 2)))
  let t₂ : ℝ := 1 - s
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_le_q : s ≤ 1 / 4 := min_le_left _ _
  have hs_le_r : s ≤ 1 / (2 * (|1 - v| + 2)) := min_le_right _ _
  have ht₂_mem : t₂ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩
  have hs_inv : |1 - v| + 2 ≤ 1 / (2 * s) := by
    have hmul : 2 * s * (|1 - v| + 2) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|1 - v| + 2))).mp hs_le_r
      linarith
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * s)).mpr (by linarith)
  have hu₂ : v ≤ example2InfMap t₂ := by
    change v ≤ example2InfMap (1 - s)
    rw [example2InfMap_one_sub]
    have hle := example2InfMap_le_of_quarter hs_pos hs_le_q
    linarith [neg_abs_le (1 - v)]
  by_cases hle : t₁ ≤ t₂
  · exact ⟨t₁, ht₁_mem, t₂, ht₂_mem, hle, hu₁, hu₂⟩
  · push Not at hle
    have := strictMonoOn_example2InfMap 0 (by simpa using ht₂_mem) (by simpa using ht₁_mem) hle
    linarith

/-- Existence and uniqueness of the inverse branch of `x - π / tan(π x)` on `(k, k + 1)`. -/
theorem existsUnique_example2Branch (k : ℕ) (u : ℝ) :
    ∃! x ∈ Ioo (k : ℝ) ((k : ℝ) + 1), example2InfMap x = u := by
  rcases exists_le_and_ge_example2InfMap_zero (u - k) with
    ⟨t₁, ht₁, t₂, ht₂, hle, hu₁, hu₂⟩
  have hsub : Icc t₁ t₂ ⊆ Ioo (0 : ℝ) 1 := (convex_Ioo (0 : ℝ) 1).ordConnected.out ht₁ ht₂
  have hcont : ContinuousOn example2InfMap (Icc t₁ t₂) :=
    (continuousOn_example2InfMap 0).mono (by simpa using hsub)
  rcases intermediate_value_Icc hle hcont ⟨hu₁, hu₂⟩ with ⟨t, ht_icc, hut⟩
  have ht_mem : t ∈ Ioo (0 : ℝ) 1 := hsub ht_icc
  refine ⟨(k : ℝ) + t, ⟨⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, ?_⟩, ?_⟩
  · rw [example2InfMap_shift, hut]; ring
  · rintro y ⟨hy_mem, huy⟩
    have hy_eq : example2InfMap y = example2InfMap ((k : ℝ) + t) := by
      rw [example2InfMap_shift, hut, huy]; ring
    exact (strictMonoOn_example2InfMap k).injOn hy_mem
      ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩ hy_eq

/-- The `k`-th inverse branch `x_k : ℝ → Ioo (k : ℝ) (k + 1)` of `x - π / tan(π x)`. -/
noncomputable def example2Branch (k : ℕ) (u : ℝ) : ℝ :=
  (existsUnique_example2Branch k u).choose

theorem example2Branch_mem_Ioo (k : ℕ) (u : ℝ) :
    example2Branch k u ∈ Ioo (k : ℝ) ((k : ℝ) + 1) :=
  (existsUnique_example2Branch k u).choose_spec.1.1

theorem example2InfMap_example2Branch (k : ℕ) (u : ℝ) :
    example2InfMap (example2Branch k u) = u :=
  (existsUnique_example2Branch k u).choose_spec.1.2

theorem example2Branch_example2InfMap {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) :
    example2Branch k (example2InfMap x) = x :=
  ((existsUnique_example2Branch k (example2InfMap x)).choose_spec.2 x ⟨hx, rfl⟩).symm

theorem strictMono_example2Branch (k : ℕ) : StrictMono (example2Branch k) := by
  intro u₁ u₂ hu
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have : u₁ = u₂ := by
      rw [← example2InfMap_example2Branch k u₁, ← example2InfMap_example2Branch k u₂, heq]
    linarith
  · have := strictMonoOn_example2InfMap k (example2Branch_mem_Ioo k u₂)
      (example2Branch_mem_Ioo k u₁) hlt
    rw [example2InfMap_example2Branch, example2InfMap_example2Branch] at this
    linarith

theorem continuous_example2Branch (k : ℕ) : Continuous (example2Branch k) := by
  let S := Ioo (k : ℝ) ((k : ℝ) + 1)
  let e : ℝ ≃o S :=
    { toFun := fun u => ⟨example2Branch k u, example2Branch_mem_Ioo k u⟩
      invFun := fun x => example2InfMap x.1
      left_inv := example2InfMap_example2Branch k
      right_inv := fun x => Subtype.ext (example2Branch_example2InfMap x.2)
      map_rel_iff' := (strictMono_example2Branch k).le_iff_le }
  exact continuous_subtype_val.comp e.continuous

theorem range_example2Branch (k : ℕ) :
    Set.range (example2Branch k) = Ioo (k : ℝ) ((k : ℝ) + 1) := by
  ext x
  exact ⟨by rintro ⟨u, rfl⟩; exact example2Branch_mem_Ioo k u,
    fun hx => ⟨example2InfMap x, example2Branch_example2InfMap hx⟩⟩

/-- Derivative of the `k`-th inverse branch `example2Branch k`. -/
theorem hasDerivAt_example2Branch (k : ℕ) (u : ℝ) :
    HasDerivAt (example2Branch k)
      ((1 + Real.pi ^ 2 / Real.sin (Real.pi * (example2Branch k u - k)) ^ 2)⁻¹) u := by
  set x := example2Branch k u
  have hx := example2Branch_mem_Ioo k u
  have hd := hasDerivAt_example2InfMap k hx
  have hd_ne : 1 + Real.pi ^ 2 / Real.sin (Real.pi * (x - k)) ^ 2 ≠ 0 := by positivity
  exact hd.of_local_left_inverse (continuous_example2Branch k).continuousAt hd_ne
    (Filter.Eventually.of_forall fun v => example2InfMap_example2Branch k v)

theorem deriv_example2Branch_pos (k : ℕ) (u : ℝ) :
    0 < deriv (example2Branch k) u := by
  rw [(hasDerivAt_example2Branch k u).deriv]
  positivity

theorem deriv_example2Branch_le_one (k : ℕ) (u : ℝ) :
    deriv (example2Branch k) u ≤ 1 := by
  rw [(hasDerivAt_example2Branch k u).deriv]
  have hnn : 0 ≤ Real.pi ^ 2 / Real.sin (Real.pi * (example2Branch k u - k)) ^ 2 :=
    div_nonneg (sq_nonneg Real.pi) (sq_nonneg _)
  exact inv_le_one_of_one_le₀ (by linarith)

/-- The unique interior zero `r_k ∈ (k, k + 1)` of `x - π / tan(π x)` (`k : ℕ`). -/
noncomputable def example2Zero (k : ℕ) : ℝ :=
  example2Branch k 0

theorem example2Zero_def (k : ℕ) : example2Zero k = example2Branch k 0 := by
  unfold example2Zero; rfl

theorem example2Zero_mem_Ioo (k : ℕ) :
    example2Zero k ∈ Ioo (k : ℝ) ((k : ℝ) + 1) :=
  example2Branch_mem_Ioo k 0

theorem example2InfMap_example2Zero (k : ℕ) :
    example2InfMap (example2Zero k) = 0 :=
  example2InfMap_example2Branch k 0

/-- Existence and uniqueness of the zero `r_k ∈ Ioo (k : ℝ) (k + 1)` of `x - π / tan(π x)`. -/
theorem existsUnique_example2Zero (k : ℕ) :
    ∃! x ∈ Ioo (k : ℝ) ((k : ℝ) + 1), x - Real.pi / Real.tan (Real.pi * x) = 0 :=
  existsUnique_example2Branch k 0

/-! ### Branch symmetries and positivity of `x_k(u) x_k'(u) - x_k(-u) x_k'(-u)` -/

theorem example2Branch_shift (k : ℕ) (u : ℝ) :
    example2Branch k u = (k : ℝ) + example2Branch 0 (u - k) := by
  have h0 := example2Branch_mem_Ioo 0 (u - k)
  rw [Nat.cast_zero, zero_add] at h0
  have hmem : (k : ℝ) + example2Branch 0 (u - k) ∈ Ioo (k : ℝ) ((k : ℝ) + 1) :=
    ⟨by linarith [h0.1], by linarith [h0.2]⟩
  have heq : example2InfMap ((k : ℝ) + example2Branch 0 (u - k)) = u := by
    rw [example2InfMap_shift, example2InfMap_example2Branch]; ring
  exact ((existsUnique_example2Branch k u).choose_spec.2 _ ⟨hmem, heq⟩).symm

theorem deriv_example2Branch_shift (k : ℕ) (u : ℝ) :
    deriv (example2Branch k) u = deriv (example2Branch 0) (u - k) := by
  rw [(hasDerivAt_example2Branch k u).deriv, (hasDerivAt_example2Branch 0 (u - k)).deriv,
    example2Branch_shift k u]
  simp

theorem example2Branch_zero_one_sub (v : ℝ) :
    example2Branch 0 (1 - v) = 1 - example2Branch 0 v := by
  have h0 := example2Branch_mem_Ioo 0 v
  rw [Nat.cast_zero, zero_add] at h0
  have hmem : 1 - example2Branch 0 v ∈ Ioo ((0 : ℕ) : ℝ) ((0 : ℕ) + 1) := by
    simp only [Nat.cast_zero, zero_add, mem_Ioo]
    exact ⟨by linarith [h0.2], by linarith [h0.1]⟩
  have heq : example2InfMap (1 - example2Branch 0 v) = 1 - v := by
    rw [example2InfMap_one_sub, example2InfMap_example2Branch]
  exact ((existsUnique_example2Branch 0 (1 - v)).choose_spec.2 _ ⟨hmem, heq⟩).symm

theorem example2Branch_zero_half : example2Branch 0 (1 / 2) = 1 / 2 := by
  have h := example2Branch_zero_one_sub (1 / 2)
  norm_num at h
  linarith

theorem deriv_example2Branch_zero_one_sub (v : ℝ) :
    deriv (example2Branch 0) (1 - v) = deriv (example2Branch 0) v := by
  rw [(hasDerivAt_example2Branch 0 (1 - v)).deriv, (hasDerivAt_example2Branch 0 v).deriv,
    example2Branch_zero_one_sub v]
  simp only [Nat.cast_zero, sub_zero]
  have harg : Real.pi * (1 - example2Branch 0 v) = Real.pi - Real.pi * example2Branch 0 v := by
    ring
  rw [harg, Real.sin_pi_sub]

/-- Strict monotonicity of `(example2Branch 0)'` on `(-∞, 1 / 2]`. -/
theorem strictMonoOn_deriv_example2Branch_zero :
    StrictMonoOn (deriv (example2Branch 0)) (Iic (1 / 2)) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  rw [(hasDerivAt_example2Branch 0 v₁).deriv, (hasDerivAt_example2Branch 0 v₂).deriv]
  simp only [Nat.cast_zero, sub_zero]
  have ht₁_pos : 0 < example2Branch 0 v₁ := by
    simpa using (example2Branch_mem_Ioo 0 v₁).1
  have ht₁_lt_t₂ : example2Branch 0 v₁ < example2Branch 0 v₂ :=
    strictMono_example2Branch 0 hlt
  have ht₂_le_half : example2Branch 0 v₂ ≤ 1 / 2 := by
    rcases eq_or_lt_of_le (mem_Iic.mp hv₂) with rfl | h2
    · exact example2Branch_zero_half.le
    · exact ((strictMono_example2Branch 0 h2).trans_eq example2Branch_zero_half).le
  have hpi_t₁_pos : 0 < Real.pi * example2Branch 0 v₁ := mul_pos Real.pi_pos ht₁_pos
  have hpi_t₂_pos : 0 < Real.pi * example2Branch 0 v₂ :=
    mul_pos Real.pi_pos (lt_trans ht₁_pos ht₁_lt_t₂)
  have hpi_t₂_le : Real.pi * example2Branch 0 v₂ ≤ Real.pi / 2 := by
    calc Real.pi * example2Branch 0 v₂ ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left ht₂_le_half Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hpi_t₁_le : Real.pi * example2Branch 0 v₁ ≤ Real.pi / 2 :=
    (mul_le_mul_of_nonneg_left ht₁_lt_t₂.le Real.pi_pos.le).trans hpi_t₂_le
  have hsin_lt : Real.sin (Real.pi * example2Branch 0 v₁) <
      Real.sin (Real.pi * example2Branch 0 v₂) :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hpi_t₁_pos], hpi_t₁_le⟩
      ⟨by linarith [Real.pi_pos, hpi_t₂_pos], hpi_t₂_le⟩
      (mul_lt_mul_of_pos_left ht₁_lt_t₂ Real.pi_pos)
  have hsin_pos : 0 < Real.sin (Real.pi * example2Branch 0 v₁) :=
    Real.sin_pos_of_pos_of_lt_pi hpi_t₁_pos (by linarith [Real.pi_pos])
  have hsq_lt : Real.sin (Real.pi * example2Branch 0 v₁) ^ 2 <
      Real.sin (Real.pi * example2Branch 0 v₂) ^ 2 :=
    sq_lt_sq' (by linarith) hsin_lt
  have hden_lt : 1 + Real.pi ^ 2 / Real.sin (Real.pi * example2Branch 0 v₂) ^ 2 <
      1 + Real.pi ^ 2 / Real.sin (Real.pi * example2Branch 0 v₁) ^ 2 := by
    linarith [div_lt_div_of_pos_left (sq_pos_of_pos Real.pi_pos)
      (sq_pos_of_pos hsin_pos) hsq_lt]
  exact inv_strictAnti₀ (by positivity) hden_lt

/-- Positivity of `x_k(u) x_k'(u) - x_k(-u) x_k'(-u)` for all `k : ℕ` and `u > 0`. -/
theorem example2Branch_mul_deriv_sub_pos (k : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < example2Branch k u * deriv (example2Branch k) u -
      example2Branch k (-u) * deriv (example2Branch k) (-u) := by
  have hx_lt : example2Branch k (-u) < example2Branch k u :=
    strictMono_example2Branch k (by linarith)
  have hx_pos : 0 < example2Branch k (-u) :=
    lt_of_le_of_lt (Nat.cast_nonneg k) (example2Branch_mem_Ioo k (-u)).1
  have hd_lt : deriv (example2Branch k) (-u) < deriv (example2Branch k) u := by
    rw [deriv_example2Branch_shift k (-u), deriv_example2Branch_shift k u]
    let w : ℝ := min (u - k) (1 - (u - k))
    have hw_le : w ≤ 1 / 2 := by
      dsimp [w]
      linarith [min_le_left (u - k) (1 - (u - k)), min_le_right (u - k) (1 - (u - k))]
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hneg_le : -u - k ≤ 1 / 2 := by linarith
    have hlt_w : -u - k < w := lt_min (by linarith) (by linarith)
    have hd_w : deriv (example2Branch 0) w = deriv (example2Branch 0) (u - k) := by
      dsimp [w]
      rcases le_total (u - k) (1 - (u - k)) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, deriv_example2Branch_zero_one_sub]
    rw [← hd_w]
    exact strictMonoOn_deriv_example2Branch_zero hneg_le hw_le hlt_w
  have hd_pos : 0 < deriv (example2Branch k) (-u) := deriv_example2Branch_pos k (-u)
  nlinarith

/-- Differentiability of `u ↦ example2Branch k u * deriv (example2Branch k) u` at `0`. -/
theorem hasDerivAt_example2Branch_mul_deriv_zero (k : ℕ) :
    ∃ p', HasDerivAt (fun u : ℝ => example2Branch k u * deriv (example2Branch k) u) p' 0 := by
  have hmem := example2Zero_mem_Ioo k
  have hsin_pos : 0 < Real.sin (Real.pi * (example2Zero k - k)) :=
    sin_pi_sub_pos hmem.1 hmem.2
  let Φ : ℝ → ℝ := fun x => (1 + Real.pi ^ 2 / Real.sin (Real.pi * (x - k)) ^ 2)⁻¹
  have harg : HasDerivAt (fun x : ℝ => Real.pi * (x - k)) Real.pi (example2Zero k) := by
    simpa using ((hasDerivAt_id _).sub_const (k : ℝ)).const_mul Real.pi
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * (x - k)))
      (Real.cos (Real.pi * (example2Zero k - k)) * Real.pi) (example2Zero k) :=
    (Real.hasDerivAt_sin _).comp _ harg
  have hpow := hsin.fun_pow 2
  have hdiv : HasDerivAt (fun x : ℝ => Real.pi ^ 2 / Real.sin (Real.pi * (x - k)) ^ 2) _
      (example2Zero k) :=
    (hasDerivAt_const _ (Real.pi ^ 2)).div hpow (pow_ne_zero 2 hsin_pos.ne')
  have hadd : HasDerivAt (fun x : ℝ => 1 + Real.pi ^ 2 / Real.sin (Real.pi * (x - k)) ^ 2) _
      (example2Zero k) := (hasDerivAt_const _ (1 : ℝ)).add hdiv
  have hΦ : HasDerivAt Φ _ (example2Zero k) := hadd.inv (by positivity)
  have hx0 : HasDerivAt (example2Branch k) _ 0 := hasDerivAt_example2Branch k 0
  have hfun : (fun u : ℝ => example2Branch k u * deriv (example2Branch k) u) =
      fun u => example2Branch k u * Φ (example2Branch k u) := by
    ext u; rw [(hasDerivAt_example2Branch k u).deriv]
  rw [hfun]
  exact ⟨_, hx0.mul (hΦ.comp 0 hx0)⟩

/-! ### `Real.csch` bounds and integrability -/

/-- Positivity and upper bound `0 < Real.csch u ≤ 1 / u` for `u > 0`. -/
theorem csch_le_inv_of_pos {u : ℝ} (hu : 0 < u) :
    0 < Real.csch u ∧ Real.csch u ≤ 1 / u := by
  have hle : u ≤ Real.sinh u := Real.self_le_sinh_iff.mpr hu.le
  rw [Real.csch_def, one_div]
  exact ⟨inv_pos.mpr (lt_of_lt_of_le hu hle), inv_anti₀ hu hle⟩

/-- Quantitative pole remainder bound `|Real.csch u - 1 / u| ≤ 2` on `(0, 1]`. -/
theorem csch_sub_inv_abs_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |Real.csch u - 1 / u| ≤ 2 := by
  have hcosh_le : ∀ t ∈ Icc (0 : ℝ) 1, deriv Real.cosh t ≤ 2 := fun t ht => by
    rw [(Real.hasDerivAt_cosh t).deriv, Real.sinh_eq]
    linarith [Real.exp_le_exp.mpr ht.2, (Real.exp_pos (-t)).le, Real.exp_one_lt_d9]
  have hcosh_sub : ∀ t ∈ Icc (0 : ℝ) u, Real.cosh t - 1 ≤ 2 * u := fun t ht => by
    have hmvt := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
      Real.continuous_cosh.continuousOn Real.differentiable_cosh.differentiableOn
      (fun s hs => hcosh_le s (interior_subset hs)) 0 (left_mem_Icc.mpr zero_le_one)
      t ⟨ht.1, le_trans ht.2 hu1⟩ ht.1
    rw [Real.cosh_zero, sub_zero] at hmvt
    nlinarith [ht.2]
  have hsinh_sub : Real.sinh u - u ≤ 2 * u ^ 2 := by
    have hmvt := (convex_Icc (0 : ℝ) u).image_sub_le_mul_sub_of_deriv_le
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (Real.differentiable_sinh.sub differentiable_id).differentiableOn
      (fun s hs => by
        rw [(Real.hasDerivAt_sinh s |>.sub (hasDerivAt_id s)).deriv]
        exact hcosh_sub s (interior_subset hs))
      0 (left_mem_Icc.mpr hu0.le) u ⟨hu0.le, le_rfl⟩ hu0.le
    simp only [Pi.sub_apply, Real.sinh_zero, id_eq, sub_zero] at hmvt
    nlinarith
  have hle : u ≤ Real.sinh u := Real.self_le_sinh_iff.mpr hu0.le
  have hsh : 0 < Real.sinh u := lt_of_lt_of_le hu0 hle
  have heq : Real.csch u - 1 / u = -(Real.sinh u - u) / (u * Real.sinh u) := by
    rw [Real.csch_def]; field_simp; ring
  rw [heq, abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (mul_pos hu0 hsh)]
  exact div_le_of_le_mul₀ (mul_pos hu0 hsh).le zero_le_two (by nlinarith)

/-- Integrability of `Real.csch` on `(δ, ∞)` for `δ > 0`. -/
theorem integrableOn_csch_Ioi {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn Real.csch (Ioi δ) := by
  let c : ℝ := 1 - Real.exp (-2 * δ)
  have hc_pos : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hdom : IntegrableOn (fun u : ℝ => (2 / c) * Real.exp (-u)) (Ioi δ) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) δ).congr_fun
      (fun u _ => by simp only [neg_one_mul]) measurableSet_Ioi |>.const_mul (2 / c)
  refine hdom.mono' Real.continuous_sinh.measurable.inv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := lt_trans hδ hu
  have hexp_le : Real.exp (-u) ≤ Real.exp (-2 * δ) * Real.exp u := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [mem_Ioi.mp hu])
  have hsh_ge : (c / 2) * Real.exp u ≤ Real.sinh u := by
    rw [Real.sinh_eq]; dsimp [c]; linarith
  rw [Real.norm_of_nonneg (csch_le_inv_of_pos hu_pos).1.le, Real.csch_def, Real.exp_neg,
    ← one_div (Real.sinh u), ← one_div (Real.exp u),
    div_mul_div_comm, mul_one, div_le_div_iff₀ (Real.sinh_pos_iff.mpr hu_pos) (by positivity)]
  have h : 2 * Real.exp u = c * ((2 / c) * Real.exp u) := by field_simp [hc_pos.ne']
  nlinarith [Real.exp_pos u]

/-- Integrability of `u * Real.csch u` on `(δ, ∞)` for `δ ≥ 0`. -/
theorem integrableOn_mul_csch_Ioi {δ : ℝ} (hδ : 0 ≤ δ) :
    IntegrableOn (fun u : ℝ => u * Real.csch u) (Ioi δ) := by
  have h01 : IntegrableOn (fun u : ℝ => u * Real.csch u) (Ioc 0 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (continuous_id.measurable.mul Real.continuous_sinh.measurable.inv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h1 := csch_le_inv_of_pos hu.1
    rw [Real.norm_of_nonneg (mul_nonneg hu.1.le h1.1.le)]
    calc u * Real.csch u ≤ u * (1 / u) := mul_le_mul_of_nonneg_left h1.2 hu.1.le
      _ = 1 := mul_one_div_cancel hu.1.ne'
  have h1inf : IntegrableOn (fun u : ℝ => u * Real.csch u) (Ioi 1) := by
    let c : ℝ := 1 - Real.exp (-2)
    have hc_pos : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hdom : IntegrableOn (fun u : ℝ => (2 / c) * (u * Real.exp (-u))) (Ioi 1) := by
      have htau := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 one_pos).mono_set
        (Ioi_subset_Ioi zero_le_one)
      exact (htau.congr_fun (fun u _ => by simp) measurableSet_Ioi).const_mul (2 / c)
    refine hdom.mono' (continuous_id.measurable.mul
      Real.continuous_sinh.measurable.inv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans one_pos hu
    have hexp_le : Real.exp (-u) ≤ Real.exp (-2) * Real.exp u := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [mem_Ioi.mp hu])
    have hsh_ge : (c / 2) * Real.exp u ≤ Real.sinh u := by
      rw [Real.sinh_eq]; dsimp [c]; linarith
    rw [Real.norm_of_nonneg (mul_nonneg hu_pos.le (csch_le_inv_of_pos hu_pos).1.le),
      Real.csch_def, Real.exp_neg]
    have hcsch_le : (Real.sinh u)⁻¹ ≤ (2 / c) * (Real.exp u)⁻¹ := by
      rw [← one_div (Real.sinh u), ← one_div (Real.exp u), div_mul_div_comm, mul_one,
        div_le_div_iff₀ (Real.sinh_pos_iff.mpr hu_pos) (by positivity)]
      have h : 2 * Real.exp u = c * ((2 / c) * Real.exp u) := by field_simp [hc_pos.ne']
      nlinarith [Real.exp_pos u]
    calc u * (Real.sinh u)⁻¹ ≤ u * ((2 / c) * (Real.exp u)⁻¹) :=
          mul_le_mul_of_nonneg_left hcsch_le hu_pos.le
      _ = 2 / c * (u * (Real.exp u)⁻¹) := by ring
  have hfull : IntegrableOn (fun u : ℝ => u * Real.csch u) (Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact h01.union h1inf
  exact hfull.mono_set (Ioi_subset_Ioi hδ)

/-- Tail integrability of `p u * Real.csch u` on `(δ, ∞)` for linearly bounded `p`. -/
theorem integrableOn_branch_tail_of_bdd {p : ℝ → ℝ} (hp_meas : Measurable p)
    {C δ : ℝ} (hδ : 0 < δ) (hp_le : ∀ u > 0, |p u| ≤ C * (u + 1)) :
    IntegrableOn (fun u : ℝ => p u * Real.csch u) (Ioi δ) := by
  have hdom : IntegrableOn (fun u : ℝ => C * (u * Real.csch u + Real.csch u)) (Ioi δ) :=
    ((integrableOn_mul_csch_Ioi hδ.le).add (integrableOn_csch_Ioi hδ)).const_mul C
  refine hdom.mono' (hp_meas.mul Real.continuous_sinh.measurable.inv).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := lt_trans hδ hu
  have hcsch_pos := (csch_le_inv_of_pos hu_pos).1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hcsch_pos]
  calc |p u| * Real.csch u ≤ (C * (u + 1)) * Real.csch u :=
        mul_le_mul_of_nonneg_right (hp_le u hu_pos) hcsch_pos.le
    _ = C * (u * Real.csch u + Real.csch u) := by ring

/-- Local linear modulus bound around `0` from `HasDerivAt p p' 0`. -/
theorem abs_sub_le_mul_of_hasDerivAt_zero {p : ℝ → ℝ} {p' : ℝ} (hp_deriv : HasDerivAt p p' 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u ∈ Ioc (0 : ℝ) δ,
      |p u - p 0| ≤ (|p'| + 1) * u ∧ |p (-u) - p 0| ≤ (|p'| + 1) * u := by
  have hslope : Tendsto (slope p 0) (𝓝[≠] 0) (𝓝 p') := hasDerivAt_iff_tendsto_slope.mp hp_deriv
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp
    (hslope (Metric.ball_mem_nhds p' zero_lt_one))
  refine ⟨min (r / 2) 1, lt_min (half_pos hr_pos) one_pos, min_le_right _ _, fun u hu => ?_⟩
  have hu_pos : 0 < u := hu.1
  have hu_r : |u| < r := by
    rw [abs_of_pos hu_pos]
    exact lt_of_le_of_lt (le_trans hu.2 (min_le_left _ _)) (half_lt_self hr_pos)
  refine ⟨?_, ?_⟩
  · have hm := hr ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hu_r, hu_pos.ne'⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, slope_def_field, sub_zero] at hm
    have hdiv : |p u - p 0| / u = |(p u - p 0) / u| := by rw [abs_div, abs_of_pos hu_pos]
    have h1 : |p u - p 0| / u ≤ |p'| + 1 := by
      rw [hdiv]; linarith [abs_sub_abs_le_abs_sub ((p u - p 0) / u) p']
    exact (div_le_iff₀ hu_pos).mp h1
  · have hm := hr ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_neg] using hu_r,
      neg_ne_zero.mpr hu_pos.ne'⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, slope_def_field, sub_zero] at hm
    have hdiv : |p (-u) - p 0| / u = |(p (-u) - p 0) / (-u)| := by
      rw [abs_div, abs_neg, abs_of_pos hu_pos]
    have h1 : |p (-u) - p 0| / u ≤ |p'| + 1 := by
      rw [hdiv]; linarith [abs_sub_abs_le_abs_sub ((p (-u) - p 0) / (-u)) p']
    exact (div_le_iff₀ hu_pos).mp h1

/-- Global `(0, ∞)` integrability of `(p u - p (-u)) * Real.csch u` from differentiability at `0`
and linear growth. -/
theorem integrableOn_branch_diff_of_hasDerivAt {p : ℝ → ℝ} {p' C : ℝ}
    (hp_meas : Measurable p) (hp_deriv : HasDerivAt p p' 0)
    (hp_le : ∀ u > 0, |p u - p (-u)| ≤ C * (u + 1)) :
    IntegrableOn (fun u : ℝ => (p u - p (-u)) * Real.csch u) (Ioi 0) := by
  obtain ⟨δ, hδ_pos, _, hδ_lip⟩ := abs_sub_le_mul_of_hasDerivAt_zero hp_deriv
  have h_aesm : AEStronglyMeasurable (fun u : ℝ => (p u - p (-u)) * Real.csch u)
      (volume.restrict (Ioi 0)) :=
    ((hp_meas.sub (hp_meas.comp measurable_neg)).mul
      Real.continuous_sinh.measurable.inv).aestronglyMeasurable
  have h0δ : IntegrableOn (fun u : ℝ => (p u - p (-u)) * Real.csch u) (Ioc 0 δ) := by
    refine (integrableOn_const (C := 2 * (|p'| + 1)) (hs := measure_Ioc_lt_top.ne)).mono'
      (h_aesm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := hu.1
    obtain ⟨hsl1, hsl2⟩ := hδ_lip u hu
    have hdiff : |p u - p (-u)| ≤ 2 * (|p'| + 1) * u := by
      calc |p u - p (-u)| = |(p u - p 0) - (p (-u) - p 0)| := by congr 1; ring
        _ ≤ |p u - p 0| + |p (-u) - p 0| := abs_sub _ _
        _ ≤ 2 * (|p'| + 1) * u := by linarith
    have hcsch := csch_le_inv_of_pos hu_pos
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hcsch.1]
    calc |p u - p (-u)| * Real.csch u ≤ (2 * (|p'| + 1) * u) * (1 / u) :=
          mul_le_mul hdiff hcsch.2 hcsch.1.le (by positivity)
      _ = 2 * (|p'| + 1) := by field_simp [hu_pos.ne']
  have hδinf : IntegrableOn (fun u : ℝ => (p u - p (-u)) * Real.csch u) (Ioi δ) :=
    integrableOn_branch_tail_of_bdd (hp_meas.sub (hp_meas.comp measurable_neg)) hδ_pos hp_le
  rw [← Set.Ioc_union_Ioi_eq_Ioi hδ_pos.le]
  exact h0δ.union hδinf

/-- Measurability of `u ↦ example2Branch k u * deriv (example2Branch k) u`. -/
theorem measurable_example2Branch_mul_deriv (k : ℕ) :
    Measurable (fun u : ℝ => example2Branch k u * deriv (example2Branch k) u) := by
  have hfn : (fun u : ℝ => example2Branch k u * deriv (example2Branch k) u) = fun u =>
      example2Branch k u * (1 +
        Real.pi ^ 2 / Real.sin (Real.pi * (example2Branch k u - k)) ^ 2)⁻¹ :=
    funext fun u => by rw [(hasDerivAt_example2Branch k u).deriv]
  rw [hfn]
  refine (continuous_example2Branch k).measurable.mul ?_
  exact (measurable_const.add (measurable_const.div
    ((Real.continuous_sin.measurable.comp (measurable_const.mul
      ((continuous_example2Branch k).measurable.sub measurable_const))).pow_const 2))).inv

/-- Integrability on `(0, ∞)` of the periodwise paired branch integrand `(x_k(u) x_k'(u) -`
`x_k(-u) x_k'(-u)) * Real.csch u`. -/
theorem integrableOn_example2Period_integrand (k : ℕ) :
    IntegrableOn (fun u : ℝ =>
      (example2Branch k u * deriv (example2Branch k) u -
        example2Branch k (-u) * deriv (example2Branch k) (-u)) * Real.csch u) (Ioi 0) := by
  obtain ⟨p', hp'⟩ := hasDerivAt_example2Branch_mul_deriv_zero k
  refine integrableOn_branch_diff_of_hasDerivAt (measurable_example2Branch_mul_deriv k) hp'
    (C := 2 * ((k : ℝ) + 1)) fun u hu => ?_
  have h1 := example2Branch_mem_Ioo k u
  have h2 := example2Branch_mem_Ioo k (-u)
  have hd1 := deriv_example2Branch_pos k u
  have hd2 := deriv_example2Branch_pos k (-u)
  have hd1_le := deriv_example2Branch_le_one k u
  have hd2_le := deriv_example2Branch_le_one k (-u)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp1_nn : 0 ≤ example2Branch k u * deriv (example2Branch k) u :=
    mul_nonneg (by linarith [h1.1]) hd1.le
  have hp1_le : example2Branch k u * deriv (example2Branch k) u ≤ (k : ℝ) + 1 :=
    calc example2Branch k u * deriv (example2Branch k) u ≤ ((k : ℝ) + 1) * 1 :=
          mul_le_mul h1.2.le hd1_le hd1.le (by linarith)
      _ = (k : ℝ) + 1 := mul_one _
  have hp2_nn : 0 ≤ example2Branch k (-u) * deriv (example2Branch k) (-u) :=
    mul_nonneg (by linarith [h2.1]) hd2.le
  have hp2_le : example2Branch k (-u) * deriv (example2Branch k) (-u) ≤ (k : ℝ) + 1 :=
    calc example2Branch k (-u) * deriv (example2Branch k) (-u) ≤ ((k : ℝ) + 1) * 1 :=
          mul_le_mul h2.2.le hd2_le hd2.le (by linarith)
      _ = (k : ℝ) + 1 := mul_one _
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

end

end Papers.arxiv_2512_11910
