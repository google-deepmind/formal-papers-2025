module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curt Healey, "On a comprehensive review of
   a proof of Löwner's theorem", arXiv:2510.00121, https://arxiv.org/abs/2510.00121v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Curt Healey,
"On a comprehensive review of a proof of Löwner's theorem",
arXiv:2510.00121 (v2), https://arxiv.org/abs/2510.00121v2.
Original paper copyright (c) 2025 Curt Healey, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_00121.LoewnerTopology

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Papers.arxiv_2510_00121.ChoquetTheory
import Papers.arxiv_2510_00121.DividedDifferences
import Papers.arxiv_2510_00121.LoewnerMatrix
import Papers.arxiv_2510_00121.OperatorMonotone
import Papers.arxiv_2510_00121.Regularisation

/-!
# Löwner's Integral Representation Theorem on the Positive Half-Line

Formalization of Section 4.1 ("Introduction", lines 803–821) and Section 4.4 ("Proof",
lines 970–1071) of Curt Healey's review of Löwner's theorem (`arXiv:2510.00121v2`), completing the
Choquet-theoretic proof of Löwner's integral representation theorem for positive operator monotone
functions on `(0, ∞)`:

* Algebraic transformations preserving operator monotonicity on `(0, ∞)`: `t ↦ -t⁻¹ * f t`,
  `t ↦ t * (f t)⁻¹`, and `t ↦ t * f t⁻¹`.
* Sharp derivative bounds `0 ≤ deriv f t`, `t * deriv f t ≤ f t`, and `0 ≤ deriv f 1 ≤ f 1` for
  positive operator monotone functions, together with the normalized identity
  `deriv f 1 + deriv (fun t ↦ t * (f t)⁻¹) 1 = 1`, `0 ≤ deriv f 1 ≤ 1` for `f 1 = 1`, and the
  unnormalized counterexample `f(t) = 2t`.
* The `2 × 2` divided-difference determinant inequality `|Δf(t₁, t₂)|² ≤ f'(t₁) f'(t₂)` and
  rigidity of normalized positive operator monotone functions with `f'(1) = 0` or `f'(1) = 1`.
* Complete characterization of the extreme points of `P₁` as the rational Löwner kernels
  `t ↦ t / (λ + (1 - λ) * t)` for `λ ∈ [0, 1]`.
* Existence and uniqueness of a positive regular Borel (Radon) measure `μ` on `[0, 1]` representing
  any positive operator monotone function on `(0, ∞)` via `∫ λ ∈ [0, 1], t / (λ + (1 - λ) * t) dμ`,
  the converse operator monotonicity of every such integral, the equivalence
  `IsProbabilityMeasure μ ↔ f 1 = 1`, and concrete extreme and non-extreme witnesses.

## Main declarations

* `OperatorMonotone.IsOperatorMonotoneOn.comp`, `OperatorMonotone.IsOperatorMonotoneOn.comp_of_neg`,
  `OperatorMonotone.IsOperatorMonotoneOn.neg_comp_inv_Ioi`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioi_neg_inv_mul`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioi_mul_inv`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioi_mul_comp_inv`,
  `OperatorMonotone.several_operator_monotone_functions`: composition and inversion transforms on
  `(0, ∞)`.
* `OperatorMonotone.counterexample_deriv_one_gt_one`,
  `OperatorMonotone.not_forall_deriv_one_le_one_of_mapsTo_Ioi`,
  `OperatorMonotone.deriv_nonneg_and_mul_deriv_le`,
  `OperatorMonotone.deriv_one_bounds_of_mapsTo_Ioi`,
  `OperatorMonotone.deriv_one_add_deriv_mul_inv_one`,
  `OperatorMonotone.deriv_one_mem_Icc_of_map_one`: unnormalized counterexample, sharp general
  derivative bounds, and normalized `[0, 1]` derivative bounds.
* `OperatorMonotone.sq_abs_firstDividedDiff_le_deriv_mul_deriv`,
  `OperatorMonotone.sq_abs_div_sub_le_deriv_mul_deriv`,
  `OperatorMonotone.eq_one_on_Ioi_of_deriv_one_eq_zero`,
  `OperatorMonotone.eq_id_on_Ioi_of_deriv_one_eq_one`,
  `OperatorMonotone.mem_extremePoints_of_deriv_one_eq_zero_or_one`: `2 × 2` divided-difference
  determinant inequality and boundary extreme-point rigidity (`f'(1) ∈ {0, 1}`).
* `OperatorMonotone.loewnerKernel`, `OperatorMonotone.loewnerKernelExt`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioi_loewnerKernel`,
  `OperatorMonotone.apply_eq_loewnerKernel_of_mem_extremePoints`,
  `OperatorMonotone.mem_extremePoints_posOpMonotoneNormalizedSet_iff`,
  `OperatorMonotone.mem_extremePoints_posOpMonotoneNormalizedIoi_iff`: Löwner rational kernels and
  characterization of the extreme points of `P₁`.
* `OperatorMonotone.loewnerIntegral`, `OperatorMonotone.exists_regular_measure_loewner_integral`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioi_loewner_integral`,
  `OperatorMonotone.isProbabilityMeasure_iff_loewner_integral_one`,
  `OperatorMonotone.eq_of_loewner_integral_eq`, `OperatorMonotone.loewner_theorem`: Löwner's
  integral representation theorem, converse, probability criterion, and measure uniqueness.
* `OperatorMonotone.harmonicMean_loewner_witness`,
  `OperatorMonotone.arithmeticMean_loewner_witness`: concrete extreme and non-extreme witnesses on
  `(0, ∞)`.

## Source correspondence

Read against Section 4.1 (lines 803–821) and Section 4.4 (lines 970–1071) of
`loewner_theorem_review.tex` (`arXiv:2510.00121v2`):
* `\label{several-operator-monotone-functions}` (lines 972–990):
  `OperatorMonotone.isOperatorMonotoneOn_Ioi_neg_inv_mul`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioi_mul_inv`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioi_mul_comp_inv`,
  `OperatorMonotone.several_operator_monotone_functions`.
* Section 4.4 unnumbered Proposition and `\eqref{derivative-one-formula}` (lines 993–1003):
  `OperatorMonotone.counterexample_deriv_one_gt_one`,
  `OperatorMonotone.deriv_nonneg_and_mul_deriv_le`,
  `OperatorMonotone.deriv_one_bounds_of_mapsTo_Ioi`,
  `OperatorMonotone.deriv_one_add_deriv_mul_inv_one`,
  `OperatorMonotone.deriv_one_mem_Icc_of_map_one`.
* `\label{derivatie-one-or-zero-are-extreme-points}` (lines 1005–1020):
  `OperatorMonotone.sq_abs_firstDividedDiff_le_deriv_mul_deriv`,
  `OperatorMonotone.sq_abs_div_sub_le_deriv_mul_deriv`,
  `OperatorMonotone.eq_one_on_Ioi_of_deriv_one_eq_zero`,
  `OperatorMonotone.eq_id_on_Ioi_of_deriv_one_eq_one`,
  `OperatorMonotone.mem_extremePoints_of_deriv_one_eq_zero_or_one`.
* `\label{extreme-points-of-operator-monotone-functions-characterised}`,
  `\eqref{extreme-point-equation}`, and
  `\eqref{extreme-points-of-operator-monotone-functions-characterised-eq1}` (lines 1024–1057):
  `OperatorMonotone.loewnerKernel`,
  `OperatorMonotone.apply_eq_loewnerKernel_of_mem_extremePoints`,
  `OperatorMonotone.eq_loewnerKernelExt_of_mem_extremePoints`,
  `OperatorMonotone.mem_extremePoints_posOpMonotoneNormalizedSet_iff`,
  `OperatorMonotone.mem_extremePoints_posOpMonotoneNormalizedIoi_iff`.
* `\label{lowner-theorem-from-hansen}`, `\eqref{lowner-theory-weak}` (lines 806–812), and
  concluding Löwner theorem (lines 1059–1071):
  `OperatorMonotone.exists_regular_measure_loewner_integral`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioi_loewner_integral`,
  `OperatorMonotone.isProbabilityMeasure_iff_loewner_integral_one`,
  `OperatorMonotone.eq_of_loewner_integral_eq`,
  `OperatorMonotone.loewner_theorem`.

## Formalization Notes

* Section 4.4, unnumbered Proposition (`loewner_theorem_review.tex`, lines 993–1003,
  `arXiv:2510.00121v2`, citing Hansen, Corollary 4.7): there is a statement discrepancy in omitting
  the normalization hypothesis `f(1) = 1` (and writing `(f'(t))²` for `(f(t))²` in the quotient
  derivative on line 998). Without `f(1) = 1`, `f(t) = 2t` is a positive operator monotone function
  on `(0, ∞)` satisfying `f'(1) = 2 > 1` (`OperatorMonotone.counterexample_deriv_one_gt_one`). For
  arbitrary positive operator monotone `f` on `(0, ∞)`, the sharp bound is `0 ≤ t * f'(t) ≤ f(t)`
  and hence `0 ≤ f'(1) ≤ f(1)` (`OperatorMonotone.deriv_nonneg_and_mul_deriv_le`,
  `OperatorMonotone.deriv_one_bounds_of_mapsTo_Ioi`); under the normalization `f(1) = 1` (as in
  Hansen, Corollary 4.7, and throughout `P₁` in the sequel), `f'(1) + (t f(t)⁻¹)'|_{t=1} = 1` and
  `0 ≤ f'(1) ≤ 1` hold (`OperatorMonotone.deriv_one_add_deriv_mul_inv_one`,
  `OperatorMonotone.deriv_one_mem_Icc_of_map_one`).
-/

@[expose] public section

namespace Papers.arxiv_2510_00121

namespace OperatorMonotone

open Filter Matrix MeasureTheory Set Topology
open scoped CompactlySupported ENNReal MatrixOrder Matrix.Norms.L2Operator ComplexOrder

universe u

/-! ### Composition and Inversion Transforms of Operator Monotone Functions -/

section Transformations

/-- Composing two operator monotone functions `ψ` on `V` and `φ` on `U` across open sets `U, V ⊆ ℝ`
with `MapsTo φ U V` preserves `C⋆`-algebra operator monotonicity. -/
theorem IsOperatorMonotoneOn.comp {U V : Set ℝ} (hUo : IsOpen U) (hVo : IsOpen V)
    {ψ φ : ℝ → ℝ} (hψ : IsOperatorMonotoneOn.{u} V ψ) (hφ : IsOperatorMonotoneOn.{u} U φ)
    (hmaps : MapsTo φ U V) :
    IsOperatorMonotoneOn.{u} U (fun x ↦ ψ (φ x)) := by
  have hφc : ContinuousOn φ U := hφ.continuousOn hUo
  have hψc : ContinuousOn ψ V := hψ.continuousOn hVo
  rw [isOperatorMonotoneOn_iff] at hψ hφ ⊢
  intro 𝒜 _ _ _ A B hA hB hAU hBU hAB
  have hφA : ContinuousOn φ (spectrum ℝ A) := hφc.mono hAU
  have hφB : ContinuousOn φ (spectrum ℝ B) := hφc.mono hBU
  have hspA : spectrum ℝ (cfc φ A) ⊆ V := by
    rw [cfc_map_spectrum φ A hA hφA]; exact (hmaps.mono_left hAU).image_subset
  have hspB : spectrum ℝ (cfc φ B) ⊆ V := by
    rw [cfc_map_spectrum φ B hB hφB]; exact (hmaps.mono_left hBU).image_subset
  rw [cfc_comp' ψ φ A (hψc.mono ((hmaps.mono_left hAU).image_subset)) hφA hA,
    cfc_comp' ψ φ B (hψc.mono ((hmaps.mono_left hBU).image_subset)) hφB hB]
  exact hψ (cfc_predicate φ A) (cfc_predicate φ B) hspA hspB (hφ hA hB hAU hBU hAB)

/-- Composing two operator antitone functions (`-ψ` operator monotone on `V` and `-φ` operator
monotone on `U`) across open sets `U, V ⊆ ℝ` with `MapsTo φ U V` yields an operator monotone
function `x ↦ ψ (φ x)` on `U`. -/
theorem IsOperatorMonotoneOn.comp_of_neg {U V : Set ℝ} (hUo : IsOpen U) (hVo : IsOpen V)
    {ψ φ : ℝ → ℝ} (hψ : IsOperatorMonotoneOn.{u} V (-ψ))
    (hφ : IsOperatorMonotoneOn.{u} U (-φ)) (hmaps : MapsTo φ U V) :
    IsOperatorMonotoneOn.{u} U (fun x ↦ ψ (φ x)) := by
  have hφc : ContinuousOn φ U := by simpa using (hφ.continuousOn hUo).neg
  have hψc : ContinuousOn ψ V := by simpa using (hψ.continuousOn hVo).neg
  rw [isOperatorMonotoneOn_iff] at hψ hφ ⊢
  intro 𝒜 _ _ _ A B hA hB hAU hBU hAB
  have hφA : ContinuousOn φ (spectrum ℝ A) := hφc.mono hAU
  have hφB : ContinuousOn φ (spectrum ℝ B) := hφc.mono hBU
  have hspA : spectrum ℝ (cfc φ A) ⊆ V := by
    rw [cfc_map_spectrum φ A hA hφA]; exact (hmaps.mono_left hAU).image_subset
  have hspB : spectrum ℝ (cfc φ B) ⊆ V := by
    rw [cfc_map_spectrum φ B hB hφB]; exact (hmaps.mono_left hBU).image_subset
  have hanti_φ : cfc φ B ≤ cfc φ A := by
    have h1 := hφ hA hB hAU hBU hAB
    rwa [show (-φ : ℝ → ℝ) = fun x ↦ -φ x from rfl, cfc_neg φ A, cfc_neg φ B,
      neg_le_neg_iff] at h1
  have hanti_ψ := hψ (cfc_predicate φ B) (cfc_predicate φ A) hspB hspA hanti_φ
  rw [show (-ψ : ℝ → ℝ) = fun x ↦ -ψ x from rfl, cfc_neg ψ (cfc φ B), cfc_neg ψ (cfc φ A),
    neg_le_neg_iff] at hanti_ψ
  rwa [cfc_comp' ψ φ A (hψc.mono ((hmaps.mono_left hAU).image_subset)) hφA hA,
    cfc_comp' ψ φ B (hψc.mono ((hmaps.mono_left hBU).image_subset)) hφB hB]

/-- Precomposing an operator antitone function (`-g` operator monotone on `(0, ∞)`) with `t ↦ t⁻¹`
produces an operator monotone function `t ↦ g t⁻¹` on `(0, ∞)`. -/
theorem IsOperatorMonotoneOn.neg_comp_inv_Ioi {g : ℝ → ℝ}
    (hg : IsOperatorMonotoneOn.{u} (Ioi 0) (-g)) :
    IsOperatorMonotoneOn.{u} (Ioi 0) (fun t ↦ g t⁻¹) :=
  hg.comp_of_neg isOpen_Ioi isOpen_Ioi isOperatorMonotoneOn_Ioi_neg_inv fun _ ht ↦ inv_pos.mpr ht

/-- If `f` is operator monotone on `(0, ∞)` and maps `(0, ∞)` into `[0, ∞)`, then
`t ↦ -t⁻¹ * f t` is operator monotone on `(0, ∞)`. -/
theorem isOperatorMonotoneOn_Ioi_neg_inv_mul_of_mapsTo_Ici {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_nn : MapsTo f (Ioi 0) (Ici 0)) :
    IsOperatorMonotoneOn.{u} (Ioi 0) (fun t ↦ -t⁻¹ * f t) := by
  let x₀ : ℝ := rightLimitZero f
  have hx₀ : 0 ≤ x₀ := rightLimitZero_nonneg_of_mapsTo_Ici hf_nn
  have htend_f := tendsto_nhdsGT_zero_rightLimitZero_of_mapsTo_Ici hf hf_nn
  let g : ℝ → ℝ := fun t ↦ f t - x₀
  have hg : IsOperatorMonotoneOn.{u} (Ioi 0) g :=
    (hf.add isOpen_Ioi (isOperatorMonotoneOn_const (Ioi 0) (-x₀))).congr
      fun t _ ↦ sub_eq_add_neg (f t) x₀
  let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ one_div_pos.mpr (Nat.cast_add_one_pos k)
  have ha_tend0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hg_a : Tendsto (fun k : ℕ ↦ g (a k)) atTop (𝓝 0) := by
    simpa [g, x₀] using (htend_f.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ha_tend0, Eventually.of_forall ha_pos⟩)).sub_const x₀
  have hSg : IsOperatorMonotoneOn.{u} (Ioi 0) (fun t ↦ -t⁻¹ * g t) := by
    refine isOperatorMonotoneOn_of_tendsto (l := atTop) isOpen_Ioi (convex_Ioi 0)
      (Eventually.of_forall fun k ↦ hg.isOperatorMonotoneOn_neg_loewnerTransform_Ioi (ha_pos k)) ?_
    intro t (ht : 0 < t)
    have hlim : Tendsto (fun k : ℕ ↦ -((g t - g (a k)) / (t - a k))) atTop
        (𝓝 (-((g t - 0) / (t - 0)))) :=
      (((tendsto_const_nhds.sub hg_a).div (tendsto_const_nhds.sub ha_tend0)
        (by simpa using ht.ne'))).neg
    rw [show -((g t - 0) / (t - 0)) = -t⁻¹ * g t by simp [div_eq_inv_mul]] at hlim
    refine hlim.congr' ?_
    filter_upwards [ha_tend0.eventually_ne ht.ne] with k hk
    rw [Pi.neg_apply, loewnerTransform_of_ne g (Ne.symm hk)]
  refine (hSg.add isOpen_Ioi (isOperatorMonotoneOn_Ioi_neg_inv.smul hx₀)).congr fun t _ ↦ ?_
  dsimp [g]; ring

/-- **Proposition on transformed operator monotone functions, Part (I)**: if `f` maps `(0, ∞)` into
`(0, ∞)` and is operator monotone on `(0, ∞)`, then `t ↦ -t⁻¹ * f t` is operator monotone on
`(0, ∞)`. -/
theorem isOperatorMonotoneOn_Ioi_neg_inv_mul {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) :
    IsOperatorMonotoneOn.{u} (Ioi 0) (fun t ↦ -t⁻¹ * f t) :=
  isOperatorMonotoneOn_Ioi_neg_inv_mul_of_mapsTo_Ici hf fun _ ht ↦ (hf_pos ht).le

/-- **Proposition on transformed operator monotone functions, Part (II)**: if `f` maps `(0, ∞)` into
`(0, ∞)` and is operator monotone on `(0, ∞)`, then `t ↦ t * (f t)⁻¹` is operator monotone on
`(0, ∞)`. -/
theorem isOperatorMonotoneOn_Ioi_mul_inv {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) :
    IsOperatorMonotoneOn.{u} (Ioi 0) (fun t ↦ t * (f t)⁻¹) := by
  have h1 := isOperatorMonotoneOn_Ioi_neg_inv_mul.{u} hf hf_pos
  have hmaps : MapsTo (fun t ↦ -t⁻¹ * f t) (Ioi 0) (Iio 0) := fun t (ht : 0 < t) ↦ by
    simpa [neg_mul] using neg_lt_zero.mpr (mul_pos (inv_pos.mpr ht) (hf_pos ht))
  refine (isOperatorMonotoneOn_Iio_neg_inv.comp isOpen_Ioi isOpen_Iio h1 hmaps).congr fun t _ ↦ ?_
  dsimp only; rw [neg_mul, inv_neg, neg_neg, mul_inv, inv_inv]

/-- If `f` is operator monotone on `(0, ∞)` and maps `(0, ∞)` into `[0, ∞)`, then
`t ↦ t * f t⁻¹` is operator monotone on `(0, ∞)`. -/
theorem isOperatorMonotoneOn_Ioi_mul_comp_inv_of_mapsTo_Ici {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_nn : MapsTo f (Ioi 0) (Ici 0)) :
    IsOperatorMonotoneOn.{u} (Ioi 0) (fun t ↦ t * f t⁻¹) := by
  have hneg : IsOperatorMonotoneOn.{u} (Ioi 0) (-(fun t ↦ t⁻¹ * f t)) :=
    (isOperatorMonotoneOn_Ioi_neg_inv_mul_of_mapsTo_Ici hf hf_nn).congr fun t _ ↦ by simp [neg_mul]
  exact hneg.neg_comp_inv_Ioi.congr fun t _ ↦ by simp

/-- **Proposition on transformed operator monotone functions, Part (III)**: if `f` maps `(0, ∞)`
into `(0, ∞)` and is operator monotone on `(0, ∞)`, then `t ↦ t * f t⁻¹` is operator monotone on
`(0, ∞)`. -/
theorem isOperatorMonotoneOn_Ioi_mul_comp_inv {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) :
    IsOperatorMonotoneOn.{u} (Ioi 0) (fun t ↦ t * f t⁻¹) :=
  isOperatorMonotoneOn_Ioi_mul_comp_inv_of_mapsTo_Ici hf fun _ ht ↦ (hf_pos ht).le

/-- **Transformed positive operator monotone functions (Parts (I)–(III))**: for any operator
monotone function `f` mapping `(0, ∞)` into `(0, ∞)`, the three functions `t ↦ -t⁻¹ * f t`,
`t ↦ t * (f t)⁻¹`, and `t ↦ t * f t⁻¹` are all operator monotone on `(0, ∞)`. -/
theorem several_operator_monotone_functions {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) :
    IsOperatorMonotoneOn.{u} (Ioi 0) (fun t ↦ -t⁻¹ * f t) ∧
      IsOperatorMonotoneOn.{u} (Ioi 0) (fun t ↦ t * (f t)⁻¹) ∧
      IsOperatorMonotoneOn.{u} (Ioi 0) (fun t ↦ t * f t⁻¹) :=
  ⟨isOperatorMonotoneOn_Ioi_neg_inv_mul hf hf_pos,
    isOperatorMonotoneOn_Ioi_mul_inv hf hf_pos,
    isOperatorMonotoneOn_Ioi_mul_comp_inv hf hf_pos⟩

end Transformations

/-! ### Derivative Bounds at `1`, Counterexample, and Divided-Difference Determinant Inequality -/

section DerivativeBoundsAndRigidity

/-- Every operator monotone function `f` on `(0, ∞)` has nonnegative derivative `0 ≤ deriv f t` at
every `t > 0`. -/
theorem IsOperatorMonotoneOn.deriv_nonneg_Ioi {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) {t : ℝ} (ht : 0 < t) :
    0 ≤ deriv f t := by
  have hmono : MonotoneOn f (Ioi 0) := (hf.isOperatorMonotoneOrderOn 1).monotoneOn zero_lt_one
  have hd : HasDerivAt f (deriv f t) t :=
    ((hf.differentiableOn_Ioi t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [smul_eq_mul, inv_mul_eq_div]
  exact div_nonneg (sub_nonneg.mpr (hmono ht (add_pos ht hh) (by linarith))) hh.le

/-- **Counterexample to unnormalized `f'(1) ≤ 1`**: `f(t) = 2 * t` is operator monotone on `(0, ∞)`
and maps `(0, ∞)` into `(0, ∞)`, yet `deriv f 1 = 2` so `¬ deriv f 1 ≤ 1`. -/
theorem counterexample_deriv_one_gt_one :
    IsOperatorMonotoneOn.{u} (Ioi 0) (fun t : ℝ ↦ 2 * t) ∧
      MapsTo (fun t : ℝ ↦ 2 * t) (Ioi 0) (Ioi 0) ∧
      deriv (fun t : ℝ ↦ 2 * t) 1 = 2 ∧
      ¬ deriv (fun t : ℝ ↦ 2 * t) 1 ≤ 1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)
  exact ⟨(isOperatorMonotoneOn_id (Ioi 0)).smul (by norm_num),
    fun t (ht : 0 < t) ↦ mul_pos two_pos ht, hd.deriv, by rw [hd.deriv]; norm_num⟩

/-- Negation of the unnormalized bound `∀ f, ... → deriv f 1 ≤ 1` for positive operator monotone
functions on `(0, ∞)`. -/
theorem not_forall_deriv_one_le_one_of_mapsTo_Ioi :
    ¬ ∀ f : ℝ → ℝ, IsOperatorMonotoneOn.{u} (Ioi 0) f →
      MapsTo f (Ioi 0) (Ioi 0) → deriv f 1 ≤ 1 := by
  intro H
  obtain ⟨hf, hf_pos, _, hnot⟩ := counterexample_deriv_one_gt_one.{u}
  exact hnot (H _ hf hf_pos)

/-- Quotient derivative formula `(t * (f t)⁻¹)' = (f t - t * f'(t)) / (f t)^2` for any positive
operator monotone function `f` on `(0, ∞)` at `t > 0`. -/
theorem hasDerivAt_mul_inv_of_isOperatorMonotoneOn {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_pos : MapsTo f (Ioi 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ s * (f s)⁻¹) ((f t - t * deriv f t) / (f t) ^ 2) t := by
  have hdf : HasDerivAt f (deriv f t) t :=
    ((hf.differentiableOn_Ioi t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
  have hdiv := (hasDerivAt_id t).div hdf (hf_pos ht).ne'
  refine (hdiv.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ div_eq_mul_inv s (f s))).congr_deriv ?_
  dsimp only [id_eq]; ring

/-- **Sharp derivative bounds on `(0, ∞)`**: for any operator monotone function `f` mapping `(0, ∞)`
into `(0, ∞)` and any `t > 0`, `0 ≤ deriv f t` and `t * deriv f t ≤ f t`. -/
theorem deriv_nonneg_and_mul_deriv_le {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_pos : MapsTo f (Ioi 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    0 ≤ deriv f t ∧ t * deriv f t ≤ f t := by
  refine ⟨hf.deriv_nonneg_Ioi ht, ?_⟩
  have hg' : 0 ≤ deriv (fun s ↦ s * (f s)⁻¹) t :=
    (isOperatorMonotoneOn_Ioi_mul_inv hf hf_pos).deriv_nonneg_Ioi ht
  rw [(hasDerivAt_mul_inv_of_isOperatorMonotoneOn hf hf_pos ht).deriv] at hg'
  have hnum : 0 ≤ f t - t * deriv f t := ((div_nonneg_iff.mp hg').resolve_right
    (not_and_of_not_right _ (not_le_of_gt (sq_pos_of_pos (hf_pos ht))))).1
  linarith

/-- **Sharp derivative bounds at `1` without normalization**: if `f` maps `(0, ∞)` into `(0, ∞)` and
is operator monotone on `(0, ∞)`, then `0 ≤ deriv f 1 ≤ f 1`. -/
theorem deriv_one_bounds_of_mapsTo_Ioi {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) :
    0 ≤ deriv f 1 ∧ deriv f 1 ≤ f 1 := by
  simpa using deriv_nonneg_and_mul_deriv_le hf hf_pos zero_lt_one

/-- **Derivative sum identity at `1` for normalized positive operator monotone functions**: if `f`
is operator monotone on `(0, ∞)`, maps `(0, ∞)` into `(0, ∞)`, and satisfies `f 1 = 1`, then
`deriv f 1 + deriv (fun t ↦ t * (f t)⁻¹) 1 = 1`. -/
theorem deriv_one_add_deriv_mul_inv_one {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_pos : MapsTo f (Ioi 0) (Ioi 0))
    (hf1 : f 1 = 1) :
    deriv f 1 + deriv (fun t ↦ t * (f t)⁻¹) 1 = 1 := by
  rw [(hasDerivAt_mul_inv_of_isOperatorMonotoneOn hf hf_pos zero_lt_one).deriv, hf1]; ring

/-- **Derivative bounds `0 ≤ f'(1) ≤ 1` for normalized positive operator monotone functions**: if
`f` is operator monotone on `(0, ∞)`, maps `(0, ∞)` into `(0, ∞)`, and satisfies `f 1 = 1`, then
`deriv f 1 ∈ Set.Icc 0 1`. -/
theorem deriv_one_mem_Icc_of_map_one {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_pos : MapsTo f (Ioi 0) (Ioi 0))
    (hf1 : f 1 = 1) :
    deriv f 1 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, hle⟩ := deriv_one_bounds_of_mapsTo_Ioi hf hf_pos
  exact ⟨h0, hle.trans_eq hf1⟩

/-- Every `f ∈ posOpMonotoneNormalizedSet` satisfies `deriv f 1 ∈ Set.Icc 0 1`. -/
theorem deriv_one_mem_Icc_of_mem_posOpMonotoneNormalizedSet {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet) :
    deriv f 1 ∈ Icc (0 : ℝ) 1 :=
  deriv_one_mem_Icc_of_map_one (isOperatorMonotoneOn_of_mem_posOpMonotoneNormalizedSet.{0} hf)
    (mapsTo_of_mem_posOpMonotoneNormalizedSet hf)
    (apply_one_of_mem_posOpMonotoneNormalizedSet hf)

/-- **`2 × 2` divided-difference determinant inequality**: for any operator monotone function `f` on
`(0, ∞)` and any `t₁ > 0`, `t₂ > 0`, `|firstDividedDiff f t₁ t₂| ^ 2 ≤ deriv f t₁ * deriv f t₂`. -/
theorem sq_abs_firstDividedDiff_le_deriv_mul_deriv {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    |firstDividedDiff f t₁ t₂| ^ 2 ≤ deriv f t₁ * deriv f t₂ := by
  have hpsd_all := (isOperatorMonotoneOrderOn_iff_posSemidef_firstDividedDiffMatrix_of_isOpen
    isOpen_Ioi (convex_Ioi 0) hf.contDiffOn_one_Ioi).mp (hf.isOperatorMonotoneOrderOn 2)
  have hnode : ∀ i : Fin 2, (![t₁, t₂] : Fin 2 → ℝ) i ∈ Ioi (0 : ℝ) := by
    intro i; fin_cases i <;> assumption
  have hdet : 0 ≤ (firstDividedDiffMatrix f ![t₁, t₂]).det := (hpsd_all ![t₁, t₂] hnode).det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [firstDividedDiffMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    firstDividedDiff_self] at hdet
  rw [firstDividedDiff_comm f t₂ t₁] at hdet
  rw [sq_abs]
  nlinarith

/-- Off-diagonal quotient form of the `2 × 2` divided-difference determinant inequality: for any
operator monotone function `f` on `(0, ∞)` and distinct `t₁ > 0`, `t₂ > 0`,
`|(f t₁ - f t₂) / (t₁ - t₂)| ^ 2 ≤ deriv f t₁ * deriv f t₂`. -/
theorem sq_abs_div_sub_le_deriv_mul_deriv {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hne : t₁ ≠ t₂) :
    |(f t₁ - f t₂) / (t₁ - t₂)| ^ 2 ≤ deriv f t₁ * deriv f t₂ := by
  have h := sq_abs_firstDividedDiff_le_deriv_mul_deriv hf ht₂ ht₁
  rwa [firstDividedDiff_of_ne f (Ne.symm hne), mul_comm (deriv f t₂)] at h

/-- **Boundary rigidity at `f'(1) = 0`**: if `f` is operator monotone on `(0, ∞)` with `f 1 = 1`
and `deriv f 1 = 0`, then `f t = 1` for every `t > 0`. -/
theorem eq_one_on_Ioi_of_deriv_one_eq_zero {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf1 : f 1 = 1) (hd0 : deriv f 1 = 0)
    {t : ℝ} (ht : 0 < t) :
    f t = 1 := by
  by_cases ht1 : t = 1
  · subst ht1; exact hf1
  · have hsq := sq_abs_div_sub_le_deriv_mul_deriv hf ht zero_lt_one ht1
    rw [hd0, mul_zero, sq_abs] at hsq
    have hq0 : (f t - f 1) / (t - 1) = 0 := by nlinarith [sq_nonneg ((f t - f 1) / (t - 1))]
    have hnum0 : f t - f 1 = 0 := (div_eq_zero_iff.mp hq0).resolve_right (sub_ne_zero.mpr ht1)
    linarith [hf1]

/-- **Boundary rigidity at `f'(1) = 1`**: if `f` is operator monotone on `(0, ∞)`, maps `(0, ∞)`
into `(0, ∞)`, and satisfies `f 1 = 1` and `deriv f 1 = 1`, then `f t = t` for every `t > 0`. -/
theorem eq_id_on_Ioi_of_deriv_one_eq_one {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_pos : MapsTo f (Ioi 0) (Ioi 0))
    (hf1 : f 1 = 1) (hd1 : deriv f 1 = 1) {t : ℝ} (ht : 0 < t) :
    f t = t := by
  let g : ℝ → ℝ := fun s ↦ s * (f s)⁻¹
  have hg : IsOperatorMonotoneOn.{u} (Ioi 0) g := isOperatorMonotoneOn_Ioi_mul_inv hf hf_pos
  have hsum := deriv_one_add_deriv_mul_inv_one hf hf_pos hf1
  have hgt : g t = 1 :=
    eq_one_on_Ioi_of_deriv_one_eq_zero hg (by simp [g, hf1]) (by linarith [hd1, hsum]) ht
  change t * (f t)⁻¹ = 1 at hgt
  exact ((mul_inv_eq_one₀ (hf_pos ht).ne').mp hgt).symm

/-- Zero-extended equality for `f ∈ posOpMonotoneNormalizedSet` with `deriv f 1 = 0`. -/
theorem eq_const_one_of_mem_posOpMonotoneNormalizedSet {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet) (hd0 : deriv f 1 = 0) :
    f = fun x : ℝ ↦ if 0 < x then 1 else 0 := by
  ext x
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    exact eq_one_on_Ioi_of_deriv_one_eq_zero
      (isOperatorMonotoneOn_of_mem_posOpMonotoneNormalizedSet.{0} hf)
      (apply_one_of_mem_posOpMonotoneNormalizedSet hf) hd0 hx
  · rw [ite_eq_right hx]
    exact apply_eq_zero_of_mem_posOpMonotoneNormalizedSet hf (not_lt.mp hx)

/-- Zero-extended equality for `f ∈ posOpMonotoneNormalizedSet` with `deriv f 1 = 1`. -/
theorem eq_id_of_mem_posOpMonotoneNormalizedSet {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet) (hd1 : deriv f 1 = 1) :
    f = fun x : ℝ ↦ if 0 < x then x else 0 := by
  ext x
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    exact eq_id_on_Ioi_of_deriv_one_eq_one
      (isOperatorMonotoneOn_of_mem_posOpMonotoneNormalizedSet.{0} hf)
      (mapsTo_of_mem_posOpMonotoneNormalizedSet hf)
      (apply_one_of_mem_posOpMonotoneNormalizedSet hf) hd1 hx
  · rw [ite_eq_right hx]
    exact apply_eq_zero_of_mem_posOpMonotoneNormalizedSet hf (not_lt.mp hx)

/-- **Extreme-point lemma for `f'(1) = 0` or `f'(1) = 1`**: if `f ∈ posOpMonotoneNormalizedSet`
satisfies `deriv f 1 = 0` or `deriv f 1 = 1`, then `f` is an extreme point of
`posOpMonotoneNormalizedSet` (and equals `1` or `id` on `(0, ∞)` respectively). -/
theorem mem_extremePoints_of_deriv_one_eq_zero_or_one {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet) (hd : deriv f 1 = 0 ∨ deriv f 1 = 1) :
    f ∈ posOpMonotoneNormalizedSet.extremePoints ℝ ∧
      (deriv f 1 = 0 → ∀ t > 0, f t = 1) ∧
      (deriv f 1 = 1 → ∀ t > 0, f t = t) := by
  refine ⟨mem_extremePoints_iff_left.mpr ⟨hf, fun h₁ hh₁ h₂ hh₂ hseg ↦ ?_⟩,
    fun hd0 t ht ↦ eq_one_on_Ioi_of_deriv_one_eq_zero
      (isOperatorMonotoneOn_of_mem_posOpMonotoneNormalizedSet.{0} hf)
      (apply_one_of_mem_posOpMonotoneNormalizedSet hf) hd0 ht,
    fun hd1 t ht ↦ eq_id_on_Ioi_of_deriv_one_eq_one
      (isOperatorMonotoneOn_of_mem_posOpMonotoneNormalizedSet.{0} hf)
      (mapsTo_of_mem_posOpMonotoneNormalizedSet hf)
      (apply_one_of_mem_posOpMonotoneNormalizedSet hf) hd1 ht⟩
  obtain ⟨a, b, ha, hb, hab, hmix⟩ := hseg
  have hd_h₁ : HasDerivAt h₁ (deriv h₁ 1) 1 :=
    (((isOperatorMonotoneOn_of_mem_posOpMonotoneNormalizedSet.{0} hh₁).differentiableOn_Ioi 1
      zero_lt_one).differentiableAt (isOpen_Ioi.mem_nhds zero_lt_one)).hasDerivAt
  have hd_h₂ : HasDerivAt h₂ (deriv h₂ 1) 1 :=
    (((isOperatorMonotoneOn_of_mem_posOpMonotoneNormalizedSet.{0} hh₂).differentiableOn_Ioi 1
      zero_lt_one).differentiableAt (isOpen_Ioi.mem_nhds zero_lt_one)).hasDerivAt
  have hdf_eq : deriv f 1 = a * deriv h₁ 1 + b * deriv h₂ 1 := by
    rw [← hmix, ((hd_h₁.const_smul a).add (hd_h₂.const_smul b)).deriv, smul_eq_mul, smul_eq_mul]
  obtain ⟨hb₁_lo, hb₁_hi⟩ := deriv_one_mem_Icc_of_mem_posOpMonotoneNormalizedSet hh₁
  obtain ⟨hb₂_lo, hb₂_hi⟩ := deriv_one_mem_Icc_of_mem_posOpMonotoneNormalizedSet hh₂
  rcases hd with hd0 | hd1
  · rw [eq_const_one_of_mem_posOpMonotoneNormalizedSet hh₁ (by nlinarith),
      eq_const_one_of_mem_posOpMonotoneNormalizedSet hf hd0]
  · rw [eq_id_of_mem_posOpMonotoneNormalizedSet hh₁ (by nlinarith),
      eq_id_of_mem_posOpMonotoneNormalizedSet hf hd1]

end DerivativeBoundsAndRigidity

/-! ### The Löwner Rational Kernel and Extreme-Point Characterization -/

section ExtremePointCharacterization

/-- The Löwner rational kernel `loewnerKernel lam t = t / (lam + (1 - lam) * t)` for `lam, t : ℝ`.
-/
noncomputable def loewnerKernel (lam t : ℝ) : ℝ :=
  t / (lam + (1 - lam) * t)

/-- Definitional unfolding of `OperatorMonotone.loewnerKernel`. -/
theorem loewnerKernel_def (lam t : ℝ) :
    loewnerKernel lam t = t / (lam + (1 - lam) * t) := rfl

@[simp, grind =]
theorem loewnerKernel_one_left (t : ℝ) : loewnerKernel 1 t = t := by
  simp [loewnerKernel_def]

@[simp, grind =]
theorem loewnerKernel_one_right (lam : ℝ) : loewnerKernel lam 1 = 1 := by
  rw [loewnerKernel_def, show lam + (1 - lam) * 1 = 1 by ring, div_one]

@[simp, grind =]
theorem loewnerKernel_zero_right (lam : ℝ) : loewnerKernel lam 0 = 0 := by
  simp [loewnerKernel_def]

/-- At `lam = 0`, `loewnerKernel 0 t = 1` for every `t ≠ 0`. -/
theorem loewnerKernel_zero_left {t : ℝ} (ht : t ≠ 0) : loewnerKernel 0 t = 1 := by
  simp [loewnerKernel_def, ht]

/-- Strict positivity of the denominator `lam + (1 - lam) * t` for `lam ∈ [0, 1]` and `t > 0`. -/
theorem loewnerKernel_denom_pos {lam t : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    0 < lam + (1 - lam) * t := by
  rcases hlam.1.eq_or_lt with rfl | hlam_pos
  · simpa using ht
  · exact add_pos_of_pos_of_nonneg hlam_pos (mul_nonneg (sub_nonneg.mpr hlam.2) ht.le)

/-- Strict positivity `0 < loewnerKernel lam t` for `lam ∈ [0, 1]` and `t > 0`. -/
theorem loewnerKernel_pos {lam t : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    0 < loewnerKernel lam t :=
  div_pos ht (loewnerKernel_denom_pos hlam ht)

/-- Two-sided convex denominator bounds `min 1 t ≤ lam + (1 - lam) * t ≤ max 1 t` for
`lam ∈ [0, 1]`. -/
theorem loewnerKernel_denom_mem_Icc {lam t : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    lam + (1 - lam) * t ∈ Icc (min 1 t) (max 1 t) := by
  rcases le_total 1 t with h1t | ht1
  · rw [min_eq_left h1t, max_eq_right h1t]
    exact ⟨by nlinarith [hlam.1, hlam.2], by nlinarith [hlam.1, hlam.2]⟩
  · rw [min_eq_right ht1, max_eq_left ht1]
    exact ⟨by nlinarith [hlam.1, hlam.2], by nlinarith [hlam.1, hlam.2]⟩

/-- For every `lam ∈ [0, 1]`, `loewnerKernel lam` is operator monotone on `(0, ∞)` across all
unital `C⋆`-algebras. -/
theorem isOperatorMonotoneOn_Ioi_loewnerKernel {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    IsOperatorMonotoneOn.{u} (Ioi 0) (loewnerKernel lam) := by
  rcases hlam.1.eq_or_lt with rfl | h0
  · exact (isOperatorMonotoneOn_const (Ioi 0) 1).congr fun t (ht : 0 < t) ↦
      (loewnerKernel_zero_left ht.ne').symm
  · rcases hlam.2.eq_or_lt with rfl | h1
    · exact (isOperatorMonotoneOn_id (Ioi 0)).congr fun t _ ↦ (loewnerKernel_one_left t).symm
    · have h1m : 0 < 1 - lam := sub_pos.mpr h1
      have hshift := isOperatorMonotoneOn_Ioi_neg_inv.{u}.add_right_Ioi (div_nonneg h0.le h1m.le)
      have hscaled := hshift.smul (div_nonneg h0.le (sq_nonneg (1 - lam)))
      refine ((isOperatorMonotoneOn_const.{u} (Ioi 0) (1 - lam)⁻¹).add isOpen_Ioi hscaled).congr
        fun t (ht : 0 < t) ↦ ?_
      dsimp only; rw [loewnerKernel_def]
      have hden : lam + (1 - lam) * t ≠ 0 := (loewnerKernel_denom_pos hlam ht).ne'
      have h1m_ne : 1 - lam ≠ 0 := h1m.ne'
      have ht_add : t + lam / (1 - lam) ≠ 0 := (add_pos ht (div_pos h0 h1m)).ne'
      field_simp [hden, h1m_ne, ht_add]; ring

/-- Derivative of `loewnerKernel lam` on `(0, ∞)` for `lam ∈ [0, 1]`. -/
theorem hasDerivAt_loewnerKernel {lam t : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    HasDerivAt (loewnerKernel lam) (lam / (lam + (1 - lam) * t) ^ 2) t := by
  have hden_hd : HasDerivAt (fun s : ℝ ↦ lam + (1 - lam) * s) (1 - lam) t := by
    simpa using ((hasDerivAt_id t).const_mul (1 - lam)).const_add lam
  refine ((hasDerivAt_id t).div hden_hd (loewnerKernel_denom_pos hlam ht).ne').congr_deriv ?_
  dsimp only [id_eq]; ring

/-- At `t = 1`, `deriv (loewnerKernel lam) 1 = lam` for every `lam ∈ [0, 1]`. -/
theorem deriv_loewnerKernel_one {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    deriv (loewnerKernel lam) 1 = lam := by
  rw [(hasDerivAt_loewnerKernel hlam zero_lt_one).deriv]; ring

/-- Zero-extended Löwner kernel on `ℝ`, equal to `loewnerKernel lam x` for `x > 0` and `0` for
`x ≤ 0`. -/
noncomputable def loewnerKernelExt (lam x : ℝ) : ℝ :=
  if 0 < x then loewnerKernel lam x else 0

/-- Definitional unfolding of `OperatorMonotone.loewnerKernelExt`. -/
theorem loewnerKernelExt_def (lam x : ℝ) :
    loewnerKernelExt lam x = if 0 < x then loewnerKernel lam x else 0 := rfl

/-- Evaluation of `loewnerKernelExt lam` on `(0, ∞)`. -/
theorem loewnerKernelExt_of_pos (lam : ℝ) {x : ℝ} (hx : 0 < x) :
    loewnerKernelExt lam x = loewnerKernel lam x := ite_eq_left hx

/-- Evaluation of `loewnerKernelExt lam` on `(-∞, 0]`. -/
theorem loewnerKernelExt_of_nonpos (lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    loewnerKernelExt lam x = 0 := ite_eq_right (not_lt.mpr hx)

/-- For every `lam ∈ [0, 1]`, `loewnerKernelExt lam` belongs to `posOpMonotoneNormalizedSet`. -/
theorem loewnerKernelExt_mem_posOpMonotoneNormalizedSet {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    loewnerKernelExt lam ∈ posOpMonotoneNormalizedSet := by
  rw [mem_posOpMonotoneNormalizedSet_iff]
  refine ⟨(isOperatorMonotoneOn_Ioi_loewnerKernel.{0} hlam).congr
      fun x (hx : 0 < x) ↦ (loewnerKernelExt_of_pos lam hx).symm,
    fun x (hx : 0 < x) ↦ ?_, ?_, fun x hx ↦ loewnerKernelExt_of_nonpos lam hx⟩
  · rw [mem_Ioi, loewnerKernelExt_of_pos lam hx]; exact loewnerKernel_pos hlam hx
  · rw [loewnerKernelExt_of_pos lam zero_lt_one, loewnerKernel_one_right]

/-- At `t = 1`, `deriv (loewnerKernelExt lam) 1 = lam` for every `lam ∈ [0, 1]`. -/
theorem deriv_loewnerKernelExt_one {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    deriv (loewnerKernelExt lam) 1 = lam := by
  have heq : loewnerKernelExt lam =ᶠ[𝓝 1] loewnerKernel lam := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with x hx
    exact loewnerKernelExt_of_pos lam hx
  rw [heq.deriv_eq, deriv_loewnerKernel_one hlam]

/-- If `h` is operator monotone on `(0, ∞)` and `0 < deriv h t₁` at `t₁ > 0`, then
`0 < loewnerTransform h t₁ s` for every `s > 0`. -/
theorem loewnerTransform_pos_of_deriv_pos {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn.{u} (Ioi 0) h) {t₁ : ℝ} (ht₁ : 0 < t₁) (hd : 0 < deriv h t₁)
    {s : ℝ} (hs : 0 < s) :
    0 < loewnerTransform h t₁ s := by
  have hnegL := hh.isOperatorMonotoneOn_neg_loewnerTransform_Ioi ht₁
  have hanti_L : ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → u ≤ v →
      loewnerTransform h t₁ v ≤ loewnerTransform h t₁ u := fun u v hu hv huv ↦
    neg_le_neg_iff.mp (((hnegL.isOperatorMonotoneOrderOn 1).monotoneOn zero_lt_one) hu hv huv)
  rcases le_or_gt s t₁ with hst₁ | ht₁s
  · exact hd.trans_le ((loewnerTransform_self h t₁).symm.trans_le (hanti_L hs ht₁ hst₁))
  · have hh_mono : MonotoneOn h (Ioi 0) := (hh.isOperatorMonotoneOrderOn 1).monotoneOn zero_lt_one
    have hnn : 0 ≤ loewnerTransform h t₁ s := by
      rw [loewnerTransform_of_ne h ht₁s.ne']
      exact div_nonneg (sub_nonneg.mpr (hh_mono ht₁ hs ht₁s.le)) (sub_pos.mpr ht₁s).le
    rcases hnn.eq_or_lt with hzero | hpos
    · exfalso
      rw [loewnerTransform_of_ne h ht₁s.ne'] at hzero
      have hsub0 : h s - h t₁ = 0 :=
        (div_eq_zero_iff.mp hzero.symm).resolve_right (sub_ne_zero.mpr ht₁s.ne')
      have hconst : ∀ u ∈ Ioo t₁ s, (-loewnerTransform h t₁) u = 0 := fun u ⟨hut₁, hus⟩ ↦ by
        have hle1 : h t₁ ≤ h u := hh_mono ht₁ (ht₁.trans hut₁) hut₁.le
        have hle2 : h u ≤ h s := hh_mono (ht₁.trans hut₁) hs hus.le
        rw [Pi.neg_apply, loewnerTransform_of_ne h hut₁.ne', show h u = h t₁ by linarith,
          sub_self, zero_div, neg_zero]
      have htend := (((hnegL.continuousOn isOpen_Ioi) t₁ ht₁).continuousAt
        (isOpen_Ioi.mem_nhds ht₁)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t₁))
      have hlim0 : Tendsto (-loewnerTransform h t₁) (𝓝[>] t₁) (𝓝 0) :=
        tendsto_const_nhds.congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₁s) fun u hu ↦ (hconst u hu).symm)
      have heq0 := tendsto_nhds_unique htend hlim0
      rw [Pi.neg_apply, loewnerTransform_self, neg_eq_zero] at heq0
      linarith
    · exact hpos

/-- **Extreme points of `P₁` have the Löwner rational form**: every extreme point
`f ∈ posOpMonotoneNormalizedSet.extremePoints ℝ` satisfies
`f t = t / (deriv f 1 + (1 - deriv f 1) * t)` for all `t > 0`. -/
theorem apply_eq_loewnerKernel_of_mem_extremePoints {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet.extremePoints ℝ) {t : ℝ} (ht : 0 < t) :
    f t = t / (deriv f 1 + (1 - deriv f 1) * t) := by
  have hf_mem : f ∈ posOpMonotoneNormalizedSet := hf.1
  have hf_op := isOperatorMonotoneOn_of_mem_posOpMonotoneNormalizedSet.{0} hf_mem
  have hf_pos := mapsTo_of_mem_posOpMonotoneNormalizedSet hf_mem
  have hf1 := apply_one_of_mem_posOpMonotoneNormalizedSet hf_mem
  let lam : ℝ := deriv f 1
  obtain ⟨hlam0, hlam1⟩ := deriv_one_mem_Icc_of_mem_posOpMonotoneNormalizedSet hf_mem
  rcases hlam0.eq_or_lt with h0 | h0_pos
  · have hd0 : deriv f 1 = 0 := h0.symm
    rw [hd0, eq_one_on_Ioi_of_deriv_one_eq_zero hf_op hf1 hd0 ht, zero_add, sub_zero, one_mul,
      div_self ht.ne']
  · rcases hlam1.eq_or_lt with h1 | h1_lt
    · have hd1 : deriv f 1 = 1 := h1
      rw [hd1, eq_id_on_Ioi_of_deriv_one_eq_one hf_op hf_pos hf1 hd1 ht]; simp
    · have h1m_pos : 0 < 1 - lam := sub_pos.mpr h1_lt
      let g : ℝ → ℝ := fun s ↦ s * f s⁻¹
      have hg_op : IsOperatorMonotoneOn.{0} (Ioi 0) g :=
        isOperatorMonotoneOn_Ioi_mul_comp_inv hf_op hf_pos
      have hdf_one : HasDerivAt f lam 1 :=
        ((hf_op.differentiableOn_Ioi 1 zero_lt_one).differentiableAt
          (isOpen_Ioi.mem_nhds zero_lt_one)).hasDerivAt
      have hdg_one : HasDerivAt g (1 - lam) 1 := by
        have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-((1 : ℝ) ^ 2)⁻¹) (1 : ℝ) :=
          hasDerivAt_inv one_ne_zero
        have hdf_inv : HasDerivAt f lam (1 : ℝ)⁻¹ := by simpa using hdf_one
        have hcomp : HasDerivAt (fun s : ℝ ↦ f s⁻¹) (lam * (-((1 : ℝ) ^ 2)⁻¹)) (1 : ℝ) :=
          hdf_inv.comp (1 : ℝ) hinv
        exact ((hasDerivAt_id (1 : ℝ)).mul hcomp).congr_deriv
          (by dsimp only [id_eq]; rw [inv_one, hf1]; ring)
      have hg_deriv : deriv g 1 = 1 - lam := hdg_one.deriv
      let f₁ : ℝ → ℝ := fun s ↦ if 0 < s then (s / lam) * loewnerTransform f 1 s else 0
      let f₂ : ℝ → ℝ := fun s ↦ if 0 < s then (1 - lam)⁻¹ * loewnerTransform g 1 s⁻¹ else 0
      have hf₁_mem : f₁ ∈ posOpMonotoneNormalizedSet := by
        rw [mem_posOpMonotoneNormalizedSet_iff]
        have hLf_inv :=
          (hf_op.isOperatorMonotoneOn_neg_loewnerTransform_Ioi zero_lt_one).neg_comp_inv_Ioi
        have hLf_pos : ∀ ⦃s : ℝ⦄, 0 < s → 0 < loewnerTransform f 1 s := fun s hs ↦
          loewnerTransform_pos_of_deriv_pos hf_op zero_lt_one h0_pos hs
        have hmul_Lf : IsOperatorMonotoneOn.{0} (Ioi 0) (fun s ↦ s * loewnerTransform f 1 s) :=
          (isOperatorMonotoneOn_Ioi_mul_comp_inv hLf_inv
            fun s (hs : 0 < s) ↦ hLf_pos (inv_pos.mpr hs)).congr fun s _ ↦ by simp
        refine ⟨(hmul_Lf.smul (inv_nonneg.mpr h0_pos.le)).congr fun s (hs : 0 < s) ↦ ?_,
          fun s (hs : 0 < s) ↦ ?_, ?_, fun x hx ↦ ite_eq_right (not_lt.mpr hx)⟩
        · dsimp only [f₁]; rw [ite_eq_left hs]; ring
        · dsimp only [f₁]; rw [mem_Ioi, ite_eq_left hs]
          exact mul_pos (div_pos hs h0_pos) (hLf_pos hs)
        · dsimp only [f₁]; rw [ite_eq_left zero_lt_one, loewnerTransform_self]
          exact div_mul_cancel₀ 1 h0_pos.ne'
      have hf₂_mem : f₂ ∈ posOpMonotoneNormalizedSet := by
        rw [mem_posOpMonotoneNormalizedSet_iff]
        have hLg_inv :=
          (hg_op.isOperatorMonotoneOn_neg_loewnerTransform_Ioi zero_lt_one).neg_comp_inv_Ioi
        have hLg_pos : ∀ ⦃s : ℝ⦄, 0 < s → 0 < loewnerTransform g 1 s := fun s hs ↦
          loewnerTransform_pos_of_deriv_pos hg_op zero_lt_one (hg_deriv.symm ▸ h1m_pos) hs
        refine ⟨(hLg_inv.smul (inv_nonneg.mpr h1m_pos.le)).congr fun s (hs : 0 < s) ↦ ?_,
          fun s (hs : 0 < s) ↦ ?_, ?_, fun x hx ↦ ite_eq_right (not_lt.mpr hx)⟩
        · dsimp only [f₂]; rw [ite_eq_left hs]
        · dsimp only [f₂]; rw [mem_Ioi, ite_eq_left hs]
          exact mul_pos (inv_pos.mpr h1m_pos) (hLg_pos (inv_pos.mpr hs))
        · dsimp only [f₂]
          rw [ite_eq_left zero_lt_one, inv_one, loewnerTransform_self, hg_deriv,
            inv_mul_cancel₀ h1m_pos.ne']
      have hconv_eq : lam • f₁ + (1 - lam) • f₂ = f := by
        ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hs : 0 < s
        · by_cases hs1 : s = 1
          · subst hs1; rw [hf₁_mem.2.2.1, hf₂_mem.2.2.1, hf1]; ring
          · have hsinv1 : s⁻¹ ≠ 1 := inv_ne_one.mpr hs1
            dsimp only [f₁, f₂]
            rw [ite_eq_left hs, ite_eq_left hs, loewnerTransform_of_ne f hs1,
              loewnerTransform_of_ne g hsinv1, hf1, show g 1 = 1 by simp [g, hf1],
              show g s⁻¹ = s⁻¹ * f s by simp [g]]
            have hlam_ne : lam ≠ 0 := h0_pos.ne'
            have h1m_ne : 1 - lam ≠ 0 := h1m_pos.ne'
            have hs_ne : s ≠ 0 := hs.ne'
            have hs1_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
            have hsinv_sub : s⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hsinv1
            field_simp [hlam_ne, h1m_ne, hs_ne, hs1_sub, hsinv_sub]; ring
        · dsimp only [f₁, f₂]
          rw [ite_eq_right hs, ite_eq_right hs,
            apply_eq_zero_of_mem_posOpMonotoneNormalizedSet hf_mem (not_lt.mp hs)]; ring
      have hf₁_eq_f : f₁ = f := (mem_extremePoints_iff_left.mp hf).2 f₁ hf₁_mem f₂ hf₂_mem
        ⟨lam, 1 - lam, h0_pos, h1m_pos, add_sub_cancel lam 1, hconv_eq⟩
      by_cases ht1 : t = 1
      · subst ht1; rw [hf1]
        change 1 = (1 : ℝ) / (lam + (1 - lam) * 1)
        rw [show lam + (1 - lam) * 1 = 1 by ring, div_one]
      · have hft_eq : (t / lam) * ((f t - 1) / (t - 1)) = f t := by
          have := congr_fun hf₁_eq_f t; dsimp only [f₁] at this
          rwa [ite_eq_left ht, loewnerTransform_of_ne f ht1, hf1] at this
        have hlam_ne : lam ≠ 0 := h0_pos.ne'
        have ht1_sub : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
        have hmul : t * (f t - 1) = f t * (lam * (t - 1)) := by
          field_simp [hlam_ne, ht1_sub] at hft_eq; linarith
        exact eq_div_of_mul_eq (loewnerKernel_denom_pos ⟨hlam0, hlam1⟩ ht).ne' (by linarith)

/-- Every extreme point `f ∈ posOpMonotoneNormalizedSet.extremePoints ℝ` equals
`loewnerKernelExt (deriv f 1)`. -/
theorem eq_loewnerKernelExt_of_mem_extremePoints {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet.extremePoints ℝ) :
    f = loewnerKernelExt (deriv f 1) := by
  ext x
  by_cases hx : 0 < x
  · rw [loewnerKernelExt_of_pos _ hx, loewnerKernel_def]
    exact apply_eq_loewnerKernel_of_mem_extremePoints hf hx
  · rw [loewnerKernelExt_of_nonpos _ (not_lt.mp hx)]
    exact apply_eq_zero_of_mem_posOpMonotoneNormalizedSet hf.1 (not_lt.mp hx)

/-- Linear equivalence of extreme points between `posOpMonotoneNormalizedIoi` and
`posOpMonotoneNormalizedSet` under `extendIoiZeroCLM`. -/
theorem extendIoiZeroCLM_mem_extremePoints_iff {g : Ioi (0 : ℝ) → ℝ} :
    extendIoiZeroCLM g ∈ posOpMonotoneNormalizedSet.extremePoints ℝ ↔
      g ∈ posOpMonotoneNormalizedIoi.extremePoints ℝ := by
  simp only [mem_extremePoints_iff_left, extendIoiZeroCLM_mem_posOpMonotoneNormalizedSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun H g₁ hg₁ g₂ hg₂ hseg ↦ ?_, fun H f₁ hf₁ f₂ hf₂ hseg ↦ ?_⟩
  · obtain ⟨a, b, ha, hb, hab, hmix⟩ := hseg
    have heq := H _ (extendIoiZeroCLM_mem_posOpMonotoneNormalizedSet_iff.mpr hg₁)
      _ (extendIoiZeroCLM_mem_posOpMonotoneNormalizedSet_iff.mpr hg₂)
      ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, hmix]⟩
    simpa using congrArg restrictIoiCLM heq
  · obtain ⟨a, b, ha, hb, hab, hmix⟩ := hseg
    have heq := H _ (restrictIoiCLM_mem_posOpMonotoneNormalizedIoi hf₁)
      _ (restrictIoiCLM_mem_posOpMonotoneNormalizedIoi hf₂)
      ⟨a, b, ha, hb, hab, by simpa [map_add, map_smul] using congrArg restrictIoiCLM hmix⟩
    ext x
    by_cases hx : 0 < x
    · simpa [extendIoiZero_of_pos g hx] using congr_fun heq ⟨x, hx⟩
    · rw [apply_eq_zero_of_mem_posOpMonotoneNormalizedSet hf₁ (not_lt.mp hx),
        extendIoiZeroCLM_apply, extendIoiZero_of_nonpos g (not_lt.mp hx)]

/-- Intrinsic positive half-line form of the extreme-point characterization on
`posOpMonotoneNormalizedIoi`. -/
theorem apply_eq_loewnerKernel_of_mem_extremePoints_Ioi {g : Ioi (0 : ℝ) → ℝ}
    (hg : g ∈ posOpMonotoneNormalizedIoi.extremePoints ℝ) :
    ∃ lam ∈ Icc (0 : ℝ) 1, ∀ t : Ioi (0 : ℝ), g t = t.1 / (lam + (1 - lam) * t.1) := by
  have hext := extendIoiZeroCLM_mem_extremePoints_iff.mpr hg
  refine ⟨deriv (extendIoiZeroCLM g) 1,
    deriv_one_mem_Icc_of_mem_posOpMonotoneNormalizedSet hext.1, fun t ↦ ?_⟩
  simpa [extendIoiZero_of_pos g t.2] using apply_eq_loewnerKernel_of_mem_extremePoints hext t.2

end ExtremePointCharacterization

/-! ### Löwner's Integral Representation Theorem, Converse, and Measure Uniqueness -/

section LoewnerIntegralRepresentation

/-- The Löwner integral of a Borel measure `μ` on `[0, 1]` evaluated at `t : ℝ`:
`loewnerIntegral μ t = ∫ lam : ↥(Icc 0 1), t / (lam.1 + (1 - lam.1) * t) ∂μ`. -/
noncomputable def loewnerIntegral (μ : Measure ↥(Icc (0 : ℝ) 1)) (t : ℝ) : ℝ :=
  ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ

/-- Definitional unfolding of `OperatorMonotone.loewnerIntegral`. -/
theorem loewnerIntegral_def (μ : Measure ↥(Icc (0 : ℝ) 1)) (t : ℝ) :
    loewnerIntegral μ t = ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ := rfl

/-- Continuous map `lam ↦ t / (lam.1 + (1 - lam.1) * t)` on `[0, 1]` for fixed `t > 0`. -/
noncomputable def loewnerKernelContMap (t : ℝ) (ht : 0 < t) : C(↥(Icc (0 : ℝ) 1), ℝ) where
  toFun lam := t / (lam.1 + (1 - lam.1) * t)
  continuous_toFun := continuous_const.div
    (continuous_subtype_val.add ((continuous_const.sub continuous_subtype_val).mul
      continuous_const))
    fun lam ↦ (loewnerKernel_denom_pos lam.2 ht).ne'

/-- Definitional unfolding of `OperatorMonotone.loewnerKernelContMap`. -/
theorem loewnerKernelContMap_def (t : ℝ) (ht : 0 < t) (lam : ↥(Icc (0 : ℝ) 1)) :
    loewnerKernelContMap t ht lam = t / (lam.1 + (1 - lam.1) * t) := rfl

@[simp, grind =]
theorem loewnerKernelContMap_apply (t : ℝ) (ht : 0 < t) (lam : ↥(Icc (0 : ℝ) 1)) :
    loewnerKernelContMap t ht lam = t / (lam.1 + (1 - lam.1) * t) := rfl

/-- For every finite Borel measure `μ` on `[0, 1]` and `t > 0`, the Löwner kernel
`lam ↦ t / (lam.1 + (1 - lam.1) * t)` is Bochner integrable with respect to `μ`. -/
theorem integrable_loewnerKernel (μ : Measure ↥(Icc (0 : ℝ) 1)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun lam : ↥(Icc (0 : ℝ) 1) ↦ t / (lam.1 + (1 - lam.1) * t)) μ :=
  (loewnerKernelContMap t ht).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

@[simp, grind =]
theorem loewnerIntegral_one (μ : Measure ↥(Icc (0 : ℝ) 1)) :
    loewnerIntegral μ 1 = (μ univ).toReal := by
  rw [loewnerIntegral_def]
  have h1 : (fun lam : ↥(Icc (0 : ℝ) 1) ↦ (1 : ℝ) / (lam.1 + (1 - lam.1) * 1)) = fun _ ↦ 1 := by
    ext lam; rw [show lam.1 + (1 - lam.1) * 1 = 1 by ring, div_one]
  rw [h1, integral_const, measureReal_def, smul_eq_mul, mul_one]

private lemma isFiniteMeasure_smul_of_ne_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    IsFiniteMeasure (r • μ) :=
  ⟨by simp [smul_eq_mul, ENNReal.mul_lt_top hr.lt_top (measure_lt_top μ univ)]⟩

private lemma isFiniteMeasure_add_of_finite {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    IsFiniteMeasure (μ₁ + μ₂) :=
  ⟨by simp [ENNReal.add_lt_top, measure_lt_top]⟩

private noncomputable def loewnerParamMap (h : ↥posOpMonotoneNormalizedSet) : ↥(Icc (0 : ℝ) 1) :=
  ⟨2 - 2 / h.1 2, by
    have hb := mem_Icc_min_max_of_map_one
      (isOperatorMonotoneOn_of_mem_posOpMonotoneNormalizedSet.{0} h.2)
      (mapsTo_of_mem_posOpMonotoneNormalizedSet h.2)
      (apply_one_of_mem_posOpMonotoneNormalizedSet h.2) two_pos
    have hlo : 1 ≤ h.1 2 := by simpa using hb.1
    have hhi : h.1 2 ≤ 2 := by simpa using hb.2
    have hpos : 0 < h.1 2 := by linarith
    exact ⟨by linarith [(div_le_iff₀ hpos).mpr (show (2 : ℝ) ≤ 2 * h.1 2 by linarith)],
      by linarith [(one_le_div hpos).mpr hhi]⟩⟩

private lemma continuous_loewnerParamMap : Continuous loewnerParamMap :=
  Continuous.subtype_mk (continuous_const.sub (continuous_const.div
    ((continuous_apply (2 : ℝ)).comp continuous_subtype_val) fun h ↦
      (pos_of_mem_posOpMonotoneNormalizedSet h.2 two_pos).ne')) _

private lemma loewnerParamMap_coe_of_mem_extremePoints {h : ↥posOpMonotoneNormalizedSet}
    (hh : h.1 ∈ posOpMonotoneNormalizedSet.extremePoints ℝ) :
    (loewnerParamMap h).1 = deriv h.1 1 := by
  have h2 := apply_eq_loewnerKernel_of_mem_extremePoints hh two_pos
  obtain ⟨_, hhi⟩ := deriv_one_mem_Icc_of_mem_posOpMonotoneNormalizedSet hh.1
  have hden_ne : 2 - deriv h.1 1 ≠ 0 := by linarith
  change 2 - 2 / h.1 2 = deriv h.1 1
  rw [h2, show deriv h.1 1 + (1 - deriv h.1 1) * 2 = 2 - deriv h.1 1 by ring]
  field_simp [hden_ne]; ring

/-- **Choquet integral representation on `P₁`**: for every `f ∈ posOpMonotoneNormalizedSet`, there
exists a regular Borel probability measure `μ` on `[0, 1]` such that
`f t = ∫ lam : ↥(Icc 0 1), t / (lam.1 + (1 - lam.1) * t) ∂μ` for all `t > 0`. -/
theorem exists_regular_probabilityMeasure_loewner_integral {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet) :
    ∃ μ : Measure ↥(Icc (0 : ℝ) 1),
      IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ t > 0, f t = ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ := by
  obtain ⟨ν, hν_rep, hν_supp⟩ := Choquet.choquet_theorem
    isCompact_posOpMonotoneNormalizedSet convex_posOpMonotoneNormalizedSet hf
  have : IsProbabilityMeasure ν := hν_rep.isProbabilityMeasure
  let μ : Measure ↥(Icc (0 : ℝ) 1) := ν.map loewnerParamMap
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply continuous_loewnerParamMap.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hreg : μ.Regular := inferInstance
  refine ⟨μ, hprob, hreg, fun t ht ↦ ?_⟩
  have heval : f t = ∫ y : ↥posOpMonotoneNormalizedSet, y.1 t ∂ν :=
    hν_rep.integral_eq (ContinuousLinearMap.proj (R := ℝ) (ι := ℝ) (φ := fun _ ↦ ℝ) t)
  have hae_ext : ∀ᵐ y : ↥posOpMonotoneNormalizedSet ∂ν,
      y.1 ∈ posOpMonotoneNormalizedSet.extremePoints ℝ :=
    ae_iff.mpr (Choquet.isSupportedBy_iff.mp hν_supp)
  have hae_eq : (fun y : ↥posOpMonotoneNormalizedSet ↦ y.1 t) =ᵐ[ν]
      fun y ↦ t / ((loewnerParamMap y).1 + (1 - (loewnerParamMap y).1) * t) := by
    filter_upwards [hae_ext] with y hy
    rw [loewnerParamMap_coe_of_mem_extremePoints hy]
    exact apply_eq_loewnerKernel_of_mem_extremePoints hy ht
  rw [heval, integral_congr_ae hae_eq,
    ← integral_map continuous_loewnerParamMap.aemeasurable
      (f := fun lam : ↥(Icc (0 : ℝ) 1) ↦ t / (lam.1 + (1 - lam.1) * t))
      (loewnerKernelContMap t ht).continuous.aestronglyMeasurable]

/-- **Existence half of Löwner's theorem**: for any positive operator monotone function `f` on
`(0, ∞)`, there exists a finite regular Borel (positive Radon) measure `μ` on `[0, 1]` such that
`f t = ∫ lam : ↥(Icc 0 1), t / (lam.1 + (1 - lam.1) * t) ∂μ` for all `t > 0`. -/
theorem exists_regular_measure_loewner_integral {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) :
    ∃ μ : Measure ↥(Icc (0 : ℝ) 1),
      IsFiniteMeasure μ ∧ μ.Regular ∧
      ∀ t > 0, f t = ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ := by
  have hc : 0 < f 1 := hf_pos zero_lt_one
  let f₀ : ℝ → ℝ := fun x ↦ if 0 < x then (f 1)⁻¹ * f x else 0
  have hf₀ : f₀ ∈ posOpMonotoneNormalizedSet := by
    rw [mem_posOpMonotoneNormalizedSet_iff_univ.{u}]
    refine ⟨(hf.smul (inv_nonneg.mpr hc.le)).congr fun x (hx : 0 < x) ↦ ?_,
      fun x (hx : 0 < x) ↦ ?_, ?_, fun x hx ↦ ite_eq_right (not_lt.mpr hx)⟩
    · dsimp only [f₀]; rw [ite_eq_left hx]
    · dsimp only [f₀]; rw [mem_Ioi, ite_eq_left hx]; exact mul_pos (inv_pos.mpr hc) (hf_pos hx)
    · dsimp only [f₀]; rw [ite_eq_left zero_lt_one, inv_mul_cancel₀ hc.ne']
  obtain ⟨μ₀, hprob₀, _, hrep₀⟩ := exists_regular_probabilityMeasure_loewner_integral hf₀
  have : IsProbabilityMeasure μ₀ := hprob₀
  let μ : Measure ↥(Icc (0 : ℝ) 1) := ENNReal.ofReal (f 1) • μ₀
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_smul_of_ne_top μ₀ ENNReal.ofReal_ne_top
  have hreg : μ.Regular := inferInstance
  refine ⟨μ, hfin, hreg, fun t ht ↦ ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul, ← hrep₀ t ht]
  dsimp only [f₀]; rw [ite_eq_left ht, mul_inv_cancel_left₀ hc.ne']

/-- **Converse half of Löwner's theorem**: for every finite Borel measure `μ` on `[0, 1]`, the
function `t ↦ ∫ lam : ↥(Icc 0 1), t / (lam.1 + (1 - lam.1) * t) ∂μ` is operator monotone on
`(0, ∞)` across all unital `C⋆`-algebras. -/
theorem isOperatorMonotoneOn_Ioi_loewner_integral (μ : Measure ↥(Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ] :
    IsOperatorMonotoneOn.{u} (Ioi 0)
      (fun t ↦ ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ) := by
  let g : ℝ → ℝ := fun t ↦ ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ
  refine isOperatorMonotoneOn_Ioi_iff_forall_order.mpr fun m ↦ ?_
  rw [isOperatorMonotoneOrderOn_iff]
  intro A B hA hB hAs hBs hAB
  rw [Matrix.le_iff]
  have hsub_herm : (cfc g B - cfc g A).IsHermitian :=
    (cfc_predicate (p := IsSelfAdjoint) g B).sub (cfc_predicate (p := IsSelfAdjoint) g A)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsub_herm fun v ↦ ?_
  have him_zero : (star v ⬝ᵥ ((cfc g B - cfc g A) *ᵥ v)).im = 0 := by
    have hconj := congrArg Complex.im (hsub_herm.star_dotProduct_mulVec_comm v v)
    simp only [Complex.star_def, Complex.conj_im] at hconj; linarith
  refine RCLike.nonneg_iff.mpr ⟨?_, him_zero⟩
  have hquad_int : ∀ {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian),
      spectrum ℝ M ⊆ Ioi 0 →
      Integrable (fun lam : ↥(Icc (0 : ℝ) 1) ↦
        RCLike.re (star v ⬝ᵥ (cfc (loewnerKernel lam.1) M *ᵥ v))) μ ∧
      RCLike.re (star v ⬝ᵥ (cfc g M *ᵥ v)) =
        ∫ lam : ↥(Icc (0 : ℝ) 1),
          RCLike.re (star v ⬝ᵥ (cfc (loewnerKernel lam.1) M *ᵥ v)) ∂μ := by
    intro M hM hMs
    classical
    let U₀ : Matrix (Fin m) (Fin m) ℂ := hM.eigenvectorUnitary
    have hU₀ : U₀ ∈ unitary (Matrix (Fin m) (Fin m) ℂ) := hM.eigenvectorUnitary.2
    let eig : Fin m → ℝ := hM.eigenvalues
    have hspecM : M = U₀ * diagonal (fun i ↦ (eig i : ℂ)) * U₀ᴴ := hM.spectral_theorem
    have heig_pos : ∀ i : Fin m, 0 < eig i :=
      fun i ↦ hMs (hM.eigenvalues_mem_spectrum_real i)
    have hquad_diag : ∀ h : ℝ → ℝ,
        RCLike.re (star v ⬝ᵥ (cfc h M *ᵥ v)) =
          ∑ i : Fin m, h (eig i) * ‖(U₀ᴴ *ᵥ v) i‖ ^ 2 := by
      intro h
      conv_lhs => rw [hspecM]
      rw [cfc_unitary_diagonal hU₀ eig h]
      let D : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i ↦ (h (eig i) : ℂ))
      let w : Fin m → ℂ := U₀ᴴ *ᵥ v
      have hmv : (U₀ * D * U₀ᴴ) *ᵥ v = U₀ *ᵥ (D *ᵥ w) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      have hsw : star v ᵥ* U₀ = star w := by ext i; simp [w, vecMul, mulVec, dotProduct, mul_comm]
      have hdot : star v ⬝ᵥ (U₀ *ᵥ (D *ᵥ w)) =
          ∑ i : Fin m, ((h (eig i) * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
        rw [dotProduct_mulVec, hsw]
        simp only [D, mulVec_diagonal, dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, mul_comm (star (w i)) _, mul_assoc, RCLike.star_def, RCLike.conj_mul]
        push_cast; rfl
      rw [hmv, hdot, ← Complex.ofReal_sum]; rfl
    have hint_i : ∀ i : Fin m,
        Integrable (fun lam : ↥(Icc (0 : ℝ) 1) ↦
          loewnerKernel lam.1 (eig i) * ‖(U₀ᴴ *ᵥ v) i‖ ^ 2) μ := fun i ↦
      (integrable_loewnerKernel μ (heig_pos i)).mul_const _
    have hfun_eq : (fun lam : ↥(Icc (0 : ℝ) 1) ↦
          RCLike.re (star v ⬝ᵥ (cfc (loewnerKernel lam.1) M *ᵥ v))) =
        fun lam ↦ ∑ i : Fin m, loewnerKernel lam.1 (eig i) * ‖(U₀ᴴ *ᵥ v) i‖ ^ 2 := by
      ext lam; exact hquad_diag (loewnerKernel lam.1)
    refine ⟨hfun_eq ▸ integrable_finsetSum Finset.univ fun i _ ↦ hint_i i, ?_⟩
    rw [hquad_diag g, hfun_eq, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_mul_const]; rfl
  obtain ⟨hintA, heqA⟩ := hquad_int hA hAs
  obtain ⟨hintB, heqB⟩ := hquad_int hB hBs
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg, heqA, heqB]
  refine integral_mono hintA hintB fun lam ↦ ?_
  have hle_lam := isOperatorMonotoneOrderOn_iff.mp
    ((isOperatorMonotoneOn_Ioi_loewnerKernel.{0} lam.2).isOperatorMonotoneOrderOn m)
    hA hB hAs hBs hAB
  have hnn_lam := (Matrix.le_iff.mp hle_lam).re_dotProduct_nonneg v
  rwa [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hnn_lam

/-- A finite Borel measure `μ` on `[0, 1]` yields a strictly positive Löwner integral on `(0, ∞)`
if and only if `μ ≠ 0`. -/
theorem mapsTo_Ioi_loewner_integral_iff (μ : Measure ↥(Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    MapsTo (fun t ↦ ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ)
      (Ioi 0) (Ioi 0) ↔ μ ≠ 0 := by
  constructor
  · intro hmaps h0; subst h0
    have h1 := hmaps zero_lt_one; simp at h1
  · intro hne t (ht : 0 < t)
    rw [mem_Ioi]
    have huniv_pos : 0 < (μ univ).toReal :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hne) (measure_ne_top μ univ)
    have hc_pos : 0 < t / max 1 t := div_pos ht (lt_max_of_lt_left zero_lt_one)
    have hle := integral_mono (integrable_const (t / max 1 t)) (integrable_loewnerKernel μ ht)
      fun lam ↦ div_le_div_of_nonneg_left ht.le (loewnerKernel_denom_pos lam.2 ht)
        (loewnerKernel_denom_mem_Icc lam.2).2
    rw [integral_const, measureReal_def, smul_eq_mul] at hle
    exact (mul_pos huniv_pos hc_pos).trans_le hle

/-- **Probability measure criterion in Löwner's theorem**: for any finite Borel measure `μ` on
`[0, 1]` representing `f` on `(0, ∞)`, `μ` is a probability measure if and only if `f 1 = 1`. -/
theorem isProbabilityMeasure_iff_loewner_integral_one {f : ℝ → ℝ}
    {μ : Measure ↥(Icc (0 : ℝ) 1)} [IsFiniteMeasure μ]
    (hrep : ∀ t > 0, f t = ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ) :
    IsProbabilityMeasure μ ↔ f 1 = 1 := by
  have hf1 : f 1 = (μ univ).toReal := by
    rw [hrep 1 zero_lt_one, ← loewnerIntegral_def, loewnerIntegral_one]
  rw [isProbabilityMeasure_iff, hf1]
  exact ⟨fun h ↦ by rw [h, ENNReal.toReal_one],
    fun h ↦ by rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), h, ENNReal.ofReal_one]⟩

private lemma loewnerKernelContMap_mul_eq_sub_of_ne {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : s ≠ t) :
    loewnerKernelContMap s hs * loewnerKernelContMap t ht =
      (s * (1 - t) / (s - t)) • loewnerKernelContMap t ht -
        (t * (1 - s) / (s - t)) • loewnerKernelContMap s hs := by
  ext lam
  simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul, loewnerKernelContMap_apply]
  have hsub : s - t ≠ 0 := sub_ne_zero.mpr hst
  have hds_pos : 0 < lam.1 + (1 - lam.1) * s := loewnerKernel_denom_pos lam.2 hs
  have hdt_pos : 0 < lam.1 + (1 - lam.1) * t := loewnerKernel_denom_pos lam.2 ht
  set ds : ℝ := lam.1 + (1 - lam.1) * s
  set dt : ℝ := lam.1 + (1 - lam.1) * t
  have hds : ds ≠ 0 := hds_pos.ne'
  have hdt : dt ≠ 0 := hdt_pos.ne'
  have hident : (1 - t) * ds - (1 - s) * dt = s - t := by dsimp [ds, dt]; ring
  field_simp [hsub, hds, hdt]
  linear_combination -s * t * hident

private lemma tendsto_loewnerKernelContMap_shift {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ loewnerKernelContMap (t + 1 / ((n : ℝ) + 1))
      (add_pos ht (one_div_pos.mpr (Nat.cast_add_one_pos n)))) atTop
      (𝓝 (loewnerKernelContMap t ht)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hm_pos : 0 < min (1 : ℝ) t := lt_min zero_lt_one ht
  have hmsq_pos : 0 < (min 1 t) ^ 2 := sq_pos_of_pos hm_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε * (min 1 t) ^ 2))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hstep_lt : (1 / ((n : ℝ) + 1)) / (min 1 t) ^ 2 < ε := by
    rw [div_lt_iff₀ hmsq_pos, one_div_lt hn_pos (mul_pos hε hmsq_pos)]
    linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_lt_iff _ hε).mpr fun lam ↦ ?_
  set δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := one_div_pos.mpr hn_pos
  simp only [ContinuousMap.sub_apply, loewnerKernelContMap_apply, Real.norm_eq_abs]
  have hd_t : min 1 t ≤ lam.1 + (1 - lam.1) * t := (loewnerKernel_denom_mem_Icc lam.2).1
  have hd_s : min 1 t ≤ lam.1 + (1 - lam.1) * (t + δ) := by
    linarith [mul_nonneg (sub_nonneg.mpr lam.2.2) hδ_pos.le]
  have hd_t_pos : 0 < lam.1 + (1 - lam.1) * t := hm_pos.trans_le hd_t
  have hd_s_pos : 0 < lam.1 + (1 - lam.1) * (t + δ) := hm_pos.trans_le hd_s
  have hdiff : (t + δ) / (lam.1 + (1 - lam.1) * (t + δ)) - t / (lam.1 + (1 - lam.1) * t) =
      lam.1 * δ / ((lam.1 + (1 - lam.1) * (t + δ)) * (lam.1 + (1 - lam.1) * t)) := by
    rw [div_sub_div _ _ hd_s_pos.ne' hd_t_pos.ne']
    congr 1; ring
  rw [hdiff, abs_of_nonneg (div_nonneg (mul_nonneg lam.2.1 hδ_pos.le)
    (mul_pos hd_s_pos hd_t_pos).le)]
  have hden_ge : (min 1 t) ^ 2 ≤
      (lam.1 + (1 - lam.1) * (t + δ)) * (lam.1 + (1 - lam.1) * t) := by
    rw [sq]; exact mul_le_mul hd_s hd_t hm_pos.le hd_s_pos.le
  exact (div_le_div₀ hδ_pos.le (by nlinarith [lam.2.2, hδ_pos]) hmsq_pos hden_ge).trans_lt hstep_lt

private lemma topologicalClosure_span_loewnerKernelContMap_eq_top :
    (Submodule.span ℝ (Set.range fun t : Ioi (0 : ℝ) ↦
      loewnerKernelContMap t.1 t.2)).topologicalClosure = ⊤ := by
  let K := ↥(Icc (0 : ℝ) 1)
  let S : Set C(K, ℝ) := Set.range fun t : Ioi (0 : ℝ) ↦ loewnerKernelContMap t.1 t.2
  let M : Submodule ℝ C(K, ℝ) := Submodule.span ℝ S
  let L : Submodule ℝ C(K, ℝ) := M.topologicalClosure
  have hL_closed : IsClosed (L : Set C(K, ℝ)) := M.isClosed_topologicalClosure
  have hS_sub_L : S ⊆ (L : Set C(K, ℝ)) :=
    (Submodule.subset_span).trans M.le_topologicalClosure
  have hmul_gen : ∀ (s t : Ioi (0 : ℝ)),
      loewnerKernelContMap s.1 s.2 * loewnerKernelContMap t.1 t.2 ∈ L := by
    intro s t
    by_cases hst : s.1 = t.1
    · have hs_eq : s = t := Subtype.ext hst; subst hs_eq
      have htend_mul : Tendsto (fun n : ℕ ↦
          loewnerKernelContMap (s.1 + 1 / ((n : ℝ) + 1))
            (add_pos s.2 (one_div_pos.mpr (Nat.cast_add_one_pos n))) *
            loewnerKernelContMap s.1 s.2) atTop
          (𝓝 (loewnerKernelContMap s.1 s.2 * loewnerKernelContMap s.1 s.2)) :=
        (tendsto_loewnerKernelContMap_shift s.2).mul tendsto_const_nhds
      refine hL_closed.mem_of_tendsto htend_mul (Eventually.of_forall fun n ↦ ?_)
      have hne : s.1 + 1 / ((n : ℝ) + 1) ≠ s.1 :=
        ne_of_gt (lt_add_of_pos_right s.1 (one_div_pos.mpr (Nat.cast_add_one_pos n)))
      rw [loewnerKernelContMap_mul_eq_sub_of_ne
        (add_pos s.2 (one_div_pos.mpr (Nat.cast_add_one_pos n))) s.2 hne]
      exact L.sub_mem (L.smul_mem _ (hS_sub_L ⟨s, rfl⟩))
        (L.smul_mem _ (hS_sub_L ⟨⟨_, add_pos s.2 (one_div_pos.mpr (Nat.cast_add_one_pos n))⟩,
          rfl⟩))
    · rw [loewnerKernelContMap_mul_eq_sub_of_ne s.2 t.2 hst]
      exact L.sub_mem (L.smul_mem _ (hS_sub_L ⟨t, rfl⟩)) (L.smul_mem _ (hS_sub_L ⟨s, rfl⟩))
  have hmul_right_gen : ∀ u ∈ L, ∀ t : Ioi (0 : ℝ),
      u * loewnerKernelContMap t.1 t.2 ∈ L := fun u hu t ↦ by
    let P₁ : Submodule ℝ C(K, ℝ) := L.comap (LinearMap.mulRight ℝ (loewnerKernelContMap t.1 t.2))
    have hle₁ : L ≤ P₁ := M.topologicalClosure_minimal
      (Submodule.span_le.mpr <| by rintro _ ⟨s, rfl⟩; exact hmul_gen s t)
      (hL_closed.preimage (continuous_id.mul continuous_const))
    exact hle₁ hu
  have hmul_mem_L : ∀ u ∈ L, ∀ v ∈ L, u * v ∈ L := fun u hu v hv ↦ by
    let P₂ : Submodule ℝ C(K, ℝ) := L.comap (LinearMap.mulLeft ℝ u)
    have hle₂ : L ≤ P₂ := M.topologicalClosure_minimal
      (Submodule.span_le.mpr <| by rintro _ ⟨t, rfl⟩; exact hmul_right_gen u hu t)
      (hL_closed.preimage (continuous_const.mul continuous_id))
    exact hle₂ hv
  have hone_mem_L : (1 : C(K, ℝ)) ∈ L := by
    have h1_eq : loewnerKernelContMap 1 zero_lt_one = 1 := by
      ext lam
      change (1 : ℝ) / (lam.1 + (1 - lam.1) * 1) = 1
      rw [show lam.1 + (1 - lam.1) * 1 = 1 by ring, div_one]
    exact h1_eq ▸ hS_sub_L ⟨⟨1, zero_lt_one⟩, rfl⟩
  let A : Subalgebra ℝ C(K, ℝ) :=
    { L with
      one_mem' := hone_mem_L
      mul_mem' := fun {u v} hu hv ↦ hmul_mem_L u hu v hv
      algebraMap_mem' := fun r ↦ Algebra.algebraMap_eq_smul_one (A := C(K, ℝ)) r ▸
        L.smul_mem r hone_mem_L }
  have hsep : A.SeparatesPoints := fun x y hxy ↦ by
    let ψ₂ := loewnerKernelContMap 2 two_pos
    refine ⟨ψ₂, Set.mem_image_of_mem _ (hS_sub_L ⟨⟨2, two_pos⟩, rfl⟩),
      fun heq ↦ hxy (Subtype.ext ?_)⟩
    change 2 / (x.1 + (1 - x.1) * 2) = 2 / (y.1 + (1 - y.1) * 2) at heq
    rw [div_eq_div_iff (loewnerKernel_denom_pos x.2 two_pos).ne'
      (loewnerKernel_denom_pos y.2 two_pos).ne'] at heq
    linarith
  have hA_top : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  rw [eq_top_iff]
  intro φ _
  have hφ_cl : φ ∈ closure (L : Set C(K, ℝ)) :=
    A.topologicalClosure_coe ▸ (show φ ∈ (A.topologicalClosure : Set C(K, ℝ)) by
      rw [hA_top]; trivial)
  rwa [hL_closed.closure_eq] at hφ_cl

/-- **Uniqueness of the Löwner representing measure**: if two finite Borel measures `μ, ν` on
`[0, 1]` have equal Löwner integrals at every `t > 0`, then `μ = ν`. -/
theorem eq_of_loewner_integral_eq {μ ν : Measure ↥(Icc (0 : ℝ) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h_eq : ∀ t > 0,
      (∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ) =
        ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂ν) :
    μ = ν := by
  let K := ↥(Icc (0 : ℝ) 1)
  have : μ.Regular := inferInstance
  have : ν.Regular := inferInstance
  let L_lin : C(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ (∫ x : K, φ x ∂μ) - (∫ x : K, φ x ∂ν)
      map_add' := fun φ₁ φ₂ ↦ by
        have h1μ := φ₁.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := μ)
        have h2μ := φ₂.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := μ)
        have h1ν := φ₁.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := ν)
        have h2ν := φ₂.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := ν)
        change (∫ x : K, (φ₁ x + φ₂ x) ∂μ) - (∫ x : K, (φ₁ x + φ₂ x) ∂ν) = _
        rw [integral_add h1μ h2μ, integral_add h1ν h2ν]; ring
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        change (∫ x : K, c * φ x ∂μ) - (∫ x : K, c * φ x ∂ν) = _
        rw [integral_const_mul, integral_const_mul]; ring }
  let Λ : C(K, ℝ) →L[ℝ] ℝ := L_lin.mkContinuous ((μ univ).toReal + (ν univ).toReal) fun φ ↦ by
    have hb_μ : ‖∫ x : K, φ x ∂μ‖ ≤ ‖φ‖ * (μ univ).toReal :=
      (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ φ.norm_coe_le_norm x)).trans
        (by rw [measureReal_def, mul_comm])
    have hb_ν : ‖∫ x : K, φ x ∂ν‖ ≤ ‖φ‖ * (ν univ).toReal :=
      (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ φ.norm_coe_le_norm x)).trans
        (by rw [measureReal_def, mul_comm])
    calc
      ‖L_lin φ‖ = ‖(∫ x : K, φ x ∂μ) - (∫ x : K, φ x ∂ν)‖ := rfl
      _ ≤ ‖∫ x : K, φ x ∂μ‖ + ‖∫ x : K, φ x ∂ν‖ := norm_sub_le _ _
      _ ≤ ‖φ‖ * (μ univ).toReal + ‖φ‖ * (ν univ).toReal := add_le_add hb_μ hb_ν
      _ = ((μ univ).toReal + (ν univ).toReal) * ‖φ‖ := by ring
  let M : Submodule ℝ C(K, ℝ) := Submodule.span ℝ (Set.range fun t : Ioi (0 : ℝ) ↦
    loewnerKernelContMap t.1 t.2)
  have hM_ker : M ≤ LinearMap.ker Λ.toLinearMap := Submodule.span_le.mpr <| by
    rintro _ ⟨t, rfl⟩
    exact sub_eq_zero.mpr (h_eq t.1 t.2)
  have htop_ker : (⊤ : Submodule ℝ C(K, ℝ)) ≤ LinearMap.ker Λ.toLinearMap := by
    rw [← topologicalClosure_span_loewnerKernelContMap_eq_top]
    exact M.topologicalClosure_minimal hM_ker (isClosed_singleton.preimage Λ.continuous)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  exact sub_eq_zero.mp (htop_ker (x := f.toContinuousMap) Submodule.mem_top)

/-- **Every Löwner rational kernel is an extreme point of `P₁`**: for every `lam ∈ [0, 1]`,
`loewnerKernelExt lam ∈ posOpMonotoneNormalizedSet.extremePoints ℝ`. -/
theorem loewnerKernelExt_mem_extremePoints {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    loewnerKernelExt lam ∈ posOpMonotoneNormalizedSet.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr
    ⟨loewnerKernelExt_mem_posOpMonotoneNormalizedSet hlam, fun h₁ hh₁ h₂ hh₂ hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, _, hmix⟩ := hseg
  obtain ⟨μ₁, hprob₁, _, hrep₁⟩ := exists_regular_probabilityMeasure_loewner_integral hh₁
  obtain ⟨μ₂, hprob₂, _, hrep₂⟩ := exists_regular_probabilityMeasure_loewner_integral hh₂
  have : IsProbabilityMeasure μ₁ := hprob₁
  have : IsProbabilityMeasure μ₂ := hprob₂
  let p : ↥(Icc (0 : ℝ) 1) := ⟨lam, hlam⟩
  have hfin₁ := isFiniteMeasure_smul_of_ne_top μ₁ (ENNReal.ofReal_ne_top (r := a))
  have hfin₂ := isFiniteMeasure_smul_of_ne_top μ₂ (ENNReal.ofReal_ne_top (r := b))
  let ν : Measure ↥(Icc (0 : ℝ) 1) := ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂
  have : IsFiniteMeasure ν := isFiniteMeasure_add_of_finite _ _
  have hν_eq_dirac : ν = Measure.dirac p := by
    refine eq_of_loewner_integral_eq fun t ht ↦ ?_
    have hint₁ := integrable_loewnerKernel (ENNReal.ofReal a • μ₁) ht
    have hint₂ := integrable_loewnerKernel (ENNReal.ofReal b • μ₂) ht
    rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le, smul_eq_mul, smul_eq_mul,
      ← hrep₁ t ht, ← hrep₂ t ht,
      integral_dirac' (fun q : ↥(Icc (0 : ℝ) 1) ↦ t / (q.1 + (1 - q.1) * t)) p
        (loewnerKernelContMap t ht).continuous.stronglyMeasurable]
    simpa [loewnerKernelExt_of_pos lam ht, loewnerKernel_def] using congr_fun hmix t
  have hcompl_zero : ν ({p} : Set ↥(Icc (0 : ℝ) 1))ᶜ = 0 := by
    rw [hν_eq_dirac, Measure.dirac_apply' p (measurableSet_singleton p).compl]; simp
  simp only [ν, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    add_eq_zero, mul_eq_zero] at hcompl_zero
  have hae_p : ∀ᵐ x : ↥(Icc (0 : ℝ) 1) ∂μ₁, x = p :=
    ae_iff.mpr (hcompl_zero.1.resolve_left (ENNReal.ofReal_pos.mpr ha).ne')
  ext x
  by_cases hx : 0 < x
  · rw [hrep₁ x hx, loewnerKernelExt_of_pos lam hx, loewnerKernel_def]
    have hae_fn : (fun q : ↥(Icc (0 : ℝ) 1) ↦ x / (q.1 + (1 - q.1) * x)) =ᵐ[μ₁]
        fun _ ↦ x / (lam + (1 - lam) * x) := by
      filter_upwards [hae_p] with q hq; rw [hq]
    rw [integral_congr_ae hae_fn, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
  · rw [apply_eq_zero_of_mem_posOpMonotoneNormalizedSet hh₁ (not_lt.mp hx),
      loewnerKernelExt_of_nonpos lam (not_lt.mp hx)]

/-- **Complete extreme-point characterization of `posOpMonotoneNormalizedSet`**: `f` is an extreme
point of `posOpMonotoneNormalizedSet` if and only if `f = loewnerKernelExt lam` for some
`lam ∈ [0, 1]`. -/
theorem mem_extremePoints_posOpMonotoneNormalizedSet_iff {f : ℝ → ℝ} :
    f ∈ posOpMonotoneNormalizedSet.extremePoints ℝ ↔
      ∃ lam ∈ Icc (0 : ℝ) 1, f = loewnerKernelExt lam := by
  refine ⟨fun hf ↦ ⟨deriv f 1, deriv_one_mem_Icc_of_mem_posOpMonotoneNormalizedSet hf.1,
    eq_loewnerKernelExt_of_mem_extremePoints hf⟩, ?_⟩
  rintro ⟨lam, hlam, rfl⟩
  exact loewnerKernelExt_mem_extremePoints hlam

/-- **Complete extreme-point characterization of `posOpMonotoneNormalizedIoi`**: `g` is an extreme
point of `posOpMonotoneNormalizedIoi` if and only if `g = fun t ↦ t.1 / (lam + (1 - lam) * t.1)`
for some `lam ∈ [0, 1]`. -/
theorem mem_extremePoints_posOpMonotoneNormalizedIoi_iff {g : Ioi (0 : ℝ) → ℝ} :
    g ∈ posOpMonotoneNormalizedIoi.extremePoints ℝ ↔
      ∃ lam ∈ Icc (0 : ℝ) 1, g = fun t : Ioi (0 : ℝ) ↦ t.1 / (lam + (1 - lam) * t.1) := by
  rw [← extendIoiZeroCLM_mem_extremePoints_iff, mem_extremePoints_posOpMonotoneNormalizedSet_iff]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext t
    simpa [extendIoiZero_of_pos g t.2, loewnerKernelExt_of_pos lam t.2, loewnerKernel_def]
      using congr_fun h t.1
  · ext x
    by_cases hx : 0 < x
    · rw [extendIoiZeroCLM_apply, extendIoiZero_of_pos g hx, h,
        loewnerKernelExt_of_pos lam hx, loewnerKernel_def]
    · rw [extendIoiZeroCLM_apply, extendIoiZero_of_nonpos g (not_lt.mp hx),
        loewnerKernelExt_of_nonpos lam (not_lt.mp hx)]

/-- **Löwner's Integral Representation Theorem**:
1. Every positive operator monotone function `f` on `(0, ∞)` admits a unique finite regular Borel
   (positive Radon) measure `μ` on `[0, 1]` such that
   `f t = ∫ lam : ↥(Icc 0 1), t / (lam.1 + (1 - lam.1) * t) ∂μ` for all `t > 0`, and `μ` is a
   probability measure if and only if `f 1 = 1`.
2. Conversely, for every finite Borel measure `μ` on `[0, 1]`,
   `t ↦ ∫ lam : ↥(Icc 0 1), t / (lam.1 + (1 - lam.1) * t) ∂μ` is operator monotone on `(0, ∞)`. -/
theorem loewner_theorem :
    (∀ ⦃f : ℝ → ℝ⦄, IsOperatorMonotoneOn.{u} (Ioi 0) f → MapsTo f (Ioi 0) (Ioi 0) →
      ∃ μ : Measure ↥(Icc (0 : ℝ) 1),
        ∃ (_ : IsFiniteMeasure μ), μ.Regular ∧
          (∀ t > 0, f t = ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ) ∧
          (IsProbabilityMeasure μ ↔ f 1 = 1) ∧
          ∀ (ν : Measure ↥(Icc (0 : ℝ) 1)) [IsFiniteMeasure ν],
            (∀ t > 0, f t = ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂ν) →
              ν = μ) ∧
      ∀ (μ : Measure ↥(Icc (0 : ℝ) 1)) [IsFiniteMeasure μ],
        IsOperatorMonotoneOn.{u} (Ioi 0)
          (fun t ↦ ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ) := by
  refine ⟨fun f hf hf_pos ↦ ?_, fun μ _ ↦ isOperatorMonotoneOn_Ioi_loewner_integral μ⟩
  obtain ⟨μ, hfin, hreg, hrep⟩ := exists_regular_measure_loewner_integral hf hf_pos
  refine ⟨μ, hfin, hreg, hrep, isProbabilityMeasure_iff_loewner_integral_one hrep,
    fun ν _ hrep_ν ↦ eq_of_loewner_integral_eq fun t ht ↦ (hrep_ν t ht).symm.trans (hrep t ht)⟩

end LoewnerIntegralRepresentation

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- **Extreme harmonic-mean witness (`f(t) = 2t / (1 + t)`)**: `f` is operator monotone across all
unital `C⋆`-algebras and strictly positive on `(0, ∞)`, its zero-extension belongs to
`posOpMonotoneNormalizedSet.extremePoints ℝ`, and its unique Löwner representing probability
measure on `[0, 1]` is the Dirac mass at `1 / 2`. -/
theorem harmonicMean_loewner_witness :
    let f : ℝ → ℝ := fun t ↦ if 0 < t then 2 * t / (1 + t) else 0
    let p : ↥(Icc (0 : ℝ) 1) := ⟨1 / 2, by norm_num⟩
    IsOperatorMonotoneOn.{u} (Ioi 0) f ∧
      MapsTo f (Ioi 0) (Ioi 0) ∧
      f ∈ posOpMonotoneNormalizedSet.extremePoints ℝ ∧
      deriv f 1 = 1 / 2 ∧
      (∀ t > 0, f t = ∫ lam : ↥(Icc (0 : ℝ) 1),
        t / (lam.1 + (1 - lam.1) * t) ∂(Measure.dirac p)) ∧
      ∀ (ν : Measure ↥(Icc (0 : ℝ) 1)) [IsFiniteMeasure ν],
        (∀ t > 0, f t = ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂ν) →
          ν = Measure.dirac p := by
  let f : ℝ → ℝ := fun t ↦ if 0 < t then 2 * t / (1 + t) else 0
  let p : ↥(Icc (0 : ℝ) 1) := ⟨1 / 2, by norm_num⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hf_eq : f = loewnerKernelExt (1 / 2) := by
    ext t
    by_cases ht : 0 < t
    · dsimp only [f]; rw [ite_eq_left ht, loewnerKernelExt_of_pos _ ht, loewnerKernel_def]
      have h1 : (1 : ℝ) + t ≠ 0 := by linarith
      have h2 : (1 / 2 : ℝ) + (1 - 1 / 2) * t ≠ 0 := by linarith
      field_simp [h1, h2]; ring
    · dsimp only [f]; rw [ite_eq_right ht, loewnerKernelExt_of_nonpos _ (not_lt.mp ht)]
  have hext : f ∈ posOpMonotoneNormalizedSet.extremePoints ℝ :=
    hf_eq ▸ loewnerKernelExt_mem_extremePoints hhalf
  have hrep : ∀ t > 0, f t = ∫ lam : ↥(Icc (0 : ℝ) 1),
      t / (lam.1 + (1 - lam.1) * t) ∂(Measure.dirac p) := fun t ht ↦ by
    rw [integral_dirac' (fun lam : ↥(Icc (0 : ℝ) 1) ↦ t / (lam.1 + (1 - lam.1) * t)) p
      (loewnerKernelContMap t ht).continuous.stronglyMeasurable,
      hf_eq, loewnerKernelExt_of_pos _ ht, loewnerKernel_def]
  refine ⟨isOperatorMonotoneOn_of_mem_posOpMonotoneNormalizedSet.{u} hext.1,
    mapsTo_of_mem_posOpMonotoneNormalizedSet hext.1, hext, ?_, hrep,
    fun ν _ hrep_ν ↦ eq_of_loewner_integral_eq fun t ht ↦ (hrep_ν t ht).symm.trans (hrep t ht)⟩
  change deriv f 1 = 1 / 2
  rw [hf_eq, deriv_loewnerKernelExt_one hhalf]

/-- **Non-extreme arithmetic-mean witness (`f(t) = (1 + t) / 2`)**: `f` is operator monotone across
all unital `C⋆`-algebras and strictly positive on `(0, ∞)`, its zero-extension belongs to
`posOpMonotoneNormalizedSet` with `deriv f 1 = 1 / 2` but is **not** an extreme point of
`posOpMonotoneNormalizedSet`, and its unique Löwner representing probability measure on `[0, 1]` is
`(1 / 2) • δ₀ + (1 / 2) • δ₁`. -/
theorem arithmeticMean_loewner_witness :
    let f : ℝ → ℝ := fun t ↦ if 0 < t then (1 + t) / 2 else 0
    let p₀ : ↥(Icc (0 : ℝ) 1) := ⟨0, by norm_num⟩
    let p₁ : ↥(Icc (0 : ℝ) 1) := ⟨1, by norm_num⟩
    let μ : Measure ↥(Icc (0 : ℝ) 1) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₁
    IsOperatorMonotoneOn.{u} (Ioi 0) f ∧
      MapsTo f (Ioi 0) (Ioi 0) ∧
      f ∈ posOpMonotoneNormalizedSet ∧
      f ∉ posOpMonotoneNormalizedSet.extremePoints ℝ ∧
      IsProbabilityMeasure μ ∧
      (∀ t > 0, f t = ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ) ∧
      ∀ (ν : Measure ↥(Icc (0 : ℝ) 1)) [IsFiniteMeasure ν],
        (∀ t > 0, f t = ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂ν) →
          ν = μ := by
  let f : ℝ → ℝ := fun t ↦ if 0 < t then (1 + t) / 2 else 0
  let p₀ : ↥(Icc (0 : ℝ) 1) := ⟨0, by norm_num⟩
  let p₁ : ↥(Icc (0 : ℝ) 1) := ⟨1, by norm_num⟩
  have hfin₀ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac p₀) :=
    isFiniteMeasure_smul_of_ne_top _ (by simp)
  have hfin₁ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac p₁) :=
    isFiniteMeasure_smul_of_ne_top _ (by simp)
  let μ : Measure ↥(Icc (0 : ℝ) 1) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₁
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [isProbabilityMeasure_iff]
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have : IsProbabilityMeasure μ := hμ_prob
  have hrep : ∀ t > 0, f t = ∫ lam : ↥(Icc (0 : ℝ) 1), t / (lam.1 + (1 - lam.1) * t) ∂μ := by
    intro t ht
    have h1 := integrable_loewnerKernel ((1 / 2 : ℝ≥0∞) • Measure.dirac p₀) ht
    have h2 := integrable_loewnerKernel ((1 / 2 : ℝ≥0∞) • Measure.dirac p₁) ht
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac' (fun lam : ↥(Icc (0 : ℝ) 1) ↦ t / (lam.1 + (1 - lam.1) * t)) p₀
        (loewnerKernelContMap t ht).continuous.stronglyMeasurable,
      integral_dirac' (fun lam : ↥(Icc (0 : ℝ) 1) ↦ t / (lam.1 + (1 - lam.1) * t)) p₁
        (loewnerKernelContMap t ht).continuous.stronglyMeasurable]
    have hhalf_toReal : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    dsimp only [f, p₀, p₁]
    rw [ite_eq_left ht, smul_eq_mul, smul_eq_mul, hhalf_toReal]
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp [ht_ne]; ring
  have hf_op : IsOperatorMonotoneOn.{u} (Ioi 0) f :=
    (isOperatorMonotoneOn_Ioi_loewner_integral.{u} μ).congr fun t (ht : 0 < t) ↦ (hrep t ht).symm
  have hf_op0 : IsOperatorMonotoneOn.{0} (Ioi 0) f :=
    (isOperatorMonotoneOn_Ioi_loewner_integral.{0} μ).congr fun t (ht : 0 < t) ↦ (hrep t ht).symm
  have hf_pos : MapsTo f (Ioi 0) (Ioi 0) := fun t (ht : 0 < t) ↦ by
    dsimp only [f]; rw [mem_Ioi, ite_eq_left ht]; linarith
  have hf_mem : f ∈ posOpMonotoneNormalizedSet := by
    rw [mem_posOpMonotoneNormalizedSet_iff]
    exact ⟨hf_op0, hf_pos, by dsimp only [f]; norm_num, fun x hx ↦ ite_eq_right (not_lt.mpr hx)⟩
  have hf_not_ext : f ∉ posOpMonotoneNormalizedSet.extremePoints ℝ := by
    intro hext
    rw [mem_extremePoints_posOpMonotoneNormalizedSet_iff] at hext
    obtain ⟨lam, hlam, hfeq⟩ := hext
    have h1 := congr_fun hfeq 2
    have h2 := congr_fun hfeq 3
    dsimp only [f] at h1 h2
    rw [ite_eq_left two_pos, loewnerKernelExt_of_pos lam two_pos, loewnerKernel_def,
      div_eq_div_iff two_ne_zero (loewnerKernel_denom_pos hlam two_pos).ne'] at h1
    rw [ite_eq_left (by norm_num : (0 : ℝ) < 3),
      loewnerKernelExt_of_pos lam (by norm_num : (0 : ℝ) < 3), loewnerKernel_def,
      div_eq_div_iff two_ne_zero
        (loewnerKernel_denom_pos hlam (by norm_num : (0 : ℝ) < 3)).ne'] at h2
    linarith
  exact ⟨hf_op, hf_pos, hf_mem, hf_not_ext, hμ_prob, hrep,
    fun ν _ hrep_ν ↦ eq_of_loewner_integral_eq fun t ht ↦ (hrep_ν t ht).symm.trans (hrep t ht)⟩

end ConcreteWitnesses

end OperatorMonotone

end Papers.arxiv_2510_00121
