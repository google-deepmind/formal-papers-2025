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

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Smooth Mollification and Interval Regularisation on the Positive Half-Line

Smooth convolution kernels, local interval regularisation, shifted half-line smooth approximation,
and derivative continuity for differentiable concave functions, supporting Section 4.2
("Regularisation") of Curt Healey's review of Löwner's theorem (`arXiv:2510.00121v2`).

## Main declarations

* `OperatorMonotone.IsSmoothUnitMollifier`, `OperatorMonotone.isSmoothUnitMollifier_def`,
  `OperatorMonotone.isSmoothUnitMollifier_iff`, `OperatorMonotone.IsSmoothUnitMollifier.contDiff`,
  `OperatorMonotone.IsSmoothUnitMollifier.nonneg`, `OperatorMonotone.IsSmoothUnitMollifier.even`,
  `OperatorMonotone.IsSmoothUnitMollifier.even_on_Ioi`,
  `OperatorMonotone.IsSmoothUnitMollifier.eq_zero_of_notMem_Icc`,
  `OperatorMonotone.IsSmoothUnitMollifier.intervalIntegral_eq_one`,
  `OperatorMonotone.IsSmoothUnitMollifier.intervalIntegral_deriv_eq_zero`: smooth, nonnegative,
  even unit-mass mollifiers supported in `[-1, 1]`.
* `OperatorMonotone.standardMollifier`, `OperatorMonotone.standardMollifier_def`,
  `OperatorMonotone.isSmoothUnitMollifier_standardMollifier`: canonical smooth unit mollifier
  constructed from a normalized smooth bump function on `ℝ`.
* `OperatorMonotone.scaledMollifier`, `OperatorMonotone.scaledMollifier_def`,
  `OperatorMonotone.scaledMollifier_apply`, `OperatorMonotone.intervalRegularisation`,
  `OperatorMonotone.intervalRegularisation_def`,
  `OperatorMonotone.intervalRegularisation_eq_integral_Icc`: rescaled mollifier
  `φ_ε(x) = ε⁻¹ φ(x/ε)` and interval convolution `f_ε(x) = ∫_a^b f(y) φ_ε(x - y) dy`, together
  with the change-of-variables representation `∫_{-1}^1 f(x - ε y) φ(y) dy` on `(a + ε, b - ε)`.
* `OperatorMonotone.hasDerivAt_intervalRegularisation`,
  `OperatorMonotone.differentiableOn_intervalRegularisation`,
  `OperatorMonotone.deriv_intervalRegularisation`,
  `OperatorMonotone.deriv_intervalRegularisation_eq_integral_Icc`,
  `OperatorMonotone.contDiffOn_top_intervalRegularisation`,
  `OperatorMonotone.tendsto_intervalRegularisation`: differentiation under the integral sign,
  `C^∞` smoothness, and pointwise convergence of the interval regularisation `f_ε`.
* `OperatorMonotone.halfLineSmoothApprox`, `OperatorMonotone.halfLineSmoothApprox_def`,
  `OperatorMonotone.contDiffOn_top_halfLineSmoothApprox`,
  `OperatorMonotone.tendsto_halfLineSmoothApprox`,
  `OperatorMonotone.mapsTo_Ioi_halfLineSmoothApprox`,
  `OperatorMonotone.deriv_halfLineSmoothApprox`,
  `OperatorMonotone.tendsto_deriv_halfLineSmoothApprox`: shifted smooth approximations on `(0, ∞)`
  with pointwise value and derivative convergence.
* `OperatorMonotone.continuousOn_deriv_of_concaveOn_differentiableOn`,
  `OperatorMonotone.contDiffOn_one_of_concaveOn_differentiableOn`: every differentiable concave
  function on an open convex subset of `ℝ` has continuous derivative and is `C¹`.

## Source correspondence

Read against Section 4.2 ("Regularisation", lines 823–885) of `loewner_theorem_review.tex`
(`arXiv:2510.00121v2`):
* Smooth unit mollifier conditions (lines 824–829): `OperatorMonotone.IsSmoothUnitMollifier`,
  `OperatorMonotone.standardMollifier`, `OperatorMonotone.isSmoothUnitMollifier_standardMollifier`.
* `\eqref{regularisation-equation}` and substitution identity (lines 831–839):
  `OperatorMonotone.scaledMollifier`, `OperatorMonotone.intervalRegularisation`,
  `OperatorMonotone.intervalRegularisation_eq_integral_Icc`.
* `\label{regularisation-is-infinitely-differentiable}` (lines 840–858):
  `OperatorMonotone.hasDerivAt_intervalRegularisation`,
  `OperatorMonotone.differentiableOn_intervalRegularisation`,
  `OperatorMonotone.deriv_intervalRegularisation`,
  `OperatorMonotone.contDiffOn_top_intervalRegularisation`.
* Half-line smooth approximation and `C¹` regularity infrastructure for
  `\label{divided-difference-is-operator-monotone-decreasing}` and
  `\label{regularisation-gives-infinitely-differentiable-functions-converging-pointwise}`
  (lines 862–885): `OperatorMonotone.halfLineSmoothApprox`,
  `OperatorMonotone.contDiffOn_top_halfLineSmoothApprox`,
  `OperatorMonotone.tendsto_halfLineSmoothApprox`,
  `OperatorMonotone.mapsTo_Ioi_halfLineSmoothApprox`,
  `OperatorMonotone.tendsto_deriv_halfLineSmoothApprox`,
  `OperatorMonotone.continuousOn_deriv_of_concaveOn_differentiableOn`,
  `OperatorMonotone.contDiffOn_one_of_concaveOn_differentiableOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00121

open Filter MeasureTheory Set
open scoped Topology ContDiff Interval

namespace OperatorMonotone

/-! ### Smooth Unit Mollifiers -/

section SmoothUnitMollifier

/-- A function `φ : ℝ → ℝ` is a **smooth unit mollifier** if it is infinitely differentiable on `ℝ`,
nonnegative everywhere, even (`φ (-x) = φ x`), identically zero outside `[-1, 1]`, and normalized to
unit integral on `[-1, 1]`. -/
def IsSmoothUnitMollifier (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧
    (∀ x : ℝ, 0 ≤ φ x) ∧
    (∀ x : ℝ, φ (-x) = φ x) ∧
    (∀ x : ℝ, x ∉ Set.Icc (-1 : ℝ) 1 → φ x = 0) ∧
    (∫ x in (-1 : ℝ)..1, φ x = 1)

/-- Definitional unfolding of `OperatorMonotone.IsSmoothUnitMollifier`. -/
theorem isSmoothUnitMollifier_def (φ : ℝ → ℝ) :
    IsSmoothUnitMollifier φ =
      (ContDiff ℝ (⊤ : ℕ∞) φ ∧
        (∀ x : ℝ, 0 ≤ φ x) ∧
        (∀ x : ℝ, φ (-x) = φ x) ∧
        (∀ x : ℝ, x ∉ Set.Icc (-1 : ℝ) 1 → φ x = 0) ∧
        (∫ x in (-1 : ℝ)..1, φ x = 1)) :=
  rfl

@[simp, grind =]
theorem isSmoothUnitMollifier_iff {φ : ℝ → ℝ} :
    IsSmoothUnitMollifier φ ↔
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
        (∀ x : ℝ, 0 ≤ φ x) ∧
        (∀ x : ℝ, φ (-x) = φ x) ∧
        (∀ x : ℝ, x ∉ Set.Icc (-1 : ℝ) 1 → φ x = 0) ∧
        (∫ x in (-1 : ℝ)..1, φ x = 1) :=
  Iff.rfl

/-- A smooth unit mollifier is infinitely differentiable on `ℝ`. -/
theorem IsSmoothUnitMollifier.contDiff {φ : ℝ → ℝ} (hφ : IsSmoothUnitMollifier φ) :
    ContDiff ℝ (⊤ : ℕ∞) φ :=
  hφ.1

/-- A smooth unit mollifier is continuous on `ℝ`. -/
theorem IsSmoothUnitMollifier.continuous {φ : ℝ → ℝ} (hφ : IsSmoothUnitMollifier φ) :
    Continuous φ :=
  hφ.contDiff.continuous

/-- A smooth unit mollifier is nonnegative everywhere on `ℝ`. -/
theorem IsSmoothUnitMollifier.nonneg {φ : ℝ → ℝ} (hφ : IsSmoothUnitMollifier φ) (x : ℝ) :
    0 ≤ φ x :=
  hφ.2.1 x

/-- A smooth unit mollifier is an even function on `ℝ`. -/
theorem IsSmoothUnitMollifier.even {φ : ℝ → ℝ} (hφ : IsSmoothUnitMollifier φ) (x : ℝ) :
    φ (-x) = φ x :=
  hφ.2.2.1 x

/-- On the positive half-line `(0, ∞)`, a smooth unit mollifier satisfies `φ x = φ (-x)`. -/
theorem IsSmoothUnitMollifier.even_on_Ioi {φ : ℝ → ℝ} (hφ : IsSmoothUnitMollifier φ) :
    Set.EqOn φ (fun x ↦ φ (-x)) (Set.Ioi 0) :=
  ((Set.eqOn_univ φ fun x ↦ φ (-x)).mpr (funext fun x ↦ (hφ.even x).symm)).mono
    (Set.subset_univ _)

/-- A smooth unit mollifier vanishes identically outside `[-1, 1]`. -/
theorem IsSmoothUnitMollifier.eq_zero_of_notMem_Icc {φ : ℝ → ℝ} (hφ : IsSmoothUnitMollifier φ)
    {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 1) :
    φ x = 0 :=
  hφ.2.2.2.1 x hx

/-- A smooth unit mollifier has unit integral over `[-1, 1]`. -/
theorem IsSmoothUnitMollifier.intervalIntegral_eq_one {φ : ℝ → ℝ} (hφ : IsSmoothUnitMollifier φ) :
    ∫ x in (-1 : ℝ)..1, φ x = 1 :=
  hφ.2.2.2.2

/-- The derivative of a smooth unit mollifier has zero integral over `[-1, 1]`. -/
theorem IsSmoothUnitMollifier.intervalIntegral_deriv_eq_zero {φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ) :
    ∫ x in (-1 : ℝ)..1, deriv φ x = 0 := by
  have h1 : ContDiffOn ℝ 1 φ (Set.Icc (-1 : ℝ) 1) :=
    (hφ.contDiff.of_le (by simp)).contDiffOn
  rw [intervalIntegral.integral_deriv_of_contDiffOn_Icc h1 (by norm_num), hφ.even 1, sub_self]

/-- Canonical smooth unit mollifier on `ℝ`, constructed by normalizing a smooth bump function with
inner radius `1 / 2` and outer radius `1` centered at `0`. -/
noncomputable def standardMollifier (x : ℝ) : ℝ :=
  (ContDiffBump.mk (c := (0 : ℝ)) (1 / 2) 1 (by norm_num) (by norm_num)).normed volume x

/-- Definitional unfolding of `OperatorMonotone.standardMollifier`. -/
theorem standardMollifier_def (x : ℝ) :
    standardMollifier x =
      (ContDiffBump.mk (c := (0 : ℝ)) (1 / 2) 1 (by norm_num) (by norm_num)).normed volume x :=
  rfl

/-- `OperatorMonotone.standardMollifier` satisfies all axioms of `IsSmoothUnitMollifier`. -/
theorem isSmoothUnitMollifier_standardMollifier : IsSmoothUnitMollifier standardMollifier := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_eq : standardMollifier = b.normed volume := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hb_eq]
    exact b.contDiff_normed
  · intro x
    exact b.nonneg_normed x
  · intro x
    exact b.normed_neg x
  · intro x hx
    change b.normed volume x = 0
    by_contra hne
    have hmem : x ∈ Function.support (b.normed volume) := hne
    rw [b.support_normed_eq, Real.ball_eq_Ioo, zero_sub, zero_add] at hmem
    exact hx ⟨hmem.1.le, hmem.2.le⟩
  · rw [hb_eq, intervalIntegral.integral_eq_integral_of_support_subset]
    · exact b.integral_normed
    · rw [b.support_normed_eq, Real.ball_eq_Ioo, zero_sub, zero_add]
      exact Set.Ioo_subset_Ioc_self

@[simp, grind =]
theorem standardMollifier_even (x : ℝ) : standardMollifier (-x) = standardMollifier x :=
  isSmoothUnitMollifier_standardMollifier.even x

@[simp, grind =]
theorem intervalIntegral_standardMollifier : ∫ x in (-1 : ℝ)..1, standardMollifier x = 1 :=
  isSmoothUnitMollifier_standardMollifier.intervalIntegral_eq_one

end SmoothUnitMollifier

/-! ### Scaled Mollifier and Interval Regularisation -/

section IntervalRegularisation

/-- The rescaled mollifier `φ_ε(x) = (1 / ε) * φ(x / ε)` at scale `ε : ℝ`. -/
noncomputable def scaledMollifier (φ : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  (1 / ε) * φ (x / ε)

/-- Definitional unfolding of `OperatorMonotone.scaledMollifier`. -/
theorem scaledMollifier_def (φ : ℝ → ℝ) (ε x : ℝ) :
    scaledMollifier φ ε x = (1 / ε) * φ (x / ε) :=
  rfl

@[simp, grind =]
theorem scaledMollifier_apply (φ : ℝ → ℝ) (ε x : ℝ) :
    scaledMollifier φ ε x = ε⁻¹ * φ (x / ε) := by
  rw [scaledMollifier_def, one_div]

/-- Smoothness of `φ` transfers to `scaledMollifier φ ε`. -/
theorem contDiff_scaledMollifier {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledMollifier φ ε) := by
  have hdiv : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x / ε) := contDiff_id.div_const ε
  exact contDiff_const.mul (hφ.comp hdiv)

/-- For `ε > 0`, a scaled smooth unit mollifier vanishes outside `[-ε, ε]`. -/
theorem scaledMollifier_eq_zero_of_notMem_Icc {φ : ℝ → ℝ} (hφ : IsSmoothUnitMollifier φ)
    {ε x : ℝ} (hε : 0 < ε) (hx : x ∉ Set.Icc (-ε) ε) :
    scaledMollifier φ ε x = 0 := by
  rw [scaledMollifier_def, hφ.eq_zero_of_notMem_Icc, mul_zero]
  intro hmem
  apply hx
  rw [Set.mem_Icc] at hmem ⊢
  exact ⟨by linarith [(le_div_iff₀ hε).mp hmem.1], by linarith [(div_le_iff₀ hε).mp hmem.2]⟩

/-- Derivative scaling identity `deriv (scaledMollifier φ ε) x = (1 / ε ^ 2) * deriv φ (x / ε)`
for a differentiable kernel `φ`. -/
theorem deriv_scaledMollifier {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (ε x : ℝ) :
    deriv (scaledMollifier φ ε) x = (1 / ε ^ 2) * deriv φ (x / ε) := by
  have hd : HasDerivAt (fun z : ℝ ↦ (1 / ε) * φ (z / ε))
      ((1 / ε) * (deriv φ (x / ε) * (1 / ε))) x := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z / ε) (1 / ε) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const ε⁻¹
    exact ((hφ (x / ε)).hasDerivAt.comp x h1).const_mul (1 / ε)
  rw [show scaledMollifier φ ε = fun z : ℝ ↦ (1 / ε) * φ (z / ε) from rfl, hd.deriv]
  ring

/-- Local interval regularisation `(f * φ_ε)(x) = ∫ y in a..b, f y * scaledMollifier φ ε (x - y)`
on a subinterval `(a, b)` at scale `ε`. -/
noncomputable def intervalRegularisation (f φ : ℝ → ℝ) (a b ε x : ℝ) : ℝ :=
  ∫ y in a..b, f y * scaledMollifier φ ε (x - y)

/-- Definitional unfolding of `OperatorMonotone.intervalRegularisation`. -/
theorem intervalRegularisation_def (f φ : ℝ → ℝ) (a b ε x : ℝ) :
    intervalRegularisation f φ a b ε x = ∫ y in a..b, f y * scaledMollifier φ ε (x - y) :=
  rfl

private lemma deriv_eq_zero_of_notMem_Icc {K : ℝ → ℝ} {ε w : ℝ}
    (hsupp : ∀ z : ℝ, z ∉ Set.Icc (-ε) ε → K z = 0) (hw : w ∉ Set.Icc (-ε) ε) :
    deriv K w = 0 := by
  have hev : K =ᶠ[𝓝 w] (fun _ : ℝ ↦ (0 : ℝ)) :=
    Filter.eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hw) fun z hz ↦ hsupp z hz
  rw [hev.deriv_eq, deriv_const]

/-- Kernel truncation helper: if `K` is continuous and vanishes outside `[-ε, ε]`, then for any
subinterval `[c, d] ⊆ (a, b)` containing `[x - ε, x + ε]`, the integral of `y ↦ f y * K (x - y)`
over `a..b` coincides with the integral over `c..d`. -/
private lemma intervalIntegral_mul_kernel_eq_subinterval {f K : ℝ → ℝ} {a b c d ε x : ℝ}
    (hf : LocallyIntegrableOn f (Set.Ioi 0) volume)
    (hK_cont : Continuous K)
    (hK_supp : ∀ w : ℝ, w ∉ Set.Icc (-ε) ε → K w = 0)
    (hsub : Set.Ioo a b ⊆ Set.Ioi 0)
    (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (hcx : c ≤ x - ε) (hxd : x + ε ≤ d) :
    (∫ y in a..b, f y * K (x - y)) = ∫ y in c..d, f y * K (x - y) := by
  have hcd_sub : Set.Icc c d ⊆ Set.Ioo a b := fun y hy ↦ ⟨hac.trans_le hy.1, hy.2.trans_lt hdb⟩
  have hf_int : IntegrableOn f (Set.Icc c d) volume :=
    hf.integrableOn_compact_subset (hcd_sub.trans hsub) isCompact_Icc
  have hK_on : ContinuousOn (fun y : ℝ ↦ K (x - y)) (Set.Icc c d) :=
    (hK_cont.comp (continuous_const.sub continuous_id)).continuousOn
  have hmid_int : IntervalIntegrable (fun y ↦ f y * K (x - y)) volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
    exact hf_int.mul_continuousOn hK_on isCompact_Icc
  have hleft_zero : ∀ y ∈ Set.Ioo a c, f y * K (x - y) = 0 := by
    intro y hy
    have hnot : x - y ∉ Set.Icc (-ε) ε := by
      intro hm
      rw [Set.mem_Icc] at hm
      linarith [hy.2]
    rw [hK_supp (x - y) hnot, mul_zero]
  have hright_zero : ∀ y ∈ Set.Ioo d b, f y * K (x - y) = 0 := by
    intro y hy
    have hnot : x - y ∉ Set.Icc (-ε) ε := by
      intro hm
      rw [Set.mem_Icc] at hm
      linarith [hy.1]
    rw [hK_supp (x - y) hnot, mul_zero]
  have hleft_ae : (fun y ↦ f y * K (x - y)) =ᵐ[volume.restrict (Ι a c)] 0 := by
    rw [uIoc_of_le hac.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with y hy using hleft_zero y hy
  have hright_ae : (fun y ↦ f y * K (x - y)) =ᵐ[volume.restrict (Ι d b)] 0 := by
    rw [uIoc_of_le hdb.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with y hy using hright_zero y hy
  have hleft_int : IntervalIntegrable (fun y ↦ f y * K (x - y)) volume a c :=
    (IntervalIntegrable.zero).congr_ae hleft_ae.symm
  have hright_int : IntervalIntegrable (fun y ↦ f y * K (x - y)) volume d b :=
    (IntervalIntegrable.zero).congr_ae hright_ae.symm
  have hleft_val : (∫ y in a..c, f y * K (x - y)) = 0 := by
    rw [intervalIntegral.integral_congr_ae_restrict hleft_ae]
    simp
  have hright_val : (∫ y in d..b, f y * K (x - y)) = 0 := by
    rw [intervalIntegral.integral_congr_ae_restrict hright_ae]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hleft_int.trans hmid_int) hright_int,
    ← intervalIntegral.integral_add_adjacent_intervals hleft_int hmid_int,
    hleft_val, hright_val, zero_add, add_zero]

/-- Change-of-variables representation of `intervalRegularisation`: for `x ∈ (a + ε, b - ε)` with
`0 < ε < (b - a) / 2` and `(a, b) ⊆ (0, ∞)`, `(f * φ_ε)(x) = ∫_{-1}^1 f(x - ε y) φ(y) dy`. -/
theorem intervalRegularisation_eq_integral_Icc {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ)
    (hf : LocallyIntegrableOn f (Set.Ioi 0) volume)
    {a b ε : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Ioi 0)
    (hε : 0 < ε) (hε_lt : ε < (b - a) / 2)
    {x : ℝ} (hx : x ∈ Set.Ioo (a + ε) (b - ε)) :
    intervalRegularisation f φ a b ε x = ∫ y in (-1 : ℝ)..1, f (x - ε * y) * φ y := by
  have hε_ba : ε < b - a := hε_lt.trans (half_lt_self (sub_pos.mpr hab))
  have ha_lt : a < x - ε := by linarith [hx.1]
  have hb_lt : x + ε < b := by linarith [hx.2]
  have hle : x - ε ≤ x + ε := by linarith only [hε, hε_ba]
  rw [intervalRegularisation_def,
    intervalIntegral_mul_kernel_eq_subinterval hf
      (contDiff_scaledMollifier hφ.contDiff ε).continuous
      (fun w hw ↦ scaledMollifier_eq_zero_of_notMem_Icc hφ hε (x := w) hw)
      hsub ha_lt hle hb_lt le_rfl le_rfl]
  have hchg :=
    intervalIntegral.integral_comp_sub_mul (fun y ↦ f y * φ ((x - y) / ε)) hε.ne' x
      (a := (-1 : ℝ)) (b := 1)
  have hcongr_lhs :
      (∫ u in (-1 : ℝ)..1, f (x - ε * u) * φ u) =
        ∫ u in (-1 : ℝ)..1, f (x - ε * u) * φ ((x - (x - ε * u)) / ε) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hu_eq : (x - (x - ε * u)) / ε = u := by field_simp; ring
    rw [hu_eq]
  rw [hcongr_lhs, hchg]
  have he1 : x - ε * 1 = x - ε := by ring
  have he2 : x - ε * (-1) = x + ε := by ring
  rw [he1, he2, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [scaledMollifier_apply, smul_eq_mul]
  ring

/-- Parametric differentiation helper for general smooth kernels `K` supported in `[-ε, ε]`. -/
private lemma hasDerivAt_integral_mul_kernel {f K : ℝ → ℝ} {a b ε : ℝ}
    (hf : LocallyIntegrableOn f (Set.Ioi 0) volume)
    (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    (hK_supp : ∀ w : ℝ, w ∉ Set.Icc (-ε) ε → K w = 0)
    (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Ioi 0)
    (hε : 0 < ε) (hε_lt : ε < (b - a) / 2)
    {x : ℝ} (hx : x ∈ Set.Ioo (a + ε) (b - ε)) :
    HasDerivAt (fun z ↦ ∫ y in a..b, f y * K (z - y))
      (∫ y in a..b, f y * deriv K (x - y)) x := by
  have hε_ba : ε < b - a := hε_lt.trans (half_lt_self (sub_pos.mpr hab))
  have hJ_ne : (Set.Icc (a + ε - b) (b - ε - a)).Nonempty :=
    Set.nonempty_Icc.mpr (by linarith only [hε_ba])
  have hK' : ContDiff ℝ (⊤ : ℕ∞) (deriv K) := (contDiff_infty_iff_deriv.mp hK).2
  obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMaxOn hJ_ne
    (hK'.continuous.norm.continuousOn)
  set M : ℝ := ‖deriv K z₀‖
  let u : ℝ := (a + ε + x) / 2
  let v : ℝ := (x + (b - ε)) / 2
  have hau : a + ε < u := by dsimp [u]; linarith [hx.1]
  have hux : u < x := by dsimp [u]; linarith [hx.1]
  have hxv : x < v := by dsimp [v]; linarith [hx.2]
  have hvb : v < b - ε := by dsimp [v]; linarith [hx.2]
  let c : ℝ := u - ε
  let d : ℝ := v + ε
  have hac : a < c := by dsimp [c]; linarith [hau]
  have hcd : c ≤ d := by dsimp [c, d]; linarith [hux, hxv, hε]
  have hdb : d < b := by dsimp [d]; linarith [hvb]
  have hsub_cd : Set.Icc c d ⊆ Set.Ioo a b := fun y hy ↦ ⟨hac.trans_le hy.1, hy.2.trans_lt hdb⟩
  have hf_cd : IntegrableOn f (Set.Icc c d) volume :=
    hf.integrableOn_compact_subset (hsub_cd.trans hsub) isCompact_Icc
  have hf_iv : IntervalIntegrable f volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr hf_cd
  have hs : Set.Ioo u v ∈ 𝓝 x := Ioo_mem_nhds hux hxv
  have h_eq : (fun z ↦ ∫ y in a..b, f y * K (z - y)) =ᶠ[𝓝 x]
      (fun z ↦ ∫ y in c..d, f y * K (z - y)) := by
    filter_upwards [hs] with z hz
    exact intervalIntegral_mul_kernel_eq_subinterval hf hK.continuous hK_supp hsub hac hcd hdb
      (by dsimp [c]; linarith [hz.1]) (by dsimp [d]; linarith [hz.2])
  have h_deriv_cd :
      HasDerivAt (fun z ↦ ∫ y in c..d, f y * K (z - y))
        (∫ y in c..d, f y * deriv K (x - y)) x := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (E := ℝ) (μ := volume) (a := c) (b := d)
      (F := fun z y ↦ f y * K (z - y))
      (F' := fun z y ↦ f y * deriv K (z - y))
      (bound := fun y ↦ ‖f y‖ * M)
      hs ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Filter.Eventually.of_forall fun z ↦ ?_
      have hcont : ContinuousOn (fun y ↦ K (z - y)) (Set.Icc c d) :=
        (hK.continuous.comp (continuous_const.sub continuous_id)).continuousOn
      rw [uIoc_of_le hcd]
      exact (hf_cd.mul_continuousOn hcont isCompact_Icc).aestronglyMeasurable.mono_set
        Set.Ioc_subset_Icc_self
    · have hcont : ContinuousOn (fun y ↦ K (x - y)) (Set.Icc c d) :=
        (hK.continuous.comp (continuous_const.sub continuous_id)).continuousOn
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
        (hf_cd.mul_continuousOn hcont isCompact_Icc)
    · have hcont : ContinuousOn (fun y ↦ deriv K (x - y)) (Set.Icc c d) :=
        (hK'.continuous.comp (continuous_const.sub continuous_id)).continuousOn
      rw [uIoc_of_le hcd]
      exact (hf_cd.mul_continuousOn hcont isCompact_Icc).aestronglyMeasurable.mono_set
        Set.Ioc_subset_Icc_self
    · refine Filter.Eventually.of_forall fun y hy z hz ↦ ?_
      rw [uIoc_of_le hcd] at hy
      have hzy_mem : z - y ∈ Set.Icc (a + ε - b) (b - ε - a) := by
        have hyab := hsub_cd ⟨hy.1.le, hy.2⟩
        exact ⟨by linarith [hau, hz.1, hyab.2], by linarith [hvb, hz.2, hyab.1]⟩
      have hle_M : ‖deriv K (z - y)‖ ≤ M := isMaxOn_iff.mp hz₀ (z - y) hzy_mem
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hle_M (norm_nonneg (f y))
    · exact hf_iv.norm.mul_const M
    · refine Filter.Eventually.of_forall fun y _ z _ ↦ ?_
      have h1 : HasDerivAt (fun w : ℝ ↦ w - y) 1 z := (hasDerivAt_id z).sub_const y
      have h2 : HasDerivAt K (deriv K (z - y)) (z - y) :=
        (hK.differentiable (by simp) (z - y)).hasDerivAt
      simpa using (h2.comp z h1).const_mul (f y)
  have hK'_supp : ∀ w : ℝ, w ∉ Set.Icc (-ε) ε → deriv K w = 0 :=
    fun w hw ↦ deriv_eq_zero_of_notMem_Icc (w := w) hK_supp hw
  have h_rhs :
      (∫ y in a..b, f y * deriv K (x - y)) = ∫ y in c..d, f y * deriv K (x - y) :=
    intervalIntegral_mul_kernel_eq_subinterval hf hK'.continuous hK'_supp hsub hac hcd hdb
      (by dsimp [c]; linarith [hux]) (by dsimp [d]; linarith [hxv])
  rw [h_rhs]
  exact h_deriv_cd.congr_of_eventuallyEq h_eq

private lemma contDiffOn_nat_integral_mul_kernel (n : ℕ) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ioi 0) volume)
    {a b ε : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Ioi 0)
    (hε : 0 < ε) (hε_lt : ε < (b - a) / 2) :
    ∀ {K : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) K →
      (∀ w : ℝ, w ∉ Set.Icc (-ε) ε → K w = 0) →
      ContDiffOn ℝ n (fun z ↦ ∫ y in a..b, f y * K (z - y)) (Set.Ioo (a + ε) (b - ε)) := by
  induction n with
  | zero =>
    intro K hK hK_supp
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    exact (hasDerivAt_integral_mul_kernel hf hK hK_supp hab hsub hε hε_lt
      (x := x) hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro K hK hK_supp
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦ (hasDerivAt_integral_mul_kernel hf hK hK_supp hab hsub hε hε_lt
      (x := x) hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hK' : ContDiff ℝ (⊤ : ℕ∞) (deriv K) := (contDiff_infty_iff_deriv.mp hK).2
    have hK'_supp : ∀ w : ℝ, w ∉ Set.Icc (-ε) ε → deriv K w = 0 :=
      fun w hw ↦ deriv_eq_zero_of_notMem_Icc (w := w) hK_supp hw
    refine (ih hK' hK'_supp).congr fun x hx ↦ ?_
    exact (hasDerivAt_integral_mul_kernel hf hK hK_supp hab hsub hε hε_lt (x := x) hx).deriv

/-- Differentiation under the integral sign for `intervalRegularisation`: on `(a + ε, b - ε)`,
`intervalRegularisation f φ a b ε` has derivative
`∫ y in a..b, f y * deriv (scaledMollifier φ ε) (x - y)`. -/
theorem hasDerivAt_intervalRegularisation {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ)
    (hf : LocallyIntegrableOn f (Set.Ioi 0) volume)
    {a b ε : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Ioi 0)
    (hε : 0 < ε) (hε_lt : ε < (b - a) / 2)
    {x : ℝ} (hx : x ∈ Set.Ioo (a + ε) (b - ε)) :
    HasDerivAt (intervalRegularisation f φ a b ε)
      (∫ y in a..b, f y * deriv (scaledMollifier φ ε) (x - y)) x :=
  hasDerivAt_integral_mul_kernel hf (contDiff_scaledMollifier hφ.contDiff ε)
    (fun w hw ↦ scaledMollifier_eq_zero_of_notMem_Icc hφ hε (x := w) hw) hab hsub hε hε_lt hx

/-- `intervalRegularisation f φ a b ε` is differentiable on `(a + ε, b - ε)`. -/
theorem differentiableOn_intervalRegularisation {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ)
    (hf : LocallyIntegrableOn f (Set.Ioi 0) volume)
    {a b ε : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Ioi 0)
    (hε : 0 < ε) (hε_lt : ε < (b - a) / 2) :
    DifferentiableOn ℝ (intervalRegularisation f φ a b ε) (Set.Ioo (a + ε) (b - ε)) :=
  fun x hx ↦
    (hasDerivAt_intervalRegularisation hφ hf hab hsub hε hε_lt
      (x := x) hx).differentiableAt.differentiableWithinAt

/-- Derivative formula for `intervalRegularisation f φ a b ε` at `x ∈ (a + ε, b - ε)`. -/
theorem deriv_intervalRegularisation {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ)
    (hf : LocallyIntegrableOn f (Set.Ioi 0) volume)
    {a b ε : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Ioi 0)
    (hε : 0 < ε) (hε_lt : ε < (b - a) / 2)
    {x : ℝ} (hx : x ∈ Set.Ioo (a + ε) (b - ε)) :
    deriv (intervalRegularisation f φ a b ε) x =
      ∫ y in a..b, f y * deriv (scaledMollifier φ ε) (x - y) :=
  (hasDerivAt_intervalRegularisation hφ hf hab hsub hε hε_lt hx).deriv

/-- Change-of-variables formula for the derivative of `intervalRegularisation`:
`deriv (intervalRegularisation f φ a b ε) x = (1 / ε) * ∫_{-1}^1 f(x - ε y) φ'(y) dy`. -/
theorem deriv_intervalRegularisation_eq_integral_Icc {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ)
    (hf : LocallyIntegrableOn f (Set.Ioi 0) volume)
    {a b ε : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Ioi 0)
    (hε : 0 < ε) (hε_lt : ε < (b - a) / 2)
    {x : ℝ} (hx : x ∈ Set.Ioo (a + ε) (b - ε)) :
    deriv (intervalRegularisation f φ a b ε) x =
      (1 / ε) * ∫ y in (-1 : ℝ)..1, f (x - ε * y) * deriv φ y := by
  rw [deriv_intervalRegularisation hφ hf hab hsub hε hε_lt hx]
  have hε_ba : ε < b - a := hε_lt.trans (half_lt_self (sub_pos.mpr hab))
  have ha_lt : a < x - ε := by linarith [hx.1]
  have hb_lt : x + ε < b := by linarith [hx.2]
  have hle : x - ε ≤ x + ε := by linarith only [hε, hε_ba]
  have hK' : ContDiff ℝ (⊤ : ℕ∞) (deriv (scaledMollifier φ ε)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_scaledMollifier hφ.contDiff ε)).2
  have hK'_supp : ∀ w : ℝ, w ∉ Set.Icc (-ε) ε → deriv (scaledMollifier φ ε) w = 0 :=
    fun w hw ↦ deriv_eq_zero_of_notMem_Icc (w := w)
      (fun z hz ↦ scaledMollifier_eq_zero_of_notMem_Icc hφ hε (x := z) hz) hw
  rw [intervalIntegral_mul_kernel_eq_subinterval hf hK'.continuous hK'_supp hsub ha_lt hle hb_lt
    le_rfl le_rfl]
  have hchg :=
    intervalIntegral.integral_comp_sub_mul (fun y ↦ f y * deriv φ ((x - y) / ε)) hε.ne' x
      (a := (-1 : ℝ)) (b := 1)
  have hcongr_rhs :
      (∫ u in (-1 : ℝ)..1, f (x - ε * u) * deriv φ u) =
        ∫ u in (-1 : ℝ)..1, f (x - ε * u) * deriv φ ((x - (x - ε * u)) / ε) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hu_eq : (x - (x - ε * u)) / ε = u := by field_simp; ring
    rw [hu_eq]
  rw [hcongr_rhs, hchg]
  have he1 : x - ε * 1 = x - ε := by ring
  have he2 : x - ε * (-1) = x + ε := by ring
  rw [he1, he2, smul_eq_mul, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [deriv_scaledMollifier (hφ.contDiff.differentiable (by simp)) ε (x - y)]
  ring

/-- Full `C^∞` regularity of `intervalRegularisation f φ a b ε` on `(a + ε, b - ε)`. -/
theorem contDiffOn_top_intervalRegularisation {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ)
    (hf : LocallyIntegrableOn f (Set.Ioi 0) volume)
    {a b ε : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Ioi 0)
    (hε : 0 < ε) (hε_lt : ε < (b - a) / 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (intervalRegularisation f φ a b ε) (Set.Ioo (a + ε) (b - ε)) :=
  contDiffOn_infty.mpr fun n ↦
    contDiffOn_nat_integral_mul_kernel n hf hab hsub hε hε_lt
      (contDiff_scaledMollifier hφ.contDiff ε)
      (fun w hw ↦ scaledMollifier_eq_zero_of_notMem_Icc hφ hε (x := w) hw)

/-- Pointwise convergence of `intervalRegularisation f φ a b ε x` to `f x` as `ε → 0⁺` for a
function `f` continuous on `(0, ∞)` and `x ∈ (a, b) ⊆ (0, ∞)`. -/
theorem tendsto_intervalRegularisation {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ)
    (hf : ContinuousOn f (Set.Ioi 0))
    {a b : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Ioi 0)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    Tendsto (fun ε ↦ intervalRegularisation f φ a b ε x) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hx_pos : x ∈ Set.Ioi (0 : ℝ) := hsub hx
  have hf_at : ContinuousAt f x := (hf x hx_pos).continuousAt (isOpen_Ioi.mem_nhds hx_pos)
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hf_at (η / 2) (half_pos hη)
  let δ : ℝ := min r (min ((b - a) / 2) (min (x - a) (b - x)))
  have hδ_pos : 0 < δ := by
    refine lt_min hr (lt_min (half_pos (sub_pos.mpr hab)) (lt_min ?_ ?_))
    · linarith [hx.1]
    · linarith [hx.2]
  refine ⟨δ, hδ_pos, fun ε hε_pos hε_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
  have hε_r : ε < r := hε_dist.trans_le (min_le_left _ _)
  have hε_lt : ε < (b - a) / 2 :=
    hε_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_xa : ε < x - a :=
    hε_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_bx : ε < b - x :=
    hε_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hx_mem : x ∈ Set.Ioo (a + ε) (b - ε) := ⟨by linarith [hε_xa], by linarith [hε_bx]⟩
  have hf_loc : LocallyIntegrableOn f (Set.Ioi 0) volume :=
    hf.locallyIntegrableOn measurableSet_Ioi
  rw [intervalRegularisation_eq_integral_Icc hφ hf_loc hab hsub hε_pos hε_lt hx_mem]
  have hcont_fφ : ContinuousOn (fun y ↦ f (x - ε * y) * φ y) (Set.Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ hφ.continuous.continuousOn
    refine hf.comp (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn ?_
    intro y hy
    apply hsub
    rw [Set.mem_Icc] at hy
    exact ⟨by nlinarith [hx_mem.1, hy.2, hε_pos], by nlinarith [hx_mem.2, hy.1, hε_pos]⟩
  have hint1 : IntervalIntegrable (fun y ↦ f (x - ε * y) * φ y) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hcont_fφ.integrableOn_compact isCompact_Icc)
  have hint2 : IntervalIntegrable (fun y ↦ f x * φ y) volume (-1) 1 :=
    (hφ.continuous.intervalIntegrable (-1) 1).const_mul (f x)
  have hfx_eq : (∫ y in (-1 : ℝ)..1, f x * φ y) = f x := by
    rw [intervalIntegral.integral_const_mul, hφ.intervalIntegral_eq_one, mul_one]
  have hdiff_eq :
      (∫ y in (-1 : ℝ)..1, f (x - ε * y) * φ y) - f x =
        ∫ y in (-1 : ℝ)..1, (f (x - ε * y) * φ y - f x * φ y) := by
    rw [intervalIntegral.integral_sub hint1 hint2, hfx_eq]
  rw [Real.dist_eq, hdiff_eq]
  have hnorm_le :
      ‖∫ y in (-1 : ℝ)..1, (f (x - ε * y) * φ y - f x * φ y)‖ ≤
        ∫ y in (-1 : ℝ)..1, (η / 2) * φ y := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
      ((hφ.continuous.intervalIntegrable (-1) 1).const_mul (η / 2))
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le, hy.2⟩
    have hdist : dist (x - ε * y) x < r := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hε_pos]
      calc
        ε * |y| ≤ ε * 1 := mul_le_mul_of_nonneg_left hy_abs hε_pos.le
        _ = ε := mul_one ε
        _ < r := hε_r
    have hfy : |f (x - ε * y) - f x| ≤ η / 2 := by
      simpa [Real.dist_eq] using (hball hdist).le
    calc
      ‖f (x - ε * y) * φ y - f x * φ y‖
          = |f (x - ε * y) - f x| * |φ y| := by
            rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      _ = |f (x - ε * y) - f x| * φ y := by rw [abs_of_nonneg (hφ.nonneg y)]
      _ ≤ (η / 2) * φ y := mul_le_mul_of_nonneg_right hfy (hφ.nonneg y)
  have hrhs : (∫ y in (-1 : ℝ)..1, (η / 2) * φ y) = η / 2 := by
    rw [intervalIntegral.integral_const_mul, hφ.intervalIntegral_eq_one, mul_one]
  rw [ ← Real.norm_eq_abs]
  linarith [hnorm_le, hrhs]

end IntervalRegularisation

/-! ### Shifted Half-Line Smooth Approximation -/

section HalfLineSmoothApprox

/-- Shifted smooth approximation of `f : ℝ → ℝ` on `(0, ∞)` at index `n : ℕ`, defined by
`f_n(x) = ∫_{-1}^1 f(x + (2 - y) / (n + 1)) φ(y) dy` so that `x + (2 - y) / (n + 1) > 0` for all
`x > 0` and `y ∈ [-1, 1]`. -/
noncomputable def halfLineSmoothApprox (f φ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, f (x + (2 - y) / ((n : ℝ) + 1)) * φ y

/-- Definitional unfolding of `OperatorMonotone.halfLineSmoothApprox`. -/
theorem halfLineSmoothApprox_def (f φ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    halfLineSmoothApprox f φ n x =
      ∫ y in (-1 : ℝ)..1, f (x + (2 - y) / ((n : ℝ) + 1)) * φ y :=
  rfl

private lemma shift_arg_pos {x y : ℝ} (hx : 0 < x) (hy : y ≤ 1) (n : ℕ) :
    0 < x + (2 - y) / ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have h2y : 0 < 2 - y := by linarith
  exact add_pos hx (div_pos h2y hn)

/-- If `φ` is a smooth unit mollifier and `f` is continuous on `(0, ∞)`, then for every `n : ℕ`,
`halfLineSmoothApprox f φ n` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_top_halfLineSmoothApprox {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ)
    (hf : ContinuousOn f (Set.Ioi 0))
    (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (halfLineSmoothApprox f φ n) (Set.Ioi 0) := by
  intro x₀ hx₀
  rw [Set.mem_Ioi] at hx₀
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hn : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hε : 0 < ε := one_div_pos.mpr hn
  let a : ℝ := x₀ / 2
  let b : ℝ := 2 * x₀ + 4 * ε
  have ha_pos : 0 < a := half_pos hx₀
  have hab : a < b := by dsimp [a, b]; linarith [hx₀, hε]
  have hsub : Set.Ioo a b ⊆ Set.Ioi 0 := fun z hz ↦ ha_pos.trans hz.1
  have hε_lt : ε < (b - a) / 2 := by dsimp [a, b]; linarith [hx₀, hε]
  have hf_loc : LocallyIntegrableOn f (Set.Ioi 0) volume :=
    hf.locallyIntegrableOn measurableSet_Ioi
  have hreg_smooth := contDiffOn_top_intervalRegularisation hφ hf_loc hab hsub hε hε_lt
  let V : Set ℝ := Set.Ioo (x₀ / 2) (2 * x₀)
  have hx₀_V : x₀ ∈ V := ⟨half_lt_self hx₀, lt_two_mul_self hx₀⟩
  have hV_sub : Set.MapsTo (fun x : ℝ ↦ x + 2 * ε) V (Set.Ioo (a + ε) (b - ε)) := by
    intro x hx
    exact ⟨by dsimp [a]; linarith [hx.1, hε], by dsimp [b]; linarith [hx.2, hε]⟩
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x ↦ intervalRegularisation f φ a b ε (x + 2 * ε)) V :=
    hreg_smooth.comp (contDiff_id.add contDiff_const).contDiffOn hV_sub
  have heq : Set.EqOn (halfLineSmoothApprox f φ n)
      (fun x ↦ intervalRegularisation f φ a b ε (x + 2 * ε)) V := by
    intro x hx
    dsimp only
    rw [intervalRegularisation_eq_integral_Icc hφ hf_loc hab hsub hε hε_lt (hV_sub hx),
      halfLineSmoothApprox_def]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have harg : x + (2 - y) / ((n : ℝ) + 1) = x + 2 * ε - ε * y := by
      dsimp [ε]
      ring
    rw [harg]
  have hV_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (halfLineSmoothApprox f φ n) V :=
    hcomp.congr heq
  exact (hV_smooth.contDiffAt (isOpen_Ioo.mem_nhds hx₀_V)).contDiffWithinAt

/-- If `φ` is a smooth unit mollifier and `f` is continuous on `(0, ∞)`, then
`halfLineSmoothApprox f φ n x → f x` as `n → ∞` for every `x > 0`. -/
theorem tendsto_halfLineSmoothApprox {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ)
    (hf : ContinuousOn f (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ halfLineSmoothApprox f φ n x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hf_at : ContinuousAt f x := (hf x hx).continuousAt (isOpen_Ioi.mem_nhds hx)
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hf_at (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / r)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have h3_lt : 3 / ((n : ℝ) + 1) < r := by
    rw [div_lt_iff₀ hn_pos]
    have hN' : 3 < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
    have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith [hr]
  have hcont_fφ : ContinuousOn
      (fun y ↦ f (x + (2 - y) / ((n : ℝ) + 1)) * φ y) (Set.Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ hφ.continuous.continuousOn
    refine hf.comp
      (continuous_const.add ((continuous_const.sub continuous_id).div_const _)).continuousOn ?_
    intro y hy
    exact shift_arg_pos hx hy.2 n
  have hint1 : IntervalIntegrable
      (fun y ↦ f (x + (2 - y) / ((n : ℝ) + 1)) * φ y) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hcont_fφ.integrableOn_compact isCompact_Icc)
  have hint2 : IntervalIntegrable (fun y ↦ f x * φ y) volume (-1) 1 :=
    (hφ.continuous.intervalIntegrable (-1) 1).const_mul (f x)
  have hfx_eq : (∫ y in (-1 : ℝ)..1, f x * φ y) = f x := by
    rw [intervalIntegral.integral_const_mul, hφ.intervalIntegral_eq_one, mul_one]
  have hdiff_eq :
      (∫ y in (-1 : ℝ)..1, f (x + (2 - y) / ((n : ℝ) + 1)) * φ y) - f x =
        ∫ y in (-1 : ℝ)..1, (f (x + (2 - y) / ((n : ℝ) + 1)) * φ y - f x * φ y) := by
    rw [intervalIntegral.integral_sub hint1 hint2, hfx_eq]
  rw [Real.dist_eq, halfLineSmoothApprox_def, hdiff_eq, ← Real.norm_eq_abs]
  have hnorm_le :
      ‖∫ y in (-1 : ℝ)..1, (f (x + (2 - y) / ((n : ℝ) + 1)) * φ y - f x * φ y)‖ ≤
        ∫ y in (-1 : ℝ)..1, (η / 2) * φ y := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
      ((hφ.continuous.intervalIntegrable (-1) 1).const_mul (η / 2))
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have h2y_pos : 0 < 2 - y := by linarith [hy.2]
    have h2y_le : 2 - y ≤ 3 := by linarith [hy.1]
    have hdist : dist (x + (2 - y) / ((n : ℝ) + 1)) x < r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (div_pos h2y_pos hn_pos)]
      calc
        (2 - y) / ((n : ℝ) + 1) ≤ 3 / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right h2y_le hn_pos.le
        _ < r := h3_lt
    have hfy : |f (x + (2 - y) / ((n : ℝ) + 1)) - f x| ≤ η / 2 := by
      simpa [Real.dist_eq] using (hball hdist).le
    calc
      ‖f (x + (2 - y) / ((n : ℝ) + 1)) * φ y - f x * φ y‖
          = |f (x + (2 - y) / ((n : ℝ) + 1)) - f x| * |φ y| := by
            rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      _ = |f (x + (2 - y) / ((n : ℝ) + 1)) - f x| * φ y := by rw [abs_of_nonneg (hφ.nonneg y)]
      _ ≤ (η / 2) * φ y := mul_le_mul_of_nonneg_right hfy (hφ.nonneg y)
  have hrhs : (∫ y in (-1 : ℝ)..1, (η / 2) * φ y) = η / 2 := by
    rw [intervalIntegral.integral_const_mul, hφ.intervalIntegral_eq_one, mul_one]
  linarith [hnorm_le, hrhs]

/-- Positivity preservation: if `f` maps `(0, ∞)` into `(0, ∞)` and is continuous on `(0, ∞)`,
then `halfLineSmoothApprox f φ n` also maps `(0, ∞)` into `(0, ∞)`. -/
theorem mapsTo_Ioi_halfLineSmoothApprox {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ)
    (hf : ContinuousOn f (Set.Ioi 0))
    (hf_pos : Set.MapsTo f (Set.Ioi 0) (Set.Ioi 0))
    (n : ℕ) :
    Set.MapsTo (halfLineSmoothApprox f φ n) (Set.Ioi 0) (Set.Ioi 0) := by
  intro x hx
  rw [Set.mem_Ioi] at hx ⊢
  let g : ℝ → ℝ := fun y ↦ f (x + (2 - y) / ((n : ℝ) + 1))
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
    hf.comp
      (continuous_const.add ((continuous_const.sub continuous_id).div_const _)).continuousOn
      (fun y hy ↦ shift_arg_pos hx hy.2 n)
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  have hm_pos : 0 < g y₀ := hf_pos (shift_arg_pos hx hy₀.2 n)
  have hint_gφ : IntervalIntegrable (fun y ↦ g y * φ y) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      ((hg_cont.mul hφ.continuous.continuousOn).integrableOn_compact isCompact_Icc)
  have hint_mφ : IntervalIntegrable (fun y ↦ g y₀ * φ y) volume (-1) 1 :=
    (hφ.continuous.intervalIntegrable (-1) 1).const_mul (g y₀)
  have hle : (∫ y in (-1 : ℝ)..1, g y₀ * φ y) ≤ ∫ y in (-1 : ℝ)..1, g y * φ y :=
    intervalIntegral.integral_mono_on (by norm_num) hint_mφ hint_gφ fun y hy ↦
      mul_le_mul_of_nonneg_right (isMinOn_iff.mp hmin y hy) (hφ.nonneg y)
  have hm_int : (∫ y in (-1 : ℝ)..1, g y₀ * φ y) = g y₀ := by
    rw [intervalIntegral.integral_const_mul, hφ.intervalIntegral_eq_one, mul_one]
  rw [halfLineSmoothApprox_def]
  linarith [hm_pos, hm_int, hle]

/-- Derivative formula for `halfLineSmoothApprox` when `f` is `C¹` on `(0, ∞)`:
`deriv (halfLineSmoothApprox f φ n) x = ∫_{-1}^1 f'(x + (2 - y) / (n + 1)) φ(y) dy`. -/
theorem deriv_halfLineSmoothApprox {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ)
    (hf : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (halfLineSmoothApprox f φ n) x =
      ∫ y in (-1 : ℝ)..1, deriv f (x + (2 - y) / ((n : ℝ) + 1)) * φ y := by
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) := hf.differentiableOn one_ne_zero
  have hf'_cont : ContinuousOn (deriv f) (Set.Ioi 0) :=
    hf.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  let s : Set ℝ := Set.Ioo (x / 2) (2 * x)
  have hs : s ∈ 𝓝 x := Ioo_mem_nhds (half_lt_self hx) (lt_two_mul_self hx)
  let K : Set ℝ := Set.Icc (x / 2) (2 * x + 3)
  have hK_ne : K.Nonempty := Set.nonempty_Icc.mpr (by linarith [hx])
  have hK_sub : K ⊆ Set.Ioi 0 := fun z hz ↦ (half_pos hx).trans_le hz.1
  obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMaxOn hK_ne
    (hf'_cont.mono hK_sub).norm
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    hφ.continuous.norm.continuousOn
  set C : ℝ := ‖deriv f z₀‖ * ‖φ y₀‖
  have hn : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hmap_x : Set.MapsTo (fun y : ℝ ↦ x + (2 - y) / ((n : ℝ) + 1))
      (Set.Icc (-1 : ℝ) 1) (Set.Ioi 0) :=
    fun y hy ↦ shift_arg_pos hx hy.2 n
  have hderiv :
      HasDerivAt (halfLineSmoothApprox f φ n)
        (∫ y in (-1 : ℝ)..1, deriv f (x + (2 - y) / ((n : ℝ) + 1)) * φ y) x := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (E := ℝ) (μ := volume) (a := (-1 : ℝ)) (b := 1)
      (F := fun z y ↦ f (z + (2 - y) / ((n : ℝ) + 1)) * φ y)
      (F' := fun z y ↦ deriv f (z + (2 - y) / ((n : ℝ) + 1)) * φ y)
      (bound := fun _ ↦ C)
      hs ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hs] with z hz
      have hz_pos : 0 < z := (half_pos hx).trans hz.1
      have hmap_z : Set.MapsTo (fun y : ℝ ↦ z + (2 - y) / ((n : ℝ) + 1))
          (Set.Icc (-1 : ℝ) 1) (Set.Ioi 0) :=
        fun y hy ↦ shift_arg_pos hz_pos hy.2 n
      have hcont : ContinuousOn
          (fun y ↦ f (z + (2 - y) / ((n : ℝ) + 1)) * φ y) (Set.Icc (-1 : ℝ) 1) :=
        (hf.continuousOn.comp
          (continuous_const.add ((continuous_const.sub continuous_id).div_const _)).continuousOn
          hmap_z).mul hφ.continuous.continuousOn
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (hcont.integrableOn_compact isCompact_Icc).aestronglyMeasurable.mono_set
        Set.Ioc_subset_Icc_self
    · have hcont : ContinuousOn
          (fun y ↦ f (x + (2 - y) / ((n : ℝ) + 1)) * φ y) (Set.Icc (-1 : ℝ) 1) :=
        (hf.continuousOn.comp
          (continuous_const.add ((continuous_const.sub continuous_id).div_const _)).continuousOn
          hmap_x).mul hφ.continuous.continuousOn
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
        (hcont.integrableOn_compact isCompact_Icc)
    · have hcont : ContinuousOn
          (fun y ↦ deriv f (x + (2 - y) / ((n : ℝ) + 1)) * φ y) (Set.Icc (-1 : ℝ) 1) :=
        (hf'_cont.comp
          (continuous_const.add ((continuous_const.sub continuous_id).div_const _)).continuousOn
          hmap_x).mul hφ.continuous.continuousOn
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (hcont.integrableOn_compact isCompact_Icc).aestronglyMeasurable.mono_set
        Set.Ioc_subset_Icc_self
    · refine Filter.Eventually.of_forall fun y hy z hz ↦ ?_
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      have harg_K : z + (2 - y) / ((n : ℝ) + 1) ∈ K := by
        have hpos : 0 ≤ (2 - y) / ((n : ℝ) + 1) := div_nonneg (by linarith [hy.2]) hn.le
        have hle3 : (2 - y) / ((n : ℝ) + 1) ≤ 3 := by
          rw [div_le_iff₀ hn]
          have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith [hy.1]
        exact ⟨by linarith [hz.1, hpos], by linarith [hz.2, hle3]⟩
      rw [norm_mul]
      exact mul_le_mul (isMaxOn_iff.mp hz₀ _ harg_K)
        (isMaxOn_iff.mp hy₀ y ⟨hy.1.le, hy.2⟩) (norm_nonneg _) (norm_nonneg _)
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun y hy z hz ↦ ?_
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      have hz_pos : 0 < z := (half_pos hx).trans hz.1
      have harg_pos : 0 < z + (2 - y) / ((n : ℝ) + 1) := shift_arg_pos hz_pos hy.2 n
      have h1 : HasDerivAt (fun w : ℝ ↦ w + (2 - y) / ((n : ℝ) + 1)) 1 z :=
        (hasDerivAt_id z).add_const _
      have h2 : HasDerivAt f (deriv f (z + (2 - y) / ((n : ℝ) + 1)))
          (z + (2 - y) / ((n : ℝ) + 1)) :=
        ((hf_diff _ harg_pos).differentiableAt (isOpen_Ioi.mem_nhds harg_pos)).hasDerivAt
      simpa using (h2.comp z h1).mul_const (φ y)
  exact hderiv.deriv

/-- Derivative formula and pointwise convergence of `deriv (halfLineSmoothApprox f φ n)` to
`deriv f` on `(0, ∞)` when `f` is `C¹` on `(0, ∞)`. -/
theorem tendsto_deriv_halfLineSmoothApprox {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ)
    (hf : ContDiffOn ℝ 1 f (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    (∀ n : ℕ, deriv (halfLineSmoothApprox f φ n) x =
        ∫ y in (-1 : ℝ)..1, deriv f (x + (2 - y) / ((n : ℝ) + 1)) * φ y) ∧
      Tendsto (fun n : ℕ ↦ deriv (halfLineSmoothApprox f φ n) x) atTop (𝓝 (deriv f x)) := by
  refine ⟨fun n ↦ deriv_halfLineSmoothApprox hφ hf n hx, ?_⟩
  have heq : (fun n : ℕ ↦ deriv (halfLineSmoothApprox f φ n) x) =
      fun n : ℕ ↦ halfLineSmoothApprox (deriv f) φ n x :=
    funext fun n ↦ deriv_halfLineSmoothApprox hφ hf n hx
  rw [heq]
  exact tendsto_halfLineSmoothApprox hφ (hf.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl) hx

end HalfLineSmoothApprox

/-! ### Continuity of the Derivative of a Differentiable Concave Function -/

section ConcaveDerivContinuity

/-- Every differentiable concave function `f : ℝ → ℝ` on an open convex set `U ⊆ ℝ` has a
continuous derivative on `U` (by antitonicity of `deriv f` combined with Darboux's intermediate
value property). -/
theorem continuousOn_deriv_of_concaveOn_differentiableOn {U : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (hfc : ConcaveOn ℝ U f) (hfd : DifferentiableOn ℝ f U) :
    ContinuousOn (deriv f) U := by
  have hfd_at : ∀ x ∈ U, DifferentiableAt ℝ f x :=
    fun x hx ↦ (hfd x hx).differentiableAt (hU.mem_nhds hx)
  have hanti : AntitoneOn (deriv f) U := hfc.antitoneOn_deriv hfd_at
  intro x₀ hx₀
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, tendsto_order]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let a : ℝ := x₀ - δ / 2
  let b : ℝ := x₀ + δ / 2
  have hax₀ : a < x₀ := by dsimp [a]; linarith
  have hx₀b : x₀ < b := by dsimp [b]; linarith
  have haU : a ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show a - x₀ = -(δ / 2) by dsimp [a]; ring, abs_neg,
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have hbU : b ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show b - x₀ = δ / 2 by dsimp [b]; ring,
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  refine ⟨fun L hL ↦ ?_, fun M hM ↦ ?_⟩
  · by_cases hLb : L < deriv f b
    · filter_upwards [hU.mem_nhds hx₀, Iio_mem_nhds hx₀b] with x hxU hxb
      exact hLb.trans_le (hanti hxU hbU hxb.le)
    · push Not at hLb
      let m : ℝ := (L + deriv f x₀) / 2
      have hLm : L < m := by dsimp [m]; linarith
      have hmx₀ : m < deriv f x₀ := by dsimp [m]; linarith
      have hmb : deriv f b < m := hLb.trans_lt hLm
      have hsub_xb : Set.Icc x₀ b ⊆ U := hconv.ordConnected.out hx₀ hbU
      have hd_xb : ∀ x ∈ Set.Icc x₀ b, HasDerivWithinAt f (deriv f x) (Set.Icc x₀ b) x :=
        fun x hx ↦ (hfd_at x (hsub_xb hx)).hasDerivAt.hasDerivWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt hx₀b.le hd_xb hmx₀ hmb
      filter_upwards [hU.mem_nhds hx₀, Iio_mem_nhds hc_mem.1] with x hxU hxc
      exact hLm.trans_le (hc_eq ▸ hanti hxU (hsub_xb ⟨hc_mem.1.le, hc_mem.2.le⟩) hxc.le)
  · by_cases hMa : deriv f a < M
    · filter_upwards [hU.mem_nhds hx₀, Ioi_mem_nhds hax₀] with x hxU hax
      exact (hanti haU hxU hax.le).trans_lt hMa
    · push Not at hMa
      let m : ℝ := (deriv f x₀ + M) / 2
      have hx₀m : deriv f x₀ < m := by dsimp [m]; linarith
      have hmM : m < M := by dsimp [m]; linarith
      have hma : m < deriv f a := hmM.trans_le hMa
      have hsub_ax : Set.Icc a x₀ ⊆ U := hconv.ordConnected.out haU hx₀
      have hd_ax : ∀ x ∈ Set.Icc a x₀, HasDerivWithinAt f (deriv f x) (Set.Icc a x₀) x :=
        fun x hx ↦ (hfd_at x (hsub_ax hx)).hasDerivAt.hasDerivWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt hax₀.le hd_ax hma hx₀m
      filter_upwards [hU.mem_nhds hx₀, Ioi_mem_nhds hc_mem.2] with x hxU hcx
      exact (hc_eq ▸ hanti (hsub_ax ⟨hc_mem.1.le, hc_mem.2.le⟩) hxU hcx.le).trans_lt hmM

/-- Every differentiable concave function `f : ℝ → ℝ` on an open convex set `U ⊆ ℝ` is continuously
differentiable (`C¹`) on `U`. -/
theorem contDiffOn_one_of_concaveOn_differentiableOn {U : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (hfc : ConcaveOn ℝ U f) (hfd : DifferentiableOn ℝ f U) :
    ContDiffOn ℝ 1 f U := by
  rw [contDiffOn_one_iff_derivWithin hU.uniqueDiffOn]
  refine ⟨hfd, ?_⟩
  exact (continuousOn_deriv_of_concaveOn_differentiableOn hU hconv hfc hfd).congr
    fun x hx ↦ derivWithin_of_isOpen hU hx

end ConcaveDerivContinuity

end OperatorMonotone

end Papers.arxiv_2510_00121
