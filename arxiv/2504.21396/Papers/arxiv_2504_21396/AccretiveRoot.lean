module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Jochen Glück, Pavel
   Petrov, Stefan Tappe, "Square Root Operators and the Well-Posedness of Pseudodifferential
   Parabolic Models of Wave Phenomena", arXiv:2504.21396 (v1), https://arxiv.org/abs/2504.21396v1,
   DOI: https://doi.org/10.1016/j.aml.2025.109644. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21396.ResolventSquares
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars

import PaperLib.Analysis.Semigroups.Balakrishnan.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2504_21396.CayleyDilation
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Normed.Operator.Resolvent.Characterization
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Kato's `m`-Sectorial Square Root of an Accretive Operator (`arxiv-2504.21396`)

Existence and uniqueness of the `m`-sectorial square root of an accretive unbounded operator `T`
on a complex Hilbert space with `0 ∈ T.resolventSet` (`Kato, Perturbation Theory for Linear
Operators, Theorem V.3.35`), used in Proposition 3.3 (`prop:square-root-exist`) and in the
repaired uniqueness theorem (`prop:square-root-unique`, Repair 2) of `arXiv:2504.21396v1`:

1. `openLeftHalfPlane_subset_resolventSet_of_accretive`: if `T` is accretive and
   `0 ∈ T.resolventSet`, then `{z : ℂ | z.re < 0} ⊆ T.resolventSet`.
2. `isMDissipative_neg_restrictScalars_of_accretive`: `(-T).restrictScalars ℝ` is densely defined
   and `m`-dissipative, hence generates a complex-linear contraction semigroup `S` on `H` by
   Lumer–Phillips.
3. `exists_accretive_quarterSector_sqrt`: inverting the Balakrishnan fractional inverse
   `J = S.balakrishnanInv _ (1 / 2)` yields a closed square root `C` of `T` (`C.pow 2 = T`) with
   `0 ∈ C.resolventSet`, `C.numericalRange ⊆ quarterSector`, `C.spectrum ⊆ quarterSector`, and
   `C.spectrum ⊆ _root_.closure C.numericalRange`.
4. `accretiveSqrt_unique`: any two closed accretive square roots of `T` coincide (`Kato V.3.35`
   uniqueness).

## Main declarations

- `Papers.arxiv_2504_21396.openLeftHalfPlane_subset_resolventSet_of_accretive`: propagation of
  `0 ∈ T.resolventSet` to the entire open left half-plane `{z | z.re < 0}`.
- `Papers.arxiv_2504_21396.isMDissipative_neg_restrictScalars_of_accretive`: `m`-dissipativity
  of `(-T).restrictScalars ℝ`.
- `Papers.arxiv_2504_21396.exists_accretive_quarterSector_sqrt`: existence of the `m`-sectorial
  square root `C` of `T` in `quarterSector`.
- `Papers.arxiv_2504_21396.accretiveSqrt_unique`: uniqueness of closed accretive square roots
  when `0 ∈ T.resolventSet`.

## Source correspondence

- `arXiv_preprint-2.tex` (`arXiv:2504.21396v1`):
  - Section 3, Proposition 3.3 (lines 318–323, citing Kato V.3.35).
  - Section 3, Proposition 3.1 (repaired `m`-accretive uniqueness).

## Formalization Notes

None (supports Proposition 3.3 directly and provides Repair 2 for Proposition 3.1).
-/

public section

namespace Papers.arxiv_2504_21396

open Complex Filter MeasureTheory Metric Set Topology TauCeti.Semigroups
open PaperLib.LinearPMap (numericalRange)
open scoped ComplexConjugate InnerProductSpace LinearPMap

/-! ### Left half-plane resolvents and `m`-dissipativity of `-T` -/

section MDissipativeBridge

/-- Two unbounded operators sharing a point `z` in their resolvent sets with identical resolvents
at `z` are equal. -/
theorem eq_of_resolvent_eq {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {A B : X →ₗ.[𝕜] X} {z : 𝕜}
    (hzA : z ∈ A.resolventSet) (hzB : z ∈ B.resolventSet)
    (hR : A.resolvent z = B.resolvent z) : A = B := by
  refine LinearPMap.eq_of_le_of_mem_resolventSet ⟨fun x hxA ↦ ?_, fun x hxB hxy ↦ ?_⟩ hzA hzB
  · have hsub : A.resolvent z (z • x - A ⟨x, hxA⟩) = x :=
      LinearPMap.resolvent_smul_sub_apply hzA ⟨x, hxA⟩
    rw [← hsub, hR]
    exact LinearPMap.resolvent_mem_domain hzB _
  · let u : X := z • (x : X) - A x
    have hAu : A.resolvent z u = (x : X) := LinearPMap.resolvent_smul_sub_apply hzA x
    have hBu : B.resolvent z u = (x : X) := hR.symm.trans (by rfl) ▸ hAu
    have hdom : hxB = ⟨(x : X), by rw [← hBu]; exact LinearPMap.resolvent_mem_domain hzB u⟩ := by
      ext; exact hxy.symm
    rw [hdom]
    have hap := LinearPMap.apply_resolvent hzB u
    have hsub_eq : (⟨B.resolvent z u, LinearPMap.resolvent_mem_domain hzB u⟩ : B.domain) =
        ⟨(x : X), by rw [← hBu]; exact LinearPMap.resolvent_mem_domain hzB u⟩ :=
      Subtype.ext hBu
    rw [← hsub_eq, hap, hBu]
    dsimp only [u]
    abel

/-- For an accretive operator `T` on a complex Hilbert space with `0 ∈ T.resolventSet`, the open
left half-plane `{z : ℂ | z.re < 0}` lies in `T.resolventSet`. -/
theorem openLeftHalfPlane_subset_resolventSet_of_accretive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hacc : T.IsAccretive) (h0 : (0 : ℂ) ∈ T.resolventSet) :
    {z : ℂ | z.re < 0} ⊆ T.resolventSet := by
  have hsub_num : numericalRange T ⊆ rightHalfPlane :=
    (isAccretive_iff_numericalRange_subset_rightHalfPlane T).mp hacc
  have hcl_sub : _root_.closure (numericalRange T) ⊆ rightHalfPlane :=
    isClosed_rightHalfPlane.closure_subset_iff.mpr hsub_num
  have hS_sub : {z : ℂ | z.re < 0} ⊆ (_root_.closure (numericalRange T))ᶜ := by
    intro z hz hcl
    have hge : 0 ≤ z.re := mem_rightHalfPlane_iff.mp (hcl_sub hcl)
    have hlt : z.re < 0 := hz
    linarith
  have hS_conv : Convex ℝ {z : ℂ | z.re < 0} := by
    intro x hx y hy a b ha hb hab
    change x.re < 0 at hx
    change y.re < 0 at hy
    change (a • x + b • y).re < 0
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simp [hy]
    · have h1 : a * x.re < 0 := mul_neg_of_pos_of_neg ha_pos hx
      have h2 : b * y.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy.le
      linarith
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp T.isOpen_resolventSet 0 h0
  let z₀ : ℂ := (-(r / 2 : ℝ) : ℂ)
  have hz₀_S : z₀ ∈ {z : ℂ | z.re < 0} := by
    change z₀.re < 0
    simp only [z₀, Complex.neg_re, Complex.ofReal_re]
    linarith
  have hz₀_res : z₀ ∈ T.resolventSet := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  exact subset_resolventSet_of_isPreconnected_compl_closure_numericalRange T hS_sub
    hS_conv.isPreconnected ⟨z₀, hz₀_S, hz₀_res⟩

/-- If `T` is accretive on `H` and `0 ∈ T.resolventSet`, then `(-T).restrictScalars ℝ` is
`m`-dissipative and has dense domain. -/
theorem isMDissipative_neg_restrictScalars_of_accretive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hacc : T.IsAccretive) (h0 : (0 : ℂ) ∈ T.resolventSet) :
    Dense ((((-T).restrictScalars ℝ).domain : Set H)) ∧
      IsMDissipative ((-T).restrictScalars ℝ) := by
  have hleft := openLeftHalfPlane_subset_resolventSet_of_accretive hacc h0
  have hneg1 : (-1 : ℂ) ∈ T.resolventSet := hleft (by simp)
  have hdense : Dense (T.domain : Set H) := dense_domain_of_accretive hacc hneg1
  have hdom_eq : ((((-T).restrictScalars ℝ).domain : Set H)) = (T.domain : Set H) := by
    ext x
    rw [SetLike.mem_coe, LinearPMap.mem_restrictScalars_domain]
    rfl
  refine ⟨hdom_eq ▸ hdense, ?_⟩
  have hdiss : IsDissipative ((-T).restrictScalars ℝ) := by
    rw [isDissipative_iff]
    intro lam hlam x
    have hx_mem : (x : H) ∈ T.domain := ((-T).mem_restrictScalars_domain ℝ).mp x.2
    let xC : T.domain := ⟨(x : H), hx_mem⟩
    have hx_apply : ((-T).restrictScalars ℝ) x = -(T xC) := by
      rw [LinearPMap.restrictScalars_apply]
      rfl
    rw [hx_apply, sub_neg_eq_add, ← Complex.coe_smul]
    have hnorm_sq := @norm_add_sq ℂ H _ _ _ ((lam : ℂ) • (xC : H)) (T xC)
    simp only [RCLike.re_to_complex, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hlam.le] at hnorm_sq
    have hacc_x : 0 ≤ (⟪(xC : H), T xC⟫_ℂ).re := (LinearPMap.isAccretive_def T).mp hacc xC
    have hsq_le : (lam * ‖(x : H)‖) ^ 2 ≤ ‖(lam : ℂ) • (x : H) + T xC‖ ^ 2 := by
      have h1 : 0 ≤ 2 * (lam * (⟪(xC : H), T xC⟫_ℂ).re) :=
        mul_nonneg zero_le_two (mul_nonneg hlam.le hacc_x)
      have h2 : 0 ≤ ‖T xC‖ ^ 2 := sq_nonneg _
      change (lam * ‖(xC : H)‖) ^ 2 ≤ ‖(lam : ℂ) • (xC : H) + T xC‖ ^ 2
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  have h1_negT : (1 : ℂ) ∈ (-T).resolventSet := by
    rw [← neg_neg (1 : ℂ), LinearPMap.mem_resolventSet_neg_iff]
    exact hneg1
  have h1_real : (1 : ℝ) ∈ ((-T).restrictScalars ℝ).resolventSet := by
    rw [LinearPMap.mem_resolventSet_restrictScalars_iff]
    simpa using h1_negT
  exact hdiss.isMDissipative zero_lt_one (LinearPMap.smul_sub_bijective h1_real).2

end MDissipativeBridge

/-! ### Bounded inverse construction and Kato's `m`-sectorial square root (`Kato V.3.35`) -/

section BalakrishnanSqrt

/-- Turn an injective continuous linear operator `J : X →L[ℂ] X` on a Banach space into its closed
unbounded inverse `C` with domain `range J`, `C (J y) = y`, and `C.resolvent 0 = -J`. -/
private noncomputable def inverseOfInjectiveCLM {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (J : X →L[ℂ] X) (hinj : Function.Injective J) : X →ₗ.[ℂ] X :=
  { domain := LinearMap.range J.toLinearMap
    toFun := (LinearEquiv.ofInjective J.toLinearMap hinj).symm.toLinearMap }

private lemma inverseOfInjectiveCLM_spec {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (J : X →L[ℂ] X) (hinj : Function.Injective J) :
    let C := inverseOfInjectiveCLM J hinj
    LinearPMap.IsResolventAt C 0 (-J) ∧
      (0 : ℂ) ∈ C.resolventSet ∧
      C.resolvent 0 = -J ∧
      C.IsClosed ∧
      (∀ x : C.domain, ∃ y : X, J y = (x : X)) ∧
      (∀ y : X, ∃ hy : J y ∈ C.domain, C ⟨J y, hy⟩ = y) := by
  intro C
  have hmem_pos : ∀ y : X, J y ∈ C.domain := fun y ↦ ⟨y, rfl⟩
  have happly_J : ∀ y : X, C ⟨J y, hmem_pos y⟩ = y := fun y ↦
    LinearEquiv.symm_apply_eq (LinearEquiv.ofInjective J.toLinearMap hinj) |>.mpr rfl
  have hmem_neg : ∀ y : X, (-J) y ∈ C.domain := fun y ↦ by
    rw [neg_apply, ← map_neg]
    exact hmem_pos (-y)
  have hdom_pre : ∀ x : C.domain, ∃ y : X, J y = (x : X) := fun x ↦ x.2
  have hisRes : LinearPMap.IsResolventAt C 0 (-J) := by
    refine ⟨hmem_neg, fun y ↦ ?_, fun x ↦ ?_⟩
    · have hsub : (⟨(-J) y, hmem_neg y⟩ : C.domain) = ⟨J (-y), hmem_pos (-y)⟩ :=
        Subtype.ext (by simp)
      rw [zero_smul, zero_sub, hsub, happly_J (-y), neg_neg]
    · obtain ⟨y, hy⟩ := hdom_pre x
      have hx_sub : x = ⟨J y, hmem_pos y⟩ := Subtype.ext hy.symm
      rw [zero_smul, zero_sub, hx_sub, happly_J y]
      simp [hy]
  have h0 : (0 : ℂ) ∈ C.resolventSet := hisRes.mem_resolventSet
  have hres0 : C.resolvent 0 = -J := LinearPMap.resolvent_eq_of_isResolventAt hisRes
  have hclosed : C.IsClosed := (LinearPMap.mem_resolventSet_iff_isClosed_and_bijective.mp h0).1
  exact ⟨hisRes, h0, hres0, hclosed, hdom_pre, fun y ↦ ⟨hmem_pos y, happly_J y⟩⟩

private lemma conj_mem_quarterSector {z : ℂ} (hz : z ∈ quarterSector) :
    conj z ∈ quarterSector := by
  rw [mem_quarterSector_iff] at hz ⊢
  simpa [Complex.conj_re, Complex.conj_im] using hz

private lemma ofReal_mul_mem_quarterSector {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hz : z ∈ quarterSector) : (c : ℂ) * z ∈ quarterSector := by
  rw [mem_quarterSector_iff] at hz ⊢
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hz hc

private lemma spectrum_subset_closure_numericalRange_of_quarterSector {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {C : H →ₗ.[ℂ] H}
    (hnum : numericalRange C ⊆ quarterSector)
    (hI : Complex.I ∈ C.resolventSet) :
    C.spectrum ⊆ _root_.closure (numericalRange C) := by
  have hcl_sub : _root_.closure (numericalRange C) ⊆ quarterSector :=
    isClosed_quarterSector.closure_subset_iff.mpr hnum
  have hcompl_quarter_sub : quarterSectorᶜ ⊆ C.resolventSet := by
    have hsub : quarterSectorᶜ ⊆ (_root_.closure (numericalRange C))ᶜ :=
      compl_subset_compl.mpr hcl_sub
    have hI_compl : Complex.I ∈ quarterSectorᶜ := by
      simp [mem_quarterSector_iff]
    exact subset_resolventSet_of_isPreconnected_compl_closure_numericalRange C hsub
      isPreconnected_compl_quarterSector ⟨Complex.I, hI_compl, hI⟩
  intro z₀ hz₀_spec
  by_contra hz₀_not_cl
  have hz₀_not_res : z₀ ∉ C.resolventSet := (LinearPMap.mem_spectrum_iff C z₀).mp hz₀_spec
  by_cases hne : numericalRange C = ∅
  · have hcl_empty : _root_.closure (numericalRange C) = ∅ := by simp [hne]
    have huniv : (Set.univ : Set ℂ) ⊆ C.resolventSet :=
      subset_resolventSet_of_isPreconnected_compl_closure_numericalRange C
        (by simp [hcl_empty]) isPreconnected_univ ⟨Complex.I, trivial, hI⟩
    exact hz₀_not_res (huniv trivial)
  · obtain ⟨f, u, hfu_lt, hfu_gt⟩ := geometric_hahn_banach_point_closed
      (PaperLib.LinearPMap.convex_numericalRange C).closure isClosed_closure hz₀_not_cl
    let U : Set ℂ := {z : ℂ | f z < u}
    have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
      change f x < u at hx
      change f y < u at hy
      change f (a • x + b • y) < u
      simp only [map_add, map_smul, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]; exact hy
      · have h1 : a * f x < a * u := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * f y ≤ b * u := mul_le_mul_of_nonneg_left hy.le hb
        linarith [show a * u + b * u = u by rw [← add_mul, hab, one_mul]]
    have hU_sub : U ⊆ (_root_.closure (numericalRange C))ᶜ := fun z hz hcl ↦ by
      have hz_lt : f z < u := hz
      exact lt_irrefl (f z) (hz_lt.trans (hfu_gt z hcl))
    let v₁ : ℂ := 1 + 2 * Complex.I
    let v₂ : ℂ := 1 - 2 * Complex.I
    let v₃ : ℂ := -2
    have hsum_zero : f v₁ + f v₂ + f v₃ = 0 := by
      have hv : v₁ + v₂ + v₃ = 0 := by dsimp only [v₁, v₂, v₃]; ring
      rw [← map_add, ← map_add, hv, map_zero]
    have hex_dir : ∃ v : ℂ, f v ≤ 0 ∧
        ∀ t : ℝ, |z₀.re| + |z₀.im| + 1 ≤ t → z₀ + (t : ℝ) • v ∈ quarterSectorᶜ := by
      by_cases hv1 : f v₁ ≤ 0
      · refine ⟨v₁, hv1, fun t ht ↦ ?_⟩
        rw [Set.mem_compl_iff, mem_quarterSector_iff, not_le]
        have hre_eq : (z₀ + (t : ℝ) • v₁).re = z₀.re + t := by simp [v₁]
        have him_eq : (z₀ + (t : ℝ) • v₁).im = z₀.im + 2 * t := by simp [v₁]; ring
        rw [hre_eq, him_eq]
        have h2 : 2 * t - |z₀.im| ≤ |z₀.im + 2 * t| := by
          have := abs_sub_abs_le_abs_sub (2 * t) (-z₀.im)
          rw [abs_of_pos (by linarith [abs_nonneg z₀.re, abs_nonneg z₀.im] : 0 < 2 * t),
            abs_neg, sub_neg_eq_add, add_comm] at this
          linarith
        linarith [le_abs_self z₀.re, abs_nonneg z₀.re, abs_nonneg z₀.im]
      · by_cases hv2 : f v₂ ≤ 0
        · refine ⟨v₂, hv2, fun t ht ↦ ?_⟩
          rw [Set.mem_compl_iff, mem_quarterSector_iff, not_le]
          have hre_eq : (z₀ + (t : ℝ) • v₂).re = z₀.re + t := by simp [v₂]
          have him_eq : (z₀ + (t : ℝ) • v₂).im = z₀.im - 2 * t := by simp [v₂]; ring
          rw [hre_eq, him_eq]
          have h2 : 2 * t - |z₀.im| ≤ |z₀.im - 2 * t| := by
            have := abs_sub_abs_le_abs_sub (2 * t) z₀.im
            rw [abs_of_pos (by linarith [abs_nonneg z₀.re, abs_nonneg z₀.im] : 0 < 2 * t),
              abs_sub_comm] at this
            linarith
          linarith [le_abs_self z₀.re, abs_nonneg z₀.re, abs_nonneg z₀.im]
        · have hv3 : f v₃ ≤ 0 := by linarith
          refine ⟨v₃, hv3, fun t ht ↦ ?_⟩
          rw [Set.mem_compl_iff, mem_quarterSector_iff, not_le]
          have hre_eq : (z₀ + (t : ℝ) • v₃).re = z₀.re - 2 * t := by simp [v₃]; ring
          have him_eq : (z₀ + (t : ℝ) • v₃).im = z₀.im := by simp [v₃]
          rw [hre_eq, him_eq]
          linarith [le_abs_self z₀.re, abs_nonneg z₀.re, abs_nonneg z₀.im]
    obtain ⟨v, hfv, hv_out⟩ := hex_dir
    let t₀ : ℝ := |z₀.re| + |z₀.im| + 1
    have ht₀_pos : 0 < t₀ := by positivity
    let w₀ : ℂ := z₀ + t₀ • v
    have hw₀_U : w₀ ∈ U := by
      change f (z₀ + t₀ • v) < u
      simp only [map_add, map_smul, smul_eq_mul]
      linarith [mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le hfv]
    have hw₀_res : w₀ ∈ C.resolventSet := hcompl_quarter_sub (hv_out t₀ le_rfl)
    have hU_res : U ⊆ C.resolventSet :=
      subset_resolventSet_of_isPreconnected_compl_closure_numericalRange C hU_sub
        hU_conv.isPreconnected ⟨w₀, hw₀_U, hw₀_res⟩
    exact hz₀_not_res (hU_res hfu_lt)

/-- If `T : H →ₗ.[ℂ] H` is accretive on a complex Hilbert space `H` and `0 ∈ T.resolventSet`, then
there exists a closed operator `C : H →ₗ.[ℂ] H` such that `C.pow 2 = T`, `0 ∈ C.resolventSet`,
`numericalRange C ⊆ quarterSector`, `C.spectrum ⊆ quarterSector`, and
`C.spectrum ⊆ _root_.closure (numericalRange C)`. -/
theorem exists_accretive_quarterSector_sqrt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hacc : T.IsAccretive) (h0 : (0 : ℂ) ∈ T.resolventSet) :
    ∃ C : H →ₗ.[ℂ] H,
      C.IsClosed ∧
      C.pow 2 = T ∧
      (0 : ℂ) ∈ C.resolventSet ∧
      numericalRange C ⊆ quarterSector ∧
      C.spectrum ⊆ quarterSector ∧
      C.spectrum ⊆ _root_.closure (numericalRange C) := by
  have hleft := openLeftHalfPlane_subset_resolventSet_of_accretive hacc h0
  have hres_negT : ∀ z : ℂ, 0 < z.re → z ∈ (-T).resolventSet := fun z hz ↦ by
    rw [← neg_neg z, LinearPMap.mem_resolventSet_neg_iff]
    exact hleft (by simp [hz])
  have h0_negT : (0 : ℂ) ∈ (-T).resolventSet := by
    rw [← neg_zero, LinearPMap.mem_resolventSet_neg_iff]; exact h0
  obtain ⟨hdense, hmdiss⟩ := isMDissipative_neg_restrictScalars_of_accretive hacc h0
  obtain ⟨S, hS_gen⟩ := hmdiss.exists_contractionSemigroup_generator_eq hdense
  let S₀ := S.toStronglyContinuousSemigroup
  have hS_cl : S₀.IsComplexLinear :=
    S₀.isComplexLinear_of_generator_eq_restrictScalars hS_gen
  have hS_cgen : S₀.complexGenerator hS_cl = -T :=
    S₀.complexGenerator_eq_of_generator_eq_restrictScalars hS_cl hS_gen
  have hb : S₀.HasGrowthBound 0 1 := S.hasGrowthBound
  have h0_cgen : (0 : ℂ) ∈ (S₀.complexGenerator hS_cl).resolventSet := hS_cgen ▸ h0_negT
  let J : H →L[ℂ] H := S₀.balakrishnanInv hS_cl (1 / 2)
  have hsq_J : J ∘L J = (-T).resolvent 0 := by
    have hcomp := S₀.balakrishnanInv_comp_sub_one hS_cl hb h0_cgen
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hS_cgen] at hcomp
    exact hcomp
  have hinj_R0 : Function.Injective ((-T).resolvent 0) := fun u v huv ↦ by
    have h1 := LinearPMap.smul_sub_apply_resolvent h0_negT u
    have h2 := LinearPMap.smul_sub_apply_resolvent h0_negT v
    have hdom_eq :
        (⟨(-T).resolvent 0 u, LinearPMap.resolvent_mem_domain h0_negT u⟩ : (-T).domain) =
        ⟨(-T).resolvent 0 v, LinearPMap.resolvent_mem_domain h0_negT v⟩ := Subtype.ext huv
    rw [zero_smul, zero_sub] at h1 h2
    rw [← h1, hdom_eq, h2]
  have hinj_J : Function.Injective J := fun u v huv ↦
    hinj_R0 (by rw [← hsq_J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, huv])
  let C : H →ₗ.[ℂ] H := inverseOfInjectiveCLM J hinj_J
  obtain ⟨_, hC0, hCres0, hCclosed, hdom_pre, hCJ⟩ := inverseOfInjectiveCLM_spec J hinj_J
  have hC_sq : C.pow 2 = T := by
    obtain ⟨h0_pow, hres_pow⟩ := mem_resolventSet_pow_two hC0 (by simpa using hC0)
    simp only [sq, mul_zero, neg_zero] at h0_pow hres_pow
    rw [hCres0, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg, hsq_J,
      show (-T).resolvent 0 = -T.resolvent 0 from by
        simpa using LinearPMap.resolvent_neg h0, neg_neg] at hres_pow
    exact eq_of_resolvent_eq h0_pow h0 hres_pow
  -- Pass `ε → 0⁺` on cutoff Balakrishnan integrals to get `⟪y, J y⟫_ℂ ∈ quarterSector`
  have hint_full : IntegrableOn
      (fun s : ℝ ↦ (s ^ (-(1 / 2 : ℝ)) : ℝ) • (-T).resolvent (s : ℂ)) (Ioi 0) := by
    have h := S₀.integrableOn_rpow_neg_smul_resolvent hS_cl hb h0_cgen
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rwa [hS_cgen] at h
  let f : ℝ → H →L[ℂ] H := fun s ↦ (s ^ (-(1 / 2 : ℝ)) : ℝ) • (-T).resolvent (s : ℂ)
  have htend_int :
      Tendsto (fun ε : ℝ ↦ ∫ s in Ioi ε, f s) (𝓝[>] 0) (𝓝 (∫ s in Ioi (0 : ℝ), f s)) := by
    have heq_ind : (fun ε : ℝ ↦ ∫ s in Ioi ε, f s) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ∫ s in Ioi (0 : ℝ), (Ioi ε).indicator f s := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := mem_Ioi.mp hε
      rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hε0.le)]
    refine Tendsto.congr' heq_ind.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖) ?_ ?_ hint_full.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact hint_full.aestronglyMeasurable.indicator measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards with s
      exact norm_indicator_le_norm_self f s
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := mem_Ioi.mp hs
      have hev : (fun ε : ℝ ↦ (Ioi ε).indicator f s) =ᶠ[𝓝[>] 0] fun _ ↦ f s := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs0)] with ε hε
        exact indicator_of_mem (mem_Ioi.mpr (mem_Iio.mp hε)) f
      exact tendsto_const_nhds.congr' hev.symm
  have hJ_sector : ∀ y : H, ⟪y, J y⟫_ℂ ∈ quarterSector := fun y ↦ by
    have htend_y : Tendsto (fun ε : ℝ ↦ ⟪y, (∫ s in Ioi ε, f s) y⟫_ℂ)
        (𝓝[>] 0) (𝓝 ⟪y, (∫ s in Ioi (0 : ℝ), f s) y⟫_ℂ) := by
      have hcont_ev : Continuous (fun A : H →L[ℂ] H ↦ ⟪y, A y⟫_ℂ) :=
        (innerSL ℂ y).continuous.comp (ContinuousLinearMap.apply ℂ H y).continuous
      exact (hcont_ev.tendsto _).comp htend_int
    have hmem_int : ⟪y, (∫ s in Ioi (0 : ℝ), f s) y⟫_ℂ ∈ quarterSector := by
      refine isClosed_quarterSector.mem_of_tendsto htend_y ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact inner_integral_cutoff_resolvent_mem_quarterSector hacc hres_negT (mem_Ioi.mp hε) y
    have hJ_eq : J y = ((Real.sin (Real.pi * (1 / 2)) / Real.pi : ℝ) •
        ∫ s in Ioi (0 : ℝ), f s) y := by
      dsimp only [J, f]
      rw [S₀.balakrishnanInv_def hS_cl (1 / 2), hS_cgen]
    have hc_nonneg : 0 ≤ Real.sin (Real.pi * (1 / 2)) / Real.pi := by
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      positivity [Real.pi_pos]
    rw [hJ_eq, smul_apply, ← Complex.coe_smul, inner_smul_right]
    exact ofReal_mul_mem_quarterSector hc_nonneg hmem_int
  have hC_num : numericalRange C ⊆ quarterSector := by
    intro w hw
    rw [PaperLib.LinearPMap.mem_numericalRange_iff] at hw
    obtain ⟨x, _, rfl⟩ := hw
    obtain ⟨y, hy⟩ := hdom_pre x
    obtain ⟨hy_dom, hCy⟩ := hCJ y
    have hx_sub : x = ⟨J y, hy_dom⟩ := Subtype.ext hy.symm
    rw [hx_sub, hCy]
    change ⟪J y, y⟫_ℂ ∈ quarterSector
    rw [← inner_conj_symm (J y) y]
    exact conj_mem_quarterSector (hJ_sector y)
  have hI_res : Complex.I ∈ C.resolventSet := by
    have hneg1 : (-1 : ℂ) ∈ (C.pow 2).resolventSet := by
      rw [hC_sq]; exact hleft (by simp)
    have hI2 : Complex.I ^ 2 ∈ (C.pow 2).resolventSet := by
      simpa [Complex.I_sq] using hneg1
    exact ((pow_two_mem_resolventSet_iff hCclosed).mp hI2).1
  have hC_spec_cl : C.spectrum ⊆ _root_.closure (numericalRange C) :=
    spectrum_subset_closure_numericalRange_of_quarterSector hC_num hI_res
  have hC_spec_q : C.spectrum ⊆ quarterSector :=
    hC_spec_cl.trans (isClosed_quarterSector.closure_subset_iff.mpr hC_num)
  exact ⟨C, hCclosed, hC_sq, hC0, hC_num, hC_spec_q, hC_spec_cl⟩

/-- If `T : H →ₗ.[ℂ] H` is accretive on a complex Hilbert space `H` with `0 ∈ T.resolventSet`, then
any two closed accretive operators `C₁, C₂` satisfying `C₁.pow 2 = T` and `C₂.pow 2 = T` are
equal. -/
theorem accretiveSqrt_unique {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T C₁ C₂ : H →ₗ.[ℂ] H}
    (hT_acc : T.IsAccretive) (hT_0 : (0 : ℂ) ∈ T.resolventSet)
    (hC₁_cl : C₁.IsClosed) (hC₁_acc : C₁.IsAccretive) (hC₁_sq : C₁.pow 2 = T)
    (hC₂_cl : C₂.IsClosed) (hC₂_acc : C₂.IsAccretive) (hC₂_sq : C₂.pow 2 = T) :
    C₁ = C₂ := by
  have hleft := openLeftHalfPlane_subset_resolventSet_of_accretive hT_acc hT_0
  have h0_negT : (0 : ℂ) ∈ (-T).resolventSet := by
    rw [← neg_zero, LinearPMap.mem_resolventSet_neg_iff]; exact hT_0
  obtain ⟨hdense, hmdiss⟩ := isMDissipative_neg_restrictScalars_of_accretive hT_acc hT_0
  obtain ⟨S, hS_gen⟩ := hmdiss.exists_contractionSemigroup_generator_eq hdense
  let S₀ := S.toStronglyContinuousSemigroup
  have hS_cl : S₀.IsComplexLinear :=
    S₀.isComplexLinear_of_generator_eq_restrictScalars hS_gen
  have hS_cgen : S₀.complexGenerator hS_cl = -T :=
    S₀.complexGenerator_eq_of_generator_eq_restrictScalars hS_cl hS_gen
  have hb : S₀.HasGrowthBound 0 1 := S.hasGrowthBound
  have h0_cgen : (0 : ℂ) ∈ (S₀.complexGenerator hS_cl).resolventSet := hS_cgen ▸ h0_negT
  let J : H →L[ℂ] H := S₀.balakrishnanInv hS_cl (1 / 2)
  have hsq_J : J ∘L J = (-T).resolvent 0 := by
    have hcomp := S₀.balakrishnanInv_comp_sub_one hS_cl hb h0_cgen
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hS_cgen] at hcomp
    exact hcomp
  have hint_full : IntegrableOn
      (fun s : ℝ ↦ (s ^ (-(1 / 2 : ℝ)) : ℝ) • (-T).resolvent (s : ℂ)) (Ioi 0) := by
    have h := S₀.integrableOn_rpow_neg_smul_resolvent hS_cl hb h0_cgen
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rwa [hS_cgen] at h
  -- Show any closed accretive square root `B` of `T` satisfies `0 ∈ B.resolventSet` and
  -- `B.resolvent 0 = -J`
  have h_eq_negJ : ∀ B : H →ₗ.[ℂ] H, B.IsClosed → B.IsAccretive → B.pow 2 = T →
      ∃ hB0 : (0 : ℂ) ∈ B.resolventSet, B.resolvent 0 = -J := by
    intro B hB_cl hB_acc hB_sq
    have hB0 : (0 : ℂ) ∈ B.resolventSet := by
      have h02 : (0 : ℂ) ^ 2 ∈ (B.pow 2).resolventSet := by
        simpa [hB_sq] using hT_0
      exact ((pow_two_mem_resolventSet_iff hB_cl).mp h02).1
    refine ⟨hB0, ?_⟩
    let R₀ : H →L[ℂ] H := -B.resolvent 0
    suffices hR₀_eq : R₀ = J by
      calc B.resolvent 0 = -(-B.resolvent 0) := (neg_neg _).symm
        _ = -J := congrArg (-·) hR₀_eq
    have hsq_R₀ : R₀ ∘L R₀ = (-T).resolvent 0 := by
      obtain ⟨_, hres_pow⟩ := mem_resolventSet_pow_two hB0 (by simpa using hB0)
      simp only [sq, mul_zero, neg_zero, hB_sq] at hres_pow
      dsimp only [R₀]
      rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg,
        show (-T).resolvent 0 = -T.resolvent 0 from by
          simpa using LinearPMap.resolvent_neg hT_0, hres_pow, neg_neg]
    have hcomm_res : ∀ s : ℝ, 0 < s →
        R₀ ∘L (-T).resolvent (s : ℂ) = (-T).resolvent (s : ℂ) ∘L R₀ := fun s hs ↦ by
      let w : ℂ := Complex.I * (Real.sqrt s : ℂ)
      have hw_sq : w ^ 2 = -(s : ℂ) := by
        dsimp only [w]
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hs.le]
        ring
      have hnegs_res : -(s : ℂ) ∈ T.resolventSet := hleft (by simp [hs])
      have hw_res : w ∈ B.resolventSet ∧ -w ∈ B.resolventSet :=
        (pow_two_mem_resolventSet_iff hB_cl).mp (by rwa [hw_sq, hB_sq])
      obtain ⟨_, hpow_s⟩ := mem_resolventSet_pow_two hw_res.1 hw_res.2
      rw [hw_sq, hB_sq] at hpow_s
      have hnegT_s : (-T).resolvent (s : ℂ) = B.resolvent w ∘L B.resolvent (-w) := by
        have hshift := LinearPMap.resolvent_neg hnegs_res
        rw [neg_neg] at hshift
        rw [hshift, hpow_s, neg_neg]
      rw [hnegT_s]
      dsimp only [R₀]
      rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]
      congr 1
      calc B.resolvent 0 ∘L (B.resolvent w ∘L B.resolvent (-w))
          = (B.resolvent 0 ∘L B.resolvent w) ∘L B.resolvent (-w) :=
            (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = (B.resolvent w ∘L B.resolvent 0) ∘L B.resolvent (-w) := by
            rw [LinearPMap.resolvent_comm hB0 hw_res.1]
        _ = B.resolvent w ∘L (B.resolvent 0 ∘L B.resolvent (-w)) :=
            ContinuousLinearMap.comp_assoc _ _ _
        _ = B.resolvent w ∘L (B.resolvent (-w) ∘L B.resolvent 0) := by
            rw [LinearPMap.resolvent_comm hB0 hw_res.2]
        _ = (B.resolvent w ∘L B.resolvent (-w)) ∘L B.resolvent 0 :=
            (ContinuousLinearMap.comp_assoc _ _ _).symm
    have hcomm_J : R₀ ∘L J = J ∘L R₀ := by
      let commCLM : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
        ((ContinuousLinearMap.compL ℂ H H H R₀) -
          (ContinuousLinearMap.compL ℂ H H H).flip R₀).restrictScalars ℝ
      have hcomm_int : commCLM (∫ s in Ioi (0 : ℝ),
          (s ^ (-(1 / 2 : ℝ)) : ℝ) • (-T).resolvent (s : ℂ)) = 0 := by
        rw [← commCLM.integral_comp_comm hint_full]
        have hzero : ∫ s in Ioi (0 : ℝ),
            commCLM ((s ^ (-(1 / 2 : ℝ)) : ℝ) • (-T).resolvent (s : ℂ)) =
            ∫ _ in Ioi (0 : ℝ), (0 : H →L[ℂ] H) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          rw [map_smul]
          have hcs := hcomm_res s (mem_Ioi.mp hs)
          change (s ^ (-(1 / 2 : ℝ)) : ℝ) •
            (R₀ ∘L (-T).resolvent (s : ℂ) - (-T).resolvent (s : ℂ) ∘L R₀) = 0
          rw [hcs, sub_self, smul_zero]
        rw [hzero, integral_zero]
      have hcomm_J0 : commCLM J = 0 := by
        dsimp only [J]
        rw [S₀.balakrishnanInv_def hS_cl (1 / 2), hS_cgen, map_smul, hcomm_int, smul_zero]
      exact sub_eq_zero.mp hcomm_J0
    have hacc_R₀ : ∀ x : H, 0 ≤ (⟪x, R₀ x⟫_ℂ).re := fun x ↦ by
      let u : B.domain := ⟨B.resolvent 0 x, LinearPMap.resolvent_mem_domain hB0 x⟩
      have hBu : B u = -x := by
        simpa [u] using LinearPMap.apply_resolvent hB0 x
      have hB_negu : B (-u) = x := by rw [LinearPMap.map_neg, hBu, neg_neg]
      have hR₀_x : R₀ x = ((-u : B.domain) : H) := rfl
      rw [hR₀_x, ← hB_negu, ← inner_conj_symm (B (-u)) ((-u : B.domain) : H), Complex.conj_re]
      exact (LinearPMap.isAccretive_def B).mp hB_acc (-u)
    have hres_re_lower : ∀ (x : H) {s : ℝ}, 0 < s →
        s * ‖(-T).resolvent (s : ℂ) x‖ ^ 2 ≤ (⟪x, (-T).resolvent (s : ℂ) x⟫_ℂ).re := by
      intro x s hs
      have hs_mem : (s : ℂ) ∈ (-T).resolventSet := by
        rw [← neg_neg (s : ℂ), LinearPMap.mem_resolventSet_neg_iff]
        exact hleft (by simp [hs])
      let v : T.domain := ⟨(-T).resolvent (s : ℂ) x, LinearPMap.resolvent_mem_domain hs_mem x⟩
      have hx_eq : x = (s : ℂ) • (v : H) + T v := by
        have hap := LinearPMap.smul_sub_apply_resolvent hs_mem x
        have hneg : (-T) ⟨(-T).resolvent (s : ℂ) x, LinearPMap.resolvent_mem_domain hs_mem x⟩ =
            -(T v) := rfl
        rw [hneg, sub_neg_eq_add] at hap
        exact hap.symm
      calc s * ‖(-T).resolvent (s : ℂ) x‖ ^ 2
          ≤ s * ‖(v : H)‖ ^ 2 + (⟪(v : H), T v⟫_ℂ).re :=
            le_add_of_nonneg_right ((LinearPMap.isAccretive_def T).mp hT_acc v)
        _ = (⟪(v : H), (s : ℂ) • (v : H) + T v⟫_ℂ).re := by
            rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
            simp [← Complex.ofReal_pow]
        _ = (⟪x, (-T).resolvent (s : ℂ) x⟫_ℂ).re := by
            rw [← hx_eq, ← inner_conj_symm (x) (v : H), Complex.conj_re]
    ext z
    let x : H := (R₀ - J) z
    suffices hx0 : x = 0 by
      exact sub_eq_zero.mp hx0
    have hsum_x : (R₀ + J) x = 0 := by
      dsimp only [x]
      calc (R₀ + J) ((R₀ - J) z)
          = ((R₀ + J) ∘L (R₀ - J)) z := rfl
        _ = (R₀ ∘L R₀ - R₀ ∘L J + J ∘L R₀ - J ∘L J) z := by
            simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_sub]
            abel_nf
        _ = 0 := by rw [hcomm_J, sub_add_cancel, hsq_R₀, hsq_J, sub_self, zero_apply]
    have hR₀_eq_negJ : R₀ x = -(J x) :=
      eq_neg_of_add_eq_zero_left (by simpa [add_apply] using hsum_x)
    let φ : H →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)
    have hφ_apply : ∀ w : H, φ w = (⟪x, w⟫_ℂ).re := fun _ ↦ rfl
    let g : ℝ → H := fun s ↦ (s ^ (-(1 / 2 : ℝ)) : ℝ) • (-T).resolvent (s : ℂ) x
    have hg_int : IntegrableOn g (Ioi 0) :=
      ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).integrable_comp hint_full
    let ψ : ℝ → ℝ := fun s ↦ φ (g s)
    have hψ_int : IntegrableOn ψ (Ioi 0) := φ.integrable_comp hg_int
    have hψ_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ ψ s := fun s hs ↦ by
      have hs0 : 0 < s := mem_Ioi.mp hs
      dsimp only [ψ, g]
      rw [map_smul, smul_eq_mul, hφ_apply]
      exact mul_nonneg (Real.rpow_nonneg hs0.le _)
        ((mul_nonneg hs0.le (sq_nonneg _)).trans (hres_re_lower x hs0))
    have hc_pos : 0 < Real.sin (Real.pi * (1 / 2)) / Real.pi := by
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      exact div_pos zero_lt_one Real.pi_pos
    have hJx_eq : (⟪x, J x⟫_ℂ).re =
        (Real.sin (Real.pi * (1 / 2)) / Real.pi) * ∫ s in Ioi (0 : ℝ), ψ s := by
      have hbal := S₀.balakrishnanInv_apply hS_cl hb h0_cgen
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) x
      change J x = _ at hbal
      simp_rw [hS_cgen] at hbal
      rw [← hφ_apply (J x), hbal, map_smul, smul_eq_mul, φ.integral_comp_comm hg_int]
    have hJx_nonneg : 0 ≤ (⟪x, J x⟫_ℂ).re := by
      rw [hJx_eq]
      exact mul_nonneg hc_pos.le (setIntegral_nonneg measurableSet_Ioi hψ_nonneg)
    have hR₀x_nonneg : 0 ≤ (⟪x, R₀ x⟫_ℂ).re := hacc_R₀ x
    rw [hR₀_eq_negJ, inner_neg_right, Complex.neg_re] at hR₀x_nonneg
    have hJx_zero : (⟪x, J x⟫_ℂ).re = 0 := le_antisymm (by linarith) hJx_nonneg
    have hint_ψ_zero : ∫ s in Ioi (0 : ℝ), ψ s = 0 := by
      rw [hJx_eq] at hJx_zero
      exact (mul_eq_zero.mp hJx_zero).resolve_left hc_pos.ne'
    have hψ1_cont : ContinuousAt ψ 1 := by
      have h1_mem : (1 : ℂ) ∈ (-T).resolventSet := by
        rw [← neg_neg (1 : ℂ), LinearPMap.mem_resolventSet_neg_iff]
        exact hleft (by simp)
      have hres_cont : ContinuousAt (fun s : ℝ ↦ (-T).resolvent (s : ℂ) x) 1 := by
        have han : ContinuousAt ((-T).resolvent) ((1 : ℝ) : ℂ) := by
          simpa using (LinearPMap.analyticOnNhd_resolvent (-T) 1 h1_mem).continuousAt
        exact (ContinuousLinearMap.apply ℂ H x).continuous.continuousAt.comp
          (han.comp Complex.continuous_ofReal.continuousAt)
      have hrpow_cont : ContinuousAt (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) 1 :=
        ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl one_ne_zero)
      exact φ.continuous.continuousAt.comp (hrpow_cont.smul hres_cont)
    have hψ1_le : ψ 1 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.continuousAt_iff.mp hψ1_cont (ψ 1 / 2) (half_pos hpos)
      let r : ℝ := min (δ / 2) (1 / 2)
      have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
      have hsub_Icc : Icc (1 - r) (1 + r) ⊆ Ioi (0 : ℝ) := fun s hs ↦ by
        simp only [mem_Ioi]; linarith [hs.1, min_le_right (δ / 2) (1 / 2 : ℝ)]
      have hge_half : ∀ s ∈ Icc (1 - r) (1 + r), ψ 1 / 2 ≤ ψ s := fun s hs ↦ by
        have hdist : dist s 1 < δ := by
          rw [Real.dist_eq, abs_lt]
          have hr_le : r ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hs.1, hs.2, hδ_pos]
        have hlt := hδ_ball hdist
        rw [Real.dist_eq, abs_lt] at hlt
        linarith
      have hsub_int : ∫ s in Icc (1 - r) (1 + r), ψ s ≤ ∫ s in Ioi (0 : ℝ), ψ s :=
        setIntegral_mono_set hψ_int
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hψ_nonneg s hs)
          hsub_Icc.eventuallySubset
      have hlow_int : (2 * r) * (ψ 1 / 2) ≤ ∫ s in Icc (1 - r) (1 + r), ψ s := by
        have hconst : ∫ _ in Icc (1 - r) (1 + r), (ψ 1 / 2) = (2 * r) * (ψ 1 / 2) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          ring
        rw [← hconst]
        exact setIntegral_mono_on (integrableOn_const (by simp)) (hψ_int.mono_set hsub_Icc)
          measurableSet_Icc hge_half
      have hpos_prod : 0 < (2 * r) * (ψ 1 / 2) := by positivity
      linarith
    have hnorm1_sq : ‖(-T).resolvent 1 x‖ ^ 2 ≤ 0 := by
      have hlow := hres_re_lower x zero_lt_one
      simp only [Complex.ofReal_one, one_mul] at hlow
      have hψ1_val : ψ 1 = (⟪x, (-T).resolvent 1 x⟫_ℂ).re := by
        dsimp only [ψ, g]
        rw [Real.one_rpow, one_smul, Complex.ofReal_one, hφ_apply]
      linarith
    have hR1_zero : (-T).resolvent 1 x = 0 :=
      norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg ((-T).resolvent 1 x)])
        (norm_nonneg _))
    have h1_mem : (1 : ℂ) ∈ (-T).resolventSet := by
      rw [← neg_neg (1 : ℂ), LinearPMap.mem_resolventSet_neg_iff]
      exact hleft (by simp)
    have hx_sub := LinearPMap.smul_sub_apply_resolvent h1_mem x
    have hdom0 :
        (⟨(-T).resolvent 1 x, LinearPMap.resolvent_mem_domain h1_mem x⟩ : (-T).domain) = 0 :=
      Subtype.ext hR1_zero
    rw [hdom0, LinearPMap.map_zero, hR1_zero, smul_zero, sub_zero] at hx_sub
    exact hx_sub.symm
  obtain ⟨hC₁_0, hC₁_res⟩ := h_eq_negJ C₁ hC₁_cl hC₁_acc hC₁_sq
  obtain ⟨hC₂_0, hC₂_res⟩ := h_eq_negJ C₂ hC₂_cl hC₂_acc hC₂_sq
  exact eq_of_resolvent_eq hC₁_0 hC₂_0 (hC₁_res.trans hC₂_res.symm)

end BalakrishnanSqrt

end Papers.arxiv_2504_21396
