module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gian Paolo Leonardi and Giacomo Vianello, "Stability of axial free-boundary hyperplanes in
circular cones", arXiv:2502.21205v3, https://arxiv.org/abs/2502.21205 (DOI:
https://doi.org/10.1007/s00526-025-03145-9). Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2502_21205.Jacobian

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# First and Second Lower-Right Variations of Area (`arXiv:2502.21205v3`)

Establishes the exact first and second lower-right variation formulas for the deformed surface
area `A[f](t)` and its `s = t²` reparametrization `𝒜[f](s) = A[f](√s)` along the
free-boundary-preserving flow `Φ[f]` inside the `(n + 1)`-dimensional circular cone `Ω_λ`
(`n = d + 1 ≥ 2`, `λ > 0`):

1. **Taylor-remainder convergence (`ℐ¹_s → 0`)**: proves the quadratic-square-root remainder bound
   `|(√(1 + s G) - (1 + s G / 2)) / s| ≤ (1 / 2) (√s · G)²` and uses dominated convergence on
   `coneSlice d lam ∩ sliceSupport (coneProfile lam) f` to eliminate `ℐ¹_s` as `s → 0⁺`.
2. **Fiberwise integration by parts and Beppo Levi (`ℐ²_s`)**: combines Rademacher's theorem,
   Fubini's theorem across the horizontal/axial splitting, the 1D fundamental theorem of calculus
   for Lipschitz functions, and Beppo Levi's monotone convergence theorem in `ℝ≥0∞` to pass to
   the `s → 0⁺` limit in `EReal`.
3. **Theorem 3.3 (`ArXiv_resub_14_09_25.tex:460–554`)**: proves the exact `EReal`
   second-variation formula for `lowerRightDeriv (squaredArea (coneProfile lam) f)`, unconditional
   vanishing `lowerRightDeriv (deformedArea (coneProfile lam) f) = 0` for all `n ≥ 2` (including
   `n = 2` with `f(0) ≠ 0`), the integrable formula for `∂_s⁺ 𝒜[f](0⁺)`, and the functional
   stability equivalence (`ArXiv_resub_14_09_25.tex:552`).
4. **Theorem 3.4 (`ArXiv_resub_14_09_25.tex:558–571`)**: proves universal instability for `n = 2`
   (`d = 1`): whenever `f ∈ C^{0,1}_c(closure Σ)` has `f(0) ≠ 0`, the boundary trace integral
   diverges to `+∞`, yielding `lowerRightDeriv (squaredArea (coneProfile lam) f) = ⊥ < 0` and
   `lowerRightSecondDeriv (deformedArea (coneProfile lam) f) < 0`, with an active `n = 2` witness.

## Main declarations

* `Papers.arxiv_2502_21205.squaredArea_sub_div_eq_integral_squaredJacobianSlope`:
  difference quotient `(𝒜[f](s) - 𝒜[f](0)) / s` as an integral over `Σ ∩ spt(f)`.
* `Papers.arxiv_2502_21205.tendsto_integral_squaredJacobianSlope_remainder`:
  vanishing limit `lim_{s → 0⁺} ℐ¹_s = 0`.
* `Papers.arxiv_2502_21205.setIntegral_axial_deriv_sqrt_eq_neg_lam_mul`:
  integration by parts along `x_n` reducing the axial derivative integral to a boundary kernel.
* `Papers.arxiv_2502_21205.tendsto_lintegral_coneBoundary_regularized_kernel`:
  Beppo Levi monotone limit of the regularized boundary kernel in `ℝ≥0∞`.
* `Papers.arxiv_2502_21205.tendsto_deformedArea_slope_cone_eq_zero`,
  `Papers.arxiv_2502_21205.lowerRightDeriv_deformedArea_cone_eq_zero`,
  `Papers.arxiv_2502_21205.lowerRightDeriv_squaredArea_cone_eq_ereal`,
  `Papers.arxiv_2502_21205.lowerRightDeriv_squaredArea_cone_eq_of_integrable`,
  `Papers.arxiv_2502_21205.lowerRightDeriv_deformedArea_cone_eq_zero_of_integrable`,
  `Papers.arxiv_2502_21205.lowerRightSecondDeriv_deformedArea_cone_eq_of_integrable`,
  `Papers.arxiv_2502_21205.lowerRightDeriv_squaredArea_cone_nonneg_iff`:
  unconditional first-variation vanishing and Theorem 3.3.
* `Papers.arxiv_2502_21205.lintegral_coneBoundary_sq_div_norm_eq_top_of_dim_one`,
  `Papers.arxiv_2502_21205.lowerRightDeriv_squaredArea_cone_eq_bot_of_dim_one`,
  `Papers.arxiv_2502_21205.lowerRightDeriv_squaredArea_cone_lt_zero_of_dim_one`,
  `Papers.arxiv_2502_21205.lowerRightSecondDeriv_deformedArea_cone_lt_zero_of_dim_one`,
  `Papers.arxiv_2502_21205.exists_coneSlice_dim_two_instability_witness`:
  Theorem 3.4 and active `n = 2` instability witness.

## Source correspondence

* `ArXiv_resub_14_09_25.tex`:
  * Section 3, Theorem 3.3 (`ArXiv_resub_14_09_25.tex:460–554`):
    `squaredArea_sub_div_eq_integral_squaredJacobianSlope`,
    `tendsto_integral_squaredJacobianSlope_remainder`,
    `setIntegral_axial_deriv_sqrt_eq_neg_lam_mul`,
    `tendsto_deformedArea_slope_cone_eq_zero`, `lowerRightDeriv_deformedArea_cone_eq_zero`,
    `lowerRightDeriv_squaredArea_cone_eq_ereal`,
    `lowerRightDeriv_squaredArea_cone_eq_of_integrable`,
    `lowerRightDeriv_deformedArea_cone_eq_zero_of_integrable`,
    `lowerRightSecondDeriv_deformedArea_cone_eq_of_integrable`,
    `lowerRightDeriv_squaredArea_cone_nonneg_iff` (all under `Papers.arxiv_2502_21205`).
  * Section 3.1, Theorem 3.4 (`ArXiv_resub_14_09_25.tex:558–571`):
    `lintegral_coneBoundary_sq_div_norm_eq_top_of_dim_one`,
    `lowerRightDeriv_squaredArea_cone_eq_bot_of_dim_one`,
    `lowerRightDeriv_squaredArea_cone_lt_zero_of_dim_one`,
    `lowerRightSecondDeriv_deformedArea_cone_lt_zero_of_dim_one`,
    `exists_coneSlice_dim_two_instability_witness` (all under `Papers.arxiv_2502_21205`).

## Formalization Notes

None.
-/

public section

open MeasureTheory Measure Set TopologicalSpace Filter Function
open scoped NNReal ENNReal Topology Gradient Interval

namespace Papers.arxiv_2502_21205

section Helpers

variable {d : ℕ}

private lemma measurableSet_coneSlice_inter_sliceSupport (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    MeasurableSet (coneSlice d lam ∩ sliceSupport (coneProfile lam) f) :=
  (isOpen_coneSlice d lam).measurableSet.inter (measurableSet_sliceSupport (coneProfile lam) f)

private lemma volume_coneSlice_inter_sliceSupport_lt_top (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    volume (coneSlice d lam ∩ sliceSupport (coneProfile lam) f) < ⊤ :=
  (measure_mono inter_subset_right).trans_lt (isCompact_sliceSupport hf_supp).measure_lt_top

private lemma ae_sliceHoriz_ne_zero (hd : 1 ≤ d) :
    ∀ᵐ x' : EuclideanSpace ℝ (Fin d), x' ≠ 0 := by
  have hm : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos hm
  rw [ae_iff]
  simp [measure_singleton (0 : EuclideanSpace ℝ (Fin d))]

private lemma mkSlice_coneBoundary_mem_closure (lam : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
    mkSlice x' (lam * ‖x'‖) ∈ closure (coneSlice d lam) := by
  rw [closure_coneSlice_eq]
  simp

private lemma setIntegral_coneSlice_eq_inter_sliceSupport {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hφ0 : ∀ x ∈ coneSlice d lam \ sliceSupport (coneProfile lam) f, φ x = 0) :
    ∫ x in coneSlice d lam ∩ sliceSupport (coneProfile lam) f, φ x =
      ∫ x in coneSlice d lam, φ x := by
  let S := coneSlice d lam ∩ sliceSupport (coneProfile lam) f
  rw [← integral_indicator (measurableSet_coneSlice_inter_sliceSupport lam f),
    ← integral_indicator (isOpen_coneSlice d lam).measurableSet]
  congr 1
  ext x
  by_cases hxS : x ∈ S
  · simp [S, indicator_of_mem hxS, indicator_of_mem hxS.1]
  · by_cases hx : x ∈ coneSlice d lam
    · have hx_notK : x ∉ sliceSupport (coneProfile lam) f := fun hxK ↦ hxS ⟨hx, hxK⟩
      simp [S, indicator_of_notMem hxS, indicator_of_mem hx, hφ0 x ⟨hx, hx_notK⟩]
    · simp [S, indicator_of_notMem hxS, indicator_of_notMem hx]

end Helpers

section RemainderLimit

variable {d : ℕ}

/-! ### 1. Difference quotient decomposition and vanishing of `ℐ¹_s` -/

private lemma integrableOn_squaredJacobianSlope_inter_sliceSupport (hd : 1 ≤ d) {lam : ℝ}
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IntegrableOn (fun x ↦ squaredJacobianSlope lam f x s)
      (coneSlice d lam ∩ sliceSupport (coneProfile lam) f) volume := by
  let S := coneSlice d lam ∩ sliceSupport (coneProfile lam) f
  have hS_fin : volume S < ⊤ := volume_coneSlice_inter_sliceSupport_lt_top lam hf_supp
  let C : ℝ := ((L : ℝ) ^ 2 + 2 * |lam| * (L : ℝ) + (3 * lam ^ 2 + 1) * (L : ℝ) ^ 2) / Real.sqrt s
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hae_diff : ∀ᵐ x ∂volume.restrict S, DifferentiableAt ℝ f x ∧ sliceHoriz x ≠ 0 :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_differentiableAt_and_sliceHoriz_ne_zero hd lam hf_lip)
  have hae_slice : ∀ᵐ x ∂volume.restrict S, x ∈ coneSlice d lam :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_restrict_mem (isOpen_coneSlice d lam).measurableSet)
  refine IntegrableOn.of_bound hS_fin
    (measurable_squaredJacobianSlope lam f s).aestronglyMeasurable C ?_
  filter_upwards [hae_slice, hae_diff] with x hx_slice ⟨hf_diff, hx'⟩
  rw [Real.norm_eq_abs, le_div_iff₀' hsqrt_pos, ← abs_of_pos hsqrt_pos, ← abs_mul]
  exact abs_sqrt_mul_squaredJacobianSlope_le hf_lip
    ((flowDiffSet_def lam f).symm ▸ Or.inl ⟨hx_slice, hx', hf_diff⟩) hs0 hs1

/-- Difference quotient `(𝒜[f](s) - 𝒜[f](0)) / s` expressed as an integral over
`coneSlice d lam ∩ sliceSupport (coneProfile lam) f`. -/
theorem squaredArea_sub_div_eq_integral_squaredJacobianSlope {lam : ℝ} (hlam : 0 < lam) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    {s : ℝ} (hs : 0 < s) :
    (squaredArea (coneProfile lam) f s - squaredArea (coneProfile lam) f 0) / s =
      ∫ x in coneSlice d lam ∩ sliceSupport (coneProfile lam) f,
        (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) - 1) / s := by
  let S := coneSlice d lam ∩ sliceSupport (coneProfile lam) f
  have hS_meas : MeasurableSet S := measurableSet_coneSlice_inter_sliceSupport lam f
  have hS_fin : volume S < ⊤ := volume_coneSlice_inter_sliceSupport_lt_top lam hf_supp
  have hω_lip : LipschitzWith ⟨lam, hlam.le⟩
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ coneProfile lam p.fst p.snd) :=
    (funext (coneProfileMap_def lam)) ▸ lipschitzWith_coneProfileMap (d := d) hlam.le
  rw [squaredArea_def, squaredArea_zero,
    deformedArea_eq_integral hω_lip hf_lip hf_supp (Real.sqrt s),
    deformedArea_zero, ← coneSlice_def]
  have hvol : volume.real S = ∫ _ in S, (1 : ℝ) := by simp
  have hint_jac :
      IntegrableOn (fun x ↦ flowJacobian (coneProfile lam) f x (Real.sqrt s)) S volume :=
    integrableOn_flowJacobian hω_lip hf_lip hf_supp (Real.sqrt s)
  have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦ (1 : ℝ)) S volume :=
    integrableOn_const hS_fin.ne
  rw [hvol, ← integral_sub hint_jac hint_one, ← integral_div]
  refine setIntegral_congr_fun hS_meas fun x _ ↦ ?_
  rw [(flowJacobian_sqrt_eq (lam := lam) (f := f) (x := x) hs.ne').2]

/-- Algebraic remainder inequality for `0 < s` and `0 ≤ 1 + s * g`:
`|(√(1 + s g) - (1 + s (g / 2))) / s| ≤ (1 / 2) * (√s · g)²`. -/
theorem abs_sqrt_one_add_sub_one_add_half_div_le {s g : ℝ} (hs : 0 < s) (hnonneg : 0 ≤ 1 + s * g) :
    |(Real.sqrt (1 + s * g) - (1 + s * (g / 2))) / s| ≤ (1 / 2 : ℝ) * (Real.sqrt s * g) ^ 2 := by
  let a := Real.sqrt (1 + s * g)
  let b := 1 + s * (g / 2)
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have hb_ge : (1 / 2 : ℝ) ≤ b := by dsimp [b]; linarith
  have hab_pos : 0 < a + b := by linarith
  have hdiff_sq : (a - b) * (a + b) = -((s * g) ^ 2 / 4) := by
    have ha2 : a ^ 2 = 1 + s * g := Real.sq_sqrt hnonneg
    dsimp [b]
    nlinarith
  have habs_diff : |a - b| ≤ (1 / 2 : ℝ) * (s * g) ^ 2 := by
    have heq : a - b = -((s * g) ^ 2 / 4) / (a + b) := eq_div_of_mul_eq hab_pos.ne' hdiff_sq
    rw [heq, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hab_pos,
      div_le_iff₀ hab_pos]
    nlinarith [sq_nonneg (s * g)]
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  calc |a - b|
      ≤ (1 / 2 : ℝ) * (s * g) ^ 2 := habs_diff
    _ = (1 / 2 : ℝ) * (Real.sqrt s * g) ^ 2 * s := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hs.le]; ring

/-- Vanishing of the Taylor remainder integral `ℐ¹_s` as `s → 0⁺`. -/
theorem tendsto_integral_squaredJacobianSlope_remainder (hd : 1 ≤ d) (lam : ℝ)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    Tendsto
      (fun s : ℝ ↦ ∫ x in coneSlice d lam ∩ sliceSupport (coneProfile lam) f,
        (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
          (1 + s * (squaredJacobianSlope lam f x s / 2))) / s)
      (𝓝[>] 0) (𝓝 0) := by
  let S := coneSlice d lam ∩ sliceSupport (coneProfile lam) f
  have hS_fin : volume S < ⊤ := volume_coneSlice_inter_sliceSupport_lt_top lam hf_supp
  let C0 : ℝ := (L : ℝ) ^ 2 + 2 * |lam| * (L : ℝ) + (3 * lam ^ 2 + 1) * (L : ℝ) ^ 2
  let bound : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun _ ↦ (1 / 2 : ℝ) * C0 ^ 2
  have hbound_int : Integrable bound (volume.restrict S) := integrableOn_const hS_fin.ne
  have hae_diff : ∀ᵐ x ∂volume.restrict S, DifferentiableAt ℝ f x ∧ sliceHoriz x ≠ 0 :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_differentiableAt_and_sliceHoriz_ne_zero hd lam hf_lip)
  have hae_slice : ∀ᵐ x ∂volume.restrict S, x ∈ coneSlice d lam :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_restrict_mem (isOpen_coneSlice d lam).measurableSet)
  have hae_lim : ∀ᵐ x ∂volume.restrict S,
      Tendsto (fun s ↦ Real.sqrt s * squaredJacobianSlope lam f x s) (𝓝[>] 0) (𝓝 0) :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_tendsto_sqrt_mul_squaredJacobianSlope hd lam hf_lip)
  have hmeas : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
        (1 + s * (squaredJacobianSlope lam f x s / 2))) / s) (volume.restrict S) :=
    Eventually.of_forall fun s ↦
      have hm := measurable_squaredJacobianSlope lam f s
      (by fun_prop : Measurable fun x ↦ (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
        (1 + s * (squaredJacobianSlope lam f x s / 2))) / s).aestronglyMeasurable
  have hnonneg_of : ∀ {s : ℝ} {x}, s ≠ 0 → 0 ≤ 1 + s * squaredJacobianSlope lam f x s :=
    fun {s x} hs ↦ by
      rw [← (flowJacobian_sqrt_eq (lam := lam) (f := f) (x := x) hs).1]; exact sq_nonneg _
  have hdom : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume.restrict S,
      ‖(Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
        (1 + s * (squaredJacobianSlope lam f x s / 2))) / s‖ ≤ bound x := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s ⟨hs0, hs1⟩
    filter_upwards [hae_slice, hae_diff] with x hx_slice ⟨hf_diff, hx'⟩
    have hsqrt_le : |Real.sqrt s * squaredJacobianSlope lam f x s| ≤ C0 :=
      abs_sqrt_mul_squaredJacobianSlope_le hf_lip
        ((flowDiffSet_def lam f).symm ▸ Or.inl ⟨hx_slice, hx', hf_diff⟩) hs0 hs1.le
    have hsq_le : (Real.sqrt s * squaredJacobianSlope lam f x s) ^ 2 ≤ C0 ^ 2 := by
      simpa [mul_pow, Real.sq_sqrt hs0.le] using
        (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ C0)).2 hsqrt_le
    rw [Real.norm_eq_abs]
    dsimp only [bound]
    exact (abs_sqrt_one_add_sub_one_add_half_div_le hs0 (hnonneg_of hs0.ne')).trans (by gcongr)
  have hpt : ∀ᵐ x ∂volume.restrict S, Tendsto (fun s ↦
      (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
        (1 + s * (squaredJacobianSlope lam f x s / 2))) / s) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hae_slice, hae_diff, hae_lim] with x _ _ hlim
    refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero_norm'
      (a := fun s : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt s * squaredJacobianSlope lam f x s) ^ 2) ?_
      (by simpa using tendsto_const_nhds.mul (hlim.pow 2))
    filter_upwards [self_mem_nhdsWithin] with s (hs0 : 0 < s)
    rw [norm_norm, Real.norm_eq_abs]
    exact abs_sqrt_one_add_sub_one_add_half_div_le hs0 (hnonneg_of hs0.ne')
  simpa using tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hpt

end RemainderLimit

section PrincipalPartAndBeppoLevi

variable {d : ℕ}

/-! ### 2. Decomposition of `ℐ²_s`, fiberwise integration by parts, and Beppo Levi -/

/-- On `coneSlice d lam`, `‖∇ f x‖²` vanishes outside `sliceSupport (coneProfile lam) f`, so its
integral over `coneSlice d lam ∩ sliceSupport (coneProfile lam) f` equals the full Dirichlet
energy on `coneSlice d lam`. -/
theorem setIntegral_norm_gradient_inter_sliceSupport_eq (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    ∫ x in coneSlice d lam ∩ sliceSupport (coneProfile lam) f, ‖∇ f x‖ ^ 2 =
      ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2 := by
  refine setIntegral_coneSlice_eq_inter_sliceSupport fun x hx ↦ ?_
  have hfd : fderiv ℝ f x = 0 :=
    fderiv_eq_zero_of_notMem_sliceSupport (continuous_coneProfile lam) hx
  have hgrad0 : ∇ f x = 0 := by
    ext j
    simp [gradient_apply_eq_partialDerivSlice, partialDerivSlice_def, hfd]
  simp [hgrad0]

/-- Dominated convergence limit `lim_{s → 0⁺} ∫_{Σ ∩ spt(f)} R[f](x, √s) / s dx = 0`. -/
theorem tendsto_integral_flowRemainder_sqrt_div (hd : 1 ≤ d) (lam : ℝ) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    Tendsto
      (fun s : ℝ ↦ ∫ x in coneSlice d lam ∩ sliceSupport (coneProfile lam) f,
        flowRemainder lam f x (Real.sqrt s) / s)
      (𝓝[>] 0) (𝓝 0) := by
  let S := coneSlice d lam ∩ sliceSupport (coneProfile lam) f
  have hS_fin : volume S < ⊤ := volume_coneSlice_inter_sliceSupport_lt_top lam hf_supp
  have hS_sub_clos : S ⊆ closure (coneSlice d lam) :=
    inter_subset_right.trans (sliceSupport_subset_closure (coneProfile lam) f)
  let C : ℝ := (3 * lam ^ 2 + 1) * (L : ℝ) ^ 2
  let bound : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun _ ↦ C
  have hbound_int : Integrable bound (volume.restrict S) := integrableOn_const hS_fin.ne
  have hmeas : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ flowRemainder lam f x (Real.sqrt s) / s)
        (volume.restrict S) := Eventually.of_forall fun s ↦ by
    simpa only [div_eq_mul_inv] using
      (aestronglyMeasurable_flowRemainder_restrict lam hf_lip hS_sub_clos (Real.sqrt s)).mul_const
        s⁻¹
  have hdom : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume.restrict S,
      ‖flowRemainder lam f x (Real.sqrt s) / s‖ ≤ bound x := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_restrict_mem (isOpen_coneSlice d lam).measurableSet)] with x hx_slice
    rw [Real.norm_eq_abs]
    exact abs_flowRemainder_sqrt_div_le lam hf_lip hx_slice hs.le
  have hpt : ∀ᵐ x ∂volume.restrict S,
      Tendsto (fun s ↦ flowRemainder lam f x (Real.sqrt s) / s) (𝓝[>] 0) (𝓝 0) :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_tendsto_flowRemainder_sqrt_div hd lam f)
  simpa using tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hpt

private lemma exists_compactlySupported_lipschitz_extension {lam : ℝ} {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    ∃ (ft : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (Lt : ℝ≥0) (R : ℝ),
      LipschitzWith Lt ft ∧
      EqOn ft f (closure (coneSlice d lam)) ∧
      ∀ x : EuclideanSpace ℝ (Fin (d + 1)), R ≤ ‖x‖ → ft x = 0 := by
  obtain ⟨R0, hR0⟩ := (isCompact_sliceSupport hf_supp).isBounded.subset_closedBall 0
  let R1 : ℝ := max 0 R0
  obtain ⟨f_ext, hf_ext_lip, hf_ext_eq⟩ := hf_lip.extend_real
  let χ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ max 0 (min 1 (R1 + 1 - ‖x‖))
  have hχ_lip : LipschitzWith 1 χ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [χ, Real.dist_eq, NNReal.coe_one, one_mul]
    have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      simpa using abs_max_sub_max_le_max 0 a 0 b
    have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 1 a <;> rcases le_total 1 b <;>
        simp only [min_eq_left, min_eq_right, *] <;>
        rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    calc |max 0 (min 1 (R1 + 1 - ‖x‖)) - max 0 (min 1 (R1 + 1 - ‖y‖))|
        ≤ |min 1 (R1 + 1 - ‖x‖) - min 1 (R1 + 1 - ‖y‖)| := hmax _ _
      _ ≤ |(R1 + 1 - ‖x‖) - (R1 + 1 - ‖y‖)| := hmin _ _
      _ = |‖x‖ - ‖y‖| := by
          rw [show (R1 + 1 - ‖x‖) - (R1 + 1 - ‖y‖) = -(‖x‖ - ‖y‖) by ring, abs_neg]
      _ ≤ dist x y := abs_norm_sub_norm_le x y
  have hχ_nn : ∀ x, 0 ≤ χ x := fun _ ↦ le_max_left 0 _
  have hχ_le1 : ∀ x, χ x ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left 1 _)
  have hχ_one : ∀ x, ‖x‖ ≤ R1 → χ x = 1 := fun x hx ↦ by
    simp [χ, min_eq_left (by linarith : 1 ≤ R1 + 1 - ‖x‖)]
  have hχ_zero : ∀ x, R1 + 1 ≤ ‖x‖ → χ x = 0 := fun x hx ↦ by
    simp [χ, max_eq_left ((min_le_right 1 _).trans (by linarith : R1 + 1 - ‖x‖ ≤ 0))]
  let ft : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ χ x * f_ext x
  let Mf : ℝ := |f_ext 0| + (L : ℝ) * (R1 + 1)
  have hf_bound : ∀ x, ‖x‖ ≤ R1 + 1 → |f_ext x| ≤ Mf := fun x hx ↦ by
    have hdist : |f_ext x - f_ext 0| ≤ (L : ℝ) * ‖x‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hf_ext_lip.dist_le_mul x 0
    have h1 := abs_add_le (f_ext 0) (f_ext x - f_ext 0)
    rw [add_sub_cancel] at h1
    have h2 : (L : ℝ) * ‖x‖ ≤ (L : ℝ) * (R1 + 1) := mul_le_mul_of_nonneg_left hx L.coe_nonneg
    dsimp [Mf]; linarith
  let Lt : ℝ≥0 := L + ⟨Mf, by positivity⟩
  have hft_lip : LipschitzWith Lt ft := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [ft, Real.dist_eq, Lt]
    wlog hx : ‖x‖ ≤ R1 + 1 generalizing x y
    · push Not at hx
      by_cases hy : ‖y‖ ≤ R1 + 1
      · simpa only [abs_sub_comm, dist_comm] using this y x hy
      · push Not at hy
        simp only [hχ_zero x hx.le, hχ_zero y hy.le, zero_mul, sub_self, abs_zero]
        exact mul_nonneg (by positivity) dist_nonneg
    have hdχ : |χ x - χ y| ≤ dist x y := by simpa [Real.dist_eq] using hχ_lip.dist_le_mul x y
    by_cases hy : ‖y‖ ≤ R1 + 1
    · have hdf : |f_ext x - f_ext y| ≤ (L : ℝ) * dist x y := by
        simpa [Real.dist_eq] using hf_ext_lip.dist_le_mul x y
      have h1 : |χ x * (f_ext x - f_ext y)| ≤ (L : ℝ) * dist x y := by
        rw [abs_mul, abs_of_nonneg (hχ_nn x)]
        exact (mul_le_mul (hχ_le1 x) hdf (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : |(χ x - χ y) * f_ext y| ≤ Mf * dist x y := by
        rw [abs_mul]
        exact (mul_le_mul hdχ (hf_bound y hy) (abs_nonneg _) dist_nonneg).trans_eq (mul_comm _ _)
      calc |χ x * f_ext x - χ y * f_ext y|
          = |χ x * (f_ext x - f_ext y) + (χ x - χ y) * f_ext y| := by ring_nf
        _ ≤ |χ x * (f_ext x - f_ext y)| + |(χ x - χ y) * f_ext y| := abs_add_le _ _
        _ ≤ ((L : ℝ) + Mf) * dist x y := by linarith
    · push Not at hy
      have hχx_le : χ x ≤ dist x y := by
        simpa [hχ_zero y hy.le, abs_of_nonneg (hχ_nn x)] using hdχ
      rw [hχ_zero y hy.le, zero_mul, sub_zero, abs_mul, abs_of_nonneg (hχ_nn x)]
      calc χ x * |f_ext x| ≤ dist x y * Mf :=
            mul_le_mul hχx_le (hf_bound x hx) (abs_nonneg _) dist_nonneg
        _ ≤ ((L : ℝ) + Mf) * dist x y := by nlinarith [L.coe_nonneg, dist_nonneg (x := x) (y := y)]
  refine ⟨ft, Lt, R1 + 1, hft_lip, fun x hx ↦ ?_, fun x hx ↦ by simp [ft, hχ_zero x hx]⟩
  by_cases hxK : x ∈ sliceSupport (coneProfile lam) f
  · have hx_norm : ‖x‖ ≤ R1 := by
      have hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R0 := hR0 hxK
      rw [Metric.mem_closedBall, dist_zero_right] at hxB
      exact hxB.trans (le_max_right 0 R0)
    simp [ft, hχ_one x hx_norm, hf_ext_eq hx]
  · have hfx0 : f x = 0 := eq_zero_of_notMem_sliceSupport hx hxK
    have hfext0 : f_ext x = 0 := (hf_ext_eq hx).symm.trans hfx0
    simp [ft, hfext0, hfx0]

private noncomputable def prodToSliceMeasurableEquiv (d : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
  (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin d))).trans
    (sliceToNormalProd d).toHomeomorph.toMeasurableEquiv.symm

private lemma measurePreserving_prodToSlice (d : ℕ) :
    MeasurePreserving (prodToSliceMeasurableEquiv d) (volume.prod volume) volume :=
  (sliceToNormalProd d).symm.measurePreserving.comp
    (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin d)))

private lemma hasDerivAt_mkSlice_right (x' : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ mkSlice x' t) (EuclideanSpace.single (Fin.last d) 1) y := by
  have hlin : (fun t : ℝ ↦ mkSlice x' t) =
      fun t : ℝ ↦ mkSlice x' 0 + t • EuclideanSpace.single (Fin.last d) 1 := by
    ext t j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.castSucc_ne_last]
  rw [hlin]
  simpa using ((hasDerivAt_id y).smul_const (EuclideanSpace.single (Fin.last d) (1 : ℝ))).const_add
    (mkSlice x' 0)

private lemma fiber_integral_axial_deriv_sqrt {ft : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {Lt : ℝ≥0} (hft_lip : LipschitzWith Lt ft) {R : ℝ}
    (hft_vanish : ∀ x, R ≤ ‖x‖ → ft x = 0)
    {lam s : ℝ} (hs : 0 < s) {x' : EuclideanSpace ℝ (Fin d)} (hx' : x' ≠ 0)
    (hae_diff : ∀ᵐ y : ℝ, DifferentiableAt ℝ ft (mkSlice x' y)) :
    ∫ y : ℝ,
      (coneSlice d lam).indicator
        (fun x ↦ lam * ft x * partialDerivSlice ft (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * ft x ^ 2))
        (mkSlice x' y) =
    -lam *
      (ft (mkSlice x' (lam * ‖x'‖)) ^ 2 /
        (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * ft (mkSlice x' (lam * ‖x'‖)) ^ 2))) := by
  let a : ℝ := lam * ‖x'‖
  let b : ℝ := max a R
  have hab : a ≤ b := le_max_left a R
  have hx'_norm_pos : 0 < ‖x'‖ := norm_pos_iff.2 hx'
  have hvanish_y : ∀ y : ℝ, R ≤ y → ft (mkSlice x' y) = 0 := fun y hy ↦ by
    refine hft_vanish (mkSlice x' y) (hy.trans ?_)
    have h1 : |mkSlice x' y (Fin.last d)| ≤ ‖mkSlice x' y‖ :=
      PiLp.norm_apply_le (mkSlice x' y) (Fin.last d)
    rw [mkSlice_last] at h1
    exact (le_abs_self y).trans h1
  let φ : ℝ → ℝ := fun y ↦
    lam * ft (mkSlice x' y) * partialDerivSlice ft (Fin.last d) (mkSlice x' y) /
      Real.sqrt (‖x'‖ ^ 2 + s * ft (mkSlice x' y) ^ 2)
  have hind_eq : (fun y : ℝ ↦
      (coneSlice d lam).indicator
        (fun x ↦ lam * ft x * partialDerivSlice ft (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * ft x ^ 2))
        (mkSlice x' y)) = (Ioc a b).indicator φ := by
    ext y
    by_cases hya : a < y
    · have hmem : mkSlice x' y ∈ coneSlice d lam := by simpa [mem_coneSlice_iff, a] using hya
      by_cases hyb : y ≤ b
      · have hyIoc : y ∈ Ioc a b := ⟨hya, hyb⟩
        simp [indicator_of_mem hmem, indicator_of_mem hyIoc, φ]
      · push Not at hyb
        have hyIoc : y ∉ Ioc a b := fun h ↦ not_le_of_gt hyb h.2
        simp [indicator_of_mem hmem, indicator_of_notMem hyIoc,
          hvanish_y y ((le_max_right a R).trans hyb.le)]
    · have hnotmem : mkSlice x' y ∉ coneSlice d lam := by simpa [mem_coneSlice_iff, a] using hya
      simp [indicator_of_notMem hnotmem, indicator_of_notMem (fun h : y ∈ Ioc a b ↦ hya h.1)]
  have hint_red : ∫ y : ℝ,
      (coneSlice d lam).indicator
        (fun x ↦ lam * ft x * partialDerivSlice ft (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * ft x ^ 2))
        (mkSlice x' y) = ∫ y in a..b, φ y := by
    rw [hind_eq, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]
  let h : ℝ → ℝ := fun y ↦ Real.sqrt (‖x'‖ ^ 2 + s * ft (mkSlice x' y) ^ 2)
  have hmk_lip : LipschitzWith 1 (fun y : ℝ ↦ mkSlice x' y) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
    have hsub :
        mkSlice x' y₁ - mkSlice x' y₂ = (y₁ - y₂) • EuclideanSpace.single (Fin.last d) 1 := by
      ext j
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simp [Fin.castSucc_ne_last]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    simp
  have h_lip : LipschitzWith (⟨Real.sqrt s, Real.sqrt_nonneg s⟩ * Lt) h := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    simp only [h, Real.dist_eq]
    let u₁ := Real.sqrt s * ft (mkSlice x' y₁)
    let u₂ := Real.sqrt s * ft (mkSlice x' y₂)
    have hsq1 : Real.sqrt (‖x'‖ ^ 2 + s * ft (mkSlice x' y₁) ^ 2) =
        Real.sqrt (‖x'‖ ^ 2 + u₁ ^ 2) := by dsimp [u₁]; rw [mul_pow, Real.sq_sqrt hs.le]
    have hsq2 : Real.sqrt (‖x'‖ ^ 2 + s * ft (mkSlice x' y₂) ^ 2) =
        Real.sqrt (‖x'‖ ^ 2 + u₂ ^ 2) := by dsimp [u₂]; rw [mul_pow, Real.sq_sqrt hs.le]
    rw [hsq1, hsq2]
    have h1d : |Real.sqrt (‖x'‖ ^ 2 + u₁ ^ 2) - Real.sqrt (‖x'‖ ^ 2 + u₂ ^ 2)| ≤ |u₁ - u₂| := by
      let r₁ := Real.sqrt (‖x'‖ ^ 2 + u₁ ^ 2)
      let r₂ := Real.sqrt (‖x'‖ ^ 2 + u₂ ^ 2)
      have hr : 0 < r₁ + r₂ := by positivity
      have hsq : (r₁ - r₂) * (r₁ + r₂) = (u₁ - u₂) * (u₁ + u₂) := by
        have h1 : r₁ ^ 2 = ‖x'‖ ^ 2 + u₁ ^ 2 := Real.sq_sqrt (by positivity)
        have h2 : r₂ ^ 2 = ‖x'‖ ^ 2 + u₂ ^ 2 := Real.sq_sqrt (by positivity)
        calc (r₁ - r₂) * (r₁ + r₂) = r₁ ^ 2 - r₂ ^ 2 := by ring
          _ = (u₁ - u₂) * (u₁ + u₂) := by rw [h1, h2]; ring
      have hsum : |u₁ + u₂| ≤ r₁ + r₂ := by
        have hb₁ : |u₁| ≤ r₁ := by
          rw [← Real.sqrt_sq_eq_abs u₁]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x'‖])
        have hb₂ : |u₂| ≤ r₂ := by
          rw [← Real.sqrt_sq_eq_abs u₂]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x'‖])
        exact (abs_add_le u₁ u₂).trans (add_le_add hb₁ hb₂)
      rw [eq_div_of_mul_eq hr.ne' hsq, abs_div, abs_mul, abs_of_pos hr, div_le_iff₀ hr]
      exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    have hu_diff : |u₁ - u₂| ≤ Real.sqrt s * ((Lt : ℝ) * dist y₁ y₂) := by
      dsimp [u₁, u₂]
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg s)
      simpa [Real.dist_eq, mul_one] using (hft_lip.comp hmk_lip).dist_le_mul y₁ y₂
    calc |Real.sqrt (‖x'‖ ^ 2 + u₁ ^ 2) - Real.sqrt (‖x'‖ ^ 2 + u₂ ^ 2)|
        ≤ |u₁ - u₂| := h1d
      _ ≤ Real.sqrt s * ((Lt : ℝ) * dist y₁ y₂) := hu_diff
      _ = Real.sqrt s * (Lt : ℝ) * dist y₁ y₂ := by ring
  have hftc : ∫ y in a..b, deriv h y = h b - h a :=
    (h_lip.lipschitzOnWith.absolutelyContinuousOnInterval).integral_deriv_eq_sub
  have hae_deriv : ∀ᵐ y : ℝ, φ y = (lam / s) * deriv h y := by
    filter_upwards [hae_diff] with y hy_diff
    have hcomp : HasDerivAt (fun t : ℝ ↦ ft (mkSlice x' t))
        (partialDerivSlice ft (Fin.last d) (mkSlice x' y)) y := by
      have hc : HasDerivAt (ft ∘ fun t : ℝ ↦ mkSlice x' t)
          (fderiv ℝ ft (mkSlice x' y) (EuclideanSpace.single (Fin.last d) 1)) y :=
        hy_diff.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_mkSlice_right x' y)
      simpa [Function.comp_def, partialDerivSlice_def] using hc
    have hinner : HasDerivAt (fun t : ℝ ↦ ‖x'‖ ^ 2 + s * ft (mkSlice x' t) ^ 2)
        (s * (2 * ft (mkSlice x' y) * partialDerivSlice ft (Fin.last d) (mkSlice x' y))) y := by
      simpa [mul_pow] using
        HasDerivAt.const_add (‖x'‖ ^ 2) (HasDerivAt.const_mul s (HasDerivAt.pow hcomp 2))
    have hpos : ‖x'‖ ^ 2 + s * ft (mkSlice x' y) ^ 2 ≠ 0 :=
      (by positivity : 0 < ‖x'‖ ^ 2 + s * ft (mkSlice x' y) ^ 2).ne'
    have hh_deriv : HasDerivAt h
        ((s * (2 * ft (mkSlice x' y) * partialDerivSlice ft (Fin.last d) (mkSlice x' y))) /
          (2 * Real.sqrt (‖x'‖ ^ 2 + s * ft (mkSlice x' y) ^ 2))) y :=
      HasDerivAt.sqrt hinner hpos
    rw [hh_deriv.deriv]
    dsimp [φ]
    field_simp [hs.ne']
  have hint_congr : ∫ y in a..b, φ y = (lam / s) * (h b - h a) := by
    rw [intervalIntegral.integral_congr_ae (hae_deriv.mono fun _ hy _ ↦ hy),
      intervalIntegral.integral_const_mul, hftc]
  have hb_val : h b = ‖x'‖ := by
    simp [h, hvanish_y b (le_max_right a R), Real.sqrt_sq hx'_norm_pos.le]
  let g0 : ℝ := ft (mkSlice x' (lam * ‖x'‖)) ^ 2
  have hdenom_pos : 0 < ‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * g0) := by positivity
  have hrat : (lam / s) * (‖x'‖ - Real.sqrt (‖x'‖ ^ 2 + s * g0)) =
      -lam * (g0 / (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * g0))) := by
    have hsq : (‖x'‖ - Real.sqrt (‖x'‖ ^ 2 + s * g0)) *
        (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * g0)) = -(s * g0) := by
      have hr2 : Real.sqrt (‖x'‖ ^ 2 + s * g0) ^ 2 = ‖x'‖ ^ 2 + s * g0 :=
        Real.sq_sqrt (by positivity)
      nlinarith
    rw [eq_div_of_mul_eq hdenom_pos.ne' hsq]
    field_simp [hs.ne']
  rw [hint_red, hint_congr, hb_val]
  exact hrat

/-- Integration by parts along the axial direction `x_n` (`1 ≤ d`, `0 < lam`, `0 < s`),
reducing `∫_{Σ ∩ spt(f)} λ f ∂_n f / √(‖x'‖² + s f²) dx` to `-λ` times the regularized boundary
trace integral over `EuclideanSpace ℝ (Fin d)`. -/
theorem setIntegral_axial_deriv_sqrt_eq_neg_lam_mul (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    {s : ℝ} (hs : 0 < s) :
    ∫ x in coneSlice d lam ∩ sliceSupport (coneProfile lam) f,
      lam * f x * partialDerivSlice f (Fin.last d) x /
        Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2) =
    -lam * ∫ x' : EuclideanSpace ℝ (Fin d),
      f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
        (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * f (mkSlice x' (lam * ‖x'‖)) ^ 2)) := by
  obtain ⟨ft, Lt, R, hft_lip, hft_eq, hft_vanish⟩ :=
    exists_compactlySupported_lipschitz_extension hf_lip hf_supp
  let Ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    (coneSlice d lam).indicator fun x ↦
      lam * ft x * partialDerivSlice ft (Fin.last d) x /
        Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * ft x ^ 2)
  have hS_eq_slice :
      ∫ x in coneSlice d lam ∩ sliceSupport (coneProfile lam) f,
        lam * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2) =
      ∫ x in coneSlice d lam, lam * f x * partialDerivSlice f (Fin.last d) x /
        Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2) :=
    setIntegral_coneSlice_eq_inter_sliceSupport fun x hx ↦ by
      simp [eq_zero_of_notMem_sliceSupport (subset_closure hx.1) hx.2]
  have hslice_eq_Ψ :
      ∫ x in coneSlice d lam, lam * f x * partialDerivSlice f (Fin.last d) x /
        Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2) = ∫ x, Ψ x := by
    rw [← integral_indicator (isOpen_coneSlice d lam).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ coneSlice d lam
    · have hev : ft =ᶠ[𝓝 x] f := by
        filter_upwards [(isOpen_coneSlice d lam).mem_nhds hx] with y hy
        exact hft_eq (subset_closure hy)
      have hpd : partialDerivSlice ft (Fin.last d) x = partialDerivSlice f (Fin.last d) x := by
        rw [partialDerivSlice_def, partialDerivSlice_def, hev.fderiv_eq]
      simp [Ψ, indicator_of_mem hx, hft_eq (subset_closure hx), hpd]
    · simp [Ψ, indicator_of_notMem hx]
  have hΨ_meas : Measurable Ψ := by
    refine Measurable.indicator ?_ (isOpen_coneSlice d lam).measurableSet
    have hft_m : Measurable ft := hft_lip.continuous.measurable
    have hpd_m : Measurable (partialDerivSlice ft (Fin.last d)) :=
      measurable_partialDerivSlice ft (Fin.last d)
    have hhor_m : Measurable (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖sliceHoriz x‖) :=
      continuous_sliceHoriz.norm.measurable
    fun_prop
  have hΨ_int : Integrable Ψ volume := by
    let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R
    let C : ℝ := |lam| * (Lt : ℝ) / Real.sqrt s
    have hB_int : Integrable (B.indicator fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦ C) volume :=
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    refine hB_int.mono hΨ_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hC_nn : 0 ≤ C := by positivity
    rw [Real.norm_eq_abs, norm_indicator_eq_indicator_norm, Real.norm_of_nonneg hC_nn]
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      dsimp [Ψ]
      by_cases hx_slice : x ∈ coneSlice d lam
      · rw [indicator_of_mem hx_slice]
        by_cases hftx : ft x = 0
        · simp [hftx, hC_nn]
        · have hdenom_pos : 0 < Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * ft x ^ 2) :=
            Real.sqrt_pos.2 (by positivity)
          have hft_le : |ft x| ≤ Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * ft x ^ 2) / Real.sqrt s := by
            rw [le_div_iff₀ (Real.sqrt_pos.2 hs), ← abs_of_pos (Real.sqrt_pos.2 hs), ← abs_mul]
            have hsq_le : (Real.sqrt s * |ft x|) ^ 2 ≤
                Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * ft x ^ 2) ^ 2 := by
              rw [mul_pow, sq_abs, Real.sq_sqrt hs.le, Real.sq_sqrt (by positivity)]
              linarith [sq_nonneg ‖sliceHoriz x‖]
            have h1 : Real.sqrt s * |ft x| ≤
                Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * ft x ^ 2) := by
              simpa [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt s * |ft x|),
                abs_of_nonneg (Real.sqrt_nonneg _)] using
                (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1 hsq_le
            rw [abs_mul, abs_of_pos (Real.sqrt_pos.2 hs), mul_comm]
            exact h1
          have hpd_le : |partialDerivSlice ft (Fin.last d) x| ≤ Lt :=
            abs_partialDerivSlice_le_of_lipschitzOnWith Filter.univ_mem hft_lip.lipschitzOnWith
              (Fin.last d)
          rw [abs_div, abs_of_pos hdenom_pos, abs_mul, abs_mul, div_le_iff₀ hdenom_pos]
          calc |lam| * |ft x| * |partialDerivSlice ft (Fin.last d) x|
              ≤ |lam| * (Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * ft x ^ 2) / Real.sqrt s) *
                  (Lt : ℝ) := by gcongr
            _ = C * Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * ft x ^ 2) := by dsimp [C]; ring
      · simp [indicator_of_notMem hx_slice, hC_nn]
    · rw [indicator_of_notMem hxB]
      have hge : R ≤ ‖x‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxB
        exact hxB.le
      dsimp [Ψ]
      by_cases hx_slice : x ∈ coneSlice d lam
      · simp [indicator_of_mem hx_slice, hft_vanish x hge]
      · simp [indicator_of_notMem hx_slice]
  let e := prodToSliceMeasurableEquiv d
  have he_eq : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), e p = mkSlice p.2 p.1 :=
    fun p ↦ by simp [e, prodToSliceMeasurableEquiv]
  have hmp : MeasurePreserving e (volume.prod volume) volume := measurePreserving_prodToSlice d
  have hprod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Ψ (mkSlice p.2 p.1))
      (volume.prod volume) := by
    simpa only [Function.comp_def, he_eq] using
      (hmp.integrable_comp_emb e.measurableEmbedding).2 hΨ_int
  have hfub : ∫ x, Ψ x =
      ∫ x' : EuclideanSpace ℝ (Fin d), ∫ y : ℝ, Ψ (mkSlice x' y) := by
    rw [← hmp.integral_comp' Ψ]
    simpa only [he_eq] using integral_prod_symm (fun p ↦ Ψ (e p))
      ((hmp.integrable_comp_emb e.measurableEmbedding).2 hΨ_int)
  have hae_ft_diff : ∀ᵐ x : EuclideanSpace ℝ (Fin (d + 1)), DifferentiableAt ℝ ft x :=
    hft_lip.ae_differentiableAt
  have hae_prod_diff : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin d) ∂volume.prod volume,
      DifferentiableAt ℝ ft (mkSlice p.2 p.1) := by
    simpa only [he_eq] using hmp.quasiMeasurePreserving.ae hae_ft_diff
  have hae_fiber_diff : ∀ᵐ x' : EuclideanSpace ℝ (Fin d),
      ∀ᵐ y : ℝ, DifferentiableAt ℝ ft (mkSlice x' y) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_prod_diff)
  have hint_x'_eq : ∫ x' : EuclideanSpace ℝ (Fin d), ∫ y : ℝ, Ψ (mkSlice x' y) =
      -lam * ∫ x' : EuclideanSpace ℝ (Fin d),
        f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
          (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * f (mkSlice x' (lam * ‖x'‖)) ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_sliceHoriz_ne_zero hd, hae_fiber_diff] with x' hx' hfib
    rw [fiber_integral_axial_deriv_sqrt hft_lip hft_vanish hs hx' hfib,
      hft_eq (mkSlice_coneBoundary_mem_closure lam x')]
  rw [hS_eq_slice, hslice_eq_Ψ, hfub, hint_x'_eq]

private lemma antitone_lintegral_coneBoundary_regularized_kernel
    (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    AntitoneOn
      (fun s : ℝ ↦ ∫⁻ x' : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
          (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * f (mkSlice x' (lam * ‖x'‖)) ^ 2))))
      (Ioi 0) := by
  intro s₁ (hs₁ : 0 < s₁) s₂ (hs₂ : 0 < s₂) hs12
  refine lintegral_mono fun x' ↦ ENNReal.ofReal_le_ofReal ?_
  let g := f (mkSlice x' (lam * ‖x'‖)) ^ 2
  by_cases hg0 : g = 0
  · simp [g, hg0]
  · have hg_pos : 0 < g := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hg0)
    have hden1_pos : 0 < ‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s₁ * g) := by positivity
    have hden_le : ‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s₁ * g) ≤
        ‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s₂ * g) := by gcongr
    exact div_le_div_of_nonneg_left hg_pos.le hden1_pos hden_le

/-- Beppo Levi monotone limit in `ℝ≥0∞` as `s → 0⁺` for the regularized boundary trace kernel
`x' ↦ ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
(‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * f (mkSlice x' (lam * ‖x'‖)) ^ 2)))`. -/
theorem tendsto_lintegral_coneBoundary_regularized_kernel (hd : 1 ≤ d) (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_cont : ContinuousOn f (closure (coneSlice d lam))) :
    Tendsto
      (fun s : ℝ ↦ ∫⁻ x' : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
          (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * f (mkSlice x' (lam * ‖x'‖)) ^ 2))))
      (𝓝[>] 0)
      (𝓝 (∫⁻ x' : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / (2 * ‖x'‖)))) := by
  let I : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ x' : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
      (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * f (mkSlice x' (lam * ‖x'‖)) ^ 2)))
  let L_lim : ℝ≥0∞ := ∫⁻ x' : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / (2 * ‖x'‖))
  let sSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hsSeq_pos : ∀ k : ℕ, 0 < sSeq k := fun k ↦ by dsimp [sSeq]; positivity
  have hsSeq_anti : Antitone sSeq := fun a b hab ↦ by
    dsimp [sSeq]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hcomp_cont : Continuous (fun x' : EuclideanSpace ℝ (Fin d) ↦ f (mkSlice x' (lam * ‖x'‖))) :=
    hf_cont.domRestrict.comp
      (Continuous.subtype_mk (continuous_mkSlice.comp (continuous_id.prodMk (by fun_prop)))
        (mkSlice_coneBoundary_mem_closure lam))
  let u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun k x' ↦
    ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
      (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + sSeq k * f (mkSlice x' (lam * ‖x'‖)) ^ 2)))
  have hu_mono : Monotone u := fun a b hab x' ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    let g := f (mkSlice x' (lam * ‖x'‖)) ^ 2
    by_cases hg0 : g = 0
    · simp [g, hg0]
    · have hg_pos : 0 < g := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hg0)
      have hden_pos : 0 < ‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + sSeq b * g) := by positivity
      have hden_le : ‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + sSeq b * g) ≤
          ‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + sSeq a * g) := by
        have := hsSeq_anti hab
        gcongr
      exact div_le_div_of_nonneg_left hg_pos.le hden_pos hden_le
  have hae_iSup : ∀ᵐ x' : EuclideanSpace ℝ (Fin d), (⨆ k : ℕ, u k x') =
      ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / (2 * ‖x'‖)) := by
    filter_upwards [ae_sliceHoriz_ne_zero hd] with x' hx'
    have hx'_pos : 0 < ‖x'‖ := norm_pos_iff.2 hx'
    have hden0 : ‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + (0 : ℝ) * f (mkSlice x' (lam * ‖x'‖)) ^ 2) ≠ 0 := by
      linarith [Real.sqrt_nonneg (‖x'‖ ^ 2 + (0 : ℝ) * f (mkSlice x' (lam * ‖x'‖)) ^ 2)]
    have hs_tendsto : Tendsto sSeq atTop (𝓝 0) := by
      simpa [sSeq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hcont : ContinuousAt (fun t : ℝ ↦
        ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
          (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + t * f (mkSlice x' (lam * ‖x'‖)) ^ 2)))) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp (by fun_prop (disch := assumption))
    have htend0 : Tendsto (fun t : ℝ ↦
        ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
          (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + t * f (mkSlice x' (lam * ‖x'‖)) ^ 2)))) (𝓝 0)
        (𝓝 (ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / (2 * ‖x'‖)))) := by
      convert hcont.tendsto using 3; simp [Real.sqrt_sq hx'_pos.le]; ring
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun a b hab ↦ hu_mono hab x')
      (htend0.comp hs_tendsto)
  have hseq_lim : Tendsto (fun k : ℕ ↦ I (sSeq k)) atTop (𝓝 L_lim) := by
    have hu_meas : ∀ k : ℕ, Measurable (u k) := fun k ↦
      ENNReal.measurable_ofReal.comp
        ((hcomp_cont.measurable.pow_const 2).div
          (continuous_norm.measurable.add
            (Real.continuous_sqrt.measurable.comp
              ((continuous_norm.measurable.pow_const 2).add
                (measurable_const.mul (hcomp_cont.measurable.pow_const 2))))))
    have h1 := lintegral_iSup' (f := u) (fun k ↦ (hu_meas k).aemeasurable)
      (ae_of_all volume fun x' a b hab ↦ hu_mono hab x')
    rw [lintegral_congr_ae hae_iSup] at h1; change L_lim = ⨆ k, I (sSeq k) at h1
    rw [h1]; exact tendsto_atTop_iSup fun a b hab ↦ lintegral_mono (hu_mono hab)
  have hI_le_L : ∀ s : ℝ, 0 < s → I s ≤ L_lim := fun s hs ↦ by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_sliceHoriz_ne_zero hd] with x' hx'
    refine ENNReal.ofReal_le_ofReal ?_
    have hx'_pos : 0 < ‖x'‖ := norm_pos_iff.2 hx'
    let g := f (mkSlice x' (lam * ‖x'‖)) ^ 2
    by_cases hg0 : g = 0
    · simp [g, hg0]
    · have hg_pos : 0 < g := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hg0)
      have hden_le : 2 * ‖x'‖ ≤ ‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * g) := by
        have : ‖x'‖ ≤ Real.sqrt (‖x'‖ ^ 2 + s * g) := by
          nth_rw 1 [← Real.sqrt_sq hx'_pos.le]
          exact Real.sqrt_le_sqrt (by linarith [mul_pos hs hg_pos])
        linarith
      exact div_le_div_of_nonneg_left hg_pos.le (by positivity) hden_le
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (tendsto_order.1 hseq_lim).1 a ha |>.exists
    filter_upwards [Ioo_mem_nhdsGT (hsSeq_pos k)] with s ⟨hs0, hsk⟩
    exact hk.trans_le (antitone_lintegral_coneBoundary_regularized_kernel lam f hs0 (hsSeq_pos k)
      hsk.le)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact (hI_le_L s hs).trans_lt hb

private lemma hasCompactSupport_coneBoundary_trace {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    HasCompactSupport (fun x' : EuclideanSpace ℝ (Fin d) ↦ |f (mkSlice x' (lam * ‖x'‖))|) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_sliceSupport hf_supp).image continuous_sliceHoriz) fun x' hx' ↦ ?_
  rw [Function.mem_support] at hx'
  have hfx_ne : f (mkSlice x' (lam * ‖x'‖)) ≠ 0 := fun h0 ↦ hx' (by simp [h0])
  have hx_supp : mkSlice x' (lam * ‖x'‖) ∈ sliceSupport (coneProfile lam) f := by
    by_contra hnot
    exact hfx_ne (eq_zero_of_notMem_sliceSupport (mkSlice_coneBoundary_mem_closure lam x') hnot)
  exact ⟨mkSlice x' (lam * ‖x'‖), hx_supp, sliceHoriz_mkSlice _ _⟩

private lemma coneBoundary_regularized_mul_le (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) {t : ℝ} (ht : 0 < t)
    (x' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ t * (f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
        (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + t ^ 2 * f (mkSlice x' (lam * ‖x'‖)) ^ 2))) ∧
      t * (f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
          (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + t ^ 2 * f (mkSlice x' (lam * ‖x'‖)) ^ 2))) ≤
        |f (mkSlice x' (lam * ‖x'‖))| := by
  refine ⟨mul_nonneg ht.le (div_nonneg (sq_nonneg _) (by positivity)), ?_⟩
  by_cases hfx : f (mkSlice x' (lam * ‖x'‖)) = 0
  · simp [hfx]
  · have habs_pos : 0 < |f (mkSlice x' (lam * ‖x'‖))| := abs_pos.2 hfx
    have hden_ge : t * |f (mkSlice x' (lam * ‖x'‖))| ≤
        ‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + t ^ 2 * f (mkSlice x' (lam * ‖x'‖)) ^ 2) := by
      have hsq_le : (t * |f (mkSlice x' (lam * ‖x'‖))|) ^ 2 ≤
          Real.sqrt (‖x'‖ ^ 2 + t ^ 2 * f (mkSlice x' (lam * ‖x'‖)) ^ 2) ^ 2 := by
        rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]; linarith [sq_nonneg ‖x'‖]
      have h1 : t * |f (mkSlice x' (lam * ‖x'‖))| ≤
          Real.sqrt (‖x'‖ ^ 2 + t ^ 2 * f (mkSlice x' (lam * ‖x'‖)) ^ 2) := by
        simpa [abs_of_nonneg (mul_nonneg ht.le (abs_nonneg _)),
          abs_of_nonneg (Real.sqrt_nonneg _)] using
          (sq_le_sq₀ (mul_nonneg ht.le (abs_nonneg _)) (Real.sqrt_nonneg _)).1 hsq_le
      linarith [norm_nonneg x']
    calc t * (f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
            (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + t ^ 2 * f (mkSlice x' (lam * ‖x'‖)) ^ 2)))
        ≤ t * (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / (t * |f (mkSlice x' (lam * ‖x'‖))|)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos ht habs_pos) hden_ge) ht.le
      _ = |f (mkSlice x' (lam * ‖x'‖))| := by
          rw [← sq_abs]; field_simp [ht.ne', habs_pos.ne']

private lemma integrable_coneBoundary_regularized_kernel {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_cont : ContinuousOn f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    {s : ℝ} (hs : 0 < s) :
    Integrable
      (fun x' : EuclideanSpace ℝ (Fin d) ↦
        f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
          (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * f (mkSlice x' (lam * ‖x'‖)) ^ 2)))
      volume := by
  have hcomp_cont : Continuous (fun x' : EuclideanSpace ℝ (Fin d) ↦ f (mkSlice x' (lam * ‖x'‖))) :=
    hf_cont.domRestrict.comp
      (Continuous.subtype_mk (continuous_mkSlice.comp (continuous_id.prodMk (by fun_prop)))
        (mkSlice_coneBoundary_mem_closure lam))
  have hg_meas : Measurable (fun x' : EuclideanSpace ℝ (Fin d) ↦
      f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
        (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * f (mkSlice x' (lam * ‖x'‖)) ^ 2))) :=
    (hcomp_cont.measurable.pow_const 2).div
      (continuous_norm.measurable.add (Real.continuous_sqrt.measurable.comp
        ((continuous_norm.measurable.pow_const 2).add
          (measurable_const.mul (hcomp_cont.measurable.pow_const 2)))))
  have hdom_int : Integrable (fun x' : EuclideanSpace ℝ (Fin d) ↦
      |f (mkSlice x' (lam * ‖x'‖))| / Real.sqrt s) volume :=
    (hcomp_cont.abs.div_const (Real.sqrt s)).integrable_of_hasCompactSupport
      ((hasCompactSupport_coneBoundary_trace hf_supp).comp_left (g := fun y ↦ y / Real.sqrt s)
        (zero_div _))
  refine hdom_int.mono hg_meas.aestronglyMeasurable (Eventually.of_forall fun x' ↦ ?_)
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  obtain ⟨h0, hle⟩ := coneBoundary_regularized_mul_le lam f hsqrt x'
  rw [Real.sq_sqrt hs.le] at h0 hle
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)),
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) hsqrt.le)]
  exact (le_div_iff₀' hsqrt).2 hle

end PrincipalPartAndBeppoLevi

section SecondVariationTheorem

variable {d : ℕ}

/-! ### 3. Theorem 3.3 -/

private lemma squaredArea_slope_eq_decomp (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (squaredArea (coneProfile lam) f s - squaredArea (coneProfile lam) f 0) / s =
      (∫ x in coneSlice d lam ∩ sliceSupport (coneProfile lam) f,
          (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
            (1 + s * (squaredJacobianSlope lam f x s / 2))) / s) +
        (1 / 2 : ℝ) * (∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ x in coneSlice d lam ∩ sliceSupport (coneProfile lam) f,
          flowRemainder lam f x (Real.sqrt s) / s) -
      lam * ∫ x' : EuclideanSpace ℝ (Fin d),
        f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
          (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * f (mkSlice x' (lam * ‖x'‖)) ^ 2)) := by
  let S := coneSlice d lam ∩ sliceSupport (coneProfile lam) f
  have hS_meas : MeasurableSet S := measurableSet_coneSlice_inter_sliceSupport lam f
  have hS_fin : volume S < ⊤ := volume_coneSlice_inter_sliceSupport_lt_top lam hf_supp
  have hω_lip : LipschitzWith ⟨lam, hlam.le⟩
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ coneProfile lam p.fst p.snd) :=
    (funext (coneProfileMap_def lam)) ▸ lipschitzWith_coneProfileMap (d := d) hlam.le
  have hint_jac := integrableOn_flowJacobian hω_lip hf_lip hf_supp (Real.sqrt s)
  have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦ (1 : ℝ)) S volume :=
    integrableOn_const hS_fin.ne
  have hint_G := integrableOn_squaredJacobianSlope_inter_sliceSupport hd hf_lip hf_supp hs0 hs1
  have hint_rem1 : IntegrableOn
      (fun x ↦ (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
        (1 + s * (squaredJacobianSlope lam f x s / 2))) / s) S volume := by
    have heq : (fun x ↦ (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
        (1 + s * (squaredJacobianSlope lam f x s / 2))) / s) =
        fun x ↦ (flowJacobian (coneProfile lam) f x (Real.sqrt s) - 1) / s -
          squaredJacobianSlope lam f x s / 2 := by
      ext x; rw [(flowJacobian_sqrt_eq (lam := lam) (f := f) (x := x) hs0.ne').2]
      field_simp [hs0.ne']; ring
    rw [heq]; exact ((hint_jac.sub hint_one).div_const s).sub (hint_G.div_const 2)
  have hsplit1 : (squaredArea (coneProfile lam) f s - squaredArea (coneProfile lam) f 0) / s =
      (∫ x in S, (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
        (1 + s * (squaredJacobianSlope lam f x s / 2))) / s) +
      (1 / 2 : ℝ) * ∫ x in S, squaredJacobianSlope lam f x s := by
    rw [squaredArea_sub_div_eq_integral_squaredJacobianSlope hlam hf_lip hf_supp hs0]
    have hadd : (fun x ↦ (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) - 1) / s) =
        fun x ↦ (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
          (1 + s * (squaredJacobianSlope lam f x s / 2))) / s +
          (1 / 2 : ℝ) * squaredJacobianSlope lam f x s := by
      ext x; field_simp [hs0.ne']; ring
    rw [hadd, integral_add hint_rem1 (hint_G.const_mul (1 / 2)), integral_const_mul]
  have hae_slice : ∀ᵐ x ∂volume.restrict S, x ∈ coneSlice d lam :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_restrict_mem (isOpen_coneSlice d lam).measurableSet)
  have hint_grad : IntegrableOn (fun x ↦ ‖∇ f x‖ ^ 2) S volume := by
    refine IntegrableOn.of_bound hS_fin
      ((measurable_gradient_slice f).norm.pow_const 2).aestronglyMeasurable ((L : ℝ) ^ 2) ?_
    filter_upwards [hae_slice] with x hx_slice
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) L.coe_nonneg).2 (norm_gradient_le_of_lipschitzOnWith
      (Filter.mem_of_superset ((isOpen_coneSlice d lam).mem_nhds hx_slice) subset_closure) hf_lip)
  have hint_rem2 : IntegrableOn (fun x ↦ flowRemainder lam f x (Real.sqrt s) / s) S volume := by
    refine IntegrableOn.of_bound hS_fin
      (by simpa only [div_eq_mul_inv] using
        (aestronglyMeasurable_flowRemainder_restrict lam hf_lip
          (inter_subset_right.trans (sliceSupport_subset_closure (coneProfile lam) f))
          (Real.sqrt s)).mul_const s⁻¹) ((3 * lam ^ 2 + 1) * (L : ℝ) ^ 2) ?_
    filter_upwards [hae_slice] with x hx_slice
    rw [Real.norm_eq_abs]; exact abs_flowRemainder_sqrt_div_le lam hf_lip hx_slice hs0.le
  have hae_G : (fun x ↦ squaredJacobianSlope lam f x s) =ᶠ[ae (volume.restrict S)]
      fun x ↦ ‖∇ f x‖ ^ 2 +
        (2 * lam * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2)) +
        flowRemainder lam f x (Real.sqrt s) / s := by
    filter_upwards [hae_slice, ae_restrict_of_ae_restrict_of_subset inter_subset_left
        (ae_differentiableAt_and_sliceHoriz_ne_zero hd lam hf_lip)] with x hx_slice ⟨hf_diff, hx'⟩
    exact squaredJacobianSlope_eq_of_mem_flowDiffSet
      ((flowDiffSet_def lam f).symm ▸ Or.inl ⟨hx_slice, hx', hf_diff⟩) hs0
  have hint_ax : IntegrableOn (fun x ↦ 2 * lam * f x * partialDerivSlice f (Fin.last d) x /
      Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2)) S volume := by
    have heq_ae : (fun x ↦ 2 * lam * f x * partialDerivSlice f (Fin.last d) x /
        Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2)) =ᶠ[ae (volume.restrict S)]
        fun x ↦ squaredJacobianSlope lam f x s - ‖∇ f x‖ ^ 2 -
          flowRemainder lam f x (Real.sqrt s) / s :=
      hae_G.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; ring
    exact ((hint_G.sub hint_grad).sub hint_rem2).congr_fun_ae heq_ae.symm
  have hsplit2 : ∫ x in S, squaredJacobianSlope lam f x s =
      (∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2) +
      (2 * ∫ x in S, lam * f x * partialDerivSlice f (Fin.last d) x /
        Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2)) +
      ∫ x in S, flowRemainder lam f x (Real.sqrt s) / s := by
    have hint_12 : IntegrableOn (fun x ↦ ‖∇ f x‖ ^ 2 +
        2 * lam * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2)) S volume := hint_grad.add hint_ax
    rw [integral_congr_ae hae_G, integral_add hint_12 hint_rem2,
      integral_add hint_grad hint_ax, setIntegral_norm_gradient_inter_sliceSupport_eq lam f]
    rw [← integral_const_mul]; congr 2; exact setIntegral_congr_fun hS_meas fun x _ ↦ by ring
  rw [hsplit1, hsplit2, setIntegral_axial_deriv_sqrt_eq_neg_lam_mul hd hlam hf_lip hf_supp hs0]
  ring

/-- Exact `s → 0⁺` convergence in `EReal` of the `s = t²` difference quotient
`(𝒜[f](s) - 𝒜[f](0)) / s` for `1 ≤ d` (`n = d + 1 ≥ 2`), `0 < lam`, and any compactly
supported Lipschitz deformation `f` on `closure (coneSlice d lam)`. -/
theorem tendsto_squaredArea_slope_ereal (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    Tendsto
      (fun s : ℝ ↦
        (((squaredArea (coneProfile lam) f s - squaredArea (coneProfile lam) f 0) / s : ℝ) :
          EReal))
      (𝓝[>] 0)
      (𝓝 ((((1 / 2 : ℝ) * ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2 : ℝ) : EReal) -
        (((lam / 2 : ℝ) : EReal) *
          (∫⁻ x' : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖)).toEReal))) := by
  let S := coneSlice d lam ∩ sliceSupport (coneProfile lam) f
  let I : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ x' : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
      (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * f (mkSlice x' (lam * ‖x'‖)) ^ 2)))
  let L_lim : ℝ≥0∞ := ∫⁻ x' : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / (2 * ‖x'‖))
  let J_lim : ℝ≥0∞ := ∫⁻ x' : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖)
  have hcomp_cont : Continuous (fun x' : EuclideanSpace ℝ (Fin d) ↦ f (mkSlice x' (lam * ‖x'‖))) :=
    hf_lip.continuousOn.domRestrict.comp
      (Continuous.subtype_mk (continuous_mkSlice.comp (continuous_id.prodMk (by fun_prop)))
        (mkSlice_coneBoundary_mem_closure lam))
  let cGrad : ℝ := (1 / 2 : ℝ) * ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2
  have hslope_eq : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (((squaredArea (coneProfile lam) f s - squaredArea (coneProfile lam) f 0) / s : ℝ) : EReal) =
      (((∫ x in S, (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
          (1 + s * (squaredJacobianSlope lam f x s / 2))) / s) +
        cGrad +
        (1 / 2 : ℝ) * ∫ x in S, flowRemainder lam f x (Real.sqrt s) / s : ℝ) : EReal) -
      ((lam : EReal) * (I s).toEReal) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s ⟨hs0, hs1⟩
    have hI_int := integrable_coneBoundary_regularized_kernel hf_lip.continuousOn hf_supp hs0
    have hI_eq : ∫ x' : EuclideanSpace ℝ (Fin d),
        f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
          (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + s * f (mkSlice x' (lam * ‖x'‖)) ^ 2)) = (I s).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (by positivity))
        hI_int.aestronglyMeasurable
    have hI_ne_top : I s ≠ ⊤ := by
      have hof := ofReal_integral_eq_lintegral_ofReal hI_int
        (Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (by positivity))
      dsimp [I]; rw [← hof]; exact ENNReal.ofReal_ne_top
    rw [squaredArea_slope_eq_decomp hd hlam hf_lip hf_supp hs0 hs1.le, hI_eq,
      EReal.coe_sub, EReal.coe_mul, EReal.coe_ennreal_toReal hI_ne_top]
  have hfin_ereal : Tendsto (fun s : ℝ ↦
        (((∫ x in S, (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
            (1 + s * (squaredJacobianSlope lam f x s / 2))) / s) +
          cGrad + (1 / 2 : ℝ) * ∫ x in S, flowRemainder lam f x (Real.sqrt s) / s : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (cGrad : EReal)) := EReal.tendsto_coe.2 <| by
    have h1 := tendsto_integral_squaredJacobianSlope_remainder hd lam hf_lip hf_supp
    have h3 : Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x in S, flowRemainder lam f x (Real.sqrt s) / s)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using
        tendsto_const_nhds.mul (tendsto_integral_flowRemainder_sqrt_div hd lam hf_lip hf_supp)
    simpa [cGrad] using (h1.add tendsto_const_nhds).add h3
  have hneg : Tendsto (fun s : ℝ ↦ -((lam : EReal) * (I s).toEReal))
      (𝓝[>] 0) (𝓝 (-((lam : EReal) * L_lim.toEReal))) :=
    (Continuous.neg continuous_id).tendsto _ |>.comp <| EReal.Tendsto.const_mul
      ((continuous_coe_ennreal_ereal.tendsto L_lim).comp
        (tendsto_lintegral_coneBoundary_regularized_kernel hd lam hf_lip.continuousOn))
      (Or.inl (EReal.coe_ne_bot lam)) (Or.inl (EReal.coe_ne_top lam))
  have hsub_ereal : Tendsto (fun s : ℝ ↦
        (((∫ x in S, (Real.sqrt (1 + s * squaredJacobianSlope lam f x s) -
            (1 + s * (squaredJacobianSlope lam f x s / 2))) / s) +
          cGrad + (1 / 2 : ℝ) * ∫ x in S, flowRemainder lam f x (Real.sqrt s) / s : ℝ) : EReal) -
        ((lam : EReal) * (I s).toEReal))
      (𝓝[>] 0) (𝓝 ((cGrad : EReal) - ((lam : EReal) * L_lim.toEReal))) := by
    simp only [sub_eq_add_neg]
    exact (EReal.continuousAt_add (Or.inl (EReal.coe_ne_top cGrad))
      (Or.inl (EReal.coe_ne_bot cGrad))).tendsto.comp (hfin_ereal.prodMk_nhds hneg)
  have hJ_meas : Measurable (fun x' : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖)) :=
    ENNReal.measurable_ofReal.comp
      ((hcomp_cont.measurable.pow_const 2).div continuous_norm.measurable)
  have hL_eq : L_lim = ENNReal.ofReal (1 / 2 : ℝ) * J_lim := by
    dsimp [L_lim, J_lim]; rw [← lintegral_const_mul _ hJ_meas]
    refine lintegral_congr fun x' ↦ ?_
    rw [show f (mkSlice x' (lam * ‖x'‖)) ^ 2 / (2 * ‖x'‖) =
        (1 / 2 : ℝ) * (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖) by ring,
      ENNReal.ofReal_mul (by positivity)]
  have hlim_eq : (cGrad : EReal) - ((lam : EReal) * L_lim.toEReal) =
      (((1 / 2 : ℝ) * ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2 : ℝ) : EReal) -
        (((lam / 2 : ℝ) : EReal) * J_lim.toEReal) := by
    have hhalf : (ENNReal.ofReal (1 / 2 : ℝ)).toEReal = ((1 / 2 : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    rw [hL_eq, EReal.coe_ennreal_mul, hhalf, ← mul_assoc, ← EReal.coe_mul,
      show lam * (1 / 2 : ℝ) = lam / 2 by ring]
  rw [← hlim_eq]
  exact hsub_ereal.congr' (hslope_eq.mono fun s hs ↦ hs.symm)

/-- Unconditional convergence of the first-variation difference quotient
`(A[f](t) - A[f](0)) / t → 0` as `t → 0⁺` for all `1 ≤ d` (`n = d + 1 ≥ 2`), `0 < lam`, and
every compactly supported Lipschitz deformation `f` on `closure (coneSlice d lam)` (including
`n = 2` with `f 0 ≠ 0`). -/
theorem tendsto_deformedArea_slope_cone_eq_zero (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    Tendsto
      (fun t : ℝ ↦ (deformedArea (coneProfile lam) f t - deformedArea (coneProfile lam) f 0) / t)
      (𝓝[>] 0) (𝓝 0) := by
  let S := coneSlice d lam ∩ sliceSupport (coneProfile lam) f
  let cGrad : ℝ := (1 / 2 : ℝ) * ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x' ↦
    t * (f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
      (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + t ^ 2 * f (mkSlice x' (lam * ‖x'‖)) ^ 2)))
  have hcomp_cont : Continuous (fun x' : EuclideanSpace ℝ (Fin d) ↦ f (mkSlice x' (lam * ‖x'‖))) :=
    hf_lip.continuousOn.domRestrict.comp
      (Continuous.subtype_mk (continuous_mkSlice.comp (continuous_id.prodMk (by fun_prop)))
        (mkSlice_coneBoundary_mem_closure lam))
  have hslope_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (deformedArea (coneProfile lam) f t - deformedArea (coneProfile lam) f 0) / t =
        t * ((∫ x in S, (Real.sqrt (1 + t ^ 2 * squaredJacobianSlope lam f x (t ^ 2)) -
            (1 + t ^ 2 * (squaredJacobianSlope lam f x (t ^ 2) / 2))) / t ^ 2) +
          cGrad +
          (1 / 2 : ℝ) * ∫ x in S, flowRemainder lam f x t / t ^ 2) -
        lam * ∫ x' : EuclideanSpace ℝ (Fin d), F t x' := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
    have hsq0 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have hsq1 : t ^ 2 ≤ 1 := by nlinarith
    have hdeform_sq :
        squaredArea (coneProfile lam) f (t ^ 2) = deformedArea (coneProfile lam) f t := by
      rw [squaredArea_def, Real.sqrt_sq ht0.le]
    have hmul_div : (deformedArea (coneProfile lam) f t - deformedArea (coneProfile lam) f 0) / t =
        t * ((squaredArea (coneProfile lam) f (t ^ 2) -
          squaredArea (coneProfile lam) f 0) / t ^ 2) := by
      rw [hdeform_sq, squaredArea_zero]; field_simp [ht0.ne']
    have hF_int : ∫ x' : EuclideanSpace ℝ (Fin d), F t x' = t * ∫ x' : EuclideanSpace ℝ (Fin d),
        f (mkSlice x' (lam * ‖x'‖)) ^ 2 /
          (‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + t ^ 2 * f (mkSlice x' (lam * ‖x'‖)) ^ 2)) :=
      integral_const_mul t _
    rw [hmul_div, squaredArea_slope_eq_decomp hd hlam hf_lip hf_supp hsq0 hsq1,
      Real.sqrt_sq ht0.le]
    dsimp [S, cGrad]; rw [hF_int]; ring
  have hsq_tendsto : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨(by simpa using (continuous_pow 2).tendsto (0 : ℝ) :
          Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ sq_pos_of_pos ht⟩
  have hbulk : Tendsto (fun t : ℝ ↦
      t * ((∫ x in S, (Real.sqrt (1 + t ^ 2 * squaredJacobianSlope lam f x (t ^ 2)) -
          (1 + t ^ 2 * (squaredJacobianSlope lam f x (t ^ 2) / 2))) / t ^ 2) +
        cGrad +
        (1 / 2 : ℝ) * ∫ x in S, flowRemainder lam f x t / t ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_integral_squaredJacobianSlope_remainder hd lam hf_lip hf_supp).comp
      hsq_tendsto
    have h3 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * ∫ x in S, flowRemainder lam f x t / t ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have ht3 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        (tendsto_integral_flowRemainder_sqrt_div hd lam hf_lip hf_supp)).comp hsq_tendsto
      have hcongr : (fun t : ℝ ↦ (1 / 2 : ℝ) * ∫ x in S, flowRemainder lam f x t / t ^ 2) =ᶠ[𝓝[>] 0]
          fun t : ℝ ↦
            (1 / 2 : ℝ) * ∫ x in S, flowRemainder lam f x (Real.sqrt (t ^ 2)) / t ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [Real.sqrt_sq ht.le]
      simpa using ht3.congr' hcongr.symm
    have hsum := (h1.add (tendsto_const_nhds (x := cGrad))).add h3
    simpa [cGrad] using (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)).tendsto.mul hsum
  have hF_meas : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦
      (measurable_const.mul ((hcomp_cont.measurable.pow_const 2).div
        (continuous_norm.measurable.add (Real.continuous_sqrt.measurable.comp
          ((continuous_norm.measurable.pow_const 2).add
            (measurable_const.mul (hcomp_cont.measurable.pow_const 2))))))).aestronglyMeasurable
  have hF_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ᵐ x' ∂volume, ‖F t x'‖ ≤ |f (mkSlice x' (lam * ‖x'‖))| := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    filter_upwards with x'
    obtain ⟨h0, hle⟩ := coneBoundary_regularized_mul_le lam f ht x'
    rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have hbound_int : Integrable (fun x' : EuclideanSpace ℝ (Fin d) ↦
      |f (mkSlice x' (lam * ‖x'‖))|) volume :=
    hcomp_cont.abs.integrable_of_hasCompactSupport (hasCompactSupport_coneBoundary_trace hf_supp)
  have hF_lim : ∀ᵐ x' ∂volume, Tendsto (fun t ↦ F t x') (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_sliceHoriz_ne_zero hd] with x' hx'
    have hx'_pos : 0 < ‖x'‖ := norm_pos_iff.2 hx'
    have hden0 :
        ‖x'‖ + Real.sqrt (‖x'‖ ^ 2 + (0 : ℝ) ^ 2 * f (mkSlice x' (lam * ‖x'‖)) ^ 2) ≠ 0 := by
      positivity
    have hcont : ContinuousAt (fun t : ℝ ↦ F t x') 0 := by
      dsimp [F]; fun_prop (disch := assumption)
    simpa [F] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hbd_lim : Tendsto (fun t : ℝ ↦ lam * ∫ x' : EuclideanSpace ℝ (Fin d), F t x')
      (𝓝[>] 0) (𝓝 0) := by
    have hint_lim := tendsto_integral_filter_of_dominated_convergence
      (fun x' ↦ |f (mkSlice x' (lam * ‖x'‖))|) hF_meas hF_bound hbound_int hF_lim
    simpa using tendsto_const_nhds.mul hint_lim
  simpa using (hbulk.sub hbd_lim).congr' (hslope_eq.mono fun t ht ↦ ht.symm)

/-- **Unconditional vanishing of the first lower-right variation `∂_t⁺ A[f](0⁺) = 0`.**
For every `1 ≤ d` (`n = d + 1 ≥ 2`), `0 < lam`, and every compactly supported Lipschitz
deformation `f` on `closure (coneSlice d lam)` (including `n = 2` with `f 0 ≠ 0`),
`lowerRightDeriv (deformedArea (coneProfile lam) f) = 0`. -/
theorem lowerRightDeriv_deformedArea_cone_eq_zero (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    lowerRightDeriv (deformedArea (coneProfile lam) f) = 0 := by
  rw [lowerRightDeriv_def]
  exact (EReal.tendsto_coe.2
    (tendsto_deformedArea_slope_cone_eq_zero hd hlam hf_lip hf_supp)).liminf_eq

/-- **Lower-right second variation formula (Theorem 3.3, `ArXiv_resub_14_09_25.tex:462–468`,
general `EReal` form).**
For `1 ≤ d` (`n = d + 1 ≥ 2`), `0 < lam`, and every compactly supported Lipschitz deformation `f`
on `closure (coneSlice d lam)`, `lowerRightDeriv (squaredArea (coneProfile lam) f)` equals the
`EReal` difference of the Dirichlet energy and boundary trace integrals. -/
theorem lowerRightDeriv_squaredArea_cone_eq_ereal (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    lowerRightDeriv (squaredArea (coneProfile lam) f) =
      (((1 / 2 : ℝ) * ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2 : ℝ) : EReal) -
        (((lam / 2 : ℝ) : EReal) *
          (∫⁻ x' : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖)).toEReal) := by
  rw [lowerRightDeriv_def]
  exact (tendsto_squaredArea_slope_ereal hd hlam hf_lip hf_supp).liminf_eq

/-- **Lower-right second variation formula.**
Whenever the boundary trace quotient `x' ↦ f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖` is integrable
on `EuclideanSpace ℝ (Fin d)` (which holds unconditionally for `2 ≤ d`, and for `d = 1` when
`f 0 = 0`),
`∂_s⁺ 𝒜[f](0⁺) = (1 / 2) * (∫_Σ ‖∇ f x‖² dx - lam * ∫_{ℝ^d} f(x', lam ‖x'‖)² / ‖x'‖ dx')`. -/
theorem lowerRightDeriv_squaredArea_cone_eq_of_integrable (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    (hint : Integrable
      (fun x' : EuclideanSpace ℝ (Fin d) ↦ f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖) volume) :
    lowerRightDeriv (squaredArea (coneProfile lam) f) =
      (((1 / 2 : ℝ) *
        ((∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2) -
          lam * ∫ x' : EuclideanSpace ℝ (Fin d),
            f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖) : ℝ) : EReal) := by
  rw [lowerRightDeriv_squaredArea_cone_eq_ereal hd hlam hf_lip hf_supp]
  have hnonneg : ∀ x' : EuclideanSpace ℝ (Fin d), 0 ≤ f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ :=
    fun _ ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)
  have hof := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)
  have hint_nn : 0 ≤ ∫ x', f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ := integral_nonneg hnonneg
  rw [← hof, EReal.coe_ennreal_ofReal, max_eq_left hint_nn, ← EReal.coe_mul, ← EReal.coe_sub]
  congr 1; ring

/-- Backwards-compatible specialization of `lowerRightDeriv_deformedArea_cone_eq_zero` assuming
boundary-trace integrability (`1 ≤ d`, `0 < lam`). -/
theorem lowerRightDeriv_deformedArea_cone_eq_zero_of_integrable (hd : 1 ≤ d) {lam : ℝ}
    (hlam : 0 < lam) {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    (_ : Integrable
      (fun x' : EuclideanSpace ℝ (Fin d) ↦ f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖) volume) :
    lowerRightDeriv (deformedArea (coneProfile lam) f) = 0 :=
  lowerRightDeriv_deformedArea_cone_eq_zero hd hlam hf_lip hf_supp

/-- Explicit lower-right second variation `∂_t^{2,+} A[f](0⁺) = 2 ∂_s⁺ 𝒜[f](0⁺)` whenever the
boundary trace quotient is integrable (`1 ≤ d`, `0 < lam`). -/
theorem lowerRightSecondDeriv_deformedArea_cone_eq_of_integrable (hd : 1 ≤ d) {lam : ℝ}
    (hlam : 0 < lam) {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    (hint : Integrable
      (fun x' : EuclideanSpace ℝ (Fin d) ↦ f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖) volume) :
    lowerRightSecondDeriv (deformedArea (coneProfile lam) f) =
      (((∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2) -
        lam * ∫ x' : EuclideanSpace ℝ (Fin d),
          f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ : ℝ) : EReal) := by
  rw [lowerRightSecondDeriv_deformedArea_eq_two_mul_lowerRightDeriv_squaredArea,
    lowerRightDeriv_squaredArea_cone_eq_of_integrable hd hlam hf_lip hf_supp hint,
    show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul]
  congr 1; ring

/-- Equivalence between nonnegativity of the second variation
`0 ≤ ∂_s⁺ 𝒜[f](0⁺)` and the boundary-trace gradient inequality
`lam * ∫_{ℝ^d} f(x', lam ‖x'‖)² / ‖x'‖ dx' ≤ ∫_Σ ‖∇ f x‖² dx` when the boundary trace quotient
is integrable. -/
theorem lowerRightDeriv_squaredArea_cone_nonneg_iff (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    (hint : Integrable
      (fun x' : EuclideanSpace ℝ (Fin d) ↦ f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖) volume) :
    (0 : EReal) ≤ lowerRightDeriv (squaredArea (coneProfile lam) f) ↔
      lam * ∫ x' : EuclideanSpace ℝ (Fin d), f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ ≤
        ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2 := by
  rw [lowerRightDeriv_squaredArea_cone_eq_of_integrable hd hlam hf_lip hf_supp hint,
    show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith

end SecondVariationTheorem

section DimensionTwoInstability

/-! ### 4. Theorem 3.4: universal instability when `dim Σ = 2` (`d = 1`) -/

private lemma lintegral_one_div_Ioo_eq_top {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ t : ℝ in Ioo 0 δ, ENNReal.ofReal (1 / t) = ⊤ := by
  rw [eq_top_iff]; refine le_of_forall_lt fun r hr ↦ ?_
  let I : ℕ → Set ℝ := fun k ↦ Ioc (δ / 2 ^ (k + 2)) (δ / 2 ^ (k + 1))
  have hI_sub : ∀ k : ℕ, I k ⊆ Ioo 0 δ := fun k t ⟨ht1, ht2⟩ ↦
    ⟨lt_trans (by positivity) ht1, lt_of_le_of_lt ht2
      (div_lt_self hδ (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero k)))⟩
  have hI_disj : Pairwise (Disjoint on I) := by
    intro a b hab
    wlog hlt : a < b generalizing a b
    · exact (this hab.symm (by omega)).symm
    rw [Function.onFun, disjoint_left]; intro t hta htb
    have hpow : (2 : ℝ) ^ (a + 2) ≤ 2 ^ (b + 1) := by
      exact_mod_cast Nat.pow_le_pow_right two_pos (by omega)
    exact not_lt_of_ge (htb.2.trans (div_le_div_of_nonneg_left hδ.le (by positivity) hpow)) hta.1
  have hterm_ge :
      ∀ k : ℕ, ENNReal.ofReal (1 / 2) ≤ ∫⁻ t : ℝ in I k, ENNReal.ofReal (1 / t) := fun k ↦ by
    have hvol : volume (I k) = ENNReal.ofReal (δ / 2 ^ (k + 2)) := by
      rw [Real.volume_Ioc]; congr 1; ring
    calc ENNReal.ofReal (1 / 2 : ℝ)
        = ENNReal.ofReal (2 ^ (k + 1) / δ) * volume (I k) := by
            rw [hvol, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hδ.ne']; ring
      _ = ∫⁻ _ : ℝ in I k, ENNReal.ofReal (2 ^ (k + 1) / δ) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ t : ℝ in I k, ENNReal.ofReal (1 / t) := setLIntegral_mono' measurableSet_Ioc fun t ht ↦
            ENNReal.ofReal_le_ofReal <| (div_le_div_iff₀ (by positivity) (hI_sub k ht).1).2
              (by linarith [(le_div_iff₀ (by positivity)).1 ht.2])
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * r.toReal)
  calc r < ENNReal.ofReal ((N : ℝ) * (1 / 2)) :=
        (ENNReal.lt_ofReal_iff_toReal_lt hr.ne).2 (by linarith)
    _ = ∑ _ ∈ Finset.range N, ENNReal.ofReal (1 / 2) := by
        rw [← nsmul_eq_mul, ENNReal.ofReal_nsmul, Finset.sum_const, Finset.card_range]
    _ ≤ ∑ k ∈ Finset.range N, ∫⁻ t : ℝ in I k, ENNReal.ofReal (1 / t) :=
        Finset.sum_le_sum fun k _ ↦ hterm_ge k
    _ = ∫⁻ t : ℝ in ⋃ k ∈ Finset.range N, I k, ENNReal.ofReal (1 / t) :=
        (lintegral_biUnion_finset (fun _ _ _ _ hab ↦ hI_disj hab)
          (fun _ _ ↦ measurableSet_Ioc) _).symm
    _ ≤ ∫⁻ t : ℝ in Ioo 0 δ, ENNReal.ofReal (1 / t) :=
        lintegral_mono_set (iUnion₂_subset fun k _ ↦ hI_sub k)

/-- In slice dimension `n = 2` (`d = 1`), if `f` is continuous on `closure (coneSlice 1 lam)` and
`f 0 ≠ 0`, then the weighted boundary trace integral
`∫⁻ x' : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖)`
diverges to `⊤`. -/
theorem lintegral_coneBoundary_sq_div_norm_eq_top_of_dim_one {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cont : ContinuousOn f (closure (coneSlice 1 lam)))
    (hf0 : f 0 ≠ 0) :
    ∫⁻ x' : EuclideanSpace ℝ (Fin 1),
      ENNReal.ofReal (f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖) = ⊤ := by
  have hcomp_cont :
      Continuous (fun x' : EuclideanSpace ℝ (Fin 1) ↦ f (mkSlice x' (lam * ‖x'‖)) ^ 2) :=
    (hf_cont.domRestrict.comp
      (Continuous.subtype_mk (continuous_mkSlice.comp (continuous_id.prodMk (by fun_prop)))
        (mkSlice_coneBoundary_mem_closure lam))).pow 2
  let c : ℝ := f 0 ^ 2 / 2
  have hc_pos : 0 < c := by have := sq_pos_of_ne_zero hf0; dsimp [c]; linarith
  have hc_lt : c < (fun x' : EuclideanSpace ℝ (Fin 1) ↦ f (mkSlice x' (lam * ‖x'‖)) ^ 2) 0 := by
    have h0 : mkSlice (0 : EuclideanSpace ℝ (Fin 1)) (lam * ‖(0 : EuclideanSpace ℝ (Fin 1))‖) =
        0 := by ext j; fin_cases j <;> simp
    dsimp only; rw [h0]; dsimp [c]; nlinarith [sq_pos_of_ne_zero hf0]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.mem_nhds_iff.1 (hcomp_cont.continuousAt.eventually (Ioi_mem_nhds hc_lt))
  let e1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hmp : MeasurePreserving e1 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
      (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hnorm_e1 : ∀ t : ℝ, ‖e1 t‖ = |t| := fun t ↦ by
    have hsq : ‖e1 t‖ ^ 2 = |t| ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e1, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (abs_nonneg t)]
  rw [← hmp.lintegral_comp_emb e1.measurableEmbedding]
  have hge_Ioo : ∫⁻ t : ℝ in Ioo 0 δ, ENNReal.ofReal c * ENNReal.ofReal (1 / t) ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (f (mkSlice (e1 t) (lam * ‖e1 t‖)) ^ 2 / ‖e1 t‖) := by
    refine (setLIntegral_mono' measurableSet_Ioo fun t ⟨ht0, htd⟩ ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    have hnorm_t : ‖e1 t‖ = t := by rw [hnorm_e1 t, abs_of_pos ht0]
    have hc_le : c ≤ f (mkSlice (e1 t) (lam * ‖e1 t‖)) ^ 2 :=
      (hδ_ball (by rw [Metric.mem_ball, dist_zero_right, hnorm_t]; exact htd)).le
    rw [← ENNReal.ofReal_mul hc_pos.le]; nth_rw 2 [hnorm_t]; rw [one_div, div_eq_mul_inv]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc_le (inv_nonneg.2 ht0.le))
  rw [lintegral_const_mul _ (by fun_prop : Measurable (fun t : ℝ ↦ ENNReal.ofReal (1 / t))),
    lintegral_one_div_Ioo_eq_top hδ_pos,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 hc_pos).ne'] at hge_Ioo
  exact top_unique hge_Ioo

/-- **Universal instability in slice dimension `n = 2` (Theorem 3.4,
`ArXiv_resub_14_09_25.tex:558–564`, `EReal` value `⊥`).**
In slice dimension `n = 2` (`d = 1`), for every `0 < lam` and every compactly supported Lipschitz
deformation `f` on `closure (coneSlice 1 lam)` with `f 0 ≠ 0`,
`lowerRightDeriv (squaredArea (coneProfile lam) f) = ⊥`. -/
theorem lowerRightDeriv_squaredArea_cone_eq_bot_of_dim_one {lam : ℝ} (hlam : 0 < lam) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice 1 lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice 1 lam) ↦ f x))
    (hf0 : f 0 ≠ 0) :
    lowerRightDeriv (squaredArea (coneProfile lam) f) = ⊥ := by
  rw [lowerRightDeriv_squaredArea_cone_eq_ereal le_rfl hlam hf_lip hf_supp,
    lintegral_coneBoundary_sq_div_norm_eq_top_of_dim_one hf_lip.continuousOn hf0,
    EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (by linarith : (0 : ℝ) < lam / 2),
    EReal.sub_top]

/-- **Universal instability in slice dimension `n = 2`.**
In slice dimension `n = 2` (`d = 1`), for every `0 < lam` and every compactly supported Lipschitz
deformation `f` on `closure (coneSlice 1 lam)` with `f 0 ≠ 0`,
`lowerRightDeriv (squaredArea (coneProfile lam) f) < 0`. -/
theorem lowerRightDeriv_squaredArea_cone_lt_zero_of_dim_one {lam : ℝ} (hlam : 0 < lam) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice 1 lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice 1 lam) ↦ f x))
    (hf0 : f 0 ≠ 0) :
    lowerRightDeriv (squaredArea (coneProfile lam) f) < 0 := by
  rw [lowerRightDeriv_squaredArea_cone_eq_bot_of_dim_one hlam hf_lip hf_supp hf0]
  exact EReal.bot_lt_coe 0

/-- In slice dimension `n = 2` (`d = 1`), for every `0 < lam` and every compactly supported
Lipschitz deformation `f` on `closure (coneSlice 1 lam)` with `f 0 ≠ 0`, the lower-right second
variation of area satisfies `lowerRightSecondDeriv (deformedArea (coneProfile lam) f) < 0`. -/
theorem lowerRightSecondDeriv_deformedArea_cone_lt_zero_of_dim_one {lam : ℝ} (hlam : 0 < lam)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice 1 lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice 1 lam) ↦ f x))
    (hf0 : f 0 ≠ 0) :
    lowerRightSecondDeriv (deformedArea (coneProfile lam) f) < 0 := by
  rw [lowerRightSecondDeriv_deformedArea_eq_two_mul_lowerRightDeriv_squaredArea,
    lowerRightDeriv_squaredArea_cone_eq_bot_of_dim_one hlam hf_lip hf_supp hf0,
    EReal.mul_bot_of_pos (by norm_num : (0 : EReal) < 2)]
  exact EReal.bot_lt_coe 0

/-- Concrete non-vacuous instability witness in slice dimension `n = 2` (`d = 1`, ambient circular
cone `Ω_1 ⊂ ℝ³`): the radial tent deformation `f(x) = max 0 (1 - ‖x‖)` is `1`-Lipschitz and
compactly supported on `closure (coneSlice 1 1)`, satisfies `f 0 = 1 ≠ 0`, and yields
`lowerRightDeriv (squaredArea (coneProfile 1) f) < 0` and
`lowerRightSecondDeriv (deformedArea (coneProfile 1) f) < 0`. -/
theorem exists_coneSlice_dim_two_instability_witness :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      LipschitzOnWith 1 f (closure (coneSlice 1 1)) ∧
      HasCompactSupport (fun x : closure (coneSlice 1 1) ↦ f x) ∧
      f 0 ≠ 0 ∧
      lowerRightDeriv (squaredArea (coneProfile 1) f) < 0 ∧
      lowerRightSecondDeriv (deformedArea (coneProfile 1) f) < 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max 0 (1 - ‖x‖)
  have hf_lip_glob : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [f, Real.dist_eq, NNReal.coe_one, one_mul]
    calc |max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖)|
        ≤ max |0 - 0| |(1 - ‖x‖) - (1 - ‖y‖)| := abs_max_sub_max_le_max 0 (1 - ‖x‖) 0 (1 - ‖y‖)
      _ = |‖y‖ - ‖x‖| := by
          rw [sub_self, abs_zero, show (1 - ‖x‖) - (1 - ‖y‖) = ‖y‖ - ‖x‖ by ring,
            max_eq_right (abs_nonneg _)]
      _ = |‖x‖ - ‖y‖| := abs_sub_comm _ _
      _ ≤ dist x y := abs_norm_sub_norm_le x y
  have hf_lip : LipschitzOnWith 1 f (closure (coneSlice 1 1)) := hf_lip_glob.lipschitzOnWith
  have hf_supp_glob : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt; exact hx (max_eq_left (by linarith))
  have hf_supp : HasCompactSupport (fun x : closure (coneSlice 1 1) ↦ f x) :=
    hf_supp_glob.comp_isClosedEmbedding isClosed_closure.isClosedEmbedding_subtypeVal
  have hf0 : f 0 ≠ 0 := by simp [f]
  exact ⟨f, hf_lip, hf_supp, hf0,
    lowerRightDeriv_squaredArea_cone_lt_zero_of_dim_one zero_lt_one hf_lip hf_supp hf0,
    lowerRightSecondDeriv_deformedArea_cone_lt_zero_of_dim_one zero_lt_one hf_lip hf_supp hf0⟩

end DimensionTwoInstability

end Papers.arxiv_2502_21205

end
