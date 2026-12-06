module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "Convergence of Ray- and
   Pixel-Driven Discretization Frameworks in the Strong Operator Topology", arXiv:2503.03069,
   https://arxiv.org/abs/2503.03069v1, DOI: https://doi.org/10.3934/ipi.2026007. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03069.PixelWeights

/-!
# Pixel-Driven Forward Radon Slice Approximation Estimate

This module defines the $L^2((-1, 1))$ slice modulus of continuity `sliceModulus` and proves the
general $L^2((-1, 1))$ slice approximation estimate `pixelRadon_slice_l2_error_le` for the
pixel-driven forward Radon transform on arbitrary $L^2(\Omega)$ inputs under standard Lean axioms.

## Main declarations

- **Slice modulus of continuity**: `sliceModulusSq`, `sliceModulus`,
  `bddAbove_sliceModulus_radonFn`.
- **Slice $L^2$ approximation bound**: `pixelRadon_slice_l2_error_le`.

## Source correspondence

From `balanced_resolutions.tex`:
- `\label{equ_proof_thm_pixel_driven_radon_estimate_for_fixed_angle}`: slice modulus of continuity
  and general $L^2((-1, 1))$ slice approximation estimate for `pixelRadonFn`.
-/

public section

namespace Papers.arxiv_2503_03069

open MeasureTheory InnerProductSpace Real Function
open scoped ENNReal NNReal

section SliceModulusAndError

variable {a b : ℝ}

/-- Squared $L^2((-1, 1))$ modulus of continuity
$M_h(z)^2 = \int_{-1}^1 (h(s + z) - h(s))^2\,ds$. -/
noncomputable def sliceModulusSq (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ s in Set.Ioo (-1 : ℝ) 1, (h (s + z) - h s) ^ 2

/-- Definitional unfolding of `sliceModulusSq`. -/
lemma sliceModulusSq_def (h : ℝ → ℝ) :
    sliceModulusSq h = fun z ↦ ∫ s in Set.Ioo (-1 : ℝ) 1, (h (s + z) - h s) ^ 2 := by rfl

/-- Pointwise evaluation of `sliceModulusSq`. -/
@[simp, grind =]
theorem sliceModulusSq_apply (h : ℝ → ℝ) (z : ℝ) :
    sliceModulusSq h z = ∫ s in Set.Ioo (-1 : ℝ) 1, (h (s + z) - h s) ^ 2 := by rfl

/-- $L^2((-1, 1))$ modulus of continuity $M_h(z) = \sqrt{\int_{-1}^1 (h(s + z) - h(s))^2\,ds}$. -/
noncomputable def sliceModulus (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  Real.sqrt (sliceModulusSq h z)

/-- Definitional unfolding of `sliceModulus`. -/
lemma sliceModulus_def (h : ℝ → ℝ) :
    sliceModulus h = fun z ↦ Real.sqrt (sliceModulusSq h z) := by rfl

/-- Pointwise evaluation of `sliceModulus`. -/
@[simp, grind =]
theorem sliceModulus_apply (h : ℝ → ℝ) (z : ℝ) :
    sliceModulus h z = Real.sqrt (sliceModulusSq h z) := by rfl

/-- Nonnegativity of `sliceModulusSq`. -/
theorem sliceModulusSq_nonneg (h : ℝ → ℝ) (z : ℝ) : 0 ≤ sliceModulusSq h z :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `sliceModulus`. -/
theorem sliceModulus_nonneg (h : ℝ → ℝ) (z : ℝ) : 0 ≤ sliceModulus h z :=
  Real.sqrt_nonneg _

/-- Squared `sliceModulus` equals `sliceModulusSq`. -/
theorem sliceModulus_sq (h : ℝ → ℝ) (z : ℝ) : sliceModulus h z ^ 2 = sliceModulusSq h z :=
  Real.sq_sqrt (sliceModulusSq_nonneg h z)

private lemma sq_integral_mul_le_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w g : α → ℝ} (hw : ∀ x, 0 ≤ w x) (hw_int : Integrable w μ)
    (hwg : Integrable (fun x ↦ w x * g x) μ)
    (hwg2 : Integrable (fun x ↦ w x * g x ^ 2) μ) :
    (∫ x, w x * g x ∂μ) ^ 2 ≤ (∫ x, w x ∂μ) * (∫ x, w x * g x ^ 2 ∂μ) := by
  have hpoly : ∀ t : ℝ, 0 ≤ (∫ x, w x * g x ^ 2 ∂μ) * t ^ 2 +
      2 * (∫ x, w x * g x ∂μ) * t + (∫ x, w x ∂μ) := fun t ↦ by
    have hpt : ∀ x, 0 ≤ w x * (t * g x + 1) ^ 2 := fun x ↦ mul_nonneg (hw x) (sq_nonneg _)
    have h_eq : (fun x ↦ w x * (t * g x + 1) ^ 2) =
        fun x ↦ (t ^ 2 * (w x * g x ^ 2) + (2 * t) * (w x * g x)) + w x := by
      ext x; ring
    have h12 : Integrable (fun x ↦ t ^ 2 * (w x * g x ^ 2) + (2 * t) * (w x * g x)) μ :=
      (hwg2.const_mul _).add (hwg.const_mul _)
    have hint : Integrable (fun x ↦ w x * (t * g x + 1) ^ 2) μ := by
      rw [h_eq]; exact h12.add hw_int
    have h0 : 0 ≤ ∫ x, w x * (t * g x + 1) ^ 2 ∂μ := integral_nonneg hpt
    rw [h_eq, integral_add h12 hw_int,
      integral_add (hwg2.const_mul _) (hwg.const_mul _),
      integral_const_mul, integral_const_mul] at h0
    linarith
  set A := ∫ x, w x * g x ^ 2 ∂μ
  set B := ∫ x, w x * g x ∂μ
  set C := ∫ x, w x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x ↦ mul_nonneg (hw x) (sq_nonneg _)
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t ↦ by simpa [← hA0] using hpoly t
    have hB0 : B = 0 := by
      by_contra hne
      have h1 := hlin (-(C + 1) / (2 * B))
      have h2 : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp [hne]; ring
      linarith
    rw [hB0, ← hA0]; norm_num
  · have hmin := hpoly (-B / A)
    have hident : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (C * A - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hident, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private lemma sqrt_integral_add_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : Integrable (fun x ↦ u x ^ 2) μ) (hv : Integrable (fun x ↦ v x ^ 2) μ)
    (huv : Integrable (fun x ↦ u x * v x) μ) :
    Real.sqrt (∫ x, (u x + v x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, u x ^ 2 ∂μ) + Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  have hcs : (∫ x, u x * v x ∂μ) ≤
      Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
    have hpoly : ∀ t : ℝ, 0 ≤ (∫ x, u x ^ 2 ∂μ) * t ^ 2 +
        2 * (∫ x, u x * v x ∂μ) * t + (∫ x, v x ^ 2 ∂μ) := fun t ↦ by
      have h_eq : (fun x ↦ (t * u x + v x) ^ 2) =
          fun x ↦ (t ^ 2 * u x ^ 2 + (2 * t) * (u x * v x)) + v x ^ 2 := by ext x; ring
      have h12 : Integrable (fun x ↦ t ^ 2 * u x ^ 2 + (2 * t) * (u x * v x)) μ :=
        (hu.const_mul _).add (huv.const_mul _)
      have h0 : 0 ≤ ∫ x, (t * u x + v x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      rw [h_eq, integral_add h12 hv,
        integral_add (hu.const_mul _) (huv.const_mul _),
        integral_const_mul, integral_const_mul] at h0
      linarith
    set A := ∫ x, u x ^ 2 ∂μ
    set B := ∫ x, u x * v x ∂μ
    set C := ∫ x, v x ^ 2 ∂μ
    have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
    have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
    have hBsq : B ^ 2 ≤ A * C := by
      rcases eq_or_lt_of_le hA with hA0 | hApos
      · have hB0 : B = 0 := by
          by_contra hne
          have h1 := hpoly (-(C + 1) / (2 * B))
          have h2 : A * (-(C + 1) / (2 * B)) ^ 2 + 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
            rw [← hA0]; field_simp [hne]; ring
          linarith
        rw [hB0, ← hA0]; norm_num
      · have hmin := hpoly (-B / A)
        have hident : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
          field_simp [hApos.ne']; ring
        rw [hident, div_nonneg_iff] at hmin
        rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
    calc
      B ≤ |B| := le_abs_self B
      _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
      _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hBsq
      _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C
  have hsq_exp : ∫ x, (u x + v x) ^ 2 ∂μ =
      (∫ x, u x ^ 2 ∂μ) + 2 * (∫ x, u x * v x ∂μ) + (∫ x, v x ^ 2 ∂μ) := by
    have h_eq : (fun x ↦ (u x + v x) ^ 2) = fun x ↦ (u x ^ 2 + 2 * (u x * v x)) + v x ^ 2 := by
      ext x; ring
    have h12 : Integrable (fun x ↦ u x ^ 2 + 2 * (u x * v x)) μ := hu.add (huv.const_mul 2)
    rw [h_eq, integral_add h12 hv, integral_add hu (huv.const_mul 2), integral_const_mul]
  have hA : 0 ≤ ∫ x, u x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ ∫ x, v x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hA, Real.sq_sqrt hC, hsq_exp]
  linarith

private lemma volume_radonSpatialDomain_lt_top : volume radonSpatialDomain < ⊤ := by
  rw [radonSpatialDomain_def]; exact measure_ball_lt_top

private instance instIsFiniteMeasureRestrictRadonSpatialDomainPFE :
    IsFiniteMeasure (volume.restrict radonSpatialDomain) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_radonSpatialDomain_lt_top⟩

private lemma integrable_indicator_of_memLp {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp (Set.indicator radonSpatialDomain f) 2 volume) :
    Integrable (Set.indicator radonSpatialDomain f) volume := by
  have h1 : IntegrableOn (Set.indicator radonSpatialDomain f) radonSpatialDomain volume :=
    (hf.restrict radonSpatialDomain).integrable one_le_two
  rw [← integrable_indicator_iff measurableSet_radonSpatialDomain,
    Set.indicator_indicator, Set.inter_self] at h1
  exact h1

private lemma integrable_sq_indicator_of_memLp {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp (Set.indicator radonSpatialDomain f) 2 volume) :
    Integrable (fun x ↦ Set.indicator radonSpatialDomain f x ^ 2) volume := by
  simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow (by norm_num)

private lemma planarFrameEquiv_apply_eq (φ : ℝ) (st : ℝ × ℝ) :
    planarFrameEquiv (unitCircleMap φ) st = st.1 • radonDir φ + st.2 • radonPerp φ := by
  rw [radonDir_def, radonPerp_def, radonDir_def]; rfl

private lemma norm_sq_radonLineParam (φ s t : ℝ) :
    ‖s • radonDir φ + t • radonPerp φ‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_radonDir, norm_radonPerp, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_radonDir_radonPerp, mul_zero, mul_zero, mul_zero, add_zero]

private lemma radonFn_indicator_memLp_and_sq_le {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp (Set.indicator radonSpatialDomain f) 2 volume) (φ : ℝ) :
    let h := radonFn (Set.indicator radonSpatialDomain f) φ
    Integrable h volume ∧ Integrable (fun s ↦ h s ^ 2) volume ∧
      ∫ s : ℝ, h s ^ 2 ≤ 2 * ∫ x in radonSpatialDomain, (f x) ^ 2 := by
  set f₀ := Set.indicator radonSpatialDomain f
  set h := radonFn f₀ φ
  have hf1 : Integrable f₀ volume := integrable_indicator_of_memLp hf
  have hf2 : Integrable (fun x ↦ f₀ x ^ 2) volume := integrable_sq_indicator_of_memLp hf
  have hmp := measurePreserving_planarFrameEquiv (unitCircleMap φ)
  have hf1_prod : Integrable (fun p : ℝ × ℝ ↦ f₀ (p.1 • radonDir φ + p.2 • radonPerp φ))
      (volume.prod volume) := by
    have := (hmp.integrable_comp_emb (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding).mpr
      hf1
    simpa only [Function.comp_def, planarFrameEquiv_apply_eq] using this
  have hf2_prod : Integrable (fun p : ℝ × ℝ ↦ f₀ (p.1 • radonDir φ + p.2 • radonPerp φ) ^ 2)
      (volume.prod volume) := by
    have := (hmp.integrable_comp_emb (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding).mpr
      hf2
    simpa only [Function.comp_def, planarFrameEquiv_apply_eq] using this
  have hh_eq : ∀ s, h s = ∫ t : ℝ, f₀ (s • radonDir φ + t • radonPerp φ) := fun s ↦
    radonFn_eq_integral_lineParam f₀ φ s
  have hh_int : Integrable h volume :=
    hf1_prod.integral_prod_left.congr (Filter.Eventually.of_forall fun s ↦ (hh_eq s).symm)
  have hslice_le : ∀ᵐ s : ℝ ∂volume,
      h s ^ 2 ≤ 2 * ∫ t : ℝ, f₀ (s • radonDir φ + t • radonPerp φ) ^ 2 := by
    filter_upwards [hf1_prod.prod_right_ae, hf2_prod.prod_right_ae] with s hs1 hs2
    have hsupp_t : ∀ t ∉ Set.Ioo (-1 : ℝ) 1, f₀ (s • radonDir φ + t • radonPerp φ) = 0 := by
      intro t ht
      refine Set.indicator_of_notMem (fun hmem ↦ ht ?_) f
      rw [mem_radonSpatialDomain_iff] at hmem
      have hsq := norm_sq_radonLineParam φ s t
      have hnorm_sq : ‖s • radonDir φ + t • radonPerp φ‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg (s • radonDir φ + t • radonPerp φ)]
      have ht_sq : t ^ 2 < 1 := by nlinarith [sq_nonneg s]
      exact ⟨by nlinarith [sq_nonneg (t + 1)], by nlinarith [sq_nonneg (t - 1)]⟩
    have hEq_ind : ∀ t, f₀ (s • radonDir φ + t • radonPerp φ) =
        Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ)) t *
          f₀ (s • radonDir φ + t • radonPerp φ) := fun t ↦ by
      by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht, hsupp_t t ht]
    have hw_int : Integrable (Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Ioo
    have hw_val : ∫ t : ℝ, Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ)) t = 2 := by
      rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo_of_le (by norm_num)]; norm_num
    have hcs := sq_integral_mul_le_of_nonneg
      (w := Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
      (g := fun t ↦ f₀ (s • radonDir φ + t • radonPerp φ))
      (fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t) hw_int
      (hs1.congr (Filter.Eventually.of_forall hEq_ind))
      (hs2.congr (Filter.Eventually.of_forall fun t ↦ by
        by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
        · simp [Set.indicator_of_mem ht]
        · simp [Set.indicator_of_notMem ht, hsupp_t t ht]))
    rw [hw_val] at hcs
    have hlhs : ∫ t, Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ)) t *
        f₀ (s • radonDir φ + t • radonPerp φ) = h s := by
      rw [hh_eq]; exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (hEq_ind t).symm)
    have hrhs : ∫ t, Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ)) t *
        f₀ (s • radonDir φ + t • radonPerp φ) ^ 2 =
        ∫ t, f₀ (s • radonDir φ + t • radonPerp φ) ^ 2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
        · simp [Set.indicator_of_mem ht]
        · simp [Set.indicator_of_notMem ht, hsupp_t t ht])
    rwa [hlhs, hrhs] at hcs
  have hdom : Integrable (fun s : ℝ ↦ 2 * ∫ t : ℝ, f₀ (s • radonDir φ + t • radonPerp φ) ^ 2)
      volume := hf2_prod.integral_prod_left.const_mul 2
  have hh2_int : Integrable (fun s ↦ h s ^ 2) volume :=
    hdom.mono' (hh_int.aestronglyMeasurable.pow 2)
      (hslice_le.mono fun s hs ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs)
  have hdom_eq : ∫ s : ℝ, 2 * ∫ t : ℝ, f₀ (s • radonDir φ + t • radonPerp φ) ^ 2 =
      2 * ∫ x in radonSpatialDomain, (f x) ^ 2 := by
    rw [integral_const_mul, ← integral_prod _ hf2_prod]
    have hchange : ∫ p : ℝ × ℝ, f₀ (p.1 • radonDir φ + p.2 • radonPerp φ) ^ 2
          ∂(volume.prod volume) = ∫ x, f₀ x ^ 2 := by
      have := hmp.integral_comp (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding
        (fun x ↦ f₀ x ^ 2)
      simpa only [planarFrameEquiv_apply_eq] using this
    rw [hchange]
    have hind_sq : (fun x ↦ f₀ x ^ 2) = Set.indicator radonSpatialDomain (fun x ↦ f x ^ 2) := by
      ext x; by_cases hx : x ∈ radonSpatialDomain <;> simp [f₀, hx]
    rw [hind_sq, integral_indicator measurableSet_radonSpatialDomain]
  exact ⟨hh_int, hh2_int, (integral_mono_ae hh2_int hdom hslice_le).trans_eq hdom_eq⟩

/-- Boundedness of `sliceModulus (radonFn (Set.indicator radonSpatialDomain f) φ)` over all shifts
$z \in \mathbb{R}$, guarding supremum expressions against totalization defaults. -/
theorem bddAbove_sliceModulus_radonFn {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp (Set.indicator radonSpatialDomain f) 2 volume) (φ : ℝ) (S : Set ℝ) :
    BddAbove (sliceModulus (radonFn (Set.indicator radonSpatialDomain f) φ) '' S) := by
  rcases radonFn_indicator_memLp_and_sq_le hf φ with ⟨_, hh2, hbound⟩
  refine ⟨Real.sqrt (8 * ∫ x in radonSpatialDomain, (f x) ^ 2), ?_⟩
  rintro _ ⟨z, _, rfl⟩
  rw [sliceModulus_apply]
  refine Real.sqrt_le_sqrt ?_
  set h := radonFn (Set.indicator radonSpatialDomain f) φ
  have hh2_shift : Integrable (fun s ↦ h (s + z) ^ 2) volume :=
    (measurePreserving_add_right volume z).integrable_comp_emb
      (measurableEmbedding_addRight z) |>.mpr hh2
  have hpt : ∀ s : ℝ, (h (s + z) - h s) ^ 2 ≤ 2 * h (s + z) ^ 2 + 2 * h s ^ 2 := fun s ↦ by
    nlinarith [sq_nonneg (h (s + z) + h s)]
  have hdom : Integrable (fun s ↦ 2 * h (s + z) ^ 2 + 2 * h s ^ 2) volume :=
    (hh2_shift.const_mul 2).add (hh2.const_mul 2)
  have hint_diff : Integrable (fun s ↦ (h (s + z) - h s) ^ 2) volume :=
    hdom.mono' ((hh2_shift.aestronglyMeasurable.mono_ac (Measure.AbsolutelyContinuous.rfl)).add
      hh2.aestronglyMeasurable |>.mono_ac Measure.AbsolutelyContinuous.rfl |> fun _ ↦
        ((radonFn_indicator_memLp_and_sq_le hf φ).1.aestronglyMeasurable.comp_measurePreserving
          (measurePreserving_add_right volume z) |>.sub
            (radonFn_indicator_memLp_and_sq_le hf φ).1.aestronglyMeasurable).pow 2)
      (Filter.Eventually.of_forall fun s ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt s)
  calc
    sliceModulusSq h z
      ≤ ∫ s : ℝ, (h (s + z) - h s) ^ 2 :=
        setIntegral_le_integral hint_diff (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    _ ≤ ∫ s : ℝ, (2 * h (s + z) ^ 2 + 2 * h s ^ 2) :=
        integral_mono hint_diff hdom hpt
    _ = 2 * (∫ s : ℝ, h (s + z) ^ 2) + 2 * (∫ s : ℝ, h s ^ 2) := by
        rw [integral_add (hh2_shift.const_mul 2) (hh2.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ = 4 * ∫ s : ℝ, h s ^ 2 := by rw [integral_add_right_eq_self (fun s ↦ h s ^ 2) z]; ring
    _ ≤ 8 * ∫ x in radonSpatialDomain, (f x) ^ 2 := by linarith

private lemma integral_pixelWeight_mul_eq_radon (G : LimitedAngleGrid a b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp (Set.indicator radonSpatialDomain f) 2 volume)
    (q : Fin G.nphi) (p : Fin G.ns) :
    ∫ x, pixelWeight G.deltaS (⟪x, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
        Set.indicator radonSpatialDomain f x =
      ∫ u : ℝ, pixelWeight G.deltaS (u - G.detectorCenter p) *
        radonFn (Set.indicator radonSpatialDomain f) (G.phi q) u := by
  set f₀ := Set.indicator radonSpatialDomain f
  set φ := G.phi q
  have hδs : 0 < G.deltaS := G.deltaS_pos
  have hf1 : Integrable f₀ volume := integrable_indicator_of_memLp hf
  have hprod_int : Integrable (fun x ↦
      pixelWeight G.deltaS (⟪x, radonDir φ⟫_ℝ - G.detectorCenter p) * f₀ x) volume := by
    refine hf1.bdd_mul (c := 1 / G.deltaS) ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact ((continuous_pixelWeight G.deltaS).comp
        ((continuous_id.inner continuous_const).sub continuous_const)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (pixelWeight_nonneg _ _)]; exact pixelWeight_le_inv hδs _
  have hmp := measurePreserving_planarFrameEquiv (unitCircleMap φ)
  have hcomp_int : Integrable (fun st : ℝ × ℝ ↦
      pixelWeight G.deltaS (⟪st.1 • radonDir φ + st.2 • radonPerp φ, radonDir φ⟫_ℝ -
        G.detectorCenter p) * f₀ (st.1 • radonDir φ + st.2 • radonPerp φ))
      (volume.prod volume) := by
    have := (hmp.integrable_comp_emb (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding).mpr
      hprod_int
    simpa only [Function.comp_def, planarFrameEquiv_apply_eq] using this
  have hchange := (hmp.integral_comp (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding
    (fun x ↦ pixelWeight G.deltaS (⟪x, radonDir φ⟫_ℝ - G.detectorCenter p) * f₀ x)).symm
  simp only [planarFrameEquiv_apply_eq] at hchange
  rw [hchange, integral_prod _ hcomp_int]
  congr 1 with u
  have hinner : ∀ t : ℝ, ⟪u • radonDir φ + t • radonPerp φ, radonDir φ⟫_ℝ = u := fun t ↦ by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_radonDir, one_pow, mul_one,
      inner_radonPerp_radonDir, mul_zero, add_zero]
  simp_rw [hinner]
  rw [integral_const_mul, radonFn_eq_integral_lineParam]

private lemma pixelRadonFn_phi_eq (G : LimitedAngleGrid a b)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (q : Fin G.nphi) {s : ℝ} {p : Fin G.ns}
    (hs : s ∈ G.detectorCell p) :
    pixelRadonFn G f (G.phi q, s) =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx,
        pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
          ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x := by
  rw [pixelRadonFn_apply, convRadonFn_apply, convRadonCubeFn_apply]
  have hq_mem : G.phi q ∈ G.angleCell q := G.phi_mem_angleCell q
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · have hmem : (G.phi q, s) ∈ G.sinogramCell q p :=
        (LimitedAngleGrid.mem_sinogramCell_iff G q p _).mpr ⟨hq_mem, hs⟩
      rw [LimitedAngleGrid.sinogramBasis_apply, Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    · intro p' _ hp'
      have hnot : (G.phi q, s) ∉ G.sinogramCell q p' := fun h ↦
        Set.disjoint_left.mp (G.pairwise_disjoint_detectorCell hp'.symm) hs
          ((LimitedAngleGrid.mem_sinogramCell_iff G q p' _).mp h).2
      rw [LimitedAngleGrid.sinogramBasis_apply, Set.indicator_of_notMem hnot, zero_mul]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · intro q' _ hq'
    refine Finset.sum_eq_zero fun p' _ ↦ ?_
    have hnot : (G.phi q, s) ∉ G.sinogramCell q' p' := fun h ↦
      Set.disjoint_left.mp (G.pairwise_disjoint_angleCell hq'.symm) hq_mem
        ((LimitedAngleGrid.mem_sinogramCell_iff G q' p' _).mp h).1
    rw [LimitedAngleGrid.sinogramBasis_apply, Set.indicator_of_notMem hnot, zero_mul]
  · intro hq; exact absurd (Finset.mem_univ q) hq

private lemma setIntegral_Ioo_eq_sum_detectorCell (G : LimitedAngleGrid a b) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Set.Ico (-1 : ℝ) 1) volume) :
    ∫ s in Set.Ioo (-1 : ℝ) 1, g s = ∑ p : Fin G.ns, ∫ s in G.detectorCell p, g s := by
  have hae : (Set.Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ico (-1 : ℝ) 1 := Ioo_ae_eq_Ico
  rw [setIntegral_congr_set hae, ← G.iUnion_detectorCell,
    integral_iUnion G.measurableSet_detectorCell G.pairwise_disjoint_detectorCell
      (by rwa [G.iUnion_detectorCell]), tsum_fintype]

private lemma pixelRadon_slice_partA (G : LimitedAngleGrid a b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp (Set.indicator radonSpatialDomain f) 2 volume)
    (q : Fin G.nphi) :
    let f₀ := Set.indicator radonSpatialDomain f
    let h := radonFn f₀ (G.phi q)
    let gTilde : ℝ → ℝ := fun s ↦ ∑ p : Fin G.ns, Set.indicator (G.detectorCell p)
      (fun _ ↦ ∫ u : ℝ, pixelWeight G.deltaS (u - G.detectorCenter p) * h u) s
    ∫ s in Set.Ioo (-1 : ℝ) 1, (h s - gTilde s) ^ 2 ≤
      3 * sSup (sliceModulus h '' Set.Icc (-(3 / 2 * G.deltaS)) (3 / 2 * G.deltaS)) ^ 2 := by
  dsimp only
  set f₀ := Set.indicator radonSpatialDomain f
  set h := radonFn f₀ (G.phi q)
  set c : Fin G.ns → ℝ := fun p ↦ ∫ u : ℝ, pixelWeight G.deltaS (u - G.detectorCenter p) * h u
  set gTilde : ℝ → ℝ := fun s ↦ ∑ p : Fin G.ns, Set.indicator (G.detectorCell p) (fun _ ↦ c p) s
  set I := Set.Icc (-(3 / 2 * G.deltaS)) (3 / 2 * G.deltaS)
  set M := sSup (sliceModulus h '' I)
  have hδs : 0 < G.deltaS := G.deltaS_pos
  rcases radonFn_indicator_memLp_and_sq_le hf (G.phi q) with ⟨hh1, hh2, _⟩
  have hbdd : BddAbove (sliceModulus h '' I) := bddAbove_sliceModulus_radonFn hf (G.phi q) I
  have hM_nonneg : 0 ≤ M := by
    have h0 : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
    exact (sliceModulus_nonneg h 0).trans (le_csSup hbdd ⟨0, h0, rfl⟩)
  have hg_cell : ∀ (p : Fin G.ns) {s : ℝ}, s ∈ G.detectorCell p → gTilde s = c p := by
    intro p s hs
    dsimp only [gTilde]
    rw [Finset.sum_eq_single p]
    · exact Set.indicator_of_mem hs _
    · intro p' _ hp'
      exact Set.indicator_of_notMem
        (Set.disjoint_left.mp (G.pairwise_disjoint_detectorCell hp'.symm) hs) _
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hdiff_int_on : ∀ p : Fin G.ns,
      IntegrableOn (fun s ↦ (h s - gTilde s) ^ 2) (G.detectorCell p) volume := fun p ↦ by
    have hcongr : Set.EqOn (fun s ↦ (h s - gTilde s) ^ 2) (fun s ↦ (h s - c p) ^ 2)
        (G.detectorCell p) := fun s hs ↦ by dsimp only; rw [hg_cell p hs]
    refine IntegrableOn.congr_fun ?_ hcongr.symm (G.measurableSet_detectorCell p)
    have hfin : volume (G.detectorCell p) ≠ ⊤ := by
      rw [G.volume_detectorCell]; exact ENNReal.ofReal_lt_top.ne
    have h_eq : (fun s ↦ (h s - c p) ^ 2) = fun s ↦ (h s ^ 2 - (2 * c p) * h s) + c p ^ 2 := by
      ext s; ring
    rw [h_eq]
    exact (hh2.integrableOn.sub (hh1.integrableOn.const_mul _)).add
      (integrableOn_const (hs := hfin))
  have hdiff_Ico : IntegrableOn (fun s ↦ (h s - gTilde s) ^ 2) (Set.Ico (-1 : ℝ) 1) volume := by
    rw [← G.iUnion_detectorCell]
    exact integrableOn_iUnion_of_summable_integral_norm hdiff_int_on (hasSum_fintype _).summable
  rw [setIntegral_Ioo_eq_sum_detectorCell G _ hdiff_Ico]
  have hcell_pt : ∀ (p : Fin G.ns) {s : ℝ}, s ∈ G.detectorCell p →
      (h s - gTilde s) ^ 2 ≤
        (1 / G.deltaS) * ∫ z in I, (h (s + z) - h s) ^ 2 := by
    intro p s hs
    rw [hg_cell p hs]
    set w : ℝ → ℝ := fun z ↦ pixelWeight G.deltaS (z + (s - G.detectorCenter p))
    have hw_int : Integrable w volume :=
      (measurePreserving_add_right volume (s - G.detectorCenter p)).integrable_comp_emb
        (measurableEmbedding_addRight _) |>.mpr (integrable_pixelWeight hδs)
    have hw_one : ∫ z : ℝ, w z = 1 := by
      simpa only [w] using (integral_add_right_eq_self (pixelWeight G.deltaS)
        (s - G.detectorCenter p)).trans (integral_pixelWeight hδs)
    have hshift_c : c p = ∫ z : ℝ, w z * h (s + z) := by
      have h1 := (integral_add_left_eq_self (μ := volume)
        (fun u ↦ pixelWeight G.deltaS (u - G.detectorCenter p) * h u) s).symm
      simpa only [c, w, show ∀ z, s + z - G.detectorCenter p = z + (s - G.detectorCenter p) by
        intro z; ring] using h1
    have hw_aesm : AEStronglyMeasurable w volume :=
      ((continuous_pixelWeight G.deltaS).comp
        (continuous_id.add continuous_const)).aestronglyMeasurable
    have hw_bdd : ∀ᵐ z : ℝ ∂volume, ‖w z‖ ≤ 1 / G.deltaS :=
      Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (pixelWeight_nonneg _ _)]; exact pixelWeight_le_inv hδs _
    have h1_shift : Integrable (fun z ↦ h (s + z)) volume :=
      (measurePreserving_add_left volume s).integrable_comp_emb
        (measurableEmbedding_addLeft s) |>.mpr hh1
    have h2_shift : Integrable (fun z ↦ h (s + z) ^ 2) volume :=
      (measurePreserving_add_left volume s).integrable_comp_emb
        (measurableEmbedding_addLeft s) |>.mpr hh2
    have hwh_int : Integrable (fun z ↦ w z * h (s + z)) volume := h1_shift.bdd_mul hw_aesm hw_bdd
    have hdiff_eq : c p - h s = ∫ z : ℝ, w z * (h (s + z) - h s) := by
      have hsub : (fun z ↦ w z * (h (s + z) - h s)) = fun z ↦ w z * h (s + z) - w z * h s := by
        ext z; ring
      rw [hsub, integral_sub hwh_int (hw_int.mul_const (h s)), integral_mul_const, hw_one, one_mul,
        hshift_c]
    have hwh2_int : Integrable (fun z ↦ w z * (h (s + z) - h s) ^ 2) volume := by
      have h2 : Integrable (fun z ↦ w z * h (s + z) ^ 2) volume := h2_shift.bdd_mul hw_aesm hw_bdd
      have h_eq : (fun z ↦ w z * (h (s + z) - h s) ^ 2) =
          fun z ↦ (w z * h (s + z) ^ 2 - (2 * h s) * (w z * h (s + z))) + h s ^ 2 * w z := by
        ext z; ring
      rw [h_eq]; exact (h2.sub (hwh_int.const_mul _)).add (hw_int.const_mul _)
    have hwh1_int : Integrable (fun z ↦ w z * (h (s + z) - h s)) volume := by
      have h_eq : (fun z ↦ w z * (h (s + z) - h s)) = fun z ↦ w z * h (s + z) - h s * w z := by
        ext z; ring
      rw [h_eq]; exact hwh_int.sub (hw_int.const_mul _)
    have hcs := sq_integral_mul_le_of_nonneg (fun z ↦ pixelWeight_nonneg _ _) hw_int hwh1_int
      hwh2_int
    rw [hw_one, one_mul, ← hdiff_eq, show (c p - h s) ^ 2 = (h s - c p) ^ 2 by ring] at hcs
    have hsupp_I : ∀ z ∉ I, w z * (h (s + z) - h s) ^ 2 = 0 := by
      intro z hz
      have habs_s : |s - G.detectorCenter p| ≤ G.deltaS / 2 := G.abs_sub_detectorCenter_le hs
      have hge : G.deltaS ≤ |z + (s - G.detectorCenter p)| := by
        have hz_gt : 3 / 2 * G.deltaS < |z| := by
          by_contra hle; exact hz (abs_le.mp (not_lt.mp hle))
        have htri := abs_sub_abs_le_abs_sub z (-(s - G.detectorCenter p))
        rw [sub_neg_eq_add, abs_neg] at htri; linarith
      rw [show w z = 0 from (pixelWeight_eq_zero_iff hδs _).mpr hge, zero_mul]
    have hdom_I : IntegrableOn (fun z ↦ (1 / G.deltaS) * (h (s + z) - h s) ^ 2) I volume := by
      have h_eq : (fun z ↦ (h (s + z) - h s) ^ 2) =
          fun z ↦ (h (s + z) ^ 2 - (2 * h s) * h (s + z)) + h s ^ 2 := by ext z; ring
      have hI_fin : (volume : Measure ℝ) I ≠ ⊤ := by
        dsimp only [I]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
      have hsub_I : IntegrableOn (fun z ↦ (h (s + z) - h s) ^ 2) I volume := by
        rw [h_eq]
        exact (h2_shift.integrableOn.sub (h1_shift.integrableOn.const_mul _)).add
          (integrableOn_const (hs := hI_fin))
      exact hsub_I.const_mul _
    refine hcs.trans ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_I, ← integral_const_mul]
    exact setIntegral_mono_on hwh2_int.integrableOn hdom_I measurableSet_Icc fun z _ ↦
      mul_le_mul_of_nonneg_right (pixelWeight_le_inv hδs _) (sq_nonneg _)
  let shear : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      invFun := fun p ↦ (p.1 - p.2, p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hskew : MeasurePreserving shear
      (volume.prod (volume.restrict I)) (volume.prod (volume.restrict I)) := by
    have hswap1 : MeasurePreserving Prod.swap
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict I))
        (((volume : Measure ℝ).restrict I).prod (volume : Measure ℝ)) :=
      Measure.measurePreserving_swap
    have hswap2 : MeasurePreserving Prod.swap
        (((volume : Measure ℝ).restrict I).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict I)) :=
      Measure.measurePreserving_swap
    have hskew' := MeasurePreserving.skew_product
      (MeasurePreserving.id ((volume : Measure ℝ).restrict I))
      (g := fun z s : ℝ ↦ s + z) (by fun_prop)
      (Filter.Eventually.of_forall fun z ↦
        (measurePreserving_add_right (volume : Measure ℝ) z).map_eq)
    have hcomp : (shear : ℝ × ℝ → ℝ × ℝ) =
        Prod.swap ∘ (fun p : ℝ × ℝ ↦ (p.1, p.2 + p.1)) ∘ Prod.swap := by ext ⟨s, z⟩ <;> rfl
    rw [hcomp]
    exact hswap2.comp (hskew'.comp hswap1)
  have hprod_diff : Integrable (fun sz : ℝ × ℝ ↦ (h (sz.1 + sz.2) - h sz.1) ^ 2)
      ((volume.restrict (Set.Ico (-1 : ℝ) 1)).prod (volume.restrict I)) := by
    have hshear_fst : ∀ x : ℝ × ℝ, (shear x).1 = x.1 + x.2 := fun _ ↦ rfl
    have h1 : Integrable (fun sz : ℝ × ℝ ↦ h (sz.1 + sz.2) ^ 2)
        ((volume.restrict (Set.Ico (-1 : ℝ) 1)).prod (volume.restrict I)) := by
      have hfull : Integrable (fun sz : ℝ × ℝ ↦ h (sz.1 + sz.2) ^ 2)
          (volume.prod (volume.restrict I)) := by
        have hcomp := (hskew.integrable_comp_emb shear.toMeasurableEquiv.measurableEmbedding).mpr
          (hh2.comp_fst (μ := volume) (ν := volume.restrict I))
        exact hcomp.congr (Filter.Eventually.of_forall fun sz ↦ by
          dsimp only [Function.comp_apply]; rw [hshear_fst])
      exact hfull.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have h2 : Integrable (fun sz : ℝ × ℝ ↦ h sz.1 ^ 2)
        ((volume.restrict (Set.Ico (-1 : ℝ) 1)).prod (volume.restrict I)) :=
      hh2.integrableOn.comp_fst (ν := volume.restrict I)
    have hmeas : AEStronglyMeasurable (fun sz : ℝ × ℝ ↦ (h (sz.1 + sz.2) - h sz.1) ^ 2)
        ((volume.restrict (Set.Ico (-1 : ℝ) 1)).prod (volume.restrict I)) := by
      have hm1_full : Integrable (fun sz : ℝ × ℝ ↦ h (sz.1 + sz.2))
          (volume.prod (volume.restrict I)) := by
        have hcomp := (hskew.integrable_comp_emb shear.toMeasurableEquiv.measurableEmbedding).mpr
          (hh1.comp_fst (μ := volume) (ν := volume.restrict I))
        exact hcomp.congr (Filter.Eventually.of_forall fun sz ↦ by
          dsimp only [Function.comp_apply]; rw [hshear_fst])
      exact ((hm1_full.aestronglyMeasurable.mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)).sub
        (hh1.integrableOn.aestronglyMeasurable.comp_fst (ν := volume.restrict I))).pow 2
    exact ((h1.const_mul 2).add (h2.const_mul 2)).mono' hmeas
      (Filter.Eventually.of_forall fun sz ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (h (sz.1 + sz.2) + h sz.1)])
  have hinner_int : IntegrableOn (fun s ↦ (1 / G.deltaS) * ∫ z in I, (h (s + z) - h s) ^ 2)
      (Set.Ico (-1 : ℝ) 1) volume := hprod_diff.integral_prod_left.const_mul _
  calc
    (∑ p : Fin G.ns, ∫ s in G.detectorCell p, (h s - gTilde s) ^ 2)
      ≤ ∑ p : Fin G.ns, ∫ s in G.detectorCell p,
          (1 / G.deltaS) * ∫ z in I, (h (s + z) - h s) ^ 2 := by
        refine Finset.sum_le_sum fun p _ ↦ setIntegral_mono_on (hdiff_int_on p)
          (hinner_int.mono_set (G.iUnion_detectorCell ▸ Set.subset_iUnion _ p))
          (G.measurableSet_detectorCell p) fun s hs ↦ hcell_pt p hs
    _ = ∫ s in Set.Ico (-1 : ℝ) 1, (1 / G.deltaS) * ∫ z in I, (h (s + z) - h s) ^ 2 := by
        rw [← G.iUnion_detectorCell, integral_iUnion G.measurableSet_detectorCell
          G.pairwise_disjoint_detectorCell (by rwa [G.iUnion_detectorCell]), tsum_fintype]
    _ = (1 / G.deltaS) * ∫ z in I, sliceModulusSq h z := by
        rw [integral_const_mul, integral_integral_swap hprod_diff]
        congr 1; congr 1 with z
        exact (setIntegral_congr_set Ioo_ae_eq_Ico).symm
    _ ≤ (1 / G.deltaS) * ∫ _z in I, M ^ 2 := by
        have hI_fin : (volume : Measure ℝ) I ≠ ⊤ := by
          dsimp only [I]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := hI_fin)) measurableSet_Icc
          fun z hz ↦ ?_
        · exact hprod_diff.integral_prod_right.congr
            (Filter.Eventually.of_forall fun z ↦ (setIntegral_congr_set Ioo_ae_eq_Ico).symm)
        · rw [← sliceModulus_sq h z]
          exact pow_le_pow_left₀ (sliceModulus_nonneg h z) (le_csSup hbdd ⟨z, hz, rfl⟩) 2
    _ = 3 * M ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        field_simp; ring

private lemma pixelRadon_slice_partB (G : LimitedAngleGrid a b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp (Set.indicator radonSpatialDomain f) 2 volume)
    (q : Fin G.nphi) :
    let f₀ := Set.indicator radonSpatialDomain f
    let h := radonFn f₀ (G.phi q)
    let gTilde : ℝ → ℝ := fun s ↦ ∑ p : Fin G.ns, Set.indicator (G.detectorCell p)
      (fun _ ↦ ∫ u : ℝ, pixelWeight G.deltaS (u - G.detectorCenter p) * h u) s
    ∫ s in Set.Ioo (-1 : ℝ) 1, (gTilde s - pixelRadonFn G f (G.phi q, s)) ^ 2 ≤
      12 * (1 + G.deltaX / G.deltaS) * (G.deltaX / G.deltaS) ^ 2 *
        ∫ x in radonSpatialDomain, (f x) ^ 2 := by
  dsimp only
  set f₀ := Set.indicator radonSpatialDomain f
  set h := radonFn f₀ (G.phi q)
  set φ := G.phi q
  set c : Fin G.ns → ℝ := fun p ↦ ∫ u : ℝ, pixelWeight G.deltaS (u - G.detectorCenter p) * h u
  set d : Fin G.ns → ℝ := fun p ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx,
    pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir φ⟫_ℝ - G.detectorCenter p) *
      ∫ x in pixelSquare G.nx i j, f₀ x
  set gTilde : ℝ → ℝ := fun s ↦ ∑ p : Fin G.ns, Set.indicator (G.detectorCell p) (fun _ ↦ c p) s
  have hδx : 0 < G.deltaX := G.deltaX_pos
  have hδs : 0 < G.deltaS := G.deltaS_pos
  have hf1 : Integrable f₀ volume := integrable_indicator_of_memLp hf
  have hf2 : Integrable (fun x ↦ f₀ x ^ 2) volume := integrable_sq_indicator_of_memLp hf
  have hcell_eq : ∀ (p : Fin G.ns) {s : ℝ}, s ∈ G.detectorCell p →
      (gTilde s - pixelRadonFn G f (φ, s)) ^ 2 = (d p - c p) ^ 2 := by
    intro p s hs
    have hg : gTilde s = c p := by
      dsimp only [gTilde]
      rw [Finset.sum_eq_single p]
      · exact Set.indicator_of_mem hs _
      · intro p' _ hp'
        exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (G.pairwise_disjoint_detectorCell hp'.symm) hs) _
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hg, pixelRadonFn_phi_eq G f q hs]; ring
  have hIco_int : IntegrableOn (fun s ↦ (gTilde s - pixelRadonFn G f (φ, s)) ^ 2)
      (Set.Ico (-1 : ℝ) 1) volume := by
    rw [← G.iUnion_detectorCell]
    refine integrableOn_iUnion_of_summable_integral_norm (fun p ↦ ?_) (hasSum_fintype _).summable
    exact IntegrableOn.congr_fun (integrableOn_const (hs := by
      rw [G.volume_detectorCell]; exact ENNReal.ofReal_lt_top.ne))
      (fun s hs ↦ (hcell_eq p hs).symm) (G.measurableSet_detectorCell p)
  have hsum_cells : ∫ s in Set.Ioo (-1 : ℝ) 1, (gTilde s - pixelRadonFn G f (φ, s)) ^ 2 =
      ∑ p : Fin G.ns, G.deltaS * (d p - c p) ^ 2 := by
    rw [setIntegral_Ioo_eq_sum_detectorCell G _ hIco_int]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [setIntegral_congr_fun (G.measurableSet_detectorCell p) (fun s hs ↦ hcell_eq p hs),
      setIntegral_const, smul_eq_mul, Measure.real_def, G.volume_detectorCell,
      ENNReal.toReal_ofReal hδs.le]
  rw [hsum_cells]
  set K : Fin G.nx → Fin G.nx → Fin G.ns → EuclideanSpace ℝ (Fin 2) → ℝ := fun i j p x ↦
    pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir φ⟫_ℝ - G.detectorCenter p) -
      pixelWeight G.deltaS (⟪x, radonDir φ⟫_ℝ - G.detectorCenter p)
  have hK_cont : ∀ i j p, Continuous (K i j p) := fun i j p ↦
    continuous_const.sub ((continuous_pixelWeight G.deltaS).comp
      ((continuous_id.inner continuous_const).sub continuous_const))
  have hK_lip : ∀ i j p, ∀ x ∈ pixelSquare G.nx i j,
      |K i j p x| ≤ G.deltaX / (Real.sqrt 2 * G.deltaS ^ 2) := by
    intro i j p x hx
    have h1 := abs_pixelWeight_sub_le G.deltaS
      (⟪pixelCenter G.nx i j, radonDir φ⟫_ℝ - G.detectorCenter p)
      (⟪x, radonDir φ⟫_ℝ - G.detectorCenter p)
    have h2 : |⟪pixelCenter G.nx i j, radonDir φ⟫_ℝ - G.detectorCenter p -
        (⟪x, radonDir φ⟫_ℝ - G.detectorCenter p)| ≤ G.deltaX / Real.sqrt 2 := by
      rw [show ⟪pixelCenter G.nx i j, radonDir φ⟫_ℝ - G.detectorCenter p -
          (⟪x, radonDir φ⟫_ℝ - G.detectorCenter p) =
          -⟪x - pixelCenter G.nx i j, radonDir φ⟫_ℝ by rw [inner_sub_left]; ring, abs_neg]
      calc
        |⟪x - pixelCenter G.nx i j, radonDir φ⟫_ℝ|
          ≤ ‖x - pixelCenter G.nx i j‖ * ‖radonDir φ‖ := abs_real_inner_le_norm _ _
        _ = ‖x - pixelCenter G.nx i j‖ := by rw [norm_radonDir, mul_one]
        _ ≤ G.deltaX / Real.sqrt 2 := by
            rw [LimitedAngleGrid.deltaX_def]; exact norm_sub_pixelCenter_le G.nx_pos i j hx
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
  have hwf_int : ∀ p : Fin G.ns, Integrable (fun x ↦
      pixelWeight G.deltaS (⟪x, radonDir φ⟫_ℝ - G.detectorCenter p) * f₀ x) volume := fun p ↦
    hf1.bdd_mul (c := 1 / G.deltaS) (((continuous_pixelWeight G.deltaS).comp
      ((continuous_id.inner continuous_const).sub continuous_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (pixelWeight_nonneg _ _)]; exact pixelWeight_le_inv hδs _)
  have hc_sum : ∀ p : Fin G.ns, c p = ∑ i : Fin G.nx, ∑ j : Fin G.nx,
      ∫ x in pixelSquare G.nx i j,
        pixelWeight G.deltaS (⟪x, radonDir φ⟫_ℝ - G.detectorCenter p) * f₀ x := by
    intro p
    dsimp only [c, h, f₀]
    rw [← integral_pixelWeight_mul_eq_radon G hf q p]
    have hsupp_cube : ∀ x ∉ radonUnitCube,
        pixelWeight G.deltaS (⟪x, radonDir φ⟫_ℝ - G.detectorCenter p) * f₀ x = 0 := by
      intro x hx
      have hx' : x ∉ radonSpatialDomain := fun h ↦ hx (radonSpatialDomain_subset_unitCube h)
      simp [f₀, Set.indicator_of_notMem hx']
    have hU : (⋃ ij : Fin G.nx × Fin G.nx, pixelSquare G.nx ij.1 ij.2) = radonUnitCube := by
      rw [← iUnion_pixelSquare G.nx_pos]; ext x; simp [Prod.exists]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_cube, ← hU,
      integral_iUnion_ae (s := fun ij : Fin G.nx × Fin G.nx ↦ pixelSquare G.nx ij.1 ij.2)
        (fun ij ↦ (measurableSet_pixelSquare G.nx ij.1 ij.2).nullMeasurableSet)
        (fun ij₁ ij₂ hne ↦ aeDisjoint_pixelSquare G.nx_pos hne)
        (by rw [hU]; exact (hwf_int p).integrableOn),
      tsum_fintype, Fintype.sum_prod_type]
  have hdiff_rep : ∀ p : Fin G.ns,
      d p - c p = ∑ ij : Fin G.nx × Fin G.nx, ∫ x in pixelSquare G.nx ij.1 ij.2,
        K ij.1 ij.2 p x * f₀ x := by
    intro p
    rw [Fintype.sum_prod_type]
    dsimp only [d]; rw [hc_sum p, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_const_mul, ← integral_sub (hf1.integrableOn.const_mul _)
      (hwf_int p).integrableOn]
    congr 1 with x; dsimp only [K]; ring
  set R : ℝ := G.deltaS + G.deltaX / Real.sqrt 2
  have hR_pos : 0 < R := by positivity
  have hK_zero_outside : ∀ (p : Fin G.ns) (ij : Fin G.nx × Fin G.nx),
      ij ∉ activeStripPixels G q (G.detectorCenter p) R →
      ∀ x ∈ pixelSquare G.nx ij.1 ij.2, K ij.1 ij.2 p x = 0 := by
    intro p ij hij x hx
    rw [mem_activeStripPixels_iff, not_lt] at hij
    have hnn_dx : (0 : ℝ) ≤ G.deltaX / Real.sqrt 2 := by positivity
    have h1 : pixelWeight G.deltaS
        (⟪pixelCenter G.nx ij.1 ij.2, radonDir φ⟫_ℝ - G.detectorCenter p) = 0 :=
      (pixelWeight_eq_zero_iff hδs _).mpr (by linarith)
    have hdist : |⟪x, radonDir φ⟫_ℝ - ⟪pixelCenter G.nx ij.1 ij.2, radonDir φ⟫_ℝ| ≤
        G.deltaX / Real.sqrt 2 := by
      rw [← inner_sub_left, LimitedAngleGrid.deltaX_def]
      exact (abs_real_inner_le_norm _ _).trans
        (by rw [norm_radonDir, mul_one]; exact norm_sub_pixelCenter_le G.nx_pos ij.1 ij.2 hx)
    have h2 : pixelWeight G.deltaS (⟪x, radonDir φ⟫_ℝ - G.detectorCenter p) = 0 := by
      refine (pixelWeight_eq_zero_iff hδs _).mpr ?_
      have htri := abs_sub_abs_le_abs_sub
        (⟪pixelCenter G.nx ij.1 ij.2, radonDir φ⟫_ℝ - G.detectorCenter p)
        (⟪pixelCenter G.nx ij.1 ij.2, radonDir φ⟫_ℝ - ⟪x, radonDir φ⟫_ℝ)
      rw [show ⟪pixelCenter G.nx ij.1 ij.2, radonDir φ⟫_ℝ - G.detectorCenter p -
          (⟪pixelCenter G.nx ij.1 ij.2, radonDir φ⟫_ℝ - ⟪x, radonDir φ⟫_ℝ) =
          ⟪x, radonDir φ⟫_ℝ - G.detectorCenter p by ring,
        abs_sub_comm ⟪pixelCenter G.nx ij.1 ij.2, radonDir φ⟫_ℝ ⟪x, radonDir φ⟫_ℝ] at htri
      dsimp only [R, φ] at hij hdist htri ⊢
      linarith
    dsimp only [K]; rw [h1, h2, sub_self]
  set L : ℝ := G.deltaX / (Real.sqrt 2 * G.deltaS ^ 2)
  have hL_pos : 0 < L := by positivity
  have hK_bdd : ∀ i j p, ∀ᵐ x ∂volume, ‖|K i j p x|‖ ≤ 2 / G.deltaS := fun i j p ↦
    Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (pixelWeight_nonneg _ _), abs_of_nonneg (pixelWeight_nonneg _ _)]
      have hb1 := pixelWeight_le_inv hδs (⟪pixelCenter G.nx i j, radonDir φ⟫_ℝ -
        G.detectorCenter p)
      have hb2 := pixelWeight_le_inv hδs (⟪x, radonDir φ⟫_ℝ - G.detectorCenter p)
      linarith [show 1 / G.deltaS + 1 / G.deltaS = 2 / G.deltaS by ring]
  have hKf2_int : ∀ i j p, IntegrableOn (fun x ↦ |K i j p x| * f₀ x ^ 2)
      (pixelSquare G.nx i j) volume := fun i j p ↦
    (hf2.bdd_mul (hK_cont i j p).abs.aestronglyMeasurable (hK_bdd i j p)).integrableOn
  have hcell_cs : ∀ p (ij : Fin G.nx × Fin G.nx),
      |∫ x in pixelSquare G.nx ij.1 ij.2, K ij.1 ij.2 p x * f₀ x| ≤
        Real.sqrt (G.deltaX ^ 2 * L) *
          Real.sqrt (∫ x in pixelSquare G.nx ij.1 ij.2, |K ij.1 ij.2 p x| * f₀ x ^ 2) := by
    intro p ij
    set sqS := pixelSquare G.nx ij.1 ij.2
    have hvol_lt : volume sqS < ⊤ := by
      rw [volume_pixelSquare G.nx_pos]; exact ENNReal.ofReal_lt_top
    have hw_int : IntegrableOn (fun x ↦ |K ij.1 ij.2 p x|) sqS volume :=
      (integrableOn_const (hs := hvol_lt.ne) (C := 2 / G.deltaS)).mono'
        (hK_cont ij.1 ij.2 p).abs.aestronglyMeasurable.restrict
        (ae_restrict_of_ae (hK_bdd ij.1 ij.2 p))
    have hwg_int : IntegrableOn (fun x ↦ |K ij.1 ij.2 p x| * |f₀ x|) sqS volume :=
      (hf1.norm.bdd_mul (hK_cont ij.1 ij.2 p).abs.aestronglyMeasurable
        (hK_bdd ij.1 ij.2 p)).integrableOn
    have h1 : |∫ x in sqS, K ij.1 ij.2 p x * f₀ x| ≤ ∫ x in sqS, |K ij.1 ij.2 p x| * |f₀ x| := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (μ := volume.restrict sqS) (fun x ↦ K ij.1 ij.2 p x * f₀ x)
    have hwg2_int : Integrable (fun x ↦ |K ij.1 ij.2 p x| * |f₀ x| ^ 2) (volume.restrict sqS) :=
      (hKf2_int ij.1 ij.2 p).congr_fun (fun x _ ↦ by dsimp only; rw [sq_abs])
        (measurableSet_pixelSquare G.nx ij.1 ij.2)
    have hcs := sq_integral_mul_le_of_nonneg (μ := volume.restrict sqS)
      (g := fun x ↦ |f₀ x|) (fun _ ↦ abs_nonneg _) hw_int hwg_int hwg2_int
    have hw_le : (∫ x in sqS, |K ij.1 ij.2 p x|) ≤ G.deltaX ^ 2 * L := by
      refine (setIntegral_mono_on hw_int (integrableOn_const (hs := hvol_lt.ne))
        (measurableSet_pixelSquare G.nx ij.1 ij.2) (hK_lip ij.1 ij.2 p)).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_pixelSquare G.nx_pos,
        ENNReal.toReal_ofReal (sq_nonneg _), LimitedAngleGrid.deltaX_def]
    refine h1.trans ((sq_le_sq₀ (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by positivity)).mp ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    have hcs' : (∫ x in sqS, |K ij.1 ij.2 p x| * |f₀ x|) ^ 2 ≤
        (G.deltaX ^ 2 * L) * (∫ x in sqS, |K ij.1 ij.2 p x| * f₀ x ^ 2) := by
      have hrew_r : (∫ x in sqS, |K ij.1 ij.2 p x| * |f₀ x| ^ 2) =
          ∫ x in sqS, |K ij.1 ij.2 p x| * f₀ x ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [sq_abs])
      rw [← hrew_r]
      exact hcs.trans (mul_le_mul_of_nonneg_right hw_le
        (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
    exact hcs'
  have hstrip_area : ∀ p : Fin G.ns,
      ((activeStripPixels G q (G.detectorCenter p) R).card : ℝ) * G.deltaX ^ 2 ≤
        6 * (G.deltaS + G.deltaX) := fun p ↦ by
    have hcard : ((activeStripPixels G q (G.detectorCenter p) R).card : ℝ) ≤
        (G.nx : ℝ) * ((Nat.floor (2 * Real.sqrt 2 * R / G.deltaX) : ℝ) + 1) := by
      exact_mod_cast card_pixelCenter_strip_le G q (G.detectorCenter p) hR_pos
    have hfl : (Nat.floor (2 * Real.sqrt 2 * R / G.deltaX) : ℝ) ≤ 2 * Real.sqrt 2 * R / G.deltaX :=
      Nat.floor_le (by positivity)
    have hnx_mul : (G.nx : ℝ) * G.deltaX = 2 := by
      rw [LimitedAngleGrid.deltaX_def, gridStep_def,
        mul_div_cancel₀ _ (Nat.cast_pos.mpr G.nx_pos).ne']
    have hs2 : 4 * Real.sqrt 2 ≤ 6 := (sq_le_sq₀ (by positivity) (by norm_num)).mp
      (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num)
    have hR_exp : 2 * Real.sqrt 2 * R = 2 * Real.sqrt 2 * G.deltaS + 2 * G.deltaX := by
      dsimp only [R]; rw [mul_add, mul_div_assoc']; congr 1
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
    calc
      ((activeStripPixels G q (G.detectorCenter p) R).card : ℝ) * G.deltaX ^ 2
        ≤ (G.nx : ℝ) * (2 * Real.sqrt 2 * R / G.deltaX + 1) * G.deltaX ^ 2 :=
          mul_le_mul_of_nonneg_right
            ((hcard).trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))
            (sq_nonneg _)
      _ = ((G.nx : ℝ) * G.deltaX) * (2 * Real.sqrt 2 * R + G.deltaX) := by
          have hne : G.deltaX ≠ 0 := hδx.ne'; field_simp
      _ = 4 * Real.sqrt 2 * G.deltaS + 6 * G.deltaX := by rw [hnx_mul, hR_exp]; ring
      _ ≤ 6 * (G.deltaS + G.deltaX) := by nlinarith
  have hrow_cs : ∀ p : Fin G.ns,
      (d p - c p) ^ 2 ≤
        (6 * (G.deltaS + G.deltaX) * L) *
          ∑ ij : Fin G.nx × Fin G.nx, ∫ x in pixelSquare G.nx ij.1 ij.2,
            |K ij.1 ij.2 p x| * f₀ x ^ 2 := by
    intro p
    let S := activeStripPixels G q (G.detectorCenter p) R
    have hrep_S : d p - c p = ∑ ij ∈ S, ∫ x in pixelSquare G.nx ij.1 ij.2,
        K ij.1 ij.2 p x * f₀ x := by
      rw [hdiff_rep p]; symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ij _ hij ↦ ?_
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        by rw [hK_zero_outside p ij hij x hx, zero_mul]
    rw [hrep_S]
    have habs_sum : |∑ ij ∈ S, ∫ x in pixelSquare G.nx ij.1 ij.2, K ij.1 ij.2 p x * f₀ x| ≤
        ∑ ij ∈ S, Real.sqrt (G.deltaX ^ 2 * L) *
          Real.sqrt (∫ x in pixelSquare G.nx ij.1 ij.2, |K ij.1 ij.2 p x| * f₀ x ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ ↦ hcell_cs p ij)
    have hsq1 : (∑ ij ∈ S, ∫ x in pixelSquare G.nx ij.1 ij.2, K ij.1 ij.2 p x * f₀ x) ^ 2 ≤
        (∑ ij ∈ S, Real.sqrt (G.deltaX ^ 2 * L) ^ 2) *
          ∑ ij ∈ S, Real.sqrt (∫ x in pixelSquare G.nx ij.1 ij.2,
            |K ij.1 ij.2 p x| * f₀ x ^ 2) ^ 2 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs_sum 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq S _ _)
    refine hsq1.trans ?_
    have hl1 : (∑ _ij ∈ S, Real.sqrt (G.deltaX ^ 2 * L) ^ 2) ≤ 6 * (G.deltaS + G.deltaX) * L := by
      rw [Finset.sum_const, nsmul_eq_mul, Real.sq_sqrt (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hstrip_area p) hL_pos.le
    have hl2 : (∑ ij ∈ S, Real.sqrt (∫ x in pixelSquare G.nx ij.1 ij.2,
          |K ij.1 ij.2 p x| * f₀ x ^ 2) ^ 2) ≤
        ∑ ij : Fin G.nx × Fin G.nx, ∫ x in pixelSquare G.nx ij.1 ij.2,
          |K ij.1 ij.2 p x| * f₀ x ^ 2 := by
      have hsimp : ∀ ij : Fin G.nx × Fin G.nx,
          Real.sqrt (∫ x in pixelSquare G.nx ij.1 ij.2, |K ij.1 ij.2 p x| * f₀ x ^ 2) ^ 2 =
            ∫ x in pixelSquare G.nx ij.1 ij.2, |K ij.1 ij.2 p x| * f₀ x ^ 2 := fun ij ↦
        Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
      simp_rw [hsimp]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
    exact mul_le_mul hl1 hl2
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hsum_K_le : ∀ (ij : Fin G.nx × Fin G.nx), ∀ x ∈ pixelSquare G.nx ij.1 ij.2,
      (∑ p : Fin G.ns, |K ij.1 ij.2 p x|) ≤ 4 * L := by
    intro ij x hx
    classical
    let U := activePixelDetectors G ⟪pixelCenter G.nx ij.1 ij.2, radonDir φ⟫_ℝ ∪
      activePixelDetectors G ⟪x, radonDir φ⟫_ℝ
    have hsub : (∑ p : Fin G.ns, |K ij.1 ij.2 p x|) = ∑ p ∈ U, |K ij.1 ij.2 p x| := by
      symm; refine Finset.sum_subset (Finset.subset_univ U) fun p _ hp ↦ ?_
      rw [Finset.mem_union, not_or, mem_activePixelDetectors_iff,
        mem_activePixelDetectors_iff, not_not, not_not] at hp
      dsimp only [K]; rw [hp.1, hp.2, sub_self, abs_zero]
    have hU_card : (U.card : ℝ) ≤ 4 := by
      have hc : U.card ≤ 4 := (Finset.card_union_le _ _).trans
        (Nat.add_le_add (card_activePixelDetectors_le_two G _)
          (card_activePixelDetectors_le_two G _))
      exact_mod_cast hc
    rw [hsub]
    exact (Finset.sum_le_card_nsmul U _ L fun p _ ↦ hK_lip ij.1 ij.2 p x hx).trans
      (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hU_card hL_pos.le)
  calc
    (∑ p : Fin G.ns, G.deltaS * (d p - c p) ^ 2)
      ≤ ∑ p : Fin G.ns, G.deltaS * ((6 * (G.deltaS + G.deltaX) * L) *
          ∑ ij : Fin G.nx × Fin G.nx, ∫ x in pixelSquare G.nx ij.1 ij.2,
            |K ij.1 ij.2 p x| * f₀ x ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hrow_cs p) hδs.le
    _ = G.deltaS * (6 * (G.deltaS + G.deltaX) * L) *
          ∑ ij : Fin G.nx × Fin G.nx, ∫ x in pixelSquare G.nx ij.1 ij.2,
            (∑ p : Fin G.ns, |K ij.1 ij.2 p x|) * f₀ x ^ 2 := by
        simp_rw [← mul_assoc, ← Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [← integral_finsetSum Finset.univ fun p _ ↦ hKf2_int ij.1 ij.2 p]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [Finset.sum_mul])
    _ ≤ G.deltaS * (6 * (G.deltaS + G.deltaX) * L) *
          ∑ ij : Fin G.nx × Fin G.nx, (4 * L) * ∫ x in pixelSquare G.nx ij.1 ij.2, f₀ x ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij _ ↦ ?_) (by positivity)
        rw [← integral_const_mul]
        refine setIntegral_mono_on ?_ (hf2.integrableOn.const_mul _)
          (measurableSet_pixelSquare G.nx ij.1 ij.2) fun x hx ↦
          mul_le_mul_of_nonneg_right (hsum_K_le ij x hx) (sq_nonneg _)
        have heq_fn : (fun x ↦ (∑ p : Fin G.ns, |K ij.1 ij.2 p x|) * f₀ x ^ 2) =
            fun x ↦ ∑ p : Fin G.ns, |K ij.1 ij.2 p x| * f₀ x ^ 2 := by
          ext x; rw [Finset.sum_mul]
        rw [heq_fn]; exact integrable_finsetSum Finset.univ fun p _ ↦ hKf2_int ij.1 ij.2 p
    _ = 12 * (1 + G.deltaX / G.deltaS) * (G.deltaX / G.deltaS) ^ 2 *
          ∫ x in radonSpatialDomain, (f x) ^ 2 := by
        rw [← Finset.mul_sum]
        have hsum_f0 : (∑ ij : Fin G.nx × Fin G.nx,
            ∫ x in pixelSquare G.nx ij.1 ij.2, f₀ x ^ 2) =
            ∫ x in radonSpatialDomain, (f x) ^ 2 := by
          symm
          have hU : (⋃ ij : Fin G.nx × Fin G.nx, pixelSquare G.nx ij.1 ij.2) = radonUnitCube := by
            rw [← iUnion_pixelSquare G.nx_pos]; ext x; simp [Prod.exists]
          have hind_sq : (fun x ↦ f₀ x ^ 2) =
              Set.indicator radonSpatialDomain (fun x ↦ (f x) ^ 2) := by
            ext x; by_cases hx : x ∈ radonSpatialDomain <;> simp [f₀, hx]
          have hsupp : ∀ x ∉ radonUnitCube, f₀ x ^ 2 = 0 := fun x hx ↦ by
            have hx' : x ∉ radonSpatialDomain := fun h ↦ hx (radonSpatialDomain_subset_unitCube h)
            simp [f₀, Set.indicator_of_notMem hx']
          rw [← integral_indicator measurableSet_radonSpatialDomain, ← hind_sq,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← hU,
            integral_iUnion_ae (s := fun ij : Fin G.nx × Fin G.nx ↦ pixelSquare G.nx ij.1 ij.2)
              (fun ij ↦ (measurableSet_pixelSquare G.nx ij.1 ij.2).nullMeasurableSet)
              (fun ij₁ ij₂ hne ↦ aeDisjoint_pixelSquare G.nx_pos hne)
              (by rw [hU]; exact hf2.integrableOn),
            tsum_fintype]
        rw [hsum_f0]; dsimp only [L]
        have hne_s : G.deltaS ≠ 0 := hδs.ne'
        have hne_2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp; rw [Real.sq_sqrt zero_le_two]; ring

/-- General $L^2((-1, 1))$ slice approximation estimate for the pixel-driven forward Radon
transform: for every $f$ with $\chi_\Omega f \in L^2(\mathbb{R}^2)$ and angle index $q$,
$\|R(\chi_\Omega f)(\phi_q, \cdot) - \mathcal{R}_\delta^{\mathrm{pd}} f(\phi_q, \cdot)\|_{L^2(-1,1)}
\le 4 \left(\sup_{|z| \le \frac{3}{2}\delta_s} M_{R(\chi_\Omega f)(\phi_q, \cdot)}(z) +
\sqrt{1 + \frac{\delta_x}{\delta_s}} \frac{\delta_x}{\delta_s} \|f\|_{L^2(\Omega)}\right)$. -/
theorem pixelRadon_slice_l2_error_le (G : LimitedAngleGrid a b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp (Set.indicator radonSpatialDomain f) 2 volume)
    (q : Fin G.nphi) :
    let h := radonFn (Set.indicator radonSpatialDomain f) (G.phi q)
    let I := Set.Icc (-(3 / 2 * G.deltaS)) (3 / 2 * G.deltaS)
    Real.sqrt (∫ s in Set.Ioo (-1 : ℝ) 1, (h s - pixelRadonFn G f (G.phi q, s)) ^ 2) ≤
      4 * (sSup (sliceModulus h '' I) +
        Real.sqrt (1 + G.deltaX / G.deltaS) * (G.deltaX / G.deltaS) *
          Real.sqrt (∫ x in radonSpatialDomain, (f x) ^ 2)) := by
  dsimp only
  set f₀ := Set.indicator radonSpatialDomain f
  set h := radonFn f₀ (G.phi q)
  set I := Set.Icc (-(3 / 2 * G.deltaS)) (3 / 2 * G.deltaS)
  set c : Fin G.ns → ℝ := fun p ↦ ∫ u : ℝ, pixelWeight G.deltaS (u - G.detectorCenter p) * h u
  set gTilde : ℝ → ℝ := fun s ↦ ∑ p : Fin G.ns, Set.indicator (G.detectorCell p) (fun _ ↦ c p) s
  set u : ℝ → ℝ := fun s ↦ h s - gTilde s
  set v : ℝ → ℝ := fun s ↦ gTilde s - pixelRadonFn G f (G.phi q, s)
  have hδx : 0 < G.deltaX := G.deltaX_pos
  have hδs : 0 < G.deltaS := G.deltaS_pos
  rcases radonFn_indicator_memLp_and_sq_le hf (G.phi q) with ⟨hh1, hh2, _⟩
  have hStep : ∀ w : Fin G.ns → ℝ,
      IntegrableOn (fun s ↦ (∑ p : Fin G.ns, Set.indicator (G.detectorCell p)
        (fun _ ↦ w p) s) ^ 2) (Set.Ioo (-1 : ℝ) 1) volume ∧
      IntegrableOn (fun s ↦ ∑ p : Fin G.ns, Set.indicator (G.detectorCell p)
        (fun _ ↦ w p) s) (Set.Ioo (-1 : ℝ) 1) volume := fun w ↦ by
    have hIoo_fin : (volume : Measure ℝ) (Set.Ioo (-1 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
    have h1 : IntegrableOn (fun s ↦ ∑ p : Fin G.ns, Set.indicator (G.detectorCell p)
        (fun _ ↦ w p) s) (Set.Ioo (-1 : ℝ) 1) volume :=
      integrable_finsetSum Finset.univ fun p _ ↦
        (integrableOn_const (hs := hIoo_fin)).indicator (G.measurableSet_detectorCell p)
    let B := ∑ p : Fin G.ns, |w p|
    have h2 : IntegrableOn (fun s ↦ (∑ p : Fin G.ns, Set.indicator (G.detectorCell p)
        (fun _ ↦ w p) s) ^ 2) (Set.Ioo (-1 : ℝ) 1) volume :=
      (integrableOn_const (hs := hIoo_fin)
        (C := B ^ 2)).mono' (h1.aestronglyMeasurable.pow 2)
        (Filter.Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine sq_le_sq.mpr ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          dsimp only [B]; rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
          refine Finset.sum_le_sum fun p _ ↦ ?_
          by_cases hs : s ∈ G.detectorCell p <;> simp [hs])
    exact ⟨h2, h1⟩
  have hgT_int := hStep c
  let pS : ℝ → ℝ := fun s ↦ ∑ p : Fin G.ns, Set.indicator (G.detectorCell p)
    (fun _ ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx,
      pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
        ∫ x in pixelSquare G.nx i j, f₀ x) s
  have hpR_eq : Set.EqOn (fun s ↦ pixelRadonFn G f (G.phi q, s)) pS (Set.Ioo (-1 : ℝ) 1) :=
    fun s hs ↦ by
      have hs' : s ∈ Set.Ico (-1 : ℝ) 1 := Set.Ioo_subset_Ico_self hs
      rw [← G.iUnion_detectorCell, Set.mem_iUnion] at hs'
      rcases hs' with ⟨p, hp⟩
      dsimp only [pS]
      rw [pixelRadonFn_phi_eq G f q hp, Finset.sum_eq_single p
        (fun p' _ hne ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (G.pairwise_disjoint_detectorCell hne.symm) hp) _)
        (fun hm ↦ absurd (Finset.mem_univ p) hm), Set.indicator_of_mem hp]
  have hpR_int := hStep (fun p ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx,
    pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
      ∫ x in pixelSquare G.nx i j, f₀ x)
  have hu2 : IntegrableOn (fun s ↦ u s ^ 2) (Set.Ioo (-1 : ℝ) 1) volume := by
    have heq : (fun s ↦ u s ^ 2) = fun s ↦ (h s ^ 2 + gTilde s ^ 2) - 2 * (h s * gTilde s) := by
      ext s; dsimp [u]; ring
    rw [heq]; refine (hh2.integrableOn.add hgT_int.1).sub ((hh2.integrableOn.add hgT_int.1).mono'
      (hh1.integrableOn.aestronglyMeasurable.mul hgT_int.2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_abs (h s), sq_abs (gTilde s), sq_nonneg (|h s| - |gTilde s|)]) |>.const_mul 2)
  have hv2 : IntegrableOn (fun s ↦ v s ^ 2) (Set.Ioo (-1 : ℝ) 1) volume := by
    refine IntegrableOn.congr_fun (f := fun s ↦ (gTilde s - pS s) ^ 2) ?_
      (fun s hs ↦ by dsimp only [v]; congr 2; exact (hpR_eq hs).symm) measurableSet_Ioo
    have heq : (fun s ↦ (gTilde s - pS s) ^ 2) =
        fun s ↦ (gTilde s ^ 2 + pS s ^ 2) - 2 * (gTilde s * pS s) := by ext s; ring
    rw [heq]; exact (hgT_int.1.add hpR_int.1).sub ((hgT_int.1.add hpR_int.1).mono'
      (hgT_int.2.aestronglyMeasurable.mul hpR_int.2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_abs (gTilde s), sq_abs (pS s),
          sq_nonneg (|gTilde s| - |pS s|)]) |>.const_mul 2)
  have huv : IntegrableOn (fun s ↦ u s * v s) (Set.Ioo (-1 : ℝ) 1) volume :=
    (hu2.add hv2).mono'
      ((hh1.integrableOn.aestronglyMeasurable.sub hgT_int.2.aestronglyMeasurable).mul
        (hgT_int.2.aestronglyMeasurable.sub
          (hpR_int.2.aestronglyMeasurable.congr
            ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hpR_eq hs).symm))))
      (Filter.Eventually.of_forall fun s ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_abs (u s), sq_abs (v s), sq_nonneg (|u s| - |v s|)])
  have hsum_uv : ∀ s, h s - pixelRadonFn G f (G.phi q, s) = u s + v s := fun s ↦ by
    dsimp [u, v]; ring
  simp_rw [hsum_uv]
  refine (sqrt_integral_add_sq_le hu2 hv2 huv).trans ?_
  have hA := Real.sqrt_le_sqrt (pixelRadon_slice_partA G hf q)
  have hB := Real.sqrt_le_sqrt (pixelRadon_slice_partB G hf q)
  have hM_nn : 0 ≤ sSup (sliceModulus h '' I) :=
    (sliceModulus_nonneg h 0).trans
      (le_csSup (bddAbove_sliceModulus_radonFn hf (G.phi q) I) ⟨0, ⟨by linarith, by linarith⟩, rfl⟩)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hM_nn] at hA
  rw [Real.sqrt_mul
      (by positivity : 0 ≤ 12 * (1 + G.deltaX / G.deltaS) * (G.deltaX / G.deltaS) ^ 2),
    Real.sqrt_mul (by positivity : 0 ≤ 12 * (1 + G.deltaX / G.deltaS)),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12),
    Real.sqrt_sq (by positivity : 0 ≤ G.deltaX / G.deltaS)] at hB
  have hc3 : Real.sqrt 3 ≤ 4 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hc12 : Real.sqrt 12 ≤ 4 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hF_nn : 0 ≤ Real.sqrt (1 + G.deltaX / G.deltaS) * (G.deltaX / G.deltaS) *
      Real.sqrt (∫ x in radonSpatialDomain, (f x) ^ 2) := by positivity
  nlinarith [hA, hB]

end SliceModulusAndError

end Papers.arxiv_2503_03069
