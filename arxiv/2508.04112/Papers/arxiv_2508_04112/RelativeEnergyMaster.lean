module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04112.RelativeEnergySmoothTest
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Master Weighted Relative Energy and Dafermos Grönwall Estimates

This module defines the weighted quadratic entropy, weighted relative entropy density, and
spatial/initial relative energy functionals on periodic spatial domains `AddCircle L`, proves the
quadratic polarization identity and componentwise `L^\infty(0, T; L^2)` error extraction, and
establishes the master weighted Dafermos relative-energy time-cutoff inequalities and
almost-everywhere Grönwall theorems in both the `L^2`-flux/source and `L^1`-flux/bounded-test-field
regimes.

## Main declarations

* `Papers.«arxiv-2508.04112».weightedQuadraticEntropy`,
  `Papers.«arxiv-2508.04112».weightedRelEntropyDensity`,
  `Papers.«arxiv-2508.04112».weightedRelEntropySpatial`,
  `Papers.«arxiv-2508.04112».weightedRelEntropyInit`: weighted quadratic entropy and
  Dafermos relative energy functionals, polarization identity, nonnegativity, and componentwise
  `linfL2Norm` extraction (`linfL2Norm_sub_le_sqrt_of_ae_weightedRelEntropy_le`).
* `Papers.«arxiv-2508.04112».weightedRelEntropy_time_cutoff_ineq_of_l2`,
  `Papers.«arxiv-2508.04112».weightedRelEntropy_time_cutoff_ineq_of_bounded`,
  `Papers.«arxiv-2508.04112».weightedRelEntropy_gronwall_of_l2`,
  `Papers.«arxiv-2508.04112».weightedRelEntropy_gronwall_of_bounded`,
  `Papers.«arxiv-2508.04112».linfL2Norm_sub_le_of_weightedRelEntropy_l2`,
  `Papers.«arxiv-2508.04112».linfL2Norm_sub_le_of_weightedRelEntropy_bounded`: master
  weighted relative-energy time-cutoff inequalities and almost-everywhere Grönwall estimates (`L^2`
  and `L^1`/bounded test cases).

## Source correspondence

* Section 1, Section 2.1, Section 2.2 (Theorem 2.1), and Section 3 (Theorems 3.2, 3.3, 3.5, and
  3.7): rigorous Dafermos relative-energy framework comparing a
  periodic weak entropy solution `q` against a smooth or Sobolev-regular approximate state `qBar`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal NNReal ContDiff

namespace Papers.arxiv_2508_04112

section WeightedRelativeEnergy

/-- Pointwise weighted quadratic entropy `(1/2) ∑ j, w j * (q j)^2`. -/
def weightedQuadraticEntropy {N : ℕ} (w : Fin N → ℝ) (q : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (w j / 2) * (q j) ^ 2

theorem weightedQuadraticEntropy_def {N : ℕ} (w q : Fin N → ℝ) :
    weightedQuadraticEntropy w q = ∑ j : Fin N, (w j / 2) * (q j) ^ 2 := by rfl

@[simp]
theorem weightedQuadraticEntropy_apply {N : ℕ} (w q : Fin N → ℝ) :
    weightedQuadraticEntropy w q = ∑ j : Fin N, (w j / 2) * (q j) ^ 2 := by rfl

/-- Pointwise weighted quadratic relative energy density
`(1/2) ∑ j, w j * (q j - qBar j)^2`. -/
def weightedRelEntropyDensity {N : ℕ} (w : Fin N → ℝ) (q qBar : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (w j / 2) * (q j - qBar j) ^ 2

theorem weightedRelEntropyDensity_def {N : ℕ} (w q qBar : Fin N → ℝ) :
    weightedRelEntropyDensity w q qBar = ∑ j : Fin N, (w j / 2) * (q j - qBar j) ^ 2 := by rfl

@[simp]
theorem weightedRelEntropyDensity_apply {N : ℕ} (w q qBar : Fin N → ℝ) :
    weightedRelEntropyDensity w q qBar = ∑ j : Fin N, (w j / 2) * (q j - qBar j) ^ 2 := by rfl

/-- Spatial integral at time `t` of the weighted quadratic relative energy:
`∫_Ω (∑ j, (w j / 2) * (q j t x - qBar j t x)^2) dx`. -/
def weightedRelEntropySpatial {L : ℝ} [Fact (0 < L)] {N : ℕ} (w : Fin N → ℝ)
    (q qBar : Fin N → ℝ → AddCircle L → ℝ) (t : ℝ) : ℝ :=
  ∫ x : AddCircle L, weightedRelEntropyDensity w (fun j ↦ q j t x) (fun j ↦ qBar j t x)

theorem weightedRelEntropySpatial_def {L : ℝ} [Fact (0 < L)] {N : ℕ} (w : Fin N → ℝ)
    (q qBar : Fin N → ℝ → AddCircle L → ℝ) (t : ℝ) :
    weightedRelEntropySpatial w q qBar t =
      ∫ x : AddCircle L, weightedRelEntropyDensity w (fun j ↦ q j t x) (fun j ↦ qBar j t x) := by
  rfl

/-- Spatial integral of the weighted quadratic relative energy at initial time `t = 0`:
`∫_Ω (∑ j, (w j / 2) * (qInit j x - qBarInit j x)^2) dx`. -/
def weightedRelEntropyInit {L : ℝ} [Fact (0 < L)] {N : ℕ} (w : Fin N → ℝ)
    (qInit qBarInit : Fin N → AddCircle L → ℝ) : ℝ :=
  ∫ x : AddCircle L, weightedRelEntropyDensity w (fun j ↦ qInit j x) (fun j ↦ qBarInit j x)

theorem weightedRelEntropyInit_def {L : ℝ} [Fact (0 < L)] {N : ℕ} (w : Fin N → ℝ)
    (qInit qBarInit : Fin N → AddCircle L → ℝ) :
    weightedRelEntropyInit w qInit qBarInit =
      ∫ x : AddCircle L, weightedRelEntropyDensity w (fun j ↦ qInit j x) (fun j ↦ qBarInit j x) :=
  by rfl

/-- Pointwise quadratic polarization identity for weighted relative entropy:
`∑ j, (w j / 2) (a j - b j)^2 = ∑ j, (w j / 2) (a j)^2 - ∑ j, w j * a j * b j`
`+ ∑ j, (w j / 2) (b j)^2`. -/
theorem weightedRelEntropyDensity_polarization {N : ℕ} (w a b : Fin N → ℝ) :
    weightedRelEntropyDensity w a b =
      weightedQuadraticEntropy w a - (∑ j : Fin N, w j * a j * b j) +
        weightedQuadraticEntropy w b := by
  simp only [weightedRelEntropyDensity_apply, weightedQuadraticEntropy_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem weightedRelEntropyDensity_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j)
    (a b : Fin N → ℝ) : 0 ≤ weightedRelEntropyDensity w a b :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (hw j) zero_le_two) (sq_nonneg _)

theorem weightedRelEntropySpatial_nonneg {L : ℝ} [Fact (0 < L)] {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ j, 0 ≤ w j) (q qBar : Fin N → ℝ → AddCircle L → ℝ) (t : ℝ) :
    0 ≤ weightedRelEntropySpatial w q qBar t := by
  rw [weightedRelEntropySpatial_def]
  exact integral_nonneg fun _ ↦ weightedRelEntropyDensity_nonneg hw _ _

theorem weightedRelEntropyInit_nonneg {L : ℝ} [Fact (0 < L)] {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ j, 0 ≤ w j) (qInit qBarInit : Fin N → AddCircle L → ℝ) :
    0 ≤ weightedRelEntropyInit w qInit qBarInit := by
  rw [weightedRelEntropyInit_def]
  exact integral_nonneg fun _ ↦ weightedRelEntropyDensity_nonneg hw _ _

/-- Componentwise `L^\infty(0, T; L^2(AddCircle L))` error extraction from an almost-everywhere
weighted relative energy bound `weightedRelEntropySpatial w q qBar t ≤ B`: for every `j` with
`0 < w j`, `linfL2Norm T (q j - qBar j) ≤ Real.sqrt (2 * B / w j)`. -/
theorem linfL2Norm_sub_le_sqrt_of_ae_weightedRelEntropy_le {L T B : ℝ} [Fact (0 < L)] {N : ℕ}
    {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) (hB : 0 ≤ B)
    {q qBar : Fin N → ℝ → AddCircle L → ℝ}
    (hq : ∀ j, MemLinfL2 T (q j)) (hqBar : ∀ j, MemLinfL2 T (qBar j))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), weightedRelEntropySpatial w q qBar t ≤ B)
    {j : Fin N} (hwj : 0 < w j) :
    MemLinfL2 T (fun t x ↦ q j t x - qBar j t x) ∧
      linfL2Norm T (fun t x ↦ q j t x - qBar j t x) ≤ Real.sqrt (2 * B / w j) := by
  have hdiff_mem : ∀ i : Fin N, MemLinfL2 T (fun t x ↦ q i t x - qBar i t x) := fun i ↦
    memLinfL2_sub (hq i) (hqBar i)
  have h_ae_memLp : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ i : Fin N, MemLp (fun x : AddCircle L ↦ q i t x - qBar i t x) 2 volume := by
    rw [ae_all_iff]; intro i
    filter_upwards [(hdiff_mem i).ae_memLp_two] with t ht using ht.1
  have h_ae_sq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x : AddCircle L ↦ (q j t x - qBar j t x) ^ 2) volume ∧
        ∫ x : AddCircle L, (q j t x - qBar j t x) ^ 2 ≤ (Real.sqrt (2 * B / w j)) ^ 2 := by
    filter_upwards [hae, h_ae_memLp] with t hBt hlp
    refine ⟨(hlp j).integrable_sq, ?_⟩
    have hpt_le : (w j / 2) * ∫ x : AddCircle L, (q j t x - qBar j t x) ^ 2 ≤
        weightedRelEntropySpatial w q qBar t := by
      rw [weightedRelEntropySpatial_def, ← integral_const_mul]
      refine integral_mono ((hlp j).integrable_sq.const_mul _)
        (integrable_finsetSum _ fun i _ ↦ (hlp i).integrable_sq.const_mul (w i / 2)) fun x ↦
        Finset.single_le_sum (f := fun i : Fin N ↦ (w i / 2) * (q i t x - qBar i t x) ^ 2)
          (fun i _ ↦ mul_nonneg (div_nonneg (hw i) zero_le_two) (sq_nonneg _)) (Finset.mem_univ j)
    have hdiv : ∫ x : AddCircle L, (q j t x - qBar j t x) ^ 2 ≤ 2 * B / w j := by
      have := (le_div_iff₀' (half_pos hwj)).mpr (hpt_le.trans hBt)
      simpa only [div_div_eq_mul_div, mul_comm B 2] using this
    rwa [Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hB) hwj.le)]
  exact ⟨hdiff_mem j, linfL2Norm_le_of_ae_integral_sq_le (hdiff_mem j).aestronglyMeasurable
    (Real.sqrt_nonneg _) h_ae_sq⟩

private lemma prod_restrict_Ioo_subset {L T₁ T : ℝ} [Fact (0 < L)] (hT₁T : T₁ ≤ T) :
    ((volume.restrict (Ioo 0 T₁)).prod (volume : Measure (AddCircle L))) ≤
      ((volume.restrict (Ioo 0 T)).prod volume) :=
  Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hT₁T) le_rfl) le_rfl

private lemma integrable_weightedRelEntropySpatial {L T : ℝ} [Fact (0 < L)] {N : ℕ}
    (w : Fin N → ℝ) {q qBar : Fin N → ℝ → AddCircle L → ℝ}
    (hq : ∀ j, MemLp (Function.uncurry (q j)) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hqBar : ∀ j, MemLp (Function.uncurry (qBar j)) 2
      ((volume.restrict (Ioo 0 T)).prod volume)) :
    IntegrableOn (weightedRelEntropySpatial w q qBar) (Ioo 0 T) volume :=
  (integrable_finsetSum _ fun j _ ↦ ((hq j).sub (hqBar j)).integrable_sq.const_mul
    (w j / 2)).integral_prod_left

private lemma relEntropy_time_cutoff_combine {L T : ℝ} [Fact (0 < L)] {N : ℕ} (hT : 0 < T)
    (w : Fin N → ℝ)
    {F S : Fin N → (Fin N → ℝ) → ℝ} {ψ D : (Fin N → ℝ) → ℝ}
    {qInit : Fin N → AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ}
    (hq : IsPeriodicEntropySolution L T F S (weightedQuadraticEntropy w) ψ D qInit q)
    {qBar qBart qBarx : Fin N → ℝ → AddCircle L → ℝ} {qBarInit : Fin N → AddCircle L → ℝ}
    (hqBar : ∀ j : Fin N, IsSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j))
    (h_bal : ∀ j : Fin N, ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
          ((deriv θ t * qBar j t x + θ t * qBart j t x) * q j t x +
            (θ t * qBarx j t x) * F j (fun i ↦ q i t x))) -
        (∫ x : AddCircle L, (θ 0 * qBarInit j x) * qInit j x) =
        ∫ t in Ioo 0 T, ∫ x : AddCircle L, (θ t * qBar j t x) * S j (fun i ↦ q i t x))
    (h_int_split : ∀ j : Fin N, ∀ T₁ : ℝ, T₁ ≤ T → ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      (∀ t ≥ T₁, θ t = 0) →
      Integrable (fun z : ℝ × AddCircle L ↦
        (θ z.1 * qBarx j z.1 z.2) * F j (fun i ↦ q i z.1 z.2))
        ((volume.restrict (Ioo 0 T₁)).prod volume) ∧
      Integrable (fun z : ℝ × AddCircle L ↦
        (θ z.1 * qBar j z.1 z.2) * S j (fun i ↦ q i z.1 z.2))
        ((volume.restrict (Ioo 0 T₁)).prod volume))
    {G : ℝ → ℝ}
    (hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      (∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, D (fun i ↦ q i t x))) -
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x) +
          (θ t * qBar j t x) * S j (fun i ↦ q i t x)))) +
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, θ t *
        (∫ x : AddCircle L, qBar j t x * qBart j t x))) ≤
        ∫ t in Ioo 0 T, θ t * G t)
    {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) :
    - (∫ t in Ioo 0 T, deriv θ t * weightedRelEntropySpatial w q qBar t) -
      θ 0 * weightedRelEntropyInit w qInit qBarInit ≤
      ∫ t in Ioo 0 T, θ t * G t := by
  obtain ⟨T₁, _, hT₁T, hθ_zero⟩ := exists_cutoff_sub_horizon hT hθ
  let μI : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T₁)).prod volume
  have hθ_cont : Continuous θ := hθ.contDiff.continuous
  have hθ'_cont : Continuous (deriv θ) := hθ.contDiff.continuous_deriv (by simp)
  have hθ_ent := hq.time_cutoff_entropy_ineq hθ
  have h_sum_bal :
      ∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        (deriv θ t * qBar j t x) * q j t x) +
      ∑ j : Fin N, w j * (∫ x : AddCircle L, (θ 0 * qBarInit j x) * qInit j x) =
      - (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x) +
          (θ t * qBar j t x) * S j (fun i ↦ q i t x)))) := by
    have hsplit : ∀ j : Fin N,
        ((∫ t in Ioo 0 T, ∫ x : AddCircle L,
          ((deriv θ t * qBar j t x + θ t * qBart j t x) * q j t x +
            (θ t * qBarx j t x) * F j (fun i ↦ q i t x))) =
        (∫ t in Ioo 0 T, ∫ x : AddCircle L, (deriv θ t * qBar j t x) * q j t x) +
        (∫ t in Ioo 0 T, ∫ x : AddCircle L,
          ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x)))) ∧
        ((∫ t in Ioo 0 T, ∫ x : AddCircle L,
          ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x) +
            (θ t * qBar j t x) * S j (fun i ↦ q i t x))) =
        (∫ t in Ioo 0 T, ∫ x : AddCircle L,
          ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x))) +
        (∫ t in Ioo 0 T, ∫ x : AddCircle L, (θ t * qBar j t x) * S j (fun i ↦ q i t x))) := by
      intro j
      obtain ⟨hi_F, hi_S⟩ := h_int_split j T₁ hT₁T.le θ hθ hθ_zero
      have hq_sub := (hq.memLinfL2 j).memLp_two_prod.mono_measure (prod_restrict_Ioo_subset hT₁T.le)
      have hi1 : Integrable (fun z : ℝ × AddCircle L ↦
          (deriv θ z.1 * qBar j z.1 z.2) * q j z.1 z.2) μI :=
        (memLp_prod_cutoff_mul hT₁T.le hθ'_cont (hqBar j).memLp_val).integrable_mul hq_sub
      have hi2 : Integrable (fun z : ℝ × AddCircle L ↦
          (θ z.1 * qBart j z.1 z.2) * q j z.1 z.2 +
            (θ z.1 * qBarx j z.1 z.2) * F j (fun i ↦ q i z.1 z.2)) μI :=
        ((memLp_prod_cutoff_mul hT₁T.le hθ_cont (hqBar j).memLp_timeDeriv).integrable_mul hq_sub)
          |>.add hi_F
      constructor
      · rw [setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by
              simp [hθ_zero t ht, cutoff_deriv_eq_zero_of_ge hθ hθ_zero ht],
            setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by
              simp [cutoff_deriv_eq_zero_of_ge hθ hθ_zero ht],
            setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by simp [hθ_zero t ht]]
        have hcg : (∫ t in Ioo 0 T₁, ∫ x : AddCircle L,
            ((deriv θ t * qBar j t x + θ t * qBart j t x) * q j t x +
              (θ t * qBarx j t x) * F j (fun i ↦ q i t x))) =
            ∫ z : ℝ × AddCircle L,
              ((deriv θ z.1 * qBar j z.1 z.2) * q j z.1 z.2 +
                ((θ z.1 * qBart j z.1 z.2) * q j z.1 z.2 +
                  (θ z.1 * qBarx j z.1 z.2) * F j (fun i ↦ q i z.1 z.2))) ∂μI := by
          refine Eq.trans ?_ (integral_prod (μ := volume.restrict (Ioo 0 T₁)) (ν := volume) _
            (hi1.add hi2)).symm
          exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
            integral_congr_ae (.of_forall fun x ↦ by dsimp; ring)
        rw [hcg, integral_add hi1 hi2,
          (integral_prod (μ := volume.restrict (Ioo 0 T₁)) (ν := volume) _ hi1).symm,
          (integral_prod (μ := volume.restrict (Ioo 0 T₁)) (ν := volume) _ hi2).symm]
      · rw [setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by simp [hθ_zero t ht],
            setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by simp [hθ_zero t ht],
            setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by simp [hθ_zero t ht]]
        have hcg : (∫ t in Ioo 0 T₁, ∫ x : AddCircle L,
            ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x) +
              (θ t * qBar j t x) * S j (fun i ↦ q i t x))) =
            ∫ z : ℝ × AddCircle L,
              (((θ z.1 * qBart j z.1 z.2) * q j z.1 z.2 +
                (θ z.1 * qBarx j z.1 z.2) * F j (fun i ↦ q i z.1 z.2)) +
                (θ z.1 * qBar j z.1 z.2) * S j (fun i ↦ q i z.1 z.2)) ∂μI :=
          (integral_prod (μ := volume.restrict (Ioo 0 T₁)) (ν := volume) _ (hi2.add hi_S)).symm
        rw [hcg, integral_add hi2 hi_S,
          (integral_prod (μ := volume.restrict (Ioo 0 T₁)) (ν := volume) _ hi2).symm,
          (integral_prod (μ := volume.restrict (Ioo 0 T₁)) (ν := volume) _ hi_S).symm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 := h_bal j θ hθ
    rw [(hsplit j).1] at hj1; rw [(hsplit j).2]
    calc w j * (∫ (t : ℝ) in Ioo 0 T, ∫ (x : AddCircle L), deriv θ t * qBar j t x * q j t x) +
          w j * ∫ (x : AddCircle L), θ 0 * qBarInit j x * qInit j x
      _ = w j * ((∫ (t : ℝ) in Ioo 0 T, ∫ (x : AddCircle L), deriv θ t * qBar j t x * q j t x) +
            ∫ (x : AddCircle L), θ 0 * qBarInit j x * qInit j x) := by ring
      _ = w j * (-((∫ (t : ℝ) in Ioo 0 T, ∫ (x : AddCircle L),
            θ t * qBart j t x * q j t x + θ t * qBarx j t x * F j fun i ↦ q i t x) +
            ∫ (t : ℝ) in Ioo 0 T, ∫ (x : AddCircle L),
              θ t * qBar j t x * S j fun i ↦ q i t x)) := by congr 1; linarith
      _ = _ := by ring
  have hpol_t :
      - (∫ t in Ioo 0 T, deriv θ t * weightedRelEntropySpatial w q qBar t) =
        - (∫ t in Ioo 0 T, deriv θ t * (∫ x : AddCircle L,
            weightedQuadraticEntropy w (fun j ↦ q j t x))) +
          (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
            (deriv θ t * qBar j t x) * q j t x)) -
          (∑ j : Fin N, w j * (∫ t in Ioo 0 T, deriv θ t *
            (∫ x : AddCircle L, (qBar j t x) ^ 2 / 2))) := by
    have hi_eta : Integrable (fun z : ℝ × AddCircle L ↦
        deriv θ z.1 * weightedQuadraticEntropy w (fun j ↦ q j z.1 z.2)) μI :=
      integrable_prod_cutoff_mul hT₁T.le hθ'_cont hq.integrable_entropy
    have hi_cross : ∀ j : Fin N, Integrable (fun z : ℝ × AddCircle L ↦
        w j * ((deriv θ z.1 * qBar j z.1 z.2) * q j z.1 z.2)) μI := fun j ↦
      ((memLp_prod_cutoff_mul hT₁T.le hθ'_cont (hqBar j).memLp_val).integrable_mul
        ((hq.memLinfL2 j).memLp_two_prod.mono_measure
          (prod_restrict_Ioo_subset hT₁T.le))).const_mul _
    have hi_bar : ∀ j : Fin N, Integrable (fun z : ℝ × AddCircle L ↦
        w j * (deriv θ z.1 * ((qBar j z.1 z.2) ^ 2 / 2))) μI := fun j ↦
      ((((memLp_prod_cutoff_mul hT₁T.le hθ'_cont (hqBar j).memLp_val).integrable_mul
        ((hqBar j).memLp_val.mono_measure (prod_restrict_Ioo_subset hT₁T.le))).div_const 2).congr
        (.of_forall fun z ↦ by dsimp [Function.uncurry]; ring)).const_mul _
    rw [setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by
          rw [cutoff_deriv_eq_zero_of_ge hθ hθ_zero ht, zero_mul],
        setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by
          rw [cutoff_deriv_eq_zero_of_ge hθ hθ_zero ht, zero_mul]]
    have hi_rel : Integrable (fun z : ℝ × AddCircle L ↦
        deriv θ z.1 * weightedRelEntropyDensity w (fun j ↦ q j z.1 z.2)
          (fun j ↦ qBar j z.1 z.2)) μI :=
      ((hi_eta.sub (integrable_finsetSum _ fun j _ ↦ hi_cross j)).add
        (integrable_finsetSum _ fun j _ ↦ hi_bar j)).congr (.of_forall fun z ↦ by
          dsimp; rw [weightedRelEntropyDensity_polarization]; simp only [mul_sub, mul_add]
          congr 1
          · congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          · simp only [weightedQuadraticEntropy_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring)
    have heq_t1 : ∫ t in Ioo 0 T₁, deriv θ t * weightedRelEntropySpatial w q qBar t =
        ∫ z : ℝ × AddCircle L, deriv θ z.1 * weightedRelEntropyDensity w
          (fun j ↦ q j z.1 z.2) (fun j ↦ qBar j z.1 z.2) ∂μI := by
      rw [integral_prod _ hi_rel]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        rw [weightedRelEntropySpatial_def, ← integral_const_mul]
    have heq_t2 : ∫ t in Ioo 0 T₁, deriv θ t *
          (∫ x : AddCircle L, weightedQuadraticEntropy w (fun j ↦ q j t x)) =
        ∫ z : ℝ × AddCircle L,
          deriv θ z.1 * weightedQuadraticEntropy w (fun j ↦ q j z.1 z.2) ∂μI := by
      rw [integral_prod _ hi_eta]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [← integral_const_mul]
    have heq_t3 : ∀ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
          (deriv θ t * qBar j t x) * q j t x) =
        ∫ z : ℝ × AddCircle L, w j * ((deriv θ z.1 * qBar j z.1 z.2) * q j z.1 z.2) ∂μI := by
      intro j
      have hi3 : Integrable (fun z : ℝ × AddCircle L ↦
          (deriv θ z.1 * qBar j z.1 z.2) * q j z.1 z.2) μI :=
        (memLp_prod_cutoff_mul hT₁T.le hθ'_cont (hqBar j).memLp_val).integrable_mul
          ((hq.memLinfL2 j).memLp_two_prod.mono_measure (prod_restrict_Ioo_subset hT₁T.le))
      rw [setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by
            simp [cutoff_deriv_eq_zero_of_ge hθ hθ_zero ht],
          ← integral_const_mul]
      refine Eq.trans ?_ (integral_prod (μ := volume.restrict (Ioo 0 T₁)) (ν := volume)
        (fun z : ℝ × AddCircle L ↦ w j * ((deriv θ z.1 * qBar j z.1 z.2) * q j z.1 z.2))
        (hi3.const_mul (w j))).symm
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [← integral_const_mul]
    have heq_t4 : ∀ j : Fin N, w j * (∫ t in Ioo 0 T, deriv θ t *
          (∫ x : AddCircle L, (qBar j t x) ^ 2 / 2)) =
        ∫ z : ℝ × AddCircle L, w j * (deriv θ z.1 * ((qBar j z.1 z.2) ^ 2 / 2)) ∂μI := by
      intro j
      have hi0 : Integrable (fun z : ℝ × AddCircle L ↦
          deriv θ z.1 * ((qBar j z.1 z.2) ^ 2 / 2)) μI :=
        (((memLp_prod_cutoff_mul hT₁T.le hθ'_cont (hqBar j).memLp_val).integrable_mul
          ((hqBar j).memLp_val.mono_measure (prod_restrict_Ioo_subset hT₁T.le))).div_const 2).congr
          (.of_forall fun z ↦ by dsimp [Function.uncurry]; ring)
      rw [setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by
            rw [cutoff_deriv_eq_zero_of_ge hθ hθ_zero ht, zero_mul],
          ← integral_const_mul]
      refine Eq.trans ?_ (integral_prod (μ := volume.restrict (Ioo 0 T₁)) (ν := volume)
        (fun z : ℝ × AddCircle L ↦ w j * (deriv θ z.1 * ((qBar j z.1 z.2) ^ 2 / 2)))
        (hi0.const_mul (w j))).symm
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        rw [← integral_const_mul, ← integral_const_mul]
    simp_rw [heq_t1, heq_t2, heq_t3, heq_t4]
    have hi_cross_sum := integrable_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦ hi_cross j
    have hi_bar_sum := integrable_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦ hi_bar j
    rw [← integral_finsetSum _ (fun j _ ↦ hi_cross j),
      ← integral_finsetSum _ (fun j _ ↦ hi_bar j)]
    have hadd := integral_add (hi_eta.sub hi_cross_sum) hi_bar_sum
    have hsub := integral_sub hi_eta hi_cross_sum
    have hcong : ∫ z : ℝ × AddCircle L,
        deriv θ z.1 * weightedRelEntropyDensity w (fun j ↦ q j z.1 z.2)
          (fun j ↦ qBar j z.1 z.2) ∂μI =
        ∫ z : ℝ × AddCircle L,
          ((deriv θ z.1 * weightedQuadraticEntropy w (fun j ↦ q j z.1 z.2) -
            ∑ j : Fin N, w j * ((deriv θ z.1 * qBar j z.1 z.2) * q j z.1 z.2)) +
            ∑ j : Fin N, w j * (deriv θ z.1 * ((qBar j z.1 z.2) ^ 2 / 2))) ∂μI := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      change deriv θ z.1 * weightedRelEntropyDensity w (fun j ↦ q j z.1 z.2)
          (fun j ↦ qBar j z.1 z.2) =
        (deriv θ z.1 * weightedQuadraticEntropy w (fun j ↦ q j z.1 z.2) -
          ∑ j : Fin N, w j * ((deriv θ z.1 * qBar j z.1 z.2) * q j z.1 z.2)) +
          ∑ j : Fin N, w j * (deriv θ z.1 * ((qBar j z.1 z.2) ^ 2 / 2))
      rw [weightedRelEntropyDensity_polarization]; simp only [mul_sub, mul_add]
      congr 1
      · congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      · simp only [weightedQuadraticEntropy_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    change -∫ z : ℝ × AddCircle L,
        deriv θ z.1 * weightedRelEntropyDensity w (fun j ↦ q j z.1 z.2)
          (fun j ↦ qBar j z.1 z.2) ∂μI =
      (-∫ z : ℝ × AddCircle L,
        deriv θ z.1 * weightedQuadraticEntropy w (fun j ↦ q j z.1 z.2) ∂μI) +
        (∫ z : ℝ × AddCircle L,
          ∑ j : Fin N, w j * ((deriv θ z.1 * qBar j z.1 z.2) * q j z.1 z.2) ∂μI) -
        (∫ z : ℝ × AddCircle L,
          ∑ j : Fin N, w j * (deriv θ z.1 * ((qBar j z.1 z.2) ^ 2 / 2)) ∂μI)
    rw [hcong]
    change -(∫ a : ℝ × AddCircle L,
        ((fun z : ℝ × AddCircle L ↦
            deriv θ z.1 * weightedQuadraticEntropy w (fun j ↦ q j z.1 z.2)) -
          fun z : ℝ × AddCircle L ↦
            ∑ j : Fin N, w j * (deriv θ z.1 * qBar j z.1 z.2 * q j z.1 z.2)) a +
          ∑ j : Fin N, w j * (deriv θ a.1 * (qBar j a.1 a.2 ^ 2 / 2)) ∂μI) = _
    rw [hadd]
    change -(∫ a : ℝ × AddCircle L,
        (deriv θ a.1 * weightedQuadraticEntropy w (fun j ↦ q j a.1 a.2)) -
          ∑ j : Fin N, w j * (deriv θ a.1 * qBar j a.1 a.2 * q j a.1 a.2) ∂μI +
        ∫ a : ℝ × AddCircle L,
          ∑ j : Fin N, w j * (deriv θ a.1 * (qBar j a.1 a.2 ^ 2 / 2)) ∂μI) = _
    rw [hsub]; ring
  have hpol_0 :
      θ 0 * weightedRelEntropyInit w qInit qBarInit =
        θ 0 * (∫ x : AddCircle L, weightedQuadraticEntropy w (fun j ↦ qInit j x)) -
          (∑ j : Fin N, w j * (∫ x : AddCircle L, (θ 0 * qBarInit j x) * qInit j x)) +
          (∑ j : Fin N, w j * (θ 0 * (∫ x : AddCircle L, (qBarInit j x) ^ 2 / 2))) := by
    have hi_eta0 := hq.integrable_entropy_init.const_mul (θ 0)
    have hi_cross0 : ∀ j : Fin N, Integrable (fun x : AddCircle L ↦
        w j * ((θ 0 * qBarInit j x) * qInit j x)) volume := fun j ↦
      ((((hqBar j).memLp_init.const_mul (θ 0)).integrable_mul (hq.memLp_init j)).congr
        (.of_forall fun _ ↦ rfl)).const_mul (w j)
    have hi_bar0 : ∀ j : Fin N, Integrable (fun x : AddCircle L ↦
        w j * (θ 0 * ((qBarInit j x) ^ 2 / 2))) volume := fun j ↦
      ((((hqBar j).memLp_init.integrable_sq.div_const 2).const_mul (θ 0)).const_mul _).congr
        (.of_forall fun _ ↦ rfl)
    have hi_c0_sum := integrable_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦ hi_cross0 j
    have hi_b0_sum := integrable_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦ hi_bar0 j
    rw [weightedRelEntropyInit_def, ← integral_const_mul, ← integral_const_mul]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun j _ ↦ hi_cross0 j),
      ← integral_finsetSum _ (fun j _ ↦ hi_bar0 j)]
    have hadd0 := integral_add (hi_eta0.sub hi_c0_sum) hi_b0_sum
    have hsub0 := integral_sub hi_eta0 hi_c0_sum
    have hcong0 : ∫ x : AddCircle L, θ 0 * weightedRelEntropyDensity w
        (fun j ↦ qInit j x) (fun j ↦ qBarInit j x) =
        ∫ x : AddCircle L,
          ((θ 0 * weightedQuadraticEntropy w (fun j ↦ qInit j x) -
            ∑ j : Fin N, w j * ((θ 0 * qBarInit j x) * qInit j x)) +
            ∑ j : Fin N, w j * (θ 0 * ((qBarInit j x) ^ 2 / 2))) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change θ 0 * weightedRelEntropyDensity w (fun j ↦ qInit j x) (fun j ↦ qBarInit j x) =
        (θ 0 * weightedQuadraticEntropy w (fun j ↦ qInit j x) -
          ∑ j : Fin N, w j * ((θ 0 * qBarInit j x) * qInit j x)) +
          ∑ j : Fin N, w j * (θ 0 * ((qBarInit j x) ^ 2 / 2))
      rw [weightedRelEntropyDensity_polarization]
      simp only [mul_add, mul_sub, weightedQuadraticEntropy_apply, Finset.mul_sum]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    change ∫ x : AddCircle L, θ 0 * weightedRelEntropyDensity w
        (fun j ↦ qInit j x) (fun j ↦ qBarInit j x) =
      (∫ x : AddCircle L, θ 0 * weightedQuadraticEntropy w (fun j ↦ qInit j x)) -
        (∫ x : AddCircle L, ∑ j : Fin N, w j * ((θ 0 * qBarInit j x) * qInit j x)) +
        (∫ x : AddCircle L, ∑ j : Fin N, w j * (θ 0 * ((qBarInit j x) ^ 2 / 2)))
    rw [hcong0]
    change ∫ x : AddCircle L,
        ((fun y : AddCircle L ↦ θ 0 * weightedQuadraticEntropy w (fun j ↦ qInit j y)) -
          fun y : AddCircle L ↦ ∑ j : Fin N, w j * (θ 0 * qBarInit j y * qInit j y)) x +
          ∑ j : Fin N, w j * (θ 0 * (qBarInit j x ^ 2 / 2)) = _
    rw [hadd0]
    change (∫ x : AddCircle L,
        (θ 0 * weightedQuadraticEntropy w (fun j ↦ qInit j x)) -
          ∑ j : Fin N, w j * (θ 0 * qBarInit j x * qInit j x)) +
        ∫ x : AddCircle L, ∑ j : Fin N, w j * (θ 0 * (qBarInit j x ^ 2 / 2)) = _
    rw [hsub0]
  have h_sum_qibp :
      - (∑ j : Fin N, w j * (∫ t in Ioo 0 T, deriv θ t *
          (∫ x : AddCircle L, (qBar j t x) ^ 2 / 2))) -
        (∑ j : Fin N, w j * (θ 0 * (∫ x : AddCircle L, (qBarInit j x) ^ 2 / 2))) =
      ∑ j : Fin N, w j * (∫ t in Ioo 0 T, θ t *
        (∫ x : AddCircle L, qBar j t x * qBart j t x)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := (hqBar j).time_cutoff_quadratic_ibp hT hθ
    calc -(w j * ∫ (t : ℝ) in Ioo 0 T, deriv θ t * ∫ (x : AddCircle L), qBar j t x ^ 2 / 2) -
          w j * (θ 0 * ∫ (x : AddCircle L), qBarInit j x ^ 2 / 2)
      _ = w j * ((-∫ (t : ℝ) in Ioo 0 T, deriv θ t * ∫ (x : AddCircle L), qBar j t x ^ 2 / 2) -
            θ 0 * ∫ (x : AddCircle L), qBarInit j x ^ 2 / 2) := by ring
      _ = w j * ∫ (t : ℝ) in Ioo 0 T, θ t * ∫ (x : AddCircle L), qBar j t x * qBart j t x := by
            rw [hj]
  have hd := hflux_diss θ hθ
  linarith

/-- Master weighted relative-energy time-cutoff inequality in the `L^2`-flux/source regime. -/
theorem weightedRelEntropy_time_cutoff_ineq_of_l2
    {L T : ℝ} [Fact (0 < L)] {N : ℕ} (hT : 0 < T) (w : Fin N → ℝ)
    {F S : Fin N → (Fin N → ℝ) → ℝ} {ψ D : (Fin N → ℝ) → ℝ}
    {qInit : Fin N → AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ}
    (hq : IsPeriodicEntropySolution L T F S (weightedQuadraticEntropy w) ψ D qInit q)
    (hFq_l2 : ∀ j : Fin N, MemLp (fun z : ℝ × AddCircle L ↦ F j (fun i ↦ q i z.1 z.2)) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hSq_l2 : ∀ j : Fin N, MemLp (fun z : ℝ × AddCircle L ↦ S j (fun i ↦ q i z.1 z.2)) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    {qBar qBart qBarx : Fin N → ℝ → AddCircle L → ℝ} {qBarInit : Fin N → AddCircle L → ℝ}
    (hqBar : ∀ j : Fin N, IsSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j))
    {G : ℝ → ℝ}
    (hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      (∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, D (fun i ↦ q i t x))) -
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x) +
          (θ t * qBar j t x) * S j (fun i ↦ q i t x)))) +
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, θ t *
        (∫ x : AddCircle L, qBar j t x * qBart j t x))) ≤
        ∫ t in Ioo 0 T, θ t * G t)
    {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) :
    - (∫ t in Ioo 0 T, deriv θ t * weightedRelEntropySpatial w q qBar t) -
      θ 0 * weightedRelEntropyInit w qInit qBarInit ≤
      ∫ t in Ioo 0 T, θ t * G t :=
  relEntropy_time_cutoff_combine hT w hq hqBar
    (fun j _ hθ' ↦ hq.toIsPeriodicWeakBalanceSolution.weak_balance_of_smoothApprox_l2 hT j
      (hFq_l2 j) (hSq_l2 j) (hqBar j) hθ')
    (fun j _ hT₁T _ hθ' _ ↦
      ⟨(memLp_prod_cutoff_mul hT₁T hθ'.contDiff.continuous
          (hqBar j).memLp_spaceDeriv).integrable_mul
          ((hFq_l2 j).mono_measure (prod_restrict_Ioo_subset hT₁T)),
       (memLp_prod_cutoff_mul hT₁T hθ'.contDiff.continuous (hqBar j).memLp_val).integrable_mul
          ((hSq_l2 j).mono_measure (prod_restrict_Ioo_subset hT₁T))⟩)
    hflux_diss hθ

/-- Master weighted relative-energy time-cutoff inequality in the `L^1`-flux / uniformly bounded
test-field regime (`IsBoundedSmoothApproxTestField`), requiring ONLY `hq.integrable_flux` and
`hq.integrable_source` in `L^1((0, T) × AddCircle L)`. -/
theorem weightedRelEntropy_time_cutoff_ineq_of_bounded
    {L T : ℝ} [Fact (0 < L)] {N : ℕ} (hT : 0 < T) (w : Fin N → ℝ)
    {F S : Fin N → (Fin N → ℝ) → ℝ} {ψ D : (Fin N → ℝ) → ℝ}
    {qInit : Fin N → AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ}
    (hq : IsPeriodicEntropySolution L T F S (weightedQuadraticEntropy w) ψ D qInit q)
    {qBar qBart qBarx : Fin N → ℝ → AddCircle L → ℝ} {qBarInit : Fin N → AddCircle L → ℝ}
    (hqBar : ∀ j : Fin N,
      IsBoundedSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j))
    {G : ℝ → ℝ}
    (hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      (∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, D (fun i ↦ q i t x))) -
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x) +
          (θ t * qBar j t x) * S j (fun i ↦ q i t x)))) +
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, θ t *
        (∫ x : AddCircle L, qBar j t x * qBart j t x))) ≤
        ∫ t in Ioo 0 T, θ t * G t)
    {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) :
    - (∫ t in Ioo 0 T, deriv θ t * weightedRelEntropySpatial w q qBar t) -
      θ 0 * weightedRelEntropyInit w qInit qBarInit ≤
      ∫ t in Ioo 0 T, θ t * G t :=
  relEntropy_time_cutoff_combine hT w hq (fun j ↦ (hqBar j).toIsSmoothApproxTestField)
    (fun j _ hθ' ↦ hq.toIsPeriodicWeakBalanceSolution.weak_balance_of_boundedSmoothApprox hT j
      (hqBar j) hθ')
    (fun j _ hT₁T _ hθ' _ ↦
      ⟨integrable_cutoff_top_mul_l1 hT₁T hθ'.contDiff.continuous (hqBar j).memLp_top_spaceDeriv
        (hq.integrable_flux j),
       integrable_cutoff_top_mul_l1 hT₁T hθ'.contDiff.continuous (hqBar j).memLp_top_val
        (hq.integrable_source j)⟩)
    hflux_diss hθ

private lemma gronwall_of_time_cutoff_ineq {L T K : ℝ} [Fact (0 < L)] {N : ℕ}
    (hT : 0 < T) (hK : 0 ≤ K) (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j)
    {qInit : Fin N → AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ}
    {qBar : Fin N → ℝ → AddCircle L → ℝ} {qBarInit : Fin N → AddCircle L → ℝ}
    (hq : ∀ j, MemLp (Function.uncurry (q j)) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hqBar : ∀ j, MemLp (Function.uncurry (qBar j)) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) (hg_nn : ∀ t ∈ Ioo 0 T, 0 ≤ g t)
    (hineq : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      - (∫ t in Ioo 0 T, deriv θ t * weightedRelEntropySpatial w q qBar t) -
        θ 0 * weightedRelEntropyInit w qInit qBarInit ≤
        ∫ t in Ioo 0 T, θ t * (K * weightedRelEntropySpatial w q qBar t + g t)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      weightedRelEntropySpatial w q qBar t ≤
        (weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s) * Real.exp (K * T) := by
  have hE_int := integrable_weightedRelEntropySpatial w hq hqBar
  have hG_int := (hE_int.const_mul K).add hg
  have h_ae_int := ae_le_add_integral_of_time_cutoff_ineq hT hE_int hG_int hineq
  have h_gron : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      weightedRelEntropySpatial w q qBar t ≤
        (weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s) +
          K * ∫ s in 0..t, weightedRelEntropySpatial w q qBar s := by
    filter_upwards [h_ae_int, self_mem_ae_restrict measurableSet_Ioo] with t ht htIoo
    have hint_E_0T : IntervalIntegrable (weightedRelEntropySpatial w q qBar) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, IntegrableOn,
        ← restrict_Ioo_eq_restrict_Ioc]; exact hE_int
    have hint_g_0T : IntervalIntegrable g volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, IntegrableOn,
        ← restrict_Ioo_eq_restrict_Ioc]; exact hg
    have hint_Et : IntervalIntegrable (weightedRelEntropySpatial w q qBar) volume 0 t :=
      hint_E_0T.mono_set (by
        rw [uIcc_of_le hT.le, uIcc_of_le htIoo.1.le]; exact Icc_subset_Icc_right htIoo.2.le)
    have hint_gt : IntervalIntegrable g volume 0 t :=
      hint_g_0T.mono_set (by
        rw [uIcc_of_le hT.le, uIcc_of_le htIoo.1.le]; exact Icc_subset_Icc_right htIoo.2.le)
    have hsplit := intervalIntegral.integral_add (hint_Et.const_mul K) hint_gt
    rw [intervalIntegral.integral_const_mul] at hsplit
    have hg_le : ∫ s in 0..t, g s ≤ ∫ s in Ioo 0 T, g s := by
      rw [intervalIntegral.integral_of_le htIoo.1.le, ← restrict_Ioo_eq_restrict_Ioc]
      refine setIntegral_mono_set hg
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hg_nn))
        (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo_right htIoo.2.le h)
    dsimp at ht; linarith
  have h_exp := ae_le_mul_exp_of_ae_le_add_mul_integral hT.le hE_int hK h_gron
  have hC_nn : 0 ≤ weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s :=
    add_nonneg (weightedRelEntropyInit_nonneg hw _ _) (setIntegral_nonneg measurableSet_Ioo hg_nn)
  filter_upwards [h_exp, self_mem_ae_restrict measurableSet_Ioo] with t ht htIoo
  refine ht.trans ?_; gcongr; linarith [htIoo.2]

/-- Master Dafermos weighted relative-energy Grönwall theorem (`L^2` flux/source regime). -/
theorem weightedRelEntropy_gronwall_of_l2
    {L T K : ℝ} [Fact (0 < L)] {N : ℕ} (hT : 0 < T) (hK : 0 ≤ K)
    (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j)
    {F S : Fin N → (Fin N → ℝ) → ℝ} {ψ D : (Fin N → ℝ) → ℝ}
    {qInit : Fin N → AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ}
    (hq : IsPeriodicEntropySolution L T F S (weightedQuadraticEntropy w) ψ D qInit q)
    (hFq_l2 : ∀ j : Fin N, MemLp (fun z : ℝ × AddCircle L ↦ F j (fun i ↦ q i z.1 z.2)) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hSq_l2 : ∀ j : Fin N, MemLp (fun z : ℝ × AddCircle L ↦ S j (fun i ↦ q i z.1 z.2)) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    {qBar qBart qBarx : Fin N → ℝ → AddCircle L → ℝ} {qBarInit : Fin N → AddCircle L → ℝ}
    (hqBar : ∀ j : Fin N, IsSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) (hg_nn : ∀ t ∈ Ioo 0 T, 0 ≤ g t)
    (hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      (∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, D (fun i ↦ q i t x))) -
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x) +
          (θ t * qBar j t x) * S j (fun i ↦ q i t x)))) +
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, θ t *
        (∫ x : AddCircle L, qBar j t x * qBart j t x))) ≤
        ∫ t in Ioo 0 T, θ t * (K * weightedRelEntropySpatial w q qBar t + g t)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      weightedRelEntropySpatial w q qBar t ≤
        (weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s) * Real.exp (K * T) :=
  gronwall_of_time_cutoff_ineq hT hK w hw
    (fun j ↦ (hq.memLinfL2 j).memLp_two_prod) (fun j ↦ (hqBar j).memLp_val) hg hg_nn
    fun _ hθ ↦ weightedRelEntropy_time_cutoff_ineq_of_l2 hT w hq hFq_l2 hSq_l2 hqBar hflux_diss hθ

/-- Master Dafermos weighted relative-energy Grönwall theorem (`L^1`-flux / uniformly bounded
test-field regime). -/
theorem weightedRelEntropy_gronwall_of_bounded
    {L T K : ℝ} [Fact (0 < L)] {N : ℕ} (hT : 0 < T) (hK : 0 ≤ K)
    (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j)
    {F S : Fin N → (Fin N → ℝ) → ℝ} {ψ D : (Fin N → ℝ) → ℝ}
    {qInit : Fin N → AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ}
    (hq : IsPeriodicEntropySolution L T F S (weightedQuadraticEntropy w) ψ D qInit q)
    {qBar qBart qBarx : Fin N → ℝ → AddCircle L → ℝ} {qBarInit : Fin N → AddCircle L → ℝ}
    (hqBar : ∀ j : Fin N,
      IsBoundedSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) (hg_nn : ∀ t ∈ Ioo 0 T, 0 ≤ g t)
    (hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      (∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, D (fun i ↦ q i t x))) -
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x) +
          (θ t * qBar j t x) * S j (fun i ↦ q i t x)))) +
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, θ t *
        (∫ x : AddCircle L, qBar j t x * qBart j t x))) ≤
        ∫ t in Ioo 0 T, θ t * (K * weightedRelEntropySpatial w q qBar t + g t)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      weightedRelEntropySpatial w q qBar t ≤
        (weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s) * Real.exp (K * T) :=
  gronwall_of_time_cutoff_ineq hT hK w hw
    (fun j ↦ (hq.memLinfL2 j).memLp_two_prod)
    (fun j ↦ (hqBar j).toIsSmoothApproxTestField.memLp_val) hg hg_nn
    fun _ hθ ↦ weightedRelEntropy_time_cutoff_ineq_of_bounded hT w hq hqBar hflux_diss hθ

/-- Componentwise `L^\infty(0, T; L^2(AddCircle L))` error bound in the `L^2`-flux/source regime. -/
theorem linfL2Norm_sub_le_of_weightedRelEntropy_l2
    {L T K : ℝ} [Fact (0 < L)] {N : ℕ} (hT : 0 < T) (hK : 0 ≤ K)
    (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j)
    {F S : Fin N → (Fin N → ℝ) → ℝ} {ψ D : (Fin N → ℝ) → ℝ}
    {qInit : Fin N → AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ}
    (hq : IsPeriodicEntropySolution L T F S (weightedQuadraticEntropy w) ψ D qInit q)
    (hFq_l2 : ∀ j : Fin N, MemLp (fun z : ℝ × AddCircle L ↦ F j (fun i ↦ q i z.1 z.2)) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hSq_l2 : ∀ j : Fin N, MemLp (fun z : ℝ × AddCircle L ↦ S j (fun i ↦ q i z.1 z.2)) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    {qBar qBart qBarx : Fin N → ℝ → AddCircle L → ℝ} {qBarInit : Fin N → AddCircle L → ℝ}
    (hqBar : ∀ j : Fin N, IsSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j))
    (hqBar_linf : ∀ j : Fin N, MemLinfL2 T (qBar j))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) (hg_nn : ∀ t ∈ Ioo 0 T, 0 ≤ g t)
    (hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      (∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, D (fun i ↦ q i t x))) -
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x) +
          (θ t * qBar j t x) * S j (fun i ↦ q i t x)))) +
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, θ t *
        (∫ x : AddCircle L, qBar j t x * qBart j t x))) ≤
        ∫ t in Ioo 0 T, θ t * (K * weightedRelEntropySpatial w q qBar t + g t))
    {j : Fin N} (hwj : 0 < w j) :
    MemLinfL2 T (fun t x ↦ q j t x - qBar j t x) ∧
      linfL2Norm T (fun t x ↦ q j t x - qBar j t x) ≤
        Real.sqrt (2 * ((weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s) *
          Real.exp (K * T)) / w j) := by
  have hB : 0 ≤ (weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s) *
      Real.exp (K * T) :=
    mul_nonneg (add_nonneg (weightedRelEntropyInit_nonneg hw _ _)
      (setIntegral_nonneg measurableSet_Ioo hg_nn)) (Real.exp_pos _).le
  exact linfL2Norm_sub_le_sqrt_of_ae_weightedRelEntropy_le hw hB
    (fun i ↦ hq.memLinfL2 i) hqBar_linf
    (weightedRelEntropy_gronwall_of_l2 hT hK w hw hq hFq_l2 hSq_l2 hqBar hg hg_nn hflux_diss) hwj

/-- Componentwise `L^\infty(0, T; L^2(AddCircle L))` error bound in the `L^1`-flux / uniformly
bounded test-field regime. -/
theorem linfL2Norm_sub_le_of_weightedRelEntropy_bounded
    {L T K : ℝ} [Fact (0 < L)] {N : ℕ} (hT : 0 < T) (hK : 0 ≤ K)
    (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j)
    {F S : Fin N → (Fin N → ℝ) → ℝ} {ψ D : (Fin N → ℝ) → ℝ}
    {qInit : Fin N → AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ}
    (hq : IsPeriodicEntropySolution L T F S (weightedQuadraticEntropy w) ψ D qInit q)
    {qBar qBart qBarx : Fin N → ℝ → AddCircle L → ℝ} {qBarInit : Fin N → AddCircle L → ℝ}
    (hqBar : ∀ j : Fin N,
      IsBoundedSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j))
    (hqBar_linf : ∀ j : Fin N, MemLinfL2 T (qBar j))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) (hg_nn : ∀ t ∈ Ioo 0 T, 0 ≤ g t)
    (hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      (∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, D (fun i ↦ q i t x))) -
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x) +
          (θ t * qBar j t x) * S j (fun i ↦ q i t x)))) +
      (∑ j : Fin N, w j * (∫ t in Ioo 0 T, θ t *
        (∫ x : AddCircle L, qBar j t x * qBart j t x))) ≤
        ∫ t in Ioo 0 T, θ t * (K * weightedRelEntropySpatial w q qBar t + g t))
    {j : Fin N} (hwj : 0 < w j) :
    MemLinfL2 T (fun t x ↦ q j t x - qBar j t x) ∧
      linfL2Norm T (fun t x ↦ q j t x - qBar j t x) ≤
        Real.sqrt (2 * ((weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s) *
          Real.exp (K * T)) / w j) := by
  have hB : 0 ≤ (weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s) *
      Real.exp (K * T) :=
    mul_nonneg (add_nonneg (weightedRelEntropyInit_nonneg hw _ _)
      (setIntegral_nonneg measurableSet_Ioo hg_nn)) (Real.exp_pos _).le
  exact linfL2Norm_sub_le_sqrt_of_ae_weightedRelEntropy_le hw hB
    (fun i ↦ hq.memLinfL2 i) hqBar_linf
    (weightedRelEntropy_gronwall_of_bounded hT hK w hw hq hqBar hg hg_nn hflux_diss) hwj

end WeightedRelativeEnergy

end Papers.arxiv_2508_04112

end
