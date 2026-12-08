module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import PaperLib.Analysis.HomogeneousGroup.RocklandSpectral
public import PaperLib.Geometry.SubRiemannian.CayleyHeisenberg.Basic

import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
import Papers.arxiv_2512_11806.VectorFields
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Estimates
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bargmann–Fock Hilbert Space, Representations, Orthonormal Monomials, and L103 Erratum

This module constructs the multidimensional Bargmann–Fock Hilbert space `FockSpace r lam` of
entire square-integrable functions on `ℂ^r` for nonzero `lam : ℝ`, constructs the strongly
continuous unitary Bargmann–Fock representations `fockRepPos` (`lam > 0`) and `fockRepNeg`
(`lam < 0`), constructs the corrected orthonormal monomials `fockOrthonormalMonomial`, and proves
the `Invariant_DOP_Hn.tex` L103 erratum (missing square root in `(2|λ| z)^n`).

## Main declarations

- `fockDensity`, `fockMeasure`, `fockSubmodule`, `FockSpace`: weighted Bargmann–Fock Hilbert space
  for `r : ℕ`, `lam ≠ 0`, with L100 norm scaling `integral_exp_mul_norm_sq_eq`.
- `fockRepPos`, `fockRepNeg`, `isStronglyContinuousUnitary_fockRepPos`,
  `isStronglyContinuousUnitary_fockRepNeg`: Bargmann–Fock representations (`L107`, `L109`).
- `fockOrthonormalMonomial`, `orthonormal_fockOrthonormalMonomial`,
  `egweL103Monomial`, `erratum_L103_fockMonomial_norm`: corrected monomials and `L103` erratum.

## Source correspondence

- `Invariant_DOP_Hn.tex` §1 (`arXiv:2512.11806`, L98–L110).
-/

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Real Topology ComplexConjugate

public section

namespace Papers.arxiv_2512_11806

/-! ### Product Gaussian Measure on `EuclideanSpace ℂ (Fin r)` -/

section FockMeasure

/-- Weighted Gaussian density `|lam|^r * exp(-2 |lam| ‖z‖^2)` on `EuclideanSpace ℂ (Fin r)`. -/
@[expose] def fockDensity (r : ℕ) (lam : ℝ) (z : EuclideanSpace ℂ (Fin r)) : ℝ≥0∞ :=
  ENNReal.ofReal (|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2))

theorem fockDensity_apply (r : ℕ) (lam : ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    fockDensity r lam z = ENNReal.ofReal (|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) := rfl

@[fun_prop] theorem measurable_fockDensity (r : ℕ) (lam : ℝ) :
    Measurable (fockDensity r lam) := by
  change Measurable fun z : EuclideanSpace ℂ (Fin r) ↦
    ENNReal.ofReal (|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2))
  fun_prop

theorem fockDensity_lt_top (r : ℕ) (lam : ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    fockDensity r lam z < ∞ := by
  rw [fockDensity_apply]
  exact ENNReal.ofReal_lt_top

theorem toReal_fockDensity (r : ℕ) (lam : ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    (fockDensity r lam z).toReal = |lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2) := by
  rw [fockDensity_apply]
  exact ENNReal.toReal_ofReal (by positivity)

/-- Weighted Gaussian measure `|lam|^r e^{-2|lam|‖z‖^2} dz` on `EuclideanSpace ℂ (Fin r)`. -/
@[expose] def fockMeasure (r : ℕ) (lam : ℝ) : Measure (EuclideanSpace ℂ (Fin r)) :=
  (volume : Measure (EuclideanSpace ℂ (Fin r))).withDensity (fockDensity r lam)

theorem fockMeasure_def (r : ℕ) (lam : ℝ) :
    fockMeasure r lam =
      (volume : Measure (EuclideanSpace ℂ (Fin r))).withDensity (fockDensity r lam) :=
  rfl

theorem integrable_fockMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (lam : ℝ) {f : EuclideanSpace ℂ (Fin r) → E} :
    Integrable f (fockMeasure r lam) ↔
      Integrable (fun z ↦ (|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) • f z) volume := by
  rw [fockMeasure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_fockDensity r lam) (ae_of_all _ (fockDensity_lt_top r lam))]
  simp_rw [toReal_fockDensity]

theorem integral_fockMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (lam : ℝ) (f : EuclideanSpace ℂ (Fin r) → E) :
    (∫ z, f z ∂fockMeasure r lam) =
      ∫ z : EuclideanSpace ℂ (Fin r), (|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) • f z := by
  rw [fockMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_fockDensity r lam) (ae_of_all _ (fockDensity_lt_top r lam))]
  simp_rw [toReal_fockDensity]

theorem isOpenPosMeasure_fockMeasure {r : ℕ} {lam : ℝ} (hlam : lam ≠ 0) :
    (fockMeasure r lam).IsOpenPosMeasure := by
  have hpos : 0 < |lam| := abs_pos.mpr hlam
  refine (withDensity_absolutelyContinuous' (measurable_fockDensity r lam).aemeasurable
    (ae_of_all _ fun z ↦ ?_)).isOpenPosMeasure
  simp only [fockDensity_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

private lemma volume_fin_zero_univ :
    (volume : Measure (Fin 0 → ℂ)) Set.univ = 1 := by
  change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℂ)) Set.univ = 1
  rw [Measure.pi_univ, Fin.prod_univ_zero]

private lemma integrable_pi_prod_of_integrable :
    ∀ (r : ℕ) (g : Fin r → ℂ → ℂ), (∀ j, Integrable (g j) volume) →
      Integrable (fun z : Fin r → ℂ ↦ ∏ j, g j (z j)) volume
  | 0, _, _ => by
    have : IsFiniteMeasure (volume : Measure (Fin 0 → ℂ)) :=
      ⟨by rw [volume_fin_zero_univ]; exact ENNReal.one_lt_top⟩
    simp
  | r + 1, g, hg => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℂ) 0
    have he := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℂ) 0).symm
    rw [← he.integrable_comp_emb e.symm.measurableEmbedding]
    have hcons : ((fun z : Fin (r + 1) → ℂ ↦ ∏ j, g j (z j)) ∘ e.symm) =
        fun p : ℂ × (Fin r → ℂ) ↦ g 0 p.1 * ∏ j : Fin r, g j.succ (p.2 j) := by
      ext ⟨u, w⟩
      simp [e, Fin.prod_univ_succ]
    rw [hcons, Measure.volume_eq_prod]
    exact (hg 0).mul_prod (integrable_pi_prod_of_integrable r (fun j ↦ g j.succ) fun j ↦ hg j.succ)

private lemma integral_pi_prod_of_integrable :
    ∀ (r : ℕ) (g : Fin r → ℂ → ℂ), (∀ j, Integrable (g j) volume) →
      (∫ z : Fin r → ℂ, ∏ j, g j (z j)) = ∏ j, ∫ u : ℂ, g j u
  | 0, _, _ => by
    have hv : (volume : Measure (Fin 0 → ℂ)).real Set.univ = 1 := by
      rw [Measure.real, volume_fin_zero_univ, ENNReal.toReal_one]
    simp [hv]
  | r + 1, g, hg => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℂ) 0
    have he := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℂ) 0).symm
    rw [← he.integral_comp']
    have hcons : (fun p : ℂ × (Fin r → ℂ) ↦ ∏ j : Fin (r + 1), g j (e.symm p j)) =
        fun p : ℂ × (Fin r → ℂ) ↦ g 0 p.1 * ∏ j : Fin r, g j.succ (p.2 j) := by
      ext ⟨u, w⟩
      simp [e, Fin.prod_univ_succ]
    rw [hcons, Measure.volume_eq_prod,
      integral_prod_mul (f := g 0) (g := fun w : Fin r → ℂ ↦ ∏ j : Fin r, g j.succ (w j)),
      integral_pi_prod_of_integrable r (fun j ↦ g j.succ) fun j ↦ hg j.succ, Fin.prod_univ_succ]

private lemma integrable_planar_gauss_pow {lam : ℝ} (hlam : lam ≠ 0) (m n : ℕ) :
    Integrable (fun u : ℂ ↦ (|lam| * Real.exp (-2 * |lam| * ‖u‖ ^ 2)) • (conj u ^ m * u ^ n))
      volume := by
  have hα : 0 < 2 * |lam| := by positivity
  have h1 : Integrable (fun u : ℂ ↦ ((2 * |lam| / π) * Real.exp (-(2 * |lam|) * ‖u‖ ^ 2)) •
      (conj u ^ m * u ^ n)) volume := by
    rw [← Complex.integrable_gaussianPlanarMeasure_iff hα.le]
    exact (Complex.integrable_norm_pow_gaussianPlanarMeasure hα (m + n)).mono' (by fun_prop)
      (ae_of_all _ fun z ↦ by simp [norm_pow, pow_add])
  refine (h1.const_mul (π / 2)).congr (ae_of_all _ fun u ↦ ?_)
  simp only [Complex.real_smul]
  push_cast
  field_simp [Real.pi_pos.ne']

private lemma integral_planar_gauss_pow {lam : ℝ} (hlam : lam ≠ 0) (m n : ℕ) :
    (∫ u : ℂ, (|lam| * Real.exp (-2 * |lam| * ‖u‖ ^ 2)) • (conj u ^ m * u ^ n)) =
      if m = n then ((π / 2 : ℝ) : ℂ) * ((n.factorial : ℂ) / ((2 * |lam| : ℝ) : ℂ) ^ n) else 0 := by
  have hα : 0 < 2 * |lam| := by positivity
  have hm := Complex.integral_conj_pow_mul_pow_gaussianPlanarMeasure hα m n
  rw [Complex.integral_gaussianPlanarMeasure hα.le] at hm
  have heq : (fun u : ℂ ↦ (|lam| * Real.exp (-2 * |lam| * ‖u‖ ^ 2)) • (conj u ^ m * u ^ n)) =
      fun u : ℂ ↦ (π / 2 : ℂ) *
        (((2 * |lam| / π) * Real.exp (-(2 * |lam|) * ‖u‖ ^ 2)) • (conj u ^ m * u ^ n)) := by
    ext u
    simp only [Complex.real_smul]
    push_cast
    field_simp [Real.pi_pos.ne']
  rw [heq, integral_const_mul, hm]
  split_ifs <;> simp

private lemma fockDensity_prod_eq (r : ℕ) (lam : ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    |lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2) =
      ∏ j : Fin r, (|lam| * Real.exp (-2 * |lam| * ‖z.ofLp j‖ ^ 2)) := by
  have hsq : ‖z‖ ^ 2 = ∑ j : Fin r, ‖z.ofLp j‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq z
  rw [hsq, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_fin]

/-- Exact product monomial moments under `fockMeasure r lam`. -/
theorem integrable_prod_conj_pow_mul_pow_fockMeasure (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (m n : Fin r → ℕ) :
    Integrable (fun z : EuclideanSpace ℂ (Fin r) ↦ ∏ j, conj (z j : ℂ) ^ m j * (z j : ℂ) ^ n j)
      (fockMeasure r lam) := by
  rw [integrable_fockMeasure_iff]
  have heq : (fun z : EuclideanSpace ℂ (Fin r) ↦
      (|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) •
        ∏ j, conj (z j : ℂ) ^ m j * (z j : ℂ) ^ n j) =
      (fun w : Fin r → ℂ ↦ ∏ j : Fin r,
        (|lam| * Real.exp (-2 * |lam| * ‖w j‖ ^ 2)) • (conj (w j) ^ m j * w j ^ n j)) ∘
        ⇑(MeasurableEquiv.toLp 2 (Fin r → ℂ)).symm := by
    ext z
    rw [fockDensity_prod_eq, Function.comp_apply, Complex.real_smul, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Complex.real_smul]
  rw [heq]
  have hmp := PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin r ↦ ℂ)
  refine (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin r → ℂ)).symm.measurableEmbedding).mpr
    ?_
  exact integrable_pi_prod_of_integrable r _ fun j ↦ integrable_planar_gauss_pow hlam (m j) (n j)

theorem memLp_prod_pow_fockMeasure (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (k : Fin r → ℕ) :
    MemLp (fun z : EuclideanSpace ℂ (Fin r) ↦ ∏ j, (z j : ℂ) ^ k j) 2 (fockMeasure r lam) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  have hint := integrable_prod_conj_pow_mul_pow_fockMeasure r hlam k k
  refine hint.norm.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [Complex.norm_prod, Complex.norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Complex.norm_mul, Complex.norm_pow, Complex.norm_pow, Complex.norm_conj]
  ring

theorem integral_prod_conj_pow_mul_pow_fockMeasure (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (m n : Fin r → ℕ) :
    (∫ z : EuclideanSpace ℂ (Fin r),
        ∏ j, conj (z j : ℂ) ^ m j * (z j : ℂ) ^ n j ∂fockMeasure r lam) =
      ∏ j : Fin r,
        (if m j = n j then ((π / 2 : ℝ) : ℂ) * ((n j).factorial : ℂ) / (2 * |lam| : ℂ) ^ (n j)
        else 0) := by
  rw [integral_fockMeasure]
  have heq : (fun z : EuclideanSpace ℂ (Fin r) ↦
      (|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) •
        ∏ j, conj (z j : ℂ) ^ m j * (z j : ℂ) ^ n j) =
      fun z : EuclideanSpace ℂ (Fin r) ↦
        (fun w : Fin r → ℂ ↦ ∏ j : Fin r,
          (|lam| * Real.exp (-2 * |lam| * ‖w j‖ ^ 2)) • (conj (w j) ^ m j * w j ^ n j))
          ((MeasurableEquiv.toLp 2 (Fin r → ℂ)).symm z) := by
    ext z
    rw [fockDensity_prod_eq, Complex.real_smul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Complex.real_smul]
  rw [heq]
  have hmp := PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin r ↦ ℂ)
  rw [hmp.integral_comp' (g := fun w : Fin r → ℂ ↦
    ∏ j : Fin r, (|lam| * Real.exp (-2 * |lam| * ‖w j‖ ^ 2)) • (conj (w j) ^ m j * w j ^ n j))]
  rw [integral_pi_prod_of_integrable r _ fun j ↦ integrable_planar_gauss_pow hlam (m j) (n j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [integral_planar_gauss_pow hlam]
  split_ifs <;> simp [mul_div_assoc]

theorem fockMeasure_univ (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    fockMeasure r lam Set.univ = ENNReal.ofReal ((π / 2) ^ r) := by
  rw [fockMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [fockDensity_apply]
  have hint_one : Integrable (fun _ : EuclideanSpace ℂ (Fin r) ↦ (1 : ℂ)) (fockMeasure r lam) :=
    (integrable_prod_conj_pow_mul_pow_fockMeasure r hlam 0 0).congr
      (ae_of_all _ fun _ ↦ by simp)
  have hint : Integrable (fun z : EuclideanSpace ℂ (Fin r) ↦
      |lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) volume := by
    have h0 := (integrable_fockMeasure_iff r lam).mp hint_one
    refine h0.norm.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [Complex.real_smul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
  have hC : (∫ z : EuclideanSpace ℂ (Fin r),
      ((|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2) : ℝ) : ℂ)) =
      ((π / 2 : ℝ) ^ r : ℂ) := by
    have h0 := integral_prod_conj_pow_mul_pow_fockMeasure r hlam 0 0
    simp only [Pi.zero_apply, pow_zero, mul_one, Finset.prod_const_one, ↓reduceIte,
      Nat.factorial_zero, Nat.cast_one, div_one, Finset.prod_const, Finset.card_fin] at h0
    rw [integral_fockMeasure] at h0
    simpa only [Complex.real_smul, mul_one, Complex.ofReal_pow] using h0
  have hR : (∫ z : EuclideanSpace ℂ (Fin r), |lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) =
      (π / 2) ^ r := by
    have hc := congrArg RCLike.re hC
    have hintC : Integrable (fun z : EuclideanSpace ℂ (Fin r) ↦
        ((|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2) : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hint
    rw [← RCLike.reCLM_apply, ← RCLike.reCLM.integral_comp_comm hintC] at hc
    simpa only [RCLike.reCLM_apply, RCLike.re_eq_complex_re, ← Complex.ofReal_pow,
      Complex.ofReal_re] using hc
  rw [hR]

instance instIsFiniteMeasureFockMeasure (r : ℕ) (lam : ℝ) [hlam : Fact (lam ≠ 0)] :
    IsFiniteMeasure (fockMeasure r lam) :=
  ⟨by rw [fockMeasure_univ r hlam.out]; exact ENNReal.ofReal_lt_top⟩

instance instIsOpenPosMeasureFockMeasure (r : ℕ) (lam : ℝ) [hlam : Fact (lam ≠ 0)] :
    (fockMeasure r lam).IsOpenPosMeasure :=
  isOpenPosMeasure_fockMeasure hlam.out

end FockMeasure

/-! ### Bargmann–Fock Hilbert Space `FockSpace r lam` -/

section FockSpaceSection

private def polydisc {r : ℕ} (w : Fin r → ℂ) (δ : ℝ) : Set (Fin r → ℂ) :=
  Set.univ.pi fun j ↦ ball (w j) δ

private lemma measurableSet_polydisc {r : ℕ} (w : Fin r → ℂ) (δ : ℝ) :
    MeasurableSet (polydisc w δ) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_ball

private lemma volume_polydisc {r : ℕ} (w : Fin r → ℂ) (δ : ℝ) :
    volume (polydisc w δ) = (volume (ball (0 : ℂ) δ)) ^ r := by
  change (Measure.pi fun _ : Fin r ↦ (volume : Measure ℂ)) (Set.univ.pi fun j ↦ ball (w j) δ) =
    (volume (ball (0 : ℂ) δ)) ^ r
  rw [Measure.pi_pi]
  simp [Measure.addHaar_ball_center]

private lemma integrableOn_continuous_polydisc {r : ℕ} {h : (Fin r → ℂ) → ℝ}
    (hh : Continuous h) (w : Fin r → ℂ) (δ : ℝ) :
    IntegrableOn h (polydisc w δ) volume := by
  have hsub : polydisc w δ ⊆ Set.univ.pi fun j ↦ closedBall (w j) δ :=
    Set.pi_mono fun _ _ ↦ ball_subset_closedBall
  have hcomp : IsCompact (Set.univ.pi fun j ↦ closedBall (w j) δ) :=
    isCompact_univ_pi fun j ↦ isCompact_closedBall (w j) δ
  exact (ContinuousOn.integrableOn_compact hcomp hh.continuousOn).mono_set hsub

private lemma measureReal_ball_complex_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < volume.real (ball (0 : ℂ) δ) :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hδ⟩).ne'
    measure_ball_lt_top.ne

private lemma norm_le_polydisc_integral :
    ∀ (r : ℕ) (g : (Fin r → ℂ) → ℂ), Differentiable ℂ g → ∀ (w : Fin r → ℂ) {δ : ℝ},
      0 < δ → ‖g w‖ ≤ (volume.real (ball (0 : ℂ) δ))⁻¹ ^ r * ∫ u in polydisc w δ, ‖g u‖
  | 0, g, _, w, δ, hδ => by
    have hv : (volume : Measure (Fin 0 → ℂ)).real (polydisc w δ) = 1 := by
      rw [Measure.real, volume_polydisc, pow_zero, ENNReal.toReal_one]
    have hconst : ∀ u : Fin 0 → ℂ, ‖g u‖ = ‖g w‖ := fun u ↦ by
      rw [Subsingleton.elim u w]
    simp only [pow_zero, one_mul, hconst, setIntegral_const, smul_eq_mul, hv, le_refl]
  | r + 1, g, hg, w, δ, hδ => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℂ) 0
    let w' : Fin r → ℂ := fun j ↦ w j.succ
    let V : ℝ := volume.real (ball (0 : ℂ) δ)
    have hVpos : 0 < V := measureReal_ball_complex_pos hδ
    have he_symm_diff : ∀ u' : Fin r → ℂ, Differentiable ℂ (fun z₀ : ℂ ↦ g (e.symm (z₀, u'))) :=
      fun u' ↦ by
        refine hg.comp (differentiable_pi.mpr fun i ↦ ?_)
        refine Fin.cases (differentiable_id) (fun j ↦ differentiable_const (u' j)) i
    have he_symm_cont : Continuous (fun p : ℂ × (Fin r → ℂ) ↦ ‖g (e.symm p)‖) := by
      refine hg.continuous.norm.comp (continuous_pi fun i ↦ ?_)
      exact Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
    have h1d : ∀ u' : Fin r → ℂ,
        ‖g (e.symm (w 0, u'))‖ ≤ V⁻¹ * ∫ z₀ in ball (w 0) δ, ‖g (e.symm (z₀, u'))‖ := by
      intro u'
      exact TauCeti.HolomorphicFunctions.norm_le_ball_integral (U := ⊤)
        (he_symm_diff u').differentiableOn hδ (fun _ _ ↦ trivial)
    have hIH := norm_le_polydisc_integral r (fun u' ↦ g (e.symm (w 0, u')))
      (by
        refine hg.comp (differentiable_pi.mpr fun i ↦ ?_)
        exact Fin.cases (differentiable_const (w 0)) (fun j ↦ differentiable_apply j) i)
      w' hδ
    have hw_eq : e.symm (w 0, w') = w := by
      ext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hw_eq] at hIH
    have hprod_int : IntegrableOn (fun p : ℂ × (Fin r → ℂ) ↦ ‖g (e.symm p)‖)
        (ball (w 0) δ ×ˢ polydisc w' δ) volume := by
      have hsub : ball (w 0) δ ×ˢ polydisc w' δ ⊆
          closedBall (w 0) δ ×ˢ Set.univ.pi fun j ↦ closedBall (w' j) δ :=
        Set.prod_mono ball_subset_closedBall (Set.pi_mono fun _ _ ↦ ball_subset_closedBall)
      have hcomp : IsCompact (closedBall (w 0) δ ×ˢ Set.univ.pi fun j ↦ closedBall (w' j) δ) :=
        (isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
      exact (ContinuousOn.integrableOn_compact hcomp he_symm_cont.continuousOn).mono_set hsub
    have hmeas_prod :
        Integrable (fun p : ℂ × (Fin r → ℂ) ↦ ‖g (e.symm p)‖)
          ((volume.restrict (ball (w 0) δ)).prod (volume.restrict (polydisc w' δ))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hprod_int
    have hfin1 : IsFiniteMeasure (volume.restrict (ball (w 0) δ)) :=
      ⟨by simp [Measure.restrict_apply, measure_ball_lt_top]⟩
    have hfin2 : IsFiniteMeasure (volume.restrict (polydisc w' δ)) :=
      ⟨by simp [Measure.restrict_apply, volume_polydisc, measure_ball_lt_top]⟩
    have hinner_int : IntegrableOn (fun u' ↦ V⁻¹ * ∫ z₀ in ball (w 0) δ, ‖g (e.symm (z₀, u'))‖)
        (polydisc w' δ) volume :=
      (hmeas_prod.integral_prod_right).const_mul V⁻¹
    have hlhs_int : IntegrableOn (fun u' ↦ ‖g (e.symm (w 0, u'))‖) (polydisc w' δ) volume :=
      integrableOn_continuous_polydisc
        (he_symm_cont.comp (continuous_const.prodMk continuous_id)) w' δ
    have hmono := setIntegral_mono hlhs_int hinner_int h1d
    have hfub : (∫ u' in polydisc w' δ, V⁻¹ * ∫ z₀ in ball (w 0) δ, ‖g (e.symm (z₀, u'))‖) =
        V⁻¹ * ∫ p in ball (w 0) δ ×ˢ polydisc w' δ, ‖g (e.symm p)‖ := by
      rw [integral_const_mul, ← integral_prod_symm _ hmeas_prod,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    have he_mp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℂ) 0).symm
    have hpre : e.symm ⁻¹' polydisc w δ = ball (w 0) δ ×ˢ polydisc w' δ := by
      ext ⟨z₀, u'⟩
      simp only [Set.mem_preimage, Set.mem_prod, polydisc, Set.mem_pi, Set.mem_univ,
        forall_true_left, Fin.forall_fin_succ]
      rfl
    have he_int : (∫ p in ball (w 0) δ ×ˢ polydisc w' δ, ‖g (e.symm p)‖) =
        ∫ u in polydisc w δ, ‖g u‖ := by
      rw [← hpre, ← he_mp.setIntegral_preimage_emb e.symm.measurableEmbedding
        (fun u ↦ ‖g u‖) (polydisc w δ)]
    calc ‖g w‖ ≤ V⁻¹ ^ r * ∫ u' in polydisc w' δ, ‖g (e.symm (w 0, u'))‖ := hIH
      _ ≤ V⁻¹ ^ r * ∫ u' in polydisc w' δ, V⁻¹ * ∫ z₀ in ball (w 0) δ, ‖g (e.symm (z₀, u'))‖ :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = V⁻¹ ^ (r + 1) * ∫ u in polydisc w δ, ‖g u‖ := by
          rw [hfub, he_int, pow_succ]; ring

private lemma volume_restrict_ball_le_smul_fockMeasure {r : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    volume.restrict (ball (0 : EuclideanSpace ℂ (Fin r)) R) ≤
      ENNReal.ofReal ((|lam| ^ r)⁻¹ * Real.exp (2 * |lam| * R ^ 2)) •
        (fockMeasure r lam).restrict (ball (0 : EuclideanSpace ℂ (Fin r)) R) := by
  have hpos : 0 < |lam| := abs_pos.mpr hlam
  let C : ℝ≥0∞ := ENNReal.ofReal ((|lam| ^ r)⁻¹ * Real.exp (2 * |lam| * R ^ 2))
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    ← setLIntegral_one (μ := volume) (s ∩ ball 0 R), Measure.restrict_apply hs,
    ← setLIntegral_one (μ := fockMeasure r lam) (s ∩ ball 0 R), fockMeasure_def,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
      (measurable_fockDensity r lam) _ (hs.inter isOpen_ball.measurableSet)
      (ae_of_all _ (fockDensity_lt_top r lam))]
  simp only [Pi.mul_apply, mul_one]
  rw [← lintegral_const_mul C (measurable_fockDensity r lam)]
  refine setLIntegral_mono (f := fun _ ↦ (1 : ℝ≥0∞))
    (g := fun z ↦ C * fockDensity r lam z)
    ((measurable_fockDensity r lam).const_mul C) fun z hz ↦ ?_
  have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz.2
  have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rw [abs_norm, abs_of_pos hR]; exact hzR.le)
  have hexp : Real.exp (-2 * |lam| * R ^ 2) ≤ Real.exp (-2 * |lam| * ‖z‖ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  simp only [C, fockDensity_apply]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = ((|lam| ^ r)⁻¹ * Real.exp (2 * |lam| * R ^ 2)) *
        (|lam| ^ r * Real.exp (-2 * |lam| * R ^ 2)) := by
        rw [mul_mul_mul_comm, inv_mul_cancel₀ (pow_ne_zero r hpos.ne'), one_mul, ← Real.exp_add]
        simp
    _ ≤ ((|lam| ^ r)⁻¹ * Real.exp (2 * |lam| * R ^ 2)) *
        (|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) := by gcongr

private lemma eLpNorm_restrict_ball_le_eLpNorm_fockMeasure {r : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {R : ℝ} (hR : 0 < R) (f : EuclideanSpace ℂ (Fin r) → ℂ) :
    eLpNorm f 2 (volume.restrict (ball (0 : EuclideanSpace ℂ (Fin r)) R)) ≤
      ENNReal.ofReal ((|lam| ^ r)⁻¹ * Real.exp (2 * |lam| * R ^ 2)) ^ (1 / (2 : ℝ)) *
        eLpNorm f 2 (fockMeasure r lam) :=
  calc eLpNorm f 2 (volume.restrict (ball 0 R))
      ≤ eLpNorm f 2 (ENNReal.ofReal ((|lam| ^ r)⁻¹ * Real.exp (2 * |lam| * R ^ 2)) •
          (fockMeasure r lam).restrict (ball 0 R)) :=
        eLpNorm_mono_measure f (volume_restrict_ball_le_smul_fockMeasure hlam hR)
    _ ≤ ENNReal.ofReal ((|lam| ^ r)⁻¹ * Real.exp (2 * |lam| * R ^ 2)) ^ (1 / (2 : ℝ≥0∞)).toReal •
          eLpNorm f 2 ((fockMeasure r lam).restrict (ball 0 R)) :=
        eLpNorm_smul_measure_le _ f 2 _
    _ ≤ ENNReal.ofReal ((|lam| ^ r)⁻¹ * Real.exp (2 * |lam| * R ^ 2)) ^ (1 / (2 : ℝ)) *
          eLpNorm f 2 (fockMeasure r lam) := by
        simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
        gcongr
        exact Measure.restrict_le_self

private lemma norm_le_l2_ball_of_differentiable {r : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℂ (Fin r) → ℂ, Differentiable ℂ f →
      ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin r)) R,
        ‖f z‖ₑ ≤ ENNReal.ofReal C * eLpNorm f 2 (fockMeasure r lam) := by
  let δ : ℝ := 1 / (Real.sqrt r + 1)
  have hδ : 0 < δ := by positivity
  let e := MeasurableEquiv.toLp 2 (Fin r → ℂ)
  let V : ℝ≥0∞ := volume (ball (0 : ℂ) δ)
  have hVpos : 0 < V.toReal := measureReal_ball_complex_pos hδ
  have hVfin : V < ∞ := measure_ball_lt_top
  let Cball : ℝ≥0∞ := ENNReal.ofReal ((|lam| ^ r)⁻¹ * Real.exp (2 * |lam| * (R + 1) ^ 2))
  let C : ℝ :=
    (V.toReal⁻¹ ^ r * ((V ^ r) ^ (1 / 2 : ℝ)).toReal) * (Cball ^ (1 / 2 : ℝ)).toReal + 1
  have hpos : 0 < |lam| := abs_pos.mpr hlam
  refine ⟨C, by positivity, fun f hf z hz ↦ ?_⟩
  have he_diff : Differentiable ℂ (f ∘ e) :=
    hf.comp (ContinuousLinearEquiv.differentiable (EuclideanSpace.equiv (Fin r) ℂ).symm)
  have hmp_symm := PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin r ↦ ℂ)
  have hpoly := norm_le_polydisc_integral r (f ∘ e) he_diff z.ofLp hδ
  have hze : e z.ofLp = z := rfl
  dsimp only [Function.comp_apply] at hpoly
  rw [hze] at hpoly
  let S : Set (EuclideanSpace ℂ (Fin r)) := e.symm ⁻¹' polydisc z.ofLp δ
  have hS_sub : S ⊆ ball 0 (R + 1) := by
    intro v hv
    rw [mem_ball_zero_iff] at hz ⊢
    have hv_norm : ‖v - z‖ < 1 := by
      have hsq : ‖v - z‖ ^ 2 = ∑ j : Fin r, ‖(v.ofLp j : ℂ) - (z.ofLp j : ℂ)‖ ^ 2 := by
        simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq (v - z)
      have hterm : ∀ j : Fin r, ‖(v.ofLp j : ℂ) - (z.ofLp j : ℂ)‖ ^ 2 < δ ^ 2 := fun j ↦ by
        have hj' : e.symm v j ∈ ball (z.ofLp j) δ := hv j (Set.mem_univ j)
        have hj : dist (v.ofLp j) (z.ofLp j) < δ := by simpa [e] using hj'
        rw [dist_eq_norm] at hj
        exact sq_lt_sq' (by linarith [norm_nonneg (v.ofLp j - z.ofLp j)]) hj
      by_cases hr0 : r = 0
      · subst hr0
        have hvz : v - z = 0 := Subsingleton.elim (v - z) 0
        rw [hvz, norm_zero]
        norm_num
      · have hsum_lt : ‖v - z‖ ^ 2 < r * δ ^ 2 := by
          rw [hsq]
          calc ∑ j : Fin r, ‖(v.ofLp j : ℂ) - (z.ofLp j : ℂ)‖ ^ 2
              < ∑ _ : Fin r, δ ^ 2 := Finset.sum_lt_sum_of_nonempty
                  (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr0)))
                  fun j _ ↦ hterm j
            _ = r * δ ^ 2 := by simp
        have hlt1 : (r : ℝ) * δ ^ 2 < 1 := by
          have hrs : (r : ℝ) = Real.sqrt r ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg r)).symm
          have hmul : Real.sqrt r * δ = Real.sqrt r / (Real.sqrt r + 1) := by
            simp [δ, div_eq_mul_inv]
          rw [hrs, ← mul_pow, hmul]
          exact pow_lt_one₀ (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
            two_ne_zero
        nlinarith [norm_nonneg (v - z)]
    calc ‖v‖ ≤ ‖z‖ + ‖v - z‖ := norm_le_insert' v z
      _ < R + 1 := by linarith
  have hint_eq : (∫ u in polydisc z.ofLp δ, ‖f (e u)‖) = ∫ v in S, ‖f v‖ := by
    have h1 := hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun u ↦ ‖f (e u)‖) (polydisc z.ofLp δ)
    have hfn : (fun v ↦ ‖f (e (e.symm v))‖) = fun v ↦ ‖f v‖ := by
      ext v; simp [e]
    rw [hfn] at h1
    exact h1.symm
  have hS_vol : volume S = V ^ r := by
    rw [show S = e.symm ⁻¹' polydisc z.ofLp δ from rfl,
      hmp_symm.measure_preimage (measurableSet_polydisc z.ofLp δ).nullMeasurableSet,
      volume_polydisc]
  have hS_meas : MeasurableSet S := e.symm.measurable (measurableSet_polydisc z.ofLp δ)
  have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    one_le_two (hf.continuous.aestronglyMeasurable.mono_measure (Measure.restrict_le_self))
    (μ := volume.restrict S)
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hS_vol] at hbound
  have hpow : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / 2 := by norm_num
  rw [hpow] at hbound
  have hle2 : eLpNorm f 2 (volume.restrict S) ≤ eLpNorm f 2 (volume.restrict (ball 0 (R + 1))) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hS_sub le_rfl)
  have heLp_all := hle2.trans (eLpNorm_restrict_ball_le_eLpNorm_fockMeasure hlam (by positivity) f)
  have hfaes : AEStronglyMeasurable f (volume.restrict S) :=
    hf.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hf_int : (∫ v in S, ‖f v‖) = (eLpNorm f 1 (volume.restrict S)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hfaes]
    exact integral_norm_eq_lintegral_eNorm hfaes
  by_cases htop : eLpNorm f 2 (fockMeasure r lam) = ∞
  · rw [htop, ENNReal.mul_top (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  have hfin_rhs : Cball ^ (1 / 2 : ℝ) * eLpNorm f 2 (fockMeasure r lam) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) htop
  have hfin_prod : (eLpNorm f 2 (volume.restrict S) * (V ^ r) ^ (1 / 2 : ℝ)) ≠ ∞ := by
    refine ENNReal.mul_ne_top (ne_top_of_le_ne_top hfin_rhs heLp_all) ?_
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.pow_lt_top hVfin).ne
  have h1_real : (eLpNorm f 1 (volume.restrict S)).toReal ≤
      (eLpNorm f 2 (fockMeasure r lam)).toReal * (Cball ^ (1 / 2 : ℝ)).toReal *
        ((V ^ r) ^ (1 / 2 : ℝ)).toReal := by
    have htr1 := ENNReal.toReal_mono hfin_prod hbound
    have htr2 := ENNReal.toReal_mono hfin_rhs heLp_all
    rw [ENNReal.toReal_mul] at htr1 htr2
    calc (eLpNorm f 1 (volume.restrict S)).toReal
        ≤ (eLpNorm f 2 (volume.restrict S)).toReal * ((V ^ r) ^ (1 / 2 : ℝ)).toReal := htr1
      _ ≤ ((Cball ^ (1 / 2 : ℝ)).toReal * (eLpNorm f 2 (fockMeasure r lam)).toReal) *
          ((V ^ r) ^ (1 / 2 : ℝ)).toReal := mul_le_mul_of_nonneg_right htr2 (by positivity)
      _ = _ := by ring
  have hreal_bound : ‖f z‖ ≤ C * (eLpNorm f 2 (fockMeasure r lam)).toReal := by
    calc ‖f z‖ ≤ V.toReal⁻¹ ^ r * ∫ v in S, ‖f v‖ := by rw [← hint_eq]; exact hpoly
      _ = V.toReal⁻¹ ^ r * (eLpNorm f 1 (volume.restrict S)).toReal := by rw [hf_int]
      _ ≤ V.toReal⁻¹ ^ r * ((eLpNorm f 2 (fockMeasure r lam)).toReal *
          (Cball ^ (1 / 2 : ℝ)).toReal * ((V ^ r) ^ (1 / 2 : ℝ)).toReal) :=
          mul_le_mul_of_nonneg_left h1_real (by positivity)
      _ = (V.toReal⁻¹ ^ r * ((V ^ r) ^ (1 / 2 : ℝ)).toReal) * (Cball ^ (1 / 2 : ℝ)).toReal *
          (eLpNorm f 2 (fockMeasure r lam)).toReal := by ring
      _ ≤ C * (eLpNorm f 2 (fockMeasure r lam)).toReal := by
          refine mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
  rw [← ofReal_norm (f z), ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- The complex linear submodule of `Lp ℂ 2 (fockMeasure r lam)` of classes admitting an entire
representative on `EuclideanSpace ℂ (Fin r)`. -/
@[expose] def fockSubmodule (r : ℕ) (lam : ℝ) :
    Submodule ℂ (Lp ℂ 2 (fockMeasure r lam)) where
  carrier :=
    {u | ∃ f : EuclideanSpace ℂ (Fin r) → ℂ, Differentiable ℂ f ∧ u =ᵐ[fockMeasure r lam] f}
  zero_mem' := ⟨0, differentiable_const 0, by simpa using Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := fun {u v} ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
    ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

theorem mem_fockSubmodule_iff {r : ℕ} {lam : ℝ} {u : Lp ℂ 2 (fockMeasure r lam)} :
    u ∈ fockSubmodule r lam ↔
      ∃ f : EuclideanSpace ℂ (Fin r) → ℂ, Differentiable ℂ f ∧ u =ᵐ[fockMeasure r lam] f :=
  Iff.rfl

/-- For `lam ≠ 0`, `fockSubmodule r lam` is closed in `Lp ℂ 2 (fockMeasure r lam)`. -/
theorem isClosed_fockSubmodule (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    IsClosed (fockSubmodule r lam : Set (Lp ℂ 2 (fockMeasure r lam))) := by
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_
  choose f hf hu using hv
  have hunif : ∀ R > (0 : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ m n : ℕ, ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin r)) R,
        ‖f m z - f n z‖ ≤ C * ‖v m - v n‖ := fun R hR ↦ by
    obtain ⟨C, hC, hbd⟩ := norm_le_l2_ball_of_differentiable (r := r) hlam hR
    refine ⟨C, hC, fun m n z hz ↦ ?_⟩
    have hmn := hbd (f m - f n) ((hf m).sub (hf n)) z hz
    have hae_sub : (f m - f n : EuclideanSpace ℂ (Fin r) → ℂ) =ᵐ[fockMeasure r lam]
        (v m - v n : Lp ℂ 2 (fockMeasure r lam)) :=
      ((hu m).sub (hu n)).symm.trans (Lp.coeFn_sub (v m) (v n)).symm
    rw [eLpNorm_congr_ae hae_sub,
      show eLpNorm (v m - v n : Lp ℂ 2 (fockMeasure r lam)) 2 (fockMeasure r lam) =
        ENNReal.ofReal ‖v m - v n‖ from by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)],
      ← ENNReal.ofReal_mul hC.le, ← ofReal_norm ((f m - f n) z)] at hmn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmn
  let g : EuclideanSpace ℂ (Fin r) → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hconv : ∀ R > (0 : ℝ), TendstoUniformlyOn f g atTop (ball 0 R) := fun R hR ↦ by
    obtain ⟨C, hC, hbd⟩ := hunif R hR
    have hpt : ∀ z ∈ ball 0 R, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := fun z hz ↦ by
      have hc : CauchySeq (fun n ↦ f n z) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / C) (div_pos hε hC)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        rw [dist_eq_norm]
        calc ‖f m z - f n z‖ ≤ C * ‖v m - v n‖ := hbd m n z hz
          _ = C * dist (v m) (v n) := by rw [dist_eq_norm]
          _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN m hm n hn) hC
          _ = ε := mul_div_cancel₀ ε hC.ne'
      exact hc.tendsto_limUnder
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / (2 * C)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
    have hle : ‖g z - f n z‖ ≤ ε / 2 := by
      refine le_of_tendsto (Tendsto.norm ((hpt z hz).sub_const (f n z))) ?_
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      calc ‖f m z - f n z‖ ≤ C * ‖v m - v n‖ := hbd m n z hz
        _ = C * dist (v m) (v n) := by rw [dist_eq_norm]
        _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (hN m hm n hn).le hC.le
        _ = ε / 2 := by field_simp [hC.ne']
    rw [dist_eq_norm]
    linarith
  have hg_diff : Differentiable ℂ g := by
    intro z
    have hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin r)) (‖z‖ + 1) := by simp
    have hd := (hconv (‖z‖ + 1) (by positivity)).differentiableOn
      (Eventually.of_forall fun n ↦ (hf n).differentiableOn) isOpen_ball
    exact hd.differentiableAt (isOpen_ball.mem_nhds hz)
  refine ⟨g, hg_diff, ?_⟩
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hns_lim, ae_all_iff.2 hu] with z hz hzu
  have hpt : Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) :=
    (hconv (‖z‖ + 1) (by positivity)).tendsto_at (by simp)
  exact tendsto_nhds_unique hz ((hpt.comp hns.tendsto_atTop).congr fun n ↦ (hzu (ns n)).symm)

/-- Multidimensional Bargmann–Fock Hilbert space $\mathcal{H}^\lambda(\mathbb{C}^r)$ of entire
functions square-integrable against `fockMeasure r lam`. -/
@[expose] def FockSpace (r : ℕ) (lam : ℝ) : Type := ↥(fockSubmodule r lam)

namespace FockSpace

instance instNormedAddCommGroup (r : ℕ) (lam : ℝ) : NormedAddCommGroup (FockSpace r lam) :=
  inferInstanceAs (NormedAddCommGroup ↥(fockSubmodule r lam))

instance instInnerProductSpace (r : ℕ) (lam : ℝ) : InnerProductSpace ℂ (FockSpace r lam) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(fockSubmodule r lam))

/-- Embedding of `FockSpace r lam` into `Lp ℂ 2 (fockMeasure r lam)`. -/
@[expose] def toLp (r : ℕ) (lam : ℝ) (f : FockSpace r lam) : Lp ℂ 2 (fockMeasure r lam) :=
  (f : ↥(fockSubmodule r lam)).1

theorem toLp_injective (r : ℕ) (lam : ℝ) : Function.Injective (toLp r lam) :=
  fun _ _ h ↦ Subtype.ext h

@[simp] theorem toLp_zero (r : ℕ) (lam : ℝ) : toLp r lam 0 = 0 := rfl
@[simp] theorem toLp_neg (r : ℕ) (lam : ℝ) (f : FockSpace r lam) :
    toLp r lam (-f) = -toLp r lam f := rfl
@[simp] theorem norm_toLp (r : ℕ) (lam : ℝ) (f : FockSpace r lam) : ‖toLp r lam f‖ = ‖f‖ := rfl
@[simp] theorem toLp_add (r : ℕ) (lam : ℝ) (f g : FockSpace r lam) :
    toLp r lam (f + g) = toLp r lam f + toLp r lam g := rfl
@[simp] theorem toLp_sub (r : ℕ) (lam : ℝ) (f g : FockSpace r lam) :
    toLp r lam (f - g) = toLp r lam f - toLp r lam g := rfl
@[simp] theorem toLp_smul (r : ℕ) (lam : ℝ) (c : ℂ) (f : FockSpace r lam) :
    toLp r lam (c • f) = c • toLp r lam f := rfl
@[simp] theorem inner_toLp (r : ℕ) (lam : ℝ) (f g : FockSpace r lam) :
    ⟪toLp r lam f, toLp r lam g⟫_ℂ = ⟪f, g⟫_ℂ := rfl

private lemma isClosed_fockSubmodule_all (r : ℕ) (lam : ℝ) :
    IsClosed (fockSubmodule r lam : Set (Lp ℂ 2 (fockMeasure r lam))) := by
  by_cases hlam : lam ≠ 0
  · exact isClosed_fockSubmodule r hlam
  · push Not at hlam
    subst hlam
    rcases r with _ | r
    · have huniv : (fockSubmodule 0 0 : Set (Lp ℂ 2 (fockMeasure 0 0))) = Set.univ := by
        ext u
        refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        refine ⟨fun _ ↦ u 0, differentiable_const _, .of_forall fun z ↦ ?_⟩
        rw [Subsingleton.elim z 0]
      rw [huniv]
      exact isClosed_univ
    · have hmeas0 : fockMeasure (r + 1) 0 = 0 :=
        Measure.ext fun s hs ↦ by simp [fockMeasure_def, withDensity_apply _ hs, fockDensity_apply]
      have huniv :
          (fockSubmodule (r + 1) 0 : Set (Lp ℂ 2 (fockMeasure (r + 1) 0))) = Set.univ := by
        ext u
        refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        refine ⟨0, differentiable_const 0, ?_⟩
        change ∀ᵐ z ∂fockMeasure (r + 1) 0, (u : EuclideanSpace ℂ (Fin (r + 1)) → ℂ) z = 0
        rw [ae_iff]
        exact congrArg (fun μ : Measure (EuclideanSpace ℂ (Fin (r + 1))) ↦
          μ {a | ¬ (u : EuclideanSpace ℂ (Fin (r + 1)) → ℂ) a = 0}) hmeas0
      rw [huniv]
      exact isClosed_univ

instance instCompleteSpace (r : ℕ) (lam : ℝ) : CompleteSpace (FockSpace r lam) :=
  (isClosed_fockSubmodule_all r lam).completeSpace_coe

theorem exists_norm_choose_le (r : ℕ) (lam : ℝ) [hlam : Fact (lam ≠ 0)]
    (z : EuclideanSpace ℂ (Fin r)) :
    ∃ C : ℝ, ∀ g : FockSpace r lam,
      ‖(g : ↥(fockSubmodule r lam)).2.choose z‖ ≤ C * ‖g‖ := by
  obtain ⟨C, hC, hbd⟩ := norm_le_l2_ball_of_differentiable (r := r) hlam.out
    (show 0 < ‖z‖ + 1 by positivity)
  refine ⟨C, fun g ↦ ?_⟩
  let fg := (g : ↥(fockSubmodule r lam)).2.choose
  have hfg_diff := (g : ↥(fockSubmodule r lam)).2.choose_spec.1
  have hfg_ae : toLp r lam g =ᵐ[fockMeasure r lam] fg :=
    (g : ↥(fockSubmodule r lam)).2.choose_spec.2
  have hmn := hbd fg hfg_diff z (by simp)
  rw [eLpNorm_congr_ae hfg_ae.symm,
    show eLpNorm (toLp r lam g) 2 (fockMeasure r lam) = ENNReal.ofReal ‖g‖ from by
      rw [← norm_toLp r lam g, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)],
    ← ENNReal.ofReal_mul hC.le, ← ofReal_norm (fg z)] at hmn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmn

instance instRKHS (r : ℕ) (lam : ℝ) [hlam : Fact (lam ≠ 0)] :
    RKHS ℂ (FockSpace r lam) (EuclideanSpace ℂ (Fin r)) ℂ where
  coeCLM := ContinuousLinearMap.pi fun z ↦ LinearMap.mkContinuousOfExistsBound
    { toFun := fun f ↦ (f : ↥(fockSubmodule r lam)).2.choose z
      map_add' := fun f g ↦ congrFun (Measure.eq_of_ae_eq
        (((f + g : ↥(fockSubmodule r lam)).2.choose_spec.2).symm.trans
          ((Lp.coeFn_add (toLp r lam f) (toLp r lam g)).trans
            ((f : ↥(fockSubmodule r lam)).2.choose_spec.2.add
              (g : ↥(fockSubmodule r lam)).2.choose_spec.2)))
        (f + g : ↥(fockSubmodule r lam)).2.choose_spec.1.continuous
        ((f : ↥(fockSubmodule r lam)).2.choose_spec.1.add
          (g : ↥(fockSubmodule r lam)).2.choose_spec.1).continuous) z
      map_smul' := fun c f ↦ by
        simpa using congrFun (Measure.eq_of_ae_eq
          (((c • f : ↥(fockSubmodule r lam)).2.choose_spec.2).symm.trans
            ((Lp.coeFn_smul c (toLp r lam f)).trans
              ((f : ↥(fockSubmodule r lam)).2.choose_spec.2.const_smul c)))
          (c • f : ↥(fockSubmodule r lam)).2.choose_spec.1.continuous
          ((f : ↥(fockSubmodule r lam)).2.choose_spec.1.const_smul c).continuous) z }
    (exists_norm_choose_le r lam z)
  coeCLM_injective := fun f g hfg ↦ toLp_injective r lam <| Lp.ext <| by
    filter_upwards [(f : ↥(fockSubmodule r lam)).2.choose_spec.2,
      (g : ↥(fockSubmodule r lam)).2.choose_spec.2] with z hf hg
    have hz : (f : ↥(fockSubmodule r lam)).2.choose z =
      (g : ↥(fockSubmodule r lam)).2.choose z := congrFun hfg z
    dsimp only [toLp]; rw [hf, hg, hz]

/-- Construct an element of `FockSpace r lam` from an entire `L²(fockMeasure r lam)` function. -/
@[expose] def ofEntire {r : ℕ} {lam : ℝ} {f : EuclideanSpace ℂ (Fin r) → ℂ}
    (hf : Differentiable ℂ f) (hm : MemLp f 2 (fockMeasure r lam)) : FockSpace r lam :=
  ⟨hm.toLp f, ⟨f, hf, hm.coeFn_toLp⟩⟩

theorem ofEntire_def {r : ℕ} {lam : ℝ} {f : EuclideanSpace ℂ (Fin r) → ℂ}
    (hf : Differentiable ℂ f) (hm : MemLp f 2 (fockMeasure r lam)) :
    ofEntire hf hm = ⟨hm.toLp f, ⟨f, hf, hm.coeFn_toLp⟩⟩ := rfl

section RKHSAPI

variable {r : ℕ} {lam : ℝ}

@[fun_prop] theorem differentiable (f : FockSpace r lam) [Fact (lam ≠ 0)] :
    Differentiable ℂ (f : _ → ℂ) := (f : ↥(fockSubmodule r lam)).2.choose_spec.1

@[fun_prop] theorem continuous (f : FockSpace r lam) [Fact (lam ≠ 0)] :
    Continuous (f : _ → ℂ) := (differentiable f).continuous

theorem coeFn_ae_eq (f : FockSpace r lam) [Fact (lam ≠ 0)] :
    toLp r lam f =ᵐ[fockMeasure r lam] (f : EuclideanSpace ℂ (Fin r) → ℂ) :=
  (f : ↥(fockSubmodule r lam)).2.choose_spec.2

theorem eq_of_ae_eq (f : FockSpace r lam) {g : EuclideanSpace ℂ (Fin r) → ℂ}
    (hg : Differentiable ℂ g) (hu : toLp r lam f =ᵐ[fockMeasure r lam] g)
    [Fact (lam ≠ 0)] : (f : EuclideanSpace ℂ (Fin r) → ℂ) = g :=
  Measure.eq_of_ae_eq ((coeFn_ae_eq f).symm.trans hu) (continuous f) hg.continuous

theorem memLp (f : FockSpace r lam) [Fact (lam ≠ 0)] :
    MemLp (f : EuclideanSpace ℂ (Fin r) → ℂ) 2 (fockMeasure r lam) :=
  (Lp.memLp (toLp r lam f)).ae_eq (coeFn_ae_eq f)

@[simp] theorem ofEntire_apply {f : EuclideanSpace ℂ (Fin r) → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (fockMeasure r lam)) (z : EuclideanSpace ℂ (Fin r)) [Fact (lam ≠ 0)] :
    ofEntire hf hm z = f z :=
  congrFun (eq_of_ae_eq (ofEntire hf hm) hf hm.coeFn_toLp) z

@[simp] theorem coe_ofEntire {f : EuclideanSpace ℂ (Fin r) → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (fockMeasure r lam)) [Fact (lam ≠ 0)] :
    ((ofEntire hf hm : FockSpace r lam) : EuclideanSpace ℂ (Fin r) → ℂ) = f :=
  funext fun z ↦ ofEntire_apply hf hm z

instance instNontrivial (r : ℕ) (lam : ℝ) [Fact (lam ≠ 0)] : Nontrivial (FockSpace r lam) :=
  ⟨ofEntire (differentiable_const 1) (memLp_const 1), 0, fun h ↦ by
    simpa using congrArg (fun g : FockSpace r lam ↦ g 0) h⟩

theorem norm_sq_eq_integral (f : FockSpace r lam) [Fact (lam ≠ 0)] :
    ‖f‖ ^ 2 = ∫ z : EuclideanSpace ℂ (Fin r), ‖f z‖ ^ 2 ∂fockMeasure r lam := by
  rw [← norm_toLp, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← RCLike.reCLM_apply,
    ← RCLike.reCLM.integral_comp_comm
      (L2.integrable_inner (𝕜 := ℂ) (toLp r lam f) (toLp r lam f))]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq f] with z hz
  change RCLike.re ⟪(toLp r lam f : _ → ℂ) z, (toLp r lam f : _ → ℂ) z⟫_ℂ = ‖f z‖ ^ 2
  rw [hz, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem integrable_norm_sq (f : FockSpace r lam) [Fact (lam ≠ 0)] :
    Integrable (fun z : EuclideanSpace ℂ (Fin r) ↦ ‖f z‖ ^ 2) (fockMeasure r lam) :=
  (memLp_two_iff_integrable_sq_norm (continuous f).aestronglyMeasurable).mp (memLp f)

theorem integrable_conj_mul (f g : FockSpace r lam) [Fact (lam ≠ 0)] :
    Integrable (fun z : EuclideanSpace ℂ (Fin r) ↦ conj (f z) * g z) (fockMeasure r lam) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (toLp r lam f) (toLp r lam g)).congr ?_
  filter_upwards [coeFn_ae_eq f, coeFn_ae_eq g] with z hf hg
  change ⟪(toLp r lam f : _ → ℂ) z, (toLp r lam g : _ → ℂ) z⟫_ℂ = conj (f z) * g z
  rw [RCLike.inner_apply, hf, hg, mul_comm]

theorem inner_eq_integral (f g : FockSpace r lam) [Fact (lam ≠ 0)] :
    ⟪f, g⟫_ℂ = ∫ z : EuclideanSpace ℂ (Fin r), conj (f z) * g z ∂fockMeasure r lam := by
  rw [← inner_toLp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq f, coeFn_ae_eq g] with z hf hg
  change ⟪(toLp r lam f : _ → ℂ) z, (toLp r lam g : _ → ℂ) z⟫_ℂ = conj (f z) * g z
  rw [RCLike.inner_apply, hf, hg, mul_comm]

/-- L100 norm scaling: `∫ exp(-2|λ||z|^2) |F(z)|^2 dz = |λ|^{-r} ‖F‖^2`. -/
theorem integral_exp_mul_norm_sq_eq (F : FockSpace r lam) [hlam : Fact (lam ≠ 0)] :
    (∫ z : EuclideanSpace ℂ (Fin r), Real.exp (-2 * |lam| * ‖z‖ ^ 2) * ‖F z‖ ^ 2) =
      (|lam| ^ r)⁻¹ * ‖F‖ ^ 2 := by
  have hpos : 0 < |lam| := abs_pos.mpr hlam.out
  have h1 := F.norm_sq_eq_integral
  rw [integral_fockMeasure] at h1
  have heq : (fun z : EuclideanSpace ℂ (Fin r) ↦
      (|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) • ‖F z‖ ^ 2) =
      fun z ↦ |lam| ^ r * (Real.exp (-2 * |lam| * ‖z‖ ^ 2) * ‖F z‖ ^ 2) := by
    ext z; simp only [smul_eq_mul]; ring
  rw [heq, integral_const_mul] at h1
  rw [h1, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hpos.ne'), one_mul]

end RKHSAPI

end FockSpace

end FockSpaceSection

/-! ### Bargmann–Fock Representations, Orthonormal Monomials, and L103 Erratum -/

section BargmannFockReps

private lemma isStronglyContinuousUnitary_of_isometry {G H : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* (H →L[ℂ] H)) (hnorm : ∀ p v, ‖ρ p v‖ = ‖v‖)
    (hcont : ∀ v, Continuous fun p ↦ ρ p v) :
    HomogeneousGroup.IsStronglyContinuousUnitary ρ := by
  refine ⟨fun p ↦ ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_, hcont⟩
  rw [ContinuousLinearMap.adjoint_inner_right]
  let U : H →ₗᵢ[ℂ] H := LinearIsometry.mk (ρ p).toLinearMap (hnorm p)
  have hinv : ρ p (ρ p⁻¹ v) = v := by
    change (ρ p * ρ p⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  calc ⟪ρ p u, v⟫_ℂ = ⟪U u, U (ρ p⁻¹ v)⟫_ℂ := by simp [U, hinv]
    _ = ⟪u, ρ p⁻¹ v⟫_ℂ := U.inner_map_map u (ρ p⁻¹ v)

private def zConj {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j ↦ conj (z j : ℂ)

private lemma zConj_zero {n : ℕ} : zConj (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  ext j; simp [zConj]

private lemma zConj_add {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    zConj (u + v) = zConj u + zConj v := by
  ext j; simp [zConj]

private lemma norm_zConj {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : ‖zConj z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 : ‖zConj z‖ ^ 2 = ∑ j : Fin n, ‖conj (z j : ℂ)‖ ^ 2 := by
    simpa [zConj, Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq (zConj z)
  have h2 : ‖z‖ ^ 2 = ∑ j : Fin n, ‖(z j : ℂ)‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq z
  rw [h1, h2]
  simp

private lemma inner_zConj {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (zConj u) (zConj v) = conj (inner ℂ u v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [zConj, RCLike.inner_apply, mul_comm]

private lemma continuous_zConj {n : ℕ} : Continuous (zConj (n := n)) :=
  (ContinuousLinearEquiv.continuous
    (EuclideanSpace.equiv (Fin n) ℂ).symm).comp
      (continuous_pi fun j ↦
        Complex.continuous_conj.comp ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous))

private def fockWeylFun {n : ℕ} (lam : ℝ) (ξ : EuclideanSpace ℂ (Fin n)) (t : ℝ)
    (F : EuclideanSpace ℂ (Fin n) → ℂ) (w : EuclideanSpace ℂ (Fin n)) : ℂ :=
  Complex.exp (-(Complex.I * (lam : ℂ) * (t : ℂ)) +
    ((|lam| : ℝ) : ℂ) * (2 * inner ℂ ξ w - ((‖ξ‖ ^ 2 : ℝ) : ℂ))) * F (w - ξ)

private lemma differentiable_fockWeylFun {n : ℕ} (lam : ℝ) (ξ : EuclideanSpace ℂ (Fin n)) (t : ℝ)
    {F : EuclideanSpace ℂ (Fin n) → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (fockWeylFun lam ξ t F) := by
  unfold fockWeylFun
  have hinn : Differentiable ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ inner ℂ ξ w) :=
    (innerSL ℂ ξ).differentiable
  refine (Complex.differentiable_exp.comp ?_).mul (hF.comp (differentiable_id.sub_const ξ))
  exact ((hinn.const_mul 2).sub_const _).const_mul _ |>.const_add _

private lemma norm_sq_fockWeylFun_weighted {n : ℕ} (lam : ℝ) (ξ : EuclideanSpace ℂ (Fin n))
    (t : ℝ) (F : EuclideanSpace ℂ (Fin n) → ℂ) (w : EuclideanSpace ℂ (Fin n)) :
    (|lam| ^ n * Real.exp (-2 * |lam| * ‖w‖ ^ 2)) • ‖fockWeylFun lam ξ t F w‖ ^ 2 =
      (|lam| ^ n * Real.exp (-2 * |lam| * ‖w - ξ‖ ^ 2)) • ‖F (w - ξ)‖ ^ 2 := by
  unfold fockWeylFun
  have hre : (-(Complex.I * (lam : ℂ) * (t : ℂ)) +
      ((|lam| : ℝ) : ℂ) * (2 * inner ℂ ξ w - ((‖ξ‖ ^ 2 : ℝ) : ℂ))).re =
      |lam| * (2 * (inner ℂ ξ w).re - ‖ξ‖ ^ 2) := by
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re]
    norm_num
  have hsub : ‖w - ξ‖ ^ 2 = ‖w‖ ^ 2 - 2 * (inner ℂ ξ w).re + ‖ξ‖ ^ 2 := by
    have h := norm_sub_sq (𝕜 := ℂ) w ξ
    have hir : RCLike.re (inner ℂ w ξ) = (inner ℂ ξ w).re := by
      rw [← inner_conj_symm ξ w, RCLike.re_eq_complex_re, Complex.conj_re]
    linarith
  simp only [smul_eq_mul, norm_mul, mul_pow, Complex.norm_exp, hre, ← Real.exp_nat_mul,
    Nat.cast_ofNat]
  calc (|lam| ^ n * Real.exp (-2 * |lam| * ‖w‖ ^ 2)) *
        (Real.exp (2 * (|lam| * (2 * (inner ℂ ξ w).re - ‖ξ‖ ^ 2))) * ‖F (w - ξ)‖ ^ 2)
      = |lam| ^ n * (Real.exp (-2 * |lam| * ‖w‖ ^ 2) *
          Real.exp (2 * (|lam| * (2 * (inner ℂ ξ w).re - ‖ξ‖ ^ 2)))) * ‖F (w - ξ)‖ ^ 2 := by ring
    _ = (|lam| ^ n * Real.exp (-2 * |lam| * ‖w - ξ‖ ^ 2)) * ‖F (w - ξ)‖ ^ 2 := by
        rw [← Real.exp_add, show -2 * |lam| * ‖w‖ ^ 2 +
          2 * (|lam| * (2 * (inner ℂ ξ w).re - ‖ξ‖ ^ 2)) = -2 * |lam| * ‖w - ξ‖ ^ 2 by
            rw [hsub]; ring]

private lemma memLp_fockWeylFun {n : ℕ} {lam : ℝ} [hlam : Fact (lam ≠ 0)]
    (ξ : EuclideanSpace ℂ (Fin n)) (t : ℝ) (F : FockSpace n lam) :
    MemLp (fockWeylFun lam ξ t F) 2 (fockMeasure n lam) := by
  have hcont : Continuous (fockWeylFun lam ξ t F) :=
    (differentiable_fockWeylFun lam ξ t F.differentiable).continuous
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable, integrable_fockMeasure_iff]
  simp_rw [norm_sq_fockWeylFun_weighted lam ξ t F]
  have hF_int : Integrable (fun w : EuclideanSpace ℂ (Fin n) ↦
      (|lam| ^ n * Real.exp (-2 * |lam| * ‖w‖ ^ 2)) • ‖F w‖ ^ 2) volume :=
    (integrable_fockMeasure_iff n lam).mp F.integrable_norm_sq
  exact (measurePreserving_sub_right volume ξ).integrable_comp_of_integrable hF_int

private lemma norm_sq_fockWeylFun_integral {n : ℕ} {lam : ℝ} [hlam : Fact (lam ≠ 0)]
    (ξ : EuclideanSpace ℂ (Fin n)) (t : ℝ) (F : FockSpace n lam) :
    (∫ w : EuclideanSpace ℂ (Fin n), ‖fockWeylFun lam ξ t F w‖ ^ 2 ∂fockMeasure n lam) =
      ‖F‖ ^ 2 := by
  rw [FockSpace.norm_sq_eq_integral, integral_fockMeasure, integral_fockMeasure]
  simp_rw [norm_sq_fockWeylFun_weighted lam ξ t F]
  exact integral_sub_right_eq_self (μ := volume) (fun w : EuclideanSpace ℂ (Fin n) ↦
    (|lam| ^ n * Real.exp (-2 * |lam| * ‖w‖ ^ 2)) • ‖F w‖ ^ 2) ξ

private def fockWeylOp (n : ℕ) (lam : ℝ) [hlam : Fact (lam ≠ 0)]
    (ξ : EuclideanSpace ℂ (Fin n)) (t : ℝ) : FockSpace n lam →L[ℂ] FockSpace n lam :=
  LinearMap.mkContinuous
    { toFun := fun F ↦
        FockSpace.ofEntire (differentiable_fockWeylFun lam ξ t F.differentiable)
          (memLp_fockWeylFun ξ t F)
      map_add' := fun F G ↦ by ext w; simp [fockWeylFun, mul_add]
      map_smul' := fun c F ↦ by ext w; simp [fockWeylFun, mul_left_comm] }
    1
    fun F ↦ by
      rw [one_mul]
      refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
      rw [FockSpace.norm_sq_eq_integral, ← norm_sq_fockWeylFun_integral ξ t F]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      change ‖(FockSpace.ofEntire (differentiable_fockWeylFun lam ξ t F.differentiable)
        (memLp_fockWeylFun ξ t F) : _ → ℂ) w‖ ^ 2 = _
      rw [FockSpace.ofEntire_apply]

private lemma norm_fockWeylOp (n : ℕ) (lam : ℝ) [hlam : Fact (lam ≠ 0)]
    (ξ : EuclideanSpace ℂ (Fin n)) (t : ℝ) (F : FockSpace n lam) :
    ‖fockWeylOp n lam ξ t F‖ = ‖F‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [FockSpace.norm_sq_eq_integral, ← norm_sq_fockWeylFun_integral ξ t F]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  change ‖(FockSpace.ofEntire (differentiable_fockWeylFun lam ξ t F.differentiable)
    (memLp_fockWeylFun ξ t F) : _ → ℂ) w‖ ^ 2 = _
  rw [FockSpace.ofEntire_apply]

private lemma tendsto_fockWeylOp_at_one {n : ℕ} {lam : ℝ} [hlam : Fact (lam ≠ 0)]
    (ξ : CRHeisenberg n → EuclideanSpace ℂ (Fin n)) (hξ_cont : Continuous ξ) (hξ_one : ξ 1 = 0)
    (F : FockSpace n lam) :
    Tendsto (fun p : CRHeisenberg n ↦ fockWeylOp n lam (ξ p) p.vert F) (𝓝 1) (𝓝 F) := by
  have hinner : Tendsto (fun p : CRHeisenberg n ↦
      ⟪fockWeylOp n lam (ξ p) p.vert F - F, F⟫_ℂ) (𝓝 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htail_lim : Tendsto (fun R : ℕ ↦
        ∫ w in (ball (0 : EuclideanSpace ℂ (Fin n)) (R : ℝ))ᶜ, ‖F w‖ ^ 2 ∂fockMeasure n lam)
        atTop (𝓝 0) := by
      have hev : ∀ᶠ R : ℕ in atTop, AEStronglyMeasurable (fun w ↦
          ((ball (0 : EuclideanSpace ℂ (Fin n)) (R : ℝ))ᶜ).indicator
            (fun w ↦ ‖F w‖ ^ 2) w) (fockMeasure n lam) :=
        Eventually.of_forall fun R ↦
          (F.continuous.norm.pow 2).aestronglyMeasurable.indicator measurableSet_ball.compl
      have hbd : ∀ᶠ R : ℕ in atTop, ∀ᵐ w ∂fockMeasure n lam,
          ‖((ball (0 : EuclideanSpace ℂ (Fin n)) (R : ℝ))ᶜ).indicator
            (fun w ↦ ‖F w‖ ^ 2) w‖ ≤ ‖F w‖ ^ 2 :=
        Eventually.of_forall fun R ↦ ae_of_all _ fun w ↦ by
          by_cases hw : w ∈ (ball (0 : EuclideanSpace ℂ (Fin n)) (R : ℝ))ᶜ
          · simp [Set.indicator_of_mem hw]
          · simp [Set.indicator_of_notMem hw]
      have hpt : ∀ᵐ w ∂fockMeasure n lam, Tendsto (fun R : ℕ ↦
          ((ball (0 : EuclideanSpace ℂ (Fin n)) (R : ℝ))ᶜ).indicator
            (fun w ↦ ‖F w‖ ^ 2) w) atTop (𝓝 0) := ae_of_all _ fun w ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖w‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with R hR
        have hw : w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) (R : ℝ) :=
          mem_ball_zero_iff.mpr (hN.trans_le (Nat.cast_le.mpr hR))
        simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw)]
      simpa only [integral_indicator measurableSet_ball.compl, integral_zero]
        using tendsto_integral_filter_of_dominated_convergence (fun w ↦ ‖F w‖ ^ 2)
          hev hbd F.integrable_norm_sq hpt
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp htail_lim)
      ((ε / (4 * (‖F‖ + 1))) ^ 2) (by positivity)
    let R : ℝ := ((R₀ + 1 : ℕ) : ℝ)
    have htail_bound : ∫ w in (ball (0 : EuclideanSpace ℂ (Fin n)) R)ᶜ, ‖F w‖ ^ 2
        ∂fockMeasure n lam < (ε / (4 * (‖F‖ + 1))) ^ 2 := by
      have hR' := hR₀ (R₀ + 1) (Nat.le_succ R₀)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
        measurableSet_ball.compl fun _ _ ↦ sq_nonneg _)] at hR'
      exact hR'
    have hball_tend : Tendsto (fun p : CRHeisenberg n ↦
        ∫ w in ball (0 : EuclideanSpace ℂ (Fin n)) R,
          conj (fockWeylFun lam (ξ p) p.vert F w - F w) * F w ∂fockMeasure n lam)
        (𝓝 1) (𝓝 0) := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n))
        (R + 1)).exists_bound_of_continuousOn F.continuous.continuousOn
      let M₀ : ℝ := max M 0
      let B : ℝ := (Real.exp (2 * |lam| * R) + 1) * M₀ * M₀
      have hnh : ∀ᶠ p : CRHeisenberg n in 𝓝 1, ‖ξ p‖ ≤ 1 :=
        (hξ_cont.norm.tendsto 1).eventually (by
          rw [hξ_one, norm_zero]; exact Iic_mem_nhds zero_lt_one)
      have h0 : (∫ w in ball (0 : EuclideanSpace ℂ (Fin n)) R,
          conj (fockWeylFun lam (ξ 1) (1 : CRHeisenberg n).vert F w - F w) * F w
            ∂fockMeasure n lam) = 0 := by
        simp [fockWeylFun, hξ_one]
      rw [← h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
        (Eventually.of_forall fun p ↦ ((Complex.continuous_conj.comp
          ((differentiable_fockWeylFun lam (ξ p) p.vert F.differentiable).continuous.sub
            F.continuous)).mul F.continuous).aestronglyMeasurable)
        ?_ (integrable_const B) ?_
      · filter_upwards [hnh] with p hp
        refine (ae_restrict_iff' isOpen_ball.measurableSet).mpr (ae_of_all _ fun w hw ↦ ?_)
        have hwR : ‖w‖ < R := by simpa [mem_ball_zero_iff] using hw
        have hF1 : ‖F w‖ ≤ M₀ :=
          (hM w (by rw [mem_closedBall_zero_iff]; linarith)).trans (le_max_left _ _)
        have hF2 : ‖F (w - ξ p)‖ ≤ M₀ := by
          refine (hM (w - ξ p) ?_).trans (le_max_left _ _)
          rw [mem_closedBall_zero_iff]
          exact (norm_sub_le _ _).trans (add_le_add hwR.le hp)
        have hexp_le : ‖Complex.exp (-(Complex.I * (lam : ℂ) * (p.vert : ℂ)) +
            ((|lam| : ℝ) : ℂ) * (2 * inner ℂ (ξ p) w - ((‖ξ p‖ ^ 2 : ℝ) : ℂ)))‖ ≤
            Real.exp (2 * |lam| * R) := by
          rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ?_
          have hre : (-(Complex.I * (lam : ℂ) * (p.vert : ℂ)) +
              ((|lam| : ℝ) : ℂ) * (2 * inner ℂ (ξ p) w - ((‖ξ p‖ ^ 2 : ℝ) : ℂ))).re =
              |lam| * (2 * (inner ℂ (ξ p) w).re - ‖ξ p‖ ^ 2) := by
            simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re]
            norm_num
          have hcs : (inner ℂ (ξ p) w).re ≤ R :=
            (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
              ((mul_le_mul hp hwR.le (norm_nonneg _) zero_le_one).trans_eq (one_mul R)))
          rw [hre]
          nlinarith [abs_nonneg lam, sq_nonneg ‖ξ p‖]
        rw [norm_mul, Complex.norm_conj]
        have hsub : ‖fockWeylFun lam (ξ p) p.vert F w - F w‖ ≤
            (Real.exp (2 * |lam| * R) + 1) * M₀ := by
          refine (norm_sub_le _ _).trans ?_
          change ‖Complex.exp _ * F (w - ξ p)‖ + ‖F w‖ ≤ _
          rw [norm_mul]
          linarith [mul_le_mul hexp_le hF2 (norm_nonneg _) (by positivity)]
        exact (mul_le_mul hsub hF1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · refine ae_of_all _ fun w ↦ ?_
        have hcont_w : Continuous fun p : CRHeisenberg n ↦
            conj (fockWeylFun lam (ξ p) p.vert F w - F w) * F w := by
          refine (Complex.continuous_conj.comp (((Complex.continuous_exp.comp ?_).mul
            (F.continuous.comp (continuous_const.sub hξ_cont))).sub continuous_const)).mul
              continuous_const
          have hinn : Continuous fun p : CRHeisenberg n ↦ inner ℂ (ξ p) w :=
            hξ_cont.inner continuous_const
          have hvt : Continuous fun p : CRHeisenberg n ↦ p.vert := CRHeisenberg.continuous_vert
          fun_prop
        exact hcont_w.continuousAt.tendsto
    have hball_nh := (Metric.tendsto_nhds.mp hball_tend) (ε / 2) (by positivity)
    filter_upwards [hball_nh] with p hp
    let D := fockWeylOp n lam (ξ p) p.vert F - F
    have hD_ae : ∀ w, D w = fockWeylFun lam (ξ p) p.vert F w - F w := fun w ↦ by
      change (fockWeylOp n lam (ξ p) p.vert F - F : FockSpace n lam) w = _
      rw [RKHS.coe_sub, Pi.sub_apply]
      change (FockSpace.ofEntire (differentiable_fockWeylFun lam (ξ p) p.vert F.differentiable)
        (memLp_fockWeylFun (ξ p) p.vert F) : _ → ℂ) w - F w = _
      rw [FockSpace.ofEntire_apply]
    have heq_inner : ⟪D, F⟫_ℂ =
        (∫ w in ball 0 R, conj (fockWeylFun lam (ξ p) p.vert F w - F w) * F w ∂fockMeasure n lam) +
          ∫ w in (ball 0 R)ᶜ, conj (D w) * F w ∂fockMeasure n lam := by
      rw [FockSpace.inner_eq_integral, ← integral_add_compl isOpen_ball.measurableSet
        (D.integrable_conj_mul F)]
      congr 1
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ by rw [hD_ae]
    have htail : ‖∫ w in (ball (0 : EuclideanSpace ℂ (Fin n)) R)ᶜ,
        conj (D w) * F w ∂fockMeasure n lam‖ < ε / 2 := by
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
        (μ := (fockMeasure n lam).restrict (ball 0 R)ᶜ)
        Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ norm_nonneg _)
        (ae_of_all _ fun _ ↦ norm_nonneg _) (by simpa using D.memLp.norm.restrict (ball 0 R)ᶜ)
        (by simpa using F.memLp.norm.restrict (ball 0 R)ᶜ)
      have hD_norm : ‖D‖ ≤ 2 * ‖F‖ := by
        simpa only [two_mul] using (norm_sub_le _ _).trans_eq (by rw [norm_fockWeylOp])
      have hD_sq : (∫ w in (ball 0 R)ᶜ, ‖D w‖ ^ 2 ∂fockMeasure n lam) ≤ (2 * ‖F‖) ^ 2 := by
        calc ∫ w in (ball 0 R)ᶜ, ‖D w‖ ^ 2 ∂fockMeasure n lam
            ≤ ∫ w, ‖D w‖ ^ 2 ∂fockMeasure n lam :=
              setIntegral_le_integral D.integrable_norm_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
          _ = ‖D‖ ^ 2 := D.norm_sq_eq_integral.symm
          _ ≤ (2 * ‖F‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD_norm 2
      have hsq_tail : Real.sqrt (∫ w in (ball (0 : EuclideanSpace ℂ (Fin n)) R)ᶜ, ‖F w‖ ^ 2
          ∂fockMeasure n lam) < ε / (4 * (‖F‖ + 1)) := by
        rw [Real.sqrt_lt' (by positivity)]; exact htail_bound
      have hbd1 : ‖∫ w in (ball 0 R)ᶜ, conj (D w) * F w ∂fockMeasure n lam‖ ≤
          ∫ w in (ball 0 R)ᶜ, ‖D w‖ * ‖F w‖ ∂fockMeasure n lam :=
        (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [norm_mul, Complex.norm_conj]))
      have hbd2 : ∫ w in (ball 0 R)ᶜ, ‖D w‖ * ‖F w‖ ∂fockMeasure n lam ≤
          (2 * ‖F‖) * Real.sqrt (∫ w in (ball 0 R)ᶜ, ‖F w‖ ^ 2 ∂fockMeasure n lam) := by
        refine hcs.trans ?_
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        simp_rw [Real.rpow_two]
        exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hD_sq).trans_eq
          (Real.sqrt_sq (by positivity))) (Real.sqrt_nonneg _)
      calc ‖∫ w in (ball 0 R)ᶜ, conj (D w) * F w ∂fockMeasure n lam‖
          ≤ (2 * ‖F‖) * Real.sqrt (∫ w in (ball 0 R)ᶜ, ‖F w‖ ^ 2 ∂fockMeasure n lam) :=
            hbd1.trans hbd2
        _ < (2 * (‖F‖ + 1)) * (ε / (4 * (‖F‖ + 1))) := by
            by_cases hF0 : ‖F‖ = 0
            · rw [hF0, mul_zero, zero_mul]; positivity
            · exact mul_lt_mul' (by linarith) hsq_tail (Real.sqrt_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp [show ‖F‖ + 1 ≠ 0 by positivity]; ring
    rw [dist_zero_right, heq_inner]
    rw [dist_zero_right] at hp
    exact (norm_add_le _ _).trans_lt ((add_lt_add hp htail).trans_eq (add_halves ε))
  have hsq : Tendsto (fun p : CRHeisenberg n ↦ ‖fockWeylOp n lam (ξ p) p.vert F - F‖ ^ 2)
      (𝓝 1) (𝓝 0) := by
    have hle : ∀ p : CRHeisenberg n,
        ‖fockWeylOp n lam (ξ p) p.vert F - F‖ ^ 2 ≤
          2 * ‖⟪fockWeylOp n lam (ξ p) p.vert F - F, F⟫_ℂ‖ := fun p ↦ by
      let U := fockWeylOp n lam (ξ p) p.vert F
      have h1 : ‖U - F‖ ^ 2 = -2 * (⟪U - F, F⟫_ℂ).re := by
        have hns := norm_sub_sq (𝕜 := ℂ) U F
        have hir : RCLike.re ⟪U, F⟫_ℂ = (⟪U, F⟫_ℂ).re := rfl
        have hre : (⟪U - F, F⟫_ℂ).re = (⟪U, F⟫_ℂ).re - ‖F‖ ^ 2 := by
          rw [inner_sub_left, Complex.sub_re, inner_self_eq_norm_sq_to_K]
          simp [← Complex.ofReal_pow]
        rw [norm_fockWeylOp, hir] at hns
        linarith
      rw [h1]
      have habs : -(⟪U - F, F⟫_ℂ).re ≤ ‖⟪U - F, F⟫_ℂ‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      linarith
    exact squeeze_zero (fun _ ↦ sq_nonneg _) hle
      (by simpa using (continuous_norm.continuousAt.tendsto.comp hinner).const_mul 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun p : CRHeisenberg n ↦
      Real.sqrt (‖fockWeylOp n lam (ξ p) p.vert F - F‖ ^ 2)) (𝓝 1) (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  exact hsqrt.congr fun p ↦ Real.sqrt_sq (norm_nonneg _)

private lemma isStronglyContinuousUnitary_fockWeyl_rep {n : ℕ} {lam : ℝ} [hlam : Fact (lam ≠ 0)]
    (ρ : CRHeisenberg n →* (FockSpace n lam →L[ℂ] FockSpace n lam))
    (ξ : CRHeisenberg n → EuclideanSpace ℂ (Fin n)) (hξ_cont : Continuous ξ) (hξ_one : ξ 1 = 0)
    (hρ : ∀ p, ρ p = fockWeylOp n lam (ξ p) p.vert) :
    HomogeneousGroup.IsStronglyContinuousUnitary ρ := by
  refine isStronglyContinuousUnitary_of_isometry ρ (fun p F ↦ by rw [hρ]; exact norm_fockWeylOp ..)
    fun F ↦ continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  have h1 := tendsto_fockWeylOp_at_one (n := n) (lam := lam) ξ hξ_cont hξ_one F
  have hcont_mul : Continuous (fun p : CRHeisenberg n ↦ p₀⁻¹ * p) :=
    continuous_const.mul continuous_id
  have hmul : Tendsto (fun p : CRHeisenberg n ↦ p₀⁻¹ * p) (𝓝 p₀) (𝓝 1) := by
    simpa only [inv_mul_cancel] using hcont_mul.tendsto p₀
  have hdiff : Tendsto (fun p : CRHeisenberg n ↦ ‖ρ p F - ρ p₀ F‖) (𝓝 p₀) (𝓝 0) := by
    have heq : (fun p : CRHeisenberg n ↦ ‖ρ p F - ρ p₀ F‖) =
        fun p ↦ ‖fockWeylOp n lam (ξ (p₀⁻¹ * p)) (p₀⁻¹ * p).vert F - F‖ := by
      ext p
      have hfactor : ρ p F - ρ p₀ F = ρ p₀ (ρ (p₀⁻¹ * p) F - F) := by
        rw [map_sub]
        congr 1
        change ρ p F = (ρ p₀ * ρ (p₀⁻¹ * p)) F
        rw [← map_mul, mul_inv_cancel_left]
      rw [hfactor, hρ p₀, norm_fockWeylOp, hρ (p₀⁻¹ * p)]
    rw [heq]
    exact (tendsto_iff_norm_sub_tendsto_zero.mp h1).comp hmul
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hdiff

private lemma fockWeylOp_apply {n : ℕ} {lam : ℝ} [Fact (lam ≠ 0)]
    (ξ : EuclideanSpace ℂ (Fin n)) (t : ℝ) (F : FockSpace n lam)
    (w : EuclideanSpace ℂ (Fin n)) :
    fockWeylOp n lam ξ t F w = fockWeylFun lam ξ t F w := by
  dsimp only [fockWeylOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact FockSpace.ofEntire_apply _ _ w

/-- Bargmann–Fock representation $U_{(z,t)}^\lambda$ for positive $\lambda > 0$ (`L107`). -/
def fockRepPos (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    CRHeisenberg n →* (FockSpace n lam →L[ℂ] FockSpace n lam) := by
  have : Fact (lam ≠ 0) := ⟨hlam.ne'⟩
  exact
    { toFun := fun p ↦ fockWeylOp n lam p.horiz p.vert
      map_one' := by
        ext F w
        change fockWeylOp n lam (1 : CRHeisenberg n).horiz (1 : CRHeisenberg n).vert F w = F w
        rw [fockWeylOp_apply]
        simp [fockWeylFun]
      map_mul' := fun p q ↦ by
        ext F w
        change fockWeylOp n lam (p * q).horiz (p * q).vert F w =
          fockWeylOp n lam p.horiz p.vert (fockWeylOp n lam q.horiz q.vert F) w
        rw [fockWeylOp_apply, fockWeylOp_apply, fockWeylFun, fockWeylFun, fockWeylOp_apply]
        simp only [fockWeylFun]
        rw [← mul_assoc, ← Complex.exp_add, sub_sub]
        congr 2
        rw [abs_of_pos hlam, CRHeisenberg.mul_vert, CRHeisenberg.mul_horiz]
        set a : ℝ := (inner ℂ q.horiz p.horiz).re
        set b : ℝ := (inner ℂ q.horiz p.horiz).im
        have hnorm : ‖p.horiz + q.horiz‖ ^ 2 = ‖p.horiz‖ ^ 2 + 2 * a + ‖q.horiz‖ ^ 2 := by
          have h := norm_add_sq (𝕜 := ℂ) p.horiz q.horiz
          have hir : RCLike.re (inner ℂ p.horiz q.horiz) = a := by
            rw [← inner_conj_symm (𝕜 := ℂ) p.horiz q.horiz, RCLike.re_eq_complex_re,
              Complex.conj_re]
          linarith
        have hdecomp : inner ℂ q.horiz p.horiz = (a : ℂ) + Complex.I * (b : ℂ) := by
          apply Complex.ext <;> simp [a, b]
        rw [hnorm, inner_add_left, inner_sub_right, hdecomp]
        push_cast; ring }

theorem fockRepPos_apply (n : ℕ) {lam : ℝ} (hlam : 0 < lam) [Fact (lam ≠ 0)] (p : CRHeisenberg n)
    (F : FockSpace n lam) (w : EuclideanSpace ℂ (Fin n)) :
    fockRepPos n hlam p F w =
      Complex.exp (-(Complex.I * (lam : ℂ) * (p.vert : ℂ)) +
        (lam : ℂ) * (2 * inner ℂ p.horiz w - ((‖p.horiz‖ ^ 2 : ℝ) : ℂ))) * F (w - p.horiz) := by
  change fockWeylOp n lam p.horiz p.vert F w = _
  rw [fockWeylOp_apply]
  simp [fockWeylFun, abs_of_pos hlam]

theorem isStronglyContinuousUnitary_fockRepPos (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    HomogeneousGroup.IsStronglyContinuousUnitary (fockRepPos n hlam) := by
  have : Fact (lam ≠ 0) := ⟨hlam.ne'⟩
  exact isStronglyContinuousUnitary_fockWeyl_rep (fockRepPos n hlam) CRHeisenberg.horiz
    CRHeisenberg.continuous_horiz rfl fun _ ↦ rfl

/-- Bargmann–Fock representation $U_{(z,t)}^\lambda$ for negative $\lambda < 0$ (`L109`). -/
def fockRepNeg (n : ℕ) {lam : ℝ} (hlam : lam < 0) :
    CRHeisenberg n →* (FockSpace n lam →L[ℂ] FockSpace n lam) := by
  have : Fact (lam ≠ 0) := ⟨hlam.ne⟩
  exact
    { toFun := fun p ↦ fockWeylOp n lam (zConj p.horiz) p.vert
      map_one' := by
        ext F w
        change fockWeylOp n lam (zConj (1 : CRHeisenberg n).horiz)
          (1 : CRHeisenberg n).vert F w = F w
        rw [fockWeylOp_apply]
        simp [fockWeylFun, zConj_zero]
      map_mul' := fun p q ↦ by
        ext F w
        change fockWeylOp n lam (zConj (p * q).horiz) (p * q).vert F w =
          fockWeylOp n lam (zConj p.horiz) p.vert (fockWeylOp n lam (zConj q.horiz) q.vert F) w
        rw [fockWeylOp_apply, fockWeylOp_apply, fockWeylFun, fockWeylFun, fockWeylOp_apply]
        simp only [fockWeylFun]
        rw [← mul_assoc, ← Complex.exp_add, sub_sub, CRHeisenberg.mul_horiz, zConj_add]
        congr 2
        have hzn : ‖zConj p.horiz + zConj q.horiz‖ = ‖p.horiz + q.horiz‖ := by
          rw [← zConj_add, norm_zConj]
        rw [abs_of_neg hlam, hzn, norm_zConj, norm_zConj, CRHeisenberg.mul_vert]
        set a : ℝ := (inner ℂ q.horiz p.horiz).re
        set b : ℝ := (inner ℂ q.horiz p.horiz).im
        have hnorm : ‖p.horiz + q.horiz‖ ^ 2 = ‖p.horiz‖ ^ 2 + 2 * a + ‖q.horiz‖ ^ 2 := by
          have h := norm_add_sq (𝕜 := ℂ) p.horiz q.horiz
          have hir : RCLike.re (inner ℂ p.horiz q.horiz) = a := by
            rw [← inner_conj_symm (𝕜 := ℂ) p.horiz q.horiz, RCLike.re_eq_complex_re,
              Complex.conj_re]
          linarith
        have hinn : inner ℂ q.horiz p.horiz = (a : ℂ) + Complex.I * (b : ℂ) := by
          apply Complex.ext <;> simp [a, b]
        have hconj_inn : inner ℂ (zConj q.horiz) (zConj p.horiz) =
            (a : ℂ) - Complex.I * (b : ℂ) := by
          rw [inner_zConj, hinn]; apply Complex.ext <;> simp
        rw [hnorm, inner_add_left, inner_sub_right, hconj_inn]
        push_cast; ring }

theorem fockRepNeg_apply (n : ℕ) {lam : ℝ} (hlam : lam < 0) [Fact (lam ≠ 0)] (p : CRHeisenberg n)
    (F : FockSpace n lam) (w : EuclideanSpace ℂ (Fin n)) :
    fockRepNeg n hlam p F w =
      Complex.exp (-(Complex.I * (lam : ℂ) * (p.vert : ℂ)) -
        (lam : ℂ) * (2 * inner ℂ (WithLp.toLp 2 fun j ↦ conj (p.horiz j : ℂ)) w -
          ((‖p.horiz‖ ^ 2 : ℝ) : ℂ))) *
        F (w - WithLp.toLp 2 fun j ↦ conj (p.horiz j : ℂ)) := by
  change fockWeylOp n lam (zConj p.horiz) p.vert F w = _
  rw [fockWeylOp_apply]
  simp only [fockWeylFun, abs_of_neg hlam, norm_zConj, Complex.ofReal_neg]
  dsimp only [zConj]
  congr 2
  ring

theorem isStronglyContinuousUnitary_fockRepNeg (n : ℕ) {lam : ℝ} (hlam : lam < 0) :
    HomogeneousGroup.IsStronglyContinuousUnitary (fockRepNeg n hlam) := by
  have : Fact (lam ≠ 0) := ⟨hlam.ne⟩
  exact isStronglyContinuousUnitary_fockWeyl_rep (fockRepNeg n hlam) (fun p ↦ zConj p.horiz)
    (continuous_zConj.comp CRHeisenberg.continuous_horiz) (by simp [zConj_zero]) fun _ ↦ rfl

private lemma differentiable_finset_prod {r : ℕ} (g : Fin r → EuclideanSpace ℂ (Fin r) → ℂ)
    (hg : ∀ j, Differentiable ℂ (g j)) :
    Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin r) ↦ ∏ j : Fin r, g j z) := by
  classical
  have h : ∀ s : Finset (Fin r),
      Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin r) ↦ ∏ j ∈ s, g j z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [differentiable_const]
    | insert j s hj ih =>
      simp_rw [Finset.prod_insert hj]
      exact (hg j).mul ih
  exact h Finset.univ

/-- Corrected orthonormal monomials
$\psi_k^\lambda(z) = (k!)^{-1/2} (2/\pi)^{r/2} (\sqrt{2|\lambda|} z)^k$ in `FockSpace r lam`. -/
def fockOrthonormalMonomial (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (k : Fin r → ℕ) :
    FockSpace r lam :=
  FockSpace.ofEntire
    (f := fun z : EuclideanSpace ℂ (Fin r) ↦
      ∏ j : Fin r, ((Real.sqrt ((2 / π) * ((2 * |lam|) ^ k j / (k j).factorial)) : ℝ) : ℂ) *
        (z j : ℂ) ^ k j)
    (differentiable_finset_prod _ fun j ↦
      ((EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.pow _).const_mul _)
    (by
      rw [show (fun z : EuclideanSpace ℂ (Fin r) ↦ ∏ j : Fin r,
          ((Real.sqrt ((2 / π) * ((2 * |lam|) ^ k j / (k j).factorial)) : ℝ) : ℂ) *
            (z j : ℂ) ^ k j) =
          fun z ↦ (∏ j : Fin r,
            ((Real.sqrt ((2 / π) * ((2 * |lam|) ^ k j / (k j).factorial)) : ℝ) : ℂ)) *
            ∏ j : Fin r, (z j : ℂ) ^ k j by ext z; rw [Finset.prod_mul_distrib]]
      exact (memLp_prod_pow_fockMeasure r hlam k).const_mul _)

theorem fockOrthonormalMonomial_apply (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0) [Fact (lam ≠ 0)]
    (k : Fin r → ℕ) (z : EuclideanSpace ℂ (Fin r)) :
    fockOrthonormalMonomial r hlam k z =
      ∏ j : Fin r, ((Real.sqrt ((2 / π) * ((2 * |lam|) ^ k j / (k j).factorial)) : ℝ) : ℂ) *
        (z j : ℂ) ^ k j := by
  dsimp only [fockOrthonormalMonomial]
  rw [FockSpace.ofEntire_apply]

theorem orthonormal_fockOrthonormalMonomial (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    Orthonormal ℂ (fockOrthonormalMonomial r hlam) := by
  have : Fact (lam ≠ 0) := ⟨hlam⟩
  have hpos : 0 < |lam| := abs_pos.mpr hlam
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  rw [FockSpace.inner_eq_integral]
  have heq : (fun z : EuclideanSpace ℂ (Fin r) ↦
      conj (fockOrthonormalMonomial r hlam m z) * fockOrthonormalMonomial r hlam n z) =
      fun z ↦
        (∏ j : Fin r,
          ((Real.sqrt ((2 / π) * ((2 * |lam|) ^ m j / (m j).factorial)) *
            Real.sqrt ((2 / π) * ((2 * |lam|) ^ n j / (n j).factorial)) : ℝ) : ℂ)) *
          ∏ j : Fin r, conj (z j : ℂ) ^ m j * (z j : ℂ) ^ n j := by
    ext z
    simp only [fockOrthonormalMonomial_apply, map_prod, map_mul, Complex.conj_ofReal, map_pow,
      ← Finset.prod_mul_distrib, Complex.ofReal_mul]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  rw [heq, integral_const_mul, integral_prod_conj_pow_mul_pow_fockMeasure r hlam m n,
    ← Finset.prod_mul_distrib]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Real.mul_self_sqrt (by positivity)]
    have hfj : ((m j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m j).factorial_ne_zero
    push_cast
    field_simp [Real.pi_pos.ne', hpos.ne', hfj]
  · simp only [hmn, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hmn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Egwe's L103 expression `(n!)^{-1/2} (2/\pi)^{r/2} (2|\lambda| z)^n`, which omits the square root
on `2|\lambda|` and therefore fails to have unit norm whenever `2|\lambda| ≠ 1`. -/
def egweL103Monomial (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (k : Fin r → ℕ) :
    FockSpace r lam :=
  FockSpace.ofEntire
    (f := fun z : EuclideanSpace ℂ (Fin r) ↦
      ∏ j : Fin r, ((Real.sqrt ((2 / π) / (k j).factorial) : ℝ) : ℂ) *
        (((2 * |lam| : ℝ) : ℂ) * (z j : ℂ)) ^ k j)
    (differentiable_finset_prod _ fun j ↦
      (((EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.const_mul _).pow _).const_mul _)
    (by
      rw [show (fun z : EuclideanSpace ℂ (Fin r) ↦ ∏ j : Fin r,
          ((Real.sqrt ((2 / π) / (k j).factorial) : ℝ) : ℂ) *
            (((2 * |lam| : ℝ) : ℂ) * (z j : ℂ)) ^ k j) =
          fun z ↦ (∏ j : Fin r,
            ((Real.sqrt ((2 / π) / (k j).factorial) : ℝ) : ℂ) *
              ((2 * |lam| : ℝ) : ℂ) ^ k j) *
            ∏ j : Fin r, (z j : ℂ) ^ k j by
        ext z; simp_rw [mul_pow, ← mul_assoc, Finset.prod_mul_distrib]]
      exact (memLp_prod_pow_fockMeasure r hlam k).const_mul _)

theorem egweL103Monomial_apply (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0) [Fact (lam ≠ 0)]
    (k : Fin r → ℕ) (z : EuclideanSpace ℂ (Fin r)) :
    egweL103Monomial r hlam k z =
      ∏ j : Fin r, ((Real.sqrt ((2 / π) / (k j).factorial) : ℝ) : ℂ) *
        (((2 * |lam| : ℝ) : ℂ) * (z j : ℂ)) ^ k j := by
  dsimp only [egweL103Monomial]
  rw [FockSpace.ofEntire_apply]

theorem norm_sq_egweL103Monomial (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (k : Fin r → ℕ) :
    ‖egweL103Monomial r hlam k‖ ^ 2 = (2 * |lam|) ^ (∑ j : Fin r, k j) := by
  have : Fact (lam ≠ 0) := ⟨hlam⟩
  have hpos : 0 < |lam| := abs_pos.mpr hlam
  have hc : ((‖egweL103Monomial r hlam k‖ ^ 2 : ℝ) : ℂ) = ⟪egweL103Monomial r hlam k,
      egweL103Monomial r hlam k⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [FockSpace.inner_eq_integral] at hc
  have heq : (fun z : EuclideanSpace ℂ (Fin r) ↦
      conj (egweL103Monomial r hlam k z) * egweL103Monomial r hlam k z) =
      fun z ↦
        (∏ j : Fin r, ((2 / π) / ((k j).factorial : ℂ) * ((2 * |lam| : ℝ) : ℂ) ^ (2 * k j))) *
          ∏ j : Fin r, conj (z j : ℂ) ^ k j * (z j : ℂ) ^ k j := by
    ext z
    simp only [egweL103Monomial_apply, map_prod, map_mul, Complex.conj_ofReal, map_pow,
      ← Finset.prod_mul_distrib, mul_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hsqrt : ((Real.sqrt ((2 / π) / (k j).factorial) : ℝ) : ℂ) *
        ((Real.sqrt ((2 / π) / (k j).factorial) : ℝ) : ℂ) = (2 / π) / ((k j).factorial : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt (by positivity : 0 ≤ (2 / π) / (k j).factorial))
    have hpow : ((2 * |lam| : ℝ) : ℂ) ^ k j * ((2 * |lam| : ℝ) : ℂ) ^ k j =
        ((2 * |lam| : ℝ) : ℂ) ^ (2 * k j) := by
      rw [← pow_add, two_mul (k j)]
    calc _ = (((Real.sqrt ((2 / π) / (k j).factorial) : ℝ) : ℂ) *
            ((Real.sqrt ((2 / π) / (k j).factorial) : ℝ) : ℂ)) *
          ((((2 * |lam| : ℝ) : ℂ) ^ k j * ((2 * |lam| : ℝ) : ℂ) ^ k j) *
            (conj (z j : ℂ) ^ k j * (z j : ℂ) ^ k j)) := by ring
      _ = ((2 / π) / ((k j).factorial : ℂ) * ((2 * |lam| : ℝ) : ℂ) ^ (2 * k j)) *
            (conj (z j : ℂ) ^ k j * (z j : ℂ) ^ k j) := by rw [hsqrt, hpow]; ring
  rw [heq, integral_const_mul, integral_prod_conj_pow_mul_pow_fockMeasure r hlam k k,
    ← Finset.prod_mul_distrib] at hc
  have hprod : (∏ j : Fin r, ((2 / π) / ((k j).factorial : ℂ) *
      ((2 * |lam| : ℝ) : ℂ) ^ (2 * k j)) *
      (if k j = k j then ((π / 2 : ℝ) : ℂ) * ((k j).factorial : ℂ) / (2 * |lam| : ℂ) ^ (k j)
      else 0)) = (((2 * |lam|) ^ (∑ j : Fin r, k j) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [↓reduceIte]
    have hfj : ((k j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k j).factorial_ne_zero
    push_cast
    rw [two_mul (k j), pow_add]
    field_simp [Real.pi_pos.ne', hpos.ne', hfj]
  rw [hprod] at hc
  exact Complex.ofReal_injective hc

/-- Erratum for `Invariant_DOP_Hn.tex` L103: `egweL103Monomial` fails to have unit norm whenever
`2 * |lam| ≠ 1`. -/
theorem erratum_L103_fockMonomial_norm {lam : ℝ} (hlam : lam ≠ 0) (hne : 2 * |lam| ≠ 1) :
    ‖egweL103Monomial 1 hlam (fun _ ↦ 1)‖ ≠ 1 := by
  intro h
  have h2 := congrArg (· ^ 2) h
  rw [norm_sq_egweL103Monomial] at h2
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, pow_one, one_pow] at h2
  exact hne h2

end BargmannFockReps

end Papers.arxiv_2512_11806

end
