module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lazaros Kanellopoulos, "Some continuity
   estimates for ruin probability and other ruin-related quantities", arXiv:2511.12218,
   https://arxiv.org/abs/2511.12218. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12218.Deficit.Renewal

import PaperLib.Probability.Renewal.IntegratedTail.Basic
import PaperLib.Probability.Renewal.PollaczekKhinchine.Volterra
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Uniform Continuity Estimates for the Deficit at Ruin

This module defines the uniform metric `supDist`, the deficit renewal operator `deficitRenewalOp`,
and the truncated tail distance `tailTruncDist`, proves contractivity of `deficitRenewalOp`
(`supDist_deficitRenewalOp_le`, eq. 21), and establishes the uniform continuity
estimates for the defective deficit tail (`supDist_deficitTail_le`, `supDist_deficitTail_le_symm`,
`supDist_deficitTail_le_of_ae_eq_Ioc`, `supDist_strictRuinProb_le`, Theorem 2, eq. 18) in
Section 3.2 of Lazaros Kanellopoulos, *"Some continuity estimates for ruin probability and other
ruin-related quantities"* (`arXiv:2511.12218v1`), in standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.12218».supDist`, `Papers.«arxiv-2511.12218».deficitRenewalOp`,
  `Papers.«arxiv-2511.12218».tailTruncDist`,
  `Papers.«arxiv-2511.12218».tailTruncDist_zero_eq_Ioc_add`.
* `Papers.«arxiv-2511.12218».supDist_deficitRenewalOp_le`,
  `Papers.«arxiv-2511.12218».supDist_deficitTail_le`,
  `Papers.«arxiv-2511.12218».supDist_deficitTail_le_symm`,
  `Papers.«arxiv-2511.12218».supDist_deficitTail_le_of_ae_eq_Ioc`,
  `Papers.«arxiv-2511.12218».supDist_strictRuinProb_le`.

## Source correspondence

* Section 3.2, Theorem 2 (eq. 18) and eqs. (19)–(21) (lines 360–421): `supDist`,
  `deficitRenewalOp`, `supDist_deficitRenewalOp_le`, `tailTruncDist`,
  `tailTruncDist_zero_eq_Ioc_add`, `supDist_deficitTail_le`, `supDist_deficitTail_le_symm`,
  `supDist_deficitTail_le_of_ae_eq_Ioc`, `supDist_strictRuinProb_le`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory.Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_12218

/-! ### Section 3: Uniform Metric, Deficit Renewal Operator, and Contractivity -/

/-- Uniform metric `\nu_d(f, g) = \sup_{u ≥ 0} |f(u) - g(u)|` on functions on `[0, ∞)`. -/
def supDist (f g : ℝ → ℝ) : ℝ :=
  sSup ((fun u : ℝ ↦ |f u - g u|) '' Set.Ici 0)

/-- Function-level unfolding of `supDist`. -/
theorem supDist_def (f g : ℝ → ℝ) :
    supDist f g = sSup ((fun u : ℝ ↦ |f u - g u|) '' Set.Ici 0) := (rfl)

/-- Pointwise evaluation of `supDist`. -/
@[simp, grind =]
theorem supDist_apply (f g : ℝ → ℝ) :
    supDist f g = sSup ((fun u : ℝ ↦ |f u - g u|) '' Set.Ici 0) := (rfl)

/-- Symmetry of `supDist`. -/
theorem supDist_comm (f g : ℝ → ℝ) : supDist f g = supDist g f := by
  rw [supDist_apply, supDist_apply]
  congr 1; ext z; simp [abs_sub_comm]

/-- Nonnegativity of `supDist`. -/
theorem supDist_nonneg (f g : ℝ → ℝ) : 0 ≤ supDist f g := by
  rw [supDist_apply]
  exact Real.sSup_nonneg fun _ ⟨u, _, h⟩ ↦ h ▸ abs_nonneg (f u - g u)

/-- Vanishing of `supDist f f`. -/
theorem supDist_self (f : ℝ → ℝ) : supDist f f = 0 := by
  rw [supDist_apply]
  have h_img : ((fun u : ℝ ↦ |f u - f u|) '' Set.Ici 0) = {(0 : ℝ)} := by
    ext z; simp [Set.Nonempty.image_const (Set.nonempty_Ici (a := (0 : ℝ)))]
  rw [h_img, csSup_singleton]

/-- Upper bound criterion `supDist f g ≤ B` from a uniform pointwise bound on `[0, ∞)`. -/
theorem supDist_le_of_forall {f g : ℝ → ℝ} {B : ℝ}
    (h : ∀ u ≥ 0, |f u - g u| ≤ B) : supDist f g ≤ B := by
  rw [supDist_apply]
  refine csSup_le ⟨|f 0 - g 0|, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- Pointwise bound `|f u - g u| ≤ supDist f g` for `0 ≤ u` when `|f - g|` is bounded above on
`[0, ∞)`. -/
theorem abs_sub_le_supDist {f g : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hbdd : BddAbove ((fun v : ℝ ↦ |f v - g v|) '' Set.Ici 0)) :
    |f u - g u| ≤ supDist f g :=
  le_csSup hbdd ⟨u, hu, rfl⟩

/-- Triangle inequality for `supDist` on functions with bounded pairwise differences on `[0, ∞)`. -/
theorem supDist_triangle {f g h : ℝ → ℝ}
    (hfg : BddAbove ((fun v : ℝ ↦ |f v - g v|) '' Set.Ici 0))
    (hgh : BddAbove ((fun v : ℝ ↦ |g v - h v|) '' Set.Ici 0)) :
    supDist f h ≤ supDist f g + supDist g h :=
  supDist_le_of_forall fun u hu ↦
    (abs_sub_le (f u) (g u) (h u)).trans
      (add_le_add (abs_sub_le_supDist hu hfg) (abs_sub_le_supDist hu hgh))

/-- Boundedness of `(fun v ↦ |f v - g v|) '' Set.Ici 0` when both `f` and `g` take values in
`[0, 1]` on `[0, ∞)`. -/
theorem bddAbove_abs_sub_of_unitInterval {f g : ℝ → ℝ}
    (hf : ∀ u ≥ 0, 0 ≤ f u ∧ f u ≤ 1) (hg : ∀ u ≥ 0, 0 ≤ g u ∧ g u ≤ 1) :
    BddAbove ((fun v : ℝ ↦ |f v - g v|) '' Set.Ici 0) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact abs_le.mpr ⟨by linarith [(hf u hu).1, (hg u hu).2],
    by linarith [(hf u hu).2, (hg u hu).1]⟩

/-- Parameterized defective renewal operator
`(T^z x)(u) = \frac{\lambda}{c} \left( \int_{z + u}^\infty \overline{F}(t)\,dt
+ \int_0^u x(u - t) \overline{F}(t)\,dt \right)` associated with deficit threshold `z`. -/
def deficitRenewalOp (lam c z : ℝ) (μX : Measure ℝ) (x : ℝ → ℝ) (u : ℝ) : ℝ :=
  (lam / c) * ((∫ t in Set.Ioi (z + u), μX.real (Set.Ioi t)) +
    ∫ t in Set.Ioc 0 u, x (u - t) * μX.real (Set.Ioi t))

/-- Function-level unfolding of `deficitRenewalOp`. -/
theorem deficitRenewalOp_def (lam c z : ℝ) (μX : Measure ℝ) (x : ℝ → ℝ) :
    deficitRenewalOp lam c z μX x = fun u ↦
      (lam / c) * ((∫ t in Set.Ioi (z + u), μX.real (Set.Ioi t)) +
        ∫ t in Set.Ioc 0 u, x (u - t) * μX.real (Set.Ioi t)) := (rfl)

/-- Pointwise evaluation of `deficitRenewalOp`. -/
@[simp, grind =]
theorem deficitRenewalOp_apply (lam c z : ℝ) (μX : Measure ℝ) (x : ℝ → ℝ) (u : ℝ) :
    deficitRenewalOp lam c z μX x u =
      (lam / c) * ((∫ t in Set.Ioi (z + u), μX.real (Set.Ioi t)) +
        ∫ t in Set.Ioc 0 u, x (u - t) * μX.real (Set.Ioi t)) := (rfl)

/-- Fixed-point identity `T^y(\overline{G}(\cdot, y))(u) = \overline{G}(u, y)` for `0 ≤ u` and
`0 ≤ y`. -/
theorem deficitRenewalOp_deficitTail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ}
    {lam c u y : ℝ} {μX : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Set.Iic 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (hc : 0 < c) (h_net : claimLoadRatio lam μX c < 1) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    deficitRenewalOp lam c y μX (fun v ↦ deficitTail P v y c N X) u =
      deficitTail P u y c N X := by
  rw [deficitRenewalOp_apply, add_comm y u, add_comm (∫ _ in Set.Ioi _, _),
    ← deficitTail_eq_renewal hlam hT_meas h0 hΔ_indep hΔ_law hN hX_meas hX_indep hX_law h_indep
      h_supp h_int hc h_net hu hy]

private lemma integral_Ioi_zero_measureReal_Ioi {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX) :
    (∫ t in Set.Ioi (0 : ℝ), μX.real (Set.Ioi t)) = ∫ x, x ∂μX :=
  setIntegral_Ioi_zero_measureReal_Ioi h_supp h_int

/-- Invariance of the unit-interval cone `{x | ∀ u ≥ 0, 0 ≤ x u ∧ x u ≤ 1}` under
`deficitRenewalOp lam c z μX` when `0 ≤ z` and `claimLoadRatio lam μX c < 1`. -/
theorem deficitRenewalOp_mapsTo_unitInterval {lam c z : ℝ} {μX : Measure ℝ}
    [IsProbabilityMeasure μX] {x : ℝ → ℝ}
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun s : ℝ ↦ |s|) μX)
    (hlam : 0 ≤ lam) (hc : 0 < c) (h_net : claimLoadRatio lam μX c ≤ 1) (hz : 0 ≤ z)
    (hx_meas : Measurable x) (hx_b : ∀ u ≥ 0, 0 ≤ x u ∧ x u ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ deficitRenewalOp lam c z μX x u ∧ deficitRenewalOp lam c z μX x u ≤ 1 := by
  have h_tail_int : ∀ a : ℝ, IntegrableOn (fun s ↦ μX.real (Set.Ioi s)) (Set.Ioi a) :=
    fun a ↦ integrableOn_Ioi_measureReal_Ioi h_int a
  have h_meas_tail : Measurable fun s : ℝ ↦ μX.real (Set.Ioi s) :=
    (Antitone.measurable (f := fun s : ℝ ↦ μX (Set.Ioi s)) fun _ _ hab ↦
      measure_mono (Set.Ioi_subset_Ioi hab)).ennreal_toReal
  refine ⟨mul_nonneg (div_nonneg hlam hc.le) (add_nonneg
      (integral_nonneg fun _ ↦ measureReal_nonneg)
      (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
        mul_nonneg (hx_b (u - t) (sub_nonneg.mpr ht.2)).1 measureReal_nonneg)), ?_⟩
  have hi_conv : IntegrableOn (fun t ↦ x (u - t) * μX.real (Set.Ioi t)) (Set.Ioc 0 u) :=
    ((h_tail_int 0).mono_set Set.Ioc_subset_Ioi_self).mono'
      (((hx_meas.comp (measurable_const.sub measurable_id)).mul
        h_meas_tail).aestronglyMeasurable)
      (ae_restrict_mem measurableSet_Ioc |>.mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hx_b (u - t) (sub_nonneg.mpr ht.2)).1
          measureReal_nonneg)]
        exact mul_le_of_le_one_left measureReal_nonneg (hx_b (u - t) (sub_nonneg.mpr ht.2)).2)
  have h_conv_le : (∫ t in Set.Ioc 0 u, x (u - t) * μX.real (Set.Ioi t)) ≤
      ∫ t in Set.Ioc 0 u, μX.real (Set.Ioi t) :=
    setIntegral_mono_on hi_conv ((h_tail_int 0).mono_set Set.Ioc_subset_Ioi_self)
      measurableSet_Ioc fun t ht ↦
        mul_le_of_le_one_left measureReal_nonneg (hx_b (u - t) (sub_nonneg.mpr ht.2)).2
  have h_tail_le : (∫ t in Set.Ioi (z + u), μX.real (Set.Ioi t)) ≤
      ∫ t in Set.Ioi u, μX.real (Set.Ioi t) :=
    setIntegral_mono_set (h_tail_int u) (ae_of_all _ fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun t (ht : z + u < t) ↦ show u < t by linarith)
  have h_union : (∫ t in Set.Ioc 0 u, μX.real (Set.Ioi t)) +
      (∫ t in Set.Ioi u, μX.real (Set.Ioi t)) = ∫ x, x ∂μX := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((h_tail_int 0).mono_set Set.Ioc_subset_Ioi_self)
      ((h_tail_int 0).mono_set (Set.Ioi_subset_Ioi hu)),
      Set.Ioc_union_Ioi_eq_Ioi hu, integral_Ioi_zero_measureReal_Ioi h_supp h_int]
  rw [deficitRenewalOp_apply]
  calc (lam / c) * ((∫ t in Set.Ioi (z + u), μX.real (Set.Ioi t)) +
        ∫ t in Set.Ioc 0 u, x (u - t) * μX.real (Set.Ioi t))
      ≤ (lam / c) * ((∫ t in Set.Ioc 0 u, μX.real (Set.Ioi t)) +
        ∫ t in Set.Ioi u, μX.real (Set.Ioi t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hlam hc.le)
    _ = claimLoadRatio lam μX c := by
        rw [h_union, claimLoadRatio_apply, div_mul_eq_mul_div]
    _ ≤ 1 := h_net

/-- Uniform contraction inequality
`supDist (deficitRenewalOp lam c z μX x) (deficitRenewalOp lam c z μX y) ≤
  claimLoadRatio lam μX c * supDist x y` for measurable functions `x, y` with bounded difference on
`[0, ∞)`. -/
theorem supDist_deficitRenewalOp_le {lam c z : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    {x y : ℝ → ℝ} (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun s : ℝ ↦ |s|) μX)
    (hlam : 0 ≤ lam) (hc : 0 < c)
    (hx_meas : Measurable x) (hy_meas : Measurable y)
    (hx_bdd : BddAbove ((fun v : ℝ ↦ |x v|) '' Set.Ici 0))
    (hy_bdd : BddAbove ((fun v : ℝ ↦ |y v|) '' Set.Ici 0)) :
    supDist (deficitRenewalOp lam c z μX x) (deficitRenewalOp lam c z μX y) ≤
      claimLoadRatio lam μX c * supDist x y := by
  obtain ⟨Bx, hBx⟩ := hx_bdd
  obtain ⟨By, hBy⟩ := hy_bdd
  have hxy_bdd : BddAbove ((fun v : ℝ ↦ |x v - y v|) '' Set.Ici 0) := by
    refine ⟨Bx + By, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (abs_sub (x v) (y v)).trans (add_le_add (hBx ⟨v, hv, rfl⟩) (hBy ⟨v, hv, rfl⟩))
  have h_tail_int : IntegrableOn (fun s ↦ μX.real (Set.Ioi s)) (Set.Ioi 0) :=
    integrableOn_Ioi_measureReal_Ioi h_int 0
  have h_meas_tail : Measurable fun s : ℝ ↦ μX.real (Set.Ioi s) :=
    (Antitone.measurable (f := fun s : ℝ ↦ μX (Set.Ioi s)) fun _ _ hab ↦
      measure_mono (Set.Ioi_subset_Ioi hab)).ennreal_toReal
  refine supDist_le_of_forall fun u hu ↦ ?_
  have h_int_f : ∀ {f : ℝ → ℝ} {B : ℝ}, Measurable f →
      (∀ v ≥ 0, |f v| ≤ B) → IntegrableOn (fun t ↦ f (u - t) * μX.real (Set.Ioi t)) (Set.Ioc 0 u) :=
    fun {f B} hf hB ↦
      ((h_tail_int.mono_set Set.Ioc_subset_Ioi_self).const_mul B).mono'
        (((hf.comp (measurable_const.sub measurable_id)).mul h_meas_tail).aestronglyMeasurable)
        (ae_restrict_mem measurableSet_Ioc |>.mono fun t ht ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg measureReal_nonneg]
          exact mul_le_mul_of_nonneg_right (hB (u - t) (sub_nonneg.mpr ht.2)) measureReal_nonneg)
  have hix := h_int_f hx_meas fun v hv ↦ hBx ⟨v, hv, rfl⟩
  have hiy := h_int_f hy_meas fun v hv ↦ hBy ⟨v, hv, rfl⟩
  have h_sub_int : IntegrableOn (fun t ↦ (x (u - t) - y (u - t)) * μX.real (Set.Ioi t))
      (Set.Ioc 0 u) :=
    (hix.sub hiy).congr_fun
      (fun t _ ↦ (sub_mul (x (u - t)) (y (u - t)) (μX.real (Set.Ioi t))).symm) measurableSet_Ioc
  rw [deficitRenewalOp_apply, deficitRenewalOp_apply, ← mul_sub, add_sub_add_left_eq_sub,
    ← integral_sub hix hiy]
  simp_rw [← sub_mul]
  rw [abs_mul, abs_of_nonneg (div_nonneg hlam hc.le)]
  have h_norm_int : IntegrableOn (fun t ↦ |x (u - t) - y (u - t)| * μX.real (Set.Ioi t))
      (Set.Ioc 0 u) :=
    IntegrableOn.congr_fun h_sub_int.norm
      (fun t _ ↦ by rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg measureReal_nonneg])
      measurableSet_Ioc
  calc (lam / c) * |∫ t in Set.Ioc 0 u, (x (u - t) - y (u - t)) * μX.real (Set.Ioi t)|
      ≤ (lam / c) * ∫ t in Set.Ioc 0 u, |x (u - t) - y (u - t)| * μX.real (Set.Ioi t) :=
        mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
            (setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg measureReal_nonneg]))
          (div_nonneg hlam hc.le)
    _ ≤ (lam / c) * ∫ t in Set.Ioc 0 u, supDist x y * μX.real (Set.Ioi t) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on h_norm_int
            ((h_tail_int.mono_set Set.Ioc_subset_Ioi_self).const_mul (supDist x y))
            measurableSet_Ioc fun t ht ↦
              mul_le_mul_of_nonneg_right
                (abs_sub_le_supDist (sub_nonneg.mpr ht.2) hxy_bdd) measureReal_nonneg)
          (div_nonneg hlam hc.le)
    _ ≤ (lam / c) * ∫ t in Set.Ioi (0 : ℝ), supDist x y * μX.real (Set.Ioi t) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (h_tail_int.const_mul (supDist x y))
            (ae_of_all _ fun _ ↦ mul_nonneg (supDist_nonneg x y) measureReal_nonneg)
            (Eventually.of_forall fun _ ht ↦ Set.Ioc_subset_Ioi_self ht))
          (div_nonneg hlam hc.le)
    _ = claimLoadRatio lam μX c * supDist x y := by
        rw [integral_const_mul, integral_Ioi_zero_measureReal_Ioi h_supp h_int,
          claimLoadRatio_apply]
        ring

/-! ### Section 4: Truncated Tail Metric and Sharp Continuity Bounds for the Deficit at Ruin -/

/-- Truncated tail `L¹` metric `\mathcal{Q}_y(F, \widetilde{F}) =
\int_y^\infty |\overline{F}(t) - \overline{\widetilde{F}}(t)|\,dt`. -/
def tailTruncDist (y : ℝ) (μ ν : Measure ℝ) : ℝ :=
  ∫ t in Set.Ioi y, |μ.real (Set.Ioi t) - ν.real (Set.Ioi t)|

/-- Function-level unfolding of `tailTruncDist`. -/
theorem tailTruncDist_def (y : ℝ) (μ ν : Measure ℝ) :
    tailTruncDist y μ ν = ∫ t in Set.Ioi y, |μ.real (Set.Ioi t) - ν.real (Set.Ioi t)| := (rfl)

/-- Pointwise evaluation of `tailTruncDist`. -/
@[simp, grind =]
theorem tailTruncDist_apply (y : ℝ) (μ ν : Measure ℝ) :
    tailTruncDist y μ ν = ∫ t in Set.Ioi y, |μ.real (Set.Ioi t) - ν.real (Set.Ioi t)| := (rfl)

/-- Nonnegativity of `tailTruncDist`. -/
theorem tailTruncDist_nonneg (y : ℝ) (μ ν : Measure ℝ) : 0 ≤ tailTruncDist y μ ν :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Symmetry of `tailTruncDist`. -/
theorem tailTruncDist_comm (y : ℝ) (μ ν : Measure ℝ) :
    tailTruncDist y μ ν = tailTruncDist y ν μ := by
  rw [tailTruncDist_apply, tailTruncDist_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ abs_sub_comm _ _

/-- Vanishing of `tailTruncDist y μ μ`. -/
theorem tailTruncDist_self (y : ℝ) (μ : Measure ℝ) : tailTruncDist y μ μ = 0 := by
  simp [tailTruncDist_apply]

/-- Antitonicity of `y ↦ tailTruncDist y μ ν` for finite-first-moment measures `μ, ν`. -/
theorem antitone_tailTruncDist {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ |x|) μ) (hν : Integrable (fun x : ℝ ↦ |x|) ν) :
    Antitone (fun y : ℝ ↦ tailTruncDist y μ ν) := fun y₁ y₂ hy ↦ by
  have hi : IntegrableOn (fun t ↦ |μ.real (Set.Ioi t) - ν.real (Set.Ioi t)|) (Set.Ioi y₁) :=
    ((integrableOn_Ioi_measureReal_Ioi hμ y₁).sub
      (integrableOn_Ioi_measureReal_Ioi hν y₁)).norm
  exact setIntegral_mono_set hi (ae_of_all _ fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun _ ht ↦ Set.Ioi_subset_Ioi hy ht)

/-- Decomposition of `\mathcal{Q}_0(\mu, \nu)` at any threshold `y ≥ 0` into the `(0, y]`
contribution and `\mathcal{Q}_y(\mu, \nu)`:
`tailTruncDist 0 μ ν = (∫ t in Set.Ioc 0 y, |μ.real (Set.Ioi t) - ν.real (Set.Ioi t)|) +
tailTruncDist y μ ν`. -/
theorem tailTruncDist_zero_eq_Ioc_add {y : ℝ} {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : Integrable (fun x : ℝ ↦ |x|) μ)
    (hν : Integrable (fun x : ℝ ↦ |x|) ν) (hy : 0 ≤ y) :
    tailTruncDist 0 μ ν =
      (∫ t in Set.Ioc 0 y, |μ.real (Set.Ioi t) - ν.real (Set.Ioi t)|) + tailTruncDist y μ ν := by
  have hi : IntegrableOn (fun t ↦ |μ.real (Set.Ioi t) - ν.real (Set.Ioi t)|) (Set.Ioi 0) :=
    ((integrableOn_Ioi_measureReal_Ioi hμ 0).sub
      (integrableOn_Ioi_measureReal_Ioi hν 0)).norm
  rw [tailTruncDist_apply, tailTruncDist_apply, ← Set.Ioc_union_Ioi_eq_Ioi hy,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Set.Ioc_subset_Ioi_self) (hi.mono_set (Set.Ioi_subset_Ioi hy))]

private lemma stepDeficitTail_operator_diff_le {lam₁ lam₂ c y : ℝ} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {x : ℝ → ℝ}
    (h_supp₂ : μ₂ (Set.Iio 0) = 0)
    (h_int₁ : Integrable (fun s : ℝ ↦ |s|) μ₁) (h_int₂ : Integrable (fun s : ℝ ↦ |s|) μ₂)
    (hlam₁ : 0 ≤ lam₁) (hc : 0 < c) (hy : 0 ≤ y)
    (hx_meas : Measurable x) (hx_b : ∀ u ≥ 0, 0 ≤ x u ∧ x u ≤ 1) :
    supDist (deficitRenewalOp lam₁ c y μ₁ x) (deficitRenewalOp lam₂ c y μ₂ x) ≤
      (lam₁ / c) * tailTruncDist 0 μ₁ μ₂ + (|lam₁ - lam₂| / c) * ∫ s, s ∂μ₂ := by
  have hm_tail : ∀ μ : Measure ℝ, Measurable fun s : ℝ ↦ μ.real (Set.Ioi s) := fun μ ↦
    (Antitone.measurable (f := fun s : ℝ ↦ μ (Set.Ioi s)) fun _ _ hab ↦
      measure_mono (Set.Ioi_subset_Ioi hab)).ennreal_toReal
  have ht₁ : ∀ a : ℝ, IntegrableOn (fun s ↦ μ₁.real (Set.Ioi s)) (Set.Ioi a) :=
    fun a ↦ integrableOn_Ioi_measureReal_Ioi h_int₁ a
  have ht₂ : ∀ a : ℝ, IntegrableOn (fun s ↦ μ₂.real (Set.Ioi s)) (Set.Ioi a) :=
    fun a ↦ integrableOn_Ioi_measureReal_Ioi h_int₂ a
  refine supDist_le_of_forall fun u hu ↦ ?_
  have h_conv_int : ∀ (μ : Measure ℝ), [IsFiniteMeasure μ] →
      (∀ a : ℝ, IntegrableOn (fun s ↦ μ.real (Set.Ioi s)) (Set.Ioi a)) →
      IntegrableOn (fun t ↦ x (u - t) * μ.real (Set.Ioi t)) (Set.Ioc 0 u) :=
    fun μ _ ht ↦
      ((ht 0).mono_set Set.Ioc_subset_Ioi_self).mono'
        (((hx_meas.comp (measurable_const.sub measurable_id)).mul (hm_tail μ)).aestronglyMeasurable)
        (ae_restrict_mem measurableSet_Ioc |>.mono fun t ht_mem ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hx_b (u - t) (sub_nonneg.mpr ht_mem.2)).1
            measureReal_nonneg)]
          exact mul_le_of_le_one_left measureReal_nonneg
            (hx_b (u - t) (sub_nonneg.mpr ht_mem.2)).2)
  have hc₁ := h_conv_int μ₁ ht₁
  have hc₂ := h_conv_int μ₂ ht₂
  set I₁ := (∫ t in Set.Ioi (y + u), μ₁.real (Set.Ioi t)) +
    ∫ t in Set.Ioc 0 u, x (u - t) * μ₁.real (Set.Ioi t)
  set I₂ := (∫ t in Set.Ioi (y + u), μ₂.real (Set.Ioi t)) +
    ∫ t in Set.Ioc 0 u, x (u - t) * μ₂.real (Set.Ioi t)
  have h_split : deficitRenewalOp lam₁ c y μ₁ x u - deficitRenewalOp lam₂ c y μ₂ x u =
      (lam₁ / c) * (I₁ - I₂) + ((lam₁ - lam₂) / c) * I₂ := by
    rw [deficitRenewalOp_apply, deficitRenewalOp_apply]; ring
  have h_I₁_sub_I₂ : |I₁ - I₂| ≤ tailTruncDist 0 μ₁ μ₂ := by
    have hd_int : ∀ a : ℝ, IntegrableOn (fun t ↦ |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)|)
        (Set.Ioi a) := fun a ↦ ((ht₁ a).sub (ht₂ a)).norm
    have h_d1 : |(∫ t in Set.Ioi (y + u), μ₁.real (Set.Ioi t)) -
        ∫ t in Set.Ioi (y + u), μ₂.real (Set.Ioi t)| ≤
        ∫ t in Set.Ioi (y + u), |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)| := by
      rw [← integral_sub (ht₁ (y + u)) (ht₂ (y + u))]
      exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
        (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ Real.norm_eq_abs _)
    have h_d2 : |(∫ t in Set.Ioc 0 u, x (u - t) * μ₁.real (Set.Ioi t)) -
        ∫ t in Set.Ioc 0 u, x (u - t) * μ₂.real (Set.Ioi t)| ≤
        ∫ t in Set.Ioc 0 u, |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)| := by
      rw [← integral_sub hc₁ hc₂]
      simp_rw [← mul_sub]
      have h_sub_norm : IntegrableOn
          (fun t ↦ |x (u - t) * (μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t))|) (Set.Ioc 0 u) :=
        ((hc₁.sub hc₂).congr_fun (fun t _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioc).norm
      calc |∫ t in Set.Ioc 0 u, x (u - t) * (μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t))|
          ≤ ∫ t in Set.Ioc 0 u, |x (u - t) * (μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t))| :=
            (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
              (setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ Real.norm_eq_abs _)
        _ ≤ ∫ t in Set.Ioc 0 u, |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)| :=
            setIntegral_mono_on h_sub_norm ((hd_int 0).mono_set Set.Ioc_subset_Ioi_self)
              measurableSet_Ioc fun t ht_mem ↦ by
                rw [abs_mul, abs_of_nonneg (hx_b (u - t) (sub_nonneg.mpr ht_mem.2)).1]
                exact mul_le_of_le_one_left (abs_nonneg _)
                  (hx_b (u - t) (sub_nonneg.mpr ht_mem.2)).2
    have h_sum_disj : (∫ t in Set.Ioc 0 u, |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)|) +
        (∫ t in Set.Ioi (y + u), |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)|) ≤
        tailTruncDist 0 μ₁ μ₂ := by
      rw [tailTruncDist_apply]
      have h_disj : Disjoint (Set.Ioc 0 u) (Set.Ioi (y + u)) :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.out]
      rw [← setIntegral_union h_disj measurableSet_Ioi
        ((hd_int 0).mono_set Set.Ioc_subset_Ioi_self)
        ((hd_int 0).mono_set (Set.Ioi_subset_Ioi (by linarith)))]
      exact setIntegral_mono_set (hd_int 0) (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun t ht_u ↦ by
          rcases ht_u with ht1 | ht2
          · exact ht1.1
          · exact lt_of_le_of_lt (by linarith) ht2)
    have h_tri : |I₁ - I₂| ≤
        |(∫ t in Set.Ioi (y + u), μ₁.real (Set.Ioi t)) -
          ∫ t in Set.Ioi (y + u), μ₂.real (Set.Ioi t)| +
        |(∫ t in Set.Ioc 0 u, x (u - t) * μ₁.real (Set.Ioi t)) -
          ∫ t in Set.Ioc 0 u, x (u - t) * μ₂.real (Set.Ioi t)| := by
      dsimp only [I₁, I₂]
      rw [show (∫ t in Set.Ioi (y + u), μ₁.real (Set.Ioi t)) +
            (∫ t in Set.Ioc 0 u, x (u - t) * μ₁.real (Set.Ioi t)) -
            ((∫ t in Set.Ioi (y + u), μ₂.real (Set.Ioi t)) +
              ∫ t in Set.Ioc 0 u, x (u - t) * μ₂.real (Set.Ioi t)) =
          ((∫ t in Set.Ioi (y + u), μ₁.real (Set.Ioi t)) -
            ∫ t in Set.Ioi (y + u), μ₂.real (Set.Ioi t)) +
          ((∫ t in Set.Ioc 0 u, x (u - t) * μ₁.real (Set.Ioi t)) -
            ∫ t in Set.Ioc 0 u, x (u - t) * μ₂.real (Set.Ioi t)) by ring]
      exact abs_add_le _ _
    linarith
  have h_I₂_nn : 0 ≤ I₂ :=
    add_nonneg (integral_nonneg fun _ ↦ measureReal_nonneg)
      (setIntegral_nonneg measurableSet_Ioc fun t ht_mem ↦
        mul_nonneg (hx_b (u - t) (sub_nonneg.mpr ht_mem.2)).1 measureReal_nonneg)
  have h_I₂_le : I₂ ≤ ∫ s, s ∂μ₂ := by
    have h1 : (∫ t in Set.Ioi (y + u), μ₂.real (Set.Ioi t)) ≤
        ∫ t in Set.Ioi u, μ₂.real (Set.Ioi t) :=
      setIntegral_mono_set (ht₂ u) (ae_of_all _ fun _ ↦ measureReal_nonneg)
        (Eventually.of_forall fun _ (ht_mem : y + u < _) ↦ show u < _ by linarith)
    have h2 : (∫ t in Set.Ioc 0 u, x (u - t) * μ₂.real (Set.Ioi t)) ≤
        ∫ t in Set.Ioc 0 u, μ₂.real (Set.Ioi t) :=
      setIntegral_mono_on hc₂ ((ht₂ 0).mono_set Set.Ioc_subset_Ioi_self)
        measurableSet_Ioc fun t ht_mem ↦
          mul_le_of_le_one_left measureReal_nonneg (hx_b (u - t) (sub_nonneg.mpr ht_mem.2)).2
    have h3 : (∫ t in Set.Ioc 0 u, μ₂.real (Set.Ioi t)) +
        (∫ t in Set.Ioi u, μ₂.real (Set.Ioi t)) = ∫ s, s ∂μ₂ := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((ht₂ 0).mono_set Set.Ioc_subset_Ioi_self)
        ((ht₂ 0).mono_set (Set.Ioi_subset_Ioi hu)),
        Set.Ioc_union_Ioi_eq_Ioi hu, integral_Ioi_zero_measureReal_Ioi h_supp₂ h_int₂]
    linarith
  rw [h_split]
  calc |(lam₁ / c) * (I₁ - I₂) + ((lam₁ - lam₂) / c) * I₂|
      ≤ |(lam₁ / c) * (I₁ - I₂)| + |((lam₁ - lam₂) / c) * I₂| := abs_add_le _ _
    _ = (lam₁ / c) * |I₁ - I₂| + (|lam₁ - lam₂| / c) * I₂ := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hlam₁ hc.le), abs_mul, abs_div,
          abs_of_pos hc, abs_of_nonneg h_I₂_nn]
    _ ≤ (lam₁ / c) * tailTruncDist 0 μ₁ μ₂ + (|lam₁ - lam₂| / c) * ∫ s, s ∂μ₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h_I₁_sub_I₂ (div_nonneg hlam₁ hc.le))
          (mul_le_mul_of_nonneg_left h_I₂_le (div_nonneg (abs_nonneg _) hc.le))

private lemma supDist_stepDeficitTail_le {lam₁ lam₂ c y : ℝ} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h_supp₁ : μ₁ (Set.Iic 0) = 0) (h_supp₂ : μ₂ (Set.Iic 0) = 0)
    (h_int₁ : Integrable (fun s : ℝ ↦ |s|) μ₁) (h_int₂ : Integrable (fun s : ℝ ↦ |s|) μ₂)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hc : 0 < c)
    (h_net₁ : claimLoadRatio lam₁ μ₁ c < 1) (h_net₂ : claimLoadRatio lam₂ μ₂ c < 1)
    (hy : 0 ≤ y) :
    supDist (stepDeficitTail lam₁ μ₁ c y) (stepDeficitTail lam₂ μ₂ c y) ≤
      (1 / (c - lam₁ * ∫ s, s ∂μ₁)) *
        (lam₁ * tailTruncDist 0 μ₁ μ₂ + |lam₁ - lam₂| * ∫ s, s ∂μ₂) := by
  set ψ₁ := stepDeficitTail lam₁ μ₁ c y
  set ψ₂ := stepDeficitTail lam₂ μ₂ c y
  have h_supp₁_io : μ₁ (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self h_supp₁
  have h_supp₂_io : μ₂ (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self h_supp₂
  have hm₁ : Measurable ψ₁ := measurable_stepDeficitTail hlam₁ μ₁ c y
  have hm₂ : Measurable ψ₂ := measurable_stepDeficitTail hlam₂ μ₂ c y
  have hb₁ : ∀ u ≥ 0, 0 ≤ ψ₁ u ∧ ψ₁ u ≤ 1 := fun u _ ↦ stepDeficitTail_bounds hlam₁ μ₁ c y u
  have hb₂ : ∀ u ≥ 0, 0 ≤ ψ₂ u ∧ ψ₂ u ≤ 1 := fun u _ ↦ stepDeficitTail_bounds hlam₂ μ₂ c y u
  have hfp₁ : ∀ u ≥ 0, ψ₁ u = deficitRenewalOp lam₁ c y μ₁ ψ₁ u := fun u hu ↦ by
    rw [deficitRenewalOp_apply, add_comm y u, add_comm (∫ _ in Set.Ioi _, _)]
    exact stepDeficitTail_eq_renewal h_supp₁ h_int₁ hlam₁ hc h_net₁ hu hy
  have hfp₂ : ∀ u ≥ 0, ψ₂ u = deficitRenewalOp lam₂ c y μ₂ ψ₂ u := fun u hu ↦ by
    rw [deficitRenewalOp_apply, add_comm y u, add_comm (∫ _ in Set.Ioi _, _)]
    exact stepDeficitTail_eq_renewal h_supp₂ h_int₂ hlam₂ hc h_net₂ hu hy
  have hTψ₂_b : ∀ u ≥ 0, 0 ≤ deficitRenewalOp lam₁ c y μ₁ ψ₂ u ∧
      deficitRenewalOp lam₁ c y μ₁ ψ₂ u ≤ 1 := fun u hu ↦
    deficitRenewalOp_mapsTo_unitInterval h_supp₁_io h_int₁ hlam₁.le hc h_net₁.le hy hm₂ hb₂ hu
  have h_eq_op : supDist ψ₁ ψ₂ =
      supDist (deficitRenewalOp lam₁ c y μ₁ ψ₁) (deficitRenewalOp lam₂ c y μ₂ ψ₂) := by
    rw [supDist_apply, supDist_apply]
    congr 1; ext z; simp only [mem_image, mem_Ici]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by rw [← hfp₁ u hu, ← hfp₂ u hu, h]⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by rw [hfp₁ u hu, hfp₂ u hu, h]⟩⟩
  have h_tri : supDist ψ₁ ψ₂ ≤
      supDist (deficitRenewalOp lam₁ c y μ₁ ψ₁) (deficitRenewalOp lam₁ c y μ₁ ψ₂) +
        supDist (deficitRenewalOp lam₁ c y μ₁ ψ₂) (deficitRenewalOp lam₂ c y μ₂ ψ₂) := by
    rw [h_eq_op]
    exact supDist_triangle
      (bddAbove_abs_sub_of_unitInterval (fun u hu ↦ hfp₁ u hu ▸ hb₁ u hu) hTψ₂_b)
      (bddAbove_abs_sub_of_unitInterval hTψ₂_b (fun u hu ↦ hfp₂ u hu ▸ hb₂ u hu))
  have h_contr := supDist_deficitRenewalOp_le (z := y) h_supp₁_io h_int₁ hlam₁.le hc hm₁ hm₂
    ⟨1, by rintro _ ⟨u, hu, rfl⟩; change |ψ₁ u| ≤ 1
           rw [abs_of_nonneg (hb₁ u hu).1]; exact (hb₁ u hu).2⟩
    ⟨1, by rintro _ ⟨u, hu, rfl⟩; change |ψ₂ u| ≤ 1
           rw [abs_of_nonneg (hb₂ u hu).1]; exact (hb₂ u hu).2⟩
  have h_diff := stepDeficitTail_operator_diff_le (lam₂ := lam₂) h_supp₂_io h_int₁ h_int₂
    hlam₁.le hc hy hm₂ hb₂
  have h_denom_pos : 0 < c - lam₁ * ∫ s, s ∂μ₁ := by
    have h_lt : (lam₁ * ∫ s, s ∂μ₁) / c < 1 := by rwa [← claimLoadRatio_apply]
    linarith [(div_lt_one hc).mp h_lt]
  have h_one_sub : (1 - claimLoadRatio lam₁ μ₁ c) * supDist ψ₁ ψ₂ ≤
      (lam₁ / c) * tailTruncDist 0 μ₁ μ₂ + (|lam₁ - lam₂| / c) * ∫ s, s ∂μ₂ := by
    linarith
  have h_mul_c := mul_le_mul_of_nonneg_left h_one_sub hc.le
  have h_lhs_c : c * ((1 - claimLoadRatio lam₁ μ₁ c) * supDist ψ₁ ψ₂) =
      (c - lam₁ * ∫ s, s ∂μ₁) * supDist ψ₁ ψ₂ := by
    rw [claimLoadRatio_apply]
    field_simp [hc.ne']
  have h_rhs_c : c * ((lam₁ / c) * tailTruncDist 0 μ₁ μ₂ +
      (|lam₁ - lam₂| / c) * ∫ s, s ∂μ₂) =
      lam₁ * tailTruncDist 0 μ₁ μ₂ + |lam₁ - lam₂| * ∫ s, s ∂μ₂ := by
    field_simp [hc.ne']
  rw [h_lhs_c, h_rhs_c] at h_mul_c
  rw [one_div_mul_eq_div, le_div_iff₀' h_denom_pos]
  exact h_mul_c

/-- **Sharp repaired uniform continuity bound for the deficit at ruin**: for two classical
Cramér–Lundberg risk processes with arrival rates `lam₁, lam₂ > 0`, common premium rate `c > 0`,
and positive integrable claim laws `μ₁, μ₂` satisfying the net-profit conditions, for every `y ≥ 0`,
`\sup_{u ≥ 0} |\overline{G}(u, y) - \overline{\widetilde{G}}(u, y)| ≤ \frac{1}{c - \lambda \mu}
\left( \lambda \mathcal{Q}_0(F, \widetilde{F})
+ |\lambda - \widetilde{\lambda}| \widetilde{\mu} \right)`,
where `\mathcal{Q}_0(F, \widetilde{F}) =
\int_0^y |\overline{F}(t) - \overline{\widetilde{F}}(t)|\,dt + \mathcal{Q}_y(F, \widetilde{F})`. -/
theorem supDist_deficitTail_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {N₁ : ℝ → Ω₁ → ℕ} {T₁ : ℕ → Ω₁ → ℝ} {X₁ : ℕ → Ω₁ → ℝ}
    {N₂ : ℝ → Ω₂ → ℕ} {T₂ : ℕ → Ω₂ → ℝ} {X₂ : ℕ → Ω₂ → ℝ}
    {lam₁ lam₂ c y : ℝ} {μ₁ μ₂ : Measure ℝ}
    (hlam₁ : 0 < lam₁) (hT₁_meas : ∀ k, Measurable (T₁ k)) (h0₁ : ∀ ω, T₁ 0 ω = 0)
    (hΔ₁_indep : iIndepFun (fun k ω ↦ T₁ (k + 1) ω - T₁ k ω) P₁)
    (hΔ₁_law : ∀ k, HasLaw (fun ω ↦ T₁ (k + 1) ω - T₁ k ω) (expMeasure lam₁) P₁)
    (hN₁ : ∀ t ω, N₁ t ω = sSup {k : ℕ | T₁ k ω ≤ t})
    (hX₁_meas : ∀ i, Measurable (X₁ i)) (hX₁_indep : iIndepFun X₁ P₁)
    (hX₁_law : ∀ i, HasLaw (X₁ i) μ₁ P₁)
    (h_indep₁ : IndepFun (fun ω k ↦ T₁ (k + 1) ω - T₁ k ω) (fun ω i ↦ X₁ i ω) P₁)
    (hlam₂ : 0 < lam₂) (hT₂_meas : ∀ k, Measurable (T₂ k)) (h0₂ : ∀ ω, T₂ 0 ω = 0)
    (hΔ₂_indep : iIndepFun (fun k ω ↦ T₂ (k + 1) ω - T₂ k ω) P₂)
    (hΔ₂_law : ∀ k, HasLaw (fun ω ↦ T₂ (k + 1) ω - T₂ k ω) (expMeasure lam₂) P₂)
    (hN₂ : ∀ t ω, N₂ t ω = sSup {k : ℕ | T₂ k ω ≤ t})
    (hX₂_meas : ∀ i, Measurable (X₂ i)) (hX₂_indep : iIndepFun X₂ P₂)
    (hX₂_law : ∀ i, HasLaw (X₂ i) μ₂ P₂)
    (h_indep₂ : IndepFun (fun ω k ↦ T₂ (k + 1) ω - T₂ k ω) (fun ω i ↦ X₂ i ω) P₂)
    (h_supp₁ : μ₁ (Set.Iic 0) = 0) (h_supp₂ : μ₂ (Set.Iic 0) = 0)
    (h_int₁ : Integrable (fun s : ℝ ↦ |s|) μ₁) (h_int₂ : Integrable (fun s : ℝ ↦ |s|) μ₂)
    (hc : 0 < c) (h_net₁ : claimLoadRatio lam₁ μ₁ c < 1)
    (h_net₂ : claimLoadRatio lam₂ μ₂ c < 1) (hy : 0 ≤ y) :
    supDist (fun u ↦ deficitTail P₁ u y c N₁ X₁) (fun u ↦ deficitTail P₂ u y c N₂ X₂) ≤
      (1 / (c - lam₁ * ∫ s, s ∂μ₁)) *
        (lam₁ * tailTruncDist 0 μ₁ μ₂ + |lam₁ - lam₂| * ∫ s, s ∂μ₂) := by
  let _ : IsProbabilityMeasure μ₁ := (hX₁_law 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure μ₂ := (hX₂_law 0).isProbabilityMeasure_iff.mp inferInstance
  have hb₁ : (fun u ↦ deficitTail P₁ u y c N₁ X₁) = stepDeficitTail lam₁ μ₁ c y :=
    funext fun u ↦ deficitTail_eq_stepDeficitTail u y c hlam₁ hT₁_meas h0₁ hΔ₁_indep hΔ₁_law hN₁
      hX₁_meas hX₁_indep hX₁_law h_indep₁ hc.le
  have hb₂ : (fun u ↦ deficitTail P₂ u y c N₂ X₂) = stepDeficitTail lam₂ μ₂ c y :=
    funext fun u ↦ deficitTail_eq_stepDeficitTail u y c hlam₂ hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂
      hX₂_meas hX₂_indep hX₂_law h_indep₂ hc.le
  rw [hb₁, hb₂]
  exact supDist_stepDeficitTail_le h_supp₁ h_supp₂ h_int₁ h_int₂ hlam₁ hlam₂ hc h_net₁ h_net₂ hy

/-- Symmetric variant of `supDist_deficitTail_le` with prefactor `1 / (c - lam₂ * ∫ s, s ∂μ₂)`. -/
theorem supDist_deficitTail_le_symm {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {N₁ : ℝ → Ω₁ → ℕ} {T₁ : ℕ → Ω₁ → ℝ} {X₁ : ℕ → Ω₁ → ℝ}
    {N₂ : ℝ → Ω₂ → ℕ} {T₂ : ℕ → Ω₂ → ℝ} {X₂ : ℕ → Ω₂ → ℝ}
    {lam₁ lam₂ c y : ℝ} {μ₁ μ₂ : Measure ℝ}
    (hlam₁ : 0 < lam₁) (hT₁_meas : ∀ k, Measurable (T₁ k)) (h0₁ : ∀ ω, T₁ 0 ω = 0)
    (hΔ₁_indep : iIndepFun (fun k ω ↦ T₁ (k + 1) ω - T₁ k ω) P₁)
    (hΔ₁_law : ∀ k, HasLaw (fun ω ↦ T₁ (k + 1) ω - T₁ k ω) (expMeasure lam₁) P₁)
    (hN₁ : ∀ t ω, N₁ t ω = sSup {k : ℕ | T₁ k ω ≤ t})
    (hX₁_meas : ∀ i, Measurable (X₁ i)) (hX₁_indep : iIndepFun X₁ P₁)
    (hX₁_law : ∀ i, HasLaw (X₁ i) μ₁ P₁)
    (h_indep₁ : IndepFun (fun ω k ↦ T₁ (k + 1) ω - T₁ k ω) (fun ω i ↦ X₁ i ω) P₁)
    (hlam₂ : 0 < lam₂) (hT₂_meas : ∀ k, Measurable (T₂ k)) (h0₂ : ∀ ω, T₂ 0 ω = 0)
    (hΔ₂_indep : iIndepFun (fun k ω ↦ T₂ (k + 1) ω - T₂ k ω) P₂)
    (hΔ₂_law : ∀ k, HasLaw (fun ω ↦ T₂ (k + 1) ω - T₂ k ω) (expMeasure lam₂) P₂)
    (hN₂ : ∀ t ω, N₂ t ω = sSup {k : ℕ | T₂ k ω ≤ t})
    (hX₂_meas : ∀ i, Measurable (X₂ i)) (hX₂_indep : iIndepFun X₂ P₂)
    (hX₂_law : ∀ i, HasLaw (X₂ i) μ₂ P₂)
    (h_indep₂ : IndepFun (fun ω k ↦ T₂ (k + 1) ω - T₂ k ω) (fun ω i ↦ X₂ i ω) P₂)
    (h_supp₁ : μ₁ (Set.Iic 0) = 0) (h_supp₂ : μ₂ (Set.Iic 0) = 0)
    (h_int₁ : Integrable (fun s : ℝ ↦ |s|) μ₁) (h_int₂ : Integrable (fun s : ℝ ↦ |s|) μ₂)
    (hc : 0 < c) (h_net₁ : claimLoadRatio lam₁ μ₁ c < 1)
    (h_net₂ : claimLoadRatio lam₂ μ₂ c < 1) (hy : 0 ≤ y) :
    supDist (fun u ↦ deficitTail P₁ u y c N₁ X₁) (fun u ↦ deficitTail P₂ u y c N₂ X₂) ≤
      (1 / (c - lam₂ * ∫ s, s ∂μ₂)) *
        (lam₂ * tailTruncDist 0 μ₁ μ₂ + |lam₁ - lam₂| * ∫ s, s ∂μ₁) := by
  rw [supDist_comm, tailTruncDist_comm 0 μ₁ μ₂, abs_sub_comm lam₁ lam₂]
  exact supDist_deficitTail_le hlam₂ hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂ hX₂_meas hX₂_indep
    hX₂_law h_indep₂ hlam₁ hT₁_meas h0₁ hΔ₁_indep hΔ₁_law hN₁ hX₁_meas hX₁_indep hX₁_law h_indep₁
    h_supp₂ h_supp₁ h_int₂ h_int₁ hc h_net₂ h_net₁ hy

/-- Exact recovery of the single-`\mathcal{Q}_y` bound when the two claim survival tails agree
almost everywhere on `(0, y]`: when `μ₁.real (Set.Ioi t) = μ₂.real (Set.Ioi t)` for Lebesgue-a.e.
`t ∈ Set.Ioc 0 y`, the convolution difference vanishes on `(0, \min(u, y)]` and combines with the
disjoint tail integral on `(u + y, ∞)` into a single `\mathcal{Q}_y(F, \widetilde{F})`. -/
theorem supDist_deficitTail_le_of_ae_eq_Ioc {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {N₁ : ℝ → Ω₁ → ℕ} {T₁ : ℕ → Ω₁ → ℝ} {X₁ : ℕ → Ω₁ → ℝ}
    {N₂ : ℝ → Ω₂ → ℕ} {T₂ : ℕ → Ω₂ → ℝ} {X₂ : ℕ → Ω₂ → ℝ}
    {lam₁ lam₂ c y : ℝ} {μ₁ μ₂ : Measure ℝ}
    (hlam₁ : 0 < lam₁) (hT₁_meas : ∀ k, Measurable (T₁ k)) (h0₁ : ∀ ω, T₁ 0 ω = 0)
    (hΔ₁_indep : iIndepFun (fun k ω ↦ T₁ (k + 1) ω - T₁ k ω) P₁)
    (hΔ₁_law : ∀ k, HasLaw (fun ω ↦ T₁ (k + 1) ω - T₁ k ω) (expMeasure lam₁) P₁)
    (hN₁ : ∀ t ω, N₁ t ω = sSup {k : ℕ | T₁ k ω ≤ t})
    (hX₁_meas : ∀ i, Measurable (X₁ i)) (hX₁_indep : iIndepFun X₁ P₁)
    (hX₁_law : ∀ i, HasLaw (X₁ i) μ₁ P₁)
    (h_indep₁ : IndepFun (fun ω k ↦ T₁ (k + 1) ω - T₁ k ω) (fun ω i ↦ X₁ i ω) P₁)
    (hlam₂ : 0 < lam₂) (hT₂_meas : ∀ k, Measurable (T₂ k)) (h0₂ : ∀ ω, T₂ 0 ω = 0)
    (hΔ₂_indep : iIndepFun (fun k ω ↦ T₂ (k + 1) ω - T₂ k ω) P₂)
    (hΔ₂_law : ∀ k, HasLaw (fun ω ↦ T₂ (k + 1) ω - T₂ k ω) (expMeasure lam₂) P₂)
    (hN₂ : ∀ t ω, N₂ t ω = sSup {k : ℕ | T₂ k ω ≤ t})
    (hX₂_meas : ∀ i, Measurable (X₂ i)) (hX₂_indep : iIndepFun X₂ P₂)
    (hX₂_law : ∀ i, HasLaw (X₂ i) μ₂ P₂)
    (h_indep₂ : IndepFun (fun ω k ↦ T₂ (k + 1) ω - T₂ k ω) (fun ω i ↦ X₂ i ω) P₂)
    (h_supp₁ : μ₁ (Set.Iic 0) = 0) (h_supp₂ : μ₂ (Set.Iic 0) = 0)
    (h_int₁ : Integrable (fun s : ℝ ↦ |s|) μ₁) (h_int₂ : Integrable (fun s : ℝ ↦ |s|) μ₂)
    (hc : 0 < c) (h_net₁ : claimLoadRatio lam₁ μ₁ c < 1)
    (h_net₂ : claimLoadRatio lam₂ μ₂ c < 1) (hy : 0 ≤ y)
    (h_agree : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 y),
      μ₁.real (Set.Ioi t) = μ₂.real (Set.Ioi t)) :
    supDist (fun u ↦ deficitTail P₁ u y c N₁ X₁) (fun u ↦ deficitTail P₂ u y c N₂ X₂) ≤
      (1 / (c - lam₁ * ∫ s, s ∂μ₁)) *
        (lam₁ * tailTruncDist y μ₁ μ₂ + |lam₁ - lam₂| * ∫ s, s ∂μ₂) := by
  let _ : IsProbabilityMeasure μ₁ := (hX₁_law 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure μ₂ := (hX₂_law 0).isProbabilityMeasure_iff.mp inferInstance
  have hb₁ : (fun u ↦ deficitTail P₁ u y c N₁ X₁) = stepDeficitTail lam₁ μ₁ c y :=
    funext fun u ↦ deficitTail_eq_stepDeficitTail u y c hlam₁ hT₁_meas h0₁ hΔ₁_indep hΔ₁_law hN₁
      hX₁_meas hX₁_indep hX₁_law h_indep₁ hc.le
  have hb₂ : (fun u ↦ deficitTail P₂ u y c N₂ X₂) = stepDeficitTail lam₂ μ₂ c y :=
    funext fun u ↦ deficitTail_eq_stepDeficitTail u y c hlam₂ hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂
      hX₂_meas hX₂_indep hX₂_law h_indep₂ hc.le
  rw [hb₁, hb₂]
  set ψ₁ := stepDeficitTail lam₁ μ₁ c y
  set ψ₂ := stepDeficitTail lam₂ μ₂ c y
  have h_supp₁_io : μ₁ (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self h_supp₁
  have h_supp₂_io : μ₂ (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self h_supp₂
  have hm₁ : Measurable ψ₁ := measurable_stepDeficitTail hlam₁ μ₁ c y
  have hm₂ : Measurable ψ₂ := measurable_stepDeficitTail hlam₂ μ₂ c y
  have hb₁_b : ∀ u ≥ 0, 0 ≤ ψ₁ u ∧ ψ₁ u ≤ 1 := fun u _ ↦ stepDeficitTail_bounds hlam₁ μ₁ c y u
  have hb₂_b : ∀ u ≥ 0, 0 ≤ ψ₂ u ∧ ψ₂ u ≤ 1 := fun u _ ↦ stepDeficitTail_bounds hlam₂ μ₂ c y u
  have hfp₁ : ∀ u ≥ 0, ψ₁ u = deficitRenewalOp lam₁ c y μ₁ ψ₁ u := fun u hu ↦ by
    rw [deficitRenewalOp_apply, add_comm y u, add_comm (∫ _ in Set.Ioi _, _)]
    exact stepDeficitTail_eq_renewal h_supp₁ h_int₁ hlam₁ hc h_net₁ hu hy
  have hfp₂ : ∀ u ≥ 0, ψ₂ u = deficitRenewalOp lam₂ c y μ₂ ψ₂ u := fun u hu ↦ by
    rw [deficitRenewalOp_apply, add_comm y u, add_comm (∫ _ in Set.Ioi _, _)]
    exact stepDeficitTail_eq_renewal h_supp₂ h_int₂ hlam₂ hc h_net₂ hu hy
  have hTψ₂_b : ∀ u ≥ 0, 0 ≤ deficitRenewalOp lam₁ c y μ₁ ψ₂ u ∧
      deficitRenewalOp lam₁ c y μ₁ ψ₂ u ≤ 1 := fun u hu ↦
    deficitRenewalOp_mapsTo_unitInterval h_supp₁_io h_int₁ hlam₁.le hc h_net₁.le hy hm₂ hb₂_b hu
  have h_eq_op : supDist ψ₁ ψ₂ =
      supDist (deficitRenewalOp lam₁ c y μ₁ ψ₁) (deficitRenewalOp lam₂ c y μ₂ ψ₂) := by
    rw [supDist_apply, supDist_apply]
    congr 1; ext z; simp only [mem_image, mem_Ici]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by rw [← hfp₁ u hu, ← hfp₂ u hu, h]⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by rw [hfp₁ u hu, hfp₂ u hu, h]⟩⟩
  have h_tri : supDist ψ₁ ψ₂ ≤
      supDist (deficitRenewalOp lam₁ c y μ₁ ψ₁) (deficitRenewalOp lam₁ c y μ₁ ψ₂) +
        supDist (deficitRenewalOp lam₁ c y μ₁ ψ₂) (deficitRenewalOp lam₂ c y μ₂ ψ₂) := by
    rw [h_eq_op]
    exact supDist_triangle
      (bddAbove_abs_sub_of_unitInterval (fun u hu ↦ hfp₁ u hu ▸ hb₁_b u hu) hTψ₂_b)
      (bddAbove_abs_sub_of_unitInterval hTψ₂_b (fun u hu ↦ hfp₂ u hu ▸ hb₂_b u hu))
  have h_contr := supDist_deficitRenewalOp_le (z := y) h_supp₁_io h_int₁ hlam₁.le hc hm₁ hm₂
    ⟨1, by rintro _ ⟨u, hu, rfl⟩; change |ψ₁ u| ≤ 1
           rw [abs_of_nonneg (hb₁_b u hu).1]; exact (hb₁_b u hu).2⟩
    ⟨1, by rintro _ ⟨u, hu, rfl⟩; change |ψ₂ u| ≤ 1
           rw [abs_of_nonneg (hb₂_b u hu).1]; exact (hb₂_b u hu).2⟩
  have h_op_diff_single :
      supDist (deficitRenewalOp lam₁ c y μ₁ ψ₂) (deficitRenewalOp lam₂ c y μ₂ ψ₂) ≤
        (lam₁ / c) * tailTruncDist y μ₁ μ₂ + (|lam₁ - lam₂| / c) * ∫ s, s ∂μ₂ := by
    have hm_tail : ∀ μ : Measure ℝ, Measurable fun s : ℝ ↦ μ.real (Set.Ioi s) := fun μ ↦
      (Antitone.measurable (f := fun s : ℝ ↦ μ (Set.Ioi s)) fun _ _ hab ↦
        measure_mono (Set.Ioi_subset_Ioi hab)).ennreal_toReal
    have ht₁ : ∀ a : ℝ, IntegrableOn (fun s ↦ μ₁.real (Set.Ioi s)) (Set.Ioi a) :=
      fun a ↦ integrableOn_Ioi_measureReal_Ioi h_int₁ a
    have ht₂ : ∀ a : ℝ, IntegrableOn (fun s ↦ μ₂.real (Set.Ioi s)) (Set.Ioi a) :=
      fun a ↦ integrableOn_Ioi_measureReal_Ioi h_int₂ a
    refine supDist_le_of_forall fun u hu ↦ ?_
    have h_conv_int : ∀ (μ : Measure ℝ), [IsFiniteMeasure μ] →
        (∀ a : ℝ, IntegrableOn (fun s ↦ μ.real (Set.Ioi s)) (Set.Ioi a)) →
        IntegrableOn (fun t ↦ ψ₂ (u - t) * μ.real (Set.Ioi t)) (Set.Ioc 0 u) :=
      fun μ _ ht ↦
        ((ht 0).mono_set Set.Ioc_subset_Ioi_self).mono'
          (((hm₂.comp (measurable_const.sub measurable_id)).mul (hm_tail μ)).aestronglyMeasurable)
          (ae_restrict_mem measurableSet_Ioc |>.mono fun t ht_mem ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hb₂_b (u - t) (sub_nonneg.mpr ht_mem.2)).1
              measureReal_nonneg)]
            exact mul_le_of_le_one_left measureReal_nonneg
              (hb₂_b (u - t) (sub_nonneg.mpr ht_mem.2)).2)
    have hc₁ := h_conv_int μ₁ ht₁
    have hc₂ := h_conv_int μ₂ ht₂
    set I₁ := (∫ t in Set.Ioi (y + u), μ₁.real (Set.Ioi t)) +
      ∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₁.real (Set.Ioi t)
    set I₂ := (∫ t in Set.Ioi (y + u), μ₂.real (Set.Ioi t)) +
      ∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₂.real (Set.Ioi t)
    have h_split : deficitRenewalOp lam₁ c y μ₁ ψ₂ u - deficitRenewalOp lam₂ c y μ₂ ψ₂ u =
        (lam₁ / c) * (I₁ - I₂) + ((lam₁ - lam₂) / c) * I₂ := by
      rw [deficitRenewalOp_apply, deficitRenewalOp_apply]; ring
    have h_I₁_sub_I₂ : |I₁ - I₂| ≤ tailTruncDist y μ₁ μ₂ := by
      have hd_int : ∀ a : ℝ, IntegrableOn (fun t ↦ |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)|)
          (Set.Ioi a) := fun a ↦ ((ht₁ a).sub (ht₂ a)).norm
      have h_d1 : |(∫ t in Set.Ioi (y + u), μ₁.real (Set.Ioi t)) -
          ∫ t in Set.Ioi (y + u), μ₂.real (Set.Ioi t)| ≤
          ∫ t in Set.Ioi (y + u), |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)| := by
        rw [← integral_sub (ht₁ (y + u)) (ht₂ (y + u))]
        exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
          (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ Real.norm_eq_abs _)
      have h_conv_diff_eq : (∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₁.real (Set.Ioi t)) -
          (∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₂.real (Set.Ioi t)) =
          ∫ t in Set.Ioc y u, ψ₂ (u - t) * (μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)) := by
        rw [← integral_sub hc₁ hc₂]
        simp_rw [← mul_sub]
        have hf_int : IntegrableOn
            (fun t ↦ ψ₂ (u - t) * (μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t))) (Set.Ioc 0 u) :=
          (hc₁.sub hc₂).congr_fun (fun t _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioc
        rcases le_or_gt u y with huy | huy
        · rw [Set.Ioc_eq_empty (not_lt.mpr huy), setIntegral_empty]
          have h_ae_zero : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 u),
              ψ₂ (u - t) * (μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)) = 0 := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset
              (Set.Ioc_subset_Ioc_right huy) h_agree] with t ht_eq
            rw [ht_eq, sub_self, mul_zero]
          exact integral_eq_zero_of_ae h_ae_zero
        · rw [← Set.Ioc_union_Ioc_eq_Ioc hy huy.le,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hf_int.mono_set (Set.Ioc_subset_Ioc_right huy.le))
              (hf_int.mono_set (Set.Ioc_subset_Ioc_left hy))]
          have h_ae_zero : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 y),
              ψ₂ (u - t) * (μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)) = 0 := by
            filter_upwards [h_agree] with t ht_eq
            rw [ht_eq, sub_self, mul_zero]
          rw [integral_eq_zero_of_ae h_ae_zero, zero_add]
      have h_d2 : |(∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₁.real (Set.Ioi t)) -
          ∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₂.real (Set.Ioi t)| ≤
          ∫ t in Set.Ioc y u, |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)| := by
        rw [h_conv_diff_eq]
        rcases le_or_gt u y with huy | huy
        · simp [Set.Ioc_eq_empty (not_lt.mpr huy)]
        · have hf_yu : IntegrableOn
              (fun t ↦ |ψ₂ (u - t) * (μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t))|)
              (Set.Ioc y u) :=
            (((hc₁.sub hc₂).congr_fun (fun t _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioc).mono_set
              (Set.Ioc_subset_Ioc_left hy)).norm
          exact ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
            (setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ Real.norm_eq_abs _)).trans
            (setIntegral_mono_on hf_yu ((hd_int y).mono_set Set.Ioc_subset_Ioi_self)
              measurableSet_Ioc fun t ht_mem ↦ by
                rw [abs_mul, abs_of_nonneg (hb₂_b (u - t) (sub_nonneg.mpr ht_mem.2)).1]
                exact mul_le_of_le_one_left (abs_nonneg _)
                  (hb₂_b (u - t) (sub_nonneg.mpr ht_mem.2)).2)
      have h_sum_disj : (∫ t in Set.Ioc y u, |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)|) +
          (∫ t in Set.Ioi (y + u), |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)|) ≤
          tailTruncDist y μ₁ μ₂ := by
        rw [tailTruncDist_apply]
        have h_disj : Disjoint (Set.Ioc y u) (Set.Ioi (y + u)) :=
          Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.out]
        rw [← setIntegral_union h_disj measurableSet_Ioi
          ((hd_int y).mono_set Set.Ioc_subset_Ioi_self)
          ((hd_int y).mono_set (Set.Ioi_subset_Ioi (by linarith)))]
        exact setIntegral_mono_set (hd_int y) (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun t ht_u ↦ by
            rcases ht_u with ht1 | ht2
            · exact ht1.1
            · exact lt_of_le_of_lt (by linarith) ht2)
      have h_tri_I : |I₁ - I₂| ≤
          |(∫ t in Set.Ioi (y + u), μ₁.real (Set.Ioi t)) -
            ∫ t in Set.Ioi (y + u), μ₂.real (Set.Ioi t)| +
          |(∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₁.real (Set.Ioi t)) -
            ∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₂.real (Set.Ioi t)| := by
        dsimp only [I₁, I₂]
        rw [show (∫ t in Set.Ioi (y + u), μ₁.real (Set.Ioi t)) +
              (∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₁.real (Set.Ioi t)) -
              ((∫ t in Set.Ioi (y + u), μ₂.real (Set.Ioi t)) +
                ∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₂.real (Set.Ioi t)) =
            ((∫ t in Set.Ioi (y + u), μ₁.real (Set.Ioi t)) -
              ∫ t in Set.Ioi (y + u), μ₂.real (Set.Ioi t)) +
            ((∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₁.real (Set.Ioi t)) -
              ∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₂.real (Set.Ioi t)) by ring]
        exact abs_add_le _ _
      linarith
    have h_I₂_nn : 0 ≤ I₂ :=
      add_nonneg (integral_nonneg fun _ ↦ measureReal_nonneg)
        (setIntegral_nonneg measurableSet_Ioc fun t ht_mem ↦
          mul_nonneg (hb₂_b (u - t) (sub_nonneg.mpr ht_mem.2)).1 measureReal_nonneg)
    have h_I₂_le : I₂ ≤ ∫ s, s ∂μ₂ := by
      have h1 : (∫ t in Set.Ioi (y + u), μ₂.real (Set.Ioi t)) ≤
          ∫ t in Set.Ioi u, μ₂.real (Set.Ioi t) :=
        setIntegral_mono_set (ht₂ u) (ae_of_all _ fun _ ↦ measureReal_nonneg)
          (Eventually.of_forall fun _ (ht_mem : y + u < _) ↦ show u < _ by linarith)
      have h2 : (∫ t in Set.Ioc 0 u, ψ₂ (u - t) * μ₂.real (Set.Ioi t)) ≤
          ∫ t in Set.Ioc 0 u, μ₂.real (Set.Ioi t) :=
        setIntegral_mono_on hc₂ ((ht₂ 0).mono_set Set.Ioc_subset_Ioi_self)
          measurableSet_Ioc fun t ht_mem ↦
            mul_le_of_le_one_left measureReal_nonneg (hb₂_b (u - t) (sub_nonneg.mpr ht_mem.2)).2
      have h3 : (∫ t in Set.Ioc 0 u, μ₂.real (Set.Ioi t)) +
          (∫ t in Set.Ioi u, μ₂.real (Set.Ioi t)) = ∫ s, s ∂μ₂ := by
        rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          ((ht₂ 0).mono_set Set.Ioc_subset_Ioi_self)
          ((ht₂ 0).mono_set (Set.Ioi_subset_Ioi hu)),
          Set.Ioc_union_Ioi_eq_Ioi hu, integral_Ioi_zero_measureReal_Ioi h_supp₂_io h_int₂]
      linarith
    rw [h_split]
    calc |(lam₁ / c) * (I₁ - I₂) + ((lam₁ - lam₂) / c) * I₂|
        ≤ |(lam₁ / c) * (I₁ - I₂)| + |((lam₁ - lam₂) / c) * I₂| := abs_add_le _ _
      _ = (lam₁ / c) * |I₁ - I₂| + (|lam₁ - lam₂| / c) * I₂ := by
          rw [abs_mul, abs_of_nonneg (div_nonneg hlam₁.le hc.le), abs_mul, abs_div,
            abs_of_pos hc, abs_of_nonneg h_I₂_nn]
      _ ≤ (lam₁ / c) * tailTruncDist y μ₁ μ₂ + (|lam₁ - lam₂| / c) * ∫ s, s ∂μ₂ :=
          add_le_add (mul_le_mul_of_nonneg_left h_I₁_sub_I₂ (div_nonneg hlam₁.le hc.le))
            (mul_le_mul_of_nonneg_left h_I₂_le (div_nonneg (abs_nonneg _) hc.le))
  have h_denom_pos : 0 < c - lam₁ * ∫ s, s ∂μ₁ := by
    have h_lt : (lam₁ * ∫ s, s ∂μ₁) / c < 1 := by rwa [← claimLoadRatio_apply]
    linarith [(div_lt_one hc).mp h_lt]
  have h_one_sub : (1 - claimLoadRatio lam₁ μ₁ c) * supDist ψ₁ ψ₂ ≤
      (lam₁ / c) * tailTruncDist y μ₁ μ₂ + (|lam₁ - lam₂| / c) * ∫ s, s ∂μ₂ := by
    linarith
  have h_mul_c := mul_le_mul_of_nonneg_left h_one_sub hc.le
  have h_lhs_c : c * ((1 - claimLoadRatio lam₁ μ₁ c) * supDist ψ₁ ψ₂) =
      (c - lam₁ * ∫ s, s ∂μ₁) * supDist ψ₁ ψ₂ := by
    rw [claimLoadRatio_apply]; field_simp [hc.ne']
  have h_rhs_c : c * ((lam₁ / c) * tailTruncDist y μ₁ μ₂ + (|lam₁ - lam₂| / c) * ∫ s, s ∂μ₂) =
      lam₁ * tailTruncDist y μ₁ μ₂ + |lam₁ - lam₂| * ∫ s, s ∂μ₂ := by
    field_simp [hc.ne']
  rw [h_lhs_c, h_rhs_c] at h_mul_c
  rw [one_div_mul_eq_div, le_div_iff₀' h_denom_pos]
  exact h_mul_c

/-- Unconditional specialization of `supDist_deficitTail_le_of_ae_eq_Ioc` at `y = 0`, recovering
the classic Gordienko–Vázquez-Ortega uniform ruin-probability bound
`\sup_{u ≥ 0} |\psi(u) - \widetilde{\psi}(u)| ≤ \frac{1}{c - \lambda \mu} (\lambda \mathcal{Q}_0
+ |\lambda - \widetilde{\lambda}| \widetilde{\mu})`. -/
theorem supDist_strictRuinProb_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {N₁ : ℝ → Ω₁ → ℕ} {T₁ : ℕ → Ω₁ → ℝ} {X₁ : ℕ → Ω₁ → ℝ}
    {N₂ : ℝ → Ω₂ → ℕ} {T₂ : ℕ → Ω₂ → ℝ} {X₂ : ℕ → Ω₂ → ℝ}
    {lam₁ lam₂ c : ℝ} {μ₁ μ₂ : Measure ℝ}
    (hlam₁ : 0 < lam₁) (hT₁_meas : ∀ k, Measurable (T₁ k)) (h0₁ : ∀ ω, T₁ 0 ω = 0)
    (hΔ₁_indep : iIndepFun (fun k ω ↦ T₁ (k + 1) ω - T₁ k ω) P₁)
    (hΔ₁_law : ∀ k, HasLaw (fun ω ↦ T₁ (k + 1) ω - T₁ k ω) (expMeasure lam₁) P₁)
    (hN₁ : ∀ t ω, N₁ t ω = sSup {k : ℕ | T₁ k ω ≤ t})
    (hX₁_meas : ∀ i, Measurable (X₁ i)) (hX₁_indep : iIndepFun X₁ P₁)
    (hX₁_law : ∀ i, HasLaw (X₁ i) μ₁ P₁)
    (h_indep₁ : IndepFun (fun ω k ↦ T₁ (k + 1) ω - T₁ k ω) (fun ω i ↦ X₁ i ω) P₁)
    (hlam₂ : 0 < lam₂) (hT₂_meas : ∀ k, Measurable (T₂ k)) (h0₂ : ∀ ω, T₂ 0 ω = 0)
    (hΔ₂_indep : iIndepFun (fun k ω ↦ T₂ (k + 1) ω - T₂ k ω) P₂)
    (hΔ₂_law : ∀ k, HasLaw (fun ω ↦ T₂ (k + 1) ω - T₂ k ω) (expMeasure lam₂) P₂)
    (hN₂ : ∀ t ω, N₂ t ω = sSup {k : ℕ | T₂ k ω ≤ t})
    (hX₂_meas : ∀ i, Measurable (X₂ i)) (hX₂_indep : iIndepFun X₂ P₂)
    (hX₂_law : ∀ i, HasLaw (X₂ i) μ₂ P₂)
    (h_indep₂ : IndepFun (fun ω k ↦ T₂ (k + 1) ω - T₂ k ω) (fun ω i ↦ X₂ i ω) P₂)
    (h_supp₁ : μ₁ (Set.Iic 0) = 0) (h_supp₂ : μ₂ (Set.Iic 0) = 0)
    (h_int₁ : Integrable (fun s : ℝ ↦ |s|) μ₁) (h_int₂ : Integrable (fun s : ℝ ↦ |s|) μ₂)
    (hc : 0 < c) (h_net₁ : claimLoadRatio lam₁ μ₁ c < 1)
    (h_net₂ : claimLoadRatio lam₂ μ₂ c < 1) :
    supDist (fun u ↦ strictRuinProb P₁ u c N₁ X₁) (fun u ↦ strictRuinProb P₂ u c N₂ X₂) ≤
      (1 / (c - lam₁ * ∫ s, s ∂μ₁)) *
        (lam₁ * tailTruncDist 0 μ₁ μ₂ + |lam₁ - lam₂| * ∫ s, s ∂μ₂) := by
  have h0 := supDist_deficitTail_le_of_ae_eq_Ioc (y := 0) hlam₁ hT₁_meas h0₁ hΔ₁_indep hΔ₁_law
    hN₁ hX₁_meas hX₁_indep hX₁_law h_indep₁ hlam₂ hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂ hX₂_meas
    hX₂_indep hX₂_law h_indep₂ h_supp₁ h_supp₂ h_int₁ h_int₂ hc h_net₁ h_net₂ le_rfl (by simp)
  have heq₁ : (fun u ↦ strictRuinProb P₁ u c N₁ X₁) = fun u ↦ deficitTail P₁ u 0 c N₁ X₁ :=
    funext fun u ↦
      (deficitTail_zero u c hlam₁ hT₁_meas h0₁ hΔ₁_indep hΔ₁_law hN₁ hX₁_meas hc.le).symm
  have heq₂ : (fun u ↦ strictRuinProb P₂ u c N₂ X₂) = fun u ↦ deficitTail P₂ u 0 c N₂ X₂ :=
    funext fun u ↦
      (deficitTail_zero u c hlam₂ hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂ hX₂_meas hc.le).symm
  rwa [heq₁, heq₂]


end Papers.arxiv_2511_12218
