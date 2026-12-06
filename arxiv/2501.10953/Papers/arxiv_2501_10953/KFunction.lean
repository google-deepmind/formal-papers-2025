/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, Aaron B. Wagner, "Channel
   Coding for Gaussian Channels With Mean and Variance Constraints", arXiv:2501.10953v2,
   https://arxiv.org/abs/2501.10953v2, DOI: https://doi.org/10.1109/tit.2025.3614670. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.InformationTheory.ChannelCoding.Gaussian
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Convex.Caratheodory

/-!
# The $\mathcal{K}$ Function for Second-Order Coding Rate Analysis

Lean 4 formalization under standard Lean axioms of the function $\mathcal{K}(r, V)$ and all of
its structural properties from Section II and Appendix B of
`main.tex` (`arXiv:2501.10953`).

## Main declarations

* `Papers.«arxiv-2501.10953».KFun`: the infimum of $\mathbb{E}[\Phi(\Pi)]$ over
  square-integrable probability laws on $\mathbb{R}$ with mean $r$ and variance at most $V$.
* `Papers.«arxiv-2501.10953».KFun_def`, `Papers.«arxiv-2501.10953».KFun_eq_cdf_at_zero`,
  `Papers.«arxiv-2501.10953».KFun_le_cdf`, `Papers.«arxiv-2501.10953».KFun_pos`,
  `Papers.«arxiv-2501.10953».KFun_lt_one`, `Papers.«arxiv-2501.10953».KFun_mem_Ioo`,
  `Papers.«arxiv-2501.10953».KFun_anti_right`, `Papers.«arxiv-2501.10953».KFun_mono_left`:
  basic bounds and monotonicity properties of `KFun`.
* `Papers.«arxiv-2501.10953».threePointMeasure`: finite discrete probability measures supported on
  up to three real points, with `IsProbabilityMeasure`, `MemLp`, expectation, and variance
  formulas.
* `Papers.«arxiv-2501.10953».exists_threePoint_minimizer_KFun`: attainment of `KFun r V` by a
  three-point probability distribution (Property 1).
* `Papers.«arxiv-2501.10953».continuousOn_KFun`: joint continuity of `KFun` on `ℝ × Set.Ici 0`
  (Property 2).
* `Papers.«arxiv-2501.10953».strictMono_KFun_left`: strict monotonicity in `r` for `0 ≤ V`
  (Property 3).
* `Papers.«arxiv-2501.10953».strictAnti_KFun_right`: strict antitonicity in `V` on `Set.Ici 0`
  (Property 4).
* `Papers.«arxiv-2501.10953».existsUnique_KFun_eq`: unique inversion in `r` for `ε ∈ Set.Ioo 0 1`
  (Property 5).
* `Papers.«arxiv-2501.10953».KFun_lt_stdGaussianCdf` and
  `Papers.«arxiv-2501.10953».two_le_card_support_of_minimizer_KFun`: strict improvement over
  `Φ(r)` and two-point minimum support cardinality when `0 < V` (Property 6).
* `Papers.«arxiv-2501.10953».exists_two_or_three_point_minimizer_KFun`: attainment with exact
  variance `V` and support size in `{2, 3}` when `0 < V`.
* `Papers.«arxiv-2501.10953».KFun_eq_sInf_ge_mean`: relaxed-mean characterization for converse
  proofs.

## Source correspondence

* Definition 4 (`\label{Kfuncdef}`): `Papers.«arxiv-2501.10953».KFun`.
* Lemma 3 (`\label{Kfuncproperties}`, Properties 1–6) and Appendix B (`\label{prop4proof}`):
  `Papers.«arxiv-2501.10953».exists_threePoint_minimizer_KFun`,
  `Papers.«arxiv-2501.10953».continuousOn_KFun`,
  `Papers.«arxiv-2501.10953».strictMono_KFun_left`,
  `Papers.«arxiv-2501.10953».strictAnti_KFun_right`,
  `Papers.«arxiv-2501.10953».existsUnique_KFun_eq`,
  `Papers.«arxiv-2501.10953».KFun_lt_stdGaussianCdf`, and
  `Papers.«arxiv-2501.10953».two_le_card_support_of_minimizer_KFun`.
* Corollary 2 (`(vc2)`): `Papers.«arxiv-2501.10953».exists_two_or_three_point_minimizer_KFun`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_10953

open InformationTheory

private lemma hasDerivAt_stdGaussianCdf (x : ℝ) :
    HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

private lemma continuous_stdGaussianCdf : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_stdGaussianCdf x).continuousAt

private lemma integrable_stdGaussianCdf (P : Measure ℝ) [IsFiniteMeasure P] :
    Integrable (fun x ↦ cdf (gaussianReal 0 1) x) P :=
  Integrable.of_bound continuous_stdGaussianCdf.aestronglyMeasurable 1 <|
    ae_of_all P fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _

private lemma stdGaussianCdf_sub_le (x y : ℝ) (hxy : x ≤ y) :
    cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x ≤ (√(2 * Real.pi))⁻¹ * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1)
    hlt continuous_stdGaussianCdf.continuousOn fun z _ ↦ hasDerivAt_stdGaussianCdf z
  have hpdf : gaussianPDFReal 0 1 c ≤ (√(2 * Real.pi))⁻¹ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (hc ▸ hpdf)

/-! ### Definition 4 (`\label{Kfuncdef}`) and basic properties -/

/-- The $\mathcal{K}$ function: the infimum of $\mathbb{E}[\Phi(\Pi)]$ over square-integrable
probability measures on $\mathbb{R}$ with mean `r` and variance at most `V`, where $\Phi$ is the
standard Gaussian cumulative distribution function `cdf (gaussianReal 0 1)`.
For `V < 0` the feasible set is empty and `sInf` takes the default value `0`. -/
def KFun (r V : ℝ) : ℝ :=
  sInf { ∫ x, cdf (gaussianReal 0 1) x ∂P |
    (P : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : MemLp id 2 P)
    (_ : ∫ x, x ∂P = r) (_ : Var[id; P] ≤ V) }

/-- Definitional expansion of `KFun`. -/
theorem KFun_def (r V : ℝ) :
    KFun r V = sInf { ∫ x, cdf (gaussianReal 0 1) x ∂P |
      (P : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : MemLp id 2 P)
      (_ : ∫ x, x ∂P = r) (_ : Var[id; P] ≤ V) } :=
  rfl

private lemma bddBelow_KFun_set (r V : ℝ) :
    BddBelow { ∫ x, cdf (gaussianReal 0 1) x ∂P |
      (P : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : MemLp id 2 P)
      (_ : ∫ x, x ∂P = r) (_ : Var[id; P] ≤ V) } :=
  ⟨0, by rintro _ ⟨P, _, _, _, _, rfl⟩; exact integral_nonneg fun x ↦ cdf_nonneg _ x⟩

/-- Any feasible probability measure bounds `KFun r V` from above. -/
theorem KFun_le_integral {P : Measure ℝ} [IsProbabilityMeasure P] (hLp : MemLp id 2 P)
    {r V : ℝ} (hmean : ∫ x, x ∂P = r) (hvar : Var[id; P] ≤ V) :
    KFun r V ≤ ∫ x, cdf (gaussianReal 0 1) x ∂P :=
  csInf_le (bddBelow_KFun_set r V) ⟨P, ‹_›, hLp, hmean, hvar, rfl⟩

/-- To bound `KFun r V` from below for `0 ≤ V`, it suffices to bound every feasible probability
measure from below. -/
theorem le_KFun {r V c : ℝ} (hV : 0 ≤ V)
    (hc : ∀ P : Measure ℝ, IsProbabilityMeasure P → MemLp id 2 P →
      ∫ x, x ∂P = r → Var[id; P] ≤ V → c ≤ ∫ x, cdf (gaussianReal 0 1) x ∂P) :
    c ≤ KFun r V := by
  refine le_csInf ⟨cdf (gaussianReal 0 1) r, Measure.dirac r, inferInstance,
    memLp_dirac (by simp), by simp, by simpa using hV, by simp⟩ ?_
  rintro _ ⟨P, hP, hLp, hmean, hvar, rfl⟩
  exact hc P hP hLp hmean hvar

/-- For `0 ≤ V`, `KFun r V` is bounded above by the standard Gaussian cdf at `r`. -/
theorem KFun_le_cdf (r : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    KFun r V ≤ cdf (gaussianReal 0 1) r := by
  have hle := KFun_le_integral (P := Measure.dirac r) (memLp_dirac (by simp))
    (r := r) (by simp) (by simpa using hV)
  simpa using hle

/-- At zero variance, `KFun r 0` equals the standard Gaussian cdf at `r`. -/
@[simp]
theorem KFun_eq_cdf_at_zero (r : ℝ) : KFun r 0 = cdf (gaussianReal 0 1) r := by
  refine le_antisymm (KFun_le_cdf r le_rfl) (le_KFun le_rfl fun P hP hLp hmean hvar ↦ ?_)
  have hae : ∀ᵐ x ∂P, x = r := by
    filter_upwards [ae_eq_integral_of_variance_eq_zero hLp
      (le_antisymm hvar (variance_nonneg id P))] with x hx
    simpa [hmean] using hx
  have hint : ∫ x, cdf (gaussianReal 0 1) x ∂P = ∫ _ : ℝ, cdf (gaussianReal 0 1) r ∂P :=
    integral_congr_ae (hae.mono fun x hx ↦ by rw [hx])
  simpa using hint.ge

private lemma lower_bound_of_chebyshev {P : Measure ℝ} [IsProbabilityMeasure P]
    (hLp : MemLp id 2 P) {r V δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmean : ∫ x, x ∂P = r) (hvar : Var[id; P] ≤ V) :
    (1 - δ) * cdf (gaussianReal 0 1) (r - √((V + 1) / δ)) ≤
      ∫ x, cdf (gaussianReal 0 1) x ∂P := by
  have hV0 : 0 ≤ V := (variance_nonneg id P).trans hvar
  set c : ℝ := √((V + 1) / δ)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos (by linarith) hδ0)
  have hcheb : P {x | c ≤ |x - r|} ≤ ENNReal.ofReal δ := by
    have h1 := meas_ge_le_variance_div_sq hLp hc
    simp only [id_eq, hmean] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.sq_sqrt (div_nonneg (by linarith) hδ0.le), div_div_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  let S : Set ℝ := {x | |x - r| < c}
  have hSm : MeasurableSet S :=
    (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hmass : 1 - δ ≤ P.real S := by
    have huniv : P.real S + P.real Sᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hSm.compl, union_compl_self,
        measureReal_def, measure_univ, ENNReal.toReal_one]
    have hcomp : P.real Sᶜ ≤ δ := by
      rw [show Sᶜ = {x | c ≤ |x - r|} from by ext x; simp [S], measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal hδ0.le hcheb
    linarith
  calc (1 - δ) * cdf (gaussianReal 0 1) (r - c)
      ≤ P.real S * cdf (gaussianReal 0 1) (r - c) :=
        mul_le_mul_of_nonneg_right hmass (cdf_nonneg _ _)
    _ = ∫ _ in S, cdf (gaussianReal 0 1) (r - c) ∂P := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in S, cdf (gaussianReal 0 1) x ∂P :=
        setIntegral_mono_on (integrable_const _) (integrable_stdGaussianCdf P).integrableOn hSm
          fun x hx ↦ monotone_cdf _ (by
            have hx' : |x - r| < c := hx
            linarith [(abs_lt.mp hx').1])
    _ ≤ ∫ x, cdf (gaussianReal 0 1) x ∂P :=
        setIntegral_le_integral (integrable_stdGaussianCdf P) (ae_of_all P fun x ↦ cdf_nonneg _ x)

/-- For `0 ≤ V`, `KFun r V` is strictly positive. -/
theorem KFun_pos (r : ℝ) {V : ℝ} (hV : 0 ≤ V) : 0 < KFun r V := by
  have hlb : (1 - 1 / 2) * cdf (gaussianReal 0 1) (r - √((V + 1) / (1 / 2))) ≤ KFun r V :=
    le_KFun hV fun _ _ hLp hm hv ↦
      lower_bound_of_chebyshev hLp (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hm hv
  have hcdf := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (r - √((V + 1) / (1 / 2)))
  linarith

/-- For `0 ≤ V`, `KFun r V` is strictly less than `1`. -/
theorem KFun_lt_one (r : ℝ) {V : ℝ} (hV : 0 ≤ V) : KFun r V < 1 :=
  (KFun_le_cdf r hV).trans_lt (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero r)

/-- For `0 ≤ V`, `KFun r V` takes values in the open unit interval `(0, 1)`. -/
theorem KFun_mem_Ioo (r : ℝ) {V : ℝ} (hV : 0 ≤ V) : KFun r V ∈ Ioo (0 : ℝ) 1 :=
  ⟨KFun_pos r hV, KFun_lt_one r hV⟩

/-- For fixed `r`, `KFun r` is antitone in `V` on `[0, ∞)`. -/
theorem KFun_anti_right (r : ℝ) : AntitoneOn (KFun r) (Ici 0) :=
  fun _ hV₁ _ _ hle ↦ le_KFun hV₁ fun _ _ hLp hm hv ↦ KFun_le_integral hLp hm (hv.trans hle)

/-- For fixed `0 ≤ V`, `KFun · V` is monotone in `r`. -/
theorem KFun_mono_left {V : ℝ} (hV : 0 ≤ V) : Monotone (fun r ↦ KFun r V) := by
  intro r₁ r₂ hle
  refine le_KFun hV fun P _ hLp hmean hvar ↦ ?_
  set d : ℝ := r₂ - r₁
  let Q : Measure ℝ := P.map (fun x ↦ x - d)
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hQ_Lp : MemLp id 2 Q := by
    rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
    exact (hLp.sub (memLp_const d) : MemLp (fun x ↦ x - d) 2 P)
  have hQ_mean : ∫ x, x ∂Q = r₁ := by
    rw [integral_map (by fun_prop) (by fun_prop),
      integral_sub (show Integrable (fun x : ℝ ↦ x) P from hLp.integrable one_le_two)
        (integrable_const d),
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    change ∫ x, x ∂P - d = r₁
    rw [hmean]; simp [d]
  have hQ_var : Var[id; Q] ≤ V := by
    rw [variance_id_map (by fun_prop)]
    simpa only [id_eq] using (variance_sub_const (X := id) hLp.aestronglyMeasurable d).symm ▸ hvar
  have hQ_le : ∫ x, cdf (gaussianReal 0 1) x ∂Q ≤ ∫ x, cdf (gaussianReal 0 1) x ∂P := by
    rw [integral_map (by fun_prop) continuous_stdGaussianCdf.aestronglyMeasurable]
    exact integral_mono_of_nonneg (ae_of_all P fun x ↦ cdf_nonneg _ _)
      (integrable_stdGaussianCdf P)
      (ae_of_all P fun x ↦ monotone_cdf _ (by linarith [sub_nonneg.mpr hle]))
  exact (KFun_le_integral hQ_Lp hQ_mean hQ_var).trans hQ_le

/-- Converse helper: relaxing `E[Π] = r` to `r ≤ E[Π]` does not change the infimum `KFun r V`. -/
theorem KFun_eq_sInf_ge_mean (r : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    KFun r V = sInf { ∫ x, cdf (gaussianReal 0 1) x ∂P |
      (P : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : MemLp id 2 P)
      (_ : r ≤ ∫ x, x ∂P) (_ : Var[id; P] ≤ V) } := by
  have hne : { ∫ x, cdf (gaussianReal 0 1) x ∂P |
      (P : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : MemLp id 2 P)
      (_ : r ≤ ∫ x, x ∂P) (_ : Var[id; P] ≤ V) }.Nonempty :=
    ⟨cdf (gaussianReal 0 1) r, Measure.dirac r, inferInstance, memLp_dirac (by simp),
      by simp, by simpa using hV, by simp⟩
  have hbdd : BddBelow { ∫ x, cdf (gaussianReal 0 1) x ∂P |
      (P : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : MemLp id 2 P)
      (_ : r ≤ ∫ x, x ∂P) (_ : Var[id; P] ≤ V) } :=
    ⟨0, by rintro _ ⟨P, _, _, _, _, rfl⟩; exact integral_nonneg fun x ↦ cdf_nonneg _ x⟩
  refine le_antisymm (le_csInf hne ?_) (csInf_le_csInf hbdd ?_ ?_)
  · rintro _ ⟨P, hP, hLp, hmean, hvar, rfl⟩
    exact (KFun_mono_left hV hmean).trans (KFun_le_integral hLp rfl hvar)
  · refine ⟨cdf (gaussianReal 0 1) r, Measure.dirac r, inferInstance, memLp_dirac (by simp),
      by simp, by simpa using hV, by simp⟩
  · rintro _ ⟨P, hP, hLp, hmean, hvar, rfl⟩
    exact ⟨P, hP, hLp, hmean.ge, hvar, rfl⟩

/-! ### Three-point measure API -/

private lemma isProbabilityMeasure_finSum_dirac {n : ℕ} {p : Fin n → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (π : Fin n → ℝ) :
    IsProbabilityMeasure (∑ i : Fin n, ENNReal.ofReal (p i) • Measure.dirac (π i)) := by
  refine ⟨?_⟩
  have hs (s : Finset (Fin n)) :
      (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (π i)) univ =
        ∑ i ∈ s, ENNReal.ofReal (p i) := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert hi, ih]
  rw [hs, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp₀ i), hp₁, ENNReal.ofReal_one]

private lemma memLp_id_finSum_dirac {n : ℕ} (p π : Fin n → ℝ) :
    MemLp id 2 (∑ i : Fin n, ENNReal.ofReal (p i) • Measure.dirac (π i)) := by
  classical
  have hs (s : Finset (Fin n)) :
      MemLp id 2 (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (π i)) := by
    induction s using Finset.induction with
    | empty => simp [MemLp]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih
  exact hs Finset.univ

private lemma integral_finSum_dirac {n : ℕ} {p : Fin n → ℝ} (hp₀ : ∀ i, 0 ≤ p i)
    (π : Fin n → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(∑ i : Fin n, ENNReal.ofReal (p i) • Measure.dirac (π i)) =
      ∑ i, p i * f (π i) := by
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hp₀ i)]
  · exact fun i _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Probability (or finite discrete) measure supported on at most three points `π 0, π 1, π 2`
with weights `p 0, p 1, p 2`. Negative weights are clamped to `0` by `ENNReal.ofReal`. -/
def threePointMeasure (p π : Fin 3 → ℝ) : Measure ℝ :=
  ∑ i : Fin 3, ENNReal.ofReal (p i) • Measure.dirac (π i)

/-- Definitional expansion of `threePointMeasure`. -/
theorem threePointMeasure_def (p π : Fin 3 → ℝ) :
    threePointMeasure p π = ∑ i : Fin 3, ENNReal.ofReal (p i) • Measure.dirac (π i) :=
  rfl

/-- `threePointMeasure p π` is always a finite measure. -/
theorem isFiniteMeasure_threePointMeasure (p π : Fin 3 → ℝ) :
    IsFiniteMeasure (threePointMeasure p π) := by
  refine ⟨?_⟩
  rw [threePointMeasure_def, Fin.sum_univ_three]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩

/-- If the weights `p` are nonnegative and sum to `1`, then `threePointMeasure p π` is a
probability measure. -/
theorem isProbabilityMeasure_threePointMeasure {p : Fin 3 → ℝ} (hp₀ : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) (π : Fin 3 → ℝ) : IsProbabilityMeasure (threePointMeasure p π) :=
  isProbabilityMeasure_finSum_dirac hp₀ hp₁ π

/-- The identity map is square-integrable under any `threePointMeasure p π`. -/
theorem memLp_id_threePointMeasure (p π : Fin 3 → ℝ) : MemLp id 2 (threePointMeasure p π) :=
  memLp_id_finSum_dirac p π

/-- Expectation of any real-valued function under `threePointMeasure p π` when `∀ i, 0 ≤ p i`. -/
theorem integral_threePointMeasure {p : Fin 3 → ℝ} (hp₀ : ∀ i, 0 ≤ p i)
    (π : Fin 3 → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(threePointMeasure p π) = ∑ i, p i * f (π i) :=
  integral_finSum_dirac hp₀ π f

/-- Variance of `id` under `threePointMeasure p π` when weights are nonnegative. -/
theorem variance_threePointMeasure {p : Fin 3 → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (π : Fin 3 → ℝ) :
    Var[id; threePointMeasure p π] = ∑ i, p i * (π i - ∑ j, p j * π j) ^ 2 := by
  rw [variance_eq_integral measurable_id.aemeasurable,
    integral_threePointMeasure hp₀ π id, integral_threePointMeasure hp₀ π]
  rfl

private lemma KFun_le_threePoint {r V : ℝ} {p π : Fin 3 → ℝ} (hp₀ : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) (hmean : ∑ i, p i * π i = r) (hvar : ∑ i, p i * (π i - r) ^ 2 ≤ V) :
    KFun r V ≤ ∑ i, p i * cdf (gaussianReal 0 1) (π i) := by
  have hprob : IsProbabilityMeasure (threePointMeasure p π) :=
    isProbabilityMeasure_threePointMeasure hp₀ hp₁ π
  have hLp : MemLp id 2 (threePointMeasure p π) := memLp_id_threePointMeasure p π
  have hm : ∫ x, x ∂(threePointMeasure p π) = r := by
    rw [integral_threePointMeasure hp₀ π (fun x ↦ x)]; exact hmean
  have hv : Var[id; threePointMeasure p π] ≤ V := by
    rw [variance_threePointMeasure hp₀ π, hmean]; exact hvar
  simpa [integral_threePointMeasure hp₀ π (cdf (gaussianReal 0 1))] using
    KFun_le_integral hLp hm hv

/-! ### Property 1: Attainment by a three-point distribution -/

private lemma exists_proper_subspace_support {S : Set (Fin 3 → ℝ)} {zStar : Fin 3 → ℝ}
    (hzStar_mem : zStar ∈ convexHull ℝ S)
    (hzStar_not_int : zStar ∉ interior (convexHull ℝ S)) :
    ∃ (D : Submodule ℝ (Fin 3 → ℝ)) (_ : D < ⊤) (S₀ : Set (Fin 3 → ℝ)),
      S₀ ⊆ S ∧ zStar ∈ convexHull ℝ S₀ ∧ ∀ s ∈ S₀, s - zStar ∈ D := by
  classical
  by_cases hInt : (interior (convexHull ℝ S)).Nonempty
  · obtain ⟨f, hf_ne, hf_max⟩ := geometric_hahn_banach_of_nonempty_interior_point
      (convex_convexHull ℝ S) hzStar_not_int hInt
    let D : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker f.toLinearMap
    have hD : D < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hf_ne <| by
      ext x; simpa [D] using (htop.symm ▸ Submodule.mem_top : x ∈ D)
    let S₀ : Set (Fin 3 → ℝ) := {s ∈ S | f s = f zStar}
    have hzStar_S₀ : zStar ∈ convexHull ℝ S₀ := by
      obtain ⟨ι, _, z, w, hzS, _, hw₀, hw₁, rfl⟩ :=
        eq_pos_convex_span_of_mem_convexHull hzStar_mem
      refine (convex_convexHull ℝ S₀).sum_mem (fun i _ ↦ (hw₀ i).le) hw₁ fun i _ ↦
        subset_convexHull ℝ S₀ ⟨hzS (mem_range_self i), ?_⟩
      have hsum_zero : ∑ j : ι, w j * (f (∑ k, w k • z k) - f (z j)) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul,
          map_sum, map_smul, smul_eq_mul, sub_self]
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hw₀ j).le
        (sub_nonneg.mpr (hf_max (z j) (subset_convexHull ℝ S (hzS (mem_range_self j)))))).mp
        hsum_zero i (Finset.mem_univ i)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left (hw₀ i).ne')).symm
    exact ⟨D, hD, S₀, fun _ h ↦ h.1, hzStar_S₀, fun _ hs ↦ by
      change f (_ - zStar) = 0; rw [map_sub, hs.2, sub_self]⟩
  · have hAff : affineSpan ℝ S ≠ ⊤ := by
      rw [← affineSpan_convexHull (𝕜 := ℝ) S]
      exact ((convex_convexHull ℝ S).interior_nonempty_iff_affineSpan_eq_top).not.mp hInt
    let D : Submodule ℝ (Fin 3 → ℝ) := (affineSpan ℝ S).direction
    have hD : D < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hAff <|
      AffineSubspace.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        have hmem : x -ᵥ zStar ∈ (affineSpan ℝ S).direction := by
          change x -ᵥ zStar ∈ D; rw [htop]; trivial
        simpa [vsub_eq_sub, vadd_eq_add] using
          AffineSubspace.vadd_mem_of_mem_direction hmem (convexHull_subset_affineSpan S hzStar_mem)⟩
    exact ⟨D, hD, S, Subset.rfl, hzStar_mem, fun _ hs ↦
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hs)
        (convexHull_subset_affineSpan S hzStar_mem)⟩

private lemma exists_threePoint_of_subspace_convexHull {S S₀ : Set (Fin 3 → ℝ)}
    {zStar : Fin 3 → ℝ} {D : Submodule ℝ (Fin 3 → ℝ)} (hD : D < ⊤) (hS₀_sub : S₀ ⊆ S)
    (hzStar_S₀ : zStar ∈ convexHull ℝ S₀) (hS₀_D : ∀ s ∈ S₀, s - zStar ∈ D) :
    ∃ (p : Fin 3 → ℝ) (z' : Fin 3 → (Fin 3 → ℝ)),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, z' i ∈ S) ∧ ∑ i, p i • z' i = zStar := by
  classical
  have hfinrank_D : Module.finrank ℝ D ≤ 2 := by
    have hlt : Module.finrank ℝ D < Module.finrank ℝ (Fin 3 → ℝ) := by
      simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt (s := D) (t := ⊤) hD
    have hE : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
    omega
  let φ : D →ᵃ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun y ↦ (y : Fin 3 → ℝ) + zStar
      linear := D.subtype
      map_vadd' := fun _ _ ↦ by simp only [vadd_eq_add, Submodule.coe_add, add_comm]; abel }
  let S_D : Set D := {y : D | φ y ∈ S₀}
  have himg : φ '' S_D = S₀ := Set.ext fun s ↦ ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hs ↦
    ⟨⟨s - zStar, hS₀_D s hs⟩, by simpa [S_D, φ] using hs, by simp [φ]⟩⟩
  have h0_mem : (0 : D) ∈ convexHull ℝ S_D := by
    obtain ⟨y, hy, hy0⟩ := show φ 0 ∈ φ '' convexHull ℝ S_D by
      rw [AffineMap.image_convexHull, himg]; simpa [φ] using hzStar_S₀
    have hy_eq : y = 0 := Subtype.ext (by simpa [φ] using hy0)
    exact hy_eq ▸ hy
  obtain ⟨ι, _, y, w, hyS, hy_indep, hw₀, hw₁, hyw⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_mem
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h; simp [not_nonempty_iff.mp h] at hw₁
  have hcard : Fintype.card ι ≤ Fintype.card (Fin 3) := by
    rw [Fintype.card_fin]
    exact hy_indep.card_le_finrank_succ.trans
      (Nat.add_le_add_right ((Submodule.finrank_le _).trans hfinrank_D) 1)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let p : Fin 3 → ℝ := Function.extend g w 0
  let z' : Fin 3 → (Fin 3 → ℝ) := Function.extend g (fun i ↦ φ (y i)) (fun _ ↦ φ (y i₀))
  refine ⟨p, z', fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj; dsimp only [p]; rw [g.injective.extend_apply]; exact (hw₀ i).le
    · dsimp only [p]; rw [Function.extend_apply' _ _ _ hj]; rfl
  · rw [← hw₁]
    exact (Fintype.sum_of_injective g g.injective w p
      (fun j hj ↦ Function.extend_apply' w (0 : Fin 3 → ℝ) j hj)
      fun i ↦ (g.injective.extend_apply w 0 i).symm).symm
  · by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj; dsimp only [z']; rw [g.injective.extend_apply]
      exact hS₀_sub (hyS (mem_range_self i))
    · dsimp only [z']; rw [Function.extend_apply' _ _ _ hj]
      exact hS₀_sub (hyS (mem_range_self i₀))
  · have h1 : ∑ j, p j • z' j = ∑ i, w i • φ (y i) :=
      (Fintype.sum_of_injective g g.injective (fun i ↦ w i • φ (y i)) (fun j ↦ p j • z' j)
        (fun j hj ↦ by simp [p, Function.extend_apply' w (0 : Fin 3 → ℝ) j hj])
        fun i ↦ by simp [p, z', g.injective.extend_apply]).symm
    have h2 : ∑ i, w i • φ (y i) = (∑ i, w i • (y i : Fin 3 → ℝ)) + (∑ i, w i) • zStar := by
      simp_rw [φ, AffineMap.coe_mk, smul_add, Finset.sum_add_distrib, Finset.sum_smul]
    have hywE : ∑ i, w i • (y i : Fin 3 → ℝ) = 0 := by
      simpa using congr_arg (Subtype.val : D → (Fin 3 → ℝ)) hyw
    rw [h1, h2, hywE, hw₁, one_smul, zero_add]

private lemma exists_threePoint_of_compact_measure {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {M : ℝ} (hM : ∀ᵐ x ∂Q, x ∈ Icc (-M) M) :
    ∃ p π : Fin 3 → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i * π i = ∫ x, x ∂Q ∧
      ∑ i, p i * (π i - ∫ x, x ∂Q) ^ 2 ≤ Var[id; Q] ∧
      ∑ i, p i * cdf (gaussianReal 0 1) (π i) ≤ ∫ x, cdf (gaussianReal 0 1) x ∂Q := by
  classical
  set r₀ : ℝ := ∫ x, x ∂Q
  let E := Fin 3 → ℝ
  let ζ : ℝ → E := fun x i ↦
    if i = 0 then cdf (gaussianReal 0 1) x else if i = 1 then x else (x - r₀) ^ 2
  have hζ_cont : Continuous ζ := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_stdGaussianCdf
    · exact continuous_id
    · exact (continuous_id.sub continuous_const).pow 2
  have hζ_int : Integrable ζ Q := by
    refine Integrable.of_bound hζ_cont.aestronglyMeasurable (max 1 (max |M| ((|M| + |r₀|) ^ 2))) ?_
    filter_upwards [hM] with x hx
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hxM : |x| ≤ |M| := by
      rw [abs_of_nonneg (by linarith [hx.1, hx.2] : 0 ≤ M)]; exact abs_le.mpr hx
    fin_cases i
    · refine le_trans ?_ (le_max_left _ _)
      change |cdf (gaussianReal 0 1) x| ≤ 1
      rw [abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
    · exact le_trans (by change |x| ≤ |M|; exact hxM) ((le_max_left _ _).trans (le_max_right _ _))
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      change |(x - r₀) ^ 2| ≤ (|M| + |r₀|) ^ 2
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub x r₀).trans (by linarith)) 2
  let S : Set E := ζ '' Icc (-M) M
  have hC_comp : IsCompact (convexHull ℝ S) := (isCompact_Icc.image hζ_cont).convexHull
  let z₀ : E := ∫ x, ζ x ∂Q
  have hz₀_coord (i : Fin 3) : z₀ i = ∫ x, ζ x i ∂Q :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).integral_comp_comm
      hζ_int).symm
  let K : Set E := convexHull ℝ S ∩ {z : E | z 1 = r₀ ∧ z 2 ≤ Var[id; Q]}
  have hz₀_K : z₀ ∈ K := ⟨(convex_convexHull ℝ S).integral_mem hC_comp.isClosed
      (hM.mono fun x hx ↦ subset_convexHull ℝ S ⟨x, hx, rfl⟩) hζ_int,
    hz₀_coord 1, (hz₀_coord 2).le.trans (variance_eq_integral measurable_id.aemeasurable).ge⟩
  obtain ⟨zStar, hzStar_K, hzStar_min⟩ :=
    (hC_comp.inter_right ((isClosed_eq (continuous_apply 1) continuous_const).inter
      (isClosed_le (continuous_apply 2) continuous_const))).exists_isMinOn
      ⟨z₀, hz₀_K⟩ (continuous_apply (0 : Fin 3)).continuousOn
  have hzStar_not_int : zStar ∉ interior (convexHull ℝ S) := fun hzInt ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzInt)
    let v : E := Pi.single (M := fun _ : Fin 3 ↦ ℝ) 0 (ε / 2)
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have hz'_K : zStar - v ∈ K := ⟨hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      dsimp only [v]; rw [Pi.norm_single, Real.norm_of_nonneg (by positivity)]; linarith),
      by change zStar 1 - v 1 = r₀; dsimp only [v]; rw [Pi.single_eq_of_ne h01.symm, sub_zero]
         exact hzStar_K.2.1,
      by change zStar 2 - v 2 ≤ Var[id; Q]; dsimp only [v]
         rw [Pi.single_eq_of_ne h02.symm, sub_zero]; exact hzStar_K.2.2⟩
    have hlt : (zStar - v) 0 < zStar 0 := by
      change zStar 0 - v 0 < zStar 0; dsimp only [v]; rw [Pi.single_eq_same]; linarith
    exact hlt.not_ge (hzStar_min hz'_K)
  obtain ⟨D, hD, S₀, hS₀_sub, hzStar_S₀, hS₀_D⟩ :=
    exists_proper_subspace_support hzStar_K.1 hzStar_not_int
  obtain ⟨p, z', hp₀, hp₁, hz'_S, hsum_z'⟩ :=
    exists_threePoint_of_subspace_convexHull hD hS₀_sub hzStar_S₀ hS₀_D
  choose π _ hπζ using fun j ↦ hz'_S j
  refine ⟨p, π, hp₀, hp₁, ?_, ?_, ?_⟩
  · have h1 := congr_fun hsum_z' 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    exact (by simpa only [hπζ] using h1 : ∑ j, p j * ζ (π j) 1 = zStar 1).trans hzStar_K.2.1
  · have h2 := congr_fun hsum_z' 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    exact (by simpa only [hπζ] using h2 : ∑ j, p j * ζ (π j) 2 = zStar 2).trans_le hzStar_K.2.2
  · have h0 := congr_fun hsum_z' 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    exact ((by simpa only [hπζ] using h0 : ∑ j, p j * ζ (π j) 0 = zStar 0).trans_le
      (hzStar_min hz₀_K)).trans_eq (hz₀_coord 0)

private lemma exists_threePoint_approx_of_measure {P : Measure ℝ} [IsProbabilityMeasure P]
    (hLp : MemLp id 2 P) {r V ε : ℝ} (hmean : ∫ x, x ∂P = r) (hvar : Var[id; P] ≤ V)
    (hε : 0 < ε) :
    ∃ (p π : Fin 3 → ℝ) (r' V' : ℝ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ |r' - r| < ε ∧ V' < V + ε ∧
      ∑ i, p i * π i = r' ∧ ∑ i, p i * (π i - r') ^ 2 ≤ V' ∧
      ∑ i, p i * cdf (gaussianReal 0 1) (π i) < ∫ x, cdf (gaussianReal 0 1) x ∂P + ε := by
  let A : ℕ → Set ℝ := fun n ↦ Icc (-(n : ℝ)) (n : ℝ)
  have hA_real : Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 1) := by
    have hA_mono : Monotone A := fun m n hmn x hx ↦
      ⟨by linarith [Nat.cast_le (α := ℝ).mpr hmn, hx.1],
       by linarith [Nat.cast_le (α := ℝ).mpr hmn, hx.2]⟩
    have hA_univ : ⋃ n : ℕ, A n = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (by
      obtain ⟨n, hn⟩ := exists_nat_ge |x|; exact ⟨n, abs_le.mp hn⟩)
    have hA_meas : Tendsto (fun n ↦ P (A n)) atTop (𝓝 1) := by
      have h := tendsto_measure_iUnion_atTop (μ := P) hA_mono
      rwa [hA_univ, measure_univ] at h
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hA_meas
  have h_quot (g : ℝ → ℝ) (hg : Integrable g P) :
      Tendsto (fun n ↦ (P.real (A n))⁻¹ * ∫ x in A n, g x ∂P) atTop (𝓝 (∫ x, g x ∂P)) := by
    have hdom : Tendsto (fun n ↦ ∫ x in A n, g x ∂P) atTop (𝓝 (∫ x, g x ∂P)) := by
      have h_ind : ∀ n, ∫ x in A n, g x ∂P = ∫ x, (A n).indicator g x ∂P :=
        fun n ↦ (integral_indicator measurableSet_Icc).symm
      simp_rw [h_ind]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
        (fun n ↦ hg.aestronglyMeasurable.indicator measurableSet_Icc) hg.norm
        (fun n ↦ ae_of_all P fun x ↦ by
          by_cases hx : x ∈ A n <;> simp [hx])
        (ae_of_all P fun x ↦ by
          obtain ⟨N, hN⟩ := exists_nat_ge |x|
          exact tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦
            (indicator_of_mem (abs_le.mp (hN.trans (Nat.cast_le.mpr hn)) : x ∈ A n) g).symm))
    simpa using (hA_real.inv₀ one_ne_zero).mul hdom
  have hmean_lim : Tendsto (fun n ↦ (P.real (A n))⁻¹ * ∫ x in A n, x ∂P) atTop (𝓝 r) :=
    hmean ▸ h_quot (fun x ↦ x) (hLp.integrable one_le_two)
  have hvar_lim : Tendsto (fun n ↦ (P.real (A n))⁻¹ * ∫ x in A n, (x - r) ^ 2 ∂P)
      atTop (𝓝 (Var[id; P])) := by
    have h := h_quot (fun x ↦ (x - r) ^ 2) ((hLp.sub (memLp_const r)).integrable_sq)
    rwa [show ∫ x, (x - r) ^ 2 ∂P = Var[id; P] by
      rw [← hmean]; exact (variance_eq_integral measurable_id.aemeasurable).symm] at h
  have hcdf_lim := h_quot (fun x ↦ cdf (gaussianReal 0 1) x) (integrable_stdGaussianCdf P)
  obtain ⟨n, hn_pos, hn_mean, hn_var, hn_cdf⟩ :=
    ((hA_real.eventually (Ioi_mem_nhds zero_lt_one)).and
    ((hmean_lim.eventually (Metric.ball_mem_nhds r hε)).and
    ((hvar_lim.eventually (Iio_mem_nhds (lt_of_le_of_lt hvar (lt_add_of_pos_right V hε)))).and
     (hcdf_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε)))))).exists
  have hPn_ne : P (A n) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hn_pos
  let Q : Measure ℝ := (P (A n))⁻¹ • P.restrict (A n)
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.inv_mul_cancel hPn_ne (measure_ne_top P (A n))⟩
  have hQ_ae : ∀ᵐ x ∂Q, x ∈ Icc (-(n : ℝ)) (n : ℝ) := by
    rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]; right
    exact ae_iff.mp (ae_restrict_mem measurableSet_Icc)
  have hQ_int (g : ℝ → ℝ) : ∫ x, g x ∂Q = (P.real (A n))⁻¹ * ∫ x in A n, g x ∂P := by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def]
  have hQ_Lp : MemLp id 2 Q := MemLp.of_bound measurable_id.aestronglyMeasurable (n : ℝ)
    (hQ_ae.mono fun x hx ↦ by rw [id_eq, Real.norm_eq_abs]; exact abs_le.mpr hx)
  set r' : ℝ := ∫ x, x ∂Q
  have hr'_eq : r' = (P.real (A n))⁻¹ * ∫ x in A n, x ∂P := hQ_int (fun x ↦ x)
  have hV'_le : Var[id; Q] ≤ (P.real (A n))⁻¹ * ∫ x in A n, (x - r) ^ 2 ∂P := by
    have hid1 : Integrable (fun x : ℝ ↦ (x - r') ^ 2) Q :=
      (hQ_Lp.sub (memLp_const r')).integrable_sq
    have hid2 : Integrable (fun x : ℝ ↦ 2 * (r' - r) * (x - r')) Q :=
      ((hQ_Lp.integrable one_le_two).sub (integrable_const r')).const_mul (2 * (r' - r))
    have hadd1 := integral_add hid1 hid2
    have hadd2 := integral_add (hid1.add hid2) (integrable_const ((r' - r) ^ 2))
    simp only [Pi.add_apply] at hadd1 hadd2
    have hzero : ∫ x, 2 * (r' - r) * (x - r') ∂Q = 0 := by
      rw [integral_const_mul, integral_sub (show Integrable (fun x : ℝ ↦ x) Q from
        hQ_Lp.integrable one_le_two) (integrable_const r'), integral_const, measureReal_def,
        measure_univ, ENNReal.toReal_one, one_smul]; simp [r']
    have hcongr : ∫ x, (x - r) ^ 2 ∂Q =
        ∫ x, ((x - r') ^ 2 + 2 * (r' - r) * (x - r')) + (r' - r) ^ 2 ∂Q :=
      integral_congr_ae (ae_of_all Q fun x ↦ by ring)
    have hsq_id : ∫ x, (x - r) ^ 2 ∂Q = ∫ x, (x - r') ^ 2 ∂Q + (r' - r) ^ 2 := by
      rw [hcongr, hadd2, hadd1, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul, hzero, add_zero]
    rw [← hQ_int (fun x ↦ (x - r) ^ 2), hsq_id,
      show Var[id; Q] = ∫ x, (x - r') ^ 2 ∂Q from variance_eq_integral measurable_id.aemeasurable]
    linarith [sq_nonneg (r' - r)]
  obtain ⟨p, π, hp₀, hp₁, hpm, hpv, hpcdf⟩ := exists_threePoint_of_compact_measure hQ_ae
  exact ⟨p, π, r', Var[id; Q], hp₀, hp₁, hr'_eq ▸ hn_mean,
    hV'_le.trans_lt hn_var, hpm, hpv, hpcdf.trans_lt (by simpa only [← hQ_int] using hn_cdf)⟩

private lemma exists_subseq_tendsto_or_abs_atTop (a : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ L : ℝ, Tendsto (a ∘ φ) atTop (𝓝 L)) ∨ Tendsto (fun k ↦ |a (φ k)|) atTop atTop) := by
  by_cases h : Tendsto (fun k ↦ |a k|) atTop atTop
  · exact ⟨id, strictMono_id, Or.inr h⟩
  · rw [tendsto_atTop] at h; push Not at h
    obtain ⟨M, hM⟩ := h
    obtain ⟨L, _, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded
      (Metric.isBounded_Icc (-M) M) (hM.mono fun k hk ↦ abs_le.mp hk.le)
    exact ⟨φ, hφ, Or.inl ⟨L, hlim⟩⟩

private lemma exists_threePoint_escape_coord {r₀ V₀ : ℝ}
    {rSeq VSeq : ℕ → ℝ} {p π : ℕ → ℝ} {pLim : ℝ}
    (hr_sub : Tendsto rSeq atTop (𝓝 r₀)) (hV_ev : ∀ᶠ k in atTop, VSeq k ≤ V₀ + 1)
    (hp_sub : Tendsto p atTop (𝓝 pLim)) (hp₀ : ∀ k, 0 ≤ p k)
    (h_abs : Tendsto (fun k ↦ |π k|) atTop atTop)
    (h_term : ∀ k, p k * (π k - rSeq k) ^ 2 ≤ VSeq k) :
    pLim = 0 ∧ Tendsto (fun k ↦ p k * π k) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ p k * cdf (gaussianReal 0 1) (π k)) atTop (𝓝 0) := by
  have h_diff_abs : Tendsto (fun k ↦ |π k - rSeq k|) atTop atTop := by
    rw [tendsto_atTop]; intro M
    have hr_bd : ∀ᶠ k in atTop, |rSeq k| ≤ |r₀| + 1 :=
      (hr_sub.eventually (Metric.ball_mem_nhds r₀ zero_lt_one)).mono fun k hk ↦ by
        rw [Real.dist_eq] at hk; linarith [abs_sub_abs_le_abs_sub (rSeq k) r₀]
    filter_upwards [h_abs.eventually (eventually_ge_atTop (M + (|r₀| + 1))), hr_bd] with k h1 h2
    linarith [abs_sub_abs_le_abs_sub (π k) (rSeq k)]
  have h_term_le : ∀ᶠ k in atTop, p k * (π k - rSeq k) ^ 2 ≤ V₀ + 1 :=
    hV_ev.mono fun k hk ↦ (h_term k).trans hk
  have hp_zero : Tendsto p atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (((tendsto_pow_atTop two_ne_zero).comp h_diff_abs).congr
        fun _ ↦ sq_abs _)) (Eventually.of_forall hp₀)
      (by filter_upwards [h_term_le, h_diff_abs.eventually (eventually_ge_atTop 1)] with k hk h1
          exact (le_div_iff₀ (by rw [← sq_abs]; exact sq_pos_of_pos (by linarith))).mpr hk)
  refine ⟨tendsto_nhds_unique hp_sub hp_zero, ?_, ?_⟩
  · have h1 : Tendsto (fun k ↦ p k * |π k - rSeq k|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop h_diff_abs)
        (Eventually.of_forall fun k ↦ mul_nonneg (hp₀ k) (abs_nonneg _))
        (by filter_upwards [h_term_le, h_diff_abs.eventually (eventually_ge_atTop 1)] with k hk h1
            rw [le_div_iff₀ (by linarith : 0 < |π k - rSeq k|), mul_assoc, ← sq, sq_abs]; exact hk)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using h1.add (hp_zero.mul hr_sub.abs))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp₀ k)]
    linarith [mul_le_mul_of_nonneg_left
      (by simpa using abs_add_le (π k - rSeq k) (rSeq k) : |π k| ≤ |π k - rSeq k| + |rSeq k|)
      (hp₀ k)]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp_zero
      (Eventually.of_forall fun k ↦ mul_nonneg (hp₀ k) (cdf_nonneg _ _))
      (Eventually.of_forall fun k ↦ (mul_le_mul_of_nonneg_left (cdf_le_one _ _) (hp₀ k)).trans_eq
        (mul_one _))

private lemma exists_threePoint_limit_of_seq {r₀ V₀ B : ℝ}
    {rSeq VSeq bSeq : ℕ → ℝ} {pSeq πSeq : ℕ → Fin 3 → ℝ}
    (hr_lim : Tendsto rSeq atTop (𝓝 r₀)) (hV_lim : Tendsto VSeq atTop (𝓝 V₀))
    (hb_lim : Tendsto bSeq atTop (𝓝 B)) (hp₀ : ∀ k i, 0 ≤ pSeq k i)
    (hp₁ : ∀ k, ∑ i, pSeq k i = 1) (hmean : ∀ k, ∑ i, pSeq k i * πSeq k i = rSeq k)
    (hvar : ∀ k, ∑ i, pSeq k i * (πSeq k i - rSeq k) ^ 2 ≤ VSeq k)
    (hobj : ∀ k, ∑ i, pSeq k i * cdf (gaussianReal 0 1) (πSeq k i) ≤ bSeq k) :
    ∃ p π : Fin 3 → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i * π i = r₀ ∧
      ∑ i, p i * (π i - r₀) ^ 2 ≤ V₀ ∧ ∑ i, p i * cdf (gaussianReal 0 1) (π i) ≤ B := by
  classical
  obtain ⟨pLim, hpLim_mem, φ₀, hφ₀, hp_lim⟩ :=
    (isCompact_univ_pi fun _ : Fin 3 ↦ isCompact_Icc).tendsto_subseq fun k i _ ↦
      ⟨hp₀ k i, (hp₁ k) ▸ Finset.single_le_sum (fun j _ ↦ hp₀ k j) (Finset.mem_univ i)⟩
  obtain ⟨φ₁, hφ₁, hπ₀⟩ := exists_subseq_tendsto_or_abs_atTop fun k ↦ πSeq (φ₀ k) 0
  obtain ⟨φ₂, hφ₂, hπ₁⟩ := exists_subseq_tendsto_or_abs_atTop fun k ↦ πSeq (φ₀ (φ₁ k)) 1
  obtain ⟨φ₃, hφ₃, hπ₂⟩ := exists_subseq_tendsto_or_abs_atTop fun k ↦ πSeq (φ₀ (φ₁ (φ₂ k))) 2
  let φ : ℕ → ℕ := φ₀ ∘ φ₁ ∘ φ₂ ∘ φ₃
  have hφ : StrictMono φ := hφ₀.comp (hφ₁.comp (hφ₂.comp hφ₃))
  have hp_sub (i : Fin 3) : Tendsto (fun k ↦ pSeq (φ k) i) atTop (𝓝 (pLim i)) :=
    (continuous_apply i).continuousAt.tendsto.comp
      (hp_lim.comp (hφ₁.comp (hφ₂.comp hφ₃)).tendsto_atTop)
  have hπ_sub (i : Fin 3) :
      (∃ L : ℝ, Tendsto (fun k ↦ πSeq (φ k) i) atTop (𝓝 L)) ∨
        Tendsto (fun k ↦ |πSeq (φ k) i|) atTop atTop := by
    fin_cases i
    · exact hπ₀.imp (fun ⟨L, hL⟩ ↦ ⟨L, hL.comp (hφ₂.comp hφ₃).tendsto_atTop⟩)
        fun hL ↦ hL.comp (hφ₂.comp hφ₃).tendsto_atTop
    · exact hπ₁.imp (fun ⟨L, hL⟩ ↦ ⟨L, hL.comp hφ₃.tendsto_atTop⟩)
        fun hL ↦ hL.comp hφ₃.tendsto_atTop
    · exact hπ₂
  have hr_sub : Tendsto (fun k ↦ rSeq (φ k)) atTop (𝓝 r₀) := hr_lim.comp hφ.tendsto_atTop
  have hV_sub : Tendsto (fun k ↦ VSeq (φ k)) atTop (𝓝 V₀) := hV_lim.comp hφ.tendsto_atTop
  have hV_ev : ∀ᶠ k in atTop, VSeq (φ k) ≤ V₀ + 1 :=
    (hV_sub.eventually (Iio_mem_nhds (lt_add_one V₀))).mono fun _ hk ↦ hk.le
  let π : Fin 3 → ℝ := fun i ↦
    if hi : ∃ L, Tendsto (fun k ↦ πSeq (φ k) i) atTop (𝓝 L) then Classical.choose hi else r₀
  let Bset : Finset (Fin 3) :=
    Finset.univ.filter fun i ↦ ∃ L, Tendsto (fun k ↦ πSeq (φ k) i) atTop (𝓝 L)
  have h_escape (i : Fin 3) (hi : ¬ ∃ L, Tendsto (fun k ↦ πSeq (φ k) i) atTop (𝓝 L)) :
      pLim i = 0 ∧ Tendsto (fun k ↦ pSeq (φ k) i * πSeq (φ k) i) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ pSeq (φ k) i * cdf (gaussianReal 0 1) (πSeq (φ k) i)) atTop (𝓝 0) := by
    refine exists_threePoint_escape_coord hr_sub hV_ev (hp_sub i) (fun k ↦ hp₀ (φ k) i) ?_ ?_
    · rcases hπ_sub i with h_ex | h_top
      · exact absurd h_ex hi
      · exact h_top
    · intro k
      exact (Finset.single_le_sum (fun j _ ↦
        mul_nonneg (hp₀ (φ k) j) (sq_nonneg (πSeq (φ k) j - rSeq (φ k))))
        (Finset.mem_univ i)).trans (hvar (φ k))
  have hp_sum_one : ∑ i, pLim i = 1 := by
    have hsum : Tendsto (fun k ↦ ∑ i, pSeq (φ k) i) atTop (𝓝 (∑ i, pLim i)) := by
      simp only [Fin.sum_univ_three]
      exact ((hp_sub 0).add (hp_sub 1)).add (hp_sub 2)
    rw [show (fun k ↦ ∑ i, pSeq (φ k) i) = fun _ ↦ (1 : ℝ) from funext fun k ↦ hp₁ (φ k)]
      at hsum
    exact tendsto_nhds_unique hsum tendsto_const_nhds
  have hmean_eq : ∑ i, pLim i * π i = r₀ := by
    have hterm (i : Fin 3) :
        Tendsto (fun k ↦ pSeq (φ k) i * πSeq (φ k) i) atTop (𝓝 (pLim i * π i)) := by
      by_cases hi : ∃ L, Tendsto (fun k ↦ πSeq (φ k) i) atTop (𝓝 L)
      · exact (hp_sub i).mul (by simpa only [π, dite_eq_left hi] using Classical.choose_spec hi)
      · obtain ⟨hp0, hm, _⟩ := h_escape i hi; simpa [hp0] using hm
    have hsum : Tendsto (fun k ↦ ∑ i, pSeq (φ k) i * πSeq (φ k) i) atTop
        (𝓝 (∑ i, pLim i * π i)) := by
      simp only [Fin.sum_univ_three]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    exact tendsto_nhds_unique hsum (by simpa only [hmean (φ _)] using hr_sub)
  have hvar_le : ∑ i, pLim i * (π i - r₀) ^ 2 ≤ V₀ := by
    have hB_term (i : Fin 3) :
        Tendsto (fun k ↦ if i ∈ Bset then pSeq (φ k) i * (πSeq (φ k) i - rSeq (φ k)) ^ 2 else 0)
          atTop (𝓝 (pLim i * (π i - r₀) ^ 2)) := by
      by_cases hi : i ∈ Bset
      · have hi' : ∃ L, Tendsto (fun k ↦ πSeq (φ k) i) atTop (𝓝 L) := by simpa [Bset] using hi
        have hπi : Tendsto (fun k ↦ πSeq (φ k) i) atTop (𝓝 (π i)) := by
          simpa only [π, dite_eq_left hi'] using Classical.choose_spec hi'
        simpa [hi] using (hp_sub i).mul ((hπi.sub hr_sub).pow 2)
      · simp [hi, (h_escape i (by simpa [Bset] using hi)).1]
    have hB_lim : Tendsto
        (fun k ↦ ∑ i, if i ∈ Bset then pSeq (φ k) i * (πSeq (φ k) i - rSeq (φ k)) ^ 2 else 0)
        atTop (𝓝 (∑ i, pLim i * (π i - r₀) ^ 2)) := by
      simp only [Fin.sum_univ_three]
      exact ((hB_term 0).add (hB_term 1)).add (hB_term 2)
    refine le_of_tendsto_of_tendsto' hB_lim hV_sub fun k ↦ ?_
    exact (Finset.sum_le_sum fun i _ ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hp₀ (φ k) i) (sq_nonneg _)]).trans
      (hvar (φ k))
  have hobj_le : ∑ i, pLim i * cdf (gaussianReal 0 1) (π i) ≤ B := by
    have hterm (i : Fin 3) :
        Tendsto (fun k ↦ pSeq (φ k) i * cdf (gaussianReal 0 1) (πSeq (φ k) i)) atTop
          (𝓝 (pLim i * cdf (gaussianReal 0 1) (π i))) := by
      by_cases hi : ∃ L, Tendsto (fun k ↦ πSeq (φ k) i) atTop (𝓝 L)
      · exact (hp_sub i).mul (continuous_stdGaussianCdf.continuousAt.tendsto.comp
          (by simpa only [π, dite_eq_left hi] using Classical.choose_spec hi))
      · obtain ⟨hp0, _, ho⟩ := h_escape i hi; simpa [hp0] using ho
    have hsum : Tendsto (fun k ↦ ∑ i, pSeq (φ k) i * cdf (gaussianReal 0 1) (πSeq (φ k) i))
        atTop (𝓝 (∑ i, pLim i * cdf (gaussianReal 0 1) (π i))) := by
      simp only [Fin.sum_univ_three]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    exact le_of_tendsto_of_tendsto' hsum (hb_lim.comp hφ.tendsto_atTop) fun k ↦ hobj (φ k)
  exact ⟨pLim, π, fun i ↦ (hpLim_mem i (mem_univ i)).1, hp_sum_one, hmean_eq, hvar_le, hobj_le⟩

/-- **Finite-support attainment of `KFun`**: for every `r : ℝ` and `0 ≤ V`, the infimum
`KFun r V` is attained by a discrete probability distribution with at most three point masses. -/
theorem exists_threePoint_minimizer_KFun (r : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    ∃ p π : Fin 3 → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i * π i = r ∧
      ∑ i, p i * (π i - r) ^ 2 ≤ V ∧
      ∑ i, p i * cdf (gaussianReal 0 1) (π i) = KFun r V := by
  have hex : ∀ k : ℕ, ∃ (p π : Fin 3 → ℝ) (r' V' : ℝ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ |r' - r| < (1 : ℝ) / (k + 1) ∧
      V' < V + (1 : ℝ) / (k + 1) ∧ ∑ i, p i * π i = r' ∧ ∑ i, p i * (π i - r') ^ 2 ≤ V' ∧
      ∑ i, p i * cdf (gaussianReal 0 1) (π i) < KFun r V + 2 / ((k : ℝ) + 1) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hne : { ∫ x, cdf (gaussianReal 0 1) x ∂P |
        (P : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : MemLp id 2 P)
        (_ : ∫ x, x ∂P = r) (_ : Var[id; P] ≤ V) }.Nonempty :=
      ⟨cdf (gaussianReal 0 1) r, Measure.dirac r, inferInstance, memLp_dirac (by simp),
        by simp, by simpa using hV, by simp⟩
    obtain ⟨_, ⟨P, _, hLp, hm, hv, rfl⟩, hy⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right (KFun r V) hε)
    obtain ⟨p, π, r', V', hp₀, hp₁, hrm, hvm, hpm, hpv, hpc⟩ :=
      exists_threePoint_approx_of_measure hLp hm hv hε
    have h2 : (2 : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
    exact ⟨p, π, r', V', hp₀, hp₁, hrm, hvm, hpm, hpv, by linarith⟩
  choose pSeq πSeq rSeq VSeq hp₀ hp₁ hr_diff hV_ub hmean hvar hobj using hex
  have hr_lim : Tendsto rSeq atTop (𝓝 r) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun k ↦ by simpa [Real.norm_eq_abs] using (hr_diff k).le)
  have hV_lim : Tendsto (fun k : ℕ ↦ V + 1 / ((k : ℝ) + 1)) atTop (𝓝 V) := by
    have h0 : Tendsto (fun k : ℕ ↦ V + ((k : ℝ) + 1)⁻¹) atTop (𝓝 V) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [one_div] using h0
  have hb_lim : Tendsto (fun k : ℕ ↦ KFun r V + 2 / ((k : ℝ) + 1)) atTop (𝓝 (KFun r V)) := by
    have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add h2
  obtain ⟨p, π, hp₀_l, hp₁_l, hmean_l, hvar_l, hobj_l⟩ :=
    exists_threePoint_limit_of_seq hr_lim hV_lim hb_lim hp₀ hp₁ hmean
      (fun k ↦ (hvar k).trans (hV_ub k).le) (fun k ↦ (hobj k).le)
  exact ⟨p, π, hp₀_l, hp₁_l, hmean_l, hvar_l,
    le_antisymm hobj_l (KFun_le_threePoint hp₀_l hp₁_l hmean_l hvar_l)⟩

/-! ### Properties 6, 3, 4, 2, 5 of Lemma 3 (`\label{Kfuncproperties}`) and Corollary 2 -/

private lemma pos_filter_nonempty_of_sum_one {p : Fin 3 → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    (Finset.univ.filter fun i ↦ 0 < p i).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have h0 : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ ↦ by
    have hi : i ∉ Finset.univ.filter fun j ↦ 0 < p j := hempty ▸ Finset.notMem_empty i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hp₀ i)
  linarith

/-- **Strict improvement over standard Gaussian CDF**: for all `r : ℝ` and `0 < V`,
`KFun r V < cdf (gaussianReal 0 1) r`. -/
theorem KFun_lt_stdGaussianCdf (r : ℝ) {V : ℝ} (hV : 0 < V) :
    KFun r V < cdf (gaussianReal 0 1) r := by
  set L : ℝ := gaussianPDFReal 0 1 r
  have hL : 0 < L := gaussianPDFReal_pos 0 1 r one_ne_zero
  have hslope_left :
      Tendsto (fun b : ℝ ↦ (cdf (gaussianReal 0 1) r - cdf (gaussianReal 0 1) (r - V / b)) /
        (V / b)) atTop (𝓝 L) := by
    have h_neg : Tendsto (fun b : ℝ ↦ -V / b) atTop (𝓝[<] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
        (eventually_gt_atTop (0 : ℝ)).mono fun _ hb ↦ div_neg_of_neg_of_pos (neg_lt_zero.mpr hV) hb⟩
    refine ((hasDerivAt_stdGaussianCdf r).tendsto_slope_zero_left.comp h_neg).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    have hVb : V / b ≠ 0 := (div_pos hV hb).ne'
    simp only [Function.comp_def, smul_eq_mul]
    rw [show r + -V / b = r - V / b by ring]
    field_simp [hVb]; ring
  obtain ⟨b, hb_pos, hb1, hb2⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((tendsto_const_nhds.div_atTop tendsto_id).eventually
        (Iio_mem_nhds (by positivity : 0 < L / 2))).and
      (hslope_left.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))))).exists
  set a : ℝ := V / b
  have ha_pos : 0 < a := div_pos hV hb_pos
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  let p : Fin 3 → ℝ := ![b / (a + b), a / (a + b), 0]
  let π : Fin 3 → ℝ := ![r - a, r + b, r]
  have hp₀ : ∀ i, 0 ≤ p i := fun i ↦ by
    fin_cases i
    · exact (div_pos hb_pos hab_pos).le
    · exact (div_pos ha_pos hab_pos).le
    · exact le_rfl
  have hp₁ : ∑ i, p i = 1 := by
    simp only [Fin.sum_univ_three, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hab_pos.ne']; ring
  have hmean : ∑ i, p i * π i = r := by
    simp only [Fin.sum_univ_three, p, π, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hab_pos.ne']; ring
  have hvar : ∑ i, p i * (π i - r) ^ 2 ≤ V := by
    simp only [Fin.sum_univ_three, p, π, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hV_eq : a * b = V := div_mul_cancel₀ V hb_pos.ne'
    exact le_of_eq (by
      calc b / (a + b) * (r - a - r) ^ 2 + a / (a + b) * (r + b - r) ^ 2 + 0 * (r - r) ^ 2
          = a * b * ((a + b) / (a + b)) := by ring
        _ = V := by rw [div_self hab_pos.ne', mul_one, hV_eq])
  have h_right : (cdf (gaussianReal 0 1) (r + b) - cdf (gaussianReal 0 1) r) / b < L / 2 := by
    have hnum : cdf (gaussianReal 0 1) (r + b) - cdf (gaussianReal 0 1) r ≤ 1 := by
      simpa using sub_le_sub (cdf_le_one (gaussianReal 0 1) (r + b))
        (cdf_nonneg (gaussianReal 0 1) r)
    exact (div_le_div_of_nonneg_right hnum hb_pos.le).trans_lt hb1
  have h_diff_lt := h_right.trans hb2
  rw [div_lt_div_iff₀ hb_pos ha_pos] at h_diff_lt
  have h_obj_lt : ∑ i, p i * cdf (gaussianReal 0 1) (π i) < cdf (gaussianReal 0 1) r := by
    simp only [Fin.sum_univ_three, p, π, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, add_zero]
    rw [← sub_neg, show b / (a + b) * cdf (gaussianReal 0 1) (r - a) +
        a / (a + b) * cdf (gaussianReal 0 1) (r + b) - cdf (gaussianReal 0 1) r =
        ((cdf (gaussianReal 0 1) (r + b) - cdf (gaussianReal 0 1) r) * a -
          (cdf (gaussianReal 0 1) r - cdf (gaussianReal 0 1) (r - a)) * b) / (a + b) by
      field_simp [hab_pos.ne']; ring]
    exact div_neg_of_neg_of_pos (sub_neg.mpr h_diff_lt) hab_pos
  exact (KFun_le_threePoint hp₀ hp₁ hmean hvar).trans_lt h_obj_lt

/-- **Minimum support cardinality**: for `0 < V`, any three-point minimizer of `KFun r V` has at
least two distinct support points of positive mass. -/
theorem two_le_card_support_of_minimizer_KFun {r V : ℝ} (hV : 0 < V)
    {p π : Fin 3 → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hmean : ∑ i, p i * π i = r)
    (hmin : ∑ i, p i * cdf (gaussianReal 0 1) (π i) = KFun r V) :
    2 ≤ ((Finset.univ.filter fun i ↦ 0 < p i).image π).card := by
  classical
  by_contra hlt
  push Not at hlt
  let supp := Finset.univ.filter fun i ↦ 0 < p i
  have hcard_pos : 0 < (supp.image π).card :=
    Finset.card_pos.mpr ((pos_filter_nonempty_of_sum_one hp₀ hp₁).image π)
  have hlt' : (supp.image π).card < 2 := hlt
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by omega : (supp.image π).card = 1)
  have hpi_const : ∀ i, p i ≠ 0 → π i = c := fun i hpi ↦ by
    have him : π i ∈ supp.image π :=
      Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hp₀ i).lt_of_ne' hpi⟩)
    simpa [hc] using him
  have hr_eq : r = c := by
    calc r = ∑ i, p i * π i := hmean.symm
      _ = ∑ i, p i * c := Finset.sum_congr rfl fun i _ ↦
            if h : p i = 0 then by simp [h] else by rw [hpi_const i h]
      _ = c := by rw [← Finset.sum_mul, hp₁, one_mul]
  have hK_eq : KFun r V = cdf (gaussianReal 0 1) r := by
    calc KFun r V = ∑ i, p i * cdf (gaussianReal 0 1) (π i) := hmin.symm
      _ = ∑ i, p i * cdf (gaussianReal 0 1) r := Finset.sum_congr rfl fun i _ ↦
            if h : p i = 0 then by simp [h] else by rw [hpi_const i h, hr_eq]
      _ = cdf (gaussianReal 0 1) r := by rw [← Finset.sum_mul, hp₁, one_mul]
  exact (KFun_lt_stdGaussianCdf r hV).ne hK_eq

/-- **Strict monotonicity in mean**: for fixed `0 ≤ V`, `KFun · V` is strictly increasing in `r`.
-/
theorem strictMono_KFun_left {V : ℝ} (hV : 0 ≤ V) : StrictMono (fun r ↦ KFun r V) := by
  intro r₁ r₂ hr
  obtain ⟨p, π, hp₀, hp₁, hmean, hvar, hmin⟩ := exists_threePoint_minimizer_KFun r₂ hV
  set d : ℝ := r₂ - r₁
  have hd : 0 < d := sub_pos.mpr hr
  let π' : Fin 3 → ℝ := fun i ↦ π i - d
  have hmean' : ∑ i, p i * π' i = r₁ := by
    simp only [π', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, hp₁, one_mul, d]
    ring
  have hvar' : ∑ i, p i * (π' i - r₁) ^ 2 ≤ V := by
    simpa only [show ∀ i, π' i - r₁ = π i - r₂ from fun i ↦ by simp only [π', d]; ring] using hvar
  obtain ⟨i₀, hi₀⟩ := pos_filter_nonempty_of_sum_one hp₀ hp₁
  have hstrict : ∑ i, p i * cdf (gaussianReal 0 1) (π' i) <
      ∑ i, p i * cdf (gaussianReal 0 1) (π i) :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
        ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
          (sub_le_self (π i) hd.le)) (hp₀ i))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (sub_lt_self (π i₀) hd))
        (Finset.mem_filter.mp hi₀).2⟩
  exact (KFun_le_threePoint hp₀ hp₁ hmean' hvar').trans_lt (hstrict.trans_eq hmin)

/-- **Strict antitonicity in variance**: for fixed `r`, `KFun r` is strictly decreasing on `[0, ∞)`.
-/
theorem strictAnti_KFun_right (r : ℝ) : StrictAntiOn (KFun r) (Ici 0) := by
  classical
  intro V' hV' V hV hlt
  rcases hV'.eq_or_lt with rfl | hV'_pos
  · rw [KFun_eq_cdf_at_zero]; exact KFun_lt_stdGaussianCdf r hlt
  obtain ⟨p, π, hp₀, hp₁, hmean, hvar, hmin⟩ := exists_threePoint_minimizer_KFun r hV'_pos.le
  let supp := Finset.univ.filter fun i ↦ 0 < p i
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := supp.exists_max_image π (pos_filter_nonempty_of_sum_one hp₀ hp₁)
  set p₀ : ℝ := p i₀
  set π₀ : ℝ := π i₀
  have hp₀_pos : 0 < p₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hπ₀_pos : 0 < π₀ := by
    by_contra hle
    push Not at hle
    have hp_supp : ∑ i ∈ supp, p i = 1 :=
      (Finset.sum_filter_of_ne (s := Finset.univ) fun i _ h ↦
        (hp₀ i).lt_of_ne' h).trans hp₁
    have hmean_supp : ∑ i ∈ supp, p i * π i = r :=
      (Finset.sum_filter_of_ne (s := Finset.univ) fun i _ h ↦
        (hp₀ i).lt_of_ne' (left_ne_zero_of_mul h)).trans hmean
    have hobj_supp : ∑ i ∈ supp, p i * cdf (gaussianReal 0 1) (π i) = KFun r V' :=
      (Finset.sum_filter_of_ne (s := Finset.univ) fun i _ h ↦
        (hp₀ i).lt_of_ne' (left_ne_zero_of_mul h)).trans hmin
    have hjensen := strictConvexOn_cdf_gaussianReal_zero_one_Iic.convexOn.map_sum_le
      (fun i _ ↦ hp₀ i) hp_supp (fun i hi ↦ (hi₀_max i hi).trans hle)
    simp only [smul_eq_mul, hmean_supp, hobj_supp] at hjensen
    exact (KFun_lt_stdGaussianCdf r hV'_pos).not_ge hjensen
  set a : ℝ := min (π₀ / 2) (√((V - V') / p₀))
  have ha_pos : 0 < a :=
    lt_min (half_pos hπ₀_pos) (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hlt) hp₀_pos))
  have ha_le1 : a ≤ π₀ / 2 := min_le_left _ _
  have hpa_le : p₀ * a ^ 2 ≤ V - V' := (le_div_iff₀' hp₀_pos).mp <|
    (pow_le_pow_left₀ ha_pos.le (min_le_right _ _) 2).trans_eq
      (Real.sq_sqrt (div_nonneg (sub_pos.mpr hlt).le hp₀_pos.le))
  let q : Fin 4 → ℝ := Fin.snoc (Function.update p i₀ (p₀ / 2)) (p₀ / 2)
  let y : Fin 4 → ℝ := Fin.snoc (Function.update π i₀ (π₀ - a)) (π₀ + a)
  have hq₀ : ∀ j, 0 ≤ q j := Fin.lastCases (half_pos hp₀_pos).le fun i ↦ by
    dsimp only [q]
    rw [Fin.snoc_castSucc]
    by_cases hi : i = i₀
    · subst hi; simp [(half_pos hp₀_pos).le]
    · simp [Function.update_of_ne hi, hp₀ i]
  have hsum_q (g : ℝ → ℝ) :
      ∑ j : Fin 4, q j * g (y j) =
        (∑ i : Fin 3, p i * g (π i)) - p₀ * g π₀ +
          (p₀ / 2) * g (π₀ - a) + (p₀ / 2) * g (π₀ + a) := by
    rw [Fin.sum_univ_castSucc]
    simp only [q, y, Fin.snoc_castSucc, Fin.snoc_last]
    fin_cases i₀ <;> simp [Fin.sum_univ_three, p₀, π₀] <;> ring
  have hq₁ : ∑ j, q j = 1 := by
    have h := hsum_q (fun _ ↦ 1); simp only [mul_one] at h; linarith
  let Q : Measure ℝ := ∑ j : Fin 4, ENNReal.ofReal (q j) • Measure.dirac (y j)
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_finSum_dirac hq₀ hq₁ y
  have hQ_Lp : MemLp id 2 Q := memLp_id_finSum_dirac q y
  have hQ_mean : ∫ x, x ∂Q = r := by
    rw [integral_finSum_dirac hq₀ y (fun x ↦ x), hsum_q (fun x ↦ x)]; linarith
  have hQ_var : Var[id; Q] ≤ V := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp only [id_eq, hQ_mean]
    rw [integral_finSum_dirac hq₀ y (fun x ↦ (x - r) ^ 2), hsum_q (fun x ↦ (x - r) ^ 2)]
    have h_alg :
        (p₀ / 2) * (π₀ - a - r) ^ 2 + (p₀ / 2) * (π₀ + a - r) ^ 2 - p₀ * (π₀ - r) ^ 2 =
          p₀ * a ^ 2 := by ring
    linarith
  have hQ_lt : ∫ x, cdf (gaussianReal 0 1) x ∂Q < KFun r V' := by
    rw [integral_finSum_dirac hq₀ y (cdf (gaussianReal 0 1)), hsum_q (cdf (gaussianReal 0 1)), hmin]
    have hsc := strictConcaveOn_cdf_gaussianReal_zero_one_Ici.2
      (show π₀ - a ∈ Ici (0 : ℝ) from sub_nonneg.mpr (ha_le1.trans (half_le_self hπ₀_pos.le)))
      (show π₀ + a ∈ Ici (0 : ℝ) from add_nonneg hπ₀_pos.le ha_pos.le)
      (by linarith : π₀ - a ≠ π₀ + a) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hsc
    rw [show (1 / 2 : ℝ) * (π₀ - a) + (1 / 2 : ℝ) * (π₀ + a) = π₀ by ring] at hsc
    linarith [mul_lt_mul_of_pos_left hsc hp₀_pos]
  exact (KFun_le_integral hQ_Lp hQ_mean hQ_var).trans_lt hQ_lt

private lemma KFun_lip_left {r₁ r₂ V : ℝ} (hV : 0 ≤ V) :
    |KFun r₁ V - KFun r₂ V| ≤ |r₁ - r₂| := by
  suffices hle : ∀ (a b : ℝ), a ≤ b → KFun b V - KFun a V ≤ (√(2 * Real.pi))⁻¹ * (b - a) by
    have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi]))
    rcases le_total r₁ r₂ with hr | hr
    · rw [abs_sub_comm (KFun r₁ V), abs_of_nonneg (sub_nonneg.mpr (KFun_mono_left hV hr)),
        abs_sub_comm r₁ r₂, abs_of_nonneg (sub_nonneg.mpr hr)]
      exact (hle r₁ r₂ hr).trans (mul_le_of_le_one_left (sub_nonneg.mpr hr) hinv)
    · rw [abs_of_nonneg (sub_nonneg.mpr (KFun_mono_left hV hr)), abs_of_nonneg (sub_nonneg.mpr hr)]
      exact (hle r₂ r₁ hr).trans (mul_le_of_le_one_left (sub_nonneg.mpr hr) hinv)
  intro a b hab
  obtain ⟨p, π, hp₀, hp₁, hmean, hvar, hmin⟩ := exists_threePoint_minimizer_KFun a hV
  let π' : Fin 3 → ℝ := fun i ↦ π i + (b - a)
  have hmean' : ∑ i, p i * π' i = b := by
    simp only [π', mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmean, hp₁, one_mul]; ring
  have hvar' : ∑ i, p i * (π' i - b) ^ 2 ≤ V := by
    simpa only [show ∀ i, π' i - b = π i - a from fun i ↦ by simp only [π']; ring] using hvar
  have hK2 := KFun_le_threePoint hp₀ hp₁ hmean' hvar'
  calc KFun b V - KFun a V
      ≤ (∑ i, p i * cdf (gaussianReal 0 1) (π' i)) - (∑ i, p i * cdf (gaussianReal 0 1) (π i)) := by
        rw [← hmin]; exact sub_le_sub_right hK2 _
    _ = ∑ i, p i * (cdf (gaussianReal 0 1) (π' i) - cdf (gaussianReal 0 1) (π i)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i, p i * ((√(2 * Real.pi))⁻¹ * (b - a)) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left
          (by simpa [π'] using stdGaussianCdf_sub_le (π i) (π' i) (by linarith)) (hp₀ i)
    _ = (√(2 * Real.pi))⁻¹ * (b - a) := by rw [← Finset.sum_mul, hp₁, one_mul]

private lemma continuousOn_KFun_right (r₀ : ℝ) : ContinuousOn (KFun r₀) (Ici 0) := by
  intro V₀ hV₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hright : ∃ δ₁ > 0, ∀ V, V₀ ≤ V → V < V₀ + δ₁ → KFun r₀ V₀ - ε < KFun r₀ V := by
    by_contra hno
    push Not at hno
    choose VSeq hV_ge hV_lt hV_le using fun k : ℕ ↦ hno (1 / ((k : ℝ) + 1)) (by positivity)
    choose pSeq πSeq hp₀ hp₁ hmean hvar hobj using fun k : ℕ ↦
      exists_threePoint_minimizer_KFun r₀ (le_trans hV₀ (hV_ge k))
    have hV_lim : Tendsto VSeq atTop (𝓝 V₀) := by
      have h_ub : Tendsto (fun k : ℕ ↦ V₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 V₀) := by
        have h0 : Tendsto (fun k : ℕ ↦ V₀ + ((k : ℝ) + 1)⁻¹) atTop (𝓝 V₀) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa only [one_div] using h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub
        (Eventually.of_forall hV_ge) (Eventually.of_forall fun k ↦ (hV_lt k).le)
    obtain ⟨p, π, hp₀_l, hp₁_l, hm_l, hv_l, ho_l⟩ := exists_threePoint_limit_of_seq
      tendsto_const_nhds hV_lim tendsto_const_nhds hp₀ hp₁ hmean hvar
      fun k ↦ (hobj k).le.trans (hV_le k)
    linarith [KFun_le_threePoint hp₀_l hp₁_l hm_l hv_l]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hright
  rcases (hV₀ : 0 ≤ V₀).eq_or_lt with rfl | hV₀_pos
  · refine ⟨δ₁, hδ₁_pos, fun V hV hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 : KFun r₀ V ≤ KFun r₀ 0 := KFun_anti_right r₀ le_rfl hV hV
    have h2 : KFun r₀ 0 - ε < KFun r₀ V := hδ₁ V hV (by linarith [(abs_lt.mp hdist).2])
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨p, π, hp₀, hp₁, hmean, hvar, hmin⟩ := exists_threePoint_minimizer_KFun r₀ hV₀_pos.le
    let g : ℝ → ℝ := fun t ↦ ∑ i, p i * cdf (gaussianReal 0 1) (r₀ + t * (π i - r₀))
    have hg_cont : Continuous g := by
      have hterm (i : Fin 3) :
          Continuous (fun t : ℝ ↦ p i * cdf (gaussianReal 0 1) (r₀ + t * (π i - r₀))) :=
        continuous_const.mul (continuous_stdGaussianCdf.comp
          (continuous_const.add (continuous_id.mul continuous_const)))
      rw [show g = fun t ↦ (p 0 * cdf (gaussianReal 0 1) (r₀ + t * (π 0 - r₀)) +
          p 1 * cdf (gaussianReal 0 1) (r₀ + t * (π 1 - r₀))) +
          p 2 * cdf (gaussianReal 0 1) (r₀ + t * (π 2 - r₀)) from
        funext fun t ↦ by simp only [g, Fin.sum_univ_three]]
      convert ((hterm 0).add (hterm 1)).add (hterm 2)
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt ε hε
    let t : ℝ := 1 - min (1 / 2) (η / 2)
    have ht_ge : 1 / 2 ≤ t := by dsimp only [t]; linarith [min_le_left (1 / 2) (η / 2)]
    have ht_lt : t < 1 := by
      dsimp only [t]
      linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hη_pos)]
    have hg_lt : g t < KFun r₀ V₀ + ε := by
      have hdist_t : dist t 1 < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
        dsimp only [t]; linarith [min_le_right (1 / 2) (η / 2)]
      have h1 := hη hdist_t
      rw [show g 1 = KFun r₀ V₀ by simpa [g] using hmin, Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    let δ₂ : ℝ := (1 - t ^ 2) * V₀
    have hδ₂_pos : 0 < δ₂ := mul_pos (sub_pos.mpr (by nlinarith)) hV₀_pos
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun V hV hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total V₀ V with hle | hle
    · have h1 := KFun_anti_right r₀ hV₀ hV hle
      have h2 := hδ₁ V hle (by linarith [(abs_lt.mp hdist).2, min_le_left δ₁ δ₂])
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have h1 := KFun_anti_right r₀ hV hV₀ hle
      let π' : Fin 3 → ℝ := fun i ↦ r₀ + t * (π i - r₀)
      have hmean' : ∑ i, p i * π' i = r₀ := by
        calc ∑ i, p i * π' i = (1 - t) * r₀ * (∑ i, p i) + t * (∑ i, p i * π i) := by
              simp only [π', Finset.mul_sum]; rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = r₀ := by rw [hp₁, hmean]; ring
      have hvar' : ∑ i, p i * (π' i - r₀) ^ 2 ≤ V := by
        have hsq : ∑ i, p i * (π' i - r₀) ^ 2 = t ^ 2 * ∑ i, p i * (π i - r₀) ^ 2 := by
          simp only [π', add_sub_cancel_left, mul_pow, ← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsq]
        have hd2 : V₀ - V < δ₂ := by linarith [(abs_lt.mp hdist).1, min_le_right δ₁ δ₂]
        dsimp only [δ₂] at hd2
        exact (mul_le_mul_of_nonneg_left hvar (sq_nonneg t)).trans (by linarith)
      have h2 : KFun r₀ V ≤ g t := KFun_le_threePoint hp₀ hp₁ hmean' hvar'
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Joint continuity**: `KFun` is jointly continuous on `ℝ × [0, ∞)`. -/
theorem continuousOn_KFun :
    ContinuousOn (Function.uncurry KFun) (univ ×ˢ Ici (0 : ℝ)) := by
  intro ⟨r₀, V₀⟩ ⟨_, hV₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (continuousOn_KFun_right r₀ V₀ hV₀) (ε / 2) (half_pos hε)
  refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ_pos, fun ⟨r, V⟩ ⟨_, hV⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 : |KFun r V - KFun r₀ V| < ε / 2 :=
    (KFun_lip_left hV).trans_lt ((Real.dist_eq r r₀ ▸ hdist.1).trans_le (min_le_left _ _))
  have h2 : |KFun r₀ V - KFun r₀ V₀| < ε / 2 :=
    Real.dist_eq _ _ ▸ hδ hV (hdist.2.trans_le (min_le_right _ _))
  simp only [Function.uncurry_apply_pair, Real.dist_eq]
  linarith [abs_sub_le (KFun r V) (KFun r₀ V) (KFun r₀ V₀)]

/-- **Unique inversion in mean**: for any `0 ≤ V` and `ε ∈ (0, 1)`, there exists a unique `r : ℝ`
such that `KFun r V = ε`. -/
theorem existsUnique_KFun_eq {V ε : ℝ} (hV : 0 ≤ V) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃! r : ℝ, KFun r V = ε := by
  have hcont : Continuous (fun r ↦ KFun r V) :=
    continuousOn_KFun.comp_continuous (continuous_id.prodMk continuous_const) fun r ↦ ⟨trivial, hV⟩
  have hbot : Tendsto (fun r ↦ KFun r V) atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_cdf_atBot (gaussianReal 0 1)) (fun r ↦ (KFun_pos r hV).le) fun r ↦ KFun_le_cdf r hV
  obtain ⟨r₁, hr₁⟩ := (hbot.eventually (Iio_mem_nhds hε.1)).exists
  set δ : ℝ := (1 - ε) / 2
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith [hε.2]
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith [hε.1]
  have htop : Tendsto (fun r ↦ (1 - δ) * cdf (gaussianReal 0 1) (r - √((V + 1) / δ)))
      atTop (𝓝 (1 - δ)) := by
    simpa [sub_eq_add_neg] using tendsto_const_nhds.mul ((tendsto_cdf_atTop (gaussianReal 0 1)).comp
      (tendsto_atTop_add_const_right atTop (-√((V + 1) / δ)) tendsto_id))
  have heps : ε < 1 - δ := by dsimp only [δ]; linarith [hε.2]
  obtain ⟨r₂, hr₂⟩ := (htop.eventually (Ioi_mem_nhds heps)).exists
  have hr₂_le : ε ≤ KFun r₂ V :=
    hr₂.le.trans (le_KFun hV fun _ _ hLp hm hv ↦ lower_bound_of_chebyshev hLp hδ0 hδ1 hm hv)
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨r₁, hr₁.le⟩ ⟨r₂, hr₂_le⟩
  exact ⟨r, hr, fun r' hr' ↦ (strictMono_KFun_left hV).injective (hr'.trans hr.symm)⟩

/-- **Exact-variance discrete minimizer**: for `r : ℝ` and `0 < V`, `KFun r V` is attained by a
discrete probability distribution on `{2, 3}` distinct support points with exact variance `V`. -/
theorem exists_two_or_three_point_minimizer_KFun (r : ℝ) {V : ℝ} (hV : 0 < V) :
    ∃ p π : Fin 3 → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i * π i = r ∧
      ∑ i, p i * (π i - r) ^ 2 = V ∧
      2 ≤ ((Finset.univ.filter fun i ↦ 0 < p i).image π).card ∧
      ((Finset.univ.filter fun i ↦ 0 < p i).image π).card ≤ 3 ∧
      ∑ i, p i * cdf (gaussianReal 0 1) (π i) = KFun r V := by
  obtain ⟨p, π, hp₀, hp₁, hmean, hvar, hmin⟩ := exists_threePoint_minimizer_KFun r hV.le
  set V' : ℝ := ∑ i, p i * (π i - r) ^ 2
  have hV'0 : 0 ≤ V' := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp₀ i) (sq_nonneg _)
  have hV'_eq : V' = V := by
    by_contra hne
    have hle : KFun r V' ≤ KFun r V := by
      rw [← hmin]; exact KFun_le_threePoint hp₀ hp₁ hmean le_rfl
    exact hle.not_gt (strictAnti_KFun_right r hV'0 hV.le (lt_of_le_of_ne hvar hne))
  exact ⟨p, π, hp₀, hp₁, hmean, hV'_eq,
    two_le_card_support_of_minimizer_KFun hV hp₀ hp₁ hmean hmin,
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_eq (Fintype.card_fin 3), hmin⟩

end Papers.arxiv_2501_10953
