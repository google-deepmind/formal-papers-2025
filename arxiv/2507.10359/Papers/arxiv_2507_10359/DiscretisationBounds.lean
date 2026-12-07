module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Laville, Théo Bertrand, "Dynamic
   off-the-grid untangling of curves by Riemannian metric", arXiv:2507.10359,
   https://arxiv.org/abs/2507.10359. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2507_10359.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.MeasureTheory.Function.CurveAction.Polygonal
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Curve Discretisation Operators and Action Contraction Bounds (`arXiv:2507.10359`)

Formalization of the Section 4 curve discretisation operators (polygonal, Bézier, and piecewise
geodesic), their `L²` action contraction bounds, uniform convergence, Riemannian specialization,
and the non-constant Reeds–Shepp metric counterexample, using standard Lean axioms only.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval Manifold NNReal

namespace Papers.arxiv_2507_10359

/-! ### Auxiliary grid and measure helpers -/

private lemma grid_div_mem_Icc (k : ℕ) (i : Fin (k + 1)) :
    ((i : ℝ) / (k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)) (Nat.cast_nonneg _)⟩

private lemma grid_step_mul_eq {k : ℕ} (hk : 0 < k) :
    (0 : ℝ) + (k : ℝ) * (1 / (k : ℝ)) = 1 := by
  rw [zero_add, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk))]

private lemma ae_Ioo_restrict_Ioc {a b : ℝ} :
    Set.Ioo a b ∈ ae (volume.restrict (Set.Ioc a b)) := by
  rw [mem_ae_iff, Measure.restrict_apply' measurableSet_Ioc]
  refine measure_mono_null (fun x ⟨h1, h2, h3⟩ ↦ ?_) (measure_singleton b)
  by_contra hne; exact h1 ⟨h2, lt_of_le_of_ne h3 hne⟩

private lemma discrete_action_term_eq {X : Type*} [PseudoMetricSpace X]
    {k : ℕ} (hk : 0 < k) (x y : X) :
    ENNReal.ofReal ((k : ℝ) * dist x y ^ 2) =
      edist x y ^ (2 : ℝ) * ENNReal.ofReal (1 / (k : ℝ)) ^ (1 - (2 : ℝ)) := by
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num), Real.rpow_two,
    show (1 : ℝ) - 2 = -1 by norm_num, ENNReal.rpow_neg_one,
    ← ENNReal.ofReal_inv_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr hk)), one_div, inv_inv,
    ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

private lemma exists_gridCell {k : ℕ} (hk : 0 < k) (t : unitInterval) :
    ∃ j : ℕ, j < k ∧ (j : ℝ) / (k : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let j := min (Nat.floor ((k : ℝ) * (t : ℝ))) (k - 1)
  refine ⟨j, lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk Nat.one_pos),
    (div_le_iff₀ hk_pos).mpr <| by
      linarith [Nat.floor_le (mul_nonneg hk_pos.le t.2.1),
        (Nat.cast_le.mpr (Nat.min_le_left _ _) : (j : ℝ) ≤ _)],
    (le_div_iff₀ hk_pos).mpr ?_⟩
  by_cases hle : Nat.floor ((k : ℝ) * (t : ℝ)) ≤ k - 1
  · rw [show j = Nat.floor ((k : ℝ) * (t : ℝ)) from Nat.min_eq_left hle, Nat.cast_add, Nat.cast_one]
    linarith [Nat.lt_floor_add_one ((k : ℝ) * (t : ℝ))]
  · have hj1 : j + 1 = k := by have : j = k - 1 := Nat.min_eq_right (le_of_not_ge hle); omega
    rw [hj1]; nlinarith [t.2.2]

private lemma cell_param_mem_Icc {k j : ℕ} (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Set.Icc ((j : ℝ) / (k : ℝ)) (((j + 1 : ℕ) : ℝ) / (k : ℝ))) :
    (k : ℝ) * (t - (j : ℝ) / (k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨mul_nonneg hk_pos.le (sub_nonneg.mpr ht.1), ?_⟩
  have hle := (le_div_iff₀ hk_pos).mp ht.2
  rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hk_pos)]
  rw [Nat.cast_add, Nat.cast_one] at hle; linarith

private def padControl {E : Type*} (k : ℕ) (c : Fin (k + 1) → E) : ℕ → E :=
  fun i ↦ c ⟨min i k, Nat.lt_succ_of_le (Nat.min_le_right i k)⟩

private lemma padControl_eq_of_le {E : Type*} {k i : ℕ} (hi : i ≤ k) (c : Fin (k + 1) → E) :
    padControl k c i = c ⟨i, Nat.lt_succ_of_le hi⟩ := by
  simp [padControl, Nat.min_eq_left hi]

/-! ### Grid sampling operator -/

/-- Uniform grid sampling `S_k(γ)_i = γ(i / k)` for `i ∈ {0, ..., k}`. -/
def sampleCurve {X : Type*} [TopologicalSpace X] (k : ℕ) (γ : CurveSpace X) :
    Fin (k + 1) → X :=
  fun i ↦ extendCurve γ ((i : ℝ) / (k : ℝ))

@[simp]
theorem sampleCurve_apply {X : Type*} [TopologicalSpace X] (k : ℕ) (γ : CurveSpace X)
    (i : Fin (k + 1)) : sampleCurve k γ i = extendCurve γ ((i : ℝ) / (k : ℝ)) := by rfl

theorem sampleCurve_eq_evalAt {X : Type*} [TopologicalSpace X] (k : ℕ) (γ : CurveSpace X)
    (i : Fin (k + 1)) : sampleCurve k γ i = evalAt (bernstein.z i) γ := by
  rw [sampleCurve_apply, extendCurve_of_mem γ (grid_div_mem_Icc k i), evalAt_apply]; rfl

theorem continuous_sampleCurve {X : Type*} [TopologicalSpace X] (k : ℕ) :
    Continuous (sampleCurve (X := X) k) :=
  continuous_pi fun i ↦ by
    simpa only [sampleCurve_eq_evalAt] using continuous_evalAt (X := X) (bernstein.z i)

theorem measurable_sampleCurve {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (k : ℕ) : Measurable (sampleCurve (X := X) k) :=
  measurable_pi_iff.mpr fun i ↦ by
    simpa only [sampleCurve_eq_evalAt] using measurable_evalAt (X := X) (bernstein.z i)

/-! ### Piecewise geodesic discretisation -/

section PiecewiseGeodesic

variable {X : Type*} [MetricSpace X]

private def piecewiseGeodesicFun (seg : X → X → (ℝ → X))
    (k : ℕ) (hk : 0 < k) (c : Fin (k + 1) → X) (t : ℝ) : X :=
  let j := min (Nat.floor ((k : ℝ) * t)) (k - 1)
  have hj : j < k := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk Nat.one_pos)
  seg (c ⟨j, Nat.lt_succ_of_lt hj⟩) (c ⟨j + 1, Nat.succ_lt_succ hj⟩)
    ((k : ℝ) * (t - (j : ℝ) / (k : ℝ)))

private lemma piecewiseGeodesicFun_eq_on_cell {seg : X → X → (ℝ → X)}
    (hseg : ∀ x y, TauCeti.IsGeodesicSegment (seg x y) x y) {k : ℕ} (hk : 0 < k)
    (c : Fin (k + 1) → X) {j : ℕ} (hj : j < k)
    {t : ℝ} (ht : t ∈ Set.Icc ((j : ℝ) / (k : ℝ)) (((j + 1 : ℕ) : ℝ) / (k : ℝ))) :
    piecewiseGeodesicFun seg k hk c t =
      seg (c ⟨j, Nat.lt_succ_of_lt hj⟩) (c ⟨j + 1, Nat.succ_lt_succ hj⟩)
        ((k : ℝ) * (t - (j : ℝ) / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hlo : (j : ℝ) ≤ (k : ℝ) * t := by have := (div_le_iff₀ hk_pos).mp ht.1; linarith
  have hhi : (k : ℝ) * t ≤ ((j + 1 : ℕ) : ℝ) := by have := (le_div_iff₀ hk_pos).mp ht.2; linarith
  rcases lt_or_eq_of_le hhi with hlt | heq
  · have hfl : Nat.floor ((k : ℝ) * t) = j :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) hlo)).mpr
        ⟨hlo, by simpa [Nat.cast_add, Nat.cast_one] using hlt⟩
    simp only [piecewiseGeodesicFun, hfl, Nat.min_eq_left (Nat.le_sub_one_of_lt hj)]
  · have hfl : Nat.floor ((k : ℝ) * t) = j + 1 := by rw [heq, Nat.floor_natCast]
    by_cases hjk : j + 1 = k
    · have hmin : min (Nat.floor ((k : ℝ) * t)) (k - 1) = j := by rw [hfl, hjk]; omega
      simp only [piecewiseGeodesicFun, hmin]
    · have ht_eq : t = ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by field_simp [hk0]; linarith
      simp only [piecewiseGeodesicFun, hfl,
        Nat.min_eq_left (Nat.le_sub_one_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt hj) hjk)),
        show (k : ℝ) * (t - ((j + 1 : ℕ) : ℝ) / (k : ℝ)) = 0 by rw [ht_eq, sub_self, mul_zero],
        show (k : ℝ) * (t - (j : ℝ) / (k : ℝ)) = 1 by
          rw [ht_eq, Nat.cast_add, Nat.cast_one]; field_simp [hk0]; ring,
        (hseg _ _).source, (hseg _ _).target]

private lemma continuousOn_piecewiseGeodesicFun {seg : X → X → (ℝ → X)}
    (hseg : ∀ x y, TauCeti.IsGeodesicSegment (seg x y) x y) {k : ℕ} (hk : 0 < k)
    (c : Fin (k + 1) → X) : ContinuousOn (piecewiseGeodesicFun seg k hk c) (Set.Icc 0 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hprefix : ∀ n ≤ k,
      ContinuousOn (piecewiseGeodesicFun seg k hk c) (Set.Icc 0 ((n : ℝ) / (k : ℝ))) := by
    intro n hn; induction n with
    | zero => simp only [Nat.cast_zero, zero_div, Set.Icc_self]; exact continuousOn_singleton _ _
    | succ n ih =>
      have hn_lt : n < k := Nat.lt_of_succ_le hn
      rw [← Set.Icc_union_Icc_eq_Icc (div_nonneg (Nat.cast_nonneg n) hk_pos.le)
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hk_pos.le)]
      refine (ih hn_lt.le).union_of_isClosed (ContinuousOn.congr
        ((hseg _ _).continuousOn.comp (by fun_prop : Continuous fun t : ℝ ↦
            (k : ℝ) * (t - (n : ℝ) / (k : ℝ))).continuousOn fun _ ht ↦ cell_param_mem_Icc hk ht)
        (fun _ ht ↦ piecewiseGeodesicFun_eq_on_cell hseg hk c hn_lt ht)) isClosed_Icc isClosed_Icc
  simpa [div_self (ne_of_gt hk_pos)] using hprefix k le_rfl

/-- Piecewise minimizing geodesic interpolation on the uniform grid `{i / k}_{i=0}^k` in a metric
space `X`. -/
def piecewiseGeodesic (seg : X → X → (ℝ → X))
    (hseg : ∀ x y, TauCeti.IsGeodesicSegment (seg x y) x y)
    (k : ℕ) (hk : 0 < k) (c : Fin (k + 1) → X) : CurveSpace X where
  toFun t := piecewiseGeodesicFun seg k hk c t
  continuous_toFun :=
    (continuousOn_piecewiseGeodesicFun hseg hk c).comp_continuous continuous_subtype_val
      fun t ↦ t.2

theorem piecewiseGeodesic_eq_on_cell (seg : X → X → (ℝ → X))
    (hseg : ∀ x y, TauCeti.IsGeodesicSegment (seg x y) x y) {k : ℕ} (hk : 0 < k)
    (c : Fin (k + 1) → X) {j : ℕ} (hj : j < k) {t : unitInterval}
    (hlo : (j : ℝ) / (k : ℝ) ≤ (t : ℝ)) (hhi : (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ)) :
    piecewiseGeodesic seg hseg k hk c t =
      seg (c ⟨j, Nat.lt_succ_of_lt hj⟩) (c ⟨j + 1, Nat.succ_lt_succ hj⟩)
        ((k : ℝ) * ((t : ℝ) - (j : ℝ) / (k : ℝ))) :=
  piecewiseGeodesicFun_eq_on_cell hseg hk c hj ⟨hlo, hhi⟩

/-- Grid interpolation property: sampling a piecewise geodesic curve at its grid nodes recovers its
control points. -/
theorem sampleCurve_piecewiseGeodesic (seg : X → X → (ℝ → X))
    (hseg : ∀ x y, TauCeti.IsGeodesicSegment (seg x y) x y)
    (k : ℕ) (hk : 0 < k) (c : Fin (k + 1) → X) :
    sampleCurve k (piecewiseGeodesic seg hseg k hk c) = c := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  ext i; rw [sampleCurve_apply, extendCurve_of_mem _ (grid_div_mem_Icc k i)]
  by_cases hi : i.1 < k
  · rw [piecewiseGeodesic_eq_on_cell seg hseg hk c hi le_rfl
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.1) hk_pos.le)]
    simp only [sub_self, mul_zero, (hseg _ _).source]
  · have hik : i.1 = k := by omega
    rw [piecewiseGeodesic_eq_on_cell seg hseg hk c (Nat.sub_lt hk Nat.one_pos)
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k - 1 ≤ i.1)) hk_pos.le)
      (by simp [hik, Nat.sub_add_cancel hk]),
      show (k : ℝ) * ((i : ℝ) / (k : ℝ) - ((k - 1 : ℕ) : ℝ) / (k : ℝ)) = 1 by
        have hne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        rw [hik, Nat.cast_sub hk, Nat.cast_one]; field_simp [hne]; ring,
      (hseg _ _).target]
    exact congrArg c (Fin.ext (by change k - 1 + 1 = i.1; omega))

/-- Action contraction for piecewise geodesic discretisation: replacing a curve by its piecewise
geodesic interpolation on a uniform grid never increases the `L²` action weight. -/
theorem actionWeight_piecewiseGeodesic_le (seg : X → X → (ℝ → X))
    (hseg : ∀ x y, TauCeti.IsGeodesicSegment (seg x y) x y)
    (α β : ℝ≥0∞) {k : ℕ} (hk : 0 < k) (γ : CurveSpace X) :
    actionWeight α β (piecewiseGeodesic seg hseg k hk (sampleCurve k γ)) ≤ actionWeight α β γ := by
  by_cases hγ : AbsolutelyContinuousOnInterval (extendCurve γ) 0 1
  · set c := sampleCurve k γ; set P := piecewiseGeodesic seg hseg k hk c; set h : ℝ := 1 / (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have h1 : (0 : ℝ) + (k : ℝ) * h = 1 := grid_step_mul_eq hk
    have hcell_dist : ∀ (j : ℕ) (hj : j < k),
        ∀ s ∈ Set.Icc ((j : ℝ) / (k : ℝ)) (((j + 1 : ℕ) : ℝ) / (k : ℝ)),
        ∀ u ∈ Set.Icc ((j : ℝ) / (k : ℝ)) (((j + 1 : ℕ) : ℝ) / (k : ℝ)),
          dist (extendCurve P s) (extendCurve P u) = |s - u| * ((k : ℝ) *
            dist (c ⟨j, Nat.lt_succ_of_lt hj⟩) (c ⟨j + 1, Nat.succ_lt_succ hj⟩)) := by
      intro j hj s hs u hu
      have hsub : Set.Icc ((j : ℝ) / (k : ℝ)) (((j + 1 : ℕ) : ℝ) / (k : ℝ)) ⊆ Set.Icc 0 1 :=
        Set.Icc_subset_Icc (div_nonneg (Nat.cast_nonneg j) hk_pos.le)
          (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt hj) hk_pos.le)
      rw [extendCurve_of_mem P (hsub hs), extendCurve_of_mem P (hsub hu),
        piecewiseGeodesic_eq_on_cell seg hseg hk c hj hs.1 hs.2,
        piecewiseGeodesic_eq_on_cell seg hseg hk c hj hu.1 hu.2,
        (hseg _ _).dist_eq _ (cell_param_mem_Icc hk hs) _ (cell_param_mem_Icc hk hu),
        show (k : ℝ) * (s - (j : ℝ) / (k : ℝ)) - (k : ℝ) * (u - (j : ℝ) / (k : ℝ)) =
          (k : ℝ) * (s - u) by ring, abs_mul, abs_of_pos hk_pos]; ring
    have hP_ac : AbsolutelyContinuousOnInterval (extendCurve P) 0 1 := by
      simpa [div_self hk0] using AbsolutelyContinuousOnInterval.of_subdivision (γ := extendCurve P)
        (s := fun i : Fin (k + 1) ↦ (i : ℝ) / (k : ℝ)) fun j ↦
          TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
            (m := fun _ ↦ ENNReal.ofReal ((k : ℝ) *
              dist (c ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) (c ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩)))
            (by rw [setLIntegral_const, Real.volume_uIoc]
                exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
            (fun s hs u hu ↦ by
              rw [uIcc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.1)
                hk_pos.le)] at hs hu; simp only [Fin.val_castSucc, Fin.val_succ] at hs hu
              rw [edist_dist, hcell_dist j.1 j.isLt s hs u hu, setLIntegral_const,
                Real.volume_uIoc, ENNReal.ofReal_mul (abs_nonneg _), mul_comm, abs_sub_comm])
    rw [actionWeight_of_ac α β hP_ac, actionWeight_of_ac α β hγ]; gcongr
    have hsplit := TauCeti.curveAction_eq_sum_range (p := 2) (extendCurve P) 0 h k
    have hsum := TauCeti.sum_edist_rpow_mul_rpow_one_sub_le_curveAction (p := 2)
      (one_div_pos.mpr hk_pos) (by norm_num)
      (by rwa [h1] : AbsolutelyContinuousOnInterval (extendCurve γ) 0 (0 + (k : ℝ) * h))
    rw [h1] at hsplit hsum; rw [hsplit]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj ↦ ?_)) hsum
    have hj_lt : j < k := Finset.mem_range.mp hj
    set d := (k : ℝ) * dist (c ⟨j, Nat.lt_succ_of_lt hj_lt⟩) (c ⟨j + 1, Nat.succ_lt_succ hj_lt⟩)
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc ((j : ℝ) / (k : ℝ))
        (((j + 1 : ℕ) : ℝ) / (k : ℝ)))),
        TauCeti.metricDerivative (extendCurve P) t ^ (2 : ℝ) = ENNReal.ofReal d ^ (2 : ℝ) := by
      filter_upwards [ae_Ioo_restrict_Ioc] with t ht
      congr 1; refine TauCeti.metricDerivative_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2), self_mem_nhdsWithin] with
        s hs hst
      symm; rw [edist_dist, hcell_dist j hj_lt s (Ioo_subset_Icc_self hs) t
          (Ioo_subset_Icc_self ht), edist_dist, Real.dist_eq, ENNReal.ofReal_mul (abs_nonneg _),
        mul_comm, ENNReal.mul_div_cancel_right
          (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hst))).ne' ENNReal.ofReal_ne_top]
    rw [TauCeti.curveAction_def, show (0 : ℝ) + (j : ℝ) * h = (j : ℝ) / (k : ℝ) by ring,
      show (0 : ℝ) + ((j : ℝ) + 1) * h = ((j + 1 : ℕ) : ℝ) / (k : ℝ) by
        rw [Nat.cast_add, Nat.cast_one]; ring,
      uIoc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hk_pos.le),
      lintegral_congr_ae hae, setLIntegral_const, Real.volume_Ioc,
      show ((j + 1 : ℕ) : ℝ) / (k : ℝ) - (j : ℝ) / (k : ℝ) = h by
        rw [Nat.cast_add, Nat.cast_one]; ring,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hk_pos.le dist_nonneg) (by norm_num),
      Real.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg d),
      show d ^ 2 * h = (k : ℝ) *
          dist (c ⟨j, Nat.lt_succ_of_lt hj_lt⟩) (c ⟨j + 1, Nat.succ_lt_succ hj_lt⟩) ^ 2 by
        simp only [d, h]; field_simp [hk0],
      discrete_action_term_eq hk]; rfl
  · rw [actionWeight_of_not_ac α β hγ]; exact le_top

/-- Uniform convergence of piecewise geodesic discretisations as the grid size tends to infinity.
-/
theorem tendsto_piecewiseGeodesic_sampleCurve (seg : X → X → (ℝ → X))
    (hseg : ∀ x y, TauCeti.IsGeodesicSegment (seg x y) x y)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) (hk_pos : ∀ n, 0 < k n) (γ : CurveSpace X) :
    Tendsto (fun n ↦ piecewiseGeodesic seg hseg (k n) (hk_pos n) (sampleCurve (k n) γ))
      atTop (𝓝 γ) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδγ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hk_top (Nat.floor (1 / δ) + 1)
  refine ⟨N, fun n hn ↦ (ContinuousMap.dist_lt_iff hε).mpr fun t ↦ ?_⟩
  have hkn : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (hk_pos n)
  have hinv_lt : 1 / (k n : ℝ) < δ := (div_lt_iff₀ hkn).mpr <| by
    have hlt := lt_of_lt_of_le (Nat.lt_floor_add_one (1 / δ))
      (by exact_mod_cast hN n hn : (Nat.floor (1 / δ) + 1 : ℝ) ≤ (k n : ℝ))
    rwa [div_lt_iff₀ hδ, mul_comm] at hlt
  obtain ⟨j, hj_lt, hj_lo, hj_hi⟩ := exists_gridCell (hk_pos n) t
  set x₀ : unitInterval := ⟨(j : ℝ) / (k n : ℝ),
    grid_div_mem_Icc (k n) ⟨j, Nat.lt_succ_of_lt hj_lt⟩⟩
  set x₁ : unitInterval := ⟨((j + 1 : ℕ) : ℝ) / (k n : ℝ),
    grid_div_mem_Icc (k n) ⟨j + 1, Nat.succ_lt_succ hj_lt⟩⟩
  have hθ := cell_param_mem_Icc (hk_pos n) ⟨hj_lo, hj_hi⟩
  have hdiff : ((j + 1 : ℕ) : ℝ) / (k n : ℝ) - (j : ℝ) / (k n : ℝ) = 1 / (k n : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  have hdx01 : dist x₀ x₁ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by linarith [one_div_pos.mpr hkn]))]
    simpa only [x₀, x₁, hdiff] using hinv_lt
  have hdx0t : dist x₀ t < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hj_lo)]; linarith
  rw [piecewiseGeodesic_eq_on_cell seg hseg (hk_pos n) (sampleCurve (k n) γ) hj_lt hj_lo hj_hi,
    sampleCurve_apply, sampleCurve_apply, extendCurve_of_mem γ x₀.2, extendCurve_of_mem γ x₁.2]
  have hseg_le : dist (seg (γ x₀) (γ x₁) ((k n : ℝ) * ((t : ℝ) - (j : ℝ) / (k n : ℝ)))) (γ x₀) ≤
      dist (γ x₀) (γ x₁) := by
    rw [dist_comm, (hseg (γ x₀) (γ x₁)).dist_source_apply hθ]
    exact mul_le_of_le_one_left dist_nonneg hθ.2
  linarith [dist_triangle (seg (γ x₀) (γ x₁) ((k n : ℝ) * ((t : ℝ) - (j : ℝ) / (k n : ℝ))))
    (γ x₀) (γ t), hδγ hdx01, hδγ hdx0t]

end PiecewiseGeodesic

/-! ### Riemannian specialization of piecewise geodesic discretisation -/

section Riemannian

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- A minimizing radial geodesic `t ↦ exp_p(t • v)` on a smooth Riemannian manifold is a metric
geodesic segment from `p` to `exp_p(v)`. -/
theorem isGeodesicSegment_riemannianExp_smul {p : M} {v : TangentSpace I p}
    (hmin : ‖v‖ ≤ dist p (riemannianExp I M p v)) :
    TauCeti.IsGeodesicSegment (fun t : ℝ ↦ riemannianExp I M p (t • v))
      p (riemannianExp I M p v) := by
  rw [show (fun t : ℝ ↦ riemannianExp I M p (t • v)) = maximalGeodesic I M p v from
    funext fun t ↦ riemannianExp_smul p v t]
  exact isGeodesicSegment_maximalGeodesic hmin

/-- Inside a normal ball centered at `p`, `t ↦ exp_p(t • log_p(q))` is a minimizing metric geodesic
segment from `p` to `q`. -/
theorem isGeodesicSegment_riemannianExp_riemannianLog {p q : M} {U : Set (TangentSpace I p)}
    {r : ℝ} (hU : IsNormalDomain I M p U) (hball : Metric.ball 0 r ⊆ U)
    (hq : q ∈ riemannianExp I M p '' Metric.ball 0 r) :
    TauCeti.IsGeodesicSegment (fun t : ℝ ↦ riemannianExp I M p (t • riemannianLog I M p U q))
      p q := by
  obtain ⟨v, hv, rfl⟩ := hq
  rw [hU.riemannianLog_riemannianExp (hball hv)]
  exact isGeodesicSegment_riemannianExp_smul
    (le_of_eq (hU.dist_riemannianExp_eq_of_mem_ball hball hv).symm)

/-- Specialization of `piecewiseGeodesic` to a Riemannian manifold: each cell agrees literally with
`exp_{c_j}(k (t - j / k) • v(c_j, c_{j+1}))`, where `v(x, y) = log_x(y)` on any normal ball. -/
theorem piecewiseGeodesic_riemannianExp_eq (v : ∀ x : M, M → TangentSpace I x)
    (hv_exp : ∀ x y, riemannianExp I M x (v x y) = y)
    (hv_min : ∀ x y, ‖v x y‖ ≤ dist x y) {k : ℕ} (hk : 0 < k) (c : Fin (k + 1) → M)
    {j : ℕ} (hj : j < k) {t : unitInterval} (hlo : (j : ℝ) / (k : ℝ) ≤ (t : ℝ))
    (hhi : (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ)) :
    piecewiseGeodesic (fun x y s ↦ riemannianExp I M x (s • v x y))
      (fun x y ↦ by
        have h := isGeodesicSegment_riemannianExp_smul (p := x) (v := v x y)
          (by rw [hv_exp x y]; exact hv_min x y)
        rwa [hv_exp x y] at h) k hk c t =
      riemannianExp I M (c ⟨j, Nat.lt_succ_of_lt hj⟩)
        (((k : ℝ) * ((t : ℝ) - (j : ℝ) / (k : ℝ))) •
          v (c ⟨j, Nat.lt_succ_of_lt hj⟩) (c ⟨j + 1, Nat.succ_lt_succ hj⟩)) :=
  piecewiseGeodesic_eq_on_cell _ _ hk c hj hlo hhi

end Riemannian

/-! ### Polygonal and Bézier discretisations in real normed spaces -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Piecewise linear (polygonal) interpolation on the uniform grid `{i / k}_{i=0}^k` in a real
normed space `E`. -/
def polygonalCurve (k : ℕ) (_hk : 0 < k) (c : Fin (k + 1) → E) : CurveSpace E where
  toFun t := TauCeti.polygonalInterpolation 0 (1 / (k : ℝ)) k (padControl k c) t
  continuous_toFun :=
    (TauCeti.continuous_polygonalInterpolation 0 (1 / (k : ℝ)) k).comp
      (continuous_const.prodMk continuous_subtype_val)

@[simp]
theorem polygonalCurve_apply (k : ℕ) (hk : 0 < k) (c : Fin (k + 1) → E) (t : unitInterval) :
    polygonalCurve k hk c t =
      TauCeti.polygonalInterpolation 0 (1 / (k : ℝ)) k
        (fun i ↦ c ⟨min i k, Nat.lt_succ_of_le (Nat.min_le_right i k)⟩) t := by rfl

theorem continuous_polygonalCurve (k : ℕ) (hk : 0 < k) :
    Continuous (polygonalCurve (E := E) k hk) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    (TauCeti.continuous_polygonalInterpolation 0 (1 / (k : ℝ)) k).comp
      ((continuous_pi fun i ↦
        (continuous_apply (⟨min i k, Nat.lt_succ_of_le (Nat.min_le_right i k)⟩ : Fin (k + 1))).comp
          (continuous_fst (X := Fin (k + 1) → E) (Y := unitInterval))).prodMk
        (continuous_subtype_val.comp continuous_snd))

private lemma polygonalCurve_eq_piecewiseGeodesic {k : ℕ} (hk : 0 < k) (c : Fin (k + 1) → E) :
    polygonalCurve k hk c =
      piecewiseGeodesic (fun x y ↦ AffineMap.lineMap x y) TauCeti.isGeodesicSegment_lineMap
        k hk c := by
  ext t; obtain ⟨j, hj_lt, hj_lo, hj_hi⟩ := exists_gridCell hk t
  have h1 : (0 : ℝ) + (j : ℝ) * (1 / (k : ℝ)) = (j : ℝ) / (k : ℝ) := by ring
  have h2 : (0 : ℝ) + ((j : ℝ) + 1) * (1 / (k : ℝ)) = ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  rw [polygonalCurve_apply, piecewiseGeodesic_eq_on_cell _ _ hk c hj_lt hj_lo hj_hi]
  change TauCeti.polygonalInterpolation 0 (1 / (k : ℝ)) k (padControl k c) t = _
  rw [TauCeti.polygonalInterpolation_eq_of_mem_Icc _ (one_div_pos.mpr (Nat.cast_pos.mpr hk))
      hj_lt ⟨h1.symm ▸ hj_lo, h2.symm ▸ hj_hi⟩,
    padControl_eq_of_le hj_lt.le, padControl_eq_of_le (Nat.succ_le_of_lt hj_lt), h1,
    AffineMap.lineMap_apply_module,
    show ((t : ℝ) - (j : ℝ) / (k : ℝ)) / (1 / (k : ℝ)) =
      (k : ℝ) * ((t : ℝ) - (j : ℝ) / (k : ℝ)) by rw [div_div_eq_mul_div, div_one, mul_comm] ]
  change c ⟨j, _⟩ + ((k : ℝ) * ((t : ℝ) - (j : ℝ) / (k : ℝ))) • (c ⟨j + 1, _⟩ - c ⟨j, _⟩) = _
  module

/-- Projection property: sampling a polygonal curve at its grid nodes recovers its control points.
-/
theorem sampleCurve_polygonalCurve (k : ℕ) (hk : 0 < k) (c : Fin (k + 1) → E) :
    sampleCurve k (polygonalCurve k hk c) = c := by
  rw [polygonalCurve_eq_piecewiseGeodesic]
  exact sampleCurve_piecewiseGeodesic _ TauCeti.isGeodesicSegment_lineMap k hk c

/-- Action contraction for polygonal discretisation: the `L²` action weight never increases under
uniform piecewise linear interpolation. -/
theorem actionWeight_polygonal_le (α β : ℝ≥0∞) {k : ℕ} (hk : 0 < k) (γ : CurveSpace E) :
    actionWeight α β (polygonalCurve k hk (sampleCurve k γ)) ≤ actionWeight α β γ := by
  rw [polygonalCurve_eq_piecewiseGeodesic]
  exact actionWeight_piecewiseGeodesic_le _ TauCeti.isGeodesicSegment_lineMap α β hk γ

/-- Uniform convergence of polygonal discretisations as the grid size tends to infinity. -/
theorem tendsto_polygonalCurve_sampleCurve {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_pos : ∀ n, 0 < k n) (γ : CurveSpace E) :
    Tendsto (fun n ↦ polygonalCurve (k n) (hk_pos n) (sampleCurve (k n) γ)) atTop (𝓝 γ) := by
  simp_rw [polygonalCurve_eq_piecewiseGeodesic]
  exact tendsto_piecewiseGeodesic_sampleCurve _ TauCeti.isGeodesicSegment_lineMap hk_top hk_pos γ

/-- Degree-`m` Bézier curve `t ↦ ∑ i, B_{m,i}(t) • c_i` in a real normed space `E`. -/
def bezierCurve (m : ℕ) (c : Fin (m + 1) → E) : CurveSpace E where
  toFun t := ∑ i : Fin (m + 1), bernstein m i t • c i
  continuous_toFun := by fun_prop

@[simp]
theorem bezierCurve_apply (m : ℕ) (c : Fin (m + 1) → E) (t : unitInterval) :
    bezierCurve m c t = ∑ i : Fin (m + 1), bernstein m i t • c i := by rfl

theorem bezierCurve_sampleCurve_eq_bernsteinApproximation (m : ℕ) (γ : CurveSpace E) :
    bezierCurve m (sampleCurve m γ) = bernsteinApproximation m γ := by
  ext t; rw [bezierCurve_apply, bernsteinApproximation.apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sampleCurve_eq_evalAt, evalAt_apply]

theorem continuous_bezierCurve (m : ℕ) : Continuous (bezierCurve (E := E) m) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| by
    change Continuous fun p : (Fin (m + 1) → E) × unitInterval ↦
      ∑ i : Fin (m + 1), bernstein m i p.2 • p.1 i
    fun_prop

private def bernBasis (m k : ℕ) (t : ℝ) : ℝ := (m.choose k : ℝ) * t ^ k * (1 - t) ^ (m - k)

private lemma hasDerivAt_one_sub_pow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) ^ n) ((n : ℝ) * (1 - t) ^ (n - 1) * (-1)) t :=
  (hasDerivAt_pow n (1 - t)).comp t (by simpa using (hasDerivAt_id t).const_sub (1 : ℝ))

/-- Derivative of a degree-`m` Bézier polynomial (`m ≥ 1`), expressed as `m` times a degree-`m - 1`
Bézier polynomial of forward differences of control points. -/
theorem hasDerivAt_bezierPoly {m : ℕ} (hm : 1 ≤ m) (c : Fin (m + 1) → E) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℝ) * s ^ k * (1 - s) ^ (m - k)) •
            c ⟨min k m, Nat.lt_succ_of_le (Nat.min_le_right k m)⟩)
      (∑ k ∈ Finset.range m,
        (((m - 1).choose k : ℝ) * t ^ k * (1 - t) ^ (m - 1 - k)) •
          ((m : ℝ) • (c ⟨min (k + 1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ -
            c ⟨min k m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩))) t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 2), bernBasis (n + 1) k s • padControl (n + 1) c k)
      (∑ k ∈ Finset.range (n + 2),
        ((((n + 1).choose k : ℝ) * (k : ℝ) * t ^ (k - 1) * (1 - t) ^ (n + 1 - k)) •
            padControl (n + 1) c k -
          (((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ) * t ^ k *
              (1 - t) ^ (n + 1 - k - 1)) • padControl (n + 1) c k)) t :=
    HasDerivAt.fun_sum fun k _ ↦ by
      have h' := ((hasDerivAt_pow k t).mul (hasDerivAt_one_sub_pow (n + 1 - k) t)).const_mul
        ((n + 1).choose k : ℝ)
      have hb : HasDerivAt (bernBasis (n + 1) k)
          (((n + 1).choose k : ℝ) * (k : ℝ) * t ^ (k - 1) * (1 - t) ^ (n + 1 - k) -
            ((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ) * t ^ k *
              (1 - t) ^ (n + 1 - k - 1)) t := by
        convert h' using 1
        · ext s; simp [bernBasis, mul_assoc]
        · ring
      simpa only [sub_smul] using hb.smul_const (padControl (n + 1) c k)
  convert hsum using 1
  · simp only [bernBasis, padControl]
  · rw [Finset.sum_sub_distrib, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ (n + 1)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_smul, add_zero, Nat.sub_self,
      ← Finset.sum_sub_distrib, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch1 : ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
    have hch2 : ((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
      exact_mod_cast
        (Nat.choose_succ_right_eq (n + 1) k).symm.trans (Nat.add_one_mul_choose_eq n k).symm
    rw [show n + 1 - (k + 1) = n - k by omega, show n + 1 - k - 1 = n - k by omega, hch1, hch2]
    simp only [padControl, smul_sub, smul_smul]; congr 2 <;> ring

/-- Exact integral of each degree-`m` Bernstein basis polynomial over `[0, 1]`. -/
theorem integral_bernstein_basis (m k : ℕ) (hk : k ≤ m) :
    ∫ t in (0 : ℝ)..1, (m.choose k : ℝ) * t ^ k * (1 - t) ^ (m - k) = 1 / ((m : ℝ) + 1) := by
  induction k generalizing m with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
    simpa [integral_pow, zero_pow (Nat.succ_ne_zero m)] using
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) (1 : ℝ) (a := 0) (b := 1)
  | succ k ih =>
    have hmk_pos : 0 < m - k := Nat.sub_pos_of_lt hk
    have hmk_ne : ((m - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmk_pos)
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := fun t : ℝ ↦ t ^ (k + 1)) (u' := fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k)
      (v := fun t : ℝ ↦ -((1 - t) ^ (m - k) / ((m - k : ℕ) : ℝ)))
      (v' := fun t : ℝ ↦ (1 - t) ^ (m - (k + 1)))
      (fun x _ ↦ by simpa using hasDerivAt_pow (k + 1) x)
      (fun x _ ↦ by
        have hdiv := ((hasDerivAt_one_sub_pow (m - k) x).div_const ((m - k : ℕ) : ℝ)).neg
        rw [show m - k - 1 = m - (k + 1) by omega] at hdiv
        convert hdiv using 1; field_simp [hmk_ne])
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    simp only [sub_self, zero_pow (Nat.ne_of_gt hmk_pos), zero_div, neg_zero, mul_zero,
      zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero, zero_sub] at hparts
    have hch : (m.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) =
        (m.choose k : ℝ) := by
      have hreal : (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq m k
      field_simp [hmk_ne]; linarith
    have hmul : ∀ j, ∫ t in (0 : ℝ)..1, (m.choose j : ℝ) * t ^ j * (1 - t) ^ (m - j) =
        (m.choose j : ℝ) * ∫ t in (0 : ℝ)..1, t ^ j * (1 - t) ^ (m - j) := fun j ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hmul (k + 1), hparts,
      show -(∫ t in (0 : ℝ)..1, (((k + 1 : ℕ) : ℝ) * t ^ k) *
          -((1 - t) ^ (m - k) / ((m - k : ℕ) : ℝ))) =
        (((k + 1 : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ (m - k) by
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      ← mul_assoc, hch, ← hmul k]
    exact ih m (Nat.le_of_succ_le hk)

/-- Action contraction for Bézier discretisation: the `L²` action weight never increases under
Bernstein–Bézier approximation in any real normed space. -/
theorem actionWeight_bezier_le (α β : ℝ≥0∞) {m : ℕ} (hm : 0 < m) (γ : CurveSpace E) :
    actionWeight α β (bezierCurve m (sampleCurve m γ)) ≤ actionWeight α β γ := by
  by_cases hγ : AbsolutelyContinuousOnInterval (extendCurve γ) 0 1
  · set c := sampleCurve m γ
    set v : ℕ → E := fun k ↦ (m : ℝ) • (padControl m c (k + 1) - padControl m c k)
    set P : ℝ → E := fun s ↦ ∑ k ∈ Finset.range (m + 1), bernBasis m k s • padControl m c k
    set P' : ℝ → E := fun t ↦ ∑ k ∈ Finset.range m, bernBasis (m - 1) k t • v k
    have hderiv : ∀ t : ℝ, HasDerivAt P (P' t) t := fun t ↦ hasDerivAt_bezierPoly hm c t
    have hcontP' : Continuous P' := by simp only [P', bernBasis]; fun_prop
    have hP_eq : EqOn (extendCurve (bezierCurve m c)) P (Set.Icc 0 1) := fun t ht ↦ by
      rw [extendCurve_of_mem _ ht, bezierCurve_apply]
      change ∑ i : Fin (m + 1), bernstein m i ⟨t, ht⟩ • c i =
        ∑ k ∈ Finset.range (m + 1), bernBasis m k t • padControl m c k
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ bernBasis m k t • padControl m c k) (m + 1)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [bernstein_apply, bernBasis, padControl_eq_of_le (Nat.lt_succ_iff.mp i.isLt)]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      hcontP'.continuousOn
    have hP_lip : LipschitzOnWith (max M 0).toNNReal P (Set.Icc 0 1) :=
      (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun x _ ↦ (hderiv x).hasDerivWithinAt) (fun x hx ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
          exact (hM x hx).trans (le_max_left M 0))
    have hB_ac : AbsolutelyContinuousOnInterval (extendCurve (bezierCurve m c)) 0 1 :=
      TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
        (m := fun _ ↦ ENNReal.ofReal (max M 0))
        (by rw [setLIntegral_const, Real.volume_uIoc]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (fun s hs u hu ↦ by
          rw [uIcc_of_le zero_le_one] at hs hu
          rw [hP_eq hs, hP_eq hu, setLIntegral_const, Real.volume_uIoc]
          simpa [edist_dist, Real.dist_eq, abs_sub_comm, ENNReal.ofReal] using hP_lip hs hu)
    rw [actionWeight_of_ac α β hB_ac, actionWeight_of_ac α β hγ]; gcongr
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        TauCeti.metricDerivative (extendCurve (bezierCurve m c)) t ^ (2 : ℝ) =
          ENNReal.ofReal (‖P' t‖ ^ 2) := by
      filter_upwards [ae_Ioo_restrict_Ioc] with t ht
      rw [((hderiv t).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) hP_eq)).metricDerivative_eq,
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
    have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖P' t‖ ^ 2 ≤ ∑ k ∈ Finset.range m, bernBasis (m - 1) k t * ‖v k‖ ^ 2 := fun t ht ↦ by
      have hw0 : ∀ k ∈ Finset.range m, 0 ≤ bernBasis (m - 1) k t := fun k _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1 _))
          (pow_nonneg (sub_nonneg.mpr ht.2) _)
      have hw1 : ∑ k ∈ Finset.range m, bernBasis (m - 1) k t = 1 := by
        have hprob := bernstein.probability (m - 1) ⟨t, ht⟩
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ bernstein (m - 1) k ⟨t, ht⟩) (m - 1 + 1),
          Nat.sub_add_cancel hm] at hprob
        simpa only [bernstein_apply, bernBasis] using hprob
      exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq <|
          Finset.sum_congr rfl fun k hk ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hw0 k hk)]) 2).trans <| by
        simpa only [smul_eq_mul] using
          (convexOn_pow (𝕜 := ℝ) 2).map_sum_le hw0 hw1 (fun k _ ↦ norm_nonneg (v k))
    have hint_le : ∫ t in (0 : ℝ)..1, ‖P' t‖ ^ 2 ≤
        ∑ k ∈ Finset.range m, (m : ℝ) * dist (padControl m c k) (padControl m c (k + 1)) ^ 2 := by
      have hcs : ∀ n : ℕ, Continuous fun t ↦
          ∑ k ∈ Finset.range n, bernBasis (m - 1) k t * ‖v k‖ ^ 2 := fun _ ↦ by
        simp only [bernBasis]; fun_prop
      have hsi : ∀ n : ℕ,
          ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range n, bernBasis (m - 1) k t * ‖v k‖ ^ 2 =
            ∑ k ∈ Finset.range n, ∫ t in (0 : ℝ)..1, bernBasis (m - 1) k t * ‖v k‖ ^ 2 := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          simp only [Finset.sum_range_succ]
          rw [intervalIntegral.integral_add ((hcs n).intervalIntegrable 0 1)
            ((by simp only [bernBasis]; fun_prop : Continuous fun t ↦
              bernBasis (m - 1) n t * ‖v n‖ ^ 2).intervalIntegrable 0 1), ih]
      refine (intervalIntegral.integral_mono_on zero_le_one
        ((hcontP'.norm.pow 2).intervalIntegrable 0 1) ((hcs m).intervalIntegrable 0 1)
        hpoint).trans_eq (hsi m |>.trans <| Finset.sum_congr rfl fun k hk ↦ ?_)
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      rw [intervalIntegral.integral_mul_const]; simp only [bernBasis]
      rw [integral_bernstein_basis (m - 1) k (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)),
        show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one]; ring,
        norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m), ← dist_eq_norm, dist_comm, mul_pow]
      field_simp [hm0]
    set h : ℝ := 1 / (m : ℝ); have h1 : (0 : ℝ) + (m : ℝ) * h = 1 := grid_step_mul_eq hm
    have hsum := TauCeti.sum_edist_rpow_mul_rpow_one_sub_le_curveAction (p := 2)
      (one_div_pos.mpr (Nat.cast_pos.mpr hm)) (by norm_num)
      (by rwa [h1] : AbsolutelyContinuousOnInterval (extendCurve γ) 0 (0 + (m : ℝ) * h))
    rw [h1] at hsum
    rw [TauCeti.curveAction_def, uIoc_of_le zero_le_one, lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous fun t : ℝ ↦ ‖P' t‖ ^ 2).integrableOn_Ioc)
        (ae_of_all _ fun _ ↦ sq_nonneg _), ← intervalIntegral.integral_of_le zero_le_one]
    refine (ENNReal.ofReal_le_ofReal hint_le).trans (le_trans (le_of_eq ?_) hsum)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    rw [padControl_eq_of_le hk_lt.le, padControl_eq_of_le (Nat.succ_le_of_lt hk_lt),
      discrete_action_term_eq hm, show (0 : ℝ) + (k : ℝ) * h = (k : ℝ) / (m : ℝ) by ring,
      show (0 : ℝ) + ((k : ℝ) + 1) * h = ((k + 1 : ℕ) : ℝ) / (m : ℝ) by
        rw [Nat.cast_add, Nat.cast_one]; ring]; rfl
  · rw [actionWeight_of_not_ac α β hγ]; exact le_top

/-- Uniform convergence of Bézier discretisations via Bernstein's theorem. -/
theorem tendsto_bezierCurve_sampleCurve (γ : CurveSpace E) :
    Tendsto (fun m ↦ bezierCurve m (sampleCurve m γ)) atTop (𝓝 γ) := by
  simpa only [bezierCurve_sampleCurve_eq_bernsteinApproximation] using
    bernsteinApproximation_uniform γ

end NormedSpace

/-! ### Formalization Note 4: polygonal and degree-1 Bézier interpolation under Reeds–Shepp -/

private lemma euclideanSpaceEquiv_symm_apply (v : Fin 3 → ℝ) (i : Fin 3) :
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm v).ofLp i = v i := rfl

/-- Horizontal semicircle curve `γ(t) = (sin(π t), 1 - cos(π t), π t)` in `ℝ³`. -/
def reedsSheppSemicircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![Real.sin (Real.pi * t), 1 - Real.cos (Real.pi * t), Real.pi * t]

/-- Linear interpolation `L(t) = (0, 2 t, π t)` joining the endpoints of `reedsSheppSemicircle`. -/
def reedsSheppChord (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 2 * t, Real.pi * t]

/-- The horizontal semicircle as a continuous curve in `CurveSpace (EuclideanSpace ℝ (Fin 3))`. -/
def reedsSheppSemicircleCurve : CurveSpace (EuclideanSpace ℝ (Fin 3)) where
  toFun t := reedsSheppSemicircle t
  continuous_toFun :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i : Fin 3 ↦ by
      fin_cases i <;> dsimp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop)

theorem reedsSheppSemicircle_polygonal_eq_chord (t : unitInterval) :
    polygonalCurve 1 zero_lt_one (sampleCurve 1 reedsSheppSemicircleCurve) t =
      reedsSheppChord t := by
  rw [polygonalCurve_eq_piecewiseGeodesic, piecewiseGeodesic_eq_on_cell _ _ zero_lt_one _
    zero_lt_one (by simpa using t.2.1) (by simpa using t.2.2)]
  ext i; fin_cases i <;>
    simp [AffineMap.lineMap_apply_module, reedsSheppSemicircleCurve, reedsSheppSemicircle,
      reedsSheppChord, Real.sin_pi, Real.cos_pi] <;> ring

theorem reedsSheppSemicircle_bezier_eq_chord (t : unitInterval) :
    bezierCurve 1 (sampleCurve 1 reedsSheppSemicircleCurve) t = reedsSheppChord t := by
  rw [bezierCurve_apply, Fin.sum_univ_two]
  ext i; fin_cases i <;>
    simp [bernstein_apply, reedsSheppSemicircleCurve, reedsSheppSemicircle, reedsSheppChord,
      Real.sin_pi, Real.cos_pi] <;> ring

/-- Counterexample showing that polygonal and degree-`1` Bézier discretisations can strictly
increase kinetic energy under a non-constant Riemannian metric: for the relaxed Reeds–Shepp metric
with `ε = 1 / 10` and `ξ = 1`, the horizontal semicircle has kinetic energy `2 π²`, whereas its
`k = 1` polygonal (equivalently degree-`1` Bézier) discretisation has kinetic energy `202 + π²`.
-/
theorem erratum_reedsShepp_polygonal_bezier_increases_energy :
    ∫ t in (0 : ℝ)..1,
        reedsSheppQuad (1 / 10) 1 (reedsSheppSemicircle t 2) (deriv reedsSheppSemicircle t) <
      ∫ t in (0 : ℝ)..1,
        reedsSheppQuad (1 / 10) 1 (reedsSheppChord t 2) (deriv reedsSheppChord t) := by
  have hd_semi : ∀ t : ℝ, HasDerivAt reedsSheppSemicircle ((EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![Real.cos (Real.pi * t) * Real.pi, -(-Real.sin (Real.pi * t) * Real.pi), Real.pi]) t :=
    fun t ↦ by
      have hpi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
        simpa using (hasDerivAt_id t).const_mul Real.pi
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact (Real.hasDerivAt_sin (Real.pi * t)).comp t hpi
      · exact ((Real.hasDerivAt_cos (Real.pi * t)).comp t hpi).const_sub (1 : ℝ)
      · exact hpi
  have hd_chord : ∀ t : ℝ, HasDerivAt reedsSheppChord
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 2, Real.pi]) t := fun t ↦ by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact hasDerivAt_const t (0 : ℝ)
    · simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    · simpa using (hasDerivAt_id t).const_mul Real.pi
  have hsemi : ∀ t : ℝ,
      reedsSheppQuad (1 / 10) 1 (reedsSheppSemicircle t 2) (deriv reedsSheppSemicircle t) =
        2 * Real.pi ^ 2 := fun t ↦ by
    rw [(hd_semi t).deriv, reedsSheppQuad_eq_reedsSheppFormula, reedsSheppFormula_def]
    simp only [reedsSheppSemicircle, euclideanSpaceEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    linear_combination Real.pi ^ 2 *
      (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2 + 1) *
      Real.sin_sq_add_cos_sq (Real.pi * t)
  have hchord : ∀ t : ℝ,
      reedsSheppQuad (1 / 10) 1 (reedsSheppChord t 2) (deriv reedsSheppChord t) =
        202 + Real.pi ^ 2 + 198 * Real.cos (2 * Real.pi * t) := fun t ↦ by
    rw [(hd_chord t).deriv, reedsSheppQuad_eq_reedsSheppFormula, reedsSheppFormula_def]
    simp only [reedsSheppChord, euclideanSpaceEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    have hcos2 := Real.cos_two_mul' (Real.pi * t); rw [← mul_assoc] at hcos2
    linear_combination 202 * Real.sin_sq_add_cos_sq (Real.pi * t) - 198 * hcos2
  have hcos_int : ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦
        Real.sin (2 * Real.pi * s) / (2 * Real.pi)) (fun t _ ↦ by
      have h := ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (2 * Real.pi))).div_const (2 * Real.pi)
      rwa [mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)] at h)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [Real.sin_two_pi]
  simp only [hsemi, hchord, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hcos_int]
  simp only [sub_zero, smul_eq_mul, one_mul, mul_zero, add_zero]
  nlinarith [Real.pi_lt_four, Real.pi_pos]

end Papers.arxiv_2507_10359
