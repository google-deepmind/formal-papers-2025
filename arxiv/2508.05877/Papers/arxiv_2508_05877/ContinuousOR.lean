module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Panca Jodiawan,
   Jean-François Côté, Leandro C. Coelho, "Superadditivity-based valid inequalities and
   asymptotic bounds for the vehicle routing problem with stochastic demands", arXiv:2508.05877
   (v2), https://arxiv.org/abs/2508.05877. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2508_05877.DTDRecourse
public import Papers.arxiv_2508_05877.Defs
public import Papers.arxiv_2508_05877.ORRecourse

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous-Support OR Recourse, DTD Comparison, and Basic-VRPSD Bounds

Continuous-support extension of the Optimal Restocking (OR) Bellman recursion (`rem:OR-continuous`),
monotonicity and superadditivity, comparison with Detour-to-Depot (DTD) recourse in continuous
and discrete settings (`rem:DTD_restriction_of_OR`), the Euclidean radial energy lower bound
(`lem:asymptotic_lb`), and Basic-VRPSD single-route concatenation optimality ($b^P = 0$).

## Main declarations
- **Real-capacity ceiling trips**: `Papers.arxiv_2508_05877.failureTripsReal`,
  `Papers.arxiv_2508_05877.residualAfterReal`.
- **Continuous OR recursion**: `Papers.arxiv_2508_05877.orCostToGoReal`,
  `Papers.arxiv_2508_05877.orProceedReal`, `Papers.arxiv_2508_05877.orOrientedRecourseReal`,
  `Papers.arxiv_2508_05877.orRecourseReal`, `Papers.arxiv_2508_05877.orCostToGoReal_antitoneOn`,
  `Papers.arxiv_2508_05877.orRecourseReal_isSuperadditive`.
- **OR vs. DTD**: `Papers.arxiv_2508_05877.dtdCostToGoReal`,
  `Papers.arxiv_2508_05877.dtdCostToGoReal_eq_dtdOrientedRecourse`,
  `Papers.arxiv_2508_05877.orRecourseReal_le_dtdRecourse`,
  `Papers.arxiv_2508_05877.orRecourse_le_dtdRecourse`.
- **Euclidean radial bound & Basic-VRPSD optimality**: `Papers.arxiv_2508_05877.Euc2`,
  `Papers.arxiv_2508_05877.eucMetricCost`, `Papers.arxiv_2508_05877.routeLen`,
  `Papers.arxiv_2508_05877.routeLen_add_orOrientedRecourseReal_ge_radial`,
  `Papers.arxiv_2508_05877.basicVRPSD_concat_le_real`,
  `Papers.arxiv_2508_05877.basicVRPSD_single_route_optimal_real`,
  `Papers.arxiv_2508_05877.basicVRPSD_single_route_optimal`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_05877

open MeasureTheory ProbabilityTheory

/-! ### 1. Real-capacity ceiling recourse trips -/

section RealFailureTrips

/-- Mandatory restocking trips required to serve demand `s` from residual capacity `q` with
vehicle capacity `Q`: $\Psi(s, q) := \lceil (s - q) / Q \rceil^+$. -/
@[expose] noncomputable def failureTripsReal (Q s q : ℝ) : ℕ :=
  if s ≤ q then 0 else Nat.ceil ((s - q) / Q)

/-- Residual vehicle capacity after serving demand `s` from residual capacity `q`. -/
@[expose] noncomputable def residualAfterReal (Q s q : ℝ) : ℝ :=
  (failureTripsReal Q s q : ℝ) * Q + q - s

lemma failureTripsReal_def (Q s q : ℝ) :
    failureTripsReal Q s q = if s ≤ q then 0 else Nat.ceil ((s - q) / Q) := rfl

lemma residualAfterReal_def (Q s q : ℝ) :
    residualAfterReal Q s q = (failureTripsReal Q s q : ℝ) * Q + q - s := rfl

lemma failureTripsReal_eq_zero_of_le {Q s q : ℝ} (h : s ≤ q) : failureTripsReal Q s q = 0 := by
  simp [failureTripsReal_def, h]

lemma failureTripsReal_of_lt {Q s q : ℝ} (h : q < s) :
    failureTripsReal Q s q = Nat.ceil ((s - q) / Q) := by simp [failureTripsReal_def, not_le.mpr h]

lemma failureTripsReal_pos_of_lt {Q s q : ℝ} (hQ : 0 < Q) (h : q < s) :
    0 < failureTripsReal Q s q := by
  rw [failureTripsReal_of_lt h, Nat.ceil_pos]; exact div_pos (sub_pos.mpr h) hQ

lemma residualAfterReal_nonneg {Q s q : ℝ} (hQ : 0 < Q) : 0 ≤ residualAfterReal Q s q := by
  rw [residualAfterReal_def]
  by_cases h : s ≤ q
  · rw [failureTripsReal_eq_zero_of_le h]; simp; linarith
  · rw [failureTripsReal_of_lt (not_le.mp h)]
    linarith [(div_le_iff₀ hQ).mp (Nat.le_ceil ((s - q) / Q))]

lemma residualAfterReal_lt_of_lt {Q s q : ℝ} (hQ : 0 < Q) (h : q < s) :
    residualAfterReal Q s q < Q := by
  rw [residualAfterReal_def, failureTripsReal_of_lt h]
  have hceil := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr h.le) hQ.le)
  have hmul := mul_lt_mul_of_pos_right hceil hQ
  have hdiv : ((s - q) / Q + 1) * Q = s - q + Q := by field_simp [hQ.ne']
  linarith

lemma residualAfterReal_le {Q s q : ℝ} (hQ : 0 < Q) (hs : 0 ≤ s) (hq : q ≤ Q) :
    residualAfterReal Q s q ≤ Q := by
  by_cases h : s ≤ q
  · rw [residualAfterReal_def, failureTripsReal_eq_zero_of_le h]; simp; linarith
  · exact (residualAfterReal_lt_of_lt hQ (not_le.mp h)).le

lemma failureTripsReal_natCast {Q s q : ℕ} (hQ : 0 < Q) :
    failureTripsReal (Q : ℝ) (s : ℝ) (q : ℝ) = failureTrips Q s q := by
  by_cases h : s ≤ q
  · rw [failureTripsReal_eq_zero_of_le (Nat.cast_le.mpr h), failureTrips_eq_zero_of_le h]
  · have hlt : q < s := not_le.mp h
    rw [failureTripsReal_of_lt (Nat.cast_lt.mpr hlt)]
    set m := failureTrips Q s q
    have hm_pos : 0 < m := failureTrips_pos_of_lt hQ hlt
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have hm_ge_nat : s - q ≤ m * Q := mul_failureTrips_ge_sub hQ
    have hm_lt : ((m * Q + q - s : ℕ) : ℝ) < (Q : ℝ) :=
      Nat.cast_lt.mpr (mul_failureTrips_sub_lt hQ hlt)
    rw [Nat.cast_sub (Nat.sub_le_iff_le_add.mp hm_ge_nat), Nat.cast_add, Nat.cast_mul] at hm_lt
    have hm_ge : ((s - q : ℕ) : ℝ) ≤ ((m * Q : ℕ) : ℝ) := Nat.cast_le.mpr hm_ge_nat
    rw [Nat.cast_sub hlt.le, Nat.cast_mul] at hm_ge
    refine (Nat.ceil_eq_iff hm_pos.ne').mpr ⟨?_, (div_le_iff₀ hQpos).mpr hm_ge⟩
    rw [Nat.cast_sub hm_pos, Nat.cast_one, lt_div_iff₀ hQpos]; linarith

lemma residualAfterReal_natCast {Q s q : ℕ} (hQ : 0 < Q) :
    residualAfterReal (Q : ℝ) (s : ℝ) (q : ℝ) = (residualAfter Q s q : ℝ) := by
  rw [residualAfterReal_def, failureTripsReal_natCast hQ]
  have hr : ((residualAfter Q s q : ℤ) : ℝ) = ((failureTrips Q s q : ℤ) * Q + q - s : ℤ) := by
    exact_mod_cast residualAfter_eq_add_sub hQ
  push_cast at hr; linarith

lemma failureTripsReal_antitone_q {Q s q₁ q₂ : ℝ} (hQ : 0 < Q) (hq : q₁ ≤ q₂) :
    failureTripsReal Q s q₂ ≤ failureTripsReal Q s q₁ := by
  by_cases h₂ : s ≤ q₂
  · rw [failureTripsReal_eq_zero_of_le h₂]; exact Nat.zero_le _
  · rw [failureTripsReal_of_lt (not_le.mp h₂),
      failureTripsReal_of_lt (lt_of_le_of_lt hq (not_le.mp h₂))]
    exact Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hQ.le)

lemma failureTripsReal_zero_eq_add_one {Q s : ℝ} (hQ : 0 < Q) (hs : 0 < s) :
    failureTripsReal Q s 0 = failureTripsReal Q s Q + 1 := by
  rw [failureTripsReal_of_lt hs, sub_zero]
  by_cases hsQ : s ≤ Q
  · rw [failureTripsReal_eq_zero_of_le hsQ, zero_add]
    exact (Nat.ceil_eq_iff one_ne_zero).mpr
      ⟨by simpa using div_pos hs hQ, by simpa using (div_le_one hQ).mpr hsQ⟩
  · have hQs : Q < s := not_le.mp hsQ
    rw [failureTripsReal_of_lt hQs]
    set m := Nat.ceil ((s - Q) / Q)
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hQs) hQ)
    have hci := (Nat.ceil_eq_iff hm_pos.ne').mp rfl
    have hdiv : (s - Q) / Q + 1 = s / Q := by field_simp [hQ.ne']; ring
    refine (Nat.ceil_eq_iff (show m + 1 ≠ 0 from Nat.succ_ne_zero m)).mpr
      ⟨?_, by rw [Nat.cast_add, Nat.cast_one]; linarith [hci.2]⟩
    rw [Nat.add_sub_cancel]
    have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hm_pos, Nat.cast_one]; ring
    linarith [hci.1]

lemma residualAfterReal_zero_eq_full {Q s : ℝ} (hQ : 0 < Q) (hs : 0 < s) :
    residualAfterReal Q s 0 = residualAfterReal Q s Q := by
  rw [residualAfterReal_def, residualAfterReal_def, failureTripsReal_zero_eq_add_one hQ hs]
  push_cast; ring

lemma failureTripsReal_diff_le_one {Q s q₁ q₂ : ℝ} (hQ : 0 < Q) (hq₁ : 0 ≤ q₁)
    (hq : q₁ ≤ q₂) (hq₂ : q₂ ≤ Q) :
    failureTripsReal Q s q₁ = failureTripsReal Q s q₂ ∨
      failureTripsReal Q s q₁ = failureTripsReal Q s q₂ + 1 := by
  by_cases hs : s ≤ 0
  · rw [failureTripsReal_eq_zero_of_le (hs.trans hq₁),
      failureTripsReal_eq_zero_of_le (hs.trans (hq₁.trans hq))]; exact Or.inl rfl
  · have hle := failureTripsReal_antitone_q (s := s) hQ hq
    have hge0 := failureTripsReal_antitone_q (s := s) hQ hq₁
    have hgeQ := failureTripsReal_antitone_q (s := s) hQ hq₂
    have h0 := failureTripsReal_zero_eq_add_one hQ (not_le.mp hs); omega

lemma failureTripsReal_le_div_add_one {Q s q : ℝ} (hQ : 0 < Q) (hs : 0 ≤ s) (hq : 0 ≤ q) :
    (failureTripsReal Q s q : ℝ) ≤ s / Q + 1 := by
  by_cases h : s ≤ q
  · rw [failureTripsReal_eq_zero_of_le h, Nat.cast_zero]; linarith [div_nonneg hs hQ.le]
  · have hlt := not_le.mp h; rw [failureTripsReal_of_lt hlt]
    have h1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hlt.le) hQ.le)
    have h2 : (s - q) / Q ≤ s / Q := div_le_div_of_nonneg_right (by linarith) hQ.le; linarith

lemma failureTripsReal_add {Q s₁ s₂ q : ℝ} (hQ : 0 < Q) (hs₂ : 0 ≤ s₂) :
    failureTripsReal Q (s₁ + s₂) q =
      failureTripsReal Q s₁ q + failureTripsReal Q s₂ (residualAfterReal Q s₁ q) := by
  set ψ₁ := failureTripsReal Q s₁ q; set r₁ := residualAfterReal Q s₁ q
  set ψ₂ := failureTripsReal Q s₂ r₁; set r₂ := residualAfterReal Q s₂ r₁
  have hr₂_eq : r₂ = ((ψ₁ + ψ₂ : ℕ) : ℝ) * Q + q - (s₁ + s₂) := by
    dsimp only [r₂, ψ₂]; rw [residualAfterReal_def]
    dsimp only [r₁, ψ₁]; rw [residualAfterReal_def, Nat.cast_add]; ring
  have hr₂_nn : 0 ≤ r₂ := residualAfterReal_nonneg hQ
  by_cases htot : s₁ + s₂ ≤ q
  · have hψ₁ : failureTripsReal Q s₁ q = 0 := failureTripsReal_eq_zero_of_le (by linarith)
    have hr₁_eq : r₁ = q - s₁ := by simp [r₁, residualAfterReal_def, hψ₁]
    have hψ₂ : failureTripsReal Q s₂ r₁ = 0 := failureTripsReal_eq_zero_of_le (by linarith)
    rw [failureTripsReal_eq_zero_of_le htot]
    change 0 = failureTripsReal Q s₁ q + failureTripsReal Q s₂ r₁; rw [hψ₁, hψ₂]
  · have htot_lt : q < s₁ + s₂ := not_le.mp htot
    have hpos : 0 < ψ₁ + ψ₂ := by
      by_contra h0
      obtain ⟨hψ₁0, hψ₂0⟩ := Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
      have hψ₁ : failureTripsReal Q s₁ q = 0 := hψ₁0
      have : s₁ ≤ q := by by_contra h1; have := failureTripsReal_pos_of_lt hQ (not_le.mp h1); omega
      have : s₂ ≤ r₁ := by by_contra h2; have := failureTripsReal_pos_of_lt hQ (not_le.mp h2); omega
      have hr₁_eq : r₁ = q - s₁ := by simp [r₁, residualAfterReal_def, hψ₁]
      linarith
    have hr₂_lt : r₂ < Q := by
      by_cases h₂ : r₁ < s₂
      · exact residualAfterReal_lt_of_lt hQ h₂
      · have hψ₂ : failureTripsReal Q s₂ r₁ = 0 := failureTripsReal_eq_zero_of_le (not_lt.mp h₂)
        have hr₂_le : r₂ ≤ r₁ := by
          simp only [r₂, residualAfterReal_def, hψ₂, Nat.cast_zero, zero_mul, zero_add]; linarith
        have h₁_lt : q < s₁ := by
          by_contra h₁
          have hψ₁ : failureTripsReal Q s₁ q = 0 := failureTripsReal_eq_zero_of_le (not_lt.mp h₁)
          have hr₁_eq : r₁ = q - s₁ := by simp [r₁, residualAfterReal_def, hψ₁]
          linarith
        exact lt_of_le_of_lt hr₂_le (residualAfterReal_lt_of_lt hQ h₁_lt)
    rw [failureTripsReal_of_lt htot_lt]
    refine (Nat.ceil_eq_iff hpos.ne').mpr ⟨?_, (div_le_iff₀ hQ).mpr (by linarith)⟩
    rw [Nat.cast_sub hpos, Nat.cast_one, lt_div_iff₀ hQ]; linarith

lemma residualAfterReal_add {Q s₁ s₂ q : ℝ} (hQ : 0 < Q) (hs₂ : 0 ≤ s₂) :
    residualAfterReal Q (s₁ + s₂) q = residualAfterReal Q s₂ (residualAfterReal Q s₁ q) := by
  rw [residualAfterReal_def, residualAfterReal_def, failureTripsReal_add hQ hs₂,
    residualAfterReal_def]
  push_cast; ring

lemma measurable_failureTripsReal {Q : ℝ} :
    Measurable fun p : ℝ × ℝ ↦ failureTripsReal Q p.1 p.2 :=
  Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
    (Nat.ceil_mono.measurable.comp ((measurable_fst.sub measurable_snd).div_const Q))

lemma measurable_residualAfterReal {Q : ℝ} :
    Measurable fun p : ℝ × ℝ ↦ residualAfterReal Q p.1 p.2 :=
  (((measurable_from_top.comp measurable_failureTripsReal).mul_const Q).add
    measurable_snd).sub measurable_fst

end RealFailureTrips

/-! ### 2. Continuous-support OR Bellman recursion, monotonicity, and superadditivity -/

section ContinuousOR

variable {ι : Type*}

/-- Continuous-support OR expected recourse cost-to-go $F^p_{\mathrm{prev}}(q)$. -/
@[expose] noncomputable def orCostToGoReal (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ)
    (prev : Option ι) : List ι → ℝ → ℝ
  | [], _ => 0
  | v :: rest, q =>
    let proceed : ℝ → ℝ := fun q' ↦ ∫ s : ℝ, (failureCost c bF v * (failureTripsReal Q s q' : ℝ) +
      orCostToGoReal c bF bP Q law (some v) rest (residualAfterReal Q s q')) ∂(law v)
    min (proceed q) (preventiveCost c bP prev (some v) + proceed Q)

/-- Continuous-support direct-proceed OR cost-to-go $H^{v :: \mathrm{rest}}_v(q)$. -/
@[expose] noncomputable def orProceedReal (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ)
    (v : ι) (rest : List ι) (q : ℝ) : ℝ :=
  ∫ s : ℝ, (failureCost c bF v * (failureTripsReal Q s q : ℝ) +
    orCostToGoReal c bF bP Q law (some v) rest (residualAfterReal Q s q)) ∂(law v)

/-- Continuous-support oriented OR expected recourse cost $\bar{\mathcal{Q}}^{\mathrm{OR}}_p$. -/
@[expose] noncomputable def orOrientedRecourseReal (c : MetricCost ι) (bF bP Q : ℝ)
    (law : ι → Measure ℝ) (p : List ι) : ℝ := orCostToGoReal c bF bP Q law none p Q

/-- Continuous-support unoriented OR expected recourse cost $\mathcal{Q}^{\mathrm{OR}}_p$. -/
@[expose] noncomputable def orRecourseReal (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ)
    (p : List ι) : ℝ :=
  min (orOrientedRecourseReal c bF bP Q law p) (orOrientedRecourseReal c bF bP Q law p.reverse)

lemma orProceedReal_def (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ)
    (v : ι) (rest : List ι) (q : ℝ) :
    orProceedReal c bF bP Q law v rest q = ∫ s : ℝ, (failureCost c bF v *
      (failureTripsReal Q s q : ℝ) + orCostToGoReal c bF bP Q law (some v) rest
        (residualAfterReal Q s q)) ∂(law v) := rfl

@[simp] lemma orCostToGoReal_nil (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ)
    (prev : Option ι) (q : ℝ) : orCostToGoReal c bF bP Q law prev [] q = 0 := rfl

@[simp] lemma orProceedReal_nil (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ)
    (v : ι) (q : ℝ) : orProceedReal c bF bP Q law v [] q =
      ∫ s : ℝ, failureCost c bF v * (failureTripsReal Q s q : ℝ) ∂(law v) := by
  rw [orProceedReal_def c]; simp

lemma orCostToGoReal_cons (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ)
    (prev : Option ι) (v : ι) (rest : List ι) (q : ℝ) :
    orCostToGoReal c bF bP Q law prev (v :: rest) q =
      min (orProceedReal c bF bP Q law v rest q)
        (preventiveCost c bP prev (some v) + orProceedReal c bF bP Q law v rest Q) := rfl

lemma orOrientedRecourseReal_def (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ)
    (p : List ι) : orOrientedRecourseReal c bF bP Q law p = orCostToGoReal c bF bP Q law none p Q :=
      rfl

lemma orRecourseReal_def (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ) (p : List ι) :
    orRecourseReal c bF bP Q law p = min (orOrientedRecourseReal c bF bP Q law p)
      (orOrientedRecourseReal c bF bP Q law p.reverse) := rfl

@[simp] lemma orOrientedRecourseReal_nil (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ) :
    orOrientedRecourseReal c bF bP Q law [] = 0 := rfl

@[simp] lemma orRecourseReal_nil (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ) :
    orRecourseReal c bF bP Q law [] = 0 := by rw [orRecourseReal_def c]; simp

lemma orRecourseReal_reverse (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ)
    (p : List ι) : orRecourseReal c bF bP Q law p.reverse = orRecourseReal c bF bP Q law p := by
  rw [orRecourseReal_def c, orRecourseReal_def c, List.reverse_reverse, min_comm]

lemma orCostToGoReal_full (c : MetricCost ι) (bF : ℝ) {bP : ℝ} (hbP : 0 ≤ bP) (Q : ℝ)
    (law : ι → Measure ℝ) (prev : Option ι) (v : ι) (rest : List ι) :
    orCostToGoReal c bF bP Q law prev (v :: rest) Q = orProceedReal c bF bP Q law v rest Q :=
  min_eq_left (le_add_of_nonneg_left (preventiveCost_nonneg c hbP prev (some v)))

lemma orOrientedRecourseReal_cons (c : MetricCost ι) (bF : ℝ) {bP : ℝ} (hbP : 0 ≤ bP) (Q : ℝ)
    (law : ι → Measure ℝ) (v : ι) (rest : List ι) :
    orOrientedRecourseReal c bF bP Q law (v :: rest) = orProceedReal c bF bP Q law v rest Q :=
  orCostToGoReal_full c bF hbP Q law none v rest

lemma orCostToGoReal_nonneg (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    (Q : ℝ) (law : ι → Measure ℝ) (prev : Option ι) (p : List ι) (q : ℝ) :
    0 ≤ orCostToGoReal c bF bP Q law prev p q := by
  induction p generalizing prev q with
  | nil => rw [orCostToGoReal_nil]
  | cons v rest ih =>
    rw [orCostToGoReal_cons]
    have ht : ∀ q', 0 ≤ orProceedReal c bF bP Q law v rest q' := fun q' ↦ integral_nonneg fun s ↦
      add_nonneg (mul_nonneg (failureCost_nonneg c hbF v) (Nat.cast_nonneg _)) (ih _ _)
    exact le_min (ht q) (add_nonneg (preventiveCost_nonneg c hbP prev (some v)) (ht Q))

lemma orProceedReal_nonneg (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    (Q : ℝ) (law : ι → Measure ℝ) (v : ι) (rest : List ι) (q : ℝ) :
    0 ≤ orProceedReal c bF bP Q law v rest q :=
  integral_nonneg fun _ ↦ add_nonneg (mul_nonneg (failureCost_nonneg c hbF v) (Nat.cast_nonneg _))
    (orCostToGoReal_nonneg c hbF hbP Q law (some v) rest _)

lemma orOrientedRecourseReal_nonneg (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    (Q : ℝ) (law : ι → Measure ℝ) (p : List ι) : 0 ≤ orOrientedRecourseReal c bF bP Q law p :=
  orCostToGoReal_nonneg c hbF hbP Q law none p Q

lemma orRecourseReal_nonneg (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    (Q : ℝ) (law : ι → Measure ℝ) (p : List ι) : 0 ≤ orRecourseReal c bF bP Q law p :=
  le_min (orOrientedRecourseReal_nonneg c hbF hbP Q law p)
    (orOrientedRecourseReal_nonneg c hbF hbP Q law p.reverse)

lemma orCostToGoReal_le_const (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ)
    (prev : Option ι) (p : List ι) :
    ∃ C : ℝ, ∀ q : ℝ, orCostToGoReal c bF bP Q law prev p q ≤ C := by
  cases p with
  | nil => exact ⟨0, fun _ ↦ by rw [orCostToGoReal_nil]⟩
  | cons v rest => exact ⟨_, fun _ ↦ min_le_right _ _⟩

private lemma measurable_bellmanStep (c : MetricCost ι) (bF Q : ℝ) {μ : Measure ℝ} [SFinite μ]
    (v : ι) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun q : ℝ ↦ ∫ s : ℝ,
      (failureCost c bF v * (failureTripsReal Q s q : ℝ) + f (residualAfterReal Q s q)) ∂μ :=
  ((measurable_const.mul (measurable_from_top.comp measurable_failureTripsReal)).add
    (hf.comp measurable_residualAfterReal)).stronglyMeasurable.integral_prod_left'.measurable

private lemma measurable_failureTripsReal_left {Q q : ℝ} :
    Measurable fun s : ℝ ↦ (failureTripsReal Q s q : ℝ) :=
  measurable_from_top.comp <| Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const (Nat.ceil_mono.measurable.comp ((measurable_id.sub_const q).div_const Q))

private lemma measurable_residualAfterReal_left {Q q : ℝ} :
    Measurable fun s : ℝ ↦ residualAfterReal Q s q :=
  (((measurable_failureTripsReal_left (Q := Q) (q := q)).mul_const Q).add_const q).sub
    measurable_id

private lemma integrable_bellmanStep (c : MetricCost ι) {bF : ℝ} (hbF : 0 ≤ bF) {Q : ℝ}
    (hQ : 0 < Q) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hnn : ∀ᵐ s ∂μ, 0 ≤ s)
    (hint : Integrable (id : ℝ → ℝ) μ) (v : ι) {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ q, 0 ≤ f q) {C : ℝ} (hf_bd : ∀ q, 0 ≤ q → f q ≤ C) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun s : ℝ ↦
      failureCost c bF v * (failureTripsReal Q s q : ℝ) + f (residualAfterReal Q s q)) μ := by
  have h1 : Measurable fun s : ℝ ↦ failureCost c bF v * (failureTripsReal Q s q : ℝ) :=
    measurable_const.mul measurable_failureTripsReal_left
  have h2 : Measurable fun s : ℝ ↦ f (residualAfterReal Q s q) :=
    hf_m.comp measurable_residualAfterReal_left
  refine ((((hint.div_const Q).add (integrable_const 1)).const_mul (failureCost c bF v)).add
    (integrable_const C)).mono' (h1.add h2).aestronglyMeasurable ?_
  filter_upwards [hnn] with s hs
  rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg (failureCost_nonneg c hbF v)
    (Nat.cast_nonneg _)) (hf_nn _))]
  exact add_le_add (mul_le_mul_of_nonneg_left (failureTripsReal_le_div_add_one hQ hs hq)
    (failureCost_nonneg c hbF v)) (hf_bd _ (residualAfterReal_nonneg hQ))

lemma measurable_orCostToGoReal (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ)
    [∀ i, SFinite (law i)] (prev : Option ι) (p : List ι) :
    Measurable (orCostToGoReal c bF bP Q law prev p) := by
  induction p generalizing prev with
  | nil => change Measurable fun _ : ℝ ↦ (0 : ℝ); exact measurable_const
  | cons v rest ih => exact (measurable_bellmanStep c bF Q v (ih (some v))).min measurable_const

lemma measurable_orProceedReal (c : MetricCost ι) (bF bP Q : ℝ) (law : ι → Measure ℝ)
    [∀ i, SFinite (law i)] (v : ι) (rest : List ι) :
    Measurable (orProceedReal c bF bP Q law v rest) :=
  measurable_bellmanStep c bF Q v (measurable_orCostToGoReal c bF bP Q law (some v) rest)

lemma integrable_orProceedReal (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} (v : ι) [IsProbabilityMeasure (law v)]
    [∀ i, SFinite (law i)] (hnonneg : ∀ᵐ s ∂(law v), 0 ≤ s)
    (hint : Integrable (id : ℝ → ℝ) (law v)) (rest : List ι) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun s : ℝ ↦ failureCost c bF v * (failureTripsReal Q s q : ℝ) +
      orCostToGoReal c bF bP Q law (some v) rest (residualAfterReal Q s q)) (law v) := by
  obtain ⟨C, hC⟩ := orCostToGoReal_le_const c bF bP Q law (some v) rest
  exact integrable_bellmanStep c hbF hQ hnonneg hint v
    (measurable_orCostToGoReal c bF bP Q law (some v) rest)
    (orCostToGoReal_nonneg c hbF hbP Q law (some v) rest) (fun q' _ ↦ hC q') hq

private lemma orProceedReal_add_const (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} (v : ι) [IsProbabilityMeasure (law v)]
    [∀ i, SFinite (law i)] (hnonneg : ∀ᵐ s ∂(law v), 0 ≤ s)
    (hint : Integrable (id : ℝ → ℝ) (law v)) (rest : List ι) {q : ℝ} (hq : 0 ≤ q) (K : ℝ) :
    orProceedReal c bF bP Q law v rest q + K = ∫ s : ℝ, (failureCost c bF v *
      (failureTripsReal Q s q : ℝ) + orCostToGoReal c bF bP Q law (some v) rest
        (residualAfterReal Q s q) + K) ∂(law v) := by
  rw [orProceedReal_def]; symm
  rw [integral_add (integrable_orProceedReal c hbF hbP hQ v hnonneg hint rest hq)
    (integrable_const K), integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma orProceedReal_antitoneOn_of (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP)
    (hPF : bP ≤ bF) {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} (v : ι)
    [IsProbabilityMeasure (law v)] [∀ i, SFinite (law i)] (hnonneg : ∀ᵐ s ∂(law v), 0 ≤ s)
    (hint : Integrable (id : ℝ → ℝ) (law v)) (rest : List ι)
    (hanti : AntitoneOn (orCostToGoReal c bF bP Q law (some v) rest) (Set.Icc 0 Q)) :
    AntitoneOn (orProceedReal c bF bP Q law v rest) (Set.Icc 0 Q) := by
  intro q₁ hq₁ q₂ hq₂ hq₁₂
  have hbF := hbP.trans hPF
  refine integral_mono_ae (integrable_orProceedReal c hbF hbP hQ v hnonneg hint rest hq₂.1)
    (integrable_orProceedReal c hbF hbP hQ v hnonneg hint rest hq₁.1) ?_
  filter_upwards [hnonneg] with s hs
  have hr₁_0 := residualAfterReal_nonneg (s := s) (q := q₁) hQ
  have hr₂_0 := residualAfterReal_nonneg (s := s) (q := q₂) hQ
  have hr₁_Q := residualAfterReal_le hQ hs hq₁.2
  have hr₂_Q := residualAfterReal_le hQ hs hq₂.2
  rcases failureTripsReal_diff_le_one (s := s) hQ hq₁.1 hq₁₂ hq₂.2 with hψ | hψ
  · have hF := hanti ⟨hr₁_0, hr₁_Q⟩ ⟨hr₂_0, hr₂_Q⟩
      (by simp only [residualAfterReal_def, hψ]; linarith)
    rw [hψ]; linarith
  · have hstep : orCostToGoReal c bF bP Q law (some v) rest (residualAfterReal Q s q₂) ≤
        failureCost c bF v + orCostToGoReal c bF bP Q law (some v) rest
          (residualAfterReal Q s q₁) := by
      cases rest with
      | nil => simp [failureCost_nonneg c hbF v]
      | cons w tail =>
        have hF₂ : orCostToGoReal c bF bP Q law (some v) (w :: tail) (residualAfterReal Q s q₂) ≤
            preventiveCost c bP (some v) (some w) + orProceedReal c bF bP Q law w tail Q :=
          min_le_right _ _
        have hFQ := (orCostToGoReal_full c bF hbP Q law (some v) w tail).symm
        have hF₁ := hanti ⟨hr₁_0, hr₁_Q⟩ ⟨hQ.le, le_rfl⟩ hr₁_Q
        linarith [preventiveCost_le_failureCost c hPF v w]
    rw [hψ, Nat.cast_add, Nat.cast_one]; linarith

/-- Lemma 1 (continuous support): `orCostToGoReal` is non-increasing on `[0, Q]`. -/
theorem orCostToGoReal_antitoneOn (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP) (hPF : bP ≤ bF)
    {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    (prev : Option ι) (p : List ι) :
    AntitoneOn (orCostToGoReal c bF bP Q law prev p) (Set.Icc 0 Q) := by
  induction p generalizing prev with
  | nil => intro _ _ _ _ _; simp
  | cons v rest ih =>
    have hH := orProceedReal_antitoneOn_of c hbP hPF hQ v (hnonneg v) (hint v) rest (ih (some v))
    intro q₁ hq₁ q₂ hq₂ hq₁₂; exact min_le_min (hH hq₁ hq₂ hq₁₂) le_rfl

/-- Continuous-support direct-proceed OR cost-to-go is non-increasing on `[0, Q]`. -/
theorem orProceedReal_antitoneOn (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP) (hPF : bP ≤ bF)
    {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    (v : ι) (rest : List ι) : AntitoneOn (orProceedReal c bF bP Q law v rest) (Set.Icc 0 Q) :=
  orProceedReal_antitoneOn_of c hbP hPF hQ v (hnonneg v) (hint v) rest
    (orCostToGoReal_antitoneOn c hbP hPF hQ hnonneg hint (some v) rest)

/-- Concatenating `p₂` after `p₁` increases `orCostToGoReal` by at least
`orOrientedRecourseReal p₂` for `q ∈ [0, Q]`. -/
theorem orCostToGoReal_append_ge (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP) (hPF : bP ≤ bF)
    {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    (p₁ p₂ : List ι) (prev : Option ι) {q : ℝ} (hq : q ∈ Set.Icc 0 Q) :
    orCostToGoReal c bF bP Q law prev p₁ q + orOrientedRecourseReal c bF bP Q law p₂ ≤
      orCostToGoReal c bF bP Q law prev (p₁ ++ p₂) q := by
  have hbF := hbP.trans hPF
  induction p₁ generalizing prev q with
  | nil =>
    rw [orCostToGoReal_nil, zero_add, List.nil_append]
    cases p₂ with
    | nil => simp
    | cons v rest =>
      rw [orOrientedRecourseReal_cons c bF hbP Q law v rest, orCostToGoReal_cons]
      exact le_min (orProceedReal_antitoneOn c hbP hPF hQ hnonneg hint v rest hq ⟨hQ.le,
        le_rfl⟩ hq.2)
        (le_add_of_nonneg_left (preventiveCost_nonneg c hbP prev (some v)))
  | cons v rest₁ ih =>
    rw [List.cons_append, orCostToGoReal_cons, orCostToGoReal_cons]
    have hproc : ∀ q' : ℝ, q' ∈ Set.Icc 0 Q →
        orProceedReal c bF bP Q law v rest₁ q' + orOrientedRecourseReal c bF bP Q law p₂ ≤
          orProceedReal c bF bP Q law v (rest₁ ++ p₂) q' := fun q' hq' ↦ by
      rw [orProceedReal_add_const c hbF hbP hQ v (hnonneg v) (hint v) rest₁ hq'.1]
      refine integral_mono_ae
        ((integrable_orProceedReal c hbF hbP hQ v (hnonneg v) (hint v) rest₁ hq'.1).add
          (integrable_const _))
        (integrable_orProceedReal c hbF hbP hQ v (hnonneg v) (hint v) (rest₁ ++ p₂) hq'.1) ?_
      filter_upwards [hnonneg v] with s hs
      rw [add_assoc]
      exact add_le_add le_rfl (ih (some v) ⟨residualAfterReal_nonneg hQ,
        residualAfterReal_le hQ hs hq'.2⟩)
    have hmin := min_le_right (orProceedReal c bF bP Q law v rest₁ q)
      (preventiveCost c bP prev (some v) + orProceedReal c bF bP Q law v rest₁ Q)
    exact le_min (le_trans (add_le_add (min_le_left _ _) le_rfl) (hproc q hq))
      (by linarith [hproc Q ⟨hQ.le, le_rfl⟩, hmin])

/-- Continuous-support oriented OR recourse is superadditive under path concatenation. -/
theorem orOrientedRecourseReal_append_ge (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP)
    (hPF : bP ≤ bF) {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (law i)] (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s)
    (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i)) (p₁ p₂ : List ι) :
    orOrientedRecourseReal c bF bP Q law p₁ + orOrientedRecourseReal c bF bP Q law p₂ ≤
      orOrientedRecourseReal c bF bP Q law (p₁ ++ p₂) :=
  orCostToGoReal_append_ge c hbP hPF hQ hnonneg hint p₁ p₂ none ⟨hQ.le, le_rfl⟩

/-- Continuous-support unoriented OR recourse is superadditive under path concatenation. -/
theorem orRecourseReal_append_ge (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP) (hPF : bP ≤ bF)
    {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    (p₁ p₂ : List ι) :
    orRecourseReal c bF bP Q law p₁ + orRecourseReal c bF bP Q law p₂ ≤
      orRecourseReal c bF bP Q law (p₁ ++ p₂) := by
  rw [orRecourseReal_def, orRecourseReal_def, orRecourseReal_def]
  refine le_min ?_ ?_
  · exact le_trans (add_le_add (min_le_left _ _) (min_le_left _ _))
      (orOrientedRecourseReal_append_ge c hbP hPF hQ hnonneg hint p₁ p₂)
  · rw [List.reverse_append]
    exact le_trans (add_le_add (min_le_right _ _) (min_le_right _ _))
      ((add_comm _ _).trans_le
        (orOrientedRecourseReal_append_ge c hbP hPF hQ hnonneg hint p₂.reverse p₁.reverse))

/-- Theorem 3 (continuous support): `orRecourseReal` is superadditive on feasible paths. -/
theorem orRecourseReal_isSuperadditive (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP)
    (hPF : bP ≤ bF) {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (law i)] (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s)
    (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i)) (μ : ι → ℝ) (f : ℝ) :
    ∀ p₁ p₂ : List ι, IsFeasiblePath μ f Q p₁ → IsFeasiblePath μ f Q p₂ →
      IsFeasiblePath μ f Q (p₁ ++ p₂) →
      orRecourseReal c bF bP Q law p₁ + orRecourseReal c bF bP Q law p₂ ≤
        orRecourseReal c bF bP Q law (p₁ ++ p₂) :=
  fun p₁ p₂ _ _ _ ↦ orRecourseReal_append_ge c hbP hPF hQ hnonneg hint p₁ p₂

end ContinuousOR

/-! ### 3. Remark 2: DTD as the no-preventive restriction of OR -/

section DTDComparison

variable {ι : Type*}

/-- Continuous-support no-preventive Bellman cost-to-go for the DTD policy ($H^* = +\infty$). -/
@[expose] noncomputable def dtdCostToGoReal (c : MetricCost ι) (bF Q : ℝ) (law : ι → Measure ℝ)
    (_prev : Option ι) : List ι → ℝ → ℝ
  | [], _ => 0
  | v :: rest, q => ∫ s : ℝ, (failureCost c bF v * (failureTripsReal Q s q : ℝ) +
      dtdCostToGoReal c bF Q law (some v) rest (residualAfterReal Q s q)) ∂(law v)

lemma dtdCostToGoReal_def (c : MetricCost ι) (bF Q : ℝ) (law : ι → Measure ℝ)
    (prev : Option ι) (v : ι) (rest : List ι) (q : ℝ) :
    dtdCostToGoReal c bF Q law prev (v :: rest) q = ∫ s : ℝ, (failureCost c bF v *
      (failureTripsReal Q s q : ℝ) + dtdCostToGoReal c bF Q law (some v) rest
        (residualAfterReal Q s q)) ∂(law v) := rfl

@[simp] lemma dtdCostToGoReal_nil (c : MetricCost ι) (bF Q : ℝ) (law : ι → Measure ℝ)
    (prev : Option ι) (q : ℝ) : dtdCostToGoReal c bF Q law prev [] q = 0 := rfl

lemma dtdCostToGoReal_nonneg (c : MetricCost ι) {bF : ℝ} (hbF : 0 ≤ bF) (Q : ℝ)
    (law : ι → Measure ℝ) (prev : Option ι) (p : List ι) (q : ℝ) :
    0 ≤ dtdCostToGoReal c bF Q law prev p q := by
  induction p generalizing prev q with
  | nil => rw [dtdCostToGoReal_nil]
  | cons v rest ih =>
    rw [dtdCostToGoReal_def]
    exact integral_nonneg fun s ↦ add_nonneg
      (mul_nonneg (failureCost_nonneg c hbF v) (Nat.cast_nonneg _)) (ih _ _)

lemma measurable_dtdCostToGoReal (c : MetricCost ι) (bF Q : ℝ) (law : ι → Measure ℝ)
    [∀ i, SFinite (law i)] (prev : Option ι) (p : List ι) :
    Measurable (dtdCostToGoReal c bF Q law prev p) := by
  induction p generalizing prev with
  | nil => change Measurable fun _ : ℝ ↦ (0 : ℝ); exact measurable_const
  | cons v rest ih => exact measurable_bellmanStep c bF Q v (ih (some v))

private lemma dtdCostToGoReal_le_const_aux (c : MetricCost ι) {bF : ℝ} (hbF : 0 ≤ bF)
    {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    (prev : Option ι) (p : List ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 ≤ q → dtdCostToGoReal c bF Q law prev p q ≤ C := by
  induction p generalizing prev with
  | nil => exact ⟨0, le_rfl, fun _ _ ↦ by rw [dtdCostToGoReal_nil]⟩
  | cons v rest ih =>
    obtain ⟨C_rest, hC_nn, hC_rest⟩ := ih (some v)
    have hdom := (((hint v).div_const Q).add (integrable_const 1)).const_mul
      (failureCost c bF v) |>.add (integrable_const C_rest)
    have hC_int_nn : 0 ≤ ∫ s : ℝ, (failureCost c bF v * (s / Q + 1) + C_rest) ∂(law v) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hnonneg v] with s hs
      exact add_nonneg (mul_nonneg (failureCost_nonneg c hbF v)
        (add_nonneg (div_nonneg hs hQ.le) zero_le_one)) hC_nn
    refine ⟨∫ s : ℝ, (failureCost c bF v * (s / Q + 1) + C_rest) ∂(law v), hC_int_nn, fun q hq ↦ ?_⟩
    refine integral_mono_ae (integrable_bellmanStep c hbF hQ (hnonneg v) (hint v) v
      (measurable_dtdCostToGoReal c bF Q law (some v) rest)
      (dtdCostToGoReal_nonneg c hbF Q law (some v) rest) hC_rest hq) hdom ?_
    filter_upwards [hnonneg v] with s hs
    exact add_le_add (mul_le_mul_of_nonneg_left (failureTripsReal_le_div_add_one hQ hs hq)
      (failureCost_nonneg c hbF v)) (hC_rest _ (residualAfterReal_nonneg hQ))

lemma integrable_dtdCostToGoReal (c : MetricCost ι) {bF : ℝ} (hbF : 0 ≤ bF)
    {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    (v : ι) (rest : List ι) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun s : ℝ ↦ failureCost c bF v * (failureTripsReal Q s q : ℝ) +
      dtdCostToGoReal c bF Q law (some v) rest (residualAfterReal Q s q)) (law v) := by
  obtain ⟨C, _, hC⟩ := dtdCostToGoReal_le_const_aux c hbF hQ hnonneg hint (some v) rest
  exact integrable_bellmanStep c hbF hQ (hnonneg v) (hint v) v
    (measurable_dtdCostToGoReal c bF Q law (some v) rest)
    (dtdCostToGoReal_nonneg c hbF Q law (some v) rest) hC hq

theorem orCostToGoReal_le_dtdCostToGoReal (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF)
    (hbP : 0 ≤ bP) {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (law i)] (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s)
    (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    (prev : Option ι) (p : List ι) {q : ℝ} (hq : 0 ≤ q) :
    orCostToGoReal c bF bP Q law prev p q ≤ dtdCostToGoReal c bF Q law prev p q := by
  induction p generalizing prev q with
  | nil => rw [orCostToGoReal_nil, dtdCostToGoReal_nil]
  | cons v rest ih =>
    refine le_trans (min_le_left _ _) (integral_mono
      (integrable_orProceedReal c hbF hbP hQ v (hnonneg v) (hint v) rest hq)
      (integrable_dtdCostToGoReal c hbF hQ hnonneg hint v rest hq)
      fun s ↦ add_le_add le_rfl (ih (some v) (residualAfterReal_nonneg hQ)))

theorem orOrientedRecourseReal_le_dtdCostToGoReal (c : MetricCost ι) {bF bP : ℝ}
    (hbF : 0 ≤ bF) (hbP : 0 ≤ bP) {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (law i)] (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s)
    (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i)) (p : List ι) :
    orOrientedRecourseReal c bF bP Q law p ≤ dtdCostToGoReal c bF Q law none p Q :=
  orCostToGoReal_le_dtdCostToGoReal c hbF hbP hQ hnonneg hint none p hQ.le

private lemma nullMeasurableSet_dtdFailureEvent_real {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Q : ℝ) {ξ : ι → Ω → ℝ} (hξ : ∀ i, AEMeasurable (ξ i) P)
    (p : List ι) (j : Fin p.length) (l : ℕ) :
    NullMeasurableSet (dtdFailureEvent Q ξ p j l) P :=
  ((Finset.aemeasurable_fun_sum _ fun _ _ ↦ hξ _).nullMeasurableSet_preimage
    measurableSet_Iic).inter
    ((Finset.aemeasurable_fun_sum _ fun _ _ ↦ hξ _).nullMeasurableSet_preimage measurableSet_Ioi)

private lemma failureTripsReal_full_eq_tsum_indicator {Q S : ℝ} (hQ : 0 < Q) :
    (failureTripsReal Q S Q : ℝ) =
      ∑' l : ℕ, (if ((l + 1 : ℕ) : ℝ) * Q < S then (1 : ℝ) else 0) := by
  by_cases hSQ : S ≤ Q
  · rw [failureTripsReal_eq_zero_of_le hSQ, Nat.cast_zero]
    have hz : ∀ l : ℕ, ¬ ((l : ℝ) + 1) * Q < S := fun l ↦
      not_lt.mpr (hSQ.trans (le_mul_of_one_le_left hQ.le
        (by linarith [show (0 : ℝ) ≤ l from Nat.cast_nonneg l])))
    simp [hz]
  · have hQs : Q < S := not_le.mp hSQ
    rw [failureTripsReal_of_lt hQs]
    set m := Nat.ceil ((S - Q) / Q)
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hQs) hQ)
    have hci := (Nat.ceil_eq_iff hm_pos.ne').mp rfl
    have hm_lt : (m : ℝ) * Q < S := by
      have hm1 : (m : ℝ) - 1 < (S - Q) / Q := by
        rw [Nat.cast_sub hm_pos, Nat.cast_one] at hci; exact hci.1
      linarith [(lt_div_iff₀ hQ).mp hm1]
    have hS_le : S ≤ ((m : ℝ) + 1) * Q := by
      have := (div_le_iff₀ hQ).mp hci.2; linarith
    have hiff : ∀ l : ℕ, ((l : ℝ) + 1) * Q < S ↔ l < m := fun l ↦
      ⟨fun hlt ↦ Nat.lt_of_succ_lt_succ (Nat.cast_lt.mp (by
          push_cast; exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt hS_le) hQ.le)),
       fun hl ↦ by
          have hl1 : (l : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hl
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl1 hQ.le) hm_lt⟩
    rw [tsum_eq_sum (s := Finset.range m) fun l hl ↦ by
      rw [Finset.mem_range, ← hiff] at hl; push_cast; exact ite_eq_right_iff.mpr (absurd · hl)]
    have hsum : ∑ l ∈ Finset.range m, (if ((l + 1 : ℕ) : ℝ) * Q < S then (1 : ℝ) else 0) =
        ∑ _l ∈ Finset.range m, (1 : ℝ) := Finset.sum_congr rfl fun l hl ↦ by
      rw [Finset.mem_range, ← hiff] at hl; push_cast; exact ite_eq_left_iff.mpr (absurd hl)
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma integrable_failureTripsReal_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Q : ℝ} (hQ : 0 < Q) {X Y : Ω → ℝ}
    (hX_m : AEMeasurable X P) (hY_m : AEMeasurable Y P)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hY_nn : ∀ ω, 0 ≤ Y ω) (hX_int : Integrable X P) :
    Integrable (fun ω ↦ (failureTripsReal Q (X ω) (Y ω) : ℝ)) P := by
  refine ((hX_int.div_const Q).add (integrable_const 1)).mono'
    ((measurable_from_top.comp measurable_failureTripsReal).comp_aemeasurable
      (hX_m.prodMk hY_m)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact failureTripsReal_le_div_add_one hQ (hX_nn ω) (hY_nn ω)

private lemma integral_head_tail_failureTripsReal {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} {ξ : ι → Ω → ℝ}
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) (law i) P)
    (hξ_nn : ∀ i ω, 0 ≤ ξ i ω) (hInt : ∀ i, Integrable (ξ i) P)
    {i : ι} {rest : List ι} (hi : i ∉ rest) (j' : Fin rest.length) (q : ℝ) :
    ∫ s : ℝ, ∫ ω, (failureTripsReal Q (ξ (rest[j']) ω)
        (residualAfterReal Q (s + ∑ k : Fin j'.1, ξ (rest[k.1]) ω) q) : ℝ) ∂P ∂(law i) =
      ∫ ω, (failureTripsReal Q (ξ (rest[j']) ω)
        (residualAfterReal Q (ξ i ω + ∑ k : Fin j'.1, ξ (rest[k.1]) ω) q) : ℝ) ∂P := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure (law i) :=
    (hlaw i).isProbabilityMeasure_iff.mp hindep.isProbabilityMeasure
  let Y : Ω → ℝ × ℝ := fun ω ↦ (ξ (rest[j']) ω, ∑ k : Fin j'.1, ξ (rest[k.1]) ω)
  have hY₁ : AEMeasurable (fun ω ↦ ξ (rest[j']) ω) P := (hlaw _).aemeasurable
  have hY₂ : AEMeasurable (fun ω ↦ ∑ k : Fin j'.1, ξ (rest[k.1]) ω) P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ (hlaw _).aemeasurable
  have hdisj : Disjoint ({i} : Finset ι) rest.toFinset := by
    rw [Finset.disjoint_singleton_left, List.mem_toFinset]; exact hi
  let φ₁ : (↥({i} : Finset ι) → ℝ) → ℝ := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
  let φ₂ : (↥rest.toFinset → ℝ) → ℝ × ℝ := fun f ↦
    (f ⟨rest[j'], List.mem_toFinset.mpr (List.getElem_mem j'.isLt)⟩,
     ∑ k : Fin j'.1, f ⟨rest[k.1]'(lt_trans k.isLt j'.isLt),
       List.mem_toFinset.mpr (List.getElem_mem (lt_trans k.isLt j'.isLt))⟩)
  have hindep_XY : IndepFun (ξ i) Y P :=
    (hindep.indepFun_finset₀ ({i} : Finset ι) rest.toFinset hdisj
      fun u ↦ (hlaw u).aemeasurable).comp₀
      (AEMeasurable.of_eval fun u ↦ (hlaw u.1).aemeasurable)
      (AEMeasurable.of_eval fun u ↦ (hlaw u.1).aemeasurable)
      (measurable_pi_apply _ : Measurable φ₁).aemeasurable
      ((measurable_pi_apply _).prodMk
        (Finset.measurable_sum _ fun (k : Fin j'.1) _ ↦ measurable_pi_apply _) :
          Measurable φ₂).aemeasurable
  have hint := integrable_failureTripsReal_of_integrable hQ hY₁
    ((measurable_residualAfterReal_left (Q := Q) (q := q)).comp_aemeasurable
      ((hlaw i).aemeasurable.add hY₂)) (hξ_nn _) (fun _ ↦ residualAfterReal_nonneg hQ)
    (hInt (rest[j']))
  let g : ℝ × (ℝ × ℝ) → ℝ := fun z ↦
    (failureTripsReal Q z.2.1 (residualAfterReal Q (z.1 + z.2.2) q) : ℝ)
  have hg_m : Measurable g := (measurable_from_top.comp measurable_failureTripsReal).comp
    (measurable_snd.fst.prodMk (measurable_residualAfterReal.comp
      ((measurable_fst.add measurable_snd.snd).prodMk (measurable_const (a := q)))))
  have hlaw_Y := hasLaw_map (hY₁.prodMk hY₂)
  have hlaw_pair := hindep_XY.hasLaw_prod (hlaw i) hlaw_Y
  have hint_prod : Integrable g ((law i).prod (P.map Y)) := by
    rw [← hlaw_pair.map_eq]
    exact (integrable_map_measure hg_m.aestronglyMeasurable hlaw_pair.aemeasurable).mpr hint
  have hstep2 : ∀ s : ℝ, ∫ ω, g (s, Y ω) ∂P = ∫ xy : ℝ × ℝ, g (s, xy) ∂(P.map Y) := fun s ↦
    hlaw_Y.integral_comp (hg_m.comp measurable_prodMk_left).aestronglyMeasurable
  change ∫ s : ℝ, ∫ ω, g (s, Y ω) ∂P ∂(law i) = ∫ ω, g (ξ i ω, Y ω) ∂P
  simp_rw [hstep2]
  rw [← integral_prod g hint_prod]
  exact (hlaw_pair.integral_comp hg_m.aestronglyMeasurable).symm

private lemma law_nonneg_and_integrable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {law : ι → Measure ℝ} {ξ : ι → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (ξ i) (law i) P) (hξ_nn : ∀ i ω, 0 ≤ ξ i ω)
    (hInt : ∀ i, Integrable (ξ i) P) :
    (∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) ∧ (∀ i, Integrable (id : ℝ → ℝ) (law i)) :=
  ⟨fun i ↦ (hlaw i).map_eq ▸ (ae_map_iff (hlaw i).aemeasurable measurableSet_Ici).mpr
     (Filter.Eventually.of_forall (hξ_nn i)),
   fun i ↦ by
     rw [← (hlaw i).map_eq, integrable_map_measure measurable_id.aestronglyMeasurable
       (hlaw i).aemeasurable]; exact hInt i⟩

private lemma dtdCostToGoReal_eq_sum_integral {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : MetricCost ι} {bF Q : ℝ} (hbF : 0 ≤ bF) (hQ : 0 < Q)
    {law : ι → Measure ℝ} {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (law i) P) (hξ_nn : ∀ i ω, 0 ≤ ξ i ω)
    (hInt : ∀ i, Integrable (ξ i) P) :
    ∀ p : List ι, p.Nodup → ∀ prev : Option ι, ∀ q : ℝ, q ∈ Set.Icc 0 Q →
      dtdCostToGoReal c bF Q law prev p q =
        ∑ j : Fin p.length, (∫ ω, (failureTripsReal Q (ξ (p[j]) ω)
          (residualAfterReal Q (∑ k : Fin j.1, ξ (p[k.1]) ω) q) : ℝ) ∂P) *
          failureCost c bF (p[j]) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let _ : ∀ i, IsProbabilityMeasure (law i) :=
    fun i ↦ (hlaw i).isProbabilityMeasure_iff.mp hindep.isProbabilityMeasure
  obtain ⟨hnn_law, hint_law⟩ := law_nonneg_and_integrable hlaw hξ_nn hInt
  intro p
  induction p with
  | nil => intro _ _ q _; simp
  | cons i rest ih =>
    intro hnodup prev q hq
    have hf1_int : Integrable
        (fun s ↦ failureCost c bF i * (failureTripsReal Q s q : ℝ)) (law i) := by
      simpa only [add_zero] using integrable_bellmanStep c hbF hQ (hnn_law i) (hint_law i) i
        (measurable_const (a := (0 : ℝ))) (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hq.1
    have hf2_int : Integrable (fun s ↦ dtdCostToGoReal c bF Q law (some i) rest
        (residualAfterReal Q s q)) (law i) := by
      obtain ⟨C, _, hC⟩ := dtdCostToGoReal_le_const_aux c hbF hQ hnn_law hint_law (some i) rest
      have hm : Measurable fun s : ℝ ↦
          dtdCostToGoReal c bF Q law (some i) rest (residualAfterReal Q s q) :=
        (measurable_dtdCostToGoReal c bF Q law (some i) rest).comp measurable_residualAfterReal_left
      refine (integrable_const C).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall
        fun s ↦ ?_)
      rw [Real.norm_of_nonneg (dtdCostToGoReal_nonneg c hbF Q law (some i) rest _)]
      exact hC _ (residualAfterReal_nonneg hQ)
    rw [dtdCostToGoReal_def, integral_add hf1_int hf2_int]
    have hfirst : (∫ s : ℝ, failureCost c bF i * (failureTripsReal Q s q : ℝ) ∂(law i)) =
        (∫ ω, (failureTripsReal Q (ξ i ω) (residualAfterReal Q 0 q) : ℝ) ∂P) *
          failureCost c bF i := by
      rw [show residualAfterReal Q 0 q = q from by
        rw [residualAfterReal_def, failureTripsReal_eq_zero_of_le hq.1]; simp,
        show (∫ s : ℝ, failureCost c bF i * (failureTripsReal Q s q : ℝ) ∂(law i)) =
          (∫ s : ℝ, (failureTripsReal Q s q : ℝ) ∂(law i)) * failureCost c bF i by
          simp_rw [mul_comm (failureCost c bF i)]; exact integral_mul_const _ _]
      exact congrArg (· * _) ((hlaw i).integral_comp
        measurable_failureTripsReal_left.aestronglyMeasurable).symm
    let g : Fin rest.length → ℝ → ℝ := fun j' s ↦ (∫ ω, (failureTripsReal Q (ξ (rest[j']) ω)
      (residualAfterReal Q (s + ∑ k : Fin j'.1, ξ (rest[k.1]) ω) q) : ℝ) ∂P) *
      failureCost c bF (rest[j'])
    have hf2_ae : (fun s ↦ dtdCostToGoReal c bF Q law (some i) rest
        (residualAfterReal Q s q)) =ᵐ[law i] fun s ↦ ∑ j' : Fin rest.length, g j' s := by
      filter_upwards [hnn_law i] with s hs
      rw [ih (List.nodup_cons.mp hnodup).2 (some i) (residualAfterReal Q s q)
        ⟨residualAfterReal_nonneg hQ, residualAfterReal_le hQ hs hq.2⟩]
      refine Finset.sum_congr rfl fun j' _ ↦ congrArg (· * _) (integral_congr_ae
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only; rw [residualAfterReal_add hQ (Finset.sum_nonneg fun k _ ↦ hξ_nn _ ω)]))
    have hg_int : ∀ j' : Fin rest.length, Integrable (g j') (law i) := fun j' ↦ by
      let Y : Ω → ℝ × ℝ := fun ω ↦ (ξ (rest[j']) ω, ∑ k : Fin j'.1, ξ (rest[k.1]) ω)
      have hY_m : AEMeasurable Y P := (hlaw (rest[j'])).aemeasurable.prodMk
        (Finset.aemeasurable_fun_sum _ fun (k : Fin j'.1) _ ↦ (hlaw (rest[k.1])).aemeasurable)
      have hlaw_Y := hasLaw_map hY_m
      let _ : IsProbabilityMeasure (P.map Y) :=
        hlaw_Y.isProbabilityMeasure_iff.mp hindep.isProbabilityMeasure
      let G : ℝ × (ℝ × ℝ) → ℝ := fun z ↦
        (failureTripsReal Q z.2.1 (residualAfterReal Q (z.1 + z.2.2) q) : ℝ)
      have hG_m : Measurable G := (measurable_from_top.comp measurable_failureTripsReal).comp
        (measurable_snd.fst.prodMk (measurable_residualAfterReal.comp
          ((measurable_fst.add measurable_snd.snd).prodMk (measurable_const (a := q)))))
      have hg_eq : g j' = fun s ↦
          (∫ xy : ℝ × ℝ, G (s, xy) ∂(P.map Y)) * failureCost c bF (rest[j']) := funext fun s ↦
        congrArg (· * _) (hlaw_Y.integral_comp
          (hG_m.comp measurable_prodMk_left).aestronglyMeasurable)
      have hm_g : Measurable (g j') :=
        hg_eq ▸ hG_m.stronglyMeasurable.integral_prod_right'.measurable.mul_const _
      refine (integrable_const ((∫ ω, (ξ (rest[j']) ω / Q + 1) ∂P) *
        |failureCost c bF (rest[j'])|)).mono' hm_g.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]
      have hint_trip := integrable_failureTripsReal_of_integrable hQ (hlaw (rest[j'])).aemeasurable
        ((measurable_residualAfterReal_left (Q := Q) (q := q)).comp_aemeasurable
          ((aemeasurable_const (b := s)).add
            (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin j'.1))
              fun k _ ↦ (hlaw (rest[k.1])).aemeasurable)))
        (hξ_nn _) (fun _ ↦ residualAfterReal_nonneg hQ) (hInt (rest[j']))
      exact mul_le_mul_of_nonneg_right (integral_mono hint_trip
        (((hInt (rest[j'])).div_const Q).add (integrable_const 1)) fun ω ↦
          failureTripsReal_le_div_add_one hQ (hξ_nn _ ω) (residualAfterReal_nonneg hQ))
            (abs_nonneg _)
    have hsecond : (∫ s : ℝ, dtdCostToGoReal c bF Q law (some i) rest (residualAfterReal Q s q)
        ∂(law i)) = ∑ j' : Fin rest.length, (∫ ω, (failureTripsReal Q (ξ (rest[j']) ω)
          (residualAfterReal Q (ξ i ω + ∑ k : Fin j'.1, ξ (rest[k.1]) ω) q) : ℝ) ∂P) *
          failureCost c bF (rest[j']) := by
      rw [integral_congr_ae hf2_ae, integral_finsetSum _ fun j' _ ↦ hg_int j']
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      change ∫ s : ℝ, g j' s ∂(law i) = _
      rw [integral_mul_const, integral_head_tail_failureTripsReal hQ hindep hlaw hξ_nn hInt
        (List.nodup_cons.mp hnodup).1 j' q]
    rw [hfirst, hsecond]; symm
    rw [← (finCongr List.length_cons).symm.sum_comp, Fin.sum_univ_succ]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j' _ ↦ congrArg (· * _)
      (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        have hsum : (∑ k : Fin (j'.1 + 1), ξ ((i :: rest)[k.1]) ω) =
            ξ i ω + ∑ k : Fin j'.1, ξ (rest[k.1]) ω := by rw [Fin.sum_univ_succ]; simp
        change (failureTripsReal Q (ξ (rest[j']) ω)
          (residualAfterReal Q (∑ k : Fin (j'.1 + 1), ξ ((i :: rest)[k.1]) ω) q) : ℝ) = _
        rw [hsum])))

private lemma ofReal_failureTripsReal_residualAfterReal_eq_tsum {ι Ω : Type*} {Q : ℝ}
    (hQ : 0 < Q) (ξ : ι → Ω → ℝ) (hξ_nn : ∀ i ω, 0 ≤ ξ i ω) (p : List ι)
    (j : Fin p.length) (ω : Ω) :
    ENNReal.ofReal (failureTripsReal Q (ξ (p[j]) ω)
        (residualAfterReal Q (∑ k : Fin j.1, ξ (p[k.1]) ω) Q) : ℝ) =
      ∑' l : ℕ, (dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal) ω := by
  let S_pre : ℝ := ∑ k : Fin j.1, ξ (p[k.1]) ω
  let X_j : ℝ := ξ (p[j]) ω; let S_post : ℝ := S_pre + X_j
  have hX_nn : 0 ≤ X_j := hξ_nn _ ω
  have hreal_diff : (failureTripsReal Q X_j (residualAfterReal Q S_pre Q) : ℝ) =
      (failureTripsReal Q S_post Q : ℝ) - (failureTripsReal Q S_pre Q : ℝ) := by
    have : (failureTripsReal Q S_post Q : ℝ) = (failureTripsReal Q S_pre Q : ℝ) +
        (failureTripsReal Q X_j (residualAfterReal Q S_pre Q) : ℝ) := by
      exact_mod_cast failureTripsReal_add hQ hX_nn
    linarith
  have hmem_iff : ∀ l : ℕ, ω ∈ dtdFailureEvent Q ξ p j l ↔
      S_pre ≤ ((l + 1 : ℕ) : ℝ) * Q ∧ ((l + 1 : ℕ) : ℝ) * Q < S_post := fun l ↦ by
    rw [mem_dtdFailureEvent_iff]
    have hs2 : (∑ k : Fin (j.1 + 1), ξ (p[k.1]) ω) = S_post := by
      rw [Fin.sum_univ_castSucc]
      simp [S_post, S_pre, X_j, Fin.val_castSucc]
    rw [hs2]
  have h_ind_real : ∀ l : ℕ,
      ((dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal) ω).toReal =
        (if ((l + 1 : ℕ) : ℝ) * Q < S_post then (1 : ℝ) else 0) -
          (if ((l + 1 : ℕ) : ℝ) * Q < S_pre then (1 : ℝ) else 0) := fun l ↦ by
    by_cases hm : ω ∈ dtdFailureEvent Q ξ p j l
    · obtain ⟨h1, h2⟩ := (hmem_iff l).mp hm
      rw [Set.indicator_of_mem hm, Pi.one_apply, ENNReal.toReal_one, ite_eq_left_iff.mpr
        (absurd h2), ite_eq_right_iff.mpr (absurd · (not_lt.mpr h1)), sub_zero]
    · rw [Set.indicator_of_notMem hm, ENNReal.toReal_zero]
      have hnot := mt (hmem_iff l).mpr hm
      by_cases hpost : ((l + 1 : ℕ) : ℝ) * Q < S_post
      · have hpre := Classical.byContradiction fun hc ↦ hnot ⟨not_lt.mp hc, hpost⟩
        rw [ite_eq_left_iff.mpr (absurd hpost), ite_eq_left_iff.mpr (absurd hpre), sub_self]
      · have hpre : ¬ ((l + 1 : ℕ) : ℝ) * Q < S_pre :=
          fun h ↦ hpost (lt_of_lt_of_le h (le_add_of_nonneg_right hX_nn))
        rw [ite_eq_right_iff.mpr (absurd · hpost), ite_eq_right_iff.mpr (absurd · hpre), sub_zero]
  let M : ℕ := Nat.ceil (S_post / Q)
  have hnot_lt : ∀ y : ℝ, y ≤ S_post → ∀ l ∉ Finset.range M, ¬ ((l + 1 : ℕ) : ℝ) * Q < y :=
    fun y hy l hl hlt ↦ by
      have h1 : S_post ≤ (M : ℝ) * Q := (div_le_iff₀ hQ).mp (Nat.le_ceil _)
      have h2 : (M : ℝ) * Q < ((l + 1 : ℕ) : ℝ) * Q := mul_lt_mul_of_pos_right
        (by exact_mod_cast Nat.lt_succ_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hl))) hQ
      linarith
  have hsupp_ind : ∀ l ∉ Finset.range M,
      (dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal) ω = 0 := fun l hl ↦
    Set.indicator_of_notMem (fun hm ↦ hnot_lt S_post le_rfl l hl ((hmem_iff l).mp hm).2) _
  have htsum_real :
      (∑' l : ℕ, ((dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal) ω).toReal) =
        (failureTripsReal Q X_j (residualAfterReal Q S_pre Q) : ℝ) := by
    simp_rw [h_ind_real]
    rw [(summable_of_ne_finset_zero (s := Finset.range M) fun l hl ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (hnot_lt S_post le_rfl l hl)).tsum_sub
        (summable_of_ne_finset_zero (s := Finset.range M) fun l hl ↦
          ite_eq_right_iff.mpr fun h ↦
            absurd h (hnot_lt S_pre (le_add_of_nonneg_right hX_nn) l hl)),
      ← failureTripsReal_full_eq_tsum_indicator hQ (S := S_post),
      ← failureTripsReal_full_eq_tsum_indicator hQ (S := S_pre), hreal_diff]
  symm
  rw [tsum_eq_sum hsupp_ind, ← show (∑ l ∈ Finset.range M,
      ((dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal) ω).toReal) =
      (failureTripsReal Q X_j (residualAfterReal Q S_pre Q) : ℝ) from htsum_real ▸
    (tsum_eq_sum fun l hl ↦ by rw [hsupp_ind l hl, ENNReal.toReal_zero]).symm,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun l _ ↦ (ENNReal.ofReal_toReal (ne_of_lt
    (lt_of_le_of_lt (Set.indicator_le (fun _ _ ↦ le_rfl) ω) ENNReal.one_lt_top))).symm

/-- Remark 2 (continuous equivalence): `dtdCostToGoReal` equals `dtdOrientedRecourse`. -/
theorem dtdCostToGoReal_eq_dtdOrientedRecourse {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : MetricCost ι} {bF Q : ℝ} (hbF : 0 ≤ bF) (hQ : 0 < Q)
    {law : ι → Measure ℝ} {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (law i) P) (hξ_nn : ∀ i ω, 0 ≤ ξ i ω)
    (hInt : ∀ i, Integrable (ξ i) P) {p : List ι} (hp : p.Nodup) :
    dtdCostToGoReal c bF Q law none p Q = dtdOrientedRecourse c bF Q P ξ p := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [dtdCostToGoReal_eq_sum_integral hbF hQ hindep hlaw hξ_nn hInt p hp none Q ⟨hQ.le, le_rfl⟩,
    dtdOrientedRecourse_def]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
  have hint_trip : Integrable (fun ω ↦ (failureTripsReal Q (ξ (p[j]) ω)
      (residualAfterReal Q (∑ k : Fin j.1, ξ (p[k.1]) ω) Q) : ℝ)) P :=
    integrable_failureTripsReal_of_integrable hQ (hlaw (p[j])).aemeasurable
      ((measurable_residualAfterReal_left (Q := Q) (q := Q)).comp_aemeasurable
        (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin j.1))
          fun k _ ↦ (hlaw (p[k.1])).aemeasurable))
      (hξ_nn _) (fun _ ↦ residualAfterReal_nonneg hQ) (hInt (p[j]))
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    hint_trip.aestronglyMeasurable]
  simp_rw [ofReal_failureTripsReal_residualAfterReal_eq_tsum hQ ξ hξ_nn p j]
  have hnull : ∀ l, NullMeasurableSet (dtdFailureEvent Q ξ p j l) P := fun l ↦
    nullMeasurableSet_dtdFailureEvent_real Q (fun i ↦ (hlaw i).aemeasurable) p j l
  have hmeas_ind : ∀ l : ℕ,
      AEMeasurable ((dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal)) P :=
    fun l ↦ aemeasurable_const.indicator₀ (hnull l)
  rw [lintegral_tsum hmeas_ind]
  have hlint : ∀ l, ∫⁻ ω, (dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal) ω ∂P =
      P (dtdFailureEvent Q ξ p j l) := fun l ↦ by rw [lintegral_indicator₀ (hnull l)]; simp
  simp_rw [hlint]
  rw [ENNReal.tsum_toReal_eq (fun l ↦ measure_ne_top P _)]; rfl

/-- Remark 2 (continuous oriented): $\bar{\mathcal{Q}}^{\mathrm{OR}}_p \le
\bar{\mathcal{Q}}^{\mathrm{DTD}}_p$. -/
theorem orOrientedRecourseReal_le_dtdOrientedRecourse {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (c : MetricCost ι) {bF bP Q : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    (hQ : 0 < Q) {law : ι → Measure ℝ} {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (law i) P) (hξ_nn : ∀ i ω, 0 ≤ ξ i ω)
    (hInt : ∀ i, Integrable (ξ i) P) {p : List ι} (hp : p.Nodup) :
    orOrientedRecourseReal c bF bP Q law p ≤ dtdOrientedRecourse c bF Q P ξ p := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let _ : ∀ i, IsProbabilityMeasure (law i) :=
    fun i ↦ (hlaw i).isProbabilityMeasure_iff.mp hindep.isProbabilityMeasure
  obtain ⟨hnn, hint⟩ := law_nonneg_and_integrable hlaw hξ_nn hInt
  exact (orOrientedRecourseReal_le_dtdCostToGoReal c hbF hbP hQ hnn hint p).trans_eq
    (dtdCostToGoReal_eq_dtdOrientedRecourse hbF hQ hindep hlaw hξ_nn hInt hp)

/-- Remark 2 (continuous unoriented): $\mathcal{Q}^{\mathrm{OR}}_p \le
\mathcal{Q}^{\mathrm{DTD}}_p$. -/
theorem orRecourseReal_le_dtdRecourse {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (c : MetricCost ι) {bF bP Q : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    (hQ : 0 < Q) {law : ι → Measure ℝ} {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (law i) P) (hξ_nn : ∀ i ω, 0 ≤ ξ i ω)
    (hInt : ∀ i, Integrable (ξ i) P) {p : List ι} (hp : p.Nodup) :
    orRecourseReal c bF bP Q law p ≤ dtdRecourse c bF Q P ξ p := by
  rw [orRecourseReal_def, dtdRecourse_def]
  exact min_le_min
    (orOrientedRecourseReal_le_dtdOrientedRecourse c hbF hbP hQ hindep hlaw hξ_nn hInt hp)
    (orOrientedRecourseReal_le_dtdOrientedRecourse c hbF hbP hQ hindep hlaw hξ_nn hInt
      (List.nodup_reverse.mpr hp))

/-- Discrete comparison: `orCostToGo` never exceeds `dtdNoPreventiveBellman` for `q ≤ Q`. -/
theorem orCostToGo_le_dtdNoPreventiveBellman (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF)
    (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ}
    [∀ i, IsProbabilityMeasure (ν i)] (hint : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i))
    (prev : Option ι) (p : List ι) {q : ℕ} (hq : q ≤ Q) :
    orCostToGo c bF bP Q ν prev p q ≤ dtdNoPreventiveBellman c bF Q ν p q := by
  induction p generalizing prev q with
  | nil => rw [orCostToGo_nil, dtdNoPreventiveBellman_nil]
  | cons v rest ih =>
    rw [orCostToGo_cons]; refine le_trans (min_le_left _ _) ?_
    rw [orProceed_def, dtdNoPreventiveBellman_cons]
    let M : ℝ := ∑ q' ∈ Finset.range (Q + 1), dtdNoPreventiveBellman c bF Q ν rest q'
    have hs1 : Summable fun s : ℕ ↦ (ν v).real {s} := summable_measure_toReal
      (fun s ↦ measurableSet_singleton s) (fun _ _ h ↦ Set.disjoint_singleton.mpr h)
    have hs2 : Summable fun s : ℕ ↦ (s : ℝ) * (ν v).real {s} := by
      have h := hint v; rw [← Measure.sum_smul_dirac (ν v)] at h
      simpa [Measure.real, mul_comm] using h.summable_of_dirac
    have hsum_dtd : Summable fun s : ℕ ↦ (ν v).real {s} * ((failureTrips Q s q : ℝ) *
        failureCost c bF v + dtdNoPreventiveBellman c bF Q ν rest (residualAfter Q s q)) := by
      refine Summable.of_nonneg_of_le (fun s ↦ mul_nonneg measureReal_nonneg (add_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (failureCost_nonneg c hbF v))
          (dtdNoPreventiveBellman_nonneg c hbF Q ν rest _))) (fun s ↦ ?_)
        ((hs2.mul_left (failureCost c bF v / (Q : ℝ))).add (hs1.mul_left (failureCost c bF v + M)))
      have hD : dtdNoPreventiveBellman c bF Q ν rest (residualAfter Q s q) ≤ M :=
        Finset.single_le_sum (f := fun r ↦ dtdNoPreventiveBellman c bF Q ν rest r)
          (fun _ _ ↦ dtdNoPreventiveBellman_nonneg c hbF Q ν rest _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (residualAfter_le hQ hq)))
      have htrips := mul_le_mul_of_nonneg_right (failureTrips_le_div_add_one hQ (q := q) (s := s))
        (failureCost_nonneg c hbF v)
      have hdiv : ((s : ℝ) / (Q : ℝ) + 1) * failureCost c bF v =
          (failureCost c bF v / (Q : ℝ)) * (s : ℝ) + failureCost c bF v := by ring
      have hle : (failureTrips Q s q : ℝ) * failureCost c bF v +
          dtdNoPreventiveBellman c bF Q ν rest (residualAfter Q s q) ≤
          (failureCost c bF v / (Q : ℝ)) * (s : ℝ) + (failureCost c bF v + M) := by linarith
      exact (mul_le_mul_of_nonneg_left hle measureReal_nonneg).trans_eq (by ring)
    refine (summable_orProceed c hbF hbP hQ v (hint v) rest q).tsum_le_tsum (fun s ↦ ?_) hsum_dtd
    exact (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (ih (some v) (residualAfter_le hQ hq))) measureReal_nonneg).trans_eq
      (by ring)

/-- Remark 2 (discrete oriented): `orOrientedRecourse ≤ dtdOrientedRecourse` for `Nodup` paths. -/
theorem orOrientedRecourse_le_dtdOrientedRecourse {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (ν i) P) (hInt : ∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P)
    {p : List ι} (hp : p.Nodup) :
    orOrientedRecourse c bF bP Q ν p ≤
      dtdOrientedRecourse c bF (Q : ℝ) P (fun i ω ↦ (ξ i ω : ℝ)) p := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have _ : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ (hlaw i).isProbabilityMeasure_iff.mp hindep.isProbabilityMeasure
  have hint_ν : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i) := fun i ↦ by
    rw [← (hlaw i).map_eq, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (hlaw i).aemeasurable]; exact hInt i
  exact (orCostToGo_le_dtdNoPreventiveBellman c hbF hbP hQ hint_ν none p le_rfl).trans
    (dtdNoPreventiveBellman_eq_dtdOrientedRecourse hQ hindep hlaw hInt hp).le

/-- Remark 2 (discrete unoriented): `orRecourse ≤ dtdRecourse` for `Nodup` paths. -/
theorem orRecourse_le_dtdRecourse {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (ν i) P) (hInt : ∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P)
    {p : List ι} (hp : p.Nodup) :
    orRecourse c bF bP Q ν p ≤ dtdRecourse c bF (Q : ℝ) P (fun i ω ↦ (ξ i ω : ℝ)) p := by
  rw [orRecourse_def, dtdRecourse_def]
  exact min_le_min (orOrientedRecourse_le_dtdOrientedRecourse c hbF hbP hQ hindep hlaw hInt hp)
    (orOrientedRecourse_le_dtdOrientedRecourse c hbF hbP hQ hindep hlaw hInt
      (List.nodup_reverse.mpr hp))

end DTDComparison

/-! ### 4. Euclidean radial energy bound and Basic-VRPSD single-route optimality -/

section EuclideanAndConcat

/-- Two-dimensional Euclidean space $\mathbb{R}^2$. -/
abbrev Euc2 := EuclideanSpace ℝ (Fin 2)

/-- Map depot `none` to `0 : Euc2` and customer `some i` to `x i`. -/
@[expose] def eucPt {n : ℕ} (x : Fin n → Euc2) : Option (Fin n) → Euc2
  | none => 0
  | some i => x i

@[simp] lemma eucPt_none {n : ℕ} (x : Fin n → Euc2) : eucPt x none = 0 := rfl
@[simp] lemma eucPt_some {n : ℕ} (x : Fin n → Euc2) (i : Fin n) : eucPt x (some i) = x i := rfl

/-- Euclidean `MetricCost` on `Fin n` with depot at the origin. -/
@[expose] noncomputable def eucMetricCost {n : ℕ} (x : Fin n → Euc2) : MetricCost (Fin n) where
  cost := Sym2.lift ⟨fun u v ↦ ‖eucPt x u - eucPt x v‖, fun u v ↦ norm_sub_rev _ _⟩
  nonneg e := by rcases e with ⟨u, v⟩; simp only [Sym2.lift_mk]; exact norm_nonneg _
  diag_zero u := by simp
  triangle u v w := by simp only [Sym2.lift_mk]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _

@[simp] lemma eucMetricCost_cost {n : ℕ} (x : Fin n → Euc2) (u v : Option (Fin n)) :
    (eucMetricCost x).cost s(u, v) = ‖eucPt x u - eucPt x v‖ := rfl

lemma failureCost_eucMetricCost {n : ℕ} (x : Fin n → Euc2) (bF : ℝ) (i : Fin n) :
    failureCost (eucMetricCost x) bF i = bF + 2 * ‖x i‖ := by simp [failureCost_def]

lemma preventiveCost_eucMetricCost {n : ℕ} (x : Fin n → Euc2) (bP : ℝ) (u : Option (Fin n))
    (i : Fin n) : preventiveCost (eucMetricCost x) bP u (some i) =
      bP + ‖eucPt x u‖ + ‖x i‖ - ‖eucPt x u - x i‖ := by simp [preventiveCost_def]

/-- Total Euclidean length $L(p)$ of route `(0, p, 0)`. -/
@[expose] noncomputable def routeLen {n : ℕ} (x : Fin n → Euc2) : List (Fin n) → ℝ
  | [] => 0
  | a :: rest => ‖x a‖ + pathFlow (eucMetricCost x).cost (a :: rest) +
      ‖x ((a :: rest).getLast (List.cons_ne_nil a rest))‖

@[simp] lemma routeLen_nil {n : ℕ} (x : Fin n → Euc2) : routeLen x [] = 0 := rfl

lemma routeLen_cons {n : ℕ} (x : Fin n → Euc2) (a : Fin n) (rest : List (Fin n)) :
    routeLen x (a :: rest) = ‖x a‖ + pathFlow (eucMetricCost x).cost (a :: rest) +
      ‖x ((a :: rest).getLast (List.cons_ne_nil a rest))‖ := rfl

lemma routeLen_eq_firstStage {n : ℕ} (x : Fin n → Euc2) (p : List (Fin n)) :
    routeLen x p = (eucMetricCost x).cost s(none, p.head?) +
      pathFlow (eucMetricCost x).cost p + (eucMetricCost x).cost s(p.getLast?, none) := by
  cases p with
  | nil => simp
  | cons a rest =>
    rw [routeLen_cons, List.head?_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil a rest)]
    simp

lemma routeLen_reverse {n : ℕ} (x : Fin n → Euc2) (p : List (Fin n)) :
    routeLen x p.reverse = routeLen x p := by
  rw [routeLen_eq_firstStage, routeLen_eq_firstStage, List.head?_reverse, List.getLast?_reverse,
    pathFlow_reverse, Sym2.eq_swap, Sym2.eq_swap (a := p.head?)]
  ring

private noncomputable def tailLenOpt {n : ℕ} (x : Fin n → Euc2) :
    Option (Fin n) → List (Fin n) → ℝ
  | prev, [] => ‖eucPt x prev‖
  | prev, v :: rest => ‖eucPt x prev - x v‖ + tailLenOpt x (some v) rest

private lemma tailLenOpt_none_eq_routeLen {n : ℕ} (x : Fin n → Euc2) (p : List (Fin n)) :
    tailLenOpt x none p = routeLen x p := by
  have hsome : ∀ (a : Fin n) (rest : List (Fin n)), tailLenOpt x (some a) rest =
      pathFlow (eucMetricCost x).cost (a :: rest) +
        ‖x ((a :: rest).getLast (List.cons_ne_nil a rest))‖ := fun a rest ↦ by
    induction rest generalizing a with
    | nil => simp [tailLenOpt]
    | cons b bs ih =>
      change ‖x a - x b‖ + tailLenOpt x (some b) bs = _
      rw [ih b, pathFlow_cons_cons, eucMetricCost_cost, List.getLast_cons (List.cons_ne_nil b bs)]
      simp only [eucPt_some]; ring
  cases p with
  | nil => simp [tailLenOpt]
  | cons a rest =>
    change ‖(0 : Euc2) - x a‖ + tailLenOpt x (some a) rest = _
    rw [zero_sub, norm_neg, hsome a rest, routeLen_cons]; ring

private lemma tailLenOpt_add_orCostToGoReal_ge {n : ℕ} (x : Fin n → Euc2) {Q : ℝ} (hQ : 0 < Q)
    {law : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    (prev : Option (Fin n)) (p : List (Fin n)) {q : ℝ} (hq : q ∈ Set.Icc 0 Q) :
    (2 / Q) * (p.map (fun i ↦ (∫ s : ℝ, s ∂(law i)) * ‖x i‖)).sum +
        ‖eucPt x prev‖ * (1 - 2 * q / Q) ≤
      tailLenOpt x prev p + orCostToGoReal (eucMetricCost x) 0 0 Q law prev p q := by
  induction p generalizing prev q with
  | nil =>
    simp only [List.map_nil, List.sum_nil, mul_zero, zero_add, tailLenOpt, orCostToGoReal_nil,
      add_zero]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by linarith [div_nonneg (mul_nonneg zero_le_two hq.1) hQ.le])
  | cons v rest ih =>
    have hbranch : ∀ (prev' : Option (Fin n)) (q' : ℝ), q' ∈ Set.Icc 0 Q →
        (2 / Q) * ((v :: rest).map (fun i ↦ (∫ s : ℝ, s ∂(law i)) * ‖x i‖)).sum +
            ‖eucPt x prev'‖ * (1 - 2 * q' / Q) ≤
          ‖eucPt x prev' - x v‖ + tailLenOpt x (some v) rest +
            orProceedReal (eucMetricCost x) 0 0 Q law v rest q' := by
      intro prev' q' hq'
      let K := tailLenOpt x (some v) rest
      have hint_f := integrable_orProceedReal (eucMetricCost x) le_rfl le_rfl hQ v (hnonneg v)
        (hint v) rest hq'.1
      have hsum_int : orProceedReal (eucMetricCost x) 0 0 Q law v rest q' + K =
          ∫ s : ℝ, (failureCost (eucMetricCost x) 0 v * (failureTripsReal Q s q' : ℝ) +
            orCostToGoReal (eucMetricCost x) 0 0 Q law (some v) rest
              (residualAfterReal Q s q') + K) ∂(law v) := by
        rw [orProceedReal_def]; symm
        rw [integral_add hint_f (integrable_const K), integral_const, probReal_univ,
          smul_eq_mul, one_mul]
      let tailR := (2 / Q) * (rest.map (fun i ↦ (∫ s : ℝ, s ∂(law i)) * ‖x i‖)).sum
      let fA : ℝ → ℝ := fun _ ↦ tailR; let fB : ℝ → ℝ := fun s ↦ (2 / Q) * s * ‖x v‖
      let fC : ℝ → ℝ := fun _ ↦ ‖x v‖ * (1 - 2 * q' / Q)
      let fG : ℝ → ℝ := fun s ↦ failureCost (eucMetricCost x) 0 v * (failureTripsReal Q s q' : ℝ) +
        orCostToGoReal (eucMetricCost x) 0 0 Q law (some v) rest (residualAfterReal Q s q')
      have hfA : Integrable fA (law v) := integrable_const tailR
      have hfB : Integrable fB (law v) := ((hint v).const_mul (2 / Q)).mul_const _
      have hfC : Integrable fC (law v) := integrable_const _
      have hae : ∀ᵐ s ∂(law v), fA s + fB s + fC s ≤ fG s + K := by
        filter_upwards [hnonneg v] with s hs
        have hih := ih (some v) ⟨residualAfterReal_nonneg hQ, residualAfterReal_le hQ hs hq'.2⟩
        simp only [eucPt_some] at hih
        have hih' : tailR + ‖x v‖ * (1 - 2 * (residualAfterReal Q s q') / Q) ≤
            K + orCostToGoReal (eucMetricCost x) 0 0 Q law (some v) rest
              (residualAfterReal Q s q') := hih
        dsimp only [fA, fB, fC, fG]; rw [failureCost_eucMetricCost, zero_add]
        rw [residualAfterReal_def] at hih' ⊢
        have hcancel : 2 * ‖x v‖ * (failureTripsReal Q s q' : ℝ) + ‖x v‖ * (1 - 2 *
            ((failureTripsReal Q s q' : ℝ) * Q + q' - s) / Q) =
            (2 / Q) * s * ‖x v‖ + ‖x v‖ * (1 - 2 * q' / Q) := by field_simp [hQ.ne']; ring
        linarith
      have hint_rhs : Integrable (fun s ↦ fA s + fB s + fC s) (law v) := (hfA.add hfB).add hfC
      have hint_lhs : Integrable (fun s ↦ fG s + K) (law v) := hint_f.add (integrable_const K)
      have hint_mono := integral_mono_ae hint_rhs hint_lhs hae
      have hrhs_eval : ∫ s : ℝ, (fA s + fB s + fC s) ∂(law v) =
          (2 / Q) * ((v :: rest).map (fun i ↦ (∫ s : ℝ, s ∂(law i)) * ‖x i‖)).sum +
            ‖x v‖ * (1 - 2 * q' / Q) := by
        have h1 : ∫ s, fA s + fB s + fC s ∂(law v) =
            (∫ s, fA s + fB s ∂(law v)) + ∫ s, fC s ∂(law v) := integral_add (hfA.add hfB) hfC
        have h2 : ∫ s, fA s + fB s ∂(law v) =
            (∫ s, fA s ∂(law v)) + ∫ s, fB s ∂(law v) := integral_add hfA hfB
        rw [h1, h2]; dsimp only [fA, fB, fC]
        rw [integral_const, integral_const, probReal_univ, integral_mul_const, integral_const_mul]
        simp only [smul_eq_mul, one_mul, List.map_cons, List.sum_cons, tailR]; ring
      have h2q : 2 * q' / Q ≤ 2 := (div_le_iff₀ hQ).mpr (by linarith [hq'.2])
      have hα_abs : |1 - 2 * q' / Q| ≤ 1 := abs_le.mpr
        ⟨by linarith, by linarith [div_nonneg (mul_nonneg zero_le_two hq'.1) hQ.le]⟩
      have hnorm : (1 - 2 * q' / Q) * (‖eucPt x prev'‖ - ‖x v‖) ≤ ‖eucPt x prev' - x v‖ :=
        (le_abs_self _).trans ((abs_mul (1 - 2 * q' / Q) _).trans_le ((mul_le_mul hα_abs
          (abs_norm_sub_norm_le (eucPt x prev') (x v)) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)))
      rw [mul_sub, mul_comm _ ‖eucPt x prev'‖, mul_comm _ ‖x v‖] at hnorm
      change _ ≤ ‖eucPt x prev' - x v‖ + K + orProceedReal (eucMetricCost x) 0 0 Q law v rest q'
      dsimp only [fG] at hint_mono; linarith
    rw [orCostToGoReal_cons, show tailLenOpt x prev (v :: rest) =
      ‖eucPt x prev - x v‖ + tailLenOpt x (some v) rest from rfl, add_min]
    refine le_min (hbranch prev q hq) ?_
    have hnone := hbranch none Q ⟨hQ.le, le_rfl⟩
    simp only [eucPt_none, norm_zero, zero_mul, add_zero, zero_sub, norm_neg] at hnone
    have hprev_ge : ‖eucPt x prev‖ * (1 - 2 * q / Q) ≤ ‖eucPt x prev‖ :=
      mul_le_of_le_one_right (norm_nonneg _)
        (by linarith [div_nonneg (mul_nonneg zero_le_two hq.1) hQ.le])
    linarith [preventiveCost_eucMetricCost x 0 prev v]

/-- Radial energy lower bound (continuous support, $b^F = b^P = 0$). -/
theorem routeLen_add_orOrientedRecourseReal_ge_radial {n : ℕ} (x : Fin n → Euc2)
    {Q : ℝ} (hQ : 0 < Q) {law : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    (p : List (Fin n)) :
    (2 / Q) * (p.map (fun i ↦ (∫ s : ℝ, s ∂(law i)) * ‖x i‖)).sum ≤
      routeLen x p + orOrientedRecourseReal (eucMetricCost x) 0 0 Q law p := by
  simpa [tailLenOpt_none_eq_routeLen, orOrientedRecourseReal_def] using
    tailLenOpt_add_orCostToGoReal_ge x hQ hnonneg hint none p ⟨hQ.le, le_rfl⟩

/-- Radial energy lower bound for unoriented OR recourse (`orRecourseReal`). -/
theorem routeLen_add_orRecourseReal_ge_radial {n : ℕ} (x : Fin n → Euc2)
    {Q : ℝ} (hQ : 0 < Q) {law : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    (p : List (Fin n)) :
    (2 / Q) * (p.map (fun i ↦ (∫ s : ℝ, s ∂(law i)) * ‖x i‖)).sum ≤
      routeLen x p + orRecourseReal (eucMetricCost x) 0 0 Q law p := by
  rw [orRecourseReal_def, add_min]
  refine le_min (routeLen_add_orOrientedRecourseReal_ge_radial x hQ hnonneg hint p) ?_
  rw [← routeLen_reverse x p]
  have hrev := routeLen_add_orOrientedRecourseReal_ge_radial x hQ hnonneg hint p.reverse
  rw [List.map_reverse, List.sum_reverse] at hrev; exact hrev

/-- Radial energy lower bound summed over `pathNodes p` when `p.Nodup`. -/
theorem routeLen_add_orOrientedRecourseReal_ge_radial_nodup {n : ℕ} (x : Fin n → Euc2)
    {Q : ℝ} (hQ : 0 < Q) {law : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    {p : List (Fin n)} (hp : p.Nodup) :
    (2 / Q) * ∑ i ∈ pathNodes p, (∫ s : ℝ, s ∂(law i)) * ‖x i‖ ≤
      routeLen x p + orOrientedRecourseReal (eucMetricCost x) 0 0 Q law p := by
  have hsum : ∑ i ∈ pathNodes p, (∫ s : ℝ, s ∂(law i)) * ‖x i‖ =
      (p.map (fun i ↦ (∫ s : ℝ, s ∂(law i)) * ‖x i‖)).sum := by
    rw [pathNodes_def]
    exact (Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl).trans (List.sum_toFinset _ hp)
  rw [hsum]; exact routeLen_add_orOrientedRecourseReal_ge_radial x hQ hnonneg hint p

/-- Upper bound on continuous-support `orCostToGoReal (p₁ ++ p₂)` via preventive boundary trip. -/
theorem orCostToGoReal_append_le {ι : Type*} (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF)
    (hbP : 0 ≤ bP) {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    {p₁ : List ι} (hp₁ : p₁ ≠ []) (p₂ : List ι) (prev : Option ι) {q : ℝ} (hq : 0 ≤ q) :
    orCostToGoReal c bF bP Q law prev (p₁ ++ p₂) q ≤
      orCostToGoReal c bF bP Q law prev p₁ q + preventiveCost c bP p₁.getLast? p₂.head? +
        orOrientedRecourseReal c bF bP Q law p₂ := by
  induction p₁ generalizing prev q with
  | nil => exact absurd rfl hp₁
  | cons v rest₁ ih =>
    have hstep : ∀ (f₁ f₂ : List ι) (K : ℝ),
        (∀ q' : ℝ, 0 ≤ q' →
          orProceedReal c bF bP Q law v f₁ q' ≤ orProceedReal c bF bP Q law v f₂ q' + K) →
        orCostToGoReal c bF bP Q law prev (v :: f₁) q ≤
          orCostToGoReal c bF bP Q law prev (v :: f₂) q + K := fun f₁ f₂ K hle ↦ by
      rw [orCostToGoReal_cons, orCostToGoReal_cons, ← min_add_add_right]
      exact min_le_min (hle q hq) (by linarith [hle Q hQ.le])
    have hproc : ∀ (f₁ f₂ : List ι) (K q' : ℝ), 0 ≤ q' →
        (∀ r : ℝ, 0 ≤ r → orCostToGoReal c bF bP Q law (some v) f₁ r ≤
          orCostToGoReal c bF bP Q law (some v) f₂ r + K) →
        orProceedReal c bF bP Q law v f₁ q' ≤ orProceedReal c bF bP Q law v f₂ q' + K :=
      fun f₁ f₂ K q' hq' hle ↦ by
        rw [orProceedReal_add_const c hbF hbP hQ v (hnonneg v) (hint v) f₂ hq' K, orProceedReal_def]
        refine integral_mono (integrable_orProceedReal c hbF hbP hQ v (hnonneg v) (hint v) f₁ hq')
          ((integrable_orProceedReal c hbF hbP hQ v (hnonneg v) (hint v) f₂ hq').add
            (integrable_const K)) fun s ↦ ?_
        dsimp only; rw [add_assoc]; exact add_le_add le_rfl (hle _ (residualAfterReal_nonneg hQ))
    rw [List.cons_append]
    cases rest₁ with
    | nil =>
      rw [List.nil_append]
      let K := preventiveCost c bP (some v) p₂.head? + orOrientedRecourseReal c bF bP Q law p₂
      refine (hstep p₂ [] K fun q' hq' ↦ hproc p₂ [] K q' hq' fun r _ ↦ ?_).trans
        (by dsimp only [K]; rw [List.getLast?_singleton, add_assoc])
      rw [orCostToGoReal_nil, zero_add]
      cases p₂ with
      | nil => simp [K, preventiveCost_nonneg c hbP (some v) none]
      | cons w tail =>
        dsimp only [K]
        rw [orCostToGoReal_cons, List.head?_cons, orOrientedRecourseReal_cons c bF hbP Q law w tail]
        exact min_le_right _ _
    | cons w ws =>
      let K := preventiveCost c bP (v :: w :: ws).getLast? p₂.head? +
        orOrientedRecourseReal c bF bP Q law p₂
      refine (hstep ((w :: ws) ++ p₂) (w :: ws) K fun q' hq' ↦
        hproc _ _ K q' hq' fun r hr ↦ ?_).trans (by dsimp only [K]; rw [add_assoc])
      have hih := ih (List.cons_ne_nil w ws) (some v) hr
      dsimp only [K]; rwa [List.getLast?_cons_cons, ← add_assoc]

/-- Upper bound on `orOrientedRecourseReal (p₁ ++ p₂)` via a preventive boundary trip. -/
theorem orOrientedRecourseReal_append_le {ι : Type*} (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF)
    (hbP : 0 ≤ bP) {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (law i)] (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s)
    (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i)) (p₁ p₂ : List ι) :
    orOrientedRecourseReal c bF bP Q law (p₁ ++ p₂) ≤
      orOrientedRecourseReal c bF bP Q law p₁ + preventiveCost c bP p₁.getLast? p₂.head? +
        orOrientedRecourseReal c bF bP Q law p₂ := by
  cases p₁ with
  | nil =>
    rw [List.nil_append, orOrientedRecourseReal_nil, zero_add]
    exact le_add_of_nonneg_left (preventiveCost_nonneg c hbP _ _)
  | cons v rest₁ =>
    exact orCostToGoReal_append_le c hbF hbP hQ hnonneg hint (List.cons_ne_nil v rest₁) p₂ none
      hQ.le

/-- Basic-VRPSD concatenation property (continuous support, `bP = 0`). -/
theorem basicVRPSD_concat_le_real {ι : Type*} (c : MetricCost ι) {bF : ℝ} (hbF : 0 ≤ bF)
    {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    (p₁ p₂ : List ι) :
    (c.cost s(none, (p₁ ++ p₂).head?) + pathFlow c.cost (p₁ ++ p₂) +
        c.cost s((p₁ ++ p₂).getLast?, none)) +
      orOrientedRecourseReal c bF 0 Q law (p₁ ++ p₂) ≤
      ((c.cost s(none, p₁.head?) + pathFlow c.cost p₁ + c.cost s(p₁.getLast?, none)) +
        orOrientedRecourseReal c bF 0 Q law p₁) +
      ((c.cost s(none, p₂.head?) + pathFlow c.cost p₂ + c.cost s(p₂.getLast?, none)) +
        orOrientedRecourseReal c bF 0 Q law p₂) := by
  have hrec := orOrientedRecourseReal_append_le c hbF le_rfl hQ hnonneg hint p₁ p₂
  rw [preventiveCost_def] at hrec
  have hpf : ∀ {q₁ q₂ : List ι} (hq₁ : q₁ ≠ []) (hq₂ : q₂ ≠ []), pathFlow c.cost (q₁ ++ q₂) =
      pathFlow c.cost q₁ + c.cost s(some (q₁.getLast hq₁), some (q₂.head hq₂)) +
        pathFlow c.cost q₂ := fun {q₁ q₂} hq₁ hq₂ ↦ by
    induction q₁ with
    | nil => exact absurd rfl hq₁
    | cons a tail ih =>
      cases tail with
      | nil => cases q₂ with | nil => exact absurd rfl hq₂ | cons b _ => simp [pathFlow_cons_cons]
      | cons b rest₁ =>
        have hne : b :: rest₁ ≠ [] := List.cons_ne_nil b rest₁
        change c.cost s(some a, some b) + pathFlow c.cost ((b :: rest₁) ++ q₂) = _
        rw [ih hne, pathFlow_cons_cons, List.getLast_cons hne]; ring
  have hfs : (c.cost s(none, (p₁ ++ p₂).head?) + pathFlow c.cost (p₁ ++ p₂) +
      c.cost s((p₁ ++ p₂).getLast?, none)) + (c.cost s(none, p₁.getLast?) +
      c.cost s(none, p₂.head?) - c.cost s(p₁.getLast?, p₂.head?)) =
      (c.cost s(none, p₁.head?) + pathFlow c.cost p₁ + c.cost s(p₁.getLast?, none)) +
        (c.cost s(none, p₂.head?) + pathFlow c.cost p₂ + c.cost s(p₂.getLast?, none)) := by
    cases p₁ with
    | nil => simp [c.diag_zero]
    | cons a rest₁ =>
      cases p₂ with
      | nil => simp [c.diag_zero, c.cost_symm]
      | cons b rest₂ =>
        have h₁ : a :: rest₁ ≠ [] := List.cons_ne_nil a rest₁
        have h₂ : b :: rest₂ ≠ [] := List.cons_ne_nil b rest₂
        have hne : (a :: rest₁) ++ (b :: rest₂) ≠ [] := List.append_ne_nil_of_left_ne_nil h₁ _
        rw [hpf h₁ h₂, List.head?_append, List.head?_cons, List.head?_cons, Option.some_or,
          List.head_cons, List.getLast?_eq_some_getLast h₁, List.getLast?_eq_some_getLast h₂,
          List.getLast?_eq_some_getLast hne,
          List.getLast_append_of_right_ne_nil (a :: rest₁) (b :: rest₂) h₂,
          c.cost_symm (some ((a :: rest₁).getLast h₁)) none]; ring
  linarith

private lemma basicVRPSD_single_route_aux {ι : Type*} (c : MetricCost ι)
    (oriQ : List ι → ℝ) (h0 : oriQ [] = 0)
    (hcat : ∀ p₁ p₂ : List ι,
      (c.cost s(none, (p₁ ++ p₂).head?) + pathFlow c.cost (p₁ ++ p₂) +
          c.cost s((p₁ ++ p₂).getLast?, none)) + oriQ (p₁ ++ p₂) ≤
        ((c.cost s(none, p₁.head?) + pathFlow c.cost p₁ + c.cost s(p₁.getLast?, none)) + oriQ p₁) +
        ((c.cost s(none, p₂.head?) + pathFlow c.cost p₂ + c.cost s(p₂.getLast?, none)) + oriQ p₂))
    (π : Finset (List ι)) (hnodup : ∀ p ∈ π, p.Nodup)
    (hdisj : Set.Pairwise (π : Set (List ι)) fun p₁ p₂ ↦ Disjoint (pathNodes p₁) (pathNodes p₂)) :
    ∃ p : List ι, p.Nodup ∧ (∀ i, i ∈ p ↔ ∃ r ∈ π, i ∈ r) ∧ ((∃ r ∈ π, r ≠ []) → p ≠ []) ∧
      (c.cost s(none, p.head?) + pathFlow c.cost p + c.cost s(p.getLast?, none)) +
        min (oriQ p) (oriQ p.reverse) ≤
      ∑ r ∈ π, ((c.cost s(none, r.head?) + pathFlow c.cost r + c.cost s(r.getLast?, none)) +
        min (oriQ r) (oriQ r.reverse)) := by
  classical
  let orient : List ι → List ι := fun r ↦ if oriQ r ≤ oriQ r.reverse then r else r.reverse
  have hrev : ∀ r, orient r = r ∨ orient r = r.reverse := fun r ↦ by
    dsimp [orient]; split_ifs <;> simp
  have hmem : ∀ r i, i ∈ orient r ↔ i ∈ r := fun r i ↦ by rcases hrev r with h | h <;> simp [h]
  let L := π.toList.map orient
  have hnodup_L : ∀ l ∈ L, l.Nodup := fun l hl ↦ by
    rcases List.mem_map.mp hl with ⟨r, hr, rfl⟩
    rcases hrev r with h | h <;> simp [h, hnodup r (Finset.mem_toList.mp hr)]
  have hpair_L : L.Pairwise List.Disjoint := by
    rw [List.pairwise_map]
    refine (Finset.nodup_toList π).imp_of_mem fun {a b} ha hb hab x hxa hxb ↦
      Finset.disjoint_left.mp (hdisj (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hab)
        (mem_pathNodes_iff.mpr ((hmem a x).mp hxa)) (mem_pathNodes_iff.mpr ((hmem b x).mp hxb))
  refine ⟨L.flatten, List.nodup_flatten.mpr ⟨hnodup_L, hpair_L⟩, fun i ↦ ?_, ?_, ?_⟩
  · simp only [L, List.mem_flatten, List.mem_map, Finset.mem_toList]
    exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, hi⟩ ↦ ⟨r, hr, (hmem r i).mp hi⟩,
      fun ⟨r, hr, hi⟩ ↦ ⟨orient r, ⟨r, hr, rfl⟩, (hmem r i).mpr hi⟩⟩
  · rintro ⟨r, hr, hne⟩; obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil r hne
    exact List.ne_nil_of_mem (List.mem_flatten.mpr
      ⟨orient r, List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr, rfl⟩, (hmem r a).mpr ha⟩)
  · have hflat : ∀ M : List (List ι),
        (c.cost s(none, M.flatten.head?) + pathFlow c.cost M.flatten +
          c.cost s(M.flatten.getLast?, none)) + oriQ M.flatten ≤
        (M.map fun q ↦ (c.cost s(none, q.head?) + pathFlow c.cost q +
          c.cost s(q.getLast?, none)) + oriQ q).sum := fun M ↦ by
      induction M with
      | nil => simp [c.diag_zero, h0]
      | cons q qs ih =>
        rw [List.flatten_cons, List.map_cons, List.sum_cons]; linarith [hcat q qs.flatten, ih]
    have hfs_rev : ∀ r : List ι,
        c.cost s(none, r.reverse.head?) + pathFlow c.cost r.reverse +
          c.cost s(r.reverse.getLast?, none) =
        c.cost s(none, r.head?) + pathFlow c.cost r + c.cost s(r.getLast?, none) := fun r ↦ by
      rw [List.head?_reverse, List.getLast?_reverse, pathFlow_reverse,
        c.cost_symm r.head? none, c.cost_symm none r.getLast?]; ring
    have hsum : (L.map fun q ↦ (c.cost s(none, q.head?) + pathFlow c.cost q +
        c.cost s(q.getLast?, none)) + oriQ q).sum =
        ∑ r ∈ π, ((c.cost s(none, r.head?) + pathFlow c.cost r + c.cost s(r.getLast?, none)) +
          min (oriQ r) (oriQ r.reverse)) := by
      have hpi : ∑ r ∈ π, ((c.cost s(none, r.head?) + pathFlow c.cost r +
            c.cost s(r.getLast?, none)) + min (oriQ r) (oriQ r.reverse)) =
          (π.toList.map fun r ↦ (c.cost s(none, r.head?) + pathFlow c.cost r +
            c.cost s(r.getLast?, none)) + min (oriQ r) (oriQ r.reverse)).sum := by
        conv_lhs => rw [← Finset.toList_toFinset π, List.sum_toFinset _ (Finset.nodup_toList π)]
      rw [hpi, List.map_map]; congr 1
      refine List.map_congr_left fun r _ ↦ ?_
      dsimp [Function.comp, orient]; split_ifs with hle
      · rw [min_eq_left hle]
      · rw [hfs_rev, min_eq_right (le_of_not_ge hle)]
    linarith [hflat L, min_le_left (oriQ L.flatten) (oriQ L.flatten.reverse)]

/-- Single-route concatenation optimality for continuous-support Basic-VRPSD (`bP = 0`). -/
theorem basicVRPSD_single_route_optimal_real {ι : Type*} (c : MetricCost ι) {bF : ℝ}
    (hbF : 0 ≤ bF) {Q : ℝ} (hQ : 0 < Q) {law : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (law i)]
    (hnonneg : ∀ i, ∀ᵐ s ∂(law i), 0 ≤ s) (hint : ∀ i, Integrable (id : ℝ → ℝ) (law i))
    (π : Finset (List ι)) (hnodup : ∀ p ∈ π, p.Nodup)
    (hdisj : Set.Pairwise (π : Set (List ι)) fun p₁ p₂ ↦ Disjoint (pathNodes p₁) (pathNodes p₂)) :
    ∃ p : List ι, p.Nodup ∧ (∀ i, i ∈ p ↔ ∃ r ∈ π, i ∈ r) ∧ ((∃ r ∈ π, r ≠ []) → p ≠ []) ∧
      (c.cost s(none, p.head?) + pathFlow c.cost p + c.cost s(p.getLast?, none)) +
        orRecourseReal c bF 0 Q law p ≤
      ∑ r ∈ π, ((c.cost s(none, r.head?) + pathFlow c.cost r + c.cost s(r.getLast?, none)) +
        orRecourseReal c bF 0 Q law r) := by
  simpa only [← orRecourseReal_def] using basicVRPSD_single_route_aux c
    (orOrientedRecourseReal c bF 0 Q law) (orOrientedRecourseReal_nil c bF 0 Q law)
    (basicVRPSD_concat_le_real c hbF hQ hnonneg hint) π hnodup hdisj

/-- Single-route concatenation optimality for discrete-support Basic-VRPSD (`bP = 0`). -/
theorem basicVRPSD_single_route_optimal {ι : Type*} (c : MetricCost ι) {bF : ℝ} (hbF : 0 ≤ bF)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (ν i)]
    (hint : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i)) (π : Finset (List ι))
    (hnodup : ∀ p ∈ π, p.Nodup)
    (hdisj : Set.Pairwise (π : Set (List ι)) fun p₁ p₂ ↦ Disjoint (pathNodes p₁) (pathNodes p₂)) :
    ∃ p : List ι, p.Nodup ∧ (∀ i, i ∈ p ↔ ∃ r ∈ π, i ∈ r) ∧ ((∃ r ∈ π, r ≠ []) → p ≠ []) ∧
      (c.cost s(none, p.head?) + pathFlow c.cost p + c.cost s(p.getLast?, none)) +
        orRecourse c bF 0 Q ν p ≤
      ∑ r ∈ π, ((c.cost s(none, r.head?) + pathFlow c.cost r + c.cost s(r.getLast?, none)) +
        orRecourse c bF 0 Q ν r) := by
  simpa only [← orRecourse_def] using basicVRPSD_single_route_aux c
    (orOrientedRecourse c bF 0 Q ν) (orOrientedRecourse_nil c bF 0 Q ν)
    (basicVRPSD_concat_le c hbF hQ hint) π hnodup hdisj

end EuclideanAndConcat

attribute [nolint defsWithUnderscore] failureTripsReal residualAfterReal orCostToGoReal
  orProceedReal orOrientedRecourseReal orRecourseReal dtdCostToGoReal Euc2 eucPt
  eucMetricCost routeLen

end Papers.arxiv_2508_05877
