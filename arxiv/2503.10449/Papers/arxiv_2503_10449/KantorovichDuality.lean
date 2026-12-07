module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Measure transport via
   pseudo-cones", arXiv:2503.10449, https://arxiv.org/abs/2503.10449. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PseudoCone.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Compactness
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.Duality.BoundedAbove

import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.MeasureTheory.Measure.Restrict.Basic

/-!
# Kantorovich Duality for the Logarithmic Cost on Dual Spherical Cone Domains

This module formalizes the logarithmic transport cost, continuous single-variable upper envelopes,
primal supremum, dual infimum, and Kantorovich duality attainment theorem on dual spherical cone
domains $\Omega_{C^\circ}$ and $\Omega_C$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_10449.logInnerCost`, `Papers.arxiv_2503_10449.ennLogInnerCost`:
  logarithmic cost $c(u, v) = -\log |\langle u, v \rangle|$ and its `ℝ≥0∞` lift.
- `Papers.arxiv_2503_10449.dualEnvelope`, `Papers.arxiv_2503_10449.primalEnvelope`:
  continuous finite single-variable upper envelopes bounding `logInnerCost` everywhere.
- `Papers.arxiv_2503_10449.couplingCost`, `Papers.arxiv_2503_10449.primalSup`,
  `Papers.arxiv_2503_10449.IsDualAdmissible`, `Papers.arxiv_2503_10449.dualInf`:
  primal transport supremum $S(\mu, \nu)$ and dual infimum $I(\mu, \nu)$.
- `Papers.arxiv_2503_10449.exists_isCoupling_couplingCost_eq_primalSup`,
  `Papers.arxiv_2503_10449.primalSup_eq_dualInf`,
  `Papers.arxiv_2503_10449.exists_isDualAdmissible_eq_dualInf`,
  `Papers.arxiv_2503_10449.kantorovich_duality_max_min`:
  primal attainment, strong duality $S(\mu, \nu) = I(\mu, \nu)$, and dual attainment.

## Source correspondence

Rolf Schneider, *Measure transport via pseudo-cones*, `arXiv:2503.10449v2`, Section 3 (Part I):
- Equation `(10)`: `logInnerCost`, `ennLogInnerCost`, `logInnerCost_nonneg`,
  `continuous_logInnerCost`.
- Lines 272–278: `isCoupling_iff_measure_cylinders`, `primalSup`, `IsDualAdmissible`, `dualInf`.
- Theorem 2: `primalSup_eq_dualInf`,
  `exists_isCoupling_couplingCost_eq_primalSup`, `exists_isDualAdmissible_eq_dualInf`,
  `kantorovich_duality_max_min`.
- Line 286: `exists_integrable_upper_bound_of_compact_support`.
- Line 292: `exists_lower_bound_of_forall_logInnerCost_le`.

## Formalization Notes

- On line 266, the codomain of $c(u, v) = -\log |\langle u, v \rangle|$ is written $(0, \infty)$,
  whereas line 270 states that $c$ is nonnegative. When $e_0 \in \Omega_C$ is Soltan's unit axis
  vector satisfying $-e_0 \in \Omega_{C^\circ}$, $|\langle -e_0, e_0 \rangle| = 1$ gives
  $c(-e_0, e_0) = 0$ (`exists_logInnerCost_eq_zero`), so the range lies in $[0, \infty)$. All
  subsequent arguments use only $c \ge 0$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_10449

/-! ### Section 1: Polish and local compactness helpers for $\Omega_{C^\circ}$ and $\Omega_C$ -/

section PolishHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma polishSpace_omegaDualCone (C : ProperCone ℝ E) :
    PolishSpace ↥(Convex.omegaDualCone C) := by
  have : PolishSpace (Metric.sphere (0 : E) 1) :=
    (Metric.isClosed_sphere (x := (0 : E)) (ε := 1)).polishSpace
  exact (Convex.isOpen_omegaDualCone C).polishSpace

private lemma polishSpace_omegaCone (C : ProperCone ℝ E) :
    PolishSpace ↥(Convex.omegaCone C) := by
  have : PolishSpace (Metric.sphere (0 : E) 1) :=
    (Metric.isClosed_sphere (x := (0 : E)) (ε := 1)).polishSpace
  exact (Convex.isOpen_omegaCone C).polishSpace

private lemma locallyCompactSpace_omegaDualCone (C : ProperCone ℝ E) :
    LocallyCompactSpace ↥(Convex.omegaDualCone C) :=
  (Convex.isOpen_omegaDualCone C).locallyCompactSpace

private lemma locallyCompactSpace_omegaCone (C : ProperCone ℝ E) :
    LocallyCompactSpace ↥(Convex.omegaCone C) :=
  (Convex.isOpen_omegaCone C).locallyCompactSpace

private lemma nontrivial_of_sphere_nonempty {F : Type*} [NormedAddCommGroup F]
    (h : Nonempty (Metric.sphere (0 : F) 1)) : Nontrivial F := by
  obtain ⟨u⟩ := h
  exact ⟨⟨u.1, 0, fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1⟩⟩

private lemma mem_omegaCone_unit_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ProperCone ℝ F} {x : F} (hx_pos : 0 < ‖x‖) (hx_int : x ∈ interior (C : Set F)) :
    Nonempty ↥(Convex.omegaCone C) := by
  refine ⟨⟨⟨‖x‖⁻¹ • x, ?_⟩, ?_⟩⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  · exact interior_maximal
      (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) (inv_nonneg.mpr hx_pos.le))
      ((Homeomorph.smulOfNeZero _ (inv_pos.mpr hx_pos).ne').isOpenMap _ isOpen_interior)
      ⟨x, hx_int, rfl⟩

omit [FiniteDimensional ℝ E] in
private lemma nonempty_omegaCone_of_nontrivial [Nontrivial E] {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) : Nonempty ↥(Convex.omegaCone C) := by
  obtain ⟨p, hp⟩ := hint
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
    obtain ⟨w, hw0⟩ := exists_ne (0 : E)
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let x : E := (r / (2 * ‖w‖)) • w
    have hx_pos : 0 < ‖x‖ :=
      norm_pos_iff.mpr (smul_ne_zero (div_pos hr (mul_pos two_pos hnorm)).ne' hw0)
    refine mem_omegaCone_unit_smul hx_pos (hball ?_)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hnorm.ne']
    linarith
  · exact mem_omegaCone_unit_smul (norm_pos_iff.mpr hp0) hp

private lemma nonempty_omegaDualCone_of_nontrivial [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) :
    Nonempty ↥(Convex.omegaDualCone C) :=
  nonempty_omegaCone_of_nontrivial (Convex.interior_polarCone_nonempty_of_salient hsal)

end PolishHelpers

/-! ### Section 2: Logarithmic cost function $c(u, v) = -\log |\langle u, v \rangle|$ -/

section LogInnerCost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The logarithmic transport cost $c(u, v) = -\log |\langle u, v \rangle|$ on
$\Omega_{C^\circ} \times \Omega_C$. -/
def logInnerCost (C : ProperCone ℝ E)
    (p : Convex.omegaDualCone C × Convex.omegaCone C) : ℝ :=
  -Real.log |⟪p.1.1.1, p.2.1.1⟫|

/-- Definitional unfolding of `logInnerCost`. -/
theorem logInnerCost_def (C : ProperCone ℝ E)
    (p : Convex.omegaDualCone C × Convex.omegaCone C) :
    logInnerCost C p = -Real.log |⟪p.1.1.1, p.2.1.1⟫| := rfl

@[simp, grind =]
theorem logInnerCost_apply (C : ProperCone ℝ E)
    (u : Convex.omegaDualCone C) (v : Convex.omegaCone C) :
    logInnerCost C (u, v) = -Real.log |⟪u.1.1, v.1.1⟫| := rfl

/-- The extended nonnegative real lift of `logInnerCost`. -/
def ennLogInnerCost (C : ProperCone ℝ E)
    (p : Convex.omegaDualCone C × Convex.omegaCone C) : ℝ≥0∞ :=
  ENNReal.ofReal (logInnerCost C p)

/-- Definitional unfolding of `ennLogInnerCost`. -/
theorem ennLogInnerCost_def (C : ProperCone ℝ E)
    (p : Convex.omegaDualCone C × Convex.omegaCone C) :
    ennLogInnerCost C p = ENNReal.ofReal (logInnerCost C p) := rfl

@[simp, grind =]
theorem ennLogInnerCost_apply (C : ProperCone ℝ E)
    (u : Convex.omegaDualCone C) (v : Convex.omegaCone C) :
    ennLogInnerCost C (u, v) = ENNReal.ofReal (logInnerCost C (u, v)) := rfl

/-- For `u ∈ Ω_{C°}` and `v ∈ Ω_C`, the inner product `⟪u, v⟫` is strictly negative. -/
theorem inner_neg_of_mem_omegaDual_omega {C : ProperCone ℝ E}
    (u : Convex.omegaDualCone C) (v : Convex.omegaCone C) :
    ⟪u.1.1, v.1.1⟫ < 0 := by
  have hvC : v.1.1 ∈ C := interior_subset (Convex.mem_omegaCone.mp v.2)
  have hv0 : v.1.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere v.1; simp [h0] at h1
  exact (Convex.interior_polarCone_iff C u.1.1).mp (Convex.mem_omegaDualCone.mp u.2) v.1.1 hvC hv0

/-- For `u ∈ Ω_{C°}` and `v ∈ Ω_C`, `0 < |⟪u, v⟫| ≤ 1`. -/
theorem abs_inner_pos_and_le_one_of_mem_omegaDual_omega {C : ProperCone ℝ E}
    (u : Convex.omegaDualCone C) (v : Convex.omegaCone C) :
    0 < |⟪u.1.1, v.1.1⟫| ∧ |⟪u.1.1, v.1.1⟫| ≤ 1 := by
  refine ⟨abs_pos.mpr (inner_neg_of_mem_omegaDual_omega u v).ne, ?_⟩
  calc |⟪u.1.1, v.1.1⟫| ≤ ‖u.1.1‖ * ‖v.1.1‖ := abs_real_inner_le_norm u.1.1 v.1.1
    _ = 1 := by rw [norm_eq_of_mem_sphere u.1, norm_eq_of_mem_sphere v.1, mul_one]

/-- Strict positivity `0 < |⟪u, v⟫|` on `Convex.omegaDualCone C × Convex.omegaCone C`. -/
theorem abs_inner_pos_of_mem_omegaDual_omega {C : ProperCone ℝ E}
    (u : Convex.omegaDualCone C) (v : Convex.omegaCone C) :
    0 < |⟪u.1.1, v.1.1⟫| :=
  (abs_inner_pos_and_le_one_of_mem_omegaDual_omega u v).1

/-- Cauchy–Schwarz upper bound `|⟪u, v⟫| ≤ 1` on `Ω_{C°} × Ω_C`. -/
theorem abs_inner_le_one_of_mem_omegaDual_omega {C : ProperCone ℝ E}
    (u : Convex.omegaDualCone C) (v : Convex.omegaCone C) :
    |⟪u.1.1, v.1.1⟫| ≤ 1 :=
  (abs_inner_pos_and_le_one_of_mem_omegaDual_omega u v).2

/-- The logarithmic cost is nonnegative everywhere on `Ω_{C°} × Ω_C`. -/
theorem logInnerCost_nonneg {C : ProperCone ℝ E}
    (p : Convex.omegaDualCone C × Convex.omegaCone C) : 0 ≤ logInnerCost C p := by
  obtain ⟨hpos, hle1⟩ := abs_inner_pos_and_le_one_of_mem_omegaDual_omega p.1 p.2
  exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)

@[simp]
theorem toReal_ennLogInnerCost {C : ProperCone ℝ E}
    (p : Convex.omegaDualCone C × Convex.omegaCone C) :
    (ennLogInnerCost C p).toReal = logInnerCost C p :=
  ENNReal.toReal_ofReal (logInnerCost_nonneg p)

/-- Witness that `logInnerCost` attains `0` at Soltan's unit axis pair `(-e₀, e₀)` in any
nontrivial space, showing that the range of `logInnerCost` includes `0`. -/
theorem exists_logInnerCost_eq_zero [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) :
    ∃ p : Convex.omegaDualCone C × Convex.omegaCone C, logInnerCost C p = 0 := by
  obtain ⟨e₀, he₀_norm, he₀_int, hne₀_int⟩ :=
    Convex.exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  refine ⟨(⟨⟨-e₀, by rw [Metric.mem_sphere, dist_zero_right, norm_neg, he₀_norm]⟩, hne₀_int⟩,
    ⟨⟨e₀, by rw [Metric.mem_sphere, dist_zero_right, he₀_norm]⟩, he₀_int⟩), ?_⟩
  rw [logInnerCost_apply]; change -Real.log |⟪-e₀, e₀⟫| = 0
  rw [inner_neg_left, real_inner_self_eq_norm_sq, he₀_norm, one_pow, abs_neg, abs_one,
    Real.log_one, neg_zero]

/-- Continuity of the real logarithmic cost `logInnerCost C`. -/
theorem continuous_logInnerCost (C : ProperCone ℝ E) : Continuous (logInnerCost C) := by
  have hinner : Continuous fun p : Convex.omegaDualCone C × Convex.omegaCone C ↦
      |⟪p.1.1.1, p.2.1.1⟫| :=
    ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).inner
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).abs
  exact (Real.continuousOn_log.comp_continuous hinner fun p ↦
    (abs_inner_pos_of_mem_omegaDual_omega p.1 p.2).ne').neg

/-- Continuity of the `ℝ≥0∞`-valued logarithmic cost `ennLogInnerCost C`. -/
theorem continuous_ennLogInnerCost (C : ProperCone ℝ E) : Continuous (ennLogInnerCost C) :=
  ENNReal.continuous_ofReal.comp (continuous_logInnerCost C)

/-! ### Section 3: Continuous single-variable upper envelopes and compact-support bounds -/

private def minAbsInnerDual (C : ProperCone ℝ E) (u : Convex.omegaDualCone C) : ℝ :=
  sInf ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪u.1.1, w.1⟫|) '' closure (Convex.omegaCone C))

private def minAbsInnerPrimal (C : ProperCone ℝ E) (v : Convex.omegaCone C) : ℝ :=
  sInf ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪w.1, v.1.1⟫|) '' closure (Convex.omegaDualCone C))

/-- Continuous finite single-variable upper envelope on `Ω_{C°}`:
`dualEnvelope C u = -log (inf_{w ∈ cl(Ω_C)} |⟪u, w⟫|)`. -/
def dualEnvelope (C : ProperCone ℝ E) (u : Convex.omegaDualCone C) : ℝ :=
  -Real.log (sInf ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪u.1.1, w.1⟫|) ''
    closure (Convex.omegaCone C)))

/-- Definitional unfolding of `dualEnvelope`. -/
theorem dualEnvelope_def (C : ProperCone ℝ E) (u : Convex.omegaDualCone C) :
    dualEnvelope C u = -Real.log (sInf ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪u.1.1, w.1⟫|) ''
      closure (Convex.omegaCone C))) := rfl

/-- Continuous finite single-variable upper envelope on `Ω_C`:
`primalEnvelope C v = -log (inf_{w ∈ cl(Ω_{C°})} |⟪w, v⟫|)`. -/
def primalEnvelope (C : ProperCone ℝ E) (v : Convex.omegaCone C) : ℝ :=
  -Real.log (sInf ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪w.1, v.1.1⟫|) ''
    closure (Convex.omegaDualCone C)))

/-- Definitional unfolding of `primalEnvelope`. -/
theorem primalEnvelope_def (C : ProperCone ℝ E) (v : Convex.omegaCone C) :
    primalEnvelope C v = -Real.log (sInf ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪w.1, v.1.1⟫|) ''
      closure (Convex.omegaDualCone C))) := rfl

omit [FiniteDimensional ℝ E] in
private lemma lipschitz_sInf_abs_inner {S : Set (Metric.sphere (0 : E) 1)} (hS : S.Nonempty)
    (x y : E) :
    |sInf ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪x, w.1⟫|) '' S) -
      sInf ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪y, w.1⟫|) '' S)| ≤ ‖x - y‖ := by
  have hbdd : ∀ z : E, BddBelow ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪z, w.1⟫|) '' S) :=
    fun z ↦ ⟨0, by rintro _ ⟨w, _, rfl⟩; exact abs_nonneg _⟩
  have hstep : ∀ a b : E,
      sInf ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪a, w.1⟫|) '' S) - ‖a - b‖ ≤
        sInf ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪b, w.1⟫|) '' S) := fun a b ↦ by
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hle := csInf_le (hbdd a) ⟨w, hw, rfl⟩
    have hdiff : |⟪a, w.1⟫| - |⟪b, w.1⟫| ≤ ‖a - b‖ := by
      calc |⟪a, w.1⟫| - |⟪b, w.1⟫| ≤ |⟪a, w.1⟫ - ⟪b, w.1⟫| := abs_sub_abs_le_abs_sub _ _
        _ = |⟪a - b, w.1⟫| := by rw [← inner_sub_left]
        _ ≤ ‖a - b‖ * ‖w.1‖ := abs_real_inner_le_norm (a - b) w.1
        _ = ‖a - b‖ := by rw [norm_eq_of_mem_sphere w, mul_one]
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith [hstep x y], by rw [norm_sub_rev]; linarith [hstep y x]⟩

private lemma minAbsInnerDual_pos_and_le_one {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) (u : Convex.omegaDualCone C) :
    0 < minAbsInnerDual C u ∧ minAbsInnerDual C u ≤ 1 := by
  have : Nontrivial E := nontrivial_of_sphere_nonempty ⟨u.1⟩
  obtain ⟨v₀⟩ := nonempty_omegaCone_of_nontrivial hint
  have hKne : (closure (Convex.omegaCone C)).Nonempty := ⟨v₀.1, subset_closure v₀.2⟩
  have hKcpt : IsCompact (closure (Convex.omegaCone C)) := IsCompact.of_isClosed_subset
    CompactSpace.isCompact_univ isClosed_closure (subset_univ _)
  have hcont : Continuous fun w : Metric.sphere (0 : E) 1 ↦ |⟪u.1.1, w.1⟫| :=
    (continuous_const.inner continuous_subtype_val).abs
  obtain ⟨w₀, hw₀, hmin⟩ := hKcpt.exists_isMinOn hKne hcont.continuousOn
  have hsInf : minAbsInnerDual C u = |⟪u.1.1, w₀.1⟫| :=
    le_antisymm (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact abs_nonneg _⟩ ⟨w₀, hw₀, rfl⟩)
      (le_csInf (hKne.image _) <| by rintro _ ⟨w, hw, rfl⟩; exact isMinOn_iff.mp hmin w hw)
  have hw₀C : w₀.1 ∈ C := by
    have hcl := Convex.closure_omegaCone_eq hint; rw [hcl] at hw₀; exact hw₀
  have hw₀0 : w₀.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere w₀; simp [h0] at h1
  have hneg : ⟪u.1.1, w₀.1⟫ < 0 :=
    (Convex.interior_polarCone_iff C u.1.1).mp (Convex.mem_omegaDualCone.mp u.2) w₀.1 hw₀C hw₀0
  refine ⟨hsInf ▸ abs_pos.mpr hneg.ne, hsInf ▸ ?_⟩
  calc |⟪u.1.1, w₀.1⟫| ≤ ‖u.1.1‖ * ‖w₀.1‖ := abs_real_inner_le_norm u.1.1 w₀.1
    _ = 1 := by rw [norm_eq_of_mem_sphere u.1, norm_eq_of_mem_sphere w₀, mul_one]

private lemma minAbsInnerPrimal_pos_and_le_one {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) (v : Convex.omegaCone C) :
    0 < minAbsInnerPrimal C v ∧ minAbsInnerPrimal C v ≤ 1 := by
  have heq : minAbsInnerPrimal C v =
      minAbsInnerDual (Convex.polarCone C)
        ⟨v.1, by rw [Convex.mem_omegaDualCone, Convex.polarCone_polarCone]; exact v.2⟩ := by
    simp only [minAbsInnerPrimal, minAbsInnerDual, Convex.omegaDualCone_eq_omegaCone_polarCone]
    congr 1; ext r; simp [real_inner_comm]
  rw [heq]
  exact minAbsInnerDual_pos_and_le_one (Convex.interior_polarCone_nonempty_of_salient hsal) _

/-- `dualEnvelope C` is nonnegative on `Ω_{C°}`. -/
theorem dualEnvelope_nonneg {C : ProperCone ℝ E} (hint : (interior (C : Set E)).Nonempty)
    (u : Convex.omegaDualCone C) : 0 ≤ dualEnvelope C u := by
  obtain ⟨hpos, hle1⟩ := minAbsInnerDual_pos_and_le_one hint u
  exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)

/-- `primalEnvelope C` is nonnegative on `Ω_C`. -/
theorem primalEnvelope_nonneg {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (v : Convex.omegaCone C) : 0 ≤ primalEnvelope C v := by
  obtain ⟨hpos, hle1⟩ := minAbsInnerPrimal_pos_and_le_one hsal v
  exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)

/-- `logInnerCost C (u, v)` is bounded above by `dualEnvelope C u` for all `(u, v)`. -/
theorem logInnerCost_le_dualEnvelope {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty)
    (u : Convex.omegaDualCone C) (v : Convex.omegaCone C) :
    logInnerCost C (u, v) ≤ dualEnvelope C u := by
  obtain ⟨hpos, _⟩ := minAbsInnerDual_pos_and_le_one hint u
  rw [logInnerCost_apply, dualEnvelope_def, neg_le_neg_iff]
  exact Real.log_le_log hpos
    (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact abs_nonneg _⟩ ⟨v.1, subset_closure v.2, rfl⟩)

/-- `logInnerCost C (u, v)` is bounded above by `primalEnvelope C v` for all `(u, v)`. -/
theorem logInnerCost_le_primalEnvelope {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (u : Convex.omegaDualCone C) (v : Convex.omegaCone C) :
    logInnerCost C (u, v) ≤ primalEnvelope C v := by
  obtain ⟨hpos, _⟩ := minAbsInnerPrimal_pos_and_le_one hsal v
  rw [logInnerCost_apply, primalEnvelope_def, neg_le_neg_iff]
  exact Real.log_le_log hpos
    (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact abs_nonneg _⟩ ⟨u.1, subset_closure u.2, rfl⟩)

/-- `dualEnvelope C` is continuous on `Ω_{C°}`. -/
theorem continuous_dualEnvelope {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) : Continuous (dualEnvelope C) := by
  by_cases hE : Nontrivial E
  · obtain ⟨v₀⟩ := nonempty_omegaCone_of_nontrivial hint
    have hSne : (closure (Convex.omegaCone C)).Nonempty := ⟨v₀.1, subset_closure v₀.2⟩
    have hcont_m : Continuous (minAbsInnerDual C) := Metric.continuous_iff.mpr fun u ε hε ↦
      ⟨ε, hε, fun u' hu' ↦ by
        rw [Real.dist_eq]
        exact (lipschitz_sInf_abs_inner hSne u'.1.1 u.1.1).trans_lt
          (by simpa [Subtype.dist_eq, dist_eq_norm] using hu')⟩
    exact (Real.continuousOn_log.comp_continuous hcont_m fun u ↦
      (minAbsInnerDual_pos_and_le_one hint u).1.ne').neg
  · rw [not_nontrivial_iff_subsingleton] at hE
    have : IsEmpty ↥(Convex.omegaDualCone C) :=
      ⟨fun u ↦ by have h1 := norm_eq_of_mem_sphere u.1; simp [Subsingleton.elim u.1.1 0] at h1⟩
    exact continuous_of_discreteTopology

/-- `primalEnvelope C` is continuous on `Ω_C`. -/
theorem continuous_primalEnvelope {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) :
    Continuous (primalEnvelope C) := by
  by_cases hE : Nontrivial E
  · obtain ⟨u₀⟩ := nonempty_omegaDualCone_of_nontrivial hsal
    have hSne : (closure (Convex.omegaDualCone C)).Nonempty := ⟨u₀.1, subset_closure u₀.2⟩
    have hcont_m : Continuous (minAbsInnerPrimal C) := Metric.continuous_iff.mpr fun v ε hε ↦
      ⟨ε, hε, fun v' hv' ↦ by
        rw [Real.dist_eq]
        have heq : ∀ z : E,
            sInf ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪w.1, z⟫|) ''
                closure (Convex.omegaDualCone C)) =
              sInf ((fun w : Metric.sphere (0 : E) 1 ↦ |⟪z, w.1⟫|) ''
                closure (Convex.omegaDualCone C)) := fun z ↦ by
          congr 1; ext r; simp [real_inner_comm]
        dsimp only [minAbsInnerPrimal]; rw [heq v'.1.1, heq v.1.1]
        exact (lipschitz_sInf_abs_inner hSne v'.1.1 v.1.1).trans_lt
          (by simpa [Subtype.dist_eq, dist_eq_norm] using hv')⟩
    exact (Real.continuousOn_log.comp_continuous hcont_m fun v ↦
      (minAbsInnerPrimal_pos_and_le_one hsal v).1.ne').neg
  · rw [not_nontrivial_iff_subsingleton] at hE
    have : IsEmpty ↥(Convex.omegaCone C) :=
      ⟨fun v ↦ by have h1 := norm_eq_of_mem_sphere v.1; simp [Subsingleton.elim v.1.1 0] at h1⟩
    exact continuous_of_discreteTopology

/-- Uniform cost bound over `K₁ × Ω_C` for compact `K₁ ⊆ Ω_{C°}`: there exists `M ≥ 0` with
`logInnerCost C (u, v) ≤ M` for all `u ∈ K₁` and all `v ∈ Ω_C`. -/
theorem exists_upper_bound_on_compact_fst {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K₁ : Set (Convex.omegaDualCone C)}
    (hK₁ : IsCompact K₁) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ K₁, ∀ v : Convex.omegaCone C, logInnerCost C (u, v) ≤ M := by
  rcases K₁.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, fun _ hu _ ↦ False.elim hu⟩
  obtain ⟨u₀, _, hmax⟩ := hK₁.exists_isMaxOn hKne (continuous_dualEnvelope hint).continuousOn
  exact ⟨dualEnvelope C u₀, dualEnvelope_nonneg hint u₀, fun u hu v ↦
    (logInnerCost_le_dualEnvelope hint u v).trans (isMaxOn_iff.mp hmax u hu)⟩

/-- Uniform pairing lower bound and cost upper bound over `Ω_{C°} × K₂` for compact `K₂ ⊆ Ω_C`. -/
theorem exists_pos_le_abs_inner_of_isCompact_omegaCone {C : ProperCone ℝ E}
    {K₂ : Set (Convex.omegaCone C)} (hK₂ : IsCompact K₂) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ (u : Convex.omegaDualCone C), ∀ v ∈ K₂,
        a ≤ |⟪u.1.1, v.1.1⟫| ∧ logInnerCost C (u, v) ≤ -Real.log a := by
  rcases K₂.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, le_rfl, fun _ _ hv ↦ False.elim hv⟩
  let η : Set (Metric.sphere (0 : E) 1) := Subtype.val '' K₂
  have hη_sub : η ⊆ Convex.omegaDualCone (Convex.polarCone C) := by
    rintro _ ⟨v, _, rfl⟩; rw [Convex.mem_omegaDualCone, Convex.polarCone_polarCone]; exact v.2
  obtain ⟨a₀, ha₀_pos, hbound⟩ :=
    Convex.exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone
      (hK₂.image continuous_subtype_val) hη_sub
  set a : ℝ := min a₀ 1
  have ha_pos : 0 < a := lt_min ha₀_pos zero_lt_one
  refine ⟨a, ha_pos, min_le_right a₀ 1, fun u v hv ↦ ?_⟩
  have hle0 := hbound u.1.1 (interior_subset (Convex.mem_omegaDualCone.mp u.2)) v.1 ⟨v, hv, rfl⟩
  rw [norm_eq_of_mem_sphere u.1, mul_one] at hle0
  have habs : a ≤ |⟪u.1.1, v.1.1⟫| := by
    rw [abs_of_neg (inner_neg_of_mem_omegaDual_omega u v)]
    exact (min_le_left a₀ 1).trans hle0
  exact ⟨habs, by rw [logInnerCost_apply, neg_le_neg_iff]; exact Real.log_le_log ha_pos habs⟩

end LogInnerCost

/-! ### Section 4: Couplings, primal supremum $S(\mu, \nu)$, and dual infimum $I(\mu, \nu)$ -/

section PrimalDualDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Any pair `(h, g)` dominating `logInnerCost C` on `Ω_{C°} × Ω_C` in a nontrivial space is
automatically bounded from below on both factors. -/
theorem exists_lower_bound_of_forall_logInnerCost_le [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {h : Convex.omegaDualCone C → ℝ} {g : Convex.omegaCone C → ℝ}
    (hle : ∀ (u : Convex.omegaDualCone C) (v : Convex.omegaCone C),
      logInnerCost C (u, v) ≤ h u + g v) :
    (∃ m₁ : ℝ, ∀ u, m₁ ≤ h u) ∧ (∃ m₂ : ℝ, ∀ v, m₂ ≤ g v) := by
  obtain ⟨u₀⟩ := nonempty_omegaDualCone_of_nontrivial hsal
  obtain ⟨v₀⟩ := nonempty_omegaCone_of_nontrivial hint
  exact ⟨⟨-g v₀, fun u ↦ by linarith [hle u v₀, logInnerCost_nonneg (C := C) (u, v₀)]⟩,
    ⟨-h u₀, fun v ↦ by linarith [hle u₀ v, logInnerCost_nonneg (C := C) (u₀, v)]⟩⟩

variable [MeasurableSpace E]

/-- Cylinder characterization of couplings `π ∈ M(μ, ν)` between probability measures on
`Ω_{C°}` and `Ω_C`. -/
theorem isCoupling_iff_measure_cylinders {C : ProperCone ℝ E}
    (μ : Measure (Convex.omegaDualCone C)) [IsProbabilityMeasure μ]
    (ν : Measure (Convex.omegaCone C))
    (π : Measure (Convex.omegaDualCone C × Convex.omegaCone C)) :
    TauCeti.IsCoupling π μ ν ↔
      IsProbabilityMeasure π ∧
        (∀ ω : Set (Convex.omegaDualCone C), MeasurableSet ω → π (ω ×ˢ univ) = μ ω) ∧
        (∀ η : Set (Convex.omegaCone C), MeasurableSet η → π (univ ×ˢ η) = ν η) :=
  ⟨fun hπ ↦ ⟨hπ.isProbabilityMeasure, fun _ hω ↦ hπ.measure_prod_univ hω,
    fun _ hη ↦ hπ.measure_univ_prod hη⟩, fun ⟨_, hfst, hsnd⟩ ↦
      TauCeti.isCoupling_of_measure_prod_univ_of_measure_univ_prod hfst hsnd⟩

/-- The extended-nonnegative cost functional $\int_{\Omega_{C^\circ} \times \Omega_C} c \, d\pi$
of a measure `π`. -/
def couplingCost (C : ProperCone ℝ E)
    (π : Measure (Convex.omegaDualCone C × Convex.omegaCone C)) : ℝ≥0∞ :=
  ∫⁻ p, ennLogInnerCost C p ∂π

/-- Definitional unfolding of `couplingCost`. -/
theorem couplingCost_def (C : ProperCone ℝ E)
    (π : Measure (Convex.omegaDualCone C × Convex.omegaCone C)) :
    couplingCost C π = ∫⁻ p, ennLogInnerCost C p ∂π := rfl

/-- The primal Kantorovich supremum
$S(\mu, \nu) = \sup \{\int c \, d\pi : \pi \in M(\mu, \nu)\}$ in `ℝ≥0∞`. -/
def primalSup (C : ProperCone ℝ E)
    (μ : Measure (Convex.omegaDualCone C)) (ν : Measure (Convex.omegaCone C)) : ℝ≥0∞ :=
  ⨆ (π : Measure (Convex.omegaDualCone C × Convex.omegaCone C)) (_ : TauCeti.IsCoupling π μ ν),
    couplingCost C π

/-- Definitional unfolding of `primalSup`. -/
theorem primalSup_def (C : ProperCone ℝ E)
    (μ : Measure (Convex.omegaDualCone C)) (ν : Measure (Convex.omegaCone C)) :
    primalSup C μ ν =
      ⨆ (π : Measure (Convex.omegaDualCone C × Convex.omegaCone C))
        (_ : TauCeti.IsCoupling π μ ν), couplingCost C π := rfl

/-- Every coupling's cost is bounded above by `primalSup C μ ν`. -/
theorem couplingCost_le_primalSup {C : ProperCone ℝ E}
    {μ : Measure (Convex.omegaDualCone C)} {ν : Measure (Convex.omegaCone C)}
    {π : Measure (Convex.omegaDualCone C × Convex.omegaCone C)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    couplingCost C π ≤ primalSup C μ ν :=
  le_iSup₂ (f := fun π (_ : TauCeti.IsCoupling π μ ν) ↦ couplingCost C π) π hπ

/-- Admissibility predicate for dual potentials `h ∈ L¹(μ)` and `g ∈ L¹(ν)` satisfying
`c(u, v) ≤ h(u) + g(v)` everywhere on `Ω_{C°} × Ω_C`. -/
def IsDualAdmissible (C : ProperCone ℝ E)
    (μ : Measure (Convex.omegaDualCone C)) (ν : Measure (Convex.omegaCone C))
    (h : Convex.omegaDualCone C → ℝ) (g : Convex.omegaCone C → ℝ) : Prop :=
  Integrable h μ ∧ Integrable g ν ∧
    ∀ (u : Convex.omegaDualCone C) (v : Convex.omegaCone C), logInnerCost C (u, v) ≤ h u + g v

/-- Definitional unfolding of `IsDualAdmissible`. -/
theorem isDualAdmissible_def (C : ProperCone ℝ E)
    (μ : Measure (Convex.omegaDualCone C)) (ν : Measure (Convex.omegaCone C))
    (h : Convex.omegaDualCone C → ℝ) (g : Convex.omegaCone C → ℝ) :
    IsDualAdmissible C μ ν h g =
      (Integrable h μ ∧ Integrable g ν ∧
        ∀ (u : Convex.omegaDualCone C) (v : Convex.omegaCone C),
          logInnerCost C (u, v) ≤ h u + g v) := rfl

@[simp, grind =]
theorem isDualAdmissible_iff {C : ProperCone ℝ E}
    {μ : Measure (Convex.omegaDualCone C)} {ν : Measure (Convex.omegaCone C)}
    {h : Convex.omegaDualCone C → ℝ} {g : Convex.omegaCone C → ℝ} :
    IsDualAdmissible C μ ν h g ↔
      Integrable h μ ∧ Integrable g ν ∧
        ∀ (u : Convex.omegaDualCone C) (v : Convex.omegaCone C),
          logInnerCost C (u, v) ≤ h u + g v := Iff.rfl

/-- The dual Kantorovich infimum
$I(\mu, \nu) = \inf \{\int h \, d\mu + \int g \, d\nu : (h, g) \text{ admissible}\}$ in `ℝ≥0∞`. -/
def dualInf (C : ProperCone ℝ E)
    (μ : Measure (Convex.omegaDualCone C)) (ν : Measure (Convex.omegaCone C)) : ℝ≥0∞ :=
  ⨅ (h : Convex.omegaDualCone C → ℝ) (g : Convex.omegaCone C → ℝ)
    (_ : IsDualAdmissible C μ ν h g), ENNReal.ofReal (∫ u, h u ∂μ + ∫ v, g v ∂ν)

/-- Definitional unfolding of `dualInf`. -/
theorem dualInf_def (C : ProperCone ℝ E)
    (μ : Measure (Convex.omegaDualCone C)) (ν : Measure (Convex.omegaCone C)) :
    dualInf C μ ν =
      ⨅ (h : Convex.omegaDualCone C → ℝ) (g : Convex.omegaCone C → ℝ)
        (_ : IsDualAdmissible C μ ν h g), ENNReal.ofReal (∫ u, h u ∂μ + ∫ v, g v ∂ν) := rfl

/-- `dualInf C μ ν` is bounded above by the objective of any admissible pair `(h, g)`. -/
theorem dualInf_le_of_isDualAdmissible {C : ProperCone ℝ E}
    {μ : Measure (Convex.omegaDualCone C)} {ν : Measure (Convex.omegaCone C)}
    {h : Convex.omegaDualCone C → ℝ} {g : Convex.omegaCone C → ℝ}
    (hadm : IsDualAdmissible C μ ν h g) :
    dualInf C μ ν ≤ ENNReal.ofReal (∫ u, h u ∂μ + ∫ v, g v ∂ν) :=
  iInf_le_of_le h (iInf_le_of_le g (iInf_le _ hadm))

/-- Weak duality for a single coupling `π` and admissible dual pair `(h, g)`:
`0 ≤ ∫ h dμ + ∫ g dν` and `couplingCost C π ≤ ENNReal.ofReal (∫ h dμ + ∫ g dν)`. -/
theorem couplingCost_le_ofReal_integral_of_isDualAdmissible {C : ProperCone ℝ E}
    {μ : Measure (Convex.omegaDualCone C)} {ν : Measure (Convex.omegaCone C)}
    {π : Measure (Convex.omegaDualCone C × Convex.omegaCone C)} (hπ : TauCeti.IsCoupling π μ ν)
    {h : Convex.omegaDualCone C → ℝ} {g : Convex.omegaCone C → ℝ}
    (hadm : IsDualAdmissible C μ ν h g) :
    0 ≤ ∫ u, h u ∂μ + ∫ v, g v ∂ν ∧
      couplingCost C π ≤ ENNReal.ofReal (∫ u, h u ∂μ + ∫ v, g v ∂ν) := by
  obtain ⟨hh, hg, hle⟩ := hadm
  have hsum_int := hπ.integrable_add_split hh hg
  have hsum_eq : ∫ u, h u ∂μ + ∫ v, g v ∂ν = ∫ p, (h p.1 + g p.2) ∂π := by
    rw [integral_add (hπ.integrable_comp_fst hh) (hπ.integrable_comp_snd hg),
      hπ.integral_comp_fst hh.aestronglyMeasurable,
      hπ.integral_comp_snd hg.aestronglyMeasurable]
  have hnonneg : ∀ p : Convex.omegaDualCone C × Convex.omegaCone C, 0 ≤ h p.1 + g p.2 :=
    fun p ↦ (logInnerCost_nonneg p).trans (hle p.1 p.2)
  refine ⟨hsum_eq ▸ integral_nonneg hnonneg, ?_⟩
  rw [couplingCost_def, hsum_eq,
    ofReal_integral_eq_lintegral_ofReal hsum_int (Eventually.of_forall hnonneg)]
  exact lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (hle p.1 p.2)

/-- Weak duality: `primalSup C μ ν ≤ dualInf C μ ν`. -/
theorem primalSup_le_dualInf (C : ProperCone ℝ E)
    (μ : Measure (Convex.omegaDualCone C)) (ν : Measure (Convex.omegaCone C)) :
    primalSup C μ ν ≤ dualInf C μ ν :=
  iSup₂_le fun _ hπ ↦ le_iInf₂ fun _ _ ↦ le_iInf fun hadm ↦
    (couplingCost_le_ofReal_integral_of_isDualAdmissible hπ hadm).2

/-- When `logInnerCost C` is `π`-integrable, `couplingCost C π` is `ENNReal.ofReal` of its
Bochner integral. -/
theorem couplingCost_eq_ofReal_integral {C : ProperCone ℝ E}
    {π : Measure (Convex.omegaDualCone C × Convex.omegaCone C)}
    (hintg : Integrable (logInnerCost C) π) :
    couplingCost C π = ENNReal.ofReal (∫ p, logInnerCost C p ∂π) :=
  (ofReal_integral_eq_lintegral_ofReal hintg (Eventually.of_forall logInnerCost_nonneg)).symm

/-- If `ν` is concentrated on a compact subset `K_ν ⊆ Ω_C` (i.e. `ν K_νᶜ = 0`), then there exists
`a ∈ (0, 1]` bounding `|⟪u, v⟫| ≥ a` on `Ω_{C°} × K_ν` and an admissible pair `(h, g)` with
`dualInf C μ ν < ⊤`. -/
theorem exists_integrable_upper_bound_of_compact_support {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (μ : Measure (Convex.omegaDualCone C)) [IsProbabilityMeasure μ]
    (ν : Measure (Convex.omegaCone C))
    {K_ν : Set (Convex.omegaCone C)} (hK : IsCompact K_ν) (hνK : ν K_νᶜ = 0) :
    (∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ (u : Convex.omegaDualCone C), ∀ v ∈ K_ν,
        a ≤ |⟪u.1.1, v.1.1⟫| ∧ logInnerCost C (u, v) ≤ -Real.log a) ∧
      (∃ (h : Convex.omegaDualCone C → ℝ) (g : Convex.omegaCone C → ℝ),
        IsDualAdmissible C μ ν h g) ∧
      dualInf C μ ν < ⊤ := by
  classical
  obtain ⟨a, ha_pos, ha_le1, habound⟩ := exists_pos_le_abs_inner_of_isCompact_omegaCone (C := C) hK
  let h : Convex.omegaDualCone C → ℝ := fun _ ↦ -Real.log a
  let g : Convex.omegaCone C → ℝ := fun v ↦ if v ∈ K_ν then 0 else primalEnvelope C v
  have hg_ae : g =ᵐ[ν] (0 : Convex.omegaCone C → ℝ) :=
    (measure_eq_zero_iff_ae_notMem.mp hνK).mono fun v hv ↦ by simp [g, notMem_compl_iff.mp hv]
  have hadm : IsDualAdmissible C μ ν h g := ⟨integrable_const _,
    (integrable_zero _ _ ν).congr hg_ae.symm, fun u v ↦ by
      by_cases hv : v ∈ K_ν
      · simp only [h, g, ite_eq_left hv, add_zero]; exact (habound u v hv).2
      · simp only [h, g, ite_eq_right hv]
        have hlog_nn : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha_pos.le ha_le1)
        linarith [logInnerCost_le_primalEnvelope hsal u v]⟩
  exact ⟨⟨a, ha_pos, ha_le1, habound⟩, ⟨h, g, hadm⟩,
    (dualInf_le_of_isDualAdmissible hadm).trans_lt ENNReal.ofReal_lt_top⟩

variable [BorelSpace E]

/-- Converse integrability criterion: `couplingCost C π < ⊤` iff `Integrable (logInnerCost C) π`. -/
theorem couplingCost_lt_top_iff_integrable {C : ProperCone ℝ E}
    {π : Measure (Convex.omegaDualCone C × Convex.omegaCone C)} :
    couplingCost C π < ⊤ ↔ Integrable (logInnerCost C) π :=
  ⟨fun hfin ↦ ⟨(continuous_logInnerCost C).measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall logInnerCost_nonneg)).mpr hfin⟩,
    fun hintg ↦ couplingCost_eq_ofReal_integral hintg ▸ ENNReal.ofReal_lt_top⟩

/-- When `couplingCost C π < ⊤`, `(couplingCost C π).toReal` equals `∫ p, logInnerCost C p ∂π`. -/
theorem toReal_couplingCost_eq_integral {C : ProperCone ℝ E}
    {π : Measure (Convex.omegaDualCone C × Convex.omegaCone C)} (hfin : couplingCost C π < ⊤) :
    (couplingCost C π).toReal = ∫ p, logInnerCost C p ∂π := by
  rw [couplingCost_eq_ofReal_integral (couplingCost_lt_top_iff_integrable.mp hfin)]
  exact ENNReal.toReal_ofReal (integral_nonneg logInnerCost_nonneg)

end PrimalDualDefs

/-! ### Section 5: Primal attainment via Prokhorov compactness and disjoint-annulus tightness -/

section PrimalAttainment

private lemma tsum_geometric_half_succ : ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) = 1 := by
  have h1 : (fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) =
      fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ k := funext fun k ↦ pow_succ' _ k
  rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hhalf : (2 : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞) / 2 := (one_div (2 : ℝ≥0∞)).symm
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [hhalf]
    exact ENNReal.sub_eq_of_eq_add (by simp) (ENNReal.add_halves (1 : ℝ≥0∞)).symm
  rw [hsub]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

private lemma exists_isCoupling_eq_top_of_primalSup_eq_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {C : ProperCone ℝ E}
    (μ : Measure (Convex.omegaDualCone C)) (ν : Measure (Convex.omegaCone C))
    (htop : primalSup C μ ν = ⊤) :
    ∃ π : Measure (Convex.omegaDualCone C × Convex.omegaCone C),
      TauCeti.IsCoupling π μ ν ∧ couplingCost C π = ⊤ := by
  have hstep : ∀ k : ℕ, ∃ π : Measure (Convex.omegaDualCone C × Convex.omegaCone C),
      TauCeti.IsCoupling π μ ν ∧ (2 : ℝ≥0∞) ^ (k + 1) ≤ couplingCost C π := by
    intro k
    have hlt : (2 : ℝ≥0∞) ^ (k + 1) < primalSup C μ ν := by
      rw [htop]
      exact ENNReal.pow_lt_top (by simp)
    rw [primalSup_def] at hlt
    obtain ⟨π, hlt'⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hπ, hlt''⟩ := lt_iSup_iff.mp hlt'
    exact ⟨π, hπ, hlt''.le⟩
  choose πs hπs hcost using hstep
  let w : ℕ → ℝ≥0∞ := fun k ↦ ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)
  let π : Measure (Convex.omegaDualCone C × Convex.omegaCone C) :=
    Measure.sum fun k ↦ w k • πs k
  have hsum_μ : Measure.sum (fun k ↦ w k • μ) = μ := by
    ext s hs
    rw [Measure.sum_apply _ hs]
    simp_rw [smul_apply, smul_eq_mul]
    rw [ENNReal.tsum_mul_right, tsum_geometric_half_succ, one_mul]
  have hsum_ν : Measure.sum (fun k ↦ w k • ν) = ν := by
    ext s hs
    rw [Measure.sum_apply _ hs]
    simp_rw [smul_apply, smul_eq_mul]
    rw [ENNReal.tsum_mul_right, tsum_geometric_half_succ, one_mul]
  have hπ : TauCeti.IsCoupling π μ ν := by
    have hraw := TauCeti.IsCoupling.sum fun k ↦ (hπs k).smul (w k)
    rwa [hsum_μ, hsum_ν] at hraw
  refine ⟨π, hπ, eq_top_iff.mpr ?_⟩
  rw [couplingCost_def, lintegral_sum_measure]
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ ∑' k : ℕ, ∫⁻ p, ennLogInnerCost C p ∂(w k • πs k) := by
        refine tsum_le_tsum fun k ↦ ?_
        rw [lintegral_smul_measure, smul_eq_mul, ← couplingCost_def]
        calc (1 : ℝ≥0∞) = w k * (2 : ℝ≥0∞) ^ (k + 1) := by
              dsimp [w]
              rw [← ENNReal.inv_pow]
              exact (ENNReal.inv_mul_cancel (pow_ne_zero _ (by simp))
                (ENNReal.pow_ne_top (by simp))).symm
          _ ≤ w k * couplingCost C (πs k) := by gcongr; exact hcost k

section DisjointAnnuli

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [LocallyCompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Disjoint-annulus uniform tail smallness on `K₁ᶜ ×ˢ K₂ᶜ` for any sequence of couplings when the
supremum of `∫⁻ F dπ` over couplings is finite. -/
private lemma exists_compact_tail_lintegral_lt_of_iSup_lt_top
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {F : X × Y → ℝ≥0∞}
    (hsup : (⨆ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), ∫⁻ p, F p ∂π) < ⊤)
    (πs : ℕ → Measure (X × Y)) (hπs : ∀ n, TauCeti.IsCoupling (πs n) μ ν)
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hδ_top : δ ≠ ⊤) :
    ∃ (K₁ : Set X) (K₂ : Set Y), IsCompact K₁ ∧ IsCompact K₂ ∧
      ∃ N : ℕ, ∀ n ≥ N, ∫⁻ p in K₁ᶜ ×ˢ K₂ᶜ, F p ∂(πs n) ≤ δ := by
  by_contra hcontra
  push Not at hcontra
  have hδ2_pos : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by simp)
  have hδ2_lt : δ / 2 < δ := ENNReal.half_lt_self hδ.ne' hδ_top
  -- Given any compact `K₁, K₂` and index `N`, we can find `n ≥ N` and larger compact `K₁', K₂'`
  -- containing `K₁, K₂` such that `∫⁻_{(K₁' \ K₁) ×ˢ (K₂' \ K₂)} F d(πs n) > δ / 2`.
  have hstep : ∀ (P : Set X × Set Y × ℕ), IsCompact P.1 → IsCompact P.2.1 →
      ∃ Q : Set X × Set Y × ℕ, IsCompact Q.1 ∧ IsCompact Q.2.1 ∧
        P.1 ⊆ Q.1 ∧ P.2.1 ⊆ Q.2.1 ∧ P.2.2 < Q.2.2 ∧
        δ / 2 < ∫⁻ p in (Q.1 \ P.1) ×ˢ (Q.2.1 \ P.2.1), F p ∂(πs Q.2.2) := by
    intro ⟨K₁, K₂, N⟩ hK₁ hK₂
    obtain ⟨n, hnN, hgt⟩ := hcontra K₁ K₂ hK₁ hK₂ (N + 1)
    let A : ℕ → Set X := fun m ↦ compactCovering X m ∪ K₁
    let B : ℕ → Set Y := fun m ↦ compactCovering Y m ∪ K₂
    have hA_cpt : ∀ m, IsCompact (A m) := fun m ↦ (isCompact_compactCovering X m).union hK₁
    have hB_cpt : ∀ m, IsCompact (B m) := fun m ↦ (isCompact_compactCovering Y m).union hK₂
    have hA_mono : Monotone A := fun i j hij ↦ union_subset_union_left K₁
      (compactCovering_subset X hij)
    have hB_mono : Monotone B := fun i j hij ↦ union_subset_union_left K₂
      (compactCovering_subset Y hij)
    let R : ℕ → Set (X × Y) := fun m ↦ (A m \ K₁) ×ˢ (B m \ K₂)
    have hR_mono : Monotone R := fun i j hij ↦
      Set.prod_mono (Set.sdiff_subset_sdiff_left (hA_mono hij))
        (Set.sdiff_subset_sdiff_left (hB_mono hij))
    have hR_union : ⋃ m, R m = K₁ᶜ ×ˢ K₂ᶜ := by
      ext ⟨x, y⟩
      simp only [R, mem_iUnion, mem_prod, Set.mem_sdiff, mem_compl_iff]
      constructor
      · rintro ⟨m, ⟨_, hx⟩, ⟨_, hy⟩⟩
        exact ⟨hx, hy⟩
      · rintro ⟨hx, hy⟩
        obtain ⟨m₁, hm₁⟩ := exists_mem_compactCovering x
        obtain ⟨m₂, hm₂⟩ := exists_mem_compactCovering y
        refine ⟨max m₁ m₂, ⟨Or.inl (compactCovering_subset X (le_max_left m₁ m₂) hm₁), hx⟩,
          ⟨Or.inl (compactCovering_subset Y (le_max_right m₁ m₂) hm₂), hy⟩⟩
    have hsup_eq : ∫⁻ p in K₁ᶜ ×ˢ K₂ᶜ, F p ∂(πs n) = ⨆ m, ∫⁻ p in R m, F p ∂(πs n) := by
      rw [← hR_union]
      exact setLIntegral_iUnion_of_directed F (directed_of_isDirected_le hR_mono)
    have hlt_lim : δ / 2 < ⨆ m, ∫⁻ p in R m, F p ∂(πs n) := by
      rw [← hsup_eq]
      exact hδ2_lt.trans hgt
    obtain ⟨m, hm⟩ := lt_iSup_iff.mp hlt_lim
    exact ⟨(A m, B m, n), hA_cpt m, hB_cpt m, subset_union_right, subset_union_right,
      Nat.lt_of_succ_le hnN, hm⟩
  -- Build the inductive sequence starting from `(∅, ∅, 0)`.
  let next : {P : Set X × Set Y × ℕ // IsCompact P.1 ∧ IsCompact P.2.1} →
      {P : Set X × Set Y × ℕ // IsCompact P.1 ∧ IsCompact P.2.1} :=
    fun ⟨P, h1, h2⟩ ↦
      let h := hstep P h1 h2
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  let seq : ℕ → {P : Set X × Set Y × ℕ // IsCompact P.1 ∧ IsCompact P.2.1} :=
    fun k ↦ next^[k] ⟨(∅, ∅, 0), isCompact_empty, isCompact_empty⟩
  have hseq_step : ∀ k, seq (k + 1) = next (seq k) := fun k ↦ Function.iterate_succ_apply' next k _
  have hspec : ∀ k, (seq k).1.1 ⊆ (seq (k + 1)).1.1 ∧ (seq k).1.2.1 ⊆ (seq (k + 1)).1.2.1 ∧
      δ / 2 < ∫⁻ p in ((seq (k + 1)).1.1 \ (seq k).1.1) ×ˢ ((seq (k + 1)).1.2.1 \ (seq k).1.2.1),
        F p ∂(πs (seq (k + 1)).1.2.2) := by
    intro k
    rw [hseq_step k]
    have hs := Classical.choose_spec (hstep (seq k).1 (seq k).2.1 (seq k).2.2)
    exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2⟩
  let A_ann : ℕ → Set X := fun k ↦ (seq (k + 1)).1.1 \ (seq k).1.1
  let B_ann : ℕ → Set Y := fun k ↦ (seq (k + 1)).1.2.1 \ (seq k).1.2.1
  have hseq1_mono : Monotone (fun k ↦ (seq k).1.1) :=
    monotone_nat_of_le_succ fun k ↦ (hspec k).1
  have hseq2_mono : Monotone (fun k ↦ (seq k).1.2.1) :=
    monotone_nat_of_le_succ fun k ↦ (hspec k).2.1
  have hA_meas : ∀ k, MeasurableSet (A_ann k) := fun k ↦
    (seq (k + 1)).2.1.isClosed.measurableSet.diff (seq k).2.1.isClosed.measurableSet
  have hB_meas : ∀ k, MeasurableSet (B_ann k) := fun k ↦
    (seq (k + 1)).2.2.isClosed.measurableSet.diff (seq k).2.2.isClosed.measurableSet
  have hA_disj : Pairwise (Function.onFun Disjoint A_ann) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂.2 ?_
      exact hseq1_mono (Nat.succ_le_of_lt hlt) hx₁.1
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₁.2 ?_
      exact hseq1_mono (Nat.succ_le_of_lt hgt) hx₂.1
  have hB_disj : Pairwise (Function.onFun Disjoint B_ann) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hy₂.2 ?_
      exact hseq2_mono (Nat.succ_le_of_lt hlt) hy₁.1
    · refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hy₁.2 ?_
      exact hseq2_mono (Nat.succ_le_of_lt hgt) hy₂.1
  let σ : ℕ → Measure (X × Y) := fun k ↦
    (πs (seq (k + 1)).1.2.2).restrict (A_ann k ×ˢ B_ann k)
  let σ_sum : Measure (X × Y) := Measure.sum σ
  have hfst_le : σ_sum.fst ≤ μ := by
    rw [Measure.le_iff]
    intro s hs
    rw [Measure.fst_sum, Measure.sum_apply _ hs]
    calc ∑' k, (σ k).fst s
        ≤ ∑' k, μ (s ∩ A_ann k) := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
            ← prod_univ, prod_inter_prod, univ_inter]
          calc πs (seq (k + 1)).1.2.2 ((s ∩ A_ann k) ×ˢ B_ann k)
              ≤ πs (seq (k + 1)).1.2.2 ((s ∩ A_ann k) ×ˢ univ) :=
                measure_mono (Set.prod_mono Subset.rfl (subset_univ _))
            _ = μ (s ∩ A_ann k) :=
                (hπs _).measure_prod_univ (hs.inter (hA_meas k))
      _ = μ (⋃ k, s ∩ A_ann k) :=
          (measure_iUnion (fun i j hij ↦ (hA_disj hij).mono inter_subset_right inter_subset_right)
            (fun k ↦ hs.inter (hA_meas k))).symm
      _ ≤ μ s := measure_mono (iUnion_subset fun _ ↦ inter_subset_left)
  have hsnd_le : σ_sum.snd ≤ ν := by
    rw [Measure.le_iff]
    intro t ht
    rw [Measure.snd_sum, Measure.sum_apply _ ht]
    calc ∑' k, (σ k).snd t
        ≤ ∑' k, ν (t ∩ B_ann k) := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [Measure.snd_apply ht, Measure.restrict_apply (measurable_snd ht),
            ← univ_prod, prod_inter_prod, univ_inter]
          calc πs (seq (k + 1)).1.2.2 (A_ann k ×ˢ (t ∩ B_ann k))
              ≤ πs (seq (k + 1)).1.2.2 (univ ×ˢ (t ∩ B_ann k)) :=
                measure_mono (Set.prod_mono (subset_univ _) Subset.rfl)
            _ = ν (t ∩ B_ann k) :=
                (hπs _).measure_univ_prod (ht.inter (hB_meas k))
      _ = ν (⋃ k, t ∩ B_ann k) :=
          (measure_iUnion (fun i j hij ↦ (hB_disj hij).mono inter_subset_right inter_subset_right)
            (fun k ↦ ht.inter (hB_meas k))).symm
      _ ≤ ν t := measure_mono (iUnion_subset fun _ ↦ inter_subset_left)
  have hmass : μ univ = ν univ := by simp
  obtain ⟨ρ, _, hπ_complete, _⟩ :=
    TauCeti.exists_isCoupling_add_of_le_marginals hmass hfst_le hsnd_le
  have htop_cost : ∫⁻ p, F p ∂(σ_sum + ρ) = ⊤ := by
    rw [eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (δ / 2) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero hδ2_pos.ne').symm
      _ ≤ ∑' k : ℕ, ∫⁻ p, F p ∂(σ k) :=
          tsum_le_tsum fun k ↦ (hspec k).2.2.le
      _ = ∫⁻ p, F p ∂σ_sum := (lintegral_sum_measure F σ).symm
      _ ≤ ∫⁻ p, F p ∂σ_sum + ∫⁻ p, F p ∂ρ := le_self_add
      _ = ∫⁻ p, F p ∂(σ_sum + ρ) := (lintegral_add_measure F σ_sum ρ).symm
  have hle_sup : ∫⁻ p, F p ∂(σ_sum + ρ) ≤
      ⨆ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), ∫⁻ p, F p ∂π :=
    le_iSup₂ (f := fun π (_ : TauCeti.IsCoupling π μ ν) ↦ ∫⁻ p, F p ∂π) (σ_sum + ρ) hπ_complete
  rw [htop_cost] at hle_sup
  exact not_top_lt (hle_sup.trans_lt hsup)

end DisjointAnnuli

section PrimalAttainmentTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Primal Attainment**: for any proper cone `C` with nonempty interior and Borel probability
measures `μ` on `Ω_{C°}` and `ν` on `Ω_C`, the supremum defining `primalSup C μ ν` is attained by a
coupling `π*`. -/
theorem exists_isCoupling_couplingCost_eq_primalSup {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty)
    (μ : Measure (Convex.omegaDualCone C)) [IsProbabilityMeasure μ]
    (ν : Measure (Convex.omegaCone C)) [IsProbabilityMeasure ν] :
    ∃ π : Measure (Convex.omegaDualCone C × Convex.omegaCone C),
      TauCeti.IsCoupling π μ ν ∧ couplingCost C π = primalSup C μ ν := by
  rcases eq_or_lt_of_le (le_top : primalSup C μ ν ≤ ⊤) with htop | hfin
  · obtain ⟨π, hπ, hcost⟩ := exists_isCoupling_eq_top_of_primalSup_eq_top μ ν htop
    exact ⟨π, hπ, hcost.trans htop.symm⟩
  · have : PolishSpace ↥(Convex.omegaDualCone C) := polishSpace_omegaDualCone C
    have : PolishSpace ↥(Convex.omegaCone C) := polishSpace_omegaCone C
    have : LocallyCompactSpace ↥(Convex.omegaDualCone C) := locallyCompactSpace_omegaDualCone C
    have : LocallyCompactSpace ↥(Convex.omegaCone C) := locallyCompactSpace_omegaCone C
    -- Choose a maximizing sequence of couplings `πs n`.
    have hex_seq : ∀ n : ℕ,
        ∃ π : Measure (Convex.omegaDualCone C × Convex.omegaCone C),
          TauCeti.IsCoupling π μ ν ∧
            primalSup C μ ν - ((n : ℝ≥0∞) + 1)⁻¹ ≤ couplingCost C π := by
      intro n
      rcases eq_or_ne (primalSup C μ ν) 0 with h0 | hpos
      · refine ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν, ?_⟩
        simp [h0]
      · have hinv_pos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
          ENNReal.inv_pos.mpr (by finiteness)
        have hlt : primalSup C μ ν - ((n : ℝ≥0∞) + 1)⁻¹ < primalSup C μ ν :=
          ENNReal.sub_lt_self hfin.ne hpos hinv_pos.ne'
        rw [primalSup_def] at hlt
        obtain ⟨π, hlt'⟩ := lt_iSup_iff.mp hlt
        obtain ⟨hπ, hlt''⟩ := lt_iSup_iff.mp hlt'
        exact ⟨π, hπ, hlt''.le⟩
    choose πs hπs hπs_ge using hex_seq
    let P_seq : ℕ → ProbabilityMeasure (Convex.omegaDualCone C × Convex.omegaCone C) :=
      fun n ↦ ⟨πs n, (hπs n).isProbabilityMeasure⟩
    let μP : ProbabilityMeasure (Convex.omegaDualCone C) := ⟨μ, inferInstance⟩
    let νP : ProbabilityMeasure (Convex.omegaCone C) := ⟨ν, inferInstance⟩
    have hKcpt : IsCompact {P : ProbabilityMeasure (Convex.omegaDualCone C × Convex.omegaCone C) |
        TauCeti.IsCoupling P.toMeasure μP.toMeasure νP.toMeasure} :=
      TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace μP νP
    obtain ⟨P_star, hP_star_mem, φ, hφ_mono, hφ_tend⟩ :=
      hKcpt.isSeqCompact (x := P_seq) (fun n ↦ hπs n)
    refine ⟨P_star.toMeasure, hP_star_mem, le_antisymm (couplingCost_le_primalSup hP_star_mem) ?_⟩
    -- Prove `primalSup C μ ν ≤ couplingCost C P_star.toMeasure + ε` for every `ε ∈ (0, ∞)`.
    refine ENNReal.le_of_forall_pos_le_add fun ε hε_pos hcost_lt_top ↦ ?_
    set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2 / 2
    have hδ_pos : 0 < δ :=
      ENNReal.div_pos (ENNReal.div_pos (ENNReal.coe_pos.mpr hε_pos).ne' (by simp)).ne' (by simp)
    have hδ_top : δ ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.div_ne_top ENNReal.coe_ne_top (by simp)) (by simp)
    -- 1. Uniform bound on `K₁0ᶜ ×ˢ K₂0ᶜ` via disjoint-annulus tightness.
    obtain ⟨K₁0, K₂0, hK₁0, hK₂0, N₀, htail₀⟩ :=
      exists_compact_tail_lintegral_lt_of_iSup_lt_top
        (X := Convex.omegaDualCone C) (Y := Convex.omegaCone C) hfin
        (fun k ↦ πs (φ k)) (fun k ↦ hπs (φ k)) hδ_pos hδ_top
    -- 2. Obtain slice bound `M₂` on `univ ×ˢ K₂0` and enlarge `K₁ ⊇ K₁0` so `M₂ * μ(K₁ᶜ) ≤ δ`.
    obtain ⟨a₂, ha₂_pos, ha₂_le1, habound₂⟩ := exists_pos_le_abs_inner_of_isCompact_omegaCone hK₂0
    set M₂ : ℝ≥0∞ := ENNReal.ofReal (-Real.log a₂) + 1
    have hM₂_top : M₂ ≠ ⊤ := by finiteness
    obtain ⟨L₁, hL₁_cpt, hμL₁⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := μ))) (δ / M₂) (ENNReal.div_pos hδ_pos.ne' hM₂_top)
    let K₁ : Set (Convex.omegaDualCone C) := K₁0 ∪ L₁
    have hK₁_cpt : IsCompact K₁ := hK₁0.union hL₁_cpt
    have hμK₁ : M₂ * μ K₁ᶜ ≤ δ := calc
      M₂ * μ K₁ᶜ ≤ M₂ * μ L₁ᶜ := by gcongr; exact subset_union_right
      _ ≤ M₂ * (δ / M₂) := by gcongr; exact hμL₁ μ rfl
      _ ≤ δ := ENNReal.mul_div_le
    -- 3. Obtain slice bound `M₁` on `K₁ ×ˢ univ` and enlarge `K₂ ⊇ K₂0` so `M₁ * ν(K₂ᶜ) ≤ δ`.
    obtain ⟨m₁, hm₁_nn, hm₁_bound⟩ := exists_upper_bound_on_compact_fst hint hK₁_cpt
    set M₁ : ℝ≥0∞ := ENNReal.ofReal m₁ + 1
    have hM₁_top : M₁ ≠ ⊤ := by finiteness
    obtain ⟨L₂, hL₂_cpt, hνL₂⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := ν))) (δ / M₁) (ENNReal.div_pos hδ_pos.ne' hM₁_top)
    let K₂ : Set (Convex.omegaCone C) := K₂0 ∪ L₂
    have hK₂_cpt : IsCompact K₂ := hK₂0.union hL₂_cpt
    have hνK₂ : M₁ * ν K₂ᶜ ≤ δ := calc
      M₁ * ν K₂ᶜ ≤ M₁ * ν L₂ᶜ := by gcongr; exact subset_union_right
      _ ≤ M₁ * (δ / M₁) := by gcongr; exact hνL₂ ν rfl
      _ ≤ δ := ENNReal.mul_div_le
    -- 4. Truncate `logInnerCost C` at `B = m₁` (which bounds `logInnerCost` on `K₁ ×ˢ K₂`).
    let f_trunc : BoundedContinuousFunction (Convex.omegaDualCone C × Convex.omegaCone C) ℝ≥0 :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun p ↦ Real.toNNReal (min (logInnerCost C p) m₁),
          continuous_real_toNNReal.comp ((continuous_logInnerCost C).min continuous_const)⟩
        m₁ (fun p q ↦ by
          rw [NNReal.dist_eq]; simp only [ContinuousMap.coe_mk]
          have h1 : 0 ≤ min (logInnerCost C p) m₁ := le_min (logInnerCost_nonneg p) hm₁_nn
          have h2 : min (logInnerCost C p) m₁ ≤ m₁ := min_le_right _ _
          have h3 : 0 ≤ min (logInnerCost C q) m₁ := le_min (logInnerCost_nonneg q) hm₁_nn
          have h4 : min (logInnerCost C q) m₁ ≤ m₁ := min_le_right _ _
          rw [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h3]
          exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    have hf_trunc_coe : ∀ p, (f_trunc p : ℝ≥0∞) = ENNReal.ofReal (min (logInnerCost C p) m₁) :=
      fun _ ↦ rfl
    have htrunc_tend : Tendsto (fun k ↦ ∫⁻ p, (f_trunc p : ℝ≥0∞) ∂(πs (φ k)))
        atTop (𝓝 (∫⁻ p, (f_trunc p : ℝ≥0∞) ∂P_star.toMeasure)) :=
      (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hφ_tend) f_trunc
    have htrunc_le_star : ∫⁻ p, (f_trunc p : ℝ≥0∞) ∂P_star.toMeasure ≤
        couplingCost C P_star.toMeasure :=
      lintegral_mono fun p ↦ by
        rw [hf_trunc_coe p]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have hpt : ∀ p : Convex.omegaDualCone C × Convex.omegaCone C,
        ennLogInnerCost C p ≤ (f_trunc p : ℝ≥0∞) +
          (K₁ ×ˢ K₂)ᶜ.indicator (ennLogInnerCost C) p := fun p ↦ by
      by_cases hp : p ∈ K₁ ×ˢ K₂
      · rw [hf_trunc_coe p, min_eq_left (hm₁_bound p.1 hp.1 p.2), ← ennLogInnerCost_def]
        exact le_self_add
      · rw [Set.indicator_of_mem (mem_compl hp)]; exact le_add_self
    -- Bound `∫⁻_{(K₁ ×ˢ K₂)ᶜ} ennLogInnerCost C d(πs (φ k)) ≤ 3 * δ` for `k ≥ N₀`.
    have hcompl_bound : ∀ k ≥ N₀,
        ∫⁻ p in (K₁ ×ˢ K₂)ᶜ, ennLogInnerCost C p ∂(πs (φ k)) ≤ δ + δ + δ := fun k hk ↦ by
      have hcov : (K₁ ×ˢ K₂)ᶜ ⊆ (K₁0ᶜ ×ˢ K₂0ᶜ) ∪ (K₁ᶜ ×ˢ K₂0) ∪ (K₁ ×ˢ K₂ᶜ) := by
        rintro ⟨u, v⟩ huv; simp only [mem_compl_iff, mem_prod, not_and_or] at huv
        by_cases hu₁ : u ∈ K₁
        · exact huv.elim (fun h ↦ False.elim (h hu₁)) (fun hv ↦ Or.inr ⟨hu₁, hv⟩)
        · by_cases hv₀ : v ∈ K₂0
          · exact Or.inl (Or.inr ⟨hu₁, hv₀⟩)
          · exact Or.inl (Or.inl ⟨fun hu₀ ↦ hu₁ (subset_union_left hu₀), hv₀⟩)
      have h2 : ∫⁻ p in K₁ᶜ ×ˢ K₂0, ennLogInnerCost C p ∂(πs (φ k)) ≤ δ := calc
        ∫⁻ p in K₁ᶜ ×ˢ K₂0, ennLogInnerCost C p ∂(πs (φ k))
          ≤ ∫⁻ _ in K₁ᶜ ×ˢ K₂0, M₂ ∂(πs (φ k)) := setLIntegral_mono measurable_const fun p hp ↦
            (ENNReal.ofReal_le_ofReal (habound₂ p.1 p.2 hp.2).2).trans le_self_add
        _ = M₂ * (πs (φ k)) (K₁ᶜ ×ˢ K₂0) := setLIntegral_const _ _
        _ ≤ M₂ * (πs (φ k)) (K₁ᶜ ×ˢ univ) :=
            mul_le_mul_right (measure_mono (Set.prod_mono Subset.rfl (subset_univ _))) _
        _ = M₂ * μ K₁ᶜ := by
            rw [(hπs (φ k)).measure_prod_univ hK₁_cpt.isClosed.measurableSet.compl]
        _ ≤ δ := hμK₁
      have h3 : ∫⁻ p in K₁ ×ˢ K₂ᶜ, ennLogInnerCost C p ∂(πs (φ k)) ≤ δ := calc
        ∫⁻ p in K₁ ×ˢ K₂ᶜ, ennLogInnerCost C p ∂(πs (φ k))
          ≤ ∫⁻ _ in K₁ ×ˢ K₂ᶜ, M₁ ∂(πs (φ k)) := setLIntegral_mono measurable_const fun p hp ↦
            (ENNReal.ofReal_le_ofReal (hm₁_bound p.1 hp.1 p.2)).trans le_self_add
        _ = M₁ * (πs (φ k)) (K₁ ×ˢ K₂ᶜ) := setLIntegral_const _ _
        _ ≤ M₁ * (πs (φ k)) (univ ×ˢ K₂ᶜ) :=
            mul_le_mul_right (measure_mono (Set.prod_mono (subset_univ _) Subset.rfl)) _
        _ = M₁ * ν K₂ᶜ := by
            rw [(hπs (φ k)).measure_univ_prod hK₂_cpt.isClosed.measurableSet.compl]
        _ ≤ δ := hνK₂
      calc ∫⁻ p in (K₁ ×ˢ K₂)ᶜ, ennLogInnerCost C p ∂(πs (φ k))
          ≤ ∫⁻ p in ((K₁0ᶜ ×ˢ K₂0ᶜ) ∪ (K₁ᶜ ×ˢ K₂0)) ∪ (K₁ ×ˢ K₂ᶜ),
              ennLogInnerCost C p ∂(πs (φ k)) := lintegral_mono_set hcov
        _ ≤ ∫⁻ p in (K₁0ᶜ ×ˢ K₂0ᶜ) ∪ (K₁ᶜ ×ˢ K₂0), ennLogInnerCost C p ∂(πs (φ k)) +
              ∫⁻ p in K₁ ×ˢ K₂ᶜ, ennLogInnerCost C p ∂(πs (φ k)) := lintegral_union_le _ _ _
        _ ≤ (∫⁻ p in K₁0ᶜ ×ˢ K₂0ᶜ, ennLogInnerCost C p ∂(πs (φ k)) +
              ∫⁻ p in K₁ᶜ ×ˢ K₂0, ennLogInnerCost C p ∂(πs (φ k))) +
              ∫⁻ p in K₁ ×ˢ K₂ᶜ, ennLogInnerCost C p ∂(πs (φ k)) :=
            add_le_add (lintegral_union_le _ _ _) le_rfl
        _ ≤ (δ + δ) + δ := add_le_add (add_le_add (htail₀ k hk) h2) h3
    -- Combine weak convergence of `f_trunc` and `((φ k + 1)⁻¹) → 0`.
    have htend_trunc_le : ∀ᶠ k in atTop,
        ∫⁻ p, (f_trunc p : ℝ≥0∞) ∂(πs (φ k)) ≤ couplingCost C P_star.toMeasure + δ :=
      (htrunc_tend.eventually (gt_mem_nhds (lt_of_le_of_lt htrunc_le_star
        (ENNReal.lt_add_right hcost_lt_top.ne hδ_pos.ne')))).mono fun _ hk ↦ hk.le
    have htend_inv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have hfun : (fun k : ℕ ↦ ((φ k : ℝ≥0∞) + 1)⁻¹) =
          (fun m : ℕ ↦ (m : ℝ≥0∞)⁻¹) ∘ (fun k : ℕ ↦ φ k + 1) := by ext k; simp
      rw [hfun]
      exact ENNReal.tendsto_inv_nat_nhds_zero.comp
        ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
    have htend_lhs : Tendsto (fun k : ℕ ↦ primalSup C μ ν - ((φ k : ℝ≥0∞) + 1)⁻¹)
        atTop (𝓝 (primalSup C μ ν)) := by
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds htend_inv (Or.inl hfin.ne)
    have hev_all : ∀ᶠ k in atTop,
        primalSup C μ ν - ((φ k : ℝ≥0∞) + 1)⁻¹ ≤ couplingCost C P_star.toMeasure + ε := by
      filter_upwards [htend_trunc_le, eventually_ge_atTop N₀] with k hk_trunc hk_N₀
      have hK_meas := (hK₁_cpt.isClosed.measurableSet.prod hK₂_cpt.isClosed.measurableSet).compl
      have hf_meas : Measurable (fun p ↦ (f_trunc p : ℝ≥0∞)) :=
        ENNReal.continuous_coe.measurable.comp f_trunc.continuous.measurable
      have hcost_k : couplingCost C (πs (φ k)) ≤
          ∫⁻ p, (f_trunc p : ℝ≥0∞) ∂(πs (φ k)) +
            ∫⁻ p in (K₁ ×ˢ K₂)ᶜ, ennLogInnerCost C p ∂(πs (φ k)) := by
        rw [couplingCost_def, ← lintegral_indicator hK_meas, ← lintegral_add_left hf_meas]
        exact lintegral_mono hpt
      have h4δ : δ + (δ + δ + δ) = (ε : ℝ≥0∞) := calc
        δ + (δ + δ + δ) = (δ + δ) + (δ + δ) := by abel
        _ = (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := by dsimp [δ]; rw [ENNReal.add_halves]
        _ = (ε : ℝ≥0∞) := ENNReal.add_halves _
      calc primalSup C μ ν - ((φ k : ℝ≥0∞) + 1)⁻¹ ≤ couplingCost C (πs (φ k)) := hπs_ge (φ k)
        _ ≤ _ := hcost_k
        _ ≤ (couplingCost C P_star.toMeasure + δ) + (δ + δ + δ) :=
            add_le_add hk_trunc (hcompl_bound k hk_N₀)
        _ = couplingCost C P_star.toMeasure + (ε : ℝ≥0∞) := by rw [add_assoc, h4δ]
    exact le_of_tendsto htend_lhs hev_all

end PrimalAttainmentTheorem

end PrimalAttainment

/-! ### Section 6: $c$-supercyclical monotonicity, strong duality, and dual attainment -/

section StrongDualityAndDualAttainment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A set `Γ ⊆ Ω_{C°} × Ω_C` is `logInnerCost`-*supercyclically monotone* if for every finite
family `(u_i, v_i) ∈ Γ` and every permutation `σ`,
`∑ i, logInnerCost C (u_i, v_{σ(i)}) ≤ ∑ i, logInnerCost C (u_i, v_i)`. -/
def IsLogSupercyclicallyMonotone (C : ProperCone ℝ E)
    (Γ : Set (Convex.omegaDualCone C × Convex.omegaCone C)) : Prop :=
  ∀ (n : ℕ) (u : Fin n → Convex.omegaDualCone C) (v : Fin n → Convex.omegaCone C),
    (∀ i, (u i, v i) ∈ Γ) → ∀ σ : Equiv.Perm (Fin n),
      ∑ i, logInnerCost C (u i, v (σ i)) ≤ ∑ i, logInnerCost C (u i, v i)

/-- Definitional unfolding of `IsLogSupercyclicallyMonotone`. -/
theorem isLogSupercyclicallyMonotone_def (C : ProperCone ℝ E)
    (Γ : Set (Convex.omegaDualCone C × Convex.omegaCone C)) :
    IsLogSupercyclicallyMonotone C Γ =
      (∀ (n : ℕ) (u : Fin n → Convex.omegaDualCone C) (v : Fin n → Convex.omegaCone C),
        (∀ i, (u i, v i) ∈ Γ) → ∀ σ : Equiv.Perm (Fin n),
          ∑ i, logInnerCost C (u i, v (σ i)) ≤ ∑ i, logInnerCost C (u i, v i)) := rfl

@[simp, grind =]
theorem isLogSupercyclicallyMonotone_iff {C : ProperCone ℝ E}
    {Γ : Set (Convex.omegaDualCone C × Convex.omegaCone C)} :
    IsLogSupercyclicallyMonotone C Γ ↔
      ∀ (n : ℕ) (u : Fin n → Convex.omegaDualCone C) (v : Fin n → Convex.omegaCone C),
        (∀ i, (u i, v i) ∈ Γ) → ∀ σ : Equiv.Perm (Fin n),
          ∑ i, logInnerCost C (u i, v (σ i)) ≤ ∑ i, logInnerCost C (u i, v i) := Iff.rfl

/-- Equivalent characterization via `TauCeti.IsCyclicallyMonotone (-logInnerCost C) Γ`. -/
theorem isLogSupercyclicallyMonotone_iff_isCyclicallyMonotone_neg {C : ProperCone ℝ E}
    {Γ : Set (Convex.omegaDualCone C × Convex.omegaCone C)} :
    IsLogSupercyclicallyMonotone C Γ ↔ TauCeti.IsCyclicallyMonotone (-logInnerCost C) Γ := by
  rw [isLogSupercyclicallyMonotone_iff, TauCeti.isCyclicallyMonotone_iff]
  refine forall₃_congr fun n u v ↦ imp_congr_right fun _ ↦ forall_congr' fun σ ↦ ?_
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_le_neg_iff]

variable [MeasurableSpace E] [BorelSpace E]

/-- Perturbation lemma: if `π` is a finite coupling with finite `couplingCost C π` and `n` points
in `π.support` violate `logInnerCost`-supercyclical monotonicity, then rerouting mass from small
open neighborhoods strictly increases `couplingCost C`. -/
private theorem exists_isCoupling_couplingCost_gt {C : ProperCone ℝ E}
    {μ : Measure (Convex.omegaDualCone C)} {ν : Measure (Convex.omegaCone C)}
    {π : Measure (Convex.omegaDualCone C × Convex.omegaCone C)} [IsFiniteMeasure π]
    (hπ : TauCeti.IsCoupling π μ ν) (hfin : couplingCost C π < ⊤)
    {n : ℕ} {u : Fin n → Convex.omegaDualCone C} {v : Fin n → Convex.omegaCone C}
    (hmem : ∀ i, (u i, v i) ∈ π.support) (σ : Equiv.Perm (Fin n))
    (hgt : ∑ i, logInnerCost C (u i, v i) < ∑ i, logInnerCost C (u i, v (σ i))) :
    ∃ π' : Measure (Convex.omegaDualCone C × Convex.omegaCone C),
      TauCeti.IsCoupling π' μ ν ∧ couplingCost C π < couplingCost C π' := by
  let c := ennLogInnerCost C
  have hc : Continuous c := continuous_ennLogInnerCost C
  have hcm : Measurable c := hc.measurable
  let F : (Fin n → Convex.omegaDualCone C × Convex.omegaCone C) → ℝ≥0∞ :=
    fun w ↦ ∑ i, c ((w i).1, (w (σ i)).2)
  let G : (Fin n → Convex.omegaDualCone C × Convex.omegaCone C) → ℝ≥0∞ := fun w ↦ ∑ i, c (w i)
  have hFc : Continuous F := continuous_finsetSum _ fun i _ ↦
    hc.comp ((continuous_apply i).fst.prodMk (continuous_apply (σ i)).snd)
  have hGc : Continuous G := continuous_finsetSum _ fun i _ ↦ hc.comp (continuous_apply i)
  have hFm : ∀ i, Measurable fun w : Fin n → Convex.omegaDualCone C × Convex.omegaCone C ↦
      ((w i).1, (w (σ i)).2) :=
    fun i ↦ (measurable_pi_apply i).fst.prodMk (measurable_pi_apply (σ i)).snd
  have hgt_enn : G (fun i ↦ (u i, v i)) < F (fun i ↦ (u i, v i)) := by
    change (∑ i, ennLogInnerCost C (u i, v i)) < ∑ i, ennLogInnerCost C (u i, v (σ i))
    simp_rw [ennLogInnerCost_def,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ logInnerCost_nonneg _]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ logInnerCost_nonneg _)).mpr hgt
  obtain ⟨W, hW, hWF⟩ := isOpen_pi_iff'.1 (isOpen_lt hGc hFc) (fun i ↦ (u i, v i)) hgt_enn
  have hWm : ∀ i, MeasurableSet (W i) := fun i ↦ (hW i).1.measurableSet
  have hW0 : ∀ i, π (W i) ≠ 0 := fun i ↦
    ((Measure.mem_support_iff_forall _).1 (hmem i) _ ((hW i).1.mem_nhds (hW i).2)).ne'
  have hn : n ≠ 0 := by rintro rfl; simp at hgt
  let ρ : Fin n → Measure (Convex.omegaDualCone C × Convex.omegaCone C) :=
    fun i ↦ (π (W i))⁻¹ • π.restrict (W i)
  have : ∀ i, IsProbabilityMeasure (ρ i) := fun i ↦
    ⟨by simp [ρ, ENNReal.inv_mul_cancel (hW0 i) (measure_ne_top π _)]⟩
  let P := Measure.pi ρ
  have hev : ∀ i, MeasurePreserving (Function.eval i) P (ρ i) := measurePreserving_eval ρ
  have hGF : ∀ᵐ w ∂P, G w < F w := by
    have : ∀ᵐ w ∂P, ∀ i, w i ∈ W i := ae_all_iff.2 fun i ↦
      (hev i).quasiMeasurePreserving.ae (Measure.ae_smul_measure (ae_restrict_mem (hWm i)) _)
    filter_upwards [this] with w hw using hWF (Set.mem_univ_pi.2 hw)
  let τ : Fin n → Measure (Convex.omegaDualCone C × Convex.omegaCone C) :=
    fun i ↦ P.map fun w ↦ ((w i).1, (w (σ i)).2)
  have hτ : TauCeti.IsCoupling (Measure.sum τ) (Measure.sum ρ).fst (Measure.sum ρ).snd :=
    TauCeti.isCoupling_sum_map_pi ρ σ
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_min fun i ↦ π (W i)
  set t : ℝ≥0∞ := π (W j) / n
  have ht0 : t ≠ 0 := ENNReal.div_ne_zero.2 ⟨hW0 j, ENNReal.natCast_ne_top n⟩
  have httop : t ≠ ∞ := ENNReal.div_ne_top (measure_ne_top π _) (Nat.cast_ne_zero.2 hn)
  let κ := t • Measure.sum ρ
  have hκ : κ ≤ π := Measure.smul_sum_inv_smul_restrict_le hj
  have : IsFiniteMeasure κ := isFiniteMeasure_of_le π hκ
  have hκ' : TauCeti.IsCoupling κ κ.fst κ.snd := ⟨rfl, rfl⟩
  have hρ' : TauCeti.IsCoupling κ (t • (Measure.sum ρ).fst) (t • (Measure.sum ρ).snd) :=
    (TauCeti.IsCoupling.mk rfl rfl).smul t
  have hπ'_coup : TauCeti.IsCoupling (π - κ + t • Measure.sum τ) μ ν := by
    refine hπ.sub_add hκ ?_
    rw [hκ'.fst_eq.symm.trans hρ'.fst_eq, hκ'.snd_eq.symm.trans hρ'.snd_eq]
    exact hτ.smul t
  refine ⟨π - κ + t • Measure.sum τ, hπ'_coup, ?_⟩
  have hlintegral_sum : ∀ ξ : Fin n → Measure (Convex.omegaDualCone C × Convex.omegaCone C),
      ∫⁻ z, c z ∂(t • Measure.sum ξ) = t * ∑ i, ∫⁻ z, c z ∂ξ i := fun ξ ↦ by
    rw [lintegral_smul_measure, lintegral_sum_measure, tsum_fintype, smul_eq_mul]
  have hτint : ∑ i, ∫⁻ z, c z ∂τ i = ∫⁻ w, F w ∂P :=
    calc ∑ i, ∫⁻ z, c z ∂τ i = ∑ i, ∫⁻ w, c ((w i).1, (w (σ i)).2) ∂P :=
          Finset.sum_congr rfl fun i _ ↦ lintegral_map hcm (hFm i)
      _ = ∫⁻ w, F w ∂P := (lintegral_finsetSum _ fun i _ ↦ hcm.comp (hFm i)).symm
  have hρint : ∑ i, ∫⁻ z, c z ∂ρ i = ∫⁻ w, G w ∂P :=
    calc ∑ i, ∫⁻ z, c z ∂ρ i = ∑ i, ∫⁻ w, c (w i) ∂P :=
          Finset.sum_congr rfl fun i _ ↦ ((hev i).lintegral_comp hcm).symm
      _ = ∫⁻ w, G w ∂P :=
          (lintegral_finsetSum _ fun i _ ↦ hcm.comp (measurable_pi_apply i)).symm
  have hπeq : ∫⁻ z, c z ∂π = ∫⁻ z, c z ∂(π - κ) + t * ∫⁻ w, G w ∂P := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hκ]
    rw [lintegral_add_measure, hlintegral_sum, hρint]
  have hGfin : ∫⁻ w, G w ∂P ≠ ∞ := fun htop ↦ by
    have hle : t * ∫⁻ w, G w ∂P ≤ ∫⁻ z, c z ∂π := by
      rw [← hρint, ← hlintegral_sum]; exact lintegral_mono' hκ le_rfl
    rw [htop, ENNReal.mul_top ht0] at hle
    exact hfin.ne (top_le_iff.1 hle)
  have hGF_int : ∫⁻ w, G w ∂P < ∫⁻ w, F w ∂P :=
    lintegral_strict_mono (IsProbabilityMeasure.ne_zero P)
      hFc.measurable.aemeasurable hGfin hGF
  rw [couplingCost_def, couplingCost_def]
  change ∫⁻ z, c z ∂π < ∫⁻ z, c z ∂(π - κ + t • Measure.sum τ)
  rw [lintegral_add_measure, hlintegral_sum, hτint, hπeq]
  refine ENNReal.add_lt_add_left ?_ (ENNReal.mul_lt_mul_right ht0 httop hGF_int)
  exact ne_top_of_le_ne_top hfin.ne (lintegral_mono' Measure.sub_le le_rfl)

/-- Every maximizing coupling of finite cost has `logInnerCost`-supercyclically monotone
topological support. -/
theorem isLogSupercyclicallyMonotone_support_of_couplingCost_eq_primalSup {C : ProperCone ℝ E}
    {μ : Measure (Convex.omegaDualCone C)} [IsProbabilityMeasure μ]
    {ν : Measure (Convex.omegaCone C)}
    {π : Measure (Convex.omegaDualCone C × Convex.omegaCone C)}
    (hπ : TauCeti.IsCoupling π μ ν) (hopt : couplingCost C π = primalSup C μ ν)
    (hfin : primalSup C μ ν < ⊤) :
    IsLogSupercyclicallyMonotone C π.support := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  rw [isLogSupercyclicallyMonotone_iff]
  intro n u v hmem σ
  by_contra hnot; push Not at hnot
  obtain ⟨π', hπ', hgt⟩ :=
    exists_isCoupling_couplingCost_gt hπ (hopt.trans_lt hfin) hmem σ hnot
  exact (hgt.trans_le (couplingCost_le_primalSup hπ')).not_ge hopt.ge

/-- **Core dual attainment from a finite maximizing coupling**: when `primalSup C μ ν < ⊤`,
there exist admissible potentials `h ∈ L¹(μ)` and `g ∈ L¹(ν)` dominating `logInnerCost C`
everywhere on `Ω_{C°} × Ω_C` and realizing both `primalSup C μ ν` and `dualInf C μ ν`. -/
theorem exists_isDualAdmissible_eq_of_primalSup_lt_top {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    (μ : Measure (Convex.omegaDualCone C)) [IsProbabilityMeasure μ]
    (ν : Measure (Convex.omegaCone C)) [IsProbabilityMeasure ν]
    (hfin : primalSup C μ ν < ⊤) :
    ∃ (h : Convex.omegaDualCone C → ℝ) (g : Convex.omegaCone C → ℝ),
      IsDualAdmissible C μ ν h g ∧
        ENNReal.ofReal (∫ u, h u ∂μ + ∫ v, g v ∂ν) = primalSup C μ ν ∧
        ENNReal.ofReal (∫ u, h u ∂μ + ∫ v, g v ∂ν) = dualInf C μ ν := by
  classical
  have : PolishSpace ↥(Convex.omegaDualCone C) := polishSpace_omegaDualCone C
  have : PolishSpace ↥(Convex.omegaCone C) := polishSpace_omegaCone C
  obtain ⟨π, hπ, hopt⟩ := exists_isCoupling_couplingCost_eq_primalSup hint μ ν
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hfin_π : couplingCost C π < ⊤ := hopt.trans_lt hfin
  have hc_int : Integrable (logInnerCost C) π := couplingCost_lt_top_iff_integrable.mp hfin_π
  have hS_cyc : TauCeti.IsCyclicallyMonotone (-logInnerCost C) π.support :=
    isLogSupercyclicallyMonotone_iff_isCyclicallyMonotone_neg.mp
      (isLogSupercyclicallyMonotone_support_of_couplingCost_eq_primalSup hπ hopt hfin)
  obtain ⟨φ, ψ, A, B, hAmeas, _, hμA, hνB, hφmeas, hψmeas, hfeasAB, hsum_neg⟩ :=
    hπ.exists_ae_add_eq_of_isCyclicallyMonotone (continuous_logInnerCost C).neg.measurable
      Measure.isClosed_support.measurableSet hS_cyc Measure.support_mem_ae
  obtain ⟨u₁, hu₁⟩ := (measure_eq_zero_iff_ae_notMem.mp hμA).exists
  obtain ⟨v₁, hv₁⟩ := (measure_eq_zero_iff_ae_notMem.mp hνB).exists
  have hu₁A : u₁ ∈ A := notMem_compl_iff.mp hu₁
  have hv₁B : v₁ ∈ B := notMem_compl_iff.mp hv₁
  let m_B : ℝ := φ u₁
  let m_A : ℝ := ψ v₁
  have hg₀_lb : ∀ v ∈ B, m_B ≤ -ψ v := fun v hv ↦ by
    have h1 := hfeasAB u₁ hu₁A v hv; simp only [Pi.neg_apply] at h1
    have h2 := logInnerCost_nonneg (C := C) (u₁, v)
    change φ u₁ ≤ -ψ v; linarith
  have hh₀_lb : ∀ u ∈ A, m_A ≤ -φ u := fun u hu ↦ by
    have h1 := hfeasAB u hu v₁ hv₁B; simp only [Pi.neg_apply] at h1
    have h2 := logInnerCost_nonneg (C := C) (u, v₁)
    change ψ v₁ ≤ -φ u; linarith
  let K_h : ℝ := max 0 (-m_B)
  let K_g : ℝ := max (max 0 (-m_A)) (-m_B)
  let h : Convex.omegaDualCone C → ℝ :=
    fun u ↦ if u ∈ A then -φ u else dualEnvelope C u + K_h
  let g : Convex.omegaCone C → ℝ :=
    fun v ↦ if v ∈ B then -ψ v else primalEnvelope C v + K_g
  have hdom : ∀ (u : Convex.omegaDualCone C) (v : Convex.omegaCone C),
      logInnerCost C (u, v) ≤ h u + g v := fun u v ↦ by
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ B
    · simp only [h, g, ite_eq_left hu, ite_eq_left hv]
      have h1 := hfeasAB u hu v hv; simp only [Pi.neg_apply] at h1; linarith
    · simp only [h, g, ite_eq_left hu, ite_eq_right hv]
      have h3 : -m_A ≤ K_g := (le_max_right 0 (-m_A)).trans (le_max_left _ _)
      linarith [hh₀_lb u hu, logInnerCost_le_primalEnvelope hsal u v]
    · simp only [h, g, ite_eq_right hu, ite_eq_left hv]
      have h3 : -m_B ≤ K_h := le_max_right 0 (-m_B)
      linarith [hg₀_lb v hv, logInnerCost_le_dualEnvelope hint u v]
    · simp only [h, g, ite_eq_right hu, ite_eq_right hv]
      have h3 : 0 ≤ K_h := le_max_left 0 (-m_B)
      have h4 : 0 ≤ K_g := (le_max_left 0 (-m_A)).trans (le_max_left _ _)
      linarith [logInnerCost_le_dualEnvelope hint u v, primalEnvelope_nonneg hsal v]
  have haeA_μ : ∀ᵐ u ∂μ, u ∈ A :=
    (measure_eq_zero_iff_ae_notMem.mp hμA).mono fun _ hx ↦ notMem_compl_iff.mp hx
  have haeB_ν : ∀ᵐ v ∂ν, v ∈ B :=
    (measure_eq_zero_iff_ae_notMem.mp hνB).mono fun _ hy ↦ notMem_compl_iff.mp hy
  have hsum_eq : ∀ᵐ z ∂π, h z.1 + g z.2 = logInnerCost C z := by
    filter_upwards [hsum_neg, hπ.measurePreserving_fst.quasiMeasurePreserving.ae haeA_μ,
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae haeB_ν] with z hz hzA hzB
    simp only [h, g, ite_eq_left hzA, ite_eq_left hzB]; simp only [Pi.neg_apply] at hz; linarith
  have hh_meas : Measurable h := Measurable.ite hAmeas hφmeas.neg
    ((continuous_dualEnvelope hint).measurable.add measurable_const)
  have hg_aemeas : AEMeasurable g ν :=
    hψmeas.neg.congr (haeB_ν.mono fun v hv ↦ by simp [g, hv])
  let c_A : ℝ := min m_A 0
  let c_B : ℝ := min m_B 0
  have hh_ge : ∀ u, c_A ≤ h u := fun u ↦ by
    by_cases hu : u ∈ A
    · simp only [h, ite_eq_left hu]; exact (min_le_left _ _).trans (hh₀_lb u hu)
    · simp only [h, ite_eq_right hu]
      have h2 : 0 ≤ K_h := le_max_left 0 (-m_B)
      linarith [dualEnvelope_nonneg hint u, min_le_right m_A 0]
  have hg_ge : ∀ v, c_B ≤ g v := fun v ↦ by
    by_cases hv : v ∈ B
    · simp only [g, ite_eq_left hv]; exact (min_le_left _ _).trans (hg₀_lb v hv)
    · simp only [g, ite_eq_right hv]
      have h2 : 0 ≤ K_g := (le_max_left 0 (-m_A)).trans (le_max_left _ _)
      linarith [primalEnvelope_nonneg hsal v, min_le_right m_B 0]
  obtain ⟨hh_int, hg_int⟩ : Integrable h μ ∧ Integrable g ν := by
    have hmaj : Integrable (fun z : Convex.omegaDualCone C × Convex.omegaCone C ↦
        logInnerCost C z + (|c_A| + |c_B| - c_A - c_B)) π := hc_int.add (integrable_const _)
    have hbound : ∀ᵐ z ∂π,
        ‖h z.1‖ ≤ logInnerCost C z + (|c_A| + |c_B| - c_A - c_B) ∧
          ‖g z.2‖ ≤ logInnerCost C z + (|c_A| + |c_B| - c_A - c_B) := by
      filter_upwards [hsum_eq] with z hz
      have h1 := hh_ge z.1; have h2 := hg_ge z.2
      have ha1 := le_abs_self c_A; have ha2 := neg_abs_le c_A
      have hb1 := le_abs_self c_B; have hb2 := neg_abs_le c_B
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨abs_le.mpr ⟨by linarith [logInnerCost_nonneg z], by linarith⟩,
        abs_le.mpr ⟨by linarith [logInnerCost_nonneg z], by linarith⟩⟩
    exact ⟨(hπ.measurePreserving_fst.integrable_comp hh_meas.aestronglyMeasurable).mp <|
        hmaj.mono' (hh_meas.aestronglyMeasurable.comp_measurePreserving hπ.measurePreserving_fst)
          (hbound.mono fun _ hz ↦ hz.1),
      (hπ.measurePreserving_snd.integrable_comp hg_aemeas.aestronglyMeasurable).mp <|
        hmaj.mono' (hg_aemeas.aestronglyMeasurable.comp_measurePreserving hπ.measurePreserving_snd)
          (hbound.mono fun _ hz ↦ hz.2)⟩
  have hadm : IsDualAdmissible C μ ν h g := ⟨hh_int, hg_int, hdom⟩
  have hint_eq : ∫ u, h u ∂μ + ∫ v, g v ∂ν = ∫ z, logInnerCost C z ∂π := by
    rw [← hπ.integral_comp_fst hh_int.aestronglyMeasurable,
      ← hπ.integral_comp_snd hg_int.aestronglyMeasurable,
      ← integral_add (hπ.integrable_comp_fst hh_int) (hπ.integrable_comp_snd hg_int)]
    exact integral_congr_ae hsum_eq
  have hval_primal : ENNReal.ofReal (∫ u, h u ∂μ + ∫ v, g v ∂ν) = primalSup C μ ν := by
    rw [hint_eq, ← couplingCost_eq_ofReal_integral hc_int, hopt]
  have hval_dual : ENNReal.ofReal (∫ u, h u ∂μ + ∫ v, g v ∂ν) = dualInf C μ ν :=
    le_antisymm (hval_primal.trans_le (primalSup_le_dualInf C μ ν))
      (dualInf_le_of_isDualAdmissible hadm)
  exact ⟨h, g, hadm, hval_primal, hval_dual⟩

/-- **Strong Duality**: for any salient proper cone `C` with nonempty interior and Borel
probability measures `μ` on `Ω_{C°}` and `ν` on `Ω_C`, `primalSup C μ ν = dualInf C μ ν`
(including the `∞ = ∞` case when no integrable dominating pair exists). -/
theorem primalSup_eq_dualInf {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    (μ : Measure (Convex.omegaDualCone C)) [IsProbabilityMeasure μ]
    (ν : Measure (Convex.omegaCone C)) [IsProbabilityMeasure ν] :
    primalSup C μ ν = dualInf C μ ν := by
  rcases eq_or_lt_of_le (le_top : primalSup C μ ν ≤ ⊤) with htop | hfin
  · exact le_antisymm (primalSup_le_dualInf C μ ν) (htop ▸ le_top)
  · obtain ⟨_, _, _, hval_primal, hval_dual⟩ :=
      exists_isDualAdmissible_eq_of_primalSup_lt_top hsal hint μ ν hfin
    exact hval_primal.symm.trans hval_dual

/-- **Dual Attainment**: when `dualInf C μ ν < ⊤` (for instance, when `ν` has compact support in
`Ω_C` via `exists_integrable_upper_bound_of_compact_support`), the infimum defining `dualInf C μ ν`
is attained by an admissible pair `(h, g)`. -/
theorem exists_isDualAdmissible_eq_dualInf {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    (μ : Measure (Convex.omegaDualCone C)) [IsProbabilityMeasure μ]
    (ν : Measure (Convex.omegaCone C)) [IsProbabilityMeasure ν]
    (hfin : dualInf C μ ν < ⊤) :
    ∃ (h : Convex.omegaDualCone C → ℝ) (g : Convex.omegaCone C → ℝ),
      IsDualAdmissible C μ ν h g ∧
        ENNReal.ofReal (∫ u, h u ∂μ + ∫ v, g v ∂ν) = dualInf C μ ν ∧
        ∫ u, h u ∂μ + ∫ v, g v ∂ν = (dualInf C μ ν).toReal := by
  obtain ⟨h, g, hadm, _, hval_dual⟩ :=
    exists_isDualAdmissible_eq_of_primalSup_lt_top hsal hint μ ν
      ((primalSup_le_dualInf C μ ν).trans_lt hfin)
  have hnn : 0 ≤ ∫ u, h u ∂μ + ∫ v, g v ∂ν :=
    (couplingCost_le_ofReal_integral_of_isDualAdmissible (TauCeti.isCoupling_prod μ ν) hadm).1
  exact ⟨h, g, hadm, hval_dual, by rw [← hval_dual, ENNReal.toReal_ofReal hnn]⟩

/-- **Full Primal–Dual Max–Min Attainment**: whenever `dualInf C μ ν < ⊤` (in particular, when
`ν` has compact support in `Ω_C`), there exist a maximizing coupling `π* ∈ M(μ, ν)` and a
minimizing admissible pair `(h*, g*) ∈ L¹(μ) × L¹(ν)` such that `logInnerCost C` is
`π*`-integrable, `∫ logInnerCost C dπ* = ∫ h* dμ + ∫ g* dν`, and
`h*(u) + g*(v) = logInnerCost C (u, v)` holds `π*`-almost everywhere. -/
theorem kantorovich_duality_max_min {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    (μ : Measure (Convex.omegaDualCone C)) [IsProbabilityMeasure μ]
    (ν : Measure (Convex.omegaCone C)) [IsProbabilityMeasure ν]
    (hfin : dualInf C μ ν < ⊤) :
    ∃ (π : Measure (Convex.omegaDualCone C × Convex.omegaCone C))
      (h : Convex.omegaDualCone C → ℝ) (g : Convex.omegaCone C → ℝ),
      TauCeti.IsCoupling π μ ν ∧
        Integrable (logInnerCost C) π ∧
        IsDualAdmissible C μ ν h g ∧
        couplingCost C π = primalSup C μ ν ∧
        ENNReal.ofReal (∫ u, h u ∂μ + ∫ v, g v ∂ν) = dualInf C μ ν ∧
        primalSup C μ ν = dualInf C μ ν ∧
        ∫ p, logInnerCost C p ∂π = ∫ u, h u ∂μ + ∫ v, g v ∂ν ∧
        (∀ᵐ p ∂π, logInnerCost C p = h p.1 + g p.2) := by
  have hduality := primalSup_eq_dualInf hsal hint μ ν
  obtain ⟨π, hπ, hopt⟩ := exists_isCoupling_couplingCost_eq_primalSup hint μ ν
  obtain ⟨h, g, hadm, hdual_ofReal, hdual_toReal⟩ :=
    exists_isDualAdmissible_eq_dualInf hsal hint μ ν hfin
  have hfin_π : couplingCost C π < ⊤ := hopt.trans_lt (hduality.trans_lt hfin)
  have hc_int : Integrable (logInnerCost C) π := couplingCost_lt_top_iff_integrable.mp hfin_π
  have hint_eq : ∫ p, logInnerCost C p ∂π = ∫ u, h u ∂μ + ∫ v, g v ∂ν := by
    rw [← toReal_couplingCost_eq_integral hfin_π, hopt, hduality, hdual_toReal]
  have hsum_int : Integrable (fun p : Convex.omegaDualCone C × Convex.omegaCone C ↦
      h p.1 + g p.2) π := hπ.integrable_add_split hadm.1 hadm.2.1
  have hgap_int : ∫ p, (h p.1 + g p.2 - logInnerCost C p) ∂π = 0 := by
    rw [integral_sub hsum_int hc_int,
      integral_add (hπ.integrable_comp_fst hadm.1) (hπ.integrable_comp_snd hadm.2.1),
      hπ.integral_comp_fst hadm.1.aestronglyMeasurable,
      hπ.integral_comp_snd hadm.2.1.aestronglyMeasurable, ← hint_eq, sub_self]
  have hae_zero : (fun p : Convex.omegaDualCone C × Convex.omegaCone C ↦
      h p.1 + g p.2 - logInnerCost C p) =ᵐ[π] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun p : Convex.omegaDualCone C × Convex.omegaCone C ↦
        sub_nonneg.mpr (hadm.2.2 p.1 p.2))
      (hsum_int.sub hc_int)).mp hgap_int
  refine ⟨π, h, g, hπ, hc_int, hadm, hopt, hdual_ofReal, hduality, hint_eq, ?_⟩
  filter_upwards [hae_zero] with p hp
  simp only [Pi.zero_apply] at hp; linarith

/-- Specialization of `kantorovich_duality_max_min` under compact support of `ν` in `Ω_C`. -/
theorem kantorovich_duality_of_compact_support {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    (μ : Measure (Convex.omegaDualCone C)) [IsProbabilityMeasure μ]
    (ν : Measure (Convex.omegaCone C)) [IsProbabilityMeasure ν]
    {K_ν : Set (Convex.omegaCone C)} (hK : IsCompact K_ν) (hνK : ν K_νᶜ = 0) :
    ∃ (π : Measure (Convex.omegaDualCone C × Convex.omegaCone C))
      (h : Convex.omegaDualCone C → ℝ) (g : Convex.omegaCone C → ℝ),
      TauCeti.IsCoupling π μ ν ∧
        Integrable (logInnerCost C) π ∧
        IsDualAdmissible C μ ν h g ∧
        couplingCost C π = primalSup C μ ν ∧
        ENNReal.ofReal (∫ u, h u ∂μ + ∫ v, g v ∂ν) = dualInf C μ ν ∧
        primalSup C μ ν = dualInf C μ ν ∧
        ∫ p, logInnerCost C p ∂π = ∫ u, h u ∂μ + ∫ v, g v ∂ν ∧
        (∀ᵐ p ∂π, logInnerCost C p = h p.1 + g p.2) :=
  kantorovich_duality_max_min hsal hint μ ν
    (exists_integrable_upper_bound_of_compact_support hsal μ ν hK hνK).2.2

end StrongDualityAndDualAttainment

/-! ### Section 7: Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityFinTwo

/-- Joint intended-domain non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` (`n = 2 ≥ 2`):
Borel probability measures on `Ω_{C°}` and `Ω_C` with compact support satisfying all hypotheses of
`kantorovich_duality_of_compact_support`. -/
theorem nonvacuity_kantorovich_duality_finTwo :
    let C := Convex.nonnegQuadrantFinTwo
    ∃ (μ : Measure (Convex.omegaDualCone C)) (ν : Measure (Convex.omegaCone C))
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (K_ν : Set (Convex.omegaCone C)),
      IsCompact K_ν ∧ ν K_νᶜ = 0 ∧
        ∃ (π : Measure (Convex.omegaDualCone C × Convex.omegaCone C))
          (h : Convex.omegaDualCone C → ℝ) (g : Convex.omegaCone C → ℝ),
          TauCeti.IsCoupling π μ ν ∧
            Integrable (logInnerCost C) π ∧
            IsDualAdmissible C μ ν h g ∧
            primalSup C μ ν = dualInf C μ ν ∧
            dualInf C μ ν < ⊤ ∧
            ∫ p, logInnerCost C p ∂π = ∫ u, h u ∂μ + ∫ v, g v ∂ν := by
  intro C
  obtain ⟨e₀, he₀_norm, he₀_int, hne₀_int⟩ :=
    Convex.exists_unit_axis_mem_interior_inter_neg_interior_polarCone
      Convex.salient_nonnegQuadrantFinTwo Convex.interior_nonnegQuadrantFinTwo_nonempty
  let u₀ : Convex.omegaDualCone C :=
    ⟨⟨-e₀, by rw [Metric.mem_sphere, dist_zero_right, norm_neg, he₀_norm]⟩, hne₀_int⟩
  let v₀ : Convex.omegaCone C :=
    ⟨⟨e₀, by rw [Metric.mem_sphere, dist_zero_right, he₀_norm]⟩, he₀_int⟩
  let μ : Measure (Convex.omegaDualCone C) := Measure.dirac u₀
  let ν : Measure (Convex.omegaCone C) := Measure.dirac v₀
  have hK : IsCompact ({v₀} : Set (Convex.omegaCone C)) := isCompact_singleton
  have hνK : ν ({v₀} : Set (Convex.omegaCone C))ᶜ = 0 := by
    simp [ν]
  have hfin := (exists_integrable_upper_bound_of_compact_support
    Convex.salient_nonnegQuadrantFinTwo μ ν hK hνK).2.2
  obtain ⟨π, h, g, hπ, hc, hadm, _, _, hsd, hint_eq, _⟩ :=
    kantorovich_duality_of_compact_support
      Convex.salient_nonnegQuadrantFinTwo Convex.interior_nonnegQuadrantFinTwo_nonempty
      μ ν hK hνK
  exact ⟨μ, ν, inferInstance, inferInstance, {v₀}, hK, hνK,
    ⟨π, h, g, hπ, hc, hadm, hsd, hfin, hint_eq⟩⟩

end NonVacuityFinTwo

end Papers.arxiv_2503_10449
end
