module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "Clarke Differentials and the
   Envelope Theorem in Dynamic Programming", arXiv:2509.17103v4, https://arxiv.org/abs/2509.17103v4,
   DOI: https://doi.org/10.23952/cot.2027.1. Original paper copyright (c) 2025 Yuhki Hosoya,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17103.EconomicModels
public import Papers.arxiv_2509_17103.EnvelopeTheorem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Economic Applications of Benveniste–Scheinkman and Clarke Envelope Theorems

Formalization of the concave Ramsey–Cass–Koopmans (RCK) applications in Section 3.3 of Yuhki
Hosoya, *Clarke Differentials and the Envelope Theorem in Dynamic Programming* (`arXiv:2509.17103`,
`sagara2.tex`, lines 484–520):

1. **AK and general neoclassical technologies**: verification of Proposition 8 and concavity
   hypotheses for `akTech` (`akTech_rckProduction_prop7_hypotheses`) and general neoclassical
   production functions `f` (`rckProduction_prop7_hypotheses_of_f`).
2. **Graph geometry and `C¹` interior reward**: convexity and interior characterization of the
   feasible graph `correspondenceGraph (closure rckStateSet) (rckCorr F)`
   (`rck_correspondenceGraph_convex_and_interior`) and `C¹` smoothness of `rckReward u F` on
   `interior T` (`rck_reward_contDiffOn_interior`).
3. **Smooth and nonsmooth concave RCK envelope theorems**:
   - Benveniste–Scheinkman differentiability (`rck_smooth_concave_satisfies_benveniste_scheinkman`),
     the explicit scalar envelope derivative identity (`rck_smooth_concave_value_deriv_eq`),
     general and single-policy Clarke envelope theorems with strong/Hadamard differentiability
     (`rck_smooth_concave_satisfies_clarke_envelope`,
     `rck_smooth_concave_singleton_policy_and_strongDeriv`), the direct production-function
     formulation (`rck_smooth_concave_of_f_satisfies_benveniste_scheinkman_and_clarke`), and the
     flagship log-utility Cobb–Douglas witness (`crra_log_cobbDouglas_envelope_witness`).
   - Nonsmooth Inada boundary non-optimality (`rck_zero_notMem_policyCorr_of_nonsmooth_inada`,
     `rck_prod_notMem_policyCorr_of_nonsmooth_inada`), barrier and hemicontinuity properties
     (`rck_nonsmooth_concave_barrier_and_uhc`), unconditional Clarke envelope inclusions without
     Clarke regularity (`rck_nonsmooth_concave_satisfies_clarke_envelope`), and a piecewise-linear
     RCK sharpness witness whose concave reward fails Clarke regularity at every optimal policy
     (`rck_nonsmooth_concave_reward_not_clarkeRegular_example`).

## Main declarations

All declarations live inside `namespace Papers.arxiv_2509_17103.DynamicProgramming`:
`akTech_rckProduction_prop7_hypotheses`, `rckProduction_prop7_hypotheses_of_f`,
`rck_correspondenceGraph_convex_and_interior`, `rck_reward_contDiffOn_interior`,
`rck_smooth_concave_satisfies_benveniste_scheinkman`, `rck_smooth_concave_value_deriv_eq`,
`rck_smooth_concave_satisfies_clarke_envelope`,
`rck_smooth_concave_singleton_policy_and_strongDeriv`,
`rck_smooth_concave_of_f_satisfies_benveniste_scheinkman_and_clarke`,
`crra_log_cobbDouglas_envelope_witness`, `rck_zero_notMem_policyCorr_of_nonsmooth_inada`,
`rck_prod_notMem_policyCorr_of_nonsmooth_inada`, `rck_nonsmooth_concave_barrier_and_uhc`,
`rck_nonsmooth_concave_satisfies_clarke_envelope`, and
`rck_nonsmooth_concave_reward_not_clarkeRegular_example`.
-/

@[expose] public section

namespace Papers.arxiv_2509_17103

noncomputable section

open Filter Set Metric Topology VariationalAnalysis
open scoped NNReal ContDiff

namespace DynamicProgramming

/-! ### AK and General Neoclassical RCK Technologies -/

section RCKTechnologies

/-- Verification of Proposition 8 and concavity hypotheses for the linear AK production
technology `F(k) = A * k + (1 - d) * k` with `0 < A < d ≤ 1`. -/
theorem akTech_rckProduction_prop7_hypotheses {A d : ℝ} (hA₀ : 0 < A) (hAd : A < d) (hd₁ : d ≤ 1) :
    ContinuousOn (rckProduction (akTech A) d) (Set.Ici 0) ∧
      MonotoneOn (rckProduction (akTech A) d) (Set.Ici 0) ∧
      rckProduction (akTech A) d 0 = 0 ∧
      Filter.limsup (fun k : ℝ ↦ ((rckProduction (akTech A) d k / k : ℝ) : EReal)) atTop < 1 ∧
      ConcaveOn ℝ (Set.Ici 0) (rckProduction (akTech A) d) := by
  refine ⟨((continuous_const.mul continuous_id).add
      (continuous_const.mul continuous_id)).continuousOn,
    fun _ _ _ _ hxy ↦ ?_, by simp [rckProduction_apply, akTech_apply], ?_, ?_⟩
  · simp only [rckProduction_apply, akTech_apply]; nlinarith
  · have hev : (fun k : ℝ ↦ ((rckProduction (akTech A) d k / k : ℝ) : EReal)) =ᶠ[atTop]
        fun _ ↦ ((A + 1 - d : ℝ) : EReal) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      simp only [rckProduction_apply, akTech_apply, EReal.coe_eq_coe_iff]
      field_simp [hk.ne']; ring
    rw [Filter.limsup_congr hev, Filter.limsup_const, show (1 : EReal) = ((1 : ℝ) : EReal) by rfl,
      EReal.coe_lt_coe_iff]; linarith
  · refine ⟨convex_Ici (0 : ℝ), fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul, rckProduction_apply, akTech_apply]; nlinarith

/-- Translation of neoclassical production hypotheses on `f` (`sagara2.tex`, lines 503–504) into
the reduced-form Proposition 8 and concavity hypotheses on `F(k) = f(k) + (1 - d) * k`. -/
theorem rckProduction_prop7_hypotheses_of_f {f : ℝ → ℝ} {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_zero : f 0 = 0)
    (hf_limsup : Filter.limsup (fun k : ℝ ↦ ((f k / k : ℝ) : EReal)) atTop < (d : EReal))
    (hf_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, d * k < f k)
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) :
    ContinuousOn (rckProduction f d) (Set.Ici 0) ∧
      MonotoneOn (rckProduction f d) (Set.Ici 0) ∧
      rckProduction f d 0 = 0 ∧
      Filter.limsup (fun k : ℝ ↦ ((rckProduction f d k / k : ℝ) : EReal)) atTop < 1 ∧
      (∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < rckProduction f d k) ∧
      ConcaveOn ℝ (Set.Ici 0) (rckProduction f d) := by
  refine ⟨hf_cont.add (continuous_const.mul continuous_id).continuousOn,
    fun x hx y hy hxy ↦ add_le_add (hf_mono hx hy hxy)
      (mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hd₁)),
    by simp [rckProduction_apply, hf_zero], ?_, ?_, ?_⟩
  · obtain ⟨y, hlim_lt, hyd⟩ := exists_between hf_limsup
    let r : ℝ := max y.toReal (d / 2)
    have hr_lt : r < d := by
      dsimp only [r]; refine max_lt ?_ (by linarith)
      rcases eq_or_ne y ⊥ with rfl | hyb
      · simpa using hd₀
      · exact EReal.coe_lt_coe_iff.1 ((EReal.coe_toReal hyd.ne_top hyb).symm ▸ hyd)
    have hlim_r : Filter.limsup (fun k : ℝ ↦ ((f k / k : ℝ) : EReal)) atTop < (r : EReal) := by
      refine hlim_lt.trans_le ?_
      rcases eq_or_ne y ⊥ with rfl | hyb
      · exact bot_le
      · rw [← EReal.coe_toReal hyd.ne_top hyb, EReal.coe_le_coe_iff]; exact le_max_left _ _
    have hev_le : ∀ᶠ k in atTop,
        ((rckProduction f d k / k : ℝ) : EReal) ≤ ((r + 1 - d : ℝ) : EReal) := by
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlim_r,
        eventually_gt_atTop (0 : ℝ)] with k hk hk0
      have hfk : f k / k < r := EReal.coe_lt_coe_iff.1 hk
      rw [EReal.coe_le_coe_iff]; simp only [rckProduction_apply]
      have hdiv : (f k + (1 - d) * k) / k = f k / k + (1 - d) := by field_simp [hk0.ne']
      linarith
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hev_le).trans_lt
      (by rw [show (1 : EReal) = ((1 : ℝ) : EReal) by rfl, EReal.coe_lt_coe_iff]; linarith)
  · obtain ⟨εStar, hε, hgt⟩ := hf_gt
    refine ⟨εStar, hε, fun k hk ↦ ?_⟩
    have := hgt k hk; simp only [rckProduction_apply]; linarith
  · exact hf_conc.add ⟨convex_Ici (0 : ℝ), fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [smul_eq_mul]; linarith⟩

end RCKTechnologies

/-! ### Feasible Graph Geometry and Interior Smoothness -/

section GraphAndRewardRegularity

private lemma rck_mem_interior_correspondenceGraph_iff {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ici 0)) (p : ℝ × ℝ) :
    p ∈ interior (correspondenceGraph (closure rckStateSet) (rckCorr F)) ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.2 < F p.1 := by
  set T : Set (ℝ × ℝ) := correspondenceGraph (closure rckStateSet) (rckCorr F)
  have hT_iff : ∀ q : ℝ × ℝ, q ∈ T ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ F q.1 := fun q ↦ by
    simp [T, mem_correspondenceGraph_iff, closure_rckStateSet, mem_rckCorr_iff]
  refine ⟨fun hp ↦ ?_, fun ⟨hp1, hp2, hpF⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
    have hdist : ∀ a b : ℝ, |a| ≤ r / 2 → |b| ≤ r / 2 → (p.1 + a, p.2 + b) ∈ T :=
      fun a b ha hb ↦ hball (Metric.mem_ball.2 (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [add_sub_cancel_left, max_lt_iff]
        exact ⟨by linarith, by linarith⟩))
    have h1 := hdist (-r / 2) 0 (by rw [abs_of_nonpos (by linarith)]; linarith)
      (by rw [abs_zero]; exact (half_pos hr).le)
    have h2 := hdist 0 (-r / 2) (by rw [abs_zero]; exact (half_pos hr).le)
      (by rw [abs_of_nonpos (by linarith)]; linarith)
    have h3 := hdist 0 (r / 2) (by rw [abs_zero]; exact (half_pos hr).le)
      (by rw [abs_of_pos (half_pos hr)])
    rw [hT_iff] at h1 h2 h3
    exact ⟨by linarith [show (0 : ℝ) ≤ p.1 + -r / 2 from h1.1],
      by linarith [show (0 : ℝ) ≤ p.2 + -r / 2 from h2.2.1],
      by linarith [show p.2 + r / 2 ≤ F (p.1 + 0) from h3.2.2,
        show F (p.1 + 0) = F p.1 by rw [add_zero]]⟩
  · obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1
      (((hF_cont p.1 hp1.le).continuousAt (Ici_mem_nhds hp1)).eventually
        (Ioi_mem_nhds (by linarith : (F p.1 + p.2) / 2 < F p.1)))
    let δ : ℝ := min δ₁ (min p.1 p.2)
    let ε : ℝ := min (p.2 / 2) ((F p.1 - p.2) / 4)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hp1 hp2)
    have hε : 0 < ε := lt_min (half_pos hp2) (by linarith)
    refine mem_interior.2 ⟨Metric.ball p.1 δ ×ˢ Set.Ioo (p.2 - ε) (p.2 + ε),
      fun q ⟨hq1, hq2⟩ ↦ (hT_iff q).2 ?_, Metric.isOpen_ball.prod isOpen_Ioo,
      ⟨Metric.mem_ball_self hδ, ⟨by linarith, by linarith⟩⟩⟩
    have hq1_abs : |q.1 - p.1| < δ := by simpa [Real.dist_eq] using hq1
    have hδ_p1 : δ ≤ p.1 := (min_le_right _ _).trans (min_le_left _ _)
    have hFq1 : (F p.1 + p.2) / 2 < F q.1 :=
      hball₁ (Metric.mem_ball.2 (by rw [Real.dist_eq]; exact hq1_abs.trans_le (min_le_left _ _)))
    have hε_half : ε ≤ p.2 / 2 := min_le_left _ _
    have hε_gap : ε ≤ (F p.1 - p.2) / 4 := min_le_right _ _
    exact ⟨by linarith [(abs_lt.1 hq1_abs).1], by linarith [hq2.1], by linarith [hq2.2]⟩

/-- Convexity and nonempty interior characterization of `correspondenceGraph (closure W) Γ` in the
concave RCK model (`sagara2.tex`, lines 504–505). -/
theorem rck_correspondenceGraph_convex_and_interior {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_conc : ConcaveOn ℝ (Set.Ici 0) F)
    (hF_pos : ∃ k₀ > (0 : ℝ), 0 < F k₀) :
    Convex ℝ (correspondenceGraph (closure rckStateSet) (rckCorr F)) ∧
      (interior (correspondenceGraph (closure rckStateSet) (rckCorr F))).Nonempty ∧
      ∀ p : ℝ × ℝ,
        p ∈ interior (correspondenceGraph (closure rckStateSet) (rckCorr F)) ↔
          0 < p.1 ∧ 0 < p.2 ∧ p.2 < F p.1 := by
  have hint := rck_mem_interior_correspondenceGraph_iff hF_cont
  refine ⟨fun p hp q hq a b ha hb hab ↦ ?_, ?_, hint⟩
  · simp only [mem_correspondenceGraph_iff, closure_rckStateSet, mem_rckCorr_iff,
      Set.mem_Ici] at hp hq ⊢
    have hF_le := hF_conc.2 hp.1 hq.1 ha hb hab
    simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hF_le ⊢
    exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2.1, hq.2.1],
      by nlinarith [hp.2.2, hq.2.2]⟩
  · obtain ⟨k₀, hk₀, hFk₀⟩ := hF_pos
    exact ⟨(k₀, F k₀ / 2), (hint (k₀, F k₀ / 2)).2 ⟨hk₀, half_pos hFk₀, half_lt_self hFk₀⟩⟩

/-- Finiteness and `C¹` smoothness of `rckReward u F` on the interior of the feasible graph
(`sagara2.tex`, line 505). -/
theorem rck_reward_contDiffOn_interior {u : ℝ → EReal} {F : ℝ → ℝ}
    (hu_fin : ∀ c > 0, u c ≠ ⊥ ∧ u c ≠ ⊤)
    (hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0))
    (hF_cont : ContinuousOn F (Set.Ici 0))
    (hF_c1 : ContDiffOn ℝ 1 F (Set.Ioi 0)) :
    (∀ p ∈ interior (correspondenceGraph (closure rckStateSet) (rckCorr F)),
      rckReward u F p ≠ ⊥ ∧ rckReward u F p ≠ ⊤) ∧
      ContDiffOn ℝ 1 (fun p ↦ (rckReward u F p).toReal)
        (interior (correspondenceGraph (closure rckStateSet) (rckCorr F))) := by
  have hint := rck_mem_interior_correspondenceGraph_iff hF_cont
  refine ⟨fun p hp ↦ hu_fin _ (sub_pos.2 ((hint p).1 hp).2.2), ?_⟩
  exact hu_c1.comp ((hF_c1.comp contDiffOn_fst fun p hp ↦ ((hint p).1 hp).1).sub contDiffOn_snd)
    fun p hp ↦ sub_pos.2 ((hint p).1 hp).2.2

end GraphAndRewardRegularity

/-! ### Smooth and Nonsmooth Concave RCK Envelope Theorems -/

section ConcaveRCKEnvelope

private lemma rck_tendsto_discountedPartialSum {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hu_top : ∀ c ≥ 0, u c ≠ ⊤)
    (hu_mono : MonotoneOn u (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    {x : ℝ} (hx : 0 ≤ x) {π : ℕ → ℝ} (hπ : π ∈ feasiblePaths rckStateSet (rckCorr F) x) :
    ∃ L : EReal, Tendsto (discountedPartialSum δ (rckReward u F) π) atTop (𝓝 L) := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_bound_of_limsup_div_lt_one hF_limsup
  let KStar : ℝ := max K₀ x
  have hKStar_pos : 0 < KStar := lt_of_lt_of_le hK₀_pos (le_max_left K₀ x)
  have hKStar : ∀ z ≥ KStar, F z ≤ z := fun z hz ↦ hK₀ z (le_trans (le_max_left K₀ x) hz)
  have hmem := (mem_feasiblePaths_rck_iff hx).1 hπ
  have hbox : ∀ t, 0 ≤ π t ∧ π t ≤ KStar := fun t ↦ by
    induction t with
    | zero => rw [hmem.1]; exact ⟨hx, le_max_right K₀ x⟩
    | succ t ih =>
      exact ⟨(hmem.2 t).1, (hmem.2 t).2.trans
        ((hF_mono ih.1 (le_trans ih.1 ih.2) ih.2).trans (hKStar KStar le_rfl))⟩
  have hFK_nonneg : 0 ≤ F KStar := by
    rw [← hF_zero]; exact hF_mono Set.self_mem_Ici (Set.mem_Ici.2 hKStar_pos.le) hKStar_pos.le
  let M : ℝ := max ((u (F KStar)).toReal) 0
  refine ⟨discountedUtility δ (rckReward u F) π,
    tendsto_discountedPartialSum_of_le_const (M := M) hδ₀.le hδ₁ fun t ↦ ?_⟩
  have hc_le : F (π t) - π (t + 1) ≤ F KStar := by
    linarith [hF_mono (hbox t).1 (Set.mem_Ici.2 hKStar_pos.le) (hbox t).2, (hmem.2 t).1]
  have hu_le : rckReward u F (π t, π (t + 1)) ≤ u (F KStar) :=
    hu_mono (Set.mem_Ici.2 (sub_nonneg.2 (hmem.2 t).2)) (Set.mem_Ici.2 hFK_nonneg) hc_le
  rcases eq_or_ne (u (F KStar)) ⊥ with hbot | hne_bot
  · rw [hbot] at hu_le; exact hu_le.trans (by simp [M])
  · rw [← EReal.coe_toReal (hu_top _ hFK_nonneg) hne_bot] at hu_le
    exact hu_le.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))

private lemma rckReward_extended_concave {u : ℝ → EReal} {F : ℝ → ℝ}
    (hu_mono : MonotoneOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hF_conc : ConcaveOn ℝ (Set.Ici 0) F) :
    ∀ ⦃p⦄, p ∈ correspondenceGraph (closure rckStateSet) (rckCorr F) →
      ∀ ⦃q⦄, q ∈ correspondenceGraph (closure rckStateSet) (rckCorr F) →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        ((a : ℝ) : EReal) * rckReward u F p + ((b : ℝ) : EReal) * rckReward u F q ≤
          rckReward u F (a • p + b • q) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_correspondenceGraph_iff, closure_rckStateSet, mem_rckCorr_iff,
    Set.mem_Ici] at hp hq
  have hF_le := hF_conc.2 hp.1 hq.1 ha hb hab
  simp only [smul_eq_mul] at hF_le
  have hc1 : 0 ≤ F p.1 - p.2 := sub_nonneg.2 hp.2.2
  have hc2 : 0 ≤ F q.1 - q.2 := sub_nonneg.2 hq.2.2
  have hc_comb : 0 ≤ F (a * p.1 + b * q.1) - (a * p.2 + b * q.2) := by nlinarith
  simp only [rckReward_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  exact (hu_conc _ hc1 _ hc2 a b ha hb hab).trans
    (hu_mono (Set.mem_Ici.2 (add_nonneg (mul_nonneg ha hc1) (mul_nonneg hb hc2)))
      (Set.mem_Ici.2 hc_comb) (by nlinarith))

private lemma rck_toReal_concaveOn_Ici {u : ℝ → EReal}
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_bot : u 0 ≠ ⊥) (hu_mono : MonotoneOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂)) :
    ConcaveOn ℝ (Set.Ici 0) (fun c ↦ (u c).toReal) := by
  have hu_fin : ∀ c ≥ 0, u c ≠ ⊥ ∧ u c ≠ ⊤ := fun c hc ↦
    ⟨ne_bot_of_le_ne_bot hu_bot (hu_mono Set.self_mem_Ici (Set.mem_Ici.2 hc) hc), hu_top c hc⟩
  refine ⟨convex_Ici (0 : ℝ), fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ ?_⟩
  have hcomb : 0 ≤ a * c₁ + b * c₂ := by
    have := mul_nonneg ha (Set.mem_Ici.1 hc₁)
    have := mul_nonneg hb (Set.mem_Ici.1 hc₂); linarith
  have hineq := hu_conc c₁ hc₁ c₂ hc₂ a b ha hb hab
  rw [← EReal.coe_toReal (hu_fin c₁ hc₁).2 (hu_fin c₁ hc₁).1,
    ← EReal.coe_toReal (hu_fin c₂ hc₂).2 (hu_fin c₂ hc₂).1,
    ← EReal.coe_toReal (hu_fin _ hcomb).2 (hu_fin _ hcomb).1,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
  exact hineq

private lemma rck_boundary_notMem_policyCorr_of_smooth_concave {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hu_top : ∀ c ≥ 0, u c ≠ ⊤)
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu_pos : ∀ c > 0, u c ≠ ⊥)
    (hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0))
    (hu_boundary : u 0 = ⊥ ∨
      (u 0 ≠ ⊥ ∧ Tendsto (deriv (fun c ↦ (u c).toReal)) (𝓝[>] 0) atTop))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_conc : ConcaveOn ℝ (Set.Ici 0) F)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    {kBar : ℝ} (hkBar : 0 < kBar) :
    (0 : ℝ) ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar ∧
      F kBar ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar := by
  have hV_fin : ∀ k > (0 : ℝ), valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k ≠ ⊥ ∧
      valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k ≠ ⊤ := fun k hk ↦
    rck_valueFunction_finite_of_gt_on_Ioc hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn hu_pos
      hF_mono hF_zero hF_limsup hF_gt hk
  rcases hu_boundary with hu0 | ⟨hu0_ne, hu_inada⟩
  · exact ⟨rck_zero_notMem_policyCorr_of_bot hδ₀ hu_top hu0 hF_zero hkBar.le
        (hV_fin kBar hkBar).1 (hV_fin kBar hkBar).2,
      rck_prod_notMem_policyCorr_of_bot hδ₀ hu_top hu0 hkBar.le
        (hV_fin kBar hkBar).1 (hV_fin kBar hkBar).2⟩
  · have hu_conc_real := rck_toReal_concaveOn_Ici hu_top hu0_ne hu_strictMono.monotoneOn hu_conc
    have hu_diff : ∀ c > 0, DifferentiableAt ℝ (fun c ↦ (u c).toReal) c := fun c hc ↦
      (hu_c1.contDiffAt (Ioi_mem_nhds hc)).differentiableAt (by simp)
    have hV_conc := rck_valueFunction_concaveOn hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn hu_conc
      hF_mono hF_zero hF_conc hF_limsup fun k hk ↦ (hV_fin k hk).1
    exact ⟨rck_zero_notMem_policyCorr_of_inada hδ₀ hδ₁ hu_top hu0_ne hu_strictMono.monotoneOn
        hu_conc_real hu_diff hu_inada hF_cont hF_mono hF_zero hF_gt hkBar,
      rck_prod_notMem_policyCorr_of_inada hδ₀ hu_top hu0_ne hu_strictMono.monotoneOn
        hu_conc_real hu_diff hu_inada hF_mono hF_gt hV_fin hV_conc hkBar⟩

private lemma rck_barrier_and_uhc_of_interior_policy {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hu_top : ∀ c ≥ 0, u c ≠ ⊤)
    (hu_cont : ContinuousOn u (Set.Ici 0)) (hu_mono : MonotoneOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu_pos : ∀ c > 0, u c ≠ ⊥)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_conc : ConcaveOn ℝ (Set.Ici 0) F)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    {kBar : ℝ} (hkBar : 0 < kBar)
    (h0_notMem : (0 : ℝ) ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar)
    (hF_notMem : F kBar ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) :
    (∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
      rckBarrier F (kBar, k') < 0) ∧
      (∃ W' ⊆ rckStateSet, IsOpen W' ∧ kBar ∈ W' ∧
        ∀ x ∈ W', ∀ x' ∈ W',
          (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) x).Nonempty ∧
            policyCorr rckStateSet (rckCorr F) δ (rckReward u F) x ⊆ rckCorr F x') ∧
      (∀ y ∈ closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar),
        (∀ᶠ p in 𝓝 (kBar, y), rckReward u F p ≠ ⊥ ∧ rckReward u F p ≠ ⊤) ∧
          IsLocallyLipschitzAt (fun p ↦ (rckReward u F p).toReal) (kBar, y)) ∧
      closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) ⊆ rckStateSet ∧
      UpperHemicontinuousAt (policyCorr rckStateSet (rckCorr F) δ (rckReward u F)) kBar := by
  have hF_nonneg : ∀ k ≥ 0, 0 ≤ F k :=
    fun k hk ↦ hF_zero ▸ hF_mono Set.self_mem_Ici hk hk
  have hF_pos : ∃ k₀ > (0 : ℝ), 0 < F k₀ := by
    obtain ⟨εStar, hε, hgt⟩ := hF_gt; exact ⟨εStar, hε, hε.trans (hgt εStar ⟨hε, le_rfl⟩)⟩
  obtain ⟨hT_conv, _, hint⟩ := rck_correspondenceGraph_convex_and_interior hF_cont hF_conc hF_pos
  have hw_ne_top : ∀ p ∈ correspondenceGraph (closure rckStateSet) (rckCorr F),
      rckReward u F p ≠ ⊤ := fun p hp ↦ hu_top _ (sub_nonneg.2 (mem_rckCorr_iff.1 hp.2).2)
  have hV_cont : ContinuousOn (valueFunction rckStateSet (rckCorr F) δ (rckReward u F))
      (closure rckStateSet) :=
    closure_rckStateSet ▸ rck_valueFunction_continuousOn hδ₀ hδ₁ hu_top hu_cont hu_mono
      hF_cont hF_mono hF_zero hF_limsup
  have hw_cont : ContinuousOn (rckReward u F)
      (correspondenceGraph (closure rckStateSet) (rckCorr F)) := by
    rw [closure_rckStateSet]
    exact hu_cont.comp ((hF_cont.comp continuous_fst.continuousOn
      fun _ (hp : _ ∈ correspondenceGraph (Set.Ici 0) (rckCorr F)) ↦ hp.1).sub
        continuous_snd.continuousOn)
      fun _ (hp : _ ∈ correspondenceGraph (Set.Ici 0) (rckCorr F)) ↦
        Set.mem_Ici.2 (sub_nonneg.2 hp.2.2)
  have hG_props := rck_policyCorr_nonempty_compact_uhc hδ₀ hδ₁ hu_top hu_cont hu_mono
    hF_cont hF_mono hF_zero hF_limsup
  have hΓ_uhc : UpperHemicontinuousAt (rckCorr F) kBar := fun U hU ↦ by
    filter_upwards [eventually_nhdsWithin_iff.1
      (rckCorr_upperHemicontinuousOn hF_cont hF_nonneg kBar hkBar.le U hU),
      Ici_mem_nhds hkBar] with _ h1 h2 using h1 h2
  have hG_uhc : UpperHemicontinuousAt (policyCorr rckStateSet (rckCorr F) δ (rckReward u F)) kBar :=
    fun U hU ↦ by
      filter_upwards [eventually_nhdsWithin_iff.1 (hG_props.2.2 kBar hkBar.le U hU),
        Ici_mem_nhds hkBar] with _ h1 h2 using h1 h2
  obtain ⟨W', hW'_sub, hW'_open, hkBar_W', hW'_inter⟩ :=
    neighborhood_policy_subset_of_continuous_barrier
      (X := ℝ) (W := rckStateSet) (Γ := rckCorr F) (δ := δ) (w := rckReward u F)
      (V := valueFunction rckStateSet (rckCorr F) δ (rckReward u F)) (H := rckBarrier F)
      isOpen_Ioi hkBar (fun z _ _ hy ↦ by rw [closure_rckStateSet]; exact hy.1)
      (fun x hx ↦ ⟨0, le_rfl, hF_nonneg x (le_of_lt hx)⟩) (fun _ _ ↦ isCompact_Icc)
      hΓ_uhc hδ₀ hw_ne_top hw_cont
      (fun z hz ↦ (rck_valueFunction_lt_top hδ₀ hδ₁ hu_top hu_mono hF_mono hF_zero
        hF_limsup (by rwa [closure_rckStateSet] at hz)).ne)
      hV_cont
      (fun x hx ↦ valueFunction_eq_bellmanRHS hδ₀ (subset_closure hx)
        fun y hy ↦ hw_ne_top (x, y) ⟨subset_closure hx, hy⟩)
      ((rckBarrier_continuousOn hF_cont).mono
        fun _ (hp : _ ∈ closure rckStateSet ×ˢ closure rckStateSet) ↦ by
          rw [closure_rckStateSet] at hp; exact ⟨hp.1, Set.mem_univ _⟩)
      (fun x hx _ _ hH ↦ rckBarrier_nonpos_imp_mem
        (hF_nonneg x (by rwa [closure_rckStateSet] at hx)) hH)
      (rck_interior_barrier_lt_zero h0_notMem hF_notMem)
  have hG_cl_eq : closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) =
      policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar :=
    (hG_props.2.1 kBar hkBar.le).isClosed.closure_eq
  have hy_int : ∀ y ∈ closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar),
      (kBar, y) ∈ interior (correspondenceGraph (closure rckStateSet) (rckCorr F)) := by
    intro y hy; rw [hG_cl_eq] at hy
    have hsub := policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar hy
    exact (hint (kBar, y)).2 ⟨hkBar, lt_of_le_of_ne hsub.1 fun h ↦ h0_notMem (h ▸ hy),
      lt_of_le_of_ne hsub.2 fun h ↦ hF_notMem (h ▸ hy)⟩
  set intT := interior (correspondenceGraph (closure rckStateSet) (rckCorr F))
  have hw_conc_int : ConcaveOn ℝ intT (fun p ↦ (rckReward u F p).toReal) := by
    refine ⟨hT_conv.interior, fun p hp q hq a b ha hb hab ↦ ?_⟩
    have hp_pos := sub_pos.2 ((hint p).1 hp).2.2
    have hq_pos := sub_pos.2 ((hint q).1 hq).2.2
    have hpq_pos := sub_pos.2 ((hint (a • p + b • q)).1 (hT_conv.interior hp hq ha hb hab)).2.2
    have hineq := rckReward_extended_concave hu_mono hu_conc hF_conc
      (interior_subset hp) (interior_subset hq) ha hb hab
    simp only [rckReward_apply] at hineq
    rw [← EReal.coe_toReal (hu_top _ hp_pos.le) (hu_pos _ hp_pos),
      ← EReal.coe_toReal (hu_top _ hq_pos.le) (hu_pos _ hq_pos),
      ← EReal.coe_toReal (hu_top _ hpq_pos.le) (hu_pos _ hpq_pos)] at hineq
    norm_cast at hineq
  have hw_lip := locallyLipschitzOn_of_convexOn_or_concaveOn_finiteDimensional
    isOpen_interior (.inr hw_conc_int)
  refine ⟨rck_interior_barrier_lt_zero h0_notMem hF_notMem,
    ⟨W', hW'_sub, hW'_open, hkBar_W', hW'_inter⟩, fun y hy ↦ ⟨?_,
      isLocallyLipschitzAt_of_locallyLipschitzOn isOpen_interior hw_lip (hy_int y hy)⟩,
    fun y hy ↦ ((hint (kBar, y)).1 (hy_int y hy)).2.1, hG_uhc⟩
  filter_upwards [isOpen_interior.mem_nhds (hy_int y hy)] with p hp
  have hp_pos := sub_pos.2 ((hint p).1 hp).2.2
  exact ⟨hu_pos _ hp_pos, hu_top _ hp_pos.le⟩

/-- Smooth concave RCK models satisfy all hypotheses of the Benveniste–Scheinkman envelope
theorem (`sagara2.tex`, lines 503–515), yielding `C¹` differentiability of `V̄` on `(0, ∞)` and
the envelope derivative formula at every optimal policy choice. -/
theorem rck_smooth_concave_satisfies_benveniste_scheinkman {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0))
    (hu_boundary : u 0 = ⊥ ∨
      (u 0 ≠ ⊥ ∧ Tendsto (deriv (fun c ↦ (u c).toReal)) (𝓝[>] 0) atTop))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_conc : ConcaveOn ℝ (Set.Ici 0) F)
    (hF_c1 : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k) :
    ContDiffOn ℝ 1 (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) rckStateSet ∧
      ∀ kBar ∈ rckStateSet, ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        HasFDerivAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F))
          (fderiv ℝ (fun k ↦ (rckReward u F (k, k')).toReal) kBar) kBar := by
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  have hF_pos : ∃ k₀ > (0 : ℝ), 0 < F k₀ := by
    obtain ⟨εStar, hε, hgt⟩ := hF_gt; exact ⟨εStar, hε, hε.trans (hgt εStar ⟨hε, le_rfl⟩)⟩
  obtain ⟨hT_conv, _, hint⟩ := rck_correspondenceGraph_convex_and_interior hF_cont hF_conc hF_pos
  obtain ⟨hw_int_fin, hw_int_c1⟩ := rck_reward_contDiffOn_interior
    (fun c hc ↦ ⟨hu_pos c hc, hu_top c hc.le⟩) hu_c1 hF_cont hF_c1
  have hG_ne := (rck_policyCorr_nonempty_compact_uhc hδ₀ hδ₁ hu_top hu_cont hu_strictMono.monotoneOn
    hF_cont hF_mono hF_zero hF_limsup).1
  have hpol_int : ∀ kBar ∈ rckStateSet,
      ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
      (kBar, k') ∈ interior (correspondenceGraph (closure rckStateSet) (rckCorr F)) := by
    intro kBar hkBar k' hk'
    obtain ⟨h0_not, hF_not⟩ := rck_boundary_notMem_policyCorr_of_smooth_concave hδ₀ hδ₁ hu_top
      hu_strictMono hu_conc hu_pos hu_c1 hu_boundary hF_cont hF_mono hF_zero hF_conc
      hF_limsup hF_gt hkBar
    have hsub := policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar hk'
    exact (hint (kBar, k')).2 ⟨hkBar, lt_of_le_of_ne hsub.1 fun h ↦ h0_not (h ▸ hk'),
      lt_of_le_of_ne hsub.2 fun h ↦ hF_not (h ▸ hk')⟩
  obtain ⟨hVc1, hderiv⟩ := benveniste_scheinkman_envelope isOpen_Ioi hδ₀
    (fun _ hp ↦ hu_top _ (sub_nonneg.2 (mem_rckCorr_iff.1 hp.2).2))
    (fun _ hx ↦ rck_valueFunction_finite_of_gt_on_Ioc hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn
      hu_pos hF_mono hF_zero hF_limsup hF_gt hx)
    hT_conv (rckReward_extended_concave hu_strictMono.monotoneOn hu_conc hF_conc)
    hw_int_fin hw_int_c1
    (fun kBar hkBar ↦ let ⟨y, hy⟩ := hG_ne kBar hkBar.le; ⟨y, hy, hpol_int kBar hkBar y hy⟩)
    (fun x hx _ hπ ↦ rck_tendsto_discountedPartialSum hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn
      hF_mono hF_zero hF_limsup hx.le hπ)
  exact ⟨hVc1, fun kBar hkBar k' hk' ↦ hderiv kBar hkBar k' hk' (hpol_int kBar hkBar k' hk')⟩

/-- Explicit scalar Benveniste–Scheinkman envelope derivative identity
`V̄'(kBar) = u'(F(kBar) - k') * F'(kBar)` in the smooth concave RCK model. -/
theorem rck_smooth_concave_value_deriv_eq {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0))
    (hu_boundary : u 0 = ⊥ ∨
      (u 0 ≠ ⊥ ∧ Tendsto (deriv (fun c ↦ (u c).toReal)) (𝓝[>] 0) atTop))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_conc : ConcaveOn ℝ (Set.Ici 0) F)
    (hF_c1 : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k) :
    ∀ kBar ∈ rckStateSet, ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
      deriv (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar =
        deriv (fun c ↦ (u c).toReal) (F kBar - k') * deriv F kBar := by
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  have hbs := (rck_smooth_concave_satisfies_benveniste_scheinkman hδ₀ hδ₁ hu_top hu_cont
    hu_strictMono hu_conc hu_c1 hu_boundary hF_cont hF_mono hF_zero hF_conc hF_c1
    hF_limsup hF_gt).2
  intro kBar hkBar k' hk'
  obtain ⟨_, hF_not⟩ := rck_boundary_notMem_policyCorr_of_smooth_concave hδ₀ hδ₁ hu_top
    hu_strictMono hu_conc hu_pos hu_c1 hu_boundary hF_cont hF_mono hF_zero hF_conc
    hF_limsup hF_gt hkBar
  have hc_pos : 0 < F kBar - k' := sub_pos.2 (lt_of_le_of_ne
    (policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar hk').2
    fun h ↦ hF_not (h ▸ hk'))
  have hdF : HasDerivAt F (deriv F kBar) kBar :=
    ((hF_c1.contDiffAt (Ioi_mem_nhds hkBar)).differentiableAt (by simp)).hasDerivAt
  have hdu : HasDerivAt (fun c ↦ (u c).toReal) (deriv (fun c ↦ (u c).toReal) (F kBar - k'))
      (F kBar - k') :=
    ((hu_c1.contDiffAt (Ioi_mem_nhds hc_pos)).differentiableAt (by simp)).hasDerivAt
  have hcomp : HasDerivAt (fun k ↦ (rckReward u F (k, k')).toReal)
      (deriv (fun c ↦ (u c).toReal) (F kBar - k') * deriv F kBar) kBar := by
    simp only [rckReward_apply]; exact hdu.comp kBar (hdF.sub_const k')
  have hfd := hbs kBar hkBar k' hk'
  rw [hcomp.hasFDerivAt.fderiv] at hfd
  simpa using hfd.hasDerivAt.deriv

/-- Smooth concave RCK models also satisfy all hypotheses of the general Clarke envelope theorem
(`sagara2.tex`, line 517) via the barrier `rckBarrier F` and continuous Gâteaux regularity. -/
theorem rck_smooth_concave_satisfies_clarke_envelope {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0))
    (hu_boundary : u 0 = ⊥ ∨
      (u 0 ≠ ⊥ ∧ Tendsto (deriv (fun c ↦ (u c).toReal)) (𝓝[>] 0) atTop))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_conc : ConcaveOn ℝ (Set.Ici 0) F)
    (hF_c1 : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    {kBar : ℝ} (hkBar : 0 < kBar) :
    IsLocallyLipschitzAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ∧
      (∀ v : ℝ,
        ∃ yBar ∈ closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar),
          clarkeDirDeriv (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar v ≤
            partialClarkeDirDerivX (fun p ↦ (rckReward u F p).toReal) kBar yBar v) ∧
      clarkeSubdiff (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ⊆
        weakStarClosure
          (convexHull ℝ
            (⋃ yBar ∈ closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar),
              partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar yBar)) := by
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  obtain ⟨_, hw_c1⟩ := rck_reward_contDiffOn_interior
    (fun c hc ↦ ⟨hu_pos c hc, hu_top c hc.le⟩) hu_c1 hF_cont hF_c1
  obtain ⟨h0_not, hF_not⟩ := rck_boundary_notMem_policyCorr_of_smooth_concave hδ₀ hδ₁ hu_top
    hu_strictMono hu_conc hu_pos hu_c1 hu_boundary hF_cont hF_mono hF_zero hF_conc
    hF_limsup hF_gt hkBar
  obtain ⟨_, ⟨W', hW'_sub, hW'_open, hkBar_W', hW'_inter⟩, hw_lip, hG_cl_sub, hG_uhc⟩ :=
    rck_barrier_and_uhc_of_interior_policy hδ₀ hδ₁ hu_top hu_cont hu_strictMono.monotoneOn
      hu_conc hu_pos hF_cont hF_mono hF_zero hF_conc hF_limsup hF_gt hkBar h0_not hF_not
  have hint := rck_mem_interior_correspondenceGraph_iff hF_cont
  refine clarke_envelope_weakStarClosure_convexHull hδ₀
    (fun _ hp ↦ hu_top _ (sub_nonneg.2 hp.2.2))
    (fun _ hx ↦ rck_valueFunction_finite_of_gt_on_Ioc hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn
      hu_pos hF_mono hF_zero hF_limsup hF_gt hx)
    hW'_sub hW'_open hkBar_W' isCompact_Icc
    (fun x hx x' hx' ↦ let ⟨⟨y, hy⟩, hsub⟩ := hW'_inter x hx x' hx'; ⟨y, hy, hsub hy⟩)
    hw_lip (fun y hy ↦ ?_) hG_cl_sub hG_uhc
  have hy_sub := policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar
    (((rck_policyCorr_nonempty_compact_uhc hδ₀ hδ₁ hu_top hu_cont hu_strictMono.monotoneOn
      hF_cont hF_mono hF_zero hF_limsup).2.1 kBar hkBar.le).isClosed.closure_eq ▸ hy.1)
  have hy_int : (kBar, y) ∈ interior (correspondenceGraph (closure rckStateSet) (rckCorr F)) :=
    (hint (kBar, y)).2 ⟨hkBar, hy.2, lt_of_le_of_ne hy_sub.2 fun h ↦ hF_not
      (h ▸ (((rck_policyCorr_nonempty_compact_uhc hδ₀ hδ₁ hu_top hu_cont hu_strictMono.monotoneOn
        hF_cont hF_mono hF_zero hF_limsup).2.1 kBar hkBar.le).isClosed.closure_eq ▸ hy.1))⟩
  exact (hasStrongDerivAt_of_hasStrictFDerivAt
    ((hw_c1.contDiffAt (isOpen_interior.mem_nhds hy_int)).hasStrictFDerivAt
      (((hw_c1.contDiffAt (isOpen_interior.mem_nhds hy_int)).differentiableAt
        (by simp)).hasFDerivAt) (by simp))).isClarkeRegularAt

/-- When utility `c ↦ (u c).toReal` is strictly concave on `(0, ∞)` (`sagara2.tex`, line 503),
the optimal policy correspondence `G(kBar)` is a singleton `{yBar}` at every `kBar > 0`, collapsing
the Clarke envelope inclusion to `∂°V̄(kBar) ⊆ ∂°_x w(kBar, yBar)` and yielding both strong and
Hadamard differentiability of `V̄` at `kBar`. -/
theorem rck_smooth_concave_singleton_policy_and_strongDeriv {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu_strictConc : StrictConcaveOn ℝ (Set.Ioi 0) (fun c ↦ (u c).toReal))
    (hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0))
    (hu_boundary : u 0 = ⊥ ∨
      (u 0 ≠ ⊥ ∧ Tendsto (deriv (fun c ↦ (u c).toReal)) (𝓝[>] 0) atTop))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_conc : ConcaveOn ℝ (Set.Ici 0) F)
    (hF_c1 : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    {kBar : ℝ} (hkBar : 0 < kBar) :
    (∃! yBar, yBar ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) ∧
      ∀ yBar ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) = {yBar} ∧
          clarkeSubdiff (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ⊆
            partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar yBar ∧
          HasStrongDerivAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F))
            (fderiv ℝ (fun k ↦ (rckReward u F (k, yBar)).toReal) kBar) kBar ∧
          HasHadamardDerivAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F))
            (fderiv ℝ (fun k ↦ (rckReward u F (k, yBar)).toReal) kBar) kBar := by
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  have hw_ne_top : ∀ p ∈ correspondenceGraph (closure rckStateSet) (rckCorr F),
      rckReward u F p ≠ ⊤ := fun _ hp ↦ hu_top _ (sub_nonneg.2 hp.2.2)
  have hV_fin : ∀ x ∈ rckStateSet, valueFunction rckStateSet (rckCorr F) δ (rckReward u F) x ≠ ⊥ ∧
      valueFunction rckStateSet (rckCorr F) δ (rckReward u F) x ≠ ⊤ := fun _ hx ↦
    rck_valueFunction_finite_of_gt_on_Ioc hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn hu_pos
      hF_mono hF_zero hF_limsup hF_gt hx
  have hV_conc := rck_valueFunction_concaveOn hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn hu_conc
    hF_mono hF_zero hF_conc hF_limsup fun k hk ↦ (hV_fin k hk).1
  obtain ⟨h0_not, hF_not⟩ := rck_boundary_notMem_policyCorr_of_smooth_concave hδ₀ hδ₁ hu_top
    hu_strictMono hu_conc hu_pos hu_c1 hu_boundary hF_cont hF_mono hF_zero hF_conc
    hF_limsup hF_gt hkBar
  have hG_uniq : ∀ y₁ ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
      ∀ y₂ ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar, y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂; by_contra hne
    have hs₁ := policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar hy₁
    have hs₂ := policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar hy₂
    have hy₁_pos : 0 < y₁ := lt_of_le_of_ne hs₁.1 fun h ↦ h0_not (h ▸ hy₁)
    have hy₂_pos : 0 < y₂ := lt_of_le_of_ne hs₂.1 fun h ↦ h0_not (h ▸ hy₂)
    have hc₁ : 0 < F kBar - y₁ := sub_pos.2 (lt_of_le_of_ne hs₁.2 fun h ↦ hF_not (h ▸ hy₁))
    have hc₂ : 0 < F kBar - y₂ := sub_pos.2 (lt_of_le_of_ne hs₂.2 fun h ↦ hF_not (h ▸ hy₂))
    let yMid : ℝ := (1 / 2) * y₁ + (1 / 2) * y₂
    have hcMid : 0 < F kBar - yMid := by dsimp only [yMid]; nlinarith
    have hyMid_pos : 0 < yMid := by dsimp only [yMid]; nlinarith
    have hkBar_cl : kBar ∈ closure rckStateSet := by rw [closure_rckStateSet]; exact hkBar.le
    have hw_kBar : ∀ z ∈ rckCorr F kBar, rckReward u F (kBar, z) ≠ ⊤ :=
      fun z hz ↦ hw_ne_top (kBar, z) ⟨hkBar_cl, hz⟩
    have heq₁ := valueFunctionReal_eq_add_of_mem_policyCorr hδ₀ hkBar_cl hw_kBar
      (hV_fin kBar hkBar).1 (hV_fin kBar hkBar).2 hy₁
    have heq₂ := valueFunctionReal_eq_add_of_mem_policyCorr hδ₀ hkBar_cl hw_kBar
      (hV_fin kBar hkBar).1 (hV_fin kBar hkBar).2 hy₂
    have hstrict := hu_strictConc.2 hc₁ hc₂ (fun h ↦ hne (by linarith))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hVc := hV_conc.2 hy₁_pos hy₂_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul, rckReward_apply] at heq₁ heq₂ hstrict hVc
    have hge := valueFunctionReal_ge_add_of_mem (W := rckStateSet) (Γ := rckCorr F)
      (δ := δ) (w := rckReward u F) (x' := kBar) (y :=
        yMid) hδ₀ hkBar_cl ⟨hyMid_pos.le, by linarith⟩
      (hu_pos _ hcMid) (hu_top _ hcMid.le) (hV_fin yMid hyMid_pos).1 (hV_fin yMid hyMid_pos).2
      (hV_fin kBar hkBar).1 (hV_fin kBar hkBar).2
    simp only [rckReward_apply] at hge
    have hid : (1 / 2) * (F kBar - y₁) + (1 / 2) * (F kBar - y₂) = F kBar - yMid := by
      dsimp only [yMid]; ring
    rw [hid] at hstrict; nlinarith
  obtain ⟨y₀, hy₀⟩ := (rck_policyCorr_nonempty_compact_uhc hδ₀ hδ₁ hu_top hu_cont
    hu_strictMono.monotoneOn hF_cont hF_mono hF_zero hF_limsup).1 kBar hkBar.le
  refine ⟨⟨y₀, hy₀, fun y hy ↦ hG_uniq y hy y₀ hy₀⟩, fun yBar hyBar ↦ ?_⟩
  have hG_eq : policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar = {yBar} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hyBar, fun y hy ↦ hG_uniq y hy yBar hyBar⟩
  have hG_sing : closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) = {yBar} := by
    rw [hG_eq, closure_singleton]
  obtain ⟨_, hw_c1⟩ := rck_reward_contDiffOn_interior
    (fun c hc ↦ ⟨hu_pos c hc, hu_top c hc.le⟩) hu_c1 hF_cont hF_c1
  obtain ⟨_, ⟨W', hW'_sub, hW'_open, hkBar_W', hW'_inter⟩, hw_lip, hG_cl_sub, hG_uhc⟩ :=
    rck_barrier_and_uhc_of_interior_policy hδ₀ hδ₁ hu_top hu_cont hu_strictMono.monotoneOn
      hu_conc hu_pos hF_cont hF_mono hF_zero hF_conc hF_limsup hF_gt hkBar h0_not hF_not
  have hW'_inter' : ∀ x ∈ W', ∀ x' ∈ W',
      (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) x ∩ rckCorr F x').Nonempty :=
    fun x hx x' hx' ↦ let ⟨⟨y, hy⟩, hsub⟩ := hW'_inter x hx x' hx'; ⟨y, hy, hsub hy⟩
  have hint := rck_mem_interior_correspondenceGraph_iff hF_cont
  have hreg : ∀ y ∈ closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) ∩
      rckStateSet, IsClarkeRegularAt (fun p ↦ (rckReward u F p).toReal) (kBar, y) := by
    intro y hy
    have hy1 := hy.1; rw [hG_sing, mem_singleton_iff] at hy1
    have hy_pol : y ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar := hy1.symm ▸ hyBar
    have hy_sub := policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar hy_pol
    have hy_int : (kBar, y) ∈ interior (correspondenceGraph (closure rckStateSet) (rckCorr F)) :=
      (hint (kBar, y)).2 ⟨hkBar, hy.2, lt_of_le_of_ne hy_sub.2 fun h ↦ hF_not (h ▸ hy_pol)⟩
    have hc1 := hw_c1.contDiffAt (isOpen_interior.mem_nhds hy_int)
    exact (hasStrongDerivAt_of_hasStrictFDerivAt (hc1.hasStrictFDerivAt
      (hc1.differentiableAt (by simp)).hasFDerivAt (by simp))).isClarkeRegularAt
  have hyBar_int : (kBar, yBar) ∈
      interior (correspondenceGraph (closure rckStateSet) (rckCorr F)) := by
    have hy_sub := policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar hyBar
    exact (hint (kBar, yBar)).2 ⟨hkBar, lt_of_le_of_ne hy_sub.1 fun h ↦ h0_not (h ▸ hyBar),
      lt_of_le_of_ne hy_sub.2 fun h ↦ hF_not (h ▸ hyBar)⟩
  have hslice_c1 : ContDiffAt ℝ 1 (fun k ↦ (rckReward u F (k, yBar)).toReal) kBar :=
    (hw_c1.contDiffAt (isOpen_interior.mem_nhds hyBar_int)).comp kBar
      (contDiffAt_id.prodMk contDiffAt_const)
  have hstr : HasStrongDerivAt (fun k ↦ (rckReward u F (k, yBar)).toReal)
      (fderiv ℝ (fun k ↦ (rckReward u F (k, yBar)).toReal) kBar) kBar :=
    hasStrongDerivAt_of_hasStrictFDerivAt
      (hslice_c1.hasStrictFDerivAt (hslice_c1.differentiableAt (by simp)).hasFDerivAt (by simp))
  obtain ⟨_, hsub⟩ := clarke_envelope_of_singleton_closure_policyCorr hδ₀ hw_ne_top hV_fin
    hW'_sub hW'_open hkBar_W' isCompact_Icc hW'_inter' hw_lip hreg
    (subset_closure.trans hG_cl_sub) hG_uhc hG_sing
  obtain ⟨hV_str, hV_had⟩ := strongDeriv_and_hadamardDeriv_of_singleton_policyCorr hδ₀ hw_ne_top
    hV_fin hW'_sub hW'_open hkBar_W' isCompact_Icc hW'_inter' hw_lip hreg
    (subset_closure.trans hG_cl_sub) hG_uhc hG_sing hstr
  exact ⟨hG_sing, hsub, hV_str, hV_had⟩

/-- Direct neoclassical production-function formulation (`sagara2.tex`, lines 503–517): given
`f` and depreciation `d ∈ (0, 1]`, `F = rckProduction f d` satisfies Proposition 8, the
Benveniste–Scheinkman envelope theorem (`C¹` value function and scalar derivative formula),
and the single-policy Clarke envelope theorem with strong and Hadamard differentiability. -/
theorem rck_smooth_concave_of_f_satisfies_benveniste_scheinkman_and_clarke
    {δ d : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hd₀ : 0 < d) (hd₁ : d ≤ 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu_strictConc : StrictConcaveOn ℝ (Set.Ioi 0) (fun c ↦ (u c).toReal))
    (hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0))
    (hu_boundary : u 0 = ⊥ ∨
      (u 0 ≠ ⊥ ∧ Tendsto (deriv (fun c ↦ (u c).toReal)) (𝓝[>] 0) atTop))
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_zero : f 0 = 0) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_limsup : Filter.limsup (fun k : ℝ ↦ ((f k / k : ℝ) : EReal)) atTop < (d : EReal))
    (hf_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, d * k < f k) :
    let F := rckProduction f d
    ContDiffOn ℝ 1 (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) rckStateSet ∧
      (∀ kBar ∈ rckStateSet, ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        HasFDerivAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F))
          (fderiv ℝ (fun k ↦ (rckReward u F (k, k')).toReal) kBar) kBar ∧
        deriv (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar =
          deriv (fun c ↦ (u c).toReal) (F kBar - k') * deriv F kBar) ∧
      ∀ kBar > (0 : ℝ),
        (∃! yBar, yBar ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) ∧
          ∀ yBar ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
            closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) = {yBar} ∧
              clarkeSubdiff (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ⊆
                partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar yBar ∧
              HasStrongDerivAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F))
                (fderiv ℝ (fun k ↦ (rckReward u F (k, yBar)).toReal) kBar) kBar ∧
              HasHadamardDerivAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F))
                (fderiv ℝ (fun k ↦ (rckReward u F (k, yBar)).toReal) kBar) kBar := by
  intro F
  obtain ⟨hF_cont, hF_mono, hF_zero, hF_limsup, hF_gt, hF_conc⟩ :=
    rckProduction_prop7_hypotheses_of_f hd₀ hd₁ hf_cont hf_mono hf_zero hf_limsup hf_gt hf_conc
  have hF_c1 : ContDiffOn ℝ 1 F (Set.Ioi 0) := hf_c1.add (contDiffOn_const.mul contDiffOn_id)
  obtain ⟨hVc1, hfd⟩ := rck_smooth_concave_satisfies_benveniste_scheinkman hδ₀ hδ₁ hu_top hu_cont
    hu_strictMono hu_conc hu_c1 hu_boundary hF_cont hF_mono hF_zero hF_conc hF_c1 hF_limsup hF_gt
  have hderiv := rck_smooth_concave_value_deriv_eq hδ₀ hδ₁ hu_top hu_cont hu_strictMono hu_conc
    hu_c1 hu_boundary hF_cont hF_mono hF_zero hF_conc hF_c1 hF_limsup hF_gt
  exact ⟨hVc1, fun kBar hkBar k' hk' ↦ ⟨hfd kBar hkBar k' hk', hderiv kBar hkBar k' hk'⟩,
    fun _ hkBar ↦ rck_smooth_concave_singleton_policy_and_strongDeriv hδ₀ hδ₁ hu_top hu_cont
      hu_strictMono hu_conc hu_strictConc hu_c1 hu_boundary hF_cont hF_mono hF_zero
      hF_conc hF_c1 hF_limsup hF_gt hkBar⟩

/-- When `u 0 > -∞` and `u` is concave on `[0, ∞)` satisfying the nonsmooth Inada condition
`u'_+(c) → +∞` as `c → 0⁺` (`sagara2.tex`, line 519), zero capital is never optimal:
`0 ∉ G(k̄)` for every `k̄ > 0`. -/
theorem rck_zero_notMem_policyCorr_of_nonsmooth_inada {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_bot : u 0 ≠ ⊥) (hu_mono : MonotoneOn u (Set.Ici 0))
    (hu_conc : ConcaveOn ℝ (Set.Ici 0) (fun c ↦ (u c).toReal))
    (hu_inada : Tendsto (fun c : ℝ ↦ derivWithin (fun x ↦ (u x).toReal) (Set.Ioi c) c)
      (𝓝[>] 0) atTop)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0)) (hF_zero : F 0 = 0)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k) {kBar : ℝ} (hkBar : 0 < kBar) :
    (0 : ℝ) ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar := by
  let uReal : ℝ → ℝ := fun c ↦ (u c).toReal
  have hu_fin : ∀ c ≥ 0, u c ≠ ⊥ ∧ u c ≠ ⊤ := fun c hc ↦
    ⟨ne_bot_of_le_ne_bot hu_bot (hu_mono Set.self_mem_Ici (Set.mem_Ici.2 hc) hc), hu_top c hc⟩
  obtain ⟨εStar, hεStar, hgt⟩ := hF_gt
  have hFkBar_pos : 0 < F kBar :=
    ((lt_min hεStar hkBar).trans (hgt _ ⟨lt_min hεStar hkBar, min_le_left _ _⟩)).trans_le
      (hF_mono (lt_min hεStar hkBar).le hkBar.le (min_le_right _ _))
  have hF_nhdsGT : Tendsto F (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨(by
      simpa [hF_zero] using (hF_cont 0 Set.self_mem_Ici).tendsto :
      Tendsto F (𝓝[≥] 0) (𝓝 0)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self),
    Filter.mem_of_superset (Ioo_mem_nhdsGT hεStar)
      fun ε ⟨hε₀, hε₁⟩ ↦ hε₀.trans (hgt ε ⟨hε₀, hε₁.le⟩)⟩
  let M : ℝ := derivWithin uReal (Set.Ioi (F kBar / 2)) (F kBar / 2) / δ
  obtain ⟨ε, hε_gt, hε_pos, hε_lt⟩ := (((hu_inada.comp hF_nhdsGT).eventually
    (eventually_gt_atTop (max M 0))).and
    (Ioo_mem_nhdsGT (lt_min hεStar (half_pos hFkBar_pos)))).exists
  have hFε_gt : ε < F ε := hgt ε ⟨hε_pos, (hε_lt.trans_le (min_le_left _ _)).le⟩
  have hFε_pos : 0 < F ε := hε_pos.trans hFε_gt
  have hc_pos : 0 < F kBar - ε := by linarith [hε_lt.trans_le (min_le_right _ _)]
  have hderiv_gt : derivWithin uReal (Set.Ioi (F kBar / 2)) (F kBar / 2) <
      δ * derivWithin uReal (Set.Ioi (F ε)) (F ε) := by
    have hM : M < derivWithin uReal (Set.Ioi (F ε)) (F ε) := lt_of_le_of_lt (le_max_left M 0) hε_gt
    dsimp only [M] at hM; rwa [div_lt_iff₀ hδ₀, mul_comm] at hM
  have hderiv_anti : derivWithin uReal (Set.Ioi (F kBar - ε)) (F kBar - ε) ≤
      derivWithin uReal (Set.Ioi (F kBar / 2)) (F kBar / 2) := by
    simpa [derivWithin.neg] using hu_conc.neg.monotoneOn_rightDeriv
      (by rw [interior_Ici]; exact half_pos hFkBar_pos) (by rw [interior_Ici]; exact hc_pos)
      (by linarith [hε_lt.trans_le (min_le_right _ _)])
  have hleft : uReal (F kBar) - uReal (F kBar - ε) ≤
      derivWithin uReal (Set.Ioi (F kBar - ε)) (F kBar - ε) * ε := by
    have hdiff_r : DifferentiableWithinAt ℝ uReal (Set.Ioi (F kBar - ε)) (F kBar - ε) := by
      simpa using (hu_conc.neg.differentiableWithinAt_Ioi_of_mem_interior
        (by rw [interior_Ici]; exact hc_pos)).neg
    have hs := hu_conc.slope_le_rightDeriv (Set.mem_Ici.2 hc_pos.le)
      (Set.mem_Ici.2 hFkBar_pos.le) (by linarith) hdiff_r
    rwa [slope_def_field, show F kBar - (F kBar - ε) = ε by ring, div_le_iff₀ hε_pos] at hs
  have hright : derivWithin uReal (Set.Ioi (F ε)) (F ε) * F ε ≤ uReal (F ε) - uReal 0 := by
    have hdiff_l : DifferentiableWithinAt ℝ uReal (Set.Iio (F ε)) (F ε) := by
      simpa using (hu_conc.neg.differentiableWithinAt_Iio_of_mem_interior
        (by rw [interior_Ici]; exact hFε_pos)).neg
    have hs := hu_conc.leftDeriv_le_slope Set.self_mem_Ici
      (Set.mem_Ici.2 hFε_pos.le) hFε_pos hdiff_l
    have hlr : derivWithin uReal (Set.Ioi (F ε)) (F ε) ≤
      derivWithin uReal (Set.Iio (F ε)) (F ε) := by
      simpa [derivWithin.neg] using hu_conc.neg.leftDeriv_le_rightDeriv_of_mem_interior
        (by rw [interior_Ici]; exact hFε_pos)
    have hle := hlr.trans hs; rwa [slope_def_field, sub_zero, le_div_iff₀ hFε_pos] at hle
  have hstrict : uReal (F kBar) - uReal (F kBar - ε) < δ * (uReal (F ε) - uReal 0) := by
    have h1 := mul_le_mul_of_nonneg_right hderiv_anti hε_pos.le
    have h2 := mul_lt_mul_of_pos_right hderiv_gt hε_pos
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hFε_gt.le (lt_of_le_of_lt (le_max_right M 0) hε_gt).le) hδ₀.le
    have h4 := mul_le_mul_of_nonneg_left hright hδ₀.le
    dsimp only [Function.comp_def] at h3; dsimp only [uReal] at h1 h2 h4; linarith
  let V := valueFunction rckStateSet (rckCorr F) δ (rckReward u F)
  have hV0 : V 0 = ((uReal 0 / (1 - δ) : ℝ) : EReal) := by
    let z0 : ℕ → ℝ := fun _ ↦ 0
    have huniq : ∀ π ∈ feasiblePaths rckStateSet (rckCorr F) 0, π = z0 := fun π hπ ↦ by
      ext t; induction t with | zero => exact hπ.1 | succ t ih =>
        have hstep := ((mem_feasiblePaths_rck_iff le_rfl).1 hπ).2 t
        have hzt : π t = 0 := ih; rw [hzt, hF_zero] at hstep; exact le_antisymm hstep.2 hstep.1
    have hc : ∀ _ : ℕ, rckReward u F (0, 0) = ((uReal 0 : ℝ) : EReal) := fun _ ↦ by
      simp [rckReward_apply, hF_zero, uReal, EReal.coe_toReal (hu_top 0 le_rfl) hu_bot]
    have hz0_U : discountedUtility δ (rckReward u F) z0 = ((uReal 0 / (1 - δ) : ℝ) : EReal) :=
      le_antisymm (discountedUtility_le_of_le_const hδ₀.le hδ₁ fun t ↦ (hc t).le)
        (le_discountedUtility_of_ge_const hδ₀.le hδ₁ fun t ↦ (hc t).ge)
    exact le_antisymm (iSup₂_le fun π hπ ↦ by rw [huniq π hπ, hz0_U])
      (hz0_U ▸ discountedUtility_le_valueFunction
        ((mem_feasiblePaths_rck_iff le_rfl).2 ⟨rfl, fun _ ↦ by simp [z0, hF_zero]⟩))
  have hVε_ge : u (F ε) + ((δ : ℝ) : EReal) * V 0 ≤ V ε := by
    simpa [V, bellmanObj_apply, rckReward_apply] using le_valueFunction_bellman (W := rckStateSet)
      (Γ := rckCorr F) (δ := δ) (w := rckReward u F) (x := ε) (y := 0) hδ₀
      (by rw [closure_rckStateSet]; exact hε_pos.le) ⟨le_rfl, hFε_pos.le⟩
      (by simp only [rckReward_apply, sub_zero]; exact hu_top _ hFε_pos.le)
  intro h0_mem; have hmax := (mem_policyCorr_iff.1 h0_mem).2 ε ⟨hε_pos.le, by linarith⟩
  have hstep1 : rckReward u F (kBar, 0) + ((δ : ℝ) : EReal) * V 0 <
      rckReward u F (kBar, ε) + ((δ : ℝ) : EReal) * (u (F ε) + ((δ : ℝ) : EReal) * V 0) := by
    simp only [rckReward_apply, sub_zero, hV0]
    rw [← EReal.coe_toReal (hu_fin _ hFkBar_pos.le).2 (hu_fin _ hFkBar_pos.le).1,
      ← EReal.coe_toReal (hu_fin _ hc_pos.le).2 (hu_fin _ hc_pos.le).1,
      ← EReal.coe_toReal (hu_fin _ hFε_pos.le).2 (hu_fin _ hFε_pos.le).1]; norm_cast
    change uReal (F kBar) + δ * (uReal 0 / (1 - δ)) <
      uReal (F kBar - ε) + δ * (uReal (F ε) + δ * (uReal 0 / (1 - δ)))
    have hgeom : δ * (uReal 0 / (1 - δ)) = δ * uReal 0 + δ * (δ * (uReal 0 / (1 - δ))) := by
      field_simp [sub_ne_zero.2 hδ₁.ne']; ring
    linarith
  exact not_lt_of_ge hmax (hstep1.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_left hVε_ge (EReal.coe_nonneg.2 hδ₀.le)) _))

/-- When `u 0 > -∞` and `u` is concave on `[0, ∞)` satisfying the nonsmooth Inada condition
`u'_+(c) → +∞` as `c → 0⁺` (`sagara2.tex`, line 519), zero consumption (`k' = F(k̄)`) is never
optimal: `F(k̄) ∉ G(k̄)` for every `k̄ > 0`. -/
theorem rck_prod_notMem_policyCorr_of_nonsmooth_inada {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_bot : u 0 ≠ ⊥)
    (hu_mono : MonotoneOn u (Set.Ici 0))
    (hu_conc : ConcaveOn ℝ (Set.Ici 0) (fun c ↦ (u c).toReal))
    (hu_inada : Tendsto (fun c : ℝ ↦ derivWithin (fun x ↦ (u x).toReal) (Set.Ioi c) c)
      (𝓝[>] 0) atTop)
    (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    (hV_fin : ∀ k > 0, valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k ≠ ⊥ ∧
      valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k ≠ ⊤)
    (hV_conc : ConcaveOn ℝ (Set.Ioi 0)
      (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)))
    {kBar : ℝ} (hkBar : 0 < kBar) :
    F kBar ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar := by
  let uReal : ℝ → ℝ := fun c ↦ (u c).toReal
  let VReal : ℝ → ℝ := valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)
  have hu_fin : ∀ c ≥ 0, u c ≠ ⊥ ∧ u c ≠ ⊤ := fun c hc ↦
    ⟨ne_bot_of_le_ne_bot hu_bot (hu_mono Set.self_mem_Ici (Set.mem_Ici.2 hc) hc), hu_top c hc⟩
  obtain ⟨εStar, hεStar, hgt⟩ := hF_gt
  have hFkBar_pos : 0 < F kBar :=
    ((lt_min hεStar hkBar).trans (hgt _ ⟨lt_min hεStar hkBar, min_le_left _ _⟩)).trans_le
      (hF_mono (lt_min hεStar hkBar).le hkBar.le (min_le_right _ _))
  have hhalf_pos : 0 < F kBar / 2 := half_pos hFkBar_pos
  let L : ℝ := (VReal (F kBar) - VReal (F kBar / 2)) / (F kBar / 2)
  obtain ⟨ε', hε'_gt, hε'_pos, hε'_lt⟩ := ((hu_inada.eventually (eventually_gt_atTop (δ * L))).and
    (Ioo_mem_nhdsGT hhalf_pos)).exists
  have hrem_pos : 0 < F kBar - ε' := by linarith
  have hV_lip : VReal (F kBar) - VReal (F kBar - ε') ≤ L * ε' := by
    let t : ℝ := ε' / (F kBar / 2)
    have hc : t * VReal (F kBar / 2) + (1 - t) * VReal (F kBar) ≤ VReal (F kBar - ε') := by
      have h := hV_conc.2 hhalf_pos hFkBar_pos (div_nonneg hε'_pos.le hhalf_pos.le)
        (sub_nonneg.2 ((div_le_one hhalf_pos).2 hε'_lt.le)) (add_sub_cancel _ _)
      simp only [smul_eq_mul] at h; rwa [show t * (F kBar / 2) + (1 - t) * F kBar =
        F kBar - ε' by dsimp only [t]; field_simp [hhalf_pos.ne']; ring] at h
    have hcalc : L * ε' = t * (VReal (F kBar) - VReal (F kBar / 2)) := by dsimp only [L, t]; ring
    linarith
  have hu_ge : derivWithin uReal (Set.Ioi ε') ε' * ε' ≤ uReal ε' - uReal 0 := by
    have hdiff_l : DifferentiableWithinAt ℝ uReal (Set.Iio ε') ε' := by
      simpa using (hu_conc.neg.differentiableWithinAt_Iio_of_mem_interior
        (by rw [interior_Ici]; exact hε'_pos)).neg
    have hs := hu_conc.leftDeriv_le_slope Set.self_mem_Ici
      (Set.mem_Ici.2 hε'_pos.le) hε'_pos hdiff_l
    have hlr : derivWithin uReal (Set.Ioi ε') ε' ≤ derivWithin uReal (Set.Iio ε') ε' := by
      simpa [derivWithin.neg] using hu_conc.neg.leftDeriv_le_rightDeriv_of_mem_interior
        (by rw [interior_Ici]; exact hε'_pos)
    have hle := hlr.trans hs; rwa [slope_def_field, sub_zero, le_div_iff₀ hε'_pos] at hle
  have hstrict : uReal 0 + δ * VReal (F kBar) < uReal ε' + δ * VReal (F kBar - ε') := by
    have := mul_le_mul_of_nonneg_left hV_lip hδ₀.le
    have := mul_lt_mul_of_pos_right hε'_gt hε'_pos; linarith
  intro hF_mem; have hmax :=
    (mem_policyCorr_iff.1 hF_mem).2 (F kBar - ε') ⟨hrem_pos.le, by linarith⟩
  have hlt_obj : rckReward u F (kBar, F kBar) +
      ((δ : ℝ) : EReal) * valueFunction rckStateSet (rckCorr F) δ (rckReward u F) (F kBar) <
      rckReward u F (kBar, F kBar - ε') + ((δ : ℝ) : EReal) *
        valueFunction rckStateSet (rckCorr F) δ (rckReward u F) (F kBar - ε') := by
    simp only [rckReward_apply, sub_self, sub_sub_cancel]
    rw [← EReal.coe_toReal (hu_fin 0 le_rfl).2 (hu_fin 0 le_rfl).1,
      ← EReal.coe_toReal (hu_fin ε' hε'_pos.le).2 (hu_fin ε' hε'_pos.le).1,
      ← coe_valueFunctionReal_eq (hV_fin _ hFkBar_pos).1 (hV_fin _ hFkBar_pos).2,
      ← coe_valueFunctionReal_eq (hV_fin _ hrem_pos).1 (hV_fin _ hrem_pos).2]; norm_cast
  exact not_lt_of_ge hmax hlt_obj

private lemma rck_boundary_notMem_policyCorr_of_nonsmooth_inada {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hu_top : ∀ c ≥ 0, u c ≠ ⊤)
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu_boundary : u 0 = ⊥ ∨
      (u 0 ≠ ⊥ ∧ Tendsto (fun c : ℝ ↦ derivWithin (fun x ↦ (u x).toReal) (Set.Ioi c) c)
        (𝓝[>] 0) atTop))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_conc : ConcaveOn ℝ (Set.Ici 0) F)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    {kBar : ℝ} (hkBar : 0 < kBar) :
    (0 : ℝ) ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar ∧
      F kBar ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar := by
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  have hV_fin : ∀ k > (0 : ℝ), valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k ≠ ⊥ ∧
      valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k ≠ ⊤ := fun k hk ↦
    rck_valueFunction_finite_of_gt_on_Ioc hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn hu_pos
      hF_mono hF_zero hF_limsup hF_gt hk
  rcases hu_boundary with hu0 | ⟨hu0_ne, hu_inada⟩
  · exact ⟨rck_zero_notMem_policyCorr_of_bot hδ₀ hu_top hu0 hF_zero hkBar.le
        (hV_fin kBar hkBar).1 (hV_fin kBar hkBar).2,
      rck_prod_notMem_policyCorr_of_bot hδ₀ hu_top hu0 hkBar.le
        (hV_fin kBar hkBar).1 (hV_fin kBar hkBar).2⟩
  · have hu_conc_real := rck_toReal_concaveOn_Ici hu_top hu0_ne hu_strictMono.monotoneOn hu_conc
    have hV_conc := rck_valueFunction_concaveOn hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn hu_conc
      hF_mono hF_zero hF_conc hF_limsup fun k hk ↦ (hV_fin k hk).1
    exact ⟨rck_zero_notMem_policyCorr_of_nonsmooth_inada hδ₀ hδ₁ hu_top hu0_ne
        hu_strictMono.monotoneOn hu_conc_real hu_inada hF_cont hF_mono hF_zero hF_gt hkBar,
      rck_prod_notMem_policyCorr_of_nonsmooth_inada hδ₀ hu_top hu0_ne
        hu_strictMono.monotoneOn hu_conc_real hu_inada hF_mono hF_gt hV_fin hV_conc hkBar⟩

/-- Barrier, Lemma 1 neighborhood overlap, local Lipschitzness of `w` on `interior T`, and upper
hemicontinuity of `G` in nonsmooth concave RCK models (`sagara2.tex`, line 519): conditions (i),
(ii), and (iv) of Theorem 3 hold unconditionally even without `C¹` smoothness. -/
theorem rck_nonsmooth_concave_barrier_and_uhc {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu_boundary : u 0 = ⊥ ∨
      (u 0 ≠ ⊥ ∧ Tendsto (fun c : ℝ ↦ derivWithin (fun x ↦ (u x).toReal) (Set.Ioi c) c)
        (𝓝[>] 0) atTop))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_conc : ConcaveOn ℝ (Set.Ici 0) F)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    {kBar : ℝ} (hkBar : 0 < kBar) :
    (∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
      rckBarrier F (kBar, k') < 0) ∧
      (∃ W' ⊆ rckStateSet, IsOpen W' ∧ kBar ∈ W' ∧
        ∀ x ∈ W', ∀ x' ∈ W',
          (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) x).Nonempty ∧
            policyCorr rckStateSet (rckCorr F) δ (rckReward u F) x ⊆ rckCorr F x') ∧
      (∀ y ∈ closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar),
        (∀ᶠ p in 𝓝 (kBar, y), rckReward u F p ≠ ⊥ ∧ rckReward u F p ≠ ⊤) ∧
          IsLocallyLipschitzAt (fun p ↦ (rckReward u F p).toReal) (kBar, y)) ∧
      closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) ⊆ rckStateSet ∧
      UpperHemicontinuousAt (policyCorr rckStateSet (rckCorr F) δ (rckReward u F)) kBar := by
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  obtain ⟨h0_not, hF_not⟩ := rck_boundary_notMem_policyCorr_of_nonsmooth_inada hδ₀ hδ₁ hu_top
    hu_strictMono hu_conc hu_boundary hF_cont hF_mono hF_zero hF_conc hF_limsup hF_gt hkBar
  exact rck_barrier_and_uhc_of_interior_policy hδ₀ hδ₁ hu_top hu_cont hu_strictMono.monotoneOn
    hu_conc hu_pos hF_cont hF_mono hF_zero hF_conc hF_limsup hF_gt hkBar h0_not hF_not

/-- Unconditional Clarke envelope theorem for nonsmooth concave RCK models (`sagara2.tex`, line
519): even though `w(k, k') = u(F(k) - k')` need not be Clarke regular at optimal policies when
`C¹` smoothness is dropped, concavity of `V̄` and `w` on `interior T` yields local Lipschitzness
of `V̄`, the pointwise inclusion `∂°V̄(kBar) ⊆ ∂°_x w(kBar, k')` for every `k' ∈ G(kBar)`, and the
directional and weak-* closed convex hull Clarke envelope bounds without any regularity hypothesis.
-/
theorem rck_nonsmooth_concave_satisfies_clarke_envelope {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hu_boundary : u 0 = ⊥ ∨
      (u 0 ≠ ⊥ ∧ Tendsto (fun c : ℝ ↦ derivWithin (fun x ↦ (u x).toReal) (Set.Ioi c) c)
        (𝓝[>] 0) atTop))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) (hF_conc : ConcaveOn ℝ (Set.Ici 0) F)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    {kBar : ℝ} (hkBar : 0 < kBar) :
    IsLocallyLipschitzAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ∧
      (∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        clarkeSubdiff (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ⊆
          partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar k') ∧
      (∀ v : ℝ,
        ∃ yBar ∈ closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar),
          clarkeDirDeriv (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar v ≤
            partialClarkeDirDerivX (fun p ↦ (rckReward u F p).toReal) kBar yBar v) ∧
      clarkeSubdiff (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ⊆
        weakStarClosure
          (convexHull ℝ
            (⋃ yBar ∈ closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar),
              partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar yBar)) := by
  let VReal : ℝ → ℝ := valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)
  let wReal : ℝ × ℝ → ℝ := fun p ↦ (rckReward u F p).toReal
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  have hV_fin : ∀ x ∈ rckStateSet, valueFunction rckStateSet (rckCorr F) δ (rckReward u F) x ≠ ⊥ ∧
      valueFunction rckStateSet (rckCorr F) δ (rckReward u F) x ≠ ⊤ := fun _ hx ↦
    rck_valueFunction_finite_of_gt_on_Ioc hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn hu_pos
      hF_mono hF_zero hF_limsup hF_gt hx
  have hV_conc : ConcaveOn ℝ (Set.Ioi 0) VReal :=
    rck_valueFunction_concaveOn hδ₀ hδ₁ hu_top hu_strictMono.monotoneOn hu_conc
      hF_mono hF_zero hF_conc hF_limsup fun k hk ↦ (hV_fin k hk).1
  have hnegV_lip : IsLocallyLipschitzAt (-VReal) kBar :=
    isLocallyLipschitzAt_of_locallyLipschitzOn isOpen_Ioi
      (hV_conc.neg.locallyLipschitzOn isOpen_Ioi) hkBar
  have hV_lip : IsLocallyLipschitzAt VReal kBar := by simpa using hnegV_lip.neg
  have hF_pos : ∃ k₀ > (0 : ℝ), 0 < F k₀ := by
    obtain ⟨εStar, hε, hgt⟩ := hF_gt; exact ⟨εStar, hε, hε.trans (hgt εStar ⟨hε, le_rfl⟩)⟩
  obtain ⟨hT_conv, _, hint⟩ := rck_correspondenceGraph_convex_and_interior hF_cont hF_conc hF_pos
  set intT := interior (correspondenceGraph (closure rckStateSet) (rckCorr F))
  have hw_conc_int : ConcaveOn ℝ intT wReal := by
    refine ⟨hT_conv.interior, fun p hp q hq a b ha hb hab ↦ ?_⟩
    have hp_pos := sub_pos.2 ((hint p).1 hp).2.2
    have hq_pos := sub_pos.2 ((hint q).1 hq).2.2
    have hpq_pos := sub_pos.2 ((hint (a • p + b • q)).1 (hT_conv.interior hp hq ha hb hab)).2.2
    have hineq := rckReward_extended_concave hu_strictMono.monotoneOn hu_conc hF_conc
      (interior_subset hp) (interior_subset hq) ha hb hab
    simp only [rckReward_apply] at hineq
    rw [← EReal.coe_toReal (hu_top _ hp_pos.le) (hu_pos _ hp_pos),
      ← EReal.coe_toReal (hu_top _ hq_pos.le) (hu_pos _ hq_pos),
      ← EReal.coe_toReal (hu_top _ hpq_pos.le) (hu_pos _ hpq_pos),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
    simpa only [wReal, rckReward_apply, smul_eq_mul] using hineq
  obtain ⟨h0_not, hF_not⟩ := rck_boundary_notMem_policyCorr_of_nonsmooth_inada hδ₀ hδ₁ hu_top
    hu_strictMono hu_conc hu_boundary hF_cont hF_mono hF_zero hF_conc hF_limsup hF_gt hkBar
  have hsub_pt : ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
      clarkeSubdiff VReal kBar ⊆ partialClarkeSubdiffX wReal kBar k' := by
    intro k' hk' p hp
    have hp_neg : -p ∈ clarkeSubdiff (-VReal) kBar := by
      rw [VariationalAnalysis.mem_clarkeSubdiff_iff]; intro v
      rw [VariationalAnalysis.clarkeDirDeriv_neg_left, neg_apply, ← p.map_neg]
      exact VariationalAnalysis.mem_clarkeSubdiff_iff.1 hp (-v)
    rw [VariationalAnalysis.clarkeSubdiff_eq_convexSubdiffOn isOpen_Ioi hkBar hV_conc.neg
      hnegV_lip] at hp_neg
    have hV_sup : ∀ y > 0, VReal y - VReal kBar ≤ p (y - kBar) := fun y hy ↦ by
      have h := hp_neg y hy; rw [neg_apply, Pi.neg_apply, Pi.neg_apply] at h; linarith
    have hk'_sub := policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar hk'
    have hk'_int : (kBar, k') ∈ intT :=
      (hint (kBar, k')).2 ⟨hkBar, lt_of_le_of_ne hk'_sub.1 fun h ↦ h0_not (h ▸ hk'),
        lt_of_le_of_ne hk'_sub.2 fun h ↦ hF_not (h ▸ hk')⟩
    obtain ⟨A, B, hAo, hkBarA, _, hk'B, hAB⟩ :=
      mem_nhds_prod_iff'.1 (isOpen_interior.mem_nhds hk'_int)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hAo.inter isOpen_Ioi) kBar ⟨hkBarA, hkBar⟩
    let φ : ℝ → ℝ := fun x ↦ wReal (x, k')
    have hφ_conc : ConcaveOn ℝ (Metric.ball kBar r) φ := by
      refine ⟨convex_ball kBar r, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hx_int : (x, k') ∈ intT := hAB (mk_mem_prod (hball hx).1 hk'B)
      have hy_int : (y, k') ∈ intT := hAB (mk_mem_prod (hball hy).1 hk'B)
      have hcomb : a • (x, k') + b • (y, k') = (a * x + b * y, k') := by
        ext <;> simp [smul_eq_mul]; linear_combination k' * hab
      have hc := hw_conc_int.2 hx_int hy_int ha hb hab; rw [hcomb] at hc; exact hc
    have hnegφ_lip : IsLocallyLipschitzAt (-φ) kBar :=
      isLocallyLipschitzAt_of_locallyLipschitzOn Metric.isOpen_ball
        (hφ_conc.neg.locallyLipschitzOn Metric.isOpen_ball) (Metric.mem_ball_self hr)
    have hp_neg_φ : -p ∈ clarkeSubdiff (-φ) kBar := by
      rw [VariationalAnalysis.clarkeSubdiff_eq_convexSubdiffOn Metric.isOpen_ball
        (Metric.mem_ball_self hr) hφ_conc.neg hnegφ_lip]
      intro x hx
      have hxk'_int : (x, k') ∈ intT := hAB (mk_mem_prod (hball hx).1 hk'B)
      have hxc_pos : 0 < F x - k' := sub_pos.2 ((hint (x, k')).1 hxk'_int).2.2
      have hsub := valueFunctionReal_sub_le_sub (W := rckStateSet) (Γ := rckCorr F) (δ := δ)
        (w := rckReward u F) hδ₀ (by rw [closure_rckStateSet]; exact hkBar.le)
        (by rw [closure_rckStateSet]; exact (hball hx).2.le)
        (fun z hz ↦ hu_top _ (sub_nonneg.2 hz.2))
        hk' (interior_subset hxk'_int).2 (hV_fin kBar hkBar).1 (hV_fin kBar hkBar).2
        (hV_fin x (hball hx).2).1 (hV_fin x (hball hx).2).2
        (hu_pos _ hxc_pos) (hu_top _ hxc_pos.le)
      have hsup := hV_sup x (hball hx).2; rw [neg_apply, Pi.neg_apply, Pi.neg_apply]
      change -(p (x - kBar)) ≤ -φ x - -φ kBar
      change VReal kBar - VReal x ≤ φ kBar - φ x at hsub; linarith
    rw [partialClarkeSubdiffX_def, VariationalAnalysis.mem_clarkeSubdiff_iff]; intro v
    have h := VariationalAnalysis.mem_clarkeSubdiff_iff.1 hp_neg_φ (-v)
    rw [VariationalAnalysis.clarkeDirDeriv_neg_left, neg_neg, neg_apply, map_neg, neg_neg] at h
    exact h
  obtain ⟨k', hk'⟩ := (rck_policyCorr_nonempty_compact_uhc hδ₀ hδ₁ hu_top hu_cont
    hu_strictMono.monotoneOn hF_cont hF_mono hF_zero hF_limsup).1 kBar hkBar.le
  refine ⟨hV_lip, hsub_pt, fun v ↦ ⟨k', subset_closure hk', ?_⟩, fun p hp ↦ ?_⟩
  · obtain ⟨K, hK⟩ := hV_lip
    rw [hK.clarkeDirDeriv_eq_iSup]
    exact iSup₂_le fun ξ hξ ↦ mem_partialClarkeSubdiffX_iff.1 (hsub_pt k' hk' hξ) v
  · exact VariationalAnalysis.subset_weakStarClosure
      (subset_convexHull ℝ _ (Set.mem_biUnion (subset_closure hk') (hsub_pt k' hk' hp)))

/-- Sharpness witness for nonsmooth concave RCK models (`sagara2.tex`, line 519): for
`u = crraUtilityEReal 1`, `F(k) = min (2 * k) ((1 / 2) * k + 3 / 2)`, and `δ = 1 / 2`, all
Proposition 8 and concavity hypotheses hold, `((1 : ℝ), (1 / 2 : ℝ)) ∈ interior T` fails
`IsClarkeRegularAt`, `G(1)` is nonempty, and for EVERY optimal policy `k' ∈ G(1)`, `((1 : ℝ), k')`
lies in `interior T` and fails `IsClarkeRegularAt` (refuting Theorem 3's hypothesis (iii) at every
optimal policy while `rck_nonsmooth_concave_satisfies_clarke_envelope` still yields the Clarke
envelope inclusion). -/
theorem rck_nonsmooth_concave_reward_not_clarkeRegular_example :
    let u := crraUtilityEReal 1
    let F : ℝ → ℝ := fun k ↦ min (2 * k) ((1 / 2) * k + 3 / 2)
    ContinuousOn F (Set.Ici 0) ∧
      StrictMonoOn F (Set.Ici 0) ∧
      F 0 = 0 ∧
      Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1 ∧
      (∀ k ∈ Set.Ioc 0 1, k < F k) ∧
      ConcaveOn ℝ (Set.Ici 0) F ∧
      ((1 : ℝ), (1 / 2 : ℝ)) ∈ interior (correspondenceGraph (closure rckStateSet) (rckCorr F)) ∧
      ConcaveOn ℝ (interior (correspondenceGraph (closure rckStateSet) (rckCorr F)))
        (fun p ↦ (rckReward u F p).toReal) ∧
      ¬ IsClarkeRegularAt (fun p ↦ (rckReward u F p).toReal) ((1 : ℝ), (1 / 2 : ℝ)) ∧
      (policyCorr rckStateSet (rckCorr F) (1 / 2) (rckReward u F) 1).Nonempty ∧
      ∀ k' ∈ policyCorr rckStateSet (rckCorr F) (1 / 2) (rckReward u F) 1,
        ((1 : ℝ), k') ∈ interior (correspondenceGraph (closure rckStateSet) (rckCorr F)) ∧
          ¬ IsClarkeRegularAt (fun p ↦ (rckReward u F p).toReal) ((1 : ℝ), k') := by
  intro u F
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    ((continuous_const.mul continuous_id).min
      ((continuous_const.mul continuous_id).add continuous_const)).continuousOn
  have hF_smono : StrictMonoOn F (Set.Ici 0) := fun x _ y _ hxy ↦
    lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt (by linarith))
  have hF_zero : F 0 = 0 := by norm_num [F]
  have hF_lim : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1 := by
    have hev : ∀ᶠ k in atTop, ((F k / k : ℝ) : EReal) ≤ ((3 / 4 : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop (6 : ℝ)] with k hk
      rw [EReal.coe_le_coe_iff, div_le_iff₀ (by linarith)]
      linarith [min_le_right (2 * k) ((1 / 2) * k + 3 / 2)]
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt
      (by rw [show (1 : EReal) = ((1 : ℝ) : EReal) by rfl, EReal.coe_lt_coe_iff]; norm_num)
  have hF_gt : ∀ k ∈ Set.Ioc 0 1, k < F k := fun k ⟨hk0, hk1⟩ ↦
    lt_min (by linarith) (by linarith)
  have hF_conc : ConcaveOn ℝ (Set.Ici 0) F := ⟨convex_Ici (0 : ℝ), fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul, F]; refine le_min ?_ ?_
    · have := mul_le_mul_of_nonneg_left (min_le_left (2 * x) ((1 / 2) * x + 3 / 2)) ha
      have := mul_le_mul_of_nonneg_left (min_le_left (2 * y) ((1 / 2) * y + 3 / 2)) hb; linarith
    · have := mul_le_mul_of_nonneg_left (min_le_right (2 * x) ((1 / 2) * x + 3 / 2)) ha
      have := mul_le_mul_of_nonneg_left (min_le_right (2 * y) ((1 / 2) * y + 3 / 2)) hb
      have hid : a * ((1 / 2) * x + 3 / 2) + b * ((1 / 2) * y + 3 / 2) =
          (1 / 2) * (a * x + b * y) + (3 / 2) * (a + b) := by ring
      rw [hab, mul_one] at hid; linarith⟩
  have hF_pos : ∃ k₀ > (0 : ℝ), 0 < F k₀ :=
    ⟨1, zero_lt_one, zero_lt_one.trans (hF_gt 1 ⟨zero_lt_one, le_rfl⟩)⟩
  obtain ⟨hT_conv, _, hint⟩ := rck_correspondenceGraph_convex_and_interior hF_cont hF_conc hF_pos
  have hp0_int : ((1 : ℝ), (1 / 2 : ℝ)) ∈
      interior (correspondenceGraph (closure rckStateSet) (rckCorr F)) :=
    (hint (1, 1 / 2)).2 ⟨zero_lt_one, by norm_num, by norm_num [F]⟩
  have hcoe : ∀ c > 0, ((u c).toReal : EReal) = u c := fun c hc ↦ EReal.coe_toReal
    (crraUtilityEReal_ne_top 1 c)
    (ne_bot_of_gt (bot_le.trans_lt ((crraUtilityEReal_strictMonoOn 1) Set.self_mem_Ici hc.le hc)))
  have hw_conc : ConcaveOn ℝ (interior (correspondenceGraph (closure rckStateSet) (rckCorr F)))
      (fun p ↦ (rckReward u F p).toReal) := by
    refine ⟨hT_conv.interior, fun p hp q hq a b ha hb hab ↦ ?_⟩
    have hp_pos := sub_pos.2 ((hint p).1 hp).2.2
    have hq_pos := sub_pos.2 ((hint q).1 hq).2.2
    have hpq_pos := sub_pos.2 ((hint (a • p + b • q)).1 (hT_conv.interior hp hq ha hb hab)).2.2
    have hineq := rckReward_extended_concave (crraUtilityEReal_strictMonoOn 1).monotoneOn
      (crraUtilityEReal_concave zero_lt_one) hF_conc (interior_subset hp) (interior_subset hq)
      ha hb hab
    simp only [rckReward_apply] at hineq
    change ((a : ℝ) : EReal) * u (F p.1 - p.2) + ((b : ℝ) : EReal) * u (F q.1 - q.2) ≤
      u (F (a • p + b • q).1 - (a • p + b • q).2) at hineq
    rw [← hcoe _ hp_pos, ← hcoe _ hq_pos, ← hcoe _ hpq_pos, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
    simpa only [rckReward_apply, smul_eq_mul] using hineq
  set wReal : ℝ × ℝ → ℝ := fun p ↦ (rckReward u F p).toReal
  have hnot_reg_of_int : ∀ y : ℝ,
      ((1 : ℝ), y) ∈ interior (correspondenceGraph (closure rckStateSet) (rckCorr F)) →
        ¬ IsClarkeRegularAt wReal ((1 : ℝ), y) := by
    intro y hy_int hreg
    have hF1 : F 1 = 2 := by norm_num [F]
    set c₀ : ℝ := 2 - y
    have hc₀ : 0 < c₀ := by have h := ((hint (1, y)).1 hy_int).2.2; dsimp only [c₀]; linarith
    have hdir_eq : clarkeDirDeriv wReal ((1 : ℝ), y) ((1 : ℝ), (0 : ℝ)) =
        ((1 / (2 * c₀) : ℝ) : EReal) := by
      have hreg_v := isClarkeRegularAt_iff.1 hreg ((1 : ℝ), (0 : ℝ))
      have hderiv0 : HasDerivAt (fun t : ℝ ↦ Real.log (c₀ + (1 / 2) * t)) (1 / (2 * c₀)) 0 := by
        have h_in : HasDerivAt (fun t : ℝ ↦ c₀ + (1 / 2) * t) (1 / 2) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)).const_add c₀
        convert h_in.log (by simpa using hc₀.ne') using 1; field_simp [hc₀.ne']; ring
      have hslope_real : Tendsto (fun t : ℝ ↦ (Real.log (c₀ + (1 / 2) * t) - Real.log c₀) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 (1 / (2 * c₀))) := by
        refine (hderiv0.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 (fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht))).congr fun t ↦ ?_
        rw [smul_eq_mul]; ring
      have hslope : Tendsto (fun t : ℝ ↦ (((wReal (((1 : ℝ), y) + t • ((1 : ℝ), (0 : ℝ))) -
          wReal ((1 : ℝ), y)) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ))
          (𝓝 ((1 / (2 * c₀) : ℝ) : EReal)) := by
        refine ((continuous_coe_real_ereal.tendsto (1 / (2 * c₀))).comp hslope_real).congr' ?_
        filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
        have ht_pos : 0 < t := Set.mem_Ioi.1 ht
        have hFt : F (1 + t) = (1 / 2) * (1 + t) + 3 / 2 := by
          dsimp only [F]; exact min_eq_right (by linarith)
        have hw0 : wReal ((1 : ℝ), y) = Real.log c₀ := by
          dsimp only [wReal, u]; rw [rckReward_apply, hF1,
            crraUtilityEReal_of_pos 1 hc₀, EReal.toReal_coe, crraUtility_one]
        have hwt : wReal (((1 : ℝ), y) + t • ((1 : ℝ), (0 : ℝ))) =
            Real.log (c₀ + (1 / 2) * t) := by
          dsimp only [wReal, u]
          have harg : F ((1, y).1 + (t • ((1 : ℝ), (0 : ℝ))).1) -
              ((1, y).2 + (t • ((1 : ℝ), (0 : ℝ))).2) = c₀ + (1 / 2) * t := by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, add_zero, hFt]
            dsimp only [c₀]; ring
          rw [rckReward_apply, Prod.fst_add, Prod.snd_add, harg,
            crraUtilityEReal_of_pos 1 (by linarith), EReal.toReal_coe, crraUtility_one]
        dsimp only [Function.comp_def]; rw [hwt, hw0]
      exact tendsto_nhds_unique hreg_v hslope
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge (max 2 (4 / c₀))
    have hM₀_ge2 : (2 : ℝ) ≤ (M₀ : ℝ) + 1 := by linarith [(le_max_left _ _).trans hM₀]
    have hM₀_ge4 : 4 / c₀ ≤ (M₀ : ℝ) + 1 := by linarith [(le_max_right _ _).trans hM₀]
    let xSeq : ℕ → ℝ × ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + ((M₀ : ℝ) + 1)), y)
    let tSeq : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + ((M₀ : ℝ) + 1)))
    have ht_pos : ∀ n : ℕ, 0 < tSeq n := fun n ↦ by
      dsimp only [tSeq]; have := Nat.cast_nonneg (α := ℝ) n; positivity
    have hstep_ge : ∀ n : ℕ, ((2 / c₀ : ℝ) : EReal) ≤
        (((wReal (xSeq n +
          tSeq n • ((1 : ℝ), (0 : ℝ))) - wReal (xSeq n)) / tSeq n : ℝ) : EReal) := by
      intro n; rw [EReal.coe_le_coe_iff]
      set m : ℝ := (n : ℝ) + ((M₀ : ℝ) + 1)
      have hm : 2 ≤ m := by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hm4 : 4 / c₀ ≤ m := by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1m : 0 < 1 / m := by positivity
      have h2m_lt : 1 / (2 * m) < 1 / m := one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hFx : F (1 - 1 / m) = 2 * (1 - 1 / m) := min_eq_left (by linarith)
      have hFxt : F (1 - 1 / m + 1 / (2 * m)) = 2 * (1 - 1 / m + 1 / (2 * m)) :=
        min_eq_left (by linarith)
      set c : ℝ := c₀ - 2 / m
      have h2m_le : 2 / m ≤ c₀ / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [(div_le_iff₀ hc₀).1 hm4]
      have hc : c₀ / 2 ≤ c := by dsimp only [c]; linarith
      have hc_lt : c < c₀ := by
        have h2m : 0 < 2 / m := by positivity
        dsimp only [c]; linarith
      have hwx : wReal (xSeq n) = Real.log c := by
        dsimp only [wReal, u, xSeq, m]; rw [rckReward_apply, hFx,
          show 2 * (1 - 1 / m) - y = c by dsimp only [c, c₀]; ring,
          crraUtilityEReal_of_pos 1 (by linarith), EReal.toReal_coe, crraUtility_one]
      have hwxt : wReal (xSeq n + tSeq n • ((1 : ℝ), (0 : ℝ))) = Real.log (c + 1 / m) := by
        dsimp only [wReal, u, xSeq, tSeq, m]
        have hm0 : m ≠ 0 := by linarith
        have harg : F ((1 - 1 / m, y).1 + ((1 / (2 * m)) • ((1 : ℝ), (0 : ℝ))).1) -
            ((1 - 1 / m, y).2 + ((1 / (2 * m)) • ((1 : ℝ), (0 : ℝ))).2) = c + 1 / m := by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, add_zero, hFxt]
          dsimp only [c, c₀]; field_simp [hm0]; ring
        rw [rckReward_apply, Prod.fst_add, Prod.snd_add, harg,
          crraUtilityEReal_of_pos 1 (by linarith), EReal.toReal_coe, crraUtility_one]
      rw [hwxt, hwx]
      have hlog_ge : (1 / m) / (c + 1 / m) ≤ Real.log (c + 1 / m) - Real.log c := by
        have hc0 : 0 < c := by linarith
        have hc1 : 0 < c + 1 / m := by linarith
        rw [← Real.log_div hc1.ne' hc0.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hc1 hc0)
        have hid : 1 - ((c + 1 / m) / c)⁻¹ = (1 / m) / (c + 1 / m) := by
          field_simp [hc0.ne', hc1.ne']; ring
        rwa [hid] at h1
      have hquot : 2 / c₀ ≤ ((1 / m) / (c + 1 / m)) / tSeq n := by
        dsimp only [tSeq, m]
        have hm0 : m ≠ 0 := by linarith
        have hc1 : 0 < c + 1 / m := by linarith
        have hdiv_eq : ((1 / m) / (c + 1 / m)) / (1 / (2 * m)) = 2 / (c + 1 / m) := by
          field_simp [hm0, hc1.ne']
        rw [hdiv_eq, div_le_div_iff₀ hc₀ hc1]
        have h2m_pos : 0 < 2 / m := by positivity
        dsimp only [c] at hc1 ⊢; linarith [show 2 / m = 2 * (1 / m) by ring]
      exact hquot.trans (div_le_div_of_nonneg_right hlog_ge (ht_pos n).le)
    have hshift : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + ((M₀ : ℝ) + 1))) atTop (𝓝 0) := by
      refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat M₀)).congr fun n ↦ ?_
      dsimp only [Function.comp_def]; push_cast; ring
    have hx_tend : Tendsto xSeq atTop (𝓝 ((1 : ℝ), y)) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + ((M₀ : ℝ) + 1))) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hshift
      rw [sub_zero] at h1; exact h1.prodMk_nhds tendsto_const_nhds
    have ht_tend : Tendsto tSeq atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.2 ⟨by
      have hm := hshift.const_mul (1 / 2 : ℝ); rw [mul_zero] at hm
      refine hm.congr fun n ↦ ?_; dsimp only [tSeq]; field_simp,
      Eventually.of_forall ht_pos⟩
    have h2c_le : ((2 / c₀ : ℝ) : EReal) ≤
        clarkeDirDeriv wReal ((1 : ℝ), y) ((1 : ℝ), (0 : ℝ)) := by
      have hcomp : Filter.limsup (fun n : ℕ ↦
          (((wReal (xSeq n + tSeq n • ((1 : ℝ), (0 : ℝ))) - wReal (xSeq n)) / tSeq n : ℝ) : EReal))
          atTop ≤ clarkeDirDeriv wReal ((1 : ℝ), y) ((1 : ℝ), (0 : ℝ)) := by
        rw [clarkeDirDeriv_def, Filter.limsup_eq]
        exact sInf_le_sInf fun _ ha ↦ (hx_tend.prodMk ht_tend).eventually ha
      exact (Filter.limsup_const (f := atTop) ((2 / c₀ : ℝ) : EReal)).symm.trans_le
        ((Filter.limsup_le_limsup (Eventually.of_forall hstep_ge)).trans hcomp)
    rw [hdir_eq, EReal.coe_le_coe_iff, div_le_div_iff₀ hc₀ (by positivity)] at h2c_le; linarith
  have hu0 : u 0 = ⊥ := crraUtilityEReal_of_nonpos_of_one_le le_rfl le_rfl
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt ((crraUtilityEReal_strictMonoOn 1) Set.self_mem_Ici
      (Set.mem_Ici.2 hc.le) hc))
  have hV1_fin := rck_valueFunction_finite_of_gt_on_Ioc (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (fun c _ ↦ crraUtilityEReal_ne_top 1 c)
    (crraUtilityEReal_strictMonoOn 1).monotoneOn hu_pos hF_smono.monotoneOn hF_zero hF_lim
    ⟨1, zero_lt_one, hF_gt⟩ zero_lt_one
  refine ⟨hF_cont, hF_smono, hF_zero, hF_lim, hF_gt, hF_conc, hp0_int, hw_conc,
    hnot_reg_of_int (1 / 2) hp0_int,
    (rck_policyCorr_nonempty_compact_uhc (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (fun c _ ↦ crraUtilityEReal_ne_top 1 c)
      (crraUtilityEReal_continuousOn zero_lt_one) (crraUtilityEReal_strictMonoOn 1).monotoneOn
      hF_cont hF_smono.monotoneOn hF_zero hF_lim).1 1 zero_le_one,
    fun k' hk' ↦ ?_⟩
  have hk'_sub := policyCorr_subset rckStateSet (rckCorr F) (1 / 2) (rckReward u F) 1 hk'
  have h0_not := rck_zero_notMem_policyCorr_of_bot (by norm_num : (0 : ℝ) < 1 / 2)
    (fun c _ ↦ crraUtilityEReal_ne_top 1 c) hu0 hF_zero zero_le_one hV1_fin.1 hV1_fin.2
  have hF_not := rck_prod_notMem_policyCorr_of_bot (by norm_num : (0 : ℝ) < 1 / 2)
    (fun c _ ↦ crraUtilityEReal_ne_top 1 c) hu0 zero_le_one hV1_fin.1 hV1_fin.2
  have hk'_int : ((1 : ℝ), k') ∈
      interior (correspondenceGraph (closure rckStateSet) (rckCorr F)) :=
    (hint (1, k')).2 ⟨zero_lt_one, lt_of_le_of_ne hk'_sub.1 fun h ↦ h0_not (h ▸ hk'),
      lt_of_le_of_ne hk'_sub.2 fun h ↦ hF_not (h ▸ hk')⟩
  exact ⟨hk'_int, hnot_reg_of_int k' hk'_int⟩

/-- End-to-end witness for the flagship logarithmic CRRA + Cobb–Douglas RCK model
(`u = crraUtilityEReal 1`, `f = cobbDouglas (1 / 2)`, `d = 1 / 2`, `δ = 1 / 2`): verifies all
smooth concave RCK hypotheses jointly and non-vacuously and instantiates
`rck_smooth_concave_of_f_satisfies_benveniste_scheinkman_and_clarke`. -/
theorem crra_log_cobbDouglas_envelope_witness :
    let u := crraUtilityEReal 1; let f := cobbDouglas (1 / 2)
    let d : ℝ := 1 / 2; let δ : ℝ := 1 / 2; let F := rckProduction f d
    (0 < δ ∧ δ < 1 ∧ 0 < d ∧ d ≤ 1) ∧
      (∀ c ≥ 0, u c ≠ ⊤) ∧ ContinuousOn u (Set.Ici 0) ∧ StrictMonoOn u (Set.Ici 0) ∧
      (∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
        0 ≤ a → 0 ≤ b → a + b = 1 →
        (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂)) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) (fun c ↦ (u c).toReal) ∧
      ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0) ∧ u 0 = ⊥ ∧
      ContinuousOn f (Set.Ici 0) ∧ MonotoneOn f (Set.Ici 0) ∧ f 0 = 0 ∧
      ConcaveOn ℝ (Set.Ici 0) f ∧ ContDiffOn ℝ 1 f (Set.Ioi 0) ∧
      Filter.limsup (fun k : ℝ ↦ ((f k / k : ℝ) : EReal)) atTop < (d : EReal) ∧
      (∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, d * k < f k) ∧
      ContDiffOn ℝ 1 (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) rckStateSet ∧
      (∀ kBar ∈ rckStateSet, ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        HasFDerivAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F))
          (fderiv ℝ (fun k ↦ (rckReward u F (k, k')).toReal) kBar) kBar ∧
        deriv (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar =
          deriv (fun c ↦ (u c).toReal) (F kBar - k') * deriv F kBar) ∧
      ∀ kBar > (0 : ℝ),
        (∃! yBar, yBar ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) ∧
          ∀ yBar ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
            closure (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) = {yBar} ∧
              clarkeSubdiff (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) kBar ⊆
                partialClarkeSubdiffX (fun p ↦ (rckReward u F p).toReal) kBar yBar ∧
              HasStrongDerivAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F))
                (fderiv ℝ (fun k ↦ (rckReward u F (k, yBar)).toReal) kBar) kBar ∧
              HasHadamardDerivAt (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F))
                (fderiv ℝ (fun k ↦ (rckReward u F (k, yBar)).toReal) kBar) kBar := by
  intro u f d δ F
  have hδ₀ : (0 : ℝ) < δ := by norm_num [δ]
  have hδ₁ : δ < 1 := by norm_num [δ]
  have hd₀ : (0 : ℝ) < d := by norm_num [d]
  have hd₁ : d ≤ 1 := by norm_num [d]
  have hu_top : ∀ c ≥ 0, u c ≠ ⊤ := fun c _ ↦ crraUtilityEReal_ne_top 1 c
  have hu_cont : ContinuousOn u (Set.Ici 0) := crraUtilityEReal_continuousOn zero_lt_one
  have hu_smono : StrictMonoOn u (Set.Ici 0) := crraUtilityEReal_strictMonoOn 1
  have hu_conc := crraUtilityEReal_concave zero_lt_one
  have hu_eq : ∀ c > 0, (u c).toReal = Real.log c :=
    fun c hc ↦ by simp [u, crraUtilityEReal_of_pos 1 hc]
  have hu_sconc : StrictConcaveOn ℝ (Set.Ioi 0) (fun c ↦ (u c).toReal) :=
    (crraUtility_strictConcaveOn zero_lt_one).congr fun c (hc : 0 < c) ↦
      by rw [hu_eq c hc, crraUtility_one]
  have hu_c1 : ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Set.Ioi 0) :=
    (contDiffOn_id.log fun _ (hx : 0 < _) ↦ hx.ne').congr
      fun c (hc : 0 < c) ↦ by simp [hu_eq c hc]
  have hu0 : u 0 = ⊥ := crraUtilityEReal_of_nonpos_of_one_le le_rfl le_rfl
  have hf_eq : f = fun k : ℝ ↦ k ^ (1 / 2 : ℝ) := funext (cobbDouglas_apply (1 / 2))
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    hf_eq ▸ (continuous_id.rpow_const fun _ ↦ .inr (by norm_num)).continuousOn
  have hf_mono : MonotoneOn f (Set.Ici 0) := fun _ hx _ _ hxy ↦ by
    simp only [f, cobbDouglas_apply]; exact Real.rpow_le_rpow hx hxy (by norm_num)
  have hf_zero : f 0 = 0 := by simp [f, cobbDouglas_apply]
  have hf_conc : ConcaveOn ℝ (Set.Ici 0) f := by
    refine (strictConcaveOn_of_deriv2_neg (convex_Ici (0 : ℝ)) hf_cont fun k hk ↦ ?_).concaveOn
    rw [interior_Ici] at hk
    have hd1 : deriv f =ᶠ[𝓝 k] fun x ↦ (1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1) := by
      filter_upwards [Ioi_mem_nhds hk] with x hx
      rw [hf_eq]; exact (Real.hasDerivAt_rpow_const (.inl hx.ne')).deriv
    change deriv (deriv f) k < 0
    rw [(((Real.hasDerivAt_rpow_const (.inl hk.ne')).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      hd1).deriv]
    exact mul_neg_of_pos_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hk _))
  have hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0) := by
    let f' : ℝ → ℝ →L[ℝ] ℝ := fun k ↦
      ((1 / 2 : ℝ) * k ^ ((1 / 2 : ℝ) - 1)) • ContinuousLinearMap.id ℝ ℝ
    refine (contDiffOn_one_and_locallyLipschitzOn_of_hasFDerivAt_continuousOn (f' := f')
      isOpen_Ioi (fun k hk ↦ ?_) ((continuousOn_const.mul (ContinuousOn.rpow_const
        continuousOn_id fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ .inl hx.ne')).smul
          continuousOn_const)).1
    rw [hf_eq]
    convert (Real.hasDerivAt_rpow_const (.inl hk.ne')).hasFDerivAt using 1; ext; simp [f']
  have hf_lim : Filter.limsup (fun k : ℝ ↦ ((f k / k : ℝ) : EReal)) atTop < (d : EReal) := by
    have h0 : Tendsto (fun k : ℝ ↦ f k / k) atTop (𝓝 0) := by
      refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun k hk ↦ ?_)
      simp only [f, cobbDouglas_apply]
      rw [show k ^ (1 / 2 : ℝ) / k = k ^ ((1 / 2 : ℝ) - 1) by
        rw [sub_eq_add_neg, Real.rpow_add hk, Real.rpow_neg_one, div_eq_mul_inv]]; norm_num
    have h0E : Tendsto (fun k : ℝ ↦ ((f k / k : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto 0).comp h0
    rw [h0E.limsup_eq, EReal.coe_lt_coe_iff]
    norm_num [d]
  have hf_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, d * k < f k := by
    refine ⟨1, zero_lt_one, fun k ⟨hk₀, hk₁⟩ ↦ ?_⟩
    have hk_le : k ≤ k ^ (1 / 2 : ℝ) := by
      calc k = (k ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast k 2, ← Real.rpow_mul hk₀.le]; norm_num
        _ ≤ k ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg k) (by nlinarith) (by norm_num)
    simp only [f, cobbDouglas_apply, d]; linarith
  exact ⟨⟨hδ₀, hδ₁, hd₀, hd₁⟩, hu_top, hu_cont, hu_smono, hu_conc, hu_sconc, hu_c1, hu0,
    hf_cont, hf_mono, hf_zero, hf_conc, hf_c1, hf_lim, hf_gt,
    rck_smooth_concave_of_f_satisfies_benveniste_scheinkman_and_clarke hδ₀ hδ₁ hd₀ hd₁ hu_top
      hu_cont hu_smono hu_conc hu_sconc hu_c1 (Or.inl hu0) hf_cont hf_mono hf_zero hf_conc
      hf_c1 hf_lim hf_gt⟩

end ConcaveRCKEnvelope

end DynamicProgramming

end

end Papers.arxiv_2509_17103
