module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Extension of a problem of Euler in Lorentz-Minkowski plane", arXiv:2508.17314
   (arXiv:2508.17314v1), https://arxiv.org/abs/2508.17314,
   DOI: https://doi.org/10.1016/j.exmath.2026.125811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17314.EnergyMaximization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Origin-Crossing Energy Maximization and Divergence in the Lorentz--Minkowski Plane

Complete formalization of origin-crossing collinear energy maximization and non-existence of
maximizers (`arXiv:2508.17314v1`, Section 5, Theorem 5.2) under standard Lean axioms, for collinear
pairs $P_1, P_2 \in \mathcal{C}^+$ with $0 \in S_{12}$:
- **Integrable regime ($\alpha > -1$, Theorem 5.2(1))**: both $S_{12}$ and every $C^1$ spacelike
  curve $\gamma : [a, b] \to \mathbb{L}^2$ joining $P_1$ to $P_2$ have finite $\alpha$-energy,
  $E_\alpha[\gamma] \le E_\alpha[S_{12}]$, with equality iff $\gamma([a, b]) = S_{12}$.
- **Divergent / unbounded regime ($\alpha \le -1$, Theorem 5.2(2))**: $E_\alpha[S_{12}] = \infty$;
  for $-2 < \alpha \le -1$, smooth ($C^\infty$) spacelike curves attain arbitrarily large finite
  $\alpha$-energy; for $\alpha \le -2$, every $C^1$ spacelike curve has $E_\alpha[\gamma] = \infty$;
  hence no finite-energy $C^1$ spacelike curve maximizes $E_\alpha$.

## Main declarations

- `Papers.arxiv_2508_17314.lorentzAlphaEnergy_segmentCurve_pos_neg`,
  `Papers.arxiv_2508_17314.lorentzAlphaEnergy_le_segmentCurve_of_zero_mem`,
  `Papers.arxiv_2508_17314.lorentzAlphaEnergyENNReal_segmentCurve_eq_top_of_zero_mem`,
  `Papers.arxiv_2508_17314.lorentzAlphaEnergyENNReal_eq_top_of_le_neg_two`,
  `Papers.arxiv_2508_17314.exists_smooth_spacelike_gt_of_zero_mem`,
  `Papers.arxiv_2508_17314.not_exists_finite_maximizer_of_zero_mem`,
  `Papers.arxiv_2508_17314.exists_originCrossing_witness`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`),
  Section 5 (Theorem 5.2, lines 612--628).

## Formalization Notes

None (in the divergent regime $\alpha \le -1$, both $E_\alpha[S_{12}] = \infty$ and the
non-existence of finite-energy maximizers are formalized explicitly).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_17314

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Topology

/-! ### 1. Odd Power Primitive & Improper FTC Engine for $\alpha > -1$ -/

private def oddPowerPrim (α x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (α + 1) / (α + 1) else -((-x) ^ (α + 1) / (α + 1))

private theorem continuous_oddPowerPrim {α : ℝ} (hα : -1 < α) : Continuous (oddPowerPrim α) := by
  have hpos : 0 < α + 1 := by linarith
  refine Continuous.if_le ((continuous_id.rpow_const fun _ ↦ Or.inr hpos.le).div_const (α + 1))
    (((continuous_neg.rpow_const fun _ ↦ Or.inr hpos.le).div_const (α + 1)).neg)
    continuous_const continuous_id fun x hx ↦ ?_
  subst hx; simp [Real.zero_rpow hpos.ne']

private theorem hasDerivAt_oddPowerPrim {α x : ℝ} (hx : x ≠ 0) (hα : -1 < α) :
    HasDerivAt (oddPowerPrim α) (|x| ^ α) x := by
  have hα1 : α + 1 ≠ 0 := by linarith
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have h_eq : oddPowerPrim α =ᶠ[𝓝 x] fun y ↦ -((-y) ^ (α + 1) / (α + 1)) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact ite_eq_right_iff.mpr fun hge ↦ (not_lt_of_ge hge hy).elim
    have hd : HasDerivAt (fun y : ℝ ↦ -((-y) ^ (α + 1) / (α + 1))) ((-x) ^ α) x :=
      ((((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl (neg_ne_zero.mpr hx))).comp x
        (hasDerivAt_id x).neg).div_const (α + 1)).neg).congr_deriv
        (by rw [add_sub_cancel_right]; field_simp [hα1])
    exact (hd.congr_of_eventuallyEq h_eq).congr_deriv (by rw [abs_of_neg hlt])
  · exact (hx rfl).elim
  · have h_eq : oddPowerPrim α =ᶠ[𝓝 x] fun y ↦ y ^ (α + 1) / (α + 1) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hy.le).elim
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ (α + 1) / (α + 1)) (x ^ α) x :=
      ((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hx)).div_const (α + 1)).congr_deriv
        (by rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hα1])
    exact (hd.congr_of_eventuallyEq h_eq).congr_deriv (by rw [abs_of_pos hgt])

private theorem strictMono_oddPowerPrim {α : ℝ} (hα : -1 < α) : StrictMono (oddPowerPrim α) := by
  have hm_pos : StrictMonoOn (oddPowerPrim α) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_oddPowerPrim hα).continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hasDerivAt_oddPowerPrim hx.ne' hα).deriv]
      exact Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') α
  have hm_neg : StrictMonoOn (oddPowerPrim α) (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) (continuous_oddPowerPrim hα).continuousOn fun x hx ↦ by
      rw [interior_Iic] at hx; rw [(hasDerivAt_oddPowerPrim hx.ne hα).deriv]
      exact Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) α
  intro x y hxy; rcases lt_or_ge x 0 with hx | hx
  · rcases le_or_gt y 0 with hy | hy
    · exact hm_neg hx.le hy hxy
    · exact (hm_neg hx.le le_rfl hx).trans (hm_pos le_rfl hy.le hy)
  · exact hm_pos hx (hx.trans hxy.le) hxy

private theorem integral_and_integrableOn_no_zero {α a b p q : ℝ} (hα : -1 < α)
    (hab : a < b) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p ≤ q) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hneg : ∀ s ∈ Icc a b, derivWithin f (Icc a b) s < 0)
    (hno0 : ∀ s ∈ Ioo p q, f s ≠ 0) :
    IntegrableOn (fun s ↦ |f s| ^ α * |derivWithin f (Icc a b) s|) (Icc p q) ∧
      ∫ s in p..q, |f s| ^ α * |derivWithin f (Icc a b) s| =
        oddPowerPrim α (f p) - oddPowerPrim α (f q) := by
  let F := fun s ↦ -oddPowerPrim α (f s)
  have hF_cont : ContinuousOn F (Icc p q) := ((continuous_oddPowerPrim hα).comp_continuousOn
    (hf.continuousOn.mono (Icc_subset_Icc hp.1 hq.2))).neg
  have hd : ∀ s ∈ Ioo p q, HasDerivAt F (|f s| ^ α * |derivWithin f (Icc a b) s|) s :=
    fun s hs ↦ by
      have hs_ab : s ∈ Ioo a b := ⟨lt_of_le_of_lt hp.1 hs.1, lt_of_lt_of_le hs.2 hq.2⟩
      have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs_ab
      have hdiff := ((hf.differentiableOn (by simp)) s hs_cc).differentiableAt
        (Icc_mem_nhds hs_ab.1 hs_ab.2)
      have hdf : HasDerivAt f (derivWithin f (Icc a b) s) s := by
        rw [hdiff.derivWithin (uniqueDiffOn_Icc hab s hs_cc)]; exact hdiff.hasDerivAt
      exact (((hasDerivAt_oddPowerPrim (hno0 s hs) hα).comp s hdf).neg).congr_deriv
        (by rw [abs_of_neg (hneg s hs_cc)]; ring)
  have hnn : ∀ s ∈ Ioo p q, 0 ≤ |f s| ^ α * |derivWithin f (Icc a b) s| :=
    fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) α) (abs_nonneg _)
  refine ⟨by rw [integrableOn_Icc_iff_integrableOn_Ioc]
             exact _root_.intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hd hnn, ?_⟩
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hpq hF_cont hd hnn]
  dsimp [F]; ring

private theorem integral_and_integrableOn_anti {α a b : ℝ} (hα : -1 < α) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hneg : ∀ s ∈ Icc a b, derivWithin f (Icc a b) s < 0) :
    IntegrableOn (fun s ↦ |f s| ^ α * |derivWithin f (Icc a b) s|) (Icc a b) ∧
      ∀ t ∈ Icc a b, ∫ s in a..t, |f s| ^ α * |derivWithin f (Icc a b) s| =
        oddPowerPrim α (f a) - oddPowerPrim α (f t) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩; have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hanti : StrictAntiOn f (Icc a b) := strictAntiOn_of_derivWithin_neg hab hf hneg
  have hstep : ∀ t ∈ Icc a b,
      IntegrableOn (fun s ↦ |f s| ^ α * |derivWithin f (Icc a b) s|) (Icc a t) ∧
        ∫ s in a..t, |f s| ^ α * |derivWithin f (Icc a b) s| =
          oddPowerPrim α (f a) - oddPowerPrim α (f t) := fun t ht ↦ by
    by_cases h0 : ∃ s₀ ∈ Ioo a t, f s₀ = 0
    · obtain ⟨s₀, hs₀, hfs₀⟩ := h0
      have hs₀_ab : s₀ ∈ Icc a b := ⟨hs₀.1.le, hs₀.2.le.trans ht.2⟩
      have h1 := integral_and_integrableOn_no_zero hα hab ha hs₀_ab hs₀.1.le hf hneg
        fun s hs ↦ (hfs₀ ▸ hanti ⟨hs.1.le, hs.2.le.trans hs₀_ab.2⟩ hs₀_ab hs.2).ne'
      have h2 := integral_and_integrableOn_no_zero hα hab hs₀_ab ht hs₀.2.le hf hneg
        fun s hs ↦ (hfs₀ ▸ hanti hs₀_ab ⟨hs₀.1.le.trans hs.1.le, hs.2.le.trans ht.2⟩ hs.1).ne
      refine ⟨(Icc_union_Icc_eq_Icc hs₀.1.le hs₀.2.le) ▸ h1.1.union h2.1, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs₀.1.le).mpr h1.1)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs₀.2.le).mpr h2.1), h1.2, h2.2]; ring
    · exact integral_and_integrableOn_no_zero hα hab ha ht ht.1 hf hneg
        fun s hs hfs ↦ h0 ⟨s, hs, hfs⟩
  exact ⟨(hstep b hb).1, fun t ht ↦ (hstep t ht).2⟩

private theorem aestronglyMeasurable_lorentzAlphaEnergyDensity (α : ℝ) {a b : ℝ} (hab : a < b)
    {γ : ℝ → ℝ × ℝ} (hc1 : ContDiffOn ℝ 1 γ (Icc a b)) :
    AEStronglyMeasurable (fun t ↦ lorentzAlphaEnergyDensity α (γ t) (derivWithin γ (Icc a b) t))
      (volume.restrict (Icc a b)) := by
  have hm1 := ((continuous_abs.comp_continuousOn (continuous_lorentzPlaneQuad.comp_continuousOn
    hc1.continuousOn)).aemeasurable (μ := volume) measurableSet_Icc).pow_const (α / 2)
  have hm2 := (Real.continuous_sqrt.comp_continuousOn
    (continuous_lorentzPlaneQuad.comp_continuousOn
      (hc1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl))).aemeasurable (μ := volume)
        measurableSet_Icc
  exact (hm1.mul hm2).aestronglyMeasurable.congr
    (Eventually.of_forall fun _ ↦ (lorentzAlphaEnergyDensity_apply α _ _).symm)

private theorem null_anti_and_zeros_opposite_axis {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hab : a < b) {γ : ℝ → ℝ × ℝ} (hγ : IsSpacelikeC1On a b γ)
    (hγa : γ a = (r₁, 0)) (hγb : γ b = (-r₂, 0)) :
    ContDiffOn ℝ 1 (nullPlus ∘ γ) (Icc a b) ∧ ContDiffOn ℝ 1 (nullMinus ∘ γ) (Icc a b) ∧
      (∀ t ∈ Icc a b, derivWithin (nullPlus ∘ γ) (Icc a b) t < 0 ∧
        derivWithin (nullMinus ∘ γ) (Icc a b) t < 0) ∧
      StrictAntiOn (nullPlus ∘ γ) (Icc a b) ∧ StrictAntiOn (nullMinus ∘ γ) (Icc a b) ∧
      (∃ tu ∈ Icc a b, (nullPlus ∘ γ) tu = 0) ∧ (∃ tv ∈ Icc a b, (nullMinus ∘ γ) tv = 0) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩; have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rcases isSpacelikeC1On_iff.mp hγ with ⟨hc1, _⟩
  let u := nullPlus ∘ γ; let v := nullMinus ∘ γ
  have hc1_u : ContDiffOn ℝ 1 u (Icc a b) :=
    nullPlus.toContinuousLinearMap.contDiff.comp_contDiffOn hc1
  have hc1_v : ContDiffOn ℝ 1 v (Icc a b) :=
    nullMinus.toContinuousLinearMap.contDiff.comp_contDiffOn hc1
  have hua : u a = r₁ := by simp [u, hγa]
  have hub : u b = -r₂ := by simp [u, hγb]
  have hneg : ∀ t ∈ Icc a b, derivWithin u (Icc a b) t < 0 ∧ derivWithin v (Icc a b) t < 0 := by
    rcases null_deriv_same_strict_sign hab hγ with hpos | hneg'
    · have hmu := (strictMonoOn_of_derivWithin_pos hab hc1_u fun s hs ↦ (hpos s hs).1).monotoneOn
      linarith [hua ▸ hub ▸ hmu ha hb hab.le]
    · exact hneg'
  have hz : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 1 f (Icc a b) → f a = r₁ → f b = -r₂ →
      ∃ t ∈ Icc a b, f t = 0 := fun hf hfa hfb ↦ by
    obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc (uIcc_of_le hab.le ▸ hf.continuousOn)
      (by rw [hfa, hfb, uIcc_of_ge (by linarith)]; exact ⟨by linarith, hr₁.le⟩)
    exact ⟨t, uIcc_of_le hab.le ▸ ht, ht0⟩
  exact ⟨hc1_u, hc1_v, hneg, strictAntiOn_of_derivWithin_neg hab hc1_u fun s hs ↦ (hneg s hs).1,
    strictAntiOn_of_derivWithin_neg hab hc1_v fun s hs ↦ (hneg s hs).2,
    hz hc1_u hua hub, hz hc1_v (by simp [hγa]) (by simp [hγb])⟩

private theorem exists_opposite_isometry {P₁ P₂ : ℝ × ℝ} (hP₁ : P₁ ∈ posLorentzCone)
    (hP₂ : P₂ ∈ posLorentzCone) (hcol : Collinear ℝ ({0, P₁, P₂} : Set (ℝ × ℝ)))
    (h0 : (0 : ℝ × ℝ) ∈ segment ℝ P₁ P₂) :
    ∃ (r₁ r₂ : ℝ) (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)), 0 < r₁ ∧ 0 < r₂ ∧
      TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧
      L P₁ = (r₁, 0) ∧ L P₂ = (-r₂, 0) := by
  obtain ⟨c, hc, hP₂_eq⟩ := (zero_mem_segment_iff_exists_neg_smul hP₁ hP₂ hcol).mp h0
  obtain ⟨L, hL_iso, hLP₁⟩ := exists_isIsometry_apply_eq_sqrt_zero hP₁
  have hr₁ : 0 < Real.sqrt (lorentzPlaneQuad P₁) :=
    Real.sqrt_pos.mpr (mem_posLorentzCone_iff.mp hP₁)
  refine ⟨_, c * Real.sqrt (lorentzPlaneQuad P₁), L, hr₁, mul_pos hc hr₁, hL_iso, hLP₁, ?_⟩
  rw [hP₂_eq, map_smul, hLP₁]; ext <;> simp

/-! ### 2. Integrable Origin-Crossing Energy Maximization ($\alpha > -1$) -/

private theorem max_energy_opposite_axis_raw {α r₁ r₂ a b : ℝ} (hα : -1 < α)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hab : a < b) {γ : ℝ → ℝ × ℝ}
    (hγ : IsSpacelikeC1On a b γ) (hγa : γ a = (r₁, 0)) (hγb : γ b = (-r₂, 0)) :
    IntegrableOn (fun t ↦ lorentzAlphaEnergyDensity α (γ t) (derivWithin γ (Icc a b) t))
        (Icc a b) ∧
      lorentzAlphaEnergy α a b γ ≤ (r₁ ^ (α + 1) + r₂ ^ (α + 1)) / (α + 1) ∧
      (lorentzAlphaEnergy α a b γ = (r₁ ^ (α + 1) + r₂ ^ (α + 1)) / (α + 1) ↔
        γ '' Icc a b = segment ℝ (r₁, 0) (-r₂, 0)) := by
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rcases isSpacelikeC1On_iff.mp hγ with ⟨hc1, hvel⟩
  set u := nullPlus ∘ γ; set v := nullMinus ∘ γ
  obtain ⟨hc1_u, hc1_v, hneg_uv, hu_anti, hv_anti, ⟨tu, htu_mem, htu_zero⟩,
    ⟨tv, htv_mem, htv_zero⟩⟩ := null_anti_and_zeros_opposite_axis hr₁ hr₂ hab hγ hγa hγb
  obtain ⟨hu_int, hu_val⟩ := integral_and_integrableOn_anti hα hab hc1_u fun s hs ↦ (hneg_uv s hs).1
  obtain ⟨hv_int, hv_val⟩ := integral_and_integrableOn_anti hα hab hc1_v fun s hs ↦ (hneg_uv s hs).2
  let u' := derivWithin u (Icc a b); let v' := derivWithin v (Icc a b)
  let F := fun t ↦ lorentzAlphaEnergyDensity α (γ t) (derivWithin γ (Icc a b) t)
  let G := fun t ↦ (|u t| ^ α * |u' t| + |v t| ^ α * |v' t|) / 2
  have hG_int : IntegrableOn G (Icc a b) := (hu_int.add hv_int).div_const 2
  have hFG_off : ∀ t ∈ Icc a b, t ≠ tu → t ≠ tv → F t ≤ G t ∧
      (F t = G t ↔ |u t| ^ α * |u' t| = |v t| ^ α * |v' t|) := fun t ht htu htv ↦ by
    obtain ⟨hu'_eq, hv'_eq⟩ := derivWithin_null_coords hab hc1 ht
    simpa [F, G, u, v, u', v', hu'_eq, hv'_eq] using lorentzAlphaEnergyDensity_le_null_amgm α
      (fun h0 ↦ htu (hu_anti.injOn ht htu_mem (h0.trans htu_zero.symm)))
      (fun h0 ↦ htv (hv_anti.injOn ht htv_mem (h0.trans htv_zero.symm))) (hvel t ht)
  have hae_off : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Icc a b ∧ t ≠ tu ∧ t ≠ tv := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (compl_mem_ae_iff.mpr
      ((Set.toFinite ({tu, tv} : Set ℝ)).countable.measure_zero volume))] with t ht hnot
    exact ⟨ht, fun h1 ↦ hnot (by simp [h1]), fun h2 ↦ hnot (by simp [h2])⟩
  have hae_le : F ≤ᵐ[volume.restrict (Icc a b)] G := by
    filter_upwards [hae_off] with t ⟨ht, h1, h2⟩; exact (hFG_off t ht h1 h2).1
  have hF_int : IntegrableOn F (Icc a b) :=
    hG_int.mono' (aestronglyMeasurable_lorentzAlphaEnergyDensity α hab hc1) (by
      filter_upwards [hae_le] with t hle
      rwa [Real.norm_of_nonneg (lorentzAlphaEnergyDensity_nonneg α _ _)])
  have hprim_diff : oddPowerPrim α r₁ - oddPowerPrim α (-r₂) =
      (r₁ ^ (α + 1) + r₂ ^ (α + 1)) / (α + 1) := by
    unfold oddPowerPrim; rw [ite_eq_left_iff.mpr fun h ↦ (h hr₁.le).elim,
      ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge h (neg_lt_zero.mpr hr₂)).elim, neg_neg]; ring
  have hint_G_eq : ∫ t in a..b, G t = (r₁ ^ (α + 1) + r₂ ^ (α + 1)) / (α + 1) := by
    dsimp [G]; rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hu_int)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hv_int),
      hu_val b hb, hv_val b hb, show (nullPlus ∘ γ) a = r₁ by simp [hγa],
      show (nullPlus ∘ γ) b = -r₂ by simp [hγb], show (nullMinus ∘ γ) a = r₁ by simp [hγa],
      show (nullMinus ∘ γ) b = -r₂ by simp [hγb], hprim_diff]; ring
  have hle_energy : lorentzAlphaEnergy α a b γ ≤ (r₁ ^ (α + 1) + r₂ ^ (α + 1)) / (α + 1) := by
    rw [lorentzAlphaEnergy_apply, integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
      ← hint_G_eq, integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    exact integral_mono_ae hF_int hG_int hae_le
  refine ⟨hF_int, hle_energy, ⟨fun heq_E ↦ ?_, fun himg ↦ ?_⟩⟩
  · have hae_eq : F =ᵐ[volume.restrict (Icc a b)] G :=
      (MeasureTheory.integral_eq_iff_of_ae_le hF_int hG_int hae_le).mp
        (by rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← integral_of_le hab.le,
          ← integral_of_le hab.le, ← lorentzAlphaEnergy_apply, heq_E, hint_G_eq])
    rw [← hγa, ← hγb]; refine image_eq_segment_of_snd_eq_zero hab hγ fun t ht ↦ ?_
    have hae_sub := ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl) (hae_eq.and hae_off)
    have h_eq : ∫ s in a..t, |u s| ^ α * |u' s| = ∫ s in a..t, |v s| ^ α * |v' s| := by
      rw [integral_of_le ht.1, integral_of_le ht.1]; refine integral_congr_ae ?_
      filter_upwards [hae_sub] with s ⟨hFG_s, hs_cc, hs1, hs2⟩
      exact (hFG_off s hs_cc hs1 hs2).2.mp hFG_s
    rw [hu_val t ht, hv_val t ht, show (nullPlus ∘ γ) a = r₁ by simp [hγa],
      show (nullMinus ∘ γ) a = r₁ by simp [hγa], sub_right_inj] at h_eq
    have huv_eq := (strictMono_oddPowerPrim hα).injective h_eq
    dsimp [u, v] at huv_eq; rw [nullPlus_apply, nullMinus_apply] at huv_eq; linarith
  · have huv_eq : ∀ t ∈ Icc a b, u t = v t := fun t ht ↦ by
      have hmem : γ t ∈ segmentCurve (r₁, 0) (-r₂, 0) '' Icc 0 1 := by
        rw [image_segmentCurve_Icc, ← himg]; exact ⟨t, ht, rfl⟩
      rcases hmem with ⟨θ, _, hθ⟩
      dsimp [u, v, Function.comp]; rw [← hθ, segmentCurve_apply]; simp
    rw [lorentzAlphaEnergy_apply, integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
      ← hint_G_eq, integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_; filter_upwards [hae_off] with t ⟨ht, h1, h2⟩
    exact (hFG_off t ht h1 h2).2.mpr (by
      rw [huv_eq t ht, show u' t = v' t from derivWithin_congr huv_eq (huv_eq t ht)])

/-- Closed-form energy of the origin-crossing segment joining $(r_1, 0)$ to $(-r_2, 0)$ for
$\alpha > -1$ ($0 < r_1, 0 < r_2$). -/
theorem lorentzAlphaEnergy_segmentCurve_pos_neg {α r₁ r₂ : ℝ} (hα : -1 < α)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    IntegrableOn (fun t ↦ lorentzAlphaEnergyDensity α (segmentCurve (r₁, 0) (-r₂, 0) t)
        (derivWithin (segmentCurve (r₁, 0) (-r₂, 0)) (Icc 0 1) t)) (Icc 0 1) ∧
      lorentzAlphaEnergy α 0 1 (segmentCurve (r₁, 0) (-r₂, 0)) =
        (r₁ ^ (α + 1) + r₂ ^ (α + 1)) / (α + 1) := by
  have hsp : IsSpacelikeC1On 0 1 (segmentCurve (r₁, 0) (-r₂, 0)) := isSpacelikeC1On_segmentCurve
    (by rw [lorentzPlaneQuad_apply]; simpa using sq_pos_of_ne_zero (by linarith : -r₂ - r₁ ≠ 0))
  obtain ⟨hint, _, heq_iff⟩ := max_energy_opposite_axis_raw hα hr₁ hr₂ zero_lt_one hsp
    (segmentCurve_zero _ _) (segmentCurve_one _ _)
  exact ⟨hint, heq_iff.mpr (image_segmentCurve_Icc _ _)⟩

/-- Origin-crossing collinear energy maximization in the integrable regime $\alpha > -1$: for
$P_1, P_2 \in \mathcal{C}^+$ collinear with $0$ and $0 \in S_{12}$, both the segment $S_{12}$ and
every $C^1$ spacelike curve $\gamma : [a, b] \to \mathbb{L}^2$ joining $P_1$ to $P_2$ have finite
$\alpha$-energy, $E_\alpha[\gamma] \le E_\alpha[S_{12}]$, and equality holds if and only if
$\gamma([a, b]) = S_{12}$. -/
theorem lorentzAlphaEnergy_le_segmentCurve_of_zero_mem {α : ℝ} (hα : -1 < α) {P₁ P₂ : ℝ × ℝ}
    (hP₁ : P₁ ∈ posLorentzCone) (hP₂ : P₂ ∈ posLorentzCone)
    (hcol : Collinear ℝ ({0, P₁, P₂} : Set (ℝ × ℝ))) (h0 : (0 : ℝ × ℝ) ∈ segment ℝ P₁ P₂)
    {a b : ℝ} (hab : a < b) {γ : ℝ → ℝ × ℝ} (hγ : IsSpacelikeC1On a b γ)
    (hγa : γ a = P₁) (hγb : γ b = P₂) :
    lorentzAlphaEnergyENNReal α 0 1 (segmentCurve P₁ P₂) < ⊤ ∧
      lorentzAlphaEnergyENNReal α a b γ < ⊤ ∧
      lorentzAlphaEnergy α a b γ ≤ lorentzAlphaEnergy α 0 1 (segmentCurve P₁ P₂) ∧
      lorentzAlphaEnergyENNReal α a b γ ≤
        lorentzAlphaEnergyENNReal α 0 1 (segmentCurve P₁ P₂) ∧
      (lorentzAlphaEnergy α a b γ = lorentzAlphaEnergy α 0 1 (segmentCurve P₁ P₂) ↔
        γ '' Icc a b = segment ℝ P₁ P₂) := by
  obtain ⟨r₁, r₂, L, hr₁, hr₂, hL_iso, hLP₁, hLP₂⟩ := exists_opposite_isometry hP₁ hP₂ hcol h0
  let M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := L.toLinearMap
  obtain ⟨hint_L, hle_raw, heq_iff_raw⟩ := max_energy_opposite_axis_raw hα hr₁ hr₂ hab
    (hγ.map_isIsometry hab hL_iso) (by simp [hγa, hLP₁]) (by simp [hγb, hLP₂])
  obtain ⟨hint_seg_L, hseg_val⟩ := lorentzAlphaEnergy_segmentCurve_pos_neg hα hr₁ hr₂
  rcases isSpacelikeC1On_iff.mp hγ with ⟨hc1, _⟩
  have hE_γ := lorentzAlphaEnergy_map_isIsometry α hab hc1 hL_iso
  have hENN_γ := lorentzAlphaEnergyENNReal_map_isIsometry α hab hc1 hL_iso
  have hseg_comp : (M ∘ segmentCurve P₁ P₂) = segmentCurve (r₁, 0) (-r₂, 0) :=
    hLP₁ ▸ hLP₂ ▸ linearEquiv_comp_segmentCurve L P₁ P₂
  have hc1_seg := (contDiff_segmentCurve P₁ P₂).contDiffOn (s := Icc 0 1) (n := 1)
  have hE_seg := hseg_comp ▸ lorentzAlphaEnergy_map_isIsometry α zero_lt_one hc1_seg hL_iso
  have hENN_seg := hseg_comp ▸ lorentzAlphaEnergyENNReal_map_isIsometry α zero_lt_one hc1_seg hL_iso
  obtain ⟨hENN_L_eq, hENN_L_lt⟩ := lorentzAlphaEnergyENNReal_eq_ofReal_and_lt_top hab.le hint_L
  obtain ⟨hENN_seg_eq, hENN_seg_lt⟩ :=
    lorentzAlphaEnergyENNReal_eq_ofReal_and_lt_top zero_le_one hint_seg_L
  refine ⟨hENN_seg ▸ hENN_seg_lt, hENN_γ ▸ hENN_L_lt, by rwa [← hE_γ, ← hE_seg, hseg_val], ?_, ?_⟩
  · rw [← hENN_γ, ← hENN_seg, hENN_L_eq, hENN_seg_eq, hseg_val]
    exact ENNReal.ofReal_le_ofReal hle_raw
  · rw [← hE_γ, ← hE_seg, hseg_val, heq_iff_raw, show (M ∘ γ) = (L ∘ γ) from rfl, ← hLP₁, ← hLP₂,
      image_eq_segment_iff_linearEquiv]

/-! ### 3. Divergent & Unbounded Regimes ($\alpha \le -1$) -/

private theorem log_blowup_lintegral {a b t₀ η c : ℝ} (hab : a ≤ t₀) (ht₀η : 0 < η)
    (hη_le : t₀ + η ≤ b) (hc : 0 < c) {g : ℝ → ℝ}
    (hg : ∀ δ, 0 < δ → δ < η → ∀ t ∈ Icc (t₀ + δ) (t₀ + η), c * (t - t₀)⁻¹ ≤ g t) :
    ∫⁻ t in Icc a b, ENNReal.ofReal (g t) = ⊤ := by
  by_contra hne_top
  set T := (∫⁻ t in Icc a b, ENNReal.ofReal (g t)).toReal; set K := max 1 (T / c + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ := η * Real.exp (-K); have hδ_pos : 0 < δ := mul_pos ht₀η (Real.exp_pos _)
  have hδ_lt : δ < η :=
    mul_lt_of_lt_one_right ht₀η (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hK_pos))
  have hint : IntegrableOn (fun t ↦ c * (t - t₀)⁻¹) (Icc (t₀ + δ) (t₀ + η)) :=
    (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun t ht h0 ↦ by change t - t₀ = 0 at h0; linarith [ht.1])).integrableOn_compact isCompact_Icc
  have hval : ∫ t in (t₀ + δ)..(t₀ + η), c * (t - t₀)⁻¹ = c * K := by
    let F := fun t ↦ c * Real.log (t - t₀)
    have hFc : ContinuousOn F (Icc (t₀ + δ) (t₀ + η)) :=
      continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).log
        fun t ht h0 ↦ by change t - t₀ = 0 at h0; linarith [ht.1])
    have hd : ∀ t ∈ Ioo (t₀ + δ) (t₀ + η), HasDerivAt F (c * (t - t₀)⁻¹) t := fun t ht ↦
      ((((hasDerivAt_id t).sub_const t₀).log (by linarith [ht.1] : t - t₀ ≠ 0)).const_mul
        c).congr_deriv (by simp)
    have hnn : ∀ t ∈ Ioo (t₀ + δ) (t₀ + η), 0 ≤ c * (t - t₀)⁻¹ :=
      fun _ ht ↦ mul_nonneg hc.le (inv_nonneg.mpr (by linarith [ht.1]))
    rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
      (by linarith) hFc hd hnn]; dsimp [F, δ]
    rw [add_sub_cancel_left, add_sub_cancel_left, Real.log_mul ht₀η.ne' (Real.exp_pos _).ne',
      Real.log_exp]; ring
  have hle_enn : ENNReal.ofReal (c * K) ≤ ∫⁻ t in Icc a b, ENNReal.ofReal (g t) := by
    rw [← hval, integral_of_le (by linarith : t₀ + δ ≤ t₀ + η), ← integral_Icc_eq_integral_Ioc,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_iff' measurableSet_Icc |>.mpr
          (Eventually.of_forall fun _ ht ↦ mul_nonneg hc.le (inv_nonneg.mpr (by linarith [ht.1]))))]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono_set (Icc_subset_Icc (by linarith) hη_le))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ENNReal.ofReal_le_ofReal (hg δ hδ_pos hδ_lt t ht)
  have hle_real : c * K ≤ T :=
    ENNReal.toReal_ofReal (mul_nonneg hc.le hK_pos.le) ▸ ENNReal.toReal_mono hne_top hle_enn
  have hgt : T / c + 1 ≤ K := le_max_right _ _
  have h1 := mul_le_mul_of_nonneg_left hgt hc.le; field_simp [hc.ne'] at h1; linarith

/-- For $\alpha \le -1$ and collinear $P_1, P_2 \in \mathcal{C}^+$ with $0 \in S_{12}$, the
segment $S_{12}$ has infinite Lorentzian $\alpha$-energy: $E_\alpha[S_{12}] = \infty$. -/
theorem lorentzAlphaEnergyENNReal_segmentCurve_eq_top_of_zero_mem {α : ℝ} (hα : α ≤ -1)
    {P₁ P₂ : ℝ × ℝ} (hP₁ : P₁ ∈ posLorentzCone) (hP₂ : P₂ ∈ posLorentzCone)
    (hcol : Collinear ℝ ({0, P₁, P₂} : Set (ℝ × ℝ))) (h0 : (0 : ℝ × ℝ) ∈ segment ℝ P₁ P₂) :
    lorentzAlphaEnergyENNReal α 0 1 (segmentCurve P₁ P₂) = ⊤ := by
  obtain ⟨r₁, r₂, L, hr₁, hr₂, hL_iso, hLP₁, hLP₂⟩ := exists_opposite_isometry hP₁ hP₂ hcol h0
  have hc1_seg := (contDiff_segmentCurve P₁ P₂).contDiffOn (s := Icc 0 1) (n := 1)
  rw [← lorentzAlphaEnergyENNReal_map_isIsometry α zero_lt_one hc1_seg hL_iso,
    show (L.toLinearMap ∘ segmentCurve P₁ P₂) = segmentCurve (r₁, 0) (-r₂, 0) from
      hLP₁ ▸ hLP₂ ▸ linearEquiv_comp_segmentCurve L P₁ P₂, lorentzAlphaEnergyENNReal_apply]
  set S := r₁ + r₂; have hS : 0 < S := by positivity
  let t₀ := r₁ / S; let η := min 1 (r₂ / S)
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hr₂ hS)
  have hη_le1 : t₀ + η ≤ 1 := by
    have hsum : t₀ + r₂ / S = 1 := by dsimp [t₀, S]; field_simp [hS.ne']
    linarith [min_le_right 1 (r₂ / S)]
  refine log_blowup_lintegral (by positivity : 0 ≤ t₀) hη_pos hη_le1
    (mul_pos (Real.rpow_pos_of_pos hS α) hS) fun _ _ _ t ht ↦ ?_
  have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, div_pos hr₁ hS], ht.2.trans hη_le1⟩
  have hdt : 0 < t - t₀ := by linarith [ht.1]
  have hSdt_pos : 0 < S * (t - t₀) := mul_pos hS hdt
  have hpt : segmentCurve (r₁, 0) (-r₂, 0) t = (-S * (t - t₀), 0) := by
    rw [segmentCurve_apply]; ext; · simp [t₀, S]; field_simp [hS.ne']; ring
    · simp
  have hmul2 : ((2 : ℕ) : ℝ) * (α / 2) = α := by norm_num; linarith
  have hquad_pt : |lorentzPlaneQuad (segmentCurve (r₁, 0) (-r₂, 0) t)| ^ (α / 2) =
      S ^ α * (t - t₀) ^ α := by
    rw [hpt, lorentzPlaneQuad_apply, show (-S * (t - t₀)) ^ 2 - (0 : ℝ) ^ 2 = (S * (t - t₀)) ^ 2
      by ring, abs_of_pos (sq_pos_of_pos hSdt_pos), ← Real.rpow_natCast (S * (t - t₀)) 2,
      ← Real.rpow_mul hSdt_pos.le, hmul2, Real.mul_rpow hS.le hdt.le]
  have hquad_vel : Real.sqrt (lorentzPlaneQuad
      (derivWithin (segmentCurve (r₁, 0) (-r₂, 0)) (Icc 0 1) t)) = S := by
    rw [derivWithin_segmentCurve zero_lt_one ht_cc, lorentzPlaneQuad_apply]
    have hsq : ((-r₂, (0 : ℝ)) - (r₁, 0)).1 ^ 2 - ((-r₂, (0 : ℝ)) - (r₁, 0)).2 ^ 2 = S ^ 2 := by
      simp [S]; ring
    rw [hsq, Real.sqrt_sq hS.le]
  rw [lorentzAlphaEnergyDensity_apply, hquad_pt, hquad_vel]
  have hrpow : (t - t₀)⁻¹ ≤ (t - t₀) ^ α := Real.rpow_neg_one (t - t₀) ▸
    Real.rpow_le_rpow_of_exponent_ge hdt (by linarith [ht.2, min_le_left 1 (r₂ / S)]) hα
  calc S ^ α * S * (t - t₀)⁻¹ = S ^ α * (t - t₀)⁻¹ * S := by ring
    _ ≤ S ^ α * (t - t₀) ^ α * S := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hS.le α)) hS.le

/-- For $\alpha \le -2$ and collinear $P_1, P_2 \in \mathcal{C}^+$ with $0 \in S_{12}$, every
$C^1$ spacelike curve $\gamma : [a, b] \to \mathbb{L}^2$ joining $P_1$ to $P_2$ has infinite
Lorentzian $\alpha$-energy: $E_\alpha[\gamma] = \infty$. -/
theorem lorentzAlphaEnergyENNReal_eq_top_of_le_neg_two {α : ℝ} (hα : α ≤ -2)
    {P₁ P₂ : ℝ × ℝ} (hP₁ : P₁ ∈ posLorentzCone) (hP₂ : P₂ ∈ posLorentzCone)
    (hcol : Collinear ℝ ({0, P₁, P₂} : Set (ℝ × ℝ))) (h0 : (0 : ℝ × ℝ) ∈ segment ℝ P₁ P₂)
    {a b : ℝ} (hab : a < b) {γ : ℝ → ℝ × ℝ} (hγ : IsSpacelikeC1On a b γ)
    (hγa : γ a = P₁) (hγb : γ b = P₂) :
    lorentzAlphaEnergyENNReal α a b γ = ⊤ := by
  obtain ⟨r₁, r₂, L, hr₁, hr₂, hL_iso, hLP₁, hLP₂⟩ := exists_opposite_isometry hP₁ hP₂ hcol h0
  rcases isSpacelikeC1On_iff.mp hγ with ⟨hc1_orig, _⟩
  rw [← lorentzAlphaEnergyENNReal_map_isIsometry α hab hc1_orig hL_iso,
    lorentzAlphaEnergyENNReal_apply]
  set σ : ℝ → ℝ × ℝ := L.toLinearMap ∘ γ
  have hσ : IsSpacelikeC1On a b σ := hγ.map_isIsometry hab hL_iso
  rcases isSpacelikeC1On_iff.mp hσ with ⟨hc1, hvel⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  set u := nullPlus ∘ σ; set v := nullMinus ∘ σ
  obtain ⟨hc1_u, hc1_v, _, hu_anti, hv_anti, ⟨tu, htu_mem, htu_zero⟩, ⟨tv, htv_mem, htv_zero⟩⟩ :=
    null_anti_and_zeros_opposite_axis hr₁ hr₂ hab hσ (by simp [σ, hγa, hLP₁])
      (by simp [σ, hγb, hLP₂])
  have htu_lt_b : tu < b := lt_of_le_of_ne htu_mem.2 fun h_eq ↦ by
    have hub : (nullPlus ∘ σ) b = -r₂ := by simp [σ, hγb, hLP₂]
    rw [h_eq, hub] at htu_zero; linarith
  obtain ⟨t₁, ht₁_gt, ht₁_le, hv_nz⟩ : ∃ t₁, tu < t₁ ∧ t₁ ≤ b ∧ ∀ t ∈ Ioc tu t₁, v t ≠ 0 := by
    rcases le_or_gt tv tu with hle | hgt
    · exact ⟨b, htu_lt_b, le_rfl, fun t ht hvt ↦ (lt_of_le_of_lt hle ht.1).ne'
        (hv_anti.injOn ⟨htu_mem.1.trans ht.1.le, ht.2⟩ htv_mem (hvt.trans htv_zero.symm))⟩
    · refine ⟨(tu + tv) / 2, by linarith, by linarith [htv_mem.2], fun t ht hvt ↦ ?_⟩
      linarith [hv_anti.injOn ⟨htu_mem.1.trans ht.1.le, by linarith [ht.2, htv_mem.2]⟩
        htv_mem (hvt.trans htv_zero.symm), ht.2, hgt]
  obtain ⟨t_up, _, hmax_up⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha⟩
    (f := fun s ↦ ‖derivWithin u (Icc a b) s‖) (continuous_norm.comp_continuousOn
      (hc1_u.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl))
  obtain ⟨t_vp, _, hmax_vp⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha⟩ (f := fun s ↦ |v s|)
    (continuous_abs.comp_continuousOn hc1_v.continuousOn)
  obtain ⟨t_vel, ht_vel, hmin_vel⟩ := isCompact_Icc.exists_isMinOn ⟨a, ha⟩
    (f := fun s ↦ Real.sqrt (lorentzPlaneQuad (derivWithin σ (Icc a b) s)))
    (Real.continuous_sqrt.comp_continuousOn (continuous_lorentzPlaneQuad.comp_continuousOn
      (hc1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)))
  set Cu := ‖derivWithin u (Icc a b) t_up‖ + 1; set Mv := |v t_vp| + 1
  set m_vel := Real.sqrt (lorentzPlaneQuad (derivWithin σ (Icc a b) t_vel))
  have hCu_pos : 0 < Cu := by positivity
  have hm_vel_pos : 0 < m_vel := Real.sqrt_pos.mpr (hvel t_vel ht_vel)
  set K := Cu * Mv; have hK_pos : 0 < K := mul_pos hCu_pos (by positivity)
  let η := min 1 (t₁ - tu)
  have hη_pos : 0 < η := lt_min zero_lt_one (sub_pos.mpr ht₁_gt)
  have hη_le_b : tu + η ≤ b := by linarith [min_le_right 1 (t₁ - tu), ht₁_le]
  refine log_blowup_lintegral htu_mem.1 hη_pos hη_le_b
    (mul_pos (Real.rpow_pos_of_pos hK_pos (α / 2)) hm_vel_pos) fun _ _ _ t ht ↦ ?_
  have ht_t1 : t ≤ t₁ := by linarith [ht.2, min_le_right 1 (t₁ - tu)]
  have ht_cc : t ∈ Icc a b := ⟨htu_mem.1.trans (by linarith [ht.1]), ht_t1.trans ht₁_le⟩
  have hdt : 0 < t - tu := by linarith [ht.1]
  have hut_ne : u t ≠ 0 := (htu_zero ▸ hu_anti htu_mem ht_cc (by linarith [ht.1])).ne
  have hquad_pos : 0 < |lorentzPlaneQuad (σ t)| :=
    lorentzPlaneQuad_eq_nullPlus_mul_nullMinus (σ t) ▸
      abs_pos.mpr (mul_ne_zero hut_ne (hv_nz t ⟨by linarith [ht.1], ht_t1⟩))
  have hu_lip : |u t| ≤ Cu * (t - tu) := by
    have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le (hc1_u.differentiableOn (by simp))
      (fun _ hs ↦ (hmax_up hs).trans (le_add_of_nonneg_right zero_le_one))
      (convex_Icc a b) htu_mem ht_cc
    rwa [htu_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hdt] at hmvt
  have hquad_ub : |lorentzPlaneQuad (σ t)| ≤ K * (t - tu) := by
    rw [lorentzPlaneQuad_eq_nullPlus_mul_nullMinus, abs_mul]
    calc |u t| * |v t| ≤ (Cu * (t - tu)) * Mv :=
        mul_le_mul hu_lip ((hmax_vp ht_cc).trans (le_add_of_nonneg_right zero_le_one))
          (abs_nonneg _) (mul_nonneg hCu_pos.le hdt.le)
      _ = K * (t - tu) := by dsimp [K]; ring
  have hrpow1 := Real.rpow_le_rpow_of_nonpos hquad_pos hquad_ub (by linarith : α / 2 ≤ 0)
  rw [Real.mul_rpow hK_pos.le hdt.le] at hrpow1
  have hrpow2 : (t - tu)⁻¹ ≤ (t - tu) ^ (α / 2) := Real.rpow_neg_one (t - tu) ▸
    Real.rpow_le_rpow_of_exponent_ge hdt (by linarith [ht.2, min_le_left 1 (t₁ - tu)]) (by linarith)
  rw [lorentzAlphaEnergyDensity_apply]
  calc K ^ (α / 2) * m_vel * (t - tu)⁻¹ = (K ^ (α / 2) * (t - tu)⁻¹) * m_vel := by ring
    _ ≤ (K ^ (α / 2) * (t - tu) ^ (α / 2)) * m_vel := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow2 (Real.rpow_nonneg hK_pos.le _)) hm_vel_pos.le
    _ ≤ |lorentzPlaneQuad (σ t)| ^ (α / 2) *
        Real.sqrt (lorentzPlaneQuad (derivWithin σ (Icc a b) t)) :=
      mul_le_mul hrpow1 (hmin_vel ht_cc) hm_vel_pos.le (Real.rpow_nonneg (abs_nonneg _) _)

/-- For $-2 < \alpha \le -1$ and collinear $P_1, P_2 \in \mathcal{C}^+$ with $0 \in S_{12}$, for
every $M \in \mathbb{R}$ there exists a smooth ($C^\infty$) spacelike curve $\gamma : [0, 1] \to
\mathbb{L}^2$ joining $P_1$ to $P_2$ with finite $\alpha$-energy strictly exceeding $M$. -/
theorem exists_smooth_spacelike_gt_of_zero_mem {α : ℝ} (hα_gt : -2 < α) (hα_le : α ≤ -1)
    {P₁ P₂ : ℝ × ℝ} (hP₁ : P₁ ∈ posLorentzCone) (hP₂ : P₂ ∈ posLorentzCone)
    (hcol : Collinear ℝ ({0, P₁, P₂} : Set (ℝ × ℝ))) (h0 : (0 : ℝ × ℝ) ∈ segment ℝ P₁ P₂)
    (M : ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, ContDiff ℝ ∞ γ ∧ IsSpacelikeC1On 0 1 γ ∧ γ 0 = P₁ ∧ γ 1 = P₂ ∧
      lorentzAlphaEnergyENNReal α 0 1 γ < ⊤ ∧ M < lorentzAlphaEnergy α 0 1 γ := by
  obtain ⟨r₁, r₂, L, hr₁, hr₂, hL_iso, hLP₁, hLP₂⟩ := exists_opposite_isometry hP₁ hP₂ hcol h0
  set S := r₁ + r₂; have hS : 0 < S := by positivity
  set c₀ := S ^ α * S / 2
  have hc₀ : 0 < c₀ := div_pos (mul_pos (Real.rpow_pos_of_pos hS α) hS) two_pos
  let t₀ := r₁ / S
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by dsimp [S]; linarith) hS.le⟩
  set K := max 1 (max M 0 / c₀ + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let η := min 1 t₀; have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hr₁ hS)
  let δ := η * Real.exp (-K); have hδ_pos : 0 < δ := mul_pos hη_pos (Real.exp_pos _)
  have hδ_lt_η : δ < η :=
    mul_lt_of_lt_one_right hη_pos (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hK_pos))
  let ε := min (1 / (4 * S)) (δ / (2 * S))
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos hδ_pos (by positivity))
  have hεS : ε * S ≤ 1 / 4 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hS.le).trans_eq
    (by field_simp [hS.ne'])
  have hεS_δ : ε * S ≤ δ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hS.le).trans_eq
    (by field_simp [hS.ne'])
  let β : ℝ → ℝ × ℝ := fun t ↦ (r₁ - S * t, ε * S ^ 2 * t * (1 - t))
  have hβ_smooth : ContDiff ℝ ∞ β :=
    ContDiff.prodMk (contDiff_const.sub (contDiff_const.mul contDiff_id))
      ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id))
  have hβ_dw : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin β (Icc 0 1) t = (-S, ε * S ^ 2 * (1 - 2 * t)) :=
    fun t ht ↦ (HasDerivAt.prodMk
      (((hasDerivAt_const t r₁).sub ((hasDerivAt_id t).const_mul S)).congr_deriv (by simp))
      ((((hasDerivAt_id t).const_mul (ε * S ^ 2)).mul
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).congr_deriv
          (by simp; ring))).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hy'_abs : ∀ t ∈ Icc (0 : ℝ) 1, |ε * S ^ 2 * (1 - 2 * t)| ≤ S / 4 := fun t ht ↦ by
    have habs1 : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_pos (sq_pos_of_pos hS)]
    calc ε * S ^ 2 * |1 - 2 * t| ≤ ε * S ^ 2 * 1 := mul_le_mul_of_nonneg_left habs1 (by positivity)
      _ = (ε * S) * S := by ring
      _ ≤ (1 / 4) * S := mul_le_mul_of_nonneg_right hεS hS.le
      _ = S / 4 := by ring
  have hβ_vel : ∀ t ∈ Icc (0 : ℝ) 1,
      S / 2 ≤ Real.sqrt (lorentzPlaneQuad (derivWithin β (Icc 0 1) t)) ∧
        Real.sqrt (lorentzPlaneQuad (derivWithin β (Icc 0 1) t)) ≤ S ∧
        0 < lorentzPlaneQuad (derivWithin β (Icc 0 1) t) := fun t ht ↦ by
    rw [hβ_dw t ht, lorentzPlaneQuad_apply]
    obtain ⟨hlb, hub⟩ := abs_le.mp (hy'_abs t ht)
    have hq_gt : (S / 2) ^ 2 < (-S) ^ 2 - (ε * S ^ 2 * (1 - 2 * t)) ^ 2 := by
      have : (ε * S ^ 2 * (1 - 2 * t)) ^ 2 ≤ (S / 4) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hS]
    have hq_ub : (-S) ^ 2 - (ε * S ^ 2 * (1 - 2 * t)) ^ 2 ≤ S ^ 2 := by
      nlinarith [sq_nonneg (ε * S ^ 2 * (1 - 2 * t))]
    exact ⟨(Real.sqrt_sq (by positivity : (0 : ℝ) ≤ S / 2)).symm.trans_le
      (Real.sqrt_le_sqrt hq_gt.le), (Real.sqrt_le_sqrt hq_ub).trans_eq (Real.sqrt_sq hS.le),
      lt_of_le_of_lt (sq_nonneg _) hq_gt⟩
  have hβ_sp : IsSpacelikeC1On 0 1 β :=
    isSpacelikeC1On_iff.mpr ⟨hβ_smooth.contDiffOn.of_le (by simp), fun t ht ↦ (hβ_vel t ht).2.2⟩
  have hc1_β := (isSpacelikeC1On_iff.mp hβ_sp).1
  have hβ0 : β 0 = (r₁, 0) := by ext <;> simp [β]
  have hβ1 : β 1 = (-r₂, 0) := Prod.ext (by dsimp [β, S]; ring) (by simp [β])
  set u := nullPlus ∘ β; set v := nullMinus ∘ β
  obtain ⟨hc1_u, hc1_v, hneg_uv, hu_anti, hv_anti, _, _⟩ :=
    null_anti_and_zeros_opposite_axis hr₁ hr₂ zero_lt_one hβ_sp hβ0 hβ1
  have hut₀_pos : 0 < u t₀ := by
    rw [show u t₀ = ε * r₁ * r₂ by simp [u, β, t₀]; field_simp [hS.ne']; dsimp [S]; ring]
    positivity
  have hvt₀_neg : v t₀ < 0 := by
    rw [show v t₀ = -(ε * r₁ * r₂) by simp [v, β, t₀]; field_simp [hS.ne']; dsimp [S]; ring]
    linarith [mul_pos (mul_pos hε_pos hr₁) hr₂]
  obtain ⟨hu_int, _⟩ := integral_and_integrableOn_anti (by linarith : -1 < α / 2)
    zero_lt_one hc1_u fun s hs ↦ (hneg_uv s hs).1
  obtain ⟨hv_int, _⟩ := integral_and_integrableOn_anti (by linarith : -1 < α / 2)
    zero_lt_one hc1_v fun s hs ↦ (hneg_uv s hs).2
  have huv_lb : ∀ t ∈ Icc (0 : ℝ) 1,
      S / 2 ≤ |derivWithin u (Icc 0 1) t| ∧ S / 2 ≤ |derivWithin v (Icc 0 1) t| := fun t ht ↦ by
    obtain ⟨hu'_eq, hv'_eq⟩ := derivWithin_null_coords zero_lt_one hc1_β ht
    obtain ⟨hlb, hub⟩ := abs_le.mp (hy'_abs t ht)
    exact ⟨by rw [abs_of_neg (hneg_uv t ht).1, hu'_eq, hβ_dw t ht, nullPlus_apply]; linarith,
      by rw [abs_of_neg (hneg_uv t ht).2, hv'_eq, hβ_dw t ht, nullMinus_apply]; linarith⟩
  let dens := fun t ↦ lorentzAlphaEnergyDensity α (β t) (derivWithin β (Icc 0 1) t)
  have haesm : AEStronglyMeasurable dens (volume.restrict (Icc 0 1)) :=
    aestronglyMeasurable_lorentzAlphaEnergyDensity α zero_lt_one hc1_β
  have hdom_sub : ∀ {I : Set ℝ} {w w_dom : ℝ → ℝ} {b₀ : ℝ}, MeasurableSet I → I ⊆ Icc 0 1 →
      0 < b₀ → IntegrableOn (fun s ↦ |w_dom s| ^ (α / 2) * |derivWithin w_dom (Icc 0 1) s|)
        (Icc 0 1) →
      (∀ t ∈ I, |u t| * |v t| = |w t| * |w_dom t| ∧ b₀ ≤ |w t| ∧
        S / 2 ≤ |derivWithin w_dom (Icc 0 1) t|) →
      IntegrableOn dens I := fun {I w w_dom b₀} hIm hI hb₀ hw_int hpt ↦ by
    refine ((hw_int.mono_set hI).const_mul (2 * b₀ ^ (α / 2))).mono' (haesm.mono_set hI) ?_
    filter_upwards [ae_restrict_mem hIm] with t ht
    obtain ⟨hmul_eq, hb_le, hdw_lb⟩ := hpt t ht
    have hbd_w := Real.rpow_le_rpow_of_nonpos hb₀ hb_le (by linarith : α / 2 ≤ 0)
    have hvel_le : Real.sqrt (lorentzPlaneQuad (derivWithin β (Icc 0 1) t)) ≤
        2 * |derivWithin w_dom (Icc 0 1) t| := by linarith [(hβ_vel t (hI ht)).2.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (lorentzAlphaEnergyDensity_nonneg α _ _),
      lorentzAlphaEnergyDensity_apply, lorentzPlaneQuad_eq_nullPlus_mul_nullMinus]
    change |u t * v t| ^ (α / 2) * Real.sqrt (lorentzPlaneQuad (derivWithin β (Icc 0 1) t)) ≤ _
    rw [abs_mul, hmul_eq, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    calc |w t| ^ (α / 2) * |w_dom t| ^ (α / 2) *
          Real.sqrt (lorentzPlaneQuad (derivWithin β (Icc 0 1) t))
      _ ≤ b₀ ^ (α / 2) * |w_dom t| ^ (α / 2) * (2 * |derivWithin w_dom (Icc 0 1) t|) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hbd_w (Real.rpow_nonneg (abs_nonneg _) _))
          hvel_le (Real.sqrt_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hb₀.le _) (Real.rpow_nonneg (abs_nonneg _) _))
      _ = 2 * b₀ ^ (α / 2) * (|w_dom t| ^ (α / 2) * |derivWithin w_dom (Icc 0 1) t|) := by ring
  have hint_β : IntegrableOn dens (Icc 0 1) := by
    have hint1 := hdom_sub measurableSet_Icc (Icc_subset_Icc le_rfl ht₀_mem.2) hut₀_pos hv_int
      fun t ht ↦ ⟨rfl, (hu_anti.antitoneOn ⟨ht.1, ht.2.trans ht₀_mem.2⟩ ht₀_mem ht.2).trans
        (le_abs_self _), (huv_lb t ⟨ht.1, ht.2.trans ht₀_mem.2⟩).2⟩
    have hint2 := hdom_sub measurableSet_Icc (Icc_subset_Icc ht₀_mem.1 le_rfl)
      (neg_pos.mpr hvt₀_neg) hu_int fun t ht ↦ ⟨mul_comm _ _,
        (neg_le_neg (hv_anti.antitoneOn ht₀_mem ⟨ht₀_mem.1.trans ht.1, ht.2⟩ ht.1)).trans
          (neg_le_abs _), (huv_lb t ⟨ht₀_mem.1.trans ht.1, ht.2⟩).1⟩
    exact (Icc_union_Icc_eq_Icc ht₀_mem.1 ht₀_mem.2) ▸ hint1.union hint2
  have hM_lt_β : M < lorentzAlphaEnergy α 0 1 β := by
    let p := t₀ - η; let q := t₀ - δ
    have hpq : p ≤ q := by dsimp [p, q]; linarith
    have hp0 : 0 ≤ p := by dsimp [p]; linarith [min_le_right 1 t₀]
    have hq1 : q ≤ 1 := by dsimp [q]; linarith [ht₀_mem.2]
    have hsub_pq : Icc p q ⊆ Icc 0 1 := Icc_subset_Icc hp0 hq1
    have hlow_pt : ∀ t ∈ Icc p q, c₀ * (t₀ - t)⁻¹ ≤ dens t := fun t ht ↦ by
      have ht1 := hsub_pq ht; have hdt : δ ≤ t₀ - t := by dsimp [q] at ht; linarith [ht.2]
      have hdt_pos : 0 < t₀ - t := lt_of_lt_of_le hδ_pos hdt
      have hdt_le1 : t₀ - t ≤ 1 := by dsimp [p] at ht; linarith [ht.1, min_le_left 1 t₀]
      have hx_eq : (β t).1 = S * (t₀ - t) := by dsimp [β, t₀]; field_simp [hS.ne']
      have hy_nn : 0 ≤ (β t).2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hε_pos.le (sq_nonneg S)) ht1.1) (by linarith [ht1.2])
      have hy_lt_x : (β t).2 < (β t).1 := by
        have ht_1t : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
        have hy_ub : (β t).2 ≤ (δ / 2) * S * (1 / 4) := calc
          (β t).2 = (ε * S) * S * (t * (1 - t)) := by dsimp [β]; ring
          _ ≤ (ε * S) * S * (1 / 4) :=
            mul_le_mul_of_nonneg_left ht_1t (mul_nonneg (mul_nonneg hε_pos.le hS.le) hS.le)
          _ ≤ (δ / 2) * S * (1 / 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hεS_δ hS.le) (by norm_num)
        have hSδ_le : S * δ ≤ (β t).1 := hx_eq ▸ mul_le_mul_of_nonneg_left hdt hS.le
        linarith [mul_pos hS hδ_pos]
      have hq_pos : 0 < lorentzPlaneQuad (β t) := by
        rw [lorentzPlaneQuad_apply]; exact sub_pos.mpr (by nlinarith)
      have hq_le : lorentzPlaneQuad (β t) ≤ (S * (t₀ - t)) ^ 2 := by
        rw [lorentzPlaneQuad_apply, ← hx_eq]; linarith [sq_nonneg (β t).2]
      have hSdt_pos : 0 < S * (t₀ - t) := mul_pos hS hdt_pos
      have hmul2 : ((2 : ℕ) : ℝ) * (α / 2) = α := by norm_num; linarith
      have hrpow_q : S ^ α * (t₀ - t) ^ α ≤ |lorentzPlaneQuad (β t)| ^ (α / 2) := by
        rw [abs_of_pos hq_pos]
        have h1 := Real.rpow_le_rpow_of_nonpos hq_pos hq_le (by linarith : α / 2 ≤ 0)
        rwa [← Real.rpow_natCast (S * (t₀ - t)) 2, ← Real.rpow_mul hSdt_pos.le,
          hmul2, Real.mul_rpow hS.le hdt_pos.le] at h1
      have hrpow_inv : (t₀ - t)⁻¹ ≤ (t₀ - t) ^ α :=
        Real.rpow_neg_one (t₀ - t) ▸ Real.rpow_le_rpow_of_exponent_ge hdt_pos hdt_le1 hα_le
      dsimp [dens]; rw [lorentzAlphaEnergyDensity_apply]
      calc c₀ * (t₀ - t)⁻¹ = (S ^ α * (t₀ - t)⁻¹) * (S / 2) := by dsimp [c₀]; ring
        _ ≤ (S ^ α * (t₀ - t) ^ α) * (S / 2) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_inv (Real.rpow_nonneg hS.le α)) (by positivity)
        _ ≤ |lorentzPlaneQuad (β t)| ^ (α / 2) *
            Real.sqrt (lorentzPlaneQuad (derivWithin β (Icc 0 1) t)) :=
          mul_le_mul hrpow_q (hβ_vel t ht1).1 (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
    have hint_inv : IntegrableOn (fun t ↦ c₀ * (t₀ - t)⁻¹) (Icc p q) :=
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
        fun t ht h0 ↦ by change t₀ - t = 0 at h0; dsimp [q] at ht; linarith [ht.2, hδ_pos])
          ).integrableOn_compact isCompact_Icc
    have hval_inv : ∫ t in p..q, c₀ * (t₀ - t)⁻¹ = c₀ * K := by
      let F := fun t ↦ -c₀ * Real.log (t₀ - t)
      have hFc : ContinuousOn F (Icc p q) :=
        continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log
          fun t ht h0 ↦ by change t₀ - t = 0 at h0; dsimp [q] at ht; linarith [ht.2, hδ_pos])
      have hd : ∀ t ∈ Ioo p q, HasDerivAt F (c₀ * (t₀ - t)⁻¹) t := fun t ht ↦
        (((((hasDerivAt_const t t₀).sub (hasDerivAt_id t)).log
          (by change t₀ - t ≠ 0; dsimp [q] at ht; linarith [ht.2, hδ_pos])).const_mul
            (-c₀))).congr_deriv (by simp; ring)
      have hnn : ∀ t ∈ Ioo p q, 0 ≤ c₀ * (t₀ - t)⁻¹ := fun _ ht ↦
        mul_nonneg hc₀.le (inv_nonneg.mpr (by dsimp [q] at ht; linarith [ht.2, hδ_pos]))
      rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hpq hFc hd hnn]
      dsimp [F, p, q, δ]
      rw [show t₀ - (t₀ - η * Real.exp (-K)) = η * Real.exp (-K) by ring,
        show t₀ - (t₀ - η) = η by ring, Real.log_mul hη_pos.ne' (Real.exp_pos _).ne',
        Real.log_exp]; ring
    have hle_pq : c₀ * K ≤ ∫ t in p..q, dens t := hval_inv ▸ integral_mono_on hpq
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr hint_inv)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr (hint_β.mono_set hsub_pq)) hlow_pt
    have hle_full : ∫ t in p..q, dens t ≤ lorentzAlphaEnergy α 0 1 β := by
      rw [lorentzAlphaEnergy_apply, integral_of_le hpq, integral_of_le zero_le_one]
      exact setIntegral_mono_set (hint_β.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ lorentzAlphaEnergyDensity_nonneg α _ _)
        (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc hp0 hq1 hx)
    have hgt : max M 0 / c₀ + 1 ≤ K := le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left hgt hc₀.le
    field_simp [hc₀.ne'] at h1; linarith [le_max_left M 0]
  have hLinv_iso : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.symm.toLinearMap :=
    TauCeti.BilinForm.isIsometry_iff.mpr fun u w ↦ by
      simpa using (hL_iso.apply (L.symm u) (L.symm w)).symm
  refine ⟨L.symm.toLinearMap ∘ β, L.symm.toLinearMap.toContinuousLinearMap.contDiff.comp hβ_smooth,
    hβ_sp.map_isIsometry zero_lt_one hLinv_iso, ?_, ?_, ?_, ?_⟩
  · change L.symm (β 0) = P₁; rw [hβ0, ← hLP₁, L.symm_apply_apply]
  · change L.symm (β 1) = P₂; rw [hβ1, ← hLP₂, L.symm_apply_apply]
  · rw [lorentzAlphaEnergyENNReal_map_isIsometry α zero_lt_one hc1_β hLinv_iso]
    exact (lorentzAlphaEnergyENNReal_eq_ofReal_and_lt_top zero_le_one hint_β).2
  · rwa [lorentzAlphaEnergy_map_isIsometry α zero_lt_one hc1_β hLinv_iso]

/-- Non-existence of finite-energy maximizers in the divergent/unbounded regime $\alpha \le -1$:
for collinear $P_1, P_2 \in \mathcal{C}^+$ with $0 \in S_{12}$, there is no finite-energy $C^1$
spacelike curve joining $P_1$ to $P_2$ whose $\alpha$-energy upper-bounds that of every
finite-energy $C^1$ spacelike curve joining $P_1$ to $P_2$. -/
theorem not_exists_finite_maximizer_of_zero_mem {α : ℝ} (hα : α ≤ -1)
    {P₁ P₂ : ℝ × ℝ} (hP₁ : P₁ ∈ posLorentzCone) (hP₂ : P₂ ∈ posLorentzCone)
    (hcol : Collinear ℝ ({0, P₁, P₂} : Set (ℝ × ℝ))) (h0 : (0 : ℝ × ℝ) ∈ segment ℝ P₁ P₂) :
    ¬ ∃ (a b : ℝ) (γ : ℝ → ℝ × ℝ), a < b ∧ IsSpacelikeC1On a b γ ∧ γ a = P₁ ∧ γ b = P₂ ∧
      lorentzAlphaEnergyENNReal α a b γ < ⊤ ∧
      ∀ (a' b' : ℝ) (γ' : ℝ → ℝ × ℝ), a' < b' → IsSpacelikeC1On a' b' γ' →
        γ' a' = P₁ → γ' b' = P₂ → lorentzAlphaEnergyENNReal α a' b' γ' < ⊤ →
        lorentzAlphaEnergy α a' b' γ' ≤ lorentzAlphaEnergy α a b γ := by
  rintro ⟨a, b, γ, hab, hγ, hγa, hγb, hfin, hmax⟩
  rcases lt_or_ge (-2) α with hgt | hle
  · obtain ⟨γ', _, hsp', h0', h1', hfin', hgt_E⟩ :=
      exists_smooth_spacelike_gt_of_zero_mem hgt hα hP₁ hP₂ hcol h0 (lorentzAlphaEnergy α a b γ)
    exact (not_le_of_gt hgt_E) (hmax 0 1 γ' zero_lt_one hsp' h0' h1' hfin')
  · exact hfin.ne (lorentzAlphaEnergyENNReal_eq_top_of_le_neg_two hle hP₁ hP₂ hcol h0 hab hγ
      hγa hγb)

/-- Concrete intended-domain instantiation of origin-crossing collinear energy maximization and
divergence on $P_1 = (1, 0)$ and $P_2 = (-2, 0)$ across all three regimes ($\alpha = 0 > -1$,
$-2 < \alpha = -3/2 \le -1$, and $\alpha = -2$). -/
theorem exists_originCrossing_witness :
    ((1, 0) : ℝ × ℝ) ∈ posLorentzCone ∧ ((-2, 0) : ℝ × ℝ) ∈ posLorentzCone ∧
      Collinear ℝ ({0, ((1, 0) : ℝ × ℝ), (-2, 0)} : Set (ℝ × ℝ)) ∧
      (0 : ℝ × ℝ) ∈ segment ℝ ((1, 0) : ℝ × ℝ) (-2, 0) ∧
      lorentzAlphaEnergy 0 0 1 (segmentCurve (1, 0) (-2, 0)) = 3 ∧
      lorentzAlphaEnergyENNReal (-1) 0 1 (segmentCurve (1, 0) (-2, 0)) = ⊤ ∧
      (∀ M : ℝ, ∃ γ : ℝ → ℝ × ℝ, ContDiff ℝ ∞ γ ∧ IsSpacelikeC1On 0 1 γ ∧
        γ 0 = (1, 0) ∧ γ 1 = (-2, 0) ∧ lorentzAlphaEnergyENNReal (-3 / 2) 0 1 γ < ⊤ ∧
        M < lorentzAlphaEnergy (-3 / 2) 0 1 γ) ∧
      (∀ γ : ℝ → ℝ × ℝ, IsSpacelikeC1On 0 1 γ → γ 0 = (1, 0) → γ 1 = (-2, 0) →
        lorentzAlphaEnergyENNReal (-2) 0 1 γ = ⊤) := by
  have hP₁ : ((1, 0) : ℝ × ℝ) ∈ posLorentzCone := by simp [mem_posLorentzCone_iff]
  have hP₂ : ((-2, 0) : ℝ × ℝ) ∈ posLorentzCone := by
    rw [mem_posLorentzCone_iff, lorentzPlaneQuad_apply]; norm_num
  have hcol : Collinear ℝ ({0, ((1, 0) : ℝ × ℝ), (-2, 0)} : Set (ℝ × ℝ)) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨0, (1, 0), fun p hp ↦ ?_⟩
    rcases hp with rfl | rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩;
      exact ⟨-2, by ext <;> simp⟩]
  have h0 : (0 : ℝ × ℝ) ∈ segment ℝ ((1, 0) : ℝ × ℝ) (-2, 0) :=
    (zero_mem_segment_iff_exists_neg_smul hP₁ hP₂ hcol).mpr ⟨2, by norm_num, by ext <;> simp⟩
  have hE0 : lorentzAlphaEnergy 0 0 1 (segmentCurve (1, 0) (-2, 0)) = 3 := by
    have h := (lorentzAlphaEnergy_segmentCurve_pos_neg (by norm_num : (-1 : ℝ) < 0)
      zero_lt_one (by norm_num : (0 : ℝ) < 2)).2
    norm_num at h; exact h
  refine ⟨hP₁, hP₂, hcol, h0, hE0,
    lorentzAlphaEnergyENNReal_segmentCurve_eq_top_of_zero_mem le_rfl hP₁ hP₂ hcol h0,
    fun M ↦ exists_smooth_spacelike_gt_of_zero_mem (by norm_num) (by norm_num) hP₁ hP₂ hcol h0 M,
    fun γ hγ h0γ h1γ ↦ lorentzAlphaEnergyENNReal_eq_top_of_le_neg_two le_rfl hP₁ hP₂ hcol h0
      zero_lt_one hγ h0γ h1γ⟩

end Papers.arxiv_2508_17314
end
