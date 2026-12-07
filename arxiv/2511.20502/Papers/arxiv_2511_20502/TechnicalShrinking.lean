module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Jové, Mateo Mencía, "On the
   convergence of boundary points for hyperbolic inner functions", arXiv:2511.20502,
   https://arxiv.org/abs/2511.20502. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20502.DiskCapArcs
public import Papers.arxiv_2511_20502.HyperbolicDynamics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Möbius Preimages of Shrinking Disk-Cap Targets (Section 4.2)

Formalizes Section 4.2 (Lemmas 4.2 and 4.3, `main.tex:240–352`) of
Anna Jové and Mateo Mencía, *"On the convergence of boundary points for hyperbolic inner
functions"* (`arXiv:2511.20502`), together with auxiliary arc-length and Möbius endpoint estimates
used in Sections 4.3 and 4.4.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2511_20502

/-- Jordan's inequality on `[0, π]`: if `arcLength I ≤ π`, then `arcLength I ≤ π sin(|I| / 2)`. -/
theorem arcLength_le_pi_mul_sin_half {I : Set ℂ} (hle_pi : arcLength I ≤ π) :
    arcLength I ≤ π * Real.sin (arcLength I / 2) := by
  have h0 : 0 ≤ arcLength I / 2 := div_nonneg (arcLength_nonneg I) zero_le_two
  have hpi2 : arcLength I / 2 ≤ π / 2 := by linarith
  have hjordan := Real.mul_le_sin h0 hpi2
  have hpi : 0 < π := Real.pi_pos
  calc arcLength I = π * ((2 / π) * (arcLength I / 2)) := by field_simp [hpi.ne']
    _ ≤ π * Real.sin (arcLength I / 2) := mul_le_mul_of_nonneg_left hjordan hpi.le

private lemma unitCircleParam_eq_of_sub_lt_two_pi {s₁ s₂ : ℝ} (h1 : s₁ ≤ s₂)
    (h2 : s₂ < s₁ + 2 * π) (heq : Complex.unitCircleParam s₁ = Complex.unitCircleParam s₂) :
    s₁ = s₂ := by
  obtain ⟨k, hk⟩ := unitCircleParam_eq_iff_exists_int.mp heq
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.two_pi_pos]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
  have hk0 : k = 0 := by
    have h1' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2' : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  subst hk0; simp at hk; linarith

private lemma unitCircleParam_eq_of_abs_sub_lt_two_pi {s₁ s₂ : ℝ} (h1 : s₁ - s₂ < 2 * π)
    (h2 : s₂ - s₁ < 2 * π) (heq : Complex.unitCircleParam s₁ = Complex.unitCircleParam s₂) :
    s₁ = s₂ := by
  rcases le_total s₁ s₂ with h | h
  · exact unitCircleParam_eq_of_sub_lt_two_pi h (by linarith) heq
  · exact (unitCircleParam_eq_of_sub_lt_two_pi h (by linarith) heq.symm).symm

/-- Endpoint and chord-length characterization for the `M_n⁻¹`-image
`moebiusAtOriginInv f n '' closedCircleArc θ φ`. -/
theorem endpoints_of_moebius_preimage_closed {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ)
    {θ φ : ℝ} (hθφ : θ < φ) (hφθ : φ < θ + 2 * π) :
    let J := closedCircleArc θ φ
    let I := moebiusAtOriginInv f n '' J
    ∃ α β : ℝ, α < β ∧ β < α + 2 * π ∧
      openCircleArc α β ⊆ I ∧ I ⊆ closedCircleArc α β ∧
      2 * Real.sin (arcLength I / 2) =
        ‖moebiusAtOriginInv f n (Complex.unitCircleParam φ) -
          moebiusAtOriginInv f n (Complex.unitCircleParam θ)‖ ∧
      ‖moebiusAtOriginInv f n (Complex.unitCircleParam φ) -
        moebiusAtOriginInv f n (Complex.unitCircleParam θ)‖ =
        (1 - ‖f^[n] 0‖ ^ 2) * ‖Complex.unitCircleParam φ - Complex.unitCircleParam θ‖ /
          (‖f^[n] 0 - Complex.unitCircleParam φ‖ * ‖f^[n] 0 - Complex.unitCircleParam θ‖) ∧
      (Complex.unitCircleParam α = moebiusAtOriginInv f n (Complex.unitCircleParam θ) ∨
        Complex.unitCircleParam α = moebiusAtOriginInv f n (Complex.unitCircleParam φ)) := by
  intro J I
  have hopen := two_mul_sin_half_arcLength_preimage_moebiusAtOrigin hmaps n hθφ hφθ
  rcases hopen with ⟨⟨α, β, hαβ, hβα, hsub1, hsub2⟩, hsin, hchord⟩
  have hsub1' : openCircleArc α β ⊆ I :=
    hsub1.trans (Set.image_mono (openCircleArc_subset_closedCircleArc θ φ))
  have hsub2' : I ⊆ closedCircleArc α β := by
    have hcl_αβ : IsClosed (closedCircleArc α β) :=
      (isCompact_Icc.image Complex.continuous_unitCircleParam).isClosed
    have hM_cont : Continuous (fun u : ℝ ↦ moebiusAtOriginInv f n (Complex.unitCircleParam u)) :=
      continuous_iff_continuousAt.mpr fun u ↦
        (continuousAt_moebiusAtOriginInv_of_mem_unitCircleSet hmaps n
          (Complex.unitCircleParam_mem_unitCircleSet u)).comp
          (Complex.continuous_unitCircleParam.tendsto u)
    rintro _ ⟨z, hzJ, rfl⟩
    obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hzJ
    rcases eq_or_lt_of_le ht1 with h1 | ht1_lt
    · rw [← h1]
      have h0 : Tendsto (fun m : ℕ ↦ θ + (φ - θ) / ((m : ℝ) + 2)) atTop (𝓝 θ) := by
        have hdiv : Tendsto (fun m : ℕ ↦ (φ - θ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := θ)).add hdiv
      refine hcl_αβ.mem_of_tendsto ((hM_cont.tendsto θ).comp h0) (Eventually.of_forall fun m ↦ ?_)
      refine hsub2 ⟨Complex.unitCircleParam (θ + (φ - θ) / ((m : ℝ) + 2)),
        ⟨θ + (φ - θ) / ((m : ℝ) + 2), ⟨?_, ?_⟩, rfl⟩, rfl⟩
      · have : 0 < (φ - θ) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
      · have hlt_m : (φ - θ) / ((m : ℝ) + 2) < φ - θ := div_lt_self (by linarith) (by linarith)
        linarith
    · rcases eq_or_lt_of_le ht2 with h2 | ht2_lt
      · rw [h2]
        have h0 : Tendsto (fun m : ℕ ↦ φ - (φ - θ) / ((m : ℝ) + 2)) atTop (𝓝 φ) := by
          have hdiv : Tendsto (fun m : ℕ ↦ (φ - θ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
          simpa using (tendsto_const_nhds (x := φ)).sub hdiv
        refine hcl_αβ.mem_of_tendsto ((hM_cont.tendsto φ).comp h0) (Eventually.of_forall fun m ↦ ?_)
        refine hsub2 ⟨Complex.unitCircleParam (φ - (φ - θ) / ((m : ℝ) + 2)),
          ⟨φ - (φ - θ) / ((m : ℝ) + 2), ⟨?_, ?_⟩, rfl⟩, rfl⟩
        · have hlt_m : (φ - θ) / ((m : ℝ) + 2) < φ - θ := div_lt_self (by linarith) (by linarith)
          linarith
        · have : 0 < (φ - θ) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
          linarith
      · exact hsub2 ⟨Complex.unitCircleParam t, ⟨t, ⟨ht1_lt, ht2_lt⟩, rfl⟩, rfl⟩
  have hlen_eq : arcLength I = arcLength (moebiusAtOriginInv f n '' openCircleArc θ φ) :=
    (arcLength_eq_sub_of_isCircleArc hαβ hβα hsub1' hsub2').trans
      (arcLength_eq_sub_of_isCircleArc hαβ hβα hsub1 hsub2).symm
  have hsin' : 2 * Real.sin (arcLength I / 2) =
      ‖moebiusAtOriginInv f n (Complex.unitCircleParam φ) -
        moebiusAtOriginInv f n (Complex.unitCircleParam θ)‖ := by
    rw [hlen_eq]; exact hsin
  have ha : ‖f^[n] 0‖ < 1 := mem_ball_zero_iff.mp (hmaps.iterate n (mem_ball_self one_pos))
  have hchord_pos : 0 <
      (1 - ‖f^[n] 0‖ ^ 2) * ‖Complex.unitCircleParam φ - Complex.unitCircleParam θ‖ /
        (‖f^[n] 0 - Complex.unitCircleParam φ‖ * ‖f^[n] 0 - Complex.unitCircleParam θ‖) := by
    refine div_pos (mul_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha)
      (norm_pos_iff.mpr fun h0 ↦ ?_)) (mul_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
      (norm_pos_iff.mpr fun h0 ↦ ?_))
    · exact hθφ.ne (unitCircleParam_eq_of_sub_lt_two_pi hθφ.le hφθ (sub_eq_zero.mp h0).symm)
    · have : ‖f^[n] 0‖ = 1 := by
        rw [sub_eq_zero.mp h0,
          Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet φ)]
      linarith
    · have : ‖f^[n] 0‖ = 1 := by
        rw [sub_eq_zero.mp h0,
          Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet θ)]
      linarith
  have hαβ_lt : α < β := by
    by_contra hle
    have hα_eq_β : α = β := le_antisymm hαβ (le_of_not_gt hle)
    subst hα_eq_β
    have hlen0 : arcLength I = 0 := by
      rw [arcLength_eq_sub_of_isCircleArc le_rfl hβα hsub1' hsub2', sub_self]
    rw [hlen0, zero_div, Real.sin_zero, mul_zero] at hsin'
    linarith
  have hβα_lt : β < α + 2 * π := by
    by_contra hge
    have hβ_eq : β = α + 2 * π := le_antisymm hβα (le_of_not_gt hge)
    have hlen2pi : arcLength I = 2 * π := by
      rw [arcLength_eq_sub_of_isCircleArc hαβ hβα hsub1' hsub2', hβ_eq]; ring
    rw [hlen2pi, show 2 * π / 2 = π by ring, Real.sin_pi, mul_zero] at hsin'
    linarith
  have hα_in_I : Complex.unitCircleParam α ∈ I := by
    by_contra hnotI
    have hI_closed : IsClosed I :=
      ((isCompact_Icc.image Complex.continuous_unitCircleParam).image_of_continuousOn
        (fun z hz ↦ (continuousAt_moebiusAtOriginInv_of_mem_unitCircleSet hmaps n
          (closedCircleArc_subset_unitCircleSet θ φ hz)).continuousWithinAt)).isClosed
    have hlim : Tendsto (fun m : ℕ ↦ Complex.unitCircleParam (α + (β - α) / ((m : ℝ) + 2)))
        atTop (𝓝 (Complex.unitCircleParam α)) := by
      have h0 : Tendsto (fun m : ℕ ↦ α + (β - α) / ((m : ℝ) + 2)) atTop (𝓝 α) := by
        have hdiv : Tendsto (fun m : ℕ ↦ (β - α) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := α)).add hdiv
      exact (Complex.continuous_unitCircleParam.tendsto α).comp h0
    have hev_mem : ∀ m : ℕ,
        Complex.unitCircleParam (α + (β - α) / ((m : ℝ) + 2)) ∈ I := fun m ↦ by
      refine hsub1' ⟨α + (β - α) / ((m : ℝ) + 2), ⟨?_, ?_⟩, rfl⟩
      · have : 0 < (β - α) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
      · have hlt_m : (β - α) / ((m : ℝ) + 2) < β - α :=
          div_lt_self (by linarith) (by linarith)
        linarith
    exact hnotI (hI_closed.mem_of_tendsto hlim (Eventually.of_forall hev_mem))
  refine ⟨α, β, hαβ_lt, hβα_lt, hsub1', hsub2', hsin', hchord, ?_⟩
  obtain ⟨z, ⟨t, ⟨ht1, ht2⟩, rfl⟩, hz_eq⟩ := hα_in_I
  rcases eq_or_lt_of_le ht1 with h1 | ht1_lt
  · rw [← h1] at hz_eq; exact Or.inl hz_eq.symm
  · rcases eq_or_lt_of_le ht2 with h2 | ht2_lt
    · rw [h2] at hz_eq; exact Or.inr hz_eq.symm
    · exfalso
      have hM_inj : InjOn (moebiusAtOriginInv f n) Complex.unitCircleSet := by
        intro z₁ hz₁ z₂ hz₂ heq
        have h1 := congrArg (moebiusAtOrigin f n) heq
        rwa [moebiusAtOrigin_moebiusAtOriginInv_of_mem_closedBall hmaps n
            (mem_closedBall_zero_iff.mpr (Complex.mem_unitCircleSet_iff.mp hz₁).le),
          moebiusAtOrigin_moebiusAtOriginInv_of_mem_closedBall hmaps n
            (mem_closedBall_zero_iff.mpr (Complex.mem_unitCircleSet_iff.mp hz₂).le)] at h1
      have hM_cont : Continuous (fun u : ℝ ↦ moebiusAtOriginInv f n (Complex.unitCircleParam u)) :=
        continuous_iff_continuousAt.mpr fun u ↦
          (continuousAt_moebiusAtOriginInv_of_mem_unitCircleSet hmaps n
            (Complex.unitCircleParam_mem_unitCircleSet u)).comp
            (Complex.continuous_unitCircleParam.tendsto u)
      obtain ⟨sθ, ⟨hαsθ, hsθβ⟩, hsθ_eq⟩ := hsub2'
        ⟨Complex.unitCircleParam θ, ⟨θ, ⟨le_rfl, hθφ.le⟩, rfl⟩, rfl⟩
      obtain ⟨sφ, ⟨hαsφ, hsφβ⟩, hsφ_eq⟩ := hsub2'
        ⟨Complex.unitCircleParam φ, ⟨φ, ⟨hθφ.le, le_rfl⟩, rfl⟩, rfl⟩
      have hα_lt_sθ : α < sθ := lt_of_le_of_ne hαsθ fun h ↦ ht1_lt.ne
        (unitCircleParam_eq_of_sub_lt_two_pi ht1_lt.le (by linarith)
          (hM_inj (Complex.unitCircleParam_mem_unitCircleSet θ)
            (Complex.unitCircleParam_mem_unitCircleSet t)
            (hsθ_eq.symm.trans ((h ▸ hz_eq).symm))))
      have hα_lt_sφ : α < sφ := lt_of_le_of_ne hαsφ fun h ↦ ht2_lt.ne
        (unitCircleParam_eq_of_sub_lt_two_pi ht2_lt.le (by linarith)
          (hM_inj (Complex.unitCircleParam_mem_unitCircleSet t)
            (Complex.unitCircleParam_mem_unitCircleSet φ)
            ((h ▸ hz_eq).trans hsφ_eq)))
      set m : ℝ := α + min (sθ - α) (sφ - α) / 2
      have hαm : α < m := by
        have : 0 < min (sθ - α) (sφ - α) := lt_min (by linarith) (by linarith)
        dsimp [m]; linarith
      have hmsθ : m < sθ := by
        have : min (sθ - α) (sφ - α) ≤ sθ - α := min_le_left _ _
        dsimp [m]; linarith
      have hmsφ : m < sφ := by
        have : min (sθ - α) (sφ - α) ≤ sφ - α := min_le_right _ _
        dsimp [m]; linarith
      let F₁ : Set ℂ := Complex.unitCircleParam '' Icc α m
      let F₂ : Set ℂ := Complex.unitCircleParam '' Icc m β
      have hF₁ : IsClosed F₁ :=
        (isCompact_Icc.image Complex.continuous_unitCircleParam).isClosed
      have hF₂ : IsClosed F₂ :=
        (isCompact_Icc.image Complex.continuous_unitCircleParam).isClosed
      let g : ℝ → ℂ := fun u ↦ moebiusAtOriginInv f n (Complex.unitCircleParam u)
      have hF_inter : ∀ u : ℝ, u ∈ Icc θ φ → g u ∉ F₁ ∩ F₂ →
          u ∈ (g ⁻¹' F₂)ᶜ ∪ (g ⁻¹' F₁)ᶜ := fun u _ hnot ↦ by
        by_cases h2 : g u ∈ F₂
        · right; exact fun h1 ↦ hnot ⟨h1, h2⟩
        · left; exact h2
      have hF_eq_m : ∀ u : ℝ, g u ∈ F₁ ∩ F₂ → g u = Complex.unitCircleParam m := by
        rintro u ⟨⟨r₁, hr₁, hr₁_eq⟩, ⟨r₂, hr₂, hr₂_eq⟩⟩
        have hr_eq : r₁ = r₂ := unitCircleParam_eq_of_sub_lt_two_pi (hr₁.2.trans hr₂.1)
          (by linarith [hr₁.1, hr₂.2]) (hr₁_eq.trans hr₂_eq.symm)
        rw [← hr₁_eq, show r₁ = m by linarith [hr₁.2, hr₂.1]]
      have hcover1 : Icc θ t ⊆ (g ⁻¹' F₂)ᶜ ∪ (g ⁻¹' F₁)ᶜ := by
        intro u hu
        by_cases hgm : g u = Complex.unitCircleParam m
        · exfalso
          have hu_ne_t : u ≠ t := fun h ↦ hαm.ne
            (unitCircleParam_eq_of_sub_lt_two_pi hαm.le (by linarith)
              (hz_eq.symm.trans (h ▸ hgm)))
          have hθ_in : θ ∈ Icc θ t ∩ (g ⁻¹' F₁)ᶜ := by
            refine ⟨⟨le_rfl, ht1_lt.le⟩, ?_⟩
            rintro ⟨r₁, hr₁, hr₁_eq⟩
            have heq := unitCircleParam_eq_of_abs_sub_lt_two_pi (by linarith [hr₁.1, hsθβ])
              (by linarith [hr₁.2, hαsθ]) (hsθ_eq.trans hr₁_eq.symm)
            linarith [hr₁.2]
          have ht_in : t ∈ Icc θ t ∩ (g ⁻¹' F₂)ᶜ := by
            refine ⟨⟨ht1_lt.le, le_rfl⟩, ?_⟩
            rintro ⟨r₂, hr₂, hr₂_eq⟩
            have heq := unitCircleParam_eq_of_sub_lt_two_pi (hαm.le.trans hr₂.1)
              (by linarith [hr₂.2]) (hr₂_eq.trans hz_eq).symm
            linarith [hr₂.1]
          have hsub_cov : Icc t φ ⊆ (g ⁻¹' F₂)ᶜ ∪ (g ⁻¹' F₁)ᶜ := by
            intro v hv
            by_cases hvm : g v = Complex.unitCircleParam m
            · have hv_eq_u : v = u := by
                have h_inj := hM_inj (Complex.unitCircleParam_mem_unitCircleSet v)
                  (Complex.unitCircleParam_mem_unitCircleSet u) (hvm.trans hgm.symm)
                exact unitCircleParam_eq_of_abs_sub_lt_two_pi
                  (by linarith [hv.2, hu.1]) (by linarith [hu.2, hv.1]) h_inj
              exact (hu_ne_t (le_antisymm hu.2 (hv_eq_u ▸ hv.1))).elim
            · exact hF_inter v ⟨ht1_lt.le.trans hv.1, hv.2⟩ fun hinter ↦ hvm (hF_eq_m v hinter)
          have hφ_in : φ ∈ Icc t φ ∩ (g ⁻¹' F₁)ᶜ := by
            refine ⟨⟨ht2_lt.le, le_rfl⟩, ?_⟩
            rintro ⟨r₁, hr₁, hr₁_eq⟩
            have heq := unitCircleParam_eq_of_abs_sub_lt_two_pi (by linarith [hr₁.1, hsφβ])
              (by linarith [hr₁.2, hαsφ]) (hsφ_eq.trans hr₁_eq.symm)
            linarith [hr₁.2]
          obtain ⟨w, hw_mem, hw2, hw1⟩ := isPreconnected_Icc _ _
            (hF₂.preimage hM_cont).isOpen_compl (hF₁.preimage hM_cont).isOpen_compl
            hsub_cov ⟨t, ⟨le_rfl, ht2_lt.le⟩, ht_in.2⟩ ⟨φ, hφ_in⟩
          obtain ⟨s, ⟨hsα, hsβ⟩, hs_eq⟩ := hsub2'
            ⟨Complex.unitCircleParam w, ⟨w, ⟨ht1_lt.le.trans hw_mem.1, hw_mem.2⟩, rfl⟩, rfl⟩
          by_cases hsm : s ≤ m
          · exact hw1 ⟨s, ⟨hsα, hsm⟩, hs_eq⟩
          · exact hw2 ⟨s, ⟨le_of_not_ge hsm, hsβ⟩, hs_eq⟩
        · exact hF_inter u ⟨hu.1, hu.2.trans ht2_lt.le⟩ fun hinter ↦ hgm (hF_eq_m u hinter)
      have hθ_in : θ ∈ Icc θ t ∩ (g ⁻¹' F₁)ᶜ := by
        refine ⟨⟨le_rfl, ht1_lt.le⟩, ?_⟩
        rintro ⟨r₁, hr₁, hr₁_eq⟩
        have heq := unitCircleParam_eq_of_abs_sub_lt_two_pi (by linarith [hr₁.1, hsθβ])
          (by linarith [hr₁.2, hαsθ]) (hsθ_eq.trans hr₁_eq.symm)
        linarith [hr₁.2]
      have ht_in : t ∈ Icc θ t ∩ (g ⁻¹' F₂)ᶜ := by
        refine ⟨⟨ht1_lt.le, le_rfl⟩, ?_⟩
        rintro ⟨r₂, hr₂, hr₂_eq⟩
        have heq := unitCircleParam_eq_of_sub_lt_two_pi (hαm.le.trans hr₂.1)
          (by linarith [hr₂.2]) (hr₂_eq.trans hz_eq).symm
        linarith [hr₂.1]
      obtain ⟨u, hu, hu2, hu1⟩ := isPreconnected_Icc _ _
        (hF₂.preimage hM_cont).isOpen_compl (hF₁.preimage hM_cont).isOpen_compl
        hcover1 ⟨t, ht_in⟩ ⟨θ, hθ_in⟩
      obtain ⟨s, ⟨hsα, hsβ⟩, hs_eq⟩ := hsub2'
        ⟨Complex.unitCircleParam u, ⟨u, ⟨hu.1, hu.2.trans ht2_lt.le⟩, rfl⟩, rfl⟩
      by_cases hsm : s ≤ m
      · exact hu1 ⟨s, ⟨hsα, hsm⟩, hs_eq⟩
      · exact hu2 ⟨s, ⟨le_of_not_ge hsm, hsβ⟩, hs_eq⟩

private lemma mem_openCircleArc_of_gt_two_pi_sub {α β : ℝ} (hαβ : α < β) (hβα : β < α + 2 * π)
    {w : ℂ} (hw : w ∈ Complex.unitCircleSet)
    (hgt : 2 * π - (β - α) < ‖w - Complex.unitCircleParam α‖) :
    w ∈ openCircleArc α β := by
  by_contra hnot
  obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_unitCircleParam_eq hw α
  have hge : β ≤ t := by
    by_contra hlt
    push Not at hlt
    have hne : t ≠ α := by
      intro h_eq
      rw [h_eq, sub_self, norm_zero] at hgt
      linarith [Real.two_pi_pos]
    exact hnot ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), hlt⟩, rfl⟩
  have hnorm : ‖Complex.unitCircleParam t - Complex.unitCircleParam α‖ ≤ 2 * π - (β - α) := by
    have hper : Complex.unitCircleParam α = Complex.unitCircleParam (α + 2 * π) :=
      (unitCircleParam_periodic α).symm
    rw [hper, norm_sub_rev,
      norm_unitCircleParam_sub_unitCircleParam ht.2.le (by linarith [ht.1])]
    have hsin : Real.sin ((α + 2 * π - t) / 2) ≤ (α + 2 * π - t) / 2 :=
      Real.sin_le (by linarith [ht.2])
    linarith
  linarith

private lemma norm_moebiusAtOriginInv_add_denjoyWolff_le {f : ℂ → ℂ} {p : ℂ}
    (hp : p ∈ Complex.unitCircleSet) (n : ℕ) {w : ℂ} (hw : w ∈ Complex.unitCircleSet)
    {r : ℝ} (hr0 : 0 < r) (hwp : ‖w - p‖ = r)
    (hsmall : (‖p - f^[n] 0‖ / r) * (1 + r) < 1) :
    ‖moebiusAtOriginInv f n w + p‖ ≤
      ((‖p - f^[n] 0‖ / r) * (2 + r)) / (1 - (‖p - f^[n] 0‖ / r) * (1 + r)) := by
  have hp1 : ‖p‖ = 1 := Complex.mem_unitCircleSet_iff.mp hp
  have hw1 : ‖w‖ = 1 := Complex.mem_unitCircleSet_iff.mp hw
  have hpc : starRingEnd ℂ p * p = 1 := by rw [Complex.conj_mul', hp1]; norm_num
  set δ : ℂ := w - p
  set γ : ℂ := f^[n] 0 - p
  have hδn : ‖δ‖ = r := hwp
  have hγn : ‖γ‖ = ‖p - f^[n] 0‖ := norm_sub_rev (f^[n] 0) p
  have hw_eq : w = p + δ := by dsimp [δ]; ring
  have ha_eq : f^[n] 0 = p + γ := by dsimp [γ]; ring
  have hden_eq : (1 : ℂ) - starRingEnd ℂ (f^[n] 0) * w =
      -(starRingEnd ℂ p * δ + starRingEnd ℂ γ * (p + δ)) := by
    rw [ha_eq, hw_eq]
    simp only [map_add]
    calc (1 : ℂ) - (starRingEnd ℂ p + starRingEnd ℂ γ) * (p + δ)
        = (1 - starRingEnd ℂ p * p) - (starRingEnd ℂ p * δ + starRingEnd ℂ γ * (p + δ)) := by
          ring
      _ = -(starRingEnd ℂ p * δ + starRingEnd ℂ γ * (p + δ)) := by rw [hpc, sub_self, zero_sub]
  have hden_ge : r * (1 - (‖p - f^[n] 0‖ / r) * (1 + r)) ≤
      ‖(1 : ℂ) - starRingEnd ℂ (f^[n] 0) * w‖ := by
    rw [hden_eq, norm_neg]
    have htri : ‖starRingEnd ℂ p * δ‖ - ‖starRingEnd ℂ γ * (p + δ)‖ ≤
        ‖starRingEnd ℂ p * δ + starRingEnd ℂ γ * (p + δ)‖ := by
      have := norm_sub_norm_le (starRingEnd ℂ p * δ) (-(starRingEnd ℂ γ * (p + δ)))
      simpa [sub_neg_eq_add, norm_neg] using this
    have h1 : ‖starRingEnd ℂ p * δ‖ = r := by
      rw [norm_mul, Complex.norm_conj, hp1, one_mul, hδn]
    have h2 : ‖starRingEnd ℂ γ * (p + δ)‖ ≤ ‖p - f^[n] 0‖ * (1 + r) := by
      rw [norm_mul, Complex.norm_conj, hγn]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖p + δ‖ ≤ ‖p‖ + ‖δ‖ := norm_add_le _ _
        _ = 1 + r := by rw [hp1, hδn]
    have heq : r * (1 - (‖p - f^[n] 0‖ / r) * (1 + r)) = r - ‖p - f^[n] 0‖ * (1 + r) := by
      field_simp [hr0.ne']
    linarith
  have hden_pos : 0 < r * (1 - (‖p - f^[n] 0‖ / r) * (1 + r)) :=
    mul_pos hr0 (sub_pos.mpr hsmall)
  have hden_ne : (1 : ℂ) - starRingEnd ℂ (f^[n] 0) * w ≠ 0 :=
    norm_pos_iff.mp (hden_pos.trans_le hden_ge)
  have hsum_eq : moebiusAtOriginInv f n w + p =
      (-γ - starRingEnd ℂ γ * p * (p + δ)) / (1 - starRingEnd ℂ (f^[n] 0) * w) := by
    rw [moebiusAtOriginInv_def]
    rw [div_add' _ _ _ hden_ne, hden_eq, ha_eq, hw_eq]
    congr 1
    calc (p + δ) - (p + γ) + p * -(starRingEnd ℂ p * δ + starRingEnd ℂ γ * (p + δ))
        = δ - γ - (p * starRingEnd ℂ p) * δ - starRingEnd ℂ γ * p * (p + δ) := by ring
      _ = -γ - starRingEnd ℂ γ * p * (p + δ) := by rw [mul_comm p (starRingEnd ℂ p), hpc]; ring
  have hnum_le : ‖-γ - starRingEnd ℂ γ * p * (p + δ)‖ ≤ ‖p - f^[n] 0‖ * (2 + r) := by
    calc ‖-γ - starRingEnd ℂ γ * p * (p + δ)‖
        ≤ ‖-γ‖ + ‖starRingEnd ℂ γ * p * (p + δ)‖ := norm_sub_le _ _
      _ = ‖γ‖ + ‖γ‖ * ‖p‖ * ‖p + δ‖ := by
          rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj]
      _ ≤ ‖p - f^[n] 0‖ + ‖p - f^[n] 0‖ * 1 * (1 + r) := by
          rw [hγn, hp1]
          refine add_le_add le_rfl
            (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) zero_le_one))
          calc ‖p + δ‖ ≤ ‖p‖ + ‖δ‖ := norm_add_le _ _
            _ = 1 + r := by rw [hp1, hδn]
      _ = ‖p - f^[n] 0‖ * (2 + r) := by ring
  rw [hsum_eq, norm_div]
  calc ‖-γ - starRingEnd ℂ γ * p * (p + δ)‖ / ‖(1 : ℂ) - starRingEnd ℂ (f^[n] 0) * w‖
      ≤ (‖p - f^[n] 0‖ * (2 + r)) / (r * (1 - (‖p - f^[n] 0‖ / r) * (1 + r))) :=
        div_le_div₀ (mul_nonneg (norm_nonneg _) (by linarith)) hnum_le hden_pos hden_ge
    _ = ((‖p - f^[n] 0‖ / r) * (2 + r)) / (1 - (‖p - f^[n] 0‖ / r) * (1 + r)) := by
        field_simp [hr0.ne']

private lemma norm_moebiusAtOriginInv_denjoyWolff_add_denjoyWolff_ge {f : ℂ → ℂ} {p : ℂ}
    (hf : IsHyperbolic f p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ ‖moebiusAtOriginInv f n p + p‖ := by
  have hp : p ∈ Complex.unitCircleSet := hf.denjoyWolff_mem_unitCircleSet
  have hp1 : ‖p‖ = 1 := Complex.mem_unitCircleSet_iff.mp hp
  have hpc : starRingEnd ℂ p * p = 1 := by rw [Complex.conj_mul', hp1]; norm_num
  obtain ⟨M, hM, hstolz⟩ := iterate_zero_mem_stolzRegion_of_isHyperbolic hf
  have hconv : Tendsto (fun n : ℕ ↦ f^[n] 0) atTop (𝓝 p) :=
    hf.isDenjoyWolffPoint.2 0 (mem_ball_self one_pos)
  refine ⟨1 / (2 * M), by positivity, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hconv (1 / (2 * M)) (by positivity)] with n hn
  set γ : ℂ := f^[n] 0 - p
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr fun h0 ↦
    (mem_ball_zero_iff.mp (hf.mapsTo.iterate n (mem_ball_self one_pos))).ne
      (by rw [sub_eq_zero.mp h0, hp1])
  have hγ_lt : ‖γ‖ < 1 / (2 * M) := by simpa [γ, dist_eq_norm] using hn
  have ha_eq : f^[n] 0 = p + γ := by dsimp [γ]; ring
  have hden_eq : (1 : ℂ) - starRingEnd ℂ (f^[n] 0) * p = -(starRingEnd ℂ γ * p) := by
    rw [ha_eq, map_add, add_mul, sub_add_eq_sub_sub, hpc, sub_self, zero_sub]
  have hden_ne : (1 : ℂ) - starRingEnd ℂ (f^[n] 0) * p ≠ 0 := by
    rw [hden_eq, neg_ne_zero]
    refine mul_ne_zero ?_ (norm_pos_iff.mp (by rw [hp1]; exact zero_lt_one))
    rw [ne_eq, map_eq_zero]
    exact norm_pos_iff.mp hγ_pos
  have hsum_eq : moebiusAtOriginInv f n p + p =
      (γ + starRingEnd ℂ γ * p ^ 2) / (starRingEnd ℂ γ * p) := by
    have hpγ_ne : starRingEnd ℂ γ * p ≠ 0 := neg_ne_zero.mp (by rwa [← hden_eq])
    rw [moebiusAtOriginInv_def]
    rw [div_add' _ _ _ hden_ne, hden_eq, ha_eq]
    rw [div_eq_div_iff (neg_ne_zero.mpr hpγ_ne) hpγ_ne]
    ring
  have hnorm_sum : ‖moebiusAtOriginInv f n p + p‖ = 2 * |(starRingEnd ℂ p * γ).re| / ‖γ‖ := by
    rw [hsum_eq, norm_div, norm_mul, Complex.norm_conj, hp1, mul_one]
    congr 1
    have hfactor : γ + starRingEnd ℂ γ * p ^ 2 =
        p * (starRingEnd ℂ p * γ + starRingEnd ℂ (starRingEnd ℂ p * γ)) := by
      simp only [map_mul, Complex.conj_conj]
      calc γ + starRingEnd ℂ γ * p ^ 2
          = (starRingEnd ℂ p * p) * γ + p * (p * starRingEnd ℂ γ) := by rw [hpc]; ring
        _ = p * (starRingEnd ℂ p * γ + p * starRingEnd ℂ γ) := by ring
    rw [hfactor, norm_mul, hp1, one_mul, Complex.add_conj, Complex.norm_real, norm_mul,
      Real.norm_ofNat, Real.norm_eq_abs]
  have hstolz_n := (Complex.mem_stolzRegion_iff.mp (hstolz n)).2
  rw [norm_sub_rev] at hstolz_n
  have h1z2 : 1 - ‖f^[n] 0‖ ^ 2 = -2 * (starRingEnd ℂ p * γ).re - ‖γ‖ ^ 2 := by
    have hnsq : ‖f^[n] 0‖ ^ 2 = Complex.normSq (p + γ) := by
      rw [ha_eq, Complex.normSq_eq_norm_sq]
    rw [hnsq, Complex.normSq_add, Complex.normSq_eq_norm_sq, hp1, one_pow,
      Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hre_ge : ‖γ‖ / M ≤ 2 * |(starRingEnd ℂ p * γ).re| + ‖γ‖ ^ 2 := by
    have h1 : ‖γ‖ / M ≤ 1 - ‖f^[n] 0‖ := (div_le_iff₀ (by linarith)).mpr (by linarith [hstolz_n.le])
    have h2 : 1 - ‖f^[n] 0‖ ≤ 1 - ‖f^[n] 0‖ ^ 2 := by
      have hz := norm_nonneg (f^[n] 0)
      have hz1 : ‖f^[n] 0‖ < 1 := mem_ball_zero_iff.mp (hf.mapsTo.iterate n (mem_ball_self one_pos))
      nlinarith
    have h3 : -2 * (starRingEnd ℂ p * γ).re ≤ 2 * |(starRingEnd ℂ p * γ).re| := by
      linarith [neg_abs_le (starRingEnd ℂ p * γ).re]
    linarith [h1, h2, h1z2, h3, sq_nonneg ‖γ‖]
  have hsq_le : ‖γ‖ ^ 2 ≤ ‖γ‖ / (2 * M) := by
    calc ‖γ‖ ^ 2 = ‖γ‖ * ‖γ‖ := sq ‖γ‖
      _ ≤ ‖γ‖ * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hγ_lt.le hγ_pos.le
      _ = ‖γ‖ / (2 * M) := by ring
  rw [hnorm_sum, le_div_iff₀ hγ_pos]
  set x : ℝ := ‖γ‖ / (2 * M)
  have heq2 : (1 / (2 * M)) * ‖γ‖ = x := by dsimp [x]; ring
  have heq3 : ‖γ‖ / M = x * 2 := by dsimp [x]; ring
  rw [heq2]
  rw [heq3] at hre_ge
  calc x = x * 2 - x := by ring
    _ ≤ (2 * |(starRingEnd ℂ p * γ).re| + ‖γ‖ ^ 2) - ‖γ‖ ^ 2 := sub_le_sub hre_ge hsq_le
    _ = 2 * |(starRingEnd ℂ p * γ).re| := by ring

private lemma tendsto_moebiusAtOriginInv_neg_denjoyWolff {f : ℂ → ℂ} {p : ℂ}
    (hf : IsHyperbolic f p) :
    Tendsto (fun n : ℕ ↦ moebiusAtOriginInv f n (-p)) atTop (𝓝 (-p)) := by
  have hp : p ∈ Complex.unitCircleSet := hf.denjoyWolff_mem_unitCircleSet
  have hp1 : ‖p‖ = 1 := Complex.mem_unitCircleSet_iff.mp hp
  have hpc : starRingEnd ℂ p * p = 1 := by rw [Complex.conj_mul', hp1]; norm_num
  have hconv : Tendsto (fun n : ℕ ↦ f^[n] 0) atTop (𝓝 p) :=
    hf.isDenjoyWolffPoint.2 0 (mem_ball_self one_pos)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hconv (min (1 / 2) (ε / 2))
    (lt_min (by norm_num) (half_pos hε))] with n hn
  set γ : ℂ := f^[n] 0 - p
  have hγ_lt : ‖γ‖ < min (1 / 2) (ε / 2) := by simpa [γ, dist_eq_norm] using hn
  have hγ_half : ‖γ‖ < 1 / 2 := lt_of_lt_of_le hγ_lt (min_le_left _ _)
  have hγ_eps : ‖γ‖ < ε / 2 := lt_of_lt_of_le hγ_lt (min_le_right _ _)
  have ha_eq : f^[n] 0 = p + γ := by dsimp [γ]; ring
  have hden_eq : (1 : ℂ) - starRingEnd ℂ (f^[n] 0) * (-p) = 2 + starRingEnd ℂ γ * p := by
    rw [ha_eq, map_add]
    calc (1 : ℂ) - (starRingEnd ℂ p + starRingEnd ℂ γ) * (-p)
        = 1 + starRingEnd ℂ p * p + starRingEnd ℂ γ * p := by ring
      _ = 2 + starRingEnd ℂ γ * p := by rw [hpc]; norm_num
  have hden_ge : 3 / 2 ≤ ‖(1 : ℂ) - starRingEnd ℂ (f^[n] 0) * (-p)‖ := by
    rw [hden_eq]
    have htri : ‖(2 : ℂ)‖ - ‖-(starRingEnd ℂ γ * p)‖ ≤ ‖(2 : ℂ) - -(starRingEnd ℂ γ * p)‖ :=
      norm_sub_norm_le _ _
    rw [sub_neg_eq_add, norm_neg, Complex.norm_ofNat, norm_mul, Complex.norm_conj, hp1,
      mul_one] at htri
    linarith
  have hden_ne : (1 : ℂ) - starRingEnd ℂ (f^[n] 0) * (-p) ≠ 0 :=
    norm_pos_iff.mp (by linarith)
  have hdiff : moebiusAtOriginInv f n (-p) - (-p) =
      (γ * (p * starRingEnd ℂ p - 1) + (starRingEnd ℂ γ * p ^ 2 - γ)) /
        (1 - starRingEnd ℂ (f^[n] 0) * (-p)) := by
    rw [moebiusAtOriginInv_def]
    rw [sub_neg_eq_add, div_add' _ _ _ hden_ne, hden_eq, ha_eq]
    congr 1
    calc -p - (p + γ) + p * (2 + starRingEnd ℂ γ * p)
        = p ^ 2 * starRingEnd ℂ γ - γ := by ring
      _ = (starRingEnd ℂ p * p - 1) * γ + (starRingEnd ℂ γ * p ^ 2 - γ) := by
          rw [hpc, sub_self, zero_mul, zero_add]; ring
      _ = γ * (p * starRingEnd ℂ p - 1) + (starRingEnd ℂ γ * p ^ 2 - γ) := by ring
  rw [dist_eq_norm, hdiff, mul_comm p (starRingEnd ℂ p), hpc, sub_self, mul_zero,
    zero_add, norm_div]
  have hnum_le : ‖starRingEnd ℂ γ * p ^ 2 - γ‖ ≤ 2 * ‖γ‖ := by
    calc ‖starRingEnd ℂ γ * p ^ 2 - γ‖
        ≤ ‖starRingEnd ℂ γ * p ^ 2‖ + ‖γ‖ := norm_sub_le _ _
      _ = 2 * ‖γ‖ := by rw [norm_mul, norm_pow, Complex.norm_conj, hp1, one_pow, mul_one]; ring
  calc ‖starRingEnd ℂ γ * p ^ 2 - γ‖ / ‖(1 : ℂ) - starRingEnd ℂ (f^[n] 0) * (-p)‖
      ≤ (2 * ‖γ‖) / (3 / 2) := div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
    _ < ε := by linarith

private lemma norm_moebiusAtOriginInv_sub_moving_le {f : ℂ → ℂ} {p : ℂ}
    (hp : p ∈ Complex.unitCircleSet) (n : ℕ) (hγ_ne : f^[n] 0 - p ≠ 0)
    {w : ℂ} (hw : w ∈ Complex.unitCircleSet)
    {r : ℝ} (hwp : ‖w - p‖ = r)
    (hsmall : (r / ‖p - f^[n] 0‖) * (1 + ‖p - f^[n] 0‖) < 1) :
    ‖moebiusAtOriginInv f n w - (f^[n] 0 - p) / (p * starRingEnd ℂ (f^[n] 0 - p))‖ ≤
      ((r / ‖p - f^[n] 0‖) * (2 + ‖p - f^[n] 0‖)) /
        (1 - (r / ‖p - f^[n] 0‖) * (1 + ‖p - f^[n] 0‖)) := by
  have hp1 : ‖p‖ = 1 := Complex.mem_unitCircleSet_iff.mp hp
  have hw1 : ‖w‖ = 1 := Complex.mem_unitCircleSet_iff.mp hw
  have hpc : starRingEnd ℂ p * p = 1 := by rw [Complex.conj_mul', hp1]; norm_num
  set δ : ℂ := w - p
  set γ : ℂ := f^[n] 0 - p
  have hδn : ‖δ‖ = r := hwp
  have hγn : ‖γ‖ = ‖p - f^[n] 0‖ := norm_sub_rev (f^[n] 0) p
  have hγ_pos : 0 < ‖p - f^[n] 0‖ := by rw [← hγn]; exact norm_pos_iff.mpr hγ_ne
  have hw_eq : w = p + δ := by dsimp [δ]; ring
  have ha_eq : f^[n] 0 = p + γ := by dsimp [γ]; ring
  have hden_eq : (1 : ℂ) - starRingEnd ℂ (f^[n] 0) * w =
      -(p * starRingEnd ℂ γ + (starRingEnd ℂ p + starRingEnd ℂ γ) * δ) := by
    rw [ha_eq, hw_eq, map_add]
    calc (1 : ℂ) - (starRingEnd ℂ p + starRingEnd ℂ γ) * (p + δ)
        = (1 - starRingEnd ℂ p * p) -
            (p * starRingEnd ℂ γ + (starRingEnd ℂ p + starRingEnd ℂ γ) * δ) := by ring
      _ = -(p * starRingEnd ℂ γ + (starRingEnd ℂ p + starRingEnd ℂ γ) * δ) := by
          rw [hpc, sub_self, zero_sub]
  have hpγ_ne : p * starRingEnd ℂ γ ≠ 0 := by
    refine mul_ne_zero (norm_pos_iff.mp (by rw [hp1]; exact zero_lt_one)) ?_
    rw [ne_eq, map_eq_zero]; exact hγ_ne
  have hden_ge : ‖p - f^[n] 0‖ * (1 - (r / ‖p - f^[n] 0‖) * (1 + ‖p - f^[n] 0‖)) ≤
      ‖(1 : ℂ) - starRingEnd ℂ (f^[n] 0) * w‖ := by
    rw [hden_eq, norm_neg]
    have htri : ‖p * starRingEnd ℂ γ‖ - ‖(starRingEnd ℂ p + starRingEnd ℂ γ) * δ‖ ≤
        ‖p * starRingEnd ℂ γ + (starRingEnd ℂ p + starRingEnd ℂ γ) * δ‖ := by
      have := norm_sub_norm_le (p * starRingEnd ℂ γ) (-((starRingEnd ℂ p + starRingEnd ℂ γ) * δ))
      simpa [sub_neg_eq_add, norm_neg] using this
    have h1 : ‖p * starRingEnd ℂ γ‖ = ‖p - f^[n] 0‖ := by
      rw [norm_mul, hp1, one_mul, Complex.norm_conj, hγn]
    have h2 : ‖(starRingEnd ℂ p + starRingEnd ℂ γ) * δ‖ ≤ r * (1 + ‖p - f^[n] 0‖) := by
      rw [norm_mul, hδn, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by rw [← hδn]; exact norm_nonneg _)
      calc ‖starRingEnd ℂ p + starRingEnd ℂ γ‖
          ≤ ‖starRingEnd ℂ p‖ + ‖starRingEnd ℂ γ‖ := norm_add_le _ _
        _ = 1 + ‖p - f^[n] 0‖ := by rw [Complex.norm_conj, Complex.norm_conj, hp1, hγn]
    have heq : ‖p - f^[n] 0‖ * (1 - (r / ‖p - f^[n] 0‖) * (1 + ‖p - f^[n] 0‖)) =
        ‖p - f^[n] 0‖ - r * (1 + ‖p - f^[n] 0‖) := by
      field_simp [hγ_pos.ne']
    linarith
  have hden_pos : 0 < ‖p - f^[n] 0‖ * (1 - (r / ‖p - f^[n] 0‖) * (1 + ‖p - f^[n] 0‖)) :=
    mul_pos hγ_pos (sub_pos.mpr hsmall)
  have hden_ne : (1 : ℂ) - starRingEnd ℂ (f^[n] 0) * w ≠ 0 :=
    norm_pos_iff.mp (hden_pos.trans_le hden_ge)
  have hdiff : moebiusAtOriginInv f n w - γ / (p * starRingEnd ℂ γ) =
      (δ * (p * starRingEnd ℂ γ + γ * (starRingEnd ℂ p + starRingEnd ℂ γ))) /
        ((1 - starRingEnd ℂ (f^[n] 0) * w) * (p * starRingEnd ℂ γ)) := by
    rw [moebiusAtOriginInv_def]
    rw [div_sub_div _ _ hden_ne hpγ_ne, hden_eq, ha_eq, hw_eq]
    congr 1
    ring
  rw [hdiff, norm_div, norm_mul, norm_mul, norm_mul, hp1, one_mul, Complex.norm_conj, hγn, hδn]
  have hnum_le : r * ‖p * starRingEnd ℂ γ + γ * (starRingEnd ℂ p + starRingEnd ℂ γ)‖ ≤
      r * (‖p - f^[n] 0‖ * (2 + ‖p - f^[n] 0‖)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by rw [← hδn]; exact norm_nonneg _)
    calc ‖p * starRingEnd ℂ γ + γ * (starRingEnd ℂ p + starRingEnd ℂ γ)‖
        ≤ ‖p * starRingEnd ℂ γ‖ + ‖γ * (starRingEnd ℂ p + starRingEnd ℂ γ)‖ := norm_add_le _ _
      _ ≤ ‖p - f^[n] 0‖ + ‖p - f^[n] 0‖ * (1 + ‖p - f^[n] 0‖) := by
          rw [norm_mul, hp1, one_mul, Complex.norm_conj, hγn, norm_mul, hγn]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          calc ‖starRingEnd ℂ p + starRingEnd ℂ γ‖
              ≤ ‖starRingEnd ℂ p‖ + ‖starRingEnd ℂ γ‖ := norm_add_le _ _
            _ = 1 + ‖p - f^[n] 0‖ := by rw [Complex.norm_conj, Complex.norm_conj, hp1, hγn]
      _ = ‖p - f^[n] 0‖ * (2 + ‖p - f^[n] 0‖) := by ring
  calc r * ‖p * starRingEnd ℂ γ + γ * (starRingEnd ℂ p + starRingEnd ℂ γ)‖ /
        (‖(1 : ℂ) - starRingEnd ℂ (f^[n] 0) * w‖ * ‖p - f^[n] 0‖)
      ≤ (r * (‖p - f^[n] 0‖ * (2 + ‖p - f^[n] 0‖))) /
          ((‖p - f^[n] 0‖ * (1 - (r / ‖p - f^[n] 0‖) * (1 + ‖p - f^[n] 0‖))) * ‖p - f^[n] 0‖) :=
        div_le_div₀
          (mul_nonneg (by rw [← hδn]; exact norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (by positivity)))
          hnum_le (mul_pos hden_pos hγ_pos)
          (mul_le_mul_of_nonneg_right hden_ge hγ_pos.le)
    _ = ((r / ‖p - f^[n] 0‖) * (2 + ‖p - f^[n] 0‖)) /
          (1 - (r / ‖p - f^[n] 0‖) * (1 + ‖p - f^[n] 0‖)) := by
        field_simp [hγ_pos.ne']

/-- **Lemma 4.2** (`arXiv:2511.20502v2`, Section 4.2, `main.tex:240–295`): if `f` is a
hyperbolic holomorphic self-map of `𝔻` with Denjoy–Wolff point `p ∈ ∂𝔻`, `r_n > 0` with `r_n → 0`,
and `|p - f^[n] 0| / r_n → 0`, then `I_n = M_n⁻¹(∂𝔻 \ D(p, r_n))` is a shrinking target. -/
theorem isShrinkingTarget_moebius_preimage_compl_ball {f : ℂ → ℂ} {p : ℂ} (hf : IsHyperbolic f p)
    {r : ℕ → ℝ} (hr_pos : ∀ n : ℕ, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hratio : Tendsto (fun n : ℕ ↦ ‖p - f^[n] 0‖ / r n) atTop (𝓝 0)) :
    IsShrinkingTarget
      (fun n : ℕ ↦
        moebiusAtOriginInv f n '' (Complex.unitCircleSet \ unitCircleDiskCap p (r n))) := by
  have hp : p ∈ Complex.unitCircleSet := hf.denjoyWolff_mem_unitCircleSet
  refine ⟨fun n ↦
    (isCircleArc_unitCircleSet_diff_unitCircleDiskCap hp (hr_pos n)).image_moebiusAtOriginInv
      hf.mapsTo n, ?_⟩
  obtain ⟨c, hc0, hc_ev⟩ := norm_moebiusAtOriginInv_denjoyWolff_add_denjoyWolff_ge hf
  obtain ⟨ψ, _, hp_eq⟩ := exists_mem_Ico_unitCircleParam_eq hp 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := min (c / 6) (min (ε / 4) (1 / 2))
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hr2_ev : ∀ᶠ n : ℕ in atTop, r n < 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hr_lim 2 zero_lt_two] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)] at hn
    exact hn
  have hratio_ev : ∀ᶠ n : ℕ in atTop, (‖p - f^[n] 0‖ / r n) * 4 < η / 2 := by
    have hmul : Tendsto (fun n : ℕ ↦ (‖p - f^[n] 0‖ / r n) * 4) atTop (𝓝 0) := by
      simpa using hratio.mul_const 4
    filter_upwards [Metric.tendsto_nhds.mp hmul (η / 2) (half_pos hη0)] with n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (div_nonneg (norm_nonneg _) (hr_pos n).le) (by norm_num))] at hn
    exact hn
  filter_upwards [hr2_ev, hratio_ev, hc_ev] with n hr2 hrat hc_n
  set δ : ℝ := halfChordAngle (r n)
  have hδ0 : 0 < δ := halfChordAngle_pos (hr_pos n)
  have hδpi : δ < π := halfChordAngle_lt_pi hr2
  set θ : ℝ := ψ + δ
  set φ : ℝ := ψ - δ + 2 * π
  have hθφ : θ < φ := by dsimp [θ, φ]; linarith
  have hφθ : φ < θ + 2 * π := by dsimp [θ, φ]; linarith
  have hJn_eq : Complex.unitCircleSet \ unitCircleDiskCap p (r n) = closedCircleArc θ φ := by
    rw [← hp_eq]
    exact unitCircleSet_diff_unitCircleDiskCap_eq_closedCircleArc ψ (hr_pos n) hr2
  set I : Set ℂ := moebiusAtOriginInv f n '' (Complex.unitCircleSet \ unitCircleDiskCap p (r n))
  have hI_eq : I = moebiusAtOriginInv f n '' closedCircleArc θ φ := by dsimp [I]; rw [hJn_eq]
  obtain ⟨α, β, hαβ, hβα, hsub1, hsub2, hsin, _, hα_end⟩ :=
    endpoints_of_moebius_preimage_closed hf.mapsTo n hθφ hφθ
  rw [← hI_eq] at hsub1 hsub2 hsin
  have hsmall : (‖p - f^[n] 0‖ / r n) * (1 + r n) < 1 / 2 := by
    have : (‖p - f^[n] 0‖ / r n) * (1 + r n) ≤ (‖p - f^[n] 0‖ / r n) * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (norm_nonneg _) (hr_pos n).le)
    have : η ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hθ_dist : ‖Complex.unitCircleParam θ - p‖ = r n := by
    rw [← hp_eq]; exact norm_unitCircleParam_add_halfChordAngle_sub (hr_pos n) hr2
  have hφ_dist : ‖Complex.unitCircleParam φ - p‖ = r n := by
    have hper : Complex.unitCircleParam φ = Complex.unitCircleParam (ψ - δ) := by
      dsimp [φ]; exact unitCircleParam_periodic (ψ - δ)
    rw [hper, ← hp_eq]
    exact norm_unitCircleParam_sub_halfChordAngle_sub (hr_pos n) hr2
  have hend_bound : ∀ w : ℂ, w ∈ Complex.unitCircleSet → ‖w - p‖ = r n →
      ‖moebiusAtOriginInv f n w + p‖ < η := fun w hw hwp ↦ by
    have hle := norm_moebiusAtOriginInv_add_denjoyWolff_le hp n hw (hr_pos n) hwp (by linarith)
    have hnum : (‖p - f^[n] 0‖ / r n) * (2 + r n) ≤ (‖p - f^[n] 0‖ / r n) * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (norm_nonneg _) (hr_pos n).le)
    have hden : (1 : ℝ) / 2 ≤ 1 - (‖p - f^[n] 0‖ / r n) * (1 + r n) := by linarith
    have hdiv : ((‖p - f^[n] 0‖ / r n) * (2 + r n)) /
        (1 - (‖p - f^[n] 0‖ / r n) * (1 + r n)) ≤ ((‖p - f^[n] 0‖ / r n) * 4) / (1 / 2) :=
      div_le_div₀ (mul_nonneg (div_nonneg (norm_nonneg _) (hr_pos n).le) (by linarith [hr_pos n]))
        hnum (by norm_num) hden
    linarith
  have hMθ : ‖moebiusAtOriginInv f n (Complex.unitCircleParam θ) + p‖ < η :=
    hend_bound _ (Complex.unitCircleParam_mem_unitCircleSet θ) hθ_dist
  have hMφ : ‖moebiusAtOriginInv f n (Complex.unitCircleParam φ) + p‖ < η :=
    hend_bound _ (Complex.unitCircleParam_mem_unitCircleSet φ) hφ_dist
  have hsin_lt : 2 * Real.sin (arcLength I / 2) < 2 * η := by
    rw [hsin]
    calc ‖moebiusAtOriginInv f n (Complex.unitCircleParam φ) -
            moebiusAtOriginInv f n (Complex.unitCircleParam θ)‖
        = ‖(moebiusAtOriginInv f n (Complex.unitCircleParam φ) + p) -
            (moebiusAtOriginInv f n (Complex.unitCircleParam θ) + p)‖ := by ring_nf
      _ ≤ ‖moebiusAtOriginInv f n (Complex.unitCircleParam φ) + p‖ +
            ‖moebiusAtOriginInv f n (Complex.unitCircleParam θ) + p‖ := norm_sub_le _ _
      _ < η + η := add_lt_add hMφ hMθ
      _ = 2 * η := by ring
  have hα_close : ‖Complex.unitCircleParam α + p‖ < η := by
    rcases hα_end with h1 | h2
    · rw [h1]; exact hMθ
    · rw [h2]; exact hMφ
  have hMp_not_I : moebiusAtOriginInv f n p ∉ I := by
    rintro ⟨z, hz, hz_eq⟩
    have hp_eq_z : p = z := by
      have := congrArg (moebiusAtOrigin f n) hz_eq
      rw [moebiusAtOrigin_moebiusAtOriginInv_of_mem_closedBall hf.mapsTo n
          (mem_closedBall_zero_iff.mpr (Complex.mem_unitCircleSet_iff.mp hp).le),
        moebiusAtOrigin_moebiusAtOriginInv_of_mem_closedBall hf.mapsTo n
          (mem_closedBall_zero_iff.mpr (Complex.mem_unitCircleSet_iff.mp hz.1).le)] at this
      exact this.symm
    subst hp_eq_z
    exact hz.2 ⟨Metric.mem_ball_self (hr_pos n), hp⟩
  have hMp_dist_α : 5 * c / 6 < ‖moebiusAtOriginInv f n p - Complex.unitCircleParam α‖ := by
    have htri : ‖moebiusAtOriginInv f n p + p‖ - ‖Complex.unitCircleParam α + p‖ ≤
        ‖(moebiusAtOriginInv f n p + p) - (Complex.unitCircleParam α + p)‖ :=
      norm_sub_norm_le _ _
    have heq : (moebiusAtOriginInv f n p + p) - (Complex.unitCircleParam α + p) =
        moebiusAtOriginInv f n p - Complex.unitCircleParam α := by ring
    rw [heq] at htri
    have hη_c : η ≤ c / 6 := min_le_left _ _
    linarith
  have hlen_eq : arcLength I = β - α :=
    arcLength_eq_sub_of_isCircleArc hαβ.le hβα.le hsub1 hsub2
  have hnot_gt : ¬ (2 * π - (β - α) < ‖moebiusAtOriginInv f n p - Complex.unitCircleParam α‖) :=
    fun hgt ↦ hMp_not_I (hsub1 (mem_openCircleArc_of_gt_two_pi_sub hαβ hβα
      (mapsTo_unitCircleSet_moebiusAtOriginInv hf.mapsTo n hp) hgt))
  have hlen_pi : arcLength I ≤ π := by
    have : ‖moebiusAtOriginInv f n p - Complex.unitCircleParam α‖ ≤ 2 * π - (β - α) :=
      le_of_not_gt hnot_gt
    by_contra hgt_pi
    push Not at hgt_pi
    have hrem_nn : 0 ≤ π - arcLength I / 2 := by
      have := arcLength_le_two_pi I; linarith
    have hrem_le : π - arcLength I / 2 ≤ π / 2 := by linarith
    have hjordan := Real.mul_le_sin hrem_nn hrem_le
    rw [Real.sin_pi_sub] at hjordan
    have hrem_ge : c / 3 ≤ π - arcLength I / 2 := by linarith
    have hpi_lt4 : π < 4 := Real.pi_lt_four
    have hprod_ge : c / 6 < (2 / π) * (π - arcLength I / 2) := by
      have h1 : (2 / π) * (c / 3) ≤ (2 / π) * (π - arcLength I / 2) :=
        mul_le_mul_of_nonneg_left hrem_ge (by positivity)
      have h2 : c / 6 < (2 / π) * (c / 3) := by
        rw [div_mul_div_comm, div_lt_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.pi_pos]
      linarith
    have hη_c : η ≤ c / 6 := min_le_left _ _
    linarith
  have hlen_bound : arcLength I < ε := by
    have hj := arcLength_le_pi_mul_sin_half hlen_pi
    have hsin_lt_η : Real.sin (arcLength I / 2) < η := by linarith
    have hη_eps : η ≤ ε / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hpi_lt4 : π < 4 := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (arcLength_nonneg I)]
  exact hlen_bound

private lemma openCircleArc_image_moebius_bounds {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ)
    {θ φ α β : ℝ} (hθφ : θ < φ) (hφθ : φ < θ + 2 * π) (hαβ : α < β) (hβα : β < α + 2 * π)
    (hsub1_cl : openCircleArc α β ⊆ moebiusAtOriginInv f n '' closedCircleArc θ φ)
    (hsub2_cl : moebiusAtOriginInv f n '' closedCircleArc θ φ ⊆ closedCircleArc α β)
    (hα_end : Complex.unitCircleParam α = moebiusAtOriginInv f n (Complex.unitCircleParam θ) ∨
      Complex.unitCircleParam α = moebiusAtOriginInv f n (Complex.unitCircleParam φ)) :
    openCircleArc α β ⊆ moebiusAtOriginInv f n '' openCircleArc θ φ ∧
      moebiusAtOriginInv f n '' openCircleArc θ φ ⊆ closedCircleArc α β := by
  have hM_inj : InjOn (moebiusAtOriginInv f n) Complex.unitCircleSet := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := congrArg (moebiusAtOrigin f n) heq
    rwa [moebiusAtOrigin_moebiusAtOriginInv_of_mem_closedBall hmaps n
        (mem_closedBall_zero_iff.mpr (Complex.mem_unitCircleSet_iff.mp hz₁).le),
      moebiusAtOrigin_moebiusAtOriginInv_of_mem_closedBall hmaps n
        (mem_closedBall_zero_iff.mpr (Complex.mem_unitCircleSet_iff.mp hz₂).le)] at h1
  have hM_cont : Continuous (fun u : ℝ ↦ moebiusAtOriginInv f n (Complex.unitCircleParam u)) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (continuousAt_moebiusAtOriginInv_of_mem_unitCircleSet hmaps n
        (Complex.unitCircleParam_mem_unitCircleSet u)).comp
        (Complex.continuous_unitCircleParam.tendsto u)
  have hnot_α : Complex.unitCircleParam α ∉ openCircleArc α β := by
    rintro ⟨t, ⟨ht1, ht2⟩, ht_eq⟩
    exact ht1.ne (unitCircleParam_eq_of_sub_lt_two_pi ht1.le (by linarith) ht_eq.symm)
  have hnot_β : Complex.unitCircleParam β ∉ openCircleArc α β := by
    rintro ⟨t, ⟨ht1, ht2⟩, ht_eq⟩
    exact ht2.ne (unitCircleParam_eq_of_sub_lt_two_pi ht2.le (by linarith) ht_eq)
  have hβ_end : Complex.unitCircleParam β = moebiusAtOriginInv f n (Complex.unitCircleParam θ) ∨
      Complex.unitCircleParam β = moebiusAtOriginInv f n (Complex.unitCircleParam φ) := by
    have hβ_in_cl : Complex.unitCircleParam β ∈ moebiusAtOriginInv f n '' closedCircleArc θ φ := by
      by_contra hnot_cl
      have hcl_is : IsClosed (moebiusAtOriginInv f n '' closedCircleArc θ φ) :=
        ((isCompact_Icc.image Complex.continuous_unitCircleParam).image_of_continuousOn
          (fun z hz ↦ (continuousAt_moebiusAtOriginInv_of_mem_unitCircleSet hmaps n
            (closedCircleArc_subset_unitCircleSet θ φ hz)).continuousWithinAt)).isClosed
      have hlim : Tendsto (fun m : ℕ ↦ Complex.unitCircleParam (β - (β - α) / ((m : ℝ) + 2)))
          atTop (𝓝 (Complex.unitCircleParam β)) := by
        have h0 : Tendsto (fun m : ℕ ↦ β - (β - α) / ((m : ℝ) + 2)) atTop (𝓝 β) := by
          have hdiv : Tendsto (fun m : ℕ ↦ (β - α) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
          simpa using (tendsto_const_nhds (x := β)).sub hdiv
        exact (Complex.continuous_unitCircleParam.tendsto β).comp h0
      have hev_mem : ∀ m : ℕ,
          Complex.unitCircleParam (β - (β - α) / ((m : ℝ) + 2)) ∈
            moebiusAtOriginInv f n '' closedCircleArc θ φ := fun m ↦ by
        refine hsub1_cl ⟨β - (β - α) / ((m : ℝ) + 2), ⟨?_, ?_⟩, rfl⟩
        · have hlt_m : (β - α) / ((m : ℝ) + 2) < β - α := div_lt_self (by linarith) (by linarith)
          linarith
        · have : 0 < (β - α) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
          linarith
      exact hnot_cl (hcl_is.mem_of_tendsto hlim (Eventually.of_forall hev_mem))
    obtain ⟨z, ⟨t₀, ⟨ht1, ht2⟩, rfl⟩, hz_eq⟩ := hβ_in_cl
    rcases eq_or_lt_of_le ht1 with h1 | ht1_lt
    · rw [← h1] at hz_eq; exact Or.inl hz_eq.symm
    · rcases eq_or_lt_of_le ht2 with h2 | ht2_lt
      · rw [h2] at hz_eq; exact Or.inr hz_eq.symm
      · exfalso
        rcases hα_end with hα_θ | hα_φ
        · obtain ⟨γ, ⟨hαγ, hγβ⟩, hγ_eq⟩ := hsub2_cl
            ⟨Complex.unitCircleParam φ, ⟨φ, ⟨hθφ.le, le_rfl⟩, rfl⟩, rfl⟩
          have hγα : γ ≠ α := fun h ↦ hθφ.ne
            (unitCircleParam_eq_of_sub_lt_two_pi hθφ.le hφθ
              (hM_inj (Complex.unitCircleParam_mem_unitCircleSet θ)
                (Complex.unitCircleParam_mem_unitCircleSet φ)
                (hα_θ.symm.trans (h ▸ hγ_eq))))
          have hγβ' : γ ≠ β := fun h ↦ ht2_lt.ne
            (unitCircleParam_eq_of_sub_lt_two_pi ht2_lt.le (by linarith)
              (hM_inj (Complex.unitCircleParam_mem_unitCircleSet t₀)
                (Complex.unitCircleParam_mem_unitCircleSet φ)
                (hz_eq.trans (h ▸ hγ_eq))))
          let F₁ : Set ℂ := Complex.unitCircleParam '' Icc α γ
          let F₂ : Set ℂ := Complex.unitCircleParam '' Icc γ β
          have hF₁ : IsClosed F₁ :=
            (isCompact_Icc.image Complex.continuous_unitCircleParam).isClosed
          have hF₂ : IsClosed F₂ :=
            (isCompact_Icc.image Complex.continuous_unitCircleParam).isClosed
          let g : ℝ → ℂ := fun u ↦ moebiusAtOriginInv f n (Complex.unitCircleParam u)
          have hcover : Icc θ t₀ ⊆ (g ⁻¹' F₂)ᶜ ∪ (g ⁻¹' F₁)ᶜ := by
            intro u hu
            obtain ⟨s, ⟨hsα, hsβ⟩, hs_eq⟩ := hsub2_cl
              ⟨Complex.unitCircleParam u, ⟨u, ⟨hu.1, hu.2.trans ht2_lt.le⟩, rfl⟩, rfl⟩
            have hne_γ : s ≠ γ := fun h ↦ (lt_of_le_of_lt hu.2 ht2_lt).ne
              (unitCircleParam_eq_of_sub_lt_two_pi (hu.2.trans ht2_lt.le) (by linarith [hφθ, hu.1])
                (hM_inj (Complex.unitCircleParam_mem_unitCircleSet u)
                  (Complex.unitCircleParam_mem_unitCircleSet φ)
                  (hs_eq.symm.trans (h ▸ hγ_eq))))
            by_cases hsγ : s < γ
            · left
              rintro ⟨s₂, ⟨hs₂1, hs₂2⟩, hs₂_eq⟩
              have heq_s := unitCircleParam_eq_of_abs_sub_lt_two_pi
                (by linarith [hsα, hs₂2]) (by linarith [hsβ, hs₂1]) (hs_eq.trans hs₂_eq.symm)
              linarith
            · right
              rintro ⟨s₁, ⟨hs₁1, hs₁2⟩, hs₁_eq⟩
              have heq_s := unitCircleParam_eq_of_abs_sub_lt_two_pi
                (by linarith [hs₁1, hsβ]) (by linarith [hs₁2, hsα]) (hs₁_eq.trans hs_eq.symm)
              exact hne_γ (by linarith)
          have hθ_in : θ ∈ Icc θ t₀ ∩ (g ⁻¹' F₂)ᶜ := by
            refine ⟨⟨le_rfl, ht1_lt.le⟩, ?_⟩
            rintro ⟨s₂, ⟨hs₂1, hs₂2⟩, hs₂_eq⟩
            have heq_s := unitCircleParam_eq_of_abs_sub_lt_two_pi
              (by linarith [hs₂2]) (by linarith [hs₂1]) (hα_θ.trans hs₂_eq.symm)
            exact hγα (by linarith)
          have ht₀_in : t₀ ∈ Icc θ t₀ ∩ (g ⁻¹' F₁)ᶜ := by
            refine ⟨⟨ht1_lt.le, le_rfl⟩, ?_⟩
            rintro ⟨s₁, ⟨hs₁1, hs₁2⟩, hs₁_eq⟩
            have heq_s := unitCircleParam_eq_of_abs_sub_lt_two_pi
              (by linarith [hs₁1]) (by linarith [hs₁2]) (hs₁_eq.trans hz_eq)
            exact hγβ' (by linarith)
          obtain ⟨u, hu, hu2, hu1⟩ := isPreconnected_Icc _ _
            (hF₂.preimage hM_cont).isOpen_compl (hF₁.preimage hM_cont).isOpen_compl
            hcover ⟨θ, hθ_in⟩ ⟨t₀, ht₀_in⟩
          obtain ⟨s, ⟨hsα, hsβ⟩, hs_eq⟩ := hsub2_cl
            ⟨Complex.unitCircleParam u, ⟨u, ⟨hu.1, hu.2.trans ht2_lt.le⟩, rfl⟩, rfl⟩
          by_cases hsγ : s ≤ γ
          · exact hu1 ⟨s, ⟨hsα, hsγ⟩, hs_eq⟩
          · exact hu2 ⟨s, ⟨le_of_not_ge hsγ, hsβ⟩, hs_eq⟩
        · obtain ⟨γ, ⟨hαγ, hγβ⟩, hγ_eq⟩ := hsub2_cl
            ⟨Complex.unitCircleParam θ, ⟨θ, ⟨le_rfl, hθφ.le⟩, rfl⟩, rfl⟩
          have hγα : γ ≠ α := fun h ↦ hθφ.ne
            (unitCircleParam_eq_of_sub_lt_two_pi hθφ.le hφθ
              (hM_inj (Complex.unitCircleParam_mem_unitCircleSet θ)
                (Complex.unitCircleParam_mem_unitCircleSet φ)
                (hγ_eq.symm.trans (h ▸ hα_φ))))
          have hγβ' : γ ≠ β := fun h ↦ ht1_lt.ne
            (unitCircleParam_eq_of_sub_lt_two_pi ht1_lt.le (by linarith)
              (hM_inj (Complex.unitCircleParam_mem_unitCircleSet θ)
                (Complex.unitCircleParam_mem_unitCircleSet t₀)
                (hγ_eq.symm.trans (h ▸ hz_eq.symm))))
          let F₁ : Set ℂ := Complex.unitCircleParam '' Icc α γ
          let F₂ : Set ℂ := Complex.unitCircleParam '' Icc γ β
          have hF₁ : IsClosed F₁ :=
            (isCompact_Icc.image Complex.continuous_unitCircleParam).isClosed
          have hF₂ : IsClosed F₂ :=
            (isCompact_Icc.image Complex.continuous_unitCircleParam).isClosed
          let g : ℝ → ℂ := fun u ↦ moebiusAtOriginInv f n (Complex.unitCircleParam u)
          have hcover : Icc t₀ φ ⊆ (g ⁻¹' F₁)ᶜ ∪ (g ⁻¹' F₂)ᶜ := by
            intro u hu
            obtain ⟨s, ⟨hsα, hsβ⟩, hs_eq⟩ := hsub2_cl
              ⟨Complex.unitCircleParam u, ⟨u, ⟨ht1_lt.le.trans hu.1, hu.2⟩, rfl⟩, rfl⟩
            have hne_γ : s ≠ γ := fun h ↦ (lt_of_lt_of_le ht1_lt hu.1).ne
              (unitCircleParam_eq_of_sub_lt_two_pi (ht1_lt.le.trans hu.1) (by linarith [hφθ, hu.2])
                (hM_inj (Complex.unitCircleParam_mem_unitCircleSet θ)
                  (Complex.unitCircleParam_mem_unitCircleSet u)
                  ((h ▸ hγ_eq).symm.trans hs_eq)))
            by_cases hsγ : s < γ
            · right
              rintro ⟨s₂, ⟨hs₂1, hs₂2⟩, hs₂_eq⟩
              have heq_s := unitCircleParam_eq_of_abs_sub_lt_two_pi
                (by linarith [hsα, hs₂2]) (by linarith [hsβ, hs₂1]) (hs_eq.trans hs₂_eq.symm)
              linarith
            · left
              rintro ⟨s₁, ⟨hs₁1, hs₁2⟩, hs₁_eq⟩
              have heq_s := unitCircleParam_eq_of_abs_sub_lt_two_pi
                (by linarith [hs₁1, hsβ]) (by linarith [hs₁2, hsα]) (hs₁_eq.trans hs_eq.symm)
              exact hne_γ (by linarith)
          have ht₀_in : t₀ ∈ Icc t₀ φ ∩ (g ⁻¹' F₁)ᶜ := by
            refine ⟨⟨le_rfl, ht2_lt.le⟩, ?_⟩
            rintro ⟨s₁, ⟨hs₁1, hs₁2⟩, hs₁_eq⟩
            have heq_s := unitCircleParam_eq_of_abs_sub_lt_two_pi
              (by linarith [hs₁1]) (by linarith [hs₁2]) (hs₁_eq.trans hz_eq)
            exact hγβ' (by linarith)
          have hφ_in : φ ∈ Icc t₀ φ ∩ (g ⁻¹' F₂)ᶜ := by
            refine ⟨⟨ht2_lt.le, le_rfl⟩, ?_⟩
            rintro ⟨s₂, ⟨hs₂1, hs₂2⟩, hs₂_eq⟩
            have heq_s := unitCircleParam_eq_of_abs_sub_lt_two_pi
              (by linarith [hs₂2]) (by linarith [hs₂1]) (hα_φ.trans hs₂_eq.symm)
            exact hγα (by linarith)
          obtain ⟨u, hu, hu1, hu2⟩ := isPreconnected_Icc _ _
            (hF₁.preimage hM_cont).isOpen_compl (hF₂.preimage hM_cont).isOpen_compl
            hcover ⟨t₀, ht₀_in⟩ ⟨φ, hφ_in⟩
          obtain ⟨s, ⟨hsα, hsβ⟩, hs_eq⟩ := hsub2_cl
            ⟨Complex.unitCircleParam u, ⟨u, ⟨ht1_lt.le.trans hu.1, hu.2⟩, rfl⟩, rfl⟩
          by_cases hsγ : s ≤ γ
          · exact hu1 ⟨s, ⟨hsα, hsγ⟩, hs_eq⟩
          · exact hu2 ⟨s, ⟨le_of_not_ge hsγ, hsβ⟩, hs_eq⟩
  have hα_ne_β : Complex.unitCircleParam α ≠ Complex.unitCircleParam β := fun heq ↦
    hαβ.ne (unitCircleParam_eq_of_sub_lt_two_pi hαβ.le hβα heq)
  refine ⟨?_, (Set.image_mono (openCircleArc_subset_closedCircleArc θ φ)).trans hsub2_cl⟩
  intro w hw
  obtain ⟨z, ⟨t, ⟨ht1, ht2⟩, rfl⟩, hz_eq⟩ := hsub1_cl hw
  rcases eq_or_lt_of_le ht1 with h1 | ht1_lt
  · rw [← h1] at hz_eq
    rcases hα_end with h1' | h2'
    · exact (hnot_α (h1' ▸ hz_eq ▸ hw)).elim
    · rcases hβ_end with h3 | h4
      · exact (hnot_β (h3 ▸ hz_eq ▸ hw)).elim
      · exact (hα_ne_β (h2'.trans h4.symm)).elim
  · rcases eq_or_lt_of_le ht2 with h2 | ht2_lt
    · rw [h2] at hz_eq
      rcases hα_end with h1' | h2'
      · rcases hβ_end with h3 | h4
        · exact (hα_ne_β (h1'.trans h3.symm)).elim
        · exact (hnot_β (h4 ▸ hz_eq ▸ hw)).elim
      · exact (hnot_α (h2' ▸ hz_eq ▸ hw)).elim
    · exact ⟨Complex.unitCircleParam t, ⟨t, ⟨ht1_lt, ht2_lt⟩, rfl⟩, hz_eq⟩

/-- **Lemma 4.3** (`arXiv:2511.20502v2`, Section 4.2, `main.tex:297–352`): if `f` is a
hyperbolic holomorphic self-map of `𝔻` with Denjoy–Wolff point `p ∈ ∂𝔻`, `r_n > 0` with `r_n → 0`,
and `r_n / |p - f^[n] 0| → 0`, then `I_n = M_n⁻¹(D(p, r_n) ∩ ∂𝔻)` is a shrinking target. -/
theorem isShrinkingTarget_moebius_preimage_ball {f : ℂ → ℂ} {p : ℂ} (hf : IsHyperbolic f p)
    {r : ℕ → ℝ} (hr_pos : ∀ n : ℕ, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hratio : Tendsto (fun n : ℕ ↦ r n / ‖p - f^[n] 0‖) atTop (𝓝 0)) :
    IsShrinkingTarget
      (fun n : ℕ ↦ moebiusAtOriginInv f n '' unitCircleDiskCap p (r n)) := by
  have hp : p ∈ Complex.unitCircleSet := hf.denjoyWolff_mem_unitCircleSet
  refine ⟨fun n ↦ (isCircleArc_unitCircleDiskCap hp (hr_pos n)).image_moebiusAtOriginInv
    hf.mapsTo n, ?_⟩
  obtain ⟨c, hc0, hc_ev⟩ := norm_moebiusAtOriginInv_denjoyWolff_add_denjoyWolff_ge hf
  have hneg_lim := tendsto_moebiusAtOriginInv_neg_denjoyWolff hf
  have hconv : Tendsto (fun n : ℕ ↦ f^[n] 0) atTop (𝓝 p) :=
    hf.isDenjoyWolffPoint.2 0 (mem_ball_self one_pos)
  obtain ⟨ψ, _, hp_eq⟩ := exists_mem_Ico_unitCircleParam_eq hp 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := min (c / 8) (min (ε / 4) (1 / 2))
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hr2_ev : ∀ᶠ n : ℕ in atTop, r n < 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hr_lim 2 zero_lt_two] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)] at hn
    exact hn
  have hγ1_ev : ∀ᶠ n : ℕ in atTop, ‖p - f^[n] 0‖ < 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hconv 1 zero_lt_one] with n hn
    rw [dist_eq_norm, norm_sub_rev] at hn
    exact hn
  have hratio_ev : ∀ᶠ n : ℕ in atTop, (r n / ‖p - f^[n] 0‖) * 3 < η / 2 := by
    have hmul : Tendsto (fun n : ℕ ↦ (r n / ‖p - f^[n] 0‖) * 3) atTop (𝓝 0) := by
      simpa using hratio.mul_const 3
    filter_upwards [Metric.tendsto_nhds.mp hmul (η / 2) (half_pos hη0)] with n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (div_nonneg (hr_pos n).le (norm_nonneg _)) (by norm_num))] at hn
    exact hn
  have hneg_ev : ∀ᶠ n : ℕ in atTop, ‖moebiusAtOriginInv f n (-p) + p‖ < c / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp hneg_lim (c / 4) (by positivity)] with n hn
    simpa [dist_eq_norm, sub_neg_eq_add] using hn
  filter_upwards [hr2_ev, hγ1_ev, hratio_ev, hc_ev, hneg_ev] with n hr2 hγ1 hrat hc_n hneg_n
  have hγ_ne : f^[n] 0 - p ≠ 0 := fun h0 ↦
    (mem_ball_zero_iff.mp (hf.mapsTo.iterate n (mem_ball_self one_pos))).ne
      (by rw [sub_eq_zero.mp h0, Complex.mem_unitCircleSet_iff.mp hp])
  set δ : ℝ := halfChordAngle (r n)
  have hδ0 : 0 < δ := halfChordAngle_pos (hr_pos n)
  have hδpi : δ < π := halfChordAngle_lt_pi hr2
  set θ : ℝ := ψ - δ
  set φ : ℝ := ψ + δ
  have hθφ : θ < φ := by dsimp [θ, φ]; linarith
  have hφθ : φ < θ + 2 * π := by dsimp [θ, φ]; linarith
  have hJn_eq : unitCircleDiskCap p (r n) = openCircleArc θ φ := by
    rw [← hp_eq]; exact unitCircleDiskCap_eq_openCircleArc ψ (hr_pos n) hr2
  set I : Set ℂ := moebiusAtOriginInv f n '' unitCircleDiskCap p (r n)
  have hI_eq : I = moebiusAtOriginInv f n '' openCircleArc θ φ := by dsimp [I]; rw [hJn_eq]
  obtain ⟨α, β, hαβ, hβα, hsub1_cl, hsub2_cl, hsin_cl, _, hα_end⟩ :=
    endpoints_of_moebius_preimage_closed hf.mapsTo n hθφ hφθ
  obtain ⟨hsub1_op, hsub2_op⟩ := openCircleArc_image_moebius_bounds hf.mapsTo n hθφ hφθ hαβ hβα
    hsub1_cl hsub2_cl hα_end
  have hsub1 : openCircleArc α β ⊆ I := by rw [hI_eq]; exact hsub1_op
  have hsub2 : I ⊆ closedCircleArc α β := by rw [hI_eq]; exact hsub2_op
  have hlen_eq : arcLength I = β - α :=
    arcLength_eq_sub_of_isCircleArc hαβ.le hβα.le hsub1 hsub2
  have hsin : 2 * Real.sin (arcLength I / 2) =
      ‖moebiusAtOriginInv f n (Complex.unitCircleParam φ) -
        moebiusAtOriginInv f n (Complex.unitCircleParam θ)‖ := by
    rw [hlen_eq, ← arcLength_eq_sub_of_isCircleArc hαβ.le hβα.le hsub1_cl hsub2_cl]
    exact hsin_cl
  set q : ℂ := (f^[n] 0 - p) / (p * starRingEnd ℂ (f^[n] 0 - p))
  have hsmall : (r n / ‖p - f^[n] 0‖) * (1 + ‖p - f^[n] 0‖) < 1 / 2 := by
    have : (r n / ‖p - f^[n] 0‖) * (1 + ‖p - f^[n] 0‖) ≤ (r n / ‖p - f^[n] 0‖) * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hr_pos n).le (norm_nonneg _))
    have : η ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hθ_dist : ‖Complex.unitCircleParam θ - p‖ = r n := by
    rw [← hp_eq]; exact norm_unitCircleParam_sub_halfChordAngle_sub (hr_pos n) hr2
  have hφ_dist : ‖Complex.unitCircleParam φ - p‖ = r n := by
    rw [← hp_eq]; exact norm_unitCircleParam_add_halfChordAngle_sub (hr_pos n) hr2
  have hend_bound : ∀ w : ℂ, w ∈ Complex.unitCircleSet → ‖w - p‖ = r n →
      ‖moebiusAtOriginInv f n w - q‖ < η := fun w hw hwp ↦ by
    have hle := norm_moebiusAtOriginInv_sub_moving_le hp n hγ_ne hw hwp (by linarith)
    have hnum : (r n / ‖p - f^[n] 0‖) * (2 + ‖p - f^[n] 0‖) ≤ (r n / ‖p - f^[n] 0‖) * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hr_pos n).le (norm_nonneg _))
    have hden : (1 : ℝ) / 2 ≤ 1 - (r n / ‖p - f^[n] 0‖) * (1 + ‖p - f^[n] 0‖) := by linarith
    have hdiv : ((r n / ‖p - f^[n] 0‖) * (2 + ‖p - f^[n] 0‖)) /
        (1 - (r n / ‖p - f^[n] 0‖) * (1 + ‖p - f^[n] 0‖)) ≤
        ((r n / ‖p - f^[n] 0‖) * 3) / (1 / 2) :=
      div_le_div₀ (mul_nonneg (div_nonneg (hr_pos n).le (norm_nonneg _)) (by positivity))
        hnum (by norm_num) hden
    dsimp [q]
    linarith
  have hMθ : ‖moebiusAtOriginInv f n (Complex.unitCircleParam θ) - q‖ < η :=
    hend_bound _ (Complex.unitCircleParam_mem_unitCircleSet θ) hθ_dist
  have hMφ : ‖moebiusAtOriginInv f n (Complex.unitCircleParam φ) - q‖ < η :=
    hend_bound _ (Complex.unitCircleParam_mem_unitCircleSet φ) hφ_dist
  have hsin_lt : 2 * Real.sin (arcLength I / 2) < 2 * η := by
    rw [hsin]
    calc ‖moebiusAtOriginInv f n (Complex.unitCircleParam φ) -
            moebiusAtOriginInv f n (Complex.unitCircleParam θ)‖
        = ‖(moebiusAtOriginInv f n (Complex.unitCircleParam φ) - q) -
            (moebiusAtOriginInv f n (Complex.unitCircleParam θ) - q)‖ := by ring_nf
      _ ≤ ‖moebiusAtOriginInv f n (Complex.unitCircleParam φ) - q‖ +
            ‖moebiusAtOriginInv f n (Complex.unitCircleParam θ) - q‖ := norm_sub_le _ _
      _ < η + η := add_lt_add hMφ hMθ
      _ = 2 * η := by ring
  have hα_close : ‖Complex.unitCircleParam α - q‖ < η := by
    rcases hα_end with h1 | h2
    · rw [h1]; exact hMθ
    · rw [h2]; exact hMφ
  have hMp_eq_q : moebiusAtOriginInv f n p = q := by
    have hp1 : ‖p‖ = 1 := Complex.mem_unitCircleSet_iff.mp hp
    have hpc : starRingEnd ℂ p * p = 1 := by rw [Complex.conj_mul', hp1]; norm_num
    set γ : ℂ := f^[n] 0 - p
    have ha_eq : f^[n] 0 = p + γ := by dsimp [γ]; ring
    have hden_eq : (1 : ℂ) - starRingEnd ℂ (f^[n] 0) * p = -(starRingEnd ℂ γ * p) := by
      rw [ha_eq, map_add, add_mul, sub_add_eq_sub_sub, hpc, sub_self, zero_sub]
    have hden_ne : (1 : ℂ) - starRingEnd ℂ (f^[n] 0) * p ≠ 0 := by
      rw [hden_eq, neg_ne_zero]
      refine mul_ne_zero ?_ (norm_pos_iff.mp (by rw [hp1]; exact zero_lt_one))
      rw [ne_eq, map_eq_zero]; exact hγ_ne
    have hM_eq : moebiusAtOriginInv f n p = (-γ) / (-(starRingEnd ℂ γ * p)) := by
      rw [moebiusAtOriginInv_def]
      rw [hden_eq, ha_eq]
      congr 1
      ring
    rw [hM_eq, neg_div_neg_eq]
    dsimp [q]
    have hq_eq :
        (f^[n] 0 - p) / (p * starRingEnd ℂ (f^[n] 0 - p)) = γ / (p * starRingEnd ℂ γ) := rfl
    rw [hq_eq, mul_comm p (starRingEnd ℂ γ)]
  have hMnegp_not_I : moebiusAtOriginInv f n (-p) ∉ I := by
    rintro ⟨z, hz, hz_eq⟩
    have hnegp_mem : -p ∈ Complex.unitCircleSet := by
      rw [Complex.mem_unitCircleSet_iff, norm_neg]; exact Complex.mem_unitCircleSet_iff.mp hp
    have hnegp_eq_z : -p = z := by
      have := congrArg (moebiusAtOrigin f n) hz_eq
      rw [moebiusAtOrigin_moebiusAtOriginInv_of_mem_closedBall hf.mapsTo n
          (mem_closedBall_zero_iff.mpr (Complex.mem_unitCircleSet_iff.mp hnegp_mem).le),
        moebiusAtOrigin_moebiusAtOriginInv_of_mem_closedBall hf.mapsTo n
          (mem_closedBall_zero_iff.mpr (Complex.mem_unitCircleSet_iff.mp hz.2).le)] at this
      exact this.symm
    subst hnegp_eq_z
    have hd : ‖-p - p‖ < r n := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
    have h2 : ‖-p - p‖ = 2 := by
      have : -p - p = (-2 : ℂ) * p := by ring
      rw [this, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.mem_unitCircleSet_iff.mp hp, mul_one]
    linarith
  have hMnegp_dist_α : 5 * c / 8 < ‖moebiusAtOriginInv f n (-p) - Complex.unitCircleParam α‖ := by
    have h1 : ‖moebiusAtOriginInv f n p + p‖ - ‖moebiusAtOriginInv f n (-p) + p‖ ≤
        ‖moebiusAtOriginInv f n (-p) - q‖ := by
      have heq : (moebiusAtOriginInv f n p + p) - (moebiusAtOriginInv f n (-p) + p) =
          -(moebiusAtOriginInv f n (-p) - q) := by rw [hMp_eq_q]; ring
      have htri := norm_sub_norm_le (moebiusAtOriginInv f n p + p)
        (moebiusAtOriginInv f n (-p) + p)
      rwa [heq, norm_neg] at htri
    have h2 : ‖moebiusAtOriginInv f n (-p) - q‖ - ‖Complex.unitCircleParam α - q‖ ≤
        ‖moebiusAtOriginInv f n (-p) - Complex.unitCircleParam α‖ := by
      have heq : (moebiusAtOriginInv f n (-p) - q) - (Complex.unitCircleParam α - q) =
          moebiusAtOriginInv f n (-p) - Complex.unitCircleParam α := by ring
      have htri := norm_sub_norm_le (moebiusAtOriginInv f n (-p) - q)
        (Complex.unitCircleParam α - q)
      rwa [heq] at htri
    have hη_c : η ≤ c / 8 := min_le_left _ _
    linarith
  have hnegp_mem : -p ∈ Complex.unitCircleSet := by
    rw [Complex.mem_unitCircleSet_iff, norm_neg]; exact Complex.mem_unitCircleSet_iff.mp hp
  have hnot_gt : ¬ (2 * π - (β - α) <
      ‖moebiusAtOriginInv f n (-p) - Complex.unitCircleParam α‖) :=
    fun hgt ↦ hMnegp_not_I (hsub1 (mem_openCircleArc_of_gt_two_pi_sub hαβ hβα
      (mapsTo_unitCircleSet_moebiusAtOriginInv hf.mapsTo n hnegp_mem) hgt))
  have hlen_pi : arcLength I ≤ π := by
    have : ‖moebiusAtOriginInv f n (-p) - Complex.unitCircleParam α‖ ≤ 2 * π - (β - α) :=
      le_of_not_gt hnot_gt
    by_contra hgt_pi
    push Not at hgt_pi
    have hrem_nn : 0 ≤ π - arcLength I / 2 := by
      have := arcLength_le_two_pi I; linarith
    have hrem_le : π - arcLength I / 2 ≤ π / 2 := by linarith
    have hjordan := Real.mul_le_sin hrem_nn hrem_le
    rw [Real.sin_pi_sub] at hjordan
    have hrem_ge : c / 4 ≤ π - arcLength I / 2 := by linarith
    have hpi_lt4 : π < 4 := Real.pi_lt_four
    have hprod_ge : c / 8 < (2 / π) * (π - arcLength I / 2) := by
      have h1 : (2 / π) * (c / 4) ≤ (2 / π) * (π - arcLength I / 2) :=
        mul_le_mul_of_nonneg_left hrem_ge (by positivity)
      have h2 : c / 8 < (2 / π) * (c / 4) := by
        rw [div_mul_div_comm, div_lt_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.pi_pos]
      linarith
    have hη_c : η ≤ c / 8 := min_le_left _ _
    linarith
  have hlen_bound : arcLength I < ε := by
    have hj := arcLength_le_pi_mul_sin_half hlen_pi
    have hsin_lt_η : Real.sin (arcLength I / 2) < η := by linarith
    have hη_eps : η ≤ ε / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hpi_lt4 : π < 4 := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (arcLength_nonneg I)]
  exact hlen_bound

end Papers.arxiv_2511_20502
