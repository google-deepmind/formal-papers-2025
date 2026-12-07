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

public import Papers.arxiv_2511_20502.ShrinkingTargets

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Disk-Cap Arcs, Annuli, and Möbius Image Arcs on the Unit Circle

Geometric preliminaries for Sections 1 and 4 of Anna Jové and Mateo Mencía, *"On the convergence
of boundary points for hyperbolic inner functions"* (`arXiv:2511.20502`): disk-cap arcs
`D(p, r) ∩ ∂𝔻`, open complex annuli `A(p; a, b)`, chord-to-angle identities, and preservation of
circle arcs under `moebiusAtOriginInv`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2511_20502

/-- Disk-cap arc `D(p, r) ∩ ∂𝔻` on `Complex.unitCircleSet`. -/
@[expose] def unitCircleDiskCap (p : ℂ) (r : ℝ) : Set ℂ :=
  Metric.ball p r ∩ Complex.unitCircleSet

/-- Half-central-angle `δ(r) = 2 arcsin(r / 2)` of a chord of length `r ∈ (0, 2)` on `∂𝔻`. -/
@[expose] def halfChordAngle (r : ℝ) : ℝ :=
  2 * Real.arcsin (r / 2)

/-- Open annulus `A(p; a, b) = {z : ℂ | a < ‖z - p‖ ∧ ‖z - p‖ < b}` (`main.tex:95`). -/
@[expose] def openAnnulus (p : ℂ) (a b : ℝ) : Set ℂ :=
  {z : ℂ | a < ‖z - p‖ ∧ ‖z - p‖ < b}

theorem unitCircleDiskCap_def (p : ℂ) (r : ℝ) :
    unitCircleDiskCap p r = Metric.ball p r ∩ Complex.unitCircleSet := rfl

theorem openAnnulus_def (p : ℂ) (a b : ℝ) :
    openAnnulus p a b = {z : ℂ | a < ‖z - p‖ ∧ ‖z - p‖ < b} := rfl

theorem halfChordAngle_pos {r : ℝ} (hr0 : 0 < r) : 0 < halfChordAngle r :=
  mul_pos zero_lt_two (Real.arcsin_pos.mpr (by linarith))

theorem halfChordAngle_lt_pi {r : ℝ} (hr2 : r < 2) : halfChordAngle r < π := by
  have h : Real.arcsin (r / 2) < π / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  dsimp [halfChordAngle]; linarith

theorem two_mul_sin_half_halfChordAngle {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    2 * Real.sin (halfChordAngle r / 2) = r := by
  dsimp [halfChordAngle]
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) (by linarith)]
  ring

theorem norm_unitCircleParam_sub_unitCircleParam {α β : ℝ} (hαβ : α ≤ β)
    (hβα : β ≤ α + 2 * π) :
    ‖Complex.unitCircleParam β - Complex.unitCircleParam α‖ = 2 * Real.sin ((β - α) / 2) := by
  set d : ℝ := (β - α) / 2
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hdpi : d ≤ π := by dsimp [d]; linarith
  have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd0 hdpi
  have hsin_diff : Complex.exp ((d : ℂ) * Complex.I) - Complex.exp (-(d : ℂ) * Complex.I) =
      2 * ((Real.sin d : ℝ) : ℂ) * Complex.I := by
    have hneg : -(d : ℂ) * Complex.I = ((-d : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.exp_mul_I, hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp : Complex.unitCircleParam β - Complex.unitCircleParam α =
      Complex.unitCircleParam ((α + β) / 2) * (2 * ((Real.sin d : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.unitCircleParam_def, Complex.unitCircleParam_def, Complex.unitCircleParam_def]
    have h1 : Complex.I * (β : ℂ) =
        Complex.I * (((α + β) / 2 : ℝ) : ℂ) + (d : ℂ) * Complex.I := by
      dsimp [d]; push_cast; ring
    have h2 : Complex.I * (α : ℂ) =
        Complex.I * (((α + β) / 2 : ℝ) : ℂ) + (-(d : ℂ) * Complex.I) := by
      dsimp [d]; push_cast; ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub, hsin_diff]
  rw [hexp, norm_mul, norm_mul, norm_mul,
    Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet _),
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hsin_nn, Complex.norm_I]
  ring

theorem unitCircleDiskCap_eq_openCircleArc (ψ : ℝ) {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    unitCircleDiskCap (Complex.unitCircleParam ψ) r =
      openCircleArc (ψ - halfChordAngle r) (ψ + halfChordAngle r) := by
  set δ : ℝ := halfChordAngle r
  have hδ0 : 0 < δ := halfChordAngle_pos hr0
  have hδpi : δ < π := halfChordAngle_lt_pi hr2
  have hr_eq : 2 * Real.sin (δ / 2) = r := two_mul_sin_half_halfChordAngle hr0 hr2
  ext z
  constructor
  · rintro ⟨hzb, hzS⟩
    obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_unitCircleParam_eq hzS (ψ - π)
    have hdist : ‖Complex.unitCircleParam t - Complex.unitCircleParam ψ‖ < r := by
      simpa [dist_eq_norm] using hzb
    rcases le_or_gt ψ t with hψt | htψ
    · have hle_pi : t - ψ ≤ π := by linarith [ht.2]
      rw [norm_unitCircleParam_sub_unitCircleParam hψt (by linarith), ← hr_eq] at hdist
      have hsin_lt : Real.sin ((t - ψ) / 2) < Real.sin (δ / 2) := by linarith
      have harg_lt : (t - ψ) / 2 < δ / 2 :=
        (Real.strictMonoOn_sin.lt_iff_lt
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).mp hsin_lt
      exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
    · have hle_pi : ψ - t ≤ π := by linarith [ht.1]
      rw [norm_sub_rev, norm_unitCircleParam_sub_unitCircleParam htψ.le (by linarith),
        ← hr_eq] at hdist
      have hsin_lt : Real.sin ((ψ - t) / 2) < Real.sin (δ / 2) := by linarith
      have harg_lt : (ψ - t) / 2 < δ / 2 :=
        (Real.strictMonoOn_sin.lt_iff_lt
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).mp hsin_lt
      exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨?_, Complex.unitCircleParam_mem_unitCircleSet t⟩
    rw [Metric.mem_ball, dist_eq_norm, ← hr_eq]
    rcases le_or_gt ψ t with hψt | htψ
    · rw [norm_unitCircleParam_sub_unitCircleParam hψt (by linarith)]
      have hsin_lt : Real.sin ((t - ψ) / 2) < Real.sin (δ / 2) :=
        Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      linarith
    · rw [norm_sub_rev, norm_unitCircleParam_sub_unitCircleParam htψ.le (by linarith)]
      have hsin_lt : Real.sin ((ψ - t) / 2) < Real.sin (δ / 2) :=
        Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      linarith

theorem unitCircleSet_diff_unitCircleDiskCap_eq_closedCircleArc (ψ : ℝ) {r : ℝ}
    (hr0 : 0 < r) (hr2 : r < 2) :
    Complex.unitCircleSet \ unitCircleDiskCap (Complex.unitCircleParam ψ) r =
      closedCircleArc (ψ + halfChordAngle r) (ψ - halfChordAngle r + 2 * π) := by
  set δ : ℝ := halfChordAngle r
  have hδ0 : 0 < δ := halfChordAngle_pos hr0
  have hδpi : δ < π := halfChordAngle_lt_pi hr2
  rw [unitCircleDiskCap_eq_openCircleArc ψ hr0 hr2]
  ext z
  constructor
  · rintro ⟨hzS, hzNot⟩
    obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_unitCircleParam_eq hzS (ψ - π)
    rcases le_or_gt (ψ + δ) t with hge | hlt
    · exact ⟨t, ⟨hge, by linarith [ht.2]⟩, rfl⟩
    · have hle : t ≤ ψ - δ := by
        by_contra hgt
        push Not at hgt
        exact hzNot ⟨t, ⟨hgt, hlt⟩, rfl⟩
      refine ⟨t + 2 * π, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
      exact unitCircleParam_periodic t
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨Complex.unitCircleParam_mem_unitCircleSet t, ?_⟩
    rintro ⟨u, ⟨hu1, hu2⟩, hu_eq⟩
    obtain ⟨k, hk⟩ := unitCircleParam_eq_iff_exists_int.mp hu_eq
    have hsub1 : -(2 * π) < t - u := by linarith
    have hsub2 : t - u < 2 * π := by linarith
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.two_pi_pos]
    have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
      omega
    subst hk0
    simp only [Int.cast_zero, mul_zero, add_zero] at hk
    linarith

theorem norm_unitCircleParam_sub_halfChordAngle_sub {ψ r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    ‖Complex.unitCircleParam (ψ - halfChordAngle r) - Complex.unitCircleParam ψ‖ = r := by
  have hδ0 : 0 < halfChordAngle r := halfChordAngle_pos hr0
  have hδpi : halfChordAngle r < π := halfChordAngle_lt_pi hr2
  rw [norm_sub_rev,
    norm_unitCircleParam_sub_unitCircleParam (by linarith) (by linarith),
    sub_sub_cancel, two_mul_sin_half_halfChordAngle hr0 hr2]

theorem norm_unitCircleParam_add_halfChordAngle_sub {ψ r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    ‖Complex.unitCircleParam (ψ + halfChordAngle r) - Complex.unitCircleParam ψ‖ = r := by
  have hδ0 : 0 < halfChordAngle r := halfChordAngle_pos hr0
  have hδpi : halfChordAngle r < π := halfChordAngle_lt_pi hr2
  rw [norm_unitCircleParam_sub_unitCircleParam (by linarith) (by linarith),
    add_sub_cancel_left, two_mul_sin_half_halfChordAngle hr0 hr2]

theorem isCircleArc_unitCircleDiskCap {p : ℂ} (hp : p ∈ Complex.unitCircleSet)
    {r : ℝ} (hr0 : 0 < r) : IsCircleArc (unitCircleDiskCap p r) := by
  obtain ⟨ψ, _, rfl⟩ := exists_mem_Ico_unitCircleParam_eq hp 0
  by_cases hr2 : r < 2
  · rw [unitCircleDiskCap_eq_openCircleArc ψ hr0 hr2]
    have hδ0 := halfChordAngle_pos hr0
    have hδpi := halfChordAngle_lt_pi hr2
    exact openCircleArc_isCircleArc (by linarith) (by linarith)
  · push Not at hr2
    rcases eq_or_lt_of_le hr2 with rfl | hgt2
    · have heq : unitCircleDiskCap (Complex.unitCircleParam ψ) 2 =
          openCircleArc (ψ - π) (ψ + π) := by
        ext z
        constructor
        · rintro ⟨hzb, hzS⟩
          obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_unitCircleParam_eq hzS (ψ - π)
          rcases eq_or_lt_of_le ht.1 with h1 | hlt1
          · exfalso
            rw [← h1] at hzb
            have hnorm : ‖Complex.unitCircleParam (ψ - π) - Complex.unitCircleParam ψ‖ = 2 := by
              rw [norm_sub_rev,
                norm_unitCircleParam_sub_unitCircleParam (by linarith [Real.pi_pos])
                  (by linarith [Real.pi_pos])]
              simp [Real.sin_pi_div_two]
            have hd : ‖Complex.unitCircleParam (ψ - π) - Complex.unitCircleParam ψ‖ < 2 := by
              simpa [dist_eq_norm] using hzb
            linarith
          · exact ⟨t, ⟨hlt1, by linarith [ht.2]⟩, rfl⟩
        · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
          refine ⟨?_, Complex.unitCircleParam_mem_unitCircleSet t⟩
          rw [Metric.mem_ball, dist_eq_norm]
          rcases le_or_gt ψ t with hψt | htψ
          · rw [norm_unitCircleParam_sub_unitCircleParam hψt (by linarith)]
            have hsin : Real.sin ((t - ψ) / 2) < 1 := by
              have hlt : Real.sin ((t - ψ) / 2) < Real.sin (π / 2) :=
                Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
                  ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith)
              rwa [Real.sin_pi_div_two] at hlt
            linarith
          · rw [norm_sub_rev, norm_unitCircleParam_sub_unitCircleParam htψ.le (by linarith)]
            have hsin : Real.sin ((ψ - t) / 2) < 1 := by
              have hlt : Real.sin ((ψ - t) / 2) < Real.sin (π / 2) :=
                Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
                  ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith)
              rwa [Real.sin_pi_div_two] at hlt
            linarith
      rw [heq]
      exact openCircleArc_isCircleArc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    · have heq : unitCircleDiskCap (Complex.unitCircleParam ψ) r = closedCircleArc 0 (2 * π) := by
        ext z
        constructor
        · rintro ⟨_, hzS⟩
          obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_unitCircleParam_eq hzS 0
          exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩
        · rintro ⟨t, _, rfl⟩
          refine ⟨?_, Complex.unitCircleParam_mem_unitCircleSet t⟩
          rw [Metric.mem_ball, dist_eq_norm]
          calc ‖Complex.unitCircleParam t - Complex.unitCircleParam ψ‖
              ≤ ‖Complex.unitCircleParam t‖ + ‖Complex.unitCircleParam ψ‖ := norm_sub_le _ _
            _ = 2 := by
                rw [Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet t),
                  Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet ψ)]
                norm_num
            _ < r := hgt2
      rw [heq]
      exact closedCircleArc_isCircleArc Real.two_pi_pos.le (by linarith [Real.two_pi_pos])

theorem isCircleArc_unitCircleSet_diff_unitCircleDiskCap {p : ℂ} (hp : p ∈ Complex.unitCircleSet)
    {r : ℝ} (hr0 : 0 < r) : IsCircleArc (Complex.unitCircleSet \ unitCircleDiskCap p r) := by
  obtain ⟨ψ, _, rfl⟩ := exists_mem_Ico_unitCircleParam_eq hp 0
  by_cases hr2 : r < 2
  · rw [unitCircleSet_diff_unitCircleDiskCap_eq_closedCircleArc ψ hr0 hr2]
    have hδ0 := halfChordAngle_pos hr0
    have hδpi := halfChordAngle_lt_pi hr2
    exact closedCircleArc_isCircleArc (by linarith) (by linarith)
  · push Not at hr2
    rcases eq_or_lt_of_le hr2 with rfl | hgt2
    · have heq : Complex.unitCircleSet \ unitCircleDiskCap (Complex.unitCircleParam ψ) 2 =
          closedCircleArc (ψ + π) (ψ + π) := by
        ext z
        constructor
        · rintro ⟨hzS, hzNot⟩
          obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_unitCircleParam_eq hzS (ψ - π)
          rcases eq_or_lt_of_le ht.1 with h1 | hlt1
          · refine ⟨ψ + π, ⟨le_rfl, le_rfl⟩, ?_⟩
            rw [← h1, show ψ + π = (ψ - π) + 2 * π by ring]
            exact unitCircleParam_periodic (ψ - π)
          · exfalso
            refine hzNot ⟨?_, Complex.unitCircleParam_mem_unitCircleSet t⟩
            rw [Metric.mem_ball, dist_eq_norm]
            rcases le_or_gt ψ t with hψt | htψ
            · rw [norm_unitCircleParam_sub_unitCircleParam hψt (by linarith [ht.2])]
              have hsin : Real.sin ((t - ψ) / 2) < 1 := by
                have hlt : Real.sin ((t - ψ) / 2) < Real.sin (π / 2) :=
                  Real.strictMonoOn_sin ⟨by linarith, by linarith [ht.2]⟩
                    ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [ht.2])
                rwa [Real.sin_pi_div_two] at hlt
              linarith
            · rw [norm_sub_rev, norm_unitCircleParam_sub_unitCircleParam htψ.le (by linarith)]
              have hsin : Real.sin ((ψ - t) / 2) < 1 := by
                have hlt : Real.sin ((ψ - t) / 2) < Real.sin (π / 2) :=
                  Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
                    ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith)
                rwa [Real.sin_pi_div_two] at hlt
              linarith
        · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
          have ht_eq : t = ψ + π := le_antisymm ht2 ht1
          subst ht_eq
          refine ⟨Complex.unitCircleParam_mem_unitCircleSet _, fun hmem ↦ ?_⟩
          have hd : ‖Complex.unitCircleParam (ψ + π) - Complex.unitCircleParam ψ‖ < 2 := by
            simpa [dist_eq_norm] using hmem.1
          rw [norm_unitCircleParam_sub_unitCircleParam (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos])] at hd
          simp [Real.sin_pi_div_two] at hd
      rw [heq]
      exact closedCircleArc_isCircleArc le_rfl (by linarith [Real.two_pi_pos])
    · have heq : Complex.unitCircleSet \ unitCircleDiskCap (Complex.unitCircleParam ψ) r =
          openCircleArc 0 0 := by
        ext z
        simp only [openCircleArc_def, Set.Ioo_self, Set.image_empty, Set.mem_empty_iff_false,
          iff_false, Set.mem_sdiff, not_and]
        intro hzS hnot
        refine hnot ⟨?_, hzS⟩
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖z - Complex.unitCircleParam ψ‖
            ≤ ‖z‖ + ‖Complex.unitCircleParam ψ‖ := norm_sub_le _ _
          _ = 2 := by
              rw [Complex.mem_unitCircleSet_iff.mp hzS,
                Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet ψ)]
              norm_num
          _ < r := hgt2
      rw [heq]
      exact openCircleArc_isCircleArc le_rfl (by linarith [Real.two_pi_pos])

theorem IsCircleArc.image_moebiusAtOriginInv {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ)
    {J : Set ℂ} (hJ : IsCircleArc J) :
    IsCircleArc (moebiusAtOriginInv f n '' J) := by
  rcases hJ with ⟨θ, φ, hθφ, hφθ, hsub1, hsub2⟩
  rcases eq_or_lt_of_le hθφ with hθ_eq | hlt1
  · by_cases hJne : J.Nonempty
    · obtain ⟨z, hzJ⟩ := hJne
      obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hsub2 hzJ
      have ht_eq : t = θ := le_antisymm (hθ_eq ▸ ht2) ht1
      subst ht_eq
      have hJ_eq : J = {Complex.unitCircleParam t} := by
        ext w
        refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hzJ⟩
        obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hsub2 hw
        have hu_eq : u = t := le_antisymm (hθ_eq ▸ hu2) hu1
        subst hu_eq
        rfl
      obtain ⟨α, _, hα⟩ := exists_mem_Ico_unitCircleParam_eq
        (mapsTo_unitCircleSet_moebiusAtOriginInv hmaps n
          (Complex.unitCircleParam_mem_unitCircleSet t)) 0
      refine ⟨α, α, le_rfl, by linarith [Real.two_pi_pos],
        by simp [openCircleArc_def], ?_⟩
      rw [hJ_eq, Set.image_singleton, ← hα]
      exact Set.singleton_subset_iff.mpr ⟨α, ⟨le_rfl, le_rfl⟩, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hJne, Set.image_empty]
      exact ⟨0, 0, le_rfl, by linarith [Real.two_pi_pos],
        by simp [openCircleArc_def], by simp⟩
  · rcases lt_or_eq_of_le hφθ with hlt2 | hφ_eq
    · obtain ⟨⟨α, β, hαβ, hβα, ha1, ha2⟩, _, _⟩ :=
        two_mul_sin_half_arcLength_preimage_moebiusAtOrigin hmaps n hlt1 hlt2
      have hcl_sub : moebiusAtOriginInv f n '' closedCircleArc θ φ ⊆ closedCircleArc α β := by
        have hcl_is : IsClosed (closedCircleArc α β) := isClosed_closedCircleArc α β
        rintro _ ⟨z, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
        rcases eq_or_lt_of_le ht1 with h1 | ht1_lt
        · have h0 : Tendsto (fun m : ℕ ↦ t + (φ - t) / ((m : ℝ) + 2)) atTop (𝓝 t) := by
            have hdiv : Tendsto (fun m : ℕ ↦ (φ - t) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
            simpa using (tendsto_const_nhds (x := t)).add hdiv
          have hlim : Tendsto (fun m : ℕ ↦
              moebiusAtOriginInv f n (Complex.unitCircleParam (t + (φ - t) / ((m : ℝ) + 2))))
              atTop (𝓝 (moebiusAtOriginInv f n (Complex.unitCircleParam t))) :=
            ((continuousAt_moebiusAtOriginInv_of_mem_unitCircleSet hmaps n
              (Complex.unitCircleParam_mem_unitCircleSet t)).tendsto).comp
              ((Complex.continuous_unitCircleParam.tendsto t).comp h0)
          refine hcl_is.mem_of_tendsto hlim (Eventually.of_forall fun m ↦ ha2 ?_)
          refine ⟨Complex.unitCircleParam (t + (φ - t) / ((m : ℝ) + 2)),
            ⟨t + (φ - t) / ((m : ℝ) + 2), ⟨?_, ?_⟩, rfl⟩, rfl⟩
          · have : 0 < (φ - t) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
            linarith
          · have : (φ - t) / ((m : ℝ) + 2) < φ - t := div_lt_self (by linarith) (by linarith)
            linarith
        · rcases eq_or_lt_of_le ht2 with h2 | ht2_lt
          · have h0 : Tendsto (fun m : ℕ ↦ t - (t - θ) / ((m : ℝ) + 2)) atTop (𝓝 t) := by
              have hdiv : Tendsto (fun m : ℕ ↦ (t - θ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop
                  ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
              simpa using (tendsto_const_nhds (x := t)).sub hdiv
            have hlim : Tendsto (fun m : ℕ ↦
                moebiusAtOriginInv f n (Complex.unitCircleParam (t - (t - θ) / ((m : ℝ) + 2))))
                atTop (𝓝 (moebiusAtOriginInv f n (Complex.unitCircleParam t))) :=
              ((continuousAt_moebiusAtOriginInv_of_mem_unitCircleSet hmaps n
                (Complex.unitCircleParam_mem_unitCircleSet t)).tendsto).comp
                ((Complex.continuous_unitCircleParam.tendsto t).comp h0)
            refine hcl_is.mem_of_tendsto hlim (Eventually.of_forall fun m ↦ ha2 ?_)
            refine ⟨Complex.unitCircleParam (t - (t - θ) / ((m : ℝ) + 2)),
              ⟨t - (t - θ) / ((m : ℝ) + 2), ⟨?_, ?_⟩, rfl⟩, rfl⟩
            · have : (t - θ) / ((m : ℝ) + 2) < t - θ := div_lt_self (by linarith) (by linarith)
              linarith
            · have : 0 < (t - θ) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
              linarith
          · exact ha2 ⟨Complex.unitCircleParam t, ⟨t, ⟨ht1_lt, ht2_lt⟩, rfl⟩, rfl⟩
      exact ⟨α, β, hαβ, hβα, ha1.trans (Set.image_mono hsub1),
        (Set.image_mono hsub2).trans hcl_sub⟩
    · subst hφ_eq
      obtain ⟨α, _, hα⟩ := exists_mem_Ico_unitCircleParam_eq
        (mapsTo_unitCircleSet_moebiusAtOriginInv hmaps n
          (Complex.unitCircleParam_mem_unitCircleSet θ)) 0
      refine ⟨α, α + 2 * π, by linarith [Real.two_pi_pos], le_rfl, ?_, ?_⟩
      · intro w hw
        obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hw
        have hwS : Complex.unitCircleParam s ∈ Complex.unitCircleSet :=
          Complex.unitCircleParam_mem_unitCircleSet s
        have hw_ne : Complex.unitCircleParam s ≠ Complex.unitCircleParam α := by
          intro heq
          obtain ⟨k, hk⟩ := unitCircleParam_eq_iff_exists_int.mp heq
          have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.two_pi_pos]
          have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
          have hk0 : k = 0 := by
            have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
            have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
            omega
          subst hk0; simp at hk; linarith
        set z : ℂ := moebiusAtOrigin f n (Complex.unitCircleParam s)
        have hzS : z ∈ Complex.unitCircleSet :=
          mapsTo_unitCircleSet_moebiusAtOrigin hmaps n hwS
        have hz_inv : moebiusAtOriginInv f n z = Complex.unitCircleParam s :=
          moebiusAtOriginInv_moebiusAtOrigin_of_mem_closedBall hmaps n
            (mem_closedBall_zero_iff.mpr (Complex.mem_unitCircleSet_iff.mp hwS).le)
        obtain ⟨t, ht, ht_eq⟩ := exists_mem_Ico_unitCircleParam_eq hzS θ
        have ht_ne : t ≠ θ := by
          rintro rfl
          rw [← ht_eq, ← hα] at hz_inv
          exact hw_ne hz_inv.symm
        exact ⟨Complex.unitCircleParam t,
          hsub1 ⟨t, ⟨lt_of_le_of_ne ht.1 ht_ne.symm, ht.2⟩, rfl⟩, ht_eq.symm ▸ hz_inv⟩
      · rintro _ ⟨z, hzJ, rfl⟩
        have hzS : z ∈ Complex.unitCircleSet :=
          closedCircleArc_subset_unitCircleSet θ (θ + 2 * π) (hsub2 hzJ)
        obtain ⟨s, hs, hs_eq⟩ := exists_mem_Ico_unitCircleParam_eq
          (mapsTo_unitCircleSet_moebiusAtOriginInv hmaps n hzS) α
        exact ⟨s, ⟨hs.1, hs.2.le⟩, hs_eq⟩

end Papers.arxiv_2511_20502
