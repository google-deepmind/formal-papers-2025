module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Tapan Saha, Subenoy Chakraborty, "Matter Creation Cosmologies and Accelerated Expansion",
   arXiv:2502.03256 (v2), https://arxiv.org/abs/2502.03256v2, DOI:
   https://doi.org/10.1007/s10714-025-03499-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03256.Model3QuadraticH

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Model 3 (`Γ = Γ₀ H²`): Invariant Basins and Global Phase-Space Attractors

Formalization of the qualitative phase-space basin and global attractor classification across all
values of the second-fluid equation-of-state parameter `w` in Section 3.3 of
Halder, de Haro, Pan, Saha, and Chakraborty (*Matter Creation Cosmologies and Accelerated
Expansion*, `arXiv:2502.03256v2`).

## Main declarations

* `model3_ge_zstar_positivelyInvariant`, `model3_x_one_below_zstar_tendsto_C₁`,
  `model3_x_one_above_zstar_tendsto_C₃`: invariant upper slab `β / (β + 3) ≤ z` (`-1 ≤ w`) and
  `x = 1` separatrix dynamics around `C₄(1, β / (β + 3))`.
* `model3_C₁_basin_positivelyInvariant`, `model3_C₁_basin_tendsto`: unified positively invariant
  attraction basin of `C₁(1, 0)` for all `w > -1`, `β > 0`.
* `model3_pos_w_x_tendsto_one`, `model3_pos_w_C₃_basin_tendsto`: global `x → 1` convergence and
  attraction basin of `C₃(1, 1)` for `w > 0`.
* `model3_zero_w_C₁_basin_tendsto`, `model3_zero_w_C₇_basin_tendsto`: `C₁` and critical-line `C₇`
  basins for `w = 0` (`x_c < 1` when `p₀.1 < 1`).
* `model3_neg_unit_interval_C₂_basin_positivelyInvariant`,
  `model3_neg_unit_interval_C₂_basin_tendsto`: `C₂(0, 1)` basin for `-1 < w < 0`.
* `model3_neg_one_deriv_signs`, `model3_neg_one_below_zstar_tendsto_C₁`,
  `model3_neg_one_above_zstar_invariant_and_tendsto_C₅`, `model3_neg_one_z_one_tendsto_C₂`: exact
  `w = -1` phase portrait, conserved first integral, and `C₁` / `C₅` / `C₂` basins.
* `model3_lt_neg_one_below_zturn_positivelyInvariant`, `model3_lt_neg_one_global_tendsto_C₁`:
  global attraction of `(0, 1) × [0, 1)` to `C₁(1, 0)` for `w < -1`.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`):
  - Section 3.3, qualitative phase-space discussion across `w > 0`, `w = 0`,
    `-1 ≤ w < 0`, `w = -1`, and `w < -1`, lines 493–507, and Fig. `\ref{fig3A}`.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Metric Set Topology

/-! ### 1. Reusable Time-Shift, Coordinate-Edge, and Barrier Helpers -/

private lemma fst_cont {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Ici 0)) :
    ContinuousOn (fun u ↦ (γ u).1) (Ici 0) :=
  continuous_fst.comp_continuousOn hγ

private lemma snd_cont {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Ici 0)) :
    ContinuousOn (fun u ↦ (γ u).2) (Ici 0) :=
  continuous_snd.comp_continuousOn hγ

private lemma fst_deriv {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol f univ p₀ γ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u ↦ (γ u).1) (f (γ s)).1 (Ici s) s :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
    (hγ.hasDerivWithinAt_Ici hs)

private lemma snd_deriv {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol f univ p₀ γ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u ↦ (γ u).2) (f (γ s)).2 (Ici s) s :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
    (hγ.hasDerivWithinAt_Ici hs)

private lemma cont_x_fac (w β : ℝ) {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Ici 0)) (t : ℝ) :
    ContinuousOn (fun u ↦ 3 * w * (γ u).2 + β * (1 - (γ u).2)) (Icc 0 t) :=
  (continuousOn_const.mul ((snd_cont hγ).mono Icc_subset_Ici_self)).add
    (continuousOn_const.mul (continuousOn_const.sub ((snd_cont hγ).mono Icc_subset_Ici_self)))

private lemma cont_g2 (w β : ℝ) {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Ici 0)) :
    ContinuousOn
      (fun u ↦ (1 + w * (1 - (γ u).1)) * (γ u).2 - β * (γ u).1 * (1 - (γ u).2) / 3) (Ici 0) :=
  ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub
    (fst_cont hγ)))).mul (snd_cont hγ)).sub
    (((continuousOn_const.mul (fst_cont hγ)).mul (continuousOn_const.sub (snd_cont hγ))).div_const
      3)

private lemma fst_pos_of_init_pos {w β : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) (hx₀ : 0 < p₀.1) :
    ∀ t ≥ 0, 0 < (γ t).1 := fun t ht ↦
  pos_on_Icc_of_hasDerivWithinAt_mul (y := fun u ↦ (γ u).1)
    (g := fun u ↦ (1 - (γ u).1) * (3 * w * (γ u).2 + β * (1 - (γ u).2))) ht
    ((fst_cont hγ.continuousOn).mono Icc_subset_Ici_self)
    ((continuousOn_const.sub ((fst_cont hγ.continuousOn).mono Icc_subset_Ici_self)).mul
      (cont_x_fac w β hγ.continuousOn t))
    (fun s hs ↦ by refine (fst_deriv hγ hs.1).congr_deriv ?_; rw [model3Reg_apply]; ring)
    (by rw [hγ.apply_zero]; exact hx₀) t ⟨ht, le_rfl⟩

private lemma fst_lt_one_of_init_lt {w β : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) (hx₀ : p₀.1 < 1) :
    ∀ t ≥ 0, (γ t).1 < 1 := fun t ht ↦ by
  have h1x := pos_on_Icc_of_hasDerivWithinAt_mul (y := fun u ↦ 1 - (γ u).1)
    (g := fun u ↦ -(γ u).1 * (3 * w * (γ u).2 + β * (1 - (γ u).2))) ht
    (continuousOn_const.sub ((fst_cont hγ.continuousOn).mono Icc_subset_Ici_self))
    (((fst_cont hγ.continuousOn).mono Icc_subset_Ici_self).neg.mul
      (cont_x_fac w β hγ.continuousOn t))
    (fun s hs ↦ by
      refine ((fst_deriv hγ hs.1).const_sub 1).congr_deriv ?_; rw [model3Reg_apply]; ring)
    (by rw [hγ.apply_zero]; linarith) t ⟨ht, le_rfl⟩
  linarith

private lemma mem_Icc_fst {p : ℝ × ℝ} (hp : p ∈ unitSquare) : 0 ≤ p.1 ∧ p.1 ≤ 1 :=
  let h := mem_unitSquare_iff.mp hp; ⟨h.1, h.2.1⟩

private lemma mem_Icc_snd {p : ℝ × ℝ} (hp : p ∈ unitSquare) : 0 ≤ p.2 ∧ p.2 ≤ 1 :=
  let h := mem_unitSquare_iff.mp hp; ⟨h.2.2.1, h.2.2.2⟩

private lemma unitSquare_of_sol {w β : ℝ} {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    ∀ t ≥ 0, γ t ∈ unitSquare :=
  unitSquare_positivelyInvariant_model3Reg w β γ
    (by rwa [hγ.apply_zero]) (by rwa [hγ.apply_zero])

private lemma snd_lt_one_of_init_lt {w β : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) (hz₀ : p₀.2 < 1) :
    ∀ t ≥ 0, (γ t).2 < 1 := fun t ht ↦ by
  have h1z := pos_on_Icc_of_hasDerivWithinAt_mul (y := fun u ↦ 1 - (γ u).2)
    (g := fun u ↦ -(3 / 2) * (γ u).2 *
      ((1 + w * (1 - (γ u).1)) * (γ u).2 - β * (γ u).1 * (1 - (γ u).2) / 3)) ht
    (continuousOn_const.sub ((snd_cont hγ.continuousOn).mono Icc_subset_Ici_self))
    ((continuousOn_const.mul ((snd_cont hγ.continuousOn).mono Icc_subset_Ici_self)).mul
      ((cont_g2 w β hγ.continuousOn).mono Icc_subset_Ici_self))
    (fun s hs ↦ by
      refine ((snd_deriv hγ hs.1).const_sub 1).congr_deriv ?_; rw [model3Reg_apply]; ring)
    (by rw [hγ.apply_zero]; linarith) t ⟨ht, le_rfl⟩
  linarith

private lemma isGlobalForwardODESol_shift {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol f univ p₀ γ) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    ODE.IsGlobalForwardODESol f univ (γ T₀) (fun t ↦ γ (t + T₀)) := by
  refine ⟨by simp, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
  have hmaps : MapsTo (fun u : ℝ ↦ u + T₀) (Ici 0) (Ici 0) :=
    fun _ hu ↦ mem_Ici.mpr (add_nonneg (mem_Ici.mp hu) hT₀)
  exact ((hγ.hasDerivWithinAt (add_nonneg (mem_Ici.mp hs) hT₀)).scomp s
    ((hasDerivAt_id' s).add_const T₀).hasDerivWithinAt hmaps).congr_deriv (one_smul _ _)

private lemma tendsto_add_shift_iff_m3 {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (T₀ : ℝ) {L : α} : Tendsto (fun t ↦ f (t + T₀)) atTop (𝓝 L) ↔ Tendsto f atTop (𝓝 L) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩
  have heq : f = fun t ↦ f ((t - T₀) + T₀) := by funext t; simp [sub_add_cancel]
  rw [heq]
  exact h.comp (tendsto_id.atTop_add tendsto_const_nhds)

private lemma hasDerivWithinAt_shift {y y' : ℝ → ℝ} {T₀ s : ℝ} (hT₀ : 0 ≤ T₀) (hs : 0 ≤ s)
    (hyd : ∀ u ≥ 0, HasDerivWithinAt y (y' u) (Ici u) u) :
    HasDerivWithinAt (fun u ↦ y (u + T₀)) (y' (s + T₀)) (Ici s) s := by
  have hmaps : MapsTo (fun u : ℝ ↦ u + T₀) (Ici s) (Ici (s + T₀)) :=
    fun u hu ↦ mem_Ici.mpr (add_le_add (mem_Ici.mp hu) le_rfl)
  exact ((hyd (s + T₀) (add_nonneg hs hT₀)).scomp s
    ((hasDerivAt_id' s).add_const T₀).hasDerivWithinAt hmaps).congr_deriv (one_smul _ _)

private lemma continuousOn_shift {y : ℝ → ℝ} {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hy : ContinuousOn y (Ici 0)) : ContinuousOn (fun u ↦ y (u + T₀)) (Ici 0) :=
  hy.comp (continuous_id.add continuous_const).continuousOn
    fun _ hu ↦ mem_Ici.mpr (add_nonneg (mem_Ici.mp hu) hT₀)

private lemma antitone_of_hasDerivWithinAt_nonpos {y y' : ℝ → ℝ}
    (hy : ContinuousOn y (Ici 0)) (hyd : ∀ s ≥ 0, HasDerivWithinAt y (y' s) (Ici s) s)
    (hle : ∀ s ≥ 0, y' s ≤ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : y b ≤ y a := by
  have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
    (y := fun u ↦ y (u + a)) (y' := fun u ↦ y' (u + a)) (B := y a)
    (continuousOn_shift ha hy) (fun u hu ↦ hasDerivWithinAt_shift ha hu hyd)
    (by simp) (fun u hu _ ↦ hle (u + a) (add_nonneg hu ha)) (b - a) (sub_nonneg.mpr hab)
  simpa only [sub_add_cancel] using hbar

private lemma monotone_of_hasDerivWithinAt_nonneg {y y' : ℝ → ℝ}
    (hy : ContinuousOn y (Ici 0)) (hyd : ∀ s ≥ 0, HasDerivWithinAt y (y' s) (Ici s) s)
    (hge : ∀ s ≥ 0, 0 ≤ y' s) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : y a ≤ y b := by
  have h := antitone_of_hasDerivWithinAt_nonpos hy.neg
    (fun s hs ↦ (hyd s hs).neg) (fun s hs ↦ neg_nonpos.mpr (hge s hs)) ha hab
  dsimp at h
  linarith

private lemma tendsto_of_monotone_bddAbove_Ici {y y' : ℝ → ℝ} {hi : ℝ}
    (hy : ContinuousOn y (Ici 0)) (hyd : ∀ s ≥ 0, HasDerivWithinAt y (y' s) (Ici s) s)
    (hge : ∀ s ≥ 0, 0 ≤ y' s) (hup : ∀ s ≥ 0, y s ≤ hi) :
    ∃ L ∈ Icc (y 0) hi, Tendsto y atTop (𝓝 L) ∧ ∀ t ≥ 0, y t ≤ L := by
  let S : Set ℝ := y '' Ici 0
  let L : ℝ := sSup S
  have hS_ne : S.Nonempty := ⟨y 0, 0, le_rfl, rfl⟩
  have hS_bdd : BddAbove S := ⟨hi, by rintro _ ⟨t, ht, rfl⟩; exact hup t ht⟩
  refine ⟨L, ⟨le_csSup hS_bdd ⟨0, le_rfl, rfl⟩,
    csSup_le hS_ne fun _ ⟨t, ht, heq⟩ ↦ heq ▸ hup t ht⟩, ?_,
    fun t ht ↦ le_csSup hS_bdd ⟨t, ht, rfl⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨T, hT, rfl⟩, hLT⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : L - ε < L)
  refine ⟨T, fun t ht ↦ ?_⟩
  have h1 : y T ≤ y t := monotone_of_hasDerivWithinAt_nonneg hy hyd hge hT ht
  have h2 : y t ≤ L := le_csSup hS_bdd ⟨t, hT.trans ht, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma barrier_lt_of_deriv_nonpos_near {y y' : ℝ → ℝ} {B δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hy : ContinuousOn y (Ici 0)) (hyd : ∀ s ≥ 0, HasDerivWithinAt y (y' s) (Ici s) s)
    (hneg : ∀ s ≥ 0, B - δ₀ ≤ y s → y s ≤ B → y' s ≤ 0)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hy1 : y t₁ < B) : ∀ t ≥ t₁, y t < B := by
  intro t ht
  by_contra hge
  rw [not_lt] at hge
  let S : Set ℝ := {s ∈ Icc t₁ t | B ≤ y s}
  have hS_closed : IsClosed S :=
    (hy.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hge⟩ ⟨t₁, fun _ hs ↦ hs.1.1⟩
  have htstar_gt : t₁ < tstar :=
    lt_of_le_of_ne hmem.1.1 fun h ↦ by rw [← h] at hmem; linarith [hmem.2]
  have hlt_before : ∀ s ∈ Ico t₁ tstar, y s < B := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨t₁, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hcont : ContinuousWithinAt y (Ico t₁ tstar) tstar :=
    (hy tstar (ht₁.trans hmem.1.1)).mono fun s hs ↦ ht₁.trans hs.1
  have htstar_le : y tstar ≤ B := by
    have hne : (𝓝[Ico t₁ tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_gt]; infer_instance
    exact le_of_tendsto hcont
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_before s hs).le)
  have htstar_eq : y tstar = B := le_antisymm htstar_le hmem.2
  have hev : {s | B - δ₀ < y s} ∈ 𝓝[Ico t₁ tstar] tstar :=
    hcont (Ioi_mem_nhds (by linarith))
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr_sub⟩ := hev
  let s₀ : ℝ := max t₁ (tstar - r / 2)
  have hs₀_ge : t₁ ≤ s₀ := le_max_left _ _
  have hs₀_lt : s₀ < tstar := max_lt htstar_gt (by linarith)
  have hle_tstar : y tstar ≤ y s₀ * Real.exp (-(0 * (tstar - s₀))) := by
    refine ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (hy.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (ht₁.trans hs₀_ge))))
      (fun s hs ↦ hyd s (ht₁.trans (hs₀_ge.trans hs.1))) (fun s hs ↦ ?_) ⟨hs₀_lt.le, le_rfl⟩
    have hs_mem : s ∈ Ico t₁ tstar := ⟨hs₀_ge.trans hs.1, hs.2⟩
    have hs_dist : dist s tstar < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
      linarith [le_max_right t₁ (tstar - r / 2), hs.1]
    have hys_gt : B - δ₀ < y s := hr_sub ⟨hs_dist, hs_mem⟩
    have hys_lt : y s < B := hlt_before s hs_mem
    simpa only [neg_zero, zero_mul] using hneg s (ht₁.trans hs_mem.1) hys_gt.le hys_lt.le
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, htstar_eq] at hle_tstar
  linarith [hlt_before s₀ ⟨hs₀_ge, hs₀_lt⟩]

private lemma exists_gt_of_hasDerivWithinAt_pos {y : ℝ → ℝ} {d₀ : ℝ}
    (hyd : HasDerivWithinAt y d₀ (Ici 0) 0) (hd₀ : 0 < d₀) : ∃ t₁ > 0, y 0 < y t₁ := by
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhds] at hyd
  have hev := hyd (d₀ / 2) (half_pos hd₀)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hr_sub⟩ := hev
  let t₁ : ℝ := min (r / 2) 1
  have ht₁ : 0 < t₁ := lt_min (half_pos hr) one_pos
  have hdist := hr_sub (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₁]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)) ht₁.le
  simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs, smul_eq_mul] at hdist
  rw [abs_of_pos ht₁,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht₁.le) (abs_nonneg _))] at hdist
  have hmul : |y t₁ - y 0 - t₁ * d₀| < t₁ * (d₀ / 2) := by
    have := mul_lt_mul_of_pos_left hdist ht₁
    rwa [← mul_assoc, mul_inv_cancel₀ ht₁.ne', one_mul] at this
  have hlt := (abs_lt.mp hmul).1
  exact ⟨t₁, ht₁, by nlinarith⟩

private noncomputable def g2Factor (w β x z : ℝ) : ℝ :=
  (1 + w * (1 - x)) * z - β * x * (1 - z) / 3

private lemma g2Factor_eq (w β x z : ℝ) :
    g2Factor w β x z = (1 + w) * (1 - x) * z + x * (z - β * (1 - z) / 3) := by
  dsimp [g2Factor]; ring

private lemma model3Reg_snd_eq_g2Factor (w β : ℝ) (p : ℝ × ℝ) :
    (model3Reg w β p).2 = (3 / 2) * p.2 * (1 - p.2) * g2Factor w β p.1 p.2 := by
  rw [model3Reg_apply, g2Factor]

private lemma g2Factor_ge_of_ge_zstar {w β x z : ℝ} (hw : -1 ≤ w) (hβ : 0 < β)
    (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) (hz : β / (β + 3) ≤ z) : 0 ≤ g2Factor w β x z := by
  have hβ3 : 0 < β + 3 := by linarith
  have hz_nn : 0 ≤ z := (div_pos hβ hβ3).le.trans hz
  have hz_diff : 0 ≤ z - β * (1 - z) / 3 := by
    have heq : z - β * (1 - z) / 3 = (β + 3) / 3 * (z - β / (β + 3)) := by
      field_simp [hβ3.ne']; ring
    rw [heq]
    exact mul_nonneg (by positivity) (by linarith)
  rw [g2Factor_eq]
  exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hz_nn)
    (mul_nonneg hx0 hz_diff)

private lemma continuousOn_x_one_z_fac {β : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ContinuousOn γ (Ici 0)) (t : ℝ) :
    ContinuousOn (fun u ↦ (1 / 2 : ℝ) * (γ u).2 * (1 - (γ u).2) * (β + 3)) (Icc 0 t) :=
  ((continuousOn_const.mul ((snd_cont hγ).mono Icc_subset_Ici_self)).mul
    (continuousOn_const.sub ((snd_cont hγ).mono Icc_subset_Ici_self))).mul continuousOn_const

private lemma exists_gt_zstar_of_nonneg_w {w β : ℝ} (hw : 0 ≤ w) (hβ : 0 < β) {p₀ : ℝ × ℝ}
    (hz₀ : β / (β + 3) < p₀.2 ∨ (β / (β + 3) ≤ p₀.2 ∧ p₀.1 < 1)) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    ∃ t₀ ≥ 0, β / (β + 3) < (γ t₀).2 := by
  have hβ3 : 0 < β + 3 := by linarith
  have hzstar_pos : 0 < β / (β + 3) := div_pos hβ hβ3
  have hzstar_lt : β / (β + 3) < 1 := (div_lt_one hβ3).mpr (by linarith)
  rcases hz₀ with hgt | ⟨hge, hx_lt⟩
  · exact ⟨0, le_rfl, by rw [hγ.apply_zero]; exact hgt⟩
  · rcases hge.lt_or_eq with hgt | heq
    · exact ⟨0, le_rfl, by rw [hγ.apply_zero]; exact hgt⟩
    · have hd0 : 0 < (model3Reg w β (γ 0)).2 := by
        rw [hγ.apply_zero, model3Reg_snd_eq_g2Factor, g2Factor_eq]
        have heq_fac : p₀.2 - β * (1 - p₀.2) / 3 = 0 := by
          rw [← heq]; field_simp [hβ3.ne']; ring
        rw [heq_fac, mul_zero, add_zero]
        have hp2_pos : 0 < p₀.2 := hzstar_pos.trans_le hge
        have hp2_lt : p₀.2 < 1 := heq ▸ hzstar_lt
        exact mul_pos (mul_pos (mul_pos (by norm_num) hp2_pos) (sub_pos.mpr hp2_lt))
          (mul_pos (mul_pos (by linarith) (sub_pos.mpr hx_lt)) hp2_pos)
      obtain ⟨t₁, ht₁, hgt1⟩ := exists_gt_of_hasDerivWithinAt_pos (snd_deriv hγ le_rfl) hd0
      exact ⟨t₁, ht₁.le, by rw [hγ.apply_zero, ← heq] at hgt1; exact hgt1⟩

/-! ### 2. Upper Slab `β / (β + 3) ≤ z` and `x = 1` Separatrix Dynamics -/

/-- For `-1 ≤ w` and `0 < β`, the upper slab `{p ∈ unitSquare | β / (β + 3) ≤ p.2}` is
positively invariant under `model3Reg w β`. -/
theorem model3_ge_zstar_positivelyInvariant {w β : ℝ} (hw : -1 ≤ w) (hβ : 0 < β) :
    ODE.IsPositivelyInvariant (model3Reg w β)
      {p : ℝ × ℝ | p ∈ unitSquare ∧ β / (β + 3) ≤ p.2} := by
  intro γ hγ h0 t ht
  have hunit : ∀ s ≥ 0, γ s ∈ unitSquare := fun s hs ↦
    unitSquare_positivelyInvariant_model3Reg w β γ hγ h0.1 s hs
  refine ⟨hunit t ht, ?_⟩
  let zstar : ℝ := β / (β + 3)
  have hβ3 : 0 < β + 3 := by linarith
  by_contra hlt
  rw [not_le] at hlt
  let V : ℝ → ℝ := fun u ↦ zstar - (γ u).2
  have hV_cont : ContinuousOn V (Icc 0 t) :=
    continuousOn_const.sub ((snd_cont hγ.continuousOn).mono Icc_subset_Ici_self)
  have hV0 : V 0 ≤ 0 := by dsimp [V]; linarith [h0.2]
  have hVt : 0 < V t := by dsimp [V]; linarith
  let C : Set ℝ := {s ∈ Icc 0 t | V s ≤ 0}
  have hC_closed : IsClosed C := hV_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sSup C
  have hmem : tstar ∈ C := hC_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hV0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have htstar_lt : tstar < t :=
    lt_of_le_of_ne hmem.1.2 fun h ↦ by rw [h] at hmem; linarith [hmem.2]
  have hV_pos_after : ∀ s ∈ Ioc tstar t, 0 < V s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have hVtstar_ge : 0 ≤ V tstar := by
    have hcont : ContinuousWithinAt V (Ioc tstar t) tstar :=
      (hV_cont tstar hmem.1).mono fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
    have hne : (𝓝[Ioc tstar t] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT htstar_lt]; infer_instance
    exact ge_of_tendsto hcont
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hV_pos_after s hs).le)
  have hVtstar_eq : V tstar = 0 := le_antisymm hmem.2 hVtstar_ge
  have hV_le : V t ≤ V tstar * Real.exp (-(-((β + 3) / 2) * (t - tstar))) := by
    refine ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (hV_cont.mono (Icc_subset_Icc_left hmem.1.1))
      (fun s hs ↦ (snd_deriv hγ (hmem.1.1.trans hs.1)).const_sub zstar)
      (fun s hs ↦ ?_) ⟨htstar_lt.le, le_rfl⟩
    obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp (hunit s (hmem.1.1.trans hs.1))
    have hVs_nn : 0 ≤ V s := by
      rcases hs.1.eq_or_lt with h_eq | hgt
      · rw [← h_eq, hVtstar_eq]
      · exact (hV_pos_after s ⟨hgt, hs.2.le⟩).le
    rw [model3Reg_snd_eq_g2Factor, g2Factor_eq]
    have hsplit : -(3 / 2 * (γ s).2 * (1 - (γ s).2) *
        ((1 + w) * (1 - (γ s).1) * (γ s).2 + (γ s).1 * ((γ s).2 - β * (1 - (γ s).2) / 3))) =
        -(3 / 2 * (γ s).2 * (1 - (γ s).2) * ((1 + w) * (1 - (γ s).1) * (γ s).2)) +
          (1 / 2) * (γ s).2 * (1 - (γ s).2) * (β + 3) * (γ s).1 * V s := by
      dsimp [V, zstar]; field_simp [hβ3.ne']; ring
    have h1 : 0 ≤ 3 / 2 * (γ s).2 * (1 - (γ s).2) * ((1 + w) * (1 - (γ s).1) * (γ s).2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hz0) (by linarith))
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hz0)
    have hprod_le : (1 / 2 : ℝ) * (γ s).2 * (1 - (γ s).2) * (β + 3) * (γ s).1 ≤ (β + 3) / 2 := by
      have hz1z : (γ s).2 * (1 - (γ s).2) ≤ 1 := by nlinarith
      have h12 : (1 / 2 : ℝ) * (γ s).2 * (1 - (γ s).2) * (β + 3) ≤ (β + 3) / 2 := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hz0)
        (by linarith)) hβ3.le]
    have h2 := mul_le_mul_of_nonneg_right hprod_le hVs_nn
    linarith
  rw [hVtstar_eq, zero_mul] at hV_le
  linarith

/-- On `x = 1` below `C₄(1, β/(β+3))`, trajectories converge to `C₁(1, 0)` for all `w`. -/
theorem model3_x_one_below_zstar_tendsto_C₁ (w : ℝ) {β : ℝ} (hβ : 0 < β) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hx₀ : p₀.1 = 1) (hz₀ : p₀.2 < β / (β + 3)) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model3C₁) := by
  have hγ0 : ODE.IsGlobalForwardODESol (model3Reg w β) univ (γ 0) γ := by rwa [hγ.apply_zero]
  have hunit := unitSquare_of_sol hp₀ hγ
  have hx_one : ∀ t ≥ 0, (γ t).1 = 1 := fun t ht ↦
    invariant_x_one_model3Reg w β γ hγ0 (by rwa [hγ.apply_zero]) t ht
  let zstar : ℝ := β / (β + 3)
  have hβ3 : 0 < β + 3 := by linarith
  have hz_lt_star : ∀ t ≥ 0, (γ t).2 < zstar := fun t ht ↦ by
    have hneg := neg_on_Icc_of_hasDerivWithinAt_mul (y := fun u ↦ (γ u).2 - zstar)
      (g := fun u ↦ (1 / 2) * (γ u).2 * (1 - (γ u).2) * (β + 3)) ht
      ((snd_cont hγ.continuousOn).mono Icc_subset_Ici_self |>.sub continuousOn_const)
      (continuousOn_x_one_z_fac hγ.continuousOn t)
      (fun s hs ↦ by
        refine ((snd_deriv hγ hs.1).sub_const zstar).congr_deriv ?_
        rw [model3Reg_apply, hx_one s hs.1]; dsimp [zstar]; field_simp [hβ3.ne']; ring)
      (by rw [hγ.apply_zero]; linarith) t ⟨ht, le_rfl⟩
    linarith
  have hz_dec : ∀ t ≥ 0, (γ t).2 ≤ p₀.2 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (snd_cont hγ.continuousOn)
      (fun s hs ↦ snd_deriv hγ hs) (by rw [hγ.apply_zero]) fun s hs _ ↦ by
        obtain ⟨_, _, hz0, hz1⟩ := mem_unitSquare_iff.mp (hunit s hs)
        have hzs : (γ s).2 < zstar := hz_lt_star s hs
        rw [model3Reg_apply, hx_one s hs]
        have hfac : (3 / 2) * (γ s).2 * (1 - (γ s).2) *
            ((1 + w * (1 - 1)) * (γ s).2 - β * 1 * (1 - (γ s).2) / 3) =
            (1 / 2) * (γ s).2 * (1 - (γ s).2) * ((β + 3) * ((γ s).2 - zstar)) := by
          dsimp [zstar]; field_simp [hβ3.ne']; ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg (by norm_num) hz0) (by linarith))
          (mul_nonpos_of_nonneg_of_nonpos hβ3.le (by linarith))
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 0) := by
    have hz1 : p₀.2 < 1 := hz₀.trans ((div_lt_one hβ3).mpr (by linarith))
    refine tendsto_zero_of_logistic_le (c := (β + 3) / 2 * (zstar - p₀.2))
      (mul_pos (by positivity) (sub_pos.mpr hz₀)) (by rw [hγ.apply_zero]; exact hz1)
      (fun t ht ↦ mem_Icc_snd (hunit t ht))
      (snd_cont hγ.continuousOn) (fun s hs ↦ snd_deriv hγ hs) fun s hs ↦ ?_
    obtain ⟨_, _, hz0, _⟩ := mem_unitSquare_iff.mp (hunit s hs)
    have hgap : zstar - p₀.2 ≤ zstar - (γ s).2 := by linarith [hz_dec s hs]
    rw [model3Reg_apply, hx_one s hs]
    have hfac : (3 / 2) * (γ s).2 * (1 - (γ s).2) *
        ((1 + w * (1 - 1)) * (γ s).2 - β * 1 * (1 - (γ s).2) / 3) =
        -((β + 3) / 2 * (zstar - (γ s).2)) * (γ s).2 * (1 - (γ s).2) := by
      dsimp [zstar]; field_simp [hβ3.ne']; ring
    rw [hfac]
    have hprod : 0 ≤ (γ s).2 * (1 - (γ s).2) := mul_nonneg hz0 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ (β + 3) / 2)]
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hx_one t ht).symm)
  rw [model3C₁_def]; exact hx_lim.prodMk_nhds hz_lim

/-- On `x = 1` above `C₄(1, β/(β+3))`, trajectories converge to `C₃(1, 1)` for all `w`. -/
theorem model3_x_one_above_zstar_tendsto_C₃ (w : ℝ) {β : ℝ} (hβ : 0 < β) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hx₀ : p₀.1 = 1) (hz₀ : β / (β + 3) < p₀.2) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model3C₃) := by
  have hγ0 : ODE.IsGlobalForwardODESol (model3Reg w β) univ (γ 0) γ := by rwa [hγ.apply_zero]
  have hunit := unitSquare_of_sol hp₀ hγ
  have hx_one : ∀ t ≥ 0, (γ t).1 = 1 := fun t ht ↦
    invariant_x_one_model3Reg w β γ hγ0 (by rwa [hγ.apply_zero]) t ht
  let zstar : ℝ := β / (β + 3)
  have hβ3 : 0 < β + 3 := by linarith
  have hz_gt_star : ∀ t ≥ 0, zstar < (γ t).2 := fun t ht ↦ by
    have hpos := pos_on_Icc_of_hasDerivWithinAt_mul (y := fun u ↦ (γ u).2 - zstar)
      (g := fun u ↦ (1 / 2) * (γ u).2 * (1 - (γ u).2) * (β + 3)) ht
      ((snd_cont hγ.continuousOn).mono Icc_subset_Ici_self |>.sub continuousOn_const)
      (continuousOn_x_one_z_fac hγ.continuousOn t)
      (fun s hs ↦ by
        refine ((snd_deriv hγ hs.1).sub_const zstar).congr_deriv ?_
        rw [model3Reg_apply, hx_one s hs.1]; dsimp [zstar]; field_simp [hβ3.ne']; ring)
      (by rw [hγ.apply_zero]; linarith) t ⟨ht, le_rfl⟩
    linarith
  have hz_inc : ∀ t ≥ 0, p₀.2 ≤ (γ t).2 := fun t ht ↦ by
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun u ↦ -(γ u).2) (y' := fun u ↦ -(model3Reg w β (γ u)).2) (B := -p₀.2)
      (snd_cont hγ.continuousOn).neg (fun s hs ↦ (snd_deriv hγ hs).neg)
      (by rw [hγ.apply_zero]) fun s hs _ ↦ by
        obtain ⟨_, _, hz0, hz1⟩ := mem_unitSquare_iff.mp (hunit s hs)
        have hzs : zstar < (γ s).2 := hz_gt_star s hs
        rw [neg_nonpos, model3Reg_apply, hx_one s hs]
        have hfac : (3 / 2) * (γ s).2 * (1 - (γ s).2) *
            ((1 + w * (1 - 1)) * (γ s).2 - β * 1 * (1 - (γ s).2) / 3) =
            (1 / 2) * (γ s).2 * (1 - (γ s).2) * ((β + 3) * ((γ s).2 - zstar)) := by
          dsimp [zstar]; field_simp [hβ3.ne']; ring
        rw [hfac]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hz0) (by linarith))
          (mul_nonneg hβ3.le (by linarith))
    linarith [hbar t ht]
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 1) := by
    have hz0 : 0 < p₀.2 := (div_pos hβ hβ3).trans hz₀
    refine tendsto_one_of_logistic_ge (c := (β + 3) / 2 * (p₀.2 - zstar))
      (mul_pos (by positivity) (sub_pos.mpr hz₀)) (by rw [hγ.apply_zero]; exact hz0)
      (fun t ht ↦ mem_Icc_snd (hunit t ht))
      (snd_cont hγ.continuousOn) (fun s hs ↦ snd_deriv hγ hs) fun s hs ↦ ?_
    obtain ⟨_, _, hz0_s, _⟩ := mem_unitSquare_iff.mp (hunit s hs)
    have hgap : p₀.2 - zstar ≤ (γ s).2 - zstar := by linarith [hz_inc s hs]
    rw [model3Reg_apply, hx_one s hs]
    have hfac : (3 / 2) * (γ s).2 * (1 - (γ s).2) *
        ((1 + w * (1 - 1)) * (γ s).2 - β * 1 * (1 - (γ s).2) / 3) =
        ((β + 3) / 2 * ((γ s).2 - zstar)) * (γ s).2 * (1 - (γ s).2) := by
      dsimp [zstar]; field_simp [hβ3.ne']; ring
    rw [hfac]
    have hprod : 0 ≤ (γ s).2 * (1 - (γ s).2) := mul_nonneg hz0_s (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ (β + 3) / 2)]
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hx_one t ht).symm)
  rw [model3C₃_def]; exact hx_lim.prodMk_nhds hz_lim

/-! ### 3. Unified Basin of `C₁(1, 0)` for `w > -1` -/

private lemma hasDerivWithinAt_g2Factor {w β : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u ↦ g2Factor w β (γ u).1 (γ u).2)
      (-(1 / 3) * (γ s).1 * (1 - (γ s).1) * (3 * w * (γ s).2 + β * (1 - (γ s).2)) ^ 2 +
        (3 / 2) * (γ s).2 * (1 - (γ s).2) * (1 + w * (1 - (γ s).1) + β * (γ s).1 / 3) *
          g2Factor w β (γ s).1 (γ s).2)
      (Ici s) s := by
  have hx' := fst_deriv hγ hs
  have hz' := snd_deriv hγ hs
  have h1 := ((hx'.const_sub 1).const_mul w).const_add 1
  have hfac2 := ((hx'.const_mul β).fun_mul (hz'.const_sub 1)).mul_const (3 : ℝ)⁻¹
  have hsub := (h1.fun_mul hz').fun_sub hfac2
  have hcon : (fun u ↦ g2Factor w β (γ u).1 (γ u).2) =
      fun u ↦ (1 + w * (1 - (γ u).1)) * (γ u).2 - β * (γ u).1 * (1 - (γ u).2) * (3 : ℝ)⁻¹ := by
    funext u; rw [g2Factor, div_eq_mul_inv]
  rw [hcon]
  refine hsub.congr_deriv ?_
  rw [model3Reg_apply, g2Factor]
  ring

private lemma g2Factor_le_init_of_neg {w β : ℝ} (hw : -1 < w) (hβ : 0 < β) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hg₀ : g2Factor w β p₀.1 p₀.2 < 0) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    ∀ t ≥ 0, g2Factor w β (γ t).1 (γ t).2 ≤ g2Factor w β p₀.1 p₀.2 := by
  have hunit := unitSquare_of_sol hp₀ hγ
  let g : ℝ → ℝ := fun t ↦ g2Factor w β (γ t).1 (γ t).2
  have hg_cont : ContinuousOn g (Ici 0) := cont_g2 w β hγ.continuousOn
  have hg_deriv_le : ∀ s ≥ 0, g s ≤ 0 →
      -(1 / 3) * (γ s).1 * (1 - (γ s).1) * (3 * w * (γ s).2 + β * (1 - (γ s).2)) ^ 2 +
        (3 / 2) * (γ s).2 * (1 - (γ s).2) * (1 + w * (1 - (γ s).1) + β * (γ s).1 / 3) * g s ≤
      0 := fun s hs hgs ↦ by
    obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp (hunit s hs)
    have hsq : -(1 / 3) * (γ s).1 * (1 - (γ s).1) *
        (3 * w * (γ s).2 + β * (1 - (γ s).2)) ^ 2 ≤ 0 := by
      have hnn : 0 ≤ (1 / 3 : ℝ) * (γ s).1 * (1 - (γ s).1) *
          (3 * w * (γ s).2 + β * (1 - (γ s).2)) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hx0) (by linarith)) (sq_nonneg _)
      linarith
    have hcoeff : 0 ≤ 1 + w * (1 - (γ s).1) + β * (γ s).1 / 3 := by
      have h1 : (γ s).1 + (1 + w) * (1 - (γ s).1) = 1 + w * (1 - (γ s).1) := by ring
      have hnn : 0 ≤ (γ s).1 + (1 + w) * (1 - (γ s).1) :=
        add_nonneg hx0 (mul_nonneg (by linarith) (by linarith))
      linarith [div_nonneg (mul_nonneg hβ.le hx0) (by norm_num : (0 : ℝ) ≤ 3)]
    have hlin : (3 / 2) * (γ s).2 * (1 - (γ s).2) *
        (1 + w * (1 - (γ s).1) + β * (γ s).1 / 3) * g s ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hz0) (by linarith)) hcoeff) hgs
    linarith
  have hg_neg : ∀ t ≥ 0, g t < 0 := fun t ht ↦ by
    by_contra hge
    rw [not_lt] at hge
    let S : Set ℝ := {s ∈ Icc 0 t | 0 ≤ g s}
    have hS_closed : IsClosed S :=
      (hg_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar : ℝ := sInf S
    have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have htstar_pos : 0 < tstar :=
      lt_of_le_of_ne hmem.1.1 fun h ↦ by
        rw [← h] at hmem
        have : g 0 = g2Factor w β p₀.1 p₀.2 := by dsimp [g]; rw [hγ.apply_zero]
        linarith [hmem.2]
    have hlt_before : ∀ s ∈ Ico 0 tstar, g s < 0 := fun s hs ↦ by
      by_contra hnot
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
    have hle_tstar : g tstar ≤ g 0 * Real.exp (-(0 * (tstar - 0))) :=
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (hg_cont.mono Icc_subset_Ici_self)
        (fun s hs ↦ hasDerivWithinAt_g2Factor hγ hs.1)
        (fun s hs ↦ by
          simpa only [neg_zero, zero_mul] using hg_deriv_le s hs.1 (hlt_before s hs).le)
        ⟨htstar_pos.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle_tstar
    have hg0 : g 0 = g2Factor w β p₀.1 p₀.2 := by dsimp [g]; rw [hγ.apply_zero]
    linarith [hmem.2]
  intro t ht
  have hle_t : g t ≤ g 0 * Real.exp (-(0 * (t - 0))) :=
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (hg_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hasDerivWithinAt_g2Factor hγ hs.1)
      (fun s hs ↦ by simpa only [neg_zero, zero_mul] using hg_deriv_le s hs.1 (hg_neg s hs.1).le)
      ⟨ht, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle_t
  have hg0 : g 0 = g2Factor w β p₀.1 p₀.2 := by dsimp [g]; rw [hγ.apply_zero]
  linarith

/-- For `-1 < w` and `0 < β`, the sub-threshold region `{p ∈ unitSquare | 0 < p.1 ∧ p.2 < 1 ∧
(1 + w * (1 - p.1)) * p.2 < β * p.1 * (1 - p.2) / 3}` is positively invariant under
`model3Reg w β`. -/
theorem model3_C₁_basin_positivelyInvariant {w β : ℝ} (hw : -1 < w) (hβ : 0 < β) :
    ODE.IsPositivelyInvariant (model3Reg w β)
      {p : ℝ × ℝ | p ∈ unitSquare ∧ 0 < p.1 ∧ p.2 < 1 ∧
        (1 + w * (1 - p.1)) * p.2 < β * p.1 * (1 - p.2) / 3} := by
  intro γ hγ h0 t ht
  have hunit := unitSquare_positivelyInvariant_model3Reg w β γ hγ h0.1 t ht
  have hx_pos := fst_pos_of_init_pos hγ h0.2.1 t ht
  have hz_lt := snd_lt_one_of_init_lt hγ h0.2.2.1 t ht
  have hg_lt := g2Factor_le_init_of_neg hw hβ h0.1 (sub_neg.mpr h0.2.2.2) hγ t ht
  exact ⟨hunit, hx_pos, hz_lt, sub_neg.mp (hg_lt.trans_lt (sub_neg.mpr h0.2.2.2))⟩

/-- For all `w > -1` and `β > 0`, every solution starting in the sub-threshold basin
`{p ∈ unitSquare | 0 < p.1 ∧ p.2 < 1 ∧ (1 + w * (1 - p.1)) * p.2 < β * p.1 * (1 - p.2) / 3}`
converges to `C₁(1, 0)`. -/
theorem model3_C₁_basin_tendsto {w β : ℝ} (hw : -1 < w) (hβ : 0 < β) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hx₀ : 0 < p₀.1) (hz₀ : p₀.2 < 1)
    (hsub : (1 + w * (1 - p₀.1)) * p₀.2 < β * p₀.1 * (1 - p₀.2) / 3)
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model3C₁) := by
  have hγ0 : ODE.IsGlobalForwardODESol (model3Reg w β) univ (γ 0) γ := by rwa [hγ.apply_zero]
  have hinv : ∀ t ≥ 0, (γ t) ∈ unitSquare ∧ 0 < (γ t).1 ∧ (γ t).2 < 1 ∧
      (1 + w * (1 - (γ t).1)) * (γ t).2 < β * (γ t).1 * (1 - (γ t).2) / 3 := fun t ht ↦
    model3_C₁_basin_positivelyInvariant hw hβ γ hγ0
      (by rw [hγ.apply_zero]; exact ⟨hp₀, hx₀, hz₀, hsub⟩) t ht
  let c₀ : ℝ := -g2Factor w β p₀.1 p₀.2
  have hc₀ : 0 < c₀ := by dsimp [c₀, g2Factor]; linarith
  have hg_bound : ∀ t ≥ 0, g2Factor w β (γ t).1 (γ t).2 ≤ -c₀ := fun t ht ↦ by
    simpa [c₀] using g2Factor_le_init_of_neg hw hβ hp₀ (by dsimp [c₀] at hc₀; linarith) hγ t ht
  have hx_drift : ∀ t ≥ 0, 3 * c₀ ≤ 3 * w * (γ t).2 + β * (1 - (γ t).2) := fun t ht ↦ by
    obtain ⟨hx0, hx1, hz0, _⟩ := mem_unitSquare_iff.mp (hinv t ht).1
    have hgt := hg_bound t ht
    rw [g2Factor_eq] at hgt
    have hnonneg : 0 ≤ (1 + w) * (1 - (γ t).1) * (γ t).2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hz0
    have hx_term : (γ t).1 * ((γ t).2 - β * (1 - (γ t).2) / 3) ≤ -c₀ := by linarith
    have hdiff_nn : 0 ≤ β * (1 - (γ t).2) / 3 - (γ t).2 := by
      by_contra hlt
      rw [not_le] at hlt
      have : 0 ≤ (γ t).1 * ((γ t).2 - β * (1 - (γ t).2) / 3) := mul_nonneg hx0 (by linarith)
      linarith
    have hle1 : (γ t).1 * (β * (1 - (γ t).2) / 3 - (γ t).2) ≤
        1 * (β * (1 - (γ t).2) / 3 - (γ t).2) :=
      mul_le_mul_of_nonneg_right hx1 hdiff_nn
    have hgap : c₀ ≤ β * (1 - (γ t).2) / 3 - (γ t).2 := by linarith
    have hw_nn : 0 ≤ 3 * (w + 1) * (γ t).2 := mul_nonneg (by linarith) hz0
    linarith
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 1) := by
    refine tendsto_one_of_logistic_ge (c := 3 * c₀) (by positivity)
      (by rw [hγ.apply_zero]; exact hx₀) (fun t ht ↦ mem_Icc_fst (hinv t ht).1)
      (fst_cont hγ.continuousOn) (fun s hs ↦ fst_deriv hγ hs) fun s hs ↦ ?_
    obtain ⟨hx0, _, _, _⟩ := mem_unitSquare_iff.mp (hinv s hs).1
    have hprod : 0 ≤ (γ s).1 * (1 - (γ s).1) := mul_nonneg hx0 (by linarith)
    rw [model3Reg_apply]
    nlinarith [hx_drift s hs]
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 0) := by
    refine tendsto_zero_of_logistic_le (c := (3 / 2) * c₀) (by positivity)
      (by rw [hγ.apply_zero]; exact hz₀) (fun t ht ↦ mem_Icc_snd (hinv t ht).1)
      (snd_cont hγ.continuousOn) (fun s hs ↦ snd_deriv hγ hs) fun s hs ↦ ?_
    obtain ⟨_, _, hz0, _⟩ := mem_unitSquare_iff.mp (hinv s hs).1
    have hprod : 0 ≤ (3 / 2 : ℝ) * (γ s).2 * (1 - (γ s).2) :=
      mul_nonneg (mul_nonneg (by positivity) hz0) (by linarith)
    rw [model3Reg_snd_eq_g2Factor]
    have hmul := mul_le_mul_of_nonneg_left (hg_bound s hs) hprod
    linarith
  rw [model3C₁_def]; exact hx_lim.prodMk_nhds hz_lim

/-! ### 4. Regimes `w > 0`, `w = 0`, and `-1 < w < 0` -/

/-- When `w > 0` and `β > 0`, every trajectory starting with `0 < p₀.1` satisfies `x(t) → 1`. -/
theorem model3_pos_w_x_tendsto_one {w β : ℝ} (hw : 0 < w) (hβ : 0 < β) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hx₀ : 0 < p₀.1) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    Tendsto (fun t ↦ (γ t).1) atTop (𝓝 1) := by
  have hunit := unitSquare_of_sol hp₀ hγ
  let c₁ : ℝ := min (3 * w) β
  have hc₁ : 0 < c₁ := lt_min (by linarith) hβ
  refine tendsto_one_of_logistic_ge hc₁ (by rw [hγ.apply_zero]; exact hx₀)
    (fun t ht ↦ mem_Icc_fst (hunit t ht))
    (fst_cont hγ.continuousOn) (fun s hs ↦ fst_deriv hγ hs) fun s hs ↦ ?_
  obtain ⟨hx0, _, hz0, _⟩ := mem_unitSquare_iff.mp (hunit s hs)
  have hlin : c₁ ≤ 3 * w * (γ s).2 + β * (1 - (γ s).2) := by
    have h1 : c₁ * (γ s).2 ≤ 3 * w * (γ s).2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hz0
    have h2 : c₁ * (1 - (γ s).2) ≤ β * (1 - (γ s).2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    linarith
  rw [model3Reg_apply]
  have hprod : 0 ≤ (γ s).1 * (1 - (γ s).1) := mul_nonneg hx0 (by linarith)
  nlinarith

private lemma upper_slab_shift_tendsto_one_of_nonneg_w {w β : ℝ} (hw : 0 ≤ w) (hβ : 0 < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare)
    (hz₀ : β / (β + 3) < p₀.2 ∨ (β / (β + 3) ≤ p₀.2 ∧ p₀.1 < 1)) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    ∃ t₀ ≥ 0, β / (β + 3) < (γ t₀).2 ∧
      (∀ t ≥ 0, γ (t + t₀) ∈ unitSquare ∧ β / (β + 3) ≤ (γ (t + t₀)).2) ∧
      (∀ t ≥ 0, (γ t₀).2 ≤ (γ (t + t₀)).2) ∧
      (∀ t ≥ 0, (β + 3) / 3 * ((γ t₀).2 - β / (β + 3)) ≤
        g2Factor w β (γ (t + t₀)).1 (γ (t + t₀)).2) ∧
      Tendsto (fun t ↦ (γ t).2) atTop (𝓝 1) := by
  have hunit := unitSquare_of_sol hp₀ hγ
  let zstar : ℝ := β / (β + 3)
  have hβ3 : 0 < β + 3 := by linarith
  have hzstar_pos : 0 < zstar := div_pos hβ hβ3
  obtain ⟨t₀, ht₀, hzt₀⟩ := exists_gt_zstar_of_nonneg_w hw hβ hz₀ hγ
  have hγ_s := isGlobalForwardODESol_shift hγ ht₀
  have hslab : ∀ t ≥ 0, (γ (t + t₀)) ∈ unitSquare ∧ zstar ≤ (γ (t + t₀)).2 := fun t ht ↦
    model3_ge_zstar_positivelyInvariant (w := w) (by linarith) hβ (fun u ↦ γ (u + t₀))
      (by simpa only [zero_add] using hγ_s)
      (by simpa only [zero_add] using ⟨hunit t₀ ht₀, hzt₀.le⟩) t ht
  have hz_inc : ∀ t ≥ 0, (γ t₀).2 ≤ (γ (t + t₀)).2 := fun t ht ↦ by
    simpa only [zero_add] using monotone_of_hasDerivWithinAt_nonneg
      (continuousOn_shift ht₀ (snd_cont hγ.continuousOn))
      (fun s hs ↦ hasDerivWithinAt_shift ht₀ hs (fun u hu ↦ snd_deriv hγ hu))
      (fun s hs ↦ by
        obtain ⟨hx0, hx1, hz0, _⟩ := mem_unitSquare_iff.mp (hslab s hs).1
        rw [model3Reg_snd_eq_g2Factor]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hz0) (by linarith))
          (g2Factor_ge_of_ge_zstar (by linarith) hβ hx0 hx1 (hslab s hs).2))
      le_rfl ht
  have hg2_low : ∀ t ≥ 0, (β + 3) / 3 * ((γ t₀).2 - zstar) ≤
      g2Factor w β (γ (t + t₀)).1 (γ (t + t₀)).2 := fun t ht ↦ by
    obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp (hslab t ht).1
    rw [g2Factor_eq]
    have hdiff : (β + 3) / 3 * ((γ t₀).2 - zstar) ≤
        (γ (t + t₀)).2 - β * (1 - (γ (t + t₀)).2) / 3 := by
      have heq : (γ (t + t₀)).2 - β * (1 - (γ (t + t₀)).2) / 3 =
          (β + 3) / 3 * ((γ (t + t₀)).2 - zstar) := by
        dsimp [zstar]; field_simp [hβ3.ne']; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith [hz_inc t ht]) (by positivity)
    have h1 : (β + 3) / 3 * ((γ t₀).2 - zstar) ≤ (γ (t + t₀)).2 := by
      have h_div : 0 ≤ β * (1 - (γ (t + t₀)).2) / 3 :=
        div_nonneg (mul_nonneg hβ.le (by linarith)) (by norm_num)
      linarith
    have hw_ge : (1 - (γ (t + t₀)).1) * (γ (t + t₀)).2 ≤
        (1 + w) * (1 - (γ (t + t₀)).1) * (γ (t + t₀)).2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - (γ (t + t₀)).1) hz0]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - (γ (t + t₀)).1),
      mul_le_mul_of_nonneg_left hdiff hx0]
  let c : ℝ := (3 / 2) * ((β + 3) / 3 * ((γ t₀).2 - zstar))
  have hc : 0 < c := by dsimp [c]; positivity
  have hz_lim_shift : Tendsto (fun t ↦ (γ (t + t₀)).2) atTop (𝓝 1) := by
    refine tendsto_one_of_logistic_ge hc
      (by dsimp [zstar] at hzstar_pos; simpa only [zero_add] using hzstar_pos.trans hzt₀)
      (fun t ht ↦ mem_Icc_snd (hslab t ht).1)
      (continuousOn_shift ht₀ (snd_cont hγ.continuousOn))
      (fun s hs ↦ hasDerivWithinAt_shift ht₀ hs (fun u hu ↦ snd_deriv hγ hu)) fun s hs ↦ ?_
    obtain ⟨_, _, hz0, _⟩ := mem_unitSquare_iff.mp (hslab s hs).1
    have hprod : 0 ≤ (γ (s + t₀)).2 * (1 - (γ (s + t₀)).2) := mul_nonneg hz0 (by linarith)
    rw [model3Reg_snd_eq_g2Factor]
    have hmul := mul_le_mul_of_nonneg_left (hg2_low s hs) (by positivity : (0 : ℝ) ≤ 3 / 2)
    have hle := mul_le_mul_of_nonneg_left hmul hprod
    dsimp only [c, zstar]; linarith
  exact ⟨t₀, ht₀, hzt₀, hslab, hz_inc, hg2_low, (tendsto_add_shift_iff_m3 t₀).mp hz_lim_shift⟩

/-- When `w > 0` and `β > 0`, every solution with `0 < p₀.1` and either `β / (β + 3) < p₀.2`
or `(β / (β + 3) ≤ p₀.2 ∧ p₀.1 < 1)` converges to `C₃(1, 1)`. -/
theorem model3_pos_w_C₃_basin_tendsto {w β : ℝ} (hw : 0 < w) (hβ : 0 < β) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hx₀ : 0 < p₀.1)
    (hz₀ : β / (β + 3) < p₀.2 ∨ (β / (β + 3) ≤ p₀.2 ∧ p₀.1 < 1)) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model3C₃) := by
  have hx_lim := model3_pos_w_x_tendsto_one hw hβ hp₀ hx₀ hγ
  obtain ⟨_, _, _, _, _, _, hz_lim⟩ :=
    upper_slab_shift_tendsto_one_of_nonneg_w hw.le hβ hp₀ hz₀ hγ
  rw [model3C₃_def]; exact hx_lim.prodMk_nhds hz_lim

/-- When `w = 0` and `β > 0`, every trajectory starting with `0 < p₀.1`, `p₀.2 < 1`, and
`p₀.2 < β * p₀.1 / (3 + β * p₀.1)` converges to `C₁(1, 0)`. -/
theorem model3_zero_w_C₁_basin_tendsto {β : ℝ} (hβ : 0 < β) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hx₀ : 0 < p₀.1) (hz₀ : p₀.2 < 1)
    (hsub : p₀.2 < β * p₀.1 / (3 + β * p₀.1)) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg 0 β) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model3C₁) := by
  refine model3_C₁_basin_tendsto (w := 0) (by norm_num) hβ hp₀ hx₀ hz₀ ?_ hγ
  have hden : 0 < 3 + β * p₀.1 := by positivity
  linarith [(lt_div_iff₀ hden).mp hsub]

/-- When `w = 0` and `β > 0`, every solution with `β / (β + 3) < p₀.2` (or
`β / (β + 3) ≤ p₀.2 ∧ p₀.1 < 1`) converges to a point `C₇(x_c, 1)` on the critical line, with
`x_c < 1` whenever `p₀.1 < 1`. -/
theorem model3_zero_w_C₇_basin_tendsto {β : ℝ} (hβ : 0 < β) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare)
    (hz₀ : β / (β + 3) < p₀.2 ∨ (β / (β + 3) ≤ p₀.2 ∧ p₀.1 < 1)) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg 0 β) univ p₀ γ) :
    ∃ x_c ∈ Icc p₀.1 1, (p₀.1 < 1 → x_c < 1) ∧ Tendsto γ atTop (𝓝 (model3C₇ x_c)) := by
  have hunit := unitSquare_of_sol hp₀ hγ
  let zstar : ℝ := β / (β + 3)
  have hβ3 : 0 < β + 3 := by linarith
  have hzstar_pos : 0 < zstar := div_pos hβ hβ3
  have hx_mono_res := tendsto_of_monotone_bddAbove_Ici (hi := 1) (fst_cont hγ.continuousOn)
    (fun s hs ↦ fst_deriv hγ hs)
    (fun s hs ↦ by
      obtain ⟨hx0, _, _, _⟩ := mem_unitSquare_iff.mp (hunit s hs)
      rw [model3Reg_apply]
      nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - (γ s).1),
        mul_nonneg hβ.le (by linarith : 0 ≤ 1 - (γ s).2)])
    (fun s hs ↦ (mem_unitSquare_iff.mp (hunit s hs)).2.1)
  obtain ⟨x_c, hx_c_mem, hx_lim, _⟩ := hx_mono_res
  rw [hγ.apply_zero] at hx_c_mem
  obtain ⟨t₀, ht₀, hzt₀, hslab, hz_inc, hg2_low, hz_lim⟩ :=
    upper_slab_shift_tendsto_one_of_nonneg_w le_rfl hβ hp₀ hz₀ hγ
  let c : ℝ := (3 / 2) * ((β + 3) / 3 * ((γ t₀).2 - zstar))
  have hc : 0 < c := by dsimp [c, zstar]; positivity
  refine ⟨x_c, hx_c_mem, fun hx_lt ↦ ?_, ?_⟩
  · have hx_lt_one := fst_lt_one_of_init_lt hγ hx_lt
    let μ : ℝ := c * (γ t₀).2
    have hμ : 0 < μ := mul_pos hc (hzstar_pos.trans hzt₀)
    have h1z_exp : ∀ t ≥ 0, 1 - (γ (t + t₀)).2 ≤ (1 - (γ t₀).2) * Real.exp (-μ * t) := by
      refine fun t ht ↦ ?_
      have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (V := fun u ↦ 1 - (γ (u + t₀)).2)
        (V' := fun u ↦ -(model3Reg 0 β (γ (u + t₀))).2) (a := 0) (lam := μ)
        (continuousOn_const.sub (continuousOn_shift ht₀ (snd_cont hγ.continuousOn)))
        (fun s hs ↦ (hasDerivWithinAt_shift ht₀ hs (fun u hu ↦ snd_deriv hγ hu)).const_sub 1)
        (fun s hs ↦ by
          obtain ⟨_, _, hz0, hz1⟩ := mem_unitSquare_iff.mp (hslab s hs).1
          rw [model3Reg_snd_eq_g2Factor]
          have h1 : c ≤ (3 / 2) * g2Factor 0 β (γ (s + t₀)).1 (γ (s + t₀)).2 := by
            have := mul_le_mul_of_nonneg_left (hg2_low s hs) (by positivity : (0 : ℝ) ≤ 3 / 2)
            dsimp only [c, zstar]; linarith
          have h2 :
              μ ≤ (3 / 2) * (γ (s + t₀)).2 * g2Factor 0 β (γ (s + t₀)).1 (γ (s + t₀)).2 := by
            have hz_ge := hz_inc s hs
            dsimp only [μ]; nlinarith
          have hmul := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1 - (γ (s + t₀)).2)
          linarith) ht
      simpa only [sub_zero, zero_add] using hle
    let C : ℝ := β * (1 - (γ t₀).2) / μ
    let W : ℝ → ℝ := fun t ↦ -Real.log (1 - (γ (t + t₀)).1) + C * Real.exp (-μ * t)
    have hW_cont : ContinuousOn W (Ici 0) :=
      (ContinuousOn.log
        (continuousOn_const.sub (continuousOn_shift ht₀ (fst_cont hγ.continuousOn)))
        fun t ht ↦ (sub_pos.mpr (hx_lt_one (t + t₀) (add_nonneg ht ht₀))).ne').neg.add
        (continuousOn_const.mul ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousOn))
    have hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W
        ((γ (s + t₀)).1 * β * (1 - (γ (s + t₀)).2) -
          β * (1 - (γ t₀).2) * Real.exp (-μ * s)) (Ici s) s := fun s hs ↦ by
      have h1x_pos : 0 < 1 - (γ (s + t₀)).1 :=
        sub_pos.mpr (hx_lt_one (s + t₀) (add_nonneg hs ht₀))
      have hd1 : HasDerivWithinAt (fun u ↦ -Real.log (1 - (γ (u + t₀)).1))
          ((γ (s + t₀)).1 * β * (1 - (γ (s + t₀)).2)) (Ici s) s := by
        have hd_log := (((hasDerivWithinAt_shift ht₀ hs
          (fun u hu ↦ fst_deriv hγ hu)).const_sub 1).log h1x_pos.ne').neg
        refine hd_log.congr_deriv ?_
        rw [model3Reg_apply]; field_simp [h1x_pos.ne']; ring
      have hd2 : HasDerivWithinAt (fun u ↦ C * Real.exp (-μ * u))
          (-(β * (1 - (γ t₀).2) * Real.exp (-μ * s))) (Ici s) s := by
        have he := (((hasDerivAt_id' s).const_mul (-μ)).exp.const_mul C).hasDerivWithinAt
          (s := Ici s)
        refine he.congr_deriv ?_
        dsimp [C]; field_simp [hμ.ne']
      exact (hd1.add hd2).congr_deriv (sub_eq_add_neg _ _).symm
    have hW_anti : ∀ t ≥ 0, W t ≤ W 0 := fun t ht ↦
      antitone_of_hasDerivWithinAt_nonpos hW_cont hW_deriv (fun s hs ↦ by
        obtain ⟨hx0, _, _, _⟩ := mem_unitSquare_iff.mp (hslab s hs).1
        have hexp := h1z_exp s hs
        have hbx : (γ (s + t₀)).1 * β * (1 - (γ (s + t₀)).2) ≤ β * (1 - (γ (s + t₀)).2) := by
          nlinarith [mul_nonneg hβ.le (by linarith : 0 ≤ 1 - (γ (s + t₀)).2)]
        have hbe : β * (1 - (γ (s + t₀)).2) ≤ β * ((1 - (γ t₀).2) * Real.exp (-μ * s)) :=
          mul_le_mul_of_nonneg_left hexp hβ.le
        linarith) le_rfl ht
    have hx_bound : ∀ t ≥ 0, Real.exp (-W 0) ≤ 1 - (γ (t + t₀)).1 := fun t ht ↦ by
      have hW := hW_anti t ht
      have hC_nn : 0 ≤ C * Real.exp (-μ * t) := by
        dsimp [C]
        exact mul_nonneg (div_nonneg (mul_nonneg hβ.le
          (by linarith [(mem_unitSquare_iff.mp (hunit t₀ ht₀)).2.2.2])) hμ.le)
          (Real.exp_pos _).le
      have hlog : -W 0 ≤ Real.log (1 - (γ (t + t₀)).1) := by dsimp [W] at hW; linarith
      calc Real.exp (-W 0) ≤ Real.exp (Real.log (1 - (γ (t + t₀)).1)) := Real.exp_le_exp.mpr hlog
        _ = 1 - (γ (t + t₀)).1 :=
            Real.exp_log (sub_pos.mpr (hx_lt_one (t + t₀) (add_nonneg ht ht₀)))
    have hlim_sub : Tendsto (fun t ↦ 1 - (γ (t + t₀)).1) atTop (𝓝 (1 - x_c)) :=
      tendsto_const_nhds.sub ((tendsto_add_shift_iff_m3 t₀).mpr hx_lim)
    have hge_lim : Real.exp (-W 0) ≤ 1 - x_c :=
      ge_of_tendsto hlim_sub (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hx_bound t ht)
    linarith [Real.exp_pos (-W 0)]
  · rw [model3C₇_apply]; exact hx_lim.prodMk_nhds hz_lim

/-- When `-1 < w < 0` and `β > 0`, `{p ∈ unitSquare | p.1 < 1 ∧ β / (β - 3 * w) < p.2}` is
positively invariant under `model3Reg w β`. -/
theorem model3_neg_unit_interval_C₂_basin_positivelyInvariant {w β : ℝ}
    (hw1 : -1 < w) (hw0 : w < 0) (hβ : 0 < β) :
    ODE.IsPositivelyInvariant (model3Reg w β)
      {p : ℝ × ℝ | p ∈ unitSquare ∧ p.1 < 1 ∧ β / (β - 3 * w) < p.2} := by
  intro γ hγ h0 t ht
  have hunit := unitSquare_positivelyInvariant_model3Reg w β γ hγ h0.1 t ht
  have hx_lt := fst_lt_one_of_init_lt hγ h0.2.1 t ht
  have hden : 0 < β - 3 * w := by linarith
  let zturn : ℝ := β / (β - 3 * w)
  have hzturn_gt : β / (β + 3) < zturn := div_lt_div_of_pos_left hβ hden (by linarith)
  let zmid : ℝ := (zturn + (γ 0).2) / 2
  have hz_mid_gt : β / (β + 3) < zmid := by dsimp [zmid]; linarith [h0.2.2]
  have hz_gt : zmid < (γ t).2 := by
    have hneg := barrier_lt_of_deriv_nonpos_near (y := fun u ↦ -(γ u).2)
      (y' := fun u ↦ -(model3Reg w β (γ u)).2) (B := -zmid) (δ₀ := zmid - β / (β + 3))
      (sub_pos.mpr hz_mid_gt) (snd_cont hγ.continuousOn).neg
      (fun s hs ↦ (snd_deriv hγ hs).neg) (fun s hs hlo hhi ↦ by
        obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp
          (unitSquare_positivelyInvariant_model3Reg w β γ hγ h0.1 s hs)
        rw [neg_nonpos, model3Reg_snd_eq_g2Factor]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hz0) (by linarith))
          (g2Factor_ge_of_ge_zstar hw1.le hβ hx0 hx1 (by linarith)))
      le_rfl (by dsimp [zmid]; linarith [h0.2.2]) t ht
    linarith
  exact ⟨hunit, hx_lt, by dsimp [zmid] at hz_gt; linarith [h0.2.2]⟩

/-- When `-1 < w < 0` and `β > 0`, every solution starting in
`{p ∈ unitSquare | p.1 < 1 ∧ β / (β - 3 * w) < p.2}` converges to `C₂(0, 1)`. -/
theorem model3_neg_unit_interval_C₂_basin_tendsto {w β : ℝ} (hw1 : -1 < w) (hw0 : w < 0)
    (hβ : 0 < β) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) (hx₀ : p₀.1 < 1)
    (hz₀ : β / (β - 3 * w) < p₀.2) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model3C₂) := by
  have hγ0 : ODE.IsGlobalForwardODESol (model3Reg w β) univ (γ 0) γ := by rwa [hγ.apply_zero]
  have hinv : ∀ t ≥ 0, (γ t) ∈ unitSquare ∧ (γ t).1 < 1 ∧ β / (β - 3 * w) < (γ t).2 :=
    fun t ht ↦ model3_neg_unit_interval_C₂_basin_positivelyInvariant hw1 hw0 hβ γ hγ0
      (by rw [hγ.apply_zero]; exact ⟨hp₀, hx₀, hz₀⟩) t ht
  have hden : 0 < β - 3 * w := by linarith
  let zturn : ℝ := β / (β - 3 * w)
  let zstar : ℝ := β / (β + 3)
  have hβ3 : 0 < β + 3 := by linarith
  have hzturn_gt : zstar < zturn := div_lt_div_of_pos_left hβ hden (by linarith)
  have hz_ge : ∀ t ≥ 0, p₀.2 ≤ (γ t).2 := fun t ht ↦ by
    refine monotone_of_hasDerivWithinAt_nonneg (snd_cont hγ.continuousOn)
      (fun s hs ↦ snd_deriv hγ hs) (fun s hs ↦ ?_) le_rfl ht |>.trans'
      (by rw [hγ.apply_zero])
    obtain ⟨hx0, hx1, hz0, _⟩ := mem_unitSquare_iff.mp (hinv s hs).1
    rw [model3Reg_snd_eq_g2Factor]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hz0) (by linarith))
      (g2Factor_ge_of_ge_zstar hw1.le hβ hx0 hx1 (hzturn_gt.trans (hinv s hs).2.2).le)
  let c_z : ℝ := min ((1 + w) * p₀.2) ((β + 3) / 3 * (p₀.2 - zstar))
  have hcz : 0 < c_z :=
    lt_min (mul_pos (by linarith) ((div_pos hβ hden).trans hz₀))
      (mul_pos (by positivity) (by linarith))
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 1) := by
    refine tendsto_one_of_logistic_ge (c := (3 / 2) * c_z) (by positivity)
      (by rw [hγ.apply_zero]; exact (div_pos hβ hden).trans hz₀)
      (fun t ht ↦ mem_Icc_snd (hinv t ht).1)
      (snd_cont hγ.continuousOn) (fun s hs ↦ snd_deriv hγ hs) fun s hs ↦ ?_
    obtain ⟨hx0, _, hz0_s, _⟩ := mem_unitSquare_iff.mp (hinv s hs).1
    have hgp : c_z ≤ g2Factor w β (γ s).1 (γ s).2 := by
      rw [g2Factor_eq]
      have h1 : (1 + w) * p₀.2 ≤ (1 + w) * (γ s).2 :=
        mul_le_mul_of_nonneg_left (hz_ge s hs) (by linarith)
      have h2 : (β + 3) / 3 * (p₀.2 - zstar) ≤ (γ s).2 - β * (1 - (γ s).2) / 3 := by
        have heq : (γ s).2 - β * (1 - (γ s).2) / 3 = (β + 3) / 3 * ((γ s).2 - zstar) := by
          dsimp [zstar]; field_simp [hβ3.ne']; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (by linarith [hz_ge s hs]) (by positivity)
      have hm1 : c_z ≤ (1 + w) * (γ s).2 := (min_le_left _ _).trans h1
      have hm2 : c_z ≤ (γ s).2 - β * (1 - (γ s).2) / 3 := (min_le_right _ _).trans h2
      nlinarith [mul_le_mul_of_nonneg_left hm1 (by linarith : 0 ≤ 1 - (γ s).1),
        mul_le_mul_of_nonneg_left hm2 hx0]
    rw [model3Reg_snd_eq_g2Factor]
    have hprod : 0 ≤ (γ s).2 * (1 - (γ s).2) := mul_nonneg hz0_s (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hgp (by positivity : (0 : ℝ) ≤ 3 / 2)]
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) := by
    refine tendsto_zero_of_logistic_le (c := (β - 3 * w) * (p₀.2 - zturn))
      (mul_pos hden (sub_pos.mpr hz₀)) (by rw [hγ.apply_zero]; exact hx₀)
      (fun t ht ↦ mem_Icc_fst (hinv t ht).1)
      (fst_cont hγ.continuousOn) (fun s hs ↦ fst_deriv hγ hs) fun s hs ↦ ?_
    obtain ⟨hx0, _, _, _⟩ := mem_unitSquare_iff.mp (hinv s hs).1
    have hlin : 3 * w * (γ s).2 + β * (1 - (γ s).2) ≤ -((β - 3 * w) * (p₀.2 - zturn)) := by
      have heq : 3 * w * (γ s).2 + β * (1 - (γ s).2) = -((β - 3 * w) * ((γ s).2 - zturn)) := by
        dsimp [zturn]; field_simp [hden.ne']; ring
      rw [heq]
      nlinarith [hz_ge s hs]
    rw [model3Reg_apply]
    have hprod : 0 ≤ (γ s).1 * (1 - (γ s).1) := mul_nonneg hx0 (by linarith)
    nlinarith
  rw [model3C₂_def]; exact hx_lim.prodMk_nhds hz_lim

/-! ### 5. Exact `w = -1` Phase Portrait and Conserved First Integral -/

private lemma continuousOn_neg_one_z_fac {β : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ContinuousOn γ (Ici 0)) (t : ℝ) :
    ContinuousOn (fun u ↦ (1 / 2 : ℝ) * (γ u).1 * (γ u).2 * (1 - (γ u).2) * (β + 3))
      (Icc 0 t) :=
  ((((continuousOn_const.mul ((fst_cont hγ).mono Icc_subset_Ici_self)).mul
    ((snd_cont hγ).mono Icc_subset_Ici_self)).mul
    (continuousOn_const.sub ((snd_cont hγ).mono Icc_subset_Ici_self))).mul continuousOn_const)

/-- Sign structure of `model3Reg (-1) β` on `interiorUnitSquare` across `z = β / (β + 3)`. -/
theorem model3_neg_one_deriv_signs {β : ℝ} (hβ : 0 < β) {p : ℝ × ℝ}
    (hp : p ∈ interiorUnitSquare) :
    (p.2 < β / (β + 3) → 0 < (model3Reg (-1) β p).1 ∧ (model3Reg (-1) β p).2 < 0) ∧
    (β / (β + 3) < p.2 → (model3Reg (-1) β p).1 < 0 ∧ 0 < (model3Reg (-1) β p).2) := by
  obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_interiorUnitSquare_iff.mp hp
  have hβ3 : β + 3 ≠ 0 := by linarith
  have h1 : (model3Reg (-1) β p).1 = -((β + 3) * p.1 * (1 - p.1) * (p.2 - β / (β + 3))) := by
    rw [model3Reg_apply]; field_simp [hβ3]; ring
  have h2 : (model3Reg (-1) β p).2 =
      (1 / 2) * p.1 * p.2 * (1 - p.2) * ((β + 3) * (p.2 - β / (β + 3))) := by
    rw [model3Reg_apply]; field_simp [hβ3]; ring
  rw [h1, h2]
  constructor
  · intro hlt
    have hneg : p.2 - β / (β + 3) < 0 := sub_neg.mpr hlt
    refine ⟨?_, ?_⟩
    · have : (β + 3) * p.1 * (1 - p.1) * (p.2 - β / (β + 3)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (mul_pos (by linarith) hx0) (by linarith)) hneg
      linarith
    · exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos (by positivity) hx0) hz0)
        (by linarith)) (mul_neg_of_pos_of_neg (by linarith) hneg)
  · intro hgt
    have hpos : 0 < p.2 - β / (β + 3) := sub_pos.mpr hgt
    refine ⟨?_, ?_⟩
    · have : 0 < (β + 3) * p.1 * (1 - p.1) * (p.2 - β / (β + 3)) :=
        mul_pos (mul_pos (mul_pos (by linarith) hx0) (by linarith)) hpos
      linarith
    · exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) hx0) hz0) (by linarith))
        (mul_pos (by linarith) hpos)

/-- When `w = -1` and `β > 0`, every trajectory with `0 < p₀.1` and `p₀.2 < β / (β + 3)`
converges to `C₁(1, 0)`. -/
theorem model3_neg_one_below_zstar_tendsto_C₁ {β : ℝ} (hβ : 0 < β) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hx₀ : 0 < p₀.1) (hz₀ : p₀.2 < β / (β + 3)) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg (-1) β) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model3C₁) := by
  have hunit := unitSquare_of_sol hp₀ hγ
  let zstar : ℝ := β / (β + 3)
  have hβ3 : 0 < β + 3 := by linarith
  have hz_lt_star : ∀ t ≥ 0, (γ t).2 < zstar := fun t ht ↦ by
    have hneg := neg_on_Icc_of_hasDerivWithinAt_mul (y := fun u ↦ (γ u).2 - zstar)
      (g := fun u ↦ (1 / 2) * (γ u).1 * (γ u).2 * (1 - (γ u).2) * (β + 3)) ht
      ((snd_cont hγ.continuousOn).mono Icc_subset_Ici_self |>.sub continuousOn_const)
      (continuousOn_neg_one_z_fac hγ.continuousOn t)
      (fun s hs ↦ by
        refine ((snd_deriv hγ hs.1).sub_const zstar).congr_deriv ?_
        rw [model3Reg_apply]; dsimp [zstar]; field_simp [hβ3.ne']; ring)
      (by rw [hγ.apply_zero]; linarith) t ⟨ht, le_rfl⟩
    linarith
  have hz_dec : ∀ t ≥ 0, (γ t).2 ≤ p₀.2 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (snd_cont hγ.continuousOn)
      (fun s hs ↦ snd_deriv hγ hs) (by rw [hγ.apply_zero]) fun s hs _ ↦ by
        obtain ⟨hx0, _, hz0, hz1⟩ := mem_unitSquare_iff.mp (hunit s hs)
        have hzs : (γ s).2 < zstar := hz_lt_star s hs
        rw [model3Reg_apply]
        have hfac : (3 / 2) * (γ s).2 * (1 - (γ s).2) *
            ((1 + -1 * (1 - (γ s).1)) * (γ s).2 - β * (γ s).1 * (1 - (γ s).2) / 3) =
            (1 / 2) * (γ s).1 * (γ s).2 * (1 - (γ s).2) * ((β + 3) * ((γ s).2 - zstar)) := by
          dsimp [zstar]; field_simp [hβ3.ne']; ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0) hz0) (by linarith))
          (mul_nonpos_of_nonneg_of_nonpos hβ3.le (by linarith))
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 1) := by
    refine tendsto_one_of_logistic_ge (c := (β + 3) * (zstar - p₀.2))
      (mul_pos hβ3 (sub_pos.mpr hz₀)) (by rw [hγ.apply_zero]; exact hx₀)
      (fun t ht ↦ mem_Icc_fst (hunit t ht))
      (fst_cont hγ.continuousOn) (fun s hs ↦ fst_deriv hγ hs) fun s hs ↦ ?_
    obtain ⟨hx0, _, _, _⟩ := mem_unitSquare_iff.mp (hunit s hs)
    have hgap : zstar - p₀.2 ≤ zstar - (γ s).2 := by linarith [hz_dec s hs]
    rw [model3Reg_apply]
    have hfac : (γ s).1 * (1 - (γ s).1) * (3 * (-1) * (γ s).2 + β * (1 - (γ s).2)) =
        (β + 3) * (zstar - (γ s).2) * (γ s).1 * (1 - (γ s).1) := by
      dsimp [zstar]; field_simp [hβ3.ne']; ring
    rw [hfac]
    have h1 : (β + 3) * (zstar - p₀.2) ≤ (β + 3) * (zstar - (γ s).2) :=
      mul_le_mul_of_nonneg_left hgap hβ3.le
    dsimp only; nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - (γ s).1)]
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 0) := by
    let c : ℝ := (β + 3) / 2 * (zstar - p₀.2)
    have hc : 0 < c := mul_pos (by positivity) (sub_pos.mpr hz₀)
    refine tendsto_zero_of_logistic_affine_le (c := c) (err := fun t ↦ c * (1 - (γ t).1))
      hc (fun t ht ↦ (mem_unitSquare_iff.mp (hunit t ht)).2.2.1)
      (fun t ht ↦ (hz_lt_star t ht).trans ((div_lt_one hβ3).mpr (by linarith)))
      (snd_cont hγ.continuousOn) (fun s hs ↦ snd_deriv hγ hs) (fun s hs ↦ ?_) ?_
    · obtain ⟨_, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp (hunit s hs)
      have hgap : zstar - p₀.2 ≤ zstar - (γ s).2 := by linarith [hz_dec s hs]
      rw [model3Reg_apply]
      have hfac : (3 / 2) * (γ s).2 * (1 - (γ s).2) *
          ((1 + -1 * (1 - (γ s).1)) * (γ s).2 - β * (γ s).1 * (1 - (γ s).2) / 3) =
          (γ s).2 * (1 - (γ s).2) * (-((β + 3) / 2 * (zstar - (γ s).2)) * (γ s).1) := by
        dsimp [zstar]; field_simp [hβ3.ne']; ring
      rw [hfac]
      have hprod : 0 ≤ (γ s).2 * (1 - (γ s).2) := mul_nonneg hz0 (by linarith)
      have hlin : -((β + 3) / 2 * (zstar - (γ s).2)) * (γ s).1 ≤ -c + c * (1 - (γ s).1) := by
        have h1 : c ≤ (β + 3) / 2 * (zstar - (γ s).2) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
        have h2 : -c + c * (1 - (γ s).1) = -c * (γ s).1 := by ring
        rw [h2]
        nlinarith [(mem_unitSquare_iff.mp (hunit s hs)).1]
      exact mul_le_mul_of_nonneg_left hlin hprod
    · have hsub : Tendsto (fun t ↦ c * (1 - (γ t).1)) atTop (𝓝 (c * (1 - 1))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hx_lim)
      simpa using hsub
  rw [model3C₁_def]; exact hx_lim.prodMk_nhds hz_lim

/-- When `w = -1` and `β > 0`, every solution with `p₀.1 < 1` and `β / (β + 3) < p₀.2 < 1`
remains in `[0, 1) × (β / (β + 3), 1)`, preserves the exact first integral
`z² / ((1 - z)² (1 - x))`, and converges to `C₅(0, z_c)` with `z_c ∈ (β / (β + 3), 1)`. -/
theorem model3_neg_one_above_zstar_invariant_and_tendsto_C₅ {β : ℝ} (hβ : 0 < β) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hx₀ : p₀.1 < 1) (hz₀ : β / (β + 3) < p₀.2) (hz₁ : p₀.2 < 1)
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model3Reg (-1) β) univ p₀ γ) :
    (∀ t ≥ 0, (γ t).1 < 1 ∧ β / (β + 3) < (γ t).2 ∧ (γ t).2 < 1 ∧
      (γ t).2 ^ 2 / ((1 - (γ t).2) ^ 2 * (1 - (γ t).1)) =
        p₀.2 ^ 2 / ((1 - p₀.2) ^ 2 * (1 - p₀.1))) ∧
    ∃ z_c ∈ Ioo (β / (β + 3)) 1,
      z_c ^ 2 / (1 - z_c) ^ 2 = p₀.2 ^ 2 / ((1 - p₀.2) ^ 2 * (1 - p₀.1)) ∧
      Tendsto γ atTop (𝓝 (model3C₅ z_c)) := by
  have hunit := unitSquare_of_sol hp₀ hγ
  let zstar : ℝ := β / (β + 3)
  have hβ3 : 0 < β + 3 := by linarith
  have hzstar_pos : 0 < zstar := div_pos hβ hβ3
  have hx_lt : ∀ t ≥ 0, (γ t).1 < 1 := fst_lt_one_of_init_lt hγ hx₀
  have hz_lt : ∀ t ≥ 0, (γ t).2 < 1 := snd_lt_one_of_init_lt hγ hz₁
  have hz_gt : ∀ t ≥ 0, zstar < (γ t).2 := fun t ht ↦ by
    have hpos := pos_on_Icc_of_hasDerivWithinAt_mul (y := fun u ↦ (γ u).2 - zstar)
      (g := fun u ↦ (1 / 2) * (γ u).1 * (γ u).2 * (1 - (γ u).2) * (β + 3)) ht
      ((snd_cont hγ.continuousOn).mono Icc_subset_Ici_self |>.sub continuousOn_const)
      (continuousOn_neg_one_z_fac hγ.continuousOn t)
      (fun s hs ↦ by
        refine ((snd_deriv hγ hs.1).sub_const zstar).congr_deriv ?_
        rw [model3Reg_apply]; dsimp [zstar]; field_simp [hβ3.ne']; ring)
      (by rw [hγ.apply_zero]; linarith) t ⟨ht, le_rfl⟩
    linarith
  let I : ℝ → ℝ := fun t ↦ (γ t).2 ^ 2 / ((1 - (γ t).2) ^ 2 * (1 - (γ t).1))
  have hI_cont : ContinuousOn I (Ici 0) :=
    ((snd_cont hγ.continuousOn).pow 2).div
      (((continuousOn_const.sub (snd_cont hγ.continuousOn)).pow 2).mul
        (continuousOn_const.sub (fst_cont hγ.continuousOn)))
      fun t ht ↦ mul_ne_zero (pow_ne_zero 2 (sub_pos.mpr (hz_lt t ht)).ne')
        (sub_pos.mpr (hx_lt t ht)).ne'
  have hI_deriv : ∀ s ≥ 0, HasDerivWithinAt I 0 (Ici s) s := fun s hs ↦ by
    have hz1_ne : 1 - (γ s).2 ≠ 0 := (sub_pos.mpr (hz_lt s hs)).ne'
    have hx1_ne : 1 - (γ s).1 ≠ 0 := (sub_pos.mpr (hx_lt s hs)).ne'
    have hden_ne : (1 - (γ s).2) ^ 2 * (1 - (γ s).1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hz1_ne) hx1_ne
    have hnum : HasDerivWithinAt (fun u ↦ (γ u).2 ^ 2)
        (2 * (γ s).2 * (model3Reg (-1) β (γ s)).2) (Ici s) s := by
      simpa only [sq] using ((snd_deriv hγ hs).fun_mul (snd_deriv hγ hs)).congr_deriv (by ring)
    have h1z2 : HasDerivWithinAt (fun u ↦ (1 - (γ u).2) ^ 2)
        (2 * (1 - (γ s).2) * -(model3Reg (-1) β (γ s)).2) (Ici s) s := by
      have hd := (snd_deriv hγ hs).const_sub 1
      simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring)
    have hden := h1z2.fun_mul ((fst_deriv hγ hs).const_sub 1)
    refine (hnum.fun_div hden hden_ne).congr_deriv ?_
    rw [model3Reg_apply]
    field_simp [hz1_ne, hx1_ne]
    ring
  have hI_const : ∀ t ≥ 0, I t = p₀.2 ^ 2 / ((1 - p₀.2) ^ 2 * (1 - p₀.1)) := fun t ht ↦ by
    have hle := antitone_of_hasDerivWithinAt_nonpos hI_cont hI_deriv
      (fun _ _ ↦ le_rfl) le_rfl ht
    have hge := monotone_of_hasDerivWithinAt_nonneg hI_cont hI_deriv
      (fun _ _ ↦ le_rfl) le_rfl ht
    have h0 : I 0 = p₀.2 ^ 2 / ((1 - p₀.2) ^ 2 * (1 - p₀.1)) := by dsimp [I]; rw [hγ.apply_zero]
    linarith
  have hz_inc : ∀ s ≥ 0, 0 ≤ (model3Reg (-1) β (γ s)).2 := fun s hs ↦ by
    obtain ⟨hx0, _, hz0, hz1_s⟩ := mem_unitSquare_iff.mp (hunit s hs)
    have hzs := hz_gt s hs
    rw [model3Reg_apply]
    have hfac : (3 / 2) * (γ s).2 * (1 - (γ s).2) *
        ((1 + -1 * (1 - (γ s).1)) * (γ s).2 - β * (γ s).1 * (1 - (γ s).2) / 3) =
        (1 / 2) * (γ s).1 * (γ s).2 * (1 - (γ s).2) * ((β + 3) * ((γ s).2 - zstar)) := by
      dsimp [zstar]; field_simp [hβ3.ne']; ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hx0) hz0) (by linarith))
      (mul_nonneg hβ3.le (by linarith))
  have hz_ge : ∀ t ≥ 0, p₀.2 ≤ (γ t).2 := fun t ht ↦
    (monotone_of_hasDerivWithinAt_nonneg (snd_cont hγ.continuousOn) (fun s hs ↦ snd_deriv hγ hs)
      hz_inc le_rfl ht).trans' (by rw [hγ.apply_zero])
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) := by
    refine tendsto_zero_of_logistic_le (c := (β + 3) * (p₀.2 - zstar))
      (mul_pos hβ3 (sub_pos.mpr hz₀)) (by rw [hγ.apply_zero]; exact hx₀)
      (fun t ht ↦ mem_Icc_fst (hunit t ht))
      (fst_cont hγ.continuousOn) (fun s hs ↦ fst_deriv hγ hs) fun s hs ↦ ?_
    obtain ⟨hx0, _, _, _⟩ := mem_unitSquare_iff.mp (hunit s hs)
    have hgap : p₀.2 - zstar ≤ (γ s).2 - zstar := by linarith [hz_ge s hs]
    rw [model3Reg_apply]
    have hfac : (γ s).1 * (1 - (γ s).1) * (3 * (-1) * (γ s).2 + β * (1 - (γ s).2)) =
        -((β + 3) * ((γ s).2 - zstar)) * (γ s).1 * (1 - (γ s).1) := by
      dsimp [zstar]; field_simp [hβ3.ne']; ring
    rw [hfac]
    nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - (γ s).1)]
  obtain ⟨z_c, hz_c_mem, hz_lim, _⟩ := tendsto_of_monotone_bddAbove_Ici (hi := 1)
    (snd_cont hγ.continuousOn) (fun s hs ↦ snd_deriv hγ hs) hz_inc
    (fun s hs ↦ (mem_unitSquare_iff.mp (hunit s hs)).2.2.2)
  rw [hγ.apply_zero] at hz_c_mem
  have hI0_pos : 0 < I 0 := by
    dsimp [I]
    rw [hγ.apply_zero]
    exact div_pos (sq_pos_of_pos (hzstar_pos.trans hz₀))
      (mul_pos (sq_pos_of_pos (sub_pos.mpr hz₁)) (sub_pos.mpr hx₀))
  have h1zc_lb : ∀ t ≥ 0, p₀.2 ^ 2 / I 0 ≤ (1 - (γ t).2) ^ 2 := fun t ht ↦ by
    have hIt := hI_const t ht
    have hI0_eq : I 0 = p₀.2 ^ 2 / ((1 - p₀.2) ^ 2 * (1 - p₀.1)) := by
      dsimp [I]; rw [hγ.apply_zero]
    have h1x_le : 1 - (γ t).1 ≤ 1 := by linarith [(mem_unitSquare_iff.mp (hunit t ht)).1]
    have h1x_pos : 0 < 1 - (γ t).1 := sub_pos.mpr (hx_lt t ht)
    have h1z_pos : 0 < 1 - (γ t).2 := sub_pos.mpr (hz_lt t ht)
    have hmul : (1 - (γ t).2) ^ 2 * (1 - (γ t).1) = (γ t).2 ^ 2 / I 0 := by
      dsimp [I] at hIt; rw [hI0_eq, ← hIt]
      field_simp [hI0_pos.ne', h1z_pos.ne', h1x_pos.ne', (hzstar_pos.trans (hz_gt t ht)).ne']
    have hzt_sq : p₀.2 ^ 2 ≤ (γ t).2 ^ 2 :=
      sq_le_sq' (by linarith [hzstar_pos.trans hz₀, hz_ge t ht]) (hz_ge t ht)
    have hdiv : p₀.2 ^ 2 / I 0 ≤ (γ t).2 ^ 2 / I 0 := div_le_div_of_nonneg_right hzt_sq hI0_pos.le
    have hle1 : (1 - (γ t).2) ^ 2 * (1 - (γ t).1) ≤ (1 - (γ t).2) ^ 2 := by
      nlinarith [sq_nonneg (1 - (γ t).2)]
    linarith
  have hz_c_lt : z_c < 1 := by
    have hlim_sq : Tendsto (fun t ↦ (1 - (γ t).2) ^ 2) atTop (𝓝 ((1 - z_c) ^ 2)) :=
      (tendsto_const_nhds.sub hz_lim).pow 2
    have hge_lim : p₀.2 ^ 2 / I 0 ≤ (1 - z_c) ^ 2 :=
      ge_of_tendsto hlim_sq (eventually_ge_atTop (0 : ℝ) |>.mono h1zc_lb)
    have hpos_lb : 0 < p₀.2 ^ 2 / I 0 := div_pos (sq_pos_of_pos (hzstar_pos.trans hz₀)) hI0_pos
    by_contra hge1
    have h1zc : z_c = 1 := le_antisymm hz_c_mem.2 (not_lt.mp hge1)
    rw [h1zc, sub_self] at hge_lim
    simp only [sq, mul_zero] at hge_lim hpos_lb
    linarith
  have hz_c_gt : zstar < z_c := hz₀.trans_le hz_c_mem.1
  have hI_lim : Tendsto I atTop (𝓝 (z_c ^ 2 / (1 - z_c) ^ 2)) := by
    have hden_lim : Tendsto (fun t ↦ (1 - (γ t).2) ^ 2 * (1 - (γ t).1)) atTop
        (𝓝 ((1 - z_c) ^ 2 * (1 - 0))) :=
      ((tendsto_const_nhds.sub hz_lim).pow 2).mul (tendsto_const_nhds.sub hx_lim)
    have hq : Tendsto I atTop (𝓝 (z_c ^ 2 / ((1 - z_c) ^ 2 * (1 - 0)))) :=
      (hz_lim.pow 2).div hden_lim (by simp [(sub_pos.mpr hz_c_lt).ne'])
    simpa only [sub_zero, mul_one] using hq
  have hI_eq_lim : z_c ^ 2 / (1 - z_c) ^ 2 = p₀.2 ^ 2 / ((1 - p₀.2) ^ 2 * (1 - p₀.1)) :=
    tendsto_nhds_unique hI_lim (tendsto_const_nhds.congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hI_const t ht).symm))
  refine ⟨fun t ht ↦ ⟨hx_lt t ht, hz_gt t ht, hz_lt t ht, hI_const t ht⟩,
    z_c, ⟨hz_c_gt, hz_c_lt⟩, hI_eq_lim, ?_⟩
  rw [model3C₅_apply]; exact hx_lim.prodMk_nhds hz_lim

/-- When `w = -1` on `z = 1` with `p₀.1 < 1`, solutions converge to `C₂(0, 1) = C₅(0, 1)`. -/
theorem model3_neg_one_z_one_tendsto_C₂ (β : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare)
    (hx₀ : p₀.1 < 1) (hz₀ : p₀.2 = 1) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg (-1) β) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model3C₂) := by
  have hγ0 : ODE.IsGlobalForwardODESol (model3Reg (-1) β) univ (γ 0) γ := by rwa [hγ.apply_zero]
  have hunit := unitSquare_of_sol hp₀ hγ
  have hz_one : ∀ t ≥ 0, (γ t).2 = 1 := fun t ht ↦
    invariant_z_one_model3Reg (-1) β γ hγ0 (by rwa [hγ.apply_zero]) t ht
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) := by
    refine tendsto_zero_of_logistic_le (c := 3) (by norm_num) (by rw [hγ.apply_zero]; exact hx₀)
      (fun t ht ↦ mem_Icc_fst (hunit t ht))
      (fst_cont hγ.continuousOn) (fun s hs ↦ fst_deriv hγ hs) fun s hs ↦ by
        rw [model3Reg_apply, hz_one s hs]; ring_nf; rfl
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hz_one t ht).symm)
  rw [model3C₂_def]; exact hx_lim.prodMk_nhds hz_lim

/-! ### 6. Regime `w < -1`: Global Attraction of `(0, 1) × [0, 1)` to `C₁(1, 0)` -/

private lemma model3Reg_snd_nonpos_of_lt_neg_one_le_zturn {w β : ℝ} (hw : w < -1) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) (hz : p.2 ≤ β / (β - 3 * w)) :
    (model3Reg w β p).2 ≤ 0 := by
  obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp hp
  have hden : 0 < β - 3 * w := by linarith
  have hβ3 : 0 < β + 3 := by linarith
  have hzturn_lt : β / (β - 3 * w) < β / (β + 3) := div_lt_div_of_pos_left hβ hβ3 (by linarith)
  rw [model3Reg_snd_eq_g2Factor, g2Factor_eq]
  have h1 : (1 + w) * (1 - p.1) * p.2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hz0
  have h2 : p.1 * (p.2 - β * (1 - p.2) / 3) ≤ 0 := by
    have heq : p.2 - β * (1 - p.2) / 3 = (β + 3) / 3 * (p.2 - β / (β + 3)) := by
      field_simp [hβ3.ne']; ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos hx0
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by positivity) hz0) (by linarith)) (by linarith)

/-- When `w < -1` and `β > 0`, `{p ∈ unitSquare | p.2 < β / (β - 3 * w)}` is positively
invariant under `model3Reg w β`. -/
theorem model3_lt_neg_one_below_zturn_positivelyInvariant {w β : ℝ} (hw : w < -1)
    (hβ : 0 < β) :
    ODE.IsPositivelyInvariant (model3Reg w β)
      {p : ℝ × ℝ | p ∈ unitSquare ∧ p.2 < β / (β - 3 * w)} := by
  intro γ hγ h0 t ht
  have hunit := unitSquare_positivelyInvariant_model3Reg w β γ hγ h0.1 t ht
  have hden : 0 < β - 3 * w := by linarith
  have hz_lt : (γ t).2 < β / (β - 3 * w) := barrier_lt_of_deriv_nonpos_near
    (y := fun u ↦ (γ u).2) (y' := fun u ↦ (model3Reg w β (γ u)).2)
    (B := β / (β - 3 * w)) (δ₀ := β / (β - 3 * w))
    (div_pos hβ hden) (snd_cont hγ.continuousOn) (fun s hs ↦ snd_deriv hγ hs)
    (fun s hs _ hhi ↦ model3Reg_snd_nonpos_of_lt_neg_one_le_zturn hw hβ
      (unitSquare_positivelyInvariant_model3Reg w β γ hγ h0.1 s hs) hhi)
    le_rfl h0.2 t ht
  exact ⟨hunit, hz_lt⟩

private lemma model3_lt_neg_one_below_zturn_tendsto_C₁ {w β : ℝ} (hw : w < -1) (hβ : 0 < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) (hx₀ : 0 < p₀.1) (hz₀ : p₀.2 < β / (β - 3 * w))
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model3C₁) := by
  have hγ0 : ODE.IsGlobalForwardODESol (model3Reg w β) univ (γ 0) γ := by rwa [hγ.apply_zero]
  have hinv : ∀ t ≥ 0, (γ t) ∈ unitSquare ∧ (γ t).2 < β / (β - 3 * w) := fun t ht ↦
    model3_lt_neg_one_below_zturn_positivelyInvariant hw hβ γ hγ0
      (by rw [hγ.apply_zero]; exact ⟨hp₀, hz₀⟩) t ht
  have hden : 0 < β - 3 * w := by linarith
  let zturn : ℝ := β / (β - 3 * w)
  let zstar : ℝ := β / (β + 3)
  have hβ3 : 0 < β + 3 := by linarith
  have hzturn_lt : zturn < zstar := div_lt_div_of_pos_left hβ hβ3 (by linarith)
  have hz_dec : ∀ t ≥ 0, (γ t).2 ≤ p₀.2 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (snd_cont hγ.continuousOn)
      (fun s hs ↦ snd_deriv hγ hs) (by rw [hγ.apply_zero]) fun s hs _ ↦
        model3Reg_snd_nonpos_of_lt_neg_one_le_zturn hw hβ (hinv s hs).1 (hinv s hs).2.le
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 1) := by
    refine tendsto_one_of_logistic_ge (c := (β - 3 * w) * (zturn - p₀.2))
      (mul_pos hden (sub_pos.mpr hz₀)) (by rw [hγ.apply_zero]; exact hx₀)
      (fun t ht ↦ mem_Icc_fst (hinv t ht).1)
      (fst_cont hγ.continuousOn) (fun s hs ↦ fst_deriv hγ hs) fun s hs ↦ ?_
    obtain ⟨hx0, _, _, _⟩ := mem_unitSquare_iff.mp (hinv s hs).1
    have heq : 3 * w * (γ s).2 + β * (1 - (γ s).2) = (β - 3 * w) * (zturn - (γ s).2) := by
      dsimp [zturn]; field_simp [hden.ne']; ring
    rw [model3Reg_apply, heq]
    have hgap : zturn - p₀.2 ≤ zturn - (γ s).2 := by linarith [hz_dec s hs]
    have h1 : (β - 3 * w) * (zturn - p₀.2) ≤ (β - 3 * w) * (zturn - (γ s).2) :=
      mul_le_mul_of_nonneg_left hgap hden.le
    dsimp only; nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - (γ s).1)]
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 0) := by
    let c : ℝ := (β + 3) / 2 * (zstar - zturn)
    have hc : 0 < c := mul_pos (by positivity) (sub_pos.mpr hzturn_lt)
    refine tendsto_zero_of_logistic_affine_le (c := c) (err := fun t ↦ c * (1 - (γ t).1))
      hc (fun t ht ↦ (mem_unitSquare_iff.mp (hinv t ht).1).2.2.1)
      (fun t ht ↦ (hinv t ht).2.trans (hzturn_lt.trans ((div_lt_one hβ3).mpr (by linarith))))
      (snd_cont hγ.continuousOn) (fun s hs ↦ snd_deriv hγ hs) (fun s hs ↦ ?_) ?_
    · obtain ⟨hx0, _, hz0, _⟩ := mem_unitSquare_iff.mp (hinv s hs).1
      have hzt : (γ s).2 < zturn := (hinv s hs).2
      rw [model3Reg_snd_eq_g2Factor, g2Factor_eq]
      have h1 : (1 + w) * (1 - (γ s).1) * (γ s).2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hz0
      have heq : (γ s).2 - β * (1 - (γ s).2) / 3 = (β + 3) / 3 * ((γ s).2 - zstar) := by
        dsimp [zstar]; field_simp [hβ3.ne']; ring
      have h2 : (γ s).1 * ((γ s).2 - β * (1 - (γ s).2) / 3) ≤
          -((β + 3) / 3 * (zstar - zturn)) * (γ s).1 := by
        have hdiff : (β + 3) / 3 * ((γ s).2 - zstar) ≤ -((β + 3) / 3 * (zstar - zturn)) := by
          nlinarith [hzt]
        rw [heq]
        exact (mul_le_mul_of_nonneg_left hdiff hx0).trans_eq (mul_comm _ _)
      have hprod : 0 ≤ (γ s).2 * (1 - (γ s).2) := mul_nonneg hz0 (by linarith)
      have hce : -c + c * (1 - (γ s).1) =
          -(3 / 2) * ((β + 3) / 3 * (zstar - zturn)) * (γ s).1 := by
        dsimp [c]; ring
      rw [hce]; nlinarith
    · have hsub : Tendsto (fun t ↦ c * (1 - (γ t).1)) atTop (𝓝 (c * (1 - 1))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hx_lim)
      simpa using hsub
  rw [model3C₁_def]; exact hx_lim.prodMk_nhds hz_lim

/-- When `w < -1` and `β > 0`, `C₁(1, 0)` is globally attracting on `(0, 1) × [0, 1)`. -/
theorem model3_lt_neg_one_global_tendsto_C₁ {w β : ℝ} (hw : w < -1) (hβ : 0 < β) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hx₀ : 0 < p₀.1) (hx₁ : p₀.1 < 1) (hz₁ : p₀.2 < 1)
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model3C₁) := by
  have hunit := unitSquare_of_sol hp₀ hγ
  have hx_pos := fst_pos_of_init_pos hγ hx₀
  have hx_lt := fst_lt_one_of_init_lt hγ hx₁
  have hz_lt := snd_lt_one_of_init_lt hγ hz₁
  have hden : 0 < β - 3 * w := by linarith
  let zturn : ℝ := β / (β - 3 * w)
  let zstar : ℝ := β / (β + 3)
  have hβ3 : 0 < β + 3 := by linarith
  have hzturn_pos : 0 < zturn := div_pos hβ hden
  have hzturn_lt : zturn < zstar := div_lt_div_of_pos_left hβ hβ3 (by linarith)
  have hex_enter : ∃ t₀ ≥ 0, (γ t₀).2 < zturn := by
    by_contra hstay
    push Not at hstay
    let c_neg : ℝ := min (-(1 + w) * zturn) ((β + 3) / 3 * (zstar - zturn))
    have hc_neg : 0 < c_neg :=
      lt_min (mul_pos (by linarith) hzturn_pos) (mul_pos (by positivity) (sub_pos.mpr hzturn_lt))
    let K : ℝ := 1 + |w| + β / 3
    have hK : 0 < K := by positivity
    let δ₀ : ℝ := min (zturn / 2) (c_neg / (2 * K))
    have hδ₀ : 0 < δ₀ := lt_min (half_pos hzturn_pos) (by positivity)
    have hg_strip : ∀ x z : ℝ, 0 ≤ x → x ≤ 1 → zturn ≤ z → z ≤ zturn + δ₀ →
        g2Factor w β x z ≤ -(c_neg / 2) := fun x z hx0 hx1 hzlo hzhi ↦ by
      have hg_turn : g2Factor w β x zturn ≤ -c_neg := by
        rw [g2Factor_eq]
        have heq : zturn - β * (1 - zturn) / 3 = -((β + 3) / 3 * (zstar - zturn)) := by
          dsimp [zstar]; field_simp [hβ3.ne']; ring
        rw [heq]
        nlinarith [min_le_left (-(1 + w) * zturn) ((β + 3) / 3 * (zstar - zturn)),
          min_le_right (-(1 + w) * zturn) ((β + 3) / 3 * (zstar - zturn))]
      have hg_diff : g2Factor w β x z - g2Factor w β x zturn =
          (1 + w * (1 - x) + β * x / 3) * (z - zturn) := by
        dsimp [g2Factor]; ring
      have hslope : |1 + w * (1 - x) + β * x / 3| ≤ K := by
        have h1 : |w * (1 - x)| ≤ |w| := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - x)]
          exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
        have h2 : |β * x / 3| ≤ β / 3 := by
          rw [abs_of_nonneg (div_nonneg (mul_nonneg hβ.le hx0) (by norm_num))]
          nlinarith
        have htri1 := abs_add_le (1 + w * (1 - x)) (β * x / 3)
        have htri2 := abs_add_le (1 : ℝ) (w * (1 - x))
        rw [abs_one] at htri2
        dsimp [K]; linarith
      have hbound : (1 + w * (1 - x) + β * x / 3) * (z - zturn) ≤ c_neg / 2 := by
        have hprod : |1 + w * (1 - x) + β * x / 3| * |z - zturn| ≤ K * δ₀ :=
          mul_le_mul hslope (by rw [abs_of_nonneg (by linarith)]; linarith) (abs_nonneg _) hK.le
        have hKδ : K * δ₀ ≤ c_neg / 2 := by
          calc K * δ₀ ≤ K * (c_neg / (2 * K)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
            _ = c_neg / 2 := by field_simp [hK.ne']
        exact ((le_abs_self _).trans (by rw [abs_mul]; exact hprod)).trans hKδ
      linarith
    by_cases hreach : ∃ t₁ ≥ 0, (γ t₁).2 < zturn + δ₀
    · obtain ⟨t₁, ht₁, hz1_t⟩ := hreach
      have hstay_strip : ∀ t ≥ t₁, (γ t).2 < zturn + δ₀ :=
        barrier_lt_of_deriv_nonpos_near hδ₀ (snd_cont hγ.continuousOn)
          (fun s hs ↦ snd_deriv hγ hs) (fun s hs hlo hhi ↦ by
            obtain ⟨hx0, hx1, hz0, hz1_s⟩ := mem_unitSquare_iff.mp (hunit s hs)
            have hg := hg_strip (γ s).1 (γ s).2 hx0 hx1 (hstay s hs) hhi
            rw [model3Reg_snd_eq_g2Factor]
            exact mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (mul_nonneg (by positivity) hz0) (by linarith)) (by linarith))
          ht₁ hz1_t
      have hz_lim : Tendsto (fun s ↦ (γ (s + t₁)).2) atTop (𝓝 0) := by
        refine tendsto_zero_of_logistic_le (c := (3 / 4) * c_neg) (by positivity)
          (by simpa only [zero_add] using hz_lt t₁ ht₁)
          (fun s hs ↦ mem_Icc_snd (hunit _ (add_nonneg hs ht₁)))
          (continuousOn_shift ht₁ (snd_cont hγ.continuousOn))
          (fun s hs ↦ hasDerivWithinAt_shift ht₁ hs (fun u hu ↦ snd_deriv hγ hu)) fun s hs ↦ ?_
        obtain ⟨hx0, hx1, hz0, _⟩ :=
          mem_unitSquare_iff.mp (hunit (s + t₁) (add_nonneg hs ht₁))
        have hg := hg_strip (γ (s + t₁)).1 (γ (s + t₁)).2 hx0 hx1
          (hstay _ (add_nonneg hs ht₁)) (hstay_strip _ (by linarith)).le
        rw [model3Reg_snd_eq_g2Factor]
        have hprod : 0 ≤ (γ (s + t₁)).2 * (1 - (γ (s + t₁)).2) := mul_nonneg hz0 (by linarith)
        nlinarith
      obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hz_lim (zturn / 2) (half_pos hzturn_pos)
      have hdist := hT (max T 0) (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_lt] at hdist
      linarith [hstay (max T 0 + t₁) (add_nonneg (le_max_right _ _) ht₁)]
    · push Not at hreach
      have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) := by
        refine tendsto_zero_of_logistic_le (c := (β - 3 * w) * δ₀) (mul_pos hden hδ₀)
          (by rw [hγ.apply_zero]; exact hx₁) (fun t ht ↦ mem_Icc_fst (hunit t ht))
          (fst_cont hγ.continuousOn) (fun s hs ↦ fst_deriv hγ hs) fun s hs ↦ ?_
        obtain ⟨hx0, _, _, _⟩ := mem_unitSquare_iff.mp (hunit s hs)
        have heq : 3 * w * (γ s).2 + β * (1 - (γ s).2) =
            -((β - 3 * w) * ((γ s).2 - zturn)) := by
          dsimp [zturn]; field_simp [hden.ne']; ring
        rw [model3Reg_apply, heq]
        have hgap : δ₀ ≤ (γ s).2 - zturn := by linarith [hreach s hs]
        have h1 : (β - 3 * w) * δ₀ ≤ (β - 3 * w) * ((γ s).2 - zturn) :=
          mul_le_mul_of_nonneg_left hgap hden.le
        dsimp only; nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - (γ s).1)]
      let c : ℝ := -((3 / 2) * (1 + w) * zturn)
      have hc : 0 < c := by dsimp [c]; nlinarith
      let M : ℝ := -(3 / 2) * (1 + w) * zturn + (3 / 2)
      have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 0) := by
        refine tendsto_zero_of_logistic_affine_le (c := c) (err := fun t ↦ M * (γ t).1) hc
          (fun t ht ↦ (mem_unitSquare_iff.mp (hunit t ht)).2.2.1) hz_lt
          (snd_cont hγ.continuousOn) (fun s hs ↦ snd_deriv hγ hs) (fun s hs ↦ ?_) ?_
        · obtain ⟨hx0, hx1_s, hz0, hz1_s⟩ := mem_unitSquare_iff.mp (hunit s hs)
          rw [model3Reg_snd_eq_g2Factor]
          have h1 : (1 + w) * (1 - (γ s).1) * (γ s).2 ≤ (1 + w) * (1 - (γ s).1) * zturn := by
            have h1w : (1 + w) * (1 - (γ s).1) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
            nlinarith [hstay s hs]
          have h2 : (γ s).1 * ((γ s).2 - β * (1 - (γ s).2) / 3) ≤ (γ s).1 := by
            have hle : (γ s).2 - β * (1 - (γ s).2) / 3 ≤ 1 := by
              linarith [div_nonneg (mul_nonneg hβ.le (by linarith : 0 ≤ 1 - (γ s).2))
                (by norm_num : (0 : ℝ) ≤ 3)]
            nlinarith
          have hprod : 0 ≤ (γ s).2 * (1 - (γ s).2) := mul_nonneg hz0 (by linarith)
          have hlin : (3 / 2) * g2Factor w β (γ s).1 (γ s).2 ≤ -c + M * (γ s).1 := by
            rw [g2Factor_eq]
            have hsum_le : (1 + w) * (1 - (γ s).1) * (γ s).2 +
                (γ s).1 * ((γ s).2 - β * (1 - (γ s).2) / 3) ≤
                (1 + w) * (1 - (γ s).1) * zturn + (γ s).1 := by linarith
            have heq : (3 / 2) * ((1 + w) * (1 - (γ s).1) * zturn + (γ s).1) =
                -c + M * (γ s).1 := by
              dsimp [c, M]; ring
            linarith
          have hmul := mul_le_mul_of_nonneg_left hlin hprod
          linarith
        · simpa only [mul_zero] using (tendsto_const_nhds.mul hx_lim :
            Tendsto (fun t ↦ M * (γ t).1) atTop (𝓝 (M * 0)))
      obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hz_lim (zturn / 2) (half_pos hzturn_pos)
      have hdist := hT (max T 0) (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_lt] at hdist
      linarith [hstay (max T 0) (le_max_right _ _)]
  obtain ⟨t₀, ht₀, hzt₀⟩ := hex_enter
  have hlim_shift := model3_lt_neg_one_below_zturn_tendsto_C₁ hw hβ (hunit t₀ ht₀) (hx_pos t₀ ht₀)
    hzt₀ (isGlobalForwardODESol_shift hγ ht₀)
  exact (tendsto_add_shift_iff_m3 t₀).mp hlim_shift

end Papers.arxiv_2502_03256
