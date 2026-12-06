module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Balázs, Ábel Garab, "Discrete
   Lyapunov functional for cyclic systems of differential equations with time-variable or
   state-dependent delay", arXiv:2502.03648, https://arxiv.org/abs/2502.03648, DOI:
   https://doi.org/10.1016/j.jde.2025.113768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.ENat
public import Papers.arxiv_2502_03648.RegularityContinuityHelpers

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Continuity of $V$ on the Regularity Set $\mathcal{R}_a$ (Lemma 2.1(ii))

Proves that $(\varphi, a) \mapsto V(\varphi, a)$ is continuous along
$\mathcal{C}_{\mathbb{K}}^1$-convergent sequences at every regular element $\varphi \in
\mathcal{R}_a$ (Lemma 2.1(ii)).

## Main declarations

- `tendsto_lyapunovVAt_of_mem_regularSet`: continuity of $V(\varphi, a)$ at $\varphi \in
  \mathcal{R}_a$ with respect to the $\mathcal{C}_{\mathbb{K}}^1$ norm (Lemma 2.1(ii)).

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 2.2 ( (ii)): `tendsto_lyapunovVAt_of_mem_regularSet`.
-/

@[expose] public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

section ContinuityOnRegularSet

/-- Continuity of $V(\varphi, a)$ at $\varphi \in \mathcal{R}_a$ in the $\mathcal{C}_{\mathbb{K}}^1$
topology ( (ii)). -/
theorem tendsto_lyapunovVAt_of_mem_regularSet {δ r a : ℝ} (hδ : δ = 1 ∨ δ = -1) (hr : 0 < r)
    (ha : a ∈ Ico (-r) 0) {N : ℕ} {φ : PhaseSpace r N} (hφ : φ ∈ RegularSet δ r N a)
    {φn : ℕ → PhaseSpace r N} {an : ℕ → ℝ}
    (hc1_n : ∀ n, IsC1Segment r N (φn n))
    (han : ∀ n, an n ∈ Ico (-r) 0)
    (hc1_lim : Tendsto (fun n ↦ c1Norm r N (φn n - φ)) atTop (𝓝 0))
    (ha_lim : Tendsto an atTop (𝓝 a)) :
    lyapunovVAt δ r N φ a < ⊤ ∧
      Tendsto (fun n ↦ lyapunovVAt δ r N (φn n) (an n)) atTop (𝓝 (lyapunovVAt δ r N φ a)) := by
  classical
  have hfin_V : lyapunovVAt δ r N φ a < ⊤ := lyapunovVAt_lt_top_of_mem_regularSet hr ha hφ
  refine ⟨hfin_V, ?_⟩
  have hnorm_lim : Tendsto φn atTop (𝓝 φ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hc1_lim ε hε
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hle := norm_le_c1Norm hr N (φn n - φ)
    have hdist := hM n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg _).trans hle)] at hdist
    exact hle.trans_lt hdist
  have hliminf := lyapunovVAt_le_liminf hδ hr ha han hnorm_lim ha_lim
  have hev_le : ∀ᶠ n in atTop, lyapunovVAt δ r N (φn n) (an n) ≤ lyapunovVAt δ r N φ a := by
    have hφ_c1 : IsC1Segment r N φ := hφ.1.2.1
    have hφ_cont : ContinuousOn (extendByZero r N φ) (Icc (-r) 0) := hφ_c1.continuousOn
    obtain ⟨Zfin, ε₁, ε₂, hZ_mem, hε₁_pos, hε₂_pos, hε₁_quarter, ha_eps1,
      hZ_sep, hZa_sep, hZ0_sep, hZ_nat_sep, hZ_deriv, ha_no_zero, hKout_spec⟩ :=
      exists_regularSet_nbhd_scale hr ha hφ
    let Kout := truncKSet (max (-r) (a - ε₁)) N \ ⋃ z ∈ Zfin, Ioo (z - ε₁) (z + ε₁)
    have hKout_ne : ∀ s ∈ Kout, extendByZero r N φ s ≠ 0 := fun s hs ↦ (hKout_spec s hs).1
    have hKout_bound : ∀ s ∈ Kout, ε₂ ≤ |extendByZero r N φ s| := fun s hs ↦ (hKout_spec s hs).2
    let η := min (ε₁ / 2) (ε₂ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε₁_pos) (half_pos hε₂_pos)
    have hev_c1 := eventually_atTop.mpr (Metric.tendsto_atTop.mp hc1_lim η hη_pos)
    have hev_a := eventually_atTop.mpr (Metric.tendsto_atTop.mp ha_lim (ε₁ / 2) (half_pos hε₁_pos))
    filter_upwards [hev_c1, hev_a] with n hc1_dist han_dist
    have han_lt : |an n - a| < ε₁ / 2 := by
      rwa [Real.dist_eq] at han_dist
    have hc1_lt : c1Norm r N (φn n - φ) < η := by
      have hnonneg : 0 ≤ c1Norm r N (φn n - φ) := (norm_nonneg _).trans (norm_le_c1Norm hr N _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hc1_dist
      exact hc1_dist
    have hKout_same : ∀ s ∈ Kout, 0 < extendByZero r N (φn n) s * extendByZero r N φ s := by
      intro s hs
      have hdiff : |extendByZero r N (φn n) s - extendByZero r N φ s| ≤ ‖φn n - φ‖ := by
        rw [← extendByZero_sub]; exact abs_extendByZero_le_norm (φn n - φ) s
      have hnorm : ‖φn n - φ‖ < ε₂ / 2 :=
        (norm_le_c1Norm hr N _).trans_lt (hc1_lt.trans_le (min_le_right _ _))
      have hbound := hKout_bound s hs
      have hlt_abs : |extendByZero r N (φn n) s - extendByZero r N φ s| <
          |extendByZero r N φ s| := by linarith
      rw [abs_lt] at hlt_abs
      rcases lt_trichotomy (extendByZero r N φ s) 0 with hneg | h0 | hpos
      · rw [abs_of_neg hneg] at hlt_abs
        exact mul_pos_of_neg_of_neg (by linarith) hneg
      · exact absurd h0 (hKout_ne s hs)
      · rw [abs_of_pos hpos] at hlt_abs
        exact mul_pos (by linarith) hpos
    have hZ_mono : ∀ z ∈ Zfin, z ∈ Icc a 0 →
        ∀ u v : ℝ, u ∈ Icc (-r) 0 → v ∈ Icc (-r) 0 →
          |u - z| ≤ ε₁ → |v - z| ≤ ε₁ → u ≤ v →
          StrictMonoOn (extendByZero r N (φn n)) (Icc u v) ∨
            StrictAntiOn (extendByZero r N (φn n)) (Icc u v) := by
      intro z hz hzIcc u v hu hv huz hvz huv
      have hsub : Icc u v ⊆ Icc (-r) 0 := Icc_subset_Icc hu.1 hv.2
      obtain ⟨_, hder_z⟩ := hZ_deriv z hz hzIcc
      have hder_bound : ∀ s ∈ Icc u v,
          0 < segDeriv r N (φn n) s * segDeriv r N φ z ∧
          ε₁ / 2 < |segDeriv r N (φn n) s| := by
        intro s hs
        have hsz : |s - z| ≤ ε₁ := by
          rw [abs_le] at huz hvz ⊢
          constructor <;> linarith [hs.1, hs.2]
        obtain ⟨hpos_s, habs_s⟩ := hder_z s (hsub hs) (by linarith)
        have hdiff_der : |segDeriv r N (φn n) s - segDeriv r N φ s| < ε₁ / 2 := by
          have h1 := segDeriv_sub hr N (hc1_n n) hφ_c1 (hsub hs)
          rw [← h1]
          exact (abs_segDeriv_le_c1Norm hr N ((hc1_n n).sub hr N hφ_c1) (hsub hs)).trans_lt
            (hc1_lt.trans_le (min_le_left _ _))
        rw [abs_lt] at hdiff_der
        rcases lt_or_gt_of_ne (hφ.1.2.2 z hzIcc ((hZ_mem _).mp hz).2) with hneg | hpos
        · have hs_neg : segDeriv r N φ s < 0 := by
            by_contra hge; push Not at hge
            exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hge hneg.le) hpos_s
          rw [abs_of_neg hs_neg] at habs_s
          have hsn_neg : segDeriv r N (φn n) s < 0 := by linarith [hdiff_der.2]
          refine ⟨mul_pos_of_neg_of_neg hsn_neg hneg, ?_⟩
          rw [abs_of_neg hsn_neg]; linarith [hdiff_der.2]
        · have hs_pos : 0 < segDeriv r N φ s := by
            by_contra hle; push Not at hle
            exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hle hpos.le) hpos_s
          rw [abs_of_pos hs_pos] at habs_s
          have hsn_pos : 0 < segDeriv r N (φn n) s := by linarith [hdiff_der.1]
          refine ⟨mul_pos hsn_pos hpos, ?_⟩
          rw [abs_of_pos hsn_pos]; linarith [hdiff_der.1]
      rcases lt_or_gt_of_ne (hφ.1.2.2 z hzIcc ((hZ_mem _).mp hz).2) with hneg | hpos
      · right
        refine strictAntiOn_of_segDeriv_neg N (hc1_n n) hsub fun s hs ↦ ?_
        have h1 := (hder_bound s hs).1
        by_contra hge; push Not at hge
        exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hge hneg.le) h1
      · left
        refine strictMonoOn_of_segDeriv_pos N (hc1_n n) hsub fun s hs ↦ ?_
        have h1 := (hder_bound s hs).1
        by_contra hle; push Not at hle
        exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hle hpos.le) h1
    have hsc_fin : signChangesAt r N φ a < ⊤ := lyapunovV_lt_top_iff.mp hfin_V
    obtain ⟨sc₀, hsc₀⟩ := ENat.ne_top_iff_exists.mp hsc_fin.ne
    -- Choose left cut point u₀ ∈ Kout and right continuous cut point v₀ ∈ Kout:
    let u₀ : ℝ := if a ∈ Zfin then a + ε₁ else an n
    let v₀ : ℝ := if (0 : ℝ) ∈ Zfin then -ε₁ else 0
    have hu₀_Kout : u₀ ∈ Kout := by
      dsimp only [u₀]; split_ifs with haZ
      · refine ⟨Or.inl ⟨max_le (by linarith [ha.1]) (by linarith), by linarith⟩, ?_⟩
        simp only [mem_iUnion, mem_Ioo, not_exists, not_and]
        intro z hz h1 h2
        by_cases hza : z = a
        · rw [hza] at h1 h2; linarith
        · have hsep := hZa_sep z hz hza
          rw [lt_abs] at hsep; rcases hsep with hsep | hsep <;> linarith
      · refine ⟨Or.inl ⟨max_le (han n).1
            (by rw [abs_lt] at han_lt; linarith [han_lt.1]), (han n).2.le⟩, ?_⟩
        simp only [mem_iUnion, mem_Ioo, not_exists, not_and]
        intro z hz h1 h2
        by_cases hza : z = a
        · rw [hza] at hz; exact haZ hz
        · have hsep := hZa_sep z hz hza
          rw [abs_lt] at han_lt
          rw [lt_abs] at hsep
          rcases hsep with hsep | hsep <;> linarith [han_lt.1, han_lt.2, hε₁_pos]
    have hv₀_Kout : v₀ ∈ Kout := by
      dsimp only [v₀]; split_ifs with h0Z
      · refine ⟨Or.inl ⟨max_le (by linarith [ha.1, ha.2]) (by linarith [ha.2]), by linarith⟩, ?_⟩
        simp only [mem_iUnion, mem_Ioo, not_exists, not_and]
        intro z hz h1 h2
        by_cases hz0 : z = 0
        · rw [hz0] at h1 h2; linarith
        · have hsep := hZ0_sep z hz hz0
          rw [lt_abs] at hsep; rcases hsep with hsep | hsep <;> linarith
      · refine ⟨Or.inl ⟨max_le (by linarith [ha.1, ha.2]) (by linarith [ha.2]), le_rfl⟩, ?_⟩
        simp only [mem_iUnion, mem_Ioo, not_exists, not_and]
        intro z hz h1 h2
        by_cases hz0 : z = 0
        · rw [hz0] at hz; exact h0Z hz
        · have hsep := hZ0_sep z hz hz0
          rw [lt_abs] at hsep; rcases hsep with hsep | hsep <;> linarith
    have hu₀_out : ∀ z ∈ Zfin, u₀ ∉ Ioo (z - ε₁) (z + ε₁) := by
      have h2 := hu₀_Kout.2; simp only [mem_iUnion, mem_Ioo, not_exists, not_and] at h2
      exact fun z hz h ↦ h2 z hz h.1 h.2
    have hv₀_out : ∀ z ∈ Zfin, v₀ ∉ Ioo (z - ε₁) (z + ε₁) := by
      have h2 := hv₀_Kout.2; simp only [mem_iUnion, mem_Ioo, not_exists, not_and] at h2
      exact fun z hz h ↦ h2 z hz h.1 h.2
    have hu₀_le_v₀ : u₀ ≤ v₀ := by
      dsimp only [u₀, v₀]; rw [abs_lt] at han_lt; split_ifs <;> linarith [han_lt.2]
    have hu₀_low : max (-r) (a - ε₁) ≤ u₀ := by
      dsimp only [u₀]; rw [abs_lt] at han_lt; split_ifs
      · exact max_le (by linarith [ha.1]) (by linarith)
      · exact max_le (han n).1 (by linarith [han_lt.1])
    have hv₀_hi : v₀ ≤ 0 := by
      dsimp only [v₀]; split_ifs <;> linarith
    have hIcc_le : signChanges (extendByZero r N (φn n)) (Icc u₀ v₀) ≤
        signChanges (extendByZero r N φ) (Icc u₀ v₀) :=
      signChanges_Icc_le_of_regularSet_nbhd hε₁_pos hφ_c1 hZ_mem hZ_sep
        hZ_deriv hKout_same hZ_mono Zfin.card u₀ v₀ (Finset.card_filter_le _ _)
        hu₀_low hv₀_hi hu₀_le_v₀ hu₀_out hv₀_out
    -- Lower endpoint adjustment: sc(φn n, [an n, v₀]) ≤ sc(φ, [u₀', v₀]) + ...
    let u₀' : ℝ := if a ∈ Zfin then a + ε₁ else a
    have hlow_adj : signChanges (extendByZero r N (φn n)) (Icc (an n) v₀) ≤
        signChanges (extendByZero r N φ) (Icc u₀' v₀) +
          (if a ∈ Zfin then (1 : ℕ∞) else 0) := by
      by_cases haZ : a ∈ Zfin
      · rw [ite_eq_left haZ]
        have hu₀_eq : u₀ = a + ε₁ := ite_eq_left haZ
        have hu₀'_eq : u₀' = a + ε₁ := ite_eq_left haZ
        have hu₀_ne_ψ : extendByZero r N (φn n) (a + ε₁) ≠ 0 := by
          have := hKout_same u₀ hu₀_Kout; rw [hu₀_eq] at this
          intro h; simp [h] at this
        have hsp := signChanges_eq_add_of_ne_zero (φ := extendByZero r N (φn n))
          (A := Icc (an n) v₀) (a := a + ε₁)
          ⟨by rw [abs_lt] at han_lt; linarith [han_lt.2], hu₀_eq ▸ hu₀_le_v₀⟩ hu₀_ne_ψ
        have hL : Icc (an n) v₀ ∩ Iic (a + ε₁) = Icc (an n) (a + ε₁) := by
          ext s; simp only [mem_inter_iff, mem_Icc, mem_Iic]
          exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by linarith [h.2, hu₀_eq ▸ hu₀_le_v₀]⟩, h.2⟩⟩
        have hR : Icc (an n) v₀ ∩ Ici (a + ε₁) = Icc (a + ε₁) v₀ := by
          ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]
          exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by
            rw [abs_lt] at han_lt; linarith [han_lt.2, h.1], h.2⟩, h.1⟩⟩
        rw [hL, hR] at hsp
        rw [hu₀_eq] at hIcc_le
        rw [hu₀'_eq]
        have hbot_le : signChanges (extendByZero r N (φn n)) (Icc (an n) (a + ε₁)) ≤ 1 := by
          refine signChanges_le_one_of_strictMonoOn_or_strictAntiOn
            (hZ_mono a haZ ⟨le_rfl, ha.2.le⟩ (an n) (a + ε₁)
              ⟨(han n).1, (han n).2.le⟩ ⟨by linarith [ha.1], by linarith⟩ ?_ ?_ ?_)
          · rw [abs_le] at *; constructor <;>
              linarith [(abs_lt.mp han_lt).1, (abs_lt.mp han_lt).2]
          · simp only [add_sub_cancel_left, abs_of_pos hε₁_pos, le_rfl]
          · rw [abs_lt] at han_lt; linarith [han_lt.2]
        rw [hsp, add_comm]
        exact add_le_add hIcc_le hbot_le
      · rw [ite_eq_right haZ]
        have hu₀_eq : u₀ = an n := ite_eq_right haZ
        have hu₀'_eq : u₀' = a := ite_eq_right haZ
        rw [hu₀_eq] at hIcc_le
        rw [hu₀'_eq, add_zero]
        have ha_Kout : a ∈ Kout := by
          refine ⟨Or.inl ⟨max_le ha.1 (by linarith), ha.2.le⟩, ?_⟩
          simp only [mem_iUnion, mem_Ioo, not_exists, not_and]
          intro z hz h1 h2
          by_cases hza : z = a
          · rw [hza] at hz; exact haZ hz
          · have hsep := hZa_sep z hz hza
            rw [lt_abs] at hsep; rcases hsep with hsep | hsep <;> linarith
        have ha_ne_φ : extendByZero r N φ a ≠ 0 := hKout_ne a ha_Kout
        rcases le_total (an n) a with hle_a | hge_a
        · have hsp := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ)
            (A := Icc (an n) v₀) (a := a) ⟨hle_a, by dsimp [v₀]; split_ifs <;> linarith⟩ ha_ne_φ
          have hL : Icc (an n) v₀ ∩ Iic a = Icc (an n) a := by
            ext s; simp only [mem_inter_iff, mem_Icc, mem_Iic]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
              fun h ↦ ⟨⟨h.1, by dsimp [v₀]; split_ifs <;> linarith [h.2]⟩, h.2⟩⟩
          have hR : Icc (an n) v₀ ∩ Ici a = Icc a v₀ := by
            ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]
            exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hle_a.trans h.1, h.2⟩, h.1⟩⟩
          rw [hL, hR] at hsp
          have h0_left : signChanges (extendByZero r N φ) (Icc (an n) a) = 0 := by
            rw [signChanges_eq_zero_iff]
            intro x hx y hy hxy
            have hx_low : max (-r) (a - 2 * ε₁) ≤ x := by
              rw [abs_lt] at han_lt
              exact max_le ((han n).1.trans hx.1) (by linarith [hx.1])
            have hy_low : max (-r) (a - 2 * ε₁) ≤ y := by
              rw [abs_lt] at han_lt
              exact max_le ((han n).1.trans hy.1) (by linarith [hy.1])
            have hxa_sub : Icc x a ⊆ Icc (-r) 0 := Icc_subset_Icc ((han n).1.trans hx.1) ha.2.le
            have hya_sub : Icc y a ⊆ Icc (-r) 0 := Icc_subset_Icc ((han n).1.trans hy.1) ha.2.le
            have hx_ne : extendByZero r N φ x ≠ 0 := ha_no_zero ha_ne_φ x ⟨hx_low, hx.2⟩
            have hy_ne : extendByZero r N φ y ≠ 0 := ha_no_zero ha_ne_φ y ⟨hy_low, hy.2⟩
            have hsame_xa : 0 < extendByZero r N φ x * extendByZero r N φ a := by
              by_contra hle0; push Not at hle0
              have hlt0 : extendByZero r N φ x * extendByZero r N φ a < 0 :=
                lt_of_le_of_ne hle0 (mul_ne_zero hx_ne ha_ne_φ)
              rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
              · have ha_pos : 0 < extendByZero r N φ a := by
                  by_contra h2; push Not at h2
                  exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hx_neg.le h2) hlt0
                obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc hx.2
                  (hφ_cont.mono hxa_sub) ⟨hx_neg.le, ha_pos.le⟩
                exact ha_no_zero ha_ne_φ z₀ ⟨hx_low.trans hz₀.1, hz₀.2⟩ hz₀_eq
              · have ha_neg : extendByZero r N φ a < 0 := by
                  by_contra h2; push Not at h2
                  exact not_lt_of_ge (mul_nonneg hx_pos.le h2) hlt0
                obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc' hx.2
                  (hφ_cont.mono hxa_sub) ⟨ha_neg.le, hx_pos.le⟩
                exact ha_no_zero ha_ne_φ z₀ ⟨hx_low.trans hz₀.1, hz₀.2⟩ hz₀_eq
            have hsame_ya : 0 < extendByZero r N φ y * extendByZero r N φ a := by
              by_contra hle0; push Not at hle0
              have hlt0 : extendByZero r N φ y * extendByZero r N φ a < 0 :=
                lt_of_le_of_ne hle0 (mul_ne_zero hy_ne ha_ne_φ)
              rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
              · have ha_pos : 0 < extendByZero r N φ a := by
                  by_contra h2; push Not at h2
                  exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hy_neg.le h2) hlt0
                obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc hy.2
                  (hφ_cont.mono hya_sub) ⟨hy_neg.le, ha_pos.le⟩
                exact ha_no_zero ha_ne_φ z₀ ⟨hy_low.trans hz₀.1, hz₀.2⟩ hz₀_eq
              · have ha_neg : extendByZero r N φ a < 0 := by
                  by_contra h2; push Not at h2
                  exact not_lt_of_ge (mul_nonneg hy_pos.le h2) hlt0
                obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc' hy.2
                  (hφ_cont.mono hya_sub) ⟨ha_neg.le, hy_pos.le⟩
                exact ha_no_zero ha_ne_φ z₀ ⟨hy_low.trans hz₀.1, hz₀.2⟩ hz₀_eq
            have hp := mul_pos hsame_xa hsame_ya
            have hsq : 0 < extendByZero r N φ a ^ 2 := sq_pos_of_ne_zero ha_ne_φ
            have hid : (extendByZero r N φ x * extendByZero r N φ a) *
                (extendByZero r N φ y * extendByZero r N φ a) =
                extendByZero r N φ a ^ 2 * (extendByZero r N φ x * extendByZero r N φ y) := by
              ring
            rw [hid] at hp
            by_contra hlt_xy; push Not at hlt_xy
            exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hsq.le hlt_xy.le) hp
          rw [hsp, h0_left, zero_add] at hIcc_le
          exact hIcc_le
        · have hsp := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ)
            (A := Icc a v₀) (a := an n) ⟨hge_a, hu₀_eq ▸ hu₀_le_v₀⟩
            (by have := hKout_ne u₀ hu₀_Kout; rwa [hu₀_eq] at this)
          have hL : Icc a v₀ ∩ Iic (an n) = Icc a (an n) := by
            ext s; simp only [mem_inter_iff, mem_Icc, mem_Iic]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (hu₀_eq ▸ hu₀_le_v₀)⟩, h.2⟩⟩
          have hR : Icc a v₀ ∩ Ici (an n) = Icc (an n) v₀ := by
            ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]
            exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hge_a.trans h.1, h.2⟩, h.1⟩⟩
          rw [hL, hR] at hsp
          rw [hsp]
          exact hIcc_le.trans le_add_self
    -- Distinguish N = 0 vs 1 ≤ N to include discrete nodes {1, ..., N} and upper boundary:
    rcases Nat.eq_zero_or_pos N with rfl | hN1
    · -- Case N = 0: truncKSet b 0 = Icc b 0
      have htr_n : truncKSet (an n) 0 = Icc (an n) 0 := by simp [truncKSet_def]
      have htr_a : truncKSet a 0 = Icc a 0 := by simp [truncKSet_def]
      by_cases h0Z : (0 : ℝ) ∈ Zfin
      · -- 0 ∈ Zfin: φ ∈ SEnd gives a ∉ Zfin and δ * segDeriv φ 0 * φ(a) > 0
        have h0_eq : extendByZero r 0 φ 0 = 0 := ((hZ_mem 0).mp h0Z).2
        have hS0 := hφ.1.1.1.2.2 h0_eq
        simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte] at hS0
        have ha_not_Z : a ∉ Zfin := fun haZ ↦ by
          have ha0 : extendByZero r 0 φ a = 0 := ((hZ_mem a).mp haZ).2
          simp [ha0] at hS0
        rw [ite_eq_right ha_not_Z, add_zero] at hlow_adj
        have hv₀_eq : v₀ = -ε₁ := ite_eq_left h0Z
        have hu₀'_eq : u₀' = a := ite_eq_right ha_not_Z
        rw [hv₀_eq, hu₀'_eq] at hlow_adj
        have hme_ne_ψ : extendByZero r 0 (φn n) (-ε₁) ≠ 0 := by
          have := hKout_same v₀ hv₀_Kout; rw [hv₀_eq] at this
          intro h; simp [h] at this
        have hsp_n := signChanges_eq_add_of_ne_zero (φ := extendByZero r 0 (φn n))
          (A := Icc (an n) 0) (a := -ε₁)
          ⟨by rw [abs_lt] at han_lt; linarith [han_lt.2], by linarith⟩ hme_ne_ψ
        have hL : Icc (an n) 0 ∩ Iic (-ε₁) = Icc (an n) (-ε₁) := by
          ext s; simp only [mem_inter_iff, mem_Icc, mem_Iic]
          exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩
        have hR : Icc (an n) 0 ∩ Ici (-ε₁) = Icc (-ε₁) 0 := by
          ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]
          exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by
            rw [abs_lt] at han_lt; linarith [han_lt.2, h.1], h.2⟩, h.1⟩⟩
        rw [hL, hR] at hsp_n
        have htop_le : signChanges (extendByZero r 0 (φn n)) (Icc (-ε₁) 0) ≤ 1 :=
          signChanges_le_one_of_strictMonoOn_or_strictAntiOn
            (hZ_mono 0 h0Z ⟨ha.2.le, le_rfl⟩ (-ε₁) 0
              ⟨by linarith [ha.1], by linarith⟩ ⟨by linarith [ha.1], le_rfl⟩
              (by simp only [sub_zero, abs_of_neg (neg_lt_zero.mpr hε₁_pos), neg_neg, le_rfl])
              (by simp [hε₁_pos.le]) (by linarith))
        have hsc_shift : signChanges (extendByZero r 0 φ) (Icc a (-ε₁)) = (sc₀ : ℕ∞) := by
          rw [signChanges_truncKSet_shift_right ha hε₁_pos (by linarith) hφ_c1 h0_eq
            (fun s hs hs0 ↦ by
              have hsZ : s ∈ Zfin := (hZ_mem s).mpr
                ⟨Or.inl ⟨by linarith [hs.1], hs.2.le⟩, hs0⟩
              have hsep := hZ0_sep s hsZ (ne_of_lt hs.2)
              rw [abs_of_neg hs.2] at hsep; linarith [hs.1]), hsc₀]
        have hsc_n_le : signChangesAt r 0 (φn n) (an n) ≤ ((sc₀ + 1 : ℕ) : ℕ∞) := by
          rw [signChangesAt_def, htr_n, hsp_n]
          have h1 := hlow_adj.trans hsc_shift.le
          calc signChanges (extendByZero r 0 (φn n)) (Icc (an n) (-ε₁)) +
                signChanges (extendByZero r 0 (φn n)) (Icc (-ε₁) 0)
            _ ≤ (sc₀ : ℕ∞) + 1 := add_le_add h1 htop_le
            _ = ((sc₀ + 1 : ℕ) : ℕ∞) := by simp
        have hme_Icc : -ε₁ ∈ Icc (-r) 0 := ⟨by linarith [ha.1], by linarith⟩
        obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (extendByZero r 0 φ)
          (segDeriv r 0 φ) (by linarith : -ε₁ < 0)
          (hφ_cont.mono (Icc_subset_Icc hme_Icc.1 le_rfl))
          (fun s hs ↦ ((hasDerivWithinAt_extendByZero 0 hφ_c1
            (Icc_subset_Icc hme_Icc.1 le_rfl (Ioo_subset_Icc_self hs))).mono
            (Icc_subset_Icc hme_Icc.1 le_rfl)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
        rw [h0_eq, zero_sub, zero_sub, div_neg_eq_neg_div] at hξ_eq
        have hξ_same : 0 < segDeriv r 0 φ ξ * segDeriv r 0 φ 0 :=
          ((hZ_deriv 0 h0Z ⟨ha.2.le, le_rfl⟩).2 ξ
            (Icc_subset_Icc hme_Icc.1 le_rfl (Ioo_subset_Icc_self hξ_Ioo))
            (by rw [sub_zero, abs_of_neg hξ_Ioo.2]; linarith [hξ_Ioo.1])).1
        have hme_eq : extendByZero r 0 φ (-ε₁) = -ε₁ * segDeriv r 0 φ ξ := by
          have := congrArg (· * ε₁) hξ_eq; field_simp at this ⊢; linarith
        have hsign_me : δ * extendByZero r 0 φ a * extendByZero r 0 φ (-ε₁) < 0 := by
          rw [hme_eq]
          have hp := mul_pos hS0 (mul_pos hε₁_pos hξ_same)
          have hsq : 0 < segDeriv r 0 φ 0 ^ 2 :=
            sq_pos_of_ne_zero (hφ.1.2.2 0 ⟨ha.2.le, le_rfl⟩ h0_eq)
          have hid : (δ * segDeriv r 0 φ 0 * extendByZero r 0 φ a) *
              (ε₁ * (segDeriv r 0 φ ξ * segDeriv r 0 φ 0)) =
              -(segDeriv r 0 φ 0 ^ 2 *
                (δ * extendByZero r 0 φ a * (-ε₁ * segDeriv r 0 φ ξ))) := by ring
          rw [hid] at hp
          by_contra hge; push Not at hge
          exact not_lt_of_ge (mul_nonneg hsq.le hge) (by linarith)
        have hsucc := lyapunovV_succ_eq_of_boundary_sign hδ
          (⟨le_rfl, by linarith⟩ : a ∈ Icc a (-ε₁))
          (⟨by linarith, le_rfl⟩ : -ε₁ ∈ Icc a (-ε₁))
          (fun _ hx ↦ hx) hsign_me hsc_shift
        have hV_eq : lyapunovV δ (extendByZero r 0 φ) (Icc a (-ε₁)) =
            lyapunovVAt δ r 0 φ a := by
          rw [lyapunovVAt_def, lyapunovV_def, lyapunovV_def, ← signChangesAt_def, hsc_shift, hsc₀]
        have hV_n_le : lyapunovVAt δ r 0 (φn n) (an n) ≤
            if δ = 1 then vPlus ((sc₀ + 1 : ℕ) : ℕ∞) else vMinus ((sc₀ + 1 : ℕ) : ℕ∞) := by
          rw [lyapunovVAt_def, lyapunovV_def, ← signChangesAt_def]
          split_ifs
          · exact vPlus_mono hsc_n_le
          · exact vMinus_mono hsc_n_le
        refine hV_n_le.trans ?_
        rw [← hV_eq]
        exact hsucc.le
      · -- 0 ∉ Zfin: v₀ = 0, so truncKSet b 0 = Icc b v₀
        have hv₀_eq : v₀ = 0 := ite_eq_right h0Z
        rw [hv₀_eq] at hlow_adj
        by_cases haZ : a ∈ Zfin
        · rw [ite_eq_left haZ] at hlow_adj
          have hu₀'_eq : u₀' = a + ε₁ := ite_eq_left haZ
          rw [hu₀'_eq] at hlow_adj
          have ha0 : extendByZero r 0 φ a = 0 := ((hZ_mem a).mp haZ).2
          have hSEnd := hφ.1.1.1.1.2 ha0
          have hsc_shift : signChanges (extendByZero r 0 φ) (Icc (a + ε₁) 0) = (sc₀ : ℕ∞) := by
            have htr_ap : truncKSet (a + ε₁) 0 = Icc (a + ε₁) 0 := by simp [truncKSet_def]
            rw [← htr_ap, signChanges_truncKSet_shift_left ha hε₁_pos (by linarith) hφ_c1 ha0
              (fun s hs hs0 ↦ by
                have hsZ : s ∈ Zfin := (hZ_mem s).mpr
                  ⟨Or.inl ⟨hs.1.le, hs.2.trans (by linarith)⟩, hs0⟩
                have hsep := hZ_sep s hsZ a haZ (ne_of_gt hs.1)
                rw [abs_of_pos (sub_pos.mpr hs.1)] at hsep; linarith [hs.2]), hsc₀]
          have hsc_n_le : signChangesAt r 0 (φn n) (an n) ≤ ((sc₀ + 1 : ℕ) : ℕ∞) := by
            rw [signChangesAt_def, htr_n]
            calc signChanges (extendByZero r 0 (φn n)) (Icc (an n) 0)
              _ ≤ signChanges (extendByZero r 0 φ) (Icc (a + ε₁) 0) + 1 := hlow_adj
              _ = ((sc₀ + 1 : ℕ) : ℕ∞) := by rw [hsc_shift]; simp
          have hap_Icc : a + ε₁ ∈ Icc (-r) 0 := ⟨by linarith [ha.1], by linarith⟩
          obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (extendByZero r 0 φ)
            (segDeriv r 0 φ) (by linarith : a < a + ε₁)
            (hφ_cont.mono (Icc_subset_Icc ha.1 hap_Icc.2))
            (fun s hs ↦ ((hasDerivWithinAt_extendByZero 0 hφ_c1
              (Icc_subset_Icc ha.1 hap_Icc.2 (Ioo_subset_Icc_self hs))).mono
              (Icc_subset_Icc ha.1 hap_Icc.2)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
          rw [ha0, sub_zero, add_sub_cancel_left] at hξ_eq
          have hξ_same : 0 < segDeriv r 0 φ ξ * segDeriv r 0 φ a :=
            ((hZ_deriv a haZ ⟨le_rfl, ha.2.le⟩).2 ξ
              (Icc_subset_Icc ha.1 hap_Icc.2 (Ioo_subset_Icc_self hξ_Ioo))
              (by rw [abs_of_pos (sub_pos.mpr hξ_Ioo.1)]; linarith [hξ_Ioo.2])).1
          have hap_eq : extendByZero r 0 φ (a + ε₁) = ε₁ * segDeriv r 0 φ ξ := by
            have := congrArg (· * ε₁) hξ_eq; field_simp at this ⊢; linarith
          have hsign_ap : δ * extendByZero r 0 φ (a + ε₁) * extendByZero r 0 φ 0 < 0 := by
            rw [hap_eq]
            have hp := mul_neg_of_neg_of_pos (by simpa using hSEnd) (mul_pos hε₁_pos hξ_same)
            have hsq : 0 < segDeriv r 0 φ a ^ 2 :=
              sq_pos_of_ne_zero (hφ.1.2.2 a ⟨le_rfl, ha.2.le⟩ ha0)
            have hid : (δ * extendByZero r 0 φ 0 * segDeriv r 0 φ a) *
                (ε₁ * (segDeriv r 0 φ ξ * segDeriv r 0 φ a)) =
                segDeriv r 0 φ a ^ 2 *
                (δ * (ε₁ * segDeriv r 0 φ ξ) * extendByZero r 0 φ 0) := by ring
            rw [hid] at hp
            by_contra hge; push Not at hge
            exact not_lt_of_ge (mul_nonneg hsq.le hge) hp
          have hsucc := lyapunovV_succ_eq_of_boundary_sign hδ
            (⟨le_rfl, by linarith⟩ : a + ε₁ ∈ Icc (a + ε₁) 0)
            (⟨by linarith, le_rfl⟩ : (0 : ℝ) ∈ Icc (a + ε₁) 0)
            (fun _ hx ↦ hx) hsign_ap hsc_shift
          have hV_eq : lyapunovV δ (extendByZero r 0 φ) (Icc (a + ε₁) 0) =
              lyapunovVAt δ r 0 φ a := by
            rw [lyapunovVAt_def, lyapunovV_def, lyapunovV_def, ← signChangesAt_def, hsc_shift, hsc₀]
          have hV_n_le : lyapunovVAt δ r 0 (φn n) (an n) ≤
              if δ = 1 then vPlus ((sc₀ + 1 : ℕ) : ℕ∞) else vMinus ((sc₀ + 1 : ℕ) : ℕ∞) := by
            rw [lyapunovVAt_def, lyapunovV_def, ← signChangesAt_def]
            split_ifs
            · exact vPlus_mono hsc_n_le
            · exact vMinus_mono hsc_n_le
          refine hV_n_le.trans ?_
          rw [← hV_eq]
          exact hsucc.le
        · rw [ite_eq_right haZ, add_zero] at hlow_adj
          have hu₀'_eq : u₀' = a := ite_eq_right haZ
          rw [hu₀'_eq] at hlow_adj
          apply lyapunovV_mono_of_signChanges_le
          rw [htr_n, htr_a]
          exact hlow_adj
    · -- Case 1 ≤ N:
      -- Any node k ∈ {1, ..., N} not in Zfin belongs to Kout:
      have hnat_Kout : ∀ k : ℕ, k ∈ Icc 1 N → (k : ℝ) ∉ Zfin → (k : ℝ) ∈ Kout := by
        intro k hk hkZ
        refine ⟨Or.inr ⟨k, hk, rfl⟩, ?_⟩
        simp only [mem_iUnion, mem_Ioo, not_exists, not_and]
        intro z hz h1 h2
        by_cases hzk : z = (k : ℝ)
        · subst hzk; exact hkZ hz
        · have hsep := hZ_nat_sep z hz k hk (Ne.symm hzk)
          rw [lt_abs] at hsep; rcases hsep with hsep | hsep <;> linarith
      -- Helper for discrete prefix {1, ..., M} when M ≤ N and M ∉ Zfin:
      have hdisc_le : ∀ M : ℕ, M ≤ N → (M : ℝ) ∉ Zfin →
          signChanges (extendByZero r N (φn n))
            (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 M) ≤
          signChanges (extendByZero r N φ)
            (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 M) := by
        intro M
        induction M using Nat.strong_induction_on with
        | ind M ih =>
          intro hMN hMZ
          rcases M with _ | _ | m
          · -- M = 0: (0 : ℝ) ∉ Zfin, so v₀ = 0 and domain is {0}
            have hv₀_eq : v₀ = 0 := by dsimp only [v₀]; exact ite_eq_right (by simpa using hMZ)
            have himg0 : ((fun k : ℕ ↦ (k : ℝ)) '' Icc 1 0) = ∅ := by simp
            rw [himg0, union_empty, hv₀_eq, Icc_self (0 : ℝ)]
            exact (signChanges_congr_mul_pos fun s hs ↦ by
              rw [mem_singleton_iff] at hs; subst hs; exact hv₀_eq ▸ hKout_same v₀ hv₀_Kout).le
          · -- M = 1: (1 : ℝ) ∉ Zfin, so 1 ∈ Kout
            have h1_Kout : (1 : ℝ) ∈ Kout := by
              simpa using hnat_Kout 1 ⟨le_rfl, hMN⟩ (by simpa using hMZ)
            by_cases h0Z : (0 : ℝ) ∈ Zfin
            · -- 0 ∈ Zfin and 1 ∉ Zfin: v₀ = -ε₁
              have hv₀_eq : v₀ = -ε₁ := ite_eq_left h0Z
              rw [hv₀_eq]
              have h0_eq : extendByZero r N φ 0 = 0 := ((hZ_mem 0).mp h0Z).2
              have hS0 := hφ.1.1.1.2.2 h0_eq
              simp only [Nat.succ_le_of_lt hN1, ↓reduceIte, one_mul] at hS0
              have hme_Icc : -ε₁ ∈ Icc (-r) 0 := ⟨by linarith [ha.1], by linarith⟩
              obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (extendByZero r N φ)
                (segDeriv r N φ) (by linarith : -ε₁ < 0)
                (hφ_cont.mono (Icc_subset_Icc hme_Icc.1 le_rfl))
                (fun s hs ↦ ((hasDerivWithinAt_extendByZero N hφ_c1
                  (Icc_subset_Icc hme_Icc.1 le_rfl (Ioo_subset_Icc_self hs))).mono
                  (Icc_subset_Icc hme_Icc.1 le_rfl)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
              rw [h0_eq, zero_sub, zero_sub, div_neg_eq_neg_div] at hξ_eq
              have hξ_same : 0 < segDeriv r N φ ξ * segDeriv r N φ 0 :=
                ((hZ_deriv 0 h0Z ⟨ha.2.le, le_rfl⟩).2 ξ
                  (Icc_subset_Icc hme_Icc.1 le_rfl (Ioo_subset_Icc_self hξ_Ioo))
                  (by rw [sub_zero, abs_of_neg hξ_Ioo.2]; linarith [hξ_Ioo.1])).1
              have hme_eq : extendByZero r N φ (-ε₁) = -ε₁ * segDeriv r N φ ξ := by
                have := congrArg (· * ε₁) hξ_eq; field_simp at this ⊢; linarith
              have hopp_me1 : extendByZero r N φ (-ε₁) * extendByZero r N φ 1 < 0 := by
                rw [hme_eq]
                have hp := mul_pos hS0 (mul_pos hε₁_pos hξ_same)
                have hsq : 0 < segDeriv r N φ 0 ^ 2 :=
                  sq_pos_of_ne_zero (hφ.1.2.2 0 ⟨ha.2.le, le_rfl⟩ h0_eq)
                have hid : (segDeriv r N φ 0 * extendByZero r N φ 1) *
                    (ε₁ * (segDeriv r N φ ξ * segDeriv r N φ 0)) =
                    -(segDeriv r N φ 0 ^ 2 *
                      ((-ε₁ * segDeriv r N φ ξ) * extendByZero r N φ 1)) := by ring
                rw [hid] at hp
                by_contra hge; push Not at hge
                exact not_lt_of_ge (mul_nonneg hsq.le hge) (by linarith)
              have hopp_me1_ψ : extendByZero r N (φn n) (-ε₁) * extendByZero r N (φn n) 1 < 0 := by
                have hme_same : 0 < extendByZero r N (φn n) (-ε₁) * extendByZero r N φ (-ε₁) := by
                  have := hKout_same v₀ hv₀_Kout; rwa [hv₀_eq] at this
                have h1_same : 0 < extendByZero r N (φn n) 1 * extendByZero r N φ 1 :=
                  hKout_same 1 h1_Kout
                have hne_me : extendByZero r N φ (-ε₁) ≠ 0 := by
                  have := hKout_ne v₀ hv₀_Kout; rwa [hv₀_eq] at this
                have hne_1 : extendByZero r N φ 1 ≠ 0 := hKout_ne 1 h1_Kout
                have hsq : 0 < extendByZero r N φ (-ε₁) ^ 2 * extendByZero r N φ 1 ^ 2 :=
                  mul_pos (sq_pos_of_ne_zero hne_me) (sq_pos_of_ne_zero hne_1)
                have hp' := mul_pos hme_same h1_same
                have hid : (extendByZero r N (φn n) (-ε₁) * extendByZero r N φ (-ε₁)) *
                    (extendByZero r N (φn n) 1 * extendByZero r N φ 1) =
                    (extendByZero r N φ (-ε₁) ^ 2 * extendByZero r N φ 1 ^ 2) *
                    (extendByZero r N (φn n) (-ε₁) * extendByZero r N (φn n) 1) /
                    (extendByZero r N φ (-ε₁) * extendByZero r N φ 1) := by
                  field_simp
                rw [hid] at hp'
                by_contra hge; push Not at hge
                have hnum : (extendByZero r N φ (-ε₁) ^ 2 * extendByZero r N φ 1 ^ 2) *
                    (extendByZero r N (φn n) (-ε₁) * extendByZero r N (φn n) 1) ≥ 0 :=
                  mul_nonneg hsq.le hge
                exact not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hnum hopp_me1.le) hp'
              have hsc_ψ : signChanges (extendByZero r N (φn n))
                  (Icc (-ε₁) 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 1) ≤ 1 := by
                refine signChanges_le_one_of_mono_Icc_and_one
                  (hZ_mono 0 h0Z ⟨ha.2.le, le_rfl⟩ (-ε₁) 0
                    ⟨by linarith [ha.1], by linarith⟩ ⟨by linarith [ha.1], le_rfl⟩
                    (by simp only [sub_zero, abs_of_neg (neg_lt_zero.mpr hε₁_pos), neg_neg, le_rfl])
                    (by simp [hε₁_pos.le]) (by linarith))
                  hopp_me1_ψ (fun x hx ↦ ?_)
                rcases hx with hIcc | ⟨k, hk, rfl⟩
                · exact Or.inl hIcc
                · right; have hk1 : k = 1 := le_antisymm hk.2 hk.1; simp [hk1]
              have hsc_φ : (1 : ℕ∞) ≤ signChanges (extendByZero r N φ)
                  (Icc (-ε₁) 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 1) := by
                let θ : Fin 2 → ℝ := ![1, -ε₁]
                refine natCast_le_signChanges_of_isAltSeq (θ := θ)
                  ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
                · fin_cases i <;> dsimp [θ]
                  · exact Or.inr ⟨1, ⟨le_rfl, le_rfl⟩, by simp⟩
                  · exact Or.inl ⟨le_rfl, by linarith⟩
                · fin_cases i; dsimp [θ]; linarith
                · fin_cases i; dsimp [θ]; exact hopp_me1
              exact hsc_ψ.trans hsc_φ
            · -- 0 ∉ Zfin and 1 ∉ Zfin: domain is {0, 1} ⊆ Kout
              have hv₀_eq : v₀ = 0 := ite_eq_right h0Z
              rw [hv₀_eq]
              refine (signChanges_congr_mul_pos fun s hs ↦ ?_).le
              rcases hs with hs0 | ⟨k, hk, rfl⟩
              · rw [Icc_self (0 : ℝ), mem_singleton_iff] at hs0; subst hs0
                exact hv₀_eq ▸ hKout_same v₀ hv₀_Kout
              · have hk1 : k = 1 := le_antisymm hk.2 hk.1; subst hk1
                simpa using hKout_same 1 h1_Kout
          · -- M = m + 2 ≥ 2:
            have hm2_eq : m + 1 + 1 = m + 2 := rfl
            rw [hm2_eq] at hMN hMZ ⊢
            have hm2_Kout : ((m + 2 : ℕ) : ℝ) ∈ Kout :=
              hnat_Kout (m + 2) ⟨by omega, hMN⟩ hMZ
            by_cases hm1Z : ((m + 1 : ℕ) : ℝ) ∈ Zfin
            · -- m + 1 ∈ Zfin: SMid gives φ(m) * φ(m + 2) < 0, so m ∉ Zfin
              have hm1_eq : extendByZero r N φ ((m + 1 : ℕ) : ℝ) = 0 :=
                ((hZ_mem _).mp hm1Z).2
              have hSMid := (mem_iInter₂.mp hφ.2 (m + 1) ⟨by omega, by omega⟩).2
                (by omega) hMN hm1_eq
              simp only [Nat.add_sub_cancel] at hSMid
              have hm_not_Z : (m : ℝ) ∉ Zfin := fun hmZ ↦ by
                have hm0 : extendByZero r N φ (m : ℝ) = 0 := ((hZ_mem _).mp hmZ).2
                simp [hm0] at hSMid
              have hopp_ψ : extendByZero r N (φn n) (m : ℝ) *
                  extendByZero r N (φn n) ((m + 2 : ℕ) : ℝ) < 0 := by
                have hm_Kout : (m : ℝ) ∈ Kout := by
                  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
                  · rw [Nat.cast_zero] at hm_not_Z ⊢
                    have hv₀_eq : v₀ = 0 := by dsimp only [v₀]; exact ite_eq_right hm_not_Z
                    rwa [hv₀_eq] at hv₀_Kout
                  · exact hnat_Kout m ⟨hm_pos, by omega⟩ hm_not_Z
                have hm_same := hKout_same (m : ℝ) hm_Kout
                have hm2_same := hKout_same ((m + 2 : ℕ) : ℝ) hm2_Kout
                have hsq : 0 < extendByZero r N φ (m : ℝ) ^ 2 *
                    extendByZero r N φ ((m + 2 : ℕ) : ℝ) ^ 2 :=
                  mul_pos (sq_pos_of_ne_zero (hKout_ne _ hm_Kout))
                    (sq_pos_of_ne_zero (hKout_ne _ hm2_Kout))
                have hp := mul_pos hm_same hm2_same
                have hid : (extendByZero r N (φn n) (m : ℝ) * extendByZero r N φ (m : ℝ)) *
                    (extendByZero r N (φn n) ((m + 2 : ℕ) : ℝ) *
                      extendByZero r N φ ((m + 2 : ℕ) : ℝ)) =
                    (extendByZero r N φ (m : ℝ) ^ 2 *
                      extendByZero r N φ ((m + 2 : ℕ) : ℝ) ^ 2) *
                    (extendByZero r N (φn n) (m : ℝ) *
                      extendByZero r N (φn n) ((m + 2 : ℕ) : ℝ)) /
                    (extendByZero r N φ (m : ℝ) * extendByZero r N φ ((m + 2 : ℕ) : ℝ)) := by
                  field_simp
                rw [hid] at hp
                by_contra hge; push Not at hge
                have hnum : (extendByZero r N φ (m : ℝ) ^ 2 *
                    extendByZero r N φ ((m + 2 : ℕ) : ℝ) ^ 2) *
                    (extendByZero r N (φn n) (m : ℝ) *
                      extendByZero r N (φn n) ((m + 2 : ℕ) : ℝ)) ≥ 0 :=
                  mul_nonneg hsq.le hge
                exact not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hnum hSMid.le) hp
              have htriple_ψ : signChanges (extendByZero r N (φn n))
                  {(m : ℝ), ((m + 1 : ℕ) : ℝ), ((m + 2 : ℕ) : ℝ)} ≤ 1 :=
                signChanges_triple_le_one_of_opp_ends
                  (by exact_mod_cast Nat.lt_succ_self m)
                  (by exact_mod_cast Nat.lt_succ_self (m + 1)) hopp_ψ
              have htriple_φ : (1 : ℕ∞) ≤ signChanges (extendByZero r N φ)
                  {(m : ℝ), ((m + 1 : ℕ) : ℝ), ((m + 2 : ℕ) : ℝ)} := by
                let θ : Fin 2 → ℝ := ![((m + 2 : ℕ) : ℝ), (m : ℝ)]
                refine natCast_le_signChanges_of_isAltSeq (θ := θ)
                  ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
                · fin_cases i <;> simp [θ]
                · fin_cases i; dsimp [θ]; exact_mod_cast (by omega : m < m + 2)
                · fin_cases i; dsimp [θ]; exact hSMid
              rcases Nat.eq_zero_or_pos m with rfl | hm_pos
              · -- m = 0: set is {0, 1, 2}
                rw [Nat.cast_zero] at hm_not_Z
                have hv₀_eq : v₀ = 0 := by dsimp only [v₀]; exact ite_eq_right hm_not_Z
                have hset : Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 2 =
                    {(0 : ℝ), ((1 : ℕ) : ℝ), ((2 : ℕ) : ℝ)} := by
                  rw [hv₀_eq, Icc_self]
                  ext x; simp only [mem_union, mem_singleton_iff, mem_image, mem_Icc,
                    mem_insert_iff]
                  constructor
                  · rintro (rfl | ⟨k, hk, rfl⟩)
                    · left; rfl
                    · rcases eq_or_lt_of_le hk.1 with rfl | hgt
                      · simp
                      · have hk2 : k = 2 := by omega
                        simp [hk2]
                  · rintro (rfl | rfl | rfl)
                    · left; rfl
                    · right; exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
                    · right; exact ⟨2, ⟨by omega, le_rfl⟩, rfl⟩
                simp only [Nat.zero_add, Nat.cast_zero] at htriple_ψ htriple_φ
                rw [hset]
                exact htriple_ψ.trans htriple_φ
              · -- 1 ≤ m: split at m ∈ Kout
                have hm_Kout : (m : ℝ) ∈ Kout := hnat_Kout m ⟨hm_pos, by omega⟩ hm_not_Z
                have hm_mem : (m : ℝ) ∈ Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 (m + 2) :=
                  Or.inr ⟨m, ⟨hm_pos, by omega⟩, rfl⟩
                have hL : (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 (m + 2)) ∩ Iic (m : ℝ) =
                    Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 m := by
                  ext x; simp only [mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Iic]
                  constructor
                  · rintro ⟨hx | ⟨k, hk, rfl⟩, hle⟩
                    · exact Or.inl hx
                    · have hkm : k ≤ m := Nat.cast_le.mp hle
                      exact Or.inr ⟨k, ⟨hk.1, hkm⟩, rfl⟩
                  · rintro (hx | ⟨k, hk, rfl⟩)
                    · exact ⟨Or.inl hx, hx.2.trans (Nat.cast_nonneg m)⟩
                    · exact ⟨Or.inr ⟨k, ⟨hk.1, by omega⟩, rfl⟩, Nat.cast_le.mpr hk.2⟩
                have hR : (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 (m + 2)) ∩ Ici (m : ℝ) =
                    {(m : ℝ), ((m + 1 : ℕ) : ℝ), ((m + 2 : ℕ) : ℝ)} := by
                  ext x; simp only [mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Ici,
                    mem_insert_iff, mem_singleton_iff]
                  constructor
                  · rintro ⟨hx | ⟨k, hk, rfl⟩, hge⟩
                    · exfalso
                      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos; linarith [hx.2]
                    · have hmk : m ≤ k := Nat.cast_le.mp hge
                      have hk_cases : k = m ∨ k = m + 1 ∨ k = m + 2 := by omega
                      rcases hk_cases with rfl | rfl | rfl <;> simp
                  · rintro (rfl | rfl | rfl)
                    · exact ⟨Or.inr ⟨m, ⟨hm_pos, by omega⟩, rfl⟩, le_rfl⟩
                    · exact ⟨Or.inr ⟨m + 1, ⟨by omega, by omega⟩, rfl⟩,
                        by exact_mod_cast Nat.le_succ m⟩
                    · exact ⟨Or.inr ⟨m + 2, ⟨by omega, le_rfl⟩, rfl⟩,
                        by exact_mod_cast (by omega : m ≤ m + 2)⟩
                have hsp_ψ := signChanges_eq_add_of_ne_zero (φ := extendByZero r N (φn n))
                  hm_mem (fun h ↦ by have := hKout_same _ hm_Kout; simp [h] at this)
                have hsp_φ := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ)
                  hm_mem (hKout_ne _ hm_Kout)
                rw [hL, hR] at hsp_ψ hsp_φ
                rw [hsp_ψ, hsp_φ]
                exact add_le_add (ih m (by omega) (by omega) hm_not_Z) (htriple_ψ.trans htriple_φ)
            · -- m + 1 ∉ Zfin: split at m + 1 ∈ Kout
              have hm1_Kout : ((m + 1 : ℕ) : ℝ) ∈ Kout :=
                hnat_Kout (m + 1) ⟨by omega, by omega⟩ hm1Z
              have hm1_mem : ((m + 1 : ℕ) : ℝ) ∈
                  Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 (m + 2) :=
                Or.inr ⟨m + 1, ⟨by omega, by omega⟩, rfl⟩
              have hL : (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 (m + 2)) ∩
                  Iic ((m + 1 : ℕ) : ℝ) =
                  Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 (m + 1) := by
                ext x; simp only [mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Iic]
                constructor
                · rintro ⟨hx | ⟨k, hk, rfl⟩, hle⟩
                  · exact Or.inl hx
                  · exact Or.inr ⟨k, ⟨hk.1, Nat.cast_le.mp hle⟩, rfl⟩
                · rintro (hx | ⟨k, hk, rfl⟩)
                  · exact ⟨Or.inl hx, hx.2.trans (Nat.cast_nonneg _)⟩
                  · exact ⟨Or.inr ⟨k, ⟨hk.1, by omega⟩, rfl⟩, Nat.cast_le.mpr hk.2⟩
              have hR : (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 (m + 2)) ∩
                  Ici ((m + 1 : ℕ) : ℝ) =
                  {((m + 1 : ℕ) : ℝ), ((m + 2 : ℕ) : ℝ)} := by
                ext x; simp only [mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Ici,
                  mem_insert_iff, mem_singleton_iff]
                constructor
                · rintro ⟨hx | ⟨k, hk, rfl⟩, hge⟩
                  · exfalso
                    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
                    linarith [hx.2]
                  · have hmk : m + 1 ≤ k := Nat.cast_le.mp hge
                    have hk_cases : k = m + 1 ∨ k = m + 2 := by omega
                    rcases hk_cases with rfl | rfl <;> simp
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr ⟨m + 1, ⟨by omega, by omega⟩, rfl⟩, le_rfl⟩
                  · exact ⟨Or.inr ⟨m + 2, ⟨by omega, le_rfl⟩, rfl⟩,
                      by exact_mod_cast Nat.le_succ (m + 1)⟩
              have hsp_ψ := signChanges_eq_add_of_ne_zero (φ := extendByZero r N (φn n))
                hm1_mem (fun h ↦ by
                  have := hKout_same _ hm1_Kout; rw [h, zero_mul] at this; exact lt_irrefl 0 this)
              have hsp_φ := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ)
                hm1_mem (hKout_ne _ hm1_Kout)
              rw [hL, hR] at hsp_ψ hsp_φ
              have hpair_eq : signChanges (extendByZero r N (φn n))
                  {((m + 1 : ℕ) : ℝ), ((m + 2 : ℕ) : ℝ)} =
                  signChanges (extendByZero r N φ)
                  {((m + 1 : ℕ) : ℝ), ((m + 2 : ℕ) : ℝ)} := by
                refine signChanges_congr_mul_pos fun s hs ↦ ?_
                simp only [mem_insert_iff, mem_singleton_iff] at hs
                rcases hs with rfl | rfl
                · exact hKout_same _ hm1_Kout
                · exact hKout_same _ hm2_Kout
              rw [hsp_ψ, hsp_φ, hpair_eq]
              exact add_le_add (ih (m + 1) (by omega) (by omega) hm1Z) le_rfl
      -- Split truncKSet (an n) N at v₀ ∈ Kout:
      have hv₀_mem_n : v₀ ∈ truncKSet (an n) N :=
        Or.inl ⟨by dsimp [v₀]; rw [abs_lt] at han_lt; split_ifs <;> linarith [han_lt.2], hv₀_hi⟩
      have hv₀_ne_ψ : extendByZero r N (φn n) v₀ ≠ 0 := by
        have := hKout_same v₀ hv₀_Kout; intro h; simp [h] at this
      have hL_n : truncKSet (an n) N ∩ Iic v₀ = Icc (an n) v₀ := by
        ext x; simp only [truncKSet_def, mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Iic]
        constructor
        · rintro ⟨hx | ⟨k, hk, rfl⟩, hle⟩
          · exact ⟨hx.1, hle⟩
          · exfalso; have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1; linarith
        · intro hx; exact ⟨Or.inl ⟨hx.1, hx.2.trans hv₀_hi⟩, hx.2⟩
      have hR_n : truncKSet (an n) N ∩ Ici v₀ =
          Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N := by
        ext x; simp only [truncKSet_def, mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Ici]
        constructor
        · rintro ⟨hx | ⟨k, hk, rfl⟩, hge⟩
          · exact Or.inl ⟨hge, hx.2⟩
          · exact Or.inr ⟨k, hk, rfl⟩
        · rintro (hx | ⟨k, hk, rfl⟩)
          · exact ⟨Or.inl ⟨(by dsimp [v₀]; rw [abs_lt] at han_lt; split_ifs <;>
              linarith [han_lt.2] : an n ≤ v₀).trans hx.1, hx.2⟩, hx.1⟩
          · have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
            exact ⟨Or.inr ⟨k, hk, rfl⟩, hv₀_hi.trans (by linarith)⟩
      have hsp_top_n := signChanges_eq_add_of_ne_zero (φ := extendByZero r N (φn n))
        hv₀_mem_n hv₀_ne_ψ
      rw [hL_n, hR_n] at hsp_top_n
      -- Split truncKSet u₀' N at v₀ ∈ Kout:
      have hu₀'_le_v₀ : u₀' ≤ v₀ := by
        dsimp only [u₀', v₀]; split_ifs <;> linarith [ha.2]
      have hv₀_mem_φ : v₀ ∈ truncKSet u₀' N := Or.inl ⟨hu₀'_le_v₀, hv₀_hi⟩
      have hv₀_ne_φ : extendByZero r N φ v₀ ≠ 0 := hKout_ne v₀ hv₀_Kout
      have hL_φ : truncKSet u₀' N ∩ Iic v₀ = Icc u₀' v₀ := by
        ext x; simp only [truncKSet_def, mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Iic]
        constructor
        · rintro ⟨hx | ⟨k, hk, rfl⟩, hle⟩
          · exact ⟨hx.1, hle⟩
          · exfalso; have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1; linarith
        · intro hx; exact ⟨Or.inl ⟨hx.1, hx.2.trans hv₀_hi⟩, hx.2⟩
      have hR_φ : truncKSet u₀' N ∩ Ici v₀ =
          Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N := by
        ext x; simp only [truncKSet_def, mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Ici]
        constructor
        · rintro ⟨hx | ⟨k, hk, rfl⟩, hge⟩
          · exact Or.inl ⟨hge, hx.2⟩
          · exact Or.inr ⟨k, hk, rfl⟩
        · rintro (hx | ⟨k, hk, rfl⟩)
          · exact ⟨Or.inl ⟨hu₀'_le_v₀.trans hx.1, hx.2⟩, hx.1⟩
          · have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
            exact ⟨Or.inr ⟨k, hk, rfl⟩, hv₀_hi.trans (by linarith)⟩
      have hsp_top_φ := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ)
        hv₀_mem_φ hv₀_ne_φ
      rw [hL_φ, hR_φ] at hsp_top_φ
      -- Final boundary cases at N and a:
      by_cases hNZ : (N : ℝ) ∈ Zfin
      · -- (N : ℝ) ∈ Zfin: SN gives a ∉ Zfin and δ * φ(N - 1) * φ(a) < 0
        have hN_eq : extendByZero r N φ (N : ℝ) = 0 := ((hZ_mem _).mp hNZ).2
        have hSN := hφ.1.1.2.2 hN1 hN_eq
        have ha_not_Z : a ∉ Zfin := fun haZ ↦ by
          have ha0 : extendByZero r N φ a = 0 := ((hZ_mem a).mp haZ).2
          simp [ha0] at hSN
        have hNm1_not_Z : ((N - 1 : ℕ) : ℝ) ∉ Zfin := fun hmZ ↦ by
          have hm0 : extendByZero r N φ ((N - 1 : ℕ) : ℝ) = 0 := ((hZ_mem _).mp hmZ).2
          simp [hm0] at hSN
        rw [ite_eq_right ha_not_Z, add_zero] at hlow_adj
        have hu₀'_eq : u₀' = a := ite_eq_right ha_not_Z
        rw [hu₀'_eq] at hlow_adj hL_φ hR_φ
        have hNm1_Kout : ((N - 1 : ℕ) : ℝ) ∈ Kout := by
          rcases Nat.eq_zero_or_pos (N - 1) with h0 | hpos
          · rw [h0, Nat.cast_zero] at hNm1_not_Z ⊢
            have hv₀_eq : v₀ = 0 := by dsimp only [v₀]; exact ite_eq_right hNm1_not_Z
            rwa [hv₀_eq] at hv₀_Kout
          · exact hnat_Kout (N - 1) ⟨hpos, Nat.sub_le N 1⟩ hNm1_not_Z
        -- Split Icc v₀ 0 ∪ {1, ..., N} at N - 1:
        have hNm1_mem : ((N - 1 : ℕ) : ℝ) ∈
            Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N := by
          rcases Nat.eq_zero_or_pos (N - 1) with h0 | hpos
          · rw [h0, Nat.cast_zero]; exact Or.inl ⟨hv₀_hi, le_rfl⟩
          · exact Or.inr ⟨N - 1, ⟨hpos, Nat.sub_le N 1⟩, rfl⟩
        have hL_N : (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N) ∩
            Iic ((N - 1 : ℕ) : ℝ) =
            Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 (N - 1) := by
          ext x; simp only [mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Iic]
          constructor
          · rintro ⟨hx | ⟨k, hk, rfl⟩, hle⟩
            · exact Or.inl hx
            · exact Or.inr ⟨k, ⟨hk.1, Nat.cast_le.mp hle⟩, rfl⟩
          · rintro (hx | ⟨k, hk, rfl⟩)
            · exact ⟨Or.inl hx, hx.2.trans (Nat.cast_nonneg _)⟩
            · exact ⟨Or.inr ⟨k, ⟨hk.1, hk.2.trans (Nat.sub_le N 1)⟩, rfl⟩, Nat.cast_le.mpr hk.2⟩
        have hR_N : (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N) ∩
            Ici ((N - 1 : ℕ) : ℝ) = {((N - 1 : ℕ) : ℝ), (N : ℝ)} := by
          ext x; simp only [mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Ici,
            mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨hx | ⟨k, hk, rfl⟩, hge⟩
            · have hNm1_zero : N - 1 = 0 := by
                have : ((N - 1 : ℕ) : ℝ) ≤ 0 := hge.trans hx.2
                exact Nat.cast_nonpos.mp this
              have hx0 : x = 0 := le_antisymm hx.2 (by rw [hNm1_zero] at hge; simpa using hge)
              left; rw [hx0, hNm1_zero]; simp
            · have hmk : N - 1 ≤ k := Nat.cast_le.mp hge
              have hk_cases : k = N - 1 ∨ k = N := by omega
              rcases hk_cases with rfl | rfl <;> simp
          · rintro (rfl | rfl)
            · exact ⟨hNm1_mem, le_rfl⟩
            · exact ⟨Or.inr ⟨N, ⟨hN1, le_rfl⟩, rfl⟩, Nat.cast_le.mpr (Nat.sub_le N 1)⟩
        have hsp_N_ψ := signChanges_eq_add_of_ne_zero (φ := extendByZero r N (φn n))
          hNm1_mem (fun h ↦ by have := hKout_same _ hNm1_Kout; simp [h] at this)
        rw [hL_N, hR_N] at hsp_N_ψ
        -- Also split truncKSet a N at N - 1 ∈ Kout to relate sc(φ, truncKSet a (N - 1)) to sc₀:
        have hNm1_mem_a : ((N - 1 : ℕ) : ℝ) ∈ truncKSet a N := by
          rcases Nat.eq_zero_or_pos (N - 1) with h0 | hpos
          · rw [h0, Nat.cast_zero]; exact Or.inl ⟨ha.2.le, le_rfl⟩
          · exact Or.inr ⟨N - 1, ⟨hpos, Nat.sub_le N 1⟩, rfl⟩
        have hL_a : truncKSet a N ∩ Iic ((N - 1 : ℕ) : ℝ) = truncKSet a (N - 1) := by
          ext x; simp only [truncKSet_def, mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Iic]
          constructor
          · rintro ⟨hx | ⟨k, hk, rfl⟩, hle⟩
            · exact Or.inl hx
            · exact Or.inr ⟨k, ⟨hk.1, Nat.cast_le.mp hle⟩, rfl⟩
          · rintro (hx | ⟨k, hk, rfl⟩)
            · exact ⟨Or.inl hx, hx.2.trans (Nat.cast_nonneg _)⟩
            · exact ⟨Or.inr ⟨k, ⟨hk.1, hk.2.trans (Nat.sub_le N 1)⟩, rfl⟩, Nat.cast_le.mpr hk.2⟩
        have hR_a : truncKSet a N ∩ Ici ((N - 1 : ℕ) : ℝ) = {((N - 1 : ℕ) : ℝ), (N : ℝ)} := by
          ext x; simp only [truncKSet_def, mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Ici,
            mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨hx | ⟨k, hk, rfl⟩, hge⟩
            · have hNm1_zero : N - 1 = 0 := Nat.cast_nonpos.mp (hge.trans hx.2)
              have hx0 : x = 0 := le_antisymm hx.2 (by rw [hNm1_zero] at hge; simpa using hge)
              left; rw [hx0, hNm1_zero]; simp
            · have hmk : N - 1 ≤ k := Nat.cast_le.mp hge
              have hk_cases : k = N - 1 ∨ k = N := by omega
              rcases hk_cases with rfl | rfl <;> simp
          · rintro (rfl | rfl)
            · exact ⟨hNm1_mem_a, le_rfl⟩
            · exact ⟨Or.inr ⟨N, ⟨hN1, le_rfl⟩, rfl⟩, Nat.cast_le.mpr (Nat.sub_le N 1)⟩
        have hR_a_zero : signChanges (extendByZero r N φ) {((N - 1 : ℕ) : ℝ), (N : ℝ)} = 0 := by
          rw [signChanges_eq_zero_iff]
          intro x hx y hy hxy
          simp only [mem_insert_iff, mem_singleton_iff] at hx hy
          have hlt : ((N - 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : N - 1 < N)
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> try linarith
          simp [hN_eq]
        have hsp_N_a := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ)
          hNm1_mem_a (hKout_ne _ hNm1_Kout)
        rw [hL_a, hR_a, hR_a_zero, add_zero] at hsp_N_a
        have hsc_Nm1 : signChanges (extendByZero r N φ) (truncKSet a (N - 1)) = (sc₀ : ℕ∞) := by
          rw [← hsp_N_a]; exact hsc₀.symm
        have hv₀_mem_Nm1 : v₀ ∈ truncKSet a (N - 1) := by
          rw [← hL_a]; exact ⟨hu₀'_eq ▸ hv₀_mem_φ, hv₀_hi.trans (Nat.cast_nonneg _)⟩
        have hsp_v₀_Nm1 := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ)
          hv₀_mem_Nm1 hv₀_ne_φ
        have hL_vNm1 : truncKSet a (N - 1) ∩ Iic v₀ = Icc a v₀ := by
          rw [← hL_a]; ext x; simp only [mem_inter_iff]; constructor
          · intro h; rw [← hL_φ]; exact ⟨h.1.1, h.2⟩
          · intro h; rw [← hL_φ] at h
            exact ⟨⟨h.1, h.2.trans (hv₀_hi.trans (Nat.cast_nonneg _))⟩, h.2⟩
        have hR_vNm1 : truncKSet a (N - 1) ∩ Ici v₀ =
            Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 (N - 1) := by
          rw [← hL_a]; ext x; simp only [mem_inter_iff]; constructor
          · intro h; rw [← hL_N, ← hR_φ]; exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
          · intro h; rw [← hL_N, ← hR_φ] at h
            exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
        rw [hL_vNm1, hR_vNm1] at hsp_v₀_Nm1
        have hsc_n_le : signChangesAt r N (φn n) (an n) ≤ ((sc₀ + 1 : ℕ) : ℕ∞) := by
          rw [signChangesAt_def, hsp_top_n, hsp_N_ψ]
          calc signChanges (extendByZero r N (φn n)) (Icc (an n) v₀) +
                (signChanges (extendByZero r N (φn n))
                  (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 (N - 1)) +
                  signChanges (extendByZero r N (φn n)) {((N - 1 : ℕ) : ℝ), (N : ℝ)})
            _ ≤ signChanges (extendByZero r N φ) (Icc a v₀) +
                  (signChanges (extendByZero r N φ)
                    (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 (N - 1)) + 1) :=
                add_le_add hlow_adj (add_le_add
                  (hdisc_le (N - 1) (Nat.sub_le N 1) hNm1_not_Z) (signChanges_le_one_of_pair _ _))
            _ = (signChanges (extendByZero r N φ) (Icc a v₀) +
                  signChanges (extendByZero r N φ)
                    (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 (N - 1))) + 1 := by
                rw [add_assoc]
            _ = ((sc₀ + 1 : ℕ) : ℕ∞) := by
                rw [← hsp_v₀_Nm1, hsc_Nm1]; simp
        have hsucc := lyapunovV_succ_eq_of_boundary_sign hδ
          (Or.inl ⟨le_rfl, ha.2.le⟩ : a ∈ truncKSet a (N - 1))
          (by rcases Nat.eq_zero_or_pos (N - 1) with h0 | hpos
              · exact h0 ▸ (Or.inl ⟨(Nat.cast_zero (R := ℝ)).symm ▸ ha.2.le,
                  (Nat.cast_zero (R := ℝ)).symm ▸ le_rfl⟩ : ((0 : ℕ) : ℝ) ∈ truncKSet a 0)
              · exact Or.inr ⟨N - 1, ⟨hpos, le_rfl⟩, rfl⟩)
          (fun x hx ↦ by
            rcases hx with hx | ⟨k, hk, rfl⟩
            · exact ⟨hx.1, hx.2.trans (Nat.cast_nonneg _)⟩
            · exact ⟨ha.2.le.trans (Nat.cast_nonneg k), Nat.cast_le.mpr hk.2⟩)
          (by linarith [show δ * extendByZero r N φ a * extendByZero r N φ ((N - 1 : ℕ) : ℝ) =
            δ * extendByZero r N φ ((N - 1 : ℕ) : ℝ) * extendByZero r N φ a by ring])
          hsc_Nm1
        have hV_eq : lyapunovV δ (extendByZero r N φ) (truncKSet a (N - 1)) =
            lyapunovVAt δ r N φ a := by
          rw [lyapunovVAt_def, lyapunovV_def, lyapunovV_def, ← signChangesAt_def, hsc_Nm1, hsc₀]
        have hV_n_le : lyapunovVAt δ r N (φn n) (an n) ≤
            if δ = 1 then vPlus ((sc₀ + 1 : ℕ) : ℕ∞) else vMinus ((sc₀ + 1 : ℕ) : ℕ∞) := by
          rw [lyapunovVAt_def, lyapunovV_def, ← signChangesAt_def]
          split_ifs
          · exact vPlus_mono hsc_n_le
          · exact vMinus_mono hsc_n_le
        refine hV_n_le.trans ?_
        rw [← hV_eq]
        exact hsucc.le
      · -- (N : ℝ) ∉ Zfin:
        by_cases haZ : a ∈ Zfin
        · -- a ∈ Zfin and (N : ℝ) ∉ Zfin:
          rw [ite_eq_left haZ] at hlow_adj
          have hu₀'_eq : u₀' = a + ε₁ := ite_eq_left haZ
          rw [hu₀'_eq] at hlow_adj hsp_top_φ
          have ha0 : extendByZero r N φ a = 0 := ((hZ_mem a).mp haZ).2
          have hSEnd := hφ.1.1.1.1.2 ha0
          have hsc_shift : signChanges (extendByZero r N φ) (truncKSet (a + ε₁) N) = (sc₀ : ℕ∞) :=
            (signChanges_truncKSet_shift_left ha hε₁_pos (by linarith) hφ_c1 ha0
              (fun s hs hs0 ↦ by
                have hsZ : s ∈ Zfin := (hZ_mem s).mpr
                  ⟨Or.inl ⟨hs.1.le, hs.2.trans (by linarith)⟩, hs0⟩
                have hsep := hZ_sep s hsZ a haZ (ne_of_gt hs.1)
                rw [abs_of_pos (sub_pos.mpr hs.1)] at hsep; linarith [hs.2])).trans hsc₀.symm
          have hsc_n_le : signChangesAt r N (φn n) (an n) ≤ ((sc₀ + 1 : ℕ) : ℕ∞) := by
            rw [signChangesAt_def, hsp_top_n]
            calc signChanges (extendByZero r N (φn n)) (Icc (an n) v₀) +
                  signChanges (extendByZero r N (φn n))
                    (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N)
              _ ≤ (signChanges (extendByZero r N φ) (Icc (a + ε₁) v₀) + 1) +
                    signChanges (extendByZero r N φ)
                      (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N) :=
                  add_le_add hlow_adj (hdisc_le N le_rfl hNZ)
              _ = (signChanges (extendByZero r N φ) (Icc (a + ε₁) v₀) +
                    signChanges (extendByZero r N φ)
                      (Icc v₀ 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N)) + 1 := by
                  ac_rfl
              _ = ((sc₀ + 1 : ℕ) : ℕ∞) := by
                  rw [← hsp_top_φ, hsc_shift]; simp
          have hap_Icc : a + ε₁ ∈ Icc (-r) 0 := ⟨by linarith [ha.1], by linarith⟩
          obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (extendByZero r N φ)
            (segDeriv r N φ) (by linarith : a < a + ε₁)
            (hφ_cont.mono (Icc_subset_Icc ha.1 hap_Icc.2))
            (fun s hs ↦ ((hasDerivWithinAt_extendByZero N hφ_c1
              (Icc_subset_Icc ha.1 hap_Icc.2 (Ioo_subset_Icc_self hs))).mono
              (Icc_subset_Icc ha.1 hap_Icc.2)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
          rw [ha0, sub_zero, add_sub_cancel_left] at hξ_eq
          have hξ_same : 0 < segDeriv r N φ ξ * segDeriv r N φ a :=
            ((hZ_deriv a haZ ⟨le_rfl, ha.2.le⟩).2 ξ
              (Icc_subset_Icc ha.1 hap_Icc.2 (Ioo_subset_Icc_self hξ_Ioo))
              (by rw [abs_of_pos (sub_pos.mpr hξ_Ioo.1)]; linarith [hξ_Ioo.2])).1
          have hap_eq : extendByZero r N φ (a + ε₁) = ε₁ * segDeriv r N φ ξ := by
            have := congrArg (· * ε₁) hξ_eq; field_simp at this ⊢; linarith
          have hsign_ap : δ * extendByZero r N φ (N : ℝ) * extendByZero r N φ (a + ε₁) < 0 := by
            rw [hap_eq]
            have hp := mul_neg_of_neg_of_pos hSEnd (mul_pos hε₁_pos hξ_same)
            have hsq : 0 < segDeriv r N φ a ^ 2 :=
              sq_pos_of_ne_zero (hφ.1.2.2 a ⟨le_rfl, ha.2.le⟩ ha0)
            have hid : (δ * extendByZero r N φ (N : ℝ) * segDeriv r N φ a) *
                (ε₁ * (segDeriv r N φ ξ * segDeriv r N φ a)) =
                segDeriv r N φ a ^ 2 *
                (δ * extendByZero r N φ (N : ℝ) * (ε₁ * segDeriv r N φ ξ)) := by ring
            rw [hid] at hp
            by_contra hge; push Not at hge
            exact not_lt_of_ge (mul_nonneg hsq.le hge) hp
          have hsucc := lyapunovV_succ_eq_of_boundary_sign hδ
            (Or.inl ⟨le_rfl, by linarith⟩ : a + ε₁ ∈ truncKSet (a + ε₁) N)
            (Or.inr ⟨N, ⟨hN1, le_rfl⟩, rfl⟩ : (N : ℝ) ∈ truncKSet (a + ε₁) N)
            (fun x hx ↦ by
              rcases hx with hx | ⟨k, hk, rfl⟩
              · exact ⟨hx.1, hx.2.trans (Nat.cast_nonneg N)⟩
              · exact ⟨(by linarith : a + ε₁ ≤ 0).trans (Nat.cast_nonneg k), Nat.cast_le.mpr hk.2⟩)
            (by linarith [show δ * extendByZero r N φ (a + ε₁) * extendByZero r N φ (N : ℝ) =
              δ * extendByZero r N φ (N : ℝ) * extendByZero r N φ (a + ε₁) by ring])
            hsc_shift
          have hV_eq : lyapunovV δ (extendByZero r N φ) (truncKSet (a + ε₁) N) =
              lyapunovVAt δ r N φ a := by
            rw [lyapunovVAt_def, lyapunovV_def, lyapunovV_def, hsc_shift, ← signChangesAt_def, hsc₀]
          have hV_n_le : lyapunovVAt δ r N (φn n) (an n) ≤
              if δ = 1 then vPlus ((sc₀ + 1 : ℕ) : ℕ∞) else vMinus ((sc₀ + 1 : ℕ) : ℕ∞) := by
            rw [lyapunovVAt_def, lyapunovV_def, ← signChangesAt_def]
            split_ifs
            · exact vPlus_mono hsc_n_le
            · exact vMinus_mono hsc_n_le
          refine hV_n_le.trans ?_
          rw [← hV_eq]
          exact hsucc.le
        · -- a ∉ Zfin and (N : ℝ) ∉ Zfin:
          rw [ite_eq_right haZ, add_zero] at hlow_adj
          have hu₀'_eq : u₀' = a := ite_eq_right haZ
          rw [hu₀'_eq] at hlow_adj hsp_top_φ
          rw [lyapunovVAt_def, lyapunovVAt_def]
          apply lyapunovV_mono_of_signChanges_le
          rw [hsp_top_n, hsp_top_φ]
          exact add_le_add hlow_adj (hdisc_le N le_rfl hNZ)
  -- Combine hliminf and hev_le to get Tendsto in ℕ∞
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · exact eventually_lt_of_lt_liminf (hb.trans_le hliminf)
  · filter_upwards [hev_le] with n hn
    exact hn.trans_lt hb

end ContinuityOnRegularSet

end Papers.arxiv_2502_03648
