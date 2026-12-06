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

public import Papers.arxiv_2502_03648.Defs
public import Papers.arxiv_2502_03648.SignChanges
public import Papers.arxiv_2502_03648.LinearReduction
public import Papers.arxiv_2502_03648.LocalSignPreservationHelpers

import Papers.arxiv_2502_03648.RegularityFiniteness
import Papers.arxiv_2502_03648.LinearDynamicsHelpers
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Local Right-Step Sign-Change Preservation on Truncated Domains

This file proves the local right-step stability of $\mathrm{sc}(y_t, \mathbb{K}_{-\tau(t)}^M)$
along solutions $y$ of the rescaled linear cyclic system \eqref{eq:y} whenever $y_t(M) \ne 0$
($M \le N$), used in Theorem 3.3 of Balázs and Garab
(`arXiv:2502.03648`).

## Main declarations

- `local_right_signChanges_eq_on_truncKSet`: local right-step preservation of
  $\mathrm{sc}(y_t, \mathbb{K}_{-\tau(t)}^M)$ when $y_t(M) \ne 0$.
-/

@[expose] public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

section LocalRightSignPreservation

/-- Local right-step preservation of sign changes on `truncKSet (-τ(t + ε)) M` when
$y_t(M) \ne 0$ ($M \le N$). -/
lemma local_right_signChanges_eq_on_truncKSet {N : ℕ} {sys : CyclicDDE N}
    (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback) (hdelay : sys.IsValidDelay)
    {a b : ℝ} {x y : Fin (N + 1) → ℝ → ℝ} {t₀ : ℝ}
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a b) x t₀) (Icc a b) y)
    {t : ℝ} (ht : t ∈ Ico a b) {M : ℕ} (hMN : M ≤ N)
    (hM_ne : extendByZero sys.r N (segment sys.r N y t) (M : ℝ) ≠ 0)
    {k : ℕ} (hk : signChanges (extendByZero sys.r N (segment sys.r N y t))
      (truncKSet (-sys.delay t) M) = (k : ℕ∞)) :
    ∃ ε₁ > 0, t + ε₁ ≤ b ∧ ∀ ε ∈ Icc 0 ε₁,
      0 < extendByZero sys.r N (segment sys.r N y (t + ε)) (M : ℝ) *
        extendByZero sys.r N (segment sys.r N y t) (M : ℝ) ∧
      signChanges (extendByZero sys.r N (segment sys.r N y (t + ε)))
        (truncKSet (-sys.delay (t + ε)) M) = (k : ℕ∞) := by
  let y_t := segment sys.r N y t
  let a_t := -sys.delay t
  have ha_t_Ico : a_t ∈ Ico (-sys.r) 0 := by
    have hd := hdelay.2.2.2 t
    exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have ha_t_le : -sys.r ≤ a_t := ha_t_Ico.1
  obtain ⟨n, idx, hle_M, hidx0_ne, htop_zero, hlt_idx, hneg_idx, hblk_idx, hbot_idx, hsc_disc⟩ :=
    exists_greedy_discrete_altSeq M y_t ⟨M, ⟨Nat.zero_le M, le_rfl⟩, hM_ne⟩
  have hidx0_eq_M : idx 0 = M := by
    refine le_antisymm (hle_M 0) ?_
    by_contra hlt
    exact hM_ne (htop_zero M ⟨not_le.mp hlt, le_rfl⟩)
  have hidx_ne : ∀ j : Fin (n + 1), extendByZero sys.r N y_t ((idx j : ℕ) : ℝ) ≠ 0 := by
    intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact hidx0_ne
    · intro h0
      have h1 := hneg_idx j'
      rw [h0, zero_mul] at h1
      exact lt_irrefl 0 h1
  let l₀ := idx (Fin.last n)
  have hl₀_le : l₀ ≤ M := hle_M (Fin.last n)
  have hl₀_ne : extendByZero sys.r N y_t (l₀ : ℝ) ≠ 0 := hidx_ne (Fin.last n)
  obtain ⟨hn_le_k, θ, hθ_alt, hθ_disc_eq', hθ_last_gt⟩ :=
    exists_strict_altSeq_with_greedy_discrete hdelay hy ⟨ht.1, ht.2.le⟩ hk
      hle_M hlt_idx hneg_idx hbot_idx hsc_disc hl₀_ne
  have hθ_disc_eq : ∀ j : Fin (n + 1), θ ⟨j.val, by omega⟩ = (idx j : ℝ) :=
    fun j ↦ hθ_disc_eq' j (by omega)
  have hθ0_eq : θ 0 = (M : ℝ) := by
    have := hθ_disc_eq 0
    simpa [hidx0_eq_M] using this
  have hθ_ne : ∀ j : Fin (k + 1), extendByZero sys.r N y_t (θ j) ≠ 0 := by
    intro j
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · fin_cases j; simpa [hθ0_eq] using hM_ne
    · exact hθ_alt.ne_zero hk_pos j
  have hθ_anti : ∀ a b : Fin (k + 1), a ≤ b → θ b ≤ θ a := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hsub : ∀ d : ℕ, ∀ (ha' : a + d < k + 1), θ ⟨a + d, ha'⟩ ≤ θ ⟨a, ha⟩ := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ihd =>
        intro ha'
        exact (hθ_alt.2.1 ⟨a + d, by omega⟩).le.trans (ihd (by omega))
    have hba : a + (b - a) = b := Nat.add_sub_of_le hab
    have := hsub (b - a) (by omega)
    simpa [hba] using this
  obtain ⟨ε_θ, hε_θ_pos, hε_θ_spec⟩ := eventually_segment_mul_pos_of_ne_zero
    (sys := linearizedCyclicDDE sys (Icc a b) x t₀) hdelay hy
    ⟨ht.1, ht.2.le⟩
    (fun j ↦ by
      rcases hθ_alt.1 j with hIcc | ⟨r', hr', hr'_eq⟩
      · exact Or.inl ⟨ha_t_le.trans hIcc.1, hIcc.2⟩
      · exact Or.inr ⟨r', ⟨hr'.1, hr'.2.trans hMN⟩, hr'_eq⟩)
    hθ_ne
  have hcont_neg_delay : ContinuousAt (fun s ↦ -sys.delay s) t := by
    have heq : (fun s ↦ -sys.delay s) = fun s ↦ sys.η s - s := by
      ext s; rw [CyclicDDE.delay_def]; ring
    rw [heq]
    exact hdelay.2.1.continuousAt.sub continuousAt_id
  obtain ⟨ε_η, hε_η_pos, hε_η_spec⟩ := Metric.continuousAt_iff.mp hcont_neg_delay
    ((θ (Fin.last k) - a_t) / 2) (half_pos (sub_pos.mpr hθ_last_gt))
  have hex_θ_cont : ∀ j : Fin (k + 1), ∃ εj > 0, θ j ≤ 0 →
      ∀ s ∈ Icc (θ j - εj) (θ j), -sys.r ≤ s → ∀ ε ∈ Ioc 0 εj, t + ε ≤ b →
        0 < extendByZero sys.r N (segment sys.r N y (t + ε)) s *
          extendByZero sys.r N y_t (θ j) := by
    intro j
    by_cases hj0 : θ j ≤ 0
    · have hj_mem : θ j ∈ Icc a_t 0 := by
        rcases hθ_alt.1 j with hIcc | ⟨r', hr', hr'_eq⟩
        · exact hIcc
        · have hr'1 : (1 : ℝ) ≤ (r' : ℝ) := Nat.one_le_cast.mpr hr'.1
          have hr'_eq' : (r' : ℝ) = θ j := hr'_eq
          linarith
      have hyt_val : extendByZero sys.r N y_t (θ j) = y 0 (t + θ j) := by
        rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ⟨ht.1, ht.2.le⟩)
          ⟨ha_t_le.trans hj_mem.1, hj_mem.2⟩, coord_of_le _ (Nat.zero_le N)]
        rfl
      have hy_ne : y 0 (t + θ j) ≠ 0 := by
        rw [← hyt_val]; exact hθ_ne j
      let D := {w : ℝ | ∃ u ∈ Icc a b, w ∈ Icc (u - sys.r) u}
      have hmem_D : t + θ j ∈ D :=
        ⟨t, ⟨ht.1, ht.2.le⟩, ⟨by linarith [ha_t_le, hj_mem.1], by linarith [hj_mem.2]⟩⟩
      obtain ⟨δj, hδj_pos, hδj_spec⟩ := Metric.continuousWithinAt_iff.mp
        (hy.continuousOn_coord0 (t + θ j) hmem_D) (|y 0 (t + θ j)| / 2)
        (half_pos (abs_pos.mpr hy_ne))
      refine ⟨δj / 2, half_pos hδj_pos, fun _ s hs hs_ge ε hε htb ↦ ?_⟩
      have hs_Icc : s ∈ Icc (-sys.r) 0 := ⟨hs_ge, by linarith [hs.2, hj_mem.2]⟩
      have hsu_D : t + ε + s ∈ D :=
        ⟨t + ε, ⟨ht.1.trans (by linarith [hε.1]), htb⟩,
          ⟨by linarith [hs_Icc.1], by linarith [hs_Icc.2]⟩⟩
      have hdist : dist (t + ε + s) (t + θ j) < δj := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2, hε.1, hε.2]
      have hlt := hδj_spec hsu_D hdist
      have h0_fin : (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 := rfl
      rw [Real.dist_eq, coord_of_le _ (Nat.zero_le N), coord_of_le _ (Nat.zero_le N),
        h0_fin, abs_lt] at hlt
      have hy_εs : extendByZero sys.r N (segment sys.r N y (t + ε)) s = y 0 (t + ε + s) := by
        rw [segment_apply_Icc hdelay.1 N
          (hy.continuousOn_Icc ⟨ht.1.trans (by linarith [hε.1]), htb⟩) hs_Icc,
          coord_of_le _ (Nat.zero_le N)]
        ring_nf
        rfl
      rw [hy_εs, hyt_val]
      rcases lt_or_gt_of_ne hy_ne with hneg | hpos
      · rw [abs_of_neg hneg] at hlt
        exact mul_pos_of_neg_of_neg (by linarith [hlt.2]) hneg
      · rw [abs_of_pos hpos] at hlt
        exact mul_pos (by linarith [hlt.1]) hpos
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hj0⟩
  choose εθ_cont hεθ_cont_pos hεθ_cont_spec using hex_θ_cont
  let ε_cont := (Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty εθ_cont
  have hε_cont_pos : 0 < ε_cont := by
    dsimp [ε_cont]; rw [Finset.lt_inf'_iff]; intro j _; exact hεθ_cont_pos j
  have hex_disc_step : ∀ l : Finset.Icc 0 M, ∃ εl > 0, ∀ w ∈ Ioc t (t + εl), w ≤ b →
      (l.1 ≤ idx (Fin.last n) ∧
        0 < extendByZero sys.r N (segment sys.r N y w) (l.1 : ℝ) *
          extendByZero sys.r N y_t (idx (Fin.last n) : ℝ)) ∨
      ∃ j : Fin n, l.1 ∈ Ioc (idx j.succ) (idx j.castSucc) ∧
        0 < extendByZero sys.r N (segment sys.r N y w) (l.1 : ℝ) *
          extendByZero sys.r N y_t (idx j.castSucc : ℝ) := by
    intro ⟨l, hl_fin⟩
    have hl_mem : l ∈ Icc 0 M := Finset.mem_Icc.mp hl_fin
    have hblock : l ≤ idx (Fin.last n) ∨ ∃ j : Fin n, l ∈ Ioc (idx j.succ) (idx j.castSucc) := by
      let S := Finset.univ.filter (fun i : Fin (n + 1) ↦ l ≤ idx i)
      have hS_ne : S.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hidx0_eq_M]; exact hl_mem.2⟩⟩
      let im := S.max' hS_ne
      have him_le : l ≤ idx im := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      by_cases hlast : im = Fin.last n
      · exact Or.inl (by rwa [hlast] at him_le)
      · right
        have him_lt : im.val < n :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp im.isLt) fun h ↦ hlast (Fin.ext h)
        let j : Fin n := ⟨im.val, him_lt⟩
        have hj : im = j.castSucc := Fin.ext rfl
        refine ⟨j, ?_, by rwa [hj] at him_le⟩
        by_contra hle_s; push Not at hle_s
        have hmem_s : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_s⟩
        have hle_max := Finset.le_max' S j.succ hmem_s
        have : j.succ.val ≤ im.val := hle_max
        rw [hj] at this; dsimp at this; omega
    let P_l : Finset ℕ := (Finset.Icc l M).filter (fun p ↦ extendByZero sys.r N y_t (p : ℝ) ≠ 0)
    have hP_l : P_l.Nonempty :=
      ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl_mem.2, le_rfl⟩, hM_ne⟩⟩
    let p := P_l.min' hP_l
    have hp_mem : p ∈ P_l := Finset.min'_mem P_l hP_l
    have hlp : l ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hpM : p ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
    have hp_ne : extendByZero sys.r N y_t (p : ℝ) ≠ 0 := (Finset.mem_filter.mp hp_mem).2
    have hzero_between : ∀ q ∈ Ico l p, extendByZero sys.r N y_t (q : ℝ) = 0 := by
      intro q hq
      by_contra hne_q
      have hq_mem : q ∈ P_l := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq.1, hq.2.le.trans hpM⟩, hne_q⟩
      exact not_lt_of_ge (Finset.min'_le P_l q hq_mem) hq.2
    obtain ⟨εp, hεp_pos, hεp_spec⟩ := eventually_segment_mul_pos_of_ne_zero
      (sys := linearizedCyclicDDE sys (Icc a b) x t₀) hdelay hy
      ⟨ht.1, ht.2.le⟩
      (fun _ : Fin 1 ↦ by
        rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
        · exact Or.inl
            ⟨by change -sys.r ≤ (p : ℝ); linarith [hdelay.1, show (p : ℝ) = 0 by simp [hp0]],
              by simp [hp0]⟩
        · exact Or.inr ⟨p, ⟨hp_pos, hpM.trans hMN⟩, rfl⟩)
      (fun _ : Fin 1 ↦ hp_ne)
    refine ⟨εp / 2, half_pos hεp_pos, fun w hw hwb ↦ ?_⟩
    have hsub_w : Icc t w ⊆ Icc a b := Icc_subset_Icc ht.1 hwb
    have hl_sign : 0 < extendByZero sys.r N (segment sys.r N y w) (l : ℝ) *
        extendByZero sys.r N y_t (p : ℝ) := by
      have hdown : ∀ (d : ℕ), l + d ≤ p → ∀ u ∈ Ioc t w,
          0 < extendByZero sys.r N y_t (p : ℝ) * y ⟨p - d, by omega⟩ u := by
        intro d
        induction d with
        | zero =>
          intro _ u hu
          have hp_idx : (⟨p - 0, by omega⟩ : Fin (N + 1)) = ⟨p, by omega⟩ := rfl
          rw [hp_idx]
          have hu_in : u ∈ Ioo (t - εp) (t + εp) ∩ Icc a b :=
            ⟨⟨by linarith [hu.1, hεp_pos], by linarith [hu.2, hw.2, hεp_pos]⟩,
              hsub_w ⟨hu.1.le, hu.2⟩⟩
          have hsp : 0 < extendByZero sys.r N (segment sys.r N y u) (p : ℝ) *
              extendByZero sys.r N y_t (p : ℝ) := hεp_spec u hu_in 0
          have hseg_p : extendByZero sys.r N (segment sys.r N y u) (p : ℝ) = y ⟨p, by omega⟩ u := by
            rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
            · have hp0_eq : (⟨p, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hp0
              rw [hp0_eq]
              simpa [hp0, coord_of_le _ (Nat.zero_le N)] using segment_apply_Icc hdelay.1 N
                (hy.continuousOn_Icc hu_in.2) ⟨by linarith [hdelay.1], le_rfl⟩
            · rw [segment_apply_nat hdelay.1 N
                (hy.continuousOn_Icc hu_in.2) ⟨hp_pos, hpM.trans hMN⟩,
                coord_of_le _ (hpM.trans hMN)]
          rw [hseg_p, mul_comm] at hsp
          exact hsp
        | succ d ihd =>
          intro hld u hu
          have hltN : p - (d + 1) < N := by omega
          have hy_start : y ⟨p - (d + 1), by omega⟩ t = 0 := by
            have hzb := hzero_between (p - (d + 1)) ⟨by omega, by omega⟩
            rcases Nat.eq_zero_or_pos (p - (d + 1)) with h0 | hpos
            · have hidx0 : (⟨p - (d + 1), by omega⟩ : Fin (N + 1)) = 0 := Fin.ext h0
              rw [hidx0]
              have hs0 := segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ⟨ht.1, ht.2.le⟩)
                ⟨by linarith [hdelay.1], le_rfl⟩
              simp [y_t, h0] at hzb hs0
              linarith
            · rw [segment_apply_nat hdelay.1 N (hy.continuousOn_Icc ⟨ht.1, ht.2.le⟩)
                ⟨hpos, by omega⟩, coord_of_le _ (by omega)] at hzb
              exact hzb
          have hf_step := sign_forwards_of_start_zero hf1 hf2 hy hsub_w
            ⟨p - (d + 1), by omega⟩ hy_start
            (fun u' hu' ↦ by
              dsimp only
              rw [nextCoord_of_lt _ _ hltN, coord_of_le _ (by omega)]
              have hidx_eq : (⟨p - (d + 1) + 1, by omega⟩ : Fin (N + 1)) = ⟨p - d, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx_eq]
              exact ihd (by omega) u' hu')
            u hu
          simpa [hltN] using hf_step
      have h_at_w := hdown (p - l) (by omega) w ⟨hw.1, le_rfl⟩
      have hidx_l : (⟨p - (p - l), by omega⟩ : Fin (N + 1)) = ⟨l, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx_l] at h_at_w
      have hseg_l : extendByZero sys.r N (segment sys.r N y w) (l : ℝ) =
          y ⟨l, by omega⟩ w := by
        rcases Nat.eq_zero_or_pos l with hl0 | hl_pos
        · have hl0_eq : (⟨l, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hl0
          rw [hl0_eq]
          simpa [hl0, coord_of_le _ (Nat.zero_le N)] using segment_apply_Icc hdelay.1 N
            (hy.continuousOn_Icc (hsub_w ⟨hw.1.le, le_rfl⟩))
            ⟨by linarith [hdelay.1], le_rfl⟩
        · rw [segment_apply_nat hdelay.1 N
            (hy.continuousOn_Icc (hsub_w ⟨hw.1.le, le_rfl⟩))
            ⟨hl_pos, hl_mem.2.trans hMN⟩, coord_of_le _ (hl_mem.2.trans hMN)]
      rw [hseg_l, mul_comm]
      exact h_at_w
    rcases hblock with hbot_case | ⟨j, hj_mem⟩
    · left
      refine ⟨hbot_case, ?_⟩
      have hp_bot : p ≤ idx (Fin.last n) := by
        have hmem_last : idx (Fin.last n) ∈ P_l :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbot_case, hl₀_le⟩, hl₀_ne⟩
        exact Finset.min'_le P_l (idx (Fin.last n)) hmem_last
      have hsame_p : 0 < extendByZero sys.r N y_t (p : ℝ) *
          extendByZero sys.r N y_t (idx (Fin.last n) : ℝ) :=
        lt_of_le_of_ne (hbot_idx p ⟨Nat.zero_le p, hp_bot⟩) (Ne.symm (mul_ne_zero hp_ne hl₀_ne))
      exact same_sign_of_same_sign hl_sign (by simpa [mul_comm] using hsame_p)
        (mul_self_pos.mpr hp_ne)
    · right
      refine ⟨j, hj_mem, ?_⟩
      have hp_top : p ≤ idx j.castSucc := by
        have hmem_top : idx j.castSucc ∈ P_l :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hj_mem.2, hle_M j.castSucc⟩, hidx_ne j.castSucc⟩
        exact Finset.min'_le P_l (idx j.castSucc) hmem_top
      have hsame_p : 0 < extendByZero sys.r N y_t (p : ℝ) *
          extendByZero sys.r N y_t (idx j.castSucc : ℝ) :=
        lt_of_le_of_ne (hblk_idx j p ⟨hj_mem.1.trans_le hlp, hp_top⟩)
          (Ne.symm (mul_ne_zero hp_ne (hidx_ne j.castSucc)))
      exact same_sign_of_same_sign hl_sign (by simpa [mul_comm] using hsame_p)
        (mul_self_pos.mpr hp_ne)
  choose εl hεl_pos hεl_spec using hex_disc_step
  have h_att0 : (Finset.Icc 0 M).attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩⟩
  let ε_disc := (Finset.Icc 0 M).attach.inf' h_att0 εl
  have hε_disc_pos : 0 < ε_disc := by
    dsimp [ε_disc]; rw [Finset.lt_inf'_iff]; intro l _; exact hεl_pos l
  let ε₁ := min ((b - t) / 2) (min (ε_θ / 2) (min (ε_η / 2) (min (ε_disc / 2) (ε_cont / 2))))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (half_pos (sub_pos.mpr ht.2))
      (lt_min (half_pos hε_θ_pos)
        (lt_min (half_pos hε_η_pos) (lt_min (half_pos hε_disc_pos) (half_pos hε_cont_pos))))
  have hε₁_tb : t + ε₁ ≤ b := by
    have hle : ε₁ ≤ (b - t) / 2 := min_le_left _ _
    linarith [ht.2]
  have hε₁_le_θ : ε₁ ≤ ε_θ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_lt_η : ε₁ < ε_η :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (half_lt_self hε_η_pos)
  have hε₁_lt_disc : ε₁ < ε_disc :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))).trans_lt (half_lt_self hε_disc_pos)
  have hε₁_lt_cont : ε₁ < ε_cont :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))).trans_lt (half_lt_self hε_cont_pos)
  refine ⟨ε₁, hε₁_pos, hε₁_tb, fun ε hε ↦ ?_⟩
  have htb : t + ε ≤ b := by linarith [hε.2]
  have hte_mem : t + ε ∈ Icc a b := ⟨ht.1.trans (by linarith [hε.1]), htb⟩
  have hM_mul_pos : 0 < extendByZero sys.r N (segment sys.r N y (t + ε)) (M : ℝ) *
      extendByZero sys.r N y_t (M : ℝ) := by
    have h0 := hε_θ_spec (t + ε)
      ⟨⟨by linarith [hε.1, hε_θ_pos], by linarith [hε.2, hε₁_le_θ, hε_θ_pos]⟩, hte_mem⟩ 0
    rw [hθ0_eq] at h0
    exact h0
  refine ⟨hM_mul_pos, ?_⟩
  rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
  · simpa [y_t] using hk
  · let y_ε := segment sys.r N y (t + ε)
    let a_ε := -sys.delay (t + ε)
    have hε_lt_η : ε < ε_η := hε.2.trans_lt hε₁_lt_η
    have hε_lt_disc : ε < ε_disc := hε.2.trans_lt hε₁_lt_disc
    have hε_lt_cont : ε < ε_cont := hε.2.trans_lt hε₁_lt_cont
    have hθ_same : ∀ j : Fin (k + 1),
        0 < extendByZero sys.r N y_ε (θ j) * extendByZero sys.r N y_t (θ j) := by
      intro j
      have hε_le_θ : ε ≤ ε_θ / 2 := hε.2.trans hε₁_le_θ
      exact hε_θ_spec (t + ε)
        ⟨⟨by linarith [hε_pos, hε_θ_pos], by linarith [hε_le_θ, hε_θ_pos]⟩, hte_mem⟩ j
    have ha_ε_lt : a_ε < θ (Fin.last k) := by
      have hdist : dist (t + ε) t < ε_η := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
        exact hε_lt_η
      have hlt := hε_η_spec hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith [hlt.2]
    have ha_ε_Ico : a_ε ∈ Ico (-sys.r) 0 := by
      have hd := hdelay.2.2.2 (t + ε)
      exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
    have hanti_idx : ∀ a b : Fin (n + 1), a ≤ b → idx b ≤ idx a := by
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hsub' : ∀ d : ℕ, ∀ (ha' : a + d < n + 1), idx ⟨a + d, ha'⟩ ≤ idx ⟨a, ha⟩ := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ihd =>
          intro ha'
          exact (hlt_idx ⟨a + d, by omega⟩).le.trans (ihd (by omega))
      have hba : a + (b - a) = b := Nat.add_sub_of_le hab
      have := hsub' (b - a) (by omega)
      simpa [hba] using this
    have hmvt_near_zero : ∀ (_hl₀_pos : 1 ≤ l₀) (s : ℝ), s ∈ Icc a_ε 0 → -ε < s →
        0 < extendByZero sys.r N y_ε s * extendByZero sys.r N y_t (l₀ : ℝ) := by
      intro hl₀_pos s hs hs_gt
      have h1_le_M : 1 ≤ M := hl₀_pos.trans hl₀_le
      have h1_le_N : 1 ≤ N := h1_le_M.trans hMN
      have hu_gt : t < t + ε + s := by linarith
      have hu_le : t + ε + s ≤ t + ε := by linarith [hs.2]
      have hsub_u : Icc t (t + ε + s) ⊆ Icc a b := Icc_subset_Icc ht.1 (hu_le.trans htb)
      let f' : ℝ → ℝ := fun u ↦ rescaledCoeffC sys (Icc a b) x t₀ 0 u * nextCoord N sys.η y 0 u
      obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (y 0) f' hu_gt
        ((hy.contDiffOn_coord 0).continuousOn.mono hsub_u)
        (fun u hu ↦ ((hy.hasDerivWithinAt 0 u (hsub_u (Ioo_subset_Icc_self hu))).mono
          hsub_u).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
      have hval_s : extendByZero sys.r N y_ε s = y 0 (t + ε + s) := by
        rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc hte_mem)
          ⟨ha_ε_Ico.1.trans hs.1, hs.2⟩, coord_of_le _ (Nat.zero_le N)]
        ring_nf
        rfl
      rw [hval_s]
      have hy0_t_w : 0 ≤ y 0 t * extendByZero sys.r N y_t (l₀ : ℝ) := by
        have hbot0 := hbot_idx 0 ⟨le_rfl, Nat.zero_le l₀⟩
        have hs0 : extendByZero sys.r N y_t 0 = y 0 t := by
          have := segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ⟨ht.1, ht.2.le⟩)
            ⟨by linarith [hdelay.1], le_rfl⟩
          simpa [y_t] using this
        rw [Nat.cast_zero, hs0] at hbot0
        exact hbot0
      have h1_mem_M : (1 : ℕ) ∈ Finset.Icc 0 M := Finset.mem_Icc.mpr ⟨Nat.zero_le 1, h1_le_M⟩
      have h1_step := hεl_spec ⟨1, h1_mem_M⟩ ξ
        ⟨hξ_Ioo.1, by linarith [hξ_Ioo.2, hu_le, hε_lt_disc,
          Finset.inf'_le εl (Finset.mem_attach (Finset.Icc 0 M) ⟨1, h1_mem_M⟩)]⟩
        (by linarith [hξ_Ioo.2, hu_le, htb])
      have hy1_ξ_pos : 0 < nextCoord N sys.η y 0 ξ * extendByZero sys.r N y_t (l₀ : ℝ) := by
        rw [nextCoord_of_lt _ _ h1_le_N, coord_of_le _ h1_le_N]
        have hseg1 := segment_apply_nat (t := ξ) hdelay.1 N
          (hy.continuousOn_Icc ⟨ht.1.trans hξ_Ioo.1.le, by linarith [hξ_Ioo.2, hu_le, htb]⟩)
          ⟨le_rfl, h1_le_N⟩
        rw [coord_of_le _ h1_le_N] at hseg1
        rw [← hseg1]
        rcases h1_step with ⟨_, hbot_p⟩ | ⟨j', hj'_mem, _⟩
        · simpa [l₀] using hbot_p
        · exfalso
          have hj'_le := hanti_idx j'.succ (Fin.last n) (Fin.le_last _)
          have hj'_1 : idx j'.succ < 1 := hj'_mem.1
          omega
      have hc0_pos : 0 < rescaledCoeffC sys (Icc a b) x t₀ 0 ξ :=
        rescaledCoeffC_pos sys (Icc a b) hf1 hf2 x t₀
          (by change 0 < N; exact Nat.zero_lt_of_lt h1_le_N) ξ
      have hdiff : y 0 (t + ε + s) = y 0 t + f' ξ * (t + ε + s - t) := by
        have := congrArg (· * (t + ε + s - t)) hξ_eq
        field_simp at this ⊢
        linarith
      rw [hdiff, add_mul]
      have hterm2 : 0 < (f' ξ * (t + ε + s - t)) * extendByZero sys.r N y_t (l₀ : ℝ) := by
        have hid : (f' ξ * (t + ε + s - t)) * extendByZero sys.r N y_t (l₀ : ℝ) =
            (rescaledCoeffC sys (Icc a b) x t₀ 0 ξ * (t + ε + s - t)) *
              (nextCoord N sys.η y 0 ξ * extendByZero sys.r N y_t (l₀ : ℝ)) := by
          dsimp [f']; ring
        rw [hid]
        exact mul_pos (mul_pos hc0_pos (sub_pos.mpr hu_gt)) hy1_ξ_pos
      linarith
    have hj_le_n_of_gt0 : ∀ (j : Fin (k + 1)), 0 < θ j → j.val ≤ n := by
      intro j hj_gt0
      by_contra hgt_n
      have hlt_n1 : (⟨n + 1, by omega⟩ : Fin (k + 1)) ≤ j :=
        Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      have hle_n1 : θ j ≤ θ ⟨n + 1, by omega⟩ := hθ_anti _ _ hlt_n1
      have hθn_eq : θ ⟨n, by omega⟩ = (l₀ : ℝ) := hθ_disc_eq (Fin.last n)
      have hneg_n := hθ_alt.2.2 ⟨n, by omega⟩
      have hsucc_eq : (⟨n, by omega⟩ : Fin k).succ = ⟨n + 1, by omega⟩ := rfl
      have hcast_eq : (⟨n, by omega⟩ : Fin k).castSucc = ⟨n, by omega⟩ := rfl
      rw [hsucc_eq, hcast_eq, hθn_eq] at hneg_n
      rcases hθ_alt.1 ⟨n + 1, by omega⟩ with hIcc' | ⟨r', hr', hr'_eq⟩
      · linarith [hIcc'.2]
      · have hr'_lt : r' < l₀ := Nat.cast_lt.mp (by
          have hlt1 := hθ_alt.2.1 ⟨n, by omega⟩
          rw [hsucc_eq, hcast_eq, hθn_eq, ← hr'_eq] at hlt1
          exact hlt1)
        have hb := hbot_idx r' ⟨Nat.zero_le r', hr'_lt.le⟩
        have hr'_eq' : (r' : ℝ) = θ ⟨n + 1, by omega⟩ := hr'_eq
        rw [← hr'_eq'] at hneg_n
        linarith
    have hshift_eq : ∀ s ∈ Icc a_ε 0, s + ε ≤ 0 →
        s + ε ∈ Icc a_t 0 ∧ extendByZero sys.r N y_ε s = extendByZero sys.r N y_t (s + ε) := by
      intro s hs_Icc hse_le0
      have hη_mono : sys.η t < sys.η (t + ε) := hdelay.2.2.1 (by linarith)
      have hIcc1 : -(t + ε - sys.η (t + ε)) ≤ s := by
        have := hs_Icc.1; dsimp only [a_ε] at this; rwa [CyclicDDE.delay_def] at this
      have hse_mem : s + ε ∈ Icc a_t 0 :=
        ⟨by dsimp only [a_t]; rw [CyclicDDE.delay_def]; linarith, hse_le0⟩
      refine ⟨hse_mem, ?_⟩
      have ha_t_le' : -sys.r ≤ -(t - sys.η t) := by
        have := ha_t_le; dsimp only [a_t] at this; rwa [CyclicDDE.delay_def] at this
      rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc hte_mem)
          ⟨ha_ε_Ico.1.trans hs_Icc.1, hs_Icc.2⟩,
        segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ⟨ht.1, ht.2.le⟩)
          ⟨ha_t_le'.trans hse_mem.1, hse_mem.2⟩]
      ring_nf
    have hθ_last_eq_of_gt0 : 0 < θ (Fin.last k) → θ (Fin.last k) = (l₀ : ℝ) := by
      intro hgt0
      have hk_le_n : k ≤ n := hj_le_n_of_gt0 (Fin.last k) hgt0
      have hlast_eq : (⟨(Fin.last n).val, by omega⟩ : Fin (k + 1)) = Fin.last k :=
        Fin.ext (by dsimp [Fin.last]; omega)
      rw [← hlast_eq]
      exact hθ_disc_eq (Fin.last n)
    have hbot_same : ∀ s ∈ truncKSet a_ε M ∩ Iic (θ (Fin.last k)),
        0 ≤ extendByZero sys.r N y_ε s * extendByZero sys.r N y_t (θ (Fin.last k)) := by
      intro s hs
      rcases eq_or_lt_of_le (mem_Iic.mp hs.2) with rfl | hs_lt
      · exact (hθ_same (Fin.last k)).le
      · have not_snoc_neg : ∀ z ∈ truncKSet a_t M, z < θ (Fin.last k) →
            0 ≤ extendByZero sys.r N y_t z * extendByZero sys.r N y_t (θ (Fin.last k)) := by
          intro z hz hlt_z
          by_contra hneg_z; push Not at hneg_z
          let θ' : Fin (k + 2) → ℝ := Fin.snoc θ z
          have halt' : IsAltSeq (extendByZero sys.r N y_t) (truncKSet a_t M) (k + 1) θ' := by
            refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · dsimp [θ']; rw [Fin.snoc_last]; exact hz
              · dsimp [θ']; rw [Fin.snoc_castSucc]; exact hθ_alt.1 j
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · dsimp [θ']; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hlt_z
              · dsimp [θ']; rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hθ_alt.2.1 j
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · dsimp [θ']; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hneg_z
              · dsimp [θ']; rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hθ_alt.2.2 j
          have hle_k : ((k + 1 : ℕ) : ℕ∞) ≤
              signChanges (extendByZero sys.r N y_t) (truncKSet a_t M) :=
            natCast_le_signChanges_of_isAltSeq halt'
          rw [hk] at hle_k
          exact not_lt_of_ge (Nat.cast_le.mp hle_k) (Nat.lt_succ_self k)
        rcases hs.1 with hIcc | ⟨l, hl, rfl⟩
        · by_cases hj_le0 : θ (Fin.last k) ≤ 0
          · by_cases hs_near : θ (Fin.last k) - ε ≤ s
            · have hε_lt_j : ε < εθ_cont (Fin.last k) :=
                hε_lt_cont.trans_le (Finset.inf'_le _ (Finset.mem_univ (Fin.last k)))
              exact (hεθ_cont_spec (Fin.last k) hj_le0 s
                ⟨by linarith [hs_near, hε_lt_j], hs_lt.le⟩
                (ha_ε_Ico.1.trans hIcc.1) ε ⟨hε_pos, hε_lt_j.le⟩ htb).le
            · push Not at hs_near
              have hsε_lt : s + ε < θ (Fin.last k) := by linarith
              obtain ⟨hse_mem, hval_eq⟩ := hshift_eq s hIcc (by linarith)
              rw [hval_eq]
              exact not_snoc_neg (s + ε) (Or.inl hse_mem) hsε_lt
          · push Not at hj_le0
            have hθ_last_eq := hθ_last_eq_of_gt0 hj_le0
            have hl₀_pos : 1 ≤ l₀ := by
              by_contra h0; have : l₀ = 0 := by omega
              rw [hθ_last_eq, this, Nat.cast_zero] at hj_le0; exact lt_irrefl 0 hj_le0
            rw [hθ_last_eq]
            by_cases hs_le_me : s ≤ -ε
            · obtain ⟨hse_mem, hval_eq⟩ := hshift_eq s hIcc (by linarith)
              rw [← hθ_last_eq, hval_eq]
              exact not_snoc_neg (s + ε) (Or.inl hse_mem) (by linarith [hs_lt])
            · push Not at hs_le_me
              exact (hmvt_near_zero hl₀_pos s hIcc hs_le_me).le
        · have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl.1
          have hθ_last_eq := hθ_last_eq_of_gt0 (by linarith)
          rw [hθ_last_eq]
          have hl_mem_M : l ∈ Finset.Icc 0 M := Finset.mem_Icc.mpr ⟨Nat.zero_le l, hl.2⟩
          have hstep_l := hεl_spec ⟨l, hl_mem_M⟩ (t + ε)
            ⟨by linarith [hε_pos],
              by have := hε_lt_disc.trans_le
                   (Finset.inf'_le εl (Finset.mem_attach (Finset.Icc 0 M) ⟨l, hl_mem_M⟩))
                 linarith⟩
            htb
          rcases hstep_l with ⟨_, hbot_p⟩ | ⟨j', hj'_mem, _⟩
          · exact hbot_p.le
          · exfalso
            have hj'_le := hanti_idx j'.succ (Fin.last n) (Fin.le_last _)
            have hj'_1 : idx j'.succ < l := hj'_mem.1
            have hl_lt : l < l₀ := Nat.cast_lt.mp (by rwa [hθ_last_eq] at hs_lt)
            omega
    apply le_antisymm
    · have hsplit_bot := signChanges_eq_add_of_ne_zero (φ := extendByZero sys.r N y_ε)
        (show θ (Fin.last k) ∈ truncKSet a_ε M by
          rcases hθ_alt.1 (Fin.last k) with hIcc | hNat
          · exact Or.inl ⟨ha_ε_lt.le, hIcc.2⟩
          · exact Or.inr hNat)
        (fun h0 ↦ by
          have := hθ_same (Fin.last k); rw [h0, zero_mul] at this; exact lt_irrefl 0 this)
      have hleft_zero : signChanges (extendByZero sys.r N y_ε)
          (truncKSet a_ε M ∩ Iic (θ (Fin.last k))) = 0 := by
        rw [signChanges_eq_zero_iff]
        intro x hx y hy _
        have hx_w := hbot_same x hx
        have hy_w := hbot_same y hy
        have hsq : 0 < extendByZero sys.r N y_t (θ (Fin.last k)) ^ 2 :=
          sq_pos_of_ne_zero (hθ_ne (Fin.last k))
        have hm := mul_nonneg hx_w hy_w
        have hid : (extendByZero sys.r N y_ε x * extendByZero sys.r N y_t (θ (Fin.last k))) *
            (extendByZero sys.r N y_ε y * extendByZero sys.r N y_t (θ (Fin.last k))) =
            extendByZero sys.r N y_t (θ (Fin.last k)) ^ 2 *
              (extendByZero sys.r N y_ε x * extendByZero sys.r N y_ε y) := by ring
        rw [hid] at hm
        exact nonneg_of_mul_nonneg_right hm hsq
      have hright_le : ∀ (r : ℕ) (hr : r ≤ k),
          signChanges (extendByZero sys.r N y_ε)
            (truncKSet a_ε M ∩ Ici (θ ⟨r, by omega⟩)) ≤ (r : ℕ∞) := by
        intro r
        induction r with
        | zero =>
          intro _
          rw [Nat.cast_zero, nonpos_iff_eq_zero, signChanges_eq_zero_iff]
          intro x hx y hy hxy
          have h0_eq : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
          rw [h0_eq, hθ0_eq] at hx hy
          have h_le_M : ∀ z ∈ truncKSet a_ε M, z ≤ (M : ℝ) := fun z hz ↦ by
            rcases hz with hIcc | ⟨l, hl, rfl⟩
            · exact hIcc.2.trans (Nat.cast_nonneg M)
            · exact Nat.cast_le.mpr hl.2
          linarith [h_le_M x hx.1, h_le_M y hy.1, mem_Ici.mp hx.2, mem_Ici.mp hy.2]
        | succ r ihr =>
          intro hr
          let j : Fin k := ⟨r, hr⟩
          let j₁ : Fin (k + 1) := j.succ
          let j₀ : Fin (k + 1) := j.castSucc
          have hj₀_mem : θ j₀ ∈ truncKSet a_ε M ∩ Ici (θ j₁) := by
            refine ⟨?_, mem_Ici.mpr (hθ_alt.2.1 j).le⟩
            rcases hθ_alt.1 j₀ with hIcc | hNat
            · exact Or.inl ⟨ha_ε_lt.le.trans (hθ_anti j₀ (Fin.last k) (Fin.le_last j₀)), hIcc.2⟩
            · exact Or.inr hNat
          have hj₀_ne : extendByZero sys.r N y_ε (θ j₀) ≠ 0 := fun h0 ↦ by
            have := hθ_same j₀; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
          have hsp := signChanges_eq_add_of_ne_zero (φ := extendByZero sys.r N y_ε) hj₀_mem hj₀_ne
          have hR_eq : (truncKSet a_ε M ∩ Ici (θ j₁)) ∩ Ici (θ j₀) =
              truncKSet a_ε M ∩ Ici (θ j₀) := by
            ext z; simp only [mem_inter_iff, mem_Ici]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, (hθ_alt.2.1 j).le.trans h.2⟩, h.2⟩⟩
          have hL_le : signChanges (extendByZero sys.r N y_ε)
              ((truncKSet a_ε M ∩ Ici (θ j₁)) ∩ Iic (θ j₀)) ≤ 1 := by
            have hsub_one := signChanges_Icc_eq_one_of_isAltSeq hk hθ_alt j
            let A_ε := (truncKSet a_ε M ∩ Ici (θ j₁)) ∩ Iic (θ j₀)
            let A_t := truncKSet a_t M ∩ Icc (θ j₁) (θ j₀)
            let f : ℝ → ℝ := fun s ↦
              if s = θ j₁ then θ j₁
              else if s ≤ 0 then (if s + ε ≤ 0 then min (θ j₀) (s + ε) else θ j₀)
              else θ j₀
            have hj₀_eq_l₀_of_neg : θ j₁ < 0 → 0 < θ j₀ → θ j₀ = (l₀ : ℝ) ∧ 1 ≤ l₀ := by
              intro h1_lt0 h0_gt0
              have hj₀_le_n : j₀.val ≤ n := hj_le_n_of_gt0 j₀ h0_gt0
              have hj₁_gt_n : n < j₁.val := by
                by_contra hj₁_le
                have hθ1_eq := hθ_disc_eq ⟨j₁.val, by omega⟩
                have hnonneg : (0 : ℝ) ≤ (idx ⟨j₁.val, by omega⟩ : ℝ) := Nat.cast_nonneg _
                linarith
              have hj₀_eq_n : j₀.val = n := by dsimp [j₀, j₁] at *; omega
              have hj₀_last : (⟨j₀.val, Nat.lt_succ_of_le hj₀_le_n⟩ : Fin (n + 1)) =
                  Fin.last n := Fin.ext hj₀_eq_n
              have hθj₀_eq : θ j₀ = (l₀ : ℝ) := by
                rw [hθ_disc_eq ⟨j₀.val, Nat.lt_succ_of_le hj₀_le_n⟩, hj₀_last]
              have hl₀_pos : 1 ≤ l₀ := by
                by_contra h0; have : l₀ = 0 := by omega
                rw [hθj₀_eq, this, Nat.cast_zero] at h0_gt0; exact lt_irrefl 0 h0_gt0
              exact ⟨hθj₀_eq, hl₀_pos⟩
            have hdisc_same_sign : ∀ l : ℕ, l ∈ Icc 1 M → (l : ℝ) ∈ A_ε → (l : ℝ) ≠ θ j₁ →
                0 < extendByZero sys.r N y_ε (l : ℝ) * extendByZero sys.r N y_t (θ j₀) := by
              intro l hl hs hl_ne1
              have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl.1
              have hj₀_le_n : j₀.val ≤ n := hj_le_n_of_gt0 j₀ (by linarith [mem_Iic.mp hs.2])
              have hθj₀_eq : θ j₀ = (idx ⟨j₀.val, Nat.lt_succ_of_le hj₀_le_n⟩ : ℝ) :=
                hθ_disc_eq ⟨j₀.val, Nat.lt_succ_of_le hj₀_le_n⟩
              have hs_le' : (l : ℝ) ≤ θ j₀ := hs.2
              have hl_le_idx : l ≤ idx ⟨j₀.val, Nat.lt_succ_of_le hj₀_le_n⟩ :=
                Nat.cast_le.mp (by rwa [hθj₀_eq] at hs_le')
              have hl_mem_M : l ∈ Finset.Icc 0 M := Finset.mem_Icc.mpr ⟨Nat.zero_le l, hl.2⟩
              have hstep_l := hεl_spec ⟨l, hl_mem_M⟩ (t + ε)
                ⟨by linarith [hε_pos],
                  by have := hε_lt_disc.trans_le
                       (Finset.inf'_le εl (Finset.mem_attach (Finset.Icc 0 M) ⟨l, hl_mem_M⟩))
                     linarith⟩
                htb
              rcases hstep_l with ⟨hl_le_last, hbot_p⟩ | ⟨j', hj'_mem, htop_p⟩
              · have hj₀_last : (⟨j₀.val, Nat.lt_succ_of_le hj₀_le_n⟩ : Fin (n + 1)) =
                    Fin.last n := by
                  by_contra hne_l
                  have hj₀_lt_n : j₀.val < n :=
                    lt_of_le_of_ne hj₀_le_n fun h ↦ hne_l (Fin.ext h)
                  have hj₁_le_n : j₀.val + 1 ≤ n := by omega
                  have hj₁_eq : j₁ = ⟨j₀.val + 1, by omega⟩ := Fin.ext (by dsimp [j₀, j₁])
                  have hθ₁_eq : θ j₁ = (idx ⟨j₀.val + 1, Nat.lt_succ_of_le hj₁_le_n⟩ : ℝ) := by
                    rw [hj₁_eq]; exact hθ_disc_eq ⟨j₀.val + 1, Nat.lt_succ_of_le hj₁_le_n⟩
                  have hs_gt' : θ j₁ < (l : ℝ) :=
                    lt_of_le_of_ne (mem_Ici.mp hs.1.2) (Ne.symm hl_ne1)
                  have hidx_lt_l : idx ⟨j₀.val + 1, Nat.lt_succ_of_le hj₁_le_n⟩ < l :=
                    Nat.cast_lt.mp (by rwa [hθ₁_eq] at hs_gt')
                  have hle_last : idx (Fin.last n) ≤
                      idx ⟨j₀.val + 1, Nat.lt_succ_of_le hj₁_le_n⟩ :=
                    hanti_idx _ _ (Fin.le_last _)
                  have hl_le_last' : l ≤ idx (Fin.last n) := hl_le_last
                  omega
                rw [hθj₀_eq, hj₀_last]
                exact hbot_p
              · have hj'_eq : j'.castSucc = ⟨j₀.val, Nat.lt_succ_of_le hj₀_le_n⟩ := by
                  refine Fin.ext ?_
                  by_contra hne_v
                  rcases lt_or_gt_of_ne hne_v with hlt_v | hgt_v
                  · have hle_2 : j'.succ ≤ ⟨j₀.val, Nat.lt_succ_of_le hj₀_le_n⟩ :=
                      Fin.le_iff_val_le_val.mpr (by dsimp at hlt_v ⊢; omega)
                    have hidx_le := hanti_idx _ _ hle_2
                    have hj'_1 : idx j'.succ < l := hj'_mem.1
                    omega
                  · have hj₀_lt_n : j₀.val < n := lt_of_lt_of_le hgt_v (Nat.le_of_lt j'.isLt)
                    have hj₁_le_n : j₀.val + 1 ≤ n := by omega
                    have hj₁_eq : j₁ = ⟨j₀.val + 1, by omega⟩ := Fin.ext (by dsimp [j₀, j₁])
                    have hθ₁_eq : θ j₁ = (idx ⟨j₀.val + 1, Nat.lt_succ_of_le hj₁_le_n⟩ : ℝ) := by
                      rw [hj₁_eq]; exact hθ_disc_eq ⟨j₀.val + 1, Nat.lt_succ_of_le hj₁_le_n⟩
                    have hs_gt' : θ j₁ < (l : ℝ) :=
                      lt_of_le_of_ne (mem_Ici.mp hs.1.2) (Ne.symm hl_ne1)
                    have hidx_lt_l : idx ⟨j₀.val + 1, Nat.lt_succ_of_le hj₁_le_n⟩ < l :=
                      Nat.cast_lt.mp (by rwa [hθ₁_eq] at hs_gt')
                    have hle_1 : (⟨j₀.val + 1, Nat.lt_succ_of_le hj₁_le_n⟩ : Fin (n + 1)) ≤
                        j'.castSucc :=
                      Fin.le_iff_val_le_val.mpr (by dsimp at hgt_v ⊢; omega)
                    have h1 := hanti_idx _ _ hle_1
                    have hj'_2 : l ≤ idx j'.castSucc := hj'_mem.2
                    omega
                rw [hθj₀_eq, ← hj'_eq]
                exact htop_p
            have hf_map : ∀ s ∈ A_ε, extendByZero sys.r N y_ε s ≠ 0 →
                f s ∈ A_t ∧
                  0 < extendByZero sys.r N y_ε s * extendByZero sys.r N y_t (f s) := by
              intro s hs hs_ne
              have hj₁_le_j₀ : θ j₁ ≤ θ j₀ := (hθ_alt.2.1 j).le
              by_cases hs_eq1 : s = θ j₁
              · have hf_eq : f s = θ j₁ := by dsimp [f]; rw [ite_eq_left hs_eq1]
                rw [hf_eq, hs_eq1]
                exact ⟨⟨hθ_alt.1 j₁, le_rfl, hj₁_le_j₀⟩, hθ_same j₁⟩
              · have hs_gt1 : θ j₁ < s := lt_of_le_of_ne (mem_Ici.mp hs.1.2) (Ne.symm hs_eq1)
                by_cases hs_le0 : s ≤ 0
                · have hs_Icc : s ∈ Icc a_ε 0 := by
                    rcases hs.1.1 with hIcc | ⟨l, hl, rfl⟩
                    · exact hIcc
                    · have : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl.1
                      linarith
                  by_cases hse_le0 : s + ε ≤ 0
                  · by_cases hj₀_le : θ j₀ ≤ s + ε
                    · have hf_eq : f s = θ j₀ := by
                        dsimp [f]
                        rw [ite_eq_right hs_eq1, ite_eq_left hs_le0, ite_eq_left hse_le0,
                          min_eq_left hj₀_le]
                      rw [hf_eq]
                      have hε_lt_j₀ : ε < εθ_cont j₀ :=
                        hε_lt_cont.trans_le (Finset.inf'_le _ (Finset.mem_univ j₀))
                      exact ⟨⟨hθ_alt.1 j₀, hj₁_le_j₀, le_rfl⟩,
                        hεθ_cont_spec j₀ (hj₀_le.trans hse_le0) s
                          ⟨by linarith [hj₀_le, hε_lt_j₀], mem_Iic.mp hs.2⟩
                          (ha_ε_Ico.1.trans hs_Icc.1) ε ⟨hε_pos, hε_lt_j₀.le⟩ htb⟩
                    · push Not at hj₀_le
                      have hf_eq : f s = s + ε := by
                        dsimp [f]
                        rw [ite_eq_right hs_eq1, ite_eq_left hs_le0, ite_eq_left hse_le0,
                          min_eq_right hj₀_le.le]
                      rw [hf_eq]
                      obtain ⟨hse_mem, hval_eq⟩ := hshift_eq s hs_Icc hse_le0
                      refine ⟨⟨Or.inl hse_mem,
                        (mem_Ici.mp hs.1.2).trans (by linarith), hj₀_le.le⟩, ?_⟩
                      rw [← hval_eq]
                      exact mul_self_pos.mpr hs_ne
                  · push Not at hse_le0
                    have hf_eq : f s = θ j₀ := by
                      dsimp [f]
                      rw [ite_eq_right hs_eq1, ite_eq_left hs_le0,
                        ite_eq_right (not_le.mpr hse_le0)]
                    rw [hf_eq]
                    refine ⟨⟨hθ_alt.1 j₀, hj₁_le_j₀, le_rfl⟩, ?_⟩
                    by_cases hj₀_le0 : θ j₀ ≤ 0
                    · have hε_lt_j₀ : ε < εθ_cont j₀ :=
                        hε_lt_cont.trans_le (Finset.inf'_le _ (Finset.mem_univ j₀))
                      exact hεθ_cont_spec j₀ hj₀_le0 s
                        ⟨by linarith [hse_le0, hj₀_le0, hε_lt_j₀], mem_Iic.mp hs.2⟩
                        (ha_ε_Ico.1.trans hs_Icc.1) ε ⟨hε_pos, hε_lt_j₀.le⟩ htb
                    · push Not at hj₀_le0
                      obtain ⟨hθj₀_eq, hl₀_pos⟩ :=
                        hj₀_eq_l₀_of_neg (hs_gt1.trans_le hs_le0) hj₀_le0
                      rw [hθj₀_eq]
                      exact hmvt_near_zero hl₀_pos s hs_Icc (by linarith [hse_le0])
                · push Not at hs_le0
                  have hf_eq : f s = θ j₀ := by
                    dsimp [f]; rw [ite_eq_right hs_eq1, ite_eq_right (not_le.mpr hs_le0)]
                  rw [hf_eq]
                  rcases hs.1.1 with hIcc | ⟨l, hl, rfl⟩
                  · linarith [hIcc.2]
                  · exact ⟨⟨hθ_alt.1 j₀, hj₁_le_j₀, le_rfl⟩, hdisc_same_sign l hl hs hs_eq1⟩
            refine signChanges_le_natCast_of_not_isAltSeq fun ψ_e halt_e ↦ ?_
            have hne0 := halt_e.ne_zero (by decide) 0
            have hne1 := halt_e.ne_zero (by decide) 1
            have hne2 := halt_e.ne_zero (by decide) 2
            obtain ⟨hm0, hs0⟩ := hf_map (ψ_e 0) (halt_e.1 0) hne0
            obtain ⟨hm1, hs1⟩ := hf_map (ψ_e 1) (halt_e.1 1) hne1
            obtain ⟨hm2, hs2⟩ := hf_map (ψ_e 2) (halt_e.1 2) hne2
            have hmono_f : ∀ u v : ℝ, u ∈ A_ε → v ∈ A_ε → u < v → f u ≤ f v := by
              intro u v hu hv huv
              have hj₁_le_j₀ : θ j₁ ≤ θ j₀ := (hθ_alt.2.1 j).le
              have hv_ne1 : v ≠ θ j₁ := by linarith [mem_Ici.mp hu.1.2]
              by_cases hu_eq1 : u = θ j₁
              · rw [show f u = θ j₁ by dsimp [f]; rw [ite_eq_left hu_eq1]]
                dsimp only [f]
                rw [ite_eq_right hv_ne1]
                split_ifs
                · exact le_min hj₁_le_j₀ (by linarith [mem_Ici.mp hv.1.2, hε_pos])
                · exact hj₁_le_j₀
                · exact hj₁_le_j₀
              · dsimp only [f]
                rw [ite_eq_right hu_eq1, ite_eq_right hv_ne1]
                by_cases hv0 : v ≤ 0
                · have hu0 : u ≤ 0 := huv.le.trans hv0
                  rw [ite_eq_left hu0, ite_eq_left hv0]
                  split_ifs with hue hve hve
                  · exact min_le_min le_rfl (by linarith)
                  · exact min_le_left _ _
                  · exfalso; linarith
                  · exact le_rfl
                · rw [ite_eq_right hv0]
                  split_ifs
                  · exact min_le_left _ _
                  · exact le_rfl
                  · exact le_rfl
            have hmono_same : ∀ (i : Fin 2),
                f (ψ_e i.succ) < f (ψ_e i.castSucc) := by
              intro i
              have hle := hmono_f (ψ_e i.succ) (ψ_e i.castSucc)
                (halt_e.1 i.succ) (halt_e.1 i.castSucc) (halt_e.2.1 i)
              refine lt_of_le_of_ne hle fun heq ↦ ?_
              have hsa := (hf_map (ψ_e i.succ) (halt_e.1 i.succ)
                (halt_e.ne_zero (by decide) i.succ)).2
              have hsb := (hf_map (ψ_e i.castSucc) (halt_e.1 i.castSucc)
                (halt_e.ne_zero (by decide) i.castSucc)).2
              have hne_f : extendByZero sys.r N y_t (f (ψ_e i.castSucc)) ≠ 0 := fun h0 ↦ by
                rw [h0, mul_zero] at hsb; exact lt_irrefl 0 hsb
              have hsame : 0 < extendByZero sys.r N y_t (f (ψ_e i.succ)) *
                  extendByZero sys.r N y_t (f (ψ_e i.castSucc)) := by
                rw [heq]; exact mul_self_pos.mpr hne_f
              exact not_lt_of_ge (halt_e.2.2 i).le (same_sign_of_same_sign hsa hsb hsame)
            have halt_t : IsAltSeq (extendByZero sys.r N y_t) A_t 2 (f ∘ ψ_e) := by
              refine ⟨fun i ↦ ?_, fun i ↦ hmono_same i, fun i ↦ ?_⟩
              · fin_cases i <;> assumption
              · dsimp only [Function.comp_apply]
                have hsa := (hf_map (ψ_e i.succ) (halt_e.1 i.succ)
                  (halt_e.ne_zero (by decide) i.succ)).2
                have hsb := (hf_map (ψ_e i.castSucc) (halt_e.1 i.castSucc)
                  (halt_e.ne_zero (by decide) i.castSucc)).2
                exact opp_sign_of_same_sign (by simpa [mul_comm] using hsa)
                  (by simpa [mul_comm] using hsb) (halt_e.2.2 i)
            have h2_le := natCast_le_signChanges_of_isAltSeq halt_t
            rw [hsub_one] at h2_le
            exact absurd (Nat.cast_le.mp h2_le) (by decide)
          have hj₁_eq : (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (k + 1)) = j₁ := rfl
          rw [hj₁_eq, hsp, hR_eq]
          calc signChanges (extendByZero sys.r N y_ε)
                ((truncKSet a_ε M ∩ Ici (θ j₁)) ∩ Iic (θ j₀)) +
              signChanges (extendByZero sys.r N y_ε) (truncKSet a_ε M ∩ Ici (θ j₀))
            _ ≤ 1 + (r : ℕ∞) := add_le_add hL_le (ihr (by omega))
            _ = ((r + 1 : ℕ) : ℕ∞) := by simp [add_comm]
      rw [hsplit_bot, hleft_zero, zero_add]
      have hlast_eq : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [← hlast_eq]
      exact hright_le k le_rfl
    · refine natCast_le_signChanges_of_isAltSeq ⟨fun j ↦ ?_, hθ_alt.2.1, fun j ↦ ?_⟩
      · rcases hθ_alt.1 j with hIcc | hNat
        · exact Or.inl ⟨ha_ε_lt.le.trans (hθ_anti j (Fin.last k) (Fin.le_last j)), hIcc.2⟩
        · exact Or.inr hNat
      · exact opp_sign_of_same_sign (hθ_same j.succ) (hθ_same j.castSucc) (hθ_alt.2.2 j)

end LocalRightSignPreservation

end Papers.arxiv_2502_03648
