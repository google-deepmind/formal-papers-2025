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
public import Papers.arxiv_2502_03648.Monotonicity
public import Papers.arxiv_2502_03648.ZeroInvariance
public import Papers.arxiv_2502_03648.DroppingHelpers

import Papers.arxiv_2502_03648.LinearDynamicsHelpers
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Case Analysis Helpers for Strict Dropping at Double Zeros

Case 1 (interior double zero), Case 2 (boundary double zero at $i = N - 1$), last-nonzero-time
extraction $t_*$, and backward strict sign propagation supporting Theorem 3.4 in
`Papers/arxiv_2502_03648/Dropping.lean`.

## Main declarations

- `eta_iter2_bounds`: basic ordering and interval membership for $\eta^2(t) < \eta(t) < t$.
- `drop_case1`: strict drop of $V$ in Case 1 ($y^j(t) = y^{j+1}(t) = 0 \ne y^{j+2}(t)$).
- `drop_case2`: strict drop of $V$ in Case 2 ($y^{N-1}(t) = y^N(t) = 0 \ne y^0(\eta(t))$).
- `zero_coords_of_Icc_y0_zero`, `backward_strict_sign_of_all_zero`,
  `signChanges_y0_Icc_eq_segment`, `exists_last_nonzero_tstar`,
  `exists_left_sign_at_eta_tstar`: analytic sign-propagation helpers for Case 3 and $N = 0$.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 3.1, proof of Theorem 3.4 (, Cases 1, 2, and 3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

section CaseHelpers

/-- Basic ordering and delay bounds for $\eta^2(t) < \eta(t) < t$ under `(H_3)`. -/
lemma eta_iter2_bounds {N : ℕ} {sys : CyclicDDE N} (hdelay : sys.IsValidDelay) (t : ℝ) :
    sys.η t < t ∧ sys.η^[2] t < sys.η t ∧ sys.η^[2] t < t ∧
      sys.delay t ≤ sys.r ∧ sys.delay (sys.η t) ≤ sys.r := by
  have hd_t := hdelay.2.2.2 t
  have hd_η := hdelay.2.2.2 (sys.η t)
  have h1 : sys.η t < t := by rw [CyclicDDE.delay_def] at hd_t; linarith [hd_t.1]
  have h2 : sys.η^[2] t < sys.η t := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [CyclicDDE.delay_def] at hd_η; linarith [hd_η.1]
  exact ⟨h1, h2, h2.trans h1, hd_t.2, hd_η.2⟩

private lemma sign_of_ne_zero {v : ℝ} (hv : v ≠ 0) :
    let σ : ℝ := if 0 < v then 1 else -1
    (σ = 1 ∨ σ = -1) ∧ 0 < σ * v := by
  intro σ
  refine ⟨by dsimp [σ]; split_ifs <;> simp, ?_⟩
  dsimp [σ]
  split_ifs with hpos
  · linarith
  · have hneg : v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv
    linarith

private lemma eventually_left_sign_of_continuousOn {g : ℝ → ℝ} {a b t σ : ℝ}
    (hat : a < t) (htb : t ≤ b) (hg : ContinuousOn g (Icc a b)) (hpos : 0 < σ * g t) :
    ∃ δ > 0, a < t - δ ∧ ∀ u ∈ Icc (t - δ) t, 0 < σ * g u := by
  have hev := ((continuousOn_const.mul hg) t ⟨hat.le, htb⟩).tendsto.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ', hδ'_pos, hδ'_spec⟩ := hev
  let δ := min (δ' / 2) ((t - a) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ'_pos) (half_pos (sub_pos.mpr hat))
  have hδ_lt_a : a < t - δ := by
    have h1 : δ ≤ (t - a) / 2 := min_le_right _ _
    linarith [half_lt_self (sub_pos.mpr hat)]
  refine ⟨δ, hδ_pos, hδ_lt_a, fun u hu ↦ hδ'_spec ?_ ⟨hδ_lt_a.le.trans hu.1, hu.2.trans htb⟩⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
  have h1 : δ ≤ δ' / 2 := min_le_left _ _
  linarith [hu.1, half_lt_self hδ'_pos]

/-- Case 1 of Theorem 3.4: $j + 2 \le N$, $y^j(t) = y^{j+1}(t) = 0$, $y^{j+2}(t) \ne 0$. -/
lemma drop_case1 {N : ℕ} {sys : CyclicDDE N} {a b t₀ t : ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a b) x t₀) (Icc a b) y)
    (hat : a < t) (htb : t ≤ b)
    (hfin : signChangesAt sys.r N (segment sys.r N y t) (-sys.delay t) < ⊤)
    {j : ℕ} (hj : j + 2 ≤ N)
    (hz0 : y ⟨j, by omega⟩ t = 0) (hz1 : y ⟨j + 1, by omega⟩ t = 0)
    (hne2 : y ⟨j + 2, by omega⟩ t ≠ 0) :
    ∃ s ∈ Ioo a t,
      lyapunovVAt sys.δ sys.r N (segment sys.r N y t) (-sys.delay t) <
        lyapunovVAt sys.δ sys.r N (segment sys.r N y s) (-sys.delay s) := by
  let lsys := linearizedCyclicDDE sys (Icc a b) x t₀
  have hldelay : lsys.IsValidDelay := hdelay
  have ht_Icc : t ∈ Icc a b := ⟨hat.le, htb⟩
  obtain ⟨hσ, hσ2⟩ := sign_of_ne_zero hne2
  set σ : ℝ := if 0 < y ⟨j + 2, by omega⟩ t then 1 else -1
  obtain ⟨δ, hδ_pos, hδ_a, h2_pos⟩ := eventually_left_sign_of_continuousOn hat htb
    (hy.contDiffOn_coord ⟨j + 2, by omega⟩).continuousOn hσ2
  have hsub : Icc (t - δ) t ⊆ Icc a b := Icc_subset_Icc hδ_a.le htb
  have h1_neg : ∀ w ∈ Ico (t - δ) t, 0 < (-σ) * y ⟨j + 1, by omega⟩ w := by
    have hbw := sign_backwards_of_end_zero hf1 hf2 hy hsub ⟨j + 1, by omega⟩ hz1 (σ := σ)
      (fun u hu ↦ by
        rw [nextCoord_of_lt _ _ (by omega : j + 1 < N), coord_of_le _ hj]
        exact h2_pos u ⟨hu.1, hu.2.le⟩)
    intro w hw
    have h := hbw w hw
    simp only [show j + 1 < N by omega, ↓reduceIte, neg_mul, one_mul] at h
    linarith
  have h0_pos : ∀ w ∈ Ico (t - δ) t, 0 < σ * y ⟨j, by omega⟩ w := by
    have hbw := sign_backwards_of_end_zero hf1 hf2 hy hsub ⟨j, by omega⟩ hz0 (σ := -σ)
      (fun u hu ↦ by
        rw [nextCoord_of_lt _ _ (by omega : j < N), coord_of_le _ (by omega : j + 1 ≤ N)]
        exact h1_neg u hu)
    intro w hw
    have h := hbw w hw
    simp only [show j < N by omega, ↓reduceIte, neg_mul, one_mul, neg_neg] at h
    exact h
  refine strict_drop_of_interior_triplet_drop (sys := lsys) hldelay hy hat htb hfin hj hσ
    ?_ ?_ ?_ hδ_pos ?_
  · rw [segment_apply_nat_all (sys := lsys) hldelay hy ht_Icc (by omega),
      coord_of_le _ (by omega), hz0, mul_zero]
  · rw [segment_apply_nat_all (sys := lsys) hldelay hy ht_Icc (by omega),
      coord_of_le _ (by omega), hz1]
  · rw [segment_apply_nat_all (sys := lsys) hldelay hy ht_Icc hj, coord_of_le _ hj]; exact hσ2
  · intro s hs
    have hs_Icc : s ∈ Icc a b := hsub ⟨hs.1.le, hs.2.le⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [segment_apply_nat_all (sys := lsys) hldelay hy hs_Icc (by omega),
        coord_of_le _ (by omega)]
      exact h0_pos s ⟨hs.1.le, hs.2⟩
    · rw [segment_apply_nat_all (sys := lsys) hldelay hy hs_Icc (by omega),
        coord_of_le _ (by omega)]
      exact h1_neg s ⟨hs.1.le, hs.2⟩
    · rw [segment_apply_nat_all (sys := lsys) hldelay hy hs_Icc hj, coord_of_le _ hj]
      exact h2_pos s ⟨hs.1.le, hs.2.le⟩

/-- Case 2 of Theorem 3.4: $N \ge 1$, $y^{N-1}(t) = y^N(t) = 0$, $y^0(\eta(t)) \ne 0$. -/
lemma drop_case2 {N : ℕ} {sys : CyclicDDE N} {a b t₀ t : ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a b) x t₀) (Icc a b) y)
    (hat : a < t) (htb : t ≤ b) (hN : 1 ≤ N)
    (hfin : signChangesAt sys.r N (segment sys.r N y t) (-sys.delay t) < ⊤)
    (hzNm1 : y ⟨N - 1, by omega⟩ t = 0) (hzN : y (Fin.last N) t = 0)
    (hneη : y 0 (sys.η t) ≠ 0) :
    ∃ s ∈ Ioo a t,
      lyapunovVAt sys.δ sys.r N (segment sys.r N y t) (-sys.delay t) <
        lyapunovVAt sys.δ sys.r N (segment sys.r N y s) (-sys.delay s) := by
  let lsys := linearizedCyclicDDE sys (Icc a b) x t₀
  have hldelay : lsys.IsValidDelay := hdelay
  have ht_Icc : t ∈ Icc a b := ⟨hat.le, htb⟩
  obtain ⟨hσ, hση⟩ := sign_of_ne_zero hneη
  set σ : ℝ := if 0 < y 0 (sys.η t) then 1 else -1
  have hcont_η : ContinuousOn (fun u ↦ y 0 (sys.η u)) (Icc a b) := by
    have h1 := continuousOn_nextCoord hy hldelay N
    refine h1.congr fun u _ ↦ ?_
    rw [nextCoord_last, coord_of_le _ (Nat.zero_le N)]; rfl
  obtain ⟨δ, hδ_pos, hδ_a, hη_pos⟩ := eventually_left_sign_of_continuousOn hat htb hcont_η hση
  have hsub : Icc (t - δ) t ⊆ Icc a b := Icc_subset_Icc hδ_a.le htb
  have hδσ : sys.δ * σ = 1 ∨ sys.δ * σ = -1 := by
    rcases hf2.1 with hδ | hδ <;> rcases hσ with hσ' | hσ' <;> rw [hδ, hσ'] <;> norm_num
  have hN_sign : ∀ w ∈ Ico (t - δ) t, 0 < (-(sys.δ * σ)) * y (Fin.last N) w := by
    have hbw := sign_backwards_of_end_zero hf1 hf2 hy hsub (Fin.last N) hzN (σ := σ)
      (fun u hu ↦ by
        rw [Fin.val_last, nextCoord_last, coord_of_le _ (Nat.zero_le N)]
        exact hη_pos u ⟨hu.1, hu.2.le⟩)
    intro w hw
    have h := hbw w hw
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte] at h
    linarith
  have hNm1_sign : ∀ w ∈ Ico (t - δ) t, 0 < (sys.δ * σ) * y ⟨N - 1, by omega⟩ w := by
    have hbw := sign_backwards_of_end_zero hf1 hf2 hy hsub ⟨N - 1, by omega⟩ hzNm1
      (σ := -(sys.δ * σ))
      (fun u hu ↦ by
        rw [nextCoord_of_lt _ _ (by omega : N - 1 < N), coord_of_le _ (by omega : N - 1 + 1 ≤ N)]
        have hidx : (⟨N - 1 + 1, by omega⟩ : Fin (N + 1)) = Fin.last N := by
          ext; dsimp; omega
        rw [hidx]; exact hN_sign u hu)
    intro w hw
    have h := hbw w hw
    simp only [show N - 1 < N by omega, ↓reduceIte, neg_mul, one_mul, neg_neg] at h
    exact h
  refine strict_drop_of_last_boundary_flip (sys := lsys)
    (linearizedCyclicDDE_hasFeedback sys (Icc a b) hf1 hf2 x t₀)
    hldelay hy hat htb hN hfin ?_ hδ_pos ?_
  · rw [segment_apply_nat_all (sys := lsys) hldelay hy ht_Icc le_rfl, coord_of_le _ le_rfl]
    exact hzN
  · intro s hs
    have hs_Icc : s ∈ Icc a b := hsub ⟨hs.1.le, hs.2.le⟩
    have hsNm1 := hNm1_sign s ⟨hs.1.le, hs.2⟩
    have hsN := hN_sign s ⟨hs.1.le, hs.2⟩
    have hsη := hη_pos s ⟨hs.1.le, hs.2.le⟩
    refine ⟨?_, ?_⟩
    · rw [segment_apply_nat_all (sys := lsys) hldelay hy hs_Icc (Nat.sub_le N 1),
        segment_apply_nat_all (sys := lsys) hldelay hy hs_Icc le_rfl,
        coord_of_le _ (Nat.sub_le N 1), coord_of_le _ le_rfl]
      exact mul_neg_of_opp_sign hδσ hsNm1 hsN
    · rw [segment_apply_nat_all (sys := lsys) hldelay hy hs_Icc le_rfl, coord_of_le _ le_rfl,
        segment_apply_neg_delay (sys := lsys) hldelay hy hs_Icc]
      change sys.δ * y (Fin.last N) s * y 0 (sys.η s) < 0
      have hm := mul_pos hsN hsη
      have hsq : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
      have hid : (-(sys.δ * σ) * y (Fin.last N) s) * (σ * y 0 (sys.η s)) =
          -(σ ^ 2 * (sys.δ * y (Fin.last N) s * y 0 (sys.η s))) := by ring
      rw [hid, hsq, one_mul] at hm
      linarith

/-- Left-hand sign dichotomy at a point $u > a$ when $\mathrm{sc}(g, [a, u]) < \infty$:
either $g$ vanishes identically on $[u - \delta, u)$ for some $\delta > 0$, or $g$ has a constant
weak sign $\sigma \in \{1, -1\}$ on $[u - \delta, u)$ and attains strict sign $\sigma$ arbitrarily
close to $u$ from the left. -/
private lemma exists_left_weak_strict_sign {g : ℝ → ℝ} {a u : ℝ} (hau : a < u)
    (hfin : signChanges g (Icc a u) < ⊤) :
    (∃ δ > 0, a < u - δ ∧ ∀ s ∈ Ico (u - δ) u, g s = 0) ∨
    (∃ (δ σ : ℝ), 0 < δ ∧ a < u - δ ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ s ∈ Ico (u - δ) u, 0 ≤ σ * g s) ∧
      (∀ δ' > 0, ∃ s ∈ Ioo (u - δ') u, 0 < σ * g s)) := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  have hsc_le : signChanges g (Icc a u) ≤ (k : ℕ∞) := hk.ge
  by_cases hzero : ∃ δ > 0, a < u - δ ∧ ∀ s ∈ Ico (u - δ) u, g s = 0
  · exact Or.inl hzero
  · right
    have hnot_both : ¬ ((∀ δ > 0, ∃ s ∈ Ioo (u - δ) u, 0 < g s) ∧
        (∀ δ > 0, ∃ s ∈ Ioo (u - δ) u, g s < 0)) := by
      rintro ⟨hpos_all, hneg_all⟩
      have hex_chain : ∀ m : ℕ, ∃ s : Fin (m + 1) → ℝ,
          (∀ j : Fin (m + 1), s j ∈ Ioo a u) ∧
          (∀ j : Fin m, s j.succ < s j.castSucc) ∧
          (∀ j : Fin m, g (s j.succ) * g (s j.castSucc) < 0) ∧
          g (s 0) ≠ 0 := by
        intro m
        induction m with
        | zero =>
          obtain ⟨s0, hs0_mem, hs0_pos⟩ := hpos_all ((u - a) / 2) (half_pos (sub_pos.mpr hau))
          refine ⟨fun _ ↦ s0, fun _ ↦ ⟨by linarith [hs0_mem.1], hs0_mem.2⟩,
            fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, ne_of_gt hs0_pos⟩
        | succ m ih =>
          obtain ⟨s, hs_mem, hs_anti, hs_alt, h0_ne⟩ := ih
          let δm := u - s 0
          have hδm_pos : 0 < δm := sub_pos.mpr (hs_mem 0).2
          rcases lt_or_gt_of_ne h0_ne with h0_neg | h0_pos
          · obtain ⟨s', hs'_mem, hs'_pos⟩ := hpos_all (δm / 2) (half_pos hδm_pos)
            have hs0_lt_s' : s 0 < s' := by dsimp [δm] at hs'_mem; linarith [hs'_mem.1]
            refine ⟨Fin.cons s' s,
              fun j ↦ Fin.cases (by simpa using ⟨(hs_mem 0).1.trans hs0_lt_s', hs'_mem.2⟩)
                hs_mem j,
              fun j ↦ Fin.cases (by simpa using hs0_lt_s') hs_anti j,
              fun j ↦ Fin.cases (by simpa using mul_neg_of_neg_of_pos h0_neg hs'_pos) hs_alt j,
              ne_of_gt hs'_pos⟩
          · obtain ⟨s', hs'_mem, hs'_neg⟩ := hneg_all (δm / 2) (half_pos hδm_pos)
            have hs0_lt_s' : s 0 < s' := by dsimp [δm] at hs'_mem; linarith [hs'_mem.1]
            refine ⟨Fin.cons s' s,
              fun j ↦ Fin.cases (by simpa using ⟨(hs_mem 0).1.trans hs0_lt_s', hs'_mem.2⟩)
                hs_mem j,
              fun j ↦ Fin.cases (by simpa using hs0_lt_s') hs_anti j,
              fun j ↦ Fin.cases (by simpa using mul_neg_of_pos_of_neg h0_pos hs'_neg) hs_alt j,
              ne_of_lt hs'_neg⟩
      obtain ⟨s, hs_mem, hs_anti, hs_alt, _⟩ := hex_chain (k + 1)
      have halt : IsAltSeq g (Icc a u) (k + 1) s :=
        ⟨fun j ↦ ⟨(hs_mem j).1.le, (hs_mem j).2.le⟩, hs_anti, hs_alt⟩
      have hle := (natCast_le_signChanges_of_isAltSeq halt).trans hsc_le
      exact not_lt_of_ge (Nat.cast_le.mp hle) (Nat.lt_succ_self k)
    have hnot_all_zero : ∀ δ > 0, a < u - δ → ∃ s ∈ Ioo (u - δ) u, g s ≠ 0 := by
      intro δ hδ hδa
      by_contra hall0; push Not at hall0
      apply hzero
      refine ⟨δ / 2, half_pos hδ, by linarith, fun s hs ↦ hall0 s ⟨by linarith [hs.1], hs.2⟩⟩
    by_cases hpos_ev : ∀ δ > 0, ∃ s ∈ Ioo (u - δ) u, 0 < g s
    · have hnot_neg : ¬ (∀ δ > 0, ∃ s ∈ Ioo (u - δ) u, g s < 0) :=
        fun hneg ↦ hnot_both ⟨hpos_ev, hneg⟩
      push Not at hnot_neg
      obtain ⟨δ₀, hδ₀_pos, hδ₀_nonneg⟩ := hnot_neg
      let δ₁ := min (δ₀ / 2) ((u - a) / 2)
      have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀_pos) (half_pos (sub_pos.mpr hau))
      have hδ₁_a : a < u - δ₁ := by
        have h1 : δ₁ ≤ (u - a) / 2 := min_le_right _ _
        linarith [half_lt_self (sub_pos.mpr hau)]
      refine ⟨δ₁, 1, hδ₁_pos, hδ₁_a, Or.inl rfl, fun s hs ↦ ?_, fun δ hδ ↦ ?_⟩
      · rw [one_mul]
        have h1 : δ₁ ≤ δ₀ / 2 := min_le_left _ _
        exact hδ₀_nonneg s ⟨by linarith [hs.1, half_lt_self hδ₀_pos], hs.2⟩
      · obtain ⟨s, hs_mem, hs_pos⟩ := hpos_ev δ hδ
        exact ⟨s, hs_mem, by rwa [one_mul]⟩
    · push Not at hpos_ev
      obtain ⟨δ₀, hδ₀_pos, hδ₀_nonpos⟩ := hpos_ev
      let δ₁ := min (δ₀ / 2) ((u - a) / 2)
      have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀_pos) (half_pos (sub_pos.mpr hau))
      have hδ₁_a : a < u - δ₁ := by
        have h1 : δ₁ ≤ (u - a) / 2 := min_le_right _ _
        linarith [half_lt_self (sub_pos.mpr hau)]
      refine ⟨δ₁, -1, hδ₁_pos, hδ₁_a, Or.inr rfl, fun s hs ↦ ?_, fun δ hδ ↦ ?_⟩
      · have h1 : δ₁ ≤ δ₀ / 2 := min_le_left _ _
        linarith [hδ₀_nonpos s ⟨by linarith [hs.1, half_lt_self hδ₀_pos], hs.2⟩]
      · let δ' := min δ δ₁
        have hδ'_pos : 0 < δ' := lt_min hδ hδ₁_pos
        have hδ'_a : a < u - δ' := by linarith [min_le_right δ δ₁]
        obtain ⟨s, hs_mem, hs_ne⟩ := hnot_all_zero δ' hδ'_pos hδ'_a
        have h1 : δ₁ ≤ δ₀ / 2 := min_le_left _ _
        have hs_le0 : g s ≤ 0 := hδ₀_nonpos s
          ⟨by linarith [hs_mem.1, min_le_right δ δ₁, half_lt_self hδ₀_pos], hs_mem.2⟩
        have hs_lt0 : g s < 0 := lt_of_le_of_ne hs_le0 hs_ne
        exact ⟨s, ⟨by linarith [hs_mem.1, min_le_left δ δ₁], hs_mem.2⟩, by linarith⟩

/-- If $y^i(s_2) = 0$ and $y^{i+1} \equiv 0$ on $[s_1, s_2]$, then $y^i \equiv 0$ on
$[s_1, s_2]$. -/
private lemma eq_zero_of_end_zero_and_nextCoord_eq_zero {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} {t₀ : ℝ}
    (hy : IsSolOn (linearizedCyclicDDE sys I x t₀) I y)
    {s₁ s₂ : ℝ} (hs12 : s₁ < s₂) (hsub : Icc s₁ s₂ ⊆ I)
    (i : Fin (N + 1)) (hyi_end : y i s₂ = 0)
    (hnext : ∀ u ∈ Icc s₁ s₂, nextCoord N sys.η y i.val u = 0) :
    ∀ w ∈ Icc s₁ s₂, y i w = 0 := by
  intro w hw
  have hd0 : ∀ u ∈ Icc s₁ s₂, HasDerivWithinAt (y i) 0 (Icc s₁ s₂) u := by
    intro u hu
    have hd := (hy.hasDerivWithinAt i u (hsub hu)).mono hsub
    change HasDerivWithinAt (y i)
      (rescaledCoeffC sys I x t₀ i u * nextCoord N sys.η y i.val u) (Icc s₁ s₂) u at hd
    rw [hnext u hu, mul_zero] at hd
    exact hd
  have hconst := (convex_Icc s₁ s₂).is_const_of_fderivWithin_eq_zero
    (fun u hu ↦ (hd0 u hu).differentiableWithinAt)
    (fun u hu ↦ by
      ext
      rw [HasFDerivWithinAt.fderivWithin (hd0 u hu) ((uniqueDiffOn_Icc hs12) u hu)]
      simp)
    (right_mem_Icc.mpr hs12.le) hw
  exact hconst.symm.trans hyi_end

/-- Differentiating $y^0 \equiv 0$ on a non-degenerate subinterval $[u, v] \subseteq [a, b]$ forces
every coordinate $y^i$ to vanish on $[u, v]$. -/
lemma zero_coords_of_Icc_y0_zero {N : ℕ} {sys : CyclicDDE N} {a b u v t₀ : ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a b) x t₀) (Icc a b) y)
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) (hy0 : ∀ w ∈ Icc u v, y 0 w = 0) :
    ∀ i : Fin (N + 1), ∀ w ∈ Icc u v, y i w = 0 := by
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  have hall : ∀ (k : ℕ) (hk : k ≤ N), ∀ w ∈ Icc u v, y ⟨k, Nat.lt_succ_of_le hk⟩ w = 0 := by
    intro k
    induction k with
    | zero => intro _ w hw; exact hy0 w hw
    | succ k ih =>
      intro hk w hw
      have hk_lt : k < N := by omega
      have hconst0 : ∀ z ∈ Icc u v, y ⟨k, by omega⟩ z = 0 := ih (by omega)
      have hd_zero : HasDerivWithinAt (y ⟨k, by omega⟩) 0 (Icc u v) w :=
        (hasDerivWithinAt_const w (Icc u v) (0 : ℝ)).congr hconst0 (hconst0 w hw)
      have hd_ode := (hy.hasDerivWithinAt ⟨k, by omega⟩ w (hsub hw)).mono hsub
      have heq := (hd_ode.derivWithin (uniqueDiffOn_Icc huv w hw)).symm.trans
        (hd_zero.derivWithin (uniqueDiffOn_Icc huv w hw))
      change rescaledCoeffC sys (Icc a b) x t₀ ⟨k, by omega⟩ w *
          nextCoord N sys.η y k w = 0 at heq
      rw [nextCoord_of_lt _ _ hk_lt, coord_of_le _ hk] at heq
      exact (mul_eq_zero.mp heq).resolve_left
        (rescaledCoeffC_pos sys (Icc a b) hf1 hf2 x t₀ hk_lt w).ne'
  exact fun i w hw ↦ hall i.val (Nat.le_of_lt_succ i.isLt) w hw

private lemma strict_lt_of_deriv_nonneg_and_pos_at_left {g : ℝ → ℝ} {α β u_star : ℝ}
    (hαβ : α < β) (hu_mem : u_star ∈ Ioo α β) (hg_cont : ContinuousOn g (Icc α β))
    (hg_diff : ∀ w ∈ Ioo α β, DifferentiableAt ℝ g w)
    (hg_nonneg : ∀ w ∈ Ioo α β, 0 ≤ deriv g w)
    (hg_pos : 0 < deriv g u_star) :
    g α < g β := by
  have hmono : MonotoneOn g (Icc α β) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc α β) hg_cont ?_ ?_
    · rw [interior_Icc]; exact fun w hw ↦ (hg_diff w hw).differentiableWithinAt
    · rw [interior_Icc]; exact hg_nonneg
  have h_le1 : g α ≤ g u_star :=
    hmono (left_mem_Icc.mpr hαβ.le) ⟨hu_mem.1.le, hu_mem.2.le⟩ hu_mem.1.le
  have hhd := (hg_diff u_star hu_mem).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hhd
  have hev := hhd.eventually (Ioi_mem_nhds (half_lt_self hg_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hev
  let h := min (δ / 2) ((β - u_star) / 2)
  have hh_pos : 0 < h := lt_min (half_pos hδ_pos) (half_pos (by linarith [hu_mem.2]))
  have hdist : dist (u_star + h) u_star < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hh_ne : u_star + h ≠ u_star := by linarith
  have hsl_pos := hδ_spec hdist hh_ne
  rw [slope_def_field, add_sub_cancel_left, lt_div_iff₀ hh_pos] at hsl_pos
  have h_lt2 : g u_star < g (u_star + h) := by
    have : 0 < deriv g u_star / 2 * h := mul_pos (half_pos hg_pos) hh_pos
    linarith
  have h_le3 : g (u_star + h) ≤ g β :=
    hmono ⟨by linarith [hu_mem.1], by linarith [min_le_right (δ / 2) ((β - u_star) / 2), hu_mem.2]⟩
      (right_mem_Icc.mpr hαβ.le)
      (by linarith [min_le_right (δ / 2) ((β - u_star) / 2), hu_mem.2])
  linarith

/-- Backward strict sign propagation from a full zero $y(t_*) = 0 \in \mathbb{R}^{N+1}$ when $y^0$
has weak sign $\sigma'$ on $[\eta(t_* - \varepsilon_0), \eta(t_*)]$ and attains strict sign
$\sigma'$ arbitrarily close to $\eta(t_*)$ from the left. -/
lemma backward_strict_sign_of_all_zero {N : ℕ} {sys : CyclicDDE N} {a b t₀ t_star ε₀ σ' : ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a b) x t₀) (Icc a b) y)
    (hsub : Icc (t_star - ε₀) t_star ⊆ Icc a b)
    (hall0 : ∀ i : Fin (N + 1), y i t_star = 0)
    (hη_weak : ∀ w ∈ Icc (t_star - ε₀) t_star, 0 ≤ σ' * y 0 (sys.η w))
    (hη_strict : ∀ δ > 0, ∃ s ∈ Ioo (sys.η t_star - δ) (sys.η t_star), 0 < σ' * y 0 s) :
    ∀ (d : ℕ) (hd : d ≤ N), ∀ u ∈ Ico (t_star - ε₀) t_star,
      0 < ((-1 : ℝ) ^ (d + 1) * (sys.δ * σ')) * y ⟨N - d, by omega⟩ u := by
  intro d
  induction d with
  | zero =>
    intro _ u hu
    have hu_lt : u < t_star := hu.2
    have hη_lt : sys.η u < sys.η t_star := hdelay.2.2.1 hu_lt
    obtain ⟨s_star, hs_mem, hs_pos⟩ := hη_strict (sys.η t_star - sys.η u) (sub_pos.mpr hη_lt)
    have hs_Ioo : s_star ∈ Ioo (sys.η u) (sys.η t_star) := ⟨by linarith [hs_mem.1], hs_mem.2⟩
    obtain ⟨w_star, hw_Ioo, hw_eq⟩ := intermediate_value_Ioo hu_lt.le hdelay.2.1.continuousOn hs_Ioo
    have hsub_u : Icc u t_star ⊆ Icc a b := (Icc_subset_Icc_left hu.1).trans hsub
    let g : ℝ → ℝ := fun w ↦ (sys.δ * σ') * y (Fin.last N) w
    have hg_end : g t_star = 0 := by dsimp [g]; rw [hall0 (Fin.last N), mul_zero]
    have hg_cont : ContinuousOn g (Icc u t_star) :=
      continuousOn_const.mul ((hy.contDiffOn_coord (Fin.last N)).continuousOn.mono hsub_u)
    have hg_deriv : ∀ w ∈ Ioo u t_star, HasDerivAt g
        ((sys.δ * rescaledCoeffC sys (Icc a b) x t₀ (Fin.last N) w) * (σ' * y 0 (sys.η w))) w := by
      intro w hw
      have hdw := ((hy.hasDerivWithinAt (Fin.last N) w (hsub_u ⟨hw.1.le, hw.2.le⟩)).mono
        hsub_u).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
      convert hdw.const_mul (sys.δ * σ') using 1
      change _ = (sys.δ * σ') * (rescaledCoeffC sys (Icc a b) x t₀ (Fin.last N) w *
        nextCoord N sys.η y (Fin.last N).val w)
      rw [Fin.val_last, nextCoord_last, coord_of_le _ (Nat.zero_le N)]
      change _ = (sys.δ * σ') * (rescaledCoeffC sys (Icc a b) x t₀ (Fin.last N) w * y 0 (sys.η w))
      ring
    have hlt := strict_lt_of_deriv_nonneg_and_pos_at_left hu_lt hw_Ioo hg_cont
      (fun w hw ↦ (hg_deriv w hw).differentiableAt)
      (fun w hw ↦ by
        rw [(hg_deriv w hw).deriv]
        exact mul_nonneg (delta_mul_rescaledCoeffC_pos sys (Icc a b) hf1 hf2 x t₀ w).le
          (hη_weak w ⟨hu.1.trans hw.1.le, hw.2.le⟩))
      (by
        rw [(hg_deriv w_star hw_Ioo).deriv, hw_eq]
        exact mul_pos (delta_mul_rescaledCoeffC_pos sys (Icc a b) hf1 hf2 x t₀ w_star) hs_pos)
    rw [hg_end] at hlt
    have hidx : (⟨N - 0, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp)
    rw [hidx]
    dsimp [g] at hlt
    simp only [zero_add, pow_one, neg_mul, one_mul]
    linarith
  | succ d ih =>
    intro hd u hu
    have hbw := sign_backwards_of_end_zero hf1 hf2 hy hsub ⟨N - (d + 1), by omega⟩
      (hall0 ⟨N - (d + 1), by omega⟩) (σ := (-1 : ℝ) ^ (d + 1) * (sys.δ * σ'))
      (fun w hw ↦ by
        rw [nextCoord_of_lt _ _ (by omega : N - (d + 1) < N),
          coord_of_le _ (by omega : N - (d + 1) + 1 ≤ N)]
        have hidx : (⟨N - (d + 1) + 1, by omega⟩ : Fin (N + 1)) = ⟨N - d, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact ih (by omega) w hw)
    have h := hbw u hu
    simp only [show N - (d + 1) < N by omega, ↓reduceIte, neg_mul, one_mul] at h
    convert h using 2
    rw [pow_succ]; ring

/-- Helper: extract finite sign-change bound on $y^0$ over $[a, b] \subseteq [\eta(s), s]$ from
$V(y_s, -\tau(s)) < \infty$. -/
lemma signChanges_y0_Icc_eq_segment {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {y : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hy : IsSolOn sys I y)
    {s : ℝ} (hs : s ∈ I) :
    signChanges (y 0) (Icc (sys.η s) s) =
      signChanges (extendByZero sys.r N (segment sys.r N y s)) (Icc (-sys.delay s) 0) := by
  have hd := hdelay.2.2.2 s
  have hval : ∀ w ∈ Icc (sys.η s) s,
      extendByZero sys.r N (segment sys.r N y s) (w - s) = y 0 w := fun w hw ↦ by
    have hIcc : w - s ∈ Icc (-sys.r) 0 := by
      rw [CyclicDDE.delay_def] at hd
      exact ⟨by linarith [hw.1, hd.2], by linarith [hw.2]⟩
    rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc hs) hIcc, coord_of_le _ (Nat.zero_le N)]
    have heq : s + (w - s) = w := by ring
    rw [heq]; rfl
  apply le_antisymm
  · refine sSup_le ?_
    rintro n ⟨k, θ, rfl, halt⟩
    let θ' : Fin (k + 1) → ℝ := fun i ↦ θ i - s
    have halt' : IsAltSeq (extendByZero sys.r N (segment sys.r N y s))
        (Icc (-sys.delay s) 0) k θ' := by
      refine ⟨fun i ↦ ?_, fun i ↦ sub_lt_sub_right (halt.2.1 i) s, fun i ↦ ?_⟩
      · rw [CyclicDDE.delay_def]
        exact ⟨by dsimp [θ']; linarith [(halt.1 i).1], by dsimp [θ']; linarith [(halt.1 i).2]⟩
      · dsimp [θ']; rw [hval _ (halt.1 i.succ), hval _ (halt.1 i.castSucc)]; exact halt.2.2 i
    exact natCast_le_signChanges_of_isAltSeq halt'
  · refine sSup_le ?_
    rintro n ⟨k, θ, rfl, halt⟩
    let θ' : Fin (k + 1) → ℝ := fun i ↦ s + θ i
    have hmem : ∀ i : Fin (k + 1), θ' i ∈ Icc (sys.η s) s := fun i ↦ by
      have h1 := (halt.1 i).1
      rw [CyclicDDE.delay_def] at h1
      exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith [(halt.1 i).2]⟩
    have halt' : IsAltSeq (y 0) (Icc (sys.η s) s) k θ' := by
      refine ⟨hmem, fun i ↦ by dsimp [θ']; linarith [halt.2.1 i], fun i ↦ ?_⟩
      have h1 := hval (θ' i.succ) (hmem i.succ)
      have h2 := hval (θ' i.castSucc) (hmem i.castSucc)
      have hs1 : θ' i.succ - s = θ i.succ := by dsimp [θ']; ring
      have hs2 : θ' i.castSucc - s = θ i.castSucc := by dsimp [θ']; ring
      rw [hs1] at h1; rw [hs2] at h2
      rw [← h1, ← h2]; exact halt.2.2 i
    exact natCast_le_signChanges_of_isAltSeq halt'

/-- Left limit of weak sign: if $g$ is continuous on $[a, u]$ and $0 \le \sigma g(s)$ on
$[u - \delta, u)$ with $\delta > 0$ and $a \le u - \delta$, then $0 \le \sigma g(u)$. -/
private lemma left_limit_weak_sign {g : ℝ → ℝ} {a u δ σ : ℝ} (hδ : 0 < δ) (hau : a ≤ u - δ)
    (hg : ContinuousOn g (Icc a u)) (hweak : ∀ s ∈ Ico (u - δ) u, 0 ≤ σ * g s) :
    0 ≤ σ * g u := by
  have hlim : Tendsto (fun n : ℕ ↦ u - δ / (n + 2 : ℝ)) atTop (𝓝[Icc a u] u) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ ↦ δ / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    · filter_upwards with n
      have hpos_n : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      have hdiv_pos : 0 < δ / (n + 2 : ℝ) := div_pos hδ hpos_n
      have hdiv_le : δ / (n + 2 : ℝ) ≤ δ :=
        div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by linarith, by linarith⟩
  have hval : Tendsto (fun n : ℕ ↦ σ * g (u - δ / (n + 2 : ℝ))) atTop (𝓝 (σ * g u)) :=
    (tendsto_const_nhds (x := σ)).mul ((hg u ⟨by linarith, le_rfl⟩).tendsto.comp hlim)
  refine ge_of_tendsto hval ?_
  filter_upwards with n
  have hpos_n : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hdiv_pos : 0 < δ / (n + 2 : ℝ) := div_pos hδ hpos_n
  have hdiv_le : δ / (n + 2 : ℝ) ≤ δ :=
    div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact hweak _ ⟨by linarith, by linarith⟩

/-- Continuity of $y^0$ on $[\eta^3(t), t]$ when $y$ solves a cyclic system on $[\eta^2(t), t]$. -/
private lemma continuousOn_y0_eta3 {N : ℕ} {sys : CyclicDDE N} {y : Fin (N + 1) → ℝ → ℝ}
    {t : ℝ} (hdelay : sys.IsValidDelay) (hy : IsSolOn sys (Icc (sys.η^[2] t) t) y) :
    ContinuousOn (y 0) (Icc (sys.η^[3] t) t) := by
  have hd_t := hdelay.2.2.2 t
  have hd_η := hdelay.2.2.2 (sys.η t)
  have hd_η2 := hdelay.2.2.2 (sys.η^[2] t)
  rw [CyclicDDE.delay_def] at hd_t hd_η hd_η2
  have hη2_lt : sys.η^[2] t < t := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hd_η ⊢
    linarith [hd_t.1, hd_η.1]
  have hη3_ge : sys.η^[2] t - sys.r ≤ sys.η^[3] t := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hd_η2 ⊢
    linarith [hd_η2.2]
  have hsub : Icc (sys.η^[3] t) t ⊆ {s : ℝ | ∃ u ∈ Icc (sys.η^[2] t) t, s ∈ Icc (u - sys.r) u} := by
    intro s hs
    rcases le_or_gt (sys.η^[2] t) s with hge | hlt
    · exact ⟨s, ⟨hge, hs.2⟩, ⟨by linarith [hdelay.1], le_rfl⟩⟩
    · exact ⟨sys.η^[2] t, left_mem_Icc.mpr hη2_lt.le, ⟨hη3_ge.trans hs.1, hlt.le⟩⟩
  exact (hy.continuousOn_coord0.mono hsub).congr fun s _ ↦ by
    rw [coord_of_le _ (Nat.zero_le N)]; rfl

/-- Extraction of the last nonzero time $t_* \in (\eta^2(t), \eta(t)]$ of $y^0$ on
$[\eta^2(t), \eta(t)]$ when $y^0(\eta(t)) = 0$ and $y^0 \not\equiv 0$ on $[\eta^2(t), \eta(t)]$. -/
lemma exists_last_nonzero_tstar {N : ℕ} {sys : CyclicDDE N} {y : Fin (N + 1) → ℝ → ℝ}
    {t : ℝ} (hdelay : sys.IsValidDelay) (hy : IsSolOn sys (Icc (sys.η^[2] t) t) y)
    (hy0_η : y 0 (sys.η t) = 0)
    (hnon0 : ∃ s ∈ Icc (sys.η^[2] t) (sys.η t), y 0 s ≠ 0) :
    ∃ t_star ∈ Ioc (sys.η^[2] t) (sys.η t),
      (∀ s ∈ Icc t_star (sys.η t), y 0 s = 0) ∧
      (∀ δ > 0, ∃ s ∈ Ioo (t_star - δ) t_star, y 0 s ≠ 0) := by
  have hd_t := hdelay.2.2.2 t
  have hd_η := hdelay.2.2.2 (sys.η t)
  rw [CyclicDDE.delay_def] at hd_t hd_η
  have hη2_lt_η : sys.η^[2] t < sys.η t := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    linarith [hd_η.1]
  have hη_lt_t : sys.η t < t := by linarith [hd_t.1]
  have hcont : ContinuousOn (y 0) (Icc (sys.η^[2] t) (sys.η t)) :=
    (hy.contDiffOn_coord 0).continuousOn.mono (Icc_subset_Icc_right hη_lt_t.le)
  let S : Set ℝ := {s ∈ Icc (sys.η^[2] t) (sys.η t) | y 0 s ≠ 0}
  have hS_ne : S.Nonempty := hnon0
  have hS_bdd : BddAbove S := ⟨sys.η t, fun _ hs ↦ hs.1.2⟩
  let t_star := sSup S
  have ht_le : t_star ≤ sys.η t := csSup_le hS_ne fun _ hs ↦ hs.1.2
  have ht_gt : sys.η^[2] t < t_star := by
    obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := hnon0
    rcases eq_or_lt_of_le hs₀_mem.1 with heq | hlt
    · have hne_l : y 0 (sys.η^[2] t) ≠ 0 := heq ▸ hs₀_ne
      have hev := (hcont (sys.η^[2] t) (left_mem_Icc.mpr hη2_lt_η.le)).tendsto.eventually
        (isOpen_ne.mem_nhds hne_l)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ_spec⟩ := hev
      let s₁ := sys.η^[2] t + min (δ / 2) ((sys.η t - sys.η^[2] t) / 2)
      have hs₁_gt : sys.η^[2] t < s₁ := by
        have := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hη2_lt_η))
        dsimp only [s₁]; linarith
      have hs₁_lt : s₁ < sys.η t := by
        have h1 : min (δ / 2) ((sys.η t - sys.η^[2] t) / 2) ≤ (sys.η t - sys.η^[2] t) / 2 :=
          min_le_right _ _
        dsimp only [s₁]; linarith [half_lt_self (sub_pos.mpr hη2_lt_η)]
      have hs₁_ne : y 0 s₁ ≠ 0 := by
        refine hδ_spec ?_ ⟨hs₁_gt.le, hs₁_lt.le⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_gt)]
        have h1 : min (δ / 2) ((sys.η t - sys.η^[2] t) / 2) ≤ δ / 2 := min_le_left _ _
        dsimp only [s₁]; linarith [half_lt_self hδ_pos]
      exact hs₁_gt.trans_le (le_csSup hS_bdd ⟨⟨hs₁_gt.le, hs₁_lt.le⟩, hs₁_ne⟩)
    · exact hlt.trans_le (le_csSup hS_bdd ⟨hs₀_mem, hs₀_ne⟩)
  have hzero_right : ∀ s ∈ Ioc t_star (sys.η t), y 0 s = 0 := by
    intro s hs
    by_contra hne
    exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht_gt.le.trans hs.1.le, hs.2⟩, hne⟩) hs.1
  have hy0_tstar : y 0 t_star = 0 := by
    rcases eq_or_lt_of_le ht_le with heq | hlt
    · rwa [heq]
    · by_contra hne
      have hev := (hcont t_star ⟨ht_gt.le, ht_le⟩).tendsto.eventually (isOpen_ne.mem_nhds hne)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ_spec⟩ := hev
      let s₁ := t_star + min (δ / 2) ((sys.η t - t_star) / 2)
      have hs₁_gt : t_star < s₁ := by
        have := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hlt))
        dsimp only [s₁]; linarith
      have hs₁_lt : s₁ < sys.η t := by
        have h1 : min (δ / 2) ((sys.η t - t_star) / 2) ≤ (sys.η t - t_star) / 2 :=
          min_le_right _ _
        dsimp only [s₁]; linarith [half_lt_self (sub_pos.mpr hlt)]
      have hs₁_ne : y 0 s₁ ≠ 0 := by
        refine hδ_spec ?_ ⟨ht_gt.le.trans hs₁_gt.le, hs₁_lt.le⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_gt)]
        have h1 : min (δ / 2) ((sys.η t - t_star) / 2) ≤ δ / 2 := min_le_left _ _
        dsimp only [s₁]; linarith [half_lt_self hδ_pos]
      exact hs₁_ne (hzero_right s₁ ⟨hs₁_gt, hs₁_lt.le⟩)
  refine ⟨t_star, ⟨ht_gt, ht_le⟩, fun s hs ↦ ?_, fun δ hδ ↦ ?_⟩
  · rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · exact hy0_tstar
    · exact hzero_right s ⟨hgt, hs.2⟩
  · obtain ⟨s, hsS, hs_gt⟩ := exists_lt_of_lt_csSup hS_ne (show t_star - δ < t_star by linarith)
    have hs_le : s ≤ t_star := le_csSup hS_bdd hsS
    have hs_ne : s ≠ t_star := fun heq ↦ hsS.2 (heq ▸ hy0_tstar)
    exact ⟨s, ⟨hs_gt, lt_of_le_of_ne hs_le hs_ne⟩, hsS.2⟩

/-- Left-hand weak/strict sign at $\eta(t_*)$ when $y(t_*) = 0 \in \mathbb{R}^{N+1}$ and $y^0$ does
not vanish identically to the left of $t_*$. -/
lemma exists_left_sign_at_eta_tstar {N : ℕ} {sys : CyclicDDE N} {t₀ t t_star : ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc (sys.η^[2] t) t) x t₀)
      (Icc (sys.η^[2] t) t) y)
    (hfin_η2 : signChangesAt sys.r N (segment sys.r N y (sys.η^[2] t))
      (-sys.delay (sys.η^[2] t)) < ⊤)
    (htstar_mem : t_star ∈ Ioc (sys.η^[2] t) (sys.η t))
    (hall0 : ∀ i : Fin (N + 1), y i t_star = 0)
    (hnon0_left : ∀ δ > 0, ∃ s ∈ Ioo (t_star - δ) t_star, y 0 s ≠ 0) :
    ∃ (ε₀ σ' : ℝ), 0 < ε₀ ∧ sys.η^[2] t < t_star - ε₀ ∧ (σ' = 1 ∨ σ' = -1) ∧
      (∀ w ∈ Icc (t_star - ε₀) t_star, 0 ≤ σ' * y 0 (sys.η w)) ∧
      (∀ δ > 0, ∃ s ∈ Ioo (sys.η t_star - δ) (sys.η t_star), 0 < σ' * y 0 s) := by
  let lsys := linearizedCyclicDDE sys (Icc (sys.η^[2] t) t) x t₀
  have hldelay : lsys.IsValidDelay := hdelay
  have hd_t := hdelay.2.2.2 t
  rw [CyclicDDE.delay_def] at hd_t
  have hη_lt_t : sys.η t < t := by linarith [hd_t.1]
  have hη3_lt : sys.η^[3] t < sys.η t_star := by
    have h := hdelay.2.2.1 htstar_mem.1
    simpa [Function.iterate_succ_apply'] using h
  have hη_le_η2 : sys.η t_star ≤ sys.η^[2] t := by
    have h := hdelay.2.2.1.monotone htstar_mem.2
    simpa [Function.iterate_succ_apply'] using h
  have hsc_η2_fin : signChanges (y 0) (Icc (sys.η^[3] t) (sys.η^[2] t)) < ⊤ := by
    have h1 : signChanges (y 0) (Icc (sys.η (sys.η^[2] t)) (sys.η^[2] t)) =
        signChanges (extendByZero sys.r N (segment sys.r N y (sys.η^[2] t)))
          (Icc (-sys.delay (sys.η^[2] t)) 0) :=
      signChanges_y0_Icc_eq_segment (sys := lsys) hldelay hy (left_mem_Icc.mpr
        ((htstar_mem.1.trans_le htstar_mem.2).trans hη_lt_t).le)
    have hη3_eq : sys.η^[3] t = sys.η (sys.η^[2] t) := by
      simp [Function.iterate_succ_apply']
    rw [hη3_eq, h1]
    exact lt_of_le_of_lt (signChanges_mono_set subset_union_left) hfin_η2
  have hsc_fin : signChanges (y 0) (Icc (sys.η^[3] t) (sys.η t_star)) < ⊤ :=
    lt_of_le_of_lt (signChanges_mono_set (Icc_subset_Icc_right hη_le_η2)) hsc_η2_fin
  have hcont_y0 : ContinuousOn (y 0) (Icc (sys.η^[3] t) (sys.η t_star)) :=
    (continuousOn_y0_eta3 (sys := lsys) hldelay hy).mono
      (Icc_subset_Icc_right
        (hη_le_η2.trans ((htstar_mem.1.trans_le htstar_mem.2).trans hη_lt_t).le))
  rcases exists_left_weak_strict_sign hη3_lt hsc_fin with
      ⟨δ', hδ'_pos, hδ'_a, hzero_left⟩ | ⟨δ', σ', hδ'_pos, hδ'_a, hσ', hweak, hstrict⟩
  · -- Contradiction: backward integration from y(t_*) = 0 gives y^0 ≡ 0 left of t_*:
    exfalso
    have hev_η := hdelay.2.1.continuousAt.tendsto.eventually
      (Ioi_mem_nhds (show sys.η t_star - δ' < sys.η t_star by linarith))
    rw [Metric.eventually_nhds_iff] at hev_η
    obtain ⟨δη, hδη_pos, hδη_spec⟩ := hev_η
    let ε₀ := min (δη / 2) ((t_star - sys.η^[2] t) / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (half_pos hδη_pos) (half_pos (sub_pos.mpr htstar_mem.1))
    have hε₀_gt : sys.η^[2] t < t_star - ε₀ := by
      have h1 : ε₀ ≤ (t_star - sys.η^[2] t) / 2 := min_le_right _ _
      linarith [half_lt_self (sub_pos.mpr htstar_mem.1)]
    have hsub : Icc (t_star - ε₀) t_star ⊆ Icc (sys.η^[2] t) t :=
      Icc_subset_Icc hε₀_gt.le (htstar_mem.2.trans hη_lt_t.le)
    have hy0_η_end : y 0 (sys.η t_star) = 0 := by
      have h1 := left_limit_weak_sign (σ := 1) hδ'_pos hδ'_a.le hcont_y0
        (fun s hs ↦ by rw [hzero_left s hs, mul_zero])
      have h2 := left_limit_weak_sign (σ := -1) hδ'_pos hδ'_a.le hcont_y0
        (fun s hs ↦ by rw [hzero_left s hs, mul_zero])
      linarith
    have hy0_η_zero : ∀ w ∈ Icc (t_star - ε₀) t_star, y 0 (sys.η w) = 0 := by
      intro w hw
      rcases eq_or_lt_of_le hw.2 with rfl | hlt
      · exact hy0_η_end
      · refine hzero_left (sys.η w) ⟨(hδη_spec ?_).le, hdelay.2.2.1 hlt⟩
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
        have h1 : ε₀ ≤ δη / 2 := min_le_left _ _
        linarith [hw.1, half_lt_self hδη_pos]
    have hdown : ∀ (d : ℕ) (hd : d ≤ N), ∀ w ∈ Icc (t_star - ε₀) t_star,
        y ⟨N - d, by omega⟩ w = 0 := by
      intro d
      induction d with
      | zero =>
        intro _ w hw
        have hidx : (⟨N - 0, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp)
        rw [hidx]
        exact eq_zero_of_end_zero_and_nextCoord_eq_zero hy (by linarith) hsub (Fin.last N)
          (hall0 (Fin.last N))
          (fun u hu ↦ by
            rw [Fin.val_last, nextCoord_last, coord_of_le _ (Nat.zero_le N)]
            exact hy0_η_zero u hu) w hw
      | succ d ih =>
        intro hd w hw
        exact eq_zero_of_end_zero_and_nextCoord_eq_zero hy (by linarith) hsub
          ⟨N - (d + 1), by omega⟩ (hall0 ⟨N - (d + 1), by omega⟩)
          (fun u hu ↦ by
            rw [nextCoord_of_lt _ _ (by omega : N - (d + 1) < N),
              coord_of_le _ (by omega : N - (d + 1) + 1 ≤ N)]
            have hidx : (⟨N - (d + 1) + 1, by omega⟩ : Fin (N + 1)) = ⟨N - d, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]; exact ih (by omega) u hu) w hw
    obtain ⟨s, hs_Ioo, hs_ne⟩ := hnon0_left ε₀ hε₀_pos
    have h0 := hdown N le_rfl s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
    have hidx0 : (⟨N - N, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp)
    rw [hidx0] at h0
    exact hs_ne h0
  · have hη_end_weak : 0 ≤ σ' * y 0 (sys.η t_star) :=
      left_limit_weak_sign hδ'_pos hδ'_a.le hcont_y0 hweak
    have hev_η := hdelay.2.1.continuousAt.tendsto.eventually
      (Ioi_mem_nhds (show sys.η t_star - δ' < sys.η t_star by linarith))
    rw [Metric.eventually_nhds_iff] at hev_η
    obtain ⟨δη, hδη_pos, hδη_spec⟩ := hev_η
    let ε₀ := min (δη / 2) ((t_star - sys.η^[2] t) / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (half_pos hδη_pos) (half_pos (sub_pos.mpr htstar_mem.1))
    have hε₀_gt : sys.η^[2] t < t_star - ε₀ := by
      have h1 : ε₀ ≤ (t_star - sys.η^[2] t) / 2 := min_le_right _ _
      linarith [half_lt_self (sub_pos.mpr htstar_mem.1)]
    refine ⟨ε₀, σ', hε₀_pos, hε₀_gt, hσ', fun w hw ↦ ?_, hstrict⟩
    rcases eq_or_lt_of_le hw.2 with rfl | hlt
    · exact hη_end_weak
    · refine hweak (sys.η w) ⟨(hδη_spec ?_).le, hdelay.2.2.1 hlt⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
      have h1 : ε₀ ≤ δη / 2 := min_le_left _ _
      linarith [hw.1, half_lt_self hδη_pos]

end CaseHelpers

end Papers.arxiv_2502_03648
