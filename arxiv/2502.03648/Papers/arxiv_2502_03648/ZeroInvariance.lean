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

public import Papers.arxiv_2502_03648.LinearReduction

import Papers.arxiv_2502_03648.LinearDynamicsHelpers
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Forward and Backward Zero Invariance on Truncated Segments

Establishes sharp forward and backward zero-invariance theorems along solutions of the
unidirectional cyclic DDE system `\eqref{eq:x_unidir}` on arbitrary intervals $I$.

Because $\tau(t) = t - \eta(t) \le r$ can be strictly smaller than $r$, vanishing of a segment
$x_{t_0}$ on the active delay domain $\mathbb{K}_{-\tau(t_0)} = [-\tau(t_0), 0] \cup
\{1, \dots, N\}$ propagates both forward and backward across $I$ on active domains
$\mathbb{K}_{-\tau(t)}$, and propagates to the full phase-space segment $x_t = 0 \in
\mathcal{C}_{\mathbb{K}}$ whenever $t_0 \le t$ or $t - r \in I$.

## Main declarations

- `trunc_zero_forward_of_isSolOn`: forward invariance of vanishing on $[-\tau(t), 0] \cup
  \{1, \dots, N\}$.
- `trunc_zero_backward_of_isSolOn`: backward invariance of vanishing on $[-\tau(t), 0] \cup
  \{1, \dots, N\}$.
- `segment_eq_zero_of_trunc_zero_and_hist`: vanishing on $\mathbb{K}_{-\tau(t)}$ implies
  $x_t = 0 \in \mathcal{C}_{\mathbb{K}}$ whenever $t - r \in I$.
- `zero_invariant_trunc_of_isSolOn`, `zero_invariant_segment_of_hist`: sharp two-sided forms of
  Lemma 2.2(iii) ( `\ref{0-is-invariant}`).
- `exists_ne_zero_on_truncKSet_of_segment_ne_zero_of_hist`: contrapositive non-vanishing on the
  active delay domain when $t - r \in I$ and $x_t \ne 0$.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 2.3, Lemma 2.2(iii) ( `\ref{0-is-invariant}`):
    `zero_invariant_trunc_of_isSolOn`, `zero_invariant_segment_of_hist`.
  - Section 3.1, Theorem 3.4 Case 3.1: `trunc_zero_forward_of_isSolOn`.

## Formalization Notes

See `README.md#formalization-notes` and `ErrataCounterexamples.lean`: when $t < t_0$ with
$t - r \notin I$ and $\tau < r$, $x_{t_0} = 0$ implies $x(t) = 0$ and vanishing on
$\mathbb{K}_{-\tau(t)}$, whereas $x_t \in \mathcal{C}_{\mathbb{K}}$ can remain nonzero on
$[-r, -\tau(t))$.
-/

@[expose] public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

section ZeroInvarianceHelpers

private lemma trunc_zero_extract {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t : ℝ} (ht : t ∈ I)
    (hzero : ∀ s ∈ truncKSet (-sys.delay t) N,
      extendByZero sys.r N (segment sys.r N x t) s = 0) :
    (∀ s ∈ Icc (sys.η t) t, x 0 s = 0) ∧ (∀ i : Fin (N + 1), x i t = 0) := by
  have hd := hdelay.2.2.2 t
  rw [CyclicDDE.delay_def] at hd
  have hx0 : ∀ s ∈ Icc (sys.η t) t, x 0 s = 0 := by
    intro s hs
    have hs_tr : s - t ∈ truncKSet (-sys.delay t) N := by
      rw [truncKSet_def]
      left
      rw [CyclicDDE.delay_def]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs_Icc : s - t ∈ Icc (-sys.r) 0 := ⟨by linarith [hs.1, hd.2], by linarith [hs.2]⟩
    have hval := segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc ht) hs_Icc
    rw [hzero (s - t) hs_tr, coord_of_le _ (Nat.zero_le N), add_sub_cancel] at hval
    exact hval.symm
  refine ⟨hx0, fun i ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    exact hx0 t ⟨by linarith [hd.1], le_rfl⟩
  · have hk : i.val ∈ Icc 1 N := ⟨hipos, Nat.le_of_lt_succ i.isLt⟩
    have hk_tr : (i.val : ℝ) ∈ truncKSet (-sys.delay t) N := by
      rw [truncKSet_def]; right; exact ⟨i.val, hk, rfl⟩
    have hval := segment_apply_nat hdelay.1 N (hx.continuousOn_Icc ht) hk
    rw [hzero (i.val : ℝ) hk_tr, coord_of_le _ hk.2] at hval
    exact hval.symm

private lemma trunc_zero_of_coords {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t : ℝ} (ht : t ∈ I)
    (hx0 : ∀ s ∈ Icc (sys.η t) t, x 0 s = 0) (hxi : ∀ i : Fin (N + 1), x i t = 0) :
    ∀ s ∈ truncKSet (-sys.delay t) N,
      extendByZero sys.r N (segment sys.r N x t) s = 0 := by
  have hd := hdelay.2.2.2 t
  rw [CyclicDDE.delay_def] at hd
  intro s hs
  rw [truncKSet_def] at hs
  rcases hs with hsIcc | ⟨k, hk, rfl⟩
  · rw [CyclicDDE.delay_def] at hsIcc
    have hs_r : s ∈ Icc (-sys.r) 0 := ⟨by linarith [hsIcc.1, hd.2], hsIcc.2⟩
    rw [segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc ht) hs_r,
      coord_of_le _ (Nat.zero_le N)]
    exact hx0 (t + s) ⟨by linarith [hsIcc.1], by linarith [hsIcc.2]⟩
  · rw [segment_apply_nat hdelay.1 N (hx.continuousOn_Icc ht) hk, coord_of_le _ hk.2]
    exact hxi ⟨k, Nat.lt_succ_of_le hk.2⟩

private lemma rescaled_zero_iff {N : ℕ} (sys : CyclicDDE N) (J : Set ℝ)
    (x : Fin (N + 1) → ℝ → ℝ) (t₀ : ℝ) (i : Fin (N + 1)) (s : ℝ) :
    rescaledSol sys J x t₀ i s = 0 ↔ x i s = 0 := by
  have hpos := expRescaleFactor_pos sys J x t₀ i s
  change expRescaleFactor sys J x t₀ i s * x i s = 0 ↔ x i s = 0
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hpos.ne', fun h ↦ by rw [h, mul_zero]⟩

private lemma zero_coords_and_eta_of_Icc_zero {N : ℕ} {sys : CyclicDDE N} {a b u : ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} {t₀ : ℝ}
    (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback) (hdelay : sys.IsValidDelay)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a b) x t₀) (Icc a b) y)
    (hau : a ≤ u) (hub : u < b) (hy0 : ∀ w ∈ Icc u b, y 0 w = 0) :
    (∀ i : Fin (N + 1), ∀ w ∈ Icc u b, y i w = 0) ∧
      ∀ w ∈ Icc (sys.η u) (sys.η b), y 0 w = 0 := by
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc_left hau
  have h_all : ∀ (k : ℕ) (hk : k ≤ N), ∀ w ∈ Icc u b, y ⟨k, Nat.lt_succ_of_le hk⟩ w = 0 := by
    intro k
    induction k with
    | zero => intro _ w hw; exact hy0 w hw
    | succ k ih =>
      intro hk w hw
      have hk_lt : k < N := by omega
      have hconst0 : ∀ z ∈ Icc u b, y ⟨k, by omega⟩ z = 0 := ih (by omega)
      have hd_zero : HasDerivWithinAt (y ⟨k, by omega⟩) 0 (Icc u b) w :=
        (hasDerivWithinAt_const w (Icc u b) (0 : ℝ)).congr hconst0 (hconst0 w hw)
      have hd_ode := (hy.hasDerivWithinAt ⟨k, by omega⟩ w (hsub hw)).mono hsub
      have heq := (hd_ode.derivWithin (uniqueDiffOn_Icc hub w hw)).symm.trans
        (hd_zero.derivWithin (uniqueDiffOn_Icc hub w hw))
      change rescaledCoeffC sys (Icc a b) x t₀ ⟨k, by omega⟩ w *
          nextCoord N sys.η y k w = 0 at heq
      rw [nextCoord_of_lt _ _ hk_lt, coord_of_le _ hk] at heq
      exact (mul_eq_zero.mp heq).resolve_left
        (rescaledCoeffC_pos sys (Icc a b) hf1 hf2 x t₀ hk_lt w).ne'
  have h_coords : ∀ i : Fin (N + 1), ∀ w ∈ Icc u b, y i w = 0 := fun i w hw ↦
    h_all i.val (Nat.le_of_lt_succ i.isLt) w hw
  have hη_zero : ∀ w ∈ Icc u b, y 0 (sys.η w) = 0 := by
    intro w hw
    have hconstN : ∀ z ∈ Icc u b, y (Fin.last N) z = 0 := h_coords (Fin.last N)
    have hd_zero : HasDerivWithinAt (y (Fin.last N)) 0 (Icc u b) w :=
      (hasDerivWithinAt_const w (Icc u b) (0 : ℝ)).congr hconstN (hconstN w hw)
    have hd_ode := (hy.hasDerivWithinAt (Fin.last N) w (hsub hw)).mono hsub
    have heq := (hd_ode.derivWithin (uniqueDiffOn_Icc hub w hw)).symm.trans
      (hd_zero.derivWithin (uniqueDiffOn_Icc hub w hw))
    change rescaledCoeffC sys (Icc a b) x t₀ (Fin.last N) w *
        nextCoord N sys.η y N w = 0 at heq
    rw [nextCoord_last, coord_of_le _ (Nat.zero_le N)] at heq
    have hc_ne : rescaledCoeffC sys (Icc a b) x t₀ (Fin.last N) w ≠ 0 := by
      intro hc0
      have hpos := delta_mul_rescaledCoeffC_pos sys (Icc a b) hf1 hf2 x t₀ w
      rw [hc0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    exact (mul_eq_zero.mp heq).resolve_left hc_ne
  refine ⟨h_coords, fun z hz ↦ ?_⟩
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hub.le hdelay.2.1.continuousOn hz
  rw [← hw_eq]
  exact hη_zero w hw_mem

end ZeroInvarianceHelpers

section ZeroInvarianceTheorems

/-- Forward invariance of vanishing on the active delay domain $\mathbb{K}_{-\tau(t)}$: if
$x_{t_0}$ vanishes identically on $[-\tau(t_0), 0] \cup \{1, \dots, N\}$, then $x^0$ vanishes on
$[\eta(t_0), t]$, every coordinate $x^i$ vanishes on $[t_0, t]$, and $x_t$ vanishes on
$\mathbb{K}_{-\tau(t)}$ for all $t \in I$ with $t_0 \le t$. -/
theorem trunc_zero_forward_of_isSolOn {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (ht₀t : t₀ ≤ t)
    (hzero : ∀ s ∈ truncKSet (-sys.delay t₀) N,
      extendByZero sys.r N (segment sys.r N x t₀) s = 0) :
    (∀ s ∈ Icc (sys.η t₀) t, x 0 s = 0) ∧
    (∀ i : Fin (N + 1), ∀ s ∈ Icc t₀ t, x i s = 0) ∧
    (∀ s ∈ truncKSet (-sys.delay t) N,
      extendByZero sys.r N (segment sys.r N x t) s = 0) := by
  obtain ⟨hx0_init, hxi_init⟩ := trunc_zero_extract hdelay hx ht₀ hzero
  rcases eq_or_lt_of_le ht₀t with rfl | hlt
  · refine ⟨hx0_init, fun i s hs ↦ ?_, hzero⟩
    have hst : s = t₀ := le_antisymm hs.2 hs.1
    rw [hst]; exact hxi_init i
  · let J := Icc t₀ t
    have hxJ : IsSolOn sys J x := isSolOn_Icc_of_ordConnected hx ht₀ ht hlt
    let y := rescaledSol sys J x t₀
    have hyJ : IsSolOn (linearizedCyclicDDE sys J x t₀) J y :=
      linearReduction_isSolOn hf1 hf2 hdelay hxJ (leftClosed_Icc hlt.le) (left_mem_Icc.mpr hlt.le)
    have hy0_init : ∀ s ∈ Icc (sys.η t₀) t₀, y 0 s = 0 := fun s hs ↦
      (rescaled_zero_iff sys J x t₀ 0 s).mpr (hx0_init s hs)
    have hyi_init : ∀ i : Fin (N + 1), y i t₀ = 0 := fun i ↦
      (rescaled_zero_iff sys J x t₀ i t₀).mpr (hxi_init i)
    obtain ⟨w_min, _, hw_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨t₀, left_mem_Icc.mpr hlt.le⟩ (continuous_id.sub hdelay.2.1).continuousOn
    set τmin := sys.delay w_min
    have hτmin_pos : 0 < τmin := (hdelay.2.2.2 w_min).1
    have hτmin_le : ∀ u ∈ Icc t₀ t, τmin ≤ sys.delay u := fun u hu ↦ hw_min hu
    have hstep : ∀ m : ℕ, ∀ s ∈ Icc t₀ t, s ≤ t₀ + (m : ℝ) * τmin →
        (∀ w ∈ Icc (sys.η t₀) s, y 0 w = 0) ∧ (∀ i : Fin (N + 1), ∀ w ∈ Icc t₀ s, y i w = 0) := by
      intro m
      induction m with
      | zero =>
        intro s hs hle
        simp only [Nat.cast_zero, zero_mul, add_zero] at hle
        have hst₀ : s = t₀ := le_antisymm hle hs.1
        subst hst₀
        refine ⟨hy0_init, fun i w hw ↦ ?_⟩
        rw [le_antisymm hw.2 hw.1]; exact hyi_init i
      | succ m ih =>
        intro s hs hle
        set a := min t (t₀ + (m : ℝ) * τmin)
        have ha_mem : a ∈ Icc t₀ t :=
          ⟨le_min hlt.le (by nlinarith [Nat.cast_nonneg (α := ℝ) m]), min_le_left _ _⟩
        have ha_le : a ≤ t₀ + (m : ℝ) * τmin := min_le_right _ _
        obtain ⟨iha0, ihai⟩ := ih a ha_mem ha_le
        rcases le_or_gt s a with hsa | has
        · exact ih s hs (hsa.trans ha_le)
        · have ha_eq : a = t₀ + (m : ℝ) * τmin := by
            have : t₀ + (m : ℝ) * τmin < t := by
              by_contra hge; push Not at hge
              have : a = t := min_eq_left hge
              linarith [hs.2]
            exact min_eq_right this.le
          have hsub_as : Icc a s ⊆ Icc t₀ t := Icc_subset_Icc ha_mem.1 hs.2
          have hyN_zero : ∀ u ∈ Icc a s, y (Fin.last N) u = 0 := by
            refine fun u hu ↦ eq_zero_of_start_zero_and_nextCoord_eq_zero hyJ has hsub_as
              (Fin.last N) (ihai (Fin.last N) a (right_mem_Icc.mpr ha_mem.1))
              (fun w hw ↦ ?_) u hu
            rw [Fin.val_last, nextCoord_last, coord_of_le _ (Nat.zero_le N)]
            have hτw := hτmin_le w (hsub_as hw)
            rw [CyclicDDE.delay_def] at hτw
            have hη_ge : sys.η t₀ ≤ sys.η w := hdelay.2.2.1.monotone (hsub_as hw).1
            have hη_le : sys.η w ≤ a := by
              have hw_le : w ≤ t₀ + ((m + 1 : ℕ) : ℝ) * τmin := hw.2.trans hle
              push_cast at hw_le
              linarith
            exact iha0 (sys.η w) ⟨hη_ge, hη_le⟩
          have hy_down : ∀ d : ℕ, d ≤ N → ∀ u ∈ Icc a s, y ⟨N - d, by omega⟩ u = 0 := by
            intro d
            induction d with
            | zero => intro _ u hu; simpa [Fin.last] using hyN_zero u hu
            | succ d ihd =>
              intro hdN u hu
              have hltN : N - (d + 1) < N := by omega
              refine eq_zero_of_start_zero_and_nextCoord_eq_zero hyJ has hsub_as
                ⟨N - (d + 1), by omega⟩ (ihai _ a (right_mem_Icc.mpr ha_mem.1))
                (fun w hw ↦ ?_) u hu
              rw [nextCoord_of_lt _ _ hltN, coord_of_le _ (by omega)]
              have hidx : (⟨N - (d + 1) + 1, by omega⟩ : Fin (N + 1)) = ⟨N - d, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx]; exact ihd (by omega) w hw
          refine ⟨fun w hw ↦ ?_, fun i w hw ↦ ?_⟩
          · rcases le_or_gt w a with hwa | haw
            · exact iha0 w ⟨hw.1, hwa⟩
            · simpa using hy_down N le_rfl w ⟨haw.le, hw.2⟩
          · rcases le_or_gt w a with hwa | haw
            · exact ihai i w ⟨hw.1, hwa⟩
            · have hidx : i = ⟨N - (N - i.val), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx]
              exact hy_down (N - i.val) (Nat.sub_le N i.val) w ⟨haw.le, hw.2⟩
    obtain ⟨m, hm⟩ := exists_nat_gt ((t - t₀) / τmin)
    have htm : t ≤ t₀ + (m : ℝ) * τmin := by rw [div_lt_iff₀ hτmin_pos] at hm; linarith
    obtain ⟨hy0_all, hyi_all⟩ := hstep m t (right_mem_Icc.mpr hlt.le) htm
    have hx0_all : ∀ s ∈ Icc (sys.η t₀) t, x 0 s = 0 := fun s hs ↦
      (rescaled_zero_iff sys J x t₀ 0 s).mp (hy0_all s hs)
    have hxi_all : ∀ i : Fin (N + 1), ∀ s ∈ Icc t₀ t, x i s = 0 := fun i s hs ↦
      (rescaled_zero_iff sys J x t₀ i s).mp (hyi_all i s hs)
    refine ⟨hx0_all, hxi_all, trunc_zero_of_coords hdelay hx ht
      (fun s hs ↦ hx0_all s ⟨(hdelay.2.2.1.monotone hlt.le).trans hs.1, hs.2⟩)
      (fun i ↦ hxi_all i t (right_mem_Icc.mpr hlt.le))⟩

/-- Backward invariance of vanishing on the active delay domain $\mathbb{K}_{-\tau(t)}$: if
$x_{t_0}$ vanishes identically on $[-\tau(t_0), 0] \cup \{1, \dots, N\}$, then for every
$t \in I$ with $t \le t_0$, every coordinate $x^i$ vanishes on $[t, t_0]$, $x^0$ vanishes on
$[\eta(t), t_0]$, and $x_t$ vanishes on $\mathbb{K}_{-\tau(t)}$. -/
theorem trunc_zero_backward_of_isSolOn {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) (htt₀ : t ≤ t₀)
    (hzero : ∀ s ∈ truncKSet (-sys.delay t₀) N,
      extendByZero sys.r N (segment sys.r N x t₀) s = 0) :
    (∀ i : Fin (N + 1), ∀ s ∈ Icc t t₀, x i s = 0) ∧
    (∀ s ∈ Icc (sys.η t) t₀, x 0 s = 0) ∧
    (∀ s ∈ truncKSet (-sys.delay t) N,
      extendByZero sys.r N (segment sys.r N x t) s = 0) := by
  obtain ⟨hx0_init, hxi_init⟩ := trunc_zero_extract hdelay hx ht₀ hzero
  rcases eq_or_lt_of_le htt₀ with rfl | hlt
  · refine ⟨fun i s hs ↦ ?_, hx0_init, hzero⟩
    rw [le_antisymm hs.2 hs.1]; exact hxi_init i
  · let J := Icc t t₀
    have hxJ : IsSolOn sys J x := isSolOn_Icc_of_ordConnected hx ht ht₀ hlt
    let y := rescaledSol sys J x t₀
    have hyJ : IsSolOn (linearizedCyclicDDE sys J x t₀) J y :=
      linearReduction_isSolOn hf1 hf2 hdelay hxJ (leftClosed_Icc hlt.le) (right_mem_Icc.mpr hlt.le)
    have hy0_init : ∀ s ∈ Icc (sys.η t₀) t₀, y 0 s = 0 := fun s hs ↦
      (rescaled_zero_iff sys J x t₀ 0 s).mpr (hx0_init s hs)
    obtain ⟨w_min, _, hw_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨t, left_mem_Icc.mpr hlt.le⟩ (continuous_id.sub hdelay.2.1).continuousOn
    set τmin := sys.delay w_min
    have hτmin_pos : 0 < τmin := (hdelay.2.2.2 w_min).1
    have hτmin_le : ∀ u ∈ Icc t t₀, τmin ≤ sys.delay u := fun u hu ↦ hw_min hu
    have hback : ∀ m : ℕ,
        ∀ w ∈ Icc (max t (t₀ - ((m + 1 : ℕ) : ℝ) * τmin)) t₀, y 0 w = 0 := by
      intro m
      induction m with
      | zero =>
        intro w hw
        have hτt₀ := hτmin_le t₀ (right_mem_Icc.mpr hlt.le)
        rw [CyclicDDE.delay_def] at hτt₀
        have hw_ge : sys.η t₀ ≤ w := by
          have h1 : t₀ - ((0 + 1 : ℕ) : ℝ) * τmin ≤ w := (le_max_right _ _).trans hw.1
          simp only [zero_add, Nat.cast_one, one_mul] at h1
          linarith
        exact hy0_init w ⟨hw_ge, hw.2⟩
      | succ m ih =>
        set u := max t (t₀ - ((m + 1 : ℕ) : ℝ) * τmin)
        have hu_mem : u ∈ Icc t t₀ := ⟨le_max_left _ _, max_le hlt.le (by
          have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * τmin := by positivity
          linarith)⟩
        have hu_lt : u < t₀ := max_lt hlt (by
          have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * τmin := by positivity
          linarith)
        obtain ⟨_, hη_zero⟩ := zero_coords_and_eta_of_Icc_zero hf1 hf2 hdelay hyJ hu_mem.1 hu_lt ih
        intro w hw
        rcases le_or_gt u w with huw | hwu
        · exact ih w ⟨huw, hw.2⟩
        · rcases le_or_gt (sys.η t₀) w with hηt₀w | hwηt₀
          · exact hy0_init w ⟨hηt₀w, hw.2⟩
          · refine hη_zero w ⟨?_, hwηt₀.le⟩
            have hτu := hτmin_le u hu_mem
            rw [CyclicDDE.delay_def] at hτu
            have hw1 : t₀ - ((m + 2 : ℕ) : ℝ) * τmin ≤ w := (le_max_right _ _).trans hw.1
            have hu_le : t₀ - ((m + 1 : ℕ) : ℝ) * τmin ≤ u := le_max_right _ _
            rcases eq_or_lt_of_le (le_max_left t (t₀ - ((m + 1 : ℕ) : ℝ) * τmin)) with htu | htu
            · exfalso; linarith [(le_max_left t (t₀ - ((m + 2 : ℕ) : ℝ) * τmin)).trans hw.1]
            · have hu_eq : u = t₀ - ((m + 1 : ℕ) : ℝ) * τmin :=
                max_eq_right (by
                  by_contra hgt; push Not at hgt; exact htu.ne (max_eq_left hgt.le).symm)
              push_cast at hw1 hu_eq ⊢
              linarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((t₀ - t) / τmin)
    have htm : t₀ - ((m + 1 : ℕ) : ℝ) * τmin ≤ t := by
      rw [div_lt_iff₀ hτmin_pos] at hm
      push_cast; linarith
    have hy0_Icc : ∀ w ∈ Icc t t₀, y 0 w = 0 := fun w hw ↦
      hback m w ⟨max_le hw.1 (htm.trans hw.1), hw.2⟩
    obtain ⟨hyi_Icc, hy0_η⟩ :=
      zero_coords_and_eta_of_Icc_zero hf1 hf2 hdelay hyJ le_rfl hlt hy0_Icc
    have hxi_all : ∀ i : Fin (N + 1), ∀ s ∈ Icc t t₀, x i s = 0 := fun i s hs ↦
      (rescaled_zero_iff sys J x t₀ i s).mp (hyi_Icc i s hs)
    have hx0_all : ∀ s ∈ Icc (sys.η t) t₀, x 0 s = 0 := by
      intro s hs
      rcases le_or_gt (sys.η t₀) s with hge | hlt'
      · exact hx0_init s ⟨hge, hs.2⟩
      · exact (rescaled_zero_iff sys J x t₀ 0 s).mp (hy0_η s ⟨hs.1, hlt'.le⟩)
    refine ⟨hxi_all, hx0_all, trunc_zero_of_coords hdelay hx ht
      (fun s hs ↦ hx0_all s ⟨hs.1, hs.2.trans hlt.le⟩)
      (fun i ↦ hxi_all i t (left_mem_Icc.mpr hlt.le))⟩

/-- If $t, t - r \in I$ and $x_t$ vanishes on the active delay domain $\mathbb{K}_{-\tau(t)}$,
then $x_t = 0$ in $\mathcal{C}_{\mathbb{K}}$. -/
theorem segment_eq_zero_of_trunc_zero_and_hist {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t : ℝ} (ht : t ∈ I) (htr : t - sys.r ∈ I)
    (hzero : ∀ s ∈ truncKSet (-sys.delay t) N,
      extendByZero sys.r N (segment sys.r N x t) s = 0) :
    segment sys.r N x t = 0 := by
  obtain ⟨hxi_all, _, _⟩ := trunc_zero_backward_of_isSolOn hf1 hf2 hdelay hx htr ht
    (by linarith [hdelay.1]) hzero
  ext ⟨s, hsK⟩
  simp only [ContinuousMap.zero_apply]
  have hzero_ext : extendByZero sys.r N (segment sys.r N x t) s = 0 := by
    rcases hsK with hsIcc | ⟨k, hk, rfl⟩
    · rw [segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc ht) hsIcc,
        coord_of_le _ (Nat.zero_le N)]
      exact hxi_all 0 (t + s) ⟨by linarith [hsIcc.1], by linarith [hsIcc.2]⟩
    · rw [segment_apply_nat hdelay.1 N (hx.continuousOn_Icc ht) hk, coord_of_le _ hk.2]
      exact hxi_all ⟨k, Nat.lt_succ_of_le hk.2⟩ t ⟨by linarith [hdelay.1], le_rfl⟩
  rwa [extendByZero_of_mem _ hsK] at hzero_ext

/-- Contrapositive helper: if $t, t - r \in I$ and $x_t \ne 0 \in \mathcal{C}_{\mathbb{K}}$, then
$x_t$ does not vanish identically on the active delay domain $\mathbb{K}_{-\tau(t)}$. -/
theorem exists_ne_zero_on_truncKSet_of_segment_ne_zero_of_hist {N : ℕ} {sys : CyclicDDE N}
    {I : Set ℝ} {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t : ℝ} (ht : t ∈ I) (htr : t - sys.r ∈ I) (hne : segment sys.r N x t ≠ 0) :
    ∃ s ∈ truncKSet (-sys.delay t) N,
      extendByZero sys.r N (segment sys.r N x t) s ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hne (segment_eq_zero_of_trunc_zero_and_hist hf1 hf2 hdelay hx ht htr hall)

/-- Lemma 2.2(iii) ( `\ref{0-is-invariant}`, sharp two-sided form on active
domains): if $x_{t_0} = 0 \in \mathcal{C}_{\mathbb{K}}$ for some $t_0 \in I$, then for every
$t \in I$, $x(t) = 0 \in \mathbb{R}^{N+1}$ and $x_t$ vanishes on $\mathbb{K}_{-\tau(t)}$. -/
theorem zero_invariant_trunc_of_isSolOn {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hx₀ : segment sys.r N x t₀ = 0)
    {t : ℝ} (ht : t ∈ I) :
    (∀ i : Fin (N + 1), x i t = 0) ∧
    (∀ s ∈ truncKSet (-sys.delay t) N,
      extendByZero sys.r N (segment sys.r N x t) s = 0) := by
  have hzero₀ : ∀ s ∈ truncKSet (-sys.delay t₀) N,
      extendByZero sys.r N (segment sys.r N x t₀) s = 0 := fun s _ ↦ by
    rw [hx₀, extendByZero_zero]
  rcases le_total t₀ t with hle | hle
  · obtain ⟨_, hxi, htr⟩ := trunc_zero_forward_of_isSolOn hf1 hf2 hdelay hx ht₀ ht hle hzero₀
    exact ⟨fun i ↦ hxi i t (right_mem_Icc.mpr hle), htr⟩
  · obtain ⟨hxi, _, htr⟩ := trunc_zero_backward_of_isSolOn hf1 hf2 hdelay hx ht ht₀ hle hzero₀
    exact ⟨fun i ↦ hxi i t (left_mem_Icc.mpr hle), htr⟩

/-- Lemma 2.2(iii) ( `\ref{0-is-invariant}`, full segment form): if
$x_{t_0} = 0 \in \mathcal{C}_{\mathbb{K}}$ for some $t_0 \in I$, then $x_t = 0 \in
\mathcal{C}_{\mathbb{K}}$ for every $t \in I$ satisfying either $t_0 \le t$ or $t - r \in I$. -/
theorem zero_invariant_segment_of_hist {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hx₀ : segment sys.r N x t₀ = 0)
    {t : ℝ} (ht : t ∈ I) (hside : t₀ ≤ t ∨ t - sys.r ∈ I) :
    segment sys.r N x t = 0 := by
  rcases hside with hle | htr
  · exact linearReduction_zero_invariant hf1 hf2 hdelay hx ht₀ hx₀ ht hle
  · exact segment_eq_zero_of_trunc_zero_and_hist hf1 hf2 hdelay hx ht htr
      (zero_invariant_trunc_of_isSolOn hf1 hf2 hdelay hx ht₀ hx₀ ht).2

end ZeroInvarianceTheorems

end Papers.arxiv_2502_03648
