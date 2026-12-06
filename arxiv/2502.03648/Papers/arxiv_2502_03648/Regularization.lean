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
public import Papers.arxiv_2502_03648.DroppingCases
public import Papers.arxiv_2502_03648.Dropping

import Papers.arxiv_2502_03648.LinearDynamicsHelpers

/-!
# Regularization of Solutions Along Constant Plateaus of $V$

Formalizes Theorem 3.5 of Balázs and Garab
(`arXiv:2502.03648`) for all dimensions $N \ge 0$, together with its eventual regularization
corollary for solutions with finite initial Lyapunov value.

## Main declarations

- `regularize_of_lyapunovVAt_eq_iter3`: Theorem 3.5: if $x$
  solves `\eqref{eq:x_unidir}` on $I$, $t, t - r, \eta^3(t) \in I$, $x_t \ne 0$, and
  $V(x_{\eta^3(t)}, -\tau(\eta^3(t))) = V(x_t, -\tau(t)) < \infty$, then
  $x_t \in \mathcal{R}_{-\tau(t)}$.
- `eventually_mem_regularSet_of_lyapunovVAt_lt_top`: eventual regularization corollary (Section 3.1,
  remark preceding Theorem 3.5): a nontrivial solution on $[t_0, \infty)$ with
  $V(x_{t_0}, -\tau(t_0)) < \infty$ satisfies $x_t \in \mathcal{R}_{-\tau(t)}$ for all sufficiently
  large $t$.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 3.1, Theorem 3.5:
    `regularize_of_lyapunovVAt_eq_iter3`.
  - Section 3.1, remark preceding Theorem 3.5 (L555):
    `eventually_mem_regularSet_of_lyapunovVAt_lt_top`.

## Formalization Notes

- As documented in `README.md#formalization-notes` and proved in
  `Papers/arxiv_2502_03648/ErrataCounterexamples.lean`, when $\tau(t) < r$ and $t - r \notin I$,
  the literal statement of Theorem 3.5 without $t - r \in I$ fails in two independent ways ($x_t$
  may vanish on $[-\tau(t), 0] \cup \{1, \dots, N\}$ or fail to be $C^1$ on $[-r, -\tau(t))$).
  Adding the sharp history-domain hypothesis $t - r \in I$ restores the full theorem for all
  $N \ge 0$.
-/

public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

section Helpers

private lemma eta_iter3_lt {N : ℕ} {sys : CyclicDDE N} (hdelay : sys.IsValidDelay) (t : ℝ) :
    sys.η^[3] t < sys.η^[2] t ∧ sys.η^[2] t < sys.η t ∧ sys.η t < t := by
  obtain ⟨h1, h2, _, _, _⟩ := eta_iter2_bounds hdelay t
  have h3 : sys.η^[3] t < sys.η^[2] t := by
    have hd := hdelay.2.2.2 (sys.η^[2] t)
    rw [CyclicDDE.delay_def] at hd
    change sys.η (sys.η^[2] t) < sys.η^[2] t
    linarith [hd.1]
  exact ⟨h3, h2, h1⟩

private lemma isC1Segment_and_segDeriv_of_rescaled {N : ℕ} {sys : CyclicDDE N} {a t : ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a t) x t) (Icc a t)
      (rescaledSol sys (Icc a t) x t))
    (ha_tr : a ≤ t - sys.r) :
    let J := Icc a t
    let y := rescaledSol sys J x t
    IsC1Segment sys.r N (segment sys.r N y t) ∧
    ∀ s ∈ Icc (-sys.r) 0,
      segDeriv sys.r N (segment sys.r N y t) s =
        rescaledCoeffC sys J x t 0 (t + s) * nextCoord N sys.η y 0 (t + s) := by
  intro J y
  have ht_mem : t ∈ J := right_mem_Icc.mpr (by linarith [hdelay.1])
  have hsub : Icc (t - sys.r) t ⊆ J := Icc_subset_Icc_left ha_tr
  have hmaps : MapsTo (fun u : ℝ ↦ t + u) (Icc (-sys.r) 0) J := fun u hu ↦
    hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcongr : EqOn (extendByZero sys.r N (segment sys.r N y t)) (fun u ↦ y 0 (t + u))
      (Icc (-sys.r) 0) := fun u hu ↦ by
    rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht_mem) hu,
      coord_of_le _ (Nat.zero_le N)]
    rfl
  have hc1 : IsC1Segment sys.r N (segment sys.r N y t) := by
    rw [isC1Segment_def]
    have hcomp : ContDiffOn ℝ 1 (fun u ↦ y 0 (t + u)) (Icc (-sys.r) 0) :=
      (hy.contDiffOn_coord 0).comp (contDiff_const.add contDiff_id).contDiffOn hmaps
    exact hcomp.congr hcongr
  refine ⟨hc1, fun s hs ↦ ?_⟩
  have hd_y := hy.hasDerivWithinAt 0 (t + s) (hmaps hs)
  change HasDerivWithinAt (y 0)
    (rescaledCoeffC sys J x t 0 (t + s) * nextCoord N sys.η y 0 (t + s)) J (t + s) at hd_y
  have hd_shift : HasDerivWithinAt (fun u : ℝ ↦ t + u) 1 (Icc (-sys.r) 0) s :=
    (hasDerivWithinAt_id s (Icc (-sys.r) 0)).const_add t
  have hd_comp : HasDerivWithinAt (fun u ↦ y 0 (t + u))
      (rescaledCoeffC sys J x t 0 (t + s) * nextCoord N sys.η y 0 (t + s)) (Icc (-sys.r) 0) s := by
    have h := hd_y.comp s hd_shift hmaps
    rwa [mul_one] at h
  have hd_ext : HasDerivWithinAt (extendByZero sys.r N (segment sys.r N y t))
      (rescaledCoeffC sys J x t 0 (t + s) * nextCoord N sys.η y 0 (t + s)) (Icc (-sys.r) 0) s :=
    hd_comp.congr hcongr (hcongr hs)
  rw [segDeriv_def]
  exact hd_ext.derivWithin (uniqueDiffOn_Icc (by linarith [hdelay.1]) s hs)

private lemma eventually_left_pos_of_continuousOn {g : ℝ → ℝ} {a t σ : ℝ}
    (hat : a < t) (hg : ContinuousOn g (Icc a t)) (hpos : 0 < σ * g t) :
    ∃ δ > 0, a < t - δ ∧ ∀ u ∈ Icc (t - δ) t, 0 < σ * g u := by
  have hev := ((continuousOn_const.mul hg) t (right_mem_Icc.mpr hat.le)).tendsto.eventually
    (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ', hδ'_pos, hδ'_spec⟩ := hev
  let δ := min (δ' / 2) ((t - a) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ'_pos) (half_pos (sub_pos.mpr hat))
  have hδ_gt : a < t - δ := by
    have h1 : δ ≤ (t - a) / 2 := min_le_right _ _
    linarith [half_lt_self (sub_pos.mpr hat)]
  refine ⟨δ, hδ_pos, hδ_gt, fun u hu ↦ hδ'_spec ?_ ⟨hδ_gt.le.trans hu.1, hu.2⟩⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
  have h1 : δ ≤ δ' / 2 := min_le_left _ _
  linarith [hu.1, half_lt_self hδ'_pos]

end Helpers

section MainTheorems

/-- Theorem 3.5: if $x$ is a solution of `\eqref{eq:x_unidir}`
on $I$, $t, t - r, \eta^3(t) \in I$, $x_t \ne 0$, and
$V(x_{\eta^3(t)}, -\tau(\eta^3(t))) = V(x_t, -\tau(t)) < \infty$, then
$x_t \in \mathcal{R}_{-\tau(t)}$. -/
theorem regularize_of_lyapunovVAt_eq_iter3 {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t : ℝ} (ht : t ∈ I) (htr : t - sys.r ∈ I) (hη3 : sys.η^[3] t ∈ I)
    (hxne : segment sys.r N x t ≠ 0)
    (hfin : lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) < ⊤)
    (heq : lyapunovVAt sys.δ sys.r N (segment sys.r N x (sys.η^[3] t))
        (-sys.delay (sys.η^[3] t)) =
      lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t)) :
    segment sys.r N x t ∈ RegularSet sys.δ sys.r N (-sys.delay t) := by
  obtain ⟨hη3_lt_η2, hη2_lt_η, hη_lt_t⟩ := eta_iter3_lt hdelay t
  have hη3_lt_t : sys.η^[3] t < t := hη3_lt_η2.trans (hη2_lt_η.trans hη_lt_t)
  have htr_lt_t : t - sys.r < t := by linarith [hdelay.1]
  let a := min (t - sys.r) (sys.η^[3] t)
  have ha_mem_I : a ∈ I := by
    dsimp only [a]
    rcases min_choice (t - sys.r) (sys.η^[3] t) with h | h <;> rw [h] <;> assumption
  have ha_lt_t : a < t := min_lt_iff.mpr (Or.inl htr_lt_t)
  let J := Icc a t
  have hxJ : IsSolOn sys J x := isSolOn_Icc_of_ordConnected hx ha_mem_I ht ha_lt_t
  have htr_J : t - sys.r ∈ J := ⟨min_le_left _ _, htr_lt_t.le⟩
  have hη3_J : sys.η^[3] t ∈ J := ⟨min_le_right _ _, hη3_lt_t.le⟩
  have hη2_J : sys.η^[2] t ∈ J :=
    ⟨(min_le_right _ _).trans hη3_lt_η2.le, (hη2_lt_η.trans hη_lt_t).le⟩
  have hη_J : sys.η t ∈ J :=
    ⟨(min_le_right _ _).trans (hη3_lt_η2.trans hη2_lt_η).le, hη_lt_t.le⟩
  have ht_J : t ∈ J := right_mem_Icc.mpr ha_lt_t.le
  let y := rescaledSol sys J x t
  let lsys := linearizedCyclicDDE sys J x t
  have hldelay : lsys.IsValidDelay := hdelay
  have hlfb : lsys.HasFeedback := linearizedCyclicDDE_hasFeedback sys J hf1 hf2 x t
  have hy : IsSolOn lsys J y :=
    linearReduction_isSolOn hf1 hf2 hdelay hxJ (leftClosed_Icc ha_lt_t.le) ht_J
  have hJ3_sub : Icc (sys.η^[3] t) t ⊆ J := Icc_subset_Icc_left (min_le_right _ _)
  have hy3 : IsSolOn lsys (Icc (sys.η^[3] t) t) y :=
    isSolOn_Icc_of_ordConnected hy hη3_J ht_J hη3_lt_t
  -- Reduce to showing y_t ∈ R_{-τ(t)} via Lemma 2.2(v):
  refine linearReduction_mem_regularSet hf1 hdelay hxJ (leftClosed_Icc ha_lt_t.le) ht_J ht_J ?_
  -- Basic facts about V along x and y on J:
  have hV_eq : ∀ s ∈ J,
      lyapunovVAt sys.δ sys.r N (segment sys.r N x s) (-sys.delay s) =
        lyapunovVAt sys.δ sys.r N (segment sys.r N y s) (-sys.delay s) := fun s hs ↦
    (linearReduction_signChanges_and_lyapunovV_eq hf1 hdelay hxJ
      (leftClosed_Icc ha_lt_t.le) ht_J hs).2
  have hV_y_eq : lyapunovVAt sys.δ sys.r N (segment sys.r N y (sys.η^[3] t))
      (-sys.delay (sys.η^[3] t)) =
      lyapunovVAt sys.δ sys.r N (segment sys.r N y t) (-sys.delay t) := by
    rw [← hV_eq (sys.η^[3] t) hη3_J, ← hV_eq t ht_J, heq]
  have hV_y_anti : ∀ {u v : ℝ}, u ∈ J → v ∈ J → u ≤ v →
      lyapunovVAt sys.δ sys.r N (segment sys.r N y v) (-sys.delay v) ≤
        lyapunovVAt sys.δ sys.r N (segment sys.r N y u) (-sys.delay u) := fun hu hv huv ↦ by
    rw [← hV_eq _ hu, ← hV_eq _ hv]
    exact lyapunovVAt_antitone_along_sol hf1 hf2 hdelay hxJ hu hv huv
  have hsc_y_fin : signChangesAt sys.r N (segment sys.r N y t) (-sys.delay t) < ⊤ := by
    have hfin_y : lyapunovVAt sys.δ sys.r N (segment sys.r N y t) (-sys.delay t) < ⊤ := by
      rwa [← hV_eq t ht_J]
    rwa [lyapunovVAt_def, lyapunovV_lt_top_iff] at hfin_y
  -- Helper: any s ∈ (η^3(t), t) with V(y_t) < V(y_s) contradicts V(y_{η^3(t)}) = V(y_t):
  have hno_drop_left : ∀ s ∈ Ioo (sys.η^[3] t) t,
      ¬ (lyapunovVAt sys.δ sys.r N (segment sys.r N y t) (-sys.delay t) <
        lyapunovVAt sys.δ sys.r N (segment sys.r N y s) (-sys.delay s)) := fun s hs hlt ↦ by
    have hsJ : s ∈ J := hJ3_sub ⟨hs.1.le, hs.2.le⟩
    have hle := hV_y_anti hη3_J hsJ hs.1.le
    rw [hV_y_eq] at hle
    exact not_lt_of_ge hle hlt
  -- Non-vanishing of x_t on truncKSet (-τ(t)) N:
  have hxne_trunc : ∃ s ∈ truncKSet (-sys.delay t) N,
      extendByZero sys.r N (segment sys.r N x t) s ≠ 0 :=
    exists_ne_zero_on_truncKSet_of_segment_ne_zero_of_hist hf1 hf2 hdelay hxJ ht_J htr_J hxne
  -- Helper: zero of y^k(u) transfers to coord N x k u = 0 for u ∈ J:
  have hx_coord_of_y : ∀ {u : ℝ} (hu : u ∈ J) {k : ℕ} (hk : k ≤ N),
      y ⟨k, Nat.lt_succ_of_le hk⟩ u = 0 → coord N x k u = 0 := by
    intro u hu k hk hzk
    have hkK : (k : ℝ) ∈ KSet sys.r N := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact Or.inl ⟨by linarith [hdelay.1], by simp⟩
      · exact Or.inr ⟨k, ⟨hk_pos, hk⟩, rfl⟩
    obtain ⟨c, hc, heq_c⟩ :=
      linearReduction_segment_eq_factor_mul hdelay hxJ (leftClosed_Icc ha_lt_t.le) hf1 ht_J hu hkK
    have hyk : extendByZero sys.r N (segment sys.r N y u) (k : ℝ) =
        y ⟨k, Nat.lt_succ_of_le hk⟩ u := by
      have h := segment_apply_nat_all (sys := lsys) hldelay hy hu hk
      rwa [coord_of_le _ hk] at h
    have hxk : extendByZero sys.r N (segment sys.r N x u) (k : ℝ) = coord N x k u :=
      segment_apply_nat_all hdelay hxJ hu hk
    rw [hyk, hxk, hzk] at heq_c
    exact (mul_eq_zero.mp heq_c.symm).resolve_left hc.ne'
  have hx_eta_of_y : ∀ {u : ℝ} (hu : u ∈ J),
      y 0 (sys.η u) = 0 → coord N x 0 (sys.η u) = 0 := by
    intro u hu hz
    have hd_u := hdelay.2.2.2 u
    have hsK : -sys.delay u ∈ KSet sys.r N := Or.inl ⟨by linarith [hd_u.2], by linarith [hd_u.1]⟩
    obtain ⟨c, hc, heq_c⟩ :=
      linearReduction_segment_eq_factor_mul hdelay hxJ (leftClosed_Icc ha_lt_t.le) hf1 ht_J hu hsK
    have hyη : extendByZero sys.r N (segment sys.r N y u) (-sys.delay u) = y 0 (sys.η u) :=
      segment_apply_neg_delay (sys := lsys) hldelay hy hu
    have hxη : extendByZero sys.r N (segment sys.r N x u) (-sys.delay u) = x 0 (sys.η u) :=
      segment_apply_neg_delay hdelay hxJ hu
    rw [hyη, hxη, hz] at heq_c
    rw [coord_of_le _ (Nat.zero_le N)]
    exact (mul_eq_zero.mp heq_c.symm).resolve_left hc.ne'
  -- Helper: double zero of y at time u ∈ [η(t), t] contradicts V(x_{η^3(t)}) = V(x_t):
  have hno_double_zero : ∀ {u : ℝ} (hu : u ∈ Icc (sys.η t) t) {i : ℕ} (hi : i ≤ N),
      y ⟨i, Nat.lt_succ_of_le hi⟩ u = 0 → nextCoord N sys.η y i u = 0 → False := by
    intro u hu i hi hzi hzn
    have huJ : u ∈ J := ⟨(min_le_right _ _).trans
      ((hη3_lt_η2.trans hη2_lt_η).le.trans hu.1), hu.2⟩
    have hη2u_ge : sys.η^[3] t ≤ sys.η^[2] u := by
      have h1 : sys.η^[2] (sys.η t) ≤ sys.η^[2] u :=
        (hdelay.2.2.1.iterate 2).monotone hu.1
      simpa only [Function.iterate_succ_apply] using h1
    have hη2u_lt : sys.η^[2] u < u := (eta_iter2_bounds hdelay u).2.2.1
    have hη2u_J : sys.η^[2] u ∈ J :=
      ⟨(min_le_right _ _).trans hη2u_ge, hη2u_lt.le.trans hu.2⟩
    have hxne_u : ∃ s ∈ truncKSet (-sys.delay u) N,
        extendByZero sys.r N (segment sys.r N x u) s ≠ 0 := by
      by_contra hall0; push Not at hall0
      have hz_t := (trunc_zero_forward_of_isSolOn hf1 hf2 hdelay hxJ huJ ht_J hu.2 hall0).2.2
      obtain ⟨s, hs, hs_ne⟩ := hxne_trunc
      exact hs_ne (hz_t s hs)
    have hxzi : coord N x i u = 0 := hx_coord_of_y huJ hi hzi
    have hxzn : nextCoord N sys.η x i u = 0 := by
      by_cases hlt : i < N
      · rw [nextCoord_of_lt _ _ hlt] at hzn ⊢
        rw [coord_of_le _ (by omega)] at hzn
        exact hx_coord_of_y huJ (by omega) hzn
      · have hiN : i = N := by omega
        rw [hiN, nextCoord_last] at hzn ⊢
        rw [coord_of_le _ (Nat.zero_le N)] at hzn
        exact hx_eta_of_y huJ hzn
    rcases lyapunovVAt_strict_drop_of_double_zero hf1 hf2 hdelay hxJ huJ hη2u_J hxne_u
        hi hxzi hxzn with htop | hdrop
    · have hle := lyapunovVAt_antitone_along_sol hf1 hf2 hdelay hxJ hη3_J huJ
        ((hη3_lt_η2.trans hη2_lt_η).le.trans hu.1)
      rw [heq, htop] at hle
      exact not_lt_of_ge hle hfin
    · have hle1 := lyapunovVAt_antitone_along_sol hf1 hf2 hdelay hxJ huJ ht_J hu.2
      have hle2 := lyapunovVAt_antitone_along_sol hf1 hf2 hdelay hxJ hη3_J hη2u_J hη2u_ge
      rw [heq] at hle2
      exact not_lt_of_ge (hle1.trans (hdrop.le.trans hle2))
        (lt_of_le_of_lt hle1 (lt_of_lt_of_le hdrop hle2))
  -- Step 1: y_t ∈ C_K^1 and segDeriv formula on [-r, 0]:
  obtain ⟨hc1_y, hsegDeriv⟩ := isC1Segment_and_segDeriv_of_rescaled hdelay hy (min_le_left _ _)
  have hy_nat : ∀ {k : ℕ} (hk : k ≤ N),
      extendByZero sys.r N (segment sys.r N y t) (k : ℝ) = y ⟨k, Nat.lt_succ_of_le hk⟩ t := by
    intro k hk
    have h := segment_apply_nat_all (sys := lsys) hldelay hy ht_J hk
    rwa [coord_of_le _ hk] at h
  have hy_neg_delay : extendByZero sys.r N (segment sys.r N y t) (-sys.delay t) = y 0 (sys.η t) :=
    segment_apply_neg_delay (sys := lsys) hldelay hy ht_J
  have hc0_ne : ∀ u : ℝ, rescaledCoeffC sys J x t 0 u ≠ 0 := by
    intro u
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hpos := delta_mul_rescaledCoeffC_pos sys J hf1 hf2 x t u
      change 0 < sys.δ * rescaledCoeffC sys J x t 0 u at hpos
      intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    · exact (rescaledCoeffC_pos sys J hf1 hf2 x t (by change 0 < N; omega) u).ne'
  -- Step 2: y_t ∈ S*_{-τ(t)}:
  have hSStar : segment sys.r N y t ∈ SStar sys.r N (-sys.delay t) := by
    refine ⟨hc1_y, fun s hs hzero hderiv ↦ ?_⟩
    have hd_t := hdelay.2.2.2 t
    have hs_r : s ∈ Icc (-sys.r) 0 := ⟨by linarith [hs.1, hd_t.2], hs.2⟩
    have hts_Icc : t + s ∈ Icc (sys.η t) t := by
      rw [CyclicDDE.delay_def] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht_J) hs_r,
      coord_of_le _ (Nat.zero_le N)] at hzero
    rw [hsegDeriv s hs_r] at hderiv
    have hnext0 : nextCoord N sys.η y 0 (t + s) = 0 :=
      (mul_eq_zero.mp hderiv).resolve_left (hc0_ne (t + s))
    exact hno_double_zero hts_Icc (Nat.zero_le N) hzero hnext0
  -- Step 3: y_t ∈ S^0:
  have hSZero : segment sys.r N y t ∈ SZero sys.δ sys.r N (-sys.delay t) := by
    refine ⟨hc1_y, fun h0 ↦ ?_⟩
    have hd_t := hdelay.2.2.2 t
    have h0_Icc : (0 : ℝ) ∈ Icc (-sys.delay t) 0 := ⟨by linarith [hd_t.1], le_rfl⟩
    have h0_r : (0 : ℝ) ∈ Icc (-sys.r) 0 := ⟨by linarith [hdelay.1], le_rfl⟩
    have hd_ne : segDeriv sys.r N (segment sys.r N y t) 0 ≠ 0 := hSStar.2 0 h0_Icc h0
    have hd_eq : segDeriv sys.r N (segment sys.r N y t) 0 =
        rescaledCoeffC sys J x t 0 t * nextCoord N sys.η y 0 t := by
      simpa only [add_zero] using hsegDeriv 0 h0_r
    rw [hd_eq] at hd_ne ⊢
    by_cases hN : 1 ≤ N
    · simp only [hN, ↓reduceIte, one_mul]
      rw [nextCoord_of_lt _ _ (by omega : 0 < N), coord_of_le _ hN] at hd_ne ⊢
      have h1_eq : extendByZero sys.r N (segment sys.r N y t) 1 = y ⟨1, by omega⟩ t := by
        simpa using hy_nat hN
      rw [h1_eq]
      have hc_pos := rescaledCoeffC_pos sys J hf1 hf2 x t (i := 0) (by change 0 < N; omega) t
      have hy1_ne : y ⟨1, by omega⟩ t ≠ 0 := fun h ↦ hd_ne (by rw [h, mul_zero])
      have hid : rescaledCoeffC sys J x t 0 t * y ⟨1, by omega⟩ t * y ⟨1, by omega⟩ t =
          rescaledCoeffC sys J x t 0 t * y ⟨1, by omega⟩ t ^ 2 := by ring
      rw [hid]
      exact mul_pos hc_pos (sq_pos_of_ne_zero hy1_ne)
    · have hN0 : N = 0 := by omega
      subst hN0
      simp only [show ¬ 1 ≤ 0 by omega, ↓reduceIte]
      rw [nextCoord_last, coord_of_le _ le_rfl] at hd_ne ⊢
      rw [hy_neg_delay]
      have hc_pos := delta_mul_rescaledCoeffC_pos sys J hf1 hf2 x t t
      change 0 < sys.δ * rescaledCoeffC sys J x t 0 t at hc_pos
      have hyη_ne : y 0 (sys.η t) ≠ 0 := fun h ↦
        hd_ne (by change rescaledCoeffC sys J x t 0 t * y 0 (sys.η t) = 0; rw [h, mul_zero])
      have hid : sys.δ * (rescaledCoeffC sys J x t 0 t * y 0 (sys.η t)) * y 0 (sys.η t) =
          (sys.δ * rescaledCoeffC sys J x t 0 t) * y 0 (sys.η t) ^ 2 := by ring
      change 0 < sys.δ * (rescaledCoeffC sys J x t 0 t * y 0 (sys.η t)) * y 0 (sys.η t)
      rw [hid]
      exact mul_pos hc_pos (sq_pos_of_ne_zero hyη_ne)
  -- Step 4: y_t ∈ S^i for all 1 ≤ i ≤ N - 1:
  have hSMid : segment sys.r N y t ∈ ⋂ i ∈ Icc 1 (N - 1), SMid sys.r N i := by
    refine mem_iInter₂.mpr fun i _ ↦ ⟨hc1_y, fun hi1 hiN hzi ↦ ?_⟩
    by_contra hge; push Not at hge
    have hyi : y ⟨i, by omega⟩ t = 0 := by rwa [hy_nat (by omega)] at hzi
    rw [hy_nat (by omega), hy_nat hiN] at hge
    by_cases him1 : y ⟨i - 1, by omega⟩ t = 0
    · refine hno_double_zero (right_mem_Icc.mpr hη_lt_t.le) (by omega : i - 1 ≤ N) him1 ?_
      rw [nextCoord_of_lt _ _ (by omega : i - 1 < N), coord_of_le _ (by omega : i - 1 + 1 ≤ N)]
      have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (N + 1)) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hidx]
    · by_cases hip1 : y ⟨i + 1, by omega⟩ t = 0
      · refine hno_double_zero (right_mem_Icc.mpr hη_lt_t.le) (by omega : i ≤ N) hyi ?_
        rw [nextCoord_of_lt _ _ (by omega : i < N), coord_of_le _ hiN]
        exact hip1
      · have hprod_pos : 0 < y ⟨i - 1, by omega⟩ t * y ⟨i + 1, by omega⟩ t :=
          lt_of_le_of_ne hge (mul_ne_zero him1 hip1).symm
        let σ : ℝ := if 0 < y ⟨i + 1, by omega⟩ t then 1 else -1
        have hσ : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
        have hpos_p1 : 0 < σ * y ⟨i + 1, by omega⟩ t := by
          dsimp only [σ]; split_ifs with hp
          · linarith
          · have hn : y ⟨i + 1, by omega⟩ t < 0 := lt_of_le_of_ne (not_lt.mp hp) hip1
            linarith
        have hpos_m1 : 0 < σ * y ⟨i - 1, by omega⟩ t := by
          have hm := mul_pos hprod_pos hpos_p1
          have hid : (y ⟨i - 1, by omega⟩ t * y ⟨i + 1, by omega⟩ t) *
              (σ * y ⟨i + 1, by omega⟩ t) =
              y ⟨i + 1, by omega⟩ t ^ 2 * (σ * y ⟨i - 1, by omega⟩ t) := by ring
          rw [hid] at hm
          exact pos_of_mul_pos_right hm (sq_nonneg _)
        obtain ⟨δ₁, hδ₁_pos, hδ₁_gt, hp1_left⟩ := eventually_left_pos_of_continuousOn hη3_lt_t
          ((hy3.contDiffOn_coord ⟨i + 1, by omega⟩).continuousOn) hpos_p1
        obtain ⟨δ₂, hδ₂_pos, hδ₂_gt, hm1_left⟩ := eventually_left_pos_of_continuousOn hη3_lt_t
          ((hy3.contDiffOn_coord ⟨i - 1, by omega⟩).continuousOn) hpos_m1
        let δ₀ := min δ₁ δ₂
        have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos hδ₂_pos
        have hδ₀_gt : sys.η^[3] t < t - δ₀ := by
          dsimp only [δ₀]
          rcases min_choice δ₁ δ₂ with h | h <;> rw [h] <;> assumption
        have hsub₀ : Icc (t - δ₀) t ⊆ J :=
          (Icc_subset_Icc_left hδ₀_gt.le).trans hJ3_sub
        have hi_sign : ∀ w ∈ Ico (t - δ₀) t, 0 < (-σ) * y ⟨i, by omega⟩ w := by
          have hbw := sign_backwards_of_end_zero hf1 hf2 hy hsub₀ ⟨i, by omega⟩ hyi (σ := σ)
            (fun u hu ↦ by
              rw [nextCoord_of_lt _ _ (by omega : i < N), coord_of_le _ hiN]
              exact hp1_left u ⟨by linarith [hu.1, min_le_left δ₁ δ₂], hu.2.le⟩)
          intro w hw
          have h := hbw w hw
          simp only [show (⟨i, by omega⟩ : Fin (N + 1)).val < N by dsimp; omega, ↓reduceIte] at h
          linarith
        let j := i - 1
        have hj : j + 2 ≤ N := by omega
        have hj1 : j + 1 = i := by omega
        have hj2 : j + 2 = i + 1 := by omega
        have hlr : lsys.r = sys.r := rfl
        obtain ⟨s, hs_Ioo, hs_lt⟩ := strict_drop_of_interior_triplet_drop (sys := lsys) hldelay
          hy3 hη3_lt_t le_rfl hsc_y_fin hj hσ
          (by rw [hlr, hy_nat (by omega)]; exact hpos_m1.le)
          (by rw [hlr, hj1]; exact hzi)
          (by rw [hlr, hj2, hy_nat hiN]; exact hpos_p1)
          hδ₀_pos (fun s hs ↦ by
            have hsJ : s ∈ J := hsub₀ ⟨hs.1.le, hs.2.le⟩
            have hy_nat_s : ∀ {k : ℕ} (hk : k ≤ N),
                extendByZero sys.r N (segment sys.r N y s) (k : ℝ) =
                  y ⟨k, Nat.lt_succ_of_le hk⟩ s := fun hk ↦ by
              have h := segment_apply_nat_all (sys := lsys) hldelay hy hsJ hk
              rwa [coord_of_le _ hk] at h
            refine ⟨?_, ?_, ?_⟩
            · rw [hlr, hy_nat_s (by omega)]
              exact hm1_left s ⟨by linarith [hs.1, min_le_right δ₁ δ₂], hs.2.le⟩
            · rw [hlr, hj1, hy_nat_s (by omega)]
              exact hi_sign s ⟨hs.1.le, hs.2⟩
            · rw [hlr, hj2, hy_nat_s hiN]
              exact hp1_left s ⟨by linarith [hs.1, min_le_left δ₁ δ₂], hs.2.le⟩)
        exact hno_drop_left s hs_Ioo hs_lt
  -- Step 5: y_t ∈ S^N_{-τ(t)} (active when N ≥ 1):
  have hSN : segment sys.r N y t ∈ SN sys.δ sys.r N (-sys.delay t) := by
    refine ⟨hc1_y, fun hN hzN ↦ ?_⟩
    by_contra hge; push Not at hge
    have hyN : y (Fin.last N) t = 0 := by
      have h := hy_nat le_rfl
      rw [h] at hzN
      exact hzN
    rw [hy_nat (Nat.sub_le N 1), hy_neg_delay] at hge
    by_cases hNm1 : y ⟨N - 1, by omega⟩ t = 0
    · refine hno_double_zero (right_mem_Icc.mpr hη_lt_t.le) (Nat.sub_le N 1) hNm1 ?_
      rw [nextCoord_of_lt _ _ (by omega : N - 1 < N), coord_of_le _ (by omega : N - 1 + 1 ≤ N)]
      have hidx : (⟨N - 1 + 1, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by dsimp; omega)
      rwa [hidx]
    · by_cases hη0 : y 0 (sys.η t) = 0
      · refine hno_double_zero (right_mem_Icc.mpr hη_lt_t.le) le_rfl hyN ?_
        rw [nextCoord_last, coord_of_le _ (Nat.zero_le N)]
        exact hη0
      · have hδ_ne : sys.δ ≠ 0 := by rcases hf2.1 with h | h <;> rw [h] <;> norm_num
        have hprod_pos : 0 < sys.δ * y ⟨N - 1, by omega⟩ t * y 0 (sys.η t) :=
          lt_of_le_of_ne hge (mul_ne_zero (mul_ne_zero hδ_ne hNm1) hη0).symm
        let σ : ℝ := if 0 < y 0 (sys.η t) then 1 else -1
        have hσ : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
        have hδσ : sys.δ * σ = 1 ∨ sys.δ * σ = -1 := by
          rcases hf2.1 with hδ | hδ <;> rcases hσ with hs | hs <;> rw [hδ, hs] <;> norm_num
        have hση : 0 < σ * y 0 (sys.η t) := by
          dsimp only [σ]; split_ifs with hp
          · linarith
          · have hn : y 0 (sys.η t) < 0 := lt_of_le_of_ne (not_lt.mp hp) hη0
            linarith
        have hpos_Nm1 : 0 < (sys.δ * σ) * y ⟨N - 1, by omega⟩ t := by
          have hm := mul_pos hprod_pos hση
          have hid : (sys.δ * y ⟨N - 1, by omega⟩ t * y 0 (sys.η t)) * (σ * y 0 (sys.η t)) =
              y 0 (sys.η t) ^ 2 * ((sys.δ * σ) * y ⟨N - 1, by omega⟩ t) := by ring
          rw [hid] at hm
          exact pos_of_mul_pos_right hm (sq_nonneg _)
        have hcont_η : ContinuousOn (fun u ↦ y 0 (sys.η u)) (Icc (sys.η^[3] t) t) := by
          have h1 := hy3.continuousOn_coord0.comp hdelay.2.1.continuousOn (fun u hu ↦ by
            have hd := hdelay.2.2.2 u
            rw [CyclicDDE.delay_def] at hd
            exact ⟨u, hu, ⟨show u - sys.r ≤ sys.η u by linarith [hd.2],
              show sys.η u ≤ u by linarith [hd.1]⟩⟩)
          exact h1.congr fun u _ ↦ by rw [Function.comp_apply, coord_of_le _ (Nat.zero_le N)]; rfl
        obtain ⟨δ₁, hδ₁_pos, hδ₁_gt, hη_left⟩ :=
          eventually_left_pos_of_continuousOn hη3_lt_t hcont_η hση
        obtain ⟨δ₂, hδ₂_pos, hδ₂_gt, hNm1_left⟩ := eventually_left_pos_of_continuousOn hη3_lt_t
          ((hy3.contDiffOn_coord ⟨N - 1, by omega⟩).continuousOn) hpos_Nm1
        let δ₀ := min δ₁ δ₂
        have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos hδ₂_pos
        have hδ₀_gt : sys.η^[3] t < t - δ₀ := by
          dsimp only [δ₀]
          rcases min_choice δ₁ δ₂ with h | h <;> rw [h] <;> assumption
        have hsub₀ : Icc (t - δ₀) t ⊆ J := (Icc_subset_Icc_left hδ₀_gt.le).trans hJ3_sub
        have hN_sign : ∀ w ∈ Ico (t - δ₀) t, 0 < (-(sys.δ * σ)) * y (Fin.last N) w := by
          have hbw := sign_backwards_of_end_zero hf1 hf2 hy hsub₀ (Fin.last N) hyN (σ := σ)
            (fun u hu ↦ by
              rw [Fin.val_last, nextCoord_last, coord_of_le _ (Nat.zero_le N)]
              exact hη_left u ⟨by linarith [hu.1, min_le_left δ₁ δ₂], hu.2.le⟩)
          intro w hw
          have h := hbw w hw
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte] at h
          linarith
        obtain ⟨s, hs_Ioo, hs_lt⟩ := strict_drop_of_last_boundary_flip (sys := lsys) hlfb hldelay
          hy3 hη3_lt_t le_rfl hN hsc_y_fin hzN hδ₀_pos (fun s hs ↦ by
            have hsJ : s ∈ J := hsub₀ ⟨hs.1.le, hs.2.le⟩
            have hsNm1 := hNm1_left s ⟨by linarith [hs.1, min_le_right δ₁ δ₂], hs.2.le⟩
            have hsN := hN_sign s ⟨hs.1.le, hs.2⟩
            have hsη := hη_left s ⟨by linarith [hs.1, min_le_left δ₁ δ₂], hs.2.le⟩
            refine ⟨?_, ?_⟩
            · rw [segment_apply_nat_all (sys := lsys) hldelay hy hsJ (Nat.sub_le N 1),
                segment_apply_nat_all (sys := lsys) hldelay hy hsJ le_rfl,
                coord_of_le _ (Nat.sub_le N 1), coord_of_le _ le_rfl]
              exact mul_neg_of_opp_sign hδσ hsNm1 hsN
            · rw [segment_apply_nat_all (sys := lsys) hldelay hy hsJ le_rfl, coord_of_le _ le_rfl,
                segment_apply_neg_delay (sys := lsys) hldelay hy hsJ]
              change sys.δ * y (Fin.last N) s * y 0 (sys.η s) < 0
              have hm := mul_pos hsN hsη
              have hsq : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
              have hid : (-(sys.δ * σ) * y (Fin.last N) s) * (σ * y 0 (sys.η s)) =
                  -(σ ^ 2 * (sys.δ * y (Fin.last N) s * y 0 (sys.η s))) := by ring
              rw [hid, hsq, one_mul] at hm
              linarith)
        exact hno_drop_left s hs_Ioo hs_lt
  -- Step 6: y_t ∈ S_{-τ(t)} (all N ≥ 0):
  have hSEnd : segment sys.r N y t ∈ SEnd sys.δ sys.r N (-sys.delay t) := by
    refine ⟨hc1_y, fun hzη_seg ↦ ?_⟩
    by_contra hge; push Not at hge
    have hd_t := hdelay.2.2.2 t
    have hnd_Icc : -sys.delay t ∈ Icc (-sys.delay t) 0 := ⟨le_rfl, by linarith [hd_t.1]⟩
    have hnd_r : -sys.delay t ∈ Icc (-sys.r) 0 := ⟨by linarith [hd_t.2], by linarith [hd_t.1]⟩
    have hd_ne : segDeriv sys.r N (segment sys.r N y t) (-sys.delay t) ≠ 0 :=
      hSStar.2 (-sys.delay t) hnd_Icc hzη_seg
    have hyη : y 0 (sys.η t) = 0 := by rwa [hy_neg_delay] at hzη_seg
    rw [hy_nat le_rfl] at hge
    by_cases hyN : y (Fin.last N) t = 0
    · refine hno_double_zero (right_mem_Icc.mpr hη_lt_t.le) le_rfl hyN ?_
      rw [nextCoord_last, coord_of_le _ (Nat.zero_le N)]
      exact hyη
    · have hδ_ne : sys.δ ≠ 0 := by rcases hf2.1 with h | h <;> rw [h] <;> norm_num
      have hprod_pos :
          0 < sys.δ * y (Fin.last N) t * segDeriv sys.r N (segment sys.r N y t) (-sys.delay t) :=
        lt_of_le_of_ne hge (mul_ne_zero (mul_ne_zero hδ_ne hyN) hd_ne).symm
      have hd_eq : segDeriv sys.r N (segment sys.r N y t) (-sys.delay t) =
          rescaledCoeffC sys J x t 0 (sys.η t) * nextCoord N sys.η y 0 (sys.η t) := by
        have h := hsegDeriv (-sys.delay t) hnd_r
        have heq_t : t + -sys.delay t = sys.η t := by rw [CyclicDDE.delay_def]; ring
        rwa [heq_t] at h
      have hderiv_η : HasDerivAt (y 0) (segDeriv sys.r N (segment sys.r N y t) (-sys.delay t))
          (sys.η t) := by
        rw [hd_eq]
        have hdw := (hy.hasDerivWithinAt 0 (sys.η t) hη_J).hasDerivAt
          (Icc_mem_nhds ((min_le_right _ _).trans_lt (hη3_lt_η2.trans hη2_lt_η)) hη_lt_t)
        exact hdw
      obtain ⟨hσ₁, hd_sign, δ₁, hδ₁_pos, hleft_η, hright_η⟩ :=
        simple_zero_sign_around hderiv_η hyη hd_ne
      set σ₁ : ℝ :=
        if segDeriv sys.r N (segment sys.r N y t) (-sys.delay t) < 0 then 1 else -1
      have hN_pos_t : 0 < (-(sys.δ * σ₁)) * y (Fin.last N) t := by
        have hm := mul_pos hprod_pos hd_sign
        have hid : (sys.δ * y (Fin.last N) t *
              segDeriv sys.r N (segment sys.r N y t) (-sys.delay t)) *
            ((-σ₁) * segDeriv sys.r N (segment sys.r N y t) (-sys.delay t)) =
            segDeriv sys.r N (segment sys.r N y t) (-sys.delay t) ^ 2 *
              ((-(sys.δ * σ₁)) * y (Fin.last N) t) := by ring
        rw [hid] at hm
        exact pos_of_mul_pos_right hm (sq_nonneg _)
      obtain ⟨δ₂, hδ₂_pos, hδ₂_gt, hN_left⟩ := eventually_left_pos_of_continuousOn hη3_lt_t
        ((hy3.contDiffOn_coord (Fin.last N)).continuousOn) hN_pos_t
      have hev_η := hdelay.2.1.continuousAt.tendsto.eventually
        (Ioi_mem_nhds (show sys.η t - δ₁ < sys.η t by linarith))
      rw [Metric.eventually_nhds_iff] at hev_η
      obtain ⟨δη, hδη_pos, hδη_spec⟩ := hev_η
      let δ₀ := min δ₂ (δη / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min hδ₂_pos (half_pos hδη_pos)
      have hδ₀_gt : sys.η^[3] t < t - δ₀ := by linarith [min_le_left δ₂ (δη / 2)]
      have hsub₀ : Icc (t - δ₀) t ⊆ J := (Icc_subset_Icc_left hδ₀_gt.le).trans hJ3_sub
      obtain ⟨s, hs_Ioo, hs_lt⟩ := strict_drop_of_eta_sign_change_and_boundary_flip (sys := lsys)
        hlfb hldelay hy3 hη3_lt_t le_rfl hsc_y_fin hσ₁ hδ₁_pos hleft_η hright_η hδ₀_pos
        (fun s hs ↦ by
          have hsJ : s ∈ J := hsub₀ ⟨hs.1.le, hs.2.le⟩
          have hsN := hN_left s ⟨by linarith [hs.1, min_le_left δ₂ (δη / 2)], hs.2.le⟩
          have hsη : 0 < σ₁ * y 0 (sys.η s) := by
            refine hleft_η (sys.η s) ⟨hδη_spec ?_, hdelay.2.2.1 hs.2⟩
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
            linarith [hs.1, min_le_right δ₂ (δη / 2), half_lt_self hδη_pos]
          rw [segment_apply_nat_all (sys := lsys) hldelay hy hsJ le_rfl, coord_of_le _ le_rfl,
            segment_apply_neg_delay (sys := lsys) hldelay hy hsJ]
          change sys.δ * y (Fin.last N) s * y 0 (sys.η s) < 0
          have hm := mul_pos hsN hsη
          have hsq : σ₁ ^ 2 = 1 := by rcases hσ₁ with h | h <;> rw [h] <;> norm_num
          have hid : (-(sys.δ * σ₁) * y (Fin.last N) s) * (σ₁ * y 0 (sys.η s)) =
              -(σ₁ ^ 2 * (sys.δ * y (Fin.last N) s * y 0 (sys.η s))) := by ring
          rw [hid, hsq, one_mul] at hm
          linarith)
      exact hno_drop_left s hs_Ioo hs_lt
  -- Combine all five regularity conditions:
  rw [RegularSet_def]
  exact ⟨⟨⟨⟨hSEnd, hSZero⟩, hSN⟩, hSStar⟩, hSMid⟩

/-- Eventual regularization (Section 3.1, remark preceding Theorem 3.5): if $x$ is a solution of
`\eqref{eq:x_unidir}` on $I \supseteq [t_0, \infty)$ that does not vanish identically on
$\mathbb{K}_{-\tau(t_0)}$ and satisfies $V(x_{t_0}, -\tau(t_0)) < \infty$, then there exists
$T \ge t_0$ such that $x_t \in \mathcal{R}_{-\tau(t)}$ for all $t \ge T$. -/
theorem eventually_mem_regularSet_of_lyapunovVAt_lt_top {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t₀ : ℝ} (hI : Ici t₀ ⊆ I)
    (hne₀ : ∃ s ∈ truncKSet (-sys.delay t₀) N,
      extendByZero sys.r N (segment sys.r N x t₀) s ≠ 0)
    (hfin₀ : lyapunovVAt sys.δ sys.r N (segment sys.r N x t₀) (-sys.delay t₀) < ⊤) :
    ∃ T ≥ t₀, ∀ t ≥ T, segment sys.r N x t ∈ RegularSet sys.δ sys.r N (-sys.delay t) := by
  classical
  have hex_nat : ∃ m : ℕ, ∃ t ≥ t₀,
      lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) = (m : ℕ∞) := by
    obtain ⟨m₀, hm₀⟩ := ENat.ne_top_iff_exists.mp hfin₀.ne
    exact ⟨m₀, t₀, le_rfl, hm₀.symm⟩
  let m := Nat.find hex_nat
  obtain ⟨T₀, hT₀_ge, hV_T₀⟩ := Nat.find_spec hex_nat
  have hV_const : ∀ t ≥ T₀,
      lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) = (m : ℕ∞) := by
    intro t ht
    have hle : lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) ≤ (m : ℕ∞) := by
      rw [← hV_T₀]
      exact lyapunovVAt_antitone_along_sol hf1 hf2 hdelay hx (hI hT₀_ge) (hI (hT₀_ge.trans ht)) ht
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top m)).ne
    have hkm : k ≤ m := Nat.cast_le.mp (hk.trans_le hle)
    have hmk : m ≤ k := Nat.find_min' hex_nat ⟨t, hT₀_ge.trans ht, hk.symm⟩
    have hkeq : k = m := le_antisymm hkm hmk
    rw [← hk, hkeq]
  have hη_ge : ∀ u : ℝ, u - sys.r ≤ sys.η u := fun u ↦ by
    have hd := (hdelay.2.2.2 u).2
    rw [CyclicDDE.delay_def] at hd
    linarith
  have hη3_ge : ∀ u : ℝ, u - 3 * sys.r ≤ sys.η^[3] u := fun u ↦ by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    linarith [hη_ge u, hη_ge (sys.η u), hη_ge (sys.η (sys.η u))]
  refine ⟨T₀ + 3 * sys.r, by linarith [hdelay.1], fun t ht ↦ ?_⟩
  have ht_ge_T₀ : T₀ ≤ t := by linarith [hdelay.1]
  have hη3_ge_T₀ : T₀ ≤ sys.η^[3] t := by linarith [hη3_ge t]
  have htr_ge_t₀ : t₀ ≤ t - sys.r := by linarith [hdelay.1]
  have ht_I : t ∈ I := hI (hT₀_ge.trans ht_ge_T₀)
  have htr_I : t - sys.r ∈ I := hI htr_ge_t₀
  have hη3_I : sys.η^[3] t ∈ I := hI (hT₀_ge.trans hη3_ge_T₀)
  have hxne_t : segment sys.r N x t ≠ 0 := by
    intro h0
    have htrunc_t : ∀ s ∈ truncKSet (-sys.delay t) N,
        extendByZero sys.r N (segment sys.r N x t) s = 0 := fun s _ ↦ by
      rw [h0, extendByZero_zero]
    have htrunc_0 := trunc_zero_backward_of_isSolOn hf1 hf2 hdelay hx (hI le_rfl) ht_I
      (hT₀_ge.trans ht_ge_T₀) htrunc_t
    obtain ⟨s, hs, hs_ne⟩ := hne₀
    exact hs_ne (htrunc_0.2.2 s hs)
  have hVt : lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) = (m : ℕ∞) :=
    hV_const t ht_ge_T₀
  have hVη3 : lyapunovVAt sys.δ sys.r N (segment sys.r N x (sys.η^[3] t))
      (-sys.delay (sys.η^[3] t)) = (m : ℕ∞) :=
    hV_const (sys.η^[3] t) hη3_ge_T₀
  exact regularize_of_lyapunovVAt_eq_iter3 hf1 hf2 hdelay hx ht_I htr_I hη3_I hxne_t
    (by rw [hVt]; exact ENat.natCast_lt_top m) (by rw [hVη3, hVt])

end MainTheorems

end Papers.arxiv_2502_03648
