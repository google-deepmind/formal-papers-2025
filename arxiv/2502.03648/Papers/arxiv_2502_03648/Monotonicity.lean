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
public import Papers.arxiv_2502_03648.LocalSignPreservation

import Papers.arxiv_2502_03648.RegularityFiniteness
import Papers.arxiv_2502_03648.LinearDynamicsHelpers
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotonicity of the Discrete Lyapunov Functional Along Solutions

This file formalizes Theorem 3.3 of Balázs and Garab
(`arXiv:2502.03648`): along any solution $x$ of the unidirectional cyclic DDE system
`\eqref{eq:x_unidir}` on an interval $I$, the discrete Lyapunov functional
$t \mapsto V(x_t, -\tau(t))$ is nonincreasing.

## Main declarations

- `lyapunovV_le_of_opp_boundary_sign`: parity bound $V(\psi, B) \le V(\varphi, A)$ when
  $\mathrm{sc}(\varphi, A) = k \le m \le k + 1$, $m = \mathrm{sc}(\psi, B)$, and
  $-\delta \psi(b)\psi(a) < 0$.
- `propagated_sign_of_tail_zero`: forward weak monotonicity along zero tail coordinates
  $y^l$ ($l \in \{M + 1, \dots, N\}$) of the rescaled linear system.
- `propagated_strict_sign_of_tail_zero`: forward strict sign propagation along zero tail
  coordinates when $y^0 \circ \eta$ attains strict sign $\sigma$ on $(t, t + \varepsilon)$.
- `local_right_lyapunovVAt_antitone`: local right-step monotonicity
  $V(y_{t+\varepsilon}, -\tau(t+\varepsilon)) \le V(y_t, -\tau(t))$ for small $\varepsilon \ge 0$.
- `lyapunovVAt_antitone_along_sol`: Theorem 3.3.
-/

public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

section MonotonicityHelpers

private lemma coord0_eq {N : ℕ} (x : Fin (N + 1) → ℝ → ℝ) (t : ℝ) :
    coord N x 0 t = x 0 t := by
  simp

private lemma mul_neg_of_sign_nonneg_contradiction {c a b : ℝ} (hc : c = 1 ∨ c = -1)
    (ha : 0 ≤ c * a) (hb : 0 ≤ c * b) (hab : a * b < 0) : False := by
  have hm := mul_nonneg ha hb
  have hsq : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hid : (c * a) * (c * b) = c ^ 2 * (a * b) := by ring
  rw [hid, hsq, one_mul] at hm
  exact not_lt_of_ge hm hab

private lemma mul_neg_of_sign_pos_neg {c a b : ℝ} (hc : c = 1 ∨ c = -1)
    (ha : 0 < c * a) (hb : c * b < 0) : a * b < 0 := by
  have hm := mul_neg_of_pos_of_neg ha hb
  have hsq : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hid : (c * a) * (c * b) = c ^ 2 * (a * b) := by ring
  rwa [hid, hsq, one_mul] at hm

/-- If $\mathrm{sc}(\varphi, A) = k \le m \le k + 1$ with $m = \mathrm{sc}(\psi, B)$ and the
boundary values $a \le b$ of $B$ satisfy $(-\delta)\psi(b)\psi(a) < 0$, then
$V(\psi, B) \le V(\varphi, A)$. -/
lemma lyapunovV_le_of_opp_boundary_sign {δ a b : ℝ} (hδ : δ = 1 ∨ δ = -1)
    {φ ψ : ℝ → ℝ} {A B : Set ℝ} (haB : a ∈ B) (hbB : b ∈ B)
    (hB_bounds : ∀ x ∈ B, a ≤ x ∧ x ≤ b)
    (hbound : (-δ) * ψ b * ψ a < 0) {k m : ℕ}
    (hk : signChanges φ A = k) (hm : signChanges ψ B = m)
    (hkm : k ≤ m) (hmk : m ≤ k + 1) :
    lyapunovV δ ψ B ≤ lyapunovV δ φ A := by
  have hneg_δ : -δ = 1 ∨ -δ = -1 := by
    rcases hδ with rfl | rfl
    · exact Or.inr (by norm_num)
    · exact Or.inl (by norm_num)
  have hpar := odd_or_even_of_boundary_sign hneg_δ haB hbB hB_bounds hbound hm
  rcases hpar with ⟨hnd1, hodd_m⟩ | ⟨hndm1, heven_m⟩
  · have hδ_eq : δ = -1 := by linarith
    subst hδ_eq
    have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    rw [lyapunovV_def, lyapunovV_def, ite_eq_right hne1, ite_eq_right hne1,
      hk, hm, vMinus_coe, vMinus_coe, ite_eq_left hodd_m]
    rcases Nat.even_or_odd k with heven_k | hodd_k
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven_k)]
      exact Nat.cast_le.mpr (by omega)
    · rw [ite_eq_left hodd_k]
      have hne : m ≠ k + 1 := fun h ↦
        (Nat.not_even_iff_odd.mpr hodd_m) (h ▸ Odd.add_one hodd_k)
      exact Nat.cast_le.mpr (by omega)
  · have hδ_eq : δ = 1 := by linarith
    subst hδ_eq
    rw [lyapunovV_def, lyapunovV_def, ite_eq_left rfl, ite_eq_left rfl,
      hk, hm, vPlus_coe, vPlus_coe, ite_eq_left heven_m]
    rcases Nat.even_or_odd k with heven_k | hodd_k
    · rw [ite_eq_left heven_k]
      have hne : m ≠ k + 1 := fun h ↦
        (Nat.not_odd_iff_even.mpr heven_m) (h ▸ Even.add_one heven_k)
      exact Nat.cast_le.mpr (by omega)
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd_k)]
      exact Nat.cast_le.mpr (by omega)

/-- Parity bound from an alternating sequence `ψ` of length `k + 1` whose top and bottom values
satisfy `0 < δ * φ₂ (ψ 0) * φ₂ (ψ (Fin.last (k + 1)))`. -/
private lemma lyapunovV_le_of_succ_altSeq_same_delta {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    {φ₁ φ₂ : ℝ → ℝ} {A₁ A₂ : Set ℝ} {k : ℕ}
    (hk : signChanges φ₁ A₁ = (k : ℕ∞))
    (hm : signChanges φ₂ A₂ = ((k + 1 : ℕ) : ℕ∞))
    {ψ : Fin (k + 2) → ℝ} (hψ : IsAltSeq φ₂ A₂ (k + 1) ψ)
    (hprod : 0 < δ * φ₂ (ψ 0) * φ₂ (ψ (Fin.last (k + 1)))) :
    lyapunovV δ φ₂ A₂ ≤ lyapunovV δ φ₁ A₁ := by
  have hend := altSeq_endpoint_sign (by omega : 1 ≤ k + 1) hψ
  rcases hδ with rfl | rfl
  · have hpos : 0 < φ₂ (ψ (Fin.last (k + 1))) * φ₂ (ψ 0) := by linarith
    have heven : Even (k + 1) := by
      rcases Nat.even_or_odd (k + 1) with he | ho
      · exact he
      · exact absurd (hend.2 ho) (not_lt_of_ge hpos.le)
    have hodd_k : Odd k := Nat.odd_iff.mpr (by have := Nat.even_iff.mp heven; omega)
    rw [lyapunovV_def, lyapunovV_def, ite_eq_left rfl, ite_eq_left rfl, hk, hm,
      vPlus_succ_eq_of_odd hodd_k]
  · have hneg : φ₂ (ψ (Fin.last (k + 1))) * φ₂ (ψ 0) < 0 := by linarith
    have hodd : Odd (k + 1) := by
      rcases Nat.even_or_odd (k + 1) with he | ho
      · exact absurd (hend.1 he) (not_lt_of_ge hneg.le)
      · exact ho
    have heven_k : Even k := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hodd; omega)
    have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    rw [lyapunovV_def, lyapunovV_def, ite_eq_right hne1, ite_eq_right hne1, hk, hm,
      vMinus_succ_eq_of_even heven_k]

/-- Unified forward weak monotonicity propagation along zero coordinates $l \in [L, N]$ of a
rescaled linear solution $y$. -/
private lemma propagated_sign_of_Icc_zero {N : ℕ} {sys : CyclicDDE N} {a b : ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} {t₀ : ℝ}
    (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a b) x t₀) (Icc a b) y)
    {t ε : ℝ} (ht : a ≤ t) (htb : t + ε ≤ b) (hε : 0 ≤ ε)
    {L : ℕ} (hzero : ∀ (i : Fin (N + 1)), L ≤ i.val → y i t = 0)
    {σ : ℝ} (hη_weak : ∀ u ∈ Icc t (t + ε), 0 ≤ σ * y 0 (sys.η u)) :
    ∀ (d : ℕ) (hd : L + d ≤ N), ∀ u ∈ Icc t (t + ε),
      0 ≤ (sys.δ * σ) * y ⟨N - d, by omega⟩ u := by
  have hsub : Icc t (t + ε) ⊆ Icc a b := Icc_subset_Icc ht htb
  intro d
  induction d with
  | zero =>
    intro hd u hu
    let iN : Fin (N + 1) := ⟨N - 0, by omega⟩
    have hyN_t : y iN t = 0 := hzero iN (by dsimp [iN]; omega)
    have hderiv : ∀ w ∈ Ioo t (t + ε), HasDerivAt (fun s ↦ (sys.δ * σ) * y iN s)
        ((sys.δ * rescaledCoeffC sys (Icc a b) x t₀ (Fin.last N) w) * (σ * y 0 (sys.η w))) w := by
      intro w hw
      have hw_Icc : w ∈ Icc t (t + ε) := ⟨hw.1.le, hw.2.le⟩
      have hdw := ((hy.hasDerivWithinAt iN w (hsub hw_Icc)).mono hsub).hasDerivAt
        (Icc_mem_nhds hw.1 hw.2)
      have hiN_eq : iN = Fin.last N := Fin.ext (by dsimp [iN, Fin.last])
      have hiN_val : iN.val = N := by dsimp [iN]
      convert hdw.const_mul (sys.δ * σ) using 1
      change _ = (sys.δ * σ) * (rescaledCoeffC sys (Icc a b) x t₀ iN w *
        nextCoord N sys.η y iN.val w)
      rw [hiN_val, nextCoord_last, hiN_eq, coord0_eq]
      ring
    have hmono : MonotoneOn (fun s ↦ (sys.δ * σ) * y iN s) (Icc t (t + ε)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t (t + ε))
        (continuousOn_const.mul ((hy.contDiffOn_coord iN).continuousOn.mono hsub)) ?_ ?_
      · rw [interior_Icc]; exact fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro w hw
        rw [(hderiv w hw).deriv]
        exact mul_nonneg (delta_mul_rescaledCoeffC_pos sys (Icc a b) hf1 hf2 x t₀ w).le
          (hη_weak w ⟨hw.1.le, hw.2.le⟩)
    have hle := hmono (left_mem_Icc.mpr (by linarith)) hu hu.1
    change (sys.δ * σ) * y iN t ≤ (sys.δ * σ) * y iN u at hle
    rwa [hyN_t, mul_zero] at hle
  | succ d ihd =>
    intro hd u hu
    let idx : Fin (N + 1) := ⟨N - (d + 1), by omega⟩
    let idx_next : Fin (N + 1) := ⟨N - d, by omega⟩
    have hyi_t : y idx t = 0 := hzero idx (by dsimp [idx]; omega)
    have hltN : idx.val < N := by dsimp [idx]; omega
    have hderiv : ∀ w ∈ Ioo t (t + ε), HasDerivAt (fun s ↦ (sys.δ * σ) * y idx s)
        (rescaledCoeffC sys (Icc a b) x t₀ idx w * ((sys.δ * σ) * y idx_next w)) w := by
      intro w hw
      have hw_Icc : w ∈ Icc t (t + ε) := ⟨hw.1.le, hw.2.le⟩
      have hdw := ((hy.hasDerivWithinAt idx w (hsub hw_Icc)).mono hsub).hasDerivAt
        (Icc_mem_nhds hw.1 hw.2)
      convert hdw.const_mul (sys.δ * σ) using 1
      change _ = (sys.δ * σ) * (rescaledCoeffC sys (Icc a b) x t₀ idx w *
        nextCoord N sys.η y idx.val w)
      rw [nextCoord_of_lt _ _ hltN, coord_of_le _ (Nat.succ_le_of_lt hltN)]
      have hnext_eq : (⟨idx.val + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hltN)⟩ : Fin (N + 1)) =
          idx_next := Fin.ext (by dsimp [idx, idx_next]; omega)
      rw [hnext_eq]
      ring
    have hmono : MonotoneOn (fun s ↦ (sys.δ * σ) * y idx s) (Icc t (t + ε)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t (t + ε))
        (continuousOn_const.mul ((hy.contDiffOn_coord idx).continuousOn.mono hsub)) ?_ ?_
      · rw [interior_Icc]; exact fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro w hw
        rw [(hderiv w hw).deriv]
        exact mul_nonneg (rescaledCoeffC_pos sys (Icc a b) hf1 hf2 x t₀ hltN w).le
          (ihd (by omega) w ⟨hw.1.le, hw.2.le⟩)
    have hle := hmono (left_mem_Icc.mpr (by linarith)) hu hu.1
    change (sys.δ * σ) * y idx t ≤ (sys.δ * σ) * y idx u at hle
    rwa [hyi_t, mul_zero] at hle

/-- Forward weak monotonicity propagation along zero tail coordinates $i \in \{M + 1, \dots, N\}$:
if $y^l(t) = 0$ for all $l \in (M, N]$ and $0 \le \sigma y^0(\eta(u))$ for all
$u \in [t, t + \varepsilon]$, then $0 \le (\delta \sigma) y^i(u)$ for all
$i \in (M, N]$ and $u \in [t, t + \varepsilon]$. -/
lemma propagated_sign_of_tail_zero {N : ℕ} {sys : CyclicDDE N} {a b : ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} {t₀ : ℝ}
    (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a b) x t₀) (Icc a b) y)
    {t ε : ℝ} (ht : a ≤ t) (htb : t + ε ≤ b) (hε : 0 ≤ ε)
    {M : ℕ} (htail_zero : ∀ (l : ℕ) (hl : l ∈ Ioc M N), y ⟨l, Nat.lt_succ_of_le hl.2⟩ t = 0)
    {σ : ℝ} (hη_weak : ∀ u ∈ Icc t (t + ε), 0 ≤ σ * y 0 (sys.η u)) :
    ∀ (d : ℕ) (hd : M + 1 + d ≤ N), ∀ u ∈ Icc t (t + ε),
      0 ≤ (sys.δ * σ) * y ⟨N - d, by omega⟩ u :=
  propagated_sign_of_Icc_zero hf1 hf2 hy ht htb hε (L := M + 1)
    (fun i hi ↦ htail_zero i.val ⟨by omega, Nat.lt_succ_iff.mp i.isLt⟩) hη_weak

/-- Strict positivity helper: if `g` is continuous on `[α, β]` (`α < β`), differentiable on
`(α, β)` with `g' ≥ 0`, and `g` is differentiable at `u* ∈ (α, β)` with `g'(u*) > 0`, then
`g α < g β`. -/
private lemma strict_lt_of_deriv_nonneg_and_pos_at {g : ℝ → ℝ} {α β u_star : ℝ}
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
  have hh_ne : u_star + h ≠ u_star := by linarith
  have hdist : dist (u_star + h) u_star < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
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

/-- Unified forward strict sign propagation along zero coordinates $l \in [L, N]$ when
$0 \le \sigma y^0(\eta(u))$ on $[t, t + \varepsilon]$ and $0 < \sigma y^0(\eta(u^*))$ at some
$u^* \in (t, t + \varepsilon)$. -/
private lemma propagated_strict_sign_of_Icc_zero {N : ℕ} {sys : CyclicDDE N} {a b : ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} {t₀ : ℝ}
    (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a b) x t₀) (Icc a b) y)
    {t ε : ℝ} (ht : a ≤ t) (htb : t + ε ≤ b) (hε : 0 < ε)
    {L : ℕ} (hzero : ∀ (i : Fin (N + 1)), L ≤ i.val → y i t = 0)
    {σ : ℝ} (hη_weak : ∀ u ∈ Icc t (t + ε), 0 ≤ σ * y 0 (sys.η u))
    {u_star : ℝ} (hu_star : u_star ∈ Ioo t (t + ε))
    (hη_strict : 0 < σ * y 0 (sys.η u_star)) :
    ∀ (d : ℕ) (hd : L + d ≤ N), 0 < (sys.δ * σ) * y ⟨N - d, by omega⟩ (t + ε) := by
  have hsub : Icc t (t + ε) ⊆ Icc a b := Icc_subset_Icc ht htb
  have hweak := propagated_sign_of_Icc_zero hf1 hf2 hy ht htb hε.le hzero hη_weak
  intro d
  induction d with
  | zero =>
    intro hd
    let iN : Fin (N + 1) := ⟨N - 0, by omega⟩
    let g : ℝ → ℝ := fun s ↦ (sys.δ * σ) * y iN s
    have hg_t : g t = 0 := by dsimp [g]; rw [hzero iN (by dsimp [iN]; omega), mul_zero]
    have hg_cont : ContinuousOn g (Icc t (t + ε)) :=
      continuousOn_const.mul ((hy.contDiffOn_coord iN).continuousOn.mono hsub)
    have hg_deriv : ∀ w ∈ Ioo t (t + ε), HasDerivAt g
        ((sys.δ * rescaledCoeffC sys (Icc a b) x t₀ (Fin.last N) w) * (σ * y 0 (sys.η w))) w := by
      intro w hw
      have hw_Icc : w ∈ Icc t (t + ε) := ⟨hw.1.le, hw.2.le⟩
      have hdw := ((hy.hasDerivWithinAt iN w (hsub hw_Icc)).mono hsub).hasDerivAt
        (Icc_mem_nhds hw.1 hw.2)
      have hiN_eq : iN = Fin.last N := Fin.ext (by dsimp [iN, Fin.last])
      have hiN_val : iN.val = N := by dsimp [iN]
      convert hdw.const_mul (sys.δ * σ) using 1
      change _ = (sys.δ * σ) * (rescaledCoeffC sys (Icc a b) x t₀ iN w *
        nextCoord N sys.η y iN.val w)
      rw [hiN_val, nextCoord_last, hiN_eq, coord0_eq]
      ring
    have hlt := strict_lt_of_deriv_nonneg_and_pos_at (g := g) (by linarith) hu_star hg_cont
      (fun w hw ↦ (hg_deriv w hw).differentiableAt)
      (fun w hw ↦ by
        rw [(hg_deriv w hw).deriv]
        exact mul_nonneg (delta_mul_rescaledCoeffC_pos sys (Icc a b) hf1 hf2 x t₀ w).le
          (hη_weak w ⟨hw.1.le, hw.2.le⟩))
      (by
        rw [(hg_deriv u_star hu_star).deriv]
        exact mul_pos (delta_mul_rescaledCoeffC_pos sys (Icc a b) hf1 hf2 x t₀ u_star) hη_strict)
    rwa [hg_t] at hlt
  | succ d ihd =>
    intro hd
    let idx : Fin (N + 1) := ⟨N - (d + 1), by omega⟩
    let idx_next : Fin (N + 1) := ⟨N - d, by omega⟩
    have hltN : idx.val < N := by dsimp [idx]; omega
    let g : ℝ → ℝ := fun s ↦ (sys.δ * σ) * y idx s
    have hg_t : g t = 0 := by dsimp [g]; rw [hzero idx (by dsimp [idx]; omega), mul_zero]
    have hg_cont : ContinuousOn g (Icc t (t + ε)) :=
      continuousOn_const.mul ((hy.contDiffOn_coord idx).continuousOn.mono hsub)
    have hg_deriv : ∀ w ∈ Ioo t (t + ε), HasDerivAt g
        (rescaledCoeffC sys (Icc a b) x t₀ idx w * ((sys.δ * σ) * y idx_next w)) w := by
      intro w hw
      have hw_Icc : w ∈ Icc t (t + ε) := ⟨hw.1.le, hw.2.le⟩
      have hdw := ((hy.hasDerivWithinAt idx w (hsub hw_Icc)).mono hsub).hasDerivAt
        (Icc_mem_nhds hw.1 hw.2)
      convert hdw.const_mul (sys.δ * σ) using 1
      change _ = (sys.δ * σ) * (rescaledCoeffC sys (Icc a b) x t₀ idx w *
        nextCoord N sys.η y idx.val w)
      rw [nextCoord_of_lt _ _ hltN, coord_of_le _ (Nat.succ_le_of_lt hltN)]
      have hnext_eq : (⟨idx.val + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hltN)⟩ : Fin (N + 1)) =
          idx_next := Fin.ext (by dsimp [idx, idx_next]; omega)
      rw [hnext_eq]
      ring
    have hcont_prev : ContinuousOn (fun w ↦ (sys.δ * σ) * y idx_next w) (Icc t (t + ε)) :=
      continuousOn_const.mul ((hy.contDiffOn_coord idx_next).continuousOn.mono hsub)
    have hpos_end : 0 < (sys.δ * σ) * y idx_next (t + ε) := ihd (by omega)
    have hev := (hcont_prev (t + ε) (right_mem_Icc.mpr (by linarith))).tendsto.eventually
      (Ioi_mem_nhds hpos_end)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ', hδ'_pos, hδ'_spec⟩ := hev
    let w_star := t + ε - min (δ' / 2) (ε / 2)
    have hw_star : w_star ∈ Ioo t (t + ε) := by
      have hm_pos : 0 < min (δ' / 2) (ε / 2) := lt_min (half_pos hδ'_pos) (half_pos hε)
      exact ⟨by linarith [min_le_right (δ' / 2) (ε / 2)], by linarith⟩
    have hw_strict : 0 < (sys.δ * σ) * y idx_next w_star := by
      refine hδ'_spec ?_ ⟨hw_star.1.le, hw_star.2.le⟩
      rw [Real.dist_eq, abs_of_neg (by linarith [hw_star.2])]
      have hm_pos : 0 < min (δ' / 2) (ε / 2) := lt_min (half_pos hδ'_pos) (half_pos hε)
      linarith [min_le_left (δ' / 2) (ε / 2)]
    have hlt := strict_lt_of_deriv_nonneg_and_pos_at (g := g) (by linarith) hw_star hg_cont
      (fun w hw ↦ (hg_deriv w hw).differentiableAt)
      (fun w hw ↦ by
        rw [(hg_deriv w hw).deriv]
        exact mul_nonneg (rescaledCoeffC_pos sys (Icc a b) hf1 hf2 x t₀ hltN w).le
          (hweak d (by omega) w ⟨hw.1.le, hw.2.le⟩))
      (by
        rw [(hg_deriv w_star hw_star).deriv]
        exact mul_pos (rescaledCoeffC_pos sys (Icc a b) hf1 hf2 x t₀ hltN w_star) hw_strict)
    rwa [hg_t] at hlt

/-- Forward strict sign propagation along zero tail coordinates $i \in \{M + 1, \dots, N\}$ when
$0 \le \sigma y^0(\eta(u))$ on $[t, t + \varepsilon]$ and $0 < \sigma y^0(\eta(u^*))$ at some
$u^* \in (t, t + \varepsilon)$. -/
lemma propagated_strict_sign_of_tail_zero {N : ℕ} {sys : CyclicDDE N} {a b : ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} {t₀ : ℝ}
    (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a b) x t₀) (Icc a b) y)
    {t ε : ℝ} (ht : a ≤ t) (htb : t + ε ≤ b) (hε : 0 < ε)
    {M : ℕ} (htail_zero : ∀ (l : ℕ) (hl : l ∈ Ioc M N), y ⟨l, Nat.lt_succ_of_le hl.2⟩ t = 0)
    {σ : ℝ} (hη_weak : ∀ u ∈ Icc t (t + ε), 0 ≤ σ * y 0 (sys.η u))
    {u_star : ℝ} (hu_star : u_star ∈ Ioo t (t + ε))
    (hη_strict : 0 < σ * y 0 (sys.η u_star)) :
    ∀ (d : ℕ) (hd : M + 1 + d ≤ N), 0 < (sys.δ * σ) * y ⟨N - d, by omega⟩ (t + ε) :=
  propagated_strict_sign_of_Icc_zero hf1 hf2 hy ht htb hε (L := M + 1)
    (fun i hi ↦ htail_zero i.val ⟨by omega, Nat.lt_succ_iff.mp i.isLt⟩) hη_weak hu_star hη_strict

/-- If $y^0$ is continuous on $[t - r, t]$ and $0 \le \sigma y^0(s)$ on
$(\eta(t), \eta(t) + \delta_1]$ with $\delta_1 > 0$, then $0 \le \sigma y^0(\eta(t))$. -/
private lemma right_limit_weak_sign {N : ℕ} {sys : CyclicDDE N} (hdelay : sys.IsValidDelay)
    {y : Fin (N + 1) → ℝ → ℝ} {t : ℝ}
    (hy0_cont : ContinuousOn (coord N y 0) (Icc (t - sys.r) t))
    {δ₁ σ : ℝ} (hδ₁_pos : 0 < δ₁)
    (hη_weak : ∀ s ∈ Ioc (sys.η t) (sys.η t + δ₁), 0 ≤ σ * y 0 s) :
    0 ≤ σ * y 0 (sys.η t) := by
  have hd_t := hdelay.2.2.2 t
  have hη_mem : sys.η t ∈ Icc (t - sys.r) t := by
    rw [CyclicDDE.delay_def] at hd_t
    exact ⟨by linarith [hd_t.2], by linarith [hd_t.1]⟩
  have hlim : Tendsto (fun n : ℕ ↦ sys.η t + δ₁ / (n + 2 : ℝ)) atTop
      (𝓝[Icc (t - sys.r) t] (sys.η t)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ ↦ δ₁ / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    · obtain ⟨K, hK⟩ := exists_nat_gt (δ₁ / sys.delay t)
      filter_upwards [eventually_ge_atTop K] with n hn
      have hpos_n : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      have hdiv_pos : 0 < δ₁ / (n + 2 : ℝ) := div_pos hδ₁_pos hpos_n
      have hdiv_lt : δ₁ / (n + 2 : ℝ) < sys.delay t := by
        rw [div_lt_iff₀ hpos_n]
        have hK' : δ₁ / sys.delay t < (n + 2 : ℝ) := by
          have : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have := (div_lt_iff₀ hd_t.1).mp hK'
        linarith
      rw [CyclicDDE.delay_def] at hd_t hdiv_lt
      exact ⟨by linarith [hd_t.2], by linarith⟩
  have hlim_val : Tendsto (fun n : ℕ ↦ σ * y 0 (sys.η t + δ₁ / (n + 2 : ℝ)))
      atTop (𝓝 (σ * y 0 (sys.η t))) := by
    have hc := (tendsto_const_nhds (x := σ)).mul
      ((hy0_cont (sys.η t) hη_mem).tendsto.comp hlim)
    simpa [coord0_eq] using hc
  refine ge_of_tendsto hlim_val ?_
  filter_upwards with n
  have hpos_n : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hle1 : δ₁ / (n + 2 : ℝ) ≤ δ₁ :=
    div_le_self hδ₁_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact hη_weak _ ⟨by linarith [div_pos hδ₁_pos hpos_n], by linarith⟩

end MonotonicityHelpers

section LocalRightMonotonicity

/-- Right-hand behavior of $y^0$ immediately to the right of $\eta(t)$ when
$\mathrm{sc}(y_t, [-\tau(t), 0]) \le k$: either $y^0$ vanishes identically on
$(\eta(t), \eta(t) + \delta_1]$, or $y^0$ has a nonzero constant weak sign $\sigma \in \{1, -1\}$
on $(\eta(t), \eta(t) + \delta_1]$ and attains strict sign $\sigma$ arbitrarily close to
$\eta(t)$. -/
private lemma exists_right_eta_sign {N : ℕ} {sys : CyclicDDE N} (hdelay : sys.IsValidDelay)
    {y : Fin (N + 1) → ℝ → ℝ} {t : ℝ}
    (hy0_cont : ContinuousOn (coord N y 0) (Icc (t - sys.r) t)) {k : ℕ}
    (hsc_le : signChanges (extendByZero sys.r N (segment sys.r N y t))
      (Icc (-sys.delay t) 0) ≤ (k : ℕ∞)) :
    (∃ δ₁ > 0, δ₁ < sys.delay t ∧ ∀ s ∈ Ioc (sys.η t) (sys.η t + δ₁), y 0 s = 0) ∨
    (∃ (δ₁ σ : ℝ), 0 < δ₁ ∧ δ₁ < sys.delay t ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ s ∈ Ioc (sys.η t) (sys.η t + δ₁), 0 ≤ σ * y 0 s) ∧
      (∀ δ > 0, ∃ s ∈ Ioc (sys.η t) (sys.η t + δ), 0 < σ * y 0 s)) := by
  have hd := hdelay.2.2.2 t
  by_cases hzero : ∃ δ₁ > 0, δ₁ < sys.delay t ∧ ∀ s ∈ Ioc (sys.η t) (sys.η t + δ₁), y 0 s = 0
  · exact Or.inl hzero
  · right
    have hnot_both : ¬ ((∀ δ > 0, ∃ s ∈ Ioc (sys.η t) (sys.η t + δ), 0 < y 0 s) ∧
        (∀ δ > 0, ∃ s ∈ Ioc (sys.η t) (sys.η t + δ), y 0 s < 0)) := by
      rintro ⟨hpos_all, hneg_all⟩
      have hex_chain : ∀ (m : ℕ), ∃ s : Fin (m + 1) → ℝ,
          (∀ j : Fin (m + 1), s j ∈ Ioo (sys.η t) (sys.η t + sys.delay t)) ∧
          (∀ j : Fin m, s j.succ < s j.castSucc) ∧
          (∀ j : Fin m, y 0 (s j.succ) * y 0 (s j.castSucc) < 0) ∧
          y 0 (s (Fin.last m)) ≠ 0 := by
        intro m
        induction m with
        | zero =>
          obtain ⟨s0, hs0_mem, hs0_pos⟩ := hpos_all (sys.delay t / 2) (half_pos hd.1)
          refine ⟨fun _ ↦ s0, fun _ ↦ ⟨hs0_mem.1, by linarith [hs0_mem.2, hd.1]⟩,
            fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, ne_of_gt hs0_pos⟩
        | succ m ihm =>
          obtain ⟨s, hs_mem, hs_anti, hs_alt, hlast_ne⟩ := ihm
          let δ_m := s (Fin.last m) - sys.η t
          have hδm_pos : 0 < δ_m := sub_pos.mpr (hs_mem (Fin.last m)).1
          rcases lt_or_gt_of_ne hlast_ne with hlast_neg | hlast_pos
          · obtain ⟨s', hs'_mem, hs'_pos⟩ := hpos_all (δ_m / 2) (half_pos hδm_pos)
            refine ⟨Fin.snoc s s', fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
            · refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · rw [Fin.snoc_last]
                exact ⟨hs'_mem.1, by linarith [hs'_mem.2, (hs_mem (Fin.last m)).2]⟩
              · rw [Fin.snoc_castSucc]; exact hs_mem i
            · refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
                dsimp [δ_m] at hs'_mem; linarith [hs'_mem.2]
              · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hs_anti i
            · refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
                exact mul_neg_of_pos_of_neg hs'_pos hlast_neg
              · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hs_alt i
            · rw [Fin.snoc_last]; exact ne_of_gt hs'_pos
          · obtain ⟨s', hs'_mem, hs'_neg⟩ := hneg_all (δ_m / 2) (half_pos hδm_pos)
            refine ⟨Fin.snoc s s', fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
            · refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · rw [Fin.snoc_last]
                exact ⟨hs'_mem.1, by linarith [hs'_mem.2, (hs_mem (Fin.last m)).2]⟩
              · rw [Fin.snoc_castSucc]; exact hs_mem i
            · refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
                dsimp [δ_m] at hs'_mem; linarith [hs'_mem.2]
              · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hs_anti i
            · refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
                exact mul_neg_of_neg_of_pos hs'_neg hlast_pos
              · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hs_alt i
            · rw [Fin.snoc_last]; exact ne_of_lt hs'_neg
      obtain ⟨s, hs_mem, hs_anti, hs_alt, _⟩ := hex_chain (k + 1)
      let θ : Fin (k + 2) → ℝ := fun j ↦ s j - t
      have hη_add_delay : sys.η t + sys.delay t = t := by
        rw [CyclicDDE.delay_def]; ring
      have hval : ∀ i : Fin (k + 2),
          extendByZero sys.r N (segment sys.r N y t) (θ i) = y 0 (s i) := fun i ↦ by
        have h1 := (hs_mem i).1
        have h2 : s i < t := by linarith [(hs_mem i).2, hη_add_delay]
        have hd' := hd
        rw [CyclicDDE.delay_def] at hd'
        have hIcc : θ i ∈ Icc (-sys.r) 0 :=
          ⟨by dsimp [θ]; linarith [hd'.2], by dsimp [θ]; linarith⟩
        rw [segment_apply_Icc hdelay.1 N hy0_cont hIcc, coord0_eq]
        dsimp [θ]; ring_nf
      have halt : IsAltSeq (extendByZero sys.r N (segment sys.r N y t))
          (Icc (-sys.delay t) 0) (k + 1) θ := by
        refine ⟨fun j ↦ ⟨?_, ?_⟩, fun j ↦ sub_lt_sub_right (hs_anti j) t, fun j ↦ ?_⟩
        · rw [CyclicDDE.delay_def]; dsimp [θ]; linarith [(hs_mem j).1]
        · dsimp [θ]; linarith [(hs_mem j).2, hη_add_delay]
        · rw [hval j.succ, hval j.castSucc]; exact hs_alt j
      have hle := (natCast_le_signChanges_of_isAltSeq halt).trans hsc_le
      exact not_lt_of_ge (Nat.cast_le.mp hle) (Nat.lt_succ_self k)
    have hnot_all_zero : ∀ δ₁ > 0, δ₁ < sys.delay t →
        ∃ s ∈ Ioc (sys.η t) (sys.η t + δ₁), y 0 s ≠ 0 := by
      intro δ₁ hδ₁ hδ₁_lt
      by_contra hall0; push Not at hall0
      exact hzero ⟨δ₁, hδ₁, hδ₁_lt, hall0⟩
    by_cases hpos_ev : ∀ δ > 0, ∃ s ∈ Ioc (sys.η t) (sys.η t + δ), 0 < y 0 s
    · have hnot_neg : ¬ (∀ δ > 0, ∃ s ∈ Ioc (sys.η t) (sys.η t + δ), y 0 s < 0) :=
        fun hneg ↦ hnot_both ⟨hpos_ev, hneg⟩
      push Not at hnot_neg
      obtain ⟨δ₀, hδ₀_pos, hδ₀_nonneg⟩ := hnot_neg
      let δ₁ := min δ₀ (sys.delay t / 2)
      refine ⟨δ₁, 1, lt_min hδ₀_pos (half_pos hd.1),
        (min_le_right _ _).trans_lt (half_lt_self hd.1), Or.inl rfl,
        fun s hs ↦ ?_, fun δ hδ ↦ ?_⟩
      · rw [one_mul]
        exact hδ₀_nonneg s ⟨hs.1, hs.2.trans (by linarith [min_le_left δ₀ (sys.delay t / 2)])⟩
      · obtain ⟨s, hs_mem, hs_pos⟩ := hpos_ev δ hδ
        exact ⟨s, hs_mem, by rwa [one_mul]⟩
    · push Not at hpos_ev
      obtain ⟨δ₀, hδ₀_pos, hδ₀_nonpos⟩ := hpos_ev
      let δ₁ := min δ₀ (sys.delay t / 2)
      refine ⟨δ₁, -1, lt_min hδ₀_pos (half_pos hd.1),
        (min_le_right _ _).trans_lt (half_lt_self hd.1), Or.inr rfl,
        fun s hs ↦ ?_, fun δ hδ ↦ ?_⟩
      · have hle := hδ₀_nonpos s ⟨hs.1, hs.2.trans (by linarith [min_le_left δ₀ (sys.delay t / 2)])⟩
        linarith
      · let δ' := min δ δ₁
        have hδ'_pos : 0 < δ' := lt_min hδ (lt_min hδ₀_pos (half_pos hd.1))
        have hδ'_lt : δ' < sys.delay t :=
          (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hd.1))
        obtain ⟨s, hs_mem, hs_ne⟩ := hnot_all_zero δ' hδ'_pos hδ'_lt
        have hs_le0 : y 0 s ≤ 0 := hδ₀_nonpos s
          ⟨hs_mem.1, hs_mem.2.trans (by
            linarith [min_le_right δ δ₁, min_le_left δ₀ (sys.delay t / 2)])⟩
        have hs_lt0 : y 0 s < 0 := lt_of_le_of_ne hs_le0 hs_ne
        exact ⟨s, ⟨hs_mem.1, hs_mem.2.trans (by linarith [min_le_left δ δ₁])⟩, by linarith⟩

/-- If $y^0$ attains strict sign $\sigma$ arbitrarily close to $\eta(t)$ on the right and
$\mathrm{sc}(y_t, A) = k$ where $[-\tau(t), 0] \subseteq A$, then the bottom node $\theta_k$ of
any $k$-alternating sequence of $y_t$ in $A$ with $-\tau(t) < \theta_k$ satisfies
$0 < \sigma y_t(\theta_k)$. -/
private lemma bottom_node_same_sign_of_eta_strict {N : ℕ} {sys : CyclicDDE N}
    (hdelay : sys.IsValidDelay) {y : Fin (N + 1) → ℝ → ℝ} {t : ℝ}
    (hy0_cont : ContinuousOn (coord N y 0) (Icc (t - sys.r) t))
    {A : Set ℝ} (hIcc_sub : Icc (-sys.delay t) 0 ⊆ A)
    {k : ℕ} (hk : signChanges (extendByZero sys.r N (segment sys.r N y t)) A = (k : ℕ∞))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hη_strict : ∀ δ > 0, ∃ s ∈ Ioc (sys.η t) (sys.η t + δ), 0 < σ * y 0 s)
    {θ : Fin (k + 1) → ℝ} (hθ : IsAltSeq (extendByZero sys.r N (segment sys.r N y t)) A k θ)
    (hlast_gt : -sys.delay t < θ (Fin.last k))
    (hlast_ne : extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k)) ≠ 0) :
    0 < σ * extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k)) := by
  have hd := hdelay.2.2.2 t
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  by_contra hle; push Not at hle
  have hlt : σ * extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k)) < 0 :=
    lt_of_le_of_ne hle (mul_ne_zero hσ_ne hlast_ne)
  let δ := min (θ (Fin.last k) - (-sys.delay t)) (sys.delay t / 2)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hlast_gt) (half_pos hd.1)
  obtain ⟨s, hs_mem, hs_pos⟩ := hη_strict δ hδ_pos
  let z := s - t
  have hz_Icc : z ∈ Icc (-sys.delay t) 0 := by
    have hδ_le2 : δ ≤ sys.delay t / 2 := min_le_right _ _
    have hs2 := hs_mem.2
    rw [CyclicDDE.delay_def] at hd hδ_le2 ⊢
    exact ⟨by dsimp [z]; linarith [hs_mem.1], by dsimp [z]; linarith [hs2, hδ_le2, hd.1]⟩
  have hz_r : z ∈ Icc (-sys.r) 0 := ⟨by linarith [hd.2, hz_Icc.1], hz_Icc.2⟩
  have hz_val : extendByZero sys.r N (segment sys.r N y t) z = y 0 s := by
    rw [segment_apply_Icc hdelay.1 N hy0_cont hz_r, coord0_eq]
    dsimp [z]; ring_nf
  have hz_lt : z < θ (Fin.last k) := by
    have hle1 : δ ≤ θ (Fin.last k) - (-sys.delay t) := min_le_left _ _
    have hs2 := hs_mem.2
    rw [CyclicDDE.delay_def] at hle1
    have hne : z ≠ θ (Fin.last k) := by
      intro heq
      rw [heq] at hz_val
      have : 0 < σ * extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k)) := by
        rwa [hz_val]
      linarith
    exact lt_of_le_of_ne (by dsimp [z]; linarith) hne
  have hz_opp : extendByZero sys.r N (segment sys.r N y t) z *
      extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k)) < 0 := by
    rw [hz_val]; exact mul_neg_of_sign_pos_neg hσ hs_pos hlt
  let θ' : Fin (k + 2) → ℝ := Fin.snoc θ z
  have halt' : IsAltSeq (extendByZero sys.r N (segment sys.r N y t)) A (k + 1) θ' := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · dsimp [θ']; rw [Fin.snoc_last]; exact hIcc_sub hz_Icc
      · dsimp [θ']; rw [Fin.snoc_castSucc]; exact hθ.1 j
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · dsimp [θ']; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hz_lt
      · dsimp [θ']; rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hθ.2.1 j
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · dsimp [θ']; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hz_opp
      · dsimp [θ']; rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hθ.2.2 j
  have hle_k := natCast_le_signChanges_of_isAltSeq halt'
  rw [hk] at hle_k
  exact not_lt_of_ge (Nat.cast_le.mp hle_k) (Nat.lt_succ_self k)

/-- Sign changes on a set `B` where `φ` has constant weak sign on `B ∩ Ioi c` and
`signChanges φ (B ∩ Iic c) ≤ k` satisfies `signChanges φ B ≤ k + 1`. -/
private lemma signChanges_le_succ_of_upper_const_sign {φ : ℝ → ℝ} {B : Set ℝ} {c σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hupper : ∀ z ∈ B, c < z → 0 ≤ σ * φ z) {k : ℕ}
    (hlower : signChanges φ (B ∩ Iic c) ≤ (k : ℕ∞)) :
    signChanges φ B ≤ ((k + 1 : ℕ) : ℕ∞) := by
  refine signChanges_le_natCast_of_not_isAltSeq fun ψ hψ ↦ ?_
  have hle_c : ψ 1 ≤ c := by
    by_contra hgt; push Not at hgt
    exact mul_neg_of_sign_nonneg_contradiction hσ
      (hupper (ψ 1) (hψ.1 1) hgt) (hupper (ψ 0) (hψ.1 0) (hgt.trans (hψ.2.1 0)))
      (by simpa using hψ.2.2 0)
  let ψ' : Fin (k + 2) → ℝ := fun i ↦ ψ i.succ
  have halt' : IsAltSeq φ (B ∩ Iic c) (k + 1) ψ' := by
    refine ⟨fun i ↦ ⟨hψ.1 i.succ, ?_⟩, fun i ↦ hψ.2.1 i.succ, fun i ↦ hψ.2.2 i.succ⟩
    have hle1 : (1 : Fin (k + 3)) ≤ i.succ := by
      change 1 ≤ i.val + 1; omega
    exact (hψ.strictAnti.antitone hle1).trans hle_c
  have hle_k := (natCast_le_signChanges_of_isAltSeq halt').trans hlower
  exact not_lt_of_ge (Nat.cast_le.mp hle_k) (Nat.lt_succ_self k)

/-- Splitting identity for `truncKSet a N` at `M ≤ N` (including `M = 0`) when `φ(M) ≠ 0`. -/
private lemma signChanges_truncKSet_split_at_M {r a : ℝ} {N M : ℕ}
    (ha0 : a ≤ 0) (hMN : M ≤ N) (φ : PhaseSpace r N)
    (hM_ne : extendByZero r N φ (M : ℝ) ≠ 0) :
    signChanges (extendByZero r N φ) (truncKSet a N) =
      signChanges (extendByZero r N φ) (truncKSet a M) +
        signChanges (extendByZero r N φ) ((fun i : ℕ ↦ (i : ℝ)) '' Icc M N) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · have h0_ne : extendByZero r N φ 0 ≠ 0 := by simpa using hM_ne
    have hsp0 := signChanges_truncKSet_split_Icc_le (M := N) φ (a := a) (p := (0 : ℝ))
      ha0 le_rfl h0_ne
    have hL0 : truncKSet a 0 = Icc a 0 := by rw [truncKSet_def]; simp
    have hR0 : truncKSet 0 N = (fun i : ℕ ↦ (i : ℝ)) '' Icc 0 N := by
      ext z; rw [truncKSet_def]
      simp only [Icc_self, mem_union, mem_singleton_iff, mem_image, mem_Icc]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, ⟨le_rfl, Nat.zero_le N⟩, by simp⟩
        · exact ⟨i, ⟨Nat.zero_le i, hi.2⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.eq_zero_or_pos i with rfl | hip
        · left; simp
        · right; exact ⟨i, ⟨hip, hi.2⟩, rfl⟩
    rw [hL0, ← hR0]; exact hsp0
  · exact signChanges_truncKSet_split_nat_le (a := a) hM_pos hMN φ hM_ne

/-- Local right-step monotonicity of $V(y_t, -\tau(t))$ along a rescaled linear solution $y$ on
$[a, b]$: for every $t \in [a, b)$, there exists $\varepsilon^* > 0$ with $t + \varepsilon^* \le b$
such that $V(y_{t + \varepsilon}, -\tau(t + \varepsilon)) \le V(y_t, -\tau(t))$ for all
$\varepsilon \in [0, \varepsilon^*]$. -/
lemma local_right_lyapunovVAt_antitone {N : ℕ} {sys : CyclicDDE N} {a b : ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} {t₀ : ℝ}
    (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback) (hdelay : sys.IsValidDelay)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a b) x t₀) (Icc a b) y)
    {t : ℝ} (ht : t ∈ Ico a b) :
    ∃ ε_star > 0, t + ε_star ≤ b ∧ ∀ ε ∈ Icc 0 ε_star,
      lyapunovVAt sys.δ sys.r N (segment sys.r N y (t + ε)) (-sys.delay (t + ε)) ≤
        lyapunovVAt sys.δ sys.r N (segment sys.r N y t) (-sys.delay t) := by
  let y_t := segment sys.r N y t
  have ht_Icc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  have hd_t := hdelay.2.2.2 t
  rcases eq_top_or_lt_top (lyapunovVAt sys.δ sys.r N y_t (-sys.delay t)) with htop | hfin
  · refine ⟨(b - t) / 2, half_pos (sub_pos.mpr ht.2), by linarith [ht.2], fun ε _ ↦ ?_⟩
    rw [htop]; exact le_top
  · rw [lyapunovVAt_def, lyapunovV_lt_top_iff] at hfin
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    have hk_eq : signChanges (extendByZero sys.r N y_t) (truncKSet (-sys.delay t) N) = (k : ℕ∞) :=
      hk.symm
    have hsc_Icc_le : signChanges (extendByZero sys.r N y_t) (Icc (-sys.delay t) 0) ≤ (k : ℕ∞) := by
      rw [← hk_eq]
      exact signChanges_mono_set fun z hz ↦ Or.inl hz
    have hη_dich := exists_right_eta_sign hdelay (hy.continuousOn_Icc ht_Icc) hsc_Icc_le
    have hex_eps_eta : ∀ δ₁ > 0, ∃ ε_η > 0, t + ε_η ≤ b ∧
        ∀ u ∈ Ioc t (t + ε_η), sys.η u ∈ Ioc (sys.η t) (sys.η t + δ₁) := by
      intro δ₁ hδ₁
      obtain ⟨δ', hδ'_pos, hδ'_spec⟩ := Metric.continuousAt_iff.mp hdelay.2.1.continuousAt δ₁ hδ₁
      let ε_η := min ((b - t) / 2) (δ' / 2)
      refine ⟨ε_η, lt_min (half_pos (sub_pos.mpr ht.2)) (half_pos hδ'_pos),
        by linarith [min_le_left ((b - t) / 2) (δ' / 2), ht.2], fun u hu ↦ ?_⟩
      refine ⟨hdelay.2.2.1 hu.1, ?_⟩
      have hdist : dist u t < δ' := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
        have hle : ε_η ≤ δ' / 2 := min_le_right _ _
        linarith [hu.2]
      have hlt := hδ'_spec hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith [hlt.2]
    by_cases hdisc_ne : ∃ i ∈ Icc 0 N, extendByZero sys.r N y_t (i : ℝ) ≠ 0
    · let S_ne : Finset ℕ := (Finset.Icc 0 N).filter (fun i ↦ extendByZero sys.r N y_t (i : ℝ) ≠ 0)
      have hS_ne : S_ne.Nonempty := by
        obtain ⟨i, hi, hi_ne⟩ := hdisc_ne
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hi, hi_ne⟩⟩
      let M := S_ne.max' hS_ne
      have hM_mem : M ∈ S_ne := Finset.max'_mem S_ne hS_ne
      have hMN : M ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).2
      have hM_ne : extendByZero sys.r N y_t (M : ℝ) ≠ 0 := (Finset.mem_filter.mp hM_mem).2
      have htail_zero_seg : ∀ l ∈ Ioc M N, extendByZero sys.r N y_t (l : ℝ) = 0 := by
        intro l hl
        by_contra hne_l
        have hl_mem : l ∈ S_ne :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le l, hl.2⟩, hne_l⟩
        exact not_lt_of_ge (Finset.le_max' S_ne l hl_mem) hl.1
      have htail_zero_y : ∀ (i : Fin (N + 1)), M + 1 ≤ i.val → y i t = 0 := by
        intro i hi
        have hle_N : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
        have hseg := segment_apply_nat hdelay.1 N (hy.continuousOn_Icc ht_Icc)
          ⟨by omega, hle_N⟩
        rw [coord_of_le _ hle_N] at hseg
        have h0 := htail_zero_seg i.val ⟨by omega, hle_N⟩
        rwa [hseg] at h0
      have hk_M : signChanges (extendByZero sys.r N y_t) (truncKSet (-sys.delay t) M) =
          (k : ℕ∞) := by
        have hsp := signChanges_truncKSet_split_at_M (a := -sys.delay t) (by linarith [hd_t.1])
          hMN y_t hM_ne
        have htail0 : signChanges (extendByZero sys.r N y_t)
            ((fun i : ℕ ↦ (i : ℝ)) '' Icc M N) = 0 := by
          rw [signChanges_eq_zero_iff]
          rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
          have hij_nat : i < j := Nat.cast_lt.mp hij
          rw [htail_zero_seg j ⟨lt_of_le_of_lt hi.1 hij_nat, hj.2⟩, mul_zero]
        rw [htail0, add_zero] at hsp
        rw [← hsp, hk_eq]
      obtain ⟨ε₁, hε₁_pos, hε₁_tb, hε₁_spec⟩ :=
        local_right_signChanges_eq_on_truncKSet hf1 hf2 hdelay hy ht hMN hM_ne hk_M
      rcases eq_or_lt_of_le hMN with hM_eq | hM_lt
      · -- Case 1: M = N.
        refine ⟨ε₁, hε₁_pos, hε₁_tb, fun ε hε ↦ ?_⟩
        have hsc_eq := (hε₁_spec ε hε).2
        rw [hM_eq] at hsc_eq
        rw [lyapunovVAt_def, lyapunovVAt_def, lyapunovV_def, lyapunovV_def, hsc_eq, hk_eq]
      · -- Case 2: M < N.
        rcases hη_dich with ⟨δ₁, hδ₁_pos, _, hη_zero⟩ |
            ⟨δ₁, σ, hδ₁_pos, _, hσ, hη_weak_s, hη_strict_s⟩
        · -- Subcase 2a: y^0 vanishes on (η(t), η(t) + δ₁].
          obtain ⟨ε_η, hε_η_pos, _, hε_η_spec⟩ := hex_eps_eta δ₁ hδ₁_pos
          let ε_star := min ε₁ ε_η
          refine ⟨ε_star, lt_min hε₁_pos hε_η_pos,
            by linarith [min_le_left ε₁ ε_η, hε₁_tb], fun ε hε ↦ ?_⟩
          rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
          · simp
          · have hε_le1 : ε ≤ ε₁ := hε.2.trans (min_le_left _ _)
            have hε_leη : ε ≤ ε_η := hε.2.trans (min_le_right _ _)
            have htb : t + ε ≤ b := by linarith [hε_le1, hε₁_tb]
            have hte_Icc : t + ε ∈ Icc a b := ⟨by linarith [ht.1, hε.1], htb⟩
            have hy0_η_zero : ∀ u ∈ Icc t (t + ε), y 0 (sys.η u) = 0 := by
              intro u hu
              rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
              · have h1 := right_limit_weak_sign hdelay (hy.continuousOn_Icc ht_Icc) hδ₁_pos
                  (σ := 1) (fun s hs ↦ by rw [hη_zero s hs, mul_zero])
                have h2 := right_limit_weak_sign hdelay (hy.continuousOn_Icc ht_Icc) hδ₁_pos
                  (σ := -1) (fun s hs ↦ by rw [hη_zero s hs, mul_zero])
                linarith
              · exact hη_zero (sys.η u) (hε_η_spec u ⟨hu_gt, by linarith [hu.2, hε_leη]⟩)
            have hpos_tail := propagated_sign_of_Icc_zero hf1 hf2 hy ht.1 htb hε.1
              htail_zero_y (σ := 1) (fun u hu ↦ by rw [hy0_η_zero u hu, mul_zero])
            have hneg_tail := propagated_sign_of_Icc_zero hf1 hf2 hy ht.1 htb hε.1
              htail_zero_y (σ := -1) (fun u hu ↦ by rw [hy0_η_zero u hu, mul_zero])
            have htail_zero_ε : ∀ l ∈ Ioc M N,
                extendByZero sys.r N (segment sys.r N y (t + ε)) (l : ℝ) = 0 := by
              intro l hl
              have h1 : 1 ≤ l := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le M) hl.1)
              rw [segment_apply_nat hdelay.1 N (hy.continuousOn_Icc hte_Icc) ⟨h1, hl.2⟩,
                coord_of_le _ hl.2]
              have hd_le : M + 1 + (N - l) ≤ N := by
                have := hl.1; have := hl.2; omega
              have h1_ge := hpos_tail (N - l) hd_le (t + ε) (right_mem_Icc.mpr (by linarith [hε.1]))
              have h2_ge := hneg_tail (N - l) hd_le (t + ε) (right_mem_Icc.mpr (by linarith [hε.1]))
              have hfin_eq : (⟨N - (N - l), by omega⟩ : Fin (N + 1)) =
                  ⟨l, Nat.lt_succ_of_le hl.2⟩ := Fin.ext (by dsimp; have := hl.2; omega)
              rw [hfin_eq] at h1_ge h2_ge
              rcases hf2.1 with hδ_eq | hδ_eq <;> rw [hδ_eq] at h1_ge h2_ge <;> linarith
            obtain ⟨hM_mul_pos, hsc_M_eq⟩ := hε₁_spec ε ⟨hε.1, hε_le1⟩
            have hM_ne_ε : extendByZero sys.r N (segment sys.r N y (t + ε)) (M : ℝ) ≠ 0 :=
              fun h0 ↦ by rw [h0, zero_mul] at hM_mul_pos; exact lt_irrefl 0 hM_mul_pos
            have hd_ε := hdelay.2.2.2 (t + ε)
            have hsp_ε := signChanges_truncKSet_split_at_M (a := -sys.delay (t + ε))
              (by linarith [hd_ε.1]) hMN (segment sys.r N y (t + ε)) hM_ne_ε
            have htail0_ε : signChanges (extendByZero sys.r N (segment sys.r N y (t + ε)))
                ((fun i : ℕ ↦ (i : ℝ)) '' Icc M N) = 0 := by
              rw [signChanges_eq_zero_iff]
              rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
              have hij_nat : i < j := Nat.cast_lt.mp hij
              rw [htail_zero_ε j ⟨lt_of_le_of_lt hi.1 hij_nat, hj.2⟩, mul_zero]
            rw [htail0_ε, add_zero, hsc_M_eq] at hsp_ε
            rw [lyapunovVAt_def, lyapunovVAt_def, lyapunovV_def, lyapunovV_def, hsp_ε, hk_eq]
        · -- Subcase 2b: y^0 has constant weak sign σ on (η(t), η(t) + δ₁] and strict sign σ
          -- arbitrarily close to η(t).
          obtain ⟨ε_η, hε_η_pos, _, hε_η_spec⟩ := hex_eps_eta δ₁ hδ₁_pos
          let ε_star := min ε₁ ε_η
          refine ⟨ε_star, lt_min hε₁_pos hε_η_pos,
            by linarith [min_le_left ε₁ ε_η, hε₁_tb], fun ε hε ↦ ?_⟩
          rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
          · simp
          · have hε_le1 : ε ≤ ε₁ := hε.2.trans (min_le_left _ _)
            have hε_leη : ε ≤ ε_η := hε.2.trans (min_le_right _ _)
            have htb : t + ε ≤ b := by linarith [hε_le1, hε₁_tb]
            have hte_Icc : t + ε ∈ Icc a b := ⟨by linarith [ht.1, hε.1], htb⟩
            have hη_weak_u : ∀ u ∈ Icc t (t + ε), 0 ≤ σ * y 0 (sys.η u) := by
              intro u hu
              rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
              · exact right_limit_weak_sign hdelay (hy.continuousOn_Icc ht_Icc) hδ₁_pos hη_weak_s
              · exact hη_weak_s (sys.η u) (hε_η_spec u ⟨hu_gt, by linarith [hu.2, hε_leη]⟩)
            have hex_ustar : ∃ u_star ∈ Ioo t (t + ε), 0 < σ * y 0 (sys.η u_star) := by
              have hη_lt : sys.η t < sys.η (t + ε) := hdelay.2.2.1 (by linarith)
              obtain ⟨s, hs_mem, hs_pos⟩ := hη_strict_s ((sys.η (t + ε) - sys.η t) / 2)
                (half_pos (sub_pos.mpr hη_lt))
              have hs_Ioo : s ∈ Ioo (sys.η t) (sys.η (t + ε)) :=
                ⟨hs_mem.1, by linarith [hs_mem.2, hη_lt]⟩
              obtain ⟨u_star, hu_mem, hu_eq⟩ := intermediate_value_Ioo (by linarith : t ≤ t + ε)
                hdelay.2.1.continuousOn hs_Ioo
              exact ⟨u_star, hu_mem, by rwa [hu_eq]⟩
            obtain ⟨u_star, hu_star, hη_strict_u⟩ := hex_ustar
            have htail_strict := propagated_strict_sign_of_Icc_zero hf1 hf2 hy ht.1 htb hε_pos
              htail_zero_y hη_weak_u hu_star hη_strict_u
            have htail_pos_seg : ∀ l ∈ Ioc M N,
                0 < (sys.δ * σ) * extendByZero sys.r N (segment sys.r N y (t + ε)) (l : ℝ) := by
              intro l hl
              have h1 : 1 ≤ l := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le M) hl.1)
              rw [segment_apply_nat hdelay.1 N (hy.continuousOn_Icc hte_Icc) ⟨h1, hl.2⟩,
                coord_of_le _ hl.2]
              have hd_le : M + 1 + (N - l) ≤ N := by
                have := hl.1; have := hl.2; omega
              have hst := htail_strict (N - l) hd_le
              have hfin_eq : (⟨N - (N - l), by omega⟩ : Fin (N + 1)) =
                  ⟨l, Nat.lt_succ_of_le hl.2⟩ := Fin.ext (by dsimp; have := hl.2; omega)
              rwa [hfin_eq] at hst
            obtain ⟨hM_mul_pos, hsc_M_eq⟩ := hε₁_spec ε ⟨hε.1, hε_le1⟩
            have hM_ne_ε : extendByZero sys.r N (segment sys.r N y (t + ε)) (M : ℝ) ≠ 0 :=
              fun h0 ↦ by rw [h0, zero_mul] at hM_mul_pos; exact lt_irrefl 0 hM_mul_pos
            have hupper_sign : ∀ z ∈ truncKSet (-sys.delay (t + ε)) N, (M : ℝ) < z →
                0 ≤ (sys.δ * σ) * extendByZero sys.r N (segment sys.r N y (t + ε)) z := by
              intro z hz hz_gt
              rcases hz with hIcc | ⟨l, hl, rfl⟩
              · exfalso; linarith [hIcc.2, Nat.cast_nonneg (α := ℝ) M]
              · exact (htail_pos_seg l ⟨Nat.cast_lt.mp hz_gt, hl.2⟩).le
            have hδσ : sys.δ * σ = 1 ∨ sys.δ * σ = -1 := by
              rcases hf2.1 with hδ | hδ <;> rcases hσ with hσ' | hσ' <;>
                rw [hδ, hσ'] <;> norm_num
            have hsc_le_succ : signChanges (extendByZero sys.r N (segment sys.r N y (t + ε)))
                (truncKSet (-sys.delay (t + ε)) N) ≤ ((k + 1 : ℕ) : ℕ∞) := by
              refine signChanges_le_succ_of_upper_const_sign (c := (M : ℝ)) hδσ hupper_sign ?_
              have hinter : truncKSet (-sys.delay (t + ε)) N ∩ Iic (M : ℝ) =
                  truncKSet (-sys.delay (t + ε)) M := by
                ext z; rw [truncKSet_def, truncKSet_def]
                simp only [mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Iic]
                constructor
                · rintro ⟨hIcc | ⟨l, hl, rfl⟩, hzM⟩
                  · exact Or.inl hIcc
                  · exact Or.inr ⟨l, ⟨hl.1, Nat.cast_le.mp hzM⟩, rfl⟩
                · rintro (hIcc | ⟨l, hl, rfl⟩)
                  · exact ⟨Or.inl hIcc, hIcc.2.trans (Nat.cast_nonneg M)⟩
                  · exact ⟨Or.inr ⟨l, ⟨hl.1, hl.2.trans hMN⟩, rfl⟩, Nat.cast_le.mpr hl.2⟩
              rw [hinter, hsc_M_eq]
            have hsc_ge_k : (k : ℕ∞) ≤
                signChanges (extendByZero sys.r N (segment sys.r N y (t + ε)))
                  (truncKSet (-sys.delay (t + ε)) N) := by
              rw [← hsc_M_eq]
              refine signChanges_mono_set fun z hz ↦ ?_
              rcases hz with hIcc | ⟨l, hl, rfl⟩
              · exact Or.inl hIcc
              · exact Or.inr ⟨l, ⟨hl.1, hl.2.trans hMN⟩, rfl⟩
            have hfin_ε : signChanges (extendByZero sys.r N (segment sys.r N y (t + ε)))
                (truncKSet (-sys.delay (t + ε)) N) < ⊤ :=
              lt_of_le_of_lt hsc_le_succ (ENat.natCast_lt_top _)
            obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin_ε.ne
            have hm_eq : signChanges (extendByZero sys.r N (segment sys.r N y (t + ε)))
                (truncKSet (-sys.delay (t + ε)) N) = (m : ℕ∞) := hm.symm
            rw [hm_eq] at hsc_ge_k hsc_le_succ
            have hkm : k ≤ m := Nat.cast_le.mp hsc_ge_k
            have hmk : m ≤ k + 1 := Nat.cast_le.mp hsc_le_succ
            rcases eq_or_lt_of_le hkm with rfl | hkm_lt
            · rw [lyapunovVAt_def, lyapunovVAt_def, lyapunovV_def, lyapunovV_def, hm_eq, hk_eq]
            · have hm_succ : m = k + 1 := by omega
              subst hm_succ
              obtain ⟨ψ, hψ⟩ := exists_isAltSeq_of_natCast_le_signChanges (k := k + 1)
                (by omega) hm_eq.ge
              have hψ0_gt_M : (M : ℝ) < ψ 0 := by
                by_contra hle_M; push Not at hle_M
                have hψ_sub : IsAltSeq (extendByZero sys.r N (segment sys.r N y (t + ε)))
                    (truncKSet (-sys.delay (t + ε)) M) (k + 1) ψ := by
                  refine ⟨fun i ↦ ?_, hψ.2.1, hψ.2.2⟩
                  have hi_le : ψ i ≤ (M : ℝ) := (hψ.strictAnti.antitone (Fin.zero_le i)).trans hle_M
                  rcases hψ.1 i with hIcc | ⟨l, hl, hle⟩
                  · exact Or.inl hIcc
                  · rw [← hle] at hi_le ⊢
                    exact Or.inr ⟨l, ⟨hl.1, Nat.cast_le.mp hi_le⟩, rfl⟩
                have hle_k := natCast_le_signChanges_of_isAltSeq hψ_sub
                rw [hsc_M_eq] at hle_k
                exact not_lt_of_ge (Nat.cast_le.mp hle_k) (Nat.lt_succ_self k)
              have hψ0_sign : 0 < (sys.δ * σ) *
                  extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ 0) := by
                rcases hψ.1 0 with hIcc | ⟨l, hl, hle⟩
                · exfalso; linarith [hIcc.2, Nat.cast_nonneg (α := ℝ) M]
                · rw [← hle] at hψ0_gt_M ⊢
                  exact htail_pos_seg l ⟨Nat.cast_lt.mp hψ0_gt_M, hl.2⟩
              have hψ1_le_M : ψ 1 ≤ (M : ℝ) := by
                by_contra hgt_M; push Not at hgt_M
                exact mul_neg_of_sign_nonneg_contradiction hδσ
                  (hupper_sign (ψ 1) (hψ.1 1) hgt_M) hψ0_sign.le (by simpa using hψ.2.2 0)
              have hM_same_ψ1 : 0 < extendByZero sys.r N (segment sys.r N y (t + ε)) (M : ℝ) *
                  extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ 1) := by
                have hψ1_ne : extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ 1) ≠ 0 :=
                  hψ.ne_zero (by omega) 1
                rcases eq_or_lt_of_le hψ1_le_M with h1_eq | h1_lt
                · rw [h1_eq]; exact mul_self_pos.mpr hM_ne_ε
                · by_contra hle_p; push Not at hle_p
                  have hneg_p : extendByZero sys.r N (segment sys.r N y (t + ε)) (M : ℝ) *
                      extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ 1) < 0 :=
                    lt_of_le_of_ne hle_p (mul_ne_zero hM_ne_ε hψ1_ne)
                  let ψ' : Fin (k + 2) → ℝ := Fin.cons (M : ℝ) (fun i : Fin (k + 1) ↦ ψ i.succ)
                  have halt' : IsAltSeq (extendByZero sys.r N (segment sys.r N y (t + ε)))
                      (truncKSet (-sys.delay (t + ε)) M) (k + 1) ψ' := by
                    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
                    · refine Fin.cases ?_ (fun j ↦ ?_) i
                      · dsimp [ψ']; rw [Fin.cons_zero]
                        rcases Nat.eq_zero_or_pos M with hM0 | hM_pos
                        · have hd_ε := hdelay.2.2.2 (t + ε)
                          exact Or.inl ⟨by rw [hM0, Nat.cast_zero]; linarith [hd_ε.1],
                            by simp [hM0]⟩
                        · exact Or.inr ⟨M, ⟨hM_pos, le_rfl⟩, rfl⟩
                      · dsimp [ψ']; rw [Fin.cons_succ]
                        have hj_le : ψ j.succ ≤ (M : ℝ) :=
                          (hψ.strictAnti.antitone
                            (show (1 : Fin (k + 2)) ≤ j.succ by change 1 ≤ j.val + 1; omega)).trans
                            hψ1_le_M
                        rcases hψ.1 j.succ with hIcc | ⟨l, hl, hle⟩
                        · exact Or.inl hIcc
                        · rw [← hle] at hj_le ⊢
                          exact Or.inr ⟨l, ⟨hl.1, Nat.cast_le.mp hj_le⟩, rfl⟩
                    · refine Fin.cases ?_ (fun j ↦ ?_) i
                      · dsimp [ψ']
                        rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero,
                          Fin.succ_zero_eq_one]
                        exact h1_lt
                      · dsimp [ψ']
                        rw [Fin.cons_succ, Fin.cons_succ, ← Fin.castSucc_succ]
                        exact hψ.2.1 j.succ
                    · refine Fin.cases ?_ (fun j ↦ ?_) i
                      · dsimp [ψ']
                        rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero,
                          Fin.succ_zero_eq_one]
                        simpa [mul_comm] using hneg_p
                      · dsimp [ψ']
                        rw [Fin.cons_succ, Fin.cons_succ, ← Fin.castSucc_succ]
                        exact hψ.2.2 j.succ
                  have hle_k := natCast_le_signChanges_of_isAltSeq halt'
                  rw [hsc_M_eq] at hle_k
                  exact not_lt_of_ge (Nat.cast_le.mp hle_k) (Nat.lt_succ_self k)
              obtain ⟨n_g, idx_g, hle_Mg, hidx0_neg, htop_zg, hlt_ig, hneg_ig, _, hbot_ig,
                hsc_dg⟩ := exists_greedy_discrete_altSeq M y_t ⟨M, ⟨Nat.zero_le M, le_rfl⟩, hM_ne⟩
              have hidx0_M : idx_g 0 = M := by
                refine le_antisymm (hle_Mg 0) ?_
                by_contra hlt; exact hM_ne (htop_zg M ⟨not_le.mp hlt, le_rfl⟩)
              have hl₀_neg : extendByZero sys.r N y_t (idx_g (Fin.last n_g) : ℝ) ≠ 0 := by
                rcases Fin.eq_zero_or_eq_succ (Fin.last n_g) with h0 | ⟨j', hj'⟩
                · rw [h0]; exact hidx0_neg
                · intro h0; have := hneg_ig j'; rw [← hj', h0, zero_mul] at this
                  exact lt_irrefl 0 this
              obtain ⟨_, θ_t, hθ_t_alt, hθ_t_disc, hθ_t_gt⟩ :=
                exists_strict_altSeq_with_greedy_discrete hdelay hy ht_Icc hk_M
                  hle_Mg hlt_ig hneg_ig hbot_ig hsc_dg hl₀_neg
              have hθ_t0 : θ_t 0 = (M : ℝ) := by
                have := hθ_t_disc 0 (Nat.zero_lt_succ k)
                simpa [hidx0_M] using this
              have hθ_t_last_ne : extendByZero sys.r N y_t (θ_t (Fin.last k)) ≠ 0 := by
                rcases Nat.eq_zero_or_pos k with rfl | hk_pos
                · simpa [hθ_t0] using hM_ne
                · exact hθ_t_alt.ne_zero hk_pos (Fin.last k)
              have hθ_t_bot_sign : 0 < σ * extendByZero sys.r N y_t (θ_t (Fin.last k)) :=
                bottom_node_same_sign_of_eta_strict hdelay (hy.continuousOn_Icc ht_Icc)
                  (fun z hz ↦ Or.inl hz) hk_M hσ hη_strict_s hθ_t_alt hθ_t_gt hθ_t_last_ne
              have hytM_sign : 0 < (-(sys.δ * σ)) * extendByZero sys.r N y_t (M : ℝ) := by
                have hsign_opp : ∀ {c a b : ℝ}, 0 < c * a → b * a < 0 → 0 < (-c) * b := by
                  intro c a b hca hba
                  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hca; exact lt_irrefl 0 hca
                  have hm := mul_neg_of_pos_of_neg hca hba
                  have hpos : 0 < a ^ 2 * ((-c) * b) := by
                    have : (c * a) * (b * a) = -(a ^ 2 * ((-c) * b)) := by ring
                    linarith
                  exact pos_of_mul_pos_right hpos (sq_nonneg a)
                have hsign_same : ∀ {c a b : ℝ}, 0 < c * a → 0 < b * a → 0 < c * b := by
                  intro c a b hca hba
                  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hca; exact lt_irrefl 0 hca
                  have hm := mul_pos hca hba
                  have hpos : 0 < a ^ 2 * (c * b) := by
                    have : (c * a) * (b * a) = a ^ 2 * (c * b) := by ring
                    linarith
                  exact pos_of_mul_pos_right hpos (sq_nonneg a)
                have hψ1_sign := hsign_opp hψ0_sign (by simpa using hψ.2.2 0)
                have hMε_sign := hsign_same hψ1_sign hM_same_ψ1
                exact hsign_same hMε_sign (by simpa [mul_comm] using hM_mul_pos)
              have hprod_t : sys.δ *
                  (extendByZero sys.r N y_t (θ_t (Fin.last k)) *
                    extendByZero sys.r N y_t (θ_t 0)) < 0 := by
                rw [hθ_t0]
                have hm := mul_pos hθ_t_bot_sign hytM_sign
                have hsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
                have hid : (σ * extendByZero sys.r N y_t (θ_t (Fin.last k))) *
                    ((-(sys.δ * σ)) * extendByZero sys.r N y_t (M : ℝ)) =
                    -(σ ^ 2 * (sys.δ * (extendByZero sys.r N y_t (θ_t (Fin.last k)) *
                      extendByZero sys.r N y_t (M : ℝ)))) := by ring
                rw [hid, hsq, one_mul] at hm
                linarith
              rcases Nat.eq_zero_or_pos k with rfl | hk_pos
              · have h0_eq : extendByZero sys.r N y_t (θ_t (Fin.last 0)) *
                    extendByZero sys.r N y_t (θ_t 0) = extendByZero sys.r N y_t (θ_t 0) ^ 2 := by
                  change extendByZero sys.r N y_t (θ_t 0) * _ = _; ring
                rw [h0_eq] at hprod_t
                have hsq_pos : 0 < extendByZero sys.r N y_t (θ_t 0) ^ 2 :=
                  sq_pos_of_ne_zero (by rw [hθ_t0]; exact hM_ne)
                have hδ_neg : sys.δ = -1 := by
                  rcases hf2.1 with h1 | hm1
                  · rw [h1, one_mul] at hprod_t; linarith
                  · exact hm1
                rw [lyapunovVAt_def, lyapunovVAt_def, lyapunovV_def, lyapunovV_def,
                  hδ_neg, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1),
                  ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1), hm_eq, hk_eq,
                  vMinus_succ_eq_of_even ⟨0, rfl⟩]
              · have hend := altSeq_endpoint_sign hk_pos hθ_t_alt
                rcases hf2.1 with hδ1 | hδm1
                · rw [hδ1, one_mul] at hprod_t
                  have hodd_k : Odd k := by
                    rcases Nat.even_or_odd k with he | ho
                    · exact absurd (hend.1 he) (not_lt_of_ge hprod_t.le)
                    · exact ho
                  rw [lyapunovVAt_def, lyapunovVAt_def, lyapunovV_def, lyapunovV_def,
                    hδ1, ite_eq_left rfl, ite_eq_left rfl, hm_eq, hk_eq,
                    vPlus_succ_eq_of_odd hodd_k]
                · rw [hδm1] at hprod_t
                  have heven_k : Even k := by
                    rcases Nat.even_or_odd k with he | ho
                    · exact he
                    · have := hend.2 ho; linarith
                  rw [lyapunovVAt_def, lyapunovVAt_def, lyapunovV_def, lyapunovV_def,
                    hδm1, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1),
                    ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1), hm_eq, hk_eq,
                    vMinus_succ_eq_of_even heven_k]
    · -- Case 3: All discrete nodes y_t(0) = ... = y_t(N) = 0.
      push Not at hdisc_ne
      have hall_zero : ∀ (i : Fin (N + 1)), 0 ≤ i.val → y i t = 0 := by
        intro i _
        rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
        · have hi_eq : i = 0 := Fin.ext hi0
          rw [hi_eq]
          have hseg := segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht_Icc)
            ⟨by linarith [hdelay.1], le_rfl⟩
          rw [add_zero, coord0_eq] at hseg
          have h0 := hdisc_ne 0 ⟨le_rfl, Nat.zero_le N⟩
          simpa [y_t, hseg] using h0
        · have hseg := segment_apply_nat hdelay.1 N (hy.continuousOn_Icc ht_Icc)
            ⟨hi_pos, Nat.lt_succ_iff.mp i.isLt⟩
          rw [coord_of_le _ (Nat.lt_succ_iff.mp i.isLt)] at hseg
          have h0 := hdisc_ne i.val ⟨Nat.zero_le _, Nat.lt_succ_iff.mp i.isLt⟩
          simpa [y_t, hseg] using h0
      rcases hη_dich with ⟨δ₁, hδ₁_pos, _, hη_zero⟩ |
          ⟨δ₁, σ, hδ₁_pos, _, hσ, hη_weak_s, hη_strict_s⟩
      · -- Subcase 3a: y^0 vanishes on (η(t), η(t) + δ₁].
        obtain ⟨ε_η, hε_η_pos, hε_η_tb, hε_η_spec⟩ := hex_eps_eta δ₁ hδ₁_pos
        refine ⟨ε_η, hε_η_pos, hε_η_tb, fun ε hε ↦ ?_⟩
        rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
        · simp
        · have htb : t + ε ≤ b := by linarith [hε.2, hε_η_tb]
          have hte_Icc : t + ε ∈ Icc a b := ⟨by linarith [ht.1, hε.1], htb⟩
          have hy0_η_zero : ∀ u ∈ Icc t (t + ε), y 0 (sys.η u) = 0 := by
            intro u hu
            rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
            · have h1 := right_limit_weak_sign hdelay (hy.continuousOn_Icc ht_Icc) hδ₁_pos
                (σ := 1) (fun s hs ↦ by rw [hη_zero s hs, mul_zero])
              have h2 := right_limit_weak_sign hdelay (hy.continuousOn_Icc ht_Icc) hδ₁_pos
                (σ := -1) (fun s hs ↦ by rw [hη_zero s hs, mul_zero])
              linarith
            · exact hη_zero (sys.η u) (hε_η_spec u ⟨hu_gt, by linarith [hu.2, hε.2]⟩)
          have hpos_all := propagated_sign_of_Icc_zero hf1 hf2 hy ht.1 htb hε.1
            hall_zero (σ := 1) (fun u hu ↦ by rw [hy0_η_zero u hu, mul_zero])
          have hneg_all := propagated_sign_of_Icc_zero hf1 hf2 hy ht.1 htb hε.1
            hall_zero (σ := -1) (fun u hu ↦ by rw [hy0_η_zero u hu, mul_zero])
          have hall_zero_on : ∀ (i : Fin (N + 1)), ∀ u ∈ Icc t (t + ε), y i u = 0 := by
            intro i u hu
            have hd_le : 0 + (N - i.val) ≤ N := by omega
            have h1_ge := hpos_all (N - i.val) hd_le u hu
            have h2_ge := hneg_all (N - i.val) hd_le u hu
            have hfin_eq : (⟨N - (N - i.val), by omega⟩ : Fin (N + 1)) = i :=
              Fin.ext (by dsimp; omega)
            rw [hfin_eq] at h1_ge h2_ge
            rcases hf2.1 with hδ_eq | hδ_eq <;> rw [hδ_eq] at h1_ge h2_ge <;> linarith
          have hsc_le_k : signChanges (extendByZero sys.r N (segment sys.r N y (t + ε)))
              (truncKSet (-sys.delay (t + ε)) N) ≤ (k : ℕ∞) := by
            refine signChanges_le_natCast_of_not_isAltSeq fun ψ hψ ↦ ?_
            have hψ_lt_me : ∀ i : Fin (k + 2), ψ i < -ε := by
              intro i
              have hi_ne : extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ i) ≠ 0 :=
                hψ.ne_zero (by omega) i
              rcases hψ.1 i with hIcc | ⟨l, hl, hle⟩
              · by_contra hge; push Not at hge
                have hd_ε := hdelay.2.2.2 (t + ε)
                have hval : extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ i) =
                    y 0 (t + ε + ψ i) := by
                  rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc hte_Icc)
                    ⟨by linarith [hd_ε.2, hIcc.1], hIcc.2⟩, coord0_eq]
                rw [hval, hall_zero_on 0 (t + ε + ψ i) ⟨by linarith, by linarith [hIcc.2]⟩] at hi_ne
                exact hi_ne rfl
              · exfalso
                rw [← hle, segment_apply_nat hdelay.1 N (hy.continuousOn_Icc hte_Icc) hl,
                  coord_of_le _ hl.2, hall_zero_on ⟨l, Nat.lt_succ_of_le hl.2⟩ (t + ε)
                    (right_mem_Icc.mpr (by linarith [hε.1]))] at hi_ne
                exact hi_ne rfl
            let ψ' : Fin (k + 2) → ℝ := fun i ↦ ψ i + ε
            have hval_shift : ∀ i : Fin (k + 2),
                ψ' i ∈ Icc (-sys.delay t) 0 ∧
                extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ i) =
                  extendByZero sys.r N y_t (ψ' i) := by
              intro i
              have hlt_me := hψ_lt_me i
              have hIcc : ψ i ∈ Icc (-sys.delay (t + ε)) 0 := by
                rcases hψ.1 i with hI | ⟨l, hl, hle⟩
                · exact hI
                · exfalso
                  have h1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl.1
                  linarith
              have hd_ε := hdelay.2.2.2 (t + ε)
              have hη_lt := hdelay.2.2.1 (by linarith : t < t + ε)
              have hmem_t : ψ' i ∈ Icc (-sys.delay t) 0 := by
                have h1 := hIcc.1
                rw [CyclicDDE.delay_def] at h1 ⊢
                exact ⟨by dsimp [ψ']; linarith, by dsimp [ψ']; linarith⟩
              refine ⟨hmem_t, ?_⟩
              rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc hte_Icc)
                  ⟨by linarith [hd_ε.2, hIcc.1], hIcc.2⟩,
                segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht_Icc)
                  ⟨by linarith [hd_t.2, hmem_t.1], hmem_t.2⟩]
              dsimp [ψ']; ring_nf
            have halt' : IsAltSeq (extendByZero sys.r N y_t) (truncKSet (-sys.delay t) N)
                (k + 1) ψ' :=
              ⟨fun i ↦ Or.inl (hval_shift i).1,
               fun i ↦ by dsimp [ψ']; linarith [hψ.2.1 i],
               fun i ↦ by rw [← (hval_shift i.succ).2, ← (hval_shift i.castSucc).2]; exact hψ.2.2 i⟩
            have hle_k := natCast_le_signChanges_of_isAltSeq halt'
            rw [hk_eq] at hle_k
            exact not_lt_of_ge (Nat.cast_le.mp hle_k) (Nat.lt_succ_self k)
          rw [lyapunovVAt_def, lyapunovVAt_def]
          exact lyapunovV_mono_of_signChanges_le (hsc_le_k.trans hk_eq.ge)
      · -- Subcase 3b: y^0 has constant weak sign σ on (η(t), η(t) + δ₁] and strict sign σ
        -- arbitrarily close to η(t).
        obtain ⟨ε_η, hε_η_pos, hε_η_tb, hε_η_spec⟩ := hex_eps_eta δ₁ hδ₁_pos
        refine ⟨ε_η, hε_η_pos, hε_η_tb, fun ε hε ↦ ?_⟩
        rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
        · simp
        · have htb : t + ε ≤ b := by linarith [hε.2, hε_η_tb]
          have hte_Icc : t + ε ∈ Icc a b := ⟨by linarith [ht.1, hε.1], htb⟩
          have hd_ε := hdelay.2.2.2 (t + ε)
          have hη_weak_u : ∀ u ∈ Icc t (t + ε), 0 ≤ σ * y 0 (sys.η u) := by
            intro u hu
            rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
            · exact right_limit_weak_sign hdelay (hy.continuousOn_Icc ht_Icc) hδ₁_pos hη_weak_s
            · exact hη_weak_s (sys.η u) (hε_η_spec u ⟨hu_gt, by linarith [hu.2, hε.2]⟩)
          have hweak_all := propagated_sign_of_Icc_zero hf1 hf2 hy ht.1 htb hε.1
            hall_zero hη_weak_u
          have hδσ : sys.δ * σ = 1 ∨ sys.δ * σ = -1 := by
            rcases hf2.1 with hδ | hδ <;> rcases hσ with hσ' | hσ' <;>
              rw [hδ, hσ'] <;> norm_num
          have hupper_sign : ∀ z ∈ truncKSet (-sys.delay (t + ε)) N, -ε < z →
              0 ≤ (sys.δ * σ) * extendByZero sys.r N (segment sys.r N y (t + ε)) z := by
            intro z hz hz_gt
            rcases hz with hIcc | ⟨l, hl, rfl⟩
            · rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc hte_Icc)
                ⟨by linarith [hd_ε.2, hIcc.1], hIcc.2⟩, coord0_eq]
              have h0 := hweak_all N (by omega) (t + ε + z) ⟨by linarith, by linarith [hIcc.2]⟩
              have hfin0 : (⟨N - N, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by dsimp; omega)
              rw [hfin0] at h0
              simpa [add_assoc] using h0
            · rw [segment_apply_nat hdelay.1 N (hy.continuousOn_Icc hte_Icc) hl, coord_of_le _ hl.2]
              have hl_w := hweak_all (N - l) (by omega) (t + ε)
                (right_mem_Icc.mpr (by linarith [hε.1]))
              have hl2 : l ≤ N := hl.2
              have hfinl : (⟨N - (N - l), by omega⟩ : Fin (N + 1)) =
                  ⟨l, Nat.lt_succ_of_le hl2⟩ := Fin.ext (by dsimp; omega)
              rwa [hfinl] at hl_w
          have hval_shift : ∀ s ∈ truncKSet (-sys.delay (t + ε)) N ∩ Iic (-ε),
              s + ε ∈ Icc (-sys.delay t) 0 ∧
              extendByZero sys.r N (segment sys.r N y (t + ε)) s =
                extendByZero sys.r N y_t (s + ε) := by
            intro s hs
            have hIcc : s ∈ Icc (-sys.delay (t + ε)) 0 := by
              rcases hs.1 with hI | ⟨l, hl, hle⟩
              · exact hI
              · exfalso
                have h1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl.1
                have hs2 : s ≤ -ε := hs.2
                linarith
            have hη_lt := hdelay.2.2.1 (by linarith : t < t + ε)
            have hmem_t : s + ε ∈ Icc (-sys.delay t) 0 := by
              have h1 := hIcc.1
              have hs2 : s ≤ -ε := hs.2
              rw [CyclicDDE.delay_def] at h1 ⊢
              exact ⟨by linarith, by linarith⟩
            refine ⟨hmem_t, ?_⟩
            rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc hte_Icc)
                ⟨by linarith [hd_ε.2, hIcc.1], hIcc.2⟩,
              segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht_Icc)
                ⟨by linarith [hd_t.2, hmem_t.1], hmem_t.2⟩]
            ring_nf
          have hlower_le : signChanges (extendByZero sys.r N (segment sys.r N y (t + ε)))
              (truncKSet (-sys.delay (t + ε)) N ∩ Iic (-ε)) ≤ (k : ℕ∞) := by
            refine signChanges_le_natCast_of_not_isAltSeq fun ψ hψ ↦ ?_
            let ψ' : Fin (k + 2) → ℝ := fun i ↦ ψ i + ε
            have halt' : IsAltSeq (extendByZero sys.r N y_t) (truncKSet (-sys.delay t) N)
                (k + 1) ψ' :=
              ⟨fun i ↦ Or.inl (hval_shift (ψ i) (hψ.1 i)).1,
               fun i ↦ by dsimp [ψ']; linarith [hψ.2.1 i],
               fun i ↦ by
                rw [← (hval_shift (ψ i.succ) (hψ.1 i.succ)).2,
                  ← (hval_shift (ψ i.castSucc) (hψ.1 i.castSucc)).2]
                exact hψ.2.2 i⟩
            have hle_k := natCast_le_signChanges_of_isAltSeq halt'
            rw [hk_eq] at hle_k
            exact not_lt_of_ge (Nat.cast_le.mp hle_k) (Nat.lt_succ_self k)
          have hsc_le_succ := signChanges_le_succ_of_upper_const_sign (c := -ε)
            hδσ hupper_sign hlower_le
          have hfin_ε : signChanges (extendByZero sys.r N (segment sys.r N y (t + ε)))
              (truncKSet (-sys.delay (t + ε)) N) < ⊤ :=
            lt_of_le_of_lt hsc_le_succ (ENat.natCast_lt_top _)
          obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin_ε.ne
          have hm_eq : signChanges (extendByZero sys.r N (segment sys.r N y (t + ε)))
              (truncKSet (-sys.delay (t + ε)) N) = (m : ℕ∞) := hm.symm
          rw [hm_eq] at hsc_le_succ
          have hmk : m ≤ k + 1 := Nat.cast_le.mp hsc_le_succ
          rcases le_or_gt m k with hle_k | hgt_k
          · rw [lyapunovVAt_def, lyapunovVAt_def]
            exact lyapunovV_mono_of_signChanges_le
              (by rw [hm_eq, hk_eq]; exact Nat.cast_le.mpr hle_k)
          · have hm_succ : m = k + 1 := by omega
            subst hm_succ
            obtain ⟨ψ, hψ⟩ := exists_isAltSeq_of_natCast_le_signChanges (k := k + 1)
              (by omega) hm_eq.ge
            have hψ0_gt : -ε < ψ 0 := by
              by_contra hle_me; push Not at hle_me
              have hψ_sub : IsAltSeq (extendByZero sys.r N (segment sys.r N y (t + ε)))
                  (truncKSet (-sys.delay (t + ε)) N ∩ Iic (-ε)) (k + 1) ψ :=
                ⟨fun i ↦ ⟨hψ.1 i, (hψ.strictAnti.antitone (Fin.zero_le i)).trans hle_me⟩,
                 hψ.2.1, hψ.2.2⟩
              have hle_k := (natCast_le_signChanges_of_isAltSeq hψ_sub).trans hlower_le
              exact not_lt_of_ge (Nat.cast_le.mp hle_k) (Nat.lt_succ_self k)
            have hψ0_sign : 0 < (sys.δ * σ) *
                extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ 0) :=
              lt_of_le_of_ne (hupper_sign (ψ 0) (hψ.1 0) hψ0_gt)
                (Ne.symm (mul_ne_zero (by rcases hδσ with h | h <;> rw [h] <;> norm_num)
                  (hψ.ne_zero (by omega) 0)))
            have hψ1_le : ψ 1 ≤ -ε := by
              by_contra hgt_me; push Not at hgt_me
              exact mul_neg_of_sign_nonneg_contradiction hδσ
                (hupper_sign (ψ 1) (hψ.1 1) hgt_me) hψ0_sign.le (by simpa using hψ.2.2 0)
            let θ' : Fin (k + 1) → ℝ := fun i ↦ ψ i.succ + ε
            have hθ'_mem : ∀ i : Fin (k + 1),
                ψ i.succ ∈ truncKSet (-sys.delay (t + ε)) N ∩ Iic (-ε) :=
              fun i ↦ ⟨hψ.1 i.succ, (hψ.strictAnti.antitone
                (show (1 : Fin (k + 2)) ≤ i.succ by change 1 ≤ i.val + 1; omega)).trans hψ1_le⟩
            have hθ'_alt : IsAltSeq (extendByZero sys.r N y_t) (truncKSet (-sys.delay t) N) k θ' :=
              ⟨fun i ↦ Or.inl (hval_shift (ψ i.succ) (hθ'_mem i)).1,
               fun i ↦ by
                dsimp [θ']
                have hlt := hψ.2.1 i.succ
                rw [Fin.castSucc_succ] at hlt
                linarith,
               fun i ↦ by
                rw [← (hval_shift (ψ i.succ.succ) (hθ'_mem i.succ)).2,
                  ← (hval_shift (ψ i.castSucc.succ) (hθ'_mem i.castSucc)).2]
                have halt := hψ.2.2 i.succ
                rwa [Fin.castSucc_succ] at halt⟩
            have hθ'_last_gt : -sys.delay t < θ' (Fin.last k) := by
              have hIcc : ψ (Fin.last k).succ ∈ Icc (-sys.delay (t + ε)) 0 := by
                rcases (hθ'_mem (Fin.last k)).1 with hI | ⟨l, hl, hle⟩
                · exact hI
                · exfalso
                  have h1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl.1
                  have hle_m : ψ (Fin.last k).succ ≤ -ε := (hθ'_mem (Fin.last k)).2
                  have hle' : (l : ℝ) = ψ (Fin.last k).succ := hle
                  linarith
              have hη_lt := hdelay.2.2.1 (by linarith : t < t + ε)
              have h1 := hIcc.1
              rw [CyclicDDE.delay_def] at h1 ⊢
              dsimp [θ']
              rw [Fin.succ_last] at h1
              linarith
            have hθ'_last_ne : extendByZero sys.r N y_t (θ' (Fin.last k)) ≠ 0 := by
              rw [← (hval_shift (ψ (Fin.last k).succ) (hθ'_mem (Fin.last k))).2]
              exact hψ.ne_zero (by omega) (Fin.last k).succ
            have hbot_sign : 0 < σ * extendByZero sys.r N y_t (θ' (Fin.last k)) :=
              bottom_node_same_sign_of_eta_strict hdelay (hy.continuousOn_Icc ht_Icc)
                (fun z hz ↦ Or.inl hz) hk_eq hσ hη_strict_s hθ'_alt hθ'_last_gt hθ'_last_ne
            rw [← (hval_shift (ψ (Fin.last k).succ) (hθ'_mem (Fin.last k))).2,
              Fin.succ_last] at hbot_sign
            have hprod_pos : 0 < sys.δ *
                extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ 0) *
                extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ (Fin.last (k + 1))) := by
              have hm := mul_pos hψ0_sign hbot_sign
              have hsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
              have hid : ((sys.δ * σ) *
                    extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ 0)) *
                  (σ * extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ (Fin.last (k + 1)))) =
                  σ ^ 2 * (sys.δ *
                    extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ 0) *
                    extendByZero sys.r N (segment sys.r N y (t + ε)) (ψ (Fin.last (k + 1)))) := by
                ring
              rw [hid, hsq, one_mul] at hm
              exact hm
            rw [lyapunovVAt_def, lyapunovVAt_def]
            exact lyapunovV_le_of_succ_altSeq_same_delta hf2.1 hk_eq hm_eq hψ hprod_pos

end LocalRightMonotonicity

section GlobalMonotonicity

/-- Theorem 3.3: along any solution $x$ of the unidirectional cyclic
DDE system `\eqref{eq:x_unidir}` on an interval $I$, the discrete Lyapunov functional
$t \mapsto V(x_t, -\tau(t))$ is nonincreasing on $I$. -/
theorem lyapunovVAt_antitone_along_sol {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (h12 : t₁ ≤ t₂) :
    lyapunovVAt sys.δ sys.r N (segment sys.r N x t₂) (-sys.delay t₂) ≤
      lyapunovVAt sys.δ sys.r N (segment sys.r N x t₁) (-sys.delay t₁) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt12
  · exact le_rfl
  · have hx_Icc : IsSolOn sys (Icc t₁ t₂) x := isSolOn_Icc_of_ordConnected hx ht₁ ht₂ hlt12
    have ht₁_Icc : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.mpr hlt12.le
    have ht₂_Icc : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.mpr hlt12.le
    let y := rescaledSol sys (Icc t₁ t₂) x t₁
    have hy : IsSolOn (linearizedCyclicDDE sys (Icc t₁ t₂) x t₁) (Icc t₁ t₂) y :=
      linearReduction_isSolOn hf1 hf2 hdelay hx_Icc (leftClosed_Icc hlt12.le) ht₁_Icc
    have hV_eq : ∀ t ∈ Icc t₁ t₂,
        lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) =
          lyapunovVAt sys.δ sys.r N (segment sys.r N y t) (-sys.delay t) :=
      fun t ht ↦ (linearReduction_signChanges_and_lyapunovV_eq hf1 hdelay hx_Icc
        (leftClosed_Icc hlt12.le) ht₁_Icc ht).2
    rw [hV_eq t₁ ht₁_Icc, hV_eq t₂ ht₂_Icc]
    let V : ℝ → ℕ∞ := fun u ↦ lyapunovVAt sys.δ sys.r N (segment sys.r N y u) (-sys.delay u)
    let S : Set ℝ := {s ∈ Icc t₁ t₂ | ∀ u ∈ Icc t₁ s, V u ≤ V t₁}
    have hS_ne : S.Nonempty := ⟨t₁, ht₁_Icc, fun u hu ↦ by rw [le_antisymm hu.2 hu.1]⟩
    have hS_bdd : BddAbove S := ⟨t₂, fun _ hs ↦ hs.1.2⟩
    let t_star := sSup S
    have ht_star_ge : t₁ ≤ t_star :=
      le_csSup hS_bdd ⟨ht₁_Icc, fun u hu ↦ by rw [le_antisymm hu.2 hu.1]⟩
    have ht_star_le : t_star ≤ t₂ := csSup_le hS_ne fun _ hs ↦ hs.1.2
    have hV_le_lt : ∀ u ∈ Ico t₁ t_star, V u ≤ V t₁ := by
      intro u hu
      obtain ⟨s, hs, hu_lt_s⟩ := exists_lt_of_lt_csSup hS_ne hu.2
      exact hs.2 u ⟨hu.1, hu_lt_s.le⟩
    have hV_star : V t_star ≤ V t₁ := by
      rcases eq_or_lt_of_le ht_star_ge with h_eq | h_gt
      · rw [← h_eq]
      · let sn : ℕ → ℝ := fun n ↦ t_star - (t_star - t₁) / (n + 2 : ℝ)
        have hsn_mem : ∀ n : ℕ, sn n ∈ Ico t₁ t_star := fun n ↦ by
          have hpos_n : (0 : ℝ) < (n + 2 : ℝ) := by positivity
          have hdiv_pos : 0 < (t_star - t₁) / (n + 2 : ℝ) := div_pos (sub_pos.mpr h_gt) hpos_n
          have hdiv_le : (t_star - t₁) / (n + 2 : ℝ) ≤ t_star - t₁ :=
            div_le_self (sub_nonneg.mpr ht_star_ge) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact ⟨by dsimp [sn]; linarith, by dsimp [sn]; linarith⟩
        have hsn_tendsto : Tendsto sn atTop (𝓝[Icc t₁ t₂] t_star) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : Tendsto (fun n : ℕ ↦ (t_star - t₁) / (n + 2 : ℝ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa [sn] using tendsto_const_nhds.sub h0
          · filter_upwards with n
            exact ⟨(hsn_mem n).1, (hsn_mem n).2.le.trans ht_star_le⟩
        have hcont_seg := continuousOn_segment_Icc
          (sys := linearizedCyclicDDE sys (Icc t₁ t₂) x t₁) hdelay hy
        have hφ_lim : Tendsto (fun n ↦ segment sys.r N y (sn n)) atTop
            (𝓝 (segment sys.r N y t_star)) :=
          (hcont_seg t_star ⟨ht_star_ge, ht_star_le⟩).tendsto.comp hsn_tendsto
        have hcont_nd : Continuous (fun u ↦ -sys.delay u) := by
          have heq : (fun u ↦ -sys.delay u) = fun u ↦ sys.η u - u := by
            ext u; rw [CyclicDDE.delay_def]; ring
          rw [heq]; exact hdelay.2.1.sub continuous_id
        have ha_lim : Tendsto (fun n ↦ -sys.delay (sn n)) atTop (𝓝 (-sys.delay t_star)) :=
          hcont_nd.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hsn_tendsto)
        have ha_Ico : ∀ u : ℝ, -sys.delay u ∈ Ico (-sys.r) 0 := fun u ↦ by
          have hd := hdelay.2.2.2 u
          exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
        have hlsc := lyapunovVAt_le_liminf hf2.1 hdelay.1 (ha_Ico t_star)
          (fun n ↦ ha_Ico (sn n)) hφ_lim ha_lim
        have hliminf_le : Filter.liminf (fun n ↦ V (sn n)) atTop ≤ V t₁ :=
          Filter.liminf_le_of_frequently_le'
            (Filter.Eventually.frequently (Filter.Eventually.of_forall
              fun n ↦ hV_le_lt (sn n) (hsn_mem n)))
        exact hlsc.trans hliminf_le
    have ht_star_eq : t_star = t₂ := by
      refine le_antisymm ht_star_le ?_
      by_contra hlt_star; push Not at hlt_star
      obtain ⟨ε_star, hε_pos, hε_tb, hε_spec⟩ :=
        local_right_lyapunovVAt_antitone hf1 hf2 hdelay hy ⟨ht_star_ge, hlt_star⟩
      have hmem_S : t_star + ε_star ∈ S := by
        refine ⟨⟨by linarith, hε_tb⟩, fun u hu ↦ ?_⟩
        rcases lt_or_ge u t_star with hu_lt | hu_ge
        · exact hV_le_lt u ⟨hu.1, hu_lt⟩
        · have hstep := hε_spec (u - t_star) ⟨by linarith, by linarith [hu.2]⟩
          have hu_eq : t_star + (u - t_star) = u := by ring
          rw [hu_eq] at hstep
          exact hstep.trans hV_star
      have hle_sup := le_csSup hS_bdd hmem_S
      linarith
    rw [← ht_star_eq]
    exact hV_star

end GlobalMonotonicity

end Papers.arxiv_2502_03648
