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

import Papers.arxiv_2502_03648.LinearDynamicsHelpers
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Local Strict-Dropping Mechanisms for the Discrete Lyapunov Functional

Reusable local strict-dropping lemmas for the discrete Lyapunov functional $V(y_t, -\tau(t))$
along solutions of unidirectional cyclic DDEs, shared between Theorem 3.4 (`Dropping.lean`,
) and Theorem 3.5 (`Regularization.lean`,
).

## Main declarations

- `mul_pos_of_same_sign`, `mul_neg_of_opp_sign`, `lyapunovV_lt_of_add_two_le`,
  `nat_mem_truncKSet`, `truncKSet_bounds`, `segment_apply_nat_all`, `segment_apply_neg_delay`:
  sign-product, truncated-domain, and segment-evaluation utilities.
- `simple_zero_sign_around`: strict opposite signs on either side of a simple zero.
- `strict_drop_of_interior_triplet_drop`: strict increase of $V$ from an interior triple
  $(j, j + 1, j + 2)$ with signs $+\sigma, -\sigma, +\sigma$ immediately to the left of $t$.
- `strict_drop_of_last_boundary_flip`: strict increase of $V$ when $y_t(N) = 0$ and the boundary
  signs flip at $N - 1, N, -\tau$ immediately to the left of $t$.
- `strict_drop_of_eta_sign_change_and_boundary_flip`: strict increase of $V$ when $y^0$ changes
  sign across $\eta(t)$ with matching boundary sign flip immediately to the left of $t$.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 3.1, Theorem 3.4 and Theorem 3.5: shared local sign-change increase arguments.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

section DroppingBasicHelpers

/-- Product of two reals with the same strict sign $\sigma \in \{1, -1\}$ is positive. -/
lemma mul_pos_of_same_sign {σ a b : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha : 0 < σ * a) (hb : 0 < σ * b) : 0 < a * b := by
  have hm := mul_pos ha hb
  have hsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hid : (σ * a) * (σ * b) = σ ^ 2 * (a * b) := by ring
  rwa [hid, hsq, one_mul] at hm

/-- Product of two reals with opposite strict signs $\sigma, -\sigma \in \{1, -1\}$ is negative. -/
lemma mul_neg_of_opp_sign {σ a b : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha : 0 < σ * a) (hb : 0 < (-σ) * b) : a * b < 0 := by
  have hm := mul_pos ha hb
  have hsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hid : (σ * a) * ((-σ) * b) = -(σ ^ 2 * (a * b)) := by ring
  rw [hid, hsq, one_mul] at hm
  linarith

private lemma mul_neg_of_pos_same_sign_left {u v w : ℝ} (hv : 0 < v * w) (hu : u * v < 0) :
    u * w < 0 := by
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hv; exact lt_irrefl 0 hv
  have hprod := mul_neg_of_neg_of_pos hu hv
  have hid : (u * v) * (v * w) = v ^ 2 * (u * w) := by ring
  rw [hid] at hprod
  by_contra hge; push Not at hge
  exact not_lt_of_ge (mul_nonneg (sq_nonneg v) hge) hprod

/-- Strict increase of $V$ when $\mathrm{sc}(\psi, B) \ge \mathrm{sc}(\varphi, A) + 2$. -/
lemma lyapunovV_lt_of_add_two_le {δ : ℝ} {φ ψ : ℝ → ℝ} {A B : Set ℝ} {k : ℕ}
    (hk : signChanges φ A = (k : ℕ∞))
    (hB : ((k + 2 : ℕ) : ℕ∞) ≤ signChanges ψ B) :
    lyapunovV δ φ A < lyapunovV δ ψ B := by
  rw [lyapunovV_def, lyapunovV_def, hk]
  split_ifs
  · exact (vPlus_lt_vPlus_add_two k).trans_le (vPlus_mono hB)
  · exact (vMinus_lt_vMinus_add_two k).trans_le (vMinus_mono hB)

private lemma truncKSet_subset_KSet {r a : ℝ} {N : ℕ} (ha : -r ≤ a) :
    truncKSet a N ⊆ KSet r N := by
  intro s hs
  rcases hs with hsIcc | hNat
  · exact Or.inl ⟨ha.trans hsIcc.1, hsIcc.2⟩
  · exact Or.inr hNat

/-- Every integer $m \in \{0, \dots, N\}$ lies in `truncKSet a N` when $a \le 0$. -/
lemma nat_mem_truncKSet {a : ℝ} (ha : a ≤ 0) {N m : ℕ} (hm : m ≤ N) :
    (m : ℝ) ∈ truncKSet a N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Nat.cast_zero]; exact Or.inl ⟨ha, le_rfl⟩
  · exact Or.inr ⟨m, ⟨hm_pos, hm⟩, rfl⟩

/-- Every point of `truncKSet a N` lies in $[a, N]$ when $a \le 0$. -/
lemma truncKSet_bounds {a : ℝ} (ha : a ≤ 0) (N : ℕ) :
    ∀ x ∈ truncKSet a N, a ≤ x ∧ x ≤ (N : ℝ) := by
  intro x hx
  rcases hx with hxIcc | ⟨k, hk, rfl⟩
  · exact ⟨hxIcc.1, hxIcc.2.trans (Nat.cast_nonneg N)⟩
  · exact ⟨ha.trans (Nat.cast_nonneg k), Nat.cast_le.mpr hk.2⟩

/-- Evaluation of $y_t$ at any discrete index $m \in \{0, \dots, N\}$. -/
lemma segment_apply_nat_all {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {y : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hy : IsSolOn sys I y)
    {t : ℝ} (ht : t ∈ I) {m : ℕ} (hm : m ≤ N) :
    extendByZero sys.r N (segment sys.r N y t) (m : ℝ) = coord N y m t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Nat.cast_zero, segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht)
      ⟨by linarith [hdelay.1], le_rfl⟩, add_zero]
  · exact segment_apply_nat hdelay.1 N (hy.continuousOn_Icc ht) ⟨hm_pos, hm⟩

/-- Evaluation of $y_t$ at the delayed endpoint $-\tau(t)$ equals $y^0(\eta(t))$. -/
lemma segment_apply_neg_delay {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {y : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hy : IsSolOn sys I y)
    {t : ℝ} (ht : t ∈ I) :
    extendByZero sys.r N (segment sys.r N y t) (-sys.delay t) = y 0 (sys.η t) := by
  have hd := hdelay.2.2.2 t
  rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht)
    ⟨by linarith [hd.2], by linarith [hd.1]⟩, coord_of_le _ (Nat.zero_le N),
    CyclicDDE.delay_def]
  have heq : t + -(t - sys.η t) = sys.η t := by ring
  rw [heq]; rfl

private lemma eventually_neg_delay_lt {N : ℕ} {sys : CyclicDDE N} (hdelay : sys.IsValidDelay)
    {t c : ℝ} (hc : -sys.delay t < c) :
    ∃ δ > 0, ∀ s ∈ Ioo (t - δ) (t + δ), -sys.delay s < c := by
  have hcont : Continuous (fun s ↦ -sys.delay s) := by
    have heq : (fun s ↦ -sys.delay s) = fun s ↦ sys.η s - s := by
      ext s; rw [CyclicDDE.delay_def]; ring
    rw [heq]; exact hdelay.2.1.sub continuous_id
  have hev := (hcont.continuousAt.tendsto.eventually (Iio_mem_nhds hc))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hev
  refine ⟨δ, hδ_pos, fun s hs ↦ hδ_spec ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma isAltSeq_persist_left {N : ℕ} {sys : CyclicDDE N} {a b t : ℝ}
    {y : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hy : IsSolOn sys (Icc a b) y)
    (ht : t ∈ Icc a b) {k : ℕ} (hk : 1 ≤ k) {θ : Fin (k + 1) → ℝ}
    (halt : IsAltSeq (extendByZero sys.r N (segment sys.r N y t))
      (truncKSet (-sys.delay t) N) k θ)
    (hleft : -sys.delay t < θ (Fin.last k)) :
    ∃ δ > 0, ∀ s ∈ Ioo (t - δ) (t + δ) ∩ Icc a b,
      -sys.delay s < θ (Fin.last k) ∧
      (∀ i : Fin (k + 1),
        0 < extendByZero sys.r N (segment sys.r N y s) (θ i) *
          extendByZero sys.r N (segment sys.r N y t) (θ i)) ∧
      IsAltSeq (extendByZero sys.r N (segment sys.r N y s))
        (truncKSet (-sys.delay s) N) k θ := by
  have hd_t := hdelay.2.2.2 t
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := eventually_neg_delay_lt hdelay hleft
  obtain ⟨δ₂, hδ₂_pos, hδ₂_spec⟩ := eventually_segment_mul_pos_of_ne_zero hdelay hy ht
    (fun i ↦ truncKSet_subset_KSet (by linarith [hd_t.2]) (halt.1 i))
    (fun i ↦ halt.ne_zero hk i)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s hs ↦ ?_⟩
  have hs1 : s ∈ Ioo (t - δ₁) (t + δ₁) :=
    ⟨by linarith [hs.1.1, min_le_left δ₁ δ₂], by linarith [hs.1.2, min_le_left δ₁ δ₂]⟩
  have hs2 : s ∈ Ioo (t - δ₂) (t + δ₂) ∩ Icc a b :=
    ⟨⟨by linarith [hs.1.1, min_le_right δ₁ δ₂], by linarith [hs.1.2, min_le_right δ₁ δ₂]⟩, hs.2⟩
  have hlt_s : -sys.delay s < θ (Fin.last k) := hδ₁_spec s hs1
  have hsame : ∀ i : Fin (k + 1),
      0 < extendByZero sys.r N (segment sys.r N y s) (θ i) *
        extendByZero sys.r N (segment sys.r N y t) (θ i) := hδ₂_spec s hs2
  refine ⟨hlt_s, hsame, ⟨fun i ↦ ?_, halt.2.1, fun i ↦ ?_⟩⟩
  · rcases halt.1 i with hIcc | hNat
    · exact Or.inl ⟨hlt_s.le.trans (halt.strictAnti.antitone (Fin.le_last i)), hIcc.2⟩
    · exact Or.inr hNat
  · have h1 := hsame i.succ
    have h2 := hsame i.castSucc
    have h3 := halt.2.2 i
    have hprod := mul_neg_of_pos_of_neg (mul_pos h1 h2) h3
    have hid :
        ((extendByZero sys.r N (segment sys.r N y s) (θ i.succ) *
            extendByZero sys.r N (segment sys.r N y t) (θ i.succ)) *
          (extendByZero sys.r N (segment sys.r N y s) (θ i.castSucc) *
            extendByZero sys.r N (segment sys.r N y t) (θ i.castSucc))) *
        (extendByZero sys.r N (segment sys.r N y t) (θ i.succ) *
          extendByZero sys.r N (segment sys.r N y t) (θ i.castSucc)) =
        (extendByZero sys.r N (segment sys.r N y t) (θ i.succ) ^ 2 *
          extendByZero sys.r N (segment sys.r N y t) (θ i.castSucc) ^ 2) *
        (extendByZero sys.r N (segment sys.r N y s) (θ i.succ) *
          extendByZero sys.r N (segment sys.r N y s) (θ i.castSucc)) := by ring
    rw [hid] at hprod
    by_contra hge; push Not at hge
    exact not_lt_of_ge (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hge) hprod

/-- If a function $g$ has $g(u) = 0$ and nonzero derivative $d \ne 0$ at $u$, then for
$\sigma_1 = \text{if } d < 0 \text{ then } 1 \text{ else } -1$, $g$ has strict sign $\sigma_1$
immediately to the left of $u$ and strict sign $-\sigma_1$ immediately to the right of $u$. -/
lemma simple_zero_sign_around {g : ℝ → ℝ} {u d : ℝ}
    (hd : HasDerivAt g d u) (hgu : g u = 0) (hd_ne : d ≠ 0) :
    let σ₁ : ℝ := if d < 0 then 1 else -1
    (σ₁ = 1 ∨ σ₁ = -1) ∧ 0 < (-σ₁) * d ∧
    ∃ δ > 0, (∀ s ∈ Ioo (u - δ) u, 0 < σ₁ * g s) ∧
      (∀ s ∈ Ioo u (u + δ), 0 < (-σ₁) * g s) := by
  intro σ₁
  have hσ₁ : σ₁ = 1 ∨ σ₁ = -1 := by dsimp [σ₁]; split_ifs <;> simp
  have hσd : 0 < (-σ₁) * d := by
    dsimp [σ₁]
    split_ifs with hneg
    · linarith
    · have hpos : 0 < d := lt_of_le_of_ne (not_lt.mp hneg) hd_ne.symm
      linarith
  have hd_mul : HasDerivAt (fun s ↦ (-σ₁) * g s) ((-σ₁) * d) u := hd.const_mul (-σ₁)
  rw [hasDerivAt_iff_tendsto_slope] at hd_mul
  have hev := hd_mul.eventually (Ioi_mem_nhds (half_lt_self hσd))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hev
  refine ⟨hσ₁, hσd, δ, hδ_pos, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hdist : dist s u < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsl := hδ_spec hdist hs.2.ne
    rw [slope_def_field, hgu, mul_zero, sub_zero] at hsl
    have hsu : s - u < 0 := sub_neg.mpr hs.2
    have hpos_rhs : 0 < ((-σ₁) * g s) / (s - u) := lt_trans (half_pos hσd) hsl
    have hneg_num : (-σ₁) * g s < 0 := by
      rw [div_pos_iff] at hpos_rhs
      rcases hpos_rhs with ⟨_, hgt⟩ | ⟨hlt, _⟩
      · linarith
      · exact hlt
    linarith
  · have hdist : dist s u < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsl := hδ_spec hdist hs.1.ne'
    rw [slope_def_field, hgu, mul_zero, sub_zero] at hsl
    have hsu : 0 < s - u := sub_pos.mpr hs.1
    have hpos_rhs : 0 < ((-σ₁) * g s) / (s - u) := lt_trans (half_pos hσd) hsl
    exact (div_pos_iff_of_pos_right hsu).mp hpos_rhs

private lemma exists_left_sample {a t δ₀ δ₁ δ₂ : ℝ} (hat : a < t)
    (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ s ∈ Ioo a t, s ∈ Ioo (t - δ₀) t ∧ s ∈ Ioo (t - δ₁) t ∧ s ∈ Ioo (t - δ₂) t := by
  let δ := min (min (t - a) δ₀) (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr hat) hδ₀) (lt_min hδ₁ hδ₂)
  have h1 : δ ≤ t - a := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t - δ / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma lyapunovVAt_lt_of_succ_and_boundary_flip {N : ℕ} {sys : CyclicDDE N}
    (hf2 : sys.HasFeedback) (hdelay : sys.IsValidDelay) {y : Fin (N + 1) → ℝ → ℝ}
    {t s : ℝ} {k : ℕ}
    (hk_eq : signChanges (extendByZero sys.r N (segment sys.r N y t))
      (truncKSet (-sys.delay t) N) = (k : ℕ∞))
    (hsc_ge : ((k + 1 : ℕ) : ℕ∞) ≤ signChanges (extendByZero sys.r N (segment sys.r N y s))
      (truncKSet (-sys.delay s) N))
    (hbound : sys.δ * extendByZero sys.r N (segment sys.r N y s) (N : ℝ) *
      extendByZero sys.r N (segment sys.r N y s) (-sys.delay s) < 0) :
    lyapunovVAt sys.δ sys.r N (segment sys.r N y t) (-sys.delay t) <
      lyapunovVAt sys.δ sys.r N (segment sys.r N y s) (-sys.delay s) := by
  have hd_s := hdelay.2.2.2 s
  rcases eq_top_or_lt_top (signChanges (extendByZero sys.r N (segment sys.r N y s))
      (truncKSet (-sys.delay s) N)) with htop | hfin_s
  · rw [lyapunovVAt_def, lyapunovVAt_def]
    have hV_s_top : lyapunovV sys.δ (extendByZero sys.r N (segment sys.r N y s))
        (truncKSet (-sys.delay s) N) = ⊤ := by
      rw [lyapunovV_def, htop]; split_ifs <;> rfl
    rw [hV_s_top, lyapunovV_lt_top_iff, hk_eq]
    exact ENat.natCast_lt_top k
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin_s.ne
    have hm_eq : signChanges (extendByZero sys.r N (segment sys.r N y s))
        (truncKSet (-sys.delay s) N) = (m : ℕ∞) := hm.symm
    have hkm : k + 1 ≤ m := by rw [hm_eq] at hsc_ge; exact Nat.cast_le.mp hsc_ge
    have hpar := odd_or_even_of_boundary_sign hf2.1
      (Or.inl ⟨le_rfl, by linarith [hd_s.1]⟩ : -sys.delay s ∈ truncKSet (-sys.delay s) N)
      (nat_mem_truncKSet (a := -sys.delay s) (by linarith [hd_s.1]) le_rfl)
      (truncKSet_bounds (by linarith [hd_s.1]) N) hbound hm_eq
    rw [lyapunovVAt_def, lyapunovVAt_def]
    exact lyapunovV_lt_of_succ_le_and_parity hf2.1 hk_eq hm_eq hkm hpar

/-- Local strict-dropping mechanism at an interior triplet $(j, j + 1, j + 2)$ with $j + 2 \le N$:
if $y_t(j + 1) = 0$, $0 < \sigma y_t(j + 2)$, $0 \le \sigma y_t(j)$, and for all sufficiently small
$\varepsilon > 0$ the three nodes $y_{t - \varepsilon}(j), y_{t - \varepsilon}(j + 1),
y_{t - \varepsilon}(j + 2)$ have strict signs $+\sigma, -\sigma, +\sigma$, then there exists
$s \in (a, t)$ with $V(y_t, -\tau(t)) < V(y_s, -\tau(s))$. -/
lemma strict_drop_of_interior_triplet_drop {N : ℕ} {sys : CyclicDDE N} {a b t : ℝ}
    {y : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hy : IsSolOn sys (Icc a b) y)
    (hat : a < t) (htb : t ≤ b)
    (hfin : signChangesAt sys.r N (segment sys.r N y t) (-sys.delay t) < ⊤)
    {j : ℕ} (hj : j + 2 ≤ N) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hj0_weak : 0 ≤ σ * extendByZero sys.r N (segment sys.r N y t) (j : ℝ))
    (hj1_zero : extendByZero sys.r N (segment sys.r N y t) ((j + 1 : ℕ) : ℝ) = 0)
    (hj2_pos : 0 < σ * extendByZero sys.r N (segment sys.r N y t) ((j + 2 : ℕ) : ℝ))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsign_left : ∀ s ∈ Ioo (t - δ₀) t,
      0 < σ * extendByZero sys.r N (segment sys.r N y s) (j : ℝ) ∧
      0 < (-σ) * extendByZero sys.r N (segment sys.r N y s) ((j + 1 : ℕ) : ℝ) ∧
      0 < σ * extendByZero sys.r N (segment sys.r N y s) ((j + 2 : ℕ) : ℝ)) :
    ∃ s ∈ Ioo a t,
      lyapunovVAt sys.δ sys.r N (segment sys.r N y t) (-sys.delay t) <
        lyapunovVAt sys.δ sys.r N (segment sys.r N y s) (-sys.delay s) := by
  have ht_Icc : t ∈ Icc a b := ⟨hat.le, htb⟩
  have hd_t := hdelay.2.2.2 t
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hj2_ne : extendByZero sys.r N (segment sys.r N y t) ((j + 2 : ℕ) : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hj2_pos; exact lt_irrefl 0 hj2_pos
  have hj2_mem_t : ((j + 2 : ℕ) : ℝ) ∈ truncKSet (-sys.delay t) N :=
    nat_mem_truncKSet (by linarith [hd_t.1]) hj
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  have hk_eq : signChanges (extendByZero sys.r N (segment sys.r N y t))
      (truncKSet (-sys.delay t) N) = (k : ℕ∞) := hk.symm
  have hsp_t := signChanges_eq_add_of_ne_zero (φ := extendByZero sys.r N (segment sys.r N y t))
    hj2_mem_t hj2_ne
  have hfinL : signChanges (extendByZero sys.r N (segment sys.r N y t))
      (truncKSet (-sys.delay t) N ∩ Iic ((j + 2 : ℕ) : ℝ)) < ⊤ :=
    lt_of_le_of_lt (signChanges_mono_set inter_subset_left) (hk_eq ▸ ENat.natCast_lt_top k)
  have hfinR : signChanges (extendByZero sys.r N (segment sys.r N y t))
      (truncKSet (-sys.delay t) N ∩ Ici ((j + 2 : ℕ) : ℝ)) < ⊤ :=
    lt_of_le_of_lt (signChanges_mono_set inter_subset_left) (hk_eq ▸ ENat.natCast_lt_top k)
  obtain ⟨kL, hkL⟩ := ENat.ne_top_iff_exists.mp hfinL.ne
  obtain ⟨kR, hkR⟩ := ENat.ne_top_iff_exists.mp hfinR.ne
  have hk_sum : k = kL + kR := by
    have h1 : (k : ℕ∞) = (kL : ℕ∞) + (kR : ℕ∞) := by rw [← hk_eq, hsp_t, ← hkL, ← hkR]
    exact_mod_cast h1
  -- Persistence of left part (length kL) into A_s ∩ Iic j:
  have hex_δL : ∃ δL > 0, ∀ s ∈ Ioo (t - δL) t ∩ Ioo (t - δ₀) t ∩ Icc a b,
      (kL : ℕ∞) ≤ signChanges (extendByZero sys.r N (segment sys.r N y s))
        (truncKSet (-sys.delay s) N ∩ Iic (j : ℝ)) := by
    cases kL with
    | zero => exact ⟨1, zero_lt_one, fun _ _ ↦ zero_le⟩
    | succ kL' =>
      have hkL_pos : 1 ≤ kL' + 1 := Nat.succ_pos kL'
      obtain ⟨θ, halt⟩ := exists_isAltSeq_of_natCast_le_signChanges hkL_pos hkL.le
      -- Shift bottom node off -delay t if needed:
      have hex_strict : ∃ θ' : Fin (kL' + 2) → ℝ,
          IsAltSeq (extendByZero sys.r N (segment sys.r N y t))
            (truncKSet (-sys.delay t) N ∩ Iic ((j + 2 : ℕ) : ℝ)) (kL' + 1) θ' ∧
          -sys.delay t < θ' (Fin.last (kL' + 1)) := by
        have hge : -sys.delay t ≤ θ (Fin.last (kL' + 1)) :=
          (truncKSet_bounds (by linarith [hd_t.1]) N _ (halt.1 (Fin.last (kL' + 1))).1).1
        rcases lt_or_eq_of_le hge with hlt | heq
        · exact ⟨θ, halt, hlt⟩
        · have hprev_gt : -sys.delay t < θ ⟨kL', by omega⟩ := by
            have h2 := halt.2.1 ⟨kL', by omega⟩
            have hsuc : (⟨kL', by omega⟩ : Fin (kL' + 1)).succ = Fin.last (kL' + 1) := by
              ext; dsimp
            rw [hsuc, ← heq] at h2; exact h2
          let b' := min 0 (θ ⟨kL', by omega⟩)
          have hab' : -sys.delay t < b' := lt_min (by linarith [hd_t.1]) hprev_gt
          have hprod_neg : extendByZero sys.r N (segment sys.r N y t) (-sys.delay t) *
              extendByZero sys.r N (segment sys.r N y t) (θ ⟨kL', by omega⟩) < 0 := by
            have h2 := halt.2.2 ⟨kL', by omega⟩
            have hsuc : (⟨kL', by omega⟩ : Fin (kL' + 1)).succ = Fin.last (kL' + 1) := by
              ext; dsimp
            rw [hsuc, ← heq] at h2; exact h2
          have hcont : ContinuousOn (fun w ↦ extendByZero sys.r N (segment sys.r N y t) w *
              extendByZero sys.r N (segment sys.r N y t) (θ ⟨kL', by omega⟩))
              (Icc (-sys.delay t) b') := by
            have hcomp : ContinuousOn (extendByZero sys.r N (segment sys.r N y t))
                (Icc (-sys.delay t) b') := by
              have hcongr : EqOn (extendByZero sys.r N (segment sys.r N y t))
                  (fun w ↦ coord N y 0 (t + w)) (Icc (-sys.delay t) b') := fun w hw ↦
                segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht_Icc)
                  ⟨by linarith [hd_t.2, hw.1], hw.2.trans (min_le_left _ _)⟩
              exact ((hy.continuousOn_Icc ht_Icc).comp
                (continuous_const.add continuous_id).continuousOn
                fun w hw ↦ by
                  dsimp only [Pi.add_apply, id_eq]
                  exact ⟨by linarith [hd_t.2, hw.1],
                    by linarith [hw.2.trans (min_le_left _ _)]⟩).congr hcongr
            exact hcomp.mul continuousOn_const
          have hev := (hcont (-sys.delay t) ⟨le_rfl, hab'.le⟩).tendsto.eventually
            (Iio_mem_nhds hprod_neg)
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          obtain ⟨δ', hδ'_pos, hδ'_spec⟩ := hev
          let c := -sys.delay t + min ((b' - (-sys.delay t)) / 2) (δ' / 2)
          have hc_gt : -sys.delay t < c := by
            have := lt_min (half_pos (sub_pos.mpr hab')) (half_pos hδ'_pos)
            dsimp [c]; linarith
          have hc_lt : c < b' := by
            have h1 : min ((b' - (-sys.delay t)) / 2) (δ' / 2) ≤ (b' - (-sys.delay t)) / 2 :=
              min_le_left _ _
            dsimp [c]; linarith [half_lt_self (sub_pos.mpr hab')]
          have hc_neg : extendByZero sys.r N (segment sys.r N y t) c *
              extendByZero sys.r N (segment sys.r N y t) (θ ⟨kL', by omega⟩) < 0 := by
            refine hδ'_spec ?_ ⟨hc_gt.le, hc_lt.le⟩
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_gt)]
            have h1 : min ((b' - (-sys.delay t)) / 2) (δ' / 2) ≤ δ' / 2 := min_le_right _ _
            dsimp [c]; linarith [half_lt_self hδ'_pos]
          refine ⟨Function.update θ (Fin.last (kL' + 1)) c,
            ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
          · by_cases hi : i = Fin.last (kL' + 1)
            · subst hi; rw [Function.update_self]
              exact ⟨Or.inl ⟨hc_gt.le, hc_lt.le.trans (min_le_left _ _)⟩,
                (hc_lt.le.trans (min_le_left _ _)).trans (Nat.cast_nonneg _)⟩
            · rw [Function.update_of_ne hi]; exact halt.1 i
          · by_cases hi : i.succ = Fin.last (kL' + 1)
            · have hic : i.castSucc ≠ Fin.last (kL' + 1) := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              have hieq : i.castSucc = ⟨kL', by omega⟩ := by
                have := congrArg Fin.val hi; ext; dsimp at this ⊢; omega
              rw [hi, Function.update_self, Function.update_of_ne hic, hieq]
              exact hc_lt.trans_le (min_le_right _ _)
            · have hic : i.castSucc ≠ Fin.last (kL' + 1) := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [Function.update_of_ne hi, Function.update_of_ne hic]; exact halt.2.1 i
          · by_cases hi : i.succ = Fin.last (kL' + 1)
            · have hic : i.castSucc ≠ Fin.last (kL' + 1) := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              have hieq : i.castSucc = ⟨kL', by omega⟩ := by
                have := congrArg Fin.val hi; ext; dsimp at this ⊢; omega
              rw [hi, Function.update_self, Function.update_of_ne hic, hieq]; exact hc_neg
            · have hic : i.castSucc ≠ Fin.last (kL' + 1) := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [Function.update_of_ne hi, Function.update_of_ne hic]; exact halt.2.2 i
          · rw [Function.update_self]; exact hc_gt
      obtain ⟨θ', halt', hleft'⟩ := hex_strict
      obtain ⟨δL, hδL_pos, hδL_spec⟩ := isAltSeq_persist_left hdelay hy ht_Icc hkL_pos
        (halt'.mono_set inter_subset_left) hleft'
      refine ⟨δL, hδL_pos, fun s hs ↦ ?_⟩
      obtain ⟨hlt_s, hsame_s, halt_s⟩ := hδL_spec s ⟨⟨hs.1.1.1, by linarith [hs.1.1.2]⟩, hs.2⟩
      obtain ⟨hsj_pos, _, _⟩ := hsign_left s hs.1.2
      have hne_j1 : ∀ i : Fin (kL' + 2), θ' i ≠ ((j + 1 : ℕ) : ℝ) := fun i h ↦
        halt'.ne_zero hkL_pos i (by rwa [h])
      have hle_j_of_lt : ∀ x ∈ truncKSet (-sys.delay t) N,
          x ≤ ((j + 2 : ℕ) : ℝ) → x ≠ ((j + 2 : ℕ) : ℝ) → x ≠ ((j + 1 : ℕ) : ℝ) →
          x ≤ (j : ℝ) := by
        intro x hx hxle hne2 hne1
        rcases hx with hxIcc | ⟨m, _, rfl⟩
        · exact hxIcc.2.trans (Nat.cast_nonneg j)
        · have hm2 : m ≤ j + 2 := Nat.cast_le.mp hxle
          have hm_ne2 : m ≠ j + 2 := fun h ↦ hne2 (by dsimp only; exact_mod_cast h)
          have hm_ne1 : m ≠ j + 1 := fun h ↦ hne1 (by dsimp only; exact_mod_cast h)
          exact Nat.cast_le.mpr (by omega)
      by_cases htop : θ' 0 = ((j + 2 : ℕ) : ℝ)
      · -- Replace θ' 0 = j + 2 by j (same strict sign +σ at s!):
        have hsucc_lt_j : ∀ i : Fin (kL' + 1), θ' i.succ < (j : ℝ) := by
          intro i
          have hlt2 : θ' i.succ < ((j + 2 : ℕ) : ℝ) := by
            rw [← htop]; exact halt'.strictAnti (Fin.succ_pos i)
          have hle_j : θ' i.succ ≤ (j : ℝ) :=
            hle_j_of_lt _ (halt'.1 i.succ).1 hlt2.le hlt2.ne (hne_j1 i.succ)
          refine lt_of_le_of_ne hle_j fun heq_j ↦ ?_
          have hi0 : i = 0 := by
            by_contra hne0
            have h0lt : (0 : Fin (kL' + 1)) < i := Fin.pos_iff_ne_zero.mpr hne0
            have h1lt : θ' i.succ < θ' (0 : Fin (kL' + 1)).succ :=
              halt'.strictAnti (Fin.succ_lt_succ_iff.mpr h0lt)
            have h0le : θ' (0 : Fin (kL' + 1)).succ ≤ (j : ℝ) :=
              hle_j_of_lt _ (halt'.1 _).1
                (by rw [← htop]; exact (halt'.strictAnti (Fin.succ_pos 0)).le)
                (by rw [← htop]; exact (halt'.strictAnti (Fin.succ_pos 0)).ne)
                (hne_j1 _)
            linarith
          rw [hi0] at heq_j
          have h01 := halt'.2.2 0
          rw [heq_j, Fin.castSucc_zero, htop] at h01
          have hm := mul_nonneg hj0_weak hj2_pos.le
          have hsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
          have hid : (σ * extendByZero sys.r N (segment sys.r N y t) (j : ℝ)) *
              (σ * extendByZero sys.r N (segment sys.r N y t) ((j + 2 : ℕ) : ℝ)) =
              σ ^ 2 * (extendByZero sys.r N (segment sys.r N y t) (j : ℝ) *
                extendByZero sys.r N (segment sys.r N y t) ((j + 2 : ℕ) : ℝ)) := by ring
          rw [hid, hsq, one_mul] at hm
          exact not_lt_of_ge hm h01
        let ψ : Fin (kL' + 2) → ℝ := Function.update θ' 0 (j : ℝ)
        have hψ_alt : IsAltSeq (extendByZero sys.r N (segment sys.r N y s))
            (truncKSet (-sys.delay s) N ∩ Iic (j : ℝ)) (kL' + 1) ψ := by
          have hd_s := hdelay.2.2.2 s
          refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
          · cases i using Fin.cases with
            | zero =>
              simp only [ψ, Function.update_self]
              exact ⟨nat_mem_truncKSet (a := -sys.delay s) (by linarith [hd_s.1]) (by omega),
                le_rfl⟩
            | succ i =>
              simp only [ψ, Function.update_of_ne (Fin.succ_ne_zero i)]
              exact ⟨halt_s.1 i.succ, (hsucc_lt_j i).le⟩
          · cases i using Fin.cases with
            | zero =>
              simp only [ψ, Fin.castSucc_zero, Function.update_self,
                Function.update_of_ne (Fin.succ_ne_zero _)]
              exact hsucc_lt_j 0
            | succ i =>
              simp only [ψ, Function.update_of_ne (Fin.succ_ne_zero _)]
              exact halt'.2.1 i.succ
          · cases i using Fin.cases with
            | zero =>
              simp only [ψ, Fin.castSucc_zero, Function.update_self,
                Function.update_of_ne (Fin.succ_ne_zero _)]
              have h0s := halt_s.2.2 0
              simp only [Fin.castSucc_zero, htop] at h0s
              have hsame2 : 0 < extendByZero sys.r N (segment sys.r N y s) ((j + 2 : ℕ) : ℝ) *
                  extendByZero sys.r N (segment sys.r N y s) (j : ℝ) := by
                have h2 := hsame_s 0
                rw [htop] at h2
                have hs2_pos : 0 < σ * extendByZero sys.r N (segment sys.r N y s)
                    ((j + 2 : ℕ) : ℝ) := by
                  have hm := mul_pos h2 hj2_pos
                  have hid : (extendByZero sys.r N (segment sys.r N y s) ((j + 2 : ℕ) : ℝ) *
                      extendByZero sys.r N (segment sys.r N y t) ((j + 2 : ℕ) : ℝ)) *
                      (σ * extendByZero sys.r N (segment sys.r N y t) ((j + 2 : ℕ) : ℝ)) =
                      extendByZero sys.r N (segment sys.r N y t) ((j + 2 : ℕ) : ℝ) ^ 2 *
                      (σ * extendByZero sys.r N (segment sys.r N y s) ((j + 2 : ℕ) : ℝ)) := by ring
                  rw [hid] at hm
                  exact pos_of_mul_pos_right hm (sq_nonneg _)
                exact mul_pos_of_same_sign hσ hs2_pos hsj_pos
              exact mul_neg_of_pos_same_sign_left hsame2 h0s
            | succ i =>
              simp only [ψ, Function.update_of_ne (Fin.succ_ne_zero _)]
              exact halt_s.2.2 i.succ
        exact natCast_le_signChanges_of_isAltSeq hψ_alt
      · -- θ' 0 < j + 2, so every θ' i ≤ j directly:
        have hle_j : ∀ i : Fin (kL' + 2), θ' i ≤ (j : ℝ) := fun i ↦ by
          have hle0 : θ' i ≤ θ' 0 := halt'.strictAnti.antitone (Fin.zero_le i)
          have h0_le : θ' 0 ≤ (j : ℝ) :=
            hle_j_of_lt _ (halt'.1 0).1 (halt'.1 0).2 htop (hne_j1 0)
          exact hle0.trans h0_le
        exact natCast_le_signChanges_of_isAltSeq
          ⟨fun i ↦ ⟨halt_s.1 i, hle_j i⟩, halt_s.2.1, halt_s.2.2⟩
  -- Persistence of right part (length kR) into A_s ∩ Ici (j + 2):
  have hex_δR : ∃ δR > 0, ∀ s ∈ Ioo (t - δR) t ∩ Icc a b,
      (kR : ℕ∞) ≤ signChanges (extendByZero sys.r N (segment sys.r N y s))
        (truncKSet (-sys.delay s) N ∩ Ici ((j + 2 : ℕ) : ℝ)) := by
    rcases Nat.eq_zero_or_pos kR with rfl | hkR_pos
    · exact ⟨1, zero_lt_one, fun _ _ ↦ zero_le⟩
    · obtain ⟨θ, halt⟩ := exists_isAltSeq_of_natCast_le_signChanges hkR_pos hkR.le
      have hleft : -sys.delay t < θ (Fin.last kR) :=
        lt_of_lt_of_le (lt_of_lt_of_le (by linarith [hd_t.1]) (Nat.cast_nonneg _))
          (halt.1 (Fin.last kR)).2
      obtain ⟨δR, hδR_pos, hδR_spec⟩ := isAltSeq_persist_left hdelay hy ht_Icc hkR_pos
        (halt.mono_set inter_subset_left) hleft
      refine ⟨δR, hδR_pos, fun s hs ↦ ?_⟩
      obtain ⟨_, _, halt_s⟩ := hδR_spec s ⟨⟨hs.1.1, by linarith [hs.1.2]⟩, hs.2⟩
      exact natCast_le_signChanges_of_isAltSeq
        ⟨fun i ↦ ⟨halt_s.1 i, (halt.1 i).2⟩, halt_s.2.1, halt_s.2.2⟩
  obtain ⟨δL, hδL_pos, hδL_spec⟩ := hex_δL
  obtain ⟨δR, hδR_pos, hδR_spec⟩ := hex_δR
  obtain ⟨s, hs_Ioo, hs_δ0, hs_δL, hs_δR⟩ := exists_left_sample hat hδ₀ hδL_pos hδR_pos
  have hs_Icc : s ∈ Icc a b := ⟨hs_Ioo.1.le, hs_Ioo.2.le.trans htb⟩
  obtain ⟨hsj, hsj1, hsj2⟩ := hsign_left s hs_δ0
  have hd_s := hdelay.2.2.2 s
  have hj_ne_s : extendByZero sys.r N (segment sys.r N y s) (j : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsj; exact lt_irrefl 0 hsj
  have hj2_ne_s : extendByZero sys.r N (segment sys.r N y s) ((j + 2 : ℕ) : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsj2; exact lt_irrefl 0 hsj2
  have hsp1 := signChanges_eq_add_of_ne_zero (φ := extendByZero sys.r N (segment sys.r N y s))
    (nat_mem_truncKSet (a := -sys.delay s) (by linarith [hd_s.1]) (by omega : j ≤ N)) hj_ne_s
  have hsp2 := signChanges_eq_add_of_ne_zero (φ := extendByZero sys.r N (segment sys.r N y s))
    (A := truncKSet (-sys.delay s) N ∩ Ici (j : ℝ))
    ⟨nat_mem_truncKSet (a := -sys.delay s) (by linarith [hd_s.1]) hj,
      Nat.cast_le.mpr (by omega)⟩ hj2_ne_s
  have hR_eq : (truncKSet (-sys.delay s) N ∩ Ici (j : ℝ)) ∩ Ici ((j + 2 : ℕ) : ℝ) =
      truncKSet (-sys.delay s) N ∩ Ici ((j + 2 : ℕ) : ℝ) := by
    ext x; simp only [mem_inter_iff, mem_Ici]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, (Nat.cast_le.mpr (by omega)).trans h.2⟩, h.2⟩⟩
  have hmid_ge2 : (2 : ℕ∞) ≤ signChanges (extendByZero sys.r N (segment sys.r N y s))
      ((truncKSet (-sys.delay s) N ∩ Ici (j : ℝ)) ∩ Iic ((j + 2 : ℕ) : ℝ)) := by
    let θm : Fin 3 → ℝ := ![((j + 2 : ℕ) : ℝ), ((j + 1 : ℕ) : ℝ), (j : ℝ)]
    have halt_m : IsAltSeq (extendByZero sys.r N (segment sys.r N y s))
        ((truncKSet (-sys.delay s) N ∩ Ici (j : ℝ)) ∩ Iic ((j + 2 : ℕ) : ℝ)) 2 θm := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i
        · exact ⟨⟨nat_mem_truncKSet (a := -sys.delay s) (by linarith [hd_s.1]) hj,
            Nat.cast_le.mpr (by omega)⟩, le_rfl⟩
        · exact ⟨⟨nat_mem_truncKSet (a := -sys.delay s) (by linarith [hd_s.1]) (by omega),
            Nat.cast_le.mpr (by omega)⟩, Nat.cast_le.mpr (by omega)⟩
        · exact ⟨⟨nat_mem_truncKSet (a := -sys.delay s) (by linarith [hd_s.1]) (by omega),
            le_rfl⟩, Nat.cast_le.mpr (by omega)⟩
      · fin_cases i <;> simp [θm]
      · fin_cases i
        · change extendByZero sys.r N (segment sys.r N y s) ((j + 1 : ℕ) : ℝ) *
            extendByZero sys.r N (segment sys.r N y s) ((j + 2 : ℕ) : ℝ) < 0
          have := mul_neg_of_opp_sign hσ hsj2 hsj1
          linarith [mul_comm (extendByZero sys.r N (segment sys.r N y s) ((j + 2 : ℕ) : ℝ))
            (extendByZero sys.r N (segment sys.r N y s) ((j + 1 : ℕ) : ℝ))]
        · change extendByZero sys.r N (segment sys.r N y s) (j : ℝ) *
            extendByZero sys.r N (segment sys.r N y s) ((j + 1 : ℕ) : ℝ) < 0
          exact mul_neg_of_opp_sign hσ hsj hsj1
    exact natCast_le_signChanges_of_isAltSeq halt_m
  have hL_ge := hδL_spec s ⟨⟨hs_δL, hs_δ0⟩, hs_Icc⟩
  have hR_ge := hδR_spec s ⟨hs_δR, hs_Icc⟩
  have hsc_ge : ((k + 2 : ℕ) : ℕ∞) ≤ signChanges (extendByZero sys.r N (segment sys.r N y s))
      (truncKSet (-sys.delay s) N) := by
    rw [hsp1, hsp2, hR_eq]
    calc ((k + 2 : ℕ) : ℕ∞) = (kL : ℕ∞) + (2 + (kR : ℕ∞)) := by
            rw [hk_sum]; norm_cast; omega
      _ ≤ signChanges (extendByZero sys.r N (segment sys.r N y s))
            (truncKSet (-sys.delay s) N ∩ Iic (j : ℝ)) +
          (signChanges (extendByZero sys.r N (segment sys.r N y s))
            ((truncKSet (-sys.delay s) N ∩ Ici (j : ℝ)) ∩ Iic ((j + 2 : ℕ) : ℝ)) +
           signChanges (extendByZero sys.r N (segment sys.r N y s))
            (truncKSet (-sys.delay s) N ∩ Ici ((j + 2 : ℕ) : ℝ))) :=
            add_le_add hL_ge (add_le_add hmid_ge2 hR_ge)
  refine ⟨s, hs_Ioo, ?_⟩
  rw [lyapunovVAt_def, lyapunovVAt_def]
  exact lyapunovV_lt_of_add_two_le hk_eq hsc_ge

/-- Local strict-dropping mechanism at the last discrete coordinate $N \ge 1$: if $y_t(N) = 0$
and for all sufficiently small $\varepsilon > 0$ we have $y_{t - \varepsilon}(N - 1)
y_{t - \varepsilon}(N) < 0$ and $\delta y_{t - \varepsilon}(N)
y_{t - \varepsilon}(-\tau(t - \varepsilon)) < 0$, then there exists $s \in (a, t)$ with
$V(y_t, -\tau(t)) < V(y_s, -\tau(s))$. -/
lemma strict_drop_of_last_boundary_flip {N : ℕ} {sys : CyclicDDE N} {a b t : ℝ}
    {y : Fin (N + 1) → ℝ → ℝ} (hf2 : sys.HasFeedback) (hdelay : sys.IsValidDelay)
    (hy : IsSolOn sys (Icc a b) y) (hat : a < t) (htb : t ≤ b) (hN : 1 ≤ N)
    (hfin : signChangesAt sys.r N (segment sys.r N y t) (-sys.delay t) < ⊤)
    (hN_zero : extendByZero sys.r N (segment sys.r N y t) (N : ℝ) = 0)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hflip : ∀ s ∈ Ioo (t - δ₀) t,
      extendByZero sys.r N (segment sys.r N y s) ((N - 1 : ℕ) : ℝ) *
        extendByZero sys.r N (segment sys.r N y s) (N : ℝ) < 0 ∧
      sys.δ * extendByZero sys.r N (segment sys.r N y s) (N : ℝ) *
        extendByZero sys.r N (segment sys.r N y s) (-sys.delay s) < 0) :
    ∃ s ∈ Ioo a t,
      lyapunovVAt sys.δ sys.r N (segment sys.r N y t) (-sys.delay t) <
        lyapunovVAt sys.δ sys.r N (segment sys.r N y s) (-sys.delay s) := by
  have ht_Icc : t ∈ Icc a b := ⟨hat.le, htb⟩
  have hd_t := hdelay.2.2.2 t
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  have hk_eq : signChanges (extendByZero sys.r N (segment sys.r N y t))
      (truncKSet (-sys.delay t) N) = (k : ℕ∞) := hk.symm
  have hex_δL : ∃ δL > 0, ∀ s ∈ Ioo (t - δL) t ∩ Icc a b,
      (k : ℕ∞) ≤ signChanges (extendByZero sys.r N (segment sys.r N y s))
        (truncKSet (-sys.delay s) N ∩ Iic ((N - 1 : ℕ) : ℝ)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨1, zero_lt_one, fun _ _ ↦ zero_le⟩
    · obtain ⟨θ, halt, hleft⟩ := exists_strict_left_isAltSeq (a := -sys.delay t)
        (φ := segment sys.r N y t) hdelay.1
        ⟨by linarith [hd_t.2], by linarith [hd_t.1]⟩ hk_pos (by rw [signChangesAt_def, hk_eq])
      obtain ⟨δL, hδL_pos, hδL_spec⟩ := isAltSeq_persist_left hdelay hy ht_Icc hk_pos halt hleft
      refine ⟨δL, hδL_pos, fun s hs ↦ ?_⟩
      obtain ⟨_, _, halt_s⟩ := hδL_spec s ⟨⟨hs.1.1, by linarith [hs.1.2]⟩, hs.2⟩
      refine natCast_le_signChanges_of_isAltSeq ⟨fun i ↦ ⟨halt_s.1 i, ?_⟩, halt_s.2.1, halt_s.2.2⟩
      rcases halt.1 i with hIcc | ⟨m, hm, hm_eq⟩
      · exact hIcc.2.trans (Nat.cast_nonneg _)
      · have hm_ne : m ≠ N := fun h ↦ halt.ne_zero hk_pos i (by rw [← hm_eq, h, hN_zero])
        have hm_le : m ≤ N - 1 := by have := hm.2; omega
        rw [← hm_eq]; exact Nat.cast_le.mpr hm_le
  obtain ⟨δL, hδL_pos, hδL_spec⟩ := hex_δL
  obtain ⟨s, hs_Ioo, hs_δ0, hs_δL, _⟩ := exists_left_sample hat hδ₀ hδL_pos zero_lt_one
  have hs_Icc : s ∈ Icc a b := ⟨hs_Ioo.1.le, hs_Ioo.2.le.trans htb⟩
  obtain ⟨hpair, hbound⟩ := hflip s hs_δ0
  have hd_s := hdelay.2.2.2 s
  have hNm1_ne : extendByZero sys.r N (segment sys.r N y s) ((N - 1 : ℕ) : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hpair; exact lt_irrefl 0 hpair
  have hsp := signChanges_eq_add_of_ne_zero (φ := extendByZero sys.r N (segment sys.r N y s))
    (nat_mem_truncKSet (a := -sys.delay s) (by linarith [hd_s.1]) (Nat.sub_le N 1)) hNm1_ne
  have hR_ge1 : (1 : ℕ∞) ≤ signChanges (extendByZero sys.r N (segment sys.r N y s))
      (truncKSet (-sys.delay s) N ∩ Ici ((N - 1 : ℕ) : ℝ)) := by
    let θR : Fin 2 → ℝ := ![(N : ℝ), ((N - 1 : ℕ) : ℝ)]
    have haltR : IsAltSeq (extendByZero sys.r N (segment sys.r N y s))
        (truncKSet (-sys.delay s) N ∩ Ici ((N - 1 : ℕ) : ℝ)) 1 θR := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i
        · exact ⟨nat_mem_truncKSet (a := -sys.delay s) (by linarith [hd_s.1]) le_rfl,
            Nat.cast_le.mpr (by omega)⟩
        · exact ⟨nat_mem_truncKSet (a := -sys.delay s) (by linarith [hd_s.1]) (Nat.sub_le N 1),
            le_rfl⟩
      · fin_cases i
        change ((N - 1 : ℕ) : ℝ) < (N : ℝ)
        exact Nat.cast_lt.mpr (by omega)
      · fin_cases i; simpa [θR] using hpair
    exact natCast_le_signChanges_of_isAltSeq haltR
  have hsc_ge : ((k + 1 : ℕ) : ℕ∞) ≤ signChanges (extendByZero sys.r N (segment sys.r N y s))
      (truncKSet (-sys.delay s) N) := by
    rw [hsp]
    calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by norm_cast
      _ ≤ _ := add_le_add (hδL_spec s ⟨hs_δL, hs_Icc⟩) hR_ge1
  exact ⟨s, hs_Ioo, lyapunovVAt_lt_of_succ_and_boundary_flip hf2 hdelay hk_eq hsc_ge hbound⟩

/-- Local strict-dropping mechanism when $y^0$ changes sign across $\eta(t)$ (from $\sigma_1$ on
the left to $-\sigma_1$ on the right) and $\delta y_{t - \varepsilon}(N)
y_{t - \varepsilon}(-\tau(t - \varepsilon)) < 0$ for small $\varepsilon > 0$ (all $N \ge 0$). -/
lemma strict_drop_of_eta_sign_change_and_boundary_flip {N : ℕ} {sys : CyclicDDE N} {a b t : ℝ}
    {y : Fin (N + 1) → ℝ → ℝ} (hf2 : sys.HasFeedback) (hdelay : sys.IsValidDelay)
    (hy : IsSolOn sys (Icc a b) y) (hat : a < t) (htb : t ≤ b)
    (hfin : signChangesAt sys.r N (segment sys.r N y t) (-sys.delay t) < ⊤)
    {σ₁ δ₁ : ℝ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hδ₁ : 0 < δ₁)
    (hleft_eta : ∀ u ∈ Ioo (sys.η t - δ₁) (sys.η t), 0 < σ₁ * y 0 u)
    (hright_eta : ∀ u ∈ Ioo (sys.η t) (sys.η t + δ₁), 0 < (-σ₁) * y 0 u)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hbound : ∀ s ∈ Ioo (t - δ₀) t,
      sys.δ * extendByZero sys.r N (segment sys.r N y s) (N : ℝ) *
        extendByZero sys.r N (segment sys.r N y s) (-sys.delay s) < 0) :
    ∃ s ∈ Ioo a t,
      lyapunovVAt sys.δ sys.r N (segment sys.r N y t) (-sys.delay t) <
        lyapunovVAt sys.δ sys.r N (segment sys.r N y s) (-sys.delay s) := by
  have ht_Icc : t ∈ Icc a b := ⟨hat.le, htb⟩
  have hd_t := hdelay.2.2.2 t
  have hσ₁_ne : σ₁ ≠ 0 := by rcases hσ₁ with rfl | rfl <;> norm_num
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  have hk_eq : signChanges (extendByZero sys.r N (segment sys.r N y t))
      (truncKSet (-sys.delay t) N) = (k : ℕ∞) := hk.symm
  -- Continuity of η at t gives δ_η > 0 so η(s) ∈ (η(t) - δ₁, η(t)) for s ∈ (t - δ_η, t):
  have hev_η := hdelay.2.1.continuousAt.tendsto.eventually
    (Ioi_mem_nhds (show sys.η t - δ₁ < sys.η t by linarith))
  rw [Metric.eventually_nhds_iff] at hev_η
  obtain ⟨δη, hδη_pos, hδη_spec⟩ := hev_η
  have hη_s_sign : ∀ s ∈ Ioo (t - δη) t ∩ Icc a b,
      0 < σ₁ * extendByZero sys.r N (segment sys.r N y s) (-sys.delay s) := by
    intro s hs
    rw [segment_apply_neg_delay hdelay hy hs.2]
    refine hleft_eta (sys.η s) ⟨hδη_spec ?_, hdelay.2.2.1 hs.1.2⟩
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  -- Build a (k+1)-alt seq for s close to t from the left:
  have hex_δs : ∃ δs > 0, ∀ s ∈ Ioo (t - δs) t ∩ Ioo (t - δη) t ∩ Icc a b,
      ((k + 1 : ℕ) : ℕ∞) ≤ signChanges (extendByZero sys.r N (segment sys.r N y s))
        (truncKSet (-sys.delay s) N) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · let p := -sys.delay t + min (sys.delay t / 2) (δ₁ / 2)
      have hp_gt : -sys.delay t < p := by
        have := lt_min (half_pos hd_t.1) (half_pos hδ₁); dsimp [p]; linarith
      have hp_lt0 : p < 0 := by
        have h1 : min (sys.delay t / 2) (δ₁ / 2) ≤ sys.delay t / 2 := min_le_left _ _
        dsimp [p]; linarith [half_lt_self hd_t.1]
      have hp_val : extendByZero sys.r N (segment sys.r N y t) p = y 0 (t + p) := by
        rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht_Icc)
          ⟨by linarith [hd_t.2], hp_lt0.le⟩, coord_of_le _ (Nat.zero_le N)]
        rfl
      have hp_sign : 0 < (-σ₁) * extendByZero sys.r N (segment sys.r N y t) p := by
        rw [hp_val]
        refine hright_eta (t + p) ⟨?_, ?_⟩
        · dsimp [p]; rw [CyclicDDE.delay_def]
          have := lt_min (half_pos hd_t.1) (half_pos hδ₁)
          rw [CyclicDDE.delay_def] at this; linarith
        · have h1 : min (sys.delay t / 2) (δ₁ / 2) ≤ δ₁ / 2 := min_le_right _ _
          dsimp [p]; rw [CyclicDDE.delay_def] at h1 ⊢; linarith [half_lt_self hδ₁]
      have hp_ne : extendByZero sys.r N (segment sys.r N y t) p ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hp_sign; exact lt_irrefl 0 hp_sign
      obtain ⟨δp1, hδp1, hδp1_spec⟩ := eventually_neg_delay_lt hdelay hp_gt
      obtain ⟨δp2, hδp2, hδp2_spec⟩ := eventually_segment_mul_pos_of_ne_zero hdelay hy ht_Icc
        (k := 0) (θ := fun _ ↦ p)
        (fun _ ↦ Or.inl ⟨by linarith [hd_t.2], hp_lt0.le⟩) (fun _ ↦ hp_ne)
      refine ⟨min δp1 δp2, lt_min hδp1 hδp2, fun s hs ↦ ?_⟩
      have hd_s := hdelay.2.2.2 s
      have hp_gt_s : -sys.delay s < p := hδp1_spec s
        ⟨by linarith [hs.1.1.1, min_le_left δp1 δp2], by linarith [hs.1.1.2, min_le_left δp1 δp2]⟩
      have hp_same := hδp2_spec s
        ⟨⟨by linarith [hs.1.1.1, min_le_right δp1 δp2],
          by linarith [hs.1.1.2, min_le_right δp1 δp2]⟩, hs.2⟩ 0
      have hp_sign_s : 0 < (-σ₁) * extendByZero sys.r N (segment sys.r N y s) p := by
        have hm := mul_pos hp_same hp_sign
        have hid : (extendByZero sys.r N (segment sys.r N y s) p *
            extendByZero sys.r N (segment sys.r N y t) p) *
            ((-σ₁) * extendByZero sys.r N (segment sys.r N y t) p) =
            extendByZero sys.r N (segment sys.r N y t) p ^ 2 *
            ((-σ₁) * extendByZero sys.r N (segment sys.r N y s) p) := by ring
        rw [hid] at hm
        exact pos_of_mul_pos_right hm (sq_nonneg _)
      have hη_sign_s := hη_s_sign s ⟨hs.1.2, hs.2⟩
      let θs : Fin 2 → ℝ := ![p, -sys.delay s]
      have halt_s : IsAltSeq (extendByZero sys.r N (segment sys.r N y s))
          (truncKSet (-sys.delay s) N) 1 θs := by
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
        · fin_cases i
          · exact Or.inl ⟨hp_gt_s.le, hp_lt0.le⟩
          · exact Or.inl ⟨le_rfl, by simp [θs]; linarith [hd_s.1]⟩
        · fin_cases i; simpa [θs] using hp_gt_s
        · fin_cases i; simpa [θs] using mul_neg_of_opp_sign hσ₁ hη_sign_s hp_sign_s
      simpa using natCast_le_signChanges_of_isAltSeq halt_s
    · obtain ⟨θ, halt, hleft⟩ := exists_strict_left_isAltSeq (a := -sys.delay t)
        (φ := segment sys.r N y t) hdelay.1
        ⟨by linarith [hd_t.2], by linarith [hd_t.1]⟩ hk_pos (by rw [signChangesAt_def, hk_eq])
      -- By maximality of k, y_t(θ (Fin.last k)) must have strict sign -σ₁:
      have hlast_sign : 0 < (-σ₁) *
          extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k)) := by
        by_contra hle; push Not at hle
        have hlt_opp : (-σ₁) * extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k)) < 0 :=
          lt_of_le_of_ne hle (mul_ne_zero (neg_ne_zero.mpr hσ₁_ne) (halt.ne_zero hk_pos _))
        let p := -sys.delay t +
          min (min ((θ (Fin.last k) - (-sys.delay t)) / 2) (sys.delay t / 2)) (δ₁ / 2)
        have hp_gt : -sys.delay t < p := by
          have := lt_min (lt_min (half_pos (sub_pos.mpr hleft)) (half_pos hd_t.1)) (half_pos hδ₁)
          dsimp [p]; linarith
        have hp_lt_last : p < θ (Fin.last k) := by
          have h1 : min (min ((θ (Fin.last k) - (-sys.delay t)) / 2) (sys.delay t / 2)) (δ₁ / 2) ≤
              (θ (Fin.last k) - (-sys.delay t)) / 2 := (min_le_left _ _).trans (min_le_left _ _)
          dsimp [p]; linarith [half_lt_self (sub_pos.mpr hleft)]
        have hp_lt0 : p < 0 := by
          have h1 : min (min ((θ (Fin.last k) - (-sys.delay t)) / 2) (sys.delay t / 2)) (δ₁ / 2) ≤
              sys.delay t / 2 := (min_le_left _ _).trans (min_le_right _ _)
          dsimp [p]; linarith [half_lt_self hd_t.1]
        have hp_sign : 0 < (-σ₁) * extendByZero sys.r N (segment sys.r N y t) p := by
          rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht_Icc)
            ⟨by linarith [hd_t.2], hp_lt0.le⟩, coord_of_le _ (Nat.zero_le N)]
          refine hright_eta (t + p) ⟨?_, ?_⟩
          · dsimp [p] at hp_gt ⊢; rw [CyclicDDE.delay_def] at hp_gt ⊢; linarith
          · have h1 : min (min ((θ (Fin.last k) - (-sys.delay t)) / 2) (sys.delay t / 2))
                (δ₁ / 2) ≤ δ₁ / 2 := min_le_right _ _
            dsimp [p]; rw [CyclicDDE.delay_def] at h1 ⊢; linarith [half_lt_self hδ₁]
        have hneg_p : extendByZero sys.r N (segment sys.r N y t) p *
            extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k)) < 0 := by
          have hm := mul_neg_of_pos_of_neg hp_sign hlt_opp
          have hsq : (-σ₁) ^ 2 = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
          have hid : ((-σ₁) * extendByZero sys.r N (segment sys.r N y t) p) *
              ((-σ₁) * extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k))) =
              (-σ₁) ^ 2 * (extendByZero sys.r N (segment sys.r N y t) p *
                extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k))) := by ring
          rwa [hid, hsq, one_mul] at hm
        have hp_mem : p ∈ truncKSet (-sys.delay t) N := Or.inl ⟨hp_gt.le, hp_lt0.le⟩
        let θ' : Fin (k + 2) → ℝ := Fin.snoc θ p
        have halt' : IsAltSeq (extendByZero sys.r N (segment sys.r N y t))
            (truncKSet (-sys.delay t) N) (k + 1) θ' := by
          refine ⟨fun i ↦ Fin.lastCases (by simpa [θ'] using hp_mem)
            (fun j ↦ by simpa [θ'] using halt.1 j) i,
            fun i ↦ Fin.lastCases (by simpa [θ'] using hp_lt_last)
              (fun j ↦ by simp only [θ', Fin.succ_castSucc, Fin.snoc_castSucc]; exact halt.2.1 j) i,
            fun i ↦ Fin.lastCases (by simpa [θ'] using hneg_p)
              (fun j ↦ by simp only [θ', Fin.succ_castSucc, Fin.snoc_castSucc]; exact halt.2.2 j) i⟩
        have hle_k := natCast_le_signChanges_of_isAltSeq halt'
        rw [hk_eq] at hle_k
        exact not_lt_of_ge (Nat.cast_le.mp hle_k) (Nat.lt_succ_self k)
      obtain ⟨δs, hδs_pos, hδs_spec⟩ := isAltSeq_persist_left hdelay hy ht_Icc hk_pos halt hleft
      refine ⟨δs, hδs_pos, fun s hs ↦ ?_⟩
      obtain ⟨hlt_s, hsame_s, halt_s⟩ := hδs_spec s ⟨⟨hs.1.1.1, by linarith [hs.1.1.2]⟩, hs.2⟩
      have hlast_sign_s : 0 < (-σ₁) *
          extendByZero sys.r N (segment sys.r N y s) (θ (Fin.last k)) := by
        have hm := mul_pos (hsame_s (Fin.last k)) hlast_sign
        have hid : (extendByZero sys.r N (segment sys.r N y s) (θ (Fin.last k)) *
            extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k))) *
            ((-σ₁) * extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k))) =
            extendByZero sys.r N (segment sys.r N y t) (θ (Fin.last k)) ^ 2 *
            ((-σ₁) * extendByZero sys.r N (segment sys.r N y s) (θ (Fin.last k))) := by ring
        rw [hid] at hm
        exact pos_of_mul_pos_right hm (sq_nonneg _)
      have hη_sign_s := hη_s_sign s ⟨hs.1.2, hs.2⟩
      have hd_s := hdelay.2.2.2 s
      have hms_mem : -sys.delay s ∈ truncKSet (-sys.delay s) N :=
        Or.inl ⟨le_rfl, by linarith [hd_s.1]⟩
      let θ' : Fin (k + 2) → ℝ := Fin.snoc θ (-sys.delay s)
      have halt' : IsAltSeq (extendByZero sys.r N (segment sys.r N y s))
          (truncKSet (-sys.delay s) N) (k + 1) θ' := by
        refine ⟨fun i ↦ Fin.lastCases (by simpa [θ'] using hms_mem)
            (fun j ↦ by simpa [θ'] using halt_s.1 j) i,
          fun i ↦ Fin.lastCases (by simpa [θ'] using hlt_s)
            (fun j ↦ by simp only [θ', Fin.succ_castSucc, Fin.snoc_castSucc]; exact halt_s.2.1 j) i,
          fun i ↦ Fin.lastCases (by simpa [θ'] using mul_neg_of_opp_sign hσ₁ hη_sign_s hlast_sign_s)
            (fun j ↦ by simp only [θ', Fin.succ_castSucc, Fin.snoc_castSucc]; exact halt_s.2.2 j) i⟩
      exact natCast_le_signChanges_of_isAltSeq halt'
  obtain ⟨δs, hδs_pos, hδs_spec⟩ := hex_δs
  obtain ⟨s, hs_Ioo, hs_δ0, hs_δs, hs_δη⟩ := exists_left_sample hat hδ₀ hδs_pos hδη_pos
  have hs_Icc : s ∈ Icc a b := ⟨hs_Ioo.1.le, hs_Ioo.2.le.trans htb⟩
  exact ⟨s, hs_Ioo, lyapunovVAt_lt_of_succ_and_boundary_flip hf2 hdelay hk_eq
    (hδs_spec s ⟨⟨hs_δs, hs_δη⟩, hs_Icc⟩) (hbound s hs_δ0)⟩

end DroppingBasicHelpers

end Papers.arxiv_2502_03648
