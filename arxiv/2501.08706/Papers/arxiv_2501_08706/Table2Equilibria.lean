module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. M. Grau, M. M. Ruiz, "Optimal control of counter-terrorism tactics",
   arXiv:2501.08706, https://arxiv.org/abs/2501.08706, DOI:
   https://doi.org/10.1016/j.amc.2018.11.022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08706.NumericalEquilibria

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 5.4 Table 2 Exact Continuous-Time Steady States

Exact continuous-time steady-state verification across all 11 `(γ, β)` efficiency pairs in
Table 2 of Bayón--Fortuny Ayuso--García-Nieto--Grau--Ruiz, *"Optimal Control of Counter-Terrorism
Tactics"* (`arXiv:2501.08706`, Section 5.4 L958--990): for every `(γ, β) ∈ table2GridPairs`, we
solve the coupled continuous-time system `flow = 0`, `waterEvolution = 0`, `fireEvolution = 0`, and
`flowDerivX < r` via the implicit two-control costate branch `t2BranchM γ β` on
`[(20/21)^20, (23/24)^20]` (`≈ [0.3769, 0.4269]`), locating an exact steady state
`x_s ∈ ((20/21)^20, (23/24)^20)` with `|x_s - 0.4| < 0.03` above `switchingPoint`.

## Main declarations

- `Papers.arxiv_2501_08706.table2GridPairs_exact_highSteadyStates`.

## Source correspondence

- `20181002-terror-pfa-LUIS.tex` (Section 5.4 L835--1001, Table 2 L972--990).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2501_08706

open Dynamics

private lemma t2_pow20_rpow_nat {q : ℝ} (hq : 0 < q) {e : ℝ} {n : ℕ}
    (he : (20 : ℝ) * e = n) : (q ^ (20 : ℕ)) ^ e = q ^ n := by
  rw [← Real.rpow_natCast q 20, ← Real.rpow_mul hq.le,
    show ((20 : ℕ) : ℝ) = (20 : ℝ) by norm_num, he, Real.rpow_natCast]

private lemma t2_pow20_rpow_neg_nat {q : ℝ} (hq : 0 < q) {e : ℝ} {n : ℕ}
    (he : (20 : ℝ) * e = -(n : ℝ)) : (q ^ (20 : ℕ)) ^ e = (q ^ n)⁻¹ := by
  rw [← Real.rpow_natCast q 20, ← Real.rpow_mul hq.le,
    show ((20 : ℕ) : ℝ) = (20 : ℝ) by norm_num, he, Real.rpow_neg hq.le, Real.rpow_natCast]

private noncomputable def t2LogLo (y : ℝ) : ℝ :=
  let t := (y - 1) / (y + 1)
  2 * (t + t ^ 3 / 3)

private lemma t2LogLo_apply (y : ℝ) :
    t2LogLo y = 2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3) := rfl

private noncomputable def t2LogHi (y : ℝ) : ℝ :=
  let t := (y - 1) / (y + 1)
  2 * (t + t ^ 3 / 3 + t ^ 5 / (1 - t ^ 2))

private lemma t2LogHi_apply (y : ℝ) :
    t2LogHi y =
      2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3 +
        ((y - 1) / (y + 1)) ^ 5 / (1 - ((y - 1) / (y + 1)) ^ 2)) := rfl

private lemma t2_log_div_param {y : ℝ} (hy : 1 < y) :
    let t := (y - 1) / (y + 1)
    0 ≤ t ∧ t < 1 ∧ (1 + t) / (1 - t) = y := by
  intro t
  have hy1 : 0 < y + 1 := by linarith
  have ht_lt : t < 1 := by rw [div_lt_one hy1]; linarith
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht_lt.ne'
  exact ⟨div_nonneg (by linarith) hy1.le, ht_lt,
    by dsimp only [t]; field_simp [hy1.ne']; ring⟩

private lemma t2LogLo_le_log {y : ℝ} (hy : 1 ≤ y) : t2LogLo y ≤ Real.log y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · simp [t2LogLo_apply]
  · obtain ⟨ht_nn, ht_lt, hdiv⟩ := t2_log_div_param hy1
    have hsum := Real.sum_range_le_log_div ht_nn ht_lt 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, hdiv] at hsum
    rw [t2LogLo_apply]; norm_num at hsum; linarith

private lemma log_le_t2LogHi {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ t2LogHi y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · simp [t2LogHi_apply]
  · obtain ⟨ht_nn, ht_lt, hdiv⟩ := t2_log_div_param hy1
    have hsum := Real.log_div_le_sum_range_add ht_nn ht_lt 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, hdiv] at hsum
    rw [t2LogHi_apply]; norm_num at hsum; linarith

private lemma t2_log_bracket {x x_lo x_hi : ℝ} (hx0 : 0 ≤ x_lo) (hx : x_lo ≤ x ∧ x ≤ x_hi) :
    t2LogLo (1 + x_lo) ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ t2LogHi (1 + x_hi) :=
  ⟨(t2LogLo_le_log (by linarith)).trans (Real.log_le_log (by linarith) (by linarith)),
    (Real.log_le_log (by linarith) (by linarith)).trans (log_le_t2LogHi (by linarith))⟩

private lemma t2_mul_le_mul3 {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a ≤ b) :
    c * a * d ≤ c * b * d :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab hc) hd

private lemma t2_param_eq (γ β : ℝ) :
    (table2Params γ β).τ = 1 / 100000 ∧ (table2Params γ β).ρ = 1 ∧
      (table2Params γ β).k = 1 / 20 ∧ (table2Params γ β).α = 3 / 4 ∧
      (table2Params γ β).μ = 1 / 20 ∧ (table2Params γ β).β = β ∧
      (table2Params γ β).θ = 1 / 10 ∧ (table2Params γ β).γ = γ ∧
      (table2Params γ β).c = 1 ∧ (table2Params γ β).r = 1 / 20 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma mem_Icc_table2_pos {γ β x : ℝ} (hγ : 1 / 8 ≤ γ)
    (hx : x ∈ Icc ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20)) :
    0 < x ∧ x ≤ 1 ∧ switchingPoint (table2Params γ β) < x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hx1 : x ≤ 1 := hx.2.trans (by norm_num)
  obtain ⟨_, hρ, hk, hα, _, _, _, hγeq, _, _⟩ := t2_param_eq γ β
  have hxS : switchingPoint (table2Params γ β) < x := by
    rw [switchingPoint_apply, hρ, hk, hα, hγeq,
      show (1 : ℝ) / (1 - 3 / 4) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hbase : 1 * (1 / 20 : ℝ) / γ ≤ 2 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase 4
    linarith [hx.1, show (2 / 5 : ℝ) ^ 4 < (20 / 21 : ℝ) ^ 20 by norm_num]
  exact ⟨hx0, hx1, hxS⟩

private noncomputable def t2FireStat (p : CounterTerrorParams) (x m v : ℝ) : ℝ :=
  2 * v + m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v))

private lemma t2FireStat_strictMono (p : CounterTerrorParams) (hγ : 0 < p.γ) {x m : ℝ}
    (hx : 0 < x) (hm : 0 ≤ m) : StrictMonoOn (t2FireStat p x m) (Ioi (-1 : ℝ)) := by
  intro v₁ hv₁ v₂ _ hlt
  have hdiv : p.γ * x / (1 + v₂) < p.γ * x / (1 + v₁) :=
    div_lt_div_of_pos_left (mul_pos hγ hx) (by linarith [mem_Ioi.mp hv₁]) (by linarith)
  have hmul : m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₁)) ≤
      m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₂)) := mul_le_mul_of_nonneg_left (by linarith) hm
  simp only [t2FireStat]; linarith

private lemma t2FireStat_optFire (p : CounterTerrorParams) (hγ : 0 < p.γ) {x m : ℝ}
    (hx : 0 < x) (hm : 0 < m) : t2FireStat p x m (optFire p 0 x m) = 0 := by
  simpa only [t2FireStat, mul_zero, neg_zero, Real.exp_zero, mul_one] using
    (hasDerivAt_linearHamiltonian_v_eq_zero_iff p 0 hγ hm hx
      (neg_one_lt_optFire p 0 hm hγ hx)).mpr rfl

private lemma t2_le_optFire {p : CounterTerrorParams} (hγ : 0 < p.γ) {x m v₀ : ℝ}
    (hx : 0 < x) (hm : 0 < m) (hv₀ : -1 < v₀) (hd : t2FireStat p x m v₀ ≤ 0) :
    v₀ ≤ optFire p 0 x m := by
  by_contra hlt; push Not at hlt
  have hst := t2FireStat_strictMono p hγ hx hm.le (neg_one_lt_optFire p 0 hm hγ hx) hv₀ hlt
  rw [t2FireStat_optFire p hγ hx hm] at hst; linarith

private lemma t2_optFire_le {p : CounterTerrorParams} (hγ : 0 < p.γ) {x m v₁ : ℝ}
    (hx : 0 < x) (hm : 0 < m) (hv₁ : -1 < v₁) (hd : 0 ≤ t2FireStat p x m v₁) :
    optFire p 0 x m ≤ v₁ := by
  by_contra hlt; push Not at hlt
  have hst := t2FireStat_strictMono p hγ hx hm.le hv₁ (neg_one_lt_optFire p 0 hm hγ hx) hlt
  rw [t2FireStat_optFire p hγ hx hm] at hst; linarith

private lemma t2_strictMonoOn_optWater_m {p : CounterTerrorParams} (hβ : 0 < p.β) {x : ℝ}
    (hx : 0 < x) : StrictMonoOn (fun m ↦ optWater p 0 x m) (Ici 0) := by
  intro m₁ hm₁ m₂ _ hlt
  have hxθ : 0 < x ^ p.θ := Real.rpow_pos_of_pos hx p.θ
  dsimp only; rw [optWater_apply, optWater_apply]
  have h1 : 0 ≤ 2 * p.β * m₁ * Real.exp (p.r * 0) * x ^ p.θ + 1 := by
    have := mem_Ici.mp hm₁; have := Real.exp_pos (p.r * 0); positivity
  have h2 : 2 * p.β * m₁ * Real.exp (p.r * 0) * x ^ p.θ + 1 <
      2 * p.β * m₂ * Real.exp (p.r * 0) * x ^ p.θ + 1 := by
    simp only [mul_zero, Real.exp_zero, mul_one]; nlinarith [mul_pos hβ hxθ]
  linarith [Real.sqrt_lt_sqrt h1 h2]

private lemma t2_strictMonoOn_optFire_m {p : CounterTerrorParams} (hp : p.StrictAdmissible)
    {x : ℝ} (hxS : switchingPoint p < x) : StrictMonoOn (fun m ↦ optFire p 0 x m) (Ici 0) := by
  obtain ⟨hadm, hρ, hα, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff p).mp hp
  obtain ⟨_, _, hk, _, _, _, _, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hadm
  have hx : 0 < x := (switchingPoint_pos p hρ hk hγ).trans hxS
  have hkρx : p.ρ * p.k * x ^ p.α < p.γ * x := lt_of_not_ge <| by
    rw [le_switchingPoint_iff p hρ hk hγ hα hx]; exact not_le_of_gt hxS
  intro m₁ hm₁ m₂ _ hlt
  dsimp only
  rcases eq_or_lt_of_le (mem_Ici.mp hm₁) with rfl | hm₁_pos
  · rw [optFire_lam_zero]; exact (optFire_pos_iff p 0 hlt hx hk.le hρ.le).mpr hkρx
  · have hm₂_pos : 0 < m₂ := hm₁_pos.trans hlt
    have hv₁_pos := (optFire_pos_iff p 0 hm₁_pos hx hk.le hρ.le).mpr hkρx
    have hv₂_gt := neg_one_lt_optFire p 0 hm₂_pos hγ hx
    have hs₁ := t2FireStat_optFire p hγ hx hm₁_pos
    have hs₂ := t2FireStat_optFire p hγ hx hm₂_pos
    simp only [t2FireStat] at hs₁ hs₂
    have hdiff_neg : p.k * p.ρ * x ^ p.α - p.γ * x / (1 + optFire p 0 x m₁) < 0 :=
      neg_of_mul_neg_right (by linarith : m₁ * _ < 0) hm₁_pos.le
    by_contra hle; push Not at hle
    have hdiv : p.γ * x / (1 + optFire p 0 x m₁) ≤ p.γ * x / (1 + optFire p 0 x m₂) :=
      div_le_div_of_nonneg_left (mul_pos hγ hx).le (by linarith) (by linarith)
    nlinarith

private lemma t2_fire_sub_strictAnti {p : CounterTerrorParams} (hγ : 0 < p.γ) {x v_lo v_hi : ℝ}
    (hx : 0 < x) (hv_lo : -1 < v_lo)
    (hfv : p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v_hi) < 0) :
    StrictAntiOn (fun s ↦ (1 + p.ρ * s) * p.k * x ^ p.α - p.γ * Real.log (1 + s) * x)
      (Icc v_lo v_hi) := by
  have hderiv : ∀ v ∈ Icc v_lo v_hi, HasDerivAt
      (fun s ↦ (1 + p.ρ * s) * p.k * x ^ p.α - p.γ * Real.log (1 + s) * x)
      (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) v := fun v hv ↦ by
    have hin : HasDerivAt (fun s ↦ (1 + p.ρ * s) * p.k * x ^ p.α) (p.ρ * p.k * x ^ p.α) v := by
      simpa only [mul_one] using
        ((((hasDerivAt_id' v).const_mul p.ρ).const_add 1).mul_const p.k).mul_const (x ^ p.α)
    have hfire : HasDerivAt (fun s ↦ p.γ * Real.log (1 + s) * x) (p.γ * (1 / (1 + v)) * x) v :=
      ((((hasDerivAt_id' v).const_add 1).log (by linarith [hv.1])).const_mul p.γ).mul_const x
    exact (hin.sub hfire).congr_deriv (by ring)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc v_lo v_hi)
    (fun v hv ↦ (hderiv v hv).continuousAt.continuousWithinAt)
    (fun v hv ↦ (hderiv v (interior_subset hv)).hasDerivWithinAt) fun v hv ↦ ?_
  have hv_mem := interior_subset hv
  have hdiv : p.γ * x / (1 + v_hi) ≤ p.γ * x / (1 + v) :=
    div_le_div_of_nonneg_left (mul_pos hγ hx).le (by linarith [hv_mem.1]) (by linarith [hv_mem.2])
  linarith

private lemma t2_strictAntiOn_flow {γ β x : ℝ} (hγ_lo : 1 / 8 ≤ γ) (hβ_lo : 1 / 100 ≤ β)
    (hβγ : β < γ) (hx : x ∈ Icc ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20)) :
    StrictAntiOn (fun m ↦ flow (table2Params γ β) x
      (optWater (table2Params γ β) 0 x m) (optFire (table2Params γ β) 0 x m)) (Ici 0) := by
  obtain ⟨hx_pos, _, hxS⟩ := mem_Icc_table2_pos hγ_lo hx
  have hβ : 0 < β := by linarith
  have hγ : 0 < γ := by linarith
  have hadm := table2Params_strictAdmissible hβ hβγ
  obtain ⟨_, hρ, hk, hα, _, hβ_eq, hθ_eq, hγ_eq, _, _⟩ := t2_param_eq γ β
  intro m₁ hm₁ m₂ hm₂ hlt
  have hm₂_pos : 0 < m₂ := lt_of_le_of_lt (mem_Ici.mp hm₁) hlt
  set p := table2Params γ β
  set u₁ := optWater p 0 x m₁; set u₂ := optWater p 0 x m₂
  set v₁ := optFire p 0 x m₁; set v₂ := optFire p 0 x m₂
  have hu₁_nn := optWater_nonneg p 0 (hβ_eq ▸ hβ.le) hx_pos.le (mem_Ici.mp hm₁)
  have hu_lt := t2_strictMonoOn_optWater_m (hβ_eq ▸ hβ) hx_pos hm₁ hm₂ hlt
  have hv₁_nn : 0 ≤ v₁ := by
    rcases eq_or_lt_of_le (mem_Ici.mp hm₁) with rfl | hm₁_pos
    · dsimp only [v₁]; rw [optFire_lam_zero]
    · have hlt' := t2_strictMonoOn_optFire_m hadm hxS (mem_Ici.mpr le_rfl) hm₁ hm₁_pos
      dsimp only at hlt'; rw [optFire_lam_zero] at hlt'; exact hlt'.le
  have hv_lt := t2_strictMonoOn_optFire_m hadm hxS hm₁ hm₂ hlt
  have hxθ : 0 < x ^ p.θ := Real.rpow_pos_of_pos hx_pos p.θ
  have hwater_lt : p.β * Real.log (1 + u₁) * x ^ p.θ < p.β * Real.log (1 + u₂) * x ^ p.θ :=
    mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) (by linarith)) (hβ_eq ▸ hβ)) hxθ
  have hs₂ := t2FireStat_optFire p (hγ_eq ▸ hγ) hx_pos hm₂_pos
  simp only [t2FireStat] at hs₂
  have hm_neg : m₂ * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₂)) < 0 := by
    have hv₂_pos : 0 < v₂ := lt_of_le_of_lt hv₁_nn hv_lt; linarith
  have hφ_lt := t2_fire_sub_strictAnti (hγ_eq ▸ hγ) hx_pos (by linarith)
    (neg_of_mul_neg_right hm_neg hm₂_pos.le) ⟨le_rfl, hv_lt.le⟩ ⟨hv_lt.le, le_rfl⟩ hv_lt
  dsimp only at hφ_lt; simp only [flow_apply]; linarith

private lemma t2_flow_fifty_neg {γ β x : ℝ} (hγ_lo : 1 / 8 ≤ γ) (hβ_lo : 1 / 100 ≤ β)
    (hx : x ∈ Icc ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20)) :
    flow (table2Params γ β) x (optWater (table2Params γ β) 0 x 50)
      (optFire (table2Params γ β) 0 x 50) < 0 := by
  obtain ⟨hx_pos, _, _⟩ := mem_Icc_table2_pos hγ_lo hx
  obtain ⟨hτ, hρ, hk, hα, hμ, hβ_eq, hθ, hγ_eq, _, hr⟩ := t2_param_eq γ β
  have hγ : 0 < (table2Params γ β).γ := by linarith
  set y : ℝ := x ^ (1 / 4 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos _
  have hy_lo : (20 / 21 : ℝ) ^ 5 ≤ y := by
    rw [← t2_pow20_rpow_nat (by norm_num) (by norm_num : (20 : ℝ) * (1 / 4 : ℝ) = (5 : ℕ))]
    exact Real.rpow_le_rpow (by norm_num) hx.1 (by norm_num)
  have hy_hi : y ≤ (23 / 24 : ℝ) ^ 5 := by
    rw [← t2_pow20_rpow_nat (by norm_num) (by norm_num : (20 : ℝ) * (1 / 4 : ℝ) = (5 : ℕ))]
    exact Real.rpow_le_rpow hx_pos.le hx.2 (by norm_num)
  have hy3 : x ^ (3 / 4 : ℝ) = y ^ 3 := by
    dsimp only [y]; rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hy4 : x = y ^ 4 := by
    dsimp only [y]; rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hy10 : ((20 / 21 : ℝ) ^ 2) ≤ x ^ (1 / 10 : ℝ) := by
    rw [← t2_pow20_rpow_nat (by norm_num) (by norm_num : (20 : ℝ) * (1 / 10 : ℝ) = (2 : ℕ))]
    exact Real.rpow_le_rpow (by norm_num) hx.1 (by norm_num)
  have hu_ge : (19 / 100 : ℝ) ≤ optWater (table2Params γ β) 0 x 50 := by
    rw [optWater_apply, hβ_eq, hr, hθ, mul_zero, Real.exp_zero, mul_one]
    have hsq : (2 * (19 / 100 : ℝ) + 1) ^ 2 ≤ 2 * β * 50 * x ^ (1 / 10 : ℝ) + 1 := by
      have hx10_pos : 0 ≤ x ^ (1 / 10 : ℝ) := by positivity
      have hb : 2 * (1 / 100 : ℝ) * 50 * (20 / 21 : ℝ) ^ 2 ≤ 2 * β * 50 * x ^ (1 / 10 : ℝ) :=
        mul_le_mul (by nlinarith) hy10 (by positivity) (by positivity)
      linarith [show (2 * (19 / 100 : ℝ) + 1) ^ 2 ≤
        2 * (1 / 100 : ℝ) * 50 * (20 / 21 : ℝ) ^ 2 + 1 by norm_num]
    linarith [Real.le_sqrt_of_sq_le hsq]
  have hlog_u := (t2LogLo_le_log (by norm_num)).trans
    (Real.log_le_log (by norm_num)
      (by linarith : 1 + 19 / 100 ≤ 1 + optWater (table2Params γ β) 0 x 50))
  have hv_ge : (3 / 10 : ℝ) ≤ optFire (table2Params γ β) 0 x 50 := by
    refine t2_le_optFire hγ hx_pos (by norm_num) (by norm_num) ?_
    simp only [t2FireStat]; rw [hk, hρ, hα, hγ_eq, hy3, hy4]
    have hdiv : (1 / 8 : ℝ) * y / (1 + 3 / 10) ≤ γ * y / (1 + 3 / 10) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ_lo hy_pos.le) (by norm_num)
    have hsub : (1 / 20 : ℝ) - γ * y / (1 + 3 / 10) ≤
        (1 / 20 : ℝ) - (1 / 8 : ℝ) * (20 / 21 : ℝ) ^ 5 / (1 + 3 / 10) := by
      have : (1 / 8 : ℝ) * (20 / 21 : ℝ) ^ 5 / (1 + 3 / 10) ≤ (1 / 8 : ℝ) * y / (1 + 3 / 10) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy_lo (by norm_num)) (by norm_num)
      linarith
    have hterm := (mul_le_mul_of_nonneg_left hsub (pow_nonneg hy_pos.le 3)).trans
      (mul_le_mul_of_nonpos_right (pow_le_pow_left₀ (by norm_num) hy_lo 3)
        (by norm_num : (1 / 20 : ℝ) - (1 / 8 : ℝ) * (20 / 21 : ℝ) ^ 5 / (1 + 3 / 10) ≤ 0))
    have hid : (1 / 20 : ℝ) * 1 * y ^ 3 - γ * y ^ 4 / (1 + 3 / 10) =
        y ^ 3 * ((1 / 20 : ℝ) - γ * y / (1 + 3 / 10)) := by ring
    rw [hid]
    linarith [show 2 * (3 / 10 : ℝ) + 50 * (((20 / 21 : ℝ) ^ 5) ^ 3 *
      ((1 / 20 : ℝ) - (1 / 8 : ℝ) * (20 / 21 : ℝ) ^ 5 / (1 + 3 / 10))) < 0 by norm_num]
  set p := table2Params γ β; set v := optFire p 0 x 50
  have hs := t2FireStat_optFire p hγ hx_pos (by norm_num : (0 : ℝ) < 50)
  simp only [t2FireStat] at hs
  have hm_neg : 50 * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) < 0 := by linarith
  have hψ_le := (t2_fire_sub_strictAnti hγ hx_pos (by norm_num : (-1 : ℝ) < 3 / 10)
    (neg_of_mul_neg_right hm_neg (by norm_num))).antitoneOn ⟨le_rfl, hv_ge⟩ ⟨hv_ge, le_rfl⟩ hv_ge
  have hlog_v := t2LogLo_le_log (by norm_num : (1 : ℝ) ≤ 1 + 3 / 10)
  have hlog_v_nn : 0 ≤ t2LogLo (1 + 3 / 10) := by rw [t2LogLo_apply]; norm_num
  have hlog_u_nn : 0 ≤ t2LogLo (1 + 19 / 100) := by rw [t2LogLo_apply]; norm_num
  have h1 : (1 + p.ρ * (3 / 10)) * p.k * x ^ p.α - p.γ * Real.log (1 + 3 / 10) * x - p.μ * x ≤
      y ^ 3 * ((1 + 3 / 10 : ℝ) * (1 / 20) -
        (1 / 20 + 1 / 8 * t2LogLo (1 + 3 / 10)) * (20 / 21 : ℝ) ^ 5) := by
    rw [hρ, hk, hα, hγ_eq, hμ]
    have hcoeff : (1 / 20 + 1 / 8 * t2LogLo (1 + 3 / 10)) * (20 / 21 : ℝ) ^ 5 ≤
        (1 / 20 + γ * Real.log (1 + 3 / 10)) * y :=
      mul_le_mul (by nlinarith) hy_lo (by positivity) (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hy_pos.le 3)
    have hid : (1 + 1 * (3 / 10 : ℝ)) * (1 / 20) * x ^ (3 / 4 : ℝ) -
        γ * Real.log (1 + 3 / 10) * x - 1 / 20 * x =
        y ^ 3 * ((1 + 3 / 10 : ℝ) * (1 / 20) - (1 / 20 + γ * Real.log (1 + 3 / 10)) * y) := by
      rw [hy3, hy4]; ring
    rw [hid]; nlinarith [pow_nonneg hy_pos.le 3]
  have hy3_le : y ^ 3 ≤ ((23 / 24 : ℝ) ^ 5) ^ 3 := pow_le_pow_left₀ hy_pos.le hy_hi 3
  have hfac_nn : 0 ≤ (1 + 3 / 10 : ℝ) * (1 / 20) -
      (1 / 20 + 1 / 8 * t2LogLo (1 + 3 / 10)) * (20 / 21 : ℝ) ^ 5 := by
    rw [t2LogLo_apply]; norm_num
  have hpoly_le : y ^ 3 * ((1 + 3 / 10 : ℝ) * (1 / 20) -
      (1 / 20 + 1 / 8 * t2LogLo (1 + 3 / 10)) * (20 / 21 : ℝ) ^ 5) ≤
      ((23 / 24 : ℝ) ^ 5) ^ 3 * ((1 + 3 / 10 : ℝ) * (1 / 20) -
        (1 / 20 + 1 / 8 * t2LogLo (1 + 3 / 10)) * (20 / 21 : ℝ) ^ 5) :=
    mul_le_mul_of_nonneg_right hy3_le hfac_nn
  have hwat_le : (1 / 100 : ℝ) * t2LogLo (1 + 19 / 100) * (20 / 21 : ℝ) ^ 2 ≤
      p.β * Real.log (1 + optWater p 0 x 50) * x ^ p.θ := by
    rw [hβ_eq, hθ]
    exact mul_le_mul (mul_le_mul hβ_lo hlog_u hlog_u_nn (by linarith)) hy10 (by positivity)
      (mul_nonneg (by linarith) (hlog_u_nn.trans hlog_u))
  have hnum : 1 / 100000 + ((23 / 24 : ℝ) ^ 5) ^ 3 * ((1 + 3 / 10 : ℝ) * (1 / 20) -
      (1 / 20 + 1 / 8 * t2LogLo (1 + 3 / 10)) * (20 / 21 : ℝ) ^ 5) -
      (1 / 100 : ℝ) * t2LogLo (1 + 19 / 100) * (20 / 21 : ℝ) ^ 2 < 0 := by
    rw [t2LogLo_apply, t2LogLo_apply]; norm_num
  rw [flow_apply, hτ]; linarith

private lemma t2_cont_optControls {γ β : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {s : Set ℝ}
    {xFun mFun : ℝ → ℝ} (hx_cont : ContinuousOn xFun s) (hm_cont : ContinuousOn mFun s)
    (hx_pos : ∀ x ∈ s, 0 < xFun x) (hm_nn : ∀ x ∈ s, 0 ≤ mFun x) :
    ContinuousOn (fun x ↦ flow (table2Params γ β) (xFun x)
      (optWater (table2Params γ β) 0 (xFun x) (mFun x))
      (optFire (table2Params γ β) 0 (xFun x) (mFun x))) s ∧
      ContinuousOn (fun x ↦ flowDerivX (table2Params γ β) (xFun x)
        (optWater (table2Params γ β) 0 (xFun x) (mFun x))
        (optFire (table2Params γ β) 0 (xFun x) (mFun x))) s := by
  set p := table2Params γ β
  obtain ⟨_, _, _, _, _, hβ_eq, _, hγ_eq, _, _⟩ := t2_param_eq γ β
  have hxα := hx_cont.rpow_const (p := p.α) fun x hx ↦ Or.inl (hx_pos x hx).ne'
  have hxθ := hx_cont.rpow_const (p := p.θ) fun x hx ↦ Or.inl (hx_pos x hx).ne'
  have hxα1 := hx_cont.rpow_const (p := p.α - 1) fun x hx ↦ Or.inl (hx_pos x hx).ne'
  have hxθ1 := hx_cont.rpow_const (p := p.θ - 1) fun x hx ↦ Or.inl (hx_pos x hx).ne'
  have hu : ContinuousOn (fun x ↦ optWater p 0 (xFun x) (mFun x)) s :=
    (((((continuousOn_const.mul hm_cont).mul continuousOn_const).mul hxθ).add
      continuousOn_const).sqrt.sub continuousOn_const |>.div_const 2).congr fun x _ ↦
      optWater_apply _ _ _ _
  have hv : ContinuousOn (fun x ↦ optFire p 0 (xFun x) (mFun x)) s := by
    have hA : ContinuousOn (fun x ↦
        p.k * mFun x * p.ρ * Real.exp (p.r * 0) * (xFun x) ^ p.α) s :=
      (((continuousOn_const.mul hm_cont).mul continuousOn_const).mul continuousOn_const).mul hxα
    have hrad : ContinuousOn (fun x ↦
        (p.k * mFun x * p.ρ * Real.exp (p.r * 0) * (xFun x) ^ p.α - 2) ^ 2 +
          8 * p.γ * mFun x * xFun x * Real.exp (p.r * 0)) s :=
      ((hA.sub continuousOn_const).pow 2).add
        (((continuousOn_const.mul hm_cont).mul hx_cont).mul continuousOn_const)
    exact (((hrad.sqrt.sub hA).sub continuousOn_const).div_const 4).congr fun x _ ↦
      optFire_apply _ _ _ _
  have hlogu : ContinuousOn (fun x ↦ Real.log (1 + optWater p 0 (xFun x) (mFun x))) s :=
    (continuousOn_const.add hu).log fun x hx ↦ by
      simp only [Pi.add_apply]
      linarith [optWater_nonneg p 0 (hβ_eq ▸ hβ.le) (hx_pos x hx).le (hm_nn x hx)]
  have hlogv : ContinuousOn (fun x ↦ Real.log (1 + optFire p 0 (xFun x) (mFun x))) s :=
    (continuousOn_const.add hv).log fun x hx ↦ by
      simp only [Pi.add_apply]
      rcases eq_or_lt_of_le (hm_nn x hx) with hm0 | hm_pos
      · rw [← hm0, optFire_lam_zero]; norm_num
      · linarith [neg_one_lt_optFire p 0 hm_pos (hγ_eq ▸ hγ) (hx_pos x hx)]
  exact ⟨((((continuousOn_const.add (((continuousOn_const.add (continuousOn_const.mul hv)).mul
      continuousOn_const).mul hxα)).sub (continuousOn_const.mul hx_cont)).sub
      ((continuousOn_const.mul hlogu).mul hxθ)).sub
      ((continuousOn_const.mul hlogv).mul hx_cont)).congr fun x _ ↦ flow_apply _ _ _ _,
    (((((continuousOn_const.add (continuousOn_const.mul hv)).mul continuousOn_const).mul
      continuousOn_const).mul hxα1).sub continuousOn_const |>.sub
      (((continuousOn_const.mul hlogu).mul continuousOn_const).mul hxθ1) |>.sub
      (continuousOn_const.mul hlogv)).congr fun x _ ↦ flowDerivX_apply _ _ _ _⟩

private lemma t2_existsUnique_branchM {γ β x : ℝ} (hγ_lo : 1 / 8 ≤ γ) (hβ_lo : 1 / 100 ≤ β)
    (hβγ : β < γ) (hx : x ∈ Icc ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20)) :
    ∃! m ∈ Ioo (0 : ℝ) 50, flow (table2Params γ β) x
      (optWater (table2Params γ β) 0 x m) (optFire (table2Params γ β) 0 x m) = 0 := by
  obtain ⟨hx_pos, hx_le1, _⟩ := mem_Icc_table2_pos (β := β) hγ_lo hx
  obtain ⟨hτ, hρ, hk, hα, hμ, _, _, _, _, _⟩ := t2_param_eq γ β
  have h0_pos : 0 < flow (table2Params γ β) x
      (optWater (table2Params γ β) 0 x 0) (optFire (table2Params γ β) 0 x 0) := by
    rw [optWater_lam_zero, optFire_lam_zero, flow_zero_left, hτ, hρ, hk, hα, hμ]
    have hx_le := Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
    rw [Real.rpow_one] at hx_le; simp only [mul_zero, add_zero, Real.log_one]; linarith
  have hcont := (t2_cont_optControls (γ := γ) (β := β) (by linarith) (by linarith)
    continuousOn_const continuousOn_id (fun _ _ ↦ hx_pos)
    (fun _ hm ↦ (mem_Icc.mp hm).1) (s := Icc 0 50)).1
  obtain ⟨m, hm_mem, hm_eq⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 50) hcont
    ⟨t2_flow_fifty_neg hγ_lo hβ_lo hx, h0_pos⟩
  dsimp only [id_eq] at hm_eq
  refine ⟨m, ⟨hm_mem, hm_eq⟩, fun m' ⟨hm'_mem, hm'_eq⟩ ↦ ?_⟩
  by_contra hne
  have hanti := t2_strictAntiOn_flow hγ_lo hβ_lo hβγ hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' := hanti (mem_Ici.mpr hm'_mem.1.le) (mem_Ici.mpr hm_mem.1.le) hlt
    dsimp only at hlt'; linarith
  · have hgt' := hanti (mem_Ici.mpr hm_mem.1.le) (mem_Ici.mpr hm'_mem.1.le) hgt
    dsimp only at hgt'; linarith

private noncomputable def t2BranchM (γ β x : ℝ) : ℝ :=
  @dite _ (1 / 8 ≤ γ ∧ 1 / 100 ≤ β ∧ β < γ ∧
      x ∈ Icc ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (t2_existsUnique_branchM h.1 h.2.1 h.2.2.1 h.2.2.2).exists)
    (fun _ ↦ 0)

private lemma t2BranchM_spec {γ β x : ℝ} (hγ_lo : 1 / 8 ≤ γ) (hβ_lo : 1 / 100 ≤ β) (hβγ : β < γ)
    (hx : x ∈ Icc ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20)) :
    t2BranchM γ β x ∈ Ioo (0 : ℝ) 50 ∧
      flow (table2Params γ β) x (optWater (table2Params γ β) 0 x (t2BranchM γ β x))
        (optFire (table2Params γ β) 0 x (t2BranchM γ β x)) = 0 := by
  have h : 1 / 8 ≤ γ ∧ 1 / 100 ≤ β ∧ β < γ ∧
      x ∈ Icc ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20) := ⟨hγ_lo, hβ_lo, hβγ, hx⟩
  have heq : t2BranchM γ β x =
      Classical.choose (t2_existsUnique_branchM h.1 h.2.1 h.2.2.1 h.2.2.2).exists :=
    dite_eq_left h
  rw [heq]; exact Classical.choose_spec (t2_existsUnique_branchM h.1 h.2.1 h.2.2.1 h.2.2.2).exists

private lemma t2_cont_branchM {γ β : ℝ} (hγ_lo : 1 / 8 ≤ γ) (hβ_lo : 1 / 100 ≤ β) (hβγ : β < γ) :
    ContinuousOn (t2BranchM γ β) (Icc ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20)) := by
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  obtain ⟨hm₀_mem, _⟩ := t2BranchM_spec hγ_lo hβ_lo hβγ hx₀
  set m₀ := t2BranchM γ β x₀
  set η := min (ε / 2) (min (m₀ / 2) ((50 - m₀) / 2))
  have hη_pos : 0 < η := by
    have : 0 < m₀ := hm₀_mem.1; have : 0 < 50 - m₀ := sub_pos.mpr hm₀_mem.2; positivity
  have hη_lt : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  set m₁ := m₀ - η; set m₂ := m₀ + η
  have hm₁_nn : 0 ≤ m₁ := by
    have hη_le : η ≤ m₀ / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith [hm₀_mem.1]
  have hm₂_nn : 0 ≤ m₂ := by linarith [hm₀_mem.1]
  have hanti₀ := t2_strictAntiOn_flow hγ_lo hβ_lo hβγ hx₀
  have hF₁_pos : 0 < flow (table2Params γ β) x₀
      (optWater (table2Params γ β) 0 x₀ m₁) (optFire (table2Params γ β) 0 x₀ m₁) := by
    linarith [hanti₀ (mem_Ici.mpr hm₁_nn) (mem_Ici.mpr hm₀_mem.1.le) (by linarith : m₁ < m₀)]
  have hF₂_neg : flow (table2Params γ β) x₀
      (optWater (table2Params γ β) 0 x₀ m₂) (optFire (table2Params γ β) 0 x₀ m₂) < 0 := by
    linarith [hanti₀ (mem_Ici.mpr hm₀_mem.1.le) (mem_Ici.mpr hm₂_nn) (by linarith : m₀ < m₂)]
  have hcF := fun (m : ℝ) (hm : 0 ≤ m) ↦
    (t2_cont_optControls (γ := γ) (β := β) (by linarith) (by linarith) continuousOn_id
      continuousOn_const (fun x hx ↦ (mem_Icc_table2_pos (β := β) hγ_lo hx).1)
      (fun _ _ ↦ hm)).1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp (hcF m₁ hm₁_nn) x₀ hx₀ _ hF₁_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp (hcF m₂ hm₂_nn) x₀ hx₀ _
    (neg_pos.mpr hF₂_neg)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx hdist ↦ ?_⟩
  have hF₁_x : 0 < flow (table2Params γ β) x
      (optWater (table2Params γ β) 0 x m₁) (optFire (table2Params γ β) 0 x m₁) := by
    have h := hδ₁ x hx (lt_of_lt_of_le hdist (min_le_left _ _))
    dsimp only [id_eq] at h; rw [Real.dist_eq, abs_sub_lt_iff] at h; linarith
  have hF₂_x : flow (table2Params γ β) x
      (optWater (table2Params γ β) 0 x m₂) (optFire (table2Params γ β) 0 x m₂) < 0 := by
    have h := hδ₂ x hx (lt_of_lt_of_le hdist (min_le_right _ _))
    dsimp only [id_eq] at h; rw [Real.dist_eq, abs_sub_lt_iff] at h; linarith
  obtain ⟨hm_mem, hm_flow⟩ := t2BranchM_spec hγ_lo hβ_lo hβγ hx
  have hanti_x := t2_strictAntiOn_flow hγ_lo hβ_lo hβγ hx
  have hm_gt : m₁ < t2BranchM γ β x := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hF₁_x; rw [hm_flow] at hF₁_x; exact lt_irrefl _ hF₁_x
    · have := hanti_x (mem_Ici.mpr hm_mem.1.le) (mem_Ici.mpr hm₁_nn) hlt; linarith
  have hm_lt : t2BranchM γ β x < m₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hF₂_x; rw [hm_flow] at hF₂_x; exact lt_irrefl _ hF₂_x
    · have := hanti_x (mem_Ici.mpr hm₂_nn) (mem_Ici.mpr hm_mem.1.le) hlt; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma t2_uv_bracket {γ β q m u_lo u_hi v_lo v_hi : ℝ} (hγ : 0 < γ) (hq : 0 < q)
    (hm : 0 < m)
    (hcond : 0 ≤ u_lo ∧ u_lo ≤ u_hi ∧ 0 ≤ v_lo ∧ v_lo ≤ v_hi ∧
      (2 * u_lo + 1) ^ 2 ≤ 2 * β * m * q ^ 2 + 1 ∧
      2 * β * m * q ^ 2 + 1 ≤ (2 * u_hi + 1) ^ 2 ∧
      2 * v_lo + m * (1 / 20 * q ^ 15 - γ * q ^ 20 / (1 + v_lo)) ≤ 0 ∧
      0 ≤ 2 * v_hi + m * (1 / 20 * q ^ 15 - γ * q ^ 20 / (1 + v_hi))) :
    u_lo ≤ optWater (table2Params γ β) 0 (q ^ (20 : ℕ)) m ∧
      optWater (table2Params γ β) 0 (q ^ (20 : ℕ)) m ≤ u_hi ∧
      v_lo ≤ optFire (table2Params γ β) 0 (q ^ (20 : ℕ)) m ∧
      optFire (table2Params γ β) 0 (q ^ (20 : ℕ)) m ≤ v_hi := by
  obtain ⟨_, _, _, _, hu1, hu2, hv1, hv2⟩ := hcond
  have hx := pow_pos hq 20
  obtain ⟨_, hρ, hk, hα, _, hβ_eq, hθ, hγ_eq, _, hr⟩ := t2_param_eq γ β
  have ha : (q ^ (20 : ℕ)) ^ (table2Params γ β).α = q ^ 15 := by
    rw [hα]; exact t2_pow20_rpow_nat hq (by norm_num : (20 : ℝ) * (3 / 4 : ℝ) = (15 : ℕ))
  have hu_eq : optWater (table2Params γ β) 0 (q ^ (20 : ℕ)) m =
      (Real.sqrt (2 * β * m * q ^ 2 + 1) - 1) / 2 := by
    rw [optWater_apply, hβ_eq, hr, hθ,
      t2_pow20_rpow_nat hq (by norm_num : (20 : ℝ) * (1 / 10 : ℝ) = (2 : ℕ)),
      mul_zero, Real.exp_zero, mul_one]
  refine ⟨by rw [hu_eq]; linarith [Real.le_sqrt_of_sq_le hu1],
    by rw [hu_eq]; linarith [Real.sqrt_le_iff.mpr ⟨by linarith, hu2⟩],
    t2_le_optFire (hγ_eq ▸ hγ) hx hm (by linarith) (by
      simpa only [t2FireStat, hk, hρ, mul_one, ha, hγ_eq] using hv1),
    t2_optFire_le (hγ_eq ▸ hγ) hx hm (by linarith) (by
      simpa only [t2FireStat, hk, hρ, mul_one, ha, hγ_eq] using hv2)⟩

private lemma t2_branchM_fx_bounds {γ β q m_lo m_hi
    ul_lo ul_hi vl_lo vl_hi uh_lo uh_hi vh_lo vh_hi : ℝ}
    (hγ_lo : 1 / 8 ≤ γ) (hβ_lo : 1 / 100 ≤ β) (hβγ : β < γ) (hq : 0 < q)
    (hx_mem : q ^ (20 : ℕ) ∈ Icc ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20))
    (hm_cond : 0 < m_lo ∧ m_lo < m_hi ∧ 0 ≤ ul_lo ∧ 0 ≤ vl_lo ∧ 0 ≤ uh_lo ∧ 0 ≤ vh_lo)
    (hlo : ul_lo ≤ optWater (table2Params γ β) 0 (q ^ (20 : ℕ)) m_lo ∧
      optWater (table2Params γ β) 0 (q ^ (20 : ℕ)) m_lo ≤ ul_hi ∧
      vl_lo ≤ optFire (table2Params γ β) 0 (q ^ (20 : ℕ)) m_lo ∧
      optFire (table2Params γ β) 0 (q ^ (20 : ℕ)) m_lo ≤ vl_hi)
    (hhi : uh_lo ≤ optWater (table2Params γ β) 0 (q ^ (20 : ℕ)) m_hi ∧
      optWater (table2Params γ β) 0 (q ^ (20 : ℕ)) m_hi ≤ uh_hi ∧
      vh_lo ≤ optFire (table2Params γ β) 0 (q ^ (20 : ℕ)) m_hi ∧
      optFire (table2Params γ β) 0 (q ^ (20 : ℕ)) m_hi ≤ vh_hi)
    (hF_pos : 0 < 1 / 100000 + (1 + vl_lo) * (1 / 20) * q ^ 15 - (1 / 20) * q ^ 20 -
      β * t2LogHi (1 + ul_hi) * q ^ 2 - γ * t2LogHi (1 + vl_hi) * q ^ 20)
    (hF_neg : 1 / 100000 + (1 + vh_hi) * (1 / 20) * q ^ 15 - (1 / 20) * q ^ 20 -
      β * t2LogLo (1 + uh_lo) * q ^ 2 - γ * t2LogLo (1 + vh_lo) * q ^ 20 < 0) :
    m_lo < t2BranchM γ β (q ^ (20 : ℕ)) ∧ t2BranchM γ β (q ^ (20 : ℕ)) < m_hi ∧
      (1 + vl_lo) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ - 1 / 20 -
        β * t2LogHi (1 + uh_hi) * (1 / 10) * (q ^ 18)⁻¹ - γ * t2LogHi (1 + vh_hi) ≤
        flowDerivX (table2Params γ β) (q ^ (20 : ℕ))
          (optWater (table2Params γ β) 0 (q ^ (20 : ℕ)) (t2BranchM γ β (q ^ (20 : ℕ))))
          (optFire (table2Params γ β) 0 (q ^ (20 : ℕ)) (t2BranchM γ β (q ^ (20 : ℕ)))) ∧
      flowDerivX (table2Params γ β) (q ^ (20 : ℕ))
        (optWater (table2Params γ β) 0 (q ^ (20 : ℕ)) (t2BranchM γ β (q ^ (20 : ℕ))))
        (optFire (table2Params γ β) 0 (q ^ (20 : ℕ)) (t2BranchM γ β (q ^ (20 : ℕ)))) ≤
        (1 + vh_hi) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ - 1 / 20 -
          β * t2LogLo (1 + ul_lo) * (1 / 10) * (q ^ 18)⁻¹ - γ * t2LogLo (1 + vl_lo) := by
  obtain ⟨hm_lo, hm_lt, hul_nn, hvl_nn, huh_nn, hvh_nn⟩ := hm_cond
  have hm_hi := hm_lo.trans hm_lt
  obtain ⟨hτ, hρ, hk, hα, hμ, hβ_eq, hθ, hγ_eq, _, _⟩ := t2_param_eq γ β
  set p := table2Params γ β
  have hf_eq : ∀ u v : ℝ, flow p (q ^ (20 : ℕ)) u v = 1 / 100000 + (1 + v) * (1 / 20) * q ^ 15 -
      (1 / 20) * q ^ 20 - β * Real.log (1 + u) * q ^ 2 - γ * Real.log (1 + v) * q ^ 20 := by
    intro u v
    rw [flow_apply, hτ, hρ, hk, hα, hμ, hβ_eq, hθ, hγ_eq,
      t2_pow20_rpow_nat hq (by norm_num : (20 : ℝ) * (3 / 4 : ℝ) = (15 : ℕ)),
      t2_pow20_rpow_nat hq (by norm_num : (20 : ℝ) * (1 / 10 : ℝ) = (2 : ℕ)), one_mul]
  have hβ : 0 < β := by linarith
  have hγ : 0 < γ := by linarith
  have hq15 : 0 ≤ (1 / 20 : ℝ) * q ^ 15 := by positivity
  have hlu1 := t2_log_bracket hul_nn ⟨hlo.1, hlo.2.1⟩
  have hlv1 := t2_log_bracket hvl_nn ⟨hlo.2.2.1, hlo.2.2.2⟩
  have hlu2 := t2_log_bracket huh_nn ⟨hhi.1, hhi.2.1⟩
  have hlv2 := t2_log_bracket hvh_nn ⟨hhi.2.2.1, hhi.2.2.2⟩
  have hFl : 0 < flow p (q ^ (20 : ℕ))
      (optWater p 0 (q ^ (20 : ℕ)) m_lo) (optFire p 0 (q ^ (20 : ℕ)) m_lo) := by
    have ha1 : (1 + vl_lo) * (1 / 20) * q ^ 15 ≤
        (1 + optFire p 0 (q ^ (20 : ℕ)) m_lo) * (1 / 20) * q ^ 15 := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [hlo.2.2.1]) hq15
    have ha2 := t2_mul_le_mul3 hβ.le (sq_nonneg q) hlu1.2
    have ha3 := t2_mul_le_mul3 hγ.le (pow_nonneg hq.le 20) hlv1.2
    rw [hf_eq]; linarith
  have hFh : flow p (q ^ (20 : ℕ))
      (optWater p 0 (q ^ (20 : ℕ)) m_hi) (optFire p 0 (q ^ (20 : ℕ)) m_hi) < 0 := by
    have hb1 : (1 + optFire p 0 (q ^ (20 : ℕ)) m_hi) * (1 / 20) * q ^ 15 ≤
        (1 + vh_hi) * (1 / 20) * q ^ 15 := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [hhi.2.2.2]) hq15
    have hb2 := t2_mul_le_mul3 hβ.le (sq_nonneg q) hlu2.1
    have hb3 := t2_mul_le_mul3 hγ.le (pow_nonneg hq.le 20) hlv2.1
    rw [hf_eq]; linarith
  obtain ⟨hm_mem, hm_flow⟩ := t2BranchM_spec hγ_lo hβ_lo hβγ hx_mem
  have hanti := t2_strictAntiOn_flow hγ_lo hβ_lo hβγ hx_mem
  have hm_gt : m_lo < t2BranchM γ β (q ^ (20 : ℕ)) := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hFl; rw [hm_flow] at hFl; exact lt_irrefl _ hFl
    · have := hanti (mem_Ici.mpr hm_mem.1.le) (mem_Ici.mpr hm_lo.le) hlt; linarith
  have hm_lt' : t2BranchM γ β (q ^ (20 : ℕ)) < m_hi := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hFh; rw [hm_flow] at hFh; exact lt_irrefl _ hFh
    · have := hanti (mem_Ici.mpr hm_hi.le) (mem_Ici.mpr hm_mem.1.le) hlt; linarith
  obtain ⟨hx_pos, _, hxS⟩ := mem_Icc_table2_pos hγ_lo hx_mem
  have hmono_u := t2_strictMonoOn_optWater_m (hβ_eq ▸ hβ) hx_pos
  have hmono_v := t2_strictMonoOn_optFire_m (table2Params_strictAdmissible hβ hβγ) hxS
  have hu_b : ul_lo ≤ optWater p 0 (q ^ (20 : ℕ)) (t2BranchM γ β (q ^ (20 : ℕ))) ∧
      optWater p 0 (q ^ (20 : ℕ)) (t2BranchM γ β (q ^ (20 : ℕ))) ≤ uh_hi :=
    ⟨hlo.1.trans (hmono_u (mem_Ici.mpr hm_lo.le) (mem_Ici.mpr hm_mem.1.le) hm_gt).le,
      (hmono_u (mem_Ici.mpr hm_mem.1.le) (mem_Ici.mpr hm_hi.le) hm_lt').le.trans hhi.2.1⟩
  have hv_b : vl_lo ≤ optFire p 0 (q ^ (20 : ℕ)) (t2BranchM γ β (q ^ (20 : ℕ))) ∧
      optFire p 0 (q ^ (20 : ℕ)) (t2BranchM γ β (q ^ (20 : ℕ))) ≤ vh_hi :=
    ⟨hlo.2.2.1.trans (hmono_v (mem_Ici.mpr hm_lo.le) (mem_Ici.mpr hm_mem.1.le) hm_gt).le,
      (hmono_v (mem_Ici.mpr hm_mem.1.le) (mem_Ici.mpr hm_hi.le) hm_lt').le.trans hhi.2.2.2⟩
  obtain ⟨hlu_lo, hlu_hi⟩ := t2_log_bracket hul_nn hu_b
  obtain ⟨hlv_lo, hlv_hi⟩ := t2_log_bracket hvl_nn hv_b
  set u := optWater p 0 (q ^ (20 : ℕ)) (t2BranchM γ β (q ^ (20 : ℕ)))
  set v := optFire p 0 (q ^ (20 : ℕ)) (t2BranchM γ β (q ^ (20 : ℕ)))
  have hfx_eq : flowDerivX p (q ^ (20 : ℕ)) u v =
      (1 + v) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ - 1 / 20 -
        β * Real.log (1 + u) * (1 / 10) * (q ^ 18)⁻¹ - γ * Real.log (1 + v) := by
    rw [flowDerivX_apply, hρ, hk, hα, hμ, hβ_eq, hθ, hγ_eq,
      t2_pow20_rpow_neg_nat hq (by norm_num : (20 : ℝ) * ((3 / 4 : ℝ) - 1) = -((5 : ℕ) : ℝ)),
      t2_pow20_rpow_neg_nat hq (by norm_num : (20 : ℝ) * ((1 / 10 : ℝ) - 1) = -((18 : ℕ) : ℝ)),
      one_mul]
  have hq5 : 0 ≤ (1 / 20 : ℝ) * (3 / 4) * (q ^ 5)⁻¹ := by positivity
  have hq18 : 0 ≤ (1 / 10) * (q ^ 18)⁻¹ := by positivity
  have hc1 : (1 + vl_lo) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ ≤
      (1 + v) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ := by
    rw [mul_assoc (1 + vl_lo), mul_assoc (1 + vl_lo), mul_assoc (1 + v), mul_assoc (1 + v)]
    exact mul_le_mul_of_nonneg_right (by linarith [hv_b.1]) hq5
  have hc2 : β * Real.log (1 + u) * (1 / 10) * (q ^ 18)⁻¹ ≤
      β * t2LogHi (1 + uh_hi) * (1 / 10) * (q ^ 18)⁻¹ := by
    rw [mul_assoc (β * Real.log (1 + u)), mul_assoc (β * t2LogHi (1 + uh_hi))]
    exact t2_mul_le_mul3 hβ.le hq18 hlu_hi
  have hc3 : (1 + v) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ ≤
      (1 + vh_hi) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ := by
    rw [mul_assoc (1 + v), mul_assoc (1 + v), mul_assoc (1 + vh_hi), mul_assoc (1 + vh_hi)]
    exact mul_le_mul_of_nonneg_right (by linarith [hv_b.2]) hq5
  have hc4 : β * t2LogLo (1 + ul_lo) * (1 / 10) * (q ^ 18)⁻¹ ≤
      β * Real.log (1 + u) * (1 / 10) * (q ^ 18)⁻¹ := by
    rw [mul_assoc (β * t2LogLo (1 + ul_lo)), mul_assoc (β * Real.log (1 + u))]
    exact t2_mul_le_mul3 hβ.le hq18 hlu_lo
  have hc5 := mul_le_mul_of_nonneg_left hlv_hi hγ.le
  have hc6 := mul_le_mul_of_nonneg_left hlv_lo hγ.le
  exact ⟨hm_gt, hm_lt', by rw [hfx_eq]; linarith, by rw [hfx_eq]; linarith⟩

private lemma table2_highSteadyState_of_brackets
    {γ β : ℝ} (hγ_lo : 1 / 8 ≤ γ) (hβ_lo : 1 / 100 ≤ β) (hβγ : β < γ)
    (u1l_lo u1l_hi v1l_lo v1l_hi u1h_lo u1h_hi v1h_lo v1h_hi
     u2l_lo u2l_hi v2l_lo v2l_hi u2h_lo u2h_hi v2h_lo v2h_hi : ℝ)
    (h1_nn : 0 ≤ u1l_lo ∧ 0 ≤ v1l_lo ∧ 0 ≤ u1h_lo ∧ 0 ≤ v1h_lo)
    (h1_lo : 0 ≤ u1l_lo ∧ u1l_lo ≤ u1l_hi ∧ 0 ≤ v1l_lo ∧ v1l_lo ≤ v1l_hi ∧
      (2 * u1l_lo + 1) ^ 2 ≤ 2 * β * (33 / 2) * (20 / 21 : ℝ) ^ 2 + 1 ∧
      2 * β * (33 / 2) * (20 / 21 : ℝ) ^ 2 + 1 ≤ (2 * u1l_hi + 1) ^ 2 ∧
      2 * v1l_lo + (33 / 2 : ℝ) * (1 / 20 * (20 / 21 : ℝ) ^ 15 -
        γ * (20 / 21 : ℝ) ^ 20 / (1 + v1l_lo)) ≤ 0 ∧
      0 ≤ 2 * v1l_hi + (33 / 2 : ℝ) * (1 / 20 * (20 / 21 : ℝ) ^ 15 -
        γ * (20 / 21 : ℝ) ^ 20 / (1 + v1l_hi)))
    (h1_hi : 0 ≤ u1h_lo ∧ u1h_lo ≤ u1h_hi ∧ 0 ≤ v1h_lo ∧ v1h_lo ≤ v1h_hi ∧
      (2 * u1h_lo + 1) ^ 2 ≤ 2 * β * (37 / 2) * (20 / 21 : ℝ) ^ 2 + 1 ∧
      2 * β * (37 / 2) * (20 / 21 : ℝ) ^ 2 + 1 ≤ (2 * u1h_hi + 1) ^ 2 ∧
      2 * v1h_lo + (37 / 2 : ℝ) * (1 / 20 * (20 / 21 : ℝ) ^ 15 -
        γ * (20 / 21 : ℝ) ^ 20 / (1 + v1h_lo)) ≤ 0 ∧
      0 ≤ 2 * v1h_hi + (37 / 2 : ℝ) * (1 / 20 * (20 / 21 : ℝ) ^ 15 -
        γ * (20 / 21 : ℝ) ^ 20 / (1 + v1h_hi)))
    (hF1_pos : 0 < 1 / 100000 + (1 + v1l_lo) * (1 / 20) * (20 / 21 : ℝ) ^ 15 -
      (1 / 20) * (20 / 21 : ℝ) ^ 20 - β * t2LogHi (1 + u1l_hi) * (20 / 21 : ℝ) ^ 2 -
      γ * t2LogHi (1 + v1l_hi) * (20 / 21 : ℝ) ^ 20)
    (hF1_neg : 1 / 100000 + (1 + v1h_hi) * (1 / 20) * (20 / 21 : ℝ) ^ 15 -
      (1 / 20) * (20 / 21 : ℝ) ^ 20 - β * t2LogLo (1 + u1h_lo) * (20 / 21 : ℝ) ^ 2 -
      γ * t2LogLo (1 + v1h_lo) * (20 / 21 : ℝ) ^ 20 < 0)
    (hres1 : 0 < 1 / 20 - ((1 + v1h_hi) * (1 / 20) * (3 / 4) * ((20 / 21 : ℝ) ^ 5)⁻¹ - 1 / 20 -
        β * t2LogLo (1 + u1l_lo) * (1 / 10) * ((20 / 21 : ℝ) ^ 18)⁻¹ - γ * t2LogLo (1 + v1l_lo)) ∧
      1 - (33 / 2 : ℝ) * (1 / 20 - ((1 + v1h_hi) * (1 / 20) * (3 / 4) * ((20 / 21 : ℝ) ^ 5)⁻¹ -
        1 / 20 - β * t2LogLo (1 + u1l_lo) * (1 / 10) * ((20 / 21 : ℝ) ^ 18)⁻¹ -
        γ * t2LogLo (1 + v1l_lo))) < 0)
    (h2_nn : 0 ≤ u2l_lo ∧ 0 ≤ v2l_lo ∧ 0 ≤ u2h_lo ∧ 0 ≤ v2h_lo)
    (h2_lo : 0 ≤ u2l_lo ∧ u2l_lo ≤ u2l_hi ∧ 0 ≤ v2l_lo ∧ v2l_lo ≤ v2l_hi ∧
      (2 * u2l_lo + 1) ^ 2 ≤ 2 * β * (23 / 2) * (23 / 24 : ℝ) ^ 2 + 1 ∧
      2 * β * (23 / 2) * (23 / 24 : ℝ) ^ 2 + 1 ≤ (2 * u2l_hi + 1) ^ 2 ∧
      2 * v2l_lo + (23 / 2 : ℝ) * (1 / 20 * (23 / 24 : ℝ) ^ 15 -
        γ * (23 / 24 : ℝ) ^ 20 / (1 + v2l_lo)) ≤ 0 ∧
      0 ≤ 2 * v2l_hi + (23 / 2 : ℝ) * (1 / 20 * (23 / 24 : ℝ) ^ 15 -
        γ * (23 / 24 : ℝ) ^ 20 / (1 + v2l_hi)))
    (h2_hi : 0 ≤ u2h_lo ∧ u2h_lo ≤ u2h_hi ∧ 0 ≤ v2h_lo ∧ v2h_lo ≤ v2h_hi ∧
      (2 * u2h_lo + 1) ^ 2 ≤ 2 * β * (27 / 2) * (23 / 24 : ℝ) ^ 2 + 1 ∧
      2 * β * (27 / 2) * (23 / 24 : ℝ) ^ 2 + 1 ≤ (2 * u2h_hi + 1) ^ 2 ∧
      2 * v2h_lo + (27 / 2 : ℝ) * (1 / 20 * (23 / 24 : ℝ) ^ 15 -
        γ * (23 / 24 : ℝ) ^ 20 / (1 + v2h_lo)) ≤ 0 ∧
      0 ≤ 2 * v2h_hi + (27 / 2 : ℝ) * (1 / 20 * (23 / 24 : ℝ) ^ 15 -
        γ * (23 / 24 : ℝ) ^ 20 / (1 + v2h_hi)))
    (hF2_pos : 0 < 1 / 100000 + (1 + v2l_lo) * (1 / 20) * (23 / 24 : ℝ) ^ 15 -
      (1 / 20) * (23 / 24 : ℝ) ^ 20 - β * t2LogHi (1 + u2l_hi) * (23 / 24 : ℝ) ^ 2 -
      γ * t2LogHi (1 + v2l_hi) * (23 / 24 : ℝ) ^ 20)
    (hF2_neg : 1 / 100000 + (1 + v2h_hi) * (1 / 20) * (23 / 24 : ℝ) ^ 15 -
      (1 / 20) * (23 / 24 : ℝ) ^ 20 - β * t2LogLo (1 + u2h_lo) * (23 / 24 : ℝ) ^ 2 -
      γ * t2LogLo (1 + v2h_lo) * (23 / 24 : ℝ) ^ 20 < 0)
    (hres2 : 0 ≤ 1 / 20 - ((1 + v2l_lo) * (1 / 20) * (3 / 4) * ((23 / 24 : ℝ) ^ 5)⁻¹ - 1 / 20 -
        β * t2LogHi (1 + u2h_hi) * (1 / 10) * ((23 / 24 : ℝ) ^ 18)⁻¹ - γ * t2LogHi (1 + v2h_hi)) ∧
      0 < 1 - (27 / 2 : ℝ) * (1 / 20 - ((1 + v2l_lo) * (1 / 20) * (3 / 4) *
        ((23 / 24 : ℝ) ^ 5)⁻¹ - 1 / 20 - β * t2LogHi (1 + u2h_hi) * (1 / 10) *
        ((23 / 24 : ℝ) ^ 18)⁻¹ - γ * t2LogHi (1 + v2h_hi)))) :
    ∃ x_s ∈ Ioo ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20),
      ∃ u_s v_s m_s : ℝ, let p := table2Params γ β
        p.StrictAdmissible ∧ switchingPoint p < x_s ∧ 0 < u_s ∧ 0 < v_s ∧ 0 < m_s ∧
          u_s = optWater p 0 x_s m_s ∧ v_s = optFire p 0 x_s m_s ∧
          1 + v_s < fireBranchThreshold p x_s ∧
          u_s = waterFeedback p v_s x_s ∧ v_s = fireFeedback p u_s x_s ∧
          flow p x_s u_s v_s = 0 ∧ waterEvolution p v_s x_s = 0 ∧
          fireEvolution p u_s x_s = 0 ∧
          p.c = m_s * (p.r - flowDerivX p x_s u_s v_s) ∧
          flowDerivX p x_s u_s v_s < p.r ∧
          |x_s - 2 / 5| < 3 / 100 := by
  have hβ : 0 < β := by linarith
  have hγ : 0 < γ := by linarith
  set p := table2Params γ β
  obtain ⟨_, hρ, hk, hα, _, hβ_eq, _, hγ_eq, hc_eq, hr_eq⟩ := t2_param_eq γ β
  have h1_mem : ((20 / 21 : ℝ) ^ 20) ∈ Icc ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20) :=
    ⟨le_rfl, by norm_num⟩
  have h2_mem : ((23 / 24 : ℝ) ^ 20) ∈ Icc ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20) :=
    ⟨by norm_num, le_rfl⟩
  obtain ⟨hm1_lo, _, _, hfx1_hi⟩ := t2_branchM_fx_bounds hγ_lo hβ_lo hβγ (by norm_num) h1_mem
    ⟨by norm_num, by norm_num, h1_nn⟩
    (t2_uv_bracket hγ (by norm_num) (by norm_num) h1_lo)
    (t2_uv_bracket hγ (by norm_num) (by norm_num) h1_hi) hF1_pos hF1_neg
  obtain ⟨_, hm2_hi, hfx2_lo, _⟩ := t2_branchM_fx_bounds hγ_lo hβ_lo hβγ (by norm_num) h2_mem
    ⟨by norm_num, by norm_num, h2_nn⟩
    (t2_uv_bracket hγ (by norm_num) (by norm_num) h2_lo)
    (t2_uv_bracket hγ (by norm_num) (by norm_num) h2_hi) hF2_pos hF2_neg
  have hm2_pos := (t2BranchM_spec hγ_lo hβ_lo hβγ h2_mem).1.1
  let res : ℝ → ℝ := fun x ↦ p.c - t2BranchM γ β x * (p.r - flowDerivX p x
    (optWater p 0 x (t2BranchM γ β x)) (optFire p 0 x (t2BranchM γ β x)))
  have hres_neg : res ((20 / 21 : ℝ) ^ 20) < 0 := by
    have hm1_pos : 0 < t2BranchM γ β ((20 / 21 : ℝ) ^ 20) :=
      (by norm_num : (0 : ℝ) < 33 / 2).trans hm1_lo
    set c1 := 1 / 20 - ((1 + v1h_hi) * (1 / 20) * (3 / 4) * ((20 / 21 : ℝ) ^ 5)⁻¹ - 1 / 20 -
      β * t2LogLo (1 + u1l_lo) * (1 / 10) * ((20 / 21 : ℝ) ^ 18)⁻¹ - γ * t2LogLo (1 + v1l_lo))
    have hdiff1 : c1 ≤ 1 / 20 - flowDerivX p ((20 / 21 : ℝ) ^ 20)
        (optWater p 0 ((20 / 21 : ℝ) ^ 20) (t2BranchM γ β ((20 / 21 : ℝ) ^ 20)))
        (optFire p 0 ((20 / 21 : ℝ) ^ 20) (t2BranchM γ β ((20 / 21 : ℝ) ^ 20))) :=
      sub_le_sub_left hfx1_hi (1 / 20)
    have hmul1 : (33 / 2 : ℝ) * c1 ≤ t2BranchM γ β ((20 / 21 : ℝ) ^ 20) *
        (1 / 20 - flowDerivX p ((20 / 21 : ℝ) ^ 20)
          (optWater p 0 ((20 / 21 : ℝ) ^ 20) (t2BranchM γ β ((20 / 21 : ℝ) ^ 20)))
          (optFire p 0 ((20 / 21 : ℝ) ^ 20) (t2BranchM γ β ((20 / 21 : ℝ) ^ 20)))) :=
      mul_le_mul hm1_lo.le hdiff1 hres1.1.le hm1_pos.le
    dsimp only [res]; rw [hc_eq, hr_eq]; linarith [hmul1, hres1.2]
  have hres_pos : 0 < res ((23 / 24 : ℝ) ^ 20) := by
    set c2 := 1 / 20 - ((1 + v2l_lo) * (1 / 20) * (3 / 4) * ((23 / 24 : ℝ) ^ 5)⁻¹ - 1 / 20 -
      β * t2LogHi (1 + u2h_hi) * (1 / 10) * ((23 / 24 : ℝ) ^ 18)⁻¹ - γ * t2LogHi (1 + v2h_hi))
    have hdiff2 : 1 / 20 - flowDerivX p ((23 / 24 : ℝ) ^ 20)
        (optWater p 0 ((23 / 24 : ℝ) ^ 20) (t2BranchM γ β ((23 / 24 : ℝ) ^ 20)))
        (optFire p 0 ((23 / 24 : ℝ) ^ 20) (t2BranchM γ β ((23 / 24 : ℝ) ^ 20))) ≤ c2 :=
      sub_le_sub_left hfx2_lo (1 / 20)
    dsimp only [res]; rw [hc_eq, hr_eq]
    by_cases hle : 1 / 20 - flowDerivX p ((23 / 24 : ℝ) ^ 20)
        (optWater p 0 ((23 / 24 : ℝ) ^ 20) (t2BranchM γ β ((23 / 24 : ℝ) ^ 20)))
        (optFire p 0 ((23 / 24 : ℝ) ^ 20) (t2BranchM γ β ((23 / 24 : ℝ) ^ 20))) ≤ 0
    · have hnp := mul_nonpos_of_nonneg_of_nonpos hm2_pos.le hle
      linarith
    · have hmul2 : t2BranchM γ β ((23 / 24 : ℝ) ^ 20) *
          (1 / 20 - flowDerivX p ((23 / 24 : ℝ) ^ 20)
            (optWater p 0 ((23 / 24 : ℝ) ^ 20) (t2BranchM γ β ((23 / 24 : ℝ) ^ 20)))
            (optFire p 0 ((23 / 24 : ℝ) ^ 20) (t2BranchM γ β ((23 / 24 : ℝ) ^ 20)))) ≤
          (27 / 2 : ℝ) * c2 :=
        mul_le_mul hm2_hi.le hdiff2 (le_of_not_ge hle) (by norm_num)
      linarith [hmul2, hres2.2]
  have hm_cont := t2_cont_branchM hγ_lo hβ_lo hβγ
  have hfx_cont := (t2_cont_optControls (γ := γ) (β := β) hβ hγ continuousOn_id hm_cont
    (fun x hx ↦ (mem_Icc_table2_pos (β := β) hγ_lo hx).1)
    (fun x hx ↦ (t2BranchM_spec hγ_lo hβ_lo hβγ hx).1.1.le)).2
  have hres_cont : ContinuousOn res (Icc ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20)) :=
    continuousOn_const.sub (hm_cont.mul (continuousOn_const.sub hfx_cont))
  obtain ⟨x_s, hx_mem, hx_eq⟩ := intermediate_value_Ioo
    (by norm_num : (20 / 21 : ℝ) ^ 20 ≤ (23 / 24 : ℝ) ^ 20) hres_cont ⟨hres_neg, hres_pos⟩
  have hx_icc := Ioo_subset_Icc_self hx_mem
  obtain ⟨hx_pos, _, hxS⟩ := mem_Icc_table2_pos (β := β) hγ_lo hx_icc
  obtain ⟨hm_mem, hflow⟩ := t2BranchM_spec hγ_lo hβ_lo hβγ hx_icc
  have hadm := table2Params_strictAdmissible hβ hβγ
  have hu_pos := optWater_pos p 0 (hβ_eq ▸ hβ) hx_pos hm_mem.1
  have hv_pos : 0 < optFire p 0 x_s (t2BranchM γ β x_s) :=
    (optFire_pos_iff p 0 hm_mem.1 hx_pos (by rw [hk]; norm_num) (by rw [hρ]; norm_num)).mpr <|
      lt_of_not_ge <| by
        rw [le_switchingPoint_iff p (by rw [hρ]; norm_num) (by rw [hk]; norm_num)
          (hγ_eq ▸ hγ) (by rw [hα]; norm_num) hx_pos]
        exact not_le_of_gt hxS
  have hc_eq' : p.c = t2BranchM γ β x_s * (p.r - flowDerivX p x_s
      (optWater p 0 x_s (t2BranchM γ β x_s)) (optFire p 0 x_s (t2BranchM γ β x_s))) := by
    dsimp only [res] at hx_eq; linarith
  have hc_pos : 0 < p.c := by rw [hc_eq]; norm_num
  have hchar := steadyState_characterization_linear p hadm.admissible (by rw [hρ]; norm_num) hx_pos
    hu_pos.le hv_pos hm_mem.1 rfl rfl hflow hc_eq'
  have hdist : |x_s - 2 / 5| < 3 / 100 := abs_lt.mpr
    ⟨by linarith [hx_mem.1, show (37 / 100 : ℝ) < (20 / 21 : ℝ) ^ 20 by norm_num],
      by linarith [hx_mem.2, show (23 / 24 : ℝ) ^ 20 < (43 / 100 : ℝ) by norm_num]⟩
  exact ⟨x_s, hx_mem, _, _, _, hadm, hxS, hu_pos, hv_pos, hm_mem.1, rfl, rfl, hchar.1, hchar.2.1,
    hchar.2.2.1, hflow, hchar.2.2.2.1, hchar.2.2.2.2.1, hc_eq',
    sub_pos.mp (pos_of_mul_pos_right (hc_eq' ▸ hc_pos) hm_mem.1.le), hdist⟩

/-- **Exact continuous-time steady-state solutions for all 11 `(γ, β)` pairs in Section 5.4
Table 2 (L958--990).** Unlike `table2GridPairs_strictAdmissible_and_above_switchingPoint`, which
verifies only the regression surrogate `table2Surrogate`, this theorem solves the exact coupled
steady-state system (`flow = 0`, `waterEvolution = 0`, `fireEvolution = 0`, `flowDerivX < r`) at
each of the 11 printed Table 2 `(γ, β)` pairs, pins `(u_s, v_s)` to `(optWater, optFire)` and the
principal Lambert branch `W₀`, binds `m_s` via `c = m_s * (r - f_x)`, and locates
`x_s ∈ ((20/21)^20, (23/24)^20)` with `|x_s - 0.4| < 0.03` strictly above `switchingPoint`. -/
theorem table2GridPairs_exact_highSteadyStates :
    ∀ γ β, (γ, β) ∈ table2GridPairs →
      ∃ x_s ∈ Ioo ((20 / 21 : ℝ) ^ 20) ((23 / 24 : ℝ) ^ 20),
        ∃ u_s v_s m_s : ℝ, let p := table2Params γ β
          p.StrictAdmissible ∧ switchingPoint p < x_s ∧ 0 < u_s ∧ 0 < v_s ∧ 0 < m_s ∧
            u_s = optWater p 0 x_s m_s ∧ v_s = optFire p 0 x_s m_s ∧
            1 + v_s < fireBranchThreshold p x_s ∧
            u_s = waterFeedback p v_s x_s ∧ v_s = fireFeedback p u_s x_s ∧
            flow p x_s u_s v_s = 0 ∧ waterEvolution p v_s x_s = 0 ∧
            fireEvolution p u_s x_s = 0 ∧
            p.c = m_s * (p.r - flowDerivX p x_s u_s v_s) ∧
            flowDerivX p x_s u_s v_s < p.r ∧
            |x_s - 2 / 5| < 3 / 100 := by
  intro γ β hmem
  rw [table2GridPairs_def] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine table2_highSteadyState_of_brackets (by norm_num) (by norm_num) (by norm_num)
      (69 / 1000) (7 / 100) (87 / 500) (7 / 40) (77 / 1000) (39 / 500) (19 / 100) (191 / 1000)
      (1 / 20) (51 / 1000) (149 / 1000) (3 / 20) (29 / 500) (59 / 1000) (169 / 1000) (17 / 100)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [t2LogHi_apply, t2LogLo_apply]) <;> (repeat' constructor) <;> norm_num
  · refine table2_highSteadyState_of_brackets (by norm_num) (by norm_num) (by norm_num)
      (19 / 250) (77 / 1000) (43 / 250) (173 / 1000) (17 / 200) (43 / 500) (47 / 250) (189 / 1000)
      (11 / 200) (7 / 125) (147 / 1000) (37 / 250) (8 / 125) (13 / 200) (167 / 1000) (21 / 125)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [t2LogHi_apply, t2LogLo_apply]) <;> (repeat' constructor) <;> norm_num
  · refine table2_highSteadyState_of_brackets (by norm_num) (by norm_num) (by norm_num)
      (41 / 500) (83 / 1000) (17 / 100) (171 / 1000) (23 / 250) (93 / 1000) (93 / 500) (187 / 1000)
      (59 / 1000) (3 / 50) (29 / 200) (73 / 500) (69 / 1000) (7 / 100) (33 / 200) (83 / 500)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [t2LogHi_apply, t2LogLo_apply]) <;> (repeat' constructor) <;> norm_num
  · refine table2_highSteadyState_of_brackets (by norm_num) (by norm_num) (by norm_num)
      (89 / 1000) (9 / 100) (83 / 500) (167 / 1000) (99 / 1000) (1 / 10) (181 / 1000) (91 / 500)
      (8 / 125) (13 / 200) (71 / 500) (143 / 1000) (37 / 500) (3 / 40) (161 / 1000) (81 / 500)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [t2LogHi_apply, t2LogLo_apply]) <;> (repeat' constructor) <;> norm_num
  · refine table2_highSteadyState_of_brackets (by norm_num) (by norm_num) (by norm_num)
      (19 / 200) (12 / 125) (41 / 250) (33 / 200) (53 / 500) (107 / 1000) (179 / 1000) (9 / 50)
      (69 / 1000) (7 / 100) (7 / 50) (141 / 1000) (2 / 25) (81 / 1000) (159 / 1000) (4 / 25)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [t2LogHi_apply, t2LogLo_apply]) <;> (repeat' constructor) <;> norm_num
  · refine table2_highSteadyState_of_brackets (by norm_num) (by norm_num) (by norm_num)
      (101 / 1000) (51 / 500) (4 / 25) (161 / 1000) (113 / 1000) (57 / 500) (7 / 40) (22 / 125)
      (73 / 1000) (37 / 500) (137 / 1000) (69 / 500) (17 / 200) (43 / 500) (31 / 200) (39 / 250)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [t2LogHi_apply, t2LogLo_apply]) <;> (repeat' constructor) <;> norm_num
  · refine table2_highSteadyState_of_brackets (by norm_num) (by norm_num) (by norm_num)
      (27 / 250) (109 / 1000) (79 / 500) (159 / 1000) (119 / 1000) (3 / 25) (43 / 250) (173 / 1000)
      (39 / 500) (79 / 1000) (27 / 200) (17 / 125) (9 / 100) (91 / 1000) (153 / 1000) (77 / 500)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [t2LogHi_apply, t2LogLo_apply]) <;> (repeat' constructor) <;> norm_num
  · refine table2_highSteadyState_of_brackets (by norm_num) (by norm_num) (by norm_num)
      (57 / 500) (23 / 200) (77 / 500) (31 / 200) (63 / 500) (127 / 1000) (21 / 125) (169 / 1000)
      (41 / 500) (83 / 1000) (33 / 250) (133 / 1000) (12 / 125) (97 / 1000) (3 / 20) (151 / 1000)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [t2LogHi_apply, t2LogLo_apply]) <;> (repeat' constructor) <;> norm_num
  · refine table2_highSteadyState_of_brackets (by norm_num) (by norm_num) (by norm_num)
      (3 / 25) (121 / 1000) (3 / 20) (151 / 1000) (133 / 1000) (67 / 500) (163 / 1000) (41 / 250)
      (87 / 1000) (11 / 125) (16 / 125) (129 / 1000) (101 / 1000) (51 / 500) (73 / 500) (147 / 1000)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [t2LogHi_apply, t2LogLo_apply]) <;> (repeat' constructor) <;> norm_num
  · refine table2_highSteadyState_of_brackets (by norm_num) (by norm_num) (by norm_num)
      (63 / 500) (127 / 1000) (73 / 500) (147 / 1000) (139 / 1000) (7 / 50) (159 / 1000) (4 / 25)
      (91 / 1000) (23 / 250) (1 / 8) (63 / 500) (53 / 500) (107 / 1000) (71 / 500) (143 / 1000)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [t2LogHi_apply, t2LogLo_apply]) <;> (repeat' constructor) <;> norm_num
  · refine table2_highSteadyState_of_brackets (by norm_num) (by norm_num) (by norm_num)
      (33 / 250) (133 / 1000) (141 / 1000) (71 / 500) (73 / 500) (147 / 1000) (77 / 500) (31 / 200)
      (12 / 125) (97 / 1000) (121 / 1000) (61 / 500) (111 / 1000) (14 / 125) (69 / 500) (139 / 1000)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [t2LogHi_apply, t2LogLo_apply]) <;> (repeat' constructor) <;> norm_num

end Papers.arxiv_2501_08706

