module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12038.ScalingLimit

import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Inhomogeneous Càdlàg Poisson Processes and Telegraph Step-Sum Convergence

This file provides shared finite-tuple path combinatorics, uniform-continuity step-sum convergence
along càdlàg telegraph trajectories, almost-sure renewal-count stability under `canPoissonMeasure`,
and the inhomogeneous càdlàg Poisson process carrier `IsInhomCadlagPoissonProcess` with its
canonical time-change realization on `canPoissonMeasure 1`.

## Main declarations

* `Papers.«arxiv-2510.12038».extendFinTuple`: zero-extension of `Fin n → ℕ` to `ℕ → ℕ`, with
  `pathX`, `pathZ`, `maPos`, `maDir`, and light-cone bounds.
* `Papers.«arxiv-2510.12038».tendsto_stepSum_continuous_telegraph`: convergence of weighted step
  sums `∑_{j < m_i} δ_i V(x_{i, j})` to `∫_0^t V(y - z T_s) ds` for continuous `V : ℝ → ℝ`.
* `Papers.«arxiv-2510.12038».ae_eventually_canPoissonCount_tendsto`: almost-sure eventual constancy
  `canPoissonCount (g ε) ω = canPoissonCount c ω` for any `g ε → c` as `ε → 0⁺`.
* `Papers.«arxiv-2510.12038».inhomIntensity`,
  `Papers.«arxiv-2510.12038».IsInhomCadlagPoissonProcess`,
  `Papers.«arxiv-2510.12038».inhomCanCount`,
  `Papers.«arxiv-2510.12038».isInhomCadlagPoissonProcess_inhomCanCount`,
  `Papers.«arxiv-2510.12038».exists_inhom_cadlag_poisson_process`: inhomogeneous càdlàg Poisson
  process with intensity `μ : ℝ≥0 → ℝ`, path-law uniqueness, and canonical time-change realization.

## Source correspondence

Supports the scaling-limit corollaries in Sections 5.2.1 and 5.3.1 of `arXiv:2510.12038v2`:
* `Section5.tex` lines 152–162 (`\label{eqns: site_dependent_global_phase_scaling_limit}`) and
  lines 236–245 (`\label{eqns: time_dependent_scaling_limit}`).
-/

public section

open scoped NNReal ENNReal Nat Topology
open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability

namespace Papers.arxiv_2510_12038

/-! ### Finite-tuple path combinatorics and light-cone bounds -/

/-- Zero-extended sequence on `ℕ` associated with a finite tuple `k : Fin n → ℕ`. -/
def extendFinTuple {n : ℕ} (k : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : j < n then k ⟨j, h⟩ else 0

theorem extendFinTuple_def {n : ℕ} (k : Fin n → ℕ) (j : ℕ) :
    extendFinTuple k j = if h : j < n then k ⟨j, h⟩ else 0 := by rfl

@[simp]
theorem extendFinTuple_lt {n : ℕ} (k : Fin n → ℕ) {j : ℕ} (h : j < n) :
    extendFinTuple k j = k ⟨j, h⟩ := by
  simp [extendFinTuple_def, h]

@[simp]
theorem extendFinTuple_ge {n : ℕ} (k : Fin n → ℕ) {j : ℕ} (h : n ≤ j) :
    extendFinTuple k j = 0 := by
  rw [extendFinTuple_def]; exact dite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.not_lt.mpr h)

theorem extendFinTuple_cons_zero {n : ℕ} (k₀ : ℕ) (k : Fin n → ℕ) :
    extendFinTuple (Fin.cons k₀ k) 0 = k₀ := by
  simp [extendFinTuple]

@[simp]
theorem extendFinTuple_cons_succ {n : ℕ} (k₀ : ℕ) (k : Fin n → ℕ) (j : ℕ) :
    extendFinTuple (Fin.cons k₀ k) (j + 1) = extendFinTuple k j := by
  by_cases hj : j < n
  · have hj' : j + 1 < n + 1 := Nat.succ_lt_succ hj
    rw [extendFinTuple_lt _ hj', extendFinTuple_lt _ hj]
    exact Fin.cons_succ (α := fun _ ↦ ℕ) k₀ k ⟨j, hj⟩
  · have hj' : n + 1 ≤ j + 1 := Nat.succ_le_succ (Nat.not_lt.mp hj)
    rw [extendFinTuple_ge _ hj', extendFinTuple_ge _ (Nat.not_lt.mp hj)]

/-- Prepending `k₀` shifts `pathZ` along `extendFinTuple`. -/
theorem pathZ_extendFinTuple_cons {n : ℕ} (z : ℤˣ) (k₀ : ℕ) (k : Fin n → ℕ) (m : ℕ) :
    pathZ z (extendFinTuple (Fin.cons k₀ k)) (m + 1) =
      pathZ ((-1 : ℤˣ) ^ k₀ * z) (extendFinTuple k) m := by
  simp only [pathZ_def, Finset.sum_range_succ', extendFinTuple_cons_zero,
    extendFinTuple_cons_succ, add_comm _ k₀, pow_add]
  ac_rfl

/-- Prepending `k₀` shifts `pathX` along `extendFinTuple`. -/
theorem pathX_extendFinTuple_cons {n : ℕ} (x : ℤ) (z : ℤˣ) (k₀ : ℕ) (k : Fin n → ℕ) (m : ℕ) :
    pathX x z (extendFinTuple (Fin.cons k₀ k)) (m + 1) =
      pathX (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z) (extendFinTuple k) m := by
  simp only [pathX_def, Finset.sum_range_succ', pathZ_zero, pathZ_extendFinTuple_cons]
  omega

/-- At step `n`, `pathZ` along `extendFinTuple k` equals `pathZFin z k`. -/
theorem pathZ_extendFinTuple_eq_pathZFin {n : ℕ} (z : ℤˣ) (k : Fin n → ℕ) :
    pathZ z (extendFinTuple k) n = pathZFin z k := by
  rw [pathZ_def, pathZFin_def, ← Fin.sum_univ_eq_sum_range]
  simp

/-- At step `n`, `pathX` along `extendFinTuple k` equals `pathXFin x z k`. -/
theorem pathX_extendFinTuple_eq_pathXFin {n : ℕ} (x : ℤ) (z : ℤˣ) (k : Fin n → ℕ) :
    pathX x z (extendFinTuple k) n = pathXFin x z k := by
  induction n generalizing x z with
  | zero => simp
  | succ n ih =>
    have hcons : k = Fin.cons (k 0) (Fin.tail k) := (Fin.cons_self_tail k).symm
    rw [hcons, pathX_extendFinTuple_cons, pathXFin_cons, ih]

/-- For `m ≤ n`, `maDir N z m ω` depends only on `(N 0 ω, ..., N (n - 1) ω)` via `pathZ`. -/
theorem maDir_eq_pathZ_extendFinTuple {Ω : Type*} (N : ℕ → Ω → ℕ) (z : ℤˣ)
    {n m : ℕ} (hm : m ≤ n) (ω : Ω) :
    maDir N z m ω = pathZ z (extendFinTuple (fun j : Fin n ↦ N j.1 ω)) m := by
  rw [maDir_eq_neg_one_pow_sum, pathZ_def]
  refine congrArg (fun s : ℕ ↦ (-1 : ℤˣ) ^ s * z) (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hm
  simp [hin]

/-- For `m ≤ n`, `maPos N x z m ω` depends only on `(N 0 ω, ..., N (n - 1) ω)` via `pathX`. -/
theorem maPos_eq_pathX_extendFinTuple {Ω : Type*} (N : ℕ → Ω → ℕ) (x : ℤ) (z : ℤˣ)
    {n m : ℕ} (hm : m ≤ n) (ω : Ω) :
    maPos N x z m ω = pathX x z (extendFinTuple (fun j : Fin n ↦ N j.1 ω)) m := by
  simp only [maPos_def, pathX_def]
  refine congrArg (x - ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  exact congrArg Units.val
    (maDir_eq_pathZ_extendFinTuple N z (le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hm)) ω)

/-- Speed-one light-cone bound `|pathX x z f m - x| ≤ m`. -/
theorem abs_pathX_sub_le (x : ℤ) (z : ℤˣ) (f : ℕ → ℕ) (m : ℕ) :
    |pathX x z f m - x| ≤ (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pathX_succ, show pathX x z f m - (pathZ z f m : ℤ) - x =
      (pathX x z f m - x) - (pathZ z f m : ℤ) by omega]
    have hz : |(pathZ z f m : ℤ)| = 1 := by
      rcases unitsInt_cases (pathZ z f m) with h | h <;> simp [h]
    have htri := abs_sub (pathX x z f m - x) (pathZ z f m : ℤ)
    omega

/-! ### Step-sum convergence along càdlàg telegraph trajectories -/

/-- Uniform-continuity convergence of step sums `∑_{j < m_i} δ_i V(x_{i, j})` to
`∫_0^t V(y - z T_s) ds` for any continuous `V : ℝ → ℝ` and càdlàg counting path `n_path`. -/
theorem tendsto_stepSum_continuous_telegraph {ι : Type*} {V : ℝ → ℝ} (hV : Continuous V)
    (y : ℝ) (z : ℤˣ) (t : ℝ≥0) {n_path : ℝ≥0 → ℕ}
    (hcad : IsCadlag (fun s : ℝ≥0 ↦ (n_path s : ℝ)))
    {δ_seq : ι → ℝ} {m_seq : ι → ℕ} {x_seq : ι → ℕ → ℝ} {l : Filter ι}
    (hδ_pos : ∀ᶠ i in l, 0 < δ_seq i)
    (hδ_zero : Tendsto δ_seq l (𝓝 0))
    (hm_le : ∀ᶠ i in l, (m_seq i : ℝ) * δ_seq i ≤ (t : ℝ) + 1)
    (hm_lim : Tendsto (fun i ↦ (m_seq i : ℝ) * δ_seq i) l (𝓝 (t : ℝ)))
    (hx_close : ∃ C ≥ 0, ∀ᶠ i in l, ∀ j < m_seq i,
      |x_seq i j - (y - ((z : ℤ) : ℝ) *
        ∫ u in (0 : ℝ)..((j : ℝ) * δ_seq i), (-1 : ℝ) ^ (n_path u.toNNReal))| ≤ C * δ_seq i) :
    Tendsto (fun i ↦ ∑ j ∈ Finset.range (m_seq i), δ_seq i * V (x_seq i j)) l
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ),
        V (y - ((z : ℤ) : ℝ) *
          ∫ u in (0 : ℝ)..(s.toNNReal : ℝ), (-1 : ℝ) ^ (n_path u.toNNReal)))) := by
  obtain ⟨C, hC0, hx_ev⟩ := hx_close
  let g : ℝ → ℝ := fun s ↦
    y - ((z : ℤ) : ℝ) * ∫ u in (0 : ℝ)..(s.toNNReal : ℝ), (-1 : ℝ) ^ (n_path u.toNNReal)
  have hg_cont : Continuous g := by
    have htele : Continuous (fun r : ℝ≥0 ↦
        telegraphProcess (fun u (_ : Unit) ↦ n_path u) r ()) := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun s₁ s₂ ↦ ?_).continuous
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, NNReal.dist_eq, telegraphProcess_def]
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_neg_one_pow hcad 0 (s₂ : ℝ))
          (intervalIntegrable_neg_one_pow hcad (s₂ : ℝ) (s₁ : ℝ)),
        add_sub_cancel_left, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        fun _ _ ↦ by simp).trans ?_
      rw [one_mul, abs_sub_comm]
    have htele' : Continuous (fun s : ℝ ↦
        ∫ u in (0 : ℝ)..(s.toNNReal : ℝ), (-1 : ℝ) ^ (n_path u.toNNReal)) := by
      simpa only [Function.comp_def, telegraphProcess_def] using htele.comp continuous_real_toNNReal
    exact continuous_const.sub (continuous_const.mul htele')
  have hz_abs : |((z : ℤ) : ℝ)| = 1 := by rcases unitsInt_cases z with rfl | rfl <;> norm_num
  have hg_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |g b - g a| ≤ b - a := fun a b ha hab ↦ by
    dsimp only [g]
    rw [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ (ha.trans hab),
      show y - ((z : ℤ) : ℝ) * (∫ u in (0 : ℝ)..b, (-1 : ℝ) ^ (n_path u.toNNReal)) -
        (y - ((z : ℤ) : ℝ) * (∫ u in (0 : ℝ)..a, (-1 : ℝ) ^ (n_path u.toNNReal))) =
        -((z : ℤ) : ℝ) *
          ((∫ u in (0 : ℝ)..b, (-1 : ℝ) ^ (n_path u.toNNReal)) -
            ∫ u in (0 : ℝ)..a, (-1 : ℝ) ^ (n_path u.toNNReal)) by ring,
      abs_mul, abs_neg, hz_abs, one_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_neg_one_pow hcad 0 a) (intervalIntegrable_neg_one_pow hcad a b),
      add_sub_cancel_left, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun _ _ ↦ by simp).trans ?_
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
  let R : ℝ := (t : ℝ) + C + 2
  let K : Set ℝ := Set.Icc (y - R) (y + R)
  have hK_comp : IsCompact K := isCompact_Icc
  have hV_uc : UniformContinuousOn V K := hK_comp.uniformContinuousOn_of_continuous hV.continuousOn
  obtain ⟨M_V, hM_V⟩ := hK_comp.bddAbove_image hV.norm.continuousOn
  have hM_pos : 0 < max M_V 1 := lt_max_of_lt_right zero_lt_one
  have hg_mem_K : ∀ s ∈ Set.Icc (0 : ℝ) ((t : ℝ) + 1), g s ∈ K := fun s hs ↦ by
    have hgle : |g s - y| ≤ (t : ℝ) + 1 := by
      have h0 : g 0 = y := by simp [g]
      rw [← h0]; exact (hg_lip 0 s le_rfl hs.1).trans (by linarith [hs.2])
    rw [abs_sub_le_iff] at hgle
    exact ⟨by dsimp only [R]; linarith, by dsimp only [R]; linarith⟩
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  rw [Metric.uniformContinuousOn_iff] at hV_uc
  obtain ⟨γ, hγ_pos, hγ_uc⟩ := hV_uc (η / (2 * ((t : ℝ) + 2))) (div_pos hη (by positivity))
  have hδ_small : ∀ᶠ i in l, δ_seq i < min 1 (γ / (C + 2)) := by
    have hpos_min : 0 < min (1 : ℝ) (γ / (C + 2)) :=
      lt_min zero_lt_one (div_pos hγ_pos (by positivity))
    filter_upwards [hδ_zero.eventually (gt_mem_nhds hpos_min)] with i hi using hi
  have htail_small : ∀ᶠ i in l, |(m_seq i : ℝ) * δ_seq i - (t : ℝ)| < η / (2 * max M_V 1) := by
    filter_upwards [Metric.tendsto_nhds.mp hm_lim (η / (2 * max M_V 1))
      (div_pos hη (by positivity))] with i hi
    rwa [Real.dist_eq] at hi
  filter_upwards [hδ_pos, hm_le, hx_ev, hδ_small, htail_small] with
    i hδi hmi hxi hδ_lt htail_lt
  have hδ_le1 : δ_seq i ≤ 1 := (hδ_lt.trans_le (min_le_left _ _)).le
  have hδ_lt_γ : (C + 1) * δ_seq i < γ := by
    have h1 : δ_seq i < γ / (C + 2) := hδ_lt.trans_le (min_le_right _ _)
    have h2 : (C + 2) * δ_seq i < γ := by rwa [lt_div_iff₀ (by positivity), mul_comm] at h1
    linarith
  have hsum_int : ∀ k ≤ m_seq i,
      |∑ j ∈ Finset.range k, δ_seq i * V (x_seq i j) -
        ∫ s in (0 : ℝ)..((k : ℝ) * δ_seq i), V (g s)| ≤
      ((k : ℝ) * δ_seq i) * (η / (2 * ((t : ℝ) + 2))) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < m_seq i := Nat.lt_of_succ_le hk
      have ih_k := ih (le_of_lt hk_lt)
      have hint1 : IntervalIntegrable (fun s ↦ V (g s)) volume 0 ((k : ℝ) * δ_seq i) :=
        (hV.comp hg_cont).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun s ↦ V (g s)) volume ((k : ℝ) * δ_seq i)
          (((k + 1 : ℕ) : ℝ) * δ_seq i) :=
        (hV.comp hg_cont).intervalIntegrable _ _
      have hadj_Vg := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      rw [Finset.sum_range_succ, ← hadj_Vg]
      have hlen : ((k + 1 : ℕ) : ℝ) * δ_seq i - (k : ℝ) * δ_seq i = δ_seq i := by push_cast; ring
      have hconst : δ_seq i * V (x_seq i k) =
          ∫ _ in ((k : ℝ) * δ_seq i)..(((k + 1 : ℕ) : ℝ) * δ_seq i), V (x_seq i k) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      have hstep : |δ_seq i * V (x_seq i k) -
          ∫ s in ((k : ℝ) * δ_seq i)..(((k + 1 : ℕ) : ℝ) * δ_seq i), V (g s)| ≤
          δ_seq i * (η / (2 * ((t : ℝ) + 2))) := by
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint2,
          ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := η / (2 * ((t : ℝ) + 2))) fun s hs ↦ ?_).trans ?_
        · rw [Set.uIoc_of_le (by push_cast; linarith)] at hs
          have hs0 : 0 ≤ (k : ℝ) * δ_seq i := by positivity
          have hs_top : ((k + 1 : ℕ) : ℝ) * δ_seq i ≤ (t : ℝ) + 1 := by
            have hle_m : ((k + 1 : ℕ) : ℝ) ≤ (m_seq i : ℝ) := by exact_mod_cast hk
            exact (mul_le_mul_of_nonneg_right hle_m hδi.le).trans hmi
          have hgs_K : g s ∈ K := hg_mem_K s ⟨hs0.trans hs.1.le, hs.2.trans hs_top⟩
          have hg_k : g ((k : ℝ) * δ_seq i) =
              y - ((z : ℤ) : ℝ) * ∫ u in (0 : ℝ)..((k : ℝ) * δ_seq i),
                (-1 : ℝ) ^ (n_path u.toNNReal) := by
            dsimp only [g]; rw [Real.coe_toNNReal _ hs0]
          have hdist_xg : |x_seq i k - g s| ≤ (C + 1) * δ_seq i := by
            have h1 : |x_seq i k - g ((k : ℝ) * δ_seq i)| ≤ C * δ_seq i := by
              rw [hg_k]; exact hxi k hk_lt
            have h2 : |g s - g ((k : ℝ) * δ_seq i)| ≤ δ_seq i :=
              (hg_lip _ _ hs0 hs.1.le).trans (by push_cast at hs; linarith [hs.2])
            calc |x_seq i k - g s|
                ≤ |x_seq i k - g ((k : ℝ) * δ_seq i)| + |g ((k : ℝ) * δ_seq i) - g s| :=
                  abs_sub_le _ _ _
              _ ≤ C * δ_seq i + δ_seq i := by rw [abs_sub_comm (g _) (g s)]; linarith
              _ = (C + 1) * δ_seq i := by ring
          have hx_K : x_seq i k ∈ K := by
            have hgk_le : |g ((k : ℝ) * δ_seq i) - y| ≤ (t : ℝ) + 1 := by
              have h0 : g 0 = y := by simp [g]
              rw [← h0]; exact (hg_lip 0 _ le_rfl hs0).trans (by push_cast at hs_top; linarith)
            have h1 : |x_seq i k - g ((k : ℝ) * δ_seq i)| ≤ C * 1 := by
              rw [hg_k]; exact (hxi k hk_lt).trans (mul_le_mul_of_nonneg_left hδ_le1 hC0)
            have hx_y : |x_seq i k - y| ≤ (t : ℝ) + C + 1 :=
              (abs_sub_le _ _ _).trans (by linarith)
            rw [abs_sub_le_iff] at hx_y
            exact ⟨by dsimp only [R]; linarith, by dsimp only [R]; linarith⟩
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact le_of_lt (hγ_uc (x_seq i k) hx_K (g s) hgs_K
            (by rw [Real.dist_eq]; exact hdist_xg.trans_lt hδ_lt_γ))
        · rw [hlen, abs_of_pos hδi, mul_comm]
      calc |(∑ j ∈ Finset.range k, δ_seq i * V (x_seq i j) + δ_seq i * V (x_seq i k)) -
              ((∫ s in (0 : ℝ)..((k : ℝ) * δ_seq i), V (g s)) +
                ∫ s in ((k : ℝ) * δ_seq i)..(((k + 1 : ℕ) : ℝ) * δ_seq i), V (g s))|
          ≤ |∑ j ∈ Finset.range k, δ_seq i * V (x_seq i j) -
              ∫ s in (0 : ℝ)..((k : ℝ) * δ_seq i), V (g s)| +
            |δ_seq i * V (x_seq i k) -
              ∫ s in ((k : ℝ) * δ_seq i)..(((k + 1 : ℕ) : ℝ) * δ_seq i), V (g s)| := by
            simpa only [add_sub_add_comm] using abs_add_le
              (∑ j ∈ Finset.range k, δ_seq i * V (x_seq i j) -
                ∫ s in (0 : ℝ)..((k : ℝ) * δ_seq i), V (g s))
              (δ_seq i * V (x_seq i k) -
                ∫ s in ((k : ℝ) * δ_seq i)..(((k + 1 : ℕ) : ℝ) * δ_seq i), V (g s))
        _ ≤ ((k : ℝ) * δ_seq i) * (η / (2 * ((t : ℝ) + 2))) +
              δ_seq i * (η / (2 * ((t : ℝ) + 2))) := add_le_add ih_k hstep
        _ = (((k + 1 : ℕ) : ℝ) * δ_seq i) * (η / (2 * ((t : ℝ) + 2))) := by push_cast; ring
  have hmain := hsum_int (m_seq i) le_rfl
  have hmain_lt : |∑ j ∈ Finset.range (m_seq i), δ_seq i * V (x_seq i j) -
      ∫ s in (0 : ℝ)..((m_seq i : ℝ) * δ_seq i), V (g s)| < η / 2 := by
    refine hmain.trans_lt ?_
    have h1 : (m_seq i : ℝ) * δ_seq i < (t : ℝ) + 2 := by linarith
    calc ((m_seq i : ℝ) * δ_seq i) * (η / (2 * ((t : ℝ) + 2)))
        < ((t : ℝ) + 2) * (η / (2 * ((t : ℝ) + 2))) :=
          mul_lt_mul_of_pos_right h1 (div_pos hη (by positivity))
      _ = η / 2 := by field_simp [show ((t : ℝ) + 2) ≠ 0 by positivity]
  have htail_bound : |(∫ s in (0 : ℝ)..((m_seq i : ℝ) * δ_seq i), V (g s)) -
      ∫ s in (0 : ℝ)..(t : ℝ), V (g s)| < η / 2 := by
    have hint1 : IntervalIntegrable (fun s ↦ V (g s)) volume 0 (t : ℝ) :=
      (hV.comp hg_cont).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun s ↦ V (g s)) volume (t : ℝ) ((m_seq i : ℝ) * δ_seq i) :=
      (hV.comp hg_cont).intervalIntegrable _ _
    have hadj_tail := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hsub_eq : (∫ s in (0 : ℝ)..((m_seq i : ℝ) * δ_seq i), V (g s)) -
        ∫ s in (0 : ℝ)..(t : ℝ), V (g s) =
        ∫ s in (t : ℝ)..((m_seq i : ℝ) * δ_seq i), V (g s) := by linarith
    rw [hsub_eq, ← Real.norm_eq_abs]
    have hbnd : ∀ s ∈ Set.uIoc (t : ℝ) ((m_seq i : ℝ) * δ_seq i), ‖V (g s)‖ ≤ max M_V 1 := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) ((t : ℝ) + 1) := by
        rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨t.coe_nonneg.trans h1.le, h2.trans hmi⟩
        · exact ⟨(by positivity : (0 : ℝ) ≤ (m_seq i : ℝ) * δ_seq i).trans h1.le,
            h2.trans (by linarith)⟩
      exact (hM_V ⟨g s, hg_mem_K s hs_Icc, rfl⟩).trans (le_max_left _ _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbnd).trans_lt ?_
    calc max M_V 1 * |(m_seq i : ℝ) * δ_seq i - (t : ℝ)|
        < max M_V 1 * (η / (2 * max M_V 1)) := mul_lt_mul_of_pos_left htail_lt hM_pos
      _ = η / 2 := by field_simp [hM_pos.ne']
  rw [Real.dist_eq]
  change |(∑ j ∈ Finset.range (m_seq i), δ_seq i * V (x_seq i j)) -
    ∫ s in (0 : ℝ)..(t : ℝ), V (g s)| < η
  have htri_all := abs_sub_le
    (∑ j ∈ Finset.range (m_seq i), δ_seq i * V (x_seq i j))
    (∫ s in (0 : ℝ)..((m_seq i : ℝ) * δ_seq i), V (g s))
    (∫ s in (0 : ℝ)..(t : ℝ), V (g s))
  linarith

/-! ### Almost-sure renewal stability under `canPoissonMeasure` -/

/-- For any `0 < lam`, `c : ℝ≥0`, and `g : ℝ → ℝ≥0` converging to `c` as `ε → 0⁺`,
`canPoissonCount (g ε) ω = canPoissonCount c ω` holds eventually as `ε → 0⁺` for
`canPoissonMeasure lam`-almost every `ω`. -/
theorem ae_eventually_canPoissonCount_tendsto {lam : ℝ≥0} (hlam : 0 < lam) {c : ℝ≥0}
    {g : ℝ → ℝ≥0} (hg : Tendsto g (𝓝[>] 0) (𝓝 c)) :
    ∀ᵐ ω ∂canPoissonMeasure lam, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      canPoissonCount (g ε) ω = canPoissonCount c ω := by
  have hno_hit : ∀ n : ℕ, n ≠ 0 →
      canPoissonMeasure lam {ω | arrival canInterarrival n ω = c} = 0 := fun n hn ↦ by
    have hlaw := hasLaw_arrival_gammaMeasure (iIndepFun_canInterarrival hlam)
      (hasLaw_canInterarrival hlam) hn
    have heq_set : {ω | arrival canInterarrival n ω = c} =
        (fun ω ↦ (arrival canInterarrival n ω : ℝ)) ⁻¹' {(c : ℝ)} := by
      ext ω; simp [← NNReal.coe_inj]
    rw [heq_set,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton _),
      hlaw.map_eq, gammaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
      Real.volume_singleton, zero_smul, lintegral_zero_measure]
  have hae_ne : ∀ᵐ ω ∂canPoissonMeasure lam, ∀ m : ℕ,
      arrival canInterarrival (m + 1) ω ≠ c :=
    ae_all_iff.mpr fun m ↦ ae_iff.mpr (by simpa using hno_hit (m + 1) (Nat.succ_ne_zero m))
  filter_upwards [ae_tendsto_arrival_canInterarrival hlam, hae_ne] with ω hω hne
  let k : ℕ := canPoissonCount c ω
  have hk_iff : arrival canInterarrival k ω ≤ c ∧ c < arrival canInterarrival (k + 1) ω := by
    have hc : renewalCountNat canInterarrival c ω = k := by rw [← canPoissonCount_def]
    exact (renewalCountNat_eq_iff hω).mp hc
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c) with rfl | hc_pos
  · filter_upwards [hg.eventually (gt_mem_nhds hk_iff.2)] with ε hε_lt
    change canPoissonCount (g ε) ω = k
    rw [canPoissonCount_def]
    exact (renewalCountNat_eq_iff hω).mpr ⟨hk_iff.1.trans (zero_le : (0 : ℝ≥0) ≤ g ε), hε_lt⟩
  · have hk_lt : arrival canInterarrival k ω < c := by
      rcases k with _ | m
      · simpa using hc_pos
      · exact lt_of_le_of_ne hk_iff.1 (hne m)
    filter_upwards [hg.eventually (Ioo_mem_nhds hk_lt hk_iff.2)] with ε ⟨h1, h2⟩
    change canPoissonCount (g ε) ω = k
    rw [canPoissonCount_def]
    exact (renewalCountNat_eq_iff hω).mpr ⟨h1.le, h2⟩

/-! ### Inhomogeneous càdlàg Poisson counting processes -/

/-- Integrated intensity `(∫_s^t μ(u) du).toNNReal` of a rate function `μ : ℝ≥0 → ℝ`. -/
noncomputable def inhomIntensity (μ : ℝ≥0 → ℝ) (s t : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (∫ u in (s : ℝ)..(t : ℝ), μ u.toNNReal)

theorem inhomIntensity_def (μ : ℝ≥0 → ℝ) (s t : ℝ≥0) :
    inhomIntensity μ s t = Real.toNNReal (∫ u in (s : ℝ)..(t : ℝ), μ u.toNNReal) := by rfl

@[simp]
theorem inhomIntensity_self (μ : ℝ≥0 → ℝ) (s : ℝ≥0) : inhomIntensity μ s s = 0 := by
  simp [inhomIntensity]

/-- For continuous non-negative `μ : ℝ≥0 → ℝ`, `inhomIntensity μ` is additive across `s ≤ t`. -/
theorem inhomIntensity_zero_sub {μ : ℝ≥0 → ℝ} (hμ_cont : Continuous μ)
    (hμ_nn : ∀ u, 0 ≤ μ u) {s t : ℝ≥0} (hst : s ≤ t) :
    inhomIntensity μ 0 t - inhomIntensity μ 0 s = inhomIntensity μ s t := by
  have hg_cont : Continuous (fun u : ℝ ↦ μ u.toNNReal) := hμ_cont.comp continuous_real_toNNReal
  have h0s : 0 ≤ ∫ u in (0 : ℝ)..(s : ℝ), μ u.toNNReal :=
    intervalIntegral.integral_nonneg s.coe_nonneg fun u _ ↦ hμ_nn u.toNNReal
  have hst_nn : 0 ≤ ∫ u in (s : ℝ)..(t : ℝ), μ u.toNNReal :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hst) fun u _ ↦ hμ_nn u.toNNReal
  have h0t : 0 ≤ ∫ u in (0 : ℝ)..(t : ℝ), μ u.toNNReal :=
    intervalIntegral.integral_nonneg t.coe_nonneg fun u _ ↦ hμ_nn u.toNNReal
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 (s : ℝ))
    (hg_cont.intervalIntegrable (μ := volume) (s : ℝ) (t : ℝ))
  have hle : inhomIntensity μ 0 s ≤ inhomIntensity μ 0 t := by
    rw [← NNReal.coe_le_coe, inhomIntensity_def, inhomIntensity_def, NNReal.coe_zero,
      Real.coe_toNNReal _ h0s, Real.coe_toNNReal _ h0t, ← hadj]
    linarith
  exact NNReal.coe_injective <| by
    rw [NNReal.coe_sub hle, inhomIntensity_def, inhomIntensity_def, inhomIntensity_def,
      NNReal.coe_zero, Real.coe_toNNReal _ h0t, Real.coe_toNNReal _ h0s,
      Real.coe_toNNReal _ hst_nn, ← hadj]
    ring

/-- Predicate for a càdlàg inhomogeneous Poisson counting process `N : ℝ≥0 → Ω → ℕ` with intensity
function `μ : ℝ≥0 → ℝ` on `(Ω, P)`. -/
structure IsInhomCadlagPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (μ : ℝ≥0 → ℝ) : Prop where
  /-- Coordinate measurability at each time `t ≥ 0`. -/
  measurable_eval : ∀ t, Measurable (N t)
  /-- Independent increments with respect to `P`. -/
  hasIndepIncrements : HasIndepIncrements N P
  /-- Poisson increment laws with mean `inhomIntensity μ s t` for `s ≤ t`. -/
  hasLaw_sub : ∀ {s t : ℝ≥0}, s ≤ t →
    HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (inhomIntensity μ s t)) P
  /-- Initial value zero on every sample path. -/
  zero_at_zero : ∀ ω, N 0 ω = 0
  /-- Monotonicity of every sample path. -/
  monotone : ∀ ω, Monotone (fun t ↦ N t ω)
  /-- Right-continuity with left limits of every real-cast sample path. -/
  isCadlag : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))

/-- Any probability space carrying an `IsInhomCadlagPoissonProcess` has total mass `1`. -/
theorem IsInhomCadlagPoissonProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {μ : ℝ≥0 → ℝ}
    (h : IsInhomCadlagPoissonProcess P N μ) : IsProbabilityMeasure P :=
  h.hasIndepIncrements.isProbabilityMeasure

/-- Any two inhomogeneous càdlàg Poisson processes with the same rate `μ` have identical full path
laws on `ℝ≥0 → ℕ`. -/
theorem IsInhomCadlagPoissonProcess.identDistrib_path {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {N₁ : ℝ≥0 → Ω₁ → ℕ} {N₂ : ℝ≥0 → Ω₂ → ℕ} {μ : ℝ≥0 → ℝ}
    (h₁ : IsInhomCadlagPoissonProcess P₁ N₁ μ) (h₂ : IsInhomCadlagPoissonProcess P₂ N₂ μ) :
    IdentDistrib (fun ω t ↦ N₁ t ω) (fun ω t ↦ N₂ t ω) P₁ P₂ := by
  let _ : OrderBot ℝ≥0 := { bot := 0, bot_le := fun _ ↦ zero_le }
  let Z₁ : ℝ≥0 → Ω₁ → ℤ := fun t ω ↦ (N₁ t ω : ℤ)
  let Z₂ : ℝ≥0 → Ω₂ → ℤ := fun t ω ↦ (N₂ t ω : ℤ)
  have hmZ₁ : ∀ t, Measurable (Z₁ t) :=
    fun t ↦ (Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp (h₁.measurable_eval t)
  have hmZ₂ : ∀ t, Measurable (Z₂ t) :=
    fun t ↦ (Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp (h₂.measurable_eval t)
  have hZ : IdentDistrib (fun ω t ↦ Z₁ t ω) (fun ω t ↦ Z₂ t ω) P₁ P₂ := by
    refine (h₁.hasIndepIncrements.natCast (Eventually.of_forall h₁.monotone)).identDistrib
      (h₂.hasIndepIncrements.natCast (Eventually.of_forall h₂.monotone)) hmZ₁ hmZ₂
      (Eventually.of_forall fun ω ↦ by change (N₁ 0 ω : ℤ) = 0; simp [h₁.zero_at_zero ω])
      (Eventually.of_forall fun ω ↦ by change (N₂ 0 ω : ℤ) = 0; simp [h₂.zero_at_zero ω])
      fun s t hst ↦ ?_
    have hid := ((h₁.hasLaw_sub hst).identDistrib (h₂.hasLaw_sub hst)).comp
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ)))
    have heq₁ : (fun ω ↦ ((N₁ t ω - N₁ s ω : ℕ) : ℤ)) = fun ω ↦ Z₁ t ω - Z₁ s ω :=
      funext fun ω ↦ Int.ofNat_sub (h₁.monotone ω hst)
    have heq₂ : (fun ω ↦ ((N₂ t ω - N₂ s ω : ℕ) : ℤ)) = fun ω ↦ Z₂ t ω - Z₂ s ω :=
      funext fun ω ↦ Int.ofNat_sub (h₂.monotone ω hst)
    simpa only [Function.comp_def, heq₁, heq₂] using hid
  have htoNat : Measurable (fun (z : ℝ≥0 → ℤ) (t : ℝ≥0) ↦ (z t).toNat) :=
    measurable_pi_iff.mpr fun t ↦
      (Measurable.of_discrete (f := Int.toNat)).comp (measurable_pi_apply t)
  convert hZ.comp htoNat using 1 <;> ext ω t <;> simp [Z₁, Z₂]

/-- For constant rate `μ ≡ lam`, `IsInhomCadlagPoissonProcess` coincides with
`IsCadlagPoissonProcess`. -/
theorem isInhomCadlagPoissonProcess_const_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} (lam : ℝ≥0) :
    IsInhomCadlagPoissonProcess P N (fun _ ↦ (lam : ℝ)) ↔ IsCadlagPoissonProcess P N lam := by
  have hint_eq : ∀ {s t : ℝ≥0}, s ≤ t →
      inhomIntensity (fun _ ↦ (lam : ℝ)) s t = lam * (t - s) := fun {s t} hst ↦
    NNReal.coe_injective <| by
      rw [inhomIntensity_def, intervalIntegral.integral_const, smul_eq_mul,
        Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
          lam.coe_nonneg),
        NNReal.coe_mul, NNReal.coe_sub hst, mul_comm]
  constructor
  · intro h
    exact ⟨h.measurable_eval, h.hasIndepIncrements,
      fun hst ↦ by simpa only [hint_eq hst] using h.hasLaw_sub hst,
      h.zero_at_zero, h.monotone, h.isCadlag⟩
  · intro h
    exact ⟨h.measurable_eval, h.hasIndepIncrements,
      fun hst ↦ by simpa only [hint_eq hst] using h.hasLaw_sub hst,
      h.zero_at_zero, h.monotone, h.isCadlag⟩

/-- Canonical time-changed counting process `canPoissonCount (inhomIntensity μ 0 t) ω` on
`canPoissonMeasure 1`. -/
noncomputable def inhomCanCount (μ : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : ℕ → ℝ≥0) : ℕ :=
  canPoissonCount (inhomIntensity μ 0 t) ω

theorem inhomCanCount_def (μ : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : ℕ → ℝ≥0) :
    inhomCanCount μ t ω = canPoissonCount (inhomIntensity μ 0 t) ω := by rfl

private lemma isCadlag_nat_of_monotone_of_rightContinuous {p : ℝ≥0 → ℕ} (hp_mono : Monotone p)
    (hp_rc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[≥] t, p s = p t) :
    IsCadlag (fun t : ℝ≥0 ↦ (p t : ℝ)) where
  isRightContinuous t := tendsto_const_nhds.congr' <| by
    filter_upwards [nhdsWithin_mono t Ioi_subset_Ici_self (hp_rc t)] with s hs
    exact congr_arg Nat.cast hs.symm
  tendsto_nhdsLT t := by
    classical
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · exact ⟨0, by rw [show Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]; exact tendsto_bot⟩
    · let S : Finset ℕ := (Finset.Iic (p t)).filter fun k ↦ ∃ s < t, p s = k
      have h0S : p 0 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hp_mono (zero_le : (0 : ℝ≥0) ≤ t)), 0, ht, rfl⟩
      obtain ⟨_, s₀, hs₀_lt, hs₀_eq⟩ := Finset.mem_filter.mp (S.max'_mem ⟨p 0, h0S⟩)
      refine ⟨(S.max' ⟨p 0, h0S⟩ : ℝ), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s hs
      exact congr_arg Nat.cast (le_antisymm (hs₀_eq ▸ hp_mono hs.1.le)
        (S.le_max' (p s) (Finset.mem_filter.mpr
          ⟨Finset.mem_Iic.mpr (hp_mono hs.2.le), s, hs.2, rfl⟩)))

/-- For any continuous non-negative rate `μ : ℝ≥0 → ℝ`, `inhomCanCount μ` on `canPoissonMeasure 1`
is an inhomogeneous càdlàg Poisson counting process of intensity `μ`. -/
theorem isInhomCadlagPoissonProcess_inhomCanCount {μ : ℝ≥0 → ℝ}
    (hμ_cont : Continuous μ) (hμ_nn : ∀ s, 0 ≤ μ s) :
    IsInhomCadlagPoissonProcess (canPoissonMeasure 1) (inhomCanCount μ) μ := by
  have hcan1 := isCadlagPoissonProcess_canPoissonCount (zero_lt_one : (0 : ℝ≥0) < 1)
  let Λ : ℝ≥0 → ℝ≥0 := inhomIntensity μ 0
  have hg_cont : Continuous (fun u : ℝ ↦ μ u.toNNReal) := hμ_cont.comp continuous_real_toNNReal
  have hΛ_mono : Monotone Λ := fun s t hst ↦ by
    have h0s : 0 ≤ ∫ u in (0 : ℝ)..(s : ℝ), μ u.toNNReal :=
      intervalIntegral.integral_nonneg s.coe_nonneg fun u _ ↦ hμ_nn u.toNNReal
    have hst_nn : 0 ≤ ∫ u in (s : ℝ)..(t : ℝ), μ u.toNNReal :=
      intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hst) fun u _ ↦ hμ_nn u.toNNReal
    have h0t : 0 ≤ ∫ u in (0 : ℝ)..(t : ℝ), μ u.toNNReal :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun u _ ↦ hμ_nn u.toNNReal
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (s : ℝ))
      (hg_cont.intervalIntegrable (μ := volume) (s : ℝ) (t : ℝ))
    dsimp only [Λ]
    rw [← NNReal.coe_le_coe, inhomIntensity_def, inhomIntensity_def, NNReal.coe_zero,
      Real.coe_toNNReal _ h0s, Real.coe_toNNReal _ h0t, ← hadj]
    linarith
  have hprim_cont : Continuous (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, μ u.toNNReal) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).bddAbove_image
      hg_cont.norm.continuousOn
    have hM_pos : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hmin_pos : 0 < min 1 (ε / max M 1) := lt_min zero_lt_one (div_pos hε hM_pos)
    filter_upwards [Ioo_mem_nhds (sub_lt_self s₀ hmin_pos) (lt_add_of_pos_right s₀ hmin_pos)] with
      s hs
    have hs_abs : |s - s₀| < min 1 (ε / max M 1) :=
      abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [Real.dist_eq,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 s₀) (hg_cont.intervalIntegrable s₀ s),
      add_sub_cancel_left, ← Real.norm_eq_abs]
    have hbnd : ∀ u ∈ Set.uIoc s₀ s, ‖μ u.toNNReal‖ ≤ max M 1 := fun u hu ↦ by
      have hu_Icc : u ∈ Set.Icc (s₀ - 1) (s₀ + 1) := by
        have h1 : |s - s₀| < 1 := hs_abs.trans_le (min_le_left _ _)
        rw [abs_sub_lt_iff] at h1
        rcases Set.mem_uIoc.mp hu with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> linarith
      exact (hM ⟨u, hu_Icc, rfl⟩).trans (le_max_left _ _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbnd).trans_lt ?_
    have hlt_div : |s - s₀| < ε / max M 1 := hs_abs.trans_le (min_le_right _ _)
    rwa [mul_comm, ← lt_div_iff₀ hM_pos]
  have hΛ_cont : Continuous Λ :=
    continuous_real_toNNReal.comp (hprim_cont.comp NNReal.continuous_coe)
  refine
    { measurable_eval := fun t ↦ hcan1.measurable_eval (Λ t)
      hasIndepIncrements := fun n t ht ↦ hcan1.hasIndepIncrements n (Λ ∘ t) (hΛ_mono.comp ht)
      hasLaw_sub := fun {s t} hst ↦ by
        have hlaw := hcan1.hasLaw_sub (hΛ_mono hst)
        have hrate : (1 : ℝ≥0) * (Λ t - Λ s) = inhomIntensity μ s t := by
          rw [one_mul]
          exact inhomIntensity_zero_sub hμ_cont hμ_nn hst
        change HasLaw (fun ω ↦ canPoissonCount (Λ t) ω - canPoissonCount (Λ s) ω)
          (poissonMeasure (inhomIntensity μ s t)) (canPoissonMeasure 1)
        rwa [hrate] at hlaw
      zero_at_zero := fun ω ↦ by simp [inhomCanCount, hcan1.zero_at_zero ω]
      monotone := fun ω ↦ (hcan1.monotone ω).comp hΛ_mono
      isCadlag := fun ω ↦ isCadlag_nat_of_monotone_of_rightContinuous
        ((hcan1.monotone ω).comp hΛ_mono) fun t ↦ by
          have htend : Tendsto Λ (𝓝[≥] t) (𝓝[≥] (Λ t)) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨(hΛ_cont.tendsto t).mono_left nhdsWithin_le_nhds,
                (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ hΛ_mono hs))⟩
          have hev := htend.eventually
            (eventually_renewalCountNat_eq_nhdsGE canInterarrival (Λ t) ω)
          filter_upwards [hev] with s hs
          simpa only [inhomCanCount_def, canPoissonCount_def] using hs }

/-- Existence of a concrete probability space carrying an inhomogeneous càdlàg Poisson process for
every continuous non-negative intensity `μ : ℝ≥0 → ℝ`. -/
theorem exists_inhom_cadlag_poisson_process {μ : ℝ≥0 → ℝ}
    (hμ_cont : Continuous μ) (hμ_nn : ∀ s, 0 ≤ μ s) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : ℝ≥0 → Ω → ℕ), IsInhomCadlagPoissonProcess P N μ :=
  ⟨ℕ → ℝ≥0, inferInstance, canPoissonMeasure 1,
    isProbabilityMeasure_canPoissonMeasure (zero_lt_one : (0 : ℝ≥0) < 1),
    inhomCanCount μ, isInhomCadlagPoissonProcess_inhomCanCount hμ_cont hμ_nn⟩

end Papers.arxiv_2510_12038
