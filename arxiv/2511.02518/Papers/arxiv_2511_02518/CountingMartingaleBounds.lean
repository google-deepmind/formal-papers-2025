module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.StoppedCountingMartingale

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counting-Martingale $L^2$ Bounds, Stieltjes Integrals, and Isometry

Formalization of counting-process Stieltjes integrals `countingStieltjesIntegral`,
`intensityWeightedIntegral`, and `martingaleStieltjesIntegral`, their `L²` boundedness and
zero-mean martingale identity under `IsStochasticIntensity`, and the compensated counting-martingale
`L²` bound and isometry supporting Appendix A.1 of Paulin Aubert, Etienne Chevalier, and Vathana Ly
Vath, *Option market making with hedging-induced market impact* (`main.tex`,
`arXiv:2511.02518v2`, Appendix A.1).

## Main declarations

- **Stieltjes integrals**: `countingStieltjesIntegral`, `intensityWeightedIntegral`,
  `martingaleStieltjesIntegral`, `countingStieltjesIntegral_eq_sum_epochCount`,
  `martingaleStieltjesIntegral_one_eq`.
- **`L²` bounds and mean-zero identity**: `martingaleStieltjesIntegral_L2_and_mean_zero`,
  `memLp_two_martingaleStieltjesIntegral`, `integral_martingaleStieltjesIntegral_eq_zero`,
  `integral_sq_martingaleStieltjesIntegral_le`.
- **Compensated counting-martingale corollaries**: `memLp_two_compensatedCount_and_integral_sq_le`,
  `integral_sq_compensatedCount_eq_of_memLp_two`.

## Source correspondence

- `main.tex` Appendix A.1 (`LEM:market_making_inventory_moments` line 1534,
  `LEM:market_making_hawkes_bounds_with_intervention` lines 1580–1653): `L²` Stieltjes bounds
  and compensated counting-martingale isometry.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

/-! ### 1. Counting and martingale Stieltjes integrals -/

section CountingStieltjesIntegrals

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}

private lemma ae_zero_compensatedCount_of_pos {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hN : ∀ t ≥ 0, ∀ ω, N t ω = seqCountingProcess τ t ω) (ω : Ω) :
    compensatedCount N r 0 ω = 0 := by
  rw [compensatedCount_zero, hN 0 le_rfl ω, seqCountingProcess_eq_epochCount (hτ ω) 0,
    epochCount_zero_of_pos (hτ ω) (hτ0 ω)]
  norm_num

/-- Deterministic Stieltjes integral `∫_{(0, t]} g(u) dN_u(ω) = ∑_{0 < τ_j(ω) ≤ t} g(τ_j(ω))`. -/
def countingStieltjesIntegral (g : ℝ → ℝ) (τ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑' j : ℕ, if 0 < τ j ω ∧ τ j ω ≤ t then g (τ j ω) else 0

/-- Function-level unfolding of `countingStieltjesIntegral`. -/
theorem countingStieltjesIntegral_def (g : ℝ → ℝ) (τ : ℕ → Ω → ℝ) (t : ℝ) :
    countingStieltjesIntegral g τ t =
      fun ω ↦ ∑' j : ℕ, if 0 < τ j ω ∧ τ j ω ≤ t then g (τ j ω) else 0 := by rfl

/-- Pointwise evaluation of `countingStieltjesIntegral`. -/
@[simp, grind =]
theorem countingStieltjesIntegral_apply (g : ℝ → ℝ) (τ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    countingStieltjesIntegral g τ t ω =
      ∑' j : ℕ, if 0 < τ j ω ∧ τ j ω ≤ t then g (τ j ω) else 0 := by rfl

/-- When `τ` is orderly with `0 < τ 0`, `countingStieltjesIntegral g τ t ω` reduces to a finite
sum over `Finset.range (epochCount (τ · ω) t)`. -/
theorem countingStieltjesIntegral_eq_sum_epochCount (g : ℝ → ℝ) {τ : ℕ → Ω → ℝ} {ω : Ω}
    (hτ : IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : 0 < τ 0 ω) (t : ℝ) :
    countingStieltjesIntegral g τ t ω =
      ∑ j ∈ Finset.range (epochCount (fun n ↦ τ n ω) t), g (τ j ω) := by
  rw [countingStieltjesIntegral_apply,
    tsum_eq_sum (s := Finset.range (epochCount (fun n ↦ τ n ω) t))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < epochCount (fun n ↦ τ n ω) t := Finset.mem_range.mp hj
    have hpos : 0 < τ j ω := hτ0.trans_le (hτ.strictMono.monotone (Nat.zero_le j))
    have hle : τ j ω ≤ t := (add_one_le_epochCount_iff hτ j t).mp hj_lt
    simp [hpos, hle]
  · intro j hj
    have hj_ge : epochCount (fun n ↦ τ n ω) t ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
    have hgt : t < τ j ω :=
      ((epochCount_le_iff_lt hτ (epochCount (fun n ↦ τ n ω) t) t).mp le_rfl).trans_le
        (hτ.strictMono.monotone hj_ge)
    simp [hgt.not_ge]

/-- Weighted intensity integral `∫ u in Ioc 0 t, g u * r u ω`. -/
def intensityWeightedIntegral (g : ℝ → ℝ) (r : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ u in Ioc 0 t, g u * r u ω

/-- Function-level unfolding of `intensityWeightedIntegral`. -/
theorem intensityWeightedIntegral_def (g : ℝ → ℝ) (r : ℝ → Ω → ℝ) (t : ℝ) :
    intensityWeightedIntegral g r t = fun ω ↦ ∫ u in Ioc 0 t, g u * r u ω := by rfl

/-- Pointwise evaluation of `intensityWeightedIntegral`. -/
@[simp, grind =]
theorem intensityWeightedIntegral_apply (g : ℝ → ℝ) (r : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    intensityWeightedIntegral g r t ω = ∫ u in Ioc 0 t, g u * r u ω := by rfl

/-- Compensated Stieltjes integral `∫_{(0, t]} g(u) d(N_u - Λ_u)(ω)`. -/
def martingaleStieltjesIntegral (g : ℝ → ℝ) (τ : ℕ → Ω → ℝ) (r : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  countingStieltjesIntegral g τ t ω - intensityWeightedIntegral g r t ω

/-- Function-level unfolding of `martingaleStieltjesIntegral`. -/
theorem martingaleStieltjesIntegral_def (g : ℝ → ℝ) (τ : ℕ → Ω → ℝ) (r : ℝ → Ω → ℝ) (t : ℝ) :
    martingaleStieltjesIntegral g τ r t =
      fun ω ↦ countingStieltjesIntegral g τ t ω - intensityWeightedIntegral g r t ω := by rfl

/-- Pointwise evaluation of `martingaleStieltjesIntegral`. -/
@[simp, grind =]
theorem martingaleStieltjesIntegral_apply (g : ℝ → ℝ) (τ : ℕ → Ω → ℝ) (r : ℝ → Ω → ℝ)
    (t : ℝ) (ω : Ω) :
    martingaleStieltjesIntegral g τ r t ω =
      countingStieltjesIntegral g τ t ω - intensityWeightedIntegral g r t ω := by rfl

/-- For `g ≡ 1`, `martingaleStieltjesIntegral (fun _ ↦ 1) τ r t ω` equals
`compensatedCount N r t ω`. -/
theorem martingaleStieltjesIntegral_one_eq {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hN : ∀ t ≥ 0, ∀ ω, N t ω = seqCountingProcess τ t ω) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    martingaleStieltjesIntegral (fun _ ↦ 1) τ r t ω = compensatedCount N r t ω := by
  rw [martingaleStieltjesIntegral_apply, countingStieltjesIntegral_eq_sum_epochCount _ (hτ ω)
      (hτ0 ω) t,
    intensityWeightedIntegral_apply, compensatedCount_apply, hN t ht ω,
    seqCountingProcess_eq_epochCount (hτ ω) t, integratedIntensity_apply]
  simp

/-! ### 2. Dyadic approximations and $L^2$ localization bounds -/

private lemma counting_dyadic_sum_tendsto {g : ℝ → ℝ} {τ : ℕ → Ω → ℝ} {t : ℝ} (ω : Ω)
    (hg : ContinuousOn g (Icc 0 t)) (hτ : IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : 0 < τ 0 ω)
    (ht : 0 < t) (u : ℝ) (hut : u ≤ t) :
    let grid (n k : ℕ) : ℝ := (k : ℝ) * (2 : ℝ)⁻¹ ^ n * t
    let N := seqCountingProcess τ
    Tendsto (fun n ↦ ∑ k ∈ Finset.range (2 ^ n),
        g (grid n k) * (N (min (grid n (k + 1)) u) ω - N (min (grid n k) u) ω))
      atTop (𝓝 (countingStieltjesIntegral g τ u ω)) := by
  intro grid N
  have hgrid_mono (n k : ℕ) : grid n k ≤ grid n (k + 1) := by
    dsimp [grid]; have : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
    gcongr
  have hgrid_mem (n k : ℕ) (hk : k ≤ 2 ^ n) : grid n k ∈ Icc 0 t := by
    have hk_le : (k : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ 1 := by
      rw [inv_pow, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n), one_mul]; exact_mod_cast hk
    exact ⟨mul_nonneg (by positivity) ht.le, mul_le_of_le_one_left ht.le hk_le⟩
  let K : ℕ := epochCount (fun n ↦ τ n ω) u
  have hN_sum (s : ℝ) (hs : s ≤ u) :
      N s ω = ∑ j ∈ Finset.range K, if τ j ω ≤ s then (1 : ℝ) else 0 := by
    rw [show N s ω = seqCountingProcess τ s ω from rfl, seqCountingProcess_eq_sum_range_of_gt]
    · refine Finset.sum_congr rfl fun j _ ↦ by by_cases h : τ j ω ≤ s <;> simp [h]
    · intro j hj
      have hj' : K ≤ j := hj
      have hu_lt : u < τ K ω := (epochCount_le_iff_lt hτ K u).mp le_rfl
      exact (hs.trans_lt hu_lt).trans_le (hτ.strictMono.monotone hj')
  have hstep_rewrite (n : ℕ) :
      ∑ k ∈ Finset.range (2 ^ n),
        g (grid n k) * (N (min (grid n (k + 1)) u) ω - N (min (grid n k) u) ω) =
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (2 ^ n),
        if grid n k < τ j ω ∧ τ j ω ≤ grid n (k + 1) then g (grid n k) else 0 := by
    have hterm (k : ℕ) (_hk : k ∈ Finset.range (2 ^ n)) :
        g (grid n k) * (N (min (grid n (k + 1)) u) ω - N (min (grid n k) u) ω) =
          ∑ j ∈ Finset.range K,
            if grid n k < τ j ω ∧ τ j ω ≤ grid n (k + 1) then g (grid n k) else 0 := by
      rw [hN_sum _ (min_le_right _ _), hN_sum _ (min_le_right _ _), ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le_u : τ j ω ≤ u := (add_one_le_epochCount_iff hτ j u).mp (Finset.mem_range.mp hj)
      have hab : grid n k ≤ grid n (k + 1) := hgrid_mono n k
      by_cases h1 : τ j ω ≤ grid n k
      · have h2 : τ j ω ≤ grid n (k + 1) := h1.trans hab
        simp [h1, h2, hj_le_u, not_lt.mpr h1]
      · by_cases h2 : τ j ω ≤ grid n (k + 1)
        · simp [h1, h2, hj_le_u, not_le.mp h1]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  rw [countingStieltjesIntegral_eq_sum_epochCount g hτ hτ0 u]
  simp_rw [hstep_rewrite]
  refine tendsto_finsetSum (Finset.range K) fun j hj ↦ ?_
  have hj_lt : j < K := Finset.mem_range.mp hj
  have hj_pos : 0 < τ j ω := hτ0.trans_le (hτ.strictMono.monotone (Nat.zero_le j))
  have hj_le_t : τ j ω ≤ t := ((add_one_le_epochCount_iff hτ j u).mp hj_lt).trans hut
  have hj_mem : τ j ω ∈ Icc 0 t := ⟨hj_pos.le, hj_le_t⟩
  have huniq (n : ℕ) : ∃ k ∈ Finset.range (2 ^ n), grid n k < τ j ω ∧ τ j ω ≤ grid n (k + 1) := by
    let m : ℕ := Nat.ceil ((τ j ω / t) * (2 : ℝ) ^ n) - 1
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hceil_pos : 0 < Nat.ceil ((τ j ω / t) * (2 : ℝ) ^ n) :=
      Nat.ceil_pos.mpr (by positivity)
    have hceil_le : Nat.ceil ((τ j ω / t) * (2 : ℝ) ^ n) ≤ 2 ^ n := Nat.ceil_le.mpr (by
      exact_mod_cast (mul_le_mul_of_nonneg_right ((div_le_one ht).mpr hj_le_t) hpow.le).trans_eq
        (one_mul _))
    have hm_lt : m < 2 ^ n := by omega
    have hm1 : m + 1 = Nat.ceil ((τ j ω / t) * (2 : ℝ) ^ n) := by omega
    refine ⟨m, Finset.mem_range.mpr hm_lt, ?_, ?_⟩
    · have hm_lt' : (m : ℝ) < (τ j ω / t) * (2 : ℝ) ^ n := by
        by_contra! hge
        have := Nat.ceil_le.mpr hge; omega
      dsimp only [grid]
      exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hm_lt' (by positivity)) ht).trans_eq
        (by rw [inv_pow]; field_simp [ht.ne', hpow.ne'])
    · have hm_le' : (τ j ω / t) * (2 : ℝ) ^ n ≤ ((m + 1 : ℕ) : ℝ) := hm1 ▸ Nat.le_ceil _
      dsimp only [grid]
      exact (by rw [inv_pow]; field_simp [ht.ne', hpow.ne'] :
        τ j ω = ((τ j ω / t) * (2 : ℝ) ^ n) * (2 : ℝ)⁻¹ ^ n * t).trans_le (by gcongr)
  have hval (n : ℕ) :
      (∑ k ∈ Finset.range (2 ^ n),
          if grid n k < τ j ω ∧ τ j ω ≤ grid n (k + 1) then g (grid n k) else 0) =
        g (grid n (Classical.choose (huniq n))) := by
    let k0 : ℕ := Classical.choose (huniq n)
    obtain ⟨hk0, hmem0⟩ := Classical.choose_spec (huniq n)
    rw [Finset.sum_eq_single k0]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd hmem0 h
    · intro k _ hkne
      refine ite_eq_right_iff.mpr fun hmem ↦ False.elim (hkne ?_)
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle_step : grid n (k + 1) ≤ grid n k0 := by
          dsimp [grid]; have : ((k + 1 : ℕ) : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hlt
          gcongr
        linarith [hmem.2, hmem0.1]
      · have hle_step : grid n (k0 + 1) ≤ grid n k := by
          dsimp [grid]; have : ((k0 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
          gcongr
        linarith [hmem0.2, hmem.1]
    · intro hnot; exact absurd hk0 hnot
  simp_rw [hval]
  have hkn_mem (n : ℕ) : grid n (Classical.choose (huniq n)) ∈ Icc 0 t := by
    have hk0 := (Classical.choose_spec (huniq n)).1
    exact hgrid_mem n _ (Finset.mem_range.mp hk0).le
  have hkn_tend :
      Tendsto (fun n ↦ grid n (Classical.choose (huniq n))) atTop (𝓝[Icc 0 t] (τ j ω)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hkn_mem⟩
    have hlow (n : ℕ) : τ j ω - t * (2 : ℝ)⁻¹ ^ n ≤ grid n (Classical.choose (huniq n)) := by
      have hspec := (Classical.choose_spec (huniq n)).2
      have hgap : grid n (Classical.choose (huniq n) + 1) - grid n (Classical.choose (huniq n)) =
          t * (2 : ℝ)⁻¹ ^ n := by
        dsimp [grid]; push_cast; ring
      linarith [hspec.2]
    have hup (n : ℕ) : grid n (Classical.choose (huniq n)) ≤ τ j ω :=
      ((Classical.choose_spec (huniq n)).2.1).le
    have hpow : Tendsto (fun n : ℕ ↦ τ j ω - t * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 (τ j ω)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hpow tendsto_const_nhds hlow hup
  exact (hg (τ j ω) hj_mem).tendsto.comp hkn_tend

private lemma intensity_dyadic_sum_tendsto {g r : ℝ → ℝ} {t : ℝ}
    (hg : ContinuousOn g (Icc 0 t)) (hr_int : IntegrableOn r (Ioc 0 t))
    (ht : 0 < t) (u : ℝ) (hut : u ≤ t) :
    let grid (n k : ℕ) : ℝ := (k : ℝ) * (2 : ℝ)⁻¹ ^ n * t
    Tendsto (fun n ↦ ∑ k ∈ Finset.range (2 ^ n),
        g (grid n k) * ∫ s in Ioc (min (grid n k) u) (min (grid n (k + 1)) u), r s)
      atTop (𝓝 (∫ s in Ioc 0 u, g s * r s)) := by
  intro grid
  have hgrid_mono (n k : ℕ) : grid n k ≤ grid n (k + 1) := by
    dsimp [grid]; have : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
    gcongr
  have hgrid_mem (n k : ℕ) (hk : k ≤ 2 ^ n) : grid n k ∈ Icc 0 t := by
    have hk_le : (k : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ 1 := by
      rw [inv_pow, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n), one_mul]; exact_mod_cast hk
    exact ⟨mul_nonneg (by positivity) ht.le, mul_le_of_le_one_left ht.le hk_le⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let gn (n : ℕ) (s : ℝ) : ℝ :=
    ∑ k ∈ Finset.range (2 ^ n),
      if s ∈ Ioc (grid n k) (grid n (k + 1)) then g (grid n k) else 0
  have hgn_meas (n : ℕ) : Measurable (gn n) := Finset.measurable_sum _ fun k _ ↦
    Measurable.ite measurableSet_Ioc measurable_const measurable_const
  have hsum_eq (n : ℕ) :
      (∑ k ∈ Finset.range (2 ^ n),
        g (grid n k) * ∫ s in Ioc (min (grid n k) u) (min (grid n (k + 1)) u), r s) =
      ∫ s in Ioc 0 u, gn n s * r s := by
    have hsplit_u :
        (∑ k ∈ Finset.range (2 ^ n),
          g (grid n k) * ∫ s in Ioc (min (grid n k) u) (min (grid n (k + 1)) u), r s) =
        ∑ k ∈ Finset.range (2 ^ n),
          ∫ s in Ioc 0 u,
            (if s ∈ Ioc (grid n k) (grid n (k + 1)) then g (grid n k) else 0) * r s := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k + 1 ≤ 2 ^ n := Finset.mem_range.mp hk
      have hk0_nn : 0 ≤ grid n k := (hgrid_mem n k ((Nat.le_succ k).trans hk1)).1
      have h_sub : Ioc 0 u ∩ Ioc (grid n k) (grid n (k + 1)) =
          Ioc (min (grid n k) u) (min (grid n (k + 1)) u) := by
        ext s; simp only [mem_inter_iff, mem_Ioc]
        constructor
        · rintro ⟨⟨_, hsu⟩, ⟨h1, h2⟩⟩
          exact ⟨lt_of_le_of_lt (min_le_left _ _) h1, le_min h2 hsu⟩
        · rintro ⟨h1, h2⟩
          have hlt_u : grid n k < u := by
            by_contra! huk
            rw [min_eq_right huk] at h1
            have hle : min (grid n (k + 1)) u ≤ u := min_le_right _ _
            linarith
          rw [min_eq_left hlt_u.le] at h1
          exact ⟨⟨hk0_nn.trans_lt h1, h2.trans (min_le_right _ _)⟩,
            ⟨h1, h2.trans (min_le_left _ _)⟩⟩
      have h_ind : (fun s ↦
            (if s ∈ Ioc (grid n k) (grid n (k + 1)) then g (grid n k) else 0) * r s) =
          (Ioc (grid n k) (grid n (k + 1))).indicator (fun s ↦ g (grid n k) * r s) := by
        ext s; by_cases hs : s ∈ Ioc (grid n k) (grid n (k + 1)) <;> simp [hs]
      rw [h_ind, setIntegral_indicator measurableSet_Ioc, h_sub, integral_const_mul]
    rw [hsplit_u, ← integral_finsetSum]
    · refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp [gn, Finset.sum_mul]
    · intro k _
      have h_ind : (fun s ↦
            (if s ∈ Ioc (grid n k) (grid n (k + 1)) then g (grid n k) else 0) * r s) =
          (Ioc (grid n k) (grid n (k + 1))).indicator (fun s ↦ g (grid n k) * r s) := by
        ext s; by_cases hs : s ∈ Ioc (grid n k) (grid n (k + 1)) <;> simp [hs]
      rw [h_ind]
      exact ((hr_int.mono_set (Ioc_subset_Ioc_right hut)).const_mul _).indicator measurableSet_Ioc
  simp_rw [hsum_eq]
  have hgn_tend : ∀ᵐ s ∂(volume.restrict (Ioc 0 u)), Tendsto (fun n ↦ gn n s) atTop (𝓝 (g s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_mem : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.trans hut⟩
    have huniq (n : ℕ) : ∃ k ∈ Finset.range (2 ^ n), s ∈ Ioc (grid n k) (grid n (k + 1)) := by
      let m : ℕ := Nat.ceil ((s / t) * (2 : ℝ) ^ n) - 1
      have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hs_pos : 0 < s := hs.1
      have hs_le : s ≤ t := hs.2.trans hut
      have hceil_pos : 0 < Nat.ceil ((s / t) * (2 : ℝ) ^ n) :=
        Nat.ceil_pos.mpr (by positivity)
      have hceil_le : Nat.ceil ((s / t) * (2 : ℝ) ^ n) ≤ 2 ^ n := Nat.ceil_le.mpr (by
        exact_mod_cast (mul_le_mul_of_nonneg_right ((div_le_one ht).mpr hs_le) hpow.le).trans_eq
          (one_mul _))
      have hm_lt : m < 2 ^ n := by omega
      have hm1 : m + 1 = Nat.ceil ((s / t) * (2 : ℝ) ^ n) := by omega
      refine ⟨m, Finset.mem_range.mpr hm_lt, ?_, ?_⟩
      · have hm_lt' : (m : ℝ) < (s / t) * (2 : ℝ) ^ n := by
          by_contra! hge; have := Nat.ceil_le.mpr hge; omega
        dsimp only [grid]
        exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hm_lt' (by positivity)) ht).trans_eq
          (by rw [inv_pow]; field_simp [ht.ne', hpow.ne'])
      · have hm_le' : (s / t) * (2 : ℝ) ^ n ≤ ((m + 1 : ℕ) : ℝ) := hm1 ▸ Nat.le_ceil _
        dsimp only [grid]
        exact (by rw [inv_pow]; field_simp [ht.ne', hpow.ne'] :
          s = ((s / t) * (2 : ℝ) ^ n) * (2 : ℝ)⁻¹ ^ n * t).trans_le (by gcongr)
    have hgn_val (n : ℕ) : gn n s = g (grid n (Classical.choose (huniq n))) := by
      let k0 : ℕ := Classical.choose (huniq n)
      obtain ⟨hk0, hmem0⟩ := Classical.choose_spec (huniq n)
      dsimp only [gn]
      rw [Finset.sum_eq_single k0]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd hmem0 h
      · intro k _ hkne
        refine ite_eq_right_iff.mpr fun hmem ↦ False.elim (hkne ?_)
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have hle_step : grid n (k + 1) ≤ grid n k0 := by
            dsimp [grid]; have : ((k + 1 : ℕ) : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hlt
            gcongr
          linarith [hmem.2, hmem0.1]
        · have hle_step : grid n (k0 + 1) ≤ grid n k := by
            dsimp [grid]; have : ((k0 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
            gcongr
          linarith [hmem0.2, hmem.1]
      · intro hnot; exact absurd hk0 hnot
    simp_rw [hgn_val]
    have hkn_mem (n : ℕ) : grid n (Classical.choose (huniq n)) ∈ Icc 0 t :=
      hgrid_mem n _ (Finset.mem_range.mp (Classical.choose_spec (huniq n)).1).le
    have hkn_tend : Tendsto (fun n ↦ grid n (Classical.choose (huniq n))) atTop (𝓝[Icc 0 t] s) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hkn_mem⟩
      have hlow (n : ℕ) : s - t * (2 : ℝ)⁻¹ ^ n ≤ grid n (Classical.choose (huniq n)) := by
        have hspec := (Classical.choose_spec (huniq n)).2
        have hgap : grid n (Classical.choose (huniq n) + 1) - grid n (Classical.choose (huniq n)) =
            t * (2 : ℝ)⁻¹ ^ n := by dsimp [grid]; push_cast; ring
        linarith [hspec.2]
      have hup (n : ℕ) : grid n (Classical.choose (huniq n)) ≤ s :=
        ((Classical.choose_spec (huniq n)).2.1).le
      have hpow : Tendsto (fun n : ℕ ↦ s - t * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 s) := by
        have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hpow tendsto_const_nhds hlow hup
    exact (hg s hs_mem).tendsto.comp hkn_tend
  have hgn_bd (n : ℕ) (s : ℝ) : ‖gn n s‖ ≤ max B 0 := by
    rw [Real.norm_eq_abs]
    by_cases hs : ∃ k ∈ Finset.range (2 ^ n), s ∈ Ioc (grid n k) (grid n (k + 1))
    · obtain ⟨k0, hk0, hmem0⟩ := hs
      have hval : gn n s = g (grid n k0) := by
        dsimp only [gn]
        rw [Finset.sum_eq_single k0]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd hmem0 h
        · intro k _ hkne
          refine ite_eq_right_iff.mpr fun hmem ↦ False.elim (hkne ?_)
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have hle_step : grid n (k + 1) ≤ grid n k0 := by
              dsimp [grid]; have : ((k + 1 : ℕ) : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hlt
              gcongr
            linarith [hmem.2, hmem0.1]
          · have hle_step : grid n (k0 + 1) ≤ grid n k := by
              dsimp [grid]; have : ((k0 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
              gcongr
            linarith [hmem0.2, hmem.1]
        · intro hnot; exact absurd hk0 hnot
      rw [hval]
      have hk0_mem : grid n k0 ∈ Icc 0 t :=
        hgrid_mem n k0 ((Nat.le_succ k0).trans (Finset.mem_range.mp hk0))
      have hk0_bd := hB (grid n k0) hk0_mem
      rw [Real.norm_eq_abs] at hk0_bd
      exact hk0_bd.trans (le_max_left B 0)
    · have h0 : gn n s = 0 := Finset.sum_eq_zero fun k hk ↦
        ite_eq_right_iff.mpr fun hmem ↦ absurd ⟨k, hk, hmem⟩ hs
      rw [h0, abs_zero]; exact le_max_right B 0
  have hr_u : IntegrableOn r (Ioc 0 u) := hr_int.mono_set (Ioc_subset_Ioc_right hut)
  refine tendsto_integral_of_dominated_convergence (fun s ↦ max B 0 * ‖r s‖)
    (fun n ↦ (hgn_meas n).aestronglyMeasurable.mul hr_u.aestronglyMeasurable)
    (hr_u.norm.const_mul (max B 0))
    (fun n ↦ Eventually.of_forall fun s ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hgn_bd n s) (norm_nonneg _))
    ?_
  filter_upwards [hgn_tend] with s hs
  exact hs.mul tendsto_const_nhds

private lemma counting_qv_tendsto_and_bound {τ : ℕ → Ω → ℝ} {r : ℝ → Ω → ℝ} (ω : Ω)
    (hτ : IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : 0 < τ 0 ω)
    (hr_nn : ∀ s ≥ 0, 0 ≤ r s ω) (hr_int : ∀ s ≥ 0, IntegrableOn (fun v ↦ r v ω) (Ioc 0 s))
    {t : ℝ} (ht : 0 < t) {u : ℝ} (hu0 : 0 ≤ u) (hut : u ≤ t) :
    let N := seqCountingProcess τ
    let Λ := integratedIntensity r
    let grid (n k : ℕ) : ℝ := (k : ℝ) * (2 : ℝ)⁻¹ ^ n * t
    (∀ n : ℕ, ∑ k ∈ Finset.range (2 ^ n),
        ((N (min (grid n (k + 1)) u) ω - Λ (min (grid n (k + 1)) u) ω) -
         (N (min (grid n k) u) ω - Λ (min (grid n k) u) ω)) ^ 2 ≤
      2 * (N u ω) ^ 2 + 2 * (Λ u ω) ^ 2) ∧
    Tendsto (fun n ↦ ∑ k ∈ Finset.range (2 ^ n),
        ((N (min (grid n (k + 1)) u) ω - Λ (min (grid n (k + 1)) u) ω) -
         (N (min (grid n k) u) ω - Λ (min (grid n k) u) ω)) ^ 2)
      atTop (𝓝 (N u ω)) := by
  intro N Λ grid
  have hgrid0 (n : ℕ) : grid n 0 = 0 := by simp [grid]
  have hgridE (n : ℕ) : grid n (2 ^ n) = t := by
    dsimp [grid]; rw [inv_pow, Nat.cast_pow, Nat.cast_ofNat,
      mul_inv_cancel₀ (pow_ne_zero n (two_ne_zero' ℝ)), one_mul]
  have hgrid_mono (n k : ℕ) : grid n k ≤ grid n (k + 1) := by
    dsimp [grid]; have : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
    gcongr
  have hN0 : N 0 ω = 0 := by
    rw [show N 0 ω = (epochCount (fun n ↦ τ n ω) 0 : ℝ) from
      seqCountingProcess_eq_epochCount hτ 0, epochCount_zero_of_pos hτ hτ0, Nat.cast_zero]
  have hΛ0 : Λ 0 ω = 0 := integratedIntensity_zero r ω
  have hN_mono : Monotone (fun s ↦ N s ω) := fun a b hab ↦ by
    dsimp only [N]
    rw [seqCountingProcess_eq_epochCount hτ a, seqCountingProcess_eq_epochCount hτ b]
    exact_mod_cast epochCount_mono hτ hab
  have hΛ_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Λ a ω ≤ Λ b ω := fun {a b} ha hab ↦
    setIntegral_mono_set (hr_int b (ha.trans hab))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ hr_nn v hv.1.le)
      (Eventually.of_forall (Ioc_subset_Ioc_right hab))
  have hgrid_nn (n k : ℕ) : 0 ≤ grid n k := by dsimp [grid]; positivity
  let dN (n k : ℕ) : ℝ := N (min (grid n (k + 1)) u) ω - N (min (grid n k) u) ω
  let dΛ (n k : ℕ) : ℝ := Λ (min (grid n (k + 1)) u) ω - Λ (min (grid n k) u) ω
  have hdN_nn (n k : ℕ) : 0 ≤ dN n k :=
    sub_nonneg.mpr (hN_mono (min_le_min_right u (hgrid_mono n k)))
  have hdΛ_nn (n k : ℕ) : 0 ≤ dΛ n k :=
    sub_nonneg.mpr (hΛ_mono (le_min (hgrid_nn n k) hu0) (min_le_min_right u (hgrid_mono n k)))
  have hsum_dN (n : ℕ) : ∑ k ∈ Finset.range (2 ^ n), dN n k = N u ω := by
    have htel := Finset.sum_range_sub (fun k ↦ N (min (grid n k) u) ω) (2 ^ n)
    simpa [dN, hgrid0, hgridE, min_eq_left hu0, min_eq_right hut, hN0] using htel
  have hsum_dΛ (n : ℕ) : ∑ k ∈ Finset.range (2 ^ n), dΛ n k = Λ u ω := by
    have htel := Finset.sum_range_sub (fun k ↦ Λ (min (grid n k) u) ω) (2 ^ n)
    simpa [dΛ, hgrid0, hgridE, min_eq_left hu0, min_eq_right hut, hΛ0] using htel
  have hrew (n k : ℕ) :
      ((N (min (grid n (k + 1)) u) ω - Λ (min (grid n (k + 1)) u) ω) -
       (N (min (grid n k) u) ω - Λ (min (grid n k) u) ω)) = dN n k - dΛ n k := by
    dsimp [dN, dΛ]; ring
  simp_rw [hrew]
  have hgap_le (n k : ℕ) : min (grid n (k + 1)) u - min (grid n k) u ≤ t * (2 : ℝ)⁻¹ ^ n := by
    have hsub : grid n (k + 1) - grid n k = t * (2 : ℝ)⁻¹ ^ n := by
      dsimp [grid]; push_cast; ring
    rcases le_total (grid n k) u with hku | huk
    · rw [min_eq_left hku]; linarith [min_le_left (grid n (k + 1)) u]
    · rw [min_eq_right (huk.trans (hgrid_mono n k)), min_eq_right huk, sub_self]
      exact mul_nonneg ht.le (by positivity)
  constructor
  · intro n
    have hpt (k : ℕ) : (dN n k - dΛ n k) ^ 2 ≤ 2 * (dN n k) ^ 2 + 2 * (dΛ n k) ^ 2 := by
      nlinarith [sq_nonneg (dN n k + dΛ n k)]
    have hsum1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (2 ^ n)) ↦ hpt k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    have hsqN := (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range (2 ^ n))
      fun k _ ↦ hdN_nn n k).trans_eq (by rw [hsum_dN n])
    have hsqΛ := (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range (2 ^ n))
      fun k _ ↦ hdΛ_nn n k).trans_eq (by rw [hsum_dΛ n])
    linarith
  · have hpow_zero : Tendsto (fun n : ℕ ↦ t * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.mul h0
    let m : ℕ := epochCount (fun j ↦ τ j ω) u
    have hlim_N : Tendsto (fun n ↦ ∑ k ∈ Finset.range (2 ^ n), (dN n k) ^ 2) atTop (𝓝 (N u ω)) := by
      by_cases hm2 : 2 ≤ m
      · have hm1_pos : 0 < m - 1 := by omega
        let s : Finset ℕ := Finset.range (m - 1)
        have hs_ne : s.Nonempty := ⟨0, Finset.mem_range.mpr hm1_pos⟩
        let δN : ℝ := s.inf' hs_ne (fun j ↦ τ (j + 1) ω - τ j ω)
        have hδN_pos : 0 < δN := (Finset.lt_inf'_iff hs_ne).mpr fun j _ ↦
          sub_pos.mpr (hτ.strictMono (Nat.lt_succ_self j))
        have hev : ∀ᶠ n in atTop, t * (2 : ℝ)⁻¹ ^ n < δN :=
          hpow_zero.eventually (Iio_mem_nhds hδN_pos)
        refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
        rw [← hsum_dN n]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hgap : min (grid n (k + 1)) u - min (grid n k) u ≤ t * (2 : ℝ)⁻¹ ^ n :=
          hgap_le n k
        let c1 : ℕ := epochCount (fun j ↦ τ j ω) (min (grid n k) u)
        let c2 : ℕ := epochCount (fun j ↦ τ j ω) (min (grid n (k + 1)) u)
        have hc_le : c1 ≤ c2 := epochCount_mono hτ (min_le_min_right u (hgrid_mono n k))
        have hc2_le_m : c2 ≤ m := epochCount_mono hτ (min_le_right _ _)
        have hle1 : c2 - c1 ≤ 1 := by
          by_contra! hge2
          have hc1_lt : c1 < m - 1 := by omega
          have hc1_tau : min (grid n k) u < τ c1 ω := (epochCount_le_iff_lt hτ c1 _).mp le_rfl
          have hc2_tau : τ (c1 + 1) ω ≤ min (grid n (k + 1)) u :=
            (add_one_le_epochCount_iff hτ (c1 + 1) _).mp (by omega)
          have hinf_le : δN ≤ τ (c1 + 1) ω - τ c1 ω :=
            Finset.inf'_le (fun j ↦ τ (j + 1) ω - τ j ω) (Finset.mem_range.mpr hc1_lt)
          linarith
        have hdiff_eq : dN n k = ((c2 - c1 : ℕ) : ℝ) := by
          dsimp only [dN, N, c1, c2]
          rw [seqCountingProcess_eq_epochCount hτ, seqCountingProcess_eq_epochCount hτ,
            Nat.cast_sub hc_le]
        rw [hdiff_eq]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · simp [h0]
        · simp [h1]
      · have heq : ∀ n : ℕ, ∑ k ∈ Finset.range (2 ^ n), (dN n k) ^ 2 = N u ω := fun n ↦ by
          rw [← hsum_dN n]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          let c1 : ℕ := epochCount (fun j ↦ τ j ω) (min (grid n k) u)
          let c2 : ℕ := epochCount (fun j ↦ τ j ω) (min (grid n (k + 1)) u)
          have hc_le : c1 ≤ c2 := epochCount_mono hτ (min_le_min_right u (hgrid_mono n k))
          have hc2_le_m : c2 ≤ m := epochCount_mono hτ (min_le_right _ _)
          have hle1 : c2 - c1 ≤ 1 := by omega
          have hdiff_eq : dN n k = ((c2 - c1 : ℕ) : ℝ) := by
            dsimp only [dN, N, c1, c2]
            rw [seqCountingProcess_eq_epochCount hτ, seqCountingProcess_eq_epochCount hτ,
              Nat.cast_sub hc_le]
          rw [hdiff_eq]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
          · simp [h0]
          · simp [h1]
        exact tendsto_const_nhds.congr fun n ↦ (heq n).symm
    have hΛ_cont : ContinuousOn (fun x : ℝ ↦ Λ x ω) (Icc 0 t) := by
      have hIcc : IntegrableOn (fun s ↦ r s ω) (Icc 0 t) := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact hr_int t ht.le
      exact (intervalIntegral.continuousOn_primitive hIcc).congr fun x _ ↦
        integratedIntensity_apply r x ω
    have hΛ_uc : UniformContinuousOn (fun x : ℝ ↦ Λ x ω) (Icc 0 t) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hΛ_cont
    have hmax_Λ : ∀ ε > 0, ∀ᶠ n in atTop,
        ∀ k ∈ Finset.range (2 ^ n), dΛ n k ≤ ε := by
      intro ε hε
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hΛ_uc ε hε
      filter_upwards [hpow_zero.eventually (Iio_mem_nhds hδ)] with n hn k hk
      have hk1 : k + 1 ≤ 2 ^ n := Finset.mem_range.mp hk
      have hk_mem : min (grid n k) u ∈ Icc 0 t :=
        ⟨le_min (hgrid_nn n k) hu0, (min_le_right _ _).trans hut⟩
      have hk1_mem : min (grid n (k + 1)) u ∈ Icc 0 t :=
        ⟨le_min (hgrid_nn n (k + 1)) hu0, (min_le_right _ _).trans hut⟩
      have hdist : dist (min (grid n (k + 1)) u) (min (grid n k) u) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (min_le_min_right u (hgrid_mono n k)))]
        exact (hgap_le n k).trans_lt hn
      have hbd := hδ_uc _ hk1_mem _ hk_mem hdist
      rw [Real.dist_eq, abs_of_nonneg (hdΛ_nn n k)] at hbd
      exact hbd.le
    have hN_nn_u : 0 ≤ N u ω := by
      rw [show N u ω = (epochCount (fun j ↦ τ j ω) u : ℝ) from
        seqCountingProcess_eq_epochCount hτ u]
      positivity
    have hΛ_nn_u : 0 ≤ Λ u ω := setIntegral_nonneg measurableSet_Ioc fun v hv ↦ hr_nn v hv.1.le
    have hcross : Tendsto (fun n ↦ ∑ k ∈ Finset.range (2 ^ n), dN n k * dΛ n k) atTop (𝓝 0) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      let M : ℝ := N u ω + Λ u ω + 1
      have hM : 0 < M := by positivity
      obtain ⟨n0, hn0⟩ := eventually_atTop.mp (hmax_Λ (ε / M) (div_pos hε hM))
      refine ⟨n0, fun n hn ↦ ?_⟩
      have hn_bd := hn0 n hn
      have hnn : 0 ≤ ∑ k ∈ Finset.range (2 ^ n), dN n k * dΛ n k :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hdN_nn n k) (hdΛ_nn n k)
      have hup : ∑ k ∈ Finset.range (2 ^ n), dN n k * dΛ n k ≤ (ε / M) * N u ω := by
        calc ∑ k ∈ Finset.range (2 ^ n), dN n k * dΛ n k
            ≤ ∑ k ∈ Finset.range (2 ^ n), dN n k * (ε / M) :=
              Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hn_bd k hk) (hdN_nn n k)
          _ = (ε / M) * ∑ k ∈ Finset.range (2 ^ n), dN n k := by rw [← Finset.sum_mul, mul_comm]
          _ = (ε / M) * N u ω := by rw [hsum_dN n]
      have hlt : (ε / M) * N u ω < ε := by
        rw [div_mul_comm, mul_comm]
        exact (div_lt_one hM |>.mpr (by linarith) |> (mul_lt_mul_of_pos_left · hε)).trans_eq
          (mul_one ε)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      exact hup.trans_lt hlt
    have hsqΛ : Tendsto (fun n ↦ ∑ k ∈ Finset.range (2 ^ n), (dΛ n k) ^ 2) atTop (𝓝 0) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      let M : ℝ := N u ω + Λ u ω + 1
      have hM : 0 < M := by positivity
      obtain ⟨n0, hn0⟩ := eventually_atTop.mp (hmax_Λ (ε / M) (div_pos hε hM))
      refine ⟨n0, fun n hn ↦ ?_⟩
      have hn_bd := hn0 n hn
      have hnn : 0 ≤ ∑ k ∈ Finset.range (2 ^ n), (dΛ n k) ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ sq_nonneg _
      have hup : ∑ k ∈ Finset.range (2 ^ n), (dΛ n k) ^ 2 ≤ (ε / M) * Λ u ω := by
        calc ∑ k ∈ Finset.range (2 ^ n), (dΛ n k) ^ 2
            ≤ ∑ k ∈ Finset.range (2 ^ n), (ε / M) * dΛ n k := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [sq]; exact mul_le_mul_of_nonneg_right (hn_bd k hk) (hdΛ_nn n k)
          _ = (ε / M) * ∑ k ∈ Finset.range (2 ^ n), dΛ n k := by rw [← Finset.mul_sum]
          _ = (ε / M) * Λ u ω := by rw [hsum_dΛ n]
      have hlt : (ε / M) * Λ u ω < ε := by
        rw [div_mul_comm, mul_comm]
        exact (div_lt_one hM |>.mpr (by linarith) |> (mul_lt_mul_of_pos_left · hε)).trans_eq
          (mul_one ε)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      exact hup.trans_lt hlt
    have hsplit (n : ℕ) :
        ∑ k ∈ Finset.range (2 ^ n), (dN n k - dΛ n k) ^ 2 =
          (∑ k ∈ Finset.range (2 ^ n), (dN n k) ^ 2) -
            2 * (∑ k ∈ Finset.range (2 ^ n), dN n k * dΛ n k) +
            (∑ k ∈ Finset.range (2 ^ n), (dΛ n k) ^ 2) := by
      simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hsplit]
    simpa using (hlim_N.sub (hcross.const_mul 2)).add hsqΛ

private lemma continuousWithinAt_seqCountingProcess_nnreal {τ : ℕ → Ω → ℝ}
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (ω : Ω) (s : ℝ≥0) :
    ContinuousWithinAt (fun x : ℝ≥0 ↦ seqCountingProcess τ (x : ℝ) ω) (Ici s) s := by
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ (epochCount (fun n ↦ τ n ω) x : ℝ))
      (Ici (s : ℝ)) (s : ℝ) :=
    continuous_bot.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_Ici_epochCount (hτ ω) s)
  have heq : (fun x : ℝ≥0 ↦ seqCountingProcess τ (x : ℝ) ω) =
      fun x : ℝ≥0 ↦ (epochCount (fun n ↦ τ n ω) (x : ℝ) : ℝ) :=
    funext fun x ↦ seqCountingProcess_eq_epochCount (hτ ω) x
  rw [heq]
  exact hcont.comp NNReal.continuous_coe.continuousWithinAt (fun _ hx ↦ hx)

private lemma continuousWithinAt_integratedIntensity_nnreal {N r : ℝ → Ω → ℝ}
    (hr : IsStochasticIntensity ℱ μ N r) (ω : Ω) (s : ℝ≥0) :
    ContinuousWithinAt (fun x : ℝ≥0 ↦ integratedIntensity r (x : ℝ) ω) (Ici s) s := by
  have hIcc : IntegrableOn (fun v ↦ r v ω) (Icc 0 ((s + 1 : ℝ≥0) : ℝ)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hr.integrableOn_Ioc (by positivity) ω
  have hcont := ((intervalIntegral.continuousOn_primitive hIcc).congr fun x _ ↦
    integratedIntensity_apply r x ω).continuousWithinAt (x := (s : ℝ)) ⟨s.coe_nonneg, by simp⟩
  have hsub := hcont.mono (Icc_subset_Icc_left s.coe_nonneg)
  have hlim : Tendsto (fun x : ℝ≥0 ↦ (x : ℝ)) (𝓝[Ici s] s)
      (𝓝[Icc (s : ℝ) ((s + 1 : ℝ≥0) : ℝ)] (s : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by simp : (s : ℝ) < ((s + 1 : ℝ≥0) : ℝ))),
      self_mem_nhdsWithin] with x hx1 hx2
    exact ⟨hx2, hx1.le⟩
  exact hsub.tendsto.comp hlim

section ProbabilityBounds

variable [IsProbabilityMeasure μ]

private lemma stopped_compensatedCount_data {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    (hr : IsStochasticIntensity ℱ μ N r)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hN : ∀ t ≥ 0, ∀ ω, N t ω = seqCountingProcess τ t ω)
    {t : ℝ} (ht_pos : 0 < t) (K : ℕ) :
    let N' := seqCountingProcess τ
    let Λ := integratedIntensity r
    let σ := firstExceedTime N' Λ ((K : ℝ) + 1)
    let Mnn : ℝ≥0 → Ω → ℝ := fun u ω ↦ compensatedCount N' r (u : ℝ) ω
    let MK := stoppedProcess Mnn σ
    let t_nn : ℝ≥0 := ⟨t, ht_pos.le⟩
    let uK (ω : Ω) : ℝ := ((min (t_nn : WithTop ℝ≥0) (σ ω)).untopA : ℝ)
    Martingale MK (filtrationNNReal ℱ) μ ∧
    (∀ ω, MK 0 ω = 0) ∧
    (∀ (v : ℝ≥0) (ω : Ω), |MK v ω| ≤ 2 * ((K : ℝ) + 1) + 1) ∧
    (∀ (v : ℝ≥0), ∫ ω, MK v ω ∂μ = 0) ∧
    (∀ (g_nn : ℝ≥0), g_nn ≤ t_nn → ∀ (ω : Ω),
      ((min (g_nn : WithTop ℝ≥0) (σ ω)).untopA : ℝ) = min (g_nn : ℝ) (uK ω)) ∧
    (∫ ω, (MK t_nn ω) ^ 2 ∂μ = ∫ ω, Λ (uK ω) ω ∂μ) ∧
    (∫ ω, Λ (uK ω) ω ∂μ ≤ ∫ ω, Λ t ω ∂μ) ∧
    Integrable (fun ω ↦ Λ (uK ω) ω) μ := by
  intro N' Λ σ Mnn MK t_nn uK
  let K' : ℝ := (K : ℝ) + 1
  have hK' : 1 ≤ K' := by dsimp [K']; linarith
  have hM_eq (u : ℝ≥0) : Mnn u = compensatedCount N r (u : ℝ) := by
    ext ω; dsimp only [Mnn, N']; rw [compensatedCount_apply, compensatedCount_apply,
      hN (u : ℝ) u.coe_nonneg ω]
  have hM_mart : Martingale Mnn (filtrationNNReal ℱ) μ :=
    ⟨fun u ↦ (hM_eq u) ▸ hr.martingale_compensatedCount.stronglyAdapted (u : ℝ),
     fun u v huv ↦ by simp_rw [hM_eq]; exact hr.martingale_compensatedCount.condExp_ae_eq huv⟩
  have hM0 (ω : Ω) : Mnn 0 ω = 0 :=
    ae_zero_compensatedCount_of_pos hτ hτ0 (fun s _ ω' ↦ rfl) ω
  have hN'_mono (ω : Ω) : Monotone (fun s : ℝ≥0 ↦ N' (s : ℝ) ω) := fun a b hab ↦ by
    dsimp only [N']
    rw [seqCountingProcess_eq_epochCount (hτ ω) a, seqCountingProcess_eq_epochCount (hτ ω) b]
    exact_mod_cast epochCount_mono (hτ ω) hab
  have hΛ_mono (ω : Ω) : Monotone (fun s : ℝ≥0 ↦ Λ (s : ℝ) ω) := fun a b hab ↦
    setIntegral_mono_set (hr.integrableOn_Ioc b.coe_nonneg ω)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ hr.nonneg hv.1.le ω)
      (Eventually.of_forall (Ioc_subset_Ioc_right hab))
  have hN'_rc (ω : Ω) (s : ℝ≥0) :
      ContinuousWithinAt (fun x : ℝ≥0 ↦ N' (x : ℝ) ω) (Ici s) s :=
    continuousWithinAt_seqCountingProcess_nnreal hτ ω s
  have hΛ_rc (ω : Ω) (s : ℝ≥0) :
      ContinuousWithinAt (fun x : ℝ≥0 ↦ Λ (x : ℝ) ω) (Ici s) s :=
    continuousWithinAt_integratedIntensity_nnreal hr ω s
  have hM_rc (ω : Ω) (s : ℝ≥0) :
      ContinuousWithinAt (fun x : ℝ≥0 ↦ Mnn x ω) (Ici s) s := by
    have heq : (fun x : ℝ≥0 ↦ Mnn x ω) =
        (fun x : ℝ≥0 ↦ N' (x : ℝ) ω) - fun x : ℝ≥0 ↦ Λ (x : ℝ) ω := rfl
    rw [heq]; exact (hN'_rc ω s).sub (hΛ_rc ω s)
  have hN'_ad : ∀ s ≥ 0, StronglyMeasurable[ℱ s] (N' s) := by
    intro s hs
    have heq : N' s = N s := funext fun ω ↦ (hN s hs ω).symm
    rw [heq]; exact hr.stronglyAdapted_process s
  have hσ : IsStoppingTime (filtrationNNReal ℱ) σ :=
    isStoppingTime_firstExceedTime K' hN'_ad
      (fun s _ ↦ hr.stronglyAdapted_integratedIntensity s)
      (fun ω ↦ (hN'_mono ω).add (hΛ_mono ω))
      (fun ω s ↦ (hN'_rc ω s).add (hΛ_rc ω s))
  have hMK_mart : Martingale MK (filtrationNNReal ℱ) μ :=
    martingale_stoppedProcess_of_rc hM_mart hM_rc hσ
  have hMK0 (ω : Ω) : MK 0 ω = 0 := by
    have hmin0 : min (0 : WithTop ℝ≥0) (σ ω) = 0 := min_eq_left bot_le
    change Mnn (min (0 : WithTop ℝ≥0) (σ ω)).untopA ω = 0
    rw [hmin0]; exact hM0 ω
  have hMK_bdd (v : ℝ≥0) (ω : Ω) : |MK v ω| ≤ 2 * K' + 1 := by
    have hbd := stoppedProcess_firstExceedTime_bounds hτ hτ0 hr.1 hr.2.1 hK' v ω
    change |N' ((min (v : WithTop ℝ≥0) (σ ω)).untopA : ℝ) ω -
      Λ ((min (v : WithTop ℝ≥0) (σ ω)).untopA : ℝ) ω| ≤ 2 * K' + 1
    rw [abs_le]; constructor <;> linarith [hbd.2.2.1, hbd.2.2.2.1, hbd.2.2.2.2.1, hbd.2.2.2.2.2]
  have hMK_zero_mean (v : ℝ≥0) : ∫ ω, MK v ω ∂μ = 0 := by
    have hset := hMK_mart.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ v) (@MeasurableSet.univ Ω (ℱ 0))
    simp only [Measure.restrict_univ] at hset
    rw [← hset]
    exact integral_eq_zero_of_ae (ae_of_all μ hMK0)
  have hstop_uK (g_nn : ℝ≥0) (hle_t : g_nn ≤ t_nn) (ω : Ω) :
      ((min (g_nn : WithTop ℝ≥0) (σ ω)).untopA : ℝ) = min (g_nn : ℝ) (uK ω) := by
    have hne_u : min (t_nn : WithTop ℝ≥0) (σ ω) ≠ ⊤ :=
      (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top t_nn)).ne
    set u0 : ℝ≥0 := (min (t_nn : WithTop ℝ≥0) (σ ω)).untopA
    have hu0_coe : (u0 : WithTop ℝ≥0) = min (t_nn : WithTop ℝ≥0) (σ ω) :=
      le_antisymm ((WithTop.le_untopA_iff hne_u).mp le_rfl)
        ((WithTop.untopA_le_iff hne_u).mp le_rfl)
    have hmin_eq : min (g_nn : WithTop ℝ≥0) (σ ω) =
        ((min g_nn u0 : ℝ≥0) : WithTop ℝ≥0) := by
      rw [WithTop.coe_min, hu0_coe, ← min_assoc, min_eq_left (WithTop.coe_le_coe.mpr hle_t)]
    rw [hmin_eq, WithTop.untopA_eq_untop (WithTop.coe_ne_top), WithTop.untop_coe]
    rfl
  let grid_nn (n k : ℕ) : ℝ≥0 := ⟨(k : ℝ) * (2 : ℝ)⁻¹ ^ n * t, by positivity⟩
  have hgrid_le_t (n k : ℕ) (hk : k ≤ 2 ^ n) : grid_nn n k ≤ t_nn := by
    change (k : ℝ) * (2 : ℝ)⁻¹ ^ n * t ≤ t
    have hk_le : (k : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ 1 := by
      rw [inv_pow, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n), one_mul]
      exact_mod_cast hk
    exact mul_le_of_le_one_left ht_pos.le hk_le
  let Q (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (2 ^ n),
    (MK (grid_nn n (k + 1)) ω - MK (grid_nn n k) ω) ^ 2
  have hpart1 (n : ℕ) : ∫ ω, (MK t_nn ω) ^ 2 ∂μ = ∫ ω, Q n ω ∂μ := by
    have hs := (stopped_martingale_dyadic_transform_sq_le hMK_mart hMK0 ⟨2 * K' + 1, hMK_bdd⟩
      ht_pos.le (g := fun _ ↦ 1) (B := 1) (fun _ _ ↦ by norm_num) n).1
    have hint_inc (k : ℕ) :
        Integrable (fun ω ↦ (MK (grid_nn n (k + 1)) ω - MK (grid_nn n k) ω) ^ 2) μ := by
      have hb1 := (hMK_mart.stronglyMeasurable (grid_nn n (k + 1))).mono ((filtrationNNReal ℱ).le _)
      have hb0 := (hMK_mart.stronglyMeasurable (grid_nn n k)).mono ((filtrationNNReal ℱ).le _)
      have hm1 : MemLp (MK (grid_nn n (k + 1))) 2 μ :=
        (memLp_const (2 * K' + 1)).mono hb1.aestronglyMeasurable (ae_of_all μ fun ω ↦ by
          simpa [Real.norm_eq_abs] using (hMK_bdd (grid_nn n (k + 1)) ω).trans (le_abs_self _))
      have hm0 : MemLp (MK (grid_nn n k)) 2 μ :=
        (memLp_const (2 * K' + 1)).mono hb0.aestronglyMeasurable (ae_of_all μ fun ω ↦ by
          simpa [Real.norm_eq_abs] using (hMK_bdd (grid_nn n k) ω).trans (le_abs_self _))
      exact (hm1.sub hm0).integrable_sq
    dsimp only [Q]
    rw [hs, ← integral_finsetSum (Finset.range (2 ^ n)) (fun k _ ↦ hint_inc k)]
  have hQ_rew (n : ℕ) (ω : Ω) :
      Q n ω = ∑ k ∈ Finset.range (2 ^ n),
        ((N' (min ((k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
          Λ (min ((k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) -
         (N' (min ((k : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
          Λ (min ((k : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω)) ^ 2 := by
    dsimp only [Q]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
    have h1 := hstop_uK (grid_nn n (k + 1)) (hgrid_le_t n (k + 1) hk_lt) ω
    have h0 := hstop_uK (grid_nn n k) (hgrid_le_t n k hk_lt.le) ω
    change (Mnn (min (grid_nn n (k + 1) : WithTop ℝ≥0) (σ ω)).untopA ω -
      Mnn (min (grid_nn n k : WithTop ℝ≥0) (σ ω)).untopA ω) ^ 2 = _
    dsimp only [Mnn, Λ]
    rw [compensatedCount_apply, compensatedCount_apply, h1, h0]
    rfl
  have hQ_bd (n : ℕ) (ω : Ω) : ‖Q n ω‖ ≤ 2 * (K' + 1) ^ 2 + 2 * K' ^ 2 := by
    have hbd_u := stoppedProcess_firstExceedTime_bounds hτ hτ0 hr.1 hr.2.1 hK' t_nn ω
    have hqv := (counting_qv_tendsto_and_bound ω (hτ ω) (hτ0 ω) (fun s hs ↦ hr.nonneg hs ω)
      (fun s hs ↦ hr.integrableOn_Ioc hs ω) ht_pos hbd_u.1 hbd_u.2.1).1 n
    rw [hQ_rew n ω]
    have hnn : 0 ≤ ∑ k ∈ Finset.range (2 ^ n),
        ((N' (min ((k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
          Λ (min ((k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) -
         (N' (min ((k : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
          Λ (min ((k : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hNsq : (N' (uK ω) ω) ^ 2 ≤ (K' + 1) ^ 2 :=
      pow_le_pow_left₀ hbd_u.2.2.2.2.1 hbd_u.2.2.2.2.2 2
    have hΛsq : (Λ (uK ω) ω) ^ 2 ≤ K' ^ 2 :=
      pow_le_pow_left₀ hbd_u.2.2.1 hbd_u.2.2.2.1 2
    linarith
  have hQ_meas (n : ℕ) : AEStronglyMeasurable (Q n) μ := by
    have hQ_fn : Q n = ∑ k ∈ Finset.range (2 ^ n),
        fun ω ↦ (MK (grid_nn n (k + 1)) ω - MK (grid_nn n k) ω) ^ 2 := by
      ext ω; simp [Q]
    rw [hQ_fn]
    refine Finset.aestronglyMeasurable_sum (Finset.range (2 ^ n)) fun k _ ↦ ?_
    have hb1 : AEStronglyMeasurable (MK (grid_nn n (k + 1))) μ :=
      ((hMK_mart.stronglyMeasurable (grid_nn n (k + 1))).mono
        ((filtrationNNReal ℱ).le _)).aestronglyMeasurable
    have hb0 : AEStronglyMeasurable (MK (grid_nn n k)) μ :=
      ((hMK_mart.stronglyMeasurable (grid_nn n k)).mono
        ((filtrationNNReal ℱ).le _)).aestronglyMeasurable
    exact (hb1.sub hb0).pow 2
  have hQ_lim (ω : Ω) : Tendsto (fun n ↦ Q n ω) atTop (𝓝 (N' (uK ω) ω)) := by
    have hbd_u := stoppedProcess_firstExceedTime_bounds hτ hτ0 hr.1 hr.2.1 hK' t_nn ω
    have htend := (counting_qv_tendsto_and_bound ω (hτ ω) (hτ0 ω)
      (fun s hs ↦ hr.nonneg hs ω) (fun s hs ↦ hr.integrableOn_Ioc hs ω)
      ht_pos hbd_u.1 hbd_u.2.1).2
    exact htend.congr fun n ↦ (hQ_rew n ω).symm
  have hN_uK_meas : AEStronglyMeasurable (fun ω ↦ N' (uK ω) ω) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hQ_meas (ae_of_all μ hQ_lim)
  have hN_uK_int : Integrable (fun ω ↦ N' (uK ω) ω) μ := by
    have hb_N (ω : Ω) : ‖N' (uK ω) ω‖ ≤ K' + 1 := by
      have hbd_u := stoppedProcess_firstExceedTime_bounds hτ hτ0 hr.1 hr.2.1 hK' t_nn ω
      rw [Real.norm_eq_abs, abs_of_nonneg hbd_u.2.2.2.2.1]
      exact hbd_u.2.2.2.2.2
    exact Integrable.of_bound hN_uK_meas (K' + 1) (ae_of_all μ hb_N)
  have hQ_int_tend : Tendsto (fun n ↦ ∫ ω, Q n ω ∂μ) atTop (𝓝 (∫ ω, N' (uK ω) ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (K' + 1) ^ 2 + 2 * K' ^ 2)
      hQ_meas (integrable_const _) (fun n ↦ ae_of_all μ (hQ_bd n)) (ae_of_all μ hQ_lim)
  have hsq_eq_N : ∫ ω, (MK t_nn ω) ^ 2 ∂μ = ∫ ω, N' (uK ω) ω ∂μ :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ hpart1 n) hQ_int_tend
  have hΛ_uK_int : Integrable (fun ω ↦ Λ (uK ω) ω) μ := by
    have heq : (fun ω ↦ Λ (uK ω) ω) = fun ω ↦ N' (uK ω) ω - MK t_nn ω := by
      ext ω; change Λ (uK ω) ω = N' (uK ω) ω - (N' (uK ω) ω - Λ (uK ω) ω); ring
    rw [heq]; exact hN_uK_int.sub (hMK_mart.integrable t_nn)
  have hN_eq_Λ : ∫ ω, N' (uK ω) ω ∂μ = ∫ ω, Λ (uK ω) ω ∂μ := by
    have hsub : ∫ ω, (N' (uK ω) ω - Λ (uK ω) ω) ∂μ = 0 := hMK_zero_mean t_nn
    linarith [integral_sub hN_uK_int hΛ_uK_int]
  have hΛ_le : ∫ ω, Λ (uK ω) ω ∂μ ≤ ∫ ω, Λ t ω ∂μ := by
    refine integral_mono hΛ_uK_int (hr.integrable_integratedIntensity t) fun ω ↦ ?_
    have hbd_u := stoppedProcess_firstExceedTime_bounds hτ hτ0 hr.1 hr.2.1 hK' t_nn ω
    exact setIntegral_mono_set (hr.integrableOn_Ioc ht_pos.le ω)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ hr.nonneg hv.1.le ω)
      (Eventually.of_forall (Ioc_subset_Ioc_right hbd_u.2.1))
  exact ⟨hMK_mart, hMK0, hMK_bdd, hMK_zero_mean, hstop_uK, hsq_eq_N.trans hN_eq_Λ, hΛ_le,
    hΛ_uK_int⟩

/-- Core `L²` Stieltjes bound for continuous deterministic weights `g` against `d(N - Λ)` when
`IsStochasticIntensity ℱ μ N r` and `N = seqCountingProcess τ` with `0 < τ 0 ω`:
`martingaleStieltjesIntegral g τ r t ∈ L²(μ)`, mean zero, and
`𝔼[(∫_{(0,t]} g d(N-Λ))²] ≤ B² * 𝔼[Λ_t]`. -/
theorem martingaleStieltjesIntegral_L2_and_mean_zero {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    (hr : IsStochasticIntensity ℱ μ N r)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hN : ∀ t ≥ 0, ∀ ω, N t ω = seqCountingProcess τ t ω)
    {g : ℝ → ℝ} {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_bdd : ∀ u ∈ Icc 0 t, |g u| ≤ B) :
    MemLp (martingaleStieltjesIntegral g τ r t) 2 μ ∧
    ∫ ω, martingaleStieltjesIntegral g τ r t ω ∂μ = 0 ∧
    ∫ ω, (martingaleStieltjesIntegral g τ r t ω) ^ 2 ∂μ ≤
      B ^ 2 * ∫ ω, integratedIntensity r t ω ∂μ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hzero : martingaleStieltjesIntegral g τ r 0 = fun _ ↦ 0 := by
      ext ω
      rw [martingaleStieltjesIntegral_apply, countingStieltjesIntegral_eq_sum_epochCount _ (hτ ω)
          (hτ0 ω) 0,
        epochCount_zero_of_pos (hτ ω) (hτ0 ω), Finset.range_zero, Finset.sum_empty,
        intensityWeightedIntegral_apply, Ioc_self, setIntegral_empty, sub_zero]
    rw [hzero]
    refine ⟨memLp_const 0, by simp, ?_⟩
    have hΛ0 : integratedIntensity r 0 = fun _ ↦ 0 := funext fun ω ↦ integratedIntensity_zero r ω
    rw [hΛ0]; simp
  · let N' := seqCountingProcess τ
    let Λ := integratedIntensity r
    let t_nn : ℝ≥0 := ⟨t, ht_pos.le⟩
    have hN'_mono_real (ω : Ω) : Monotone (fun s : ℝ ↦ N' s ω) := fun a b hab ↦ by
      dsimp only [N']
      rw [seqCountingProcess_eq_epochCount (hτ ω) a, seqCountingProcess_eq_epochCount (hτ ω) b]
      exact_mod_cast epochCount_mono (hτ ω) hab
    have hΛ_mono_real (ω : Ω) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Λ a ω ≤ Λ b ω :=
      setIntegral_mono_set (hr.integrableOn_Ioc (ha.trans hab) ω)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ hr.nonneg hv.1.le ω)
        (Eventually.of_forall (Ioc_subset_Ioc_right hab))
    have hN'_mono (ω : Ω) : Monotone (fun s : ℝ≥0 ↦ N' (s : ℝ) ω) := fun _ _ hab ↦
      hN'_mono_real ω hab
    have hΛ_mono (ω : Ω) : Monotone (fun s : ℝ≥0 ↦ Λ (s : ℝ) ω) := fun a b hab ↦
      hΛ_mono_real ω a.coe_nonneg hab
    have h_step_K (K : ℕ) :
        let σ := firstExceedTime N' Λ ((K : ℝ) + 1)
        let uK (ω : Ω) : ℝ := ((min (t_nn : WithTop ℝ≥0) (σ ω)).untopA : ℝ)
        let IK (ω : Ω) : ℝ := martingaleStieltjesIntegral g τ r (uK ω) ω
        Measurable IK ∧ (∀ ω, |IK ω| ≤ B * (2 * ((K : ℝ) + 1) + 1)) ∧
        ∫ ω, IK ω ∂μ = 0 ∧ ∫ ω, (IK ω) ^ 2 ∂μ ≤ B ^ 2 * ∫ ω, Λ t ω ∂μ := by
      intro σ uK IK
      let K' : ℝ := (K : ℝ) + 1
      have hK' : 1 ≤ K' := by dsimp [K']; linarith
      obtain ⟨hMK_mart, hMK0, hMK_bdd, hMK_zero_mean, hstop_uK, hMK_sq_eq, hΛ_le, _⟩ :=
        stopped_compensatedCount_data hr hτ hτ0 hN ht_pos K
      let MK := stoppedProcess (fun (u : ℝ≥0) ω ↦ compensatedCount N' r (u : ℝ) ω) σ
      have hMK_sq_le : ∫ ω, (MK t_nn ω) ^ 2 ∂μ ≤ ∫ ω, Λ t ω ∂μ := hMK_sq_eq ▸ hΛ_le
      let grid_nn (n k : ℕ) : ℝ≥0 := ⟨(k : ℝ) * (2 : ℝ)⁻¹ ^ n * t, by positivity⟩
      have hgrid_le_t (n k : ℕ) (hk : k ≤ 2 ^ n) : grid_nn n k ≤ t_nn := by
        change (k : ℝ) * (2 : ℝ)⁻¹ ^ n * t ≤ t
        have hk_le : (k : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ 1 := by
          rw [inv_pow, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n), one_mul]
          exact_mod_cast hk
        exact mul_le_of_le_one_left ht_pos.le hk_le
      let S (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (2 ^ n),
        g (grid_nn n k : ℝ) * (MK (grid_nn n (k + 1)) ω - MK (grid_nn n k) ω)
      have hS_meas (n : ℕ) : Measurable (S n) := by
        refine Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ?_
        have h1 := ((hMK_mart.stronglyMeasurable (grid_nn n (k + 1))).mono
          ((filtrationNNReal ℱ).le _)).measurable
        have h0 := ((hMK_mart.stronglyMeasurable (grid_nn n k)).mono
          ((filtrationNNReal ℱ).le _)).measurable
        exact h1.sub h0
      have hS_mean (n : ℕ) : ∫ ω, S n ω ∂μ = 0 := by
        dsimp only [S]
        rw [integral_finsetSum (Finset.range (2 ^ n))
          (f := fun k ω ↦ g (grid_nn n k : ℝ) * (MK (grid_nn n (k + 1)) ω - MK (grid_nn n k) ω))
          fun k _ ↦ ((hMK_mart.integrable (grid_nn n (k + 1))).sub
            (hMK_mart.integrable (grid_nn n k))).const_mul _]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [integral_const_mul, integral_sub (hMK_mart.integrable _) (hMK_mart.integrable _),
          hMK_zero_mean _, hMK_zero_mean _, sub_self, mul_zero]
      have hS_L2 (n : ℕ) : ∫ ω, (S n ω) ^ 2 ∂μ ≤ B ^ 2 * ∫ ω, Λ t ω ∂μ :=
        (stopped_martingale_dyadic_transform_sq_le hMK_mart hMK0 ⟨2 * K' + 1, hMK_bdd⟩
          ht_pos.le hg_bdd n).2.trans (mul_le_mul_of_nonneg_left hMK_sq_le (sq_nonneg B))
      have hS_bd (n : ℕ) (ω : Ω) : |S n ω| ≤ B * (2 * K' + 1) := by
        have hbd_u := stoppedProcess_firstExceedTime_bounds hτ hτ0 hr.1 hr.2.1 hK' t_nn ω
        have hsum_abs : |S n ω| ≤ ∑ k ∈ Finset.range (2 ^ n),
            |g (grid_nn n k : ℝ)| * |MK (grid_nn n (k + 1)) ω - MK (grid_nn n k) ω| := by
          dsimp only [S]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ (abs_mul _ _).le)
        have hterm_le : ∑ k ∈ Finset.range (2 ^ n),
            |g (grid_nn n k : ℝ)| * |MK (grid_nn n (k + 1)) ω - MK (grid_nn n k) ω| ≤
            B * ∑ k ∈ Finset.range (2 ^ n),
              ((N' (min ((k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
                N' (min ((k : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) +
               (Λ (min ((k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
                Λ (min ((k : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
          have hk_mem : (grid_nn n k : ℝ) ∈ Icc 0 t :=
            ⟨(grid_nn n k).coe_nonneg, NNReal.coe_le_coe.mpr (hgrid_le_t n k hk_lt.le)⟩
          have hg_le := hg_bdd _ hk_mem
          have h1 : ((min (grid_nn n (k + 1) : WithTop ℝ≥0) (σ ω)).untopA : ℝ) =
              min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω) :=
            hstop_uK (grid_nn n (k + 1)) (hgrid_le_t n (k + 1) hk_lt) ω
          have h0 : ((min (grid_nn n k : WithTop ℝ≥0) (σ ω)).untopA : ℝ) =
              min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω) :=
            hstop_uK (grid_nn n k) (hgrid_le_t n k hk_lt.le) ω
          have hinc_rew : MK (grid_nn n (k + 1)) ω - MK (grid_nn n k) ω =
              (N' (min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
               N' (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) -
              (Λ (min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
               Λ (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) := by
            change (N' ((min (grid_nn n (k + 1) : WithTop ℝ≥0) (σ ω)).untopA : ℝ) ω -
              Λ ((min (grid_nn n (k + 1) : WithTop ℝ≥0) (σ ω)).untopA : ℝ) ω) -
              (N' ((min (grid_nn n k : WithTop ℝ≥0) (σ ω)).untopA : ℝ) ω -
              Λ ((min (grid_nn n k : WithTop ℝ≥0) (σ ω)).untopA : ℝ) ω) = _
            rw [h1, h0]; ring
          have hle_grid : (k : ℝ) * (2 : ℝ)⁻¹ ^ n * t ≤ (k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t := by
            have : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
            gcongr
          have hmin_le := min_le_min_right (uK ω) hle_grid
          have hdN_nn : 0 ≤ N' (min ((k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
              N' (min ((k : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω :=
            sub_nonneg.mpr (hN'_mono_real ω hmin_le)
          have hdΛ_nn : 0 ≤ Λ (min ((k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
              Λ (min ((k : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω :=
            sub_nonneg.mpr (hΛ_mono_real ω (le_min (by positivity) hbd_u.1) hmin_le)
          have habs_diff : |MK (grid_nn n (k + 1)) ω - MK (grid_nn n k) ω| ≤
              (N' (min ((k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
                N' (min ((k : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) +
              (Λ (min ((k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
                Λ (min ((k : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) := by
            rw [hinc_rew, abs_le]; constructor <;> linarith
          calc |g (grid_nn n k : ℝ)| * |MK (grid_nn n (k + 1)) ω - MK (grid_nn n k) ω|
              ≤ B * |MK (grid_nn n (k + 1)) ω - MK (grid_nn n k) ω| :=
                mul_le_mul_of_nonneg_right hg_le (abs_nonneg _)
            _ ≤ B * _ := mul_le_mul_of_nonneg_left habs_diff hB
        have htelN : ∑ k ∈ Finset.range (2 ^ n),
            (N' (min ((k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
              N' (min ((k : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) = N' (uK ω) ω := by
          have htel := Finset.sum_range_sub
            (fun k ↦ N' (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) (2 ^ n)
          have h0_eq : (0 : ℝ) * (2 : ℝ)⁻¹ ^ n * t = 0 := by simp
          have hE_eq : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t = t := by
            rw [inv_pow, Nat.cast_pow, Nat.cast_ofNat,
              mul_inv_cancel₀ (pow_ne_zero n (two_ne_zero' ℝ)), one_mul]
          have hN0 : N' 0 ω = 0 := by
            dsimp only [N']; rw [seqCountingProcess_eq_epochCount (hτ ω) 0,
              epochCount_zero_of_pos (hτ ω) (hτ0 ω), Nat.cast_zero]
          have hu_le_t : uK ω ≤ t := hbd_u.2.1
          have hu_nn : 0 ≤ uK ω := hbd_u.1
          change (∑ k ∈ Finset.range (2 ^ n),
              (N' (min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
                N' (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω)) = N' (uK ω) ω
          rw [htel, Nat.cast_zero, h0_eq, hE_eq, min_eq_left hu_nn, min_eq_right hu_le_t,
            hN0, sub_zero]
        have htelΛ : ∑ k ∈ Finset.range (2 ^ n),
            (Λ (min ((k + 1 : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
              Λ (min ((k : ℕ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) = Λ (uK ω) ω := by
          have htel := Finset.sum_range_sub
            (fun k ↦ Λ (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) (2 ^ n)
          have h0_eq : (0 : ℝ) * (2 : ℝ)⁻¹ ^ n * t = 0 := by simp
          have hE_eq : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t = t := by
            rw [inv_pow, Nat.cast_pow, Nat.cast_ofNat,
              mul_inv_cancel₀ (pow_ne_zero n (two_ne_zero' ℝ)), one_mul]
          have hΛ0 : Λ 0 ω = 0 := integratedIntensity_zero r ω
          have hu_le_t : uK ω ≤ t := hbd_u.2.1
          have hu_nn : 0 ≤ uK ω := hbd_u.1
          change (∑ k ∈ Finset.range (2 ^ n),
              (Λ (min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
                Λ (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω)) = Λ (uK ω) ω
          rw [htel, Nat.cast_zero, h0_eq, hE_eq, min_eq_left hu_nn, min_eq_right hu_le_t,
            hΛ0, sub_zero]
        simp_rw [Finset.sum_add_distrib] at hterm_le
        rw [htelN, htelΛ] at hterm_le
        exact (hsum_abs.trans hterm_le).trans
          (mul_le_mul_of_nonneg_left (by linarith [hbd_u.2.2.2.1, hbd_u.2.2.2.2.2]) hB)
      have hS_lim (ω : Ω) : Tendsto (fun n ↦ S n ω) atTop (𝓝 (IK ω)) := by
        have hbd_u := stoppedProcess_firstExceedTime_bounds hτ hτ0 hr.1 hr.2.1 hK' t_nn ω
        have hS_split (n : ℕ) : S n ω =
            (∑ k ∈ Finset.range (2 ^ n), g ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) *
              (N' (min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
               N' (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω)) -
            (∑ k ∈ Finset.range (2 ^ n), g ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) *
              ∫ s in Ioc (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω))
                (min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)), r s ω) := by
          dsimp only [S]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
          have h1 : ((min (grid_nn n (k + 1) : WithTop ℝ≥0) (σ ω)).untopA : ℝ) =
              min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω) :=
            hstop_uK (grid_nn n (k + 1)) (hgrid_le_t n (k + 1) hk_lt) ω
          have h0 : ((min (grid_nn n k : WithTop ℝ≥0) (σ ω)).untopA : ℝ) =
              min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω) :=
            hstop_uK (grid_nn n k) (hgrid_le_t n k hk_lt.le) ω
          have hg_coe : (grid_nn n k : ℝ) = (k : ℝ) * (2 : ℝ)⁻¹ ^ n * t := rfl
          have hle_m : min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω) ≤
              min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω) := by
            refine min_le_min_right _ ?_
            have : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
            gcongr
          have hIoc : Λ (min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
              Λ (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω =
              ∫ s in Ioc (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω))
                (min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)), r s ω :=
            integratedIntensity_sub_eq_setIntegral_Ioc
              (le_min (by positivity) hbd_u.1) hle_m
              ((hr.integrableOn_Ioc ht_pos.le ω).mono_set
                (Ioc_subset_Ioc_right ((min_le_right _ _).trans hbd_u.2.1)))
          change g (grid_nn n k : ℝ) *
            ((N' ((min (grid_nn n (k + 1) : WithTop ℝ≥0) (σ ω)).untopA : ℝ) ω -
              Λ ((min (grid_nn n (k + 1) : WithTop ℝ≥0) (σ ω)).untopA : ℝ) ω) -
             (N' ((min (grid_nn n k : WithTop ℝ≥0) (σ ω)).untopA : ℝ) ω -
              Λ ((min (grid_nn n k : WithTop ℝ≥0) (σ ω)).untopA : ℝ) ω)) = _
          rw [hg_coe, h1, h0]
          have hsub : (N' (min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
              Λ (min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) -
             (N' (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
              Λ (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) =
            (N' (min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
              N' (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) -
            (Λ (min (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω -
              Λ (min ((k : ℝ) * (2 : ℝ)⁻¹ ^ n * t) (uK ω)) ω) := by ring
          rw [hsub, hIoc]; ring
        simp_rw [hS_split]
        have hN_lim := counting_dyadic_sum_tendsto ω hg_cont (hτ ω) (hτ0 ω) ht_pos (uK ω) hbd_u.2.1
        have hΛ_lim := intensity_dyadic_sum_tendsto hg_cont (hr.integrableOn_Ioc ht_pos.le ω)
          ht_pos (uK ω) hbd_u.2.1
        exact hN_lim.sub hΛ_lim
      have hIK_meas : Measurable IK :=
        measurable_of_tendsto_metrizable' atTop hS_meas (tendsto_pi_nhds.mpr hS_lim)
      have hIK_bd (ω : Ω) : |IK ω| ≤ B * (2 * K' + 1) := by
        have h_abs : Tendsto (fun n ↦ |S n ω|) atTop (𝓝 |IK ω|) :=
          continuous_abs.continuousAt.tendsto.comp (hS_lim ω)
        exact le_of_tendsto h_abs (Eventually.of_forall fun n ↦ hS_bd n ω)
      have hIK_mean : ∫ ω, IK ω ∂μ = 0 := by
        have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ B * (2 * K' + 1))
          (fun n ↦ (hS_meas n).aestronglyMeasurable) (integrable_const _)
          (fun n ↦ ae_of_all μ fun ω ↦ by simpa [Real.norm_eq_abs] using hS_bd n ω)
          (ae_of_all μ hS_lim)
        exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hS_mean n).symm)
      have hIK_L2 : ∫ ω, (IK ω) ^ 2 ∂μ ≤ B ^ 2 * ∫ ω, Λ t ω ∂μ := by
        have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ (B * (2 * K' + 1)) ^ 2)
          (fun n ↦ ((hS_meas n).pow_const 2).aestronglyMeasurable) (integrable_const _)
          (fun n ↦ ae_of_all μ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd n ω) 2)
          (ae_of_all μ fun ω ↦ (continuous_pow 2).continuousAt.tendsto.comp (hS_lim ω))
        exact le_of_tendsto hlim (Eventually.of_forall hS_L2)
      exact ⟨hIK_meas, hIK_bd, hIK_mean, hIK_L2⟩
    let uK_fn (K : ℕ) (ω : Ω) : ℝ :=
      ((min (t_nn : WithTop ℝ≥0) (firstExceedTime N' Λ ((K : ℝ) + 1) ω)).untopA : ℝ)
    let IK_fn (K : ℕ) (ω : Ω) : ℝ := martingaleStieltjesIntegral g τ r (uK_fn K ω) ω
    let I_fun (ω : Ω) : ℝ := martingaleStieltjesIntegral g τ r t ω
    have hIK_lim (ω : Ω) : Tendsto (fun K ↦ IK_fn K ω) atTop (𝓝 (I_fun ω)) := by
      let K₀ : ℕ := Nat.floor (N' t ω + Λ t ω)
      refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ ?_
      have hlt_K : N' t ω + Λ t ω < (K : ℝ) + 1 := by
        have h1 : N' t ω + Λ t ω < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
        linarith
      have hnot_le : ¬ firstExceedTime N' Λ ((K : ℝ) + 1) ω ≤ (t_nn : WithTop ℝ≥0) := by
        rw [firstExceedTime_le_iff ((K : ℝ) + 1) (fun ω' ↦ (hN'_mono ω').add (hΛ_mono ω'))
          (fun ω' s ↦ (continuousWithinAt_seqCountingProcess_nnreal hτ ω' s).add
            (continuousWithinAt_integratedIntensity_nnreal hr ω' s))]
        exact hlt_K.not_ge
      have hmin_eq : min (t_nn : WithTop ℝ≥0) (firstExceedTime N' Λ ((K : ℝ) + 1) ω) =
          (t_nn : WithTop ℝ≥0) := min_eq_left (not_le.mp hnot_le).le
      have hu_eq : uK_fn K ω = t := by
        dsimp only [uK_fn]; rw [hmin_eq, WithTop.untopA_eq_untop (WithTop.coe_ne_top),
          WithTop.untop_coe]; rfl
      dsimp only [IK_fn, I_fun]; rw [hu_eq]
    have hI_meas : Measurable I_fun :=
      measurable_of_tendsto_metrizable' atTop (fun K ↦ (h_step_K K).1)
        (tendsto_pi_nhds.mpr hIK_lim)
    have hIK_dom (K : ℕ) (ω : Ω) : ‖IK_fn K ω‖ ≤ B * (N' t ω + Λ t ω) := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ K by positivity]
      have hbd := stoppedProcess_firstExceedTime_bounds hτ hτ0 hr.1 hr.2.1 hK1 t_nn ω
      change |countingStieltjesIntegral g τ (uK_fn K ω) ω -
          intensityWeightedIntegral g r (uK_fn K ω) ω| ≤ B * (N' t ω + Λ t ω)
      have hc_bd : |countingStieltjesIntegral g τ (uK_fn K ω) ω| ≤ B * N' t ω := by
        rw [countingStieltjesIntegral_eq_sum_epochCount g (hτ ω) (hτ0 ω) (uK_fn K ω)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∑ j ∈ Finset.range (epochCount (fun n ↦ τ n ω) (uK_fn K ω)), |g (τ j ω)| ≤
            ∑ _ ∈ Finset.range (epochCount (fun n ↦ τ n ω) (uK_fn K ω)), B := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hpos : 0 < τ j ω := (hτ0 ω).trans_le ((hτ ω).strictMono.monotone (Nat.zero_le j))
          have hle : τ j ω ≤ t :=
            ((add_one_le_epochCount_iff (hτ ω) j _).mp (Finset.mem_range.mp hj)).trans hbd.2.1
          exact hg_bdd _ ⟨hpos.le, hle⟩
        refine hterm.trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        have hN_le : (epochCount (fun n ↦ τ n ω) (uK_fn K ω) : ℝ) ≤ N' t ω := by
          rw [← seqCountingProcess_eq_epochCount (hτ ω) (uK_fn K ω)]
          exact hN'_mono_real ω hbd.2.1
        exact mul_le_mul_of_nonneg_left hN_le hB
      have hi_bd : |intensityWeightedIntegral g r (uK_fn K ω) ω| ≤ B * Λ t ω := by
        rw [intensityWeightedIntegral_apply, ← Real.norm_eq_abs]
        have hint_u : IntegrableOn (fun v ↦ g v * r v ω) (Ioc 0 (uK_fn K ω)) := by
          have hr_u : IntegrableOn (fun v ↦ r v ω) (Ioc 0 (uK_fn K ω)) :=
            (hr.integrableOn_Ioc ht_pos.le ω).mono_set (Ioc_subset_Ioc_right hbd.2.1)
          refine hr_u.bdd_mul (c := B) ((hg_cont.mono (Ioc_subset_Icc_self.trans
            (Icc_subset_Icc_right hbd.2.1))).aestronglyMeasurable measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          simpa [Real.norm_eq_abs] using hg_bdd v ⟨hv.1.le, hv.2.trans hbd.2.1⟩
        refine (norm_integral_le_integral_norm _).trans ?_
        have hmono_int : ∫ v in Ioc 0 (uK_fn K ω), ‖g v * r v ω‖ ≤
            ∫ v in Ioc 0 (uK_fn K ω), B * r v ω := by
          refine setIntegral_mono_on hint_u.norm
            ((hr.integrableOn_Ioc ht_pos.le ω).mono_set
              (Ioc_subset_Ioc_right hbd.2.1) |>.const_mul B)
            measurableSet_Ioc fun v hv ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr.nonneg hv.1.le ω)]
          exact mul_le_mul_of_nonneg_right (hg_bdd v ⟨hv.1.le, hv.2.trans hbd.2.1⟩)
            (hr.nonneg hv.1.le ω)
        refine hmono_int.trans ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hΛ_mono_real ω hbd.1 hbd.2.1) hB
      exact (abs_sub _ _).trans (by linarith)
    have hdom_int : Integrable (fun ω ↦ B * (N' t ω + Λ t ω)) μ := by
      have hNt : N' t = N t := funext fun ω ↦ (hN t ht_pos.le ω).symm
      rw [hNt]
      exact ((hr.integrable_process t).add (hr.integrable_integratedIntensity t)).const_mul B
    have hI_mean : ∫ ω, I_fun ω ∂μ = 0 := by
      have hlim := tendsto_integral_of_dominated_convergence (fun ω ↦ B * (N' t ω + Λ t ω))
        (fun K ↦ (h_step_K K).1.aestronglyMeasurable) hdom_int
        (fun K ↦ ae_of_all μ (hIK_dom K)) (ae_of_all μ hIK_lim)
      exact tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr fun K ↦ (h_step_K K).2.2.1.symm)
    let F (K : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((IK_fn K ω) ^ 2)
    let F_lim (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((I_fun ω) ^ 2)
    have hF_meas (K : ℕ) : Measurable (F K) :=
      ENNReal.measurable_ofReal.comp ((h_step_K K).1.pow_const 2)
    have hF_lim_pt (ω : Ω) : Tendsto (fun K ↦ F K ω) atTop (𝓝 (F_lim ω)) :=
      (ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp (hIK_lim ω)
    have hF_lim_eq (ω : Ω) : F_lim ω = liminf (fun K ↦ F K ω) atTop :=
      (hF_lim_pt ω).liminf_eq.symm
    have hF_int_le (K : ℕ) : ∫⁻ ω, F K ω ∂μ ≤ ENNReal.ofReal (B ^ 2 * ∫ ω, Λ t ω ∂μ) := by
      have hIK2_int : Integrable (fun ω ↦ (IK_fn K ω) ^ 2) μ := by
        refine Integrable.of_bound ((h_step_K K).1.pow_const 2).aestronglyMeasurable
          ((B * (2 * ((K : ℝ) + 1) + 1)) ^ 2) (ae_of_all μ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((h_step_K K).2.1 ω) 2
      rw [← ofReal_integral_eq_lintegral_ofReal hIK2_int (ae_of_all μ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (h_step_K K).2.2.2
    have hfatou : ∫⁻ ω, F_lim ω ∂μ ≤ ENNReal.ofReal (B ^ 2 * ∫ ω, Λ t ω ∂μ) := by
      simp_rw [hF_lim_eq]
      exact (lintegral_liminf_le hF_meas).trans
        ((liminf_le_liminf (Eventually.of_forall hF_int_le)).trans_eq (liminf_const _))
    have hI2_int : Integrable (fun ω ↦ (I_fun ω) ^ 2) μ := by
      refine ⟨(hI_meas.pow_const 2).aestronglyMeasurable, ?_⟩
      change ∫⁻ ω, ‖(I_fun ω) ^ 2‖ₑ ∂μ < ∞
      have heq : (fun ω ↦ ‖(I_fun ω) ^ 2‖ₑ) = F_lim := by
        ext ω; exact Real.eNorm_eq_ofReal (sq_nonneg _)
      rw [heq]; exact hfatou.trans_lt ENNReal.ofReal_lt_top
    have hI_L2 : MemLp I_fun 2 μ :=
      (memLp_two_iff_integrable_sq hI_meas.aestronglyMeasurable).mpr hI2_int
    have hI_sq_le : ∫ ω, (I_fun ω) ^ 2 ∂μ ≤ B ^ 2 * ∫ ω, Λ t ω ∂μ := by
      have hΛ_nn : 0 ≤ B ^ 2 * ∫ ω, Λ t ω ∂μ :=
        mul_nonneg (sq_nonneg B) (integral_nonneg fun ω ↦
          setIntegral_nonneg measurableSet_Ioc fun v hv ↦ hr.nonneg hv.1.le ω)
      rw [← ENNReal.ofReal_le_ofReal_iff hΛ_nn,
        ofReal_integral_eq_lintegral_ofReal hI2_int (ae_of_all μ fun _ ↦ sq_nonneg _)]
      exact hfatou
    exact ⟨hI_L2, hI_mean, hI_sq_le⟩

/-- `L²`-membership of `martingaleStieltjesIntegral g τ r t` under `IsStochasticIntensity`. -/
theorem memLp_two_martingaleStieltjesIntegral {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    (hr : IsStochasticIntensity ℱ μ N r)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hN : ∀ t ≥ 0, ∀ ω, N t ω = seqCountingProcess τ t ω)
    {g : ℝ → ℝ} {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_bdd : ∀ u ∈ Icc 0 t, |g u| ≤ B) :
    MemLp (martingaleStieltjesIntegral g τ r t) 2 μ :=
  (martingaleStieltjesIntegral_L2_and_mean_zero hr hτ hτ0 hN ht hB hg_cont hg_bdd).1

/-- Zero expectation of `martingaleStieltjesIntegral g τ r t` under `IsStochasticIntensity`. -/
theorem integral_martingaleStieltjesIntegral_eq_zero {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    (hr : IsStochasticIntensity ℱ μ N r)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hN : ∀ t ≥ 0, ∀ ω, N t ω = seqCountingProcess τ t ω)
    {g : ℝ → ℝ} {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_bdd : ∀ u ∈ Icc 0 t, |g u| ≤ B) :
    ∫ ω, martingaleStieltjesIntegral g τ r t ω ∂μ = 0 :=
  (martingaleStieltjesIntegral_L2_and_mean_zero hr hτ hτ0 hN ht hB hg_cont hg_bdd).2.1

/-- Second-moment upper bound `𝔼[(∫_{(0, t]} g d(N - Λ))²] ≤ B² * 𝔼[Λ_t]`. -/
theorem integral_sq_martingaleStieltjesIntegral_le {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    (hr : IsStochasticIntensity ℱ μ N r)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hN : ∀ t ≥ 0, ∀ ω, N t ω = seqCountingProcess τ t ω)
    {g : ℝ → ℝ} {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_bdd : ∀ u ∈ Icc 0 t, |g u| ≤ B) :
    ∫ ω, (martingaleStieltjesIntegral g τ r t ω) ^ 2 ∂μ ≤
      B ^ 2 * ∫ ω, integratedIntensity r t ω ∂μ :=
  (martingaleStieltjesIntegral_L2_and_mean_zero hr hτ hτ0 hN ht hB hg_cont hg_bdd).2.2

/-- Square integrability and `L²` upper bound `𝔼[(N_t - Λ_t)²] ≤ 𝔼[Λ_t]` for the compensated
counting martingale (`main.tex` Appendix A.1). -/
theorem memLp_two_compensatedCount_and_integral_sq_le {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    (hr : IsStochasticIntensity ℱ μ N r)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hN : ∀ t ≥ 0, ∀ ω, N t ω = seqCountingProcess τ t ω) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (compensatedCount N r t) 2 μ ∧
      ∫ ω, (compensatedCount N r t ω) ^ 2 ∂μ ≤ ∫ ω, integratedIntensity r t ω ∂μ := by
  have hmain := martingaleStieltjesIntegral_L2_and_mean_zero hr hτ hτ0 hN ht zero_le_one
    (g := fun _ ↦ 1) continuousOn_const fun _ _ ↦ by norm_num
  have heq : martingaleStieltjesIntegral (fun _ ↦ 1) τ r t = compensatedCount N r t :=
    funext fun ω ↦ martingaleStieltjesIntegral_one_eq hτ hτ0 hN ht ω
  rw [heq, one_pow, one_mul] at hmain
  exact ⟨hmain.1, hmain.2.2⟩

/-- Exact compensated counting-martingale `L²` isometry `𝔼[(N_t - Λ_t)²] = 𝔼[Λ_t]` whenever the
integrated intensity `Λ_t ∈ L²(μ)` (`main.tex` lines 1534, 1653). -/
theorem integral_sq_compensatedCount_eq_of_memLp_two {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    (hr : IsStochasticIntensity ℱ μ N r)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hN : ∀ t ≥ 0, ∀ ω, N t ω = seqCountingProcess τ t ω) {t : ℝ} (ht : 0 ≤ t)
    (hΛ_L2 : MemLp (integratedIntensity r t) 2 μ) :
    ∫ ω, (compensatedCount N r t ω) ^ 2 ∂μ = ∫ ω, integratedIntensity r t ω ∂μ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hM0 : compensatedCount N r 0 = fun _ ↦ 0 :=
      funext fun ω ↦ ae_zero_compensatedCount_of_pos hτ hτ0 hN ω
    have hΛ0 : integratedIntensity r 0 = fun _ ↦ 0 :=
      funext fun ω ↦ integratedIntensity_zero r ω
    rw [hM0, hΛ0]; simp
  · let N' := seqCountingProcess τ
    let Λ := integratedIntensity r
    let t_nn : ℝ≥0 := ⟨t, ht_pos.le⟩
    let Mnn : ℝ≥0 → Ω → ℝ := fun u ω ↦ compensatedCount N' r (u : ℝ) ω
    have hM_L2 := (memLp_two_compensatedCount_and_integral_sq_le hr hτ hτ0 hN ht_pos.le).1
    have hN_eq : N t = N' t := funext fun ω ↦ hN t ht_pos.le ω
    have hN'_L2 : MemLp (N' t) 2 μ := by
      have hdecomp : N' t = compensatedCount N r t + Λ t := by
        ext ω; simp [Λ, compensatedCount_apply, hN_eq]
      rw [hdecomp]; exact hM_L2.add hΛ_L2
    have hN'_mono_real (ω : Ω) : Monotone (fun s : ℝ ↦ N' s ω) := fun a b hab ↦ by
      dsimp only [N']
      rw [seqCountingProcess_eq_epochCount (hτ ω) a, seqCountingProcess_eq_epochCount (hτ ω) b]
      exact_mod_cast epochCount_mono (hτ ω) hab
    have hΛ_mono_real (ω : Ω) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Λ a ω ≤ Λ b ω :=
      setIntegral_mono_set (hr.integrableOn_Ioc (ha.trans hab) ω)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ hr.nonneg hv.1.le ω)
        (Eventually.of_forall (Ioc_subset_Ioc_right hab))
    have hN'_mono (ω : Ω) : Monotone (fun s : ℝ≥0 ↦ N' (s : ℝ) ω) := fun _ _ hab ↦
      hN'_mono_real ω hab
    have hΛ_mono (ω : Ω) : Monotone (fun s : ℝ≥0 ↦ Λ (s : ℝ) ω) := fun a b hab ↦
      hΛ_mono_real ω a.coe_nonneg hab
    have hN'_rc (ω : Ω) (s : ℝ≥0) :
        ContinuousWithinAt (fun x : ℝ≥0 ↦ N' (x : ℝ) ω) (Ici s) s :=
      continuousWithinAt_seqCountingProcess_nnreal hτ ω s
    have hΛ_rc (ω : Ω) (s : ℝ≥0) :
        ContinuousWithinAt (fun x : ℝ≥0 ↦ Λ (x : ℝ) ω) (Ici s) s :=
      continuousWithinAt_integratedIntensity_nnreal hr ω s
    let uK (K : ℕ) (ω : Ω) : ℝ :=
      ((min (t_nn : WithTop ℝ≥0) (firstExceedTime N' Λ ((K : ℝ) + 1) ω)).untopA : ℝ)
    let MK (K : ℕ) := stoppedProcess Mnn (firstExceedTime N' Λ ((K : ℝ) + 1))
    have hK_eq (K : ℕ) : ∫ ω, (MK K t_nn ω) ^ 2 ∂μ = ∫ ω, Λ (uK K ω) ω ∂μ :=
      (stopped_compensatedCount_data hr hτ hτ0 hN ht_pos K).2.2.2.2.2.1
    have hmin_ev (ω : Ω) : ∀ K ≥ Nat.floor (N' t ω + Λ t ω),
        min (t_nn : WithTop ℝ≥0) (firstExceedTime N' Λ ((K : ℝ) + 1) ω) =
          (t_nn : WithTop ℝ≥0) := by
      intro K hK
      have hlt_K : N' t ω + Λ t ω < (K : ℝ) + 1 := by
        have h1 : N' t ω + Λ t ω < (Nat.floor (N' t ω + Λ t ω) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h2 : (Nat.floor (N' t ω + Λ t ω) : ℝ) ≤ K := by exact_mod_cast hK
        linarith
      have hnot_le : ¬ firstExceedTime N' Λ ((K : ℝ) + 1) ω ≤ (t_nn : WithTop ℝ≥0) := by
        rw [firstExceedTime_le_iff ((K : ℝ) + 1) (fun ω' ↦ (hN'_mono ω').add (hΛ_mono ω'))
          (fun ω' s ↦ (hN'_rc ω' s).add (hΛ_rc ω' s))]
        exact hlt_K.not_ge
      exact min_eq_left (not_le.mp hnot_le).le
    have hK_lim_MK2 (ω : Ω) :
        Tendsto (fun K ↦ (MK K t_nn ω) ^ 2) atTop (𝓝 ((compensatedCount N r t ω) ^ 2)) := by
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.floor (N' t ω + Λ t ω)) fun K hK ↦ ?_
      change (Mnn (min (t_nn : WithTop ℝ≥0)
        (firstExceedTime N' Λ ((K : ℝ) + 1) ω)).untopA ω) ^ 2 = _
      rw [hmin_ev ω K hK, WithTop.untopA_eq_untop (WithTop.coe_ne_top), WithTop.untop_coe]
      change (compensatedCount N' r t ω) ^ 2 = (compensatedCount N r t ω) ^ 2
      rw [compensatedCount_apply, compensatedCount_apply, hN t ht_pos.le ω]
    have hK_lim_Λ (ω : Ω) : Tendsto (fun K ↦ Λ (uK K ω) ω) atTop (𝓝 (Λ t ω)) := by
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.floor (N' t ω + Λ t ω)) fun K hK ↦ ?_
      have hu_eq : uK K ω = t := by
        dsimp only [uK]
        rw [hmin_ev ω K hK, WithTop.untopA_eq_untop (WithTop.coe_ne_top), WithTop.untop_coe]
        rfl
      rw [hu_eq]
    have hMK_meas (K : ℕ) : AEStronglyMeasurable (fun ω ↦ (MK K t_nn ω) ^ 2) μ :=
      ((((stopped_compensatedCount_data hr hτ hτ0 hN ht_pos K).1.stronglyMeasurable t_nn).mono
        ((filtrationNNReal ℱ).le t_nn)).aestronglyMeasurable).pow 2
    have hΛ_K_meas (K : ℕ) : AEStronglyMeasurable (fun ω ↦ Λ (uK K ω) ω) μ :=
      (stopped_compensatedCount_data hr hτ hτ0 hN ht_pos K).2.2.2.2.2.2.2.aestronglyMeasurable
    have hMK_dom (K : ℕ) (ω : Ω) : ‖(MK K t_nn ω) ^ 2‖ ≤ (N' t ω + Λ t ω) ^ 2 := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ K by positivity]
      have hbd := stoppedProcess_firstExceedTime_bounds hτ hτ0 hr.1 hr.2.1 hK1 t_nn ω
      have hNu_le : N' (uK K ω) ω ≤ N' t ω := hN'_mono_real ω hbd.2.1
      have hΛu_le : Λ (uK K ω) ω ≤ Λ t ω := hΛ_mono_real ω hbd.1 hbd.2.1
      have habs_le : |MK K t_nn ω| ≤ N' t ω + Λ t ω := by
        change |N' (uK K ω) ω - Λ (uK K ω) ω| ≤ N' t ω + Λ t ω
        rw [abs_le]; constructor <;> linarith [hbd.2.2.1, hbd.2.2.2.2.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    have hdom_MK_int : Integrable (fun ω ↦ (N' t ω + Λ t ω) ^ 2) μ :=
      (hN'_L2.add hΛ_L2).integrable_sq
    have hΛ_dom (K : ℕ) (ω : Ω) : ‖Λ (uK K ω) ω‖ ≤ Λ t ω := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ K by positivity]
      have hbd := stoppedProcess_firstExceedTime_bounds hτ hτ0 hr.1 hr.2.1 hK1 t_nn ω
      rw [Real.norm_eq_abs, abs_of_nonneg hbd.2.2.1]
      exact hΛ_mono_real ω hbd.1 hbd.2.1
    have hlim_LHS : Tendsto (fun K ↦ ∫ ω, (MK K t_nn ω) ^ 2 ∂μ) atTop
        (𝓝 (∫ ω, (compensatedCount N r t ω) ^ 2 ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun ω ↦ (N' t ω + Λ t ω) ^ 2)
        hMK_meas hdom_MK_int (fun K ↦ ae_of_all μ (hMK_dom K)) (ae_of_all μ hK_lim_MK2)
    have hlim_RHS : Tendsto (fun K ↦ ∫ ω, Λ (uK K ω) ω ∂μ) atTop (𝓝 (∫ ω, Λ t ω ∂μ)) :=
      tendsto_integral_of_dominated_convergence (Λ t)
        hΛ_K_meas (hr.integrable_integratedIntensity t)
        (fun K ↦ ae_of_all μ (hΛ_dom K)) (ae_of_all μ hK_lim_Λ)
    exact tendsto_nhds_unique hlim_LHS (hlim_RHS.congr fun K ↦ (hK_eq K).symm)

end ProbabilityBounds

end CountingStieltjesIntegrals

end Papers.arxiv_2511_02518
