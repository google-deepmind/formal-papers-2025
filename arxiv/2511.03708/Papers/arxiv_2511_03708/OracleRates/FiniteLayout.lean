module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.LowerBound.StripeGeometry
import Mathlib.Data.Nat.Choose.Sum

/-!
# Quantitative Schedule Bounds and Large-`M` Stripe Layout for Finite-Margin Lower Bounds

Provides the uniform polynomial-vs-exponential bound `poly_mul_gMax_pow_le`, the large-`M`
threshold `exists_M0_sixteen_mul_le_sixtyFour_rpow`, and the large-`M` stripe layout
`oracleBigStripeSpec` with its bounded-density proof `hasBoundedDensity_oracleBigStripeSpec`.

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 2.2
- Appendix A.4
-/

public section

open Function MeasureTheory Real Set

namespace Papers.arxiv_2511_03708

section FiniteLowerHelpers

/-- Polynomial-vs-exponential bound: for `0 < g < 1` and `0 ≤ D`,
`((M : ℝ) + 1) * g ^ (M - 1) * (4 * (M : ℝ) ^ 2) ^ D` is uniformly bounded for all `M ≥ 2`. -/
theorem poly_mul_gMax_pow_le {g D : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      ((M : ℝ) + 1) * g ^ (M - 1) * (4 * (M : ℝ) ^ 2) ^ D ≤ C := by
  let t : ℝ := g⁻¹ - 1
  have ht : 0 < t := sub_pos.mpr ((one_lt_inv₀ hg0).mpr hg1)
  have hg_inv : (1 + t)⁻¹ = g := by dsimp [t]; ring_nf; exact inv_inv g
  let N : ℕ := Nat.ceil (2 * D) + 2
  have hN2 : 2 ≤ N := by omega
  have h2D1 : 2 * D + 1 ≤ ((N - 1 : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (2 * D)
    have hN_eq : ((N - 1 : ℕ) : ℝ) = (Nat.ceil (2 * D) : ℝ) + 1 := by
      dsimp [N]; push_cast; ring
    linarith
  let C₁ : ℝ := (2 : ℝ) ^ (N + 1) * (4 : ℝ) ^ D * (Nat.factorial N : ℝ) / t ^ N
  let C₂ : ℝ := ((2 * N : ℝ) + 1) * (4 * (2 * N : ℝ) ^ 2) ^ D
  refine ⟨max C₁ C₂ + 1, by positivity, fun M hM ↦ ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM_pos : (0 : ℝ) < M := by linarith
  have hpoly : ((M : ℝ) + 1) * (4 * (M : ℝ) ^ 2) ^ D ≤
      2 * (4 : ℝ) ^ D * (M : ℝ) ^ (N : ℝ) := by
    rw [Real.mul_rpow (by positivity) (sq_nonneg _),
      ← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul hM_pos.le]
    have hMadd : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by linarith
    have hMpow : (M : ℝ) * (M : ℝ) ^ ((2 : ℕ) * D) ≤ (M : ℝ) ^ (N : ℝ) := by
      rw [← Real.rpow_one_add' hM_pos.le (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le hM1 ?_
      have hN_sub : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      push_cast; linarith
    calc ((M : ℝ) + 1) * ((4 : ℝ) ^ D * (M : ℝ) ^ ((2 : ℕ) * D))
        ≤ (2 * (M : ℝ)) * ((4 : ℝ) ^ D * (M : ℝ) ^ ((2 : ℕ) * D)) := by gcongr
      _ = 2 * (4 : ℝ) ^ D * ((M : ℝ) * (M : ℝ) ^ ((2 : ℕ) * D)) := by ring
      _ ≤ 2 * (4 : ℝ) ^ D * (M : ℝ) ^ (N : ℝ) := by gcongr
  by_cases hMbig : 2 * N ≤ M
  · have hNM : N ≤ M - 1 := by omega
    have hdesc : ((M / 2 : ℝ)) ^ N ≤ ((M - 1).descFactorial N : ℝ) := by
      have hdesc_cast : ((M - 1).descFactorial N : ℝ) =
          ∏ i ∈ Finset.range N, ((M - 1 - i : ℕ) : ℝ) := by
        rw [Nat.descFactorial_eq_prod_range]; push_cast; rfl
      have hprod : ((M / 2 : ℝ)) ^ N = ∏ _i ∈ Finset.range N, ((M : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hdesc_cast, hprod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have hle : M ≤ 2 * (M - 1 - i) := by omega
      have hle_r : (M : ℝ) ≤ 2 * ((M - 1 - i : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    have hch : (M / 2 : ℝ) ^ N / (Nat.factorial N : ℝ) ≤ ((M - 1).choose N : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))]
      have hmul := Nat.descFactorial_eq_factorial_mul_choose (M - 1) N
      have hmul_r : ((M - 1).descFactorial N : ℝ) =
          (Nat.factorial N : ℝ) * ((M - 1).choose N : ℝ) := by
        exact_mod_cast hmul
      linarith [hdesc, hmul_r]
    have hbin : ((M - 1).choose N : ℝ) * t ^ N ≤ (1 + t) ^ (M - 1) := by
      have hpow : (1 + t) ^ (M - 1) =
          ∑ k ∈ Finset.range (M - 1 + 1), ((M - 1).choose k : ℝ) * t ^ k := by
        rw [add_comm 1 t, add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
      rw [hpow]
      exact Finset.single_le_sum (f := fun k ↦ ((M - 1).choose k : ℝ) * t ^ k)
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
    have hinv_g : ((M / 2 : ℝ) ^ N / (Nat.factorial N : ℝ)) * t ^ N ≤ (g ^ (M - 1))⁻¹ := by
      rw [← hg_inv, inv_pow, inv_inv]
      exact (mul_le_mul_of_nonneg_right hch (pow_nonneg ht.le N)).trans hbin
    have hden_pos : 0 < ((M / 2 : ℝ) ^ N / (Nat.factorial N : ℝ)) * t ^ N := by positivity
    have hg_le : g ^ (M - 1) ≤ (((M / 2 : ℝ) ^ N / (Nat.factorial N : ℝ)) * t ^ N)⁻¹ := by
      rw [← inv_inv (g ^ (M - 1))]
      exact inv_anti₀ hden_pos hinv_g
    have hM_eq : (M : ℝ) ^ (N : ℝ) = (M : ℝ) ^ N := Real.rpow_natCast _ _
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hfin : ((M : ℝ) + 1) * g ^ (M - 1) * (4 * (M : ℝ) ^ 2) ^ D ≤ C₁ := by
      calc ((M : ℝ) + 1) * g ^ (M - 1) * (4 * (M : ℝ) ^ 2) ^ D
          = (((M : ℝ) + 1) * (4 * (M : ℝ) ^ 2) ^ D) * g ^ (M - 1) := by ring
        _ ≤ (2 * (4 : ℝ) ^ D * (M : ℝ) ^ N) *
              (((M / 2 : ℝ) ^ N / (Nat.factorial N : ℝ)) * t ^ N)⁻¹ := by
            refine mul_le_mul (hpoly.trans_eq (by rw [hM_eq])) hg_le (by positivity) (by positivity)
        _ = C₁ := by
            dsimp [C₁]; rw [div_pow]; field_simp [hM_ne, ht.ne']; ring
    exact hfin.trans ((le_max_left C₁ C₂).trans (by linarith))
  · push Not at hMbig
    have hM_le : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hMbig.le
    have hg_pow : g ^ (M - 1) ≤ 1 := pow_le_one₀ hg0.le hg1.le
    have hfin : ((M : ℝ) + 1) * g ^ (M - 1) * (4 * (M : ℝ) ^ 2) ^ D ≤ C₂ := by
      calc ((M : ℝ) + 1) * g ^ (M - 1) * (4 * (M : ℝ) ^ 2) ^ D
          ≤ ((2 * (N : ℝ) + 1) * 1 * (4 * (2 * (N : ℝ)) ^ 2) ^ D) := by gcongr
        _ = C₂ := by dsimp [C₂]; ring
    exact hfin.trans ((le_max_right C₁ C₂).trans (by linarith))

/-- For `0 < g < 1`, there exists `M₀ ≥ 64` above which `16 * M ≤ 64 ^ (g⁻¹ ^ (M - 1))`. -/
theorem exists_M0_sixteen_mul_le_sixtyFour_rpow {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) :
    ∃ M₀ : ℕ, 64 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      16 * (M : ℝ) ≤ (64 : ℝ) ^ ((g⁻¹) ^ (M - 1)) := by
  let t : ℝ := g⁻¹ - 1
  have ht : 0 < t := sub_pos.mpr ((one_lt_inv₀ hg0).mpr hg1)
  let M₀ : ℕ := max 64 (Nat.ceil (4 / t) + Nat.ceil (16 / t ^ 2) + 4)
  refine ⟨M₀, le_max_left _ _, fun M hM ↦ ?_⟩
  have hM64 : 64 ≤ M := le_trans (le_max_left _ _) hM
  have hM_t1 : 4 / t ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / t) ≤ M))
  have hM_t2 : 16 / t ^ 2 ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (16 / t ^ 2) ≤ M))
  have hMt : 4 ≤ (M : ℝ) * t := (div_le_iff₀ ht).mp hM_t1
  have hMt2 : 16 ≤ (M : ℝ) * t ^ 2 := (div_le_iff₀ (sq_pos_of_pos ht)).mp hM_t2
  have hbern : 1 + ((M - 1 : ℕ) : ℝ) * t ≤ (g⁻¹) ^ (M - 1) := by
    rw [show g⁻¹ = 1 + t by dsimp [t]; ring]
    exact one_add_mul_le_pow (by linarith) (M - 1)
  have hMhalf : (M : ℝ) / 2 ≤ ((M - 1 : ℕ) : ℝ) := by
    have : M ≤ 2 * (M - 1) := by omega
    have h1 : (M : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hlin : 3 * (M : ℝ) * t ≤ 6 * ((M - 1 : ℕ) : ℝ) * t := by nlinarith
  let n : ℕ := Nat.floor (6 * ((M - 1 : ℕ) : ℝ) * t)
  have hn_ub : (n : ℝ) ≤ 6 * (g⁻¹) ^ (M - 1) := by
    have h1 : (n : ℝ) ≤ 6 * ((M - 1 : ℕ) : ℝ) * t := Nat.floor_le (by positivity)
    linarith
  have hn_lb : 3 * (M : ℝ) * t - 1 ≤ (n : ℝ) := by
    have h1 := Nat.sub_one_lt_floor (6 * ((M - 1 : ℕ) : ℝ) * t)
    linarith
  have hn_ge2Mt : 2 * (M : ℝ) * t ≤ (n : ℝ) := by linarith
  have hn1_ge2Mt : 2 * (M : ℝ) * t ≤ (n : ℝ) - 1 := by linarith
  have h2pow_choose : (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ (2 : ℝ) ^ n := by
    have hch : n.choose 2 ≤ 2 ^ n := by
      rw [← Nat.sum_range_choose n]
      by_cases hn2 : 2 ≤ n
      · exact Finset.single_le_sum (f := fun k ↦ n.choose k) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      · have h0 : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h0]; exact Nat.zero_le _
    have hmul2 : n * (n - 1) = 2 * n.choose 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd).symm
    have hch_r : ((n.choose 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hch
    by_cases hn1 : 1 ≤ n
    · have heq : (n : ℝ) * ((n : ℝ) - 1) = 2 * ((n.choose 2 : ℕ) : ℝ) := by
        have h1 : ((n * (n - 1) : ℕ) : ℝ) = (2 * (n.choose 2) : ℕ) := by exact_mod_cast hmul2
        push_cast [hn1] at h1; exact h1
      linarith
    · have hn0 : n = 0 := by omega
      rw [hn0]; norm_num
  have h16M_le : 16 * (M : ℝ) ≤ (2 : ℝ) ^ n := by
    have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h1 : 16 * (M : ℝ) ≤ 2 * (M : ℝ) ^ 2 * t ^ 2 := by
      calc 16 * (M : ℝ) ≤ 2 * (16 * (M : ℝ)) := by linarith
        _ ≤ 2 * (((M : ℝ) * t ^ 2) * (M : ℝ)) := by gcongr
        _ = 2 * (M : ℝ) ^ 2 * t ^ 2 := by ring
    have h2 : 2 * (M : ℝ) ^ 2 * t ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      calc 2 * (M : ℝ) ^ 2 * t ^ 2
          = (2 * (M : ℝ) * t) * (2 * (M : ℝ) * t) / 2 := by ring
        _ ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul hn_ge2Mt hn1_ge2Mt (by positivity) (by positivity)) (by norm_num)
    exact h1.trans (h2.trans h2pow_choose)
  have h64_eq : (64 : ℝ) ^ ((g⁻¹) ^ (M - 1)) = (2 : ℝ) ^ (6 * (g⁻¹) ^ (M - 1)) := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  calc 16 * (M : ℝ) ≤ (2 : ℝ) ^ n := h16M_le
    _ = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (6 * (g⁻¹) ^ (M - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hn_ub
    _ = (64 : ℝ) ^ ((g⁻¹) ^ (M - 1)) := h64_eq.symm

/-- Geometric inverse-width monotonicity helper across subdivisions sharing base width `K`. -/
theorem inv_mul_le_of_two_mul {K z₁ z₂ : ℕ} (hK : 1 ≤ K) (hz₁ : 1 ≤ z₁) (hz₂ : 1 ≤ z₂)
    (hzz : 2 * z₁ ≤ z₂) : 2 * ((K * z₂ : ℕ) : ℝ)⁻¹ ≤ ((K * z₁ : ℕ) : ℝ)⁻¹ := by
  have h1 : (0 : ℝ) < (K * z₁ : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hK hz₁)
  have h2 : (0 : ℝ) < (K * z₂ : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hK hz₂)
  rw [show 2 * ((K * z₂ : ℕ) : ℝ)⁻¹ = (((K * z₂ : ℕ) : ℝ) / 2)⁻¹ by field_simp,
    inv_le_inv₀ (div_pos h2 (by norm_num)) h1]
  have hmul : (2 : ℝ) * (K * z₁ : ℕ) ≤ (K * z₂ : ℕ) := by
    exact_mod_cast (by calc 2 * (K * z₁) = K * (2 * z₁) := by ring
      _ ≤ K * z₂ := Nat.mul_le_mul_left K hzz)
  linarith

/-- Three-tier stripe layout for large `M`: stripe `0` is `[0, 1/2)` (width `1/2`), stripe `1` is
`[1/2, 3/4)` (constant width `1/4`), and stripes `2 ≤ m < M` evenly partition `[3/4, 1)` into
`M - 2` stripes of width `(4 * (M - 2))⁻¹`. -/
noncomputable def oracleBigStripeSpec (d M : ℕ) (hd : 1 ≤ d) (hM : 3 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) : StripeLayout d M where
  hd := hd
  invWidth := fun m ↦ if m.val = 0 then 2 else if m.val = 1 then 4 else 4 * (M - 2)
  subdiv := fun m ↦ if m.val ≤ 1 then 1 else z m
  left := fun m ↦
    if m.val = 0 then 0 else if m.val = 1 then 1 / 2
    else 3 / 4 + ((m.val - 2 : ℕ) : ℝ) / ((4 * (M - 2) : ℕ) : ℝ)
  invWidth_pos := fun _ ↦ by split_ifs <;> omega
  subdiv_pos := fun m ↦ by
    split_ifs
    · exact le_rfl
    · exact hz m
  left_nonneg := fun _ ↦ by split_ifs <;> positivity
  right_le_one := fun m ↦ by
    by_cases h0 : m.val = 0
    · simp only [h0, ↓reduceIte]; norm_num
    · by_cases h1 : m.val = 1
      · simp only [h1, one_ne_zero, ↓reduceIte]; norm_num
      · simp only [h0, h1, ↓reduceIte]
        have hpos : (0 : ℝ) < (4 * (M - 2) : ℕ) := Nat.cast_pos.mpr (by omega)
        have hmle : ((m.val - 2 : ℕ) : ℝ) + 1 ≤ (M - 2 : ℕ) := by
          exact_mod_cast (show (m.val - 2) + 1 ≤ M - 2 by omega)
        have hstep : (((m.val - 2 : ℕ) : ℝ) + 1) / ((4 * (M - 2) : ℕ) : ℝ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hpos (by norm_num)]; push_cast; linarith
        have hrew : ((m.val - 2 : ℕ) : ℝ) / ((4 * (M - 2) : ℕ) : ℝ) +
            ((4 * (M - 2) : ℕ) : ℝ)⁻¹ =
            (((m.val - 2 : ℕ) : ℝ) + 1) / ((4 * (M - 2) : ℕ) : ℝ) := by field_simp [hpos.ne']
        linarith
  stripe_disjoint := fun m₁ m₂ hne ↦ by
    have hpos : (0 : ℝ) < (4 * (M - 2) : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [Set.disjoint_left]; intro t ht₁ ht₂
    have hrange (m : Fin M) (ht : t ∈ Set.Ico
        (if m.val = 0 then 0 else if m.val = 1 then 1 / 2
          else 3 / 4 + ((m.val - 2 : ℕ) : ℝ) / ((4 * (M - 2) : ℕ) : ℝ))
        ((if m.val = 0 then 0 else if m.val = 1 then 1 / 2
          else 3 / 4 + ((m.val - 2 : ℕ) : ℝ) / ((4 * (M - 2) : ℕ) : ℝ)) +
          (((if m.val = 0 then 2 else if m.val = 1 then 4 else 4 * (M - 2) : ℕ) : ℝ))⁻¹)) :
        (m.val = 0 → t < 1 / 2) ∧ (m.val = 1 → 1 / 2 ≤ t ∧ t < 3 / 4) ∧
          (2 ≤ m.val → 3 / 4 ≤ t) := by
      refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · simp only [h0, ↓reduceIte, zero_add] at ht; simpa using ht.2
      · simp only [h1, one_ne_zero, ↓reduceIte] at ht; norm_num at ht; exact ht
      · have h0 : m.val ≠ 0 := by omega
        have h1 : m.val ≠ 1 := by omega
        simp only [h0, h1, ↓reduceIte] at ht
        linarith [ht.1, show (0 : ℝ) ≤ ((m.val - 2 : ℕ) : ℝ) / ((4 * (M - 2) : ℕ) : ℝ)
          by positivity]
    have hr₁ := hrange m₁ ht₁
    have hr₂ := hrange m₂ ht₂
    by_cases h10 : m₁.val = 0
    · by_cases h21 : m₂.val = 1
      · linarith [hr₁.1 h10, (hr₂.2.1 h21).1]
      · have h22 : 2 ≤ m₂.val := by
          have : m₂.val ≠ 0 := fun h ↦ hne (Fin.ext (h10.trans h.symm)); omega
        linarith [hr₁.1 h10, hr₂.2.2 h22]
    · by_cases h11 : m₁.val = 1
      · by_cases h20 : m₂.val = 0
        · linarith [(hr₁.2.1 h11).1, hr₂.1 h20]
        · have h22 : 2 ≤ m₂.val := by
            have : m₂.val ≠ 1 := fun h ↦ hne (Fin.ext (h11.trans h.symm)); omega
          linarith [(hr₁.2.1 h11).2, hr₂.2.2 h22]
      · have h12 : 2 ≤ m₁.val := by omega
        by_cases h20 : m₂.val = 0
        · linarith [hr₁.2.2 h12, hr₂.1 h20]
        · by_cases h21 : m₂.val = 1
          · linarith [hr₁.2.2 h12, (hr₂.2.1 h21).2]
          · simp only [h10, h11, h20, h21, ↓reduceIte] at ht₁ ht₂
            have hsep {a b : ℕ} (hab : a < b)
                (hta : t < 3 / 4 + (a : ℝ) / ((4 * (M - 2) : ℕ) : ℝ) +
                  ((4 * (M - 2) : ℕ) : ℝ)⁻¹)
                (htb : 3 / 4 + (b : ℝ) / ((4 * (M - 2) : ℕ) : ℝ) ≤ t) : False := by
              have hle : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hab
              have hcmp : ((a : ℝ) + 1) / ((4 * (M - 2) : ℕ) : ℝ) ≤
                  (b : ℝ) / ((4 * (M - 2) : ℕ) : ℝ) := by gcongr
              have hrew : (a : ℝ) / ((4 * (M - 2) : ℕ) : ℝ) + ((4 * (M - 2) : ℕ) : ℝ)⁻¹ =
                  ((a : ℝ) + 1) / ((4 * (M - 2) : ℕ) : ℝ) := by field_simp [hpos.ne']
              linarith
            rcases lt_or_gt_of_ne (show m₁.val - 2 ≠ m₂.val - 2 from fun heq ↦
                hne (Fin.ext (by omega))) with hlt | hgt
            · exact hsep hlt ht₁.2 ht₂.1
            · exact hsep hgt ht₂.2 ht₁.1
  sum_invWidth := by
    let m0 : Fin M := ⟨0, by omega⟩
    let m1 : Fin M := ⟨1, by omega⟩
    have hm01 : m1 ∈ Finset.univ.erase m0 := Finset.mem_erase.mpr
      ⟨Fin.ext_iff.not.mpr (by simp [m0, m1]), Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m0),
      ← Finset.add_sum_erase (Finset.univ.erase m0) _ hm01]
    have h0 : (((if m0.val = 0 then 2 else if m0.val = 1 then 4 else 4 * (M - 2) : ℕ) : ℝ))⁻¹ =
        1 / 2 := by simp [m0]
    have h1 : (((if m1.val = 0 then 2 else if m1.val = 1 then 4 else 4 * (M - 2) : ℕ) : ℝ))⁻¹ =
        1 / 4 := by simp [m1]
    have hrest : ∀ m ∈ (Finset.univ.erase m0).erase m1,
        (((if m.val = 0 then 2 else if m.val = 1 then 4 else 4 * (M - 2) : ℕ) : ℝ))⁻¹ =
          ((4 * (M - 2) : ℕ) : ℝ)⁻¹ := fun m hm ↦ by
      have hm1' : m ≠ m1 := (Finset.mem_erase.mp hm).1
      have hm0' : m ≠ m0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      have hm0v : m.val ≠ 0 := fun hz ↦ hm0' (Fin.ext hz)
      have hm1v : m.val ≠ 1 := fun ho ↦ hm1' (Fin.ext ho)
      simp [hm0v, hm1v]
    rw [h0, h1, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem hm01, Finset.card_erase_of_mem (Finset.mem_univ m0),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show M - 1 - 1 = M - 2 by omega]
    have hM2 : (0 : ℝ) < (M - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    push_cast; field_simp [hM2.ne']; ring
  stripe_cover := fun t ht ↦ by
    have hpos : (0 : ℝ) < (4 * (M - 2) : ℕ) := Nat.cast_pos.mpr (by omega)
    by_cases hlt : t < 1 / 2
    · exact ⟨⟨0, by omega⟩, by simp only [↓reduceIte, zero_add]; exact ⟨ht.1, by simpa using hlt⟩⟩
    · push Not at hlt
      by_cases hlt34 : t < 3 / 4
      · refine ⟨⟨1, by omega⟩, ?_⟩
        simp only [one_ne_zero, ↓reduceIte]; norm_num; exact ⟨hlt, hlt34⟩
      · push Not at hlt34
        let u : ℝ := (t - 3 / 4) * ((4 * (M - 2) : ℕ) : ℝ)
        have hu0 : 0 ≤ u := mul_nonneg (sub_nonneg.mpr hlt34) hpos.le
        have hM2 : (0 : ℝ) < (M - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hu_lt : u < (M - 2 : ℕ) := by dsimp only [u]; push_cast; nlinarith [ht.2]
        let k : ℕ := Nat.floor u
        refine ⟨⟨k + 2, by have := (Nat.floor_lt hu0).2 hu_lt; omega⟩, ?_⟩
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          show k + 2 ≠ 1 by omega, Nat.add_sub_cancel]
        have h1 : (k : ℝ) / ((4 * (M - 2) : ℕ) : ℝ) ≤ t - 3 / 4 :=
          (div_le_iff₀ hpos).2 (Nat.floor_le hu0)
        have h2 : t - 3 / 4 < ((k : ℝ) + 1) / ((4 * (M - 2) : ℕ) : ℝ) :=
          (lt_div_iff₀ hpos).2 (Nat.lt_floor_add_one u)
        have hrew : (k : ℝ) / ((4 * (M - 2) : ℕ) : ℝ) + ((4 * (M - 2) : ℕ) : ℝ)⁻¹ =
            ((k : ℝ) + 1) / ((4 * (M - 2) : ℕ) : ℝ) := by field_simp [hpos.ne']
        exact ⟨by linarith, by linarith⟩

@[simp]
theorem oracleBigStripeSpec_invWidth {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) (m : Fin M) :
    (oracleBigStripeSpec d M hd hM z hz).invWidth m =
      if m.val = 0 then 2 else if m.val = 1 then 4 else 4 * (M - 2) := by rfl

@[simp]
theorem oracleBigStripeSpec_subdiv {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) (m : Fin M) :
    (oracleBigStripeSpec d M hd hM z hz).subdiv m = if m.val ≤ 1 then 1 else z m := by rfl

@[simp]
theorem oracleBigStripeSpec_left {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) (m : Fin M) :
    (oracleBigStripeSpec d M hd hM z hz).left m =
      if m.val = 0 then 0 else if m.val = 1 then 1 / 2
      else 3 / 4 + ((m.val - 2 : ℕ) : ℝ) / ((4 * (M - 2) : ℕ) : ℝ) := by rfl

private theorem exists_subinterval_in {A B x s : ℝ} (hx : x ∈ Set.Icc A B) (hs0 : 0 < s)
    (hsB : s ≤ B - A) :
    ∃ a b : ℝ, A ≤ a ∧ b ≤ B ∧ s ≤ b - a ∧ ∀ y ∈ Set.Ico a b, |y - x| ≤ s := by
  by_cases hAx : A + s ≤ x
  · refine ⟨x - s, x, by linarith, hx.2, by linarith, fun y hy ↦ ?_⟩
    rw [abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · push Not at hAx
    refine ⟨A, A + s, le_rfl, by linarith, by linarith, fun y hy ↦ ?_⟩
    rw [abs_le]; exact ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.1]⟩

/-- Bounded-density verification for `oracleBigStripeSpec` (`0 < cLow ≤ (1 / 4)^d`,
`4^d ≤ cHigh`). -/
theorem hasBoundedDensity_oracleBigStripeSpec {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) {cLow cHigh : ℝ}
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh) :
    HasBoundedDensity (oracleBigStripeSpec d M hd hM z hz).hardCovariateLaw cLow cHigh := by
  let L := oracleBigStripeSpec d M hd hM z hz
  refine L.hasBoundedDensity_of_goodInterval hcLow_pos hcLow hcHigh fun m₀ j₀ x hxB r hr_gt
      hr1 ↦ ?_
  have hx0_stripe := L.microCell_coord0_mem_stripe m₀ j₀ (L.microBall_subset_microCell m₀ j₀ hxB)
  have hxCube : x ⟨0, L.hd⟩ ∈ Set.Icc (0 : ℝ) 1 :=
    (mem_unitCube_iff.1 (L.microBall_subset_unitCube m₀ j₀ hxB)) ⟨0, L.hd⟩
  by_cases hm0 : m₀.val = 0
  · exfalso
    have hw0 : L.cellWidth m₀ = 1 / 2 := by rw [StripeLayout.cellWidth_def]; simp [L, hm0]
    linarith
  · have hleft_half : (1 / 2 : ℝ) ≤ L.left m₀ := by
      by_cases hm1 : m₀.val = 1
      · simp [L, hm1]
      · simp only [L, oracleBigStripeSpec_left, hm0, hm1, ↓reduceIte]
        have : (0 : ℝ) ≤ ((m₀.val - 2 : ℕ) : ℝ) / ((4 * (M - 2) : ℕ) : ℝ) := by positivity
        linarith
    have hx_half : x ⟨0, L.hd⟩ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨hleft_half.trans hx0_stripe.1, hxCube.2⟩
    have hw_quarter (m : Fin M) (hm : m.val ≠ 0) : L.cellWidth m ≤ 1 / 4 := by
      rw [StripeLayout.cellWidth_def]
      by_cases hm1 : m.val = 1
      · simp [L, hm1]
      · simp only [L, oracleBigStripeSpec_invWidth, oracleBigStripeSpec_subdiv,
          hm, hm1, ↓reduceIte, show ¬ m.val ≤ 1 by omega]
        have hz_ge : (1 : ℝ) ≤ z m := by exact_mod_cast hz m
        have hM_ge : (4 : ℝ) ≤ (4 * (M - 2) : ℕ) := by exact_mod_cast (by omega : 4 ≤ 4 * (M - 2))
        rw [Nat.cast_mul, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
        nlinarith
    by_cases hr_big : 1 / 4 < r / 2
    · obtain ⟨a₀, b₀, ha, hb, hlen, hdist⟩ :=
        exists_subinterval_in hx_half (s := r / 2) (by linarith) (by linarith)
      refine ⟨a₀, b₀, by linarith, hb, by linarith, hdist, fun m ⟨y, hyI, hyM⟩ ↦ ?_⟩
      have hm_ne : m.val ≠ 0 := fun h0 ↦ by
        have hy_lt : y < 1 / 2 := by
          have := hyM.2; change y < L.left m + ((L.invWidth m : ℝ))⁻¹ at this
          simp [L, h0] at this; linarith
        linarith [hyI.1]
      exact (hw_quarter m hm_ne).trans hr_big.le
    · push Not at hr_big
      by_cases hm1 : m₀.val = 1
      · exfalso
        have hw1 : L.cellWidth m₀ = 1 / 4 := by
          rw [StripeLayout.cellWidth_def]; simp [L, hm1]
        linarith
      · have hleft_34 : (3 / 4 : ℝ) ≤ L.left m₀ := by
          simp only [L, oracleBigStripeSpec_left, hm0, hm1, ↓reduceIte]
          linarith [show (0 : ℝ) ≤ ((m₀.val - 2 : ℕ) : ℝ) / ((4 * (M - 2) : ℕ) : ℝ) by positivity]
        have hx_34 : x ⟨0, L.hd⟩ ∈ Set.Icc (3 / 4 : ℝ) 1 :=
          ⟨hleft_34.trans hx0_stripe.1, hxCube.2⟩
        by_cases hstripe : r / 2 < ((4 * (M - 2) : ℕ) : ℝ)⁻¹
        · obtain ⟨a₀, b₀, _, ha, hb, hlen, hdist⟩ := StripeLayout.exists_subinterval_length
            ⟨hx0_stripe.1, hx0_stripe.2.le⟩ (s := r / 2) (by linarith [L.cellWidth_pos m₀])
            (by simp only [L, oracleBigStripeSpec_invWidth, hm0, hm1, ↓reduceIte]; linarith)
          refine ⟨a₀, b₀, (L.left_nonneg m₀).trans ha, hb.trans (L.right_le_one m₀),
            by linarith, hdist, fun m ⟨y, hyI, hyM⟩ ↦ ?_⟩
          have hm_eq : m = m₀ := by
            by_contra hne
            exact Set.disjoint_left.1 (L.stripe_disjoint m m₀ hne) hyM
              ⟨ha.trans hyI.1, lt_of_lt_of_le hyI.2 hb⟩
          subst hm_eq; linarith
        · push Not at hstripe
          have h4M_pos : (0 : ℝ) < (4 * (M - 2) : ℕ) := Nat.cast_pos.mpr (by omega)
          have hr2_pos : 0 < r / 2 := lt_of_lt_of_le (inv_pos.mpr h4M_pos) hstripe
          obtain ⟨a₀, b₀, ha, hb, hlen, hdist⟩ :=
            exists_subinterval_in hx_34 (s := r / 2) hr2_pos (by linarith)
          refine ⟨a₀, b₀, by linarith, hb, by linarith, hdist, fun m ⟨y, hyI, hyM⟩ ↦ ?_⟩
          have hm2 : 2 ≤ m.val := by
            by_contra hlt2
            have hm_le : m.val = 0 ∨ m.val = 1 := by omega
            have hy_lt : y < 3 / 4 := by
              have := hyM.2; change y < L.left m + ((L.invWidth m : ℝ))⁻¹ at this
              rcases hm_le with h0 | h1
              · simp [L, h0] at this; linarith
              · simp [L, h1] at this; norm_num at this; linarith
            linarith [hyI.1]
          have hwle : L.cellWidth m ≤ ((4 * (M - 2) : ℕ) : ℝ)⁻¹ := by
            rw [StripeLayout.cellWidth_def]
            simp only [L, oracleBigStripeSpec_invWidth, oracleBigStripeSpec_subdiv,
              show m.val ≠ 0 by omega, show m.val ≠ 1 by omega,
              show ¬ m.val ≤ 1 by omega, ↓reduceIte, Nat.cast_mul, mul_inv]
            exact (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by exact_mod_cast hz m))
              (by positivity)).trans (by rw [mul_one])
          exact hwle.trans hstripe

end FiniteLowerHelpers

end Papers.arxiv_2511_03708
