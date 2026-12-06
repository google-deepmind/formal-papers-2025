module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_14228.ContourDecomp

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2505_14228.OscillatoryBounds
import Papers.arxiv_2505_14228.StationaryPhase

/-!
# Left-Vertical Mode Calculus and Stationary-Phase Remainder Estimates

This module develops the phase/amplitude calculus (`modePhase`, `modeAmp`), the identification
of stationary-phase main terms with `primeMainTermSummand`, and the dyadic/mid-range summation
estimates over the intervals $K_1, \dots, K_7$ used in Theorem 2, Part 2
(`arXiv:2505.14228v1`, Section 3, lines 353–406).

## Main declarations

* `Papers.arxiv_2505_14228.modePhase`, `Papers.arxiv_2505_14228.modeAmp`,
  `Papers.arxiv_2505_14228.primeMainTermSummand`: left-vertical oscillatory phase
  $(t \log n - \tau \log t)/(2\pi)$, exponential weight $e^{d\tau/t}$, and prime-power summand.
* `Papers.arxiv_2505_14228.stationaryPhase_mainTerm_eq_primeMainTermSummand`,
  `Papers.arxiv_2505_14228.norm_primeMainTermSummand_le`,
  `Papers.arxiv_2505_14228.shiftedZetaZeroPrimeMainTerm_eq_sum`: stationary-point algebra and
  summand norm bounds.
* `Papers.arxiv_2505_14228.four_tau_le_sq_of_ge`,
  `Papers.arxiv_2505_14228.norm_sum_primeMainTermSummand_Icc_le`,
  `Papers.arxiv_2505_14228.sum_Mid_log_div_mul_E_le`: boundary discrepancy bound for perturbed
  endpoints `[x', y']` and uniform stationary-phase remainder bound over the middle regime
  $K_1 \cup \dots \cup K_7$.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  - Section 3 (Eq. (17), lines 353–402): mode calculus, endpoint comparison, and
    summation over $K_1, \dots, K_7$.
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

/-! ### 1. Elementary Bounds, Monotone Summation, and Explicit Integrals -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  exact (Real.lt_log_iff_exp_lt two_pos).mpr
    (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]) |>.le

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp two_pos).mpr (by linarith [Real.exp_one_gt_d9])

private lemma two_le_log_ten : (2 : ℝ) ≤ Real.log 10 := by
  have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr
    (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1])

private lemma log_two_pi_le_two : Real.log (2 * π) ≤ 2 := by
  have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : (2.71 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
  exact (Real.log_le_iff_le_exp (by positivity)).mpr (by nlinarith [Real.pi_lt_d20])

private lemma exp_sub_exp_le_of_le {u v : ℝ} :
    Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := by
  have h2 : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  rw [h2]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u - v)]) (Real.exp_pos _).le

private lemma card_Icc_ceil_floor_le (a b : ℝ) :
    ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ max (b - a) 0 + 1 := by
  rcases lt_or_ge ⌊b⌋₊ ⌈a⌉₊ with hlt | hle
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.card_empty, Nat.cast_zero]; positivity
  · rcases lt_or_ge b 0 with hb0 | hb0
    · have hfl : ⌊b⌋₊ = 0 := Nat.floor_of_nonpos hb0.le
      rw [hfl] at hle; have hceil0 : ⌈a⌉₊ = 0 := Nat.le_zero.mp hle
      rw [hfl, hceil0, Finset.Icc_self, Finset.card_singleton, Nat.cast_one]
      linarith [le_max_right (b - a) 0]
    · have ha_le : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
      have hb_le : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb0
      rw [Nat.card_Icc, Nat.cast_sub (hle.trans (Nat.le_succ _)), Nat.succ_eq_add_one,
        Nat.cast_add, Nat.cast_one]
      linarith [le_max_left (b - a) 0]

private lemma integral_subinterval_le_of_nonneg {a b c d : ℝ} {g : ℝ → ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hcont : ContinuousOn g (Set.Icc a b))
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ g t) :
    ∫ u in c..d, g u ≤ ∫ u in a..b, g u := by
  have h1 : 0 ≤ ∫ u in a..c, g u := intervalIntegral.integral_nonneg hac fun u hu ↦
    hnn u ⟨hu.1, hu.2.trans (hcd.trans hdb)⟩
  have h2 : 0 ≤ ∫ u in d..b, g u := intervalIntegral.integral_nonneg hdb fun u hu ↦
    hnn u ⟨(hac.trans hcd).trans hu.1, hu.2⟩
  have hint_ac : IntervalIntegrable g volume a c :=
    (hcont.mono (Set.Icc_subset_Icc_right (hcd.trans hdb))).intervalIntegrable_of_Icc hac
  have hint_cd : IntervalIntegrable g volume c d :=
    (hcont.mono (Set.Icc_subset_Icc hac hdb)).intervalIntegrable_of_Icc hcd
  have hint_db : IntervalIntegrable g volume d b :=
    (hcont.mono (Set.Icc_subset_Icc_left (hac.trans hcd))).intervalIntegrable_of_Icc hdb
  have heq1 := intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cd
  have heq2 := intervalIntegral.integral_add_adjacent_intervals (hint_ac.trans hint_cd) hint_db
  linarith

private lemma sum_Icc_le_right_add_integral_of_monotoneOn
    {a b : ℝ} {A B : ℕ} {g : ℝ → ℝ} (hab : a ≤ b) (haA : a ≤ A) (hBb : (B : ℝ) ≤ b)
    (hmono : MonotoneOn g (Set.Icc a b)) (hcont : ContinuousOn g (Set.Icc a b))
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ g t) :
    ∑ n ∈ Finset.Icc A B, g n ≤ g b + ∫ u in a..b, g u := by
  rcases lt_or_ge B A with hBA | hAB
  · rw [Finset.Icc_eq_empty_of_lt hBA, Finset.sum_empty]
    have hgb : 0 ≤ g b := hnn b ⟨hab, le_rfl⟩
    have hint_nn : 0 ≤ ∫ u in a..b, g u := intervalIntegral.integral_nonneg hab hnn
    linarith
  · have hAB_real : (A : ℝ) ≤ B := by exact_mod_cast hAB
    have hsplit : Finset.Icc A B = insert B (Finset.Ico A B) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hIco_le : ∑ n ∈ Finset.Ico A B, g n ≤ ∫ u in (A : ℝ)..(B : ℝ), g u := by
      let f_int : ℕ → ℝ := fun n ↦ ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), g u
      have hterm : ∀ n ∈ Finset.Ico A B, g n ≤ f_int n := by
        intro n hn; rw [Finset.mem_Ico] at hn
        have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc a b := fun u hu ↦
          ⟨haA.trans ((Nat.cast_le.mpr hn.1).trans hu.1),
            hu.2.trans ((Nat.cast_le.mpr hn.2).trans hBb)⟩
        have hle1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
        have hmono_n : ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), g n ≤ f_int n :=
          intervalIntegral.integral_mono_on hle1 intervalIntegrable_const
            ((hcont.mono hsub).intervalIntegrable_of_Icc hle1)
            fun u hu ↦ hmono (hsub ⟨le_rfl, hle1⟩) (hsub hu) hu.1
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, one_mul] at hmono_n
        exact hmono_n
      have hsum_adj : ∑ n ∈ Finset.Ico A B, f_int n = ∫ u in (A : ℝ)..(B : ℝ), g u := by
        have hre : Finset.Ico A B = Finset.image (fun k ↦ A + k) (Finset.range (B - A)) := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨n - A, by omega, by omega⟩,
            fun ⟨k, h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩
        rw [hre, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
          (f := g) (a := fun k : ℕ ↦ ((A + k : ℕ) : ℝ)) (n := B - A) fun k hk ↦ by
            have hk1 : A + k + 1 ≤ B := by omega
            have hsub : Set.Icc ((A + k : ℕ) : ℝ) ((A + k + 1 : ℕ) : ℝ) ⊆ Set.Icc a b :=
              fun u hu ↦ ⟨haA.trans ((Nat.cast_le.mpr (Nat.le_add_right A k)).trans hu.1),
                hu.2.trans ((Nat.cast_le.mpr hk1).trans hBb)⟩
            exact (hcont.mono hsub).intervalIntegrable_of_Icc
              (Nat.cast_le.mpr (Nat.le_succ (A + k)))
        have hB_eq : ((A + (B - A) : ℕ) : ℝ) = (B : ℝ) := by exact_mod_cast Nat.add_sub_of_le hAB
        rw [Nat.add_zero, hB_eq] at hadj; rw [← hadj]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [f_int]; rw [show A + (k + 1) = (A + k) + 1 by omega]
      exact (Finset.sum_le_sum hterm).trans_eq hsum_adj
    have hgb_last : g (B : ℝ) ≤ g b := hmono ⟨haA.trans hAB_real, hBb⟩ ⟨hab, le_rfl⟩ hBb
    have hint_sub := integral_subinterval_le_of_nonneg haA hAB_real hBb hcont hnn
    linarith

/-- Antitone integral-comparison bound: for a nonnegative continuous antitone function `g` on
`[a, b]` and integers `A, B` with `a ≤ A` and `B ≤ b`, `∑ n ∈ Icc A B, g n ≤ g a + ∫ a..b, g`. -/
theorem sum_Icc_le_left_add_integral_of_antitoneOn
    {a b : ℝ} {A B : ℕ} {g : ℝ → ℝ} (hab : a ≤ b) (haA : a ≤ A) (hBb : (B : ℝ) ≤ b)
    (hanti : AntitoneOn g (Set.Icc a b)) (hcont : ContinuousOn g (Set.Icc a b))
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ g t) :
    ∑ n ∈ Finset.Icc A B, g n ≤ g a + ∫ u in a..b, g u := by
  rcases lt_or_ge B A with hBA | hAB
  · rw [Finset.Icc_eq_empty_of_lt hBA, Finset.sum_empty]
    have hga : 0 ≤ g a := hnn a ⟨le_rfl, hab⟩
    have hint_nn : 0 ≤ ∫ u in a..b, g u := intervalIntegral.integral_nonneg hab hnn
    linarith
  · have hAB_real : (A : ℝ) ≤ B := by exact_mod_cast hAB
    have hsplit : Finset.Icc A B = insert A (Finset.Ioc A B) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hIoc_le : ∑ n ∈ Finset.Ioc A B, g n ≤ ∫ u in (A : ℝ)..(B : ℝ), g u := by
      have hre : Finset.Ioc A B = Finset.image (fun k ↦ A + k + 1) (Finset.range (B - A)) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨n - A - 1, by omega, by omega⟩,
          fun ⟨k, h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [hre, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      let f_int : ℕ → ℝ := fun k ↦ ∫ u in ((A + k : ℕ) : ℝ)..((A + k + 1 : ℕ) : ℝ), g u
      have hterm : ∀ k ∈ Finset.range (B - A), g ((A + k + 1 : ℕ) : ℝ) ≤ f_int k := by
        intro k hk; rw [Finset.mem_range] at hk
        have hk1 : A + k + 1 ≤ B := by omega
        have hsub : Set.Icc ((A + k : ℕ) : ℝ) ((A + k + 1 : ℕ) : ℝ) ⊆ Set.Icc a b := fun u hu ↦
          ⟨haA.trans ((Nat.cast_le.mpr (Nat.le_add_right A k)).trans hu.1),
            hu.2.trans ((Nat.cast_le.mpr hk1).trans hBb)⟩
        have hle1 : ((A + k : ℕ) : ℝ) ≤ ((A + k + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_succ (A + k))
        have hanti_k : ∫ _ in ((A + k : ℕ) : ℝ)..((A + k + 1 : ℕ) : ℝ),
            g ((A + k + 1 : ℕ) : ℝ) ≤ f_int k :=
          intervalIntegral.integral_mono_on hle1 intervalIntegrable_const
            ((hcont.mono hsub).intervalIntegrable_of_Icc hle1)
            fun u hu ↦ hanti (hsub hu) (hsub ⟨hle1, le_rfl⟩) hu.2
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show ((A + k + 1 : ℕ) : ℝ) - ((A + k : ℕ) : ℝ) = 1 by push_cast; ring,
          one_mul] at hanti_k
        exact hanti_k
      have hsum_adj : ∑ k ∈ Finset.range (B - A), f_int k = ∫ u in (A : ℝ)..(B : ℝ), g u := by
        have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
          (f := g) (a := fun k : ℕ ↦ ((A + k : ℕ) : ℝ)) (n := B - A) fun k hk ↦ by
            have hk1 : A + k + 1 ≤ B := by omega
            have hsub : Set.Icc ((A + k : ℕ) : ℝ) ((A + k + 1 : ℕ) : ℝ) ⊆ Set.Icc a b :=
              fun u hu ↦ ⟨haA.trans ((Nat.cast_le.mpr (Nat.le_add_right A k)).trans hu.1),
                hu.2.trans ((Nat.cast_le.mpr hk1).trans hBb)⟩
            exact (hcont.mono hsub).intervalIntegrable_of_Icc
              (Nat.cast_le.mpr (Nat.le_succ (A + k)))
        have hB_eq : ((A + (B - A) : ℕ) : ℝ) = (B : ℝ) := by exact_mod_cast Nat.add_sub_of_le hAB
        rw [Nat.add_zero, hB_eq] at hadj; rw [← hadj]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [f_int]; rw [show A + (k + 1) = A + k + 1 by omega]
      exact (Finset.sum_le_sum hterm).trans_eq hsum_adj
    have hga_first : g (A : ℝ) ≤ g a := hanti ⟨le_rfl, hab⟩ ⟨haA, hAB_real.trans hBb⟩ haA
    have hint_sub := integral_subinterval_le_of_nonneg haA hAB_real hBb hcont hnn
    linarith

private lemma sum_Icc_inv_mul_sub_log_le {α δ : ℝ} {A B : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (haA : Real.exp (α - 1) ≤ A) (hBb : (B : ℝ) ≤ Real.exp (α - δ)) :
    ∑ n ∈ Finset.Icc A B, ((n : ℝ) * (α - Real.log (n : ℝ)))⁻¹ ≤
      (Real.exp 1 * Real.exp (-α)) / δ + Real.log (1 / δ) := by
  let a : ℝ := Real.exp (α - 1)
  let b : ℝ := Real.exp (α - δ)
  let g : ℝ → ℝ := fun u ↦ (u * (α - Real.log u))⁻¹
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  have hpos_u : ∀ u ∈ Set.Icc a b, 0 < u := fun u hu ↦ (Real.exp_pos _).trans_le hu.1
  have hmem_gap : ∀ u ∈ Set.Icc a b, α - Real.log u ∈ Set.Icc δ 1 := by
    intro u hu
    have hlog1 : α - 1 ≤ Real.log u := by
      have := Real.log_le_log (Real.exp_pos _) hu.1
      rwa [Real.log_exp] at this
    have hlog2 : Real.log u ≤ α - δ := by
      have := Real.log_le_log (hpos_u u hu) hu.2
      rwa [Real.log_exp] at this
    exact ⟨by linarith, by linarith⟩
  have hden_pos : ∀ u ∈ Set.Icc a b, 0 < u * (α - Real.log u) := fun u hu ↦
    mul_pos (hpos_u u hu) (hδ0.trans_le (hmem_gap u hu).1)
  have hden_anti : AntitoneOn (fun u : ℝ ↦ u * (α - Real.log u)) (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ fun u hu ↦ ?_
    · refine continuousOn_id.mul (continuousOn_const.sub ?_)
      exact Real.continuousOn_log.mono fun u hu' ↦ (hpos_u u hu').ne'
    · intro u hu
      have hu_pos : 0 < u := hpos_u u (interior_subset hu)
      have hsub : HasDerivAt (fun t : ℝ ↦ α - Real.log t) (-u⁻¹) u :=
        ((hasDerivAt_const u α).sub (Real.hasDerivAt_log hu_pos.ne')).congr_deriv (by ring)
      exact ((hasDerivAt_id u).mul hsub).differentiableAt.differentiableWithinAt
    · have hu' := interior_subset hu
      have hu_pos : 0 < u := hpos_u u hu'
      have hsub : HasDerivAt (fun t : ℝ ↦ α - Real.log t) (-u⁻¹) u :=
        ((hasDerivAt_const u α).sub (Real.hasDerivAt_log hu_pos.ne')).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun t : ℝ ↦ t * (α - Real.log t))
          (1 * (α - Real.log u) + u * (-u⁻¹)) u :=
        (hasDerivAt_id u).mul hsub
      rw [hd1.deriv, mul_neg, mul_inv_cancel₀ hu_pos.ne', one_mul]
      linarith [(hmem_gap u hu').2]
  have hg_mono : MonotoneOn g (Set.Icc a b) := fun u hu v hv huv ↦ by
    dsimp [g]
    exact inv_anti₀ (hden_pos v hv) (hden_anti hu hv huv)
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine (continuousOn_id.mul (continuousOn_const.sub ?_)).inv₀ fun u hu ↦
      (hden_pos u hu).ne'
    exact Real.continuousOn_log.mono fun u hu ↦ (hpos_u u hu).ne'
  have hg_nn : ∀ u ∈ Set.Icc a b, 0 ≤ g u := fun u hu ↦ (inv_pos.mpr (hden_pos u hu)).le
  have hsum := sum_Icc_le_right_add_integral_of_monotoneOn hab haA hBb hg_mono hg_cont hg_nn
  have hint_eq : ∫ u in a..b, g u = Real.log (1 / δ) := by
    have hderiv : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ -Real.log (α - Real.log t)) (g u) u := by
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      have hu_pos : 0 < u := hpos_u u hu
      have hgap_pos : 0 < α - Real.log u := hδ0.trans_le (hmem_gap u hu).1
      have h1 : HasDerivAt (fun t : ℝ ↦ α - Real.log t) (-u⁻¹) u :=
        ((hasDerivAt_const u α).sub (Real.hasDerivAt_log hu_pos.ne')).congr_deriv (by ring)
      have h2 := ((Real.hasDerivAt_log hgap_pos.ne').comp u h1).neg
      refine h2.congr_deriv ?_
      dsimp [g]; field_simp [hu_pos.ne', hgap_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.intervalIntegrable_of_Icc hab)]
    dsimp [a, b]
    rw [Real.log_exp, Real.log_exp, show α - (α - δ) = δ by ring,
      show α - (α - 1) = 1 by ring, Real.log_one, neg_zero, sub_zero, ← Real.log_inv, one_div]
  have hgb_le : g b ≤ (Real.exp 1 * Real.exp (-α)) / δ := by
    dsimp [g, b]
    rw [Real.log_exp, show α - (α - δ) = δ by ring]
    have hinv_exp : (Real.exp (α - δ))⁻¹ = Real.exp (δ - α) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [mul_inv, hinv_exp, show δ - α = δ + -α by ring, Real.exp_add, div_eq_mul_inv]
    have hexpδ : Real.exp δ ≤ Real.exp 1 := Real.exp_le_exp.mpr hδ1
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexpδ (Real.exp_pos _).le) (inv_pos.mpr hδ0).le
  linarith

private lemma sum_Icc_inv_mul_log_sub_le {α δ : ℝ} {A B : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (haA : Real.exp (α + δ) ≤ A) (hBb : (B : ℝ) ≤ Real.exp (α + 1)) :
    ∑ n ∈ Finset.Icc A B, ((n : ℝ) * (Real.log (n : ℝ) - α))⁻¹ ≤
      Real.exp (-α) / δ + Real.log (1 / δ) := by
  let a : ℝ := Real.exp (α + δ)
  let b : ℝ := Real.exp (α + 1)
  let g : ℝ → ℝ := fun u ↦ (u * (Real.log u - α))⁻¹
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  have hpos_u : ∀ u ∈ Set.Icc a b, 0 < u := fun u hu ↦ (Real.exp_pos _).trans_le hu.1
  have hmem_gap : ∀ u ∈ Set.Icc a b, Real.log u - α ∈ Set.Icc δ 1 := by
    intro u hu
    have hlog1 : α + δ ≤ Real.log u := by
      have := Real.log_le_log (Real.exp_pos _) hu.1
      rwa [Real.log_exp] at this
    have hlog2 : Real.log u ≤ α + 1 := by
      have := Real.log_le_log (hpos_u u hu) hu.2
      rwa [Real.log_exp] at this
    exact ⟨by linarith, by linarith⟩
  have hden_pos : ∀ u ∈ Set.Icc a b, 0 < u * (Real.log u - α) := fun u hu ↦
    mul_pos (hpos_u u hu) (hδ0.trans_le (hmem_gap u hu).1)
  have hg_anti : AntitoneOn g (Set.Icc a b) := fun u hu v hv huv ↦ by
    dsimp [g]
    refine inv_anti₀ (hden_pos u hu) ?_
    have h1 : Real.log u - α ≤ Real.log v - α :=
      sub_le_sub_right (Real.log_le_log (hpos_u u hu) huv) α
    exact mul_le_mul huv h1 (hδ0.trans_le (hmem_gap u hu).1).le (hpos_u v hv).le
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine (continuousOn_id.mul ((Real.continuousOn_log.mono fun u hu ↦ (hpos_u u hu).ne').sub
      continuousOn_const)).inv₀ fun u hu ↦ (hden_pos u hu).ne'
  have hg_nn : ∀ u ∈ Set.Icc a b, 0 ≤ g u := fun u hu ↦ (inv_pos.mpr (hden_pos u hu)).le
  have hsum := sum_Icc_le_left_add_integral_of_antitoneOn hab haA hBb hg_anti hg_cont hg_nn
  have hint_eq : ∫ u in a..b, g u = Real.log (1 / δ) := by
    have hderiv : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ Real.log (Real.log t - α)) (g u) u := by
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      have hu_pos : 0 < u := hpos_u u hu
      have hgap_pos : 0 < Real.log u - α := hδ0.trans_le (hmem_gap u hu).1
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.log t - α) u⁻¹ u :=
        (Real.hasDerivAt_log hu_pos.ne').sub_const α
      refine ((Real.hasDerivAt_log hgap_pos.ne').comp u h1).congr_deriv ?_
      dsimp [g]; field_simp [hu_pos.ne', hgap_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.intervalIntegrable_of_Icc hab)]
    dsimp [a, b]
    rw [Real.log_exp, Real.log_exp, show α + 1 - α = 1 by ring, show α + δ - α = δ by ring,
      Real.log_one, zero_sub, ← Real.log_inv, one_div]
  have hga_le : g a ≤ Real.exp (-α) / δ := by
    dsimp [g, a]
    rw [Real.log_exp, show α + δ - α = δ by ring]
    have hinv_exp : (Real.exp (α + δ))⁻¹ = Real.exp (-α) * Real.exp (-δ) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [mul_inv, hinv_exp, div_eq_mul_inv]
    have hexp_neg : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-α) * Real.exp (-δ) * δ⁻¹
        ≤ Real.exp (-α) * 1 * δ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_neg (Real.exp_pos _).le)
            (inv_pos.mpr hδ0).le
      _ = Real.exp (-α) * δ⁻¹ := by ring
  linarith

private lemma sum_Icc_log_div_le {U : ℝ} {A B : ℕ} (_hU : 1 ≤ U) (_hA : 2 ≤ A)
    (hB : (B : ℝ) ≤ Real.exp U) :
    ∑ n ∈ Finset.Icc A B, Real.log (n : ℝ) / (n : ℝ) ≤ 1 + U ^ 2 / 2 := by
  have hsplit_2 : ∑ n ∈ Finset.Icc A B, Real.log (n : ℝ) / (n : ℝ) ≤
      (if A ≤ 2 ∧ 2 ≤ B then Real.log 2 / 2 else 0) +
        ∑ n ∈ Finset.Icc (max A 3) B, Real.log (n : ℝ) / (n : ℝ) := by
    by_cases h2 : A = 2 ∧ 2 ≤ B
    · have hIcc : Finset.Icc A B = insert 2 (Finset.Icc 3 B) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmax : max A 3 = 3 := by omega
      have h2le : A ≤ 2 ∧ 2 ≤ B := ⟨h2.1.le, h2.2⟩
      rw [hIcc, Finset.sum_insert (by simp), hmax, ite_eq_left_iff.mpr (fun h ↦ (h h2le).elim)]
      norm_num
    · have hsub : Finset.Icc A B ⊆ Finset.Icc (max A 3) B := by
        intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      have hle : ∑ n ∈ Finset.Icc A B, Real.log (n : ℝ) / (n : ℝ) ≤
          ∑ n ∈ Finset.Icc (max A 3) B, Real.log (n : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦
          div_nonneg (Real.log_nonneg (by
            have hn1 : 1 ≤ n := by rw [Finset.mem_Icc] at hn; omega
            exact_mod_cast hn1)) (Nat.cast_nonneg _)
      have hnn_if : 0 ≤ (if A ≤ 2 ∧ 2 ≤ B then Real.log 2 / 2 else 0) := by
        split_ifs
        · exact div_nonneg (Real.log_nonneg one_le_two) zero_le_two
        · rfl
      linarith
  have hlog2_half : (if A ≤ 2 ∧ 2 ≤ B then Real.log 2 / 2 else 0) ≤ 1 / 2 := by
    split_ifs
    · linarith [log_two_lt_one]
    · norm_num
  rcases lt_or_ge B 3 with hB3 | hB3
  · have h_empty : Finset.Icc (max A 3) B = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h_empty, Finset.sum_empty, add_zero] at hsplit_2
    have hU2 : 0 ≤ U ^ 2 / 2 := by positivity
    linarith
  · have h3_le_expU : (3 : ℝ) ≤ Real.exp U := le_trans (by exact_mod_cast hB3) hB
    let g : ℝ → ℝ := fun u ↦ Real.log u / u
    have hg_cont : ContinuousOn g (Set.Icc 3 (Real.exp U)) :=
      (Real.continuousOn_log.mono fun u hu ↦ ne_of_gt (by linarith [hu.1])).div
        continuousOn_id fun u hu ↦ ne_of_gt (by linarith [hu.1])
    have hg_anti : AntitoneOn g (Set.Icc 3 (Real.exp U)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 3 (Real.exp U)) hg_cont ?_ fun u hu ↦ ?_
      · intro u hu
        have hu3 : 3 ≤ u := (interior_subset hu).1
        have hd : HasDerivAt g ((u⁻¹ * u - Real.log u * 1) / u ^ 2) u :=
          (Real.hasDerivAt_log (by linarith)).div (hasDerivAt_id u) (by linarith)
        exact hd.differentiableAt.differentiableWithinAt
      · have hu3 : 3 ≤ u := (interior_subset hu).1
        have hd : HasDerivAt g ((u⁻¹ * u - Real.log u * 1) / u ^ 2) u :=
          (Real.hasDerivAt_log (by linarith)).div (hasDerivAt_id u) (by linarith)
        rw [hd.deriv, inv_mul_cancel₀ (by linarith)]
        have h1_lt : 1 ≤ Real.log u := by
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) (he3.trans hu3)
          rwa [Real.log_exp] at this
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg u)
    have hg_nn : ∀ u ∈ Set.Icc 3 (Real.exp U), 0 ≤ g u := fun u hu ↦
      div_nonneg (Real.log_nonneg (by linarith [hu.1])) (by linarith [hu.1])
    have hsum := sum_Icc_le_left_add_integral_of_antitoneOn h3_le_expU
      (by exact_mod_cast le_max_right A 3) hB hg_anti hg_cont hg_nn
    have hint_eq : ∫ u in (3 : ℝ)..Real.exp U, g u = (U ^ 2 - (Real.log 3) ^ 2) / 2 := by
      have hderiv : ∀ u ∈ Set.uIcc (3 : ℝ) (Real.exp U),
          HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2 / 2) (g u) u := by
        intro u hu
        rw [Set.uIcc_of_le h3_le_expU] at hu
        have hu_ne : u ≠ 0 := by linarith [hu.1]
        have h1 := ((Real.hasDerivAt_log hu_ne).pow 2).div_const 2
        refine h1.congr_deriv ?_
        dsimp [g]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hg_cont.intervalIntegrable_of_Icc h3_le_expU)]
      rw [Real.log_exp]; ring
    have hg3_le : g 3 ≤ 1 / 2 := by
      dsimp [g]
      have hlog3 : Real.log 3 ≤ 3 / 2 := by
        have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hexp3_eq : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        have hexp3_lb : (2.7 : ℝ) ^ (3 : ℕ) < Real.exp 3 := by
          rw [hexp3_eq]; exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        have hexp_half : Real.exp (3 / 2 : ℝ) ^ (2 : ℕ) = Real.exp 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h3_exp : (3 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
          nlinarith [Real.exp_pos (3 / 2 : ℝ)]
        calc Real.log 3 ≤ Real.log (Real.exp (3 / 2 : ℝ)) := Real.log_le_log (by norm_num) h3_exp
          _ = 3 / 2 := Real.log_exp _
      linarith
    have hint_le : ∫ u in (3 : ℝ)..Real.exp U, g u ≤ U ^ 2 / 2 := by
      rw [hint_eq]; nlinarith [sq_nonneg (Real.log 3)]
    linarith

/-! ### 2. Phase/Amplitude Calculus and Left-Vertical Mode Estimates -/

/-- Oscillatory phase `(t * log n - τ * log t) / (2 * π)` of the `n`-th left-vertical mode. -/
noncomputable def modePhase (τ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (t * Real.log (n : ℝ) - τ * Real.log t) / (2 * π)

/-- Defining formula for `modePhase`. -/
theorem modePhase_def (τ : ℝ) (n : ℕ) (t : ℝ) :
    modePhase τ n t = (t * Real.log (n : ℝ) - τ * Real.log t) / (2 * π) := by rfl

/-- Exponential amplitude weight `exp (d * τ / t)` of the left-vertical mode integrals. -/
noncomputable def modeAmp (d τ : ℝ) (t : ℝ) : ℝ :=
  Real.exp (d * τ / t)

/-- Defining formula for `modeAmp`. -/
theorem modeAmp_def (d τ : ℝ) (t : ℝ) :
    modeAmp d τ t = Real.exp (d * τ / t) := by rfl

/-- Individual `n`-th summand of `shiftedZetaZeroPrimeMainTerm`. -/
noncomputable def primeMainTermSummand (τ : ℝ) (n : ℕ) : ℂ :=
  ((Complex.exp (I * ((τ : ℂ) + (Real.pi : ℂ) / 4)) *
      (τ : ℂ) ^ ((1 / 2 : ℂ) - (τ : ℂ) * I)) /
    (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
    ((((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (Real.log (n : ℝ) : ℂ) ^ ((τ : ℂ) * I)) /
      ((((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ)))

/-- Defining formula for `primeMainTermSummand`. -/
theorem primeMainTermSummand_def (τ : ℝ) (n : ℕ) :
    primeMainTermSummand τ n =
      ((Complex.exp (I * ((τ : ℂ) + (Real.pi : ℂ) / 4)) *
          (τ : ℂ) ^ ((1 / 2 : ℂ) - (τ : ℂ) * I)) /
        (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        ((((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (Real.log (n : ℝ) : ℂ) ^ ((τ : ℂ) * I)) /
          ((((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ))) := by rfl

/-- `modePhase τ n` is `C^4` on `(0, ∞)`. -/
theorem contDiffOn_modePhase (τ : ℝ) (n : ℕ) :
    ContDiffOn ℝ 4 (modePhase τ n) (Set.Ioi 0) := by
  have hlog : ContDiffOn ℝ 4 Real.log (Set.Ioi 0) :=
    Real.contDiffOn_log.mono fun t ht ↦ ne_of_gt ht
  exact ((contDiffOn_id.mul contDiffOn_const).sub (contDiffOn_const.mul hlog)).div_const _

/-- `modeAmp d τ` is `C^2` on `(0, ∞)`. -/
theorem contDiffOn_modeAmp (d τ : ℝ) :
    ContDiffOn ℝ 2 (modeAmp d τ) (Set.Ioi 0) :=
  (contDiffOn_const.div contDiffOn_id fun _ ht ↦ ne_of_gt ht).exp

/-- First derivative of `modePhase τ n` at `t > 0`. -/
theorem deriv_modePhase_eq {t : ℝ} (ht : 0 < t) (τ : ℝ) (n : ℕ) :
    deriv (modePhase τ n) t = (Real.log (n : ℝ) - τ / t) / (2 * π) := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u * Real.log (n : ℝ)) (Real.log (n : ℝ)) t := by
    simpa using (hasDerivAt_id t).mul_const (Real.log (n : ℝ))
  have h2 : HasDerivAt (fun u : ℝ ↦ τ * Real.log u) (τ / t) t := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ht.ne').const_mul τ
  exact ((h1.sub h2).div_const (2 * π)).deriv

/-- Second derivative of `modePhase τ n` at `t > 0`. -/
theorem iteratedDeriv_two_modePhase_eq {t : ℝ} (ht : 0 < t) (τ : ℝ) (n : ℕ) :
    iteratedDeriv 2 (modePhase τ n) t = τ / (2 * π * t ^ 2) := by
  have hfeq : deriv (modePhase τ n) =ᶠ[𝓝 t] fun u : ℝ ↦ (Real.log (n : ℝ) - τ / u) / (2 * π) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu ↦ deriv_modePhase_eq hu τ n
  have hd : HasDerivAt (fun u : ℝ ↦ (Real.log (n : ℝ) - τ / u) / (2 * π))
      (τ / (2 * π * t ^ 2)) t := by
    have hinv := (hasDerivAt_inv ht.ne').const_mul τ
    refine (((hasDerivAt_const t (Real.log (n : ℝ))).sub hinv).div_const (2 * π)).congr_deriv ?_
    field_simp [ht.ne', Real.pi_pos.ne']; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfeq.deriv_eq, hd.deriv]

/-- Third derivative of `modePhase τ n` at `t > 0`. -/
theorem iteratedDeriv_three_modePhase_eq {t : ℝ} (ht : 0 < t) (τ : ℝ) (n : ℕ) :
    iteratedDeriv 3 (modePhase τ n) t = -(τ / (π * t ^ 3)) := by
  have hfeq : iteratedDeriv 2 (modePhase τ n) =ᶠ[𝓝 t] fun u : ℝ ↦ τ / (2 * π * u ^ 2) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu ↦
      iteratedDeriv_two_modePhase_eq hu τ n
  have hd : HasDerivAt (fun u : ℝ ↦ τ / (2 * π * u ^ 2)) (-(τ / (π * t ^ 3))) t := by
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * π * u ^ 2) (2 * π * (2 * t)) t := hpow.const_mul _
    refine ((hasDerivAt_const t τ).div hden (by positivity)).congr_deriv ?_
    field_simp [ht.ne', Real.pi_pos.ne']; ring
  rw [iteratedDeriv_succ, hfeq.deriv_eq, hd.deriv]

/-- Fourth derivative of `modePhase τ n` at `t > 0`. -/
theorem iteratedDeriv_four_modePhase_eq {t : ℝ} (ht : 0 < t) (τ : ℝ) (n : ℕ) :
    iteratedDeriv 4 (modePhase τ n) t = (3 * τ) / (π * t ^ 4) := by
  have hfeq : iteratedDeriv 3 (modePhase τ n) =ᶠ[𝓝 t] fun u : ℝ ↦ -(τ / (π * u ^ 3)) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu ↦
      iteratedDeriv_three_modePhase_eq hu τ n
  have hd : HasDerivAt (fun u : ℝ ↦ -(τ / (π * u ^ 3))) ((3 * τ) / (π * t ^ 4)) t := by
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t)
    have hden : HasDerivAt (fun u : ℝ ↦ π * u ^ 3) (π * (3 * t ^ 2)) t := hpow.const_mul _
    refine ((hasDerivAt_const t τ).div hden (by positivity)).neg.congr_deriv ?_
    field_simp [ht.ne', Real.pi_pos.ne']; ring
  rw [iteratedDeriv_succ, hfeq.deriv_eq, hd.deriv]

/-- First derivative of `modeAmp d τ` at `t > 0`. -/
theorem deriv_modeAmp_eq {t : ℝ} (ht : 0 < t) (d τ : ℝ) :
    deriv (modeAmp d τ) t = -(d * τ / t ^ 2) * modeAmp d τ t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ d * τ / u) (-(d * τ / t ^ 2)) t := by
    have h := (hasDerivAt_inv ht.ne').const_mul (d * τ)
    refine h.congr_deriv ?_
    field_simp [ht.ne']
  exact (h1.exp).deriv.trans (by dsimp [modeAmp]; ring)

/-- Second derivative of `modeAmp d τ` at `t > 0`. -/
theorem iteratedDeriv_two_modeAmp_eq {t : ℝ} (ht : 0 < t) (d τ : ℝ) :
    iteratedDeriv 2 (modeAmp d τ) t =
      ((d * τ) ^ 2 / t ^ 4 + 2 * (d * τ) / t ^ 3) * modeAmp d τ t := by
  have hfeq : deriv (modeAmp d τ) =ᶠ[𝓝 t] fun u : ℝ ↦ -(d * τ / u ^ 2) * modeAmp d τ u :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu ↦ deriv_modeAmp_eq hu d τ
  have hamp : HasDerivAt (modeAmp d τ) (-(d * τ / t ^ 2) * modeAmp d τ t) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ d * τ / u) (-(d * τ / t ^ 2)) t := by
      have h := (hasDerivAt_inv ht.ne').const_mul (d * τ)
      refine h.congr_deriv ?_
      field_simp [ht.ne']
    exact (h1.exp).congr_deriv (by dsimp [modeAmp]; ring)
  have hfac : HasDerivAt (fun u : ℝ ↦ -(d * τ / u ^ 2)) (2 * (d * τ) / t ^ 3) t := by
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hdiv := ((hasDerivAt_const t (d * τ)).div hpow (pow_ne_zero 2 ht.ne')).neg
    refine hdiv.congr_deriv ?_
    field_simp [ht.ne']; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfeq.deriv_eq,
    show (fun u : ℝ ↦ -(d * τ / u ^ 2) * modeAmp d τ u) =
      (fun u : ℝ ↦ -(d * τ / u ^ 2)) * modeAmp d τ from rfl, (hfac.mul hamp).deriv]
  ring

/-- Identification of the stationary-phase main term of the `n`-th left-vertical mode at
`t₀ = τ / log n` with `primeMainTermSummand τ n`. -/
theorem stationaryPhase_mainTerm_eq_primeMainTermSummand
    {τ η : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 2 ≤ n) :
    ((1 / (2 * (π : ℂ))) *
        (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) : ℝ) : ℂ)) *
      ((Complex.exp ((Real.pi : ℂ) * I / 4) *
          (modeAmp (1 / 2 + η) τ (τ / Real.log (n : ℝ)) : ℂ) *
          stdExp (modePhase τ n (τ / Real.log (n : ℝ)))) /
        (((iteratedDeriv 2 (modePhase τ n) (τ / Real.log (n : ℝ))) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      primeMainTermSummand τ n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  set t₀ : ℝ := τ / Real.log (n : ℝ)
  have ht₀_pos : 0 < t₀ := div_pos hτ hlogn_pos
  have hamp_eq : modeAmp (1 / 2 + η) τ t₀ = (n : ℝ) ^ (1 / 2 + η) := by
    dsimp [modeAmp, t₀]
    have harg : (1 / 2 + η) * τ / (τ / Real.log (n : ℝ)) = (1 / 2 + η) * Real.log (n : ℝ) := by
      field_simp [hτ.ne', hlogn_pos.ne']
    rw [harg, mul_comm, Real.rpow_def_of_pos hn_pos]
  have hn_div : (n : ℝ) ^ (1 / 2 + η) / (n : ℝ) ^ (1 + η) = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [show 1 / 2 + η = (1 + η) - 1 / 2 by ring, Real.rpow_sub hn_pos, div_div, one_div]
    field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']
  have hderiv2_eq : iteratedDeriv 2 (modePhase τ n) t₀ =
      (Real.log (n : ℝ)) ^ 2 / (2 * π * τ) := by
    rw [iteratedDeriv_two_modePhase_eq ht₀_pos τ n]
    dsimp [t₀]
    field_simp [hτ.ne', hlogn_pos.ne', Real.pi_pos.ne']
  have hsqrt_deriv2 : (iteratedDeriv 2 (modePhase τ n) t₀) ^ (1 / 2 : ℝ) =
      Real.log (n : ℝ) / ((2 * π) ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ)) := by
    rw [hderiv2_eq, Real.div_rpow (sq_nonneg _) (by positivity),
      Real.mul_rpow (by positivity) hτ.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq hlogn_pos.le]
  have hstd_eq : stdExp (modePhase τ n t₀) =
      Complex.exp (I * (τ : ℂ)) * (Real.log (n : ℝ) : ℂ) ^ ((τ : ℂ) * I) *
        (τ : ℂ) ^ (-(τ : ℂ) * I) := by
    rw [stdExp_def]
    have hph : 2 * (π : ℂ) * I * (modePhase τ n t₀ : ℂ) =
        I * (τ : ℂ) + (τ : ℂ) * I * (Real.log (Real.log (n : ℝ)) : ℂ) +
          (-(τ : ℂ) * I) * (Real.log τ : ℂ) := by
      dsimp [modePhase, t₀]
      rw [Real.log_div hτ.ne' hlogn_pos.ne']
      have hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hlogn_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlogn_pos.ne'
      simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hpi_ne, hlogn_ne]
      ring
    have hlog_cpow : (Real.log (n : ℝ) : ℂ) ^ ((τ : ℂ) * I) =
        Complex.exp ((τ : ℂ) * I * (Real.log (Real.log (n : ℝ)) : ℂ)) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hlogn_pos.ne'),
        ← Complex.ofReal_log hlogn_pos.le, mul_comm]
    have hτ_cpow : (τ : ℂ) ^ (-(τ : ℂ) * I) =
        Complex.exp (-(τ : ℂ) * I * (Real.log τ : ℂ)) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hτ.ne'), ← Complex.ofReal_log hτ.le, mul_comm]
    rw [hph, Complex.exp_add, Complex.exp_add, hlog_cpow, hτ_cpow]
  have hτ_half_cpow : (τ : ℂ) ^ ((1 / 2 : ℂ) - (τ : ℂ) * I) =
      ((τ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (τ : ℂ) ^ (-(τ : ℂ) * I) := by
    have hτ_ne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
    rw [sub_eq_add_neg, cpow_add _ _ hτ_ne, neg_mul]
    congr 1
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hτ.le]
  have h2pi_half : (((2 * π) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (2 * (π : ℂ)) =
      (((2 * π) ^ (1 / 2 : ℝ) : ℝ) : ℂ)⁻¹ := by
    have hsq : ((2 * π) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 2 * π := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    have hne : (((2 * π) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hsq_c : (((2 * π) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 = 2 * (π : ℂ) := by
      exact_mod_cast hsq
    field_simp [hne]
    rw [hsq_c]
  have hexp_add : Complex.exp (I * ((τ : ℂ) + (Real.pi : ℂ) / 4)) =
      Complex.exp ((Real.pi : ℂ) * I / 4) * Complex.exp (I * (τ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hamp_eq, hsqrt_deriv2, hstd_eq]
  dsimp [primeMainTermSummand]
  rw [hτ_half_cpow, hexp_add]
  have hdiv_r : (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) : ℝ) : ℂ) *
      (((n : ℝ) ^ (1 / 2 + η) : ℝ) : ℂ) =
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        ((((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_eq_mul_div, mul_div_assoc, hn_div]
  have hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hlogn_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlogn_pos.ne'
  have hn_half_ne : (((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hn_pos _).ne'
  have hτ_half_ne : ((τ ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hτ _).ne'
  have h2pi_half_ne : (((2 * π) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  calc ((1 / (2 * (π : ℂ))) *
          (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) : ℝ) : ℂ)) *
        ((Complex.exp ((Real.pi : ℂ) * I / 4) * (((n : ℝ) ^ (1 / 2 + η) : ℝ) : ℂ) *
            (Complex.exp (I * (τ : ℂ)) * (Real.log (n : ℝ) : ℂ) ^ ((τ : ℂ) * I) *
              (τ : ℂ) ^ (-(τ : ℂ) * I))) /
          (((Real.log (n : ℝ) / ((2 * π) ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ)) : ℝ) : ℂ)))
      = ((((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) : ℝ) : ℂ) *
            (((n : ℝ) ^ (1 / 2 + η) : ℝ) : ℂ)) *
          ((Complex.exp ((Real.pi : ℂ) * I / 4) * Complex.exp (I * (τ : ℂ)) *
            (τ : ℂ) ^ (-(τ : ℂ) * I) * (Real.log (n : ℝ) : ℂ) ^ ((τ : ℂ) * I)) *
            ((((2 * π) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (2 * (π : ℂ))) *
            (((τ ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (Real.log (n : ℝ) : ℂ))) := by
          push_cast; field_simp [hpi_ne, hlogn_ne, hτ_half_ne, h2pi_half_ne]
    _ = (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ))⁻¹) *
          ((Complex.exp ((Real.pi : ℂ) * I / 4) * Complex.exp (I * (τ : ℂ)) *
            (τ : ℂ) ^ (-(τ : ℂ) * I) * (Real.log (n : ℝ) : ℂ) ^ ((τ : ℂ) * I)) *
            (((2 * π) ^ (1 / 2 : ℝ) : ℝ) : ℂ)⁻¹ *
            (((τ ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (Real.log (n : ℝ) : ℂ))) := by
          rw [hdiv_r, h2pi_half]
    _ = ((Complex.exp ((Real.pi : ℂ) * I / 4) * Complex.exp (I * (τ : ℂ)) *
            (((τ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (τ : ℂ) ^ (-(τ : ℂ) * I))) /
            (((2 * π) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
          ((((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (Real.log (n : ℝ) : ℂ) ^ ((τ : ℂ) * I)) /
            ((((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ))) := by
          field_simp [hn_half_ne, hlogn_ne, h2pi_half_ne]

/-- Pointwise norm bound `‖primeMainTermSummand τ n‖ ≤ (τ / (2 * π)) ^ (1 / 2) * n ^ (-1 / 2)` for
`τ > 0` and `n ≥ 2`. -/
theorem norm_primeMainTermSummand_le {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 2 ≤ n) :
    ‖primeMainTermSummand τ n‖ ≤
      (τ ^ (1 / 2 : ℝ) / (2 * π) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  dsimp [primeMainTermSummand]
  rw [norm_mul, norm_div, norm_mul, norm_div, norm_mul, norm_mul]
  have hexp_n : ‖Complex.exp (I * ((τ : ℂ) + (π : ℂ) / 4))‖ = 1 := by
    rw [show I * ((τ : ℂ) + (π : ℂ) / 4) = ((τ + π / 4 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hτ_n : ‖(τ : ℂ) ^ ((1 / 2 : ℂ) - (τ : ℂ) * I)‖ = τ ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hτ]
    simp
  have hlog_n : ‖(Real.log (n : ℝ) : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hlogn_pos]
    simp
  have h2pi_n : ‖(((2 * π) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ = (2 * π) ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  have hvm_n : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ =
      ArithmeticFunction.vonMangoldt n := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hnhalf_n : ‖(((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
  have hlogr_n : ‖(Real.log (n : ℝ) : ℂ)‖ = Real.log (n : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogn_pos]
  rw [hexp_n, one_mul, hτ_n, hlog_n, mul_one, h2pi_n, hvm_n, hnhalf_n, hlogr_n]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdiv : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
    (div_le_one hlogn_pos).mpr ArithmeticFunction.vonMangoldt_le_log
  calc ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ))
      = (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hn_pos.le]; ring
    _ ≤ 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := one_mul _

/-- Expansion of `shiftedZetaZeroPrimeMainTerm x y τ` as a sum of `primeMainTermSummand τ n`. -/
theorem shiftedZetaZeroPrimeMainTerm_eq_sum (x y τ : ℝ) :
    shiftedZetaZeroPrimeMainTerm x y τ =
      ∑ n ∈ Finset.Icc ⌈Real.exp (τ / y)⌉₊ ⌊Real.exp (τ / x)⌋₊, primeMainTermSummand τ n := by
  rw [shiftedZetaZeroPrimeMainTerm_def, Finset.mul_sum]
  rfl

/-! ### 3. Unconditional High-Frequency Asymptotic (Theorem 2, Part 2) -/

/-- For `(8 * K_τ) ^ 2 ≤ x` and `τ ≤ K_τ * x * log x` (`K_τ > 0`), one has `4 * τ ≤ x ^ 2`. -/
theorem four_tau_le_sq_of_ge {K_τ x τ : ℝ} (hKτ : 0 < K_τ) (hx : (8 * K_τ) ^ 2 ≤ x)
    (hτ : τ ≤ K_τ * x * Real.log x) : 4 * τ ≤ x ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hsqrt_ge : 8 * K_τ ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * K_τ)]
    exact Real.sqrt_le_sqrt hx
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      have : x = (Real.sqrt x) ^ (2 : ℕ) := (Real.sq_sqrt hx0.le).symm
      rw [this, Real.log_pow]; norm_num
    linarith
  calc 4 * τ ≤ 4 * (K_τ * x * Real.log x) := by linarith
    _ ≤ 4 * (K_τ * x * (2 * Real.sqrt x)) := by gcongr
    _ = (8 * K_τ) * x * Real.sqrt x := by ring
    _ ≤ Real.sqrt x * x * Real.sqrt x := by gcongr
    _ = x * (Real.sqrt x * Real.sqrt x) := by ring
    _ = x ^ 2 := by rw [Real.mul_self_sqrt hx0.le]; ring

/-- Perturbed-endpoint discrepancy bound for `primeMainTermSummand` over short intervals
`⌈exp (τ / b)⌉₊ ≤ n ≤ ⌊exp (τ / a)⌋₊` with `x ≤ a ≤ b ≤ y + 1` and `b - a ≤ 1`. -/
theorem norm_sum_primeMainTermSummand_Icc_le
    {c K_τ x y a b τ : ℝ} (hc0 : 0 < c) (hKτ : 0 < K_τ)
    (hx : 10 ≤ x) (hxy : x ≤ y) (hxa : x ≤ a) (hab : a ≤ b) (hby : b ≤ y + 1) (hba : b - a ≤ 1)
    (hτc : c * x * Real.log 2 ≤ τ) (hτK : τ ≤ K_τ * x * Real.log x) :
    ‖∑ n ∈ Finset.Icc ⌈Real.exp (τ / b)⌉₊ ⌊Real.exp (τ / a)⌋₊, primeMainTermSummand τ n‖ ≤
      ((Real.exp (K_τ / 2) / (c * Real.log 2) ^ (1 / 2 : ℝ)) / Real.log 2 +
        Real.exp (K_τ / 2) * (1 + (c * Real.log 2)⁻¹)) *
        shiftedZetaZeroErrorBound x y τ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hy0 : 0 < y := by linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτc
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos (by linarith)
  have hlogx_nn : 0 ≤ Real.log x := hlog2_pos.le.trans hlogx_ge
  have hτx_ge : c * Real.log 2 ≤ τ / x := (le_div_iff₀ hx0).mpr (by linarith)
  have hlog_x_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hgap_ab : τ / a - τ / b ≤ K_τ := by
    have h1 : τ / a - τ / b = τ * (b - a) / (a * b) := by field_simp [ha0.ne', hb0.ne']
    rw [h1, div_le_iff₀ (mul_pos ha0 hb0)]
    calc τ * (b - a) ≤ (K_τ * x * Real.log x) * 1 :=
          mul_le_mul hτK hba (sub_nonneg.mpr hab) (mul_nonneg (mul_nonneg hKτ.le hx0.le) hlogx_nn)
      _ ≤ K_τ * x * x := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hlog_x_le (mul_nonneg hKτ.le hx0.le)
      _ ≤ K_τ * (a * b) :=
          (mul_assoc K_τ x x).trans_le
            (mul_le_mul_of_nonneg_left (mul_le_mul hxa (hxa.trans hab) hx0.le ha0.le) hKτ.le)
  have hgap_by : τ / y - τ / b ≤ K_τ := by
    rcases le_or_gt b y with hle | hlt
    · have : τ / y ≤ τ / b := div_le_div_of_nonneg_left hτ0.le hb0 hle
      linarith
    · have h1 : τ / y - τ / b = τ * (b - y) / (y * b) := by field_simp [hy0.ne', hb0.ne']
      rw [h1, div_le_iff₀ (mul_pos hy0 hb0)]
      calc τ * (b - y) ≤ (K_τ * x * Real.log x) * 1 :=
            mul_le_mul hτK (by linarith) (by linarith)
              (mul_nonneg (mul_nonneg hKτ.le hx0.le) hlogx_nn)
        _ ≤ K_τ * x * x := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hlog_x_le (mul_nonneg hKτ.le hx0.le)
        _ ≤ K_τ * (y * b) :=
            (mul_assoc K_τ x x).trans_le
              (mul_le_mul_of_nonneg_left
                (mul_le_mul hxy (hxy.trans hlt.le) hx0.le hy0.le) hKτ.le)
  have hterm : ∀ n ∈ Finset.Icc ⌈Real.exp (τ / b)⌉₊ ⌊Real.exp (τ / a)⌋₊,
      ‖primeMainTermSummand τ n‖ ≤
        (τ ^ (1 / 2 : ℝ) / (2 * π) ^ (1 / 2 : ℝ)) * Real.exp (-τ / (2 * b)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hna : Real.exp (τ / b) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn.1)
    have h1_lt : 1 < Real.exp (τ / b) := Real.one_lt_exp_iff.mpr (div_pos hτ0 hb0)
    have hn2 : 2 ≤ n := by
      by_contra hlt; push Not at hlt
      have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
      linarith
    refine (norm_primeMainTermSummand_le hτ0 hn2).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Real.exp (τ / b)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (Real.exp_pos _).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (Real.exp_pos _) _)
        (Real.rpow_le_rpow (Real.exp_pos _).le hna (by norm_num))
    refine hrpow.trans_eq ?_
    rw [← Real.exp_mul]
    congr 1; ring
  have hcard : ((Finset.Icc ⌈Real.exp (τ / b)⌉₊ ⌊Real.exp (τ / a)⌋₊).card : ℝ) ≤
      Real.exp (τ / a) * (τ / x ^ 2) + 1 := by
    have hc1 := card_Icc_ceil_floor_le (Real.exp (τ / b)) (Real.exp (τ / a))
    have hdiff : Real.exp (τ / a) - Real.exp (τ / b) ≤ Real.exp (τ / a) * (τ / x ^ 2) := by
      refine exp_sub_exp_le_of_le.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h_eq : τ / a - τ / b = τ * (b - a) / (a * b) := by field_simp [ha0.ne', hb0.ne']
      rw [h_eq]
      exact div_le_div₀ (by positivity)
        ((mul_le_mul_of_nonneg_left hba hτ0.le).trans_eq (mul_one τ))
        (by positivity)
        (by rw [sq]; exact mul_le_mul hxa (hxa.trans hab) hx0.le ha0.le)
    have hmax : max (Real.exp (τ / a) - Real.exp (τ / b)) 0 ≤ Real.exp (τ / a) * (τ / x ^ 2) :=
      max_le hdiff (by positivity)
    linarith
  have h2pi_ge1 : (1 : ℝ) ≤ (2 * π) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
  have hnorm_sum : ‖∑ n ∈ Finset.Icc ⌈Real.exp (τ / b)⌉₊ ⌊Real.exp (τ / a)⌋₊,
        primeMainTermSummand τ n‖ ≤
      (Real.exp (τ / a) * (τ / x ^ 2) + 1) *
        (τ ^ (1 / 2 : ℝ) * Real.exp (-τ / (2 * b))) := by
    calc ‖∑ n ∈ Finset.Icc _ _, primeMainTermSummand τ n‖
        ≤ ∑ n ∈ Finset.Icc _ _, ‖primeMainTermSummand τ n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc ⌈Real.exp (τ / b)⌉₊ ⌊Real.exp (τ / a)⌋₊,
            ((τ ^ (1 / 2 : ℝ) / (2 * π) ^ (1 / 2 : ℝ)) * Real.exp (-τ / (2 * b))) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc ⌈Real.exp (τ / b)⌉₊ ⌊Real.exp (τ / a)⌋₊).card : ℝ) *
            ((τ ^ (1 / 2 : ℝ) / (2 * π) ^ (1 / 2 : ℝ)) * Real.exp (-τ / (2 * b))) := by
          simp
      _ ≤ (Real.exp (τ / a) * (τ / x ^ 2) + 1) *
            (τ ^ (1 / 2 : ℝ) * Real.exp (-τ / (2 * b))) := by
          refine mul_le_mul hcard ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (div_le_self (Real.rpow_nonneg hτ0.le _) h2pi_ge1) (Real.exp_pos _).le
  have hpart1 : (Real.exp (τ / a) * (τ / x ^ 2)) *
        (τ ^ (1 / 2 : ℝ) * Real.exp (-τ / (2 * b))) ≤
      (Real.exp (K_τ / 2) / (c * Real.log 2) ^ (1 / 2 : ℝ) / Real.log 2) *
        shiftedZetaZeroErrorBound x y τ := by
    have hexp_ab : Real.exp (τ / a) * Real.exp (-τ / (2 * b)) ≤
        Real.exp (K_τ / 2) * Real.exp (τ / (2 * x)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have ha_le_x : τ / (2 * a) ≤ τ / (2 * x) :=
        div_le_div_of_nonneg_left hτ0.le (by positivity) (by linarith)
      linarith [show τ / a + -τ / (2 * b) = τ / (2 * a) + (τ / a - τ / b) / 2 by ring]
    have hτ32 : τ ^ (1 / 2 : ℝ) * (τ / x ^ 2) ≤
        ((c * Real.log 2) ^ (-(1 / 2 : ℝ)) / Real.log 2) * ((τ / x) ^ 2 * Real.log x) := by
      have h1 : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2_pos).mpr hlogx_ge
      have h_x_ge1 : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hx_sq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx0.le]
      have h_rpow : τ ^ (1 / 2 : ℝ) * (τ / x ^ 2) =
          (τ / x) ^ (3 / 2 : ℝ) * (x ^ (1 / 2 : ℝ))⁻¹ := by
        rw [Real.div_rpow hτ0.le hx0.le, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
          Real.rpow_add hτ0, Real.rpow_add hx0, Real.rpow_one, Real.rpow_one]
        field_simp [hx0.ne', (Real.rpow_pos_of_pos hx0 _).ne']
        rw [hx_sq]
      have h_rpow_ub : (τ / x) ^ (3 / 2 : ℝ) ≤
          (c * Real.log 2) ^ (-(1 / 2 : ℝ)) * (τ / x) ^ 2 := by
        have hinv : (τ / x) ^ (-(1 / 2 : ℝ)) ≤ (c * Real.log 2) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hτx_ge (by norm_num))
        have hmul := mul_le_mul_of_nonneg_right hinv (sq_nonneg (τ / x))
        refine le_of_eq_of_le ?_ hmul
        rw [show (τ / x) ^ 2 = (τ / x) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add (by positivity)]
        congr 1; norm_num
      calc τ ^ (1 / 2 : ℝ) * (τ / x ^ 2)
          = (τ / x) ^ (3 / 2 : ℝ) * (x ^ (1 / 2 : ℝ))⁻¹ := h_rpow
        _ ≤ ((c * Real.log 2) ^ (-(1 / 2 : ℝ)) * (τ / x) ^ 2) * 1 :=
            mul_le_mul h_rpow_ub (inv_le_one_of_one_le₀ h_x_ge1) (by positivity) (by positivity)
        _ ≤ ((c * Real.log 2) ^ (-(1 / 2 : ℝ)) * (τ / x) ^ 2) * (Real.log x / Real.log 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((c * Real.log 2) ^ (-(1 / 2 : ℝ)) / Real.log 2) * ((τ / x) ^ 2 * Real.log x) := by
            ring
    have herr1 : Real.exp (τ / (2 * x)) * ((τ / x) ^ 2 * Real.log x) ≤
        shiftedZetaZeroErrorBound x y τ := by
      rw [shiftedZetaZeroErrorBound_def]
      have h1 : Real.exp (τ / (2 * x)) * ((τ / x) ^ 2 * Real.log x) ≤
          Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (Real.exp_pos _).le
      exact le_add_of_le_of_nonneg h1 (by positivity)
    have hrw : (c * Real.log 2) ^ (-(1 / 2 : ℝ)) = ((c * Real.log 2) ^ (1 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg (by positivity) _
    calc (Real.exp (τ / a) * (τ / x ^ 2)) * (τ ^ (1 / 2 : ℝ) * Real.exp (-τ / (2 * b)))
        = (Real.exp (τ / a) * Real.exp (-τ / (2 * b))) * (τ ^ (1 / 2 : ℝ) * (τ / x ^ 2)) := by
          ring
      _ ≤ (Real.exp (K_τ / 2) * Real.exp (τ / (2 * x))) *
            (((c * Real.log 2) ^ (-(1 / 2 : ℝ)) / Real.log 2) * ((τ / x) ^ 2 * Real.log x)) :=
          mul_le_mul hexp_ab hτ32 (by positivity) (by positivity)
      _ = (Real.exp (K_τ / 2) / (c * Real.log 2) ^ (1 / 2 : ℝ) / Real.log 2) *
            (Real.exp (τ / (2 * x)) * ((τ / x) ^ 2 * Real.log x)) := by
          rw [hrw]; ring
      _ ≤ (Real.exp (K_τ / 2) / (c * Real.log 2) ^ (1 / 2 : ℝ) / Real.log 2) *
            shiftedZetaZeroErrorBound x y τ :=
          mul_le_mul_of_nonneg_left herr1 (by positivity)
  have hpart2 : 1 * (τ ^ (1 / 2 : ℝ) * Real.exp (-τ / (2 * b))) ≤
      (Real.exp (K_τ / 2) * (1 + (c * Real.log 2)⁻¹)) * shiftedZetaZeroErrorBound x y τ := by
    have hexp_by : Real.exp (-τ / (2 * b)) ≤
        Real.exp (K_τ / 2) * Real.exp (τ / (2 * x) - τ / y) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hxy_inv : τ / (2 * y) ≤ τ / (2 * x) :=
        div_le_div_of_nonneg_left hτ0.le (by positivity) (by linarith)
      linarith [show -τ / (2 * b) = -τ / (2 * y) + (τ / y - τ / b) / 2 by ring,
        show τ / (2 * y) - τ / y = -τ / (2 * y) by ring]
    have h1_le_τx : 1 ≤ (c * Real.log 2)⁻¹ * (τ / x) := by
      have := mul_le_mul_of_nonneg_left hτx_ge (inv_pos.mpr (mul_pos hc0 hlog2_pos)).le
      rwa [inv_mul_cancel₀ (mul_pos hc0 hlog2_pos).ne'] at this
    have herr2 : τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x) - τ / y) * (τ / x) ≤
        shiftedZetaZeroErrorBound x y τ := by
      rw [shiftedZetaZeroErrorBound_def]
      exact le_add_of_nonneg_left (by positivity)
    calc 1 * (τ ^ (1 / 2 : ℝ) * Real.exp (-τ / (2 * b)))
        ≤ (1 + (c * Real.log 2)⁻¹) * (τ / x) *
            (τ ^ (1 / 2 : ℝ) * (Real.exp (K_τ / 2) * Real.exp (τ / (2 * x) - τ / y))) := by
          have hτx_le : 1 ≤ (1 + (c * Real.log 2)⁻¹) * (τ / x) :=
            h1_le_τx.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          exact mul_le_mul hτx_le (mul_le_mul_of_nonneg_left hexp_by (by positivity))
            (by positivity) (by positivity)
      _ = (Real.exp (K_τ / 2) * (1 + (c * Real.log 2)⁻¹)) *
            (τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x) - τ / y) * (τ / x)) := by ring
      _ ≤ (Real.exp (K_τ / 2) * (1 + (c * Real.log 2)⁻¹)) * shiftedZetaZeroErrorBound x y τ :=
          mul_le_mul_of_nonneg_left herr2 (by positivity)
  linarith [hnorm_sum, show (Real.exp (τ / a) * (τ / x ^ 2) + 1) *
      (τ ^ (1 / 2 : ℝ) * Real.exp (-τ / (2 * b))) =
      (Real.exp (τ / a) * (τ / x ^ 2)) * (τ ^ (1 / 2 : ℝ) * Real.exp (-τ / (2 * b))) +
        1 * (τ ^ (1 / 2 : ℝ) * Real.exp (-τ / (2 * b))) by ring]

private lemma sum_Mid_ptwise_le {x α δ τ : ℝ} (hx0 : 0 < x) (hτ0 : 0 < τ) (hδ_pos : 0 < δ)
    (hα_nn : 0 ≤ α) (hα_le : α ≤ τ / x) (Mid : Finset ℕ) (hMid : ∀ n ∈ Mid, 2 ≤ n) :
    let S_L : Finset ℕ := Finset.Icc (max 2 ⌈Real.exp (α - 1)⌉₊) ⌊Real.exp (α - δ)⌋₊
    let S_N : Finset ℕ := Finset.Icc (max 2 ⌈Real.exp (α - δ)⌉₊) ⌊Real.exp (α + δ)⌋₊
    let S_R : Finset ℕ := Finset.Icc (max 2 ⌈Real.exp (α + δ)⌉₊) ⌊Real.exp (α + 1)⌋₊
    ∀ n ∈ Mid,
      (Real.log (n : ℝ) / (n : ℝ)) *
          (max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)))⁻¹ ≤
        (2 * π * (Real.log (n : ℝ) / (n : ℝ))) +
        (if n ∈ S_L then 2 * π * (τ / x) * ((n : ℝ) * (α - Real.log (n : ℝ)))⁻¹ else 0) +
        (if n ∈ S_N then (Real.log (n : ℝ) / (n : ℝ)) * (x / τ ^ (1 / 2 : ℝ)) else 0) +
        (if n ∈ S_R then 2 * π * (α + 1) * ((n : ℝ) * (Real.log (n : ℝ) - α))⁻¹ else 0) := by
  intro S_L S_N S_R n hn
  have hn2 : 2 ≤ n := hMid n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hgap_L : ∀ m ∈ S_L, δ ≤ α - Real.log (m : ℝ) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans
        (Finset.mem_Icc.mp hm).1))
    have hmb : (m : ℝ) ≤ Real.exp (α - δ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (Real.exp_pos _).le)
    have := Real.log_le_log hm_pos hmb; rw [Real.log_exp] at this; linarith
  have hgap_R : ∀ m ∈ S_R, δ ≤ Real.log (m : ℝ) - α := fun m hm ↦ by
    have hma : Real.exp (α + δ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (Finset.mem_Icc.mp hm).1))
    have := Real.log_le_log (Real.exp_pos _) hma; rw [Real.log_exp] at this; linarith
  have hgF_nn : 0 ≤ 2 * π * (Real.log (n : ℝ) / (n : ℝ)) := by positivity
  have hgL_nn : 0 ≤ if n ∈ S_L then
      2 * π * (τ / x) * ((n : ℝ) * (α - Real.log (n : ℝ)))⁻¹ else 0 := by
    split_ifs with h
    · have := hδ_pos.trans_le (hgap_L n h); positivity
    · rfl
  have hgN_nn : 0 ≤ if n ∈ S_N then
      (Real.log (n : ℝ) / (n : ℝ)) * (x / τ ^ (1 / 2 : ℝ)) else 0 := by
    split_ifs <;> positivity
  have hgR_nn : 0 ≤ if n ∈ S_R then
      2 * π * (α + 1) * ((n : ℝ) * (Real.log (n : ℝ) - α))⁻¹ else 0 := by
    split_ifs with h
    · have := hδ_pos.trans_le (hgap_R n h); positivity
    · rfl
  rcases le_or_gt 1 |Real.log (n : ℝ) - α| with hfar | hclose
  · have hE_far : (max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)))⁻¹ ≤ 2 * π := by
      have h1 : 1 / (2 * π) ≤
          max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)) :=
        le_trans (div_le_div_of_nonneg_right hfar (by positivity)) (le_max_right _ _)
      exact (inv_anti₀ (by positivity) h1).trans_eq (by rw [one_div, inv_inv])
    have hmain : (Real.log (n : ℝ) / (n : ℝ)) *
          (max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)))⁻¹ ≤
        2 * π * (Real.log (n : ℝ) / (n : ℝ)) := by
      rw [mul_comm (2 * π)]
      exact mul_le_mul_of_nonneg_left hE_far (div_nonneg hlogn_nn hn_pos.le)
    linarith
  · rw [abs_lt] at hclose
    rcases le_or_gt (Real.log (n : ℝ)) (α - δ) with hL | hgeL
    · have hlo : Real.exp (α - 1) ≤ (n : ℝ) :=
        (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hn_pos)
      have hhi : (n : ℝ) ≤ Real.exp (α - δ) :=
        (Real.exp_log hn_pos).symm.trans_le (Real.exp_le_exp.mpr hL)
      have hn_mem : n ∈ S_L := Finset.mem_Icc.mpr
        ⟨max_le hn2 (Nat.ceil_le.mpr hlo), Nat.le_floor hhi⟩
      have hgap : δ ≤ α - Real.log (n : ℝ) := by linarith
      have hE_L : (max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)))⁻¹ ≤
          (2 * π) / (α - Real.log (n : ℝ)) := by
        have h1 : (α - Real.log (n : ℝ)) / (2 * π) ≤
            max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)) := by
          rw [abs_of_nonpos (by linarith), neg_sub]; exact le_max_right _ _
        exact (inv_anti₀ (div_pos (hδ_pos.trans_le hgap) (by positivity)) h1).trans_eq
          (by rw [inv_div])
      have hmain : (Real.log (n : ℝ) / (n : ℝ)) *
            (max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)))⁻¹ ≤
          if n ∈ S_L then 2 * π * (τ / x) * ((n : ℝ) * (α - Real.log (n : ℝ)))⁻¹ else 0 := by
        rw [ite_eq_left_iff.mpr fun h ↦ (h hn_mem).elim]
        have hlog_ub : Real.log (n : ℝ) ≤ τ / x := by linarith
        calc (Real.log (n : ℝ) / (n : ℝ)) * _
            ≤ (Real.log (n : ℝ) / (n : ℝ)) * ((2 * π) / (α - Real.log (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hE_L (by positivity)
          _ = (2 * π * Real.log (n : ℝ)) * ((n : ℝ) * (α - Real.log (n : ℝ)))⁻¹ := by
              rw [mul_inv]; ring
          _ ≤ (2 * π * (τ / x)) * ((n : ℝ) * (α - Real.log (n : ℝ)))⁻¹ := by
              gcongr; exact (inv_pos.mpr (mul_pos hn_pos (hδ_pos.trans_le hgap))).le
          _ = 2 * π * (τ / x) * ((n : ℝ) * (α - Real.log (n : ℝ)))⁻¹ := by ring
      linarith
    · rcases le_or_gt (Real.log (n : ℝ)) (α + δ) with hN | hR
      · have hlo : Real.exp (α - δ) ≤ (n : ℝ) :=
          (Real.exp_le_exp.mpr hgeL.le).trans_eq (Real.exp_log hn_pos)
        have hhi : (n : ℝ) ≤ Real.exp (α + δ) :=
          (Real.exp_log hn_pos).symm.trans_le (Real.exp_le_exp.mpr hN)
        have hn_mem : n ∈ S_N := Finset.mem_Icc.mpr
          ⟨max_le hn2 (Nat.ceil_le.mpr hlo), Nat.le_floor hhi⟩
        have hE_N : (max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)))⁻¹ ≤
            x / τ ^ (1 / 2 : ℝ) :=
          (inv_anti₀ (div_pos (Real.rpow_pos_of_pos hτ0 _) hx0)
            (le_max_left _ _)).trans_eq (by rw [inv_div])
        have hmain : (Real.log (n : ℝ) / (n : ℝ)) *
              (max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)))⁻¹ ≤
            if n ∈ S_N then (Real.log (n : ℝ) / (n : ℝ)) * (x / τ ^ (1 / 2 : ℝ)) else 0 := by
          rw [ite_eq_left_iff.mpr fun h ↦ (h hn_mem).elim]
          exact mul_le_mul_of_nonneg_left hE_N (by positivity)
        linarith
      · have hlo : Real.exp (α + δ) ≤ (n : ℝ) :=
          (Real.exp_le_exp.mpr hR.le).trans_eq (Real.exp_log hn_pos)
        have hhi : (n : ℝ) ≤ Real.exp (α + 1) :=
          (Real.exp_log hn_pos).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
        have hn_mem : n ∈ S_R := Finset.mem_Icc.mpr
          ⟨max_le hn2 (Nat.ceil_le.mpr hlo), Nat.le_floor hhi⟩
        have hgap : δ ≤ Real.log (n : ℝ) - α := by linarith
        have hE_R : (max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)))⁻¹ ≤
            (2 * π) / (Real.log (n : ℝ) - α) := by
          have h1 : (Real.log (n : ℝ) - α) / (2 * π) ≤
              max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)) := by
            rw [abs_of_pos (hδ_pos.trans_le hgap)]; exact le_max_right _ _
          exact (inv_anti₀ (div_pos (hδ_pos.trans_le hgap) (by positivity)) h1).trans_eq
            (by rw [inv_div])
        have hmain : (Real.log (n : ℝ) / (n : ℝ)) *
              (max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)))⁻¹ ≤
            if n ∈ S_R then 2 * π * (α + 1) * ((n : ℝ) * (Real.log (n : ℝ) - α))⁻¹ else 0 := by
          rw [ite_eq_left_iff.mpr fun h ↦ (h hn_mem).elim]
          have hlog_ub : Real.log (n : ℝ) ≤ α + 1 := by linarith
          calc (Real.log (n : ℝ) / (n : ℝ)) * _
              ≤ (Real.log (n : ℝ) / (n : ℝ)) * ((2 * π) / (Real.log (n : ℝ) - α)) :=
                mul_le_mul_of_nonneg_left hE_R (by positivity)
            _ = (2 * π * Real.log (n : ℝ)) * ((n : ℝ) * (Real.log (n : ℝ) - α))⁻¹ := by
                rw [mul_inv]; ring
            _ ≤ (2 * π * (α + 1)) * ((n : ℝ) * (Real.log (n : ℝ) - α))⁻¹ := by
                gcongr; exact (inv_pos.mpr (mul_pos hn_pos (hδ_pos.trans_le hgap))).le
            _ = 2 * π * (α + 1) * ((n : ℝ) * (Real.log (n : ℝ) - α))⁻¹ := by ring
        linarith

private lemma sum_Mid_L_le {K_y C_log x t_end τ : ℝ} (Mid : Finset ℕ) (hx0 : 0 < x)
    (ht0 : 0 < t_end) (hτ0 : 0 < τ) (htK : t_end ≤ (K_y + 1) * x)
    (hlogx_nn : 0 ≤ Real.log x) (_hC_log : 0 ≤ C_log)
    (hδ_pos : 0 < τ ^ (1 / 2 : ℝ) / t_end) (hδ_le1 : τ ^ (1 / 2 : ℝ) / t_end ≤ 1)
    (hlog_inv_δ : Real.log (1 / (τ ^ (1 / 2 : ℝ) / t_end)) ≤ C_log * Real.log x) :
    let α : ℝ := τ / t_end
    let δ : ℝ := τ ^ (1 / 2 : ℝ) / t_end
    let S_L : Finset ℕ := Finset.Icc (max 2 ⌈Real.exp (α - 1)⌉₊) ⌊Real.exp (α - δ)⌋₊
    ∑ n ∈ Mid, (if n ∈ S_L then
        2 * π * (τ / x) * ((n : ℝ) * (α - Real.log (n : ℝ)))⁻¹ else 0) ≤
      (2 * π * max (Real.exp 1 * (K_y + 1)) C_log) *
        ((τ / x) * Real.log x + τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by
  intro α δ S_L
  have hgap_L : ∀ n ∈ S_L, δ ≤ α - Real.log (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans
        (Finset.mem_Icc.mp hn).1))
    have hnb : (n : ℝ) ≤ Real.exp (α - δ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (Real.exp_pos _).le)
    have := Real.log_le_log hn_pos hnb; rw [Real.log_exp] at this; linarith
  have hsub : ∑ n ∈ Mid, (if n ∈ S_L then
        2 * π * (τ / x) * ((n : ℝ) * (α - Real.log (n : ℝ)))⁻¹ else 0) ≤
      ∑ n ∈ S_L, 2 * π * (τ / x) * ((n : ℝ) * (α - Real.log (n : ℝ)))⁻¹ := by
    rw [Finset.sum_ite_mem, Finset.inter_comm]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun n hn _ ↦ by
      have := hδ_pos.trans_le (hgap_L n hn); positivity
  rw [← Finset.mul_sum] at hsub
  have hs : ∑ n ∈ S_L, ((n : ℝ) * (α - Real.log (n : ℝ)))⁻¹ ≤
      (Real.exp 1 * Real.exp (-α)) / δ + Real.log (1 / δ) :=
    sum_Icc_inv_mul_sub_log_le hδ_pos hδ_le1
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
      (Nat.floor_le (Real.exp_pos _).le)
  have hτxδ : (τ / x) * (Real.exp 1 * Real.exp (-α) / δ) ≤
      (Real.exp 1 * (K_y + 1)) * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by
    have hsq : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hτ0.le]
    have heq : (τ / x) / δ = (t_end / x) * τ ^ (1 / 2 : ℝ) := by
      calc (τ / x) / (τ ^ (1 / 2 : ℝ) / t_end)
          = ((τ ^ (1 / 2 : ℝ)) ^ 2 / x) / (τ ^ (1 / 2 : ℝ) / t_end) := by rw [hsq]
        _ = (t_end / x) * τ ^ (1 / 2 : ℝ) := by
            field_simp [hx0.ne', ht0.ne', (Real.rpow_pos_of_pos hτ0 _).ne']
    have htx : t_end / x ≤ K_y + 1 := (div_le_iff₀ hx0).mpr htK
    calc (τ / x) * (Real.exp 1 * Real.exp (-α) / δ)
        = Real.exp 1 * ((t_end / x) * τ ^ (1 / 2 : ℝ)) * Real.exp (-α) := by rw [← heq]; ring
      _ ≤ Real.exp 1 * ((K_y + 1) * τ ^ (1 / 2 : ℝ)) * Real.exp (-α) := by gcongr
      _ = (Real.exp 1 * (K_y + 1)) * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by ring
  have hsum_nn : 0 ≤ (τ / x) * Real.log x := by positivity
  have hexp_nn : 0 ≤ τ ^ (1 / 2 : ℝ) * Real.exp (-α) := by positivity
  calc ∑ n ∈ Mid, _
      ≤ 2 * π * (τ / x) * ((Real.exp 1 * Real.exp (-α)) / δ + Real.log (1 / δ)) :=
        hsub.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = 2 * π * ((τ / x) * (Real.exp 1 * Real.exp (-α) / δ) + (τ / x) * Real.log (1 / δ)) := by
        ring
    _ ≤ 2 * π * ((Real.exp 1 * (K_y + 1)) * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) +
          (τ / x) * (C_log * Real.log x)) := by gcongr
    _ = 2 * π * ((Real.exp 1 * (K_y + 1)) * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) +
          C_log * ((τ / x) * Real.log x)) := by ring
    _ ≤ 2 * π * (max (Real.exp 1 * (K_y + 1)) C_log * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) +
          max (Real.exp 1 * (K_y + 1)) C_log * ((τ / x) * Real.log x)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nn)) (by positivity)
    _ = (2 * π * max (Real.exp 1 * (K_y + 1)) C_log) *
          ((τ / x) * Real.log x + τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by ring

private lemma sum_Mid_N_le {cτ x t_end τ : ℝ} (Mid : Finset ℕ) (hcτ_pos : 0 < cτ)
    (hx0 : 0 < x) (ht0 : 0 < t_end) (hτ0 : 0 < τ) (hxt : x ≤ t_end) (hτx_ge : cτ ≤ τ / x)
    (h1_le_τx : 1 ≤ cτ⁻¹ * (τ / x)) (hα_le : τ / t_end ≤ τ / x)
    (hδ_le1 : τ ^ (1 / 2 : ℝ) / t_end ≤ 1) :
    let α : ℝ := τ / t_end
    let δ : ℝ := τ ^ (1 / 2 : ℝ) / t_end
    let S_N : Finset ℕ := Finset.Icc (max 2 ⌈Real.exp (α - δ)⌉₊) ⌊Real.exp (α + δ)⌋₊
    ∑ n ∈ Mid, (if n ∈ S_N then (Real.log (n : ℝ) / (n : ℝ)) * (x / τ ^ (1 / 2 : ℝ)) else 0) ≤
      (2 * (Real.exp 1) ^ 2 * (1 + cτ⁻¹) * cτ⁻¹) * (τ / x) ^ 2 +
        (Real.exp 1 * (1 + cτ⁻¹)) * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by
  intro α δ S_N
  have hα_nn : 0 ≤ α := div_nonneg hτ0.le ht0.le
  have hδ_nn : 0 ≤ δ := div_nonneg (Real.rpow_nonneg hτ0.le _) ht0.le
  have hsub : ∑ n ∈ Mid, (if n ∈ S_N then
        (Real.log (n : ℝ) / (n : ℝ)) * (x / τ ^ (1 / 2 : ℝ)) else 0) ≤
      ∑ n ∈ S_N, (Real.log (n : ℝ) / (n : ℝ)) * (x / τ ^ (1 / 2 : ℝ)) := by
    rw [Finset.sum_ite_mem, Finset.inter_comm]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun n hn _ ↦ by
      have hn2 : 2 ≤ n := (le_max_left _ _).trans (Finset.mem_Icc.mp hn).1
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      positivity
  have hterm_N : ∀ n ∈ S_N,
      (Real.log (n : ℝ) / (n : ℝ)) * (x / τ ^ (1 / 2 : ℝ)) ≤
        ((α + 1) * Real.exp 1 * Real.exp (-α)) * (x / τ ^ (1 / 2 : ℝ)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hna : Real.exp (α - δ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn.1))
    have hnb : (n : ℝ) ≤ Real.exp (α + δ) :=
      (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (Real.exp_pos _).le)
    have hn_pos : (0 : ℝ) < n := (Real.exp_pos _).trans_le hna
    have hlog_le : Real.log (n : ℝ) ≤ α + 1 := by
      have := Real.log_le_log hn_pos hnb; rw [Real.log_exp] at this; linarith
    have hinv_le : (n : ℝ)⁻¹ ≤ Real.exp 1 * Real.exp (-α) := by
      calc (n : ℝ)⁻¹ ≤ (Real.exp (α - δ))⁻¹ := inv_anti₀ (Real.exp_pos _) hna
        _ = Real.exp δ * Real.exp (-α) := by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 1 * Real.exp (-α) := by gcongr
    calc (Real.log (n : ℝ) / (n : ℝ)) * (x / τ ^ (1 / 2 : ℝ))
        = (Real.log (n : ℝ) * (n : ℝ)⁻¹) * (x / τ ^ (1 / 2 : ℝ)) := by rw [div_eq_mul_inv]
      _ ≤ ((α + 1) * (Real.exp 1 * Real.exp (-α))) * (x / τ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hlog_le hinv_le (inv_nonneg.mpr hn_pos.le) (by positivity))
            (by positivity)
      _ = ((α + 1) * Real.exp 1 * Real.exp (-α)) * (x / τ ^ (1 / 2 : ℝ)) := by ring
  have hcard_N : (S_N.card : ℝ) ≤ 2 * Real.exp 1 * Real.exp α * δ + 1 := by
    have hc1 : (S_N.card : ℝ) ≤
        ((Finset.Icc ⌈Real.exp (α - δ)⌉₊ ⌊Real.exp (α + δ)⌋₊).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.Icc_subset_Icc (le_max_right _ _) le_rfl))
    have hc2 := card_Icc_ceil_floor_le (Real.exp (α - δ)) (Real.exp (α + δ))
    have hdiff : Real.exp (α + δ) - Real.exp (α - δ) ≤ 2 * Real.exp 1 * Real.exp α * δ := by
      calc Real.exp (α + δ) - Real.exp (α - δ)
          ≤ Real.exp (α + δ) * (2 * δ) := exp_sub_exp_le_of_le.trans_eq (by ring)
        _ = 2 * Real.exp δ * Real.exp α * δ := by rw [Real.exp_add]; ring
        _ ≤ 2 * Real.exp 1 * Real.exp α * δ := by gcongr
    linarith [max_le hdiff (by positivity : 0 ≤ 2 * Real.exp 1 * Real.exp α * δ)]
  have hsum_N : ∑ n ∈ S_N, (Real.log (n : ℝ) / (n : ℝ)) * (x / τ ^ (1 / 2 : ℝ)) ≤
      (2 * Real.exp 1 * Real.exp α * δ + 1) *
        (((α + 1) * Real.exp 1 * Real.exp (-α)) * (x / τ ^ (1 / 2 : ℝ))) := by
    calc ∑ n ∈ S_N, _
        ≤ ∑ _n ∈ S_N, (((α + 1) * Real.exp 1 * Real.exp (-α)) * (x / τ ^ (1 / 2 : ℝ))) :=
          Finset.sum_le_sum hterm_N
      _ = (S_N.card : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard_N (by positivity)
  have hxt_div : x / t_end ≤ 1 := (div_le_one ht0).mpr hxt
  have hmain_part : (2 * Real.exp 1 * Real.exp α * δ) *
        (((α + 1) * Real.exp 1 * Real.exp (-α)) * (x / τ ^ (1 / 2 : ℝ))) ≤
      (2 * (Real.exp 1) ^ 2 * (1 + cτ⁻¹) * cτ⁻¹) * (τ / x) ^ 2 := by
    have hcan1 : Real.exp α * Real.exp (-α) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcan2 : δ * (x / τ ^ (1 / 2 : ℝ)) = x / t_end := by
      dsimp [δ]; field_simp [ht0.ne', (Real.rpow_pos_of_pos hτ0 _).ne']
    have hα1 : α + 1 ≤ (1 + cτ⁻¹) * (τ / x) := by linarith
    calc (2 * Real.exp 1 * Real.exp α * δ) *
          (((α + 1) * Real.exp 1 * Real.exp (-α)) * (x / τ ^ (1 / 2 : ℝ)))
        = 2 * (Real.exp 1) ^ 2 * (Real.exp α * Real.exp (-α)) *
            (δ * (x / τ ^ (1 / 2 : ℝ))) * (α + 1) := by ring
      _ = 2 * (Real.exp 1) ^ 2 * 1 * (x / t_end) * (α + 1) := by rw [hcan1, hcan2]
      _ ≤ 2 * (Real.exp 1) ^ 2 * 1 * 1 * ((1 + cτ⁻¹) * (τ / x)) := by gcongr
      _ ≤ 2 * (Real.exp 1) ^ 2 * (1 + cτ⁻¹) * (τ / x) * (cτ⁻¹ * (τ / x)) := by
          have h_eq : 2 * (Real.exp 1) ^ 2 * 1 * 1 * ((1 + cτ⁻¹) * (τ / x)) =
              (2 * (Real.exp 1) ^ 2 * (1 + cτ⁻¹) * (τ / x)) * 1 := by ring
          rw [h_eq]; exact mul_le_mul_of_nonneg_left h1_le_τx (by positivity)
      _ = (2 * (Real.exp 1) ^ 2 * (1 + cτ⁻¹) * cτ⁻¹) * (τ / x) ^ 2 := by ring
  have hrem_part : 1 * (((α + 1) * Real.exp 1 * Real.exp (-α)) * (x / τ ^ (1 / 2 : ℝ))) ≤
      (Real.exp 1 * (1 + cτ⁻¹)) * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by
    have hsq : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hτ0.le]
    have h1 : α * (x / τ ^ (1 / 2 : ℝ)) = (x / t_end) * τ ^ (1 / 2 : ℝ) := by
      calc (τ / t_end) * (x / τ ^ (1 / 2 : ℝ))
          = ((τ ^ (1 / 2 : ℝ)) ^ 2 * x) / (t_end * τ ^ (1 / 2 : ℝ)) := by rw [hsq]; ring
        _ = (x / t_end) * τ ^ (1 / 2 : ℝ) := by
            field_simp [ht0.ne', (Real.rpow_pos_of_pos hτ0 _).ne']
    have h1_le : α * (x / τ ^ (1 / 2 : ℝ)) ≤ τ ^ (1 / 2 : ℝ) := by
      rw [h1]; exact mul_le_of_le_one_left (by positivity) hxt_div
    have h2 : x / τ ^ (1 / 2 : ℝ) ≤ cτ⁻¹ * τ ^ (1 / 2 : ℝ) := by
      have hx_ub : x ≤ cτ⁻¹ * τ := by
        have := mul_le_mul_of_nonneg_left ((le_div_iff₀ hx0).mp hτx_ge) (inv_pos.mpr hcτ_pos).le
        rwa [← mul_assoc, inv_mul_cancel₀ hcτ_pos.ne', one_mul] at this
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hτ0 _)]
      calc x ≤ cτ⁻¹ * τ := hx_ub
        _ = cτ⁻¹ * (τ ^ (1 / 2 : ℝ)) ^ 2 := by rw [hsq]
        _ = cτ⁻¹ * τ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) := by ring
    have hαx : (α + 1) * (x / τ ^ (1 / 2 : ℝ)) ≤ (1 + cτ⁻¹) * τ ^ (1 / 2 : ℝ) := by
      rw [show (α + 1) * (x / τ ^ (1 / 2 : ℝ)) =
        α * (x / τ ^ (1 / 2 : ℝ)) + x / τ ^ (1 / 2 : ℝ) by ring]
      linarith
    calc 1 * (((α + 1) * Real.exp 1 * Real.exp (-α)) * (x / τ ^ (1 / 2 : ℝ)))
        = Real.exp 1 * ((α + 1) * (x / τ ^ (1 / 2 : ℝ))) * Real.exp (-α) := by ring
      _ ≤ Real.exp 1 * ((1 + cτ⁻¹) * τ ^ (1 / 2 : ℝ)) * Real.exp (-α) := by gcongr
      _ = (Real.exp 1 * (1 + cτ⁻¹)) * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by ring
  linarith [hsub, hsum_N, show (2 * Real.exp 1 * Real.exp α * δ + 1) *
      (((α + 1) * Real.exp 1 * Real.exp (-α)) * (x / τ ^ (1 / 2 : ℝ))) =
      (2 * Real.exp 1 * Real.exp α * δ) *
        (((α + 1) * Real.exp 1 * Real.exp (-α)) * (x / τ ^ (1 / 2 : ℝ))) +
      1 * (((α + 1) * Real.exp 1 * Real.exp (-α)) * (x / τ ^ (1 / 2 : ℝ))) by ring]

private lemma sum_Mid_R_le {cτ K_y C_log x t_end τ : ℝ} (Mid : Finset ℕ) (hcτ_pos : 0 < cτ)
    (hx0 : 0 < x) (ht0 : 0 < t_end) (hτ0 : 0 < τ) (htK : t_end ≤ (K_y + 1) * x)
    (hτx_ge : cτ ≤ τ / x) (h1_le_τx : 1 ≤ cτ⁻¹ * (τ / x)) (hα_le : τ / t_end ≤ τ / x)
    (hlogx_nn : 0 ≤ Real.log x) (_hC_log : 0 ≤ C_log)
    (hδ_pos : 0 < τ ^ (1 / 2 : ℝ) / t_end) (hδ_le1 : τ ^ (1 / 2 : ℝ) / t_end ≤ 1)
    (hlog_inv_δ : Real.log (1 / (τ ^ (1 / 2 : ℝ) / t_end)) ≤ C_log * Real.log x) :
    let α : ℝ := τ / t_end
    let δ : ℝ := τ ^ (1 / 2 : ℝ) / t_end
    let S_R : Finset ℕ := Finset.Icc (max 2 ⌈Real.exp (α + δ)⌉₊) ⌊Real.exp (α + 1)⌋₊
    ∑ n ∈ Mid, (if n ∈ S_R then
        2 * π * (α + 1) * ((n : ℝ) * (Real.log (n : ℝ) - α))⁻¹ else 0) ≤
      (2 * π * max (1 + (K_y + 1) * cτ⁻¹) ((1 + cτ⁻¹) * C_log)) *
        ((τ / x) * Real.log x + τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by
  intro α δ S_R
  have hα_nn : 0 ≤ α := div_nonneg hτ0.le ht0.le
  have hgap_R : ∀ n ∈ S_R, δ ≤ Real.log (n : ℝ) - α := fun n hn ↦ by
    have hna : Real.exp (α + δ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (Finset.mem_Icc.mp hn).1))
    have := Real.log_le_log (Real.exp_pos _) hna; rw [Real.log_exp] at this; linarith
  have hsub : ∑ n ∈ Mid, (if n ∈ S_R then
        2 * π * (α + 1) * ((n : ℝ) * (Real.log (n : ℝ) - α))⁻¹ else 0) ≤
      ∑ n ∈ S_R, 2 * π * (α + 1) * ((n : ℝ) * (Real.log (n : ℝ) - α))⁻¹ := by
    rw [Finset.sum_ite_mem, Finset.inter_comm]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun n hn _ ↦ by
      have := hδ_pos.trans_le (hgap_R n hn); positivity
  rw [← Finset.mul_sum] at hsub
  have hs : ∑ n ∈ S_R, ((n : ℝ) * (Real.log (n : ℝ) - α))⁻¹ ≤
      Real.exp (-α) / δ + Real.log (1 / δ) :=
    sum_Icc_inv_mul_log_sub_le hδ_pos hδ_le1
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
      (Nat.floor_le (Real.exp_pos _).le)
  have hsq : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hτ0.le]
  have hαδ : (α + 1) * (Real.exp (-α) / δ) ≤
      (1 + (K_y + 1) * cτ⁻¹) * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by
    have h1 : (α + 1) / δ = τ ^ (1 / 2 : ℝ) + t_end / τ ^ (1 / 2 : ℝ) := by
      calc (τ / t_end + 1) / (τ ^ (1 / 2 : ℝ) / t_end)
          = (τ + t_end) / τ ^ (1 / 2 : ℝ) := by field_simp [ht0.ne']
        _ = ((τ ^ (1 / 2 : ℝ)) ^ 2 + t_end) / τ ^ (1 / 2 : ℝ) := by rw [hsq]
        _ = τ ^ (1 / 2 : ℝ) + t_end / τ ^ (1 / 2 : ℝ) := by
            field_simp [(Real.rpow_pos_of_pos hτ0 _).ne']
    have hKy_nn : 0 ≤ K_y + 1 := by nlinarith
    have h2 : t_end / τ ^ (1 / 2 : ℝ) ≤ (K_y + 1) * cτ⁻¹ * τ ^ (1 / 2 : ℝ) := by
      have hx_ub : x ≤ cτ⁻¹ * τ := by
        have := mul_le_mul_of_nonneg_left ((le_div_iff₀ hx0).mp hτx_ge) (inv_pos.mpr hcτ_pos).le
        rwa [← mul_assoc, inv_mul_cancel₀ hcτ_pos.ne', one_mul] at this
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hτ0 _)]
      calc t_end ≤ (K_y + 1) * x := htK
        _ ≤ (K_y + 1) * (cτ⁻¹ * τ) := mul_le_mul_of_nonneg_left hx_ub hKy_nn
        _ = (K_y + 1) * cτ⁻¹ * (τ ^ (1 / 2 : ℝ)) ^ 2 := by rw [hsq]; ring
        _ = (K_y + 1) * cτ⁻¹ * τ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) := by ring
    calc (α + 1) * (Real.exp (-α) / δ) = ((α + 1) / δ) * Real.exp (-α) := by ring
      _ ≤ ((1 + (K_y + 1) * cτ⁻¹) * τ ^ (1 / 2 : ℝ)) * Real.exp (-α) := by gcongr; linarith
      _ = (1 + (K_y + 1) * cτ⁻¹) * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by ring
  have hαlog : (α + 1) * Real.log (1 / δ) ≤ ((1 + cτ⁻¹) * C_log) * ((τ / x) * Real.log x) := by
    have hα1 : α + 1 ≤ (1 + cτ⁻¹) * (τ / x) := by linarith
    calc (α + 1) * Real.log (1 / δ)
        ≤ ((1 + cτ⁻¹) * (τ / x)) * (C_log * Real.log x) :=
          mul_le_mul hα1 hlog_inv_δ (Real.log_nonneg (one_le_one_div hδ_pos hδ_le1))
            (by positivity)
      _ = ((1 + cτ⁻¹) * C_log) * ((τ / x) * Real.log x) := by ring
  have hsum_nn : 0 ≤ (τ / x) * Real.log x := by positivity
  have hexp_nn : 0 ≤ τ ^ (1 / 2 : ℝ) * Real.exp (-α) := by positivity
  calc ∑ n ∈ Mid, _
      ≤ 2 * π * (α + 1) * (Real.exp (-α) / δ + Real.log (1 / δ)) :=
        hsub.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = 2 * π * ((α + 1) * (Real.exp (-α) / δ) + (α + 1) * Real.log (1 / δ)) := by ring
    _ ≤ 2 * π * ((1 + (K_y + 1) * cτ⁻¹) * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) +
          ((1 + cτ⁻¹) * C_log) * ((τ / x) * Real.log x)) := by gcongr
    _ ≤ 2 * π * (max (1 + (K_y + 1) * cτ⁻¹) ((1 + cτ⁻¹) * C_log) *
            (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) +
          max (1 + (K_y + 1) * cτ⁻¹) ((1 + cτ⁻¹) * C_log) * ((τ / x) * Real.log x)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nn)) (by positivity)
    _ = (2 * π * max (1 + (K_y + 1) * cτ⁻¹) ((1 + cτ⁻¹) * C_log)) *
          ((τ / x) * Real.log x + τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by ring

/-- Uniform stationary-phase remainder sum estimate over the middle range `K₁ ∪ … ∪ K₇` for
perturbed endpoints `x' ∈ [x, x + 1]`, `y' ∈ [y, y + 1]`, and `t_end ∈ [x, (K_y + 1) * x]`. -/
theorem sum_Mid_log_div_mul_E_le
    {c K_y K_τ : ℝ} (hc0 : 0 < c) (hKy : 1 ≤ K_y) (_hKτ : 0 < K_τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y x' y' t_end τ : ℝ,
      10 ≤ x → x ≤ y → y ≤ K_y * x →
      x ≤ x' → x' ≤ x + 1 → y ≤ y' → y' ≤ y + 1 →
      x ≤ t_end → t_end ≤ (K_y + 1) * x →
      c * x * Real.log 2 ≤ τ → τ ≤ K_τ * x * Real.log x → 4 * τ ≤ x ^ 2 →
        ∑ n ∈ Finset.Icc (max 2 ⌈Real.exp (τ / y' - 1)⌉₊) ⌊Real.exp (τ / x' + 1)⌋₊,
          (Real.log (n : ℝ) / (n : ℝ)) *
            (max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - τ / t_end| / (2 * π)))⁻¹ ≤
          C * ((τ / x) ^ 2 + (τ / x) * Real.log x + τ ^ (1 / 2 : ℝ) * Real.exp (-(τ / t_end))) :=
  by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let cτ : ℝ := c * Real.log 2
  have hcτ_pos : 0 < cτ := mul_pos hc0 hlog2_pos
  let C_log : ℝ := max (Real.log ((K_y + 1) / cτ ^ (1 / 2 : ℝ)) / Real.log 10) 0 + 1
  have hC_log_nn : 0 ≤ C_log := by dsimp [C_log]; positivity
  let C_near1 : ℝ := 2 * (Real.exp 1) ^ 2 * (1 + cτ⁻¹) * cτ⁻¹
  let C_near2 : ℝ := Real.exp 1 * (1 + cτ⁻¹)
  let C_left : ℝ := 2 * π * max (Real.exp 1 * (K_y + 1)) C_log
  let C_right : ℝ := 2 * π * max (1 + (K_y + 1) * cτ⁻¹) ((1 + cτ⁻¹) * C_log)
  let C_far : ℝ := 2 * π * ((1 + cτ⁻¹) ^ 2 / 2 + cτ⁻¹ ^ 2)
  let C_tot : ℝ := C_far + C_left + C_near1 + C_near2 + C_right + 1
  have hC_tot_pos : 0 < C_tot := by
    dsimp [C_tot, C_far, C_left, C_near1, C_near2, C_right, C_log]; positivity
  refine ⟨C_tot, hC_tot_pos, fun x y x' y' t_end τ hx _ _ hxx' _ _ _ hxt htK hτc _ h4τ ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hx'0 : 0 < x' := by linarith
  have ht0 : 0 < t_end := by linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτc
  have hτx_ge : cτ ≤ τ / x := (le_div_iff₀ hx0).mpr (by dsimp [cτ]; linarith)
  have h1_le_τx : 1 ≤ cτ⁻¹ * (τ / x) := by
    have := mul_le_mul_of_nonneg_left hτx_ge (inv_pos.mpr hcτ_pos).le
    rwa [inv_mul_cancel₀ hcτ_pos.ne'] at this
  have hlogx_ge : Real.log 10 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogx_nn : 0 ≤ Real.log x := hlog10_pos.le.trans hlogx_ge
  set α : ℝ := τ / t_end
  set δ : ℝ := τ ^ (1 / 2 : ℝ) / t_end
  have hδ_pos : 0 < δ := div_pos (Real.rpow_pos_of_pos hτ0 _) ht0
  have hδ_le1 : δ ≤ 1 := by
    have hsqrt_le : τ ^ (1 / 2 : ℝ) ≤ x / 2 := by
      have : (τ ^ (1 / 2 : ℝ)) ^ (2 : ℕ) ≤ (x / 2) ^ (2 : ℕ) := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hτ0.le]; linarith
      nlinarith [Real.rpow_nonneg hτ0.le (1 / 2 : ℝ)]
    rw [div_le_iff₀ ht0]; linarith
  have hα_le : α ≤ τ / x := div_le_div_of_nonneg_left hτ0.le hx0 hxt
  have hlog_inv_δ : Real.log (1 / δ) ≤ C_log * Real.log x := by
    have hinv_δ : 1 / δ ≤ ((K_y + 1) / cτ ^ (1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) := by
      rw [one_div, inv_div]
      have hτ_lb : cτ ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) ≤ τ ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow hcτ_pos.le hx0.le]
        exact Real.rpow_le_rpow (by positivity) (by dsimp [cτ]; linarith) (by norm_num)
      calc t_end / τ ^ (1 / 2 : ℝ)
          ≤ ((K_y + 1) * x) / (cτ ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) :=
            div_le_div₀ (by positivity) htK (by positivity) hτ_lb
        _ = ((K_y + 1) / cτ ^ (1 / 2 : ℝ)) * (x / x ^ (1 / 2 : ℝ)) := by ring
        _ = ((K_y + 1) / cτ ^ (1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) := by
            congr 1; rw [← Real.sqrt_eq_rpow]
            field_simp [(Real.sqrt_pos.mpr hx0).ne']; exact (Real.sq_sqrt hx0.le).symm
    have hx_half_le : x ^ (1 / 2 : ℝ) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hinv_x : 1 / δ ≤ ((K_y + 1) / cτ ^ (1 / 2 : ℝ)) * x :=
      hinv_δ.trans (mul_le_mul_of_nonneg_left hx_half_le (by positivity))
    calc Real.log (1 / δ) ≤ Real.log (((K_y + 1) / cτ ^ (1 / 2 : ℝ)) * x) :=
          Real.log_le_log (one_div_pos.mpr hδ_pos) hinv_x
      _ = Real.log ((K_y + 1) / cτ ^ (1 / 2 : ℝ)) + Real.log x :=
          Real.log_mul (by positivity) hx0.ne'
      _ ≤ (max (Real.log ((K_y + 1) / cτ ^ (1 / 2 : ℝ)) / Real.log 10) 0) * Real.log x +
            Real.log x := by
          have hdiv : Real.log ((K_y + 1) / cτ ^ (1 / 2 : ℝ)) / Real.log 10 ≤
              max (Real.log ((K_y + 1) / cτ ^ (1 / 2 : ℝ)) / Real.log 10) 0 := le_max_left _ _
          have hmul := mul_le_mul hdiv hlogx_ge hlog10_pos.le (le_max_right _ _)
          rw [div_mul_cancel₀ _ hlog10_pos.ne'] at hmul; linarith
      _ = C_log * Real.log x := by dsimp [C_log]; ring
  set Mid : Finset ℕ := Finset.Icc (max 2 ⌈Real.exp (τ / y' - 1)⌉₊) ⌊Real.exp (τ / x' + 1)⌋₊
  have hsum_pt := Finset.sum_le_sum (sum_Mid_ptwise_le hx0 hτ0 hδ_pos
    (div_nonneg hτ0.le ht0.le) hα_le Mid fun n hn ↦
      (le_max_left _ _).trans (Finset.mem_Icc.mp hn).1)
  simp only [Finset.sum_add_distrib] at hsum_pt
  have hF_bd : ∑ n ∈ Mid, 2 * π * (Real.log (n : ℝ) / (n : ℝ)) ≤ C_far * (τ / x) ^ 2 := by
    rw [← Finset.mul_sum]
    have hs : ∑ n ∈ Mid, Real.log (n : ℝ) / (n : ℝ) ≤ 1 + (τ / x' + 1) ^ 2 / 2 :=
      sum_Icc_log_div_le (by linarith [div_nonneg hτ0.le hx'0.le])
        (le_max_left 2 _) (Nat.floor_le (Real.exp_pos _).le)
    have hτx' : τ / x' + 1 ≤ (1 + cτ⁻¹) * (τ / x) := by
      have := div_le_div_of_nonneg_left hτ0.le hx0 hxx'; linarith
    have h1_sq : (1 : ℝ) ≤ cτ⁻¹ ^ 2 * (τ / x) ^ 2 := by
      have := pow_le_pow_left₀ zero_le_one h1_le_τx 2; rwa [one_pow, mul_pow] at this
    calc 2 * π * ∑ n ∈ Mid, Real.log (n : ℝ) / (n : ℝ)
        ≤ 2 * π * (1 + (τ / x' + 1) ^ 2 / 2) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ 2 * π * (cτ⁻¹ ^ 2 * (τ / x) ^ 2 + ((1 + cτ⁻¹) * (τ / x)) ^ 2 / 2) := by gcongr
      _ = C_far * (τ / x) ^ 2 := by dsimp [C_far]; ring
  have hL_bd := sum_Mid_L_le Mid hx0 ht0 hτ0 htK hlogx_nn hC_log_nn hδ_pos hδ_le1 hlog_inv_δ
  have hN_bd := sum_Mid_N_le Mid hcτ_pos hx0 ht0 hτ0 hxt hτx_ge h1_le_τx hα_le hδ_le1
  have hR_bd := sum_Mid_R_le Mid hcτ_pos hx0 ht0 hτ0 htK hτx_ge h1_le_τx hα_le hlogx_nn hC_log_nn
    hδ_pos hδ_le1 hlog_inv_δ
  have hCf_nn : 0 ≤ C_far := by dsimp [C_far]; positivity
  have hCl_nn : 0 ≤ C_left := by dsimp [C_left]; positivity
  have hCn1_nn : 0 ≤ C_near1 := by dsimp [C_near1]; positivity
  have hCn2_nn : 0 ≤ C_near2 := by dsimp [C_near2]; positivity
  have hCr_nn : 0 ≤ C_right := by dsimp [C_right]; positivity
  have h_comb :
      ∑ n ∈ Mid, (Real.log (n : ℝ) / (n : ℝ)) *
          (max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - α| / (2 * π)))⁻¹ ≤
        (C_far + C_near1) * (τ / x) ^ 2 + (C_left + C_right) * ((τ / x) * Real.log x) +
          (C_left + C_near2 + C_right) * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by
    have hC1 : C_far + C_near1 = C_far + 2 * (Real.exp 1) ^ 2 * (1 + cτ⁻¹) * cτ⁻¹ := rfl
    have hC2 : C_near2 = Real.exp 1 * (1 + cτ⁻¹) := rfl
    have hC3 : C_left = 2 * π * max (Real.exp 1 * (K_y + 1)) C_log := rfl
    have hC4 : C_right = 2 * π * max (1 + (K_y + 1) * cτ⁻¹) ((1 + cτ⁻¹) * C_log) := rfl
    linarith only [hsum_pt, hF_bd, hL_bd, hN_bd, hR_bd, hC1, hC2, hC3, hC4]
  calc ∑ n ∈ Mid, _
      ≤ (C_far + C_near1) * (τ / x) ^ 2 + (C_left + C_right) * ((τ / x) * Real.log x) +
          (C_left + C_near2 + C_right) * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := h_comb
    _ ≤ C_tot * (τ / x) ^ 2 + C_tot * ((τ / x) * Real.log x) +
          C_tot * (τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          (mul_le_mul_of_nonneg_right ?_ (by positivity)))
          (mul_le_mul_of_nonneg_right ?_ (by positivity)) <;>
          · dsimp [C_tot]; linarith
    _ = C_tot * ((τ / x) ^ 2 + (τ / x) * Real.log x + τ ^ (1 / 2 : ℝ) * Real.exp (-α)) := by ring

end Papers.arxiv_2505_14228
