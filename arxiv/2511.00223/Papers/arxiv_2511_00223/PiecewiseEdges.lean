module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussein Nassar and Andrew Weber, "How periodic surfaces bend without stretching",
arXiv:2511.00223 (v1), https://arxiv.org/abs/2511.00223v1 (DOI: 10.3929/ethz-b-000728788;
Proceedings of the IASS 2024 Symposium). Copyright (c) 2024 by Hussein NASSAR and Andrew WEBER;
published in the Proceedings of the IASS Annual Symposium 2024 with permission; licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_00223.PiecewiseMembrane

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Edge Integrals and Strip Divergence Identity for Piecewise-$C^2$ Surfaces

Proves strip-wise divergence identities (`strip_divergence_eq`) and row-wise telescoping
identities (`piecewise_lhs_row`, `piecewise_rhs_row`) for continuous, piecewise-$C^2$ doubly
periodic surfaces and isometric deflections over curvilinear periodic tilings (`PeriodicTiling`).
-/

public section

namespace Papers.arxiv_2511_00223

open MinimalSurface Matrix
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Piecewise Horizontal Integrability and Shift Integration -/

lemma sum_intervalIntegral_fin {N : ℕ} (p : Fin (N + 1) → ℝ) {g : ℝ → ℝ}
    (hg : ∀ i : Fin N, IntervalIntegrable g MeasureTheory.volume (p i.castSucc) (p i.succ)) :
    ∑ i : Fin N, ∫ x in p i.castSucc..p i.succ, g x =
      ∫ x in p 0..p ⟨N, Nat.lt_succ_self N⟩, g x := by
  have hint : ∀ (M : ℕ) (q : Fin (M + 1) → ℝ),
      (∀ i : Fin M, IntervalIntegrable g MeasureTheory.volume (q i.castSucc) (q i.succ)) →
      IntervalIntegrable g MeasureTheory.volume (q 0) (q ⟨M, Nat.lt_succ_self M⟩) ∧
        ∑ i : Fin M, ∫ x in q i.castSucc..q i.succ, g x =
          ∫ x in q 0..q ⟨M, Nat.lt_succ_self M⟩, g x := by
    intro M q hq
    induction M with
    | zero =>
      have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := Fin.ext rfl
      rw [h0]
      exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ M ih =>
      obtain ⟨hint_pre, hsum_pre⟩ := ih (fun i ↦ q i.castSucc) (fun i ↦ hq i.castSucc)
      have h0 : (0 : Fin (M + 1)).castSucc = 0 := Fin.ext rfl
      have hM : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)).castSucc = (Fin.last M).castSucc :=
        Fin.ext rfl
      have hL : (Fin.last M).succ = ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ := Fin.ext rfl
      rw [h0, hM] at hint_pre hsum_pre
      have hadj_int := hint_pre.trans (hL ▸ hq (Fin.last M))
      have hadj_eq := intervalIntegral.integral_add_adjacent_intervals hint_pre (hq (Fin.last M))
      refine ⟨hadj_int, ?_⟩
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin M,
          ∫ x in q i.castSucc.castSucc..q i.castSucc.succ, g x =
            ∫ x in q i.castSucc.castSucc..q i.succ.castSucc, g x := fun _ ↦ rfl
      simp_rw [hcast]
      rw [hsum_pre, hadj_eq, hL]
  exact (hint N p hg).2

lemma sum_fin_sub_integral {K : ℕ} (f : Fin (K + 1) → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ k : Fin (K + 1), IntervalIntegrable (f k) MeasureTheory.volume a b) :
    (∑ i : Fin K, ∫ y in a..b, (f i.succ y - f i.castSucc y)) =
      ∫ y in a..b, (f ⟨K, Nat.lt_succ_self K⟩ y - f 0 y) := by
  induction K with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := Fin.ext rfl
    simp [h0]
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin K,
        ∫ y in a..b, (f i.castSucc.succ y - f i.castSucc.castSucc y) =
          ∫ y in a..b, (f i.succ.castSucc y - f i.castSucc.castSucc y) := fun _ ↦ rfl
    simp_rw [hcast]
    rw [ih (fun k ↦ f k.castSucc) (fun k ↦ hf k.castSucc)]
    have h0 : (0 : Fin (K + 1)).castSucc = 0 := Fin.ext rfl
    have hK : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)).castSucc = (Fin.last K).castSucc :=
      Fin.ext rfl
    have hL : (Fin.last K).succ = ⟨K + 1, Nat.lt_succ_self (K + 1)⟩ := Fin.ext rfl
    rw [h0, hK]
    have h1 : IntervalIntegrable (fun y ↦ f (Fin.last K).castSucc y - f 0 y)
        MeasureTheory.volume a b := (hf (Fin.last K).castSucc).sub (hf 0)
    have h2 : IntervalIntegrable (fun y ↦ f (Fin.last K).succ y - f (Fin.last K).castSucc y)
        MeasureTheory.volume a b := (hf (Fin.last K).succ).sub (hf (Fin.last K).castSucc)
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [hL]; ring

lemma intervalIntegrable_congr_Ioo {a b : ℝ} (hab : a ≤ b) {g gLoc : ℝ → ℝ}
    (hgLoc : IntervalIntegrable gLoc MeasureTheory.volume a b)
    (heq : ∀ x ∈ Set.Ioo a b, g x = gLoc x) :
    IntervalIntegrable g MeasureTheory.volume a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact IntervalIntegrable.refl
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hgLoc ⊢
    refine hgLoc.congr_fun_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ x ∂MeasureTheory.volume, x ≠ b := MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne] with x hxb hx
    exact (heq x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩).symm

lemma shiftedStrip_mem_pt_horiz {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) {x y' : ℝ}
    (hy' : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
    (hx : x ∈ Set.Icc (T.η j i.castSucc y' + (n₁ : ℝ) * L₁)
      (T.η j i.succ y' + (n₁ : ℝ) * L₁)) :
    (T.shiftedStrip j i n₁ n₂).mem (pt x (y' + (n₂ : ℝ) * L₂)) :=
  shiftedStrip_mem_pt T j i n₁ n₂ x (y' + (n₂ : ℝ) * L₂) (by simpa using hy')
    (by simp only [Set.mem_Icc, add_sub_cancel_right]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)

private lemma intervalIntegrable_of_piecewise_horiz {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (y' : ℝ) (hy' : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
    {g : ℝ → ℝ}
    (hloc : ∀ (n₁ : ℤ) (i : Fin (T.cols j)), ∃ gLoc : ℝ → ℝ,
      ContinuousOn gLoc (Set.Icc (T.η j i.castSucc y' + (n₁ : ℝ) * L₁)
        (T.η j i.succ y' + (n₁ : ℝ) * L₁)) ∧
      ∀ x ∈ Set.Ioo (T.η j i.castSucc y' + (n₁ : ℝ) * L₁)
        (T.η j i.succ y' + (n₁ : ℝ) * L₁), g x = gLoc x) :
    ∀ u v : ℝ, IntervalIntegrable g MeasureTheory.volume u v := by
  have hcell : ∀ (n₁ : ℤ) (i : Fin (T.cols j)),
      IntervalIntegrable g MeasureTheory.volume
        (T.η j i.castSucc y' + (n₁ : ℝ) * L₁)
        (T.η j i.succ y' + (n₁ : ℝ) * L₁) := by
    intro n₁ i
    obtain ⟨gLoc, hgLoc_cont, hgLoc_eq⟩ := hloc n₁ i
    have hle : T.η j i.castSucc y' + (n₁ : ℝ) * L₁ ≤
        T.η j i.succ y' + (n₁ : ℝ) * L₁ := by linarith [T.hη_le j i y' hy']
    exact intervalIntegrable_congr_Ioo hle (hgLoc_cont.intervalIntegrable_of_Icc hle) hgLoc_eq
  have hper : ∀ n₁ : ℤ, IntervalIntegrable g MeasureTheory.volume
      (T.η j 0 y' + (n₁ : ℝ) * L₁) (T.η j 0 y' + ((n₁ + 1 : ℤ) : ℝ) * L₁) := by
    intro n₁
    have hprefix : ∀ (k : ℕ) (hk : k ≤ T.cols j), IntervalIntegrable g MeasureTheory.volume
        (T.η j 0 y' + (n₁ : ℝ) * L₁)
        (T.η j ⟨k, Nat.lt_succ_of_le hk⟩ y' + (n₁ : ℝ) * L₁) := by
      intro k hk
      induction k with
      | zero => exact IntervalIntegrable.refl
      | succ k ih =>
        have hk_le : k ≤ T.cols j := Nat.le_of_succ_le hk
        have hstep := hcell n₁ ⟨k, Nat.lt_of_succ_le hk⟩
        have h1 : (⟨k, Nat.lt_of_succ_le hk⟩ : Fin (T.cols j)).castSucc =
            ⟨k, Nat.lt_succ_of_le hk_le⟩ := Fin.ext rfl
        have h2 : (⟨k, Nat.lt_of_succ_le hk⟩ : Fin (T.cols j)).succ =
            ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext rfl
        rw [h1, h2] at hstep
        exact (ih hk_le).trans hstep
    have htop := hprefix (T.cols j) le_rfl
    rw [T.hη_period j y'] at htop
    have htop' : T.η j 0 y' + L₁ + (n₁ : ℝ) * L₁ =
        T.η j 0 y' + ((n₁ + 1 : ℤ) : ℝ) * L₁ := by push_cast; ring
    rwa [htop'] at htop
  have hblocks : ∀ (n₀ : ℤ) (N : ℕ), IntervalIntegrable g MeasureTheory.volume
      (T.η j 0 y' + (n₀ : ℝ) * L₁) (T.η j 0 y' + ((n₀ + N : ℤ) : ℝ) * L₁) := by
    intro n₀ N
    induction N with
    | zero => simp [IntervalIntegrable.refl]
    | succ N ih =>
      have hstep := hper (n₀ + N)
      have hfin : (n₀ + (N + 1 : ℕ) : ℤ) = (n₀ + N : ℤ) + 1 := by omega
      rw [hfin]
      exact ih.trans (by simpa [add_assoc] using hstep)
  intro u v
  let a := min u v
  let b := max u v
  have hab : a ≤ b := min_le_max
  let n₀ : ℤ := Int.floor ((a - T.η j 0 y') / L₁)
  let M : ℤ := Int.ceil ((b - T.η j 0 y') / L₁)
  let N : ℕ := (max 0 (M - n₀)).toNat + 1
  have hn₀ : T.η j 0 y' + (n₀ : ℝ) * L₁ ≤ a := by
    have hfl : (n₀ : ℝ) ≤ (a - T.η j 0 y') / L₁ := Int.floor_le _
    have := (le_div_iff₀ T.hL₁).mp hfl
    linarith
  have hM : b ≤ T.η j 0 y' + ((n₀ + N : ℤ) : ℝ) * L₁ := by
    have hce : (b - T.η j 0 y') / L₁ ≤ (M : ℝ) := Int.le_ceil _
    have hm_le : M ≤ n₀ + (N : ℤ) := by dsimp only [N]; omega
    have h1 : (b - T.η j 0 y') / L₁ ≤ ((n₀ + N : ℤ) : ℝ) :=
      le_trans hce (Int.cast_le.mpr hm_le)
    have h2 := (div_le_iff₀ T.hL₁).mp h1
    linarith
  have hint_big := hblocks n₀ N
  have hsub : Set.uIcc u v ⊆ Set.uIcc (T.η j 0 y' + (n₀ : ℝ) * L₁)
      (T.η j 0 y' + ((n₀ + N : ℤ) : ℝ) * L₁) := by
    rw [Set.uIcc_of_le (le_trans hn₀ (le_trans hab hM))]
    intro x hx
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨hux, hxv⟩ | ⟨hvx, hxu⟩
    · exact ⟨le_trans hn₀ (le_trans (min_le_left u v) hux),
        le_trans hxv (le_trans (le_max_right u v) hM)⟩
    · exact ⟨le_trans hn₀ (le_trans (min_le_right u v) hvx),
        le_trans hxu (le_trans (le_max_left u v) hM)⟩
  exact hint_big.mono_set hsub

lemma integral_piecewise_horiz_eq_sub {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (y' : ℝ) (hy' : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
    {H w : ℝ → ℝ} (c : ℝ)
    (hH_int : ∀ u v : ℝ, IntervalIntegrable H MeasureTheory.volume u v)
    (hstep : ∀ (n₁ : ℤ) (i : Fin (T.cols j)),
      let a := T.η j i.castSucc y' + (n₁ : ℝ) * L₁
      let b := T.η j i.succ y' + (n₁ : ℝ) * L₁
      ∃ wLoc : ℝ → ℝ, (∀ x ∈ Set.Icc a b, w x = wLoc x) ∧
        (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ wLoc x) ∧
        ContinuousOn (deriv wLoc) (Set.Icc a b) ∧
        ∀ x ∈ Set.Ioo a b, H x = c * deriv wLoc x)
    {u v : ℝ} (huv : u ≤ v) :
    ∫ x in u..v, H x = c * (w v - w u) := by
  have hsingle : ∀ (n₁ : ℤ) (u₀ v₀ : ℝ),
      T.η j 0 y' + (n₁ : ℝ) * L₁ ≤ u₀ → u₀ ≤ v₀ →
      v₀ ≤ T.η j 0 y' + ((n₁ + 1 : ℤ) : ℝ) * L₁ →
      ∫ x in u₀..v₀, H x = c * (w v₀ - w u₀) := by
    intro n₁ u₀ v₀ hu₀ hu₀v₀ hv₀
    let p : Fin (T.cols j + 1) → ℝ := fun k ↦ T.η j k y' + (n₁ : ℝ) * L₁
    have hp_mono : ∀ k : Fin (T.cols j), p k.castSucc ≤ p k.succ := fun k ↦ by
      dsimp only [p]; linarith [T.hη_le j k y' hy']
    have hp0 : p 0 = T.η j 0 y' + (n₁ : ℝ) * L₁ := rfl
    have hpK : p ⟨T.cols j, Nat.lt_succ_self _⟩ =
        T.η j 0 y' + ((n₁ + 1 : ℤ) : ℝ) * L₁ := by
      dsimp only [p]; rw [T.hη_period]; push_cast; ring
    rw [piecewise_interval_integral_sub p hp_mono (hp0 ▸ hu₀) hu₀v₀ (hpK ▸ hv₀) (hH_int u₀ v₀)]
    have hpiece : ∀ k : Fin (T.cols j),
        ∫ x in max u₀ (min (p k.castSucc) v₀)..max u₀ (min (p k.succ) v₀), H x =
          c * (w (max u₀ (min (p k.succ) v₀)) - w (max u₀ (min (p k.castSucc) v₀))) := by
      intro k
      let uk := max u₀ (min (p k.castSucc) v₀)
      let vk := max u₀ (min (p k.succ) v₀)
      have huk_le : uk ≤ vk := max_le_max_left u₀ (min_le_min_right v₀ (hp_mono k))
      rcases eq_or_lt_of_le huk_le with heq | hlt
      · change ∫ x in uk..vk, H x = c * (w vk - w uk)
        simp [heq]
      · have hvk_le_v : vk ≤ v₀ := max_le hu₀v₀ (min_le_right _ _)
        have huk_lt_v : uk < v₀ := lt_of_lt_of_le hlt hvk_le_v
        have hlo : p k.castSucc ≤ uk := by
          rcases le_total (p k.castSucc) v₀ with h1 | h1
          · dsimp only [uk]; rw [min_eq_left h1]; exact le_max_right _ _
          · have : uk = max u₀ v₀ := by dsimp only [uk]; rw [min_eq_right h1]
            have : v₀ ≤ uk := this ▸ le_max_right _ _
            linarith
        have hhi : vk ≤ p k.succ := by
          rcases le_total u₀ (min (p k.succ) v₀) with h1 | h1
          · dsimp only [vk]; rw [max_eq_right h1]; exact min_le_left _ _
          · have : vk = u₀ := max_eq_left h1
            have : u₀ ≤ uk := le_max_left _ _
            linarith
        obtain ⟨wLoc, hwLoc_eq, hwLoc_diff, hwLoc'_cont, hg_eq⟩ := hstep n₁ k
        have hsub : Set.Icc uk vk ⊆ Set.Icc (p k.castSucc) (p k.succ) := fun x hx ↦
          ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩
        have hg_congr : ∫ x in uk..vk, H x = ∫ x in uk..vk, (c * deriv wLoc x) :=
          intervalIntegral_congr_Ioo huk_le fun x hx ↦
            hg_eq x ⟨lt_of_le_of_lt hlo hx.1, lt_of_lt_of_le hx.2 hhi⟩
        have hint_w : IntervalIntegrable (deriv wLoc) MeasureTheory.volume uk vk :=
          (hwLoc'_cont.mono hsub).intervalIntegrable_of_Icc huk_le
        have hftc : ∫ x in uk..vk, deriv wLoc x = wLoc vk - wLoc uk :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x hx ↦ by
              rw [Set.uIcc_of_le huk_le] at hx
              exact (hwLoc_diff x (hsub hx)).hasDerivAt)
            hint_w
        have hwu : w uk = wLoc uk := hwLoc_eq uk ⟨hlo, huk_le.trans hhi⟩
        have hwv : w vk = wLoc vk := hwLoc_eq vk ⟨hlo.trans huk_le, hhi⟩
        change ∫ x in uk..vk, H x = c * (w vk - w uk)
        rw [hg_congr, intervalIntegral.integral_const_mul, hftc, hwu, hwv]
    calc ∑ k : Fin (T.cols j),
          ∫ x in max u₀ (min (p k.castSucc) v₀)..max u₀ (min (p k.succ) v₀), H x
        = ∑ k : Fin (T.cols j),
            c * (w (max u₀ (min (p k.succ) v₀)) - w (max u₀ (min (p k.castSucc) v₀))) :=
          Finset.sum_congr rfl fun k _ ↦ hpiece k
      _ = c * ∑ k : Fin (T.cols j),
            (w (max u₀ (min (p k.succ) v₀)) - w (max u₀ (min (p k.castSucc) v₀))) := by
          rw [← Finset.mul_sum]
      _ = c * (w (max u₀ (min (p ⟨T.cols j, Nat.lt_succ_self _⟩) v₀)) -
            w (max u₀ (min (p 0) v₀))) := by
          rw [fin_sum_sub (fun k ↦ w (max u₀ (min (p k) v₀)))]
      _ = c * (w v₀ - w u₀) := by
          rw [hp0, hpK, min_eq_left (le_trans hu₀ hu₀v₀), max_eq_left hu₀,
            min_eq_right hv₀, max_eq_right hu₀v₀]
  let n₀ : ℤ := Int.floor ((u - T.η j 0 y') / L₁)
  let M : ℤ := Int.ceil ((v - T.η j 0 y') / L₁)
  let N : ℕ := (max 0 (M - n₀)).toNat + 1
  let r : Fin (N + 1) → ℝ := fun m ↦ T.η j 0 y' + ((n₀ + m : ℤ) : ℝ) * L₁
  have hr_mono : ∀ m : Fin N, r m.castSucc ≤ r m.succ := fun m ↦ by
    dsimp only [r]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; linarith [T.hL₁]
  have hr0 : r 0 ≤ u := by
    dsimp only [r]
    have hfl := (le_div_iff₀ T.hL₁).mp (Int.floor_le ((u - T.η j 0 y') / L₁))
    have h0' : ((0 : Fin (N + 1)) : ℕ) = 0 := rfl
    simp only [h0', Nat.cast_zero, add_zero]
    linarith
  have hrN : v ≤ r ⟨N, Nat.lt_succ_self N⟩ := by
    dsimp only [r]
    have hce := (div_le_iff₀ T.hL₁).mp (Int.le_ceil ((v - T.η j 0 y') / L₁))
    have hm_le : M ≤ n₀ + (N : ℤ) := by dsimp only [N]; omega
    have h1 : (M : ℝ) ≤ ((n₀ + (N : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr hm_le
    have h2 : (M : ℝ) * L₁ ≤ ((n₀ + (N : ℤ) : ℤ) : ℝ) * L₁ :=
      mul_le_mul_of_nonneg_right h1 T.hL₁.le
    linarith
  rw [piecewise_interval_integral_sub r hr_mono hr0 huv hrN (hH_int u v)]
  have hpiece : ∀ m : Fin N,
      ∫ x in max u (min (r m.castSucc) v)..max u (min (r m.succ) v), H x =
        c * (w (max u (min (r m.succ) v)) - w (max u (min (r m.castSucc) v))) := by
    intro m
    let um := max u (min (r m.castSucc) v)
    let vm := max u (min (r m.succ) v)
    have hum_le : um ≤ vm := max_le_max_left u (min_le_min_right v (hr_mono m))
    rcases eq_or_lt_of_le hum_le with heq | hlt
    · change ∫ x in um..vm, H x = c * (w vm - w um)
      simp [heq]
    · have hvm_le_v : vm ≤ v := max_le huv (min_le_right _ _)
      have hum_lt_v : um < v := lt_of_lt_of_le hlt hvm_le_v
      have hlo : r m.castSucc ≤ um := by
        rcases le_total (r m.castSucc) v with h1 | h1
        · dsimp only [um]; rw [min_eq_left h1]; exact le_max_right _ _
        · have : um = max u v := by dsimp only [um]; rw [min_eq_right h1]
          have : v ≤ um := this ▸ le_max_right _ _
          linarith
      have hhi : vm ≤ r m.succ := by
        rcases le_total u (min (r m.succ) v) with h1 | h1
        · dsimp only [vm]; rw [max_eq_right h1]; exact min_le_left _ _
        · have : vm = u := max_eq_left h1
          have : u ≤ um := le_max_left _ _
          linarith
      have hr_cast : r m.castSucc = T.η j 0 y' + ((n₀ + (m : ℤ) : ℤ) : ℝ) * L₁ := by
        dsimp only [r]; simp only [Fin.val_castSucc]
      have hr_succ : r m.succ = T.η j 0 y' + (((n₀ + (m : ℤ) + 1 : ℤ)) : ℝ) * L₁ := by
        dsimp only [r]; simp only [Fin.val_succ]; push_cast; ring
      exact hsingle (n₀ + m) um vm (hr_cast ▸ hlo) hum_le (hr_succ ▸ hhi)
  calc ∑ m : Fin N,
        ∫ x in max u (min (r m.castSucc) v)..max u (min (r m.succ) v), H x
      = ∑ m : Fin N, c * (w (max u (min (r m.succ) v)) - w (max u (min (r m.castSucc) v))) :=
        Finset.sum_congr rfl fun m _ ↦ hpiece m
    _ = c * (w v - w u) := by
        rw [← Finset.mul_sum, fin_sum_sub (fun m ↦ w (max u (min (r m) v))),
          min_eq_left (le_trans hr0 huv), max_eq_left hr0, min_eq_right hrN, max_eq_right huv]

private lemma horiz_shift_integral_of_deriv_mul {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (y' : ℝ) (hy' : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
    {g w : ℝ → ℝ} (c : ℝ)
    (hg_int : ∀ u v : ℝ, IntervalIntegrable g MeasureTheory.volume u v)
    (hstep : ∀ (n₁ : ℤ) (i : Fin (T.cols j)),
      let a := T.η j i.castSucc y' + (n₁ : ℝ) * L₁
      let b := T.η j i.succ y' + (n₁ : ℝ) * L₁
      ∃ wLoc : ℝ → ℝ, (∀ x ∈ Set.Icc a b, w x = wLoc x) ∧
        (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ wLoc x) ∧
        ContinuousOn (deriv wLoc) (Set.Icc a b) ∧
        ∀ x ∈ Set.Ioo a b, g (x + L₁) - g x = c * deriv wLoc x)
    (a : ℝ) :
    (∫ x in a..(a + L₁), g x) - (∫ x in (0 : ℝ)..L₁, g x) = c * (w a - w 0) := by
  have hint_diff : ∀ u v : ℝ,
      IntervalIntegrable (fun x ↦ g (x + L₁) - g x) MeasureTheory.volume u v := by
    intro u v
    have h1 : IntervalIntegrable (fun x ↦ g (x + L₁)) MeasureTheory.volume u v := by
      simpa only [add_sub_cancel_right] using (hg_int (u + L₁) (v + L₁)).comp_add_right L₁
    exact h1.sub (hg_int u v)
  have hshift_eq : (∫ x in a..(a + L₁), g x) - (∫ x in (0 : ℝ)..L₁, g x) =
      ∫ x in (0 : ℝ)..a, (g (x + L₁) - g x) := by
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 a) (hg_int a (a + L₁))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 L₁) (hg_int L₁ (a + L₁))
    have hcomp : ∫ x in L₁..(a + L₁), g x = ∫ x in (0 : ℝ)..a, g (x + L₁) := by
      have hc := intervalIntegral.integral_comp_add_right g L₁ (a := (0 : ℝ)) (b := a)
      simp [hc]
    have h1 : IntervalIntegrable (fun x ↦ g (x + L₁)) MeasureTheory.volume 0 a := by
      simpa only [add_sub_cancel_right] using (hg_int (0 + L₁) (a + L₁)).comp_add_right L₁
    have hsub := intervalIntegral.integral_sub h1 (hg_int 0 a)
    rw [hsub, ← hcomp]
    linarith
  rw [hshift_eq]
  rcases le_total 0 a with ha | ha
  · exact integral_piecewise_horiz_eq_sub T j y' hy' c hint_diff hstep ha
  · rw [intervalIntegral.integral_symm a 0,
      integral_piecewise_horiz_eq_sub T j y' hy' c hint_diff hstep ha]
    ring

/-! ### Global Edge Integrands and Strip Divergence Identity -/

/-- Horizontal strip-boundary integrand in piecewise-`C²` strain-curvature integration by parts. -/
@[nolint defsWithUnderscore]
def edgeHoriz (f : ℝ² → ℝ) (dx_m dx_b : ℝ² → ℝ³) (χ₁₁ χ₂₂ χ₁₂ : ℝ)
    (y₀ x : ℝ) : ℝ :=
  ((-deriv (fun t ↦ dispV dx_b (pt t y₀)) x -
      deriv (fun t ↦ f (pt t y₀)) x * partialY (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) (pt x y₀)) *
    deriv (fun t ↦ dispW dx_m (pt t y₀)) x +
  deriv (fun t ↦ dispV dx_m (pt t y₀)) x *
    (deriv (fun t ↦ dispW dx_b (pt t y₀)) x -
      partialX (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) (pt x y₀)))

lemma edgeHoriz_def (f : ℝ² → ℝ) (dx_m dx_b : ℝ² → ℝ³) (χ₁₁ χ₂₂ χ₁₂ y₀ x : ℝ) :
    edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₀ x =
      ((-deriv (fun t ↦ dispV dx_b (pt t y₀)) x -
          deriv (fun t ↦ f (pt t y₀)) x *
            partialY (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) (pt x y₀)) *
        deriv (fun t ↦ dispW dx_m (pt t y₀)) x +
      deriv (fun t ↦ dispV dx_m (pt t y₀)) x *
        (deriv (fun t ↦ dispW dx_b (pt t y₀)) x -
          partialX (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) (pt x y₀))) := by
  rfl

/-- Curved crease integrand in piecewise-`C²` strain-curvature integration by parts. -/
@[nolint defsWithUnderscore]
def edgeVert (f : ℝ² → ℝ) (dx_m dx_b : ℝ² → ℝ³) (χ₁₁ χ₂₂ χ₁₂ : ℝ)
    (η : ℝ → ℝ) (y : ℝ) : ℝ :=
  (-(deriv (fun t ↦ dispU dx_b (pt (η t) t)) y +
      deriv (fun t ↦ f (pt (η t) t)) y *
        partialX (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) (pt (η y) y)) *
    deriv (fun t ↦ dispW dx_m (pt (η t) t)) y +
  deriv (fun t ↦ dispU dx_m (pt (η t) t)) y *
    deriv (fun t ↦ dispW dx_b (pt (η t) t) -
      quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ (pt (η t) t)) y)

lemma edgeVert_def (f : ℝ² → ℝ) (dx_m dx_b : ℝ² → ℝ³) (χ₁₁ χ₂₂ χ₁₂ : ℝ)
    (η : ℝ → ℝ) (y : ℝ) :
    edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ η y =
      (-(deriv (fun t ↦ dispU dx_b (pt (η t) t)) y +
          deriv (fun t ↦ f (pt (η t) t)) y *
            partialX (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) (pt (η y) y)) *
        deriv (fun t ↦ dispW dx_m (pt (η t) t)) y +
      deriv (fun t ↦ dispU dx_m (pt (η t) t)) y *
        deriv (fun t ↦ dispW dx_b (pt (η t) t) -
          quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ (pt (η t) t)) y) := by
  rfl

private lemma edgeHoriz_eq_loc {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hiso_m : IsPiecewiseC2Isometric T f dx_m) (hiso_b : IsPiecewiseC2Isometric T f dx_b)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {y' x : ℝ} (hy' : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
    (hx : x ∈ Set.Ioo (T.η j i.castSucc y' + (n₁ : ℝ) * L₁)
      (T.η j i.succ y' + (n₁ : ℝ) * L₁)) :
    let Wm := getTile hiso_m j i n₁ n₂
    let Wb := getTile hiso_b j i n₁ n₂
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    let y₀ := y' + (n₂ : ℝ) * L₂
    edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₀ x =
      darbouxRotSubQuad Wb.fLoc Wb.dxLoc χ₁₁ χ₂₂ χ₁₂ (pt x y₀) *
        partialX (dispW Wm.dxLoc) (pt x y₀) -
      darbouxRot Wm.fLoc Wm.dxLoc (pt x y₀) *
        partialX (fun r ↦ dispW Wb.dxLoc r - q r) (pt x y₀) := by
  intro Wm Wb q y₀
  have hS : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i n₁ n₂).mem (pt t y₀) :=
    eventually_mem_shiftedStrip_horiz T j i n₁ n₂ hy' hx
  have hp := hS.self_of_nhds
  have hdr_m := horiz_darbouxRot_eq Wm.hU Wm.hSU Wm.hf Wm.hdx
    (fun r hr ↦ (Wm.heq r hr).2) Wm.hiso hS
  have hdr_b := horiz_darbouxRot_eq Wb.hU Wb.hSU Wb.hf Wb.hdx
    (fun r hr ↦ (Wb.heq r hr).2) Wb.hiso hS
  have hd_f := horiz_deriv_of_strip (g := f) (gLoc := Wb.fLoc) Wb.hU Wb.hSU
    (fun r hr ↦ ((Wb.hf.contDiffAt (Wb.hU.mem_nhds hr)).differentiableAt
      two_ne_zero).differentiableWithinAt)
    (fun r hr ↦ (Wb.heq r hr).1) hS
  have hd_wm := horiz_deriv_of_strip (g := dispW dx_m) (gLoc := dispW Wm.dxLoc) Wm.hU Wm.hSU
    (fun r hr ↦ ((contDiffAt_dispW (k := 2) (Wm.hdx.contDiffAt
      (Wm.hU.mem_nhds hr))).differentiableAt two_ne_zero).differentiableWithinAt)
    (fun r hr ↦ by rw [dispW_def, dispW_def, (Wm.heq r hr).2]) hS
  have hd_wb := horiz_deriv_of_strip (g := dispW dx_b) (gLoc := dispW Wb.dxLoc) Wb.hU Wb.hSU
    (fun r hr ↦ ((contDiffAt_dispW (k := 2) (Wb.hdx.contDiffAt
      (Wb.hU.mem_nhds hr))).differentiableAt two_ne_zero).differentiableWithinAt)
    (fun r hr ↦ by rw [dispW_def, dispW_def, (Wb.heq r hr).2]) hS
  have heq_f : ∀ r, (T.shiftedStrip j i n₁ n₂).mem r → Wm.fLoc r = Wb.fLoc r := fun r hr ↦ by
    rw [← (Wm.heq r hr).1, (Wb.heq r hr).1]
  have hpf := eq_partials_of_eq_on_strip Wm.hU Wm.hSU Wm.hf Wb.hU Wb.hSU Wb.hf heq_f hp
  have hwt_x : partialX (fun r ↦ dispW Wb.dxLoc r - q r) (pt x y₀) =
      partialX (dispW Wb.dxLoc) (pt x y₀) - partialX q (pt x y₀) :=
    partialX_sub ((contDiffAt_dispW (k := 2) (Wb.hdx.contDiffAt (Wb.hU.mem_nhds
        (Wb.hSU hp)))).differentiableAt two_ne_zero)
      ((contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂).differentiable two_ne_zero _)
  rw [darbouxRotSubQuad_def, hdr_m, hdr_b, hwt_x, hpf.2.1,
    ← hd_f.deriv, ← hd_wm.deriv, ← hd_wb.deriv, edgeHoriz_def]
  dsimp only [q]
  ring

private lemma edgeVert_eq_loc {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hiso_m : IsPiecewiseC2Isometric T f dx_m) (hiso_b : IsPiecewiseC2Isometric T f dx_b)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {η : ℝ → ℝ} {y : ℝ}
    (hS : ∀ᶠ t in 𝓝 y, (T.shiftedStrip j i n₁ n₂).mem (pt (η t) t))
    (hη : DifferentiableAt ℝ η y) :
    let Wm := getTile hiso_m j i n₁ n₂
    let Wb := getTile hiso_b j i n₁ n₂
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ η y =
      -(darbouxRotSubQuad Wb.fLoc Wb.dxLoc χ₁₁ χ₂₂ χ₁₂ (pt (η y) y) *
          partialY (dispW Wm.dxLoc) (pt (η y) y) -
        darbouxRot Wm.fLoc Wm.dxLoc (pt (η y) y) *
          partialY (fun r ↦ dispW Wb.dxLoc r - q r) (pt (η y) y)) -
      (darbouxRotSubQuad Wb.fLoc Wb.dxLoc χ₁₁ χ₂₂ χ₁₂ (pt (η y) y) *
          partialX (dispW Wm.dxLoc) (pt (η y) y) -
        darbouxRot Wm.fLoc Wm.dxLoc (pt (η y) y) *
          partialX (fun r ↦ dispW Wb.dxLoc r - q r) (pt (η y) y)) * deriv η y := by
  intro Wm Wb q
  have hp := hS.self_of_nhds
  have hdr_m := curve_darbouxRot_eq Wm.hU Wm.hSU Wm.hf Wm.hdx
    (fun r hr ↦ (Wm.heq r hr).2) Wm.hiso hS hη
  have hdr_b := curve_darbouxRot_eq Wb.hU Wb.hSU Wb.hf Wb.hdx
    (fun r hr ↦ (Wb.heq r hr).2) Wb.hiso hS hη
  have hd_f := curve_deriv_of_strip (g := f) (gLoc := Wb.fLoc) Wb.hU Wb.hSU
    (fun r hr ↦ ((Wb.hf.contDiffAt (Wb.hU.mem_nhds hr)).differentiableAt
      two_ne_zero).differentiableWithinAt)
    (fun r hr ↦ (Wb.heq r hr).1) hS hη
  have hd_wm := curve_deriv_of_strip (g := dispW dx_m) (gLoc := dispW Wm.dxLoc) Wm.hU Wm.hSU
    (fun r hr ↦ ((contDiffAt_dispW (k := 2) (Wm.hdx.contDiffAt
      (Wm.hU.mem_nhds hr))).differentiableAt two_ne_zero).differentiableWithinAt)
    (fun r hr ↦ by rw [dispW_def, dispW_def, (Wm.heq r hr).2]) hS hη
  have hd_wb := curve_deriv_of_strip (g := dispW dx_b) (gLoc := dispW Wb.dxLoc) Wb.hU Wb.hSU
    (fun r hr ↦ ((contDiffAt_dispW (k := 2) (Wb.hdx.contDiffAt
      (Wb.hU.mem_nhds hr))).differentiableAt two_ne_zero).differentiableWithinAt)
    (fun r hr ↦ by rw [dispW_def, dispW_def, (Wb.heq r hr).2]) hS hη
  have hd_wt := curve_deriv_of_strip (g := fun r ↦ dispW dx_b r - q r)
    (gLoc := fun r ↦ dispW Wb.dxLoc r - q r) Wb.hU Wb.hSU
    (fun r hr ↦ (((contDiffAt_dispW (k := 2) (Wb.hdx.contDiffAt
        (Wb.hU.mem_nhds hr))).differentiableAt two_ne_zero).fun_sub
        ((contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂).differentiable
          two_ne_zero _)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispW_def, dispW_def, (Wb.heq r hr).2]) hS hη
  have heq_f : ∀ r, (T.shiftedStrip j i n₁ n₂).mem r → Wm.fLoc r = Wb.fLoc r := fun r hr ↦ by
    rw [← (Wm.heq r hr).1, (Wb.heq r hr).1]
  have hpf := eq_partials_of_eq_on_strip Wm.hU Wm.hSU Wm.hf Wb.hU Wb.hSU Wb.hf heq_f hp
  have hq_diff : Differentiable ℝ q := (contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂).differentiable
    two_ne_zero
  have hwt_sub := hd_wb.fun_sub (by
    let γ : ℝ → ℝ² := fun t ↦ pt (η t) t
    have hpt_eq : γ = fun t ↦ η t • e0 + t • e1 := funext fun t ↦ by
      ext k; fin_cases k <;> simp [γ]
    have hpt_d : HasDerivAt γ (deriv η y • e0 + (1 : ℝ) • e1) y := by
      rw [hpt_eq]; exact ((hη.hasDerivAt).smul_const e0).add ((hasDerivAt_id' y).smul_const e1)
    have hqf := (hq_diff (γ y)).hasFDerivAt.comp_hasDerivAt (f := γ) y hpt_d
    simpa [γ, e0_def, e1_def, ← partialX_def, ← partialY_def, smul_add, map_add, map_smul,
      smul_eq_mul] using hqf)
  have hwt_eq_d := hd_wt.unique hwt_sub
  rw [darbouxRotSubQuad_def, hdr_m, hdr_b, hpf.1, edgeVert_def, hd_f.deriv]
  have hwm_c : deriv (fun t ↦ dispW dx_m (pt (η t) t)) y =
      deriv η y * partialX (dispW Wm.dxLoc) (pt (η y) y) +
        partialY (dispW Wm.dxLoc) (pt (η y) y) := hd_wm.deriv
  have hwt_c : deriv (fun t ↦ dispW dx_b (pt (η t) t) - q (pt (η t) t)) y =
      deriv η y * partialX (fun r ↦ dispW Wb.dxLoc r - q r) (pt (η y) y) +
        partialY (fun r ↦ dispW Wb.dxLoc r - q r) (pt (η y) y) := hd_wt.deriv
  have hwb_rel : deriv (fun t ↦ dispW dx_b (pt (η t) t)) y =
      deriv (fun t ↦ dispW dx_b (pt (η t) t) - q (pt (η t) t)) y +
        (deriv η y * partialX q (pt (η y) y) + partialY q (pt (η y) y)) := by
    linarith [hwt_eq_d, hd_wt.deriv, hd_wb.deriv]
  rw [hwm_c, hwb_rel, hwt_c]
  dsimp only [q]
  ring

lemma strip_divergence_eq {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hiso_m : IsPiecewiseC2Isometric T f dx_m) (hiso_b : IsPiecewiseC2Isometric T f dx_b)
    (j : Fin T.rows) (i : Fin (T.cols j)) :
    let y₀ := T.y j.castSucc
    let y₁ := T.y j.succ
    let gL : ℝ² → ℝ := fun p ↦ -χ₁₂ * dispU dx_m p + χ₁₁ * dispV dx_m p
    let vL : (ℝ → ℝ) → ℝ → ℝ := fun η y ↦
      (χ₂₂ * dispU dx_m (pt (η y) y) - χ₁₂ * dispV dx_m (pt (η y) y)) -
        (-χ₁₂ * dispU dx_m (pt (η y) y) + χ₁₁ * dispV dx_m (pt (η y) y)) * deriv η y
    ((∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁, gL (pt x y₁)) -
      (∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀, gL (pt x y₀)) +
      ∫ y in y₀..y₁, (vL (T.η j i.succ) y - vL (T.η j i.castSucc) y)) =
    ((∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁,
        edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₁ x) -
      (∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀,
        edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₀ x) +
      ∫ y in y₀..y₁,
        (edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.succ) y -
          edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.castSucc) y)) := by
  intro y₀ y₁ gL vL
  let S := T.strip j i
  let Wm := getTile hiso_m j i 0 0
  let Wb := getTile hiso_b j i 0 0
  let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  let wtLoc : ℝ² → ℝ := fun p ↦ dispW Wb.dxLoc p - q p
  let wmLoc : ℝ² → ℝ := dispW Wm.dxLoc
  let PmLoc : ℝ² → ℝ := darbouxRot Wm.fLoc Wm.dxLoc
  let PbtLoc : ℝ² → ℝ := darbouxRotSubQuad Wb.fLoc Wb.dxLoc χ₁₁ χ₂₂ χ₁₂
  let F₁L : ℝ² → ℝ := fun p ↦ χ₂₂ * dispU Wm.dxLoc p - χ₁₂ * dispV Wm.dxLoc p
  let F₂L : ℝ² → ℝ := fun p ↦ -χ₁₂ * dispU Wm.dxLoc p + χ₁₁ * dispV Wm.dxLoc p
  let F₁R : ℝ² → ℝ := fun p ↦ -(PbtLoc p * partialY wmLoc p - PmLoc p * partialY wtLoc p)
  let F₂R : ℝ² → ℝ := fun p ↦ PbtLoc p * partialX wmLoc p - PmLoc p * partialX wtLoc p
  have hU : IsOpen (Wm.U ∩ Wb.U) := Wm.hU.inter Wb.hU
  have hS0 : ∀ p, S.mem p ↔ (T.shiftedStrip j i 0 0).mem p := fun p ↦ by
    rw [PeriodicTiling.shiftedStrip_def, CurvedHStrip.mem_translate,
      show pt (p 0 - ((0 : ℤ) : ℝ) * L₁) (p 1 - ((0 : ℤ) : ℝ) * L₂) = p by
        ext k; fin_cases k <;> simp]
  have hSU : { p | S.mem p } ⊆ Wm.U ∩ Wb.U := fun p hp ↦
    ⟨Wm.hSU ((hS0 p).mp hp), Wb.hSU ((hS0 p).mp hp)⟩
  have hWm_f_c2 : ContDiffOn ℝ 2 Wm.fLoc (Wm.U ∩ Wb.U) := Wm.hf.mono Set.inter_subset_left
  have hWb_f_c2 : ContDiffOn ℝ 2 Wb.fLoc (Wm.U ∩ Wb.U) := Wb.hf.mono Set.inter_subset_right
  have hWm_dx_c2 : ContDiffOn ℝ 2 Wm.dxLoc (Wm.U ∩ Wb.U) := Wm.hdx.mono Set.inter_subset_left
  have hWb_dx_c2 : ContDiffOn ℝ 2 Wb.dxLoc (Wm.U ∩ Wb.U) := Wb.hdx.mono Set.inter_subset_right
  have hq_c2 : ContDiff ℝ 2 q := contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  have hum_c2 : ContDiffOn ℝ 2 (dispU Wm.dxLoc) (Wm.U ∩ Wb.U) := by
    rw [show dispU Wm.dxLoc = fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) (Wm.dxLoc p) from
      funext (dispU_def Wm.dxLoc)]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hWm_dx_c2
  have hvm_c2 : ContDiffOn ℝ 2 (dispV Wm.dxLoc) (Wm.U ∩ Wb.U) := by
    rw [show dispV Wm.dxLoc = fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) (Wm.dxLoc p) from
      funext (dispV_def Wm.dxLoc)]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn hWm_dx_c2
  have hwm_c2 : ContDiffOn ℝ 2 wmLoc (Wm.U ∩ Wb.U) := by
    rw [show wmLoc = fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) (Wm.dxLoc p) from
      funext (dispW_def Wm.dxLoc)]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hWm_dx_c2
  have hwb_c2 : ContDiffOn ℝ 2 (dispW Wb.dxLoc) (Wm.U ∩ Wb.U) := by
    rw [show dispW Wb.dxLoc = fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) (Wb.dxLoc p) from
      funext (dispW_def Wb.dxLoc)]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hWb_dx_c2
  have hwt_c2 : ContDiffOn ℝ 2 wtLoc (Wm.U ∩ Wb.U) := hwb_c2.sub hq_c2.contDiffOn
  have hF₁L_c2 : ContDiffOn ℝ 2 F₁L (Wm.U ∩ Wb.U) :=
    (contDiffOn_const.mul hum_c2).sub (contDiffOn_const.mul hvm_c2)
  have hF₂L_c2 : ContDiffOn ℝ 2 F₂L (Wm.U ∩ Wb.U) :=
    (contDiffOn_const.mul hum_c2).add (contDiffOn_const.mul hvm_c2)
  have hPm_c1 : ContDiffOn ℝ 1 PmLoc (Wm.U ∩ Wb.U) := fun p hp ↦
    (contDiffAt_darbouxRot (hWm_f_c2.contDiffAt (hU.mem_nhds hp))
      (hWm_dx_c2.contDiffAt (hU.mem_nhds hp))).contDiffWithinAt
  have hPb_c1 : ContDiffOn ℝ 1 (darbouxRot Wb.fLoc Wb.dxLoc) (Wm.U ∩ Wb.U) := fun p hp ↦
    (contDiffAt_darbouxRot (hWb_f_c2.contDiffAt (hU.mem_nhds hp))
      (hWb_dx_c2.contDiffAt (hU.mem_nhds hp))).contDiffWithinAt
  have hPbt_c1 : ContDiffOn ℝ 1 PbtLoc (Wm.U ∩ Wb.U) := by
    have hEq : PbtLoc = fun p ↦ darbouxRot Wb.fLoc Wb.dxLoc p -
        (partialX Wb.fLoc p * partialY q p - partialY Wb.fLoc p * partialX q p) :=
      funext fun p ↦ darbouxRotSubQuad_def _ _ _ _ _ p
    rw [hEq]
    refine hPb_c1.sub ((ContDiffOn.mul (fun p hp ↦ (contDiffAt_partialX (m := 1) (n := 2)
        (hWb_f_c2.contDiffAt (hU.mem_nhds hp)) le_rfl).contDiffWithinAt)
      (fun p hp ↦ (contDiffAt_partialY (m := 1) (n := 2) (hq_c2.contDiffAt)
        le_rfl).contDiffWithinAt)).sub
      (ContDiffOn.mul (fun p hp ↦ (contDiffAt_partialY (m := 1) (n := 2)
        (hWb_f_c2.contDiffAt (hU.mem_nhds hp)) le_rfl).contDiffWithinAt)
      (fun p hp ↦ (contDiffAt_partialX (m := 1) (n := 2) (hq_c2.contDiffAt)
        le_rfl).contDiffWithinAt)))
  have hwmx_c1 : ContDiffOn ℝ 1 (partialX wmLoc) (Wm.U ∩ Wb.U) := fun p hp ↦
    (contDiffAt_partialX (m := 1) (n := 2)
      (hwm_c2.contDiffAt (hU.mem_nhds hp)) le_rfl).contDiffWithinAt
  have hwmy_c1 : ContDiffOn ℝ 1 (partialY wmLoc) (Wm.U ∩ Wb.U) := fun p hp ↦
    (contDiffAt_partialY (m := 1) (n := 2)
      (hwm_c2.contDiffAt (hU.mem_nhds hp)) le_rfl).contDiffWithinAt
  have hwtx_c1 : ContDiffOn ℝ 1 (partialX wtLoc) (Wm.U ∩ Wb.U) := fun p hp ↦
    (contDiffAt_partialX (m := 1) (n := 2)
      (hwt_c2.contDiffAt (hU.mem_nhds hp)) le_rfl).contDiffWithinAt
  have hwty_c1 : ContDiffOn ℝ 1 (partialY wtLoc) (Wm.U ∩ Wb.U) := fun p hp ↦
    (contDiffAt_partialY (m := 1) (n := 2)
      (hwt_c2.contDiffAt (hU.mem_nhds hp)) le_rfl).contDiffWithinAt
  have hF₁R_c1 : ContDiffOn ℝ 1 F₁R (Wm.U ∩ Wb.U) :=
    ((hPbt_c1.mul hwmy_c1).sub (hPm_c1.mul hwty_c1)).neg
  have hF₂R_c1 : ContDiffOn ℝ 1 F₂R (Wm.U ∩ Wb.U) :=
    (hPbt_c1.mul hwmx_c1).sub (hPm_c1.mul hwtx_c1)
  have hdiv_pt : ∀ p, S.mem p →
      partialX F₁L p + partialY F₂L p = partialX F₁R p + partialY F₂R p := by
    intro p hp
    have hp0 := (hS0 p).mp hp
    have hpU : p ∈ Wm.U ∩ Wb.U := hSU hp
    have hnh : Wm.U ∩ Wb.U ∈ 𝓝 p := hU.mem_nhds hpU
    have hU_m := Wm.hU.mem_nhds (Wm.hSU hp0)
    have hF₁L_x : partialX F₁L p =
        χ₂₂ * partialX (dispU Wm.dxLoc) p - χ₁₂ * partialX (dispV Wm.dxLoc) p := by
      have du := (hum_c2.contDiffAt hnh).differentiableAt two_ne_zero
      have dv := (hvm_c2.contDiffAt hnh).differentiableAt two_ne_zero
      dsimp only [F₁L]
      rw [partialX_sub (du.const_mul χ₂₂) (dv.const_mul χ₁₂),
        partialX_const_mul, partialX_const_mul]
    have hF₂L_y : partialY F₂L p =
        -χ₁₂ * partialY (dispU Wm.dxLoc) p + χ₁₁ * partialY (dispV Wm.dxLoc) p := by
      have du := (hum_c2.contDiffAt hnh).differentiableAt two_ne_zero
      have dv := (hvm_c2.contDiffAt hnh).differentiableAt two_ne_zero
      dsimp only [F₂L]
      rw [partialY_add (du.const_mul (-χ₁₂)) (dv.const_mul χ₁₁),
        partialY_const_mul, partialY_const_mul]
    have hPbt_at : DifferentiableAt ℝ PbtLoc p :=
      (hPbt_c1.contDiffAt hnh).differentiableAt one_ne_zero
    have hPm_at : DifferentiableAt ℝ PmLoc p := (hPm_c1.contDiffAt hnh).differentiableAt one_ne_zero
    have hwmx_at : DifferentiableAt ℝ (partialX wmLoc) p :=
      (hwmx_c1.contDiffAt hnh).differentiableAt one_ne_zero
    have hwmy_at : DifferentiableAt ℝ (partialY wmLoc) p :=
      (hwmy_c1.contDiffAt hnh).differentiableAt one_ne_zero
    have hwtx_at : DifferentiableAt ℝ (partialX wtLoc) p :=
      (hwtx_c1.contDiffAt hnh).differentiableAt one_ne_zero
    have hwty_at : DifferentiableAt ℝ (partialY wtLoc) p :=
      (hwty_c1.contDiffAt hnh).differentiableAt one_ne_zero
    have hxy_wm : partialX (partialY wmLoc) p = partialY (partialX wmLoc) p := by
      rw [partialX_partialY_eq_partialXY (hwm_c2.contDiffAt hnh), partialXY_def]
    have hxy_wt : partialX (partialY wtLoc) p = partialY (partialX wtLoc) p := by
      rw [partialX_partialY_eq_partialXY (hwt_c2.contDiffAt hnh), partialXY_def]
    have hF₁R_x : partialX F₁R p =
        -(partialX PbtLoc p * partialY wmLoc p + PbtLoc p * partialX (partialY wmLoc) p -
          (partialX PmLoc p * partialY wtLoc p + PmLoc p * partialX (partialY wtLoc) p)) := by
      rw [show F₁R = -(fun r ↦ PbtLoc r * partialY wmLoc r - PmLoc r * partialY wtLoc r) from rfl,
        partialX_neg, partialX_sub (hPbt_at.fun_mul hwmy_at) (hPm_at.fun_mul hwty_at),
        partialX_mul_at hPbt_at hwmy_at, partialX_mul_at hPm_at hwty_at]
    have hF₂R_y : partialY F₂R p =
        (partialY PbtLoc p * partialX wmLoc p + PbtLoc p * partialY (partialX wmLoc) p) -
          (partialY PmLoc p * partialX wtLoc p + PmLoc p * partialY (partialX wtLoc) p) := by
      dsimp only [F₂R]
      rw [partialY_sub (hPbt_at.fun_mul hwmx_at) (hPm_at.fun_mul hwtx_at),
        partialY_mul_at hPbt_at hwmx_at, partialY_mul_at hPm_at hwtx_at]
    have heq_f : ∀ r, (T.shiftedStrip j i 0 0).mem r → Wm.fLoc r = Wb.fLoc r := fun r hr ↦ by
      rw [← (Wm.heq r hr).1, (Wb.heq r hr).1]
    have hpf := eq_partials_of_eq_on_strip Wm.hU Wm.hSU Wm.hf Wb.hU Wb.hSU Wb.hf heq_f hp0
    have hPm_x := partialX_darbouxRot_on_strip Wm.hU Wm.hSU Wm.hf Wm.hdx Wm.hiso hp0
    have hPm_y := partialY_darbouxRot_on_strip Wm.hU Wm.hSU Wm.hf Wm.hdx Wm.hiso hp0
    have hPbt_x := partialX_darbouxRotSubQuad_on_strip χ₁₁ χ₂₂ χ₁₂ Wb.hU Wb.hSU Wb.hf Wb.hdx
      Wb.hiso hp0
    have hPbt_y := partialY_darbouxRotSubQuad_on_strip χ₁₁ χ₂₂ χ₁₂ Wb.hU Wb.hSU Wb.hf Wb.hdx
      Wb.hiso hp0
    have hfat_m := (Wm.hf.contDiffAt hU_m).differentiableAt two_ne_zero
    have hdxat_m := (Wm.hdx.contDiffAt hU_m).differentiableAt two_ne_zero
    obtain ⟨hm11, hm22, hm12⟩ := Wm.hiso p hp0
    rw [infStrain11_eq_partials hfat_m hdxat_m] at hm11
    rw [infStrain22_eq_partials hfat_m hdxat_m] at hm22
    rw [infStrain12_eq_partials hfat_m hdxat_m] at hm12
    rw [hpf.1] at hm11 hm12
    rw [hpf.2.1] at hm22 hm12
    rw [hF₁L_x, hF₂L_y, hF₁R_x, hF₂R_y, hxy_wm, hxy_wt]
    dsimp only [PbtLoc, PmLoc, wmLoc, wtLoc] at *
    rw [hPbt_x, hPbt_y, hPm_x, hPm_y, hpf.2.2.1, hpf.2.2.2.1, hpf.2.2.2.2]
    linear_combination χ₂₂ * hm11 - χ₁₂ * (2 * hm12) + χ₁₁ * hm22
  have hdivL := stripInt_div (S := S) (F₁ := F₁L) (F₂ := F₂L)
    (fun p hp ↦ (hF₁L_c2.contDiffAt (hU.mem_nhds (hSU hp))).differentiableAt two_ne_zero)
    (fun p hp ↦ (contDiffAt_partialX (m := 0) (n := 2)
      (hF₁L_c2.contDiffAt (hU.mem_nhds (hSU hp))) (by norm_num)).continuousAt.continuousWithinAt)
    (fun p hp ↦ (hF₂L_c2.contDiffAt (hU.mem_nhds (hSU hp))).differentiableAt two_ne_zero)
    ((hF₂L_c2.continuousOn).mono hSU)
    (fun p hp ↦ (contDiffAt_partialX (m := 0) (n := 2)
      (hF₂L_c2.contDiffAt (hU.mem_nhds (hSU hp))) (by norm_num)).continuousAt.continuousWithinAt)
    (fun p hp ↦ (contDiffAt_partialY (m := 0) (n := 2)
      (hF₂L_c2.contDiffAt (hU.mem_nhds (hSU hp))) (by norm_num)).continuousAt.continuousWithinAt)
  have hdivR := stripInt_div (S := S) (F₁ := F₁R) (F₂ := F₂R)
    (fun p hp ↦ (hF₁R_c1.contDiffAt (hU.mem_nhds (hSU hp))).differentiableAt one_ne_zero)
    (fun p hp ↦ (contDiffAt_partialX (m := 0) (n := 1)
      (hF₁R_c1.contDiffAt (hU.mem_nhds (hSU hp))) le_rfl).continuousAt.continuousWithinAt)
    (fun p hp ↦ (hF₂R_c1.contDiffAt (hU.mem_nhds (hSU hp))).differentiableAt one_ne_zero)
    ((hF₂R_c1.continuousOn).mono hSU)
    (fun p hp ↦ (contDiffAt_partialX (m := 0) (n := 1)
      (hF₂R_c1.contDiffAt (hU.mem_nhds (hSU hp))) le_rfl).continuousAt.continuousWithinAt)
    (fun p hp ↦ (contDiffAt_partialY (m := 0) (n := 1)
      (hF₂R_c1.contDiffAt (hU.mem_nhds (hSU hp))) le_rfl).continuousAt.continuousWithinAt)
  have heq_int : stripInt S (fun p ↦ partialX F₁L p + partialY F₂L p) =
      stripInt S (fun p ↦ partialX F₁R p + partialY F₂R p) :=
    stripInt_congr hdiv_pt
  have hy0_mem : y₀ ∈ Set.Icc (T.y j.castSucc) (T.y j.succ) :=
    ⟨le_rfl, (T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)).le⟩
  have hy1_mem : y₁ ∈ Set.Icc (T.y j.castSucc) (T.y j.succ) :=
    ⟨(T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)).le, le_rfl⟩
  rcases T.strip_def j i with ⟨hSy0, hSy1, hSα, hSβ⟩
  have hSy0' : S.y₀ = y₀ := hSy0
  have hSy1' : S.y₁ = y₁ := hSy1
  have hSα' : S.α = T.η j i.castSucc := hSα
  have hSβ' : S.β = T.η j i.succ := hSβ
  have hL_match : ((∫ x in S.α S.y₁..S.β S.y₁, F₂L (pt x S.y₁)) -
      (∫ x in S.α S.y₀..S.β S.y₀, F₂L (pt x S.y₀)) +
      ∫ y in S.y₀..S.y₁,
        ((F₁L (pt (S.β y) y) - F₂L (pt (S.β y) y) * deriv S.β y) -
          (F₁L (pt (S.α y) y) - F₂L (pt (S.α y) y) * deriv S.α y))) =
      ((∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁, gL (pt x y₁)) -
        (∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀, gL (pt x y₀)) +
        ∫ y in y₀..y₁, (vL (T.η j i.succ) y - vL (T.η j i.castSucc) y)) := by
    rw [hSy0', hSy1', hSα', hSβ']
    have hF₂_top : ∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁, F₂L (pt x y₁) =
        ∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁, gL (pt x y₁) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (T.hη_le j i y₁ hy1_mem)] at hx
        have hmem : S.mem (pt x y₁) := by
          rw [CurvedHStrip.mem_iff, pt_apply_zero, pt_apply_one, hSy0', hSy1', hSα', hSβ']
          exact ⟨hy1_mem, hx⟩
        have heqm := (Wm.heq (pt x y₁) ((hS0 _).mp hmem)).2
        dsimp only [F₂L, gL]; rw [dispU_def, dispU_def, dispV_def, dispV_def, heqm]
    have hF₂_bot : ∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀, F₂L (pt x y₀) =
        ∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀, gL (pt x y₀) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (T.hη_le j i y₀ hy0_mem)] at hx
        have hmem : S.mem (pt x y₀) := by
          rw [CurvedHStrip.mem_iff, pt_apply_zero, pt_apply_one, hSy0', hSy1', hSα', hSβ']
          exact ⟨hy0_mem, hx⟩
        have heqm := (Wm.heq (pt x y₀) ((hS0 _).mp hmem)).2
        dsimp only [F₂L, gL]; rw [dispU_def, dispU_def, dispV_def, dispV_def, heqm]
    have hF_vert : ∫ y in y₀..y₁,
        ((F₁L (pt (T.η j i.succ y) y) - F₂L (pt (T.η j i.succ y) y) * deriv (T.η j i.succ) y) -
          (F₁L (pt (T.η j i.castSucc y) y) -
            F₂L (pt (T.η j i.castSucc y) y) * deriv (T.η j i.castSucc) y)) =
        ∫ y in y₀..y₁, (vL (T.η j i.succ) y - vL (T.η j i.castSucc) y) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le (T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)).le]
          at hy
        have hmemR : S.mem (pt (T.η j i.succ y) y) := by
          rw [CurvedHStrip.mem_iff, pt_apply_zero, pt_apply_one, hSy0', hSy1', hSα', hSβ']
          exact ⟨hy, T.hη_le j i y hy, le_rfl⟩
        have hmemL : S.mem (pt (T.η j i.castSucc y) y) := by
          rw [CurvedHStrip.mem_iff, pt_apply_zero, pt_apply_one, hSy0', hSy1', hSα', hSβ']
          exact ⟨hy, le_rfl, T.hη_le j i y hy⟩
        have heqR := (Wm.heq (pt (T.η j i.succ y) y) ((hS0 _).mp hmemR)).2
        have heqL := (Wm.heq (pt (T.η j i.castSucc y) y) ((hS0 _).mp hmemL)).2
        dsimp only [F₁L, F₂L, vL]
        have huL : dispU Wm.dxLoc (pt (T.η j i.castSucc y) y) =
            dispU dx_m (pt (T.η j i.castSucc y) y) := by
          rw [dispU_def, dispU_def, heqL]
        have hvL : dispV Wm.dxLoc (pt (T.η j i.castSucc y) y) =
            dispV dx_m (pt (T.η j i.castSucc y) y) := by
          rw [dispV_def, dispV_def, heqL]
        have huR : dispU Wm.dxLoc (pt (T.η j i.succ y) y) =
            dispU dx_m (pt (T.η j i.succ y) y) := by
          rw [dispU_def, dispU_def, heqR]
        have hvR : dispV Wm.dxLoc (pt (T.η j i.succ y) y) =
            dispV dx_m (pt (T.η j i.succ y) y) := by
          rw [dispV_def, dispV_def, heqR]
        change (χ₂₂ * dispU Wm.dxLoc (pt (T.η j i.succ y) y) -
              χ₁₂ * dispV Wm.dxLoc (pt (T.η j i.succ y) y) -
            (-χ₁₂ * dispU Wm.dxLoc (pt (T.η j i.succ y) y) +
              χ₁₁ * dispV Wm.dxLoc (pt (T.η j i.succ y) y)) * deriv (T.η j i.succ) y) -
          (χ₂₂ * dispU Wm.dxLoc (pt (T.η j i.castSucc y) y) -
              χ₁₂ * dispV Wm.dxLoc (pt (T.η j i.castSucc y) y) -
            (-χ₁₂ * dispU Wm.dxLoc (pt (T.η j i.castSucc y) y) +
              χ₁₁ * dispV Wm.dxLoc (pt (T.η j i.castSucc y) y)) * deriv (T.η j i.castSucc) y) = _
        rw [huL, hvL, huR, hvR]
    rw [hF₂_top, hF₂_bot, hF_vert]
  have hR_match : ((∫ x in S.α S.y₁..S.β S.y₁, F₂R (pt x S.y₁)) -
      (∫ x in S.α S.y₀..S.β S.y₀, F₂R (pt x S.y₀)) +
      ∫ y in S.y₀..S.y₁,
        ((F₁R (pt (S.β y) y) - F₂R (pt (S.β y) y) * deriv S.β y) -
          (F₁R (pt (S.α y) y) - F₂R (pt (S.α y) y) * deriv S.α y))) =
      ((∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁,
          edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₁ x) -
        (∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀,
          edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₀ x) +
        ∫ y in y₀..y₁,
          (edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.succ) y -
            edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.castSucc) y)) := by
    rw [hSy0', hSy1', hSα', hSβ']
    have htop : ∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁, F₂R (pt x y₁) =
        ∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁,
          edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₁ x := by
      refine intervalIntegral_congr_Ioo (T.hη_le j i y₁ hy1_mem) fun x hx ↦ ?_
      have hx' : x ∈ Set.Ioo (T.η j i.castSucc y₁ + (0 : ℤ) * L₁)
          (T.η j i.succ y₁ + (0 : ℤ) * L₁) := by simpa using hx
      have he := edgeHoriz_eq_loc (χ₁₁ := χ₁₁) (χ₂₂ := χ₂₂) (χ₁₂ := χ₁₂)
        hiso_m hiso_b j i 0 0 hy1_mem hx'
      simpa using he.symm
    have hbot : ∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀, F₂R (pt x y₀) =
        ∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀,
          edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₀ x := by
      refine intervalIntegral_congr_Ioo (T.hη_le j i y₀ hy0_mem) fun x hx ↦ ?_
      have hx' : x ∈ Set.Ioo (T.η j i.castSucc y₀ + (0 : ℤ) * L₁)
          (T.η j i.succ y₀ + (0 : ℤ) * L₁) := by simpa using hx
      have he := edgeHoriz_eq_loc (χ₁₁ := χ₁₁) (χ₂₂ := χ₂₂) (χ₁₂ := χ₁₂)
        hiso_m hiso_b j i 0 0 hy0_mem hx'
      simpa using he.symm
    have hvert : ∫ y in y₀..y₁,
        ((F₁R (pt (T.η j i.succ y) y) - F₂R (pt (T.η j i.succ y) y) * deriv (T.η j i.succ) y) -
          (F₁R (pt (T.η j i.castSucc y) y) -
            F₂R (pt (T.η j i.castSucc y) y) * deriv (T.η j i.castSucc) y)) =
        ∫ y in y₀..y₁,
          (edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.succ) y -
            edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.castSucc) y) := by
      refine intervalIntegral_congr_Ioo
        (T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)).le fun y hy ↦ ?_
      have hmemR : ∀ᶠ t in 𝓝 y, (T.shiftedStrip j i 0 0).mem (pt (T.η j i.succ t) t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
        refine shiftedStrip_mem_pt T j i 0 0 _ t (by simp [ht.1.le, ht.2.le]) ?_
        simp [T.hη_le j i t ⟨ht.1.le, ht.2.le⟩]
      have hmemL :
          ∀ᶠ t in 𝓝 y, (T.shiftedStrip j i 0 0).mem (pt (T.η j i.castSucc t) t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
        refine shiftedStrip_mem_pt T j i 0 0 _ t (by simp [ht.1.le, ht.2.le]) ?_
        simp [T.hη_le j i t ⟨ht.1.le, ht.2.le⟩]
      have heR := edgeVert_eq_loc (χ₁₁ := χ₁₁) (χ₂₂ := χ₂₂) (χ₁₂ := χ₁₂)
        hiso_m hiso_b j i 0 0 hmemR (T.hη_diff j i.succ y ⟨hy.1.le, hy.2.le⟩)
      have heL := edgeVert_eq_loc (χ₁₁ := χ₁₁) (χ₂₂ := χ₂₂) (χ₁₂ := χ₁₂)
        hiso_m hiso_b j i 0 0 hmemL (T.hη_diff j i.castSucc y ⟨hy.1.le, hy.2.le⟩)
      dsimp only [F₁R, F₂R, PbtLoc, PmLoc, wmLoc, wtLoc, q] at *
      rw [← heR, ← heL]
    rw [htop, hbot, hvert]
  linarith [hdivL, hdivR, heq_int, hL_match, hR_match]

/-! ### Global LHS Evaluation and Global RHS Vanishing -/

lemma piecewise_lhs_row {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx_m : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f) (hper_wm : IsDoublyPeriodic L₁ L₂ (dispW dx_m))
    (hiso_m : IsPiecewiseC2Isometric T f dx_m) (j : Fin T.rows) :
    let y₀ := T.y j.castSucc
    let y₁ := T.y j.succ
    let gL : ℝ² → ℝ := fun p ↦ -χ₁₂ * dispU dx_m p + χ₁₁ * dispV dx_m p
    let vL : (ℝ → ℝ) → ℝ → ℝ := fun η y ↦
      (χ₂₂ * dispU dx_m (pt (η y) y) - χ₁₂ * dispV dx_m (pt (η y) y)) -
        (-χ₁₂ * dispU dx_m (pt (η y) y) + χ₁₁ * dispV dx_m (pt (η y) y)) * deriv η y
    let D₁ := dispU dx_m (pt L₁ 0) - dispU dx_m 0
    let C₁ := dispV dx_m (pt L₁ 0) - dispV dx_m 0
    (∑ i : Fin (T.cols j),
      ((∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁, gL (pt x y₁)) -
        (∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀, gL (pt x y₀)) +
        ∫ y in y₀..y₁, (vL (T.η j i.succ) y - vL (T.η j i.castSucc) y))) =
      (∫ x in (0 : ℝ)..L₁, gL (pt x y₁)) - (∫ x in (0 : ℝ)..L₁, gL (pt x y₀)) +
        (χ₂₂ * D₁ - χ₁₂ * C₁) * (y₁ - y₀) := by
  intro y₀ y₁ gL vL D₁ C₁
  have hdx_cont : Continuous dx_m := ((isPiecewiseC2Isometric_iff T f dx_m).mp hiso_m).1
  have hu_cont : Continuous (dispU dx_m) := continuous_dispU hdx_cont
  have hv_cont : Continuous (dispV dx_m) := continuous_dispV hdx_cont
  have hgL_cont : Continuous gL := (hu_cont.const_mul (-χ₁₂)).add (hv_cont.const_mul χ₁₁)
  have hgL_int : ∀ (y' a b : ℝ),
      IntervalIntegrable (fun x ↦ gL (pt x y')) MeasureTheory.volume a b := fun y' a b ↦
    (hgL_cont.comp (continuous_pt.comp (continuous_id.prodMk continuous_const))).intervalIntegrable
      a b
  have hsum_horiz : ∀ y' : ℝ,
      (∑ i : Fin (T.cols j), ∫ x in T.η j i.castSucc y'..T.η j i.succ y', gL (pt x y')) =
        ∫ x in T.η j 0 y'..(T.η j 0 y' + L₁), gL (pt x y') := by
    intro y'
    have hs := sum_intervalIntegral_fin (fun i ↦ T.η j i y')
      (fun i ↦ hgL_int y' _ _)
    rwa [T.hη_period] at hs
  have hvL_int : ∀ k : Fin (T.cols j + 1),
      IntervalIntegrable (vL (T.η j k)) MeasureTheory.volume y₀ y₁ := by
    intro k
    have hy_le : y₀ ≤ y₁ :=
      (T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)).le
    have hη_cont : ContinuousOn (T.η j k) (Set.Icc y₀ y₁) := fun y hy ↦
      (T.hη_diff j k y hy).continuousAt.continuousWithinAt
    have hpt_cont : ContinuousOn (fun y ↦ pt (T.η j k y) y) (Set.Icc y₀ y₁) :=
      continuous_pt.comp_continuousOn (hη_cont.prodMk continuousOn_id)
    have hcont : ContinuousOn (vL (T.η j k)) (Set.Icc y₀ y₁) :=
      (((hu_cont.continuousOn.comp hpt_cont (fun _ _ ↦ Set.mem_univ _)).const_mul χ₂₂).sub
        ((hv_cont.continuousOn.comp hpt_cont (fun _ _ ↦ Set.mem_univ _)).const_mul χ₁₂)).sub
        ((((hu_cont.continuousOn.comp hpt_cont (fun _ _ ↦ Set.mem_univ _)).const_mul (-χ₁₂)).add
          ((hv_cont.continuousOn.comp hpt_cont (fun _ _ ↦ Set.mem_univ _)).const_mul χ₁₁)).mul
          (T.hη'_cont j k))
    exact hcont.intervalIntegrable_of_Icc hy_le
  have hsum_vert : (∑ i : Fin (T.cols j),
        ∫ y in y₀..y₁, (vL (T.η j i.succ) y - vL (T.η j i.castSucc) y)) =
      ∫ y in y₀..y₁, (vL (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩) y - vL (T.η j 0) y) :=
    sum_fin_sub_integral (fun k ↦ vL (T.η j k)) hvL_int
  have hu_sh : ∀ p : ℝ², dispU dx_m (p + L₁ • e0) - dispU dx_m p = D₁ :=
    dispU_shift_x_const_piecewise T hper_f hper_wm hiso_m
  have hv_sh : ∀ p : ℝ², dispV dx_m (p + L₁ • e0) - dispV dx_m p = C₁ :=
    dispV_shift_x_const_piecewise T hper_f hper_wm hiso_m
  have hderiv_N : ∀ y : ℝ, deriv (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩) y =
      deriv (T.η j 0) y := fun y ↦ by
    have hfn : T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ = fun t ↦ T.η j 0 t + L₁ :=
      funext (T.hη_period j)
    rw [hfn]; simp
  have hv_diff : ∀ y : ℝ, vL (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩) y - vL (T.η j 0) y =
      (χ₂₂ * D₁ - χ₁₂ * C₁) - (-χ₁₂ * D₁ + χ₁₁ * C₁) * deriv (T.η j 0) y := by
    intro y
    have hpt : pt (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ y) y =
        pt (T.η j 0 y) y + L₁ • e0 := by
      rw [T.hη_period, pt_add_L1_e0']
    dsimp only [vL]
    rw [hpt, hderiv_N y]
    have h1 := hu_sh (pt (T.η j 0 y) y)
    have h2 := hv_sh (pt (T.η j 0 y) y)
    linear_combination (χ₂₂ + χ₁₂ * deriv (T.η j 0) y) * h1 -
      (χ₁₂ + χ₁₁ * deriv (T.η j 0) y) * h2
  have hvert_val : (∫ y in y₀..y₁,
        (vL (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩) y - vL (T.η j 0) y)) =
      (χ₂₂ * D₁ - χ₁₂ * C₁) * (y₁ - y₀) -
        (-χ₁₂ * D₁ + χ₁₁ * C₁) * (T.η j 0 y₁ - T.η j 0 y₀) := by
    simp_rw [hv_diff]
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ χ₂₂ * D₁ - χ₁₂ * C₁)
        MeasureTheory.volume y₀ y₁ := intervalIntegrable_const
    have hint_η : IntervalIntegrable (fun y ↦ (-χ₁₂ * D₁ + χ₁₁ * C₁) * deriv (T.η j 0) y)
        MeasureTheory.volume y₀ y₁ :=
      ((T.hη'_cont j 0).intervalIntegrable_of_Icc
        (T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)).le).const_mul _
    rw [intervalIntegral.integral_sub hint_c hint_η, intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy ↦ by
          rw [Set.uIcc_of_le (T.hy_strict
            (show j.castSucc < j.succ from Nat.lt_succ_self j)).le] at hy
          exact (T.hη_diff j 0 y hy).hasDerivAt)
        ((T.hη'_cont j 0).intervalIntegrable_of_Icc
          (T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)).le)]
    ring
  have hhoriz_shift : ∀ (y' a : ℝ),
      (∫ x in a..(a + L₁), gL (pt x y')) - (∫ x in (0 : ℝ)..L₁, gL (pt x y')) =
        (-χ₁₂ * D₁ + χ₁₁ * C₁) * a := by
    intro y' a
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hgL_int y' 0 a) (hgL_int y' a (a + L₁))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hgL_int y' 0 L₁) (hgL_int y' L₁ (a + L₁))
    have hcomp : ∫ x in L₁..(a + L₁), gL (pt x y') = ∫ x in (0 : ℝ)..a, gL (pt (x + L₁) y') := by
      have hc := intervalIntegral.integral_comp_add_right (fun x ↦ gL (pt x y')) L₁
        (a := (0 : ℝ)) (b := a)
      simp [hc]
    have hdiff : ∀ x : ℝ, gL (pt (x + L₁) y') - gL (pt x y') = -χ₁₂ * D₁ + χ₁₁ * C₁ := by
      intro x
      rw [← pt_add_L1_e0']
      dsimp only [gL]
      linear_combination (-χ₁₂) * hu_sh (pt x y') + χ₁₁ * hv_sh (pt x y')
    have h1 : IntervalIntegrable (fun x ↦ gL (pt (x + L₁) y')) MeasureTheory.volume 0 a := by
      simpa only [add_sub_cancel_right] using (hgL_int y' (0 + L₁) (a + L₁)).comp_add_right L₁
    have hsub := intervalIntegral.integral_sub h1 (hgL_int y' 0 a)
    have hcongr : ∫ x in (0 : ℝ)..a, (gL (pt (x + L₁) y') - gL (pt x y')) =
        (-χ₁₂ * D₁ + χ₁₁ * C₁) * a := by
      simp_rw [hdiff]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    rw [hsub, ← hcomp] at hcongr
    linarith
  calc (∑ i : Fin (T.cols j),
        ((∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁, gL (pt x y₁)) -
          (∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀, gL (pt x y₀)) +
          ∫ y in y₀..y₁, (vL (T.η j i.succ) y - vL (T.η j i.castSucc) y)))
      = (∑ i : Fin (T.cols j), ∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁, gL (pt x y₁)) -
          (∑ i : Fin (T.cols j), ∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀, gL (pt x y₀)) +
          (∑ i : Fin (T.cols j),
            ∫ y in y₀..y₁, (vL (T.η j i.succ) y - vL (T.η j i.castSucc) y)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∫ x in T.η j 0 y₁..(T.η j 0 y₁ + L₁), gL (pt x y₁)) -
          (∫ x in T.η j 0 y₀..(T.η j 0 y₀ + L₁), gL (pt x y₀)) +
          ((χ₂₂ * D₁ - χ₁₂ * C₁) * (y₁ - y₀) -
            (-χ₁₂ * D₁ + χ₁₁ * C₁) * (T.η j 0 y₁ - T.η j 0 y₀)) := by
        rw [hsum_horiz y₁, hsum_horiz y₀, hsum_vert, hvert_val]
    _ = (∫ x in (0 : ℝ)..L₁, gL (pt x y₁)) - (∫ x in (0 : ℝ)..L₁, gL (pt x y₀)) +
          (χ₂₂ * D₁ - χ₁₂ * C₁) * (y₁ - y₀) := by
        linear_combination hhoriz_shift y₁ (T.η j 0 y₁) - hhoriz_shift y₀ (T.η j 0 y₀)

lemma edgeHoriz_intervalIntegrable {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} (χ₁₁ χ₂₂ χ₁₂ : ℝ)
    (hiso_m : IsPiecewiseC2Isometric T f dx_m) (hiso_b : IsPiecewiseC2Isometric T f dx_b)
    (j : Fin T.rows) (n₂ : ℤ) {y' : ℝ} (hy' : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ)) :
    ∀ u v : ℝ,
      IntervalIntegrable (edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (y' + (n₂ : ℝ) * L₂))
        MeasureTheory.volume u v := by
  let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  refine intervalIntegrable_of_piecewise_horiz T j y' hy' fun n₁ i ↦ ?_
  let Wm := getTile hiso_m j i n₁ n₂
  let Wb := getTile hiso_b j i n₁ n₂
  let γ : ℝ → ℝ² := fun t ↦ pt t (y' + (n₂ : ℝ) * L₂)
  refine ⟨fun x ↦ darbouxRotSubQuad Wb.fLoc Wb.dxLoc χ₁₁ χ₂₂ χ₁₂ (pt x (y' + (n₂ : ℝ) * L₂)) *
      partialX (dispW Wm.dxLoc) (pt x (y' + (n₂ : ℝ) * L₂)) -
    darbouxRot Wm.fLoc Wm.dxLoc (pt x (y' + (n₂ : ℝ) * L₂)) *
      partialX (fun r ↦ dispW Wb.dxLoc r - q r) (pt x (y' + (n₂ : ℝ) * L₂)), ?_, ?_⟩
  · intro x hx
    have hS := shiftedStrip_mem_pt_horiz T j i n₁ n₂ hy' ⟨hx.1, hx.2⟩
    have hU_m := Wm.hU.mem_nhds (Wm.hSU hS)
    have hU_b := Wb.hU.mem_nhds (Wb.hSU hS)
    have hPbt_c := (contDiffAt_darbouxRotSubQuad χ₁₁ χ₂₂ χ₁₂ (Wb.hf.contDiffAt hU_b)
      (Wb.hdx.contDiffAt hU_b)).continuousAt
    have hPm_c := (contDiffAt_darbouxRot (Wm.hf.contDiffAt hU_m)
      (Wm.hdx.contDiffAt hU_m)).continuousAt
    have hwmx_c := (contDiffAt_partialX (m := 1) (n := 2) (contDiffAt_dispW (k := 2)
      (Wm.hdx.contDiffAt hU_m)) le_rfl).continuousAt
    have hwtx_c := (contDiffAt_partialX (m := 1) (n := 2) ((contDiffAt_dispW (k := 2)
      (Wb.hdx.contDiffAt hU_b)).sub (contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂).contDiffAt)
      le_rfl).continuousAt
    have hpt_c : ContinuousAt γ x :=
      (continuous_pt.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact (((hPbt_c.comp (f := γ) hpt_c).mul (hwmx_c.comp (f := γ) hpt_c)).sub
      ((hPm_c.comp (f := γ) hpt_c).mul (hwtx_c.comp (f := γ) hpt_c))).continuousWithinAt
  · intro x hx
    have he := edgeHoriz_eq_loc (χ₁₁ := χ₁₁) (χ₂₂ := χ₂₂) (χ₁₂ := χ₁₂)
      hiso_m hiso_b j i n₁ n₂ hy' hx
    simpa using he

lemma piecewise_rhs_row {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f) (hper_wm : IsDoublyPeriodic L₁ L₂ (dispW dx_m))
    (hcurv : HasEffectiveCurvature L₁ L₂ dx_b χ₁₁ χ₂₂ χ₁₂)
    (hiso_m : IsPiecewiseC2Isometric T f dx_m) (hiso_b : IsPiecewiseC2Isometric T f dx_b)
    (j : Fin T.rows) :
    let y₀ := T.y j.castSucc
    let y₁ := T.y j.succ
    let c₁b := shiftXVal T hiso_b χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 0
    let wm := dispW dx_m
    (∑ i : Fin (T.cols j),
      ((∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁,
          edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₁ x) -
        (∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀,
          edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₀ x) +
        ∫ y in y₀..y₁,
          (edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.succ) y -
            edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.castSucc) y))) =
      ((∫ x in (0 : ℝ)..L₁, edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₁ x) -
          c₁b * wm (pt 0 y₁)) -
        ((∫ x in (0 : ℝ)..L₁, edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₀ x) -
          c₁b * wm (pt 0 y₀)) := by
  intro y₀ y₁ c₁b wm
  let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  let wt : ℝ² → ℝ := fun p ↦ dispW dx_b p - q p
  have hwt_per : IsDoublyPeriodic L₁ L₂ wt := (hasEffectiveCurvature_iff _ _ _ _ _ _).mp hcurv
  have hdx_m_cont : Continuous dx_m := ((isPiecewiseC2Isometric_iff T f dx_m).mp hiso_m).1
  have hwm_cont : Continuous wm := continuous_dispW hdx_m_cont
  have hdx_m_per_u := dispU_shift_x_const_piecewise T hper_f hper_wm hiso_m
  have hy_le : y₀ ≤ y₁ := (T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)).le
  have hy0_mem : y₀ ∈ Set.Icc y₀ y₁ := ⟨le_rfl, hy_le⟩
  have hy1_mem : y₁ ∈ Set.Icc y₀ y₁ := ⟨hy_le, le_rfl⟩
  have hEH_int : ∀ y' ∈ Set.Icc y₀ y₁,
      ∀ u v : ℝ, IntervalIntegrable (edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y')
        MeasureTheory.volume u v := fun y' hy' u v ↦ by
    have h := edgeHoriz_intervalIntegrable T χ₁₁ χ₂₂ χ₁₂ hiso_m hiso_b j 0 hy' u v
    simpa using h
  have hsum_horiz : ∀ y' ∈ Set.Icc y₀ y₁,
      (∑ i : Fin (T.cols j), ∫ x in T.η j i.castSucc y'..T.η j i.succ y',
          edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y' x) =
        ∫ x in T.η j 0 y'..(T.η j 0 y' + L₁), edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y' x := by
    intro y' hy'
    have hs := sum_intervalIntegral_fin (fun i ↦ T.η j i y') fun i ↦
      hEH_int y' hy' _ _
    rwa [T.hη_period] at hs
  have hEH_shift : ∀ y' ∈ Set.Icc y₀ y₁,
      (∫ x in T.η j 0 y'..(T.η j 0 y' + L₁), edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y' x) -
        (∫ x in (0 : ℝ)..L₁, edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y' x) =
        c₁b * (wm (pt (T.η j 0 y') y') - wm (pt 0 y')) := by
    intro y' hy'
    refine horiz_shift_integral_of_deriv_mul T j y' hy' (w := fun x ↦ wm (pt x y')) c₁b
      (hEH_int y' hy') (fun n₁ i ↦ ?_) (T.η j 0 y')
    let Wm := getTile hiso_m j i n₁ 0
    let γ : ℝ → ℝ² := fun t ↦ pt t y'
    have hy'' : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ) := hy'
    refine ⟨fun x ↦ dispW Wm.dxLoc (pt x y'), ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hS : (T.shiftedStrip j i n₁ 0).mem (pt x y') := by
        simpa using shiftedStrip_mem_pt_horiz T j i n₁ 0 hy'' hx
      dsimp only [wm]; rw [dispW_def, dispW_def, (Wm.heq (pt x y') hS).2]
    · intro x hx
      have hS : (T.shiftedStrip j i n₁ 0).mem (pt x y') := by
        simpa using shiftedStrip_mem_pt_horiz T j i n₁ 0 hy'' hx
      have hd := (contDiffAt_dispW (k := 2) (Wm.hdx.contDiffAt (Wm.hU.mem_nhds
        (Wm.hSU hS)))).differentiableAt two_ne_zero
      exact hd.comp x (by
        have hpt_eq : γ = fun t ↦ t • e0 + y' • e1 := funext fun t ↦ by
          ext k; fin_cases k <;> simp [γ]
        change DifferentiableAt ℝ γ x
        rw [hpt_eq]; exact (differentiableAt_id.smul_const e0).add (differentiableAt_const _))
    · intro x hx
      have hS : (T.shiftedStrip j i n₁ 0).mem (pt x y') := by
        simpa using shiftedStrip_mem_pt_horiz T j i n₁ 0 hy'' hx
      have hU_m := Wm.hU.mem_nhds (Wm.hSU hS)
      have hpt_c : ContinuousAt γ x :=
        (continuous_pt.comp (continuous_id.prodMk continuous_const)).continuousAt
      have hU_ev : ∀ᶠ t in 𝓝 x, γ t ∈ Wm.U := hpt_c.tendsto.eventually hU_m
      have hd_eq : ∀ᶠ t in 𝓝 x, deriv (fun s ↦ dispW Wm.dxLoc (pt s y')) t =
          partialX (dispW Wm.dxLoc) (γ t) := by
        filter_upwards [hU_ev] with t ht
        have hd_t : DifferentiableAt ℝ (dispW Wm.dxLoc) (γ t) :=
          (contDiffAt_dispW (k := 2) (Wm.hdx.contDiffAt (Wm.hU.mem_nhds ht))).differentiableAt
            two_ne_zero
        exact (slice_pt_x_hasDerivAt_at hd_t).deriv
      have hc_at : ContinuousAt (fun t ↦ partialX (dispW Wm.dxLoc) (γ t)) x :=
        ((contDiffAt_partialX (m := 1) (n := 2) (contDiffAt_dispW (k := 2)
          (Wm.hdx.contDiffAt hU_m)) le_rfl).continuousAt).comp (f := γ) hpt_c
      exact (hc_at.congr (hd_eq.mono fun _ h ↦ h.symm)).continuousWithinAt
    · intro x hx
      have hS0 : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i n₁ 0).mem (pt t y') := by
        simpa using eventually_mem_shiftedStrip_horiz T j i n₁ 0 hy'' hx
      have hS1 : ∀ᶠ t in 𝓝 (x + L₁), (T.shiftedStrip j i (n₁ + 1) 0).mem (pt t y') := by
        have hsub : (x + L₁) - L₁ = x := by ring
        have hmap : Filter.Tendsto (fun t : ℝ ↦ t - L₁) (𝓝 (x + L₁)) (𝓝 x) := by
          have hc : ContinuousAt (fun t : ℝ ↦ t - L₁) (x + L₁) :=
            continuousAt_id.sub continuousAt_const
          exact (congrArg 𝓝 hsub) ▸ hc.tendsto
        filter_upwards [hmap.eventually hS0] with t ht
        rw [show pt t y' = pt (t - L₁) y' + L₁ • e0 by rw [pt_add_L1_e0']; ring_nf]
        exact (mem_shiftedStrip_add_x T j i n₁ 0 (pt (t - L₁) y')).mp ht
      have hsx := shiftXDiff_eq_horiz_trace hper_f hcurv hiso_b j i n₁ 0 hS0
      rw [shiftXVal_eq_of_mem T hper_f hcurv hiso_b j i n₁ 0 hS0.self_of_nhds,
        (shiftVals_global_const T hper_f hcurv hiso_b).1 j i n₁ 0] at hsx
      have hd_f_per : deriv (fun t ↦ f (pt t y')) (x + L₁) = deriv (fun t ↦ f (pt t y')) x := by
        have h1 : (fun t ↦ f (pt (t + L₁) y')) = fun t ↦ f (pt t y') := funext fun t ↦ by
          rw [← pt_add_L1_e0']; exact periodic_add_e0 hper_f (pt t y')
        have h2 := congrArg (fun fn : ℝ → ℝ ↦ deriv fn x) h1
        rw [← deriv_comp_add_const (fun t ↦ f (pt t y')) L₁ x]; exact h2
      have hd_wm_per :
          deriv (fun t ↦ wm (pt t y')) (x + L₁) = deriv (fun t ↦ wm (pt t y')) x := by
        have h1 : (fun t ↦ wm (pt (t + L₁) y')) = fun t ↦ wm (pt t y') := funext fun t ↦ by
          rw [← pt_add_L1_e0']; exact periodic_add_e0 hper_wm (pt t y')
        have h2 := congrArg (fun fn : ℝ → ℝ ↦ deriv fn x) h1
        rw [← deriv_comp_add_const (fun t ↦ wm (pt t y')) L₁ x]; exact h2
      have hd_wb_per :
          deriv (fun t ↦ dispW dx_b (pt t y')) (x + L₁) - partialX q (pt (x + L₁) y') =
            deriv (fun t ↦ dispW dx_b (pt t y')) x - partialX q (pt x y') := by
        have h1 : (fun t ↦ wt (pt (t + L₁) y')) = fun t ↦ wt (pt t y') := funext fun t ↦ by
          rw [← pt_add_L1_e0']; exact periodic_add_e0 hwt_per (pt t y')
        have hq_d : ∀ t : ℝ, HasDerivAt (fun s ↦ q (pt s y')) (partialX q (pt t y')) t := fun t ↦
          slice_pt_x_hasDerivAt_at ((contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂).differentiable
            two_ne_zero (pt t y'))
        have hwb0 : deriv (fun t ↦ dispW dx_b (pt t y')) x - partialX q (pt x y') =
            deriv (fun t ↦ wt (pt t y')) x := by
          have hWb0 := getTile hiso_b j i n₁ 0
          have hdw := horiz_deriv_of_strip (g := dispW dx_b) (gLoc := dispW hWb0.dxLoc)
            hWb0.hU hWb0.hSU (fun r hr ↦ ((contDiffAt_dispW (k := 2) (hWb0.hdx.contDiffAt
              (hWb0.hU.mem_nhds hr))).differentiableAt two_ne_zero).differentiableWithinAt)
            (fun r hr ↦ by rw [dispW_def, dispW_def, (hWb0.heq r hr).2]) hS0
          have hsub := (hdw.fun_sub (hq_d x)).deriv.symm
          rwa [← hdw.deriv] at hsub
        have hwb1 : deriv (fun t ↦ dispW dx_b (pt t y')) (x + L₁) - partialX q (pt (x + L₁) y') =
            deriv (fun t ↦ wt (pt t y')) (x + L₁) := by
          have hWb1 := getTile hiso_b j i (n₁ + 1) 0
          have hdw := horiz_deriv_of_strip (g := dispW dx_b) (gLoc := dispW hWb1.dxLoc)
            hWb1.hU hWb1.hSU (fun r hr ↦ ((contDiffAt_dispW (k := 2) (hWb1.hdx.contDiffAt
              (hWb1.hU.mem_nhds hr))).differentiableAt two_ne_zero).differentiableWithinAt)
            (fun r hr ↦ by rw [dispW_def, dispW_def, (hWb1.heq r hr).2]) hS1
          have hsub := (hdw.fun_sub (hq_d (x + L₁))).deriv.symm
          rwa [← hdw.deriv] at hsub
        have h2 := congrArg (fun fn : ℝ → ℝ ↦ deriv fn x) h1
        rw [hwb0, hwb1, ← deriv_comp_add_const (fun t ↦ wt (pt t y')) L₁ x]; exact h2
      have hd_vm_per :
          deriv (fun t ↦ dispV dx_m (pt t y')) (x + L₁) =
            deriv (fun t ↦ dispV dx_m (pt t y')) x := by
        have h1 : (fun t ↦ dispV dx_m (pt (t + L₁) y')) =
            fun t ↦ dispV dx_m (pt t y') + (dispV dx_m (pt L₁ 0) - dispV dx_m 0) :=
          funext fun t ↦ by
            rw [← pt_add_L1_e0', ← dispV_shift_x_const_piecewise T hper_f hper_wm hiso_m (pt t y')]
            ring
        have h2 := congrArg (fun fn : ℝ → ℝ ↦ deriv fn x) h1
        rw [← deriv_comp_add_const (fun t ↦ dispV dx_m (pt t y')) L₁ x, h2]
        simp
      have hd_vb_shift : deriv (fun t ↦ dispV dx_b (pt t y')) (x + L₁) =
          deriv (fun t ↦ dispV dx_b (pt t y' + L₁ • e0)) x := by
        have h1 : (fun t ↦ dispV dx_b (pt (t + L₁) y')) =
            fun t ↦ dispV dx_b (pt t y' + L₁ • e0) := funext fun t ↦ by rw [pt_add_L1_e0']
        rw [← deriv_comp_add_const (fun t ↦ dispV dx_b (pt t y')) L₁ x, h1]
      have hd_wm_loc :
          deriv (fun t ↦ wm (pt t y')) x = deriv (fun t ↦ dispW Wm.dxLoc (pt t y')) x := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [hS0] with t ht
        dsimp only [wm]; rw [dispW_def, dispW_def, (Wm.heq (pt t y') ht).2]
      rw [edgeHoriz_def, edgeHoriz_def, ← hd_wm_loc, hd_wm_per, hd_wb_per, hd_vm_per, hd_f_per,
        hd_vb_shift, ← pt_add_L1_e0']
      dsimp only [q] at hsx
      linear_combination (by linarith [hsx] :
        ((-deriv (fun t ↦ dispV dx_b (pt t y' + L₁ • e0)) x -
            deriv (fun t ↦ f (pt t y')) x *
              partialY (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) (pt x y' + L₁ • e0)) -
          (-deriv (fun t ↦ dispV dx_b (pt t y')) x -
            deriv (fun t ↦ f (pt t y')) x *
              partialY (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) (pt x y'))) = c₁b) *
        deriv (fun t ↦ wm (pt t y')) x
  have hEV_int : ∀ k : Fin (T.cols j + 1),
      IntervalIntegrable (edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j k))
        MeasureTheory.volume y₀ y₁ := by
    intro k
    have hk_cases : ∃ i : Fin (T.cols j),
        (∀ y ∈ Set.Icc y₀ y₁, (T.shiftedStrip j i 0 0).mem (pt (T.η j k y) y)) ∧
        (∀ y ∈ Set.Ioo y₀ y₁, ∀ᶠ t in 𝓝 y, (T.shiftedStrip j i 0 0).mem (pt (T.η j k t) t)) := by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp k.isLt) with hlt | heq
      · refine ⟨⟨k, hlt⟩, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · have hy' : y ∈ Set.Icc (T.y j.castSucc) (T.y j.succ) := hy
          have hle := T.hη_le j ⟨k, hlt⟩ y hy'
          have hk0 : (⟨k, hlt⟩ : Fin (T.cols j)).castSucc = k := Fin.ext rfl
          exact shiftedStrip_mem_pt T j ⟨k, hlt⟩ 0 0 _ y (by simpa using hy')
            (by simp only [Set.mem_Icc, Int.cast_zero, zero_mul, sub_zero, hk0]
                exact ⟨le_rfl, hle⟩)
        · filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
          have ht' : t ∈ Set.Icc (T.y j.castSucc) (T.y j.succ) := ⟨ht.1.le, ht.2.le⟩
          have hle := T.hη_le j ⟨k, hlt⟩ t ht'
          have hk0 : (⟨k, hlt⟩ : Fin (T.cols j)).castSucc = k := Fin.ext rfl
          exact shiftedStrip_mem_pt T j ⟨k, hlt⟩ 0 0 _ t (by simpa using ht')
            (by simp only [Set.mem_Icc, Int.cast_zero, zero_mul, sub_zero, hk0]
                exact ⟨le_rfl, hle⟩)
      · have hpos := T.hcols j
        let iL : Fin (T.cols j) := ⟨T.cols j - 1, Nat.sub_lt hpos Nat.one_pos⟩
        have hsucc : iL.succ = k := Fin.ext (by simp [iL, heq]; omega)
        refine ⟨iL, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · have hy' : y ∈ Set.Icc (T.y j.castSucc) (T.y j.succ) := hy
          have hle := T.hη_le j iL y hy'
          rw [hsucc] at hle
          exact shiftedStrip_mem_pt T j iL 0 0 _ y (by simpa using hy')
            (by simp only [Set.mem_Icc, Int.cast_zero, zero_mul, sub_zero, hsucc]
                exact ⟨hle, le_rfl⟩)
        · filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
          have ht' : t ∈ Set.Icc (T.y j.castSucc) (T.y j.succ) := ⟨ht.1.le, ht.2.le⟩
          have hle := T.hη_le j iL t ht'
          rw [hsucc] at hle
          exact shiftedStrip_mem_pt T j iL 0 0 _ t (by simpa using ht')
            (by simp only [Set.mem_Icc, Int.cast_zero, zero_mul, sub_zero, hsucc]
                exact ⟨hle, le_rfl⟩)
    obtain ⟨i, hi_cc, hi_oo⟩ := hk_cases
    let Wm := getTile hiso_m j i 0 0
    let Wb := getTile hiso_b j i 0 0
    let γk : ℝ → ℝ² := fun y ↦ pt (T.η j k y) y
    let A : ℝ² → ℝ := fun r ↦
      -(darbouxRotSubQuad Wb.fLoc Wb.dxLoc χ₁₁ χ₂₂ χ₁₂ r * partialY (dispW Wm.dxLoc) r -
        darbouxRot Wm.fLoc Wm.dxLoc r * partialY (fun s ↦ dispW Wb.dxLoc s - q s) r)
    let B : ℝ² → ℝ := fun r ↦
      darbouxRotSubQuad Wb.fLoc Wb.dxLoc χ₁₁ χ₂₂ χ₁₂ r * partialX (dispW Wm.dxLoc) r -
        darbouxRot Wm.fLoc Wm.dxLoc r * partialX (fun s ↦ dispW Wb.dxLoc s - q s) r
    let locFn : ℝ → ℝ := fun y ↦ A (γk y) - B (γk y) * deriv (T.η j k) y
    have hloc_cont : ContinuousOn locFn (Set.Icc y₀ y₁) := by
      have hη_cont : ContinuousOn (T.η j k) (Set.Icc y₀ y₁) := fun y hy ↦
        (T.hη_diff j k y hy).continuousAt.continuousWithinAt
      have hpt_cont : ContinuousOn γk (Set.Icc y₀ y₁) :=
        continuous_pt.comp_continuousOn (hη_cont.prodMk continuousOn_id)
      have hAB_cont : ∀ y ∈ Set.Icc y₀ y₁,
          ContinuousAt A (γk y) ∧ ContinuousAt B (γk y) := by
        intro y hy
        have hS := hi_cc y hy
        have hU_m := Wm.hU.mem_nhds (Wm.hSU hS)
        have hU_b := Wb.hU.mem_nhds (Wb.hSU hS)
        have hPbt_c := (contDiffAt_darbouxRotSubQuad χ₁₁ χ₂₂ χ₁₂ (Wb.hf.contDiffAt hU_b)
          (Wb.hdx.contDiffAt hU_b)).continuousAt
        have hPm_c := (contDiffAt_darbouxRot (Wm.hf.contDiffAt hU_m)
          (Wm.hdx.contDiffAt hU_m)).continuousAt
        have hwmx_c := (contDiffAt_partialX (m := 1) (n := 2) (contDiffAt_dispW (k := 2)
          (Wm.hdx.contDiffAt hU_m)) le_rfl).continuousAt
        have hwmy_c := (contDiffAt_partialY (m := 1) (n := 2) (contDiffAt_dispW (k := 2)
          (Wm.hdx.contDiffAt hU_m)) le_rfl).continuousAt
        have hwtx_c := (contDiffAt_partialX (m := 1) (n := 2) ((contDiffAt_dispW (k := 2)
          (Wb.hdx.contDiffAt hU_b)).sub (contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂).contDiffAt)
          le_rfl).continuousAt
        have hwty_c := (contDiffAt_partialY (m := 1) (n := 2) ((contDiffAt_dispW (k := 2)
          (Wb.hdx.contDiffAt hU_b)).sub (contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂).contDiffAt)
          le_rfl).continuousAt
        exact ⟨((hPbt_c.mul hwmy_c).sub (hPm_c.mul hwty_c)).neg,
          (hPbt_c.mul hwmx_c).sub (hPm_c.mul hwtx_c)⟩
      intro y hy
      have hA_w : ContinuousWithinAt (fun t ↦ A (γk t)) (Set.Icc y₀ y₁) y :=
        (hAB_cont y hy).1.comp_continuousWithinAt (hpt_cont y hy)
      have hB_w : ContinuousWithinAt (fun t ↦ B (γk t)) (Set.Icc y₀ y₁) y :=
        (hAB_cont y hy).2.comp_continuousWithinAt (hpt_cont y hy)
      exact hA_w.sub (hB_w.mul (T.hη'_cont j k y hy))
    refine intervalIntegrable_congr_Ioo hy_le (hloc_cont.intervalIntegrable_of_Icc hy_le) ?_
    intro y hy
    exact edgeVert_eq_loc (χ₁₁ := χ₁₁) (χ₂₂ := χ₂₂) (χ₁₂ := χ₁₂)
      hiso_m hiso_b j i 0 0 (hi_oo y hy) (T.hη_diff j k y ⟨hy.1.le, hy.2.le⟩)
  have hsum_vert : (∑ i : Fin (T.cols j),
        ∫ y in y₀..y₁,
          (edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.succ) y -
            edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.castSucc) y)) =
      ∫ y in y₀..y₁,
        (edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩) y -
          edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j 0) y) :=
    sum_fin_sub_integral (fun k ↦ edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j k)) hEV_int
  have hderiv_N : ∀ y : ℝ, deriv (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩) y =
      deriv (T.η j 0) y := fun y ↦ by
    have hfn : T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ = fun t ↦ T.η j 0 t + L₁ :=
      funext (T.hη_period j)
    rw [hfn]; simp
  have hev_diff : ∀ y ∈ Set.Ioo y₀ y₁,
      edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩) y -
        edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j 0) y =
        -c₁b * deriv (fun t ↦ wm (pt (T.η j 0 t) t)) y := by
    intro y hy
    let i0 : Fin (T.cols j) := ⟨0, T.hcols j⟩
    have h0 : i0.castSucc = 0 := Fin.ext rfl
    have hS0 : ∀ᶠ t in 𝓝 y, (T.shiftedStrip j i0 0 0).mem (pt (T.η j 0 t) t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      have ht' : t ∈ Set.Icc (T.y j.castSucc) (T.y j.succ) := ⟨ht.1.le, ht.2.le⟩
      have hle := T.hη_le j i0 t ht'
      exact shiftedStrip_mem_pt T j i0 0 0 _ t (by simpa using ht')
        (by simp only [Set.mem_Icc, Int.cast_zero, zero_mul, sub_zero, h0]
            exact ⟨le_rfl, hle⟩)
    have hη_d := T.hη_diff j 0 y ⟨hy.1.le, hy.2.le⟩
    have hsx := shiftXDiff_eq_curve_trace hper_f hcurv hiso_b j i0 0 0 hS0 hη_d
    rw [shiftXVal_eq_of_mem T hper_f hcurv hiso_b j i0 0 0 hS0.self_of_nhds,
      (shiftVals_global_const T hper_f hcurv hiso_b).1 j i0 0 0] at hsx
    have hcurve_eq : ∀ t : ℝ,
        pt (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ t) t = pt (T.η j 0 t) t + L₁ • e0 :=
      fun t ↦ by rw [T.hη_period, pt_add_L1_e0']
    have hpt_per_u : deriv (fun t ↦ dispU dx_m (pt (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ t) t)) y =
        deriv (fun t ↦ dispU dx_m (pt (T.η j 0 t) t)) y := by
      have h1 : (fun t ↦ dispU dx_m (pt (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ t) t)) =
          fun t ↦ dispU dx_m (pt (T.η j 0 t) t) + (dispU dx_m (pt L₁ 0) - dispU dx_m 0) :=
        funext fun t ↦ by
          rw [hcurve_eq t, ← hdx_m_per_u (pt (T.η j 0 t) t)]; ring
      rw [h1]; simp
    have hpt_per_f : deriv (fun t ↦ f (pt (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ t) t)) y =
        deriv (fun t ↦ f (pt (T.η j 0 t) t)) y := by
      have h1 : (fun t ↦ f (pt (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ t) t)) =
          fun t ↦ f (pt (T.η j 0 t) t) := funext fun t ↦ by
        rw [hcurve_eq t]; exact periodic_add_e0 hper_f _
      rw [h1]
    have hpt_per_wm : deriv (fun t ↦ wm (pt (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ t) t)) y =
        deriv (fun t ↦ wm (pt (T.η j 0 t) t)) y := by
      have h1 : (fun t ↦ wm (pt (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ t) t)) =
          fun t ↦ wm (pt (T.η j 0 t) t) := funext fun t ↦ by
        rw [hcurve_eq t]; exact periodic_add_e0 hper_wm _
      rw [h1]
    have hpt_per_wt :
        deriv (fun t ↦ dispW dx_b (pt (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ t) t) -
            q (pt (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ t) t)) y =
          deriv (fun t ↦ dispW dx_b (pt (T.η j 0 t) t) - q (pt (T.η j 0 t) t)) y := by
      have h1 : (fun t ↦ wt (pt (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ t) t)) =
          fun t ↦ wt (pt (T.η j 0 t) t) := funext fun t ↦ by
        rw [hcurve_eq t]; exact periodic_add_e0 hwt_per _
      exact congrArg (fun fn : ℝ → ℝ ↦ deriv fn y) h1
    have hpt_ub : deriv (fun t ↦ dispU dx_b (pt (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩ t) t)) y =
        deriv (fun t ↦ dispU dx_b (pt (T.η j 0 t) t + L₁ • e0)) y := by
      simp_rw [hcurve_eq]
    rw [edgeVert_def, edgeVert_def, hpt_per_u, hpt_per_f, hpt_per_wm, hpt_per_wt, hpt_ub,
      hcurve_eq y]
    dsimp only [q] at hsx
    linear_combination (by linarith [hsx] :
      ((deriv (fun t ↦ dispU dx_b (pt (T.η j 0 t) t + L₁ • e0)) y +
          deriv (fun t ↦ f (pt (T.η j 0 t) t)) y *
            partialX (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) (pt (T.η j 0 y) y + L₁ • e0)) -
        (deriv (fun t ↦ dispU dx_b (pt (T.η j 0 t) t)) y +
          deriv (fun t ↦ f (pt (T.η j 0 t) t)) y *
            partialX (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) (pt (T.η j 0 y) y))) = c₁b) *
      (-deriv (fun t ↦ wm (pt (T.η j 0 t) t)) y)
  have hderiv_wm_curve : ∀ y ∈ Set.Ioo y₀ y₁,
      HasDerivAt (fun t ↦ wm (pt (T.η j 0 t) t))
        (deriv (fun t ↦ wm (pt (T.η j 0 t) t)) y) y := by
    intro y hy
    let i0 : Fin (T.cols j) := ⟨0, T.hcols j⟩
    let Wm := getTile hiso_m j i0 0 0
    have h0 : i0.castSucc = 0 := Fin.ext rfl
    have hS0 : ∀ᶠ t in 𝓝 y, (T.shiftedStrip j i0 0 0).mem (pt (T.η j 0 t) t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      have ht' : t ∈ Set.Icc (T.y j.castSucc) (T.y j.succ) := ⟨ht.1.le, ht.2.le⟩
      have hle := T.hη_le j i0 t ht'
      exact shiftedStrip_mem_pt T j i0 0 0 _ t (by simpa using ht')
        (by simp only [Set.mem_Icc, Int.cast_zero, zero_mul, sub_zero, h0]
            exact ⟨le_rfl, hle⟩)
    have hdw := curve_deriv_of_strip (g := wm) (gLoc := dispW Wm.dxLoc) Wm.hU Wm.hSU
      (fun r hr ↦ ((contDiffAt_dispW (k := 2) (Wm.hdx.contDiffAt
        (Wm.hU.mem_nhds hr))).differentiableAt two_ne_zero).differentiableWithinAt)
      (fun r hr ↦ by dsimp only [wm]; rw [dispW_def, dispW_def, (Wm.heq r hr).2])
      hS0 (T.hη_diff j 0 y ⟨hy.1.le, hy.2.le⟩)
    rw [hdw.deriv]
    exact hdw
  have hvert_val : (∫ y in y₀..y₁,
        (edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩) y -
          edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j 0) y)) =
      -c₁b * (wm (pt (T.η j 0 y₁) y₁) - wm (pt (T.η j 0 y₀) y₀)) := by
    have hint_diff : IntervalIntegrable
        (fun y ↦ edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j ⟨T.cols j, Nat.lt_succ_self _⟩) y -
          edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j 0) y)
        MeasureTheory.volume y₀ y₁ := (hEV_int ⟨T.cols j, Nat.lt_succ_self _⟩).sub (hEV_int 0)
    have hint_rhs : IntervalIntegrable
        (fun y ↦ -c₁b * deriv (fun t ↦ wm (pt (T.η j 0 t) t)) y) MeasureTheory.volume y₀ y₁ :=
      intervalIntegrable_congr_Ioo hy_le hint_diff (fun y hy ↦ (hev_diff y hy).symm)
    have hcongr := intervalIntegral_congr_Ioo hy_le hev_diff
    have hη_cont : ContinuousOn (T.η j 0) (Set.Icc y₀ y₁) := fun y hy ↦
      (T.hη_diff j 0 y hy).continuousAt.continuousWithinAt
    have hwm_curve_cont : ContinuousOn (fun t ↦ wm (pt (T.η j 0 t) t)) (Set.Icc y₀ y₁) :=
      hwm_cont.continuousOn.comp (continuous_pt.comp_continuousOn (hη_cont.prodMk continuousOn_id))
        (fun _ _ ↦ Set.mem_univ _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy_le
      (hwm_curve_cont.const_mul (-c₁b))
      (fun y hy ↦ (hderiv_wm_curve y hy).const_mul (-c₁b)) hint_rhs
    rw [hcongr]
    simpa [mul_sub] using hftc
  calc (∑ i : Fin (T.cols j),
        ((∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁,
            edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₁ x) -
          (∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀,
            edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₀ x) +
          ∫ y in y₀..y₁,
            (edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.succ) y -
              edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.castSucc) y)))
      = (∑ i : Fin (T.cols j),
          ∫ x in T.η j i.castSucc y₁..T.η j i.succ y₁, edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₁ x) -
        (∑ i : Fin (T.cols j),
          ∫ x in T.η j i.castSucc y₀..T.η j i.succ y₀, edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₀ x) +
        (∑ i : Fin (T.cols j),
          ∫ y in y₀..y₁,
            (edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.succ) y -
              edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.castSucc) y)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∫ x in T.η j 0 y₁..(T.η j 0 y₁ + L₁), edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₁ x) -
          (∫ x in T.η j 0 y₀..(T.η j 0 y₀ + L₁), edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₀ x) -
          c₁b * (wm (pt (T.η j 0 y₁) y₁) - wm (pt (T.η j 0 y₀) y₀)) := by
        rw [hsum_horiz y₁ hy1_mem, hsum_horiz y₀ hy0_mem, hsum_vert, hvert_val]; ring
    _ = ((∫ x in (0 : ℝ)..L₁, edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₁ x) - c₁b * wm (pt 0 y₁)) -
          ((∫ x in (0 : ℝ)..L₁, edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ y₀ x) -
            c₁b * wm (pt 0 y₀)) := by
        linear_combination hEH_shift y₁ hy1_mem - hEH_shift y₀ hy0_mem


end

end Papers.arxiv_2511_00223
