module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vade Shah, Yohan John, Ethan Freifeld,
Lily Y. Chen, and Jason R. Marden, "Cooling Under Convexity: An Inventory Control Perspective
on Industrial Refrigeration", arXiv:2510.03448 (v1), https://arxiv.org/abs/2510.03448.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2510_03448.Deterministic

import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-!
# Deterministic Optimal Load Shifting: Supporting-Slope Optimality (Theorem 1)

Supporting-slope optimality, uniqueness, and non-increasing monotonicity proofs for Algorithm 1
(`loadShift`) in deterministic inventory control with convex ordering costs (`arXiv:2510.03448v1`,
Section IV-B, Theorem 1).

## Main declarations

- `Papers.arxiv_2510_03448.loadShiftFrom_cost_le_carry`: suffix cost domination with
  supporting-slope carry-in surplus `g * s` and strict inequality on disagreement.
- `Papers.arxiv_2510_03448.loadShift_optimal`: feasibility, global optimality, strict
  suboptimality of every distinct feasible profile, and non-increasing monotonicity of
  `loadShift μ 0 0` for strictly positive `μ`.
- `Papers.arxiv_2510_03448.eq_loadShift_of_optimal`: uniqueness of the optimal deterministic
  order profile (`u = loadShift μ 0 0`).
- `Papers.arxiv_2510_03448.antitone_of_optimal`: any optimal deterministic order profile for
  strictly positive `μ` is non-increasing (`Antitone u`).
- `Papers.arxiv_2510_03448.deterministic_optimal`: Theorem 1
  for an explicit `DemandModel N Ω P` with `D.delta = 0`.

## Source correspondence

- `acc_draft.tex`:
  - Section IV-B, Theorem 1 (lines 359–440):
    `loadShiftFrom_cost_le_carry`, `loadShift_optimal`, `eq_loadShift_of_optimal`,
    `antitone_of_optimal`, `deterministic_optimal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03448

open Finset Set

/-! ### 1. Supporting-Slope Lemmas for Strictly Convex Ordering Costs -/

/-- Strict supporting-line inequality for a strictly convex, increasing function `G` on `[0, ∞)`:
at every `c > 0`, the right-derivative slope `g ≥ 0` satisfies `G c + g * (x - c) < G x` for all
`x ≥ 0` with `x ≠ c`. -/
private lemma convex_strict_subgradient_exists {G : ℝ → ℝ} (hG : IsConvexOrderCost G) {c : ℝ}
    (hc : 0 < c) :
    ∃ g : ℝ, 0 ≤ g ∧ (∀ x : ℝ, 0 ≤ x → G c + g * (x - c) ≤ G x) ∧
      ∀ x : ℝ, 0 ≤ x → x ≠ c → G c + g * (x - c) < G x := by
  have hsc : StrictConvexOn ℝ (Ici (0 : ℝ)) G := hG.strictConvexOn
  set S : Set ℝ := (fun y ↦ (G y - G c) / (y - c)) '' Ioi c
  have hS_ne : S.Nonempty :=
    ⟨(G (c + 1) - G c) / ((c + 1) - c), c + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
  have hsec_lt : ∀ {x y : ℝ}, 0 ≤ x → x < c → c < y →
      (G c - G x) / (c - x) < (G y - G c) / (y - c) := by
    intro x y hx hxc hcy
    have hcx' : 0 < c - x := sub_pos.mpr hxc
    have hcy' : 0 < y - c := sub_pos.mpr hcy
    have hxy : 0 < y - x := by linarith
    set t : ℝ := (c - x) / (y - x)
    have ht0 : 0 < t := div_pos hcx' hxy
    have ht1 : 0 < 1 - t := sub_pos.mpr ((div_lt_one hxy).mpr (by linarith))
    have hcomb := hsc.2 hx (lt_trans hc hcy).le (by linarith) ht1 ht0 (sub_add_cancel 1 t)
    have harg : (1 - t) • x + t • y = c := by
      simp only [smul_eq_mul, t]; field_simp [hxy.ne']; ring
    rw [harg] at hcomb
    simp only [smul_eq_mul] at hcomb
    have hcomb' : (y - x) * G c < (y - c) * G x + (c - x) * G y := by
      have hm := mul_lt_mul_of_pos_left hcomb hxy
      have hr : (y - x) * ((1 - t) * G x + t * G y) = (y - c) * G x + (c - x) * G y := by
        simp only [t]; field_simp [hxy.ne']; ring
      linarith
    rw [div_lt_div_iff₀ hcx' hcy']
    linarith
  have hsec_right_lt : ∀ {y z : ℝ}, c < y → y < z →
      (G y - G c) / (y - c) < (G z - G c) / (z - c) := by
    intro y z hcy hyz
    have hcy' : 0 < y - c := sub_pos.mpr hcy
    have hcz' : 0 < z - c := sub_pos.mpr (lt_trans hcy hyz)
    set t : ℝ := (y - c) / (z - c)
    have ht0 : 0 < t := div_pos hcy' hcz'
    have ht1 : 0 < 1 - t := sub_pos.mpr ((div_lt_one hcz').mpr (by linarith))
    have hcomb := hsc.2 hc.le (lt_trans hc (lt_trans hcy hyz)).le (by linarith) ht1 ht0
      (sub_add_cancel 1 t)
    have harg : (1 - t) • c + t • z = y := by
      simp only [smul_eq_mul, t]; field_simp [hcz'.ne']; ring
    rw [harg] at hcomb
    simp only [smul_eq_mul] at hcomb
    have hcomb' : (z - c) * G y < (z - y) * G c + (y - c) * G z := by
      have hm := mul_lt_mul_of_pos_left hcomb hcz'
      have hr : (z - c) * ((1 - t) * G c + t * G z) = (z - y) * G c + (y - c) * G z := by
        simp only [t]; field_simp [hcz'.ne']; ring
      linarith
    rw [div_lt_div_iff₀ hcy' hcz']
    linarith
  have hS_bdd : BddBelow S := by
    refine ⟨(G c - G 0) / (c - 0), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hsec_lt le_rfl hc hy).le
  set g : ℝ := sInf S
  have hg_nonneg : 0 ≤ g := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (hG.monotoneOn hc.le (lt_trans hc hy).le hy.le))
      (sub_pos.mpr hy).le
  have hstrict : ∀ x : ℝ, 0 ≤ x → x ≠ c → G c + g * (x - c) < G x := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hxc | hcx
    · set m : ℝ := (x + c) / 2
      have hxm : x < m := by simp only [m]; linarith
      have hmc : m < c := by simp only [m]; linarith
      have hm0 : 0 ≤ m := by linarith
      have hle_g : (G c - G m) / (c - m) ≤ g := by
        refine le_csInf hS_ne ?_
        rintro _ ⟨y, hy, rfl⟩
        exact (hsec_lt hm0 hmc hy).le
      have hlt_sec : (G c - G x) / (c - x) < (G c - G m) / (c - m) := by
        have hcx' : 0 < c - x := sub_pos.mpr hxc
        have hcm' : 0 < c - m := sub_pos.mpr hmc
        have hcomb := hsc.2 hx hc.le hxc.ne (show (0 : ℝ) < 1 / 2 by norm_num)
          (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
        have harg : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • c = m := by
          simp only [smul_eq_mul, m]; ring
        rw [harg] at hcomb
        simp only [smul_eq_mul] at hcomb
        rw [div_lt_div_iff₀ hcx' hcm']
        have hcm_eq : c - m = (c - x) / 2 := by simp only [m]; ring
        rw [hcm_eq]
        nlinarith
      have hlt_g : (G c - G x) / (c - x) < g := lt_of_lt_of_le hlt_sec hle_g
      have hmul := mul_lt_mul_of_pos_right hlt_g (sub_pos.mpr hxc)
      rw [div_mul_cancel₀ _ (sub_pos.mpr hxc).ne'] at hmul
      linarith
    · set m : ℝ := (c + x) / 2
      have hcm : c < m := by simp only [m]; linarith
      have hmx : m < x := by simp only [m]; linarith
      have hge_g : g ≤ (G m - G c) / (m - c) := csInf_le hS_bdd ⟨m, hcm, rfl⟩
      have hlt_g : g < (G x - G c) / (x - c) := lt_of_le_of_lt hge_g (hsec_right_lt hcm hmx)
      have hmul := mul_lt_mul_of_pos_right hlt_g (sub_pos.mpr hcx)
      rw [div_mul_cancel₀ _ (sub_pos.mpr hcx).ne'] at hmul
      linarith
  refine ⟨g, hg_nonneg, fun x hx ↦ ?_, hstrict⟩
  by_cases h : x = c
  · subst h; simp
  · exact (hstrict x hx h).le

/-- Monotonicity of supporting slopes: if `g₁` supports `G` at `c₁` and `g₂` supports `G` at `c₂`
with `0 ≤ c₂ < c₁`, then `g₂ ≤ g₁`. -/
private lemma slope_le_of_lt {G : ℝ → ℝ} {c₁ c₂ g₁ g₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hlt : c₂ < c₁)
    (hg₁ : ∀ x, 0 ≤ x → G c₁ + g₁ * (x - c₁) ≤ G x)
    (hg₂ : ∀ x, 0 ≤ x → G c₂ + g₂ * (x - c₂) ≤ G x) :
    g₂ ≤ g₁ := by
  have h1 := hg₁ c₂ hc₂
  have h2 := hg₂ c₁ hc₁
  have hdiff : (g₂ - g₁) * (c₁ - c₂) ≤ 0 := by linarith
  have hpos : 0 < c₁ - c₂ := sub_pos.mpr hlt
  nlinarith

/-! ### 2. Suffix Cost Domination and Theorem 1 -/

/-- Core optimality induction on a suffix `[k, N)` with carry-in surplus `s ≥ 0`:
for strictly positive demands `w` and any nonnegative `u : Fin N → ℝ` satisfying
`rangeSum w k m ≤ rangeSum u k m + s` for all `k ≤ m ≤ N`, there exists a nonnegative supporting
slope `g` at the first batch level (when `k < N`) such that
`∑_{i ∈ [k, N)} G(u*_i) ≤ ∑_{i ∈ [k, N)} G(u_i) + g * s`,
with strict inequality whenever `u` disagrees with `u* = loadShiftFrom w 0 k` on `[k, N)`. -/
theorem loadShiftFrom_cost_le_carry {N : ℕ} {G : ℝ → ℝ} (hG : IsConvexOrderCost G)
    {w : Fin N → ℝ} (hw : ∀ i : Fin N, 0 < w i) (k : ℕ) (hkN : k ≤ N) :
    ∀ (u : Fin N → ℝ) (s : ℝ), 0 ≤ s → (∀ i : Fin N, k ≤ i.val → 0 ≤ u i) →
      (∀ m : ℕ, k ≤ m → m ≤ N → rangeSum w k m ≤ rangeSum u k m + s) →
      ∃ g : ℝ, 0 ≤ g ∧
        (∀ hk : k < N, ∀ x : ℝ, 0 ≤ x →
          G (blockAvg w 0 k (bestEnd w 0 k hk)) +
            g * (x - blockAvg w 0 k (bestEnd w 0 k hk)) ≤ G x) ∧
        rangeSum (fun i ↦ G (loadShiftFrom w 0 k i)) k N ≤
          rangeSum (fun i ↦ G (u i)) k N + g * s ∧
        ((∃ i : Fin N, k ≤ i.val ∧ u i ≠ loadShiftFrom w 0 k i) →
          rangeSum (fun i ↦ G (loadShiftFrom w 0 k i)) k N <
            rangeSum (fun i ↦ G (u i)) k N + g * s) := by
  intro u s hs hu hpref
  by_cases hk : k < N
  · set j := bestEnd w 0 k hk
    have hkj : k < j := lt_bestEnd w 0 hk
    have hjN : j ≤ N := bestEnd_le w 0 hk
    set c := blockAvg w 0 k j
    have hc_pos : 0 < c := by
      have h := lt_loadShiftFrom_of_forall_lt w k (c := 0) (fun i _ ↦ hw i)
        (i := ⟨k, hk⟩) le_rfl
      rwa [loadShiftFrom_eq_on_first_batch w hk le_rfl hkj] at h
    obtain ⟨g₁, hg₁_nonneg, hg₁_le, hg₁_lt⟩ := convex_strict_subgradient_exists hG hc_pos
    set s' : ℝ := rangeSum u k j + s - rangeSum w k j
    have hs'_nonneg : 0 ≤ s' := by
      have h := hpref j hkj.le hjN
      linarith
    have hsum_u_star_batch : rangeSum (fun i ↦ G (loadShiftFrom w 0 k i)) k j =
        rangeSum (fun _ : Fin N ↦ G c) k j := by
      rw [rangeSum_def, rangeSum_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
      rw [loadShiftFrom_eq_on_first_batch w hk hi1 hi2]
    have hsum_w_batch : rangeSum w k j = rangeSum (fun _ : Fin N ↦ c) k j := by
      rw [rangeSum_const c hjN]
      simp only [c, blockAvg_def, sub_zero]
      have hpos : ((j - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hkj).ne'
      field_simp [hpos]
    have hbatch_le : rangeSum (fun i ↦ G (loadShiftFrom w 0 k i)) k j + g₁ * s' ≤
        rangeSum (fun i ↦ G (u i)) k j + g₁ * s := by
      have hdiff : g₁ * s' - g₁ * s = g₁ * (rangeSum u k j - rangeSum w k j) := by
        simp only [s']; ring
      have hcore : rangeSum (fun i ↦ G (loadShiftFrom w 0 k i)) k j +
          g₁ * (rangeSum u k j - rangeSum w k j) ≤ rangeSum (fun i ↦ G (u i)) k j := by
        rw [hsum_u_star_batch, hsum_w_batch, rangeSum_def, rangeSum_def, rangeSum_def,
          rangeSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact hg₁_le (u i) (hu i (Finset.mem_filter.mp hi).2.1)
      linarith
    have hbatch_lt : (∃ i : Fin N, k ≤ i.val ∧ i.val < j ∧ u i ≠ loadShiftFrom w 0 k i) →
        rangeSum (fun i ↦ G (loadShiftFrom w 0 k i)) k j + g₁ * s' <
          rangeSum (fun i ↦ G (u i)) k j + g₁ * s := by
      rintro ⟨i₀, hi₀1, hi₀2, hne⟩
      have hdiff : g₁ * s' - g₁ * s = g₁ * (rangeSum u k j - rangeSum w k j) := by
        simp only [s']; ring
      have hcore : rangeSum (fun i ↦ G (loadShiftFrom w 0 k i)) k j +
          g₁ * (rangeSum u k j - rangeSum w k j) < rangeSum (fun i ↦ G (u i)) k j := by
        rw [hsum_u_star_batch, hsum_w_batch, rangeSum_def, rangeSum_def, rangeSum_def,
          rangeSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_lt_sum (fun i hi ↦ hg₁_le (u i) (hu i (Finset.mem_filter.mp hi).2.1)) ?_
        refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀1, hi₀2⟩, ?_⟩
        rw [loadShiftFrom_eq_on_first_batch w hk hi₀1 hi₀2] at hne
        exact hg₁_lt (u i₀) (hu i₀ hi₀1) hne
      linarith
    by_cases hjlt : j < N
    · have htail_pref : ∀ m : ℕ, j ≤ m → m ≤ N → rangeSum w j m ≤ rangeSum u j m + s' := by
        intro m hjm hmN
        have h1 := hpref m (le_trans hkj.le hjm) hmN
        rw [← rangeSum_add_rangeSum w hkj.le hjm, ← rangeSum_add_rangeSum u hkj.le hjm] at h1
        simp only [s']
        linarith
      obtain ⟨g₂, _, hg₂_supp, htail_le, htail_lt⟩ :=
        loadShiftFrom_cost_le_carry hG hw j hjN u s' hs'_nonneg
          (fun i hi ↦ hu i (le_trans hkj.le hi)) htail_pref
      have hg₂_le_g₁ : g₂ ≤ g₁ := by
        set j₂ := bestEnd w 0 j hjlt
        have hjj₂ : j < j₂ := lt_bestEnd w 0 hjlt
        have hj₂N : j₂ ≤ N := bestEnd_le w 0 hjlt
        set c₂ := blockAvg w 0 j j₂
        have hc₂_pos : 0 < c₂ := by
          have h := lt_loadShiftFrom_of_forall_lt w j (c := 0) (fun i _ ↦ hw i)
            (i := ⟨j, hjlt⟩) le_rfl
          rwa [loadShiftFrom_eq_on_first_batch w hjlt le_rfl hjj₂] at h
        have hc₂_lt_c : c₂ < c :=
          blockAvg_tail_lt_of_lt w hkj hjj₂ (blockAvg_lt_bestEnd_of_gt w 0 hk hjj₂ hj₂N)
        exact slope_le_of_lt hc_pos.le hc₂_pos.le hc₂_lt_c hg₁_le (hg₂_supp hjlt)
      have hsplit_u_star : rangeSum (fun i ↦ G (loadShiftFrom w 0 k i)) k N =
          rangeSum (fun i ↦ G (loadShiftFrom w 0 k i)) k j +
            rangeSum (fun i ↦ G (loadShiftFrom w 0 j i)) j N := by
        rw [← rangeSum_add_rangeSum (fun i ↦ G (loadShiftFrom w 0 k i)) hkj.le hjN]
        congr 1
        rw [rangeSum_def, rangeSum_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [loadShiftFrom_eq_tail w hk (Finset.mem_filter.mp hi).2.1]
      have hsplit_u : rangeSum (fun i ↦ G (u i)) k N =
          rangeSum (fun i ↦ G (u i)) k j + rangeSum (fun i ↦ G (u i)) j N :=
        (rangeSum_add_rangeSum (fun i ↦ G (u i)) hkj.le hjN).symm
      have hs'_mul : g₂ * s' ≤ g₁ * s' := mul_le_mul_of_nonneg_right hg₂_le_g₁ hs'_nonneg
      refine ⟨g₁, hg₁_nonneg, fun _ ↦ hg₁_le, by linarith, ?_⟩
      rintro ⟨i₀, hi₀, hne⟩
      by_cases hi₀j : i₀.val < j
      · have hlt1 := hbatch_lt ⟨i₀, hi₀, hi₀j, hne⟩
        linarith
      · have hji₀ : j ≤ i₀.val := not_lt.mp hi₀j
        rw [loadShiftFrom_eq_tail w hk hji₀] at hne
        have hlt2 := htail_lt ⟨i₀, hji₀, hne⟩
        linarith
    · have hj_eq : j = N := by omega
      have hs'_mul : 0 ≤ g₁ * s' := mul_nonneg hg₁_nonneg hs'_nonneg
      rw [hj_eq] at hbatch_le hbatch_lt
      refine ⟨g₁, hg₁_nonneg, fun _ ↦ hg₁_le, by linarith, ?_⟩
      rintro ⟨i₀, hi₀, hne⟩
      have hlt1 := hbatch_lt ⟨i₀, hi₀, i₀.isLt, hne⟩
      linarith
  · have hkeq : k = N := by omega
    refine ⟨0, le_rfl, fun hlt ↦ absurd hlt hk, ?_, ?_⟩
    · rw [hkeq, rangeSum_self, rangeSum_self, zero_mul, add_zero]
    · rintro ⟨i₀, hi₀, _⟩
      exact absurd i₀.isLt (by omega)
termination_by N - k
decreasing_by
  have := lt_bestEnd w 0 hk
  omega

/-- For any convex ordering cost `G` and strictly positive deterministic demand `μ : Fin N → ℝ`,
the greedy trajectory `u* = loadShift μ 0 0` is feasible, achieves strictly lower total cost than
every other feasible order profile (hence is the unique global minimizer), and is non-increasing
(`u*_{k+1} ≤ u*_k`). -/
theorem loadShift_optimal {N : ℕ} {G : ℝ → ℝ} (hG : IsConvexOrderCost G)
    {μ : Fin N → ℝ} (hμ : ∀ k : Fin N, 0 < μ k) :
    IsFeasibleOrder μ (loadShift μ 0 0) ∧
      (∀ u : Fin N → ℝ, IsFeasibleOrder μ u →
        totalOrderCost G (loadShift μ 0 0) ≤ totalOrderCost G u) ∧
      (∀ u : Fin N → ℝ, IsFeasibleOrder μ u → u ≠ loadShift μ 0 0 →
        totalOrderCost G (loadShift μ 0 0) < totalOrderCost G u) ∧
      Antitone (loadShift μ 0 0) := by
  have hfeas := loadShift_feasible (fun k ↦ (hμ k).le)
  have hanti := loadShift_antitone μ
  have hopt : ∀ u : Fin N → ℝ, IsFeasibleOrder μ u →
      totalOrderCost G (loadShift μ 0 0) ≤ totalOrderCost G u ∧
        (u ≠ loadShift μ 0 0 → totalOrderCost G (loadShift μ 0 0) < totalOrderCost G u) := by
    intro u hu
    rw [isFeasibleOrder_iff] at hu
    have hpref : ∀ m : ℕ, 0 ≤ m → m ≤ N → rangeSum μ 0 m ≤ rangeSum u 0 m + 0 := by
      intro m _ hmN
      rw [add_zero]
      cases m with
      | zero => simp [rangeSum_self]
      | succ r =>
        have hr : r < N := hmN
        rw [rangeSum_zero_succ μ ⟨r, hr⟩, rangeSum_zero_succ u ⟨r, hr⟩]
        exact hu.2 ⟨r, hr⟩
    obtain ⟨g, _, _, hle, hlt⟩ :=
      loadShiftFrom_cost_le_carry hG hμ 0 (Nat.zero_le N) u 0 le_rfl (fun i _ ↦ hu.1 i) hpref
    simp only [mul_zero, add_zero] at hle hlt
    rw [totalOrderCost_def, totalOrderCost_def, ← rangeSum_zero_full, ← rangeSum_zero_full]
    have heq : loadShift μ 0 0 = loadShiftFrom μ 0 0 := by
      rw [loadShift_def, shiftDemand_zero_delta]
    rw [heq]
    refine ⟨hle, fun hne ↦ hlt ?_⟩
    by_contra h
    push Not at h
    exact hne (funext fun i ↦ h i (Nat.zero_le _))
  exact ⟨hfeas, fun u hu ↦ (hopt u hu).1, fun u hu hne ↦ (hopt u hu).2 hne, hanti⟩

/-- Any optimal feasible order profile `u` for strictly positive deterministic demands `μ` must
equal `loadShift μ 0 0`. -/
theorem eq_loadShift_of_optimal {N : ℕ} {G : ℝ → ℝ} (hG : IsConvexOrderCost G)
    {μ : Fin N → ℝ} (hμ : ∀ k : Fin N, 0 < μ k) {u : Fin N → ℝ}
    (hu_feas : IsFeasibleOrder μ u)
    (hu_opt : ∀ v : Fin N → ℝ, IsFeasibleOrder μ v → totalOrderCost G u ≤ totalOrderCost G v) :
    u = loadShift μ 0 0 := by
  have ⟨hfeas, _, hstrict, _⟩ := loadShift_optimal hG hμ
  by_contra hne
  have h1 := hstrict u hu_feas hne
  have h2 := hu_opt (loadShift μ 0 0) hfeas
  linarith

/-- Any optimal feasible order profile `u` for strictly positive deterministic demands `μ` is
non-increasing (`Antitone u`). -/
theorem antitone_of_optimal {N : ℕ} {G : ℝ → ℝ} (hG : IsConvexOrderCost G)
    {μ : Fin N → ℝ} (hμ : ∀ k : Fin N, 0 < μ k) {u : Fin N → ℝ}
    (hu_feas : IsFeasibleOrder μ u)
    (hu_opt : ∀ v : Fin N → ℝ, IsFeasibleOrder μ v → totalOrderCost G u ≤ totalOrderCost G v) :
    Antitone u := by
  rw [eq_loadShift_of_optimal hG hμ hu_feas hu_opt]
  exact loadShift_antitone μ

/-- Theorem 1: for any inventory system `D : DemandModel N Ω P`
with `Δ = 0` and convex ordering cost `G`, `u* = loadShift D.mean 0 0` is feasible, uniquely
minimizes `totalOrderCost G u` over all feasible order profiles `u`, and is non-increasing. -/
theorem deterministic_optimal {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {G : ℝ → ℝ} (hG : IsConvexOrderCost G) (D : DemandModel N Ω P) (hΔ : D.delta = 0) :
    IsFeasibleOrder D.mean (loadShift D.mean 0 0) ∧
      (∀ u : Fin N → ℝ, IsFeasibleOrder D.mean u →
        totalOrderCost G (loadShift D.mean 0 0) ≤ totalOrderCost G u) ∧
      (∀ u : Fin N → ℝ, IsFeasibleOrder D.mean u → u ≠ loadShift D.mean 0 0 →
        totalOrderCost G (loadShift D.mean 0 0) < totalOrderCost G u) ∧
      Antitone (loadShift D.mean 0 0) := by
  have hμ : ∀ k : Fin N, 0 < D.mean k := by
    intro k
    have hk := D.mean_sub_delta_pos k
    rwa [hΔ, sub_zero] at hk
  exact loadShift_optimal hG hμ

end Papers.arxiv_2510_03448
