module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Mathias Løkkegaard
   Laursen, "Infinite products with algebraic numbers", arXiv:2502.03154,
   https://arxiv.org/abs/2502.03154v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Auxiliary Results on Series Tails, Sequence Jumps, and Infinite Products

Auxiliary analytic estimates for *Infinite products with algebraic numbers* by Simon Kristensen
and Mathias Løkkegaard Laursen (`arXiv:2502.03154v1`), verified under standard Lean axioms. This
module proves upper bounds for tails of rapidly decaying series, minimal-jump extraction and
infinitely-many-jumps results for sequences with unbounded `limsup`, and norm estimates for
absolutely convergent complex infinite products.

## Main declarations

- `Papers.arxiv_2502_03154.tsum_one_div_lt_of_rpow_le`: tail bound
  `∑_{n=N}^∞ 1 / a_n < (2 + 1 / ε) / a_N ^ (ε / (1 + ε))` for nondecreasing sequences satisfying
  `n ^ (1 + ε) ≤ a_n`.
- `Papers.arxiv_2502_03154.exists_minimal_jump_on_Ico`,
  `Papers.arxiv_2502_03154.infinite_jump_one_add_inv_sq`: minimal jump extraction on finite
  intervals and infinitely many indices `N` with `a_{N+1} > (1 + 1 / N^2) max_{1 ≤ n ≤ N} a_n`
  when `limsup a_n = ∞`.
- `Papers.arxiv_2502_03154.norm_one_sub_tprod_one_add_le`: boundedness of partial norm products,
  convergence, and `‖1 - ∏_{n=1}^∞ (1 + a_n)‖ ≤ C ∑_{n=1}^∞ ‖a_n‖` for absolutely convergent
  complex products.

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 2):
  - Lemma 8 (`lem:series_upper_bound`): `tsum_one_div_lt_of_rpow_le`.
  - Lemma 9 (`lem:aN+1_lower_bound`): `infinite_jump_one_add_inv_sq`, `exists_minimal_jump_on_Ico`.
  - Lemma 14 (`lem:size_of_product`): `norm_one_sub_tprod_one_add_le`.

## Formalization notes

- In Lemma 9 (`lem:aN+1_lower_bound`, `main.tex:277`), the factor is `1 + 1 / N^2` rather than
  `1 + 1 / k^2` with fixed `k`; see `Papers.arxiv_2502_03154.not_infinite_jump_fixed_k` in
  `Counterexamples.lean` and `Papers/arxiv_2502_03154/README.md`.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### Series tail and sequence jump bounds -/

private lemma mono_from_step {a : ℕ → ℝ} (hmono : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1)) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : a m ≤ a n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact ih.trans (hmono k (hm.trans hmk))

/-- If `(a_n)_{n ≥ 1}` is nondecreasing and satisfies `(n : ℝ) ^ (1 + ε) ≤ a_n` for `ε > 0`, then
for every `N ≥ 1` the tail `∑' k, 1 / a_{N + k}` is summable and strictly bounded above by
`(2 + 1 / ε) / a_N ^ (ε / (1 + ε))`. -/
theorem tsum_one_div_lt_of_rpow_le {ε : ℝ} (hε : 0 < ε) {a : ℕ → ℝ}
    (hmono : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1))
    (hgrow : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (1 + ε) ≤ a n)
    {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun k : ℕ ↦ 1 / a (N + k)) ∧
      (∑' k : ℕ, 1 / a (N + k)) < (2 + 1 / ε) / a N ^ (ε / (1 + ε)) := by
  have h1ε : 0 < 1 + ε := by linarith
  have ha_ge_one (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (one_le_rpow hnR h1ε.le).trans (hgrow n hn)
  have hsum : Summable (fun k : ℕ ↦ 1 / a (N + k)) := by
    have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (1 + ε)) :=
      summable_one_div_nat_rpow.mpr (by linarith)
    have hpN : Summable (fun k : ℕ ↦ 1 / ((N + k : ℕ) : ℝ) ^ (1 + ε)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff N).mpr hp
    refine hpN.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    · have : 1 ≤ a (N + k) := ha_ge_one (N + k) (by omega)
      positivity
    · exact one_div_le_one_div_of_le (by positivity) (hgrow (N + k) (by omega))
  refine ⟨hsum, ?_⟩
  have haN1 : 1 ≤ a N := ha_ge_one N hN
  have haN0 : 0 < a N := zero_lt_one.trans_le haN1
  set M : ℝ := a N ^ (1 / (1 + ε))
  have hM_pow : M ^ (1 + ε) = a N := by
    rw [← rpow_mul haN0.le, one_div_mul_cancel h1ε.ne', rpow_one]
  have hNM : (N : ℝ) ≤ M := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc (N : ℝ) = ((N : ℝ) ^ (1 + ε)) ^ (1 / (1 + ε)) := by
          rw [← rpow_mul hN0, mul_one_div_cancel h1ε.ne', rpow_one]
      _ ≤ a N ^ (1 / (1 + ε)) := rpow_le_rpow (by positivity) (hgrow N hN) (by positivity)
  set K : ℕ := ⌊M⌋₊
  have hNK : N ≤ K := Nat.le_floor hNM
  have hM0 : 0 ≤ M := (Nat.cast_nonneg N).trans hNM
  have hKM : (K : ℝ) ≤ M := Nat.floor_le hM0
  have hMK1 : M < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one M
  set A : ℝ := a N ^ (ε / (1 + ε))
  have hA0 : 0 < A := rpow_pos_of_pos haN0 _
  have hMA : M ^ ε = A := by
    rw [← rpow_mul haN0.le, show 1 / (1 + ε) * ε = ε / (1 + ε) by ring]
  have hsplit := hsum.sum_add_tsum_nat_add (K - N + 2)
  have hfin_split : (∑ k ∈ Finset.range (K - N + 2), 1 / a (N + k)) =
      (∑ k ∈ Finset.range (K - N + 1), 1 / a (N + k)) + 1 / a (K + 1) := by
    rw [show K - N + 2 = (K - N + 1) + 1 by omega, Finset.sum_range_succ,
      show N + (K - N + 1) = K + 1 by omega]
  have hpart1 : (∑ k ∈ Finset.range (K - N + 1), 1 / a (N + k)) ≤ 1 / A := by
    have hterm (k : ℕ) : 1 / a (N + k) ≤ 1 / a N :=
      one_div_le_one_div_of_le haN0 (mono_from_step hmono hN (Nat.le_add_right N k))
    have hcard : ((K - N + 1 : ℕ) : ℝ) ≤ M := by
      have : K - N + 1 ≤ K := by omega
      exact (Nat.cast_le.mpr this).trans hKM
    have hM_div : M * (1 / a N) = 1 / A := by
      have hM_pos : 0 < M := rpow_pos_of_pos haN0 _
      have h1 : M * A = a N := by
        rw [← hMA]
        nth_rw 1 [← rpow_one M]
        rw [← rpow_add hM_pos, hM_pow]
      field_simp [haN0.ne', hA0.ne']
      linarith
    calc (∑ k ∈ Finset.range (K - N + 1), 1 / a (N + k))
        ≤ ∑ _k ∈ Finset.range (K - N + 1), (1 / a N) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ((K - N + 1 : ℕ) : ℝ) * (1 / a N) := by simp
      _ ≤ M * (1 / a N) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / A := hM_div
  have hpart2 : 1 / a (K + 1) < 1 / A := by
    have haK1 : a N < a (K + 1) := by
      rw [← hM_pow]
      exact (rpow_lt_rpow hM0 hMK1 h1ε).trans_le (hgrow (K + 1) (by omega))
    have hA_le : A ≤ a N := by
      calc a N ^ (ε / (1 + ε)) ≤ a N ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le haN1 ((div_le_one h1ε).mpr (by linarith))
        _ = a N := rpow_one (a N)
    exact (one_div_lt_one_div (haN0.trans haK1) haN0).mpr haK1 |>.trans_le
      (one_div_le_one_div_of_le hA0 hA_le)
  have hpart3 : (∑' j : ℕ, 1 / a (N + (j + (K - N + 2)))) ≤ (1 / ε) / A := by
    have hidx (j : ℕ) : N + (j + (K - N + 2)) = j + (K + 1) + 1 := by omega
    simp_rw [hidx]
    let f : ℝ → ℝ := fun x ↦ x ^ (-(1 + ε))
    have hanti : AntitoneOn f (Ici ((K + 1 : ℕ) : ℝ)) := by
      intro x hx y _hy hxy
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
      exact rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
    have hint : IntegrableOn f (Ioi ((K + 1 : ℕ) : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)
    have hnn : ∀ t ∈ Ioi ((K + 1 : ℕ) : ℝ), 0 ≤ f t := fun t ht ↦
      rpow_nonneg (le_of_lt (lt_trans (by positivity) ht)) _
    have hf_sum : Summable (fun j : ℕ ↦ f ((j + (K + 1) + 1 : ℕ) : ℝ)) := by
      have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 + ε))) :=
        summable_nat_rpow.mpr (by linarith)
      simpa [f, Nat.add_assoc] using (summable_nat_add_iff (K + 2)).mpr hp
    have hle_f : (∑' j : ℕ, 1 / a (j + (K + 1) + 1)) ≤
        ∑' j : ℕ, f ((j + (K + 1) + 1 : ℕ) : ℝ) := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_) ?_ hf_sum
      · rw [one_div]
        calc (a (j + (K + 1) + 1))⁻¹
            ≤ (((j + (K + 1) + 1 : ℕ) : ℝ) ^ (1 + ε))⁻¹ :=
              inv_anti₀ (by positivity) (hgrow (j + (K + 1) + 1) (by omega))
          _ = f ((j + (K + 1) + 1 : ℕ) : ℝ) := by
              rw [← rpow_neg (Nat.cast_nonneg _)]
      · simpa [hidx] using (summable_nat_add_iff (K - N + 2)).mpr hsum
    have hint_val : ∫ x in Ioi ((K + 1 : ℕ) : ℝ), f x =
        (((K + 1 : ℕ) : ℝ) ^ (-ε)) / ε := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by positivity),
        show -(1 + ε) + 1 = -ε by ring, neg_div_neg_eq]
    have hK1_pow : (((K + 1 : ℕ) : ℝ) ^ (-ε)) / ε ≤ (1 / ε) / A := by
      have hpow_le : A ≤ ((K + 1 : ℕ) : ℝ) ^ ε := by
        rw [← hMA]
        exact rpow_le_rpow hM0 hMK1.le hε.le
      rw [rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv, one_div, div_eq_mul_inv, mul_comm ε⁻¹]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hA0 hpow_le) (by positivity)
    exact hle_f.trans ((hanti.tsum_comp_add_le_integral (K + 1) hint hnn).trans
      (hint_val.trans_le hK1_pow))
  rw [← hsplit, hfin_split]
  calc (∑ k ∈ Finset.range (K - N + 1), 1 / a (N + k)) + 1 / a (K + 1) +
          (∑' j : ℕ, 1 / a (N + (j + (K - N + 2))))
      < 1 / A + 1 / A + (1 / ε) / A := by linarith
    _ = (2 + 1 / ε) / A := by ring

private lemma prod_Icc_le_prod_Icc_of_one_le {f : ℕ → ℝ} {a b c : ℕ} (hbc : b ≤ c)
    (hf : ∀ i ∈ Finset.Icc a c, 1 ≤ f i) :
    ∏ i ∈ Finset.Icc a b, f i ≤ ∏ i ∈ Finset.Icc a c, f i := by
  have hsub : Finset.Icc a b ⊆ Finset.Icc a c := Finset.Icc_subset_Icc_right hbc
  rw [← Finset.sdiff_union_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint]
  exact le_mul_of_one_le_left
    (Finset.prod_nonneg fun i hi ↦ zero_le_one.trans (hf i (hsub hi)))
    (Finset.one_le_prod₀ fun i hi ↦ hf i (Finset.sdiff_subset hi))

private lemma le_prod_of_no_jump {c a : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {k₂ M : ℕ}
    (ha : 0 ≤ a k₂)
    (hno : ∀ m, k₂ ≤ m → m < M → ¬ ∀ j ∈ Finset.Icc k₂ m, (1 + c (m + 1)) * a j < a (m + 1))
    {n : ℕ} (hn : n ∈ Finset.Icc k₂ M) :
    a n ≤ (∏ j ∈ Finset.Icc (k₂ + 1) n, (1 + c j)) * a k₂ := by
  rw [Finset.mem_Icc] at hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn.1 with rfl | hlt
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hnot := hno m (by omega) (by omega)
      push Not at hnot
      obtain ⟨j, hj, hle⟩ := hnot
      rw [Finset.mem_Icc] at hj
      have ih_j := ih j (by omega) ⟨hj.1, by omega⟩
      have hsub : ∏ i ∈ Finset.Icc (k₂ + 1) j, (1 + c i) ≤
          ∏ i ∈ Finset.Icc (k₂ + 1) m, (1 + c i) :=
        prod_Icc_le_prod_Icc_of_one_le hj.2 (fun i _ ↦ by linarith [hc i])
      have hc1 : 0 ≤ 1 + c (m + 1) := by linarith [hc (m + 1)]
      calc a (m + 1)
          ≤ (1 + c (m + 1)) * a j := hle
        _ ≤ (1 + c (m + 1)) * ((∏ i ∈ Finset.Icc (k₂ + 1) j, (1 + c i)) * a k₂) :=
            mul_le_mul_of_nonneg_left ih_j hc1
        _ ≤ (1 + c (m + 1)) * ((∏ i ∈ Finset.Icc (k₂ + 1) m, (1 + c i)) * a k₂) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub ha) hc1
        _ = ((∏ i ∈ Finset.Icc (k₂ + 1) m, (1 + c i)) * (1 + c (m + 1))) * a k₂ := by ring
        _ = (∏ i ∈ Finset.Icc (k₂ + 1) (m + 1), (1 + c i)) * a k₂ := by
            rw [← Finset.prod_Icc_succ_top (by omega : k₂ + 1 ≤ m + 1)]

/-- Minimal jump extraction on a finite interval `[k₂, k₁)`: if `c n ≥ 0`, `a k₂ > 0`, and
`a k₁ > (∏_{j = k₂ + 1}^{k₁} (1 + c j)) * a k₂`, then there exists a minimal `N ∈ [k₂, k₁)` where
`a (N + 1) > (1 + c (N + 1)) * a j` for all `j ∈ [k₂, N]`, while all `n ∈ [k₂, N]` satisfy the
prefix product upper bound `a n ≤ (∏_{j = k₂ + 1}^n (1 + c j)) * a k₂`. -/
theorem exists_minimal_jump_on_Ico {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {a : ℕ → ℝ} {k₂ k₁ : ℕ}
    (hk : k₂ < k₁) (ha : 0 < a k₂)
    (hjump : (∏ j ∈ Finset.Icc (k₂ + 1) k₁, (1 + c j)) * a k₂ < a k₁) :
    ∃ N ∈ Finset.Ico k₂ k₁,
      (∀ j ∈ Finset.Icc k₂ N, (1 + c (N + 1)) * a j < a (N + 1)) ∧
      (∀ n ∈ Finset.Icc k₂ N, a n ≤ (∏ j ∈ Finset.Icc (k₂ + 1) n, (1 + c j)) * a k₂) := by
  classical
  let P : ℕ → Prop := fun m ↦ k₂ ≤ m ∧ m < k₁ ∧
    ∀ j ∈ Finset.Icc k₂ m, (1 + c (m + 1)) * a j < a (m + 1)
  have hex : ∃ m, P m := by
    by_contra! hno
    have hle := le_prod_of_no_jump hc ha.le (fun m hm1 hm2 hP ↦ hno m ⟨hm1, hm2, hP⟩)
      (Finset.mem_Icc.mpr ⟨hk.le, le_rfl⟩)
    exact hjump.not_ge hle
  let N := Nat.find hex
  obtain ⟨hNk₂, hNk₁, hNjump⟩ := Nat.find_spec hex
  refine ⟨N, Finset.mem_Ico.mpr ⟨hNk₂, hNk₁⟩, hNjump, fun n hn ↦ ?_⟩
  refine le_prod_of_no_jump hc ha.le (fun m hm1 hm2 hP ↦ ?_) hn
  exact Nat.find_min hex hm2 ⟨hm1, hm2.trans hNk₁, hP⟩

private lemma exists_gt_of_limsup_eq_top {a : ℕ → ℝ}
    (hlim : Filter.limsup (fun n : ℕ ↦ (a n : EReal)) Filter.atTop = ⊤) (B : ℝ) (m₀ : ℕ) :
    ∃ n ≥ m₀, B < a n := by
  by_contra! hle
  have hev : ∀ᶠ n in atTop, (a n : EReal) ≤ (B : EReal) :=
    eventually_atTop.mpr ⟨m₀, fun n hn ↦ EReal.coe_le_coe_iff.mpr (hle n hn)⟩
  have htop := Filter.limsup_le_of_le (h := hev)
  rw [hlim, top_le_iff] at htop
  exact EReal.coe_ne_top B htop

/-- If a real sequence `(a_n)` satisfies `limsup_{n → ∞} a_n = ∞`, then for infinitely many
`N ≥ 1` one has `(1 + 1 / N^2) * max_{1 ≤ n ≤ N} a_n < a_{N + 1}`. -/
theorem infinite_jump_one_add_inv_sq {a : ℕ → ℝ}
    (hlim : Filter.limsup (fun n : ℕ ↦ (a n : EReal)) Filter.atTop = ⊤) :
    {N : ℕ | ∃ hN : 1 ≤ N,
      (1 + 1 / (N : ℝ) ^ 2) *
        (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ a < a (N + 1)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro M₀
  obtain ⟨k₀, hk₀_ge, hk₀_gt⟩ := exists_gt_of_limsup_eq_top hlim 1 (max 1 (M₀ + 1))
  have hk₀_1 : 1 ≤ k₀ := (le_max_left 1 (M₀ + 1)).trans hk₀_ge
  let hne₀ : (Finset.Icc 1 k₀).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk₀_1⟩⟩
  set S₀ : ℝ := max 1 ((Finset.Icc 1 k₀).sup' hne₀ a)
  have hS₀_pos : 0 < S₀ := zero_lt_one.trans_le (le_max_left _ _)
  let b : ℕ → ℝ := fun n ↦ max S₀ (a n)
  let c : ℕ → ℝ := fun j ↦ 1 / ((j - 1 : ℕ) : ℝ) ^ 2
  have hc_nn (n : ℕ) : 0 ≤ c n := by positivity
  have hsum_sq : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) :=
    summable_one_div_nat_pow.mpr one_lt_two
  set C : ℝ := exp (∑' m : ℕ, 1 / (m : ℝ) ^ 2)
  obtain ⟨k₁, hk₁_ge, hk₁_gt⟩ := exists_gt_of_limsup_eq_top hlim (max S₀ (C * S₀)) (k₀ + 1)
  have hk₀₁ : k₀ < k₁ := by omega
  have hb_k₀ : b k₀ = S₀ :=
    max_eq_left ((Finset.le_sup' a (Finset.mem_Icc.mpr ⟨hk₀_1, le_rfl⟩)).trans (le_max_right _ _))
  have hb_k₁ : b k₁ = a k₁ := max_eq_right ((le_max_left S₀ (C * S₀)).trans hk₁_gt.le)
  have hsum_shift : ∑ j ∈ Finset.Icc (k₀ + 1) k₁, c j =
      ∑ m ∈ Finset.Icc k₀ (k₁ - 1), 1 / (m : ℝ) ^ 2 := by
    refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro m hm; rw [Finset.mem_Icc] at hm; omega
  have hprod_le : ∏ j ∈ Finset.Icc (k₀ + 1) k₁, (1 + c j) ≤ C := by
    calc ∏ j ∈ Finset.Icc (k₀ + 1) k₁, (1 + c j)
        ≤ exp (∑ j ∈ Finset.Icc (k₀ + 1) k₁, c j) := prod_one_add_le_exp_sum _ hc_nn
      _ = exp (∑ m ∈ Finset.Icc k₀ (k₁ - 1), 1 / (m : ℝ) ^ 2) := by rw [hsum_shift]
      _ ≤ exp (∑' m : ℕ, 1 / (m : ℝ) ^ 2) :=
          exp_le_exp.mpr (hsum_sq.sum_le_tsum _ fun _ _ ↦ by positivity)
  have hjump_b : (∏ j ∈ Finset.Icc (k₀ + 1) k₁, (1 + c j)) * b k₀ < b k₁ := by
    rw [hb_k₀, hb_k₁]
    exact (mul_le_mul_of_nonneg_right hprod_le hS₀_pos.le).trans_lt
      ((le_max_right S₀ (C * S₀)).trans_lt hk₁_gt)
  obtain ⟨N, hN_mem, hN_jump, -⟩ :=
    exists_minimal_jump_on_Ico hc_nn hk₀₁ (hb_k₀ ▸ hS₀_pos) hjump_b
  rw [Finset.mem_Ico] at hN_mem
  have hN1 : 1 ≤ N := hk₀_1.trans hN_mem.1
  have hN_gt_M₀ : M₀ < N := lt_of_lt_of_le (by omega : M₀ < k₀) hN_mem.1
  have hcN : c (N + 1) = 1 / (N : ℝ) ^ 2 := by simp [c]
  have hbN1 : b (N + 1) = a (N + 1) := by
    have hk₀N := hN_jump k₀ (Finset.mem_Icc.mpr ⟨le_rfl, hN_mem.1⟩)
    rw [hb_k₀] at hk₀N
    have hgt : S₀ < b (N + 1) := by
      calc S₀ ≤ (1 + c (N + 1)) * S₀ :=
            le_mul_of_one_le_left hS₀_pos.le (by linarith [hc_nn (N + 1)])
        _ < b (N + 1) := hk₀N
    exact max_eq_right_of_lt (by simpa [b] using hgt)
  refine ⟨N, ⟨hN1, ?_⟩, hN_gt_M₀⟩
  let hneN : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩⟩
  obtain ⟨n, hn, hsup_eq⟩ := Finset.exists_mem_eq_sup' hneN a
  rw [hsup_eq]
  rw [Finset.mem_Icc] at hn
  by_cases hnk₀ : n ≤ k₀
  · have han : a n ≤ b k₀ := by
      rw [hb_k₀]
      exact (Finset.le_sup' a (Finset.mem_Icc.mpr ⟨hn.1, hnk₀⟩)).trans (le_max_right _ _)
    calc (1 + 1 / (N : ℝ) ^ 2) * a n
        ≤ (1 + c (N + 1)) * b k₀ := by
          rw [hcN]; exact mul_le_mul_of_nonneg_left han (by positivity)
      _ < b (N + 1) := hN_jump k₀ (Finset.mem_Icc.mpr ⟨le_rfl, hN_mem.1⟩)
      _ = a (N + 1) := hbN1
  · calc (1 + 1 / (N : ℝ) ^ 2) * a n
        ≤ (1 + c (N + 1)) * b n := by
          rw [hcN]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ < b (N + 1) := hN_jump n (Finset.mem_Icc.mpr ⟨by omega, hn.2⟩)
      _ = a (N + 1) := hbN1

/-! ### Norm bound for absolutely convergent infinite products -/

private lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∏ n ∈ Finset.Icc 1 m, f n = ∏ k ∈ Finset.range m, f (k + 1) := by
  refine Finset.prod_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; omega
  · intro k _; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; congr 1; omega

/-- If `∑' k, ‖a (k + 1)‖` is summable for `a : ℕ → ℂ`, then the partial norm products
`∏_{n = 1}^{K - 1} ‖1 + a_n‖` (`K ≥ 1`) are bounded above, the infinite product
`∏' k, (1 + a (k + 1))` converges, and
`‖1 - ∏' k, (1 + a (k + 1))‖ ≤ (sup_{K ≥ 1} ∏_{n = 1}^{K - 1} ‖1 + a_n‖) * ∑' k, ‖a (k + 1)‖`. -/
theorem norm_one_sub_tprod_one_add_le {a : ℕ → ℂ}
    (ha : Summable (fun k : ℕ ↦ ‖a (k + 1)‖)) :
    BddAbove ((fun K : ℕ ↦ ∏ n ∈ Finset.Icc 1 (K - 1), ‖1 + a n‖) '' Ici 1) ∧
      Multipliable (fun k : ℕ ↦ 1 + a (k + 1)) ∧
      ‖1 - ∏' k : ℕ, (1 + a (k + 1))‖ ≤
        sSup ((fun K : ℕ ↦ ∏ n ∈ Finset.Icc 1 (K - 1), ‖1 + a n‖) '' Ici 1) *
          ∑' k : ℕ, ‖a (k + 1)‖ := by
  set S : Set ℝ := (fun K : ℕ ↦ ∏ n ∈ Finset.Icc 1 (K - 1), ‖1 + a n‖) '' Ici 1
  have hbdd : BddAbove S := by
    refine ⟨Real.exp (∑' k : ℕ, ‖a (k + 1)‖), ?_⟩
    rintro _ ⟨K, _, rfl⟩
    dsimp only
    rw [prod_Icc_one_eq_prod_range (fun n ↦ ‖1 + a n‖)]
    calc ∏ k ∈ Finset.range (K - 1), ‖1 + a (k + 1)‖
        ≤ ∏ k ∈ Finset.range (K - 1), (1 + ‖a (k + 1)‖) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ by
            simpa using norm_add_le (1 : ℂ) (a (k + 1))
      _ ≤ Real.exp (∑ k ∈ Finset.range (K - 1), ‖a (k + 1)‖) :=
          Real.prod_one_add_le_exp_sum _ fun _ ↦ norm_nonneg _
      _ ≤ Real.exp (∑' k : ℕ, ‖a (k + 1)‖) :=
          Real.exp_le_exp.mpr (ha.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
  have hmult : Multipliable (fun k : ℕ ↦ 1 + a (k + 1)) :=
    Complex.multipliable_one_add_of_summable ha.of_norm
  refine ⟨hbdd, hmult, ?_⟩
  set C : ℝ := sSup S
  have hfin (M : ℕ) :
      ‖1 - ∏ k ∈ Finset.range M, (1 + a (k + 1))‖ ≤
        C * ∑ k ∈ Finset.range M, ‖a (k + 1)‖ := by
    induction M with
    | zero => simp
    | succ m ih =>
      set P : ℂ := ∏ k ∈ Finset.range m, (1 + a (k + 1))
      have hP_norm : ‖P‖ ≤ C := by
        have hmem : ∏ n ∈ Finset.Icc 1 ((m + 1) - 1), ‖1 + a n‖ ∈ S :=
          ⟨m + 1, Set.mem_Ici.mpr (by omega), rfl⟩
        have hle := le_csSup hbdd hmem
        rwa [Nat.add_sub_cancel, prod_Icc_one_eq_prod_range (fun n ↦ ‖1 + a n‖),
          ← norm_prod] at hle
      rw [Finset.prod_range_succ, Finset.sum_range_succ,
        show (1 : ℂ) - P * (1 + a (m + 1)) = (1 - P) - a (m + 1) * P by ring]
      calc ‖(1 - P) - a (m + 1) * P‖
          ≤ ‖1 - P‖ + ‖a (m + 1) * P‖ := norm_sub_le _ _
        _ = ‖1 - P‖ + ‖a (m + 1)‖ * ‖P‖ := by rw [norm_mul]
        _ ≤ C * (∑ k ∈ Finset.range m, ‖a (k + 1)‖) + ‖a (m + 1)‖ * C :=
            add_le_add ih (mul_le_mul_of_nonneg_left hP_norm (norm_nonneg _))
        _ = C * (∑ k ∈ Finset.range m, ‖a (k + 1)‖ + ‖a (m + 1)‖) := by ring
  have htend_lhs : Tendsto (fun M : ℕ ↦ ‖1 - ∏ k ∈ Finset.range M, (1 + a (k + 1))‖) atTop
      (𝓝 ‖1 - ∏' k : ℕ, (1 + a (k + 1))‖) :=
    (continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp
      hmult.hasProd.tendsto_prod_nat
  have htend_rhs : Tendsto (fun M : ℕ ↦ C * ∑ k ∈ Finset.range M, ‖a (k + 1)‖) atTop
      (𝓝 (C * ∑' k : ℕ, ‖a (k + 1)‖)) :=
    ha.hasSum.tendsto_sum_nat.const_mul C
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hfin)

end Papers.arxiv_2502_03154
