module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Lidón, Darío Martínez, Patrick
   Morris, Miquel Ortega, "Monochromatic products in random integer sets",
   arXiv:2512.04916 (v2), https://arxiv.org/abs/2512.04916v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04916.SmallColorRefinement

import PaperLib.Probability.Combinatorics.SetBernoulli.Janson
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sharpness of the Logarithmic Factor in Logarithmic-Block Colorings

This module proves the Janson-inequality counterexample showing that the `(log n)^{-1/3}` factor in
`SmallColorRefinement.lean` (`remark_rmrk_three`, `remark_rmrk_four`) is sharp for Remark 4.2's
`I_1`-`I_2` same-color logarithmic-block construction in *Monochromatic products in random integer
sets* (`arXiv:2512.04916v2`), proved under standard Lean axioms.

Specifically, for any `M ≥ 2` and the probability sequence
`blockCounterexampleProb M n = min(1, n^{-1/(M+1)} (log n)^{-1/6}) = o(n^{-1/(M+1)})`:
1. The family of 3-element subsets `{a, b, a * b}` with `a < b` in
   `I_1 = (n^{1/(M+1)}, n^{2/(M+1)}]` and `a * b` in `I_2 = (n^{2/(M+1)}, n^{3/(M+1)}]` has
   cardinality `≥ c_M n^{3/(M+1)} log n`, so its Janson mean diverges as `Ω((log n)^{1/2}) → +∞`.
2. Because `I_1` and `I_2` are disjoint, two distinct triples `{a, b, a * b}` and
   `{a', b', a' * b'}` share at most one element (`#(B ∪ B') = 5`), and Janson's dependency sum
   `jansonDelta` is `O((log n)^{-5/6} + n^{-2/(M+1)} D(n)^2) → 0`.
3. By `janson_exp_sub_half_delta_le`, `[n]_{p(n)}` asymptotically almost surely contains `a < b` in
   `I_1` with `a * b ∈ I_2`. Hence any pullback block coloring `x ↦ ψ (blockIndex n M x)` with
   `ψ 1 = ψ 2` (in particular `color18` at `M = 18` and `color54` at `M = 54`) asymptotically almost
   surely produces a non-degenerate monochromatic product `a * b = d` inside `[n]_{p(n)}`.

## Main declarations

- `blockCounterexampleProb`, `blockCounterexampleProb_def`, `blockCounterexampleProb_isLittleO`.
- `tendsto_one_exists_block1_product_in_block2`, `tendsto_one_monochromatic_product_blockColoring`.
- `tendsto_one_monochromatic_product_color18`, `tendsto_one_monochromatic_product_color54`.

## Source correspondence

Formalizes the sharpness counterexample accompanying Remark 4.2 (`\label{rmrk}`,
`main.tex:295--297, 1187--1192`) of `main.tex` (`arXiv:2512.04916v2`)
under standard Lean axioms.

## Formalization Notes

- Section 1 (`main.tex:296--297`) and Remark 4.2 (`\label{rmrk}`, `main.tex:1191`) state the
  improved `(0)`-bounds for `r ∈ {3, 4}` as `n^{-1/19}` and `n^{-1/55}` without a logarithmic
  factor (whereas `main.tex:1189` writes `[p^{-3+o(1)}]_p` for the union bound on `I_1 ∪ I_2`).
  `tendsto_one_monochromatic_product_color18` and `tendsto_one_monochromatic_product_color54` prove
  that at `p(n) = min(1, n^{-1/(M+1)} (log n)^{-1/6}) = o(n^{-1/(M+1)})` (`M = 18, 54`), Remark
  4.2's `I_1`-`I_2` same-color block coloring asymptotically almost surely contains a non-degenerate
  monochromatic product.
-/

public section

namespace Papers.arxiv_2512_04916

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

section BlockColoringSharpness

private lemma eventually_one_le_log_nat' : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (⌊Real.exp 1⌋₊ + 1)] with n hn
  have he_lt : Real.exp 1 < (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp 1)
    have hcast : ((⌊Real.exp 1⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast at hcast
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) he_lt.le

private noncomputable def rawBlockProb (M n : ℕ) : ℝ :=
  if 3 ≤ n then
    min 1 ((n : ℝ) ^ (-(1 / ((M + 1 : ℕ) : ℝ))) * (Real.log (n : ℝ)) ^ (-(1 / 6 : ℝ)))
  else 0

private lemma rawBlockProb_mem_Icc (M n : ℕ) : rawBlockProb M n ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [rawBlockProb]
  split_ifs with hn3
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact ⟨le_min zero_le_one (mul_nonneg (Real.rpow_nonneg hn_pos.le _)
      (Real.rpow_nonneg hlog_pos.le _)), min_le_left _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Concrete probability sequence `p(n) = min(1, n^{-1/(M+1)} (log n)^{-1/6})` for `n ≥ 3` (`0` for
`n < 3`), satisfying `p(n) = o(n^{-1/(M+1)})` while forcing products `a * b ∈ I_2` with
`a, b ∈ I_1` asymptotically almost surely. -/
noncomputable def blockCounterexampleProb (M n : ℕ) : unitInterval :=
  ⟨rawBlockProb M n, rawBlockProb_mem_Icc M n⟩

/-- Definitional equality for `(blockCounterexampleProb M n : ℝ)`. -/
theorem blockCounterexampleProb_def (M n : ℕ) :
    (blockCounterexampleProb M n : ℝ) =
      if 3 ≤ n then
        min 1 ((n : ℝ) ^ (-(1 / ((M + 1 : ℕ) : ℝ))) * (Real.log (n : ℝ)) ^ (-(1 / 6 : ℝ)))
      else 0 := by rfl

private lemma eventually_blockCounterexampleProb_eq (M : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (blockCounterexampleProb M n : ℝ) =
        (n : ℝ) ^ (-(1 / ((M + 1 : ℕ) : ℝ))) * (Real.log (n : ℝ)) ^ (-(1 / 6 : ℝ)) := by
  filter_upwards [eventually_one_le_log_nat', eventually_ge_atTop 3] with n hlog1 hn3
  rw [blockCounterexampleProb_def]
  simp only [hn3, ↓reduceIte]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hK_nonneg : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by positivity
  have h1 : (n : ℝ) ^ (-(1 / ((M + 1 : ℕ) : ℝ))) ≤ 1 := by
    calc
      (n : ℝ) ^ (-(1 / ((M + 1 : ℕ) : ℝ))) ≤ (n : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (neg_nonpos.mpr (div_nonneg zero_le_one hK_nonneg))
      _ = 1 := Real.rpow_zero _
  have h2 : (Real.log (n : ℝ)) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
    calc
      (Real.log (n : ℝ)) ^ (-(1 / 6 : ℝ)) ≤ (Real.log (n : ℝ)) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hmul :
      (n : ℝ) ^ (-(1 / ((M + 1 : ℕ) : ℝ))) * (Real.log (n : ℝ)) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
    have hnn : 0 ≤ (Real.log (n : ℝ)) ^ (-(1 / 6 : ℝ)) :=
      Real.rpow_nonneg (by linarith) _
    nlinarith
  exact min_eq_right hmul

/-- For every `M : ℕ`, `blockCounterexampleProb M` satisfies `p(n) = o(n^{-1/(M+1)})`. -/
theorem blockCounterexampleProb_isLittleO (M : ℕ) :
    (fun n : ℕ ↦ (blockCounterexampleProb M n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(1 / ((M + 1 : ℕ) : ℝ))) := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1 hzero
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact absurd hzero (Real.rpow_pos_of_pos hn_pos _).ne'
  · have hlog_neg :
        Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine hlog_neg.congr' ?_
    filter_upwards [eventually_blockCounterexampleProb_eq M, eventually_ge_atTop 3] with n heq hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [heq, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hn_pos _).ne']

private noncomputable def block12Pairs (M n : ℕ) : Finset (ℕ × ℕ) :=
  by classical exact
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun ab : ℕ × ℕ ↦
      (n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ)) < (ab.1 : ℝ) ∧
      ab.1 < ab.2 ∧
      (ab.2 : ℝ) ≤ (n : ℝ) ^ (2 / ((M + 1 : ℕ) : ℝ)) ∧
      (ab.1 * ab.2 : ℝ) ≤ (n : ℝ) ^ (3 / ((M + 1 : ℕ) : ℝ))

private def pairTriple (ab : ℕ × ℕ) : Finset ℕ :=
  {ab.1, ab.2, ab.1 * ab.2}

private lemma mem_block12Pairs_props {M n : ℕ} (hM : 2 ≤ M) {ab : ℕ × ℕ}
    (hab : ab ∈ block12Pairs M n) :
    2 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 < ab.1 * ab.2 ∧ ab.1 * ab.2 ≤ n ∧
      (n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ)) < (ab.1 : ℝ) ∧
      (ab.1 : ℝ) ≤ (n : ℝ) ^ (2 / ((M + 1 : ℕ) : ℝ)) ∧
      (n : ℝ) ^ (2 / ((M + 1 : ℕ) : ℝ)) < ((ab.1 * ab.2 : ℕ) : ℝ) ∧
      ((ab.1 * ab.2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 / ((M + 1 : ℕ) : ℝ)) ∧
      (pairTriple ab : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) ∧
      #(pairTriple ab) = 3 := by
  classical
  dsimp [block12Pairs] at hab
  obtain ⟨hab_prod, ha_gt, hab_lt, hb_le, hab_le⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha_icc, hb_icc⟩ := Finset.mem_product.mp hab_prod
  obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp ha_icc
  obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hb_icc
  set K : ℝ := ((M + 1 : ℕ) : ℝ)
  have hK_ge3 : (3 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast (by omega : 3 ≤ M + 1)
  have hK_pos : 0 < K := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (ha1.trans han)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 / K) := Real.one_le_rpow hn1 (by positivity)
  have ha_gt1 : (1 : ℝ) < (ab.1 : ℝ) := h1_le_rpow.trans_lt ha_gt
  have ha2 : 2 ≤ ab.1 := by
    have : 1 < ab.1 := by exact_mod_cast ha_gt1
    omega
  have hb_lt_prod : ab.2 < ab.1 * ab.2 := by nlinarith
  have hab_cast_le : ((ab.1 * ab.2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 / K) := by
    simpa [Nat.cast_mul] using hab_le
  have hrpow3_le_n : (n : ℝ) ^ (3 / K) ≤ (n : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (div_le_one_of_le₀ hK_ge3 hK_pos.le)
  have hab_le_n : ab.1 * ab.2 ≤ n := by
    exact_mod_cast hab_cast_le.trans hrpow3_le_n
  have ha_le2 : (ab.1 : ℝ) ≤ (n : ℝ) ^ (2 / K) :=
    (Nat.cast_le.mpr hab_lt.le).trans hb_le
  have hb_gt1 : (n : ℝ) ^ (1 / K) < (ab.2 : ℝ) :=
    ha_gt.trans (Nat.cast_lt.mpr hab_lt)
  have hab_gt2 : (n : ℝ) ^ (2 / K) < ((ab.1 * ab.2 : ℕ) : ℝ) := by
    have hexp : (2 : ℝ) / K = 1 / K + 1 / K := by ring
    rw [hexp, Real.rpow_add hn_pos, Nat.cast_mul]
    exact mul_lt_mul'' ha_gt hb_gt1 (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)
  have hsub : (pairTriple ab : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) := by
    intro x hx
    simp only [pairTriple, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_coe, Finset.mem_Icc]
    rcases hx with rfl | rfl | rfl
    · exact ⟨ha1, han⟩
    · exact ⟨hb1, hbn⟩
    · exact ⟨by nlinarith, hab_le_n⟩
  have hcard : #(pairTriple ab) = 3 := by
    dsimp [pairTriple]
    have h12 : ab.1 ≠ ab.2 := hab_lt.ne
    have h13 : ab.1 ≠ ab.1 * ab.2 := (hab_lt.trans hb_lt_prod).ne
    have h23 : ab.2 ≠ ab.1 * ab.2 := hb_lt_prod.ne
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  exact ⟨ha2, hab_lt, hb_lt_prod, hab_le_n, ha_gt, ha_le2, hab_gt2, hab_cast_le, hsub, hcard⟩

private lemma blockIndex_of_mem_block12Pairs {M n : ℕ} (hM : 2 ≤ M) {ab : ℕ × ℕ}
    (hab : ab ∈ block12Pairs M n) :
    blockIndex n M ab.1 = 1 ∧ blockIndex n M ab.2 = 1 ∧ blockIndex n M (ab.1 * ab.2) = 2 := by
  obtain ⟨ha2, hab_lt, _, hab_le_n, ha_gt, ha_le2, hab_gt2, hab_le3, hsub, _⟩ :=
    mem_block12Pairs_props hM hab
  have hM1 : 1 ≤ M := by omega
  have han : ab.1 ≤ n := (Finset.mem_Icc.mp (hsub (by simp [pairTriple]))).2
  have hbn : ab.2 ≤ n := (Finset.mem_Icc.mp (hsub (by simp [pairTriple]))).2
  have hb_gt : (n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ)) < (ab.2 : ℝ) :=
    ha_gt.trans (Nat.cast_lt.mpr hab_lt)
  have hb_le2 : (ab.2 : ℝ) ≤ (n : ℝ) ^ (2 / ((M + 1 : ℕ) : ℝ)) := by
    dsimp [block12Pairs] at hab
    exact (Finset.mem_filter.mp hab).2.2.2.1
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    have : 2 ≤ ab.1 * ab.2 := by nlinarith
    exact_mod_cast (by omega : 1 < n)
  have hK_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have h1_lt_2 :
      (n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ)) < (n : ℝ) ^ (2 / ((M + 1 : ℕ) : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt hn1 (div_lt_div_of_pos_right (by norm_num) hK_pos)
  have hab_gt1 : (n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ)) < ((ab.1 * ab.2 : ℕ) : ℝ) :=
    h1_lt_2.trans hab_gt2
  have not_le_floor_of_gt : ∀ x : ℕ,
      (n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ)) < (x : ℝ) →
      ¬ x ≤ ⌊(n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ))⌋₊ := by
    intro x hx hle
    have hfl := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / ((M + 1 : ℕ) : ℝ)))
    have hcast : (x : ℝ) ≤ (⌊(n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ))⌋₊ : ℝ) := Nat.cast_le.mpr hle
    linarith
  obtain ⟨hα_mem, hα_low, _⟩ :=
    blockIndex_mem_and_bounds hM1 han (not_le_floor_of_gt ab.1 ha_gt)
  obtain ⟨hβ_mem, hβ_low, _⟩ :=
    blockIndex_mem_and_bounds hM1 hbn (not_le_floor_of_gt ab.2 hb_gt)
  obtain ⟨hγ_mem, hγ_low, hγ_high⟩ :=
    blockIndex_mem_and_bounds hM1 hab_le_n (not_le_floor_of_gt (ab.1 * ab.2) hab_gt1)
  have eq_one_of_le2 : ∀ i : ℕ, i ∈ Finset.Icc 1 M →
      (n : ℝ) ^ ((i : ℝ) / ((M + 1 : ℕ) : ℝ)) < (n : ℝ) ^ (2 / ((M + 1 : ℕ) : ℝ)) → i = 1 := by
    intro i hi hlt
    have hi1 := (Finset.mem_Icc.mp hi).1
    by_contra hne1
    have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 2 ≤ i)
    have hge := Real.rpow_le_rpow_of_exponent_le hn1.le
      (div_le_div_of_nonneg_right hi2 hK_pos.le)
    linarith
  have hα1 : blockIndex n M ab.1 = 1 := eq_one_of_le2 _ hα_mem (hα_low.trans_le ha_le2)
  have hβ1 : blockIndex n M ab.2 = 1 := eq_one_of_le2 _ hβ_mem (hβ_low.trans_le hb_le2)
  have hγ_ge2 : 2 ≤ blockIndex n M (ab.1 * ab.2) := by
    have hγ1 := (Finset.mem_Icc.mp hγ_mem).1
    by_contra! hlt2
    have hγ_eq1 : blockIndex n M (ab.1 * ab.2) = 1 := by omega
    rw [hγ_eq1] at hγ_high
    have : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [this] at hγ_high
    linarith
  have hγ_le2 : blockIndex n M (ab.1 * ab.2) ≤ 2 := by
    by_contra! hgt2
    have hγ3 : (3 : ℝ) ≤ (blockIndex n M (ab.1 * ab.2) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ blockIndex n M (ab.1 * ab.2))
    have hge := Real.rpow_le_rpow_of_exponent_le hn1.le
      (div_le_div_of_nonneg_right hγ3 hK_pos.le)
    linarith
  exact ⟨hα1, hβ1, by omega⟩

private lemma card_union_pairTriple_eq_five_and_cases {M n : ℕ} (hM : 2 ≤ M)
    {uv wz : ℕ × ℕ} (huv : uv ∈ block12Pairs M n) (hwz : wz ∈ block12Pairs M n)
    (hne : wz ≠ uv) (hndisj : ¬ Disjoint (pairTriple uv) (pairTriple wz)) :
    #(pairTriple uv ∪ pairTriple wz) = 5 ∧
      ((uv.1 = wz.1 ∨ uv.1 = wz.2 ∨ uv.2 = wz.1 ∨ uv.2 = wz.2) ∨
        uv.1 * uv.2 = wz.1 * wz.2) := by
  obtain ⟨hu2, huv_lt, _, _, _, hu_le2, huv_gt2, _, _, hcard_uv⟩ := mem_block12Pairs_props hM huv
  obtain ⟨hw2, hwz_lt, _, _, _, hw_le2, hwz_gt2, _, _, hcard_wz⟩ := mem_block12Pairs_props hM hwz
  have hv_le2 : (uv.2 : ℝ) ≤ (n : ℝ) ^ (2 / ((M + 1 : ℕ) : ℝ)) := by
    dsimp [block12Pairs] at huv; exact (Finset.mem_filter.mp huv).2.2.2.1
  have hz_le2 : (wz.2 : ℝ) ≤ (n : ℝ) ^ (2 / ((M + 1 : ℕ) : ℝ)) := by
    dsimp [block12Pairs] at hwz; exact (Finset.mem_filter.mp hwz).2.2.2.1
  have cross_ne : ∀ x y : ℕ, (x : ℝ) ≤ (n : ℝ) ^ (2 / ((M + 1 : ℕ) : ℝ)) →
      (n : ℝ) ^ (2 / ((M + 1 : ℕ) : ℝ)) < (y : ℝ) → x ≠ y := by
    intro x y hx hy heq
    rw [heq] at hx
    linarith
  have hu_ne_prod : uv.1 ≠ wz.1 * wz.2 := cross_ne _ _ hu_le2 hwz_gt2
  have hv_ne_prod : uv.2 ≠ wz.1 * wz.2 := cross_ne _ _ hv_le2 hwz_gt2
  have hw_ne_prod : wz.1 ≠ uv.1 * uv.2 := cross_ne _ _ hw_le2 huv_gt2
  have hz_ne_prod : wz.2 ≠ uv.1 * uv.2 := cross_ne _ _ hz_le2 huv_gt2
  have mem_split : ∀ t : ℕ, t ∈ pairTriple uv → t ∈ pairTriple wz →
      (t ∈ ({uv.1, uv.2} : Finset ℕ) ∧ t ∈ ({wz.1, wz.2} : Finset ℕ)) ∨
      (t = uv.1 * uv.2 ∧ t = wz.1 * wz.2) := by
    intro t ht1 ht2
    simp only [pairTriple, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
    rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h1 | h2 | h3
    · exact Or.inl ⟨by simp, by simp [h1]⟩
    · exact Or.inl ⟨by simp, by simp [h2]⟩
    · exact absurd h3 hu_ne_prod
    · exact Or.inl ⟨by simp, by simp [h1]⟩
    · exact Or.inl ⟨by simp, by simp [h2]⟩
    · exact absurd h3 hv_ne_prod
    · exact absurd h1.symm hw_ne_prod
    · exact absurd h2.symm hz_ne_prod
    · exact Or.inr ⟨rfl, h3⟩
  have pair_eq_of_set_eq : ({uv.1, uv.2} : Finset ℕ) = {wz.1, wz.2} → wz = uv := by
    intro hset
    have hu_in : uv.1 ∈ ({wz.1, wz.2} : Finset ℕ) := hset ▸ Finset.mem_insert_self _ _
    have hv_in : uv.2 ∈ ({wz.1, wz.2} : Finset ℕ) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
    ext <;> omega
  have set_eq_of_shared_and_prod : ∀ t : ℕ,
      t ∈ ({uv.1, uv.2} : Finset ℕ) → t ∈ ({wz.1, wz.2} : Finset ℕ) →
      uv.1 * uv.2 = wz.1 * wz.2 → ({uv.1, uv.2} : Finset ℕ) = {wz.1, wz.2} := by
    intro t ht1 ht2 hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
    rcases ht1 with rfl | rfl <;> rcases ht2 with h1 | h2
    · have : uv.2 = wz.2 := Nat.mul_left_cancel (by omega : 0 < uv.1) (h1 ▸ hprod)
      simp [h1, this]
    · have hmul : uv.1 * uv.2 = uv.1 * wz.1 := by rw [hprod, h2, Nat.mul_comm]
      have : uv.2 = wz.1 := Nat.mul_left_cancel (by omega : 0 < uv.1) hmul
      rw [h2, this, Finset.pair_comm]
    · have hmul : uv.2 * uv.1 = uv.2 * wz.2 := by rw [Nat.mul_comm, hprod, h1]
      have : uv.1 = wz.2 := Nat.mul_left_cancel (by omega : 0 < uv.2) hmul
      rw [h1, this, Finset.pair_comm]
    · have hmul : uv.2 * uv.1 = uv.2 * wz.1 := by rw [Nat.mul_comm, hprod, h2, Nat.mul_comm]
      have : uv.1 = wz.1 := Nat.mul_left_cancel (by omega : 0 < uv.2) hmul
      simp [h2, this]
  obtain ⟨x, hx_uv, hx_wz⟩ := Finset.not_disjoint_iff.mp hndisj
  have hcases : (uv.1 = wz.1 ∨ uv.1 = wz.2 ∨ uv.2 = wz.1 ∨ uv.2 = wz.2) ∨
      uv.1 * uv.2 = wz.1 * wz.2 := by
    rcases mem_split x hx_uv hx_wz with ⟨h1, h2⟩ | ⟨hpr1, hpr2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h2)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h2)))
    · exact Or.inr (hpr1.symm.trans hpr2)
  have hcard_inter_le1 : #(pairTriple uv ∩ pairTriple wz) ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro y z hy hz
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    by_contra hyz
    rcases mem_split y hy1 hy2 with ⟨hy_p1, hy_p2⟩ | ⟨hy_p1, hy_p2⟩ <;>
      rcases mem_split z hz1 hz2 with ⟨hz_p1, hz_p2⟩ | ⟨hz_p1, hz_p2⟩
    · have hsub1 : ({y, z} : Finset ℕ) ⊆ {uv.1, uv.2} := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      have hsub2 : ({y, z} : Finset ℕ) ⊆ {wz.1, wz.2} := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      have heq1 : ({y, z} : Finset ℕ) = {uv.1, uv.2} :=
        Finset.eq_of_subset_of_card_le hsub1
          (by rw [Finset.card_pair hyz, Finset.card_pair huv_lt.ne])
      have heq2 : ({y, z} : Finset ℕ) = {wz.1, wz.2} :=
        Finset.eq_of_subset_of_card_le hsub2
          (by rw [Finset.card_pair hyz, Finset.card_pair hwz_lt.ne])
      exact hne (pair_eq_of_set_eq (heq1.symm.trans heq2))
    · exact hne (pair_eq_of_set_eq
        (set_eq_of_shared_and_prod y hy_p1 hy_p2 (hz_p1.symm.trans hz_p2)))
    · exact hne (pair_eq_of_set_eq
        (set_eq_of_shared_and_prod z hz_p1 hz_p2 (hy_p1.symm.trans hy_p2)))
    · exact hyz (hy_p1.trans hz_p1.symm)
  have hcard_inter_ge1 : 1 ≤ #(pairTriple uv ∩ pairTriple wz) :=
    Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx_uv, hx_wz⟩⟩
  have hcard_inter : #(pairTriple uv ∩ pairTriple wz) = 1 := by omega
  have hunion := Finset.card_union_add_card_inter (pairTriple uv) (pairTriple wz)
  rw [hcard_uv, hcard_wz, hcard_inter] at hunion
  exact ⟨by omega, hcases⟩

private lemma sum_inv_sq_telescope_le {L : ℕ} (hL : 1 ≤ L) :
    ∀ m : ℕ, ∑ x ∈ Finset.Icc (L + 1) (L + m), (1 / ((x : ℝ) ^ 2)) ≤
      1 / (L : ℝ) - 1 / ((L + m : ℕ) : ℝ) := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc (L + 1) (L + (k + 1)) =
        insert (L + k + 1) (Finset.Icc (L + 1) (L + k)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : L + k + 1 ∉ Finset.Icc (L + 1) (L + k) := by simp
    rw [hIcc, Finset.sum_insert hnotMem]
    have h1 : (0 : ℝ) < ((L + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L + k)
    have h2 : (0 : ℝ) < ((L + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L + k + 1)
    have hstep : 1 / (((L + k + 1 : ℕ) : ℝ) ^ 2) ≤
        1 / ((L + k : ℕ) : ℝ) - 1 / ((L + k + 1 : ℕ) : ℝ) := by
      have heq : 1 / ((L + k : ℕ) : ℝ) - 1 / ((L + k + 1 : ℕ) : ℝ) =
          1 / (((L + k : ℕ) : ℝ) * ((L + k + 1 : ℕ) : ℝ)) := by
        have hsub : ((L + k + 1 : ℕ) : ℝ) - ((L + k : ℕ) : ℝ) = 1 := by push_cast; ring
        field_simp
        exact hsub
      rw [heq]
      refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
      have hle : ((L + k : ℕ) : ℝ) ≤ ((L + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : L + k ≤ L + k + 1)
      nlinarith
    have hcast_eq : ((L + (k + 1) : ℕ) : ℝ) = ((L + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : L + (k + 1) = L + k + 1)
    rw [hcast_eq]
    linarith

private lemma sum_inv_sq_gt_le {L U : ℕ} (hL : 1 ≤ L) :
    ∑ x ∈ Finset.Icc (L + 1) U, (1 / ((x : ℝ) ^ 2)) ≤ 1 / (L : ℝ) := by
  by_cases hLU : L ≤ U
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hLU
    have htel := sum_inv_sq_telescope_le hL m
    have hpos : 0 ≤ 1 / ((L + m : ℕ) : ℝ) := by positivity
    linarith
  · have hEmpty : Finset.Icc (L + 1) U = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hEmpty, Finset.sum_empty]
    positivity

private lemma log_div_le_sum_inv_Icc {L U : ℕ} (hL : 1 ≤ L) (hLU : L ≤ U + 1) :
    Real.log (((U + 1 : ℕ) : ℝ) / (L : ℝ)) ≤ ∑ a ∈ Finset.Icc L U, (1 / (a : ℝ)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, U + 1 = L + m := Nat.exists_eq_add_of_le hLU
  induction m generalizing U with
  | zero =>
    have hEmpty : Finset.Icc L U = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have hEq : ((U + 1 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast (by omega : U + 1 = L)
    have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    rw [hEmpty, Finset.sum_empty, hEq, div_self hL0, Real.log_one]
  | succ k ih =>
    cases U with
    | zero => omega
    | succ U' =>
      have hm' : U' + 1 = L + k := by omega
      have hLU' : L ≤ U' + 1 := by omega
      have ih' := ih hLU' hm'
      have hIcc : Finset.Icc L (U' + 1) = insert (U' + 1) (Finset.Icc L U') := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotMem : U' + 1 ∉ Finset.Icc L U' := by simp
      rw [hIcc, Finset.sum_insert hnotMem]
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have hU1_pos : (0 : ℝ) < ((U' + 1 : ℕ) : ℝ) := by positivity
      have hU2_pos : (0 : ℝ) < ((U' + 1 + 1 : ℕ) : ℝ) := by positivity
      have hstep : Real.log (((U' + 1 + 1 : ℕ) : ℝ) / ((U' + 1 : ℕ) : ℝ)) ≤
          1 / ((U' + 1 : ℕ) : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hU2_pos hU1_pos)
        have hsub : ((U' + 1 + 1 : ℕ) : ℝ) / ((U' + 1 : ℕ) : ℝ) - 1 =
            1 / ((U' + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hlog_split : Real.log (((U' + 1 + 1 : ℕ) : ℝ) / (L : ℝ)) =
          Real.log (((U' + 1 : ℕ) : ℝ) / (L : ℝ)) +
            Real.log (((U' + 1 + 1 : ℕ) : ℝ) / ((U' + 1 : ℕ) : ℝ)) := by
        rw [← Real.log_mul (div_pos hU1_pos hL_pos).ne' (div_pos hU2_pos hU1_pos).ne']
        congr 1
        field_simp
      linarith

private lemma eventually_card_block12Pairs_ge {M : ℕ} (hM : 2 ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      (1 / (16 * ((M + 1 : ℕ) : ℝ))) * (n : ℝ) ^ (3 / ((M + 1 : ℕ) : ℝ)) * Real.log (n : ℝ) ≤
        (#(block12Pairs M n) : ℝ) := by
  classical
  set K : ℝ := ((M + 1 : ℕ) : ℝ)
  have hK_ge3 : (3 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast (by omega : 3 ≤ M + 1)
  have hK_pos : 0 < K := by positivity
  have hrpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (6 * K))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (6 * K))).comp tendsto_natCast_atTop_atTop
  filter_upwards [hrpow_atTop.eventually_ge_atTop 4, eventually_ge_atTop 3] with n hbig hn3
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrpow_1_3K : (16 : ℝ) ≤ (n : ℝ) ^ (1 / (3 * K)) := by
    have hexp : 1 / (3 * K) = (1 / (6 * K)) * (2 : ℕ) := by push_cast; ring
    rw [hexp, Real.rpow_mul hn_pos.le, Real.rpow_natCast]
    nlinarith
  have hrpow_1_K : (4096 : ℝ) ≤ (n : ℝ) ^ (1 / K) := by
    have hexp : 1 / K = (1 / (6 * K)) * (6 : ℕ) := by push_cast; ring
    rw [hexp, Real.rpow_mul hn_pos.le, Real.rpow_natCast]
    have h2 : (16 : ℝ) ≤ ((n : ℝ) ^ (1 / (6 * K))) ^ 2 := by nlinarith
    have h4 : (256 : ℝ) ≤ ((n : ℝ) ^ (1 / (6 * K))) ^ 4 := by nlinarith
    nlinarith
  let L : ℕ := ⌊(n : ℝ) ^ (1 / K)⌋₊ + 1
  let U : ℕ := ⌊(n : ℝ) ^ (4 / (3 * K))⌋₊
  have hL_ge : 2 ≤ L := by
    have hfl : 1 ≤ ⌊(n : ℝ) ^ (1 / K)⌋₊ := Nat.le_floor (by linarith)
    omega
  have hL_pos_nat : 1 ≤ L := by omega
  have hL_le_2rpow : (L : ℝ) ≤ 2 * (n : ℝ) ^ (1 / K) := by
    have hfl : (⌊(n : ℝ) ^ (1 / K)⌋₊ : ℝ) ≤ (n : ℝ) ^ (1 / K) :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hcast : (L : ℝ) = (⌊(n : ℝ) ^ (1 / K)⌋₊ : ℝ) + 1 := by push_cast [L]; rfl
    linarith
  have hU1_gt : (n : ℝ) ^ (4 / (3 * K)) < ((U + 1 : ℕ) : ℝ) := by
    simpa [U] using Nat.lt_floor_add_one ((n : ℝ) ^ (4 / (3 * K)))
  have h4_3K_eq : (n : ℝ) ^ (4 / (3 * K)) = (n : ℝ) ^ (1 / K) * (n : ℝ) ^ (1 / (3 * K)) := by
    rw [← Real.rpow_add hn_pos]
    congr 1; field_simp; ring
  have hLU : L ≤ U := by
    have hU_gt : (n : ℝ) ^ (4 / (3 * K)) - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
    have hgap : (L : ℝ) < (U : ℝ) := by
      have : 16 * (n : ℝ) ^ (1 / K) ≤ (n : ℝ) ^ (4 / (3 * K)) := by
        rw [h4_3K_eq]
        nlinarith [Real.rpow_nonneg hn_pos.le (1 / K)]
      linarith
    exact (Nat.cast_lt.mp hgap).le
  let S_sub : Finset (ℕ × ℕ) :=
    (Finset.Icc L U).biUnion fun a ↦
      (Finset.Icc (a + 1) ⌊(n : ℝ) ^ (3 / K) / (a : ℝ)⌋₊).image fun b ↦ (a, b)
  have hsub : S_sub ⊆ block12Pairs M n := by
    intro ab hab
    obtain ⟨a, ha_icc, hb_img⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨b, hb_icc, rfl⟩ := Finset.mem_image.mp hb_img
    obtain ⟨haL, haU⟩ := Finset.mem_Icc.mp ha_icc
    obtain ⟨hab1, hb_fl⟩ := Finset.mem_Icc.mp hb_icc
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha_gt_1K : (n : ℝ) ^ (1 / K) < (a : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / K))
      have hcast : (L : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr haL
      have hLcast : (L : ℝ) = (⌊(n : ℝ) ^ (1 / K)⌋₊ : ℝ) + 1 := by push_cast [L]; rfl
      linarith
    have hb_le_div : (b : ℝ) ≤ (n : ℝ) ^ (3 / K) / (a : ℝ) :=
      (Nat.cast_le.mpr hb_fl).trans (Nat.floor_le (by positivity))
    have hab_le_3K : (a : ℝ) * (b : ℝ) ≤ (n : ℝ) ^ (3 / K) := by
      exact (le_div_iff₀' ha_pos).mp hb_le_div
    have hb_le_2K : (b : ℝ) ≤ (n : ℝ) ^ (2 / K) := by
      have h3_eq : (n : ℝ) ^ (3 / K) = (n : ℝ) ^ (1 / K) * (n : ℝ) ^ (2 / K) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hdiv_le : (n : ℝ) ^ (3 / K) / (a : ℝ) ≤ (n : ℝ) ^ (2 / K) := by
        rw [div_le_iff₀ ha_pos, h3_eq, mul_comm ((n : ℝ) ^ (2 / K))]
        exact mul_le_mul_of_nonneg_right ha_gt_1K.le (Real.rpow_nonneg hn_pos.le _)
      exact hb_le_div.trans hdiv_le
    have hrpow3_le_n : (n : ℝ) ^ (3 / K) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (div_le_one_of_le₀ hK_ge3 hK_pos.le)
    have hb_le_n : b ≤ n := by
      have hrpow2_le_n : (n : ℝ) ^ (2 / K) ≤ (n : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn1
          (div_le_one_of_le₀ (by linarith) hK_pos.le)
      exact_mod_cast hb_le_2K.trans hrpow2_le_n
    have ha_le_n : a ≤ n := (by omega : a ≤ b).trans hb_le_n
    dsimp [block12Pairs]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, ha_le_n⟩, Finset.mem_Icc.mpr ⟨by omega, hb_le_n⟩⟩,
      ha_gt_1K, by omega, hb_le_2K, hab_le_3K⟩
  have hdisj_slices : (Finset.Icc L U : Set ℕ).PairwiseDisjoint fun a ↦
      (Finset.Icc (a + 1) ⌊(n : ℝ) ^ (3 / K) / (a : ℝ)⌋₊).image fun b ↦ (a, b) := by
    intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨b₂, _, heq⟩ := Finset.mem_image.mp hp₂
    exact hne (congrArg Prod.fst heq).symm
  have hcard_S_sub : (#S_sub : ℝ) = ∑ a ∈ Finset.Icc L U,
      (#(Finset.Icc (a + 1) ⌊(n : ℝ) ^ (3 / K) / (a : ℝ)⌋₊) : ℝ) := by
    have hnat : #S_sub = ∑ a ∈ Finset.Icc L U,
        #(Finset.Icc (a + 1) ⌊(n : ℝ) ^ (3 / K) / (a : ℝ)⌋₊) := by
      rw [Finset.card_biUnion hdisj_slices]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
        congrArg Prod.snd h
    exact_mod_cast hnat
  have hslice_ge : ∀ a ∈ Finset.Icc L U,
      (n : ℝ) ^ (3 / K) * (1 / (2 * (a : ℝ))) ≤
        (#(Finset.Icc (a + 1) ⌊(n : ℝ) ^ (3 / K) / (a : ℝ)⌋₊) : ℝ) := by
    intro a ha
    obtain ⟨haL, haU⟩ := Finset.mem_Icc.mp ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha_le_4_3K : (a : ℝ) ≤ (n : ℝ) ^ (4 / (3 * K)) :=
      (Nat.cast_le.mpr haU).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
    have ha_sq_le : (a : ℝ) ^ 2 ≤ (n : ℝ) ^ (8 / (3 * K)) := by
      have hexp : 8 / (3 * K) = (4 / (3 * K)) * (2 : ℕ) := by push_cast; ring
      rw [hexp, Real.rpow_mul hn_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ ha_pos.le ha_le_4_3K 2
    have h3K_split : (n : ℝ) ^ (3 / K) = (n : ℝ) ^ (8 / (3 * K)) * (n : ℝ) ^ (1 / (3 * K)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; field_simp; ring
    have h16_asq : 16 * (a : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 / K) := by
      rw [h3K_split]
      calc
        16 * (a : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / (3 * K)) * (a : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hrpow_1_3K (sq_nonneg _)
        _ ≤ (n : ℝ) ^ (1 / (3 * K)) * (n : ℝ) ^ (8 / (3 * K)) :=
          mul_le_mul_of_nonneg_left ha_sq_le (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (8 / (3 * K)) * (n : ℝ) ^ (1 / (3 * K)) := mul_comm _ _
    have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (hL_ge.trans haL)
    have hdiv_ge : 16 * (a : ℝ) ≤ (n : ℝ) ^ (3 / K) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      nlinarith
    let F_b : ℕ := ⌊(n : ℝ) ^ (3 / K) / (a : ℝ)⌋₊
    have hFb_gt : (n : ℝ) ^ (3 / K) / (a : ℝ) - 1 < (F_b : ℝ) := Nat.sub_one_lt_floor _
    have ha1_le_Fb : a + 1 ≤ F_b := by
      have : ((a + 1 : ℕ) : ℝ) < (F_b : ℝ) := by push_cast; linarith
      exact (Nat.cast_lt.mp this).le
    have hcard_icc : (#(Finset.Icc (a + 1) F_b) : ℝ) = (F_b : ℝ) - (a : ℝ) := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega : a + 1 ≤ F_b + 1)]
      push_cast; ring
    rw [hcard_icc]
    have hhalf_le : (n : ℝ) ^ (3 / K) * (1 / (2 * (a : ℝ))) =
        ((n : ℝ) ^ (3 / K) / (a : ℝ)) / 2 := by ring
    rw [hhalf_le]
    linarith
  have hharm : (1 / (8 * K)) * Real.log (n : ℝ) ≤ ∑ a ∈ Finset.Icc L U, (1 / (a : ℝ)) := by
    have hlog_sum := log_div_le_sum_inv_Icc hL_pos_nat (by omega : L ≤ U + 1)
    have hratio_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (3 * K)) ≤ ((U + 1 : ℕ) : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hL_pos_nat : (0 : ℝ) < (L : ℝ))]
      calc
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (3 * K)) * (L : ℝ)
            ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (3 * K)) * (2 * (n : ℝ) ^ (1 / K)) :=
          mul_le_mul_of_nonneg_left hL_le_2rpow (by positivity)
        _ = (n : ℝ) ^ (1 / K) * (n : ℝ) ^ (1 / (3 * K)) := by ring
        _ = (n : ℝ) ^ (4 / (3 * K)) := h4_3K_eq.symm
        _ ≤ ((U + 1 : ℕ) : ℝ) := hU1_gt.le
    have hrpow_1_8K : (n : ℝ) ^ (1 / (8 * K)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (3 * K)) := by
      have hrpow_le : (n : ℝ) ^ (1 / (8 * K)) ≤ (n : ℝ) ^ (1 / (6 * K)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith)
      have hsplit : (n : ℝ) ^ (1 / (3 * K)) =
          (n : ℝ) ^ (1 / (6 * K)) * (n : ℝ) ^ (1 / (6 * K)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; field_simp; ring
      rw [hsplit]
      calc
        (n : ℝ) ^ (1 / (8 * K)) ≤ 1 * (n : ℝ) ^ (1 / (6 * K)) := by linarith
        _ ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / (6 * K))) * (n : ℝ) ^ (1 / (6 * K)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _)
        _ = (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / (6 * K)) * (n : ℝ) ^ (1 / (6 * K))) := by ring
    have hlog_ge : (1 / (8 * K)) * Real.log (n : ℝ) ≤
        Real.log (((U + 1 : ℕ) : ℝ) / (L : ℝ)) := by
      rw [← Real.log_rpow hn_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) (hrpow_1_8K.trans hratio_ge)
    exact hlog_ge.trans hlog_sum
  calc
    (1 / (16 * K)) * (n : ℝ) ^ (3 / K) * Real.log (n : ℝ)
        = ((n : ℝ) ^ (3 / K) / 2) * ((1 / (8 * K)) * Real.log (n : ℝ)) := by ring
    _ ≤ ((n : ℝ) ^ (3 / K) / 2) * ∑ a ∈ Finset.Icc L U, (1 / (a : ℝ)) :=
      mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = ∑ a ∈ Finset.Icc L U, (n : ℝ) ^ (3 / K) * (1 / (2 * (a : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    _ ≤ ∑ a ∈ Finset.Icc L U,
          (#(Finset.Icc (a + 1) ⌊(n : ℝ) ^ (3 / K) / (a : ℝ)⌋₊) : ℝ) :=
      Finset.sum_le_sum hslice_ge
    _ = (#S_sub : ℝ) := hcard_S_sub.symm
    _ ≤ (#(block12Pairs M n) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)

private lemma card_overlapping_block12Pairs_le {M n : ℕ} (hM : 2 ≤ M) (hn : 2 ≤ n) :
    (((by classical exact
      ((block12Pairs M n ×ˢ block12Pairs M n).filter fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦
        pq.2 ≠ pq.1 ∧ ¬ Disjoint (pairTriple pq.1) (pairTriple pq.2)).card) : ℕ) : ℝ) ≤
      16 * (n : ℝ) ^ (5 / ((M + 1 : ℕ) : ℝ)) +
        (n : ℝ) ^ (3 / ((M + 1 : ℕ) : ℝ)) * (maxDivisors n : ℝ) ^ 2 := by
  classical
  set K : ℝ := ((M + 1 : ℕ) : ℝ)
  have hK_ge3 : (3 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast (by omega : 3 ≤ M + 1)
  have hK_pos : 0 < K := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let T := block12Pairs M n
  let Overlap := (T ×ˢ T).filter fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦
    pq.2 ≠ pq.1 ∧ ¬ Disjoint (pairTriple pq.1) (pairTriple pq.2)
  let L₀ : ℕ := ⌊(n : ℝ) ^ (1 / K)⌋₊
  let U₂ : ℕ := ⌊(n : ℝ) ^ (2 / K)⌋₊
  let U₃ : ℕ := ⌊(n : ℝ) ^ (3 / K)⌋₊
  have hL₀_ge1 : 1 ≤ L₀ := by
    have h1_le : ((1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / K) := by
      rw [Nat.cast_one]
      exact Real.one_le_rpow hn1 (by positivity)
    exact Nat.le_floor h1_le
  let O_elem := (T ×ˢ T).filter fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦
    pq.1.1 = pq.2.1 ∨ pq.1.1 = pq.2.2 ∨ pq.1.2 = pq.2.1 ∨ pq.1.2 = pq.2.2
  let O_prod := (T ×ˢ T).filter fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦
    pq.1.1 * pq.1.2 = pq.2.1 * pq.2.2
  have hOverlap_sub : Overlap ⊆ O_elem ∪ O_prod := by
    intro pq hpq
    obtain ⟨hpq_prod, hne, hndisj⟩ := Finset.mem_filter.mp hpq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpq_prod
    obtain ⟨_, hcases⟩ := card_union_pairTriple_eq_five_and_cases hM h1 h2 hne hndisj
    rw [Finset.mem_union]
    rcases hcases with h_el | h_pr
    · exact Or.inl (Finset.mem_filter.mpr ⟨hpq_prod, h_el⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hpq_prod, h_pr⟩)
  let ElemAmb : Finset (Σ x : ℕ, (ℕ × ℕ) × (Fin 2 × Fin 2)) :=
    (Finset.Icc (L₀ + 1) U₂).sigma fun x ↦
      (Finset.Icc 1 ⌊(n : ℝ) ^ (3 / K) / (x : ℝ)⌋₊ ×ˢ
        Finset.Icc 1 ⌊(n : ℝ) ^ (3 / K) / (x : ℝ)⌋₊) ×ˢ
        (Finset.univ : Finset (Fin 2 × Fin 2))
  let decodeElem : (Σ x : ℕ, (ℕ × ℕ) × (Fin 2 × Fin 2)) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun ⟨x, ⟨(y, z), (i, j)⟩⟩ ↦
      ((if i = 0 then (x, y) else (y, x)), (if j = 0 then (x, z) else (z, x)))
  have hO_elem_sub : O_elem ⊆ ElemAmb.image decodeElem := by
    intro pq hpq
    obtain ⟨hpq_prod, h_el⟩ := Finset.mem_filter.mp hpq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpq_prod
    obtain ⟨hu2, huv_lt, _, _, hu_gt, hu_le2, _, huv_le3, _, _⟩ := mem_block12Pairs_props hM h1
    obtain ⟨hw2, hwz_lt, _, _, hw_gt, hw_le2, _, hwz_le3, _, _⟩ := mem_block12Pairs_props hM h2
    have hv_gt : (n : ℝ) ^ (1 / K) < (pq.1.2 : ℝ) := hu_gt.trans (Nat.cast_lt.mpr huv_lt)
    have hv_le2 : (pq.1.2 : ℝ) ≤ (n : ℝ) ^ (2 / K) := (Finset.mem_filter.mp h1).2.2.2.1
    have hz_gt : (n : ℝ) ^ (1 / K) < (pq.2.2 : ℝ) := hw_gt.trans (Nat.cast_lt.mpr hwz_lt)
    have hz_le2 : (pq.2.2 : ℝ) ≤ (n : ℝ) ^ (2 / K) := (Finset.mem_filter.mp h2).2.2.2.1
    have mem_L₀_U₂ : ∀ t : ℕ, (n : ℝ) ^ (1 / K) < (t : ℝ) → (t : ℝ) ≤ (n : ℝ) ^ (2 / K) →
        t ∈ Finset.Icc (L₀ + 1) U₂ := by
      intro t ht1 ht2
      refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor ht2⟩
      by_contra! hle
      have hfl := Nat.floor_le (Real.rpow_nonneg hn_pos.le (1 / K))
      have hcast : (t : ℝ) ≤ (L₀ : ℝ) := Nat.cast_le.mpr (by omega : t ≤ L₀)
      linarith
    have mem_partner : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ((x * y : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 / K) →
        y ∈ Finset.Icc 1 ⌊(n : ℝ) ^ (3 / K) / (x : ℝ)⌋₊ := by
      intro x y hx1 hy1 hmul
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
      refine Finset.mem_Icc.mpr ⟨hy1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hx_pos, mul_comm]
      simpa [Nat.cast_mul] using hmul
    rcases pq with ⟨⟨u1, v1⟩, ⟨w1, z1⟩⟩
    dsimp at hu2 huv_lt hw2 hwz_lt h_el huv_le3 hwz_le3 hv_gt hv_le2 hz_gt hz_le2
    have hu1_pos : 1 ≤ u1 := by omega
    have hv1_pos : 1 ≤ v1 := by omega
    have hw1_pos : 1 ≤ w1 := by omega
    have hz1_pos : 1 ≤ z1 := by omega
    rcases h_el with heq | heq | heq | heq
    · refine Finset.mem_image.mpr ⟨⟨u1, ((v1, z1), (0, 0))⟩,
        Finset.mem_sigma.mpr ⟨mem_L₀_U₂ _ hu_gt hu_le2, Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨mem_partner _ _ hu1_pos hv1_pos huv_le3,
            mem_partner _ _ hu1_pos hz1_pos (heq ▸ hwz_le3)⟩, Finset.mem_univ _⟩⟩, ?_⟩
      ext <;> simp [decodeElem, heq]
    · refine Finset.mem_image.mpr ⟨⟨u1, ((v1, w1), (0, 1))⟩,
        Finset.mem_sigma.mpr ⟨mem_L₀_U₂ _ hu_gt hu_le2, Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨mem_partner _ _ hu1_pos hv1_pos huv_le3, ?_⟩,
            Finset.mem_univ _⟩⟩, ?_⟩
      · have hcomm : ((u1 * w1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 / K) := by
          rw [heq, mul_comm]; exact hwz_le3
        exact mem_partner _ _ hu1_pos hw1_pos hcomm
      · ext <;> simp [decodeElem, heq]
    · refine Finset.mem_image.mpr ⟨⟨v1, ((u1, z1), (1, 0))⟩,
        Finset.mem_sigma.mpr ⟨mem_L₀_U₂ _ hv_gt hv_le2, Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨?_,
            mem_partner _ _ hv1_pos hz1_pos (heq ▸ hwz_le3)⟩, Finset.mem_univ _⟩⟩, ?_⟩
      · have hcomm : ((v1 * u1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 / K) := by
          rw [mul_comm]; exact huv_le3
        exact mem_partner _ _ hv1_pos hu1_pos hcomm
      · ext <;> simp [decodeElem, heq]
    · refine Finset.mem_image.mpr ⟨⟨v1, ((u1, w1), (1, 1))⟩,
        Finset.mem_sigma.mpr ⟨mem_L₀_U₂ _ hv_gt hv_le2, Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩⟩, ?_⟩
      · have hcomm : ((v1 * u1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 / K) := by
          rw [mul_comm]; exact huv_le3
        exact mem_partner _ _ hv1_pos hu1_pos hcomm
      · have hcomm : ((v1 * w1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 / K) := by
          rw [heq, mul_comm]; exact hwz_le3
        exact mem_partner _ _ hv1_pos hw1_pos hcomm
      · ext <;> simp [decodeElem, heq]
  have hO_elem_card : (#O_elem : ℝ) ≤ 16 * (n : ℝ) ^ (5 / K) := by
    have hnat : #O_elem ≤ ∑ x ∈ Finset.Icc (L₀ + 1) U₂,
        4 * ⌊(n : ℝ) ^ (3 / K) / (x : ℝ)⌋₊ ^ 2 := by
      calc
        #O_elem ≤ #(ElemAmb.image decodeElem) := Finset.card_le_card hO_elem_sub
        _ ≤ #ElemAmb := Finset.card_image_le
        _ = ∑ x ∈ Finset.Icc (L₀ + 1) U₂,
              4 * ⌊(n : ℝ) ^ (3 / K) / (x : ℝ)⌋₊ ^ 2 := by
          rw [Finset.card_sigma]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.card_product, Finset.card_product, Nat.card_Icc]
          simp [sq, mul_comm]
    have hL₀_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / K) ≤ (L₀ : ℝ) := by
      have hsub := Nat.sub_one_lt_floor ((n : ℝ) ^ (1 / K))
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / K) := Real.one_le_rpow hn1 (by positivity)
      by_cases h2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / K)
      · linarith
      · have hL₀_cast : (1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀_ge1
        linarith
    have hinv_L₀ : 1 / (L₀ : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 / K)) := by
      have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀_ge1
      rw [div_le_iff₀ hL₀_pos]
      calc
        (1 : ℝ) = 2 * ((n : ℝ) ^ (-(1 / K))) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / K)) := by
          have hcanc : (n : ℝ) ^ (-(1 / K)) * (n : ℝ) ^ (1 / K) = 1 := by
            rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
          calc
            (1 : ℝ) = (n : ℝ) ^ (-(1 / K)) * (n : ℝ) ^ (1 / K) := hcanc.symm
            _ = 2 * ((n : ℝ) ^ (-(1 / K))) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / K)) := by ring
        _ ≤ 2 * ((n : ℝ) ^ (-(1 / K))) * (L₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hL₀_ge_half (by positivity)
    have hpow5 : 4 * (n : ℝ) ^ (6 / K) * (2 * (n : ℝ) ^ (-(1 / K))) = 8 * (n : ℝ) ^ (5 / K) := by
      have hexp : (n : ℝ) ^ (6 / K) * (n : ℝ) ^ (-(1 / K)) = (n : ℝ) ^ (5 / K) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc
        4 * (n : ℝ) ^ (6 / K) * (2 * (n : ℝ) ^ (-(1 / K)))
            = 8 * ((n : ℝ) ^ (6 / K) * (n : ℝ) ^ (-(1 / K))) := by ring
        _ = 8 * (n : ℝ) ^ (5 / K) := by rw [hexp]
    calc
      (#O_elem : ℝ) ≤ ∑ x ∈ Finset.Icc (L₀ + 1) U₂,
          4 * ((⌊(n : ℝ) ^ (3 / K) / (x : ℝ)⌋₊ : ℝ) ^ 2) := by
        exact_mod_cast hnat
      _ ≤ ∑ x ∈ Finset.Icc (L₀ + 1) U₂, 4 * (n : ℝ) ^ (6 / K) * (1 / ((x : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hfl : (⌊(n : ℝ) ^ (3 / K) / (x : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (3 / K) / (x : ℝ) :=
          Nat.floor_le (by positivity)
        have hsq : ((⌊(n : ℝ) ^ (3 / K) / (x : ℝ)⌋₊ : ℝ) ^ 2) ≤
            ((n : ℝ) ^ (3 / K)) ^ 2 * (1 / ((x : ℝ) ^ 2)) := by
          calc
            ((⌊(n : ℝ) ^ (3 / K) / (x : ℝ)⌋₊ : ℝ) ^ 2)
                ≤ ((n : ℝ) ^ (3 / K) / (x : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hfl 2
            _ = ((n : ℝ) ^ (3 / K)) ^ 2 * (1 / ((x : ℝ) ^ 2)) := by ring
        have hrpow6 : ((n : ℝ) ^ (3 / K)) ^ (2 : ℕ) = (n : ℝ) ^ (6 / K) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
        rw [hrpow6] at hsq
        nlinarith
      _ = 4 * (n : ℝ) ^ (6 / K) * ∑ x ∈ Finset.Icc (L₀ + 1) U₂, (1 / ((x : ℝ) ^ 2)) := by
        rw [Finset.mul_sum]
      _ ≤ 4 * (n : ℝ) ^ (6 / K) * (1 / (L₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_gt_le hL₀_ge1) (by positivity)
      _ ≤ 4 * (n : ℝ) ^ (6 / K) * (2 * (n : ℝ) ^ (-(1 / K))) :=
        mul_le_mul_of_nonneg_left hinv_L₀ (by positivity)
      _ = 8 * (n : ℝ) ^ (5 / K) := hpow5
      _ ≤ 16 * (n : ℝ) ^ (5 / K) := by
        have : 0 ≤ (n : ℝ) ^ (5 / K) := Real.rpow_nonneg hn_pos.le _
        linarith
  let ProdAmb : Finset (Σ c : ℕ, ℕ × ℕ) :=
    (Finset.Icc 1 U₃).sigma fun c ↦ c.divisors ×ˢ c.divisors
  let embProd : (ℕ × ℕ) × (ℕ × ℕ) → Σ c : ℕ, ℕ × ℕ :=
    fun pq ↦ ⟨pq.1.1 * pq.1.2, (pq.1.1, pq.2.1)⟩
  have hmaps_prod : Set.MapsTo embProd (O_prod : Set ((ℕ × ℕ) × (ℕ × ℕ)))
      (ProdAmb : Set (Σ c : ℕ, ℕ × ℕ)) := by
    intro pq hpq
    obtain ⟨hpq_prod, h_pr⟩ := Finset.mem_filter.mp hpq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpq_prod
    obtain ⟨hu2, _, _, _, _, _, _, huv_le3, _, _⟩ := mem_block12Pairs_props hM h1
    obtain ⟨hw2, _, _, _, _, _, _, _, _, _⟩ := mem_block12Pairs_props hM h2
    have hc_pos : 0 < pq.1.1 * pq.1.2 := by nlinarith
    have hc_le_U₃ : pq.1.1 * pq.1.2 ≤ U₃ := Nat.le_floor huv_le3
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hc_pos, hc_le_U₃⟩,
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨pq.1.2, rfl⟩, hc_pos.ne'⟩,
        Nat.mem_divisors.mpr ⟨⟨pq.2.2, h_pr⟩, hc_pos.ne'⟩⟩⟩
  have hinj_prod : Set.InjOn embProd (O_prod : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    intro pq₁ hpq₁ pq₂ hpq₂ heq
    obtain ⟨hpq₁_prod, h_pr₁⟩ := Finset.mem_filter.mp hpq₁
    obtain ⟨hpq₂_prod, h_pr₂⟩ := Finset.mem_filter.mp hpq₂
    obtain ⟨h1₁, h2₁⟩ := Finset.mem_product.mp hpq₁_prod
    obtain ⟨h1₂, h2₂⟩ := Finset.mem_product.mp hpq₂_prod
    obtain ⟨hu₁, _, _, _, _, _, _, _, _, _⟩ := mem_block12Pairs_props hM h1₁
    obtain ⟨hw₁, _, _, _, _, _, _, _, _, _⟩ := mem_block12Pairs_props hM h2₁
    have hc_eq : pq₁.1.1 * pq₁.1.2 = pq₂.1.1 * pq₂.1.2 := congrArg Sigma.fst heq
    have hpair_eq : (pq₁.1.1, pq₁.2.1) = (pq₂.1.1, pq₂.2.1) :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    obtain ⟨hu_eq, hw_eq⟩ := Prod.mk.inj hpair_eq
    have hv_eq : pq₁.1.2 = pq₂.1.2 :=
      Nat.mul_left_cancel (by omega : 0 < pq₁.1.1) (hu_eq ▸ hc_eq)
    have hz_eq : pq₁.2.2 = pq₂.2.2 := by
      have hmul : pq₁.2.1 * pq₁.2.2 = pq₁.2.1 * pq₂.2.2 := by
        calc
          pq₁.2.1 * pq₁.2.2 = pq₁.1.1 * pq₁.1.2 := h_pr₁.symm
          _ = pq₂.1.1 * pq₂.1.2 := hc_eq
          _ = pq₂.2.1 * pq₂.2.2 := h_pr₂
          _ = pq₁.2.1 * pq₂.2.2 := by rw [hw_eq]
      exact Nat.mul_left_cancel (by omega : 0 < pq₁.2.1) hmul
    exact Prod.ext (Prod.ext hu_eq hv_eq) (Prod.ext hw_eq hz_eq)
  have hU₃_le_n : U₃ ≤ n := by
    have hrpow3_le_n : (n : ℝ) ^ (3 / K) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (div_le_one_of_le₀ hK_ge3 hK_pos.le)
    exact Nat.floor_le_of_le hrpow3_le_n
  have hO_prod_card : (#O_prod : ℝ) ≤ (n : ℝ) ^ (3 / K) * (maxDivisors n : ℝ) ^ 2 := by
    have hnat : #O_prod ≤ U₃ * (maxDivisors n) ^ 2 := by
      calc
        #O_prod ≤ #ProdAmb := Finset.card_le_card_of_injOn embProd hmaps_prod hinj_prod
        _ = ∑ c ∈ Finset.Icc 1 U₃, #(c.divisors ×ˢ c.divisors) := Finset.card_sigma _ _
        _ = ∑ c ∈ Finset.Icc 1 U₃, c.divisors.card ^ 2 := by
          refine Finset.sum_congr rfl fun c _ ↦ by rw [Finset.card_product, sq]
        _ ≤ ∑ _c ∈ Finset.Icc 1 U₃, (maxDivisors n) ^ 2 := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          obtain ⟨hc1, hcU₃⟩ := Finset.mem_Icc.mp hc
          exact Nat.pow_le_pow_left (card_divisors_le_maxDivisors hc1 (hcU₃.trans hU₃_le_n)) 2
        _ = U₃ * (maxDivisors n) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    have hU₃_le_rpow : (U₃ : ℝ) ≤ (n : ℝ) ^ (3 / K) :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    calc
      (#O_prod : ℝ) ≤ (U₃ : ℝ) * (maxDivisors n : ℝ) ^ 2 := by exact_mod_cast hnat
      _ ≤ (n : ℝ) ^ (3 / K) * (maxDivisors n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hU₃_le_rpow (by positivity)
  have hOverlap_nat : #Overlap ≤ #O_elem + #O_prod :=
    (Finset.card_le_card hOverlap_sub).trans (Finset.card_union_le _ _)
  calc
    (#Overlap : ℝ) ≤ (#O_elem : ℝ) + (#O_prod : ℝ) := by exact_mod_cast hOverlap_nat
    _ ≤ 16 * (n : ℝ) ^ (5 / K) + (n : ℝ) ^ (3 / K) * (maxDivisors n : ℝ) ^ 2 :=
      add_le_add hO_elem_card hO_prod_card

/-- Janson witness on `I_1 ∪ I_2`: for every `M ≥ 2`, under `p = blockCounterexampleProb M`
(which satisfies `p(n) = o(n^{-1/(M+1)})`), the random subset `[n]_{p(n)}` asymptotically almost
surely contains distinct elements `a < b` in block `1` (`blockIndex n M a = blockIndex n M b = 1`)
whose product `a * b` lies in `[1, n]` and falls in block `2` (`blockIndex n M (a * b) = 2`). -/
theorem tendsto_one_exists_block1_product_in_block2 {M : ℕ} (hM : 2 ≤ M) :
    Tendsto
      (fun n : ℕ ↦
        (setBer((Finset.Icc 1 n : Set ℕ), blockCounterexampleProb M n)).real
          {S : Set ℕ |
            ∃ a ∈ S, ∃ b ∈ S,
              a < b ∧ a * b ∈ S ∧ a * b ≤ n ∧
              blockIndex n M a = 1 ∧ blockIndex n M b = 1 ∧ blockIndex n M (a * b) = 2})
      atTop (𝓝 1) := by
  set K : ℝ := ((M + 1 : ℕ) : ℝ)
  have hK_pos : 0 < K := by positivity
  let p : ℕ → unitInterval := blockCounterexampleProb M
  let u : ℕ → Set ℕ := fun n ↦ (Finset.Icc 1 n : Set ℕ)
  let T : ℕ → Finset (ℕ × ℕ) := block12Pairs M
  let Bad : ℕ → Set (Set ℕ) := fun n ↦ ⋂ ab ∈ T n, {S : Set ℕ | (pairTriple ab : Set ℕ) ⊆ S}ᶜ
  have hμ_atTop : Tendsto
      (fun n : ℕ ↦ jansonMean (u n) (p n) (T n) pairTriple) atTop atTop := by
    have hlog_half : Tendsto
        (fun n : ℕ ↦ (1 / (16 * K)) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hlog_half
    filter_upwards [eventually_card_block12Pairs_ge hM, eventually_blockCounterexampleProb_eq M,
      eventually_one_le_log_nat', eventually_ge_atTop 3] with n hcard heq hlog1 hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hBu : ∀ ab ∈ T n, (pairTriple ab : Set ℕ) ⊆ u n :=
      fun ab hab ↦ (mem_block12Pairs_props hM hab).2.2.2.2.2.2.2.2.1
    rw [jansonMean_eq_sum_pow (p n) hBu]
    have hsum : ∑ ab ∈ T n, (p n : ℝ) ^ #(pairTriple ab) = (#(T n) : ℝ) * (p n : ℝ) ^ 3 := by
      have hcongr : ∑ ab ∈ T n, (p n : ℝ) ^ #(pairTriple ab) = ∑ _ab ∈ T n, (p n : ℝ) ^ 3 :=
        Finset.sum_congr rfl fun ab hab ↦ by
          rw [(mem_block12Pairs_props hM hab).2.2.2.2.2.2.2.2.2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, heq]
    have hp3_eq : ((n : ℝ) ^ (-(1 / K)) * (Real.log (n : ℝ)) ^ (-(1 / 6 : ℝ))) ^ (3 : ℕ) =
        (n : ℝ) ^ (-(3 / K)) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_mul hlog_pos.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    have hn_cancel : (n : ℝ) ^ (3 / K) * (n : ℝ) ^ (-(3 / K)) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    have hlog_cancel : Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)) =
        (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (Real.log (n : ℝ))]
      rw [← Real.rpow_add hlog_pos]
      congr 1; norm_num
    calc
      (1 / (16 * K)) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)
          = ((1 / (16 * K)) * ((n : ℝ) ^ (3 / K) * (n : ℝ) ^ (-(3 / K)))) *
              (Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
        rw [hn_cancel, hlog_cancel]; ring
      _ = ((1 / (16 * K)) * (n : ℝ) ^ (3 / K) * Real.log (n : ℝ)) *
            ((n : ℝ) ^ (-(3 / K)) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) := by ring
      _ = ((1 / (16 * K)) * (n : ℝ) ^ (3 / K) * Real.log (n : ℝ)) *
            ((n : ℝ) ^ (-(1 / K)) * (Real.log (n : ℝ)) ^ (-(1 / 6 : ℝ))) ^ (3 : ℕ) := by
        rw [hp3_eq]
      _ ≤ (#(T n) : ℝ) *
            ((n : ℝ) ^ (-(1 / K)) * (Real.log (n : ℝ)) ^ (-(1 / 6 : ℝ))) ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
  have hΔ_zero : Tendsto
      (fun n : ℕ ↦ jansonDelta (u n) (p n) (T n) pairTriple) atTop (𝓝 0) := by
    have hlog_neg :
        Tendsto (fun n : ℕ ↦ 16 * (Real.log (n : ℝ)) ^ (-(5 / 6 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 6)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 16
    have hdiv_neg :
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / K)) * (maxDivisors n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_rpow_mul_maxDivisors_pow_zero (by positivity : 0 < 2 / K) 2
    have hsum_neg : Tendsto (fun n : ℕ ↦
        16 * (Real.log (n : ℝ)) ^ (-(5 / 6 : ℝ)) +
          (n : ℝ) ^ (-(2 / K)) * (maxDivisors n : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa using hlog_neg.add hdiv_neg
    refine squeeze_zero' (Eventually.of_forall fun n ↦ jansonDelta_nonneg _ _ _ _) ?_ hsum_neg
    filter_upwards [eventually_blockCounterexampleProb_eq M, eventually_one_le_log_nat',
      eventually_ge_atTop 3] with n heq hlog1 hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hBu : ∀ ab ∈ T n, (pairTriple ab : Set ℕ) ⊆ u n :=
      fun ab hab ↦ (mem_block12Pairs_props hM hab).2.2.2.2.2.2.2.2.1
    rw [jansonDelta_eq_sum_pow (p n) hBu]
    classical
    let Overlap := (T n ×ˢ T n).filter fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦
      pq.2 ≠ pq.1 ∧ ¬ Disjoint (pairTriple pq.1) (pairTriple pq.2)
    have hover : (#Overlap : ℝ) ≤
        16 * (n : ℝ) ^ (5 / K) + (n : ℝ) ^ (3 / K) * (maxDivisors n : ℝ) ^ 2 := by
      convert card_overlapping_block12Pairs_le hM (by omega : 2 ≤ n) using 1
    have hsum_le : (∑ uv ∈ T n, ∑ wz ∈ T n,
        if wz ≠ uv ∧ ¬ Disjoint (pairTriple uv) (pairTriple wz) then
          (p n : ℝ) ^ #(pairTriple uv ∪ pairTriple wz)
        else 0) ≤
        (16 * (n : ℝ) ^ (5 / K) + (n : ℝ) ^ (3 / K) * (maxDivisors n : ℝ) ^ 2) *
          (p n : ℝ) ^ 5 := by
      have hcongr : (∑ uv ∈ T n, ∑ wz ∈ T n,
          if wz ≠ uv ∧ ¬ Disjoint (pairTriple uv) (pairTriple wz) then
            (p n : ℝ) ^ #(pairTriple uv ∪ pairTriple wz)
          else 0) =
          ∑ uv ∈ T n, ∑ wz ∈ T n,
            if wz ≠ uv ∧ ¬ Disjoint (pairTriple uv) (pairTriple wz) then
              (p n : ℝ) ^ 5
            else 0 := by
        refine Finset.sum_congr rfl fun uv huv ↦ Finset.sum_congr rfl fun wz hwz ↦ ?_
        split_ifs with hcond
        · rw [(card_union_pairTriple_eq_five_and_cases hM huv hwz hcond.1 hcond.2).1]
        · rfl
      have hsum_eq : (∑ uv ∈ T n, ∑ wz ∈ T n,
          if wz ≠ uv ∧ ¬ Disjoint (pairTriple uv) (pairTriple wz) then
            (p n : ℝ) ^ #(pairTriple uv ∪ pairTriple wz)
          else 0) = (#Overlap : ℝ) * (p n : ℝ) ^ 5 := by
        rw [hcongr, ← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right hover (pow_nonneg (p n).2.1 5)
    have hp5_eq : (p n : ℝ) ^ (5 : ℕ) =
        (n : ℝ) ^ (-(5 / K)) * (Real.log (n : ℝ)) ^ (-(5 / 6 : ℝ)) := by
      rw [heq, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_mul hlog_pos.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    have hlog_le1 : (Real.log (n : ℝ)) ^ (-(5 / 6 : ℝ)) ≤ 1 := by
      calc
        (Real.log (n : ℝ)) ^ (-(5 / 6 : ℝ)) ≤ (Real.log (n : ℝ)) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
        _ = 1 := Real.rpow_zero _
    have hn_cancel5 : (n : ℝ) ^ (5 / K) * (n : ℝ) ^ (-(5 / K)) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    have hn_cancel3 : (n : ℝ) ^ (3 / K) * (n : ℝ) ^ (-(5 / K)) = (n : ℝ) ^ (-(2 / K)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    refine le_trans ?_ (hsum_le.trans ?_)
    · refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      by_cases h : j ≠ i ∧ ¬ Disjoint (pairTriple i) (pairTriple j) <;> simp [h]
    · rw [hp5_eq]
      calc
        (16 * (n : ℝ) ^ (5 / K) + (n : ℝ) ^ (3 / K) * (maxDivisors n : ℝ) ^ 2) *
            ((n : ℝ) ^ (-(5 / K)) * (Real.log (n : ℝ)) ^ (-(5 / 6 : ℝ)))
            = 16 * ((n : ℝ) ^ (5 / K) * (n : ℝ) ^ (-(5 / K))) *
                (Real.log (n : ℝ)) ^ (-(5 / 6 : ℝ)) +
              ((n : ℝ) ^ (3 / K) * (n : ℝ) ^ (-(5 / K))) * (maxDivisors n : ℝ) ^ 2 *
                (Real.log (n : ℝ)) ^ (-(5 / 6 : ℝ)) := by ring
        _ = 16 * (Real.log (n : ℝ)) ^ (-(5 / 6 : ℝ)) +
            ((n : ℝ) ^ (-(2 / K)) * (maxDivisors n : ℝ) ^ 2) *
              (Real.log (n : ℝ)) ^ (-(5 / 6 : ℝ)) := by
          rw [hn_cancel5, mul_one, hn_cancel3]
        _ ≤ 16 * (Real.log (n : ℝ)) ^ (-(5 / 6 : ℝ)) +
            ((n : ℝ) ^ (-(2 / K)) * (maxDivisors n : ℝ) ^ 2) * 1 := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_le1 (by positivity))
        _ = 16 * (Real.log (n : ℝ)) ^ (-(5 / 6 : ℝ)) +
            (n : ℝ) ^ (-(2 / K)) * (maxDivisors n : ℝ) ^ 2 := by rw [mul_one]
  have hBad_zero : Tendsto (fun n : ℕ ↦ (setBer(u n, p n)).real (Bad n)) atTop (𝓝 0) := by
    have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp
        (-jansonMean (u n) (p n) (T n) pairTriple +
          jansonDelta (u n) (p n) (T n) pairTriple / 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hhalf_le1 : ∀ᶠ n : ℕ in atTop, jansonDelta (u n) (p n) (T n) pairTriple / 2 ≤ 1 :=
        ((hΔ_zero.div_const 2).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) / 2 < 1))).mono
          fun _ h ↦ h.le
      have hneg_add1 : Tendsto
          (fun n : ℕ ↦ -jansonMean (u n) (p n) (T n) pairTriple + 1) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp hμ_atTop).atBot_add tendsto_const_nhds
      refine tendsto_atBot_mono' atTop ?_ hneg_add1
      filter_upwards [hhalf_le1] with n hle
      linarith
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hexp_zero
    exact Eventually.of_forall fun n ↦ janson_exp_sub_half_delta_le (u n) (p n) (T n) pairTriple
  have hGood_one : Tendsto (fun n : ℕ ↦ (setBer(u n, p n)).real ((Bad n)ᶜ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (setBer(u n, p n)).real (Bad n)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hBad_zero
    refine h1.congr fun n ↦ ?_
    have hmeas : MeasurableSet (Bad n) :=
      (T n).measurableSet_biInter fun ab _ ↦ (measurableSet_subset_finset (pairTriple ab)).compl
    exact (probReal_compl_eq_one_sub hmeas).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hGood_one tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  refine Eventually.of_forall fun n ↦ measureReal_mono fun S hS ↦ ?_
  simp only [Bad, Set.mem_compl_iff, Set.mem_iInter] at hS
  push Not at hS
  obtain ⟨ab, hab, hsubS⟩ := hS
  rw [Set.mem_ofPred_eq] at hsubS
  obtain ⟨_, hab_lt, _, hab_le_n, _, _, _, _, _, _⟩ := mem_block12Pairs_props hM hab
  obtain ⟨hα1, hβ1, hγ2⟩ := blockIndex_of_mem_block12Pairs hM hab
  refine ⟨ab.1, hsubS (by simp [pairTriple]), ab.2, hsubS (by simp [pairTriple]), hab_lt,
    hsubS (by simp [pairTriple]), hab_le_n, hα1, hβ1, hγ2⟩

/-- For any `M ≥ 2` and any coloring `ψ : ℕ → Fin r` assigning the same color to `1` and `2`
(`ψ 1 = ψ 2`), under `p = blockCounterexampleProb M` (where `p(n) = o(n^{-1/(M+1)})`), the pullback
logarithmic-block coloring `x ↦ ψ (blockIndex n M x)` asymptotically almost surely produces a
non-degenerate monochromatic product `a * b = d` inside `[n]_{p(n)}`. -/
theorem tendsto_one_monochromatic_product_blockColoring {r M : ℕ} (hM : 2 ≤ M)
    (ψ : ℕ → Fin r) (hψ12 : ψ 1 = ψ 2) :
    Tendsto
      (fun n : ℕ ↦
        (setBer((Finset.Icc 1 n : Set ℕ), blockCounterexampleProb M n)).real
          {S : Set ℕ |
            ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S,
              a ≠ b ∧ a * b = d ∧
              ψ (blockIndex n M a) = ψ (blockIndex n M b) ∧
              ψ (blockIndex n M b) = ψ (blockIndex n M d)})
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_one_exists_block1_product_in_block2 hM) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  refine Eventually.of_forall fun n ↦ measureReal_mono ?_
  rintro S ⟨a, haS, b, hbS, hab_lt, habS, _, hα1, hβ1, hγ2⟩
  refine ⟨a, haS, b, hbS, a * b, habS, hab_lt.ne, rfl, ?_, ?_⟩
  · rw [hα1, hβ1]
  · rw [hβ1, hγ2, hψ12]

/-- Sharpness of the `(log n)^{-1/3}` factor for the `18`-block `3`-coloring `color18`:
`blockCounterexampleProb 18` satisfies `p(n) = o(n^{-1/19})`, yet under
`x ↦ color18 (blockIndex n 18 x)`, `[n]_{p(n)}` asymptotically almost surely contains a
non-degenerate monochromatic product `a * b = d`. -/
theorem tendsto_one_monochromatic_product_color18 :
    ((fun n : ℕ ↦ (blockCounterexampleProb 18 n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 19 : ℝ))) ∧
    Tendsto
      (fun n : ℕ ↦
        (setBer((Finset.Icc 1 n : Set ℕ), blockCounterexampleProb 18 n)).real
          {S : Set ℕ |
            ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S,
              a ≠ b ∧ a * b = d ∧
              color18 (blockIndex n 18 a) = color18 (blockIndex n 18 b) ∧
              color18 (blockIndex n 18 b) = color18 (blockIndex n 18 d)})
      atTop (𝓝 1) :=
  ⟨by simpa using blockCounterexampleProb_isLittleO 18,
    tendsto_one_monochromatic_product_blockColoring (by decide) color18
      (by simp [color18_def, color18List_def])⟩

/-- Sharpness of the `(log n)^{-1/3}` factor for the `54`-block `4`-coloring `color54`:
`blockCounterexampleProb 54` satisfies `p(n) = o(n^{-1/55})`, yet under
`x ↦ color54 (blockIndex n 54 x)`, `[n]_{p(n)}` asymptotically almost surely contains a
non-degenerate monochromatic product `a * b = d`. -/
theorem tendsto_one_monochromatic_product_color54 :
    ((fun n : ℕ ↦ (blockCounterexampleProb 54 n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 55 : ℝ))) ∧
    Tendsto
      (fun n : ℕ ↦
        (setBer((Finset.Icc 1 n : Set ℕ), blockCounterexampleProb 54 n)).real
          {S : Set ℕ |
            ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S,
              a ≠ b ∧ a * b = d ∧
              color54 (blockIndex n 54 a) = color54 (blockIndex n 54 b) ∧
              color54 (blockIndex n 54 b) = color54 (blockIndex n 54 d)})
      atTop (𝓝 1) :=
  ⟨by simpa using blockCounterexampleProb_isLittleO 54,
    tendsto_one_monochromatic_product_blockColoring (by decide) color54
      (by simp [color54_def, color54List_def])⟩

end BlockColoringSharpness

end Papers.arxiv_2512_04916
