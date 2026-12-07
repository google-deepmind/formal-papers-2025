module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rina Foygel Barber, Ashwin Pananjady,
   "Predictive inference for time series: why is split conformal effective despite temporal
   dependence?", arXiv:2510.02471 (v2), https://arxiv.org/abs/2510.02471. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Finite-Sample Empirical Quantiles and Stability Under Deletion

This module formalizes the finite-sample empirical quantile `\mathrm{Quantile}_b(v)` on
`\mathrm{EReal}` (with conventions `-\infty` for `b \le 0` and `+\infty` for `b > 1`), together
with the order-statistic characterization, leave-one-out calibration equivalence, subvector
deletion stability, empirical CDF bounds, and measurability used in Barber and Pananjady
(`arXiv:2510.02471v2`, Section 1.1 footnote 2 and Appendix A.1, A.3, A.4).

## Main declarations

* `Papers.«arxiv-2510.02471».finQuantile`: the empirical `b`-quantile `\mathrm{Quantile}_b(v)`
  of a finite vector `v : \mathrm{Fin}\, m \to \mathbb{R}`, taking values in `\mathrm{EReal}`.
* `Papers.«arxiv-2510.02471».le_finQuantile_iff`: exact equivalence
  `(x : \mathrm{EReal}) \le \mathrm{finQuantile}\, v\, b \iff`
  `\#\{i \mid v_i < x\} < \lceil b m \rceil_+`.
* `Papers.«arxiv-2510.02471».le_finQuantile_cal_iff`: leave-one-out calibration quantile
  equivalence at level `(1 - \alpha)(1 + 1/m)` versus `(1 - \alpha)`.
* `Papers.«arxiv-2510.02471».finQuantile_subvec_le`,
  `Papers.«arxiv-2510.02471».finQuantile_subvec_ge`: quantile stability under subvector deletion.
* `Papers.«arxiv-2510.02471».empCdf_finQuantile_ge`,
  `Papers.«arxiv-2510.02471».empCdf_finQuantile_le_of_injective`: empirical CDF lower and upper
  bounds at the `(1 - a)`-quantile.
* `Papers.«arxiv-2510.02471».measurableSet_le_finQuantile`: measurability of quantile threshold
  events.

## Source correspondence

* Footnote 2 (`main1.tex` line 122) & `Appendix A.1` (`main1.tex` line 461): `finQuantile`.
* `Appendix A.1` (`main1.tex` lines 439-441): `le_finQuantile_cal_iff`.
* `Appendix A.1` (`main1.tex` line 456): `empCdf_finQuantile_ge`.
* `Appendix A.1` (`main1.tex` line 460) & `Appendix A.4` (`main1.tex` line 544):
  `finQuantile_subvec_le`, `finQuantile_subvec_ge`.
* `Appendix A.3` (`main1.tex` line 532): `empCdf_finQuantile_le_of_injective`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2510_02471

/-- Empirical `b`-quantile `\mathrm{Quantile}_b(v)` of a finite vector `v : \mathrm{Fin}\, m \to
\mathbb{R}`, taking values in `\mathrm{EReal}`: equal to `-\infty` (`\bot`) when `b \le 0`, to
`+\infty` (`\top`) when `1 < b` (or `m = 0` and `0 < b`), and to the `\lceil b m \rceil`-th
order statistic `v_{(\lceil b m \rceil)}` when `0 < b \le 1` and `m \ge 1`. -/
noncomputable def finQuantile {m : ℕ} (v : Fin m → ℝ) (b : ℝ) : EReal :=
  if hb0 : b ≤ 0 then ⊥
  else if hb1 : 1 < b then ⊤
  else if hm : m = 0 then ⊤
  else
    let k := Nat.ceil (b * (m : ℝ))
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
      have hb_pos : 0 < b := lt_of_not_ge hb0
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      exact (Nat.ceil_pos.mpr (mul_pos hb_pos hm_pos)).ne')
    have hkm : k ≤ m := by
      have hb_le : b ≤ 1 := le_of_not_gt hb1
      have hmul : b * (m : ℝ) ≤ (m : ℝ) := by nlinarith
      exact Nat.ceil_le.mpr hmul
    ((v (Tuple.sort v ⟨k - 1, by omega⟩) : ℝ) : EReal)

private lemma card_filter_sort_lt {m : ℕ} (v : Fin m → ℝ) (x : ℝ) :
    (Finset.univ.filter fun j : Fin m ↦ (v ∘ Tuple.sort v) j < x).card =
      (Finset.univ.filter fun i : Fin m ↦ v i < x).card := by
  refine Finset.card_bij (fun j _ ↦ Tuple.sort v j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    exact hj
  · intro a _ b _ h
    exact (Tuple.sort v).injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨(Tuple.sort v).symm i, ?_, (Tuple.sort v).apply_symm_apply i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply]
    exact hi

/-- Exact order-statistic counting characterization of `finQuantile`: for any nonempty vector
`v : \mathrm{Fin}\, m \to \mathbb{R}` (`m \ge 1`), any level `b \in \mathbb{R}`, and any threshold
`x \in \mathbb{R}`, `(x : \mathrm{EReal}) \le \mathrm{finQuantile}\, v\, b` holds if and only if
strictly fewer than `\lceil b m \rceil_+` entries of `v` are strictly less than `x`. -/
theorem le_finQuantile_iff {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℝ) (b x : ℝ) :
    (x : EReal) ≤ finQuantile v b ↔
      (Finset.univ.filter fun i : Fin m ↦ v i < x).card < Nat.ceil (b * (m : ℝ)) := by
  unfold finQuantile
  split_ifs with hb0 hb1 hm0
  · have hbm : b * (m : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb0 (Nat.cast_nonneg m)
    have hceil : Nat.ceil (b * (m : ℝ)) = 0 := Nat.ceil_eq_zero.mpr hbm
    simp [hceil]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlt : (m : ℝ) < b * (m : ℝ) := by nlinarith
    have hceil_gt : m < Nat.ceil (b * (m : ℝ)) := Nat.lt_ceil.mpr hlt
    have hcard_le : (Finset.univ.filter fun i : Fin m ↦ v i < x).card ≤ m := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ v i < x)
    simp [lt_of_le_of_lt hcard_le hceil_gt]
  · omega
  · set k := Nat.ceil (b * (m : ℝ))
    have hb_pos : 0 < b := lt_of_not_ge hb0
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hb_pos hm_pos)).ne'
    have hkm : k ≤ m := Nat.ceil_le.mpr (by have := le_of_not_gt hb1; nlinarith)
    let idx : Fin m := ⟨k - 1, by omega⟩
    have h_iff := Tuple.lt_card_lt_iff_apply_lt_of_monotone (Tuple.monotone_sort v)
      (j := idx) (a := x)
    rw [EReal.coe_le_coe_iff, ← card_filter_sort_lt v x]
    change x ≤ (v ∘ Tuple.sort v) idx ↔ _
    rw [← not_lt, ← h_iff]
    change ¬ (idx.1 < (Finset.univ.filter fun j : Fin m ↦ (v ∘ Tuple.sort v) j < x).card) ↔ _
    dsimp only [idx]
    omega

private lemma ereal_le_of_forall_coe_le (q₁ q₂ : EReal)
    (h : ∀ x : ℝ, (x : EReal) ≤ q₁ → (x : EReal) ≤ q₂) :
    q₁ ≤ q₂ := by
  cases q₁ using EReal.rec with
  | bot => exact bot_le
  | coe y =>
    cases q₂ using EReal.rec with
    | bot =>
      have hy := h y le_rfl
      exact absurd hy (by simp)
    | coe z =>
      exact EReal.coe_le_coe_iff.mpr (EReal.coe_le_coe_iff.mp (h y le_rfl))
    | top => exact le_top
  | top =>
    cases q₂ using EReal.rec with
    | bot =>
      have h0 := h 0 le_top
      exact absurd h0 (by simp)
    | coe z =>
      have h1 := h (z + 1) le_top
      have hle : z + 1 ≤ z := EReal.coe_le_coe_iff.mp h1
      linarith
    | top => exact le_top

/-- Monotonicity of `finQuantile` with respect to the quantile level `b`. -/
theorem finQuantile_mono_level {m : ℕ} (v : Fin m → ℝ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    finQuantile v b₁ ≤ finQuantile v b₂ := by
  by_cases hm : m = 0
  · subst hm
    unfold finQuantile
    split_ifs with h1 h2 h3 h4 h5 h6
    all_goals first | exact le_rfl | exact bot_le | exact le_top | exact absurd rfl ‹_› | linarith
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    refine ereal_le_of_forall_coe_le _ _ fun x hx ↦ ?_
    rw [le_finQuantile_iff hm1] at hx ⊢
    exact lt_of_lt_of_le hx (Nat.ceil_mono (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m)))

/-- Leave-one-out calibration quantile equivalence: for any calibration vector `v_cal` of length
`m` and full vector `v_full` of length `m + 1` extending `v_cal` with last entry `x`,
`x \le \mathrm{finQuantile}\, v_{\mathrm{cal}}\, ((1 - \alpha)(1 + 1/m))` holds if and only if
`x \le \mathrm{finQuantile}\, v_{\mathrm{full}}\, (1 - \alpha)`. -/
theorem le_finQuantile_cal_iff {m : ℕ} (v_cal : Fin m → ℝ) (v_full : Fin (m + 1) → ℝ) (x α : ℝ)
    (h_init : ∀ i : Fin m, v_full ⟨i.1, by omega⟩ = v_cal i)
    (h_last : v_full ⟨m, by omega⟩ = x) :
    (x : EReal) ≤ finQuantile v_cal ((1 - α) * (1 + 1 / (m : ℝ))) ↔
      (x : EReal) ≤ finQuantile v_full (1 - α) := by
  have hcard :
      (Finset.univ.filter fun i : Fin (m + 1) ↦ v_full i < x).card =
        (Finset.univ.filter fun i : Fin m ↦ v_cal i < x).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, ?_⟩) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hge
      have heq : i = ⟨m, by omega⟩ := by ext; dsimp; omega
      rw [heq, h_last] at hi
      exact lt_irrefl x hi
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← h_init ⟨i.1, _⟩]
      exact hi
    · intro a _ b _ h
      ext
      exact Fin.mk.inj h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, by omega⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_init]
      exact hj
  by_cases hm : m = 0
  · subst hm
    have hcard0 : (Finset.univ.filter fun i : Fin (0 + 1) ↦ v_full i < x).card = 0 := by
      rw [hcard]
      simp
    rw [le_finQuantile_iff (m := 0 + 1) (by omega), hcard0]
    simp only [Nat.cast_zero, div_zero, add_zero, zero_add, Nat.cast_one, mul_one, finQuantile,
      ↓reduceDIte]
    split_ifs with h1 h2
    · have hceil : Nat.ceil (1 - α) = 0 := Nat.ceil_eq_zero.mpr h1
      simp [hceil]
    · have hpos : 0 < 1 - α := lt_of_not_ge h1
      exact ⟨fun _ ↦ Nat.ceil_pos.mpr hpos, fun _ ↦ le_top⟩
    · have hpos : 0 < 1 - α := lt_of_not_ge h1
      exact ⟨fun _ ↦ Nat.ceil_pos.mpr hpos, fun _ ↦ le_top⟩
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    rw [le_finQuantile_iff hm1, le_finQuantile_iff (by omega), hcard]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hmul :
        ((1 - α) * (1 + 1 / (m : ℝ))) * (m : ℝ) = (1 - α) * ((m + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hm_ne]
    rw [hmul]

private lemma card_filter_lt_le_of_injective {r m : ℕ} {v : Fin m → ℝ} {w : Fin r → ℝ}
    (ι : Fin r → Fin m) (hι : Function.Injective ι) (hw : ∀ j, w j = v (ι j)) (x : ℝ) :
    (Finset.univ.filter fun j : Fin r ↦ w j < x).card ≤
      (Finset.univ.filter fun i : Fin m ↦ v i < x).card := by
  refine Finset.card_le_card_of_injOn ι ?_ hι.injOn
  intro j hj
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  rw [← hw j]
  exact hj

private lemma card_filter_lt_le_add_sub_of_injective {r m : ℕ}
    {v : Fin m → ℝ} {w : Fin r → ℝ} (ι : Fin r → Fin m) (hι : Function.Injective ι)
    (hw : ∀ j, w j = v (ι j)) (x : ℝ) :
    (Finset.univ.filter fun i : Fin m ↦ v i < x).card ≤
      (Finset.univ.filter fun j : Fin r ↦ w j < x).card + (m - r) := by
  have hsub :
      (Finset.univ.filter fun i : Fin m ↦ v i < x) ⊆
        (Finset.univ.filter fun j : Fin r ↦ w j < x).image ι ∪
          (Finset.univ \ Finset.univ.image ι) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases himg : i ∈ Finset.univ.image ι
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp himg
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw j]
      exact hi
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, himg⟩)
  have hcard_img :
      ((Finset.univ.filter fun j : Fin r ↦ w j < x).image ι).card =
        (Finset.univ.filter fun j : Fin r ↦ w j < x).card :=
    Finset.card_image_of_injective _ hι
  have hcard_compl : (Finset.univ \ Finset.univ.image ι).card = m - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
  calc (Finset.univ.filter fun i : Fin m ↦ v i < x).card
    _ ≤ ((Finset.univ.filter fun j : Fin r ↦ w j < x).image ι ∪
          (Finset.univ \ Finset.univ.image ι)).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ.filter fun j : Fin r ↦ w j < x).image ι).card +
          (Finset.univ \ Finset.univ.image ι).card := Finset.card_union_le _ _
    _ = (Finset.univ.filter fun j : Fin r ↦ w j < x).card + (m - r) := by
        rw [hcard_img, hcard_compl]

/-- Subvector deletion upper bound on `finQuantile`: if `w : \mathrm{Fin}\, r \to \mathbb{R}` is
an injective subvector of `v : \mathrm{Fin}\, m \to \mathbb{R}` (`1 \le r \le m`), then
`\mathrm{finQuantile}\, w\, (1 - a) \le \mathrm{finQuantile}\, v\, (1 - a \cdot \frac{r}{m})`. -/
theorem finQuantile_subvec_le {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    {v : Fin m → ℝ} {w : Fin r → ℝ} (ι : Fin r → Fin m) (hι : Function.Injective ι)
    (hw : ∀ j, w j = v (ι j)) (a : ℝ) :
    finQuantile w (1 - a) ≤ finQuantile v (1 - a * ((r : ℝ) / (m : ℝ))) := by
  by_cases ha : 1 < a
  · unfold finQuantile
    rw [dite_eq_left (by linarith)]
    exact bot_le
  · have ha_le : a ≤ 1 := le_of_not_gt ha
    have hm1 : 1 ≤ m := hr.trans hrm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ereal_le_of_forall_coe_le _ _ fun x hx ↦ ?_
    rw [le_finQuantile_iff hr] at hx
    rw [le_finQuantile_iff hm1]
    have hcard := card_filter_lt_le_add_sub_of_injective ι hι hw x
    have h_nonneg : 0 ≤ (1 - a) * (r : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg r)
    have h_ceil_add :
        Nat.ceil ((1 - a) * (r : ℝ)) + (m - r) =
          Nat.ceil ((1 - a) * (r : ℝ) + ((m - r : ℕ) : ℝ)) :=
      (Nat.ceil_add_natCast h_nonneg (m - r)).symm
    have h_alg :
        (1 - a) * (r : ℝ) + ((m - r : ℕ) : ℝ) =
          (1 - a * ((r : ℝ) / (m : ℝ))) * (m : ℝ) := by
      rw [Nat.cast_sub hrm]
      field_simp [hm_ne]
      ring
    rw [h_alg] at h_ceil_add
    omega

/-- Subvector deletion lower bound on `finQuantile`: if `w : \mathrm{Fin}\, r \to \mathbb{R}` is
an injective subvector of `v : \mathrm{Fin}\, m \to \mathbb{R}` (`1 \le r \le m`), then
`\mathrm{finQuantile}\, v\, ((1 - a) \cdot \frac{r}{m}) \le \mathrm{finQuantile}\, w\, (1 - a)`. -/
theorem finQuantile_subvec_ge {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    {v : Fin m → ℝ} {w : Fin r → ℝ} (ι : Fin r → Fin m) (hι : Function.Injective ι)
    (hw : ∀ j, w j = v (ι j)) (a : ℝ) :
    finQuantile v ((1 - a) * ((r : ℝ) / (m : ℝ))) ≤ finQuantile w (1 - a) := by
  have hm1 : 1 ≤ m := hr.trans hrm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ereal_le_of_forall_coe_le _ _ fun x hx ↦ ?_
  rw [le_finQuantile_iff hm1] at hx
  rw [le_finQuantile_iff hr]
  have hcard := card_filter_lt_le_of_injective ι hι hw x
  have h_alg :
      ((1 - a) * ((r : ℝ) / (m : ℝ))) * (m : ℝ) = (1 - a) * (r : ℝ) := by
    field_simp [hm_ne]
  rw [h_alg] at hx
  exact lt_of_le_of_lt hcard hx

/-- Empirical CDF lower bound at the `(1 - a)`-quantile: for any `w : \mathrm{Fin}\, m \to
\mathbb{R}` (`m \ge 1`) and `a \ge 0`, at least a `1 - a` fraction of entries of `w` are at most
`\mathrm{finQuantile}\, w\, (1 - a)`. -/
theorem empCdf_finQuantile_ge {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    1 - a ≤
      (1 / (m : ℝ)) *
        ∑ i : Fin m, if (w i : EReal) ≤ finQuantile w (1 - a) then (1 : ℝ) else 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases ha1 : 1 ≤ a
  · have hnonneg :
        0 ≤ (1 / (m : ℝ)) *
          ∑ i : Fin m, if (w i : EReal) ≤ finQuantile w (1 - a) then (1 : ℝ) else 0 := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      split_ifs <;> norm_num
    linarith
  · have ha_lt : a < 1 := lt_of_not_ge ha1
    set k := Nat.ceil ((1 - a) * (m : ℝ))
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (mul_pos (by linarith) hm_pos)).ne'
    have hkm : k ≤ m := Nat.ceil_le.mpr (by nlinarith)
    have hq : finQuantile w (1 - a) = ((w (Tuple.sort w ⟨k - 1, by omega⟩) : ℝ) : EReal) := by
      unfold finQuantile
      rw [dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (by omega)]
    let S_idx := Finset.univ.filter fun i : Fin m ↦ (w i : EReal) ≤ finQuantile w (1 - a)
    have hsum_eq :
        (∑ i : Fin m, if (w i : EReal) ≤ finQuantile w (1 - a) then (1 : ℝ) else 0) =
          (S_idx.card : ℝ) := by
      simp [S_idx]
    have hcard_ge : k ≤ S_idx.card := by
      let f : Fin k → Fin m := fun j ↦ Tuple.sort w ⟨j.1, by omega⟩
      have hf_inj : Function.Injective f := by
        intro x y h
        have h' := (Tuple.sort w).injective h
        ext
        exact Fin.mk.inj h'
      have hf_mem : ∀ j ∈ (Finset.univ : Finset (Fin k)), f j ∈ S_idx := by
        intro j _
        simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and, hq, EReal.coe_le_coe_iff]
        have hle : (⟨j.1, by omega⟩ : Fin m) ≤ ⟨k - 1, by omega⟩ := by
          simp only [Fin.le_iff_val_le_val]
          omega
        exact Tuple.monotone_sort w hle
      have hle_card := Finset.card_le_card_of_injOn f hf_mem hf_inj.injOn
      simpa using hle_card
    rw [hsum_eq]
    have hk_real : (1 - a) * (m : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have hcard_real : (k : ℝ) ≤ (S_idx.card : ℝ) := Nat.cast_le.mpr hcard_ge
    calc 1 - a
      _ = (1 / (m : ℝ)) * ((1 - a) * (m : ℝ)) := by field_simp [hm_pos.ne']
      _ ≤ (1 / (m : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_left hk_real (by positivity)
      _ ≤ (1 / (m : ℝ)) * (S_idx.card : ℝ) := mul_le_mul_of_nonneg_left hcard_real (by positivity)

/-- Empirical CDF upper bound at the `(1 - a)`-quantile when the entries of `w` are distinct:
for any injective `w : \mathrm{Fin}\, m \to \mathbb{R}` (`m \ge 1`) and `a \le 1`, at most
`\lceil (1 - a) m \rceil_+ / m` of the entries of `w` are at most
`\mathrm{finQuantile}\, w\, (1 - a)`. -/
theorem empCdf_finQuantile_le_of_injective {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ)
    (hw : Function.Injective w) {a : ℝ} (ha : a ≤ 1) :
    (1 / (m : ℝ)) *
        (∑ i : Fin m, if (w i : EReal) ≤ finQuantile w (1 - a) then (1 : ℝ) else 0) ≤
      (Nat.ceil ((1 - a) * (m : ℝ)) : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let S_idx := Finset.univ.filter fun i : Fin m ↦ (w i : EReal) ≤ finQuantile w (1 - a)
  have hsum_eq :
      (∑ i : Fin m, if (w i : EReal) ≤ finQuantile w (1 - a) then (1 : ℝ) else 0) =
        (S_idx.card : ℝ) := by
    simp [S_idx]
  rw [hsum_eq]
  by_cases ha1 : a = 1
  · subst ha1
    have hq : finQuantile w 0 = ⊥ := by
      unfold finQuantile
      rw [dite_eq_left (by norm_num)]
    have hcard0 : S_idx.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      simp [hq]
    simp [hcard0]
  · have ha_lt : a < 1 := lt_of_le_of_ne ha ha1
    by_cases ha0 : a < 0
    · have hgt1 : 1 < 1 - a := by linarith
      have hm_lt : (m : ℝ) < (1 - a) * (m : ℝ) := by nlinarith
      have hceil_gt : (m : ℝ) < (Nat.ceil ((1 - a) * (m : ℝ)) : ℝ) :=
        Nat.cast_lt.mpr (Nat.lt_ceil.mpr hm_lt)
      have hcard_le : (S_idx.card : ℝ) ≤ (m : ℝ) :=
        Nat.cast_le.mpr (by simpa using Finset.card_le_univ S_idx)
      calc (1 / (m : ℝ)) * (S_idx.card : ℝ)
        _ ≤ (1 / (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_left hcard_le (by positivity)
        _ = (m : ℝ) / (m : ℝ) := by ring
        _ ≤ (Nat.ceil ((1 - a) * (m : ℝ)) : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right hceil_gt.le hm_pos.le
    · have ha_nonneg : 0 ≤ a := le_of_not_gt ha0
      set k := Nat.ceil ((1 - a) * (m : ℝ))
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr (mul_pos (by linarith) hm_pos)).ne'
      have hkm : k ≤ m := Nat.ceil_le.mpr (by nlinarith)
      have hq : finQuantile w (1 - a) = ((w (Tuple.sort w ⟨k - 1, by omega⟩) : ℝ) : EReal) := by
        unfold finQuantile
        rw [dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (by omega)]
      have hstrict : StrictMono (w ∘ Tuple.sort w) :=
        (Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective)
      have hcard_le : S_idx.card ≤ k := by
        let g : Fin m → Fin k := fun i ↦
          if hi : i ∈ S_idx then
            have hle : ((Tuple.sort w).symm i).1 ≤ k - 1 := by
              simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and, hq,
                EReal.coe_le_coe_iff] at hi
              have hi' : (w ∘ Tuple.sort w) ((Tuple.sort w).symm i) ≤
                  (w ∘ Tuple.sort w) ⟨k - 1, by omega⟩ := by
                simpa [Function.comp_apply] using hi
              exact Fin.le_iff_val_le_val.mp (hstrict.le_iff_le.mp hi')
            ⟨((Tuple.sort w).symm i).1, by omega⟩
          else ⟨0, by omega⟩
        have hg_inj : Set.InjOn g S_idx := by
          intro x hx y hy hxy
          dsimp only [g] at hxy
          rw [dite_eq_left (Finset.mem_coe.mp hx), dite_eq_left (Finset.mem_coe.mp hy)] at hxy
          have hval : ((Tuple.sort w).symm x).1 = ((Tuple.sort w).symm y).1 := Fin.mk.inj hxy
          exact (Tuple.sort w).symm.injective (Fin.ext hval)
        have hle := Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hg_inj
        simpa using hle
      have hcard_real : (S_idx.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hcard_le
      calc (1 / (m : ℝ)) * (S_idx.card : ℝ)
        _ ≤ (1 / (m : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_left hcard_real (by positivity)
        _ = (k : ℝ) / (m : ℝ) := by ring

/-- Measurability of quantile threshold events `\{\omega \mid (x(\omega) : \mathrm{EReal}) \le
\mathrm{finQuantile}\, (V(\omega))\, b\}` for measurable `x : \Omega \to \mathbb{R}` and
`V : \Omega \to \mathrm{Fin}\, m \to \mathbb{R}` (`m \ge 1`). -/
theorem measurableSet_le_finQuantile {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → ℝ} (hx : Measurable x) {V : Ω → Fin m → ℝ} (hV : Measurable V) (b : ℝ) :
    MeasurableSet {ω : Ω | (x ω : EReal) ≤ finQuantile (V ω) b} := by
  have heq :
      {ω : Ω | (x ω : EReal) ≤ finQuantile (V ω) b} =
        {ω : Ω | (∑ i : Fin m, if V ω i < x ω then (1 : ℕ) else 0) < Nat.ceil (b * (m : ℝ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, le_finQuantile_iff hm]
    have hsum :
        (Finset.univ.filter fun i : Fin m ↦ V ω i < x ω).card =
          ∑ i : Fin m, if V ω i < x ω then (1 : ℕ) else 0 := by
      simp
    rw [hsum]
  rw [heq]
  have hmeas_sum : Measurable (fun ω : Ω ↦ ∑ i : Fin m, if V ω i < x ω then (1 : ℕ) else 0) := by
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    have hi_meas : Measurable (fun ω : Ω ↦ V ω i) := (measurable_pi_apply i).comp hV
    exact Measurable.ite (measurableSet_lt hi_meas hx) measurable_const measurable_const
  exact measurableSet_lt hmeas_sum measurable_const

end Papers.arxiv_2510_02471
