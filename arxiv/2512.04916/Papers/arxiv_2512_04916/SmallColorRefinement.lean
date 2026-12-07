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

public import Papers.arxiv_2512_04916.MoreColors

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Small-Color Refinements via Nearly Double-Sum-Free Colorings

This module formalizes the small-color `(0)`-improvements (`r ∈ {3, 4}`) for the `r`-product-Schur
property of binomial random subsets `[n]_p` from *Monochromatic products in random integer sets*
(`arXiv:2512.04916v2`), proved under standard Lean axioms:

1. **Nearly double-sum-free colorings (`IsNearlyDoubleSumFree`)**: allowing `1 + 1 = 2` as the sole
   monochromatic sum or shifted sum in `{1, ..., M}` only permits monochromatic products inside
   `I_1 ∪ I_2 ⊆ {2, ..., ⌊n^{3/(M+1)}⌋}`. Because the number of products `a * b = d` in
   `{2, ..., m}` is `Θ(m log m)`, a union bound shows that `[n]_p` is asymptotically almost never
   `r`-product-Schur whenever `p = o(n^{-1/(M+1)} (log n)^{-1/3})` (and in particular whenever
   `p(n) ≤ n^{-1/(M+1) - ε}` for any `ε > 0`).
2. **Explicit `18`- and `54`-element colorings (`color18`, `color54`)**: verifying the explicit
   `3`-coloring `AABBBACCCACCCABBBA` of `{1, ..., 18}` and `4`-coloring
   `AABBBACCCACCCABBBADDDADDDABBBADDDADDDABBBACCCACCCABBBA` of `{1, ..., 54}` yields the improved
   `(0)`-bounds at exponents `-1/19` (`remark_rmrk_three`, `remark_rmrk_three_of_rpow_sub`) and
   `-1/55` (`remark_rmrk_four`, `remark_rmrk_four_of_rpow_sub`).

See `Papers.arxiv_2512_04916.BlockColoringSharpness` for the Janson-inequality counterexample
proving that omitting `(log n)^{-1/3}` makes Remark 4.2's `I_1`-`I_2` same-color block coloring
asymptotically almost surely produce monochromatic products.

## Main declarations

- **Nearly double-sum-free colorings and union bounds**: `IsNearlyDoubleSumFree`,
  `isNearlyDoubleSumFree_def`, `isNearlyDoubleSumFree_iff`,
  `not_isProductSchur_of_isNearlyDoubleSumFree`, `setBernoulli_real_exists_product_in_Icc_le`,
  `tendsto_setBernoulli_exists_product_in_Icc_zero`,
  `tendsto_isProductSchur_zero_of_isNearlyDoubleSumFree`.
- **Explicit colorings and `(0)`-bounds for `r ∈ {3, 4}`**: `color18List`, `color18`, `color18_def`,
  `isNearlyDoubleSumFree_color18`, `color54List`, `color54`, `color54_def`,
  `isNearlyDoubleSumFree_color54`, `forty_one_le_doubleSumSchurNumber_four`, `remark_rmrk_three`,
  `remark_rmrk_three_of_rpow_sub`, `remark_rmrk_four`, `remark_rmrk_four_of_rpow_sub`.

## Source correspondence

Formalizes Remark 4.2 (`\label{rmrk}`, `main.tex:295--297, 1187--1192`) of
`main.tex` (`arXiv:2512.04916v2`) under standard Lean axioms.

## Formalization Notes

- In `arXiv:2512.04916v2`, Section 1 (`main.tex:289`) writes `S'(3) = S(3) = 15`, and Remark 4.2
  (`\label{rmrk}`, `main.tex:1191`) writes parenthetically `(while S'(3) = 13)` and
  `(when S'(4) = 40)` in place of the maximum double-sum-free interval lengths `S'(r) - 1`. In fact
  `S(3) = S'(3) = 14` (`schurNumber_three`, `doubleSumSchurNumber_three` in `Defs.lean`) and
  `41 ≤ S'(4)` (`forty_one_le_doubleSumSchurNumber_four`, matching `S'(4) = 41` on `main.tex:294`).
- Section 1 (`main.tex:296--297`) and Remark 4.2 (`main.tex:1191`) state the improved `(0)`-bounds
  for `r ∈ {3, 4}` as `n^{-1/19}` and `n^{-1/55}` without a logarithmic factor (while
  `main.tex:1189` writes `[p^{-3+o(1)}]_p` for the union bound on `I_1 ∪ I_2`). `remark_rmrk_three`
  and `remark_rmrk_four` incorporate the sharp `(log n)^{-1/3}` factor; see
  `BlockColoringSharpness.lean` for the compiling Janson counterexample on Remark 4.2's block
  coloring when `(log n)^{-1/3}` is omitted.
-/

public section

namespace Papers.arxiv_2512_04916

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

/-! ### 1. Nearly double-sum-free colorings and small-color `(0)`-improvements -/

section SmallColorRefinement

/-- An `r`-coloring `c : ℕ → Fin r` is nearly double-sum-free on `{1, ..., M}` if every
monochromatic solution `x, y, z ∈ {1, ..., M}` to `x + y = z` or `x + y + 1 = z` is `(1, 1, 2)`. -/
def IsNearlyDoubleSumFree {r : ℕ} (c : ℕ → Fin r) (M : ℕ) : Prop :=
  ∀ x y z : ℕ,
    x ∈ Finset.Icc 1 M → y ∈ Finset.Icc 1 M → z ∈ Finset.Icc 1 M →
    (x + y = z ∨ x + y + 1 = z) → c x = c y → c y = c z →
    x = 1 ∧ y = 1 ∧ z = 2

/-- Definitional equality for `IsNearlyDoubleSumFree`. -/
theorem isNearlyDoubleSumFree_def {r : ℕ} (c : ℕ → Fin r) (M : ℕ) :
    IsNearlyDoubleSumFree c M =
      (∀ x y z : ℕ,
        x ∈ Finset.Icc 1 M → y ∈ Finset.Icc 1 M → z ∈ Finset.Icc 1 M →
        (x + y = z ∨ x + y + 1 = z) → c x = c y → c y = c z →
        x = 1 ∧ y = 1 ∧ z = 2) := by rfl

/-- Characterization of `IsNearlyDoubleSumFree`. -/
@[simp, grind =]
theorem isNearlyDoubleSumFree_iff {r : ℕ} {c : ℕ → Fin r} {M : ℕ} :
    IsNearlyDoubleSumFree c M ↔
      ∀ x y z : ℕ,
        x ∈ Finset.Icc 1 M → y ∈ Finset.Icc 1 M → z ∈ Finset.Icc 1 M →
        (x + y = z ∨ x + y + 1 = z) → c x = c y → c y = c z →
        x = 1 ∧ y = 1 ∧ z = 2 := Iff.rfl

/-- Deterministic refinement via a nearly double-sum-free `r`-coloring of `{1, ..., M}`: if
`S ⊆ {1, ..., n}` avoids `{1, ..., ⌊n^{1/(M+1)}⌋}` and contains no product `a * b = d` inside
`{2, ..., ⌊n^{3/(M+1)}⌋}`, then `S` is not `r`-product-Schur. -/
theorem not_isProductSchur_of_isNearlyDoubleSumFree {r M n : ℕ} (hr : 1 ≤ r) (hM : 2 ≤ M)
    {ψ : ℕ → Fin r} (hψ : IsNearlyDoubleSumFree ψ M) {S : Set ℕ}
    (hS_sub : S ⊆ (Finset.Icc 1 n : Set ℕ))
    (hS_disj :
      Disjoint ((Finset.Icc 1 ⌊(n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ))⌋₊ : Finset ℕ) : Set ℕ) S)
    (hS_noprod :
      ¬ ∃ a ∈ S ∩ (Finset.Icc 2 ⌊(n : ℝ) ^ (3 / ((M + 1 : ℕ) : ℝ))⌋₊ : Set ℕ),
        ∃ b ∈ S ∩ (Finset.Icc 2 ⌊(n : ℝ) ^ (3 / ((M + 1 : ℕ) : ℝ))⌋₊ : Set ℕ),
          a * b ∈ S ∩ (Finset.Icc 2 ⌊(n : ℝ) ^ (3 / ((M + 1 : ℕ) : ℝ))⌋₊ : Set ℕ)) :
    ¬ IsProductSchur S r := by
  have hM1 : 1 ≤ M := by omega
  by_cases hn2 : 2 ≤ n
  · intro hSchur
    obtain ⟨a, haS, b, hbS, d, hdS, hmul, hcab, hcbd⟩ :=
      (isProductSchur_iff.mp hSchur) (fun x ↦ ψ (blockIndex n M x))
    have mem_bounds : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n ∧ ¬ x ≤ ⌊(n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ))⌋₊ := by
      intro x hx
      obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp (hS_sub hx)
      refine ⟨hx1, hxn, fun hxle ↦ ?_⟩
      have hx_in :
          x ∈ ((Finset.Icc 1 ⌊(n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ))⌋₊ : Finset ℕ) : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hx1, hxle⟩)
      exact Set.disjoint_left.mp hS_disj hx_in hx
    obtain ⟨_, han, ha_gt⟩ := mem_bounds a haS
    obtain ⟨_, hbn, hb_gt⟩ := mem_bounds b hbS
    obtain ⟨_, hdn, hd_gt⟩ := mem_bounds d hdS
    obtain ⟨hα_mem, ha_low, ha_high⟩ := blockIndex_mem_and_bounds hM1 han ha_gt
    obtain ⟨hβ_mem, hb_low, hb_high⟩ := blockIndex_mem_and_bounds hM1 hbn hb_gt
    obtain ⟨hγ_mem, _, hd_high⟩ := blockIndex_mem_and_bounds hM1 hdn hd_gt
    have hsum := blockIndex_add_eq_or_add_one_eq hn2 hM1 han ha_gt hbn hb_gt
      hdn hd_gt hmul
    obtain ⟨hα1, hβ1, hγ2⟩ :=
      (isNearlyDoubleSumFree_iff.mp hψ) _ _ _ hα_mem hβ_mem hγ_mem hsum hcab hcbd
    have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := hn_gt_one.le
    have hK_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have h1_lt_rpow : (1 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) :=
      Real.one_lt_rpow hn_gt_one (div_pos one_pos hK_pos)
    have ha_ge2 : 2 ≤ a := by
      rw [hα1, Nat.cast_one] at ha_low
      have hgt : (1 : ℝ) < (a : ℝ) := h1_lt_rpow.trans ha_low
      have hgt_nat : 1 < a := by exact_mod_cast hgt
      omega
    have hb_ge2 : 2 ≤ b := by
      rw [hβ1, Nat.cast_one] at hb_low
      have hgt : (1 : ℝ) < (b : ℝ) := h1_lt_rpow.trans hb_low
      have hgt_nat : 1 < b := by exact_mod_cast hgt
      omega
    have hd_ge2 : 2 ≤ d := by
      rw [← hmul]
      nlinarith
    have ha_le3 : a ≤ ⌊(n : ℝ) ^ (3 / ((M + 1 : ℕ) : ℝ))⌋₊ := by
      rw [hα1] at ha_high
      refine Nat.le_floor (ha_high.trans (Real.rpow_le_rpow_of_exponent_le hn_ge_one ?_))
      exact div_le_div_of_nonneg_right (by norm_num) hK_pos.le
    have hb_le3 : b ≤ ⌊(n : ℝ) ^ (3 / ((M + 1 : ℕ) : ℝ))⌋₊ := by
      rw [hβ1] at hb_high
      refine Nat.le_floor (hb_high.trans (Real.rpow_le_rpow_of_exponent_le hn_ge_one ?_))
      exact div_le_div_of_nonneg_right (by norm_num) hK_pos.le
    have hd_le3 : d ≤ ⌊(n : ℝ) ^ (3 / ((M + 1 : ℕ) : ℝ))⌋₊ := by
      rw [hγ2] at hd_high
      exact Nat.le_floor (by simpa using hd_high)
    refine hS_noprod ⟨a, ⟨haS, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨ha_ge2, ha_le3⟩)⟩,
      b, ⟨hbS, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hb_ge2, hb_le3⟩)⟩, ?_⟩
    rw [hmul]
    exact ⟨hdS, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hd_ge2, hd_le3⟩)⟩
  · intro hSchur
    obtain ⟨a, haS, -, -, -, -, -, -, -⟩ :=
      (isProductSchur_iff.mp hSchur) (fun _ ↦ ⟨0, hr⟩)
    obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp (hS_sub haS)
    have hn1 : n = 1 := by omega
    subst hn1
    have hfloor1 : ⌊((1 : ℕ) : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ))⌋₊ = 1 := by simp
    have ha_in :
        a ∈ ((Finset.Icc 1 ⌊((1 : ℕ) : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ))⌋₊ : Finset ℕ) : Set ℕ) := by
      rw [hfloor1, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨ha1, han⟩
    exact Set.disjoint_left.mp hS_disj ha_in haS

private lemma sum_inv_Icc_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotMem]
      have ihk := ih hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [hsub] at hlog
      linarith

private lemma card_mul_le_pairs_le {M : ℕ} (hM : 1 ≤ M) :
    (((Finset.Icc 2 M ×ˢ Finset.Icc 2 M).filter fun ab : ℕ × ℕ ↦
        ab.1 < ab.2 ∧ ab.1 * ab.2 ≤ M).card : ℝ) ≤
      (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  let P : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 M ×ˢ Finset.Icc 2 M).filter fun ab ↦ ab.1 < ab.2 ∧ ab.1 * ab.2 ≤ M
  let U : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 M).biUnion fun a ↦ (Finset.Icc 1 (M / a)).image fun b ↦ (a, b)
  have hPU : P ⊆ U := by
    intro ab hab
    obtain ⟨hab_prod, _, hab_mul⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab_prod
    obtain ⟨ha2, haM⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb2, _⟩ := Finset.mem_Icc.mp hb
    refine Finset.mem_biUnion.mpr ⟨ab.1, Finset.mem_Icc.mpr ⟨by omega, haM⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨ab.2, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Prod.mk.eta⟩
    exact (Nat.le_div_iff_mul_le (by omega : 0 < ab.1)).mpr (by rwa [mul_comm])
  have hcard_nat :
      P.card ≤ ∑ a ∈ Finset.Icc 1 M, (M / a) := by
    calc
      P.card ≤ U.card := Finset.card_le_card hPU
      _ ≤ ∑ a ∈ Finset.Icc 1 M, ((Finset.Icc 1 (M / a)).image fun b ↦ (a, b)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.Icc 1 M, (Finset.Icc 1 (M / a)).card :=
        Finset.sum_le_sum fun a _ ↦ Finset.card_image_le
      _ = ∑ a ∈ Finset.Icc 1 M, (M / a) := by simp
  calc
    (P.card : ℝ) ≤ (∑ a ∈ Finset.Icc 1 M, (M / a) : ℕ) := Nat.cast_le.mpr hcard_nat
    _ = ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) * (1 / (a : ℝ)) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [mul_one_div]
      exact Nat.cast_div_le
    _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hM) (Nat.cast_nonneg M)

/-- Union bound for the existence of a product tuple `a * b = d` inside `S ∩ {2, ..., M}` under
`setBer({1, ..., n}, p)` (`1 ≤ M ≤ n`), splitting into degenerate squares (`p ^ 2`) and distinct
pairs (`p ^ 3`). -/
theorem setBernoulli_real_exists_product_in_Icc_le {M n : ℕ} (hM : 1 ≤ M) (hMn : M ≤ n)
    (p : unitInterval) :
    (setBer((Finset.Icc 1 n : Set ℕ), p)).real
      {S : Set ℕ |
        ∃ a ∈ S ∩ (Finset.Icc 2 M : Set ℕ),
        ∃ b ∈ S ∩ (Finset.Icc 2 M : Set ℕ),
          a * b ∈ S ∩ (Finset.Icc 2 M : Set ℕ)} ≤
      (Nat.sqrt M : ℝ) * (p : ℝ) ^ 2 + (M : ℝ) * (1 + Real.log (M : ℝ)) * (p : ℝ) ^ 3 := by
  let ℱ₂ : Finset (Finset ℕ) :=
    (Finset.Icc 2 (Nat.sqrt M)).image fun a ↦ ({a, a * a} : Finset ℕ)
  let P₃ : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 M ×ˢ Finset.Icc 2 M).filter fun ab ↦ ab.1 < ab.2 ∧ ab.1 * ab.2 ≤ M
  let ℱ₃ : Finset (Finset ℕ) :=
    P₃.image fun ab ↦ ({ab.1, ab.2, ab.1 * ab.2} : Finset ℕ)
  have hℱ₂ : ∀ A ∈ ℱ₂, (A : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) ∧ #A = 2 := by
    intro A hA
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨ha2, hasqrt⟩ := Finset.mem_Icc.mp ha
    have ha_sq_le : a * a ≤ M := Nat.le_sqrt.mp hasqrt
    have haM : a ≤ M := (Nat.le_mul_self a).trans ha_sq_le
    have hne : a ≠ a * a := by nlinarith
    refine ⟨?_, Finset.card_pair hne⟩
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_coe, Finset.mem_Icc]
    rcases hx with rfl | rfl
    · omega
    · exact ⟨by nlinarith, ha_sq_le.trans hMn⟩
  have hℱ₃ : ∀ A ∈ ℱ₃, (A : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) ∧ #A = 3 := by
    intro A hA
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hab_prod, hab_lt, hab_mul⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab_prod
    obtain ⟨ha2, haM⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb2, hbM⟩ := Finset.mem_Icc.mp hb
    have h12 : ab.1 ≠ ab.2 := hab_lt.ne
    have h13 : ab.1 ≠ ab.1 * ab.2 := by nlinarith
    have h23 : ab.2 ≠ ab.1 * ab.2 := by nlinarith
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_coe, Finset.mem_Icc]
      rcases hx with rfl | rfl | rfl
      · omega
      · omega
      · exact ⟨by nlinarith, hab_mul.trans hMn⟩
    · rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hsub :
      {S : Set ℕ |
        ∃ a ∈ S ∩ (Finset.Icc 2 M : Set ℕ),
        ∃ b ∈ S ∩ (Finset.Icc 2 M : Set ℕ),
          a * b ∈ S ∩ (Finset.Icc 2 M : Set ℕ)} ⊆
        {S : Set ℕ | ∃ A ∈ ℱ₂, (A : Set ℕ) ⊆ S} ∪
          {S : Set ℕ | ∃ A ∈ ℱ₃, (A : Set ℕ) ⊆ S} := by
    rintro S ⟨a, ⟨haS, haM⟩, b, ⟨hbS, hbM⟩, habS, habM⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at haM hbM habM
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · refine Or.inr ⟨{a, b, a * b}, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr haM,
            Finset.mem_Icc.mpr hbM⟩, hlt, habM.2⟩, rfl⟩
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact haS
        · exact hbS
        · exact habS
    · refine Or.inl ⟨{a, a * a}, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨a,
          Finset.mem_Icc.mpr ⟨haM.1, Nat.le_sqrt.mpr habM.2⟩, rfl⟩
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact haS
        · exact habS
    · refine Or.inr ⟨{b, a, b * a}, ?_, ?_⟩
      · have hba_le : b * a ≤ M := Nat.mul_comm a b ▸ habM.2
        exact Finset.mem_image.mpr ⟨(b, a),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hbM,
            Finset.mem_Icc.mpr haM⟩, hgt, hba_le⟩, rfl⟩
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hbS
        · exact haS
        · exact Nat.mul_comm a b ▸ habS
  have hcard₂ : (#ℱ₂ : ℝ) ≤ (Nat.sqrt M : ℝ) := by
    have hnat : #ℱ₂ ≤ Nat.sqrt M := by
      calc
        #ℱ₂ ≤ #(Finset.Icc 2 (Nat.sqrt M)) := Finset.card_image_le
        _ ≤ Nat.sqrt M := by
          rw [Nat.card_Icc]
          omega
    exact Nat.cast_le.mpr hnat
  have hcard₃ : (#ℱ₃ : ℝ) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) := by
    calc
      (#ℱ₃ : ℝ) ≤ (P₃.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
      _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) := card_mul_le_pairs_le hM
  calc
    (setBer((Finset.Icc 1 n : Set ℕ), p)).real
        {S : Set ℕ |
          ∃ a ∈ S ∩ (Finset.Icc 2 M : Set ℕ),
          ∃ b ∈ S ∩ (Finset.Icc 2 M : Set ℕ),
            a * b ∈ S ∩ (Finset.Icc 2 M : Set ℕ)}
        ≤ (setBer((Finset.Icc 1 n : Set ℕ), p)).real
            ({S : Set ℕ | ∃ A ∈ ℱ₂, (A : Set ℕ) ⊆ S} ∪
              {S : Set ℕ | ∃ A ∈ ℱ₃, (A : Set ℕ) ⊆ S}) :=
      measureReal_mono hsub
    _ ≤ (setBer((Finset.Icc 1 n : Set ℕ), p)).real {S : Set ℕ | ∃ A ∈ ℱ₂, (A : Set ℕ) ⊆ S} +
          (setBer((Finset.Icc 1 n : Set ℕ), p)).real {S : Set ℕ | ∃ A ∈ ℱ₃, (A : Set ℕ) ⊆ S} :=
      measureReal_union_le _ _
    _ ≤ (#ℱ₂ : ℝ) * (p : ℝ) ^ 2 + (#ℱ₃ : ℝ) * (p : ℝ) ^ 3 :=
      add_le_add (setBernoulli_real_exists_finset_subset_le_sum _ p ℱ₂ 2 hℱ₂)
        (setBernoulli_real_exists_finset_subset_le_sum _ p ℱ₃ 3 hℱ₃)
    _ ≤ (Nat.sqrt M : ℝ) * (p : ℝ) ^ 2 + (M : ℝ) * (1 + Real.log (M : ℝ)) * (p : ℝ) ^ 3 :=
      add_le_add (mul_le_mul_of_nonneg_right hcard₂ (pow_nonneg p.2.1 2))
        (mul_le_mul_of_nonneg_right hcard₃ (pow_nonneg p.2.1 3))

/-- Asymptotic union bound: if `1 ≤ M n ≤ n` eventually and both
`√(M n) · p(n) ^ 2 → 0` and `M n · (1 + log (M n)) · p(n) ^ 3 → 0`, then asymptotically almost
surely `[n]_{p(n)} ∩ {2, ..., M n}` contains no product tuple `a * b = d`. -/
theorem tendsto_setBernoulli_exists_product_in_Icc_zero {M : ℕ → ℕ} {p : ℕ → unitInterval}
    (hMn : ∀ᶠ n : ℕ in atTop, 1 ≤ M n ∧ M n ≤ n)
    (hsq : Tendsto (fun n : ℕ ↦ (Nat.sqrt (M n) : ℝ) * (p n : ℝ) ^ 2) atTop (𝓝 0))
    (hcube : Tendsto
      (fun n : ℕ ↦ (M n : ℝ) * (1 + Real.log (M n : ℝ)) * (p n : ℝ) ^ 3) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
          {S : Set ℕ |
            ∃ a ∈ S ∩ (Finset.Icc 2 (M n) : Set ℕ),
            ∃ b ∈ S ∩ (Finset.Icc 2 (M n) : Set ℕ),
              a * b ∈ S ∩ (Finset.Icc 2 (M n) : Set ℕ)})
      atTop (𝓝 0) := by
  have hsum : Tendsto
      (fun n : ℕ ↦
        (Nat.sqrt (M n) : ℝ) * (p n : ℝ) ^ 2 +
          (M n : ℝ) * (1 + Real.log (M n : ℝ)) * (p n : ℝ) ^ 3)
      atTop (𝓝 0) := by
    simpa using hsq.add hcube
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [hMn] with n ⟨h1, hle⟩
  exact setBernoulli_real_exists_product_in_Icc_le h1 hle (p n)

private lemma eventually_one_le_log_nat : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (⌊Real.exp 1⌋₊ + 1)] with n hn
  have he_lt : Real.exp 1 < (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp 1)
    have hcast : ((⌊Real.exp 1⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast at hcast
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) he_lt.le

/-- Threshold improvement from any nearly double-sum-free `r`-coloring of `{1, ..., M}` (`2 ≤ M`):
if `p = o(n^{-1/(M+1)} (log n)^{-1/3})`, then `[n]_p` is `r`-product-Schur with probability tending
to `0` as `n → ∞`. -/
theorem tendsto_isProductSchur_zero_of_isNearlyDoubleSumFree {r M : ℕ} (hr : 1 ≤ r)
    (hM : 2 ≤ M) {ψ : ℕ → Fin r} (hψ : IsNearlyDoubleSumFree ψ M) {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(1 / ((M + 1 : ℕ) : ℝ))) * (Real.log (n : ℝ)) ^ (-(1 / 3 : ℝ))) :
    Tendsto
      (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | IsProductSchur S r})
      atTop (𝓝 0) := by
  set K : ℝ := ((M + 1 : ℕ) : ℝ)
  have hK_ge3 : (3 : ℝ) ≤ K := by
    dsimp [K]
    exact_mod_cast (by omega : 3 ≤ M + 1)
  have hK_pos : 0 < K := by positivity
  let m₁ : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ (1 / K)⌋₊
  let m₃ : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ (3 / K)⌋₊
  have hratio : Tendsto
      (fun n : ℕ ↦ (p n : ℝ) / ((n : ℝ) ^ (-(1 / K)) * (Real.log (n : ℝ)) ^ (-(1 / 3 : ℝ))))
      atTop (𝓝 0) := hp.tendsto_div_nhds_zero
  have hq : Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / K) * (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) * (p n : ℝ))
      atTop (𝓝 0) := by
    refine hratio.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.rpow_neg hn_nonneg, Real.rpow_neg hlog_pos.le, ← mul_inv, div_inv_eq_mul]
    ring
  have hu : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / K) * (p n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (p n).2.1) ?_ hq
    filter_upwards [eventually_one_le_log_nat] with n hlog1
    have hlog_rpow_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow hlog1 (by norm_num)
    calc
      (n : ℝ) ^ (1 / K) * (p n : ℝ) = (n : ℝ) ^ (1 / K) * 1 * (p n : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (1 / K) * (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) * (p n : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog_rpow_ge1 (Real.rpow_nonneg (Nat.cast_nonneg n) _))
          (p n).2.1
  have hm₁_zero : Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) * (p n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      mul_nonneg (Nat.cast_nonneg (m₁ n)) (p n).2.1) ?_ hu
    filter_upwards [eventually_ge_atTop 1] with n _
    exact mul_le_mul_of_nonneg_right
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (p n).2.1
  have hm₃_bounds : ∀ᶠ n : ℕ in atTop, 1 ≤ m₃ n ∧ m₃ n ≤ n := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h1_le_rpow : ((1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 / K) := by
      rw [Nat.cast_one]
      exact Real.one_le_rpow hn1 (by positivity)
    have hrpow_le_n : (n : ℝ) ^ (3 / K) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (div_le_one_of_le₀ hK_ge3 hK_pos.le)
    exact ⟨Nat.le_floor h1_le_rpow, Nat.floor_le_of_le hrpow_le_n⟩
  have hsq_zero : Tendsto (fun n : ℕ ↦ (Nat.sqrt (m₃ n) : ℝ) * (p n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hu4 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / K) * (p n : ℝ)) ^ 4) atTop (𝓝 0) := by
      simpa using hu.pow 4
    have hsq_sq :
        Tendsto (fun n : ℕ ↦ ((Nat.sqrt (m₃ n) : ℝ) * (p n : ℝ) ^ 2) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hu4
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hsqrt_le : ((Nat.sqrt (m₃ n) : ℝ)) ^ 2 ≤ (n : ℝ) ^ (4 / K) := by
        have hnat_sq : (Nat.sqrt (m₃ n)) ^ 2 ≤ m₃ n := by
          rw [sq]
          exact Nat.sqrt_le (m₃ n)
        calc
          ((Nat.sqrt (m₃ n) : ℝ)) ^ 2 = (((Nat.sqrt (m₃ n)) ^ 2 : ℕ) : ℝ) := by norm_cast
          _ ≤ (m₃ n : ℝ) := Nat.cast_le.mpr hnat_sq
          _ ≤ (n : ℝ) ^ (3 / K) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
          _ ≤ (n : ℝ) ^ (4 / K) :=
            Real.rpow_le_rpow_of_exponent_le hn1
              (div_le_div_of_nonneg_right (by norm_num) hK_pos.le)
      have hrpow4 : ((n : ℝ) ^ (1 / K)) ^ (4 : ℕ) = (n : ℝ) ^ (4 / K) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1
        ring
      calc
        ((Nat.sqrt (m₃ n) : ℝ) * (p n : ℝ) ^ 2) ^ 2
            = ((Nat.sqrt (m₃ n) : ℝ)) ^ 2 * (p n : ℝ) ^ 4 := by ring
        _ ≤ (n : ℝ) ^ (4 / K) * (p n : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right hsqrt_le (pow_nonneg (p n).2.1 4)
        _ = ((n : ℝ) ^ (1 / K)) ^ (4 : ℕ) * (p n : ℝ) ^ 4 := by rw [hrpow4]
        _ = ((n : ℝ) ^ (1 / K) * (p n : ℝ)) ^ 4 := by ring
    have hsqrt_tend := (Real.continuous_sqrt.tendsto 0).comp hsq_sq
    rw [Real.sqrt_zero] at hsqrt_tend
    refine hsqrt_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp
    exact Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p n).2.1 2))
  have hcube_zero : Tendsto
      (fun n : ℕ ↦ (m₃ n : ℝ) * (1 + Real.log (m₃ n : ℝ)) * (p n : ℝ) ^ 3) atTop (𝓝 0) := by
    have h2q3 : Tendsto
        (fun n : ℕ ↦
          2 * ((n : ℝ) ^ (1 / K) * (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) * (p n : ℝ)) ^ 3)
        atTop (𝓝 0) := by
      simpa using (hq.pow 3).const_mul 2
    refine squeeze_zero' ?_ ?_ h2q3
    · filter_upwards [hm₃_bounds] with n ⟨hm₃1, _⟩
      have hm₃_ge1 : (1 : ℝ) ≤ (m₃ n : ℝ) := by exact_mod_cast hm₃1
      have hlog_nn : 0 ≤ Real.log (m₃ n : ℝ) := Real.log_nonneg hm₃_ge1
      have h1_nn : 0 ≤ 1 + Real.log (m₃ n : ℝ) := by linarith
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1_nn) (pow_nonneg (p n).2.1 3)
    · filter_upwards [hm₃_bounds, eventually_one_le_log_nat] with n ⟨hm₃1, hm₃n⟩ hlog1
      have hm₃_pos : (0 : ℝ) < (m₃ n : ℝ) := by exact_mod_cast hm₃1
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
      have hm₃_le_rpow : (m₃ n : ℝ) ≤ (n : ℝ) ^ (3 / K) :=
        Nat.floor_le (Real.rpow_nonneg hn_nonneg _)
      have hlog_le : 1 + Real.log (m₃ n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        have h1 : Real.log (m₃ n : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log hm₃_pos (Nat.cast_le.mpr hm₃n)
        linarith
      have h1_add_log_nn : 0 ≤ 1 + Real.log (m₃ n : ℝ) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (m₃ n : ℝ) by exact_mod_cast hm₃1)
        linarith
      have hrpow3 : ((n : ℝ) ^ (1 / K)) ^ (3 : ℕ) = (n : ℝ) ^ (3 / K) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
        congr 1
        ring
      have hlog3 : ((Real.log (n : ℝ)) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = Real.log (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_nn]
        norm_num
      calc
        (m₃ n : ℝ) * (1 + Real.log (m₃ n : ℝ)) * (p n : ℝ) ^ 3
            ≤ ((n : ℝ) ^ (3 / K) * (2 * Real.log (n : ℝ))) * (p n : ℝ) ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (p n).2.1 3)
          exact mul_le_mul hm₃_le_rpow hlog_le h1_add_log_nn (Real.rpow_nonneg hn_nonneg _)
        _ = 2 * (((n : ℝ) ^ (1 / K)) ^ (3 : ℕ) *
              ((Real.log (n : ℝ)) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) * (p n : ℝ) ^ 3) := by
          rw [hrpow3, hlog3]
          ring
        _ = 2 * ((n : ℝ) ^ (1 / K) * (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) * (p n : ℝ)) ^ 3 := by ring
  have hprod_ev_zero :=
    tendsto_setBernoulli_exists_product_in_Icc_zero hm₃_bounds hsq_zero hcube_zero
  have hsum_zero : Tendsto
      (fun n : ℕ ↦
        (m₁ n : ℝ) * (p n : ℝ) +
          (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
            {S : Set ℕ |
              ∃ a ∈ S ∩ (Finset.Icc 2 (m₃ n) : Set ℕ),
              ∃ b ∈ S ∩ (Finset.Icc 2 (m₃ n) : Set ℕ),
                a * b ∈ S ∩ (Finset.Icc 2 (m₃ n) : Set ℕ)})
      atTop (𝓝 0) := by
    simpa using hm₁_zero.add hprod_ev_zero
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hm₁_le_n : m₁ n ≤ n := by
    have hexp_le : 1 / K ≤ 1 := div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ K) hK_pos.le
    have hrpow_le : (n : ℝ) ^ (1 / K) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    exact Nat.floor_le_of_le hrpow_le
  have hsupp :
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | IsProductSchur S r} =
        (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
          {S : Set ℕ | IsProductSchur S r ∧ S ⊆ (Finset.Icc 1 n : Set ℕ)} := by
    rw [measureReal_def, setBernoulli_apply_eq_apply_subsets, ← measureReal_def]
    rfl
  rw [hsupp]
  let E₁ : Set (Set ℕ) := {S : Set ℕ | ¬ Disjoint ((Finset.Icc 1 (m₁ n) : Finset ℕ) : Set ℕ) S}
  let E₂ : Set (Set ℕ) :=
    {S : Set ℕ |
      ∃ a ∈ S ∩ (Finset.Icc 2 (m₃ n) : Set ℕ),
      ∃ b ∈ S ∩ (Finset.Icc 2 (m₃ n) : Set ℕ),
        a * b ∈ S ∩ (Finset.Icc 2 (m₃ n) : Set ℕ)}
  have hsub_union :
      {S : Set ℕ | IsProductSchur S r ∧ S ⊆ (Finset.Icc 1 n : Set ℕ)} ⊆ E₁ ∪ E₂ := by
    intro S ⟨hSchur, hSub⟩
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨hnE₁, hnE₂⟩ := hnot
    have hDisj : Disjoint ((Finset.Icc 1 (m₁ n) : Finset ℕ) : Set ℕ) S :=
      not_not.mp hnE₁
    exact not_isProductSchur_of_isNearlyDoubleSumFree hr hM hψ hSub hDisj hnE₂ hSchur
  calc
    (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | IsProductSchur S r ∧ S ⊆ (Finset.Icc 1 n : Set ℕ)}
        ≤ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real (E₁ ∪ E₂) :=
      measureReal_mono hsub_union
    _ ≤ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real E₁ +
          (setBer((Finset.Icc 1 n : Set ℕ), p n)).real E₂ :=
      measureReal_union_le E₁ E₂
    _ ≤ (m₁ n : ℝ) * (p n : ℝ) + (setBer((Finset.Icc 1 n : Set ℕ), p n)).real E₂ :=
      add_le_add_left (setBernoulli_real_not_disjoint_Icc_le hm₁_le_n (p n)) _

private lemma isLittleO_rpow_log_of_eventually_le_rpow_sub {c ε : ℝ} (hε : 0 < ε)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-c - ε)) :
    (fun n : ℕ ↦ (p n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-c) * (Real.log (n : ℝ)) ^ (-(1 / 3 : ℝ)) := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn2 hzero
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpos : 0 < (n : ℝ) ^ (-c) * (Real.log (n : ℝ)) ^ (-(1 / 3 : ℝ)) :=
      mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hlog_pos _)
    exact absurd hzero hpos.ne'
  · have hneg : Tendsto (fun n : ℕ ↦ (2 / ε) * (n : ℝ) ^ (-(ε / 2))) atTop (𝓝 0) := by
      simpa using
        ((tendsto_rpow_neg_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop).const_mul (2 / ε)
    refine squeeze_zero' ?_ ?_ hneg
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      exact div_nonneg (p n).2.1
        (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hlog_pos.le _))
    · filter_upwards [hp, eventually_one_le_log_nat, eventually_ge_atTop 2] with n hpn hlog1 hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
      have hlog_rpow_le : (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) ≤ Real.log (n : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
      have hlog_le_rpow : Real.log (n : ℝ) ≤ (2 / ε) * (n : ℝ) ^ (ε / 2) := by
        have hy_pos : 0 < (n : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hn_pos _
        have h1 := Real.log_le_sub_one_of_pos hy_pos
        rw [Real.log_rpow hn_pos] at h1
        have h2 : (ε / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by linarith
        calc
          Real.log (n : ℝ) = (2 / ε) * ((ε / 2) * Real.log (n : ℝ)) := by
            field_simp [hε.ne']
          _ ≤ (2 / ε) * (n : ℝ) ^ (ε / 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      have hdenom_pos : 0 < (n : ℝ) ^ (-c) * (Real.log (n : ℝ)) ^ (-(1 / 3 : ℝ)) :=
        mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hlog_pos _)
      calc
        (p n : ℝ) / ((n : ℝ) ^ (-c) * (Real.log (n : ℝ)) ^ (-(1 / 3 : ℝ)))
            ≤ (n : ℝ) ^ (-c - ε) / ((n : ℝ) ^ (-c) * (Real.log (n : ℝ)) ^ (-(1 / 3 : ℝ))) :=
          div_le_div_of_nonneg_right hpn hdenom_pos.le
        _ = (n : ℝ) ^ (-ε) * (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) := by
          have hc_eq : -c - ε = -c + (-ε) := by ring
          rw [hc_eq, Real.rpow_add hn_pos, Real.rpow_neg hlog_pos.le,
            mul_div_mul_left _ _ (Real.rpow_pos_of_pos hn_pos (-c)).ne', div_inv_eq_mul]
        _ ≤ (n : ℝ) ^ (-ε) * ((2 / ε) * (n : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left (hlog_rpow_le.trans hlog_le_rpow)
            (Real.rpow_nonneg hn_pos.le _)
        _ = (2 / ε) * ((n : ℝ) ^ (-ε) * (n : ℝ) ^ (ε / 2)) := by ring
        _ = (2 / ε) * (n : ℝ) ^ (-(ε / 2)) := by
          rw [← Real.rpow_add hn_pos]
          congr 2
          ring

/-- Explicit `18`-letter `3`-coloring list encoding `AABBBACCCACCCABBBA`
(`A = 0, B = 1, C = 2`). -/
def color18List : List (Fin 3) :=
  [0, 0, 1, 1, 1, 0, 2, 2, 2, 0, 2, 2, 2, 0, 1, 1, 1, 0]

/-- Definitional equality for `color18List`. -/
theorem color18List_def :
    color18List = [0, 0, 1, 1, 1, 0, 2, 2, 2, 0, 2, 2, 2, 0, 1, 1, 1, 0] := by rfl

/-- Explicit `1`-indexed `3`-coloring of `{1, ..., 18}` encoding `AABBBACCCACCCABBBA`
(defaulting to `0` outside `{1, ..., 18}`). -/
def color18 (k : ℕ) : Fin 3 :=
  if k = 0 then 0 else color18List.getD (k - 1) 0

/-- Definitional equality for `color18`. -/
theorem color18_def (k : ℕ) :
    color18 k = (if k = 0 then 0 else color18List.getD (k - 1) 0) := by rfl

/-- Explicit `54`-letter `4`-coloring list encoding
`AABBBACCCACCCABBBADDDADDDABBBADDDADDDABBBACCCACCCABBBA` (`A = 0, B = 1, C = 2, D = 3`). -/
def color54List : List (Fin 4) :=
  [0, 0, 1, 1, 1, 0, 2, 2, 2, 0, 2, 2, 2, 0, 1, 1, 1, 0,
   3, 3, 3, 0, 3, 3, 3, 0, 1, 1, 1, 0,
   3, 3, 3, 0, 3, 3, 3, 0, 1, 1, 1, 0,
   2, 2, 2, 0, 2, 2, 2, 0, 1, 1, 1, 0]

/-- Definitional equality for `color54List`. -/
theorem color54List_def :
    color54List =
      [0, 0, 1, 1, 1, 0, 2, 2, 2, 0, 2, 2, 2, 0, 1, 1, 1, 0,
       3, 3, 3, 0, 3, 3, 3, 0, 1, 1, 1, 0,
       3, 3, 3, 0, 3, 3, 3, 0, 1, 1, 1, 0,
       2, 2, 2, 0, 2, 2, 2, 0, 1, 1, 1, 0] := by rfl

/-- Explicit `1`-indexed `4`-coloring of `{1, ..., 54}` encoding
`AABBBACCCACCCABBBADDDADDDABBBADDDADDDABBBACCCACCCABBBA`
(defaulting to `0` outside `{1, ..., 54}`). -/
def color54 (k : ℕ) : Fin 4 :=
  if k = 0 then 0 else color54List.getD (k - 1) 0

/-- Definitional equality for `color54`. -/
theorem color54_def (k : ℕ) :
    color54 k = (if k = 0 then 0 else color54List.getD (k - 1) 0) := by rfl

private def color54Class : ℕ → ℕ := fun x ↦
  if x = 1 ∨ x % 4 = 2 then 0
  else if 3 ≤ x % 12 ∧ x % 12 ≤ 5 then 1
  else if (7 ≤ x ∧ x ≤ 13 ∧ x ≠ 10) ∨ (43 ≤ x ∧ x ≤ 49 ∧ x ≠ 46) then 2
  else 3

private lemma color54_val_eq_fin :
    ∀ i : Fin 54, (color54 (i.val + 1)).val = color54Class (i.val + 1) := by
  decide

private lemma color54_val_eq {x : ℕ} (hx : x ∈ Finset.Icc 1 54) :
    (color54 x).val = color54Class x := by
  obtain ⟨hx1, hx54⟩ := Finset.mem_Icc.mp hx
  have h := color54_val_eq_fin ⟨x - 1, by omega⟩
  simpa [show x - 1 + 1 = x by omega] using h

private lemma color54Class_cases {x : ℕ} (hx : x ∈ Finset.Icc 1 54) :
    (color54Class x = 0 → x = 1 ∨ x % 4 = 2) ∧
    (color54Class x = 1 → 3 ≤ x % 12 ∧ x % 12 ≤ 5) ∧
    (color54Class x = 2 → (7 ≤ x ∧ x ≤ 13) ∨ (43 ≤ x ∧ x ≤ 49)) ∧
    (color54Class x = 3 → 19 ≤ x ∧ x ≤ 37) := by
  obtain ⟨hx1, hx54⟩ := Finset.mem_Icc.mp hx
  have hfin : ∀ i : Fin 54,
      (color54Class (i.val + 1) = 0 → (i.val + 1) = 1 ∨ (i.val + 1) % 4 = 2) ∧
      (color54Class (i.val + 1) = 1 → 3 ≤ (i.val + 1) % 12 ∧ (i.val + 1) % 12 ≤ 5) ∧
      (color54Class (i.val + 1) = 2 →
        (7 ≤ (i.val + 1) ∧ (i.val + 1) ≤ 13) ∨ (43 ≤ (i.val + 1) ∧ (i.val + 1) ≤ 49)) ∧
      (color54Class (i.val + 1) = 3 → 19 ≤ (i.val + 1) ∧ (i.val + 1) ≤ 37) := by
    decide
  simpa [show x - 1 + 1 = x by omega] using hfin ⟨x - 1, by omega⟩

private lemma color18_eq_color54_fin :
    ∀ i : Fin 18, (color18 (i.val + 1)).val = (color54 (i.val + 1)).val := by
  decide

private lemma color18_eq_color54 {x : ℕ} (hx : x ∈ Finset.Icc 1 18) :
    (color18 x).val = (color54 x).val := by
  obtain ⟨hx1, hx18⟩ := Finset.mem_Icc.mp hx
  simpa [show x - 1 + 1 = x by omega] using color18_eq_color54_fin ⟨x - 1, by omega⟩

private lemma color54_arith {x y z c : ℕ}
    (hx : 1 ≤ x ∧ x ≤ 54) (hy : 1 ≤ y ∧ y ≤ 54) (hz : 1 ≤ z ∧ z ≤ 54)
    (hsum : x + y = z ∨ x + y + 1 = z) (hc_lt : c < 4)
    (h0 : c = 0 → (x = 1 ∨ x % 4 = 2) ∧ (y = 1 ∨ y % 4 = 2) ∧ (z = 1 ∨ z % 4 = 2))
    (h1 : c = 1 →
      (3 ≤ x % 12 ∧ x % 12 ≤ 5) ∧ (3 ≤ y % 12 ∧ y % 12 ≤ 5) ∧ (3 ≤ z % 12 ∧ z % 12 ≤ 5))
    (h2 : c = 2 →
      ((7 ≤ x ∧ x ≤ 13) ∨ (43 ≤ x ∧ x ≤ 49)) ∧
      ((7 ≤ y ∧ y ≤ 13) ∨ (43 ≤ y ∧ y ≤ 49)) ∧
      ((7 ≤ z ∧ z ≤ 13) ∨ (43 ≤ z ∧ z ≤ 49)))
    (h3 : c = 3 → (19 ≤ x ∧ x ≤ 37) ∧ (19 ≤ y ∧ y ≤ 37) ∧ (19 ≤ z ∧ z ≤ 37)) :
    x = 1 ∧ y = 1 ∧ z = 2 := by
  have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · obtain ⟨hx0, hy0, hz0⟩ := h0 rfl
    clear h0 h1 h2 h3
    rcases hx0 with rfl | hx0 <;> rcases hy0 with rfl | hy0 <;>
      rcases hz0 with rfl | hz0 <;> omega
  · obtain ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩, ⟨hz_lo, hz_hi⟩⟩ := h1 rfl
    clear h0 h1 h2 h3
    rcases hsum with rfl | rfl
    · rw [Nat.add_mod] at hz_lo hz_hi
      set rx := x % 12
      set ry := y % 12
      omega
    · have hmod : (x + y + 1) % 12 = (x % 12 + y % 12 + 1) % 12 := by
        rw [Nat.add_mod (x + y) 1, Nat.add_mod x y]
        set rx := x % 12
        set ry := y % 12
        omega
      rw [hmod] at hz_lo hz_hi
      set rx := x % 12
      set ry := y % 12
      omega
  · obtain ⟨hx2, hy2, hz2⟩ := h2 rfl
    clear h0 h1 h2 h3
    rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;>
      rcases hz2 with hz2 | hz2 <;> omega
  · obtain ⟨hx3, hy3, hz3⟩ := h3 rfl
    clear h0 h1 h2 h3
    omega

/-- The `54`-element `4`-coloring `color54` avoids all monochromatic solutions to `x + y = z` and
`x + y + 1 = z` in `{1, ..., 54}` except `1 + 1 = 2`. -/
theorem isNearlyDoubleSumFree_color54 : IsNearlyDoubleSumFree color54 54 := by
  rw [isNearlyDoubleSumFree_iff]
  intro x y z hx hy hz hsum hxy hyz
  have hxs := color54Class_cases hx
  have hys := color54Class_cases hy
  have hzs := color54Class_cases hz
  have hxy_val : color54Class x = color54Class y := by
    rw [← color54_val_eq hx, ← color54_val_eq hy, congrArg Fin.val hxy]
  have hyz_val : color54Class y = color54Class z := by
    rw [← color54_val_eq hy, ← color54_val_eq hz, congrArg Fin.val hyz]
  have hx_lt : color54Class x < 4 := by
    rw [← color54_val_eq hx]
    exact (color54 x).isLt
  exact color54_arith (Finset.mem_Icc.mp hx) (Finset.mem_Icc.mp hy) (Finset.mem_Icc.mp hz)
    hsum hx_lt
    (fun hc ↦ ⟨hxs.1 hc, hys.1 (hxy_val.symm.trans hc),
      hzs.1 ((hxy_val.trans hyz_val).symm.trans hc)⟩)
    (fun hc ↦ ⟨hxs.2.1 hc, hys.2.1 (hxy_val.symm.trans hc),
      hzs.2.1 ((hxy_val.trans hyz_val).symm.trans hc)⟩)
    (fun hc ↦ ⟨hxs.2.2.1 hc, hys.2.2.1 (hxy_val.symm.trans hc),
      hzs.2.2.1 ((hxy_val.trans hyz_val).symm.trans hc)⟩)
    (fun hc ↦ ⟨hxs.2.2.2 hc, hys.2.2.2 (hxy_val.symm.trans hc),
      hzs.2.2.2 ((hxy_val.trans hyz_val).symm.trans hc)⟩)

/-- The `18`-element `3`-coloring `color18` avoids all monochromatic solutions to `x + y = z` and
`x + y + 1 = z` in `{1, ..., 18}` except `1 + 1 = 2`. -/
theorem isNearlyDoubleSumFree_color18 : IsNearlyDoubleSumFree color18 18 := by
  rw [isNearlyDoubleSumFree_iff]
  intro x y z hx hy hz hsum hxy hyz
  have hx54 : x ∈ Finset.Icc 1 54 := Finset.Icc_subset_Icc_right (by decide) hx
  have hy54 : y ∈ Finset.Icc 1 54 := Finset.Icc_subset_Icc_right (by decide) hy
  have hz54 : z ∈ Finset.Icc 1 54 := Finset.Icc_subset_Icc_right (by decide) hz
  have hxy54 : color54 x = color54 y := Fin.ext (by
    rw [← color18_eq_color54 hx, ← color18_eq_color54 hy, congrArg Fin.val hxy])
  have hyz54 : color54 y = color54 z := Fin.ext (by
    rw [← color18_eq_color54 hy, ← color18_eq_color54 hz, congrArg Fin.val hyz])
  exact (isNearlyDoubleSumFree_iff.mp isNearlyDoubleSumFree_color54)
    x y z hx54 hy54 hz54 hsum hxy54 hyz54

/-- Lower bound `41 ≤ doubleSumSchurNumber 4` from the Abbott–Hanson recurrence and `S(3) = 14`. -/
theorem forty_one_le_doubleSumSchurNumber_four : 41 ≤ doubleSumSchurNumber 4 := by
  have h := three_mul_schurNumber_sub_one_le_doubleSumSchurNumber (r := 4) (by decide)
  rw [show 4 - 1 = 3 from rfl, schurNumber_three] at h
  omega

/-- Improved `3`-color `(0)`-statement at exponent `-1/19`: if
`p = o(n^{-1/19} (log n)^{-1/3})`, then `[n]_p` is `3`-product-Schur with probability tending to
`0` as `n → ∞`. -/
theorem remark_rmrk_three {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 19 : ℝ)) * (Real.log (n : ℝ)) ^ (-(1 / 3 : ℝ))) :
    Tendsto
      (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | IsProductSchur S 3})
      atTop (𝓝 0) :=
  tendsto_isProductSchur_zero_of_isNearlyDoubleSumFree (by decide) (by decide)
    isNearlyDoubleSumFree_color18 (by simpa using hp)

/-- Polynomial-slack specialization of `remark_rmrk_three`: if `p(n) ≤ n^{-1/19 - ε}` (`ε > 0`),
then `[n]_p` is `3`-product-Schur with probability tending to `0` as `n → ∞`. -/
theorem remark_rmrk_three_of_rpow_sub {ε : ℝ} (hε : 0 < ε) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 19 : ℝ) - ε)) :
    Tendsto
      (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | IsProductSchur S 3})
      atTop (𝓝 0) :=
  remark_rmrk_three (isLittleO_rpow_log_of_eventually_le_rpow_sub hε hp)

/-- Improved `4`-color `(0)`-statement at exponent `-1/55`: if
`p = o(n^{-1/55} (log n)^{-1/3})`, then `[n]_p` is `4`-product-Schur with probability tending to
`0` as `n → ∞`. -/
theorem remark_rmrk_four {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 55 : ℝ)) * (Real.log (n : ℝ)) ^ (-(1 / 3 : ℝ))) :
    Tendsto
      (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | IsProductSchur S 4})
      atTop (𝓝 0) :=
  tendsto_isProductSchur_zero_of_isNearlyDoubleSumFree (by decide) (by decide)
    isNearlyDoubleSumFree_color54 (by simpa using hp)

/-- Polynomial-slack specialization of `remark_rmrk_four`: if `p(n) ≤ n^{-1/55 - ε}` (`ε > 0`),
then `[n]_p` is `4`-product-Schur with probability tending to `0` as `n → ∞`. -/
theorem remark_rmrk_four_of_rpow_sub {ε : ℝ} (hε : 0 < ε) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 55 : ℝ) - ε)) :
    Tendsto
      (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | IsProductSchur S 4})
      atTop (𝓝 0) :=
  remark_rmrk_four (isLittleO_rpow_log_of_eventually_le_rpow_sub hε hp)

end SmallColorRefinement

end Papers.arxiv_2512_04916
