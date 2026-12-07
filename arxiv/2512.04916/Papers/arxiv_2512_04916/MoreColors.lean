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

public import Papers.arxiv_2512_04916.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Multicolor Product-Schur Threshold Bounds

This module formalizes the multicolor `(0)`- and `(1)`-statements for the `r`-product-Schur
property of binomial random subsets `[n]_p` from *Monochromatic products in random integer sets*
(`arXiv:2512.04916v2`), proved under standard Lean axioms:

1. **Multicolor `(0)`-statement via double-sum Schur numbers**: partitioning `(n^{1/S'(r)}, n]`
   into logarithmic blocks `I_i = (n^{i/S'(r)}, n^{(i+1)/S'(r)}]` for `1 ≤ i ≤ S'(r) - 1` and
   pulling back an `r`-coloring of `[1, S'(r) - 1]` avoiding monochromatic solutions to `a + b = c`
   and `a + b + 1 = c` shows that whenever `[n]_p ∩ [1, ⌊n^{1/S'(r)}⌋] = ∅`, `[n]_p` is not
   `r`-product-Schur. Consequently, for `p = o(n^{-1/S'(r)})`, `[n]_p` is `r`-product-Schur
   asymptotically almost never.
2. **Multicolor `(1)`-statement via geometric progressions**: greedily extracting a pairwise
   disjoint subfamily of `U_x = {x, x^2, ..., x^{S(r)}}` for `2 ≤ x ≤ ⌊n^{1/S(r)}⌋` of size at
   least `(⌊n^{1/S(r)}⌋ - 1) / S(r)^2` shows that `[n]_p` is `r`-product-Schur asymptotically
   almost surely whenever `n^{-1/S(r)^2} = o(p)`.

Small-color `(0)`-improvements (`r ∈ {3, 4}`) and the sharp `(log n)^{-1/3}` block-coloring
threshold witness are formalized in `Papers.arxiv_2512_04916.SmallColorRefinement`.

## Main declarations

- **Logarithmic block index**: `blockIndex`, `blockIndex_def`, `blockIndex_mem_and_bounds`,
  `blockIndex_add_eq_or_add_one_eq`, `setBernoulli_real_not_disjoint_Icc_le`.
- **Multicolor `(0)`-statement**: `not_isProductSchur_of_disjoint_initial_Icc`,
  `setBernoulli_real_isProductSchur_le_rpow_mul`, `theorem_more_colors_zero`.
- **Multicolor `(1)`-statement and combined threshold theorem**: `powPattern`, `powPattern_def`,
  `card_powPattern`, `powPattern_subset_Icc`, `isProductSchur_powPattern`,
  `exists_pairwiseDisjoint_powPattern_family`, `theorem_more_colors_one`, `theorem_more_colors`.

## Source correspondence

Formalizes Section 4 and the multicolor theorem in Section 1 of `main.tex` (`arXiv:2512.04916v2`)
under standard Lean axioms:
- `\label{thm: more col}`: `theorem_more_colors`, `theorem_more_colors_zero`,
  `theorem_more_colors_one`.
- Section 4, multicolor `(0)`-statement: `theorem_more_colors_zero`,
  `not_isProductSchur_of_disjoint_initial_Icc`, `setBernoulli_real_isProductSchur_le_rpow_mul`.
- Section 4, multicolor `(1)`-statement: `powPattern`,
  `exists_pairwiseDisjoint_powPattern_family`, `theorem_more_colors_one`.

## Formalization Notes

None (see `SmallColorRefinement.lean` and `Defs.lean` for Remark 4.2 and `S(3) = S'(3) = 14`).
-/

public section

namespace Papers.arxiv_2512_04916

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

/-! ### 1. Logarithmic block indexing and the multicolor `(0)`-statement -/

section LogarithmicBlocks

/-- Logarithmic block index assigning `x ∈ (n^{1/(M+1)}, n]` to the unique `i ∈ {1, ..., M}` such
that `n^{i/(M+1)} < x ≤ n^{(i+1)/(M+1)}`. -/
noncomputable def blockIndex (n M x : ℕ) : ℕ :=
  by classical exact
    ((Finset.Icc 1 M).filter fun i : ℕ ↦
      (n : ℝ) ^ ((i : ℝ) / ((M + 1 : ℕ) : ℝ)) < (x : ℝ)).sup id

/-- Definitional equality for `blockIndex`. -/
theorem blockIndex_def (n M x : ℕ) :
    blockIndex n M x =
      by classical exact
        ((Finset.Icc 1 M).filter fun i : ℕ ↦
          (n : ℝ) ^ ((i : ℝ) / ((M + 1 : ℕ) : ℝ)) < (x : ℝ)).sup id := by rfl

/-- Membership and power-scale bounds for `blockIndex n M x` when `x ≤ n` lies strictly above
`⌊n^{1/(M+1)}⌋`. -/
theorem blockIndex_mem_and_bounds {n M x : ℕ} (hM : 1 ≤ M)
    (hxn : x ≤ n) (hx_gt : ¬ x ≤ ⌊(n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ))⌋₊) :
    blockIndex n M x ∈ Finset.Icc 1 M ∧
      (n : ℝ) ^ ((blockIndex n M x : ℝ) / ((M + 1 : ℕ) : ℝ)) < (x : ℝ) ∧
      (x : ℝ) ≤ (n : ℝ) ^ (((blockIndex n M x + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
  classical
  set K : ℝ := ((M + 1 : ℕ) : ℝ)
  have hK_pos : 0 < K := by positivity
  have hx_rpow : (n : ℝ) ^ (((1 : ℕ) : ℝ) / K) < (x : ℝ) := by
    rw [Nat.cast_one]
    by_contra! hle
    exact hx_gt (Nat.le_floor hle)
  let F : Finset ℕ := (Finset.Icc 1 M).filter fun i : ℕ ↦ (n : ℝ) ^ ((i : ℝ) / K) < (x : ℝ)
  have hα_eq : blockIndex n M x = F.sup id := by
    simp [blockIndex, F, K]
  have h1F : 1 ∈ F := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hM⟩, hx_rpow⟩
  have hα_ge : 1 ≤ F.sup id := Finset.le_sup (f := id) h1F
  have hα_le : F.sup id ≤ M :=
    Finset.sup_le fun i hi ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
  obtain ⟨i, hiF, hisup⟩ := F.exists_mem_eq_sup ⟨1, h1F⟩ id
  have hsup_mem : F.sup id ∈ F := by simpa [hisup] using hiF
  have hlow : (n : ℝ) ^ (((F.sup id : ℕ) : ℝ) / K) < (x : ℝ) :=
    (Finset.mem_filter.mp hsup_mem).2
  have hhigh : (x : ℝ) ≤ (n : ℝ) ^ (((F.sup id + 1 : ℕ) : ℝ) / K) := by
    by_cases hsucc : F.sup id + 1 ≤ M
    · have hnotF : F.sup id + 1 ∉ F := by
        intro hmem
        have hle := Finset.le_sup (f := id) hmem
        dsimp at hle
        omega
      have hmemIcc : F.sup id + 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, hsucc⟩
      have hnot_lt : ¬ (n : ℝ) ^ (((F.sup id + 1 : ℕ) : ℝ) / K) < (x : ℝ) := fun hlt ↦
        hnotF (Finset.mem_filter.mpr ⟨hmemIcc, hlt⟩)
      exact le_of_not_gt hnot_lt
    · have heqM : F.sup id + 1 = M + 1 := by omega
      have hdiv1 : ((F.sup id + 1 : ℕ) : ℝ) / K = 1 := by
        rw [heqM]
        exact div_self hK_pos.ne'
      rw [hdiv1, Real.rpow_one]
      exact Nat.cast_le.mpr hxn
  rw [hα_eq]
  exact ⟨Finset.mem_Icc.mpr ⟨hα_ge, hα_le⟩, hlow, hhigh⟩

/-- Additive/shifted-additive relation on `blockIndex` induced by a product `a * b = d` in
`(n^{1/(M+1)}, n]`. -/
theorem blockIndex_add_eq_or_add_one_eq {n M a b d : ℕ} (hn : 2 ≤ n) (hM : 1 ≤ M)
    (han : a ≤ n) (ha_gt : ¬ a ≤ ⌊(n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ))⌋₊)
    (hbn : b ≤ n) (hb_gt : ¬ b ≤ ⌊(n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ))⌋₊)
    (hdn : d ≤ n) (hd_gt : ¬ d ≤ ⌊(n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ))⌋₊)
    (hmul : a * b = d) :
    blockIndex n M a + blockIndex n M b = blockIndex n M d ∨
      blockIndex n M a + blockIndex n M b + 1 = blockIndex n M d := by
  obtain ⟨_, ha_low, ha_high⟩ := blockIndex_mem_and_bounds hM han ha_gt
  obtain ⟨_, hb_low, hb_high⟩ := blockIndex_mem_and_bounds hM hbn hb_gt
  obtain ⟨_, hd_low, hd_high⟩ := blockIndex_mem_and_bounds hM hdn hd_gt
  set K : ℝ := ((M + 1 : ℕ) : ℝ)
  set α : ℕ := blockIndex n M a
  set β : ℕ := blockIndex n M b
  set γ : ℕ := blockIndex n M d
  have hK_pos : 0 < K := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hd_cast : (a : ℝ) * (b : ℝ) = (d : ℝ) := by exact_mod_cast hmul
  have hmul_low : (n : ℝ) ^ (((α + β : ℕ) : ℝ) / K) < (n : ℝ) ^ (((γ + 1 : ℕ) : ℝ) / K) := by
    have hexp : ((α + β : ℕ) : ℝ) / K = (α : ℝ) / K + (β : ℝ) / K := by
      rw [Nat.cast_add, add_div]
    rw [hexp, Real.rpow_add hn_pos]
    calc
      (n : ℝ) ^ ((α : ℝ) / K) * (n : ℝ) ^ ((β : ℝ) / K)
          < (a : ℝ) * (b : ℝ) :=
        mul_lt_mul'' ha_low hb_low (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)
      _ = (d : ℝ) := hd_cast
      _ ≤ (n : ℝ) ^ (((γ + 1 : ℕ) : ℝ) / K) := hd_high
  have hle_γ : α + β ≤ γ := by
    have hlt_exp : ((α + β : ℕ) : ℝ) / K < ((γ + 1 : ℕ) : ℝ) / K := by
      by_contra! hge
      exact not_le_of_gt hmul_low (Real.rpow_le_rpow_of_exponent_le hn_ge_one hge)
    have hlt_cast : ((α + β : ℕ) : ℝ) < ((γ + 1 : ℕ) : ℝ) :=
      (div_lt_div_iff_of_pos_right hK_pos).mp hlt_exp
    have hlt_nat : α + β < γ + 1 := Nat.cast_lt.mp hlt_cast
    omega
  have hmul_high :
      (n : ℝ) ^ ((γ : ℝ) / K) < (n : ℝ) ^ (((α + β + 2 : ℕ) : ℝ) / K) := by
    have hexp : ((α + β + 2 : ℕ) : ℝ) / K =
        ((α + 1 : ℕ) : ℝ) / K + ((β + 1 : ℕ) : ℝ) / K := by
      push_cast
      ring
    rw [hexp, Real.rpow_add hn_pos]
    calc
      (n : ℝ) ^ ((γ : ℝ) / K) < (d : ℝ) := hd_low
      _ = (a : ℝ) * (b : ℝ) := hd_cast.symm
      _ ≤ (n : ℝ) ^ (((α + 1 : ℕ) : ℝ) / K) * (n : ℝ) ^ (((β + 1 : ℕ) : ℝ) / K) :=
        mul_le_mul ha_high hb_high (Nat.cast_nonneg b) (Real.rpow_nonneg hn_pos.le _)
  have hγ_le : γ ≤ α + β + 1 := by
    have hlt_exp : (γ : ℝ) / K < ((α + β + 2 : ℕ) : ℝ) / K := by
      by_contra! hge
      exact not_le_of_gt hmul_high (Real.rpow_le_rpow_of_exponent_le hn_ge_one hge)
    have hlt_cast : (γ : ℝ) < ((α + β + 2 : ℕ) : ℝ) :=
      (div_lt_div_iff_of_pos_right hK_pos).mp hlt_exp
    have hlt_nat : γ < α + β + 2 := Nat.cast_lt.mp hlt_cast
    omega
  omega

private lemma one_sub_mul_le_one_sub_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    by_cases hpos : 0 ≤ 1 - (m : ℝ) * p
    · calc
        1 - ((m : ℝ) + 1) * p ≤ 1 - ((m : ℝ) + 1) * p + (m : ℝ) * p ^ 2 :=
          le_add_of_nonneg_right (by positivity)
        _ = (1 - (m : ℝ) * p) * (1 - p) := by ring
        _ ≤ (1 - p) ^ m * (1 - p) := mul_le_mul_of_nonneg_right ih (by linarith)
    · have hpow_nonneg : 0 ≤ (1 - p) ^ m * (1 - p) :=
        mul_nonneg (pow_nonneg (by linarith) m) (by linarith)
      nlinarith

/-- Upper bound `(m : ℝ) * (p : ℝ)` on the probability that `[n]_p` meets `{1, ..., m}` for
`m ≤ n`. -/
theorem setBernoulli_real_not_disjoint_Icc_le {n m : ℕ} (hmn : m ≤ n) (p : unitInterval) :
    (setBer((Finset.Icc 1 n : Set ℕ), p)).real
      {S : Set ℕ | ¬ Disjoint ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) S} ≤
      (m : ℝ) * (p : ℝ) := by
  have hsub : ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) :=
    Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right hmn)
  have hcompl :
      {S : Set ℕ | ¬ Disjoint ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) S} =
        ({S : Set ℕ | Disjoint ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) S})ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_disjoint_finset _),
    setBernoulli_real_disjoint_finset p hsub]
  have hcard : #(Finset.Icc 1 m) = m := by simp
  rw [hcard]
  have hbern := one_sub_mul_le_one_sub_pow p.2.1 p.2.2 m
  linarith

/-- Deterministic logarithmic-block coloring criterion: for `1 ≤ r`, any subset `S ⊆ {1, ..., n}`
disjoint from `{1, ..., ⌊n^{1/S'(r)}⌋}` is not `r`-product-Schur. -/
theorem not_isProductSchur_of_disjoint_initial_Icc {r n : ℕ} (hr : 1 ≤ r) {S : Set ℕ}
    (hS_sub : S ⊆ (Finset.Icc 1 n : Set ℕ))
    (hS_disj :
      Disjoint ((Finset.Icc 1 ⌊(n : ℝ) ^ (1 / (doubleSumSchurNumber r : ℝ))⌋₊ : Finset ℕ) : Set ℕ)
        S) :
    ¬ IsProductSchur S r := by
  set S' : ℕ := doubleSumSchurNumber r
  have hS'_ge : 2 ≤ S' := two_le_doubleSumSchurNumber hr
  by_cases hn2 : 2 ≤ n
  · set M : ℕ := S' - 1
    have hM_pos : 0 < M := by omega
    have hM1 : 1 ≤ M := by omega
    have hS'_eq : M + 1 = S' := by omega
    have hnot_ds : ¬ IsDoubleSumSchurRamsey M r :=
      lt_doubleSumSchurNumber_iff.mp (by omega : M < doubleSumSchurNumber r)
    rw [isDoubleSumSchurRamsey_iff] at hnot_ds
    push Not at hnot_ds
    obtain ⟨ψ, hψ⟩ := hnot_ds hM_pos
    intro hSchur
    obtain ⟨a, haS, b, hbS, d, hdS, hmul, hcab, hcbd⟩ :=
      (isProductSchur_iff.mp hSchur) (fun x ↦ ψ (blockIndex n M x))
    have mem_bounds : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n ∧ ¬ x ≤ ⌊(n : ℝ) ^ (1 / ((M + 1 : ℕ) : ℝ))⌋₊ := by
      intro x hx
      obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp (hS_sub hx)
      refine ⟨hx1, hxn, fun hxle ↦ ?_⟩
      have hx_in :
          x ∈ ((Finset.Icc 1 ⌊(n : ℝ) ^ (1 / (S' : ℝ))⌋₊ : Finset ℕ) : Set ℕ) := by
        rw [Finset.mem_coe, Finset.mem_Icc, ← hS'_eq]
        exact ⟨hx1, hxle⟩
      exact Set.disjoint_left.mp hS_disj hx_in hx
    obtain ⟨_, han, ha_gt⟩ := mem_bounds a haS
    obtain ⟨_, hbn, hb_gt⟩ := mem_bounds b hbS
    obtain ⟨_, hdn, hd_gt⟩ := mem_bounds d hdS
    have hα_mem := (blockIndex_mem_and_bounds hM1 han ha_gt).1
    have hβ_mem := (blockIndex_mem_and_bounds hM1 hbn hb_gt).1
    have hγ_mem := (blockIndex_mem_and_bounds hM1 hdn hd_gt).1
    have hsum := blockIndex_add_eq_or_add_one_eq hn2 hM1 han ha_gt hbn hb_gt
      hdn hd_gt hmul
    exact hψ (blockIndex n M a) (blockIndex n M b) (blockIndex n M d)
      hα_mem hβ_mem hγ_mem hsum hcab hcbd
  · intro hSchur
    obtain ⟨a, haS, -, -, -, -, -, -, -⟩ :=
      (isProductSchur_iff.mp hSchur) (fun _ ↦ ⟨0, hr⟩)
    obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp (hS_sub haS)
    have hn1 : n = 1 := by omega
    subst hn1
    have hfloor1 : ⌊((1 : ℕ) : ℝ) ^ (1 / (S' : ℝ))⌋₊ = 1 := by simp
    have ha_in : a ∈ ((Finset.Icc 1 ⌊((1 : ℕ) : ℝ) ^ (1 / (S' : ℝ))⌋₊ : Finset ℕ) : Set ℕ) := by
      rw [hfloor1, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨ha1, han⟩
    exact Set.disjoint_left.mp hS_disj ha_in haS

/-- Quantitative multicolor `(0)`-bound: for `1 ≤ r` and `1 ≤ n`, the probability that `[n]_p` is
`r`-product-Schur is at most `n^{1/S'(r)} p`. -/
theorem setBernoulli_real_isProductSchur_le_rpow_mul {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (p : unitInterval) :
    (setBer((Finset.Icc 1 n : Set ℕ), p)).real {S : Set ℕ | IsProductSchur S r} ≤
      (n : ℝ) ^ (1 / (doubleSumSchurNumber r : ℝ)) * (p : ℝ) := by
  set S' : ℕ := doubleSumSchurNumber r
  have hS'_ge : 2 ≤ S' := two_le_doubleSumSchurNumber hr
  set m : ℕ := ⌊(n : ℝ) ^ (1 / (S' : ℝ))⌋₊
  have hmn : m ≤ n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp_le : 1 / (S' : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ S'))
      (by positivity)
    have hrpow_le : (n : ℝ) ^ (1 / (S' : ℝ)) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    exact Nat.floor_le_of_le hrpow_le
  have hsupp :
      (setBer((Finset.Icc 1 n : Set ℕ), p)).real {S : Set ℕ | IsProductSchur S r} =
        (setBer((Finset.Icc 1 n : Set ℕ), p)).real
          {S : Set ℕ | IsProductSchur S r ∧ S ⊆ (Finset.Icc 1 n : Set ℕ)} := by
    rw [measureReal_def, setBernoulli_apply_eq_apply_subsets, ← measureReal_def]
    rfl
  rw [hsupp]
  have hsub_ev :
      {S : Set ℕ | IsProductSchur S r ∧ S ⊆ (Finset.Icc 1 n : Set ℕ)} ⊆
        {S : Set ℕ | ¬ Disjoint ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) S} := by
    intro S ⟨hSchur, hSub⟩ hDisj
    exact not_isProductSchur_of_disjoint_initial_Icc hr hSub hDisj hSchur
  calc
    (setBer((Finset.Icc 1 n : Set ℕ), p)).real
        {S : Set ℕ | IsProductSchur S r ∧ S ⊆ (Finset.Icc 1 n : Set ℕ)}
        ≤ (setBer((Finset.Icc 1 n : Set ℕ), p)).real
          {S : Set ℕ | ¬ Disjoint ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) S} :=
      measureReal_mono hsub_ev
    _ ≤ (m : ℝ) * (p : ℝ) := setBernoulli_real_not_disjoint_Icc_le hmn p
    _ ≤ (n : ℝ) ^ (1 / (S' : ℝ)) * (p : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ p.2.1
      exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Multicolor `(0)`-statement: for every `r ≥ 2` and `p = o(n^{-1/S'(r)})`, the random subset
`[n]_p` is `r`-product-Schur with probability tending to `0` as `n → ∞`. -/
theorem theorem_more_colors_zero {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (doubleSumSchurNumber r : ℝ)))) :
    Tendsto
      (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | IsProductSchur S r})
      atTop (𝓝 0) := by
  have hr1 : 1 ≤ r := by omega
  have hdiv : Tendsto
      (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ) ^ (-(1 / (doubleSumSchurNumber r : ℝ))))
      atTop (𝓝 0) := hp.tendsto_div_nhds_zero
  have hprod : Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / (doubleSumSchurNumber r : ℝ)) * (p n : ℝ))
      atTop (𝓝 0) := by
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_inv_eq_mul, mul_comm]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hprod
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact setBernoulli_real_isProductSchur_le_rpow_mul hr1 hn (p n)

end LogarithmicBlocks

/-! ### 2. Geometric-progression patterns and the multicolor `(1)`-statement -/

section GeometricPatterns

/-- The geometric-progression pattern `U_x = {x, x^2, ..., x^{S(r)}}` associated with base `x` and
`r` colors. -/
noncomputable def powPattern (r x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.schurNumber r)).image fun i ↦ x ^ i

/-- Definitional equality for `powPattern`. -/
theorem powPattern_def (r x : ℕ) :
    powPattern r x = (Finset.Icc 1 (Nat.schurNumber r)).image fun i ↦ x ^ i := by rfl

/-- For `2 ≤ x`, `powPattern r x` has cardinality `Nat.schurNumber r`. -/
theorem card_powPattern (r : ℕ) {x : ℕ} (hx : 2 ≤ x) :
    #(powPattern r x) = Nat.schurNumber r := by
  have hinj : Function.Injective (fun i : ℕ ↦ x ^ i) :=
    StrictMono.injective fun _ _ hab ↦ Nat.pow_lt_pow_right (by omega : 1 < x) hab
  rw [powPattern_def, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  have hpos := (Nat.isSchurRamsey_iff.mp (Nat.isSchurRamsey_schurNumber r)).1
  omega

/-- For `2 ≤ x ≤ ⌊n^{1/S(r)}⌋`, `powPattern r x ⊆ {1, ..., n}`. -/
theorem powPattern_subset_Icc {r n x : ℕ} (hx2 : 2 ≤ x)
    (hxn : x ≤ ⌊(n : ℝ) ^ (1 / (Nat.schurNumber r : ℝ))⌋₊) :
    (powPattern r x : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) := by
  set S_r : ℕ := Nat.schurNumber r
  have hSr_pos : 0 < S_r := (Nat.isSchurRamsey_iff.mp (Nat.isSchurRamsey_schurNumber r)).1
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hx_le_rpow : (x : ℝ) ≤ (n : ℝ) ^ (1 / (S_r : ℝ)) :=
    (Nat.le_floor_iff (Real.rpow_nonneg hn_nonneg _)).mp hxn
  have hx_pow_le : x ^ S_r ≤ n := by
    have hcast : ((x ^ S_r : ℕ) : ℝ) ≤ (n : ℝ) := by
      calc
        ((x ^ S_r : ℕ) : ℝ) = (x : ℝ) ^ S_r := Nat.cast_pow x S_r
        _ ≤ ((n : ℝ) ^ (1 / (S_r : ℝ))) ^ S_r :=
          pow_le_pow_left₀ (Nat.cast_nonneg x) hx_le_rpow S_r
        _ = (n : ℝ) ^ ((1 / (S_r : ℝ)) * (S_r : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
        _ = (n : ℝ) := by
          have hSr_ne : (S_r : ℝ) ≠ 0 := by positivity
          rw [one_div_mul_cancel hSr_ne, Real.rpow_one]
    exact Nat.cast_le.mp hcast
  intro z hz
  rw [powPattern_def, Finset.coe_image, Set.mem_image] at hz
  obtain ⟨i, hi, rfl⟩ := hz
  obtain ⟨hi1, hiSr⟩ := Finset.mem_Icc.mp hi
  rw [Finset.mem_coe, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · calc
      1 ≤ x := by omega
      _ = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ i := Nat.pow_le_pow_right (by omega) hi1
  · exact (Nat.pow_le_pow_right (by omega) hiSr).trans hx_pow_le

/-- Every pattern `powPattern r x` is `r`-product-Schur. -/
theorem isProductSchur_powPattern (r x : ℕ) :
    IsProductSchur (powPattern r x : Set ℕ) r := by
  rw [powPattern_def, Finset.coe_image]
  exact isProductSchur_pow_Icc_of_isSchurRamsey (Nat.isSchurRamsey_schurNumber r)

private lemma exists_pairwiseDisjoint_cover {α β : Type*}
    (V : Finset α) (U : α → Finset β) (hU : ∀ x ∈ V, (U x).Nonempty) :
    ∃ X ⊆ V, (X : Set α).PairwiseDisjoint U ∧ ∀ x ∈ V, ∃ y ∈ X, ¬ Disjoint (U x) (U y) := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, by simp, fun _ hx ↦ absurd hx (by simp)⟩
  | insert a s _ha ih =>
    obtain ⟨X, hXs, hXdisj, hXcov⟩ := ih (fun x hx ↦ hU x (Finset.mem_insert_of_mem hx))
    by_cases hhit : ∃ y ∈ X, ¬ Disjoint (U a) (U y)
    · refine ⟨X, hXs.trans (Finset.subset_insert a s), hXdisj, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hhit
      · exact hXcov x hxs
    · push Not at hhit
      refine ⟨insert a X, Finset.insert_subset_insert a hXs, ?_, fun x hx ↦ ?_⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hXdisj, fun y hy _ ↦ hhit y hy⟩
      · rcases Finset.mem_insert.mp hx with hxa | hxs
        · subst hxa
          obtain ⟨z, hz⟩ := hU x (Finset.mem_insert_self x s)
          exact ⟨x, Finset.mem_insert_self x X, Finset.not_disjoint_iff.mpr ⟨z, hz, hz⟩⟩
        · obtain ⟨y, hyX, hnd⟩ := hXcov x hxs
          exact ⟨y, Finset.mem_insert_of_mem hyX, hnd⟩

private lemma card_filter_not_disjoint_powPattern_le (r M y : ℕ) :
    #((Finset.Icc 2 M).filter fun x ↦ ¬ Disjoint (powPattern r x) (powPattern r y)) ≤
      (Nat.schurNumber r) ^ 2 := by
  classical
  set S_r : ℕ := Nat.schurNumber r
  let B : Finset ℕ :=
    (Finset.Icc 2 M).filter fun x ↦ ¬ Disjoint (powPattern r x) (powPattern r y)
  let P : Finset (ℕ × ℕ) := Finset.Icc 1 S_r ×ˢ Finset.Icc 1 S_r
  have hex : ∀ x ∈ B, ∃ ij ∈ P, x ^ ij.1 = y ^ ij.2 := by
    intro x hx
    have hnd : ¬ Disjoint (powPattern r x) (powPattern r y) := (Finset.mem_filter.mp hx).2
    obtain ⟨z, hzx, hzy⟩ := Finset.not_disjoint_iff.mp hnd
    rw [powPattern_def, Finset.mem_image] at hzx hzy
    obtain ⟨i, hi, rfl⟩ := hzx
    obtain ⟨j, hj, hyj⟩ := hzy
    exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, hyj.symm⟩
  let f : ℕ → ℕ × ℕ := fun x ↦
    if h : ∃ ij ∈ P, x ^ ij.1 = y ^ ij.2 then Classical.choose h else (0, 0)
  have hf_eq : ∀ {x : ℕ} (h : ∃ ij ∈ P, x ^ ij.1 = y ^ ij.2), f x = Classical.choose h := by
    intro x h
    dsimp [f]
    split_ifs
    rfl
  have hmaps : Set.MapsTo f (B : Set ℕ) (P : Set (ℕ × ℕ)) := by
    intro x hxB
    have h := hex x hxB
    rw [Finset.mem_coe, hf_eq h]
    exact (Classical.choose_spec h).1
  have hinj : Set.InjOn f (B : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    have h₁ := hex x₁ hx₁
    have h₂ := hex x₂ hx₂
    set ij := Classical.choose h₁
    have hijP : ij ∈ P := (Classical.choose_spec h₁).1
    have hpow₁ : x₁ ^ ij.1 = y ^ ij.2 := (Classical.choose_spec h₁).2
    have hchoose_eq : Classical.choose h₂ = ij := by rw [← hf_eq h₂, ← hfeq, hf_eq h₁]
    have hpow₂ : x₂ ^ ij.1 = y ^ ij.2 := by
      simpa [hchoose_eq] using (Classical.choose_spec h₂).2
    have hi1 : 1 ≤ ij.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hijP).1).1
    have hpow_eq : x₁ ^ ij.1 = x₂ ^ ij.1 := hpow₁.trans hpow₂.symm
    have hinj_pow : Function.Injective (fun t : ℕ ↦ t ^ ij.1) :=
      StrictMono.injective fun _ _ hab ↦ Nat.pow_lt_pow_left hab (by omega : ij.1 ≠ 0)
    exact hinj_pow hpow_eq
  calc
    #B ≤ #P := Finset.card_le_card_of_injOn f hmaps hinj
    _ = #(Finset.Icc 1 S_r) * #(Finset.Icc 1 S_r) := Finset.card_product _ _
    _ = S_r ^ 2 := by
      rw [Nat.card_Icc, sq]
      simp

/-- Greedy extraction of pairwise-disjoint geometric-progression patterns: for every `r, M : ℕ`,
there exists `X ⊆ {2, ..., M}` such that `{powPattern r x}_{x ∈ X}` is pairwise disjoint and
`M - 1 ≤ #X * S(r) ^ 2`. -/
theorem exists_pairwiseDisjoint_powPattern_family (r M : ℕ) :
    ∃ X ⊆ Finset.Icc 2 M,
      (X : Set ℕ).PairwiseDisjoint (powPattern r) ∧
        M - 1 ≤ #X * (Nat.schurNumber r) ^ 2 := by
  classical
  have hne : ∀ x ∈ Finset.Icc 2 M, (powPattern r x).Nonempty := by
    intro x _
    have hpos := (Nat.isSchurRamsey_iff.mp (Nat.isSchurRamsey_schurNumber r)).1
    exact ⟨x ^ 1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hpos⟩, rfl⟩⟩
  obtain ⟨X, hXsub, hXdisj, hXcov⟩ :=
    exists_pairwiseDisjoint_cover (Finset.Icc 2 M) (powPattern r) hne
  refine ⟨X, hXsub, hXdisj, ?_⟩
  let B : ℕ → Finset ℕ := fun y ↦
    (Finset.Icc 2 M).filter fun x ↦ ¬ Disjoint (powPattern r x) (powPattern r y)
  have hcov : Finset.Icc 2 M ⊆ X.biUnion B := by
    intro x hx
    obtain ⟨y, hyX, hnd⟩ := hXcov x hx
    exact Finset.mem_biUnion.mpr ⟨y, hyX, Finset.mem_filter.mpr ⟨hx, hnd⟩⟩
  calc
    M - 1 ≤ #(Finset.Icc 2 M) := by simp
    _ ≤ #(X.biUnion B) := Finset.card_le_card hcov
    _ ≤ ∑ y ∈ X, #(B y) := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ X, (Nat.schurNumber r) ^ 2 :=
      Finset.sum_le_sum fun y _ ↦ card_filter_not_disjoint_powPattern_le r M y
    _ = #X * (Nat.schurNumber r) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]

/-- Multicolor `(1)`-statement: for every `r ≥ 2` and `n^{-1/S(r)^2} = o(p)`, the random subset
`[n]_p` is `r`-product-Schur asymptotically almost surely (`Pr([n]_p is r-product-Schur) → 1`). -/
theorem theorem_more_colors_one {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / ((Nat.schurNumber r : ℝ) ^ 2)))) =o[atTop]
      fun n : ℕ ↦ (p n : ℝ)) :
    Tendsto
      (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | IsProductSchur S r})
      atTop (𝓝 1) := by
  set S_r : ℕ := Nat.schurNumber r
  have hSr_ge2 : 2 ≤ S_r := by
    have hlow := Nat.three_pow_add_one_div_two_le_schurNumber r
    have hpow : 3 ^ 2 ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
    omega
  have hSr_pos : 0 < (S_r : ℝ) := by positivity
  have hSr_sq_pos : 0 < (S_r : ℝ) ^ 2 := by positivity
  let M : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ (1 / (S_r : ℝ))⌋₊
  choose X hX_sub hX_disj hX_card using fun n ↦ exists_pairwiseDisjoint_powPattern_family r (M n)
  have hexp_atTop : Tendsto (fun n : ℕ ↦ (#(X n) : ℝ) * (p n : ℝ) ^ S_r) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    let K : ℝ := 2 * (S_r : ℝ) ^ 2 * max B 1 + 1
    have hK_ge1 : 1 ≤ K := by
      dsimp [K]
      have : 0 ≤ 2 * (S_r : ℝ) ^ 2 * max B 1 := by positivity
      linarith
    have hK_pos : 0 < K := by positivity
    have hev_p :
        ∀ᶠ n : ℕ in atTop,
          ‖(n : ℝ) ^ (-(1 / ((S_r : ℝ) ^ 2)))‖ ≤ (1 / K) * ‖(p n : ℝ)‖ :=
      hp.bound (div_pos one_pos hK_pos)
    have hrpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (S_r : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (div_pos one_pos hSr_pos)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hev_p, hrpow_atTop.eventually (eventually_ge_atTop 4),
      eventually_ge_atTop 1] with n hp_bound hrpow4 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hp_ge : K * (n : ℝ) ^ (-(1 / ((S_r : ℝ) ^ 2))) ≤ (p n : ℝ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        Real.norm_of_nonneg (p n).2.1] at hp_bound
      have hmul := mul_le_mul_of_nonneg_left hp_bound hK_pos.le
      calc
        K * (n : ℝ) ^ (-(1 / ((S_r : ℝ) ^ 2)))
            ≤ K * ((1 / K) * (p n : ℝ)) := hmul
        _ = (p n : ℝ) := by field_simp [hK_pos.ne']
    have hp_pow_ge : K ^ S_r * (n : ℝ) ^ (-(1 / (S_r : ℝ))) ≤ (p n : ℝ) ^ S_r := by
      calc
        K ^ S_r * (n : ℝ) ^ (-(1 / (S_r : ℝ)))
            = K ^ S_r * ((n : ℝ) ^ (-(1 / ((S_r : ℝ) ^ 2)))) ^ S_r := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          congr 1
          field_simp [hSr_pos.ne']
        _ = (K * (n : ℝ) ^ (-(1 / ((S_r : ℝ) ^ 2)))) ^ S_r := (mul_pow _ _ _).symm
        _ ≤ (p n : ℝ) ^ S_r :=
          pow_le_pow_left₀ (mul_nonneg hK_pos.le (Real.rpow_nonneg hn_pos.le _)) hp_ge S_r
    have hM_ge4 : 4 ≤ M n := Nat.le_floor hrpow4
    have hX_real :
        (1 / (2 * (S_r : ℝ) ^ 2)) * (n : ℝ) ^ (1 / (S_r : ℝ)) ≤ (#(X n) : ℝ) := by
      have hcard_cast : ((M n - 1 : ℕ) : ℝ) ≤ (#(X n) : ℝ) * (S_r : ℝ) ^ 2 := by
        exact_mod_cast hX_card n
      have hMn_gt : (n : ℝ) ^ (1 / (S_r : ℝ)) - 1 < (M n : ℝ) := by
        have := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / (S_r : ℝ)))
        linarith
      have hsub_cast : ((M n - 1 : ℕ) : ℝ) = (M n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M n), Nat.cast_one]
      have half_le : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (S_r : ℝ)) ≤ (#(X n) : ℝ) * (S_r : ℝ) ^ 2 := by
        linarith
      calc
        (1 / (2 * (S_r : ℝ) ^ 2)) * (n : ℝ) ^ (1 / (S_r : ℝ))
            = ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / (S_r : ℝ))) / (S_r : ℝ) ^ 2 := by ring
        _ ≤ ((#(X n) : ℝ) * (S_r : ℝ) ^ 2) / (S_r : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right half_le hSr_sq_pos.le
        _ = (#(X n) : ℝ) := mul_div_cancel_right₀ _ hSr_sq_pos.ne'
    have hK_pow_ge : K ≤ K ^ S_r := le_self_pow₀ hK_ge1 (by omega : S_r ≠ 0)
    have hrpow_cancel :
        (n : ℝ) ^ (1 / (S_r : ℝ)) * (n : ℝ) ^ (-(1 / (S_r : ℝ))) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    calc
      B ≤ max B 1 := le_max_left B 1
      _ ≤ (1 / (2 * (S_r : ℝ) ^ 2)) * K := by
        dsimp [K]
        have hne : (S_r : ℝ) ^ 2 ≠ 0 := hSr_sq_pos.ne'
        have hpos_inv : 0 ≤ 1 / (2 * (S_r : ℝ) ^ 2) := by positivity
        calc
          max B 1 = (1 / (2 * (S_r : ℝ) ^ 2)) * (2 * (S_r : ℝ) ^ 2 * max B 1) := by
            field_simp [hne]
          _ ≤ (1 / (2 * (S_r : ℝ) ^ 2)) * (2 * (S_r : ℝ) ^ 2 * max B 1 + 1) := by
            linarith
      _ ≤ (1 / (2 * (S_r : ℝ) ^ 2)) * K ^ S_r :=
        mul_le_mul_of_nonneg_left hK_pow_ge (by positivity)
      _ = ((1 / (2 * (S_r : ℝ) ^ 2)) * (n : ℝ) ^ (1 / (S_r : ℝ))) *
            (K ^ S_r * (n : ℝ) ^ (-(1 / (S_r : ℝ)))) := by
        calc
          (1 / (2 * (S_r : ℝ) ^ 2)) * K ^ S_r
              = (1 / (2 * (S_r : ℝ) ^ 2)) * K ^ S_r *
                  ((n : ℝ) ^ (1 / (S_r : ℝ)) * (n : ℝ) ^ (-(1 / (S_r : ℝ)))) := by
            rw [hrpow_cancel, mul_one]
          _ = ((1 / (2 * (S_r : ℝ) ^ 2)) * (n : ℝ) ^ (1 / (S_r : ℝ))) *
                (K ^ S_r * (n : ℝ) ^ (-(1 / (S_r : ℝ)))) := by ring
      _ ≤ (#(X n) : ℝ) * (p n : ℝ) ^ S_r :=
        mul_le_mul hX_real hp_pow_ge (by positivity) (Nat.cast_nonneg _)
  have hexp_zero :
      Tendsto (fun n : ℕ ↦ Real.exp (-(#(X n) : ℝ) * (p n : ℝ) ^ S_r)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ -((#(X n) : ℝ) * (p n : ℝ) ^ S_r)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hexp_atTop
    have hcomp := Real.tendsto_exp_atBot.comp hneg
    refine hcomp.congr fun n ↦ ?_
    change Real.exp (-((#(X n) : ℝ) * (p n : ℝ) ^ S_r)) =
      Real.exp (-(#(X n) : ℝ) * (p n : ℝ) ^ S_r)
    ring_nf
  have hcompl_zero :
      Tendsto
        (fun n : ℕ ↦
          (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ¬ IsProductSchur S r})
        atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_) hexp_zero
    have hAu : ∀ x ∈ X n, (powPattern r x : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) := by
      intro x hx
      obtain ⟨hx2, hxM⟩ := Finset.mem_Icc.mp (hX_sub n hx)
      exact powPattern_subset_Icc hx2 hxM
    have hsub_ev :
        {S : Set ℕ | ¬ IsProductSchur S r} ⊆
          ⋂ x ∈ X n, {S : Set ℕ | ¬ ((powPattern r x : Set ℕ) ⊆ S)} := by
      intro S hnotS
      rw [Set.mem_iInter₂]
      intro x _ hsubS
      exact hnotS ((isProductSchur_powPattern r x).mono hsubS)
    have hp_pow_le1 : (p n : ℝ) ^ S_r ≤ 1 := pow_le_one₀ (p n).2.1 (p n).2.2
    have hone_sub_le : 1 - (p n : ℝ) ^ S_r ≤ Real.exp (-(p n : ℝ) ^ S_r) := by
      have := Real.add_one_le_exp (-(p n : ℝ) ^ S_r)
      linarith
    calc
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ¬ IsProductSchur S r}
          ≤ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
              (⋂ x ∈ X n, {S : Set ℕ | ¬ ((powPattern r x : Set ℕ) ⊆ S)}) :=
        measureReal_mono hsub_ev
      _ = ∏ x ∈ X n, (1 - (p n : ℝ) ^ #(powPattern r x)) :=
        setBernoulli_real_biInter_not_subset_of_pairwiseDisjoint _ (p n) (X n)
          (powPattern r) (hX_disj n) hAu
      _ = ∏ _x ∈ X n, (1 - (p n : ℝ) ^ S_r) := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        rw [card_powPattern r (Finset.mem_Icc.mp (hX_sub n hx)).1]
      _ = (1 - (p n : ℝ) ^ S_r) ^ #(X n) := Finset.prod_const _
      _ ≤ (Real.exp (-(p n : ℝ) ^ S_r)) ^ #(X n) :=
        pow_le_pow_left₀ (by linarith) hone_sub_le #(X n)
      _ = Real.exp (-(#(X n) : ℝ) * (p n : ℝ) ^ S_r) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have h1 :
      Tendsto
        (fun n : ℕ ↦
          1 - (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ¬ IsProductSchur S r})
        atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hcompl_zero
  rw [sub_zero] at h1
  refine h1.congr fun n ↦ ?_
  rw [setBernoulli_real_isProductSchur_compl]
  ring

/-- Combined multicolor threshold bounds: for any `r ≥ 2` and `p : ℕ → unitInterval`,
`Pr([n]_p is r-product-Schur) → 0` when `p = o(n^{-1/S'(r)})`, and
`Pr([n]_p is r-product-Schur) → 1` when `n^{-1/S(r)^2} = o(p)`. -/
theorem theorem_more_colors {r : ℕ} (hr : 2 ≤ r) (p : ℕ → unitInterval) :
    (((fun n : ℕ ↦ (p n : ℝ)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (doubleSumSchurNumber r : ℝ)))) →
      Tendsto
        (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | IsProductSchur S r})
        atTop (𝓝 0)) ∧
    (((fun n : ℕ ↦ (n : ℝ) ^ (-(1 / ((Nat.schurNumber r : ℝ) ^ 2)))) =o[atTop]
        fun n : ℕ ↦ (p n : ℝ)) →
      Tendsto
        (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | IsProductSchur S r})
        atTop (𝓝 1)) :=
  ⟨fun hp ↦ theorem_more_colors_zero hr hp, fun hp ↦ theorem_more_colors_one hr hp⟩

end GeometricPatterns

end Papers.arxiv_2512_04916
