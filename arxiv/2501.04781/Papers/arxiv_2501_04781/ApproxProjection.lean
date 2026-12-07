/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Maximiliano Lioi,
   Emilio Vilches, "Inexact Catching-Up Algorithm for Moreau's Sweeping Processes",
   arXiv:2501.04781, https://arxiv.org/abs/2501.04781. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04781.Defs

import Mathlib.Tactic.TFAE

/-!
# Proximal Subdifferential Estimates for Approximate Projections

Formalization of Lemmas 2.4 and 2.8 of Garrido–Lioi–Vilches (`arXiv:2501.04781`) in a complete
real Hilbert space `H`:

1. **Hilbert-space Borwein–Preiss smooth variational principle**:
   - `hilbert_borweinPreiss_variational` and `tsum_weighted_norm_le`: smooth quadratic perturbation
     minimizers on closed subsets of a complete real Hilbert space producing proximal normals.
2. **Proximal subdifferential estimates for approximate projections**:
   - Lemma 2.4 (`exists_approxProj_proximalSubdiff_infDist`): locating
     `v ∈ approxProj S ε x` near `z ∈ approxProj S ε x` with
     `x - z ∈ (4 * √ε + d_S(x)) • ∂_P d_S(v) + 3 * √ε • 𝔹`.
   - Lemma 2.8 (`exists_approxProj_proximalSubdiff_infDist_of_mem_approxProjEta`): extension to
     `z ∈ approxProjEta S ε η x` with
     `ε' = ε + 2 * η * (d_S(x) + √ε) + η ^ 2`.

## Main declarations

- `Papers.arxiv_2501_04781.hilbert_borweinPreiss_variational`
- `Papers.arxiv_2501_04781.tsum_weighted_norm_le`
- `Papers.arxiv_2501_04781.exists_approxProj_proximalSubdiff_infDist`
- `Papers.arxiv_2501_04781.exists_approxProj_proximalSubdiff_infDist_of_mem_approxProjEta`

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Lemma 2.4: `exists_approxProj_proximalSubdiff_infDist`.
  - Lemma 2.8:
    `exists_approxProj_proximalSubdiff_infDist_of_mem_approxProjEta`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

/-! ### Scalar Arithmetic Helpers -/

section ScalarHelpers

private lemma real_le_sq_add_one (x : ℝ) : x ≤ x ^ 2 + 1 := by
  have h : 0 ≤ (2 * x - 1) ^ 2 + 3 := add_nonneg (sq_nonneg _) (by norm_num)
  have hexp : (2 * x - 1) ^ 2 + 3 = 4 * (x ^ 2 - x + 1) := by ring
  linarith

private lemma real_amgm_half (t x : ℝ) (ht : 0 < t) :
    x ≤ (t / 2) * x ^ 2 + 1 / (2 * t) := by
  have hsq : 0 ≤ (t * x - 1) ^ 2 := sq_nonneg (t * x - 1)
  have hdiv : 2 * t * (1 / (2 * t)) = 1 := mul_div_cancel₀ 1 (by positivity)
  have hexp : (t * x - 1) ^ 2 = t ^ 2 * x ^ 2 - 2 * t * x + 1 := by ring
  have h1 : 2 * t * ((t / 2) * x ^ 2) = t ^ 2 * x ^ 2 := by ring
  have hmul : 2 * t * x ≤ 2 * t * ((t / 2) * x ^ 2 + 1 / (2 * t)) := by
    calc 2 * t * x ≤ t ^ 2 * x ^ 2 + 1 := by linarith
      _ = 2 * t * ((t / 2) * x ^ 2) + 2 * t * (1 / (2 * t)) := by rw [h1, hdiv]
      _ = 2 * t * ((t / 2) * x ^ 2 + 1 / (2 * t)) := by ring
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma summable_half_pow_real :
    Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) := by
  have h : (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) = fun i ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ i := by
    ext i; ring
  rw [h]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma tsum_half_pow_real :
    (∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1)) = 1 := by
  have h : (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) = fun i ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ i := by
    ext i; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

private lemma summable_quarter_pow_real :
    Summable (fun i : ℕ ↦ (4 : ℝ)⁻¹ ^ (i + 1)) := by
  have h : (fun i : ℕ ↦ (4 : ℝ)⁻¹ ^ (i + 1)) = fun i ↦ (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ i := by
    ext i; ring
  rw [h]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma tsum_quarter_pow_real :
    (∑' i : ℕ, (4 : ℝ)⁻¹ ^ (i + 1)) = 1 / 3 := by
  have h : (fun i : ℕ ↦ (4 : ℝ)⁻¹ ^ (i + 1)) = fun i ↦ (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ i := by
    ext i; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

end ScalarHelpers

/-! ### Hilbert-Space Borwein–Preiss Smooth Variational Principle -/

section BorweinPreiss

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sub_sq_sub_norm_sub_sq (a b c : H) :
    ‖b - c‖ ^ 2 - ‖a - c‖ ^ 2 = 2 * ⟪a - c, b - a⟫ + ‖b - a‖ ^ 2 := by
  have h : b - c = (a - c) + (b - a) := by abel
  rw [h, norm_add_sq_real]
  ring

private noncomputable def bpObj (u y₀ : H) (δ : ℝ) (ys : List H) (y : H) : ℝ :=
  ‖u - y‖ ^ 2 + ∑ i ∈ Finset.range ys.length,
    (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖y - ys.getD i y₀‖ ^ 2

omit [InnerProductSpace ℝ H] in
private lemma bpObj_nonneg (u y₀ : H) {δ : ℝ} (hδ : 0 ≤ δ) (ys : List H) (y : H) :
    0 ≤ bpObj u y₀ δ ys y :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)

omit [InnerProductSpace ℝ H] in
private lemma bpObj_append (u y₀ : H) (δ : ℝ) (ys : List H) (z y : H) :
    bpObj u y₀ δ (ys ++ [z]) y =
      bpObj u y₀ δ ys y + (2 : ℝ)⁻¹ ^ (ys.length + 1) * δ * ‖y - z‖ ^ 2 := by
  unfold bpObj
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, ← add_assoc]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ ?_)) ?_
  · have hi' : i < ys.length := Finset.mem_range.mp hi
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (l₁ := ys) (l₂ := [z]) hi']
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]

omit [InnerProductSpace ℝ H] in
private lemma exists_bp_step {S : Set H} (hS : S.Nonempty) (u y₀ : H) {δ : ℝ} (hδ : 0 ≤ δ)
    (ys : List H) {τ : ℝ} (hτ : 0 < τ) :
    ∃ z ∈ S, ∀ y ∈ S, bpObj u y₀ δ ys z ≤ bpObj u y₀ δ ys y + τ := by
  let m : ℝ := ⨅ w : S, bpObj u y₀ δ ys w.1
  have hm_bdd : BddBelow (range fun w : S ↦ bpObj u y₀ δ ys w.1) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact bpObj_nonneg u y₀ hδ ys w.1⟩
  have hne : Nonempty S := hS.to_subtype
  obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right m hτ)
  refine ⟨w.1, w.2, fun y hy ↦ ?_⟩
  have hm_le : m ≤ bpObj u y₀ δ ys y := ciInf_le hm_bdd ⟨y, hy⟩
  linarith

private noncomputable def bpChoose {S : Set H} (hS : S.Nonempty) (u y₀ : H) {δ : ℝ} (hδ : 0 ≤ δ)
    (ys : List H) {τ : ℝ} (hτ : 0 < τ) : H :=
  Classical.choose (exists_bp_step hS u y₀ hδ ys hτ)

omit [InnerProductSpace ℝ H] in
private lemma bpChoose_mem {S : Set H} (hS : S.Nonempty) (u y₀ : H) {δ : ℝ} (hδ : 0 ≤ δ)
    (ys : List H) {τ : ℝ} (hτ : 0 < τ) :
    bpChoose hS u y₀ hδ ys hτ ∈ S :=
  (Classical.choose_spec (exists_bp_step hS u y₀ hδ ys hτ)).1

omit [InnerProductSpace ℝ H] in
private lemma bpChoose_spec {S : Set H} (hS : S.Nonempty) (u y₀ : H) {δ : ℝ} (hδ : 0 ≤ δ)
    (ys : List H) {τ : ℝ} (hτ : 0 < τ) (y : H) (hy : y ∈ S) :
    bpObj u y₀ δ ys (bpChoose hS u y₀ hδ ys hτ) ≤ bpObj u y₀ δ ys y + τ :=
  (Classical.choose_spec (exists_bp_step hS u y₀ hδ ys hτ)).2 y hy

private noncomputable def bpSeqList {S : Set H} (hS : S.Nonempty) (u y₀ : H)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) : ℕ → List H
  | 0 => [y₀]
  | k + 1 =>
    let ys := bpSeqList hS u y₀ hδ hτ k
    ys ++ [bpChoose hS u y₀ hδ.le ys
      (mul_pos (pow_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) (k + 1)) hτ)]

omit [InnerProductSpace ℝ H] in
private lemma bpSeqList_length {S : Set H} (hS : S.Nonempty) (u y₀ : H)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    ∀ k : ℕ, (bpSeqList hS u y₀ hδ hτ k).length = k + 1
  | 0 => rfl
  | k + 1 => by
    rw [bpSeqList, List.length_append, List.length_singleton, bpSeqList_length hS u y₀ hδ hτ k]

omit [InnerProductSpace ℝ H] in
private lemma bpSeqList_prefix {S : Set H} (hS : S.Nonempty) (u y₀ : H)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    ∀ k m : ℕ, k ≤ m → ∀ i < k + 1,
      (bpSeqList hS u y₀ hδ hτ m).getD i y₀ = (bpSeqList hS u y₀ hδ hτ k).getD i y₀ := by
  intro k m hkm
  induction m, hkm using Nat.le_induction with
  | base => intro _ _; rfl
  | succ m hm ih =>
    intro i hi
    have hlen : i < (bpSeqList hS u y₀ hδ hτ m).length := by rw [bpSeqList_length]; omega
    rw [bpSeqList, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen,
      ← List.getD_eq_getElem?_getD]
    exact ih i hi

omit [InnerProductSpace ℝ H] in
private lemma bpSeq_mem {S : Set H} (hS : S.Nonempty) (u y₀ : H) (hy₀ : y₀ ∈ S)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    ∀ k : ℕ, (bpSeqList hS u y₀ hδ hτ k).getD k y₀ ∈ S
  | 0 => hy₀
  | k + 1 => by
    have hlen : (bpSeqList hS u y₀ hδ hτ k).length = k + 1 := bpSeqList_length hS u y₀ hδ hτ k
    rw [bpSeqList]
    simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact bpChoose_mem hS u y₀ hδ.le _ _

/-- Hilbert-space Borwein–Preiss smooth variational principle for `y ↦ ‖u - y‖ ^ 2` on a closed
subset `S` of a complete real Hilbert space. -/
theorem hilbert_borweinPreiss_variational [CompleteSpace H] {S : Set H} (hS : S.Nonempty)
    (hS_cl : IsClosed S) (u y₀ : H) (hy₀ : y₀ ∈ S) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ v ∈ S, ∃ y : ℕ → H, y 0 = y₀ ∧
      Summable (fun i ↦ ((2 : ℝ)⁻¹ ^ (i + 1) * δ) • (v - y i)) ∧
      Summable (fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2) ∧
      ‖u - v‖ ^ 2 + ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2 ≤ ‖u - y₀‖ ^ 2 + τ ∧
      (u - v) - ∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * δ) • (v - y i) ∈ proximalNormalCone S v := by
  let L : ℕ → List H := bpSeqList hS u y₀ hδ hτ
  let y : ℕ → H := fun k ↦ (L k).getD k y₀
  have hy0 : y 0 = y₀ := by simp [y, L, bpSeqList]
  have hyS : ∀ k, y k ∈ S := bpSeq_mem hS u y₀ hy₀ hδ hτ
  have hL_get : ∀ k i, i ≤ k → (L k).getD i y₀ = y i := fun k i hik ↦
    bpSeqList_prefix hS u y₀ hδ hτ i k hik i (Nat.lt_succ_self i)
  have hy_succ : ∀ k : ℕ,
      y (k + 1) = bpChoose hS u y₀ hδ.le (L k)
        (mul_pos (pow_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) (k + 1)) hτ) := by
    intro k
    have hlen : (bpSeqList hS u y₀ hδ hτ k).length = k + 1 := bpSeqList_length hS u y₀ hδ hτ k
    change (bpSeqList hS u y₀ hδ hτ (k + 1)).getD (k + 1) y₀ = _
    rw [bpSeqList]
    simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rfl
  have hL_succ : ∀ k : ℕ, L (k + 1) = L k ++ [y (k + 1)] := fun k ↦ by rw [hy_succ k]; rfl
  have hbp_eq : ∀ k, bpObj u y₀ δ (L k) (y k) =
      ‖u - y k‖ ^ 2 + ∑ i ∈ Finset.range (k + 1),
        (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖y k - y i‖ ^ 2 := by
    intro k
    unfold bpObj; rw [bpSeqList_length]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hL_get k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  have hstep : ∀ k : ℕ, ∀ z ∈ S,
      bpObj u y₀ δ (L k) (y (k + 1)) ≤ bpObj u y₀ δ (L k) z + (4 : ℝ)⁻¹ ^ (k + 1) * τ := by
    intro k z hz; rw [hy_succ k]; exact bpChoose_spec hS u y₀ hδ.le (L k) _ z hz
  have hval_k1 : ∀ k : ℕ, ∀ z ∈ S,
      bpObj u y₀ δ (L (k + 1)) (y (k + 1)) ≤
        bpObj u y₀ δ (L k) z + (4 : ℝ)⁻¹ ^ (k + 1) * τ := by
    intro k z hz
    rw [hL_succ k, bpObj_append, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero]
    exact hstep k z hz
  have hbound_k : ∀ k : ℕ,
      bpObj u y₀ δ (L k) (y k) ≤
        ‖u - y₀‖ ^ 2 + (∑ i ∈ Finset.range k, (4 : ℝ)⁻¹ ^ (i + 1)) * τ := by
    intro k; induction k with
    | zero => rw [hbp_eq 0]; simp [hy0]
    | succ k ih => rw [Finset.sum_range_succ, add_mul]; linarith [hval_k1 k (y k) (hyS k)]
  have hgeom_step : ∀ k : ℕ,
      dist (y (k + 1)) (y (k + 2)) ≤ Real.sqrt (10 * τ / δ) * ((Real.sqrt 2)⁻¹) ^ (k + 1) := by
    intro k
    have hk2 : k + 1 + 1 = k + 2 := rfl
    have h1 := hstep (k + 1) (y (k + 1)) (hyS (k + 1))
    rw [hk2] at h1
    have h2 := hstep k (y (k + 2)) (hyS (k + 2))
    have heq_self : bpObj u y₀ δ (L (k + 1)) (y (k + 1)) = bpObj u y₀ δ (L k) (y (k + 1)) := by
      rw [hL_succ k, bpObj_append, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero]
    have heq_app := bpObj_append u y₀ δ (L k) (y (k + 1)) (y (k + 2))
    rw [← hL_succ k, bpSeqList_length, hk2] at heq_app
    have hdiff : (2 : ℝ)⁻¹ ^ (k + 2) * δ * ‖y (k + 2) - y (k + 1)‖ ^ 2 ≤
        10 * (4 : ℝ)⁻¹ ^ (k + 2) * τ := by
      have h4pow : (4 : ℝ)⁻¹ ^ (k + 1) = 4 * (4 : ℝ)⁻¹ ^ (k + 2) := by rw [pow_succ']; ring
      have h4mul : (4 : ℝ)⁻¹ ^ (k + 1) * τ = 4 * (4 : ℝ)⁻¹ ^ (k + 2) * τ := by
        linear_combination τ * h4pow
      have hnonneg_t : 0 ≤ (4 : ℝ)⁻¹ ^ (k + 2) * τ := by positivity
      linarith
    have hpow_id : (4 : ℝ)⁻¹ ^ (k + 2) =
        (2 : ℝ)⁻¹ ^ (k + 2) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (k + 1)) := by
      have hq : (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by norm_num
      rw [hq, mul_pow, pow_succ']
    have hpos_pow : 0 < (2 : ℝ)⁻¹ ^ (k + 2) * δ := by positivity
    have hsq_le : ‖y (k + 1) - y (k + 2)‖ ^ 2 ≤ (10 * τ / δ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [norm_sub_rev]
      have hcancel : ((2 : ℝ)⁻¹ ^ (k + 2) * δ) * ((10 * τ / δ) * (2 : ℝ)⁻¹ ^ (k + 1)) =
          20 * (4 : ℝ)⁻¹ ^ (k + 2) * τ := by
        have hd : δ * (10 * τ / δ) = 10 * τ := mul_div_cancel₀ _ hδ.ne'
        calc ((2 : ℝ)⁻¹ ^ (k + 2) * δ) * ((10 * τ / δ) * (2 : ℝ)⁻¹ ^ (k + 1))
            = ((2 : ℝ)⁻¹ ^ (k + 2) * (2 : ℝ)⁻¹ ^ (k + 1)) * (δ * (10 * τ / δ)) := by ring
          _ = ((2 : ℝ)⁻¹ ^ (k + 2) * (2 : ℝ)⁻¹ ^ (k + 1)) * (10 * τ) := by rw [hd]
          _ = 20 * ((2 : ℝ)⁻¹ ^ (k + 2) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (k + 1))) * τ := by ring
          _ = 20 * (4 : ℝ)⁻¹ ^ (k + 2) * τ := by rw [← hpow_id]
      have hnonneg_t : 0 ≤ (4 : ℝ)⁻¹ ^ (k + 2) * τ := by positivity
      have hmul : ((2 : ℝ)⁻¹ ^ (k + 2) * δ) * ‖y (k + 2) - y (k + 1)‖ ^ 2 ≤
          ((2 : ℝ)⁻¹ ^ (k + 2) * δ) * ((10 * τ / δ) * (2 : ℝ)⁻¹ ^ (k + 1)) := by linarith
      exact le_of_mul_le_mul_left hmul hpos_pow
    rw [dist_eq_norm]
    have hrt_sq : (Real.sqrt (10 * τ / δ) * ((Real.sqrt 2)⁻¹) ^ (k + 1)) ^ 2 =
        (10 * τ / δ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      have hrt2 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (k + 1) 2, pow_mul, hrt2]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith)
  have hr_lt : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hcauchy_shift : CauchySeq (fun k ↦ y (k + 1)) := by
    refine cauchySeq_of_le_geometric (Real.sqrt 2)⁻¹
      (Real.sqrt (10 * τ / δ) * (Real.sqrt 2)⁻¹) hr_lt fun k ↦ ?_
    calc dist (y (k + 1)) (y (k + 2))
        ≤ Real.sqrt (10 * τ / δ) * ((Real.sqrt 2)⁻¹) ^ (k + 1) := hgeom_step k
      _ = Real.sqrt (10 * τ / δ) * (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹) ^ k := by
          rw [pow_succ']; ring
  obtain ⟨v, hv_tend_shift⟩ := cauchySeq_tendsto_of_complete hcauchy_shift
  have hv_tend : Tendsto y atTop (𝓝 v) := (tendsto_add_atTop_iff_nat 1).mp hv_tend_shift
  have hvS : v ∈ S := hS_cl.mem_of_tendsto hv_tend (Eventually.of_forall hyS)
  obtain ⟨C, hC⟩ := (hv_tend.cauchySeq.isBounded_range).exists_norm_le
  have hvy_bdd : ∀ i : ℕ, ‖v - y i‖ ≤ ‖v‖ + C := fun i ↦
    (norm_sub_le v (y i)).trans (add_le_add_right (hC (y i) ⟨i, rfl⟩) ‖v‖)
  have hsum_vec : Summable (fun i ↦ ((2 : ℝ)⁻¹ ^ (i + 1) * δ) • (v - y i)) := by
    refine Summable.of_norm_bounded (g := fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) * (δ * (‖v‖ + C)))
      (summable_half_pow_real.mul_right _) fun i ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hvy_bdd i) hδ.le) (by positivity)
  have hsum_z_fn : ∀ z : H, Summable (fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - y i‖ ^ 2) := by
    intro z
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
      (summable_half_pow_real.mul_right (δ * (‖z‖ + C) ^ 2))
    have h1 : ‖z - y i‖ ≤ ‖z‖ + C :=
      (norm_sub_le z (y i)).trans (add_le_add_right (hC (y i) ⟨i, rfl⟩) ‖z‖)
    have h2 : ‖z - y i‖ ^ 2 ≤ (‖z‖ + C) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h1)).mpr h1
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
  have hsum_sq := hsum_z_fn v
  have htau_sum : ∀ k, (∑ i ∈ Finset.range k, (4 : ℝ)⁻¹ ^ (i + 1)) * τ ≤ τ := fun k ↦ by
    have hle : ∑ i ∈ Finset.range k, (4 : ℝ)⁻¹ ^ (i + 1) ≤ 1 :=
      (summable_quarter_pow_real.sum_le_tsum (Finset.range k) fun _ _ ↦ by positivity).trans
        (by rw [tsum_quarter_pow_real]; norm_num)
    exact (mul_le_mul_of_nonneg_right hle hτ.le).trans_eq (one_mul τ)
  have htend_fin : ∀ {s : ℕ → H}, Tendsto s atTop (𝓝 v) → ∀ N : ℕ,
      Tendsto (fun k : ℕ ↦ ‖u - s k‖ ^ 2 +
        ∑ i ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖s k - y i‖ ^ 2)
        atTop (𝓝 (‖u - v‖ ^ 2 +
          ∑ i ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2)) := by
    intro s hs N
    refine ((continuous_const.sub continuous_id).norm.pow 2 |>.tendsto v |>.comp hs).add ?_
    induction Finset.range N using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((((continuous_id.sub continuous_const).norm.pow 2).const_mul _).tendsto v |>.comp
        hs).add ih
  have hN_le : ∀ N : ℕ,
      ‖u - v‖ ^ 2 + ∑ i ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2 ≤
        ‖u - y₀‖ ^ 2 + τ := by
    intro N
    refine le_of_tendsto (htend_fin hv_tend N) ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hsub : ∑ i ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖y k - y i‖ ^ 2 ≤
        ∑ i ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖y k - y i‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ by positivity
    have hbk := hbound_k k
    rw [hbp_eq k] at hbk
    linarith [htau_sum k]
  have htsum_bound :
      ‖u - v‖ ^ 2 + ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2 ≤ ‖u - y₀‖ ^ 2 + τ :=
    le_of_tendsto (tendsto_const_nhds.add hsum_sq.hasSum.tendsto_sum_nat)
      (Eventually.of_forall hN_le)
  have hmin : ∀ z ∈ S,
      ‖u - v‖ ^ 2 + ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2 ≤
        ‖u - z‖ ^ 2 + ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - y i‖ ^ 2 := by
    intro z hz
    have hmin_N : ∀ N : ℕ,
        ‖u - v‖ ^ 2 + ∑ i ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2 ≤
          ‖u - z‖ ^ 2 + ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - y i‖ ^ 2 := by
      intro N
      have htend_rhs : Tendsto (fun k : ℕ ↦
          ‖u - z‖ ^ 2 + ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - y i‖ ^ 2 +
            (4 : ℝ)⁻¹ ^ (k + 1) * τ)
          atTop (𝓝 (‖u - z‖ ^ 2 + ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - y i‖ ^ 2)) := by
        have hpow : Tendsto (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        have h4 : Tendsto (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ (k + 1) * τ) atTop (𝓝 0) := by
          simpa [pow_succ'] using (hpow.const_mul (4 : ℝ)⁻¹).mul_const τ
        simpa using tendsto_const_nhds.add h4
      refine le_of_tendsto_of_tendsto (htend_fin hv_tend_shift N) htend_rhs ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hsub : ∑ i ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖y (k + 1) - y i‖ ^ 2 ≤
          ∑ i ∈ Finset.range (k + 2), (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖y (k + 1) - y i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ ↦ by positivity
      have hvk1 := hval_k1 k z hz
      rw [hbp_eq (k + 1)] at hvk1
      have hsum_le := (hsum_z_fn z).sum_le_tsum (Finset.range (k + 1)) fun _ _ ↦ by positivity
      have hzk : bpObj u y₀ δ (L k) z ≤
          ‖u - z‖ ^ 2 + ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - y i‖ ^ 2 := by
        unfold bpObj; rw [bpSeqList_length]
        have heq_z : ∑ i ∈ Finset.range (k + 1),
            (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - (L k).getD i y₀‖ ^ 2 =
            ∑ i ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - y i‖ ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [hL_get k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
        linarith
      linarith
    exact le_of_tendsto (tendsto_const_nhds.add hsum_sq.hasSum.tendsto_sum_nat)
      (Eventually.of_forall hmin_N)
  refine ⟨v, hvS, y, hy0, hsum_vec, hsum_sq, htsum_bound, ?_⟩
  rw [mem_proximalNormalCone_iff]
  refine ⟨hvS, (1 + δ) / 2, by positivity, 1, zero_lt_one, fun z ⟨hzS, _⟩ ↦ ?_⟩
  have hz_min := hmin z hzS
  have htsum_diff :
      ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * (‖z - y i‖ ^ 2 - ‖v - y i‖ ^ 2) =
        (∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - y i‖ ^ 2) -
          (∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2) := by
    have heq : (fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) * δ * (‖z - y i‖ ^ 2 - ‖v - y i‖ ^ 2)) =
        fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - y i‖ ^ 2 -
          (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2 := by ext i; ring
    rw [heq]; exact (hsum_z_fn z).tsum_sub hsum_sq
  have hinner_hasSum : HasSum (fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) * δ * ⟪v - y i, z - v⟫)
      ⟪∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * δ) • (v - y i), z - v⟫ := by
    have hcont : Continuous fun q : H ↦ ⟪q, z - v⟫ := continuous_id.inner continuous_const
    let L_in : H →ₗ[ℝ] ℝ :=
      { toFun := fun q ↦ ⟪q, z - v⟫
        map_add' := fun a b ↦ inner_add_left a b _
        map_smul' := fun r a ↦ real_inner_smul_left a _ r }
    have hmap := hsum_vec.hasSum.map L_in hcont
    simpa [L_in, Function.comp_def, real_inner_smul_left, mul_assoc] using hmap
  have hquad_hasSum : HasSum (fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - v‖ ^ 2)
      (δ * ‖z - v‖ ^ 2) := by
    have h1 : HasSum (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) 1 :=
      tsum_half_pow_real ▸ summable_half_pow_real.hasSum
    have h2 := h1.mul_right (δ * ‖z - v‖ ^ 2)
    simpa [mul_assoc] using h2
  have hident :
      ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * (‖z - y i‖ ^ 2 - ‖v - y i‖ ^ 2) =
        2 * ⟪∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * δ) • (v - y i), z - v⟫ + δ * ‖z - v‖ ^ 2 := by
    have hterm : (fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) * δ * (‖z - y i‖ ^ 2 - ‖v - y i‖ ^ 2)) =
        fun i ↦ 2 * ((2 : ℝ)⁻¹ ^ (i + 1) * δ * ⟪v - y i, z - v⟫) +
          (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - v‖ ^ 2 := by
      ext i
      rw [norm_sub_sq_sub_norm_sub_sq v z (y i)]
      ring
    rw [hterm]
    exact ((hinner_hasSum.mul_left 2).add hquad_hasSum).tsum_eq
  have hzu : ‖u - v‖ ^ 2 - ‖u - z‖ ^ 2 = 2 * ⟪u - v, z - v⟫ - ‖z - v‖ ^ 2 := by
    have h1 := norm_sub_sq_sub_norm_sub_sq v z u
    have h2 : ⟪v - u, z - v⟫ = -⟪u - v, z - v⟫ := by
      rw [← neg_sub u v, inner_neg_left]
    rw [norm_sub_rev v u, norm_sub_rev z u, h2] at h1
    linarith
  have hrearr : 2 * ⟪(u - v) - ∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * δ) • (v - y i), z - v⟫ ≤
      (1 + δ) * ‖z - v‖ ^ 2 := by
    rw [inner_sub_left]
    linarith [hz_min, htsum_diff, hident, hzu]
  linarith

/-- Norm bound `‖∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * δ) • (v - y i)‖ ≤ Real.sqrt (δ * B)` for the
Borwein–Preiss perturbation gradient. -/
theorem tsum_weighted_norm_le {v : H} {y : ℕ → H} {δ B : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B)
    (hsum_sq : Summable (fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2))
    (hsq : ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2 ≤ B) :
    ‖∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * δ) • (v - y i)‖ ≤ Real.sqrt (δ * B) := by
  have hsum_norm : Summable (fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
      (hsum_sq.add (summable_half_pow_real.mul_right δ))
    have hpow : 0 ≤ (2 : ℝ)⁻¹ ^ (i + 1) * δ := by positivity
    calc (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖
        ≤ (2 : ℝ)⁻¹ ^ (i + 1) * δ * (‖v - y i‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (real_le_sq_add_one ‖v - y i‖) hpow
      _ = (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2 + (2 : ℝ)⁻¹ ^ (i + 1) * δ := by ring
  have hsum_vec_norm : Summable (fun i ↦ ‖((2 : ℝ)⁻¹ ^ (i + 1) * δ) • (v - y i)‖) := by
    refine hsum_norm.congr fun i ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hnorm_le : ‖∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * δ) • (v - y i)‖ ≤
      ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ := by
    refine (norm_tsum_le_tsum_norm hsum_vec_norm).trans_eq ?_
    congr 1 with i
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hfor_t : ∀ t : ℝ, 0 < t →
      ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ≤ (t / 2) * B + δ / (2 * t) := by
    intro t ht
    have hmaj : Summable (fun i ↦
        (t / 2) * ((2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2) +
          (δ / (2 * t)) * (2 : ℝ)⁻¹ ^ (i + 1)) :=
      (hsum_sq.mul_left _).add (summable_half_pow_real.mul_left _)
    have hle_tsum : ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ≤
        ∑' i, ((t / 2) * ((2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2) +
          (δ / (2 * t)) * (2 : ℝ)⁻¹ ^ (i + 1)) := by
      refine hsum_norm.tsum_le_tsum (fun i ↦ ?_) hmaj
      have hpow : 0 ≤ (2 : ℝ)⁻¹ ^ (i + 1) * δ := by positivity
      calc (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖
          ≤ (2 : ℝ)⁻¹ ^ (i + 1) * δ * ((t / 2) * ‖v - y i‖ ^ 2 + 1 / (2 * t)) :=
            mul_le_mul_of_nonneg_left (real_amgm_half t ‖v - y i‖ ht) hpow
        _ = (t / 2) * ((2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2) +
              (δ / (2 * t)) * (2 : ℝ)⁻¹ ^ (i + 1) := by ring
    rw [(hsum_sq.mul_left _).tsum_add (summable_half_pow_real.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_half_pow_real, mul_one] at hle_tsum
    have hmul_B : (t / 2) * ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖v - y i‖ ^ 2 ≤ (t / 2) * B :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  by_cases hB0 : B = 0
  · subst hB0
    rw [mul_zero, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hfor_t (δ / (2 * ε)) (by positivity)
    have h2 : δ / (2 * (δ / (2 * ε))) = ε := by field_simp [hδ.ne', hε.ne']
    linarith [hnorm_le, h1]
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have h1 := hfor_t (Real.sqrt (δ / B)) (by positivity)
    have hid : (Real.sqrt (δ / B) / 2) * B + δ / (2 * Real.sqrt (δ / B)) =
        Real.sqrt (δ * B) := by
      have hne : Real.sqrt (δ / B) ≠ 0 := by positivity
      have hmul : 2 * Real.sqrt (δ / B) *
          ((Real.sqrt (δ / B) / 2) * B + δ / (2 * Real.sqrt (δ / B))) =
          2 * Real.sqrt (δ / B) * Real.sqrt (δ * B) := by
        calc 2 * Real.sqrt (δ / B) *
              ((Real.sqrt (δ / B) / 2) * B + δ / (2 * Real.sqrt (δ / B)))
            = B * Real.sqrt (δ / B) ^ 2 + δ := by field_simp [hne]
          _ = B * (δ / B) + δ := by rw [Real.sq_sqrt (by positivity)]
          _ = 2 * δ := by field_simp [hB_pos.ne']; norm_num
          _ = 2 * Real.sqrt (δ ^ 2) := by rw [Real.sqrt_sq hδ.le]
          _ = 2 * Real.sqrt ((δ / B) * (δ * B)) := by
              congr 2; field_simp [hB_pos.ne']
          _ = 2 * (Real.sqrt (δ / B) * Real.sqrt (δ * B)) := by
              rw [Real.sqrt_mul (by positivity)]
          _ = 2 * Real.sqrt (δ / B) * Real.sqrt (δ * B) := by ring
      exact mul_left_cancel₀ (by positivity) hmul
    linarith [hnorm_le, h1]

end BorweinPreiss

/-! ### Proximal Subdifferential Estimates for Approximate Projections (Lemmas 2.4 & 2.8) -/

section ApproxProjSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Lemma 2.4 (`arXiv:2501.04781`, Section 2)**: for nonempty closed `S : Set H`,
`x : H`, `0 < ε`, and `z ∈ approxProj S ε x`, there exists `v ∈ approxProj S ε x` with
`‖z - v‖ < 2 * Real.sqrt ε` and
`x - z ∈ (4 * Real.sqrt ε + Metric.infDist x S) • proximalSubdiff (fun u ↦ Metric.infDist u S) v`
`+ Metric.closedBall 0 (3 * Real.sqrt ε)`. -/
theorem exists_approxProj_proximalSubdiff_infDist
    {S : Set H} (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (x : H) {ε : ℝ} (hε : 0 < ε)
    {z : H} (hz : z ∈ approxProj S ε x) :
    ∃ v ∈ approxProj S ε x, ‖z - v‖ < 2 * Real.sqrt ε ∧
      x - z ∈ (4 * Real.sqrt ε + Metric.infDist x S) •
        proximalSubdiff (fun u ↦ Metric.infDist u S) v + Metric.closedBall 0 (3 * Real.sqrt ε) := by
  rw [mem_approxProj_iff] at hz
  obtain ⟨hzS, hz_lt⟩ := hz
  have hd_nonneg : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
  have hd_sq_le : Metric.infDist x S ^ 2 ≤ ‖x - z‖ ^ 2 := by
    have hd_le : Metric.infDist x S ≤ ‖x - z‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hzS
    exact (sq_le_sq₀ hd_nonneg (norm_nonneg _)).mpr hd_le
  have hτ_pos : 0 < (ε - (‖x - z‖ ^ 2 - Metric.infDist x S ^ 2)) / 2 := by linarith
  have hτ_lt : (‖x - z‖ ^ 2 - Metric.infDist x S ^ 2) +
      (ε - (‖x - z‖ ^ 2 - Metric.infDist x S ^ 2)) / 2 < ε := by linarith
  obtain ⟨v, hvS, y, hy0, _, hsum_sq, htsum_bound, hnorm_cone⟩ :=
    hilbert_borweinPreiss_variational hS_ne hS_cl x z hzS (by norm_num : (0 : ℝ) < 1 / 2) hτ_pos
  have hv_sq_ge : Metric.infDist x S ^ 2 ≤ ‖x - v‖ ^ 2 := by
    have hd_le : Metric.infDist x S ≤ ‖x - v‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hvS
    exact (sq_le_sq₀ hd_nonneg (norm_nonneg _)).mpr hd_le
  have hsum_sq_nonneg : 0 ≤ ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * (1 / 2) * ‖v - y i‖ ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  have hv_mem : v ∈ approxProj S ε x := by
    rw [mem_approxProj_iff]
    exact ⟨hvS, by linarith⟩
  have htsum_le_B : ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * (1 / 2) * ‖v - y i‖ ^ 2 ≤
      (‖x - z‖ ^ 2 - Metric.infDist x S ^ 2) +
        (ε - (‖x - z‖ ^ 2 - Metric.infDist x S ^ 2)) / 2 := by
    linarith
  have hterm0 : (1 / 4 : ℝ) * ‖v - z‖ ^ 2 ≤
      ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * (1 / 2) * ‖v - y i‖ ^ 2 := by
    have h0 := hsum_sq.le_tsum 0 fun _ _ ↦ by positivity
    simp only [zero_add, pow_one, hy0] at h0
    linarith
  have hzv_lt : ‖z - v‖ < 2 * Real.sqrt ε := by
    rw [norm_sub_rev]
    have hrt : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hsq : ‖v - z‖ ^ 2 < (2 * Real.sqrt ε) ^ 2 := by
      linarith [show (2 * Real.sqrt ε) ^ 2 = 4 * ε by linear_combination 4 * hrt]
    have hpos_rt : 0 < 2 * Real.sqrt ε := by positivity
    exact (sq_lt_sq₀ (norm_nonneg _) hpos_rt.le).mp hsq
  have hw_le : ‖∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * (1 / 2 : ℝ)) • (v - y i)‖ ≤ Real.sqrt ε := by
    have hw1 := tsum_weighted_norm_le (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)
      hsum_sq htsum_le_B
    have hrt : Real.sqrt ((1 / 2) * ((‖x - z‖ ^ 2 - Metric.infDist x S ^ 2) +
        (ε - (‖x - z‖ ^ 2 - Metric.infDist x S ^ 2)) / 2)) ≤ Real.sqrt ε :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hxv_lt : ‖x - v‖ < Metric.infDist x S + Real.sqrt ε := by
    have hrt : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hmem := (mem_approxProj_iff.mp hv_mem).2
    have hsq : ‖x - v‖ ^ 2 < (Metric.infDist x S + Real.sqrt ε) ^ 2 := by
      have : 0 ≤ 2 * Metric.infDist x S * Real.sqrt ε := by positivity
      linarith [show (Metric.infDist x S + Real.sqrt ε) ^ 2 =
        Metric.infDist x S ^ 2 + 2 * Metric.infDist x S * Real.sqrt ε + ε by
        linear_combination hrt]
    have hpos_rhs : 0 < Metric.infDist x S + Real.sqrt ε := by positivity
    exact (sq_lt_sq₀ (norm_nonneg _) hpos_rhs.le).mp hsq
  have hc_pos : 0 < 4 * Real.sqrt ε + Metric.infDist x S := by positivity
  have hζ_norm : ‖(4 * Real.sqrt ε + Metric.infDist x S)⁻¹ •
      ((x - v) - ∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * (1 / 2 : ℝ)) • (v - y i))‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
    have hsub : ‖(x - v) - ∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * (1 / 2 : ℝ)) • (v - y i)‖ ≤
        4 * Real.sqrt ε + Metric.infDist x S := by
      have := norm_sub_le (x - v) (∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * (1 / 2 : ℝ)) • (v - y i))
      linarith [Real.sqrt_nonneg ε]
    calc (4 * Real.sqrt ε + Metric.infDist x S)⁻¹ *
          ‖(x - v) - ∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * (1 / 2 : ℝ)) • (v - y i)‖
        ≤ (4 * Real.sqrt ε + Metric.infDist x S)⁻¹ * (4 * Real.sqrt ε + Metric.infDist x S) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hc_pos.le)
      _ = 1 := inv_mul_cancel₀ hc_pos.ne'
  have hζ_subdiff : (4 * Real.sqrt ε + Metric.infDist x S)⁻¹ •
      ((x - v) - ∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * (1 / 2 : ℝ)) • (v - y i)) ∈
        proximalSubdiff (fun u ↦ Metric.infDist u S) v := by
    rw [← proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist hvS]
    refine ⟨smul_mem_proximalNormalCone (inv_nonneg.mpr hc_pos.le) hnorm_cone, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hζ_norm
  set w := ∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * (1 / 2 : ℝ)) • (v - y i)
  have hdecomp :
      (4 * Real.sqrt ε + Metric.infDist x S) •
        ((4 * Real.sqrt ε + Metric.infDist x S)⁻¹ • ((x - v) - w)) + ((v - z) + w) = x - z := by
    rw [smul_inv_smul₀ hc_pos.ne']
    abel
  have hvz_lt : ‖v - z‖ < 2 * Real.sqrt ε := by rwa [norm_sub_rev] at hzv_lt
  refine ⟨v, hv_mem, hzv_lt,
    (4 * Real.sqrt ε + Metric.infDist x S) •
      ((4 * Real.sqrt ε + Metric.infDist x S)⁻¹ • ((x - v) - w)),
    Set.smul_mem_smul_set hζ_subdiff, (v - z) + w, ?_, hdecomp⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le (v - z) w).trans (by linarith)

/-- **Lemma 2.8 (`arXiv:2501.04781`, Section 2)**: extension of Lemma 2.4 to
`z ∈ approxProjEta S ε η x` with
`ε' = ε + 2 * η * (Metric.infDist x S + Real.sqrt ε) + η ^ 2`. -/
theorem exists_approxProj_proximalSubdiff_infDist_of_mem_approxProjEta
    {S : Set H} (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (x : H) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 ≤ η) {z : H} (hz : z ∈ approxProjEta S ε η x) :
    let ε' : ℝ := ε + 2 * η * (Metric.infDist x S + Real.sqrt ε) + η ^ 2
    ∃ v ∈ approxProj S ε' x, ‖z - v‖ < 2 * Real.sqrt ε' + η ∧
      x - z ∈ (4 * Real.sqrt ε' + Metric.infDist x S) •
        proximalSubdiff (fun u ↦ Metric.infDist u S) v +
        Metric.closedBall 0 (3 * Real.sqrt ε' + η) := by
  intro ε'
  obtain ⟨s, hs, b, hb, rfl⟩ := approxProjEta_subset_approxProj_add_closedBall hε hη x hz
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have hd_nonneg : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨v, hv_mem, hsv_lt, u, hu_sub, w, hw_ball, hxs_eq⟩ :=
    exists_approxProj_proximalSubdiff_infDist hS_ne hS_cl x hε'_pos hs
  rw [Metric.mem_closedBall, dist_zero_right] at hw_ball
  refine ⟨v, hv_mem, ?_, u, hu_sub, w - b, ?_, ?_⟩
  · have htri : ‖(s + b) - v‖ ≤ ‖b‖ + ‖s - v‖ := by
      have : (s + b) - v = b + (s - v) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_sub_le w b).trans (by linarith)
  · have : x - (s + b) = (x - s) - b := by abel
    rw [this, ← hxs_eq]
    module

end ApproxProjSubdiff

end Papers.arxiv_2501_04781
