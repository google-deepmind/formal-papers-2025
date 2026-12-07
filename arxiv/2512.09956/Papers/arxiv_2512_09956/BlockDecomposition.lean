module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Vanessa Jelmyer, "The
   Two-Step Property and the Mathematics of Musical Scale Size", arXiv:2512.09956 (v2),
   https://arxiv.org/abs/2512.09956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09956.ConvergentBlocks

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit $b_{i-1}$-Block Decomposition of Convergent Scales

This module formalizes the block-decomposition structure in Clader's convergent Pythagorean
scale theorem (`Theorem \ref{thm:old}` and line 405 in `2StepProperty.tex`):

- For every $i \ge 2$, the sorted $b_i$-note Pythagorean scale $P_{b_i}$ decomposes into
  $b_{i-1}$ blocks (`convergent_block_decomposition`):
  - **Type A** ($i$ odd): each block consists of either $k_i$ or $k_i - 1$ steps of size $I_i$
    followed by one step of size $J_i$;
  - **Type B** ($i$ even): each block consists of one step of size $J_i^{-1}$ followed by
    either $k_i$ or $k_i - 1$ steps of size $I_i^{-1}$.
- The cumulative boundary notes separating these $b_{i-1}$ blocks are precisely the notes of
  $P_{b_{i-1}}$ in increasing order.

## Main declarations

- `Papers.arxiv_2512_09956.blockBoundaryNotes`: cumulative boundary notes of a list of step
  blocks starting from `q₀`.
- `Papers.arxiv_2512_09956.IsValidBlockStepList`, `Papers.arxiv_2512_09956.IsTypeABlock`,
  `Papers.arxiv_2512_09956.IsTypeBBlock`: predicates characterizing valid Type A and Type B
  block step sequences (`isValidBlockStepList_iff_scaleBlockType`).
- `Papers.arxiv_2512_09956.convergent_block_decomposition`,
  `Papers.arxiv_2512_09956.convergent_block_decomposition_one`,
  `Papers.arxiv_2512_09956.convergent_block_decomposition_of_one_le`: exact $b_{i-1}$-block
  decomposition of $P_{b_i}$ for all $i \ge 1$ (`i = 1` degenerate case and `i ≥ 2` two-step
  cases).
- `Papers.arxiv_2512_09956.clader_convergent_theorem`: unified Clader convergent Pythagorean
  scale theorem for $i \ge 2$ (`HasTwoStepProperty` and Type A / Type B block decomposition).

## Source correspondence

- `2StepProperty.tex` (Section 2.2, Theorem `\ref{thm:old}`,
  lines 242–249, and block boundary remark at line 405).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_09956

/-- Cumulative boundary notes obtained by multiplying `q₀` by the successive products of step
ratios in each block. -/
def blockBoundaryNotes (q₀ : ℚ) : List (List ℚ) → List ℚ
  | [] => [q₀]
  | blk :: blks => q₀ :: blockBoundaryNotes (q₀ * blk.prod) blks

/-- Length of `blockBoundaryNotes q₀ blocks` is `blocks.length + 1`. -/
@[simp]
theorem length_blockBoundaryNotes (q₀ : ℚ) (blocks : List (List ℚ)) :
    (blockBoundaryNotes q₀ blocks).length = blocks.length + 1 := by
  induction blocks generalizing q₀ with
  | nil => rfl
  | cons blk blks ih => simp [blockBoundaryNotes, ih]

/-- A block step list `blk` has valid Type A form (`k_i` or `k_i - 1` steps of `I_i` followed by
one step of `J_i`, for odd `i`) or Type B form (one step of `J_i⁻¹` followed by `k_i` or
`k_i - 1` steps of `I_i⁻¹`, for even `i`). -/
noncomputable def IsValidBlockStepList (i : ℕ) (blk : List ℚ) : Prop :=
  ∃ m : ℕ, (m = cfDigit i ∨ m = cfDigit i - 1) ∧
    if Odd i then
      blk = List.replicate m (stepI i) ++ [stepJ i]
    else
      blk = (stepJ i)⁻¹ :: List.replicate m (stepI i)⁻¹

/-- A Type A block for index `i`: `k_i` or `k_i - 1` steps of size `I_i` followed by one
step of size `J_i`. -/
noncomputable def IsTypeABlock (i : ℕ) (blk : List ℚ) : Prop :=
  ∃ m : ℕ, (m = cfDigit i ∨ m = cfDigit i - 1) ∧
    blk = List.replicate m (stepI i) ++ [stepJ i]

/-- A Type B block for index `i`: one step of size `J_i⁻¹` followed by `k_i` or `k_i - 1`
steps of size `I_i⁻¹`. -/
noncomputable def IsTypeBBlock (i : ℕ) (blk : List ℚ) : Prop :=
  ∃ m : ℕ, (m = cfDigit i ∨ m = cfDigit i - 1) ∧
    blk = (stepJ i)⁻¹ :: List.replicate m (stepI i)⁻¹

/-- Characterization of `IsValidBlockStepList i blk` via `scaleBlockType i`. -/
theorem isValidBlockStepList_iff_scaleBlockType (i : ℕ) (blk : List ℚ) :
    IsValidBlockStepList i blk ↔
      match scaleBlockType i with
      | .typeA => IsTypeABlock i blk
      | .typeB => IsTypeBBlock i blk := by
  by_cases hodd : Odd i
  · simp [IsValidBlockStepList, IsTypeABlock, hodd]
  · have heven : Even i := Nat.not_odd_iff_even.mp hodd
    simp [IsValidBlockStepList, IsTypeBBlock, hodd, heven]

private lemma convDen_rec_sub_block {i : ℕ} (hi : 2 ≤ i) :
    convDen i = cfDigit i * convDen (i - 1) + convDen (i - 2) := by
  have hrec := convDen_add_two (i - 2)
  have h1 : i - 2 + 2 = i := by omega
  have h2 : i - 2 + 1 = i - 1 := by omega
  rw [h1, h2] at hrec
  exact hrec

private lemma convDen_sub_two_le_sub_one {i : ℕ} (hi : 2 ≤ i) :
    convDen (i - 2) ≤ convDen (i - 1) := by
  rcases eq_or_lt_of_le hi with rfl | hgt
  · rw [convNum_convDen_zero_one.2.1, convNum_convDen_zero_one.2.2.2]
  · have h := (convDen_lt_succ (i := i - 2) (by omega)).le
    have hidx : i - 2 + 1 = i - 1 := by omega
    rwa [hidx] at h

private lemma orbitExp_A_add_block {i : ℕ} (hodd : Odd i) (t m : ℕ)
    (hm : orbitExp i t + m * convDen (i - 1) < convDen i) :
    orbitExp i (t + m) = orbitExp i t + m * convDen (i - 1) ∧
    (∀ s < m, orbitStep i (t + s) = stepI i) := by
  have hA : ∀ u : ℕ, orbitExp i u = (u * convDen (i - 1)) % convDen i := by
    intro u; simp [orbitExp_def, hodd]
  rw [hA] at hm
  constructor
  · rw [hA, hA, Nat.add_mul, Nat.add_mod,
      Nat.mod_eq_of_lt (by omega : m * convDen (i - 1) < convDen i)]
    exact Nat.mod_eq_of_lt hm
  · intro s hs
    have hs1_mul : s * convDen (i - 1) + convDen (i - 1) ≤ m * convDen (i - 1) := by
      have h := Nat.mul_le_mul_right (convDen (i - 1)) (by omega : s + 1 ≤ m)
      linarith
    have hs_lt : orbitExp i (t + s) < convDen i - convDen (i - 1) := by
      rw [hA, Nat.add_mul, Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : s * convDen (i - 1) < convDen i),
        Nat.mod_eq_of_lt (by omega)]
      omega
    simp [orbitStep_def, hodd, hs_lt]

private lemma orbitExp_A_jump_block {i : ℕ} (hi : 2 ≤ i) (hodd : Odd i) (u : ℕ)
    (hge : convDen i - convDen (i - 1) ≤ orbitExp i u) :
    orbitExp i (u + 1) = orbitExp i u + convDen (i - 1) - convDen i ∧
    orbitStep i u = stepJ i := by
  have hlt_bi := orbitExp_lt (i := i) u
  have hb_lt : convDen (i - 1) < convDen i := by
    have h := convDen_lt_succ (i := i - 1) (by omega)
    have h1 : i - 1 + 1 = i := by omega
    rwa [h1] at h
  have hnot_lt : ¬orbitExp i u < convDen i - convDen (i - 1) := by omega
  have hA : ∀ v : ℕ, orbitExp i v = (v * convDen (i - 1)) % convDen i := by
    intro v; simp [orbitExp_def, hodd]
  refine ⟨?_, by simp [orbitStep_def, hodd, hnot_lt]⟩
  rw [hA] at hge hlt_bi
  rw [hA, hA, Nat.add_mul, one_mul, Nat.add_mod, Nat.mod_eq_of_lt hb_lt]
  have hge' : convDen i ≤ (u * convDen (i - 1)) % convDen i + convDen (i - 1) := by omega
  rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)]

private lemma orbitExp_B_jump_block {i : ℕ} (hi : 2 ≤ i) (heven : Even i) (t : ℕ)
    (hlt : orbitExp i t < convDen (i - 1)) :
    orbitExp i (t + 1) = orbitExp i t + (convDen i - convDen (i - 1)) ∧
    orbitStep i t = (stepJ i)⁻¹ := by
  have hnot : ¬Odd i := Nat.not_odd_iff_even.mpr heven
  have hb_le : convDen (i - 1) ≤ convDen i := by
    have h := (convDen_lt_succ (i := i - 1) (by omega)).le
    have h1 : i - 1 + 1 = i := by omega
    rwa [h1] at h
  have hdiff_lt : convDen i - convDen (i - 1) < convDen i :=
    Nat.sub_lt (convDen_pos i) (convDen_pos (i - 1))
  have hB : ∀ v : ℕ, orbitExp i v = (v * (convDen i - convDen (i - 1))) % convDen i := by
    intro v; simp [orbitExp_def, hnot]
  refine ⟨?_, by simp [orbitStep_def, hnot, hlt]⟩
  rw [hB] at hlt
  rw [hB, hB, Nat.add_mul, one_mul, Nat.add_mod, Nat.mod_eq_of_lt hdiff_lt]
  exact Nat.mod_eq_of_lt (by omega)

private lemma orbitExp_B_sub_block {i : ℕ} (heven : Even i) (u m : ℕ)
    (hm : m * convDen (i - 1) ≤ orbitExp i u) :
    orbitExp i (u + m) = orbitExp i u - m * convDen (i - 1) ∧
    (∀ s < m, orbitStep i (u + s) = (stepI i)⁻¹) := by
  have hnot : ¬Odd i := Nat.not_odd_iff_even.mpr heven
  have hB : ∀ v : ℕ, orbitExp i v = (v * (convDen i - convDen (i - 1))) % convDen i := by
    intro v; simp [orbitExp_def, hnot]
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨heq_m, hsteps_m⟩ := ih (by nlinarith)
    have hsucc_mul : (m + 1) * convDen (i - 1) = m * convDen (i - 1) + convDen (i - 1) := by ring
    have hge_pred : convDen (i - 1) ≤ orbitExp i (u + m) := by omega
    have hnot_lt : ¬orbitExp i (u + m) < convDen (i - 1) := by omega
    have hdiff_lt : convDen i - convDen (i - 1) < convDen i :=
      Nat.sub_lt (convDen_pos i) (convDen_pos (i - 1))
    have hstep_succ : orbitExp i (u + m + 1) = orbitExp i (u + m) - convDen (i - 1) := by
      rw [hB, hB, Nat.add_mul, one_mul, Nat.add_mod, Nat.mod_eq_of_lt hdiff_lt]
      have hmod_lt : ((u + m) * (convDen i - convDen (i - 1))) % convDen i < convDen i :=
        Nat.mod_lt _ (convDen_pos i)
      have hge_bi :
          convDen i ≤
            ((u + m) * (convDen i - convDen (i - 1))) % convDen i +
              (convDen i - convDen (i - 1)) := by
        rw [hB] at hge_pred heq_m; omega
      rw [Nat.mod_eq_sub_mod hge_bi]
      have hsub :
          ((u + m) * (convDen i - convDen (i - 1))) % convDen i +
            (convDen i - convDen (i - 1)) - convDen i =
          ((u + m) * (convDen i - convDen (i - 1))) % convDen i - convDen (i - 1) := by
        rw [hB] at hge_pred heq_m; omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_⟩
    · rw [← Nat.add_assoc, hstep_succ, heq_m, Nat.succ_mul, Nat.sub_sub]
    · intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
      · exact hsteps_m s hs'
      · simp [orbitStep_def, hnot, hnot_lt]

private lemma add_le_convDen_of_pos_exp {i t m : ℕ} (ht : t < convDen i)
    (hpos : ∀ s : ℕ, 1 ≤ s → s < m → 0 < orbitExp i (t + s)) :
    t + m ≤ convDen i := by
  by_contra hgt
  have hs1 : 1 ≤ convDen i - t := by omega
  have hs2 : convDen i - t < m := by omega
  have h0 := hpos (convDen i - t) hs1 hs2
  rw [Nat.add_sub_of_le ht.le, orbitExp_convDen] at h0
  exact lt_irrefl 0 h0

private lemma single_block_step {i t : ℕ} (hi : 2 ≤ i) (ht : t < convDen i)
    (he_lt : orbitExp i t < convDen (i - 1)) :
    ∃ (len : ℕ) (blk : List ℚ),
      1 ≤ len ∧
      t + len ≤ convDen i ∧
      IsValidBlockStepList i blk ∧
      (List.range len).map (fun s ↦ orbitStep i (t + s)) = blk ∧
      orbitExp i (t + len) =
        if Odd i then
          (orbitExp i t + (convDen (i - 1) - convDen (i - 2))) % convDen (i - 1)
        else
          (orbitExp i t + convDen (i - 2)) % convDen (i - 1) := by
  have hrec := convDen_rec_sub_block hi
  have hb0_pos := convDen_pos (i - 2)
  have hb1_pos := convDen_pos (i - 1)
  have hb0_le_b1 := convDen_sub_two_le_sub_one hi
  have hk1 := one_le_cfDigit i
  have hkmul : cfDigit i * convDen (i - 1) =
      (cfDigit i - 1) * convDen (i - 1) + convDen (i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1]
    rw [Nat.succ_mul]
  by_cases hodd : Odd i
  · simp only [hodd, ↓reduceIte]
    by_cases he_b0 : orbitExp i t < convDen (i - 2)
    · have hbound : orbitExp i t + cfDigit i * convDen (i - 1) < convDen i := by omega
      obtain ⟨heq_k, hst_k⟩ := orbitExp_A_add_block hodd t (cfDigit i) hbound
      obtain ⟨heq_j, hst_j⟩ := orbitExp_A_jump_block hi hodd (t + cfDigit i) (by omega)
      have htm : t + (cfDigit i + 1) ≤ convDen i :=
        add_le_convDen_of_pos_exp ht fun s hs1 hs2 ↦ by
          have hmul : 1 * convDen (i - 1) ≤ s * convDen (i - 1) := Nat.mul_le_mul_right _ hs1
          have hslt : s * convDen (i - 1) ≤ cfDigit i * convDen (i - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [(orbitExp_A_add_block hodd t s (by omega)).1]; omega
      refine ⟨cfDigit i + 1, List.replicate (cfDigit i) (stepI i) ++ [stepJ i],
        by omega, htm, ⟨cfDigit i, Or.inl rfl, by simp [hodd]⟩, ?_, ?_⟩
      · rw [List.range_succ, List.map_append, List.map_singleton, hst_j]
        congr 1
        refine List.ext_getElem (by simp) fun s hs1 hs2 ↦ ?_
        simp only [List.length_map, List.length_range] at hs1
        simp [hst_k s hs1]
      · rw [← Nat.add_assoc, heq_j, heq_k]
        have heq_sub : orbitExp i t + cfDigit i * convDen (i - 1) + convDen (i - 1) - convDen i =
            orbitExp i t + (convDen (i - 1) - convDen (i - 2)) := by omega
        rw [heq_sub, Nat.mod_eq_of_lt (by omega)]
    · set m := cfDigit i - 1
      have hbound : orbitExp i t + m * convDen (i - 1) < convDen i := by omega
      obtain ⟨heq_k, hst_k⟩ := orbitExp_A_add_block hodd t m hbound
      obtain ⟨heq_j, hst_j⟩ := orbitExp_A_jump_block hi hodd (t + m) (by omega)
      have htm : t + (m + 1) ≤ convDen i :=
        add_le_convDen_of_pos_exp ht fun s hs1 hs2 ↦ by
          have hmul : 1 * convDen (i - 1) ≤ s * convDen (i - 1) := Nat.mul_le_mul_right _ hs1
          have hslt : s * convDen (i - 1) ≤ m * convDen (i - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [(orbitExp_A_add_block hodd t s (by omega)).1]; omega
      refine ⟨m + 1, List.replicate m (stepI i) ++ [stepJ i],
        by omega, htm, ⟨m, Or.inr rfl, by simp [hodd]⟩, ?_, ?_⟩
      · rw [List.range_succ, List.map_append, List.map_singleton, hst_j]
        congr 1
        refine List.ext_getElem (by simp) fun s hs1 hs2 ↦ ?_
        simp only [List.length_map, List.length_range] at hs1
        simp [hst_k s hs1]
      · rw [← Nat.add_assoc, heq_j, heq_k]
        have heq_sub : orbitExp i t + m * convDen (i - 1) + convDen (i - 1) - convDen i =
            orbitExp i t - convDen (i - 2) := by omega
        have hge_mod : convDen (i - 1) ≤
            orbitExp i t + (convDen (i - 1) - convDen (i - 2)) := by omega
        rw [heq_sub, Nat.mod_eq_sub_mod hge_mod, Nat.mod_eq_of_lt (by omega)]
        omega
  · have heven : Even i := Nat.not_odd_iff_even.mp hodd
    simp only [hodd, ↓reduceIte]
    by_cases he_diff : orbitExp i t < convDen (i - 1) - convDen (i - 2)
    · set m := cfDigit i - 1
      obtain ⟨heq1, hst1⟩ := orbitExp_B_jump_block hi heven t (by omega)
      have hbound : m * convDen (i - 1) ≤ orbitExp i (t + 1) := by rw [heq1]; omega
      obtain ⟨heq_k, hst_k⟩ := orbitExp_B_sub_block heven (t + 1) m hbound
      have htm : t + (m + 1) ≤ convDen i :=
        add_le_convDen_of_pos_exp ht fun s hs1 hs2 ↦ by
          have hmul : (s - 1) * convDen (i - 1) ≤ m * convDen (i - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have hidx : t + s = t + 1 + (s - 1) := by omega
          rw [hidx, (orbitExp_B_sub_block heven (t + 1) (s - 1) (by omega)).1, heq1]; omega
      refine ⟨m + 1, (stepJ i)⁻¹ :: List.replicate m (stepI i)⁻¹,
        by omega, htm, ⟨m, Or.inr rfl, by simp [hodd]⟩, ?_, ?_⟩
      · rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, hst1, List.map_map]
        congr 1
        refine List.ext_getElem (by simp) fun s hs1 hs2 ↦ ?_
        simp only [List.length_map, List.length_range] at hs1
        have hidx : t + s.succ = t + 1 + s := by omega
        simp [Function.comp_apply, hidx, hst_k s hs1]
      · have hidx : t + (m + 1) = t + 1 + m := by omega
        rw [hidx, heq_k, heq1]
        have heq_add : orbitExp i t + (convDen i - convDen (i - 1)) - m * convDen (i - 1) =
            orbitExp i t + convDen (i - 2) := by omega
        rw [heq_add, Nat.mod_eq_of_lt (by omega)]
    · set m := cfDigit i
      obtain ⟨heq1, hst1⟩ := orbitExp_B_jump_block hi heven t (by omega)
      have hbound : m * convDen (i - 1) ≤ orbitExp i (t + 1) := by rw [heq1]; omega
      obtain ⟨heq_k, hst_k⟩ := orbitExp_B_sub_block heven (t + 1) m hbound
      have htm : t + (m + 1) ≤ convDen i :=
        add_le_convDen_of_pos_exp ht fun s hs1 hs2 ↦ by
          have hmul : (s - 1) * convDen (i - 1) ≤ (m - 1) * convDen (i - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have hidx : t + s = t + 1 + (s - 1) := by omega
          rw [hidx, (orbitExp_B_sub_block heven (t + 1) (s - 1) (by omega)).1, heq1]; omega
      refine ⟨m + 1, (stepJ i)⁻¹ :: List.replicate m (stepI i)⁻¹,
        by omega, htm, ⟨m, Or.inl rfl, by simp [hodd]⟩, ?_, ?_⟩
      · rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, hst1, List.map_map]
        congr 1
        refine List.ext_getElem (by simp) fun s hs1 hs2 ↦ ?_
        simp only [List.length_map, List.length_range] at hs1
        have hidx : t + s.succ = t + 1 + s := by omega
        simp [Function.comp_apply, hidx, hst_k s hs1]
      · have hidx : t + (m + 1) = t + 1 + m := by omega
        rw [hidx, heq_k, heq1]
        have heq_sub : orbitExp i t + (convDen i - convDen (i - 1)) - m * convDen (i - 1) =
            orbitExp i t + convDen (i - 2) - convDen (i - 1) := by omega
        have hge_mod : convDen (i - 1) ≤ orbitExp i t + convDen (i - 2) := by omega
        rw [heq_sub, Nat.mod_eq_sub_mod hge_mod, Nat.mod_eq_of_lt (by omega)]

private lemma blockBoundaryNotes_eq_notesFromSteps (q₀ : ℚ) (blocks : List (List ℚ)) :
    blockBoundaryNotes q₀ blocks =
      notesFromSteps q₀ (blocks.map List.prod) := by
  induction blocks generalizing q₀ with
  | nil => rfl
  | cons blk blks ih =>
    rw [blockBoundaryNotes, List.map_cons, notesFromSteps_cons, ih]

private noncomputable def buildBlockStep (i t : ℕ) : ℕ × List ℚ :=
  if Odd i then
    let m := if orbitExp i t < convDen (i - 2) then cfDigit i else cfDigit i - 1
    (t + (m + 1), List.replicate m (stepI i) ++ [stepJ i])
  else
    let m := if orbitExp i t < convDen (i - 1) - convDen (i - 2) then cfDigit i - 1 else cfDigit i
    (t + (m + 1), (stepJ i)⁻¹ :: List.replicate m (stepI i)⁻¹)

private noncomputable def buildBlockPrefix (i : ℕ) : ℕ → ℕ × List (List ℚ)
  | 0 => (0, [])
  | r + 1 =>
    let p := buildBlockPrefix i r
    let s := buildBlockStep i p.1
    (s.1, p.2 ++ [s.2])

private lemma buildBlockPrefix_len (i R : ℕ) :
    (buildBlockPrefix i R).2.length = R := by
  induction R with
  | zero => rfl
  | succ k ih => simp [buildBlockPrefix, ih]

private lemma buildBlockPrefix_take (i : ℕ) {r R : ℕ} (hr : r ≤ R) :
    (buildBlockPrefix i R).2.take r = (buildBlockPrefix i r).2 := by
  induction R with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; rfl
  | succ R ih =>
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact List.take_of_length_le (buildBlockPrefix_len i (R + 1)).le
    · simp only [buildBlockPrefix]
      rw [List.take_append_of_le_length (by rw [buildBlockPrefix_len]; omega), ih (by omega)]

private lemma notesFromSteps_getElem_eq_take_prod (q₀ : ℚ) (rs : List ℚ) (r : ℕ)
    (hr : r ≤ rs.length) :
    (notesFromSteps q₀ rs)[r]'(by simp; omega) = q₀ * (rs.take r).prod := by
  induction rs generalizing q₀ r with
  | nil =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0; simp
  | cons a rs ih =>
    cases r with
    | zero => simp
    | succ r =>
      simp only [notesFromSteps_cons, List.getElem_cons_succ, List.take_succ_cons, List.prod_cons]
      rw [ih (q₀ * a) r (by simpa using hr), mul_assoc]

private lemma prefix_prod_eq_getElem_div {i : ℕ} (hi : 1 ≤ i) (m : ℕ) (hm : m ≤ convDen i) :
    ((pythagoreanScale (convDen i))[m]'(by
      rw [length_pythagoreanScale (convDen_pos i)]; omega)) /
    ((pythagoreanScale (convDen i))[0]'(by
      rw [length_pythagoreanScale (convDen_pos i)]; omega)) =
      ∏ s ∈ Finset.range m, orbitStep i s := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    have h0 : ((pythagoreanScale (convDen i))[0]'(by
        rw [length_pythagoreanScale (convDen_pos i)]; omega)) = 1 := by
      rw [pythagoreanScale_convDen_getElem_lt hi (convDen_pos i), orbitExp_zero,
        scaleNoteOfExp_zero]
    rw [h0]; norm_num
  | succ m ih =>
    have hprev := ih (by omega)
    have h0 : ((pythagoreanScale (convDen i))[0]'(by
        rw [length_pythagoreanScale (convDen_pos i)]; omega)) = 1 := by
      rw [pythagoreanScale_convDen_getElem_lt hi (convDen_pos i), orbitExp_zero,
        scaleNoteOfExp_zero]
    have hstep :
        ((pythagoreanScale (convDen i))[m + 1]'(by
          rw [length_pythagoreanScale (convDen_pos i)]; omega)) =
        ((pythagoreanScale (convDen i))[m]'(by
          rw [length_pythagoreanScale (convDen_pos i)]; omega)) * orbitStep i m := by
      have htk : m < (convergentStepList i).length := by
        rw [convergentStepList_def, List.length_map, List.length_range]; omega
      simp only [pythagoreanScale_convDen_eq hi]
      rw [notesFromSteps_getElem_succ 1 (convergentStepList i) m htk]
      simp [convergentStepList_def]
    rw [h0, div_one] at hprev
    rw [hstep, h0, div_one, hprev, Finset.prod_range_succ]

/-- **Block structure of convergent Pythagorean scales (`Theorem \ref{thm:old}`, detail)**:
For every $i \ge 2$, the step list of $P_{b_i}$ decomposes into $b_{i-1}$ blocks
(`blocks.length = convDen (i - 1)`), each of Type A ($k_i$ or $k_i - 1$ steps of $I_i$
followed by $J_i$, when $i$ is odd) or Type B ($J_i^{-1}$ followed by $k_i$ or $k_i - 1$ steps
of $I_i^{-1}$, when $i$ is even), whose cumulative boundary notes are precisely the notes of
$P_{b_{i-1}}$. -/
theorem convergent_block_decomposition {i : ℕ} (hi : 2 ≤ i) :
    ∃ blocks : List (List ℚ),
      blocks.length = convDen (i - 1) ∧
      (∀ blk ∈ blocks, IsValidBlockStepList i blk) ∧
      pythagoreanScale (convDen i) = notesFromSteps 1 blocks.flatten ∧
      blockBoundaryNotes 1 blocks = pythagoreanScale (convDen (i - 1)) := by
  have hi1 : 1 ≤ i := by omega
  have hb1_pos := convDen_pos (i - 1)
  have hb0_pos := convDen_pos (i - 2)
  have hb0_le_b1 := convDen_sub_two_le_sub_one hi
  have hcop0 : Nat.Coprime (convDen (i - 2)) (convDen (i - 1)) := by
    have h := coprime_convDen_pred (i - 1)
    have hidx : i - 1 - 1 = i - 2 := by omega
    rwa [hidx] at h
  have hcop_diff : Nat.Coprime (convDen (i - 1) - convDen (i - 2)) (convDen (i - 1)) := by
    rw [Nat.coprime_comm] at hcop0 ⊢
    rwa [Nat.coprime_self_sub_right hb0_le_b1]
  let stepDelta : ℕ :=
    if Odd i then convDen (i - 1) - convDen (i - 2) else convDen (i - 2)
  have hcop_delta : Nat.Coprime stepDelta (convDen (i - 1)) := by
    dsimp [stepDelta]
    split_ifs
    · exact hcop_diff
    · exact hcop0
  have hstep_prop : ∀ (t : ℕ), t < convDen i → orbitExp i t < convDen (i - 1) →
      (buildBlockStep i t).1 ≤ convDen i ∧
      t < (buildBlockStep i t).1 ∧
      IsValidBlockStepList i (buildBlockStep i t).2 ∧
      (List.range ((buildBlockStep i t).1 - t)).map (fun s ↦ orbitStep i (t + s)) =
        (buildBlockStep i t).2 ∧
      orbitExp i (buildBlockStep i t).1 =
        (orbitExp i t + stepDelta) % convDen (i - 1) := by
    intro t ht he_lt
    obtain ⟨len, blk, hlen1, htm, hvalid_blk, hmap_blk, hexp_next⟩ :=
      single_block_step hi ht he_lt
    have hlen_eq : (buildBlockStep i t).1 = t + len ∧ (buildBlockStep i t).2 = blk := by
      obtain ⟨m, hm_or, hform⟩ := hvalid_blk
      have hk1 := one_le_cfDigit i
      have hrec := convDen_rec_sub_block hi
      have hkmul : cfDigit i * convDen (i - 1) =
          (cfDigit i - 1) * convDen (i - 1) + convDen (i - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1]
        rw [Nat.succ_mul]
      by_cases hodd : Odd i
      · simp only [hodd, ↓reduceIte] at hform
        have hm_cond :
            m = (if orbitExp i t < convDen (i - 2) then cfDigit i else cfDigit i - 1) := by
          split_ifs with he0
          · rcases hm_or with rfl | rfl
            · rfl
            · exfalso
              have hlen_m :
                  (List.replicate (cfDigit i - 1) (stepI i) ++ [stepJ i]).length = len := by
                rw [← hform, ← hmap_blk, List.length_map, List.length_range]
              simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen_m
              have hlen_eq' : len = cfDigit i := by omega
              have hbound : orbitExp i t + (cfDigit i - 1) * convDen (i - 1) < convDen i := by omega
              have hjump : convDen i - convDen (i - 1) ≤
                  orbitExp i t + (cfDigit i - 1) * convDen (i - 1) := by
                by_contra hnot
                have hbound_len : orbitExp i t + len * convDen (i - 1) < convDen i := by
                  rw [hlen_eq']; omega
                obtain ⟨_, hst_all⟩ := orbitExp_A_add_block hodd t len hbound_len
                have hlast_step : orbitStep i (t + (len - 1)) = stepJ i := by
                  have hget := congrArg (fun l : List ℚ ↦ l[len - 1]?) hmap_blk
                  rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; omega),
                    List.getElem?_eq_getElem (by rw [hform]; simp; omega),
                    Option.some.injEq, List.getElem_map, List.getElem_range] at hget
                  rw [hget]
                  simp [hform, hlen_eq']
                have hlast_I := hst_all (len - 1) (by omega)
                rw [hlast_I] at hlast_step
                exact stepI_ne_stepJ i hlast_step
              omega
          · rcases hm_or with rfl | rfl
            · exfalso
              have hlen_m : (List.replicate (cfDigit i) (stepI i) ++ [stepJ i]).length = len := by
                rw [← hform, ← hmap_blk, List.length_map, List.length_range]
              simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen_m
              have hlen_eq' : len = cfDigit i + 1 := by omega
              have hstep0 : orbitStep i (t + (cfDigit i - 1)) = stepI i := by
                have hget := congrArg (fun l : List ℚ ↦ l[cfDigit i - 1]?) hmap_blk
                rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; omega),
                  List.getElem?_eq_getElem (by rw [hform]; simp),
                  Option.some.injEq, List.getElem_map, List.getElem_range] at hget
                rw [hget]
                simp [hform, Nat.sub_lt hk1 zero_lt_one]
              have hbound0 :
                  orbitExp i t + (cfDigit i - 1) * convDen (i - 1) < convDen i := by omega
              obtain ⟨heq0, _⟩ := orbitExp_A_add_block hodd t (cfDigit i - 1) hbound0
              simp only [orbitStep_def, hodd, ↓reduceIte, heq0] at hstep0
              split_ifs at hstep0 with hcond0
              · omega
              · exact stepI_ne_stepJ i hstep0.symm
            · rfl
        simp only [buildBlockStep, hodd, ↓reduceIte, ← hm_cond]
        have hlen_m : (List.replicate m (stepI i) ++ [stepJ i]).length = len := by
          rw [← hform, ← hmap_blk, List.length_map, List.length_range]
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen_m
        exact ⟨by omega, hform.symm⟩
      · have heven : Even i := Nat.not_odd_iff_even.mp hodd
        simp only [hodd, ↓reduceIte] at hform
        have hm_cond : m =
            (if orbitExp i t < convDen (i - 1) - convDen (i - 2) then
              cfDigit i - 1 else cfDigit i) := by
          split_ifs with he_diff
          · rcases hm_or with rfl | rfl
            · exfalso
              have hlen_m :
                  ((stepJ i)⁻¹ :: List.replicate (cfDigit i) (stepI i)⁻¹).length = len := by
                rw [← hform, ← hmap_blk, List.length_map, List.length_range]
              simp only [List.length_cons, List.length_replicate] at hlen_m
              have hlen_eq' : len = cfDigit i + 1 := by omega
              have hstep_last : orbitStep i (t + cfDigit i) = (stepI i)⁻¹ := by
                have hget := congrArg (fun l : List ℚ ↦ l[cfDigit i]?) hmap_blk
                rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; omega),
                  List.getElem?_eq_getElem (by rw [hform]; simp),
                  Option.some.injEq, List.getElem_map, List.getElem_range] at hget
                rw [hget]
                simp only [hform]
                have hk_succ : cfDigit i = (cfDigit i - 1) + 1 := (Nat.sub_add_cancel hk1).symm
                have hidx_eq :
                    ((stepJ i)⁻¹ :: List.replicate ((cfDigit i - 1) + 1) (stepI i)⁻¹)[
                      (cfDigit i - 1) + 1] = (stepI i)⁻¹ := by
                  simp
                have hcong :
                    ((stepJ i)⁻¹ :: List.replicate (cfDigit i) (stepI i)⁻¹)[cfDigit i] =
                    ((stepJ i)⁻¹ :: List.replicate ((cfDigit i - 1) + 1) (stepI i)⁻¹)[
                      (cfDigit i - 1) + 1] := by
                  congr 1
                  rw [hk_succ]
                  simp
                exact hcong.trans hidx_eq
              obtain ⟨heq1, _⟩ := orbitExp_B_jump_block hi heven t (by omega)
              have hbound0 : (cfDigit i - 1) * convDen (i - 1) ≤ orbitExp i (t + 1) := by
                rw [heq1]; omega
              obtain ⟨heq_sub, _⟩ := orbitExp_B_sub_block heven (t + 1) (cfDigit i - 1) hbound0
              have hidx : t + cfDigit i = t + 1 + (cfDigit i - 1) := by omega
              simp only [orbitStep_def, hodd, ↓reduceIte, hidx, heq_sub, heq1] at hstep_last
              split_ifs at hstep_last with hcond0
              · exact stepI_ne_stepJ i (inv_injective hstep_last.symm)
              · omega
            · rfl
          · rcases hm_or with rfl | rfl
            · rfl
            · exfalso
              have hlen_m :
                  ((stepJ i)⁻¹ :: List.replicate (cfDigit i - 1) (stepI i)⁻¹).length = len := by
                rw [← hform, ← hmap_blk, List.length_map, List.length_range]
              simp only [List.length_cons, List.length_replicate] at hlen_m
              have hlen_eq' : len = cfDigit i := by omega
              obtain ⟨heq1, _⟩ := orbitExp_B_jump_block hi heven t (by omega)
              have hbound_all : cfDigit i * convDen (i - 1) ≤ orbitExp i (t + 1) := by
                rw [heq1]; omega
              obtain ⟨_, hst_all⟩ := orbitExp_B_sub_block heven (t + 1) (cfDigit i) hbound_all
              have hnext_step : orbitStep i (t + len) = (stepI i)⁻¹ := by
                have hidx : t + len = t + 1 + (cfDigit i - 1) := by omega
                rw [hidx]; exact hst_all (cfDigit i - 1) (by omega)
              have hexp_eq := hexp_next
              simp only [hodd, ↓reduceIte] at hexp_eq
              have hlt_b1 : orbitExp i (t + len) < convDen (i - 1) := by
                rw [hexp_eq]; exact Nat.mod_lt _ hb1_pos
              simp only [orbitStep_def, hodd, ↓reduceIte, hlt_b1] at hnext_step
              exact stepI_ne_stepJ i (inv_injective hnext_step.symm)
        simp only [buildBlockStep, hodd, ↓reduceIte, ← hm_cond]
        have hlen_m : ((stepJ i)⁻¹ :: List.replicate m (stepI i)⁻¹).length = len := by
          rw [← hform, ← hmap_blk, List.length_map, List.length_range]
        simp only [List.length_cons, List.length_replicate] at hlen_m
        exact ⟨by omega, hform.symm⟩
    refine ⟨hlen_eq.1 ▸ htm, by omega, hlen_eq.2 ▸ hvalid_blk, ?_, ?_⟩
    · rw [hlen_eq.1, Nat.add_sub_cancel_left, hlen_eq.2, hmap_blk]
    · rw [hlen_eq.1, hexp_next]
      dsimp [stepDelta]
      split_ifs <;> rfl
  have hprefix : ∀ (r : ℕ) (hr : r ≤ convDen (i - 1)),
      (buildBlockPrefix i r).1 ≤ convDen i ∧
      (buildBlockPrefix i r).2.length = r ∧
      (∀ blk ∈ (buildBlockPrefix i r).2, IsValidBlockStepList i blk) ∧
      (List.range (buildBlockPrefix i r).1).map (orbitStep i) =
        (buildBlockPrefix i r).2.flatten ∧
      orbitExp i (buildBlockPrefix i r).1 = (r * stepDelta) % convDen (i - 1) ∧
      (0 < r → 0 < (buildBlockPrefix i r).1) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨Nat.zero_le _, rfl, nofun, rfl,
        by simp [buildBlockPrefix, orbitExp_zero], fun h ↦ by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨ht_le, hlen_r, hvalid_r, hflat_r, hexp_r, _⟩ := ih (by omega)
      set t := (buildBlockPrefix i r).1
      have hexp_lt : orbitExp i t < convDen (i - 1) := by
        rw [hexp_r]; exact Nat.mod_lt _ hb1_pos
      have ht_lt : t < convDen i := by
        rcases eq_or_lt_of_le ht_le with hteq | hlt
        · rw [hteq, orbitExp_convDen] at hexp_r
          have hdvd : convDen (i - 1) ∣ r * stepDelta :=
            Nat.dvd_of_mod_eq_zero hexp_r.symm
          have hdvd_r : convDen (i - 1) ∣ r :=
            hcop_delta.symm.dvd_of_dvd_mul_right hdvd
          have hr0 : r = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r (by omega)
          subst hr0
          have ht0 : t = 0 := rfl
          have hpos_bi := convDen_pos i
          omega
        · exact hlt
      obtain ⟨htm, ht_inc, hvalid_blk, hmap_blk, hexp_next⟩ := hstep_prop t ht_lt hexp_lt
      have hpos_succ : 0 < (buildBlockStep i t).1 := by omega
      simp only [buildBlockPrefix]
      refine ⟨htm, by simp [hlen_r], ?_, ?_, ?_, fun _ ↦ hpos_succ⟩
      · intro b hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb' | rfl
        · exact hvalid_r b hb'
        · exact hvalid_blk
      · have hsplit : (buildBlockStep i t).1 = t + ((buildBlockStep i t).1 - t) := by omega
        rw [hsplit, List.range_add, List.map_append, hflat_r, List.flatten_append,
          List.flatten_singleton, List.map_map]
        exact congrArg ((buildBlockPrefix i r).2.flatten ++ ·) hmap_blk
      · rw [hexp_next, hexp_r, Nat.succ_mul, Nat.mod_add_mod]
  set blocks := (buildBlockPrefix i (convDen (i - 1))).2
  set t_end := (buildBlockPrefix i (convDen (i - 1))).1
  obtain ⟨ht_le, hlen_b1, hvalid, hflat, hexp_end, ht_pos⟩ :=
    hprefix (convDen (i - 1)) le_rfl
  have hexp0 : orbitExp i t_end = 0 := by
    rw [hexp_end, Nat.mul_mod_right]
  have ht_end_eq : t_end = convDen i := by
    rcases eq_or_lt_of_le ht_le with hteq | hlt
    · exact hteq
    · have ht0 : t_end = 0 :=
        (orbitExp_injOn hi1) (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (convDen_pos i)))
          (hexp0.trans (orbitExp_zero i).symm)
      have := ht_pos hb1_pos
      omega
  refine ⟨blocks, hlen_b1, hvalid, ?_, ?_⟩
  · rw [pythagoreanScale_convDen_eq hi1, convergentStepList_def, ← ht_end_eq, hflat]
  · rw [blockBoundaryNotes_eq_notesFromSteps]
    have hprods_gt1 : ∀ r ∈ blocks.map List.prod, 1 < r := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨blk, hblk, rfl⟩
      obtain ⟨m, _, hform⟩ := hvalid blk hblk
      by_cases hodd : Odd i
      · simp only [hodd, ↓reduceIte] at hform
        obtain ⟨hI, hJ⟩ := (step_gt_one_of_parity hi1).1 hodd
        rw [hform, List.prod_append, List.prod_replicate, List.prod_singleton]
        exact one_lt_mul_of_le_of_lt (one_le_pow₀ hI.le) hJ
      · have heven : Even i := Nat.not_odd_iff_even.mp hodd
        simp only [hodd, ↓reduceIte] at hform
        obtain ⟨hI, hJ⟩ := (step_gt_one_of_parity hi1).2 heven
        rw [hform, List.prod_cons, List.prod_replicate]
        exact one_lt_mul_of_lt_of_le hJ (one_le_pow₀ hI.le)
    have hpair := pairwise_lt_notesFromSteps zero_lt_one hprods_gt1
    have hlen_notes : (notesFromSteps 1 (blocks.map List.prod)).length = convDen (i - 1) + 1 := by
      rw [length_notesFromSteps, List.length_map, hlen_b1]
    refine (pythagoreanScale_eq_of_pairwise_lt hb1_pos hpair hlen_notes fun q hq ↦ ?_).symm
    have hprod_all : (blocks.map List.prod).prod = 2 := by
      rw [← List.prod_flatten, ← hflat]
      change ((List.range t_end).map (orbitStep i)).prod = 2
      rw [ht_end_eq]
      exact convergentStepList_prod_eq_two hi1
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [hlen_notes] at hr
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | hr_lt
    · have hlast : (notesFromSteps 1 (blocks.map List.prod))[convDen (i - 1)]'(by
          rw [hlen_notes]; omega) =
          (notesFromSteps 1 (blocks.map List.prod)).getLast
            (notesFromSteps_ne_nil 1 _) := by
        rw [List.getLast_eq_getElem]
        congr 1
        rw [hlen_notes]; omega
      rw [hlast, getLast_notesFromSteps, hprod_all, one_mul, mem_pythagoreanScaleFinset_iff]
      exact ⟨0, -1, hb1_pos, by simp⟩
    · set t_r := (buildBlockPrefix i r).1
      obtain ⟨ht_r_le, _, _, hflat_r, hexp_r, _⟩ := hprefix r hr_lt.le
      have htake_eq : blocks.take r = (buildBlockPrefix i r).2 :=
        buildBlockPrefix_take i hr_lt.le
      have hget_prod :
          (notesFromSteps 1 (blocks.map List.prod))[r]'(by rw [hlen_notes]; omega) =
            ((List.range t_r).map (orbitStep i)).prod := by
        rw [notesFromSteps_getElem_eq_take_prod 1 (blocks.map List.prod) r
              (by rw [List.length_map, hlen_b1]; omega),
          one_mul, ← List.map_take, htake_eq, ← List.prod_flatten]
        exact congrArg List.prod hflat_r.symm
      have hdiv := prefix_prod_eq_getElem_div hi1 t_r ht_r_le
      rw [← list_range_map_prod, ← hget_prod] at hdiv
      have h0_eq : ((pythagoreanScale (convDen i))[0]'(by
          rw [length_pythagoreanScale (convDen_pos i)]; omega)) = 1 := by
        rw [pythagoreanScale_convDen_getElem_lt hi1 (convDen_pos i), orbitExp_zero,
          scaleNoteOfExp_zero]
      rw [h0_eq, div_one] at hdiv
      have ht_r_lt : t_r < convDen i := by
        rcases eq_or_lt_of_le ht_r_le with hteq | hlt
        · rw [hteq, orbitExp_convDen] at hexp_r
          have hdvd : convDen (i - 1) ∣ r * stepDelta :=
            Nat.dvd_of_mod_eq_zero hexp_r.symm
          have hdvd_r : convDen (i - 1) ∣ r :=
            hcop_delta.symm.dvd_of_dvd_mul_right hdvd
          have hr0 : r = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r hr_lt
          subst hr0
          have ht0 : (buildBlockPrefix i 0).1 = 0 := rfl
          have hpos_bi := convDen_pos i
          omega
        · exact hlt
      rw [← hdiv, pythagoreanScale_convDen_getElem_lt hi1 ht_r_lt]
      refine scaleNoteOfExp_mem_finset ?_
      rw [hexp_r]
      exact Nat.mod_lt _ hb1_pos

/-- At `i = 1`, `P_{b_1} = P_1 = [1, 2]` decomposes into `b_0 = 1` Type A block `[J_1] = [2]`
(having `k_1 - 1 = 0` steps of `I_1` and `1` step of `J_1`) bounded by `P_{b_0} = [1, 2]`. -/
theorem convergent_block_decomposition_one :
    ∃ blocks : List (List ℚ),
      blocks.length = convDen 0 ∧
      (∀ blk ∈ blocks, IsValidBlockStepList 1 blk) ∧
      pythagoreanScale (convDen 1) = notesFromSteps 1 blocks.flatten ∧
      blockBoundaryNotes 1 blocks = pythagoreanScale (convDen 0) := by
  obtain ⟨ha0, hb0, ha1, hb1⟩ := convNum_convDen_zero_one
  have hk1 : cfDigit 1 = 1 := initial_cfDigits.2.1
  have hJ1 : stepJ 1 = 2 := by
    rw [stepJ_def, pythagoreanNote_def, pythagoreanNote_def,
      show (1 : ℕ) - 1 = 0 by rfl, ha0, hb0, ha1, hb1]
    norm_num
  have hP1 : pythagoreanScale 1 = [1, 2] := by
    refine pythagoreanScale_eq_of_pairwise_lt le_rfl (by simp) rfl ?_
    intro q hq
    rw [mem_pythagoreanScaleFinset_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, 0, Nat.zero_lt_one, by simp⟩
    · exact ⟨0, -1, Nat.zero_lt_one, by simp⟩
  refine ⟨[[stepJ 1]], ?_, ?_, ?_, ?_⟩
  · simp [hb0]
  · intro blk hblk
    rw [List.mem_singleton] at hblk
    subst hblk
    exact ⟨0, Or.inr (by rw [hk1]), by simp [show Odd 1 by decide]⟩
  · rw [hb1, hP1]
    simp [hJ1]
  · rw [hb0, hP1]
    simp [blockBoundaryNotes, hJ1]

/-- Complete Type A / Type B block decomposition (`Theorem \ref{thm:old}` and line 405 of
`2StepProperty.tex`) for all `i ≥ 1` (at `i = 1`, `k_1 = 1` gives `0` steps of `I_1` so
`P_{b_1} = P_1` has the `1`-step property rather than the `2`-step property). -/
theorem convergent_block_decomposition_of_one_le {i : ℕ} (hi : 1 ≤ i) :
    ∃ blocks : List (List ℚ),
      blocks.length = convDen (i - 1) ∧
      (∀ blk ∈ blocks, IsValidBlockStepList i blk) ∧
      pythagoreanScale (convDen i) = notesFromSteps 1 blocks.flatten ∧
      blockBoundaryNotes 1 blocks = pythagoreanScale (convDen (i - 1)) := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · exact convergent_block_decomposition_one
  · exact convergent_block_decomposition hi2

/-- **Clader (2018), Theorem 1 (`Theorem \ref{thm:old}` and line 405 in `2StepProperty.tex`)**:
For every $i \ge 2$, the $b_i$-note Pythagorean scale $P_{b_i}$ has the $2$-step property and
decomposes into $b_{i-1}$ blocks of Type A ($k_i$ or $k_i - 1$ steps of $I_i$ followed by
$J_i$, when $i$ is odd) or Type B ($J_i^{-1}$ followed by $k_i$ or $k_i - 1$ steps of
$I_i^{-1}$, when $i$ is even), whose cumulative boundary notes are precisely $P_{b_{i-1}}$. -/
theorem clader_convergent_theorem {i : ℕ} (hi : 2 ≤ i) :
    HasTwoStepProperty (convDen i) ∧
    ∃ blocks : List (List ℚ),
      blocks.length = convDen (i - 1) ∧
      (if Odd i then ∀ blk ∈ blocks, IsTypeABlock i blk
       else ∀ blk ∈ blocks, IsTypeBBlock i blk) ∧
      pythagoreanScale (convDen i) = notesFromSteps 1 blocks.flatten ∧
      blockBoundaryNotes 1 blocks = pythagoreanScale (convDen (i - 1)) := by
  refine ⟨convergent_hasTwoStepProperty hi, ?_⟩
  obtain ⟨blocks, hlen, hvalid, hflat, hbound⟩ := convergent_block_decomposition hi
  refine ⟨blocks, hlen, ?_, hflat, hbound⟩
  split_ifs with hodd
  · intro blk hblk
    obtain ⟨m, hm, hform⟩ := hvalid blk hblk
    simp only [hodd, ↓reduceIte] at hform
    exact ⟨m, hm, hform⟩
  · intro blk hblk
    obtain ⟨m, hm, hform⟩ := hvalid blk hblk
    simp only [hodd, ↓reduceIte] at hform
    exact ⟨m, hm, hform⟩

end Papers.arxiv_2512_09956
