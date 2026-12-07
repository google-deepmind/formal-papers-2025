module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirko Stappert, Bernhard Lutz, Janis Brammer, and Dirk Neumann, "Solving the Paint Shop Problem
with Flexible Management of Multi-Lane Buffers Using Reinforcement Learning and Action Masking",
arXiv:2504.02644 (v2), https://arxiv.org/abs/2504.02644v2 (DOI: 10.1016/j.ejor.2025.12.017).
Original paper copyright (c) 2026 Mirko Stappert, Bernhard Lutz, Janis Brammer, and Dirk Neumann,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2504_02644.Baselines

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Paint Shop Performance Metrics, Exclusive Sequence Lengths, and Out-of-Distribution Probabilities

Formalization of the relative percentage deviation (RPD), average relative percentage deviation
(ARPD), and mean color-change evaluation metrics (Section 5.4), maximum interior exclusive storage
and retrieval sequence lengths (Section 6.5, Figure 5), and exponentially and linearly decaying
out-of-distribution color probability distributions together with the recurrence sign counterexample
(Section 6.4) of Stappert, Lutz, Brammer, and Neumann (`arXiv:2504.02644v2`).

## Main declarations

- **Performance metrics**: `rpd`, `arpd`, `meanColorChanges`, `rpd_nonneg`, `rpd_self`, `rpd_mono`,
  `arpd_nonneg`, `arpd_le_of_forall_le`, `arpd_le_max`, `meanColorChanges_nonneg`,
  `one_le_colorChanges_of_distinct_colors` (in `namespace Papers.arxiv_2504_02644`).
- **Maximum interior exclusive sequence length**: `interiorRuns`, `maxInteriorExclusiveLen`,
  `maxInteriorExclusiveLen_le_length`, `maxInteriorExclusiveLen_two_round_str`.
- **Out-of-distribution color distributions**: `expColorProb`, `expColorProb_pos`,
  `expColorProb_ratio`, `sum_expColorProb`, `linColorProb`, `sum_linColorProb`, `linColorProb_diff`,
  `linColorProb_pos_iff`, `linColorProb_benchmarks_pos`, `linColorProbLiteral`,
  `linColorProbLiteral_sum_ne_one`.

## Source correspondence

Corresponds to `ps_ejor_arxiv_2.tex` (`arXiv:2504.02644v2`):
- Section 5.4 (`Performance metrics`, lines 1040--1058, Equations (40)--(42));
- Section 6.4 (`Out-of-distribution instances`, lines 1581--1583);
- Section 6.5 (`Longest sequences of exclusive storage or retrieval operations`, Figure 5,
  lines 1664--1898).

## Formalization Notes

- In Section 6.4 (line 1582), the text writes `p_i - p_{i-1} = d(C)` for `i = 2, ..., C`
  (`linColorProbLiteral`), whereas the normalization `p_1 = 1/C + d(C)(C-1)/2`, the footnote
  derivation `p_i = p_1 - (i-1) d(C)`, and the positivity bound `d(C) < 2 / (C(C-1))` correspond
  to decreasing differences `p_i - p_{i-1} = -d(C)` (`linColorProb`). Evaluating the literal
  recurrence at `C = 5, d(5) = 0.08` gives `∑ i, p_i = 2.6 ≠ 1` (`linColorProbLiteral_sum_ne_one`).
-/

@[expose] public section

namespace Papers.arxiv_2504_02644

/-! ### Performance metrics: RPD, ARPD, and mean color changes -/

/-- Relative percentage deviation `RPD = ((cA - cBest) / cBest) * 100`. -/
noncomputable def rpd (cA cBest : ℝ) : ℝ := (cA - cBest) / cBest * 100

lemma rpd_def (cA cBest : ℝ) : rpd cA cBest = (cA - cBest) / cBest * 100 := rfl

/-- When `0 < cBest ≤ cA`, the relative percentage deviation is nonnegative. -/
theorem rpd_nonneg {cA cBest : ℝ} (hcBest : 0 < cBest) (hle : cBest ≤ cA) : 0 ≤ rpd cA cBest := by
  rw [rpd_def]; exact mul_nonneg (div_nonneg (sub_nonneg.mpr hle) hcBest.le) (by norm_num)

/-- Relative percentage deviation of a positive cost against itself is `0`. -/
theorem rpd_self {cBest : ℝ} (hcBest : 0 < cBest) : rpd cBest cBest = 0 := by
  rw [rpd_def, mul_eq_zero]
  left
  rw [div_eq_iff hcBest.ne', zero_mul, sub_self]

/-- Relative percentage deviation is monotone in the evaluated cost `cA` when `0 < cBest`. -/
theorem rpd_mono {cA₁ cA₂ cBest : ℝ} (hcBest : 0 < cBest) (hle : cA₁ ≤ cA₂) :
    rpd cA₁ cBest ≤ rpd cA₂ cBest := by
  rw [rpd_def, rpd_def]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_le_sub_right hle cBest) hcBest.le) (by norm_num)

/-- Average relative percentage deviation `ARPD` across an instance set `I`. -/
noncomputable def arpd {ι : Type*} (I : Finset ι) (cA cBest : ι → ℝ) : ℝ :=
  (∑ i ∈ I, rpd (cA i) (cBest i)) / (I.card : ℝ)

lemma arpd_def {ι : Type*} (I : Finset ι) (cA cBest : ι → ℝ) :
    arpd I cA cBest = (∑ i ∈ I, rpd (cA i) (cBest i)) / (I.card : ℝ) := rfl

/-- On a nonempty instance set `I` with `0 < cBest i ≤ cA i` for all `i ∈ I`, `arpd I cA cBest` is
nonnegative. -/
theorem arpd_nonneg {ι : Type*} {I : Finset ι} (hI : I.Nonempty) {cA cBest : ι → ℝ}
    (hcBest : ∀ i ∈ I, 0 < cBest i) (hle : ∀ i ∈ I, cBest i ≤ cA i) :
    0 ≤ arpd I cA cBest := by
  have hcard : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  rw [arpd_def, le_div_iff₀ hcard, zero_mul]
  exact Finset.sum_nonneg fun i hi ↦ rpd_nonneg (hcBest i hi) (hle i hi)

/-- If every instance in a nonempty set `I` has RPD at most `M`, then `arpd I cA cBest ≤ M`. -/
theorem arpd_le_of_forall_le {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {cA cBest : ι → ℝ} {M : ℝ} (hM : ∀ i ∈ I, rpd (cA i) (cBest i) ≤ M) :
    arpd I cA cBest ≤ M := by
  have hcard : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  rw [arpd_def, div_le_iff₀ hcard]
  calc
    ∑ i ∈ I, rpd (cA i) (cBest i) ≤ ∑ _i ∈ I, M := Finset.sum_le_sum hM
    _ = M * (I.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Average RPD on a nonempty instance set `I` never exceeds the maximum per-instance RPD. -/
theorem arpd_le_max {ι : Type*} {I : Finset ι} (hI : I.Nonempty) (cA cBest : ι → ℝ) :
    arpd I cA cBest ≤ (I.image fun i ↦ rpd (cA i) (cBest i)).max' (hI.image _) :=
  arpd_le_of_forall_le hI fun i hi ↦
    Finset.le_max' (I.image fun j ↦ rpd (cA j) (cBest j)) (rpd (cA i) (cBest i))
      (Finset.mem_image_of_mem _ hi)

/-- Mean number of color changes across an instance set `I`. -/
noncomputable def meanColorChanges {ι : Type*} (I : Finset ι) (cc : ι → ℕ) : ℝ :=
  (∑ i ∈ I, (cc i : ℝ)) / (I.card : ℝ)

lemma meanColorChanges_def {ι : Type*} (I : Finset ι) (cc : ι → ℕ) :
    meanColorChanges I cc = (∑ i ∈ I, (cc i : ℝ)) / (I.card : ℝ) := rfl

/-- On any nonempty instance set `I`, the mean number of color changes is nonnegative. -/
theorem meanColorChanges_nonneg {ι : Type*} {I : Finset ι} (hI : I.Nonempty) (cc : ι → ℕ) :
    0 ≤ meanColorChanges I cc := by
  have hcard : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  rw [meanColorChanges_def, le_div_iff₀ hcard, zero_mul]
  exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Every complete episode on an initial instance containing at least two distinct colors incurs at
least `1` color change (guaranteeing a strictly positive optimal reference cost in RPD). -/
theorem one_le_colorChanges_of_distinct_colors {C L W N : ℕ} {c : Fin N → Fin C}
    (hdist : ∃ n₁ n₂ : Fin N, c n₁ ≠ c n₂) :
    ∀ acts : List (Action L),
      IsCompleteEpisode (initState C L W N c) acts →
      1 ≤ colorChanges (downstreamSeq (initState C L W N c) acts) := by
  intro acts hcomp
  rcases hdist with ⟨n₁, n₂, hne⟩
  have hms := multiset_downstreamSeq_of_isCompleteEpisode c hcomp
  have hmem_up : ∀ n : Fin N, (c n).succ ∈ upstreamList (initState C L W N c).upstream := fun n ↦ by
    rw [upstreamList_def, List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨n, List.mem_finRange n, initState_upstream C L W N c n⟩, ?_⟩
    simp [Fin.succ_ne_zero]
  have hmem₁ : (c n₁).succ ∈ downstreamSeq (initState C L W N c) acts := by
    rw [← Multiset.mem_coe, hms, Multiset.mem_coe]; exact hmem_up n₁
  have hmem₂ : (c n₂).succ ∈ downstreamSeq (initState C L W N c) acts := by
    rw [← Multiset.mem_coe, hms, Multiset.mem_coe]; exact hmem_up n₂
  exact one_le_colorChanges_of_ne hmem₁ hmem₂ (Fin.succ_inj.ne.mpr hne)

/-! ### Maximum interior exclusive sequence length -/

/-- Interior exclusive runs obtained by dropping the first and last maximal phase segments. -/
def interiorRuns {L : ℕ} (acts : List (Action L)) : List (List (Action L)) :=
  ((phaseSegments acts).drop 1).dropLast

lemma interiorRuns_def {L : ℕ} (acts : List (Action L)) :
    interiorRuns acts = ((phaseSegments acts).drop 1).dropLast := rfl

/-- Maximum length among interior exclusive storage or retrieval sequences (`0` if fewer than `3`
phase segments exist). -/
def maxInteriorExclusiveLen {L : ℕ} (acts : List (Action L)) : ℕ :=
  ((interiorRuns acts).map List.length).foldr max 0

lemma maxInteriorExclusiveLen_def {L : ℕ} (acts : List (Action L)) :
    maxInteriorExclusiveLen acts = ((interiorRuns acts).map List.length).foldr max 0 := rfl

private lemma foldr_max_le_of_forall {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)⟩

private lemma length_le_flatten_of_mem {α : Type*} {seg : List α} :
    ∀ {segs : List (List α)}, seg ∈ segs → seg.length ≤ segs.flatten.length
  | [], h => absurd h List.not_mem_nil
  | s :: rest, h => by
    rw [List.mem_cons] at h; rw [List.flatten_cons, List.length_append]
    rcases h with rfl | hrest
    · omega
    · exact le_trans (length_le_flatten_of_mem hrest) (Nat.le_add_left _ _)

/-- The maximum interior exclusive sequence length never exceeds the total schedule length. -/
theorem maxInteriorExclusiveLen_le_length {L : ℕ} (acts : List (Action L)) :
    maxInteriorExclusiveLen acts ≤ acts.length := by
  rw [maxInteriorExclusiveLen_def]
  apply foldr_max_le_of_forall
  intro len hlen
  rcases List.mem_map.mp hlen with ⟨seg, hseg, rfl⟩
  have hmem : seg ∈ phaseSegments acts := List.mem_of_mem_drop (List.mem_of_mem_dropLast hseg)
  calc
    seg.length ≤ (phaseSegments acts).flatten.length := length_le_flatten_of_mem hmem
    _ = acts.length := by rw [phaseSegments_flatten]

private lemma spanPhase_append_of_all_ne {L : ℕ} (b : Bool) :
    ∀ (seg rest : List (Action L)),
      (∀ a ∈ seg, isStoreAction a = b) →
      (rest = [] ∨ ∃ x xs, rest = x :: xs ∧ isStoreAction x ≠ b) →
      spanPhase b (seg ++ rest) = (seg, rest) := by
  intro seg
  induction seg with
  | nil =>
    intro rest _ hrest
    rcases hrest with rfl | ⟨x, xs, rfl, hx⟩ <;> simp [spanPhase_cons, *]
  | cons a seg' ih =>
    intro rest hseg hrest
    have ha : isStoreAction a = b := hseg a List.mem_cons_self
    have hseg' : ∀ y ∈ seg', isStoreAction y = b :=
      fun y hy ↦ hseg y (List.mem_cons_of_mem a hy)
    rw [List.cons_append, spanPhase_cons]
    simp only [ha, ↓reduceIte, ih rest hseg' hrest]

private lemma phaseSegments_append_pure {L : ℕ} (b : Bool) {seg rest : List (Action L)}
    (hne : seg ≠ []) (hseg : ∀ a ∈ seg, isStoreAction a = b)
    (hrest : rest = [] ∨ ∃ x xs, rest = x :: xs ∧ isStoreAction x ≠ b) :
    phaseSegments (seg ++ rest) = seg :: phaseSegments rest := by
  cases seg with
  | nil => exact absurd rfl hne
  | cons a seg' =>
    have ha : isStoreAction a = b := hseg a List.mem_cons_self
    have hseg' : ∀ y ∈ seg', isStoreAction y = b :=
      fun y hy ↦ hseg y (List.mem_cons_of_mem a hy)
    rw [List.cons_append, phaseSegments_cons, ha,
      spanPhase_append_of_all_ne b seg' rest hseg' hrest]

/-- On a 4-segment alternating store-then-retrieve schedule `[s₁, r₁, s₂, r₂]` where `r₁` has
length `L * W` and `s₂` has length at most `L * W`, the maximum interior exclusive sequence length
equals `L * W` (giving `36`, `49`, and `64` for `6 × 6`, `7 × 7`, and `8 × 8` buffers). -/
theorem maxInteriorExclusiveLen_two_round_str {L W : ℕ} {s₁ r₁ s₂ r₂ : List (Action L)}
    (hs₁_ne : s₁ ≠ []) (hs₁ : IsPureStoreSegment s₁)
    (hr₁_ne : r₁ ≠ []) (hr₁ : IsPureRetrieveSegment r₁)
    (hs₂_ne : s₂ ≠ []) (hs₂ : IsPureStoreSegment s₂)
    (hr₂_ne : r₂ ≠ []) (hr₂ : IsPureRetrieveSegment r₂)
    (hr₁_len : r₁.length = L * W) (hs₂_len : s₂.length ≤ L * W) :
    maxInteriorExclusiveLen (s₁ ++ r₁ ++ s₂ ++ r₂) = L * W := by
  rcases List.exists_cons_of_ne_nil hr₁_ne with ⟨r₁_hd, r₁_tl, hr₁_eq⟩
  rcases List.exists_cons_of_ne_nil hs₂_ne with ⟨s₂_hd, s₂_tl, hs₂_eq⟩
  rcases List.exists_cons_of_ne_nil hr₂_ne with ⟨r₂_hd, r₂_tl, hr₂_eq⟩
  have hr₁_hd_f : isStoreAction r₁_hd ≠ true := by
    have h := hr₁ r₁_hd (hr₁_eq ▸ List.mem_cons_self); simp [h]
  have hs₂_hd_t : isStoreAction s₂_hd ≠ false := by
    have h := hs₂ s₂_hd (hs₂_eq ▸ List.mem_cons_self); simp [h]
  have hr₂_hd_f : isStoreAction r₂_hd ≠ true := by
    have h := hr₂ r₂_hd (hr₂_eq ▸ List.mem_cons_self); simp [h]
  have h4 : phaseSegments r₂ = [r₂] := by
    simpa using phaseSegments_append_pure false hr₂_ne hr₂ (Or.inl rfl)
  have h3 : phaseSegments (s₂ ++ r₂) = [s₂, r₂] := by
    rw [phaseSegments_append_pure true hs₂_ne hs₂
        (Or.inr ⟨r₂_hd, r₂_tl, hr₂_eq, hr₂_hd_f⟩), h4]
  have h2 : phaseSegments (r₁ ++ (s₂ ++ r₂)) = [r₁, s₂, r₂] := by
    rw [phaseSegments_append_pure false hr₁_ne hr₁
        (Or.inr ⟨s₂_hd, s₂_tl ++ r₂, by rw [hs₂_eq, List.cons_append], hs₂_hd_t⟩), h3]
  have h1 : phaseSegments (s₁ ++ (r₁ ++ (s₂ ++ r₂))) = [s₁, r₁, s₂, r₂] := by
    rw [phaseSegments_append_pure true hs₁_ne hs₁
        (Or.inr ⟨r₁_hd, r₁_tl ++ (s₂ ++ r₂), by rw [hr₁_eq, List.cons_append], hr₁_hd_f⟩), h2]
  have hassoc : s₁ ++ r₁ ++ s₂ ++ r₂ = s₁ ++ (r₁ ++ (s₂ ++ r₂)) := by simp [List.append_assoc]
  rw [maxInteriorExclusiveLen_def, interiorRuns_def, hassoc, h1]
  simp [hr₁_len, hs₂_len]

/-! ### Out-of-distribution color distributions and sign erratum -/

/-- Exponentially decaying color probability `p_i = (0.2 / (1 - 0.8^C)) * 0.8^i` (`0`-indexed
`i : Fin C`). -/
noncomputable def expColorProb (C : ℕ) (i : Fin C) : ℝ :=
  (0.2 / (1 - (0.8 : ℝ) ^ C)) * (0.8 : ℝ) ^ i.val

lemma expColorProb_def (C : ℕ) (i : Fin C) :
    expColorProb C i = (0.2 / (1 - (0.8 : ℝ) ^ C)) * (0.8 : ℝ) ^ i.val := rfl

/-- When `0 < C`, every exponentially decaying color probability is strictly positive. -/
theorem expColorProb_pos {C : ℕ} (hC : 0 < C) (i : Fin C) : 0 < expColorProb C i := by
  have hden : 0 < 1 - (0.8 : ℝ) ^ C :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hC))
  rw [expColorProb_def]; positivity

/-- Consecutive exponentially decaying probabilities satisfy `p_{i+1} = 0.8 * p_i`. -/
theorem expColorProb_ratio {C : ℕ} (i : Fin C) (hi : i.val + 1 < C) :
    expColorProb C ⟨i.val + 1, hi⟩ = 0.8 * expColorProb C i := by
  rw [expColorProb_def, expColorProb_def]; dsimp only; rw [pow_succ']; ring

/-- For `0 < C`, the exponentially decaying color probabilities sum to `1`. -/
theorem sum_expColorProb {C : ℕ} (hC : 0 < C) : ∑ i : Fin C, expColorProb C i = 1 := by
  have hden : 1 - (0.8 : ℝ) ^ C ≠ 0 :=
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hC)))
  have hsum : ∑ i : Fin C, (0.8 : ℝ) ^ i.val = (1 - (0.8 : ℝ) ^ C) / 0.2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (0.8 : ℝ) ^ k) C,
      geom_sum_eq (by norm_num : (0.8 : ℝ) ≠ 1)]
    field_simp; ring
  rw [show (∑ i : Fin C, expColorProb C i) =
      (0.2 / (1 - (0.8 : ℝ) ^ C)) * ∑ i : Fin C, (0.8 : ℝ) ^ i.val from by
    simp only [expColorProb_def, Finset.mul_sum], hsum]
  field_simp

/-- Linearly decreasing color probability `p_i = (1/C + d*(C-1)/2) - i*d` (`0`-indexed
`i : Fin C`). -/
noncomputable def linColorProb (C : ℕ) (d : ℝ) (i : Fin C) : ℝ :=
  (1 / (C : ℝ) + d * ((C : ℝ) - 1) / 2) - (i.val : ℝ) * d

lemma linColorProb_def (C : ℕ) (d : ℝ) (i : Fin C) :
    linColorProb C d i = (1 / (C : ℝ) + d * ((C : ℝ) - 1) / 2) - (i.val : ℝ) * d := rfl

private lemma sum_fin_val_cast (C : ℕ) :
    ∑ i : Fin C, (i.val : ℝ) = (C : ℝ) * ((C : ℝ) - 1) / 2 := by
  have hid : ∑ k ∈ Finset.range C, (k : ℝ) = (C : ℝ) * ((C : ℝ) - 1) / 2 := by
    induction C with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ)) C, hid]

/-- For `0 < C` and any slope `d`, the linearly decreasing probabilities sum to `1`. -/
theorem sum_linColorProb {C : ℕ} (hC : 0 < C) (d : ℝ) : ∑ i : Fin C, linColorProb C d i = 1 := by
  have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC)
  have hsum : ∑ i : Fin C, linColorProb C d i =
      (C : ℝ) * (1 / (C : ℝ) + d * ((C : ℝ) - 1) / 2) -
        (∑ i : Fin C, (i.val : ℝ)) * d := by
    simp only [linColorProb_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_mul]
  rw [hsum, sum_fin_val_cast]; field_simp; ring

/-- Consecutive linearly decreasing probabilities satisfy `p_{i+1} - p_i = -d`. -/
theorem linColorProb_diff {C : ℕ} (d : ℝ) (i : Fin C) (hi : i.val + 1 < C) :
    linColorProb C d ⟨i.val + 1, hi⟩ - linColorProb C d i = -d := by
  rw [linColorProb_def, linColorProb_def]; dsimp only; push_cast; ring

/-- For `1 < C` and `0 ≤ d`, every linearly decreasing probability is strictly positive if and
only if `d < 2 / (C * (C - 1))`. -/
theorem linColorProb_pos_iff {C : ℕ} (hC : 1 < C) {d : ℝ} (hd : 0 ≤ d) :
    (∀ i : Fin C, 0 < linColorProb C d i) ↔ d < 2 / ((C : ℝ) * ((C : ℝ) - 1)) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCm1_pos : (0 : ℝ) < (C : ℝ) - 1 := by
    have h1 : (1 : ℝ) < (C : ℝ) := by exact_mod_cast hC
    linarith
  have hden_pos : 0 < (C : ℝ) * ((C : ℝ) - 1) := mul_pos hC_pos hCm1_pos
  let iLast : Fin C := ⟨C - 1, by omega⟩
  have hlast_cast : (iLast.val : ℝ) = (C : ℝ) - 1 := by
    simp only [iLast]; rw [Nat.cast_sub (by omega : 1 ≤ C), Nat.cast_one]
  have hlast_eq : linColorProb C d iLast = 1 / (C : ℝ) - d * ((C : ℝ) - 1) / 2 := by
    rw [linColorProb_def, hlast_cast]; ring
  have hbound_iff : 0 < 1 / (C : ℝ) - d * ((C : ℝ) - 1) / 2 ↔
      d < 2 / ((C : ℝ) * ((C : ℝ) - 1)) := by
    rw [sub_pos, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hC_pos, lt_div_iff₀ hden_pos]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro hall; have hpos := hall iLast; rw [hlast_eq] at hpos; exact hbound_iff.mp hpos
  · intro hlt i
    have hpos_last : 0 < linColorProb C d iLast := by rw [hlast_eq]; exact hbound_iff.mpr hlt
    have hi_le : (i.val : ℝ) ≤ (iLast.val : ℝ) := by exact_mod_cast Nat.le_pred_of_lt i.isLt
    have hmul : (i.val : ℝ) * d ≤ (iLast.val : ℝ) * d := mul_le_mul_of_nonneg_right hi_le hd
    have hge : linColorProb C d iLast ≤ linColorProb C d i := by
      rw [linColorProb_def, linColorProb_def]; linarith
    exact lt_of_lt_of_le hpos_last hge

/-- All benchmark slopes `(5, 0.08)`, `(10, 0.02)`, and `(15, 0.008)` satisfy strict positivity
for every color. -/
theorem linColorProb_benchmarks_pos :
    (∀ i : Fin 5, 0 < linColorProb 5 (0.08 : ℝ) i) ∧
      (∀ i : Fin 10, 0 < linColorProb 10 (0.02 : ℝ) i) ∧
      (∀ i : Fin 15, 0 < linColorProb 15 (0.008 : ℝ) i) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [linColorProb_pos_iff (by omega) (by norm_num)]; norm_num
  · rw [linColorProb_pos_iff (by omega) (by norm_num)]; norm_num
  · rw [linColorProb_pos_iff (by omega) (by norm_num)]; norm_num

/-- Literal linearly increasing formula `p_i = (1/C + d*(C-1)/2) + i*d` corresponding to the
printed recurrence `p_i - p_{i-1} = d(C)`. -/
noncomputable def linColorProbLiteral (C : ℕ) (d : ℝ) (i : Fin C) : ℝ :=
  (1 / (C : ℝ) + d * ((C : ℝ) - 1) / 2) + (i.val : ℝ) * d

lemma linColorProbLiteral_def (C : ℕ) (d : ℝ) (i : Fin C) :
    linColorProbLiteral C d i = (1 / (C : ℝ) + d * ((C : ℝ) - 1) / 2) + (i.val : ℝ) * d := rfl

/-- Counterexample showing the literal recurrence `p_i - p_{i-1} = d(C)` fails probability
normalization at `C = 5`, `d(5) = 0.08`, where the probabilities sum to `2.6 ≠ 1`. -/
theorem linColorProbLiteral_sum_ne_one :
    ∑ i : Fin 5, linColorProbLiteral 5 (0.08 : ℝ) i = 2.6 ∧
      ∑ i : Fin 5, linColorProbLiteral 5 (0.08 : ℝ) i ≠ 1 := by
  have hsum : ∑ i : Fin 5, linColorProbLiteral 5 (0.08 : ℝ) i = 2.6 := by
    rw [Fin.sum_univ_five]; simp only [linColorProbLiteral_def]; norm_num
  exact ⟨hsum, by rw [hsum]; norm_num⟩

end Papers.arxiv_2504_02644
