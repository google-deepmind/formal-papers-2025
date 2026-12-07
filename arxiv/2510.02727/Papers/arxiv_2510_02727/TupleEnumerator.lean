module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Torres, Ramavarapu Sreenivas, Richard
   Sowers, "Path Enumeration by Position-Visit Counts in Recombining Trinomial Trees",
   arXiv:2510.02727 (v2), https://arxiv.org/abs/2510.02727v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02727.Tree
public import Papers.arxiv_2510_02727.Cardinality
public import Papers.arxiv_2510_02727.PositiveSeed
public import Papers.arxiv_2510_02727.MassLayers
public import Papers.arxiv_2510_02727.Symmetry
public import Papers.arxiv_2510_02727.StageReduction
public import PaperLib.Combinatorics.Enumerative.WeakComposition

import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Direct Cardinality-Tuple Enumerator

Formalizes the computable direct cardinality-tuple generator (`genUniqueComb`) and its completeness,
strict descending order, non-duplication, and exact count correctness from `arXiv:2510.02727v2`:

- `weakCompListDesc`, `mem_weakCompListDesc_iff`, `weakCompListDesc_pairwise_desc`,
  `weakCompListDesc_nodup`.
- `buildStageLayerTuple`, `genStageTuples`, `genUniqueCombAux`, `genUniqueComb`.
- `mem_genUniqueComb_iff`, `genUniqueComb_sorted`, `genUniqueComb_nodup`, `length_genUniqueComb`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2510_02727

/-- Recursively enumerate all weak compositions of `i` of length `ℓ` in descending lexicographic
order of `(\alpha_{\ell-1}, \dots, \alpha_0)`. -/
def weakCompListDesc : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | ℓ + 1, i =>
    (List.range (i + 1)).reverse.flatMap fun x ↦ (weakCompListDesc ℓ (i - x)).map (x :: ·)

/-- Membership in `weakCompListDesc ℓ i` coincides with `Combinatorics.weakCompositions ℓ i`. -/
theorem mem_weakCompListDesc_iff {ℓ i : ℕ} {α : List ℕ} :
    α ∈ weakCompListDesc ℓ i ↔ α ∈ Combinatorics.weakCompositions ℓ i := by
  rw [Combinatorics.mem_weakCompositions_iff]
  induction ℓ generalizing i α with
  | zero =>
    cases i with
    | zero =>
      simp only [weakCompListDesc, List.mem_singleton]
      exact ⟨fun h ↦ by simp [h], fun ⟨hl, _⟩ ↦ List.length_eq_zero_iff.mp hl⟩
    | succ i =>
      simp only [weakCompListDesc, List.not_mem_nil, false_iff]
      rintro ⟨hl, hs⟩; rw [List.length_eq_zero_iff.mp hl] at hs; simp at hs
  | succ ℓ ih =>
    simp only [weakCompListDesc, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map,
      ih]
    constructor
    · rintro ⟨x, _, β, ⟨hl, hs⟩, rfl⟩; exact ⟨by simp [hl], by simp [hs]; omega⟩
    · rintro ⟨hl, hs⟩; rcases α with _ | ⟨x, β⟩
      · simp at hl
      · simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hl hs
        exact ⟨x, by omega, β, ⟨hl, by omega⟩, rfl⟩

/-- `weakCompListDesc ℓ i` lists compositions in strictly descending lexicographic order. -/
theorem weakCompListDesc_pairwise_desc (ℓ i : ℕ) :
    (weakCompListDesc ℓ i).Pairwise (fun a b ↦ List.Lex (· < ·) b a) := by
  induction ℓ generalizing i with
  | zero => cases i <;> simp [weakCompListDesc]
  | succ ℓ ih =>
    dsimp only [weakCompListDesc]; rw [List.pairwise_flatMap]
    refine ⟨fun x _ ↦ (List.pairwise_map.mpr ((ih (i - x)).imp fun h ↦ List.Lex.cons h)), ?_⟩
    exact (List.pairwise_reverse.mpr (List.pairwise_lt_range.imp fun h ↦ h)).imp
      fun {x y} hxy a ha b hb ↦ by
        rw [List.mem_map] at ha hb
        obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb; exact List.Lex.rel hxy

private lemma list_lex_irrefl {α : Type*} [LT α] (hirr : ∀ x : α, ¬x < x) :
    ∀ l : List α, ¬List.Lex (· < ·) l l
  | [], h => by cases h
  | x :: xs, h => by
    cases h with | rel hlt => exact hirr x hlt | cons htail => exact list_lex_irrefl hirr xs htail

/-- `weakCompListDesc ℓ i` has no duplicate entries. -/
theorem weakCompListDesc_nodup (ℓ i : ℕ) : (weakCompListDesc ℓ i).Nodup :=
  List.nodup_iff_pairwise_ne.mpr
    (List.Pairwise.imp (S := (· ≠ ·))
      (fun {a b} h (heq : a = b) ↦ list_lex_irrefl Nat.lt_irrefl b (by rw [heq] at h; exact h))
      (weakCompListDesc_pairwise_desc ℓ i))

/-- Construct the stage-`M`, layer-`i` cardinality tuple from a residual weak composition
`\boldsymbol{\alpha}`. -/
def buildStageLayerTuple (D : ℕ) (kStar : ℤ) (M i : ℕ) (α : List ℕ) : VisitCounts D kStar :=
  let ℓ := availSlots D kStar i
  let b : ℤ := ((D : ℤ) + kStar - (i : ℤ)) / 2 - (M : ℤ)
  VisitCounts.ofFn fun k ↦
    if -(M : ℤ) ≤ k ∧ k ≤ b then
      1 + (if -(M : ℤ) < k ∧ k ≤ 0 then 1 else 0) +
        (if kStar ≤ k ∧ k < b then 1 else 0) +
        (if k = b ∧ (ℓ : ℤ) = b + (M : ℤ) + 1 then 1 else 0) +
        (if k + (M : ℤ) < (ℓ : ℤ) then α.getD (ℓ - 1 - (k + (M : ℤ)).toNat) 0 else 0)
    else 0

/-- Emit the seed and all positive-mass layers for stage `M`. -/
def genStageTuples (D : ℕ) (kStar : ℤ) (M : ℕ) (seed : VisitCounts D kStar) :
    List (VisitCounts D kStar) :=
  let layerTuples :=
    ((List.range (D - kStar.toNat - 2 * M)).map (· + 1)).flatMap fun i ↦
      let ℓ := availSlots D kStar i
      if 1 ≤ ℓ then (weakCompListDesc ℓ i).map (buildStageLayerTuple D kStar M i) else []
  seed :: layerTuples

/-- Recursive stage driver for `genUniqueComb`. -/
def genUniqueCombAux (D : ℕ) (kStar : ℤ) :
    ℕ → ℕ → VisitCounts D kStar → List (VisitCounts D kStar)
  | _, 0, _ => []
  | M, 1, seed => genStageTuples D kStar M seed
  | M, rem + 1, seed =>
    genStageTuples D kStar M seed ++
      genUniqueCombAux D kStar (M + 1) rem (shiftAndReseed D kStar M seed)

/-- Computable direct tuple enumerator generating `\mathcal{C}_{D, k^*}` in descending
cardinality order. -/
def genUniqueComb (D : ℕ) (kStar : ℤ) : List (VisitCounts D kStar) :=
  genUniqueCombAux D kStar 0 (maxStage D kStar + 1) (maxPosSeed D kStar)

private lemma genUniqueCombAux_succ_succ (D : ℕ) (kStar : ℤ) (M rem : ℕ)
    (seed : VisitCounts D kStar) :
    genUniqueCombAux D kStar M (rem + 2) seed =
      genStageTuples D kStar M seed ++
        genUniqueCombAux D kStar (M + 1) (rem + 1) (shiftAndReseed D kStar M seed) := rfl

private lemma genUniqueCombAux_eq_flatMap {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    ∀ rem M : ℕ, M + rem ≤ maxStage D kStar →
      genUniqueCombAux D kStar M (rem + 1) (stageSeed D kStar M) =
        ((List.range (rem + 1)).map (M + ·)).flatMap fun m ↦
          genStageTuples D kStar m (stageSeed D kStar m)
  | 0, M, _ => by simp [genUniqueCombAux]
  | rem + 1, M, hbound => by
    rw [genUniqueCombAux_succ_succ,
      shiftAndReseed_stageSeed_eq h0 hk (by omega : M < maxStage D kStar),
      genUniqueCombAux_eq_flatMap h0 hk rem (M + 1) (by omega)]
    conv_rhs =>
      rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, List.range_add, List.map_append,
        List.flatMap_append]
    simp only [List.range_one, List.map_singleton, Nat.add_zero, List.flatMap_singleton]
    congr 1; congr 1; rw [List.map_map]
    exact List.map_congr_left fun j _ ↦ by dsimp [Function.comp_def]; omega

private lemma genUniqueComb_eq_flatMap {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    genUniqueComb D kStar =
      (List.range (maxStage D kStar + 1)).flatMap fun M ↦
        genStageTuples D kStar M (stageSeed D kStar M) := by
  dsimp only [genUniqueComb]
  rw [← stageSeed_zero h0 hk, genUniqueCombAux_eq_flatMap h0 hk (maxStage D kStar) 0 (by omega)]
  congr 1; simp

private lemma sum_range_reflect_getD (α : List ℕ) :
    ∑ idx ∈ Finset.range α.length, α.getD (α.length - 1 - idx) 0 = α.sum := by
  rw [Finset.sum_range_reflect (fun idx ↦ α.getD idx 0) α.length]
  induction α with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm a t.sum, ← ih]; simp

private lemma buildStageLayerTuple_admissible {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {M i : ℕ} (hM : M ≤ maxStage D kStar) (hi1 : 1 ≤ i) (hi2 : i ≤ D - kStar.toNat - 2 * M)
    {α : List ℕ} (hα : α ∈ Combinatorics.weakCompositions (availSlots D kStar i) i) :
    let ℓ := availSlots D kStar i
    let b : ℤ := ((D : ℤ) + kStar - (i : ℤ)) / 2 - (M : ℤ)
    SupportAdmissible D kStar (-(M : ℤ)) b (buildStageLayerTuple D kStar M i α) ∧
      (∀ k : ℤ, buildStageLayerTuple D kStar M i α k =
        if -(M : ℤ) ≤ k ∧ k ≤ b then
          1 + (if -(M : ℤ) < k ∧ k ≤ 0 then 1 else 0) + (if kStar ≤ k ∧ k < b then 1 else 0) +
            (if k = b ∧ (ℓ : ℤ) = b + (M : ℤ) + 1 then 1 else 0) +
            (if k + (M : ℤ) < (ℓ : ℤ) then α.getD (ℓ - 1 - (k + (M : ℤ)).toNat) 0 else 0)
        else 0) := by
  have hspec := maxStage_spec h0 hk
  have hα_spec := Combinatorics.mem_weakCompositions_iff.mp hα
  let ℓ := availSlots D kStar i
  have hℓ_len : α.length = ℓ := hα_spec.1
  let b : ℤ := ((D : ℤ) + kStar - (i : ℤ)) / 2 - (M : ℤ)
  have hℓ_nat : ℓ = (D + kStar.toNat - i + 1) / 2 := by
    dsimp only [ℓ]; rw [availSlots_def,
      show (D : ℤ) + kStar - (i : ℤ) + 1 = ((D + kStar.toNat - i + 1 : ℕ) : ℤ) by omega,
      Int.toNat_natCast]
  have hb_eq : b = (((D + kStar.toNat - i) / 2 : ℕ) : ℤ) - (M : ℤ) := by dsimp only [b]; omega
  have hℓ_cases : (ℓ : ℤ) = b + (M : ℤ) ∨ (ℓ : ℤ) = b + (M : ℤ) + 1 := by omega
  have hkb : kStar ≤ b := by rw [hb_eq]; omega
  have hbkp : b ≤ kPlus D kStar - (M : ℤ) := by
    have h2 := le_two_mul_kPlus_add_one D kStar; rw [hb_eq]; omega
  have hka : kMinus D kStar ≤ -(M : ℤ) := by omega
  have hc_eval : ∀ k : ℤ, buildStageLayerTuple D kStar M i α k =
      if -(M : ℤ) ≤ k ∧ k ≤ b then
        1 + (if -(M : ℤ) < k ∧ k ≤ 0 then 1 else 0) + (if kStar ≤ k ∧ k < b then 1 else 0) +
          (if k = b ∧ (ℓ : ℤ) = b + (M : ℤ) + 1 then 1 else 0) +
          (if k + (M : ℤ) < (ℓ : ℤ) then α.getD (ℓ - 1 - (k + (M : ℤ)).toNat) 0 else 0)
      else 0 := fun k ↦ by
    dsimp only [buildStageLayerTuple]; rw [VisitCounts.ofFn_apply]
    by_cases hmem : k ∈ cardRange D kStar
    · rw [ite_eq_left hmem]
    · rw [ite_eq_right hmem, ite_eq_right]
      intro hkI; rw [mem_cardRange] at hmem; dsimp only [b] at hbkp
      exact hmem ⟨hka.trans hkI.1, hkI.2.trans (by omega)⟩
  refine ⟨⟨fun k _ hkI ↦ by rw [hc_eval, ite_eq_right hkI], ?_, fun k hak hkb' ↦ by
      have hce := hc_eval k; rw [ite_eq_left ⟨hak, hkb'⟩] at hce
      rw [hce]; dsimp only [b]; exact le_self_add.trans le_self_add⟩, hc_eval⟩
  have hIcc_sub : Finset.Icc (-(M : ℤ)) b ⊆ cardRange D kStar := fun k hkI ↦
    mem_cardRange.mpr ⟨hka.trans (Finset.mem_Icc.mp hkI).1,
      (Finset.mem_Icc.mp hkI).2.trans (hbkp.trans (by omega))⟩
  rw [← Finset.sum_subset hIcc_sub
    (fun k _ hkI ↦ by rw [hc_eval, ite_eq_right (by simpa using hkI)])]
  have hcon : ∑ k ∈ Finset.Icc (-(M : ℤ)) b, buildStageLayerTuple D kStar M i α k =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) b, ((1 + (if -(M : ℤ) < k ∧ k ≤ 0 then 1 else 0) +
        (if kStar ≤ k ∧ k < b then 1 else 0) +
        (if k = b ∧ (ℓ : ℤ) = b + (M : ℤ) + 1 then 1 else 0)) +
        (if k + (M : ℤ) < (ℓ : ℤ) then α.getD (ℓ - 1 - (k + (M : ℤ)).toNat) 0 else 0)) :=
    Finset.sum_congr rfl fun k hkI ↦ by rw [hc_eval, ite_eq_left (Finset.mem_Icc.mp hkI)]
  rw [hcon, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Int.card_Icc, smul_eq_mul, mul_one,
    sum_Icc_ite_lt_le le_rfl (h0.trans hkb) (by omega), sum_Icc_ite_le_lt (by omega) le_rfl hkb]
  have hpeak : ∑ k ∈ Finset.Icc (-(M : ℤ)) b,
      (if k = b ∧ (ℓ : ℤ) = b + (M : ℤ) + 1 then (1 : ℕ) else 0) =
      if (ℓ : ℤ) = b + (M : ℤ) + 1 then 1 else 0 := by
    by_cases hℓb : (ℓ : ℤ) = b + (M : ℤ) + 1
    · simp only [hℓb, and_true, Finset.sum_ite_eq']
      exact ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    · simp [hℓb]
  have hα_sum : ∑ k ∈ Finset.Icc (-(M : ℤ)) b,
      (if k + (M : ℤ) < (ℓ : ℤ) then α.getD (ℓ - 1 - (k + (M : ℤ)).toNat) 0 else 0) = i := by
    have hf : (Finset.Icc (-(M : ℤ)) b).filter (fun k ↦ k + (M : ℤ) < (ℓ : ℤ)) =
        Finset.Ico (-(M : ℤ)) ((ℓ : ℤ) - (M : ℤ)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      rcases hℓ_cases with h | h <;> omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hf, ← hα_spec.2,
      ← sum_range_reflect_getD α, hℓ_len]
    exact Finset.sum_bij (fun k _ ↦ (k + (M : ℤ)).toNat)
      (fun k hkI ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hkI; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun idx hidx ↦ ⟨(idx : ℤ) - (M : ℤ), Finset.mem_Ico.mpr (by
        rw [Finset.mem_range] at hidx; omega), by omega⟩)
      (fun _ _ ↦ rfl)
  have hdiv : 2 * (b + (M : ℤ)) +
      (if (ℓ : ℤ) = b + (M : ℤ) + 1 then (1 : ℤ) else 0) =
      (D : ℤ) + kStar - (i : ℤ) := by
    rw [hb_eq, show (((D + kStar.toNat - i) / 2 : ℕ) : ℤ) - (M : ℤ) + (M : ℤ) =
      (((D + kStar.toNat - i) / 2 : ℕ) : ℤ) by ring]
    by_cases hℓb : (ℓ : ℤ) = (((D + kStar.toNat - i) / 2 : ℕ) : ℤ) + 1
    · rw [ite_eq_left hℓb]; omega
    · rw [ite_eq_right hℓb]
      have hℓb' : (ℓ : ℤ) = (((D + kStar.toNat - i) / 2 : ℕ) : ℤ) := by
        rcases hℓ_cases with h | h
        · rw [h, hb_eq]; ring
        · exfalso; exact hℓb (h.trans (by rw [hb_eq]; ring))
      omega
  rw [hpeak, hα_sum]
  clear hcon hpeak hα_sum hc_eval hIcc_sub hℓ_cases hb_eq hℓ_nat
  zify [show 0 ≤ b + 1 - -(M : ℤ) by omega, show 0 ≤ 0 - -(M : ℤ) by omega,
    show 0 ≤ b - kStar by omega]
  omega

private lemma buildStageLayerTuple_stagePositiveMap_spec {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    (hk : kStar ≤ D) {M i : ℕ} (hM : M ≤ maxStage D kStar) (hi1 : 1 ≤ i)
    (hi2 : i ≤ D - kStar.toNat - 2 * M) (hℓ : 1 ≤ availSlots D kStar i) {α : List ℕ}
    (hα : α ∈ Combinatorics.weakCompositions (availSlots D kStar i) i) :
    let c := buildStageLayerTuple D kStar M i α
    ∃ (_ : c ∈ stageBlock D kStar M)
      (hc' : stagePositiveMap D kStar M c ∈ posLayer (D - M) (kStar + (M : ℤ)) i),
      (posLayerEquivWeakComp (by omega : 0 ≤ kStar + (M : ℤ))
        (by have hspec := maxStage_spec h0 hk; rw [Int.ofNat_sub (by omega : M ≤ D)]; omega)
        hi1 (by have hspec := maxStage_spec h0 hk; omega)
        (by rwa [availSlots_shift h0 hk hM hi1 hi2])
        ⟨stagePositiveMap D kStar M c, hc'⟩).1 = α := by
  have hspec := maxStage_spec h0 hk; have hMD : M ≤ D := by omega
  have h0' : 0 ≤ kStar + (M : ℤ) := by omega
  have hks' : kStar + (M : ℤ) ≤ (D - M : ℕ) := by rw [Int.ofNat_sub hMD]; omega
  have hi2' : i ≤ (D - M) - (kStar + (M : ℤ)).toNat := by omega
  have hα_spec := Combinatorics.mem_weakCompositions_iff.mp hα
  let ℓ := availSlots D kStar i
  have hℓ_len : α.length = ℓ := hα_spec.1
  let b : ℤ := ((D : ℤ) + kStar - (i : ℤ)) / 2 - (M : ℤ)
  have hb_eq : b = (((D + kStar.toNat - i) / 2 : ℕ) : ℤ) - (M : ℤ) := by dsimp only [b]; omega
  have hℓ_nat : ℓ = (D + kStar.toNat - i + 1) / 2 := by
    dsimp only [ℓ]; rw [availSlots_def,
      show (D : ℤ) + kStar - (i : ℤ) + 1 = ((D + kStar.toNat - i + 1 : ℕ) : ℤ) by omega,
      Int.toNat_natCast]
  have hℓ_cases : (ℓ : ℤ) = b + (M : ℤ) ∨ (ℓ : ℤ) = b + (M : ℤ) + 1 := by omega
  have hkb : kStar ≤ b := by rw [hb_eq]; omega
  have hbkp : b ≤ kPlus D kStar - (M : ℤ) := by
    have h2 := le_two_mul_kPlus_add_one D kStar; rw [hb_eq]; omega
  have hka : kMinus D kStar ≤ -(M : ℤ) := by omega
  obtain ⟨hadm, hc_eval⟩ := buildStageLayerTuple_admissible h0 hk hM hi1 hi2 hα
  have hres := (mem_cardSet_iff_supportAdmissible_and_support h0 hk hka (by omega) hkb
    (hbkp.trans (by omega)) (buildStageLayerTuple D kStar M i α)).mpr hadm
  have hc_mem : buildStageLayerTuple D kStar M i α ∈ stageBlock D kStar M :=
    mem_stageBlock_iff_supportMin.mpr ⟨hres.1, hres.2.1⟩
  let c' := stagePositiveMap D kStar M (buildStageLayerTuple D kStar M i α)
  have hc'_pos : c' ∈ PosCardSet (D - M) (kStar + (M : ℤ)) :=
    stagePositiveMap_mem_posCardSet h0 hk hM hc_mem
  have hc'_eval : ∀ j : ℤ, c' j = buildStageLayerTuple D kStar M i α (j - (M : ℤ)) -
      (if 1 ≤ j ∧ j ≤ (M : ℤ) then 1 else 0) := fun j ↦ by
    dsimp only [c']; rw [stagePositiveMap_def, VisitCounts.ofFn_apply]
    by_cases hjR : j ∈ cardRange (D - M) (kStar + (M : ℤ))
    · rw [ite_eq_left hjR]
    · rw [ite_eq_right hjR]
      have hce := hc_eval (j - (M : ℤ))
      have hnot : ¬(-(M : ℤ) ≤ j - (M : ℤ) ∧ j - (M : ℤ) ≤ b) := by
        rw [mem_cardRange, kMinus_shift hMD, kPlus_shift hMD] at hjR
        intro hmem'; exact hjR ⟨by omega, by omega⟩
      rw [ite_eq_right hnot] at hce
      rw [hce, Nat.zero_sub]
  have hc'_max : supportMax c' = b + (M : ℤ) :=
    supportMax_eq_of_pos_of_gt_zero
      (by
        have hce := hc_eval b; rw [ite_eq_left ⟨by omega, le_rfl⟩] at hce
        rw [hc'_eval, show b + (M : ℤ) - (M : ℤ) = b by ring, hce]
        split_ifs <;> omega)
      (fun j hj ↦ by
        have hce := hc_eval (j - (M : ℤ))
        rw [ite_eq_right (by omega : ¬(-(M : ℤ) ≤ j - (M : ℤ) ∧ j - (M : ℤ) ≤ b))] at hce
        rw [hc'_eval, hce, Nat.zero_sub])
  have hbm : (b + (M : ℤ)).toNat = (D + kStar.toNat - i) / 2 := by omega
  have hc'_idx : posLayerIndex c' = i := by
    rw [posLayerIndex_def]; dsimp only; rw [hc'_max, hbm]
    have hsum_nat : (D - M) + (kStar + (M : ℤ)).toNat = D + kStar.toNat := by omega
    have hce := hc_eval b
    rw [ite_eq_left ⟨by omega, le_rfl⟩,
      ite_eq_right (by omega : ¬(kStar ≤ b ∧ b < b))] at hce
    rcases hℓ_cases with h | h
    · have hc'_top : c' (b + (M : ℤ)) = 1 := by
        rw [hc'_eval, show b + (M : ℤ) - (M : ℤ) = b by ring, hce,
          ite_eq_right (by omega : ¬(b = b ∧ (ℓ : ℤ) = b + (M : ℤ) + 1)),
          ite_eq_right (by omega : ¬(b + (M : ℤ) < (ℓ : ℤ)))]
        split_ifs <;> omega
      rw [hc'_top, ite_eq_left rfl, hsum_nat]; omega
    · have hc'_top : c' (b + (M : ℤ)) = 2 + α.getD (ℓ - 1 - (D + kStar.toNat - i) / 2) 0 := by
        have htop_ite : (if b = b ∧ (ℓ : ℤ) = b + (M : ℤ) + 1 then (1 : ℕ) else 0) = 1 :=
          ite_eq_left ⟨rfl, h⟩
        have hα_ite : (if b + (M : ℤ) < (ℓ : ℤ) then
              α.getD (ℓ - 1 - (b + (M : ℤ)).toNat) 0 else 0) =
            α.getD (ℓ - 1 - (D + kStar.toNat - i) / 2) 0 := by
          rw [ite_eq_left (by omega : b + (M : ℤ) < (ℓ : ℤ)), hbm]
        rw [hc'_eval, show b + (M : ℤ) - (M : ℤ) = b by ring, hce, htop_ite, hα_ite]
        split_ifs <;> omega
      rw [hc'_top, ite_eq_right (by omega), hsum_nat]; omega
  refine ⟨hc_mem, mem_posLayer_iff.mpr ⟨hc'_pos, hc'_idx⟩, ?_⟩
  rw [posLayerEquivWeakComp_apply_val h0' hks' hi1 hi2'
    (by rwa [availSlots_shift h0 hk hM hi1 hi2]), availSlots_shift h0 hk hM hi1 hi2]
  refine List.ext_getElem (by simp [hα_spec.1]) fun r hr1 hr2 ↦ ?_
  rw [List.length_map, List.length_range] at hr1
  simp only [List.getElem_map, List.getElem_range]
  change c' ((ℓ - 1 - r : ℕ) : ℤ) -
      (if ℓ - 1 - r < (kStar + (M : ℤ)).toNat then 1 else 2) = α[r]
  have hce := hc_eval (((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ))
  rw [ite_eq_left (by rcases hℓ_cases with h | h <;> omega :
      -(M : ℤ) ≤ ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) ∧
        ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) ≤ b),
    show (((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ)) + (M : ℤ) = ((ℓ - 1 - r : ℕ) : ℤ) by ring,
    ite_eq_left (by omega : ((ℓ - 1 - r : ℕ) : ℤ) < (ℓ : ℤ)), Int.toNat_natCast,
    show ℓ - 1 - (ℓ - 1 - r) = r by omega] at hce
  rw [hc'_eval, hce, List.getD_eq_getElem _ _ hr2]
  have hband_iff : (1 ≤ ((ℓ - 1 - r : ℕ) : ℤ) ∧ ((ℓ - 1 - r : ℕ) : ℤ) ≤ (M : ℤ)) ↔
      (-(M : ℤ) < ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) ∧
        ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) ≤ 0) := by omega
  by_cases hlt_k : ℓ - 1 - r < (kStar + (M : ℤ)).toNat
  · rw [ite_eq_left hlt_k,
      ite_eq_right (by omega : ¬(kStar ≤ ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) ∧
        ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) < b)),
      ite_eq_right (by omega : ¬(((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) = b ∧
        (ℓ : ℤ) = b + (M : ℤ) + 1))]
    by_cases hband : 1 ≤ ((ℓ - 1 - r : ℕ) : ℤ) ∧ ((ℓ - 1 - r : ℕ) : ℤ) ≤ (M : ℤ)
    · rw [ite_eq_left hband, ite_eq_left (hband_iff.mp hband)]; omega
    · rw [ite_eq_right hband, ite_eq_right (mt hband_iff.mpr hband)]; omega
  · rw [ite_eq_right hlt_k]
    by_cases hband : 1 ≤ ((ℓ - 1 - r : ℕ) : ℤ) ∧ ((ℓ - 1 - r : ℕ) : ℤ) ≤ (M : ℤ)
    · rw [ite_eq_left hband, ite_eq_left (hband_iff.mp hband)]
      by_cases hlt_b : ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) < b
      · rw [ite_eq_left ⟨by omega, hlt_b⟩,
          ite_eq_right (by omega : ¬(((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) = b ∧
            (ℓ : ℤ) = b + (M : ℤ) + 1))]
        omega
      · rw [ite_eq_right (by omega : ¬(kStar ≤ ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) ∧
            ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) < b)),
          ite_eq_left (by rcases hℓ_cases with h | h <;> omega :
            ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) = b ∧ (ℓ : ℤ) = b + (M : ℤ) + 1)]
        omega
    · rw [ite_eq_right hband, ite_eq_right (mt hband_iff.mpr hband)]
      by_cases hlt_b : ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) < b
      · rw [ite_eq_left ⟨by omega, hlt_b⟩,
          ite_eq_right (by omega : ¬(((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) = b ∧
            (ℓ : ℤ) = b + (M : ℤ) + 1))]
        omega
      · rw [ite_eq_right (by omega : ¬(kStar ≤ ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) ∧
            ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) < b)),
          ite_eq_left (by rcases hℓ_cases with h | h <;> omega :
            ((ℓ - 1 - r : ℕ) : ℤ) - (M : ℤ) = b ∧ (ℓ : ℤ) = b + (M : ℤ) + 1)]
        omega

private lemma buildStageLayerTuple_spec {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {M i : ℕ} (hM : M ≤ maxStage D kStar) (hi1 : 1 ≤ i) (hi2 : i ≤ D - kStar.toNat - 2 * M)
    (hℓ : 1 ≤ availSlots D kStar i) {α : List ℕ}
    (hα : α ∈ Combinatorics.weakCompositions (availSlots D kStar i) i) :
    let c := buildStageLayerTuple D kStar M i α
    ∃ (hc : c ∈ stageBlock D kStar M),
      let c' := (stageBlockEquivPosCardSet h0 hk hM ⟨c, hc⟩).1
      ∃ (hc' : c' ∈ posLayer (D - M) (kStar + (M : ℤ)) i),
        (posLayerEquivWeakComp (by omega : 0 ≤ kStar + (M : ℤ))
          (by have hspec := maxStage_spec h0 hk; rw [Int.ofNat_sub (by omega : M ≤ D)]; omega)
          hi1 (by have hspec := maxStage_spec h0 hk; omega)
          (by rwa [availSlots_shift h0 hk hM hi1 hi2]) ⟨c', hc'⟩).1 = α := by
  obtain ⟨hc, hc', hres⟩ := buildStageLayerTuple_stagePositiveMap_spec h0 hk hM hi1 hi2 hℓ hα
  exact ⟨hc, hc', hres⟩

private lemma genStageTuples_mem_stageBlock {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {M : ℕ} (hM : M ≤ maxStage D kStar) {c : VisitCounts D kStar}
    (hc : c ∈ genStageTuples D kStar M (stageSeed D kStar M)) :
    c ∈ stageBlock D kStar M := by
  dsimp only [genStageTuples] at hc
  rcases List.mem_cons.mp hc with rfl | hcL
  · exact stageSeed_mem_stageBlock h0 hk hM
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hcL
    obtain ⟨i, ⟨i₀, hi₀, rfl⟩, hci⟩ := hcL
    split_ifs at hci with hℓ
    · rw [List.mem_map] at hci; obtain ⟨α, hα, rfl⟩ := hci
      exact (buildStageLayerTuple_spec h0 hk hM (by omega) (by omega) hℓ
        (mem_weakCompListDesc_iff.mp hα)).1
    · simp at hci

/-- Completeness and soundness of `genUniqueComb`: `c ∈ genUniqueComb D kStar ↔ c ∈ cardSet D
kStar`. -/
theorem mem_genUniqueComb_iff {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {c : VisitCounts D kStar} :
    c ∈ genUniqueComb D kStar ↔ c ∈ cardSet D kStar := by
  rw [genUniqueComb_eq_flatMap h0 hk, List.mem_flatMap]
  constructor
  · rintro ⟨M, hM, hc⟩; rw [List.mem_range] at hM
    exact (mem_stageBlock.mp (genStageTuples_mem_stageBlock h0 hk (by omega) hc)).1
  · intro hc; rw [cardSet_eq_biUnion_stageBlock D kStar, Finset.mem_biUnion] at hc
    obtain ⟨M, hM, hcB⟩ := hc; rw [Finset.mem_Icc] at hM
    refine ⟨M, List.mem_range.mpr (by omega), ?_⟩
    have hspec := maxStage_spec h0 hk; have hMD : M ≤ D := by omega
    have h0' : 0 ≤ kStar + (M : ℤ) := by omega
    have hks' : kStar + (M : ℤ) ≤ (D - M : ℕ) := by rw [Int.ofNat_sub hMD]; omega
    let c' := (stageBlockEquivPosCardSet h0 hk hM.2 ⟨c, hcB⟩).1
    have hc'_pos := (stageBlockEquivPosCardSet h0 hk hM.2 ⟨c, hcB⟩).2
    let i := posLayerIndex c'
    have hi_le : i ≤ (D - M) - (kStar + (M : ℤ)).toNat := posLayerIndex_le hc'_pos
    have hi_le' : i ≤ D - kStar.toNat - 2 * M := by omega
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · have hc'_layer0 : c' ∈ posLayer (D - M) (kStar + (M : ℤ)) 0 :=
        mem_posLayer_iff.mpr ⟨hc'_pos, hi0⟩
      rw [posLayer_zero h0' hks', Finset.mem_singleton] at hc'_layer0
      have hc_eq : c = stageSeed D kStar M := by
        have hinj : stageBlockEquivPosCardSet h0 hk hM.2 ⟨c, hcB⟩ =
            stageBlockEquivPosCardSet h0 hk hM.2
              ⟨stageSeed D kStar M, stageSeed_mem_stageBlock h0 hk hM.2⟩ := by
          apply Subtype.ext
          rw [stageBlockEquivPosCardSet_apply, stageBlockEquivPosCardSet_apply,
            stagePositiveMap_stageSeed h0 hk hM.2]
          exact hc'_layer0
        exact congrArg Subtype.val ((stageBlockEquivPosCardSet h0 hk hM.2).injective hinj)
      rw [hc_eq]; exact List.mem_cons_self
    · have hc'_layer : c' ∈ posLayer (D - M) (kStar + (M : ℤ)) i :=
        mem_posLayer_iff.mpr ⟨hc'_pos, rfl⟩
      have hav_eq : availSlots (D - M) (kStar + (M : ℤ)) i = availSlots D kStar i :=
        availSlots_shift h0 hk hM.2 hi1 hi_le'
      have hℓ_pos : 1 ≤ availSlots D kStar i := by
        by_contra hℓ0; push Not at hℓ0
        have hℓ0' : availSlots (D - M) (kStar + (M : ℤ)) i = 0 := by omega
        rw [posLayer_eq_empty_of_availSlots_zero hi1 hℓ0'] at hc'_layer
        exact Finset.notMem_empty _ hc'_layer
      have hℓ_pos' : 1 ≤ availSlots (D - M) (kStar + (M : ℤ)) i := hav_eq ▸ hℓ_pos
      let α := (posLayerEquivWeakComp h0' hks' hi1 hi_le hℓ_pos' ⟨c', hc'_layer⟩).1
      have hα' := (posLayerEquivWeakComp h0' hks' hi1 hi_le hℓ_pos' ⟨c', hc'_layer⟩).2
      have hα : α ∈ Combinatorics.weakCompositions (availSlots D kStar i) i := hav_eq ▸ hα'
      obtain ⟨hc_b, hc'_b, hα_b⟩ := buildStageLayerTuple_spec h0 hk hM.2 hi1 hi_le' hℓ_pos hα
      have hc'_eq : (stageBlockEquivPosCardSet h0 hk hM.2
          ⟨buildStageLayerTuple D kStar M i α, hc_b⟩).1 = c' := by
        have hinj : posLayerEquivWeakComp h0' hks' hi1 hi_le hℓ_pos'
            ⟨(stageBlockEquivPosCardSet h0 hk hM.2
              ⟨buildStageLayerTuple D kStar M i α, hc_b⟩).1, hc'_b⟩ =
            posLayerEquivWeakComp h0' hks' hi1 hi_le hℓ_pos' ⟨c', hc'_layer⟩ :=
          Subtype.ext hα_b
        have hinj' := (posLayerEquivWeakComp h0' hks' hi1 hi_le hℓ_pos').injective hinj
        exact congrArg (Subtype.val :
          { x // x ∈ posLayer (D - M) (kStar + (M : ℤ)) i } → _) hinj'
      have hc_eq : buildStageLayerTuple D kStar M i α = c :=
        congrArg Subtype.val ((stageBlockEquivPosCardSet h0 hk hM.2).injective (Subtype.ext hc'_eq))
      dsimp only [genStageTuples]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_map.mpr ⟨i - 1,
        List.mem_range.mpr (by omega), by omega⟩, ?_⟩)
      rw [ite_eq_left hℓ_pos, List.mem_map]; exact ⟨α, mem_weakCompListDesc_iff.mpr hα, hc_eq⟩

private lemma pairwise_flatMap_range {α : Type*} (n : ℕ) (f : ℕ → List α) (R : α → α → Prop)
    (h1 : ∀ i < n, (f i).Pairwise R)
    (h2 : ∀ i j, i < j → j < n → ∀ a ∈ f i, ∀ b ∈ f j, R a b) :
    ((List.range n).flatMap f).Pairwise R := by
  rw [List.pairwise_flatMap]
  refine ⟨fun i hi ↦ h1 i (List.mem_range.mp hi), ?_⟩
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  rw [List.length_range] at ha hb
  simp only [List.getElem_range]
  exact h2 a b hab hb

/-- `genUniqueComb D kStar` lists `cardSet D kStar` in strictly descending `cardPrec` order. -/
theorem genUniqueComb_sorted {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    (genUniqueComb D kStar).Pairwise (fun c₁ c₂ ↦ cardPrec c₂ c₁) := by
  rw [genUniqueComb_eq_flatMap h0 hk]
  refine pairwise_flatMap_range (maxStage D kStar + 1) _ _ (fun M hM ↦ ?_)
    fun M₁ M₂ hM₁₂ hM₂ c₁ hc₁ c₂ hc₂ ↦ Or.inl (by
      have hm₁ := (mem_stageBlock_iff_supportMin.mp
        (genStageTuples_mem_stageBlock h0 hk (by omega) hc₁)).2
      have hm₂ := (mem_stageBlock_iff_supportMin.mp
        (genStageTuples_mem_stageBlock h0 hk (by omega) hc₂)).2
      rw [hm₁, hm₂]; omega)
  have hM' : M ≤ maxStage D kStar := by omega
  have hspec := maxStage_spec h0 hk; have hMD : M ≤ D := by omega
  have h0' : 0 ≤ kStar + (M : ℤ) := by omega
  have hks' : kStar + (M : ℤ) ≤ (D - M : ℕ) := by rw [Int.ofNat_sub hMD]; omega
  dsimp only [genStageTuples]; rw [List.pairwise_cons]
  refine ⟨fun c hc ↦ cardPrec_stageSeed_of_ne h0 hk hM'
    (genStageTuples_mem_stageBlock h0 hk hM' (List.mem_cons_of_mem _ hc)) fun heq ↦ ?_, ?_⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hc
    obtain ⟨i, ⟨i₀, hi₀, rfl⟩, hci⟩ := hc; split_ifs at hci with hℓ
    · rw [List.mem_map] at hci; obtain ⟨α, hα, hbuild⟩ := hci
      obtain ⟨hc_b, hc'_b, _⟩ := buildStageLayerTuple_spec h0 hk hM' (by omega) (by omega) hℓ
        (mem_weakCompListDesc_iff.mp hα)
      have hc'_seed : (stageBlockEquivPosCardSet h0 hk hM'
          ⟨buildStageLayerTuple D kStar M (i₀ + 1) α, hc_b⟩).1 =
          maxPosSeed (D - M) (kStar + (M : ℤ)) := by
        rw [stageBlockEquivPosCardSet_apply]; dsimp only
        rw [hbuild, heq, stagePositiveMap_stageSeed h0 hk hM']
      have hlayer0 : maxPosSeed (D - M) (kStar + (M : ℤ)) ∈
          posLayer (D - M) (kStar + (M : ℤ)) 0 := by
        rw [posLayer_zero h0' hks']; exact Finset.mem_singleton_self _
      have h0_idx := (mem_posLayer_iff.mp hlayer0).2
      have hpos_idx := (mem_posLayer_iff.mp (hc'_seed ▸ hc'_b)).2; omega
    · simp at hci
  · rw [List.flatMap_map]
    refine pairwise_flatMap_range (D - kStar.toNat - 2 * M) _ _ (fun i₀ hi₀ ↦ ?_)
      fun i₁ i₂ hi₁₂ hi₂ c₁ hc₁ c₂ hc₂ ↦ ?_
    · split_ifs with hℓ
      · rw [List.pairwise_map, List.pairwise_iff_getElem]; intro a b ha hb hab
        let ℓ := availSlots D kStar (i₀ + 1)
        have hdesc := List.pairwise_iff_getElem.mp
          (weakCompListDesc_pairwise_desc ℓ (i₀ + 1)) a b ha hb hab
        obtain ⟨hc₁, hc₁', hlex₁⟩ := buildStageLayerTuple_spec h0 hk hM' (by omega) (by omega) hℓ
          (mem_weakCompListDesc_iff.mp (List.getElem_mem ha))
        obtain ⟨hc₂, hc₂', hlex₂⟩ := buildStageLayerTuple_spec h0 hk hM' (by omega) (by omega) hℓ
          (mem_weakCompListDesc_iff.mp (List.getElem_mem hb))
        have hc₁'' : stagePositiveMap D kStar M
            (buildStageLayerTuple D kStar M (i₀ + 1) (weakCompListDesc ℓ (i₀ + 1))[a]) ∈
            posLayer (D - M) (kStar + (M : ℤ)) (i₀ + 1) := hc₁'
        have hc₂'' : stagePositiveMap D kStar M
            (buildStageLayerTuple D kStar M (i₀ + 1) (weakCompListDesc ℓ (i₀ + 1))[b]) ∈
            posLayer (D - M) (kStar + (M : ℤ)) (i₀ + 1) := hc₂'
        have hlex₁' : (posLayerEquivWeakComp h0' hks' (by omega) (by omega)
            (by rwa [availSlots_shift h0 hk hM' (by omega) (by omega)])
            ⟨stagePositiveMap D kStar M
              (buildStageLayerTuple D kStar M (i₀ + 1) (weakCompListDesc ℓ (i₀ + 1))[a]),
              hc₁''⟩).1 = (weakCompListDesc ℓ (i₀ + 1))[a] := hlex₁
        have hlex₂' : (posLayerEquivWeakComp h0' hks' (by omega) (by omega)
            (by rwa [availSlots_shift h0 hk hM' (by omega) (by omega)])
            ⟨stagePositiveMap D kStar M
              (buildStageLayerTuple D kStar M (i₀ + 1) (weakCompListDesc ℓ (i₀ + 1))[b]),
              hc₂''⟩).1 = (weakCompListDesc ℓ (i₀ + 1))[b] := hlex₂
        exact (cardPrec_stagePositiveMap_iff h0 hk hM' hc₂ hc₁).mpr
          ((cardPrec_posLayer_iff_lex h0' hks' (by omega) (by omega)
            (by rwa [availSlots_shift h0 hk hM' (by omega) (by omega)]) hc₂'' hc₁'').mpr
            (by rw [hlex₁', hlex₂']; exact hdesc))
      · exact List.Pairwise.nil
    · split_ifs at hc₁ with hℓ₁ <;> split_ifs at hc₂ with hℓ₂
      · rw [List.mem_map] at hc₁ hc₂
        obtain ⟨α₁, hα₁, rfl⟩ := hc₁; obtain ⟨α₂, hα₂, rfl⟩ := hc₂
        obtain ⟨hB₁, hL₁, _⟩ := buildStageLayerTuple_spec h0 hk hM' (by omega) (by omega) hℓ₁
          (mem_weakCompListDesc_iff.mp hα₁)
        obtain ⟨hB₂, hL₂, _⟩ := buildStageLayerTuple_spec h0 hk hM' (by omega) (by omega) hℓ₂
          (mem_weakCompListDesc_iff.mp hα₂)
        have hm₁ : stagePositiveMap D kStar M (buildStageLayerTuple D kStar M (i₁ + 1) α₁) ∈
            posLayer (D - M) (kStar + (M : ℤ)) (i₁ + 1) := hL₁
        have hm₂ : stagePositiveMap D kStar M (buildStageLayerTuple D kStar M (i₂ + 1) α₂) ∈
            posLayer (D - M) (kStar + (M : ℤ)) (i₂ + 1) := hL₂
        have hi₁ := (mem_posLayer_iff.mp hm₁).2; have hi₂ := (mem_posLayer_iff.mp hm₂).2
        exact (cardPrec_stagePositiveMap_iff h0 hk hM' hB₂ hB₁).mpr
          (cardPrec_of_posLayerIndex_lt (mem_posLayer_iff.mp hm₁).1 (mem_posLayer_iff.mp hm₂).1
            (by omega))
      all_goals simp at *

/-- `genUniqueComb D kStar` emits every admissible tuple without duplicates. -/
theorem genUniqueComb_nodup {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    (genUniqueComb D kStar).Nodup :=
  List.nodup_iff_pairwise_ne.mpr
    (List.Pairwise.imp (S := (· ≠ ·))
      (fun {c₁ c₂} h (heq : c₁ = c₂) ↦ cardPrec_irrefl c₂ (by rw [heq] at h; exact h))
      (genUniqueComb_sorted h0 hk))

/-- The number of tuples emitted by `genUniqueComb D kStar` equals `(cardSet D kStar).card`. -/
theorem length_genUniqueComb {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    (genUniqueComb D kStar).length = (cardSet D kStar).card := by
  classical
  have hset : (genUniqueComb D kStar).toFinset = cardSet D kStar := by
    ext c; rw [List.mem_toFinset, mem_genUniqueComb_iff h0 hk]
  rw [← hset, List.toFinset_card_of_nodup (genUniqueComb_nodup h0 hk)]

end Papers.arxiv_2510_02727

end
