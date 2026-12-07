module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Honghu Liu, Zi Wang, "Note on
   a theorem of Birch--Erdős and m-ary partitions", arXiv:2503.11676v3,
   https://arxiv.org/abs/2503.11676. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11676.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Combinatorial Recurrence for $f_{2,q}(n)$

This module formalizes Section 3 of Ding, Liu, and Wang, *Note on a theorem of Birch--Erdős and
$m$-ary partitions* (`arXiv:2503.11676v3`):

* Restricted representation sets and counts $f_{\mathcal{A},\overline{\mathcal{B}}}(n)$,
  $f_{\mathcal{A}}(n)$, and $f_{\overline{\mathcal{B}}}(n)$ for base $p = 2$.
* Inclusion-exclusion bijections over binary prefixes $\{1, 2, \dots, 2^t\}$ (`lemma3_1` and
  `lemma3_2`, proved in full generality for all $q \ge 1$ and $t, n \in \mathbb{N}$).
* The exact recurrence $f_{2,q}(n + 1) = f_{2,q}(n) + [q \mid n + 1]\, f_{2,q}((n + 1)/q)$ for
  odd $q > 2$ and all $n \in \mathbb{N}$ (`theorem2`).

## Main declarations

* `Papers.«arxiv-2503.11676».expRepRestrictSet`, `Papers.«arxiv-2503.11676».expRepRestrictCount`
* `Papers.«arxiv-2503.11676».expRepIncCount`, `Papers.«arxiv-2503.11676».expRepExcCount`
* `Papers.«arxiv-2503.11676».lemma3_1`, `Papers.«arxiv-2503.11676».lemma3_2`
* `Papers.«arxiv-2503.11676».theorem2`

## Source correspondence

* Section 3 restricted count definitions: `expRepRestrictSet`, `expRepRestrictCount`,
  `expRepIncCount`, `expRepExcCount`.
* `\label{lemma2}`: `lemma3_1`.
* `\label{lemma3}`: `lemma3_2`.
* `\label{thm2}`: `theorem2`.
-/

public section

namespace Papers.arxiv_2503_11676

open scoped BigOperators

/-! ### 1. Restricted Exponential-Type Counts -/

/-- The restricted representation set for $f_{\mathcal{A}, \overline{\mathcal{B}}}(n)$ with base
`p = 2`: representations of `n` by distinct elements of `expPairSet 2 q` containing every element
of `A` and avoiding every element of `B`. -/
def expRepRestrictSet (q n : ℕ) (A B : Set ℕ) : Set (Finset ℕ) :=
  {F : Finset ℕ | F ∈ expRepSet 2 q n ∧ (∀ a ∈ A, a ∈ F) ∧ (∀ b ∈ B, b ∉ F)}

/-- Definitional unfolding of `expRepRestrictSet`. -/
theorem expRepRestrictSet_def (q n : ℕ) (A B : Set ℕ) :
    expRepRestrictSet q n A B =
      {F : Finset ℕ | F ∈ expRepSet 2 q n ∧ (∀ a ∈ A, a ∈ F) ∧ (∀ b ∈ B, b ∉ F)} := by rfl

/-- Membership characterization for `expRepRestrictSet`. -/
@[simp, grind =]
theorem mem_expRepRestrictSet_iff {q n : ℕ} {A B : Set ℕ} {F : Finset ℕ} :
    F ∈ expRepRestrictSet q n A B ↔
      F ∈ expRepSet 2 q n ∧ (∀ a ∈ A, a ∈ F) ∧ (∀ b ∈ B, b ∉ F) := by rfl

/-- The restricted count $f_{\mathcal{A}, \overline{\mathcal{B}}}(n)$ for `p = 2`. -/
noncomputable def expRepRestrictCount (q n : ℕ) (A B : Set ℕ) : ℕ :=
  (expRepRestrictSet q n A B).ncard

/-- Inclusion-restricted count $f_{\mathcal{A}}(n) = f_{\mathcal{A}, \overline{\emptyset}}(n)$. -/
noncomputable def expRepIncCount (q n : ℕ) (A : Set ℕ) : ℕ :=
  expRepRestrictCount q n A ∅

/-- Exclusion-restricted count $f_{\overline{\mathcal{B}}}(n) =
f_{\emptyset, \overline{\mathcal{B}}}(n)$. -/
noncomputable def expRepExcCount (q n : ℕ) (B : Set ℕ) : ℕ :=
  expRepRestrictCount q n ∅ B

/-- Definitional unfolding of `expRepRestrictCount`. -/
theorem expRepRestrictCount_def (q n : ℕ) (A B : Set ℕ) :
    expRepRestrictCount q n A B = (expRepRestrictSet q n A B).ncard := by rfl

/-- Definitional unfolding of `expRepIncCount`. -/
theorem expRepIncCount_def (q n : ℕ) (A : Set ℕ) :
    expRepIncCount q n A = expRepRestrictCount q n A ∅ := by rfl

/-- Definitional unfolding of `expRepExcCount`. -/
theorem expRepExcCount_def (q n : ℕ) (B : Set ℕ) :
    expRepExcCount q n B = expRepRestrictCount q n ∅ B := by rfl

/-- With empty inclusion and exclusion constraints, `expRepRestrictCount` equals `expRepCount`. -/
@[simp]
theorem expRepRestrictCount_empty_empty (q n : ℕ) :
    expRepRestrictCount q n ∅ ∅ = expRepCount 2 q n := by
  rw [expRepRestrictCount_def, expRepCount_def]
  congr 1
  ext F
  simp

private lemma expRepRestrictSet_finite {q n : ℕ} (hq : 1 ≤ q) (A B : Set ℕ) :
    (expRepRestrictSet q n A B).Finite :=
  (expRepSet_finite (by decide : 1 ≤ 2) hq).subset (fun _ hF ↦ hF.1)

private lemma expRepRestrictCount_split {q n : ℕ} (hq : 1 ≤ q) (A B : Set ℕ) (x : ℕ) :
    expRepRestrictCount q n A B =
      expRepRestrictCount q n (insert x A) B + expRepRestrictCount q n A (insert x B) := by
  classical
  have hfin : (expRepRestrictSet q n A B).Finite := expRepRestrictSet_finite hq A B
  have h1 : expRepRestrictSet q n (insert x A) B =
      {F ∈ expRepRestrictSet q n A B | x ∈ F} := by
    ext F
    simp only [mem_expRepRestrictSet_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨hF, hA, hB⟩
      exact ⟨⟨hF, fun a ha ↦ hA a (Or.inr ha), hB⟩, hA x (Or.inl rfl)⟩
    · rintro ⟨⟨hF, hA, hB⟩, hx⟩
      refine ⟨hF, ?_, hB⟩
      rintro a (rfl | ha)
      · exact hx
      · exact hA a ha
  have h2 : expRepRestrictSet q n A (insert x B) =
      {F ∈ expRepRestrictSet q n A B | x ∉ F} := by
    ext F
    simp only [mem_expRepRestrictSet_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨hF, hA, hB⟩
      exact ⟨⟨hF, hA, fun b hb ↦ hB b (Or.inr hb)⟩, hB x (Or.inl rfl)⟩
    · rintro ⟨⟨hF, hA, hB⟩, hx⟩
      refine ⟨hF, hA, ?_⟩
      rintro b (rfl | hb)
      · exact hx
      · exact hB b hb
  have hunion : expRepRestrictSet q n A B =
      expRepRestrictSet q n (insert x A) B ∪ expRepRestrictSet q n A (insert x B) := by
    rw [h1, h2]
    ext F
    simp only [Set.mem_union, Set.mem_sep_iff]
    tauto
  have hdisj : Disjoint (expRepRestrictSet q n (insert x A) B)
      (expRepRestrictSet q n A (insert x B)) := by
    rw [h1, h2, Set.disjoint_left]
    intro F hF1 hF2
    exact hF2.2 hF1.2
  rw [expRepRestrictCount_def, expRepRestrictCount_def, expRepRestrictCount_def, hunion,
    Set.ncard_union_eq hdisj (hfin.subset (by rw [h1]; exact Set.sep_subset _ _))
      (hfin.subset (by rw [h2]; exact Set.sep_subset _ _))]

private def powTwoSet (t : ℕ) : Set ℕ :=
  {x | ∃ i ≤ t, x = 2 ^ i}

private def powTwoFinset (t : ℕ) : Finset ℕ :=
  (Finset.range (t + 1)).image (2 ^ ·)

private lemma mem_powTwoFinset_iff {t x : ℕ} :
    x ∈ powTwoFinset t ↔ x ∈ powTwoSet t := by
  simp only [powTwoFinset, Finset.mem_image, Finset.mem_range, powTwoSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, Nat.lt_succ_iff.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, Nat.lt_succ_iff.mpr hi, rfl⟩

private lemma sum_powTwoFinset (t : ℕ) : (powTwoFinset t).sum id = 2 ^ (t + 1) - 1 := by
  have hinj : Function.Injective (2 ^ · : ℕ → ℕ) := Nat.pow_right_injective (by decide)
  rw [powTwoFinset, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  simp only [id_eq]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ 2 (by decide)
    have hpow2 : 2 ^ (t + 1 + 1) = 2 ^ (t + 1) + 2 ^ (t + 1) := by ring
    omega

private lemma powTwoFinset_subset_expPairSet (q t : ℕ) :
    ∀ x ∈ powTwoFinset t, x ∈ expPairSet 2 q := by
  intro x hx
  rcases mem_powTwoFinset_iff.mp hx with ⟨i, _, rfl⟩
  exact pow_mem_expPairSet_left 2 q i

private lemma pow_succ_not_mem_powTwoFinset (t : ℕ) : 2 ^ (t + 1) ∉ powTwoFinset t := by
  intro h
  rcases mem_powTwoFinset_iff.mp h with ⟨i, hi, heq⟩
  have hlt : 2 ^ i < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

private lemma powTwoSet_succ (t : ℕ) :
    powTwoSet (t + 1) = insert (2 ^ (t + 1)) (powTwoSet t) := by
  ext x
  simp only [powTwoSet, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨i, Nat.lt_succ_iff.mp hlt, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨t + 1, le_rfl, rfl⟩
    · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩

/-! ### 2. Combinatorial Bijections and Exact Recurrence -/

/-- For any integer $q \ge 1$ and $t, n \in \mathbb{N}$, trading the summand $2^{t+1}$ for
$\{1, 2, \dots, 2^t\}$ yields
$$f_{\{2^{t+1}\}, \overline{\{1, 2, \dots, 2^t\}}}(n + 1) =
  f_{\{1, 2, \dots, 2^t\}, \overline{\{2^{t+1}\}}}(n).$$ -/
theorem lemma3_1 {q : ℕ} (hq : 1 ≤ q) (t n : ℕ) :
    expRepRestrictCount q (n + 1) {2 ^ (t + 1)} {x | ∃ i ≤ t, x = 2 ^ i} =
      expRepRestrictCount q n {x | ∃ i ≤ t, x = 2 ^ i} {2 ^ (t + 1)} := by
  classical
  let L := expRepRestrictSet q (n + 1) {2 ^ (t + 1)} (powTwoSet t)
  let R := expRepRestrictSet q n (powTwoSet t) {2 ^ (t + 1)}
  let φ : Finset ℕ → Finset ℕ := fun F ↦ F.erase (2 ^ (t + 1)) ∪ powTwoFinset t
  let ψ : Finset ℕ → Finset ℕ := fun G ↦ insert (2 ^ (t + 1)) (G \ powTwoFinset t)
  have hφ_mem : ∀ F ∈ L, φ F ∈ R := by
    intro F hF
    rw [mem_expRepRestrictSet_iff] at hF
    have h2t1 : 2 ^ (t + 1) ∈ F := hF.2.1 _ rfl
    have hdisj : Disjoint (F.erase (2 ^ (t + 1))) (powTwoFinset t) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hF.2.2 x (mem_powTwoFinset_iff.mp hx2) (Finset.mem_of_mem_erase hx1)
    have hsumF : ∑ x ∈ F.erase (2 ^ (t + 1)), x + 2 ^ (t + 1) = n + 1 := by
      have hs := Finset.sum_erase_add F id h2t1
      simp only [id_eq] at hs ⊢
      have hFsum : ∑ x ∈ F, x = n + 1 := hF.1.2
      omega
    have hpow1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ 2 (by decide)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact hF.1.1 x (Finset.mem_of_mem_erase hx1)
      · exact powTwoFinset_subset_expPairSet q t x hx2
    · rw [Finset.sum_union hdisj, sum_powTwoFinset]
      simp only [id_eq]
      omega
    · intro a ha
      exact Finset.mem_union_right _ (mem_powTwoFinset_iff.mpr ha)
    · intro b hb
      rw [Set.mem_singleton_iff.mp hb, Finset.mem_union]
      rintro (h1 | h2)
      · exact Finset.notMem_erase _ _ h1
      · exact pow_succ_not_mem_powTwoFinset t h2
  have hψ_mem : ∀ G ∈ R, ψ G ∈ L := by
    intro G hG
    rw [mem_expRepRestrictSet_iff] at hG
    have hsub : powTwoFinset t ⊆ G := fun x hx ↦ hG.2.1 x (mem_powTwoFinset_iff.mp hx)
    have hnot : 2 ^ (t + 1) ∉ G \ powTwoFinset t :=
      fun h ↦ hG.2.2 _ rfl (Finset.mem_sdiff.mp h).1
    have hsumG : ∑ x ∈ G \ powTwoFinset t, x + (powTwoFinset t).sum id = n := by
      have hs := Finset.sum_sdiff hsub (f := id)
      simp only [id_eq] at hs ⊢
      have hGsum : ∑ x ∈ G, x = n := hG.1.2
      omega
    have hpow1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ 2 (by decide)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact pow_mem_expPairSet_left 2 q (t + 1)
      · exact hG.1.1 x (Finset.mem_sdiff.mp hx').1
    · rw [Finset.sum_insert hnot, id_eq, sum_powTwoFinset] at *
      simp only [id_eq] at *
      omega
    · intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      exact Finset.mem_insert_self _ _
    · intro b hb hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact pow_succ_not_mem_powTwoFinset t (mem_powTwoFinset_iff.mpr hb)
      · exact (Finset.mem_sdiff.mp hmem').2 (mem_powTwoFinset_iff.mpr hb)
  have hφ_inj : Set.InjOn φ L := by
    intro F₁ hF₁ F₂ hF₂ hEq
    have hdisj1 : Disjoint (F₁.erase (2 ^ (t + 1))) (powTwoFinset t) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hF₁.2.2 x (mem_powTwoFinset_iff.mp hx2) (Finset.mem_of_mem_erase hx1)
    have hdisj2 : Disjoint (F₂.erase (2 ^ (t + 1))) (powTwoFinset t) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hF₂.2.2 x (mem_powTwoFinset_iff.mp hx2) (Finset.mem_of_mem_erase hx1)
    have herase : F₁.erase (2 ^ (t + 1)) = F₂.erase (2 ^ (t + 1)) := by
      have h1 := congrArg (· \ powTwoFinset t) hEq
      simpa [φ, Finset.union_sdiff_cancel_right hdisj1,
        Finset.union_sdiff_cancel_right hdisj2] using h1
    rw [← Finset.insert_erase (hF₁.2.1 _ rfl), ← Finset.insert_erase (hF₂.2.1 _ rfl), herase]
  have hψ_inj : Set.InjOn ψ R := by
    intro G₁ hG₁ G₂ hG₂ hEq
    have hnot1 : 2 ^ (t + 1) ∉ G₁ \ powTwoFinset t :=
      fun h ↦ hG₁.2.2 _ rfl (Finset.mem_sdiff.mp h).1
    have hnot2 : 2 ^ (t + 1) ∉ G₂ \ powTwoFinset t :=
      fun h ↦ hG₂.2.2 _ rfl (Finset.mem_sdiff.mp h).1
    have hsdiff : G₁ \ powTwoFinset t = G₂ \ powTwoFinset t := by
      have h1 := congrArg (fun S : Finset ℕ ↦ S.erase (2 ^ (t + 1))) hEq
      simpa [ψ, Finset.erase_insert hnot1, Finset.erase_insert hnot2] using h1
    have hsub1 : powTwoFinset t ⊆ G₁ := fun x hx ↦ hG₁.2.1 x (mem_powTwoFinset_iff.mp hx)
    have hsub2 : powTwoFinset t ⊆ G₂ := fun x hx ↦ hG₂.2.1 x (mem_powTwoFinset_iff.mp hx)
    rw [← Finset.sdiff_union_of_subset hsub1, ← Finset.sdiff_union_of_subset hsub2, hsdiff]
  have hle1 : L.ncard ≤ R.ncard :=
    Set.ncard_le_ncard_of_injOn φ hφ_mem hφ_inj (expRepRestrictSet_finite hq _ _)
  have hle2 : R.ncard ≤ L.ncard :=
    Set.ncard_le_ncard_of_injOn ψ hψ_mem hψ_inj (expRepRestrictSet_finite hq _ _)
  exact le_antisymm hle1 hle2

private lemma lemma3_2_base {q n : ℕ} (hq : 1 ≤ q) :
    expRepIncCount q (n + 1) {1} = expRepExcCount q n {1} := by
  classical
  let L := expRepRestrictSet q (n + 1) {1} ∅
  let R := expRepRestrictSet q n ∅ {1}
  let φ : Finset ℕ → Finset ℕ := fun F ↦ F.erase 1
  let ψ : Finset ℕ → Finset ℕ := fun G ↦ insert 1 G
  have hφ_mem : ∀ F ∈ L, φ F ∈ R := by
    intro F hF
    rw [mem_expRepRestrictSet_iff] at hF
    have h1 : 1 ∈ F := hF.2.1 1 rfl
    have hsum : ∑ x ∈ F.erase 1, x + 1 = n + 1 := by
      have hs := Finset.sum_erase_add F id h1
      simp only [id_eq] at hs ⊢
      have hFsum : ∑ x ∈ F, x = n + 1 := hF.1.2
      omega
    refine ⟨⟨fun x hx ↦ hF.1.1 x (Finset.mem_of_mem_erase hx),
      by dsimp [φ]; simp only [id_eq]; omega⟩,
      fun _ h ↦ False.elim h,
      fun b hb ↦ by rw [Set.mem_singleton_iff.mp hb]; exact Finset.notMem_erase 1 F⟩
  have hψ_mem : ∀ G ∈ R, ψ G ∈ L := by
    intro G hG
    rw [mem_expRepRestrictSet_iff] at hG
    have hnot : 1 ∉ G := hG.2.2 1 rfl
    refine ⟨⟨?_, ?_⟩,
      fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha]; exact Finset.mem_insert_self _ _,
      fun _ h ↦ False.elim h⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact one_mem_expPairSet 2 q
      · exact hG.1.1 x hx'
    · rw [Finset.sum_insert hnot, id_eq, hG.1.2]
      omega
  have hφ_inj : Set.InjOn φ L := by
    intro F₁ hF₁ F₂ hF₂ hEq
    rw [← Finset.insert_erase (hF₁.2.1 1 rfl), ← Finset.insert_erase (hF₂.2.1 1 rfl)]
    exact congrArg (insert 1) hEq
  have hψ_inj : Set.InjOn ψ R := by
    intro G₁ hG₁ G₂ hG₂ hEq
    have h1 := congrArg (fun S : Finset ℕ ↦ S.erase 1) hEq
    simpa [ψ, Finset.erase_insert (hG₁.2.2 1 rfl), Finset.erase_insert (hG₂.2.2 1 rfl)] using h1
  have hle1 : L.ncard ≤ R.ncard :=
    Set.ncard_le_ncard_of_injOn φ hφ_mem hφ_inj (expRepRestrictSet_finite hq _ _)
  have hle2 : R.ncard ≤ L.ncard :=
    Set.ncard_le_ncard_of_injOn ψ hψ_mem hψ_inj (expRepRestrictSet_finite hq _ _)
  exact le_antisymm hle1 hle2

/-- For any integer $q \ge 1$ and $t, n \in \mathbb{N}$, the first difference of $f_{2,q}$
satisfies
$$f_{2,q}(n + 1) - f_{2,q}(n) =
  f_{\overline{\{1, 2, \dots, 2^t\}}}(n + 1) - f_{\{1, 2, \dots, 2^t\}}(n).$$ -/
theorem lemma3_2 {q : ℕ} (hq : 1 ≤ q) (t n : ℕ) :
    (expRepCount 2 q (n + 1) : ℤ) - (expRepCount 2 q n : ℤ) =
      (expRepExcCount q (n + 1) {x | ∃ i ≤ t, x = 2 ^ i} : ℤ) -
        (expRepIncCount q n {x | ∃ i ≤ t, x = 2 ^ i} : ℤ) := by
  change (expRepCount 2 q (n + 1) : ℤ) - (expRepCount 2 q n : ℤ) =
    (expRepExcCount q (n + 1) (powTwoSet t) : ℤ) - (expRepIncCount q n (powTwoSet t) : ℤ)
  induction t with
  | zero =>
    have hpow0 : powTwoSet 0 = ({1} : Set ℕ) := by
      ext x
      simp only [powTwoSet, Set.mem_ofPred_eq, Nat.le_zero, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨0, rfl, rfl⟩
    rw [hpow0]
    have h1 := expRepRestrictCount_split hq ∅ ∅ 1 (q := q) (n := n + 1)
    have h2 := expRepRestrictCount_split hq ∅ ∅ 1 (q := q) (n := n)
    have hsing1 : insert (1 : ℕ) (∅ : Set ℕ) = {1} := by ext; simp
    rw [expRepRestrictCount_empty_empty, hsing1] at h1 h2
    have h3 := lemma3_2_base hq (n := n)
    change expRepCount 2 q (n + 1) =
      expRepIncCount q (n + 1) {1} + expRepExcCount q (n + 1) {1} at h1
    change expRepCount 2 q n = expRepIncCount q n {1} + expRepExcCount q n {1} at h2
    omega
  | succ t ih =>
    have h1 := expRepRestrictCount_split hq ∅ (powTwoSet t) (2 ^ (t + 1)) (n := n + 1)
    have h2 := expRepRestrictCount_split hq (powTwoSet t) ∅ (2 ^ (t + 1)) (n := n)
    have hsing : insert (2 ^ (t + 1)) (∅ : Set ℕ) = {2 ^ (t + 1)} := by ext; simp
    rw [hsing, ← powTwoSet_succ t] at h1 h2
    have h3 := lemma3_1 hq t n
    change expRepRestrictCount q (n + 1) {2 ^ (t + 1)} (powTwoSet t) =
      expRepRestrictCount q n (powTwoSet t) {2 ^ (t + 1)} at h3
    change expRepExcCount q (n + 1) (powTwoSet t) =
      expRepRestrictCount q (n + 1) {2 ^ (t + 1)} (powTwoSet t) +
        expRepExcCount q (n + 1) (powTwoSet (t + 1)) at h1
    change expRepIncCount q n (powTwoSet t) =
      expRepIncCount q n (powTwoSet (t + 1)) +
        expRepRestrictCount q n (powTwoSet t) {2 ^ (t + 1)} at h2
    omega

/-- For any odd integer $q > 2$ and any $n \in \mathbb{N}$ (generalizing $n \ge 1$ to all
$n \in \mathbb{N}$),
$$f_{2,q}(n + 1) = \begin{cases} f_{2,q}(n), & q \nmid n + 1, \\
f_{2,q}(n) + f_{2,q}\big(\frac{n + 1}{q}\big), & q \mid n + 1. \end{cases}$$ -/
theorem theorem2 {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) (n : ℕ) :
    expRepCount 2 q (n + 1) =
      if q ∣ n + 1 then expRepCount 2 q n + expRepCount 2 q ((n + 1) / q)
      else expRepCount 2 q n := by
  have hq1 : 1 ≤ q := by omega
  let t : ℕ := n
  have hpow_gt : n + 1 < 2 ^ (t + 1) := Nat.lt_pow_self (by decide)
  have hinc0 : expRepIncCount q n (powTwoSet t) = 0 := by
    rw [expRepIncCount_def, expRepRestrictCount_def,
      Set.ncard_eq_zero (hs := expRepRestrictSet_finite hq1 _ _)]
    ext F
    simp only [mem_expRepRestrictSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hF hA _
    have hsub : powTwoFinset t ⊆ F := fun x hx ↦ hA x (mem_powTwoFinset_iff.mp hx)
    have hle : (powTwoFinset t).sum id ≤ F.sum id := Finset.sum_le_sum_of_subset hsub
    rw [sum_powTwoFinset, hF.2] at hle
    omega
  have hdiff := lemma3_2 hq1 t n
  change (expRepCount 2 q (n + 1) : ℤ) - (expRepCount 2 q n : ℤ) =
    (expRepExcCount q (n + 1) (powTwoSet t) : ℤ) - (expRepIncCount q n (powTwoSet t) : ℤ) at hdiff
  rw [hinc0] at hdiff
  have hsucc_eq : expRepCount 2 q (n + 1) =
      expRepCount 2 q n + expRepExcCount q (n + 1) (powTwoSet t) := by omega
  have hmem_dvd : ∀ F ∈ expRepRestrictSet q (n + 1) ∅ (powTwoSet t),
      ∀ x ∈ F, ∃ α β : ℕ, 1 ≤ β ∧ x = 2 ^ α * q ^ β := by
    intro F hF x hx
    rw [mem_expRepRestrictSet_iff] at hF
    obtain ⟨α, β, rfl⟩ := hF.1.1 x hx
    rcases eq_or_ne β 0 with rfl | hβ0
    · exfalso
      have hle : 2 ^ α ≤ F.sum id := by
        simpa using Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
      rw [hF.1.2] at hle
      have hα : α ≤ t := by
        by_contra hgt
        have h1 : 2 ^ (t + 1) ≤ 2 ^ α := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact hF.2.2 (2 ^ α * q ^ 0) ⟨α, hα, by simp⟩ hx
    · exact ⟨α, β, Nat.one_le_iff_ne_zero.mpr hβ0, rfl⟩
  split_ifs with hdvd
  · rcases hdvd with ⟨k, hk⟩
    have hkn : (n + 1) / q = k := by rw [hk, Nat.mul_div_right _ (by omega)]
    rw [hkn, hsucc_eq]
    congr 1
    let L := expRepRestrictSet q (n + 1) ∅ (powTwoSet t)
    let R := expRepSet 2 q k
    let φ : Finset ℕ → Finset ℕ := fun F ↦ F.image (· / q)
    let ψ : Finset ℕ → Finset ℕ := fun G ↦ G.image (q * ·)
    have hcop2 : Nat.Coprime q 2 := by
      rw [Nat.coprime_comm]
      exact Nat.coprime_two_left.mpr hq_odd
    have hnot_dvd_pow2 : ∀ i : ℕ, ¬ q ∣ 2 ^ i := by
      intro i hd
      have hd1 : q ∣ 1 := (hcop2.pow_right i).dvd_of_dvd_mul_left (by simpa using hd)
      have hle := Nat.le_of_dvd (by decide) hd1
      omega
    have hφ_mem : ∀ F ∈ L, φ F ∈ R := by
      intro F hF
      have hdvd_F : ∀ x ∈ F, q ∣ x := by
        intro x hx
        obtain ⟨α, β, hβ, rfl⟩ := hmem_dvd F hF x hx
        exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
      have hinj : Set.InjOn (· / q) F := by
        intro x hx y hy hxy
        dsimp only at hxy
        rcases hdvd_F x hx with ⟨a, rfl⟩
        rcases hdvd_F y hy with ⟨b, rfl⟩
        rw [Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)] at hxy
        rw [hxy]
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        obtain ⟨α, β, hβ, rfl⟩ := hmem_dvd F hF x hx
        refine ⟨α, β - 1, ?_⟩
        rw [show 2 ^ α * q ^ β = q * (2 ^ α * q ^ (β - 1)) by
          rw [← mul_left_comm, ← Nat.pow_succ']; congr 2; omega]
        exact Nat.mul_div_right _ (by omega)
      · have hmul : q * (φ F).sum id = F.sum id := by
          dsimp only [φ]
          rw [Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h), Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          exact Nat.mul_div_cancel' (hdvd_F x hx)
        rw [hF.1.2, hk] at hmul
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have hψ_mem : ∀ G ∈ R, ψ G ∈ L := by
      intro G hG
      have hinj : Function.Injective (q * ·) := fun a b h ↦ Nat.eq_of_mul_eq_mul_left (by omega) h
      refine ⟨⟨?_, ?_⟩, fun _ h ↦ False.elim h, ?_⟩
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        obtain ⟨α, β, rfl⟩ := hG.1 x hx
        refine ⟨α, β + 1, by ring⟩
      · dsimp only [ψ]
        rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        simp only [id_eq]
        rw [← Finset.mul_sum]
        have hs : G.sum id = k := hG.2
        simp only [id_eq] at hs
        rw [hs, hk]
      · intro b hb hmem
        rcases Finset.mem_image.mp hmem with ⟨x, _, hqx⟩
        rcases hb with ⟨i, _, rfl⟩
        exact hnot_dvd_pow2 i ⟨x, hqx.symm⟩
    have hφ_inj : Set.InjOn φ L := by
      intro F₁ hF₁ F₂ hF₂ hEq
      have hdvd1 : ∀ x ∈ F₁, q ∣ x := fun x hx ↦ by
        obtain ⟨α, β, hβ, rfl⟩ := hmem_dvd F₁ hF₁ x hx
        exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
      have hdvd2 : ∀ x ∈ F₂, q ∣ x := fun x hx ↦ by
        obtain ⟨α, β, hβ, rfl⟩ := hmem_dvd F₂ hF₂ x hx
        exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
      have himg1 : (F₁.image (· / q)).image (q * ·) = F₁ := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          rwa [Nat.mul_div_cancel' (hdvd1 z hz)]
        · intro hx
          exact ⟨x / q, ⟨x, hx, rfl⟩, Nat.mul_div_cancel' (hdvd1 x hx)⟩
      have himg2 : (F₂.image (· / q)).image (q * ·) = F₂ := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          rwa [Nat.mul_div_cancel' (hdvd2 z hz)]
        · intro hx
          exact ⟨x / q, ⟨x, hx, rfl⟩, Nat.mul_div_cancel' (hdvd2 x hx)⟩
      rw [← himg1, ← himg2]
      exact congrArg (Finset.image (q * ·)) hEq
    have hψ_inj : Set.InjOn ψ R := by
      intro G₁ _ G₂ _ hEq
      exact Finset.image_injective (fun a b h ↦ Nat.eq_of_mul_eq_mul_left (by omega) h) hEq
    change L.ncard = R.ncard
    exact le_antisymm
      (Set.ncard_le_ncard_of_injOn φ hφ_mem hφ_inj (expRepSet_finite (by decide) hq1))
      (Set.ncard_le_ncard_of_injOn ψ hψ_mem hψ_inj (expRepRestrictSet_finite hq1 _ _))
  · have hzero : expRepExcCount q (n + 1) (powTwoSet t) = 0 := by
      rw [expRepExcCount_def, expRepRestrictCount_def,
        Set.ncard_eq_zero (hs := expRepRestrictSet_finite hq1 _ _)]
      ext F
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hF
      have hdvd_F : ∀ x ∈ F, q ∣ x := fun x hx ↦ by
        obtain ⟨α, β, hβ, rfl⟩ := hmem_dvd F hF x hx
        exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
      have hdvd_sum : q ∣ F.sum id := Finset.dvd_sum hdvd_F
      rw [hF.1.2] at hdvd_sum
      exact hdvd hdvd_sum
    omega

end Papers.arxiv_2503_11676
