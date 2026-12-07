module

/- Source paper attribution (adapted work):
   Adapted from: Mykola Khrypchenko, "Totally compatible structures on the
   radical of an incidence algebra", arXiv:2512.24881 (v4),
   https://arxiv.org/abs/2512.24881 (JoNAS 1(1), 2026, jonas:17219,
   DOI: 10.46298/jonas.17219). Copyright (c) 2026 Mykola Khrypchenko, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source paper; no endorsement by the original
   author or licensor is implied.
-/

public import Papers.arxiv_2512_24881.PosetChains

/-!
# Benchmark Finite Y-Posets (`YPoset6`, `YPoset5`, `YPoset4`)

Explicit $6$-, $5$-, and $4$-element branching posets demonstrating that the strict-pair chain
equivalence $\sim$ can collapse to a single class while the strict-triple chained equivalence
$\approx$ separates into two distinct classes (formalized under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound` inside `namespace Papers.arxiv_2512_24881`):

1. **`YPoset6`** ($1 < 2 < 3 < 5$ and $1 < 2 < 4 < 6$): poset length $3$, single $\sim$-class on
   strict pairs, and two $\approx$-classes on strict triples separated by branch membership.
2. **`YPoset5`** ($1 < 2 < 3 < 5$ and $1 < 2 < 4$): poset length $3$, single $\sim$-class on
   strict pairs, and two $\approx$-classes on strict triples.
3. **`YPoset4`** ($1 < 2 < 3$ and $1 < 2 < 4$): poset length $2$, single $\sim$-class on strict
   pairs, and two singleton $\approx$-classes on strict triples.

## Source correspondence

Adapted from Mykola Khrypchenko, *Totally compatible structures on the radical of an incidence
algebra*, `arXiv:2512.24881` (`Matching-R_I_X_K__-05.tex`): Section 5 (branching counterexample
posets on $6$, $5$, and $4$ elements).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_24881

open Finset

section YPosetHelpers

private lemma posetLength_eq_of_rank {α : Type*} [PartialOrder α] [Fintype α] {n : ℕ}
    (r : α → Fin (n + 1)) (hr : StrictMono r) (C : Finset α)
    (hC : IsChain (· ≤ ·) (C : Set α)) (hlen : chainLength C = n) : posetLength α = n := by
  refine le_antisymm (posetLength_le_iff.mpr fun D hDne hD ↦ ?_)
    (hlen ▸ chainLength_le_posetLength hC)
  obtain ⟨p, hplen, -⟩ := exists_ltSeries_of_isChain hDne hD
  have hlt := (p.map r hr).length_lt_card
  simp only [LTSeries.map_length, Fintype.card_fin] at hlt; omega

private lemma chainSetoid_all_equiv_of_hub {α : Type*} [PartialOrder α] (p₀ : StrictPair α)
    {C₁ C₂ : Finset α} (hC₁ : IsChain (· ≤ ·) (C₁ : Set α)) (hC₂ : IsChain (· ≤ ·) (C₂ : Set α))
    (hp₁ : p₀.1.1 ∈ C₁ ∧ p₀.1.2 ∈ C₁) (hp₂ : p₀.1.1 ∈ C₂ ∧ p₀.1.2 ∈ C₂)
    (hall : ∀ p : StrictPair α, (p.1.1 ∈ C₁ ∧ p.1.2 ∈ C₁) ∨ (p.1.1 ∈ C₂ ∧ p.1.2 ∈ C₂))
    (p q : StrictPair α) : (StrictPair.chainSetoid α).r p q := by
  have hub : ∀ r : StrictPair α, (StrictPair.chainSetoid α).r r p₀ := fun r ↦
    (hall r).elim
      (fun ⟨h1, h2⟩ ↦ StrictPair.chainSetoid_of_sameChain
        (by rw [StrictPair.sameChain_def]; exact ⟨C₁, hC₁, h1, h2, hp₁.1, hp₁.2⟩))
      (fun ⟨h1, h2⟩ ↦ StrictPair.chainSetoid_of_sameChain
        (by rw [StrictPair.sameChain_def]; exact ⟨C₂, hC₂, h1, h2, hp₂.1, hp₂.2⟩))
  exact (StrictPair.chainSetoid α).trans (hub p) ((StrictPair.chainSetoid α).symm (hub q))

private lemma chainedSetoid_iff_of_branch {α : Type*} [PartialOrder α] (b : α → Bool)
    (hincomp : ∀ s₁ s₂ : StrictTriple α, b s₁.1.2.2 ≠ b s₂.1.2.2 →
      ¬ (s₁.1.2.2 ≤ s₂.1.2.2 ∨ s₂.1.2.2 ≤ s₁.1.2.2))
    {C₁ C₂ : Finset α} (hC₁ : IsChain (· ≤ ·) (C₁ : Set α)) (hC₂ : IsChain (· ≤ ·) (C₂ : Set α))
    (hleft : ∀ t : StrictTriple α, b t.1.2.2 = true → t.1.1 ∈ C₁ ∧ t.1.2.1 ∈ C₁ ∧ t.1.2.2 ∈ C₁)
    (hright : ∀ t : StrictTriple α, b t.1.2.2 = false → t.1.1 ∈ C₂ ∧ t.1.2.1 ∈ C₂ ∧ t.1.2.2 ∈ C₂)
    (t₁ t₂ : StrictTriple α) :
    (StrictTriple.chainedSetoid α).r t₁ t₂ ↔ b t₁.1.2.2 = b t₂.1.2.2 := by
  refine ⟨fun h ↦ ?_, fun hbeq ↦ ?_⟩
  · rw [StrictTriple.chainedSetoid_def] at h
    induction h with
    | rel s₁ s₂ hs =>
      rw [StrictTriple.areChained_def] at hs
      obtain ⟨C, hC, -, -, hs1, -, -, hs2⟩ := hs
      by_contra hne
      exact hincomp s₁ s₂ hne (hC hs1 hs2 fun heq ↦ hne (congr_arg b heq))
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · cases hb : b t₁.1.2.2
    · obtain ⟨h1, h2, h3⟩ := hright t₁ hb; obtain ⟨h4, h5, h6⟩ := hright t₂ (hbeq.symm.trans hb)
      exact StrictTriple.chainedSetoid_of_areChained
        (by rw [StrictTriple.areChained_def]; exact ⟨C₂, hC₂, h1, h2, h3, h4, h5, h6⟩)
    · obtain ⟨h1, h2, h3⟩ := hleft t₁ hb; obtain ⟨h4, h5, h6⟩ := hleft t₂ (hbeq.symm.trans hb)
      exact StrictTriple.chainedSetoid_of_areChained
        (by rw [StrictTriple.areChained_def]; exact ⟨C₁, hC₁, h1, h2, h3, h4, h5, h6⟩)

private lemma isChain_finset_three_of_lt {α : Type*} [PartialOrder α] [DecidableEq α]
    {x y z : α} (hxy : x < y) (hyz : y < z) :
    IsChain (· ≤ ·) (({x, y, z} : Finset α) : Set α) := by
  have hxz : x ≤ z := (hxy.trans hyz).le
  simp only [coe_insert, coe_singleton]
  rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) _ <;> simp [hxy.le, hyz.le, hxz]

private lemma isChain_finset_four_of_lt {α : Type*} [PartialOrder α] [DecidableEq α]
    {w x y z : α} (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    IsChain (· ≤ ·) (({w, x, y, z} : Finset α) : Set α) := by
  have hwy : w ≤ y := (hwx.trans hxy).le
  have hwz : w ≤ z := ((hwx.trans hxy).trans hyz).le
  have hxz : x ≤ z := (hxy.trans hyz).le
  simp only [coe_insert, coe_singleton]
  rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) _ <;>
    simp [hwx.le, hxy.le, hyz.le, hwy, hwz, hxz]

end YPosetHelpers

/-- Six-element Y-poset $\{1, 2, 3, 4, 5, 6\}$ ($1 < 2 < 3 < 5$ and $1 < 2 < 4 < 6$). -/
inductive YPoset6 : Type | p1 | p2 | p3 | p4 | p5 | p6 deriving DecidableEq

namespace YPoset6
/-- Order-embedding coordinates of `YPoset6` in $\mathbb{N} \times \mathbb{N}$. -/
@[expose] def toCoord : YPoset6 → ℕ × ℕ
  | .p1 => (0, 0) | .p2 => (1, 1) | .p3 => (2, 1)
  | .p4 => (1, 2) | .p5 => (3, 1) | .p6 => (1, 3)
/-- Injective coordinate map for `YPoset6`. -/
theorem toCoord_injective : Function.Injective toCoord :=
  fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl
/-- Partial order on `YPoset6` ($1 < 2 < 3 < 5$ and $1 < 2 < 4 < 6$). -/
instance instPartialOrder : PartialOrder YPoset6 :=
  PartialOrder.lift toCoord toCoord_injective
/-- Computable decidability of `≤` on `YPoset6`. -/
instance instDecidableLE : DecidableLE YPoset6 :=
  fun a b ↦ inferInstanceAs (Decidable (toCoord a ≤ toCoord b))
/-- Computable decidability of `<` on `YPoset6`. -/
instance instDecidableLT : DecidableLT YPoset6 :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm
/-- Enumeration of all six elements of `YPoset6`. -/
instance instFintype : Fintype YPoset6 :=
  ⟨{.p1, .p2, .p3, .p4, .p5, .p6}, fun x ↦ by cases x <;> simp⟩
/-- Locally finite order structure on `YPoset6`. -/
instance instLocallyFiniteOrder : LocallyFiniteOrder YPoset6 :=
  LocallyFiniteOrder.ofIcc YPoset6 (fun a b ↦ univ.filter fun x ↦ a ≤ x ∧ x ≤ b) fun _ _ _ ↦ by simp
/-- Branch indicator on `YPoset6` (`true` on `{p1, p2, p3, p5}`, `false` on `{p4, p6}`). -/
@[expose] def isLeftBranch : YPoset6 → Bool | .p4 | .p6 => false | _ => true
/-- Minimal-element characterization for `YPoset6`. -/
@[simp] theorem isMin_iff (x : YPoset6) : IsMin x ↔ x = .p1 := by
  rw [isMin_iff_forall_not_lt]; revert x; decide
/-- Maximal-element characterization for `YPoset6`. -/
@[simp] theorem isMax_iff (x : YPoset6) : IsMax x ↔ x = .p5 ∨ x = .p6 := by
  rw [isMax_iff_forall_not_lt]; revert x; decide
/-- `YPoset6` has poset length $3$. -/
@[simp] theorem posetLength_eq : posetLength YPoset6 = 3 :=
  posetLength_eq_of_rank (fun | .p1 => 0 | .p2 => 1 | .p3 => 2 | .p4 => 2 | .p5 => 3 | .p6 => 3)
    (by decide) {.p1, .p2, .p3, .p5}
    (isChain_finset_four_of_lt (by decide : p1 < p2) (by decide : p2 < p3) (by decide : p3 < p5))
    (by decide)
/-- Every two strict pairs in `YPoset6` are $\sim$-equivalent. -/
theorem chainSetoid_equiv (p q : StrictPair YPoset6) : (StrictPair.chainSetoid YPoset6).r p q :=
  chainSetoid_all_equiv_of_hub ⟨(.p1, .p2), by decide⟩
    (isChain_finset_four_of_lt (by decide : p1 < p2) (by decide : p2 < p3) (by decide : p3 < p5))
    (isChain_finset_four_of_lt (by decide : p1 < p2) (by decide : p2 < p4) (by decide : p4 < p6))
    (by decide) (by decide) (fun ⟨⟨a, b⟩, hab⟩ ↦ by revert a b hab; decide) p q
/-- Exhaustive enumeration of the eight strict triples in `YPoset6`. -/
theorem strictTriple_cases (t : StrictTriple YPoset6) :
    t.1 = (.p1, .p2, .p3) ∨ t.1 = (.p1, .p2, .p4) ∨ t.1 = (.p1, .p2, .p5) ∨
      t.1 = (.p1, .p2, .p6) ∨ t.1 = (.p1, .p3, .p5) ∨ t.1 = (.p1, .p4, .p6) ∨
      t.1 = (.p2, .p3, .p5) ∨ t.1 = (.p2, .p4, .p6) := by
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩; revert a b c hab hbc; decide
/-- Exact $\approx$-equivalence classification on `StrictTriple YPoset6` into two classes. -/
theorem chainedSetoid_iff (t₁ t₂ : StrictTriple YPoset6) :
    (StrictTriple.chainedSetoid YPoset6).r t₁ t₂ ↔
      isLeftBranch t₁.1.2.2 = isLeftBranch t₂.1.2.2 := by
  refine chainedSetoid_iff_of_branch isLeftBranch (fun s₁ s₂ ↦ ?_)
    (isChain_finset_four_of_lt (by decide : p1 < p2) (by decide : p2 < p3) (by decide : p3 < p5))
    (isChain_finset_four_of_lt (by decide : p1 < p2) (by decide : p2 < p4) (by decide : p4 < p6))
    (fun ⟨⟨a, b, c⟩, hab, hbc⟩ ht ↦ by revert a b c hab hbc ht; decide)
    (fun ⟨⟨a, b, c⟩, hab, hbc⟩ ht ↦ by revert a b c hab hbc ht; decide) t₁ t₂
  rcases strictTriple_cases s₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | h₁ <;>
    rcases strictTriple_cases s₂ with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ <;>
    rw [h₁, h₂] <;> decide
/-- In `YPoset6`, $(1, 2, 3) \not\approx (1, 2, 4)$, whereas $(1, 3) \sim (1, 4)$. -/
theorem not_chainedSetoid_p123_p124 :
    ¬ (StrictTriple.chainedSetoid YPoset6).r
      ⟨(.p1, .p2, .p3), by decide⟩ ⟨(.p1, .p2, .p4), by decide⟩ := by
  rw [chainedSetoid_iff]; decide
end YPoset6

/-- Five-element Y-poset $\{1, 2, 3, 4, 5\}$ ($1 < 2 < 3 < 5$ and $1 < 2 < 4$). -/
inductive YPoset5 : Type | p1 | p2 | p3 | p4 | p5 deriving DecidableEq

namespace YPoset5
/-- Order-embedding coordinates of `YPoset5` in $\mathbb{N} \times \mathbb{N}$. -/
@[expose] def toCoord : YPoset5 → ℕ × ℕ
  | .p1 => (0, 0) | .p2 => (1, 1) | .p3 => (2, 1) | .p4 => (1, 2) | .p5 => (3, 1)
/-- Injective coordinate map for `YPoset5`. -/
theorem toCoord_injective : Function.Injective toCoord :=
  fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl
/-- Partial order on `YPoset5` ($1 < 2 < 3 < 5$ and $1 < 2 < 4$). -/
instance instPartialOrder : PartialOrder YPoset5 :=
  PartialOrder.lift toCoord toCoord_injective
/-- Computable decidability of `≤` on `YPoset5`. -/
instance instDecidableLE : DecidableLE YPoset5 :=
  fun a b ↦ inferInstanceAs (Decidable (toCoord a ≤ toCoord b))
/-- Computable decidability of `<` on `YPoset5`. -/
instance instDecidableLT : DecidableLT YPoset5 :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm
/-- Enumeration of all five elements of `YPoset5`. -/
instance instFintype : Fintype YPoset5 :=
  ⟨{.p1, .p2, .p3, .p4, .p5}, fun x ↦ by cases x <;> simp⟩
/-- Locally finite order structure on `YPoset5`. -/
instance instLocallyFiniteOrder : LocallyFiniteOrder YPoset5 :=
  LocallyFiniteOrder.ofIcc YPoset5 (fun a b ↦ univ.filter fun x ↦ a ≤ x ∧ x ≤ b) fun _ _ _ ↦ by simp
/-- Branch indicator on `YPoset5` (`false` on `p4`, `true` elsewhere). -/
@[expose] def isLeftBranch : YPoset5 → Bool | .p4 => false | _ => true
/-- Minimal-element characterization for `YPoset5`. -/
@[simp] theorem isMin_iff (x : YPoset5) : IsMin x ↔ x = .p1 := by
  rw [isMin_iff_forall_not_lt]; revert x; decide
/-- Maximal-element characterization for `YPoset5`. -/
@[simp] theorem isMax_iff (x : YPoset5) : IsMax x ↔ x = .p4 ∨ x = .p5 := by
  rw [isMax_iff_forall_not_lt]; revert x; decide
/-- `YPoset5` has poset length $3$. -/
@[simp] theorem posetLength_eq : posetLength YPoset5 = 3 :=
  posetLength_eq_of_rank (fun | .p1 => 0 | .p2 => 1 | .p3 => 2 | .p4 => 2 | .p5 => 3)
    (by decide) {.p1, .p2, .p3, .p5}
    (isChain_finset_four_of_lt (by decide : p1 < p2) (by decide : p2 < p3) (by decide : p3 < p5))
    (by decide)
/-- Every two strict pairs in `YPoset5` are $\sim$-equivalent. -/
theorem chainSetoid_equiv (p q : StrictPair YPoset5) : (StrictPair.chainSetoid YPoset5).r p q :=
  chainSetoid_all_equiv_of_hub ⟨(.p1, .p2), by decide⟩
    (isChain_finset_four_of_lt (by decide : p1 < p2) (by decide : p2 < p3) (by decide : p3 < p5))
    (isChain_finset_three_of_lt (by decide : p1 < p2) (by decide : p2 < p4))
    (by decide) (by decide) (fun ⟨⟨a, b⟩, hab⟩ ↦ by revert a b hab; decide) p q
/-- Exhaustive enumeration of the five strict triples in `YPoset5`. -/
theorem strictTriple_cases (t : StrictTriple YPoset5) :
    t.1 = (.p1, .p2, .p3) ∨ t.1 = (.p1, .p2, .p4) ∨ t.1 = (.p1, .p2, .p5) ∨
      t.1 = (.p1, .p3, .p5) ∨ t.1 = (.p2, .p3, .p5) := by
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩; revert a b c hab hbc; decide
/-- Exact $\approx$-equivalence classification on `StrictTriple YPoset5` into two classes. -/
theorem chainedSetoid_iff (t₁ t₂ : StrictTriple YPoset5) :
    (StrictTriple.chainedSetoid YPoset5).r t₁ t₂ ↔
      isLeftBranch t₁.1.2.2 = isLeftBranch t₂.1.2.2 := by
  refine chainedSetoid_iff_of_branch isLeftBranch (fun s₁ s₂ ↦ ?_)
    (isChain_finset_four_of_lt (by decide : p1 < p2) (by decide : p2 < p3) (by decide : p3 < p5))
    (isChain_finset_three_of_lt (by decide : p1 < p2) (by decide : p2 < p4))
    (fun ⟨⟨a, b, c⟩, hab, hbc⟩ ht ↦ by revert a b c hab hbc ht; decide)
    (fun ⟨⟨a, b, c⟩, hab, hbc⟩ ht ↦ by revert a b c hab hbc ht; decide) t₁ t₂
  rcases strictTriple_cases s₁ with h₁ | h₁ | h₁ | h₁ | h₁ <;>
    rcases strictTriple_cases s₂ with h₂ | h₂ | h₂ | h₂ | h₂ <;> rw [h₁, h₂] <;> decide
/-- In `YPoset5`, $(1, 2, 3) \not\approx (1, 2, 4)$. -/
theorem not_chainedSetoid_p123_p124 :
    ¬ (StrictTriple.chainedSetoid YPoset5).r
      ⟨(.p1, .p2, .p3), by decide⟩ ⟨(.p1, .p2, .p4), by decide⟩ := by
  rw [chainedSetoid_iff]; decide
end YPoset5

/-- Four-element Y-poset $\{1, 2, 3, 4\}$ ($1 < 2 < 3$ and $1 < 2 < 4$). -/
inductive YPoset4 : Type | p1 | p2 | p3 | p4 deriving DecidableEq

namespace YPoset4
/-- Order-embedding coordinates of `YPoset4` in $\mathbb{N} \times \mathbb{N}$. -/
@[expose] def toCoord : YPoset4 → ℕ × ℕ
  | .p1 => (0, 0) | .p2 => (1, 1) | .p3 => (2, 1) | .p4 => (1, 2)
/-- Injective coordinate map for `YPoset4`. -/
theorem toCoord_injective : Function.Injective toCoord :=
  fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl
/-- Partial order on `YPoset4` ($1 < 2 < 3$ and $1 < 2 < 4$). -/
instance instPartialOrder : PartialOrder YPoset4 :=
  PartialOrder.lift toCoord toCoord_injective
/-- Computable decidability of `≤` on `YPoset4`. -/
instance instDecidableLE : DecidableLE YPoset4 :=
  fun a b ↦ inferInstanceAs (Decidable (toCoord a ≤ toCoord b))
/-- Computable decidability of `<` on `YPoset4`. -/
instance instDecidableLT : DecidableLT YPoset4 :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm
/-- Enumeration of all four elements of `YPoset4`. -/
instance instFintype : Fintype YPoset4 :=
  ⟨{.p1, .p2, .p3, .p4}, fun x ↦ by cases x <;> simp⟩
/-- Locally finite order structure on `YPoset4`. -/
instance instLocallyFiniteOrder : LocallyFiniteOrder YPoset4 :=
  LocallyFiniteOrder.ofIcc YPoset4 (fun a b ↦ univ.filter fun x ↦ a ≤ x ∧ x ≤ b) fun _ _ _ ↦ by simp
/-- Branch indicator on `YPoset4` (`false` on `p4`, `true` elsewhere). -/
@[expose] def isLeftBranch : YPoset4 → Bool | .p4 => false | _ => true
/-- Minimal-element characterization for `YPoset4`. -/
@[simp] theorem isMin_iff (x : YPoset4) : IsMin x ↔ x = .p1 := by
  rw [isMin_iff_forall_not_lt]; revert x; decide
/-- Maximal-element characterization for `YPoset4`. -/
@[simp] theorem isMax_iff (x : YPoset4) : IsMax x ↔ x = .p3 ∨ x = .p4 := by
  rw [isMax_iff_forall_not_lt]; revert x; decide
/-- `YPoset4` has poset length $2$. -/
@[simp] theorem posetLength_eq : posetLength YPoset4 = 2 :=
  posetLength_eq_of_rank (fun | .p1 => 0 | .p2 => 1 | .p3 => 2 | .p4 => 2)
    (by decide) {.p1, .p2, .p3}
    (isChain_finset_three_of_lt (by decide : p1 < p2) (by decide : p2 < p3)) (by decide)
/-- Every two strict pairs in `YPoset4` are $\sim$-equivalent. -/
theorem chainSetoid_equiv (p q : StrictPair YPoset4) : (StrictPair.chainSetoid YPoset4).r p q :=
  chainSetoid_all_equiv_of_hub ⟨(.p1, .p2), by decide⟩
    (isChain_finset_three_of_lt (by decide : p1 < p2) (by decide : p2 < p3))
    (isChain_finset_three_of_lt (by decide : p1 < p2) (by decide : p2 < p4))
    (by decide) (by decide) (fun ⟨⟨a, b⟩, hab⟩ ↦ by revert a b hab; decide) p q
/-- Exhaustive enumeration of the two strict triples in `YPoset4`. -/
theorem strictTriple_cases (t : StrictTriple YPoset4) :
    t.1 = (.p1, .p2, .p3) ∨ t.1 = (.p1, .p2, .p4) := by
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩; revert a b c hab hbc; decide
/-- Exact $\approx$-equivalence classification on `StrictTriple YPoset4` into singletons. -/
theorem chainedSetoid_iff (t₁ t₂ : StrictTriple YPoset4) :
    (StrictTriple.chainedSetoid YPoset4).r t₁ t₂ ↔ t₁ = t₂ := by
  have hbranch := chainedSetoid_iff_of_branch isLeftBranch
    (fun s₁ s₂ ↦ by
      rcases strictTriple_cases s₁ with h₁ | h₁ <;>
        rcases strictTriple_cases s₂ with h₂ | h₂ <;> rw [h₁, h₂] <;> decide)
    (isChain_finset_three_of_lt (by decide : p1 < p2) (by decide : p2 < p3))
    (isChain_finset_three_of_lt (by decide : p1 < p2) (by decide : p2 < p4))
    (fun ⟨⟨a, b, c⟩, hab, hbc⟩ ht ↦ by revert a b c hab hbc ht; decide)
    (fun ⟨⟨a, b, c⟩, hab, hbc⟩ ht ↦ by revert a b c hab hbc ht; decide) t₁ t₂
  rw [hbranch]
  refine ⟨fun hb ↦ Subtype.ext ?_, fun h ↦ by rw [h]⟩
  rcases strictTriple_cases t₁ with h1 | h1 <;> rcases strictTriple_cases t₂ with h2 | h2 <;>
    rw [h1, h2] at hb ⊢ <;> simp [isLeftBranch] at hb
/-- In `YPoset4`, $(1, 2, 3) \not\approx (1, 2, 4)$, whereas all strict pairs are
$\sim$-equivalent. -/
theorem not_chainedSetoid_p123_p124 :
    ¬ (StrictTriple.chainedSetoid YPoset4).r
      ⟨(.p1, .p2, .p3), by decide⟩ ⟨(.p1, .p2, .p4), by decide⟩ := by
  rw [chainedSetoid_iff]; decide
end YPoset4

end Papers.arxiv_2512_24881
