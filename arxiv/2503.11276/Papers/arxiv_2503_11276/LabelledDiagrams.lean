module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Permutation
   Equivariant Neural Networks for Symmetric Tensors", arXiv:2503.11276 (v2),
   https://arxiv.org/abs/2503.11276v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.Sort
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2503_11276.Bipartitions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sym.Card

/-!
# Labelled Output Diagrams, Spider Ordering, and Grouped Outputs (Section 7 & Appendix D)

This module formalizes spider ordering, output/input-only decomposition, labelled output
diagrams, the Subprocedure I Step 6 sorting analysis, and canonical grouped output shapes from
Section 7 and Appendix D of `arXiv:2503.11276` (`v1`) under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2503_11276.orbitReps`: canonical `Quotient.out` representatives of group orbits.
- `Papers.arxiv_2503_11276.scoreGe`: total preorder sorting elements by decreasing `score`.
- `Papers.arxiv_2503_11276.spiderGe`, `Papers.arxiv_2503_11276.sortedSpiders`,
  `Papers.arxiv_2503_11276.outputSpiders`, `Papers.arxiv_2503_11276.inputOnlySpiders`:
  Subprocedure I Step 1 spider ordering (decreasing output wires, ties broken by decreasing input
  wires) and partition into output-having and input-only spiders.
- `Papers.arxiv_2503_11276.LabelledOutputDiagram`, `Papers.arxiv_2503_11276.mergeByLabel`,
  `Papers.arxiv_2503_11276.rawPropagatedOutput`,
  `Papers.arxiv_2503_11276.groupedPropagatedOutput`: literal Step 6 lexicographical label
  sorting versus Definition 7.2 / repaired Step 6 decreasing-output-wire sorting.
- `Papers.arxiv_2503_11276.GroupedOutput`, `Papers.arxiv_2503_11276.outputShape`:
  canonical decreasing output-multiplicity partitions of `l` and grouped output shape of `I`.

## Main results

- `Papers.arxiv_2503_11276.rawPropagatedOutput_swap_ne`,
  `Papers.arxiv_2503_11276.rawStep6_splits_single_orbit`: literal Step 6 splits a single
  grouped output orbit into incompatible tuples `(5, 3)` and `(3, 5)`.
- `Papers.arxiv_2503_11276.groupedOutput_eq_of_injective_comp`,
  `Papers.arxiv_2503_11276.exists_outPattern_of_outputShape`: uniqueness and canonical
  factorization of output index tuples through `outputShape I`.
-/

@[expose] public section

namespace Papers.arxiv_2503_11276

open scoped Papers.arxiv_2503_11276

/-! ### Helper Lemmas and Orbit Representatives -/

private theorem finset_univ_val_map_eq_ofFn_ml {t : ℕ} {α : Type*} (f : Fin t → α) :
    (Finset.univ : Finset (Fin t)).val.map f = ↑(List.ofFn f) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, List.ofFn_succ, ← Multiset.cons_coe]
    congr 1
    rw [Finset.map_val, Multiset.map_map]
    exact ih (f ∘ Fin.succ)

private theorem sum_fin_list {α : Type*} (L : List α) (f : α → ℕ) :
    (∑ i : Fin L.length, f L[i.1]) = (L.map f).sum := by
  have h : List.ofFn (fun i : Fin L.length => f L[i.1]) = L.map f :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [← List.sum_ofFn, h]

private theorem list_perm_antitone_eq {r : ℕ} {f g : Fin r → ℕ}
    (hf : Antitone f) (hg : Antitone g)
    (hperm : (List.ofFn f : Multiset ℕ) = (List.ofFn g : Multiset ℕ)) : f = g := by
  have hp : List.Perm (List.ofFn f) (List.ofFn g) := Multiset.coe_eq_coe.mp hperm
  have hpair : ∀ {h : Fin r → ℕ}, Antitone h → (List.ofFn h).Pairwise (· ≥ ·) := fun {h} hh =>
    List.pairwise_iff_getElem.mpr fun _ _ _ _ hij => by simpa using hh hij.le
  have heq : List.ofFn f = List.ofFn g := hp.eq_of_pairwise' (hpair hf) (hpair hg)
  funext i
  simpa using congrArg (fun xs : List ℕ => xs[i.1]?) heq

/-- Canonical orbit representatives chosen via `Quotient.out` for a group action on a finite
type. -/
noncomputable def orbitReps {G X : Type*} [Group G] [Fintype X] [MulAction G X] : Finset X := by
  classical
  exact (Finset.univ : Finset (MulAction.orbitRel.Quotient G X)).image Quotient.out

/-- Membership in `orbitReps` holds if and only if `x` is its own `Quotient.out`. -/
theorem mem_orbitReps_iff_out {G X : Type*} [Group G] [Fintype X] [MulAction G X] (x : X) :
    x ∈ orbitReps (G := G) (X := X) ↔
      Quotient.out (Quotient.mk (MulAction.orbitRel G X) x) = x := by
  classical
  simp only [orbitReps, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨q, hq⟩ => by rw [← hq, Quotient.out_eq q], fun h => ⟨_, h⟩⟩

/-- Two elements of `orbitReps` in the same `G`-orbit are equal. -/
theorem orbitReps_unique_of_orbit {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    {x₁ x₂ : X} (hx₁ : x₁ ∈ orbitReps (G := G) (X := X))
    (hx₂ : x₂ ∈ orbitReps (G := G) (X := X)) (horb : ∃ g : G, g • x₁ = x₂) : x₁ = x₂ := by
  have hmk : Quotient.mk (MulAction.orbitRel G X) x₁ =
      Quotient.mk (MulAction.orbitRel G X) x₂ := by
    refine Quotient.sound ?_
    rcases horb with ⟨g, rfl⟩
    exact MulAction.orbitRel_apply.mpr ⟨g⁻¹, by simp⟩
  rw [← (mem_orbitReps_iff_out x₁).mp hx₁, ← (mem_orbitReps_iff_out x₂).mp hx₂, hmk]

/-- Every element `x : X` is in the `G`-orbit of a unique representative in `orbitReps`. -/
theorem exists_orbitRep_of_free {G X : Type*} [Group G] [Fintype X] [MulAction G X] (x : X) :
    ∃ x₀ ∈ orbitReps (G := G) (X := X), ∃ g : G, g • x₀ = x := by
  let q := Quotient.mk (MulAction.orbitRel G X) x
  exact ⟨q.out, (mem_orbitReps_iff_out q.out).mpr (by rw [Quotient.out_eq q]),
    MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq q).symm)⟩

/-- Total antisymmetric preorder sorting elements by decreasing `score`, breaking ties by `≤`. -/
def scoreGe {α : Type*} [LinearOrder α] (score : α → ℕ) (a b : α) : Prop :=
  score b < score a ∨ (score a = score b ∧ a ≤ b)

theorem scoreGe_def {α : Type*} [LinearOrder α] (score : α → ℕ) (a b : α) :
    scoreGe score a b ↔ score b < score a ∨ (score a = score b ∧ a ≤ b) := Iff.rfl

/-- Decidability of `scoreGe score`. -/
scoped instance instDecidableRelScoreGe {α : Type*} [LinearOrder α] (score : α → ℕ) :
    DecidableRel (scoreGe score) :=
  fun a b => inferInstanceAs (Decidable (score b < score a ∨ (score a = score b ∧ a ≤ b)))

/-- Transitivity of `scoreGe score`. -/
scoped instance instIsTransScoreGe {α : Type*} [LinearOrder α] (score : α → ℕ) :
    IsTrans α (scoreGe score) where
  trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h3 h1)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩

/-- Antisymmetry of `scoreGe score`. -/
scoped instance instAntisymmScoreGe {α : Type*} [LinearOrder α] (score : α → ℕ) :
    Std.Antisymm (scoreGe score) where
  antisymm _ _ hab hba := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    · omega
    · omega
    · omega
    · exact le_antisymm h2 h4

/-- Totality of `scoreGe score`. -/
scoped instance instTotalScoreGe {α : Type*} [LinearOrder α] (score : α → ℕ) :
    Std.Total (scoreGe score) where
  total a b := by
    rcases lt_trichotomy (score a) (score b) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inl (Or.inl h)

/-- Sorting a `Finset` by `scoreGe score` arranges its scores in antitone order. -/
theorem antitone_score_sort {α : Type*} [LinearOrder α] (S : Finset α) (score : α → ℕ) :
    Antitone (fun q : Fin (S.sort (scoreGe score)).length =>
      score (S.sort (scoreGe score))[q.1]) := fun q₁ q₂ hq => by
  rcases eq_or_lt_of_le hq with rfl | hlt
  · exact le_rfl
  · rcases List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (scoreGe score))
        q₁.1 q₂.1 q₁.2 q₂.2 hlt with h | ⟨h, _⟩
    · exact h.le
    · exact h.ge

/-- Summing `f` along `S.sort (scoreGe score)` equals `∑ a ∈ S, f a`. -/
theorem sum_sort_scoreGe {α : Type*} [LinearOrder α] (S : Finset α) (score : α → ℕ)
    (f : α → ℕ) :
    (∑ q : Fin (S.sort (scoreGe score)).length, f (S.sort (scoreGe score))[q.1]) =
      ∑ a ∈ S, f a := by
  rw [sum_fin_list, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq S (scoreGe score)]
  rfl

/-- Sorting the image of `Fin.castLE hle` when `score ∘ Fin.castLE hle` is antitone yields
`List.ofFn (Fin.castLE hle)`. -/
theorem sort_scoreGe_eq_ofFn_castLE {r m : ℕ} (hle : r ≤ m) (S : Finset (Fin m))
    (score : Fin m → ℕ) (hS : S = (List.ofFn (fun q : Fin r => Fin.castLE hle q)).toFinset)
    (hanti : Antitone fun q : Fin r => score (Fin.castLE hle q)) :
    S.sort (scoreGe score) = List.ofFn (fun q : Fin r => Fin.castLE hle q) := by
  rw [hS]
  refine (List.toFinset_sort (scoreGe score)
    (List.nodup_ofFn.mpr (Fin.castLE_injective hle))).mpr ?_
  rw [List.pairwise_iff_getElem]
  intro q₁ q₂ h1 h2 hlt
  simp only [List.length_ofFn] at h1 h2
  simp only [List.getElem_ofFn]
  rcases lt_or_eq_of_le (hanti (Fin.mk_le_mk.mpr hlt.le)) with hlt_s | heq_s
  · exact Or.inl hlt_s
  · exact Or.inr ⟨heq_s.symm, Fin.mk_le_mk.mpr hlt.le⟩

/-- Uniqueness of sorted score profiles: sorting `Finset.univ.image f` under `scoreGe score`
recovers the antitone count vector `hcnt`. -/
theorem sort_scoreGe_counts_eq {n m : ℕ} (S : Finset (Fin n)) (score : Fin n → ℕ)
    (f : Fin m ↪ Fin n) (hS : S = Finset.univ.image f) (hcnt : Fin m → ℕ) (hanti : Antitone hcnt)
    (hmatch : ∀ p, score (f p) = hcnt p) :
    ∃ hlen : (S.sort (scoreGe score)).length = m,
      ∀ p : Fin (S.sort (scoreGe score)).length,
        score (S.sort (scoreGe score))[p.1] = hcnt (Fin.cast hlen p) := by
  have hlen : (S.sort (scoreGe score)).length = m := by
    rw [Finset.length_sort, hS, Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  refine ⟨hlen, fun p => ?_⟩
  have hmult :
      (List.ofFn (fun q : Fin (S.sort (scoreGe score)).length =>
        score (S.sort (scoreGe score))[q.1]) : Multiset ℕ) =
      (List.ofFn (fun q : Fin (S.sort (scoreGe score)).length =>
        hcnt (Fin.cast hlen q)) : Multiset ℕ) := by
    have h1 : List.ofFn (fun q : Fin (S.sort (scoreGe score)).length =>
        score (S.sort (scoreGe score))[q.1]) = (S.sort (scoreGe score)).map score :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    have h2 : (((S.sort (scoreGe score)).map score : List ℕ) : Multiset ℕ) = S.val.map score := by
      rw [← Multiset.map_coe, Finset.sort_eq S (scoreGe score)]
    have h3 : (List.ofFn (fun q : Fin (S.sort (scoreGe score)).length =>
        hcnt (Fin.cast hlen q)) : Multiset ℕ) = (Finset.univ.image f).val.map score := by
      have hcastL : List.ofFn (fun q : Fin (S.sort (scoreGe score)).length =>
          hcnt (Fin.cast hlen q)) = List.ofFn hcnt :=
        List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
      rw [hcastL, ← finset_univ_val_map_eq_ofFn_ml,
        Finset.image_val_of_injOn f.injective.injOn, Multiset.map_map]
      exact Multiset.map_congr rfl fun q _ => (hmatch q).symm
    have h4 : S.val.map score = (Finset.univ.image f).val.map score :=
      congrArg (fun T : Finset (Fin n) => T.val.map score) hS
    rw [h1, h2, h4, ← h3]
  exact congrFun (list_perm_antitone_eq (antitone_score_sort S score)
    (fun q₁ q₂ hq => hanti hq) hmult) p

/-! ### Spider Ordering and Output / Input-Only Decomposition -/

/-- Subprocedure I Step 1 spider ordering: decreasing order of output wires, breaking ties by
decreasing order of input wires. -/
def spiderGe (p q : ℕ × ℕ) : Prop :=
  q.2 < p.2 ∨ (p.2 = q.2 ∧ q.1 ≤ p.1)

theorem spiderGe_def (p q : ℕ × ℕ) :
    spiderGe p q ↔ q.2 < p.2 ∨ (p.2 = q.2 ∧ q.1 ≤ p.1) := Iff.rfl

/-- Decidability of `spiderGe`. -/
scoped instance instDecidableRelSpiderGe : DecidableRel spiderGe :=
  fun p q => inferInstanceAs (Decidable (q.2 < p.2 ∨ (p.2 = q.2 ∧ q.1 ≤ p.1)))

/-- Transitivity of `spiderGe`. -/
scoped instance instIsTransSpiderGe : IsTrans (ℕ × ℕ) spiderGe where
  trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h3 h1)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h4 h2⟩

/-- Antisymmetry of `spiderGe`. -/
scoped instance instAntisymmSpiderGe : Std.Antisymm spiderGe where
  antisymm a b hab hba := by
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    · omega
    · omega
    · omega
    · exact Prod.ext (le_antisymm h4 h2) h1

/-- Totality of `spiderGe`. -/
scoped instance instTotalSpiderGe : Std.Total spiderGe where
  total a b := by
    rcases lt_trichotomy a.2 b.2 with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total a.1 b.1 with h1 | h1
      · exact Or.inr (Or.inr ⟨h.symm, h1⟩)
      · exact Or.inl (Or.inr ⟨h, h1⟩)
    · exact Or.inl (Or.inl h)

/-- Spiders of a `(k, l)`-bipartition `π` sorted in `spiderGe` order. -/
def sortedSpiders {k l : ℕ} (π : Bipartition k l) : List (ℕ × ℕ) :=
  π.parts.sort spiderGe

theorem sortedSpiders_def {k l : ℕ} (π : Bipartition k l) :
    sortedSpiders π = π.parts.sort spiderGe := by rfl

/-- Output-having spiders (`0 < p.2`) of `π` in `spiderGe` order. -/
def outputSpiders {k l : ℕ} (π : Bipartition k l) : List (ℕ × ℕ) :=
  (sortedSpiders π).filter fun p => decide (0 < p.2)

theorem outputSpiders_def {k l : ℕ} (π : Bipartition k l) :
    outputSpiders π = (sortedSpiders π).filter fun p => decide (0 < p.2) := by rfl

/-- Input-only spiders (`p.2 = 0`) of `π` in decreasing order of input wires. -/
def inputOnlySpiders {k l : ℕ} (π : Bipartition k l) : List (ℕ × ℕ) :=
  (sortedSpiders π).filter fun p => decide (p.2 = 0)

theorem inputOnlySpiders_def {k l : ℕ} (π : Bipartition k l) :
    inputOnlySpiders π = (sortedSpiders π).filter fun p => decide (p.2 = 0) := by rfl

/-- As a multiset, `sortedSpiders π` equals `π.parts`. -/
theorem coe_sortedSpiders {k l : ℕ} (π : Bipartition k l) :
    (sortedSpiders π : Multiset (ℕ × ℕ)) = π.parts :=
  Multiset.sort_eq π.parts spiderGe

/-- Every spider in `outputSpiders π` has strictly positive output wire count. -/
theorem outputSpiders_pos {k l : ℕ} (π : Bipartition k l) {p : ℕ × ℕ}
    (hp : p ∈ outputSpiders π) : 0 < p.2 :=
  of_decide_eq_true (List.mem_filter.mp hp).2

/-- Every spider in `inputOnlySpiders π` has zero output wires. -/
theorem inputOnlySpiders_snd_zero {k l : ℕ} (π : Bipartition k l) {p : ℕ × ℕ}
    (hp : p ∈ inputOnlySpiders π) : p.2 = 0 :=
  of_decide_eq_true (List.mem_filter.mp hp).2

/-- Every spider in `inputOnlySpiders π` has strictly positive input wire count. -/
theorem inputOnlySpiders_fst_pos {k l : ℕ} (π : Bipartition k l) {p : ℕ × ℕ}
    (hp : p ∈ inputOnlySpiders π) : 0 < p.1 := by
  have hsnd := inputOnlySpiders_snd_zero π hp
  have hmem : p ∈ π.parts := coe_sortedSpiders π ▸ Multiset.mem_coe.mpr (List.mem_filter.mp hp).1
  have hne := π.parts_ne_zero hmem
  rcases p with ⟨a, b⟩
  simp only at hsnd hne ⊢
  subst hsnd
  exact Nat.pos_of_ne_zero fun ha => hne (Prod.ext ha rfl)

/-- Splitting `π.parts` into output-having and input-only spiders preserves the multiset. -/
theorem coe_outputSpiders_add_inputOnlySpiders {k l : ℕ} (π : Bipartition k l) :
    (outputSpiders π : Multiset (ℕ × ℕ)) + (inputOnlySpiders π : Multiset (ℕ × ℕ)) = π.parts := by
  rw [← coe_sortedSpiders π]
  ext p
  rw [Multiset.count_add, outputSpiders, inputOnlySpiders, ← Multiset.filter_coe,
    ← Multiset.filter_coe, Multiset.count_filter, Multiset.count_filter]
  by_cases h : p.2 = 0 <;> simp [h]

/-- Output wire counts across `outputSpiders π` sum to `l`. -/
theorem sum_outputSpiders_snd {k l : ℕ} (π : Bipartition k l) :
    ((outputSpiders π).map Prod.snd).sum = l := by
  have hsum := π.sum_snd
  rw [← coe_outputSpiders_add_inputOnlySpiders π, Multiset.map_add, Multiset.sum_add,
    Multiset.map_coe, Multiset.sum_coe, Multiset.map_coe, Multiset.sum_coe] at hsum
  have hin0 : ((inputOnlySpiders π).map Prod.snd).sum = 0 := by
    rw [List.sum_eq_zero_iff]
    rintro y hy
    rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
    exact inputOnlySpiders_snd_zero π hp
  rw [hin0, add_zero] at hsum
  exact hsum

/-- Input wire counts across `outputSpiders π` and `inputOnlySpiders π` sum to `k`. -/
theorem sum_outputSpiders_fst_add_inputOnlySpiders_fst {k l : ℕ} (π : Bipartition k l) :
    ((outputSpiders π).map Prod.fst).sum + ((inputOnlySpiders π).map Prod.fst).sum = k := by
  have hsum := π.sum_fst
  rw [← coe_outputSpiders_add_inputOnlySpiders π, Multiset.map_add, Multiset.sum_add,
    Multiset.map_coe, Multiset.sum_coe, Multiset.map_coe, Multiset.sum_coe] at hsum
  exact hsum

/-- In `spiderGe` order, all output-having spiders precede all input-only spiders. -/
theorem sortedSpiders_eq_append {k l : ℕ} (π : Bipartition k l) :
    sortedSpiders π = outputSpiders π ++ inputOnlySpiders π := by
  have hsplit : ∀ L : List (ℕ × ℕ), L.Pairwise spiderGe →
      L = (L.filter fun p => decide (0 < p.2)) ++ (L.filter fun p => decide (p.2 = 0)) := by
    intro L hL
    induction L with
    | nil => simp
    | cons a L ih =>
      rcases List.pairwise_cons.mp hL with ⟨haL, hL'⟩
      by_cases hpos : 0 < a.2
      · simp only [List.filter_cons, decide_eq_true hpos, decide_eq_false (Nat.ne_of_gt hpos)]
        exact congrArg (a :: ·) (ih hL')
      · have ha0 : a.2 = 0 := by omega
        have hall0 : ∀ b ∈ L, b.2 = 0 := fun b hb => by
          rcases haL b hb with hlt | ⟨heq, _⟩ <;> [omega; exact heq.symm.trans ha0]
        have hf1 : (L.filter fun p => decide (0 < p.2)) = [] :=
          List.filter_eq_nil_iff.mpr fun b hb => by simp [hall0 b hb]
        have hf2 : (L.filter fun p => decide (p.2 = 0)) = L :=
          List.filter_eq_self.mpr fun b hb => by simp [hall0 b hb]
        simp [ha0, hf1, hf2]
  exact hsplit (sortedSpiders π) (Multiset.pairwise_sort π.parts spiderGe)

/-! ### Labelled Output Diagrams and Diagnosis of Subprocedure I Step 6 -/

/-- Explicit labelled output diagram after merging same-labelled spiders: a list of merged
triples `(label, inWires, outWires)`. -/
@[ext]
structure LabelledOutputDiagram where
  /-- Merged labelled output spiders `(label, inWires, outWires)`. -/
  merged : List (ℕ × ℕ × ℕ)
  deriving DecidableEq

/-- Merges spiders sharing the same symbolic label `α i`, returning a `LabelledOutputDiagram`
ordered by ascending label. -/
def mergeByLabel (spiders : List (ℕ × ℕ)) (α : Fin spiders.length → ℕ) :
    LabelledOutputDiagram where
  merged :=
    let rawCols := (List.finRange spiders.length).map α
    let uniqCols := rawCols.foldr (fun x acc => if x ∈ acc then acc else x :: acc) []
    let insNat (x : ℕ) (xs : List ℕ) : List ℕ :=
      List.rec [x] (fun y ys acc => if decide (x ≤ y) then x :: y :: ys else y :: acc) xs
    (uniqCols.foldr insNat []).map fun c =>
      let idxs := (List.finRange spiders.length).filter fun i => α i == c
      (c, (idxs.map fun i => (spiders[i.1]).1).sum, (idxs.map fun i => (spiders[i.1]).2).sum)

/-- Literal Subprocedure I Step 6 propagation: sorts merged spiders lexicographically by
ascending label and propagates each label along its output wires. -/
def rawPropagatedOutput (d : LabelledOutputDiagram) : List ℕ :=
  let ins (x : ℕ × ℕ × ℕ) (xs : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
    List.rec [x] (fun y ys acc => if decide (x.1 ≤ y.1) then x :: y :: ys else y :: acc) xs
  (d.merged.foldr ins []).flatMap fun s => List.replicate s.2.2 s.1

/-- Canonical comparator for merged labelled spiders: decreasing `outWires`, breaking ties by
decreasing `inWires`, then ascending `label`. -/
def spiderLabelGe (a b : ℕ × ℕ × ℕ) : Bool :=
  decide (b.2.2 < a.2.2 ∨ (a.2.2 = b.2.2 ∧ (b.2.1 < a.2.1 ∨ (a.2.1 = b.2.1 ∧ a.1 ≤ b.1))))

/-- Repaired Step 6 / Definition 7.2 propagation: sorts merged spiders by decreasing `outWires`
(ties broken by decreasing `inWires`, then ascending `label`), normalizes labels to `0, 1, ...`,
and propagates along output wires. -/
def groupedPropagatedOutput (d : LabelledOutputDiagram) : List ℕ :=
  let ins (x : ℕ × ℕ × ℕ) (xs : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
    List.rec [x] (fun y ys acc => if spiderLabelGe x y then x :: y :: ys else y :: acc) xs
  ((d.merged.foldr ins []).mapIdx fun q s => List.replicate s.2.2 q).flatten

/-- The `(1, 8)`-bipartition `{[0,3], [1,2], [0,1], [0,1], [0,1]}` exhibiting the Subprocedure I
Step 6 lexicographical-reordering discrepancy. -/
def bipartitionOneEight : Bipartition 1 8 where
  parts := {(0, 3), (1, 2), (0, 1), (0, 1), (0, 1)}
  parts_ne_zero := by decide
  sum_fst := by decide
  sum_snd := by decide

/-- The output spiders of `bipartitionOneEight` in `spiderGe` order. -/
theorem outputSpiders_bipartitionOneEight :
    outputSpiders bipartitionOneEight = [(0, 3), (1, 2), (0, 1), (0, 1), (0, 1)] := by
  let L₀ : List (ℕ × ℕ) := [(0, 3), (1, 2), (0, 1), (0, 1), (0, 1)]
  have hperm : List.Perm (sortedSpiders bipartitionOneEight) L₀ :=
    Multiset.coe_eq_coe.mp (coe_sortedSpiders bipartitionOneEight)
  have hsorted : sortedSpiders bipartitionOneEight = L₀ :=
    hperm.eq_of_pairwise' (Multiset.pairwise_sort _ spiderGe) (by decide)
  rw [outputSpiders, hsorted]
  decide

/-- Literal Step 6 maps two relabelled versions of the same `(5, 3)` grouped-output diagram to
two distinct un-canonical tuples `(5, 3)` and `(3, 5)`. -/
theorem rawPropagatedOutput_swap_ne :
    let d₁ : LabelledOutputDiagram := ⟨[(0, 0, 5), (1, 1, 3)]⟩
    let d₂ : LabelledOutputDiagram := ⟨[(1, 0, 5), (0, 1, 3)]⟩
    rawPropagatedOutput d₁ = [0, 0, 0, 0, 0, 1, 1, 1] ∧
      rawPropagatedOutput d₂ = [0, 0, 0, 1, 1, 1, 1, 1] ∧
      rawPropagatedOutput d₁ ≠ rawPropagatedOutput d₂ ∧
      groupedPropagatedOutput d₁ = groupedPropagatedOutput d₂ := by
  decide

/-- On the `(1, 8)`-bipartition `{[0,3], [1,2], [0,1], [0,1], [0,1]}`, two valid colorings
from the integer partition `λ = 3 + 2` produce different literal Step 6 output tuples despite
sharing the same canonical grouped output `(5, 3)`. -/
theorem rawStep6_splits_single_orbit :
    let spiders : List (ℕ × ℕ) := [(0, 3), (1, 2), (0, 1), (0, 1), (0, 1)]
    let α₁ : Fin spiders.length → ℕ := ![0, 1, 0, 0, 1]
    let α₂ : Fin spiders.length → ℕ := ![1, 1, 0, 0, 0]
    (Finset.univ.filter (fun i => α₁ i = 0)).card = 3 ∧
      (Finset.univ.filter (fun i => α₁ i = 1)).card = 2 ∧
      (Finset.univ.filter (fun i => α₂ i = 0)).card = 3 ∧
      (Finset.univ.filter (fun i => α₂ i = 1)).card = 2 ∧
      rawPropagatedOutput (mergeByLabel spiders α₁) ≠
        rawPropagatedOutput (mergeByLabel spiders α₂) ∧
      groupedPropagatedOutput (mergeByLabel spiders α₁) =
        groupedPropagatedOutput (mergeByLabel spiders α₂) := by
  decide

/-! ### Canonical Grouped Outputs and Output Shapes -/

/-- Canonical grouped output of degree `l`: an antitone sequence of positive output
multiplicities `counts : Fin numColors → ℕ` summing to `l`. -/
structure GroupedOutput (l : ℕ) where
  /-- Number of distinct output labels. -/
  numColors : ℕ
  /-- Output-wire multiplicities in non-increasing order. -/
  counts : Fin numColors → ℕ
  /-- Output multiplicities are non-increasing. -/
  counts_antitone : Antitone counts
  /-- Every grouped-output label appears on at least one output wire. -/
  counts_pos : ∀ q, 0 < counts q
  /-- Total output wires equal `l`. -/
  counts_sum : ∑ q, counts q = l

namespace GroupedOutput

/-- Bounded `Sigma` encoding of `GroupedOutput l`. -/
def toSigma {l : ℕ} (g : GroupedOutput l) : Σ r : Fin (l + 1), (Fin r → Fin (l + 1)) :=
  ⟨⟨g.numColors, Nat.lt_succ_of_le (calc
      g.numColors = ∑ _ : Fin g.numColors, (1 : ℕ) := by simp
      _ ≤ ∑ q, g.counts q := Finset.sum_le_sum fun q _ => g.counts_pos q
      _ = l := g.counts_sum)⟩,
   fun q => ⟨g.counts q, Nat.lt_succ_of_le (calc
      g.counts q ≤ ∑ q', g.counts q' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      _ = l := g.counts_sum)⟩⟩

/-- Injectivity of `GroupedOutput.toSigma`. -/
theorem toSigma_injective {l : ℕ} : Function.Injective (toSigma (l := l)) := by
  rintro ⟨r₁, c₁, _, _, _⟩ ⟨r₂, c₂, _, _, _⟩ h
  have hr : r₁ = r₂ := congrArg Fin.val (congrArg Sigma.fst h)
  subst hr
  have hc : c₁ = c₂ := funext fun q =>
    congrArg Fin.val (congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) q)
  subst hc
  rfl

instance instDecidableEq (l : ℕ) : DecidableEq (GroupedOutput l) :=
  fun a b => decidable_of_iff (a.toSigma = b.toSigma) toSigma_injective.eq_iff

noncomputable instance instFintype (l : ℕ) : Fintype (GroupedOutput l) :=
  Fintype.ofInjective toSigma toSigma_injective

/-- Extensionality for `GroupedOutput l` up to `Fin.cast` of `numColors`. -/
theorem ext_of_eq {l : ℕ} {g₁ g₂ : GroupedOutput l} (hr : g₁.numColors = g₂.numColors)
    (hc : ∀ q, g₁.counts q = g₂.counts (Fin.cast hr q)) : g₁ = g₂ := by
  rcases g₁ with ⟨r₁, c₁, _, _, _⟩
  rcases g₂ with ⟨r₂, c₂, _, _, _⟩
  simp only at hr
  subst hr
  have heq : c₁ = c₂ := funext hc
  subst heq
  rfl

/-- Canonical ascending `Fin l → Fin g.numColors` tuple matching `g.counts`. -/
def canonicalTuple {l : ℕ} (g : GroupedOutput l) : Fin l → Fin g.numColors :=
  let L : List (Fin g.numColors) :=
    ((List.finRange g.numColors).map fun q => List.replicate (g.counts q) q).flatten
  have hlen : L.length = l := by
    simp only [L, List.length_flatten, List.map_map, Function.comp_def, List.length_replicate,
      ← Fin.sum_univ_def, g.counts_sum]
  fun i => L[i.1]'(by omega)

/-- Each color `q` appears in `g.canonicalTuple` with multiplicity `g.counts q`. -/
theorem canonicalTuple_count {l : ℕ} (g : GroupedOutput l) (q : Fin g.numColors) :
    (Finset.univ.filter fun i => g.canonicalTuple i = q).card = g.counts q := by
  let L : List (Fin g.numColors) :=
    ((List.finRange g.numColors).map fun q' => List.replicate (g.counts q') q').flatten
  have hlen : L.length = l := by
    simp only [L, List.length_flatten, List.map_map, Function.comp_def, List.length_replicate,
      ← Fin.sum_univ_def, g.counts_sum]
  have hcntL : L.count q = g.counts q := by
    change (((List.finRange g.numColors).map fun q' =>
        List.replicate (g.counts q') q').flatten).count q = g.counts q
    simp only [List.count_flatten, List.map_map, Function.comp_def, ← Fin.sum_univ_def]
    have hsum : (∑ q' : Fin g.numColors, (List.replicate (g.counts q') q').count q) =
        ∑ q' : Fin g.numColors, if q' = q then g.counts q' else 0 := by
      refine Finset.sum_congr rfl fun q' _ => ?_
      by_cases h : q' = q
      · subst h; simp
      · simp [h, List.count_eq_zero.mpr fun hm => h (List.eq_of_mem_replicate hm).symm]
    rw [hsum]; simp
  have heq : (List.ofFn (fun i : Fin l => L[i.1]'(by omega)) : Multiset (Fin g.numColors)) =
      (L : Multiset (Fin g.numColors)) := by
    congr 1; exact List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
  have hc := congrArg (Multiset.count q) heq
  rw [← finset_univ_val_map_eq_ofFn_ml, Multiset.count_map] at hc
  simp only [Finset.card_def, Finset.filter_val, Multiset.coe_count] at hc ⊢
  rw [← hcntL, ← hc]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)

end GroupedOutput

/-- Canonical grouped output shape of an output index tuple `I : Fin l → Fin n`: the active
colors of `I` sorted in non-increasing order of multiplicity. -/
def outputShape {n l : ℕ} (I : Fin l → Fin n) : GroupedOutput l :=
  let score (a : Fin n) : ℕ := (Finset.univ.filter fun p => I p = a).card
  let cs : List (Fin n) := (Finset.univ.image I).sort (scoreGe score)
  { numColors := cs.length
    counts := fun q => score cs[q.1]
    counts_antitone := by exact antitone_score_sort (Finset.univ.image I) score
    counts_pos := fun q => by
      rcases Finset.mem_image.mp ((Finset.mem_sort (scoreGe score)).mp (List.getElem_mem q.2))
        with ⟨p, _, hp⟩
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
    counts_sum := by
      rw [sum_sort_scoreGe (Finset.univ.image I) score score]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin l)))
        (t := Finset.univ.image I) (fun p _ => Finset.mem_image_of_mem I (Finset.mem_univ p))
        (fun _ => (1 : ℕ))
      simpa [score, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
        Fintype.card_fin] using hfib }

/-- Number of distinct active colors in `outputShape I`. -/
theorem outputShape_numColors {n l : ℕ} (I : Fin l → Fin n) :
    (outputShape I).numColors =
      ((Finset.univ.image I).sort
        (scoreGe fun a => (Finset.univ.filter fun p => I p = a).card)).length := by rfl

/-- Multiplicity sequence of `outputShape I`. -/
theorem outputShape_counts {n l : ℕ} (I : Fin l → Fin n) (q : Fin (outputShape I).numColors) :
    (outputShape I).counts q =
      (Finset.univ.filter fun p =>
        I p = ((Finset.univ.image I).sort
          (scoreGe fun a => (Finset.univ.filter fun p => I p = a).card))[q.1]).card := by rfl

/-- When `c ∘ u = I` and every color `q` appears in `u` with positive multiplicity `g.counts q`,
the image of `c` equals the image of `I`. -/
theorem image_eq_of_outPattern {n l : ℕ} {g : GroupedOutput l}
    {u : Fin l → Fin g.numColors}
    (hu : ∀ q, (Finset.univ.filter fun i => u i = q).card = g.counts q)
    {c : Fin g.numColors ↪ Fin n} {I : Fin l → Fin n} (hI : c ∘ u = I) :
    Finset.univ.image c = Finset.univ.image I := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    have hpos : 0 < (Finset.univ.filter fun i => u i = q).card := by
      calc 0 < g.counts q := g.counts_pos q
        _ = (Finset.univ.filter fun i => u i = q).card := (hu q).symm
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, by rw [← hI, Function.comp_apply, (Finset.mem_filter.mp hi).2]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨u i, congrFun hI i⟩

/-- Any factorization `c ∘ u = I` with injective `c` and `g`-distributed `u` forces
`outputShape I = g`. -/
theorem groupedOutput_eq_of_injective_comp {n l : ℕ} {g : GroupedOutput l}
    {u : Fin l → Fin g.numColors}
    (hu : ∀ q, (Finset.univ.filter fun i => u i = q).card = g.counts q)
    {c : Fin g.numColors ↪ Fin n} {I : Fin l → Fin n} (hI : c ∘ u = I) :
    outputShape I = g := by
  let score (a : Fin n) : ℕ := (Finset.univ.filter fun p => I p = a).card
  have hfilt : ∀ q : Fin g.numColors, score (c q) = g.counts q := fun q => by
    rw [← hu q]
    exact congrArg Finset.card (Finset.ext fun i => by simp [← hI, c.injective.eq_iff])
  obtain ⟨hlen, hcnt⟩ := sort_scoreGe_counts_eq (Finset.univ.image I) score c
    (image_eq_of_outPattern hu hI).symm g.counts g.counts_antitone hfilt
  exact GroupedOutput.ext_of_eq hlen hcnt

/-- Every output tuple `I : Fin l → Fin n` factors as `c ∘ u = I` for an injective color map
`c : Fin (outputShape I).numColors ↪ Fin n` and an `(outputShape I)`-distributed pattern `u`. -/
theorem exists_outPattern_of_outputShape {n l : ℕ} (I : Fin l → Fin n) :
    ∃ (u : Fin l → Fin (outputShape I).numColors) (c : Fin (outputShape I).numColors ↪ Fin n),
      (∀ q, (Finset.univ.filter fun i => u i = q).card = (outputShape I).counts q) ∧
        c ∘ u = I := by
  let score (a : Fin n) : ℕ := (Finset.univ.filter fun p => I p = a).card
  let cs : List (Fin n) := (Finset.univ.image I).sort (scoreGe score)
  let c : Fin (outputShape I).numColors ↪ Fin n :=
    ⟨fun q => cs[q.1]'q.2, fun _ _ h => Fin.ext ((List.Nodup.getElem_inj_iff
      (Finset.sort_nodup _ (scoreGe score))).mp h)⟩
  have hmem : ∀ i : Fin l, I i ∈ cs := fun i =>
    (Finset.mem_sort (scoreGe score)).mpr (Finset.mem_image_of_mem I (Finset.mem_univ i))
  let u : Fin l → Fin (outputShape I).numColors :=
    fun i => ⟨cs.idxOf (I i), (List.idxOf_lt_length_iff.mpr (hmem i)).trans_eq
      (outputShape_numColors I).symm⟩
  have hcu : c ∘ u = I :=
    funext fun i => List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem i))
  refine ⟨u, c, fun q => ?_, hcu⟩
  rw [outputShape_counts]
  exact congrArg Finset.card (Finset.ext fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, fun h => c.injective ?_⟩
    · have hi := congrFun hcu i
      change c (u i) = I i at hi
      rw [← hi, h]
      rfl
    · have hi := congrFun hcu i
      change c (u i) = I i at hi
      rw [hi, h]
      rfl)

end Papers.arxiv_2503_11276
