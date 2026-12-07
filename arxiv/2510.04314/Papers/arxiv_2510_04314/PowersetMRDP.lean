module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny, "Relative Divergence
   and Maximum Relative Divergence Principle for Grading Functions on Partially Ordered Sets",
   arXiv:2510.04314 (v1), https://arxiv.org/abs/2510.04314. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.RelIso.Basic
public import Papers.arxiv_2510_04314.Defs
import Mathlib.Data.Finset.Max

/-!
# MRDP on Power Sets, Subset-Cardinality Dependent and Partition-Induced GFs

Formalization of Sections 3.4, 3.5, and 3.6 of Dukhovny (`arXiv:2510.04314v1`):
Relative Divergence (RD) and the Maximum Relative Divergence Principle (MRDP) on
power sets $W = 2^X$ ordered by inclusion, subset-cardinality dependent grading
functions, partition-induced grading functions and Sinai's Partition Entropy, and
the population group-testing cost update model.

## Main declarations

- `permChain`, `permChain_zero`, `permChain_last`, `permChain_card`, `permChain_sdiff`,
  `permChain_isMaxChain`: permutation-induced maximal chains in `Finset X`.
- `finset_maxChain_length`: every maximal chain in `Finset X` has cardinality
  `Fintype.card X + 1` (even-sided split-chain property).
- `powersetRelDiv`, `powersetCardGF`, `isGradingFunction_powersetCardGF`,
  `powersetGeneralEntropy`: Relative Divergence and General Entropy on `Finset X`
  (Equation `(7)`).
- `cardFin`, `powersetRelDiv_cardDependent`, `powerset_cardDependent_unconstrained_max`,
  `powerset_cardDependent_constrained_max`: reduction to a single chain and unique
  linear / piecewise-linear MRDP maximizers for subset-cardinality dependent GFs
  (Equation `(8)`).
- `partitionInducedGF`, `isGradingFunction_partitionInducedGF`,
  `chainRelDiv_partitionInducedGF_permChain`, `powersetRelDiv_partitionInducedGF`,
  `powersetGeneralEntropy_partitionInducedGF`, `sinai_partitionEntropy_eq`:
  partition-induced Relative Divergence (Equation `(9)`) and Partition Entropy
  (Equation `(10)`).
- `groupTesting_stage1_nullCost`, `groupTesting_partition_cost_rd`: two-stage
  population group-testing cost update consistency.

## Source correspondence

- Section 3.4, Equation `(7)`, Section 3.5, Equation `(8)`, and Section 3.6,
  Equations `(9)` and `(10)` in `MRDP_for_GFs_on_Posets.tex` (lines 272--358).
-/

namespace Papers.arxiv_2510_04314

open Finset Real

public section

/-! ### Section 3.4: Permutation chains and Relative Divergence on power sets -/

/-- The maximal chain in `Finset X` induced by a bijection `e : Fin (Fintype.card X) ≃ X`,
sending `k : Fin (Fintype.card X + 1)` to `{e 0, ..., e (k - 1)}`. -/
@[expose] def permChain {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin (Fintype.card X) ≃ X) :
    Fin (Fintype.card X + 1) ↪o Finset X where
  toFun k := Finset.univ.image
    (fun j : Fin k ↦ e ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
  inj' a b hab := by
    have h1 :
        Finset.univ.image
            (fun j : Fin a ↦ e ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ a.isLt)⟩) ⊆
          Finset.univ.image
            (fun j : Fin b ↦ e ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ b.isLt)⟩) :=
      hab.le
    have h2 :
        Finset.univ.image
            (fun j : Fin b ↦ e ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ b.isLt)⟩) ⊆
          Finset.univ.image
            (fun j : Fin a ↦ e ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ a.isLt)⟩) :=
      hab.ge
    have ha_le : a ≤ b := by
      by_contra! hba
      have hx :
          e ⟨b.val, Nat.lt_of_lt_of_le hba (Nat.le_of_lt_succ a.isLt)⟩ ∈
            Finset.univ.image (fun j : Fin a ↦
              e ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ a.isLt)⟩) :=
        Finset.mem_image.mpr ⟨⟨b.val, hba⟩, Finset.mem_univ _, rfl⟩
      rcases Finset.mem_image.mp (h1 hx) with ⟨j₁, _, hj₁⟩
      have hval : j₁.val = b.val := congrArg Fin.val (e.injective hj₁)
      have hj1 := j₁.isLt
      omega
    have hb_le : b ≤ a := by
      by_contra! hab'
      have hx :
          e ⟨a.val, Nat.lt_of_lt_of_le hab' (Nat.le_of_lt_succ b.isLt)⟩ ∈
            Finset.univ.image (fun j : Fin b ↦
              e ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ b.isLt)⟩) :=
        Finset.mem_image.mpr ⟨⟨a.val, hab'⟩, Finset.mem_univ _, rfl⟩
      rcases Finset.mem_image.mp (h2 hx) with ⟨j₁, _, hj₁⟩
      have hval : j₁.val = a.val := congrArg Fin.val (e.injective hj₁)
      have hj1 := j₁.isLt
      omega
    exact le_antisymm ha_le hb_le
  map_rel_iff' {a b} := by
    change Finset.univ.image
        (fun j : Fin a ↦ e ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ a.isLt)⟩) ⊆
      Finset.univ.image
        (fun j : Fin b ↦ e ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ b.isLt)⟩) ↔
      a ≤ b
    constructor
    · intro h
      by_contra! hba
      have hx :
          e ⟨b.val, Nat.lt_of_lt_of_le hba (Nat.le_of_lt_succ a.isLt)⟩ ∈
            Finset.univ.image (fun j : Fin a ↦
              e ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ a.isLt)⟩) :=
        Finset.mem_image.mpr ⟨⟨b.val, hba⟩, Finset.mem_univ _, rfl⟩
      rcases Finset.mem_image.mp (h hx) with ⟨j₁, _, hj₁⟩
      have hval : j₁.val = b.val := congrArg Fin.val (e.injective hj₁)
      have hj1 := j₁.isLt
      omega
    · intro hab x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hab⟩, Finset.mem_univ _, rfl⟩

@[simp]
theorem permChain_apply {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin (Fintype.card X) ≃ X) (k : Fin (Fintype.card X + 1)) :
    permChain e k = Finset.univ.image
      (fun j : Fin k ↦ e ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩) :=
  rfl

/-- A permutation chain starts at the empty subset `∅`. -/
theorem permChain_zero {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin (Fintype.card X) ≃ X) :
    permChain e 0 = ∅ := by
  ext x
  simp [permChain_apply]

/-- A permutation chain ends at the full subset `Finset.univ`. -/
theorem permChain_last {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin (Fintype.card X) ≃ X) :
    permChain e (Fin.last (Fintype.card X)) = Finset.univ := by
  ext x
  simp only [permChain_apply, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  exact ⟨⟨(e.symm x).val, (e.symm x).isLt⟩, by simp⟩

/-- The `k`-th set in a permutation chain has cardinality `k.val`. -/
theorem permChain_card {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin (Fintype.card X) ≃ X) (k : Fin (Fintype.card X + 1)) :
    (permChain e k).card = k.val := by
  rw [permChain_apply, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ hj
    exact Fin.ext (Fin.mk.inj (e.injective hj))

/-- Successive subsets in `permChain e` differ by the singleton `{e k}`. -/
theorem permChain_sdiff {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin (Fintype.card X) ≃ X) (k : Fin (Fintype.card X)) :
    permChain e k.succ \ permChain e k.castSucc = {e k} := by
  ext x
  simp only [permChain_apply, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j, rfl⟩, hnot⟩
    have hjk : j.val = k.val := by
      by_contra hne
      have hlt : j.val < k.val := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hne
      exact hnot ⟨⟨j.val, hlt⟩, rfl⟩
    exact congrArg e (Fin.ext hjk)
  · rintro rfl
    refine ⟨⟨⟨k.val, Nat.lt_succ_self k.val⟩, rfl⟩, ?_⟩
    rintro ⟨j, hj⟩
    have hval : j.val = k.val := Fin.mk.inj (e.injective hj)
    have hj_lt : j.val < k.val := j.isLt
    omega

/-- Every permutation chain `permChain e` is a maximal chain in `(Finset X, ⊆)`. -/
theorem permChain_isMaxChain {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin (Fintype.card X) ≃ X) :
    IsMaxChain (· ⊆ ·) (Set.range (permChain e)) := by
  refine ⟨(permChain e).monotone.isChain_range, fun t ht hsub ↦ ?_⟩
  refine Set.Subset.antisymm hsub fun s hs ↦ ?_
  let k : Fin (Fintype.card X + 1) := ⟨s.card, Nat.lt_succ_of_le (Finset.card_le_univ s)⟩
  have hk_mem : permChain e k ∈ t := hsub ⟨k, rfl⟩
  have hcard : s.card = (permChain e k).card := by
    rw [permChain_card]
  have heq : s = permChain e k := by
    by_cases hne : s = permChain e k
    · exact hne
    · rcases ht hs hk_mem hne with h1 | h2
      · exact Finset.eq_of_subset_of_card_le h1 hcard.ge
      · exact (Finset.eq_of_subset_of_card_le h2 hcard.le).symm
  exact ⟨k, heq.symm⟩

private lemma exists_card_eq_of_isMaxChain {X : Type*} [Fintype X]
    {C : Set (Finset X)} (hC : IsMaxChain (· ⊆ ·) C) {m : ℕ} (hm : m ≤ Fintype.card X) :
    ∃ A ∈ C, A.card = m := by
  classical
  by_contra! hno
  let F_C : Finset (Finset X) := (Set.toFinite C).toFinset
  have hmem_FC : ∀ A : Finset X, A ∈ F_C ↔ A ∈ C := fun A ↦ Set.Finite.mem_toFinset _
  let F_lt : Finset (Finset X) := F_C.filter (fun A ↦ A.card < m)
  let F_gt : Finset (Finset X) := F_C.filter (fun A ↦ m < A.card)
  have hA₀ :
      ∃ A₀ : Finset X, (A₀ = ∅ ∨ A₀ ∈ C) ∧ A₀.card < m ∧ ∀ A ∈ C, A.card < m → A ⊆ A₀ := by
    by_cases hne : F_lt.Nonempty
    · obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := Finset.exists_max_image F_lt Finset.card hne
      rcases Finset.mem_filter.mp hA₀_mem with ⟨hA₀_FC, hA₀_lt⟩
      have hA₀C : A₀ ∈ C := (hmem_FC A₀).mp hA₀_FC
      refine ⟨A₀, Or.inr hA₀C, hA₀_lt, fun A hAC hAm ↦ ?_⟩
      have hA_lt : A ∈ F_lt := Finset.mem_filter.mpr ⟨(hmem_FC A).mpr hAC, hAm⟩
      have hcard_le : A.card ≤ A₀.card := hA₀_max A hA_lt
      by_cases heq : A = A₀
      · exact heq.subset
      · rcases hC.1 hAC hA₀C heq with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 hcard_le).superset
    · have hm0 : m ≠ 0 := by
        intro hm0
        subst hm0
        have hemp_chain : IsChain (· ⊆ ·) (insert (∅ : Finset X) C) :=
          hC.1.insert fun Y _ _ ↦ Or.inl (Finset.empty_subset Y)
        have hemp_mem : (∅ : Finset X) ∈ C := by
          have heq := hC.2 hemp_chain (Set.subset_insert ∅ C)
          rw [heq]
          exact Set.mem_insert ∅ C
        exact hno ∅ hemp_mem Finset.card_empty
      refine ⟨∅, Or.inl rfl, Nat.pos_of_ne_zero hm0, fun A hAC hAm ↦ ?_⟩
      exfalso
      exact hne ⟨A, Finset.mem_filter.mpr ⟨(hmem_FC A).mpr hAC, hAm⟩⟩
  have hB₀ :
      ∃ B₀ : Finset X, (B₀ = Finset.univ ∨ B₀ ∈ C) ∧ m < B₀.card ∧
        ∀ B ∈ C, m < B.card → B₀ ⊆ B := by
    by_cases hne : F_gt.Nonempty
    · obtain ⟨B₀, hB₀_mem, hB₀_min⟩ := Finset.exists_min_image F_gt Finset.card hne
      rcases Finset.mem_filter.mp hB₀_mem with ⟨hB₀_FC, hB₀_gt⟩
      have hB₀C : B₀ ∈ C := (hmem_FC B₀).mp hB₀_FC
      refine ⟨B₀, Or.inr hB₀C, hB₀_gt, fun B hBC hBm ↦ ?_⟩
      have hB_gt : B ∈ F_gt := Finset.mem_filter.mpr ⟨(hmem_FC B).mpr hBC, hBm⟩
      have hcard_le : B₀.card ≤ B.card := hB₀_min B hB_gt
      by_cases heq : B = B₀
      · exact heq.superset
      · rcases hC.1 hBC hB₀C heq with h1 | h2
        · exact (Finset.eq_of_subset_of_card_le h1 hcard_le).superset
        · exact h2
    · have hmn : m ≠ Fintype.card X := by
        intro hmn
        subst hmn
        have huniv_chain : IsChain (· ⊆ ·) (insert (Finset.univ : Finset X) C) :=
          hC.1.insert fun Y _ _ ↦ Or.inr (Finset.subset_univ Y)
        have huniv_mem : (Finset.univ : Finset X) ∈ C := by
          have heq := hC.2 huniv_chain (Set.subset_insert _ C)
          rw [heq]
          exact Set.mem_insert _ C
        exact hno Finset.univ huniv_mem Finset.card_univ
      refine ⟨Finset.univ, Or.inl rfl, lt_of_le_of_ne hm hmn, fun B hBC hBm ↦ ?_⟩
      exfalso
      exact hne ⟨B, Finset.mem_filter.mpr ⟨(hmem_FC B).mpr hBC, hBm⟩⟩
  obtain ⟨A₀, hA₀_or, hA₀_lt, hA₀_sub⟩ := hA₀
  obtain ⟨B₀, hB₀_or, hB₀_gt, hB₀_sup⟩ := hB₀
  have hA₀B₀ : A₀ ⊆ B₀ := by
    rcases hA₀_or with rfl | hA₀C
    · exact Finset.empty_subset B₀
    · rcases hB₀_or with rfl | hB₀C
      · exact Finset.subset_univ A₀
      · have hne_ab : A₀ ≠ B₀ := by
          intro h
          rw [h] at hA₀_lt
          omega
        rcases hC.1 hA₀C hB₀C hne_ab with h1 | h2
        · exact h1
        · exfalso
          have := Finset.card_le_card h2
          omega
  have hdiff_pos : 0 < (B₀ \ A₀).card := by
    rw [Finset.card_sdiff_of_subset hA₀B₀]
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff] at hx
  let S : Finset X := insert x A₀
  have hS_card : S.card = A₀.card + 1 := Finset.card_insert_of_notMem hx.2
  have hS_chain : IsChain (· ⊆ ·) (insert S C) := by
    refine hC.1.insert fun Y hYC _ ↦ ?_
    rcases lt_or_gt_of_ne (hno Y hYC) with hlt | hgt
    · exact Or.inr ((hA₀_sub Y hYC hlt).trans (Finset.subset_insert x A₀))
    · refine Or.inl (Finset.insert_subset ?_ (hA₀B₀.trans (hB₀_sup Y hYC hgt)))
      exact hB₀_sup Y hYC hgt hx.1
  have hS_mem : S ∈ C := by
    have heq := hC.2 hS_chain (Set.subset_insert S C)
    rw [heq]
    exact Set.mem_insert S C
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hA₀_lt) with hSm | hS_lt
  · exact hno S hS_mem (hS_card.trans hSm)
  · have hS_sub : S ⊆ A₀ := hA₀_sub S hS_mem (hS_card ▸ hS_lt)
    have hcard_le : S.card ≤ A₀.card := Finset.card_le_card hS_sub
    omega

/-- Every maximal chain `C` in `(Finset X, ⊆)` is finite and has cardinality
`Fintype.card X + 1` (so `Finset X` is an even-sided split-chain of edge length
`Fintype.card X`). -/
theorem finset_maxChain_length {X : Type*} [Fintype X]
    {C : Set (Finset X)} (hC : IsMaxChain (· ⊆ ·) C) :
    C.Finite ∧ (Set.toFinite C).toFinset.card = Fintype.card X + 1 := by
  classical
  refine ⟨Set.toFinite C, ?_⟩
  let F_C : Finset (Finset X) := (Set.toFinite C).toFinset
  have hmem : ∀ A : Finset X, A ∈ F_C ↔ A ∈ C := fun A ↦ Set.Finite.mem_toFinset _
  have himg : F_C.image Finset.card = Finset.range (Fintype.card X + 1) := by
    ext m
    simp only [Finset.mem_image, hmem, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨A, _, rfl⟩
      exact Finset.card_le_univ A
    · intro hm
      exact exists_card_eq_of_isMaxChain hC hm
  have hinj : Set.InjOn Finset.card (F_C : Set (Finset X)) := by
    intro A hA B hB hcard
    have hAC : A ∈ C := (hmem A).mp hA
    have hBC : B ∈ C := (hmem B).mp hB
    by_cases heq : A = B
    · exact heq
    · rcases hC.1 hAC hBC heq with h1 | h2
      · exact Finset.eq_of_subset_of_card_le h1 hcard.ge
      · exact (Finset.eq_of_subset_of_card_le h2 hcard.le).symm
  calc
    F_C.card = (F_C.image Finset.card).card := (Finset.card_image_of_injOn hinj).symm
    _ = (Finset.range (Fintype.card X + 1)).card := by rw [himg]
    _ = Fintype.card X + 1 := Finset.card_range _

/-- Relative Divergence $\mathcal{D}(F \Vert G)\vert_{2^X}$ of grading functions `F` and `G` on
`Finset X` ordered by inclusion, defined as the infimum over all permutation-induced
maximal chains (Equation `(7)`). -/
@[expose]
noncomputable def powersetRelDiv {X : Type*} [Fintype X] [DecidableEq X]
    (F G : Finset X → ℝ) : ℝ :=
  sInf (Set.range fun e : Fin (Fintype.card X) ≃ X ↦ chainRelDiv F G (permChain e))

theorem powersetRelDiv_def {X : Type*} [Fintype X] [DecidableEq X]
    (F G : Finset X → ℝ) :
    powersetRelDiv F G =
      sInf (Set.range fun e : Fin (Fintype.card X) ≃ X ↦ chainRelDiv F G (permChain e)) :=
  rfl

/-- The natural subset-cardinality grading function $N(w) = |w|$ on `Finset X`. -/
@[expose]
def powersetCardGF {X : Type*} (w : Finset X) : ℝ :=
  (w.card : ℝ)

@[simp]
theorem powersetCardGF_apply {X : Type*} (w : Finset X) :
    powersetCardGF w = (w.card : ℝ) :=
  rfl

/-- The subset-cardinality function `powersetCardGF` is a grading function on `Finset X`. -/
theorem isGradingFunction_powersetCardGF (X : Type*) :
    IsGradingFunction (powersetCardGF : Finset X → ℝ) := by
  intro u v huv
  simp only [powersetCardGF_apply]
  exact Nat.cast_lt.mpr (Finset.card_lt_card huv)

/-- General Entropy $\mathcal{H}(F)\vert_{2^X} = \mathcal{D}(F \Vert N)\vert_{2^X}$ on
`Finset X` with respect to the natural cardinality grading function `powersetCardGF`. -/
@[expose]
noncomputable def powersetGeneralEntropy {X : Type*} [Fintype X] [DecidableEq X]
    (F : Finset X → ℝ) : ℝ :=
  powersetRelDiv F powersetCardGF

theorem powersetGeneralEntropy_def {X : Type*} [Fintype X] [DecidableEq X]
    (F : Finset X → ℝ) :
    powersetGeneralEntropy F = powersetRelDiv F powersetCardGF :=
  rfl

/-- Along any permutation chain, Relative Divergence from `powersetCardGF` equals
`chainGeneralEntropy`. -/
theorem chainRelDiv_powersetCardGF_permChain {X : Type*} [Fintype X] [DecidableEq X]
    (F : Finset X → ℝ) (e : Fin (Fintype.card X) ≃ X) :
    chainRelDiv F powersetCardGF (permChain e) = chainGeneralEntropy F (permChain e) := by
  simp only [chainRelDiv_def, chainGeneralEntropy_def, chainIncrement_apply,
    powersetCardGF_apply, permChain_card, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one, add_sub_cancel_left, div_one]

/-! ### Section 3.5: MRDP for subset-cardinality dependent grading functions -/

/-- The cardinality of `w : Finset X` viewed as an element of `Fin (Fintype.card X + 1)`. -/
@[expose]
def cardFin {X : Type*} [Fintype X] (w : Finset X) : Fin (Fintype.card X + 1) :=
  ⟨w.card, Nat.lt_succ_of_le (Finset.card_le_univ w)⟩

@[simp]
theorem cardFin_val {X : Type*} [Fintype X] (w : Finset X) :
    (cardFin w).val = w.card :=
  rfl

theorem cardFin_permChain {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin (Fintype.card X) ≃ X) (k : Fin (Fintype.card X + 1)) :
    cardFin (permChain e k) = k :=
  Fin.ext (permChain_card e k)

/-- For subset-cardinality dependent functions `F(w) = φ(|w|)` and `G(w) = ψ(|w|)`,
Relative Divergence along every permutation chain equals the single-chain Relative
Divergence `chainRelDiv φ ψ (RelEmbedding.refl (· ≤ ·))`. -/
theorem chainRelDiv_cardDependent_permChain {X : Type*} [Fintype X] [DecidableEq X]
    (φ ψ : Fin (Fintype.card X + 1) → ℝ) (e : Fin (Fintype.card X) ≃ X) :
    chainRelDiv (fun w : Finset X ↦ φ (cardFin w)) (fun w : Finset X ↦ ψ (cardFin w))
        (permChain e) =
      chainRelDiv φ ψ (RelEmbedding.refl (· ≤ ·)) := by
  simp only [chainRelDiv_def, chainIncrement_apply, cardFin_permChain, RelEmbedding.refl_apply]

/-- For subset-cardinality dependent functions `F(w) = φ(|w|)` and `G(w) = ψ(|w|)`,
`powersetRelDiv` collapses to the single-chain Relative Divergence on `Fin (n + 1)`. -/
theorem powersetRelDiv_cardDependent {X : Type*} [Fintype X] [DecidableEq X]
    (φ ψ : Fin (Fintype.card X + 1) → ℝ) :
    powersetRelDiv (fun w : Finset X ↦ φ (cardFin w)) (fun w : Finset X ↦ ψ (cardFin w)) =
      chainRelDiv φ ψ (RelEmbedding.refl (· ≤ ·)) := by
  rw [powersetRelDiv_def]
  have hrange :
      Set.range (fun e : Fin (Fintype.card X) ≃ X ↦
        chainRelDiv (fun w : Finset X ↦ φ (cardFin w)) (fun w : Finset X ↦ ψ (cardFin w))
          (permChain e)) =
        {chainRelDiv φ ψ (RelEmbedding.refl (· ≤ ·))} := by
    ext r
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, rfl⟩
      exact chainRelDiv_cardDependent_permChain φ ψ e
    · rintro rfl
      exact ⟨(Fintype.equivFin X).symm, chainRelDiv_cardDependent_permChain φ ψ _⟩
  rw [hrange, csInf_singleton]

/-- For a subset-cardinality dependent function `F(w) = φ(|w|)`, `powersetGeneralEntropy`
equals `chainGeneralEntropy φ (RelEmbedding.refl (· ≤ ·))`. -/
theorem powersetGeneralEntropy_cardDependent {X : Type*} [Fintype X] [DecidableEq X]
    (φ : Fin (Fintype.card X + 1) → ℝ) :
    powersetGeneralEntropy (fun w : Finset X ↦ φ (cardFin w)) =
      chainGeneralEntropy φ (RelEmbedding.refl (· ≤ ·)) := by
  have hcard :
      (powersetCardGF : Finset X → ℝ) =
        fun w : Finset X ↦ natChainGF (Fintype.card X) (cardFin w) := by
    ext w
    rfl
  rw [powersetGeneralEntropy_def, hcard, powersetRelDiv_cardDependent,
    chainRelDiv_natChainGF_refl]

private lemma chainGeneralEntropy_le_interval {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 < M)
    {φ : Fin (n + 1) → ℝ} (hφ : IsGradingFunction φ)
    (h0 : φ 0 = 0) (hlast : φ (Fin.last n) = M) :
    chainGeneralEntropy φ (RelEmbedding.refl (· ≤ ·)) ≤ M * Real.log n - M * Real.log M := by
  let p : Fin n → ℝ := fun k ↦ chainIncrement φ (RelEmbedding.refl (· ≤ ·)) k / M
  have hp_pos : ∀ k : Fin n, 0 < p k := fun k ↦
    div_pos (chainIncrement_pos hφ (RelEmbedding.refl (· ≤ ·)) k) hM
  have hp_nonneg : ∀ k : Fin n, 0 ≤ p k := fun k ↦ (hp_pos k).le
  have hp_sum : ∑ k : Fin n, p k = 1 := by
    simp only [p, div_eq_mul_inv, ← Finset.sum_mul, sum_chainIncrement,
      RelEmbedding.refl_apply, h0, hlast, sub_zero, mul_inv_cancel₀ hM.ne']
  have hterm : ∀ k : Fin n,
      chainIncrement φ (RelEmbedding.refl (· ≤ ·)) k *
          Real.log (chainIncrement φ (RelEmbedding.refl (· ≤ ·)) k) =
        M * (p k * Real.log (p k)) + (M * Real.log M) * p k := by
    intro k
    have hinc : chainIncrement φ (RelEmbedding.refl (· ≤ ·)) k = M * p k := by
      simp [p, mul_div_cancel₀ _ hM.ne']
    rw [hinc, Real.log_mul hM.ne' (hp_pos k).ne']
    ring
  have hent :
      chainGeneralEntropy φ (RelEmbedding.refl (· ≤ ·)) =
        M * (- ∑ k : Fin n, p k * Real.log (p k)) - M * Real.log M := by
    simp only [chainGeneralEntropy_def, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum,
      mul_one]
    ring
  rw [hent]
  have hsh := shannonEntropy_le_log hn hp_nonneg hp_sum
  nlinarith

private lemma chainGeneralEntropy_eq_interval_iff {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 < M)
    {φ : Fin (n + 1) → ℝ} (hφ : IsGradingFunction φ)
    (h0 : φ 0 = 0) (hlast : φ (Fin.last n) = M) :
    (chainGeneralEntropy φ (RelEmbedding.refl (· ≤ ·)) = M * Real.log n - M * Real.log M) ↔
      ∀ i : Fin (n + 1), φ i = M * (i : ℝ) / (n : ℝ) := by
  let p : Fin n → ℝ := fun k ↦ chainIncrement φ (RelEmbedding.refl (· ≤ ·)) k / M
  have hp_pos : ∀ k : Fin n, 0 < p k := fun k ↦
    div_pos (chainIncrement_pos hφ (RelEmbedding.refl (· ≤ ·)) k) hM
  have hp_nonneg : ∀ k : Fin n, 0 ≤ p k := fun k ↦ (hp_pos k).le
  have hp_sum : ∑ k : Fin n, p k = 1 := by
    simp only [p, div_eq_mul_inv, ← Finset.sum_mul, sum_chainIncrement,
      RelEmbedding.refl_apply, h0, hlast, sub_zero, mul_inv_cancel₀ hM.ne']
  have hterm : ∀ k : Fin n,
      chainIncrement φ (RelEmbedding.refl (· ≤ ·)) k *
          Real.log (chainIncrement φ (RelEmbedding.refl (· ≤ ·)) k) =
        M * (p k * Real.log (p k)) + (M * Real.log M) * p k := by
    intro k
    have hinc : chainIncrement φ (RelEmbedding.refl (· ≤ ·)) k = M * p k := by
      simp [p, mul_div_cancel₀ _ hM.ne']
    rw [hinc, Real.log_mul hM.ne' (hp_pos k).ne']
    ring
  have hent :
      chainGeneralEntropy φ (RelEmbedding.refl (· ≤ ·)) =
        M * (- ∑ k : Fin n, p k * Real.log (p k)) - M * Real.log M := by
    simp only [chainGeneralEntropy_def, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum,
      mul_one]
    ring
  rw [hent]
  have hsh_iff := shannonEntropy_eq_log_iff hn hp_nonneg hp_sum
  constructor
  · intro heq
    have hsh : - ∑ k : Fin n, p k * Real.log (p k) = Real.log n := by
      have hmul : M * (- ∑ k : Fin n, p k * Real.log (p k)) = M * Real.log n := by linarith
      exact mul_left_cancel₀ hM.ne' hmul
    have hunif := hsh_iff.mp hsh
    intro i
    rcases i with ⟨m, hm⟩
    induction m with
    | zero =>
      change φ 0 = M * ((0 : ℕ) : ℝ) / (n : ℝ)
      simp [h0]
    | succ m ih =>
      have hm' : m < n + 1 := Nat.lt_of_succ_lt hm
      have hk := hunif ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      simp only [p, chainIncrement_apply, RelEmbedding.refl_apply, div_eq_iff hM.ne'] at hk
      have hih := ih hm'
      have hsucc : φ ⟨m + 1, hm⟩ - φ ⟨m, hm'⟩ = M / (n : ℝ) := by
        simpa [one_div, div_eq_mul_inv, mul_comm] using hk
      have hcast : (((⟨m + 1, hm⟩ : Fin (n + 1)) : ℕ) : ℝ) = (m : ℝ) + 1 := by
        simp [Nat.cast_add]
      have hcast' : (((⟨m, hm'⟩ : Fin (n + 1)) : ℕ) : ℝ) = (m : ℝ) := rfl
      rw [hcast]
      rw [hcast'] at hih
      have hlin : M * ((m : ℝ) + 1) / (n : ℝ) = M * (m : ℝ) / (n : ℝ) + M / (n : ℝ) := by
        ring
      linarith
  · intro hlin
    have hunif : ∀ k : Fin n, p k = 1 / (n : ℝ) := by
      intro k
      have hk1 := hlin k.succ
      have hk0 := hlin k.castSucc
      simp only [p, chainIncrement_apply, RelEmbedding.refl_apply, hk1, hk0, Fin.val_succ,
        Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      field_simp [hM.ne', hn_pos.ne']
      ring
    rw [hsh_iff.mpr hunif]

/-- **Unconstrained MRDP on power sets for subset-cardinality dependent GFs**
(Section 3.5): for `n = Fintype.card X > 0` and `M > 0`, among all subset-cardinality
dependent grading functions `F(w) = φ(|w|)` with `F(∅) = 0` and `F(X) = M`,
`powersetGeneralEntropy F ≤ M * Real.log n - M * Real.log M`, with equality iff
`F(w) = M * |w| / n` for all `w : Finset X`. -/
theorem powerset_cardDependent_unconstrained_max {X : Type*} [Fintype X] [DecidableEq X]
    (hn : 0 < Fintype.card X) {M : ℝ} (hM : 0 < M)
    {φ : Fin (Fintype.card X + 1) → ℝ} (hφ : IsGradingFunction φ)
    (h0 : φ 0 = 0) (hlast : φ (Fin.last (Fintype.card X)) = M) :
    powersetGeneralEntropy (fun w : Finset X ↦ φ (cardFin w)) ≤
        M * Real.log (Fintype.card X) - M * Real.log M ∧
      ((powersetGeneralEntropy (fun w : Finset X ↦ φ (cardFin w)) =
          M * Real.log (Fintype.card X) - M * Real.log M) ↔
        ∀ w : Finset X,
          φ (cardFin w) = M * (w.card : ℝ) / (Fintype.card X : ℝ)) := by
  rw [powersetGeneralEntropy_cardDependent]
  refine ⟨chainGeneralEntropy_le_interval hn hM hφ h0 hlast, ?_⟩
  rw [chainGeneralEntropy_eq_interval_iff hn hM hφ h0 hlast]
  constructor
  · intro hall w
    exact hall (cardFin w)
  · intro hw i
    obtain ⟨w, _, hw_card⟩ :=
      Finset.exists_subset_card_eq
        (Nat.le_of_lt_succ i.isLt : i.val ≤ (Finset.univ : Finset X).card)
    have hi : cardFin w = i := Fin.ext hw_card
    have hres := hw w
    rw [hi, hw_card] at hres
    exact hres

private lemma sum_fin_sub_int {K : ℕ} (f : Fin (K + 1) → ℕ) :
    ∑ k : Fin K, ((f k.succ : ℤ) - (f k.castSucc : ℤ)) =
      (f (Fin.last K) : ℤ) - (f 0 : ℤ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have h0 : (0 : Fin (K + 2)) = (0 : Fin (K + 1)).castSucc := rfl
    have hlast : (Fin.last K).succ = Fin.last (K + 1) := rfl
    have hstep : ∀ k : Fin K, k.castSucc.succ = k.succ.castSucc := fun _ ↦ rfl
    simp only [hstep]
    rw [ih (fun i ↦ f i.castSucc), h0, hlast]
    ring

private noncomputable def knotBlockEquiv {K n : ℕ} (knots : Fin (K + 1) → ℕ)
    (hknots_mono : StrictMono knots) (hknots_zero : knots 0 = 0)
    (hknots_last : knots (Fin.last K) = n) :
    (k : Fin K) × Fin (knots k.succ - knots k.castSucc) ≃ Fin n := by
  refine Equiv.ofBijective
    (fun p ↦ ⟨knots p.1.castSucc + p.2.val, by
      have h1 : knots p.1.castSucc + p.2.val < knots p.1.succ := by
        have := p.2.isLt
        omega
      have h2 : knots p.1.succ ≤ knots (Fin.last K) := hknots_mono.monotone (Fin.le_last _)
      omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
    have hval : knots k₁.castSucc + j₁.val = knots k₂.castSucc + j₂.val :=
      congrArg Fin.val heq
    have hk : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exfalso
        have hle : k₁.succ ≤ k₂.castSucc :=
          Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
        have hmono : knots k₁.succ ≤ knots k₂.castSucc := hknots_mono.monotone hle
        have hj1 := j₁.isLt
        omega
      · rfl
      · exfalso
        have hle : k₂.succ ≤ k₁.castSucc :=
          Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
        have hmono : knots k₂.succ ≤ knots k₁.castSucc := hknots_mono.monotone hle
        have hj2 := j₂.isLt
        omega
    subst hk
    have hj : j₁ = j₂ := Fin.ext (by omega)
    rw [hj]
  · rw [Fintype.card_sigma, Fintype.card_fin]
    have hcast :
        ((∑ k : Fin K, Fintype.card (Fin (knots k.succ - knots k.castSucc)) : ℕ) : ℤ) =
          (n : ℤ) := by
      simp only [Fintype.card_fin, Nat.cast_sum]
      have hterm : ∀ k : Fin K,
          ((knots k.succ - knots k.castSucc : ℕ) : ℤ) =
            (knots k.succ : ℤ) - (knots k.castSucc : ℤ) := fun k ↦
        Nat.cast_sub (hknots_mono Fin.castSucc_lt_succ).le
      simp only [hterm, sum_fin_sub_int, hknots_zero, hknots_last, Nat.cast_zero, sub_zero]
    exact Nat.cast_injective hcast

/-- **Constrained piecewise-linear MRDP on power sets** (Section 3.5, Equation `(8)`):
when a subset-cardinality dependent grading function `F(w) = φ(|w|)` satisfies
prespecified knot values `φ(n_k) = M_k` for `0 = n_0 < n_1 < ... < n_K = n` and
`M_0 < M_1 < ... < M_K`, `powersetGeneralEntropy F` is bounded above by the sum of
block entropies and achieves equality if and only if `F(w) = a_k + b_k |w|` on each
interval `(n_{k-1}, n_k]` with `b_k = (M_k - M_{k-1}) / (n_k - n_{k-1})` and
`a_k = M_k - b_k n_k`. -/
theorem powerset_cardDependent_constrained_max {X : Type*} [Fintype X] [DecidableEq X]
    {K : ℕ} (knots : Fin (K + 1) → ℕ)
    (hknots_mono : StrictMono knots) (hknots_zero : knots 0 = 0)
    (hknots_last : knots (Fin.last K) = Fintype.card X)
    (vals : Fin (K + 1) → ℝ) (hvals_mono : StrictMono vals)
    {φ : Fin (Fintype.card X + 1) → ℝ} (hφ : IsGradingFunction φ)
    (hφ_knots : ∀ j : Fin (K + 1),
      φ ⟨knots j, Nat.lt_succ_of_le (hknots_last ▸ hknots_mono.monotone (Fin.le_last j))⟩ =
        vals j) :
    powersetGeneralEntropy (fun w : Finset X ↦ φ (cardFin w)) ≤
        ∑ k : Fin K, ((vals k.succ - vals k.castSucc) *
          Real.log ((knots k.succ - knots k.castSucc : ℕ) : ℝ) -
          (vals k.succ - vals k.castSucc) * Real.log (vals k.succ - vals k.castSucc)) ∧
      ((powersetGeneralEntropy (fun w : Finset X ↦ φ (cardFin w)) =
          ∑ k : Fin K, ((vals k.succ - vals k.castSucc) *
            Real.log ((knots k.succ - knots k.castSucc : ℕ) : ℝ) -
            (vals k.succ - vals k.castSucc) * Real.log (vals k.succ - vals k.castSucc))) ↔
        ∀ k : Fin K, ∀ w : Finset X,
          knots k.castSucc < w.card ∧ w.card ≤ knots k.succ →
            let b_k := (vals k.succ - vals k.castSucc) /
              ((knots k.succ - knots k.castSucc : ℕ) : ℝ)
            let a_k := vals k.succ - b_k * (knots k.succ : ℝ)
            φ (cardFin w) = a_k + b_k * (w.card : ℝ)) := by
  let eBlock := knotBlockEquiv knots hknots_mono hknots_zero hknots_last
  let blockPhi : (k : Fin K) → Fin (knots k.succ - knots k.castSucc + 1) → ℝ :=
    fun k j ↦
      φ ⟨knots k.castSucc + j.val, by
        have h0 : knots k.castSucc ≤ knots k.succ := (hknots_mono Fin.castSucc_lt_succ).le
        have h1 : knots k.castSucc + j.val ≤ knots k.succ := by
          have := j.isLt
          omega
        have h2 : knots k.succ ≤ Fintype.card X := by
          rw [← hknots_last]
          exact hknots_mono.monotone (Fin.le_last _)
        omega⟩ - vals k.castSucc
  have hblock_gf : ∀ k : Fin K, IsGradingFunction (blockPhi k) := by
    intro k j₁ j₂ hj
    simp only [blockPhi, sub_lt_sub_iff_right]
    exact hφ (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hj _))
  have hblock_zero : ∀ k : Fin K, blockPhi k 0 = 0 := by
    intro k
    have hk_eq :
        (⟨knots k.castSucc + 0, by
          have h1 : knots k.castSucc ≤ Fintype.card X := by
            rw [← hknots_last]
            exact hknots_mono.monotone (Fin.le_last _)
          omega⟩ : Fin (Fintype.card X + 1)) =
        ⟨knots k.castSucc,
          Nat.lt_succ_of_le (hknots_last ▸ hknots_mono.monotone (Fin.le_last _))⟩ :=
      Fin.ext (by simp)
    simp only [blockPhi, Fin.val_zero, hk_eq, hφ_knots, sub_self]
  have hblock_last : ∀ k : Fin K,
      blockPhi k (Fin.last (knots k.succ - knots k.castSucc)) = vals k.succ - vals k.castSucc := by
    intro k
    have hk_eq :
        (⟨knots k.castSucc + (Fin.last (knots k.succ - knots k.castSucc)).val, by
          have h1 : knots k.succ ≤ Fintype.card X := by
            rw [← hknots_last]
            exact hknots_mono.monotone (Fin.le_last _)
          have hle : knots k.castSucc ≤ knots k.succ := (hknots_mono Fin.castSucc_lt_succ).le
          have hlast := Fin.val_last (knots k.succ - knots k.castSucc)
          omega⟩ : Fin (Fintype.card X + 1)) =
        ⟨knots k.succ, Nat.lt_succ_of_le (hknots_last ▸ hknots_mono.monotone (Fin.le_last _))⟩ := by
      apply Fin.ext
      have hle : knots k.castSucc ≤ knots k.succ := (hknots_mono Fin.castSucc_lt_succ).le
      simp only [Fin.val_last]
      omega
    simp only [blockPhi, hk_eq, hφ_knots]
  have hdecomp :
      powersetGeneralEntropy (fun w : Finset X ↦ φ (cardFin w)) =
        ∑ k : Fin K, chainGeneralEntropy (blockPhi k) (RelEmbedding.refl (· ≤ ·)) := by
    rw [powersetGeneralEntropy_cardDependent, chainGeneralEntropy_def]
    rw [← Equiv.sum_comp eBlock, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [chainGeneralEntropy_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsucc : (eBlock ⟨k, j⟩).succ =
        ⟨knots k.castSucc + j.succ.val, by
          have hj := j.isLt
          have h2 : knots k.succ ≤ Fintype.card X := by
            rw [← hknots_last]
            exact hknots_mono.monotone (Fin.le_last _)
          omega⟩ :=
      Fin.ext (by simp [eBlock, knotBlockEquiv, Nat.add_assoc])
    have hcast : (eBlock ⟨k, j⟩).castSucc =
        ⟨knots k.castSucc + j.castSucc.val, by
          have hj := j.isLt
          have h2 : knots k.succ ≤ Fintype.card X := by
            rw [← hknots_last]
            exact hknots_mono.monotone (Fin.le_last _)
          omega⟩ :=
      Fin.ext (by simp [eBlock, knotBlockEquiv])
    simp only [chainIncrement_apply, RelEmbedding.refl_apply, hsucc, hcast, blockPhi,
      sub_sub_sub_cancel_right]
  have hdn_pos : ∀ k : Fin K, 0 < knots k.succ - knots k.castSucc := fun k ↦
    Nat.sub_pos_of_lt (hknots_mono Fin.castSucc_lt_succ)
  have hdM_pos : ∀ k : Fin K, 0 < vals k.succ - vals k.castSucc := fun k ↦
    sub_pos.mpr (hvals_mono Fin.castSucc_lt_succ)
  have hle_each : ∀ k : Fin K,
      chainGeneralEntropy (blockPhi k) (RelEmbedding.refl (· ≤ ·)) ≤
        (vals k.succ - vals k.castSucc) *
          Real.log ((knots k.succ - knots k.castSucc : ℕ) : ℝ) -
          (vals k.succ - vals k.castSucc) * Real.log (vals k.succ - vals k.castSucc) := fun k ↦
    chainGeneralEntropy_le_interval (hdn_pos k) (hdM_pos k) (hblock_gf k)
      (hblock_zero k) (hblock_last k)
  rw [hdecomp]
  refine ⟨Finset.sum_le_sum fun k _ ↦ hle_each k, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le fun k _ ↦ hle_each k]
  simp only [Finset.mem_univ, forall_true_left]
  have heq_each : ∀ k : Fin K,
      (chainGeneralEntropy (blockPhi k) (RelEmbedding.refl (· ≤ ·)) =
        (vals k.succ - vals k.castSucc) *
          Real.log ((knots k.succ - knots k.castSucc : ℕ) : ℝ) -
          (vals k.succ - vals k.castSucc) * Real.log (vals k.succ - vals k.castSucc)) ↔
      ∀ w : Finset X, knots k.castSucc < w.card ∧ w.card ≤ knots k.succ →
        let b_k := (vals k.succ - vals k.castSucc) /
          ((knots k.succ - knots k.castSucc : ℕ) : ℝ)
        let a_k := vals k.succ - b_k * (knots k.succ : ℝ)
        φ (cardFin w) = a_k + b_k * (w.card : ℝ) := by
    intro k
    rw [chainGeneralEntropy_eq_interval_iff (hdn_pos k) (hdM_pos k) (hblock_gf k)
      (hblock_zero k) (hblock_last k)]
    have hdn_ne : ((knots k.succ - knots k.castSucc : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (hdn_pos k)).ne'
    have hkn_le : knots k.castSucc ≤ knots k.succ := (hknots_mono Fin.castSucc_lt_succ).le
    have hdn_cast :
        ((knots k.succ - knots k.castSucc : ℕ) : ℝ) =
          (knots k.succ : ℝ) - (knots k.castSucc : ℝ) :=
      Nat.cast_sub hkn_le
    have hd_sub : (knots k.succ : ℝ) - (knots k.castSucc : ℝ) ≠ 0 := hdn_cast ▸ hdn_ne
    constructor
    · intro hlin w ⟨hw_lo, hw_hi⟩
      let j : Fin (knots k.succ - knots k.castSucc + 1) :=
        ⟨w.card - knots k.castSucc, by omega⟩
      have hj := hlin j
      have hfin :
          (⟨knots k.castSucc + j.val, by
            have : knots k.castSucc + j.val ≤ knots k.succ := by
              have := j.isLt
              omega
            have : knots k.succ ≤ Fintype.card X := by
              rw [← hknots_last]
              exact hknots_mono.monotone (Fin.le_last _)
            omega⟩ : Fin (Fintype.card X + 1)) = cardFin w := by
        apply Fin.ext
        simp only [j, cardFin_val]
        omega
      simp only [blockPhi, hfin, sub_eq_iff_eq_add] at hj
      have hj_cast : ((j : ℕ) : ℝ) = (w.card : ℝ) - (knots k.castSucc : ℝ) := by
        simp only [j]
        exact Nat.cast_sub hw_lo.le
      rw [hj, hj_cast, hdn_cast]
      dsimp only
      field_simp [hd_sub]
      ring
    · intro hw j
      have hcard_le : knots k.castSucc + j.val ≤ (Finset.univ : Finset X).card := by
        rw [Finset.card_univ, ← hknots_last]
        have h1 : knots k.castSucc + j.val ≤ knots k.succ := by
          have := j.isLt
          omega
        exact h1.trans (hknots_mono.monotone (Fin.le_last _))
      obtain ⟨w, _, hw_card⟩ := Finset.exists_subset_card_eq hcard_le
      by_cases hj0 : j.val = 0
      · have hj_eq : j = 0 := Fin.ext hj0
        rw [hj_eq, hblock_zero k]
        simp
      · have hw_int : knots k.castSucc < w.card ∧ w.card ≤ knots k.succ := by
          have := j.isLt
          omega
        have hres := hw w hw_int
        have hfin :
            cardFin w =
              ⟨knots k.castSucc + j.val, by
                have : knots k.castSucc + j.val ≤ knots k.succ := by
                  have := j.isLt
                  omega
                have : knots k.succ ≤ Fintype.card X := by
                  rw [← hknots_last]
                  exact hknots_mono.monotone (Fin.le_last _)
                omega⟩ :=
          Fin.ext hw_card
        simp only [blockPhi, ← hfin, hres, hw_card, Nat.cast_add, hdn_cast]
        field_simp [hd_sub]
        ring
  exact ⟨fun h k ↦ (heq_each k).mp (h k), fun h k ↦ (heq_each k).mpr (h k)⟩

/-! ### Section 3.6: Partition-induced Grading Functions and Group-Testing -/

/-- The partition-induced grading function $F(v) = \sum_{s \in v} f(s)$ on `Finset S`. -/
@[expose]
def partitionInducedGF {S : Type*} (f : S → ℝ) (v : Finset S) : ℝ :=
  ∑ s ∈ v, f s

@[simp]
theorem partitionInducedGF_apply {S : Type*} (f : S → ℝ) (v : Finset S) :
    partitionInducedGF f v = ∑ s ∈ v, f s :=
  rfl

/-- If `f` is strictly positive on `S`, then `partitionInducedGF f` is a grading function
on `Finset S`. -/
theorem isGradingFunction_partitionInducedGF {S : Type*} {f : S → ℝ}
    (hf : ∀ s : S, 0 < f s) :
    IsGradingFunction (partitionInducedGF f) := by
  classical
  intro u v huv
  simp only [partitionInducedGF_apply]
  have hsub : u ⊆ v := huv.le
  have hsdiff_ne : (v \ u).Nonempty := Finset.sdiff_nonempty.mpr (not_le_of_gt huv)
  rw [← Finset.sum_sdiff hsub]
  linarith [Finset.sum_pos (fun s _ ↦ hf s) hsdiff_ne]

/-- Along any permutation chain `permChain e` on `Finset S`, Relative Divergence of
partition-induced functions equals $-\sum_{s \in S} f(s) \ln(f(s) / g(s))$. -/
theorem chainRelDiv_partitionInducedGF_permChain {S : Type*} [Fintype S] [DecidableEq S]
    (f g : S → ℝ) (e : Fin (Fintype.card S) ≃ S) :
    chainRelDiv (partitionInducedGF f) (partitionInducedGF g) (permChain e) =
      - ∑ s : S, f s * Real.log (f s / g s) := by
  have hinc : ∀ (h : S → ℝ) (k : Fin (Fintype.card S)),
      chainIncrement (partitionInducedGF h) (permChain e) k = h (e k) := by
    intro h k
    have hsub : permChain e k.castSucc ⊆ permChain e k.succ :=
      (permChain e).monotone Fin.castSucc_lt_succ.le
    simp only [chainIncrement_apply, partitionInducedGF_apply]
    rw [← Finset.sum_sdiff hsub, permChain_sdiff, Finset.sum_singleton]
    ring
  simp only [chainRelDiv_def, hinc]
  rw [Equiv.sum_comp e (fun s ↦ f s * Real.log (f s / g s))]

/-- **Partition-induced Relative Divergence** (Section 3.6, Equation `(9)`):
$\mathcal{D}(F \Vert G)\vert_{2^S} = -\sum_{s \in S} f(s) \ln(f(s) / g(s))$. -/
theorem powersetRelDiv_partitionInducedGF {S : Type*} [Fintype S] [DecidableEq S]
    (f g : S → ℝ) :
    powersetRelDiv (partitionInducedGF f) (partitionInducedGF g) =
      - ∑ s : S, f s * Real.log (f s / g s) := by
  rw [powersetRelDiv_def]
  have hrange :
      Set.range (fun e : Fin (Fintype.card S) ≃ S ↦
        chainRelDiv (partitionInducedGF f) (partitionInducedGF g) (permChain e)) =
        {- ∑ s : S, f s * Real.log (f s / g s)} := by
    ext r
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, rfl⟩
      exact chainRelDiv_partitionInducedGF_permChain f g e
    · rintro rfl
      exact ⟨(Fintype.equivFin S).symm, chainRelDiv_partitionInducedGF_permChain f g _⟩
  rw [hrange, csInf_singleton]

/-- **Partition Entropy** (Section 3.6, Equation `(10)`): when `g ≡ 1`,
`partitionInducedGF g = powersetCardGF`, so General Entropy equals
$-\sum_{s \in S} f(s) \ln f(s)$. -/
theorem powersetGeneralEntropy_partitionInducedGF {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → ℝ) :
    powersetGeneralEntropy (partitionInducedGF f) =
      - ∑ s : S, f s * Real.log (f s) := by
  have hcard : (powersetCardGF : Finset S → ℝ) = partitionInducedGF (fun _ : S ↦ (1 : ℝ)) := by
    ext v
    simp [powersetCardGF_apply, partitionInducedGF_apply]
  rw [powersetGeneralEntropy_def, hcard, powersetRelDiv_partitionInducedGF]
  simp only [div_one]

/-- **Sinai's Partition Entropy**: when `part : S → Finset X` is a partition of
`Finset.univ : Finset X` and `p : X → ℝ` is a probability distribution, the General
Entropy of the induced block-probability GF equals
$-\sum_{s \in S} (\sum_{x \in \mathrm{part}(s)} p(x)) \ln (\sum_{x \in \mathrm{part}(s)} p(x))$,
and the block probabilities sum to `1`. -/
theorem sinai_partitionEntropy_eq {X S : Type*} [Fintype X] [DecidableEq X]
    [Fintype S] [DecidableEq S]
    (part : S → Finset X) (hdisj : Pairwise fun i j ↦ Disjoint (part i) (part j))
    (hcover : Finset.univ.biUnion part = Finset.univ)
    {p : X → ℝ} (hp_nonneg : ∀ x : X, 0 ≤ p x) (hp_sum : ∑ x : X, p x = 1) :
    let f : S → ℝ := fun s ↦ ∑ x ∈ part s, p x
    (∀ s : S, 0 ≤ f s) ∧ (∑ s : S, f s = 1) ∧
      powersetGeneralEntropy (partitionInducedGF f) =
        - ∑ s : S, (∑ x ∈ part s, p x) * Real.log (∑ x ∈ part s, p x) := by
  intro f
  refine ⟨fun s ↦ Finset.sum_nonneg fun x _ ↦ hp_nonneg x, ?_, ?_⟩
  · calc
      ∑ s : S, f s = ∑ x ∈ Finset.univ.biUnion part, p x :=
        (Finset.sum_biUnion fun i _ j _ hij ↦ hdisj hij).symm
      _ = ∑ x : X, p x := by rw [hcover]
      _ = 1 := hp_sum
  · exact powersetGeneralEntropy_partitionInducedGF f

/-- On the singleton partition `x ↦ {x}`, `powersetRelDiv` and `powersetGeneralEntropy`
of `partitionInducedGF` recover classical Kullback-Leibler relative entropy and Shannon
entropy on `X`. -/
theorem powersetRelDiv_singletonPartition {X : Type*} [Fintype X] [DecidableEq X]
    (p q : X → ℝ) :
    powersetRelDiv (partitionInducedGF p) (partitionInducedGF q) =
      - ∑ x : X, p x * Real.log (p x / q x) :=
  powersetRelDiv_partitionInducedGF p q

/-- **Group-testing Stage 1 least-presuming null cost** (Section 3.6): for a population
`X` of size `N > 0` and maximum budgeted cost `M > 0`, among all subset-cardinality
dependent grading functions `G(w) = φ(|w|)` with `G(∅) = 0` and `G(X) = M`,
`powersetGeneralEntropy G` is uniquely maximized by the linear cost `G(w) = M * |w| / N`. -/
theorem groupTesting_stage1_nullCost {X : Type*} [Fintype X] [DecidableEq X]
    (hN : 0 < Fintype.card X) {M : ℝ} (hM : 0 < M)
    {φ : Fin (Fintype.card X + 1) → ℝ} (hφ : IsGradingFunction φ)
    (h0 : φ 0 = 0) (hlast : φ (Fin.last (Fintype.card X)) = M) :
    powersetGeneralEntropy (fun w : Finset X ↦ φ (cardFin w)) ≤
        M * Real.log (Fintype.card X) - M * Real.log M ∧
      ((powersetGeneralEntropy (fun w : Finset X ↦ φ (cardFin w)) =
          M * Real.log (Fintype.card X) - M * Real.log M) ↔
        ∀ w : Finset X,
          φ (cardFin w) = M * (w.card : ℝ) / (Fintype.card X : ℝ)) :=
  powerset_cardDependent_unconstrained_max hN hM hφ h0 hlast

/-- **Group-testing partition cost update consistency** (Section 3.6): given a partition
`part : S → Finset X` into nonempty subpopulation test groups, any grading function
`G : Finset X → ℝ` with `0 ≤ G ∅` induces strictly positive subpopulation costs
`g(s) = G(part s)`, making `partitionInducedGF g` a grading function on `Finset S` whose
Relative Divergence from any positive updated group-cost GF `partitionInducedGF f` equals
$-\sum_{s \in S} f(s) \ln(f(s) / G(\mathrm{part}(s)))$. -/
theorem groupTesting_partition_cost_rd {X S : Type*} [Fintype S] [DecidableEq S]
    (part : S → Finset X) (hne : ∀ s : S, (part s).Nonempty)
    {G : Finset X → ℝ} (hG : IsGradingFunction G) (hG0 : 0 ≤ G ∅)
    {f : S → ℝ} (hf : ∀ s : S, 0 < f s) :
    (∀ s : S, 0 < G (part s)) ∧
      IsGradingFunction (partitionInducedGF f) ∧
      IsGradingFunction (partitionInducedGF (fun s : S ↦ G (part s))) ∧
      powersetRelDiv (partitionInducedGF f) (partitionInducedGF (fun s : S ↦ G (part s))) =
        - ∑ s : S, f s * Real.log (f s / G (part s)) := by
  have hg_pos : ∀ s : S, 0 < G (part s) := by
    intro s
    have hsub : (∅ : Finset X) ⊂ part s := Finset.empty_ssubset.mpr (hne s)
    linarith [hG hsub]
  refine ⟨hg_pos, isGradingFunction_partitionInducedGF hf,
    isGradingFunction_partitionInducedGF hg_pos, ?_⟩
  exact powersetRelDiv_partitionInducedGF f (fun s ↦ G (part s))

end

end Papers.arxiv_2510_04314
