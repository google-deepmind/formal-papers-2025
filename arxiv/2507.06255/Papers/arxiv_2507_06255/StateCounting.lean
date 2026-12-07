module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravabati Chingangbam, "On the statistical
   nature of Betti numbers and Euler characteristic of smooth random fields", arXiv:2507.06255,
   https://arxiv.org/abs/2507.06255v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Combinatorial State Counting for 2D Excursion-Set Basis Representations

This module formalizes Section 4C of Pravabati Chingangbam, *On the statistical
nature of Betti numbers and Euler characteristic of smooth random fields* (`arXiv:2507.06255v1`),
analyzing the number `N_ψ(n₀, n₁)` of non-negative integer multiplicity vectors
`ψ = (m₀, m₁, ..., m_{n₁})` whose 2D Betti numbers satisfy
`b₀(ψ) = ∑_{j=0}^{n₁} m_j = n₀` and `b₁(ψ) = ∑_{j=0}^{n₁} j * m_j = n₁`.

## Main declarations

* `Papers.arxiv_2507_06255.BasisState2D`: structure representing a 2D basis multiplicity vector
  `m : Fin (n₁ + 1) → ℕ` with `∑ j, m j = n₀` and `∑ j, j * m j = n₁`.
* `Papers.arxiv_2507_06255.stateCount2D`: the exact state count
  `N_ψ(n₀, n₁) = Fintype.card (BasisState2D n₀ n₁)`.
* `Papers.arxiv_2507_06255.basisState2DEquivPartition`: explicit bijection between
  `BasisState2D n₀ n₁` and integer partitions `λ : Nat.Partition n₁` with at most `n₀` parts
  (`λ.parts.card ≤ n₀`).
* `Papers.arxiv_2507_06255.stateCount2D_eq_card_partition_le`: exact formula
  `N_ψ(n₀, n₁) = #{λ : Nat.Partition n₁ | λ.parts.card ≤ n₀}`.
* `Papers.arxiv_2507_06255.stateCount2D_eq_card_partition_of_le`: proof that for `n₁ ≤ n₀`
  (covering both `b₀ = b₁ = n` and `b₀ > b₁`), `N_ψ(n₀, n₁) = Fintype.card (Nat.Partition n₁)`
  depends only on `n₁` and not on `n₀`.
* `Papers.arxiv_2507_06255.stateCount2D_eq_sum_card_partition_eq`: stratification by the number
  `k = n₀ - m₀ ∈ {0, ..., min n₀ n₁}` of multiply-connected components.
* `Papers.arxiv_2507_06255.stateCount2D_diag_values`: exact diagonal evaluations
  `N_ψ(n, n) = n` for `n ∈ {1, 2, 3}` and `N_ψ(4, 4) = 5`.
* `Papers.arxiv_2507_06255.starsAndBarsCount_eq_card_composition_le`: exact identification of the
  stars-and-bars sum `∑_{k=1}^{min n₀ n₁} (n₁ - 1).choose (k - 1)` with ordered compositions
  `γ : Composition n₁` of length `γ.length ≤ n₀`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2507.06255v1`, Section 4C, lines 730–796):

* Definition of state `ψ` and count `N_ψ`: `BasisState2D`, `stateCount2D`.
* Case 1 (`b₀ = b₁ = n`, Table 2): `stateCount2D_diag_values`.
* Case 2 (`b₀ > b₁`, independence of `n₀`):
  `stateCount2D_eq_card_partition_of_le`, `starsAndBarsCount_eq_card_composition_le`.
* Case 3 (`b₀ < b₁`, truncation at `n₀`):
  `stateCount2D_eq_sum_card_partition_eq`, `starsAndBarsCount_eq_card_composition_le`.

## Formalization Notes

In Section 4C, the paper omits the state
`(m₀, m₁, m₂, m₃, m₄) = (2, 0, 2, 0, 0)` at `n = 4` in Table 2 (giving
`N_ψ(4, 4) = 5` rather than `4`) and counts ordered compositions
`∑_{k=1}^{min(n₀, n₁)} C(n₁ - 1, k - 1)` rather than unordered integer partitions
`∑_{k=1}^{min(n₀, n₁)} p_k(n₁)` in the Case 2 and Case 3 formulas (lines 783, 792). See
`Papers.arxiv_2507_06255.ErrataCounterexamples` and `README.md#formalization-notes`.
-/

public section

open Finset Multiset

namespace Papers.arxiv_2507_06255

/-! ### 2D basis states and their exact partition equivalence -/

/-- A 2D topological-basis state `ψ = (m₀, m₁, ..., m_{n₁})` realizing Betti numbers `(b₀, b₁) =
(n₀, n₁)`: each `m j` counts the number of connected components with `j` holes, satisfying
`∑_{j=0}^{n₁} m_j = n₀` and `∑_{j=0}^{n₁} j * m_j = n₁`. Any component with `j > n₁` holes would
force `b₁ > n₁`, so truncating at `j ≤ n₁` loses no states. -/
@[ext]
structure BasisState2D (n₀ n₁ : ℕ) where
  /-- Multiplicity vector `(m₀, m₁, ..., m_{n₁})` of 2D topological basis elements `Q_j`. -/
  mult : Fin (n₁ + 1) → ℕ
  /-- Total number of connected components `b₀ = ∑_j m_j = n₀`. -/
  sum_mult : ∑ j : Fin (n₁ + 1), mult j = n₀
  /-- Total number of 1-dimensional holes `b₁ = ∑_j j * m_j = n₁`. -/
  sum_weighted : ∑ j : Fin (n₁ + 1), (j : ℕ) * mult j = n₁

instance (n₀ n₁ : ℕ) : DecidableEq (BasisState2D n₀ n₁) := fun a b ↦
  if h : a.mult = b.mult then isTrue (BasisState2D.ext h)
  else isFalse (fun hab ↦ h (congrArg BasisState2D.mult hab))

noncomputable instance (n₀ n₁ : ℕ) : Fintype (BasisState2D n₀ n₁) :=
  Fintype.ofInjective
    (fun ψ : BasisState2D n₀ n₁ ↦
      (⟨ψ.mult, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Iic.mpr <| by
        calc
          ψ.mult j ≤ ∑ i : Fin (n₁ + 1), ψ.mult i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          _ = n₀ := ψ.sum_mult⟩ :
        {m : Fin (n₁ + 1) → ℕ // m ∈ Fintype.piFinset fun _ : Fin (n₁ + 1) ↦ Finset.Iic n₀}))
    (fun _ _ hab ↦ BasisState2D.ext (congrArg Subtype.val hab))

/-- The exact number `N_ψ(n₀, n₁)` of 2D basis states `ψ` with `(b₀, b₁) = (n₀, n₁)`. -/
@[expose] noncomputable def stateCount2D (n₀ n₁ : ℕ) : ℕ :=
  Fintype.card (BasisState2D n₀ n₁)

/-- Definitional unfolding of `stateCount2D`. -/
theorem stateCount2D_def (n₀ n₁ : ℕ) :
    stateCount2D n₀ n₁ = Fintype.card (BasisState2D n₀ n₁) :=
  rfl

/-- Positive hole-count multiset extracted from a 2D basis state `ψ`. -/
def BasisState2D.parts {n₀ n₁ : ℕ} (ψ : BasisState2D n₀ n₁) : Multiset ℕ :=
  ∑ i : Fin n₁, Multiset.replicate (ψ.mult i.succ) (i + 1 : ℕ)

/-- Definitional unfolding of `BasisState2D.parts`. -/
theorem BasisState2D.parts_def {n₀ n₁ : ℕ} (ψ : BasisState2D n₀ n₁) :
    ψ.parts = ∑ i : Fin n₁, Multiset.replicate (ψ.mult i.succ) (i + 1 : ℕ) := by
  rfl

private lemma mem_stateParts_iff {n₀ n₁ : ℕ} (ψ : BasisState2D n₀ n₁) (x : ℕ) :
    x ∈ ψ.parts ↔ ∃ (i : Fin n₁), (i + 1 : ℕ) = x ∧ 0 < ψ.mult i.succ := by
  simp only [BasisState2D.parts, Multiset.mem_sum, Finset.mem_univ, true_and,
    Multiset.mem_replicate]
  exact ⟨fun ⟨i, hne, heq⟩ ↦ ⟨i, heq.symm, Nat.pos_of_ne_zero hne⟩,
    fun ⟨i, heq, hpos⟩ ↦ ⟨i, Nat.ne_of_gt hpos, heq.symm⟩⟩

private lemma count_stateParts_succ {n₀ n₁ : ℕ} (ψ : BasisState2D n₀ n₁) (i : Fin n₁) :
    ψ.parts.count (i + 1 : ℕ) = ψ.mult i.succ := by
  simp only [BasisState2D.parts, Multiset.count_sum']
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    rw [Multiset.count_replicate, ite_eq_right_iff]
    intro heq
    exact False.elim (hne (Fin.ext (by omega)))
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i))

private lemma card_stateParts {n₀ n₁ : ℕ} (ψ : BasisState2D n₀ n₁) :
    ψ.parts.card = n₀ - ψ.mult 0 := by
  have hsum : ∑ i : Fin n₁, ψ.mult i.succ = n₀ - ψ.mult 0 := by
    have h0 := ψ.sum_mult
    rw [Fin.sum_univ_succ] at h0
    omega
  calc
    ψ.parts.card = ∑ i : Fin n₁, ψ.mult i.succ := by
      simp [BasisState2D.parts]
    _ = n₀ - ψ.mult 0 := hsum

private lemma sum_stateParts {n₀ n₁ : ℕ} (ψ : BasisState2D n₀ n₁) :
    ψ.parts.sum = n₁ := by
  have h0 := ψ.sum_weighted
  rw [Fin.sum_univ_succ, Fin.val_zero, zero_mul, zero_add] at h0
  calc
    ψ.parts.sum = ∑ i : Fin n₁, ψ.mult i.succ * (i + 1 : ℕ) := by
      simp [BasisState2D.parts, Multiset.sum_sum]
    _ = ∑ i : Fin n₁, ((i.succ : ℕ) * ψ.mult i.succ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Nat.mul_comm]
    _ = n₁ := h0

private lemma sum_partition_count_succ {n₁ : ℕ} (lam : Nat.Partition n₁) :
    ∑ i : Fin n₁, lam.parts.count (i + 1 : ℕ) = lam.parts.card := by
  let f : Fin n₁ → ℕ := fun i ↦ (i : ℕ) + 1
  have hsub : lam.parts.toFinset ⊆ Finset.image f Finset.univ := by
    intro x hx
    rw [Multiset.mem_toFinset] at hx
    have hpos := lam.parts_pos hx
    have hle := lam.le_of_mem_parts hx
    rw [Finset.mem_image]
    refine ⟨⟨x - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp [f]
    omega
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin n₁)),
      ∀ b ∈ (Finset.univ : Finset (Fin n₁)), f a = f b → a = b := by
    intro a _ b _ hab
    dsimp [f] at hab
    exact Fin.ext (by omega)
  change ∑ i : Fin n₁, (fun x ↦ lam.parts.count x) (f i) = lam.parts.card
  rw [← Finset.sum_image (s := Finset.univ) (f := fun x ↦ lam.parts.count x) hinj,
    ← Finset.sum_subset hsub (fun x _ hx ↦ Multiset.count_eq_zero.mpr (by simpa using hx)),
    Multiset.toFinset_sum_count_eq]

private lemma sum_weighted_partition_count_succ {n₁ : ℕ} (lam : Nat.Partition n₁) :
    ∑ i : Fin n₁, ((i.succ : ℕ) * lam.parts.count (i + 1 : ℕ)) = n₁ := by
  let f : Fin n₁ → ℕ := fun i ↦ (i : ℕ) + 1
  have hsub : lam.parts.toFinset ⊆ Finset.image f Finset.univ := by
    intro x hx
    rw [Multiset.mem_toFinset] at hx
    have hpos := lam.parts_pos hx
    have hle := lam.le_of_mem_parts hx
    rw [Finset.mem_image]
    refine ⟨⟨x - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp [f]
    omega
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin n₁)),
      ∀ b ∈ (Finset.univ : Finset (Fin n₁)), f a = f b → a = b := by
    intro a _ b _ hab
    dsimp [f] at hab
    exact Fin.ext (by omega)
  have hrew : ∑ i : Fin n₁, ((i.succ : ℕ) * lam.parts.count (i + 1 : ℕ)) =
      ∑ i : Fin n₁, (fun x ↦ x * lam.parts.count x) (f i) :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hrew, ← Finset.sum_image (s := Finset.univ) (f := fun x ↦ x * lam.parts.count x) hinj,
    ← Finset.sum_subset hsub (fun x _ hx ↦ by
      simp [Multiset.count_eq_zero.mpr (by simpa using hx)])]
  have hparts : ∑ x ∈ lam.parts.toFinset, x * lam.parts.count x = lam.parts.sum := by
    have hns := congrArg Multiset.sum (Multiset.toFinset_sum_count_nsmul_eq lam.parts)
    simp only [Multiset.sum_sum, Multiset.sum_nsmul, Multiset.sum_singleton, smul_eq_mul] at hns
    rw [← hns]
    refine Finset.sum_congr rfl fun x _ ↦ mul_comm x _
  rw [hparts, lam.parts_sum]

/-- **Canonical bijection with bounded-length integer partitions**: 2D topological-basis states
`ψ = (m₀, m₁, ..., m_{n₁})` with `(b₀, b₁) = (n₀, n₁)` are in explicit bijection with integer
partitions `λ` of `n₁` having at most `n₀` parts (`λ.parts.card ≤ n₀`). Each positive part of `λ`
records the hole count `j ≥ 1` of a multiply-connected component, while `m₀ = n₀ - λ.parts.card`
counts the simply connected components `Q₀`. -/
def basisState2DEquivPartition (n₀ n₁ : ℕ) :
    BasisState2D n₀ n₁ ≃ {lam : Nat.Partition n₁ // lam.parts.card ≤ n₀} where
  toFun ψ :=
    ⟨{ parts := ψ.parts
       parts_pos := fun hi ↦ by
         obtain ⟨i, rfl, _⟩ := (mem_stateParts_iff ψ _).mp hi
         exact Nat.succ_pos _
       parts_sum := by exact sum_stateParts ψ },
     by
       dsimp
       rw [card_stateParts]
       exact Nat.sub_le n₀ _⟩
  invFun lam :=
    { mult := fun j ↦
        if (j : ℕ) = 0 then n₀ - lam.1.parts.card else lam.1.parts.count (j : ℕ)
      sum_mult := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
        rw [sum_partition_count_succ lam.1]
        exact Nat.sub_add_cancel lam.2
      sum_weighted := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
        exact sum_weighted_partition_count_succ lam.1 }
  left_inv ψ := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, ↓reduceIte, card_stateParts]
      have hm0 : ψ.mult 0 ≤ n₀ := by
        calc
          ψ.mult 0 ≤ ∑ i : Fin (n₁ + 1), ψ.mult i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
          _ = n₀ := ψ.sum_mult
      exact Nat.sub_sub_self hm0
    · intro i
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      exact count_stateParts_succ ψ i
  right_inv lam := by
    apply Subtype.ext
    apply Nat.Partition.ext
    ext x
    let ψ : BasisState2D n₀ n₁ :=
      { mult := fun j ↦
          if (j : ℕ) = 0 then n₀ - lam.1.parts.card else lam.1.parts.count (j : ℕ)
        sum_mult := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
          rw [sum_partition_count_succ lam.1]
          exact Nat.sub_add_cancel lam.2
        sum_weighted := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
          exact sum_weighted_partition_count_succ lam.1 }
    change ψ.parts.count x = lam.1.parts.count x
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : (0 : ℕ) ∉ ψ.parts := by
        rw [mem_stateParts_iff]
        rintro ⟨i, heq, _⟩
        omega
      rw [Multiset.count_eq_zero.mpr h0]
      exact (Multiset.count_eq_zero.mpr fun hmem ↦ Nat.ne_of_gt (lam.1.parts_pos hmem) rfl).symm
    · by_cases hxn : x ≤ n₁
      · let i : Fin n₁ := ⟨x - 1, by omega⟩
        have hxi : (i + 1 : ℕ) = x := by dsimp [i]; omega
        rw [← hxi, count_stateParts_succ]
        simp [ψ, i, hxi, hx0]
      · have hnot : x ∉ ψ.parts := by
          rw [mem_stateParts_iff]
          rintro ⟨i, heq, _⟩
          omega
        rw [Multiset.count_eq_zero.mpr hnot]
        exact (Multiset.count_eq_zero.mpr fun hmem ↦ hxn (lam.1.le_of_mem_parts hmem)).symm

/-- The forward map of `basisState2DEquivPartition` sends a state `ψ` to the partition with parts
`ψ.parts`. -/
theorem basisState2DEquivPartition_apply {n₀ n₁ : ℕ} (ψ : BasisState2D n₀ n₁) :
    (basisState2DEquivPartition n₀ n₁ ψ).1.parts = ψ.parts := by
  rfl

/-- The inverse map of `basisState2DEquivPartition` reconstructs multiplicities from a partition
`lam`. -/
theorem basisState2DEquivPartition_symm_apply {n₀ n₁ : ℕ}
    (lam : {lam : Nat.Partition n₁ // lam.parts.card ≤ n₀}) (j : Fin (n₁ + 1)) :
    ((basisState2DEquivPartition n₀ n₁).symm lam).mult j =
      if (j : ℕ) = 0 then n₀ - lam.1.parts.card else lam.1.parts.count (j : ℕ) := by
  rfl

/-! ### Exact state-counting formulas and special cases -/

/-- **Exact state count formula**: for all `(n₀, n₁) ∈ ℕ × ℕ`, `N_ψ(n₀, n₁)` equals the number of
integer partitions of `n₁` into at most `n₀` parts. -/
theorem stateCount2D_eq_card_partition_le (n₀ n₁ : ℕ) :
    stateCount2D n₀ n₁ =
      Fintype.card {lam : Nat.Partition n₁ // lam.parts.card ≤ n₀} := by
  rw [stateCount2D_def]
  exact Fintype.card_congr (basisState2DEquivPartition n₀ n₁)

private lemma partition_card_le_self {n₁ : ℕ} (lam : Nat.Partition n₁) :
    lam.parts.card ≤ n₁ := by
  calc
    lam.parts.card = (lam.parts.map fun _ ↦ 1).sum := by simp
    _ ≤ lam.parts.sum := Multiset.sum_map_le_sum (fun _ ↦ 1) (fun x hx ↦ lam.parts_pos hx)
    _ = n₁ := lam.parts_sum

/-- **Independence of `b₀` whenever `b₀ ≥ b₁` (Cases 1 and 2)**: when
`n₁ ≤ n₀`, every partition of `n₁` has at most `n₁ ≤ n₀` parts, so `N_ψ(n₀, n₁)` equals the
unrestricted partition number `p(n₁) = Fintype.card (Nat.Partition n₁)`, independent of `n₀`. -/
theorem stateCount2D_eq_card_partition_of_le {n₀ n₁ : ℕ} (h : n₁ ≤ n₀) :
    stateCount2D n₀ n₁ = Fintype.card (Nat.Partition n₁) := by
  rw [stateCount2D_eq_card_partition_le]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun lam ↦ (partition_card_le_self lam).trans h)

/-- **Stratification by multiply-connected component count `k = n₀ - m₀`**: for all `(n₀, n₁)`,
`N_ψ(n₀, n₁) = ∑_{k=0}^{min n₀ n₁} p_k(n₁)`, where `p_k(n₁)` is the number of partitions of
`n₁` into `k` positive parts. -/
theorem stateCount2D_eq_sum_card_partition_eq (n₀ n₁ : ℕ) :
    stateCount2D n₀ n₁ =
      ∑ k ∈ Finset.Iic (min n₀ n₁),
        Fintype.card {lam : Nat.Partition n₁ // lam.parts.card = k} := by
  classical
  rw [stateCount2D_eq_card_partition_le]
  have hiff : ∀ lam : Nat.Partition n₁,
      lam.parts.card ≤ n₀ ↔ lam.parts.card ∈ Finset.Iic (min n₀ n₁) := by
    intro lam
    simp only [Finset.mem_Iic, le_min_iff, iff_self_and]
    intro _
    exact partition_card_le_self lam
  simp_rw [hiff]
  rw [← Finset.sum_coe_sort, ← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨lam, hmem⟩ ↦ ⟨⟨lam.parts.card, hmem⟩, ⟨lam, rfl⟩⟩
      invFun := fun ⟨⟨_, hmem⟩, ⟨lam, hcard⟩⟩ ↦ ⟨lam, hcard ▸ hmem⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨k, hmem⟩, ⟨lam, hcard⟩⟩ ↦ by
        dsimp at hcard
        subst k
        rfl }

private def mkPart (n : ℕ) (l : List ℕ) (hpos : ∀ i ∈ (l : Multiset ℕ), 0 < i)
    (hsum : (l : Multiset ℕ).sum = n) : Nat.Partition n where
  parts := (l : Multiset ℕ)
  parts_pos hi := hpos _ hi
  parts_sum := hsum

private lemma mkPart_count (n : ℕ) (l : List ℕ) (hpos : ∀ i ∈ (l : Multiset ℕ), 0 < i)
    (hsum : (l : Multiset ℕ).sum = n) (k : ℕ) :
    (mkPart n l hpos hsum).parts.count k = l.count k :=
  Multiset.coe_count k l

private lemma multiset_eq_of_counts_four {m₁ m₂ : Multiset ℕ}
    (hsub₁ : ∀ x ∈ m₁, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4)
    (hsub₂ : ∀ x ∈ m₂, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4)
    (hc1 : m₁.count 1 = m₂.count 1) (hc2 : m₁.count 2 = m₂.count 2)
    (hc3 : m₁.count 3 = m₂.count 3) (hc4 : m₁.count 4 = m₂.count 4) : m₁ = m₂ := by
  ext x
  by_cases h1 : x = 1; · subst h1; exact hc1
  by_cases h2 : x = 2; · subst h2; exact hc2
  by_cases h3 : x = 3; · subst h3; exact hc3
  by_cases h4 : x = 4; · subst h4; exact hc4
  have hx1 : x ∉ m₁ := fun hm ↦ by rcases hsub₁ x hm with rfl | rfl | rfl | rfl <;> contradiction
  have hx2 : x ∉ m₂ := fun hm ↦ by rcases hsub₂ x hm with rfl | rfl | rfl | rfl <;> contradiction
  rw [Multiset.count_eq_zero.mpr hx1, Multiset.count_eq_zero.mpr hx2]

private lemma card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  classical
  let p0 : Nat.Partition 4 := mkPart 4 [4] (by decide) (by decide)
  let p1 : Nat.Partition 4 := mkPart 4 [3, 1] (by decide) (by decide)
  let p2 : Nat.Partition 4 := mkPart 4 [2, 2] (by decide) (by decide)
  let p3 : Nat.Partition 4 := mkPart 4 [2, 1, 1] (by decide) (by decide)
  let p4 : Nat.Partition 4 := mkPart 4 [1, 1, 1, 1] (by decide) (by decide)
  have hsub_of : ∀ lam : Nat.Partition 4, ∀ x ∈ lam.parts, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
    intro lam x hx
    have h1 := lam.parts_pos hx
    have h2 := lam.le_of_mem_parts hx
    omega
  have hall : ∀ lam : Nat.Partition 4, lam ∈ ({p0, p1, p2, p3, p4} : Finset (Nat.Partition 4)) := by
    intro lam
    have hsub := hsub_of lam
    have hsum := lam.parts_sum
    have hdecomp : lam.parts =
        Multiset.replicate (lam.parts.count 1) 1 +
        Multiset.replicate (lam.parts.count 2) 2 +
        Multiset.replicate (lam.parts.count 3) 3 +
        Multiset.replicate (lam.parts.count 4) 4 := by
      refine multiset_eq_of_counts_four hsub (fun x hx ↦ ?_) ?_ ?_ ?_ ?_
      · simp only [Multiset.mem_add, Multiset.mem_replicate] at hx
        rcases hx with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> omega
      all_goals simp [Multiset.count_replicate]
    have hsum_eq : lam.parts.count 1 + 2 * lam.parts.count 2 +
        3 * lam.parts.count 3 + 4 * lam.parts.count 4 = 4 := by
      have hs := congrArg Multiset.sum hdecomp
      rw [hsum] at hs
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
      omega
    have hcases :
        (lam.parts.count 1 = 0 ∧ lam.parts.count 2 = 0 ∧ lam.parts.count 3 = 0 ∧
          lam.parts.count 4 = 1) ∨
        (lam.parts.count 1 = 1 ∧ lam.parts.count 2 = 0 ∧ lam.parts.count 3 = 1 ∧
          lam.parts.count 4 = 0) ∨
        (lam.parts.count 1 = 0 ∧ lam.parts.count 2 = 2 ∧ lam.parts.count 3 = 0 ∧
          lam.parts.count 4 = 0) ∨
        (lam.parts.count 1 = 2 ∧ lam.parts.count 2 = 1 ∧ lam.parts.count 3 = 0 ∧
          lam.parts.count 4 = 0) ∨
        (lam.parts.count 1 = 4 ∧ lam.parts.count 2 = 0 ∧ lam.parts.count 3 = 0 ∧
          lam.parts.count 4 = 0) := by
      rcases Nat.eq_zero_or_pos (lam.parts.count 4) with h4 | h4 <;>
        rcases Nat.eq_zero_or_pos (lam.parts.count 3) with h3 | h3 <;>
        rcases Nat.eq_zero_or_pos (lam.parts.count 2) with h2 | h2
      · omega
      · by_cases h2' : lam.parts.count 2 = 1 <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ |
      ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · left; ext1; refine multiset_eq_of_counts_four hsub (hsub_of p0) ?_ ?_ ?_ ?_ <;>
        (dsimp only [p0]; rw [mkPart_count];
         (first | rw [c1] | rw [c2] | rw [c3] | rw [c4]); decide)
    · right; left; ext1; refine multiset_eq_of_counts_four hsub (hsub_of p1) ?_ ?_ ?_ ?_ <;>
        (dsimp only [p1]; rw [mkPart_count];
         (first | rw [c1] | rw [c2] | rw [c3] | rw [c4]); decide)
    · right; right; left; ext1; refine multiset_eq_of_counts_four hsub (hsub_of p2) ?_ ?_ ?_ ?_ <;>
        (dsimp only [p2]; rw [mkPart_count];
         (first | rw [c1] | rw [c2] | rw [c3] | rw [c4]); decide)
    · right; right; right; left; ext1
      refine multiset_eq_of_counts_four hsub (hsub_of p3) ?_ ?_ ?_ ?_ <;>
        (dsimp only [p3]; rw [mkPart_count];
         (first | rw [c1] | rw [c2] | rw [c3] | rw [c4]); decide)
    · right; right; right; right; ext1
      refine multiset_eq_of_counts_four hsub (hsub_of p4) ?_ ?_ ?_ ?_ <;>
        (dsimp only [p4]; rw [mkPart_count];
         (first | rw [c1] | rw [c2] | rw [c3] | rw [c4]); decide)
  have huniv : ({p0, p1, p2, p3, p4} : Finset (Nat.Partition 4)) = Finset.univ :=
    Finset.eq_univ_of_forall hall
  rw [← Finset.card_univ, ← huniv]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    repeat' constructor
    all_goals
      intro h
      have hc1 := congrArg (fun lam : Nat.Partition 4 ↦ lam.parts.count 1) h
      have hc2 := congrArg (fun lam : Nat.Partition 4 ↦ lam.parts.count 2) h
      dsimp only [p0, p1, p2, p3, p4] at hc1 hc2
      rw [mkPart_count, mkPart_count] at hc1 hc2
      revert hc1 hc2
      decide

private lemma card_partition_small :
    Fintype.card (Nat.Partition 0) = 1 ∧ Fintype.card (Nat.Partition 1) = 1 ∧
      Fintype.card (Nat.Partition 2) = 2 ∧ Fintype.card (Nat.Partition 3) = 3 := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Fintype.card_eq_one_iff.mpr ⟨mkPart 0 [] (by decide) (by decide), fun lam ↦ ?_⟩
    ext1
    have h0 : lam.parts = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      have := lam.parts_pos hx; have := lam.le_of_mem_parts hx; omega
    exact h0.trans Multiset.coe_nil.symm
  · let u0 : Nat.Partition 1 := mkPart 1 [1] (by decide) (by decide)
    have hsub_of : ∀ lam : Nat.Partition 1, ∀ x ∈ lam.parts, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
      intro lam x hx; have := lam.parts_pos hx; have := lam.le_of_mem_parts hx; omega
    refine Fintype.card_eq_one_iff.mpr ⟨u0, fun lam ↦ ?_⟩
    ext1
    have hsum := lam.parts_sum
    have hsub := hsub_of lam
    have hdecomp : lam.parts = Multiset.replicate (lam.parts.count 1) 1 := by
      refine multiset_eq_of_counts_four hsub (fun x hx ↦ ?_) ?_ ?_ ?_ ?_
      · obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hx; omega
      · simp
      all_goals
        rw [Multiset.count_eq_zero.mpr (fun hm ↦ by have := lam.le_of_mem_parts hm; omega)]
        simp
    have hc1 : lam.parts.count 1 = 1 := by
      have hs := congrArg Multiset.sum hdecomp
      rw [hsum] at hs
      simp only [Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      exact hs.symm
    refine multiset_eq_of_counts_four hsub (hsub_of u0) ?_ ?_ ?_ ?_
    · dsimp only [u0]; rw [mkPart_count, hc1]; decide
    all_goals
      rw [Multiset.count_eq_zero.mpr (fun hm ↦ by have := lam.le_of_mem_parts hm; omega)]
      dsimp only [u0]; rw [mkPart_count]; decide
  · let q0 : Nat.Partition 2 := mkPart 2 [2] (by decide) (by decide)
    let q1 : Nat.Partition 2 := mkPart 2 [1, 1] (by decide) (by decide)
    have hsub_of : ∀ lam : Nat.Partition 2, ∀ x ∈ lam.parts, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
      intro lam x hx; have := lam.parts_pos hx; have := lam.le_of_mem_parts hx; omega
    have huniv : ({q0, q1} : Finset (Nat.Partition 2)) = Finset.univ := by
      refine Finset.eq_univ_of_forall fun lam ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hsum := lam.parts_sum
      have hsub := hsub_of lam
      have hdecomp : lam.parts =
          Multiset.replicate (lam.parts.count 1) 1 + Multiset.replicate (lam.parts.count 2) 2 := by
        refine multiset_eq_of_counts_four hsub (fun x hx ↦ ?_) ?_ ?_ ?_ ?_
        · simp only [Multiset.mem_add, Multiset.mem_replicate] at hx
          rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
        · simp [Multiset.count_replicate]
        · simp [Multiset.count_replicate]
        all_goals
          rw [Multiset.count_eq_zero.mpr (fun hm ↦ by have := lam.le_of_mem_parts hm; omega)]
          simp [Multiset.count_replicate]
      have hsum_eq : lam.parts.count 1 + 2 * lam.parts.count 2 = 2 := by
        have hs := congrArg Multiset.sum hdecomp
        rw [hsum] at hs
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
        omega
      have hcases : (lam.parts.count 1 = 0 ∧ lam.parts.count 2 = 1) ∨
          (lam.parts.count 1 = 2 ∧ lam.parts.count 2 = 0) := by omega
      rcases hcases with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · left; ext1
        refine multiset_eq_of_counts_four hsub (hsub_of q0) ?_ ?_ ?_ ?_
        · dsimp only [q0]; rw [mkPart_count, c1]; decide
        · dsimp only [q0]; rw [mkPart_count, c2]; decide
        all_goals
          rw [Multiset.count_eq_zero.mpr (fun hm ↦ by have := lam.le_of_mem_parts hm; omega)]
          dsimp only [q0]; rw [mkPart_count]; decide
      · right; ext1
        refine multiset_eq_of_counts_four hsub (hsub_of q1) ?_ ?_ ?_ ?_
        · dsimp only [q1]; rw [mkPart_count, c1]; decide
        · dsimp only [q1]; rw [mkPart_count, c2]; decide
        all_goals
          rw [Multiset.count_eq_zero.mpr (fun hm ↦ by have := lam.le_of_mem_parts hm; omega)]
          dsimp only [q1]; rw [mkPart_count]; decide
    rw [← Finset.card_univ, ← huniv]
    refine Finset.card_pair ?_
    intro h
    have hc := congrArg (fun lam : Nat.Partition 2 ↦ lam.parts.count 1) h
    dsimp only [q0, q1] at hc
    rw [mkPart_count, mkPart_count] at hc
    revert hc
    decide
  · let r0 : Nat.Partition 3 := mkPart 3 [3] (by decide) (by decide)
    let r1 : Nat.Partition 3 := mkPart 3 [2, 1] (by decide) (by decide)
    let r2 : Nat.Partition 3 := mkPart 3 [1, 1, 1] (by decide) (by decide)
    have hsub_of : ∀ lam : Nat.Partition 3, ∀ x ∈ lam.parts, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
      intro lam x hx; have := lam.parts_pos hx; have := lam.le_of_mem_parts hx; omega
    have huniv : ({r0, r1, r2} : Finset (Nat.Partition 3)) = Finset.univ := by
      refine Finset.eq_univ_of_forall fun lam ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hsum := lam.parts_sum
      have hsub := hsub_of lam
      have hdecomp : lam.parts =
          Multiset.replicate (lam.parts.count 1) 1 +
          Multiset.replicate (lam.parts.count 2) 2 +
          Multiset.replicate (lam.parts.count 3) 3 := by
        refine multiset_eq_of_counts_four hsub (fun x hx ↦ ?_) ?_ ?_ ?_ ?_
        · simp only [Multiset.mem_add, Multiset.mem_replicate] at hx
          rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> omega
        · simp [Multiset.count_replicate]
        · simp [Multiset.count_replicate]
        · simp [Multiset.count_replicate]
        · rw [Multiset.count_eq_zero.mpr (fun hm ↦ by have := lam.le_of_mem_parts hm; omega)]
          simp [Multiset.count_replicate]
      have hsum_eq : lam.parts.count 1 + 2 * lam.parts.count 2 + 3 * lam.parts.count 3 = 3 := by
        have hs := congrArg Multiset.sum hdecomp
        rw [hsum] at hs
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
        omega
      have hcases :
          (lam.parts.count 1 = 0 ∧ lam.parts.count 2 = 0 ∧ lam.parts.count 3 = 1) ∨
          (lam.parts.count 1 = 1 ∧ lam.parts.count 2 = 1 ∧ lam.parts.count 3 = 0) ∨
          (lam.parts.count 1 = 3 ∧ lam.parts.count 2 = 0 ∧ lam.parts.count 3 = 0) := by omega
      rcases hcases with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
      · left; ext1
        refine multiset_eq_of_counts_four hsub (hsub_of r0) ?_ ?_ ?_ ?_
        · dsimp only [r0]; rw [mkPart_count, c1]; decide
        · dsimp only [r0]; rw [mkPart_count, c2]; decide
        · dsimp only [r0]; rw [mkPart_count, c3]; decide
        · rw [Multiset.count_eq_zero.mpr (fun hm ↦ by have := lam.le_of_mem_parts hm; omega)]
          dsimp only [r0]; rw [mkPart_count]; decide
      · right; left; ext1
        refine multiset_eq_of_counts_four hsub (hsub_of r1) ?_ ?_ ?_ ?_
        · dsimp only [r1]; rw [mkPart_count, c1]; decide
        · dsimp only [r1]; rw [mkPart_count, c2]; decide
        · dsimp only [r1]; rw [mkPart_count, c3]; decide
        · rw [Multiset.count_eq_zero.mpr (fun hm ↦ by have := lam.le_of_mem_parts hm; omega)]
          dsimp only [r1]; rw [mkPart_count]; decide
      · right; right; ext1
        refine multiset_eq_of_counts_four hsub (hsub_of r2) ?_ ?_ ?_ ?_
        · dsimp only [r2]; rw [mkPart_count, c1]; decide
        · dsimp only [r2]; rw [mkPart_count, c2]; decide
        · dsimp only [r2]; rw [mkPart_count, c3]; decide
        · rw [Multiset.count_eq_zero.mpr (fun hm ↦ by have := lam.le_of_mem_parts hm; omega)]
          dsimp only [r2]; rw [mkPart_count]; decide
    rw [← Finset.card_univ, ← huniv]
    refine Finset.card_eq_three.mpr ⟨r0, r1, r2, ?_, ?_, ?_, rfl⟩
    all_goals
      intro h
      have hc := congrArg (fun lam : Nat.Partition 3 ↦ lam.parts.count 1) h
      dsimp only [r0, r1, r2] at hc
      rw [mkPart_count, mkPart_count] at hc
      revert hc
      decide

/-- **Diagonal evaluations (`b₀ = b₁ = n`, Table 2)**: `N_ψ(n, n) = p(n)` equals
`1, 1, 2, 3` for `n = 0, 1, 2, 3`, and equals `5` for `n = 4`. -/
theorem stateCount2D_diag_values :
    stateCount2D 0 0 = 1 ∧ stateCount2D 1 1 = 1 ∧ stateCount2D 2 2 = 2 ∧
      stateCount2D 3 3 = 3 ∧ stateCount2D 4 4 = 5 := by
  rw [stateCount2D_eq_card_partition_of_le le_rfl,
    stateCount2D_eq_card_partition_of_le le_rfl,
    stateCount2D_eq_card_partition_of_le le_rfl,
    stateCount2D_eq_card_partition_of_le le_rfl,
    stateCount2D_eq_card_partition_of_le le_rfl]
  exact ⟨card_partition_small.1, card_partition_small.2.1, card_partition_small.2.2.1,
    card_partition_small.2.2.2, card_partition_four⟩

/-! ### Relationship to ordered compositions (Section 4C, lines 783 and 792) -/

private def compStepTo {m r : ℕ} :
    {γ : Composition (m + 2) // γ.length = r + 2} →
      {γ : Composition (m + 1) // γ.length = r + 1} ⊕
        {γ : Composition (m + 1) // γ.length = r + 2}
  | ⟨⟨[], _, _⟩, hlen⟩ => False.elim (by simp [Composition.length] at hlen)
  | ⟨⟨a :: t, hpos, hsum⟩, hlen⟩ =>
    if ha : a = 1 then
      Sum.inl
        ⟨{ blocks := t
           blocks_pos := fun hi ↦ hpos (List.mem_cons_of_mem a hi)
           blocks_sum := by rw [List.sum_cons, ha] at hsum; omega },
         by simp only [Composition.length, List.length_cons] at hlen ⊢; omega⟩
    else
      Sum.inr
        ⟨{ blocks := (a - 1) :: t
           blocks_pos := fun hi ↦ by
             simp only [List.mem_cons] at hi
             rcases hi with rfl | ht
             · have hp := hpos List.mem_cons_self; omega
             · exact hpos (List.mem_cons_of_mem a ht)
           blocks_sum := by
             have hp := hpos List.mem_cons_self
             rw [List.sum_cons] at hsum
             rw [List.sum_cons]; omega },
         by simp only [Composition.length, List.length_cons] at hlen ⊢; exact hlen⟩

private def compStepInv {m r : ℕ} :
    {γ : Composition (m + 1) // γ.length = r + 1} ⊕
      {γ : Composition (m + 1) // γ.length = r + 2} →
      {γ : Composition (m + 2) // γ.length = r + 2}
  | Sum.inl ⟨⟨t, hpos, hsum⟩, hlen⟩ =>
    ⟨{ blocks := 1 :: t
       blocks_pos := fun hi ↦ by
         simp only [List.mem_cons] at hi
         rcases hi with rfl | ht
         · omega
         · exact hpos ht
       blocks_sum := by rw [List.sum_cons, hsum]; omega },
     by simp only [Composition.length, List.length_cons] at hlen ⊢; omega⟩
  | Sum.inr ⟨⟨[], _, _⟩, hlen⟩ => False.elim (by simp [Composition.length] at hlen)
  | Sum.inr ⟨⟨a :: t, hpos, hsum⟩, hlen⟩ =>
    ⟨{ blocks := (a + 1) :: t
       blocks_pos := fun hi ↦ by
         simp only [List.mem_cons] at hi
         rcases hi with rfl | ht
         · omega
         · exact hpos (List.mem_cons_of_mem a ht)
       blocks_sum := by rw [List.sum_cons] at hsum; rw [List.sum_cons]; omega },
     by simp only [Composition.length, List.length_cons] at hlen ⊢; exact hlen⟩

private def compStepEquiv (m r : ℕ) :
    {γ : Composition (m + 2) // γ.length = r + 2} ≃
      {γ : Composition (m + 1) // γ.length = r + 1} ⊕
        {γ : Composition (m + 1) // γ.length = r + 2} where
  toFun := compStepTo
  invFun := compStepInv
  left_inv
    | ⟨⟨[], _, _⟩, hlen⟩ => False.elim (by simp [Composition.length] at hlen)
    | ⟨⟨a :: t, hpos, hsum⟩, hlen⟩ => by
      dsimp [compStepTo]
      split_ifs with ha
      · ext1; ext1; simp [compStepInv, ha]
      · have hp := hpos List.mem_cons_self
        ext1; ext1
        simp only [compStepInv, List.cons.injEq, and_true]
        omega
  right_inv
    | Sum.inl ⟨⟨t, hpos, hsum⟩, hlen⟩ => by
      simp [compStepInv, compStepTo]
    | Sum.inr ⟨⟨[], _, _⟩, hlen⟩ => False.elim (by simp [Composition.length] at hlen)
    | Sum.inr ⟨⟨a :: t, hpos, hsum⟩, hlen⟩ => by
      dsimp [compStepInv, compStepTo]
      split_ifs with ha
      · have hp := hpos List.mem_cons_self; omega
      · simp

private lemma card_composition_length_eq :
    ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k → k ≤ n →
      Fintype.card {γ : Composition n // γ.length = k} = (n - 1).choose (k - 1)
  | 0, _, hn, _, _ => by omega
  | 1, k, _, hk1, hkn => by
    have hk : k = 1 := by omega
    subst hk
    simp only [Nat.sub_self, Nat.choose_self]
    refine Fintype.card_eq_one_iff.mpr
      ⟨⟨Composition.single 1 (by omega), by simp [Composition.length]⟩, fun γ ↦ ?_⟩
    ext1
    have hlen : γ.1.blocks.length = 1 := γ.2
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have hsum := γ.1.blocks_sum
    rw [ha, List.sum_singleton] at hsum
    subst hsum
    ext1
    exact ha
  | m + 2, 1, _, _, _ => by
    simp only [Nat.sub_self, Nat.choose_zero_right]
    refine Fintype.card_eq_one_iff.mpr
      ⟨⟨Composition.single (m + 2) (by omega), by simp [Composition.length]⟩, fun γ ↦ ?_⟩
    ext1
    have hlen : γ.1.blocks.length = 1 := γ.2
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have hsum := γ.1.blocks_sum
    rw [ha, List.sum_singleton] at hsum
    subst hsum
    ext1
    exact ha
  | m + 2, r + 2, _, _, hkn => by
    rw [Fintype.card_congr (compStepEquiv m r), Fintype.card_sum]
    by_cases hle : r + 2 ≤ m + 1
    · rw [card_composition_length_eq (m + 1) (r + 1) (by omega) (by omega) (by omega),
        card_composition_length_eq (m + 1) (r + 2) (by omega) (by omega) hle]
      have h1 : r + 2 - 1 = r + 1 := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      rw [h1, h2, Nat.add_sub_cancel r 1, Nat.add_sub_cancel m 1]
      exact (Nat.choose_succ_succ m r).symm
    · have heq : r = m := by omega
      subst heq
      have hempty : IsEmpty {γ : Composition (r + 1) // γ.length = r + 2} :=
        ⟨fun γ ↦ by have := γ.1.length_le; omega⟩
      rw [@Fintype.card_eq_zero _ _ hempty, add_zero,
        card_composition_length_eq (r + 1) (r + 1) (by omega) (by omega) le_rfl]
      simp

/-- **Ordered-composition stars-and-bars count**: for `1 ≤ n₁`, the stars-and-bars sum
`∑_{k=1}^{min n₀ n₁} (n₁ - 1).choose (k - 1)` counts ordered compositions `γ : Composition n₁`
with at most `n₀` parts (`γ.length ≤ n₀`). -/
theorem starsAndBarsCount_eq_card_composition_le (n₀ : ℕ) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) :
    ∑ k ∈ Finset.Icc 1 (min n₀ n₁), (n₁ - 1).choose (k - 1) =
      Fintype.card {γ : Composition n₁ // γ.length ≤ n₀} := by
  classical
  have hiff : ∀ γ : Composition n₁,
      γ.length ≤ n₀ ↔ γ.length ∈ Finset.Icc 1 (min n₀ n₁) := by
    intro γ
    simp only [Finset.mem_Icc, le_min_iff]
    constructor
    · intro hle
      have hpos : 1 ≤ γ.length := by
        by_contra h0
        have hlen0 : γ.length = 0 := by omega
        have hblocks0 : γ.blocks = [] := List.length_eq_zero_iff.mp hlen0
        have hsum0 : n₁ = 0 := by
          rw [← γ.blocks_sum, hblocks0, List.sum_nil]
        omega
      exact ⟨hpos, hle, γ.length_le⟩
    · rintro ⟨_, hle, _⟩
      exact hle
  calc
    ∑ k ∈ Finset.Icc 1 (min n₀ n₁), (n₁ - 1).choose (k - 1)
      = ∑ k ∈ Finset.Icc 1 (min n₀ n₁),
          Fintype.card {γ : Composition n₁ // γ.length = k} := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        exact (card_composition_length_eq n₁ k hn₁ hk1 (hkn.trans (min_le_right _ _))).symm
    _ = ∑ k ∈ (Finset.Icc 1 (min n₀ n₁)).attach,
          Fintype.card {γ : Composition n₁ // γ.length = k.1} :=
        (Finset.sum_attach _ _).symm
    _ = Fintype.card (Σ k : Finset.Icc 1 (min n₀ n₁),
          {γ : Composition n₁ // γ.length = k.1}) :=
        (Fintype.card_sigma).symm
    _ = Fintype.card {γ : Composition n₁ // γ.length ≤ n₀} :=
        Fintype.card_congr
          { toFun := fun ⟨⟨_, hmem⟩, ⟨γ, hlen⟩⟩ ↦ ⟨γ, (hiff γ).mpr (hlen ▸ hmem)⟩
            invFun := fun ⟨γ, hle⟩ ↦ ⟨⟨γ.length, (hiff γ).mp hle⟩, ⟨γ, rfl⟩⟩
            left_inv := fun ⟨⟨k, hmem⟩, ⟨γ, hlen⟩⟩ ↦ by
              cases γ
              dsimp at hlen
              subst hlen
              rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }

end Papers.arxiv_2507_06255
