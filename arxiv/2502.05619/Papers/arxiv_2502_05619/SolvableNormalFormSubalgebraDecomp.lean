module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Pilar Páez-Guillán, Andrés
   Pérez-Rodríguez, "On the subalgebra lattice of solvable evolution algebras",
   arXiv:2502.05619, https://arxiv.org/abs/2502.05619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05619.SolvableBlockSubalgebras

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Canonical Subalgebra Decomposition for Normal-Form Evolution Algebras (`Corollary 6.11`)

Formalization of the canonical subalgebra decomposition (`main.tex:865`) preparatory to
**Corollary 6.11** and **Remark 6.12** of Ladra, Páez-Guillán, and Pérez-Rodríguez, *On the
subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619`, `main.tex:860–925`):
- `IsCanonicalNormalFormSubalgebra`: every subalgebra `W` splits as
  `span (b '' S_bas) ⊔ span {b k - b (k + 1) | k ∈ S_neg} ⊔ span {b k_pos + b (k_pos + 1)}`
  with all indices in `S_bas ∪ S_neg` below `k_pos` when present;
- `eq_span_add_of_zero_mem_starts_sub_notMem`: when `0 ∈ starts`, `b 0 + b 1 ∈ W`, and
  `b 0 - b 1 ∉ W`, necessarily `W = span {b 0 + b 1}`;
- `subalgebra_structure_of_blockNormalForm`: every subalgebra of a maximum-index normal-form
  evolution algebra (`ringChar K ≠ 2`) satisfies `IsCanonicalNormalFormSubalgebra`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Leading-block multiplication helpers and canonical decomposition definition -/

section SubalgebraStructure

/-- Helper submodule for the optional positive `2 × 2` pair `b k + b (k + 1)`. -/
noncomputable def posBlockSubmodule {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) : Option ℕ → Submodule K A
  | none => ⊥
  | some k => ⨆ (hk : k + 1 < n), Submodule.span K {b ⟨k, by omega⟩ + b ⟨k + 1, hk⟩}

@[simp] theorem posBlockSubmodule_none {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) : posBlockSubmodule b none = ⊥ := by
  dsimp [posBlockSubmodule]

theorem posBlockSubmodule_some {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {n k : ℕ} (b : Module.Basis (Fin n) K A) (hk : k + 1 < n) :
    posBlockSubmodule b (some k) = Submodule.span K {b ⟨k, by omega⟩ + b ⟨k + 1, hk⟩} := by
  dsimp [posBlockSubmodule]
  exact le_antisymm (iSup_le fun _ ↦ le_rfl)
    (le_iSup (fun hk' : k + 1 < n ↦ Submodule.span K {b ⟨k, by omega⟩ + b ⟨k + 1, hk'⟩}) hk)

/-- Canonical subalgebra decomposition for a maximum-index normal-form evolution algebra
(`main.tex:865`): `W.toSubmodule` equals `span (b '' S_bas) ⊔ span {b k - b (k + 1) | k ∈ S_neg}`
(possibly plus `span {b k_pos + b (k_pos + 1)}` for a single `k_pos ∈ starts`), with all indices
in `S_bas` and `S_neg` disjoint from the `2 × 2` blocks in `S_neg` and `optPos` and strictly
below `k_pos` when `optPos = some k_pos`. -/
@[expose] def IsCanonicalNormalFormSubalgebra {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {n : ℕ} (b : Module.Basis (Fin n) K A) (starts : Finset ℕ)
    (W : NonUnitalSubalgebra K A) : Prop :=
  ∃ (S_bas : Set (Fin n)) (S_neg : Set ℕ) (optPos : Option ℕ),
    (∀ k ∈ S_neg, k ∈ starts) ∧
    (∀ k : ℕ, optPos = some k → k ∈ starts ∧ k ∉ S_neg ∧
      (∀ s ∈ S_bas, s.val < k) ∧ (∀ r ∈ S_neg, r < k)) ∧
    (∀ s ∈ S_bas, ∀ k ∈ S_neg, s.val ≠ k ∧ s.val ≠ k + 1) ∧
    (∀ s ∈ S_bas, ∀ k : ℕ, optPos = some k → s.val ≠ k ∧ s.val ≠ k + 1) ∧
    W.toSubmodule =
      Submodule.span K (b '' S_bas) ⊔
      Submodule.span K {x : A | ∃ (k : ℕ) (hk : k + 1 < n), k ∈ S_neg ∧
        x = b ⟨k, by omega⟩ - b ⟨k + 1, hk⟩} ⊔
      posBlockSubmodule b optPos

theorem isCanonicalNormalFormSubalgebra_bot {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) (starts : Finset ℕ) :
    IsCanonicalNormalFormSubalgebra b starts (⊥ : NonUnitalSubalgebra K A) := by
  refine ⟨∅, ∅, none, fun _ h ↦ h.elim, fun _ h ↦ by simp at h, fun _ h ↦ h.elim,
    fun _ h ↦ h.elim, ?_⟩
  have hsp : Submodule.span K {x : A | ∃ (k : ℕ) (hk : k + 1 < n),
      k ∈ (∅ : Set ℕ) ∧ x = b ⟨k, by omega⟩ - b ⟨k + 1, hk⟩} = ⊥ := by
    rw [Submodule.span_eq_bot]; rintro _ ⟨_, _, hk, _⟩; exact hk.elim
  rw [NonUnitalAlgebra.toSubmodule_bot, Set.image_empty, Submodule.span_empty, hsp,
    posBlockSubmodule_none, bot_sup_eq, bot_sup_eq]

private theorem mul_self_leading_twoByTwo {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A]
    {n : ℕ} {b : Module.Basis (Fin n) K A} {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts)
    (h0_in : 0 ∈ starts) :
    ∃ h1 : 1 < n,
      b ⟨0, by omega⟩ * b ⟨0, by omega⟩ = b ⟨0, by omega⟩ + b ⟨1, h1⟩ ∧
      b ⟨1, h1⟩ * b ⟨1, h1⟩ = -(b ⟨0, by omega⟩ + b ⟨1, h1⟩) ∧
      b ⟨1, h1⟩ * b ⟨1, h1⟩ = -(b ⟨0, by omega⟩ * b ⟨0, by omega⟩) := by
  obtain ⟨h_lt, h00, h01, h10, h11⟩ := hblocks.2.2.1 ⟨0, (hblocks.1 0 h0_in).1.trans' (by omega)⟩
    h0_in
  have hn2 : 1 < n := by omega
  have h1_not : 1 ∉ starts := by simpa using (hblocks.1 0 h0_in).2
  have hb0 : b ⟨0, by omega⟩ * b ⟨0, by omega⟩ = b ⟨0, by omega⟩ + b ⟨1, hn2⟩ := by
    rw [mul_self_eq_sum_structureMatrix b ⟨0, by omega⟩,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    have h1m : (⟨1, hn2⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1m, ← add_assoc]
    have hrest : ∑ j ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase
        ⟨1, hn2⟩, structureMatrix b ⟨0, by omega⟩ j • b j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rcases Finset.mem_erase.mp hj with ⟨hj1, hj0'⟩
        have hj0 := (Finset.mem_erase.mp hj0').1
        have hne0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have hne1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        rcases hblocks.2.1 ⟨0, by omega⟩ j (by dsimp; omega) with ⟨s, _, hs0, hj1'⟩ | hz
        · exfalso; dsimp at hs0 hj1'; omega
        · rw [hz, zero_smul]
    rw [hrest, add_zero, h00, show (⟨0 + 1, h_lt⟩ : Fin n) = ⟨1, hn2⟩ from rfl, h01,
      one_smul, one_smul]
  have hb1 : b ⟨1, hn2⟩ * b ⟨1, hn2⟩ = -(b ⟨0, by omega⟩ + b ⟨1, hn2⟩) := by
    rw [mul_self_eq_sum_structureMatrix b ⟨1, hn2⟩,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    have h1m : (⟨1, hn2⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1m, ← add_assoc]
    have hrest : ∑ j ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase
        ⟨1, hn2⟩, structureMatrix b ⟨1, hn2⟩ j • b j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rcases Finset.mem_erase.mp hj with ⟨hj1, hj0'⟩
        have hj0 := (Finset.mem_erase.mp hj0').1
        have hne0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have hne1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        rcases hblocks.2.1 ⟨1, hn2⟩ j (by dsimp; omega) with ⟨s, hs, hs1, _⟩ | hz
        · exfalso; dsimp at hs1; exact h1_not (hs1 ▸ hs)
        · rw [hz, zero_smul]
    rw [hrest, add_zero, show (⟨0 + 1, h_lt⟩ : Fin n) = ⟨1, hn2⟩ from rfl, h10, h11,
      neg_one_smul, neg_one_smul, ← neg_add]
  exact ⟨hn2, hb0, hb1, by rw [hb0, hb1]⟩

private theorem mul_self_leading_zero {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A]
    {n : ℕ} (hn : 1 ≤ n) {b : Module.Basis (Fin n) K A} {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts)
    (h0_not : 0 ∉ starts) :
    b ⟨0, hn⟩ * b ⟨0, hn⟩ = 0 := by
  have hm00 : structureMatrix b ⟨0, hn⟩ ⟨0, hn⟩ = 0 :=
    hblocks.2.2.2 ⟨0, hn⟩ h0_not (by rintro ⟨hp, _⟩; dsimp at hp; omega)
  rw [mul_self_eq_sum_structureMatrix b ⟨0, hn⟩]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj0 : j.val = 0
  · rw [show j = ⟨0, hn⟩ from Fin.ext hj0, hm00, zero_smul]
  · rcases hblocks.2.1 ⟨0, hn⟩ j (by dsimp; exact Nat.pos_of_ne_zero hj0) with
      ⟨s, hs, hs0, _⟩ | hz
    · exfalso; dsimp at hs0; exact h0_not (hs0 ▸ hs)
    · rw [hz, zero_smul]

private theorem twoByTwo_span_pair_ideal {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hmax : HasMaxSolvabilityIndex K A)
    {starts : Finset ℕ} (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts)
    (h0_in : 0 ∈ starts) :
    let I : Submodule K A := Submodule.span K (b '' ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n)))
    ∃ hI_ideal : IsTwoSidedIdealSubmodule K I,
      let Q := IdealQuotient hI_ideal
      Module.finrank K Q = n - 2 ∧ HasMaxSolvabilityIndex K Q := by
  classical
  obtain ⟨_, hb0_sq, hb1_sq, _⟩ := mul_self_leading_twoByTwo hblocks h0_in
  let I : Submodule K A := Submodule.span K (b '' ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n)))
  have hI_ideal : IsTwoSidedIdealSubmodule K I :=
    isTwoSidedIdealSubmodule_span_image_of_closed b hb fun i hi ↦ by
      rcases hi with rfl | rfl
      · rw [hb0_sq]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩)
          (Submodule.subset_span ⟨⟨1, by omega⟩, Or.inr rfl, rfl⟩)
      · rw [hb1_sq]
        exact Submodule.neg_mem _ (Submodule.add_mem _
          (Submodule.subset_span ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩)
          (Submodule.subset_span ⟨⟨1, by omega⟩, Or.inr rfl, rfl⟩))
  let Q := IdealQuotient hI_ideal
  have : FiniteDimensional K Q :=
    Module.Finite.of_surjective (idealQuotientMk hI_ideal : A →ₗ[K] Q)
      (idealQuotientMk_surjective hI_ideal)
  have hdimA : Module.finrank K A = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hI_dim : Module.finrank K ↥I = 2 := by
    let idx : Fin 2 → Fin n := fun r ↦ if r = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    have hli : LinearIndependent K (b ∘ idx) :=
      b.linearIndependent.comp idx fun a c h ↦ by fin_cases a <;> fin_cases c <;> simp [idx] at h ⊢
    have hrng : Set.range (b ∘ idx) = b '' ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n)) := by
      ext x; simp only [Set.mem_range, Function.comp_apply, Set.mem_image,
        Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two, idx]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨_, Or.inl rfl, h0⟩) (fun h1 ↦ ⟨_, Or.inr rfl, h1⟩),
        fun ⟨i, hi, hx⟩ ↦ hi.elim (fun h0 ↦ Or.inl (by simpa [h0] using hx))
          (fun h1 ↦ Or.inr (by simpa [h1] using hx))⟩
    change Module.finrank K ↥(Submodule.span K _) = 2
    rw [← hrng, finrank_span_eq_card hli, Fintype.card_fin]
  have hQ_dim : Module.finrank K Q = n - 2 := by
    have htot := Submodule.finrank_quotient_add_finrank I
    change Module.finrank K Q + Module.finrank K ↥I = Module.finrank K A at htot
    omega
  have hI_der : derivedSeries K A (n - 2) = I := by
    rw [← hdimA]
    exact eq_derivedSeries_of_finrank_ideal hmax hI_ideal (by omega)
      (by rw [hdimA]; omega) hI_dim
  have hmax_n : IsSolvableOfIndex K A (n + 1) := by
    have h := hmax; rwa [hasMaxSolvabilityIndex_iff, hdimA] at h
  have hI_der_ideal : IsTwoSidedIdealSubmodule K (derivedSeries K A (n - 2)) :=
    hI_der ▸ hI_ideal
  have hQ_crit := isSolvableOfIndex_idealQuotient_derivedSeries hmax_n
    (by omega : 1 ≤ n - 1) (by omega : n - 1 < n + 1) hI_der_ideal
  have hQ_max : HasMaxSolvabilityIndex K Q := by
    rw [hasMaxSolvabilityIndex_iff, hQ_dim, show n - 2 + 1 = n - 1 by omega]
    exact (isSolvableOfIndex_idealQuotient_eq_iff hI_der hI_der_ideal hI_ideal).mp hQ_crit.2
  exact ⟨hI_ideal, hQ_dim, hQ_max⟩

/-- When `0 ∈ starts` and a subalgebra `W` contains `b 0 + b 1` but not `b 0 - b 1`,
necessarily `W = span {b 0 + b 1}`. -/
theorem eq_span_add_of_zero_mem_starts_sub_notMem {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2)
    {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    {starts : Finset ℕ} (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts)
    (h0_in : 0 ∈ starts) {W : NonUnitalSubalgebra K A}
    (hpos : b ⟨0, by omega⟩ + b ⟨1, by omega⟩ ∈ W)
    (hneg : b ⟨0, by omega⟩ - b ⟨1, by omega⟩ ∉ W) :
    W.toSubmodule = Submodule.span K {b ⟨0, by omega⟩ + b ⟨1, by omega⟩} := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  obtain ⟨_, hb0_sq, hb1_sq, _⟩ := mul_self_leading_twoByTwo hblocks h0_in
  obtain ⟨hI_ideal, hQ_dim, hQ_max⟩ := twoByTwo_span_pair_ideal hn b hb hmax hblocks h0_in
  let I : Submodule K A := Submodule.span K (b '' ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n)))
  let Q := IdealQuotient hI_ideal
  have : FiniteDimensional K Q :=
    Module.Finite.of_surjective (idealQuotientMk hI_ideal : A →ₗ[K] Q)
      (idealQuotientMk_surjective hI_ideal)
  have hdimA : Module.finrank K A = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hW_sub_I : W.toSubmodule ≤ I := by
    by_contra hnot
    have hnot_le : ¬ (W ≤ idealSubalgebra hI_ideal) := fun hle ↦ hnot hle
    let W_Q : NonUnitalSubalgebra K Q := W.map (idealQuotientMk hI_ideal)
    have hWQ_ne : W_Q ≠ ⊥ := by
      intro hbot; apply hnot_le; intro w hw
      have hwQ : idealQuotientMk hI_ideal w ∈ W_Q := NonUnitalSubalgebra.mem_map.mpr ⟨w, hw, rfl⟩
      rw [hbot, NonUnitalAlgebra.mem_bot, idealQuotientMk_eq_zero_iff] at hwQ
      exact hwQ
    have hQ_solv : IsSolvable K Q := hQ_max.isSolvable
    let q₀ := quotientNaturalBasis b hI_ideal
    let q := q₀.reindex (tailTwoEquiv hn)
    have hq : IsNaturalBasis q := fun i j hij ↦ by
      simp only [q, Module.Basis.reindex_apply]
      exact isNaturalBasis_quotientNaturalBasis b hb hI_ideal _ _
        fun h ↦ hij ((tailTwoEquiv hn).symm.injective h)
    have hq_lift : ∀ j : Fin (n - 2),
        q j = idealQuotientMk hI_ideal (b ⟨j.val + 2, by omega⟩) := fun j ↦ by
      simp only [q, q₀, Module.Basis.reindex_apply, quotientNaturalBasis_apply,
        tailTwoEquiv_symm_apply_coe]
    have hMQ : ∀ j r : Fin (n - 2),
        structureMatrix q j r =
          structureMatrix b ⟨j.val + 2, by omega⟩ ⟨r.val + 2, by omega⟩ :=
      structureMatrix_quotientNaturalBasis_tailTwo hn b hI_ideal
    have hq_blocks := isBlockLowerTriangularWithBlocks_tailTwo_fwd hn hblocks h0_in
      (structureMatrix q) hMQ
    have hQ_pos : 1 ≤ n - 2 := by
      by_contra hlt
      have hsubQ : Subsingleton Q :=
        (Module.finrank_zero_iff (R := K)).mp (hQ_dim.trans (by omega))
      exact hWQ_ne (Subsingleton.elim _ _)
    by_cases h0Q_in : 0 ∈ (starts.erase 0).image (· - 2)
    · have hQ_ge2 : 2 ≤ n - 2 := by
        obtain ⟨h1, _⟩ := hq_blocks.1 0 h0Q_in; omega
      obtain ⟨_, hq0_sq, hq1_sq, hq1_rel⟩ := mul_self_leading_twoByTwo hq_blocks h0Q_in
      obtain ⟨wQ, hwQ_mem, hwQ_ne, hwQ_sq⟩ :=
        exists_nonzero_mul_self_eq_zero_of_subalgebra_ne_bot hQ_solv hWQ_ne
      obtain ⟨k, hk⟩ | ⟨k, hk⟩ := (mem_span_pair_of_mul_self_eq_zero_tailTwo hQ_ge2 q hq
        hQ_solv hQ_max hq1_rel hwQ_sq).imp
        (fun h ↦ Submodule.mem_span_singleton.mp h)
        (fun h ↦ Submodule.mem_span_singleton.mp h)
      · have hk_ne : k ≠ 0 := fun h0 ↦ hwQ_ne (by rw [← hk, h0, zero_smul])
        have hq_mem : q ⟨0, hQ_pos⟩ + q ⟨1, by omega⟩ ∈ W_Q := by
          have := W_Q.smul_mem k⁻¹ hwQ_mem
          rwa [← hk, smul_smul, inv_mul_cancel₀ hk_ne, one_smul] at this
        rcases NonUnitalSubalgebra.mem_map.mp hq_mem with ⟨u, huW, hu_eq⟩
        have hdiff : idealQuotientMk hI_ideal (u - (b ⟨2, by omega⟩ + b ⟨3, by omega⟩)) = 0 := by
          rw [map_sub, hu_eq, map_add, ← hq_lift ⟨0, hQ_pos⟩, ← hq_lift ⟨1, by omega⟩, sub_self]
        rw [idealQuotientMk_eq_zero_iff] at hdiff
        obtain ⟨c₀, c₁, hc01⟩ : ∃ c₀ c₁ : K,
            u = c₀ • b ⟨0, by omega⟩ + c₁ • b ⟨1, by omega⟩ +
              (b ⟨2, by omega⟩ + b ⟨3, by omega⟩) := by
          have hdiff' : u - (b ⟨2, by omega⟩ + b ⟨3, by omega⟩) ∈
              Submodule.span K {b ⟨0, by omega⟩, b ⟨1, by omega⟩} := by
            simpa [I, Set.image_pair] using hdiff
          rcases Submodule.mem_span_pair.mp hdiff' with ⟨c₀, c₁, hc⟩
          exact ⟨c₀, c₁, by rw [← sub_add_cancel u (b ⟨2, by omega⟩ + b ⟨3, by omega⟩), ← hc]⟩
        have husq : u * u ∈ W := W.mul_mem huW huW
        have husq_calc : u * u = (c₀ ^ 2 - c₁ ^ 2) • (b ⟨0, by omega⟩ + b ⟨1, by omega⟩) +
            (b ⟨2, by omega⟩ * b ⟨2, by omega⟩ + b ⟨3, by omega⟩ * b ⟨3, by omega⟩) := by
          have h02 : b ⟨0, by omega⟩ * b ⟨2, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
          have h03 : b ⟨0, by omega⟩ * b ⟨3, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
          have h12 : b ⟨1, by omega⟩ * b ⟨2, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
          have h13 : b ⟨1, by omega⟩ * b ⟨3, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
          have h01 : b ⟨0, by omega⟩ * b ⟨1, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
          have h23 : b ⟨2, by omega⟩ * b ⟨3, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
          rw [hc01]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h01, h02, h03,
            h12, h13, h23, hb.comm (b ⟨1, by omega⟩), hb.comm (b ⟨2, by omega⟩),
            hb.comm (b ⟨3, by omega⟩), hb0_sq, hb1_sq, smul_zero, add_zero, zero_add]
          module
        have h23_mem : b ⟨2, by omega⟩ * b ⟨2, by omega⟩ + b ⟨3, by omega⟩ * b ⟨3, by omega⟩ ∈
            W := by
          have := W.sub_mem husq (W.smul_mem (c₀ ^ 2 - c₁ ^ 2) hpos)
          rwa [husq_calc, add_sub_cancel_left] at this
        have h23_in_I : b ⟨2, by omega⟩ * b ⟨2, by omega⟩ + b ⟨3, by omega⟩ * b ⟨3, by omega⟩ ∈
            I := by
          have hπ : idealQuotientMk hI_ideal
              (b ⟨2, by omega⟩ * b ⟨2, by omega⟩ + b ⟨3, by omega⟩ * b ⟨3, by omega⟩) = 0 := by
            rw [map_add, map_mul, map_mul, ← hq_lift ⟨0, hQ_pos⟩, ← hq_lift ⟨1, by omega⟩,
              hq0_sq, hq1_sq, add_neg_cancel]
          exact (idealQuotientMk_eq_zero_iff hI_ideal _).mp hπ
        have h23_not_pos :
            b ⟨2, by omega⟩ * b ⟨2, by omega⟩ + b ⟨3, by omega⟩ * b ⟨3, by omega⟩ ∉
              Submodule.span K {b ⟨0, by omega⟩ + b ⟨1, by omega⟩} := by
          intro hsp
          obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hsp
          have hrow_eq : (structureMatrix b).row ⟨2, by omega⟩ +
              (structureMatrix b).row ⟨3, by omega⟩ =
              α • (structureMatrix b).row ⟨0, by omega⟩ := by
            ext j
            have hcoord : b.repr (b ⟨2, by omega⟩ * b ⟨2, by omega⟩ +
                b ⟨3, by omega⟩ * b ⟨3, by omega⟩) j =
                b.repr (α • (b ⟨0, by omega⟩ * b ⟨0, by omega⟩)) j := by
              rw [hb0_sq, hα]
            simpa only [Pi.add_apply, Pi.smul_apply, Matrix.row_apply, structureMatrix_apply,
              map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using hcoord
          have hrow_in : (structureMatrix b).row ⟨2, by omega⟩ +
              (structureMatrix b).row ⟨3, by omega⟩ ∈
              Submodule.span K {v : Fin n → K | ∃ i : Fin n, i.val < 2 ∧
                v = (structureMatrix b).row i} := by
            rw [hrow_eq]
            exact Submodule.smul_mem _ α (Submodule.subset_span ⟨⟨0, by omega⟩, by simp, rfl⟩)
          have h2_in : 2 ∈ starts := by
            rcases Finset.mem_image.mp h0Q_in with ⟨s, hs, hs2⟩
            have hs_ne0 := (Finset.mem_erase.mp hs).1
            have hs_in := (Finset.mem_erase.mp hs).2
            have hs_ne1 : s ≠ 1 := fun h1 ↦
              (hblocks.1 0 h0_in).2 (by rw [zero_add, ← h1]; exact hs_in)
            have : s = 2 := by omega
            rwa [← this]
          exact row_add_next_notMem_prefix_span_two hblocks
            (by rw [rank_structureMatrix_eq_finrank_squareSubmodule b hb]
                have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule
                  (IsEvolutionAlgebra.of_basis b hb) hsolv (by rw [hdimA]; omega)).mp hmax
                omega)
            (by omega) h2_in hrow_in
        have h23_pair : b ⟨2, by omega⟩ * b ⟨2, by omega⟩ + b ⟨3, by omega⟩ * b ⟨3, by omega⟩ ∈
            Submodule.span K {b ⟨0, by omega⟩, b ⟨1, by omega⟩} := by
          simpa [I, Set.image_pair] using h23_in_I
        rcases Submodule.mem_span_pair.mp h23_pair with ⟨α, β, hαβ⟩
        have hαβ_ne : α ≠ β := fun h ↦ h23_not_pos (Submodule.mem_span_singleton.mpr
          ⟨α, by rw [← hαβ, h, smul_add]⟩)
        have hsub_mem : (α - β) • (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) ∈ W := by
          have heq : (α - β) • (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) =
              (2 : K) • (α • b ⟨0, by omega⟩ + β • b ⟨1, by omega⟩) -
                (α + β) • (b ⟨0, by omega⟩ + b ⟨1, by omega⟩) := by
            module
          rw [heq, hαβ]
          exact W.sub_mem (W.smul_mem 2 h23_mem) (W.smul_mem (α + β) hpos)
        have hne_ab : α - β ≠ 0 := sub_ne_zero.mpr hαβ_ne
        have hbm := W.smul_mem (α - β)⁻¹ hsub_mem
        rw [smul_smul, inv_mul_cancel₀ hne_ab, one_smul] at hbm
        exact hneg hbm
      · have hk_ne : k ≠ 0 := fun h0 ↦ hwQ_ne (by rw [← hk, h0, zero_smul])
        have hq_mem : q ⟨0, hQ_pos⟩ - q ⟨1, by omega⟩ ∈ W_Q := by
          have := W_Q.smul_mem k⁻¹ hwQ_mem
          rwa [← hk, smul_smul, inv_mul_cancel₀ hk_ne, one_smul] at this
        rcases NonUnitalSubalgebra.mem_map.mp hq_mem with ⟨u, huW, hu_eq⟩
        have hdiff : idealQuotientMk hI_ideal (u - (b ⟨2, by omega⟩ - b ⟨3, by omega⟩)) = 0 := by
          rw [map_sub, hu_eq, map_sub, ← hq_lift ⟨0, hQ_pos⟩, ← hq_lift ⟨1, by omega⟩, sub_self]
        rw [idealQuotientMk_eq_zero_iff] at hdiff
        obtain ⟨c₀, c₁, hc01⟩ : ∃ c₀ c₁ : K,
            u = c₀ • b ⟨0, by omega⟩ + c₁ • b ⟨1, by omega⟩ +
              (b ⟨2, by omega⟩ - b ⟨3, by omega⟩) := by
          have hdiff' : u - (b ⟨2, by omega⟩ - b ⟨3, by omega⟩) ∈
              Submodule.span K {b ⟨0, by omega⟩, b ⟨1, by omega⟩} := by
            simpa [I, Set.image_pair] using hdiff
          rcases Submodule.mem_span_pair.mp hdiff' with ⟨c₀, c₁, hc⟩
          exact ⟨c₀, c₁, by rw [← sub_add_cancel u (b ⟨2, by omega⟩ - b ⟨3, by omega⟩), ← hc]⟩
        have husq : u * u ∈ W := W.mul_mem huW huW
        have husq_calc : u * u = (c₀ ^ 2 - c₁ ^ 2) • (b ⟨0, by omega⟩ + b ⟨1, by omega⟩) +
            (b ⟨2, by omega⟩ * b ⟨2, by omega⟩ + b ⟨3, by omega⟩ * b ⟨3, by omega⟩) := by
          have h02 : b ⟨0, by omega⟩ * b ⟨2, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
          have h03 : b ⟨0, by omega⟩ * b ⟨3, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
          have h12 : b ⟨1, by omega⟩ * b ⟨2, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
          have h13 : b ⟨1, by omega⟩ * b ⟨3, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
          have h01 : b ⟨0, by omega⟩ * b ⟨1, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
          have h23 : b ⟨2, by omega⟩ * b ⟨3, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
          rw [hc01]
          simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
            h01, h02, h03, h12, h13, h23, hb.comm (b ⟨1, by omega⟩), hb.comm (b ⟨2, by omega⟩),
            hb.comm (b ⟨3, by omega⟩), hb0_sq, hb1_sq, smul_zero, add_zero, zero_add,
            sub_zero, zero_sub]
          module
        have h23_mem : b ⟨2, by omega⟩ * b ⟨2, by omega⟩ + b ⟨3, by omega⟩ * b ⟨3, by omega⟩ ∈
            W := by
          have := W.sub_mem husq (W.smul_mem (c₀ ^ 2 - c₁ ^ 2) hpos)
          rwa [husq_calc, add_sub_cancel_left] at this
        have h23_in_I : b ⟨2, by omega⟩ * b ⟨2, by omega⟩ + b ⟨3, by omega⟩ * b ⟨3, by omega⟩ ∈
            I := by
          have hπ : idealQuotientMk hI_ideal
              (b ⟨2, by omega⟩ * b ⟨2, by omega⟩ + b ⟨3, by omega⟩ * b ⟨3, by omega⟩) = 0 := by
            rw [map_add, map_mul, map_mul, ← hq_lift ⟨0, hQ_pos⟩, ← hq_lift ⟨1, by omega⟩,
              hq0_sq, hq1_sq, add_neg_cancel]
          exact (idealQuotientMk_eq_zero_iff hI_ideal _).mp hπ
        have h23_not_pos :
            b ⟨2, by omega⟩ * b ⟨2, by omega⟩ + b ⟨3, by omega⟩ * b ⟨3, by omega⟩ ∉
              Submodule.span K {b ⟨0, by omega⟩ + b ⟨1, by omega⟩} := by
          intro hsp
          obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hsp
          have hrow_eq : (structureMatrix b).row ⟨2, by omega⟩ +
              (structureMatrix b).row ⟨3, by omega⟩ =
              α • (structureMatrix b).row ⟨0, by omega⟩ := by
            ext j
            have hcoord : b.repr (b ⟨2, by omega⟩ * b ⟨2, by omega⟩ +
                b ⟨3, by omega⟩ * b ⟨3, by omega⟩) j =
                b.repr (α • (b ⟨0, by omega⟩ * b ⟨0, by omega⟩)) j := by
              rw [hb0_sq, hα]
            simpa only [Pi.add_apply, Pi.smul_apply, Matrix.row_apply, structureMatrix_apply,
              map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using hcoord
          have hrow_in : (structureMatrix b).row ⟨2, by omega⟩ +
              (structureMatrix b).row ⟨3, by omega⟩ ∈
              Submodule.span K {v : Fin n → K | ∃ i : Fin n, i.val < 2 ∧
                v = (structureMatrix b).row i} := by
            rw [hrow_eq]
            exact Submodule.smul_mem _ α (Submodule.subset_span ⟨⟨0, by omega⟩, by simp, rfl⟩)
          have h2_in : 2 ∈ starts := by
            rcases Finset.mem_image.mp h0Q_in with ⟨s, hs, hs2⟩
            have hs_ne0 := (Finset.mem_erase.mp hs).1
            have hs_in := (Finset.mem_erase.mp hs).2
            have hs_ne1 : s ≠ 1 := fun h1 ↦
              (hblocks.1 0 h0_in).2 (by rw [zero_add, ← h1]; exact hs_in)
            have : s = 2 := by omega
            rwa [← this]
          exact row_add_next_notMem_prefix_span_two hblocks
            (by rw [rank_structureMatrix_eq_finrank_squareSubmodule b hb]
                have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule
                  (IsEvolutionAlgebra.of_basis b hb) hsolv (by rw [hdimA]; omega)).mp hmax
                omega)
            (by omega) h2_in hrow_in
        have h23_pair : b ⟨2, by omega⟩ * b ⟨2, by omega⟩ + b ⟨3, by omega⟩ * b ⟨3, by omega⟩ ∈
            Submodule.span K {b ⟨0, by omega⟩, b ⟨1, by omega⟩} := by
          simpa [I, Set.image_pair] using h23_in_I
        rcases Submodule.mem_span_pair.mp h23_pair with ⟨α, β, hαβ⟩
        have hαβ_ne : α ≠ β := fun h ↦ h23_not_pos (Submodule.mem_span_singleton.mpr
          ⟨α, by rw [← hαβ, h, smul_add]⟩)
        have hsub_mem : (α - β) • (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) ∈ W := by
          have heq : (α - β) • (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) =
              (2 : K) • (α • b ⟨0, by omega⟩ + β • b ⟨1, by omega⟩) -
                (α + β) • (b ⟨0, by omega⟩ + b ⟨1, by omega⟩) := by
            module
          rw [heq, hαβ]
          exact W.sub_mem (W.smul_mem 2 h23_mem) (W.smul_mem (α + β) hpos)
        have hne_ab : α - β ≠ 0 := sub_ne_zero.mpr hαβ_ne
        have hbm := W.smul_mem (α - β)⁻¹ hsub_mem
        rw [smul_smul, inv_mul_cancel₀ hne_ab, one_smul] at hbm
        exact hneg hbm
    · have h2_not : 2 ∉ starts := fun h2 ↦ h0Q_in (Finset.mem_image.mpr
        ⟨2, Finset.mem_erase.mpr ⟨by omega, h2⟩, by simp⟩)
      have hq0_sq : q ⟨0, hQ_pos⟩ * q ⟨0, hQ_pos⟩ = 0 :=
        mul_self_leading_zero hQ_pos hq_blocks h0Q_in
      have hq_mem : q ⟨0, hQ_pos⟩ ∈ W_Q :=
        mem_of_ne_bot_tailOne hQ_pos q hq hQ_solv hQ_max hq0_sq hWQ_ne
      rcases NonUnitalSubalgebra.mem_map.mp hq_mem with ⟨u, huW, hu_eq⟩
      have hdiff : idealQuotientMk hI_ideal (u - b ⟨2, by omega⟩) = 0 := by
        rw [map_sub, hu_eq, ← hq_lift ⟨0, hQ_pos⟩, sub_self]
      rw [idealQuotientMk_eq_zero_iff] at hdiff
      obtain ⟨c₀, c₁, hc01⟩ : ∃ c₀ c₁ : K,
          u = c₀ • b ⟨0, by omega⟩ + c₁ • b ⟨1, by omega⟩ + b ⟨2, by omega⟩ := by
        have hdiff' : u - b ⟨2, by omega⟩ ∈
            Submodule.span K {b ⟨0, by omega⟩, b ⟨1, by omega⟩} := by
          simpa [I, Set.image_pair] using hdiff
        rcases Submodule.mem_span_pair.mp hdiff' with ⟨c₀, c₁, hc⟩
        exact ⟨c₀, c₁, by rw [← sub_add_cancel u (b ⟨2, by omega⟩), ← hc]⟩
      have husq : u * u ∈ W := W.mul_mem huW huW
      have husq_calc : u * u = (c₀ ^ 2 - c₁ ^ 2) • (b ⟨0, by omega⟩ + b ⟨1, by omega⟩) +
          b ⟨2, by omega⟩ * b ⟨2, by omega⟩ := by
        have h02 : b ⟨0, by omega⟩ * b ⟨2, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
        have h12 : b ⟨1, by omega⟩ * b ⟨2, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
        have h01 : b ⟨0, by omega⟩ * b ⟨1, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by simp))
        rw [hc01]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h01, h02, h12,
          hb.comm (b ⟨1, by omega⟩), hb.comm (b ⟨2, by omega⟩), hb0_sq, hb1_sq, smul_zero,
          add_zero, zero_add]
        module
      have hb2_mem : b ⟨2, by omega⟩ * b ⟨2, by omega⟩ ∈ W := by
        have := W.sub_mem husq (W.smul_mem (c₀ ^ 2 - c₁ ^ 2) hpos)
        rwa [husq_calc, add_sub_cancel_left] at this
      have hb2_in_I : b ⟨2, by omega⟩ * b ⟨2, by omega⟩ ∈ I := by
        have hπ : idealQuotientMk hI_ideal (b ⟨2, by omega⟩ * b ⟨2, by omega⟩) = 0 := by
          rw [map_mul, ← hq_lift ⟨0, hQ_pos⟩, hq0_sq]
        exact (idealQuotientMk_eq_zero_iff hI_ideal _).mp hπ
      have hb2_not_pos : b ⟨2, by omega⟩ * b ⟨2, by omega⟩ ∉
          Submodule.span K {b ⟨0, by omega⟩ + b ⟨1, by omega⟩} := by
        intro hsp
        obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hsp
        have hrow_eq : (structureMatrix b).row ⟨2, by omega⟩ =
            α • (structureMatrix b).row ⟨0, by omega⟩ := by
          ext j
          have hcoord : b.repr (b ⟨2, by omega⟩ * b ⟨2, by omega⟩) j =
              b.repr (α • (b ⟨0, by omega⟩ * b ⟨0, by omega⟩)) j := by
            rw [hb0_sq, hα]
          simpa only [Pi.smul_apply, Matrix.row_apply, structureMatrix_apply,
            map_smul, Finsupp.smul_apply, smul_eq_mul] using hcoord
        have hrow_in : (structureMatrix b).row ⟨2, by omega⟩ ∈
            Submodule.span K {v : Fin n → K | ∃ i : Fin n, i.val < 2 ∧
              v = (structureMatrix b).row i} := by
          rw [hrow_eq]
          exact Submodule.smul_mem _ α (Submodule.subset_span ⟨⟨0, by omega⟩, by simp, rfl⟩)
        exact row_next_notMem_prefix_span_one hblocks
          (by rw [rank_structureMatrix_eq_finrank_squareSubmodule b hb]
              have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule
                (IsEvolutionAlgebra.of_basis b hb) hsolv (by rw [hdimA]; omega)).mp hmax
              omega)
          (by omega) (by omega) h2_not (hblocks.1 0 h0_in).2 hrow_in
      have hb2_pair : b ⟨2, by omega⟩ * b ⟨2, by omega⟩ ∈
          Submodule.span K {b ⟨0, by omega⟩, b ⟨1, by omega⟩} := by
        simpa [I, Set.image_pair] using hb2_in_I
      rcases Submodule.mem_span_pair.mp hb2_pair with ⟨α, β, hαβ⟩
      have hαβ_ne : α ≠ β := fun h ↦ hb2_not_pos (Submodule.mem_span_singleton.mpr
        ⟨α, by rw [← hαβ, h, smul_add]⟩)
      have hsub_mem : (α - β) • (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) ∈ W := by
        have heq : (α - β) • (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) =
            (2 : K) • (α • b ⟨0, by omega⟩ + β • b ⟨1, by omega⟩) -
              (α + β) • (b ⟨0, by omega⟩ + b ⟨1, by omega⟩) := by
          module
        rw [heq, hαβ]
        exact W.sub_mem (W.smul_mem 2 hb2_mem) (W.smul_mem (α + β) hpos)
      have hne_ab : α - β ≠ 0 := sub_ne_zero.mpr hαβ_ne
      have hbm := W.smul_mem (α - β)⁻¹ hsub_mem
      rw [smul_smul, inv_mul_cancel₀ hne_ab, one_smul] at hbm
      exact hneg hbm
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpos))
  intro w hw
  have hwI : w ∈ Submodule.span K {b ⟨0, by omega⟩, b ⟨1, by omega⟩} := by
    simpa [I, Set.image_pair] using hW_sub_I hw
  rcases Submodule.mem_span_pair.mp hwI with ⟨c₀, c₁, hc⟩
  by_cases hce : c₀ = c₁
  · exact Submodule.mem_span_singleton.mpr ⟨c₀, by rw [← hc, hce, smul_add]⟩
  · exfalso
    have hsub_mem : (c₀ - c₁) • (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) ∈ W := by
      have heq : (c₀ - c₁) • (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) =
          (2 : K) • (c₀ • b ⟨0, by omega⟩ + c₁ • b ⟨1, by omega⟩) -
            (c₀ + c₁) • (b ⟨0, by omega⟩ + b ⟨1, by omega⟩) := by
        module
      rw [heq, hc]
      exact W.sub_mem (W.smul_mem 2 hw) (W.smul_mem (c₀ + c₁) hpos)
    have hne_c : c₀ - c₁ ≠ 0 := sub_ne_zero.mpr hce
    have hbm := W.smul_mem (c₀ - c₁)⁻¹ hsub_mem
    rw [smul_smul, inv_mul_cancel₀ hne_c, one_smul] at hbm
    exact hneg hbm

/-- Canonical subalgebra decomposition (`main.tex:865`) for every subalgebra of a
finite-dimensional maximum-index solvable evolution algebra in block lower-triangular normal form
(`ringChar K ≠ 2`). -/
theorem subalgebra_structure_of_blockNormalForm {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    ∀ (n : ℕ) {A : Type*} [NonUnitalNonAssocRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
      Module.finrank K A = n →
      (b : Module.Basis (Fin n) K A) → IsNaturalBasis b →
      HasMaxSolvabilityIndex K A →
      ∀ {starts : Finset ℕ}, IsBlockLowerTriangularWithBlocks (structureMatrix b) starts →
      ∀ W : NonUnitalSubalgebra K A, IsCanonicalNormalFormSubalgebra b starts W := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ _ _ _ hdim b hb hmax starts hblocks W
    by_cases hn0 : n = 0
    · subst hn0
      have hsub : Subsingleton A := (Module.finrank_zero_iff (R := K)).mp hdim
      have hW_bot : W = ⊥ := Subsingleton.elim W ⊥
      rw [hW_bot]; exact isCanonicalNormalFormSubalgebra_bot b starts
    · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
      by_cases hW_bot : W = ⊥
      · rw [hW_bot]; exact isCanonicalNormalFormSubalgebra_bot b starts
      · by_cases h0_in : 0 ∈ starts
        · obtain ⟨hn2, hb0_sq, hb1_sq, hb1_rel⟩ := mul_self_leading_twoByTwo hblocks h0_in
          have h1_not : 1 ∉ starts := by simpa using (hblocks.1 0 h0_in).2
          have hW_abs : b ⟨0, hn_pos⟩ + b ⟨1, hn2⟩ ∈ W ∨
              b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩ ∈ W := by
            obtain ⟨w, hwW, hw_ne, hw_sq⟩ :=
              exists_nonzero_mul_self_eq_zero_of_subalgebra_ne_bot hmax.isSolvable hW_bot
            obtain ⟨k, hk⟩ | ⟨k, hk⟩ := (mem_span_pair_of_mul_self_eq_zero_tailTwo hn2 b hb
              hmax.isSolvable hmax hb1_rel hw_sq).imp
              (fun h ↦ Submodule.mem_span_singleton.mp h)
              (fun h ↦ Submodule.mem_span_singleton.mp h)
            · left
              have hk_ne : k ≠ 0 := fun h0 ↦ hw_ne (by rw [← hk, h0, zero_smul])
              have hmem := W.smul_mem k⁻¹ hwW
              rwa [← hk, smul_smul, inv_mul_cancel₀ hk_ne, one_smul] at hmem
            · right
              have hk_ne : k ≠ 0 := fun h0 ↦ hw_ne (by rw [← hk, h0, zero_smul])
              have hmem := W.smul_mem k⁻¹ hwW
              rwa [← hk, smul_smul, inv_mul_cancel₀ hk_ne, one_smul] at hmem
          by_cases hneg : b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩ ∈ W
          · obtain ⟨hI_ideal, hQ_dim, hQ_max⟩ :=
              twoByTwo_span_pair_ideal hn2 b hb hmax hblocks h0_in
            let I : Submodule K A :=
              Submodule.span K (b '' ({⟨0, hn_pos⟩, ⟨1, hn2⟩} : Set (Fin n)))
            let Q := IdealQuotient hI_ideal
            have : FiniteDimensional K Q :=
              Module.Finite.of_surjective (idealQuotientMk hI_ideal : A →ₗ[K] Q)
                (idealQuotientMk_surjective hI_ideal)
            let q₀ := quotientNaturalBasis b hI_ideal
            let q := q₀.reindex (tailTwoEquiv hn2)
            have hq : IsNaturalBasis q := fun i j hij ↦ by
              simp only [q, Module.Basis.reindex_apply]
              exact isNaturalBasis_quotientNaturalBasis b hb hI_ideal _ _
                fun h ↦ hij ((tailTwoEquiv hn2).symm.injective h)
            have hMQ : ∀ j r : Fin (n - 2),
                structureMatrix q j r =
                  structureMatrix b ⟨j.val + 2, by omega⟩ ⟨r.val + 2, by omega⟩ :=
              structureMatrix_quotientNaturalBasis_tailTwo hn2 b hI_ideal
            have hq_blocks := isBlockLowerTriangularWithBlocks_tailTwo_fwd hn2 hblocks h0_in
              (structureMatrix q) hMQ
            let W_Q : NonUnitalSubalgebra K Q := W.map (idealQuotientMk hI_ideal)
            obtain ⟨S_bas_Q, S_neg_Q, optPos_Q, hSneg_Q, hopt_Q, hdisj_Q, hdisj_optQ, hWQ_eq⟩ :=
              ih (n - 2) (by omega) hQ_dim q hq hQ_max hq_blocks W_Q
            have hq_lift : ∀ j : Fin (n - 2),
                q j = idealQuotientMk hI_ideal (b ⟨j.val + 2, by omega⟩) := fun j ↦ by
              simp only [q, q₀, Module.Basis.reindex_apply, quotientNaturalBasis_apply,
                tailTwoEquiv_symm_apply_coe]
            let liftIdx : Fin (n - 2) → Fin n := fun j ↦ ⟨j.val + 2, by omega⟩
            have hshift_starts : ∀ {r : ℕ}, r ∈ (starts.erase 0).image (· - 2) → r + 2 ∈ starts :=
              fun {r} hr ↦ by
                rcases Finset.mem_image.mp hr with ⟨s, hs, hsr⟩
                have hs0 := (Finset.mem_erase.mp hs).1
                have hs_in := (Finset.mem_erase.mp hs).2
                have hs1 : s ≠ 1 := fun h1 ↦ h1_not (h1 ▸ hs_in)
                have : s = r + 2 := by omega
                rwa [← this]
            have hSneg_shift : ∀ k ∈ S_neg_Q, k + 2 ∈ starts := fun k hk ↦
              hshift_starts (hSneg_Q k hk)
            let M_Q_lift : Submodule K A :=
              Submodule.span K (b '' (liftIdx '' S_bas_Q)) ⊔
              Submodule.span K {x : A | ∃ (k : ℕ) (hk : k + 1 < n), k ∈ (· + 2) '' S_neg_Q ∧
                x = b ⟨k, by omega⟩ - b ⟨k + 1, hk⟩} ⊔
              posBlockSubmodule b (optPos_Q.map (· + 2))
            have hMQ_map :
                M_Q_lift.map (idealQuotientMk hI_ideal : A →ₗ[K] Q) = W_Q.toSubmodule := by
              rw [hWQ_eq]
              dsimp only [M_Q_lift]
              rw [Submodule.map_sup, Submodule.map_sup, Submodule.map_span, Submodule.map_span]
              congr 1
              · congr 1
                · congr 1; ext v
                  simp only [Set.mem_image]
                  constructor
                  · rintro ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
                    exact ⟨j, hj, hq_lift j⟩
                  · rintro ⟨j, hj, rfl⟩
                    exact ⟨b (liftIdx j), ⟨liftIdx j, ⟨j, hj, rfl⟩, rfl⟩, (hq_lift j).symm⟩
                · congr 1; ext v
                  simp only [Set.mem_image]
                  constructor
                  · rintro ⟨_, ⟨k, hk, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
                    refine ⟨r, by omega, hr, ?_⟩
                    simp only [map_sub, hq_lift]; rfl
                  · rintro ⟨r, hr_lt, hr, rfl⟩
                    refine ⟨b ⟨r + 2, by omega⟩ - b ⟨r + 3, by omega⟩,
                      ⟨r + 2, by omega, ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
                    simp only [map_sub, hq_lift]; rfl
              · cases hopt : optPos_Q with
                | none => simp
                | some r =>
                  simp only [Option.map_some]
                  obtain ⟨hr_in, _, _, _⟩ := hopt_Q r hopt
                  have hr_lt : r + 1 < n - 2 := (hq_blocks.1 r hr_in).1
                  have hr2_lt : (r + 2) + 1 < n := by omega
                  rw [posBlockSubmodule_some b hr2_lt, posBlockSubmodule_some q hr_lt,
                    Submodule.map_span, Set.image_singleton, map_add,
                    hq_lift ⟨r, by omega⟩, hq_lift ⟨r + 1, hr_lt⟩]
                  rfl
            by_cases hpos : b ⟨0, hn_pos⟩ + b ⟨1, hn2⟩ ∈ W
            · have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
              have hb0_in : b ⟨0, hn_pos⟩ ∈ W := by
                have h2 := W.add_mem hpos hneg
                have hsm := W.smul_mem (2 : K)⁻¹ h2
                have heq : (2 : K)⁻¹ • ((b ⟨0, hn_pos⟩ + b ⟨1, hn2⟩) +
                    (b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩)) = b ⟨0, hn_pos⟩ := by
                  rw [show (b ⟨0, hn_pos⟩ + b ⟨1, hn2⟩) +
                      (b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩) = (2 : K) • b ⟨0, hn_pos⟩ by
                    rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
                rwa [heq] at hsm
              have hb1_in : b ⟨1, hn2⟩ ∈ W := by
                have h := W.sub_mem hpos hb0_in
                rwa [add_sub_cancel_left] at h
              have hI_le_W : I ≤ W.toSubmodule := by
                rw [Submodule.span_le]
                rintro _ ⟨i, rfl | rfl, rfl⟩ <;> assumption
              refine ⟨{⟨0, hn_pos⟩, ⟨1, hn2⟩} ∪ (liftIdx '' S_bas_Q),
                (· + 2) '' S_neg_Q, optPos_Q.map (· + 2), ?_, ?_, ?_, ?_, ?_⟩
              · rintro k ⟨r, hr, rfl⟩; exact hSneg_shift r hr
              · intro k hk
                rcases Option.map_eq_some_iff.mp hk with ⟨r, hr, rfl⟩
                obtain ⟨hr_in, hr_not, hs_lt, hr_lt⟩ := hopt_Q r hr
                refine ⟨hshift_starts hr_in, ?_, ?_, ?_⟩
                · rintro ⟨t, ht, hte⟩
                  dsimp only at hte
                  exact hr_not (by rw [show r = t by omega]; exact ht)
                · rintro s ((rfl | rfl) | ⟨j, hj, rfl⟩)
                  · dsimp; omega
                  · dsimp; omega
                  · dsimp [liftIdx]; have := hs_lt j hj; omega
                · rintro t ⟨s, hs, rfl⟩; dsimp only; have := hr_lt s hs; omega
              · rintro s ((rfl | rfl) | ⟨j, hj, rfl⟩) k ⟨r, hr, rfl⟩ <;> dsimp [liftIdx]
                · omega
                · omega
                · have := hdisj_Q j hj r hr; omega
              · rintro s ((rfl | rfl) | ⟨j, hj, rfl⟩) k hk
                · rcases Option.map_eq_some_iff.mp hk with ⟨r, _, rfl⟩; dsimp; omega
                · rcases Option.map_eq_some_iff.mp hk with ⟨r, _, rfl⟩; dsimp; omega
                · rcases Option.map_eq_some_iff.mp hk with ⟨r, hr, rfl⟩
                  have := hdisj_optQ j hj r hr; dsimp [liftIdx]; omega
              · have h_span_01 : Submodule.span K (b '' ({⟨0, hn_pos⟩, ⟨1, hn2⟩} ∪
                    (liftIdx '' S_bas_Q))) =
                    I ⊔ Submodule.span K (b '' (liftIdx '' S_bas_Q)) := by
                  rw [Set.image_union, Submodule.span_union]
                rw [h_span_01, sup_assoc, sup_assoc]
                have h_rhs : I ⊔ (Submodule.span K (b '' (liftIdx '' S_bas_Q)) ⊔
                    (Submodule.span K {x : A | ∃ (k : ℕ) (hk : k + 1 < n),
                      k ∈ (· + 2) '' S_neg_Q ∧ x = b ⟨k, by omega⟩ - b ⟨k + 1, hk⟩} ⊔
                    posBlockSubmodule b (optPos_Q.map (· + 2)))) =
                    I ⊔ M_Q_lift := by
                  dsimp only [M_Q_lift]; rw [sup_assoc]
                rw [h_rhs]
                refine le_antisymm ?_ (sup_le hI_le_W ?_)
                · intro x hx
                  have hx_map : idealQuotientMk hI_ideal x ∈
                      M_Q_lift.map (idealQuotientMk hI_ideal : A →ₗ[K] Q) := by
                    rw [hMQ_map]; exact NonUnitalSubalgebra.mem_map.mpr ⟨x, hx, rfl⟩
                  rcases Submodule.mem_map.mp hx_map with ⟨m, hm, hmx⟩
                  change idealQuotientMk hI_ideal m = idealQuotientMk hI_ideal x at hmx
                  have hdiff : x - m ∈ I :=
                    (idealQuotientMk_eq_zero_iff hI_ideal _).mp (by rw [map_sub, hmx, sub_self])
                  rw [show x = (x - m) + m from (sub_add_cancel x m).symm]
                  exact Submodule.mem_sup.mpr ⟨x - m, hdiff, m, hm, rfl⟩
                · intro x hx
                  have hx_map : idealQuotientMk hI_ideal x ∈ W_Q.toSubmodule := by
                    rw [← hMQ_map]; exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
                  rcases NonUnitalSubalgebra.mem_map.mp hx_map with ⟨w, hwW, hwx⟩
                  change idealQuotientMk hI_ideal w = idealQuotientMk hI_ideal x at hwx
                  have hdiff : x - w ∈ I :=
                    (idealQuotientMk_eq_zero_iff hI_ideal _).mp (by rw [map_sub, hwx, sub_self])
                  rw [show x = (x - w) + w from (sub_add_cancel x w).symm]
                  exact W.add_mem (hI_le_W hdiff) hwW
            · have hφ_zero : ∀ w ∈ W, b.repr w ⟨0, hn_pos⟩ + b.repr w ⟨1, hn2⟩ = 0 := by
                intro w hwW
                have hprod : w * (b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩) ∈ W :=
                  W.mul_mem hwW hneg
                have hprod_eq : w * (b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩) =
                    (b.repr w ⟨0, hn_pos⟩ + b.repr w ⟨1, hn2⟩) •
                      (b ⟨0, hn_pos⟩ + b ⟨1, hn2⟩) := by
                  have hrepr : w = ∑ i : Fin n, b.repr w i • b i := (b.sum_repr w).symm
                  conv_lhs => rw [hrepr]
                  rw [Finset.sum_mul, ← Finset.add_sum_erase Finset.univ _
                      (Finset.mem_univ (⟨0, hn_pos⟩ : Fin n))]
                  have h1m : (⟨1, hn2⟩ : Fin n) ∈
                      (Finset.univ : Finset (Fin n)).erase ⟨0, hn_pos⟩ :=
                    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩
                  rw [← Finset.add_sum_erase _ _ h1m, ← add_assoc]
                  have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, hn_pos⟩).erase
                      ⟨1, hn2⟩, (b.repr w i • b i) * (b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩) = 0 :=
                    Finset.sum_eq_zero fun i hi ↦ by
                      rcases Finset.mem_erase.mp hi with ⟨hi1, hi0'⟩
                      have hi0 := (Finset.mem_erase.mp hi0').1
                      rw [smul_mul_assoc, mul_sub, hb _ _ hi0, hb _ _ hi1, sub_zero, smul_zero]
                  have h01 : b ⟨0, hn_pos⟩ * b ⟨1, hn2⟩ = 0 :=
                    hb _ _ (Fin.ne_of_val_ne (by simp))
                  have h10 : b ⟨1, hn2⟩ * b ⟨0, hn_pos⟩ = 0 :=
                    hb _ _ (Fin.ne_of_val_ne (by simp))
                  rw [hrest, add_zero, smul_mul_assoc, mul_sub, h01, hb0_sq, sub_zero,
                    smul_mul_assoc, mul_sub, h10, hb1_sq, zero_sub, neg_neg, ← add_smul]
                by_contra hne0
                have hmem := W.smul_mem (b.repr w ⟨0, hn_pos⟩ + b.repr w ⟨1, hn2⟩)⁻¹ hprod
                rw [hprod_eq, smul_smul, inv_mul_cancel₀ hne0, one_smul] at hmem
                exact hpos hmem
              have hlift_W : ∀ x ∈ M_Q_lift, ∃ w ∈ W, x - w ∈ Submodule.span K
                  {b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩} := by
                intro x hx
                have hx_map : idealQuotientMk hI_ideal x ∈ W_Q.toSubmodule := by
                  rw [← hMQ_map]; exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
                rcases NonUnitalSubalgebra.mem_map.mp hx_map with ⟨w, hwW, hwx⟩
                change idealQuotientMk hI_ideal w = idealQuotientMk hI_ideal x at hwx
                have hdiff : x - w ∈ I :=
                  (idealQuotientMk_eq_zero_iff hI_ideal _).mp (by rw [map_sub, hwx, sub_self])
                have hdiff' : x - w ∈ Submodule.span K {b ⟨0, hn_pos⟩, b ⟨1, hn2⟩} := by
                  simpa [I, Set.image_pair] using hdiff
                rcases Submodule.mem_span_pair.mp hdiff' with ⟨c₀, c₁, hc⟩
                have hx_zero : b.repr x ⟨0, hn_pos⟩ + b.repr x ⟨1, hn2⟩ = 0 := by
                  have hM_zero : ∀ y ∈ M_Q_lift,
                      b.repr y ⟨0, hn_pos⟩ + b.repr y ⟨1, hn2⟩ = 0 := by
                    intro y hy
                    dsimp only [M_Q_lift] at hy
                    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
                    rcases Submodule.mem_sup.mp hy₁ with ⟨y₁₁, hy₁₁, y₁₂, hy₁₂, rfl⟩
                    have hz11 : b.repr y₁₁ ⟨0, hn_pos⟩ + b.repr y₁₁ ⟨1, hn2⟩ = 0 := by
                      refine Submodule.span_induction (p := fun z _ ↦
                          b.repr z ⟨0, hn_pos⟩ + b.repr z ⟨1, hn2⟩ = 0)
                        ?_ (by simp)
                        (fun _ _ _ _ ha hb' ↦ by
                          simp only [map_add, Finsupp.add_apply]; linear_combination ha + hb')
                        (fun r _ _ ha ↦ by
                          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
                          linear_combination r * ha) hy₁₁
                      rintro _ ⟨_, ⟨j, _, rfl⟩, rfl⟩
                      have hne0 : (⟨j.val + 2, by omega⟩ : Fin n) ≠ ⟨0, hn_pos⟩ :=
                        Fin.ne_of_val_ne (by simp)
                      have hne1 : (⟨j.val + 2, by omega⟩ : Fin n) ≠ ⟨1, hn2⟩ :=
                        Fin.ne_of_val_ne (by simp)
                      dsimp only [liftIdx]
                      simp [b.repr_self, Finsupp.single_eq_of_ne' hne0,
                        Finsupp.single_eq_of_ne' hne1]
                    have hz12 : b.repr y₁₂ ⟨0, hn_pos⟩ + b.repr y₁₂ ⟨1, hn2⟩ = 0 := by
                      refine Submodule.span_induction (p := fun z _ ↦
                          b.repr z ⟨0, hn_pos⟩ + b.repr z ⟨1, hn2⟩ = 0)
                        ?_ (by simp)
                        (fun _ _ _ _ ha hb' ↦ by
                          simp only [map_add, Finsupp.add_apply]; linear_combination ha + hb')
                        (fun r _ _ ha ↦ by
                          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
                          linear_combination r * ha) hy₁₂
                      rintro _ ⟨k, hk, ⟨r, _, hkr⟩, rfl⟩
                      dsimp only at hkr; subst hkr
                      have hne20 : (⟨r + 2, by omega⟩ : Fin n) ≠ ⟨0, hn_pos⟩ :=
                        Fin.ne_of_val_ne (by simp)
                      have hne21 : (⟨r + 2, by omega⟩ : Fin n) ≠ ⟨1, hn2⟩ :=
                        Fin.ne_of_val_ne (by simp)
                      have hne30 : (⟨r + 2 + 1, hk⟩ : Fin n) ≠ ⟨0, hn_pos⟩ :=
                        Fin.ne_of_val_ne (by simp)
                      have hne31 : (⟨r + 2 + 1, hk⟩ : Fin n) ≠ ⟨1, hn2⟩ :=
                        Fin.ne_of_val_ne (by simp)
                      simp [b.repr_self, Finsupp.single_eq_of_ne' hne20,
                        Finsupp.single_eq_of_ne' hne21, Finsupp.single_eq_of_ne' hne30,
                        Finsupp.single_eq_of_ne' hne31]
                    have hz2 : b.repr y₂ ⟨0, hn_pos⟩ + b.repr y₂ ⟨1, hn2⟩ = 0 := by
                      cases hopt : optPos_Q with
                      | none =>
                        have hy₂' : y₂ = 0 := by
                          simpa only [hopt, Option.map_none, posBlockSubmodule_none,
                            Submodule.mem_bot] using hy₂
                        subst hy₂'; simp
                      | some r =>
                        simp only [hopt, Option.map_some] at hy₂
                        obtain ⟨hr_in, _, _, _⟩ := hopt_Q r hopt
                        have hr_lt : r + 1 < n - 2 := (hq_blocks.1 r hr_in).1
                        have hr2_lt : (r + 2) + 1 < n := by omega
                        rw [posBlockSubmodule_some b hr2_lt] at hy₂
                        refine Submodule.span_induction (p := fun z _ ↦
                            b.repr z ⟨0, hn_pos⟩ + b.repr z ⟨1, hn2⟩ = 0)
                          ?_ (by simp)
                          (fun _ _ _ _ ha hb' ↦ by
                            simp only [map_add, Finsupp.add_apply]; linear_combination ha + hb')
                          (fun s _ _ ha ↦ by
                            simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
                            linear_combination s * ha) hy₂
                        rintro _ rfl
                        have hne20 : (⟨r + 2, by omega⟩ : Fin n) ≠ ⟨0, hn_pos⟩ :=
                          Fin.ne_of_val_ne (by simp)
                        have hne21 : (⟨r + 2, by omega⟩ : Fin n) ≠ ⟨1, hn2⟩ :=
                          Fin.ne_of_val_ne (by simp)
                        have hne30 : (⟨r + 2 + 1, hr2_lt⟩ : Fin n) ≠ ⟨0, hn_pos⟩ :=
                          Fin.ne_of_val_ne (by simp)
                        have hne31 : (⟨r + 2 + 1, hr2_lt⟩ : Fin n) ≠ ⟨1, hn2⟩ :=
                          Fin.ne_of_val_ne (by simp)
                        simp [b.repr_self, Finsupp.single_eq_of_ne' hne20,
                          Finsupp.single_eq_of_ne' hne21, Finsupp.single_eq_of_ne' hne30,
                          Finsupp.single_eq_of_ne' hne31]
                    simp only [map_add, Finsupp.add_apply]
                    linear_combination hz11 + hz12 + hz2
                  exact hM_zero x hx
                have hdiff0 := congrArg (fun y ↦ b.repr y ⟨0, hn_pos⟩) hc
                have hdiff1 := congrArg (fun y ↦ b.repr y ⟨1, hn2⟩) hc
                have hne01 : (⟨0, hn_pos⟩ : Fin n) ≠ ⟨1, hn2⟩ := Fin.ne_of_val_ne (by simp)
                have hne10 : (⟨1, hn2⟩ : Fin n) ≠ ⟨0, hn_pos⟩ := Fin.ne_of_val_ne (by simp)
                simp only [map_add, map_sub, map_smul, b.repr_self, Finsupp.add_apply,
                  Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne hne01, Finsupp.single_eq_of_ne hne10,
                  smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hdiff0 hdiff1
                have hw01 := hφ_zero w hwW
                have hc01 : c₀ + c₁ = 0 := by
                  rw [hdiff0, hdiff1]; linear_combination hx_zero - hw01
                refine ⟨w, hwW, Submodule.mem_span_singleton.mpr ⟨c₀, ?_⟩⟩
                rw [← hc, eq_neg_of_add_eq_zero_right hc01, neg_smul, smul_sub, sub_eq_add_neg]
              refine ⟨liftIdx '' S_bas_Q, insert 0 ((· + 2) '' S_neg_Q), optPos_Q.map (· + 2),
                ?_, ?_, ?_, ?_, ?_⟩
              · rintro k (rfl | ⟨r, hr, rfl⟩)
                · exact h0_in
                · exact hSneg_shift r hr
              · intro k hk
                rcases Option.map_eq_some_iff.mp hk with ⟨r, hr, rfl⟩
                obtain ⟨hr_in, hr_not, hs_lt, hr_lt⟩ := hopt_Q r hr
                refine ⟨hshift_starts hr_in, ?_, ?_, ?_⟩
                · rintro (h0 | ⟨t, ht, hte⟩)
                  · omega
                  · dsimp only at hte
                    exact hr_not (by rw [show r = t by omega]; exact ht)
                · rintro s ⟨j, hj, rfl⟩
                  dsimp [liftIdx]; have := hs_lt j hj; omega
                · rintro t (rfl | ⟨s, hs, rfl⟩)
                  · omega
                  · dsimp only; have := hr_lt s hs; omega
              · rintro s ⟨j, hj, rfl⟩ k (rfl | ⟨r, hr, rfl⟩) <;> dsimp [liftIdx]
                · omega
                · have := hdisj_Q j hj r hr; omega
              · rintro s ⟨j, hj, rfl⟩ k hk
                rcases Option.map_eq_some_iff.mp hk with ⟨r, hr, rfl⟩
                have := hdisj_optQ j hj r hr; dsimp [liftIdx]; omega
              · have h_span_neg : Submodule.span K {x : A | ∃ (k : ℕ) (hk : k + 1 < n),
                    k ∈ insert 0 ((· + 2) '' S_neg_Q) ∧ x = b ⟨k, by omega⟩ - b ⟨k + 1, hk⟩} =
                    Submodule.span K {b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩} ⊔
                    Submodule.span K {x : A | ∃ (k : ℕ) (hk : k + 1 < n),
                      k ∈ (· + 2) '' S_neg_Q ∧ x = b ⟨k, by omega⟩ - b ⟨k + 1, hk⟩} := by
                  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (Submodule.span_le.mpr ?_)
                    (Submodule.span_le.mpr ?_))
                  · rintro _ ⟨k, hk, rfl | ⟨r, hr, rfl⟩, rfl⟩
                    · exact Submodule.mem_sup_left (Submodule.subset_span rfl)
                    · exact Submodule.mem_sup_right (Submodule.subset_span
                        ⟨r + 2, hk, ⟨r, hr, rfl⟩, rfl⟩)
                  · rintro _ rfl
                    exact Submodule.subset_span ⟨0, by omega, Or.inl rfl, rfl⟩
                  · rintro _ ⟨k, hk, hk_in, rfl⟩
                    exact Submodule.subset_span ⟨k, hk, Or.inr hk_in, rfl⟩
                rw [h_span_neg]
                have h_reassoc : Submodule.span K (b '' (liftIdx '' S_bas_Q)) ⊔
                    (Submodule.span K {b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩} ⊔
                      Submodule.span K {x : A | ∃ (k : ℕ) (hk : k + 1 < n),
                        k ∈ (· + 2) '' S_neg_Q ∧ x = b ⟨k, by omega⟩ - b ⟨k + 1, hk⟩}) ⊔
                    posBlockSubmodule b (optPos_Q.map (· + 2)) =
                    Submodule.span K {b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩} ⊔ M_Q_lift := by
                  dsimp only [M_Q_lift]; ac_rfl
                rw [h_reassoc]
                refine le_antisymm ?_ (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
                    hneg)) ?_)
                · intro x hx
                  have hx_map : idealQuotientMk hI_ideal x ∈
                      M_Q_lift.map (idealQuotientMk hI_ideal : A →ₗ[K] Q) := by
                    rw [hMQ_map]; exact NonUnitalSubalgebra.mem_map.mpr ⟨x, hx, rfl⟩
                  rcases Submodule.mem_map.mp hx_map with ⟨m, hm, hmx⟩
                  change idealQuotientMk hI_ideal m = idealQuotientMk hI_ideal x at hmx
                  rcases hlift_W m hm with ⟨w_m, hw_mW, hm_diff⟩
                  have hx_diff : x - w_m ∈ Submodule.span K {b ⟨0, hn_pos⟩, b ⟨1, hn2⟩} := by
                    have h1 : idealQuotientMk hI_ideal (x - w_m) = 0 := by
                      have : x - w_m = (x - m) + (m - w_m) := by abel
                      have hxm : idealQuotientMk hI_ideal (x - m) = 0 := by
                        rw [map_sub, hmx, sub_self]
                      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm_diff
                      have hmwI : m - w_m ∈ I := by
                        rw [← hc]
                        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
                          (Submodule.subset_span ⟨⟨0, hn_pos⟩, Or.inl rfl, rfl⟩)
                          (Submodule.subset_span ⟨⟨1, hn2⟩, Or.inr rfl, rfl⟩))
                      rw [this, map_add, hxm, (idealQuotientMk_eq_zero_iff hI_ideal _).mpr hmwI,
                        zero_add]
                    have hI := (idealQuotientMk_eq_zero_iff hI_ideal _).mp h1
                    simpa [I, Set.image_pair] using hI
                  rcases Submodule.mem_span_pair.mp hx_diff with ⟨c₀, c₁, hc⟩
                  have hx_w_eq : x - w_m = c₀ • (b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩) := by
                    have h0 : b.repr (x - w_m) ⟨0, hn_pos⟩ +
                        b.repr (x - w_m) ⟨1, hn2⟩ = 0 := by
                      have hxw := hφ_zero x hx
                      have hww := hφ_zero w_m hw_mW
                      simp only [map_sub, Finsupp.sub_apply]
                      linear_combination hxw - hww
                    have hc0 := congrArg (fun y ↦ b.repr y ⟨0, hn_pos⟩) hc
                    have hc1 := congrArg (fun y ↦ b.repr y ⟨1, hn2⟩) hc
                    have hne01 : (⟨0, hn_pos⟩ : Fin n) ≠ ⟨1, hn2⟩ := Fin.ne_of_val_ne (by simp)
                    have hne10 : (⟨1, hn2⟩ : Fin n) ≠ ⟨0, hn_pos⟩ := Fin.ne_of_val_ne (by simp)
                    simp only [map_add, map_sub, map_smul, b.repr_self, Finsupp.add_apply,
                      Finsupp.smul_apply, Finsupp.single_eq_same,
                      Finsupp.single_eq_of_ne hne01, Finsupp.single_eq_of_ne hne10,
                      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hc0 hc1
                    have hc01 : c₀ + c₁ = 0 := by
                      rw [hc0, hc1]; simpa only [map_sub, Finsupp.sub_apply] using h0
                    rw [← hc, eq_neg_of_add_eq_zero_right hc01, neg_smul, smul_sub,
                      sub_eq_add_neg]
                  have hsub_tot : x - m ∈ Submodule.span K {b ⟨0, hn_pos⟩ - b ⟨1, hn2⟩} := by
                    rw [show x - m = (x - w_m) - (m - w_m) by abel]
                    exact Submodule.sub_mem _
                      (Submodule.mem_span_singleton.mpr ⟨c₀, hx_w_eq.symm⟩) hm_diff
                  rw [show x = (x - m) + m from (sub_add_cancel x m).symm]
                  exact Submodule.mem_sup.mpr ⟨x - m, hsub_tot, m, hm, rfl⟩
                · intro x hx
                  rcases hlift_W x hx with ⟨w_x, hw_xW, hx_diff⟩
                  rw [show x = (x - w_x) + w_x from (sub_add_cancel x w_x).symm]
                  exact W.add_mem ((Submodule.span_le.mpr
                    (Set.singleton_subset_iff.mpr hneg)) hx_diff) hw_xW
          · have hpos : b ⟨0, hn_pos⟩ + b ⟨1, hn2⟩ ∈ W := hW_abs.resolve_right hneg
            have hW_eq := eq_span_add_of_zero_mem_starts_sub_notMem hchar hn2 b hb hmax.isSolvable
              hmax hblocks h0_in hpos hneg
            refine ⟨∅, ∅, some 0, fun _ h ↦ h.elim, fun k hk ↦ ?_, fun _ h ↦ h.elim,
              fun _ h ↦ h.elim, ?_⟩
            · have hk0 : k = 0 := (Option.some.inj hk).symm
              subst hk0
              exact ⟨h0_in, fun h ↦ h, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
            · have hsp_empty : Submodule.span K {x : A | ∃ (k : ℕ) (hk : k + 1 < n),
                  k ∈ (∅ : Set ℕ) ∧ x = b ⟨k, by omega⟩ - b ⟨k + 1, hk⟩} = ⊥ := by
                rw [Submodule.span_eq_bot]; rintro _ ⟨_, _, hk, _⟩; exact hk.elim
              rw [Set.image_empty, Submodule.span_empty, hsp_empty, bot_sup_eq, bot_sup_eq,
                hW_eq, posBlockSubmodule_some b hn2]
        · have hb0_sq : b ⟨0, hn_pos⟩ * b ⟨0, hn_pos⟩ = 0 :=
            mul_self_leading_zero hn_pos hblocks h0_in
          have hb0_mem : b ⟨0, hn_pos⟩ ∈ W :=
            mem_of_ne_bot_tailOne hn_pos b hb hmax.isSolvable hmax hb0_sq hW_bot
          let I : Submodule K A := Submodule.span K (b '' ({⟨0, hn_pos⟩} : Set (Fin n)))
          have hI_ideal : IsTwoSidedIdealSubmodule K I :=
            isTwoSidedIdealSubmodule_span_image_of_closed b hb fun i hi ↦ by
              simp only [Set.mem_singleton_iff] at hi; subst hi; rw [hb0_sq]
              exact Submodule.zero_mem _
          have hI_le_W : I ≤ W.toSubmodule := by
            rw [Submodule.span_le]
            rintro _ ⟨i, hi, rfl⟩
            simp only [Set.mem_singleton_iff] at hi; rw [hi]; exact hb0_mem
          by_cases hn1 : n = 1
          · have hI_top : I = ⊤ := by
              rw [eq_top_iff]; intro x _
              have hx := (b.sum_repr x).symm
              rw [hx]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
              rw [show i = ⟨0, hn_pos⟩ from Fin.ext (by omega)]
              exact Submodule.subset_span ⟨⟨0, hn_pos⟩, rfl, rfl⟩
            have hW_top : W.toSubmodule = ⊤ := eq_top_iff.mpr (hI_top ▸ hI_le_W)
            refine ⟨{⟨0, hn_pos⟩}, ∅, none, fun _ h ↦ h.elim, fun _ h ↦ by simp at h,
              fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ by simp at h, ?_⟩
            rw [hW_top, ← hI_top]; simp [I]
          · have hn2 : 2 ≤ n := by omega
            let Q := IdealQuotient hI_ideal
            have : FiniteDimensional K Q :=
              Module.Finite.of_surjective (idealQuotientMk hI_ideal : A →ₗ[K] Q)
                (idealQuotientMk_surjective hI_ideal)
            have hI_dim : Module.finrank K ↥I = 1 := by
              rw [show I = Submodule.span K {b ⟨0, hn_pos⟩} by simp [I],
                finrank_span_singleton (b.ne_zero _)]
            have hQ_dim : Module.finrank K Q = n - 1 := by
              have htot := Submodule.finrank_quotient_add_finrank I
              change Module.finrank K Q + Module.finrank K ↥I = Module.finrank K A at htot
              omega
            have hI_der : derivedSeries K A (n - 1) = I := by
              rw [← hdim]
              exact eq_derivedSeries_of_finrank_ideal hmax hI_ideal (by omega)
                (by rw [hdim]; omega) hI_dim
            have hmax_n : IsSolvableOfIndex K A (n + 1) := by
              have h := hmax; rwa [hasMaxSolvabilityIndex_iff, hdim] at h
            have hI_der_ideal : IsTwoSidedIdealSubmodule K (derivedSeries K A (n - 1)) :=
              hI_der ▸ hI_ideal
            have hQ_crit := isSolvableOfIndex_idealQuotient_derivedSeries hmax_n
              (by omega : 1 ≤ n) (by omega : n < n + 1) hI_der_ideal
            have hQ_max : HasMaxSolvabilityIndex K Q := by
              rw [hasMaxSolvabilityIndex_iff, hQ_dim, show n - 1 + 1 = n by omega]
              exact (isSolvableOfIndex_idealQuotient_eq_iff hI_der hI_der_ideal hI_ideal).mp
                hQ_crit.2
            let q₀ := quotientNaturalBasis b hI_ideal
            let q := q₀.reindex (tailOneEquiv hn_pos)
            have hq : IsNaturalBasis q := fun i j hij ↦ by
              simp only [q, Module.Basis.reindex_apply]
              exact isNaturalBasis_quotientNaturalBasis b hb hI_ideal _ _
                fun h ↦ hij ((tailOneEquiv hn_pos).symm.injective h)
            have hMQ : ∀ j r : Fin (n - 1),
                structureMatrix q j r =
                  structureMatrix b ⟨j.val + 1, by omega⟩ ⟨r.val + 1, by omega⟩ :=
              structureMatrix_quotientNaturalBasis_tailOne hn_pos b hI_ideal
            have hq_blocks := isBlockLowerTriangularWithBlocks_tailOne_fwd hblocks h0_in
              (structureMatrix q) hMQ
            let W_Q : NonUnitalSubalgebra K Q := W.map (idealQuotientMk hI_ideal)
            obtain ⟨S_bas_Q, S_neg_Q, optPos_Q, hSneg_Q, hopt_Q, hdisj_Q, hdisj_optQ, hWQ_eq⟩ :=
              ih (n - 1) (by omega) hQ_dim q hq hQ_max hq_blocks W_Q
            have hq_lift : ∀ j : Fin (n - 1),
                q j = idealQuotientMk hI_ideal (b ⟨j.val + 1, by omega⟩) := fun j ↦ by
              simp only [q, q₀, Module.Basis.reindex_apply, quotientNaturalBasis_apply,
                tailOneEquiv_symm_apply_coe]
            let liftIdx : Fin (n - 1) → Fin n := fun j ↦ ⟨j.val + 1, by omega⟩
            have hshift_starts : ∀ {r : ℕ}, r ∈ starts.image (· - 1) → r + 1 ∈ starts :=
              fun {r} hr ↦ by
                rcases Finset.mem_image.mp hr with ⟨s, hs, hsr⟩
                have hs0 : s ≠ 0 := fun h0 ↦ h0_in (h0 ▸ hs)
                have : s = r + 1 := by omega
                rwa [← this]
            have hSneg_shift : ∀ k ∈ S_neg_Q, k + 1 ∈ starts := fun k hk ↦
              hshift_starts (hSneg_Q k hk)
            let M_Q_lift : Submodule K A :=
              Submodule.span K (b '' (liftIdx '' S_bas_Q)) ⊔
              Submodule.span K {x : A | ∃ (k : ℕ) (hk : k + 1 < n), k ∈ (· + 1) '' S_neg_Q ∧
                x = b ⟨k, by omega⟩ - b ⟨k + 1, hk⟩} ⊔
              posBlockSubmodule b (optPos_Q.map (· + 1))
            have hMQ_map :
                M_Q_lift.map (idealQuotientMk hI_ideal : A →ₗ[K] Q) = W_Q.toSubmodule := by
              rw [hWQ_eq]
              dsimp only [M_Q_lift]
              rw [Submodule.map_sup, Submodule.map_sup, Submodule.map_span, Submodule.map_span]
              congr 1
              · congr 1
                · congr 1; ext v
                  simp only [Set.mem_image]
                  constructor
                  · rintro ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
                    exact ⟨j, hj, hq_lift j⟩
                  · rintro ⟨j, hj, rfl⟩
                    exact ⟨b (liftIdx j), ⟨liftIdx j, ⟨j, hj, rfl⟩, rfl⟩, (hq_lift j).symm⟩
                · congr 1; ext v
                  simp only [Set.mem_image]
                  constructor
                  · rintro ⟨_, ⟨k, hk, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
                    refine ⟨r, by omega, hr, ?_⟩
                    simp only [map_sub, hq_lift]; rfl
                  · rintro ⟨r, hr_lt, hr, rfl⟩
                    refine ⟨b ⟨r + 1, by omega⟩ - b ⟨r + 2, by omega⟩,
                      ⟨r + 1, by omega, ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
                    simp only [map_sub, hq_lift]; rfl
              · cases hopt : optPos_Q with
                | none => simp
                | some r =>
                  simp only [Option.map_some]
                  obtain ⟨hr_in, _, _, _⟩ := hopt_Q r hopt
                  have hr_lt : r + 1 < n - 1 := (hq_blocks.1 r hr_in).1
                  have hr1_lt : (r + 1) + 1 < n := by omega
                  rw [posBlockSubmodule_some b hr1_lt, posBlockSubmodule_some q hr_lt,
                    Submodule.map_span, Set.image_singleton, map_add,
                    hq_lift ⟨r, by omega⟩, hq_lift ⟨r + 1, hr_lt⟩]
                  rfl
            refine ⟨insert ⟨0, hn_pos⟩ (liftIdx '' S_bas_Q),
              (· + 1) '' S_neg_Q, optPos_Q.map (· + 1), ?_, ?_, ?_, ?_, ?_⟩
            · rintro k ⟨r, hr, rfl⟩; exact hSneg_shift r hr
            · intro k hk
              rcases Option.map_eq_some_iff.mp hk with ⟨r, hr, rfl⟩
              obtain ⟨hr_in, hr_not, hs_lt, hr_lt⟩ := hopt_Q r hr
              refine ⟨hshift_starts hr_in, ?_, ?_, ?_⟩
              · rintro ⟨t, ht, hte⟩
                dsimp only at hte
                exact hr_not (by rw [show r = t by omega]; exact ht)
              · rintro s (rfl | ⟨j, hj, rfl⟩)
                · dsimp; omega
                · dsimp [liftIdx]; have := hs_lt j hj; omega
              · rintro t ⟨s, hs, rfl⟩; dsimp only; have := hr_lt s hs; omega
            · rintro s (rfl | ⟨j, hj, rfl⟩) k ⟨r, hr, rfl⟩ <;> dsimp [liftIdx]
              · omega
              · have := hdisj_Q j hj r hr; omega
            · rintro s (rfl | ⟨j, hj, rfl⟩) k hk
              · rcases Option.map_eq_some_iff.mp hk with ⟨r, _, rfl⟩; dsimp; omega
              · rcases Option.map_eq_some_iff.mp hk with ⟨r, hr, rfl⟩
                have := hdisj_optQ j hj r hr; dsimp [liftIdx]; omega
            · have h_span_0 : Submodule.span K (b '' (insert ⟨0, hn_pos⟩
                  (liftIdx '' S_bas_Q))) =
                  I ⊔ Submodule.span K (b '' (liftIdx '' S_bas_Q)) := by
                rw [Set.image_insert_eq, ← Set.singleton_union, Submodule.span_union]; simp [I]
              rw [h_span_0, sup_assoc, sup_assoc]
              have h_rhs : I ⊔ (Submodule.span K (b '' (liftIdx '' S_bas_Q)) ⊔
                  (Submodule.span K {x : A | ∃ (k : ℕ) (hk : k + 1 < n),
                    k ∈ (· + 1) '' S_neg_Q ∧ x = b ⟨k, by omega⟩ - b ⟨k + 1, hk⟩} ⊔
                  posBlockSubmodule b (optPos_Q.map (· + 1)))) =
                  I ⊔ M_Q_lift := by
                dsimp only [M_Q_lift]; rw [sup_assoc]
              rw [h_rhs]
              refine le_antisymm ?_ (sup_le hI_le_W ?_)
              · intro x hx
                have hx_map : idealQuotientMk hI_ideal x ∈
                    M_Q_lift.map (idealQuotientMk hI_ideal : A →ₗ[K] Q) := by
                  rw [hMQ_map]; exact NonUnitalSubalgebra.mem_map.mpr ⟨x, hx, rfl⟩
                rcases Submodule.mem_map.mp hx_map with ⟨m, hm, hmx⟩
                change idealQuotientMk hI_ideal m = idealQuotientMk hI_ideal x at hmx
                have hdiff : x - m ∈ I :=
                  (idealQuotientMk_eq_zero_iff hI_ideal _).mp (by rw [map_sub, hmx, sub_self])
                rw [show x = (x - m) + m from (sub_add_cancel x m).symm]
                exact Submodule.mem_sup.mpr ⟨x - m, hdiff, m, hm, rfl⟩
              · intro x hx
                have hx_map : idealQuotientMk hI_ideal x ∈ W_Q.toSubmodule := by
                  rw [← hMQ_map]; exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
                rcases NonUnitalSubalgebra.mem_map.mp hx_map with ⟨w, hwW, hwx⟩
                change idealQuotientMk hI_ideal w = idealQuotientMk hI_ideal x at hwx
                have hdiff : x - w ∈ I :=
                  (idealQuotientMk_eq_zero_iff hI_ideal _).mp (by rw [map_sub, hwx, sub_self])
                rw [show x = (x - w) + w from (sub_add_cancel x w).symm]
                exact W.add_mem (hI_le_W hdiff) hwW

end SubalgebraStructure

end Papers.arxiv_2502_05619
end
