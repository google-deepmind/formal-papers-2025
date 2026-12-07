module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   common independent set", arXiv:2501.04342v3, https://arxiv.org/abs/2501.04342v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04342.Preliminaries

import Mathlib.Order.Zorn

/-!
# Fundamental-Circuit Exchanges and Key Delta-System Lemma

This module formalizes Section 2.1 (Fact 2.1) and Sections 3.1–3.2 of Attila Joó, *Hindrance from
a wasteful common independent set* (`arXiv:2501.04342v3`), establishing `< cof τ`-additivity of the
non-stationary ideal, fundamental-circuit exchange formulas, and the key $\Delta$-system extraction
lemma for fundamental circuits:

* **Non-stationary ideal additivity**: unions of strictly fewer than `Order.cof τ` non-stationary
  subsets of a well-founded linear order `τ` with `Order.cof τ ≠ ℵ₀` remain non-stationary
  (`not_isStationary_iUnion`, `not_isStationary_biUnion`).
* **Fundamental-circuit exchange formulas**: uniqueness and symmetric-difference bounds for
  circuits and fundamental circuits under single-element and finite-set basis exchanges
  (`unique_isCircuit_sdiff_singleton_of_indep`, `fundCircuit_exchange`,
  `exists_isCircuit_sdiff_finset_of_le`).
* **Key $\Delta$-system lemma**: if `B` is a basis of a finitary matroid `M`, `H ⊆ M.E \ B` has
  uncountable regular cardinality `κ`, and `B'` has cardinality `< κ` and meets every fundamental
  circuit `M.fundCircuit e B` for `e ∈ H`, then some `eStar ∈ H` belongs to the kernel `K` of a
  `κ`-sized $\Delta$-system `𝒟` of `M`-circuits contained in `⋃ e ∈ H, M.fundCircuit e B` with
  `K ⊆ M.fundCircuit eStar B \ B'` (`exists_deltaSystem_isCircuit_of_inter_lt`).

## Main declarations

* `Papers.arxiv_2501_04342.not_isStationary_iUnion`,
  `Papers.arxiv_2501_04342.not_isStationary_biUnion`
* `Papers.arxiv_2501_04342.unique_isCircuit_sdiff_singleton_of_indep`,
  `Papers.arxiv_2501_04342.fundCircuit_exchange`,
  `Papers.arxiv_2501_04342.exists_isCircuit_sdiff_finset_of_le`
* `Papers.arxiv_2501_04342.exists_deltaSystem_isCircuit_of_inter_lt`

## Source correspondence

* `quasi_hindrance.tex`:
  * Section 2.1 (`Set theory`), Fact 2.1:
    `not_isStationary_iUnion`, `not_isStationary_biUnion`.
  * Section 3.1 (`Fundamental circuits`): Lemma 3.1 `unique_isCircuit_sdiff_singleton_of_indep`;
    Corollary 3.2 `fundCircuit_exchange`; Lemma 3.3 `exists_isCircuit_sdiff_finset_of_le`.
  * Section 3.2 (`Finding a suitable Delta-system`), Lemma 3.4 and Claim 3.5:
    `exists_deltaSystem_isCircuit_of_inter_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open Cardinal Ordinal Order Set
open scoped Matroid

namespace Papers.arxiv_2501_04342

section NonStationaryUnion

/-- If `τ` is a well-founded linear order with `Order.cof τ ≠ ℵ₀`, then the union of strictly
fewer than `Order.cof τ` non-stationary subsets of `τ` is non-stationary. -/
theorem not_isStationary_iUnion.{u, v} {τ : Type u} [LinearOrder τ] [WellFoundedLT τ]
    (hτ : Order.cof τ ≠ ℵ₀) {ι : Type v}
    (hι : Cardinal.lift.{u, v} #ι < Cardinal.lift.{v, u} (Order.cof τ))
    {S : ι → Set τ} (hS : ∀ i, ¬ IsStationary (S i)) :
    ¬ IsStationary (⋃ i, S i) := by
  rw [Order.isStationary_iff_compl_notMem_clubFilter hτ, Set.compl_iUnion, ← Set.sInter_range]
  push Not
  refine Order.sInter_mem_clubFilter hτ (Cardinal.lift_lt.mp (mk_range_le_lift.trans_lt hι)) ?_
  rintro _ ⟨i, rfl⟩
  exact not_not.mp ((Order.isStationary_iff_compl_notMem_clubFilter hτ).not.mp (hS i))

/-- Bounded-index version of `not_isStationary_iUnion`: the union of non-stationary subsets
indexed by `A : Set ι` of cardinality `< Order.cof τ` is non-stationary. -/
theorem not_isStationary_biUnion.{u, v} {τ : Type u} [LinearOrder τ] [WellFoundedLT τ]
    (hτ : Order.cof τ ≠ ℵ₀) {ι : Type v} {A : Set ι}
    (hA : Cardinal.lift.{u, v} #A < Cardinal.lift.{v, u} (Order.cof τ))
    {S : ι → Set τ} (hS : ∀ i ∈ A, ¬ IsStationary (S i)) :
    ¬ IsStationary (⋃ i ∈ A, S i) := by
  rw [Set.biUnion_eq_iUnion]
  exact not_isStationary_iUnion hτ hA (fun i ↦ hS i.1 i.2)

end NonStationaryUnion

section FundCircuitExchange

variable {α : Type*} {M : Matroid α} {B C C₀ C₁ F : Set α} {e e₀ e₁ f : α}

/-- If `C₀, C₁` are circuits of `M`, `f ∈ C₀ ∩ C₁`, `e₀ ∈ C₀ \ C₁`, `e₁ ∈ C₁ \ C₀`, and
`(C₀ ∪ C₁) \ {e₀, e₁}` is independent in `M`, then there is a unique circuit
`C ⊆ (C₀ ∪ C₁) \ {f}`, and moreover `symmDiff C₀ C₁ ⊆ C`. -/
theorem unique_isCircuit_sdiff_singleton_of_indep (hC₀ : M.IsCircuit C₀) (hC₁ : M.IsCircuit C₁)
    (hf₀ : f ∈ C₀) (hf₁ : f ∈ C₁) (he₀ : e₀ ∈ C₀) (he₀' : e₀ ∉ C₁) (he₁ : e₁ ∈ C₁)
    (he₁' : e₁ ∉ C₀) (hind : M.Indep ((C₀ ∪ C₁) \ {e₀, e₁})) :
    (∃! C, M.IsCircuit C ∧ C ⊆ (C₀ ∪ C₁) \ {f}) ∧
      ∀ C, M.IsCircuit C → C ⊆ (C₀ ∪ C₁) \ {f} → symmDiff C₀ C₁ ⊆ C := by
  let I := (C₀ ∪ C₁) \ {e₀, e₁}
  have hne : C₀ ≠ C₁ := fun h ↦ he₀' (h ▸ he₀)
  have he₀₁ : e₀ ≠ e₁ := fun h ↦ he₀' (h ▸ he₁)
  have hC₀_eq : C₀ = M.fundCircuit e₀ I := by
    refine hC₀.eq_fundCircuit_of_subset hind fun x hx ↦ ?_
    by_cases hxe₀ : x = e₀
    · rw [hxe₀]; exact mem_insert e₀ I
    · refine mem_insert_of_mem e₀ ⟨Or.inl hx, ?_⟩
      rintro (rfl | rfl)
      · exact hxe₀ rfl
      · exact he₁' hx
  have hC₁_eq : C₁ = M.fundCircuit e₁ I := by
    refine hC₁.eq_fundCircuit_of_subset hind fun x hx ↦ ?_
    by_cases hxe₁ : x = e₁
    · rw [hxe₁]; exact mem_insert e₁ I
    · refine mem_insert_of_mem e₁ ⟨Or.inr hx, ?_⟩
      rintro (rfl | rfl)
      · exact he₀' hx
      · exact hxe₁ rfl
  have hf_not_e : f ≠ e₀ ∧ f ≠ e₁ := ⟨fun h ↦ he₀' (h ▸ hf₁), fun h ↦ he₁' (h ▸ hf₀)⟩
  have hI'_ind : M.Indep (insert e₁ (I \ {f})) := by
    have he₁I : e₁ ∉ I := fun h ↦ h.2 (Or.inr rfl)
    have he₁cl : e₁ ∈ M.closure I := by
      refine M.closure_subset_closure (show C₁ \ {e₁} ⊆ I from fun x hx ↦ ⟨Or.inr hx.1, ?_⟩)
        (hC₁.mem_closure_sdiff_singleton_of_mem he₁)
      rintro (rfl | rfl)
      · exact he₀' hx.1
      · exact hx.2 rfl
    have hmem : f ∈ M.fundCircuit e₁ I := hC₁_eq ▸ hf₁
    rw [hind.mem_fundCircuit_iff he₁cl he₁I] at hmem
    change M.Indep (insert e₁ I \ {f}) at hmem
    rwa [← insert_sdiff_singleton_comm hf_not_e.2.symm] at hmem
  have hsub_contains : ∀ C, M.IsCircuit C → C ⊆ (C₀ ∪ C₁) \ {f} →
      e₀ ∈ C ∧ e₁ ∈ C := by
    intro C hC hCsub
    have hnot_sub_I : ¬ C ⊆ I := fun h ↦ hC.not_indep (hind.subset h)
    have hit : (C ∩ {e₀, e₁}).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty.symm] at hem
      exact hnot_sub_I fun x hx ↦ ⟨(hCsub hx).1, fun hpair ↦ hem.notMem_of_mem_left hx hpair⟩
    have hno_single : ∀ {a b : α} {Ca : Set α}, ({e₀, e₁} : Set α) ⊆ {a, b} →
        Ca = M.fundCircuit a I → f ∈ Ca → a ∈ C → b ∉ C → False := by
      intro a b Ca hab hCa_eq hfCa _haC hbC
      have hCins : C ⊆ insert a I := fun x hx ↦ by
        by_cases hxa : x = a
        · rw [hxa]; exact mem_insert a I
        · refine mem_insert_of_mem a ⟨(hCsub hx).1, ?_⟩
          intro hpair
          rcases hab hpair with rfl | rfl
          · exact hxa rfl
          · exact hbC hx
      have hCeq : C = M.fundCircuit a I := hC.eq_fundCircuit_of_subset hind hCins
      have hfC : f ∈ C := hCeq.symm ▸ hCa_eq ▸ hfCa
      exact (hCsub hfC).2 rfl
    by_cases he₀C : e₀ ∈ C
    · by_cases he₁C : e₁ ∈ C
      · exact ⟨he₀C, he₁C⟩
      · exact False.elim (hno_single Subset.rfl hC₀_eq hf₀ he₀C he₁C)
    · have he₁C : e₁ ∈ C := by
        rcases hit with ⟨x, hxC, rfl | rfl⟩
        · exact False.elim (he₀C hxC)
        · exact hxC
      have hswap : ({e₀, e₁} : Set α) ⊆ {e₁, e₀} := fun z hz ↦ hz.symm
      exact False.elim (hno_single hswap hC₁_eq hf₁ he₁C he₀C)
  have hunique : ∃! C, M.IsCircuit C ∧ C ⊆ (C₀ ∪ C₁) \ {f} := by
    obtain ⟨C, hCsub, hC⟩ := hC₀.elimination hC₁ hne f
    refine ⟨C, ⟨hC, hCsub⟩, fun C' ⟨hC', hC'sub⟩ ↦ ?_⟩
    obtain ⟨he₀C, he₁C⟩ := hsub_contains C hC hCsub
    obtain ⟨he₀C', he₁C'⟩ := hsub_contains C' hC' hC'sub
    have hsub_ins : ∀ D, D ⊆ (C₀ ∪ C₁) \ {f} → D ⊆ insert e₀ (insert e₁ (I \ {f})) := by
      intro D hD x hx
      by_cases hxe₀ : x = e₀
      · rw [hxe₀]; exact mem_insert e₀ _
      · refine mem_insert_of_mem e₀ ?_
        by_cases hxe₁ : x = e₁
        · rw [hxe₁]; exact mem_insert e₁ _
        · exact mem_insert_of_mem e₁ ⟨⟨(hD hx).1, fun h ↦ h.elim hxe₀ hxe₁⟩, (hD hx).2⟩
    rw [hC.eq_fundCircuit_of_subset hI'_ind (hsub_ins C hCsub),
      hC'.eq_fundCircuit_of_subset hI'_ind (hsub_ins C' hC'sub)]
  refine ⟨hunique, fun C hC hCsub ↦ ?_⟩
  have hmem_left : ∀ e₀' ∈ C₀ \ C₁, e₀' ∈ C := by
    intro e₀' ⟨he₀'C₀, he₀'C₁⟩
    by_cases heq : e₀' = e₀
    · exact heq ▸ (hsub_contains C hC hCsub).1
    · have hind' : M.Indep ((C₀ ∪ C₁) \ {e₀', e₁}) := by
        have heqI : (C₀ ∪ C₁) \ {e₀', e₁} = insert e₀ I \ {e₀'} := by
          ext z; simp only [I, mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_union, not_or]
          by_cases hz0 : z = e₀
          · subst hz0; simp [he₀, Ne.symm heq, he₀₁]
          · tauto
        rw [heqI]
        have he₀I : e₀ ∉ I := fun h ↦ h.2 (Or.inl rfl)
        have he₀cl : e₀ ∈ M.closure I := by
          refine M.closure_subset_closure (show C₀ \ {e₀} ⊆ I from fun z hz ↦ ⟨Or.inl hz.1, ?_⟩)
            (hC₀.mem_closure_sdiff_singleton_of_mem he₀)
          rintro (rfl | rfl)
          · exact hz.2 rfl
          · exact he₁' hz.1
        exact (hind.mem_fundCircuit_iff he₀cl he₀I).mp (hC₀_eq ▸ he₀'C₀)
      have he₀'C₀_ex : ∀ C', M.IsCircuit C' → C' ⊆ (C₀ ∪ C₁) \ {f} → e₀' ∈ C' ∧ e₁ ∈ C' := by
        intro C' hC' hC'sub
        have he₁C' : e₁ ∈ C' := (hsub_contains C' hC' hC'sub).2
        have hnot_sub_I' : ¬ C' ⊆ (C₀ ∪ C₁) \ {e₀', e₁} := fun h ↦ hC'.not_indep (hind'.subset h)
        by_contra hno
        have hno' : e₀' ∉ C' := fun h ↦ hno ⟨h, he₁C'⟩
        have hC'sub_C₁ : C' ⊆ insert e₁ ((C₀ ∪ C₁) \ {e₀', e₁}) := fun z hz ↦ by
          by_cases hz₁ : z = e₁
          · rw [hz₁]; exact mem_insert e₁ _
          · refine mem_insert_of_mem e₁ ⟨(hC'sub hz).1, ?_⟩
            exact fun h ↦ h.elim (fun h0 ↦ hno' (h0 ▸ hz)) hz₁
        have hC₁sub_ins : C₁ ⊆ insert e₁ ((C₀ ∪ C₁) \ {e₀', e₁}) := fun z hz ↦ by
          by_cases hz₁ : z = e₁
          · rw [hz₁]; exact mem_insert e₁ _
          · refine mem_insert_of_mem e₁ ⟨Or.inr hz, ?_⟩
            exact fun h ↦ h.elim (fun h0 ↦ he₀'C₁ (h0 ▸ hz)) hz₁
        have h1 : C' = M.fundCircuit e₁ ((C₀ ∪ C₁) \ {e₀', e₁}) :=
          hC'.eq_fundCircuit_of_subset hind' hC'sub_C₁
        have h2 : C₁ = M.fundCircuit e₁ ((C₀ ∪ C₁) \ {e₀', e₁}) :=
          hC₁.eq_fundCircuit_of_subset hind' hC₁sub_ins
        exact (hC'sub ((h1.trans h2.symm).symm ▸ hf₁)).2 rfl
      exact (he₀'C₀_ex C hC hCsub).1
  intro x hx
  rcases hx with ⟨hx₀, hx₁⟩ | ⟨hx₁, hx₀⟩
  · exact hmem_left x ⟨hx₀, hx₁⟩
  · by_cases heq : x = e₁
    · exact heq ▸ (hsub_contains C hC hCsub).2
    · have hind' : M.Indep ((C₀ ∪ C₁) \ {e₀, x}) := by
        have heqI : (C₀ ∪ C₁) \ {e₀, x} = insert e₁ I \ {x} := by
          ext z; simp only [I, mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_union, not_or]
          by_cases hz1 : z = e₁
          · subst hz1; simp [he₁, Ne.symm heq, he₀₁.symm]
          · tauto
        rw [heqI]
        have he₁I : e₁ ∉ I := fun h ↦ h.2 (Or.inr rfl)
        have he₁cl : e₁ ∈ M.closure I := by
          refine M.closure_subset_closure (show C₁ \ {e₁} ⊆ I from fun z hz ↦ ⟨Or.inr hz.1, ?_⟩)
            (hC₁.mem_closure_sdiff_singleton_of_mem he₁)
          rintro (rfl | rfl)
          · exact he₀' hz.1
          · exact hz.2 rfl
        exact (hind.mem_fundCircuit_iff he₁cl he₁I).mp (hC₁_eq ▸ hx₁)
      have hx_ex : ¬ C ⊆ (C₀ ∪ C₁) \ {e₀, x} := fun h ↦ hC.not_indep (hind'.subset h)
      by_contra hxC
      apply hx_ex
      have hCsub_C₀ : C ⊆ insert e₀ ((C₀ ∪ C₁) \ {e₀, x}) := fun z hz ↦ by
        by_cases hze₀ : z = e₀
        · rw [hze₀]; exact mem_insert e₀ _
        · refine mem_insert_of_mem e₀ ⟨(hCsub hz).1, ?_⟩
          exact fun h ↦ h.elim hze₀ (fun hx' ↦ hxC (hx' ▸ hz))
      have hC₀sub_ins : C₀ ⊆ insert e₀ ((C₀ ∪ C₁) \ {e₀, x}) := fun z hz ↦ by
        by_cases hze₀ : z = e₀
        · rw [hze₀]; exact mem_insert e₀ _
        · refine mem_insert_of_mem e₀ ⟨Or.inl hz, ?_⟩
          exact fun h ↦ h.elim hze₀ (fun hx' ↦ hx₀ (hx' ▸ hz))
      have h1 : C = M.fundCircuit e₀ ((C₀ ∪ C₁) \ {e₀, x}) :=
        hC.eq_fundCircuit_of_subset hind' hCsub_C₀
      have h2 : C₀ = M.fundCircuit e₀ ((C₀ ∪ C₁) \ {e₀, x}) :=
        hC₀.eq_fundCircuit_of_subset hind' hC₀sub_ins
      exact False.elim ((hCsub ((h1.trans h2.symm).symm ▸ hf₀)).2 rfl)

/-- If `B` is a base of `M`, `e₀, e₁ ∈ M.E \ B` are distinct,
`f ∈ M.fundCircuit e₀ B ∩ M.fundCircuit e₁ B`, and `B' := insert e₀ (B \ {f})`, then `B'` is a
base of `M` and `symmDiff C₀ C₁ ⊆ C₁' ⊆ (C₀ ∪ C₁) \ {f}` where `Cᵢ = M.fundCircuit eᵢ B` and
`C₁' = M.fundCircuit e₁ B'`. -/
theorem fundCircuit_exchange (hB : M.IsBase B) (he₀E : e₀ ∈ M.E) (he₀B : e₀ ∉ B)
    (he₁E : e₁ ∈ M.E) (he₁B : e₁ ∉ B) (hne : e₀ ≠ e₁)
    (hf₀ : f ∈ M.fundCircuit e₀ B) (hf₁ : f ∈ M.fundCircuit e₁ B) :
    M.IsBase (insert e₀ (B \ {f})) ∧
      symmDiff (M.fundCircuit e₀ B) (M.fundCircuit e₁ B) ⊆
        M.fundCircuit e₁ (insert e₀ (B \ {f})) ∧
      M.fundCircuit e₁ (insert e₀ (B \ {f})) ⊆
        (M.fundCircuit e₀ B ∪ M.fundCircuit e₁ B) \ {f} := by
  let C₀ := M.fundCircuit e₀ B
  let C₁ := M.fundCircuit e₁ B
  have hC₀ : M.IsCircuit C₀ := hB.fundCircuit_isCircuit he₀E he₀B
  have hC₁ : M.IsCircuit C₁ := hB.fundCircuit_isCircuit he₁E he₁B
  have hfe₀ : f ≠ e₀ := by
    rintro rfl
    exact hne ((M.fundCircuit_subset_insert e₁ B hf₁).elim id (fun h ↦ False.elim (he₀B h)))
  have hfB : f ∈ B := (M.fundCircuit_subset_insert e₀ B hf₀).resolve_left hfe₀
  have hB' : M.IsBase (insert e₀ (B \ {f})) := by
    have hcl : e₀ ∈ M.closure B := hB.closure_eq ▸ he₀E
    have hind : M.Indep (insert e₀ B \ {f}) := (hB.indep.mem_fundCircuit_iff hcl he₀B).mp hf₀
    rw [insert_sdiff_singleton_comm hfe₀.symm]
    exact hB.exchange_isBase_of_indep' hfB he₀B hind
  have he₀C₀ : e₀ ∈ C₀ := M.mem_fundCircuit e₀ B
  have he₀C₁ : e₀ ∉ C₁ := fun h ↦
    (M.fundCircuit_subset_insert e₁ B h).elim hne (fun hB0 ↦ he₀B hB0)
  have he₁C₁ : e₁ ∈ C₁ := M.mem_fundCircuit e₁ B
  have he₁C₀ : e₁ ∉ C₀ := fun h ↦
    (M.fundCircuit_subset_insert e₀ B h).elim hne.symm (fun hB1 ↦ he₁B hB1)
  have hind : M.Indep ((C₀ ∪ C₁) \ {e₀, e₁}) := by
    refine hB.indep.subset fun z ⟨hz, hzp⟩ ↦ ?_
    rcases hz with hz₀ | hz₁
    · exact (M.fundCircuit_subset_insert e₀ B hz₀).resolve_left (fun h ↦ hzp (Or.inl h))
    · exact (M.fundCircuit_subset_insert e₁ B hz₁).resolve_left (fun h ↦ hzp (Or.inr h))
  obtain ⟨huniq, hsymm⟩ := unique_isCircuit_sdiff_singleton_of_indep hC₀ hC₁ hf₀ hf₁ he₀C₀ he₀C₁
    he₁C₁ he₁C₀ hind
  obtain ⟨C, ⟨hC, hCsub⟩, -⟩ := huniq
  have hsymmC : symmDiff C₀ C₁ ⊆ C := hsymm C hC hCsub
  have he₁B' : e₁ ∉ insert e₀ (B \ {f}) := fun h ↦ h.elim hne.symm (fun h' ↦ he₁B h'.1)
  have hCB' : C ⊆ insert e₁ (insert e₀ (B \ {f})) := by
    intro z hz
    rcases (hCsub hz).1 with hz₀ | hz₁
    · rcases M.fundCircuit_subset_insert e₀ B hz₀ with hz' | hzB
      · rw [hz']; exact mem_insert_of_mem e₁ (mem_insert e₀ _)
      · exact mem_insert_of_mem e₁ (mem_insert_of_mem e₀ ⟨hzB, (hCsub hz).2⟩)
    · rcases M.fundCircuit_subset_insert e₁ B hz₁ with hz' | hzB
      · rw [hz']; exact mem_insert e₁ _
      · exact mem_insert_of_mem e₁ (mem_insert_of_mem e₀ ⟨hzB, (hCsub hz).2⟩)
  have hCeq : C = M.fundCircuit e₁ (insert e₀ (B \ {f})) :=
    hC.eq_fundCircuit_of_subset hB'.indep hCB'
  exact ⟨hB', hCeq ▸ hsymmC, hCeq ▸ hCsub⟩

/-- Given a base `B` of `M`, pairwise distinct `e 0, ..., e n ∈ M.E \ B`, and `F ⊆ B` with
`F.Finite` and `F.ncard ≤ n`, there exists `iStar : Fin (n + 1)` and a circuit `C` of `M` with
`e iStar ∈ C ⊆ (⋃ i ∈ {i : Fin (n + 1) | iStar ≤ i}, M.fundCircuit (e i) B) \ F`. -/
theorem exists_isCircuit_sdiff_finset_of_le (hB : M.IsBase B) {n : ℕ} {e : Fin (n + 1) → α}
    (he_inj : Function.Injective e) (he_mem : ∀ i, e i ∈ M.E \ B)
    (hFB : F ⊆ B) (hFfin : F.Finite) (hFcard : F.ncard ≤ n) :
    ∃ (iStar : Fin (n + 1)) (C : Set α), M.IsCircuit C ∧ e iStar ∈ C ∧
      C ⊆ (⋃ i ∈ {i : Fin (n + 1) | iStar ≤ i}, M.fundCircuit (e i) B) \ F := by
  induction n generalizing B F with
  | zero =>
    have hFempty : F = ∅ := (ncard_eq_zero hFfin).mp (by omega)
    refine ⟨0, M.fundCircuit (e 0) B,
      hB.fundCircuit_isCircuit (he_mem 0).1 (he_mem 0).2, M.mem_fundCircuit (e 0) B, ?_⟩
    rw [hFempty, sdiff_empty]
    exact subset_biUnion_of_mem (u := fun i ↦ M.fundCircuit (e i) B) (le_refl (0 : Fin 1))
  | succ n ih =>
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    by_cases hdj : Disjoint F (M.fundCircuit (e last) B)
    · refine ⟨last, M.fundCircuit (e last) B,
        hB.fundCircuit_isCircuit (he_mem last).1 (he_mem last).2, M.mem_fundCircuit (e last) B, ?_⟩
      refine subset_sdiff.mpr ⟨subset_biUnion_of_mem (u := fun i ↦ M.fundCircuit (e i) B)
        (le_refl last), hdj.symm⟩
    · rw [Set.not_disjoint_iff] at hdj
      obtain ⟨f, hfF, hfC⟩ := hdj
      let B' := insert (e last) (B \ {f})
      have he_inj' : Function.Injective (fun i : Fin (n + 1) ↦ e i.castSucc) :=
        fun i j h ↦ Fin.castSucc_injective _ (he_inj h)
      have he_mem' : ∀ i : Fin (n + 1), e i.castSucc ∈ M.E \ B' := by
        intro i
        refine ⟨(he_mem i.castSucc).1, fun hB' ↦ ?_⟩
        rcases hB' with h | h
        · have heq := he_inj h
          have : (i.castSucc : ℕ) = (last : ℕ) := congrArg Fin.val heq
          simp only [Fin.val_castSucc, last] at this
          omega
        · exact (he_mem i.castSucc).2 h.1
      have hFB' : F \ {f} ⊆ B' := fun z hz ↦ Or.inr ⟨hFB hz.1, hz.2⟩
      have hFcard' : (F \ {f}).ncard ≤ n := by
        rw [ncard_sdiff_singleton_of_mem hfF]
        omega
      have hB'base : M.IsBase B' := by
        have hfB : f ∈ B := hFB hfF
        have hf_not_last : f ≠ e last := fun h ↦ (he_mem last).2 (h ▸ hfB)
        have hind : M.Indep (insert (e last) B \ {f}) :=
          (hB.indep.mem_fundCircuit_iff (hB.closure_eq ▸ (he_mem last).1) (he_mem last).2).mp hfC
        dsimp only [B']
        rw [insert_sdiff_singleton_comm hf_not_last.symm]
        exact hB.exchange_isBase_of_indep' hfB (he_mem last).2 hind
      obtain ⟨iStar, C, hC, hiC, hCsub⟩ := ih hB'base he_inj' he_mem' hFB' hFfin.sdiff hFcard'
      refine ⟨iStar.castSucc, C, hC, hiC, subset_sdiff.mpr ⟨?_, ?_⟩⟩
      · refine (hCsub.trans sdiff_subset).trans (iUnion₂_subset fun i hi ↦ ?_)
        by_cases hfCi : f ∈ M.fundCircuit (e i.castSucc) B
        · have hne : e last ≠ e i.castSucc := fun h ↦ by
            have : (last : ℕ) = (i.castSucc : ℕ) := congrArg Fin.val (he_inj h)
            simp only [Fin.val_castSucc, last] at this
            omega
          obtain ⟨-, -, hex⟩ := fundCircuit_exchange hB (he_mem last).1 (he_mem last).2
            (he_mem i.castSucc).1 (he_mem i.castSucc).2 hne hfC hfCi
          refine hex.trans (sdiff_subset.trans (union_subset ?_ ?_))
          · exact subset_biUnion_of_mem (u := fun j ↦ M.fundCircuit (e j) B)
              (Fin.le_def.mpr (by dsimp [last]; omega))
          · exact subset_biUnion_of_mem (u := fun j ↦ M.fundCircuit (e j) B)
              (Fin.castSucc_le_castSucc_iff.mpr hi)
        · have hsub : M.fundCircuit (e i.castSucc) B ⊆ insert (e i.castSucc) B' := fun z hz ↦ by
            rcases M.fundCircuit_subset_insert (e i.castSucc) B hz with hz' | hzB
            · rw [hz']; exact mem_insert _ _
            · exact mem_insert_of_mem _ (Or.inr ⟨hzB, fun h ↦ hfCi (h ▸ hz)⟩)
          have heq := (hB.fundCircuit_isCircuit (he_mem i.castSucc).1
            (he_mem i.castSucc).2).eq_fundCircuit_of_subset hB'base.indep hsub
          rw [← heq]
          exact subset_biUnion_of_mem (u := fun j ↦ M.fundCircuit (e j) B)
            (Fin.castSucc_le_castSucc_iff.mpr hi)
      · rw [disjoint_iff_forall_ne]
        rintro x hxC y hyF rfl
        by_cases hxf : x = f
        · rw [hxf] at hxC
          obtain ⟨i, -, hxi⟩ := mem_iUnion₂.mp (hCsub hxC).1
          rcases M.fundCircuit_subset_insert (e i.castSucc) B' hxi with h | h
          · exact (he_mem i.castSucc).2 (h ▸ hFB hfF)
          · rcases h with h1 | h2
            · exact (he_mem last).2 (h1 ▸ hFB hfF)
            · exact h2.2 rfl
        · exact (hCsub hxC).2 ⟨hyF, hxf⟩

end FundCircuitExchange

section KeyLemma

private lemma card_nonempty_inter_le.{u} {α τ : Type u} {A : Set α} {F : τ → Set α}
    (hF : Pairwise fun a b ↦ Disjoint (F a) (F b)) {S : Set τ}
    (hS : ∀ a ∈ S, (A ∩ F a).Nonempty) : #S ≤ #A := by
  classical
  have hS' : ∀ a : S, ∃ x, x ∈ A ∩ F a.1 := fun a ↦ hS a.1 a.2
  choose f hf using hS'
  let g : S → A := fun a ↦ ⟨f a, (hf a).1⟩
  refine mk_le_of_injective (f := g) fun a₁ a₂ heq ↦ ?_
  by_contra hne
  have hne' : a₁.1 ≠ a₂.1 := fun h ↦ hne (Subtype.ext h)
  have hfx : f a₁ = f a₂ := congrArg Subtype.val heq
  exact (hF hne').le_bot ⟨(hf a₁).2, hfx ▸ (hf a₂).2⟩

private lemma exists_avoid_set_of_no_deltaSystem.{u} {α : Type u} {M : Matroid α} [M.Finitary]
    {B H B' : Set α} {κ : Cardinal.{u}} (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    {e : κ.ord.ToType → α} (he_mem : ∀ a, e a ∈ H)
    {C C_lt C_minus : κ.ord.ToType → Set α} {E₀ : Set α}
    (hC_eq : ∀ a, C a = M.fundCircuit (e a) B)
    (hC_circ : ∀ a, M.IsCircuit (C a))
    (hC_minus_def : ∀ a, C_minus a = C a \ C_lt a)
    (hC_lt_def : ∀ a, C_lt a = ⋃ b < a, C b)
    (hE₀_def : E₀ = ⋃ b, C b)
    (hC_minus_disj : Pairwise fun a b ↦ Disjoint (C_minus a) (C_minus b))
    (hE₀_cover : ∀ x ∈ E₀, ∃ b, x ∈ C_minus b)
    (hno : ¬ ∃ (eStar : α) (𝒟 : Set (Set α)) (K : Set α),
      eStar ∈ H ∧ IsDeltaSystem 𝒟 K ∧ #𝒟 = κ ∧
      (∀ C ∈ 𝒟, M.IsCircuit C) ∧ (⋃₀ 𝒟 ⊆ ⋃ e ∈ H, M.fundCircuit e B) ∧
      eStar ∈ K ∧ K ⊆ M.fundCircuit eStar B \ B')
    {a : κ.ord.ToType} (he_C_minus : e a ∈ C_minus a)
    (hdisj_B' : Disjoint B' (C_minus a))
    (hdiff_ne : (C a \ C_minus a).Nonempty) :
    ∃ Oa : Set κ.ord.ToType, Oa ⊆ Set.Ioi a ∧ #Oa < κ ∧
      ∀ C', M.IsCircuit C' → e a ∈ C' → C' ⊆ E₀ → Disjoint C' (C_lt a) →
        (C' ∩ ⋃ b ∈ Oa, C_minus b).Nonempty := by
  classical
  have hC_minus_fin : (C_minus a).Finite := by
    rw [hC_minus_def a]
    exact (hC_circ a).finite.sdiff
  let famK : Set (Set α) := {K | e a ∈ K ∧ K ⊆ C_minus a}
  have hfamK_fin : famK.Finite := hC_minus_fin.finite_subsets.subset fun _ h ↦ h.2
  let 𝒜 (K : Set α) : Set (Set α) :=
    {C' | M.IsCircuit C' ∧ C' ⊆ E₀ ∧ Disjoint C' (C_lt a) ∧ C' ∩ C_minus a = K}
  let 𝒮 (K : Set α) : Set (Set (Set α)) :=
    {𝒟 | 𝒟 ⊆ 𝒜 K ∧ 𝒟.PairwiseDisjoint (· \ K)}
  have hmax_ex : ∀ K ∈ famK, ∃ 𝒟, Maximal (· ∈ 𝒮 K) 𝒟 ∧ #𝒟 < κ ∧
      ∀ C' ∈ 𝒜 K, ((C' \ K) ∩ ⋃ D ∈ 𝒟, (D \ K)).Nonempty := by
    intro K hK
    have hzorn : ∃ 𝒟, Maximal (· ∈ 𝒮 K) 𝒟 := by
      refine zorn_subset (𝒮 K) fun c hcS hc_chain ↦
        ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ hs ↦ subset_sUnion_of_mem hs⟩
      · intro D hD
        obtain ⟨𝒟, h𝒟c, hD𝒟⟩ := mem_sUnion.mp hD
        exact (hcS h𝒟c).1 hD𝒟
      · intro D₁ hD₁ D₂ hD₂ hne
        obtain ⟨𝒟₁, h𝒟₁c, hD₁𝒟₁⟩ := mem_sUnion.mp hD₁
        obtain ⟨𝒟₂, h𝒟₂c, hD₂𝒟₂⟩ := mem_sUnion.mp hD₂
        rcases hc_chain.total h𝒟₁c h𝒟₂c with hsub | hsub
        · exact (hcS h𝒟₂c).2 (hsub hD₁𝒟₁) hD₂𝒟₂ hne
        · exact (hcS h𝒟₁c).2 hD₁𝒟₁ (hsub hD₂𝒟₂) hne
    obtain ⟨𝒟, h𝒟_max⟩ := hzorn
    have h𝒟_sub : 𝒟 ⊆ 𝒜 K := h𝒟_max.prop.1
    have h𝒟_card : #𝒟 < κ := by
      by_contra hlt
      have hge : κ ≤ #𝒟 := not_lt.mp hlt
      obtain ⟨𝒟', h𝒟'sub, h𝒟'card⟩ := Cardinal.le_mk_iff_exists_subset.mp hge
      have hdelta : IsDeltaSystem 𝒟' K := by
        rw [isDeltaSystem_iff_pairwiseDisjoint]
        refine ⟨fun D hD ↦ ?_, h𝒟_max.prop.2.subset h𝒟'sub⟩
        rw [← (h𝒟_sub (h𝒟'sub hD)).2.2.2]
        exact inter_subset_left
      refine hno ⟨e a, 𝒟', K, he_mem a, hdelta, h𝒟'card, ?_, ?_, hK.1, ?_⟩
      · exact fun D hD ↦ (h𝒟_sub (h𝒟'sub hD)).1
      · intro x hx
        obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hx
        have hxE₀ : x ∈ E₀ := (h𝒟_sub (h𝒟'sub hD)).2.1 hxD
        rw [hE₀_def] at hxE₀
        obtain ⟨b, hxb⟩ := mem_iUnion.mp hxE₀
        exact mem_biUnion (he_mem b) (hC_eq b ▸ hxb)
      · refine subset_sdiff.mpr ⟨?_, ?_⟩
        · refine hK.2.trans ?_
          rw [hC_minus_def a, hC_eq a]
          exact sdiff_subset
        · exact hdisj_B'.symm.mono_left hK.2
    refine ⟨𝒟, h𝒟_max, h𝒟_card, fun C' hC' ↦ ?_⟩
    have hC'diff : (C' \ K).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hem
      have hKC' : K ⊆ C' := by rw [← hC'.2.2.2]; exact inter_subset_left
      have hC'_eq_K : C' = K := hem.antisymm hKC'
      have hC'_sub_Ca : C' ⊆ C a := by
        rw [hC'_eq_K]
        refine hK.2.trans ?_
        rw [hC_minus_def a]
        exact sdiff_subset
      have hC'_eq_Ca : C' = C a := hC'.1.eq_of_subset_isCircuit (hC_circ a) hC'_sub_Ca
      obtain ⟨x, hxCa, hxnot⟩ := hdiff_ne
      apply hxnot
      rw [← hC'_eq_Ca, hC'_eq_K] at hxCa
      exact hK.2 hxCa
    by_cases hmem : C' ∈ 𝒟
    · obtain ⟨x, hx⟩ := hC'diff
      exact ⟨x, hx, mem_biUnion hmem hx⟩
    · by_contra! hem
      have hdj : ∀ D ∈ 𝒟, Disjoint (C' \ K) (D \ K) := by
        intro D hD
        rw [Set.disjoint_left]
        intro x hxC' hxD
        exact (Set.notMem_empty x) (hem ▸ ⟨hxC', mem_biUnion hD hxD⟩)
      have hins : insert C' 𝒟 ∈ 𝒮 K :=
        ⟨insert_subset hC' h𝒟_sub, h𝒟_max.prop.2.insert fun D hD _ ↦ hdj D hD⟩
      exact hmem ((h𝒟_max.eq_of_subset hins (subset_insert C' 𝒟)) ▸ mem_insert C' 𝒟)
  choose 𝒟 h𝒟_max h𝒟_card h𝒟_hit using hmax_ex
  let U : Set α := ⋃ K ∈ famK, ⋃ D ∈ 𝒟 K ‹_›, D \ K
  have hU_card : #U < κ := by
    have hfamK_lt : #famK < κ := hfamK_fin.lt_aleph0.trans hκ_unc
    refine (card_biUnion_lt_iff_forall_of_isRegular hκ_reg hfamK_lt).mpr fun K hK ↦ ?_
    refine (card_biUnion_lt_iff_forall_of_isRegular hκ_reg (h𝒟_card K hK)).mpr fun D hD ↦ ?_
    have hD_circ : M.IsCircuit D := ((h𝒟_max K hK).prop.1 hD).1
    exact hD_circ.finite.sdiff.lt_aleph0.trans hκ_unc
  let Oa : Set κ.ord.ToType := {b | a < b ∧ (U ∩ C_minus b).Nonempty}
  refine ⟨Oa, fun _ hb ↦ hb.1,
    (card_nonempty_inter_le hC_minus_disj fun _ (hb : _ ∈ Oa) ↦ hb.2).trans_lt hU_card,
    fun C' hC' heC' hC'E₀ hC'dj ↦ ?_⟩
  let K := C' ∩ C_minus a
  have hK : K ∈ famK := ⟨⟨heC', he_C_minus⟩, inter_subset_right⟩
  have hC'mem : C' ∈ 𝒜 K := ⟨hC', hC'E₀, hC'dj, rfl⟩
  obtain ⟨x, hxC'K, hxUK⟩ := h𝒟_hit K hK C' hC'mem
  have hxC' : x ∈ C' := hxC'K.1
  have hxnot_a : x ∉ C_minus a := fun hxa ↦ hxC'K.2 ⟨hxC', hxa⟩
  have hxU : x ∈ U := by dsimp only [U]; exact mem_iUnion₂.mpr ⟨K, hK, hxUK⟩
  obtain ⟨D, hD, hxDK⟩ := mem_iUnion₂.mp hxUK
  have hD_dj : Disjoint D (C_lt a) := ((h𝒟_max K hK).prop.1 hD).2.2.1
  obtain ⟨b, hxb⟩ := hE₀_cover x (hC'E₀ hxC')
  have hab : a < b := by
    rcases lt_trichotomy b a with hba | rfl | hab
    · exfalso
      have hxCb : x ∈ C b := by rw [hC_minus_def b] at hxb; exact hxb.1
      have hxClt : x ∈ C_lt a := by rw [hC_lt_def a]; exact mem_iUnion₂.mpr ⟨b, hba, hxCb⟩
      exact hD_dj.le_bot ⟨hxDK.1, hxClt⟩
    · exact False.elim (hxnot_a hxb)
    · exact hab
  exact ⟨x, hxC', mem_biUnion ⟨hab, ⟨x, hxU, hxb⟩⟩ hxb⟩

private lemma exists_stationary_const_sdiff.{u} {α : Type u} {κ : Cardinal.{u}}
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ) {B : Set α}
    {C C_minus : κ.ord.ToType → Set α}
    (hC_fin : ∀ a, (C a).Finite) (hC_minus_fin : ∀ a, (C_minus a).Finite)
    (hC_sdiff_sub_B : ∀ a, C a \ C_minus a ⊆ B)
    (hC_diff_cover : ∀ a, ∀ x ∈ C a \ C_minus a, ∃ b, x ∈ C_minus b)
    (hC_diff_lt : ∀ a b, ∀ x ∈ C a \ C_minus a, x ∈ C_minus b → b < a)
    {S : Set κ.ord.ToType} (hS_stat : IsStationary S) :
    ∃ S' ⊆ S, IsStationary S' ∧ ∃ F : Set α, F.Finite ∧ F ⊆ B ∧
      ∀ a ∈ S', C a \ C_minus a = F := by
  classical
  obtain ⟨_, hreg, hcof⟩ := isRegularCardinalOrder_ord_toType hκ_reg hκ_unc
  have hS_iUnion : S ⊆ ⋃ n : ℕ, {a ∈ S | (C a \ C_minus a).ncard = n} :=
    fun a ha ↦ mem_iUnion.mpr ⟨(C a \ C_minus a).ncard, ha, rfl⟩
  have h_not_all : ¬ ∀ n : ℕ, ¬ IsStationary {a ∈ S | (C a \ C_minus a).ncard = n} := by
    intro hall
    have hnat : Cardinal.lift.{u, 0} #ℕ <
        Cardinal.lift.{0, u} (Order.cof κ.ord.ToType) := by
      rw [mk_nat, Cardinal.lift_aleph0, Order.cof_eq_cardinalMk, mk_ord_toType, Cardinal.lift_id']
      exact hκ_unc
    exact not_isStationary_iUnion hcof hnat hall (hS_stat.mono hS_iUnion)
  push Not at h_not_all
  obtain ⟨n, hS₀_stat⟩ := h_not_all
  let S₀ : Set κ.ord.ToType := {a ∈ S | (C a \ C_minus a).ncard = n}
  let P (m : ℕ) : Prop :=
    ∃ F : Set α, F.Finite ∧ F.ncard = m ∧
      ∃ S₁ ⊆ S₀, IsStationary S₁ ∧ ∀ a ∈ S₁, F ⊆ C a \ C_minus a
  have hP_all : ∀ m, m ≤ n → P m := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨∅, finite_empty, ncard_empty α, S₀, Subset.rfl, hS₀_stat, fun _ _ ↦ empty_subset _⟩
    | succ m ih =>
      intro hm
      obtain ⟨F, hF_fin, hF_card, S₁, hS₁S₀, hS₁_stat, hF_sub⟩ := ih (Nat.le_of_succ_le hm)
      have hT_ne : ∀ a ∈ S₁, {b | (((C a \ C_minus a) \ F) ∩ C_minus b).Nonempty}.Nonempty := by
        intro a ha
        have hdiff_ne : ((C a \ C_minus a) \ F).Nonempty := by
          by_contra hem
          rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hem
          have hle := ncard_le_ncard hem hF_fin
          rw [(hS₁S₀ ha).2, hF_card] at hle
          omega
        obtain ⟨x, hx⟩ := hdiff_ne
        obtain ⟨b, hxb⟩ := hC_diff_cover a x hx.1
        exact ⟨b, x, hx, hxb⟩
      let g : κ.ord.ToType → κ.ord.ToType := fun a ↦
        if ha : a ∈ S₁ then
          WellFounded.min wellFounded_lt {b | (((C a \ C_minus a) \ F) ∩ C_minus b).Nonempty}
            (hT_ne a ha)
        else a
      have hg_lt : ∀ a ∈ S₁, g a < a := by
        intro a ha
        have hmem := WellFounded.min_mem wellFounded_lt
          {b | (((C a \ C_minus a) \ F) ∩ C_minus b).Nonempty} (hT_ne a ha)
        obtain ⟨x, hx_diff, hx_b⟩ := hmem
        have hlt := hC_diff_lt a _ x hx_diff.1 hx_b
        simpa only [g, ha, ↓reduceDIte] using hlt
      obtain ⟨β₀, hS₂_stat⟩ := exists_isStationary_preimage_singleton hcof hS₁_stat hg_lt
      let S₂ := S₁ ∩ g ⁻¹' {β₀}
      have hS₂_cov : S₂ ⊆ ⋃ e : ↥(C_minus β₀), {a ∈ S₂ | e.1 ∈ (C a \ C_minus a) \ F} := by
        intro a ⟨haS₁, hga⟩
        have hmem := WellFounded.min_mem wellFounded_lt
          {b | (((C a \ C_minus a) \ F) ∩ C_minus b).Nonempty} (hT_ne a haS₁)
        have hga' : WellFounded.min wellFounded_lt
            {b | (((C a \ C_minus a) \ F) ∩ C_minus b).Nonempty} (hT_ne a haS₁) = β₀ := by
          simpa only [g, haS₁, ↓reduceDIte, mem_preimage, mem_singleton_iff] using hga
        rw [hga'] at hmem
        obtain ⟨x, hx_diff, hx_β⟩ := hmem
        exact mem_iUnion.mpr ⟨⟨x, hx_β⟩, ⟨haS₁, hga⟩, hx_diff⟩
      have hCβ₀_lt : Cardinal.lift.{u, u} #↥(C_minus β₀) <
          Cardinal.lift.{u, u} (Order.cof κ.ord.ToType) := by
        rw [Cardinal.lift_lt, Order.cof_eq_cardinalMk, mk_ord_toType]
        exact (hC_minus_fin β₀).lt_aleph0.trans hκ_unc
      have hex_e : ∃ e : ↥(C_minus β₀),
          IsStationary {a ∈ S₂ | e.1 ∈ (C a \ C_minus a) \ F} := by
        by_contra! hall
        exact not_isStationary_iUnion hcof hCβ₀_lt hall (hS₂_stat.mono hS₂_cov)
      obtain ⟨⟨e_new, _⟩, hS₃_stat⟩ := hex_e
      let S₃ := {a ∈ S₂ | e_new ∈ (C a \ C_minus a) \ F}
      obtain ⟨a₃, -, he_new_diff⟩ := hS₃_stat.nonempty
      refine ⟨insert e_new F, hF_fin.insert e_new, ?_, S₃, ?_, hS₃_stat, ?_⟩
      · rw [ncard_insert_of_notMem he_new_diff.2 hF_fin, hF_card]
      · exact (sep_subset _ _).trans (inter_subset_left.trans hS₁S₀)
      · intro a ⟨haS₂, hae⟩
        exact insert_subset hae.1 (hF_sub a haS₂.1)
  obtain ⟨F, hF_fin, hF_card, S', hS'S₀, hS'_stat, hF_sub⟩ := hP_all n le_rfl
  obtain ⟨a₀, ha₀S'⟩ := hS'_stat.nonempty
  have hEq : ∀ a ∈ S', C a \ C_minus a = F := by
    intro a ha
    have hle : (C a \ C_minus a).ncard ≤ F.ncard := by rw [hF_card, (hS'S₀ ha).2]
    exact (eq_of_subset_of_ncard_le (hF_sub a ha) hle ((hC_fin a).sdiff)).symm
  exact ⟨S', hS'S₀.trans (sep_subset _ _), hS'_stat, F, hF_fin,
    (hEq a₀ ha₀S') ▸ hC_sdiff_sub_B a₀, hEq⟩

/-- **Key $\Delta$-system lemma**: if `B` is a basis of a finitary matroid `M`, `H ⊆ M.E \ B` has
uncountable regular cardinality `κ`, and `B'` has cardinality `< κ` and meets every fundamental
circuit `M.fundCircuit e B` for `e ∈ H`, then there exist `eStar ∈ H`, a `κ`-sized
$\Delta$-system `𝒟` of `M`-circuits, and its kernel `K` such that
`⋃₀ 𝒟 ⊆ ⋃ e ∈ H, M.fundCircuit e B` and `eStar ∈ K ⊆ M.fundCircuit eStar B \ B'`.

We omit the hypothesis `B' ⊆ B` since the proof holds for arbitrary `B' : Set α` of cardinality
`< κ`. -/
theorem exists_deltaSystem_isCircuit_of_inter_lt {α : Type*} {M : Matroid α} [M.Finitary]
    {B H B' : Set α} {κ : Cardinal} (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hB : M.IsBase B) (hH_sub : H ⊆ M.E \ B) (hH_card : #H = κ)
    (hB'card : #B' < κ) (hmeet : ∀ e ∈ H, (M.fundCircuit e B ∩ B').Nonempty) :
    ∃ (eStar : α) (𝒟 : Set (Set α)) (K : Set α),
      eStar ∈ H ∧ IsDeltaSystem 𝒟 K ∧ #𝒟 = κ ∧
      (∀ C ∈ 𝒟, M.IsCircuit C) ∧ (⋃₀ 𝒟 ⊆ ⋃ e ∈ H, M.fundCircuit e B) ∧
      eStar ∈ K ∧ K ⊆ M.fundCircuit eStar B \ B' := by
  classical
  by_contra hno
  obtain ⟨hne, hreg, hcof⟩ := isRegularCardinalOrder_ord_toType hκ_reg hκ_unc
  have hmk : #κ.ord.ToType = #↥H := by rw [mk_ord_toType, hH_card]
  obtain ⟨φ⟩ := Cardinal.eq.mp hmk
  let e : κ.ord.ToType → α := fun a ↦ (φ a).1
  have he_inj : Function.Injective e := Subtype.val_injective.comp φ.injective
  have he_mem : ∀ a, e a ∈ H := fun a ↦ (φ a).2
  let C : κ.ord.ToType → Set α := fun a ↦ M.fundCircuit (e a) B
  let C_lt : κ.ord.ToType → Set α := fun a ↦ ⋃ b < a, C b
  let C_minus : κ.ord.ToType → Set α := fun a ↦ C a \ C_lt a
  let E₀ : Set α := ⋃ b, C b
  have hC_circ : ∀ a, M.IsCircuit (C a) := fun a ↦
    hB.fundCircuit_isCircuit (hH_sub (he_mem a)).1 (hH_sub (he_mem a)).2
  have hC_fin : ∀ a, (C a).Finite := fun a ↦ (hC_circ a).finite
  have he_not_C_lt : ∀ a, e a ∉ C_lt a := by
    intro a ha
    obtain ⟨b, hba, hmem⟩ := mem_iUnion₂.mp ha
    rcases M.fundCircuit_subset_insert (e b) B hmem with h1 | h2
    · exact hba.ne (he_inj h1).symm
    · exact (hH_sub (he_mem a)).2 h2
  have he_C_minus : ∀ a, e a ∈ C_minus a := fun a ↦ ⟨M.mem_fundCircuit (e a) B, he_not_C_lt a⟩
  have hC_sdiff_sub_B : ∀ a, C a \ C_minus a ⊆ B := by
    intro a x hx
    have hx_ne : x ≠ e a := fun heq ↦ hx.2 (heq ▸ he_C_minus a)
    exact (M.fundCircuit_subset_insert (e a) B hx.1).resolve_left hx_ne
  have hC_minus_disj : Pairwise fun a b ↦ Disjoint (C_minus a) (C_minus b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hxb.2 (mem_iUnion₂.mpr ⟨a, hlt, hxa.1⟩)
    · exact hxa.2 (mem_iUnion₂.mpr ⟨b, hgt, hxb.1⟩)
  have hE₀_cover : ∀ x ∈ E₀, ∃ b, x ∈ C_minus b := by
    intro x hx
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
    let b := WellFounded.min wellFounded_lt {c | x ∈ C c} ⟨a, hxa⟩
    refine ⟨b, WellFounded.min_mem wellFounded_lt {c | x ∈ C c} ⟨a, hxa⟩, fun hlt ↦ ?_⟩
    obtain ⟨c, hcb, hxc⟩ := mem_iUnion₂.mp hlt
    exact WellFounded.not_lt_min wellFounded_lt {c | x ∈ C c} hxc hcb
  have hC_diff_cover : ∀ a, ∀ x ∈ C a \ C_minus a, ∃ b, x ∈ C_minus b :=
    fun a x hx ↦ hE₀_cover x (by dsimp only [E₀]; rw [mem_iUnion]; exact ⟨a, hx.1⟩)
  have hC_diff_lt : ∀ a b, ∀ x ∈ C a \ C_minus a, x ∈ C_minus b → b < a := by
    intro a b x hx hxb
    rcases lt_trichotomy b a with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (hx.2 hxb)
    · exact False.elim (hxb.2 (mem_iUnion₂.mpr ⟨a, hgt, hx.1⟩))
  let T : Set κ.ord.ToType := {a | (B' ∩ C_minus a).Nonempty}
  have hT_card : #T < Order.cof κ.ord.ToType := by
    rw [Order.cof_eq_cardinalMk, mk_ord_toType]
    exact (card_nonempty_inter_le hC_minus_disj fun _ ha ↦ by exact ha).trans_lt hB'card
  have hT_not_cof : ¬ IsCofinal T := fun hc ↦ (Order.cof_le hc).not_gt hT_card
  obtain ⟨αStar, hαStar⟩ := not_isCofinal_iff.mp hT_not_cof
  have hdisj_B' : ∀ a, αStar ≤ a → Disjoint B' (C_minus a) := by
    intro a ha
    rw [Set.disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne_ab
    exact (hαStar a hne_ab).not_ge ha
  have hdiff_ne : ∀ a, αStar ≤ a → (C a \ C_minus a).Nonempty := by
    intro a ha
    obtain ⟨x, hxC, hxB'⟩ := hmeet (e a) (he_mem a)
    exact ⟨x, hxC, fun hx_minus ↦ (hdisj_B' a ha).le_bot ⟨hxB', hx_minus⟩⟩
  have hO_ex : ∀ a : κ.ord.ToType, ∃ Oa : Set κ.ord.ToType, Oa ⊆ Set.Ioi a ∧ ¬ IsStationary Oa ∧
      (αStar ≤ a → ∀ C', M.IsCircuit C' → e a ∈ C' → C' ⊆ E₀ → Disjoint C' (C_lt a) →
        (C' ∩ ⋃ b ∈ Oa, C_minus b).Nonempty) := by
    intro a
    by_cases ha : αStar ≤ a
    · obtain ⟨Oa, hOa_sub, hOa_card, hOa_cov⟩ := exists_avoid_set_of_no_deltaSystem hκ_reg hκ_unc
        he_mem (fun _ ↦ rfl) hC_circ (fun _ ↦ rfl) (fun _ ↦ rfl) rfl hC_minus_disj hE₀_cover hno
        (he_C_minus a) (hdisj_B' a ha) (hdiff_ne a ha)
      have hOa_nonstat : ¬ IsStationary Oa := by
        refine not_isStationary_of_card_lt ?_
        rw [Order.cof_eq_cardinalMk, mk_ord_toType]
        exact hOa_card
      exact ⟨Oa, hOa_sub, hOa_nonstat, fun _ ↦ hOa_cov⟩
    · exact ⟨∅, empty_subset _, not_isStationary_empty, fun ha' ↦ False.elim (ha ha')⟩
  choose O hO_sub hO_nonstat hO_cov using hO_ex
  have hO_all_nonstat : ¬ IsStationary (⋃ a, O a) :=
    fodor_nonstationary_iUnion hcof hO_sub hO_nonstat
  have hIio_nonstat : ¬ IsStationary (Set.Iio αStar) := by
    rw [Order.isStationary_iff_compl_notMem_clubFilter hcof, Set.compl_Iio]
    exact not_not.mpr (Order.Ici_mem_clubFilter hcof αStar)
  let S : Set κ.ord.ToType := (Set.Iio αStar ∪ ⋃ a, O a)ᶜ
  have hS_stat : IsStationary S := by
    have hU_nonstat : ¬ IsStationary (Set.Iio αStar ∪ ⋃ a, O a) := by
      rw [isStationary_union_iff hcof]
      exact not_or.mpr ⟨hIio_nonstat, hO_all_nonstat⟩
    have hS_mem : S ∈ Order.clubFilter κ.ord.ToType hcof := by
      exact not_not.mp ((Order.isStationary_iff_compl_notMem_clubFilter hcof).not.mp hU_nonstat)
    obtain ⟨C_club, hC_club_sub, hC_club⟩ := Order.mem_clubFilter_iff.mp hS_mem
    exact (hC_club.isStationary hcof).mono hC_club_sub
  have hC_minus_fin : ∀ a, (C_minus a).Finite := fun a ↦ (hC_fin a).sdiff
  obtain ⟨S', hS'S, hS'_stat, F, hF_fin, hF_sub, hF_eq⟩ :=
    exists_stationary_const_sdiff hκ_reg hκ_unc hC_fin hC_minus_fin hC_sdiff_sub_B
      hC_diff_cover hC_diff_lt hS_stat
  let n : ℕ := F.ncard
  have hstep : ∀ x : κ.ord.ToType, ∃ y ∈ S', x < y := by
    have hnomax : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ_unc.le
    intro x
    obtain ⟨x', hx'⟩ := exists_gt x
    obtain ⟨y, hyS', hx'y⟩ := hS'_stat (⟨DirSupClosed.Ici x', IsCofinal.Ici x'⟩)
    exact ⟨y, hyS', hx'.trans_le hx'y⟩
  let seq : ℕ → κ.ord.ToType :=
    Nat.rec hS'_stat.nonempty.some fun _ prev ↦ (hstep prev).choose
  have hseq_mem : ∀ k : ℕ, seq k ∈ S' := by
    intro k
    induction k with
    | zero => exact hS'_stat.nonempty.some_mem
    | succ k _ => exact (hstep (seq k)).choose_spec.1
  have hseq_mono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep (seq k)).choose_spec.2
  let a : Fin (n + 1) → κ.ord.ToType := fun i ↦ seq i.1
  have ha_mono : StrictMono a := fun i j hij ↦ hseq_mono hij
  have ha_mem : ∀ i, a i ∈ S' := fun i ↦ hseq_mem i.1
  obtain ⟨iStar, C', hC'_circ, he_C', hC'_sub⟩ :=
    exists_isCircuit_sdiff_finset_of_le (F := F) (n := n) hB (he_inj.comp ha_mono.injective)
      (fun i ↦ hH_sub (he_mem (a i))) hF_sub hF_fin (le_rfl : F.ncard ≤ n)
  have hC'_E₀ : C' ⊆ E₀ := by
    intro x hx
    obtain ⟨i, -, hxi⟩ := mem_iUnion₂.mp (hC'_sub hx).1
    dsimp only [E₀]
    rw [mem_iUnion]
    exact ⟨a i, hxi⟩
  have hC'_not_F : ∀ x ∈ C', x ∉ F := fun x hx ↦ (hC'_sub hx).2
  have hC'_minus : ∀ x ∈ C', ∃ i : Fin (n + 1), iStar ≤ i ∧ x ∈ C_minus (a i) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hC'_sub hx).1
    refine ⟨i, hi, hxi, fun hlt ↦ ?_⟩
    exact hC'_not_F x hx ((hF_eq (a i) (ha_mem i)) ▸ ⟨hxi, fun hm ↦ hm.2 hlt⟩)
  have hC'_dj : Disjoint C' (C_lt (a iStar)) := by
    rw [Set.disjoint_left]
    intro x hxC' hxlt
    obtain ⟨i, hi, hxim⟩ := hC'_minus x hxC'
    obtain ⟨b, hb_lt, hxb⟩ := mem_iUnion₂.mp hxlt
    have hba : b < a i := hb_lt.trans_le (ha_mono.monotone hi)
    exact hxim.2 (mem_iUnion₂.mpr ⟨b, hba, hxb⟩)
  have haStar_le : αStar ≤ a iStar := by
    have hnot : a iStar ∉ Set.Iio αStar :=
      fun h ↦ hS'S (ha_mem iStar) (Or.inl h)
    exact not_lt.mp hnot
  obtain ⟨x, hxC', hxO⟩ := hO_cov (a iStar) haStar_le C' hC'_circ he_C' hC'_E₀ hC'_dj
  obtain ⟨β, hβO, hxβ⟩ := mem_iUnion₂.mp hxO
  obtain ⟨i, -, hxim⟩ := hC'_minus x hxC'
  have hβ_eq : β = a i :=
    Classical.byContradiction fun hne_β ↦ (hC_minus_disj hne_β).le_bot ⟨hxβ, hxim⟩
  rw [hβ_eq] at hβO
  exact hS'S (ha_mem i) (Or.inr (mem_iUnion.mpr ⟨a iStar, hβO⟩))

end KeyLemma

end Papers.arxiv_2501_04342
