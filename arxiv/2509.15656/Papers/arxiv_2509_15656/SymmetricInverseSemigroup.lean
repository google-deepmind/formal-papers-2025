module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C S Preenu, R S Indu, and Sijo George,
"On the structure and skeletals of principal ideal graphs of inverse semigroups",
arXiv:2509.15656v1, https://arxiv.org/abs/2509.15656v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.MunnSemilattice
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2509_15656.InverseSemigroup
import Mathlib.Data.Fintype.Perm

/-!
# Symmetric Inverse Semigroups: Structure and Intersection Graph Isomorphism

Formalizes the structural results of Subsection 5.1 (lines 274–290 and 315–320) of
`main.tex` (C S Preenu, R S Indu, and Sijo George, "On the structure
and skeletals of principal ideal graphs of inverse semigroups", arXiv:2509.15656), studying the
symmetric inverse semigroup $\mathcal{I}_X$ (`InverseSemigroup.PartialPerm X`) and its finite case
$IS_n$ (`InverseSemigroup.PartialPerm (Fin n)`). The degree and edge-count formulas (Theorem 5.7
and Corollary 5.8) are formalized in `Papers.arxiv_2509_15656.SymmetricInverseCounting`.

## Main declarations

- **Zero element and rank in `PartialPerm X`**:
  `Papers.arxiv_2509_15656.isZeroElem_partialPerm_empty`,
  `Papers.arxiv_2509_15656.isZeroElem_partialPerm_iff`,
  `Papers.arxiv_2509_15656.isZeroElem_partialPerm_iff_dom_eq_empty`,
  `Papers.arxiv_2509_15656.isZeroElem_partialPerm_iff_ran_eq_empty`,
  `Papers.arxiv_2509_15656.partialPermRank`.
- **Properties of $IS_n$ and statement-discrepancy witnesses (Proposition 5.5)**:
  `Papers.arxiv_2509_15656.partialPermEquivSigmaBijection`,
  `Papers.arxiv_2509_15656.card_partialPerm_eq_sum`,
  `Papers.arxiv_2509_15656.card_partialPerm_fin`,
  `Papers.arxiv_2509_15656.card_partialPerm_fin_two`,
  `Papers.arxiv_2509_15656.card_partialPerm_fin_two_ne`,
  `Papers.arxiv_2509_15656.card_partialPerm_lt_succ_pow`,
  `Papers.arxiv_2509_15656.card_partialTransformations_eq`,
  `Papers.arxiv_2509_15656.partialPerm_greenL_iff_ran_eq`,
  `Papers.arxiv_2509_15656.partialPerm_greenR_iff_dom_eq`,
  `Papers.arxiv_2509_15656.exists_partialPerm_dom_eq_not_greenL`,
  `Papers.arxiv_2509_15656.exists_partialPerm_op_greenL_adj_disjoint_ran`,
  `Papers.arxiv_2509_15656.partialPerm_mem_idempotents_iff_eq_partialId`,
  `Papers.arxiv_2509_15656.card_idempotents_partialPerm_fin`.
- **Adjacency in $\mathbf{mPiG}_{\mathcal{L}}(IS_X)$ (Theorem 5.6)**:
  `Papers.arxiv_2509_15656.mPiGL_partialPerm_adj_iff`,
  `Papers.arxiv_2509_15656.mPiGR_partialPerm_adj_iff`.
- **Intersection graph isomorphism (Theorem 5.9)**:
  `Papers.arxiv_2509_15656.nonemptySubsetIntersectionGraph`,
  `Papers.arxiv_2509_15656.nonemptyFinsetIntersectionGraph`,
  `Papers.arxiv_2509_15656.smPiGLPartialPermIsoIntersectionGraph`,
  `Papers.arxiv_2509_15656.smPiGLPartialPermIsoFinsetIntersectionGraph`,
  `Papers.arxiv_2509_15656.smPiGRPartialPermIsoIntersectionGraph`.

## Source correspondence

- `main.tex` (`arXiv:2509.15656`), Subsection 5.1:
  - Proposition 5.5(1)–(4) (L276–284, with repairs and counterexamples for (1) and (2)):
    `card_partialPerm_fin`, `card_partialPerm_fin_two`, `card_partialPerm_fin_two_ne`,
    `card_partialPerm_lt_succ_pow`, `card_partialTransformations_eq`,
    `partialPerm_greenL_iff_ran_eq`, `partialPerm_greenR_iff_dom_eq`,
    `exists_partialPerm_dom_eq_not_greenL`, `exists_partialPerm_op_greenL_adj_disjoint_ran`,
    `partialPerm_mem_idempotents_iff_eq_partialId`, `card_idempotents_partialPerm_fin`.
  - Theorem 5.6 (L287–290): `mPiGL_partialPerm_adj_iff`, `mPiGR_partialPerm_adj_iff`.
  - Theorem 5.9 (L315–320): `nonemptySubsetIntersectionGraph`,
    `nonemptyFinsetIntersectionGraph`, `smPiGLPartialPermIsoIntersectionGraph`,
    `smPiGLPartialPermIsoFinsetIntersectionGraph`, `smPiGRPartialPermIsoIntersectionGraph`.
-/

public section

namespace Papers.arxiv_2509_15656

open Semigroup InverseSemigroup

/-! ### 1. Zero Element and Rank in `PartialPerm X` -/

section PartialPermZeroAndRank

/-- The empty partial bijection `PartialPerm.partialId ∅` is an absorbing zero in
`PartialPerm X`. -/
theorem isZeroElem_partialPerm_empty (X : Type*) :
    IsZeroElem (PartialPerm.partialId (∅ : Set X)) := fun _ ↦
  ⟨PartialPerm.ext_mem_iff fun _ _ ↦ by
      simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans,
        PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_empty_iff_false, false_and, exists_false],
   PartialPerm.ext_mem_iff fun _ _ ↦ by
      simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans,
        PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_empty_iff_false, false_and, and_false,
        exists_false]⟩

/-- A partial bijection is an absorbing zero iff it equals `PartialPerm.partialId ∅`. -/
theorem isZeroElem_partialPerm_iff {X : Type*} {f : PartialPerm X} :
    IsZeroElem f ↔ f = PartialPerm.partialId ∅ :=
  ⟨fun hf ↦ hf.unique (isZeroElem_partialPerm_empty X),
   fun h ↦ h ▸ isZeroElem_partialPerm_empty X⟩

/-- A partial bijection is an absorbing zero iff its domain is empty. -/
theorem isZeroElem_partialPerm_iff_dom_eq_empty {X : Type*} {f : PartialPerm X} :
    IsZeroElem f ↔ f.dom = ∅ := by
  rw [isZeroElem_partialPerm_iff]
  refine ⟨fun h ↦ h ▸ PartialPerm.dom_partialId ∅, fun hdom ↦ ?_⟩
  refine PartialPerm.ext_mem_iff fun x y ↦ ?_
  simp only [PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_empty_iff_false, false_and, iff_false]
  intro hmem
  have hx : x ∈ f.dom := PartialPerm.mem_dom_iff.mpr ⟨y, hmem⟩
  rw [hdom] at hx
  exact hx

/-- A partial bijection is an absorbing zero iff its range (image) is empty. -/
theorem isZeroElem_partialPerm_iff_ran_eq_empty {X : Type*} {f : PartialPerm X} :
    IsZeroElem f ↔ f.ran = ∅ := by
  rw [← isZeroElem_star_iff, isZeroElem_partialPerm_iff_dom_eq_empty, PartialPerm.dom_star]

private lemma not_isZeroElem_partialPerm_iff_ran_nonempty {X : Type*} {f : PartialPerm X} :
    ¬ IsZeroElem f ↔ f.ran.Nonempty := by
  rw [isZeroElem_partialPerm_iff_ran_eq_empty, Set.nonempty_iff_ne_empty]

private lemma not_isZeroElem_partialPerm_iff_dom_nonempty {X : Type*} {f : PartialPerm X} :
    ¬ IsZeroElem f ↔ f.dom.Nonempty := by
  rw [isZeroElem_partialPerm_iff_dom_eq_empty, Set.nonempty_iff_ne_empty]

/-- The rank of a partial bijection $f \in \mathcal{I}_X$, defined as $|\mathrm{image}(f)|$. -/
noncomputable def partialPermRank {X : Type*} (f : PartialPerm X) : ℕ :=
  f.ran.ncard

/-- Definitional expansion of `partialPermRank`. -/
lemma partialPermRank_def {X : Type*} (f : PartialPerm X) :
    partialPermRank f = f.ran.ncard := by rfl

@[simp] theorem partialPermRank_partialId {X : Type*} (A : Set X) :
    partialPermRank (PartialPerm.partialId A) = A.ncard := by
  rw [partialPermRank_def, PartialPerm.ran_partialId]

/-- The rank of the partial identity on a finite set `A` equals `A.card`. -/
theorem partialPermRank_partialId_finset {X : Type*} (A : Finset X) :
    partialPermRank (PartialPerm.partialId (A : Set X)) = A.card := by
  rw [partialPermRank_partialId, Set.ncard_coe_finset]

end PartialPermZeroAndRank

/-! ### 2. Properties of $IS_n$ and Statement-Discrepancy Witnesses -/

section SymmetricInverseProperties

/-- Bijection between `PartialPerm X` on a finite type `X` and triples `(A, B, e)` consisting of
a domain `A : Finset X`, a range `B : Finset X`, and a bijection `e : A ≃ B`. -/
noncomputable def partialPermEquivSigmaBijection (X : Type*) [Fintype X] [DecidableEq X] :
    PartialPerm X ≃ Σ (A : Finset X) (B : Finset X), (A ≃ B) where
  toFun f :=
    ⟨(Set.toFinite f.dom).toFinset, (Set.toFinite f.ran).toFinset,
      { toFun := fun x ↦
          ⟨f.applyOfMemDom ((Set.toFinite f.dom).mem_toFinset.mp x.2),
            (Set.toFinite f.ran).mem_toFinset.mpr
              (f.applyOfMemDom_mem_ran ((Set.toFinite f.dom).mem_toFinset.mp x.2))⟩
        invFun := fun y ↦
          ⟨f.symmApplyOfMemRan ((Set.toFinite f.ran).mem_toFinset.mp y.2),
            (Set.toFinite f.dom).mem_toFinset.mpr
              (f.symmApplyOfMemRan_mem_dom ((Set.toFinite f.ran).mem_toFinset.mp y.2))⟩
        left_inv := fun x ↦
          Subtype.ext (f.symmApplyOfMemRan_applyOfMemDom ((Set.toFinite f.dom).mem_toFinset.mp x.2))
        right_inv := fun y ↦
          Subtype.ext
            (f.applyOfMemDom_symmApplyOfMemRan ((Set.toFinite f.ran).mem_toFinset.mp y.2)) }⟩
  invFun p :=
    ⟨{ toFun := fun x ↦ if hx : x ∈ p.1 then some (p.2.2 ⟨x, hx⟩).1 else none
       invFun := fun y ↦ if hy : y ∈ p.2.1 then some (p.2.2.symm ⟨y, hy⟩).1 else none
       inv := fun x y ↦ by
         by_cases hx : x ∈ p.1 <;> by_cases hy : y ∈ p.2.1
         · simp only [hx, hy, ↓reduceDIte, Option.some.injEq]
           constructor
           · intro h
             have hsub : p.2.2.symm ⟨y, hy⟩ = ⟨x, hx⟩ := Subtype.ext h
             have hsub' := congrArg p.2.2 hsub
             rw [Equiv.apply_symm_apply] at hsub'
             exact (congrArg Subtype.val hsub').symm
           · intro h
             have hsub : p.2.2 ⟨x, hx⟩ = ⟨y, hy⟩ := Subtype.ext h
             have hsub' := congrArg p.2.2.symm hsub
             rw [Equiv.symm_apply_apply] at hsub'
             exact (congrArg Subtype.val hsub').symm
         · simp only [hx, hy, ↓reduceDIte, reduceCtorEq, false_iff, Option.some.injEq]
           intro h
           exact hy (h ▸ (p.2.2 ⟨x, hx⟩).2)
         · simp only [hx, hy, ↓reduceDIte, reduceCtorEq, iff_false, Option.some.injEq]
           intro h
           exact hx (h ▸ (p.2.2.symm ⟨y, hy⟩).2)
         · simp [hx, hy] }⟩
  left_inv f := by
    refine PartialPerm.ext_mem_iff fun x y ↦ ?_
    change (if hx : x ∈ (Set.toFinite f.dom).toFinset
      then some (f.applyOfMemDom ((Set.toFinite f.dom).mem_toFinset.mp hx))
      else none) = some y ↔ y ∈ f.toPEquiv x
    by_cases hx : x ∈ f.dom
    · have hx' : x ∈ (Set.toFinite f.dom).toFinset := (Set.toFinite f.dom).mem_toFinset.mpr hx
      simp only [hx', ↓reduceDIte, Option.some.injEq]
      exact ⟨fun h ↦ h ▸ f.applyOfMemDom_mem hx, fun hy ↦ f.applyOfMemDom_eq_of_mem hx hy⟩
    · have hx' : x ∉ (Set.toFinite f.dom).toFinset := mt (Set.toFinite f.dom).mem_toFinset.mp hx
      simp only [hx', ↓reduceDIte, reduceCtorEq, false_iff]
      intro hy
      exact hx (PartialPerm.mem_dom_iff.mpr ⟨y, hy⟩)
  right_inv := by
    rintro ⟨A, B, e⟩
    let g : PartialPerm X :=
      ⟨{ toFun := fun x ↦ if hx : x ∈ A then some (e ⟨x, hx⟩).1 else none
         invFun := fun y ↦ if hy : y ∈ B then some (e.symm ⟨y, hy⟩).1 else none
         inv := fun x y ↦ by
           by_cases hx : x ∈ A <;> by_cases hy : y ∈ B
           · simp only [hx, hy, ↓reduceDIte, Option.some.injEq]
             constructor
             · intro h
               have hsub := congrArg e (Subtype.ext h : e.symm ⟨y, hy⟩ = ⟨x, hx⟩)
               rw [Equiv.apply_symm_apply] at hsub
               exact (congrArg Subtype.val hsub).symm
             · intro h
               have hsub := congrArg e.symm (Subtype.ext h : e ⟨x, hx⟩ = ⟨y, hy⟩)
               rw [Equiv.symm_apply_apply] at hsub
               exact (congrArg Subtype.val hsub).symm
           · simp only [hx, hy, ↓reduceDIte, reduceCtorEq, false_iff, Option.some.injEq]
             intro h; exact hy (h ▸ (e ⟨x, hx⟩).2)
           · simp only [hx, hy, ↓reduceDIte, reduceCtorEq, iff_false, Option.some.injEq]
             intro h; exact hx (h ▸ (e.symm ⟨y, hy⟩).2)
           · simp [hx, hy] }⟩
    have hA : (Set.toFinite g.dom).toFinset = A := by
      ext x
      simp only [Set.Finite.mem_toFinset, PartialPerm.mem_dom_iff]
      change (∃ y : X, (if hx : x ∈ A then some (e ⟨x, hx⟩).1 else none) = some y) ↔ x ∈ A
      by_cases hx : x ∈ A
      · simp [hx]
      · simp [hx]
    have hB : (Set.toFinite g.ran).toFinset = B := by
      ext y
      simp only [Set.Finite.mem_toFinset, PartialPerm.mem_ran_iff]
      change (∃ x : X, (if hx : x ∈ A then some (e ⟨x, hx⟩).1 else none) = some y) ↔ y ∈ B
      constructor
      · rintro ⟨x, hx⟩
        by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceDIte, Option.some.injEq] at hx
          exact hx ▸ (e ⟨x, hxA⟩).2
        · simp [hxA] at hx
      · intro hyB
        refine ⟨(e.symm ⟨y, hyB⟩).1, ?_⟩
        simp only [(e.symm ⟨y, hyB⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    have hgen : ∀ (A' B' : Finset X) (e' : A' ≃ B'),
        A' = A → B' = B → (∀ (x : A') (x' : A), x.1 = x'.1 → (e' x).1 = (e x').1) →
        (⟨A', B', e'⟩ : Σ (A : Finset X) (B : Finset X), (A ≃ B)) = ⟨A, B, e⟩ := by
      rintro A' B' e' rfl rfl hfun
      congr 1; congr 1
      ext x
      exact hfun x x rfl
    refine hgen (Set.toFinite g.dom).toFinset (Set.toFinite g.ran).toFinset _ hA hB
      fun x x' hxx' ↦ ?_
    have hxA : x.1 ∈ A := hxx' ▸ x'.2
    have hmem : (e x').1 ∈ g.toPEquiv x.1 := by
      change (if hx : x.1 ∈ A then some (e ⟨x.1, hx⟩).1 else none) = some (e x').1
      simp only [hxA, ↓reduceDIte, Option.some.injEq]
      exact congrArg (fun z ↦ (e z).1) (Subtype.ext hxx')
    exact g.applyOfMemDom_eq_of_mem ((Set.toFinite g.dom).mem_toFinset.mp x.2) hmem

private lemma card_finset_equiv_finset {X : Type*} [DecidableEq X] (A B : Finset X) :
    Fintype.card (A ≃ B) = if A.card = B.card then A.card.factorial else 0 := by
  by_cases h : A.card = B.card
  · simp only [h, ↓reduceIte]
    have eA : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
    have eB : B ≃ Fin A.card := Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans h.symm)
    rw [Fintype.card_congr (Equiv.equivCongr eA eB), Fintype.card_perm, Fintype.card_fin, h]
  · simp only [h, ↓reduceIte]
    have : IsEmpty (A ≃ B) := ⟨fun e ↦ h <| by
      simpa only [Fintype.card_coe] using Fintype.card_congr e⟩
    exact Fintype.card_eq_zero

/-- Exact cardinality of the symmetric inverse semigroup `PartialPerm X` on any finite type `X`:
$|\mathcal{I}_X| = \sum_{k=0}^{|X|} \binom{|X|}{k}^2 k!$. -/
theorem card_partialPerm_eq_sum (X : Type*) [Fintype X] :
    Nat.card (PartialPerm X) =
      ∑ k ∈ Finset.range (Fintype.card X + 1), (Fintype.card X).choose k ^ 2 * k.factorial := by
  classical
  rw [Nat.card_congr (partialPermEquivSigmaBijection X), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp_rw [Fintype.card_sigma, card_finset_equiv_finset]
  have hinner : ∀ A : Finset X,
      (∑ B : Finset X, if A.card = B.card then A.card.factorial else 0) =
        (Fintype.card X).choose A.card * A.card.factorial := fun A ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    have hfilt : (Finset.univ.filter fun B : Finset X ↦ A.card = B.card) =
        Finset.powersetCard A.card (Finset.univ : Finset X) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ, eq_comm]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (Fintype.card X + 1))
    (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : (∑ A ∈ Finset.univ.filter (fun A : Finset X ↦ A.card = k),
      (Fintype.card X).choose A.card * A.card.factorial) =
      ∑ _ ∈ Finset.univ.filter (fun A : Finset X ↦ A.card = k),
      (Fintype.card X).choose k * k.factorial :=
    Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]
  rw [hconst, Finset.sum_const, smul_eq_mul]
  have hfilt : (Finset.univ.filter fun A : Finset X ↦ A.card = k) =
      Finset.powersetCard k (Finset.univ : Finset X) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, sq, mul_assoc]

/-- Exact cardinality of the finite symmetric inverse semigroup `PartialPerm (Fin n)`:
$|IS_n| = \sum_{k=0}^{n} \binom{n}{k}^2 k!$. -/
theorem card_partialPerm_fin (n : ℕ) :
    Nat.card (PartialPerm (Fin n)) =
      ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * k.factorial := by
  simpa only [Fintype.card_fin] using card_partialPerm_eq_sum (Fin n)

/-- Concrete cardinality $|IS_2| = 7$. -/
theorem card_partialPerm_fin_two : Nat.card (PartialPerm (Fin 2)) = 7 := by
  rw [card_partialPerm_fin]
  decide

/-- Concrete cardinality separation at $n = 2$: $|IS_2| = 7 \ne 9 = (2 + 1)^2$. -/
theorem card_partialPerm_fin_two_ne :
    Nat.card (PartialPerm (Fin 2)) ≠ (2 + 1) ^ 2 := by
  rw [card_partialPerm_fin_two]
  decide

/-- The full partial transformation semigroup $PT_n$ (`Fin n → Option (Fin n)`) has cardinality
$(n + 1)^n$. -/
theorem card_partialTransformations_eq (n : ℕ) :
    Nat.card (Fin n → Option (Fin n)) = (n + 1) ^ n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

/-- Strict inequality $|IS_n| < (n + 1)^n$ for every $n \ge 2$: every partial bijection embeds
injectively into $PT_n$, whereas the constant map $x \mapsto \mathrm{some}\,0$ is not injective. -/
theorem card_partialPerm_lt_succ_pow {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (PartialPerm (Fin n)) < (n + 1) ^ n := by
  classical
  let : Fintype (PartialPerm (Fin n)) :=
    Fintype.ofEquiv _ (partialPermEquivSigmaBijection (Fin n)).symm
  rw [Nat.card_eq_fintype_card, ← card_partialTransformations_eq n, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective
    (f := fun α : PartialPerm (Fin n) ↦ (α.toPEquiv : Fin n → Option (Fin n))) ?_ ?_
  · intro α β h
    exact PartialPerm.ext (PEquiv.ext (congrFun h))
  · intro hsurj
    let c : Fin n → Option (Fin n) := fun _ ↦ some ⟨0, by omega⟩
    obtain ⟨α, hα⟩ := hsurj c
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ α.toPEquiv ⟨0, by omega⟩ := congrFun hα ⟨0, by omega⟩
    have h1 : (⟨0, by omega⟩ : Fin n) ∈ α.toPEquiv ⟨1, by omega⟩ := congrFun hα ⟨1, by omega⟩
    have heq : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := α.toPEquiv.inj h0 h1
    have hval : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega

/-- Under left-to-right composition in `PartialPerm X`, Green's $\mathcal{L}$-relation is
characterized by equality of images: $\alpha \mathrel{\mathcal{L}} \beta \iff
\mathrm{image}(\alpha) = \mathrm{image}(\beta)$. -/
theorem partialPerm_greenL_iff_ran_eq {X : Type*} (α β : PartialPerm X) :
    GreenL α β ↔ α.ran = β.ran :=
  PartialPerm.greenL_iff_ran_eq α β

/-- Under left-to-right composition in `PartialPerm X`, Green's $\mathcal{R}$-relation is
characterized by equality of domains: $\alpha \mathrel{\mathcal{R}} \beta \iff
\mathrm{dom}(\alpha) = \mathrm{dom}(\beta)$. -/
theorem partialPerm_greenR_iff_dom_eq {X : Type*} (α β : PartialPerm X) :
    GreenR α β ↔ α.dom = β.dom :=
  PartialPerm.greenR_iff_dom_eq α β

/-- In `PartialPerm (Fin 2)` under left-to-right composition, the partial bijections $0 \mapsto 1$
and $0 \mapsto 0$ share the same domain $\{0\}$ yet are not $\mathcal{L}$-related. -/
theorem exists_partialPerm_dom_eq_not_greenL :
    ∃ α β : PartialPerm (Fin 2), α.dom = β.dom ∧ ¬ GreenL α β := by
  let α : PartialPerm (Fin 2) := ⟨PEquiv.single 0 1⟩
  let β : PartialPerm (Fin 2) := ⟨PEquiv.single 0 0⟩
  have hdom : α.dom = β.dom := by
    ext x
    simp only [PartialPerm.mem_dom_iff, α, β, PEquiv.mem_single_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ ⟨0, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ ⟨1, hx, rfl⟩⟩
  have hran : α.ran ≠ β.ran := by
    intro h
    have h1 : (1 : Fin 2) ∈ α.ran :=
      PartialPerm.mem_ran_iff.mpr ⟨0, by simp [α]⟩
    rw [h] at h1
    rcases PartialPerm.mem_ran_iff.mp h1 with ⟨x, hx⟩
    simp only [β, PEquiv.mem_single_iff] at hx
    exact absurd hx.2 (by decide)
  exact ⟨α, β, hdom, by rwa [partialPerm_greenL_iff_ran_eq]⟩

/-- Under the opposite (right-to-left) multiplication `(PartialPerm (Fin 2))ᵐᵒᵖ`, the maps
$0 \mapsto 1$ and $0 \mapsto 0$ are distinct non-zero elements with equal domains, hence
$\mathcal{L}$-related and adjacent in $\mathbf{mPiG}_{\mathcal{L}}$, yet their images are
disjoint. -/
theorem exists_partialPerm_op_greenL_adj_disjoint_ran :
    ∃ (α β : PartialPerm (Fin 2))
      (hα : ¬ IsZeroElem (MulOpposite.op α)) (hβ : ¬ IsZeroElem (MulOpposite.op β)),
      α.dom = β.dom ∧
      GreenL (MulOpposite.op α) (MulOpposite.op β) ∧
      (mPiGL (PartialPerm (Fin 2))ᵐᵒᵖ).Adj ⟨MulOpposite.op α, hα⟩ ⟨MulOpposite.op β, hβ⟩ ∧
      α.ran ∩ β.ran = ∅ := by
  let α : PartialPerm (Fin 2) := ⟨PEquiv.single 0 1⟩
  let β : PartialPerm (Fin 2) := ⟨PEquiv.single 0 0⟩
  have hα_dom : (0 : Fin 2) ∈ α.dom :=
    PartialPerm.mem_dom_iff.mpr ⟨1, by simp [α]⟩
  have hβ_dom : (0 : Fin 2) ∈ β.dom :=
    PartialPerm.mem_dom_iff.mpr ⟨0, by simp [β]⟩
  have hα_nz : ¬ IsZeroElem (MulOpposite.op α) := fun h ↦ by
    have h0 : IsZeroElem α := fun y ↦
      ⟨MulOpposite.op_injective (h (MulOpposite.op y)).2,
       MulOpposite.op_injective (h (MulOpposite.op y)).1⟩
    exact (not_isZeroElem_partialPerm_iff_dom_nonempty.mpr ⟨0, hα_dom⟩) h0
  have hβ_nz : ¬ IsZeroElem (MulOpposite.op β) := fun h ↦ by
    have h0 : IsZeroElem β := fun y ↦
      ⟨MulOpposite.op_injective (h (MulOpposite.op y)).2,
       MulOpposite.op_injective (h (MulOpposite.op y)).1⟩
    exact (not_isZeroElem_partialPerm_iff_dom_nonempty.mpr ⟨0, hβ_dom⟩) h0
  have hdom : α.dom = β.dom := by
    ext x
    simp only [PartialPerm.mem_dom_iff, α, β, PEquiv.mem_single_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ ⟨0, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ ⟨1, hx, rfl⟩⟩
  have hL : GreenL (MulOpposite.op α) (MulOpposite.op β) :=
    greenL_op_iff_greenR.mpr (partialPerm_greenR_iff_dom_eq α β |>.mpr hdom)
  have hne : (⟨MulOpposite.op α, hα_nz⟩ : Nonzero (PartialPerm (Fin 2))ᵐᵒᵖ) ≠
      ⟨MulOpposite.op β, hβ_nz⟩ := fun heq ↦ by
    have hαβ : α = β := MulOpposite.op_injective (congrArg Subtype.val heq)
    have h1 : (1 : Fin 2) ∈ β.toPEquiv 0 := by
      rw [← hαβ]; simp [α]
    simp only [β, PEquiv.mem_single_iff] at h1
    exact absurd h1.2 (by decide)
  have hdisj : α.ran ∩ β.ran = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, PartialPerm.mem_ran_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    simp only [α, PEquiv.mem_single_iff] at hx₁
    simp only [β, PEquiv.mem_single_iff] at hx₂
    exact absurd (hx₁.2.symm.trans hx₂.2) (by decide)
  exact ⟨α, β, hα_nz, hβ_nz, hdom, hL, mPiGL_adj_of_greenL hne hL, hdisj⟩

/-- A partial bijection $\alpha \in \mathcal{I}_X$ is idempotent iff $\alpha$ is the identity on
its domain. -/
theorem partialPerm_mem_idempotents_iff_eq_partialId {X : Type*} {e : PartialPerm X} :
    e ∈ idempotents (PartialPerm X) ↔ e = PartialPerm.partialId e.dom :=
  PartialPerm.mem_idempotents_iff_eq_partialId

/-- Pointwise characterization of idempotents in $\mathcal{I}_X$: $\alpha$ is idempotent iff every
pair $(x, y)$ in its graph satisfies $y = x$. -/
theorem partialPerm_isIdempotentElem_iff_eq_on_dom {X : Type*} {e : PartialPerm X} :
    IsIdempotentElem e ↔ ∀ x y : X, y ∈ e.toPEquiv x → y = x :=
  (mem_idempotents_iff_isIdempotentElem (S := PartialPerm X)).symm.trans
    PartialPerm.mem_idempotents_iff_eq

/-- Canonical bijection between subsets of $X$ and idempotents of `PartialPerm X`, sending
$A \mapsto \mathrm{id}_A$ and $e \mapsto \mathrm{dom}(e)$. -/
noncomputable def setEquivPartialPermIdempotents (X : Type*) :
    Set X ≃ idempotents (PartialPerm X) where
  toFun A := ⟨PartialPerm.partialId A, PartialPerm.partialId_mem_idempotents A⟩
  invFun e := e.1.dom
  left_inv A := PartialPerm.dom_partialId A
  right_inv e := Subtype.ext (PartialPerm.mem_idempotents_iff_eq_partialId.mp e.2).symm

@[simp] theorem setEquivPartialPermIdempotents_apply {X : Type*} (A : Set X) :
    (setEquivPartialPermIdempotents X A).1 = PartialPerm.partialId A := by rfl

@[simp] theorem setEquivPartialPermIdempotents_symm_apply {X : Type*}
    (e : idempotents (PartialPerm X)) :
    (setEquivPartialPermIdempotents X).symm e = e.1.dom := by rfl

/-- The number of idempotents in the finite symmetric inverse semigroup `PartialPerm (Fin n)` is
$2^n$. -/
theorem card_idempotents_partialPerm_fin (n : ℕ) :
    Nat.card (idempotents (PartialPerm (Fin n))) = 2 ^ n := by
  rw [← Nat.card_congr (setEquivPartialPermIdempotents (Fin n)), Nat.card_eq_fintype_card,
    Fintype.card_set, Fintype.card_fin]

end SymmetricInverseProperties

/-! ### 3. Adjacency in $\mathbf{mPiG}_{\mathcal{L}}(IS_X)$ -/

section SymmetricInverseAdjacency

/-- Two non-zero partial bijections $x, y \in \mathcal{I}_X$ are adjacent in
$\mathbf{mPiG}_{\mathcal{L}}(\mathcal{I}_X)$ iff $x \ne y$ and
$\mathrm{image}(x) \cap \mathrm{image}(y) \ne \emptyset$. -/
theorem mPiGL_partialPerm_adj_iff {X : Type*} {x y : Nonzero (PartialPerm X)} :
    (mPiGL (PartialPerm X)).Adj x y ↔ x ≠ y ∧ (x.1.ran ∩ y.1.ran).Nonempty := by
  rw [mPiGL_adj_iff_inverse, not_isZeroElem_partialPerm_iff_dom_nonempty]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨a, ha⟩
    rcases (PartialPerm.mem_dom_mul_iff).mp ha with ⟨b, hba, hb⟩
    rw [PartialPerm.dom_star] at hb
    exact ⟨b, PartialPerm.mem_ran_iff.mpr ⟨a, hba⟩, hb⟩
  · rintro ⟨b, hbx, hby⟩
    rcases PartialPerm.mem_ran_iff.mp hbx with ⟨a, hba⟩
    exact ⟨a, PartialPerm.mem_dom_mul_iff.mpr ⟨b, hba, PartialPerm.dom_star y.1 ▸ hby⟩⟩

/-- Two non-zero partial bijections $x, y \in \mathcal{I}_X$ are adjacent in
$\mathbf{mPiG}_{\mathcal{R}}(\mathcal{I}_X)$ iff $x \ne y$ and
$\mathrm{dom}(x) \cap \mathrm{dom}(y) \ne \emptyset$. -/
theorem mPiGR_partialPerm_adj_iff {X : Type*} {x y : Nonzero (PartialPerm X)} :
    (mPiGR (PartialPerm X)).Adj x y ↔ x ≠ y ∧ (x.1.dom ∩ y.1.dom).Nonempty := by
  rw [mPiGR_adj_iff_inverse, not_isZeroElem_partialPerm_iff_dom_nonempty]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨a, ha⟩
    rcases (PartialPerm.mem_dom_mul_iff).mp ha with ⟨b, hba, hb⟩
    have hbx : b ∈ x.1.dom := PartialPerm.ran_star x.1 ▸ PartialPerm.mem_ran_iff.mpr ⟨a, hba⟩
    exact ⟨b, hbx, hb⟩
  · rintro ⟨b, hbx, hby⟩
    rcases PartialPerm.mem_dom_iff.mp hbx with ⟨a, hab⟩
    exact ⟨a, PartialPerm.mem_dom_mul_iff.mpr
      ⟨b, (PEquiv.mem_iff_mem x.1.toPEquiv).mpr hab, hby⟩⟩

end SymmetricInverseAdjacency

/-! ### 4. Intersection Graph Isomorphism -/

section IntersectionGraphIsomorphism

/-- The intersection graph on the non-empty subsets of a type `X`, where distinct subsets are
adjacent iff their intersection is non-empty. -/
def nonemptySubsetIntersectionGraph (X : Type*) :
    SimpleGraph {A : Set X // A.Nonempty} where
  Adj A B := A ≠ B ∧ (A.1 ∩ B.1).Nonempty
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨x, hx⟩
    rw [Set.mem_inter_iff] at hx
    refine ⟨x, ?_⟩
    rw [Set.mem_inter_iff]
    exact ⟨hx.2, hx.1⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `nonemptySubsetIntersectionGraph`. -/
lemma nonemptySubsetIntersectionGraph_def (X : Type*) :
    nonemptySubsetIntersectionGraph X =
      { Adj := fun A B ↦ A ≠ B ∧ (A.1 ∩ B.1).Nonempty
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
          rcases h with ⟨x, hx⟩
          rw [Set.mem_inter_iff] at hx
          refine ⟨x, ?_⟩
          rw [Set.mem_inter_iff]
          exact ⟨hx.2, hx.1⟩⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

@[simp, grind =] theorem nonemptySubsetIntersectionGraph_adj {X : Type*}
    {A B : {A : Set X // A.Nonempty}} :
    (nonemptySubsetIntersectionGraph X).Adj A B ↔ A ≠ B ∧ (A.1 ∩ B.1).Nonempty := by rfl

/-- The intersection graph on the non-empty `Finset`s of a type `X`, where distinct finsets are
adjacent iff their intersection is non-empty. -/
def nonemptyFinsetIntersectionGraph (X : Type*) :
    SimpleGraph {A : Finset X // A.Nonempty} where
  Adj A B := A ≠ B ∧ ((A.1 : Set X) ∩ (B.1 : Set X)).Nonempty
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨x, hx⟩
    rw [Set.mem_inter_iff] at hx
    refine ⟨x, ?_⟩
    rw [Set.mem_inter_iff]
    exact ⟨hx.2, hx.1⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `nonemptyFinsetIntersectionGraph`. -/
lemma nonemptyFinsetIntersectionGraph_def (X : Type*) :
    nonemptyFinsetIntersectionGraph X =
      { Adj := fun A B ↦ A ≠ B ∧ ((A.1 : Set X) ∩ (B.1 : Set X)).Nonempty
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
          rcases h with ⟨x, hx⟩
          rw [Set.mem_inter_iff] at hx
          refine ⟨x, ?_⟩
          rw [Set.mem_inter_iff]
          exact ⟨hx.2, hx.1⟩⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

@[simp, grind =] theorem nonemptyFinsetIntersectionGraph_adj {X : Type*}
    {A B : {A : Finset X // A.Nonempty}} :
    (nonemptyFinsetIntersectionGraph X).Adj A B ↔
      A ≠ B ∧ ((A.1 : Set X) ∩ (B.1 : Set X)).Nonempty := by rfl

/-- Characterization of adjacency in `nonemptyFinsetIntersectionGraph X` via `Disjoint`. -/
theorem nonemptyFinsetIntersectionGraph_adj_iff_not_disjoint {X : Type*}
    {A B : {A : Finset X // A.Nonempty}} :
    (nonemptyFinsetIntersectionGraph X).Adj A B ↔ A ≠ B ∧ ¬ Disjoint A.1 B.1 := by
  classical
  rw [nonemptyFinsetIntersectionGraph_adj, ← Finset.coe_inter, Finset.coe_nonempty,
    Finset.nonempty_iff_ne_empty, Finset.disjoint_iff_inter_eq_empty]

/-- Decidable adjacency on `nonemptyFinsetIntersectionGraph X`. -/
instance instDecidableRelNonemptyFinsetIntersectionGraphAdj {X : Type*} [DecidableEq X] :
    DecidableRel (nonemptyFinsetIntersectionGraph X).Adj := fun A B ↦
  decidable_of_iff (A ≠ B ∧ ¬ Disjoint A.1 B.1)
    nonemptyFinsetIntersectionGraph_adj_iff_not_disjoint.symm

/-- Canonical isomorphism between `nonemptySubsetIntersectionGraph X` and
`nonemptyFinsetIntersectionGraph X` on a finite type `X`. -/
noncomputable def nonemptySubsetIntersectionGraphIsoFinset (X : Type*) [Fintype X] :
    nonemptySubsetIntersectionGraph X ≃g nonemptyFinsetIntersectionGraph X where
  toFun A := ⟨(Set.toFinite A.1).toFinset, (Set.toFinite A.1).toFinset_nonempty.mpr A.2⟩
  invFun A := ⟨(A.1 : Set X), Finset.coe_nonempty.mpr A.2⟩
  left_inv A := Subtype.ext (Set.toFinite A.1).coe_toFinset
  right_inv A := Subtype.ext (by ext x; simp)
  map_rel_iff' {A B} := by
    simp only [nonemptyFinsetIntersectionGraph_adj, nonemptySubsetIntersectionGraph_adj,
      Equiv.coe_fn_mk, Set.Finite.coe_toFinset, ne_eq, Subtype.ext_iff]
    refine and_congr_left fun _ ↦ not_congr ?_
    exact ⟨fun h ↦ by
      rw [← (Set.toFinite A.1).coe_toFinset, ← (Set.toFinite B.1).coe_toFinset, h],
      fun h ↦ by ext x; simp [h]⟩

@[simp] theorem nonemptySubsetIntersectionGraphIsoFinset_apply_coe {X : Type*} [Fintype X]
    (A : {A : Set X // A.Nonempty}) :
    ((nonemptySubsetIntersectionGraphIsoFinset X A).1 : Set X) = A.1 :=
  (Set.toFinite A.1).coe_toFinset

/-- Graph isomorphism between `nonzeroIdempotentGraph (PartialPerm X)` and
`nonemptySubsetIntersectionGraph X`, sending a non-zero idempotent $e$ to $\mathrm{image}(e)$. -/
noncomputable def nonzeroIdempotentGraphPartialPermIsoIntersectionGraph (X : Type*) :
    nonzeroIdempotentGraph (PartialPerm X) ≃g nonemptySubsetIntersectionGraph X where
  toFun e := ⟨e.1.ran, not_isZeroElem_partialPerm_iff_ran_nonempty.mp e.2.1⟩
  invFun A :=
    ⟨PartialPerm.partialId A.1,
      not_isZeroElem_partialPerm_iff_ran_nonempty.mpr
        (by rw [PartialPerm.ran_partialId]; exact A.2),
      PartialPerm.partialId_mem_idempotents A.1⟩
  left_inv e := nonzeroIdempotent_ext <| by
    have hid := PartialPerm.mem_idempotents_iff_eq_partialId.mp e.2.2
    have hdom : e.1.dom = e.1.ran := by
      conv_rhs => rw [hid, PartialPerm.ran_partialId]
    exact (congrArg PartialPerm.partialId hdom.symm).trans hid.symm
  right_inv A := Subtype.ext (PartialPerm.ran_partialId A.1)
  map_rel_iff' {e f} := by
    have he : e.1 = PartialPerm.partialId e.1.ran := by
      have hid := PartialPerm.mem_idempotents_iff_eq_partialId.mp e.2.2
      have hdom : e.1.dom = e.1.ran := by conv_rhs => rw [hid, PartialPerm.ran_partialId]
      exact hid.trans (congrArg PartialPerm.partialId hdom)
    have hf : f.1 = PartialPerm.partialId f.1.ran := by
      have hid := PartialPerm.mem_idempotents_iff_eq_partialId.mp f.2.2
      have hdom : f.1.dom = f.1.ran := by conv_rhs => rw [hid, PartialPerm.ran_partialId]
      exact hid.trans (congrArg PartialPerm.partialId hdom)
    simp only [nonemptySubsetIntersectionGraph_adj, nonzeroIdempotentGraph_adj,
      Equiv.coe_fn_mk, ne_eq, Subtype.ext_iff]
    have hne : e.1.ran ≠ f.1.ran ↔ e.1 ≠ f.1 := by
      refine ⟨fun h h' ↦ h (congrArg PartialPerm.ran h'), fun h h' ↦ h ?_⟩
      rw [he, hf, h']
    have hinter : (e.1.ran ∩ f.1.ran).Nonempty ↔ ¬ IsZeroElem (e.1 * f.1) := by
      conv_rhs =>
        rw [he, hf, PartialPerm.partialId_mul_partialId,
          not_isZeroElem_partialPerm_iff_ran_nonempty, PartialPerm.ran_partialId]
    exact and_congr hne hinter

@[simp] theorem nonzeroIdempotentGraphPartialPermIsoIntersectionGraph_apply_val {X : Type*}
    (e : NonzeroIdempotent (PartialPerm X)) :
    (nonzeroIdempotentGraphPartialPermIsoIntersectionGraph X e).1 = e.1.ran := by rfl

/-- For any type `X`, $\mathbf{smPiG}_{\mathcal{L}}(\mathcal{I}_X)$ is isomorphic to the
intersection graph of the non-empty subsets of `X`. -/
noncomputable def smPiGLPartialPermIsoIntersectionGraph (X : Type*) :
    smPiGL (PartialPerm X) ≃g nonemptySubsetIntersectionGraph X :=
  (smPiGLIsoNonzeroIdempotent (PartialPerm X)).trans
    (nonzeroIdempotentGraphPartialPermIsoIntersectionGraph X)

@[simp] theorem smPiGLPartialPermIsoIntersectionGraph_apply_idempotent {X : Type*}
    (e : NonzeroIdempotent (PartialPerm X)) :
    (smPiGLPartialPermIsoIntersectionGraph X
      (Quotient.mk (greenLSetoidNonzero _) ⟨e.1, e.2.1⟩)).1 = e.1.ran := by
  rw [← smPiGLIsoNonzeroIdempotent_symm_apply]
  change (nonzeroIdempotentGraphPartialPermIsoIntersectionGraph X
    (smPiGLIsoNonzeroIdempotent (PartialPerm X)
      ((smPiGLIsoNonzeroIdempotent (PartialPerm X)).symm e))).1 = e.1.ran
  rw [RelIso.apply_symm_apply]
  rfl

/-- For any finite type `X`, $\mathbf{smPiG}_{\mathcal{L}}(\mathcal{I}_X)$ is isomorphic to the
intersection graph of the non-empty `Finset`s of `X`. -/
noncomputable def smPiGLPartialPermIsoFinsetIntersectionGraph (X : Type*) [Fintype X] :
    smPiGL (PartialPerm X) ≃g nonemptyFinsetIntersectionGraph X :=
  (smPiGLPartialPermIsoIntersectionGraph X).trans (nonemptySubsetIntersectionGraphIsoFinset X)

@[simp] theorem smPiGLPartialPermIsoFinsetIntersectionGraph_apply_idempotent {X : Type*} [Fintype X]
    (e : NonzeroIdempotent (PartialPerm X)) :
    ((smPiGLPartialPermIsoFinsetIntersectionGraph X
      (Quotient.mk (greenLSetoidNonzero _) ⟨e.1, e.2.1⟩)).1 : Set X) = e.1.ran := by
  change ((nonemptySubsetIntersectionGraphIsoFinset X
    (smPiGLPartialPermIsoIntersectionGraph X
      (Quotient.mk (greenLSetoidNonzero _) ⟨e.1, e.2.1⟩))).1 : Set X) = e.1.ran
  rw [nonemptySubsetIntersectionGraphIsoFinset_apply_coe,
    smPiGLPartialPermIsoIntersectionGraph_apply_idempotent]

/-- For any type `X`, $\mathbf{smPiG}_{\mathcal{R}}(\mathcal{I}_X)$ is isomorphic to the
intersection graph of the non-empty subsets of `X`. -/
noncomputable def smPiGRPartialPermIsoIntersectionGraph (X : Type*) :
    smPiGR (PartialPerm X) ≃g nonemptySubsetIntersectionGraph X :=
  (smPiGRIsoNonzeroIdempotent (PartialPerm X)).trans
    (nonzeroIdempotentGraphPartialPermIsoIntersectionGraph X)

end IntersectionGraphIsomorphism

end Papers.arxiv_2509_15656
