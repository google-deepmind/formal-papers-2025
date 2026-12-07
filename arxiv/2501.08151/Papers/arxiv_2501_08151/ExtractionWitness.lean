module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08151.DiagramCoassoc
public import Papers.arxiv_2501_08151.InsertionMorphism

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Extraction–Insertion Symmetry

Formalizes the explicit extraction and simultaneous insertion witnesses (`ExtractWitness`,
`InsertWitness`) and proves the combinatorial extraction–insertion counting symmetry (`eq:mn` and
its n-ary generalization `extractCountFull_mul_symmFactorF`) under standard Lean axioms, following
Bruned and Hou (`arXiv:2501.08151v3`, Section 4.1, `multi_indices_QFT.tex` L2545–2655).

## Main declarations

- `ExtractWitness`, `InsertWitness`: explicit extraction and simultaneous insertion witnesses.
- `extractCountFull_mul_symmFactorF`: combinatorial counting identity
  `extractCountFull F Γbar Γ * forestSymmFactorF F * symmFactorF Γbar =
  insertCountFull F Γbar Γ * symmFactorF Γ` for nonempty `F`.

## Source correspondence

- `them: adjoint_Feyman`, `eq:mn` (`multi_indices_QFT.tex`, L2545–2655)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators

/-! ### Combinatorial Extraction–Insertion Symmetry -/

public section

/-- Extraction witness realizing `(Gs, Gbar)` as an admissible subforest extraction from `G`:
an admissible subforest `S`, a bijection `b : Fin n ≃ S.blocks`, component isomorphisms
`φ i : DiagramIso (Gs i) (inducedSubdiagram G (b i).1 ...)`, and quotient isomorphism
`ψ : DiagramIso Gbar (contract G S)`. -/
structure ExtractWitness {n : ℕ} (Gs : Fin n → ConcreteDiagram) (Gbar G : ConcreteDiagram) where
  /-- Admissible subforest of `G`. -/
  S : AdmissibleSubforest G
  /-- Ordering of blocks of `S` matched to `Gs`. -/
  b : Fin n ≃ S.blocks
  /-- Isomorphism between `Gs i` and the induced block `(b i).1`. -/
  φ : ∀ i : Fin n, DiagramIso (Gs i) (inducedSubdiagram G (b i).1 (S.blocks_valid _ (b i).2))
  /-- Isomorphism between `Gbar` and the contracted diagram `contract G S`. -/
  ψ : DiagramIso Gbar (contract G S)

/-- Insertion witness realizing `G` as a simultaneous grafting of `Gs` into `Gbar`:
an embedding of cut vertices `emb : Fin n ↪ Fin Gbar.nv`, a half-edge attachment `attach`,
and an isomorphism `χ : DiagramIso (simGraft Gs Gbar emb attach) G`. -/
structure InsertWitness {n : ℕ} (Gs : Fin n → ConcreteDiagram) (Gbar G : ConcreteDiagram) where
  /-- Distinct insertion spots in `Gbar`. -/
  emb : Fin n ↪ Fin Gbar.nv
  /-- Half-edge attachment map. -/
  attach : SimGraftAttach Gs Gbar emb
  /-- Isomorphism from the grafted diagram onto `G`. -/
  χ : DiagramIso (simGraft Gs Gbar emb attach) G

end

private noncomputable instance instFintypeDiagramIso (G₁ G₂ : ConcreteDiagram) :
    Fintype (DiagramIso G₁ G₂) := by
  classical
  exact Fintype.ofInjective (fun φ : DiagramIso G₁ G₂ ↦ (DiagramIso.vEquiv φ, DiagramIso.eEquiv φ))
    fun _ _ h ↦ DiagramIso.ext_fin (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2

private noncomputable instance instFintypeExtractWitness {n : ℕ}
    (Gs : Fin n → ConcreteDiagram) (Gbar G : ConcreteDiagram) :
    Fintype (ExtractWitness Gs Gbar G) := by
  classical
  let T := Σ (S : AdmissibleSubforest G) (b : Fin n ≃ S.blocks),
    (∀ i : Fin n, DiagramIso (Gs i) (inducedSubdiagram G (b i).1 (S.blocks_valid _ (b i).2))) ×
      DiagramIso Gbar (contract G S)
  refine Fintype.ofEquiv T
    { toFun := fun ⟨S, b, φ, ψ⟩ ↦ ⟨S, b, φ, ψ⟩
      invFun := fun w ↦ ⟨w.S, w.b, w.φ, w.ψ⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

private noncomputable instance instFintypeInsertWitness {n : ℕ}
    (Gs : Fin n → ConcreteDiagram) (Gbar G : ConcreteDiagram) :
    Fintype (InsertWitness Gs Gbar G) := by
  classical
  let T := Σ (emb : Fin n ↪ Fin Gbar.nv) (attach : SimGraftAttach Gs Gbar emb),
    DiagramIso (simGraft Gs Gbar emb attach) G
  refine Fintype.ofEquiv T
    { toFun := fun ⟨emb, attach, χ⟩ ↦ ⟨emb, attach, χ⟩
      invFun := fun w ↦ ⟨w.emb, w.attach, w.χ⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private theorem card_diagramIso_eq {G₁ G₂ : ConcreteDiagram}
    (h : G₁.toFeynmanDiagram = G₂.toFeynmanDiagram) :
    Fintype.card (DiagramIso G₁ G₂) = symmFactorF G₁.toFeynmanDiagram := by
  obtain ⟨ψ₀⟩ := ConcreteDiagram.toFeynmanDiagram_eq_iff.mp h
  let eqv : DiagramIso G₁ G₂ ≃ DiagramAut G₁ :=
    ⟨fun φ ↦ φ.trans ψ₀.symm, fun α ↦ α.trans ψ₀,
      fun φ ↦ DiagramIso.ext_fin (by ext x; simp) (by ext e; simp),
      fun α ↦ DiagramIso.ext_fin (by ext x; simp) (by ext e; simp)⟩
  let _ := DiagramAut.instFintypeDiagramAut G₁
  rw [Fintype.card_congr eqv, symmFactorF_mk, concreteSymmFactor_def]

private theorem card_diagramIso_of_ne {G₁ G₂ : ConcreteDiagram}
    (h : G₁.toFeynmanDiagram ≠ G₂.toFeynmanDiagram) : Fintype.card (DiagramIso G₁ G₂) = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun φ ↦ h (ConcreteDiagram.toFeynmanDiagram_eq_iff.mpr ⟨φ⟩)⟩

private theorem filter_ofFn_card_eq_count {m : ℕ} (u : Fin m → FeynmanDiagram) (Δ : FeynmanDiagram)
    {F : DiagramForest}
    (hF : (List.ofFn u : Multiset FeynmanDiagram) = forestToMultisetF F)
    [DecidablePred fun i : Fin m ↦ u i = Δ] :
    (∑ i : Fin m, if u i = Δ then (1 : ℕ) else 0) = F Δ := by
  classical
  have hms : Multiset.count Δ (List.ofFn u : Multiset FeynmanDiagram) = F Δ := by
    rw [hF, forestToMultisetF_def, Finsupp.sum, Multiset.count_sum']
    trans ∑ x ∈ F.support, if x = Δ then F x else 0
    · exact Finset.sum_congr rfl fun x _ ↦ Multiset.count_replicate _ _ _
    · rw [Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · exact (Finsupp.notMem_support_iff.mp hm).symm
  rw [Multiset.coe_count, List.count_eq_length_filter] at hms
  have haux : ∀ (k : ℕ) (v : Fin k → FeynmanDiagram),
      (List.filter (fun x ↦ x == Δ) (List.ofFn v)).length =
        ∑ i : Fin k, if v i = Δ then 1 else 0 := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro v; rw [List.ofFn_succ, List.filter_cons, Fin.sum_univ_succ]
      by_cases h0 : v 0 = Δ <;> simp [h0, ih, add_comm]
  have hlen : (List.filter (fun x ↦ x == Δ) (List.ofFn u)).length =
      ∑ i : Fin m, if u i = Δ then 1 else 0 := by
    convert haux m u
  exact hlen.symm.trans hms

private theorem card_ordered_blocks_eq {G : ConcreteDiagram} (S : AdmissibleSubforest G)
    {n : ℕ} (Gs : Fin n → ConcreteDiagram) {F : DiagramForest}
    (hF : (List.ofFn (fun i ↦ (Gs i).toFeynmanDiagram) : Multiset FeynmanDiagram) =
      forestToMultisetF F)
    (hS : S.extractedForest = F)
    [Fintype { b : Fin n ≃ S.blocks //
      ∀ i : Fin n, (Gs i).toFeynmanDiagram =
        (inducedSubdiagram G (b i).1 (S.blocks_valid _ (b i).2)).toFeynmanDiagram }] :
    Fintype.card { b : Fin n ≃ S.blocks //
        ∀ i : Fin n, (Gs i).toFeynmanDiagram =
          (inducedSubdiagram G (b i).1 (S.blocks_valid _ (b i).2)).toFeynmanDiagram } =
      ∏ Δ ∈ F.support, Nat.factorial (F Δ) := by
  classical
  let f : Fin n → FeynmanDiagram := fun i ↦ (Gs i).toFeynmanDiagram
  let g : S.blocks → FeynmanDiagram := fun V ↦
    (inducedSubdiagram G V.1 (S.blocks_valid _ V.2)).toFeynmanDiagram
  have hcount : ∀ Δ : FeynmanDiagram,
      Fintype.card { i : Fin n // f i = Δ } = F Δ ∧
        Fintype.card { V : S.blocks // g V = Δ } = F Δ := fun Δ ↦ by
    refine ⟨?_, ?_⟩
    · rw [Fintype.subtype_card (Finset.univ.filter fun i : Fin n ↦ f i = Δ) (fun _ ↦ by simp),
        Finset.card_filter]
      exact filter_ofFn_card_eq_count f Δ hF
    · have hFΔ : F Δ = (∑ V : S.blocks, Finsupp.single (g V) 1) Δ := by
        rw [← AdmissibleSubforest.extractedForest_def, hS]
      rw [hFΔ, Finset.sum_apply',
        Fintype.subtype_card (Finset.univ.filter fun V : S.blocks ↦ g V = Δ) (fun _ ↦ by simp),
        Finset.card_filter]
      exact Finset.sum_congr rfl fun V _ ↦ by simp only [Finsupp.single_apply]
  have hmaps_f : ∀ i : Fin n, f i ∈ F.support := fun i ↦ by
    rw [Finsupp.mem_support_iff, ← (hcount (f i)).1]
    exact (Fintype.card_pos_iff.mpr ⟨⟨i, rfl⟩⟩).ne'
  have hmaps_g : ∀ V : S.blocks, g V ∈ F.support := fun V ↦ by
    rw [Finsupp.mem_support_iff, ← (hcount (g V)).2]
    exact (Fintype.card_pos_iff.mpr ⟨⟨V, rfl⟩⟩).ne'
  let P := ∀ Δ : F.support, { i : Fin n // f i = Δ.1 } ≃ { V : S.blocks // g V = Δ.1 }
  let eqv : { b : Fin n ≃ S.blocks // ∀ i : Fin n, f i = g (b i) } ≃ P :=
    { toFun := fun ⟨b, hb⟩ ⟨Δ, _⟩ ↦
        ⟨fun ⟨i, hi⟩ ↦ ⟨b i, hi ▸ (hb i).symm⟩,
          fun ⟨V, hV⟩ ↦ ⟨b.symm V, by rw [hb (b.symm V), Equiv.apply_symm_apply, hV]⟩,
          fun ⟨i, _⟩ ↦ Subtype.ext (b.symm_apply_apply i),
          fun ⟨V, _⟩ ↦ Subtype.ext (b.apply_symm_apply V)⟩
      invFun := fun τ ↦
        ⟨{ toFun := fun i ↦ (τ ⟨f i, hmaps_f i⟩ ⟨i, rfl⟩).1
           invFun := fun V ↦ ((τ ⟨g V, hmaps_g V⟩).symm ⟨V, rfl⟩).1
           left_inv := fun i ↦ by
             dsimp only
             set V := (τ ⟨f i, hmaps_f i⟩ ⟨i, rfl⟩).1
             have hsub : (⟨g V, hmaps_g V⟩ : F.support) = ⟨f i, hmaps_f i⟩ :=
               Subtype.ext (τ ⟨f i, hmaps_f i⟩ ⟨i, rfl⟩).2
             have haux : ∀ (y : F.support) (hy : g V = y.1), y = ⟨f i, hmaps_f i⟩ →
                 ((τ y).symm ⟨V, hy⟩).1 = i := by
               rintro _ hy rfl
               exact congrArg Subtype.val ((τ ⟨f i, hmaps_f i⟩).symm_apply_apply ⟨i, rfl⟩)
             exact haux ⟨g V, hmaps_g V⟩ rfl hsub
           right_inv := fun V ↦ by
             dsimp only
             set i := ((τ ⟨g V, hmaps_g V⟩).symm ⟨V, rfl⟩).1
             have hsub : (⟨f i, hmaps_f i⟩ : F.support) = ⟨g V, hmaps_g V⟩ :=
               Subtype.ext ((τ ⟨g V, hmaps_g V⟩).symm ⟨V, rfl⟩).2
             have haux : ∀ (y : F.support) (hy : f i = y.1), y = ⟨g V, hmaps_g V⟩ →
                 (τ y ⟨i, hy⟩).1 = V := by
               rintro _ hy rfl
               exact congrArg Subtype.val ((τ ⟨g V, hmaps_g V⟩).apply_symm_apply ⟨V, rfl⟩)
             exact haux ⟨f i, hmaps_f i⟩ rfl hsub },
         fun i ↦ ((τ ⟨f i, hmaps_f i⟩ ⟨i, rfl⟩).2).symm⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ by
        funext ⟨_, _⟩; apply Equiv.ext; rintro ⟨_, hi⟩; apply Subtype.ext
        dsimp only at hi ⊢; subst hi; rfl }
  rw [Fintype.card_congr eqv, Fintype.card_pi]
  have hfac : ∀ Δ : F.support,
      Fintype.card ({ i : Fin n // f i = Δ.1 } ≃ { V : S.blocks // g V = Δ.1 }) =
        Nat.factorial (F Δ.1) := fun Δ ↦ by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq ((hcount Δ.1).1.trans (hcount Δ.1).2.symm)),
      (hcount Δ.1).1]
  simp_rw [hfac]
  exact Finset.prod_coe_sort F.support fun Δ ↦ Nat.factorial (F Δ)

private theorem prod_symmFactorF_eq {n : ℕ} (Gs : Fin n → ConcreteDiagram) {F : DiagramForest}
    (hF : (List.ofFn (fun i ↦ (Gs i).toFeynmanDiagram) : Multiset FeynmanDiagram) =
      forestToMultisetF F) :
    (∏ i : Fin n, symmFactorF (Gs i).toFeynmanDiagram) =
      ∏ Δ ∈ F.support, (symmFactorF Δ) ^ (F Δ) := by
  classical
  let f : Fin n → FeynmanDiagram := fun i ↦ (Gs i).toFeynmanDiagram
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), f i ∈ F.support := fun i _ ↦ by
    rw [Finsupp.mem_support_iff, ← filter_ofFn_card_eq_count f (f i) hF]
    exact (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, by simp⟩).ne'
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun Δ _ ↦ ?_
  have hconst : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ f i = Δ), symmFactorF (f i)) =
      ∏ _ ∈ Finset.univ.filter (fun i : Fin n ↦ f i = Δ), symmFactorF Δ :=
    Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.prod_const, Finset.card_filter]
  congr 1; exact filter_ofFn_card_eq_count f Δ hF

private theorem card_extractWitness {n : ℕ} (Gs : Fin n → ConcreteDiagram)
    (Gbar G : ConcreteDiagram) {F : DiagramForest}
    (hF : (List.ofFn (fun i ↦ (Gs i).toFeynmanDiagram) : Multiset FeynmanDiagram) =
      forestToMultisetF F) :
    Fintype.card (ExtractWitness Gs Gbar G) =
      extractCountFull F Gbar.toFeynmanDiagram G.toFeynmanDiagram *
        forestSymmFactorF F * symmFactorF Gbar.toFeynmanDiagram := by
  classical
  let T := Σ (S : AdmissibleSubforest G) (b : Fin n ≃ S.blocks),
    (∀ i : Fin n, DiagramIso (Gs i) (inducedSubdiagram G (b i).1 (S.blocks_valid _ (b i).2))) ×
      DiagramIso Gbar (contract G S)
  have heqv : ExtractWitness Gs Gbar G ≃ T :=
    ⟨fun w ↦ ⟨w.S, w.b, w.φ, w.ψ⟩, fun ⟨S, b, φ, ψ⟩ ↦ ⟨S, b, φ, ψ⟩,
      fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr heqv, Fintype.card_sigma]
  simp_rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_pi]
  have hterm : ∀ S : AdmissibleSubforest G,
      (∑ b : Fin n ≃ S.blocks,
        (∏ i : Fin n, Fintype.card (DiagramIso (Gs i)
            (inducedSubdiagram G (b i).1 (S.blocks_valid _ (b i).2)))) *
          Fintype.card (DiagramIso Gbar (contract G S))) =
        if S.extractedForest = F ∧
            (contract G S).toFeynmanDiagram = Gbar.toFeynmanDiagram then
          forestSymmFactorF F * symmFactorF Gbar.toFeynmanDiagram
        else 0 := fun S ↦ by
    by_cases hSC : S.extractedForest = F ∧
        (contract G S).toFeynmanDiagram = Gbar.toFeynmanDiagram
    · simp only [hSC, and_self, ↓reduceIte, card_diagramIso_eq hSC.2.symm, ← Finset.sum_mul]
      have hbterm : ∀ b : Fin n ≃ S.blocks,
          (∏ i : Fin n, Fintype.card (DiagramIso (Gs i)
              (inducedSubdiagram G (b i).1 (S.blocks_valid _ (b i).2)))) =
            if ∀ i : Fin n, (Gs i).toFeynmanDiagram =
                (inducedSubdiagram G (b i).1 (S.blocks_valid _ (b i).2)).toFeynmanDiagram then
              ∏ i : Fin n, symmFactorF (Gs i).toFeynmanDiagram
            else 0 := fun b ↦ by
        split_ifs with hb
        · exact Finset.prod_congr rfl fun i _ ↦ card_diagramIso_eq (hb i)
        · push Not at hb; obtain ⟨i, hi⟩ := hb
          exact Finset.prod_eq_zero (Finset.mem_univ i) (card_diagramIso_of_ne hi)
      simp_rw [hbterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        smul_eq_mul, ← Fintype.card_subtype]
      rw [card_ordered_blocks_eq S Gs hF hSC.1, prod_symmFactorF_eq Gs hF,
        ← Finset.prod_mul_distrib, ← forestSymmFactorF_def]
    · simp only [hSC, ↓reduceIte]
      by_cases hC : (contract G S).toFeynmanDiagram = Gbar.toFeynmanDiagram
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hnot : ¬ ∀ i : Fin n, (Gs i).toFeynmanDiagram =
            (inducedSubdiagram G (b i).1 (S.blocks_valid _ (b i).2)).toFeynmanDiagram := fun hb ↦
          hSC ⟨by
            rw [AdmissibleSubforest.extractedForest_def]
            refine (Fintype.sum_equiv b
              (fun i ↦ Finsupp.single (Gs i).toFeynmanDiagram 1)
              (fun V ↦ Finsupp.single
                (inducedSubdiagram G V.1 (S.blocks_valid _ V.2)).toFeynmanDiagram 1)
              fun i ↦ by rw [hb i]).symm.trans ?_
            ext Δ; rw [Finset.sum_apply']; simp only [Finsupp.single_apply]
            exact filter_ofFn_card_eq_count (fun i ↦ (Gs i).toFeynmanDiagram) Δ hF, hC⟩
        push Not at hnot; obtain ⟨i, hi⟩ := hnot
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (card_diagramIso_of_ne hi), zero_mul]
      · exact Finset.sum_eq_zero fun _ _ ↦ by rw [card_diagramIso_of_ne (Ne.symm hC), mul_zero]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    ← Fintype.card_subtype, extractCountFull_mk, concreteExtractCountFull_def, mul_assoc]

private theorem card_insertWitness {n : ℕ} (Gs : Fin n → ConcreteDiagram)
    (Gbar G : ConcreteDiagram) {F : DiagramForest}
    (hF : (List.ofFn (fun i ↦ (Gs i).toFeynmanDiagram) : Multiset FeynmanDiagram) =
      forestToMultisetF F) :
    Fintype.card (InsertWitness Gs Gbar G) =
      insertCountFull F Gbar.toFeynmanDiagram G.toFeynmanDiagram *
        symmFactorF G.toFeynmanDiagram := by
  classical
  let T := Σ (emb : Fin n ↪ Fin Gbar.nv) (attach : SimGraftAttach Gs Gbar emb),
    DiagramIso (simGraft Gs Gbar emb attach) G
  have heqv : InsertWitness Gs Gbar G ≃ T :=
    ⟨fun w ↦ ⟨w.emb, w.attach, w.χ⟩, fun ⟨emb, attach, χ⟩ ↦ ⟨emb, attach, χ⟩,
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr heqv, Fintype.card_sigma, insertCountFull_eq_concrete hF Gbar,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun emb _ ↦ ?_
  have hterm : ∀ attach : SimGraftAttach Gs Gbar emb,
      Fintype.card (DiagramIso (simGraft Gs Gbar emb attach) G) =
        if (simGraft Gs Gbar emb attach).toFeynmanDiagram = G.toFeynmanDiagram then
          symmFactorF G.toFeynmanDiagram
        else 0 := fun attach ↦ by
    split_ifs with h
    · rw [card_diagramIso_eq h, h]
    · exact card_diagramIso_of_ne h
  rw [Fintype.card_sigma]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    ← Fintype.card_subtype]

/-! #### Explicit Equivalence Between Extraction and Insertion Witnesses -/

private theorem extractWitness_ext {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} {w₁ w₂ : ExtractWitness Gs Gbar G}
    (hS : w₁.S = w₂.S) (hb : ∀ i : Fin n, (w₁.b i).1 = (w₂.b i).1)
    (hφv : ∀ i u, (inducedSubdiagram_vertexEquiv G _ _ (DiagramIso.vEquiv (w₁.φ i) u)).1 =
      (inducedSubdiagram_vertexEquiv G _ _ (DiagramIso.vEquiv (w₂.φ i) u)).1)
    (hφe : ∀ i e, (inducedSubdiagram_edgeEquiv G _ _ (DiagramIso.eEquiv (w₁.φ i) e)).1 =
      (inducedSubdiagram_edgeEquiv G _ _ (DiagramIso.eEquiv (w₂.φ i) e)).1)
    (hψv : ∀ x, match contract_vertexEquiv G w₁.S (DiagramIso.vEquiv w₁.ψ x),
        contract_vertexEquiv G w₂.S (DiagramIso.vEquiv w₂.ψ x) with
      | Sum.inl V₁, Sum.inl V₂ => V₁.1 = V₂.1
      | Sum.inr u₁, Sum.inr u₂ => u₁.1 = u₂.1
      | _, _ => False)
    (hψe : ∀ e, (contract_edgeEquiv G w₁.S (DiagramIso.eEquiv w₁.ψ e)).1 =
      (contract_edgeEquiv G w₂.S (DiagramIso.eEquiv w₂.ψ e)).1) : w₁ = w₂ := by
  rcases w₁ with ⟨S₁, b₁, φ₁, ψ₁⟩; rcases w₂ with ⟨S₂, b₂, φ₂, ψ₂⟩
  dsimp only at hS; subst hS
  have hb_eq : b₁ = b₂ := Equiv.ext fun i ↦ Subtype.ext (hb i); subst hb_eq
  have hφ_eq : φ₁ = φ₂ := funext fun i ↦ DiagramIso.ext_fin
    (Equiv.ext fun u ↦ (inducedSubdiagram_vertexEquiv G _ _).injective (Subtype.ext (hφv i u)))
    (Equiv.ext fun e ↦ (inducedSubdiagram_edgeEquiv G _ _).injective (Subtype.ext (hφe i e)))
  have hψ_eq : ψ₁ = ψ₂ := DiagramIso.ext_fin (Equiv.ext fun x ↦ by
    apply (contract_vertexEquiv G S₁).injective
    have h := hψv x
    cases h1 : contract_vertexEquiv G S₁ (DiagramIso.vEquiv ψ₁ x) with
    | inl V₁ =>
      cases h2 : contract_vertexEquiv G S₁ (DiagramIso.vEquiv ψ₂ x) with
      | inl V₂ => simp only [h1, h2] at h; exact congrArg Sum.inl (Subtype.ext h)
      | inr _ => simp only [h1, h2] at h
    | inr u₁ =>
      cases h2 : contract_vertexEquiv G S₁ (DiagramIso.vEquiv ψ₂ x) with
      | inl _ => simp only [h1, h2] at h
      | inr u₂ => simp only [h1, h2] at h; exact congrArg Sum.inr (Subtype.ext h))
    (Equiv.ext fun e ↦ (contract_edgeEquiv G S₁).injective (Subtype.ext (hψe e)))
  subst hφ_eq; subst hψ_eq; rfl

private theorem insertWitness_ext {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} {z₁ z₂ : InsertWitness Gs Gbar G}
    (hemb : z₁.emb = z₂.emb)
    (hattach : ∀ (i : Fin n) (e : Fin Gbar.ne) (he₁ : e ∈ Gbar.incEdges (z₁.emb i))
      (he₂ : e ∈ Gbar.incEdges (z₂.emb i)), z₁.attach i ⟨e, he₁⟩ = z₂.attach i ⟨e, he₂⟩)
    (hχv : ∀ (s₁ : SimGraftVertex Gs Gbar z₁.emb) (s₂ : SimGraftVertex Gs Gbar z₂.emb),
      (match s₁, s₂ with
      | Sum.inl p₁, Sum.inl p₂ => p₁ = p₂
      | Sum.inr w₁, Sum.inr w₂ => w₁.1 = w₂.1
      | _, _ => False) →
      DiagramIso.vEquiv z₁.χ ((simGraft_vertexEquiv Gs Gbar z₁.emb z₁.attach).symm s₁) =
        DiagramIso.vEquiv z₂.χ ((simGraft_vertexEquiv Gs Gbar z₂.emb z₂.attach).symm s₂))
    (hχe : ∀ s : SimGraftEdge Gs Gbar,
      DiagramIso.eEquiv z₁.χ ((simGraft_edgeEquiv Gs Gbar z₁.emb z₁.attach).symm s) =
        DiagramIso.eEquiv z₂.χ ((simGraft_edgeEquiv Gs Gbar z₂.emb z₂.attach).symm s)) :
    z₁ = z₂ := by
  rcases z₁ with ⟨emb₁, attach₁, χ₁⟩; rcases z₂ with ⟨emb₂, attach₂, χ₂⟩
  dsimp only at hemb; subst hemb
  have hattach_eq : attach₁ = attach₂ :=
    funext fun i ↦ funext fun ⟨e, he⟩ ↦ hattach i e he he
  subst hattach_eq
  have hχ_eq : χ₁ = χ₂ := DiagramIso.ext_fin (Equiv.ext fun a ↦ by
    have hs := hχv (simGraft_vertexEquiv Gs Gbar emb₁ attach₁ a)
      (simGraft_vertexEquiv Gs Gbar emb₁ attach₁ a)
    cases h : simGraft_vertexEquiv Gs Gbar emb₁ attach₁ a with
    | inl p =>
      have hp : DiagramIso.vEquiv χ₁
          ((simGraft_vertexEquiv Gs Gbar emb₁ attach₁).symm (Sum.inl p)) =
          DiagramIso.vEquiv χ₂
          ((simGraft_vertexEquiv Gs Gbar emb₁ attach₁).symm (Sum.inl p)) := by simpa [h] using hs
      rwa [← h, Equiv.symm_apply_apply] at hp
    | inr w =>
      have hw : DiagramIso.vEquiv χ₁
          ((simGraft_vertexEquiv Gs Gbar emb₁ attach₁).symm (Sum.inr w)) =
          DiagramIso.vEquiv χ₂
          ((simGraft_vertexEquiv Gs Gbar emb₁ attach₁).symm (Sum.inr w)) := by simpa [h] using hs
      rwa [← h, Equiv.symm_apply_apply] at hw)
    (Equiv.ext fun e ↦ by
      have hs := hχe (simGraft_edgeEquiv Gs Gbar emb₁ attach₁ e)
      rwa [Equiv.symm_apply_apply] at hs)
  subst hχ_eq; rfl

private noncomputable def extractToInsert_emb {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) : Fin n ↪ Fin Gbar.nv where
  toFun i := (DiagramIso.vEquiv w.ψ).symm ((contract_vertexEquiv G w.S).symm (Sum.inl (w.b i)))
  inj' _ _ h := w.b.injective <| Sum.inl.inj <|
    (contract_vertexEquiv G w.S).symm.injective ((DiagramIso.vEquiv w.ψ).symm.injective h)

private theorem extractToInsert_unique_endpoint {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) {i : Fin n}
    {e₀ : Fin Gbar.ne} (he₀ : Gbar.graph.Inc e₀ (extractToInsert_emb w i)) :
    let e_G := (contract_edgeEquiv G w.S (DiagramIso.eEquiv w.ψ e₀)).1
    ∃! x : Fin G.nv, x ∈ (w.b i).1 ∧ G.graph.Inc e_G x := by
  let e_c := DiagramIso.eEquiv w.ψ e₀
  have hinc_c : (contract G w.S).graph.Inc e_c
      ((contract_vertexEquiv G w.S).symm (Sum.inl (w.b i))) := by
    have hmap := (DiagramIso.map_inc_fin_iff w.ψ e₀ (extractToInsert_emb w i)).mpr he₀
    have hv : DiagramIso.vEquiv w.ψ (extractToInsert_emb w i) =
        (contract_vertexEquiv G w.S).symm (Sum.inl (w.b i)) :=
      (DiagramIso.vEquiv w.ψ).apply_symm_apply _
    exact hv ▸ hmap
  obtain ⟨_, ha⟩ := hinc_c
  rw [contract_isLink_iff] at ha
  obtain ⟨x, _, hxy, hx, _⟩ := ha
  have hx_mem : x ∈ (w.b i).1 := by
    by_cases hmem : ∃ V ∈ w.S.blocks, x ∈ V
    · obtain ⟨V, hV, hxV⟩ := hmem
      rw [contractProj_of_mem G w.S hV hxV] at hx
      have hVeq : V = (w.b i).1 :=
        congrArg Subtype.val (Sum.inl.inj ((contract_vertexEquiv G w.S).symm.injective hx))
      exact hVeq ▸ hxV
    · push Not at hmem; rw [contractProj_of_notMem G w.S hmem] at hx
      exact absurd ((contract_vertexEquiv G w.S).symm.injective hx) Sum.inr_ne_inl
  refine ⟨x, ⟨hx_mem, hxy.inc_left⟩, fun x' ⟨hx'_mem, hx'_inc⟩ ↦ ?_⟩
  rcases hx'_inc.eq_or_eq_of_isLink hxy with rfl | rfl
  · rfl
  · exact absurd ⟨hx_mem, hx'_mem⟩
      ((mem_contractEdges_of_isLink hxy).mp (contract_edgeEquiv G w.S e_c).2 _ (w.b i).2)

private noncomputable def extractToInsert_attach {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) :
    SimGraftAttach Gs Gbar (extractToInsert_emb w) := fun i ⟨_, he₀⟩ ↦
  let huniq := extractToInsert_unique_endpoint w (Gbar.mem_incEdges.mp he₀)
  let x := Classical.choose huniq.exists
  (DiagramIso.vEquiv (w.φ i)).symm
    ((inducedSubdiagram_vertexEquiv G (w.b i).1 (w.S.blocks_valid _ (w.b i).2)).symm
      ⟨x, (Classical.choose_spec huniq.exists).1⟩)

private theorem extractToInsert_vOut_inr {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G)
    {v : Fin Gbar.nv} (hv : ∀ i : Fin n, v ≠ extractToInsert_emb w i) :
    ∃ u : { u : Fin G.nv // ∀ V ∈ w.S.blocks, u ∉ V },
      contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ v) = Sum.inr u := by
  cases hc : contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ v) with
  | inl V =>
    exfalso; apply hv (w.b.symm V)
    apply (DiagramIso.vEquiv w.ψ).injective; apply (contract_vertexEquiv G w.S).injective
    rw [hc]
    change _ = contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ ((DiagramIso.vEquiv w.ψ).symm
      ((contract_vertexEquiv G w.S).symm (Sum.inl (w.b (w.b.symm V))))))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  | inr u => exact ⟨u, rfl⟩

private noncomputable def extractToInsert_vRawFun {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) :
    SimGraftVertex Gs Gbar (extractToInsert_emb w) → Fin G.nv
  | Sum.inl ⟨i, u⟩ =>
      (inducedSubdiagram_vertexEquiv G (w.b i).1 (w.S.blocks_valid _ (w.b i).2)
        (DiagramIso.vEquiv (w.φ i) u)).1
  | Sum.inr ⟨_, hv⟩ => (Classical.choose (extractToInsert_vOut_inr w hv)).1

private noncomputable def extractToInsert_eRawFun {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) :
    SimGraftEdge Gs Gbar → Fin G.ne
  | Sum.inl ⟨i, eᵢ⟩ =>
      (inducedSubdiagram_edgeEquiv G (w.b i).1 (w.S.blocks_valid _ (w.b i).2)
        (DiagramIso.eEquiv (w.φ i) eᵢ)).1
  | Sum.inr e₀ => (contract_edgeEquiv G w.S (DiagramIso.eEquiv w.ψ e₀)).1

private noncomputable def extractToInsert_vRaw {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) :
    SimGraftVertex Gs Gbar (extractToInsert_emb w) ≃ Fin G.nv := by
  classical
  let emb := extractToInsert_emb w
  let vRawInv : Fin G.nv → SimGraftVertex Gs Gbar emb := fun x ↦
    if h : ∃ V ∈ w.S.blocks, x ∈ V then
      let i := w.b.symm ⟨h.choose, h.choose_spec.1⟩
      Sum.inl ⟨i, (DiagramIso.vEquiv (w.φ i)).symm
        ((inducedSubdiagram_vertexEquiv G (w.b i).1 (w.S.blocks_valid _ (w.b i).2)).symm
          ⟨x, by simpa [i] using h.choose_spec.2⟩)⟩
    else
      Sum.inr ⟨(DiagramIso.vEquiv w.ψ).symm
          ((contract_vertexEquiv G w.S).symm (Sum.inr ⟨x, fun V hV hxV ↦ h ⟨V, hV, hxV⟩⟩)),
        fun i heq ↦ by
          have h1 : contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ (emb i)) =
              Sum.inr ⟨x, fun V hV hxV ↦ h ⟨V, hV, hxV⟩⟩ := by rw [← heq]; simp
          have h2 : contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ (emb i)) =
              Sum.inl (w.b i) := by
            change contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ ((DiagramIso.vEquiv w.ψ).symm
              ((contract_vertexEquiv G w.S).symm (Sum.inl (w.b i))))) = _; simp
          exact Sum.inl_ne_inr (h2.symm.trans h1)⟩
  refine ⟨extractToInsert_vRawFun w, vRawInv, fun s ↦ ?_, fun x ↦ ?_⟩
  · cases s with
    | inl iu =>
      rcases iu with ⟨i, u⟩; dsimp only [extractToInsert_vRawFun, vRawInv]
      set y := inducedSubdiagram_vertexEquiv G (w.b i).1 (w.S.blocks_valid _ (w.b i).2)
        (DiagramIso.vEquiv (w.φ i) u)
      have hy : ∃ V ∈ w.S.blocks, y.1 ∈ V := ⟨(w.b i).1, (w.b i).2, y.2⟩
      rw [dite_eq_left hy]
      have hi : w.b.symm ⟨hy.choose, hy.choose_spec.1⟩ = i :=
        (congrArg w.b.symm (Subtype.ext
          (w.S.eq_of_mem_of_mem hy.choose_spec.1 (w.b i).2 hy.choose_spec.2 y.2))).trans
          (w.b.symm_apply_apply i)
      have haux : ∀ (j : Fin n), j = i → ∀ (hyj : y.1 ∈ (w.b j).1),
          (⟨j, (DiagramIso.vEquiv (w.φ j)).symm
            ((inducedSubdiagram_vertexEquiv G (w.b j).1
              (w.S.blocks_valid _ (w.b j).2)).symm ⟨y.1, hyj⟩)⟩ :
            Σ k : Fin n, Fin (Gs k).nv) = ⟨i, u⟩ := fun j hj hyj ↦ by
        subst hj; congr 1
        exact (Equiv.symm_apply_eq _).mpr ((Equiv.symm_apply_eq _).mpr (Subtype.ext rfl))
      exact congrArg Sum.inl (haux _ hi _)
    | inr vw =>
      rcases vw with ⟨v, hv⟩; dsimp only [extractToInsert_vRawFun, vRawInv]
      set u := Classical.choose (extractToInsert_vOut_inr w hv)
      have hu : contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ v) = Sum.inr u :=
        Classical.choose_spec (extractToInsert_vOut_inr w hv)
      rw [dite_eq_right (fun ⟨V, hV, huV⟩ ↦ u.2 V hV huV)]
      apply congrArg Sum.inr; apply Subtype.ext
      apply (DiagramIso.vEquiv w.ψ).injective; apply (contract_vertexEquiv G w.S).injective
      simp only [Equiv.apply_symm_apply]; exact (congrArg Sum.inr (Subtype.ext rfl)).trans hu.symm
  · dsimp only [extractToInsert_vRawFun, vRawInv]
    split_ifs with h
    · dsimp only; simp only [Equiv.apply_symm_apply]
    · dsimp only
      set v := (DiagramIso.vEquiv w.ψ).symm
        ((contract_vertexEquiv G w.S).symm (Sum.inr ⟨x, fun V hV hxV ↦ h ⟨V, hV, hxV⟩⟩))
      have hv : ∀ i : Fin n, v ≠ emb i := fun i heq ↦ by
        have h1 : contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ (emb i)) =
            Sum.inr ⟨x, fun V hV hxV ↦ h ⟨V, hV, hxV⟩⟩ := by rw [← heq]; simp [v]
        have h2 : contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ (emb i)) =
            Sum.inl (w.b i) := by
          change contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ ((DiagramIso.vEquiv w.ψ).symm
            ((contract_vertexEquiv G w.S).symm (Sum.inl (w.b i))))) = _; simp
        exact Sum.inl_ne_inr (h2.symm.trans h1)
      have hspec := Classical.choose_spec (extractToInsert_vOut_inr w hv)
      have heq : contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ v) =
          Sum.inr ⟨x, fun V hV hxV ↦ h ⟨V, hV, hxV⟩⟩ := by simp [v]
      exact congrArg Subtype.val (Sum.inr.inj (hspec.symm.trans heq))

private noncomputable def extractToInsert_eRaw {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) :
    SimGraftEdge Gs Gbar ≃ Fin G.ne := by
  classical
  let eRawInv : Fin G.ne → SimGraftEdge Gs Gbar := fun e ↦
    if h : ∃ V ∈ w.S.blocks, e ∈ inducedEdges G V then
      let i := w.b.symm ⟨h.choose, h.choose_spec.1⟩
      Sum.inl ⟨i, (DiagramIso.eEquiv (w.φ i)).symm
        ((inducedSubdiagram_edgeEquiv G (w.b i).1 (w.S.blocks_valid _ (w.b i).2)).symm
          ⟨e, by simpa [i] using h.choose_spec.2⟩)⟩
    else
      Sum.inr ((DiagramIso.eEquiv w.ψ).symm
        ((contract_edgeEquiv G w.S).symm ⟨e, mem_contractEdges.mpr fun V hV heV ↦ h ⟨V, hV, heV⟩⟩))
  refine ⟨extractToInsert_eRawFun w, eRawInv, fun s ↦ ?_, fun e ↦ ?_⟩
  · cases s with
    | inl ie =>
      rcases ie with ⟨i, eᵢ⟩; dsimp only [extractToInsert_eRawFun, eRawInv]
      set e' := inducedSubdiagram_edgeEquiv G (w.b i).1 (w.S.blocks_valid _ (w.b i).2)
        (DiagramIso.eEquiv (w.φ i) eᵢ)
      have he : ∃ V ∈ w.S.blocks, e'.1 ∈ inducedEdges G V := ⟨(w.b i).1, (w.b i).2, e'.2⟩
      rw [dite_eq_left he]
      have hVeq : he.choose = (w.b i).1 := by
        obtain ⟨u, hu, _, _, huv⟩ := mem_inducedEdges.mp he.choose_spec.2
        obtain ⟨u', hu', v', hv', hu'v'⟩ := mem_inducedEdges.mp e'.2
        rcases huv.left_eq_or_eq hu'v' with rfl | rfl
        · exact w.S.eq_of_mem_of_mem he.choose_spec.1 (w.b i).2 hu hu'
        · exact w.S.eq_of_mem_of_mem he.choose_spec.1 (w.b i).2 hu hv'
      have hi : w.b.symm ⟨he.choose, he.choose_spec.1⟩ = i :=
        (congrArg w.b.symm (Subtype.ext hVeq)).trans (w.b.symm_apply_apply i)
      have haux : ∀ (j : Fin n), j = i → ∀ (hej : e'.1 ∈ inducedEdges G (w.b j).1),
          (⟨j, (DiagramIso.eEquiv (w.φ j)).symm
            ((inducedSubdiagram_edgeEquiv G (w.b j).1
              (w.S.blocks_valid _ (w.b j).2)).symm ⟨e'.1, hej⟩)⟩ :
            Σ k : Fin n, Fin (Gs k).ne) = ⟨i, eᵢ⟩ := fun j hj hej ↦ by
        subst hj; congr 1
        exact (Equiv.symm_apply_eq _).mpr ((Equiv.symm_apply_eq _).mpr (Subtype.ext rfl))
      exact congrArg Sum.inl (haux _ hi _)
    | inr e₀ =>
      dsimp only [extractToInsert_eRawFun, eRawInv]
      set e_c := DiagramIso.eEquiv w.ψ e₀
      have hnot : ¬ ∃ V ∈ w.S.blocks, (contract_edgeEquiv G w.S e_c).1 ∈ inducedEdges G V :=
        fun ⟨V, hV, heV⟩ ↦ mem_contractEdges.mp (contract_edgeEquiv G w.S e_c).2 V hV heV
      rw [dite_eq_right hnot]; apply congrArg Sum.inr
      have heq : (⟨(contract_edgeEquiv G w.S e_c).1,
          mem_contractEdges.mpr fun V hV heV ↦ hnot ⟨V, hV, heV⟩⟩ : contractEdges G w.S) =
          contract_edgeEquiv G w.S e_c := Subtype.ext rfl
      rw [heq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · dsimp only [extractToInsert_eRawFun, eRawInv]
    split_ifs <;> simp only [Equiv.apply_symm_apply]

private noncomputable def extractToInsert_χ {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) :
    DiagramIso (simGraft Gs Gbar (extractToInsert_emb w) (extractToInsert_attach w)) G := by
  let emb := extractToInsert_emb w; let attach := extractToInsert_attach w
  let vRaw := extractToInsert_vRaw w; let eRaw := extractToInsert_eRaw w
  have hend : ∀ (e₀ : Fin Gbar.ne) (x₀ : Fin Gbar.nv) (hx₀ : Gbar.graph.Inc e₀ x₀),
      G.graph.Inc (eRaw (Sum.inr e₀))
        (vRaw (simGraftEndpoint Gs Gbar emb attach e₀ x₀ hx₀)) ∧
      contractProj G w.S (vRaw (simGraftEndpoint Gs Gbar emb attach e₀ x₀ hx₀)) =
        DiagramIso.vEquiv w.ψ x₀ := fun e₀ x₀ hx₀ ↦ by
    by_cases hcut : ∃ i : Fin n, x₀ = emb i
    · obtain ⟨i, rfl⟩ := hcut; rw [simGraftEndpoint_of_eq hx₀]
      have hv_eq : vRaw (Sum.inl ⟨i, attach i ⟨e₀, Gbar.mem_incEdges.mpr hx₀⟩⟩) =
          Classical.choose (extractToInsert_unique_endpoint w hx₀).exists := by
        change extractToInsert_vRaw w
          (Sum.inl ⟨i, attach i ⟨e₀, Gbar.mem_incEdges.mpr hx₀⟩⟩) = _
        have hfun : ∀ s : SimGraftVertex Gs Gbar (extractToInsert_emb w),
            extractToInsert_vRaw w s = extractToInsert_vRawFun w s := fun _ ↦ rfl
        rw [hfun]
        dsimp only [extractToInsert_vRawFun, attach, extractToInsert_attach]
        simp only [Equiv.apply_symm_apply]
      have hspec := Classical.choose_spec (extractToInsert_unique_endpoint w hx₀).exists
      rw [hv_eq]
      refine ⟨hspec.2, ?_⟩
      rw [contractProj_of_mem G w.S (w.b i).2 hspec.1]
      exact ((DiagramIso.vEquiv w.ψ).apply_symm_apply _).symm
    · push Not at hcut; rw [simGraftEndpoint_of_ne hx₀ hcut]
      set u := Classical.choose (extractToInsert_vOut_inr w hcut)
      have hu : contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ x₀) = Sum.inr u :=
        Classical.choose_spec (extractToInsert_vOut_inr w hcut)
      have hproj : contractProj G w.S u.1 = DiagramIso.vEquiv w.ψ x₀ := by
        rw [contractProj_of_notMem G w.S u.2]
        exact (contract_vertexEquiv G w.S).symm_apply_eq.mpr hu.symm
      obtain ⟨_, ha⟩ := (DiagramIso.map_inc_fin_iff w.ψ e₀ x₀).mpr hx₀
      rw [contract_isLink_iff] at ha; obtain ⟨x, _, hxy, hx, _⟩ := ha
      rw [← hproj, contractProj_eq_iff] at hx
      rcases hx with rfl | ⟨V, hV, _, huV⟩
      · exact ⟨hxy.inc_left, hproj⟩
      · exact absurd huV (u.2 V hV)
  refine DiagramIso.mkFin ((simGraft_vertexEquiv Gs Gbar emb attach).trans vRaw)
    ((simGraft_edgeEquiv Gs Gbar emb attach).trans eRaw) fun e a b ↦ ?_
  rw [simGraft_isLink_iff]; simp only [Equiv.trans_apply]
  cases he : simGraft_edgeEquiv Gs Gbar emb attach e with
  | inl ie =>
    rcases ie with ⟨i, eᵢ⟩
    have hl_iff : ∀ u v : Fin (Gs i).nv, (Gs i).graph.IsLink eᵢ u v ↔
        G.graph.IsLink (eRaw (Sum.inl ⟨i, eᵢ⟩))
          (vRaw (Sum.inl ⟨i, u⟩)) (vRaw (Sum.inl ⟨i, v⟩)) := fun u v ↦ by
      change (Gs i).graph.IsLink eᵢ u v ↔ G.graph.IsLink
        (inducedSubdiagram_edgeEquiv G _ _ (DiagramIso.eEquiv (w.φ i) eᵢ)).1
        (inducedSubdiagram_vertexEquiv G _ _ (DiagramIso.vEquiv (w.φ i) u)).1
        (inducedSubdiagram_vertexEquiv G _ _ (DiagramIso.vEquiv (w.φ i) v)).1
      rw [← DiagramIso.map_isLink_fin_iff (w.φ i) eᵢ u v, inducedSubdiagram_isLink_iff]
    constructor
    · rintro ⟨u, v, huv, ha, hb⟩; rw [ha, hb]; exact (hl_iff u v).mp huv
    · intro hG; obtain ⟨u, v, _, huv⟩ := (Gs i).exists_isLink eᵢ
      have hG' := (hl_iff u v).mp huv
      rcases hG.left_eq_or_eq hG' with ha | ha
      · have hb : vRaw (simGraft_vertexEquiv Gs Gbar emb attach b) = vRaw (Sum.inl ⟨i, v⟩) :=
          (hG.symm.left_eq_or_eq hG').elim (fun h ↦ absurd (ha.trans h.symm) (G.ne_of_isLink hG)) id
        exact ⟨u, v, huv, vRaw.injective ha, vRaw.injective hb⟩
      · have hb : vRaw (simGraft_vertexEquiv Gs Gbar emb attach b) = vRaw (Sum.inl ⟨i, u⟩) :=
          (hG.symm.left_eq_or_eq hG').elim id (fun h ↦ absurd (ha.trans h.symm) (G.ne_of_isLink hG))
        exact ⟨v, u, huv.symm, vRaw.injective ha, vRaw.injective hb⟩
  | inr e₀ =>
    constructor
    · rintro ⟨x₀, y₀, hxy₀, ha, hb⟩; rw [ha, hb]
      obtain ⟨hx_inc, hx_proj⟩ := hend e₀ x₀ hxy₀.inc_left
      obtain ⟨hy_inc, hy_proj⟩ := hend e₀ y₀ hxy₀.inc_right
      obtain ⟨z, hz⟩ := hx_inc
      have hne_proj : DiagramIso.vEquiv w.ψ x₀ ≠ DiagramIso.vEquiv w.ψ y₀ :=
        (DiagramIso.vEquiv w.ψ).injective.ne (Gbar.ne_of_isLink hxy₀)
      have hz_eq : z = vRaw (simGraftEndpoint Gs Gbar emb attach e₀ y₀ hxy₀.inc_right) :=
        (hy_inc.eq_or_eq_of_isLink hz).elim
          (fun heq ↦ absurd (by rw [← hx_proj, ← hy_proj, heq]) hne_proj) Eq.symm
      exact hz_eq ▸ hz
    · intro hG
      have hc : (contract G w.S).graph.IsLink (DiagramIso.eEquiv w.ψ e₀)
          (contractProj G w.S (vRaw (simGraft_vertexEquiv Gs Gbar emb attach a)))
          (contractProj G w.S (vRaw (simGraft_vertexEquiv Gs Gbar emb attach b))) := by
        rw [contract_isLink_iff]; exact ⟨_, _, hG, rfl, rfl⟩
      let x₀ := (DiagramIso.vEquiv w.ψ).symm
        (contractProj G w.S (vRaw (simGraft_vertexEquiv Gs Gbar emb attach a)))
      let y₀ := (DiagramIso.vEquiv w.ψ).symm
        (contractProj G w.S (vRaw (simGraft_vertexEquiv Gs Gbar emb attach b)))
      have hxy₀ : Gbar.graph.IsLink e₀ x₀ y₀ := by
        rw [← DiagramIso.map_isLink_fin_iff w.ψ e₀ x₀ y₀]; simpa [x₀, y₀] using hc
      refine ⟨x₀, y₀, hxy₀, vRaw.injective ?_, vRaw.injective ?_⟩
      · obtain ⟨hx_inc, hx_proj⟩ := hend e₀ x₀ hxy₀.inc_left
        rcases hx_inc.eq_or_eq_of_isLink hG with heq | heq
        · exact heq.symm
        · exfalso
          have hx_eq : DiagramIso.vEquiv w.ψ x₀ =
              contractProj G w.S (vRaw (simGraft_vertexEquiv Gs Gbar emb attach b)) := by
            rw [← hx_proj, heq]
          exact (contract G w.S).not_isLoopAt _ _ (by simpa [x₀, ← hx_eq] using hc)
      · obtain ⟨hy_inc, hy_proj⟩ := hend e₀ y₀ hxy₀.inc_right
        rcases hy_inc.eq_or_eq_of_isLink hG with heq | heq
        · exfalso
          have hy_eq : DiagramIso.vEquiv w.ψ y₀ =
              contractProj G w.S (vRaw (simGraft_vertexEquiv Gs Gbar emb attach a)) := by
            rw [← hy_proj, heq]
          exact (contract G w.S).not_isLoopAt _ _ (by simpa [y₀, ← hy_eq] using hc)
        · exact heq.symm

private noncomputable def extractToInsert {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) : InsertWitness Gs Gbar G :=
  ⟨extractToInsert_emb w, extractToInsert_attach w, extractToInsert_χ w⟩

private theorem extractToInsert_χ_inl_v {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) (i : Fin n) (u : Fin (Gs i).nv) :
    DiagramIso.vEquiv (extractToInsert w).χ
        ((simGraft_vertexEquiv Gs Gbar (extractToInsert w).emb (extractToInsert w).attach).symm
          (Sum.inl ⟨i, u⟩)) =
      (inducedSubdiagram_vertexEquiv G (w.b i).1 (w.S.blocks_valid _ (w.b i).2)
        (DiagramIso.vEquiv (w.φ i) u)).1 := by
  change DiagramIso.vEquiv (extractToInsert_χ w)
    ((simGraft_vertexEquiv Gs Gbar _ _).symm (Sum.inl ⟨i, u⟩)) = _
  rw [extractToInsert_χ, DiagramIso.vEquiv_mkFin, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

private theorem extractToInsert_χ_inr_v {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G)
    (v : { v : Fin Gbar.nv // ∀ i : Fin n, v ≠ (extractToInsert w).emb i }) :
    DiagramIso.vEquiv (extractToInsert w).χ
        ((simGraft_vertexEquiv Gs Gbar (extractToInsert w).emb (extractToInsert w).attach).symm
          (Sum.inr v)) = (Classical.choose (extractToInsert_vOut_inr w v.2)).1 ∧
    contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ v.1) =
      Sum.inr (Classical.choose (extractToInsert_vOut_inr w v.2)) := by
  refine ⟨?_, Classical.choose_spec (extractToInsert_vOut_inr w v.2)⟩
  change DiagramIso.vEquiv (extractToInsert_χ w)
    ((simGraft_vertexEquiv Gs Gbar _ _).symm (Sum.inr v)) = _
  rw [extractToInsert_χ, DiagramIso.vEquiv_mkFin, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

private theorem extractToInsert_χ_inl_e {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) (i : Fin n) (eᵢ : Fin (Gs i).ne) :
    DiagramIso.eEquiv (extractToInsert w).χ
        ((simGraft_edgeEquiv Gs Gbar (extractToInsert w).emb (extractToInsert w).attach).symm
          (Sum.inl ⟨i, eᵢ⟩)) =
      (inducedSubdiagram_edgeEquiv G (w.b i).1 (w.S.blocks_valid _ (w.b i).2)
        (DiagramIso.eEquiv (w.φ i) eᵢ)).1 := by
  change DiagramIso.eEquiv (extractToInsert_χ w)
    ((simGraft_edgeEquiv Gs Gbar _ _).symm (Sum.inl ⟨i, eᵢ⟩)) = _
  rw [extractToInsert_χ, DiagramIso.eEquiv_mkFin, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

private theorem extractToInsert_χ_inr_e {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) (e₀ : Fin Gbar.ne) :
    DiagramIso.eEquiv (extractToInsert w).χ
        ((simGraft_edgeEquiv Gs Gbar (extractToInsert w).emb (extractToInsert w).attach).symm
          (Sum.inr e₀)) = (contract_edgeEquiv G w.S (DiagramIso.eEquiv w.ψ e₀)).1 := by
  change DiagramIso.eEquiv (extractToInsert_χ w)
    ((simGraft_edgeEquiv Gs Gbar _ _).symm (Sum.inr e₀)) = _
  rw [extractToInsert_χ, DiagramIso.eEquiv_mkFin, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

private noncomputable def zV {n : ℕ} {Gs : Fin n → ConcreteDiagram} {Gbar G : ConcreteDiagram}
    (z : InsertWitness Gs Gbar G) (s : SimGraftVertex Gs Gbar z.emb) : Fin G.nv :=
  DiagramIso.vEquiv z.χ ((simGraft_vertexEquiv Gs Gbar z.emb z.attach).symm s)

private noncomputable def zE {n : ℕ} {Gs : Fin n → ConcreteDiagram} {Gbar G : ConcreteDiagram}
    (z : InsertWitness Gs Gbar G) (s : SimGraftEdge Gs Gbar) : Fin G.ne :=
  DiagramIso.eEquiv z.χ ((simGraft_edgeEquiv Gs Gbar z.emb z.attach).symm s)

private theorem zV_inj {n : ℕ} {Gs : Fin n → ConcreteDiagram} {Gbar G : ConcreteDiagram}
    (z : InsertWitness Gs Gbar G) : Function.Injective (zV z) :=
  (DiagramIso.vEquiv z.χ).injective.comp
    (simGraft_vertexEquiv Gs Gbar z.emb z.attach).symm.injective

private noncomputable def insertBlock {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (z : InsertWitness Gs Gbar G) (i : Fin n) : Finset (Fin G.nv) :=
  Finset.univ.image fun u : Fin (Gs i).nv ↦ zV z (Sum.inl ⟨i, u⟩)

private theorem mem_insertBlock {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (z : InsertWitness Gs Gbar G) (i : Fin n) (x : Fin G.nv) :
    x ∈ insertBlock z i ↔ ∃ u : Fin (Gs i).nv, zV z (Sum.inl ⟨i, u⟩) = x := by simp [insertBlock]

private theorem zE_inl_mem_induced {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (z : InsertWitness Gs Gbar G) (i : Fin n) (eᵢ : Fin (Gs i).ne) :
    zE z (Sum.inl ⟨i, eᵢ⟩) ∈ inducedEdges G (insertBlock z i) := by
  obtain ⟨u, v, _, huv⟩ := (Gs i).exists_isLink eᵢ
  have hG : G.graph.IsLink (zE z (Sum.inl ⟨i, eᵢ⟩)) (zV z (Sum.inl ⟨i, u⟩))
      (zV z (Sum.inl ⟨i, v⟩)) := by
    change G.graph.IsLink (DiagramIso.eEquiv z.χ _) (DiagramIso.vEquiv z.χ _)
      (DiagramIso.vEquiv z.χ _)
    rw [DiagramIso.map_isLink_fin_iff, simGraft_isLink_iff, Equiv.apply_symm_apply]
    exact ⟨u, v, huv, Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _⟩
  exact (mem_inducedEdges_of_isLink hG).mpr
    ⟨(mem_insertBlock z i _).mpr ⟨u, rfl⟩, (mem_insertBlock z i _).mpr ⟨v, rfl⟩⟩

private theorem insertBlock_valid {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (z : InsertWitness Gs Gbar G) (i : Fin n) :
    IsConnectedVertexBlock G (insertBlock z i) := by
  have hf_inj : Function.Injective (fun u : Fin (Gs i).nv ↦ zV z (Sum.inl ⟨i, u⟩)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inl.inj (zV_inj z h))).2
  rw [isConnectedVertexBlock_iff]
  refine ⟨by simpa [insertBlock, Finset.card_image_of_injective Finset.univ hf_inj] using
      (Gs i).two_le_nv, ?_⟩
  rw [Graph.connected_iff_forall_reachable]
  have h0 : Fin (Gs i).nv := ⟨0, Nat.lt_of_lt_of_le (by omega) (Gs i).two_le_nv⟩
  refine ⟨⟨zV z (Sum.inl ⟨i, h0⟩), Finset.mem_coe.mpr (Finset.mem_image_of_mem _
    (Finset.mem_univ h0))⟩, ?_⟩
  rintro a b ha hb
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  have hwalk : ∀ {a b : Fin (Gs i).nv}, (Gs i).graph.Walk a b →
      (G.graph.induce (insertBlock z i : Set (Fin G.nv))).Reachable
        (zV z (Sum.inl ⟨i, a⟩)) (zV z (Sum.inl ⟨i, b⟩)) := fun p ↦ by
    induction p with
    | nil =>
      exact Graph.Reachable.refl
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    | @cons x y _ eᵢ hl _ ih =>
      have heG : G.graph.IsLink (zE z (Sum.inl ⟨i, eᵢ⟩)) (zV z (Sum.inl ⟨i, x⟩))
          (zV z (Sum.inl ⟨i, y⟩)) := by
        change G.graph.IsLink (DiagramIso.eEquiv z.χ _) (DiagramIso.vEquiv z.χ _)
          (DiagramIso.vEquiv z.χ _)
        rw [DiagramIso.map_isLink_fin_iff, simGraft_isLink_iff, Equiv.apply_symm_apply]
        exact ⟨x, y, hl, Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _⟩
      have hl_ind : (G.graph.induce (insertBlock z i : Set (Fin G.nv))).IsLink
          (zE z (Sum.inl ⟨i, eᵢ⟩)) (zV z (Sum.inl ⟨i, x⟩)) (zV z (Sum.inl ⟨i, y⟩)) :=
        ⟨heG, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ x)),
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ y))⟩
      exact hl_ind.reachable.trans ih
  have hr := (Gs i).connected.reachable ((Gs i).mem_vertexSet u) ((Gs i).mem_vertexSet v)
  rw [Graph.reachable_def] at hr; exact let ⟨_, ⟨p⟩⟩ := hr; hwalk p

private theorem insertBlock_inj {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (z : InsertWitness Gs Gbar G) :
    Function.Injective (insertBlock z) := by
  intro i j h
  have h0 : Fin (Gs i).nv := ⟨0, Nat.lt_of_lt_of_le (by omega) (Gs i).two_le_nv⟩
  have hmem : zV z (Sum.inl ⟨i, h0⟩) ∈ insertBlock z j := by
    rw [← h]; exact (mem_insertBlock z i _).mpr ⟨h0, rfl⟩
  obtain ⟨u, hu⟩ := (mem_insertBlock z j _).mp hmem
  exact (Sigma.mk.inj_iff.mp (Sum.inl.inj (zV_inj z hu))).1.symm

private noncomputable def insertToExtract_S {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) :
    AdmissibleSubforest G where
  blocks := Finset.univ.image (insertBlock z)
  blocks_nonempty := ⟨insertBlock z ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  blocks_valid := fun _ hV ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV; exact insertBlock_valid z i
  blocks_disjoint := fun _ hV₁ _ hV₂ hne ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV₁)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV₂)
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨_, hu₁⟩ := (mem_insertBlock z i x).mp hx₁
    obtain ⟨_, hu₂⟩ := (mem_insertBlock z j x).mp hx₂
    have hij := congrArg Sigma.fst (Sum.inl.inj (zV_inj z (hu₁.trans hu₂.symm))); subst hij; rfl
  not_full := fun hfull ↦ by
    obtain ⟨x₀, y₀, hne₀, _⟩ := Gbar.exists_isLink ⟨0, Gbar.ne_pos⟩
    have hm : ∀ k : Fin n, insertBlock z k = Finset.univ := fun k ↦ by
      have hk := Finset.mem_image_of_mem (insertBlock z) (Finset.mem_univ k)
      rwa [hfull, Finset.mem_singleton] at hk
    have hnot : ∀ (v : Fin Gbar.nv) (hv : ∀ i : Fin n, v ≠ z.emb i),
        zV z (Sum.inr ⟨v, hv⟩) ∉ insertBlock z ⟨0, hn⟩ := fun v hv hm0 ↦ by
      obtain ⟨_, hu⟩ := (mem_insertBlock z ⟨0, hn⟩ _).mp hm0
      exact Sum.inr_ne_inl (zV_inj z hu.symm)
    by_cases hx : ∃ i : Fin n, x₀ = z.emb i <;> by_cases hy : ∃ j : Fin n, y₀ = z.emb j
    · obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
      exact hne₀ (congrArg z.emb (insertBlock_inj z ((hm i).trans (hm j).symm)))
    · push Not at hy; exact hnot y₀ hy ((hm ⟨0, hn⟩) ▸ Finset.mem_univ _)
    · push Not at hx; exact hnot x₀ hx ((hm ⟨0, hn⟩) ▸ Finset.mem_univ _)
    · push Not at hx; exact hnot x₀ hx ((hm ⟨0, hn⟩) ▸ Finset.mem_univ _)

private theorem insertToExtract_exists_edge_pre {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (z : InsertWitness Gs Gbar G) (i : Fin n)
    {e : Fin G.ne} (he : e ∈ inducedEdges G (insertBlock z i)) :
    ∃ eᵢ : Fin (Gs i).ne,
      simGraft_edgeEquiv Gs Gbar z.emb z.attach ((DiagramIso.eEquiv z.χ).symm e) =
        Sum.inl ⟨i, eᵢ⟩ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_inducedEdges.mp he
  obtain ⟨u, hu⟩ := (mem_insertBlock z i x).mp hx; obtain ⟨v, hv⟩ := (mem_insertBlock z i y).mp hy
  have hsim : (simGraft Gs Gbar z.emb z.attach).graph.IsLink ((DiagramIso.eEquiv z.χ).symm e)
      ((simGraft_vertexEquiv Gs Gbar z.emb z.attach).symm (Sum.inl ⟨i, u⟩))
      ((simGraft_vertexEquiv Gs Gbar z.emb z.attach).symm (Sum.inl ⟨i, v⟩)) := by
    rw [← DiagramIso.map_isLink_fin_iff z.χ, Equiv.apply_symm_apply]
    change G.graph.IsLink e (zV z (Sum.inl ⟨i, u⟩)) (zV z (Sum.inl ⟨i, v⟩))
    rw [hu, hv]; exact hxy
  rw [simGraft_isLink_iff] at hsim
  cases hm : simGraft_edgeEquiv Gs Gbar z.emb z.attach ((DiagramIso.eEquiv z.χ).symm e) with
  | inl je =>
    rcases je with ⟨j, eⱼ⟩; rw [hm] at hsim; obtain ⟨_, _, _, ha, _⟩ := hsim
    rw [Equiv.apply_symm_apply] at ha
    have hij : j = i := (congrArg Sigma.fst (Sum.inl.inj ha)).symm; subst hij; exact ⟨eⱼ, rfl⟩
  | inr e₀ =>
    exfalso; rw [hm] at hsim; obtain ⟨x₀, y₀, hxy₀, ha, hb⟩ := hsim
    rw [Equiv.apply_symm_apply] at ha hb
    by_cases hxc : ∃ j : Fin n, x₀ = z.emb j <;> by_cases hyc : ∃ k : Fin n, y₀ = z.emb k
    · obtain ⟨j, rfl⟩ := hxc; obtain ⟨k, rfl⟩ := hyc
      rw [simGraftEndpoint_of_eq hxy₀.inc_left] at ha
      rw [simGraftEndpoint_of_eq hxy₀.inc_right] at hb
      exact Gbar.ne_of_isLink hxy₀ (congrArg z.emb
        ((congrArg Sigma.fst (Sum.inl.inj ha)).symm.trans (congrArg Sigma.fst (Sum.inl.inj hb))))
    · push Not at hyc; rw [simGraftEndpoint_of_ne hxy₀.inc_right hyc] at hb; exact Sum.inl_ne_inr hb
    · push Not at hxc; rw [simGraftEndpoint_of_ne hxy₀.inc_left hxc] at ha; exact Sum.inl_ne_inr ha
    · push Not at hxc; rw [simGraftEndpoint_of_ne hxy₀.inc_left hxc] at ha; exact Sum.inl_ne_inr ha

private theorem insertToExtract_inr_mem_contractEdges {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) (e₀ : Fin Gbar.ne) :
    zE z (Sum.inr e₀) ∈ contractEdges G (insertToExtract_S hn z) := by
  rw [mem_contractEdges]; intro V hV heV
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
  obtain ⟨_, heᵢ⟩ := insertToExtract_exists_edge_pre z i heV
  simp only [zE, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at heᵢ
  exact Sum.inr_ne_inl heᵢ

private theorem insertToExtract_exists_contractEdge_pre {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) {e : Fin G.ne}
    (he : e ∈ contractEdges G (insertToExtract_S hn z)) : ∃ e₀ : Fin Gbar.ne,
      simGraft_edgeEquiv Gs Gbar z.emb z.attach ((DiagramIso.eEquiv z.χ).symm e) =
        Sum.inr e₀ := by
  cases hm : simGraft_edgeEquiv Gs Gbar z.emb z.attach ((DiagramIso.eEquiv z.χ).symm e) with
  | inr e₀ => exact ⟨e₀, rfl⟩
  | inl ie =>
    exfalso; rcases ie with ⟨i, eᵢ⟩; obtain ⟨u, v, _, huv⟩ := (Gs i).exists_isLink eᵢ
    have hsim : (simGraft Gs Gbar z.emb z.attach).graph.IsLink ((DiagramIso.eEquiv z.χ).symm e)
        ((simGraft_vertexEquiv Gs Gbar z.emb z.attach).symm (Sum.inl ⟨i, u⟩))
        ((simGraft_vertexEquiv Gs Gbar z.emb z.attach).symm (Sum.inl ⟨i, v⟩)) := by
      rw [simGraft_isLink_iff, hm]
      exact ⟨u, v, huv, Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _⟩
    have hG : G.graph.IsLink e (zV z (Sum.inl ⟨i, u⟩)) (zV z (Sum.inl ⟨i, v⟩)) := by
      change G.graph.IsLink e (DiagramIso.vEquiv z.χ _) (DiagramIso.vEquiv z.χ _)
      rw [← DiagramIso.map_isLink_fin_iff z.χ] at hsim; rwa [Equiv.apply_symm_apply] at hsim
    exact mem_contractEdges.mp he (insertBlock z i)
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) ((mem_inducedEdges_of_isLink hG).mpr
        ⟨(mem_insertBlock z i _).mpr ⟨u, rfl⟩, (mem_insertBlock z i _).mpr ⟨v, rfl⟩⟩)

private noncomputable def insertToExtract_b {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) :
    Fin n ≃ (insertToExtract_S hn z).blocks where
  toFun i := ⟨insertBlock z i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  invFun V := (Finset.mem_image.mp V.2).choose
  left_inv i := insertBlock_inj z (Finset.mem_image.mp
    (Finset.mem_image_of_mem (insertBlock z) (Finset.mem_univ i))).choose_spec.2
  right_inv V := Subtype.ext (Finset.mem_image.mp V.2).choose_spec.2

private noncomputable def insertToExtract_vContractFun {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) (v₀ : Fin Gbar.nv) :
    ContractVertex G (insertToExtract_S hn z) := by
  classical
  exact if h : ∃ i : Fin n, v₀ = z.emb i then Sum.inl (insertToExtract_b hn z h.choose)
  else Sum.inr ⟨zV z (Sum.inr ⟨v₀, fun i hi ↦ h ⟨i, hi⟩⟩), fun V hV hxV ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨_, hu⟩ := (mem_insertBlock z i _).mp hxV
    exact Sum.inl_ne_inr (zV_inj z hu)⟩

private noncomputable def insertToExtract_vContract {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) :
    Fin Gbar.nv ≃ ContractVertex G (insertToExtract_S hn z) := by
  classical
  let S := insertToExtract_S hn z; let b := insertToExtract_b hn z
  have hvCInv_ex : ∀ x : { x : Fin G.nv // ∀ V ∈ S.blocks, x ∉ V },
      ∃ v₀ : Fin Gbar.nv, ∃ hv₀ : (∀ i : Fin n, v₀ ≠ z.emb i),
        zV z (Sum.inr ⟨v₀, hv₀⟩) = x.1 := fun x ↦ by
    cases ha : simGraft_vertexEquiv Gs Gbar z.emb z.attach ((DiagramIso.vEquiv z.χ).symm x.1) with
    | inl iu =>
      exfalso; rcases iu with ⟨i, u⟩
      apply x.2 (b i).1 (b i).2
      have hval : zV z (Sum.inl ⟨i, u⟩) = x.1 := (DiagramIso.vEquiv z.χ).symm.injective
        ((simGraft_vertexEquiv Gs Gbar z.emb z.attach).injective (by simp [zV, ha]))
      exact hval ▸ (mem_insertBlock z i _).mpr ⟨u, rfl⟩
    | inr w =>
      exact ⟨w.1, w.2, (DiagramIso.vEquiv z.χ).symm.injective
        ((simGraft_vertexEquiv Gs Gbar z.emb z.attach).injective (by simp [zV, ha]))⟩
  let vCInv : ContractVertex G S → Fin Gbar.nv
    | Sum.inl V => z.emb (b.symm V)
    | Sum.inr x => (hvCInv_ex x).choose
  refine ⟨insertToExtract_vContractFun hn z, vCInv, fun v₀ ↦ ?_, fun s ↦ ?_⟩
  · dsimp only [insertToExtract_vContractFun]; split_ifs with h
    · dsimp only [vCInv]; rw [Equiv.symm_apply_apply]; exact h.choose_spec.symm
    · dsimp only [vCInv]
      set x : { x : Fin G.nv // ∀ V ∈ S.blocks, x ∉ V } :=
        ⟨zV z (Sum.inr ⟨v₀, fun i hi ↦ h ⟨i, hi⟩⟩), fun V hV hxV ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
          obtain ⟨_, hu⟩ := (mem_insertBlock z i _).mp hxV; exact Sum.inl_ne_inr (zV_inj z hu)⟩
      exact congrArg Subtype.val (Sum.inr.inj (zV_inj z (hvCInv_ex x).choose_spec.2))
  · cases s with
    | inl V =>
      dsimp only [insertToExtract_vContractFun, vCInv]
      have h : ∃ i : Fin n, z.emb (b.symm V) = z.emb i := ⟨b.symm V, rfl⟩
      rw [dite_eq_left h, z.emb.injective h.choose_spec.symm, b.apply_symm_apply]
    | inr x =>
      dsimp only [insertToExtract_vContractFun, vCInv]
      have hspec := (hvCInv_ex x).choose_spec
      rw [dite_eq_right (fun ⟨i, hi⟩ ↦ hspec.1 i hi)]; exact congrArg Sum.inr (Subtype.ext hspec.2)

private noncomputable def insertToExtract_eInd {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) (i : Fin n) :
    Fin (Gs i).ne ≃ inducedEdges G (insertToExtract_b hn z i).1 where
  toFun eᵢ := ⟨zE z (Sum.inl ⟨i, eᵢ⟩), zE_inl_mem_induced z i eᵢ⟩
  invFun e := (insertToExtract_exists_edge_pre z i e.2).choose
  left_inv eᵢ := by
    have hspec := (insertToExtract_exists_edge_pre z i (zE_inl_mem_induced z i eᵢ)).choose_spec
    have hsimp : simGraft_edgeEquiv Gs Gbar z.emb z.attach
        ((DiagramIso.eEquiv z.χ).symm (zE z (Sum.inl ⟨i, eᵢ⟩))) = Sum.inl ⟨i, eᵢ⟩ := by
      dsimp only [zE]; rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hspec.symm.trans hsimp))).2
  right_inv e := Subtype.ext <| by
    have hspec := (insertToExtract_exists_edge_pre z i e.2).choose_spec
    apply (DiagramIso.eEquiv z.χ).symm.injective
    apply (simGraft_edgeEquiv Gs Gbar z.emb z.attach).injective
    have hsimp : simGraft_edgeEquiv Gs Gbar z.emb z.attach ((DiagramIso.eEquiv z.χ).symm
        (zE z (Sum.inl ⟨i, (insertToExtract_exists_edge_pre z i e.2).choose⟩))) =
        Sum.inl ⟨i, (insertToExtract_exists_edge_pre z i e.2).choose⟩ := by
      dsimp only [zE]; rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact hsimp.trans hspec.symm

private noncomputable def insertToExtract_vE {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) (i : Fin n) :
    Fin (Gs i).nv ≃ (insertToExtract_b hn z i).1 where
  toFun u := ⟨zV z (Sum.inl ⟨i, u⟩), (mem_insertBlock z i _).mpr ⟨u, rfl⟩⟩
  invFun x := ((mem_insertBlock z i x.1).mp x.2).choose
  left_inv u := eq_of_heq (Sigma.mk.inj (Sum.inl.inj (zV_inj z
    ((mem_insertBlock z i _).mp ((mem_insertBlock z i _).mpr ⟨u, rfl⟩)).choose_spec))).2
  right_inv x := Subtype.ext ((mem_insertBlock z i x.1).mp x.2).choose_spec

private noncomputable def insertToExtract_φ {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) (i : Fin n) :
    DiagramIso (Gs i) (inducedSubdiagram G (insertToExtract_b hn z i).1
      ((insertToExtract_S hn z).blocks_valid _ (insertToExtract_b hn z i).2)) :=
  DiagramIso.mkFin ((insertToExtract_vE hn z i).trans
      (inducedSubdiagram_vertexEquiv G (insertToExtract_b hn z i).1
        ((insertToExtract_S hn z).blocks_valid _ (insertToExtract_b hn z i).2)).symm)
    ((insertToExtract_eInd hn z i).trans
      (inducedSubdiagram_edgeEquiv G (insertToExtract_b hn z i).1
        ((insertToExtract_S hn z).blocks_valid _ (insertToExtract_b hn z i).2)).symm)
    fun eᵢ u v ↦ by
      rw [inducedSubdiagram_isLink_iff]; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      change (Gs i).graph.IsLink eᵢ u v ↔ G.graph.IsLink (zE z (Sum.inl ⟨i, eᵢ⟩))
        (zV z (Sum.inl ⟨i, u⟩)) (zV z (Sum.inl ⟨i, v⟩))
      simp only [zE, zV]; rw [DiagramIso.map_isLink_fin_iff, simGraft_isLink_iff,
        Equiv.apply_symm_apply]
      exact ⟨fun h ↦ ⟨u, v, h, Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _⟩,
        fun ⟨u', v', h', ha, hb⟩ ↦ by
          rw [Equiv.apply_symm_apply] at ha hb
          exact (eq_of_heq (Sigma.mk.inj (Sum.inl.inj ha)).2).symm ▸
            (eq_of_heq (Sigma.mk.inj (Sum.inl.inj hb)).2).symm ▸ h'⟩

private noncomputable def insertToExtract_eC {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) :
    Fin Gbar.ne ≃ contractEdges G (insertToExtract_S hn z) where
  toFun e₀ := ⟨zE z (Sum.inr e₀), insertToExtract_inr_mem_contractEdges hn z e₀⟩
  invFun e := (insertToExtract_exists_contractEdge_pre hn z e.2).choose
  left_inv e₀ := by
    have hspec := (insertToExtract_exists_contractEdge_pre hn z
      (insertToExtract_inr_mem_contractEdges hn z e₀)).choose_spec
    have hsimp : simGraft_edgeEquiv Gs Gbar z.emb z.attach
        ((DiagramIso.eEquiv z.χ).symm (zE z (Sum.inr e₀))) = Sum.inr e₀ := by
      dsimp only [zE]; rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact Sum.inr.inj (hspec.symm.trans hsimp)
  right_inv e := Subtype.ext <| by
    have hspec := (insertToExtract_exists_contractEdge_pre hn z e.2).choose_spec
    apply (DiagramIso.eEquiv z.χ).symm.injective
    apply (simGraft_edgeEquiv Gs Gbar z.emb z.attach).injective
    have hsimp : simGraft_edgeEquiv Gs Gbar z.emb z.attach ((DiagramIso.eEquiv z.χ).symm
        (zE z (Sum.inr (insertToExtract_exists_contractEdge_pre hn z e.2).choose))) =
        Sum.inr (insertToExtract_exists_contractEdge_pre hn z e.2).choose := by
      dsimp only [zE]; rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact hsimp.trans hspec.symm

private noncomputable def insertToExtract_ψ {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) :
    DiagramIso Gbar (contract G (insertToExtract_S hn z)) := by
  let S := insertToExtract_S hn z; let b := insertToExtract_b hn z
  let vContract := insertToExtract_vContract hn z; let eC := insertToExtract_eC hn z
  have hvContract_end : ∀ (e₀ : Fin Gbar.ne) (x₀ : Fin Gbar.nv) (hx₀ : Gbar.graph.Inc e₀ x₀),
      contractProj G S (zV z (simGraftEndpoint Gs Gbar z.emb z.attach e₀ x₀ hx₀)) =
        (contract_vertexEquiv G S).symm (vContract x₀) := fun e₀ x₀ hx₀ ↦ by
    classical
    by_cases hcut : ∃ i : Fin n, x₀ = z.emb i
    · obtain ⟨i, rfl⟩ := hcut; rw [simGraftEndpoint_of_eq hx₀]
      have h : ∃ j : Fin n, z.emb i = z.emb j := ⟨i, rfl⟩
      have hv : vContract (z.emb i) = Sum.inl (b i) := by
        change insertToExtract_vContractFun hn z (z.emb i) = _
        dsimp only [insertToExtract_vContractFun]
        rw [dite_eq_left h, z.emb.injective h.choose_spec.symm]
      rw [hv, contractProj_of_mem G S (b i).2 ((mem_insertBlock z i _).mpr ⟨_, rfl⟩)]
    · push Not at hcut; rw [simGraftEndpoint_of_ne hx₀ hcut]
      have hv : vContract x₀ = Sum.inr ⟨zV z (Sum.inr ⟨x₀, hcut⟩), fun V hV hxV ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
          obtain ⟨_, hu⟩ := (mem_insertBlock z i _).mp hxV
          exact Sum.inl_ne_inr (zV_inj z hu)⟩ := by
        change insertToExtract_vContractFun hn z x₀ = _
        dsimp only [insertToExtract_vContractFun]; rw [dite_eq_right (fun ⟨i, hi⟩ ↦ hcut i hi)]
      rw [hv, contractProj_of_notMem G S]
  refine DiagramIso.mkFin (vContract.trans (contract_vertexEquiv G S).symm)
    (eC.trans (contract_edgeEquiv G S).symm) fun e₀ x₀ y₀ ↦ ?_
  rw [contract_isLink_iff]; simp only [Equiv.trans_apply]
  have he_eq : (contract_edgeEquiv G S ((contract_edgeEquiv G S).symm (eC e₀))).1 =
      zE z (Sum.inr e₀) := by rw [Equiv.apply_symm_apply]; rfl
  rw [he_eq]; constructor
  · intro hxy₀
    refine ⟨zV z (simGraftEndpoint Gs Gbar z.emb z.attach e₀ x₀ hxy₀.inc_left),
      zV z (simGraftEndpoint Gs Gbar z.emb z.attach e₀ y₀ hxy₀.inc_right), ?_,
      hvContract_end e₀ x₀ hxy₀.inc_left, hvContract_end e₀ y₀ hxy₀.inc_right⟩
    change G.graph.IsLink (DiagramIso.eEquiv z.χ _) (DiagramIso.vEquiv z.χ _)
      (DiagramIso.vEquiv z.χ _)
    rw [DiagramIso.map_isLink_fin_iff, simGraft_isLink_iff, Equiv.apply_symm_apply]
    exact ⟨x₀, y₀, hxy₀, Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    have hsim : (simGraft Gs Gbar z.emb z.attach).graph.IsLink
        ((simGraft_edgeEquiv Gs Gbar z.emb z.attach).symm (Sum.inr e₀))
        ((DiagramIso.vEquiv z.χ).symm a) ((DiagramIso.vEquiv z.χ).symm b) := by
      rw [← DiagramIso.map_isLink_fin_iff z.χ]; simpa [zE] using hab
    rw [simGraft_isLink_iff, Equiv.apply_symm_apply] at hsim
    obtain ⟨x', y', hxy', hxa, hyb⟩ := hsim
    have hx' : (contract_vertexEquiv G S).symm (vContract x') =
        (contract_vertexEquiv G S).symm (vContract x₀) := by
      rw [← hvContract_end e₀ x' hxy'.inc_left]
      have ha_eq : a = zV z (simGraftEndpoint Gs Gbar z.emb z.attach e₀ x' hxy'.inc_left) :=
        (DiagramIso.vEquiv z.χ).symm.injective (by
          simpa [zV] using (simGraft_vertexEquiv Gs Gbar z.emb z.attach).injective
            (by rw [Equiv.apply_symm_apply, hxa]))
      exact ha_eq ▸ ha
    have hy' : (contract_vertexEquiv G S).symm (vContract y') =
        (contract_vertexEquiv G S).symm (vContract y₀) := by
      rw [← hvContract_end e₀ y' hxy'.inc_right]
      have hb_eq : b = zV z (simGraftEndpoint Gs Gbar z.emb z.attach e₀ y' hxy'.inc_right) :=
        (DiagramIso.vEquiv z.χ).symm.injective (by
          simpa [zV] using (simGraft_vertexEquiv Gs Gbar z.emb z.attach).injective
            (by rw [Equiv.apply_symm_apply, hyb]))
      exact hb_eq ▸ hb
    exact vContract.injective ((contract_vertexEquiv G S).symm.injective hx') ▸
      vContract.injective ((contract_vertexEquiv G S).symm.injective hy') ▸ hxy'

private noncomputable def insertToExtract {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) :
    ExtractWitness Gs Gbar G :=
  ⟨insertToExtract_S hn z, insertToExtract_b hn z, insertToExtract_φ hn z, insertToExtract_ψ hn z⟩

private theorem insertToExtract_φ_v {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) (i : Fin n)
    (u : Fin (Gs i).nv) :
    (inducedSubdiagram_vertexEquiv G ((insertToExtract hn z).b i).1
      ((insertToExtract hn z).S.blocks_valid _ ((insertToExtract hn z).b i).2)
      (DiagramIso.vEquiv ((insertToExtract hn z).φ i) u)).1 = zV z (Sum.inl ⟨i, u⟩) := by
  change (inducedSubdiagram_vertexEquiv G (insertToExtract_b hn z i).1
    ((insertToExtract_S hn z).blocks_valid _ (insertToExtract_b hn z i).2)
    (DiagramIso.vEquiv (insertToExtract_φ hn z i) u)).1 = _
  rw [insertToExtract_φ, DiagramIso.vEquiv_mkFin, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

private theorem insertToExtract_φ_e {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) (i : Fin n)
    (eᵢ : Fin (Gs i).ne) :
    (inducedSubdiagram_edgeEquiv G ((insertToExtract hn z).b i).1
      ((insertToExtract hn z).S.blocks_valid _ ((insertToExtract hn z).b i).2)
      (DiagramIso.eEquiv ((insertToExtract hn z).φ i) eᵢ)).1 = zE z (Sum.inl ⟨i, eᵢ⟩) := by
  change (inducedSubdiagram_edgeEquiv G (insertToExtract_b hn z i).1
    ((insertToExtract_S hn z).blocks_valid _ (insertToExtract_b hn z i).2)
    (DiagramIso.eEquiv (insertToExtract_φ hn z i) eᵢ)).1 = _
  rw [insertToExtract_φ, DiagramIso.eEquiv_mkFin, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

private theorem insertToExtract_ψ_v {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) (x₀ : Fin Gbar.nv) :
    contract_vertexEquiv G (insertToExtract hn z).S
        (DiagramIso.vEquiv (insertToExtract hn z).ψ x₀) =
      insertToExtract_vContractFun hn z x₀ := by
  change contract_vertexEquiv G (insertToExtract_S hn z)
    (DiagramIso.vEquiv (insertToExtract_ψ hn z) x₀) = _
  rw [insertToExtract_ψ, DiagramIso.vEquiv_mkFin, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

private theorem insertToExtract_ψ_e {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (hn : 0 < n) (z : InsertWitness Gs Gbar G) (e₀ : Fin Gbar.ne) :
    (contract_edgeEquiv G (insertToExtract hn z).S
      (DiagramIso.eEquiv (insertToExtract hn z).ψ e₀)).1 = zE z (Sum.inr e₀) := by
  change (contract_edgeEquiv G (insertToExtract_S hn z)
    (DiagramIso.eEquiv (insertToExtract_ψ hn z) e₀)).1 = _
  rw [insertToExtract_ψ, DiagramIso.eEquiv_mkFin, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

private theorem insertToExtract_blocks_eq {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {Gbar G : ConcreteDiagram} (w : ExtractWitness Gs Gbar G) (i : Fin n) :
    insertBlock (extractToInsert w) i = (w.b i).1 := by
  ext x; rw [mem_insertBlock]; constructor
  · rintro ⟨u, rfl⟩; change DiagramIso.vEquiv (extractToInsert w).χ _ ∈ _
    rw [extractToInsert_χ_inl_v]
    exact (inducedSubdiagram_vertexEquiv G (w.b i).1 (w.S.blocks_valid _ (w.b i).2)
      (DiagramIso.vEquiv (w.φ i) u)).2
  · intro hx
    refine ⟨(DiagramIso.vEquiv (w.φ i)).symm ((inducedSubdiagram_vertexEquiv G (w.b i).1
      (w.S.blocks_valid _ (w.b i).2)).symm ⟨x, hx⟩), ?_⟩
    change DiagramIso.vEquiv (extractToInsert w).χ _ = x
    rw [extractToInsert_χ_inl_v, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private noncomputable def extractWitnessEquivInsertWitness {n : ℕ} (hn : 0 < n)
    (Gs : Fin n → ConcreteDiagram) (Gbar G : ConcreteDiagram) :
    ExtractWitness Gs Gbar G ≃ InsertWitness Gs Gbar G where
  toFun := extractToInsert
  invFun := insertToExtract hn
  left_inv w := by
    classical
    let w' := insertToExtract hn (extractToInsert w)
    have hS : w'.S = w.S := by
      ext V; change V ∈ Finset.univ.image (insertBlock (extractToInsert w)) ↔ V ∈ w.S.blocks
      simp only [Finset.mem_image, Finset.mem_univ, true_and, insertToExtract_blocks_eq w]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (w.b i).2, fun hV ↦ ⟨w.b.symm ⟨V, hV⟩, by simp⟩⟩
    have hb : ∀ i : Fin n, (w'.b i).1 = (w.b i).1 := fun i ↦ insertToExtract_blocks_eq w i
    refine extractWitness_ext hS hb (fun i u ↦ ?_) (fun i eᵢ ↦ ?_) (fun x₀ ↦ ?_) (fun e₀ ↦ ?_)
    · rw [insertToExtract_φ_v hn (extractToInsert w) i u]; exact extractToInsert_χ_inl_v w i u
    · rw [insertToExtract_φ_e hn (extractToInsert w) i eᵢ]; exact extractToInsert_χ_inl_e w i eᵢ
    · rw [insertToExtract_ψ_v hn (extractToInsert w) x₀]
      dsimp only [insertToExtract_vContractFun]
      by_cases hcut : ∃ i : Fin n, x₀ = (extractToInsert w).emb i
      · rw [dite_eq_left hcut]
        have hc₂ : contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ x₀) =
            Sum.inl (w.b hcut.choose) := by
          conv_lhs => rw [hcut.choose_spec]
          change contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ ((DiagramIso.vEquiv w.ψ).symm
            ((contract_vertexEquiv G w.S).symm (Sum.inl (w.b hcut.choose))))) = _
          simp
        rw [hc₂]; exact hb hcut.choose
      · rw [dite_eq_right hcut]
        have hspec := extractToInsert_χ_inr_v w ⟨x₀, fun i hi ↦ hcut ⟨i, hi⟩⟩
        rw [hspec.2]; exact hspec.1
    · rw [insertToExtract_ψ_e hn (extractToInsert w) e₀]; exact extractToInsert_χ_inr_e w e₀
  right_inv z := by
    classical
    let w := insertToExtract hn z; let z' := extractToInsert w
    have hemb : z'.emb = z.emb := by
      refine Function.Embedding.ext fun i ↦ ?_
      change (DiagramIso.vEquiv w.ψ).symm ((contract_vertexEquiv G w.S).symm (Sum.inl (w.b i))) =
        z.emb i
      apply (DiagramIso.vEquiv w.ψ).injective; rw [Equiv.apply_symm_apply]
      have hcut : ∃ j : Fin n, z.emb i = z.emb j := ⟨i, rfl⟩
      apply (contract_vertexEquiv G w.S).injective; rw [Equiv.apply_symm_apply]
      rw [insertToExtract_ψ_v]; dsimp only [insertToExtract_vContractFun]
      rw [dite_eq_left hcut, z.emb.injective hcut.choose_spec.symm]; rfl
    refine insertWitness_ext hemb (fun i e₀ he₁ he₂ ↦ ?_) (fun s₁ s₂ hs ↦ ?_) (fun s ↦ ?_)
    · dsimp only [z', extractToInsert, extractToInsert_attach]
      have huniq := extractToInsert_unique_endpoint w (Gbar.mem_incEdges.mp he₁)
      have hspec := Classical.choose_spec huniq.exists
      have he_G : (contract_edgeEquiv G w.S (DiagramIso.eEquiv w.ψ e₀)).1 = zE z (Sum.inr e₀) :=
        insertToExtract_ψ_e hn z e₀
      let y₀ := zV z (Sum.inl ⟨i, z.attach i ⟨e₀, he₂⟩⟩)
      have hy₀_mem : y₀ ∈ (w.b i).1 := (mem_insertBlock z i _).mpr ⟨z.attach i ⟨e₀, he₂⟩, rfl⟩
      have hy₀_inc : G.graph.Inc (contract_edgeEquiv G w.S (DiagramIso.eEquiv w.ψ e₀)).1 y₀ := by
        rw [he_G]; change G.graph.Inc (DiagramIso.eEquiv z.χ _) (DiagramIso.vEquiv z.χ _)
        rw [DiagramIso.map_inc_fin_iff, simGraft_inc_inl_iff, Equiv.apply_symm_apply]
        exact ⟨he₂, rfl⟩
      have hφ_eq : (⟨Classical.choose huniq.exists, hspec.1⟩ : (w.b i).1) = ⟨y₀, hy₀_mem⟩ :=
        Subtype.ext (huniq.unique hspec ⟨hy₀_mem, hy₀_inc⟩)
      rw [hφ_eq]
      apply (DiagramIso.vEquiv (w.φ i)).injective; rw [Equiv.apply_symm_apply]
      apply (inducedSubdiagram_vertexEquiv G (w.b i).1 (w.S.blocks_valid _ (w.b i).2)).injective
      rw [Equiv.apply_symm_apply]; apply Subtype.ext
      exact (insertToExtract_φ_v hn z i (z.attach i ⟨e₀, he₂⟩)).symm
    · cases s₁ with
      | inl p₁ =>
        cases s₂ with
        | inl p₂ =>
          dsimp only at hs; subst hs
          rw [extractToInsert_χ_inl_v, insertToExtract_φ_v hn z p₁.1 p₁.2]; rfl
        | inr _ => exact False.elim hs
      | inr w₁ =>
        cases s₂ with
        | inl _ => exact False.elim hs
        | inr w₂ =>
          dsimp only at hs
          have hspec := extractToInsert_χ_inr_v w w₁; rw [hspec.1]
          have hnot : ¬ ∃ i : Fin n, w₁.1 = z.emb i := fun ⟨i, hi⟩ ↦
            w₁.2 i (hi.trans (congrArg (fun emb : Fin n ↪ Fin Gbar.nv ↦ emb i) hemb.symm))
          have hwψ : contract_vertexEquiv G w.S (DiagramIso.vEquiv w.ψ w₁.1) =
              Sum.inr ⟨zV z (Sum.inr ⟨w₁.1, fun i hi ↦ hnot ⟨i, hi⟩⟩), fun V hV hxV ↦ by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
                obtain ⟨_, hu⟩ := (mem_insertBlock z i _).mp hxV
                exact Sum.inl_ne_inr (zV_inj z hu)⟩ := by
            rw [insertToExtract_ψ_v]; dsimp only [insertToExtract_vContractFun]
            rw [dite_eq_right hnot]; exact congrArg Sum.inr (Subtype.ext rfl)
          exact (congrArg Subtype.val (Sum.inr.inj (hspec.2.symm.trans hwψ))).trans
            (congrArg (fun x ↦ zV z (Sum.inr x)) (Subtype.ext hs :
              (⟨w₁.1, fun i hi ↦ hnot ⟨i, hi⟩⟩ :
                { v : Fin Gbar.nv // ∀ i : Fin n, v ≠ z.emb i }) = w₂))
    · cases s with
      | inl ie => rw [extractToInsert_χ_inl_e, insertToExtract_φ_e hn z ie.1 ie.2]; rfl
      | inr e₀ => rw [extractToInsert_χ_inr_e, insertToExtract_ψ_e hn z e₀]; rfl

public section

/-- Combinatorial extraction–insertion counting symmetry (`eq:mn` and n-ary generalization):
for any nonempty diagram forest `F` and diagrams `Γbar, Γ`,
`extractCountFull F Γbar Γ * forestSymmFactorF F * symmFactorF Γbar =
insertCountFull F Γbar Γ * symmFactorF Γ`. -/
theorem extractCountFull_mul_symmFactorF {F : DiagramForest} (hFne : F ≠ 0)
    (Γbar Γ : FeynmanDiagram) :
    extractCountFull F Γbar Γ * forestSymmFactorF F * symmFactorF Γbar =
      insertCountFull F Γbar Γ * symmFactorF Γ := by
  classical
  obtain ⟨L, hL⟩ := Quot.exists_rep (forestToMultisetF F)
  have hL_pos : 0 < L.length := by
    by_contra h0
    have hLnil : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    rw [hLnil] at hL; apply hFne; ext Δ
    have hcount : Multiset.count Δ (forestToMultisetF F) = F Δ := by
      rw [forestToMultisetF_def, Finsupp.sum, Multiset.count_sum']
      trans ∑ x ∈ F.support, if x = Δ then F x else 0
      · exact Finset.sum_congr rfl fun x _ ↦ Multiset.count_replicate _ _ _
      · rw [Finset.sum_ite_eq']
        split_ifs with hm
        · rfl
        · exact (Finsupp.notMem_support_iff.mp hm).symm
    rw [← hL] at hcount; simpa using hcount.symm
  induction Γbar using FeynmanDiagram.ind with
  | _ Gbar =>
    induction Γ using FeynmanDiagram.ind with
    | _ G =>
      let Gs : Fin L.length → ConcreteDiagram := fun i ↦ (L.get i).out
      have hF : (List.ofFn (fun i ↦ (Gs i).toFeynmanDiagram) : Multiset FeynmanDiagram) =
          forestToMultisetF F := by
        simp only [Gs, FeynmanDiagram.out_eq, List.ofFn_get]; exact hL
      rw [← card_extractWitness Gs Gbar G hF, ← card_insertWitness Gs Gbar G hF]
      exact Fintype.card_congr (extractWitnessEquivInsertWitness hL_pos Gs Gbar G)

end

end Papers.arxiv_2501_08151
