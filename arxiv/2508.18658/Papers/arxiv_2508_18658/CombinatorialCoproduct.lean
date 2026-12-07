module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18658.CocycleBialgebra
public import Papers.arxiv_2508_18658.InducedSubforests

import Mathlib.Tactic.Abel

/-!
# Combinatorial Coproduct Formula for the Deformed Moerdijk Bialgebra

This module formalizes in Lean with standard axioms the combinatorial description of the
deformed Moerdijk coproduct $\Delta_\mu(F)$ (`comul_basisForest_eq_sum`, Theorem 2.14) and its
undeformed specialization $\Delta_0(F)$ (`comul_zero_basisForest_eq_sum`) in terms of induced
subforests $F_I$, together with the complete 16-entry four-vertex induced subforest table and
concrete expansion examples from Section 2.4.

## Main declarations

- `Papers.«arxiv-2508.18658».example_inducedSubforest_four_vertices`: full verification of all 16
  induced subforests $F_I$ of $\bullet_\alpha B_\beta^+(\bullet_x \bullet_y)$.
- `Papers.«arxiv-2508.18658».comul_basisForest_eq_sum`: Theorem 2.14
  expressing $\Delta_\mu(F)$ as $\sum_{I \cup J = V(F),\, I \cap J \subseteq V_X(F)}
  \mu^{|I \cap J|} F_I \otimes F_J$.
- `Papers.«arxiv-2508.18658».comul_zero_basisForest_eq_sum`: specialization at $\mu = 0$,
  $\Delta_0(F) = \sum_{I \subseteq V(F)} F_I \otimes F_{V(F) \setminus I}$.
- `Papers.«arxiv-2508.18658».example_combComul_leafXForest_mul_graftForest_leafXForest`,
  `example_combComul_graftForest_leafXForest_mul_leafΩForest`: consistency of the combinatorial
  formula with Example 2.6 on $\bullet_x B_\alpha^+(\bullet_y)$ and
  $B_\alpha^+(\bullet_x \bullet_\beta)$.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 2.4 (`example_inducedSubforest_four_vertices`, table lines 1070–1088; Theorem 2.14,
    lines 1130–1170; Example 2.15, lines 1173–1186).
-/

public section
open scoped TensorProduct

namespace Papers.arxiv_2508_18658

section CombinatorialCoproduct

variable {X Ω : Type*}

/-- Concrete verification of all 16 induced subforests of
$F = \bullet_\alpha B_\beta^+(\bullet_x \bullet_y)$
(`F` has depth-first vertices `0 : α`, `1 : β`, `2 : x`, `3 : y`). -/
theorem example_inducedSubforest_four_vertices (α β : Ω) (x y : X) :
    let F : DecoratedForest X Ω := leafΩForest α * graftForest β (leafXForest x * leafXForest y)
    have hw : F.weight = 4 := by simp [F]
    let v0 : Fin F.weight := ⟨0, by omega⟩
    let v1 : Fin F.weight := ⟨1, by omega⟩
    let v2 : Fin F.weight := ⟨2, by omega⟩
    let v3 : Fin F.weight := ⟨3, by omega⟩
    inducedSubforest F ∅ = 1 ∧
      inducedSubforest F {v0} = leafΩForest α ∧
      inducedSubforest F {v1} = leafΩForest β ∧
      inducedSubforest F {v2} = leafXForest x ∧
      inducedSubforest F {v3} = leafXForest y ∧
      inducedSubforest F {v0, v1} = leafΩForest α * leafΩForest β ∧
      inducedSubforest F {v0, v2} = leafΩForest α * leafXForest x ∧
      inducedSubforest F {v0, v3} = leafΩForest α * leafXForest y ∧
      inducedSubforest F {v1, v2} = graftForest β (leafXForest x) ∧
      inducedSubforest F {v1, v3} = graftForest β (leafXForest y) ∧
      inducedSubforest F {v2, v3} = leafXForest x * leafXForest y ∧
      inducedSubforest F {v0, v1, v2} = leafΩForest α * graftForest β (leafXForest x) ∧
      inducedSubforest F {v0, v1, v3} = leafΩForest α * graftForest β (leafXForest y) ∧
      inducedSubforest F {v0, v2, v3} = leafΩForest α * (leafXForest x * leafXForest y) ∧
      inducedSubforest F {v1, v2, v3} = graftForest β (leafXForest x * leafXForest y) ∧
      inducedSubforest F {v0, v1, v2, v3} = F := by
  intro F hw v0 v1 v2 v3
  have hcalc (I : Finset (Fin F.weight)) :
      inducedSubforest F I =
        (if v0 ∈ I then leafΩForest α else 1) *
          (if v1 ∈ I then
            graftForest β
              ((if v2 ∈ I then leafXForest x else 1) * (if v3 ∈ I then leafXForest y else 1))
          else
            (if v2 ∈ I then leafXForest x else 1) * (if v3 ∈ I then leafXForest y else 1)) := by
    have hc1 : (⟨0, by simp⟩ : Fin (graftForest β (leafXForest x * leafXForest y)).weight) ∈
        Finset.univ.filter (fun v : Fin (graftForest β (leafXForest x * leafXForest y)).weight ↦
          (⟨(leafΩForest (X := X) α).weight + v.1,
            by have hv := v.2; simp [F] at hv ⊢; omega⟩ : Fin F.weight) ∈ I) ↔
        v1 ∈ I := by
      simp [v1]
    have hc2 : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) x).weight) ∈
        Finset.univ.filter (fun u : Fin (leafXForest (Ω := Ω) x).weight ↦
          (⟨u.1, by have hu := u.2; simp at hu ⊢; omega⟩ :
            Fin (leafXForest (Ω := Ω) x * leafXForest y).weight) ∈
            Finset.univ.filter fun w :
                Fin (leafXForest (Ω := Ω) x * leafXForest y).weight ↦
              (⟨w.1 + 1, by have hw' := w.2; simp at hw' ⊢; omega⟩ :
                Fin (graftForest β (leafXForest x * leafXForest y)).weight) ∈
                Finset.univ.filter fun v :
                    Fin (graftForest β (leafXForest x * leafXForest y)).weight ↦
                  (⟨(leafΩForest (X := X) α).weight + v.1,
                    by have hv := v.2; simp [F] at hv ⊢; omega⟩ : Fin F.weight) ∈ I) ↔
        v2 ∈ I := by
      simp [v2]
    have hc3 : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) y).weight) ∈
        Finset.univ.filter (fun u : Fin (leafXForest (Ω := Ω) y).weight ↦
          (⟨(leafXForest (Ω := Ω) x).weight + u.1,
            by have hu := u.2; simp at hu ⊢; omega⟩ :
            Fin (leafXForest (Ω := Ω) x * leafXForest y).weight) ∈
            Finset.univ.filter fun w :
                Fin (leafXForest (Ω := Ω) x * leafXForest y).weight ↦
              (⟨w.1 + 1, by have hw' := w.2; simp at hw' ⊢; omega⟩ :
                Fin (graftForest β (leafXForest x * leafXForest y)).weight) ∈
                Finset.univ.filter fun v :
                    Fin (graftForest β (leafXForest x * leafXForest y)).weight ↦
                  (⟨(leafΩForest (X := X) α).weight + v.1,
                    by have hv := v.2; simp [F] at hv ⊢; omega⟩ : Fin F.weight) ∈ I) ↔
        v3 ∈ I := by
      simp [v3]
    have hleft : inducedSubforest (leafΩForest (X := X) α)
        (Finset.univ.filter fun v ↦
          (⟨v.1, by have hv := v.2; simp [F] at hv ⊢; omega⟩ : Fin F.weight) ∈ I) =
        if v0 ∈ I then leafΩForest α else 1 := by
      have hstep : ∀ {G : DecoratedForest X Ω} (hG : G = graftForest α 1)
          (I' : Finset (Fin G.weight)) (h0 : 0 < G.weight),
          inducedSubforest G I' = if ⟨0, h0⟩ ∈ I' then graftForest α 1 else 1 := by
        rintro G rfl I' _
        rw [inducedSubforest_graftForest, inducedSubforest_one]
      rw [hstep (graftForest_one α).symm _ (by simp)]
      exact if_congr (by simp [v0]) (graftForest_one α) rfl
    dsimp only [F]
    rw [inducedSubforest_mul, inducedSubforest_graftForest, inducedSubforest_mul,
      inducedSubforest_leafXForest, inducedSubforest_leafXForest, hleft]
    congr 1
    exact if_congr hc1
      (congrArg (graftForest β)
        (congrArg₂ (· * ·) (if_congr hc2 rfl rfl) (if_congr hc3 rfl rfl)))
      (congrArg₂ (· * ·) (if_congr hc2 rfl rfl) (if_congr hc3 rfl rfl))
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hcalc]
    simp [Fin.ext_iff, v0, v1, v2, v3, graftForest_one, F]

private def validPairs (F : DecoratedForest X Ω) :
    Finset (Finset (Fin F.weight) × Finset (Fin F.weight)) :=
  Finset.univ.filter fun IJ ↦ IJ.1 ∪ IJ.2 = Finset.univ ∧ IJ.1 ∩ IJ.2 ⊆ xVertices F

private noncomputable def combComul (R : Type*) (μ : R) [CommSemiring R]
    (F : DecoratedForest X Ω) : MoerdijkBialg R μ X Ω ⊗[R] MoerdijkBialg R μ X Ω :=
  ∑ IJ ∈ validPairs F,
    μ ^ (IJ.1 ∩ IJ.2).card •
      (basisForest R μ (inducedSubforest F IJ.1) ⊗ₜ[R] basisForest R μ (inducedSubforest F IJ.2))

private lemma combComul_one (R : Type*) (μ : R) [CommSemiring R] :
    combComul R μ (1 : DecoratedForest X Ω) = 1 := by
  have hv : validPairs (1 : DecoratedForest X Ω) = {(∅, ∅)} := by
    ext ⟨I, J⟩
    have hI : I = ∅ := by ext v; exact Fin.elim0 v
    have hJ : J = ∅ := by ext v; exact Fin.elim0 v
    subst hI hJ
    simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      iff_true]
    exact ⟨by ext v; exact Fin.elim0 v, Finset.empty_subset _⟩
  rw [combComul, hv, Finset.sum_singleton, Finset.inter_self, Finset.card_empty, pow_zero,
    one_smul, inducedSubforest_empty, basisForest_one, Algebra.TensorProduct.one_def]

private lemma combComul_leafXForest (R : Type*) (μ : R) [CommSemiring R] (x : X) :
    combComul R μ (leafXForest (Ω := Ω) x) =
      jX R μ x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] jX R μ x + μ • (jX R μ x ⊗ₜ[R] jX R μ x) := by
  let v0 : Fin (leafXForest (Ω := Ω) x).weight := ⟨0, by simp⟩
  have huniv_v : (Finset.univ : Finset (Fin (leafXForest (Ω := Ω) x).weight)) = {v0} := by
    ext v; simp [v0, Fin.ext_iff]; have := v.2; simp at this; omega
  have hxV : xVertices (leafXForest (Ω := Ω) x) = {v0} := by
    ext v; simp [v0, Fin.ext_iff]; have := v.2; simp at this; omega
  have hsub (S : Finset (Fin (leafXForest (Ω := Ω) x).weight)) : S = ∅ ∨ S = {v0} := by
    have hs : S ⊆ {v0} := fun w _ ↦ huniv_v ▸ Finset.mem_univ w
    exact Finset.subset_singleton_iff.mp hs
  have hv : validPairs (leafXForest (Ω := Ω) x) = {({v0}, ∅), (∅, {v0}), ({v0}, {v0})} := by
    ext ⟨I, J⟩
    simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and, huniv_v, hxV,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hsub I with rfl | rfl <;> rcases hsub J with rfl | rfl <;> simp
  have hne1 : (({v0}, ∅) : Finset _ × Finset _) ≠ (∅, {v0}) := by simp
  have hne2 : (({v0}, ∅) : Finset _ × Finset _) ≠ ({v0}, {v0}) := by simp
  have hne3 : ((∅, {v0}) : Finset _ × Finset _) ≠ ({v0}, {v0}) := by simp
  rw [combComul, hv, Finset.sum_insert (by simp [hne1, hne2]),
    Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
  have hind_v0 : inducedSubforest (leafXForest (Ω := Ω) x) {v0} = leafXForest x := by
    rw [inducedSubforest_leafXForest]; simp [v0]
  simp only [Finset.inter_empty, Finset.empty_inter, Finset.inter_self, Finset.card_empty,
    Finset.card_singleton, pow_zero, pow_one, one_smul, inducedSubforest_empty, hind_v0,
    basisForest_one, jX_def]
  abel

private lemma combComul_graftForest (R : Type*) (μ : R) [CommSemiring R] (ω : Ω)
    (G : DecoratedForest X Ω) :
    combComul R μ (graftForest ω G) = symmetricTensorOp (graftOp R μ ω) (combComul R μ G) := by
  let r : Fin (graftForest ω G).weight := ⟨0, by simp⟩
  let emb := graftEmb (X := X) ω G
  let liftL (IJ : Finset (Fin G.weight) × Finset (Fin G.weight)) :
      Finset (Fin (graftForest ω G).weight) × Finset (Fin (graftForest ω G).weight) :=
    (insert r (IJ.1.map emb), IJ.2.map emb)
  let liftR (IJ : Finset (Fin G.weight) × Finset (Fin G.weight)) :
      Finset (Fin (graftForest ω G).weight) × Finset (Fin (graftForest ω G).weight) :=
    (IJ.1.map emb, insert r (IJ.2.map emb))
  have hr_not_map (S : Finset (Fin G.weight)) : r ∉ S.map emb := by
    simp only [Finset.mem_map]
    rintro ⟨v, _, hv⟩
    exact Nat.succ_ne_zero v.1 (congrArg Fin.val hv)
  have hfilter_map (S : Finset (Fin G.weight)) :
      (Finset.univ.filter fun v : Fin G.weight ↦ emb v ∈ S.map emb) = S := by
    ext v; simp
  have hfilter_insert (S : Finset (Fin G.weight)) :
      (Finset.univ.filter fun v : Fin G.weight ↦ emb v ∈ insert r (S.map emb)) = S := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      emb.injective.eq_iff, exists_eq_right]
    refine ⟨fun h ↦ h.resolve_left (fun h0 ↦ Nat.succ_ne_zero v.1 (congrArg Fin.val h0)),
      fun h ↦ Or.inr h⟩
  have hliftL_inj : Function.Injective liftL := fun ⟨I₁, J₁⟩ ⟨I₂, J₂⟩ h ↦ by
    injection h with hI hJ
    have hI' : I₁ = I₂ := by
      rw [← hfilter_insert I₁, ← hfilter_insert I₂]
      exact congrArg (fun K ↦ Finset.univ.filter fun v : Fin G.weight ↦ emb v ∈ K) hI
    have hJ' : J₁ = J₂ := Finset.map_injective emb hJ
    exact Prod.ext hI' hJ'
  have hliftR_inj : Function.Injective liftR := fun ⟨I₁, J₁⟩ ⟨I₂, J₂⟩ h ↦ by
    injection h with hI hJ
    have hI' : I₁ = I₂ := Finset.map_injective emb hI
    have hJ' : J₁ = J₂ := by
      rw [← hfilter_insert J₁, ← hfilter_insert J₂]
      exact congrArg (fun K ↦ Finset.univ.filter fun v : Fin G.weight ↦ emb v ∈ K) hJ
    exact Prod.ext hI' hJ'
  let embL : (Finset (Fin G.weight) × Finset (Fin G.weight)) ↪
      (Finset (Fin (graftForest ω G).weight) × Finset (Fin (graftForest ω G).weight)) :=
    ⟨liftL, hliftL_inj⟩
  let embR : (Finset (Fin G.weight) × Finset (Fin G.weight)) ↪
      (Finset (Fin (graftForest ω G).weight) × Finset (Fin (graftForest ω G).weight)) :=
    ⟨liftR, hliftR_inj⟩
  have hdisj : Disjoint ((validPairs G).map embL) ((validPairs G).map embR) := by
    rw [Finset.disjoint_left]
    intro _ hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨⟨I₁, J₁⟩, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨⟨I₂, J₂⟩, _, hEq⟩
    have hrJ : r ∈ J₁.map emb := by
      have h2 : insert r (J₂.map emb) = J₁.map emb := congrArg Prod.snd hEq
      rw [← h2]
      exact Finset.mem_insert_self _ _
    exact hr_not_map J₁ hrJ
  have hunion : validPairs (graftForest ω G) =
      (validPairs G).map embL ∪ (validPairs G).map embR := by
    ext ⟨I, J⟩
    simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_map]
    constructor
    · rintro ⟨hIJ_univ, hIJ_inter⟩
      let I' : Finset (Fin G.weight) := Finset.univ.filter fun v ↦ emb v ∈ I
      let J' : Finset (Fin G.weight) := Finset.univ.filter fun v ↦ emb v ∈ J
      have hIJ'_valid : I' ∪ J' = Finset.univ ∧ I' ∩ J' ⊆ xVertices G := by
        refine ⟨?_, ?_⟩
        · ext v
          simp only [I', J', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact Finset.mem_union.mp (hIJ_univ ▸ Finset.mem_univ _)
        · intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hvI, hvJ⟩
          have hm : emb v ∈ xVertices (graftForest ω G) :=
            hIJ_inter (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hvI).2,
              (Finset.mem_filter.mp hvJ).2⟩)
          rw [mem_xVertices_iff] at hm ⊢
          simpa [emb] using hm
      have hmem_ins (S : Finset (Fin (graftForest ω G).weight)) (hrS : r ∈ S) :
          insert r ((Finset.univ.filter fun v : Fin G.weight ↦ emb v ∈ S).map emb) = S := by
        ext ⟨k, hk⟩
        cases k with
        | zero =>
          have h0 : (⟨0, hk⟩ : Fin (graftForest ω G).weight) = r := rfl
          rw [h0]
          exact ⟨fun _ ↦ hrS, fun _ ↦ Finset.mem_insert_self _ _⟩
        | succ k =>
          have hkG : k < G.weight := by rw [DecoratedForest.weight_graftForest] at hk; omega
          rw [Finset.mem_insert, Finset.mem_map]
          refine ⟨?_, fun h ↦ Or.inr ⟨⟨k, hkG⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩⟩
          rintro (h0 | ⟨v, hv, hvk⟩)
          · exact False.elim (Nat.succ_ne_zero k (congrArg Fin.val h0))
          · exact hvk ▸ (Finset.mem_filter.mp hv).2
      have hmem_map (S : Finset (Fin (graftForest ω G).weight)) (hrS : r ∉ S) :
          (Finset.univ.filter fun v : Fin G.weight ↦ emb v ∈ S).map emb = S := by
        ext ⟨k, hk⟩
        cases k with
        | zero =>
          have h0 : (⟨0, hk⟩ : Fin (graftForest ω G).weight) = r := rfl
          rw [h0, Finset.mem_map]
          refine ⟨?_, fun h ↦ absurd h hrS⟩
          rintro ⟨v, _, hv⟩
          exact False.elim (Nat.succ_ne_zero v.1 (congrArg Fin.val hv))
        | succ k =>
          have hkG : k < G.weight := by rw [DecoratedForest.weight_graftForest] at hk; omega
          rw [Finset.mem_map]
          refine ⟨?_, fun h ↦ ⟨⟨k, hkG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩⟩
          rintro ⟨v, hv, hvk⟩
          exact hvk ▸ (Finset.mem_filter.mp hv).2
      have hr_union : r ∈ I ∪ J := hIJ_univ ▸ Finset.mem_univ r
      have hr_not_both : ¬ (r ∈ I ∧ r ∈ J) := fun ⟨hrI, hrJ⟩ ↦
        zero_notMem_xVertices_graftForest ω G (hIJ_inter (Finset.mem_inter.mpr ⟨hrI, hrJ⟩))
      rcases Finset.mem_union.mp hr_union with hrI | hrJ
      · have hrJ : r ∉ J := fun h ↦ hr_not_both ⟨hrI, h⟩
        exact Or.inl ⟨(I', J'), hIJ'_valid, Prod.ext (hmem_ins I hrI) (hmem_map J hrJ)⟩
      · have hrI : r ∉ I := fun h ↦ hr_not_both ⟨h, hrJ⟩
        exact Or.inr ⟨(I', J'), hIJ'_valid, Prod.ext (hmem_map I hrI) (hmem_ins J hrJ)⟩
    · rintro (⟨⟨I', J'⟩, ⟨h_univ, h_inter⟩, hEq⟩ | ⟨⟨I', J'⟩, ⟨h_univ, h_inter⟩, hEq⟩)
      · obtain ⟨hI, hJ⟩ := Prod.mk.inj hEq
        change insert r (I'.map emb) = I at hI
        change J'.map emb = J at hJ
        subst hI hJ
        refine ⟨?_, ?_⟩
        · ext ⟨k, hk⟩
          cases k with
          | zero =>
            have h0 : (⟨0, hk⟩ : Fin (graftForest ω G).weight) = r := rfl
            rw [h0]; simp
          | succ k =>
            have hkG : k < G.weight := by rw [DecoratedForest.weight_graftForest] at hk; omega
            have hm : (⟨k, hkG⟩ : Fin G.weight) ∈ I' ∪ J' := h_univ ▸ Finset.mem_univ _
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_map, Finset.mem_univ,
              iff_true]
            rcases Finset.mem_union.mp hm with hI | hJ
            · exact Or.inl (Or.inr ⟨⟨k, hkG⟩, hI, rfl⟩)
            · exact Or.inr ⟨⟨k, hkG⟩, hJ, rfl⟩
        · intro w hw
          simp only [Finset.mem_inter, Finset.mem_insert] at hw
          rcases hw with ⟨rfl | hwI, hwJ⟩
          · exact False.elim (hr_not_map J' hwJ)
          · rcases Finset.mem_map.mp hwI with ⟨v, hvI, rfl⟩
            obtain ⟨v', hvJ', hv'⟩ := Finset.mem_map.mp hwJ
            have hvJ : v ∈ J' := emb.injective hv'.symm ▸ hvJ'
            have hvX := mem_xVertices_iff.mp (h_inter (Finset.mem_inter.mpr ⟨hvI, hvJ⟩))
            rw [mem_xVertices_iff]
            simpa [emb] using hvX
      · obtain ⟨hI, hJ⟩ := Prod.mk.inj hEq
        change I'.map emb = I at hI
        change insert r (J'.map emb) = J at hJ
        subst hI hJ
        refine ⟨?_, ?_⟩
        · ext ⟨k, hk⟩
          cases k with
          | zero =>
            have h0 : (⟨0, hk⟩ : Fin (graftForest ω G).weight) = r := rfl
            rw [h0]; simp
          | succ k =>
            have hkG : k < G.weight := by rw [DecoratedForest.weight_graftForest] at hk; omega
            have hm : (⟨k, hkG⟩ : Fin G.weight) ∈ I' ∪ J' := h_univ ▸ Finset.mem_univ _
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_map, Finset.mem_univ,
              iff_true]
            rcases Finset.mem_union.mp hm with hI | hJ
            · exact Or.inl ⟨⟨k, hkG⟩, hI, rfl⟩
            · exact Or.inr (Or.inr ⟨⟨k, hkG⟩, hJ, rfl⟩)
        · intro w hw
          simp only [Finset.mem_inter, Finset.mem_insert] at hw
          rcases hw with ⟨hwI, rfl | hwJ⟩
          · exact False.elim (hr_not_map I' hwI)
          · rcases Finset.mem_map.mp hwI with ⟨v, hvI, rfl⟩
            obtain ⟨v', hvJ', hv'⟩ := Finset.mem_map.mp hwJ
            have hvJ : v ∈ J' := emb.injective hv'.symm ▸ hvJ'
            have hvX := mem_xVertices_iff.mp (h_inter (Finset.mem_inter.mpr ⟨hvI, hvJ⟩))
            rw [mem_xVertices_iff]
            simpa [emb] using hvX
  rw [combComul, hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, combComul,
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨I', J'⟩ _ ↦ ?_
  have hinterL : insert r (I'.map emb) ∩ J'.map emb = (I' ∩ J').map emb := by
    rw [Finset.insert_inter_of_notMem (hr_not_map J'), Finset.map_inter]
  have hinterR : I'.map emb ∩ insert r (J'.map emb) = (I' ∩ J').map emb := by
    rw [Finset.inter_insert_of_notMem (hr_not_map I'), Finset.map_inter]
  have hind_ins (S : Finset (Fin G.weight)) :
      inducedSubforest (graftForest ω G) (insert r (S.map emb)) =
        graftForest ω (inducedSubforest G S) := by
    rw [inducedSubforest_graftForest_pos ω G _ (Finset.mem_insert_self r _)]
    congr 2
    exact hfilter_insert S
  have hind_map (S : Finset (Fin G.weight)) :
      inducedSubforest (graftForest ω G) (S.map emb) = inducedSubforest G S := by
    rw [inducedSubforest_graftForest_neg ω G _ (hr_not_map S)]
    congr 1
    exact hfilter_map S
  simp only [embL, embR, Function.Embedding.coeFn_mk, liftL, liftR, hinterL, hinterR,
    Finset.card_map, hind_ins, hind_map, map_smul, symmetricTensorOp_tmul, graftOp_basisForest,
    smul_add]

private lemma combComul_mul (R : Type*) (μ : R) [CommSemiring R]
    (F₁ F₂ : DecoratedForest X Ω) :
    combComul R μ (F₁ * F₂) = combComul R μ F₁ * combComul R μ F₂ := by
  let emb₁ := mulLeftEmb F₁ F₂
  let emb₂ := mulRightEmb F₁ F₂
  have hfilter₁ (A : Finset (Fin F₁.weight)) (B : Finset (Fin F₂.weight)) :
      (Finset.univ.filter fun v : Fin F₁.weight ↦ emb₁ v ∈ A.map emb₁ ∪ B.map emb₂) = A := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      emb₁.injective.eq_iff, exists_eq_right]
    refine ⟨?_, fun h ↦ Or.inl h⟩
    rintro (h | ⟨u, _, hu⟩)
    · exact h
    · have hval : F₁.weight + u.1 = v.1 := congrArg Fin.val hu
      omega
  have hfilter₂ (A : Finset (Fin F₁.weight)) (B : Finset (Fin F₂.weight)) :
      (Finset.univ.filter fun v : Fin F₂.weight ↦ emb₂ v ∈ A.map emb₁ ∪ B.map emb₂) = B := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      emb₂.injective.eq_iff, exists_eq_right]
    refine ⟨?_, fun h ↦ Or.inr h⟩
    rintro (⟨u, _, hu⟩ | h)
    · have hval : u.1 = F₁.weight + v.1 := congrArg Fin.val hu
      have hu2 := u.2
      omega
    · exact h
  let joinPair :
      (Finset (Fin F₁.weight) × Finset (Fin F₁.weight)) ×
        (Finset (Fin F₂.weight) × Finset (Fin F₂.weight)) ↪
        (Finset (Fin (F₁ * F₂).weight) × Finset (Fin (F₁ * F₂).weight)) :=
    { toFun := fun p ↦
        (p.1.1.map emb₁ ∪ p.2.1.map emb₂, p.1.2.map emb₁ ∪ p.2.2.map emb₂)
      inj' := fun ⟨⟨I₁, J₁⟩, ⟨I₂, J₂⟩⟩ ⟨⟨I₁', J₁'⟩, ⟨I₂', J₂'⟩⟩ h ↦ by
        injection h with hI hJ
        have hI₁ : I₁ = I₁' := by
          rw [← hfilter₁ I₁ I₂, ← hfilter₁ I₁' I₂']
          exact congrArg (fun K ↦ Finset.univ.filter fun v : Fin F₁.weight ↦ emb₁ v ∈ K) hI
        have hI₂ : I₂ = I₂' := by
          rw [← hfilter₂ I₁ I₂, ← hfilter₂ I₁' I₂']
          exact congrArg (fun K ↦ Finset.univ.filter fun v : Fin F₂.weight ↦ emb₂ v ∈ K) hI
        have hJ₁ : J₁ = J₁' := by
          rw [← hfilter₁ J₁ J₂, ← hfilter₁ J₁' J₂']
          exact congrArg (fun K ↦ Finset.univ.filter fun v : Fin F₁.weight ↦ emb₁ v ∈ K) hJ
        have hJ₂ : J₂ = J₂' := by
          rw [← hfilter₂ J₁ J₂, ← hfilter₂ J₁' J₂']
          exact congrArg (fun K ↦ Finset.univ.filter fun v : Fin F₂.weight ↦ emb₂ v ∈ K) hJ
        subst hI₁ hI₂ hJ₁ hJ₂; rfl }
  have hmem_split (A : Finset (Fin F₁.weight)) (B : Finset (Fin F₂.weight))
      (S : Finset (Fin (F₁ * F₂).weight))
      (hA : A = Finset.univ.filter fun v ↦ emb₁ v ∈ S)
      (hB : B = Finset.univ.filter fun v ↦ emb₂ v ∈ S) :
      A.map emb₁ ∪ B.map emb₂ = S := by
    subst hA hB
    ext ⟨k, hk⟩
    by_cases hk₁ : k < F₁.weight
    · have hk_eq : (⟨k, hk⟩ : Fin (F₁ * F₂).weight) = emb₁ ⟨k, hk₁⟩ := rfl
      rw [hk_eq, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      refine ⟨?_, fun h ↦ Or.inl ⟨⟨k, hk₁⟩, by simp [h], rfl⟩⟩
      rintro (⟨u, hu, hueq⟩ | ⟨v, _, hveq⟩)
      · exact emb₁.injective hueq ▸ (Finset.mem_filter.mp hu).2
      · have hval : F₁.weight + v.1 = k := congrArg Fin.val hveq; omega
    · have hk₂ : k - F₁.weight < F₂.weight := by rw [DecoratedForest.weight_mul] at hk; omega
      have hk_eq : (⟨k, hk⟩ : Fin (F₁ * F₂).weight) = emb₂ ⟨k - F₁.weight, hk₂⟩ :=
        Fin.ext (by simp [emb₂]; omega)
      rw [hk_eq, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      refine ⟨?_, fun h ↦ Or.inr ⟨⟨k - F₁.weight, hk₂⟩, by simp [h], rfl⟩⟩
      rintro (⟨u, _, hueq⟩ | ⟨v, hv, hveq⟩)
      · have hval : u.1 = F₁.weight + (k - F₁.weight) := congrArg Fin.val hueq
        have := u.2; omega
      · exact emb₂.injective hveq ▸ (Finset.mem_filter.mp hv).2
  have hvalid_prod :
      validPairs (F₁ * F₂) = ((validPairs F₁) ×ˢ (validPairs F₂)).map joinPair := by
    ext ⟨I, J⟩
    simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_product]
    constructor
    · rintro ⟨h_univ, h_inter⟩
      let I₁ : Finset (Fin F₁.weight) := Finset.univ.filter fun v ↦ emb₁ v ∈ I
      let J₁ : Finset (Fin F₁.weight) := Finset.univ.filter fun v ↦ emb₁ v ∈ J
      let I₂ : Finset (Fin F₂.weight) := Finset.univ.filter fun v ↦ emb₂ v ∈ I
      let J₂ : Finset (Fin F₂.weight) := Finset.univ.filter fun v ↦ emb₂ v ∈ J
      refine ⟨((I₁, J₁), (I₂, J₂)), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
        Prod.ext (hmem_split I₁ I₂ I rfl rfl) (hmem_split J₁ J₂ J rfl rfl)⟩
      · ext v
        simp only [I₁, J₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact Finset.mem_union.mp (h_univ ▸ Finset.mem_univ _)
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvI, hvJ⟩
        have hm := mem_xVertices_iff.mp (h_inter (Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp hvI).2, (Finset.mem_filter.mp hvJ).2⟩))
        rw [mem_xVertices_iff]
        simpa [emb₁, forestVertexDecor_mul_left] using hm
      · ext v
        simp only [I₂, J₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact Finset.mem_union.mp (h_univ ▸ Finset.mem_univ _)
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvI, hvJ⟩
        have hm := mem_xVertices_iff.mp (h_inter (Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp hvI).2, (Finset.mem_filter.mp hvJ).2⟩))
        rw [mem_xVertices_iff]
        simpa [emb₂, forestVertexDecor_mul_right] using hm
    · rintro ⟨⟨⟨I₁, J₁⟩, ⟨I₂, J₂⟩⟩, ⟨⟨hu₁, hi₁⟩, ⟨hu₂, hi₂⟩⟩, hEq⟩
      injection hEq with hI hJ
      subst hI hJ
      refine ⟨?_, ?_⟩
      · ext ⟨k, hk⟩
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, iff_true]
        by_cases hk₁ : k < F₁.weight
        · have hm : (⟨k, hk₁⟩ : Fin F₁.weight) ∈ I₁ ∪ J₁ := hu₁ ▸ Finset.mem_univ _
          rcases Finset.mem_union.mp hm with hI | hJ
          · exact Or.inl (Or.inl ⟨⟨k, hk₁⟩, hI, rfl⟩)
          · exact Or.inr (Or.inl ⟨⟨k, hk₁⟩, hJ, rfl⟩)
        · have hk₂ : k - F₁.weight < F₂.weight := by rw [DecoratedForest.weight_mul] at hk; omega
          have hk_eq : (⟨k, hk⟩ : Fin (F₁ * F₂).weight) = emb₂ ⟨k - F₁.weight, hk₂⟩ :=
            Fin.ext (by simp [emb₂]; omega)
          have hm : (⟨k - F₁.weight, hk₂⟩ : Fin F₂.weight) ∈ I₂ ∪ J₂ := hu₂ ▸ Finset.mem_univ _
          rcases Finset.mem_union.mp hm with hI | hJ
          · exact Or.inl (Or.inr ⟨⟨k - F₁.weight, hk₂⟩, hI, hk_eq.symm⟩)
          · exact Or.inr (Or.inr ⟨⟨k - F₁.weight, hk₂⟩, hJ, hk_eq.symm⟩)
      · intro w hw
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_map] at hw
        rcases hw with ⟨⟨u, huI, rfl⟩ | ⟨u, huI, rfl⟩, ⟨v, hvJ, hvu⟩ | ⟨v, hvJ, hvu⟩⟩
        · have huv : u = v := emb₁.injective hvu.symm; subst huv
          have hx := mem_xVertices_iff.mp (hi₁ (Finset.mem_inter.mpr ⟨huI, hvJ⟩))
          rw [mem_xVertices_iff]
          simpa [emb₁, forestVertexDecor_mul_left] using hx
        · have hval : F₁.weight + v.1 = u.1 := congrArg Fin.val hvu; omega
        · have hval : v.1 = F₁.weight + u.1 := congrArg Fin.val hvu; have := v.2; omega
        · have huv : u = v := emb₂.injective hvu.symm; subst huv
          have hx := mem_xVertices_iff.mp (hi₂ (Finset.mem_inter.mpr ⟨huI, hvJ⟩))
          rw [mem_xVertices_iff]
          simpa [emb₂, forestVertexDecor_mul_right] using hx
  rw [combComul, hvalid_prod, Finset.sum_map, combComul, combComul, Finset.sum_mul_sum,
    ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ⟨⟨I₁, J₁⟩, ⟨I₂, J₂⟩⟩ _ ↦ ?_
  have hinter :
      (I₁.map emb₁ ∪ I₂.map emb₂) ∩ (J₁.map emb₁ ∪ J₂.map emb₂) =
        (I₁ ∩ J₁).map emb₁ ∪ (I₂ ∩ J₂).map emb₂ := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨⟨u, huI, rfl⟩ | ⟨u, huI, rfl⟩, ⟨v, hvJ, hvu⟩ | ⟨v, hvJ, hvu⟩⟩
      · have huv : u = v := emb₁.injective hvu.symm; subst huv
        exact Or.inl ⟨u, ⟨huI, hvJ⟩, rfl⟩
      · have hval : F₁.weight + v.1 = u.1 := congrArg Fin.val hvu; omega
      · have hval : v.1 = F₁.weight + u.1 := congrArg Fin.val hvu; have := v.2; omega
      · have huv : u = v := emb₂.injective hvu.symm; subst huv
        exact Or.inr ⟨u, ⟨huI, hvJ⟩, rfl⟩
    · rintro (⟨u, ⟨huI, huJ⟩, rfl⟩ | ⟨u, ⟨huI, huJ⟩, rfl⟩)
      · exact ⟨Or.inl ⟨u, huI, rfl⟩, Or.inl ⟨u, huJ, rfl⟩⟩
      · exact ⟨Or.inr ⟨u, huI, rfl⟩, Or.inr ⟨u, huJ, rfl⟩⟩
  have hind (A : Finset (Fin F₁.weight)) (B : Finset (Fin F₂.weight)) :
      inducedSubforest (F₁ * F₂) (A.map emb₁ ∪ B.map emb₂) =
        inducedSubforest F₁ A * inducedSubforest F₂ B := by
    rw [inducedSubforest_mul]
    congr 1 <;> [exact congrArg (inducedSubforest F₁) (hfilter₁ A B);
      exact congrArg (inducedSubforest F₂) (hfilter₂ A B)]
  change μ ^ ((I₁.map emb₁ ∪ I₂.map emb₂) ∩ (J₁.map emb₁ ∪ J₂.map emb₂)).card •
      (basisForest R μ (inducedSubforest (F₁ * F₂) (I₁.map emb₁ ∪ I₂.map emb₂)) ⊗ₜ[R]
        basisForest R μ (inducedSubforest (F₁ * F₂) (J₁.map emb₁ ∪ J₂.map emb₂))) = _
  rw [hinter, Finset.card_union_of_disjoint (disjoint_map_mulLeftEmb_mulRightEmb _ _),
    Finset.card_map, Finset.card_map, pow_add, hind I₁ I₂, hind J₁ J₂, basisForest_mul,
    basisForest_mul, smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul]

/-- Combinatorial coproduct formula for $\Delta_\mu(F)$ on any decorated planar rooted forest `F`:
$$\Delta_\mu(F) = \sum_{\substack{I \cup J = V(F) \\ I \cap J \subseteq V_X(F)}}
\mu^{|I \cap J|} \, F_I \otimes F_J.$$ -/
theorem comul_basisForest_eq_sum (R : Type*) (μ : R) [CommSemiring R]
    (F : DecoratedForest X Ω) :
    Coalgebra.comul (R := R) (basisForest R μ F) =
      ∑ IJ ∈ (Finset.univ : Finset (Finset (Fin F.weight) × Finset (Fin F.weight))).filter
        (fun IJ ↦ IJ.1 ∪ IJ.2 = Finset.univ ∧ IJ.1 ∩ IJ.2 ⊆ xVertices F),
        μ ^ (IJ.1 ∩ IJ.2).card •
          (basisForest R μ (inducedSubforest F IJ.1) ⊗ₜ[R]
            basisForest R μ (inducedSubforest F IJ.2)) := by
  change Coalgebra.comul (R := R) (basisForest R μ F) = combComul R μ F
  induction F using DecoratedForest.operated_induction with
  | one => rw [basisForest_one, Bialgebra.comul_one, combComul_one]
  | leafX x => rw [← jX_def, comul_jX, combComul_leafXForest]
  | graft ω G ih => rw [← graftOp_basisForest, comul_graftOp, ih, combComul_graftForest]
  | mul F₁ F₂ ih₁ ih₂ => rw [basisForest_mul, Bialgebra.comul_mul, ih₁, ih₂, combComul_mul]

/-- Undeformed combinatorial coproduct formula at $\mu = 0$:
$$\Delta_0(F) = \sum_{I \subseteq V(F)} F_I \otimes F_{V(F) \setminus I}.$$ -/
theorem comul_zero_basisForest_eq_sum (R : Type*) [CommSemiring R]
    (F : DecoratedForest X Ω) :
    Coalgebra.comul (R := R) (basisForest R (0 : R) F) =
      ∑ I : Finset (Fin F.weight),
        basisForest R (0 : R) (inducedSubforest F I) ⊗ₜ[R]
          basisForest R (0 : R) (inducedSubforest F Iᶜ) := by
  rw [comul_basisForest_eq_sum]
  let complEmb : Finset (Fin F.weight) ↪ Finset (Fin F.weight) × Finset (Fin F.weight) :=
    ⟨fun I ↦ (I, Iᶜ), fun _ _ h ↦ congrArg Prod.fst h⟩
  have hcompl (I : Finset (Fin F.weight)) : complEmb I = (I, Iᶜ) := rfl
  have hsub : Finset.univ.map complEmb ⊆ validPairs F := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨I, _, rfl⟩
    rw [hcompl]
    simp [validPairs]
  change ∑ IJ ∈ validPairs F,
      (0 : R) ^ (IJ.1 ∩ IJ.2).card •
        (basisForest R (0 : R) (inducedSubforest F IJ.1) ⊗ₜ[R]
          basisForest R (0 : R) (inducedSubforest F IJ.2)) = _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [hcompl]
    simp
  · rintro ⟨I, J⟩ hIJ hnot
    by_cases hdisj : I ∩ J = ∅
    · obtain ⟨h_univ, _⟩ := (Finset.mem_filter.mp hIJ).2
      have hJc : J = Iᶜ := by
        ext v
        have hu : v ∈ I ∪ J := h_univ ▸ Finset.mem_univ v
        have hi : v ∉ I ∩ J := by rw [hdisj]; exact Finset.notMem_empty v
        simp only [Finset.mem_union, Finset.mem_inter] at hu hi
        rw [Finset.mem_compl]
        tauto
      subst hJc
      exact absurd (Finset.mem_map.mpr ⟨I, Finset.mem_univ I, rfl⟩) hnot
    · have hcard : (I ∩ J).card ≠ 0 :=
        Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hdisj)
      rw [zero_pow hcard, zero_smul]

/-- Explicit consistency of the combinatorial coproduct formula on
$\bullet_x B_\alpha^+(\bullet_y)$ with its recursive 18-term coproduct expansion. -/
theorem example_combComul_leafXForest_mul_graftForest_leafXForest (R : Type*) (μ : R)
    [CommSemiring R] (x y : X) (α : Ω) :
    let F : DecoratedForest X Ω := leafXForest x * graftForest α (leafXForest y)
    (∑ IJ ∈ (Finset.univ : Finset (Finset (Fin F.weight) × Finset (Fin F.weight))).filter
        (fun IJ ↦ IJ.1 ∪ IJ.2 = Finset.univ ∧ IJ.1 ∩ IJ.2 ⊆ xVertices F),
        μ ^ (IJ.1 ∩ IJ.2).card •
          (basisForest R μ (inducedSubforest F IJ.1) ⊗ₜ[R]
            basisForest R μ (inducedSubforest F IJ.2))) =
      basisForest R μ F ⊗ₜ[R] 1 +
        basisForest R μ (graftForest α (leafXForest y)) ⊗ₜ[R] jX R μ x +
        basisForest R μ (leafXForest x * leafΩForest α) ⊗ₜ[R] jX R μ y +
        basisForest R μ (leafΩForest α) ⊗ₜ[R] basisForest R μ (leafXForest x * leafXForest y) +
        basisForest R μ (leafXForest x * leafXForest y) ⊗ₜ[R] basisForest R μ (leafΩForest α) +
        jX R μ y ⊗ₜ[R] basisForest R μ (leafXForest x * leafΩForest α) +
        jX R μ x ⊗ₜ[R] basisForest R μ (graftForest α (leafXForest y)) +
        1 ⊗ₜ[R] basisForest R μ F +
        μ • (basisForest R μ F ⊗ₜ[R] jX R μ x) +
        μ • (basisForest R μ (leafXForest x * leafΩForest α) ⊗ₜ[R]
          basisForest R μ (leafXForest x * leafXForest y)) +
        μ • (basisForest R μ (graftForest α (leafXForest y)) ⊗ₜ[R]
          basisForest R μ (leafXForest x * leafXForest y)) +
        μ • (basisForest R μ F ⊗ₜ[R] jX R μ y) +
        (μ ^ 2) • (basisForest R μ F ⊗ₜ[R] basisForest R μ (leafXForest x * leafXForest y)) +
        μ • (basisForest R μ (leafXForest x * leafXForest y) ⊗ₜ[R]
          basisForest R μ (leafXForest x * leafΩForest α)) +
        μ • (jX R μ x ⊗ₜ[R] basisForest R μ F) +
        μ • (basisForest R μ (leafXForest x * leafXForest y) ⊗ₜ[R]
          basisForest R μ (graftForest α (leafXForest y))) +
        μ • (jX R μ y ⊗ₜ[R] basisForest R μ F) +
        (μ ^ 2) • (basisForest R μ (leafXForest x * leafXForest y) ⊗ₜ[R] basisForest R μ F) := by
  intro F
  rw [← comul_basisForest_eq_sum]
  exact comul_leafXForest_mul_graftForest_leafXForest R μ x y α

/-- Explicit consistency of the combinatorial coproduct formula on
$B_\alpha^+(\bullet_x \bullet_\beta)$ with its recursive 12-term coproduct expansion. -/
theorem example_combComul_graftForest_leafXForest_mul_leafΩForest (R : Type*) (μ : R)
    [CommSemiring R] (α β : Ω) (x : X) :
    let F : DecoratedForest X Ω := graftForest α (leafXForest x * leafΩForest β)
    (∑ IJ ∈ (Finset.univ : Finset (Finset (Fin F.weight) × Finset (Fin F.weight))).filter
        (fun IJ ↦ IJ.1 ∪ IJ.2 = Finset.univ ∧ IJ.1 ∩ IJ.2 ⊆ xVertices F),
        μ ^ (IJ.1 ∩ IJ.2).card •
          (basisForest R μ (inducedSubforest F IJ.1) ⊗ₜ[R]
            basisForest R μ (inducedSubforest F IJ.2))) =
      basisForest R μ F ⊗ₜ[R] 1 +
        basisForest R μ (leafXForest x * leafΩForest β) ⊗ₜ[R] basisForest R μ (leafΩForest α) +
        basisForest R μ (graftForest α (leafΩForest β)) ⊗ₜ[R] jX R μ x +
        basisForest R μ (leafΩForest β) ⊗ₜ[R] basisForest R μ (graftForest α (leafXForest x)) +
        basisForest R μ (graftForest α (leafXForest x)) ⊗ₜ[R] basisForest R μ (leafΩForest β) +
        jX R μ x ⊗ₜ[R] basisForest R μ (graftForest α (leafΩForest β)) +
        basisForest R μ (leafΩForest α) ⊗ₜ[R] basisForest R μ (leafXForest x * leafΩForest β) +
        1 ⊗ₜ[R] basisForest R μ F +
        μ • (basisForest R μ F ⊗ₜ[R] jX R μ x) +
        μ • (basisForest R μ (leafXForest x * leafΩForest β) ⊗ₜ[R]
          basisForest R μ (graftForest α (leafXForest x))) +
        μ • (basisForest R μ (graftForest α (leafXForest x)) ⊗ₜ[R]
          basisForest R μ (leafXForest x * leafΩForest β)) +
        μ • (jX R μ x ⊗ₜ[R] basisForest R μ F) := by
  intro F
  rw [← comul_basisForest_eq_sum]
  exact comul_graftForest_leafXForest_mul_leafΩForest R μ α β x

end CombinatorialCoproduct

end Papers.arxiv_2508_18658
