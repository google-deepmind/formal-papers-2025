module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Castiglioni, Rodolfo C.
   Ertola-Biraben, "Rough sets semantics for the three-valued extension of first-order Priest's
   da Costa logic", arXiv:2505.09302v2, https://arxiv.org/abs/2505.09302. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2505_09302.DeductionBase
import «Papers».arxiv_2505_09302.Deduction

/-!
# Variable-Renaming Derivation Transport (Section 5)
Proves injective-on-finite-support renaming (`finDerives_mapVars_of_injOn`) and conservative
embedding (`not_derives_mapVars_of_inj`) for `ID_3` (`arXiv:2505.09302v2`, Section 5, line 995).
Main declarations: `finDerives_mapVars_of_injOn`, `not_derives_mapVars_of_inj`.
-/
public section
namespace Papers.arxiv_2505_09302
universe u v
/-! ### Injective variable-renaming transport for `FinDerives` -/
section MapVarsInj
private lemma formula_mapVars_congr {Rel : ℕ+ → Type u} {Var₁ : Type*} {Var₂ : Type*}
    [DecidableEq Var₁] {f g : Var₁ → Var₂} {φ : Formula Rel Var₁}
    (h : ∀ v ∈ φ.allVars, f v = g v) : φ.mapVars f = φ.mapVars g :=
  Formula.mapVars_congr_allVars h

private lemma formula_allVars_mapVars_subset {Rel : ℕ+ → Type u} {Var₁ : Type*} {Var₂ : Type*}
    [DecidableEq Var₁] [DecidableEq Var₂] (f : Var₁ → Var₂) (φ : Formula Rel Var₁) :
    (φ.mapVars f).allVars ⊆ φ.allVars.image f := by
  induction φ with
  | bot => simp
  | rel _ _ _ => simp [Finset.image_image, Function.comp_def]
  | and _ _ h₁ h₂ => simpa [Finset.image_union] using Finset.union_subset_union h₁ h₂
  | or _ _ h₁ h₂ => simpa [Finset.image_union] using Finset.union_subset_union h₁ h₂
  | neg _ h => simpa using h
  | dualNeg _ h => simpa using h
  | all x α h =>
    simp only [Formula.mapVars_all, Formula.allVars_all, Finset.image_insert]
    exact Finset.insert_subset_insert (f x) h
  | ex x α h =>
    simp only [Formula.mapVars_ex, Formula.allVars_ex, Finset.image_insert]
    exact Finset.insert_subset_insert (f x) h

private lemma formula_mem_allVars_mapVars {Rel : ℕ+ → Type u} {Var₁ : Type*} {Var₂ : Type*}
    [DecidableEq Var₁] [DecidableEq Var₂] (f : Var₁ → Var₂) (φ : Formula Rel Var₁)
    {v : Var₁} (hv : v ∈ φ.allVars) : f v ∈ (φ.mapVars f).allVars := by
  induction φ with
  | bot => simp at hv
  | rel _ _ _ =>
    simp only [Formula.mapVars_rel, Formula.allVars_rel, Finset.mem_image,
      Finset.mem_univ, true_and] at hv ⊢
    rcases hv with ⟨i, rfl⟩; exact ⟨i, rfl⟩
  | and _ _ h₁ h₂ =>
    simp only [Formula.mapVars_and, Formula.allVars_and, Finset.mem_union] at hv ⊢
    exact hv.imp h₁ h₂
  | or _ _ h₁ h₂ =>
    simp only [Formula.mapVars_or, Formula.allVars_or, Finset.mem_union] at hv ⊢
    exact hv.imp h₁ h₂
  | neg _ h => exact h hv
  | dualNeg _ h => exact h hv
  | all x α h =>
    simp only [Formula.mapVars_all, Formula.allVars_all, Finset.mem_insert] at hv ⊢
    exact hv.imp (congrArg f) h
  | ex x α h =>
    simp only [Formula.mapVars_ex, Formula.allVars_ex, Finset.mem_insert] at hv ⊢
    exact hv.imp (congrArg f) h

private lemma formula_allVars_subst_subset {Rel : ℕ+ → Type u} {Var : Type*}
    [DecidableEq Var] [Infinite Var] (x y : Var) (φ : Formula Rel Var) (hy : y ∉ φ.allVars) :
    (φ.subst x y).allVars ⊆ insert x (insert y φ.allVars) := by
  induction φ using Formula.subst.induct (Rel := Rel) x y with
  | case1 => simp
  | case2 n r args =>
    intro v hv
    simp only [Formula.subst_rel, Formula.allVars_rel, Finset.mem_image,
      Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, rfl⟩
    split_ifs with hix
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp))
  | case3 α β h₁ h₂ =>
    simp only [Formula.allVars_and, Finset.mem_union, not_or] at hy
    intro v hv
    simp only [Formula.subst_and, Formula.allVars_and, Finset.mem_union] at hv
    rcases hv with hv | hv
    · have hm := h₁ hy.1 hv
      simp only [Finset.mem_insert, Formula.allVars_and, Finset.mem_union] at hm ⊢; tauto
    · have hm := h₂ hy.2 hv
      simp only [Finset.mem_insert, Formula.allVars_and, Finset.mem_union] at hm ⊢; tauto
  | case4 α β h₁ h₂ =>
    simp only [Formula.allVars_or, Finset.mem_union, not_or] at hy
    intro v hv
    simp only [Formula.subst_or, Formula.allVars_or, Finset.mem_union] at hv
    rcases hv with hv | hv
    · have hm := h₁ hy.1 hv
      simp only [Finset.mem_insert, Formula.allVars_or, Finset.mem_union] at hm ⊢; tauto
    · have hm := h₂ hy.2 hv
      simp only [Finset.mem_insert, Formula.allVars_or, Finset.mem_union] at hm ⊢; tauto
  | case5 α h => simpa using h hy
  | case6 α h => simpa using h hy
  | case7 α =>
    intro v hv
    simp only [Formula.subst, ↓reduceIte] at hv
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
  | case8 z α hz hxy _ _ =>
    exfalso; apply hy; simp [hxy.1]
  | case9 z α hz hxy h =>
    simp only [Formula.allVars_all, Finset.mem_insert, not_or] at hy
    intro v hv
    simp only [Formula.subst, ite_eq_right hz, ite_eq_right hxy] at hv
    simp only [Formula.allVars_all, Finset.mem_insert] at hv
    rcases hv with rfl | hv'
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp))
    · have hm := h hy.2 hv'
      simp only [Finset.mem_insert] at hm
      rcases hm with rfl | rfl | hvα
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvα))
  | case10 α =>
    intro v hv
    simp only [Formula.subst, ↓reduceIte] at hv
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
  | case11 z α hz hxy _ _ =>
    exfalso; apply hy; simp [hxy.1]
  | case12 z α hz hxy h =>
    simp only [Formula.allVars_ex, Finset.mem_insert, not_or] at hy
    intro v hv
    simp only [Formula.subst, ite_eq_right hz, ite_eq_right hxy] at hv
    simp only [Formula.allVars_ex, Finset.mem_insert] at hv
    rcases hv with rfl | hv'
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp))
    · have hm := h hy.2 hv'
      simp only [Finset.mem_insert] at hm
      rcases hm with rfl | rfl | hvα
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvα))

private lemma formula_mem_freeVars_mapVars_of_injOn {Rel : ℕ+ → Type u}
    {Var₁ : Type*} {Var₂ : Type*} [DecidableEq Var₁] [DecidableEq Var₂] {f : Var₁ → Var₂}
    (φ : Formula Rel Var₁) (v : Var₁) (hv : v ∈ φ.freeVars)
    (hinj : Set.InjOn f ↑φ.allVars) :
    f v ∈ (φ.mapVars f).freeVars := by
  induction φ with
  | bot => simp at hv
  | rel n r args =>
    simp only [Formula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, rfl⟩
    simp [Formula.mapVars_rel, Formula.freeVars_rel]
  | and α β ih₁ ih₂ =>
    simp only [Formula.allVars_and, Finset.coe_union] at hinj
    simp only [Formula.freeVars_and, Finset.mem_union] at hv
    simp only [Formula.mapVars_and, Formula.freeVars_and, Finset.mem_union]
    rcases hv with hv | hv
    · exact Or.inl (ih₁ hv (hinj.mono Set.subset_union_left))
    · exact Or.inr (ih₂ hv (hinj.mono Set.subset_union_right))
  | or α β ih₁ ih₂ =>
    simp only [Formula.allVars_or, Finset.coe_union] at hinj
    simp only [Formula.freeVars_or, Finset.mem_union] at hv
    simp only [Formula.mapVars_or, Formula.freeVars_or, Finset.mem_union]
    rcases hv with hv | hv
    · exact Or.inl (ih₁ hv (hinj.mono Set.subset_union_left))
    · exact Or.inr (ih₂ hv (hinj.mono Set.subset_union_right))
  | neg α ih => exact ih hv hinj
  | dualNeg α ih => exact ih hv hinj
  | all x α ih =>
    simp only [Formula.allVars_all, Finset.coe_insert] at hinj
    simp only [Formula.freeVars_all, Finset.mem_erase] at hv
    simp only [Formula.mapVars_all, Formula.freeVars_all, Finset.mem_erase]
    refine ⟨fun heq ↦ hv.1 (hinj (Set.mem_insert_of_mem x (Formula.freeVars_subset_allVars _ hv.2))
      (Set.mem_insert _ _) heq), ih hv.2 (hinj.mono (Set.subset_insert _ _))⟩
  | ex x α ih =>
    simp only [Formula.allVars_ex, Finset.coe_insert] at hinj
    simp only [Formula.freeVars_ex, Finset.mem_erase] at hv
    simp only [Formula.mapVars_ex, Formula.freeVars_ex, Finset.mem_erase]
    refine ⟨fun heq ↦ hv.1 (hinj (Set.mem_insert_of_mem x (Formula.freeVars_subset_allVars _ hv.2))
      (Set.mem_insert _ _) heq), ih hv.2 (hinj.mono (Set.subset_insert _ _))⟩

private lemma finDerives_weaken_cons {Rel : ℕ+ → Type u} {Var : Type*}
    [DecidableEq Var] [Infinite Var]
    {A B : Formula Rel Var} {Δ : List (Formula Rel Var)}
    (h : FinDerives [A] B) : FinDerives (A :: Δ) B :=
  h.weaken fun _ hφ ↦ (List.mem_singleton.mp hφ) ▸ List.mem_cons_self

/-- Interderivability of fresh variable swapping `B[swap w u]` and substitution `B[w := u]`. -/
theorem finDerives_mapVars_swap_iff_subst {Rel : ℕ+ → Type u} {Var : Type*}
    [DecidableEq Var] [Infinite Var] (n : ℕ) (B : Formula Rel Var) (hB : B.size ≤ n)
    (w u : Var) (hu : u ∉ insert w B.allVars) :
    FinDerives [B.mapVars (Equiv.swap w u)] (B.subst w u) ∧
    FinDerives [B.subst w u] (B.mapVars (Equiv.swap w u)) := by
  induction n generalizing B w u with
  | zero =>
    cases B <;> simp [Formula.size] at hB
  | succ n ih =>
    have all_swap_step : ∀ {γ : Formula Rel Var} (_ : γ.size ≤ n) {a b : Var},
        b ∉ insert a γ.allVars →
        FinDerives [Formula.all a γ] (Formula.all b (γ.mapVars (Equiv.swap a b))) := by
      intro γ hγ a b hb
      refine .allIntro ({a, b} ∪ γ.allVars) fun v hv ↦ ?_
      have hva : v ≠ a := fun h ↦ hv (by simp [h])
      have hvb : v ≠ b := fun h ↦ hv (by simp [h])
      have hvγ : v ∉ γ.allVars := fun h ↦ hv (by simp [h])
      have hba : b ≠ a := fun h ↦ hb (by simp [h])
      have hbγ : b ∉ γ.allVars := fun h ↦ hb (by simp [h])
      have hmap_eq : (γ.mapVars (Equiv.swap a b)).mapVars (Equiv.swap b v) =
          γ.mapVars (Equiv.swap a v) := by
        rw [Formula.mapVars_comp]
        refine formula_mapVars_congr fun x hx ↦ ?_
        have hxb : x ≠ b := fun h ↦ hbγ (h ▸ hx)
        have hxv : x ≠ v := fun h ↦ hvγ (h ▸ hx)
        by_cases hxa : x = a
        · subst hxa; simp
        · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxb hxv,
            Equiv.swap_apply_of_ne_of_ne hxa hxv]
      have hv_map : v ∉ insert b (γ.mapVars (Equiv.swap a b)).allVars := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨hvb, fun hm ↦ ?_⟩
        rcases Finset.mem_image.mp (formula_allVars_mapVars_subset (Equiv.swap a b) γ hm)
          with ⟨x, hx, hswap⟩
        have hxb : x ≠ b := fun h ↦ hbγ (h ▸ hx)
        by_cases hxa : x = a
        · subst hxa; simp only [Equiv.swap_apply_left] at hswap; exact hvb hswap.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb] at hswap; exact hvγ (hswap ▸ hx)
      have h1 : FinDerives [Formula.all a γ] (γ.subst a v) := .allElim (.hyp List.mem_cons_self)
      have h2 := (ih γ hγ a v (by simp [hva, hvγ])).2
      have h3 := (ih (γ.mapVars (Equiv.swap a b)) (by rw [Formula.size_mapVars]; exact hγ)
        b v hv_map).1
      rw [hmap_eq] at h3
      exact h1.cut (finDerives_weaken_cons (Rel := Rel)
        (h2.cut (finDerives_weaken_cons (Rel := Rel) h3)))
    have ex_swap_step : ∀ {γ : Formula Rel Var} (_ : γ.size ≤ n) {a b : Var},
        b ∉ insert a γ.allVars →
        FinDerives [Formula.ex b (γ.mapVars (Equiv.swap a b))] (Formula.ex a γ) := by
      intro γ hγ a b hb
      refine .exElim ({a, b} ∪ γ.allVars) (.hyp List.mem_cons_self) fun v hv ↦ ?_
      have hva : v ≠ a := fun h ↦ hv (by simp [h])
      have hvb : v ≠ b := fun h ↦ hv (by simp [h])
      have hvγ : v ∉ γ.allVars := fun h ↦ hv (by simp [h])
      have hba : b ≠ a := fun h ↦ hb (by simp [h])
      have hbγ : b ∉ γ.allVars := fun h ↦ hb (by simp [h])
      have hmap_eq : (γ.mapVars (Equiv.swap a b)).mapVars (Equiv.swap b v) =
          γ.mapVars (Equiv.swap a v) := by
        rw [Formula.mapVars_comp]
        refine formula_mapVars_congr fun x hx ↦ ?_
        have hxb : x ≠ b := fun h ↦ hbγ (h ▸ hx)
        have hxv : x ≠ v := fun h ↦ hvγ (h ▸ hx)
        by_cases hxa : x = a
        · subst hxa; simp
        · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxb hxv,
            Equiv.swap_apply_of_ne_of_ne hxa hxv]
      have hv_map : v ∉ insert b (γ.mapVars (Equiv.swap a b)).allVars := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨hvb, fun hm ↦ ?_⟩
        rcases Finset.mem_image.mp (formula_allVars_mapVars_subset (Equiv.swap a b) γ hm)
          with ⟨x, hx, hswap⟩
        have hxb : x ≠ b := fun h ↦ hbγ (h ▸ hx)
        by_cases hxa : x = a
        · subst hxa; simp only [Equiv.swap_apply_left] at hswap; exact hvb hswap.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb] at hswap; exact hvγ (hswap ▸ hx)
      have h1 := (ih (γ.mapVars (Equiv.swap a b)) (by rw [Formula.size_mapVars]; exact hγ)
        b v hv_map).2
      rw [hmap_eq] at h1
      have h2 := (ih γ hγ a v (by simp [hva, hvγ])).1
      exact .exIntro (finDerives_weaken_cons (h1.cut (finDerives_weaken_cons h2)))
    cases B with
    | bot =>
      simp only [Formula.mapVars_bot, Formula.subst_bot]
      exact ⟨.hyp List.mem_cons_self, .hyp List.mem_cons_self⟩
    | rel m r args =>
      simp only [Formula.allVars_rel, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and, not_or, not_exists] at hu
      have heq : (Formula.rel m r args).mapVars (Equiv.swap w u) =
          (Formula.rel m r args).subst w u := by
        simp only [Formula.mapVars_rel, Formula.subst_rel]
        congr 1; funext i
        by_cases hiw : args i = w
        · simp [hiw]
        · simp [Equiv.swap_apply_of_ne_of_ne hiw (hu.2 i), hiw]
      rw [heq]
      exact ⟨.hyp List.mem_cons_self, .hyp List.mem_cons_self⟩
    | and α β =>
      simp only [Formula.size] at hB
      simp only [Formula.allVars_and, Finset.mem_insert, Finset.mem_union, not_or] at hu
      simp only [Formula.mapVars_and, Formula.subst_and]
      have h₁ := ih α (by omega) w u (by simp [hu])
      have h₂ := ih β (by omega) w u (by simp [hu])
      exact ⟨.andIntro
        ((FinDerives.andElimLeft (.hyp List.mem_cons_self)).cut (finDerives_weaken_cons h₁.1))
        ((FinDerives.andElimRight (.hyp List.mem_cons_self)).cut (finDerives_weaken_cons h₂.1)),
        .andIntro
        ((FinDerives.andElimLeft (.hyp List.mem_cons_self)).cut (finDerives_weaken_cons h₁.2))
        ((FinDerives.andElimRight (.hyp List.mem_cons_self)).cut (finDerives_weaken_cons h₂.2))⟩
    | or α β =>
      simp only [Formula.size] at hB
      simp only [Formula.allVars_or, Finset.mem_insert, Finset.mem_union, not_or] at hu
      simp only [Formula.mapVars_or, Formula.subst_or]
      have h₁ := ih α (by omega) w u (by simp [hu])
      have h₂ := ih β (by omega) w u (by simp [hu])
      exact ⟨.orElim (.hyp List.mem_cons_self)
        (.orIntroLeft (finDerives_weaken_cons h₁.1))
        (.orIntroRight (finDerives_weaken_cons h₂.1)),
        .orElim (.hyp List.mem_cons_self)
        (.orIntroLeft (finDerives_weaken_cons h₁.2))
        (.orIntroRight (finDerives_weaken_cons h₂.2))⟩
    | neg α =>
      simp only [Formula.size] at hB
      simp only [Formula.allVars_neg] at hu
      simp only [Formula.mapVars_neg, Formula.subst_neg]
      have h := ih α (by omega) w u hu
      exact ⟨.negIntro (.negElim (finDerives_weaken_cons h.2)
          (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))),
        .negIntro (.negElim (finDerives_weaken_cons h.1)
          (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
    | dualNeg α =>
      simp only [Formula.size] at hB
      simp only [Formula.allVars_dualNeg] at hu
      simp only [Formula.mapVars_dualNeg, Formula.subst_dualNeg]
      have h := ih α (by omega) w u hu
      have hd1 : Derives {α.mapVars (Equiv.swap w u)} (α.subst w u) :=
        ⟨[_], ⟨fun _ hm ↦ (List.mem_singleton.mp hm) ▸ Set.mem_singleton _, h.1⟩⟩
      have hd2 : Derives {α.subst w u} (α.mapVars (Equiv.swap w u)) :=
        ⟨[_], ⟨fun _ hm ↦ (List.mem_singleton.mp hm) ▸ Set.mem_singleton _, h.2⟩⟩
      have hdn := prop_SD_ii ⟨hd1, hd2⟩
      rcases hdn.1 with ⟨Δ₁, hΔ₁, fd₁⟩
      rcases hdn.2 with ⟨Δ₂, hΔ₂, fd₂⟩
      exact ⟨fd₁.weaken fun φ hφ ↦ by
          have hm := Set.mem_singleton_iff.mp (hΔ₁ φ hφ); subst hm; exact List.mem_cons_self,
        fd₂.weaken fun φ hφ ↦ by
          have hm := Set.mem_singleton_iff.mp (hΔ₂ φ hφ); subst hm; exact List.mem_cons_self⟩
    | all z α =>
      simp only [Formula.size] at hB
      simp only [Formula.allVars_all, Finset.mem_insert, not_or] at hu
      by_cases hzw : z = w
      · subst hzw
        simp only [Formula.mapVars_all, Equiv.swap_apply_left, Formula.subst, ↓reduceIte]
        have hw_not : z ∉ (α.mapVars (Equiv.swap z u)).allVars := by
          intro hm
          rcases Finset.mem_image.mp (formula_allVars_mapVars_subset (Equiv.swap z u) α hm)
            with ⟨v, hv, hswap⟩
          by_cases hvz : v = z
          · subst hvz
            simp only [Equiv.swap_apply_left] at hswap
            exact hu.1 hswap
          · have hvu : v ≠ u := fun heq ↦ hu.2.2 (heq ▸ hv)
            rw [Equiv.swap_apply_of_ne_of_ne hvz hvu] at hswap
            exact hvz hswap
        have hback : (α.mapVars (Equiv.swap z u)).mapVars (Equiv.swap u z) = α := by
          rw [Formula.mapVars_comp, Equiv.swap_comm]
          have hid : (⇑(Equiv.swap z u) ∘ ⇑(Equiv.swap z u)) = id := by
            funext v; exact Equiv.swap_apply_self _ _ _
          rw [hid, Formula.mapVars_id]
        refine ⟨?_, all_swap_step (γ := α) (by omega) (by simp [hu])⟩
        have hf := all_swap_step (γ := α.mapVars (Equiv.swap z u))
          (by rw [Formula.size_mapVars]; omega) (a := u) (b := z)
          (by simp [Ne.symm hu.1, hw_not])
        rwa [hback] at hf
      · have hswap_z : (Equiv.swap w u) z = z :=
          Equiv.swap_apply_of_ne_of_ne hzw (Ne.symm hu.2.1)
        have hzu : ¬(z = u ∧ w ∈ α.freeVars) := fun h ↦ hu.2.1 h.1.symm
        simp only [Formula.mapVars_all, hswap_z, Formula.subst, ite_eq_right hzw, ite_eq_right hzu]
        have hαu : u ∉ insert w α.allVars := by simp [hu]
        have h_ih := ih α (by omega) w u hαu
        let S := {z, w, u} ∪ (α.mapVars (Equiv.swap w u)).allVars ∪ (α.subst w u).allVars
        refine ⟨.allIntro S fun v hv ↦ ?_, .allIntro S fun v hv ↦ ?_⟩
        · have hv_not1 : v ∉ insert z (α.mapVars (Equiv.swap w u)).allVars := by
            intro hm; apply hv
            simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | hm <;> simp [*]
          have hv_not2 : v ∉ insert z (α.subst w u).allVars := by
            intro hm; apply hv
            simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | hm <;> simp [*]
          have h1 : FinDerives [Formula.all z (α.mapVars (Equiv.swap w u))]
              ((α.mapVars (Equiv.swap w u)).subst z v) := .allElim (.hyp List.mem_cons_self)
          have h2 := (ih (α.mapVars (Equiv.swap w u)) (by rw [Formula.size_mapVars]; omega)
            z v hv_not1).2
          have h3 := h_ih.1.mapVarsEquiv (Equiv.swap z v)
          simp only [List.map_cons, List.map_nil] at h3
          have h4 := (ih (α.subst w u) (by rw [Formula.size_subst]; omega) z v hv_not2).1
          exact h1.cut (finDerives_weaken_cons (h2.cut (finDerives_weaken_cons
            (h3.cut (finDerives_weaken_cons h4)))))
        · have hv_not1 : v ∉ insert z (α.subst w u).allVars := by
            intro hm; apply hv
            simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | hm <;> simp [*]
          have hv_not2 : v ∉ insert z (α.mapVars (Equiv.swap w u)).allVars := by
            intro hm; apply hv
            simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | hm <;> simp [*]
          have h1 : FinDerives [Formula.all z (α.subst w u)]
              ((α.subst w u).subst z v) := .allElim (.hyp List.mem_cons_self)
          have h2 := (ih (α.subst w u) (by rw [Formula.size_subst]; omega) z v hv_not1).2
          have h3 := h_ih.2.mapVarsEquiv (Equiv.swap z v)
          simp only [List.map_cons, List.map_nil] at h3
          have h4 := (ih (α.mapVars (Equiv.swap w u)) (by rw [Formula.size_mapVars]; omega)
            z v hv_not2).1
          exact h1.cut (finDerives_weaken_cons (h2.cut (finDerives_weaken_cons
            (h3.cut (finDerives_weaken_cons h4)))))
    | ex z α =>
      simp only [Formula.size] at hB
      simp only [Formula.allVars_ex, Finset.mem_insert, not_or] at hu
      by_cases hzw : z = w
      · subst hzw
        simp only [Formula.mapVars_ex, Equiv.swap_apply_left, Formula.subst, ↓reduceIte]
        have hw_not : z ∉ (α.mapVars (Equiv.swap z u)).allVars := by
          intro hm
          rcases Finset.mem_image.mp (formula_allVars_mapVars_subset (Equiv.swap z u) α hm)
            with ⟨v, hv, hswap⟩
          by_cases hvz : v = z
          · subst hvz
            simp only [Equiv.swap_apply_left] at hswap
            exact hu.1 hswap
          · have hvu : v ≠ u := fun heq ↦ hu.2.2 (heq ▸ hv)
            rw [Equiv.swap_apply_of_ne_of_ne hvz hvu] at hswap
            exact hvz hswap
        have hback : (α.mapVars (Equiv.swap z u)).mapVars (Equiv.swap u z) = α := by
          rw [Formula.mapVars_comp, Equiv.swap_comm]
          have hid : (⇑(Equiv.swap z u) ∘ ⇑(Equiv.swap z u)) = id := by
            funext v; exact Equiv.swap_apply_self _ _ _
          rw [hid, Formula.mapVars_id]
        refine ⟨ex_swap_step (γ := α) (by omega) (a := z) (b := u) (by simp [hu]), ?_⟩
        have hf := ex_swap_step (γ := α.mapVars (Equiv.swap z u))
          (by rw [Formula.size_mapVars]; omega) (a := u) (b := z)
          (by simp [Ne.symm hu.1, hw_not])
        rwa [hback] at hf
      · have hswap_z : (Equiv.swap w u) z = z :=
          Equiv.swap_apply_of_ne_of_ne hzw (Ne.symm hu.2.1)
        have hzu : ¬(z = u ∧ w ∈ α.freeVars) := fun h ↦ hu.2.1 h.1.symm
        simp only [Formula.mapVars_ex, hswap_z, Formula.subst, ite_eq_right hzw, ite_eq_right hzu]
        have hαu : u ∉ insert w α.allVars := by simp [hu]
        have h_ih := ih α (by omega) w u hαu
        let S := {z, w, u} ∪ (α.mapVars (Equiv.swap w u)).allVars ∪ (α.subst w u).allVars
        refine ⟨.exElim S (.hyp List.mem_cons_self) fun v hv ↦ ?_,
          .exElim S (.hyp List.mem_cons_self) fun v hv ↦ ?_⟩
        · have hv_not1 : v ∉ insert z (α.mapVars (Equiv.swap w u)).allVars := by
            intro hm; apply hv
            simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | hm <;> simp [*]
          have hv_not2 : v ∉ insert z (α.subst w u).allVars := by
            intro hm; apply hv
            simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | hm <;> simp [*]
          have h1 := (ih (α.mapVars (Equiv.swap w u)) (by rw [Formula.size_mapVars]; omega)
            z v hv_not1).2
          have h2 := h_ih.1.mapVarsEquiv (Equiv.swap z v)
          simp only [List.map_cons, List.map_nil] at h2
          have h3 := (ih (α.subst w u) (by rw [Formula.size_subst]; omega) z v hv_not2).1
          have h23 : FinDerives
              [Formula.mapVars (Equiv.swap z v) (Formula.mapVars (Equiv.swap w u) α),
                Formula.subst z v (Formula.mapVars (Equiv.swap w u) α)]
              (Formula.subst z v (Formula.subst w u α)) :=
            (h2.cut (finDerives_weaken_cons h3)).weaken fun _ hφ ↦
              List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hφ))
          exact .exIntro (finDerives_weaken_cons (h1.cut h23))
        · have hv_not1 : v ∉ insert z (α.subst w u).allVars := by
            intro hm; apply hv
            simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | hm <;> simp [*]
          have hv_not2 : v ∉ insert z (α.mapVars (Equiv.swap w u)).allVars := by
            intro hm; apply hv
            simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | hm <;> simp [*]
          have h1 := (ih (α.subst w u) (by rw [Formula.size_subst]; omega) z v hv_not1).2
          have h2 := h_ih.2.mapVarsEquiv (Equiv.swap z v)
          simp only [List.map_cons, List.map_nil] at h2
          have h3 := (ih (α.mapVars (Equiv.swap w u)) (by rw [Formula.size_mapVars]; omega)
            z v hv_not2).1
          have h23 : FinDerives [Formula.mapVars (Equiv.swap z v) (Formula.subst w u α),
              Formula.subst z v (Formula.subst w u α)]
              (Formula.subst z v (Formula.mapVars (Equiv.swap w u) α)) :=
            (h2.cut (finDerives_weaken_cons h3)).weaken fun _ hφ ↦
              List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hφ))
          exact .exIntro (finDerives_weaken_cons (h1.cut h23))
/-- Bound-variable renaming for universal quantification (`∀ w₁ ψ ⊢ ∀ w₂ ψ[swap w₁ w₂]`). -/
theorem finDerives_all_swap {Rel : ℕ+ → Type u} {Var : Type*}
    [DecidableEq Var] [Infinite Var] {Δ : List (Formula Rel Var)}
    (w₁ w₂ : Var) (ψ : Formula Rel Var) (hw₂ : w₂ ∉ ψ.allVars) :
    FinDerives (Formula.all w₁ ψ :: Δ) (Formula.all w₂ (ψ.mapVars (Equiv.swap w₁ w₂))) := by
  by_cases hw₁₂ : w₁ = w₂
  · subst hw₁₂
    rw [Equiv.swap_self, Equiv.coe_refl, Formula.mapVars_id]; exact .hyp List.mem_cons_self
  · have h := (finDerives_mapVars_swap_iff_subst (Formula.all w₁ ψ).size (Formula.all w₁ ψ)
      le_rfl w₁ w₂ (by simp [Ne.symm hw₁₂, hw₂])).2
    simp only [Formula.mapVars_all, Equiv.swap_apply_left, Formula.subst, ↓reduceIte] at h
    exact finDerives_weaken_cons h
/-- Bound-variable renaming for existential quantification (`∃ w₂ ψ[swap w₁ w₂] ⊢ ∃ w₁ ψ`). -/
theorem finDerives_ex_swap {Rel : ℕ+ → Type u} {Var : Type*}
    [DecidableEq Var] [Infinite Var] {Δ : List (Formula Rel Var)}
    (w₁ w₂ : Var) (ψ : Formula Rel Var) (hw₂ : w₂ ∉ ψ.allVars) :
    FinDerives (Formula.ex w₂ (ψ.mapVars (Equiv.swap w₁ w₂)) :: Δ) (Formula.ex w₁ ψ) := by
  by_cases hw₁₂ : w₁ = w₂
  · subst hw₁₂
    rw [Equiv.swap_self, Equiv.coe_refl, Formula.mapVars_id]; exact .hyp List.mem_cons_self
  · have h := (finDerives_mapVars_swap_iff_subst (Formula.ex w₁ ψ).size (Formula.ex w₁ ψ)
      le_rfl w₁ w₂ (by simp [Ne.symm hw₁₂, hw₂])).1
    simp only [Formula.mapVars_ex, Equiv.swap_apply_left, Formula.subst, ↓reduceIte] at h
    exact finDerives_weaken_cons h
private lemma allVars_subset_foldr_allVars {Rel : ℕ+ → Type u} {Var : Type*}
    [DecidableEq Var] (L : List (Formula Rel Var)) {φ : Formula Rel Var} (hφ : φ ∈ L) :
    φ.allVars ⊆ L.foldr (fun χ acc ↦ χ.allVars ∪ acc) ∅ := by
  induction L with
  | nil => simp at hφ
  | cons χ L₀ ih =>
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact Finset.subset_union_left
    · exact (ih hφ').trans Finset.subset_union_right
private lemma finDerives_all_congr {Rel : ℕ+ → Type u} {Var : Type*}
    [DecidableEq Var] [Infinite Var] {Δ : List (Formula Rel Var)}
    (w : Var) (hwΔ : ∀ φ ∈ Δ, w ∉ φ.allVars) {A B : Formula Rel Var} (h : FinDerives (A :: Δ) B) :
    FinDerives (Formula.all w A :: Δ) (Formula.all w B) := by
  let F_Δ := Δ.foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅
  refine .allIntro ({w} ∪ A.allVars ∪ B.allVars ∪ F_Δ) fun u hu ↦ ?_
  have huA : u ∉ insert w A.allVars := fun hm ↦ hu (by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hm ⊢; tauto)
  have huB : u ∉ insert w B.allVars := fun hm ↦ hu (by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hm ⊢; tauto)
  have hΔ_swap : Δ.map (·.mapVars (Equiv.swap w u)) = Δ := by
    refine (List.map_congr_left fun φ hφ ↦ ?_).trans (List.map_id Δ)
    refine (formula_mapVars_congr fun v hv ↦ ?_).trans (Formula.mapVars_id φ)
    exact Equiv.swap_apply_of_ne_of_ne (fun heq ↦ hwΔ φ hφ (heq ▸ hv))
      (fun heq ↦ hu (by simp [F_Δ, heq ▸ allVars_subset_foldr_allVars Δ hφ hv]))
  have hmap := h.mapVarsEquiv (Equiv.swap w u)
  simp only [List.map_cons, hΔ_swap] at hmap
  have hA := (finDerives_mapVars_swap_iff_subst A.size A le_rfl w u huA).2
  have hB := (finDerives_mapVars_swap_iff_subst B.size B le_rfl w u huB).1
  have hstep1 : FinDerives (Formula.all w A :: Δ) (A.subst w u) :=
    .allElim (.hyp List.mem_cons_self)
  have hstep2 : FinDerives (A.mapVars (Equiv.swap w u) :: A.subst w u :: Formula.all w A :: Δ)
      (B.subst w u) := (hmap.cut (finDerives_weaken_cons hB)).weaken fun φ hφ ↦ by
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ'))
  exact hstep1.cut ((finDerives_weaken_cons hA).cut hstep2)

private lemma finDerives_ex_congr {Rel : ℕ+ → Type u} {Var : Type*}
    [DecidableEq Var] [Infinite Var] {Δ : List (Formula Rel Var)}
    (w : Var) (hwΔ : ∀ φ ∈ Δ, w ∉ φ.allVars) {A B : Formula Rel Var} (h : FinDerives (A :: Δ) B) :
    FinDerives (Formula.ex w A :: Δ) (Formula.ex w B) := by
  let F_Δ := Δ.foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅
  refine .exElim ({w} ∪ A.allVars ∪ B.allVars ∪ F_Δ) (.hyp List.mem_cons_self) fun u hu ↦ ?_
  have huA : u ∉ insert w A.allVars := fun hm ↦ hu (by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hm ⊢; tauto)
  have huB : u ∉ insert w B.allVars := fun hm ↦ hu (by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hm ⊢; tauto)
  have hΔ_swap : Δ.map (·.mapVars (Equiv.swap w u)) = Δ := by
    refine (List.map_congr_left fun φ hφ ↦ ?_).trans (List.map_id Δ)
    refine (formula_mapVars_congr fun v hv ↦ ?_).trans (Formula.mapVars_id φ)
    exact Equiv.swap_apply_of_ne_of_ne (fun heq ↦ hwΔ φ hφ (heq ▸ hv))
      (fun heq ↦ hu (by simp [F_Δ, heq ▸ allVars_subset_foldr_allVars Δ hφ hv]))
  have hmap := h.mapVarsEquiv (Equiv.swap w u)
  simp only [List.map_cons, hΔ_swap] at hmap
  have hA := (finDerives_mapVars_swap_iff_subst A.size A le_rfl w u huA).2
  have hB := (finDerives_mapVars_swap_iff_subst B.size B le_rfl w u huB).1
  have hA' : FinDerives (A.subst w u :: Formula.ex w A :: Δ) (A.mapVars (Equiv.swap w u)) :=
    hA.weaken fun φ hφ ↦ (List.mem_singleton.mp hφ) ▸ List.mem_cons_self
  have hmid : FinDerives (A.mapVars (Equiv.swap w u) :: A.subst w u :: Formula.ex w A :: Δ)
      (B.subst w u) := (hmap.cut (finDerives_weaken_cons hB)).weaken fun φ hφ ↦ by
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ'))
  exact .exIntro (hA'.cut hmid)
private lemma exists_injOn_extend_finset {Var₁ : Type*} {Var₂ : Type*} [Infinite Var₂]
    (f : Var₁ → Var₂) (F F' : Finset Var₁) (hinj : Set.InjOn f ↑F) :
    ∃ g : Var₁ → Var₂, (∀ v ∈ F, g v = f v) ∧ Set.InjOn g ↑F' := by
  classical
  have hsub : F' ⊆ F ∪ (F' \ F) := fun v hv ↦ by by_cases h : v ∈ F <;> simp [h, hv]
  suffices hmain : ∀ S : Finset Var₁, ∃ g : Var₁ → Var₂,
      (∀ v ∈ F, g v = f v) ∧ Set.InjOn g ↑(F ∪ S) by
    rcases hmain (F' \ F) with ⟨g, hg_eq, hg_inj⟩
    exact ⟨g, hg_eq, hg_inj.mono (Finset.coe_subset.mpr hsub)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨f, fun _ _ ↦ rfl, by simpa using hinj⟩
  | @insert a S ha ih =>
    rcases ih with ⟨g, hg_eq, hg_inj⟩
    by_cases haF : a ∈ F
    · have heq : F ∪ insert a S = F ∪ S := by
        ext v; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (hv | rfl | hv)
          · exact Or.inl hv
          · exact Or.inl haF
          · exact Or.inr hv
        · rintro (hv | hv)
          · exact Or.inl hv
          · exact Or.inr (Or.inr hv)
      exact ⟨g, hg_eq, heq ▸ hg_inj⟩
    · let y := freshVar ((F ∪ S).image g)
      have hy : y ∉ (F ∪ S).image g := freshVar_notMem _
      refine ⟨Function.update g a y, fun v hv ↦ ?_, fun x hx z hz hxz ↦ ?_⟩
      · have hva : v ≠ a := fun h ↦ haF (h ▸ hv)
        simp [hva, hg_eq v hv]
      · have heq : (↑(F ∪ insert a S) : Set Var₁) = insert a ↑(F ∪ S) := by
          ext v; simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Set.mem_insert_iff]
          constructor
          · rintro (hv | rfl | hv)
            · exact Or.inr (Or.inl hv)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hv)
          · rintro (rfl | hv | hv)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl hv
            · exact Or.inr (Or.inr hv)
        rw [heq, Set.mem_insert_iff] at hx hz
        by_cases hxa : x = a <;> by_cases hza : z = a
        · exact hxa.trans hza.symm
        · subst hxa
          rw [Function.update_self, Function.update_of_ne hza] at hxz
          exact absurd (hxz ▸ Finset.mem_image_of_mem g (hz.resolve_left hza)) hy
        · subst hza
          rw [Function.update_of_ne hxa, Function.update_self] at hxz
          exact absurd (hxz.symm ▸ Finset.mem_image_of_mem g (hx.resolve_left hxa)) hy
        · rw [Function.update_of_ne hxa, Function.update_of_ne hza] at hxz
          exact hg_inj (hx.resolve_left hxa) (hz.resolve_left hza) hxz

private lemma finDerives_subst_mapVars_of_injOn {Rel : ℕ+ → Type u} {Var₁ : Type*} {Var₂ : Type*}
    [DecidableEq Var₁] [Infinite Var₁] [DecidableEq Var₂] [Infinite Var₂]
    {Δ : List (Formula Rel Var₂)} (f : Var₁ → Var₂) (x y : Var₁) (α : Formula Rel Var₁)
    (hinj : Set.InjOn f ↑(insert x (insert y (α.allVars ∪ (α.subst x y).allVars)))) :
    FinDerives (((α.subst x y).mapVars f) :: Δ) ((α.mapVars f).subst (f x) (f y)) ∧
    FinDerives (((α.mapVars f).subst (f x) (f y)) :: Δ) ((α.subst x y).mapVars f) := by
  induction α using Formula.subst.induct (Rel := Rel) x y generalizing f Δ with
  | case1 =>
    simp only [Formula.subst_bot, Formula.mapVars_bot]
    exact ⟨.hyp List.mem_cons_self, .hyp List.mem_cons_self⟩
  | case2 n r args =>
    have heq : ((Formula.rel n r args).subst x y).mapVars f =
        ((Formula.rel n r args).mapVars f).subst (f x) (f y) := by
      simp only [Formula.subst_rel, Formula.mapVars_rel]
      congr 1; funext i
      by_cases hix : args i = x
      · simp [hix]
      · have hne : f (args i) ≠ f x := fun h ↦ hix (hinj (by simp) (by simp) h)
        simp [hix, hne]
    rw [heq]
    exact ⟨.hyp List.mem_cons_self, .hyp List.mem_cons_self⟩
  | case3 α β ih₁ ih₂ =>
    simp only [Formula.subst_and, Formula.allVars_and, Formula.mapVars_and] at hinj ⊢
    have h₁ := ih₁ f (hinj.mono (by intro v hv; simp at hv ⊢; tauto)) (Δ := [])
    have h₂ := ih₂ f (hinj.mono (by intro v hv; simp at hv ⊢; tauto)) (Δ := [])
    exact ⟨.andIntro
      ((FinDerives.andElimLeft (.hyp List.mem_cons_self)).cut
        (finDerives_weaken_cons (Rel := Rel) h₁.1))
      ((FinDerives.andElimRight (.hyp List.mem_cons_self)).cut
        (finDerives_weaken_cons (Rel := Rel) h₂.1)),
      .andIntro
      ((FinDerives.andElimLeft (.hyp List.mem_cons_self)).cut
        (finDerives_weaken_cons (Rel := Rel) h₁.2))
      ((FinDerives.andElimRight (.hyp List.mem_cons_self)).cut
        (finDerives_weaken_cons (Rel := Rel) h₂.2))⟩
  | case4 α β ih₁ ih₂ =>
    simp only [Formula.subst_or, Formula.allVars_or, Formula.mapVars_or] at hinj ⊢
    have h₁ := ih₁ f (hinj.mono (by intro v hv; simp at hv ⊢; tauto)) (Δ := Δ)
    have h₂ := ih₂ f (hinj.mono (by intro v hv; simp at hv ⊢; tauto)) (Δ := Δ)
    exact ⟨.orElim (.hyp List.mem_cons_self)
      (.orIntroLeft (h₁.1.weaken fun φ hφ ↦ by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ')))
      (.orIntroRight (h₂.1.weaken fun φ hφ ↦ by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ'))),
      .orElim (.hyp List.mem_cons_self)
      (.orIntroLeft (h₁.2.weaken fun φ hφ ↦ by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ')))
      (.orIntroRight (h₂.2.weaken fun φ hφ ↦ by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ')))⟩
  | case5 α ih =>
    simp only [Formula.subst_neg, Formula.allVars_neg, Formula.mapVars_neg] at hinj ⊢
    have h := ih f hinj (Δ := Δ)
    exact ⟨.negIntro (.negElim (h.2.weaken fun φ hφ ↦ by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ'))
      (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))),
      .negIntro (.negElim (h.1.weaken fun φ hφ ↦ by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ'))
      (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  | case6 α ih =>
    simp only [Formula.subst_dualNeg, Formula.allVars_dualNeg, Formula.mapVars_dualNeg] at hinj ⊢
    have h := ih f hinj (Δ := [])
    have hd1 : Derives {((α.subst x y).mapVars f)} ((α.mapVars f).subst (f x) (f y)) :=
      ⟨[_], ⟨fun _ hm ↦ (List.mem_singleton.mp hm) ▸ Set.mem_singleton _, h.1⟩⟩
    have hd2 : Derives {((α.mapVars f).subst (f x) (f y))} ((α.subst x y).mapVars f) :=
      ⟨[_], ⟨fun _ hm ↦ (List.mem_singleton.mp hm) ▸ Set.mem_singleton _, h.2⟩⟩
    have hdn := prop_SD_ii ⟨hd1, hd2⟩
    rcases hdn.1 with ⟨Δ₁, hΔ₁, fd₁⟩
    rcases hdn.2 with ⟨Δ₂, hΔ₂, fd₂⟩
    exact ⟨fd₁.weaken fun φ hφ ↦ by
        have hm := Set.mem_singleton_iff.mp (hΔ₁ φ hφ); subst hm; exact List.mem_cons_self,
      fd₂.weaken fun φ hφ ↦ by
        have hm := Set.mem_singleton_iff.mp (hΔ₂ φ hφ); subst hm; exact List.mem_cons_self⟩
  | case7 α =>
    simp only [Formula.subst, Formula.mapVars_all, ↓reduceIte]
    exact ⟨.hyp List.mem_cons_self, .hyp List.mem_cons_self⟩
  | case8 z α hz hxy _ ih =>
    have hinj' : Set.InjOn f ↑(insert x (insert y (insert z α.allVars ∪
        (Formula.all (freshVar ({x, y} ∪ α.allVars))
          ((α.mapVars (varVariant id z (freshVar ({x, y} ∪ α.allVars)))).subst
            x y)).allVars))) := by
      simpa only [Formula.subst, ite_eq_right hz, ite_eq_left hxy, Formula.allVars_all]
        using hinj
    have hfz : f z ≠ f x := fun heq ↦ hz (hinj' (by simp) (by simp) heq)
    have hfxy : f z = f y ∧ f x ∈ (α.mapVars f).freeVars :=
      ⟨congrArg f hxy.1, formula_mem_freeVars_mapVars_of_injOn α x hxy.2
        (hinj'.mono (by intro v hv; simp at hv ⊢; tauto))⟩
    simp only [Formula.subst, Formula.mapVars_all, ite_eq_right hz, ite_eq_left hxy,
      ite_eq_right hfz, ite_eq_left hfxy]
    set w₁ := freshVar ({x, y} ∪ α.allVars)
    set w₂ := freshVar ({f x, f y} ∪ (α.mapVars f).allVars)
    have hw₁ : w₁ ∉ ({x, y} ∪ α.allVars) := freshVar_notMem _
    have hw₂ : w₂ ∉ ({f x, f y} ∪ (α.mapVars f).allVars) := freshVar_notMem _
    have hw₁α : w₁ ∉ α.allVars := fun hm ↦ hw₁ (by simp [hm])
    set body := (α.mapVars (varVariant id z w₁)).subst x y
    have hw₁_in : w₁ ∈ insert x (insert y (insert z α.allVars ∪
        (Formula.all w₁ body).allVars)) := by simp
    let g := Function.update f w₁ w₂
    have hg_eq : ∀ v ∈ α.allVars, g v = f v := fun v hv ↦ by
      have hvw : v ≠ w₁ := fun heq ↦ hw₁α (heq ▸ hv)
      simp [g, hvw]
    have hg_x : g x = f x := by
      have hxw : x ≠ w₁ := fun heq ↦ hw₁ (by simp [heq])
      simp [g, hxw]
    have hg_y : g y = f y := by
      have hyw : y ≠ w₁ := fun heq ↦ hw₁ (by simp [heq])
      simp [g, hyw]
    have hy_map : y ∉ (α.mapVars (varVariant id z w₁)).allVars := by
      intro hm
      rcases Finset.mem_image.mp (formula_allVars_mapVars_subset (varVariant id z w₁) α hm)
        with ⟨u, _, hvu⟩
      by_cases huz : u = z
      · subst huz; simp only [varVariant_self] at hvu; exact hw₁ (by simp [hvu])
      · simp only [varVariant_of_ne _ _ huz, id_eq] at hvu; exact huz (hvu.trans hxy.1.symm)
    have hbody_vars : body.allVars ⊆ insert x (insert y (insert w₁ α.allVars)) := by
      intro v hv
      have hsub := formula_allVars_subst_subset x y _ hy_map hv
      simp only [Finset.mem_insert] at hsub ⊢
      rcases hsub with rfl | rfl | hv'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_image.mp (formula_allVars_mapVars_subset (varVariant id z w₁) α hv')
          with ⟨u, hu, rfl⟩
        by_cases huz : u = z
        · subst huz; simp
        · simp [varVariant_of_ne _ _ huz, hu]
    have hg_inj : Set.InjOn g ↑(insert x (insert y ((α.mapVars (varVariant id z w₁)).allVars ∪
        body.allVars))) := by
      intro a ha b hb hab
      have hsub : ∀ v ∈ insert x (insert y ((α.mapVars (varVariant id z w₁)).allVars ∪
          body.allVars)), v = x ∨ v = y ∨ v = w₁ ∨ v ∈ α.allVars := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | rfl | hv1 | hv2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rcases Finset.mem_image.mp (formula_allVars_mapVars_subset (varVariant id z w₁) α hv1)
            with ⟨u, hu, rfl⟩
          by_cases huz : u = z
          · subst huz; simp
          · simp [varVariant_of_ne _ _ huz, hu]
        · simpa only [Finset.mem_insert] using hbody_vars hv2
      have hsub_a := hsub a (Finset.mem_coe.mp ha)
      have hsub_b := hsub b (Finset.mem_coe.mp hb)
      by_cases haw : a = w₁ <;> by_cases hbw : b = w₁
      · exact haw.trans hbw.symm
      · subst haw
        simp only [g, Function.update_self, Function.update_of_ne hbw] at hab
        exfalso; apply hw₂
        rcases hsub_b with rfl | rfl | rfl | hb'
        · simp [hab]
        · simp [hab]
        · exact absurd rfl hbw
        · rw [hab]; exact Finset.mem_union_right _ (formula_mem_allVars_mapVars f α hb')
      · subst hbw
        simp only [g, Function.update_of_ne haw, Function.update_self] at hab
        exfalso; apply hw₂
        rcases hsub_a with rfl | rfl | rfl | ha'
        · simp [← hab]
        · simp [← hab]
        · exact absurd rfl haw
        · rw [← hab]; exact Finset.mem_union_right _ (formula_mem_allVars_mapVars f α ha')
      · simp only [g, Function.update_of_ne haw, Function.update_of_ne hbw] at hab
        apply hinj'
        · simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
            Finset.mem_coe]
          rcases hsub_a with rfl | rfl | rfl | ha' <;> simp [*]
        · simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
            Finset.mem_coe]
          rcases hsub_b with rfl | rfl | rfl | hb' <;> simp [*]
        · exact hab
    have hmap1 : (α.mapVars (varVariant id z w₁)).mapVars g =
        (α.mapVars f).mapVars (varVariant id (f z) w₂) := by
      rw [Formula.mapVars_comp, Formula.mapVars_comp]
      apply formula_mapVars_congr
      intro v hv
      by_cases hvz : v = z
      · subst hvz; simp [g]
      · have hfv : f v ≠ f z := fun heq ↦ hvz (hinj' (by simp [hv]) (by simp) heq)
        simp [varVariant_of_ne _ _ hvz, varVariant_of_ne _ _ hfv, hg_eq v hv]
    have hbody_g : body.mapVars g = (body.mapVars f).mapVars (Equiv.swap (f w₁) w₂) := by
      rw [Formula.mapVars_comp]
      refine formula_mapVars_congr fun v hv ↦ ?_
      have hsub := hbody_vars hv
      simp only [Finset.mem_insert] at hsub
      by_cases hvw₁ : v = w₁
      · subst hvw₁; simp [g]
      · have hfv_ne1 : f v ≠ f w₁ := fun heq ↦ hvw₁ (hinj'
          (by rcases hsub with rfl | rfl | rfl | hvα <;> simp [*])
          (Finset.mem_coe.mpr hw₁_in) heq)
        have hfv_ne2 : f v ≠ w₂ := fun heq ↦ by
          apply hw₂
          rcases hsub with rfl | rfl | rfl | hvα
          · simp [heq]
          · simp [heq]
          · exact absurd rfl hvw₁
          · rw [← heq]; exact Finset.mem_union_right _ (formula_mem_allVars_mapVars f α hvα)
        simp [g, hvw₁, Equiv.swap_apply_of_ne_of_ne hfv_ne1 hfv_ne2]
    have hswap1 : FinDerives (Formula.all (f w₁) (body.mapVars f) :: Δ)
        (Formula.all w₂ (body.mapVars g)) := by
      by_cases hfw₁_w₂ : f w₁ = w₂
      · have hg_eq_f : body.mapVars g = body.mapVars f := by
          dsimp only [g]; rw [← hfw₁_w₂, Function.update_eq_self]
        rw [hfw₁_w₂, hg_eq_f]
        exact .hyp List.mem_cons_self
      · have hw₂_body : w₂ ∉ (body.mapVars f).allVars := by
          intro hm
          rcases Finset.mem_image.mp (formula_allVars_mapVars_subset f body hm) with ⟨v, hv, hfv⟩
          have hsub := hbody_vars hv
          simp only [Finset.mem_insert] at hsub
          rcases hsub with rfl | rfl | rfl | hvα
          · exact hw₂ (by simp [hfv])
          · exact hw₂ (by simp [hfv])
          · exact hfw₁_w₂ hfv
          · exact hw₂ (Finset.mem_union_right _ (hfv ▸ formula_mem_allVars_mapVars f α hvα))
        have hs := finDerives_all_swap (f w₁) w₂ (body.mapVars f) hw₂_body (Δ := Δ)
        rwa [← hbody_g] at hs
    have hswap2 : FinDerives [Formula.all w₂ (body.mapVars g)]
        (Formula.all (f w₁) (body.mapVars f)) := by
      by_cases hfw₁_w₂ : f w₁ = w₂
      · have hg_eq_f : body.mapVars g = body.mapVars f := by
          dsimp only [g]; rw [← hfw₁_w₂, Function.update_eq_self]
        rw [hfw₁_w₂, hg_eq_f]
        exact .hyp List.mem_cons_self
      · have hw₂_body : w₂ ∉ (body.mapVars f).allVars := by
          intro hm
          rcases Finset.mem_image.mp (formula_allVars_mapVars_subset f body hm) with ⟨v, hv, hfv⟩
          have hsub := hbody_vars hv
          simp only [Finset.mem_insert] at hsub
          rcases hsub with rfl | rfl | rfl | hvα
          · exact hw₂ (by simp [hfv])
          · exact hw₂ (by simp [hfv])
          · exact hfw₁_w₂ hfv
          · exact hw₂ (Finset.mem_union_right _ (hfv ▸ formula_mem_allVars_mapVars f α hvα))
        have hfw₁_body : f w₁ ∉ (body.mapVars g).allVars := by
          rw [hbody_g]
          intro hm
          rcases Finset.mem_image.mp (formula_allVars_mapVars_subset (Equiv.swap (f w₁) w₂)
            (body.mapVars f) hm) with ⟨u, hu, hswap⟩
          by_cases hu1 : u = f w₁
          · subst hu1
            simp only [Equiv.swap_apply_left] at hswap
            exact hw₂_body (hswap ▸ hu)
          · have hu2 : u ≠ w₂ := fun heq ↦ hw₂_body (heq ▸ hu)
            rw [Equiv.swap_apply_of_ne_of_ne hu1 hu2] at hswap
            exact hu1 hswap
        have hback : (body.mapVars g).mapVars (Equiv.swap w₂ (f w₁)) = body.mapVars f := by
          rw [hbody_g, Formula.mapVars_comp, Equiv.swap_comm]
          have hid : (⇑(Equiv.swap (f w₁) w₂) ∘ ⇑(Equiv.swap (f w₁) w₂)) = id := by
            funext v; exact Equiv.swap_apply_self _ _ _
          rw [hid, Formula.mapVars_id]
        have hs := finDerives_all_swap w₂ (f w₁) (body.mapVars g) hfw₁_body (Δ := [])
        rwa [hback] at hs
    have hih := ih g hg_inj (Δ := [])
    rw [hg_x, hg_y, hmap1] at hih
    exact ⟨hswap1.cut (finDerives_weaken_cons (finDerives_all_congr w₂ (by simp) hih.1)),
      finDerives_weaken_cons ((finDerives_all_congr w₂ (by simp) hih.2).cut
        (finDerives_weaken_cons hswap2))⟩
  | case9 z α hz hxy ih =>
    have hinj' : Set.InjOn f ↑(insert x (insert y (insert z α.allVars ∪
        insert z (α.subst x y).allVars))) := by
      simpa only [Formula.subst, ite_eq_right hz, ite_eq_right hxy, Formula.allVars_all] using hinj
    have hfz : f z ≠ f x := fun heq ↦ hz (hinj' (by simp) (by simp) heq)
    have hfxy : ¬(f z = f y ∧ f x ∈ (α.mapVars f).freeVars) := by
      rintro ⟨hfzy, hmem⟩
      rcases Finset.mem_image.mp (Formula.freeVars_mapVars_subset f α hmem) with ⟨u, hu, hfu⟩
      have hux : u = x := hinj' (by simp [Formula.freeVars_subset_allVars _ hu]) (by simp) hfu
      subst hux
      exact hxy ⟨hinj' (by simp) (by simp) hfzy, hu⟩
    simp only [Formula.subst, Formula.mapVars_all, ite_eq_right hz, ite_eq_right hxy,
      ite_eq_right hfz, ite_eq_right hfxy]
    have hih := ih f (hinj'.mono (by intro v hv; simp at hv ⊢; tauto)) (Δ := [])
    exact ⟨finDerives_weaken_cons (finDerives_all_congr (f z) (by simp) hih.1),
      finDerives_weaken_cons (finDerives_all_congr (f z) (by simp) hih.2)⟩
  | case10 α =>
    simp only [Formula.subst, Formula.mapVars_ex, ↓reduceIte]
    exact ⟨.hyp List.mem_cons_self, .hyp List.mem_cons_self⟩
  | case11 z α hz hxy _ ih =>
    have hinj' : Set.InjOn f ↑(insert x (insert y (insert z α.allVars ∪
        (Formula.ex (freshVar ({x, y} ∪ α.allVars))
          ((α.mapVars (varVariant id z (freshVar ({x, y} ∪ α.allVars)))).subst
            x y)).allVars))) := by
      simpa only [Formula.subst, ite_eq_right hz, ite_eq_left hxy, Formula.allVars_ex]
        using hinj
    have hfz : f z ≠ f x := fun heq ↦ hz (hinj' (by simp) (by simp) heq)
    have hfxy : f z = f y ∧ f x ∈ (α.mapVars f).freeVars :=
      ⟨congrArg f hxy.1, formula_mem_freeVars_mapVars_of_injOn α x hxy.2
        (hinj'.mono (by intro v hv; simp at hv ⊢; tauto))⟩
    simp only [Formula.subst, Formula.mapVars_ex, ite_eq_right hz, ite_eq_left hxy,
      ite_eq_right hfz, ite_eq_left hfxy]
    set w₁ := freshVar ({x, y} ∪ α.allVars)
    set w₂ := freshVar ({f x, f y} ∪ (α.mapVars f).allVars)
    have hw₁ : w₁ ∉ ({x, y} ∪ α.allVars) := freshVar_notMem _
    have hw₂ : w₂ ∉ ({f x, f y} ∪ (α.mapVars f).allVars) := freshVar_notMem _
    have hw₁α : w₁ ∉ α.allVars := fun hm ↦ hw₁ (by simp [hm])
    set body := (α.mapVars (varVariant id z w₁)).subst x y
    have hw₁_in : w₁ ∈ insert x (insert y (insert z α.allVars ∪
        (Formula.ex w₁ body).allVars)) := by simp
    let g := Function.update f w₁ w₂
    have hg_eq : ∀ v ∈ α.allVars, g v = f v := fun v hv ↦ by
      have hvw : v ≠ w₁ := fun heq ↦ hw₁α (heq ▸ hv)
      simp [g, hvw]
    have hg_x : g x = f x := by
      have hxw : x ≠ w₁ := fun heq ↦ hw₁ (by simp [heq])
      simp [g, hxw]
    have hg_y : g y = f y := by
      have hyw : y ≠ w₁ := fun heq ↦ hw₁ (by simp [heq])
      simp [g, hyw]
    have hy_map : y ∉ (α.mapVars (varVariant id z w₁)).allVars := by
      intro hm
      rcases Finset.mem_image.mp (formula_allVars_mapVars_subset (varVariant id z w₁) α hm)
        with ⟨u, _, hvu⟩
      by_cases huz : u = z
      · subst huz; simp only [varVariant_self] at hvu; exact hw₁ (by simp [hvu])
      · simp only [varVariant_of_ne _ _ huz, id_eq] at hvu; exact huz (hvu.trans hxy.1.symm)
    have hbody_vars : body.allVars ⊆ insert x (insert y (insert w₁ α.allVars)) := by
      intro v hv
      have hsub := formula_allVars_subst_subset x y _ hy_map hv
      simp only [Finset.mem_insert] at hsub ⊢
      rcases hsub with rfl | rfl | hv'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_image.mp (formula_allVars_mapVars_subset (varVariant id z w₁) α hv')
          with ⟨u, hu, rfl⟩
        by_cases huz : u = z
        · subst huz; simp
        · simp [varVariant_of_ne _ _ huz, hu]
    have hg_inj : Set.InjOn g ↑(insert x (insert y ((α.mapVars (varVariant id z w₁)).allVars ∪
        body.allVars))) := by
      intro a ha b hb hab
      have hsub : ∀ v ∈ insert x (insert y ((α.mapVars (varVariant id z w₁)).allVars ∪
          body.allVars)), v = x ∨ v = y ∨ v = w₁ ∨ v ∈ α.allVars := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | rfl | hv1 | hv2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rcases Finset.mem_image.mp (formula_allVars_mapVars_subset (varVariant id z w₁) α hv1)
            with ⟨u, hu, rfl⟩
          by_cases huz : u = z
          · subst huz; simp
          · simp [varVariant_of_ne _ _ huz, hu]
        · simpa only [Finset.mem_insert] using hbody_vars hv2
      have hsub_a := hsub a (Finset.mem_coe.mp ha)
      have hsub_b := hsub b (Finset.mem_coe.mp hb)
      by_cases haw : a = w₁ <;> by_cases hbw : b = w₁
      · exact haw.trans hbw.symm
      · subst haw
        simp only [g, Function.update_self, Function.update_of_ne hbw] at hab
        exfalso; apply hw₂
        rcases hsub_b with rfl | rfl | rfl | hb'
        · simp [hab]
        · simp [hab]
        · exact absurd rfl hbw
        · rw [hab]; exact Finset.mem_union_right _ (formula_mem_allVars_mapVars f α hb')
      · subst hbw
        simp only [g, Function.update_of_ne haw, Function.update_self] at hab
        exfalso; apply hw₂
        rcases hsub_a with rfl | rfl | rfl | ha'
        · simp [← hab]
        · simp [← hab]
        · exact absurd rfl haw
        · rw [← hab]; exact Finset.mem_union_right _ (formula_mem_allVars_mapVars f α ha')
      · simp only [g, Function.update_of_ne haw, Function.update_of_ne hbw] at hab
        apply hinj'
        · simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
            Finset.mem_coe]
          rcases hsub_a with rfl | rfl | rfl | ha' <;> simp [*]
        · simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
            Finset.mem_coe]
          rcases hsub_b with rfl | rfl | rfl | hb' <;> simp [*]
        · exact hab
    have hmap1 : (α.mapVars (varVariant id z w₁)).mapVars g =
        (α.mapVars f).mapVars (varVariant id (f z) w₂) := by
      rw [Formula.mapVars_comp, Formula.mapVars_comp]
      apply formula_mapVars_congr
      intro v hv
      by_cases hvz : v = z
      · subst hvz; simp [g]
      · have hfv : f v ≠ f z := fun heq ↦ hvz (hinj' (by simp [hv]) (by simp) heq)
        simp [varVariant_of_ne _ _ hvz, varVariant_of_ne _ _ hfv, hg_eq v hv]
    have hbody_g : body.mapVars g = (body.mapVars f).mapVars (Equiv.swap (f w₁) w₂) := by
      rw [Formula.mapVars_comp]
      refine formula_mapVars_congr fun v hv ↦ ?_
      have hsub := hbody_vars hv
      simp only [Finset.mem_insert] at hsub
      by_cases hvw₁ : v = w₁
      · subst hvw₁; simp [g]
      · have hfv_ne1 : f v ≠ f w₁ := fun heq ↦ hvw₁ (hinj'
          (by rcases hsub with rfl | rfl | rfl | hvα <;> simp [*])
          (Finset.mem_coe.mpr hw₁_in) heq)
        have hfv_ne2 : f v ≠ w₂ := fun heq ↦ by
          apply hw₂
          rcases hsub with rfl | rfl | rfl | hvα
          · simp [heq]
          · simp [heq]
          · exact absurd rfl hvw₁
          · rw [← heq]; exact Finset.mem_union_right _ (formula_mem_allVars_mapVars f α hvα)
        simp [g, hvw₁, Equiv.swap_apply_of_ne_of_ne hfv_ne1 hfv_ne2]
    have hswap1 : FinDerives (Formula.ex (f w₁) (body.mapVars f) :: Δ)
        (Formula.ex w₂ (body.mapVars g)) := by
      by_cases hfw₁_w₂ : f w₁ = w₂
      · have hg_eq_f : body.mapVars g = body.mapVars f := by
          dsimp only [g]; rw [← hfw₁_w₂, Function.update_eq_self]
        rw [hfw₁_w₂, hg_eq_f]
        exact .hyp List.mem_cons_self
      · have hw₂_body : w₂ ∉ (body.mapVars f).allVars := by
          intro hm
          rcases Finset.mem_image.mp (formula_allVars_mapVars_subset f body hm) with ⟨v, hv, hfv⟩
          have hsub := hbody_vars hv
          simp only [Finset.mem_insert] at hsub
          rcases hsub with rfl | rfl | rfl | hvα
          · exact hw₂ (by simp [hfv])
          · exact hw₂ (by simp [hfv])
          · exact hfw₁_w₂ hfv
          · exact hw₂ (Finset.mem_union_right _ (hfv ▸ formula_mem_allVars_mapVars f α hvα))
        have hfw₁_body : f w₁ ∉ (body.mapVars g).allVars := by
          rw [hbody_g]
          intro hm
          rcases Finset.mem_image.mp (formula_allVars_mapVars_subset (Equiv.swap (f w₁) w₂)
            (body.mapVars f) hm) with ⟨u, hu, hswap⟩
          by_cases hu1 : u = f w₁
          · subst hu1
            simp only [Equiv.swap_apply_left] at hswap
            exact hw₂_body (hswap ▸ hu)
          · have hu2 : u ≠ w₂ := fun heq ↦ hw₂_body (heq ▸ hu)
            rw [Equiv.swap_apply_of_ne_of_ne hu1 hu2] at hswap
            exact hu1 hswap
        have hback : (body.mapVars g).mapVars (Equiv.swap w₂ (f w₁)) = body.mapVars f := by
          rw [hbody_g, Formula.mapVars_comp, Equiv.swap_comm]
          have hid : (⇑(Equiv.swap (f w₁) w₂) ∘ ⇑(Equiv.swap (f w₁) w₂)) = id := by
            funext v; exact Equiv.swap_apply_self _ _ _
          rw [hid, Formula.mapVars_id]
        have hs := finDerives_ex_swap w₂ (f w₁) (body.mapVars g) hfw₁_body (Δ := Δ)
        rwa [hback] at hs
    have hswap2 : FinDerives [Formula.ex w₂ (body.mapVars g)]
        (Formula.ex (f w₁) (body.mapVars f)) := by
      by_cases hfw₁_w₂ : f w₁ = w₂
      · have hg_eq_f : body.mapVars g = body.mapVars f := by
          dsimp only [g]; rw [← hfw₁_w₂, Function.update_eq_self]
        rw [hfw₁_w₂, hg_eq_f]
        exact .hyp List.mem_cons_self
      · have hw₂_body : w₂ ∉ (body.mapVars f).allVars := by
          intro hm
          rcases Finset.mem_image.mp (formula_allVars_mapVars_subset f body hm) with ⟨v, hv, hfv⟩
          have hsub := hbody_vars hv
          simp only [Finset.mem_insert] at hsub
          rcases hsub with rfl | rfl | rfl | hvα
          · exact hw₂ (by simp [hfv])
          · exact hw₂ (by simp [hfv])
          · exact hfw₁_w₂ hfv
          · exact hw₂ (Finset.mem_union_right _ (hfv ▸ formula_mem_allVars_mapVars f α hvα))
        have hs := finDerives_ex_swap (f w₁) w₂ (body.mapVars f) hw₂_body (Δ := [])
        rwa [← hbody_g] at hs
    have hih := ih g hg_inj (Δ := [])
    rw [hg_x, hg_y, hmap1] at hih
    exact ⟨hswap1.cut (finDerives_weaken_cons (finDerives_ex_congr w₂ (by simp) hih.1)),
      finDerives_weaken_cons ((finDerives_ex_congr w₂ (by simp) hih.2).cut
        (finDerives_weaken_cons hswap2))⟩
  | case12 z α hz hxy ih =>
    have hinj' : Set.InjOn f ↑(insert x (insert y (insert z α.allVars ∪
        insert z (α.subst x y).allVars))) := by
      simpa only [Formula.subst, ite_eq_right hz, ite_eq_right hxy, Formula.allVars_ex] using hinj
    have hfz : f z ≠ f x := fun heq ↦ hz (hinj' (by simp) (by simp) heq)
    have hfxy : ¬(f z = f y ∧ f x ∈ (α.mapVars f).freeVars) := by
      rintro ⟨hfzy, hmem⟩
      rcases Finset.mem_image.mp (Formula.freeVars_mapVars_subset f α hmem) with ⟨u, hu, hfu⟩
      have hux : u = x := hinj' (by simp [Formula.freeVars_subset_allVars _ hu]) (by simp) hfu
      subst hux
      exact hxy ⟨hinj' (by simp) (by simp) hfzy, hu⟩
    simp only [Formula.subst, Formula.mapVars_ex, ite_eq_right hz, ite_eq_right hxy,
      ite_eq_right hfz, ite_eq_right hfxy]
    have hih := ih f (hinj'.mono (by intro v hv; simp at hv ⊢; tauto)) (Δ := [])
    exact ⟨finDerives_weaken_cons (finDerives_ex_congr (f z) (by simp) hih.1),
      finDerives_weaken_cons (finDerives_ex_congr (f z) (by simp) hih.2)⟩

/-- Transport a finite-context `ID_3` derivation along any map `f : Var₁ → Var₂` that is
injective on a finite set covering all variables in the derivation. -/
theorem finDerives_mapVars_of_injOn {Rel : ℕ+ → Type u} {Var₁ : Type*} {Var₂ : Type*}
    [DecidableEq Var₁] [Infinite Var₁] [DecidableEq Var₂] [Infinite Var₂]
    {Δ : List (Formula Rel Var₁)} {α : Formula Rel Var₁} (h : FinDerives Δ α)
    (f : Var₁ → Var₂) (F : Finset Var₁) (hinj : Set.InjOn f ↑F)
    (hαF : α.allVars ⊆ F) (hΔF : ∀ φ ∈ Δ, φ.allVars ⊆ F) :
    FinDerives (Δ.map (·.mapVars f)) (α.mapVars f) := by
  induction h generalizing f F with
  | hyp hm => exact .hyp (List.mem_map_of_mem hm)
  | andIntro _ _ ih₁ ih₂ =>
    exact .andIntro
      (ih₁ f F hinj (fun v hv ↦ hαF (by simp [hv])) hΔF)
      (ih₂ f F hinj (fun v hv ↦ hαF (by simp [hv])) hΔF)
  | @andElimLeft Δ' α' β' _ ih =>
    let F' := F ∪ β'.allVars
    obtain ⟨g, hg_eq, hg_inj⟩ := exists_injOn_extend_finset f F F' hinj
    have hΔ' : Δ'.map (·.mapVars g) = Δ'.map (·.mapVars f) :=
      List.map_congr_left fun φ hφ ↦ formula_mapVars_congr fun v hv ↦ hg_eq v (hΔF φ hφ hv)
    have hα' : α'.mapVars g = α'.mapVars f :=
      formula_mapVars_congr fun v hv ↦ hg_eq v (hαF hv)
    rw [← hΔ', ← hα']
    exact .andElimLeft (ih g F' hg_inj (fun v hv ↦ by
        simp only [Formula.allVars_and, Finset.mem_union] at hv
        rcases hv with hv | hv
        · exact Finset.mem_union_left _ (hαF hv)
        · exact Finset.mem_union_right _ hv)
      fun φ hφ v hv ↦ Finset.mem_union_left _ (hΔF φ hφ hv))
  | @andElimRight Δ' α' β' _ ih =>
    let F' := F ∪ α'.allVars
    obtain ⟨g, hg_eq, hg_inj⟩ := exists_injOn_extend_finset f F F' hinj
    have hΔ' : Δ'.map (·.mapVars g) = Δ'.map (·.mapVars f) :=
      List.map_congr_left fun φ hφ ↦ formula_mapVars_congr fun v hv ↦ hg_eq v (hΔF φ hφ hv)
    have hβ' : β'.mapVars g = β'.mapVars f :=
      formula_mapVars_congr fun v hv ↦ hg_eq v (hαF hv)
    rw [← hΔ', ← hβ']
    exact .andElimRight (ih g F' hg_inj (fun v hv ↦ by
        simp only [Formula.allVars_and, Finset.mem_union] at hv
        rcases hv with hv | hv
        · exact Finset.mem_union_right _ hv
        · exact Finset.mem_union_left _ (hαF hv))
      fun φ hφ v hv ↦ Finset.mem_union_left _ (hΔF φ hφ hv))
  | orIntroLeft _ ih =>
    exact .orIntroLeft (ih f F hinj (fun v hv ↦ hαF (by simp [hv])) hΔF)
  | orIntroRight _ ih =>
    exact .orIntroRight (ih f F hinj (fun v hv ↦ hαF (by simp [hv])) hΔF)
  | @orElim Δ' α' β' γ' _ _ _ ih₁ ih₂ ih₃ =>
    let F' := F ∪ α'.allVars ∪ β'.allVars
    obtain ⟨g, hg_eq, hg_inj⟩ := exists_injOn_extend_finset f F F' hinj
    have hΔ' : Δ'.map (·.mapVars g) = Δ'.map (·.mapVars f) :=
      List.map_congr_left fun φ hφ ↦ formula_mapVars_congr fun v hv ↦ hg_eq v (hΔF φ hφ hv)
    have hγ' : γ'.mapVars g = γ'.mapVars f :=
      formula_mapVars_congr fun v hv ↦ hg_eq v (hαF hv)
    rw [← hΔ', ← hγ']
    refine .orElim
      (ih₁ g F' hg_inj (fun v hv ↦ by
          simp only [Formula.allVars_or, Finset.mem_union] at hv
          rcases hv with hv | hv
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
          · exact Finset.mem_union_right _ hv)
        fun φ hφ v hv ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (hΔF φ hφ hv)))
      (ih₂ g F' hg_inj (fun v hv ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (hαF hv)))
        fun φ hφ v hv ↦ ?_)
      (ih₃ g F' hg_inj (fun v hv ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (hαF hv)))
        fun φ hφ v hv ↦ ?_)
    · rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hΔF φ hφ' hv))
    · rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact Finset.mem_union_right _ hv
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hΔF φ hφ' hv))
  | negIntro _ ih =>
    refine .negIntro (ih f F hinj (by simp) fun φ hφ v hv ↦ ?_)
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact hαF hv
    · exact hΔF φ hφ' hv
  | @negElim Δ' α' _ _ ih₁ ih₂ =>
    let F' := F ∪ α'.allVars
    obtain ⟨g, hg_eq, hg_inj⟩ := exists_injOn_extend_finset f F F' hinj
    have hΔ' : Δ'.map (·.mapVars g) = Δ'.map (·.mapVars f) :=
      List.map_congr_left fun φ hφ ↦ formula_mapVars_congr fun v hv ↦ hg_eq v (hΔF φ hφ hv)
    rw [← hΔ']
    exact .negElim
      (ih₁ g F' hg_inj (fun v hv ↦ Finset.mem_union_right _ hv)
        fun φ hφ v hv ↦ Finset.mem_union_left _ (hΔF φ hφ hv))
      (ih₂ g F' hg_inj (fun v hv ↦ Finset.mem_union_right _ hv)
        fun φ hφ v hv ↦ Finset.mem_union_left _ (hΔF φ hφ hv))
  | easq _ ih => exact .easq (ih f F hinj (by simp) hΔF)
  | dualNegIntro => exact .dualNegIntro
  | @dualNegElim Δ' α' β' _ _ ih ih₀ =>
    let F' := F ∪ α'.allVars
    obtain ⟨g, hg_eq, hg_inj⟩ := exists_injOn_extend_finset f F F' hinj
    have hΔ' : Δ'.map (·.mapVars g) = Δ'.map (·.mapVars f) :=
      List.map_congr_left fun φ hφ ↦ formula_mapVars_congr fun v hv ↦ hg_eq v (hΔF φ hφ hv)
    have hβ' : β'.mapVars g = β'.mapVars f :=
      formula_mapVars_congr fun v hv ↦ hg_eq v (hαF hv)
    rw [← hΔ', ← hβ']
    refine .dualNegElim
      (ih g F' hg_inj (fun v hv ↦ Finset.mem_union_right _ hv)
        fun φ hφ v hv ↦ Finset.mem_union_left _ (hΔF φ hφ hv)) ?_
    have h₀' := ih₀ g F' hg_inj (fun v hv ↦ by
        simp only [Formula.allVars_or, Finset.mem_union] at hv
        rcases hv with hv | hv
        · exact Finset.mem_union_right _ hv
        · exact Finset.mem_union_left _ (hαF hv)) (fun _ h ↦ nomatch h)
    simpa only [List.map_nil, Formula.mapVars_or] using h₀'
  | stone => exact .stone
  | @coStone Δ' α' _ _ ih₁ ih₂ =>
    let F' := F ∪ α'.allVars
    obtain ⟨g, hg_eq, hg_inj⟩ := exists_injOn_extend_finset f F F' hinj
    have hΔ' : Δ'.map (·.mapVars g) = Δ'.map (·.mapVars f) :=
      List.map_congr_left fun φ hφ ↦ formula_mapVars_congr fun v hv ↦ hg_eq v (hΔF φ hφ hv)
    rw [← hΔ']
    exact .coStone
      (ih₁ g F' hg_inj (fun v hv ↦ Finset.mem_union_right _ hv)
        fun φ hφ v hv ↦ Finset.mem_union_left _ (hΔF φ hφ hv))
      (ih₂ g F' hg_inj (fun v hv ↦ Finset.mem_union_right _ hv)
        fun φ hφ v hv ↦ Finset.mem_union_left _ (hΔF φ hφ hv))
  | @reg Δ' α' β' _ _ ih₁ ih₂ =>
    let F' := F ∪ α'.allVars
    obtain ⟨g, hg_eq, hg_inj⟩ := exists_injOn_extend_finset f F F' hinj
    have hΔ' : Δ'.map (·.mapVars g) = Δ'.map (·.mapVars f) :=
      List.map_congr_left fun φ hφ ↦ formula_mapVars_congr fun v hv ↦ hg_eq v (hΔF φ hφ hv)
    have hβ' : (β'.or β'.neg).mapVars g = (β'.or β'.neg).mapVars f :=
      formula_mapVars_congr fun v hv ↦ hg_eq v (hαF hv)
    rw [← hΔ', ← hβ']
    exact .reg
      (ih₁ g F' hg_inj (fun v hv ↦ Finset.mem_union_right _ hv)
        fun φ hφ v hv ↦ Finset.mem_union_left _ (hΔF φ hφ hv))
      (ih₂ g F' hg_inj (fun v hv ↦ Finset.mem_union_right _ hv)
        fun φ hφ v hv ↦ Finset.mem_union_left _ (hΔF φ hφ hv))
  | @allIntro Δ' x α' S _ ih =>
    let S' : Finset Var₂ := F.image f
    refine .allIntro S' fun y' hy' ↦ ?_
    let y := freshVar (S ∪ F)
    have hy : y ∉ S ∪ F := freshVar_notMem _
    have hyS : y ∉ S := fun hm ↦ hy (Finset.mem_union_left _ hm)
    have hyF : y ∉ F := fun hm ↦ hy (Finset.mem_union_right _ hm)
    let g := Function.update f y y'
    have hg_inj : Set.InjOn g ↑(insert y F) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      by_cases hay : a = y <;> by_cases hby : b = y
      · exact hay.trans hby.symm
      · subst hay
        simp only [g, Function.update_self, Function.update_of_ne hby] at hab
        exact absurd (hab ▸ Finset.mem_image_of_mem f (hb.resolve_left hby)) hy'
      · subst hby
        simp only [g, Function.update_of_ne hay, Function.update_self] at hab
        exact absurd (hab.symm ▸ Finset.mem_image_of_mem f (ha.resolve_left hay)) hy'
      · simp only [g, Function.update_of_ne hay, Function.update_of_ne hby] at hab
        exact hinj (ha.resolve_left hay) (hb.resolve_left hby) hab
    have hΔ' : Δ'.map (·.mapVars g) = Δ'.map (·.mapVars f) := by
      refine List.map_congr_left fun φ hφ ↦ formula_mapVars_congr fun v hv ↦ ?_
      have hvy : v ≠ y := fun heq ↦ hyF (heq ▸ hΔF φ hφ hv)
      simp [g, hvy]
    have hα_sub : (α'.subst x y).allVars ⊆ insert y F := by
      intro v hv
      have hsub := formula_allVars_subst_subset x y α' (fun hm ↦ hyF (hαF (by simp [hm]))) hv
      simp only [Finset.mem_insert] at hsub ⊢
      rcases hsub with rfl | rfl | hvα
      · exact Or.inr (hαF (by simp))
      · exact Or.inl rfl
      · exact Or.inr (hαF (by simp [hvα]))
    have hstep := ih y hyS g (insert y F) hg_inj hα_sub
      fun φ hφ v hv ↦ Finset.mem_insert_of_mem (hΔF φ hφ hv)
    rw [hΔ'] at hstep
    have hgx : g x = f x := by
      have hxy : x ≠ y := fun heq ↦ hyF (heq ▸ hαF (by simp))
      simp [g, hxy]
    have hgy : g y = y' := Function.update_self _ _ _
    have hα_eq : α'.mapVars g = α'.mapVars f := by
      refine formula_mapVars_congr fun v hv ↦ ?_
      have hvy : v ≠ y := fun heq ↦ hyF (heq ▸ hαF (by simp [hv]))
      simp [g, hvy]
    have hmap_sub := (finDerives_subst_mapVars_of_injOn g x y α' (hg_inj.mono (by
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
        Finset.mem_coe] at hv ⊢
      rcases hv with rfl | rfl | hvα | hvsub
      · exact Or.inr (hαF (by simp))
      · exact Or.inl rfl
      · exact Or.inr (hαF (by simp [hvα]))
      · simpa only [Finset.mem_insert] using hα_sub hvsub)) (Δ := [])).1
    rw [hgx, hgy, hα_eq] at hmap_sub
    exact hstep.cut (finDerives_weaken_cons (Rel := Rel) hmap_sub)
  | @allElim Δ' x y α' _ ih =>
    let F' := F ∪ α'.allVars ∪ (α'.subst x y).allVars ∪ {x, y}
    obtain ⟨g, hg_eq, hg_inj⟩ := exists_injOn_extend_finset f F F' hinj
    have hΔ' : Δ'.map (·.mapVars g) = Δ'.map (·.mapVars f) :=
      List.map_congr_left fun φ hφ ↦ formula_mapVars_congr fun v hv ↦ hg_eq v (hΔF φ hφ hv)
    have hsub_eq : (α'.subst x y).mapVars g = (α'.subst x y).mapVars f :=
      formula_mapVars_congr fun v hv ↦ hg_eq v (hαF hv)
    rw [← hΔ', ← hsub_eq]
    have hstep := ih g F' hg_inj (fun v hv ↦ by
        simp only [Formula.allVars_all, Finset.mem_insert] at hv
        rcases hv with rfl | hv
        · simp [F']
        · simp [F', hv])
      fun φ hφ v hv ↦ by simp [F', hΔF φ hφ hv]
    have hmap_sub := (finDerives_subst_mapVars_of_injOn g x y α' (hg_inj.mono (by
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
        Finset.mem_coe] at hv ⊢
      rcases hv with rfl | rfl | hvα | hvsub <;> simp [F', *])) (Δ := [])).2
    exact (FinDerives.allElim (y := g y) hstep).cut (finDerives_weaken_cons hmap_sub)
  | @exIntro Δ' x y α' _ ih =>
    let F' := F ∪ α'.allVars ∪ (α'.subst x y).allVars ∪ {x, y}
    obtain ⟨g, hg_eq, hg_inj⟩ := exists_injOn_extend_finset f F F' hinj
    have hΔ' : Δ'.map (·.mapVars g) = Δ'.map (·.mapVars f) :=
      List.map_congr_left fun φ hφ ↦ formula_mapVars_congr fun v hv ↦ hg_eq v (hΔF φ hφ hv)
    have hex_eq : (Formula.ex x α').mapVars g = (Formula.ex x α').mapVars f :=
      formula_mapVars_congr fun v hv ↦ hg_eq v (hαF hv)
    rw [← hΔ', ← hex_eq]
    have hstep := ih g F' hg_inj (fun v hv ↦ by simp [F', hv])
      fun φ hφ v hv ↦ by simp [F', hΔF φ hφ hv]
    have hmap_sub := (finDerives_subst_mapVars_of_injOn g x y α' (hg_inj.mono (by
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
        Finset.mem_coe] at hv ⊢
      rcases hv with rfl | rfl | hvα | hvsub <;> simp [F', *])) (Δ := [])).1
    exact .exIntro (hstep.cut (finDerives_weaken_cons hmap_sub))
  | @exElim Δ' x α' γ' S _ _ ih₁ ih₂ =>
    let F' := F ∪ α'.allVars ∪ {x}
    obtain ⟨g, hg_eq, hg_inj⟩ := exists_injOn_extend_finset f F F' hinj
    have hΔ' : Δ'.map (·.mapVars g) = Δ'.map (·.mapVars f) :=
      List.map_congr_left fun φ hφ ↦ formula_mapVars_congr fun v hv ↦ hg_eq v (hΔF φ hφ hv)
    have hγ' : γ'.mapVars g = γ'.mapVars f :=
      formula_mapVars_congr fun v hv ↦ hg_eq v (hαF hv)
    rw [← hΔ', ← hγ']
    let S' : Finset Var₂ := F'.image g
    refine .exElim S' (ih₁ g F' hg_inj (fun v hv ↦ by
        simp only [Formula.allVars_ex, Finset.mem_insert] at hv
        rcases hv with rfl | hv
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv))
      fun φ hφ v hv ↦
        Finset.mem_union_left _ (Finset.mem_union_left _ (hΔF φ hφ hv))) fun y' hy' ↦ ?_
    let y := freshVar (S ∪ F')
    have hy : y ∉ S ∪ F' := freshVar_notMem _
    have hyS : y ∉ S := fun hm ↦ hy (Finset.mem_union_left _ hm)
    have hyF' : y ∉ F' := fun hm ↦ hy (Finset.mem_union_right _ hm)
    let g' := Function.update g y y'
    have hg'_inj : Set.InjOn g' ↑(insert y F') := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      by_cases hay : a = y <;> by_cases hby : b = y
      · exact hay.trans hby.symm
      · subst hay
        simp only [g', Function.update_self, Function.update_of_ne hby] at hab
        exact absurd (hab ▸ Finset.mem_image_of_mem g (hb.resolve_left hby)) hy'
      · subst hby
        simp only [g', Function.update_of_ne hay, Function.update_self] at hab
        exact absurd (hab.symm ▸ Finset.mem_image_of_mem g (ha.resolve_left hay)) hy'
      · simp only [g', Function.update_of_ne hay, Function.update_of_ne hby] at hab
        exact hg_inj (ha.resolve_left hay) (hb.resolve_left hby) hab
    have hΔ'' : Δ'.map (·.mapVars g') = Δ'.map (·.mapVars g) := by
      refine List.map_congr_left fun φ hφ ↦ formula_mapVars_congr fun v hv ↦ ?_
      have hvy : v ≠ y := fun heq ↦ hyF' (heq ▸ Finset.mem_union_left _
        (Finset.mem_union_left _ (hΔF φ hφ hv)))
      simp [g', hvy]
    have hγ'' : γ'.mapVars g' = γ'.mapVars g := by
      refine formula_mapVars_congr fun v hv ↦ ?_
      have hvy : v ≠ y := fun heq ↦ hyF' (heq ▸ Finset.mem_union_left _
        (Finset.mem_union_left _ (hαF hv)))
      simp [g', hvy]
    have hα_sub : (α'.subst x y).allVars ⊆ insert y F' := by
      intro v hv
      have hsub := formula_allVars_subst_subset x y α'
        (fun hm ↦ hyF' (Finset.mem_union_left _ (Finset.mem_union_right _ hm))) hv
      simp only [Finset.mem_insert] at hsub ⊢
      rcases hsub with rfl | rfl | hvα
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ hvα))
    have hstep := ih₂ y hyS g' (insert y F') hg'_inj
      (fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (hαF hv))))
      fun φ hφ v hv ↦ by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact hα_sub hv
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_union_left _ (hΔF φ hφ' hv)))
    simp only [List.map_cons, hΔ'', hγ''] at hstep
    have hg'x : g' x = g x := by
      have hxy : x ≠ y := fun heq ↦ hyF' (heq ▸ Finset.mem_union_right _
        (Finset.mem_singleton_self _))
      simp [g', hxy]
    have hg'y : g' y = y' := Function.update_self _ _ _
    have hα_eq : α'.mapVars g' = α'.mapVars g := by
      refine formula_mapVars_congr fun v hv ↦ ?_
      have hvy : v ≠ y := fun heq ↦ hyF' (heq ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hv))
      simp [g', hvy]
    have hmap_sub := (finDerives_subst_mapVars_of_injOn g' x y α' (hg'_inj.mono (by
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
        Finset.mem_coe] at hv ⊢
      rcases hv with rfl | rfl | hvα | hvsub
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ hvα))
      · simpa only [Finset.mem_insert] using hα_sub hvsub)) (Δ := [])).2
    rw [hg'x, hg'y, hα_eq] at hmap_sub
    exact (finDerives_weaken_cons hmap_sub).cut (hstep.weaken fun φ hφ ↦ by
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ'))

/-- Conservative embedding of `ID_3` derivability along any injective variable map `f`. -/
theorem not_derives_mapVars_of_inj {Rel : ℕ+ → Type u} {Var₁ : Type*} {Var₂ : Type*}
    [DecidableEq Var₁] [Infinite Var₁] [DecidableEq Var₂] [Infinite Var₂]
    {f : Var₁ → Var₂} (hf : Function.Injective f)
    {Γ : Set (Formula Rel Var₁)} {α : Formula Rel Var₁} (h : ¬ Derives Γ α) :
    ¬ Derives ((·.mapVars f) '' Γ) (α.mapVars f) := by
  rintro ⟨Δ', hΔ', hd'⟩
  have hex : ∀ ψ ∈ Δ', ∃ φ ∈ Γ, φ.mapVars f = ψ := by
    intro ψ hψ
    rcases hΔ' ψ hψ with ⟨φ, hφ, rfl⟩
    exact ⟨φ, hφ, rfl⟩
  choose f_pre hf_mem hf_eq using hex
  let Δ : List (Formula Rel Var₁) := Δ'.attach.map fun ⟨ψ, hψ⟩ ↦ f_pre ψ hψ
  have hΔ_sub : ∀ φ ∈ Δ, φ ∈ Γ := by
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨⟨ψ, hψ⟩, _, rfl⟩
    exact hf_mem ψ hψ
  have hΔ_map : Δ.map (·.mapVars f) = Δ' := by
    refine List.ext_getElem (by simp [Δ]) fun i hi1 hi2 ↦ ?_
    simp only [Δ, List.getElem_map, List.getElem_attach]
    exact hf_eq _ _
  obtain ⟨v₀⟩ := (inferInstance : Nonempty Var₁)
  classical
  let g : Var₂ → Var₁ := Function.invFun f
  have hgf : ∀ x : Var₁, g (f x) = x := Function.leftInverse_invFun hf
  let F_base : Finset Var₁ := α.allVars ∪ Δ.foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅
  let F : Finset Var₂ := F_base.image f
  have hg_inj : Set.InjOn g ↑F := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, _, rfl⟩
    simp only [hgf] at hab
    rw [hab]
  have hαF : (α.mapVars f).allVars ⊆ F :=
    (formula_allVars_mapVars_subset f α).trans (Finset.image_subset_image Finset.subset_union_left)
  have hΔF : ∀ ψ ∈ Δ', ψ.allVars ⊆ F := by
    rw [← hΔ_map]; intro ψ hψ
    rcases List.mem_map.mp hψ with ⟨φ, hφ, rfl⟩
    exact (formula_allVars_mapVars_subset f φ).trans
      (Finset.image_subset_image
        ((allVars_subset_foldr_allVars Δ hφ).trans Finset.subset_union_right))
  have hd_back := finDerives_mapVars_of_injOn hd' g F hg_inj hαF hΔF
  rw [← hΔ_map, List.map_map, Formula.mapVars_comp] at hd_back
  have h_id_comp : g ∘ f = id := funext hgf
  rw [h_id_comp, Formula.mapVars_id] at hd_back
  have hΔ_id : Δ.map ((·.mapVars g) ∘ (·.mapVars f)) = Δ :=
    (List.map_congr_left fun φ _ ↦ by
      simp only [Function.comp_def]
      rw [Formula.mapVars_comp, h_id_comp, Formula.mapVars_id]; rfl).trans
      (List.map_id Δ)
  rw [hΔ_id] at hd_back; exact h ⟨Δ, hΔ_sub, hd_back⟩
end MapVarsInj
end Papers.arxiv_2505_09302
