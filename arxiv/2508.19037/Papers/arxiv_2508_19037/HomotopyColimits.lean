module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Miladinović,
   "$G\mathrm{-CGWH}$ spaces and their (homotopy) colimits", arXiv:2508.19037 (v1),
   https://arxiv.org/abs/2508.19037. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19037.ModelCategories
public import Papers.arxiv_2508_19037.SequentialHomotopy
public import Papers.arxiv_2508_19037.MappingCylinderCofibrations

/-!
# Sequential Homotopy Colimits in `G`-CGWH Spaces (Section 3.3)

This module formalizes Section 3.3 of `arXiv:2508.19037v1` (*"$G\mathrm{-CGWH}$ spaces and their
(homotopy) colimits"*):

1. Projective cofibrancy of a sequential diagram `CX : ℕ ⥤ GCGWHObj.{u, u} G` implies that each
   transition map `CX.map (homOfLE (Nat.le_succ n))` is a standard cofibration of `G`-CGWH spaces,
   hence a closed `G`-inclusion by Proposition 3.4 (`isClosedEmbedding_of_standardGCofibrations`).
2. The forgetful functor `gcgwhForgetToTop G : GCGWHObj.{u, u} G ⥤ TopCat.{u}` preserves colimits
   of sequences of closed `G`-inclusions (`isColimit_gcgwhForgetToTop_mapCocone`), so taking
   `H`-fixed points commutes with sequential colimits of closed `G`-inclusions in
   `GCGWHObj.{u, u} G`.
3. **Proposition 3.10**: for a sequence `X_0 → X_1 → ⋯` of `G`-CGWH spaces
   along closed `G`-inclusions, its colimit in `G`-CGWH spaces computes its homotopy colimit with
   respect to the standard model structure (`isColimit_homotopyColimit_of_isClosedEmbedding`).
4. Projectively cofibrant mapping-space comparison (`hocolim_conjMap_weakEquivalence`), used as
   the cofibrant-diagram base step for Corollary 3.13 in
   `Papers/arxiv_2508_19037/MappingSpaceHocolim.lean`.
5. **Proposition 3.14**: for any sequence `X_0 → X_1 → ⋯` of `G`-CGWH spaces
   and closed subgroup `H ≤ G`, `colim_{n ∈ ℕ} π_k^H(X_n) ≃ π_k^H(hocolim_{n ∈ ℕ} X_n)`
   (`colimitToHocolimEquivariantHomotopyGroupEquiv`), and for `k ≥ 1` the stage maps preserve
   group multiplication (`colimitToHocolimEquivariantHomotopyGroupEquiv_ι_app_mul`).

## Main declarations

- `Papers.arxiv_2508_19037.isClosedEmbedding_step_of_projective_isCofibrant`: projective
  cofibrancy implies closed `G`-inclusion step maps via Proposition 3.4.
- `Papers.arxiv_2508_19037.isColimit_gcgwhForgetToTop_mapCocone`: preservation of sequential
  colimits of closed `G`-inclusions by `gcgwhForgetToTop G`.
- `Papers.arxiv_2508_19037.isColimit_homotopyColimit_of_isClosedEmbedding`: Proposition 3.10.
- `Papers.arxiv_2508_19037.hocolim_conjMap_weakEquivalence`: projectively cofibrant comparison
  map for Corollary 3.12 / 3.13.
- `Papers.arxiv_2508_19037.colimitToHocolimEquivariantHomotopyGroupEquiv`,
  `Papers.arxiv_2508_19037.colimitToHocolimEquivariantHomotopyGroupEquiv_ι_app_mul`:
  Proposition 3.14.

## Source correspondence

- `GCGWHspaces.tex`, Section 3 (`G-CGWH spaces`):
  - Proposition 3.10: `isColimit_homotopyColimit_of_isClosedEmbedding`.
  - Proposition 3.14: `colimitToHocolimEquivariantHomotopyGroupEquiv`,
    `colimitToHocolimEquivariantHomotopyGroupEquiv_ι_app_mul`.

## Formalization notes

None.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Topology HomotopicalAlgebra
open scoped Topology ContinuousMap

namespace Papers.arxiv_2508_19037

/-! ### 1. Projective Cofibrancy Implies Closed `G`-Inclusion Step Maps -/

section ProjectiveCofibrantSteps

variable {G : Type u} [Group G] [TopologicalSpace G]

private def stepTerminalObj : GCGWHObj.{u, u} G :=
  let : UCGWHSpace.{u} PUnit.{u + 1} :=
    { le_compactlyGenerated :=
        (uCompactlyGeneratedSpace_of_isClosed fun _ hs ↦ by
          have h1 := hs (CompHaus.of.{u} PUnit.{u + 1}) (ContinuousMap.id _)
          rw [ContinuousMap.coe_id, Set.preimage_id] at h1
          exact h1).le_compactlyGenerated
      isClosed_range := fun _ _ ↦ isClosed_discrete _ }
  let : MulAction G PUnit.{u + 1} :=
    { smul := fun _ _ ↦ PUnit.unit
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let : ContinuousSMul G PUnit.{u + 1} := ⟨continuous_const⟩
  GCGWHObj.of PUnit.{u + 1}

private def stepToTerminal (Z : GCGWHObj.{u, u} G) :
    Z ⟶ stepTerminalObj :=
  GCGWHHom.of
    { toContinuousMap := ⟨fun _ ↦ (PUnit.unit : stepTerminalObj (G := G)), continuous_const⟩
      map_smul' := fun _ _ ↦ rfl }

private lemma stepToTerminal_ext
    {Z : GCGWHObj.{u, u} G} (f g : Z ⟶ stepTerminalObj) : f = g := by
  ext (x : Z)
  exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

private def stepObj2 (A B : GCGWHObj.{u, u} G) (m k : ℕ) : GCGWHObj.{u, u} G :=
  if k ≤ m then A else B

private lemma stepObj2_of_le {A B : GCGWHObj.{u, u} G} {m k : ℕ} (h : k ≤ m) :
    stepObj2 A B m k = A := by
  unfold stepObj2
  simp only [h, ↓reduceIte]

private lemma stepObj2_of_not_le {A B : GCGWHObj.{u, u} G} {m k : ℕ} (h : ¬ (k ≤ m)) :
    stepObj2 A B m k = B := by
  unfold stepObj2
  simp only [h, ↓reduceIte]

private def stepObj3 (A B C : GCGWHObj.{u, u} G) (n k : ℕ) : GCGWHObj.{u, u} G :=
  if k ≤ n then A else if k = n + 1 then B else C

private lemma stepObj3_of_le {A B C : GCGWHObj.{u, u} G} {n k : ℕ} (h : k ≤ n) :
    stepObj3 A B C n k = A := by
  unfold stepObj3
  simp only [h, ↓reduceIte]

private lemma stepObj3_of_eq {A B C : GCGWHObj.{u, u} G} {n k : ℕ} (h : k = n + 1) :
    stepObj3 A B C n k = B := by
  subst h
  have hn : ¬ (n + 1 ≤ n) := Nat.not_succ_le_self n
  unfold stepObj3
  simp only [hn, ↓reduceIte]

private lemma stepObj3_of_gt {A B C : GCGWHObj.{u, u} G} {n k : ℕ}
    (h1 : ¬ (k ≤ n)) (h2 : k ≠ n + 1) :
    stepObj3 A B C n k = C := by
  unfold stepObj3
  simp only [h1, h2, ↓reduceIte]

private def stepTruncDom (n : ℕ) (E : GCGWHObj.{u, u} G) : ℕ ⥤ GCGWHObj.{u, u} G where
  obj k := stepObj2 E stepTerminalObj (n + 1) k
  map {j k} f :=
    if hk : k ≤ n + 1 then
      eqToHom (stepObj2_of_le (le_trans (leOfHom f) hk)) ≫ 𝟙 E ≫
        eqToHom (stepObj2_of_le hk).symm
    else
      stepToTerminal (stepObj2 E stepTerminalObj (n + 1) j) ≫
        eqToHom (stepObj2_of_not_le hk).symm
  map_id k := by
    by_cases hk : k ≤ n + 1
    · simp only [hk, ↓reduceDIte, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · simp only [hk, ↓reduceDIte]
      have hgt := stepObj2_of_not_le (A := E) (B := stepTerminalObj) hk
      have h1 : stepToTerminal (stepObj2 E stepTerminalObj (n + 1) k) = eqToHom hgt :=
        stepToTerminal_ext _ _
      rw [h1, eqToHom_trans, eqToHom_refl]
  map_comp {j k l} f g := by
    by_cases hl : l ≤ n + 1
    · have hk : k ≤ n + 1 := le_trans (leOfHom g) hl
      simp only [hl, hk, ↓reduceDIte, Category.id_comp, eqToHom_trans]
    · simp only [hl, ↓reduceDIte]
      rw [← Category.assoc]
      exact congrArg (· ≫ eqToHom (stepObj2_of_not_le hl).symm) (stepToTerminal_ext _ _)

private def stepTruncCod (n : ℕ) {E F : GCGWHObj.{u, u} G} (p : E ⟶ F) :
    ℕ ⥤ GCGWHObj.{u, u} G where
  obj k := stepObj3 E F stepTerminalObj n k
  map {j k} f :=
    if hk : k ≤ n then
      eqToHom (stepObj3_of_le (le_trans (leOfHom f) hk)) ≫ 𝟙 E ≫
        eqToHom (stepObj3_of_le hk).symm
    else if hk1 : k = n + 1 then
      if hj : j ≤ n then
        eqToHom (stepObj3_of_le hj) ≫ p ≫ eqToHom (stepObj3_of_eq hk1).symm
      else
        have hj1 : j = n + 1 := Nat.le_antisymm (hk1 ▸ leOfHom f) (Nat.not_le.mp hj)
        eqToHom (stepObj3_of_eq hj1) ≫ 𝟙 F ≫ eqToHom (stepObj3_of_eq hk1).symm
    else
      stepToTerminal (stepObj3 E F stepTerminalObj n j) ≫
        eqToHom (stepObj3_of_gt hk hk1).symm
  map_id k := by
    by_cases hk : k ≤ n
    · simp only [hk, ↓reduceDIte, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · by_cases hk1 : k = n + 1
      · subst hk1
        have hn : ¬ (n + 1 ≤ n) := Nat.not_succ_le_self n
        simp only [hn, ↓reduceDIte, Category.id_comp, eqToHom_trans, eqToHom_refl]
      · simp only [hk, hk1, ↓reduceDIte]
        have hgt := stepObj3_of_gt (A := E) (B := F) (C := stepTerminalObj) hk hk1
        have h1 : stepToTerminal (stepObj3 E F stepTerminalObj n k) = eqToHom hgt :=
          stepToTerminal_ext _ _
        rw [h1, eqToHom_trans, eqToHom_refl]
  map_comp {j k l} f g := by
    by_cases hl : l ≤ n
    · have hk : k ≤ n := le_trans (leOfHom g) hl
      simp only [hl, hk, ↓reduceDIte, Category.id_comp, eqToHom_trans]
    · by_cases hl1 : l = n + 1
      · subst hl1
        have hn : ¬ (n + 1 ≤ n) := Nat.not_succ_le_self n
        by_cases hk : k ≤ n
        · by_cases hj : j ≤ n
          · simp only [hn, hk, hj, ↓reduceDIte, Category.id_comp, eqToHom_trans,
              eqToHom_trans_assoc]
          · exact absurd (le_trans (leOfHom f) hk) hj
        · have hk1 : k = n + 1 := Nat.le_antisymm (leOfHom g) (Nat.not_le.mp hk)
          subst hk1
          by_cases hj : j ≤ n
          · simp only [hn, hj, ↓reduceDIte, Category.id_comp, Category.comp_id, eqToHom_trans,
              eqToHom_refl]
          · simp only [hn, hj, ↓reduceDIte, Category.id_comp, Category.comp_id, eqToHom_trans,
              eqToHom_refl]
      · simp only [hl, hl1, ↓reduceDIte]
        rw [← Category.assoc]
        exact congrArg (· ≫ eqToHom (stepObj3_of_gt hl hl1).symm) (stepToTerminal_ext _ _)

private lemma morProp_eqToHom_comp {C : Type*} [Category C] (P : MorphismProperty C)
    {X X' Y Y' : C} {e₁ : X = X'} {e₂ : Y' = Y} {f : X' ⟶ Y'} (hf : P f) :
    P (eqToHom e₁ ≫ f ≫ eqToHom e₂) := by
  subst e₁
  subst e₂
  simpa using hf

private def stepTruncProj (n : ℕ) {E F : GCGWHObj.{u, u} G} (p : E ⟶ F) :
    stepTruncDom n E ⟶ stepTruncCod n p where
  app k :=
    if hk : k ≤ n then
      eqToHom (stepObj2_of_le (Nat.le_succ_of_le hk)) ≫ 𝟙 E ≫ eqToHom (stepObj3_of_le hk).symm
    else if hk1 : k = n + 1 then
      eqToHom (stepObj2_of_le (hk1 ▸ le_rfl)) ≫ p ≫ eqToHom (stepObj3_of_eq hk1).symm
    else
      have hnot : ¬ (k ≤ n + 1) := fun h ↦ hk1 (Nat.le_antisymm h (Nat.not_le.mp hk))
      eqToHom (stepObj2_of_not_le hnot) ≫ 𝟙 stepTerminalObj ≫
        eqToHom (stepObj3_of_gt hk hk1).symm
  naturality {j k} f := by
    dsimp [stepTruncDom, stepTruncCod]
    by_cases hk1 : k ≤ n + 1
    · by_cases hk : k ≤ n
      · have hj : j ≤ n := le_trans (leOfHom f) hk
        simp only [hk, hj, hk1, ↓reduceDIte, Category.id_comp, eqToHom_trans]
      · have hkeq : k = n + 1 := Nat.le_antisymm hk1 (Nat.not_le.mp hk)
        by_cases hj : j ≤ n
        · subst hkeq
          simp only [hk, hj, le_rfl, ↓reduceDIte, Category.id_comp, eqToHom_trans,
            eqToHom_trans_assoc]
        · have hjeq : j = n + 1 := Nat.le_antisymm (hkeq ▸ leOfHom f) (Nat.not_le.mp hj)
          subst hkeq
          subst hjeq
          simp only [hk, le_rfl, ↓reduceDIte, Category.id_comp, Category.comp_id, eqToHom_trans,
            eqToHom_refl]
    · have hk : ¬ (k ≤ n) := fun h ↦ hk1 (Nat.le_succ_of_le h)
      have hkeq : k ≠ n + 1 := fun h ↦ hk1 (h ▸ le_rfl)
      simp only [hk, hkeq, ↓reduceDIte, Category.id_comp]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ eqToHom (stepObj3_of_gt hk hkeq).symm) (stepToTerminal_ext _ _)

private def stepTruncBot {CX : ℕ ⥤ GCGWHObj.{u, u} G} (n : ℕ)
    {E F : GCGWHObj.{u, u} G} (p : E ⟶ F)
    {top : CX.obj n ⟶ E} {bot : CX.obj (n + 1) ⟶ F}
    (hsq : CommSq top (CX.map (homOfLE (Nat.le_succ n))) p bot) :
    CX ⟶ stepTruncCod n p where
  app k :=
    if hk : k ≤ n then
      (CX.map (homOfLE hk) ≫ top) ≫ eqToHom (stepObj3_of_le hk).symm
    else if hk1 : k = n + 1 then
      (eqToHom (congrArg CX.obj hk1) ≫ bot) ≫ eqToHom (stepObj3_of_eq hk1).symm
    else
      stepToTerminal (CX.obj k) ≫ eqToHom (stepObj3_of_gt hk hk1).symm
  naturality {j k} f := by
    have hjk : j ≤ k := leOfHom f
    by_cases hk : k ≤ n
    · have hj : j ≤ n := le_trans hjk hk
      dsimp [stepTruncCod]
      simp only [hk, hj, ↓reduceDIte, Category.id_comp, Category.assoc, eqToHom_trans]
      have hcomp : f ≫ homOfLE hk = homOfLE hj := Subsingleton.elim _ _
      rw [← Category.assoc, ← Category.assoc, ← CX.map_comp, hcomp]
      simp only [Category.assoc]
    · by_cases hk1 : k = n + 1
      · subst hk1
        by_cases hj : j ≤ n
        · have hn : ¬ (n + 1 ≤ n) := Nat.not_succ_le_self n
          dsimp [stepTruncCod]
          simp only [hn, hj, ↓reduceDIte, Category.id_comp, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl]
          have hcomp : homOfLE hj ≫ homOfLE (Nat.le_succ n) = f := Subsingleton.elim _ _
          rw [← hcomp, CX.map_comp, Category.assoc, ← Category.assoc top p, hsq.w, Category.assoc]
        · have hj1 : j = n + 1 := Nat.le_antisymm hjk (Nat.not_le.mp hj)
          subst hj1
          have hn : ¬ (n + 1 ≤ n) := Nat.not_succ_le_self n
          have hid : f = 𝟙 (n + 1) := Subsingleton.elim _ _
          dsimp [stepTruncCod]
          simp only [hid, hn, ↓reduceDIte, CX.map_id, Category.id_comp, Category.comp_id,
            eqToHom_trans, eqToHom_refl]
      · dsimp [stepTruncCod]
        simp only [hk, hk1, ↓reduceDIte]
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ eqToHom (stepObj3_of_gt hk hk1).symm) (stepToTerminal_ext _ _)

/-- Every transition map `CX.map (homOfLE (Nat.le_succ n))` of a projectively cofibrant
sequential diagram `CX : ℕ ⥤ GCGWHObj.{u, u} G` is a standard cofibration of `G`-CGWH spaces. -/
theorem step_mem_standardGCofibrations_of_projective_isCofibrant
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    (hF0 : fibrations (GCGWHObj.{u, u} G) = standardGFibrations G)
    [ModelCategory (ℕ ⥤ GCGWHObj.{u, u} G)]
    (hW : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) =
      (weakEquivalences (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (hF : fibrations (ℕ ⥤ GCGWHObj.{u, u} G) =
      (fibrations (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (CX : ℕ ⥤ GCGWHObj.{u, u} G) [IsCofibrant CX] (n : ℕ) :
    standardGCofibrations G (CX.map (homOfLE (Nat.le_succ n))) := by
  intro E F p hp
  have hpF : fibrations (GCGWHObj.{u, u} G) p := by
    rw [hF0]
    exact hp.1
  have hpW : weakEquivalences (GCGWHObj.{u, u} G) p := by
    rw [hW0]
    exact hp.2
  refine ⟨fun {top bot} hsq ↦ ?_⟩
  let p' := stepTruncProj n p
  have hp' : trivialFibrations (ℕ ⥤ GCGWHObj.{u, u} G) p' := by
    rw [mem_trivialFibrations_iff]
    refine ⟨(fibration_iff p').mpr ?_, (weakEquivalence_iff p').mpr ?_⟩
    · rw [hF]
      intro k
      dsimp [p', stepTruncProj]
      by_cases hk : k ≤ n
      · simp only [hk, ↓reduceDIte]
        exact morProp_eqToHom_comp (fibrations _) ((fibrations _).id_mem E)
      · by_cases hk1 : k = n + 1
        · subst hk1
          have hnot : ¬ (n + 1 ≤ n) := Nat.not_succ_le_self n
          simp only [hnot, ↓reduceDIte]
          exact morProp_eqToHom_comp (fibrations _) hpF
        · simp only [hk, hk1, ↓reduceDIte]
          exact morProp_eqToHom_comp (fibrations _) ((fibrations _).id_mem stepTerminalObj)
    · rw [hW]
      intro k
      dsimp [p', stepTruncProj]
      by_cases hk : k ≤ n
      · simp only [hk, ↓reduceDIte]
        exact morProp_eqToHom_comp (weakEquivalences _) ((weakEquivalences _).id_mem E)
      · by_cases hk1 : k = n + 1
        · subst hk1
          have hnot : ¬ (n + 1 ≤ n) := Nat.not_succ_le_self n
          simp only [hnot, ↓reduceDIte]
          exact morProp_eqToHom_comp (weakEquivalences _) hpW
        · simp only [hk, hk1, ↓reduceDIte]
          exact morProp_eqToHom_comp (weakEquivalences _)
            ((weakEquivalences _).id_mem stepTerminalObj)
  have hcof : Cofibration (initial.to CX) := (isCofibrant_iff CX).mp ‹IsCofibrant CX›
  have hllp_mem : (trivialFibrations (ℕ ⥤ GCGWHObj.{u, u} G)).llp (initial.to CX) := by
    rw [trivialFibrations_llp]
    exact (cofibration_iff _).mp hcof
  have hllp : HasLiftingProperty (initial.to CX) p' := hllp_mem p' hp'
  have hsq' : CommSq (initial.to (stepTruncDom n E)) (initial.to CX) p' (stepTruncBot n p hsq) :=
    ⟨initial.hom_ext _ _⟩
  obtain ⟨l', _, hl'_right⟩ := hllp.sq_hasLift hsq'
  have hnot : ¬ (n + 1 ≤ n) := Nat.not_succ_le_self n
  have hn_eq : (stepTruncDom n E).obj n = E := stepObj2_of_le (Nat.le_succ n)
  have hn1_eq : (stepTruncDom n E).obj (n + 1) = E := stepObj2_of_le le_rfl
  let l0 : CX.obj n ⟶ E := l'.app n ≫ eqToHom hn_eq
  let l1 : CX.obj (n + 1) ⟶ E := l'.app (n + 1) ≫ eqToHom hn1_eq
  have hl0_eq : l0 = top := by
    have h0 := NatTrans.congr_app hl'_right n
    simp only [NatTrans.comp_app] at h0
    dsimp [p', stepTruncProj, stepTruncBot, stepTruncDom, stepTruncCod] at h0
    simp only [le_rfl, ↓reduceDIte, Category.id_comp, CX.map_id, eqToHom_trans] at h0
    have h0' := congrArg (· ≫ eqToHom (stepObj3_of_le (A := E) (B := F) (C := stepTerminalObj)
      le_rfl)) h0
    simp only [Category.assoc, eqToHom_trans] at h0'
    exact h0'
  have hl1_right : l1 ≫ p = bot := by
    have h1 := NatTrans.congr_app hl'_right (n + 1)
    simp only [NatTrans.comp_app] at h1
    dsimp [p', stepTruncProj, stepTruncBot, stepTruncDom, stepTruncCod] at h1
    simp only [hnot, ↓reduceDIte, Category.id_comp] at h1
    have h1' := congrArg (· ≫ eqToHom (stepObj3_of_eq (A := E) (B := F) (C := stepTerminalObj)
      rfl)) h1
    simp only [Category.assoc, eqToHom_trans] at h1'
    exact h1'
  have hl1_left : CX.map (homOfLE (Nat.le_succ n)) ≫ l1 = l0 := by
    have hnat := l'.naturality (homOfLE (Nat.le_succ n))
    dsimp [stepTruncDom] at hnat
    simp only [le_rfl, ↓reduceDIte, Category.id_comp] at hnat
    calc
      CX.map (homOfLE (Nat.le_succ n)) ≫ l1
        = (CX.map (homOfLE (Nat.le_succ n)) ≫ l'.app (n + 1)) ≫ eqToHom hn1_eq := by
            simp only [l1, Category.assoc]
      _ = (l'.app n ≫ eqToHom hn_eq ≫ eqToHom hn1_eq.symm) ≫ eqToHom hn1_eq :=
            congrArg (· ≫ eqToHom hn1_eq) hnat
      _ = l0 := by
            simp only [l0, Category.assoc, eqToHom_trans]
  refine ⟨⟨{
    l := l1
    fac_left := hl1_left.trans hl0_eq
    fac_right := hl1_right }⟩⟩

/-- Every transition map `CX.map (homOfLE (Nat.le_succ n))` of a projectively cofibrant
sequential diagram `CX : ℕ ⥤ GCGWHObj.{u, u} G` is a closed `G`-inclusion by Proposition 3.4. -/
theorem isClosedEmbedding_step_of_projective_isCofibrant
    [CompactSpace G] [T2Space G]
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    (hF0 : fibrations (GCGWHObj.{u, u} G) = standardGFibrations G)
    [ModelCategory (ℕ ⥤ GCGWHObj.{u, u} G)]
    (hW : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) =
      (weakEquivalences (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (hF : fibrations (ℕ ⥤ GCGWHObj.{u, u} G) =
      (fibrations (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (CX : ℕ ⥤ GCGWHObj.{u, u} G) [IsCofibrant CX] (n : ℕ) :
    Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) :=
  isClosedEmbedding_of_standardGCofibrations _
    (step_mem_standardGCofibrations_of_projective_isCofibrant hW0 hF0 hW hF CX n)

end ProjectiveCofibrantSteps

/-! ### 2. Sequential Colimits of Closed `G`-Inclusions in `G`-CGWH Spaces -/

section GCGWHSequentialColimits

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Forgetful functor from `TopCat.{u}` to `Type u`. -/
def topCatToType : TopCat.{u} ⥤ Type u where
  obj X := X
  map f := TypeCat.ofHom (fun x ↦ f.hom x)

/-- Chosen colimit cocone in `Type u` for the underlying sets of a sequential diagram `Y`. -/
noncomputable def gcgwhSeqColimitTypesCocone (Y : ℕ ⥤ GCGWHObj.{u, u} G) :
    Cocone (Y ⋙ gcgwhForgetToTop G ⋙ topCatToType) :=
  Limits.Types.colimitCocone (Y ⋙ gcgwhForgetToTop G ⋙ topCatToType)

/-- Proof that `gcgwhSeqColimitTypesCocone Y` is a colimit cocone in `Type u`. -/
noncomputable def gcgwhSeqColimitTypesIsColimit (Y : ℕ ⥤ GCGWHObj.{u, u} G) :
    IsColimit (gcgwhSeqColimitTypesCocone Y) :=
  Limits.Types.colimitCoconeIsColimit (Y ⋙ gcgwhForgetToTop G ⋙ topCatToType)

/-- Final colimit topology on `(gcgwhSeqColimitTypesCocone Y).pt` coinduced by the stage maps. -/
@[instance_reducible]
noncomputable def gcgwhSeqColimitTopSpace (Y : ℕ ⥤ GCGWHObj.{u, u} G) :
    TopologicalSpace (gcgwhSeqColimitTypesCocone Y).pt :=
  ⨆ n : ℕ, @TopologicalSpace.coinduced (Y.obj n) (gcgwhSeqColimitTypesCocone Y).pt
    ((gcgwhSeqColimitTypesCocone Y).ι.app n) ((gcgwhForgetToTop G).obj (Y.obj n)).str

/-- Chosen colimit cocone in `TopCat.{u}` for the underlying topological spaces of `Y`. -/
noncomputable def gcgwhSeqColimitTopCocone (Y : ℕ ⥤ GCGWHObj.{u, u} G) :
    Cocone (Y ⋙ gcgwhForgetToTop G) where
  pt :=
    let : TopologicalSpace (gcgwhSeqColimitTypesCocone Y).pt := gcgwhSeqColimitTopSpace Y
    TopCat.of (gcgwhSeqColimitTypesCocone Y).pt
  ι :=
    { app := fun n ↦
        let : TopologicalSpace (gcgwhSeqColimitTypesCocone Y).pt := gcgwhSeqColimitTopSpace Y
        TopCat.ofHom
          ⟨(gcgwhSeqColimitTypesCocone Y).ι.app n,
           continuous_iSup_rng (f := (gcgwhSeqColimitTypesCocone Y).ι.app n)
             (continuous_coinduced_rng (f := (gcgwhSeqColimitTypesCocone Y).ι.app n))⟩
      naturality := fun {m n} f ↦ by
        simp only [Functor.const_obj_map]
        ext x
        exact ConcreteCategory.congr_hom ((gcgwhSeqColimitTypesCocone Y).w f) x }

/-- Proof that `gcgwhSeqColimitTopCocone Y` is a colimit cocone in `TopCat.{u}`. -/
noncomputable def gcgwhSeqColimitIsColimitTop (Y : ℕ ⥤ GCGWHObj.{u, u} G) :
    IsColimit (gcgwhSeqColimitTopCocone Y) where
  desc s :=
    let : TopologicalSpace (gcgwhSeqColimitTypesCocone Y).pt := gcgwhSeqColimitTopSpace Y
    let sTypes : Cocone (Y ⋙ gcgwhForgetToTop G ⋙ topCatToType) :=
      topCatToType.mapCocone s
    let descFn : (gcgwhSeqColimitTypesCocone Y).pt → s.pt :=
      (gcgwhSeqColimitTypesIsColimit Y).desc sTypes
    TopCat.ofHom
      ⟨descFn, by
        rw [continuous_iSup_dom]
        intro n
        refine continuous_coinduced_dom.mpr ?_
        have hfac : descFn ∘ ((gcgwhSeqColimitTypesCocone Y).ι.app n) = (s.ι.app n).hom :=
          funext fun x ↦
            ConcreteCategory.congr_hom ((gcgwhSeqColimitTypesIsColimit Y).fac sTypes n) x
        have hcont : Continuous (s.ι.app n).hom := (s.ι.app n).hom.continuous
        exact hfac ▸ hcont⟩
  fac s n := by
    ext x
    exact ConcreteCategory.congr_hom
      ((gcgwhSeqColimitTypesIsColimit Y).fac (topCatToType.mapCocone s) n) x
  uniq s m hm := by
    ext x
    let mTypes : (gcgwhSeqColimitTypesCocone Y).pt ⟶ (topCatToType.mapCocone s).pt :=
      topCatToType.map m
    have huniq := (gcgwhSeqColimitTypesIsColimit Y).uniq (topCatToType.mapCocone s)
      mTypes fun n ↦ by
        ext y
        exact ConcreteCategory.congr_hom (hm n) y
    exact ConcreteCategory.congr_hom huniq x

/-- Continuous action map `y ↦ g • y` induced on `(gcgwhSeqColimitTopCocone Y).pt`. -/
noncomputable def gcgwhSeqColimitSmulMap (Y : ℕ ⥤ GCGWHObj.{u, u} G) (g : G) :
    (gcgwhSeqColimitTopCocone Y).pt ⟶ (gcgwhSeqColimitTopCocone Y).pt :=
  let : TopologicalSpace (gcgwhSeqColimitTypesCocone Y).pt := gcgwhSeqColimitTopSpace Y
  let : ∀ n : ℕ, MulAction G ((Y ⋙ gcgwhForgetToTop G).obj n) := fun n ↦ (Y.obj n).mulAction
  let : ∀ n : ℕ, ContinuousSMul G ((Y ⋙ gcgwhForgetToTop G).obj n) :=
    fun n ↦ (Y.obj n).continuousSMul
  let sTypes : Cocone (Y ⋙ gcgwhForgetToTop G ⋙ topCatToType) :=
    { pt := (gcgwhSeqColimitTypesCocone Y).pt
      ι :=
        { app := fun n ↦
            TypeCat.ofHom fun x : (Y ⋙ gcgwhForgetToTop G).obj n ↦
              (gcgwhSeqColimitTypesCocone Y).ι.app n (g • x)
          naturality := fun {m n} f ↦ by
            ext (x : (Y ⋙ gcgwhForgetToTop G).obj m)
            have hG : (GCGWHHom.toEquivariantMap (Y.map f)) (g • x) =
                g • (GCGWHHom.toEquivariantMap (Y.map f)) x :=
              EquivariantMap.map_smul _ g x
            let ιn : (Y ⋙ gcgwhForgetToTop G).obj n → (gcgwhSeqColimitTypesCocone Y).pt :=
              (gcgwhSeqColimitTypesCocone Y).ι.app n
            have hL : (ConcreteCategory.hom
                ((Y ⋙ gcgwhForgetToTop G ⋙ topCatToType).map f ≫
                  TypeCat.ofHom fun z : (Y ⋙ gcgwhForgetToTop G).obj n ↦ ιn (g • z))).toFun x =
                ιn ((GCGWHHom.toEquivariantMap (Y.map f)) (g • x)) := by
              simp only [Functor.comp_map, topCatToType]
              exact congrArg ιn hG.symm
            have hw : (ConcreteCategory.hom
                ((Y ⋙ gcgwhForgetToTop G ⋙ topCatToType).map f ≫
                  (gcgwhSeqColimitTypesCocone Y).ι.app n)).toFun (g • x) =
                ιn (g • (GCGWHHom.toEquivariantMap (Y.map f)) x) := by
              simp only [Functor.comp_map, topCatToType]
              exact congrArg ιn hG
            have hR : (ConcreteCategory.hom
                (TypeCat.ofHom (fun x : (Y ⋙ gcgwhForgetToTop G).obj m ↦
                    (gcgwhSeqColimitTypesCocone Y).ι.app m (g • x)) ≫
                  ((Functor.const ℕ).obj (gcgwhSeqColimitTypesCocone Y).pt).map f)).toFun x =
                (gcgwhSeqColimitTypesCocone Y).ι.app m (g • x) := by
              simp
            exact hL.trans ((congrArg ιn hG).trans
              (hw.symm.trans
                ((ConcreteCategory.congr_hom ((gcgwhSeqColimitTypesCocone Y).w f) (g • x)).trans
                  hR.symm))) } }
  let smulFn : (gcgwhSeqColimitTypesCocone Y).pt → (gcgwhSeqColimitTypesCocone Y).pt :=
    (gcgwhSeqColimitTypesIsColimit Y).desc sTypes
  TopCat.ofHom
    ⟨smulFn, by
      rw [continuous_iSup_dom]
      intro n
      refine continuous_coinduced_dom.mpr ?_
      have hfac : smulFn ∘ ((gcgwhSeqColimitTypesCocone Y).ι.app n) =
          fun x : (Y ⋙ gcgwhForgetToTop G).obj n ↦
            (gcgwhSeqColimitTypesCocone Y).ι.app n (g • x) :=
        funext fun x ↦
          ConcreteCategory.congr_hom ((gcgwhSeqColimitTypesIsColimit Y).fac sTypes n) x
      have hcont : @Continuous ((Y ⋙ gcgwhForgetToTop G).obj n)
          (gcgwhSeqColimitTypesCocone Y).pt
          ((gcgwhForgetToTop G).obj (Y.obj n)).str (gcgwhSeqColimitTopSpace Y)
          (fun x : (Y ⋙ gcgwhForgetToTop G).obj n ↦
            (gcgwhSeqColimitTypesCocone Y).ι.app n (g • x)) :=
        ((gcgwhSeqColimitTopCocone Y).ι.app n).hom.continuous.comp (continuous_const_smul g)
      exact hfac ▸ hcont⟩

lemma gcgwhSeqColimitSmulMap_ι (Y : ℕ ⥤ GCGWHObj.{u, u} G) (g : G) (n : ℕ) (x : Y.obj n) :
    (gcgwhSeqColimitSmulMap Y g) ((gcgwhSeqColimitTopCocone Y).ι.app n x) =
      (gcgwhSeqColimitTopCocone Y).ι.app n ((Y.obj n).mulAction.smul g x) := by
  let _ : ∀ k : ℕ, MulAction G ((Y ⋙ gcgwhForgetToTop G).obj k) := fun k ↦ (Y.obj k).mulAction
  let _ : ∀ k : ℕ, ContinuousSMul G ((Y ⋙ gcgwhForgetToTop G).obj k) :=
    fun k ↦ (Y.obj k).continuousSMul
  exact ConcreteCategory.congr_hom ((gcgwhSeqColimitTypesIsColimit Y).fac _ n) x

/-- `G`-action on the sequential colimit space `(gcgwhSeqColimitTopCocone Y).pt`. -/
@[instance_reducible]
noncomputable def gcgwhSeqColimitMulAction (Y : ℕ ⥤ GCGWHObj.{u, u} G) :
    MulAction G (gcgwhSeqColimitTopCocone Y).pt where
  smul g y := gcgwhSeqColimitSmulMap Y g y
  one_smul y := by
    let _ : ∀ k : ℕ, MulAction G ((Y ⋙ gcgwhForgetToTop G).obj k) := fun k ↦ (Y.obj k).mulAction
    obtain ⟨n, x, rfl⟩ :=
      exists_cocone_ι_eq (gcgwhSeqColimitTopCocone Y) (gcgwhSeqColimitIsColimitTop Y) y
    exact (gcgwhSeqColimitSmulMap_ι Y 1 n x).trans
      (congrArg ((gcgwhSeqColimitTopCocone Y).ι.app n) ((Y.obj n).mulAction.one_smul x))
  mul_smul g₁ g₂ y := by
    let _ : ∀ k : ℕ, MulAction G ((Y ⋙ gcgwhForgetToTop G).obj k) := fun k ↦ (Y.obj k).mulAction
    obtain ⟨n, x, rfl⟩ :=
      exists_cocone_ι_eq (gcgwhSeqColimitTopCocone Y) (gcgwhSeqColimitIsColimitTop Y) y
    have h12 := gcgwhSeqColimitSmulMap_ι Y (g₁ * g₂) n x
    have h2 := gcgwhSeqColimitSmulMap_ι Y g₂ n x
    have h1 := gcgwhSeqColimitSmulMap_ι Y g₁ n ((Y.obj n).mulAction.smul g₂ x)
    exact h12.trans ((congrArg ((gcgwhSeqColimitTopCocone Y).ι.app n)
      ((Y.obj n).mulAction.mul_smul g₁ g₂ x)).trans (h1.symm.trans (congrArg _ h2.symm)))

/-- Sequential colimit object in `GCGWHObj.{u, u} G` for a closed-embedding sequence `Y`. -/
noncomputable def gcgwhSeqColimitObj [CompactSpace G] [T2Space G]
    (Y : ℕ ⥤ GCGWHObj.{u, u} G)
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (Y.map (homOfLE (Nat.le_succ n))))) :
    GCGWHObj.{u, u} G :=
  let cTop := gcgwhSeqColimitTopCocone Y
  let hcTop := gcgwhSeqColimitIsColimitTop Y
  have hUCG : UCGWHSpace.{u} cTop.pt :=
    @uCGWHSpace_cocone_pt_of_isClosedEmbedding (Y ⋙ gcgwhForgetToTop G) cTop hcTop
      (fun n ↦ inferInstanceAs (UCGWHSpace.{u} (Y.obj n))) hstep
  let : MulAction G cTop.pt := gcgwhSeqColimitMulAction Y
  let _ : ∀ k : ℕ, MulAction G ((Y ⋙ gcgwhForgetToTop G).obj k) := fun k ↦ (Y.obj k).mulAction
  let _ : ∀ k : ℕ, ContinuousSMul G ((Y ⋙ gcgwhForgetToTop G).obj k) :=
    fun k ↦ (Y.obj k).continuousSMul
  have hContSMul : ContinuousSMul G cTop.pt := by
    refine ⟨?_⟩
    let p : (Σ n : ℕ, (Y ⋙ gcgwhForgetToTop G).obj n) → cTop.pt := fun ⟨n, x⟩ ↦ cTop.ι.app n x
    have hp_cont : Continuous p := continuous_sigma_iff.mpr fun n ↦ (cTop.ι.app n).hom.continuous
    have hp_surj : Function.Surjective p := fun y ↦ by
      obtain ⟨n, x, rfl⟩ := exists_cocone_ι_eq cTop hcTop y
      exact ⟨⟨n, x⟩, rfl⟩
    have hp_eq : cTop.pt.str = coinduced p inferInstance := by
      refine le_antisymm ?_ ?_
      · rw [TopCat.coinduced_of_isColimit cTop hcTop, iSup_le_iff]
        intro k U hU
        rw [isOpen_coinduced] at hU ⊢
        rw [isOpen_sigma_iff] at hU
        exact hU k
      · rw [coinduced_le_iff_le_induced, ← continuous_iff_le_induced]
        exact hp_cont
    have hp_quot : Topology.IsQuotientMap p :=
      { surjective := hp_surj, isCoinducing := ⟨hp_eq⟩ }
    have hprod_quot_r : Topology.IsQuotientMap (Prod.map p (id : G → G)) :=
      PaperLib.Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace hp_quot
    let c1 : G × (Σ n : ℕ, (Y ⋙ gcgwhForgetToTop G).obj n) ≃ₜ
        (Σ n : ℕ, (Y ⋙ gcgwhForgetToTop G).obj n) × G := Homeomorph.prodComm G _
    let c2 : cTop.pt × G ≃ₜ G × cTop.pt := Homeomorph.prodComm cTop.pt G
    have hprod_quot : Topology.IsQuotientMap (Prod.map (id : G → G) p) :=
      c2.isQuotientMap.comp (hprod_quot_r.comp c1.isQuotientMap)
    rw [hprod_quot.continuous_iff]
    let e : (Σ n : ℕ, (Y ⋙ gcgwhForgetToTop G).obj n) × G ≃ₜ
        Σ n : ℕ, (Y ⋙ gcgwhForgetToTop G).obj n × G := Homeomorph.sigmaProdDistrib
    have he_cont : Continuous (fun q : Σ n : ℕ, (Y ⋙ gcgwhForgetToTop G).obj n × G ↦
        ((fun r : G × cTop.pt ↦ r.1 • r.2) ∘ Prod.map (id : G → G) p)
          (c1.symm (e.symm q))) := by
      rw [continuous_sigma_iff]
      intro n
      have hfn : (fun q : (Y ⋙ gcgwhForgetToTop G).obj n × G ↦
          ((fun r : G × cTop.pt ↦ r.1 • r.2) ∘ Prod.map (id : G → G) p)
            (c1.symm (e.symm ⟨n, q⟩))) =
          fun q : (Y ⋙ gcgwhForgetToTop G).obj n × G ↦
            cTop.ι.app n ((Y.obj n).mulAction.smul q.2 q.1) := by
        ext ⟨x, g⟩
        exact gcgwhSeqColimitSmulMap_ι Y g n x
      rw [hfn]
      exact (cTop.ι.app n).hom.continuous.comp (continuous_snd.smul continuous_fst)
    have hec1 : Continuous (fun z : G × (Σ n : ℕ, (Y ⋙ gcgwhForgetToTop G).obj n) ↦
        ((fun r : G × cTop.pt ↦ r.1 • r.2) ∘ Prod.map (id : G → G) p)
          (c1.symm (e.symm (e (c1 z))))) :=
      he_cont.comp (e.continuous.comp c1.continuous)
    have hsimp : (fun z : G × (Σ n : ℕ, (Y ⋙ gcgwhForgetToTop G).obj n) ↦
        ((fun r : G × cTop.pt ↦ r.1 • r.2) ∘ Prod.map (id : G → G) p)
          (c1.symm (e.symm (e (c1 z))))) =
        ((fun r : G × cTop.pt ↦ r.1 • r.2) ∘ Prod.map (id : G → G) p) := by
      ext z
      rw [e.symm_apply_apply, c1.symm_apply_apply]
    rwa [← hsimp]
  let : TopologicalSpace cTop.pt := cTop.pt.str
  let : UCGWHSpace.{u} cTop.pt := hUCG
  let : ContinuousSMul G cTop.pt := hContSMul
  GCGWHObj.of cTop.pt

/-- Colimit cocone in `GCGWHObj.{u, u} G` for a closed-embedding sequence `Y`. -/
noncomputable def gcgwhSeqColimitCocone [CompactSpace G] [T2Space G]
    (Y : ℕ ⥤ GCGWHObj.{u, u} G)
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (Y.map (homOfLE (Nat.le_succ n))))) :
    Cocone Y where
  pt := gcgwhSeqColimitObj Y hstep
  ι :=
    { app := fun n ↦
        GCGWHHom.of
          { toContinuousMap :=
              ⟨fun x : Y.obj n ↦ (gcgwhSeqColimitTopCocone Y).ι.app n x,
               ((gcgwhSeqColimitTopCocone Y).ι.app n).hom.continuous⟩
            map_smul' := fun g x ↦ (gcgwhSeqColimitSmulMap_ι Y g n x).symm }
      naturality := fun {m n} f ↦ by
        ext x
        exact ConcreteCategory.congr_hom ((gcgwhSeqColimitTopCocone Y).w f) x }

/-- Proof that `gcgwhSeqColimitCocone Y hstep` is a colimit cocone in `GCGWHObj.{u, u} G`. -/
noncomputable def isColimit_gcgwhSeqColimitCocone [CompactSpace G] [T2Space G]
    (Y : ℕ ⥤ GCGWHObj.{u, u} G)
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (Y.map (homOfLE (Nat.le_succ n))))) :
    IsColimit (gcgwhSeqColimitCocone Y hstep) where
  desc s :=
    let sTop : Cocone (Y ⋙ gcgwhForgetToTop G) := (gcgwhForgetToTop G).mapCocone s
    let fTop := (gcgwhSeqColimitIsColimitTop Y).desc sTop
    GCGWHHom.of
      { toContinuousMap :=
          ⟨fun y : (gcgwhSeqColimitCocone Y hstep).pt ↦ fTop.hom y, fTop.hom.continuous⟩
        map_smul' := fun g (y : (gcgwhSeqColimitTopCocone Y).pt) ↦ by
          obtain ⟨n, x, rfl⟩ :=
            exists_cocone_ι_eq (gcgwhSeqColimitTopCocone Y) (gcgwhSeqColimitIsColimitTop Y) y
          have h1 : fTop.hom (gcgwhSeqColimitSmulMap Y g ((gcgwhSeqColimitTopCocone Y).ι.app n x)) =
              GCGWHHom.toEquivariantMap (s.ι.app n) ((Y.obj n).mulAction.smul g x) := by
            rw [gcgwhSeqColimitSmulMap_ι Y g n x]
            exact ConcreteCategory.congr_hom
              ((gcgwhSeqColimitIsColimitTop Y).fac sTop n) ((Y.obj n).mulAction.smul g x)
          have h2 : s.pt.mulAction.smul g (fTop.hom ((gcgwhSeqColimitTopCocone Y).ι.app n x)) =
              s.pt.mulAction.smul g (GCGWHHom.toEquivariantMap (s.ι.app n) x) :=
            congrArg (s.pt.mulAction.smul g)
              (ConcreteCategory.congr_hom ((gcgwhSeqColimitIsColimitTop Y).fac sTop n) x)
          exact h1.trans
            ((EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (s.ι.app n)) g x).trans
              h2.symm) }
  fac s n := by
    ext x
    exact ConcreteCategory.congr_hom
      ((gcgwhSeqColimitIsColimitTop Y).fac ((gcgwhForgetToTop G).mapCocone s) n) x
  uniq s m hm := by
    ext (y : (gcgwhSeqColimitTopCocone Y).pt)
    obtain ⟨n, x, rfl⟩ :=
      exists_cocone_ι_eq (gcgwhSeqColimitTopCocone Y) (gcgwhSeqColimitIsColimitTop Y) y
    have h1 := congrArg (fun u : Y.obj n ⟶ s.pt ↦ GCGWHHom.toEquivariantMap u x) (hm n)
    have h2 := ConcreteCategory.congr_hom
      ((gcgwhSeqColimitIsColimitTop Y).fac ((gcgwhForgetToTop G).mapCocone s) n) x
    exact h1.trans h2.symm

/-- The forgetful functor `gcgwhForgetToTop G : GCGWHObj.{u, u} G ⥤ TopCat.{u}` preserves colimits
of sequences of closed `G`-inclusions. -/
noncomputable def isColimit_gcgwhForgetToTop_mapCocone [CompactSpace G] [T2Space G]
    (Y : ℕ ⥤ GCGWHObj.{u, u} G)
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (Y.map (homOfLE (Nat.le_succ n)))))
    (c : Cocone Y) (hc : IsColimit c) :
    IsColimit ((gcgwhForgetToTop G).mapCocone c) := by
  let c₀ := gcgwhSeqColimitCocone Y hstep
  let hc₀ := isColimit_gcgwhSeqColimitCocone Y hstep
  let iso : c₀ ≅ c := IsColimit.uniqueUpToIso hc₀ hc
  have hisoTop : (gcgwhForgetToTop G).mapCocone c₀ ≅ (gcgwhForgetToTop G).mapCocone c :=
    { hom :=
        { hom := (gcgwhForgetToTop G).map iso.hom.hom
          w := fun n ↦ by
            dsimp
            rw [← Functor.map_comp, iso.hom.w] }
      inv :=
        { hom := (gcgwhForgetToTop G).map iso.inv.hom
          w := fun n ↦ by
            dsimp
            rw [← Functor.map_comp, iso.inv.w] }
      hom_inv_id := by
        ext x
        exact ConcreteCategory.congr_hom
          ((gcgwhForgetToTop G).congr_map (congrArg CoconeMorphism.hom iso.hom_inv_id)) x
      inv_hom_id := by
        ext x
        exact ConcreteCategory.congr_hom
          ((gcgwhForgetToTop G).congr_map (congrArg CoconeMorphism.hom iso.inv_hom_id)) x }
  have hc₀Top : (gcgwhForgetToTop G).mapCocone c₀ ≅ gcgwhSeqColimitTopCocone Y :=
    Cocone.ext
      (TopCat.isoOfHomeo
        { toFun := id
          invFun := id
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := continuous_id
          continuous_invFun := continuous_id })
      fun n ↦ by
        ext x
        rfl
  exact IsColimit.ofIsoColimit
    (IsColimit.ofIsoColimit (gcgwhSeqColimitIsColimitTop Y) hc₀Top.symm) hisoTop

/-- Taking `H`-fixed points commutes with sequential colimits of closed `G`-inclusions in
`GCGWHObj.{u, u} G`. -/
noncomputable def isColimit_gcgwhFixedPointFunctor_mapCocone [CompactSpace G] [T2Space G]
    (H : Subgroup G) (Y : ℕ ⥤ GCGWHObj.{u, u} G)
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (Y.map (homOfLE (Nat.le_succ n)))))
    (c : Cocone Y) (hc : IsColimit c) :
    IsColimit ((gcgwhFixedPointFunctor H).mapCocone c) := by
  have hcTop : IsColimit ((gcgwhForgetToTop G).mapCocone c) :=
    isColimit_gcgwhForgetToTop_mapCocone Y hstep c hc
  let _ : ∀ n : ℕ, MulAction G ((Y ⋙ gcgwhForgetToTop G).obj n) := fun n ↦ (Y.obj n).mulAction
  let _ : MulAction G ((gcgwhForgetToTop G).mapCocone c).pt := c.pt.mulAction
  have hstepG : ∀ (n : ℕ) (g : G) (x : (Y ⋙ gcgwhForgetToTop G).obj n),
      (Y ⋙ gcgwhForgetToTop G).map (homOfLE (Nat.le_succ n)) ((Y.obj n).mulAction.smul g x) =
        (Y.obj (n + 1)).mulAction.smul g
          ((Y ⋙ gcgwhForgetToTop G).map (homOfLE (Nat.le_succ n)) x) :=
    fun n g x ↦ EquivariantMap.map_smul _ g x
  have hcG : ∀ (n : ℕ) (g : G) (x : (Y ⋙ gcgwhForgetToTop G).obj n),
      let ι : (Y ⋙ gcgwhForgetToTop G).obj n → ((gcgwhForgetToTop G).mapCocone c).pt :=
        (((gcgwhForgetToTop G).mapCocone c).ι.app n).hom
      ι ((Y.obj n).mulAction.smul g x) = c.pt.mulAction.smul g (ι x) :=
    fun n g x ↦ EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (c.ι.app n)) g x
  have hfp :=
    @isColimit_fixedPointsCocone G _ H (Y ⋙ gcgwhForgetToTop G)
      (fun n ↦ (Y.obj n).mulAction) hstepG
      ((gcgwhForgetToTop G).mapCocone c) hcTop
      (fun n ↦ inferInstanceAs (UCGWHSpace.{u} (Y.obj n)))
      (fun n ↦ inferInstanceAs (ContinuousConstSMul G (Y.obj n)))
      c.pt.mulAction hcG hstep
  have hiso : fixedPointsCocone H (Y ⋙ gcgwhForgetToTop G) hstepG
      ((gcgwhForgetToTop G).mapCocone c) hcG ≅
      (gcgwhFixedPointFunctor H).mapCocone c :=
    Cocone.ext
      (TopCat.isoOfHomeo
        { toFun := id
          invFun := id
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := continuous_id
          continuous_invFun := continuous_id })
      fun n ↦ by
        ext x
        rfl
  exact IsColimit.ofIsoColimit hfp hiso

end GCGWHSequentialColimits

/-! ### 3. Proposition 3.10, Corollary 3.13,
and Proposition 3.14 -/

section HomotopyColimitMainTheorems

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **Proposition 3.10**: Let `X_0 → X_1 → ⋯` be a sequence of `G`-CGWH spaces
along closed `G`-inclusions. For any projective cofibrant replacement `w : CX ⟶ X` and colimit
cocones `cCX`, `cX` in `GCGWHObj.{u, u} G`:
1. The induced map `colim_{n ∈ ℕ} CX_n ⟶ colim_{n ∈ ℕ} X_n` is a `G`-weak homotopy equivalence
   (`standardGWeakEquivalences G`).
2. `cX.pt` is isomorphic in `Ho(G-CGWH)` to the sequential homotopy colimit of `X`. -/
theorem colimit_map_mem_standardGWeakEquivalences_of_isClosedEmbedding
    [CompactSpace G] [T2Space G]
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    (hF0 : fibrations (GCGWHObj.{u, u} G) = standardGFibrations G)
    [ModelCategory (ℕ ⥤ GCGWHObj.{u, u} G)]
    (hW : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) =
      (weakEquivalences (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (hF : fibrations (ℕ ⥤ GCGWHObj.{u, u} G) =
      (fibrations (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (X : ℕ ⥤ GCGWHObj.{u, u} G)
    (hstepX : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ n)))))
    {CX : ℕ ⥤ GCGWHObj.{u, u} G} [IsCofibrant CX]
    (w : CX ⟶ X) (hw : WeakEquivalence w)
    (cCX : Cocone CX) (hcCX : IsColimit cCX)
    (cX : Cocone X) (hcX : IsColimit cX) :
    standardGWeakEquivalences G (hcCX.desc { pt := cX.pt, ι := w ≫ cX.ι }) := by
  have hstepCX : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) :=
    isClosedEmbedding_step_of_projective_isCofibrant hW0 hF0 hW hF CX
  have hw_app : ∀ n : ℕ, standardGWeakEquivalences G (w.app n) := by
    have h1 : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) w := (weakEquivalence_iff w).mp hw
    rw [hW, hW0] at h1
    exact h1
  intro H hH
  let CXH := CX ⋙ gcgwhFixedPointFunctor H
  let XH := X ⋙ gcgwhFixedPointFunctor H
  let cCXH := (gcgwhFixedPointFunctor H).mapCocone cCX
  let cXH := (gcgwhFixedPointFunctor H).mapCocone cX
  have hcCXH : IsColimit cCXH := isColimit_gcgwhFixedPointFunctor_mapCocone H CX hstepCX cCX hcCX
  have hcXH : IsColimit cXH := isColimit_gcgwhFixedPointFunctor_mapCocone H X hstepX cX hcX
  have _ : ∀ n : ℕ, T1Space (CXH.obj n) := fun n ↦
    @UWeakHausdorffSpace.instT1SpaceOfUWeakHausdorffSpace _ _
      (isClosed_fixedPoints_of_uCGWHSpace (X := CX.obj n) H).uCGWHSpace.toUWeakHausdorffSpace
  have _ : ∀ n : ℕ, T1Space (XH.obj n) := fun n ↦
    @UWeakHausdorffSpace.instT1SpaceOfUWeakHausdorffSpace _ _
      (isClosed_fixedPoints_of_uCGWHSpace (X := X.obj n) H).uCGWHSpace.toUWeakHausdorffSpace
  let _ : ∀ n : ℕ, MulAction G ((CX ⋙ gcgwhForgetToTop G).obj n) := fun n ↦ (CX.obj n).mulAction
  let _ : ∀ n : ℕ, MulAction G ((X ⋙ gcgwhForgetToTop G).obj n) := fun n ↦ (X.obj n).mulAction
  have hstepCXH : ∀ n : ℕ, Topology.IsClosedEmbedding (CXH.map (homOfLE (Nat.le_succ n))) :=
    @isClosedEmbedding_fixedPointsDiagram_step G _ H (CX ⋙ gcgwhForgetToTop G)
      (fun n ↦ (CX.obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul _ g x) hstepCX
  have hstepXH : ∀ n : ℕ, Topology.IsClosedEmbedding (XH.map (homOfLE (Nat.le_succ n))) :=
    @isClosedEmbedding_fixedPointsDiagram_step G _ H (X ⋙ gcgwhForgetToTop G)
      (fun n ↦ (X.obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul _ g x) hstepX
  let wH : CXH ⟶ XH := Functor.whiskerRight w (gcgwhFixedPointFunctor H)
  have hwH : ∀ n : ℕ, (wH.app n).hom.IsWeakHomotopyEquivalence :=
    fun n ↦ hw_app n H hH
  have hcolimWHE :=
    isWeakHomotopyEquivalence_colimit_map hstepCXH hstepXH cCXH hcCXH cXH hcXH wH hwH
  let fH : cCXH.pt ⟶ cXH.pt :=
    TopCat.ofHom
      ((GCGWHHom.toEquivariantMap (hcCX.desc { pt := cX.pt, ι := w ≫ cX.ι })).fixedPointMap H)
  have hdesc_eq : fH = hcCXH.desc { pt := cXH.pt, ι := wH ≫ cXH.ι } := by
    apply hcCXH.hom_ext
    intro n
    rw [hcCXH.fac]
    ext x
    have hfac := congrArg (fun u : CX.obj n ⟶ cX.pt ↦ GCGWHHom.toEquivariantMap u x.1)
      (hcCX.fac { pt := cX.pt, ι := w ≫ cX.ι } n)
    exact Subtype.ext hfac
  have hcolimWHE' : fH.hom.IsWeakHomotopyEquivalence := by
    rw [hdesc_eq]
    exact hcolimWHE
  exact hcolimWHE'

/-- **Proposition 3.10 (homotopy-category isomorphism)**: For a sequence `X` of
`G`-CGWH spaces along closed `G`-inclusions, `(hocolimFunctor ...).obj (L₁.obj X) ≅ L₂.obj cX.pt`
in `Ho(G-CGWH)`. -/
noncomputable def isColimit_homotopyColimit_of_isClosedEmbedding
    [CompactSpace G] [T2Space G]
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    (hF0 : fibrations (GCGWHObj.{u, u} G) = standardGFibrations G)
    [HasColimitsOfShape ℕ (GCGWHObj.{u, u} G)]
    [ModelCategory (ℕ ⥤ GCGWHObj.{u, u} G)]
    (hW : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) =
      (weakEquivalences (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (hF : fibrations (ℕ ⥤ GCGWHObj.{u, u} G) =
      (fibrations (GCGWHObj.{u, u} G)).functorCategory ℕ)
    {H₁ : Type*} [Category H₁] {H₂ : Type*} [Category H₂]
    (L₁ : (ℕ ⥤ GCGWHObj.{u, u} G) ⥤ H₁)
    [L₁.IsLocalization (weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G))]
    (L₂ : GCGWHObj.{u, u} G ⥤ H₂) [L₂.IsLocalization (weakEquivalences (GCGWHObj.{u, u} G))]
    (X : ℕ ⥤ GCGWHObj.{u, u} G)
    (hstepX : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ n)))))
    {CX : ℕ ⥤ GCGWHObj.{u, u} G} [IsCofibrant CX]
    (w : CX ⟶ X) (hw : WeakEquivalence w)
    (cX : Cocone X) (hcX : IsColimit cX) :
    (hocolimFunctor hW hF L₁ L₂).obj (L₁.obj X) ≅ L₂.obj cX.pt := by
  let cCX : Cocone CX :=
    { pt := Limits.colimit CX
      ι := { app := fun n ↦ Limits.colimit.ι CX n } }
  let hcCX : IsColimit cCX := Limits.colimit.isColimit CX
  have hcolim_std : standardGWeakEquivalences G (hcCX.desc { pt := cX.pt, ι := w ≫ cX.ι }) :=
    colimit_map_mem_standardGWeakEquivalences_of_isClosedEmbedding
      hW0 hF0 hW hF X hstepX w hw cCX hcCX cX hcX
  have hcolim_we : WeakEquivalence (hcCX.desc { pt := cX.pt, ι := w ≫ cX.ι }) := by
    rw [weakEquivalence_iff, hW0]
    exact hcolim_std
  have hwe_iso : IsIso (L₂.map (hcCX.desc { pt := cX.pt, ι := w ≫ cX.ι })) :=
    Localization.inverts L₂ (weakEquivalences (GCGWHObj.{u, u} G)) _
      ((weakEquivalence_iff _).mp hcolim_we)
  exact (hocolimFunctor_obj_iso_of_isCofibrant hW hF L₁ L₂ w) ≪≫
    asIso (L₂.map (hcCX.desc { pt := cX.pt, ι := w ≫ cX.ι }))

/-- Canonical cocone on `EquivariantMap H K (colim_{n ∈ ℕ} CX_n)` induced by a colimit cocone `cCX`
of a sequential diagram `CX : ℕ ⥤ GCGWHObj.{u, u} G`. -/
@[expose]
def hocolimConjMapCocone
    (K : CompHaus.{u}) [MulAction G K]
    (CX : ℕ ⥤ GCGWHObj.{u, u} G) (cCX : Cocone CX) (H : Subgroup G) :
    Cocone (@equivariantMapTopDiagram G _ K _ _ (CX ⋙ gcgwhForgetToTop G)
      (fun n ↦ (CX.obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) g x) H) :=
  let : ∀ n : ℕ, MulAction G ((CX ⋙ gcgwhForgetToTop G).obj n) := fun n ↦ (CX.obj n).mulAction
  let : MulAction G ((gcgwhForgetToTop G).mapCocone cCX).pt := cCX.pt.mulAction
  { pt := TopCat.of (EquivariantMap H K ((gcgwhForgetToTop G).mapCocone cCX).pt)
    ι :=
      { app := fun n ↦
          TopCat.ofHom
            ⟨fun f : EquivariantMap H K ((CX ⋙ gcgwhForgetToTop G).obj n) ↦
              { toContinuousMap := (((gcgwhForgetToTop G).mapCocone cCX).ι.app n).hom.comp
                  f.toContinuousMap
                map_smul' := fun h k ↦ by
                  have hcGn : (((gcgwhForgetToTop G).mapCocone cCX).ι.app n).hom
                      ((CX.obj n).mulAction.smul (h : G) (f.toContinuousMap k)) =
                      cCX.pt.mulAction.smul (h : G)
                        ((((gcgwhForgetToTop G).mapCocone cCX).ι.app n).hom
                          (f.toContinuousMap k)) :=
                    EquivariantMap.map_smul
                      (GCGWHHom.toEquivariantMap (cCX.ι.app n)) (h : G) (f.toContinuousMap k)
                  change (((gcgwhForgetToTop G).mapCocone cCX).ι.app n).hom
                      (f.toContinuousMap ((h : G) • k)) =
                    cCX.pt.mulAction.smul (h : G)
                      ((((gcgwhForgetToTop G).mapCocone cCX).ι.app n).hom (f.toContinuousMap k))
                  rw [← hcGn]
                  exact congrArg (((gcgwhForgetToTop G).mapCocone cCX).ι.app n) (f.map_smul h k) },
             by
               rw [continuous_induced_rng]
               exact (ContinuousMap.continuous_postcomp
                 (((gcgwhForgetToTop G).mapCocone cCX).ι.app n).hom).comp
                 continuous_induced_dom⟩
        naturality := fun {m n} f ↦ by
          ext g
          dsimp
          let _ : MulAction G ((gcgwhForgetToTop G).obj cCX.pt) := cCX.pt.mulAction
          let _ : MulAction G ((gcgwhForgetToTop G).obj (CX.obj m)) := (CX.obj m).mulAction
          let g' : EquivariantMap H K ((gcgwhForgetToTop G).obj (CX.obj m)) := g
          refine EquivariantMap.ext fun k ↦ ?_
          exact ConcreteCategory.congr_hom (((gcgwhForgetToTop G).mapCocone cCX).w f) (g' k) } }

/-- Comparison map `colim_{n ∈ ℕ} Map_H(K, CX_n) → Map_H(K, colim_{n ∈ ℕ} CX_n)` for a
projectively cofibrant sequential diagram `CX` is a weak homotopy equivalence for every subgroup
`H ≤ G`. -/
theorem hocolim_conjMap_weakEquivalence
    [CompactSpace G] [T2Space G]
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    (hF0 : fibrations (GCGWHObj.{u, u} G) = standardGFibrations G)
    [ModelCategory (ℕ ⥤ GCGWHObj.{u, u} G)]
    (hW : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) =
      (weakEquivalences (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (hF : fibrations (ℕ ⥤ GCGWHObj.{u, u} G) =
      (fibrations (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (K : CompHaus.{u}) [MulAction G K]
    (CX : ℕ ⥤ GCGWHObj.{u, u} G) [IsCofibrant CX]
    (cCX : Cocone CX) (hcCX : IsColimit cCX)
    (H : Subgroup G)
    (mcH : Cocone (@equivariantMapTopDiagram G _ K _ _ (CX ⋙ gcgwhForgetToTop G)
      (fun n ↦ (CX.obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) g x) H))
    (hmcH : IsColimit mcH) :
    (hmcH.desc (hocolimConjMapCocone K CX cCX H)).hom.IsWeakHomotopyEquivalence := by
  have hstepCX : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) :=
    isClosedEmbedding_step_of_projective_isCofibrant hW0 hF0 hW hF CX
  have hcCXTop : IsColimit ((gcgwhForgetToTop G).mapCocone cCX) :=
    isColimit_gcgwhForgetToTop_mapCocone CX hstepCX cCX hcCX
  exact @corollary_3_12_isWeakHomotopyEquivalence G _ K _
    (CX ⋙ gcgwhForgetToTop G)
    (fun n ↦ inferInstanceAs (UCGWHSpace.{u} (CX.obj n)))
    (fun n ↦ (CX.obj n).mulAction)
    (fun n g x ↦ EquivariantMap.map_smul
      (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) g x)
    ((gcgwhForgetToTop G).mapCocone cCX) hcCXTop cCX.pt.mulAction
    (fun n g x ↦ EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (cCX.ι.app n)) g x)
    hstepCX H mcH hmcH

/-- Levelwise isomorphism `π_k^H(CX_n, cx_n) ≃ π_k^H(X_n, w_n(cx_n))` induced by a `G`-weak
homotopy equivalence `w_n : CX_n ⟶ X_n`. -/
noncomputable def equivariantHomotopyGroup_levelwiseEquiv
    (k : ℕ) (H : Subgroup G) (hH : IsClosed (H : Set G))
    {A B : GCGWHObj.{u, u} G} (f : A ⟶ B) (hf : standardGWeakEquivalences G f)
    (x₀ : MulAction.fixedPoints G A) :
    equivariantHomotopyGroup H A k x₀ ≃
      equivariantHomotopyGroup H B k
        ⟨GCGWHHom.toEquivariantMap f x₀.1, fun g ↦
          (EquivariantMap.map_smul (GCGWHHom.toEquivariantMap f) g x₀.1).symm.trans
            (congrArg (GCGWHHom.toEquivariantMap f) (x₀.2 g))⟩ :=
  Equiv.ofBijective
    (equivariantHomotopyGroupMap k H (GCGWHHom.toEquivariantMap f) x₀)
    ((hf H hH).bijective k ⟨x₀.1, fun h ↦ x₀.2 h⟩)

/-- Natural isomorphism between sequential equivariant homotopy group diagrams
`π_k^H(CX_n, cx_n) ≅ π_k^H(X_n, w_n(cx_n))` induced by a levelwise `G`-weak homotopy
equivalence `w : CX ⟶ X`. -/
noncomputable def equivariantHomotopyGroupNatIso
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    [ModelCategory (ℕ ⥤ GCGWHObj.{u, u} G)]
    (hW : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) =
      (weakEquivalences (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (k : ℕ) (H : Subgroup G) (hH : IsClosed (H : Set G))
    {CX X : ℕ ⥤ GCGWHObj.{u, u} G}
    (w : CX ⟶ X) (hw : WeakEquivalence w)
    (cx₀ : MulAction.fixedPoints G (CX.obj 0)) :
    @equivariantHomotopyGroupDiagram G _ k H (CX ⋙ gcgwhForgetToTop G)
      (fun n ↦ (CX.obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) g x) cx₀ ≅
    @equivariantHomotopyGroupDiagram G _ k H (X ⋙ gcgwhForgetToTop G)
      (fun n ↦ (X.obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ n)))) g x)
      ⟨GCGWHHom.toEquivariantMap (w.app 0) cx₀.1, fun g ↦
        (EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (w.app 0)) g cx₀.1).symm.trans
          (congrArg (GCGWHHom.toEquivariantMap (w.app 0)) (cx₀.2 g))⟩ := by
  have hw_app : ∀ n : ℕ, standardGWeakEquivalences G (w.app n) := by
    have h1 : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) w := (weakEquivalence_iff w).mp hw
    rw [hW, hW0] at h1
    exact h1
  let hstepCXG : ∀ (n : ℕ) (g : G) (x : (CX ⋙ gcgwhForgetToTop G).obj n),
      (CX ⋙ gcgwhForgetToTop G).map (homOfLE (Nat.le_succ n))
        ((CX.obj n).mulAction.smul g x) =
      (CX.obj (n + 1)).mulAction.smul g
        ((CX ⋙ gcgwhForgetToTop G).map (homOfLE (Nat.le_succ n)) x) :=
    fun n g x ↦ EquivariantMap.map_smul
      (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) g x
  let hstepXG : ∀ (n : ℕ) (g : G) (x : (X ⋙ gcgwhForgetToTop G).obj n),
      (X ⋙ gcgwhForgetToTop G).map (homOfLE (Nat.le_succ n))
        ((X.obj n).mulAction.smul g x) =
      (X.obj (n + 1)).mulAction.smul g
        ((X ⋙ gcgwhForgetToTop G).map (homOfLE (Nat.le_succ n)) x) :=
    fun n g x ↦ EquivariantMap.map_smul
      (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ n)))) g x
  let wx₀ : MulAction.fixedPoints G (X.obj 0) :=
    ⟨GCGWHHom.toEquivariantMap (w.app 0) cx₀.1, fun g ↦
      (EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (w.app 0)) g cx₀.1).symm.trans
        (congrArg (GCGWHHom.toEquivariantMap (w.app 0)) (cx₀.2 g))⟩
  have hpt : ∀ n : ℕ,
      (GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H
        ⟨(@stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
          (fun m ↦ (CX.obj m).mulAction) hstepCXG cx₀ n).1,
         fun h ↦ (@stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
          (fun m ↦ (CX.obj m).mulAction) hstepCXG cx₀ n).2 h⟩ =
        ⟨(@stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
          (fun m ↦ (X.obj m).mulAction) hstepXG wx₀ n).1,
         fun h ↦ (@stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
          (fun m ↦ (X.obj m).mulAction) hstepXG wx₀ n).2 h⟩ := by
    intro n
    apply Subtype.ext
    exact congrArg (fun u : CX.obj 0 ⟶ X.obj n ↦ GCGWHHom.toEquivariantMap u cx₀.1)
      (w.naturality (homOfLE (Nat.zero_le n)))
  let _ : ∀ n : ℕ, MulAction G ((CX ⋙ gcgwhForgetToTop G).obj n) := fun n ↦ (CX.obj n).mulAction
  let _ : ∀ n : ℕ, MulAction G ((X ⋙ gcgwhForgetToTop G).obj n) := fun n ↦ (X.obj n).mulAction
  refine NatIso.ofComponents (fun n ↦ Equiv.toIso ?_) (fun {m n} f ↦ ?_)
  · let ptCXn : MulAction.fixedPoints H ((CX ⋙ gcgwhForgetToTop G).obj n) :=
      ⟨(@stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
        (fun m ↦ (CX.obj m).mulAction) hstepCXG cx₀ n).1,
       fun h ↦ (@stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
        (fun m ↦ (CX.obj m).mulAction) hstepCXG cx₀ n).2 h⟩
    let ptXn : MulAction.fixedPoints H ((X ⋙ gcgwhForgetToTop G).obj n) :=
      ⟨(@stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
        (fun m ↦ (X.obj m).mulAction) hstepXG wx₀ n).1,
       fun h ↦ (@stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
        (fun m ↦ (X.obj m).mulAction) hstepXG wx₀ n).2 h⟩
    have hptn : ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H) ptCXn = ptXn := hpt n
    have hbij : Function.Bijective
        (HomotopyGroup.map (N := Fin k)
          ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H) rfl) :=
      (hw_app n H hH).bijective k ptCXn
    have heqP : ∀ {y₁ y₂ : MulAction.fixedPoints H ((X ⋙ gcgwhForgetToTop G).obj n)}
        (hy : y₁ = y₂)
        (hx : ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H) ptCXn = y₁)
        (b : HomotopyGroup (Fin k) (MulAction.fixedPoints H ((CX ⋙ gcgwhForgetToTop G).obj n))
          ptCXn),
        Equiv.cast (congrArg
          (fun p : MulAction.fixedPoints H ((X ⋙ gcgwhForgetToTop G).obj n) ↦
            HomotopyGroup (Fin k) (MulAction.fixedPoints H ((X ⋙ gcgwhForgetToTop G).obj n)) p)
          hy)
          (HomotopyGroup.map ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H) hx b) =
        HomotopyGroup.map ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H)
          (hx.trans hy) b := by
      intro y₁ y₂ hy hx b
      subst hy
      rfl
    have hEqFn :
        ((Equiv.cast (congrArg
          (fun p : MulAction.fixedPoints H ((X ⋙ gcgwhForgetToTop G).obj n) ↦
            HomotopyGroup (Fin k) (MulAction.fixedPoints H ((X ⋙ gcgwhForgetToTop G).obj n)) p)
          hptn) : _ → _) ∘
          HomotopyGroup.map (N := Fin k)
            ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H) rfl) =
        HomotopyGroup.map ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H) hptn :=
      funext fun a ↦ heqP hptn rfl a
    have hbij_target :
        Function.Bijective
          (HomotopyGroup.map ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H) hptn) :=
      hEqFn ▸ (Equiv.bijective _).comp hbij
    exact Equiv.ofBijective
      (HomotopyGroup.map ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H) hptn)
      hbij_target
  · ext α
    have hmap_eq :
        (((@fixedPointsDiagram G _ H (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction) hstepXG).map f).hom).comp
          ((GCGWHHom.toEquivariantMap (w.app m)).fixedPointMap H) =
        ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H).comp
          (((@fixedPointsDiagram G _ H (CX ⋙ gcgwhForgetToTop G)
            (fun r ↦ (CX.obj r).mulAction) hstepCXG).map f).hom) := by
      ext z
      apply Subtype.ext
      exact congrArg (fun u : CX.obj m ⟶ X.obj n ↦ GCGWHHom.toEquivariantMap u z.1)
        (w.naturality f).symm
    have hbaseCX :
        (((@fixedPointsDiagram G _ H (CX ⋙ gcgwhForgetToTop G)
          (fun r ↦ (CX.obj r).mulAction) hstepCXG).map f).hom)
          ⟨(@stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
            (fun r ↦ (CX.obj r).mulAction) hstepCXG cx₀ m).1,
           fun h ↦ (@stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
            (fun r ↦ (CX.obj r).mulAction) hstepCXG cx₀ m).2 h⟩ =
        ⟨(@stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
          (fun r ↦ (CX.obj r).mulAction) hstepCXG cx₀ n).1,
         fun h ↦ (@stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
          (fun r ↦ (CX.obj r).mulAction) hstepCXG cx₀ n).2 h⟩ := by
      apply Subtype.ext
      have hle : m ≤ n := leOfHom f
      have heq : f = homOfLE hle := Subsingleton.elim _ _
      subst heq
      change (CX ⋙ gcgwhForgetToTop G).map (homOfLE hle)
          ((CX ⋙ gcgwhForgetToTop G).map (homOfLE (Nat.zero_le m)) cx₀.1) =
        (CX ⋙ gcgwhForgetToTop G).map (homOfLE (Nat.zero_le n)) cx₀.1
      have hcomp : homOfLE (Nat.zero_le m) ≫ homOfLE hle = homOfLE (Nat.zero_le n) := rfl
      rw [← hcomp, Functor.map_comp]
      rfl
    have hbaseX :
        (((@fixedPointsDiagram G _ H (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction) hstepXG).map f).hom)
          ⟨(@stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
            (fun r ↦ (X.obj r).mulAction) hstepXG wx₀ m).1,
           fun h ↦ (@stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
            (fun r ↦ (X.obj r).mulAction) hstepXG wx₀ m).2 h⟩ =
        ⟨(@stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction) hstepXG wx₀ n).1,
         fun h ↦ (@stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction) hstepXG wx₀ n).2 h⟩ := by
      apply Subtype.ext
      have hle : m ≤ n := leOfHom f
      have heq : f = homOfLE hle := Subsingleton.elim _ _
      subst heq
      change (X ⋙ gcgwhForgetToTop G).map (homOfLE hle)
          ((X ⋙ gcgwhForgetToTop G).map (homOfLE (Nat.zero_le m)) wx₀.1) =
        (X ⋙ gcgwhForgetToTop G).map (homOfLE (Nat.zero_le n)) wx₀.1
      have hcomp : homOfLE (Nat.zero_le m) ≫ homOfLE hle = homOfLE (Nat.zero_le n) := rfl
      rw [← hcomp, Functor.map_comp]
      rfl
    have hcomp_baseL :
        ((((@fixedPointsDiagram G _ H (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction) hstepXG).map f).hom).comp
          ((GCGWHHom.toEquivariantMap (w.app m)).fixedPointMap H))
          ⟨(@stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
            (fun r ↦ (CX.obj r).mulAction) hstepCXG cx₀ m).1,
           fun h ↦ (@stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
            (fun r ↦ (CX.obj r).mulAction) hstepCXG cx₀ m).2 h⟩ =
        ⟨(@stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction) hstepXG wx₀ n).1,
         fun h ↦ (@stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction) hstepXG wx₀ n).2 h⟩ :=
      (congrArg
        (((@fixedPointsDiagram G _ H (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction) hstepXG).map f).hom) (hpt m)).trans hbaseX
    have hcomp_baseR :
        (((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H).comp
          (((@fixedPointsDiagram G _ H (CX ⋙ gcgwhForgetToTop G)
            (fun r ↦ (CX.obj r).mulAction) hstepCXG).map f).hom))
          ⟨(@stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
            (fun r ↦ (CX.obj r).mulAction) hstepCXG cx₀ m).1,
           fun h ↦ (@stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
            (fun r ↦ (CX.obj r).mulAction) hstepCXG cx₀ m).2 h⟩ =
        ⟨(@stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction) hstepXG wx₀ n).1,
         fun h ↦ (@stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction) hstepXG wx₀ n).2 h⟩ :=
      (congrArg ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H) hbaseCX).trans (hpt n)
    have h1 := HomotopyGroup.map_comp_apply
      ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H) (hpt n)
      (((@fixedPointsDiagram G _ H (CX ⋙ gcgwhForgetToTop G)
        (fun r ↦ (CX.obj r).mulAction) hstepCXG).map f).hom) hbaseCX α
    have h2 := HomotopyGroup.map_comp_apply
      (((@fixedPointsDiagram G _ H (X ⋙ gcgwhForgetToTop G)
        (fun r ↦ (X.obj r).mulAction) hstepXG).map f).hom) hbaseX
      ((GCGWHHom.toEquivariantMap (w.app m)).fixedPointMap H) (hpt m) α
    have h3 := HomotopyGroup.map_congr hmap_eq hcomp_baseL hcomp_baseR α
    change
      HomotopyGroup.map ((GCGWHHom.toEquivariantMap (w.app n)).fixedPointMap H) (hpt n)
        (HomotopyGroup.map
          (((@fixedPointsDiagram G _ H (CX ⋙ gcgwhForgetToTop G)
            (fun r ↦ (CX.obj r).mulAction) hstepCXG).map f).hom) hbaseCX α) =
      HomotopyGroup.map
        (((@fixedPointsDiagram G _ H (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction) hstepXG).map f).hom) hbaseX
        (HomotopyGroup.map ((GCGWHHom.toEquivariantMap (w.app m)).fixedPointMap H) (hpt m) α)
    rw [h1, h2]
    exact h3.symm

/-- Basepoint `x_∞ ∈ (colim_{n ∈ ℕ} CX_n)^G` pushed forward from `cx₀ ∈ (CX_0)^G`. -/
def colimitFixedBasepointGCGWH
    (CX : ℕ ⥤ GCGWHObj.{u, u} G) (cCX : Cocone CX)
    (cx₀ : MulAction.fixedPoints G (CX.obj 0)) :
    MulAction.fixedPoints G cCX.pt :=
  let : ∀ n : ℕ, MulAction G ((CX ⋙ gcgwhForgetToTop G).obj n) := fun n ↦ (CX.obj n).mulAction
  let : MulAction G ((gcgwhForgetToTop G).mapCocone cCX).pt := cCX.pt.mulAction
  @colimitFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
    (fun n ↦ (CX.obj n).mulAction)
    ((gcgwhForgetToTop G).mapCocone cCX)
    cCX.pt.mulAction
    (fun n g x ↦ EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (cCX.ι.app n)) g x)
    cx₀

/-- **Proposition 3.14**: For any sequence `X_0 → X_1 → ⋯` of `G`-CGWH spaces,
any projective cofibrant replacement `w : CX ⟶ X`, any colimit cocone `cCX` of `CX` (modeling
`hocolim_{n ∈ ℕ} X_n`), any closed subgroup `H ≤ G`, and any `k ≥ 0`, there is a canonical
bijection `colim_{n ∈ ℕ} π_k^H(X_n) ≃ π_k^H(hocolim_{n ∈ ℕ} X_n)`. -/
noncomputable def colimitToHocolimEquivariantHomotopyGroupEquiv
    [CompactSpace G] [T2Space G]
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    (hF0 : fibrations (GCGWHObj.{u, u} G) = standardGFibrations G)
    [ModelCategory (ℕ ⥤ GCGWHObj.{u, u} G)]
    (hW : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) =
      (weakEquivalences (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (hF : fibrations (ℕ ⥤ GCGWHObj.{u, u} G) =
      (fibrations (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (k : ℕ) (H : Subgroup G) (hH : IsClosed (H : Set G))
    (X : ℕ ⥤ GCGWHObj.{u, u} G)
    {CX : ℕ ⥤ GCGWHObj.{u, u} G} [IsCofibrant CX]
    (w : CX ⟶ X) (hw : WeakEquivalence w)
    (cCX : Cocone CX) (hcCX : IsColimit cCX)
    (cx₀ : MulAction.fixedPoints G (CX.obj 0))
    (pX : Cocone (@equivariantHomotopyGroupDiagram G _ k H (X ⋙ gcgwhForgetToTop G)
      (fun n ↦ (X.obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ n)))) g x)
      ⟨GCGWHHom.toEquivariantMap (w.app 0) cx₀.1, fun g ↦
        (EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (w.app 0)) g cx₀.1).symm.trans
          (congrArg (GCGWHHom.toEquivariantMap (w.app 0)) (cx₀.2 g))⟩))
    (hpX : IsColimit pX) :
    pX.pt ≃ equivariantHomotopyGroup H cCX.pt k (colimitFixedBasepointGCGWH CX cCX cx₀) := by
  let αIso := equivariantHomotopyGroupNatIso hW0 hW k H hH w hw cx₀
  let pcCX : Cocone (@equivariantHomotopyGroupDiagram G _ k H (CX ⋙ gcgwhForgetToTop G)
      (fun n ↦ (CX.obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) g x) cx₀) :=
    { pt := Limits.colimit _
      ι := { app := fun n ↦ Limits.colimit.ι _ n } }
  let hpcCX : IsColimit pcCX := Limits.colimit.isColimit _
  have hcolimIso : pX.pt ≅ pcCX.pt :=
    (hpX.coconePointUniqueUpToIso (Limits.colimit.isColimit _)) ≪≫
      (HasColimit.isoOfNatIso αIso).symm
  have hstepCX : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) :=
    isClosedEmbedding_step_of_projective_isCofibrant hW0 hF0 hW hF CX
  have hcCXTop : IsColimit ((gcgwhForgetToTop G).mapCocone cCX) :=
    isColimit_gcgwhForgetToTop_mapCocone CX hstepCX cCX hcCX
  exact hcolimIso.toEquiv.trans
    (@colimitToEquivariantHomotopyGroupEquiv G _ k H
      (CX ⋙ gcgwhForgetToTop G)
      (fun n ↦ (CX.obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) g x)
      ((gcgwhForgetToTop G).mapCocone cCX) hcCXTop
      (fun n ↦ inferInstanceAs (UCGWHSpace.{u} (CX.obj n)))
      (fun n ↦ inferInstanceAs (ContinuousConstSMul G (CX.obj n)))
      cCX.pt.mulAction
      (fun n g x ↦ EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (cCX.ι.app n)) g x)
      hstepCX cx₀ pcCX hpcCX)

/-- For `k = m + 1 ≥ 1`, each stage component of `colimitToHocolimEquivariantHomotopyGroupEquiv`
preserves group multiplication, so Proposition 3.14 is a group isomorphism on
every stage. -/
theorem colimitToHocolimEquivariantHomotopyGroupEquiv_ι_app_mul
    [CompactSpace G] [T2Space G]
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    (hF0 : fibrations (GCGWHObj.{u, u} G) = standardGFibrations G)
    [ModelCategory (ℕ ⥤ GCGWHObj.{u, u} G)]
    (hW : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) =
      (weakEquivalences (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (hF : fibrations (ℕ ⥤ GCGWHObj.{u, u} G) =
      (fibrations (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (m : ℕ) (H : Subgroup G) (hH : IsClosed (H : Set G))
    (X : ℕ ⥤ GCGWHObj.{u, u} G)
    {CX : ℕ ⥤ GCGWHObj.{u, u} G} [IsCofibrant CX]
    (w : CX ⟶ X) (hw : WeakEquivalence w)
    (cCX : Cocone CX) (hcCX : IsColimit cCX)
    (cx₀ : MulAction.fixedPoints G (CX.obj 0))
    (pX : Cocone (@equivariantHomotopyGroupDiagram G _ (m + 1) H (X ⋙ gcgwhForgetToTop G)
      (fun n ↦ (X.obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ n)))) g x)
      ⟨GCGWHHom.toEquivariantMap (w.app 0) cx₀.1, fun g ↦
        (EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (w.app 0)) g cx₀.1).symm.trans
          (congrArg (GCGWHHom.toEquivariantMap (w.app 0)) (cx₀.2 g))⟩))
    (hpX : IsColimit pX)
    (n : ℕ)
    (α β : equivariantHomotopyGroup H (X.obj n) (m + 1)
      (show MulAction.fixedPoints G (X.obj n) from
        @stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction)
          (fun r g x ↦ EquivariantMap.map_smul
            (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ r)))) g x)
          ⟨GCGWHHom.toEquivariantMap (w.app 0) cx₀.1, fun g ↦
            (EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (w.app 0)) g cx₀.1).symm.trans
              (congrArg (GCGWHHom.toEquivariantMap (w.app 0)) (cx₀.2 g))⟩ n)) :
    let e := colimitToHocolimEquivariantHomotopyGroupEquiv hW0 hF0 hW hF (m + 1) H hH X
      w hw cCX hcCX cx₀ pX hpX
    e (pX.ι.app n (α * β)) = e (pX.ι.app n α) * e (pX.ι.app n β) := by
  intro e
  let αIso := equivariantHomotopyGroupNatIso hW0 hW (m + 1) H hH w hw cx₀
  let pcCX : Cocone (@equivariantHomotopyGroupDiagram G _ (m + 1) H (CX ⋙ gcgwhForgetToTop G)
      (fun r ↦ (CX.obj r).mulAction)
      (fun r g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ r)))) g x) cx₀) :=
    { pt := Limits.colimit _
      ι := { app := fun r ↦ Limits.colimit.ι _ r } }
  let hpcCX : IsColimit pcCX := Limits.colimit.isColimit _
  let xCXn : MulAction.fixedPoints G (CX.obj n) :=
    @stageFixedBasepoint G _ (CX ⋙ gcgwhForgetToTop G)
      (fun r ↦ (CX.obj r).mulAction)
      (fun r g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ r)))) g x) cx₀ n
  let xXn : MulAction.fixedPoints G (X.obj n) :=
    @stageFixedBasepoint G _ (X ⋙ gcgwhForgetToTop G)
      (fun r ↦ (X.obj r).mulAction)
      (fun r g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ r)))) g x)
      ⟨GCGWHHom.toEquivariantMap (w.app 0) cx₀.1, fun g ↦
        (EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (w.app 0)) g cx₀.1).symm.trans
          (congrArg (GCGWHHom.toEquivariantMap (w.app 0)) (cx₀.2 g))⟩ n
  have hcolim_ι : ∀ ξ : equivariantHomotopyGroup H (X.obj n) (m + 1) xXn,
      ((hpX.coconePointUniqueUpToIso (Limits.colimit.isColimit _)) ≪≫
        (HasColimit.isoOfNatIso αIso).symm).hom (pX.ι.app n ξ) =
      pcCX.ι.app n (αIso.inv.app n ξ) := by
    intro ξ
    have h1 : (hpX.coconePointUniqueUpToIso (Limits.colimit.isColimit _)).hom (pX.ι.app n ξ) =
        Limits.colimit.ι (@equivariantHomotopyGroupDiagram G _ (m + 1) H (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction)
          (fun r g x ↦ EquivariantMap.map_smul
            (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ r)))) g x)
          ⟨GCGWHHom.toEquivariantMap (w.app 0) cx₀.1, fun g ↦
            (EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (w.app 0)) g cx₀.1).symm.trans
              (congrArg (GCGWHHom.toEquivariantMap (w.app 0)) (cx₀.2 g))⟩) n ξ :=
      ConcreteCategory.congr_hom
        (hpX.comp_coconePointUniqueUpToIso_hom (Limits.colimit.isColimit _) n) ξ
    have h2 : (HasColimit.isoOfNatIso αIso).inv
        (Limits.colimit.ι (@equivariantHomotopyGroupDiagram G _ (m + 1) H (X ⋙ gcgwhForgetToTop G)
          (fun r ↦ (X.obj r).mulAction)
          (fun r g x ↦ EquivariantMap.map_smul
            (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ r)))) g x)
          ⟨GCGWHHom.toEquivariantMap (w.app 0) cx₀.1, fun g ↦
            (EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (w.app 0)) g cx₀.1).symm.trans
              (congrArg (GCGWHHom.toEquivariantMap (w.app 0)) (cx₀.2 g))⟩) n ξ) =
        pcCX.ι.app n (αIso.inv.app n ξ) :=
      ConcreteCategory.congr_hom (Limits.ι_colimMap αIso.inv n) ξ
    exact (congrArg (HasColimit.isoOfNatIso αIso).inv h1).trans h2
  let fwd : equivariantHomotopyGroup H (CX.obj n) (m + 1) xCXn →
      equivariantHomotopyGroup H (X.obj n) (m + 1) xXn :=
    fun x ↦ αIso.hom.app n x
  let bwd : equivariantHomotopyGroup H (X.obj n) (m + 1) xXn →
      equivariantHomotopyGroup H (CX.obj n) (m + 1) xCXn :=
    fun y ↦ αIso.inv.app n y
  have hhom_mul : ∀ x y : equivariantHomotopyGroup H (CX.obj n) (m + 1) xCXn,
      fwd (x * y) = fwd x * fwd y :=
    fun x y ↦ HomotopyGroup.map_mul _ _ x y
  have hinv_hom : ∀ z : equivariantHomotopyGroup H (X.obj n) (m + 1) xXn, fwd (bwd z) = z :=
    fun z ↦ ConcreteCategory.congr_hom (αIso.inv_hom_id_app n) z
  have hhom_inv : ∀ z : equivariantHomotopyGroup H (CX.obj n) (m + 1) xCXn, bwd (fwd z) = z :=
    fun z ↦ ConcreteCategory.congr_hom (αIso.hom_inv_id_app n) z
  have hinv_mul : bwd (α * β) = bwd α * bwd β := by
    have hf : fwd (bwd (α * β)) = fwd (bwd α * bwd β) := by
      rw [hhom_mul, hinv_hom, hinv_hom, hinv_hom]
    have := congrArg bwd hf
    rwa [hhom_inv, hhom_inv] at this
  have hstepCX : ∀ r : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ r)))) :=
    isClosedEmbedding_step_of_projective_isCofibrant hW0 hF0 hW hF CX
  have hcCXTop : IsColimit ((gcgwhForgetToTop G).mapCocone cCX) :=
    isColimit_gcgwhForgetToTop_mapCocone CX hstepCX cCX hcCX
  have he_app : ∀ ξ : equivariantHomotopyGroup H (X.obj n) (m + 1) xXn, e (pX.ι.app n ξ) =
      @colimitToEquivariantHomotopyGroup G _ (m + 1) H (CX ⋙ gcgwhForgetToTop G)
        (fun r ↦ (CX.obj r).mulAction)
        (fun r g x ↦ EquivariantMap.map_smul
          (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ r)))) g x)
        ((gcgwhForgetToTop G).mapCocone cCX) cCX.pt.mulAction
        (fun r g x ↦ EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (cCX.ι.app r)) g x)
        cx₀ pcCX hpcCX (pcCX.ι.app n (bwd ξ)) := by
    intro ξ
    change (@colimitToEquivariantHomotopyGroupEquiv G _ (m + 1) H
      (CX ⋙ gcgwhForgetToTop G)
      (fun r ↦ (CX.obj r).mulAction)
      (fun r g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ r)))) g x)
      ((gcgwhForgetToTop G).mapCocone cCX) hcCXTop
      (fun r ↦ inferInstanceAs (UCGWHSpace.{u} (CX.obj r)))
      (fun r ↦ inferInstanceAs (ContinuousConstSMul G (CX.obj r)))
      cCX.pt.mulAction
      (fun r g x ↦ EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (cCX.ι.app r)) g x)
      hstepCX cx₀ pcCX hpcCX)
      (((hpX.coconePointUniqueUpToIso (Limits.colimit.isColimit _)) ≪≫
        (HasColimit.isoOfNatIso αIso).symm).hom (pX.ι.app n ξ)) = _
    rw [hcolim_ι ξ]
    rfl
  rw [he_app (α * β), he_app α, he_app β, hinv_mul]
  exact @colimitToEquivariantHomotopyGroup_ι_app_mul G _ m H (CX ⋙ gcgwhForgetToTop G)
    (fun r ↦ (CX.obj r).mulAction)
    (fun r g x ↦ EquivariantMap.map_smul
      (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ r)))) g x)
    ((gcgwhForgetToTop G).mapCocone cCX) cCX.pt.mulAction
    (fun r g x ↦ EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (cCX.ι.app r)) g x)
    cx₀ pcCX hpcCX n (bwd α) (bwd β)

end HomotopyColimitMainTheorems

end Papers.arxiv_2508_19037
