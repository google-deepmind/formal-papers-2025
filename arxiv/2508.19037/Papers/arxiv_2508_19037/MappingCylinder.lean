module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Miladinović,
   "$G\mathrm{-CGWH}$ spaces and their (homotopy) colimits", arXiv:2508.19037,
   https://arxiv.org/abs/2508.19037. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19037.StandardModelStructure

/-!
# Weak-Hausdorff Equivariant Mapping Cylinder in `G`-CGWH Spaces

This module constructs the weak-Hausdorff equivariant mapping cylinder `WHCyl i` of a morphism
`i : A ⟶ B` in `GCGWHObj.{u, u} G` (following `[Hov98, 2.4.5, 2.4.6]`), proves that the front
inclusion `cylIncl₀ i : A ⟶ WHCyl i` is a closed embedding via a retraction to `ConeSpace A`, and
establishes the cylinder deformation retraction `cylRetr i : WHCyl i ⟶ B` together with the
contraction homotopy `cylHomotopy i`.

## Main declarations

- `Papers.arxiv_2508_19037.WHCylCarrier`, `Papers.arxiv_2508_19037.WHCyl`: weak-Hausdorff
  equivariant mapping cylinder of `i : A ⟶ B`.
- `Papers.arxiv_2508_19037.cylIncl₀`, `Papers.arxiv_2508_19037.cylIncl₁`,
  `Papers.arxiv_2508_19037.cylRetr`: front inclusion, back inclusion, and retraction to `B`.
- `Papers.arxiv_2508_19037.isClosedEmbedding_cylIncl₀`: closed-embedding property of `cylIncl₀ i`.
- `Papers.arxiv_2508_19037.cylHomotopy`, `Papers.arxiv_2508_19037.continuous_cylHomotopy`:
  equivariant contraction homotopy collapsing `WHCylCarrier i` onto `B`.

## Source correspondence

- `GCGWHspaces.tex`, Section 3 (`G-CGWH spaces`):
  - Auxiliary mapping-cylinder construction for Proposition 3.4.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Topology
open scoped unitInterval Topology Topology.Homotopy ContinuousMap

namespace Papers.arxiv_2508_19037

section MappingCylinder

variable {G : Type u} [Group G] [TopologicalSpace G]

lemma uCompactlyGeneratedSpace_unitInterval : UCompactlyGeneratedSpace.{u} I :=
  uCompactlyGeneratedSpace_of_isClosed fun _ hs ↦
    Homeomorph.ulift.isClosed_preimage.mp
      (hs (CompHaus.of.{u} (ULift.{u} I)) ⟨Homeomorph.ulift, Homeomorph.ulift.continuous⟩)

/-- Equivalence relation on `(A × I) ⊕ B` collapsing `(a, 1)` to `i a`. -/
@[expose]
def cylRel {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    ((A × I) ⊕ B) → ((A × I) ⊕ B) → Prop
  | Sum.inl p₁, Sum.inl p₂ =>
      p₁ = p₂ ∨ (p₁.2 = 1 ∧ p₂.2 = 1 ∧
        GCGWHHom.toEquivariantMap i p₁.1 = GCGWHHom.toEquivariantMap i p₂.1)
  | Sum.inl p, Sum.inr b => p.2 = 1 ∧ GCGWHHom.toEquivariantMap i p.1 = b
  | Sum.inr b, Sum.inl p => p.2 = 1 ∧ b = GCGWHHom.toEquivariantMap i p.1
  | Sum.inr b₁, Sum.inr b₂ => b₁ = b₂

/-- Setoid defining the raw mapping cylinder quotient of `i : A ⟶ B`. -/
@[expose]
def cylSetoid {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) : Setoid ((A × I) ⊕ B) where
  r := cylRel i
  iseqv :=
    { refl := by
        rintro (p | b)
        · exact Or.inl rfl
        · rfl
      symm := by
        rintro (p₁ | b₁) (p₂ | b₂) h
        · rcases h with rfl | ⟨h1, h2, hi⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, h1, hi.symm⟩
        · exact ⟨h.1, h.2.symm⟩
        · exact ⟨h.1, h.2.symm⟩
        · exact h.symm
      trans := by
        rintro (p₁ | b₁) (p₂ | b₂) (p₃ | b₃) h12 h23
        · rcases h12 with h12 | ⟨h1, h2, hi12⟩
          · subst h12
            exact h23
          · rcases h23 with h23 | ⟨_, h3, hi23⟩
            · subst h23
              exact Or.inr ⟨h1, h2, hi12⟩
            · exact Or.inr ⟨h1, h3, hi12.trans hi23⟩
        · rcases h12 with h12 | ⟨h1, _, hi12⟩
          · subst h12
            exact h23
          · exact ⟨h1, hi12.trans h23.2⟩
        · exact Or.inr ⟨h12.1, h23.1, h12.2.trans h23.2⟩
        · exact ⟨h12.1, h12.2.trans h23⟩
        · rcases h23 with h23 | ⟨_, h3, hi23⟩
          · subst h23
            exact h12
          · exact ⟨h3, h12.2.trans hi23⟩
        · exact h12.2.trans h23.2
        · exact ⟨h23.1, h12.trans h23.2⟩
        · exact h12.trans h23 }

/-- Raw mapping cylinder quotient `((A × I) ⊕ B) ⧸ cylSetoid i`. -/
@[expose]
def RawCyl {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) : Type u :=
  Quotient (cylSetoid i)

instance instTopologicalSpaceRawCyl {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    TopologicalSpace (RawCyl i) :=
  instTopologicalSpaceQuotient

instance instUCompactlyGeneratedSpaceRawCyl {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    UCompactlyGeneratedSpace.{u} (RawCyl i) := by
  have _ : UCompactlyGeneratedSpace.{u} I := uCompactlyGeneratedSpace_unitInterval
  have hAI : UCompactlyGeneratedSpace.{u} (A × I) :=
    Topology.uCompactlyGeneratedSpace_prod_of_coreCompactSpace_right.{u, u, 0}
  have hB : UCompactlyGeneratedSpace.{u} B := inferInstance
  have hsum : UCompactlyGeneratedSpace.{u} ((A × I) ⊕ B) :=
    uCompactlyGeneratedSpace_of_isClosed fun s hs ↦ by
      rw [isClosed_sum_iff]
      exact ⟨hAI.isClosed fun K f ↦ hs K ⟨Sum.inl ∘ f, continuous_inl.comp f.continuous⟩,
        hB.isClosed fun K f ↦ hs K ⟨Sum.inr ∘ f, continuous_inr.comp f.continuous⟩⟩
  exact uCompactlyGeneratedSpace_of_coinduced continuous_quotient_mk' rfl

/-- Weak-Hausdorff mapping cylinder carrier `WeakHausdorffQuotient.{u} (RawCyl i)`. -/
@[expose]
def WHCylCarrier {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) : Type u :=
  WeakHausdorffQuotient.{u} (RawCyl i)

instance instTopologicalSpaceWHCylCarrier {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    TopologicalSpace (WHCylCarrier i) :=
  inferInstanceAs (TopologicalSpace (WeakHausdorffQuotient.{u} (RawCyl i)))

instance instUCGWHSpaceWHCylCarrier {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    UCGWHSpace.{u} (WHCylCarrier i) :=
  @WeakHausdorffQuotient.instUCGWHSpace.{u, u} (RawCyl i) _ _

instance instUCompactlyGeneratedSpaceWHCylCarrier {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    UCompactlyGeneratedSpace.{u} (WHCylCarrier i) :=
  (instUCGWHSpaceWHCylCarrier i).toUCompactlyGeneratedSpace

instance instUWeakHausdorffSpaceWHCylCarrier {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    UWeakHausdorffSpace.{u} (WHCylCarrier i) :=
  (instUCGWHSpaceWHCylCarrier i).toUWeakHausdorffSpace

/-- Canonical quotient projection `(A × I) ⊕ B → WHCylCarrier i`. -/
@[expose]
def whCylMk {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (z : (A × I) ⊕ B) : WHCylCarrier i :=
  WeakHausdorffQuotient.mk (Quotient.mk (cylSetoid i) z)

lemma isQuotientMap_whCylMk {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    Topology.IsQuotientMap (whCylMk i) :=
  WeakHausdorffQuotient.isQuotientMap_mk.comp isQuotientMap_quotient_mk'

lemma whCylMk_inl_one {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (a : A) :
    whCylMk i (Sum.inl (a, 1)) = whCylMk i (Sum.inr (GCGWHHom.toEquivariantMap i a)) :=
  congrArg WeakHausdorffQuotient.mk (Quotient.sound ⟨rfl, rfl⟩)

/-- Universal descent of continuous maps out of `WHCylCarrier i` into a `u`-weak Hausdorff space. -/
@[expose]
noncomputable def whCylDesc {A B : GCGWHObj.{u, u} G} (i : A ⟶ B)
    {Y : Type u} [TopologicalSpace Y] [UWeakHausdorffSpace.{u} Y]
    (f : C((A × I) ⊕ B, Y))
    (hrel : ∀ z₁ z₂, cylRel i z₁ z₂ → f z₁ = f z₂) :
    C(WHCylCarrier i, Y) :=
  WeakHausdorffQuotient.desc ⟨Quotient.lift f hrel, f.continuous.quotient_lift hrel⟩

/-- `G`-action on `WHCylCarrier i` induced by `g • inl (a, t) = inl (g • a, t)` and
`g • inr b = inr (g • b)`. -/
noncomputable instance instMulActionWHCylCarrier {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    MulAction G (WHCylCarrier i) where
  smul g w :=
    have h1 : Continuous (fun p : A × I ↦ whCylMk i (Sum.inl (g • p.1, p.2))) :=
      (isQuotientMap_whCylMk i).continuous.comp
        (continuous_inl.comp ((continuous_const_smul g).prodMap continuous_id))
    have h2 : Continuous (fun b : B ↦ whCylMk i (Sum.inr (g • b))) :=
      (isQuotientMap_whCylMk i).continuous.comp
        (continuous_inr.comp (continuous_const_smul g))
    whCylDesc i
      ⟨Sum.elim (fun p : A × I ↦ whCylMk i (Sum.inl (g • p.1, p.2)))
        (fun b : B ↦ whCylMk i (Sum.inr (g • b))),
       continuous_sum_dom.mpr ⟨h1, h2⟩⟩
      (by
        rintro (p₁ | b₁) (p₂ | b₂) h
        · rcases h with rfl | ⟨h1, h2, hi⟩
          · rfl
          · exact congrArg WeakHausdorffQuotient.mk (Quotient.sound
              (Or.inr ⟨h1, h2, by
                dsimp only
                rw [EquivariantMap.map_smul, EquivariantMap.map_smul, hi]⟩))
        · exact congrArg WeakHausdorffQuotient.mk (Quotient.sound
            ⟨h.1, by
              dsimp only
              rw [EquivariantMap.map_smul, h.2]⟩)
        · exact congrArg WeakHausdorffQuotient.mk (Quotient.sound
            ⟨h.1, by
              dsimp only
              rw [EquivariantMap.map_smul, h.2]⟩)
        · rw [h]) w
  one_smul w := by
    obtain ⟨z, rfl⟩ := (isQuotientMap_whCylMk i).surjective w
    rcases z with (⟨a, t⟩ | b) <;>
      change whCylMk i _ = whCylMk i _ <;>
      simp [one_smul]
  mul_smul g₁ g₂ w := by
    obtain ⟨z, rfl⟩ := (isQuotientMap_whCylMk i).surjective w
    rcases z with (⟨a, t⟩ | b) <;>
      change whCylMk i _ = whCylMk i _ <;>
      simp [mul_smul]

lemma smul_whCylMk {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (g : G) (z : (A × I) ⊕ B) :
    g • whCylMk i z =
      whCylMk i (Sum.elim (fun p ↦ Sum.inl (g • p.1, p.2)) (fun b ↦ Sum.inr (g • b)) z) := by
  rcases z with (⟨a, t⟩ | b) <;> rfl

lemma isQuotientMap_id_prod_whCylMk [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    Topology.IsQuotientMap (fun p : G × ((A × I) ⊕ B) ↦ (p.1, whCylMk i p.2)) := by
  have h1 := PaperLib.Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace (X := G)
    (isQuotientMap_whCylMk i)
  let c1 : G × ((A × I) ⊕ B) ≃ₜ ((A × I) ⊕ B) × G := Homeomorph.prodComm _ _
  let c2 : WHCylCarrier i × G ≃ₜ G × WHCylCarrier i := Homeomorph.prodComm _ _
  exact c2.isQuotientMap.comp (h1.comp c1.isQuotientMap)

noncomputable instance instContinuousSMulWHCylCarrier [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    ContinuousSMul G (WHCylCarrier i) where
  continuous_smul := by
    refine (isQuotientMap_id_prod_whCylMk i).continuous_iff.mpr ?_
    have hcomp :
        ((fun p : G × WHCylCarrier i ↦ p.1 • p.2) ∘
          fun p : G × ((A × I) ⊕ B) ↦ (p.1, whCylMk i p.2)) =
        (whCylMk i ∘ fun p : G × ((A × I) ⊕ B) ↦
          Sum.elim (fun q ↦ Sum.inl (p.1 • q.1, q.2)) (fun b ↦ Sum.inr (p.1 • b)) p.2) := by
      ext ⟨g, z⟩
      exact smul_whCylMk i g z
    rw [hcomp]
    refine (isQuotientMap_whCylMk i).continuous.comp ?_
    let e : G × ((A × I) ⊕ B) ≃ₜ (G × (A × I)) ⊕ (G × B) :=
      Homeomorph.prodSumDistrib
    have hfactor :
        (fun p : G × ((A × I) ⊕ B) ↦
          Sum.elim (fun q : A × I ↦ (Sum.inl (p.1 • q.1, q.2) : (A × I) ⊕ B))
            (fun b : B ↦ Sum.inr (p.1 • b)) p.2) =
        (Sum.elim (fun q : G × (A × I) ↦ Sum.inl (q.1 • q.2.1, q.2.2))
          (fun q : G × B ↦ Sum.inr (q.1 • q.2))) ∘ e := by
      ext ⟨g, z⟩
      rcases z with (⟨a, t⟩ | b) <;> rfl
    rw [hfactor]
    have h1 : Continuous (fun q : G × (A × I) ↦ (Sum.inl (q.1 • q.2.1, q.2.2) : (A × I) ⊕ B)) :=
      continuous_inl.comp
        ((continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))
    have h2 : Continuous (fun q : G × B ↦ (Sum.inr (q.1 • q.2) : (A × I) ⊕ B)) :=
      continuous_inr.comp (continuous_fst.smul continuous_snd)
    exact (continuous_sum_dom.mpr ⟨h1, h2⟩).comp e.continuous

/-- Bundled `G`-CGWH mapping cylinder object `WHCyl i`. -/
@[expose]
noncomputable def WHCyl [CompactSpace G] [T2Space G] {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    GCGWHObj.{u, u} G :=
  GCGWHObj.of (WHCylCarrier i)

/-- Front inclusion `A ⟶ WHCyl i`, `a ↦ [a, 0]`. -/
@[expose]
noncomputable def cylIncl₀ [CompactSpace G] [T2Space G] {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    A ⟶ WHCyl i :=
  GCGWHHom.of
    { toContinuousMap :=
        ⟨fun a : A ↦ whCylMk i (Sum.inl (a, 0)),
         (isQuotientMap_whCylMk i).continuous.comp
           (continuous_inl.comp (continuous_id.prodMk continuous_const))⟩
      map_smul' := fun g a ↦ (smul_whCylMk i g (Sum.inl (a, 0))).symm }

/-- Back inclusion `B ⟶ WHCyl i`, `b ↦ [b]`. -/
@[expose]
noncomputable def cylIncl₁ [CompactSpace G] [T2Space G] {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    B ⟶ WHCyl i :=
  GCGWHHom.of
    { toContinuousMap :=
        ⟨fun b : B ↦ whCylMk i (Sum.inr b),
         (isQuotientMap_whCylMk i).continuous.comp continuous_inr⟩
      map_smul' := fun g b ↦ (smul_whCylMk i g (Sum.inr b)).symm }

/-- Canonical retraction `WHCyl i ⟶ B`, `[a, t] ↦ i a`, `[b] ↦ b`. -/
@[expose]
noncomputable def cylRetr [CompactSpace G] [T2Space G] {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    WHCyl i ⟶ B :=
  GCGWHHom.of
    { toContinuousMap :=
        whCylDesc i
          ⟨Sum.elim (fun p : A × I ↦ GCGWHHom.toEquivariantMap i p.1) (fun b : B ↦ b),
           continuous_sum_dom.mpr
             ⟨(GCGWHHom.toEquivariantMap i).toContinuousMap.continuous.comp continuous_fst,
              continuous_id⟩⟩
          (by
            rintro (p₁ | b₁) (p₂ | b₂) h
            · rcases h with rfl | ⟨_, _, hi⟩
              · rfl
              · exact hi
            · exact h.2
            · exact h.2
            · exact h)
      map_smul' := fun g w ↦ by
        obtain ⟨z, rfl⟩ := (isQuotientMap_whCylMk i).surjective w
        rcases z with (⟨a, t⟩ | b)
        · change GCGWHHom.toEquivariantMap i (g • a) = g • GCGWHHom.toEquivariantMap i a
          exact EquivariantMap.map_smul _ g a
        · rfl }

lemma cylIncl₀_comp_cylRetr [CompactSpace G] [T2Space G] {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    cylIncl₀ i ≫ cylRetr i = i := by
  ext a
  rfl

lemma cylIncl₁_comp_cylRetr [CompactSpace G] [T2Space G] {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    cylIncl₁ i ≫ cylRetr i = 𝟙 B := by
  ext b
  rfl

/-- The front inclusion `cylIncl₀ i : A ⟶ WHCyl i` is a closed embedding. -/
theorem isClosedEmbedding_cylIncl₀ [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    Topology.IsClosedEmbedding (GCGWHHom.toEquivariantMap (cylIncl₀ i)) := by
  by_cases hA : IsEmpty A
  · refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (GCGWHHom.toEquivariantMap (cylIncl₀ i)).toContinuousMap.continuous
      (fun a₁ ↦ hA.elim a₁) (fun F _ ↦ ?_)
    have hF : F = ∅ := Set.eq_empty_of_isEmpty F
    rw [hF, Set.image_empty]
    exact isClosed_empty
  · rw [not_isEmpty_iff] at hA
    obtain ⟨a₀⟩ := hA
    let rCone : C(WHCylCarrier i, ConeSpace A) :=
      whCylDesc i
        ⟨Sum.elim (fun p : A × I ↦ coneMk p) (fun _ : B ↦ coneApex A a₀),
         continuous_sum_dom.mpr ⟨continuous_quotient_mk', continuous_const⟩⟩
        (by
          rintro (p₁ | b₁) (p₂ | b₂) h
          · rcases h with rfl | ⟨h1, h2, _⟩
            · rfl
            · exact Quotient.sound (Or.inr ⟨h1, h2⟩)
          · exact Quotient.sound (Or.inr ⟨h.1, rfl⟩)
          · exact (Quotient.sound (Or.inr ⟨h.1, rfl⟩)).symm
          · rfl)
    let f₀ : A → ConeSpace A := fun a ↦ coneMk (a, 0)
    have hq_cone : Topology.IsQuotientMap (coneMk : A × I → ConeSpace A) :=
      isQuotientMap_quotient_mk'
    have hf₀_emb : Topology.IsClosedEmbedding f₀ := by
      refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (hq_cone.continuous.comp (continuous_id.prodMk continuous_const))
        (fun a₁ a₂ h ↦ ?_) (fun F hF ↦ ?_)
      · rcases (coneMk_eq_iff _ _).mp h with heq | ⟨h1, _⟩
        · exact congrArg Prod.fst heq
        · have hval := congrArg (Subtype.val : I → ℝ) h1
          simp at hval
      · rw [← hq_cone.isClosed_preimage]
        have hpre : coneMk ⁻¹' (f₀ '' F) = F ×ˢ {(0 : I)} := by
          ext ⟨a', t'⟩
          simp only [f₀, Set.mem_preimage, Set.mem_image, Set.mem_prod, Set.mem_singleton_iff,
            coneMk_eq_iff]
          constructor
          · rintro ⟨a, haF, heq | ⟨h0, _⟩⟩
            · simp only [Prod.mk.injEq] at heq
              exact ⟨heq.1 ▸ haF, heq.2.symm⟩
            · have hval := congrArg (Subtype.val : I → ℝ) h0
              simp at hval
          · rintro ⟨haF, rfl⟩
            exact ⟨a', haF, Or.inl rfl⟩
        rw [hpre]
        exact hF.prod isClosed_singleton
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (GCGWHHom.toEquivariantMap (cylIncl₀ i)).toContinuousMap.continuous
      (fun a₁ a₂ h ↦ hf₀_emb.injective (by
        change rCone (whCylMk i (Sum.inl (a₁, 0))) = rCone (whCylMk i (Sum.inl (a₂, 0)))
        exact congrArg rCone h))
      (fun F hF ↦ ?_)
    have hpre : GCGWHHom.toEquivariantMap (cylIncl₀ i) '' F = rCone ⁻¹' (f₀ '' F) := by
      ext w
      simp only [Set.mem_image]
      constructor
      · rintro ⟨a, haF, rfl⟩
        exact ⟨a, haF, rfl⟩
      · rintro ⟨a, haF, hwa⟩
        obtain ⟨z, rfl⟩ := (isQuotientMap_whCylMk i).surjective w
        rcases z with (⟨a', t'⟩ | b)
        · have hcone : coneMk (a', t') = coneMk (a, 0) := hwa.symm
          rcases (coneMk_eq_iff _ _).mp hcone with heq | ⟨_, h0⟩
          · simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact ⟨a', haF, rfl⟩
          · have hval := congrArg (Subtype.val : I → ℝ) h0
            simp at hval
        · have hcone : coneMk (a₀, 1) = coneMk (a, 0) := hwa.symm
          rcases (coneMk_eq_iff _ _).mp hcone with heq | ⟨_, h0⟩
          · have hsnd := congrArg (Subtype.val : I → ℝ) (congrArg Prod.snd heq)
            simp at hsnd
          · have hval := congrArg (Subtype.val : I → ℝ) h0
            simp at hval
    rw [hpre]
    exact (hf₀_emb.isClosedMap F hF).preimage rCone.continuous

/-- Affine interpolation `(1 - s) * t + s` on the unit interval `I`. -/
def cylLerp (s t : I) : I :=
  ⟨(1 - (s : ℝ)) * (t : ℝ) + (s : ℝ),
   ⟨by
     have hs0 : (0 : ℝ) ≤ s := s.2.1
     have hs1 : (s : ℝ) ≤ 1 := s.2.2
     have ht0 : (0 : ℝ) ≤ t := t.2.1
     nlinarith,
    by
     have hs0 : (0 : ℝ) ≤ s := s.2.1
     have hs1 : (s : ℝ) ≤ 1 := s.2.2
     have ht1 : (t : ℝ) ≤ 1 := t.2.2
     nlinarith⟩⟩

lemma continuous_cylLerp : Continuous (fun p : I × I ↦ cylLerp p.1 p.2) := by
  unfold cylLerp
  fun_prop

lemma cylLerp_zero (t : I) : cylLerp 0 t = t :=
  Subtype.ext (by simp [cylLerp])

lemma cylLerp_one (t : I) : cylLerp 1 t = 1 :=
  Subtype.ext (by simp [cylLerp])

lemma cylLerp_right_one (s : I) : cylLerp s 1 = 1 :=
  Subtype.ext (by simp [cylLerp])

/-- Auxiliary cylinder contraction homotopy `(s, w) ↦ cylHomotopy i s w` collapsing `WHCylCarrier i`
onto `B`. -/
@[expose]
noncomputable def cylHomotopy
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (s : I) (w : WHCylCarrier i) : WHCylCarrier i :=
  have h1 : Continuous (fun p : A × I ↦ whCylMk i (Sum.inl (p.1, cylLerp s p.2))) := by
    have _ := (isQuotientMap_whCylMk i).continuous
    have _ := continuous_cylLerp
    fun_prop
  have h2 : Continuous (fun b : B ↦ whCylMk i (Sum.inr b)) :=
    (isQuotientMap_whCylMk i).continuous.comp continuous_inr
  whCylDesc i
    ⟨Sum.elim
      (fun p : A × I ↦ whCylMk i (Sum.inl (p.1, cylLerp s p.2)))
      (fun b : B ↦ whCylMk i (Sum.inr b)),
     continuous_sum_dom.mpr ⟨h1, h2⟩⟩
    (by
      rintro (p₁ | b₁) (p₂ | b₂) h
      · rcases h with rfl | ⟨h1, h2, hi⟩
        · rfl
        · have ht₁ : cylLerp s p₁.2 = 1 := by rw [h1]; exact cylLerp_right_one s
          have ht₂ : cylLerp s p₂.2 = 1 := by rw [h2]; exact cylLerp_right_one s
          exact congrArg WeakHausdorffQuotient.mk (Quotient.sound (Or.inr ⟨ht₁, ht₂, hi⟩))
      · have ht₁ : cylLerp s p₁.2 = 1 := by rw [h.1]; exact cylLerp_right_one s
        exact congrArg WeakHausdorffQuotient.mk (Quotient.sound ⟨ht₁, h.2⟩)
      · have ht₂ : cylLerp s p₂.2 = 1 := by rw [h.1]; exact cylLerp_right_one s
        exact congrArg WeakHausdorffQuotient.mk (Quotient.sound ⟨ht₂, h.2⟩)
      · rw [h]) w

lemma isQuotientMap_id_I_prod_whCylMk
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    Topology.IsQuotientMap (fun p : I × ((A × I) ⊕ B) ↦ (p.1, whCylMk i p.2)) := by
  have h1 := PaperLib.Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace (X := I)
    (isQuotientMap_whCylMk i)
  let c1 : I × ((A × I) ⊕ B) ≃ₜ ((A × I) ⊕ B) × I := Homeomorph.prodComm (I : Type) _
  let c2 : WHCylCarrier i × I ≃ₜ I × WHCylCarrier i :=
    Homeomorph.prodComm (WHCylCarrier i) (I : Type)
  exact c2.isQuotientMap.comp (h1.comp c1.isQuotientMap)

lemma continuous_cylHomotopy
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    Continuous (fun p : I × WHCylCarrier i ↦ cylHomotopy i p.1 p.2) := by
  refine (isQuotientMap_id_I_prod_whCylMk i).continuous_iff.mpr ?_
  let e : I × ((A × I) ⊕ B) ≃ₜ (I × (A × I)) ⊕ (I × B) :=
    Homeomorph.prodSumDistrib
  have hfactor :
      ((fun p : I × WHCylCarrier i ↦ cylHomotopy i p.1 p.2) ∘
        fun p : I × ((A × I) ⊕ B) ↦ (p.1, whCylMk i p.2)) =
      (whCylMk i ∘ Sum.elim
        (fun q : I × (A × I) ↦ Sum.inl (q.2.1, cylLerp q.1 q.2.2))
        (fun q : I × B ↦ Sum.inr q.2)) ∘ e := by
    ext ⟨s, z⟩
    rcases z with (⟨a, t⟩ | b) <;> rfl
  rw [hfactor]
  have h1 : Continuous (fun q : I × (A × I) ↦
      (Sum.inl (q.2.1, cylLerp q.1 q.2.2) : (A × I) ⊕ B)) := by
    have _ := continuous_cylLerp
    fun_prop
  have h2 : Continuous (fun q : I × B ↦ (Sum.inr q.2 : (A × I) ⊕ B)) :=
    continuous_inr.comp continuous_snd
  exact ((isQuotientMap_whCylMk i).continuous.comp (continuous_sum_dom.mpr ⟨h1, h2⟩)).comp
    e.continuous

lemma cylHomotopy_smul
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (s : I) (g : G) (w : WHCylCarrier i) :
    cylHomotopy i s (g • w) = g • cylHomotopy i s w := by
  obtain ⟨z, rfl⟩ := (isQuotientMap_whCylMk i).surjective w
  rcases z with (⟨a, t⟩ | b)
  · change whCylMk i (Sum.inl (g • a, _)) = g • whCylMk i (Sum.inl (a, _))
    rw [smul_whCylMk]
    rfl
  · change whCylMk i (Sum.inr (g • b)) = g • whCylMk i (Sum.inr b)
    rw [smul_whCylMk]
    rfl

lemma cylRetr_cylHomotopy [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (s : I) (w : WHCylCarrier i) :
    GCGWHHom.toEquivariantMap (cylRetr i) (cylHomotopy i s w) =
      GCGWHHom.toEquivariantMap (cylRetr i) w := by
  obtain ⟨z, rfl⟩ := (isQuotientMap_whCylMk i).surjective w
  rcases z with (⟨a, t⟩ | b)
  · change GCGWHHom.toEquivariantMap i a = GCGWHHom.toEquivariantMap i a
    rfl
  · change b = b
    rfl

lemma cylHomotopy_zero
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (w : WHCylCarrier i) :
    cylHomotopy i 0 w = w := by
  obtain ⟨z, rfl⟩ := (isQuotientMap_whCylMk i).surjective w
  rcases z with (⟨a, t⟩ | b)
  · change whCylMk i (Sum.inl (a, cylLerp 0 t)) = whCylMk i (Sum.inl (a, t))
    rw [cylLerp_zero]
  · change whCylMk i (Sum.inr b) = whCylMk i (Sum.inr b)
    rfl

lemma cylHomotopy_one [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (w : WHCylCarrier i) :
    cylHomotopy i 1 w = whCylMk i (Sum.inr (GCGWHHom.toEquivariantMap (cylRetr i) w)) := by
  obtain ⟨z, rfl⟩ := (isQuotientMap_whCylMk i).surjective w
  rcases z with (⟨a, t⟩ | b)
  · change whCylMk i (Sum.inl (a, cylLerp 1 t)) =
      whCylMk i (Sum.inr (GCGWHHom.toEquivariantMap i a))
    rw [cylLerp_one]
    exact whCylMk_inl_one i a
  · change whCylMk i (Sum.inr b) = whCylMk i (Sum.inr b)
    rfl

end MappingCylinder

end Papers.arxiv_2508_19037
