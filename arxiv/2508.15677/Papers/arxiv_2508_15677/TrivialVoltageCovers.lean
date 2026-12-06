module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15677.LayerDeterminant
public import Papers.arxiv_2508_15677.SpanningTreeCount

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Trivial-Voltage Branched Covers and Exact Spanning-Tree Formulas

Exact spanning-tree counting formulas for trivial-voltage branched covers of finite connected
graphs admitting a segment decomposition (Section 5.2 and Introduction Theorem A of Debanjana
Kundu and Katharina Mueller, "Understanding ramification of branched `ℤ_p`-covers",
`arXiv:2508.15677`):

* Trivial-voltage totally ramified `G`-cover construction and Remark 5.13 (`main.tex:2256-2261`):
  `trivialBranchedGCover`, `trivialBranchedGCoverProj`, `trivialBranchedGCoverAction`,
  `trivialBranchedGCover_isBranchedGaloisCover`, `spanningTreeCount_trivialBranchedGCover`.
* Remarks 5.16 and 5.25 (`main.tex:2309-2312`, `main.tex:2838-2843`):
  `segmentalForestCount_segmentLayer_of_trivial_voltage`,
  `spanningTreeCount_twoSegmentLayer_of_trivial_voltage`,
  `spanningTreeCount_oneSegmentLayer_of_trivial_voltage`, and
  `remark_5_21_oneSegment_counterexample`.
* Theorem 5.12 and Introduction Theorem A:
  `spanningTreeCount_layerGraph_trivial_voltage`,
  `spanningTreeCount_layerGraph_trivial_voltage_split`.
* Theorem 5.18:
  `spanningTreeCount_layerGraph_relax_totally_ramified`.

## Formalization notes

In `arXiv:2508.15677v1` (`main.tex:2838-2843`, Remark 5.25), the displayed trivial-voltage
identity `κ(S^i_n) = p^n * κ(S^i) * F_{t_i}(S^i)^(p^n - 1)` holds for 2-segments (`t_i = 2`),
whereas for 1-segments (`t_i = 1`, where `F_1(S^i) = κ(S^i)`) the true count is `κ(S^i)^(p^n)`
without the extra `p^n` factor (`spanningTreeCount_oneSegmentLayer_of_trivial_voltage` and
`remark_5_21_oneSegment_counterexample`).
-/

public section

namespace Papers.arxiv_2508_15677

open TauCeti
open scoped Graph

/-! ### 1. Trivial-Voltage `G`-Covers and Block-Partition Product Formula -/

section TrivialGCover

private inductive TrivialCoverV (Γ : SerreGraph) (R : Set Γ.V) (G : Type*) where
  | ram (v : Γ.V) (hv : v ∈ R)
  | unram (v : Γ.V) (hv : v ∉ R) (g : G)

private def TrivialCoverV.proj {Γ : SerreGraph} {R : Set Γ.V} {G : Type*} :
    TrivialCoverV Γ R G → Γ.V
  | .ram v _ => v | .unram v _ _ => v

private noncomputable def TrivialCoverV.lift {Γ : SerreGraph} {R : Set Γ.V} {G : Type*}
    (v : Γ.V) (g : G) : TrivialCoverV Γ R G := by
  classical exact if h : v ∈ R then .ram v h else .unram v h g

private theorem TrivialCoverV.proj_lift {Γ : SerreGraph} {R : Set Γ.V} {G : Type*}
    (v : Γ.V) (g : G) : (TrivialCoverV.lift (R := R) v g).proj = v := by
  unfold lift; split_ifs <;> rfl

private theorem TrivialCoverV.lift_of_mem {Γ : SerreGraph} {R : Set Γ.V} {G : Type*}
    {v : Γ.V} (h : v ∈ R) (g : G) : TrivialCoverV.lift (R := R) v g = .ram v h := by
  unfold lift; simp only [h, ↓reduceDIte]

private theorem TrivialCoverV.lift_of_notMem {Γ : SerreGraph} {R : Set Γ.V} {G : Type*}
    {v : Γ.V} (h : v ∉ R) (g : G) : TrivialCoverV.lift (R := R) v g = .unram v h g := by
  unfold lift; simp only [h, ↓reduceDIte]

private def TrivialCoverV.act {Γ : SerreGraph} {R : Set Γ.V} {G : Type*} [Group G] (g : G) :
    TrivialCoverV Γ R G → TrivialCoverV Γ R G
  | .ram v hv => .ram v hv | .unram v hv h => .unram v hv (g * h)

/-- The trivial-voltage totally ramified `G`-cover of `(Γ, R)` for an arbitrary type `G`
(Remark 5.13, `main.tex:2256-2261`). -/
noncomputable def trivialBranchedGCover (Γ : SerreGraph) (R : Set Γ.V) (G : Type*) :
    SerreGraph where
  V := TrivialCoverV Γ R G
  E := Γ.E × G
  src := fun ⟨e, g⟩ ↦ TrivialCoverV.lift (Γ.src e) g
  rev := fun ⟨e, g⟩ ↦ (Γ.rev e, g)
  rev_rev := fun ⟨e, _⟩ ↦ Prod.ext (Γ.rev_rev e) rfl
  rev_ne := fun ⟨e, _⟩ h ↦ Γ.rev_ne e (congrArg Prod.fst h)

/-- Projection morphism `trivialBranchedGCover Γ R G → Γ`. -/
noncomputable def trivialBranchedGCoverProj (Γ : SerreGraph) (R : Set Γ.V) (G : Type*) :
    (trivialBranchedGCover Γ R G).Hom Γ where
  mapV := TrivialCoverV.proj
  mapE := Prod.fst
  map_src := fun ⟨e, g⟩ ↦ (TrivialCoverV.proj_lift (Γ.src e) g).symm
  map_rev _ := rfl

/-- Left-multiplication deck action of `G` on `trivialBranchedGCover Γ R G`. -/
noncomputable def trivialBranchedGCoverAction (Γ : SerreGraph) (R : Set Γ.V) (G : Type*)
    [Group G] : G →* (trivialBranchedGCover Γ R G).Aut where
  toFun g :=
    { equivV := ⟨TrivialCoverV.act g, TrivialCoverV.act g⁻¹,
        fun x ↦ by cases x with
          | ram _ _ => rfl
          | unram _ _ _ => exact congrArg (TrivialCoverV.unram _ _) (inv_mul_cancel_left _ _),
        fun x ↦ by cases x with
          | ram _ _ => rfl
          | unram _ _ _ => exact congrArg (TrivialCoverV.unram _ _) (mul_inv_cancel_left _ _)⟩
      equivE := (Equiv.refl Γ.E).prodCongr (Equiv.mulLeft g)
      map_src := fun ⟨e, h⟩ ↦ by
        change TrivialCoverV.lift (Γ.src e) (g * h) =
          TrivialCoverV.act g (TrivialCoverV.lift (Γ.src e) h)
        by_cases hv : Γ.src e ∈ R <;>
          simp [TrivialCoverV.lift_of_mem, TrivialCoverV.lift_of_notMem, hv, TrivialCoverV.act]
      map_rev := fun ⟨_, _⟩ ↦ rfl }
  map_one' := by
    ext x
    · cases x with
      | ram _ _ => rfl
      | unram _ _ _ => exact congrArg (TrivialCoverV.unram _ _) (one_mul _)
    · exact Prod.ext rfl (one_mul x.2)
  map_mul' g₁ g₂ := by
    ext x
    · cases x with
      | ram _ _ => rfl
      | unram _ _ _ => exact congrArg (TrivialCoverV.unram _ _) (mul_assoc g₁ g₂ _)
    · exact Prod.ext rfl (mul_assoc g₁ g₂ x.2)

/-- `trivialBranchedGCover Γ R G → Γ` with left multiplication by `G` is a branched Galois
cover. -/
theorem trivialBranchedGCover_isBranchedGaloisCover (Γ : SerreGraph) (R : Set Γ.V) (G : Type*)
    [Group G] :
    IsBranchedGaloisCover (trivialBranchedGCoverProj Γ R G)
      (trivialBranchedGCoverAction Γ R G) := by
  have hfib : ∀ (w : TrivialCoverV Γ R G) (e' : Γ.E), Γ.src e' = w.proj →
      Nonempty ({e : Γ.E × G // TrivialCoverV.lift (R := R) (Γ.src e.1) e.2 = w ∧ e.1 = e'} ≃
        match w with | .ram _ _ => G | .unram _ _ _ => PUnit) := fun w e' he' ↦ by
    cases w with
    | ram v hv =>
      change Γ.src e' = v at he'; subst he'
      exact ⟨⟨fun x ↦ x.1.2, fun g ↦ ⟨(e', g), TrivialCoverV.lift_of_mem hv g, rfl⟩,
        fun ⟨⟨_, _⟩, _, hd⟩ ↦ Subtype.ext (Prod.ext hd.symm rfl), fun _ ↦ rfl⟩⟩
    | unram v hv g₀ =>
      change Γ.src e' = v at he'; subst he'
      exact ⟨⟨fun _ ↦ .unit, fun _ ↦ ⟨(e', g₀), TrivialCoverV.lift_of_notMem hv g₀, rfl⟩,
        fun ⟨⟨_, _⟩, hs, hd⟩ ↦ Subtype.ext (by
          subst hd; rw [TrivialCoverV.lift_of_notMem hv] at hs
          exact Prod.ext rfl (TrivialCoverV.unram.inj hs).2.symm), fun _ ↦ rfl⟩⟩
  refine
    { branchedCover :=
        { surjective_mapV := fun v ↦ ⟨TrivialCoverV.lift v 1, TrivialCoverV.proj_lift v 1⟩
          surjective_mapE := fun e ↦ ⟨(e, 1), rfl⟩
          exists_dart_lift := fun w e' he' ↦ by
            cases w with
            | ram v hv => change Γ.src e' = v at he'; subst he'
                          exact ⟨(e', 1), TrivialCoverV.lift_of_mem hv 1, rfl⟩
            | unram v hv g₀ => change Γ.src e' = v at he'; subst he'
                               exact ⟨(e', g₀), TrivialCoverV.lift_of_notMem hv g₀, rfl⟩
          equipotent_dart_lifts := fun w e₁' e₂' h1 h2 ↦
            ⟨(hfib w e₁' h1).some.trans (hfib w e₂' h2).some.symm⟩ }
      free_edges := fun g ⟨_, h⟩ heq ↦
        mul_right_cancel ((congrArg Prod.snd heq).trans (one_mul h).symm)
      withoutInversion := fun _ ⟨e, _⟩ h ↦ Γ.rev_ne e (congrArg Prod.fst h).symm
      compat_V := fun _ x ↦ by cases x <;> rfl
      compat_E := fun _ _ ↦ rfl
      transitive_V := fun w₁ w₂ hv ↦ by
        cases w₁ with
        | ram v₁ hv₁ =>
          cases w₂ with
          | ram v₂ hv₂ => change v₁ = v₂ at hv; subst hv; exact ⟨1, rfl⟩
          | unram v₂ hv₂ _ => change v₁ = v₂ at hv; subst hv; exact absurd hv₁ hv₂
        | unram v₁ hv₁ g₁ =>
          cases w₂ with
          | ram v₂ hv₂ => change v₁ = v₂ at hv; subst hv; exact absurd hv₂ hv₁
          | unram v₂ hv₂ g₂ =>
            change v₁ = v₂ at hv; subst hv
            exact ⟨g₂ * g₁⁻¹, congrArg (TrivialCoverV.unram v₁ hv₁) (inv_mul_cancel_right g₂ g₁)⟩
      transitive_E := fun ⟨e₁, g₁⟩ ⟨e₂, g₂⟩ he ↦ by
        change e₁ = e₂ at he; subst he
        exact ⟨g₂ * g₁⁻¹, Prod.ext rfl (inv_mul_cancel_right g₂ g₁)⟩ }

private theorem trivialCoverV_finite {Γ : SerreGraph} {R : Set Γ.V} {G : Type*}
    [Finite Γ.V] [Finite G] : Finite (TrivialCoverV Γ R G) :=
  Finite.of_injective (fun x : TrivialCoverV Γ R G ↦ match x with
      | .ram v _ => (v, (none : Option G)) | .unram v _ g => (v, some g))
    fun x y h ↦ by
      cases x <;> cases y
      · obtain rfl := congrArg Prod.fst h; rfl
      · cases congrArg Prod.snd h
      · cases congrArg Prod.snd h
      · obtain rfl := congrArg Prod.fst h
        obtain rfl := Option.some.inj (congrArg Prod.snd h); rfl

private theorem trivialBranchedGCover_sheet_counts {Γ : SerreGraph} {R : Set Γ.V}
    {G : Type*} [Fintype G] [Nonempty G] [Finite Γ.E] :
    segmentalForestCount (trivialBranchedGCover Γ R G) {x | x.proj ∈ R} =
      (segmentalForestCount Γ R) ^ Fintype.card G ∧
      (∀ v₁ v₂ : Γ.V, v₁ ≠ v₂ → R = {v₁, v₂} →
        (trivialBranchedGCover Γ R G).toGraph.spanningTreeCount =
          Fintype.card G * Γ.toGraph.spanningTreeCount *
            (segmentalForestCount Γ R) ^ (Fintype.card G - 1)) := by
  classical
  let Y := trivialBranchedGCover Γ R G
  have _ : Finite Y.E := inferInstanceAs (Finite (Γ.E × G))
  have _ : Finite Y.Edge := Finite.of_surjective Y.edge Y.edge_surjective
  let Vg : G → Set Y.V := fun g ↦ {x | x.proj ∈ R ∨ x = TrivialCoverV.lift x.proj g}
  let Eg : G → Set Y.Edge := fun g ↦ {q | ∃ d : Γ.E, Y.edge (d, g) = q}
  have hedge_snd : ∀ {d₁ d₂ : Γ.E} {g₁ g₂ : G}, Y.edge (d₁, g₁) = Y.edge (d₂, g₂) → g₁ = g₂ :=
    fun h ↦ ((Y.edge_eq_iff _ _).mp h).elim (congrArg Prod.snd) (congrArg Prod.snd)
  have hVE : ∀ g {e : Y.E}, Y.edge e ∈ Eg g → Y.src e ∈ Vg g ∧ Y.tgt e ∈ Vg g := by
    rintro g ⟨d, h⟩ ⟨d', hd'⟩; obtain rfl := (hedge_snd hd').symm
    exact ⟨Or.inr (by
        change TrivialCoverV.lift (Γ.src d) h =
          TrivialCoverV.lift (TrivialCoverV.lift (R := R) (Γ.src d) h).proj h
        rw [TrivialCoverV.proj_lift]),
      Or.inr (by
        change TrivialCoverV.lift (Γ.src (Γ.rev d)) h =
          TrivialCoverV.lift (TrivialCoverV.lift (R := R) (Γ.src (Γ.rev d)) h).proj h
        rw [TrivialCoverV.proj_lift])⟩
  have hE_disj : Pairwise fun g₁ g₂ ↦ Disjoint (Eg g₁) (Eg g₂) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (hedge_snd (h1.trans h2.symm))
  have hE_cover : ∀ q : Y.Edge, ∃ g, q ∈ Eg g := fun q ↦ by
    obtain ⟨⟨d, g⟩, rfl⟩ := Y.edge_surjective q; exact ⟨g, d, rfl⟩
  have hV_cover : ∀ x : Y.V, ∃ g, x ∈ Vg g := fun x ↦ by
    cases x with
    | ram _ hv => exact ⟨Classical.arbitrary G, Or.inl hv⟩
    | unram _ hv g => exact ⟨g, Or.inr (TrivialCoverV.lift_of_notMem hv g).symm⟩
  have hV_inter : ∀ ⦃g₁ g₂⦄, g₁ ≠ g₂ → Vg g₁ ∩ Vg g₂ ⊆ {x : Y.V | x.proj ∈ R} :=
    fun _ _ hne _ ⟨h1, h2⟩ ↦ by_contra fun hvR ↦ by
      have hEq := (h1.resolve_left hvR).symm.trans (h2.resolve_left hvR)
      rw [TrivialCoverV.lift_of_notMem (R := R) hvR,
        TrivialCoverV.lift_of_notMem (R := R) hvR] at hEq
      exact hne (TrivialCoverV.unram.inj hEq).2
  let hiso : ∀ g : G, SerreGraphIso Γ (inducedSubgraph Y (Vg g) (Eg g) (hVE g)) := fun g ↦
    { toHom := ⟨fun v ↦ ⟨TrivialCoverV.lift v g, Or.inr (by rw [TrivialCoverV.proj_lift])⟩,
        fun d ↦ ⟨(d, g), d, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      invHom := ⟨fun x ↦ x.1.proj, fun e ↦ e.1.1,
        fun e ↦ (TrivialCoverV.proj_lift (Γ.src e.1.1) e.1.2).symm, fun _ ↦ rfl⟩
      left_inv := by
        ext x
        · simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
          exact TrivialCoverV.proj_lift x g
        · simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]; rfl
      right_inv := by
        ext x
        · rcases x with ⟨w, hw⟩
          simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
          refine Subtype.ext ?_; cases w with
          | ram _ hv => exact TrivialCoverV.lift_of_mem hv g
          | unram _ hv _ => exact (hw.resolve_left hv).symm
        · rcases x with ⟨⟨_, _⟩, _, hd'⟩
          simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]
          exact Subtype.ext (Prod.ext rfl (hedge_snd hd')) }
  have hsf : ∀ g : G, segmentalForestCount (inducedSubgraph Y (Vg g) (Eg g) (hVE g))
      {u | u.1.proj ∈ R} = segmentalForestCount Γ R := fun g ↦ by
    have himg : (hiso g).toHom.mapV '' R = {u | u.1.proj ∈ R} := by
      ext ⟨w, _⟩
      refine ⟨fun ⟨u, huR, hEq⟩ ↦ ?_, fun hwR ↦ ?_⟩
      · have h1 : (TrivialCoverV.lift (R := R) u g).proj = w.proj :=
          congrArg (fun z : (inducedSubgraph Y (Vg g) (Eg g) (hVE g)).V ↦ z.1.proj) hEq
        rw [TrivialCoverV.proj_lift] at h1
        change w.proj ∈ R; exact h1 ▸ huR
      · cases w with
        | ram v hv => exact ⟨v, hv, Subtype.ext (TrivialCoverV.lift_of_mem hv g)⟩
        | unram _ hv _ => exact absurd hwR hv
    rw [← himg]; exact (segmentalForestCount_congr_iso (hiso g) R).symm
  refine ⟨?_, fun v₁ v₂ hne hR ↦ ?_⟩
  · rw [segmentalForestCount_eq_prod_of_edgePartition_same_ramified Y {x | x.proj ∈ R} Vg Eg hVE
      hE_disj hE_cover hV_cover hV_inter]
    have hprod : ∏ g : G, segmentalForestCount (inducedSubgraph Y (Vg g) (Eg g) (hVE g))
        {u | u.1 ∈ ({x : Y.V | x.proj ∈ R} : Set Y.V)} =
        ∏ _ : G, segmentalForestCount Γ R :=
      Finset.prod_congr rfl fun g _ ↦ hsf g
    rw [hprod, Finset.prod_const, Finset.card_univ]
  · have hv₁R : v₁ ∈ R := hR ▸ Or.inl rfl
    have hv₂R : v₂ ∈ R := hR ▸ Or.inr rfl
    have hRY : ({x : Y.V | x.proj ∈ R} : Set Y.V) = {.ram v₁ hv₁R, .ram v₂ hv₂R} := by
      ext x; simp only [Set.mem_ofPred_eq]
      refine ⟨fun hxR ↦ ?_, fun h ↦ h.elim (· ▸ hv₁R) (· ▸ hv₂R)⟩
      cases x with
      | ram v hv => rcases (show v ∈ ({v₁, v₂} : Set Γ.V) from hR ▸ hv) with rfl | rfl
                    exacts [Or.inl rfl, Or.inr rfl]
      | unram _ hv _ => exact absurd hxR hv
    rw [spanningTreeCount_eq_sum_of_edgePartition_pair Y (fun h ↦ hne (TrivialCoverV.ram.inj h))
      Vg Eg hVE hE_disj hE_cover hV_cover (fun _ ↦ ⟨Or.inl hv₁R, Or.inl hv₂R⟩)
      (fun _ _ h ↦ hRY ▸ hV_inter h)]
    have hterm : ∀ g₀ : G,
        (inducedSubgraph Y (Vg g₀) (Eg g₀) (hVE g₀)).toGraph.spanningTreeCount *
        ∏ g ∈ Finset.univ.erase g₀, segmentalForestCount (inducedSubgraph Y (Vg g) (Eg g) (hVE g))
          {u | u.1 ∈ ({.ram v₁ hv₁R, .ram v₂ hv₂R} : Set Y.V)} =
        Γ.toGraph.spanningTreeCount * (segmentalForestCount Γ R) ^ (Fintype.card G - 1) := by
      intro g₀; rw [← spanningTreeCount_congr_iso (hiso g₀)]
      have hprod : ∏ g ∈ Finset.univ.erase g₀,
          segmentalForestCount (inducedSubgraph Y (Vg g) (Eg g) (hVE g))
            {u | u.1 ∈ ({.ram v₁ hv₁R, .ram v₂ hv₂R} : Set Y.V)} =
          ∏ _ ∈ Finset.univ.erase g₀, segmentalForestCount Γ R :=
        Finset.prod_congr rfl fun g _ ↦ by
          rw [show {u : (inducedSubgraph Y (Vg g) (Eg g) (hVE g)).V |
              u.1 ∈ ({.ram v₁ hv₁R, .ram v₂ hv₂R} : Set Y.V)} = {u | u.1.proj ∈ R} by
            ext u; exact (Set.ext_iff.mp hRY u.1).symm]
          exact hsf g
      rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ g₀),
        Finset.card_univ]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]

private theorem factor_sum_admissible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (adm : Finset (Finset ι)) (m l : ℕ) (hm : 1 ≤ m)
    (hcard : ∀ I ∈ adm, I.card = l) (k f : ι → ℕ) :
    ∑ I ∈ adm, (∏ i ∈ I, m * k i * f i ^ (m - 1)) * (∏ i ∈ Finset.univ \ I, f i ^ m) =
      (∑ I ∈ adm, (∏ i ∈ I, k i) * (∏ i ∈ Finset.univ \ I, f i)) *
        m ^ l * ∏ i : ι, f i ^ (m - 1) := by
  have hterm : ∀ I ∈ adm,
      (∏ i ∈ I, m * k i * f i ^ (m - 1)) * (∏ i ∈ Finset.univ \ I, f i ^ m) =
        ((∏ i ∈ I, k i) * (∏ i ∈ Finset.univ \ I, f i)) *
          (m ^ l * ∏ i : ι, f i ^ (m - 1)) := fun I hI ↦ by
    have hpow : ∀ i, f i ^ m = f i * f i ^ (m - 1) := fun i ↦ by
      conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, hcard I hI, hpow,
      Finset.prod_mul_distrib]
    have hprod : (∏ i ∈ I, f i ^ (m - 1)) * (∏ i ∈ Finset.univ \ I, f i ^ (m - 1)) =
        ∏ i : ι, f i ^ (m - 1) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ I)]
    calc m ^ l * (∏ i ∈ I, k i) * (∏ i ∈ I, f i ^ (m - 1)) *
          ((∏ i ∈ Finset.univ \ I, f i) * (∏ i ∈ Finset.univ \ I, f i ^ (m - 1)))
        = ((∏ i ∈ I, k i) * (∏ i ∈ Finset.univ \ I, f i)) *
            (m ^ l * ((∏ i ∈ I, f i ^ (m - 1)) *
              (∏ i ∈ Finset.univ \ I, f i ^ (m - 1)))) := by ring
      _ = _ := by rw [hprod]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, mul_assoc]

private theorem trivialBranchedGCover_connected {Γ : SerreGraph} {R : Set Γ.V} {G : Type*}
    [Nonempty G] (hconn : Γ.Connected) (hR : R.Nonempty) :
    (trivialBranchedGCover Γ R G).Connected := by
  obtain ⟨r₀, hr₀⟩ := hR
  refine (SerreGraph.connected_iff _).mpr ⟨⟨.ram r₀ hr₀⟩,
    SerreGraph.preconnected_of_forall_nonempty_path _ (.ram r₀ hr₀) fun w ↦ ?_⟩
  let g : G := match w with | .ram _ _ => Classical.arbitrary G | .unram _ _ g => g
  obtain ⟨bp⟩ := (SerreGraph.preconnected_iff _).mp ((SerreGraph.connected_iff _).mp hconn).2
    r₀ w.proj
  have hlift : ∀ {a b : Γ.V} (q : Γ.Path a b),
      Nonempty ((trivialBranchedGCover Γ R G).Path (TrivialCoverV.lift a g)
        (TrivialCoverV.lift b g)) := fun q ↦ by
    induction q with
    | nil => exact ⟨.nil⟩
    | @cons b c q d ih =>
      obtain ⟨lq⟩ := ih; rcases d with ⟨e, hs, ht⟩
      exact ⟨lq.cons ((trivialBranchedGCover Γ R G).dart (e, g) |>.cast
        (by change TrivialCoverV.lift (Γ.src e) g = _; rw [hs])
        (by
          change TrivialCoverV.lift (Γ.src (Γ.rev e)) g = _
          rw [show Γ.src (Γ.rev e) = c from ht]))⟩
  obtain ⟨lp⟩ := hlift bp
  have hww : TrivialCoverV.lift w.proj g = w := by
    cases w with
    | ram _ hv => exact TrivialCoverV.lift_of_mem hv g
    | unram _ hv g' => exact TrivialCoverV.lift_of_notMem hv g'
  rw [TrivialCoverV.lift_of_mem hr₀ g, hww] at lp; exact ⟨lp⟩

private theorem spanningTreeCount_trivialBranchedGCover_of_blockPart {Γ : SerreGraph}
    {R : Set Γ.V} {ι G : Type*} [Fintype ι] [Fintype G] [Nonempty G] [Finite Γ.V] [Finite Γ.E]
    (hR : R.Nonempty) (P : BlockPart Γ R ι) :
    (trivialBranchedGCover Γ R G).toGraph.spanningTreeCount =
      Γ.toGraph.spanningTreeCount * (Fintype.card G) ^ (Nat.card R - 1) *
        ∏ i : ι, (segmentalForestCount (P.block i) (P.blockRam i)) ^ (Fintype.card G - 1) := by
  classical
  let Y := trivialBranchedGCover Γ R G
  have _ : Finite Y.V := trivialCoverV_finite
  have _ : Finite Y.E := inferInstanceAs (Finite (Γ.E × G))
  have _ : Finite Y.Edge := Finite.of_surjective Y.edge Y.edge_surjective
  have _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  let RY : Set Y.V := {x | x.proj ∈ R}
  let VY : ι → Set Y.V := fun i ↦ {x | x.proj ∈ P.V i}
  let EY : ι → Set Y.Edge := fun i ↦ {q | homEdgeMap (trivialBranchedGCoverProj Γ R G) q ∈ P.E i}
  have hVEY : ∀ i {e : Y.E}, Y.edge e ∈ EY i → Y.src e ∈ VY i ∧ Y.tgt e ∈ VY i := by
    intro i ⟨d, g⟩ h
    have h' : homEdgeMap (trivialBranchedGCoverProj Γ R G) (Y.edge (d, g)) ∈ P.E i := h
    rw [homEdgeMap_edge (trivialBranchedGCoverProj Γ R G) (d, g)] at h'
    have h1 := P.hVE i h'
    exact ⟨by
        change (TrivialCoverV.lift (Γ.src d) g).proj ∈ P.V i
        rw [TrivialCoverV.proj_lift]; exact h1.1,
      by
        change (TrivialCoverV.lift (Γ.src (Γ.rev d)) g).proj ∈ P.V i
        rw [TrivialCoverV.proj_lift]; exact h1.2⟩
  let hblockIso : ∀ i : ι, SerreGraphIso (trivialBranchedGCover (P.block i) (P.blockRam i) G)
      (inducedSubgraph Y (VY i) (EY i) (hVEY i)) := fun i ↦
    { toHom :=
        { mapV := fun x ↦ match x with
            | .ram u hu => ⟨.ram u.1 (P.mem_blockRam_iff i |>.mp hu), u.2⟩
            | .unram u hu g => ⟨.unram u.1 (fun h ↦ hu ((P.mem_blockRam_iff i).mpr h)) g, u.2⟩
          mapE := fun e ↦ ⟨(e.1.1, e.2), by
            change homEdgeMap (trivialBranchedGCoverProj Γ R G) (Y.edge (e.1.1, e.2)) ∈ P.E i
            rw [homEdgeMap_edge (trivialBranchedGCoverProj Γ R G) (e.1.1, e.2)]; exact e.1.2⟩
          map_src := fun ⟨⟨d, hd⟩, g⟩ ↦ Subtype.ext (by
            have hL : ((inducedSubgraph Y (VY i) (EY i) (hVEY i)).src
                ⟨(d, g), by
                  change homEdgeMap (trivialBranchedGCoverProj Γ R G) (Y.edge (d, g)) ∈ P.E i
                  rw [homEdgeMap_edge (trivialBranchedGCoverProj Γ R G) (d, g)]; exact hd⟩).1 =
                TrivialCoverV.lift (Γ.src d) g := rfl
            refine hL.trans ?_
            have hR : ∀ z : TrivialCoverV (P.block i) (P.blockRam i) G,
                (match z with
                | .ram u hu => (⟨.ram u.1 ((P.mem_blockRam_iff i).mp hu), u.2⟩ :
                    (inducedSubgraph Y (VY i) (EY i) (hVEY i)).V)
                | .unram u hu g => ⟨.unram u.1 (fun h ↦ hu ((P.mem_blockRam_iff i).mpr h)) g,
                    u.2⟩).1 =
                (match z with
                | .ram u hu => TrivialCoverV.ram u.1 ((P.mem_blockRam_iff i).mp hu)
                | .unram u hu g =>
                    TrivialCoverV.unram u.1 (fun h ↦ hu ((P.mem_blockRam_iff i).mpr h)) g) :=
              fun z ↦ by cases z <;> rfl
            have hmid : TrivialCoverV.lift (R := R) (Γ.src d) g =
                (match TrivialCoverV.lift (R := P.blockRam i) ((P.block i).src ⟨d, hd⟩) g with
                | .ram u hu => TrivialCoverV.ram u.1 ((P.mem_blockRam_iff i).mp hu)
                | .unram u hu g =>
                    TrivialCoverV.unram u.1 (fun h ↦ hu ((P.mem_blockRam_iff i).mpr h)) g) := by
              by_cases h : Γ.src d ∈ R
              · rw [TrivialCoverV.lift_of_mem h,
                  TrivialCoverV.lift_of_mem
                    ((P.mem_blockRam_iff i).mpr (show ((P.block i).src ⟨d, hd⟩).1 ∈ R from h))]
                rfl
              · rw [TrivialCoverV.lift_of_notMem h,
                  TrivialCoverV.lift_of_notMem
                    (show (P.block i).src ⟨d, hd⟩ ∉ P.blockRam i from
                      fun hm ↦ h ((P.mem_blockRam_iff i).mp hm))]
                rfl
            exact hmid.trans (hR _).symm)
          map_rev := fun _ ↦ rfl }
      invHom :=
        { mapV := fun x ↦ match x.1, x.2 with
            | .ram v hv, hx => .ram ⟨v, hx⟩ ((P.mem_blockRam_iff i).mpr hv)
            | .unram v hv g, hx =>
              .unram ⟨v, hx⟩ (fun h ↦ hv ((P.mem_blockRam_iff i).mp h)) g
          mapE := fun e ↦ (⟨e.1.1, by
            have h' : homEdgeMap (trivialBranchedGCoverProj Γ R G) (Y.edge e.1) ∈ P.E i := e.2
            rwa [homEdgeMap_edge (trivialBranchedGCoverProj Γ R G) e.1] at h'⟩, e.1.2)
          map_src := fun ⟨⟨d, g⟩, hd⟩ ↦ by
            have h1 : Γ.edge d ∈ P.E i := by
              have h' : homEdgeMap (trivialBranchedGCoverProj Γ R G) (Y.edge (d, g)) ∈ P.E i := hd
              rwa [homEdgeMap_edge (trivialBranchedGCoverProj Γ R G) (d, g)] at h'
            have hY : ((inducedSubgraph Y (VY i) (EY i) (hVEY i)).src ⟨(d, g), hd⟩).1 =
                TrivialCoverV.lift (Γ.src d) g := rfl
            generalize (inducedSubgraph Y (VY i) (EY i) (hVEY i)).src ⟨(d, g), hd⟩ = x at hY ⊢
            rcases x with ⟨w, hw⟩; change w = TrivialCoverV.lift (Γ.src d) g at hY
            change TrivialCoverV.lift (R := P.blockRam i) ((P.block i).src ⟨d, h1⟩) g = _
            by_cases h : Γ.src d ∈ R
            · rw [TrivialCoverV.lift_of_mem h] at hY; subst hY
              rw [TrivialCoverV.lift_of_mem
                ((P.mem_blockRam_iff i).mpr (show ((P.block i).src ⟨d, h1⟩).1 ∈ R from h))]
              rfl
            · rw [TrivialCoverV.lift_of_notMem h] at hY; subst hY
              rw [TrivialCoverV.lift_of_notMem (fun hm ↦ h ((P.mem_blockRam_iff i).mp hm))]
              rfl
          map_rev := fun _ ↦ rfl }
      left_inv := by
        ext x
        · simp only [SerreGraph.Hom.comp_mapV, Function.comp_apply, SerreGraph.Hom.id_mapV]
          cases x <;> rfl
        · simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]; rfl
      right_inv := by
        ext x
        · simp only [SerreGraph.Hom.comp_mapV, Function.comp_apply, SerreGraph.Hom.id_mapV]
          rcases x with ⟨w, hw⟩; cases w <;> rfl
        · simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]; rfl }
  have hcardEq : ∀ i : ι, Nat.card {x : Y.V // x ∈ VY i ∧ x ∈ RY} =
      Nat.card {u : Γ.V // u ∈ P.V i ∧ u ∈ R} := fun i ↦ Nat.card_congr
    ⟨fun ⟨x, hV, hR⟩ ↦ ⟨x.proj, hV, hR⟩, fun ⟨u, hV, hR⟩ ↦ ⟨.ram u hR, hV, hR⟩,
     fun ⟨x, _, hR⟩ ↦ Subtype.ext (by
       cases x with | ram _ _ => rfl | unram _ hv _ => exact absurd hR hv), fun _ ↦ rfl⟩
  let PY : BlockPart Y RY ι :=
    { V := VY, E := EY, hVE := hVEY
      hE_disj := fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        Set.disjoint_left.mp (P.hE_disj hne) h1 h2
      hE_cover := fun q ↦ P.hE_cover (homEdgeMap (trivialBranchedGCoverProj Γ R G) q)
      hV_cover_unram := fun x hxR ↦ P.hV_cover_unram x.proj hxR
      hV_inter := fun _ _ hne _ hx ↦ P.hV_inter hne hx
      hconn := fun i ↦ serreGraphIso_connected (hblockIso i) (trivialBranchedGCover_connected
        (P.hconn i) (Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp (by
          rw [P.card_blockRam i]; rcases P.hcard i with h | h <;> omega)).1))
      hcard := fun i ↦ by rw [hcardEq i]; exact P.hcard i }
  let eR : R ≃ RY :=
    ⟨fun ⟨v, hv⟩ ↦ ⟨.ram v hv, hv⟩, fun ⟨x, hx⟩ ↦ ⟨x.proj, hx⟩, fun _ ↦ rfl,
     fun ⟨x, hx⟩ ↦ Subtype.ext (by
       cases x with | ram _ _ => rfl | unram _ hv _ => exact absurd hx hv)⟩
  let adm := (Finset.univ : Finset (Finset ι)).filter
    (fun I : Finset ι ↦ (I : Set ι) ∈ P.contractedGraph.spanningTreeSets)
  have hsumP := P.spanningTreeCount_eq_sum hR adm (fun I ↦ by simp [adm])
  have hsumY := PY.spanningTreeCount_eq_sum ⟨.ram hR.some hR.some_mem, hR.some_mem⟩ adm fun I ↦ by
    simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and]
    exact BlockPart.contractedGraph_spanningTreeSets_congr P PY eR
      (fun i ↦ by rw [P.isTwo_def, PY.isTwo_def, hcardEq i]) (fun _ _ ↦ Iff.rfl) _
  have hcard_adm : ∀ I ∈ adm, I.card = Nat.card R - 1 := fun I hI ↦ by
    have hnc := P.ncard_eq_card_ram_sub_one_of_mem_contracted (Finset.mem_filter.mp hI).2
    rwa [Set.ncard_coe_finset] at hnc
  have hblock_sf : ∀ i : ι, segmentalForestCount (PY.block i) (PY.blockRam i) =
      (segmentalForestCount (P.block i) (P.blockRam i)) ^ Fintype.card G := fun i ↦ by
    have _ : Finite (P.block i).E := inferInstanceAs (Finite {e : Γ.E // Γ.edge e ∈ P.E i})
    have himg : (hblockIso i).toHom.mapV '' {x | x.proj ∈ P.blockRam i} = PY.blockRam i := by
      ext ⟨w, hw⟩; refine ⟨fun ⟨x, hxR, hEq⟩ ↦ ?_, fun hwR ↦ ?_⟩
      · cases x with
        | ram u hu =>
          have hEq' : u.1 = w.proj := congrArg (fun z : (PY.block i).V ↦ z.1.proj) hEq
          exact (PY.mem_blockRam_iff i).mpr
            (show w.proj ∈ R from hEq' ▸ ((P.mem_blockRam_iff i).mp hu))
        | unram _ hu _ => exact absurd hxR hu
      · cases w with
        | ram v hv => exact ⟨.ram ⟨v, hw⟩ ((P.mem_blockRam_iff i).mpr hv),
            (P.mem_blockRam_iff i).mpr hv, rfl⟩
        | unram _ hv _ => exact absurd ((PY.mem_blockRam_iff i).mp hwR) hv
    rw [← himg, ← segmentalForestCount_congr_iso (hblockIso i)]
    exact (trivialBranchedGCover_sheet_counts (Γ := P.block i) (R := P.blockRam i) (G := G)).1
  have hblock_st : ∀ i : ι, P.isTwo i → (PY.block i).toGraph.spanningTreeCount =
      Fintype.card G * (P.block i).toGraph.spanningTreeCount *
        (segmentalForestCount (P.block i) (P.blockRam i)) ^ (Fintype.card G - 1) := fun i hi ↦ by
    have _ : Finite (P.block i).E := inferInstanceAs (Finite {e : Γ.E // Γ.edge e ∈ P.E i})
    obtain ⟨v₁, v₂, hne, hEq, _⟩ := P.exists_pair_ram_of_isTwo hi
    rw [← spanningTreeCount_congr_iso (hblockIso i)]
    exact (trivialBranchedGCover_sheet_counts (Γ := P.block i) (R := P.blockRam i) (G := G)).2
      v₁ v₂ hne hEq
  rw [hsumY]
  have hterm : ∀ I ∈ adm,
      (∏ i ∈ I, (PY.block i).toGraph.spanningTreeCount) *
      (∏ i ∈ Finset.univ \ I, segmentalForestCount (PY.block i) (PY.blockRam i)) =
      (∏ i ∈ I, Fintype.card G * (P.block i).toGraph.spanningTreeCount *
          (segmentalForestCount (P.block i) (P.blockRam i)) ^ (Fintype.card G - 1)) *
      (∏ i ∈ Finset.univ \ I,
        (segmentalForestCount (P.block i) (P.blockRam i)) ^ Fintype.card G) :=
    fun I hI ↦ congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i hi ↦
        hblock_st i (P.isTwo_of_mem_contracted_spanningTreeSets (Finset.mem_filter.mp hI).2 hi))
      (Finset.prod_congr rfl fun i _ ↦ hblock_sf i)
  rw [Finset.sum_congr rfl hterm,
    factor_sum_admissible adm (Fintype.card G) (Nat.card R - 1) Fintype.card_pos hcard_adm, ← hsumP]

end TrivialGCover

/-! ### 2. Layer-to-Trivial-Cover Isomorphisms -/

section LayerIsomorphisms

private theorem layerInertiaSubgroup_eq_ker_transition {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) {v : T.base.V} (hv : v ∈ T.ramified) {m : ℕ}
    (hm : T.inertiaLevel v ≤ m) :
    T.layerInertiaSubgroup m v = (padicQuotientTransition p hm).ker := by
  ext y; obtain ⟨x, rfl⟩ := padicQuotientProj_surjective p m y
  change padicQuotientProj p m x ∈ (T.inertiaSubgroup v).map (padicQuotientProj p m) ↔ _
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, padicQuotientTransition_proj,
    T.inertiaSubgroup_of_mem hv, TauCeti.padicIntLevel_toSubgroup]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have h1 := congrArg (padicQuotientTransition p hm) hzx
  rw [padicQuotientTransition_proj, padicQuotientTransition_proj] at h1; rwa [← h1]

private noncomputable def relaxIsoTrivialCover {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (htriv : ∀ e, T.voltage.1 e = 1) {n₀ n : ℕ}
    (hstab : ∀ v ∈ T.ramified, T.inertiaLevel v ≤ n₀) (hn : n₀ ≤ n) :
    SerreGraphIso (T.layerGraph n)
      (trivialBranchedGCover (T.layerGraph n₀) {x | x.1 ∈ T.ramified}
        (padicQuotientTransition p hn).ker) := by
  classical
  let Gn₀ := Multiplicative (ZMod (p ^ n₀))
  let Gn := Multiplicative (ZMod (p ^ n))
  let π := padicQuotientTransition p hn
  let Rn₀ : Set (T.layerGraph n₀).V := {x | x.1 ∈ T.ramified}
  have hπ_surj : Function.Surjective π := padicQuotientTransition_surjective p hn
  have hrev_k : ∀ (k : ℕ) (d : T.base.E) (g : Multiplicative (ZMod (p ^ k))),
      (T.layerGraph k).rev (d, g) = (T.base.rev d, g) := fun k d g ↦
    Prod.ext rfl (by
      change g * padicQuotientProj p k (T.voltage.1 d) = g; rw [htriv d, map_one, mul_one])
  have hcomap : ∀ {v : T.base.V} (hv : v ∈ T.ramified),
      (T.layerInertiaSubgroup n₀ v).comap π = T.layerInertiaSubgroup n v := fun {v} hv ↦ by
    rw [layerInertiaSubgroup_eq_ker_transition T hv (hstab v hv),
      layerInertiaSubgroup_eq_ker_transition T hv ((hstab v hv).trans hn)]
    ext x; obtain ⟨z, rfl⟩ := padicQuotientProj_surjective p n x
    dsimp only [π]
    simp only [Subgroup.mem_comap, MonoidHom.mem_ker, padicQuotientTransition_proj]
  have hR_bij : ∀ {v : T.base.V} (hv : v ∈ T.ramified),
      Function.Bijective (QuotientGroup.map (T.layerInertiaSubgroup n v)
        (T.layerInertiaSubgroup n₀ v) π
        (Subgroup.map_le_iff_le_comap.mp (le_of_eq (T.map_layerInertiaSubgroup hn v)))) :=
    fun hv ↦ ⟨fun q₁ q₂ h ↦ by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective _ q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective _ q₂
      change (QuotientGroup.mk (π g₁) : Gn₀ ⧸ T.layerInertiaSubgroup n₀ _) =
        QuotientGroup.mk (π g₂) at h
      change (QuotientGroup.mk g₁ : Gn ⧸ T.layerInertiaSubgroup n _) = QuotientGroup.mk g₂
      rw [QuotientGroup.eq] at h ⊢
      rw [← hcomap hv]; simpa [Subgroup.mem_comap, map_mul, map_inv] using h,
    fun q ↦ by
      obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective _ q
      obtain ⟨g, rfl⟩ := hπ_surj g₀; exact ⟨QuotientGroup.mk g, rfl⟩⟩
  have hbot : ∀ (k : ℕ) {v : T.base.V} (hv : v ∉ T.ramified),
      Function.Bijective (QuotientGroup.mk :
        Multiplicative (ZMod (p ^ k)) →
          Multiplicative (ZMod (p ^ k)) ⧸ T.layerInertiaSubgroup k v) := fun k _ hv ↦
    ⟨fun g₁ g₂ h ↦ by
      have h' : (QuotientGroup.mk g₁ : Multiplicative (ZMod (p ^ k)) ⧸
          T.layerInertiaSubgroup k _) = QuotientGroup.mk g₂ := h
      rw [QuotientGroup.eq, layer_inertia_eq_bot_of_notMem T k hv, Subgroup.mem_bot] at h'
      exact inv_mul_eq_one.mp h', QuotientGroup.mk'_surjective _⟩
  let sec : Gn₀ → Gn := fun g₀ ↦ (hπ_surj g₀).choose
  have hsec : ∀ g₀, π (sec g₀) = g₀ := fun g₀ ↦ (hπ_surj g₀).choose_spec
  let splitG : Gn ≃ Gn₀ × π.ker :=
    ⟨fun g ↦ (π g, ⟨g * (sec (π g))⁻¹, by simp [MonoidHom.mem_ker, hsec]⟩),
     fun p ↦ p.2.1 * sec p.1, fun g ↦ inv_mul_cancel_right g (sec (π g)),
     fun ⟨g₀, k⟩ ↦ Prod.ext (by simp [MonoidHom.mem_ker.mp k.2, hsec])
       (Subtype.ext (by simp [MonoidHom.mem_ker.mp k.2, hsec]))⟩
  let eBot (k : ℕ) {v : T.base.V} (hv : v ∉ T.ramified) := Equiv.ofBijective _ (hbot k hv)
  let eRam {v : T.base.V} (hv : v ∈ T.ramified) := Equiv.ofBijective _ (hR_bij hv)
  exact
    { toHom :=
        { mapV := fun x ↦ if hv : x.1 ∈ T.ramified then .ram ((layerTransition T hn).mapV x) hv
            else .unram ((layerTransition T hn).mapV x) hv (splitG ((eBot n hv).symm x.2)).2
          mapE := fun e ↦ ((e.1, π e.2), (splitG e.2).2)
          map_src := fun ⟨d, g⟩ ↦ by
            change TrivialCoverV.lift (R := Rn₀) ((T.layerGraph n₀).src (d, π g)) (splitG g).2 =
              if hv : T.base.src d ∈ T.ramified
              then .ram ((layerTransition T hn).mapV ((T.layerGraph n).src (d, g))) hv
              else .unram ((layerTransition T hn).mapV ((T.layerGraph n).src (d, g))) hv
                (splitG ((eBot n hv).symm (QuotientGroup.mk g))).2
            by_cases hv : T.base.src d ∈ T.ramified
            · rw [TrivialCoverV.lift_of_mem (show (T.layerGraph n₀).src (d, π g) ∈ Rn₀ from hv)]
              simp only [hv, ↓reduceDIte]; rfl
            · rw [TrivialCoverV.lift_of_notMem (show (T.layerGraph n₀).src (d, π g) ∉ Rn₀ from hv)]
              simp only [hv, ↓reduceDIte]
              exact congrArg (TrivialCoverV.unram ((T.layerGraph n₀).src (d, π g)) hv)
                (congrArg (fun z ↦ (splitG z).2) ((eBot n hv).symm_apply_apply g).symm)
          map_rev := fun ⟨d, g⟩ ↦ by
            have h1 := hrev_k n d g; have h2 := hrev_k n₀ d (π g)
            change ((((T.layerGraph n).rev (d, g)).1, π ((T.layerGraph n).rev (d, g)).2),
                (splitG ((T.layerGraph n).rev (d, g)).2).2) =
              ((T.layerGraph n₀).rev (d, π g), (splitG g).2)
            rw [h1, h2]; rfl }
      invHom :=
        { mapV := fun w ↦ match w with
            | .ram x₀ hv => ⟨x₀.1, (eRam hv).symm x₀.2⟩
            | .unram x₀ hv k => ⟨x₀.1, QuotientGroup.mk (splitG.symm ((eBot n₀ hv).symm x₀.2, k))⟩
          mapE := fun e ↦ (e.1.1, splitG.symm (e.1.2, e.2))
          map_src := fun ⟨⟨d, g₀⟩, k⟩ ↦ by
            dsimp only [trivialBranchedGCover]
            by_cases hv : T.base.src d ∈ T.ramified
            · rw [TrivialCoverV.lift_of_mem (show (T.layerGraph n₀).src (d, g₀) ∈ Rn₀ from hv)]
              refine Sigma.ext rfl (heq_of_eq ((hR_bij hv).1 ?_))
              have hR : (eRam hv) ((eRam hv).symm (QuotientGroup.mk g₀)) = QuotientGroup.mk g₀ :=
                (eRam hv).apply_symm_apply (QuotientGroup.mk g₀)
              change QuotientGroup.mk (π (k.1 * sec g₀)) =
                (eRam hv) ((eRam hv).symm (QuotientGroup.mk g₀))
              rw [hR, map_mul, MonoidHom.mem_ker.mp k.2, one_mul, hsec]
            · rw [TrivialCoverV.lift_of_notMem (show (T.layerGraph n₀).src (d, g₀) ∉ Rn₀ from hv)]
              exact Sigma.ext rfl (heq_of_eq (congrArg QuotientGroup.mk
                (congrArg (fun z ↦ splitG.symm (z, k)) ((eBot n₀ hv).symm_apply_apply g₀).symm)))
          map_rev := fun ⟨⟨d, g₀⟩, k⟩ ↦ by
            have h1 := hrev_k n₀ d g₀; have h2 := hrev_k n d (splitG.symm (g₀, k))
            change (((T.layerGraph n₀).rev (d, g₀)).1,
                splitG.symm (((T.layerGraph n₀).rev (d, g₀)).2, k)) =
              (T.layerGraph n).rev (d, splitG.symm (g₀, k))
            rw [h1, h2] }
      left_inv := by
        ext x
        · simp only [SerreGraph.Hom.comp_mapV, Function.comp_apply, SerreGraph.Hom.id_mapV]
          rcases x with ⟨v, q⟩; by_cases hv : v ∈ T.ramified
          · simp only [hv, ↓reduceDIte]
            exact Sigma.ext rfl (heq_of_eq ((eRam hv).symm_apply_apply q))
          · simp only [hv, ↓reduceDIte]
            obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q
            refine Sigma.ext rfl (heq_of_eq ?_)
            have h1 : (eBot n hv).symm (QuotientGroup.mk g) = g := (eBot n hv).symm_apply_apply g
            have h2 : (eBot n₀ hv).symm (QuotientGroup.mk (π g)) = π g :=
              (eBot n₀ hv).symm_apply_apply (π g)
            change QuotientGroup.mk (splitG.symm ((eBot n₀ hv).symm (QuotientGroup.mk (π g)),
              (splitG ((eBot n hv).symm (QuotientGroup.mk g))).2)) = QuotientGroup.mk g
            rw [h1, h2]; exact congrArg QuotientGroup.mk (splitG.symm_apply_apply g)
        · simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]
          exact Prod.ext rfl (splitG.symm_apply_apply x.2)
      right_inv := by
        have hram : ∀ {x y : (T.layerGraph n₀).V} (hx : x ∈ Rn₀) (hy : y ∈ Rn₀),
            x = y → TrivialCoverV.ram (G := π.ker) x hx = TrivialCoverV.ram y hy := by
          intro _ _ _ _ h; subst h; rfl
        have hunram : ∀ {x y : (T.layerGraph n₀).V} (hx : x ∉ Rn₀) (hy : y ∉ Rn₀)
            {k₁ k₂ : π.ker}, x = y → k₁ = k₂ →
            TrivialCoverV.unram x hx k₁ = TrivialCoverV.unram y hy k₂ := by
          intro _ _ _ _ _ _ h1 h2; subst h1 h2; rfl
        ext x
        · simp only [SerreGraph.Hom.comp_mapV, Function.comp_apply, SerreGraph.Hom.id_mapV]
          cases x with
          | ram x₀ hv =>
            rcases x₀ with ⟨v, q₀⟩
            have hv' : v ∈ T.ramified := hv
            have h1 : (layerTransition T hn).mapV ⟨v, (eRam hv').symm q₀⟩ = ⟨v, q₀⟩ :=
              Sigma.ext rfl (heq_of_eq ((eRam hv').apply_symm_apply q₀))
            change (if hv'' : v ∈ T.ramified
              then TrivialCoverV.ram ((layerTransition T hn).mapV ⟨v, (eRam hv').symm q₀⟩) hv''
              else _) = TrivialCoverV.ram (⟨v, q₀⟩ : (T.layerGraph n₀).V) hv
            simp only [hv', ↓reduceDIte]
            exact hram _ _ h1
          | unram x₀ hv k =>
            rcases x₀ with ⟨v, q₀⟩
            have hv' : v ∉ T.ramified := hv
            let g := splitG.symm ((eBot n₀ hv').symm q₀, k)
            have hg1 : π g = (eBot n₀ hv').symm q₀ := congrArg Prod.fst (splitG.apply_symm_apply _)
            have htr : (layerTransition T hn).mapV ⟨v, QuotientGroup.mk g⟩ = ⟨v, q₀⟩ := by
              refine Sigma.ext rfl (heq_of_eq ?_)
              change QuotientGroup.mk (π g) = q₀; rw [hg1]; exact (eBot n₀ hv').apply_symm_apply q₀
            have hk : (splitG ((eBot n hv').symm (QuotientGroup.mk g))).2 = k := by
              have h1 : (eBot n hv').symm (QuotientGroup.mk g) = g :=
                (eBot n hv').symm_apply_apply g
              rw [h1]; exact congrArg Prod.snd (splitG.apply_symm_apply _)
            change (if hv'' : v ∈ T.ramified then _
              else TrivialCoverV.unram ((layerTransition T hn).mapV ⟨v, QuotientGroup.mk g⟩) hv''
                (splitG ((eBot n hv').symm (QuotientGroup.mk g))).2) =
              TrivialCoverV.unram (⟨v, q₀⟩ : (T.layerGraph n₀).V) hv k
            simp only [hv', ↓reduceDIte]
            exact hunram _ _ htr hk
        · simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE, id_eq]
          rcases x with ⟨⟨d, g₀⟩, k⟩
          change ((d, (splitG (splitG.symm (g₀, k))).1),
              (splitG (splitG.symm (g₀, k))).2) = ((d, g₀), k)
          rw [splitG.apply_symm_apply] }

private noncomputable def layerIsoTrivialCover {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (htot : T.IsTotallyRamified) (htriv : ∀ e, T.voltage.1 e = 1) (n : ℕ) :
    SerreGraphIso (T.layerGraph n)
      (trivialBranchedGCover T.base T.ramified (Multiplicative (ZMod (p ^ n)))) := by
  classical
  let G := Multiplicative (ZMod (p ^ n))
  have hrev_eq : ∀ (d : T.base.E) (g : G), (T.layerGraph n).rev (d, g) = (T.base.rev d, g) :=
    fun d g ↦ Prod.ext rfl (by
      change g * padicQuotientProj p n (T.voltage.1 d) = g; rw [htriv d, map_one, mul_one])
  have hbot : ∀ {v : T.base.V} (hv : v ∉ T.ramified),
      Function.Bijective (QuotientGroup.mk : G → G ⧸ T.layerInertiaSubgroup n v) := fun hv ↦
    ⟨fun g₁ g₂ h ↦ by
      rw [QuotientGroup.eq, layer_inertia_eq_bot_of_notMem T n hv, Subgroup.mem_bot] at h
      exact inv_mul_eq_one.mp h, QuotientGroup.mk'_surjective _⟩
  exact
    { toHom :=
        { mapV := fun ⟨v, q⟩ ↦ if h : v ∈ T.ramified then .ram v h
            else .unram v h ((Equiv.ofBijective _ (hbot h)).symm q)
          mapE := id
          map_src := fun ⟨d, g⟩ ↦ by
            change TrivialCoverV.lift (T.base.src d) g =
              if h : T.base.src d ∈ T.ramified then .ram (T.base.src d) h
              else .unram (T.base.src d) h
                ((Equiv.ofBijective _ (hbot h)).symm (QuotientGroup.mk g))
            by_cases h : T.base.src d ∈ T.ramified
            · rw [TrivialCoverV.lift_of_mem h]; simp only [h, ↓reduceDIte]
            · rw [TrivialCoverV.lift_of_notMem h]; simp only [h, ↓reduceDIte]
              exact congrArg (TrivialCoverV.unram _ h)
                ((Equiv.ofBijective _ (hbot h)).symm_apply_apply g).symm
          map_rev := fun ⟨d, g⟩ ↦ hrev_eq d g }
      invHom :=
        { mapV := fun x ↦ match x with
            | .ram v _ => ⟨v, 1⟩
            | .unram v _ g => ⟨v, QuotientGroup.mk g⟩
          mapE := id
          map_src := fun ⟨d, g⟩ ↦ by
            change (⟨T.base.src d, QuotientGroup.mk g⟩ : (T.layerGraph n).V) =
              match TrivialCoverV.lift (R := T.ramified) (T.base.src d) g with
              | .ram v _ => ⟨v, 1⟩ | .unram v _ g => ⟨v, QuotientGroup.mk g⟩
            by_cases h : T.base.src d ∈ T.ramified
            · rw [TrivialCoverV.lift_of_mem h]
              exact Sigma.ext rfl (heq_of_eq
                (@Subsingleton.elim _ (layer_inertia_subsingleton_of_ram T htot n h) _ _))
            · rw [TrivialCoverV.lift_of_notMem h]
          map_rev := fun ⟨d, g⟩ ↦ (hrev_eq d g).symm }
      left_inv := by
        ext x
        · simp only [SerreGraph.Hom.comp_mapV, Function.comp_apply, SerreGraph.Hom.id_mapV]
          rcases x with ⟨v, q⟩; by_cases h : v ∈ T.ramified
          · simp only [h, ↓reduceDIte]
            exact Sigma.ext rfl (heq_of_eq
              (@Subsingleton.elim _ (layer_inertia_subsingleton_of_ram T htot n h) _ _))
          · simp only [h, ↓reduceDIte]
            exact Sigma.ext rfl (heq_of_eq ((Equiv.ofBijective _ (hbot h)).apply_symm_apply q))
        · simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE, id]; rfl
      right_inv := by
        ext x
        · simp only [SerreGraph.Hom.comp_mapV, Function.comp_apply, SerreGraph.Hom.id_mapV, id_eq]
          cases x with
          | ram _ hv => simp only [hv, ↓reduceDIte]; rfl
          | unram v hv g =>
            simp only [hv, ↓reduceDIte]
            exact congrArg (TrivialCoverV.unram v hv)
              ((Equiv.ofBijective _ (hbot hv)).symm_apply_apply g)
        · simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE, id]; rfl }

end LayerIsomorphisms

/-! ### 3. Remarks 5.16, 5.25, 5.13, Theorem 5.12 (Theorem A), and Theorem 5.18 -/

section MainTrivialVoltageTheorems

/-- Remarks 5.16 and 5.25 (`main.tex:2309-2312`, `main.tex:2841`): under a trivial voltage
assignment on a totally ramified branched `ℤ_p`-tower, the segmental spanning-forest count of any
segment layer `S^s_n` is `F_{t_s}(S^s) ^ (p ^ n)`. -/
theorem segmentalForestCount_segmentLayer_of_trivial_voltage {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p)
    (hweak : HasWeakSegmentDecomposition T.base T.ramified)
    (htot : T.IsTotallyRamified) (htriv : ∀ e, T.voltage.1 e = 1)
    (s : SegmentId T.base T.ramified) (n : ℕ) :
    segmentalForestCount ((segmentIdTower T hweak s).layerGraph n)
        {x | x.1 ∈ (segmentIdTower T hweak s).ramified} =
      (segmentalForestCount (segGraph T.base T.ramified s)
        (segRamified T.base T.ramified s)) ^ (p ^ n) := by
  let Ts := segmentIdTower T hweak s
  have h1 := segmentalForestCount_layerGraph_of_trivial_voltage Ts
    (fun u hu ↦ htot u.1 hu) (fun d ↦ htriv d.1) n
  rw [layerRamified_def] at h1
  have hbase : segmentalForestCount Ts.base Ts.ramified =
      segmentalForestCount (segGraph T.base T.ramified s) (segRamified T.base T.ramified s) := by
    change segmentalForestCount (segGraph T.base T.ramified s) {u | u.1 ∈ T.ramified} = _
    rw [segRamified_def]
  rw [h1, hbase]

/-- Remark 5.25 (`main.tex:2841`): under a trivial voltage assignment on a totally ramified
branched `ℤ_p`-tower, the spanning-tree count of a 2-segment layer `S^s_n` equals
`p ^ n * κ(S^s) * F_2(S^s) ^ (p ^ n - 1)`. -/
theorem spanningTreeCount_twoSegmentLayer_of_trivial_voltage {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.E]
    (hweak : HasWeakSegmentDecomposition T.base T.ramified)
    (htot : T.IsTotallyRamified) (htriv : ∀ e, T.voltage.1 e = 1)
    (C : (totalOverlapGraph T.base T.ramified).ConnectedComponent) (n : ℕ) :
    ((segmentIdTower T hweak (.inl C)).layerGraph n).toGraph.spanningTreeCount =
      p ^ n * (segGraph T.base T.ramified (.inl C)).toGraph.spanningTreeCount *
        (segmentalForestCount (segGraph T.base T.ramified (.inl C))
          (segRamified T.base T.ramified (.inl C))) ^ (p ^ n - 1) := by
  let Ts := segmentIdTower T hweak (.inl C)
  have _ : Finite Ts.base.E := inferInstanceAs (Finite {e : T.base.E // _})
  obtain ⟨v₁, v₂, hne, hpair, _⟩ := segment_ramifiedVerts_two hweak C
  have hv₁ := (Set.ext_iff.mp hpair v₁).mpr (Or.inl rfl)
  have hv₂ := (Set.ext_iff.mp hpair v₂).mpr (Or.inr rfl)
  have hR : Ts.ramified = {⟨v₁, hv₁.1⟩, ⟨v₂, hv₂.1⟩} := by
    ext u; have h := Set.ext_iff.mp hpair u.1
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    change u.1 ∈ T.ramified ↔ u = ⟨v₁, hv₁.1⟩ ∨ u = ⟨v₂, hv₂.1⟩
    exact ⟨fun huR ↦ (h.mp ⟨u.2, huR⟩).imp Subtype.ext Subtype.ext,
      fun h' ↦ h'.elim (· ▸ hv₁.2) (· ▸ hv₂.2)⟩
  have hsf : segmentalForestCount Ts.base Ts.ramified =
      segmentalForestCount (segGraph T.base T.ramified (.inl C))
        (segRamified T.base T.ramified (.inl C)) := by
    change segmentalForestCount (segGraph T.base T.ramified (.inl C)) {u | u.1 ∈ T.ramified} = _
    rw [segRamified_def]
  have h1 := spanningTreeCount_layerGraph_pair_of_trivial_voltage Ts
    (v₁ := ⟨v₁, hv₁.1⟩) (v₂ := ⟨v₂, hv₂.1⟩) (fun h ↦ hne (congrArg Subtype.val h)) hR
    (fun u hu ↦ htot u.1 hu) (fun d ↦ htriv d.1) n
  rw [h1, hsf]; rfl

/-- Remark 5.25 repaired for 1-segments (`main.tex:2838-2843`): under a trivial voltage assignment
on a totally ramified branched `ℤ_p`-tower, the spanning-tree count of a 1-segment layer `S^q_n`
equals `κ(S^q) ^ (p ^ n)` (with no `p ^ n` prefactor). -/
theorem spanningTreeCount_oneSegmentLayer_of_trivial_voltage {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.V] [Finite T.base.E]
    (hweak : HasWeakSegmentDecomposition T.base T.ramified)
    (htot : T.IsTotallyRamified) (htriv : ∀ e, T.voltage.1 e = 1)
    (q : (v : T.base.V) × (closedOverlapGraph T.base T.ramified v).ConnectedComponent)
    (n : ℕ) :
    ((segmentIdTower T hweak (.inr q)).layerGraph n).toGraph.spanningTreeCount =
      (segGraph T.base T.ramified (.inr q)).toGraph.spanningTreeCount ^ (p ^ n) := by
  classical
  let Ts := segmentIdTower T hweak (.inr q)
  have _ : Finite Ts.base.E := inferInstanceAs (Finite {e : T.base.E // _})
  have _ : Fintype Ts.base.V := Fintype.ofFinite _
  have _ : Fintype Ts.base.E := Fintype.ofFinite _
  have hconn : Ts.base.Connected :=
    segmentSubgraph_connected T.base T.ramified (.inr q)
  have hmem0 : q.1 ∈ segmentVerts T.base T.ramified (.inr q) ∧ q.1 ∈ T.ramified :=
    (Set.ext_iff.mp (segment_ramifiedVerts_one q.2).1 q.1).mpr rfl
  let v₀ : Ts.base.V := ⟨q.1, hmem0.1⟩
  have hR : Ts.ramified = {v₀} := by
    ext u
    have hEq := Set.ext_iff.mp (segment_ramifiedVerts_one q.2).1 u.1
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff] at hEq
    change u.1 ∈ T.ramified ↔ u = v₀
    exact ⟨fun huR ↦ Subtype.ext (hEq.mp ⟨u.2, huR⟩), fun h' ↦ h' ▸ hmem0.2⟩
  have hRne : Ts.ramified.Nonempty := ⟨v₀, hR ▸ rfl⟩
  have hcard1 : Nat.card Ts.ramified = 1 := by rw [hR, Nat.card_unique]
  have hdet : (unramifiedLaplacian Ts.base Ts.ramified).det =
      (Ts.base.toGraph.spanningTreeCount : ℤ) := by
    rw [← det_unramifiedLaplacian_singleton_eq_spanningTreeCount Ts.base v₀]
    have hEq : unramifiedLaplacian Ts.base Ts.ramified =
        (unramifiedLaplacian Ts.base {v₀}).reindex
          (Equiv.subtypeEquivRight (fun x ↦ by rw [hR]))
          (Equiv.subtypeEquivRight (fun x ↦ by rw [hR])) := by
      ext ⟨u, hu⟩ ⟨w, hw⟩; simp [unramifiedLaplacian_apply]
    rw [hEq, Matrix.det_reindex_self]
  have h1 := spanningTreeCount_layerGraph_of_trivial_voltage Ts hconn hRne
    (fun u hu ↦ htot u.1 hu) (fun d ↦ htriv d.1) n
  rw [hcard1, Nat.sub_self, mul_zero, pow_zero, one_mul, hdet, ← pow_succ',
    Nat.sub_add_cancel (Nat.one_le_pow n p (Fact.out : p.Prime).pos)] at h1
  exact_mod_cast h1

@[reducible] private def remark521BaseGraph : SerreGraph where
  V := Fin 2
  E := Fin 2 × Bool
  src e := if e.2 then 1 else 0
  rev e := (e.1, !e.2)
  rev_rev e := by cases e with | mk i b => cases b <;> rfl
  rev_ne e h := by
    cases e with
    | mk i b =>
      cases b
      · simp at h
      · simp at h

/-- Counterexample to the literal `p ^ n` prefactor of Remark 5.25 (`main.tex:2838-2843`) on
1-segments: for a connected tail-free finite graph admitting a segment decomposition with a single
1-segment (`|R| = 1`, `p = 2`, `n = 1`), `κ(S^i_1) = κ(S^i) ^ 2 ≠ 2 * κ(S^i) * F_1(S^i) ^ 1`. -/
theorem remark_5_21_oneSegment_counterexample :
    ∃ (T : BranchedTower 2)
      (hweak : HasWeakSegmentDecomposition T.base T.ramified)
      (q : (v : T.base.V) × (closedOverlapGraph T.base T.ramified v).ConnectedComponent),
      let S := segGraph T.base T.ramified (.inr q)
      let R := segRamified T.base T.ramified (.inr q)
      T.base.Connected ∧
      HasSegmentDecomposition T.base T.ramified ∧
      T.IsTotallyRamified ∧
      (∀ e, T.voltage.1 e = 1) ∧
      ((segmentIdTower T hweak (.inr q)).layerGraph 1).toGraph.spanningTreeCount =
        S.toGraph.spanningTreeCount ^ (2 ^ 1) ∧
      ((segmentIdTower T hweak (.inr q)).layerGraph 1).toGraph.spanningTreeCount ≠
        2 ^ 1 * S.toGraph.spanningTreeCount * (segmentalForestCount S R) ^ (2 ^ 1 - 1) := by
  let R₀ : Set remark521BaseGraph.V := {(0 : Fin 2)}
  let T : BranchedTower 2 :=
    { base := remark521BaseGraph
      ramified := R₀
      inertiaLevel := fun _ ↦ 0
      voltage := ⟨fun _ ↦ 1, fun _ ↦ by simp⟩ }
  let hd0 : @Quiver.Hom (Fin 2) remark521BaseGraph.toQuiver 0 1 :=
    remark521BaseGraph.dart ((0 : Fin 2), false)
  let hd1 : @Quiver.Hom (Fin 2) remark521BaseGraph.toQuiver 1 0 :=
    remark521BaseGraph.dart ((1 : Fin 2), true)
  have hconn : T.base.Connected :=
    (SerreGraph.connected_iff _).mpr
      ⟨⟨(0 : Fin 2)⟩, SerreGraph.preconnected_of_forall_nonempty_path _ (0 : Fin 2) fun v ↦ by
        fin_cases v
        · exact ⟨@Quiver.Path.nil (Fin 2) remark521BaseGraph.toQuiver 0⟩
        · exact ⟨@Quiver.Path.cons (Fin 2) remark521BaseGraph.toQuiver 0 0 1
            (@Quiver.Path.nil (Fin 2) remark521BaseGraph.toQuiver 0) hd0⟩⟩
  let p0 : remark521BaseGraph.Path (0 : Fin 2) 0 :=
    @Quiver.Path.cons (Fin 2) remark521BaseGraph.toQuiver 0 1 0
      (@Quiver.Path.cons (Fin 2) remark521BaseGraph.toQuiver 0 0 1
        (@Quiver.Path.nil (Fin 2) remark521BaseGraph.toQuiver 0) hd0) hd1
  have hp0_closed : IsClosedAdmissiblePath remark521BaseGraph R₀ (0 : Fin 2) p0 := by
    refine ⟨⟨rfl, by simp [p0], ?_, ?_, ?_⟩, ?_⟩
    · rw [SerreGraph.Path.isReduced_cons_cons]
      refine ⟨SerreGraph.Path.isReduced_toPath remark521BaseGraph hd0, ?_⟩
      change (remark521BaseGraph.dart ((1 : Fin 2), true)).1 ≠
        remark521BaseGraph.rev (remark521BaseGraph.dart ((0 : Fin 2), false)).1
      rw [SerreGraph.dart_val, SerreGraph.dart_val]
      decide
    · rw [Path.vertices_cons, Path.vertices_cons, Path.vertices_nil]
      simp
    · intro u hu huR
      rw [Path.internalVertices_cons, Path.vertices_cons, Path.vertices_nil] at hu
      have hu1 : u = (1 : Fin 2) := by simpa using hu
      subst hu1
      exact absurd huR (by decide)
    · intro u _ v' hv'R hne
      exact absurd (hv'R : v' = (0 : Fin 2)) hne
  have hweak : HasWeakSegmentDecomposition remark521BaseGraph R₀ := by
    rintro ⟨v₁, v₁', p₁, hp₁⟩ _ _
    exact absurd (hp₁.1.trans hp₁.2.1.symm) hp₁.2.2.1
  have hcov : HasAdmissibleEdgeCoverage remark521BaseGraph R₀ := by
    intro e
    obtain ⟨⟨i, b⟩, rfl⟩ := remark521BaseGraph.edge_surjective e
    right
    refine ⟨0, p0, hp0_closed, ?_⟩
    have h0 : remark521BaseGraph.edge (i, b) = remark521BaseGraph.edge (i, false) := by
      cases b
      · rfl
      · exact remark521BaseGraph.edge_rev (i, false)
    rw [h0]
    have hdarts : SerreGraph.Path.darts remark521BaseGraph p0 =
        [((0 : Fin 2), false), ((1 : Fin 2), true)] := by
      change SerreGraph.Path.darts remark521BaseGraph
        (@Quiver.Path.cons _ remark521BaseGraph.toQuiver _ _ _
          (@Quiver.Path.cons _ remark521BaseGraph.toQuiver _ _ _
            (@Quiver.Path.nil _ remark521BaseGraph.toQuiver (0 : Fin 2)) hd0) hd1) = _
      rw [@SerreGraph.Path.darts_cons remark521BaseGraph,
        @SerreGraph.Path.darts_cons remark521BaseGraph,
        @SerreGraph.Path.darts_nil remark521BaseGraph,
        List.nil_append, List.singleton_append]
      change [(remark521BaseGraph.dart ((0 : Fin 2), false)).1,
        (remark521BaseGraph.dart ((1 : Fin 2), true)).1] = _
      rw [SerreGraph.dart_val, SerreGraph.dart_val]
    fin_cases i
    · refine ⟨((0 : Fin 2), false), ?_, rfl⟩
      change ((0 : Fin 2), false) ∈ SerreGraph.Path.darts remark521BaseGraph p0
      rw [hdarts]; simp
    · refine ⟨((1 : Fin 2), true), ?_, (remark521BaseGraph.edge_rev ((1 : Fin 2), true)).symm⟩
      change ((1 : Fin 2), true) ∈ SerreGraph.Path.darts remark521BaseGraph p0
      rw [hdarts]; simp
  have hseg : HasSegmentDecomposition remark521BaseGraph R₀ :=
    (hasSegmentDecomposition_iff_weak_and_covered remark521BaseGraph R₀).mpr ⟨hweak, hcov⟩
  have htot : T.IsTotallyRamified := fun _ _ ↦ rfl
  have htriv : ∀ e, T.voltage.1 e = 1 := fun _ ↦ rfl
  let q : (v : T.base.V) × (closedOverlapGraph T.base T.ramified v).ConnectedComponent :=
    ⟨(0 : Fin 2), SimpleGraph.connectedComponentMk (closedOverlapGraph remark521BaseGraph R₀ 0)
      ⟨p0, hp0_closed⟩⟩
  have hpow := spanningTreeCount_oneSegmentLayer_of_trivial_voltage T hweak htot htriv q 1
  have _ : Finite (segGraph T.base T.ramified (.inr q)).V :=
    inferInstanceAs (Finite {u : Fin 2 // u ∈ segmentVerts remark521BaseGraph R₀ (.inr q)})
  have _ : Finite (segGraph T.base T.ramified (.inr q)).E :=
    inferInstanceAs (Finite {e : Fin 2 × Bool //
      remark521BaseGraph.edge e ∈ segmentEdges remark521BaseGraph R₀ (.inr q)})
  have _ : Finite (segGraph T.base T.ramified (.inr q)).Edge :=
    Finite.of_surjective _ (segGraph T.base T.ramified (.inr q)).edge_surjective
  have hF1 : segmentalForestCount (segGraph T.base T.ramified (.inr q))
      (segRamified T.base T.ramified (.inr q)) =
      (segGraph T.base T.ramified (.inr q)).toGraph.spanningTreeCount :=
    segmentalForestCount_of_card_one _ (Set.toFinite _) (card_segRamified_inr q.2)
  have hpos : 0 < (segGraph T.base T.ramified (.inr q)).toGraph.spanningTreeCount := by
    have hcs : (segGraph T.base T.ramified (.inr q)).Connected :=
      segmentSubgraph_connected T.base T.ramified (.inr q)
    exact ((SerreGraph.connected_toGraph_iff _).mpr hcs).spanningTreeCount_pos
  refine ⟨T, hweak, q, hconn, hseg, htot, htriv, hpow, ?_⟩
  rw [hpow, hF1]
  have hpow2 : (segGraph T.base T.ramified (.inr q)).toGraph.spanningTreeCount ^ 2 =
      (segGraph T.base T.ramified (.inr q)).toGraph.spanningTreeCount *
        (segGraph T.base T.ramified (.inr q)).toGraph.spanningTreeCount := pow_two _
  have hmulpos : 0 < (segGraph T.base T.ramified (.inr q)).toGraph.spanningTreeCount *
      (segGraph T.base T.ramified (.inr q)).toGraph.spanningTreeCount := Nat.mul_pos hpos hpos
  norm_num; rw [hpow2, mul_assoc]; omega

/-- Remark 5.13 (`main.tex:2256-2261`): for any finite group `G`, the spanning-tree count of the
trivial-voltage totally ramified `G`-cover `Y = trivialBranchedGCover Γ R G` is
`κ(Γ) * |G| ^ (|R| - 1) * ∏_s F_{t_s}(S^s) ^ (|G| - 1)`. -/
theorem spanningTreeCount_trivialBranchedGCover {Γ : SerreGraph} {R : Set Γ.V}
    {G : Type*} [Group G] [Fintype G] [Finite Γ.V] [Fintype Γ.E]
    (hconn : Γ.Connected) (hR : R.Nonempty) (hseg : HasSegmentDecomposition Γ R) :
    (trivialBranchedGCover Γ R G).toGraph.spanningTreeCount =
      Γ.toGraph.spanningTreeCount * (Fintype.card G) ^ (Nat.card R - 1) *
        ∏ s : SegmentId Γ R,
          (segmentalForestCount (segGraph Γ R s) (segRamified Γ R s)) ^ (Fintype.card G - 1) := by
  rw [spanningTreeCount_trivialBranchedGCover_of_blockPart hR (segBlockPart hconn hR hseg)]
  congr 1
  exact Finset.prod_congr rfl fun s _ ↦ by
    rw [segmentalForestCount_segBlockPart hconn hR hseg s]

/-- Theorem 5.12: for a totally ramified branched `ℤ_p`-tower with trivial
voltage assignment over a finite connected graph admitting a segment decomposition,
`κ(X_n) = κ(X) * p ^ (n * (|R| - 1)) * ∏_s F_{t_s}(S^s) ^ (p ^ n - 1)`. -/
theorem spanningTreeCount_layerGraph_trivial_voltage {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.V] [Fintype T.base.E]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty)
    (hseg : HasSegmentDecomposition T.base T.ramified)
    (htot : T.IsTotallyRamified) (htriv : ∀ e, T.voltage.1 e = 1) (n : ℕ) :
    (T.layerGraph n).toGraph.spanningTreeCount =
      T.base.toGraph.spanningTreeCount * p ^ (n * (Nat.card T.ramified - 1)) *
        ∏ s : SegmentId T.base T.ramified,
          (segmentalForestCount (segGraph T.base T.ramified s)
            (segRamified T.base T.ramified s)) ^ (p ^ n - 1) := by
  rw [spanningTreeCount_congr_iso (layerIsoTrivialCover T htot htriv n),
    spanningTreeCount_trivialBranchedGCover hconn hR hseg, card_zmod_pow, ← pow_mul]

/-- Introduction Theorem A: splitting Theorem 5.12 into 2-segments and
1-segments (using `F_1(S^j) = κ(S^j)`). -/
theorem spanningTreeCount_layerGraph_trivial_voltage_split {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.V] [Finite T.base.E]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty)
    (hseg : HasSegmentDecomposition T.base T.ramified)
    (htot : T.IsTotallyRamified) (htriv : ∀ e, T.voltage.1 e = 1) (n : ℕ) :
    let _ : Finite T.base.Edge := Finite.of_surjective T.base.edge T.base.edge_surjective
    let _ : Finite (SegmentId T.base T.ramified) := segmentId_finite T.base T.ramified
    let _ : Finite (totalOverlapGraph T.base T.ramified).ConnectedComponent :=
      Finite.of_injective (Sum.inl (β := Σ v : T.base.V,
        (closedOverlapGraph T.base T.ramified v).ConnectedComponent)) Sum.inl_injective
    let _ : Finite ((v : T.base.V) ×
        (closedOverlapGraph T.base T.ramified v).ConnectedComponent) :=
      Finite.of_injective (Sum.inr (α := (totalOverlapGraph T.base T.ramified).ConnectedComponent))
        Sum.inr_injective
    let _ : Fintype (totalOverlapGraph T.base T.ramified).ConnectedComponent :=
      Fintype.ofFinite _
    let _ : Fintype ((v : T.base.V) ×
        (closedOverlapGraph T.base T.ramified v).ConnectedComponent) :=
      Fintype.ofFinite _
    (T.layerGraph n).toGraph.spanningTreeCount =
      T.base.toGraph.spanningTreeCount * p ^ (n * (Nat.card T.ramified - 1)) *
        ((∏ C : (totalOverlapGraph T.base T.ramified).ConnectedComponent,
            (segmentalForestCount (segGraph T.base T.ramified (.inl C))
              (segRamified T.base T.ramified (.inl C))) ^ (p ^ n - 1)) *
          (∏ q : (v : T.base.V) × (closedOverlapGraph T.base T.ramified v).ConnectedComponent,
            (segGraph T.base T.ramified (.inr q)).toGraph.spanningTreeCount ^ (p ^ n - 1))) := by
  intro _ _ _ _ f1 f2
  let _ : Fintype T.base.E := Fintype.ofFinite _
  rw [spanningTreeCount_layerGraph_trivial_voltage T hconn hR hseg htot htriv n]
  congr 1
  have hsum : (∏ s : SegmentId T.base T.ramified,
      (segmentalForestCount (segGraph T.base T.ramified s)
        (segRamified T.base T.ramified s)) ^ (p ^ n - 1)) =
      (∏ C : (totalOverlapGraph T.base T.ramified).ConnectedComponent,
        (segmentalForestCount (segGraph T.base T.ramified (.inl C))
          (segRamified T.base T.ramified (.inl C))) ^ (p ^ n - 1)) *
      (∏ q : (v : T.base.V) × (closedOverlapGraph T.base T.ramified v).ConnectedComponent,
        (segmentalForestCount (segGraph T.base T.ramified (.inr q))
          (segRamified T.base T.ramified (.inr q))) ^ (p ^ n - 1)) := by
    let _ : Fintype (SegmentId T.base T.ramified) := @instFintypeSum _ _ f1 f2
    convert Fintype.prod_sum_type (fun s : SegmentId T.base T.ramified ↦
      (segmentalForestCount (segGraph T.base T.ramified s)
        (segRamified T.base T.ramified s)) ^ (p ^ n - 1))
  rw [hsum]
  congr 1
  refine Finset.prod_congr rfl fun ⟨v, C⟩ _ ↦ ?_
  have _ : Finite (segGraph T.base T.ramified (.inr ⟨v, C⟩)).V :=
    inferInstanceAs (Finite {u : T.base.V // u ∈ segmentVerts T.base T.ramified (.inr ⟨v, C⟩)})
  rw [segmentalForestCount_of_card_one _ (Set.toFinite _) (card_segRamified_inr C)]

/-- Theorem 5.18: for a branched `ℤ_p`-tower with trivial
voltage assignment, at least one totally ramified vertex, and a segment decomposition of the base,
past any level `n₀` where all ramified inertia levels satisfy `T.inertiaLevel v ≤ n₀`, the
spanning-tree count at level `n ≥ n₀` satisfies
`κ(X_n) = κ(X_{n₀}) * p ^ ((n - n₀) * (|R_{n₀}| - 1)) * ∏_s F_{t_s}(S^s) ^ (p ^ n - p ^ n₀)`. -/
theorem spanningTreeCount_layerGraph_relax_totally_ramified {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.V] [Fintype T.base.E]
    (hconn : T.base.Connected) (hseg : HasSegmentDecomposition T.base T.ramified)
    (htriv : ∀ e, T.voltage.1 e = 1)
    (hExTot : ∃ v₀ ∈ T.ramified, T.inertiaLevel v₀ = 0)
    {n₀ n : ℕ} (hstab : ∀ v ∈ T.ramified, T.inertiaLevel v ≤ n₀) (hn : n₀ ≤ n) :
    (T.layerGraph n).toGraph.spanningTreeCount =
      (T.layerGraph n₀).toGraph.spanningTreeCount *
        p ^ ((n - n₀) * (Nat.card {x : (T.layerGraph n₀).V | x.1 ∈ T.ramified} - 1)) *
        ∏ s : SegmentId T.base T.ramified,
          (segmentalForestCount (segGraph T.base T.ramified s)
            (segRamified T.base T.ramified s)) ^ (p ^ n - p ^ n₀) := by
  classical
  have hR : T.ramified.Nonempty := ⟨hExTot.choose, hExTot.choose_spec.1⟩
  have hwc := (hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg
  let Gn₀ := Multiplicative (ZMod (p ^ n₀))
  let π := padicQuotientTransition p hn
  let Rn₀ : Set (T.layerGraph n₀).V := {x | x.1 ∈ T.ramified}
  have hcard_ker : Fintype.card π.ker = p ^ (n - n₀) := by
    have h1 := Subgroup.card_mul_index π.ker
    have h2 : π.ker.index = Fintype.card Gn₀ := by
      rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π
        (padicQuotientTransition_surjective p hn)).toEquiv
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h2, card_zmod_pow, card_zmod_pow] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos n₀)
      (h1.trans (by rw [← pow_add, Nat.sub_add_cancel hn]))
  have hrev0 : ∀ (d : T.base.E) (g : Gn₀), (T.layerGraph n₀).rev (d, g) = (T.base.rev d, g) :=
    fun d g ↦ Prod.ext rfl (by
      change g * padicQuotientProj p n₀ (T.voltage.1 d) = g; rw [htriv d, map_one, mul_one])
  have hedge0 : ∀ {d₁ d₂ : T.base.E} {g₁ g₂ : Gn₀},
      (T.layerGraph n₀).edge (d₁, g₁) = (T.layerGraph n₀).edge (d₂, g₂) ↔
        T.base.edge d₁ = T.base.edge d₂ ∧ g₁ = g₂ := fun {d₁ d₂ g₁ g₂} ↦ by
    rw [(T.layerGraph n₀).edge_eq_iff (d₁, g₁) (d₂, g₂), hrev0, T.base.edge_eq_iff]
    change (d₁, g₁) = (d₂, g₂) ∨ (d₁, g₁) = (T.base.rev d₂, g₂) ↔ _
    rw [Prod.mk.injEq, Prod.mk.injEq]; tauto
  let ι := SegmentId T.base T.ramified × Gn₀
  let V0 : ι → Set (T.layerGraph n₀).V := fun ⟨s, g₀⟩ ↦
    {x | x.1 ∈ segmentVerts T.base T.ramified s ∧ x.2 = QuotientGroup.mk g₀}
  let E0 : ι → Set (T.layerGraph n₀).Edge := fun ⟨s, g₀⟩ ↦
    {q | ∃ d : T.base.E, T.base.edge d ∈ segmentEdges T.base T.ramified s ∧
      (T.layerGraph n₀).edge (d, g₀) = q}
  have hmemE0 : ∀ {s : SegmentId T.base T.ramified} {g₀ g : Gn₀} {d : T.base.E},
      (T.layerGraph n₀).edge (d, g) ∈ E0 (s, g₀) →
        T.base.edge d ∈ segmentEdges T.base T.ramified s ∧ g = g₀ := by
    rintro s g₀ g d ⟨d', hd', hEq⟩; obtain ⟨hed, hgg⟩ := hedge0.mp hEq; exact ⟨hed ▸ hd', hgg.symm⟩
  have hVE0 : ∀ i {e : (T.layerGraph n₀).E}, (T.layerGraph n₀).edge e ∈ E0 i →
      (T.layerGraph n₀).src e ∈ V0 i ∧ (T.layerGraph n₀).tgt e ∈ V0 i := by
    rintro ⟨s, g₀⟩ ⟨d, g⟩ h; obtain ⟨hd, rfl⟩ := hmemE0 h
    have hm := mem_segmentVerts_of_mem_segmentEdges hd
    exact ⟨⟨hm.1, rfl⟩, ⟨hm.2, by
      change QuotientGroup.mk (g * padicQuotientProj p n₀ (T.voltage.1 d)) = QuotientGroup.mk g
      rw [htriv d, map_one, mul_one]⟩⟩
  let hiso0 : ∀ i : ι, SerreGraphIso (segGraph T.base T.ramified i.1)
      (inducedSubgraph (T.layerGraph n₀) (V0 i) (E0 i) (hVE0 i)) := fun ⟨s, g₀⟩ ↦
    { toHom := ⟨fun v ↦ ⟨⟨v.1, QuotientGroup.mk g₀⟩, v.2, rfl⟩,
        fun d ↦ ⟨(d.1, g₀), d.1, d.2, rfl⟩, fun _ ↦ rfl,
        fun d ↦ Subtype.ext (hrev0 d.1 g₀).symm⟩
      invHom := ⟨fun x ↦ ⟨x.1.1, x.2.1⟩, fun e ↦ ⟨e.1.1, (hmemE0 e.2).1⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      left_inv := by
        ext x
        · simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]; rfl
        · simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]; rfl
      right_inv := by
        ext x
        · simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
          exact Subtype.ext (Sigma.ext rfl (heq_of_eq x.2.2.symm))
        · simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]
          exact Subtype.ext (Prod.ext rfl (hmemE0 x.2).2.symm) }
  let P0 : BlockPart (T.layerGraph n₀) Rn₀ ι :=
    { V := V0, E := E0, hVE := hVE0
      hE_disj := fun ⟨s₁, g₁⟩ ⟨s₂, g₂⟩ hne ↦ Set.disjoint_left.mpr
        fun _ ⟨d₁, h1, hq1⟩ ⟨d₂, h2, hq2⟩ ↦ by
          obtain ⟨hed, rfl⟩ := hedge0.mp (hq1.trans hq2.symm)
          exact Set.disjoint_left.mp (segmentEdges_disjoint_of_ne (fun hs ↦ hne (Prod.ext hs rfl)))
            h1 (hed ▸ h2)
      hE_cover := fun q ↦ by
        obtain ⟨⟨d, g₀⟩, rfl⟩ := (T.layerGraph n₀).edge_surjective q
        obtain ⟨s, hs, _⟩ := exists_unique_segmentId_of_edge hwc.2 (T.base.edge d)
        exact ⟨(s, g₀), d, hs, rfl⟩
      hV_cover_unram := fun ⟨v, q⟩ hvR ↦ by
        obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective _ q
        obtain ⟨s, hs, _⟩ := existsUnique_segmentId_of_unramified hconn hR hseg ⟨v, hvR⟩
        exact ⟨(s, g₀), hs, rfl⟩
      hV_inter := fun ⟨s₁, g₁⟩ ⟨s₂, g₂⟩ hne ⟨v, q⟩ ⟨⟨h1V, h1q⟩, ⟨h2V, h2q⟩⟩ ↦ by_contra fun hvR ↦ by
        have hq : (QuotientGroup.mk g₁ : Gn₀ ⧸ T.layerInertiaSubgroup n₀ v) = QuotientGroup.mk g₂ :=
          h1q.symm.trans h2q
        rw [QuotientGroup.eq, layer_inertia_eq_bot_of_notMem T n₀ hvR, Subgroup.mem_bot] at hq
        obtain rfl : g₁ = g₂ := inv_mul_eq_one.mp hq
        exact hvR (segmentVerts_inter_subset_ramified hwc.1
          (fun hs ↦ hne (Prod.ext hs rfl)) ⟨h1V, h2V⟩)
      hconn := fun i ↦ serreGraphIso_connected (hiso0 i)
        (segmentSubgraph_connected T.base T.ramified i.1)
      hcard := fun ⟨s, g₀⟩ ↦ by
        have hEq : Nat.card {x : (T.layerGraph n₀).V // x ∈ V0 (s, g₀) ∧ x ∈ Rn₀} =
            Nat.card {u : T.base.V // u ∈ segmentVerts T.base T.ramified s ∧ u ∈ T.ramified} :=
          Nat.card_congr ⟨fun ⟨x, hV, hR⟩ ↦ ⟨x.1, hV.1, hR⟩,
            fun ⟨u, hV, hR⟩ ↦ ⟨⟨u, QuotientGroup.mk g₀⟩, ⟨hV, rfl⟩, hR⟩,
            fun ⟨_, hV, _⟩ ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq hV.2.symm)), fun _ ↦ rfl⟩
        rw [hEq]; exact card_segment_ramified_eq_one_or_two hwc.1 s }
  have hsf0 : ∀ i : ι, segmentalForestCount (P0.block i) (P0.blockRam i) =
      segmentalForestCount (segGraph T.base T.ramified i.1) (segRamified T.base T.ramified i.1) :=
    fun ⟨s, g₀⟩ ↦ by
      have himg : (hiso0 (s, g₀)).toHom.mapV '' segRamified T.base T.ramified s =
          P0.blockRam (s, g₀) := by
        ext ⟨⟨v, q⟩, hvV, hvq⟩
        refine ⟨fun ⟨⟨u, _⟩, huR, hEq⟩ ↦ ?_,
          fun hvR ↦ ⟨⟨v, hvV⟩, (mem_segRamified_iff).mpr ((P0.mem_blockRam_iff (s, g₀)).mp hvR),
            Subtype.ext (Sigma.ext rfl (heq_of_eq hvq.symm))⟩⟩
        have huv : u = v := congrArg (fun z : (P0.block (s, g₀)).V ↦ z.1.1) hEq
        exact (P0.mem_blockRam_iff (s, g₀)).mpr (huv ▸ (mem_segRamified_iff.mp huR))
      rw [← himg]; exact (segmentalForestCount_congr_iso (hiso0 (s, g₀)) _).symm
  have hRn₀ : Rn₀.Nonempty := ⟨(⟨hR.some, 1⟩ : (T.layerGraph n₀).V), hR.some_mem⟩
  rw [spanningTreeCount_congr_iso (relaxIsoTrivialCover T htriv hstab hn),
    spanningTreeCount_trivialBranchedGCover_of_blockPart hRn₀ P0,
    hcard_ker, ← pow_mul]
  congr 1; simp_rw [hsf0]; rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  dsimp only; rw [Finset.prod_const, Finset.card_univ, card_zmod_pow, ← pow_mul]
  congr 1; rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hn]

end MainTrivialVoltageTheorems

end Papers.arxiv_2508_15677
