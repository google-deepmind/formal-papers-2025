module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Mynard, "On (pre)-approach
   spaces within convergence approach spaces", arXiv:2506.10951v1,
   https://arxiv.org/abs/2506.10951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ApproachSpace.ConvergenceApproach
public import Papers.arxiv_2506_10951.Defs
import PaperLib.Topology.ApproachSpace.Quantale
import Papers.arxiv_2506_10951.ApproachClosure
import Papers.arxiv_2506_10951.ClosureLattice
import Papers.arxiv_2506_10951.PreApproach


/-!
# Approach Closure Characterizations, Approach Reflection, Initial Density, and Developments

This module formalizes the final part of Section 2 (`sec:Closure`, lines 1042–1215) of Frédéric
Mynard, *"On (pre)-approach spaces within convergence approach spaces"* (`arXiv:2506.10951v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Closure characterizations of approach spaces and contractions**:
  `Papers.arxiv_2506_10951.limit_approachSpace_eq_iInf_closure`,
  `Papers.arxiv_2506_10951.adhFilter_approachSpace_eq_iInf_closure`,
  `Papers.arxiv_2506_10951.isContraction_adhFilter_approachSpace`,
  `Papers.arxiv_2506_10951.approachClosure_preimage_le_comp`, and
  `Papers.arxiv_2506_10951.isContraction_of_approachClosure_preimage_le`.
- **Approach reflection `T X` and invariance of `C(X, V)`**:
  `Papers.arxiv_2506_10951.isContraction_id_approachReflect`,
  `Papers.arxiv_2506_10951.isPreApproachSpace_approachReflect`,
  `Papers.arxiv_2506_10951.isContraction_approachReflect_unitInterval_iff`,
  `Papers.arxiv_2506_10951.adhSet_approachReflect`,
  `Papers.arxiv_2506_10951.isApproachSpace_approachReflect`, and
  `Papers.arxiv_2506_10951.isContraction_approachReflect_iff`.
- **Initial density and reflective hull of `unitInterval`**:
  `Papers.arxiv_2506_10951.approachClosure_initial_ge`,
  `Papers.arxiv_2506_10951.approachClosure_initial_eq_of_mem_grill`,
  `Papers.arxiv_2506_10951.eq_induced_approachClosure`,
  `Papers.arxiv_2506_10951.isInitialDensity_unitInterval_in_ap`,
  `Papers.arxiv_2506_10951.isPreApproachSpace_induced`,
  `Papers.arxiv_2506_10951.isApproachSpace_induced`,
  `Papers.arxiv_2506_10951.isApproachSpace_induced_unitInterval`,
  `Papers.arxiv_2506_10951.isApproachSpace_iff_exists_induced_unitInterval`,
  `Papers.arxiv_2506_10951.isApproachSpace_le_of_concretelyReflective`, and
  `Papers.arxiv_2506_10951.isApproachSpace_concretelyReflective`.
- **Lower regular function frame**:
  `Papers.arxiv_2506_10951.lowerHull_fixed_iff_isContraction`,
  `Papers.arxiv_2506_10951.lowerHull_approachReflect_eq`, and
  `Papers.arxiv_2506_10951.approachClosure_eq_sInf_contraction_one_on`.
- **Finite developments**:
  `Papers.arxiv_2506_10951.isContraction_finset_iSup_mul_approachClosure`,
  `Papers.arxiv_2506_10951.lowerHull_finset_iSup_mul_theta`,
  `Papers.arxiv_2506_10951.lowerHull_eq_iInf_development`,
  `Papers.arxiv_2506_10951.exists_isDevelopment_of_bddBelow_pos`,
  `Papers.arxiv_2506_10951.lowerHull_eq_iInf_trunc_development`, and
  `Papers.arxiv_2506_10951.exists_not_exists_isDevelopment`.

## Source correspondence

- `APinCaprevisedApril25.tex`, Section 2 (`sec:Closure`,
  lines 1042–1215): `eq:APcl`, `eq:APadhclosure`, Corollary at L1082–1088, `prop:preimageclosure`
  (`eq:closurecontraction`), `thm:approachreflection`, `eq:sameCasT`, Corollary at L1153–1178
  (`eq:initial`, initial density of $V$ in $\mathsf{Ap}$ and reflective hull of $V$ in
  $\mathsf{Cap}$ being $\mathsf{Ap}$ via `isPreApproachSpace_induced`, `isApproachSpace_induced`,
  `isApproachSpace_induced_unitInterval`, `isApproachSpace_iff_exists_induced_unitInterval`,
  `isApproachSpace_le_of_concretelyReflective`, and `isApproachSpace_concretelyReflective`),
  `thm:Clowerregframe`, and Remark at L1203–1214 (`IsDevelopment`).

## Formalization notes

- Remark 24 (`APinCaprevisedApril25.tex:1203-1214`): finite developments need not exist when a
  function takes arbitrarily small positive values (e.g. `f(n) = 1 / (n + 2)` on `ℕ`, proved in
  `exists_not_exists_isDevelopment`). We prove `lowerHull_eq_iInf_development` under
  `IsDevelopment`, establish existence whenever `f` is bounded away from `0` on its positive
  support (`exists_isDevelopment_of_bddBelow_pos`), and recover `lowerHull f` unconditionally via
  truncations `f ⊔ δ` (`lowerHull_eq_iInf_trunc_development`).
- `isApproachSpace_le_of_concretelyReflective` quantifies over `X : Type` (`Type 0`) matching
  `unitInterval : Type 0`.
-/

public section

namespace Papers.arxiv_2506_10951

open Filter Topology Topology.ConvergenceApproachSpace unitInterval
open scoped Papers.arxiv_2506_10951

section ApproachReflectionAndDevelopments

attribute [local instance] ConvergenceApproachSpace.instConvergenceApproachSpaceUnitInterval

section ApproachCharacterizationsAndReflection

variable {X Y : Type*}

/-- Ultrafilter compactness bound for `approachClosure`: if `F` is proper and every ultrafilter
`U ≤ F` satisfies `(⨅ u ∈ U.grill, approachClosure u x) ≤ b`, then `(⨅ s ∈ F, approachClosure s x)
≤ b`. -/
private lemma iInf_closure_le_of_ultrafilter_bound [ConvergenceApproachSpace X] {F : Filter X}
    (hF : F.NeBot) {x : X} {b : unitInterval}
    (hb : ∀ U : Ultrafilter X, (U : Filter X) ≤ F →
      (⨅ u ∈ (U : Filter X).grill, approachClosure u x) ≤ b) :
    (⨅ s ∈ F, approachClosure s x) ≤ b := by
  rw [← not_lt]
  intro hlt
  obtain ⟨r, hr1, hr2⟩ := exists_between (Subtype.coe_lt_coe.mpr hlt)
  let rI : unitInterval := ⟨r, (unitInterval.nonneg _).trans hr1.le,
    hr2.le.trans (unitInterval.le_one _)⟩
  have hr2' : rI < ⨅ s ∈ F, approachClosure s x := hr2
  have hU_ex : ∀ U : Ultrafilter X, (U : Filter X) ≤ F →
      ∃ u ∈ U, approachClosure u x < rI := fun U hUF ↦ by
    have hlim : (⨅ u ∈ (U : Filter X).grill, approachClosure u x) < rI :=
      lt_of_le_of_lt (hb U hUF) (Subtype.coe_lt_coe.mp hr1)
    obtain ⟨u, hu⟩ := iInf_lt_iff.mp hlim
    obtain ⟨hugr, hult⟩ := iInf_lt_iff.mp hu
    rw [Filter.mem_grill_iff_compl_notMem, Ultrafilter.mem_coe,
      Ultrafilter.compl_mem_iff_notMem, not_not] at hugr
    exact ⟨u, hugr, hult⟩
  choose u huU hult using hU_ex
  have hfin : ∃ D : Finset {U : Ultrafilter X // (U : Filter X) ≤ F},
      (⋃ U ∈ D, u U.1 U.2) ∈ F := by
    by_contra hnone
    push Not at hnone
    let G : Filter X := F ⊓ ⨅ U : {U : Ultrafilter X // (U : Filter X) ≤ F}, 𝓟 (u U.1 U.2)ᶜ
    have hGne : G.NeBot := by
      rw [Filter.inf_neBot_iff]
      intro s hs t ht
      obtain ⟨J, hJfin, V, hV, rfl⟩ := Filter.mem_iInf.mp ht
      classical
      let D : Finset {U : Ultrafilter X // (U : Filter X) ≤ F} := hJfin.toFinset
      by_contra hdisj
      have hcov : s ⊆ ⋃ U ∈ D, u U.1 U.2 := fun y hys ↦ by
        by_contra hy_not
        have hy_mem : y ∈ ⋂ i : J, V i := Set.mem_iInter.mpr fun i ↦ by
          have hy_not_u : y ∈ (u i.1.1 i.1.2)ᶜ := fun hyu ↦
            hy_not (Set.mem_biUnion (hJfin.mem_toFinset.mpr i.2) hyu)
          exact Filter.mem_principal.mp (hV i) hy_not_u
        exact hdisj ⟨y, hys, hy_mem⟩
      exact hnone D (Filter.mem_of_superset hs hcov)
    let W : Ultrafilter X := Ultrafilter.of G
    have hWF : (W : Filter X) ≤ F := (Ultrafilter.of_le G).trans inf_le_left
    have hWG : (W : Filter X) ≤ ⨅ U : {U : Ultrafilter X // (U : Filter X) ≤ F},
        𝓟 (u U.1 U.2)ᶜ := (Ultrafilter.of_le G).trans inf_le_right
    have hW_compl : (u W hWF)ᶜ ∈ (W : Filter X) :=
      hWG (Filter.mem_iInf_of_mem ⟨W, hWF⟩ (Filter.mem_principal_self _))
    exact W.empty_notMem (Set.inter_compl_self _ ▸ Filter.inter_mem (huU W hWF) hW_compl)
  rcases hfin with ⟨D, hDF⟩
  let F₀ : Set X := ⋃ U ∈ D, u U.1 U.2
  have hDne : D.Nonempty := by
    by_contra hDe
    rw [Finset.not_nonempty_iff_eq_empty] at hDe
    subst hDe
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hDF
    exact hF.ne (Filter.empty_mem_iff_bot.mp hDF)
  have hlt_sup : approachClosure F₀ x < rI := by
    rw [approachClosure_biUnion_finset D (fun U ↦ u U.1 U.2) x]
    have hfin_sup : (⨆ U ∈ D, approachClosure (u U.1 U.2) x) =
        D.sup' hDne fun U ↦ approachClosure (u U.1 U.2) x :=
      le_antisymm
        (iSup₂_le fun U hUD ↦ Finset.le_sup' (fun W ↦ approachClosure (u W.1 W.2) x) hUD)
        (Finset.sup'_le hDne _ fun U hUD ↦
          le_iSup₂ (f := fun W _ ↦ approachClosure (u W.1 W.2) x) U hUD)
    rw [hfin_sup, Finset.sup'_lt_iff]
    exact fun U _ ↦ hult U.1 U.2
  exact not_lt_of_ge (hr2'.le.trans (iInf₂_le F₀ hDF)) hlt_sup

/-- In an approach space, `limit F x = ⨅ B ∈ F.grill, approachClosure B x`. -/
theorem limit_approachSpace_eq_iInf_closure (X : Type*) [ConvergenceApproachSpace X]
    [IsApproachSpace X] (F : Filter X) (x : X) :
    limit F x = ⨅ B ∈ F.grill, approachClosure B x := by
  rw [limit_eq_iInf_grill_adhSet X]
  refine iInf_congr fun B ↦ iInf_congr fun _ ↦ ?_
  have hcont := (isContraction_adhSet_iff_diagonal B).mpr
    (fun y ε ↦ IsApproachSpace.diagonal B y ε)
  rw [← lowerHull_adhSet_eq_approachClosure B, lowerHull_eq_self hcont]

/-- In an approach space, `adhFilter F x = ⨅ s ∈ F, approachClosure s x`. -/
theorem adhFilter_approachSpace_eq_iInf_closure (X : Type*) [ConvergenceApproachSpace X]
    [IsApproachSpace X] (F : Filter X) (x : X) :
    adhFilter F x = ⨅ s ∈ F, approachClosure s x := by
  by_cases hF : F.NeBot
  · apply le_antisymm
    · refine le_iInf₂ fun s hs ↦ ?_
      have h1 : adhFilter F x ≤ adhSet s x := by
        rw [adhSet_def]
        exact adhFilter_anti (Filter.le_principal_iff.mpr hs) x
      exact h1.trans (adhSet_le_approachClosure s x)
    · refine iInf_closure_le_of_ultrafilter_bound hF fun U hUF ↦ ?_
      rw [← limit_approachSpace_eq_iInf_closure X, adhFilter_def]
      exact le_iSup₂ (f := fun (W : Ultrafilter X) (_ : (W : Filter X) ≤ F) ↦
        limit (W : Filter X) x) U hUF
  · have hbot : F = ⊥ := Filter.not_neBot.mp hF
    subst hbot
    apply le_antisymm
    · rw [adhFilter_def]
      exact iSup₂_le fun U hU ↦ absurd (le_antisymm hU bot_le) U.neBot.ne
    · refine (iInf₂_le (f := fun s (_ : s ∈ (⊥ : Filter X)) ↦ approachClosure s x)
        ∅ Filter.mem_bot).trans ?_
      rw [approachClosure_empty_eq, theta_empty, Pi.bot_apply]
      exact bot_le

/-- In an approach space, `adhFilter F` is a contraction `X → unitInterval` for every filter
`F`. -/
theorem isContraction_adhFilter_approachSpace (X : Type*) [ConvergenceApproachSpace X]
    [IsApproachSpace X] (F : Filter X) :
    IsContraction (adhFilter F) := by
  have hEq : adhFilter F = sInf ((fun s ↦ approachClosure s) '' F.sets) := by
    funext x
    rw [adhFilter_approachSpace_eq_iInf_closure X, sInf_apply]
    exact le_antisymm
      (le_iInf fun g ↦ by rcases g.2 with ⟨s, hs, hg⟩; rw [← hg]; exact iInf₂_le s hs)
      (le_iInf₂ fun s hs ↦ iInf_le (fun g : ↑((fun s ↦ approachClosure s) '' F.sets) ↦ g.1 x)
        ⟨approachClosure s, ⟨s, hs, rfl⟩⟩)
  rw [hEq]
  exact contraction_sInf_mem _ fun _ ⟨s, _, hs⟩ ↦ hs ▸ isContraction_approachClosure s

/-- Every contraction `f : X → Y` satisfies
`approachClosure (f ⁻¹' A) ≤ approachClosure A ∘ f`. -/
theorem approachClosure_preimage_le_comp (X Y : Type*) [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] {f : X → Y} (hf : IsContraction f) (A : Set Y) :
    approachClosure (f ⁻¹' A) ≤ approachClosure A ∘ f := by
  have hcomp : IsContraction (approachClosure A ∘ f) :=
    (isContraction_approachClosure A).comp hf
  have hle : theta (f ⁻¹' A) ≤ approachClosure A ∘ f := fun x ↦ by
    by_cases hx : x ∈ f ⁻¹' A
    · have hfx : f x ∈ A := hx
      have h := theta_le_approachClosure A (f x)
      rw [theta_apply_mem hfx] at h
      simpa only [theta_apply_mem hx, Function.comp_apply] using h
    · rw [theta_apply_notMem hx]
      exact bot_le
  rw [approachClosure_def]
  exact lowerHull_minimal hcomp hle

/-- Conversely, when `Y` is an approach space,
`approachClosure (f ⁻¹' A) ≤ approachClosure A ∘ f` for all `A : Set Y` implies `f` is a
contraction. -/
theorem isContraction_of_approachClosure_preimage_le (X Y : Type*) [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] [IsApproachSpace Y] {f : X → Y}
    (h : ∀ A : Set Y, approachClosure (f ⁻¹' A) ≤ approachClosure A ∘ f) :
    IsContraction f := by
  refine isContraction_of_adhSet_preimage X Y fun A x ↦ ?_
  have h1 : adhSet (f ⁻¹' A) x ≤ approachClosure (f ⁻¹' A) x := adhSet_le_approachClosure _ x
  have h2 : approachClosure A (f x) = adhSet A (f x) := by
    have hcont := (isContraction_adhSet_iff_diagonal A).mpr
      (fun y ε ↦ IsApproachSpace.diagonal A y ε)
    rw [← lowerHull_adhSet_eq_approachClosure A, lowerHull_eq_self hcont]
  exact h1.trans ((h A x).trans_eq h2)

/-- The identity map `X → approachReflect X` is a contraction (reflection unit). -/
lemma isContraction_id_approachReflect (X : Type*) [ConvergenceApproachSpace X] :
    @IsContraction X X ‹ConvergenceApproachSpace X› (approachReflect X) id := by
  intro F x
  rw [Filter.map_id, id_eq, approachReflect_limit]
  by_cases hF : F.NeBot
  · refine le_iInf₂ fun B hBF ↦ ?_
    have hlim : limit F x ≤ adhSet B x := by
      rw [adhSet_eq_iSup_grill]
      exact le_iSup₂ (f := fun G (_ : B ∈ G.grill) ↦ limit G x) F hBF
    exact hlim.trans (adhSet_le_approachClosure B x)
  · have hbot : F = ⊥ := Filter.not_neBot.mp hF
    subst hbot
    rw [limit_bot]
    refine le_iInf₂ fun B hB ↦ ?_
    obtain ⟨_, hy, _⟩ := Filter.mem_grill_iff.mp hB ∅ Filter.mem_bot
    exact False.elim hy

/-- The approach reflection `approachReflect X` is a pre-approach space. -/
lemma isPreApproachSpace_approachReflect (X : Type*) [ConvergenceApproachSpace X] :
    @IsPreApproachSpace X (approachReflect X) := by
  refine @IsPreApproachSpace.mk X (approachReflect X) fun {D} _ x ↦ ?_
  simp_rw [approachReflect_limit]
  exact iInf_grill_sSup D (fun B ↦ approachClosure B x)

/-- Invariance of contractions into `unitInterval` under the approach reflection: a map
`g : X → unitInterval` is a contraction from `approachReflect X` to `unitInterval` iff it is a
contraction from `X` to `unitInterval`. -/
theorem isContraction_approachReflect_unitInterval_iff (X : Type*) [ConvergenceApproachSpace X]
    (g : X → unitInterval) :
    @IsContraction X unitInterval (approachReflect X) instConvergenceApproachSpaceUnitInterval g ↔
      IsContraction g := by
  constructor
  · intro hg F x
    exact (isContraction_id_approachReflect X F x).trans (by simpa using hg F x)
  · intro hg
    rw [@isContraction_unitInterval_iff X (approachReflect X)]
    intro F x
    rw [approachReflect_limit, ← mul_le_iff_le_res, mul_comm, mul_le_iff_le_res,
      ← Filter.iSup_grill_iInf_eq_unitLimsup]
    refine iSup₂_le fun B hBF ↦ ?_
    rw [← mul_le_iff_le_res, mul_comm, mul_le_iff_le_res]
    refine (iInf₂_le (f := fun (C : Set X) (_ : C ∈ F.grill) ↦
      approachClosure C x) B hBF).trans ?_
    let m : unitInterval := ⨅ y ∈ B, g y
    have hle : theta B ≤ fun y ↦ res (g y) m := fun y ↦ by
      by_cases hy : y ∈ B
      · have hm : m ≤ g y := iInf₂_le y hy
        dsimp only
        rw [theta_apply_mem hy, res_eq_one_iff.mpr hm]
      · dsimp only
        rw [theta_apply_notMem hy]
        exact bot_le
    rw [approachClosure_def]
    exact lowerHull_minimal (contraction_res_const hg m) hle x

/-- Subset adherence in `approachReflect X` equals `approachClosure`. -/
theorem adhSet_approachReflect (X : Type*) [ConvergenceApproachSpace X] (A : Set X) :
    @adhSet X (approachReflect X) A = approachClosure A := by
  funext x
  apply le_antisymm
  · rw [@adhSet_eq_iSup_ultrafilter X (approachReflect X)]
    refine iSup₂_le fun U hUA ↦ ?_
    rw [approachReflect_limit]
    have hAgr : A ∈ (U : Filter X).grill := by
      rw [Filter.mem_grill_iff_compl_notMem, Ultrafilter.mem_coe,
        Ultrafilter.compl_mem_iff_notMem, not_not]
      exact hUA
    exact iInf₂_le A hAgr
  · by_cases hA : A.Nonempty
    · have hPA : (𝓟 A).NeBot := Filter.principal_neBot_iff.mpr hA
      have hb : (⨅ s ∈ (𝓟 A : Filter X), approachClosure s x) ≤
          @adhSet X (approachReflect X) A x := by
        refine iInf_closure_le_of_ultrafilter_bound hPA fun U hUA ↦ ?_
        rw [← approachReflect_limit X (U : Filter X) x,
          @adhSet_eq_iSup_ultrafilter X (approachReflect X)]
        exact le_iSup₂ (f := fun (W : Ultrafilter X) (_ : A ∈ W) ↦
          @limit X (approachReflect X) (W : Filter X) x) U (Filter.le_principal_iff.mp hUA)
      have hle_inf : approachClosure A x ≤ ⨅ s ∈ (𝓟 A : Filter X), approachClosure s x :=
        le_iInf₂ fun s hs ↦ approachClosure_mono_le (Filter.mem_principal.mp hs) x
      exact hle_inf.trans hb
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      subst hA
      rw [approachClosure_empty_eq, theta_empty, Pi.bot_apply]
      exact bot_le

/-- `approachReflect X` is an approach space. -/
theorem isApproachSpace_approachReflect (X : Type*) [ConvergenceApproachSpace X] :
    @IsApproachSpace X (approachReflect X) := by
  rw [@isApproachSpace_iff_adhSet_contraction X (approachReflect X)]
  refine ⟨isPreApproachSpace_approachReflect X, fun A ↦ ?_⟩
  rw [adhSet_approachReflect X A]
  exact (isContraction_approachReflect_unitInterval_iff X (approachClosure A)).mpr
    (isContraction_approachClosure A)

/-- Universal property of `approachReflect X`: for any approach space `Y`, contractions
`approachReflect X → Y` coincide with contractions `X → Y`. -/
theorem isContraction_approachReflect_iff (X Y : Type*) [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] [IsApproachSpace Y] (f : X → Y) :
    @IsContraction X Y (approachReflect X) ‹ConvergenceApproachSpace Y› f ↔ IsContraction f := by
  constructor
  · intro hf F x
    exact (isContraction_id_approachReflect X F x).trans (by simpa using hf F x)
  · intro hf
    refine @isContraction_of_adhSet_preimage X Y (approachReflect X) _ _ f fun A x ↦ ?_
    rw [adhSet_approachReflect X (f ⁻¹' A)]
    have hY : @adhSet Y ‹ConvergenceApproachSpace Y› A (f x) = approachClosure A (f x) := by
      have hcont := (isContraction_adhSet_iff_diagonal A).mpr
        (fun y ε ↦ IsApproachSpace.diagonal A y ε)
      rw [← lowerHull_adhSet_eq_approachClosure A, lowerHull_eq_self hcont]
    rw [Function.comp_apply, hY]
    exact approachClosure_preimage_le_comp X Y hf A x

/-- For any convergence approach space `X`, subset `B`, filter `F`, and point `x`,
`approachClosure B x ≤ limit (Filter.map (approachClosure B) F) (approachClosure B x)`. -/
theorem approachClosure_initial_ge [ConvergenceApproachSpace X] (B : Set X)
    (F : Filter X) (x : X) :
    approachClosure B x ≤
      @limit unitInterval instConvergenceApproachSpaceUnitInterval
        (Filter.map (approachClosure B) F) (approachClosure B x) := by
  rw [limit_unitInterval_def, Filter.unitLimsup_map, Function.id_comp]
  exact unitInterval.le_res_self _ _

/-- When `B ∈ F.grill`, `limit (Filter.map (approachClosure B) F) (approachClosure B x)` equals
`approachClosure B x`. -/
theorem approachClosure_initial_eq_of_mem_grill [ConvergenceApproachSpace X] {B : Set X}
    {F : Filter X} (hBF : B ∈ F.grill) (x : X) :
    @limit unitInterval instConvergenceApproachSpaceUnitInterval
        (Filter.map (approachClosure B) F) (approachClosure B x) =
      approachClosure B x := by
  rw [limit_unitInterval_def, Filter.unitLimsup_map, Function.id_comp]
  have h1 : Filter.unitLimsup F (approachClosure B) = 1 := by
    have htheta1 : Filter.unitLimsup F (theta B) = 1 :=
      (mem_grill_iff_unitLimsup_theta_eq_one F B).mp hBF
    exact top_unique ((le_of_eq htheta1.symm).trans
      (Filter.unitLimsup_mono_fun F (theta_le_approachClosure B)))
  rw [h1, unitInterval.res_one]

/-- Any approach space structure on `X` coincides with the initial structure induced by the
family `{approachClosure B | B : Set X}` into `unitInterval`. -/
theorem eq_induced_approachClosure (X : Type*) [ConvergenceApproachSpace X] [IsApproachSpace X] :
    ‹ConvergenceApproachSpace X› =
      @induced X (Set X) (fun _ ↦ unitInterval)
        (fun _ ↦ instConvergenceApproachSpaceUnitInterval) (fun B ↦ approachClosure B) := by
  ext F x
  rw [induced_limit]
  apply le_antisymm
  · exact le_iInf (α := unitInterval) fun B ↦ isContraction_approachClosure B F x
  · rw [limit_approachSpace_eq_iInf_closure]
    refine le_iInf₂ (f := fun (B : Set X) (_ : B ∈ F.grill) ↦
      approachClosure B x) fun B hBF ↦ ?_
    refine (iInf_le (fun B ↦ @limit unitInterval instConvergenceApproachSpaceUnitInterval
      (Filter.map (approachClosure B) F) (approachClosure B x)) B).trans ?_
    rw [approachClosure_initial_eq_of_mem_grill hBF x]

/-- Initial density of `unitInterval` in `Ap`: in any approach space `X`,
`limit F x = ⨅ B : Set X, limit (Filter.map (approachClosure B) F) (approachClosure B x)`. -/
theorem isInitialDensity_unitInterval_in_ap (X : Type*) [ConvergenceApproachSpace X]
    [IsApproachSpace X] (F : Filter X) (x : X) :
    limit F x =
      ⨅ B : Set X,
        @limit unitInterval instConvergenceApproachSpaceUnitInterval
          (Filter.map (approachClosure B) F) (approachClosure B x) := by
  have heq := eq_induced_approachClosure X
  conv_lhs => rw [heq, induced_limit]

/-- Initial structures induced by families of maps into pre-approach spaces are pre-approach
spaces. -/
theorem isPreApproachSpace_induced {X : Type*} {ι : Sort*} {Y : ι → Type*}
    [∀ i, ConvergenceApproachSpace (Y i)] [∀ i, IsPreApproachSpace (Y i)]
    (f : ∀ i, X → Y i) :
    @IsPreApproachSpace X (induced f) := by
  refine @IsPreApproachSpace.mk X (induced f) fun {D} hD x ↦ ?_
  simp_rw [induced_limit]
  have hmap : ∀ i, Filter.map (f i) (sSup D) = sSup (Filter.map (f i) '' D) := fun i ↦ by
    ext s
    simp only [Filter.mem_map, Filter.mem_sSup, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  have hlim : ∀ i, limit (Filter.map (f i) (sSup D)) (f i x) =
      ⨅ F ∈ D, limit (Filter.map (f i) F) (f i x) := fun i ↦ by
    rw [hmap i, IsPreApproachSpace.limit_sSup (hD.image (Filter.map (f i)))]
    exact le_antisymm
      (le_iInf₂ fun F hF ↦ iInf₂_le (Filter.map (f i) F) ⟨F, hF, rfl⟩)
      (le_iInf₂ fun _ ⟨F, hF, hEq⟩ ↦ hEq ▸ iInf₂_le F hF)
  simp_rw [hlim]
  rw [iInf_comm]
  refine iInf_congr fun F ↦ ?_
  rw [iInf_comm]

/-- Initial structures induced by families of maps into approach spaces are approach spaces. -/
theorem isApproachSpace_induced {X : Type*} {ι : Sort*} {Y : ι → Type*}
    [∀ i, ConvergenceApproachSpace (Y i)] [∀ i, IsApproachSpace (Y i)]
    (f : ∀ i, X → Y i) :
    @IsApproachSpace X (induced f) := by
  have heq : induced f = @approachReflect X (induced f) := by
    ext F x
    apply le_antisymm
    · have h := @isContraction_id_approachReflect X (induced f) F x
      rwa [Filter.map_id, id_eq] at h
    · rw [approachReflect_limit, induced_limit]
      refine le_iInf (α := unitInterval) fun i ↦ ?_
      rw [limit_approachSpace_eq_iInf_closure (Y i)]
      refine le_iInf₂ fun D hD ↦ ?_
      have hfD : f i ⁻¹' D ∈ F.grill := by
        rw [Filter.mem_grill_iff_compl_notMem] at hD ⊢
        exact hD
      refine (iInf₂_le (f := fun B (_ : B ∈ F.grill) ↦
        @approachClosure X (induced f) B x) (f i ⁻¹' D) hfD).trans ?_
      exact @approachClosure_preimage_le_comp X (Y i) (induced f) _ (f i)
        (isContraction_induced_apply f i) D x
  exact (congrArg (@IsApproachSpace X) heq).mpr (@isApproachSpace_approachReflect X (induced f))

/-- Initial structures on `X` induced by families of maps into `unitInterval` are approach
spaces. -/
theorem isApproachSpace_induced_unitInterval {X : Type*} {ι : Sort*}
    (f : ι → X → unitInterval) :
    @IsApproachSpace X (@induced X ι (fun _ ↦ unitInterval)
      (fun _ ↦ instConvergenceApproachSpaceUnitInterval) f) :=
  @isApproachSpace_induced X ι (fun _ ↦ unitInterval)
    (fun _ ↦ instConvergenceApproachSpaceUnitInterval)
    (fun _ ↦ isApproachSpace_unitInterval) f

universe u

/-- A convergence approach space `(X, C)` is an approach space iff `C` is induced by a family of
maps `X → unitInterval`. -/
theorem isApproachSpace_iff_exists_induced_unitInterval (X : Type u)
    [C : ConvergenceApproachSpace X] :
    IsApproachSpace X ↔
      ∃ (ι : Type u) (f : ι → X → unitInterval),
        C = @induced X ι (fun _ ↦ unitInterval)
          (fun _ ↦ instConvergenceApproachSpaceUnitInterval) f := by
  constructor
  · intro h
    exact ⟨Set X, @approachClosure X C, @eq_induced_approachClosure X C h⟩
  · rintro ⟨ι, f, rfl⟩
    exact isApproachSpace_induced_unitInterval f

/-- Minimality of `Ap` among concretely reflective subcategories of `Cap` containing
`unitInterval`: any concretely reflective property `P` satisfied by `unitInterval` holds for
every approach space. -/
theorem isApproachSpace_le_of_concretelyReflective
    (P : ∀ {X : Type}, ConvergenceApproachSpace X → Prop)
    (hV : P instConvergenceApproachSpaceUnitInterval)
    (hrefl : ∀ {X : Type} (C : ConvergenceApproachSpace X),
      ∃ C' : ConvergenceApproachSpace X, P C' ∧ @IsContraction X X C C' id ∧
        ∀ {Y : Type} (C_Y : ConvergenceApproachSpace Y), P C_Y →
          ∀ (f : X → Y), @IsContraction X Y C C_Y f → @IsContraction X Y C' C_Y f) :
    ∀ {X : Type} (C : ConvergenceApproachSpace X), @IsApproachSpace X C → P C := by
  intro X C hC
  obtain ⟨C', hPC', hid, hfac⟩ := hrefl C
  have hEq : C = C' := by
    ext F x
    apply le_antisymm
    · have h := hid F x
      rwa [Filter.map_id, id_eq] at h
    · have hcont : ∀ B : Set X,
          @IsContraction X unitInterval C' instConvergenceApproachSpaceUnitInterval
            (@approachClosure X C B) := fun B ↦
        hfac instConvergenceApproachSpaceUnitInterval hV (@approachClosure X C B)
          (@isContraction_approachClosure X C B)
      calc
        @limit X C' F x ≤ ⨅ B : Set X,
            @limit unitInterval instConvergenceApproachSpaceUnitInterval
              (Filter.map (@approachClosure X C B) F) (@approachClosure X C B x) :=
          le_iInf fun B ↦ hcont B F x
        _ = @limit X C F x := (@isInitialDensity_unitInterval_in_ap X C hC F x).symm
  exact hEq ▸ hPC'

/-- `IsApproachSpace` is concretely reflective in `Cap` (via `approachReflect`) and contains
`unitInterval`. -/
theorem isApproachSpace_concretelyReflective :
    @IsApproachSpace unitInterval instConvergenceApproachSpaceUnitInterval ∧
      ∀ {X : Type*} (C : ConvergenceApproachSpace X),
        ∃ C' : ConvergenceApproachSpace X, @IsApproachSpace X C' ∧
          @IsContraction X X C C' id ∧
          ∀ {Y : Type*} (C_Y : ConvergenceApproachSpace Y), @IsApproachSpace Y C_Y →
            ∀ (f : X → Y), @IsContraction X Y C C_Y f → @IsContraction X Y C' C_Y f := by
  refine ⟨isApproachSpace_unitInterval, fun {X} C ↦ ?_⟩
  refine ⟨@approachReflect X C, @isApproachSpace_approachReflect X C,
    @isContraction_id_approachReflect X C, fun {Y} C_Y hY f hf ↦ ?_⟩
  exact (@isContraction_approachReflect_iff X Y C C_Y hY f).mpr hf

/-- Fixed points of `lowerHull` are precisely contractions `X → unitInterval`. -/
theorem lowerHull_fixed_iff_isContraction [ConvergenceApproachSpace X] (f : X → unitInterval) :
    lowerHull f = f ↔ IsContraction f :=
  ⟨fun h ↦ h ▸ isContraction_lowerHull f, fun hf ↦ lowerHull_eq_self hf⟩

/-- `lowerHull` for `approachReflect X` coincides with `lowerHull` for `X`. -/
theorem lowerHull_approachReflect_eq (X : Type*) [ConvergenceApproachSpace X]
    (f : X → unitInterval) :
    @lowerHull X (approachReflect X) f = lowerHull f := by
  rw [@lowerHull_def X (approachReflect X), lowerHull_def]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq]
  rw [isContraction_approachReflect_unitInterval_iff]

/-- Approach distance representation of `approachClosure A x` as the infimum of all contractions
`g : ContractionUnit X` taking value `1` on `A`. -/
theorem approachClosure_eq_sInf_contraction_one_on [ConvergenceApproachSpace X]
    (A : Set X) (x : X) :
    approachClosure A x =
      ⨅ (g : ContractionUnit X), ⨅ (_ : ∀ y ∈ A, g y = 1), g x := by
  rw [approachClosure_def, lowerHull_eq_iInf_upper]
  simp only [iInf_apply]
  refine iInf_congr fun g ↦ ?_
  have hiff : theta A ≤ (g : X → unitInterval) ↔ ∀ y ∈ A, g y = 1 := by
    refine ⟨fun hle y hy ↦ ?_, fun h1 y ↦ ?_⟩
    · have h1 := hle y
      rw [theta_apply_mem hy] at h1
      exact top_unique h1
    · by_cases hy : y ∈ A
      · rw [theta_apply_mem hy, h1 y hy]
      · rw [theta_apply_notMem hy]
        exact bot_le
  exact iInf_congr_Prop hiff fun _ ↦ rfl

end ApproachCharacterizationsAndReflection

section FiniteDevelopments

variable {X : Type*}

/-- Every finite supremum `⨆ p ∈ s, p.1 * approachClosure p.2 x` is a contraction
`X → unitInterval`. -/
lemma isContraction_finset_iSup_mul_approachClosure [ConvergenceApproachSpace X]
    (s : Finset (unitInterval × Set X)) :
    IsContraction (fun x ↦ ⨆ p ∈ s, p.1 * approachClosure p.2 x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x : X ↦ ⨆ p ∈ (∅ : Finset (unitInterval × Set X)),
        p.1 * approachClosure p.2 x) = fun _ ↦ ⊥ := by funext x; simp
    rw [h0]
    exact isContraction_const (X := X) (⊥ : unitInterval)
  | insert a t hat ih =>
    have hEq : (fun x ↦ ⨆ p ∈ insert a t, p.1 * approachClosure p.2 x) =
        (fun x ↦ approachClosure a.2 x * a.1) ⊔
          (fun x ↦ ⨆ p ∈ t, p.1 * approachClosure p.2 x) := by
      funext x
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      rw [Pi.sup_apply, mul_comm a.1]
    rw [hEq]
    exact contraction_sup_mem (contraction_mul_const (isContraction_approachClosure a.2) a.1) ih

/-- `lowerHull` distributes over finite suprema of scaled indicators `p.1 * theta p.2`. -/
lemma lowerHull_finset_iSup_mul_theta [ConvergenceApproachSpace X]
    (s : Finset (unitInterval × Set X)) :
    lowerHull (fun x ↦ ⨆ p ∈ s, p.1 * theta p.2 x) =
      fun x ↦ ⨆ p ∈ s, p.1 * approachClosure p.2 x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x : X ↦ ⨆ p ∈ (∅ : Finset (unitInterval × Set X)), p.1 * theta p.2 x) =
        fun _ ↦ ⊥ := by funext x; simp
    have h1 : (fun x : X ↦ ⨆ p ∈ (∅ : Finset (unitInterval × Set X)),
        p.1 * approachClosure p.2 x) = fun _ ↦ ⊥ := by funext x; simp
    rw [h0, h1]
    exact lowerHull_eq_self (isContraction_const (⊥ : unitInterval))
  | insert a t hat ih =>
    have hLHS : (fun x ↦ ⨆ p ∈ insert a t, p.1 * theta p.2 x) =
        (fun x ↦ theta a.2 x * a.1) ⊔ (fun x ↦ ⨆ p ∈ t, p.1 * theta p.2 x) := by
      funext x
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      rw [Pi.sup_apply, mul_comm a.1]
    have hRHS : (fun x ↦ ⨆ p ∈ insert a t, p.1 * approachClosure p.2 x) =
        (fun x ↦ approachClosure a.2 x * a.1) ⊔
          (fun x ↦ ⨆ p ∈ t, p.1 * approachClosure p.2 x) := by
      funext x
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      rw [Pi.sup_apply, mul_comm a.1]
    rw [hLHS, lowerHull_sup_eq, lowerHull_mul_const_eq, ih, hRHS]
    rfl

/-- Development representation of `lowerHull`: whenever `D` is a finite development of `f`,
`lowerHull f x = ⨅ ε : Set.Iio (1 : unitInterval), ⨆ p ∈ D ε, p.1 * approachClosure p.2 x`. -/
theorem lowerHull_eq_iInf_development [ConvergenceApproachSpace X] {f : X → unitInterval}
    {D : Set.Iio (1 : unitInterval) → Finset (unitInterval × Set X)}
    (hD : IsDevelopment f D) (x : X) :
    lowerHull f x =
      ⨅ ε : Set.Iio (1 : unitInterval), ⨆ p ∈ D ε, p.1 * approachClosure p.2 x := by
  let g : Set.Iio (1 : unitInterval) → X → unitInterval :=
    fun ε y ↦ ⨆ p ∈ D ε, p.1 * approachClosure p.2 y
  apply le_antisymm
  · refine le_iInf fun ε ↦ ?_
    have hfg : f ≤ g ε := fun y ↦ (hD ε y).1.trans (iSup₂_mono fun p _ ↦
      mul_le_mul_right (theta_le_approachClosure p.2 y) p.1)
    exact lowerHull_minimal (isContraction_finset_iSup_mul_approachClosure (D ε)) hfg x
  · have hmul_le : ∀ ε : Set.Iio (1 : unitInterval), g ε x * ε.1 ≤ lowerHull f x := fun ε ↦ by
      have hμ_le : (fun y ↦ (⨆ p ∈ D ε, p.1 * theta p.2 y) * ε.1) ≤ f := fun y ↦ (hD ε y).2
      have hC := lowerHull_mono hμ_le x
      rw [lowerHull_mul_const_eq, lowerHull_finset_iSup_mul_theta] at hC
      exact hC
    by_cases h1 : lowerHull f x = 1
    · rw [h1]; exact le_top
    · rw [← not_lt]
      intro hlt
      by_cases h0 : lowerHull f x = 0
      · let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
        let ε₀ : Set.Iio (1 : unitInterval) :=
          ⟨half, Set.mem_Iio.mpr (by rw [← Subtype.coe_lt_coe]; norm_num)⟩
        have hm := hmul_le ε₀
        rw [h0] at hm
        have hm_coe : ((g ε₀ x : unitInterval) : ℝ) * (1 / 2 : ℝ) ≤ 0 := by
          simpa [half, ε₀] using Subtype.coe_le_coe.mpr hm
        have hg0 : g ε₀ x = 0 := by
          ext
          rw [Set.Icc.coe_zero]
          exact le_antisymm (by linarith) (unitInterval.nonneg _)
        have hinf0 : (⨅ ε : Set.Iio (1 : unitInterval), g ε x) ≤ 0 :=
          (iInf_le (fun ε ↦ g ε x) ε₀).trans hg0.le
        rw [h0] at hlt
        exact not_lt_of_ge hinf0 hlt
      · have hpos : (0 : ℝ) < (lowerHull f x : ℝ) :=
          Subtype.coe_lt_coe.mpr (unitInterval.pos_iff_ne_zero.mpr h0)
        let a : ℝ := (lowerHull f x : ℝ)
        let b : ℝ := ((⨅ ε : Set.Iio (1 : unitInterval), g ε x : unitInterval) : ℝ)
        have hab : a < b := Subtype.coe_lt_coe.mpr hlt
        have hbpos : 0 < b := hpos.trans hab
        have hab1 : a / b < 1 := (div_lt_one hbpos).mpr hab
        let r : ℝ := (a / b + 1) / 2
        have hr_gt : a / b < r := by dsimp only [r]; linarith
        have hr0 : 0 ≤ r := le_trans (div_nonneg hpos.le hbpos.le) hr_gt.le
        have hr1 : r < 1 := by dsimp only [r]; linarith
        let ε₀ : Set.Iio (1 : unitInterval) :=
          ⟨⟨r, hr0, hr1.le⟩, Subtype.coe_lt_coe.mp hr1⟩
        have hbr : a < b * r := mul_comm r b ▸ (div_lt_iff₀ hbpos).mp hr_gt
        have hle_b : b ≤ (g ε₀ x : ℝ) :=
          Subtype.coe_le_coe.mpr (iInf_le (fun ε ↦ g ε x) ε₀)
        have hm_coe : (g ε₀ x : ℝ) * r ≤ a := by
          simpa [ε₀, a] using Subtype.coe_le_coe.mpr (hmul_le ε₀)
        have hmul_b : b * r ≤ (g ε₀ x : ℝ) * r := mul_le_mul_of_nonneg_right hle_b hr0
        linarith

/-- Every function `f : X → unitInterval` bounded away from `0` on its positive support admits a
finite development `D`. -/
theorem exists_isDevelopment_of_bddBelow_pos (f : X → unitInterval)
    (hf : ∃ δ : unitInterval, 0 < δ ∧ ∀ x : X, f x = 0 ∨ δ ≤ f x) :
    ∃ D : Set.Iio (1 : unitInterval) → Finset (unitInterval × Set X), IsDevelopment f D := by
  classical
  rcases hf with ⟨δ, hδpos, hδ⟩
  have hδr : (0 : ℝ) < (δ : ℝ) := Subtype.coe_lt_coe.mpr hδpos
  have hex : ∀ ε : Set.Iio (1 : unitInterval), ∃ Dε : Finset (unitInterval × Set X),
      ∀ x : X, f x ≤ (⨆ p ∈ Dε, p.1 * theta p.2 x) ∧
        (⨆ p ∈ Dε, p.1 * theta p.2 x) * ε.1 ≤ f x := by
    intro ε
    by_cases hε0 : ε.1 = 0
    · refine ⟨{(1, Set.univ)}, fun x ↦ ?_⟩
      simp only [Finset.mem_singleton, iSup_iSup_eq_left, theta_apply_mem (Set.mem_univ x),
        mul_one, hε0, mul_zero]
      exact ⟨le_top, bot_le⟩
    · have hεr_pos : (0 : ℝ) < (ε.1 : ℝ) :=
        Subtype.coe_lt_coe.mpr (unitInterval.pos_iff_ne_zero.mpr hε0)
      have hεr_lt1 : (ε.1 : ℝ) < 1 := Subtype.coe_lt_coe.mpr ε.2
      have htend : Filter.Tendsto (fun n : ℕ ↦ ((ε.1 : ℝ)) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hεr_pos.le hεr_lt1
      obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hδr)).exists
      have hNpow : ε.1 ^ (N + 1) ≤ δ := by
        have hlt_pow : ((ε.1 : ℝ)) ^ (N + 1) < (ε.1 : ℝ) ^ N := by
          rw [pow_succ']
          exact mul_lt_of_lt_one_left (pow_pos hεr_pos N) hεr_lt1
        exact Subtype.coe_le_coe.mp (le_of_lt (hlt_pow.trans hN))
      let M : ℕ → Set X := fun k ↦ {y : X | ε.1 ^ (k + 1) ≤ f y ∧ f y ≤ ε.1 ^ k}
      let Dε : Finset (unitInterval × Set X) :=
        (Finset.range (N + 1)).image (fun k ↦ (ε.1 ^ k, M k))
      refine ⟨Dε, fun x ↦ ⟨?_, ?_⟩⟩
      · rcases hδ x with hx0 | hxδ
        · rw [hx0]; exact bot_le
        · have hex_k : ∃ k : ℕ, ε.1 ^ (k + 1) ≤ f x := ⟨N, hNpow.trans hxδ⟩
          let k := Nat.find hex_k
          have hk_le : k ≤ N := Nat.find_min' hex_k (hNpow.trans hxδ)
          have hk_low : ε.1 ^ (k + 1) ≤ f x := Nat.find_spec hex_k
          have hk_high : f x ≤ ε.1 ^ k := by
            by_cases hk0 : k = 0
            · rw [hk0, pow_zero]; exact le_top
            · have hk_lt : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos
              have hnot := Nat.find_min hex_k hk_lt
              rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), not_le] at hnot
              exact hnot.le
          have hxMk : x ∈ M k := ⟨hk_low, hk_high⟩
          have hp_mem : (ε.1 ^ k, M k) ∈ Dε :=
            Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩
          calc
            f x ≤ ε.1 ^ k := hk_high
            _ = ε.1 ^ k * theta (M k) x := by rw [theta_apply_mem hxMk, mul_one]
            _ ≤ ⨆ p ∈ Dε, p.1 * theta p.2 x :=
              le_iSup₂ (f := fun p (_ : p ∈ Dε) ↦ p.1 * theta p.2 x) (ε.1 ^ k, M k) hp_mem
      · have hsup_mul : (⨆ p ∈ Dε, p.1 * theta p.2 x) * ε.1 =
            ⨆ p ∈ Dε, (p.1 * theta p.2 x) * ε.1 := by
          have h1 : (⨆ p ∈ Dε, p.1 * theta p.2 x) =
              sSup ((fun p : unitInterval × Set X ↦ p.1 * theta p.2 x) '' (Dε : Set _)) :=
            le_antisymm (iSup₂_le fun p hp ↦ le_sSup ⟨p, hp, rfl⟩)
              (sSup_le fun _ ⟨p, hp, h⟩ ↦ h ▸ le_iSup₂ (f := fun q _ ↦ q.1 * theta q.2 x) p hp)
          have h2 : (⨆ p ∈ Dε, (p.1 * theta p.2 x) * ε.1) =
              sSup ((fun p : unitInterval × Set X ↦ (p.1 * theta p.2 x) * ε.1) ''
                (Dε : Set _)) :=
            le_antisymm (iSup₂_le fun p hp ↦ le_sSup ⟨p, hp, rfl⟩)
              (sSup_le fun _ ⟨p, hp, h⟩ ↦
                h ▸ le_iSup₂ (f := fun q _ ↦ (q.1 * theta q.2 x) * ε.1) p hp)
          rw [h1, unitInterval.sSup_mul, h2]
          exact le_antisymm
            (iSup₂_le fun _ ⟨p, hp, h⟩ ↦ h ▸ le_sSup ⟨p, hp, rfl⟩)
            (sSup_le fun _ ⟨p, hp, h⟩ ↦
              h ▸ le_iSup₂ (f := fun a _ ↦ a * ε.1) (p.1 * theta p.2 x) ⟨p, hp, rfl⟩)
        rw [hsup_mul]
        refine iSup₂_le fun p hp ↦ ?_
        rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
        by_cases hxMk : x ∈ M k
        · rw [theta_apply_mem hxMk, mul_one, ← pow_succ]
          exact hxMk.1
        · rw [theta_apply_notMem hxMk, mul_zero, zero_mul]
          exact bot_le
  choose D hD using hex
  exact ⟨D, hD⟩

/-- Universal development representation of `lowerHull f` for arbitrary `f : X → unitInterval`,
via positive lower truncations `f ⊔ const δ`. -/
theorem lowerHull_eq_iInf_trunc_development [ConvergenceApproachSpace X]
    (f : X → unitInterval) :
    ∃ D : Set.Ioi (0 : unitInterval) → Set.Iio (1 : unitInterval) →
        Finset (unitInterval × Set X),
      (∀ δ : Set.Ioi (0 : unitInterval), IsDevelopment (f ⊔ fun _ ↦ δ.1) (D δ)) ∧
      ∀ x : X, lowerHull f x =
        ⨅ (δ : Set.Ioi (0 : unitInterval)) (ε : Set.Iio (1 : unitInterval)),
          ⨆ p ∈ D δ ε, p.1 * approachClosure p.2 x := by
  have hex : ∀ δ : Set.Ioi (0 : unitInterval),
      ∃ Dδ : Set.Iio (1 : unitInterval) → Finset (unitInterval × Set X),
        IsDevelopment (f ⊔ fun _ ↦ δ.1) Dδ := fun δ ↦
    exists_isDevelopment_of_bddBelow_pos (f ⊔ fun _ ↦ δ.1)
      ⟨δ.1, δ.2, fun x ↦ Or.inr le_sup_right⟩
  choose D hD using hex
  refine ⟨D, hD, fun x ↦ ?_⟩
  have hrep : ∀ δ : Set.Ioi (0 : unitInterval),
      (⨅ ε : Set.Iio (1 : unitInterval), ⨆ p ∈ D δ ε, p.1 * approachClosure p.2 x) =
        lowerHull f x ⊔ δ.1 := fun δ ↦ by
    rw [← lowerHull_eq_iInf_development (hD δ) x, lowerHull_sup_eq, Pi.sup_apply,
      lowerHull_eq_self (isContraction_const δ.1)]
  simp_rw [hrep]
  apply le_antisymm
  · exact le_iInf fun δ ↦ le_sup_left
  · by_cases h1 : lowerHull f x = 1
    · rw [h1]; exact le_top
    · rw [← not_lt]
      intro hlt
      obtain ⟨r, hr1, hr2⟩ := exists_between (Subtype.coe_lt_coe.mpr hlt)
      let rI : unitInterval := ⟨r, (unitInterval.nonneg _).trans hr1.le,
        hr2.le.trans (unitInterval.le_one _)⟩
      have hrpos : (0 : unitInterval) < rI :=
        lt_of_le_of_lt bot_le (Subtype.coe_lt_coe.mp hr1)
      have hle_sup : (⨅ δ : Set.Ioi (0 : unitInterval), lowerHull f x ⊔ δ.1) ≤
          lowerHull f x ⊔ rI :=
        iInf_le (fun δ : Set.Ioi (0 : unitInterval) ↦ lowerHull f x ⊔ δ.1) ⟨rI, hrpos⟩
      have hsup_eq : lowerHull f x ⊔ rI = rI := sup_of_le_right (Subtype.coe_lt_coe.mp hr1).le
      rw [hsup_eq] at hle_sup
      exact not_lt_of_ge (Subtype.coe_le_coe.mpr hle_sup) hr2

/-- Sharpness witness for finite developments: `f n = 1 / (n + 2)` on `ℕ` does not admit any
finite development `D : Set.Iio (1 : unitInterval) → Finset (unitInterval × Set ℕ)`. -/
theorem exists_not_exists_isDevelopment :
    ∃ f : ℕ → unitInterval,
      ¬ ∃ D : Set.Iio (1 : unitInterval) → Finset (unitInterval × Set ℕ),
        IsDevelopment f D := by
  let f : ℕ → unitInterval := fun n ↦
    ⟨1 / ((n : ℝ) + 2), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  refine ⟨f, ?_⟩
  rintro ⟨D, hD⟩
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let ε₀ : Set.Iio (1 : unitInterval) :=
    ⟨half, Set.mem_Iio.mpr (by rw [← Subtype.coe_lt_coe]; norm_num)⟩
  let Dpos := (D ε₀).filter (fun p : unitInterval × Set ℕ ↦ 0 < p.1)
  have hmem_pos : ∀ n : ℕ, ∃ p ∈ Dpos, n ∈ p.2 := fun n ↦ by
    have hfpos : (0 : unitInterval) < f n := by
      rw [← Subtype.coe_lt_coe, Set.Icc.coe_zero]
      dsimp only [f]
      positivity
    have hle := (hD ε₀ n).1
    by_contra hnone
    push Not at hnone
    have h0 : (⨆ p ∈ D ε₀, p.1 * theta p.2 n) ≤ 0 := by
      refine iSup₂_le fun p hp ↦ ?_
      by_cases hp0 : 0 < p.1
      · have hnp : n ∉ p.2 := hnone p (Finset.mem_filter.mpr ⟨hp, hp0⟩)
        rw [theta_apply_notMem hnp, mul_zero]
      · have hpz : p.1 = 0 := le_antisymm (not_lt.mp hp0) bot_le
        rw [hpz, zero_mul]
    exact not_le_of_gt hfpos (hle.trans h0)
  obtain ⟨p₀, hp₀, _⟩ := hmem_pos 0
  let Spos : Finset unitInterval := Dpos.image Prod.fst
  have hSpos_ne : Spos.Nonempty := ⟨p₀.1, Finset.mem_image_of_mem Prod.fst hp₀⟩
  let m : unitInterval := Spos.min' hSpos_ne
  have hm_mem : m ∈ Spos := Finset.min'_mem Spos hSpos_ne
  rcases Finset.mem_image.mp hm_mem with ⟨pm, hpm_mem, hpm_eq⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    rw [← hpm_eq]
    exact Subtype.coe_lt_coe.mpr (Finset.mem_filter.mp hpm_mem).2
  have hbound : ∀ n : ℕ, (m : ℝ) * (1 / 2 : ℝ) ≤ 1 / ((n : ℝ) + 2) := fun n ↦ by
    obtain ⟨p, hp, hnp⟩ := hmem_pos n
    have hm_le_p : m ≤ p.1 := Finset.min'_le Spos p.1 (Finset.mem_image_of_mem Prod.fst hp)
    have hp_mem : p ∈ D ε₀ := (Finset.mem_filter.mp hp).1
    have hp_le_sup : p.1 ≤ ⨆ q ∈ D ε₀, q.1 * theta q.2 n := by
      calc
        p.1 = p.1 * theta p.2 n := by rw [theta_apply_mem hnp, mul_one]
        _ ≤ ⨆ q ∈ D ε₀, q.1 * theta q.2 n :=
          le_iSup₂ (f := fun q (_ : q ∈ D ε₀) ↦ q.1 * theta q.2 n) p hp_mem
    have hmul : m * half ≤ f n :=
      (mul_le_mul_left (hm_le_p.trans hp_le_sup) half).trans (hD ε₀ n).2
    simpa [half, f] using Subtype.coe_le_coe.mpr hmul
  have hm_half_pos : (0 : ℝ) < (m : ℝ) * (1 / 2 : ℝ) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hm_half_pos
  have h12 : 1 / ((N : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hNbound := hbound N
  linarith

end FiniteDevelopments

end ApproachReflectionAndDevelopments

end Papers.arxiv_2506_10951
