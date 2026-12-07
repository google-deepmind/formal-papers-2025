module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09613.LoopCholesky

import PaperLib.Combinatorics.Graph.Kruskal
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Almost-Everywhere Positivity of Euclidean Propagators Under Hepp Convergence

Formalizes almost-everywhere strict positivity of all Euclidean propagators `D_e(k)` on loop
momentum space under positive edge weights `ν_e > 0`, `∅` not mass-momentum spanning, and
`ω(γ) > 0` for every nonempty proper subgraph `γ ⊂ E(G)` of
`feynsamp.tex` (`arXiv:2504.09613v2`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2504.09613».ae_propagator_pos_of_genDeg_pos`: almost everywhere with respect to
  Lebesgue measure on `(ι → EuclideanSpace ℝ (Fin D))`, every propagator `propagator M p mE e k`
  is strictly positive.
-/

public section

namespace Papers.arxiv_2504_09613

open Set MeasureTheory
open scoped Graph InnerProductSpace

section PropagatorPositivity

private lemma measure_linear_hyperplane_eq_zero {ι : Type*} [Fintype ι]
    {D : ℕ} (hD : 1 ≤ D) (a : ι → ℝ) (b : EuclideanSpace ℝ (Fin D)) {ℓ₀ : ι} (ha : a ℓ₀ ≠ 0) :
    (Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D))))
      {k | ∑ ℓ : ι, a ℓ • k ℓ + b = 0} = 0 := by
  let E := EuclideanSpace ℝ (Fin D)
  have _ : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let S : Set (ι → E) := {k | ∑ ℓ : ι, a ℓ • k ℓ + b = 0}
  have hcont : Continuous fun k : ι → E ↦ ∑ ℓ : ι, a ℓ • k ℓ + b :=
    (continuous_finsetSum Finset.univ fun ℓ _ ↦
      (continuous_apply ℓ).const_smul (a ℓ)).add continuous_const
  have hS : MeasurableSet S := (measurableSet_singleton (0 : E)).preimage hcont.measurable
  let n := Fintype.card ι - 1
  have hn : Fintype.card ι = n + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨ℓ₀⟩)).symm
  let eqv₀ : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  let eqv : Fin (n + 1) ≃ ι := (Equiv.swap 0 (eqv₀ ℓ₀)).trans eqv₀.symm
  have heqv0 : eqv 0 = ℓ₀ := by simp [eqv]
  let e₁ : (Fin (n + 1) → E) ≃ᵐ (ι → E) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι ↦ E) eqv
  let e₂ : (Fin (n + 1) → E) ≃ᵐ E × (Fin n → E) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0
  let e : E × (Fin n → E) ≃ᵐ (ι → E) := e₂.symm.trans e₁
  have hmp₁ : MeasurePreserving e₁
      (Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure E))
      (Measure.pi fun _ : ι ↦ (volume : Measure E)) :=
    measurePreserving_piCongrLeft (fun _ : ι ↦ (volume : Measure E)) eqv
  have hmp₂ : MeasurePreserving e₂
      (Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure E))
      ((volume : Measure E).prod (Measure.pi fun _ : Fin n ↦ (volume : Measure E))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure E)) 0
  have hmp : MeasurePreserving e
      ((volume : Measure E).prod (Measure.pi fun _ : Fin n ↦ (volume : Measure E)))
      (Measure.pi fun _ : ι ↦ (volume : Measure E)) := hmp₁.comp hmp₂.symm
  rw [← hmp.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm (hS.preimage e.measurable)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards with k'
  let c : E := ∑ j : Fin n, a (eqv j.succ) • k' j + b
  have hsub : (fun x ↦ (x, k')) ⁻¹' (e ⁻¹' S) ⊆ {-((a ℓ₀)⁻¹ • c)} := by
    intro x hx
    change ∑ ℓ : ι, a ℓ • (e (x, k')) ℓ + b = 0 at hx
    have hsum : ∑ ℓ : ι, a ℓ • (e (x, k')) ℓ =
        a ℓ₀ • x + ∑ j : Fin n, a (eqv j.succ) • k' j := by
      rw [← eqv.sum_comp fun ℓ ↦ a ℓ • (e (x, k')) ℓ]
      have he_apply : ∀ i : Fin (n + 1),
          (e (x, k')) (eqv i) = Fin.insertNth (α := fun _ ↦ E) 0 x k' i :=
        fun i ↦ by
          change (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ E) eqv (e₂.symm (x, k'))) (eqv i) =
            Fin.insertNth (α := fun _ ↦ E) 0 x k' i
          rw [MeasurableEquiv.piCongrLeft_apply_apply]
          rfl
      simp_rw [he_apply]
      rw [Fin.sum_univ_succ, heqv0, Fin.insertNth_apply_same]
      congr 1
    rw [hsum, add_assoc] at hx
    have hax : a ℓ₀ • x = -c := eq_neg_of_add_eq_zero_left hx
    rw [Set.mem_singleton_iff]
    calc x = (a ℓ₀)⁻¹ • (a ℓ₀ • x) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = (a ℓ₀)⁻¹ • (-c) := by rw [hax]
      _ = -((a ℓ₀)⁻¹ • c) := smul_neg _ _
  exact measure_mono_null hsub (measure_singleton _)

private lemma mem_spanningTreeSets_of_isSpanningTree {α β : Type*} {G T₀ : Graph α β}
    (hT₀ : T₀.IsSpanningTree G) : E(T₀) ∈ G.spanningTreeSets := by
  refine ⟨hT₀.le.edgeSet_mono, ?_⟩
  have hEq : G.restrict E(T₀) = T₀ := Graph.ext (by simp [hT₀.vertexSet_eq]) fun a x y ↦ by
    rw [Graph.restrict_isLink, hT₀.le.isLink_iff', and_comm]
  rwa [hEq]

private lemma mem_of_mem_spanningTreeSets_of_row_zero {α β ι : Type*} {G : Graph α β}
    [Fintype V(G)] [Fintype E(G)] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {e : E(G)} (hMe : ∀ ℓ : ι, M e ℓ = 0) :
    ∀ T ∈ G.spanningTreeSets, e.1 ∈ T := by
  classical
  let x₁ : β → ℝ := fun _ ↦ 1
  let x₀ : β → ℝ := fun b ↦ if b = e.1 then 0 else 1
  have hL : G.loopLaplacian M (fun f : E(G) ↦ x₀ f.1) =
      G.loopLaplacian M (fun f : E(G) ↦ x₁ f.1) := by
    ext i j
    simp only [Graph.loopLaplacian_apply]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hfe : f = e
    · subst hfe; simp [hMe i]
    · have hne : f.1 ≠ e.1 := fun h ↦ hfe (Subtype.ext h)
      simp [x₀, x₁, hne]
  have hU : G.firstSymanzikPoly x₀ = G.firstSymanzikPoly x₁ := by
    rw [← Graph.det_loopLaplacian_eq_firstSymanzikPoly hG hM x₀,
      ← Graph.det_loopLaplacian_eq_firstSymanzikPoly hG hM x₁, hL]
  intro T hT
  by_contra heT
  rw [Graph.firstSymanzikPoly_def, Graph.firstSymanzikPoly_def,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets] at hU
  have hle : ∀ T' ∈ G.finite_spanningTreeSets.toFinset,
      ∏ᶠ f ∈ E(G) \ T', x₀ f ≤ ∏ᶠ f ∈ E(G) \ T', x₁ f := fun T' _ ↦ by
    have hsfin := (Set.toFinite E(G)).sdiff (t := T')
    rw [finprod_mem_eq_finite_toFinset_prod _ hsfin,
      finprod_mem_eq_finite_toFinset_prod _ hsfin]
    refine Finset.prod_le_prod₀ (fun f _ ↦ by dsimp [x₀]; split_ifs <;> norm_num)
      fun f _ ↦ by dsimp [x₀, x₁]; split_ifs <;> norm_num
  have hlt : ∏ᶠ f ∈ E(G) \ T, x₀ f < ∏ᶠ f ∈ E(G) \ T, x₁ f := by
    have hsfin := (Set.toFinite E(G)).sdiff (t := T)
    rw [finprod_mem_eq_finite_toFinset_prod _ hsfin,
      finprod_mem_eq_finite_toFinset_prod _ hsfin]
    have heS : e.1 ∈ hsfin.toFinset := hsfin.mem_toFinset.mpr ⟨e.2, heT⟩
    rw [Finset.prod_eq_zero heS (by simp [x₀]), Finset.prod_eq_one fun _ _ ↦ rfl]
    exact zero_lt_one
  have hsum_lt : ∑ T' ∈ G.finite_spanningTreeSets.toFinset, ∏ᶠ f ∈ E(G) \ T', x₀ f <
      ∑ T' ∈ G.finite_spanningTreeSets.toFinset, ∏ᶠ f ∈ E(G) \ T', x₁ f :=
    Finset.sum_lt_sum hle ⟨T, G.finite_spanningTreeSets.mem_toFinset.mpr hT, hlt⟩
  exact hsum_lt.ne hU

private lemma twoForestCutFlow_eq_zero_of_notMem {α β ι : Type*} {G : Graph α β}
    [Fintype V(G)] [Fintype E(G)] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1)
    {mE : E(G) → ℝ} {e : E(G)} (hme : mE e = 0) (hMe : ∀ ℓ : ι, M e ℓ = 0) (hpe : p e = 0)
    (hspan : ∀ T ∈ G.spanningTreeSets, e.1 ∈ T) :
    ∀ F ∈ G.twoForestSets, e.1 ∉ F → G.twoForestCutFlow F P = 0 := by
  classical
  let x₁ : β → ℝ := fun _ ↦ 1
  let x₂ : β → ℝ := fun b ↦ if b = e.1 then 2 else 1
  have hx₁ : ∀ f ∈ E(G), 0 < x₁ f := fun _ _ ↦ zero_lt_one
  have hx₂ : ∀ f ∈ E(G), 0 < x₂ f := fun f _ ↦ by dsimp [x₂]; split_ifs <;> norm_num
  have hU_eq : G.firstSymanzikPoly x₁ = G.firstSymanzikPoly x₂ := by
    rw [Graph.firstSymanzikPoly_def, Graph.firstSymanzikPoly_def,
      finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets,
      finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hsfin := (Set.toFinite E(G)).sdiff (t := T)
    rw [finprod_mem_eq_finite_toFinset_prod _ hsfin,
      finprod_mem_eq_finite_toFinset_prod _ hsfin]
    refine Finset.prod_congr rfl fun f hf ↦ ?_
    have hfe : f ≠ e.1 := fun h ↦ (hsfin.mem_toFinset.mp hf).2
      (h ▸ hspan T (G.finite_spanningTreeSets.mem_toFinset.mp hT))
    simp [x₁, x₂, hfe]
  have hL_eq : schwingerLaplacian M (fun f : E(G) ↦ x₁ f.1) =
      schwingerLaplacian M (fun f : E(G) ↦ x₂ f.1) := by
    ext i j
    simp only [schwingerLaplacian_apply]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hfe : f = e
    · subst hfe; simp [hMe i]
    · have hne : f.1 ≠ e.1 := fun h ↦ hfe (Subtype.ext h)
      simp [x₁, x₂, hne]
  have hu_eq : loopShiftVec M p (fun f : E(G) ↦ x₁ f.1) =
      loopShiftVec M p (fun f : E(G) ↦ x₂ f.1) := by
    funext ℓ
    simp only [loopShiftVec_apply]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hfe : f = e
    · subst hfe; simp [hMe ℓ, hpe]
    · have hne : f.1 ≠ e.1 := fun h ↦ hfe (Subtype.ext h)
      simp [x₁, x₂, hne]
  have hV_eq : schurPolyV M p mE (fun f : E(G) ↦ x₁ f.1) =
      schurPolyV M p mE (fun f : E(G) ↦ x₂ f.1) := by
    rw [schurPolyV_def, schurPolyV_def, hL_eq, hu_eq]
    congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hfe : f = e
    · subst hfe; simp [hpe, hme]
    · have hne : f.1 ≠ e.1 := fun h ↦ hfe (Subtype.ext h)
      simp [x₁, x₂, hne]
  let mSq : β → ℝ := fun f ↦
    @dite ℝ (f ∈ E(G)) (Classical.propDecidable _) (fun h ↦ (mE ⟨f, h⟩) ^ 2) (fun _ ↦ 0)
  have hF_eq : G.secondSymanzikPoly D P mSq x₁ = G.secondSymanzikPoly D P mSq x₂ := by
    rw [← schurPolyV_eq_secondSymanzikPoly_div hG hM hP hp mE hx₁,
      ← schurPolyV_eq_secondSymanzikPoly_div hG hM hP hp mE hx₂, hU_eq, hV_eq]
  have hm_eq : ∑ᶠ f ∈ E(G), x₁ f * mSq f = ∑ᶠ f ∈ E(G), x₂ f * mSq f := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)),
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G))]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hfe : f = e.1
    · subst hfe
      have hm0 : mSq e.1 = 0 := by simp [mSq, e.2, hme]
      simp [hm0]
    · simp [x₁, x₂, hfe]
  rw [Graph.secondSymanzikPoly_def, Graph.secondSymanzikPoly_def, hU_eq, hm_eq] at hF_eq
  have h2f_eq : ∑ᶠ F ∈ G.twoForestSets, ‖G.twoForestCutFlow F P‖ ^ 2 * ∏ᶠ f ∈ E(G) \ F, x₁ f =
      ∑ᶠ F ∈ G.twoForestSets, ‖G.twoForestCutFlow F P‖ ^ 2 * ∏ᶠ f ∈ E(G) \ F, x₂ f :=
    add_right_cancel hF_eq
  rw [finsum_mem_eq_finite_toFinset_sum _ G.finite_twoForestSets,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_twoForestSets] at h2f_eq
  intro F hF heF
  by_contra hnz
  have hnorm_pos : 0 < ‖G.twoForestCutFlow F P‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnz)
  have hle : ∀ F' ∈ G.finite_twoForestSets.toFinset,
      ‖G.twoForestCutFlow F' P‖ ^ 2 * ∏ᶠ f ∈ E(G) \ F', x₁ f ≤
        ‖G.twoForestCutFlow F' P‖ ^ 2 * ∏ᶠ f ∈ E(G) \ F', x₂ f := fun F' _ ↦ by
    have hsfin := (Set.toFinite E(G)).sdiff (t := F')
    rw [finprod_mem_eq_finite_toFinset_prod _ hsfin,
      finprod_mem_eq_finite_toFinset_prod _ hsfin]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun f _ ↦ ?_)
      (sq_nonneg _)
    dsimp [x₁, x₂]; split_ifs <;> norm_num
  have hlt : ‖G.twoForestCutFlow F P‖ ^ 2 * ∏ᶠ f ∈ E(G) \ F, x₁ f <
      ‖G.twoForestCutFlow F P‖ ^ 2 * ∏ᶠ f ∈ E(G) \ F, x₂ f := by
    have hsfin := (Set.toFinite E(G)).sdiff (t := F)
    rw [finprod_mem_eq_finite_toFinset_prod _ hsfin,
      finprod_mem_eq_finite_toFinset_prod _ hsfin]
    have heS : e.1 ∈ hsfin.toFinset := hsfin.mem_toFinset.mpr ⟨e.2, heF⟩
    have hprod1 : ∏ f ∈ hsfin.toFinset, x₁ f = 1 := Finset.prod_eq_one fun _ _ ↦ rfl
    have hprod2 : 2 ≤ ∏ f ∈ hsfin.toFinset, x₂ f := by
      rw [← Finset.mul_prod_erase hsfin.toFinset x₂ heS,
        show x₂ e.1 = 2 from by dsimp [x₂]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hrest : 1 ≤ ∏ f ∈ hsfin.toFinset.erase e.1, x₂ f :=
        Finset.one_le_prod₀ fun f _ ↦ by dsimp [x₂]; split_ifs <;> norm_num
      linarith
    rw [hprod1, mul_one]
    exact lt_mul_of_one_lt_right hnorm_pos (by linarith)
  have hsum_lt :
      ∑ F' ∈ G.finite_twoForestSets.toFinset,
        ‖G.twoForestCutFlow F' P‖ ^ 2 * ∏ᶠ f ∈ E(G) \ F', x₁ f <
      ∑ F' ∈ G.finite_twoForestSets.toFinset,
        ‖G.twoForestCutFlow F' P‖ ^ 2 * ∏ᶠ f ∈ E(G) \ F', x₂ f :=
    Finset.sum_lt_sum hle ⟨F, G.finite_twoForestSets.mem_toFinset.mpr hF, hlt⟩
  exact hsum_lt.ne h2f_eq

private lemma isMassMomentumSpanning_and_isBridge_of_row_zero {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hG : G.Connected) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ} {e : E(G)} (hme : m e.1 = 0)
    (hspan : ∀ T ∈ G.spanningTreeSets, e.1 ∈ T)
    (hcut : ∀ F ∈ G.twoForestSets, e.1 ∉ F → G.twoForestCutFlow F P = 0) :
    IsMassMomentumSpanning G P m (E(G) \ {e.1}) ∧ G.IsBridge e.1 := by
  classical
  obtain ⟨T₀, hT₀⟩ := hG.exists_isSpanningTree
  let T : Set β := E(T₀)
  have hT : T ∈ G.spanningTreeSets := mem_spanningTreeSets_of_isSpanningTree hT₀
  have heT : e.1 ∈ T := hspan T hT
  let F : Set β := T \ {e.1}
  have hF : F ∈ G.twoForestSets :=
    (hG.mem_twoForestSets_iff_exists_sdiff_singleton).mpr ⟨T, hT, e.1, heT, rfl⟩
  have heF : e.1 ∉ F := fun h ↦ h.2 rfl
  have hFfor : (G.restrict F).IsForest := (Graph.mem_twoForestSets_iff.mp hF).2.1
  have hcutF : G.twoForestCutFlow F P = 0 := hcut F hF heF
  let γ_set : Set β := E(G) \ {e.1}
  have hFsub : F ⊆ γ_set := fun f hf ↦ ⟨hT.1 hf.1, hf.2⟩
  have h_edge_reach : ∀ f ∈ γ_set, ∀ x y : α, G.IsLink f x y → (G.restrict F).Reachable x y := by
    intro f hf x y hf_link
    by_cases hfF : f ∈ F
    · exact Graph.IsLink.reachable (⟨hfF, hf_link⟩ : (G.restrict F).IsLink f x y)
    · by_contra hnr
      have hT'for : (G.restrict (insert f F)).IsForest :=
        (hFfor.isForest_restrict_insert_iff_not_reachable hf_link hfF).mpr hnr
      have hT'sub : insert f F ⊆ E(G) := insert_subset hf.1 (hFsub.trans sdiff_subset)
      have hT'edge : E(G.restrict (insert f F)) = insert f F := by
        rw [Graph.edgeSet_restrict, inter_eq_right.mpr hT'sub]
      have hT_card : T.ncard + 1 = V(G).ncard :=
        (G.mem_spanningTreeSets_iff_connected_and_ncard.mp hT).2.2
      have hTF : insert e.1 F = T := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_self.mpr heT]
      have hT'card : (insert f F).ncard = T.ncard := by
        have hFfin : F.Finite := (Set.toFinite E(G)).subset (hFsub.trans sdiff_subset)
        rw [← hTF, Set.ncard_insert_of_notMem heF hFfin,
          Set.ncard_insert_of_notMem hfF hFfin]
      have hcnt : (G.restrict (insert f F)).componentCount = 1 := by
        have _ : Finite V(G.restrict (insert f F)) := by simpa using ‹Finite V(G)›
        have hV := hT'for.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
        rw [Graph.vertexSet_restrict, hT'edge] at hV
        omega
      have hT'conn : (G.restrict (insert f F)).Connected :=
        Graph.componentCount_eq_one_iff.mp hcnt
      have hT'mem : insert f F ∈ G.spanningTreeSets :=
        G.mem_spanningTreeSets_iff_connected_and_ncard.mpr
          ⟨hT'sub, hT'conn, by rw [hT'card, hT_card]⟩
      rcases hspan _ hT'mem with hfe | h_in_F
      · exact hf.2 hfe.symm
      · exact heF h_in_F
  have hreach_iff : ∀ x y : α,
      (G.restrict γ_set).Reachable x y ↔ (G.restrict F).Reachable x y := by
    intro x y
    refine ⟨fun h ↦ ?_, fun h ↦ h.mono (G.restrict_mono_right hFsub)⟩
    have hxF : x ∈ V(G.restrict F) := by simpa using h.left_mem
    obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp h
    clear h
    have hlift : ∀ {u v}, (G.restrict γ_set).Walk u v → u ∈ V(G.restrict F) →
        (G.restrict F).Reachable u v := by
      intro u v w
      induction w with
      | nil => intro hu; exact Graph.Reachable.refl hu
      | @cons u v z f hlink _ ih =>
        intro _
        exact (h_edge_reach f hlink.1 u v hlink.2).trans
          (ih (by simpa using hlink.2.right_mem))
    exact hlift w hxF
  have hmms : IsMassMomentumSpanning G P m γ_set := by
    rw [isMassMomentumSpanning_iff]
    refine ⟨sdiff_subset, fun f hf hm ↦ ⟨hf, fun hfe ↦ hm (hfe ▸ hme)⟩, fun K ↦ ?_⟩
    obtain ⟨v₀, hv₀K⟩ := K.property.nonempty
    have hv₀γ : v₀ ∈ V(G.restrict γ_set) := K.property.le.vertexSet_mono hv₀K
    have hv₀F : v₀ ∈ V(G.restrict F) := by simpa using hv₀γ
    let C : (G.restrict F).ConnectedComponent := (G.restrict F).connectedComponentOf v₀ hv₀F
    have hV_eq : V(K.1) = V(C.1) := by
      ext v
      rw [K.eq_connectedComponentOf hv₀K,
        (G.restrict γ_set).mem_vertexSet_connectedComponentOf_iff hv₀γ, hreach_iff,
        ← (G.restrict F).mem_vertexSet_connectedComponentOf_iff hv₀F]
    rw [hV_eq, ← norm_eq_zero]
    rw [← Graph.norm_twoForestCutFlow_eq_of_mem_component hF hP C, hcutF, norm_zero]
  have hdel_eq : G.restrict γ_set = G.deleteEdges {e.1} := by
    refine Graph.ext (by simp) fun f x y ↦ ?_
    simp only [Graph.restrict_isLink, Graph.deleteEdges_isLink, mem_sdiff, mem_singleton_iff,
      γ_set]
    exact ⟨fun ⟨⟨_, hfe⟩, hlink⟩ ↦ ⟨hlink, hfe⟩,
      fun ⟨hlink, hfe⟩ ↦ ⟨⟨hlink.edge_mem, hfe⟩, hlink⟩⟩
  have hF_eq_del : (G.restrict T).deleteEdges {e.1} = G.restrict F := by
    refine Graph.ext (by simp) fun f x y ↦ ?_
    simp only [Graph.deleteEdges_isLink, Graph.restrict_isLink, mem_singleton_iff, mem_sdiff, F]
    tauto
  obtain ⟨x, y, he_link⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
  have hT_br : (G.restrict T).IsBridge e.1 :=
    hT.2.isTree.isForest.isBridge (by rw [Graph.edgeSet_restrict]; exact ⟨e.2, heT⟩)
  have hnr_F : ¬ (G.restrict F).Reachable x y := by
    rw [← hF_eq_del]
    exact hT_br.not_reachable_deleteEdges ⟨heT, he_link⟩
  have hbr : G.IsBridge e.1 := by
    rw [he_link.isBridge_iff_not_reachable_deleteEdges, ← hdel_eq, hreach_iff]
    exact hnr_F
  exact ⟨hmms, hbr⟩

private lemma contradiction_of_isMassMomentumSpanning_sdiff {α β : Type*} {G : Graph α β}
    [Fintype E(G)] {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)} {m ν : β → ℝ}
    {νE : E(G) → ℝ} (hνE : ∀ f, νE f = ν f.1) (hν : ∀ f, 0 < νE f)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G))))
    {e : E(G)} (hmms : IsMassMomentumSpanning G P m (E(G) \ {e.1}))
    (hloop : (D : ℝ) * (loopCount G (E(G) \ {e.1}) : ℝ) / 2 =
      (D : ℝ) * (G.cyclomaticNumber : ℝ) / 2) : False := by
  classical
  have hcard_pos : 1 ≤ Fintype.card E(G) := Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨e⟩)
  rcases eq_or_lt_of_le hcard_pos with hcard1 | hcard2
  · have _ : Subsingleton E(G) := Fintype.card_le_one_iff_subsingleton.mp hcard1.symm.le
    have hempty : E(G) \ {e.1} = ∅ := by
      ext f; simp only [mem_sdiff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and,
        not_not]
      intro hf; exact congr_arg Subtype.val (Subsingleton.elim (⟨f, hf⟩ : E(G)) e)
    rw [hempty] at hmms
    exact hne hmms
  · let γ : Finset E(G) := Finset.univ.erase e
    have hγ_ne : γ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
      omega
    have hγ_ne_univ : γ ≠ Finset.univ := fun h ↦ by
      have heγ : e ∈ γ := h ▸ Finset.mem_univ e
      exact Finset.notMem_erase e Finset.univ heγ
    have hγ_img : Subtype.val '' (γ : Set E(G)) = E(G) \ {e.1} := by
      ext f
      simp only [mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true,
        mem_sdiff, mem_singleton_iff, γ]
      refine ⟨fun ⟨g, hg, hgf⟩ ↦ ⟨hgf ▸ g.2, fun h ↦ hg (Subtype.ext (hgf.trans h))⟩,
        fun ⟨hfG, hfe⟩ ↦ ⟨⟨f, hfG⟩, fun h ↦ hfe (congr_arg Subtype.val h), rfl⟩⟩
    have hω_pos : 0 < genDeg G D ν P m (E(G) \ {e.1}) := by
      rw [← hγ_img]; exact hω γ hγ_ne hγ_ne_univ
    obtain ⟨g, hg⟩ := hγ_ne
    have hγset_ne : (E(G) \ {e.1}).Nonempty := ⟨g.1, hγ_img ▸ Set.mem_image_of_mem Subtype.val hg⟩
    have hsum_sdiff : ∑ᶠ f ∈ E(G) \ {e.1}, ν f = (∑ᶠ f ∈ E(G), ν f) - ν e.1 := by
      have hfin : (E(G) \ {e.1}).Finite := (Set.toFinite E(G)).sdiff
      have he_not : e.1 ∉ E(G) \ {e.1} := fun h ↦ h.2 rfl
      have hins : insert e.1 (E(G) \ {e.1}) = E(G) := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_self.mpr e.2]
      have hadd : ∑ᶠ f ∈ E(G), ν f = ν e.1 + ∑ᶠ f ∈ E(G) \ {e.1}, ν f := by
        conv_lhs => rw [← hins]
        rw [finsum_mem_insert ν he_not hfin]
      linarith
    have hdeg_eq : genDeg G D ν P m (E(G) \ {e.1}) = -νE e := by
      rw [genDeg_of_nonempty G D ν P m hγset_ne, inter_eq_left.mpr sdiff_subset, hsum_sdiff,
        hloop, (deltaMM_eq_one_iff G P m (E(G) \ {e.1})).mpr hmms, mul_one,
        superficialDeg_def, hνE e]
      ring
    linarith [hν e]

/-- Almost-everywhere strict positivity of every Euclidean propagator `D_e(k)` on loop momentum
space when `ν_e > 0`, `∅` is not mass-momentum spanning, and `ω(γ) > 0` for every nonempty proper
subgraph `γ ⊂ E(G)`. -/
theorem ae_propagator_pos_of_genDeg_pos {α β ι : Type*} {G : Graph α β}
    [Fintype V(G)] [Fintype E(G)] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1)
    {m : β → ℝ} {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1)
    {ν : β → ℝ} {νE : E(G) → ℝ} (hνE : ∀ e : E(G), νE e = ν e.1)
    (hν : ∀ e, 0 < νE e)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    ∀ᵐ k ∂(Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))),
      ∀ e : E(G), 0 < propagator M p mE e k := by
  classical
  rw [ae_all_iff]
  intro e
  by_cases hm : mE e = 0
  · by_cases hrow : (∃ ℓ₀ : ι, M e ℓ₀ ≠ 0) ∧ 1 ≤ D
    · obtain ⟨⟨ℓ₀, hM₀⟩, hD⟩ := hrow
      have hnull : (Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D))))
          {k | ∑ ℓ : ι, M e ℓ • k ℓ + p e = 0} = 0 :=
        measure_linear_hyperplane_eq_zero hD (fun ℓ ↦ M e ℓ) (p e) hM₀
      have hae : ∀ᵐ k ∂(Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))),
          ∑ ℓ : ι, M e ℓ • k ℓ + p e ≠ 0 := by
        rw [ae_iff]; simpa only [ne_eq, not_not] using hnull
      filter_upwards [hae] with k hk
      rw [propagator_apply, hm, zero_pow two_ne_zero, add_zero]
      exact sq_pos_of_pos (norm_pos_iff.mpr hk)
    · by_cases hpne : (∀ ℓ : ι, M e ℓ = 0) ∧ p e ≠ 0
      · refine Filter.Eventually.of_forall fun k ↦ ?_
        rw [propagator_apply]
        have hsum : ∑ ℓ : ι, M e ℓ • k ℓ = 0 :=
          Finset.sum_eq_zero fun ℓ _ ↦ by rw [hpne.1 ℓ, zero_smul]
        rw [hsum, zero_add, hm, zero_pow two_ne_zero, add_zero]
        exact sq_pos_of_pos (norm_pos_iff.mpr hpne.2)
      · exfalso
        have hme_val : m e.1 = 0 := by rw [← hmE e, hm]
        rcases Nat.eq_zero_or_pos D with rfl | hD
        · have hmms : IsMassMomentumSpanning G P m (E(G) \ {e.1}) := by
            rw [isMassMomentumSpanning_iff]
            refine ⟨sdiff_subset, fun f hf hmf ↦ ⟨hf, fun hfe ↦ hmf (hfe ▸ hme_val)⟩, fun _ ↦ ?_⟩
            ext i; exact Fin.elim0 i
          exact contradiction_of_isMassMomentumSpanning_sdiff hνE hν hne hω hmms (by simp)
        · have hMe : ∀ ℓ : ι, M e ℓ = 0 := by
            intro ℓ; by_contra hneℓ; exact hrow ⟨⟨ℓ, hneℓ⟩, hD⟩
          have hpe : p e = 0 := by
            by_contra hnep; exact hpne ⟨hMe, hnep⟩
          have hspan := mem_of_mem_spanningTreeSets_of_row_zero hG hM hMe
          have hcut := twoForestCutFlow_eq_zero_of_notMem hG hM hP hp hm hMe hpe hspan
          obtain ⟨hmms, hbr⟩ := isMassMomentumSpanning_and_isBridge_of_row_zero
            hG hP hme_val hspan hcut
          have hdel_eq : G.restrict (E(G) \ {e.1}) = G.deleteEdges {e.1} := by
            refine Graph.ext (by simp) fun f x y ↦ ?_
            simp only [Graph.restrict_isLink, Graph.deleteEdges_isLink, mem_sdiff,
              mem_singleton_iff]
            exact ⟨fun ⟨⟨_, hfe⟩, hlink⟩ ↦ ⟨hlink, hfe⟩,
              fun ⟨hlink, hfe⟩ ↦ ⟨⟨hlink.edge_mem, hfe⟩, hlink⟩⟩
          have hloop_eq : loopCount G (E(G) \ {e.1}) = G.cyclomaticNumber := by
            rw [loopCount_def, hdel_eq]; exact hbr.cyclomaticNumber_deleteEdges
          exact contradiction_of_isMassMomentumSpanning_sdiff hνE hν hne hω hmms
            (by rw [hloop_eq])
  · exact Filter.Eventually.of_forall (propagator_pos_of_mass_ne_zero M p hm)

end PropagatorPositivity

end Papers.arxiv_2504_09613
