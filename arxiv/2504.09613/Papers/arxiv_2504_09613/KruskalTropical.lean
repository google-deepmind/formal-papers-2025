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

public import Papers.arxiv_2504_09613.TropicalSectors
public import PaperLib.Combinatorics.Graph.Kruskal
public import PaperLib.Combinatorics.Graph.Symanzik

/-!
# Algorithmic Tropical Outputs and Kruskal–Symanzik Equivalence

Formalizes the algorithmic outputs `U^tr_alg` and `V^tr_alg` of Step 1 (`Sec 2.3`,
`feynsamp.tex:152-168`) and proves their exact equivalence with the tropicalized first and second
Symanzik polynomials (`feynsamp.tex:152, 211-230, 370-374`) via Kruskal's greedy algorithm on
`Graph.cycleMatroid` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2504.09613».tropAlgU`, `Papers.«arxiv-2504.09613».tropAlgV`,
  `Papers.«arxiv-2504.09613».exists_transition_of_isMassMomentumSpanning`,
  `Papers.«arxiv-2504.09613».tropAlgV_eq_of_transition`.
- `Papers.«arxiv-2504.09613».tropFirstSymanzikPoly`,
  `Papers.«arxiv-2504.09613».tropSecondSymanzikPoly`, `Papers.«arxiv-2504.09613».tropV`.
- `Papers.«arxiv-2504.09613».loopCount_remEdgeSet_lt_iff_notMem_kruskalFinset`,
  `Papers.«arxiv-2504.09613».tropAlgU_eq_finprod_sdiff_kruskalFinset`,
  `Papers.«arxiv-2504.09613».tropAlgU_eq_sup_spanningTrees`,
  `Papers.«arxiv-2504.09613».tropAlgU_eq_tropFirstSymanzikPoly`,
  `Papers.«arxiv-2504.09613».tropAlgU_mul_tropAlgV_eq_max`,
  `Papers.«arxiv-2504.09613».tropV_eq_tropAlgV`.

## Source correspondence

- Section 2.3 (`feynsamp.tex:152-166`) and Section 2.4 (`feynsamp.tex:211-230`): algorithmic
  products `U^tr` and transition scale `V^tr` along edge removal orderings, equated with the
  tropical Symanzik polynomials `U^tr` and `V^tr = F^tr / U^tr`.
-/

public section

namespace Papers.arxiv_2504_09613

open Set
open scoped Graph

/-! ### Algorithmic Tropical Output and Kruskal / Two-Forest Equivalence -/

section AlgorithmicTropical

variable {α β : Type*} {G : Graph α β}

/-- Algorithmic tropical output `U^tr_alg` accumulated along edge removal order `π`. -/
noncomputable def tropAlgU (G : Graph α β) [Fintype E(G)] {n : ℕ}
    (π : Fin n ≃ E(G)) (x : β → ℝ) : ℝ :=
  ∏ i : Fin n with loopCount G (remEdgeSet π i.succ) < loopCount G (remEdgeSet π i.castSucc),
    x (π i).1

/-- Unfolding characterization of `tropAlgU`. -/
theorem tropAlgU_def (G : Graph α β) [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) (x : β → ℝ) :
    tropAlgU G π x = ∏ i : Fin n with
      loopCount G (remEdgeSet π i.succ) < loopCount G (remEdgeSet π i.castSucc), x (π i).1 := by
  rw [tropAlgU]

/-- Algorithmic tropical output `V^tr_alg`, returning `x (π i).1` at the unique transition step
where `deltaMM` drops from `1` to `0`, or `0` if no drop occurs. -/
noncomputable def tropAlgV (G : Graph α β) [Fintype E(G)] {D : ℕ}
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {n : ℕ}
    (π : Fin n ≃ E(G)) (x : β → ℝ) : ℝ := by
  classical
  exact if h : ∃ i : Fin n,
      deltaMM G P m (remEdgeSet π i.succ) < deltaMM G P m (remEdgeSet π i.castSucc) then
    x (π (Fin.find (fun i : Fin n ↦
      deltaMM G P m (remEdgeSet π i.succ) < deltaMM G P m (remEdgeSet π i.castSucc)) h)).1
  else 0

/-- Unfolding characterization of `tropAlgV`. -/
theorem tropAlgV_def (G : Graph α β) [Fintype E(G)] {D : ℕ}
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {n : ℕ} (π : Fin n ≃ E(G)) (x : β → ℝ) :
    tropAlgV G P m π x = @dite ℝ (∃ i : Fin n, deltaMM G P m (remEdgeSet π i.succ) <
        deltaMM G P m (remEdgeSet π i.castSucc)) (Classical.propDecidable _)
        (fun h ↦ x (π (@Fin.find n (fun i : Fin n ↦
          deltaMM G P m (remEdgeSet π i.succ) < deltaMM G P m (remEdgeSet π i.castSucc))
          (Classical.decPred _) h)).1) (fun _ ↦ 0) := by
  classical rw [tropAlgV]; congr 1

private theorem deltaMM_drop_iff {D : ℕ} (G : Graph α β) [Fintype E(G)]
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {n : ℕ} (π : Fin n ≃ E(G)) (i : Fin n) :
    deltaMM G P m (remEdgeSet π i.succ) < deltaMM G P m (remEdgeSet π i.castSucc) ↔
      IsMassMomentumSpanning G P m (remEdgeSet π i.castSucc) ∧
        ¬ IsMassMomentumSpanning G P m (remEdgeSet π i.succ) := by
  rw [deltaMM_def, deltaMM_def]; split_ifs <;> simp_all

/-- Existence of a unique mass-momentum transition step `i₀` along any edge ordering `π` when
`G` is connected, external momenta are conserved, and `∅` is not mass-momentum spanning. -/
theorem exists_transition_of_isMassMomentumSpanning [Fintype E(G)] {D : ℕ}
    (hG : G.Connected) {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    (m : β → ℝ) (hne : ¬ IsMassMomentumSpanning G P m ∅) {n : ℕ} (π : Fin n ≃ E(G)) :
    ∃ i₀ : Fin n, IsMassMomentumSpanning G P m (remEdgeSet π i₀.castSucc) ∧
        ¬ IsMassMomentumSpanning G P m (remEdgeSet π i₀.succ) := by
  classical
  have hex : ∃ k : Fin (n + 1), ¬ IsMassMomentumSpanning G P m (remEdgeSet π k) :=
    ⟨Fin.last n, by rwa [remEdgeSet_last]⟩
  let k₀ := Fin.find (fun k : Fin (n + 1) ↦ ¬ IsMassMomentumSpanning G P m (remEdgeSet π k)) hex
  have hk₀_pos : 0 < k₀ := Fin.pos_iff_ne_zero.mpr fun h0 ↦ by
    have hs := Fin.find_spec hex; change ¬ IsMassMomentumSpanning G P m (remEdgeSet π k₀) at hs
    rw [h0, remEdgeSet_zero] at hs; exact hs (isMassMomentumSpanning_edgeSet hG hP m)
  obtain ⟨i₀, hi₀⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hk₀_pos.ne')
  have hi₀_lt : i₀ < n := by have := k₀.isLt; omega
  refine ⟨⟨i₀, hi₀_lt⟩, not_not.mp fun hfail ↦ ?_,
    by rw [show (⟨i₀, hi₀_lt⟩ : Fin n).succ = k₀ from Fin.ext hi₀.symm]; exact Fin.find_spec hex⟩
  have hle : k₀.val ≤ i₀ := Fin.find_le (i := ⟨i₀, by omega⟩) hfail; omega

/-- At the transition step `i₀` where `remEdgeSet π` ceases to be mass-momentum spanning, `i₀` is
the unique transition index and `tropAlgV G P m π x = x (π i₀).1`. -/
theorem tropAlgV_eq_of_transition [Finite V(G)] [Fintype E(G)] {D : ℕ}
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {n : ℕ} (π : Fin n ≃ E(G)) (x : β → ℝ)
    {i₀ : Fin n} (h₁ : IsMassMomentumSpanning G P m (remEdgeSet π i₀.castSucc))
    (h₀ : ¬ IsMassMomentumSpanning G P m (remEdgeSet π i₀.succ)) :
    tropAlgV G P m π x = x (π i₀).1 := by
  classical
  have huniq : ∀ j : Fin n,
      deltaMM G P m (remEdgeSet π j.succ) < deltaMM G P m (remEdgeSet π j.castSucc) →
        j = i₀ := fun j hj ↦ by
    obtain ⟨hj1, hj0⟩ := (deltaMM_drop_iff G P m π j).mp hj
    rcases lt_trichotomy j i₀ with hlt | rfl | hgt
    · exact absurd (h₁.mono (remEdgeSet_anti π (Fin.succ_le_castSucc_iff.mpr hlt))
        (remEdgeSet_subset_edgeSet π j.succ)) hj0
    · rfl
    · exact absurd (hj1.mono (remEdgeSet_anti π (Fin.succ_le_castSucc_iff.mpr hgt))
        (remEdgeSet_subset_edgeSet π i₀.succ)) h₀
  have hex : ∃ i : Fin n,
      deltaMM G P m (remEdgeSet π i.succ) < deltaMM G P m (remEdgeSet π i.castSucc) :=
    ⟨i₀, (deltaMM_drop_iff G P m π i₀).mpr ⟨h₁, h₀⟩⟩
  rw [tropAlgV_def]
  exact (@dite_eq_iff ℝ _ (Classical.propDecidable _) _ _ _).mpr
    (Or.inl ⟨hex, by rw [huniq _ (Fin.find_spec hex)]⟩)

/-- Tropical first Symanzik polynomial `U^tr(x) = sup_{T ∈ T(G)} ∏_{e ∈ E(G) \ T} x_e`. -/
noncomputable def tropFirstSymanzikPoly (G : Graph α β) (x : β → ℝ) : ℝ :=
  sSup ((fun T : Set β ↦ ∏ᶠ e ∈ E(G) \ T, x e) '' G.spanningTreeSets)

/-- Unfolding characterization of `tropFirstSymanzikPoly`. -/
theorem tropFirstSymanzikPoly_def (G : Graph α β) (x : β → ℝ) : tropFirstSymanzikPoly G x =
    sSup ((fun T : Set β ↦ ∏ᶠ e ∈ E(G) \ T, x e) '' G.spanningTreeSets) := by
  rw [tropFirstSymanzikPoly]

/-- Tropical second Symanzik polynomial `F^tr(x)` taking the supremum over nonzero-flow
spanning 2-forest monomials and massive spanning-tree monomials. -/
noncomputable def tropSecondSymanzikPoly (G : Graph α β) (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (x : β → ℝ) : ℝ :=
  sSup (((fun F : Set β ↦ ∏ᶠ e ∈ E(G) \ F, x e) ''
      {F ∈ G.twoForestSets | ‖G.twoForestCutFlow F P‖ ≠ 0}) ∪
    {r : ℝ | ∃ T ∈ G.spanningTreeSets, ∃ e ∈ E(G), m e ≠ 0 ∧
      r = (∏ᶠ f ∈ E(G) \ T, x f) * x e})

/-- Unfolding characterization of `tropSecondSymanzikPoly`. -/
theorem tropSecondSymanzikPoly_def (G : Graph α β) (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (x : β → ℝ) :
    tropSecondSymanzikPoly G D P m x =
      sSup (((fun F : Set β ↦ ∏ᶠ e ∈ E(G) \ F, x e) ''
          {F ∈ G.twoForestSets | ‖G.twoForestCutFlow F P‖ ≠ 0}) ∪
        {r : ℝ | ∃ T ∈ G.spanningTreeSets, ∃ e ∈ E(G), m e ≠ 0 ∧
          r = (∏ᶠ f ∈ E(G) \ T, x f) * x e}) := by rw [tropSecondSymanzikPoly]

/-- Tropical quotient `V^tr(x) = F^tr(x) / U^tr(x)`. -/
noncomputable def tropV (G : Graph α β) (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (x : β → ℝ) : ℝ :=
  tropSecondSymanzikPoly G D P m x / tropFirstSymanzikPoly G x

/-- Unfolding characterization of `tropV`. -/
theorem tropV_def (G : Graph α β) (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (x : β → ℝ) :
    tropV G D P m x = tropSecondSymanzikPoly G D P m x / tropFirstSymanzikPoly G x := by rw [tropV]

private theorem mem_kruskalChain_iff_of_ge {n : ℕ} (σ : Fin n ≃ E(G)) (k : Fin n)
    (m : Fin (n + 1)) :
    σ k ∈ G.kruskalChain σ m ↔ k.succ ≤ m ∧ σ k ∈ G.kruskalChain σ k.succ := by
  classical
  induction m using Fin.induction with
  | zero =>
    simp only [Graph.kruskalChain_zero, Finset.notMem_empty, false_iff, not_and]
    exact fun h ↦ absurd (Fin.val_le_of_le h) (by simp)
  | succ j ih =>
    rcases eq_or_ne j k with rfl | hne
    · simp only [le_refl, true_and]
    · have hneσ : σ k ≠ σ j := fun h ↦ hne (σ.injective h).symm
      have hiff : (k.succ ≤ j.castSucc ↔ k.succ ≤ j.succ) := by
        change k.1 + 1 ≤ j.1 ↔ k.1 + 1 ≤ j.1 + 1; have : j.1 ≠ k.1 := Fin.val_ne_of_ne hne; omega
      by_cases hF : (G.restrict (insert (σ j).1
          (Subtype.val '' (G.kruskalChain σ j.castSucc : Set E(G))))).IsForest
      · rw [G.kruskalChain_succ_of_isForest hF, Finset.mem_insert, or_iff_right hneσ, ih,
          and_congr_left fun _ ↦ hiff]
      · rw [G.kruskalChain_succ_of_not_isForest hF, ih, and_congr_left fun _ ↦ hiff]

private theorem mem_kruskalFinset_iff_mem_kruskalChain_succ {n : ℕ} (σ : Fin n ≃ E(G))
    (k : Fin n) : σ k ∈ G.kruskalFinset σ ↔ σ k ∈ G.kruskalChain σ k.succ := by
  rw [Graph.kruskalFinset_def, mem_kruskalChain_iff_of_ge σ k (Fin.last n),
    and_iff_right (Fin.le_last _)]

private theorem remEdgeSet_succ_eq_filter_take_rev [Fintype E(G)] {n : ℕ}
    (π : Fin n ≃ E(G)) (i : Fin n) :
    remEdgeSet π i.succ = {e ∈ E(G) |
      e ∈ (List.ofFn fun j : Fin n ↦ ((Fin.revPerm.trans π) j).1).take i.rev.val} := by
  ext b; simp only [remEdgeSet_def, Set.mem_image, Finset.mem_coe, mem_remSubgraph_iff,
    Fin.val_succ, Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.length_ofFn, Fin.val_rev,
    lt_min_iff, List.getElem_ofFn, Equiv.trans_apply, Fin.revPerm_apply]
  refine ⟨fun ⟨e, he, hbe⟩ ↦ ?_,
    fun ⟨_, j, ⟨_, hj⟩, hbj⟩ ↦ ⟨π (⟨j, hj⟩ : Fin n).rev, ?_, hbj⟩⟩
  · have h1 := (π.symm e).isLt; have h2 := i.isLt
    exact hbe ▸ ⟨e.2, (π.symm e).rev.val, ⟨by simp [Fin.val_rev]; omega, by simp; omega⟩,
      by simp [show (⟨n - ((π.symm e).val + 1), by omega⟩ : Fin n) = (π.symm e).rev from
        Fin.ext (by simp [Fin.val_rev])]⟩
  · rw [Equiv.symm_apply_apply, Fin.val_rev]; dsimp; omega

private theorem restrict_restrict_of_subset {K S : Set β} (hKS : K ⊆ S) :
    (G.restrict S).restrict K = G.restrict K :=
  Graph.ext (by simp) fun _ _ _ ↦ by
    simp only [Graph.restrict_isLink]
    exact ⟨fun ⟨h, _, hG⟩ ↦ ⟨h, hG⟩, fun ⟨h, hG⟩ ↦ ⟨h, hKS h, hG⟩⟩

private theorem reachable_kruskalChain_rev_iff_remEdgeSet [Fintype E(G)] {n : ℕ}
    (π : Fin n ≃ E(G)) (i : Fin n) (u w : α) :
    (G.restrict (Subtype.val ''
      (G.kruskalChain (Fin.revPerm.trans π) i.rev.castSucc : Set E(G)))).Reachable u w ↔
      (G.restrict (remEdgeSet π i.succ)).Reachable u w := by
  let π_rev := Fin.revPerm.trans π
  let K : Set β := Subtype.val '' (G.kruskalChain π_rev i.rev.castSucc : Set E(G))
  let H : Graph α β := G.restrict (remEdgeSet π i.succ)
  have hKeq : K = G.scanSafeEdges ∅ ((List.ofFn fun j : Fin n ↦ (π_rev j).1).take i.rev.val) :=
    by simpa only [Fin.val_castSucc] using
      (G.scanSafeEdges_empty_take_ofFn_eq_image_kruskalChain π_rev i.rev.castSucc).symm
  have h0F : (G.restrict (∅ : Set β)).IsForest :=
    (show G.restrict (∅ : Set β) = Graph.noEdge V(G) β by ext <;> simp) ▸
      Graph.isForest_noEdge V(G)
  have hEH : E(H) = remEdgeSet π i.succ := by
    rw [Graph.edgeSet_restrict, inter_eq_right.mpr (remEdgeSet_subset_edgeSet π i.succ)]
  have hmaxH : Maximal (fun B ↦ B ⊆ E(H) ∧ (H.restrict B).IsForest) K := by
    rw [show (fun B ↦ B ⊆ E(H) ∧ (H.restrict B).IsForest) = (fun B ↦ B ⊆ ∅ ∪ {e ∈ E(G) |
        e ∈ (List.ofFn fun j : Fin n ↦ (π_rev j).1).take i.rev.val} ∧
        (G.restrict B).IsForest) from by
      ext B; rw [empty_union, ← remEdgeSet_succ_eq_filter_take_rev π i, hEH]
      exact and_congr_right fun hB ↦ by rw [restrict_restrict_of_subset hB]]
    exact hKeq ▸ G.maximal_scanSafeEdges h0F _
  have hSF := (Graph.maximal_isForest_restrict_iff_isSpanningForest.mp hmaxH).2
  rw [restrict_restrict_of_subset (by simpa [hEH] using hmaxH.prop.1)] at hSF
  exact hSF.reachable_iff

/-- Kruskal step characterization: `loopCount` drops at step `i` along `π` iff `π i` is omitted
from Kruskal's spanning forest/tree for the reversed ordering `π_rev = Fin.revPerm.trans π`. -/
theorem loopCount_remEdgeSet_lt_iff_notMem_kruskalFinset [Finite V(G)] [Fintype E(G)] {n : ℕ}
    (π : Fin n ≃ E(G)) (i : Fin n) :
    loopCount G (remEdgeSet π i.succ) < loopCount G (remEdgeSet π i.castSucc) ↔
      π i ∉ G.kruskalFinset (Fin.revPerm.trans π) := by
  let π_rev := Fin.revPerm.trans π; let H' := G.restrict (remEdgeSet π i.castSucc)
  have _ : Finite V(H') := by simpa [H'] using ‹Finite V(G)›
  have _ : Finite E(H') := ((Set.toFinite E(G)).subset (by simp [H'])).to_subtype
  have hei : (π i).1 ∈ E(H') := by
    rw [Graph.edgeSet_restrict, inter_eq_right.mpr (remEdgeSet_subset_edgeSet π i.castSucc),
      remEdgeSet_def]
    exact ⟨π i, Finset.mem_coe.mpr ((mem_remSubgraph_iff π i.castSucc (π i)).mpr (by simp)), rfl⟩
  obtain ⟨u, w, he⟩ := G.exists_isLink_of_mem_edgeSet (π i).2
  have he' : H'.IsLink (π i).1 u w := (G.restrict_isLink ..).mpr ⟨by simpa [H'] using hei.2, he⟩
  have hdel : H'.deleteEdges {(π i).1} = G.restrict (remEdgeSet π i.succ) :=
    Graph.ext (by simp [H']) fun _ _ _ ↦ by
      simp only [Graph.deleteEdges_isLink, Graph.restrict_isLink, H', remEdgeSet_succ,
        mem_sdiff, mem_singleton_iff]; tauto
  have hpi : π_rev i.rev = π i := by simp [π_rev, Equiv.trans_apply, Fin.revPerm_apply]
  have hbr : H'.IsBridge (π i).1 ↔ π i ∈ G.kruskalFinset π_rev := by
    rw [he'.isBridge_iff_not_reachable_deleteEdges, hdel,
      ← reachable_kruskalChain_rev_iff_remEdgeSet π i u w, ← hpi,
      ← G.mem_kruskalChain_succ_iff_not_reachable π_rev i.rev (hpi.symm ▸ he),
      mem_kruskalFinset_iff_mem_kruskalChain_succ]
  have hlt : loopCount G (remEdgeSet π i.succ) < loopCount G (remEdgeSet π i.castSucc) ↔
      ¬ H'.IsBridge (π i).1 := by
    rw [loopCount_def, loopCount_def, ← hdel]
    refine ⟨fun hlt hb ↦ lt_irrefl _ (hb.cyclomaticNumber_deleteEdges ▸ hlt), fun hnb ↦ ?_⟩
    rw [← H'.cyclomaticNumber_deleteEdges_add_one_of_not_isBridge hei hnb]; omega
  exact hlt.trans hbr.not

private lemma finprod_sdiff_image_eq_prod_sdiff [Fintype E(G)] [DecidableEq E(G)]
    (S : Finset E(G)) (x : β → ℝ) :
    ∏ᶠ e ∈ E(G) \ (Subtype.val '' (S : Set E(G))), x e = ∏ e ∈ Finset.univ \ S, x e.1 := by
  have hfin : (E(G) \ (Subtype.val '' (S : Set E(G)))).Finite := (Set.toFinite E(G)).sdiff
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin]
  refine Finset.prod_bij (fun b hb ↦ ⟨b, (hfin.mem_toFinset.mp hb).1⟩)
    (fun b hb ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦
      (hfin.mem_toFinset.mp hb).2 ⟨_, Finset.mem_coe.mpr hm, rfl⟩⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun e he ↦ ⟨e.1, hfin.mem_toFinset.mpr
      ⟨e.2, fun ⟨e', he', heq⟩ ↦ (Finset.mem_sdiff.mp he).2 ((Subtype.ext heq) ▸ he')⟩,
      Subtype.eta e _⟩) (fun _ _ ↦ rfl)

/-- Product representation of `tropAlgU` as the co-tree monomial `∏_{e ∈ E(G) \ T_K} x_e` for
the Kruskal spanning tree/forest `T_K` along `π_rev`. -/
theorem tropAlgU_eq_finprod_sdiff_kruskalFinset [Finite V(G)] [Fintype E(G)] {n : ℕ}
    (π : Fin n ≃ E(G)) (x : β → ℝ) :
    tropAlgU G π x =
      ∏ᶠ e ∈ E(G) \ Subtype.val '' (G.kruskalFinset (Fin.revPerm.trans π) : Set E(G)), x e := by
  classical
  rw [tropAlgU_def, finprod_sdiff_image_eq_prod_sdiff]
  refine Finset.prod_bij (fun i _ ↦ π i) (fun i hi ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (loopCount_remEdgeSet_lt_iff_notMem_kruskalFinset π i).mp (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ π.injective h) (fun e he ↦ ⟨π.symm e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (loopCount_remEdgeSet_lt_iff_notMem_kruskalFinset π (π.symm e)).mpr
        (by simpa using (Finset.mem_sdiff.mp he).2)⟩, π.apply_symm_apply e⟩) (fun _ _ ↦ rfl)

/-- **Kruskal–Tropical Equivalence (`tropAlgU = U^tr`)**: when `G` is finite connected and `x` is
positive and antitone along `π`, `tropAlgU G π x` equals the maximum of `∏_{e ∈ E(G) \ T} x_e`
over all spanning trees `T ∈ G.spanningTreeSets`. -/
theorem tropAlgU_eq_sup_spanningTrees [Finite V(G)] [Fintype E(G)] (hG : G.Connected) {n : ℕ}
    (π : Fin n ≃ E(G)) {x : β → ℝ} (hxpos : ∀ e ∈ E(G), 0 < x e)
    (hxant : ∀ i j : Fin n, i ≤ j → x (π j).1 ≤ x (π i).1) :
    tropAlgU G π x = G.finite_spanningTreeSets.toFinset.sup'
        (by rw [← Finset.card_pos, ← Set.ncard_eq_toFinset_card _ G.finite_spanningTreeSets,
              ← Graph.spanningTreeCount_def]; exact hG.spanningTreeCount_pos)
        (fun T ↦ ∏ᶠ e ∈ E(G) \ T, x e) := by
  classical
  let π_rev := Fin.revPerm.trans π; let K_fin := G.kruskalFinset π_rev
  have hTK : (Subtype.val '' (K_fin : Set E(G))) ∈ G.spanningTreeSets :=
    ⟨Subtype.coe_image_subset E(G) _, hG.isSpanningTree_restrict_kruskalFinset π_rev⟩
  refine le_antisymm ((Finset.le_sup' (fun T ↦ ∏ᶠ e ∈ E(G) \ T, x e)
      (G.finite_spanningTreeSets.mem_toFinset.mpr hTK)).trans'
      (tropAlgU_eq_finprod_sdiff_kruskalFinset π x).le) (Finset.sup'_le _ _ fun T hT ↦ ?_)
  have hT_mem := G.finite_spanningTreeSets.mem_toFinset.mp hT
  let T_fin : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ e.1 ∈ T
  have hT_img : Subtype.val '' (T_fin : Set E(G)) = T := by
    ext b; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, T_fin]; exact ⟨fun ⟨_, he, hbe⟩ ↦ hbe ▸ he, fun hb ↦ ⟨⟨b, hT_mem.1 hb⟩, hb, rfl⟩⟩
  let w : β → ℝ := fun e ↦ if e ∈ E(G) then Real.log (x e) else 0
  have hw_mono : Monotone (fun i : Fin n ↦ w (π_rev i).1) := fun i j hij ↦ by
    simp only [w, (π_rev i).2, (π_rev j).2, ↓reduceIte]
    exact Real.log_le_log (hxpos _ (π _).2) (hxant j.rev i.rev (Fin.rev_le_rev.mpr hij))
  have hkruskal := hG.sum_kruskalFinset_le_sum_of_isSpanningTree hw_mono
    (by rw [hT_img]; exact hT_mem.2)
  have hlog (S : Finset E(G)) : ∑ e ∈ S, w e.1 = ∑ e ∈ S, Real.log (x e.1) :=
    Finset.sum_congr rfl fun e _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd e.2 h
  rw [hlog, hlog] at hkruskal
  have hexp := Real.exp_le_exp.mpr hkruskal
  have hprod (S : Finset E(G)) : ∏ e ∈ S, Real.exp (Real.log (x e.1)) = ∏ e ∈ S, x e.1 :=
    Finset.prod_congr rfl fun e _ ↦ Real.exp_log (hxpos e.1 e.2)
  simp only [Real.exp_sum, hprod] at hexp
  have hpos_S (S : Finset E(G)) : 0 < ∏ e ∈ S, x e.1 := Finset.prod_pos fun e _ ↦ hxpos e.1 e.2
  rw [tropAlgU_eq_finprod_sdiff_kruskalFinset π x, ← hT_img,
    finprod_sdiff_image_eq_prod_sdiff, finprod_sdiff_image_eq_prod_sdiff]
  refine (mul_le_mul_iff_left₀ (hpos_S K_fin)).mp ?_
  calc (∏ e ∈ Finset.univ \ T_fin, x e.1) * (∏ e ∈ K_fin, x e.1)
    _ ≤ (∏ e ∈ Finset.univ \ T_fin, x e.1) * (∏ e ∈ T_fin, x e.1) :=
      mul_le_mul_of_nonneg_left hexp (hpos_S _).le
    _ = ∏ e : E(G), x e.1 := Finset.prod_sdiff (Finset.subset_univ T_fin)
    _ = (∏ e ∈ Finset.univ \ K_fin, x e.1) * (∏ e ∈ K_fin, x e.1) :=
      (Finset.prod_sdiff (Finset.subset_univ K_fin)).symm

/-- Under connectedness and positive antitone edge weights, `tropAlgU G π x` equals
`tropFirstSymanzikPoly G x`. -/
theorem tropAlgU_eq_tropFirstSymanzikPoly [Finite V(G)] [Fintype E(G)] (hG : G.Connected)
    {n : ℕ} (π : Fin n ≃ E(G)) {x : β → ℝ} (hxpos : ∀ e ∈ E(G), 0 < x e)
    (hxant : ∀ i j : Fin n, i ≤ j → x (π j).1 ≤ x (π i).1) :
    tropAlgU G π x = tropFirstSymanzikPoly G x := by
  rw [tropAlgU_eq_sup_spanningTrees hG π hxpos hxant, tropFirstSymanzikPoly_def,
    Finset.sup'_eq_csSup_image, Set.Finite.coe_toFinset]

private theorem tropAlgU_pos_of_pos [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G))
    {x : β → ℝ} (hxpos : ∀ e ∈ E(G), 0 < x e) : 0 < tropAlgU G π x := by
  rw [tropAlgU_def]; exact Finset.prod_pos fun i _ ↦ hxpos (π i).1 (π i).2

private lemma finsum_component_eq_sum_sub_components [Finite V(G)] {D : ℕ} {γ₁ γ₂ : Set β}
    (hreach : ∀ a b : α, (G.restrict γ₁).Reachable a b → (G.restrict γ₂).Reachable a b)
    (K : (G.restrict γ₂).ConnectedComponent) (P : α → EuclideanSpace ℝ (Fin D)) :
    ∑ᶠ v ∈ V(K.1), P v = ∑ᶠ C ∈ {C : (G.restrict γ₁).ConnectedComponent |
      V(C.1) ⊆ V(K.1)}, ∑ᶠ v ∈ V(C.1), P v := by
  classical
  let H₁ := G.restrict γ₁; let H₂ := G.restrict γ₂
  have _ : Finite V(H₁) := by simpa [H₁] using ‹Finite V(G)›
  let S : Set H₁.ConnectedComponent := {C | V(C.1) ⊆ V(K.1)}
  have hV_eq : V(K.1) = ⋃ C ∈ S, V(C.1) := by
    ext v; refine ⟨fun hvK ↦ ?_, fun hvU ↦ by
      obtain ⟨C, hCS, hvC⟩ := Set.mem_iUnion₂.mp hvU; exact hCS hvC⟩
    have hvH₁ : v ∈ V(H₁) := by simpa [H₁, H₂] using K.property.le.vertexSet_mono hvK
    refine Set.mem_biUnion (fun w hwC ↦ ?_) (H₁.mem_vertexSet_connectedComponentOf_self hvH₁)
    rw [K.eq_connectedComponentOf hvK, H₂.mem_vertexSet_connectedComponentOf_iff
      (by simpa [H₂, H₁] using hvH₁)]
    exact hreach v w ((H₁.mem_vertexSet_connectedComponentOf_iff hvH₁).mp hwC)
  conv_lhs =>
    rw [hV_eq, finsum_mem_biUnion (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (Graph.ConnectedComponent.eq_of_mem_of_mem h1 h2)) (Set.toFinite S)
      fun C _ ↦ (Set.toFinite V(G)).subset (by simpa [H₁] using C.property.le.vertexSet_mono)]

private theorem exists_cut_edge_of_twoForest [Finite V(G)] {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    {m : β → ℝ} {γ : Set β} (hγ : IsMassMomentumSpanning G P m γ)
    {F : Set β} (hF : F ∈ G.twoForestSets) (hflow : ‖G.twoForestCutFlow F P‖ ≠ 0) :
    ∃ e ∈ γ, e ∉ F ∧ ∃ a b : α, G.IsLink e a b ∧ ¬ (G.restrict F).Reachable a b := by
  classical
  let HF := G.restrict F; let Hγ := G.restrict γ
  obtain ⟨_, _, hunion, _, ⟨v₁, hv₁C₁⟩, _⟩ := Graph.exists_two_components_of_mem_twoForestSets hF
  let K₁ := HF.connectedComponentOf v₁ (by simpa [HF] using hunion ▸ Or.inl hv₁C₁)
  have hP_K₁ : ∑ᶠ v ∈ V(K₁.1), P v ≠ 0 := fun hz ↦
    hflow (by rw [Graph.norm_twoForestCutFlow_eq_of_mem_component hF hP K₁, hz, norm_zero])
  by_contra hnone; push Not at hnone
  have hwalk : ∀ {a z : α}, Hγ.Walk a z → a ∈ V(Hγ) → HF.Reachable a z := fun w ha ↦ by
    induction w with
    | nil => exact Graph.Reachable.refl (by simpa [HF, Hγ] using ha)
    | @cons u v z e hl _ ih =>
      have huv : HF.Reachable u v :=
        if heF : e ∈ F then Graph.IsLink.reachable ⟨heF, hl.2⟩ else hnone e hl.1 heF u v hl.2
      exact huv.trans (ih (by simpa [Hγ] using hl.2.right_mem))
  rw [finsum_component_eq_sum_sub_components
    (fun _ _ hr ↦ hr.elim fun w ↦ hwalk w hr.left_mem) K₁ P] at hP_K₁
  exact hP_K₁ (finsum_mem_eq_zero_of_forall_eq_zero fun C _ ↦
    ((isMassMomentumSpanning_iff ..).mp hγ).2.2 C)

private theorem insert_mem_spanningTreeSets_of_not_reachable [Finite V(G)] [Finite E(G)]
    {F : Set β} (hF : F ∈ G.twoForestSets) {e : β} (heG : e ∈ E(G)) (heF : e ∉ F)
    {a b : α} (hab : G.IsLink e a b) (hnr : ¬ (G.restrict F).Reachable a b) :
    insert e F ∈ G.spanningTreeSets := by
  obtain ⟨hFE, hFfor, hFcnt⟩ := Graph.mem_twoForestSets_iff.mp hF
  have hins_for : (G.restrict (insert e F)).IsForest := by_contra fun hnotF ↦
    hnr (hFfor.reachable_restrict_of_not_isForest_insert hab heF hnotF)
  have _ : Finite V(G.restrict F) := ‹Finite V(G)›
  have _ : Finite V(G.restrict (insert e F)) := ‹Finite V(G)›
  have hVF := hFfor.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  rw [Graph.vertexSet_restrict, Graph.edgeSet_restrict, inter_eq_right.mpr hFE, hFcnt] at hVF
  have hVins : V(G.restrict (insert e F)).ncard = E(G.restrict (insert e F)).ncard + 1 := by
    rw [Graph.vertexSet_restrict, Graph.edgeSet_restrict,
      inter_eq_right.mpr (Set.insert_subset_iff.mpr ⟨heG, hFE⟩),
      Set.ncard_insert_of_notMem heF ((Set.toFinite E(G)).subset hFE)]; omega
  exact ⟨Set.insert_subset_iff.mpr ⟨heG, hFE⟩, by
    rw [Graph.isSpanningTree_def]; exact ⟨G.restrict_isSpanningSubgraph _,
      Graph.isTree_iff_isForest_and_ncard_vertexSet_eq.mpr ⟨hins_for, hVins⟩⟩⟩

private theorem reachable_restrict_insert_dichotomy {γ : Set β} {e : β} {u w : α}
    (he : G.IsLink e u w) {x y : α} (hr : (G.restrict (insert e γ)).Reachable x y) :
    (G.restrict γ).Reachable x y ∨
      (((G.restrict γ).Reachable x u ∨ (G.restrict γ).Reachable x w) ∧
        ((G.restrict γ).Reachable y u ∨ (G.restrict γ).Reachable y w)) := by
  have hwalk : ∀ {a z : α}, (G.restrict (insert e γ)).Walk a z → a ∈ V(G.restrict γ) →
      (G.restrict γ).Reachable a z ∨
        (((G.restrict γ).Reachable a u ∨ (G.restrict γ).Reachable a w) ∧
          ((G.restrict γ).Reachable z u ∨ (G.restrict γ).Reachable z w)) := fun p haV ↦ by
    induction p with
    | nil => exact Or.inl (Graph.Reachable.refl haV)
    | @cons a b z f hf _ ih =>
      have hbV : b ∈ V(G.restrict γ) := by simpa using hf.2.right_mem
      rcases hf.1 with rfl | hfγ
      · rcases hf.2.eq_and_eq_or_eq_and_eq he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨Or.inl (Graph.Reachable.refl (by simpa using he.left_mem)),
            (ih hbV).elim (fun h ↦ Or.inr h.symm) fun h ↦ h.2⟩
        · exact Or.inr ⟨Or.inr (Graph.Reachable.refl (by simpa using he.right_mem)),
            (ih hbV).elim (fun h ↦ Or.inl h.symm) fun h ↦ h.2⟩
      · have hab : (G.restrict γ).Reachable a b := Graph.IsLink.reachable ⟨hfγ, hf.2⟩
        exact (ih hbV).elim (fun h ↦ Or.inl (hab.trans h)) fun ⟨hb, hy⟩ ↦
          Or.inr ⟨hb.elim (fun h ↦ Or.inl (hab.trans h)) (fun h ↦ Or.inr (hab.trans h)), hy⟩
  exact hr.elim fun p ↦ hwalk p (by simpa using hr.left_mem)

/-- Upper bound for the second Symanzik tropical equivalence: every 2-forest monomial with
nonzero cut-flow and every massive spanning-tree monomial is at most `tropAlgU * tropAlgV`. -/
theorem le_tropAlgU_mul_tropAlgV [Finite V(G)] [Fintype E(G)] (hG : G.Connected) {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ}
    (hne : ¬ IsMassMomentumSpanning G P m ∅) {n : ℕ} (π : Fin n ≃ E(G)) {x : β → ℝ}
    (hxpos : ∀ e ∈ E(G), 0 < x e) (hxant : ∀ i j : Fin n, i ≤ j → x (π j).1 ≤ x (π i).1)
    {r : ℝ}
    (hr : r ∈ ((fun F : Set β ↦ ∏ᶠ e ∈ E(G) \ F, x e) ''
        {F ∈ G.twoForestSets | ‖G.twoForestCutFlow F P‖ ≠ 0}) ∪
      {s : ℝ | ∃ T ∈ G.spanningTreeSets, ∃ e ∈ E(G), m e ≠ 0 ∧
        s = (∏ᶠ f ∈ E(G) \ T, x f) * x e}) :
    r ≤ tropAlgU G π x * tropAlgV G P m π x := by
  classical
  obtain ⟨i₀, hi₁, hi₀⟩ := exists_transition_of_isMassMomentumSpanning hG hP m hne π
  rw [tropAlgV_eq_of_transition P m π x hi₁ hi₀]
  have hTle (T) (hT : T ∈ G.spanningTreeSets) : ∏ᶠ e ∈ E(G) \ T, x e ≤ tropAlgU G π x := by
    rw [tropAlgU_eq_sup_spanningTrees hG π hxpos hxant]
    exact Finset.le_sup' (fun T ↦ ∏ᶠ e ∈ E(G) \ T, x e)
      (G.finite_spanningTreeSets.mem_toFinset.mpr hT)
  have hxe_le (e) (he : e ∈ remEdgeSet π i₀.castSucc) : x e ≤ x (π i₀).1 := by
    rw [remEdgeSet_def] at he; obtain ⟨f, hf, hfe⟩ := he
    rw [Finset.mem_coe, mem_remSubgraph_iff, Fin.val_castSucc] at hf
    simpa only [Equiv.apply_symm_apply, hfe] using hxant i₀ (π.symm f) hf
  rcases hr with ⟨F, ⟨hF, hflow⟩, rfl⟩ | ⟨T, hT, e, heG, hme, rfl⟩
  · obtain ⟨e₁, he₁_rem, he₁F, a, b, hab, hnr⟩ := exists_cut_edge_of_twoForest hP hi₁ hF hflow
    have he₁G : e₁ ∈ E(G) := remEdgeSet_subset_edgeSet π i₀.castSucc he₁_rem
    have hsplit : E(G) \ F = insert e₁ (E(G) \ insert e₁ F) := by
      ext f; by_cases hfe : f = e₁ <;> simp [hfe, he₁G, he₁F]
    have he₁_not : e₁ ∉ E(G) \ insert e₁ F := fun h ↦ h.2 (Or.inl rfl)
    dsimp only; rw [hsplit, finprod_mem_insert x he₁_not (Set.toFinite E(G)).sdiff, mul_comm]
    exact mul_le_mul (hTle _ (insert_mem_spanningTreeSets_of_not_reachable hF he₁G he₁F hab hnr))
      (hxe_le e₁ he₁_rem) (hxpos e₁ he₁G).le (tropAlgU_pos_of_pos π hxpos).le
  · exact mul_le_mul (hTle T hT)
      (hxe_le e (((isMassMomentumSpanning_iff G P m _).mp hi₁).2.1 e heG hme))
      (hxpos e heG).le (tropAlgU_pos_of_pos π hxpos).le

/-- Achievability for the second Symanzik tropical equivalence: `tropAlgU * tropAlgV` is
attained by either a massive Kruskal tree monomial or a nonzero-flow Kruskal 2-forest monomial. -/
theorem exists_twoForest_or_massive_eq_tropAlgU_mul_tropAlgV [Finite V(G)] [Fintype E(G)]
    (hG : G.Connected) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    {m : β → ℝ} (hne : ¬ IsMassMomentumSpanning G P m ∅) {n : ℕ} (π : Fin n ≃ E(G)) (x : β → ℝ) :
    ∃ r ∈ ((fun F : Set β ↦ ∏ᶠ e ∈ E(G) \ F, x e) ''
        {F ∈ G.twoForestSets | ‖G.twoForestCutFlow F P‖ ≠ 0}) ∪
      {s : ℝ | ∃ T ∈ G.spanningTreeSets, ∃ e ∈ E(G), m e ≠ 0 ∧
        s = (∏ᶠ f ∈ E(G) \ T, x f) * x e},
      r = tropAlgU G π x * tropAlgV G P m π x := by
  classical
  obtain ⟨i₀, hi₁, hi₀⟩ := exists_transition_of_isMassMomentumSpanning hG hP m hne π
  have hi₁' := (isMassMomentumSpanning_iff G P m (remEdgeSet π i₀.castSucc)).mp hi₁
  rw [tropAlgV_eq_of_transition P m π x hi₁ hi₀]
  let π_rev := Fin.revPerm.trans π; let K_fin := G.kruskalFinset π_rev
  let T_K : Set β := Subtype.val '' (K_fin : Set E(G))
  have hTK_mem : T_K ∈ G.spanningTreeSets :=
    ⟨Subtype.coe_image_subset E(G) _, hG.isSpanningTree_restrict_kruskalFinset π_rev⟩
  have hUeq := tropAlgU_eq_finprod_sdiff_kruskalFinset π x
  by_cases hm : m (π i₀).1 ≠ 0
  · exact ⟨_, Or.inr ⟨T_K, hTK_mem, (π i₀).1, (π i₀).2, hm, rfl⟩, by rw [hUeq]⟩
  · push Not at hm
    let H_cast := G.restrict (remEdgeSet π i₀.castSucc)
    let H_succ := G.restrict (remEdgeSet π i₀.succ)
    have hrem_ins : remEdgeSet π i₀.castSucc = insert (π i₀).1 (remEdgeSet π i₀.succ) := by
      have hmem : (π i₀).1 ∈ remEdgeSet π i₀.castSucc := by
        rw [remEdgeSet_def]
        exact ⟨π i₀, Finset.mem_coe.mpr ((mem_remSubgraph_iff π i₀.castSucc _).mpr (by simp)), rfl⟩
      rw [remEdgeSet_succ]; ext b; by_cases hb : b = (π i₀).1 <;> simp [hb, hmem]
    have hH_cast_eq : H_cast = G.restrict (insert (π i₀).1 (remEdgeSet π i₀.succ)) := by
      rw [← hrem_ins]
    have hsub_mono : H_succ ≤ H_cast :=
      G.restrict_mono_right (by rw [hrem_ins]; exact subset_insert _ _)
    obtain ⟨u, w, heuw⟩ := G.exists_isLink_of_mem_edgeSet (π i₀).2
    have hmass_succ : ∀ e ∈ E(G), m e ≠ 0 → e ∈ remEdgeSet π i₀.succ := fun e heG hme ↦ by
      rw [remEdgeSet_succ]; exact ⟨hi₁'.2.1 e heG hme, fun heq ↦ hme (heq ▸ hm)⟩
    have hpi_rev : π_rev i₀.rev = π i₀ := by simp [π_rev, Equiv.trans_apply, Fin.revPerm_apply]
    have hcomp_zero {C : H_succ.ConnectedComponent} {v₀ : α} (hv₀C : v₀ ∈ V(C.1))
        (hrev : ∀ v, H_cast.Reachable v₀ v → H_succ.Reachable v₀ v) : ∑ᶠ v ∈ V(C.1), P v = 0 := by
      have hv₀s : v₀ ∈ V(H_succ) := C.property.le.vertexSet_mono hv₀C
      have hv₀c : v₀ ∈ V(H_cast) := by simpa [H_cast, H_succ] using hv₀s
      have hVC : V(C.1) = V((H_cast.connectedComponentOf v₀ hv₀c).1) := by
        ext v; rw [C.eq_connectedComponentOf hv₀C, H_succ.mem_vertexSet_connectedComponentOf_iff
          hv₀s, H_cast.mem_vertexSet_connectedComponentOf_iff hv₀c]
        exact ⟨fun hr ↦ hr.mono hsub_mono, hrev v⟩
      rw [hVC]; exact hi₁'.2.2 _
    have hpi_mem_K : π i₀ ∈ K_fin := by
      by_contra hnot
      have hreach_uw : H_succ.Reachable u w :=
        (reachable_kruskalChain_rev_iff_remEdgeSet π i₀ u w).mp <| by_contra fun hnr ↦
          hnot (hpi_rev ▸ (mem_kruskalFinset_iff_mem_kruskalChain_succ π_rev i₀.rev).mpr
            ((G.mem_kruskalChain_succ_iff_not_reachable π_rev i₀.rev
              (hpi_rev.symm ▸ heuw)).mpr hnr))
      refine hi₀ ((isMassMomentumSpanning_iff ..).mpr ⟨remEdgeSet_subset_edgeSet _ _, hmass_succ,
        fun C ↦ ?_⟩)
      obtain ⟨_, hv₀C⟩ := C.property.nonempty
      refine hcomp_zero hv₀C fun v hr ↦ ?_; rw [hH_cast_eq] at hr
      exact (reachable_restrict_insert_dichotomy heuw hr).elim id fun ⟨ha, hb⟩ ↦
        (ha.elim id (·.trans hreach_uw.symm)).trans (hb.elim id (·.trans hreach_uw.symm)).symm
    have hpi_mem_TK : (π i₀).1 ∈ T_K := ⟨π i₀, Finset.mem_coe.mpr hpi_mem_K, rfl⟩
    let F₀ : Set β := T_K \ {(π i₀).1}
    have hF₀ : F₀ ∈ G.twoForestSets := hG.mem_twoForestSets_iff_exists_sdiff_singleton.mpr
      ⟨T_K, hTK_mem, (π i₀).1, hpi_mem_TK, rfl⟩
    have hK_prev_sub : Subtype.val '' (G.kruskalChain π_rev i₀.rev.castSucc : Set E(G)) ⊆ F₀ := by
      rintro b ⟨e, he, rfl⟩
      refine ⟨⟨e, Finset.mem_coe.mpr ?_, rfl⟩, fun h ↦ ?_⟩
      · dsimp only [K_fin]; rw [Graph.kruskalFinset_def]
        rw [← π_rev.apply_symm_apply e] at he ⊢
        exact (mem_kruskalChain_iff_of_ge ..).mpr
          ⟨Fin.le_last _, ((mem_kruskalChain_iff_of_ge π_rev (π_rev.symm e) _).mp he).2⟩
      · have heq : e = π i₀ := Subtype.ext h; subst heq
        have hle : i₀.rev.val + 1 ≤ i₀.rev.val := ((mem_kruskalChain_iff_of_ge π_rev i₀.rev
          i₀.rev.castSucc).mp (hpi_rev.symm ▸ he)).1
        omega
    have hreach_succ_F₀ (a b : α) (hr : H_succ.Reachable a b) : (G.restrict F₀).Reachable a b :=
      ((reachable_kruskalChain_rev_iff_remEdgeSet π i₀ a b).mpr hr).mono
        (G.restrict_mono_right hK_prev_sub)
    obtain ⟨C₀, hC₀⟩ : ∃ C₀ : H_succ.ConnectedComponent, ∑ᶠ v ∈ V(C₀.1), P v ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hi₀ ((isMassMomentumSpanning_iff ..).mpr ⟨remEdgeSet_subset_edgeSet _ _, hmass_succ,
        hnone⟩)
    have huH : u ∈ V(H_succ) := by simpa [H_succ] using heuw.left_mem
    have hwH : w ∈ V(H_succ) := by simpa [H_succ] using heuw.right_mem
    let C_u := H_succ.connectedComponentOf u huH; let C_w := H_succ.connectedComponentOf w hwH
    have hother_zero (C : H_succ.ConnectedComponent) (hCu : C ≠ C_u) (hCw : C ≠ C_w) :
        ∑ᶠ v ∈ V(C.1), P v = 0 := by
      obtain ⟨v₀, hv₀C⟩ := C.property.nonempty
      have hv₀H : v₀ ∈ V(H_succ) := C.property.le.vertexSet_mono hv₀C
      have hnuw : ¬ (H_succ.Reachable v₀ u ∨ H_succ.Reachable v₀ w) := by
        rintro (hr | hr)
        · exact hCu (Graph.ConnectedComponent.eq_of_mem_of_mem (C.eq_connectedComponentOf hv₀C ▸
            (H_succ.mem_vertexSet_connectedComponentOf_iff hv₀H).mpr hr)
            (H_succ.mem_vertexSet_connectedComponentOf_self huH))
        · exact hCw (Graph.ConnectedComponent.eq_of_mem_of_mem (C.eq_connectedComponentOf hv₀C ▸
            (H_succ.mem_vertexSet_connectedComponentOf_iff hv₀H).mpr hr)
            (H_succ.mem_vertexSet_connectedComponentOf_self hwH))
      refine hcomp_zero hv₀C fun v hr ↦ ?_; rw [hH_cast_eq] at hr
      exact (reachable_restrict_insert_dichotomy heuw hr).elim id fun ⟨h1, _⟩ ↦ absurd h1 hnuw
    have hC₀_uw : C₀ = C_u ∨ C₀ = C_w := by
      by_contra hnot; push Not at hnot; exact hC₀ (hother_zero C₀ hnot.1 hnot.2)
    have hnr_F₀ : ¬ (G.restrict F₀).Reachable u w := by
      have hdel_eq : (G.restrict T_K).deleteEdges {(π i₀).1} = G.restrict F₀ :=
        Graph.ext (by simp) fun _ _ _ ↦ by
          simp only [Graph.deleteEdges_isLink, Graph.restrict_isLink, F₀, mem_sdiff,
            mem_singleton_iff]; tauto
      rw [← hdel_eq]; exact ((G.restrict_isLink ..).mpr ⟨hpi_mem_TK,
        heuw⟩).isBridge_iff_not_reachable_deleteEdges.mp (hTK_mem.2.isTree.isForest.isBridge
          (by rw [Graph.edgeSet_restrict]; exact ⟨(π i₀).2, hpi_mem_TK⟩))
    have hCuw_ne : C_u ≠ C_w := fun heq ↦ hnr_F₀ <| hreach_succ_F₀ u w <|
      (H_succ.mem_vertexSet_connectedComponentOf_iff huH).mp <| by
        change w ∈ V(C_u.1); rw [heq]; exact H_succ.mem_vertexSet_connectedComponentOf_self hwH
    have hsum_uw : (∑ᶠ v ∈ V(C_u.1), P v) + ∑ᶠ v ∈ V(C_w.1), P v = 0 := by
      have hu_c : u ∈ V(H_cast) := by simpa [H_cast, H_succ] using huH
      have hlink_cast : H_cast.IsLink (π i₀).1 u w :=
        (G.restrict_isLink ..).mpr ⟨by rw [hrem_ins]; exact mem_insert _ _, heuw⟩
      have hVM : V((H_cast.connectedComponentOf u hu_c).1) = V(C_u.1) ∪ V(C_w.1) := by
        ext v; rw [H_cast.mem_vertexSet_connectedComponentOf_iff hu_c, mem_union,
          H_succ.mem_vertexSet_connectedComponentOf_iff huH,
          H_succ.mem_vertexSet_connectedComponentOf_iff hwH]
        refine ⟨fun hr ↦ ?_, fun h ↦ h.elim (·.mono hsub_mono)
          (fun h2 ↦ hlink_cast.reachable.trans (h2.mono hsub_mono))⟩
        rw [hH_cast_eq] at hr
        exact (reachable_restrict_insert_dichotomy heuw hr).elim Or.inl
          fun ⟨_, hy⟩ ↦ hy.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)
      rw [← finsum_mem_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
          hCuw_ne (Graph.ConnectedComponent.eq_of_mem_of_mem h1 h2))
        ((Set.toFinite V(G)).subset (by simpa [H_succ] using C_u.property.le.vertexSet_mono))
        ((Set.toFinite V(G)).subset (by simpa [H_succ] using C_w.property.le.vertexSet_mono)),
        ← hVM]
      exact hi₁'.2.2 _
    have hP_Cu : ∑ᶠ v ∈ V(C_u.1), P v ≠ 0 := hC₀_uw.elim (fun h ↦ h ▸ hC₀) fun h h0 ↦
      hC₀ (by rw [← h, h0, zero_add] at hsum_uw; exact hsum_uw)
    have huF : u ∈ V(G.restrict F₀) := by simpa using heuw.left_mem
    let K_u := (G.restrict F₀).connectedComponentOf u huF
    have hsum_Ku : ∑ᶠ v ∈ V(K_u.1), P v = ∑ᶠ v ∈ V(C_u.1), P v := by
      let S_u : Set H_succ.ConnectedComponent := {C | V(C.1) ⊆ V(K_u.1)}
      have _ : Finite V(H_succ) := by simpa [H_succ] using ‹Finite V(G)›
      rw [finsum_component_eq_sum_sub_components hreach_succ_F₀ K_u P,
        finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite S_u)]
      refine Finset.sum_eq_single C_u (fun C hCS hneC ↦ hother_zero C hneC fun heq ↦ hnr_F₀ <|
          ((G.restrict F₀).mem_vertexSet_connectedComponentOf_iff huF).mp <|
            (heq ▸ (Set.Finite.mem_toFinset _).mp hCS)
              (H_succ.mem_vertexSet_connectedComponentOf_self hwH))
        (fun hnot ↦ absurd ((Set.Finite.mem_toFinset _).mpr fun v hv ↦ by
          rw [(G.restrict F₀).mem_vertexSet_connectedComponentOf_iff huF]
          exact hreach_succ_F₀ u v ((H_succ.mem_vertexSet_connectedComponentOf_iff huH).mp hv))
          hnot)
    have hflow_nz : ‖G.twoForestCutFlow F₀ P‖ ≠ 0 := by
      rw [Graph.norm_twoForestCutFlow_eq_of_mem_component hF₀ hP K_u, hsum_Ku, norm_ne_zero_iff]
      exact hP_Cu
    have hsplit : E(G) \ F₀ = insert (π i₀).1 (E(G) \ T_K) := by
      ext f; by_cases hfe : f = (π i₀).1 <;> simp [F₀, hfe, (π i₀).2, hpi_mem_TK]
    have hnot_TK : (π i₀).1 ∉ E(G) \ T_K := fun h ↦ h.2 hpi_mem_TK
    refine ⟨∏ᶠ e ∈ E(G) \ F₀, x e, Or.inl ⟨F₀, ⟨hF₀, hflow_nz⟩, rfl⟩, ?_⟩
    rw [hsplit, finprod_mem_insert x hnot_TK (Set.toFinite E(G)).sdiff, hUeq, mul_comm]

/-- **Second Symanzik Tropical Equivalence (`tropAlgU * tropAlgV = F^tr`)**: under connectedness,
momentum conservation, non-scalelessness of `∅`, and positive antitone edge weights along `π`,
`tropAlgU G π x * tropAlgV G P m π x = tropSecondSymanzikPoly G D P m x`. -/
theorem tropAlgU_mul_tropAlgV_eq_max [Finite V(G)] [Fintype E(G)] (hG : G.Connected) {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ}
    (hne : ¬ IsMassMomentumSpanning G P m ∅) {n : ℕ} (π : Fin n ≃ E(G)) {x : β → ℝ}
    (hxpos : ∀ e ∈ E(G), 0 < x e) (hxant : ∀ i j : Fin n, i ≤ j → x (π j).1 ≤ x (π i).1) :
    tropAlgU G π x * tropAlgV G P m π x = tropSecondSymanzikPoly G D P m x := by
  rw [tropSecondSymanzikPoly_def]
  obtain ⟨r, hr_mem, hr_eq⟩ := exists_twoForest_or_massive_eq_tropAlgU_mul_tropAlgV hG hP hne π x
  have hub : ∀ s ∈ ((fun F : Set β ↦ ∏ᶠ e ∈ E(G) \ F, x e) ''
      {F ∈ G.twoForestSets | ‖G.twoForestCutFlow F P‖ ≠ 0}) ∪
      {s : ℝ | ∃ T ∈ G.spanningTreeSets, ∃ e ∈ E(G), m e ≠ 0 ∧
        s = (∏ᶠ f ∈ E(G) \ T, x f) * x e}, s ≤ tropAlgU G π x * tropAlgV G P m π x :=
    fun s hs ↦ le_tropAlgU_mul_tropAlgV hG hP hne π hxpos hxant hs
  exact (le_antisymm (csSup_le ⟨r, hr_mem⟩ hub) (hr_eq ▸ le_csSup ⟨_, hub⟩ hr_mem)).symm

/-- **Algorithmic Quotient Equivalence (`V^tr = V^tr_alg`)**: under connectedness, momentum
conservation, non-scalelessness of `∅`, and positive antitone edge weights along `π`,
`tropV G D P m x = tropAlgV G P m π x`. -/
theorem tropV_eq_tropAlgV [Finite V(G)] [Fintype E(G)] (hG : G.Connected) {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ}
    (hne : ¬ IsMassMomentumSpanning G P m ∅) {n : ℕ} (π : Fin n ≃ E(G)) {x : β → ℝ}
    (hxpos : ∀ e ∈ E(G), 0 < x e) (hxant : ∀ i j : Fin n, i ≤ j → x (π j).1 ≤ x (π i).1) :
    tropV G D P m x = tropAlgV G P m π x := by
  rw [tropV_def, ← tropAlgU_eq_tropFirstSymanzikPoly hG π hxpos hxant,
    ← tropAlgU_mul_tropAlgV_eq_max hG hP hne π hxpos hxant]
  exact mul_div_cancel_left₀ _ (tropAlgU_pos_of_pos π hxpos).ne'

end AlgorithmicTropical

end Papers.arxiv_2504_09613
