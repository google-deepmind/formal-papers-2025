module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew J. Penn, Neil Scheidwasser, Mark P.
   Khurana, Christl A. Donnelly, David A. Duchêne, Samir Bhatt, "Generalised Bayesian
   distance-based phylogenetics for the genomics era", arXiv:2502.04067 (v1),
   https://arxiv.org/abs/2502.04067. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04067.Defs
public import PaperLib.Combinatorics.PhylogeneticTree.PauplinLength
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Root Invariance, Felsenstein Pruning, Pairwise Distributions, and Tree Entropy Identities

Formalization of Section 2.1–2.3 and Appendix B.2 of Penn, Scheidwasser, Khurana, Donnelly,
Duchêne, and Bhatt (`arXiv:2502.04067v1`), under standard Lean axioms: simulation root invariance
(`lem:sim`), Felsenstein postorder pruning (`main.tex:162`), pairwise site distributions and MRCA
splitting (`lem:pairs`), exact tree-entropy identities (`eq:entexact`, `eq:bmeobj`), repaired
affine BME identity (`eq:approxbme`), optimality equivalence, and the quartet counterexample.
-/

public section
namespace Papers.arxiv_2502_04067
open Matrix SimpleGraph ProbabilityTheory InformationTheory

/-! ### 1. Simulation Root Invariance (Lemma `lem:sim`) -/
section RootInvariance
private lemma treeParent_of_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) {r s : V}
    (hrs : G.Adj r s) : hG.treeParent r s = r :=
  (hG.treeParent_eq_iff hrs.ne.symm).mpr ⟨hrs, hG.isAncestor_root r s⟩
private lemma treeParent_adj_root_eq_of_mem_sector {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {r s v : V} (hrs : G.Adj r s) (hvs : v ≠ s) (hv : v ∈ hG.sector r s) :
    hG.treeParent r v = hG.treeParent s v := by
  have hvr : v ≠ r := fun h ↦ hG.notMem_sector_of_isChild ⟨hrs, hG.isAncestor_root r s⟩ (h ▸ hv)
  obtain ⟨hwv, _⟩ := hG.isChild_iff_adj_and_dist_eq.mp (hG.isChild_treeParent hvr)
  have hw_sec := ((hG.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp hv).resolve_left hvs.symm
  have := hG.isAncestor_iff_dist_add_dist_eq.mp hv
  have := hG.isAncestor_iff_dist_add_dist_eq.mp hw_sec
  exact ((hG.treeParent_eq_iff hvs).mpr (hG.isChild_iff_adj_and_dist_eq.mpr ⟨hwv, by omega⟩)).symm
/-- For adjacent roots in a tree `G`, every vertex distinct from both roots has the same rooted
parent relative to either root. -/
theorem treeParent_adj_root_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) {r s v : V}
    (hrs : G.Adj r s) (hvr : v ≠ r) (hvs : v ≠ s) :
    hG.treeParent r v = hG.treeParent s v := by
  rcases hG.connected.preconnected.mem_bridgeReachSet_or_swap r s v with hv | hv
  · rw [hG.bridgeReachSet_eq_sector hrs.symm] at hv
    exact (treeParent_adj_root_eq_of_mem_sector hG hrs.symm hvr hv).symm
  · rw [hG.bridgeReachSet_eq_sector hrs] at hv
    exact treeParent_adj_root_eq_of_mem_sector hG hrs hvs hv
variable {α V : Type*} [Fintype α] [Fintype V]
/-- Shifting the root across a single edge preserves `sitePatternProb` for edge-symmetric `b`. -/
theorem sitePatternProb_eq_of_adj (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb_symm : ∀ u v, G.Adj u v → b u v = b v u)
    (g : V → α) {r s : V} (hrs : G.Adj r s) :
    sitePatternProb M hG b r g = sitePatternProb M hG b s g := by
  classical
  rw [sitePatternProb_apply, sitePatternProb_apply,
    ← Finset.mul_prod_erase (Finset.univ.erase r) _ (Finset.mem_erase.mpr ⟨hrs.ne.symm, by simp⟩),
    ← Finset.mul_prod_erase (Finset.univ.erase s) _ (Finset.mem_erase.mpr ⟨hrs.ne, by simp⟩),
    ← mul_assoc, ← mul_assoc, treeParent_of_adj hG hrs, treeParent_of_adj hG hrs.symm,
    hb_symm r s hrs, M.stationary_mul_transitionProb]
  congr 1; rw [Finset.erase_right_comm]
  exact Finset.prod_congr rfl fun v hv ↦ by
    obtain ⟨hvr, hv2⟩ := Finset.mem_erase.mp hv
    rw [treeParent_adj_root_eq hG hrs hvr (Finset.mem_erase.mp hv2).1]
/-- **Root invariance of site-pattern probabilities** (`lem:sim`): for edge-symmetric branch
lengths, `sitePatternProb M hG b r g` is independent of the root `r`. -/
theorem sitePatternProb_root_invariant (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb_symm : ∀ u v, G.Adj u v → b u v = b v u)
    (g : V → α) (r s : V) : sitePatternProb M hG b r g = sitePatternProb M hG b s g := by
  obtain ⟨p⟩ := hG.connected r s; induction p with
  | nil => rfl
  | cons hadj _ ih => exact (sitePatternProb_eq_of_adj M hG hb_symm g hadj).trans ih
/-- Root invariance of Felsenstein's single-site marginal likelihood. -/
theorem felsensteinSiteLikelihood_root_invariant (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb_symm : ∀ u v, G.Adj u v → b u v = b v u) (r s : V) (l₀ : G.leafSet → α) :
    felsensteinSiteLikelihood M hG b r l₀ = felsensteinSiteLikelihood M hG b s l₀ := by
  classical simp only [felsensteinSiteLikelihood_apply]
  exact Finset.sum_congr rfl fun g _ ↦ sitePatternProb_root_invariant M hG hb_symm g r s
/-- Root invariance of Felsenstein's multi-site likelihood. -/
theorem felsensteinLikelihood_root_invariant {N : ℕ} (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb_symm : ∀ u v, G.Adj u v → b u v = b v u) (r s : V) (obs : Fin N → G.leafSet → α) :
    felsensteinLikelihood M hG b r obs = felsensteinLikelihood M hG b s obs := by
  simp only [felsensteinLikelihood_apply]
  exact Finset.prod_congr rfl fun m _ ↦
    felsensteinSiteLikelihood_root_invariant M hG hb_symm r s (obs m)
/-- Root invariance of the single-site expected log-likelihood. -/
theorem treeExpectedLogLikelihood_root_invariant (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb_symm : ∀ u v, G.Adj u v → b u v = b v u) (r s : V) :
    treeExpectedLogLikelihood M hG b r = treeExpectedLogLikelihood M hG b s := by
  classical simp only [treeExpectedLogLikelihood_def]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [sitePatternProb_root_invariant M hG hb_symm g r s]
/-- Root invariance of the multi-site expected log-likelihood. -/
theorem multiSiteTreeExpectedLogLikelihood_root_invariant (N : ℕ)
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb_symm : ∀ u v, G.Adj u v → b u v = b v u) (r s : V) :
    multiSiteTreeExpectedLogLikelihood N M hG b r =
      multiSiteTreeExpectedLogLikelihood N M hG b s := by
  simp only [multiSiteTreeExpectedLogLikelihood_def,
    treeExpectedLogLikelihood_root_invariant M hG hb_symm r s]
end RootInvariance

/-! ### 2. Felsenstein Postorder Pruning -/
section PostorderPruning
private lemma dist_lt_card_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r v : V) : G.dist r v < Fintype.card V := by
  have hle := (hG.uniquePath_isPath r v).support_nodup.length_le_card
  rw [Walk.length_support, hG.uniquePath_length_eq_dist] at hle; omega
private noncomputable def felsensteinSubtreeCondAux {α V : Type*} [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq α] [DecidablePred (· ∈ G.leafSet)]
    (hG : G.IsTree) (b : V → V → ℝ) (r : V) (l₀ : G.leafSet → α) (x : V) (a : α) : ℝ :=
  (if hx : x ∈ G.leafSet then (if a = l₀ ⟨x, hx⟩ then 1 else 0) else 1) *
    ∏ v : hG.childrenFinset r x,
      ∑ c : α, M.transitionProb (b x v.1) a c * felsensteinSubtreeCondAux M hG b r l₀ v.1 c
termination_by Fintype.card V - G.dist r x
decreasing_by
  have hdist := (hG.isChild_iff_adj_and_dist_eq.mp (hG.mem_childrenFinset_iff.mp v.2)).2
  have hlt := dist_lt_card_of_isTree hG r v.1; omega
private lemma felsensteinSubtreeCondAux_congr_inst {α V : Type*} [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (iLF₁ iLF₂ : G.LocallyFinite) (iDec₁ iDec₂ : DecidableEq α)
    (iLeaf₁ iLeaf₂ : DecidablePred (· ∈ G.leafSet))
    (hG : G.IsTree) (b : V → V → ℝ) (r : V) (l₀ : G.leafSet → α) (x : V) (a : α) :
    @felsensteinSubtreeCondAux α V _ _ M G iLF₁ iDec₁ iLeaf₁ hG b r l₀ x a =
      @felsensteinSubtreeCondAux α V _ _ M G iLF₂ iDec₂ iLeaf₂ hG b r l₀ x a := by
  cases Subsingleton.elim iLF₁ iLF₂; cases Subsingleton.elim iDec₁ iDec₂
  cases Subsingleton.elim iLeaf₁ iLeaf₂; rfl
/-- Conditional Felsenstein pruning likelihood of the rooted subtree `hG.sector r x` given
that vertex `x` has character state `a : α` and leaf observations match `l₀`. -/
noncomputable def felsensteinSubtreeCond {α V : Type*} [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) (b : V → V → ℝ) (r : V) (l₀ : G.leafSet → α) (x : V) (a : α) : ℝ := by
  classical exact felsensteinSubtreeCondAux M hG b r l₀ x a
/-- Postorder recurrence equation satisfied by `felsensteinSubtreeCond`. -/
theorem felsensteinSubtreeCond_eq {α V : Type*} [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    [G.LocallyFinite] [DecidableEq α] [DecidablePred (· ∈ G.leafSet)]
    (hG : G.IsTree) (b : V → V → ℝ) (r : V) (l₀ : G.leafSet → α) (x : V) (a : α) :
    felsensteinSubtreeCond M hG b r l₀ x a =
      (if hx : x ∈ G.leafSet then (if a = l₀ ⟨x, hx⟩ then 1 else 0) else 1) *
        ∏ v ∈ hG.childrenFinset r x,
          ∑ c : α, M.transitionProb (b x v) a c * felsensteinSubtreeCond M hG b r l₀ v c := by
  dsimp only [felsensteinSubtreeCond]
  rw [felsensteinSubtreeCondAux_congr_inst M _ ‹_› _ ‹_› _ ‹_›, felsensteinSubtreeCondAux.eq_1,
    Finset.prod_coe_sort (hG.childrenFinset r x)
      (fun v ↦ ∑ c : α, M.transitionProb (b x v) a c *
        felsensteinSubtreeCondAux M hG b r l₀ v c)]
  congr 1; exact Finset.prod_congr rfl fun v _ ↦ Finset.sum_congr rfl fun c _ ↦ congrArg _
    (felsensteinSubtreeCondAux_congr_inst M _ _ _ _ _ _ hG b r l₀ v c)
/-- At any non-root leaf `x ≠ r`, `felsensteinSubtreeCond` reduces to the indicator `a = l₀ x`. -/
theorem felsensteinSubtreeCond_of_isLeaf_of_ne {α V : Type*} [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree)
    (b : V → V → ℝ) (r : V) (l₀ : G.leafSet → α) {x : V} (hx : x ∈ G.leafSet) (hxr : x ≠ r)
    (a : α) :
    felsensteinSubtreeCond M hG b r l₀ x a = by
      classical exact if a = l₀ ⟨x, hx⟩ then 1 else 0 := by
  classical
  have hemp : hG.childrenFinset r x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have hch := hG.mem_childrenFinset_iff.mp hv; have hpar := hG.isChild_treeParent hxr
    have h1 := hch.vertexLength_eq; have h2 := hpar.vertexLength_eq
    rw [(mem_leafSet_iff.mp hx).eq_of_adj hch.adj hpar.adj.symm] at h1; omega
  rw [felsensteinSubtreeCond_eq, hemp, Finset.prod_empty, mul_one]; simp only [hx, ↓reduceDIte]
private noncomputable def sectorFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r x : V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ hG.sector r x)
private lemma mem_sectorFinset {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {r x v : V} : v ∈ sectorFinset hG r x ↔ v ∈ hG.sector r x := by classical simp [sectorFinset]
private lemma felsensteinSubtreeCond_eq_sum_sector {α V : Type*} [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    [DecidableEq α] [DecidableEq V] [DecidablePred (· ∈ G.leafSet)]
    (hG : G.IsTree) (b : V → V → ℝ) (r : V) (l₀ : G.leafSet → α) (a₀ : α) :
    ∀ (k : ℕ) (x : V), (sectorFinset hG r x).card = k → ∀ a : α,
      felsensteinSubtreeCond M hG b r l₀ x a =
        ∑ g ∈ Finset.univ.filter (fun g : V → α ↦ g x = a ∧
            (∀ w, w ∉ sectorFinset hG r x → g w = a₀) ∧
            (∀ w ∈ sectorFinset hG r x, ∀ hw : w ∈ G.leafSet, g w = l₀ ⟨w, hw⟩)),
          ∏ v ∈ (sectorFinset hG r x).erase x,
            M.transitionProb (b (hG.treeParent r v) v) (g (hG.treeParent r v)) (g v) := by
  classical
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hk a
    let S (z : V) := sectorFinset hG r z; let C := hG.childrenFinset r x
    let Q (c : V) := Finset.univ.filter (fun g : V → α ↦
      (∀ w, w ∉ S c → g w = a₀) ∧ (∀ w ∈ S c, ∀ hw : w ∈ G.leafSet, g w = l₀ ⟨w, hw⟩))
    let P (z : V) (a' : α) := Finset.univ.filter (fun g : V → α ↦
      g z = a' ∧ (∀ w, w ∉ S z → g w = a₀) ∧ (∀ w ∈ S z, ∀ hw : w ∈ G.leafSet, g w = l₀ ⟨w, hw⟩))
    by_cases hbad : ∃ hx : x ∈ G.leafSet, a ≠ l₀ ⟨x, hx⟩
    · obtain ⟨hx, hane⟩ := hbad
      have hemp : P x a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
        obtain ⟨hgx, _, hgl⟩ := (Finset.mem_filter.mp hg).2
        exact hane (hgx.symm.trans (hgl x ((mem_sectorFinset hG).mpr (hG.self_mem_sector r x)) hx))
      change _ = ∑ g ∈ P x a, _; rw [felsensteinSubtreeCond_eq]; simp [hx, hane, hemp]
    · have hgood_x : ∀ hx : x ∈ G.leafSet, a = l₀ ⟨x, hx⟩ :=
        fun hx ↦ by_contra fun hne ↦ hbad ⟨hx, hne⟩
      have hpref :
          (if hx : x ∈ G.leafSet then (if a = l₀ ⟨x, hx⟩ then (1 : ℝ) else 0) else 1) = 1 := by
        split_ifs with hx hax <;> [rfl; exact absurd (hgood_x hx) hax; rfl]
      rw [felsensteinSubtreeCond_eq, hpref, one_mul]
      have hchild_sum : ∀ c ∈ C,
          (∑ d : α, M.transitionProb (b x c) a d * felsensteinSubtreeCond M hG b r l₀ c d) =
            ∑ g ∈ Q c, M.transitionProb (b x c) a (g c) * ∏ v ∈ (S c).erase c,
              M.transitionProb (b (hG.treeParent r v) v) (g (hG.treeParent r v)) (g v) := by
        intro c hc; have hch := hG.mem_childrenFinset_iff.mp hc
        have hlt : (S c).card < k := by
          rw [← hk]; exact Finset.card_lt_card ⟨fun w hw ↦ (mem_sectorFinset hG).mpr
            (hG.isAncestor_trans hch.isAncestor ((mem_sectorFinset hG).mp hw)),
            fun hall ↦ hG.notMem_sector_of_isChild hch ((mem_sectorFinset hG).mp
              (hall ((mem_sectorFinset hG).mpr (hG.self_mem_sector r x))))⟩
        rw [← Finset.sum_fiberwise_of_maps_to (s := Q c) (t := Finset.univ)
          (g := fun g ↦ g c) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [show (Q c).filter (fun g ↦ g c = d) = P c d by
            ext g; simp only [Q, P, Finset.mem_filter]; tauto,
          ih _ hlt c rfl d, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2.1]
      rw [Finset.prod_congr rfl hchild_sum, Finset.prod_sum]
      have hdisj_sec : Set.PairwiseDisjoint (C : Set V) S := fun c₁ hc₁ c₂ hc₂ hne ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro w hw₁ hw₂
        exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne
          (hG.mem_childrenFinset_iff.mp hc₁) (hG.mem_childrenFinset_iff.mp hc₂) hne)
          ((mem_sectorFinset hG).mp hw₁) ((mem_sectorFinset hG).mp hw₂)
      have hbiUnion : C.biUnion S = (S x).erase x := by
        ext v; simp only [S, C, Finset.mem_biUnion, Finset.mem_erase, mem_sectorFinset,
          hG.mem_childrenFinset_iff, and_comm (a := v ≠ x)]
        exact ⟨fun ⟨c, hch, hv⟩ ↦ ⟨hG.isAncestor_trans hch.isAncestor hv,
            fun h ↦ hG.notMem_sector_of_isChild hch (h ▸ hv)⟩,
          fun hv ↦ by
            obtain ⟨c, hc, _⟩ := hG.mem_sector_ne_iff_existsUnique_child.mp hv; exact ⟨c, hc⟩⟩
      let pick (w : V) : V := if h : w ∈ hG.sector r x ∧ w ≠ x then
        ((hG.sigmaChildrenSectorEquiv r x).symm ⟨w, h⟩).1.1 else x
      have hpick_mem : ∀ {w}, w ∈ hG.sector r x → w ≠ x →
          pick w ∈ C ∧ w ∈ hG.sector r (pick w) := fun {w} hw hwx ↦ by
        dsimp only [pick]; split_ifs with h
        · exact ⟨hG.mem_childrenFinset_iff.mpr ((hG.sigmaChildrenSectorEquiv r x).symm ⟨_, h⟩).1.2,
            ((hG.sigmaChildrenSectorEquiv r x).symm ⟨_, h⟩).2.2⟩
        · exact absurd ⟨hw, hwx⟩ h
      let glue (f : ∀ c ∈ C, V → α) : V → α := fun w ↦ if w = x then a else
        if w ∈ hG.sector r x then (if hc : pick w ∈ C then f (pick w) hc w else a₀) else a₀
      have hglue_c : ∀ f {c} (hc : c ∈ C) {w}, w ∈ hG.sector r c → glue f w = f c hc w := by
        intro f c hc w hwc; have hch := hG.mem_childrenFinset_iff.mp hc
        have hcx : w ≠ x := fun h ↦ hG.notMem_sector_of_isChild hch (h ▸ hwc)
        have hwx : w ∈ hG.sector r x := hG.isAncestor_trans hch.isAncestor hwc
        have hpc : pick w = c := by
          dsimp only [pick]; split_ifs with h
          · exact hG.sigmaChildrenSectorEquiv_symm_fst_val_eq r x ⟨w, h⟩ hch hwc
          · exact absurd ⟨hwx, hcx⟩ h
        dsimp only [glue]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcx,
          ite_eq_left_iff.mpr fun h ↦ absurd hwx h]
        split_ifs with h
        · revert h; rw [hpc]; intro; rfl
        · exact absurd (hpc ▸ hc) h
      refine Finset.sum_bij (fun f _ ↦ glue f) ?_ ?_ ?_ ?_
      · intro f hf; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [glue],
          fun w hw ↦ ?_, fun w hw hwl ↦ ?_⟩
        · have hw' : w ∉ hG.sector r x := fun h ↦ hw ((mem_sectorFinset hG).mpr h)
          have hwx : w ≠ x := fun h ↦ hw' (h ▸ hG.self_mem_sector r x)
          dsimp only [glue]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwx, ite_eq_right_iff.mpr fun h ↦ absurd h hw']
        · rw [mem_sectorFinset] at hw; by_cases hwx : w = x
          · subst hwx; simp [glue, hgood_x hwl]
          · have hpc := hpick_mem hw hwx; rw [hglue_c f hpc.1 hpc.2]
            exact (Finset.mem_filter.mp (Finset.mem_pi.mp hf _ hpc.1)).2.2 w
              ((mem_sectorFinset hG).mpr hpc.2) hwl
      · intro f₁ hf₁ f₂ hf₂ heq; funext c hc w; by_cases hwc : w ∈ hG.sector r c
        · simpa only [hglue_c _ hc hwc] using congrFun heq w
        · have hw' : w ∉ S c := fun h ↦ hwc ((mem_sectorFinset hG).mp h)
          exact ((Finset.mem_filter.mp (Finset.mem_pi.mp hf₁ c hc)).2.1 w hw').trans
            ((Finset.mem_filter.mp (Finset.mem_pi.mp hf₂ c hc)).2.1 w hw').symm
      · intro g hg; obtain ⟨hgx, hgnon, hgl⟩ := (Finset.mem_filter.mp hg).2
        let f : ∀ c ∈ C, V → α := fun c _ w ↦ if w ∈ hG.sector r c then g w else a₀
        refine ⟨f, Finset.mem_pi.mpr fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd ((mem_sectorFinset hG).mpr h) hw,
            fun w hw hwl ↦ by
              rw [mem_sectorFinset] at hw; dsimp only [f]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
              exact hgl w ((mem_sectorFinset hG).mpr (hG.isAncestor_trans
                (hG.mem_childrenFinset_iff.mp hc).isAncestor hw)) hwl⟩, funext fun w ↦ ?_⟩
        by_cases hwx : w = x
        · subst hwx; simp [glue, hgx]
        · by_cases hw : w ∈ hG.sector r x
          · obtain ⟨hc, hwc⟩ := hpick_mem hw hwx
            rw [hglue_c f hc hwc]; dsimp only [f]; exact ite_eq_left_iff.mpr fun h ↦ absurd hwc h
          · dsimp only [glue]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwx,
              ite_eq_right_iff.mpr fun h ↦ absurd h hw]
            exact (hgnon w fun h ↦ hw ((mem_sectorFinset hG).mp h)).symm
      · intro f _
        rw [← hbiUnion, Finset.prod_biUnion hdisj_sec, ← Finset.prod_attach C]
        refine Finset.prod_congr rfl fun ⟨c, hc⟩ _ ↦ ?_
        have hch := hG.mem_childrenFinset_iff.mp hc
        rw [← Finset.mul_prod_erase _ _ ((mem_sectorFinset hG).mpr (hG.self_mem_sector r c)),
          hG.isAncestor_treeParent_of_isChild hch, show glue f x = a by simp [glue],
          hglue_c f hc (hG.self_mem_sector r c)]
        congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
        obtain ⟨hvc, hv_sec⟩ := Finset.mem_erase.mp hv
        have hv_sec' := (mem_sectorFinset hG).mp hv_sec
        have hvr : v ≠ r := fun h ↦ hch.ne_root (hG.isAncestor_root_iff.mp (h ▸ hv_sec'))
        rw [hglue_c f hc (((hG.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp
          hv_sec').resolve_left hvc.symm), hglue_c f hc hv_sec']
/-- **Correctness of Felsenstein postorder pruning**: marginalizing `sitePatternProb` over all
leaf-compatible patterns equals the stationary-weighted sum of `felsensteinSubtreeCond` at `r`. -/
theorem felsensteinSiteLikelihood_eq_sum_felsensteinSubtreeCond {α V : Type*}
    [Fintype α] [Fintype V] (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) (b : V → V → ℝ) (r : V) (l₀ : G.leafSet → α) :
    felsensteinSiteLikelihood M hG b r l₀ =
      ∑ a : α, M.π a * felsensteinSubtreeCond M hG b r l₀ r a := by
  classical
  obtain ⟨a₀⟩ := M.nonempty
  have hsec : sectorFinset hG r r = Finset.univ := by ext v; simp [mem_sectorFinset]
  rw [felsensteinSiteLikelihood_apply, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun g : V → α ↦ leafRestrict G g = l₀)) (t := Finset.univ)
    (g := fun g ↦ g r) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [felsensteinSubtreeCond_eq_sum_sector M hG b r l₀ a₀ (sectorFinset hG r r).card r rfl a,
    hsec, Finset.mul_sum]
  refine Finset.sum_congr (Finset.ext fun g ↦ ?_) fun g hg ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
      forall_const, true_and]
    exact ⟨fun ⟨hleaf, hgr⟩ ↦ ⟨hgr, fun _ ↦ trivial, fun w hw ↦
        (leafRestrict_apply G g ⟨w, hw⟩).symm.trans (congrFun hleaf ⟨w, hw⟩)⟩,
      fun ⟨hgr, _, hleaf⟩ ↦ ⟨funext fun ⟨w, hw⟩ ↦ (leafRestrict_apply G g ⟨w, hw⟩).trans
        (hleaf w hw), hgr⟩⟩
  · rw [sitePatternProb_apply, (Finset.mem_filter.mp hg).2.1]
end PostorderPruning

/-! ### 3. Pairwise Distributions and MRCA Decomposition (Lemma `lem:pairs`) -/
section PairwiseDistributions
variable {α V : Type*}
private lemma walk_weight_reverse_of_adj_symm {G : SimpleGraph V} {b : V → V → ℝ}
    (hb_symm : ∀ u v, G.Adj u v → b u v = b v u) {u v : V} (p : G.Walk u v) :
    p.reverse.weight b = p.weight b := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    rw [Walk.reverse_cons, Walk.weight_append, ih, Walk.weight_cons, Walk.weight_nil, add_zero,
      Walk.weight_cons, hb_symm _ _ hadj, add_comm]
/-- **MRCA transition identity**: detailed balance and Chapman–Kolmogorov combine
`∑ d, π_d P_{da}(t₁) P_{dc}(t₂)` into `π_a P_{ac}(t₁ + t₂)`. -/
theorem mrca_transitionProb_identity [Fintype α] (M : ReversibleSubstitutionCTMC α)
    (t₁ t₂ : ℝ) (a c : α) :
    ∑ d : α, M.π d * M.transitionProb t₁ d a * M.transitionProb t₂ d c =
      M.π a * M.transitionProb (t₁ + t₂) a c := by
  simp_rw [M.stationary_mul_transitionProb t₁ _ a, mul_assoc, ← Finset.mul_sum,
    M.transitionProb_add]
private lemma sum_filter_update_eq [Fintype α] [Fintype V] [DecidableEq α] [DecidableEq V]
    {S : Finset V} {v₀ : V} (hv₀ : v₀ ∉ S) (a₀ c : α) (Q : (V → α) → Prop) [DecidablePred Q]
    (hQ : ∀ g d, Q (Function.update g v₀ d) ↔ Q g) (F G : (V → α) → ℝ)
    (hFG : ∀ g, Q g → (∀ v ∉ S, g v = a₀) → F (Function.update g v₀ c) = G g) :
    (∑ g ∈ Finset.univ.filter (fun g : V → α ↦ Q g ∧ g v₀ = c ∧ ∀ v ∉ insert v₀ S, g v = a₀),
      F g) =
      ∑ g' ∈ Finset.univ.filter (fun g : V → α ↦ Q g ∧ ∀ v ∉ S, g v = a₀), G g' := by
  symm; refine Finset.sum_bij (fun g' _ ↦ Function.update g' v₀ c) ?_ ?_ ?_ ?_
  · intro g' hg'; obtain ⟨hQg', hnon⟩ := (Finset.mem_filter.mp hg').2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ g' c).mpr hQg',
      Function.update_self _ _ _, fun v hv ↦ ?_⟩
    rw [Function.update_of_ne fun (h : v = v₀) ↦ hv (h ▸ Finset.mem_insert_self v₀ S)]
    exact hnon v fun h ↦ hv (Finset.mem_insert_of_mem h)
  · intro g₁ hg₁ g₂ hg₂ heq; funext w; by_cases hw : w = v₀
    · rw [hw]; exact ((Finset.mem_filter.mp hg₁).2.2 v₀ hv₀).trans
        ((Finset.mem_filter.mp hg₂).2.2 v₀ hv₀).symm
    · simpa [hw] using congrFun heq w
  · intro g hg; obtain ⟨hQg, hgv₀, hnon⟩ := (Finset.mem_filter.mp hg).2
    refine ⟨Function.update g v₀ a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hQ g a₀).mpr hQg, fun v hv ↦ ?_⟩,
      funext fun w ↦ by by_cases hw : w = v₀ <;> simp [hw, hgv₀]⟩
    by_cases hvv₀ : v = v₀
    · rw [hvv₀, Function.update_self]
    · rw [Function.update_of_ne hvv₀]
      exact hnon v fun h ↦ hv ((Finset.mem_insert.mp h).resolve_left hvv₀)
  · intro g' hg'; obtain ⟨hQg', hnon⟩ := (Finset.mem_filter.mp hg').2
    exact (hFG g' hQg' hnon).symm
private lemma sum_sitePatternProb_peel_to_closed [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) (b : V → V → ℝ) (x : V) (K : Finset V) (hxK : x ∈ K)
    (hK_closed : ∀ v ∈ K, v ≠ x → hG.treeParent x v ∈ K) (P : (V → α) → Prop) [DecidablePred P]
    (hP : ∀ g₁ g₂ : V → α, (∀ v ∈ K, g₁ v = g₂ v) → (P g₁ ↔ P g₂)) (a₀ : α) :
    ∀ (n : ℕ) (t : Finset V), (t \ K).card = n → x ∉ t → K ⊆ insert x t →
      (∑ g ∈ Finset.univ.filter (fun g : V → α ↦ P g ∧ ∀ v, v ∉ insert x t → g v = a₀),
        M.π (g x) * ∏ v ∈ t,
          M.transitionProb (b (hG.treeParent x v) v) (g (hG.treeParent x v)) (g v)) =
        ∑ g ∈ Finset.univ.filter (fun g : V → α ↦ P g ∧ ∀ v, v ∉ K → g v = a₀),
          M.π (g x) * ∏ v ∈ K.erase x,
            M.transitionProb (b (hG.treeParent x v) v) (g (hG.treeParent x v)) (g v)
  | 0, t, hcard, hxt, hKt => by
    have ht_sub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    rw [show t = K.erase x from Finset.ext fun v ↦
      ⟨fun hv ↦ Finset.mem_erase.mpr ⟨fun h ↦ hxt (h ▸ hv), ht_sub hv⟩, fun hv ↦
        (Finset.mem_insert.mp (hKt (Finset.mem_erase.mp hv).2)).resolve_left
          (Finset.mem_erase.mp hv).1⟩, Finset.insert_erase hxK]
  | n + 1, t, hcard, hxt, hKt => by
    obtain ⟨v₀, hv₀_sdiff, hmax⟩ :=
      (t \ K).exists_max_image (G.vertexLength x) (Finset.card_pos.mp (by omega))
    obtain ⟨hv₀_t, hv₀_notK⟩ := Finset.mem_sdiff.mp hv₀_sdiff
    let t' := t.erase v₀; have hv₀_ne_x : v₀ ≠ x := fun h ↦ hxt (h ▸ hv₀_t)
    have hxt' : x ∉ t' := fun h ↦ hxt (Finset.mem_of_mem_erase h)
    have hKt' : K ⊆ insert x t' := fun v hv ↦ by
      rcases Finset.mem_insert.mp (hKt hv) with rfl | hvt
      · exact Finset.mem_insert_self v t'
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hv₀_notK (h ▸ hv), hvt⟩)
    have hcard' : (t' \ K).card = n := by
      have hc := Finset.card_erase_add_one hv₀_sdiff
      rw [show t' \ K = (t \ K).erase v₀ by ext v; simp [t', Finset.mem_sdiff]; tauto]; omega
    have hpar_v₀ : hG.treeParent x v₀ ≠ v₀ := fun heq ↦ by
      have hlen := hG.vertexLength_treeParent_add_one hv₀_ne_x; rw [heq] at hlen; omega
    have ht'_par : ∀ v ∈ t', hG.treeParent x v ≠ v₀ := fun v hv heq ↦ by
      have hvt := Finset.mem_of_mem_erase hv; have hvx : v ≠ x := fun h ↦ hxt (h ▸ hvt)
      by_cases hvK : v ∈ K
      · exact hv₀_notK (heq ▸ hK_closed v hvK hvx)
      · have hlen := hG.vertexLength_treeParent_add_one hvx
        have hle := hmax v (Finset.mem_sdiff.mpr ⟨hvt, hvK⟩); rw [heq] at hlen; omega
    let dom := Finset.univ.filter (fun g : V → α ↦ P g ∧ ∀ v, v ∉ insert x t → g v = a₀)
    let dom' := Finset.univ.filter (fun g : V → α ↦ P g ∧ ∀ v ∉ insert x t', g v = a₀)
    let W (s : Finset V) (g : V → α) : ℝ := M.π (g x) * ∏ v ∈ s,
      M.transitionProb (b (hG.treeParent x v) v) (g (hG.treeParent x v)) (g v)
    have hins : insert x t = insert v₀ (insert x t') := by
      ext v; by_cases h : v = v₀ <;> simp [t', h, hv₀_t]
    change ∑ g ∈ dom, W t g = _
    rw [← Finset.sum_fiberwise_of_maps_to (s := dom) (t := Finset.univ)
      (g := fun g ↦ g v₀) (fun _ _ ↦ Finset.mem_univ _)]
    have hpeel : ∀ c : α, (∑ g ∈ dom.filter (fun g ↦ g v₀ = c), W t g) =
        ∑ g' ∈ dom', W t' g' *
          M.transitionProb (b (hG.treeParent x v₀) v₀) (g' (hG.treeParent x v₀)) c := fun c ↦ by
      rw [show dom.filter (fun g ↦ g v₀ = c) = Finset.univ.filter
          (fun g : V → α ↦ P g ∧ g v₀ = c ∧ ∀ v ∉ insert v₀ (insert x t'), g v = a₀) by
        ext g; simp only [dom, Finset.mem_filter, hins]; tauto]
      refine sum_filter_update_eq (by simp [t', hv₀_ne_x]) a₀ c P (fun g c ↦ hP _ _ fun v hv ↦
        Function.update_of_ne (by rintro rfl; exact hv₀_notK hv) _ _) _ _ fun g _ _ ↦ ?_
      dsimp only [W]; rw [← Finset.mul_prod_erase t _ hv₀_t, Function.update_of_ne hv₀_ne_x.symm,
        Function.update_of_ne hpar_v₀, Function.update_self, Finset.prod_congr rfl fun v hv ↦ by
          rw [Function.update_of_ne (ht'_par v hv),
            Function.update_of_ne (Finset.ne_of_mem_erase hv)]]; ring
    rw [Finset.sum_congr rfl fun c _ ↦ hpeel c, Finset.sum_comm, show (∑ g' ∈ dom', ∑ c : α,
        W t' g' * M.transitionProb (b (hG.treeParent x v₀) v₀) (g' (hG.treeParent x v₀)) c) =
      ∑ g' ∈ dom', W t' g' from Finset.sum_congr rfl fun g' _ ↦ by
        rw [← Finset.mul_sum, M.sum_transitionProb_eq_one, mul_one]]
    exact sum_sitePatternProb_peel_to_closed M hG b x K hxK hK_closed P hP a₀ n t' hcard'
      hxt' hKt'
private lemma sum_sitePatternProb_filter_eq_closed [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb_symm : ∀ u v, G.Adj u v → b u v = b v u)
    (r x : V) (K : Finset V) (hxK : x ∈ K)
    (hK_closed : ∀ v ∈ K, v ≠ x → hG.treeParent x v ∈ K) (P : (V → α) → Prop) [DecidablePred P]
    (hP : ∀ g₁ g₂ : V → α, (∀ v ∈ K, g₁ v = g₂ v) → (P g₁ ↔ P g₂)) (a₀ : α) :
    (∑ g ∈ Finset.univ.filter P, sitePatternProb M hG b r g) =
      ∑ g ∈ Finset.univ.filter (fun g : V → α ↦ P g ∧ ∀ v, v ∉ K → g v = a₀),
        M.π (g x) * ∏ v ∈ K.erase x,
          M.transitionProb (b (hG.treeParent x v) v) (g (hG.treeParent x v)) (g v) := by
  have hpeel := sum_sitePatternProb_peel_to_closed M hG b x K hxK hK_closed P hP a₀
    ((Finset.univ.erase x \ K).card) (Finset.univ.erase x) rfl
    (Finset.notMem_erase x Finset.univ) fun v _ ↦ by
      by_cases hv : v = x <;> [exact hv ▸ Finset.mem_insert_self _ _;
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)]
  have hdom : Finset.univ.filter
        (fun g : V → α ↦ P g ∧ ∀ v, v ∉ insert x (Finset.univ.erase x) → g v = a₀) =
      Finset.univ.filter P := by rw [Finset.insert_erase (Finset.mem_univ x)]; ext g; simp
  rw [Finset.sum_congr rfl fun g _ ↦ sitePatternProb_root_invariant M hG hb_symm g r x]
  simp only [sitePatternProb_apply]; rw [← hdom, hpeel]
/-- **Single-vertex marginal distribution**: summing `sitePatternProb M hG b r g` over all
site patterns with `g x = a` gives the stationary probability `M.π a`. -/
theorem sum_sitePatternProb_filter_vertex [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb_symm : ∀ u v, G.Adj u v → b u v = b v u) (r x : V) (a : α) :
    (by classical exact
      ∑ g ∈ Finset.univ.filter (fun g : V → α ↦ g x = a), sitePatternProb M hG b r g) =
      M.π a := by
  classical
  rw [sum_sitePatternProb_filter_eq_closed M hG hb_symm r x {x} (Finset.mem_singleton_self x)
    (fun v hv hne ↦ absurd (Finset.mem_singleton.mp hv) hne) (fun g : V → α ↦ g x = a)
    (fun g₁ g₂ h ↦ by rw [h x (Finset.mem_singleton_self x)]) a,
    show Finset.univ.filter (fun g : V → α ↦
        g x = a ∧ ∀ v, v ∉ ({x} : Finset V) → g v = a) = {fun _ ↦ a} by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
      exact ⟨fun ⟨hx, hne⟩ ↦ funext fun v ↦ by
        by_cases hvx : v = x <;> [exact hvx ▸ hx; exact hne v hvx],
        fun h ↦ by subst h; exact ⟨rfl, fun _ _ ↦ rfl⟩⟩,
    Finset.erase_singleton, Finset.sum_singleton, Finset.prod_empty, mul_one]
private lemma sum_path_sitePatternProb_aux [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) (b : V → V → ℝ) (x : V) (a₀ : α) :
    ∀ (n : ℕ) (y : V), G.dist x y = n → ∀ a c : α,
      (∑ g ∈ Finset.univ.filter (fun g : V → α ↦
          (g x = a ∧ g y = c) ∧
          ∀ v, v ∉ (hG.uniquePath x y).support.toFinset → g v = a₀),
        M.π (g x) * ∏ v ∈ (hG.uniquePath x y).support.toFinset.erase x,
          M.transitionProb (b (hG.treeParent x v) v) (g (hG.treeParent x v)) (g v)) =
        M.π a * M.transitionProb (treeEvolutionaryDist hG b x y) a c
  | 0, y, hdist, a, c => by
    obtain rfl : x = y := (hG.connected.dist_eq_zero_iff).mp hdist
    rw [show (hG.uniquePath x x).support.toFinset = {x} by simp, Finset.erase_singleton,
      treeEvolutionaryDist_apply, hG.uniquePath_self, Walk.weight_nil, M.transitionProb_zero]
    by_cases hac : a = c
    · subst hac
      have hdom : Finset.univ.filter (fun g : V → α ↦
            (g x = a ∧ g x = a) ∧ ∀ v, v ∉ ({x} : Finset V) → g v = a₀) =
          {Function.update (fun _ ↦ a₀) x a} := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and,
          and_self]
        refine ⟨fun ⟨hx, hne⟩ ↦ funext fun v ↦ ?_, fun h ↦ by
          subst h; exact ⟨Function.update_self _ _ _, fun v hv ↦ Function.update_of_ne hv _ _⟩⟩
        by_cases hv : v = x <;> [rw [hv, hx, Function.update_self];
          rw [Function.update_of_ne hv, hne v hv]]
      rw [hdom, Finset.sum_singleton, Finset.prod_empty, mul_one,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, Function.update_self]
    · have hemp : Finset.univ.filter (fun g : V → α ↦
            (g x = a ∧ g x = c) ∧ ∀ v, v ∉ ({x} : Finset V) → g v = a₀) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun g hg ↦
          hac (((Finset.mem_filter.mp hg).2.1.1).symm.trans (Finset.mem_filter.mp hg).2.1.2)
      rw [hemp, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hac, mul_zero]
  | n + 1, y, hdist, a, c => by
    have hyx : y ≠ x := by rintro rfl; simp at hdist
    let y' := hG.treeParent x y; have hchild := hG.isChild_treeParent hyx
    have hconcat : hG.uniquePath x y = (hG.uniquePath x y').concat hchild.adj :=
      hG.isAcyclic.path_concat (hG.uniquePath_isPath x y') (hG.uniquePath_isPath x y)
        hchild.adj hchild.isAncestor
    have hdist' : G.dist x y' = n := by
      have hlen := hG.vertexLength_treeParent_add_one hyx
      change G.dist x y' + 1 = G.dist x y at hlen; omega
    have hw_eq : treeEvolutionaryDist hG b x y = treeEvolutionaryDist hG b x y' + b y' y := by
      rw [treeEvolutionaryDist_apply, treeEvolutionaryDist_apply, hconcat, Walk.weight_concat]
    let K := (hG.uniquePath x y).support.toFinset
    let K' := (hG.uniquePath x y').support.toFinset
    have hy_notK' : y ∉ K' := by
      have hnd := (hG.uniquePath_isPath x y).support_nodup
      rw [hconcat, Walk.support_concat, List.nodup_append] at hnd
      exact fun hm ↦ hnd.2.2 y (List.mem_toFinset.mp hm) y (List.mem_singleton_self y) rfl
    have hK_eq : K = insert y K' := by ext v; simp [K, K', hconcat, Walk.support_concat]
    have hKer_eq : K.erase x = insert y (K'.erase x) := by rw [hK_eq, Finset.erase_insert_of_ne hyx]
    have hy_not_Ker' : y ∉ K'.erase x := fun h ↦ hy_notK' (Finset.mem_of_mem_erase h)
    have hK'_par : ∀ v ∈ K'.erase x, hG.treeParent x v ≠ y := fun v hv heq ↦ by
      obtain ⟨hvx, hvK'⟩ := Finset.mem_erase.mp hv
      have ha := hG.isAncestor_trans (hG.treeParent_isAncestor hvx) (List.mem_toFinset.mp hvK')
      rw [heq] at ha; exact hy_notK' (List.mem_toFinset.mpr ha)
    let dom := Finset.univ.filter (fun g : V → α ↦ (g x = a ∧ g y = c) ∧ ∀ v ∉ K, g v = a₀)
    let W (s : Finset V) (g : V → α) : ℝ := M.π (g x) * ∏ v ∈ s,
      M.transitionProb (b (hG.treeParent x v) v) (g (hG.treeParent x v)) (g v)
    change ∑ g ∈ dom, W (K.erase x) g = _
    rw [← Finset.sum_fiberwise_of_maps_to (s := dom) (t := Finset.univ)
      (g := fun g ↦ g y') (fun _ _ ↦ Finset.mem_univ _)]
    have hstep : ∀ d : α, (∑ g ∈ dom.filter (fun g ↦ g y' = d), W (K.erase x) g) =
        (M.π a * M.transitionProb (treeEvolutionaryDist hG b x y') a d) *
          M.transitionProb (b y' y) d c := fun d ↦ by
      rw [show dom.filter (fun g ↦ g y' = d) = Finset.univ.filter (fun g : V → α ↦
          (g x = a ∧ g y' = d) ∧ g y = c ∧ ∀ v ∉ insert y K', g v = a₀) by
          ext g; simp only [dom, hK_eq, Finset.mem_filter]; tauto,
        sum_filter_update_eq hy_notK' a₀ c (fun g ↦ g x = a ∧ g y' = d)
        (fun g d₀ ↦ by rw [Function.update_of_ne hyx.symm, Function.update_of_ne hchild.ne])
        _ (fun g' ↦ W (K'.erase x) g' * M.transitionProb (b y' y) d c)]
      · rw [← Finset.sum_mul, sum_path_sitePatternProb_aux M hG b x a₀ n y' hdist' a d]
      · intro g ⟨_, hgy'⟩ _; dsimp only [W]
        rw [hKer_eq, Finset.prod_insert hy_not_Ker', show hG.treeParent x y = y' from rfl,
          Function.update_of_ne hyx.symm, Function.update_of_ne hchild.ne,
          Function.update_self, hgy', Finset.prod_congr rfl fun v hv ↦ by
            rw [Function.update_of_ne (hK'_par v hv),
              Function.update_of_ne (by rintro rfl; exact hy_not_Ker' hv)]]; ring
    rw [Finset.sum_congr rfl fun d _ ↦ hstep d, hw_eq, M.transitionProb_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
/-- **Pairwise site distribution** (`lem:pairs`): for any vertices `x, y : V`, states `a, c : α`,
and root `r : V`, the marginal probability that `g x = a` and `g y = c` equals
`M.π a * M.transitionProb (treeEvolutionaryDist hG b x y) a c`. -/
theorem sum_sitePatternProb_filter_pair [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb_symm : ∀ u v, G.Adj u v → b u v = b v u) (r x y : V) (a c : α) :
    (by classical exact
      ∑ g ∈ Finset.univ.filter (fun g : V → α ↦ g x = a ∧ g y = c),
        sitePatternProb M hG b r g) =
      M.π a * M.transitionProb (treeEvolutionaryDist hG b x y) a c := by
  classical
  obtain ⟨a₀⟩ := M.nonempty; let K := (hG.uniquePath x y).support.toFinset
  have hxK : x ∈ K := List.mem_toFinset.mpr (hG.uniquePath x y).start_mem_support
  have hyK : y ∈ K := List.mem_toFinset.mpr (hG.uniquePath x y).end_mem_support
  rw [sum_sitePatternProb_filter_eq_closed M hG hb_symm r x K hxK
    (fun v hv hvx ↦ List.mem_toFinset.mpr (hG.isAncestor_trans (hG.treeParent_isAncestor hvx)
      (List.mem_toFinset.mp hv))) (fun g : V → α ↦ g x = a ∧ g y = c)
    (fun g₁ g₂ h ↦ by rw [h x hxK, h y hyK]) a₀]
  exact sum_path_sitePatternProb_aux M hG b x a₀ (G.dist x y) y rfl a c
/-- Most recent common ancestor (MRCA) of `x` and `y` in `G` rooted at `r`. -/
noncomputable def treeMRCA {G : SimpleGraph V} (hG : G.IsTree) (r x y : V) : V := by
  classical exact (Finset.exists_max_image (hG.ancestorFinset r x ∩ hG.ancestorFinset r y)
    (G.vertexLength r) ⟨r, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩).choose
private lemma treeMRCA_spec {G : SimpleGraph V} (hG : G.IsTree) (r x y : V) :
    hG.IsAncestor r (treeMRCA hG r x y) x ∧ hG.IsAncestor r (treeMRCA hG r x y) y ∧
      ∀ z, hG.IsAncestor r z x → hG.IsAncestor r z y →
        G.vertexLength r z ≤ G.vertexLength r (treeMRCA hG r x y) := by
  classical
  have hs := (Finset.exists_max_image (hG.ancestorFinset r x ∩ hG.ancestorFinset r y)
    (G.vertexLength r) ⟨r, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩).choose_spec
  exact ⟨hG.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hs.1).1,
    hG.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hs.1).2,
    fun z hzx hzy ↦ hs.2 z (Finset.mem_inter.mpr
      ⟨hG.mem_ancestorFinset_iff.mpr hzx, hG.mem_ancestorFinset_iff.mpr hzy⟩)⟩
/-- `treeMRCA hG r x y` is an ancestor of `x` relative to root `r`. -/
theorem treeMRCA_isAncestor_left {G : SimpleGraph V} (hG : G.IsTree) (r x y : V) :
    hG.IsAncestor r (treeMRCA hG r x y) x := (treeMRCA_spec hG r x y).1
/-- `treeMRCA hG r x y` is an ancestor of `y` relative to root `r`. -/
theorem treeMRCA_isAncestor_right {G : SimpleGraph V} (hG : G.IsTree) (r x y : V) :
    hG.IsAncestor r (treeMRCA hG r x y) y := (treeMRCA_spec hG r x y).2.1
/-- Any common ancestor of `x` and `y` relative to `r` has depth at most that of `treeMRCA`. -/
theorem vertexLength_le_treeMRCA {G : SimpleGraph V} (hG : G.IsTree) {r x y z : V}
    (hzx : hG.IsAncestor r z x) (hzy : hG.IsAncestor r z y) :
    G.vertexLength r z ≤ G.vertexLength r (treeMRCA hG r x y) :=
  (treeMRCA_spec hG r x y).2.2 z hzx hzy
/-- `treeMRCA hG r x y` lies on the unique path between `x` and `y`. -/
theorem treeMRCA_mem_uniquePath_support {G : SimpleGraph V} (hG : G.IsTree) (r x y : V) :
    treeMRCA hG r x y ∈ (hG.uniquePath x y).support := by
  let m := treeMRCA hG r x y; let p := hG.uniquePath x m; let q := hG.uniquePath m y
  have hdisj : ∀ z, z ∈ p.support → z ∈ q.support → z = m := fun z hzp hzq ↦ by
    dsimp only [p] at hzp
    rw [← hG.uniquePath_reverse m x, Walk.support_reverse, List.mem_reverse] at hzp
    have hanc : ∀ {u : V}, hG.IsAncestor r m u → z ∈ (hG.uniquePath m u).support →
        hG.IsAncestor r m z ∧ hG.IsAncestor r z u := fun {u} hmu hzu ↦ by
      have hconcat : ((hG.uniquePath r m).append (hG.uniquePath m z)).append (hG.uniquePath z u) =
          hG.uniquePath r u := by
        rw [← Walk.append_assoc, hG.uniquePath_append_of_mem_support hzu,
          hG.uniquePath_append_of_mem_support hmu]
      have hpath_rz : ((hG.uniquePath r m).append (hG.uniquePath m z)).IsPath := by
        have hpa := hconcat ▸ hG.uniquePath_isPath r u
        rw [Walk.isPath_def] at hpa ⊢; rw [Walk.support_append] at hpa
        exact hpa.sublist (List.sublist_append_left _ _)
      refine ⟨?_, ?_⟩
      · rw [IsTree.isAncestor_def, ← hG.uniquePath_eq_of_isPath hpath_rz]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (hG.uniquePath r m).end_mem_support)
      · rw [IsTree.isAncestor_def, ← hconcat]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inr (hG.uniquePath z u).start_mem_support)
    obtain ⟨hmz, hzx⟩ := hanc (treeMRCA_isAncestor_left hG r x y) hzp
    obtain ⟨_, hzy⟩ := hanc (treeMRCA_isAncestor_right hG r x y) hzq
    have hle : G.vertexLength r z ≤ G.vertexLength r m := vertexLength_le_treeMRCA hG hzx hzy
    by_contra hzm; have hlt := hG.vertexLength_lt_of_isAncestor_ne hmz (Ne.symm hzm); omega
  have hpq_nodup : (p.append q).support.Nodup := by
    rw [Walk.support_append, List.nodup_append]
    refine ⟨(hG.uniquePath_isPath x m).support_nodup,
      (hG.uniquePath_isPath m y).support_nodup.sublist (List.tail_sublist q.support),
      fun z hzp z' hzq heq ↦ ?_⟩
    subst heq; have hzm := hdisj z hzp (List.mem_of_mem_tail hzq); subst hzm
    have hq_nd := (hG.uniquePath_isPath m y).support_nodup
    have hcons : ∀ {u v : V} (w : G.Walk u v), w.support = u :: w.support.tail := fun w ↦ by
      cases w <;> simp
    rw [hcons q, List.nodup_cons] at hq_nd; exact hq_nd.1 hzq
  rw [← hG.uniquePath_eq_of_isPath (by rw [Walk.isPath_def]; exact hpq_nodup)]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inr q.start_mem_support)
/-- **MRCA splitting form of `lem:pairs`**: splitting the geodesic between `x` and `y` at
`m = treeMRCA hG r x y` expresses the pairwise distribution via transitions out of `m`. -/
theorem sum_sitePatternProb_filter_pair_eq_mrca [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb_symm : ∀ u v, G.Adj u v → b u v = b v u) (r x y : V) (a c : α) :
    (by classical exact
      ∑ g ∈ Finset.univ.filter (fun g : V → α ↦ g x = a ∧ g y = c),
        sitePatternProb M hG b r g) =
      ∑ d : α,
        M.π d * M.transitionProb (treeEvolutionaryDist hG b (treeMRCA hG r x y) x) d a *
          M.transitionProb (treeEvolutionaryDist hG b (treeMRCA hG r x y) y) d c := by
  let m := treeMRCA hG r x y
  have hdist : treeEvolutionaryDist hG b x y =
      treeEvolutionaryDist hG b m x + treeEvolutionaryDist hG b m y := by
    rw [treeEvolutionaryDist_apply, treeEvolutionaryDist_apply, treeEvolutionaryDist_apply,
      ← hG.uniquePath_append_of_mem_support (treeMRCA_mem_uniquePath_support hG r x y),
      Walk.weight_append, ← hG.uniquePath_reverse x m,
      walk_weight_reverse_of_adj_symm hb_symm (hG.uniquePath x m)]
  rw [sum_sitePatternProb_filter_pair M hG hb_symm r x y a c, hdist,
    mrca_transitionProb_identity M]
end PairwiseDistributions

/-! ### 4. Expected Log-Likelihood, Entropic Likelihood, Affine BME, and Erratum 2 -/
section TreeEntropyAndBME
variable {α V : Type*} [Fintype α] [Fintype V]
/-- **Logarithmic factorization under nonnegative weights**: `p(g) log p(g)` splits into root
and edge log-transition terms even when factors vanish. -/
theorem sitePatternProb_mul_log_eq (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb_nn : ∀ u v, G.Adj u v → 0 ≤ b u v)
    (r : V) (g : V → α) :
    sitePatternProb M hG b r g * Real.log (sitePatternProb M hG b r g) =
      sitePatternProb M hG b r g * (Real.log (M.π (g r)) + (by
        classical exact ∑ v ∈ Finset.univ.erase r,
          Real.log (M.transitionProb (b (hG.treeParent r v) v)
            (g (hG.treeParent r v)) (g v)))) := by
  classical
  by_cases hp : sitePatternProb M hG b r g = 0
  · simp [hp]
  · have hpos : 0 < sitePatternProb M hG b r g :=
      (sitePatternProb_nonneg M hG hb_nn r g).lt_of_ne' hp
    have hprod_pos : 0 < ∏ v ∈ Finset.univ.erase r,
        M.transitionProb (b (hG.treeParent r v) v) (g (hG.treeParent r v)) (g v) :=
      pos_of_mul_pos_right (sitePatternProb_apply M hG b r g ▸ hpos) (M.stationary_pos (g r)).le
    congr 1; rw [sitePatternProb_apply, Real.log_mul (M.stationary_pos (g r)).ne' hprod_pos.ne',
      Real.log_prod fun v hv h0 ↦ hprod_pos.ne' (Finset.prod_eq_zero hv h0)]
private lemma sum_erase_root_eq_sum_edgeFinset {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    (f : V → V → ℝ) (hf_symm : ∀ u v, f u v = f v u) :
    (by classical exact ∑ v ∈ Finset.univ.erase r, f (hG.treeParent r v) v) =
      (by classical exact ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf_symm⟩ e) := by
  classical
  refine Finset.sum_bij (fun v _ ↦ s(hG.treeParent r v, v))
    (fun v hv ↦ mem_edgeFinset.mpr (hG.adj_treeParent (Finset.ne_of_mem_erase hv))) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro v₁ hv₁ v₂ hv₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · have hlen1 := hG.vertexLength_treeParent_add_one (Finset.ne_of_mem_erase hv₁)
      have hlen2 := hG.vertexLength_treeParent_add_one (Finset.ne_of_mem_erase hv₂)
      rw [h1, h2] at hlen1; omega
  · intro e he; refine Sym2.ind (fun u v huv ↦ ?_) e he
    rcases hG.adj_iff_isChild_or_isChild.mp (mem_edgeFinset.mp huv) with h | h
    · exact ⟨v, Finset.mem_erase.mpr ⟨h.ne_root, Finset.mem_univ v⟩,
        by rw [hG.isAncestor_treeParent_of_isChild h]⟩
    · exact ⟨u, Finset.mem_erase.mpr ⟨h.ne_root, Finset.mem_univ u⟩,
        by rw [hG.isAncestor_treeParent_of_isChild h, Sym2.eq_swap]⟩
/-- **Exact rooted tree-entropy identity** (`eq:entexact`, rooted form). -/
theorem treeExpectedLogLikelihood_eq_neg_stationaryEntropy_sub_sum_rooted_branchEntropy
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb_nn : ∀ u v, G.Adj u v → 0 ≤ b u v) (hb_symm : ∀ u v, G.Adj u v → b u v = b v u)
    (r : V) :
    treeExpectedLogLikelihood M hG b r = -M.stationaryEntropy - (by
      classical exact ∑ v ∈ Finset.univ.erase r,
        M.branchEntropy (b (hG.treeParent r v) v)) := by
  classical
  rw [treeExpectedLogLikelihood_def]
  have hlog := Finset.sum_congr rfl fun g (_ : g ∈ (Finset.univ : Finset (V → α))) ↦
    sitePatternProb_mul_log_eq M hG hb_nn r g
  simp_rw [mul_add, Finset.mul_sum] at hlog; rw [hlog, Finset.sum_add_distrib]
  have hroot : (∑ g : V → α, sitePatternProb M hG b r g * Real.log (M.π (g r))) =
      -M.stationaryEntropy := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun g : V → α ↦ g r) (fun _ _ ↦ Finset.mem_univ _), M.stationaryEntropy_def, neg_neg]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2],
      ← Finset.sum_mul, sum_sitePatternProb_filter_vertex M hG hb_symm r r a]
  have hedges :
      (∑ g : V → α, ∑ v ∈ Finset.univ.erase r, sitePatternProb M hG b r g *
          Real.log (M.transitionProb (b (hG.treeParent r v) v) (g (hG.treeParent r v)) (g v))) =
        -∑ v ∈ Finset.univ.erase r, M.branchEntropy (b (hG.treeParent r v) v) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    let u := hG.treeParent r v
    have hdist_uv : treeEvolutionaryDist hG b u v = b u v := by
      rw [treeEvolutionaryDist_apply, ← hG.uniquePath_eq_of_isPath
        (Walk.IsPath.of_adj (hG.adj_treeParent (Finset.ne_of_mem_erase hv)))]; simp
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset α) ×ˢ Finset.univ) (g := fun g : V → α ↦ (g u, g v))
      (fun _ _ ↦ by simp), Finset.sum_product, M.branchEntropy_def, neg_neg]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_congr rfl fun g hg ↦ by
        obtain ⟨hgu, hgv⟩ := Prod.mk.inj (Finset.mem_filter.mp hg).2; rw [hgu, hgv],
      ← Finset.sum_mul, show Finset.univ.filter (fun g : V → α ↦ (g u, g v) = (a, c)) =
        Finset.univ.filter (fun g : V → α ↦ g u = a ∧ g v = c) by ext g; simp [Prod.ext_iff],
      sum_sitePatternProb_filter_pair M hG hb_symm r u v a c, hdist_uv]
  rw [hroot, hedges, sub_eq_add_neg]
/-- **Exact tree-entropy identity** (`eq:entexact`): `treeExpectedLogLikelihood M hG b r`
equals `-M.stationaryEntropy` minus the sum of edge branch entropies. -/
theorem treeExpectedLogLikelihood_eq_neg_stationaryEntropy_sub_sum_branchEntropy
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb_nn : ∀ u v, G.Adj u v → 0 ≤ b u v) (hb_symm : ∀ u v, b u v = b v u) (r : V) :
    treeExpectedLogLikelihood M hG b r = -M.stationaryEntropy - (by
      classical exact ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ M.branchEntropy (b u v),
          fun u v ↦ congrArg M.branchEntropy (hb_symm u v)⟩ e) := by
  rw [treeExpectedLogLikelihood_eq_neg_stationaryEntropy_sub_sum_rooted_branchEntropy
    M hG hb_nn (fun u v _ ↦ hb_symm u v) r]
  exact congrArg (-M.stationaryEntropy - ·) (sum_erase_root_eq_sum_edgeFinset hG r
    (fun u v ↦ M.branchEntropy (b u v)) fun u v ↦ congrArg M.branchEntropy (hb_symm u v))
/-- Multi-site version of the exact tree-entropy identity (`eq:entexact`). -/
theorem multiSiteTreeExpectedLogLikelihood_eq_neg_stationaryEntropy_sub_sum_branchEntropy
    (N : ℕ) (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree)
    {b : V → V → ℝ} (hb_nn : ∀ u v, G.Adj u v → 0 ≤ b u v) (hb_symm : ∀ u v, b u v = b v u)
    (r : V) :
    multiSiteTreeExpectedLogLikelihood N M hG b r = -(N : ℝ) * M.stationaryEntropy -
      (N : ℝ) * (by
        classical exact ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ M.branchEntropy (b u v),
            fun u v ↦ congrArg M.branchEntropy (hb_symm u v)⟩ e) := by
  rw [multiSiteTreeExpectedLogLikelihood_def,
    treeExpectedLogLikelihood_eq_neg_stationaryEntropy_sub_sum_branchEntropy M hG hb_nn hb_symm r]
  ring
/-- Equality between `entropicLikelihood` and `-(N : ℝ) * G.bmeTreeLength dS`. -/
theorem entropicLikelihood_eq_neg_mul_bmeTreeLength (N : ℕ) (G : SimpleGraph V) (dS : V → V → ℝ) :
    entropicLikelihood N G dS = -(N : ℝ) * G.bmeTreeLength dS := by
  classical rw [entropicLikelihood_apply, bmeTreeLength_def]
/-- **Entropic likelihood on exact tree entropic distances** (`eq:bmeobj`): on an unrooted
binary tree `G`, `entropicLikelihood N G (treeEntropicDist M hG.isTree b)` equals `-N` times the
sum of edge branch entropies. -/
theorem entropicLikelihood_treeEntropicDist_eq_neg_mul_sum_edge_branchEntropy
    (N : ℕ) (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsUnrootedBinaryTree) {b : V → V → ℝ} (hb_symm : ∀ u v, b u v = b v u) :
    entropicLikelihood N G (treeEntropicDist M hG.isTree b) =
      -(N : ℝ) * (by
        classical exact ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ M.branchEntropy (b u v),
            fun u v ↦ congrArg M.branchEntropy (hb_symm u v)⟩ e) := by
  classical
  rw [entropicLikelihood_eq_neg_mul_bmeTreeLength,
    bmeTreeLength_congr fun i _ j _ _ ↦ treeEntropicDist_apply M hG.isTree b i j,
    hG.bmeTreeLength_uniquePath_weight (fun x y ↦ M.branchEntropy (b x y))
      fun x y ↦ congrArg M.branchEntropy (hb_symm x y)]
/-- **Exact bridge between `multiSiteTreeExpectedLogLikelihood` and `entropicLikelihood`** on an
unrooted binary tree `G` with nonnegative edge-symmetric branch lengths. -/
theorem multiSiteTreeExpectedLogLikelihood_eq_neg_mul_stationaryEntropy_add_entropicLikelihood
    (N : ℕ) (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsUnrootedBinaryTree) {b : V → V → ℝ}
    (hb_nn : ∀ u v, G.Adj u v → 0 ≤ b u v) (hb_symm : ∀ u v, G.Adj u v → b u v = b v u)
    (r : V) :
    multiSiteTreeExpectedLogLikelihood N M hG.isTree b r =
      -(N : ℝ) * M.stationaryEntropy + entropicLikelihood N G (treeEntropicDist M hG.isTree b) := by
  classical
  let b' : V → V → ℝ := fun u v ↦ if G.Adj u v then b u v else 0
  have hb'_nn : ∀ u v, G.Adj u v → 0 ≤ b' u v := fun u v h ↦ by simpa [b', h] using hb_nn u v h
  have hb'_symm : ∀ u v, b' u v = b' v u := fun u v ↦ by
    by_cases h : G.Adj u v
    · simp [b', h, h.symm, hb_symm u v h]
    · simp [b', h, mt Adj.symm h]
  have hsite : sitePatternProb M hG.isTree b r = sitePatternProb M hG.isTree b' r := by
    funext g; simp only [sitePatternProb_apply]; congr 1
    exact Finset.prod_congr rfl fun v hv ↦ by
      simp [b', hG.isTree.adj_treeParent (Finset.ne_of_mem_erase hv)]
  have hdist_eq : treeEntropicDist M hG.isTree b = treeEntropicDist M hG.isTree b' := by
    funext u v; simp only [treeEntropicDist_apply]
    induction hG.isTree.uniquePath u v with
    | nil => simp
    | cons hadj _ ih => simp [b', hadj, ih]
  rw [multiSiteTreeExpectedLogLikelihood_def, treeExpectedLogLikelihood_def, hsite,
    ← treeExpectedLogLikelihood_def, ← multiSiteTreeExpectedLogLikelihood_def, hdist_eq,
    multiSiteTreeExpectedLogLikelihood_eq_neg_stationaryEntropy_sub_sum_branchEntropy
      N M hG.isTree hb'_nn hb'_symm r,
    entropicLikelihood_treeEntropicDist_eq_neg_mul_sum_edge_branchEntropy N M hG hb'_symm]
  ring
/-- **Repaired affine BME identity**: if `dS i j = a + b₀ * D i j` on distinct leaves,
`entropicLikelihood N G dS = -(N : ℝ) * b₀ * G.bmeTreeLength D -
(N : ℝ) * ((G.leafFinset.card : ℝ) / 2) * a`. -/
theorem entropicLikelihood_affine_eq (N : ℕ) {G : SimpleGraph V} (hG : G.IsUnrootedBinaryTree)
    {a b₀ : ℝ} {dS D : V → V → ℝ}
    (hdS : ∀ i ∈ G.leafFinset, ∀ j ∈ G.leafFinset, i ≠ j → dS i j = a + b₀ * D i j) :
    entropicLikelihood N G dS =
      -(N : ℝ) * b₀ * G.bmeTreeLength D - (N : ℝ) * ((G.leafFinset.card : ℝ) / 2) * a := by
  rw [entropicLikelihood_eq_neg_mul_bmeTreeLength,
    bmeTreeLength_congr hdS, bmeTreeLength_affine_of_isUnrootedBinaryTree hG a b₀ D]; ring
/-- **BME optimality equivalence**: for unrooted binary trees on the same leaf set (`N > 0`,
`b₀ > 0`), maximizing `entropicLikelihood` under `dS = a + b₀ * D` is equivalent to minimizing
`bmeTreeLength D`. -/
theorem entropicLikelihood_bme_optimality_iff {N : ℕ} (hN : 0 < N) {a b₀ : ℝ} (hb₀ : 0 < b₀)
    {G₁ G₂ : SimpleGraph V} (hG₁ : G₁.IsUnrootedBinaryTree) (hG₂ : G₂.IsUnrootedBinaryTree)
    (hleaf : G₁.leafFinset = G₂.leafFinset) {dS D : V → V → ℝ}
    (hdS : ∀ i ∈ G₁.leafFinset, ∀ j ∈ G₁.leafFinset, i ≠ j → dS i j = a + b₀ * D i j) :
    entropicLikelihood N G₁ dS ≤ entropicLikelihood N G₂ dS ↔
      G₂.bmeTreeLength D ≤ G₁.bmeTreeLength D := by
  have hdS₂ : ∀ i ∈ G₂.leafFinset, ∀ j ∈ G₂.leafFinset, i ≠ j → dS i j = a + b₀ * D i j :=
    fun i hi j hj hij ↦ hdS i (hleaf ▸ hi) j (hleaf ▸ hj) hij
  rw [entropicLikelihood_affine_eq N hG₁ hdS, entropicLikelihood_affine_eq N hG₂ hdS₂, hleaf]
  have hNpos : (0 : ℝ) < (N : ℝ) * b₀ := mul_pos (Nat.cast_pos.mpr hN) hb₀
  exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hNpos,
    fun h ↦ by have := mul_le_mul_of_nonneg_left h hNpos.le; linarith⟩
/-- **Erratum counterexample on the four-leaf quartet tree**: on `doubleStar 2 2` with
`N = 1`, `a = 1`, and `b₀ = 0`, `entropicLikelihood` evaluates to `-2`, refuting both `+ a`
and `- N * a` formulas missing the Kraft-sum factor `|leafFinset| / 2 = 2`. -/
theorem entropicLikelihood_affine_mainText_eq_310_counterexample :
    (doubleStar 2 2).IsUnrootedBinaryTree ∧ (doubleStar 2 2).leafFinset.card = 4 ∧
    entropicLikelihood 1 (doubleStar 2 2) (fun _ _ ↦ 1) = -2 ∧
    entropicLikelihood 1 (doubleStar 2 2) (fun _ _ ↦ 1) ≠
      -(0 : ℝ) * (doubleStar 2 2).bmeTreeLength (fun _ _ ↦ 0) + 1 ∧
    entropicLikelihood 1 (doubleStar 2 2) (fun _ _ ↦ 1) ≠
      -(1 : ℝ) * (0 : ℝ) * (doubleStar 2 2).bmeTreeLength (fun _ _ ↦ 0) - 1 := by
  have htree := isUnrootedBinaryTree_doubleStar_two_two
  have hcard := card_leafFinset_doubleStar_two_two
  have hent : entropicLikelihood 1 (doubleStar 2 2) (fun _ _ ↦ 1) = -2 := by
    rw [entropicLikelihood_affine_eq 1 htree (a := 1) (b₀ := 0) (D := fun _ _ ↦ 0)
      (fun _ _ _ _ _ ↦ by norm_num), hcard]; norm_num
  refine ⟨htree, hcard, hent, ?_, ?_⟩ <;> rw [hent] <;> norm_num
end TreeEntropyAndBME

end Papers.arxiv_2502_04067
