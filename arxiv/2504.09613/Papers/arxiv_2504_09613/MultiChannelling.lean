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

public import Papers.arxiv_2504_09613.Defs
public import Papers.arxiv_2504_09613.DoubleTriangle
public import PaperLib.Combinatorics.Graph.LoopLaplacian

/-!
# Section 4 Topology Examples and Section 6 Multi-Channelling

Formalizes the Section 4 triangle and double-triangle topology examples (`feynsamp.tex:569-609`),
the Section 6 multi-channelling partition of unity and simultaneous propagator vanishing theorem
(`feynsamp.tex:973-985`), and a joint non-vacuity realization on the Section 4 triangle graph,
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_09613

open Set Matrix
open scoped Graph

/-! ### 1. Section 4 Topology Examples -/

section Section4Examples

/-- The 3-vertex, 3-edge triangle graph (`0=(0,1), 1=(1,2), 2=(2,0)`). -/
def triGraph : Graph (Fin 3) (Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    let p : Fin 3 × Fin 3 := ![(0, 1), (1, 2), (2, 0)] e
    (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink _ := ⟨fun _ ↦ ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Unfolding characterization of `triGraph`. -/
theorem triGraph_def : triGraph = {
    vertexSet := Set.univ
    edgeSet := Set.univ
    IsLink := fun (e : Fin 3) (u v : Fin 3) ↦
      let p : Fin 3 × Fin 3 := ![(0, 1), (1, 2), (2, 0)] e
      (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)
    isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
    eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    edge_mem_iff_exists_isLink := fun _ ↦ ⟨fun _ ↦ ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
    left_mem_of_isLink := fun _ _ _ _ ↦ trivial } :=
  Graph.ext (by rw [triGraph]) fun _ _ _ ↦ by rw [triGraph]

@[simp] theorem triGraph_vertexSet : V(triGraph) = Set.univ := by rw [triGraph]
@[simp] theorem triGraph_edgeSet : E(triGraph) = Set.univ := by rw [triGraph]

/-- Loop-edge routing matrix `M = ![1, 1, 1]ᵀ` for `triGraph`. -/
def triM : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Unfolding characterization of `triM`. -/
theorem triM_def : triM = Matrix.of (fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ)) := by rw [triM]

/-- Edge external momentum shifts `![0, p₁, p₁ - p₂]` for the Section 4 triangle. -/
def triEdgeMom (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, p₁, p₁ - p₂]

/-- Unfolding characterization of `triEdgeMom`. -/
theorem triEdgeMom_def (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    triEdgeMom p₁ p₂ = ![0, p₁, p₁ - p₂] := by funext e; rw [triEdgeMom]

/-- Triangle topology has `1` loop and `superficialDeg = 1 > 0` for `D = 2, ν ≡ 2/3`. -/
theorem tri_superficialDeg :
    triGraph.Connected ∧ triGraph.cyclomaticNumber = 1 ∧
      superficialDeg triGraph 2 (fun _ ↦ 2 / 3) = 1 ∧
      0 < superficialDeg triGraph 2 (fun _ ↦ 2 / 3) := by
  have r01 : triGraph.Reachable 0 1 :=
    Graph.IsLink.reachable (e := 0) (by rw [triGraph]; exact .inl ⟨rfl, rfl⟩)
  have r12 : triGraph.Reachable 1 2 :=
    Graph.IsLink.reachable (e := 1) (by rw [triGraph]; exact .inl ⟨rfl, rfl⟩)
  have hr0 : ∀ v : Fin 3, triGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Graph.Reachable.refl (by simp)
    · exact r01
    · exact r01.trans r12
  have hconn : triGraph.Connected := Graph.connected_iff_forall_reachable.mpr
    ⟨⟨0, by simp⟩, fun x y _ _ ↦ (hr0 x).symm.trans (hr0 y)⟩
  have hcyc : triGraph.cyclomaticNumber = 1 := by
    have h := triGraph.ncard_vertexSet_add_cyclomaticNumber
    rw [Graph.componentCount_eq_one_iff.mpr hconn, triGraph_vertexSet, triGraph_edgeSet] at h
    simp_rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    omega
  have hω : superficialDeg triGraph 2 (fun _ ↦ 2 / 3) = 1 := by
    rw [superficialDeg_def, triGraph_edgeSet, hcyc,
      finsum_mem_eq_finite_toFinset_sum _ Set.finite_univ, Set.Finite.toFinset_univ,
      Fin.sum_univ_three]
    norm_num
  exact ⟨hconn, hcyc, hω, hω ▸ one_pos⟩

/-- Section 4 triangle singularities occur only at `k = ![0,0]`, `![-3,-4]`, `![-9,-11]`. -/
theorem tri_propagators_vanish_iff (k : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-6, -7]
    (∃ e : Fin 3, propagator triM (triEdgeMom p₁ p₂) 0 e k = 0) ↔
      k 0 = WithLp.toLp 2 ![0, 0] ∨ k 0 = WithLp.toLp 2 ![-3, -4] ∨
        k 0 = WithLp.toLp 2 ![-9, -11] := by
  intro p₁ p₂
  have hprop (e : Fin 3) :
      propagator triM (triEdgeMom p₁ p₂) 0 e k = 0 ↔ k 0 + triEdgeMom p₁ p₂ e = 0 := by
    rw [propagator_apply, Pi.zero_apply, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff,
      norm_eq_zero, triM_def, Fin.sum_univ_one]
    simp
  simp_rw [hprop, triEdgeMom_def, add_eq_zero_iff_eq_neg]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, ?_⟩
  · fin_cases e
    · exact Or.inl (by rw [he]; ext i; fin_cases i <;> simp)
    · exact Or.inr (Or.inl (by rw [he]; ext i; fin_cases i <;> simp [p₁]))
    · exact Or.inr (Or.inr (by rw [he]; ext i; fin_cases i <;> simp [p₁, p₂] <;> norm_num))
  · rintro (h | h | h)
    · exact ⟨0, by rw [h]; ext i; fin_cases i <;> simp⟩
    · exact ⟨1, by rw [h]; ext i; fin_cases i <;> simp [p₁]⟩
    · exact ⟨2, by rw [h]; ext i; fin_cases i <;> simp [p₁, p₂] <;> norm_num⟩

/-- Section 4 double-triangle masses (`m₀` on `(0,2)` and `(2,3)`, massless on `0,2,3`). -/
def dtMassSec4 (m₀ : ℝ) : Fin 5 → ℝ := fun e ↦ if e = 1 ∨ e = 4 then m₀ else 0

/-- Unfolding characterization of `dtMassSec4`. -/
theorem dtMassSec4_def (m₀ : ℝ) :
    dtMassSec4 m₀ = fun e ↦ if e = 1 ∨ e = 4 then m₀ else 0 := by funext e; rw [dtMassSec4]

/-- Section 4 double-triangle topology (`D = 1`, `ν ≡ 3/10`): `ω₀ = 1/2 > 0`, massive edges `1,4`
never vanish, massless edges `0,2,3` vanish iff `k = 0`, `k = l`, `l = 0` (at most 3 vanish). -/
theorem dtSec4_example (m₀ : ℝ) (hm₀ : m₀ ≠ 0) :
    let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let ν : Fin 5 → ℝ := fun _ ↦ 3 / 10
    superficialDeg dtGraph 1 ν = 1 / 2 ∧ 0 < superficialDeg dtGraph 1 ν ∧
      ∀ kl : Fin 2 → EuclideanSpace ℝ (Fin 1),
        propagator dtM (dtEdgeMom p₁) (dtMassSec4 m₀) 1 kl ≠ 0 ∧
        propagator dtM (dtEdgeMom p₁) (dtMassSec4 m₀) 4 kl ≠ 0 ∧
        (propagator dtM (dtEdgeMom p₁) (dtMassSec4 m₀) 0 kl = 0 ↔ kl 0 = 0) ∧
        (propagator dtM (dtEdgeMom p₁) (dtMassSec4 m₀) 3 kl = 0 ↔ kl 1 = 0) ∧
        (propagator dtM (dtEdgeMom p₁) (dtMassSec4 m₀) 2 kl = 0 ↔ kl 0 = kl 1) ∧
        {e : Fin 5 | propagator dtM (dtEdgeMom p₁) (dtMassSec4 m₀) e kl = 0}.ncard ≤ 3 := by
  intro p₁ ν
  have hω : superficialDeg dtGraph 1 ν = 1 / 2 := by
    rw [superficialDeg_def, dtGraph_edgeSet, dtGraph_cyclomaticNumber,
      finsum_mem_eq_finite_toFinset_sum _ Set.finite_univ, Set.Finite.toFinset_univ,
      Fin.sum_univ_five]
    norm_num [ν]
  refine ⟨hω, by rw [hω]; norm_num, fun kl ↦ ?_⟩
  have hm1 : dtMassSec4 m₀ 1 ≠ 0 := by rw [dtMassSec4_def]; simp [hm₀]
  have hm4 : dtMassSec4 m₀ 4 ≠ 0 := by rw [dtMassSec4_def]; simp [hm₀]
  have h1 := (propagator_pos_of_mass_ne_zero dtM (dtEdgeMom p₁) hm1 kl).ne'
  have h4 := (propagator_pos_of_mass_ne_zero dtM (dtEdgeMom p₁) hm4 kl).ne'
  have h0 : propagator dtM (dtEdgeMom p₁) (dtMassSec4 m₀) 0 kl = 0 ↔ kl 0 = 0 := by
    simp [propagator_apply, dtM_def, dtEdgeMom_def, dtMassSec4_def, Fin.sum_univ_two]
  have h3 : propagator dtM (dtEdgeMom p₁) (dtMassSec4 m₀) 3 kl = 0 ↔ kl 1 = 0 := by
    simp [propagator_apply, dtM_def, dtEdgeMom_def, dtMassSec4_def, Fin.sum_univ_two]
  have h2 : propagator dtM (dtEdgeMom p₁) (dtMassSec4 m₀) 2 kl = 0 ↔ kl 0 = kl 1 := by
    simp [propagator_apply, dtM_def, dtEdgeMom_def, dtMassSec4_def, Fin.sum_univ_two,
      add_neg_eq_zero]
  have hsub : {e : Fin 5 | propagator dtM (dtEdgeMom p₁) (dtMassSec4 m₀) e kl = 0} ⊆
      ({0, 2, 3} : Set (Fin 5)) := fun e he ↦ by
    fin_cases e <;> first | exact absurd he h1 | exact absurd he h4 | decide
  have hnc : {e : Fin 5 | propagator dtM (dtEdgeMom p₁) (dtMassSec4 m₀) e kl = 0}.ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq <| by
      rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
        Set.ncard_pair (by decide : (2 : Fin 5) ≠ 3)]
  exact ⟨h1, h4, h0, h3, h2, hnc⟩

end Section4Examples

/-! ### 2. Section 6: Multi-Channelling and Simultaneous Vanishing Theorem -/

section Section6MultiChannelling

/-- Eq. (42) (`feynsamp.tex:976-982`): multi-channelling weights over `G.spanningTreeSets` form a
partition of unity for any connected graph and strictly positive propagators `D_e > 0`. -/
theorem multiChannel_partition_of_unity {α β : Type*} (G : Graph α β) [Finite E(G)]
    (hG : G.Connected) (alpha : ℝ) {Dval : β → ℝ} (hD : ∀ e ∈ E(G), 0 < Dval e) :
    ∑ᶠ T ∈ G.spanningTreeSets,
      (∏ᶠ e ∈ E(G) \ T, (Dval e) ^ (-(alpha / 2))) /
        (∑ᶠ T' ∈ G.spanningTreeSets, ∏ᶠ e ∈ E(G) \ T', (Dval e) ^ (-(alpha / 2))) = 1 := by
  let denom := ∑ᶠ T' ∈ G.spanningTreeSets, ∏ᶠ e ∈ E(G) \ T', (Dval e) ^ (-(alpha / 2))
  have hne : G.spanningTreeSets.Nonempty := (Set.ncard_pos G.finite_spanningTreeSets).mp
    (G.spanningTreeCount_def ▸ hG.spanningTreeCount_pos)
  have hpos_term : ∀ T ∈ G.spanningTreeSets, 0 < ∏ᶠ e ∈ E(G) \ T, (Dval e) ^ (-(alpha / 2)) :=
    fun T _ ↦ by
      have hs := (Set.toFinite E(G)).sdiff (t := T)
      rw [finprod_mem_eq_finite_toFinset_prod _ hs]
      exact Finset.prod_pos fun e he ↦ Real.rpow_pos_of_pos (hD e (hs.mem_toFinset.mp he).1) _
  have hdenom_pos : 0 < denom := by
    rw [show denom = ∑ T' ∈ G.finite_spanningTreeSets.toFinset,
        ∏ᶠ e ∈ E(G) \ T', (Dval e) ^ (-(alpha / 2)) from
      finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets]
    exact Finset.sum_pos (fun T' hT' ↦ hpos_term T' (G.finite_spanningTreeSets.mem_toFinset.mp hT'))
      (G.finite_spanningTreeSets.toFinset_nonempty.mpr hne)
  rw [finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets, ← Finset.sum_div,
    ← finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets]
  exact div_self hdenom_pos.ne'

private lemma incidenceMatrix_mul_of_isUnimodularCycleBasis {α β ι : Type*} {G : Graph α β}
    [Fintype V(G)] [Fintype E(G)] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) : o.incidenceMatrix ℝ * M = 0 := by
  obtain ⟨hAM, _⟩ := (Graph.Orientation.isUnimodularCycleBasis_def _ _ _).mp hM
  ext v ℓ
  by_cases hv : v = v₀
  · have hv0' (e : E(G)) :
        o.incidenceMatrix ℝ v₀ e = -∑ w ∈ Finset.univ.erase v₀, o.incidenceMatrix ℝ w e :=
      eq_neg_of_add_eq_zero_left <| by
        simp [o.sum_incidenceMatrix_col (R := ℝ) e]
    rw [hv, Matrix.mul_apply, Matrix.zero_apply]
    simp_rw [hv0', neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    simpa [Matrix.mul_apply, o.reducedIncidenceMatrix_apply] using
      congr_fun (congr_fun hAM ⟨w, (Finset.mem_erase.mp hw).1⟩) ℓ
  · simpa [Matrix.mul_apply, o.reducedIncidenceMatrix_apply] using
      congr_fun (congr_fun hAM ⟨v, hv⟩) ℓ

private lemma card_ne_eq_card_tree {α β : Type*} {G : Graph α β} [Fintype V(G)]
    [DecidableEq α] {v₀ : V(G)} {T : Set β} (hT : T ∈ G.spanningTreeSets)
    [Fintype {e : E(G) // e.1 ∈ T}] :
    Fintype.card {v : V(G) // v ≠ v₀} = Fintype.card {e : E(G) // e.1 ∈ T} := by
  classical
  let H := G.restrict T
  let _ : Fintype V(H) := ‹Fintype V(G)›
  have _ : Finite E(H) := hT.2.isTree.finite_edgeSet
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  let rootH : V(H) := ⟨v₀.1, by simp [H, v₀.2]⟩
  let eT₁ : {e : E(G) // e.1 ∈ T} ≃ E(H) :=
    { toFun := fun e ↦ ⟨e.1.1, by rw [Graph.edgeSet_restrict]; exact ⟨e.1.2, e.2⟩⟩
      invFun := fun e ↦
        have he : e.1 ∈ E(G) ∧ e.1 ∈ T := by simpa [H, Graph.edgeSet_restrict] using e.2
        ⟨⟨e.1, he.1⟩, he.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eV : {v : V(G) // v ≠ v₀} ≃ {v : V(H) // v ≠ rootH} :=
    { toFun := fun v ↦ ⟨⟨v.1.1, by simp [H, v.1.2]⟩, fun h ↦ v.2 (Subtype.ext (congrArg _ h))⟩
      invFun := fun v ↦
        ⟨⟨v.1.1, by simpa [H] using v.1.2⟩, fun h ↦ v.2 (Subtype.ext (congrArg _ h))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eV, hT.2.isTree.card_ne_root_eq_card_edgeSet rootH,
    ← Fintype.card_congr eT₁]

/-- For any finite connected graph `G`, unimodular cycle basis `M`, spanning tree `T`, and cotree
enumeration `eC : ι ≃ {e : E(G) // e.1 ∉ T}`, the cotree submatrix of `M` is invertible (`IsUnit`).
-/
theorem isUnit_cotreeSubmatrix_of_isUnimodularCycleBasis {α β ι : Type*} {G : Graph α β}
    [Fintype V(G)] [Fintype E(G)] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {T : Set β} (hT : T ∈ G.spanningTreeSets)
    (eC : ι ≃ {e : E(G) // e.1 ∉ T}) :
    IsUnit (M.submatrix (fun i ↦ (eC i).1) id) := by
  classical
  obtain ⟨hAM, _⟩ := (Graph.Orientation.isUnimodularCycleBasis_def _ _ _).mp hM
  let H := G.restrict T
  let _ : Fintype V(H) := ‹Fintype V(G)›
  have _ : Finite E(H) := hT.2.isTree.finite_edgeSet
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  let rootH : V(H) := ⟨v₀.1, by simp [H, v₀.2]⟩
  let T₁ := {e : E(G) // e.1 ∈ T}
  let _ : Fintype T₁ := Fintype.ofFinite T₁
  let eT₁ : T₁ ≃ E(H) :=
    { toFun := fun e ↦ ⟨e.1.1, by rw [Graph.edgeSet_restrict]; exact ⟨e.1.2, e.2⟩⟩
      invFun := fun e ↦
        have he : e.1 ∈ E(G) ∧ e.1 ∈ T := by simpa [H, Graph.edgeSet_restrict] using e.2
        ⟨⟨e.1, he.1⟩, he.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eV : {v : V(G) // v ≠ v₀} ≃ {v : V(H) // v ≠ rootH} :=
    { toFun := fun v ↦ ⟨⟨v.1.1, by simp [H, v.1.2]⟩, fun h ↦ v.2 (Subtype.ext (congrArg _ h))⟩
      invFun := fun v ↦
        ⟨⟨v.1.1, by simpa [H] using v.1.2⟩, fun h ↦ v.2 (Subtype.ext (congrArg _ h))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eT : {v : V(G) // v ≠ v₀} ≃ T₁ := Fintype.equivOfCardEq (card_ne_eq_card_tree hT)
  let eTree : {v : V(H) // v ≠ rootH} ≃ E(H) := eV.symm.trans (eT.trans eT₁)
  let A_T : Matrix {v : V(G) // v ≠ v₀} {v : V(G) // v ≠ v₀} ℝ :=
    (o.reducedIncidenceMatrix v₀ ℝ).submatrix id (fun v ↦ (eT v).1)
  have hAT_eq : A_T =
      (((o.restrict hT.2.le).reducedIncidenceMatrix rootH ℝ).submatrix id eTree).submatrix
        eV eV := by
    ext v w; simp only [A_T, Matrix.submatrix_apply, id_eq]
    rw [o.reducedIncidenceMatrix_restrict_apply (R := ℝ) hT.2.le rootH (eV v) (eTree (eV w))]
    rfl
  have hAT_det : A_T.det = 1 ∨ A_T.det = -1 := by
    rw [hAT_eq, Matrix.det_submatrix_equiv_self]
    exact o.det_reducedIncidenceMatrix_eq_one_or_neg_one_of_isSpanningTree hT.2 rootH eTree
  have hAT_unit : IsUnit A_T.det := by
    rcases hAT_det with h | h <;> rw [h] <;> [exact isUnit_one; exact isUnit_one.neg]
  let MC : Matrix ι ι ℝ := M.submatrix (fun i ↦ (eC i).1) id
  have hinj : Function.Injective MC.mulVec := fun z₁ z₂ hz ↦ sub_eq_zero.mp <| by
    let z := z₁ - z₂
    have hMCz : MC *ᵥ z = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
    have hcot : ∀ e : E(G), e.1 ∉ T → (M *ᵥ z) e = 0 := fun e he ↦ by
      simpa [MC, Matrix.mulVec, dotProduct] using congr_fun hMCz (eC.symm ⟨e, he⟩)
    have hAMz : A_T *ᵥ (fun v ↦ (M *ᵥ z) (eT v).1) = 0 := by
      ext v
      have hrow := congr_fun (congr_arg (· *ᵥ z) hAM) v
      rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Pi.zero_apply,
        Matrix.mulVec, dotProduct] at hrow
      have hzero_not : ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ ¬ e.1 ∈ T),
          o.reducedIncidenceMatrix v₀ ℝ v e * (M *ᵥ z) e = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          rw [hcot e (Finset.mem_filter.mp he).2, mul_zero]
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hrow,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : E(G) ↦ e.1 ∈ T)
          (fun e ↦ o.reducedIncidenceMatrix v₀ ℝ v e * (M *ᵥ z) e), hzero_not, add_zero]
      refine Finset.sum_bij (fun x _ ↦ (eT x).1)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eT x).2⟩)
        (fun x₁ x₂ _ _ h ↦ eT.injective (Subtype.ext h))
        (fun e he ↦ ⟨eT.symm ⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _,
          congrArg Subtype.val (eT.apply_symm_apply _)⟩)
        (fun _ _ ↦ rfl)
    have hMTz : (fun v ↦ (M *ᵥ z) (eT v).1) = 0 := by
      rw [← Matrix.one_mulVec (fun v ↦ (M *ᵥ z) (eT v).1), ← Matrix.nonsing_inv_mul A_T hAT_unit,
        ← Matrix.mulVec_mulVec, hAMz, Matrix.mulVec_zero]
    have hMz : M *ᵥ z = 0 := funext fun e ↦ by
      by_cases he : e.1 ∈ T
      · simpa using congr_fun hMTz (eT.symm ⟨e, he⟩)
      · exact hcot e he
    have hLz : G.loopLaplacian M (fun _ ↦ (1 : ℝ)) *ᵥ z = 0 := by
      rw [Graph.loopLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hMz, Matrix.mulVec_zero, Matrix.mulVec_zero]
    have hLunit := (Matrix.isUnit_iff_isUnit_det _).mp
      (G.posDef_loopLaplacian hG hM (fun _ _ ↦ one_pos)).isUnit
    change z = 0
    rw [← Matrix.one_mulVec z, ← Matrix.nonsing_inv_mul _ hLunit, ← Matrix.mulVec_mulVec, hLz,
      Matrix.mulVec_zero]
  have hbij : Function.Bijective (Matrix.toLin' MC) :=
    ⟨fun a b h ↦ hinj (by simpa [Matrix.toLin'_apply] using h),
      LinearMap.injective_iff_surjective.mp fun a b h ↦
        hinj (by simpa [Matrix.toLin'_apply] using h)⟩
  obtain ⟨u, hu⟩ := (Module.End.isUnit_iff _).mpr hbij
  let B : Matrix ι ι ℝ := LinearMap.toMatrix' (↑u⁻¹ : Module.End ℝ (ι → ℝ))
  have hMB : MC * B = 1 := by
    rw [← LinearMap.toMatrix'_toLin' MC, ← LinearMap.toMatrix'_mul, ← hu, Units.mul_inv,
      LinearMap.toMatrix'_one]
  have hBM : B * MC = 1 := by
    rw [← LinearMap.toMatrix'_toLin' MC, ← LinearMap.toMatrix'_mul, ← hu, Units.inv_mul,
      LinearMap.toMatrix'_one]
  exact ⟨⟨MC, B, hMB, hBM⟩, rfl⟩

/-- Section 6 (`feynsamp.tex:973-974`): for any spanning tree `T ∈ G.spanningTreeSets` in the
massless case `m = 0`, there exists loop momentum `k` vanishing on cotree edges `e ∉ T`. -/
theorem exists_loopMomentum_vanishing_cotree {α β ι : Type*} {G : Graph α β}
    [Fintype V(G)] [Fintype E(G)] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ} (p : E(G) → EuclideanSpace ℝ (Fin D))
    {T : Set β} (hT : T ∈ G.spanningTreeSets) :
    ∃ k : ι → EuclideanSpace ℝ (Fin D), ∀ e : E(G), e.1 ∉ T → propagator M p 0 e k = 0 := by
  classical
  have hcardT : Fintype.card {v : V(G) // v ≠ v₀} = Fintype.card {e : E(G) // e.1 ∈ T} :=
    card_ne_eq_card_tree hT
  obtain ⟨_, eqv₀, _⟩ := (Graph.Orientation.isUnimodularCycleBasis_def _ _ _).mp hM
  have hcard_sum : Fintype.card {v : V(G) // v ≠ v₀} + Fintype.card ι = Fintype.card E(G) := by
    simpa [Fintype.card_sum] using Fintype.card_congr eqv₀
  have hcard_split :
      Fintype.card {e : E(G) // e.1 ∈ T} + Fintype.card {e : E(G) // e.1 ∉ T} =
        Fintype.card E(G) := by
    simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl (fun e : E(G) ↦ e.1 ∈ T))
  let eC : ι ≃ {e : E(G) // e.1 ∉ T} := Fintype.equivOfCardEq (by omega)
  let MC := M.submatrix (fun i ↦ (eC i).1) id
  have hMC_det : IsUnit MC.det := (Matrix.isUnit_iff_isUnit_det MC).mp
    (isUnit_cotreeSubmatrix_of_isUnimodularCycleBasis hG hM hT eC)
  let kd : Fin D → ι → ℝ := fun d ↦ MC⁻¹ *ᵥ fun i ↦ -((p (eC i).1).ofLp d)
  refine ⟨fun ℓ ↦ WithLp.toLp 2 fun d ↦ kd d ℓ, fun e he ↦ ?_⟩
  rw [propagator_apply, Pi.zero_apply, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff, norm_eq_zero]
  ext d
  simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.zero_apply]
  have hrow := congr_fun (show MC *ᵥ kd d = fun i ↦ -((p (eC i).1).ofLp d) by
    dsimp [kd]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MC hMC_det, Matrix.one_mulVec])
    (eC.symm ⟨e, he⟩)
  simpa [MC, Matrix.mulVec, dotProduct] using add_eq_zero_iff_eq_neg.mpr hrow

/-- Section 6 (`feynsamp.tex:973-974`): under non-exceptional external momenta and Kirchhoff
shifts `p`, at most `G.cyclomaticNumber` massless propagators vanish simultaneously at any `k`,
and equality forces the nonvanishing complement to lie in `G.spanningTreeSets`. -/
theorem ncard_vanishing_propagator_le_cyclomaticNumber {α β ι : Type*} {G : Graph α β}
    [Fintype V(G)] [Fintype E(G)] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1)
    (hP : ∀ U : Set α, U.Nonempty → U ⊂ V(G) → ∑ᶠ v ∈ U, P v ≠ 0)
    (k : ι → EuclideanSpace ℝ (Fin D)) :
    let Z : Set β := {e : β | ∃ he : e ∈ E(G), propagator M p 0 ⟨e, he⟩ k = 0}
    Z.ncard ≤ G.cyclomaticNumber ∧
      (Z.ncard = G.cyclomaticNumber → E(G) \ Z ∈ G.spanningTreeSets) := by
  classical
  intro Z
  let q : E(G) → EuclideanSpace ℝ (Fin D) := fun e ↦ ∑ ℓ : ι, M e ℓ • k ℓ + p e
  have hqZ : ∀ e : E(G), e.1 ∈ Z → q e = 0 := fun e ⟨_, he0⟩ ↦ by
    rw [propagator_apply, Pi.zero_apply, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff,
      norm_eq_zero] at he0
    exact he0
  have hAM := incidenceMatrix_mul_of_isUnimodularCycleBasis hM
  have hq_cons : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • q e = P v.1 := fun v ↦ by
    simp_rw [q, smul_add, Finset.sum_add_distrib, hp v]
    have hzero : ∑ e : E(G), o.incidenceMatrix ℝ v e • ∑ ℓ : ι, M e ℓ • k ℓ = 0 := by
      simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [← Finset.sum_smul, show (∑ e : E(G), o.incidenceMatrix ℝ v e * M e ℓ) = 0 from by
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hAM v) ℓ, zero_smul]
    rw [hzero, zero_add]
  let H := G.restrict (E(G) \ Z)
  let C := H.connectedComponentOf v₀.1 (by simp [H, v₀.2])
  let U : Set α := V(C.1)
  have hUV : U ⊆ V(G) := fun x hx ↦ by simpa [H] using C.property.le.vertexSet_mono hx
  have hU_ne : U.Nonempty := ⟨v₀.1, H.mem_vertexSet_connectedComponentOf_self (by simp [H, v₀.2])⟩
  have hU_sum : ∑ᶠ v ∈ U, P v = 0 := by
    have hUfin : U.Finite := (Set.toFinite V(G)).subset hUV
    rw [finsum_mem_eq_finite_toFinset_sum _ hUfin]
    have hVsum : ∑ v ∈ hUfin.toFinset, P v =
        ∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ v.1 ∈ U), P v.1 := by
      refine Finset.sum_bij (fun v hv ↦ ⟨v, hUV (hUfin.mem_toFinset.mp hv)⟩)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUfin.mem_toFinset.mp hv⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun v hv ↦ ⟨v.1, hUfin.mem_toFinset.mpr (Finset.mem_filter.mp hv).2, Subtype.ext rfl⟩)
        fun _ _ ↦ rfl
    rw [hVsum]; simp_rw [← hq_cons]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases heZ : e.1 ∈ Z
    · simp [hqZ e heZ]
    · have heH : H.IsLink e.1 (o.tail e).1 (o.head e).1 := ⟨⟨e.2, heZ⟩, o.isLink e⟩
      have hiff : (o.tail e).1 ∈ U ↔ (o.head e).1 ∈ U := by
        dsimp only [U, C]
        rw [H.mem_vertexSet_connectedComponentOf_iff, H.mem_vertexSet_connectedComponentOf_iff]
        exact ⟨fun ht ↦ ht.trans heH.reachable, fun hh ↦ hh.trans heH.reachable.symm⟩
      by_cases htl : o.tail e = o.head e
      · simp [o.incidenceMatrix_apply_of_tail_eq_head htl]
      · by_cases htU : (o.tail e).1 ∈ U
        · have hhU : (o.head e).1 ∈ U := hiff.mp htU
          rw [Finset.sum_eq_add_of_mem (o.tail e) (o.head e)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htU⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhU⟩) htl
              (fun w _ ⟨hwt, hwh⟩ ↦ by simp [o.incidenceMatrix_apply_of_ne hwt.symm hwh.symm]),
            o.incidenceMatrix_apply_tail_of_ne htl, o.incidenceMatrix_apply_head_of_ne htl,
            one_smul, neg_one_smul, add_neg_cancel]
        · have hhU : (o.head e).1 ∉ U := fun h ↦ htU (hiff.mpr h)
          exact Finset.sum_eq_zero fun w hw ↦ by
            have hwt : o.tail e ≠ w := fun h ↦ htU (h ▸ (Finset.mem_filter.mp hw).2)
            have hwh : o.head e ≠ w := fun h ↦ hhU (h ▸ (Finset.mem_filter.mp hw).2)
            simp [o.incidenceMatrix_apply_of_ne hwt hwh]
  have hUV_eq : U = V(G) := eq_of_subset_of_not_ssubset hUV fun hss ↦ hP U hU_ne hss hU_sum
  have hS_conn : H.Connected := Graph.connected_iff_forall_reachable.mpr ⟨⟨v₀.1, by simp [H, v₀.2]⟩,
    fun x y hx hy ↦ by
      have hxU : x ∈ U := hUV_eq.symm ▸ (by simpa [H] using hx)
      have hyU : y ∈ U := hUV_eq.symm ▸ (by simpa [H] using hy)
      rw [H.mem_vertexSet_connectedComponentOf_iff (by simp [H, v₀.2])] at hxU hyU
      exact hxU.symm.trans hyU⟩
  obtain ⟨T0, hT0⟩ := hS_conn.exists_isSpanningTree
  have hV_eq : V(T0) = V(G) := hT0.vertexSet_eq.trans (by simp [H])
  have _ : Finite V(T0) := by rw [hV_eq]; exact ‹Fintype V(G)›.finite
  have hT0_card := hT0.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [hV_eq] at hT0_card
  have hES_le : E(T0).ncard ≤ (E(G) \ Z).ncard :=
    Set.ncard_le_ncard (hT0.le.edgeSet_mono.trans (by simp [H])) (Set.toFinite _)
  have hG_card := G.ncard_vertexSet_add_cyclomaticNumber
  rw [Graph.componentCount_eq_one_iff.mpr hG] at hG_card
  have hSZ : (E(G) \ Z).ncard + Z.ncard = E(G).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (fun _ ⟨he, _⟩ ↦ he) (Set.toFinite E(G))
  refine ⟨by omega, fun heq ↦ G.mem_spanningTreeSets_iff_connected_and_ncard.mpr
    ⟨Set.sdiff_subset, hS_conn, by omega⟩⟩

/-- Joint non-vacuity witness for `ncard_vanishing_propagator_le_cyclomaticNumber` and
`exists_loopMomentum_vanishing_cotree` on the Section 4 `triGraph` with non-exceptional external
momenta `p₁ = (3, 4)`, `p₂ = (-6, -7)`. -/
theorem exists_tri_vanishing_propagator_witness :
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-6, -7]
    let P : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₂ - p₁, p₁, -p₂]
    let p : E(triGraph) → EuclideanSpace ℝ (Fin 2) := fun e ↦ triEdgeMom p₁ p₂ e.1
    let M : Matrix E(triGraph) (Fin 1) ℝ := fun e ↦ triM e.1
    ∃ (_ : Fintype V(triGraph)) (_ : Fintype E(triGraph)) (o : triGraph.Orientation)
      (v₀ : V(triGraph)),
      triGraph.Connected ∧ o.IsUnimodularCycleBasis v₀ M ∧
        (∀ v : V(triGraph), ∑ e : E(triGraph), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) ∧
        (∀ U : Set (Fin 3), U.Nonempty → U ⊂ V(triGraph) → ∑ᶠ v ∈ U, P v ≠ 0) ∧
        ∀ k : Fin 1 → EuclideanSpace ℝ (Fin 2),
          let Z : Set (Fin 3) := {e | ∃ he : e ∈ E(triGraph), propagator M p 0 ⟨e, he⟩ k = 0}
          Z.ncard ≤ triGraph.cyclomaticNumber ∧ (Z.ncard = triGraph.cyclomaticNumber →
            E(triGraph) \ Z ∈ triGraph.spanningTreeSets) := by
  classical
  intro p₁ p₂ P p M
  have _ : Finite V(triGraph) := by rw [triGraph_vertexSet]; exact Set.finite_univ
  have _ : Finite E(triGraph) := by rw [triGraph_edgeSet]; exact Set.finite_univ
  let _ : Fintype V(triGraph) := Fintype.ofFinite V(triGraph)
  let _ : Fintype E(triGraph) := Fintype.ofFinite E(triGraph)
  let o : triGraph.Orientation :=
    { tail := fun e ↦ ⟨![0, 1, 2] e.1, by simp⟩
      head := fun e ↦ ⟨![1, 2, 0] e.1, by simp⟩
      isLink := fun ⟨e, _⟩ ↦ by
        change triGraph.IsLink e (![0, 1, 2] e) (![1, 2, 0] e)
        rw [triGraph_def]; fin_cases e <;> exact Or.inl ⟨rfl, rfl⟩ }
  let v₀ : V(triGraph) := ⟨0, by simp⟩
  have hconn : triGraph.Connected := tri_superficialDeg.1
  let eE : E(triGraph) ≃ Fin 3 :=
    { toFun := fun e ↦ e.1, invFun := fun i ↦ ⟨i, by simp⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hinc (i j : Fin 3) (hi : i ∈ V(triGraph)) :
      (o.incidenceMatrix ℝ ⟨i, hi⟩ (eE.symm j) : ℝ) =
        (![![1, 0, -1], ![-1, 1, 0], ![0, -1, 1]] i j : ℝ) := by
    have hne (k : Fin 3) : o.tail (eE.symm k) ≠ o.head (eE.symm k) := by
      intro h; have h' := congrArg Subtype.val h
      dsimp [o, eE] at h'; fin_cases k <;> simp at h'
    fin_cases i <;> fin_cases j <;> dsimp
    · exact o.incidenceMatrix_apply_tail_of_ne (hne 0)
    · exact o.incidenceMatrix_apply_of_ne (by simp [o, eE]) (by simp [o, eE])
    · exact o.incidenceMatrix_apply_head_of_ne (hne 2)
    · exact o.incidenceMatrix_apply_head_of_ne (hne 0)
    · exact o.incidenceMatrix_apply_tail_of_ne (hne 1)
    · exact o.incidenceMatrix_apply_of_ne (by simp [o, eE]) (by simp [o, eE])
    · exact o.incidenceMatrix_apply_of_ne (by simp [o, eE]) (by simp [o, eE])
    · exact o.incidenceMatrix_apply_head_of_ne (hne 1)
    · exact o.incidenceMatrix_apply_tail_of_ne (hne 2)
  have hred (v : {v : V(triGraph) // v ≠ v₀}) (j : Fin 3) :
      o.reducedIncidenceMatrix v₀ ℝ v (eE.symm j) =
        (![![1, 0, -1], ![-1, 1, 0], ![0, -1, 1]] v.1.1 j : ℝ) := by
    rw [Graph.Orientation.reducedIncidenceMatrix_apply]; exact hinc v.1.1 j v.1.2
  have hAM : o.reducedIncidenceMatrix v₀ ℝ * M = 0 := by
    ext v ℓ; fin_cases ℓ
    rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_equiv eE _ (fun j : Fin 3 ↦
      o.reducedIncidenceMatrix v₀ ℝ v (eE.symm j) * M (eE.symm j) 0) (fun _ ↦ by simp)]
    simp_rw [hred, Fin.sum_univ_three]
    rcases v with ⟨⟨v, _⟩, hv⟩
    have hv0 : v ≠ 0 := fun h ↦ hv (Subtype.ext (by simpa [v₀] using h))
    fin_cases v
    · exact absurd rfl hv0
    · simp [M, triM_def, eE]
    · simp [M, triM_def, eE]
  let eV : {v : V(triGraph) // v ≠ v₀} ≃ Fin 2 :=
    { toFun := fun v ↦ if v.1.1 = 1 then 0 else 1
      invFun := fun i ↦ if i = 0
        then ⟨⟨1, by simp⟩, fun h ↦ by cases congrArg Subtype.val h⟩
        else ⟨⟨2, by simp⟩, fun h ↦ by cases congrArg Subtype.val h⟩
      left_inv := fun v ↦ by
        rcases v with ⟨⟨v, _⟩, hv⟩
        have hv0 : v ≠ 0 := fun h ↦ hv (Subtype.ext (by simpa [v₀] using h))
        fin_cases v
        · exact absurd rfl hv0
        · rfl
        · rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let eRow : Fin 3 ≃ {v : V(triGraph) // v ≠ v₀} ⊕ Fin 1 :=
    { toFun := fun i ↦ if i = 0 then Sum.inl (eV.symm 0)
        else if i = 1 then Sum.inl (eV.symm 1) else Sum.inr 0
      invFun := Sum.elim (fun v ↦ if eV v = 0 then 0 else 1) (fun _ ↦ 2)
      left_inv := fun i ↦ by fin_cases i <;> simp
      right_inv := fun x ↦ by
        rcases x with v | i
        · have hv : eV v = 0 ∨ eV v = 1 := by omega
          rcases hv with h | h
          · have hv0 := eV.symm_apply_apply v; rw [h] at hv0; simp [h, hv0]
          · have hv0 := eV.symm_apply_apply v; rw [h] at hv0; simp [h, hv0]
        · fin_cases i; simp }
  let eqv : {v : V(triGraph) // v ≠ v₀} ⊕ Fin 1 ≃ E(triGraph) := eRow.symm.trans eE.symm
  have hM : o.IsUnimodularCycleBasis v₀ M := by
    rw [Graph.Orientation.isUnimodularCycleBasis_def]
    refine ⟨hAM, eqv, ?_⟩
    have hL : (((o.reducedIncidenceMatrix v₀ ℝ).fromRows M.transpose).submatrix id eqv).det =
        (Matrix.of ![![-1, 1, 0], ![0, -1, 1], ![1, 1, 1]] : Matrix (Fin 3) (Fin 3) ℝ).det := by
      rw [← Matrix.det_submatrix_equiv_self eRow]
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, id_eq, eqv, Equiv.trans_apply, eRow.symm_apply_apply]
      fin_cases i <;> dsimp
      · have h1 : eRow 0 = Sum.inl (eV.symm 0) := by simp [eRow]
        rw [h1, Matrix.fromRows_apply_inl, hred]; fin_cases j <;> simp [eV]
      · have h1 : eRow 1 = Sum.inl (eV.symm 1) := by simp [eRow]
        rw [h1, Matrix.fromRows_apply_inl, hred]; fin_cases j <;> simp [eV]
      · have h1 : eRow 2 = Sum.inr 0 := by simp [eRow]
        rw [h1, Matrix.fromRows_apply_inr, Matrix.transpose_apply]
        dsimp [M]; rw [triM_def]; fin_cases j <;> simp
    have hR : (o.reducedIncidenceMatrix v₀ ℝ * (o.reducedIncidenceMatrix v₀ ℝ).transpose).det =
        (Matrix.of ![![2, -1], ![-1, 2]] : Matrix (Fin 2) (Fin 2) ℝ).det := by
      rw [← Matrix.det_submatrix_equiv_self eV.symm]
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Fintype.sum_equiv eE _ (fun k : Fin 3 ↦
        o.reducedIncidenceMatrix v₀ ℝ (eV.symm i) (eE.symm k) *
          o.reducedIncidenceMatrix v₀ ℝ (eV.symm j) (eE.symm k)) (fun _ ↦ by simp)]
      simp_rw [hred, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [eV] <;> norm_num
    rw [hL, hR, Matrix.det_fin_three, Matrix.det_fin_two]; norm_num
  have hp : ∀ v : V(triGraph), ∑ e : E(triGraph), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1 := by
    intro ⟨v, hv⟩
    rw [Fintype.sum_equiv eE _ (fun j : Fin 3 ↦
      (o.incidenceMatrix ℝ ⟨v, hv⟩ (eE.symm j) : ℝ) • p (eE.symm j)) (fun _ ↦ by simp)]
    simp_rw [hinc _ _ hv, Fin.sum_univ_three]
    fin_cases v <;> simp [p, eE, triEdgeMom_def, P]; abel
  have hP : ∀ U : Set (Fin 3), U.Nonempty → U ⊂ V(triGraph) → ∑ᶠ v ∈ U, P v ≠ 0 := by
    intro U hne hss hsum
    have hcoord := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hsum
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite U)] at hcoord
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] at hcoord
    let Uf := (Set.toFinite U).toFinset
    have hmem (i : Fin 3) : i ∈ Uf ↔ i ∈ U := (Set.toFinite U).mem_toFinset
    have hUsum : ∑ v ∈ Uf, (P v).ofLp 0 =
        (if (0 : Fin 3) ∈ U then (P 0).ofLp 0 else 0) +
        (if (1 : Fin 3) ∈ U then (P 1).ofLp 0 else 0) +
        (if (2 : Fin 3) ∈ U then (P 2).ofLp 0 else 0) := by
      have huniv : Uf = Finset.univ.filter (fun v : Fin 3 ↦ v ∈ U) := by
        ext i; simp [hmem]
      rw [huniv, Finset.sum_filter, Fin.sum_univ_three, add_assoc]
    have hP0 : (P 0).ofLp 0 = -9 := by simp [P, p₁, p₂]; norm_num
    have hP1 : (P 1).ofLp 0 = 3 := by simp [P, p₁]
    have hP2 : (P 2).ofLp 0 = 6 := by simp [P, p₂]
    rw [hUsum, hP0, hP1, hP2] at hcoord
    by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;>
      by_cases h2 : (2 : Fin 3) ∈ U <;> simp only [h0, h1, h2, ↓reduceIte] at hcoord
    · exact hss.not_subset fun x _ ↦ by fin_cases x <;> assumption
    · norm_num at hcoord
    · norm_num at hcoord
    · norm_num at hcoord
    · norm_num at hcoord
    · norm_num at hcoord
    · norm_num at hcoord
    · obtain ⟨x, hx⟩ := hne; fin_cases x <;> contradiction
  exact ⟨inferInstance, inferInstance, o, v₀, hconn, hM, hp, hP,
    ncard_vanishing_propagator_le_cyclomaticNumber hconn hM hp hP⟩

end Section6MultiChannelling

end Papers.arxiv_2504_09613
