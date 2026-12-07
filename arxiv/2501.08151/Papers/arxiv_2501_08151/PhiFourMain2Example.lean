module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08151.PhiFourDiagrams
public import Papers.arxiv_2501_08151.Renormalisation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5.3 Example of Theorem 5.2 for `\Phi^4_3` (`z_4^4`)

Formalizes the complete worked example of the coproduct intertwining theorem (`them:main2`) for
the `\Phi^4_3` multi-index `z_4^4` from Section 5.3 of Bruned and Hou (`arXiv:2501.08151v3`,
`multi_indices_QFT.tex` L3196–3245) under standard Lean axioms:

- Exact fiber classifications for `z_3^2` (`{\FGIII}`), `z_2^2` (`{\YII}`), `z_2 z_4^2`
  (`{\FGIIIplus}`), and `z_4^4` (`{\ZIVI, \ZIVII, \ZIV}`).
- Explicit `\mathcal{P}` lifting evaluations (`L3212–3235`).
- Explicit `\Phi^4_3` reduced diagram coproducts `\Delta_\mathbf{F}(\ZIVI) = 0`,
  `\Delta_\mathbf{F}(\ZIVII) = 0`, and
  `\Delta_\mathbf{F}(\ZIV) = 2 \FGIII \otimes \FGIIIplus + \FGIII^2 \otimes \YII` (`L3237–3240`).
- Explicit reduced multi-index coproduct `\Delta_\mathbf{M}(z_4^4)` (`L3199–3208`) and explicit
  verification of both sides of
  `(\mathcal{P} \otimes \mathcal{P}) \circ \Delta_\mathbf{M}(z_4^4) =
  \Delta_\mathbf{F} \circ \mathcal{P}(z_4^4)` (`L3224, L3243`).

## Source correspondence

- Reduced coproduct `\Delta_\mathbf{M} z_4^4` (`multi_indices_QFT.tex`, Section 5.3, L3199–3208)
- Lifting formulas `\mathcal{P}((z_3^2)^{\tilde{\bullet}^m})`, `\mathcal{P}(z_2 z_4^2)`,
  `\mathcal{P}(z_2^2)`, and `\mathcal{P}(z_4^4)` (`multi_indices_QFT.tex`, L3212–3235)
- Diagram coproducts `\Delta_\mathbf{F}` on `\ZIVI`, `\ZIVII`, `\ZIV` (`L3237–3240`)
- Commutative diagram equality `(\mathcal{P} \otimes \mathcal{P}) \circ \Delta_\mathbf{M}(z_4^4) =
  \Delta_\mathbf{F} \circ \mathcal{P}(z_4^4)` (`L3224, L3243`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct

/-! ### Counting Maps and Multi-Index Symmetry Factors -/

public section

/-- The multi-index of `\YII` is `z_2^2`, represented by `Finsupp.single 2 2`. -/
theorem countingMap_yII : (countingMap yII).1 = Finsupp.single 2 2 := by
  rw [yII_def, concreteYII_def, countingMap_val, countingMapRaw_mk, concreteBanana_countingMapRaw]

/-- Multi-index symmetry factor `S_\mathbf{M}(z_2^2) = 2! \cdot (2!)^2 = 8`. -/
@[simp]
theorem symmFactorM_yII : symmFactorM (countingMap yII) = 8 := by
  rw [symmFactorM_def, countingMap_yII, rawSymmFactorM_single]
  decide

/-- Multi-index symmetry factor `S_\mathbf{M}(z_2 z_4^2) = 1! \cdot 2!^1 \cdot 2! \cdot 4!^2 =
2304` (`L3217`). -/
@[simp]
theorem symmFactorM_fgIIIplus : symmFactorM (countingMap fgIIIplus) = 2304 := by
  rw [symmFactorM_def, countingMap_fgIIIplus, rawSymmFactorM_def]
  have hsupp : (Finsupp.single 2 1 + Finsupp.single 4 2 : RawMultiIndex).support = {2, 4} := by
    ext k
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      by_cases h2 : 2 = k
      · exact Or.inl h2.symm
      · by_cases h4 : 4 = k
        · exact Or.inr h4.symm
        · simp [h2, h4] at hk
    · rintro (rfl | rfl) <;> norm_num
  rw [hsupp, Finset.prod_pair (by decide)]
  norm_num [Finsupp.add_apply, Finsupp.single_apply, Nat.factorial]

/-- Multi-index symmetry factor `S_\mathbf{M}(z_4^4) = 4!^5 = 7962624` (`L3230`). -/
@[simp]
theorem symmFactorM_z4TwoBananas : symmFactorM (countingMap z4TwoBananas) = 7962624 := by
  rw [symmFactorM_def, countingMap_z4TwoBananas, rawSymmFactorM_single]
  decide

/-- `\ZIVI` and `\ZIV` have the same multi-index `z_4^4`. -/
theorem countingMap_z4DoubleCycle_eq : countingMap z4DoubleCycle = countingMap z4TwoBananas :=
  Subtype.ext (countingMap_z4DoubleCycle.trans countingMap_z4TwoBananas.symm)

/-- `\ZIVII` and `\ZIV` have the same multi-index `z_4^4`. -/
theorem countingMap_z4DoubleMatchK4_eq :
    countingMap z4DoubleMatchK4 = countingMap z4TwoBananas :=
  Subtype.ext (countingMap_z4DoubleMatchK4.trans countingMap_z4TwoBananas.symm)

end

/-! ### Private Fiber Classification Helpers -/

private theorem card_arity_eq_countingMapRaw (G : ConcreteDiagram) (k : ℕ) :
    (Finset.univ.filter fun v : Fin G.nv ↦ G.arity v = k).card = G.countingMapRaw k := by
  rw [ConcreteDiagram.countingMapRaw_def, Finset.card_filter]
  symm
  refine Finset.induction_on (Finset.univ : Finset (Fin G.nv)) (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]

private theorem nv_and_ne_of_countingMap_eq {Γ Δ : FeynmanDiagram}
    (h : countingMap Γ = countingMap Δ) :
    Γ.numVertices = Δ.numVertices ∧ Γ.numEdges = Δ.numEdges := by
  have hraw : countingMapRaw Γ = countingMapRaw Δ := by
    have := congrArg Subtype.val h
    simpa only [countingMap_val] using this
  have hnv : Γ.numVertices = Δ.numVertices := by
    rw [← multiNorm_countingMapRaw, hraw, multiNorm_countingMapRaw]
  have hne : Γ.numEdges = Δ.numEdges := by
    have h2 : 2 * Γ.numEdges = 2 * Δ.numEdges := by
      rw [← multiEdgeSum_countingMapRaw, hraw, multiEdgeSum_countingMapRaw]
    omega
  exact ⟨hnv, hne⟩

private theorem edgeMult_pos_of_cut (G : ConcreteDiagram) (P : Fin G.nv → Prop)
    {x y : Fin G.nv} (hx : P x) (hy : ¬ P y) :
    ∃ u v : Fin G.nv, P u ∧ ¬ P v ∧ 0 < edgeMult G u v := by
  have hreach : Relation.ReflTransGen (AdjIn G Finset.univ) x y := by
    rw [← reachIn_def]
    exact reachIn_univ G x y
  refine Relation.ReflTransGen.head_induction_on hreach (fun hpy ↦ absurd hpy hy)
    (fun {a b} hab _ ih hpa ↦ ?_) hx
  by_cases hpb : P b
  · exact ih hpb
  · obtain ⟨e, _, hlink⟩ := adjIn_iff.mp hab
    refine ⟨a, b, hpa, hpb, ?_⟩
    rw [edgeMult_def]
    exact Finset.card_pos.mpr ⟨e, mem_pairEdges.mpr hlink⟩

private theorem fgIIIplus_arity_equiv (G : ConcreteDiagram)
    (hG : G.countingMapRaw = Finsupp.single 2 1 + Finsupp.single 4 2) :
    ∃ vE : Fin 3 ≃ Fin G.nv,
      ∀ u v : Fin 3, edgeMult G (vE u) (vE v) = ![![0, 1, 1], ![1, 0, 3], ![1, 3, 0]] u v := by
  have hnv : G.nv = 3 := by
    have h := multiNorm_countingMapRaw G.toFeynmanDiagram
    rw [FeynmanDiagram.numVertices_mk, countingMapRaw_mk, hG, multiNorm_add,
      multiNorm_single, multiNorm_single] at h
    omega
  have hc2 : (Finset.univ.filter fun v : Fin G.nv ↦ G.arity v = 2).card = 1 := by
    rw [card_arity_eq_countingMapRaw, hG, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide), add_zero]
  obtain ⟨v0, hv0set⟩ := Finset.card_eq_one.mp hc2
  have hv0 : G.arity v0 = 2 := by
    have hm : v0 ∈ Finset.univ.filter fun v : Fin G.nv ↦ G.arity v = 2 := by
      rw [hv0set]; exact Finset.mem_singleton_self v0
    exact (Finset.mem_filter.mp hm).2
  have hc4 : (Finset.univ.filter fun v : Fin G.nv ↦ G.arity v = 4).card = 2 := by
    rw [card_arity_eq_countingMapRaw, hG, Finsupp.add_apply,
      Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, zero_add]
  obtain ⟨v1, v2, hv12, hv12set⟩ := Finset.card_eq_two.mp hc4
  have hv1 : G.arity v1 = 4 := by
    have hm : v1 ∈ Finset.univ.filter fun v : Fin G.nv ↦ G.arity v = 4 := by
      rw [hv12set]; exact Finset.mem_insert_self _ _
    exact (Finset.mem_filter.mp hm).2
  have hv2 : G.arity v2 = 4 := by
    have hm : v2 ∈ Finset.univ.filter fun v : Fin G.nv ↦ G.arity v = 4 := by
      rw [hv12set]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.mem_filter.mp hm).2
  have hv01 : v0 ≠ v1 := fun h ↦ by rw [h] at hv0; omega
  have hv02 : v0 ≠ v2 := fun h ↦ by rw [h] at hv0; omega
  let f : Fin 3 → Fin G.nv := ![v0, v1, v2]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f, hv01, hv02, hv12, hv01.symm, hv02.symm, hv12.symm]
      at hij ⊢
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf_inj, by rw [Fintype.card_fin, Fintype.card_fin, hnv]⟩
  let vE : Fin 3 ≃ Fin G.nv := Equiv.ofBijective f hf_bij
  have har0 : G.arity (vE 0) = 2 := hv0
  have har1 : G.arity (vE 1) = 4 := hv1
  have har2 : G.arity (vE 2) = 4 := hv2
  have hsum : ∀ i : Fin 3,
      edgeMult G (vE i) (vE 0) + edgeMult G (vE i) (vE 1) + edgeMult G (vE i) (vE 2) =
        G.arity (vE i) := by
    intro i
    rw [arity_eq_sum_edgeMult, ← Fintype.sum_equiv vE (fun j ↦ edgeMult G (vE i) (vE j))
      (fun w ↦ edgeMult G (vE i) w) (fun _ ↦ rfl), Fin.sum_univ_three]
  have hr0 := hsum 0; have hr1 := hsum 1; have hr2 := hsum 2
  rw [har0] at hr0; rw [har1] at hr1; rw [har2] at hr2
  simp only [edgeMult_self, zero_add, add_zero] at hr0 hr1 hr2
  have hs10 : edgeMult G (vE 1) (vE 0) = edgeMult G (vE 0) (vE 1) := edgeMult_symm G _ _
  have hs20 : edgeMult G (vE 2) (vE 0) = edgeMult G (vE 0) (vE 2) := edgeMult_symm G _ _
  have hs21 : edgeMult G (vE 2) (vE 1) = edgeMult G (vE 1) (vE 2) := edgeMult_symm G _ _
  rw [hs10] at hr1; rw [hs20, hs21] at hr2
  have h01 : edgeMult G (vE 0) (vE 1) = 1 := by omega
  have h02 : edgeMult G (vE 0) (vE 2) = 1 := by omega
  have h12 : edgeMult G (vE 1) (vE 2) = 3 := by omega
  refine ⟨vE, fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v <;>
    simp [edgeMult_self, hs10, hs20, hs21, h01, h02, h12]

private def tripleMat (a b c : ℕ) : Fin 4 → Fin 4 → ℕ :=
  ![![0, a, b, c], ![a, 0, c, b], ![b, c, 0, a], ![c, b, a, 0]]

private def permId4 : Equiv.Perm (Fin 4) := Equiv.refl (Fin 4)
private def permSwap12 : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
private def permSwap13 : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
private def permSwap23 : Equiv.Perm (Fin 4) :=
  ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩
private def permCyc123 : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
private def permCyc132 : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩

private theorem perm_tripleMat (a b c : ℕ) (hsum : a + b + c = 4)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) :
    ∃ π : Equiv.Perm (Fin 4),
      (∀ u v : Fin 4, tripleMat a b c (π u) (π v) =
        ![![0, 2, 0, 2], ![2, 0, 2, 0], ![0, 2, 0, 2], ![2, 0, 2, 0]] u v) ∨
      (∀ u v : Fin 4, tripleMat a b c (π u) (π v) =
        ![![0, 2, 1, 1], ![2, 0, 1, 1], ![1, 1, 0, 2], ![1, 1, 2, 0]] u v) ∨
      (∀ u v : Fin 4, tripleMat a b c (π u) (π v) =
        ![![0, 3, 1, 0], ![3, 0, 0, 1], ![1, 0, 0, 3], ![0, 1, 3, 0]] u v) := by
  interval_cases a <;> interval_cases b
  · omega
  · have hc' : c = 3 := by omega
    subst hc'; exact ⟨permSwap13, Or.inr (Or.inr (by decide))⟩
  · have hc' : c = 2 := by omega
    subst hc'; exact ⟨permSwap12, Or.inl (by decide)⟩
  · have hc' : c = 1 := by omega
    subst hc'; exact ⟨permCyc123, Or.inr (Or.inr (by decide))⟩
  · have hc' : c = 3 := by omega
    subst hc'; exact ⟨permCyc132, Or.inr (Or.inr (by decide))⟩
  · have hc' : c = 2 := by omega
    subst hc'; exact ⟨permSwap13, Or.inr (Or.inl (by decide))⟩
  · have hc' : c = 1 := by omega
    subst hc'; exact ⟨permSwap12, Or.inr (Or.inl (by decide))⟩
  · have hc' : c = 0 := by omega
    subst hc'; exact ⟨permSwap12, Or.inr (Or.inr (by decide))⟩
  · have hc' : c = 2 := by omega
    subst hc'; exact ⟨permId4, Or.inl (by decide)⟩
  · have hc' : c = 1 := by omega
    subst hc'; exact ⟨permId4, Or.inr (Or.inl (by decide))⟩
  · have hc' : c = 0 := by omega
    subst hc'; exact ⟨permSwap23, Or.inl (by decide)⟩
  · omega
  · have hc' : c = 1 := by omega
    subst hc'; exact ⟨permSwap23, Or.inr (Or.inr (by decide))⟩
  · have hc' : c = 0 := by omega
    subst hc'; exact ⟨permId4, Or.inr (Or.inr (by decide))⟩
  · omega
  · omega

/-! ### Exact Fiber Classifications -/

public section

/-- Singleton fiber `\Phi^{-1}(z_3^2) = \{\FGIII\}` (`L3212`). -/
theorem fiberFinset_countingMap_fgIII :
    fiberFinset (countingMap fgIII) = {fgIII} := by
  ext Γ
  simp only [mem_fiberFinset, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨hnv, hne⟩ := nv_and_ne_of_countingMap_eq h
  have hfg_nv : fgIII.numVertices = 2 := by
    rw [← multiNorm_countingMapRaw, countingMapRaw_fgIII, multiNorm_single]
  rw [← Γ.out_eq, ← fgIII.out_eq, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  refine iso_of_nv_two ?_ ?_ ?_
  · rw [← FeynmanDiagram.numVertices_mk, Γ.out_eq, hnv, hfg_nv]
  · rw [← FeynmanDiagram.numVertices_mk, fgIII.out_eq, hfg_nv]
  · rw [← FeynmanDiagram.numEdges_mk, ← FeynmanDiagram.numEdges_mk, Γ.out_eq, fgIII.out_eq, hne]

/-- Singleton fiber `\Phi^{-1}(z_2^2) = \{\YII\}` (`L3220`). -/
theorem fiberFinset_countingMap_yII :
    fiberFinset (countingMap yII) = {yII} := by
  ext Γ
  simp only [mem_fiberFinset, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨hnv, hne⟩ := nv_and_ne_of_countingMap_eq h
  have hy_nv : yII.numVertices = 2 := by
    rw [← multiNorm_countingMapRaw, ← countingMap_val, countingMap_yII, multiNorm_single]
  rw [← Γ.out_eq, ← yII.out_eq, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  refine iso_of_nv_two ?_ ?_ ?_
  · rw [← FeynmanDiagram.numVertices_mk, Γ.out_eq, hnv, hy_nv]
  · rw [← FeynmanDiagram.numVertices_mk, yII.out_eq, hy_nv]
  · rw [← FeynmanDiagram.numEdges_mk, ← FeynmanDiagram.numEdges_mk, Γ.out_eq, yII.out_eq, hne]

/-- Singleton fiber `\Phi^{-1}(z_2 z_4^2) = \{\FGIIIplus\}` (`L3217`). -/
theorem fiberFinset_countingMap_fgIIIplus :
    fiberFinset (countingMap fgIIIplus) = {fgIIIplus} := by
  ext Γ
  simp only [mem_fiberFinset, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : Γ.out.countingMapRaw = Finsupp.single 2 1 + Finsupp.single 4 2 := by
    rw [← countingMapRaw_mk, Γ.out_eq, ← countingMap_val, h, countingMap_fgIIIplus]
  have h2 : concreteFGIIIplus.countingMapRaw = Finsupp.single 2 1 + Finsupp.single 4 2 := by
    rw [← countingMapRaw_mk, ← fgIIIplus_def, ← countingMap_val, countingMap_fgIIIplus]
  obtain ⟨e1, hm1⟩ := fgIIIplus_arity_equiv Γ.out h1
  obtain ⟨e2, hm2⟩ := fgIIIplus_arity_equiv concreteFGIIIplus h2
  rw [← Γ.out_eq, fgIIIplus_def, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  refine iso_of_edgeMult_eq (e1.symm.trans e2) fun u v ↦ ?_
  obtain ⟨a, rfl⟩ := e1.surjective u
  obtain ⟨b, rfl⟩ := e1.surjective v
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hm1, hm2]

/-- Exact 3-element fiber membership for `\Phi^{-1}(z_4^4) = \{\ZIVI, \ZIVII, \ZIV\}` (`L3228`). -/
theorem mem_fiberFinset_countingMap_z4TwoBananas (Γ : FeynmanDiagram) :
    Γ ∈ fiberFinset (countingMap z4TwoBananas) ↔
      Γ = z4DoubleCycle ∨ Γ = z4DoubleMatchK4 ∨ Γ = z4TwoBananas := by
  rw [mem_fiberFinset]
  constructor
  · intro h
    let G := Γ.out
    have hraw : G.countingMapRaw = Finsupp.single 4 4 := by
      rw [← countingMapRaw_mk, Γ.out_eq, ← countingMap_val, h, countingMap_z4TwoBananas]
    have hnv : G.nv = 4 := by
      have hm := multiNorm_countingMapRaw G.toFeynmanDiagram
      rw [FeynmanDiagram.numVertices_mk, countingMapRaw_mk, hraw, multiNorm_single] at hm
      exact hm.symm
    have har : ∀ v : Fin G.nv, G.arity v = 4 := by
      intro v
      have hpos : 0 < G.countingMapRaw (G.arity v) := by
        rw [← card_arity_eq_countingMapRaw]
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      rw [hraw, Finsupp.single_apply] at hpos
      by_contra hne
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hne)] at hpos
      omega
    let v0 : Fin 4 ≃ Fin G.nv := (finCongr hnv).symm
    let M : Fin 4 → Fin 4 → ℕ := fun i j ↦ edgeMult G (v0 i) (v0 j)
    have hMdiag : ∀ i : Fin 4, M i i = 0 := fun i ↦ edgeMult_self G (v0 i)
    have hMsym : ∀ i j : Fin 4, M i j = M j i := fun i j ↦ edgeMult_symm G (v0 i) (v0 j)
    have hMrow : ∀ i : Fin 4, M i 0 + M i 1 + M i 2 + M i 3 = 4 := by
      intro i
      have h1 := arity_eq_sum_edgeMult G (v0 i)
      rw [har (v0 i), ← Fintype.sum_equiv v0 (fun j ↦ M i j) (fun w ↦ edgeMult G (v0 i) w)
        (fun _ ↦ rfl), Fin.sum_univ_four] at h1
      exact h1.symm
    let a := M 0 1; let b := M 0 2; let c := M 0 3
    have hr0 := hMrow 0; have hr1 := hMrow 1; have hr2 := hMrow 2; have hr3 := hMrow 3
    have hd0 := hMdiag 0; have hd1 := hMdiag 1; have hd2 := hMdiag 2; have hd3 := hMdiag 3
    have hs10 := hMsym 1 0; have hs20 := hMsym 2 0; have hs30 := hMsym 3 0
    have hs21 := hMsym 2 1; have hs31 := hMsym 3 1; have hs32 := hMsym 3 2
    have hsum : a + b + c = 4 := by omega
    have h23 : M 2 3 = a := by omega
    have h13 : M 1 3 = b := by omega
    have h12 : M 1 2 = c := by omega
    have hMtriple : ∀ u v : Fin 4, M u v = tripleMat a b c u v := by
      intro u v
      fin_cases u <;> fin_cases v <;>
        simp [tripleMat, hd0, hd1, hd2, hd3, hs10, hs20, hs30, hs21, hs31, hs32, h23, h13, h12,
          a, b, c]
    have hcut : ∀ (j k : Fin 4), j ≠ 0 → k ≠ 0 → k ≠ j → M 0 j < 4 := by
      intro j k hj hk hkj
      by_contra hge
      have hle : M 0 j ≤ 4 := by
        fin_cases j
        · exact absurd rfl hj
        · exact (by omega : M 0 1 ≤ 4)
        · exact (by omega : M 0 2 ≤ 4)
        · exact (by omega : M 0 3 ≤ 4)
      have h4 : M 0 j = 4 := by omega
      obtain ⟨u, v, hu, hv, hpos⟩ := edgeMult_pos_of_cut G (fun w ↦ w = v0 0 ∨ w = v0 j)
        (x := v0 0) (y := v0 k) (Or.inl rfl)
        (by push Not; exact ⟨v0.injective.ne hk, v0.injective.ne hkj⟩)
      obtain ⟨ui, rfl⟩ := v0.surjective u
      obtain ⟨vi, rfl⟩ := v0.surjective v
      have hui : ui = 0 ∨ ui = j := by
        rcases hu with h1 | h1 <;> [exact Or.inl (v0.injective h1); exact Or.inr (v0.injective h1)]
      have hvi : vi ≠ 0 ∧ vi ≠ j := by
        push Not at hv
        exact ⟨fun h1 ↦ hv.1 (congrArg v0 h1), fun h1 ↦ hv.2 (congrArg v0 h1)⟩
      have hzero : M ui vi = 0 := by
        have hm := hMtriple ui vi
        fin_cases j <;> fin_cases ui <;> fin_cases vi <;>
          simp [tripleMat] at hm h4 hui hvi ⊢ <;> omega
      exact absurd hpos (by change ¬ (0 < M ui vi); omega)
    have ha : a < 4 := hcut 1 2 (by decide) (by decide) (by decide)
    have hb : b < 4 := hcut 2 1 (by decide) (by decide) (by decide)
    have hc : c < 4 := hcut 3 1 (by decide) (by decide) (by decide)
    obtain ⟨π, hdc | hdm | htb⟩ := perm_tripleMat a b c hsum ha hb hc
    · left
      rw [← Γ.out_eq, z4DoubleCycle_def, ConcreteDiagram.toFeynmanDiagram_eq_iff]
      refine iso_of_edgeMult_eq
        ((v0.symm.trans π.symm).trans (finCongr concreteZ4DoubleCycle_nv).symm) fun u v ↦ ?_
      obtain ⟨x, rfl⟩ := (π.trans v0).surjective u
      obtain ⟨y, rfl⟩ := (π.trans v0).surjective v
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, edgeMult_concreteZ4DoubleCycle]
      exact (hMtriple (π x) (π y)).trans (hdc x y)
    · right; left
      rw [← Γ.out_eq, z4DoubleMatchK4_def, ConcreteDiagram.toFeynmanDiagram_eq_iff]
      refine iso_of_edgeMult_eq
        ((v0.symm.trans π.symm).trans (finCongr concreteZ4DoubleMatchK4_nv).symm) fun u v ↦ ?_
      obtain ⟨x, rfl⟩ := (π.trans v0).surjective u
      obtain ⟨y, rfl⟩ := (π.trans v0).surjective v
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, edgeMult_concreteZ4DoubleMatchK4]
      exact (hMtriple (π x) (π y)).trans (hdm x y)
    · right; right
      rw [← Γ.out_eq, z4TwoBananas_def, ConcreteDiagram.toFeynmanDiagram_eq_iff]
      refine iso_of_edgeMult_eq
        ((v0.symm.trans π.symm).trans (finCongr concreteZ4TwoBananas_nv).symm) fun u v ↦ ?_
      obtain ⟨x, rfl⟩ := (π.trans v0).surjective u
      obtain ⟨y, rfl⟩ := (π.trans v0).surjective v
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, edgeMult_concreteZ4TwoBananas]
      exact (hMtriple (π x) (π y)).trans (htb x y)
  · rintro (rfl | rfl | rfl)
    · exact countingMap_z4DoubleCycle_eq
    · exact countingMap_z4DoubleMatchK4_eq
    · rfl

/-- Exact 3-element fiber `\Phi^{-1}(z_4^4) = \{\ZIVI, \ZIVII, \ZIV\}` (`L3228`). -/
theorem fiberFinset_countingMap_z4TwoBananas :
    (fiberFinset (countingMap z4TwoBananas) : Set FeynmanDiagram) =
      {z4DoubleCycle, z4DoubleMatchK4, z4TwoBananas} := by
  ext Γ
  simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_fiberFinset_countingMap_z4TwoBananas]

/-! ### Explicit `\mathcal{P}` Liftings (`L3212–3235`) -/

/-- Lifting `\mathcal{P}(z_3^2) = 3! \cdot \FGIII` (`L3212`). -/
theorem mapPAlg_countingMap_fgIII :
    mapPAlg (MvPolynomial.X (countingMap fgIII)) =
      (Nat.factorial 3 : ℝ) • MvPolynomial.X fgIII := by
  rw [mapPAlg_X, fiberFinset_countingMap_fgIII, Finset.sum_singleton, symmFactorM_fgIII,
    symmFactorF_fgIII]
  congr 1
  norm_num [Nat.factorial]

/-- Lifting `\mathcal{P}((z_3^2)^{\tilde{\bullet}^m}) =
(3!)^m \FGIII^{\tilde{\bullet}_\mathbf{F}^m}` (`L3212–3214`). -/
theorem mapPAlg_countingMap_fgIII_pow (m : ℕ) :
    mapPAlg (MvPolynomial.X (countingMap fgIII) ^ m) =
      ((Nat.factorial 3 : ℝ) ^ m) • (MvPolynomial.X fgIII ^ m) := by
  rw [map_pow, mapPAlg_countingMap_fgIII, smul_pow]

/-- Lifting `\mathcal{P}(z_2 z_4^2) = 8 \cdot 4! \cdot \FGIIIplus` (`L3217`). -/
theorem mapPAlg_countingMap_fgIIIplus :
    mapPAlg (MvPolynomial.X (countingMap fgIIIplus)) =
      (8 * (Nat.factorial 4 : ℝ)) • MvPolynomial.X fgIIIplus := by
  rw [mapPAlg_X, fiberFinset_countingMap_fgIIIplus, Finset.sum_singleton, symmFactorM_fgIIIplus,
    symmFactorF_fgIIIplus]
  congr 1
  norm_num [Nat.factorial]

/-- Lifting `\mathcal{P}(z_2^2) = 2 \cdot \YII` (`L3220`). -/
theorem mapPAlg_countingMap_yII :
    mapPAlg (MvPolynomial.X (countingMap yII)) = (2 : ℝ) • MvPolynomial.X yII := by
  rw [mapPAlg_X, fiberFinset_countingMap_yII, Finset.sum_singleton, symmFactorM_yII,
    symmFactorF_yII]
  congr 1
  norm_num

/-- Lifting `\mathcal{P}(z_4^4) = 2^8 3^5 \ZIVI + 2^{10} 3^5 \ZIVII + 4 \cdot 4!^3 \ZIV`
(`L3228–3235`). -/
theorem mapPAlg_countingMap_z4TwoBananas :
    mapPAlg (MvPolynomial.X (countingMap z4TwoBananas)) =
      (2 ^ 8 * 3 ^ 5 : ℝ) • MvPolynomial.X z4DoubleCycle +
      (2 ^ 10 * 3 ^ 5 : ℝ) • MvPolynomial.X z4DoubleMatchK4 +
      (4 * (Nat.factorial 4 : ℝ) ^ 3) • MvPolynomial.X z4TwoBananas := by
  classical
  have hfib : fiberFinset (countingMap z4TwoBananas) =
      {z4DoubleCycle, z4DoubleMatchK4, z4TwoBananas} := by
    ext Γ
    simp only [Finset.mem_insert, Finset.mem_singleton,
      mem_fiberFinset_countingMap_z4TwoBananas]
  rw [mapPAlg_X, hfib]
  rw [Finset.sum_insert (by
    simp [z4DoubleCycle_ne_z4DoubleMatchK4, z4DoubleCycle_ne_z4TwoBananas])]
  rw [Finset.sum_pair z4DoubleMatchK4_ne_z4TwoBananas]
  rw [symmFactorM_z4TwoBananas, symmFactorF_z4DoubleCycle, symmFactorF_z4DoubleMatchK4,
    symmFactorF_z4TwoBananas, ← add_assoc]
  have h1 : ((7962624 : ℕ) : ℝ) / ((128 : ℕ) : ℝ) = (2 ^ 8 * 3 ^ 5 : ℝ) := by norm_num
  have h2 : ((7962624 : ℕ) : ℝ) / ((32 : ℕ) : ℝ) = (2 ^ 10 * 3 ^ 5 : ℝ) := by norm_num
  have h3 : ((7962624 : ℕ) : ℝ) / ((144 : ℕ) : ℝ) = 4 * (Nat.factorial 4 : ℝ) ^ 3 := by
    norm_num [Nat.factorial]
  rw [h1, h2, h3]

end

/-! ### Explicit `\Phi^4_3` Reduced Diagram Coproducts (`L3237–3240`) -/

private theorem card_inducedEdges_erase {G : ConcreteDiagram} (w : Fin G.nv) :
    (inducedEdges G (Finset.univ.erase w)).card = G.ne - G.arity w := by
  have hset : inducedEdges G (Finset.univ.erase w) = Finset.univ \ G.incEdges w := by
    ext e
    obtain ⟨a, b, _, hlink⟩ := G.exists_isLink e
    rw [mem_inducedEdges_of_isLink hlink]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, ConcreteDiagram.mem_incEdges,
      Finset.mem_erase, and_true]
    constructor
    · rintro ⟨ha, hb⟩ hw
      rcases hw.eq_or_eq_of_isLink hlink with rfl | rfl
      · exact ha rfl
      · exact hb rfl
    · intro hnot
      exact ⟨fun ha ↦ hnot (ha ▸ hlink.inc_left), fun hb ↦ hnot (hb ▸ hlink.inc_right)⟩
  rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    ConcreteDiagram.arity_eq_card_incEdges]

private theorem negDeg_block_of_reg4 {G : ConcreteDiagram} (hnv : G.nv = 4) (hne : G.ne = 8)
    (har : ∀ v : Fin G.nv, G.arity v = 4) {S : AdmissibleSubforest G}
    (hneg : IsNegDegForest 3 (-1) S.extractedForest) {V : Finset (Fin G.nv)} (hV : V ∈ S.blocks) :
    ∃ u v : Fin G.nv, u ≠ v ∧ V = {u, v} ∧ 3 ≤ edgeMult G u v := by
  have hge : 2 ≤ V.card := (isConnectedVertexBlock_iff.mp (S.blocks_valid V hV)).1
  have hlt : V.card < 4 := (S.block_card_lt hV).trans_eq hnv
  have hdeg : IsNegDegDiagram 3 (-1)
      (inducedSubdiagram G V (S.blocks_valid V hV)).toFeynmanDiagram :=
    (AdmissibleSubforest.isNegDegForest_extractedForest_iff 3 (-1) S).mp hneg V hV
  rw [isNegDegDiagram_iff, diagramDeg_def, FeynmanDiagram.numEdges_mk,
    FeynmanDiagram.numVertices_mk, inducedSubdiagram_ne, inducedSubdiagram_nv] at hdeg
  have hcard : V.card = 2 ∨ V.card = 3 := by omega
  rcases hcard with h2 | h3
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
    refine ⟨u, v, huv, rfl, ?_⟩
    rw [inducedEdges_pair_eq_pairEdges, ← edgeMult_def] at hdeg
    have hconst : ((3 : ℕ) : ℝ) * (((({u, v} : Finset (Fin G.nv)).card - 1 : ℕ) : ℝ)) = 3 := by
      rw [Finset.card_pair huv]; norm_num
    rw [hconst] at hdeg
    have hge3 : (3 : ℝ) ≤ (edgeMult G u v : ℝ) := by linarith
    exact_mod_cast hge3
  · exfalso
    have hcomp : (Finset.univ \ V).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcomp
    have hVerase : V = Finset.univ.erase w := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      have hx : x ∈ Finset.univ \ V ↔ x = w := by rw [hw, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
      tauto
    rw [hVerase, card_inducedEdges_erase, hne, har w] at hdeg
    have hcard_er : (Finset.univ.erase w).card = 3 := by rw [← hVerase, h3]
    rw [hcard_er] at hdeg
    norm_num at hdeg

private abbrev z4tbV : Fin 4 ≃ Fin concreteZ4TwoBananas.nv :=
  (finCongr concreteZ4TwoBananas_nv).symm

private abbrev z4tbE : Fin 8 ≃ Fin concreteZ4TwoBananas.ne :=
  (finCongr concreteZ4TwoBananas_ne).symm

private def blockTB01 : Finset (Fin concreteZ4TwoBananas.nv) := {z4tbV 0, z4tbV 1}
private def blockTB23 : Finset (Fin concreteZ4TwoBananas.nv) := {z4tbV 2, z4tbV 3}

private theorem blockTB01_card : blockTB01.card = 2 :=
  Finset.card_pair (z4tbV.injective.ne (by decide))

private theorem blockTB23_card : blockTB23.card = 2 :=
  Finset.card_pair (z4tbV.injective.ne (by decide))

private theorem blockTB01_valid : IsConnectedVertexBlock concreteZ4TwoBananas blockTB01 := by
  rw [isConnectedVertexBlock_iff, blockTB01_card]
  refine ⟨le_rfl, ?_⟩
  rw [Graph.connected_iff_forall_reachable]
  have hv0 : z4tbV 0 ∈ (blockTB01 : Set (Fin concreteZ4TwoBananas.nv)) :=
    Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  have hv1 : z4tbV 1 ∈ (blockTB01 : Set (Fin concreteZ4TwoBananas.nv)) :=
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hlink : (concreteZ4TwoBananas.graph.induce (blockTB01 : Set _)).IsLink
      (z4tbE 0) (z4tbV 0) (z4tbV 1) := by
    rw [Graph.induce_isLink]
    exact ⟨(concreteZ4TwoBananas_isLink_iff 0 0 1).mpr (Or.inl ⟨rfl, rfl⟩), hv0, hv1⟩
  refine ⟨⟨z4tbV 0, by rw [Graph.vertexSet_induce]; exact hv0⟩, fun a b ha hb ↦ ?_⟩
  rw [Graph.vertexSet_induce] at ha hb
  have ha' : a = z4tbV 0 ∨ a = z4tbV 1 := by
    simpa only [blockTB01, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using ha
  have hb' : b = z4tbV 0 ∨ b = z4tbV 1 := by
    simpa only [blockTB01, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact Graph.Reachable.refl (by rw [Graph.vertexSet_induce]; exact hv0)
  · exact hlink.reachable
  · exact hlink.symm.reachable
  · exact Graph.Reachable.refl (by rw [Graph.vertexSet_induce]; exact hv1)

private theorem blockTB23_valid : IsConnectedVertexBlock concreteZ4TwoBananas blockTB23 := by
  rw [isConnectedVertexBlock_iff, blockTB23_card]
  refine ⟨le_rfl, ?_⟩
  rw [Graph.connected_iff_forall_reachable]
  have hv2 : z4tbV 2 ∈ (blockTB23 : Set (Fin concreteZ4TwoBananas.nv)) :=
    Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  have hv3 : z4tbV 3 ∈ (blockTB23 : Set (Fin concreteZ4TwoBananas.nv)) :=
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hlink : (concreteZ4TwoBananas.graph.induce (blockTB23 : Set _)).IsLink
      (z4tbE 3) (z4tbV 2) (z4tbV 3) := by
    rw [Graph.induce_isLink]
    exact ⟨(concreteZ4TwoBananas_isLink_iff 3 2 3).mpr (Or.inl ⟨rfl, rfl⟩), hv2, hv3⟩
  refine ⟨⟨z4tbV 2, by rw [Graph.vertexSet_induce]; exact hv2⟩, fun a b ha hb ↦ ?_⟩
  rw [Graph.vertexSet_induce] at ha hb
  have ha' : a = z4tbV 2 ∨ a = z4tbV 3 := by
    simpa only [blockTB23, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using ha
  have hb' : b = z4tbV 2 ∨ b = z4tbV 3 := by
    simpa only [blockTB23, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact Graph.Reachable.refl (by rw [Graph.vertexSet_induce]; exact hv2)
  · exact hlink.reachable
  · exact hlink.symm.reachable
  · exact Graph.Reachable.refl (by rw [Graph.vertexSet_induce]; exact hv3)

private theorem blockTB01_disjoint_blockTB23 : Disjoint blockTB01 blockTB23 := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [blockTB01, blockTB23, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
    exact absurd (z4tbV.injective h) (by decide)

private theorem blockTB01_ne_blockTB23 : blockTB01 ≠ blockTB23 := by
  intro h
  have hm : z4tbV 0 ∈ blockTB23 := h ▸ Finset.mem_insert_self _ _
  simp only [blockTB23, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h1 | h1 <;> exact absurd (z4tbV.injective h1) (by decide)

private def subforestTB01 : AdmissibleSubforest concreteZ4TwoBananas where
  blocks := {blockTB01}
  blocks_nonempty := Finset.singleton_nonempty _
  blocks_valid V hV := (Finset.mem_singleton.mp hV) ▸ blockTB01_valid
  blocks_disjoint := by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
  not_full h := by
    have hcard : blockTB01.card = 4 := by
      have hm : blockTB01 ∈ ({Finset.univ} : Finset (Finset (Fin concreteZ4TwoBananas.nv))) := by
        rw [← h]; exact Finset.mem_singleton_self _
      rw [Finset.mem_singleton.mp hm, Finset.card_univ, Fintype.card_fin, concreteZ4TwoBananas_nv]
    rw [blockTB01_card] at hcard; omega

private def subforestTB23 : AdmissibleSubforest concreteZ4TwoBananas where
  blocks := {blockTB23}
  blocks_nonempty := Finset.singleton_nonempty _
  blocks_valid V hV := (Finset.mem_singleton.mp hV) ▸ blockTB23_valid
  blocks_disjoint := by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
  not_full h := by
    have hcard : blockTB23.card = 4 := by
      have hm : blockTB23 ∈ ({Finset.univ} : Finset (Finset (Fin concreteZ4TwoBananas.nv))) := by
        rw [← h]; exact Finset.mem_singleton_self _
      rw [Finset.mem_singleton.mp hm, Finset.card_univ, Fintype.card_fin, concreteZ4TwoBananas_nv]
    rw [blockTB23_card] at hcard; omega

private def subforestTBBoth : AdmissibleSubforest concreteZ4TwoBananas where
  blocks := {blockTB01, blockTB23}
  blocks_nonempty := ⟨blockTB01, Finset.mem_insert_self _ _⟩
  blocks_valid V hV := by
    rcases Finset.mem_insert.mp hV with rfl | hV2
    · exact blockTB01_valid
    · exact (Finset.mem_singleton.mp hV2) ▸ blockTB23_valid
  blocks_disjoint := by
    intro V hV W hW hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hV hW
    rcases hV with rfl | rfl <;> rcases hW with rfl | rfl
    · exact absurd rfl hne
    · exact blockTB01_disjoint_blockTB23
    · exact blockTB01_disjoint_blockTB23.symm
    · exact absurd rfl hne
  not_full h := by
    have hcard : ({blockTB01, blockTB23} : Finset _).card = 1 := by
      rw [h, Finset.card_singleton]
    rw [Finset.card_pair blockTB01_ne_blockTB23] at hcard; omega

private theorem subforestTB01_blocks : subforestTB01.blocks = {blockTB01} := rfl
private theorem subforestTB23_blocks : subforestTB23.blocks = {blockTB23} := rfl
private theorem subforestTBBoth_blocks : subforestTBBoth.blocks = {blockTB01, blockTB23} := rfl

private def z4tbSwapV : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

private def z4tbSwapE : Equiv.Perm (Fin 8) :=
  ⟨![3, 4, 5, 0, 1, 2, 6, 7], ![3, 4, 5, 0, 1, 2, 6, 7], by decide, by decide⟩

private theorem z4tbSwap_link :
    ∀ (e : Fin 8) (u v : Fin 4),
      ((u = ![0, 0, 0, 2, 2, 2, 0, 1] e ∧ v = ![1, 1, 1, 3, 3, 3, 2, 3] e) ∨
       (u = ![1, 1, 1, 3, 3, 3, 2, 3] e ∧ v = ![0, 0, 0, 2, 2, 2, 0, 1] e)) ↔
      ((z4tbSwapV u = ![0, 0, 0, 2, 2, 2, 0, 1] (z4tbSwapE e) ∧
        z4tbSwapV v = ![1, 1, 1, 3, 3, 3, 2, 3] (z4tbSwapE e)) ∨
       (z4tbSwapV u = ![1, 1, 1, 3, 3, 3, 2, 3] (z4tbSwapE e) ∧
        z4tbSwapV v = ![0, 0, 0, 2, 2, 2, 0, 1] (z4tbSwapE e))) := by
  decide

private def z4tbSwapAut : DiagramAut concreteZ4TwoBananas :=
  DiagramIso.mkFin (Equiv.permCongr z4tbV z4tbSwapV) (Equiv.permCongr z4tbE z4tbSwapE)
    fun e u v ↦ by
      obtain ⟨k, rfl⟩ := z4tbE.surjective e
      obtain ⟨a, rfl⟩ := z4tbV.surjective u
      obtain ⟨b, rfl⟩ := z4tbV.surjective v
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rw [concreteZ4TwoBananas_isLink_iff, concreteZ4TwoBananas_isLink_iff]
      exact z4tbSwap_link k a b

private theorem mapIso_z4tbSwapAut_subforestTB01 :
    AdmissibleSubforest.mapIso z4tbSwapAut subforestTB01 = subforestTB23 := by
  refine AdmissibleSubforest.ext ?_
  rw [AdmissibleSubforest.mapIso_blocks, subforestTB01_blocks, subforestTB23_blocks,
    Finset.image_singleton]
  congr 1
  simp only [blockTB01, blockTB23, Finset.image_insert, Finset.image_singleton, z4tbSwapAut,
    DiagramIso.vEquiv_mkFin, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem inducedSubdiagram_blockTB01_eq_fgIII :
    (inducedSubdiagram concreteZ4TwoBananas blockTB01 blockTB01_valid).toFeynmanDiagram =
      fgIII := by
  rw [← fgIII.out_eq, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  have hfg_nv : fgIII.out.nv = 2 := by
    have h := multiNorm_countingMapRaw fgIII.out.toFeynmanDiagram
    rw [FeynmanDiagram.numVertices_mk, fgIII.out_eq, countingMapRaw_fgIII, multiNorm_single] at h
    exact h.symm
  have hfg_ne : fgIII.out.ne = 3 := by
    have h := multiEdgeSum_countingMapRaw fgIII.out.toFeynmanDiagram
    rw [FeynmanDiagram.numEdges_mk, fgIII.out_eq, countingMapRaw_fgIII, multiEdgeSum_single] at h
    omega
  refine iso_of_nv_two (by rw [inducedSubdiagram_nv, blockTB01_card]) hfg_nv ?_
  rw [inducedSubdiagram_ne, blockTB01, inducedEdges_pair_eq_pairEdges, ← edgeMult_def,
    edgeMult_concreteZ4TwoBananas, hfg_ne]
  decide

private theorem inducedSubdiagram_blockTB23_eq_fgIII :
    (inducedSubdiagram concreteZ4TwoBananas blockTB23 blockTB23_valid).toFeynmanDiagram =
      fgIII := by
  rw [← fgIII.out_eq, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  have hfg_nv : fgIII.out.nv = 2 := by
    have h := multiNorm_countingMapRaw fgIII.out.toFeynmanDiagram
    rw [FeynmanDiagram.numVertices_mk, fgIII.out_eq, countingMapRaw_fgIII, multiNorm_single] at h
    exact h.symm
  have hfg_ne : fgIII.out.ne = 3 := by
    have h := multiEdgeSum_countingMapRaw fgIII.out.toFeynmanDiagram
    rw [FeynmanDiagram.numEdges_mk, fgIII.out_eq, countingMapRaw_fgIII, multiEdgeSum_single] at h
    omega
  refine iso_of_nv_two (by rw [inducedSubdiagram_nv, blockTB23_card]) hfg_nv ?_
  rw [inducedSubdiagram_ne, blockTB23, inducedEdges_pair_eq_pairEdges, ← edgeMult_def,
    edgeMult_concreteZ4TwoBananas, hfg_ne]
  decide

private theorem extractedForest_subforestTB01 :
    subforestTB01.extractedForest = Finsupp.single fgIII 1 := by
  let _ : Unique subforestTB01.blocks :=
    ⟨⟨⟨blockTB01, by rw [subforestTB01_blocks]; exact Finset.mem_singleton_self _⟩⟩,
      fun ⟨V, hV⟩ ↦ Subtype.ext (by
        rw [subforestTB01_blocks] at hV; exact Finset.mem_singleton.mp hV)⟩
  rw [AdmissibleSubforest.extractedForest_def, Fintype.sum_unique]
  change Finsupp.single
    (inducedSubdiagram concreteZ4TwoBananas blockTB01 blockTB01_valid).toFeynmanDiagram 1 = _
  rw [inducedSubdiagram_blockTB01_eq_fgIII]

private theorem extractedForest_subforestTB23 :
    subforestTB23.extractedForest = Finsupp.single fgIII 1 := by
  rw [← mapIso_z4tbSwapAut_subforestTB01, AdmissibleSubforest.extractedForest_mapIso,
    extractedForest_subforestTB01]

private theorem extractedForest_subforestTBBoth :
    subforestTBBoth.extractedForest = Finsupp.single fgIII 2 := by
  let b1 : subforestTBBoth.blocks :=
    ⟨blockTB01, by rw [subforestTBBoth_blocks]; exact Finset.mem_insert_self _ _⟩
  let b2 : subforestTBBoth.blocks :=
    ⟨blockTB23, by
      rw [subforestTBBoth_blocks]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hbne : b1 ≠ b2 := fun h ↦ blockTB01_ne_blockTB23 (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset subforestTBBoth.blocks) = {b1, b2} := by
    ext ⟨V, hV⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, b1, b2,
      Subtype.mk.injEq]
    rw [subforestTBBoth_blocks, Finset.mem_insert, Finset.mem_singleton] at hV
    exact hV
  rw [AdmissibleSubforest.extractedForest_def, huniv, Finset.sum_pair hbne]
  dsimp only [b1, b2]
  rw [inducedSubdiagram_blockTB01_eq_fgIII, inducedSubdiagram_blockTB23_eq_fgIII,
    ← Finsupp.single_add]

private theorem contractEdges_subforestTB01 :
    contractEdges concreteZ4TwoBananas subforestTB01 =
      {z4tbE 3, z4tbE 4, z4tbE 5, z4tbE 6, z4tbE 7} := by
  ext e
  obtain ⟨k, rfl⟩ := z4tbE.surjective e
  have hlink := (concreteZ4TwoBananas_isLink_iff k
    (![0, 0, 0, 2, 2, 2, 0, 1] k) (![1, 1, 1, 3, 3, 3, 2, 3] k)).mpr (Or.inl ⟨rfl, rfl⟩)
  rw [mem_contractEdges_of_isLink hlink, subforestTB01_blocks]
  clear hlink
  simp only [Finset.mem_singleton, forall_eq, blockTB01, Finset.mem_insert,
    z4tbV.injective.eq_iff, z4tbE.injective.eq_iff]
  revert k; decide

private theorem contract_subforestTB01 :
    (contract concreteZ4TwoBananas subforestTB01).toFeynmanDiagram = fgIIIplus := by
  have hmem : (contract concreteZ4TwoBananas subforestTB01).toFeynmanDiagram ∈
      fiberFinset (countingMap fgIIIplus) := by
    rw [mem_fiberFinset]
    apply Subtype.ext
    rw [countingMap_val, countingMap_fgIIIplus, countingMapRaw_mk,
      ConcreteDiagram.countingMapRaw_def]
    let C := contract concreteZ4TwoBananas subforestTB01
    let vB : Fin C.nv := contractProj concreteZ4TwoBananas subforestTB01 (z4tbV 0)
    let v2 : Fin C.nv := contractProj concreteZ4TwoBananas subforestTB01 (z4tbV 2)
    let v3 : Fin C.nv := contractProj concreteZ4TwoBananas subforestTB01 (z4tbV 3)
    have hvB1 : contractProj concreteZ4TwoBananas subforestTB01 (z4tbV 1) = vB := by
      rw [contractProj_eq_iff]
      exact Or.inr ⟨blockTB01, by rw [subforestTB01_blocks]; exact Finset.mem_singleton_self _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩
    have hneProj : ∀ i j : Fin 4, i ≠ j → (i = 2 ∨ i = 3 ∨ j = 2 ∨ j = 3) →
        contractProj concreteZ4TwoBananas subforestTB01 (z4tbV i) ≠
          contractProj concreteZ4TwoBananas subforestTB01 (z4tbV j) := by
      intro i j hij h23 h
      rw [contractProj_eq_iff] at h
      rcases h with h0 | ⟨V, hV, hiV, hjV⟩
      · exact hij (z4tbV.injective h0)
      · rw [subforestTB01_blocks, Finset.mem_singleton] at hV
        rw [hV] at hiV hjV
        simp only [blockTB01, Finset.mem_insert, Finset.mem_singleton,
          z4tbV.injective.eq_iff] at hiV hjV
        omega
    have hB2 : vB ≠ v2 := hneProj 0 2 (by decide) (by decide)
    have hB3 : vB ≠ v3 := hneProj 0 3 (by decide) (by decide)
    have h23 : v2 ≠ v3 := hneProj 2 3 (by decide) (by decide)
    have huniv : (Finset.univ : Finset (Fin C.nv)) = {vB, v2, v3} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      obtain ⟨y, rfl⟩ := contractProj_surjective concreteZ4TwoBananas subforestTB01 x
      obtain ⟨i, rfl⟩ := z4tbV.surjective y
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inl hvB1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hendA : ∀ k : Fin 8,
        contractProj concreteZ4TwoBananas subforestTB01 (z4tbV (![0, 0, 0, 2, 2, 2, 0, 1] k)) =
          ![vB, vB, vB, v2, v2, v2, vB, vB] k := fun k ↦ by
      fin_cases k <;> first | rfl | exact hvB1
    have hendB : ∀ k : Fin 8,
        contractProj concreteZ4TwoBananas subforestTB01 (z4tbV (![1, 1, 1, 3, 3, 3, 2, 3] k)) =
          ![vB, vB, vB, v3, v3, v3, v2, v3] k := fun k ↦ by
      fin_cases k <;> first | rfl | exact hvB1
    have hinc : ∀ (k : Fin 8) (hk : z4tbE k ∈ contractEdges concreteZ4TwoBananas subforestTB01)
        (x : Fin C.nv),
        C.graph.Inc ((contract_edgeEquiv concreteZ4TwoBananas subforestTB01).symm ⟨z4tbE k, hk⟩) x ↔
          x = ![vB, vB, vB, v2, v2, v2, vB, vB] k ∨ x = ![vB, vB, vB, v3, v3, v3, v2, v3] k := by
      intro k hk x
      have hlink0 := (concreteZ4TwoBananas_isLink_iff k
        (![0, 0, 0, 2, 2, 2, 0, 1] k) (![1, 1, 1, 3, 3, 3, 2, 3] k)).mpr (Or.inl ⟨rfl, rfl⟩)
      have hlinkC : C.graph.IsLink
          ((contract_edgeEquiv concreteZ4TwoBananas subforestTB01).symm ⟨z4tbE k, hk⟩)
          (![vB, vB, vB, v2, v2, v2, vB, vB] k)
          (![vB, vB, vB, v3, v3, v3, v2, v3] k) := by
        rw [contract_isLink_iff]
        exact ⟨_, _, by simpa using hlink0, hendA k, hendB k⟩
      exact ⟨fun h ↦ h.eq_or_eq_of_isLink hlinkC,
        fun h ↦ h.elim (fun hx ↦ hx ▸ hlinkC.inc_left) (fun hx ↦ hx ▸ hlinkC.inc_right)⟩
    have hcard_arity : ∀ (x : Fin C.nv),
        C.arity x = (({3, 4, 5, 6, 7} : Finset (Fin 8)).filter fun k ↦
          x = ![vB, vB, vB, v2, v2, v2, vB, vB] k ∨
            x = ![vB, vB, vB, v3, v3, v3, v2, v3] k).card := by
      intro x
      rw [ConcreteDiagram.arity_eq_card_incEdges]
      refine Finset.card_bij
        (fun e _ ↦ z4tbE.symm (contract_edgeEquiv concreteZ4TwoBananas subforestTB01 e).1)
        ?_ ?_ ?_
      · intro e he
        rw [ConcreteDiagram.mem_incEdges] at he
        have hmemE := (contract_edgeEquiv concreteZ4TwoBananas subforestTB01 e).2
        set k := z4tbE.symm (contract_edgeEquiv concreteZ4TwoBananas subforestTB01 e).1
        have hkE : z4tbE k = (contract_edgeEquiv concreteZ4TwoBananas subforestTB01 e).1 :=
          z4tbE.apply_symm_apply _
        have hk : z4tbE k ∈ contractEdges concreteZ4TwoBananas subforestTB01 := hkE ▸ hmemE
        have hkset : k ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8)) := by
          rw [contractEdges_subforestTB01] at hk
          simpa only [Finset.mem_insert, Finset.mem_singleton, z4tbE.injective.eq_iff] using hk
        have heq : (contract_edgeEquiv concreteZ4TwoBananas subforestTB01).symm ⟨z4tbE k, hk⟩ = e :=
          (contract_edgeEquiv concreteZ4TwoBananas subforestTB01).symm_apply_eq.mpr
            (Subtype.ext hkE.symm)
        rw [Finset.mem_filter]
        exact ⟨hkset, (hinc k hk x).mp (heq.symm ▸ he)⟩
      · intro e₁ _ e₂ _ heq
        exact (contract_edgeEquiv concreteZ4TwoBananas subforestTB01).injective
          (Subtype.ext (z4tbE.symm.injective heq))
      · intro k hk
        rw [Finset.mem_filter] at hk
        have hkE : z4tbE k ∈ contractEdges concreteZ4TwoBananas subforestTB01 := by
          rw [contractEdges_subforestTB01]
          simpa only [Finset.mem_insert, Finset.mem_singleton, z4tbE.injective.eq_iff] using hk.1
        refine ⟨(contract_edgeEquiv concreteZ4TwoBananas subforestTB01).symm ⟨z4tbE k, hkE⟩, ?_,
          by simp⟩
        rw [ConcreteDiagram.mem_incEdges]
        exact (hinc k hkE x).mpr hk.2
    have harB : C.arity vB = 2 := by
      rw [hcard_arity]
      have hf : (({3, 4, 5, 6, 7} : Finset (Fin 8)).filter fun k ↦
          vB = ![vB, vB, vB, v2, v2, v2, vB, vB] k ∨
            vB = ![vB, vB, vB, v3, v3, v3, v2, v3] k) = {6, 7} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        fin_cases k <;> simp [hB2, hB3]
      rw [hf, Finset.card_pair (by decide)]
    have har2 : C.arity v2 = 4 := by
      rw [hcard_arity]
      have hf : (({3, 4, 5, 6, 7} : Finset (Fin 8)).filter fun k ↦
          v2 = ![vB, vB, vB, v2, v2, v2, vB, vB] k ∨
            v2 = ![vB, vB, vB, v3, v3, v3, v2, v3] k) = {3, 4, 5, 6} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        fin_cases k <;> simp [hB2.symm, h23]
      rw [hf]; decide
    have har3 : C.arity v3 = 4 := by
      rw [hcard_arity]
      have hf : (({3, 4, 5, 6, 7} : Finset (Fin 8)).filter fun k ↦
          v3 = ![vB, vB, vB, v2, v2, v2, vB, vB] k ∨
            v3 = ![vB, vB, vB, v3, v3, v3, v2, v3] k) = {3, 4, 5, 7} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        fin_cases k <;> simp [hB3.symm, h23.symm]
      rw [hf]; decide
    rw [huniv, Finset.sum_insert (by simp [hB2, hB3]), Finset.sum_pair h23, harB, har2, har3,
      ← Finsupp.single_add]
  rw [fiberFinset_countingMap_fgIIIplus, Finset.mem_singleton] at hmem
  exact hmem

private theorem contract_subforestTB23 :
    (contract concreteZ4TwoBananas subforestTB23).toFeynmanDiagram = fgIIIplus := by
  rw [← mapIso_z4tbSwapAut_subforestTB01, ← contract_toFeynmanDiagram_eq_of_iso,
    contract_subforestTB01]

private theorem contractEdges_subforestTBBoth :
    contractEdges concreteZ4TwoBananas subforestTBBoth = {z4tbE 6, z4tbE 7} := by
  ext e
  obtain ⟨k, rfl⟩ := z4tbE.surjective e
  have hlink := (concreteZ4TwoBananas_isLink_iff k
    (![0, 0, 0, 2, 2, 2, 0, 1] k) (![1, 1, 1, 3, 3, 3, 2, 3] k)).mpr (Or.inl ⟨rfl, rfl⟩)
  rw [mem_contractEdges_of_isLink hlink, subforestTBBoth_blocks]
  clear hlink
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, blockTB01, blockTB23, z4tbV.injective.eq_iff, z4tbE.injective.eq_iff]
  revert k; decide

private theorem contract_subforestTBBoth :
    (contract concreteZ4TwoBananas subforestTBBoth).toFeynmanDiagram = yII := by
  have hnv : (contract concreteZ4TwoBananas subforestTBBoth).nv = 2 := by
    have hcard := Fintype.card_congr (contract_vertexEquiv concreteZ4TwoBananas subforestTBBoth)
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe] at hcard
    have hblocks : subforestTBBoth.blocks.card = 2 := by
      rw [subforestTBBoth_blocks, Finset.card_pair blockTB01_ne_blockTB23]
    have hrem :
        IsEmpty { v : Fin concreteZ4TwoBananas.nv // ∀ V ∈ subforestTBBoth.blocks, v ∉ V } :=
      ⟨fun ⟨v, hv⟩ ↦ by
        obtain ⟨i, rfl⟩ := z4tbV.surjective v
        have h01 := hv blockTB01 (by rw [subforestTBBoth_blocks]; exact Finset.mem_insert_self _ _)
        have h23 := hv blockTB23 (by
          rw [subforestTBBoth_blocks]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [blockTB01, blockTB23, Finset.mem_insert, Finset.mem_singleton,
          z4tbV.injective.eq_iff] at h01 h23
        fin_cases i <;> simp at h01 h23⟩
    rw [hblocks, Fintype.card_eq_zero, add_zero] at hcard
    exact hcard
  have hne : (contract concreteZ4TwoBananas subforestTBBoth).ne = 2 := by
    have hc := Fintype.card_congr (contract_edgeEquiv concreteZ4TwoBananas subforestTBBoth)
    rw [Fintype.card_fin, Fintype.card_coe, contractEdges_subforestTBBoth,
      Finset.card_pair (z4tbE.injective.ne (by decide))] at hc
    exact hc
  have hy_nv : yII.out.nv = 2 := by
    have h := multiNorm_countingMapRaw yII.out.toFeynmanDiagram
    rw [FeynmanDiagram.numVertices_mk, yII.out_eq, ← countingMap_val, countingMap_yII,
      multiNorm_single] at h
    exact h.symm
  have hy_ne : yII.out.ne = 2 := by
    have h := multiEdgeSum_countingMapRaw yII.out.toFeynmanDiagram
    rw [FeynmanDiagram.numEdges_mk, yII.out_eq, ← countingMap_val, countingMap_yII,
      multiEdgeSum_single] at h
    omega
  rw [← yII.out_eq, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  exact iso_of_nv_two hnv hy_nv (hne.trans hy_ne.symm)

private theorem z4tb_mult_ge3_pairs :
    ∀ a b : Fin 4,
      3 ≤ ![![0, 3, 1, 0], ![3, 0, 0, 1], ![1, 0, 0, 3], ![0, 1, 3, 0]] a b →
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by
  decide

private theorem negDegAdmissibleSubforest_z4TwoBananas_iff
    (S : AdmissibleSubforest concreteZ4TwoBananas) :
    IsNegDegForest 3 (-1) S.extractedForest ↔
      S = subforestTB01 ∨ S = subforestTB23 ∨ S = subforestTBBoth := by
  constructor
  · intro hneg
    have hsub : S.blocks ⊆ {blockTB01, blockTB23} := by
      intro V hV
      obtain ⟨u, v, _, rfl, hge3⟩ := negDeg_block_of_reg4 concreteZ4TwoBananas_nv
        concreteZ4TwoBananas_ne concreteZ4TwoBananas_arity hneg hV
      obtain ⟨a, rfl⟩ := z4tbV.surjective u
      obtain ⟨b, rfl⟩ := z4tbV.surjective v
      rw [edgeMult_concreteZ4TwoBananas] at hge3
      have hab := z4tb_mult_ge3_pairs a b hge3
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl (Finset.pair_comm _ _)
      · exact Or.inr rfl
      · exact Or.inr (Finset.pair_comm _ _)
    by_cases h1 : blockTB01 ∈ S.blocks <;> by_cases h2 : blockTB23 ∈ S.blocks
    · right; right
      refine AdmissibleSubforest.ext (Finset.Subset.antisymm
        (hsub.trans (by rw [subforestTBBoth_blocks])) ?_)
      rw [subforestTBBoth_blocks]
      intro V hV
      rcases Finset.mem_insert.mp hV with rfl | hV'
      · exact h1
      · exact (Finset.mem_singleton.mp hV') ▸ h2
    · left
      refine AdmissibleSubforest.ext ?_
      rw [subforestTB01_blocks]
      ext V
      simp only [Finset.mem_singleton]
      refine ⟨fun hV ↦ ?_, fun hV ↦ hV ▸ h1⟩
      rcases Finset.mem_insert.mp (hsub hV) with rfl | hV'
      · rfl
      · exact absurd ((Finset.mem_singleton.mp hV') ▸ hV) h2
    · right; left
      refine AdmissibleSubforest.ext ?_
      rw [subforestTB23_blocks]
      ext V
      simp only [Finset.mem_singleton]
      refine ⟨fun hV ↦ ?_, fun hV ↦ hV ▸ h2⟩
      rcases Finset.mem_insert.mp (hsub hV) with rfl | hV'
      · exact absurd hV h1
      · exact Finset.mem_singleton.mp hV'
    · exfalso
      obtain ⟨V, hV⟩ := S.blocks_nonempty
      rcases Finset.mem_insert.mp (hsub hV) with rfl | hV'
      · exact h1 hV
      · exact h2 ((Finset.mem_singleton.mp hV') ▸ hV)
  · have hfg : ∀ n : ℕ, n ≠ 0 → IsNegDegForest 3 (-1) (Finsupp.single fgIII n) := fun n hn ↦ by
      rw [isNegDegForest_iff]
      exact ⟨Finsupp.single_ne_zero.mpr hn, fun Γ hΓ ↦
        (Finset.mem_singleton.mp (Finsupp.support_single_subset hΓ)) ▸ isNegDegDiagram_fgIII_phi43⟩
    rintro (rfl | rfl | rfl)
    · rw [extractedForest_subforestTB01]; exact hfg 1 one_ne_zero
    · rw [extractedForest_subforestTB23]; exact hfg 1 one_ne_zero
    · rw [extractedForest_subforestTBBoth]; exact hfg 2 (by decide)

public section

/-- Reduced `\Phi^4_3` coproduct `\Delta_\mathbf{F}(\ZIVI) = 0` (`L3237`). -/
theorem deltaF_z4DoubleCycle_phi43 : deltaF 3 (-1) z4DoubleCycle = 0 := by
  classical
  rw [z4DoubleCycle_def, deltaF_mk, concreteDeltaF_def]
  refine Finset.sum_eq_zero fun S _ ↦ ite_eq_right_iff.mpr fun hneg ↦ ?_
  exfalso
  obtain ⟨V, hV⟩ := S.blocks_nonempty
  obtain ⟨u, v, _, _, hge3⟩ := negDeg_block_of_reg4 concreteZ4DoubleCycle_nv
    concreteZ4DoubleCycle_ne concreteZ4DoubleCycle_arity hneg hV
  have hle2 := edgeMult_concreteZ4DoubleCycle_le_two u v
  omega

/-- Reduced `\Phi^4_3` coproduct `\Delta_\mathbf{F}(\ZIVII) = 0` (`L3237`). -/
theorem deltaF_z4DoubleMatchK4_phi43 : deltaF 3 (-1) z4DoubleMatchK4 = 0 := by
  classical
  rw [z4DoubleMatchK4_def, deltaF_mk, concreteDeltaF_def]
  refine Finset.sum_eq_zero fun S _ ↦ ite_eq_right_iff.mpr fun hneg ↦ ?_
  exfalso
  obtain ⟨V, hV⟩ := S.blocks_nonempty
  obtain ⟨u, v, _, _, hge3⟩ := negDeg_block_of_reg4 concreteZ4DoubleMatchK4_nv
    concreteZ4DoubleMatchK4_ne concreteZ4DoubleMatchK4_arity hneg hV
  have hle2 := edgeMult_concreteZ4DoubleMatchK4_le_two u v
  omega

/-- Reduced `\Phi^4_3` coproduct
`\Delta_\mathbf{F}(\ZIV) = 2 \FGIII \otimes \FGIIIplus + \FGIII^2 \otimes \YII` (`L3239`). -/
theorem deltaF_z4TwoBananas_phi43 :
    deltaF 3 (-1) z4TwoBananas =
      (2 : ℝ) • (MvPolynomial.X fgIII ⊗ₜ[ℝ] MvPolynomial.X fgIIIplus) +
      (MvPolynomial.X fgIII ^ 2) ⊗ₜ[ℝ] MvPolynomial.X yII := by
  classical
  rw [z4TwoBananas_def, deltaF_mk, concreteDeltaF_def]
  have hne01_23 : subforestTB01 ≠ subforestTB23 := fun h ↦ by
    have hb := congrArg AdmissibleSubforest.blocks h
    rw [subforestTB01_blocks, subforestTB23_blocks] at hb
    have hm : blockTB01 ∈ ({blockTB23} : Finset _) := hb ▸ Finset.mem_singleton_self _
    exact blockTB01_ne_blockTB23 (Finset.mem_singleton.mp hm)
  have hne01_both : subforestTB01 ≠ subforestTBBoth := fun h ↦ by
    have hb := congrArg (fun S ↦ S.blocks.card) h
    rw [subforestTB01_blocks, subforestTBBoth_blocks, Finset.card_singleton,
      Finset.card_pair blockTB01_ne_blockTB23] at hb
    omega
  have hne23_both : subforestTB23 ≠ subforestTBBoth := fun h ↦ by
    have hb := congrArg (fun S ↦ S.blocks.card) h
    rw [subforestTB23_blocks, subforestTBBoth_blocks, Finset.card_singleton,
      Finset.card_pair blockTB01_ne_blockTB23] at hb
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ({subforestTB01, subforestTB23, subforestTBBoth} :
      Finset (AdmissibleSubforest concreteZ4TwoBananas)))]
  · rw [Finset.sum_insert (by simp [hne01_23, hne01_both]), Finset.sum_pair hne23_both]
    have h1 : IsNegDegForest 3 (-1) subforestTB01.extractedForest :=
      (negDegAdmissibleSubforest_z4TwoBananas_iff _).mpr (Or.inl rfl)
    have h2 : IsNegDegForest 3 (-1) subforestTB23.extractedForest :=
      (negDegAdmissibleSubforest_z4TwoBananas_iff _).mpr (Or.inr (Or.inl rfl))
    have h3 : IsNegDegForest 3 (-1) subforestTBBoth.extractedForest :=
      (negDegAdmissibleSubforest_z4TwoBananas_iff _).mpr (Or.inr (Or.inr rfl))
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h3 hn),
      extractedForest_subforestTB01, extractedForest_subforestTB23,
      extractedForest_subforestTBBoth, contract_subforestTB01, contract_subforestTB23,
      contract_subforestTBBoth, forestMonomialF_single_one]
    have hsq : forestMonomialF (Finsupp.single fgIII 2) = MvPolynomial.X fgIII ^ 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Finsupp.single_add, forestMonomialF_add,
        forestMonomialF_single_one, sq]
    rw [hsq, ← add_assoc, two_smul]
  · intro S _ hS
    refine ite_eq_right_iff.mpr fun hneg ↦ ?_
    exfalso
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hS
    exact hS ((negDegAdmissibleSubforest_z4TwoBananas_iff S).mp hneg)

/-! ### Explicit Multi-Index Coproduct and Verification of Theorem 5.2 (`L3199–3243`) -/

/-- Explicit evaluation of `\Delta_\mathbf{F} \circ \mathcal{P}(z_4^4)` (`L3226–3240`). -/
theorem deltaFLin_mapPAlg_z4Pow4_phi43 :
    deltaFLin 3 (-1) (mapPAlg (MvPolynomial.X (countingMap z4TwoBananas))) =
      (4 * (Nat.factorial 4 : ℝ) ^ 3) •
        ((2 : ℝ) • (MvPolynomial.X fgIII ⊗ₜ[ℝ] MvPolynomial.X fgIIIplus) +
          (MvPolynomial.X fgIII ^ 2) ⊗ₜ[ℝ] MvPolynomial.X yII) := by
  rw [mapPAlg_countingMap_z4TwoBananas, map_add, map_add, map_smul, map_smul, map_smul,
    deltaFLin_X, deltaFLin_X, deltaFLin_X, deltaF_z4DoubleCycle_phi43,
    deltaF_z4DoubleMatchK4_phi43, deltaF_z4TwoBananas_phi43, smul_zero, smul_zero,
    zero_add, zero_add]

/-- Explicit reduced multi-index coproduct `\Delta_\mathbf{M}(z_4^4)` in `\Phi^4_3` (`L3206–3208`):
`\Delta_\mathbf{M}(z_4^4) = 4! (4 z_3^2 \otimes z_2 z_4^2 + 32 (z_3^2)^{\tilde{\bullet}^2} \otimes
z_2^2)`. -/
theorem deltaM_z4Pow4_phi43 :
    deltaM 3 (-1) (countingMap z4TwoBananas) =
      (Nat.factorial 4 : ℝ) •
        ((4 : ℝ) •
            (MvPolynomial.X (countingMap fgIII) ⊗ₜ[ℝ] MvPolynomial.X (countingMap fgIIIplus)) +
          (32 : ℝ) •
            ((MvPolynomial.X (countingMap fgIII) ^ 2) ⊗ₜ[ℝ]
              MvPolynomial.X (countingMap yII))) := by
  let rhs : MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg :=
    (Nat.factorial 4 : ℝ) •
      ((4 : ℝ) •
          (MvPolynomial.X (countingMap fgIII) ⊗ₜ[ℝ] MvPolynomial.X (countingMap fgIIIplus)) +
        (32 : ℝ) •
          ((MvPolynomial.X (countingMap fgIII) ^ 2) ⊗ₜ[ℝ] MvPolynomial.X (countingMap yII)))
  have hP : (Algebra.TensorProduct.map mapPAlg mapPAlg) (deltaM 3 (-1) (countingMap z4TwoBananas)) =
      (Algebra.TensorProduct.map mapPAlg mapPAlg) rhs := by
    rw [← deltaFLin_mapPAlg, deltaFLin_mapPAlg_z4Pow4_phi43]
    simp only [rhs, map_smul, map_add, Algebra.TensorProduct.map_tmul,
      mapPAlg_countingMap_fgIII, mapPAlg_countingMap_fgIIIplus,
      mapPAlg_countingMap_fgIII_pow 2, mapPAlg_countingMap_yII,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add, smul_smul]
    congr 1
    · congr 1; norm_num [Nat.factorial]
    · congr 1; norm_num [Nat.factorial]
  have hret := congrArg (Algebra.TensorProduct.map mapPRetractAlg mapPRetractAlg) hP
  have hcomp :
      (Algebra.TensorProduct.map mapPRetractAlg mapPRetractAlg).comp
          (Algebra.TensorProduct.map mapPAlg mapPAlg) =
        AlgHom.id ℝ (MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg) := by
    rw [← Algebra.TensorProduct.map_comp, mapPRetractAlg_comp_mapPAlg,
      Algebra.TensorProduct.map_id]
  simpa only [← AlgHom.comp_apply, hcomp, AlgHom.id_apply] using hret

/-- Unfactored combinatorial coefficient form of `\Delta_\mathbf{M}(z_4^4)` (`L3199–3205`):
`\Delta_\mathbf{M}(z_4^4) = \frac{8 \cdot 4!}{2!} z_3^2 \otimes z_2 z_4^2 +
\frac{64 \cdot 4!}{2!} (z_3^2)^{\tilde{\bullet}^2} \otimes z_2^2`. -/
theorem deltaM_z4Pow4_phi43_unfactored :
    deltaM 3 (-1) (countingMap z4TwoBananas) =
      (8 * (Nat.factorial 4 : ℝ) / (Nat.factorial 2 : ℝ)) •
          (MvPolynomial.X (countingMap fgIII) ⊗ₜ[ℝ] MvPolynomial.X (countingMap fgIIIplus)) +
      (64 * (Nat.factorial 4 : ℝ) / (Nat.factorial 2 : ℝ)) •
          ((MvPolynomial.X (countingMap fgIII) ^ 2) ⊗ₜ[ℝ] MvPolynomial.X (countingMap yII)) := by
  rw [deltaM_z4Pow4_phi43, smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1; norm_num [Nat.factorial]
  · congr 1; norm_num [Nat.factorial]

/-- Explicit evaluation of `(\mathcal{P} \otimes \mathcal{P}) \circ \Delta_\mathbf{M}(z_4^4)`
(`L3224`). -/
theorem mapPAlg_tensor_deltaM_z4Pow4_phi43 :
    (Algebra.TensorProduct.map mapPAlg mapPAlg) (deltaM 3 (-1) (countingMap z4TwoBananas)) =
      (4 * (Nat.factorial 4 : ℝ) ^ 3) •
        ((2 : ℝ) • (MvPolynomial.X fgIII ⊗ₜ[ℝ] MvPolynomial.X fgIIIplus) +
          (MvPolynomial.X fgIII ^ 2) ⊗ₜ[ℝ] MvPolynomial.X yII) := by
  rw [deltaM_z4Pow4_phi43]
  simp only [map_smul, map_add, Algebra.TensorProduct.map_tmul,
    mapPAlg_countingMap_fgIII, mapPAlg_countingMap_fgIIIplus,
    mapPAlg_countingMap_fgIII_pow 2, mapPAlg_countingMap_yII,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add, smul_smul]
  congr 1
  · congr 1; norm_num [Nat.factorial]
  · congr 1; norm_num [Nat.factorial]

/-- Section 5.3 worked verification of Theorem 5.2 (`L3243`):
`(\mathcal{P} \otimes \mathcal{P}) \circ \Delta_\mathbf{M}(z_4^4) =
\Delta_\mathbf{F} \circ \mathcal{P}(z_4^4)`. -/
theorem main2_example_z4Pow4_phi43 :
    (Algebra.TensorProduct.map mapPAlg mapPAlg) (deltaM 3 (-1) (countingMap z4TwoBananas)) =
      deltaFLin 3 (-1) (mapPAlg (MvPolynomial.X (countingMap z4TwoBananas))) := by
  rw [mapPAlg_tensor_deltaM_z4Pow4_phi43, deltaFLin_mapPAlg_z4Pow4_phi43]

end

end Papers.arxiv_2501_08151
