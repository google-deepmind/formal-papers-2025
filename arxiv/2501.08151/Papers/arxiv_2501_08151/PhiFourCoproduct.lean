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

public import Papers.arxiv_2501_08151.ExponentialRenorm
public import Papers.arxiv_2501_08151.Section2Examples

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sections 5.1–5.2 (Part I): `\Phi^4_3` Multi-Indices, Coproduct, and Renormalisation Map

Formalizes the combinatorial and Hopf-algebraic core of Sections 5.1 and 5.2 of Yvain Bruned and
Yingtong Hou, *Renormalising Feynman diagrams with multi-indices* (`arXiv:2501.08151v3`,
`multi_indices_QFT.tex`, `L3011–3140`) under standard Lean axioms:

- `\Phi^4_3` insertion rule `phi43Rule = {2, 4}` (`d = 3`, `\ell = -1`) and populated multi-indices
  `phi43Z3Sq` (`z_3^2`), `phi43Z2Sq` (`z_2^2`), `phi43Z4Pow` (`z_4^n`, `n \ge 2`), and
  `phi43Z2PowZ4Pow` (`z_2^m z_4^r`, `m + r \ge 2`, `(m, r) \ne (1, 1)`), together with
  `not_isPopulated_z2_z4`.
- Complete classification `isNegDeg_phi43_of_le_four` of negative-degree multi-indices with arities
  `\le 4` as `\{z_3^2, z_4^2, z_4^3\}`, vanishing of `negDegMultiIndexOfSizeForRule` for `n > 3`,
  and closure `phi43_rule_closed` of `phi43Rule` under `\Delta_\mathbf{M}`.
- Explicit extraction-contraction coproduct `\Delta_\mathbf{M}(z_4^n)` (`eq:coproduct_example`,
  `L3080–3121`), twisted antipodes `\mathcal{A}_\mathbf{M}` / `\hat{\mathcal{A}}_\mathbf{M}`
  (`L3124–3129`), and renormalisation map `\hat{M}_\mathbf{M}(z_4^n)` (`L3133–3140`).

## Source correspondence

- `\Phi^4_3` model, rule `\mathcal{R} = \{2, 4\}`, and `eq:coproduct_example`
  (`multi_indices_QFT.tex`, Sections 5.1–5.2, `L3011–3121`)
- Twisted antipode and `\hat{M}_\mathbf{M}(z_4^n)` (`L3122–3140`)
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct
open MeasureTheory

/-! ### Private Multigraph Builders for Populated `\Phi^4_3` Multi-Indices -/

private def mkEndsGraphPhi4 {nv ne : ℕ} (endA endB : Fin ne → Fin nv) :
    Graph (Fin nv) (Fin ne) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u w := (u = endA e ∧ w = endB e) ∨ (u = endB e ∧ w = endA e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    exact ⟨endA e, endB e, Or.inl ⟨rfl, rfl⟩⟩

private theorem mkEndsGraphPhi4_loopless {nv ne : ℕ} (endA endB : Fin ne → Fin nv)
    (hne : ∀ e, endA e ≠ endB e) : (mkEndsGraphPhi4 endA endB).Loopless := by
  refine ⟨fun e x hx ↦ ?_⟩
  rw [← Graph.isLink_self_iff] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne e (h1.symm.trans h2)
  · exact hne e (h2.symm.trans h1)

private def mkEndsDiagramPhi4 {nv ne : ℕ} (hnePos : 0 < ne) (endA endB : Fin ne → Fin nv)
    (hne : ∀ e, endA e ≠ endB e) (hconn : (mkEndsGraphPhi4 endA endB).Connected) :
    ConcreteDiagram where
  nv := nv
  ne := ne
  graph := mkEndsGraphPhi4 endA endB
  vertexSet_eq := rfl
  edgeSet_eq := rfl
  loopless := mkEndsGraphPhi4_loopless endA endB hne
  connected := hconn
  ne_pos := hnePos

private theorem mkEndsDiagramPhi4_arity {nv ne : ℕ} {hnePos : 0 < ne}
    {endA endB : Fin ne → Fin nv} {hne : ∀ e, endA e ≠ endB e}
    {hconn : (mkEndsGraphPhi4 endA endB).Connected} (v : Fin nv) :
    (mkEndsDiagramPhi4 hnePos endA endB hne hconn).arity v =
      (Finset.univ.filter fun e : Fin ne ↦ endA e = v).card +
        (Finset.univ.filter fun e : Fin ne ↦ endB e = v).card := by
  classical
  let D := mkEndsDiagramPhi4 hnePos endA endB hne hconn
  let castE : Fin D.ne ≃ Fin ne := finCongr rfl
  let castV : Fin D.nv ≃ Fin nv := finCongr rfl
  change D.arity (castV.symm v) = _
  refine (ConcreteDiagram.arity_eq_card_incEdges D (castV.symm v)).trans ?_
  have hdisj : Disjoint (Finset.univ.filter fun e : Fin ne ↦ endA e = v)
      (Finset.univ.filter fun e : Fin ne ↦ endB e = v) :=
    Finset.disjoint_left.mpr fun e hA hB ↦
      hne e ((Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hB).2.symm)
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_bij (fun e _ ↦ castE e) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ castE.injective h) (fun e he ↦ ?_)
  · rw [ConcreteDiagram.mem_incEdges] at he
    obtain ⟨w, hw⟩ := he
    change (mkEndsGraphPhi4 endA endB).IsLink (castE e) v (castV w) at hw
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl ⟨Finset.mem_univ _, rfl⟩
    · exact Or.inr ⟨Finset.mem_univ _, rfl⟩
  · refine ⟨castE.symm e, (ConcreteDiagram.mem_incEdges D).mpr ?_, castE.apply_symm_apply e⟩
    change (mkEndsGraphPhi4 endA endB).Inc e v
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at he
    rcases he with ⟨_, hA⟩ | ⟨_, hB⟩
    · exact ⟨endB e, Or.inl ⟨hA.symm, rfl⟩⟩
    · exact ⟨endA e, Or.inr ⟨hB.symm, rfl⟩⟩

private def cycNext {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩

private theorem cycNext_ne {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : i ≠ cycNext hL i := by
  intro h
  have hv : i.1 = (i.1 + 1) % L := congrArg Fin.val h
  rcases lt_or_ge (i.1 + 1) L with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hEq : i.1 + 1 = L := by omega
    rw [hEq, Nat.mod_self] at hv; omega

private theorem cycNext_bijective {L : ℕ} (hL : 2 ≤ L) : Function.Bijective (cycNext hL) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, rfl⟩
  have hv : (a.1 + 1) % L = (b.1 + 1) % L := congrArg Fin.val hab
  apply Fin.ext
  rcases lt_or_ge (a.1 + 1) L with ha | ha <;> rcases lt_or_ge (b.1 + 1) L with hb | hb
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
  · have hb' : b.1 + 1 = L := by omega
    rw [Nat.mod_eq_of_lt ha, hb', Nat.mod_self] at hv; omega
  · have ha' : a.1 + 1 = L := by omega
    rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
  · omega

private theorem card_filter_eq_of_inj {L nv : ℕ} {f : Fin L → Fin nv} (hf : Function.Injective f)
    (v : Fin nv) :
    (Finset.univ.filter fun e : Fin L ↦ f e = v).card = if ∃ i, f i = v then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    have hEq : (Finset.univ.filter fun e : Fin L ↦ f e = f i) = {i} := by
      ext e; simp [hf.eq_iff]
    rw [hEq, Finset.card_singleton]
  · have hEq : (Finset.univ.filter fun e : Fin L ↦ f e = v) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; exact fun he ↦ h ⟨e, he⟩
    rw [hEq, Finset.card_empty]

private theorem cycle_reachable_zero {nv ne L : ℕ} (hL : 2 ≤ L)
    (endA endB : Fin ne → Fin nv) (f : Fin L → Fin nv)
    (hstep : ∀ i : Fin L, ∃ e : Fin ne,
      (mkEndsGraphPhi4 endA endB).IsLink e (f i) (f (cycNext hL i))) :
    ∀ i : Fin L, (mkEndsGraphPhi4 endA endB).Reachable (f ⟨0, by omega⟩) (f i) := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Graph.Reachable.refl (show f ⟨0, by omega⟩ ∈ _ from trivial)
  | succ k ih =>
    have hk' : k < L := by omega
    obtain ⟨e, he⟩ := hstep ⟨k, hk'⟩
    have hnext : cycNext hL ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [hnext] at he
    exact (ih hk').trans he.reachable

private def singleCycleDiagram {nv : ℕ} (h2 : 2 ≤ nv) : ConcreteDiagram :=
  let endA : Fin nv → Fin nv := id
  let endB : Fin nv → Fin nv := cycNext h2
  mkEndsDiagramPhi4 (by omega) endA endB (fun e ↦ cycNext_ne h2 e) <| by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨⟨0, by omega⟩, trivial⟩, fun u v _ _ ↦ ?_⟩
    have h0 := cycle_reachable_zero h2 endA endB id fun i ↦ ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    exact (h0 u).symm.trans (h0 v)

private theorem singleCycleDiagram_countingMapRaw {nv : ℕ} (h2 : 2 ≤ nv) :
    (singleCycleDiagram h2).countingMapRaw = Finsupp.single 2 nv := by
  have har : ∀ v : Fin nv, (singleCycleDiagram h2).arity v = 2 := by
    intro v
    dsimp only [singleCycleDiagram]
    rw [mkEndsDiagramPhi4_arity, card_filter_eq_of_inj Function.injective_id,
      card_filter_eq_of_inj (cycNext_bijective h2).injective]
    have h1 : ∃ i : Fin nv, id i = v := ⟨v, rfl⟩
    have h2' : ∃ i : Fin nv, cycNext h2 i = v := (cycNext_bijective h2).surjective v
    simp [h2']
  rw [ConcreteDiagram.countingMapRaw_def]
  change (∑ v : Fin nv, Finsupp.single ((singleCycleDiagram h2).arity v) 1) = _
  simp_rw [har]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  change nv • Finsupp.single 2 1 = Finsupp.single 2 nv
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

private def twoCycleDiagram {nv L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (f₁ : Fin L₁ → Fin nv) (f₂ : Fin L₂ → Fin nv)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (h0eq : f₁ ⟨0, by omega⟩ = f₂ ⟨0, by omega⟩)
    (hcover : ∀ v : Fin nv, (∃ i, f₁ i = v) ∨ (∃ j, f₂ j = v)) : ConcreteDiagram :=
  let endA : Fin (L₁ + L₂) → Fin nv := Fin.addCases f₁ f₂
  let endB : Fin (L₁ + L₂) → Fin nv := Fin.addCases (fun i ↦ f₁ (cycNext hL₁ i))
    (fun j ↦ f₂ (cycNext hL₂ j))
  mkEndsDiagramPhi4 (by omega) endA endB
    (fun e ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) e
      · simp only [endA, endB, Fin.addCases_left]
        exact fun h ↦ cycNext_ne hL₁ i (hf₁ h)
      · simp only [endA, endB, Fin.addCases_right]
        exact fun h ↦ cycNext_ne hL₂ j (hf₂ h))
    (by
      rw [Graph.connected_iff_forall_reachable]
      refine ⟨⟨f₁ ⟨0, by omega⟩, trivial⟩, fun u v _ _ ↦ ?_⟩
      have h1 := cycle_reachable_zero hL₁ endA endB f₁ fun i ↦
        ⟨Fin.castAdd L₂ i, Or.inl ⟨by simp [endA], by simp [endB]⟩⟩
      have h2 := cycle_reachable_zero hL₂ endA endB f₂ fun j ↦
        ⟨Fin.natAdd L₁ j, Or.inl ⟨by simp [endA], by simp [endB]⟩⟩
      have hall : ∀ w : Fin nv, (mkEndsGraphPhi4 endA endB).Reachable (f₁ ⟨0, by omega⟩) w := by
        intro w
        rcases hcover w with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact h1 i
        · rw [h0eq]; exact h2 j
      exact (hall u).symm.trans (hall v))

private theorem card_filter_fin_addCases_eq {nv L₁ L₂ : ℕ} (f₁ : Fin L₁ → Fin nv)
    (f₂ : Fin L₂ → Fin nv) (v : Fin nv) :
    (Finset.univ.filter fun e : Fin (L₁ + L₂) ↦ Fin.addCases f₁ f₂ e = v).card =
      (Finset.univ.filter fun i : Fin L₁ ↦ f₁ i = v).card +
        (Finset.univ.filter fun j : Fin L₂ ↦ f₂ j = v).card := by
  classical
  simp only [Finset.card_filter, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

private theorem twoCycleDiagram_arity {nv L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (f₁ : Fin L₁ → Fin nv) (f₂ : Fin L₂ → Fin nv)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (h0eq : f₁ ⟨0, by omega⟩ = f₂ ⟨0, by omega⟩)
    (hcover : ∀ v : Fin nv, (∃ i, f₁ i = v) ∨ (∃ j, f₂ j = v)) (v : Fin nv) :
    (twoCycleDiagram hL₁ hL₂ f₁ f₂ hf₁ hf₂ h0eq hcover).arity v =
      (if ∃ i, f₁ i = v then 2 else 0) + (if ∃ j, f₂ j = v then 2 else 0) := by
  classical
  dsimp only [twoCycleDiagram]
  rw [mkEndsDiagramPhi4_arity, card_filter_fin_addCases_eq, card_filter_fin_addCases_eq,
    card_filter_eq_of_inj hf₁, card_filter_eq_of_inj hf₂,
    card_filter_eq_of_inj (f := fun i ↦ f₁ (cycNext hL₁ i))
      (hf₁.comp (cycNext_bijective hL₁).injective),
    card_filter_eq_of_inj (f := fun j ↦ f₂ (cycNext hL₂ j))
      (hf₂.comp (cycNext_bijective hL₂).injective)]
  have heq1 : (∃ i, f₁ (cycNext hL₁ i) = v) ↔ ∃ i, f₁ i = v :=
    ⟨fun ⟨i, hi⟩ ↦ ⟨cycNext hL₁ i, hi⟩, fun ⟨i, hi⟩ ↦
      let ⟨j, hj⟩ := (cycNext_bijective hL₁).surjective i; ⟨j, by rw [hj, hi]⟩⟩
  have heq2 : (∃ j, f₂ (cycNext hL₂ j) = v) ↔ ∃ j, f₂ j = v :=
    ⟨fun ⟨j, hj⟩ ↦ ⟨cycNext hL₂ j, hj⟩, fun ⟨j, hj⟩ ↦
      let ⟨i, hi⟩ := (cycNext_bijective hL₂).surjective j; ⟨i, by rw [hi, hj]⟩⟩
  simp only [heq1, heq2]
  split_ifs <;> omega

private theorem isPopulated_z2PowZ4Pow (m r : ℕ) (h2 : 2 ≤ m + r) (hne : ¬(m = 1 ∧ r = 1)) :
    IsPopulatedMultiIndex (Finsupp.single 2 m + Finsupp.single 4 r) := by
  classical
  rw [isPopulatedMultiIndex_iff]
  rcases r with _ | r'
  · refine ⟨(singleCycleDiagram (by omega : 2 ≤ m)).toFeynmanDiagram, ?_⟩
    rw [countingMapRaw_mk, singleCycleDiagram_countingMapRaw]; simp
  · rcases r' with _ | r''
    · have hm2 : 2 ≤ m := by omega
      let f₁ : Fin 2 → Fin (m + 1) := fun i ↦ ⟨i.1, by omega⟩
      let f₂ : Fin m → Fin (m + 1) := fun i ↦
        if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩
      have hf₁ : Function.Injective f₁ := fun a b h ↦
        Fin.ext (by simpa [f₁] using congrArg Fin.val h)
      have hf₂ : Function.Injective f₂ := fun a b h ↦ by
        apply Fin.ext; dsimp [f₂] at h
        split_ifs at h with ha hb hb <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega
      have h0eq : f₁ ⟨0, by omega⟩ = f₂ ⟨0, by omega⟩ := Fin.ext rfl
      have hcover : ∀ v : Fin (m + 1), (∃ i, f₁ i = v) ∨ (∃ j, f₂ j = v) := fun v ↦ by
        rcases lt_or_ge v.1 2 with hv | hv
        · exact Or.inl ⟨⟨v.1, hv⟩, Fin.ext rfl⟩
        · refine Or.inr ⟨⟨v.1 - 1, by omega⟩, ?_⟩
          dsimp only [f₂]
          rw [ite_eq_right_iff.mpr (by intro h0; omega)]
          exact Fin.ext (by dsimp; omega)
      let G := twoCycleDiagram (by omega : 2 ≤ 2) hm2 f₁ f₂ hf₁ hf₂ h0eq hcover
      refine ⟨G.toFeynmanDiagram, ?_⟩
      rw [countingMapRaw_mk, ConcreteDiagram.countingMapRaw_def]
      have har : ∀ v : Fin (m + 1), G.arity v = if v.1 = 0 then 4 else 2 := fun v ↦ by
        rw [twoCycleDiagram_arity]
        have h1 : (∃ i, f₁ i = v) ↔ v.1 < 2 :=
          ⟨fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.2, fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩⟩
        have h2' : (∃ j, f₂ j = v) ↔ v.1 = 0 ∨ 2 ≤ v.1 := by
          constructor
          · rintro ⟨j, rfl⟩; dsimp [f₂]
            split_ifs with hj
            · left; simp
            · right; simp; omega
          · rintro (hv0 | hv2)
            · exact ⟨⟨0, by omega⟩, Fin.ext hv0.symm⟩
            · refine ⟨⟨v.1 - 1, by omega⟩, ?_⟩
              dsimp only [f₂]
              rw [ite_eq_right_iff.mpr (by intro h0; omega)]
              exact Fin.ext (by dsimp; omega)
        simp only [h1, h2']
        split_ifs <;> omega
      change (∑ v : Fin (m + 1), Finsupp.single (G.arity v) 1) = _
      simp_rw [har]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, Finsupp.smul_single, smul_eq_mul, mul_one, add_comm]
    · set r := r'' + 2
      have hr2 : 2 ≤ r := by omega
      let f₁ : Fin (m + r) → Fin (m + r) := id
      let f₂ : Fin r → Fin (m + r) := fun j ↦ ⟨j.1, by omega⟩
      have hf₁ : Function.Injective f₁ := Function.injective_id
      have hf₂ : Function.Injective f₂ := fun a b h ↦
        Fin.ext (by simpa [f₂] using congrArg Fin.val h)
      have h0eq : f₁ ⟨0, by omega⟩ = f₂ ⟨0, by omega⟩ := Fin.ext rfl
      have hcover : ∀ v : Fin (m + r), (∃ i, f₁ i = v) ∨ (∃ j, f₂ j = v) := fun v ↦
        Or.inl ⟨v, rfl⟩
      let G := twoCycleDiagram h2 hr2 f₁ f₂ hf₁ hf₂ h0eq hcover
      refine ⟨G.toFeynmanDiagram, ?_⟩
      rw [countingMapRaw_mk, ConcreteDiagram.countingMapRaw_def]
      have har : ∀ v : Fin (m + r), G.arity v = if v.1 < r then 4 else 2 := fun v ↦ by
        rw [twoCycleDiagram_arity]
        have h1 : ∃ i, f₁ i = v := ⟨v, rfl⟩
        have h2' : (∃ j, f₂ j = v) ↔ v.1 < r :=
          ⟨fun ⟨j, hj⟩ ↦ by rw [← hj]; exact j.2, fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩⟩
        simp only [h1, ↓reduceIte, h2']
        split_ifs <;> omega
      change (∑ v : Fin (m + r), Finsupp.single (G.arity v) 1) = _
      simp_rw [har]
      have hsumEq : (∑ v : Fin (m + r), Finsupp.single (if v.1 < r then 4 else 2) 1) =
          ∑ v : Fin (r + m), Finsupp.single (if v.1 < r then 4 else 2) 1 :=
        Fintype.sum_equiv (finCongr (Nat.add_comm m r)) _ _ (fun _ ↦ rfl)
      rw [hsumEq, Fin.sum_univ_add]
      have hL : (∑ i : Fin r, Finsupp.single (if (Fin.castAdd m i).1 < r then 4 else 2) 1) =
          Finsupp.single 4 r := by
        simp only [Fin.val_castAdd, Fin.is_lt, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, Finsupp.smul_single, smul_eq_mul, mul_one]
      have hR : (∑ j : Fin m, Finsupp.single (if (Fin.natAdd r j).1 < r then 4 else 2) 1) =
          Finsupp.single 2 m := by
        simp only [Fin.val_natAdd, show ∀ j : Fin m, ¬(r + j.1 < r) from fun j ↦ by omega,
          ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      rw [hL, hR, add_comm]

private theorem countingMapRaw_of_nv_two {G : ConcreteDiagram} (hnv : G.nv = 2) :
    G.countingMapRaw = Finsupp.single G.ne 2 := by
  have har : ∀ v : Fin G.nv, G.arity v = G.ne := fun v ↦ by
    rw [ConcreteDiagram.arity_eq_card_incEdges]
    have hEq : G.incEdges v = Finset.univ := by
      ext e
      simp only [ConcreteDiagram.mem_incEdges, Finset.mem_univ, iff_true]
      obtain ⟨a, b, hab, hlink⟩ := G.exists_isLink e
      have hpair : ({a, b} : Finset (Fin G.nv)) = Finset.univ := by
        refine Finset.eq_univ_of_card {a, b} ?_
        rw [Finset.card_pair hab, Fintype.card_fin, hnv]
      have hv : v ∈ ({a, b} : Finset (Fin G.nv)) := hpair ▸ Finset.mem_univ v
      rcases Finset.mem_insert.mp hv with rfl | hvb
      · exact hlink.inc_left
      · rw [Finset.mem_singleton.mp hvb]; exact hlink.inc_right
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  rw [ConcreteDiagram.countingMapRaw_def]
  simp_rw [har]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hnv, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-! ### 1. `\Phi^4_3` Insertion Rule and Populated Multi-Indices -/

public section

/-- The `\Phi^4_3` insertion rule `\mathcal{R} = \{2, 4\}`. -/
def phi43Rule : Finset ℕ := {2, 4}

/-- Unfolding lemma for `phi43Rule`. -/
theorem phi43Rule_def : phi43Rule = ({2, 4} : Finset ℕ) := by rfl

@[simp]
theorem mem_phi43Rule {k : ℕ} : k ∈ phi43Rule ↔ k = 2 ∨ k = 4 := by
  simp [phi43Rule]

@[simp]
theorem phi43Rule_sup_id : phi43Rule.sup id = 4 := by decide

/-- Zero does not belong to `phi43Rule`. -/
theorem zero_notMem_phi43Rule : 0 ∉ phi43Rule := by decide

/-- The populated multi-index `z_3^2` arising from the three-edge banana diagram. -/
noncomputable def phi43Z3Sq : MultiIndex :=
  countingMap fgIII

/-- Unfolding lemma for `phi43Z3Sq`. -/
theorem phi43Z3Sq_def : phi43Z3Sq = countingMap fgIII := by rfl

@[simp]
theorem phi43Z3Sq_val : phi43Z3Sq.1 = Finsupp.single 3 2 :=
  countingMap_fgIII

/-- The populated multi-index `z_2^2` arising from the two-edge banana diagram. -/
noncomputable def phi43Z2Sq : MultiIndex :=
  countingMap yII

/-- Unfolding lemma for `phi43Z2Sq`. -/
theorem phi43Z2Sq_def : phi43Z2Sq = countingMap yII := by rfl

@[simp]
theorem phi43Z2Sq_val : phi43Z2Sq.1 = Finsupp.single 2 2 := by
  rw [phi43Z2Sq_def, countingMap_val, yII_def, countingMapRaw_mk, concreteYII_def,
    concreteBanana_countingMapRaw]

/-- The populated multi-index `z_4^n` for every `n \ge 2`. -/
noncomputable def phi43Z4Pow (n : ℕ) (hn : 2 ≤ n) : MultiIndex :=
  ⟨Finsupp.single 4 n, by
    simpa using isPopulated_z2PowZ4Pow 0 n (by omega) (by omega)⟩

/-- Underlying raw multi-index of `phi43Z4Pow n hn`. -/
@[simp]
theorem phi43Z4Pow_val (n : ℕ) (hn : 2 ≤ n) :
    (phi43Z4Pow n hn).1 = Finsupp.single 4 n := by rfl

/-- The populated multi-index `z_2^m z_4^r` for every `m + r \ge 2` with `(m, r) \ne (1, 1)`. -/
noncomputable def phi43Z2PowZ4Pow (m r : ℕ) (h2 : 2 ≤ m + r) (hne : ¬(m = 1 ∧ r = 1)) :
    MultiIndex :=
  ⟨Finsupp.single 2 m + Finsupp.single 4 r, isPopulated_z2PowZ4Pow m r h2 hne⟩

/-- Underlying raw multi-index of `phi43Z2PowZ4Pow`. -/
@[simp]
theorem phi43Z2PowZ4Pow_val (m r : ℕ) (h2 : 2 ≤ m + r) (hne : ¬(m = 1 ∧ r = 1)) :
    (phi43Z2PowZ4Pow m r h2 hne).1 = Finsupp.single 2 m + Finsupp.single 4 r := by rfl

/-- `phi43Z2PowZ4Pow 0 n` equals `phi43Z4Pow n`. -/
theorem phi43Z2PowZ4Pow_zero_left (n : ℕ) (hn : 2 ≤ n) :
    phi43Z2PowZ4Pow 0 n (by omega) (by omega) = phi43Z4Pow n hn :=
  Subtype.ext (by simp)

/-- `phi43Z2PowZ4Pow 2 0` equals `phi43Z2Sq`. -/
theorem phi43Z2PowZ4Pow_two_zero :
    phi43Z2PowZ4Pow 2 0 (by omega) (by omega) = phi43Z2Sq :=
  Subtype.ext (by simp)

/-- Every populated multi-index of norm `2` has the form `z_k^2` for some `k \ge 1`. -/
theorem populated_of_multiNorm_two {β : MultiIndex} (h2 : multiNorm β.1 = 2) :
    ∃ k : ℕ, 0 < k ∧ β.1 = Finsupp.single k 2 := by
  obtain ⟨Γ, hΓ⟩ := (isPopulatedMultiIndex_iff _).mp β.2
  induction Γ using FeynmanDiagram.ind with
  | _ G =>
    have hnv : G.nv = 2 := by
      have h := multiNorm_countingMapRaw G.toFeynmanDiagram
      rw [hΓ, h2, FeynmanDiagram.numVertices_mk] at h
      exact h.symm
    refine ⟨G.ne, G.ne_pos, ?_⟩
    rw [← hΓ, countingMapRaw_mk, countingMapRaw_of_nv_two hnv]

/-- `z_2 z_4` is not populated: in any 2-vertex loopless multigraph, both vertices share the same
arity. -/
theorem not_isPopulated_z2_z4 :
    ¬ IsPopulatedMultiIndex (Finsupp.single 2 1 + Finsupp.single 4 1) := by
  intro hpop
  let β : MultiIndex := ⟨Finsupp.single 2 1 + Finsupp.single 4 1, hpop⟩
  obtain ⟨k, _, hk⟩ := populated_of_multiNorm_two (β := β) (by simp [β])
  have h2 : (Finsupp.single 2 1 + Finsupp.single 4 1 : RawMultiIndex) 2 =
      (Finsupp.single k 2 : RawMultiIndex) 2 :=
    congrArg (fun f : RawMultiIndex ↦ f 2) hk
  simp only [Finsupp.add_apply, Finsupp.single_apply] at h2
  split_ifs at h2 <;> omega

/-! ### 2. Classification of `\Phi^4_3` Negative-Degree Multi-Indices and Rule Closure -/

/-- Exact `\Phi^4_3` degree of `z_3^2`. -/
theorem multiDeg_phi43_z3Sq : multiDeg 3 (-1) phi43Z3Sq = 0 := by
  rw [multiDeg_def, phi43Z3Sq_val, multiEdgeSum_single, multiNorm_single]; norm_num

/-- Exact `\Phi^4_3` degree of `z_4^n` for `n \ge 2`. -/
theorem multiDeg_phi43_z4Pow (n : ℕ) (hn : 2 ≤ n) :
    multiDeg 3 (-1) (phi43Z4Pow n hn) = (n : ℝ) - 3 := by
  rw [multiDeg_def, phi43Z4Pow_val, multiEdgeSum_single, multiNorm_single,
    Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast; ring

/-- `z_3^2` has nonpositive `\Phi^4_3` degree. -/
theorem isNegDeg_phi43_z3Sq : IsNegDegMultiIndex 3 (-1) phi43Z3Sq := by
  rw [isNegDegMultiIndex_iff, multiDeg_phi43_z3Sq]

/-- `z_4^2` has negative `\Phi^4_3` degree. -/
theorem isNegDeg_phi43_z4Pow2 : IsNegDegMultiIndex 3 (-1) (phi43Z4Pow 2 (by omega)) := by
  rw [isNegDegMultiIndex_iff, multiDeg_phi43_z4Pow]; norm_num

/-- `z_4^3` has nonpositive `\Phi^4_3` degree. -/
theorem isNegDeg_phi43_z4Pow3 : IsNegDegMultiIndex 3 (-1) (phi43Z4Pow 3 (by omega)) := by
  rw [isNegDegMultiIndex_iff, multiDeg_phi43_z4Pow]; norm_num

/-- `z_4^n` has strictly positive `\Phi^4_3` degree for `n \ge 4`. -/
theorem not_isNegDeg_phi43_z4Pow_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsNegDegMultiIndex 3 (-1) (phi43Z4Pow n (by omega)) := by
  rw [isNegDegMultiIndex_iff, multiDeg_phi43_z4Pow, not_le]
  have : (4 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Integer characterization of `\Phi^4_3` negative degree:
`6(|z^\delta| - 1) \le \sum k \delta(k)`. -/
theorem isNegDeg_phi43_iff_edgeSum (δ : MultiIndex) :
    IsNegDegMultiIndex 3 (-1) δ ↔ 6 * (multiNorm δ.1 - 1) ≤ multiEdgeSum δ.1 := by
  rw [isNegDegMultiIndex_iff, multiDeg_def]
  constructor
  · intro h
    have hR : ((6 * (multiNorm δ.1 - 1) : ℕ) : ℝ) ≤ (multiEdgeSum δ.1 : ℝ) := by
      push_cast; linarith
    exact_mod_cast hR
  · intro h
    have hR : ((6 * (multiNorm δ.1 - 1) : ℕ) : ℝ) ≤ (multiEdgeSum δ.1 : ℝ) := by
      exact_mod_cast h
    push_cast at hR
    linarith

/-- Complete classification of `\Phi^4_3` negative-degree multi-indices with arities `\le 4`:
`z^\delta \in \mathbf{M}_-` iff `z^\delta \in \{z_3^2, z_4^2, z_4^3\}`. -/
theorem isNegDeg_phi43_of_le_four {δ : MultiIndex} (hle : ∀ k ∈ δ.1.support, k ≤ 4) :
    IsNegDegMultiIndex 3 (-1) δ ↔
      δ = phi43Z3Sq ∨ δ = phi43Z4Pow 2 (by omega) ∨ δ = phi43Z4Pow 3 (by omega) := by
  constructor
  · intro hneg
    have hE_ge := (isNegDeg_phi43_iff_edgeSum δ).mp hneg
    have hE_le : multiEdgeSum δ.1 ≤ 4 * multiNorm δ.1 := by
      rw [multiEdgeSum_def, multiNorm_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_right _ (hle k hk)
    have hN2 := δ.two_le_multiNorm
    have hN3 : multiNorm δ.1 ≤ 3 := by omega
    have hNcases : multiNorm δ.1 = 2 ∨ multiNorm δ.1 = 3 := by omega
    rcases hNcases with hN2' | hN3'
    · obtain ⟨k, _, hk⟩ := populated_of_multiNorm_two hN2'
      rw [hk, multiEdgeSum_single, multiNorm_single] at hE_ge hE_le
      have hk_cases : k = 3 ∨ k = 4 := by omega
      rcases hk_cases with rfl | rfl
      · exact Or.inl (Subtype.ext (hk.trans phi43Z3Sq_val.symm))
      · exact Or.inr (Or.inl (Subtype.ext hk))
    · have hE12 : multiEdgeSum δ.1 = 12 := by omega
      have hall4 : ∀ k ∈ δ.1.support, k = 4 := fun k hk ↦ by
        by_contra hk4
        have hlt : k < 4 := Nat.lt_of_le_of_ne (hle k hk) hk4
        have hpos : 0 < δ.1 k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
        have hstrict : multiEdgeSum δ.1 < 4 * multiNorm δ.1 := by
          rw [multiEdgeSum_def, multiNorm_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
          exact Finset.sum_lt_sum (fun j hj ↦ Nat.mul_le_mul_right _ (hle j hj))
            ⟨k, hk, Nat.mul_lt_mul_of_pos_right hlt hpos⟩
        omega
      have hsupp : δ.1.support ⊆ {4} := fun k hk ↦ Finset.mem_singleton.mpr (hall4 k hk)
      have h4eq : δ.1 4 = 3 := by
        have hsum : multiNorm δ.1 = δ.1 4 := by
          rw [multiNorm_def, Finsupp.sum,
            Finset.sum_subset hsupp (fun k _ hk ↦ Finsupp.notMem_support_iff.mp hk),
            Finset.sum_singleton]
        omega
      refine Or.inr (Or.inr (Subtype.ext ?_))
      ext k
      by_cases hk : k = 4
      · subst hk; simp [h4eq]
      · simp only [phi43Z4Pow_val, Finsupp.single_apply, Ne.symm hk, ↓reduceIte]
        by_contra hne
        exact hk (hall4 k (Finsupp.mem_support_iff.mpr hne))
  · rintro (rfl | rfl | rfl)
    · exact isNegDeg_phi43_z3Sq
    · exact isNegDeg_phi43_z4Pow2
    · exact isNegDeg_phi43_z4Pow3

/-- Under `\Phi^4_3` with rule `\{2, 4\}`, there are no negative-degree multi-indices in
`negDegMultiIndexOfSizeForRule` of norm `n > 3`. -/
theorem negDegMultiIndexOfSizeForRule_phi43_gt_three {n : ℕ} (hn : 3 < n) :
    negDegMultiIndexOfSizeForRule 3 (-1) phi43Rule n = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun δ hδ ↦ ?_
  obtain ⟨hdeg, hnorm, hedge⟩ := mem_negDegMultiIndexOfSizeForRule.mp hδ
  rw [phi43Rule_sup_id] at hedge
  have hge := (isNegDeg_phi43_iff_edgeSum δ).mp hdeg
  omega

/-- Exact size-`2` negative-degree multi-indices for `\Phi^4_3`: `\{z_3^2, z_4^2\}`. -/
theorem negDegMultiIndexOfSizeForRule_phi43_two :
    negDegMultiIndexOfSizeForRule 3 (-1) phi43Rule 2 =
      {phi43Z3Sq, phi43Z4Pow 2 (by omega)} := by
  ext δ
  simp only [mem_negDegMultiIndexOfSizeForRule, phi43Rule_sup_id, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hdeg, hnorm, hedge⟩
    obtain ⟨k, _, hk⟩ := populated_of_multiNorm_two hnorm
    have hle : ∀ j ∈ δ.1.support, j ≤ 4 := fun j hj ↦ by
      rw [hk, Finsupp.support_single k (by omega), Finset.mem_singleton] at hj
      subst hj
      rw [hk, multiEdgeSum_single] at hedge
      omega
    rcases (isNegDeg_phi43_of_le_four hle).mp hdeg with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at hnorm
  · rintro (rfl | rfl)
    · refine ⟨isNegDeg_phi43_z3Sq, by simp, by simp [multiEdgeSum_single]⟩
    · refine ⟨isNegDeg_phi43_z4Pow2, by simp, by simp [multiEdgeSum_single]⟩

/-- Filtering size-`3` `\Phi^4_3` negative-degree multi-indices to arities `\le 4` yields
`\{z_4^3\}`. -/
theorem negDegMultiIndexOfSizeForRule_phi43_three_filter :
    (negDegMultiIndexOfSizeForRule 3 (-1) phi43Rule 3).filter
        (fun δ ↦ ∀ k ∈ δ.1.support, k ≤ 4) =
      {phi43Z4Pow 3 (by omega)} := by
  ext δ
  simp only [Finset.mem_filter, mem_negDegMultiIndexOfSizeForRule, phi43Rule_sup_id,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hdeg, hnorm, _⟩, hle⟩
    rcases (isNegDeg_phi43_of_le_four hle).mp hdeg with rfl | rfl | rfl
    · simp at hnorm
    · simp at hnorm
    · rfl
  · rintro rfl
    refine ⟨⟨isNegDeg_phi43_z4Pow3, by simp, by simp [multiEdgeSum_single]⟩, fun k hk ↦ ?_⟩
    rw [phi43Z4Pow_val, Finsupp.support_single 4 (by omega), Finset.mem_singleton] at hk
    omega

/-- `derivD` never lowers the maximum arity of a monomial. -/
theorem le_of_mem_support_derivD_iterate {δ γ : RawMultiIndex} {L B : ℕ}
    (hγ : γ ∈ (derivD^[L] (MvPolynomial.monomial δ 1)).support)
    (hB : ∀ j ∈ γ.support, j ≤ B) : ∀ j ∈ δ.support, j ≤ B := by
  classical
  induction L generalizing γ with
  | zero =>
    rw [Function.iterate_zero_apply] at hγ
    have hne := MvPolynomial.mem_support_iff.mp hγ
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hEq
    · subst hEq; exact hB
    · exact absurd rfl hne
  | succ L ih =>
    rw [Function.iterate_succ_apply'] at hγ
    set p := derivD^[L] (MvPolynomial.monomial δ 1)
    have hne := MvPolynomial.mem_support_iff.mp hγ
    rw [p.as_sum, map_sum, MvPolynomial.coeff_sum] at hne
    obtain ⟨μ, hμ, hμne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [derivD_monomial, MvPolynomial.coeff_sum] at hμne
    obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμne
    rw [MvPolynomial.coeff_monomial] at hkne
    split_ifs at hkne with hEq
    · subst hEq
      refine ih hμ fun j hj ↦ ?_
      have hk1 : k + 1 ≤ B := hB (k + 1) (Finsupp.mem_support_iff.mpr (by simp))
      by_cases hjk : j = k
      · omega
      · refine hB j (Finsupp.mem_support_iff.mpr ?_)
        have hpos : μ j ≠ 0 := Finsupp.mem_support_iff.mp hj
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hjk,
          ↓reduceIte, tsub_zero]
        omega
    · exact absurd rfl hkne

/-- Action of `derivD` on `z_3^2`. -/
theorem derivD_z3Sq_one :
    derivD (MvPolynomial.monomial (Finsupp.single 3 2) (1 : ℝ)) =
      MvPolynomial.monomial (Finsupp.single 3 1 + Finsupp.single 4 1) 2 := by
  rw [derivD_monomial, Finsupp.support_single 3 (by omega), Finset.sum_singleton,
    Finsupp.single_eq_same]
  have hsub : Finsupp.single 3 2 - Finsupp.single 3 1 = Finsupp.single 3 1 := by
    ext k; by_cases h3 : k = 3 <;> simp [h3]
  rw [hsub]; norm_num

/-- Action of `derivD^[2]` on `z_3^2`. -/
theorem derivD_z3Sq_two :
    derivD^[2] (MvPolynomial.monomial (Finsupp.single 3 2) (1 : ℝ)) =
      MvPolynomial.monomial (Finsupp.single 4 2) 2 +
        MvPolynomial.monomial (Finsupp.single 3 1 + Finsupp.single 5 1) 2 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, derivD_z3Sq_one, derivD_monomial]
  have hsupp : (Finsupp.single 3 1 + Finsupp.single 4 1).support = {3, 4} := by
    ext k; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases h3 : k = 3 <;> by_cases h4 : k = 4 <;> simp [h3, h4, Ne.symm]
  rw [hsupp, Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
  have h1 : Finsupp.single 3 1 + Finsupp.single 4 1 - Finsupp.single 3 1 + Finsupp.single 4 1 =
      Finsupp.single 4 2 := by
    ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases h3 : k = 3 <;> by_cases h4 : k = 4 <;> simp [h3, h4, Ne.symm]
  have h2 : Finsupp.single 3 1 + Finsupp.single 4 1 - Finsupp.single 4 1 + Finsupp.single 5 1 =
      Finsupp.single 3 1 + Finsupp.single 5 1 := by
    ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases h3 : k = 3 <;> by_cases h4 : k = 4 <;> by_cases h5 : k = 5 <;>
      simp [h3, h4, h5, Ne.symm]
  simp only [h1, h2, Finsupp.add_apply, Finsupp.single_apply]
  norm_num

private theorem derivD_negDeg_phi43_forced {δ : MultiIndex} (hneg : IsNegDegMultiIndex 3 (-1) δ)
    {k : ℕ} (hk : 0 < k) {γ : RawMultiIndex}
    (hγ : γ ∈ (derivD^[k] (MvPolynomial.monomial δ.1 1)).support)
    (hR : IsRuleMultiIndex (phi43Rule : Set ℕ) γ) :
    δ = phi43Z3Sq ∧ k = 2 ∧ γ = Finsupp.single 4 2 := by
  have hγle : ∀ j ∈ γ.support, j ≤ 4 := fun j hj ↦ by
    rcases mem_phi43Rule.mp ((isRuleMultiIndex_iff _ _).mp hR j hj) with rfl | rfl <;> omega
  have hδle := le_of_mem_support_derivD_iterate hγ hγle
  obtain ⟨hN, hE⟩ := derivD_iterate_support_norm_edgeSum hγ
  have hγE_le : multiEdgeSum γ ≤ 4 * multiNorm γ := by
    have := multiEdgeSum_le_of_support_subset (isRuleMultiIndex_coe_finset_iff.mp hR)
    rw [phi43Rule_sup_id, mul_comm] at this; exact this
  rcases (isNegDeg_phi43_of_le_four hδle).mp hneg with rfl | rfl | rfl
  · simp only [phi43Z3Sq_val, multiNorm_single, multiEdgeSum_single] at hN hE
    have hk2 : k ≤ 2 := by omega
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · rw [phi43Z3Sq_val, Function.iterate_one, derivD_z3Sq_one] at hγ
      have hne := MvPolynomial.mem_support_iff.mp hγ
      rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with hEq
      · subst hEq
        have h3 : (3 : ℕ) ∈ (Finsupp.single 3 1 + Finsupp.single 4 1).support :=
          Finsupp.mem_support_iff.mpr (by simp)
        have := mem_phi43Rule.mp ((isRuleMultiIndex_iff _ _).mp hR 3 h3)
        omega
      · exact absurd rfl hne
    · rw [phi43Z3Sq_val, derivD_z3Sq_two] at hγ
      have hne := MvPolynomial.mem_support_iff.mp hγ
      change ((MvPolynomial.monomial (Finsupp.single 4 2) (2 : ℝ) +
        MvPolynomial.monomial (Finsupp.single 3 1 + Finsupp.single 5 1) 2).coeff γ) ≠ 0 at hne
      rw [show ∀ (p q : MvPolynomial ℕ ℝ) m, (p + q).coeff m = p.coeff m + q.coeff m from
          fun p q m ↦ DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hne
      by_cases hEq : Finsupp.single 4 2 = γ
      · exact ⟨rfl, rfl, hEq.symm⟩
      · by_cases hEq2 : Finsupp.single 3 1 + Finsupp.single 5 1 = γ
        · subst hEq2
          have h3 : (3 : ℕ) ∈ (Finsupp.single 3 1 + Finsupp.single 5 1).support :=
            Finsupp.mem_support_iff.mpr (by simp)
          have := mem_phi43Rule.mp ((isRuleMultiIndex_iff _ _).mp hR 3 h3)
          omega
        · simp [hEq, hEq2] at hne
  · simp only [phi43Z4Pow_val, multiNorm_single, multiEdgeSum_single] at hN hE; omega
  · simp only [phi43Z4Pow_val, multiNorm_single, multiEdgeSum_single] at hN hE; omega

private theorem pderivList_monomial_support_eq {ks : List ℕ} {α γ : RawMultiIndex}
    (hγ : γ ∈ (pderivList ks (MvPolynomial.monomial α (1 : ℝ))).support) :
    γ + (ks.map fun k ↦ Finsupp.single k 1).sum = α := by
  suffices h : ∀ (ks : List ℕ) (α : RawMultiIndex) (c : ℝ) (γ : RawMultiIndex),
      γ ∈ (pderivList ks (MvPolynomial.monomial α c)).support →
        γ + (ks.map fun k ↦ Finsupp.single k 1).sum = α from h ks α 1 γ hγ
  intro ks
  induction ks with
  | nil =>
    intro α c γ hγ
    have hne := MvPolynomial.mem_support_iff.mp hγ
    rw [pderivList_nil, MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hEq
    · subst hEq; simp
    · exact absurd rfl hne
  | cons k ks ih =>
    intro α c γ hγ
    rw [pderivList_cons, MvPolynomial.pderiv_monomial] at hγ
    by_cases hk : α k = 0
    · rw [hk, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero] at hγ
      have h0 : ∀ l : List ℕ, pderivList l (0 : MvPolynomial ℕ ℝ) = 0 := fun l ↦ by
        induction l with
        | nil => simp [pderivList_nil]
        | cons _ _ ihl => simp [pderivList_cons, ihl]
      rw [h0] at hγ; simp at hγ
    · have hih := ih (α - Finsupp.single k 1) (c * (α k : ℝ)) γ hγ
      have hle : Finsupp.single k 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hk)
      simp only [List.map_cons, List.sum_cons]
      rw [add_left_comm, add_comm (Finsupp.single k 1), hih, tsub_add_cancel_of_le hle]

/-- Structural characterization of `simInsertMRaw` landing in a `\Phi^4_3` rule multi-index. -/
private theorem phi43_simInsert_forced {M : MultiIndexForest} (hM : IsNegDegMultiForest 3 (-1) M)
    {α β : MultiIndex} (hβR : IsRuleMultiIndex (phi43Rule : Set ℕ) β.1)
    (hsupp : β.1 ∈ (simInsertMRaw M α.1).support) :
    M = Finsupp.single phi43Z3Sq (forestCard M) ∧
      ∃ d0 : RawMultiIndex,
        d0 + Finsupp.single 4 (2 * forestCard M) = β.1 ∧
        d0 + Finsupp.single 2 (forestCard M) = α.1 ∧
        IsRuleMultiIndex (phi43Rule : Set ℕ) α.1 := by
  classical
  obtain ⟨L, hL⟩ := Quot.exists_rep (forestToMultiset M)
  have hL' : (L : Multiset MultiIndex) = forestToMultiset M := hL
  have hne := MvPolynomial.mem_support_iff.mp hsupp
  rw [simInsertMRaw_eq_sum_fin hL', MvPolynomial.coeff_sum] at hne
  obtain ⟨k, hk_mem, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  let g : Option (Fin L.length) → MvPolynomial ℕ ℝ := fun o ↦
    match o with
    | none => pderivList (List.ofFn k) (MvPolynomial.monomial α.1 1)
    | some i => derivD^[k i] (MvPolynomial.monomial (L.get i).1 1)
  have hprod : (∏ i : Fin L.length, derivD^[k i] (MvPolynomial.monomial (L.get i).1 1)) *
      pderivList (List.ofFn k) (MvPolynomial.monomial α.1 1) =
        ∏ o : Option (Fin L.length), g o := by
    rw [Fintype.prod_option, mul_comm]
  rw [hprod, coeff_prod_eq_sum_piAntidiag] at hkne
  obtain ⟨d, hd_mem, hdne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hkne
  have hd_sum : d none + ∑ i : Fin L.length, d (some i) = β.1 := by
    have := (Finset.mem_piAntidiag.mp hd_mem).1
    rwa [Fintype.sum_option] at this
  have hd_ne_each : ∀ o : Option (Fin L.length), (g o).coeff (d o) ≠ 0 := fun o h0 ↦
    hdne (Finset.prod_eq_zero (Finset.mem_univ o) h0)
  have hd0_le : d none ≤ β.1 := by
    rw [← hd_sum]; exact le_self_add
  have hd0_R : IsRuleMultiIndex (phi43Rule : Set ℕ) (d none) := isRuleMultiIndex_mono hd0_le hβR
  have hMdeg := ((isNegDegMultiForest_iff 3 (-1) M).mp hM).2
  have hL_in_M : ∀ i : Fin L.length, L.get i ∈ M.support := fun i ↦ by
    have hmem : L.get i ∈ forestToMultiset M := by rw [← hL']; exact List.get_mem L i
    rw [forestToMultiset_def, Finsupp.sum] at hmem
    rw [Multiset.mem_sum] at hmem
    obtain ⟨δ, hδ, hrep⟩ := hmem
    rwa [Multiset.eq_of_mem_replicate hrep]
  have hforced : ∀ i : Fin L.length,
      L.get i = phi43Z3Sq ∧ k i = 2 ∧ d (some i) = Finsupp.single 4 2 := fun i ↦ by
    have hki_pos : 0 < k i := by
      have hki_supp : k i ∈ α.1.support := Fintype.mem_piFinset.mp hk_mem i
      have h0 := α.apply_zero
      by_contra h
      have hki0 : k i = 0 := by omega
      rw [hki0] at hki_supp
      exact Finsupp.mem_support_iff.mp hki_supp h0
    have hdi_le : d (some i) ≤ β.1 := by
      rw [← hd_sum]
      exact le_trans (Finset.single_le_sum (f := fun j ↦ d (some j))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)) le_add_self
    exact derivD_negDeg_phi43_forced (hMdeg (L.get i) (hL_in_M i)) hki_pos
      (MvPolynomial.mem_support_iff.mpr (hd_ne_each (some i)))
      (isRuleMultiIndex_mono hdi_le hβR)
  have hLlen : L.length = forestCard M := by
    have hcount : (forestToMultiset M).card = forestCard M := by
      rw [forestToMultiset_def, forestCard_def, Finsupp.sum, Finsupp.sum, Multiset.card_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Multiset.card_replicate _ _
    rw [← hcount, ← hL', Multiset.coe_card]
  have hMeq : M = Finsupp.single phi43Z3Sq (forestCard M) := by
    have hsuppM : ∀ δ ∈ M.support, δ = phi43Z3Sq := fun δ hδ ↦ by
      have hmem : δ ∈ forestToMultiset M := by
        rw [forestToMultiset_def, Finsupp.sum, Multiset.mem_sum]
        exact ⟨δ, hδ, Multiset.mem_replicate.mpr ⟨Finsupp.mem_support_iff.mp hδ, rfl⟩⟩
      rw [← hL', Multiset.mem_coe] at hmem
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
      exact hi.symm.trans (hforced i).1
    ext δ
    by_cases hδ : δ = phi43Z3Sq
    · subst hδ
      have hsub : M.support ⊆ {phi43Z3Sq} := fun γ hγ ↦ Finset.mem_singleton.mpr (hsuppM γ hγ)
      have hcard : forestCard M = M phi43Z3Sq := by
        rw [forestCard_def, Finsupp.sum,
          Finset.sum_subset hsub (fun γ _ hγ ↦ Finsupp.notMem_support_iff.mp hγ),
          Finset.sum_singleton]
      simp [hcard]
    · simp only [Finsupp.single_apply, Ne.symm hδ, ↓reduceIte]
      by_contra hne0
      exact hδ (hsuppM δ (Finsupp.mem_support_iff.mpr hne0))
  have hpd := pderivList_monomial_support_eq (MvPolynomial.mem_support_iff.mpr (hd_ne_each none))
  have hsum_k : ((List.ofFn k).map fun j ↦ Finsupp.single j 1).sum =
      Finsupp.single 2 (forestCard M) := by
    have hofFn : List.ofFn k = List.replicate L.length 2 := by
      refine List.ext_get (by simp) fun i h1 h2 ↦ ?_
      simp [(hforced ⟨i, by simpa using h1⟩).2.1]
    rw [hofFn, List.map_replicate, List.sum_replicate, Finsupp.smul_single,
      smul_eq_mul, mul_one, hLlen]
  have hsum_d : ∑ i : Fin L.length, d (some i) = Finsupp.single 4 (2 * forestCard M) := by
    have heach : ∀ i : Fin L.length, d (some i) = Finsupp.single 4 2 := fun i ↦ (hforced i).2.2
    simp_rw [heach]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single, smul_eq_mul,
      hLlen, mul_comm]
  rw [hsum_d] at hd_sum
  rw [hsum_k] at hpd
  refine ⟨hMeq, d none, hd_sum, hpd, ?_⟩
  rw [← hpd, isRuleMultiIndex_add_iff]
  exact ⟨hd0_R, (isRuleMultiIndex_single_iff _ _ _).mpr (Or.inr (by simp))⟩

/-- Closure of the `\Phi^4_3` insertion rule `\{2, 4\}` under `\Delta_\mathbf{M}` extraction
(discharging the rule-closure hypothesis of `prop_exponential_diagram`). -/
theorem phi43_rule_closed :
    ∀ β : MultiIndex, IsRuleMultiIndex (phi43Rule : Set ℕ) β.1 →
      ∀ p ∈ deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest 3 (-1) M) β,
        IsRuleMultiIndex (phi43Rule : Set ℕ) p.2.1 := by
  intro β hβ p hp
  rw [mem_deltaMSupportWhere] at hp
  exact (phi43_simInsert_forced hp.2.1 hβ
    (mem_support_simInsertMRaw_of_extractCoeffM_ne_zero hp.2.2)).2.choose_spec.2.2

/-! ### 3. Explicit `\Delta_\mathbf{M}`, Twisted Antipode, and `\hat{M}_\mathbf{M}` on `z_4^n` -/

/-- `deltaM 3 (-1) z_3^2 = 0`. -/
theorem deltaM_phi43_z3Sq : deltaM 3 (-1) phi43Z3Sq = 0 := by
  rw [deltaM_def, deltaMWhere_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlt := (multiNorm_lt_of_mem_support_simInsertMRaw (mem_deltaMSupportWhere.mp hp).1
    (mem_support_simInsertMRaw_of_extractCoeffM_ne_zero (mem_deltaMSupportWhere.mp hp).2.2)).1
  have h2 := p.2.two_le_multiNorm
  simp at hlt; omega

/-- `deltaM 3 (-1) z_4^2 = 0`. -/
theorem deltaM_phi43_z4Pow2 : deltaM 3 (-1) (phi43Z4Pow 2 (by omega)) = 0 := by
  rw [deltaM_def, deltaMWhere_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlt := (multiNorm_lt_of_mem_support_simInsertMRaw (mem_deltaMSupportWhere.mp hp).1
    (mem_support_simInsertMRaw_of_extractCoeffM_ne_zero (mem_deltaMSupportWhere.mp hp).2.2)).1
  have h2 := p.2.two_le_multiNorm
  simp at hlt; omega

/-- `deltaM 3 (-1) z_4^3 = 0`, since extracting `z_3^2` from `z_4^3` leaves the non-populated
monomial `z_2 z_4`. -/
theorem deltaM_phi43_z4Pow3 : deltaM 3 (-1) (phi43Z4Pow 3 (by omega)) = 0 := by
  rw [deltaM_def, deltaMWhere_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp' := mem_deltaMSupportWhere.mp hp
  have hβR : IsRuleMultiIndex (phi43Rule : Set ℕ) (phi43Z4Pow 3 (by omega)).1 :=
    (isRuleMultiIndex_single_iff _ _ _).mpr (Or.inr (by simp))
  obtain ⟨_, d0, hd0β, hd0α, _⟩ := phi43_simInsert_forced hp'.2.1 hβR
    (mem_support_simInsertMRaw_of_extractCoeffM_ne_zero hp'.2.2)
  have hpos : 0 < forestCard p.1 :=
    Nat.pos_iff_ne_zero.mpr (mt (forestCard_eq_zero_iff p.1).mp hp'.1)
  have hd0_4 : d0 4 + 2 * forestCard p.1 = 3 := by
    have := congrArg (fun f : RawMultiIndex ↦ f 4) hd0β
    simpa using this
  have hcard1 : forestCard p.1 = 1 := by omega
  have hd0_eq : d0 = Finsupp.single 4 1 := by
    ext j
    have hj := congrArg (fun f : RawMultiIndex ↦ f j) hd0β
    simp only [Finsupp.add_apply, phi43Z4Pow_val, Finsupp.single_apply] at hj ⊢
    split_ifs at hj ⊢ with h4 <;> omega
  rw [hd0_eq, hcard1, add_comm] at hd0α
  exact absurd (hd0α ▸ p.2.2) not_isPopulated_z2_z4

private theorem pderivList_replicate_two (m r : ℕ) :
    pderivList (List.replicate m 2)
        (MvPolynomial.monomial (Finsupp.single 2 m + Finsupp.single 4 r) (1 : ℝ)) =
      (m.factorial : ℝ) • MvPolynomial.monomial (Finsupp.single 4 r) 1 := by
  induction m with
  | zero => simp [pderivList_nil]
  | succ m ih =>
    rw [List.replicate_succ, pderivList_cons, MvPolynomial.pderiv_monomial]
    have hsub : Finsupp.single 2 (m + 1) + Finsupp.single 4 r - Finsupp.single 2 1 =
        Finsupp.single 2 m + Finsupp.single 4 r := by
      ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases h2 : k = 2 <;> by_cases h4 : k = 4 <;> simp [h2, h4, Ne.symm]
    have hval : (Finsupp.single 2 (m + 1) + Finsupp.single 4 r : RawMultiIndex) 2 = m + 1 := by
      simp
    have hsm : MvPolynomial.monomial (Finsupp.single 2 m + Finsupp.single 4 r)
          (1 * ((m + 1 : ℕ) : ℝ)) =
        ((m + 1 : ℕ) : ℝ) •
          MvPolynomial.monomial (Finsupp.single 2 m + Finsupp.single 4 r) (1 : ℝ) := by
      simp [MvPolynomial.smul_monomial]
    have hlin : ∀ (l : List ℕ) (c : ℝ) (p : MvPolynomial ℕ ℝ),
        pderivList l (c • p) = c • pderivList l p := fun l ↦ by
      induction l with
      | nil => intro _ _; simp [pderivList_nil]
      | cons _ _ ihl => intro c p; simp [pderivList_cons, ihl]
    rw [hsub, hval, hsm, hlin, ih, smul_smul, Nat.factorial_succ, Nat.cast_mul]

private theorem coeff_simInsertMRaw_phi43_z4Pow {n m : ℕ} (hn : 4 ≤ n)
    (hm : m ∈ Finset.Icc 1 (n / 2)) :
    (simInsertMRaw (Finsupp.single phi43Z3Sq m)
        (phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega)).1).coeff (Finsupp.single 4 n) =
      (2 : ℝ) ^ m * (m.factorial : ℝ) := by
  classical
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm2 : 2 * m ≤ n := by have := (Finset.mem_Icc.mp hm).2; omega
  set α := phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega)
  let L : List MultiIndex := List.replicate m phi43Z3Sq
  have hL : (L : Multiset MultiIndex) = forestToMultiset (Finsupp.single phi43Z3Sq m) := by
    rw [forestToMultiset_def, Finsupp.sum_single_index (by simp)]
    rfl
  rw [simInsertMRaw_eq_sum_fin hL, MvPolynomial.coeff_sum]
  have hlen : L.length = m := List.length_replicate
  have h2mem : (2 : ℕ) ∈ α.1.support :=
    Finsupp.mem_support_iff.mpr (by simp [α]; omega)
  have hconst_mem : (fun _ : Fin L.length ↦ (2 : ℕ)) ∈
      Fintype.piFinset (fun _ : Fin L.length ↦ α.1.support) :=
    Fintype.mem_piFinset.mpr fun _ ↦ h2mem
  rw [Finset.sum_eq_single (fun _ : Fin L.length ↦ (2 : ℕ)) ?_ (fun h ↦ absurd hconst_mem h)]
  · have hget : ∀ i : Fin L.length, (L.get i).1 = Finsupp.single 3 2 := fun i ↦ by
      have : L.get i = phi43Z3Sq := by simp [L]
      rw [this, phi43Z3Sq_val]
    have hofFn : List.ofFn (fun _ : Fin L.length ↦ (2 : ℕ)) = List.replicate m 2 := by
      rw [← hlen]; exact List.ofFn_const L.length 2
    simp_rw [hget]
    rw [hofFn, show α.1 = Finsupp.single 2 m + Finsupp.single 4 (n - 2 * m) from rfl,
      pderivList_replicate_two m (n - 2 * m), mul_smul_comm, MvPolynomial.coeff_smul, smul_eq_mul]
    rw [mul_comm ((m.factorial : ℝ))]
    congr 1
    let g : Option (Fin L.length) → MvPolynomial ℕ ℝ := fun o ↦
      match o with
      | none => MvPolynomial.monomial (Finsupp.single 4 (n - 2 * m)) (1 : ℝ)
      | some _ => derivD^[2] (MvPolynomial.monomial (Finsupp.single 3 2) (1 : ℝ))
    have hprod : (∏ _i : Fin L.length,
          derivD^[2] (MvPolynomial.monomial (Finsupp.single 3 2) (1 : ℝ))) *
        MvPolynomial.monomial (Finsupp.single 4 (n - 2 * m)) 1 =
          ∏ o : Option (Fin L.length), g o := by
      rw [Fintype.prod_option, mul_comm]
    rw [hprod, coeff_prod_eq_sum_piAntidiag]
    let d0 : Option (Fin L.length) → RawMultiIndex := fun o ↦
      match o with
      | none => Finsupp.single 4 (n - 2 * m)
      | some _ => Finsupp.single 4 2
    have hd0_mem : d0 ∈ (Finset.univ : Finset (Option (Fin L.length))).piAntidiag
        (Finsupp.single 4 n) := by
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      rw [Fintype.sum_option]
      dsimp only [d0]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen,
        Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]
      congr 1; omega
    rw [Finset.sum_eq_single d0 ?_ (fun h ↦ absurd hd0_mem h)]
    · rw [Fintype.prod_option]
      have hnone : (g none).coeff (d0 none) = 1 := by simp [g, d0]
      have hsome : ∀ i : Fin L.length, (g (some i)).coeff (d0 (some i)) = 2 := fun _ ↦ by
        dsimp only [g, d0]
        rw [derivD_z3Sq_two,
          show ∀ (p q : MvPolynomial ℕ ℝ) m, (p + q).coeff m = p.coeff m + q.coeff m from
            fun p q m ↦ DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m,
          MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single 3 1 + Finsupp.single 5 1 ≠ Finsupp.single 4 2 := fun h ↦ by
          have := congrArg (fun f : RawMultiIndex ↦ f 3) h; simp at this
        simp [hne]
      simp_rw [hsome]
      rw [hnone, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hlen]
    · intro d hd hne
      by_contra hprod_ne
      have hd_each : ∀ o : Option (Fin L.length), (g o).coeff (d o) ≠ 0 := fun o h0 ↦
        hprod_ne (Finset.prod_eq_zero (Finset.mem_univ o) h0)
      apply hne; funext o
      cases o with
      | none =>
        have h0 := hd_each none
        simp only [g, MvPolynomial.coeff_monomial] at h0
        split_ifs at h0 with hEq
        · exact hEq.symm
        · exact absurd rfl h0
      | some i =>
        have hi := hd_each (some i)
        dsimp only [g] at hi
        rw [← phi43Z3Sq_val] at hi
        have hdi_le : d (some i) ≤ Finsupp.single 4 n := by
          have hsum := (Finset.mem_piAntidiag.mp hd).1
          rw [← hsum]
          exact Finset.single_le_sum (f := d) (fun _ _ ↦ zero_le) (Finset.mem_univ (some i))
        have hdi_R : IsRuleMultiIndex (phi43Rule : Set ℕ) (d (some i)) :=
          isRuleMultiIndex_mono hdi_le ((isRuleMultiIndex_single_iff _ _ _).mpr (Or.inr (by simp)))
        exact (derivD_negDeg_phi43_forced isNegDeg_phi43_z3Sq Nat.zero_lt_two
          (MvPolynomial.mem_support_iff.mpr hi) hdi_R).2.2
  · intro k hk hkne
    by_contra hcoeff_ne
    let g : Option (Fin L.length) → MvPolynomial ℕ ℝ := fun o ↦
      match o with
      | none => pderivList (List.ofFn k) (MvPolynomial.monomial α.1 1)
      | some i => derivD^[k i] (MvPolynomial.monomial (L.get i).1 1)
    have hprod : (∏ i : Fin L.length, derivD^[k i] (MvPolynomial.monomial (L.get i).1 1)) *
        pderivList (List.ofFn k) (MvPolynomial.monomial α.1 1) =
          ∏ o : Option (Fin L.length), g o := by
      rw [Fintype.prod_option, mul_comm]
    rw [hprod, coeff_prod_eq_sum_piAntidiag] at hcoeff_ne
    obtain ⟨d, hd_mem, hdne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    have hne_i : ∃ i : Fin L.length, k i ≠ 2 := by
      by_contra hall; push Not at hall; exact hkne (funext hall)
    obtain ⟨i, hki2⟩ := hne_i
    have hget_i : L.get i = phi43Z3Sq := by simp [L]
    have hki_pos : 0 < k i := by
      have hki_supp := Fintype.mem_piFinset.mp hk i
      have h0 := α.apply_zero
      by_contra h; have hki0 : k i = 0 := by omega
      rw [hki0] at hki_supp; exact Finsupp.mem_support_iff.mp hki_supp h0
    have hdi_le : d (some i) ≤ Finsupp.single 4 n := by
      rw [← (Finset.mem_piAntidiag.mp hd_mem).1]
      exact Finset.single_le_sum (f := d) (fun _ _ ↦ zero_le) (Finset.mem_univ (some i))
    have hdi_R : IsRuleMultiIndex (phi43Rule : Set ℕ) (d (some i)) :=
      isRuleMultiIndex_mono hdi_le ((isRuleMultiIndex_single_iff _ _ _).mpr (Or.inr (by simp)))
    have hdi_ne : (g (some i)).coeff (d (some i)) ≠ 0 := fun h0 ↦
      hdne (Finset.prod_eq_zero (Finset.mem_univ (some i)) h0)
    have hforced := derivD_negDeg_phi43_forced (hget_i ▸ isNegDeg_phi43_z3Sq) hki_pos
      (MvPolynomial.mem_support_iff.mpr hdi_ne) hdi_R
    exact hki2 hforced.2.1

/-- Exact extraction coefficient
`E((z_3^2)^{\tilde{\bullet}^m}, z_2^m z_4^{n-2m}, z_4^n) = 2^{3m} n! / (m! (n-2m)!)`. -/
theorem extractCoeffM_phi43_z4Pow {n m : ℕ} (hn : 4 ≤ n) (hm : m ∈ Finset.Icc 1 (n / 2)) :
    extractCoeffM (Finsupp.single phi43Z3Sq m)
        (phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega))
        (phi43Z4Pow n (by omega)) =
      ((2 : ℝ) ^ (3 * m) * (n.factorial : ℝ)) /
        ((m.factorial : ℝ) * ((n - 2 * m).factorial : ℝ)) := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm2 : 2 * m ≤ n := by have := (Finset.mem_Icc.mp hm).2; omega
  rw [extractCoeffM_eq, phi43Z4Pow_val, coeff_simInsertMRaw_phi43_z4Pow hn hm]
  have hSβ : (symmFactorM (phi43Z4Pow n (by omega)) : ℝ) =
      (n.factorial : ℝ) * (24 : ℝ) ^ n := by
    rw [symmFactorM_def, phi43Z4Pow_val, rawSymmFactorM_single]
    push_cast; norm_num [Nat.factorial]
  have hSM : (forestSymmFactorM (Finsupp.single phi43Z3Sq m) : ℝ) =
      (m.factorial : ℝ) * (72 : ℝ) ^ m := by
    rw [forestSymmFactorM_def, Finsupp.support_single phi43Z3Sq (by omega), Finset.prod_singleton,
      Finsupp.single_eq_same, symmFactorM_def, phi43Z3Sq_val, rawSymmFactorM_single]
    push_cast; norm_num [Nat.factorial]
  have hSα : (symmFactorM (phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega)) : ℝ) =
      ((m.factorial : ℝ) * (2 : ℝ) ^ m) *
        (((n - 2 * m).factorial : ℝ) * (24 : ℝ) ^ (n - 2 * m)) := by
    rw [symmFactorM_def, phi43Z2PowZ4Pow_val, rawSymmFactorM_def]
    by_cases hrem : n - 2 * m = 0
    · rw [hrem, Finsupp.single_zero, add_zero, Finsupp.support_single 2 (by omega),
        Finset.prod_singleton, Finsupp.single_eq_same]
      push_cast; norm_num [Nat.factorial]
    · have hsupp : (Finsupp.single 2 m + Finsupp.single 4 (n - 2 * m)).support = {2, 4} := by
        ext k
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases h2 : k = 2 <;> by_cases h4 : k = 4 <;> simp [h2, h4, Ne.symm, hrem] <;> omega
      rw [hsupp, Finset.prod_pair (by decide : (2 : ℕ) ≠ 4)]
      simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
        show (2 : ℕ) ≠ 4 by decide, show (4 : ℕ) ≠ 2 by decide, add_zero, zero_add]
      push_cast; norm_num [Nat.factorial]
  rw [hSβ, hSM, hSα]
  have hpow24 : (24 : ℝ) ^ n = (24 : ℝ) ^ (2 * m) * (24 : ℝ) ^ (n - 2 * m) := by
    rw [← pow_add, show 2 * m + (n - 2 * m) = n by omega]
  have h24sq : (24 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (3 * m) * (72 : ℝ) ^ m := by
    rw [pow_mul, pow_mul, ← mul_pow]; norm_num
  rw [hpow24, h24sq]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hr_ne : ((n - 2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h72 : (72 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have h24ne : (24 : ℝ) ^ (n - 2 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hm_ne, hr_ne, h72, h2ne, h24ne]

/-- Explicit reduced extraction-contraction coproduct on `z_4^n` for every `n \ge 4`. -/
theorem deltaM_phi43_z4Pow {n : ℕ} (hn : 4 ≤ n) :
    deltaM 3 (-1) (phi43Z4Pow n (by omega)) =
      ∑ m ∈ Finset.Icc 1 (n / 2),
        (((2 : ℝ) ^ (3 * m) * (n.factorial : ℝ)) /
          ((m.factorial : ℝ) * ((n - 2 * m).factorial : ℝ))) •
          (((MvPolynomial.X phi43Z3Sq : MultiIndexForestAlg) ^ m) ⊗ₜ[ℝ]
            (MvPolynomial.X (phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega)) :
              MultiIndexForestAlg)) := by
  classical
  rw [deltaM_def, deltaMWhere_def]
  let f : ℕ → MultiIndexForest × MultiIndex := fun m ↦
    (Finsupp.single phi43Z3Sq m, phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega))
  have hsupp : deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest 3 (-1) M)
        (phi43Z4Pow n (by omega)) =
      (Finset.Icc 1 (n / 2)).image f := by
    ext ⟨M, α⟩
    simp only [mem_deltaMSupportWhere, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hMne, hMdeg, hcoeff⟩
      have hβR : IsRuleMultiIndex (phi43Rule : Set ℕ) (phi43Z4Pow n (by omega)).1 :=
        (isRuleMultiIndex_single_iff _ _ _).mpr (Or.inr (by simp))
      obtain ⟨hMeq, d0, hd0β, hd0α, _⟩ := phi43_simInsert_forced hMdeg hβR
        (mem_support_simInsertMRaw_of_extractCoeffM_ne_zero hcoeff)
      set m := forestCard M
      have hm1 : 1 ≤ m := Nat.pos_iff_ne_zero.mpr (mt (forestCard_eq_zero_iff M).mp hMne)
      have hd0_4 : d0 4 + 2 * m = n := by
        have := congrArg (fun g : RawMultiIndex ↦ g 4) hd0β; simpa using this
      have hm_le : m ≤ n / 2 := by omega
      have hd0_eq : d0 = Finsupp.single 4 (n - 2 * m) := by
        ext j
        have hj := congrArg (fun g : RawMultiIndex ↦ g j) hd0β
        simp only [Finsupp.add_apply, phi43Z4Pow_val, Finsupp.single_apply] at hj ⊢
        split_ifs at hj ⊢ with h4 <;> omega
      have hαeq : α = phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega) := by
        apply Subtype.ext
        calc
          α.1 = d0 + Finsupp.single 2 m := hd0α.symm
          _ = Finsupp.single 4 (n - 2 * m) + Finsupp.single 2 m :=
            congrArg (· + Finsupp.single 2 m) hd0_eq
          _ = Finsupp.single 2 m + Finsupp.single 4 (n - 2 * m) := add_comm _ _
          _ = (phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega)).1 := rfl
      exact ⟨m, ⟨hm1, hm_le⟩, Prod.ext hMeq.symm hαeq.symm⟩
    · rintro ⟨m, ⟨hm1, hm_le⟩, hEq⟩
      have hM : M = Finsupp.single phi43Z3Sq m := (congrArg Prod.fst hEq).symm
      have hα : α = phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega) :=
        (congrArg Prod.snd hEq).symm
      subst hM; subst hα
      have hm_mem : m ∈ Finset.Icc 1 (n / 2) := Finset.mem_Icc.mpr ⟨hm1, hm_le⟩
      refine ⟨Finsupp.single_ne_zero.mpr (by omega), ?_, ?_⟩
      · rw [isNegDegMultiForest_iff]
        refine ⟨Finsupp.single_ne_zero.mpr (by omega), fun γ hγ ↦ ?_⟩
        rw [Finsupp.support_single phi43Z3Sq (by omega), Finset.mem_singleton] at hγ
        exact hγ ▸ isNegDeg_phi43_z3Sq
      · rw [extractCoeffM_phi43_z4Pow hn hm_mem]
        exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
          (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  rw [hsupp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [f, extractCoeffM_phi43_z4Pow hn hm, forestMonomialM_def,
      MvPolynomial.X_pow_eq_monomial]
  · intro m₁ _ m₂ _ hEq
    have h1 := congrArg (fun p : MultiIndexForest × MultiIndex ↦ p.1 phi43Z3Sq) hEq
    simpa [f] using h1

/-- Twisted antipode `\mathcal{A}_\mathbf{M}(z_3^2) = -z_3^2`. -/
theorem antipodeM_phi43_z3Sq :
    antipodeM 3 (-1) (MvPolynomial.X phi43Z3Sq) = -MvPolynomial.X phi43Z3Sq := by
  rw [antipodeM_X_of_negDeg isNegDeg_phi43_z3Sq, deltaM_phi43_z3Sq, map_zero, map_zero, sub_zero]

/-- Twisted antipode `\mathcal{A}_\mathbf{M}(z_4^2) = -z_4^2`. -/
theorem antipodeM_phi43_z4Pow2 :
    antipodeM 3 (-1) (MvPolynomial.X (phi43Z4Pow 2 (by omega))) =
      -MvPolynomial.X (phi43Z4Pow 2 (by omega)) := by
  rw [antipodeM_X_of_negDeg isNegDeg_phi43_z4Pow2, deltaM_phi43_z4Pow2, map_zero, map_zero,
    sub_zero]

/-- Twisted antipode `\mathcal{A}_\mathbf{M}(z_4^3) = -z_4^3`. -/
theorem antipodeM_phi43_z4Pow3 :
    antipodeM 3 (-1) (MvPolynomial.X (phi43Z4Pow 3 (by omega))) =
      -MvPolynomial.X (phi43Z4Pow 3 (by omega)) := by
  rw [antipodeM_X_of_negDeg isNegDeg_phi43_z4Pow3, deltaM_phi43_z4Pow3, map_zero, map_zero,
    sub_zero]

/-- Twisted antipode `\mathcal{A}_\mathbf{M}(z_4^n) = 0` for `n \ge 4`. -/
theorem antipodeM_phi43_z4Pow_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    antipodeM 3 (-1) (MvPolynomial.X (phi43Z4Pow n (by omega))) = 0 :=
  antipodeM_X_of_not_negDeg (not_isNegDeg_phi43_z4Pow_of_four_le hn)

/-- Projected Hopf antipode `\hat{\mathcal{A}}_\mathbf{M}(z_3^2) = -z_3^2`. -/
theorem antipodeMHat_phi43_z3Sq :
    antipodeMHat 3 (-1) (MvPolynomial.X phi43Z3Sq) = -MvPolynomial.X phi43Z3Sq := by
  rw [antipodeMHat_apply, antipodeM_phi43_z3Sq, map_neg, projNegM_X_of_negDeg isNegDeg_phi43_z3Sq]

/-- Projected Hopf antipode `\hat{\mathcal{A}}_\mathbf{M}(z_4^2) = -z_4^2`. -/
theorem antipodeMHat_phi43_z4Pow2 :
    antipodeMHat 3 (-1) (MvPolynomial.X (phi43Z4Pow 2 (by omega))) =
      -MvPolynomial.X (phi43Z4Pow 2 (by omega)) := by
  rw [antipodeMHat_apply, antipodeM_phi43_z4Pow2, map_neg,
    projNegM_X_of_negDeg isNegDeg_phi43_z4Pow2]

/-- Projected Hopf antipode `\hat{\mathcal{A}}_\mathbf{M}(z_4^3) = -z_4^3`. -/
theorem antipodeMHat_phi43_z4Pow3 :
    antipodeMHat 3 (-1) (MvPolynomial.X (phi43Z4Pow 3 (by omega))) =
      -MvPolynomial.X (phi43Z4Pow 3 (by omega)) := by
  rw [antipodeMHat_apply, antipodeM_phi43_z4Pow3, map_neg,
    projNegM_X_of_negDeg isNegDeg_phi43_z4Pow3]

/-- Projected Hopf antipode `\hat{\mathcal{A}}_\mathbf{M}(z_4^n) = 0` for `n \ge 4`. -/
theorem antipodeMHat_phi43_z4Pow_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    antipodeMHat 3 (-1) (MvPolynomial.X (phi43Z4Pow n (by omega))) = 0 :=
  antipodeMHat_X_of_not_negDeg (not_isNegDeg_phi43_z4Pow_of_four_le hn)

/-- Renormalisation `\hat{M}_\mathbf{M}(z_4^2) = z_4^2 - \Pi_\mathbf{M}(z_4^2)`. -/
theorem renormMHat_phi43_z4Pow2 {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) :
    renormMHat 3 (-1) Λ K X P (MvPolynomial.X (phi43Z4Pow 2 (by omega))) =
      MvPolynomial.X (phi43Z4Pow 2 (by omega)) -
        piM Λ K X P (phi43Z4Pow 2 (by omega)) • (1 : MultiIndexForestAlg) := by
  rw [renormMHat_apply, deltaMMinusAlg_X, deltaMMinus_def,
    projNegM_X_of_negDeg isNegDeg_phi43_z4Pow2, deltaM_phi43_z4Pow2, add_zero, map_add, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
    AlgHom.id_apply, AlgHom.comp_apply, antipodeM_phi43_z4Pow2, map_neg, piMAlg_X,
    Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.lid_tmul, one_smul, neg_smul,
    sub_eq_add_neg]

/-- Renormalisation `\hat{M}_\mathbf{M}(z_4^3) = z_4^3 - \Pi_\mathbf{M}(z_4^3)`. -/
theorem renormMHat_phi43_z4Pow3 {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) :
    renormMHat 3 (-1) Λ K X P (MvPolynomial.X (phi43Z4Pow 3 (by omega))) =
      MvPolynomial.X (phi43Z4Pow 3 (by omega)) -
        piM Λ K X P (phi43Z4Pow 3 (by omega)) • (1 : MultiIndexForestAlg) := by
  rw [renormMHat_apply, deltaMMinusAlg_X, deltaMMinus_def,
    projNegM_X_of_negDeg isNegDeg_phi43_z4Pow3, deltaM_phi43_z4Pow3, add_zero, map_add, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
    AlgHom.id_apply, AlgHom.comp_apply, antipodeM_phi43_z4Pow3, map_neg, piMAlg_X,
    Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.lid_tmul, one_smul, neg_smul,
    sub_eq_add_neg]

/-- Explicit renormalisation `\hat{M}_\mathbf{M}(z_4^n)` for every `n \ge 4`. -/
theorem renormMHat_phi43_z4Pow_of_four_le {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) {n : ℕ} (hn : 4 ≤ n) :
    renormMHat 3 (-1) Λ K X P (MvPolynomial.X (phi43Z4Pow n (by omega))) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        ((((-8 : ℝ) ^ m * (n.factorial : ℝ) /
            ((m.factorial : ℝ) * ((n - 2 * m).factorial : ℝ))) *
          (piM Λ K X P phi43Z3Sq) ^ m)) •
          MvPolynomial.X (phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega)) := by
  rw [renormMHat_apply, deltaMMinusAlg_X, deltaMMinus_def,
    projNegM_X_of_not_negDeg (not_isNegDeg_phi43_z4Pow_of_four_le hn), TensorProduct.zero_tmul,
    add_zero, deltaM_phi43_z4Pow hn, map_add, map_add, Algebra.TensorProduct.map_tmul, map_one,
    AlgHom.id_apply, Algebra.TensorProduct.lid_tmul, one_smul, map_sum, map_sum]
  have hrange : Finset.range (n / 2 + 1) = insert 0 (Finset.Icc 1 (n / 2)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  congr 1
  · simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_zero, Nat.sub_zero,
      mul_one]
    rw [div_self (by positivity), one_smul, phi43Z2PowZ4Pow_zero_left]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_smul,
      Algebra.TensorProduct.lid_tmul, smul_smul, AlgHom.comp_apply, map_pow, antipodeM_phi43_z3Sq,
      map_pow, map_neg, piMAlg_X]
    congr 1
    have hneg8 : (-8 : ℝ) ^ m = (2 : ℝ) ^ (3 * m) * (-1 : ℝ) ^ m := by
      rw [pow_mul, ← mul_pow]; norm_num
    have hpow_neg : (-piM Λ K X P phi43Z3Sq) ^ m =
        (-1 : ℝ) ^ m * (piM Λ K X P phi43Z3Sq) ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg8, hpow_neg]; ring

end

end Papers.arxiv_2501_08151
