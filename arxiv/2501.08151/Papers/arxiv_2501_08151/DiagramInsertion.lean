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

public import Papers.arxiv_2501_08151.DiagramCoproduct
public import Papers.arxiv_2501_08151.MultiIndexAlgebra

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feynman Diagram Insertion and Rules of Insertion

Formalizes vertex cutting (`C_v`), half-edge attachment (`\mathfrak{L}`), grafting (`\mathcal{G}`),
simultaneous grafting (`simGraft`), single insertion (`\triangleright`, `eq:def_insertion`),
simultaneous insertion (`\star_\mathbf{F}`, `def:insertion_FD`), degree-restricted and extended
insertions (`\bar\star_\mathbf{F}`), and rules of insertion (`\triangleright_\mathcal{R}`,
`def:rules`) under standard Lean axioms, following Bruned and Hou (`arXiv:2501.08151v3`,
Sections 2.3 and 4.1–4.2, `multi_indices_QFT.tex` L1781–1870, L2656–2668, L2701–2710).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct

private theorem connected_of_block_walk {α β α' β' : Type*} {H : Graph α β} {H' : Graph α' β'}
    (hH : H.Connected) (f : α → α') (hmem : ∀ x ∈ H.vertexSet, f x ∈ H'.vertexSet)
    (hsurj : ∀ y ∈ H'.vertexSet, ∃ x ∈ H.vertexSet, H'.Reachable (f x) y)
    (hstep : ∀ e x y, H.IsLink e x y → H'.Reachable (f x) (f y)) : H'.Connected := by
  have hwalk : ∀ {x y}, x ∈ H.vertexSet → H.Walk x y → H'.Reachable (f x) (f y) := by
    intro _ _ hx p; induction p with
    | nil => exact Graph.Reachable.refl (hmem _ hx)
    | @cons u v _ e hl _ ih => exact (hstep e u v hl).trans (ih hl.right_mem)
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨let ⟨x, hx⟩ := hH.nonempty; ⟨f x, hmem x hx⟩, fun a b ha hb ↦ ?_⟩
  obtain ⟨x, hx, hxa⟩ := hsurj a ha; obtain ⟨y, hy, hyb⟩ := hsurj b hb
  have hr := hH.reachable hx hy; rw [Graph.reachable_def] at hr
  exact let ⟨_, ⟨p⟩⟩ := hr; hxa.symm.trans ((hwalk hx p).trans hyb)

private theorem exists_equiv_of_list_perm {α : Type*} {L₁ L₂ : List α} (h : L₁.Perm L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, L₁.get i = L₂.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨{ toFun := Fin.cases 0 (fun j ↦ (e j).succ)
              invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
              left_inv := fun i ↦ by cases i using Fin.cases <;> simp
              right_inv := fun i ↦ by cases i using Fin.cases <;> simp }, fun i ↦ ?_⟩
    cases i using Fin.cases with | zero => rfl | succ j => exact he j
  | @swap x y l =>
    let e' : Fin (l.length + 2) ≃ Fin (l.length + 2) :=
      Equiv.swap (0 : Fin (l.length + 2)) (1 : Fin (l.length + 2))
    refine ⟨e', fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => simp only [e', Equiv.swap_apply_left]; rfl
    | succ j =>
      cases j using Fin.cases with
      | zero =>
        change (y :: x :: l).get (1 : Fin (l.length + 2)) =
          (x :: y :: l).get (e' (1 : Fin (l.length + 2)))
        simp only [e', Equiv.swap_apply_right]; rfl
      | succ k =>
        have h0 : k.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
        have h1 : k.succ.succ ≠ (1 : Fin (l.length + 2)) := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        rw [show e' k.succ.succ = k.succ.succ from Equiv.swap_apply_of_ne_of_ne h0 h1]; rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, h₁⟩ := ih₁; obtain ⟨e₂, h₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (h₁ i).trans (h₂ (e₁ i))⟩

public section

/-- Number of maps `f : ι → α` with prescribed fiber cardinalities `ℓ` equals the multinomial
coefficient `Nat.multinomial Finset.univ ℓ`. -/
theorem card_fun_fiber_eq_multinomial {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (ℓ : α → ℕ) (hsum : ∑ u : α, ℓ u = Fintype.card ι) :
    Fintype.card { f : ι → α // ∀ u : α, (Finset.univ.filter fun x ↦ f x = u).card = ℓ u } =
      Nat.multinomial Finset.univ ℓ := by
  let S : Finset (ι → α) := Finset.univ.filter fun f ↦
    ∀ u : α, (Finset.univ.filter fun x ↦ f x = u).card = ℓ u
  have hcardS : Fintype.card { f : ι → α //
      ∀ u : α, (Finset.univ.filter fun x ↦ f x = u).card = ℓ u } = S.card :=
    Fintype.card_subtype _
  rw [hcardS]
  let P : MvPolynomial α ℕ := (∑ u : α, MvPolynomial.X u) ^ (Fintype.card ι)
  let d : α →₀ ℕ := Finsupp.equivFunOnFinite.symm ℓ
  have h1 : P.coeff d = Nat.multinomial Finset.univ ℓ := by
    rw [show P = (∑ u : α, MvPolynomial.X u) ^ Fintype.card ι from rfl,
      Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
    have hterm : ∀ k ∈ (Finset.univ : Finset α).piAntidiag (Fintype.card ι),
        ((Nat.multinomial Finset.univ k : MvPolynomial α ℕ) *
          ∏ u : α, (MvPolynomial.X u : MvPolynomial α ℕ) ^ k u).coeff d =
          if k = ℓ then Nat.multinomial Finset.univ ℓ else 0 := fun k _ ↦ by
      have hprod : (∏ u : α, (MvPolynomial.X u : MvPolynomial α ℕ) ^ k u) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
        refine (Finset.prod_subset (Finset.subset_univ _) fun u _ hu ↦ ?_).symm
        have h0 : k u = 0 := by simpa [Finsupp.mem_support_iff] using hu
        simp [h0]
      rw [hprod, show (Nat.multinomial Finset.univ k : MvPolynomial α ℕ) =
          MvPolynomial.C (Nat.multinomial Finset.univ k) from rfl,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      by_cases hk : k = ℓ
      · subst hk; simp [d]
      · have hne : Finsupp.equivFunOnFinite.symm k ≠ d := fun heq ↦
          hk (Finsupp.equivFunOnFinite.symm.injective heq)
        simp [hk, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : ℓ ∈ (Finset.univ : Finset α).piAntidiag (Fintype.card ι) :=
      Finset.mem_piAntidiag.mpr ⟨hsum, fun _ _ ↦ Finset.mem_univ _⟩
    simp [hmem]
  have h2 : P.coeff d = S.card := by
    have hP : P = ∑ f : ι → α, ∏ x : ι, (MvPolynomial.X (f x) : MvPolynomial α ℕ) := by
      have hcard_univ : Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
      rw [show P = (∑ u : α, MvPolynomial.X u) ^ Fintype.card ι from rfl, hcard_univ,
        ← Finset.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [hP, MvPolynomial.coeff_sum]
    have hterm : ∀ f : ι → α,
        (∏ x : ι, (MvPolynomial.X (f x) : MvPolynomial α ℕ)).coeff d =
          if f ∈ S then 1 else 0 := fun f ↦ by
      let df : α →₀ ℕ := ∑ x : ι, Finsupp.single (f x) 1
      have hprod : (∏ x : ι, (MvPolynomial.X (f x) : MvPolynomial α ℕ)) =
          MvPolynomial.monomial df 1 := by
        have haux : ∀ (s : Finset ι), (∏ x ∈ s, (MvPolynomial.X (f x) : MvPolynomial α ℕ)) =
            MvPolynomial.monomial (∑ x ∈ s, Finsupp.single (f x) 1) 1 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [MvPolynomial.monomial_zero']
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
              MvPolynomial.monomial_mul_monomial, one_mul]
        exact haux Finset.univ
      have hdf : ∀ u : α, df u = (Finset.univ.filter fun x : ι ↦ f x = u).card := fun u ↦ by
        change (Finsupp.applyAddHom u) (∑ x : ι, Finsupp.single (f x) (1 : ℕ)) = _
        rw [map_sum]
        simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply, Finset.card_filter]
      rw [hprod, MvPolynomial.coeff_monomial]
      have hd_app : ∀ u : α, d u = ℓ u := fun u ↦ Finsupp.equivFunOnFinite_symm_apply_apply ℓ u
      have hiff : df = d ↔ f ∈ S := by
        simp only [Finsupp.ext_iff, hdf, hd_app, S, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hf : f ∈ S
      · simp [hiff.mpr hf, hf]
      · have hne : df ≠ d := fun h ↦ hf (hiff.mp h)
        simp [hne, hf]
    rw [Finset.sum_congr rfl fun f _ ↦ hterm f, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext f; simp
  exact h2.symm.trans h1

end

/-! ### Concrete Simultaneous Grafting -/

@[expose] public section

/-- Vertex carrier before `Fin`-reindexing for simultaneous grafting of `Gs` into `Gbar`. -/
abbrev SimGraftVertex {n : ℕ} (Gs : Fin n → ConcreteDiagram) (Gbar : ConcreteDiagram)
    (emb : Fin n ↪ Fin Gbar.nv) :=
  (Σ i : Fin n, Fin (Gs i).nv) ⊕ { w : Fin Gbar.nv // ∀ i : Fin n, w ≠ emb i }

/-- Edge carrier before `Fin`-reindexing for simultaneous grafting of `Gs` into `Gbar`. -/
abbrev SimGraftEdge {n : ℕ} (Gs : Fin n → ConcreteDiagram) (Gbar : ConcreteDiagram) :=
  (Σ i : Fin n, Fin (Gs i).ne) ⊕ Fin Gbar.ne

/-- Grafting assignment: for each cut spot `emb i`, attaches every incident edge of `emb i`
in `Gbar` to a vertex of `Gs i`. -/
abbrev SimGraftAttach {n : ℕ} (Gs : Fin n → ConcreteDiagram) (Gbar : ConcreteDiagram)
    (emb : Fin n ↪ Fin Gbar.nv) :=
  (i : Fin n) → (Gbar.incEdges (emb i)) → Fin (Gs i).nv

end

public section

/-- Endpoint transport for a base edge `e` incident to `x` under grafting `(emb, φ)`. -/
noncomputable def simGraftEndpoint {n : ℕ} (Gs : Fin n → ConcreteDiagram) (Gbar : ConcreteDiagram)
    (emb : Fin n ↪ Fin Gbar.nv) (φ : SimGraftAttach Gs Gbar emb)
    (e : Fin Gbar.ne) (x : Fin Gbar.nv) (hx : Gbar.graph.Inc e x) :
    SimGraftVertex Gs Gbar emb := by
  classical
  exact if h : ∃ i : Fin n, x = emb i then
    Sum.inl ⟨h.choose, φ h.choose ⟨e, Gbar.mem_incEdges.mpr (h.choose_spec ▸ hx)⟩⟩
  else
    Sum.inr ⟨x, fun i hi ↦ h ⟨i, hi⟩⟩

/-- Endpoint of a base edge at a cut vertex `emb i` attaches to `φ i e` in `Gs i`. -/
theorem simGraftEndpoint_of_eq {n : ℕ} {Gs : Fin n → ConcreteDiagram} {Gbar : ConcreteDiagram}
    {emb : Fin n ↪ Fin Gbar.nv} {φ : SimGraftAttach Gs Gbar emb}
    {e : Fin Gbar.ne} {i : Fin n} (hx : Gbar.graph.Inc e (emb i)) :
    simGraftEndpoint Gs Gbar emb φ e (emb i) hx =
      Sum.inl ⟨i, φ i ⟨e, Gbar.mem_incEdges.mpr hx⟩⟩ := by
  classical
  rw [simGraftEndpoint]
  split_ifs with h
  · congr 1
    have hji : h.choose = i := emb.injective h.choose_spec.symm
    have haux : ∀ (j : Fin n) (hj : j = i) (he : e ∈ Gbar.incEdges (emb j)),
        (⟨j, φ j ⟨e, he⟩⟩ : Σ k : Fin n, Fin (Gs k).nv) =
          ⟨i, φ i ⟨e, Gbar.mem_incEdges.mpr hx⟩⟩ := by rintro _ rfl _; rfl
    exact haux h.choose hji _
  · exact absurd ⟨i, rfl⟩ h

/-- Endpoint of a base edge at an uncut vertex `x` stays at `Sum.inr ⟨x, hne⟩`. -/
theorem simGraftEndpoint_of_ne {n : ℕ} {Gs : Fin n → ConcreteDiagram} {Gbar : ConcreteDiagram}
    {emb : Fin n ↪ Fin Gbar.nv} {φ : SimGraftAttach Gs Gbar emb}
    {e : Fin Gbar.ne} {x : Fin Gbar.nv} (hx : Gbar.graph.Inc e x)
    (hne : ∀ i : Fin n, x ≠ emb i) :
    simGraftEndpoint Gs Gbar emb φ e x hx = Sum.inr ⟨x, hne⟩ := by
  classical
  rw [simGraftEndpoint]
  split_ifs with h
  · exact absurd h.choose_spec (hne h.choose)
  · rfl

/-- Distinct endpoints of a base edge map to distinct vertices in `SimGraftVertex`. -/
theorem simGraftEndpoint_ne_of_ne {n : ℕ} {Gs : Fin n → ConcreteDiagram} {Gbar : ConcreteDiagram}
    {emb : Fin n ↪ Fin Gbar.nv} {φ : SimGraftAttach Gs Gbar emb}
    {e : Fin Gbar.ne} {x y : Fin Gbar.nv}
    (hx : Gbar.graph.Inc e x) (hy : Gbar.graph.Inc e y) (hxy : x ≠ y) :
    simGraftEndpoint Gs Gbar emb φ e x hx ≠ simGraftEndpoint Gs Gbar emb φ e y hy := by
  by_cases h1 : ∃ i : Fin n, x = emb i
  · obtain ⟨i, rfl⟩ := h1; rw [simGraftEndpoint_of_eq hx]
    by_cases h2 : ∃ j : Fin n, y = emb j
    · obtain ⟨j, rfl⟩ := h2; rw [simGraftEndpoint_of_eq hy]
      exact fun heq ↦ hxy (congrArg emb (congrArg Sigma.fst (Sum.inl.inj heq)))
    · push Not at h2; rw [simGraftEndpoint_of_ne hy h2]; exact Sum.inl_ne_inr
  · push Not at h1; rw [simGraftEndpoint_of_ne hx h1]
    by_cases h2 : ∃ j : Fin n, y = emb j
    · obtain ⟨j, rfl⟩ := h2; rw [simGraftEndpoint_of_eq hy]; exact Sum.inr_ne_inl
    · push Not at h2; rw [simGraftEndpoint_of_ne hy h2]
      exact fun heq ↦ hxy (congrArg Subtype.val (Sum.inr.inj heq))

private def simGraftIsLinkRaw {n : ℕ} (Gs : Fin n → ConcreteDiagram) (Gbar : ConcreteDiagram)
    (emb : Fin n ↪ Fin Gbar.nv) (φ : SimGraftAttach Gs Gbar emb)
    (e : SimGraftEdge Gs Gbar) (a b : SimGraftVertex Gs Gbar emb) : Prop :=
  match e with
  | Sum.inl ⟨i, eᵢ⟩ =>
      ∃ u v : Fin (Gs i).nv,
        (Gs i).graph.IsLink eᵢ u v ∧ a = Sum.inl ⟨i, u⟩ ∧ b = Sum.inl ⟨i, v⟩
  | Sum.inr e₀ =>
      ∃ x y : Fin Gbar.nv, ∃ hxy : Gbar.graph.IsLink e₀ x y,
        a = simGraftEndpoint Gs Gbar emb φ e₀ x hxy.inc_left ∧
        b = simGraftEndpoint Gs Gbar emb φ e₀ y hxy.inc_right

private theorem simGraftIsLinkRaw_symm {n : ℕ} (Gs : Fin n → ConcreteDiagram)
    (Gbar : ConcreteDiagram) (emb : Fin n ↪ Fin Gbar.nv) (φ : SimGraftAttach Gs Gbar emb)
    (e : SimGraftEdge Gs Gbar) (a b : SimGraftVertex Gs Gbar emb)
    (h : simGraftIsLinkRaw Gs Gbar emb φ e a b) : simGraftIsLinkRaw Gs Gbar emb φ e b a := by
  cases e with
  | inl ie =>
    rcases ie with ⟨i, eᵢ⟩; rcases h with ⟨u, v, huv, rfl, rfl⟩; exact ⟨v, u, huv.symm, rfl, rfl⟩
  | inr e₀ => rcases h with ⟨x, y, hxy, rfl, rfl⟩; exact ⟨y, x, hxy.symm, rfl, rfl⟩

private theorem simGraftIsLinkRaw_eq_or_eq {n : ℕ} (Gs : Fin n → ConcreteDiagram)
    (Gbar : ConcreteDiagram) (emb : Fin n ↪ Fin Gbar.nv) (φ : SimGraftAttach Gs Gbar emb)
    (e : SimGraftEdge Gs Gbar) {a b c d : SimGraftVertex Gs Gbar emb}
    (h₁ : simGraftIsLinkRaw Gs Gbar emb φ e a b) (h₂ : simGraftIsLinkRaw Gs Gbar emb φ e c d) :
    a = c ∨ a = d := by
  cases e with
  | inl ie =>
    rcases ie with ⟨i, eᵢ⟩
    rcases h₁ with ⟨u₁, v₁, huv₁, rfl, rfl⟩; rcases h₂ with ⟨u₂, v₂, huv₂, rfl, rfl⟩
    rcases huv₁.left_eq_or_eq huv₂ with rfl | rfl <;> simp
  | inr e₀ =>
    rcases h₁ with ⟨x₁, y₁, hxy₁, rfl, rfl⟩; rcases h₂ with ⟨x₂, y₂, hxy₂, rfl, rfl⟩
    rcases hxy₁.left_eq_or_eq hxy₂ with rfl | rfl <;> simp

private theorem simGraftIsLinkRaw_irrefl {n : ℕ} (Gs : Fin n → ConcreteDiagram)
    (Gbar : ConcreteDiagram) (emb : Fin n ↪ Fin Gbar.nv) (φ : SimGraftAttach Gs Gbar emb)
    (e : SimGraftEdge Gs Gbar) (a : SimGraftVertex Gs Gbar emb) :
    ¬ simGraftIsLinkRaw Gs Gbar emb φ e a a := by
  intro h
  cases e with
  | inl ie =>
    rcases ie with ⟨i, eᵢ⟩; rcases h with ⟨u, v, huv, ha, hb⟩
    exact (Gs i).ne_of_isLink huv (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (ha.symm.trans hb))).2)
  | inr e₀ =>
    rcases h with ⟨x, y, hxy, ha, hb⟩
    exact simGraftEndpoint_ne_of_ne hxy.inc_left hxy.inc_right (Gbar.ne_of_isLink hxy)
      (ha.symm.trans hb)

/-- Concrete simultaneous grafting of `Gs` into distinct vertices `emb` of `Gbar` via `φ`. -/
noncomputable def simGraft {n : ℕ} (Gs : Fin n → ConcreteDiagram) (Gbar : ConcreteDiagram)
    (emb : Fin n ↪ Fin Gbar.nv) (φ : SimGraftAttach Gs Gbar emb) : ConcreteDiagram :=
  let eV := (Fintype.equivFin (SimGraftVertex Gs Gbar emb)).symm
  let eE := (Fintype.equivFin (SimGraftEdge Gs Gbar)).symm
  let g : Graph (Fin (Fintype.card (SimGraftVertex Gs Gbar emb)))
      (Fin (Fintype.card (SimGraftEdge Gs Gbar))) :=
    { vertexSet := Set.univ, edgeSet := Set.univ
      IsLink := fun e a b ↦ simGraftIsLinkRaw Gs Gbar emb φ (eE e) (eV a) (eV b)
      isLink_symm := fun e _ ↦ ⟨fun a b h ↦ simGraftIsLinkRaw_symm Gs Gbar emb φ (eE e) (eV a)
        (eV b) h⟩
      eq_or_eq_of_isLink_of_isLink := fun e a b c d h₁ h₂ ↦
        (simGraftIsLinkRaw_eq_or_eq Gs Gbar emb φ (eE e) h₁ h₂).imp
          (fun h ↦ eV.injective h) (fun h ↦ eV.injective h)
      edge_mem_iff_exists_isLink := fun e ↦ by
        simp only [Set.mem_univ, true_iff]
        cases he : eE e with
        | inl ie =>
          rcases ie with ⟨i, eᵢ⟩; obtain ⟨u, v, _, huv⟩ := (Gs i).exists_isLink eᵢ
          refine ⟨eV.symm (Sum.inl ⟨i, u⟩), eV.symm (Sum.inl ⟨i, v⟩), ?_⟩
          simp only [Equiv.apply_symm_apply, simGraftIsLinkRaw]; exact ⟨u, v, huv, rfl, rfl⟩
        | inr e₀ =>
          obtain ⟨x, y, _, hxy⟩ := Gbar.exists_isLink e₀
          refine ⟨eV.symm (simGraftEndpoint Gs Gbar emb φ e₀ x hxy.inc_left),
            eV.symm (simGraftEndpoint Gs Gbar emb φ e₀ y hxy.inc_right), ?_⟩
          simp only [Equiv.apply_symm_apply, simGraftIsLinkRaw]; exact ⟨x, y, hxy, rfl, rfl⟩ }
  { nv := Fintype.card (SimGraftVertex Gs Gbar emb)
    ne := Fintype.card (SimGraftEdge Gs Gbar)
    graph := g, vertexSet_eq := rfl, edgeSet_eq := rfl
    loopless := ⟨fun e a h ↦ simGraftIsLinkRaw_irrefl Gs Gbar emb φ (eE e) (eV a) h⟩
    connected := by
      have hblock : ∀ (i : Fin n) (u v : Fin (Gs i).nv),
          g.Reachable (eV.symm (Sum.inl ⟨i, u⟩)) (eV.symm (Sum.inl ⟨i, v⟩)) := by
        intro i u v
        have hwalk : ∀ {a b : Fin (Gs i).nv}, (Gs i).graph.Walk a b →
            g.Reachable (eV.symm (Sum.inl ⟨i, a⟩)) (eV.symm (Sum.inl ⟨i, b⟩)) := by
          intro a b p; induction p with
          | nil => exact Graph.Reachable.refl trivial
          | @cons x y _ eᵢ hl _ ih =>
            have hstep : g.IsLink (eE.symm (Sum.inl ⟨i, eᵢ⟩)) (eV.symm (Sum.inl ⟨i, x⟩))
                (eV.symm (Sum.inl ⟨i, y⟩)) := by
              change simGraftIsLinkRaw Gs Gbar emb φ (eE (eE.symm _))
                (eV (eV.symm _)) (eV (eV.symm _))
              simp only [Equiv.apply_symm_apply, simGraftIsLinkRaw]
              exact ⟨x, y, hl, rfl, rfl⟩
            exact hstep.reachable.trans ih
        have hr := (Gs i).connected.reachable ((Gs i).mem_vertexSet u) ((Gs i).mem_vertexSet v)
        rw [Graph.reachable_def] at hr; obtain ⟨_, ⟨p⟩⟩ := hr; exact hwalk p
      let v0 : (i : Fin n) → Fin (Gs i).nv := fun i ↦
        ⟨0, Nat.lt_of_lt_of_le (by omega) (Gs i).two_le_nv⟩
      let rep : Fin Gbar.nv → Fin (Fintype.card (SimGraftVertex Gs Gbar emb)) := fun x ↦ by
        classical
        exact if h : ∃ i : Fin n, x = emb i then eV.symm (Sum.inl ⟨h.choose, v0 h.choose⟩)
        else eV.symm (Sum.inr ⟨x, fun i hi ↦ h ⟨i, hi⟩⟩)
      have hrep_eq : ∀ i : Fin n, rep (emb i) = eV.symm (Sum.inl ⟨i, v0 i⟩) := by
        intro i
        classical
        dsimp only [rep]
        split_ifs with h
        · congr 1; congr 1
          have hji : h.choose = i := emb.injective h.choose_spec.symm
          have haux : ∀ (j : Fin n), j = i →
              (⟨j, v0 j⟩ : Σ k : Fin n, Fin (Gs k).nv) = ⟨i, v0 i⟩ := by rintro _ rfl; rfl
          exact haux h.choose hji
        · exact absurd ⟨i, rfl⟩ h
      have hrep_ne : ∀ (x : Fin Gbar.nv) (h : ∀ i : Fin n, x ≠ emb i),
          rep x = eV.symm (Sum.inr ⟨x, h⟩) := by
        intro x h
        classical
        dsimp only [rep]
        split_ifs with hex
        · exact absurd hex.choose_spec (h hex.choose)
        · rfl
      have hrep_end : ∀ (e₀ : Fin Gbar.ne) (x : Fin Gbar.nv) (hx : Gbar.graph.Inc e₀ x),
          g.Reachable (rep x) (eV.symm (simGraftEndpoint Gs Gbar emb φ e₀ x hx)) := by
        intro e₀ x hx
        by_cases h : ∃ i : Fin n, x = emb i
        · obtain ⟨i, rfl⟩ := h; rw [simGraftEndpoint_of_eq hx, hrep_eq i]; exact hblock i _ _
        · push Not at h; rw [simGraftEndpoint_of_ne hx h, hrep_ne x h]
          exact Graph.Reachable.refl trivial
      refine connected_of_block_walk Gbar.connected rep (fun _ _ ↦ trivial) (fun y _ ↦ ?_)
        (fun e₀ x y hxy ↦ ?_)
      · cases hy : eV y with
        | inl iu =>
          rcases iu with ⟨i, u⟩; refine ⟨emb i, Gbar.mem_vertexSet _, ?_⟩
          rw [show y = eV.symm (Sum.inl ⟨i, u⟩) by rw [← hy, Equiv.symm_apply_apply], hrep_eq i]
          exact hblock i _ u
        | inr w =>
          refine ⟨w.1, Gbar.mem_vertexSet _, ?_⟩
          rw [show y = eV.symm (Sum.inr w) by rw [← hy, Equiv.symm_apply_apply], hrep_ne w.1 w.2]
          exact Graph.Reachable.refl trivial
      · have hlink : g.IsLink (eE.symm (Sum.inr e₀))
            (eV.symm (simGraftEndpoint Gs Gbar emb φ e₀ x hxy.inc_left))
            (eV.symm (simGraftEndpoint Gs Gbar emb φ e₀ y hxy.inc_right)) := by
          change simGraftIsLinkRaw Gs Gbar emb φ (eE (eE.symm _)) (eV (eV.symm _)) (eV (eV.symm _))
          simp only [Equiv.apply_symm_apply, simGraftIsLinkRaw]; exact ⟨x, y, hxy, rfl, rfl⟩
        exact (hrep_end e₀ x hxy.inc_left).trans
          (hlink.reachable.trans (hrep_end e₀ y hxy.inc_right).symm)
    ne_pos := by rw [Fintype.card_sum, Fintype.card_fin]; exact Nat.add_pos_right _ Gbar.ne_pos }

section SimGraftAPI
variable {n : ℕ} (Gs : Fin n → ConcreteDiagram) (Gbar : ConcreteDiagram)
  (emb : Fin n ↪ Fin Gbar.nv) (φ : SimGraftAttach Gs Gbar emb)

/-- Vertex count of `simGraft` equals `Fintype.card (SimGraftVertex Gs Gbar emb)`. -/
@[simp] theorem simGraft_nv :
    (simGraft Gs Gbar emb φ).nv = Fintype.card (SimGraftVertex Gs Gbar emb) := by rfl

/-- Edge count of `simGraft` equals `Fintype.card (SimGraftEdge Gs Gbar)`. -/
@[simp] theorem simGraft_ne :
    (simGraft Gs Gbar emb φ).ne = Fintype.card (SimGraftEdge Gs Gbar) := by rfl

/-- Canonical bijection between vertices of `simGraft Gs Gbar emb φ` and `SimGraftVertex`. -/
noncomputable def simGraft_vertexEquiv :
    Fin (simGraft Gs Gbar emb φ).nv ≃ SimGraftVertex Gs Gbar emb :=
  (Fintype.equivFin (SimGraftVertex Gs Gbar emb)).symm

/-- Canonical bijection between edges of `simGraft Gs Gbar emb φ` and `SimGraftEdge`. -/
noncomputable def simGraft_edgeEquiv :
    Fin (simGraft Gs Gbar emb φ).ne ≃ SimGraftEdge Gs Gbar :=
  (Fintype.equivFin (SimGraftEdge Gs Gbar)).symm

/-- General `IsLink` characterization for `simGraft` along `simGraft_edgeEquiv`. -/
theorem simGraft_isLink_iff (e : Fin (simGraft Gs Gbar emb φ).ne)
    (a b : Fin (simGraft Gs Gbar emb φ).nv) :
    (simGraft Gs Gbar emb φ).graph.IsLink e a b ↔
      match simGraft_edgeEquiv Gs Gbar emb φ e with
      | Sum.inl ⟨i, eᵢ⟩ =>
          ∃ u v : Fin (Gs i).nv, (Gs i).graph.IsLink eᵢ u v ∧
            simGraft_vertexEquiv Gs Gbar emb φ a = Sum.inl ⟨i, u⟩ ∧
            simGraft_vertexEquiv Gs Gbar emb φ b = Sum.inl ⟨i, v⟩
      | Sum.inr e₀ =>
          ∃ x y : Fin Gbar.nv, ∃ hxy : Gbar.graph.IsLink e₀ x y,
            simGraft_vertexEquiv Gs Gbar emb φ a =
              simGraftEndpoint Gs Gbar emb φ e₀ x hxy.inc_left ∧
            simGraft_vertexEquiv Gs Gbar emb φ b =
              simGraftEndpoint Gs Gbar emb φ e₀ y hxy.inc_right := by rfl

/-- Incidence characterization for an internal vertex `Sum.inl ⟨i, u⟩` in `simGraft`. -/
theorem simGraft_inc_inl_iff (i : Fin n) (u : Fin (Gs i).nv)
    (e : Fin (simGraft Gs Gbar emb φ).ne) :
    (simGraft Gs Gbar emb φ).graph.Inc e
        ((simGraft_vertexEquiv Gs Gbar emb φ).symm (Sum.inl ⟨i, u⟩)) ↔
      match simGraft_edgeEquiv Gs Gbar emb φ e with
      | Sum.inl ⟨j, eⱼ⟩ => ∃ hji : j = i, (Gs i).graph.Inc (hji ▸ eⱼ) u
      | Sum.inr e₀ => ∃ he : e₀ ∈ Gbar.incEdges (emb i), φ i ⟨e₀, he⟩ = u := by
  constructor
  · rintro ⟨b, hb⟩; rw [simGraft_isLink_iff] at hb
    cases he : simGraft_edgeEquiv Gs Gbar emb φ e with
    | inl je =>
      rcases je with ⟨j, eⱼ⟩; simp only [he, Equiv.apply_symm_apply] at hb ⊢
      rcases hb with ⟨u', v', huv', hu', _⟩
      have hji : j = i := congrArg Sigma.fst (Sum.inl.inj hu').symm; subst hji
      have huu : u' = u := eq_of_heq (Sigma.mk.inj (Sum.inl.inj hu')).2.symm; subst huu
      exact ⟨rfl, huv'.inc_left⟩
    | inr e₀ =>
      simp only [he, Equiv.apply_symm_apply] at hb ⊢; rcases hb with ⟨x, y, hxy, hx, _⟩
      by_cases hcut : ∃ j : Fin n, x = emb j
      · obtain ⟨j, rfl⟩ := hcut; rw [simGraftEndpoint_of_eq hxy.inc_left] at hx
        have hji : j = i := congrArg Sigma.fst (Sum.inl.inj hx).symm; subst hji
        exact ⟨Gbar.mem_incEdges.mpr hxy.inc_left,
          eq_of_heq (Sigma.mk.inj (Sum.inl.inj hx)).2.symm⟩
      · push Not at hcut; rw [simGraftEndpoint_of_ne hxy.inc_left hcut] at hx
        exact absurd hx Sum.inl_ne_inr
  · intro h
    cases he : simGraft_edgeEquiv Gs Gbar emb φ e with
    | inl je =>
      rcases je with ⟨j, eⱼ⟩; simp only [he] at h; rcases h with ⟨rfl, hinc⟩
      obtain ⟨v, hv⟩ := hinc
      refine ⟨(simGraft_vertexEquiv Gs Gbar emb φ).symm (Sum.inl ⟨j, v⟩), ?_⟩
      rw [simGraft_isLink_iff, he]; simp only [Equiv.apply_symm_apply]; exact ⟨u, v, hv, rfl, rfl⟩
    | inr e₀ =>
      simp only [he] at h; rcases h with ⟨hmem, hφ⟩
      obtain ⟨y, hy⟩ := Gbar.mem_incEdges.mp hmem
      refine ⟨(simGraft_vertexEquiv Gs Gbar emb φ).symm
        (simGraftEndpoint Gs Gbar emb φ e₀ y hy.inc_right), ?_⟩
      rw [simGraft_isLink_iff, he]; simp only [Equiv.apply_symm_apply]
      refine ⟨emb i, y, hy, ?_, rfl⟩; rw [simGraftEndpoint_of_eq hy.inc_left, hφ]

/-- Incidence characterization for an un-cut vertex `Sum.inr w` in `simGraft`. -/
theorem simGraft_inc_inr_iff (w : { w : Fin Gbar.nv // ∀ i : Fin n, w ≠ emb i })
    (e : Fin (simGraft Gs Gbar emb φ).ne) :
    (simGraft Gs Gbar emb φ).graph.Inc e
        ((simGraft_vertexEquiv Gs Gbar emb φ).symm (Sum.inr w)) ↔
      match simGraft_edgeEquiv Gs Gbar emb φ e with
      | Sum.inl _ => False
      | Sum.inr e₀ => Gbar.graph.Inc e₀ w.1 := by
  constructor
  · rintro ⟨b, hb⟩; rw [simGraft_isLink_iff] at hb
    cases he : simGraft_edgeEquiv Gs Gbar emb φ e with
    | inl je =>
      rcases je with ⟨j, eⱼ⟩; simp only [he, Equiv.apply_symm_apply] at hb ⊢
      rcases hb with ⟨_, _, _, hu', _⟩; exact Sum.inr_ne_inl hu'
    | inr e₀ =>
      simp only [he, Equiv.apply_symm_apply] at hb ⊢; rcases hb with ⟨x, y, hxy, hx, _⟩
      by_cases hcut : ∃ j : Fin n, x = emb j
      · obtain ⟨j, rfl⟩ := hcut; rw [simGraftEndpoint_of_eq hxy.inc_left] at hx
        exact absurd hx Sum.inr_ne_inl
      · push Not at hcut; rw [simGraftEndpoint_of_ne hxy.inc_left hcut] at hx
        exact congrArg Subtype.val (Sum.inr.inj hx) ▸ hxy.inc_left
  · intro h
    cases he : simGraft_edgeEquiv Gs Gbar emb φ e with
    | inl _ => rw [he] at h; exact h.elim
    | inr e₀ =>
      rw [he] at h; obtain ⟨y, hy⟩ := h
      refine ⟨(simGraft_vertexEquiv Gs Gbar emb φ).symm
        (simGraftEndpoint Gs Gbar emb φ e₀ y hy.inc_right), ?_⟩
      rw [simGraft_isLink_iff, he]; simp only [Equiv.apply_symm_apply]
      refine ⟨w.1, y, hy, ?_, rfl⟩; rw [simGraftEndpoint_of_ne hy.inc_left w.2]

/-- Arity of an inserted vertex `u` in `Gs i` equals its original arity plus attached legs. -/
theorem simGraft_arity_inl (i : Fin n) (u : Fin (Gs i).nv) :
    (simGraft Gs Gbar emb φ).arity
        ((simGraft_vertexEquiv Gs Gbar emb φ).symm (Sum.inl ⟨i, u⟩)) =
      (Gs i).arity u +
        (Finset.univ.filter fun e : Gbar.incEdges (emb i) ↦ φ i e = u).card := by
  classical
  rw [ConcreteDiagram.arity_eq_card_incEdges, ConcreteDiagram.arity_eq_card_incEdges]
  let S₁ := { e : Fin (Gs i).ne // (Gs i).graph.Inc e u }
  let S₂ := { e : Gbar.incEdges (emb i) // φ i e = u }
  let T := { e : Fin (simGraft Gs Gbar emb φ).ne //
    (simGraft Gs Gbar emb φ).graph.Inc e
      ((simGraft_vertexEquiv Gs Gbar emb φ).symm (Sum.inl ⟨i, u⟩)) }
  have hcard : ((simGraft Gs Gbar emb φ).incEdges
      ((simGraft_vertexEquiv Gs Gbar emb φ).symm (Sum.inl ⟨i, u⟩))).card = Fintype.card T := by
    rw [Fintype.card_subtype]; congr 1; ext e; simp [ConcreteDiagram.mem_incEdges]
  rw [hcard]
  let f : S₁ ⊕ S₂ → T
    | Sum.inl ⟨eᵢ, hinc⟩ =>
        ⟨(simGraft_edgeEquiv Gs Gbar emb φ).symm (Sum.inl ⟨i, eᵢ⟩),
          (simGraft_inc_inl_iff Gs Gbar emb φ i u _).mpr (by
            rw [Equiv.apply_symm_apply]; exact ⟨rfl, hinc⟩)⟩
    | Sum.inr ⟨e₀, hφ⟩ =>
        ⟨(simGraft_edgeEquiv Gs Gbar emb φ).symm (Sum.inr e₀.1),
          (simGraft_inc_inl_iff Gs Gbar emb φ i u _).mpr (by
            rw [Equiv.apply_symm_apply]; exact ⟨e₀.2, hφ⟩)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hval := congrArg Subtype.val hab
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have h1 := (simGraft_edgeEquiv Gs Gbar emb φ).symm.injective hval
          exact congrArg Sum.inl (Subtype.ext (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h1)).2))
        | inr b =>
          exact absurd ((simGraft_edgeEquiv Gs Gbar emb φ).symm.injective hval) Sum.inl_ne_inr
      | inr a =>
        cases b with
        | inl b =>
          exact absurd ((simGraft_edgeEquiv Gs Gbar emb φ).symm.injective hval) Sum.inr_ne_inl
        | inr b =>
          have h1 := (simGraft_edgeEquiv Gs Gbar emb φ).symm.injective hval
          exact congrArg Sum.inr (Subtype.ext (Subtype.ext (Sum.inr.inj h1)))
    · have h' := (simGraft_inc_inl_iff Gs Gbar emb φ i u e).mp he
      cases hm : simGraft_edgeEquiv Gs Gbar emb φ e with
      | inl je =>
        rcases je with ⟨j, eⱼ⟩; rw [hm] at h'; rcases h' with ⟨rfl, hinc⟩
        refine ⟨Sum.inl ⟨eⱼ, hinc⟩, Subtype.ext ?_⟩
        change (simGraft_edgeEquiv Gs Gbar emb φ).symm (Sum.inl ⟨j, eⱼ⟩) = e
        rw [← hm, Equiv.symm_apply_apply]
      | inr e₀ =>
        rw [hm] at h'; rcases h' with ⟨he₀, hφ⟩
        refine ⟨Sum.inr ⟨⟨e₀, he₀⟩, hφ⟩, Subtype.ext ?_⟩
        change (simGraft_edgeEquiv Gs Gbar emb φ).symm (Sum.inr e₀) = e
        rw [← hm, Equiv.symm_apply_apply]
  rw [← Fintype.card_of_bijective hf_bij, Fintype.card_sum]
  congr 1
  · rw [Fintype.card_subtype]; congr 1; ext e; simp [ConcreteDiagram.mem_incEdges]
  · rw [Fintype.card_subtype]

/-- Arity of an un-cut vertex `w` of `Gbar` is unchanged in `simGraft`. -/
theorem simGraft_arity_inr (w : { w : Fin Gbar.nv // ∀ i : Fin n, w ≠ emb i }) :
    (simGraft Gs Gbar emb φ).arity ((simGraft_vertexEquiv Gs Gbar emb φ).symm (Sum.inr w)) =
      Gbar.arity w.1 := by
  classical
  rw [ConcreteDiagram.arity_eq_card_incEdges, ConcreteDiagram.arity_eq_card_incEdges]
  let S := { e : Fin Gbar.ne // Gbar.graph.Inc e w.1 }
  let T := { e : Fin (simGraft Gs Gbar emb φ).ne //
    (simGraft Gs Gbar emb φ).graph.Inc e
      ((simGraft_vertexEquiv Gs Gbar emb φ).symm (Sum.inr w)) }
  have h1 : ((simGraft Gs Gbar emb φ).incEdges
      ((simGraft_vertexEquiv Gs Gbar emb φ).symm (Sum.inr w))).card = Fintype.card T := by
    rw [Fintype.card_subtype]; congr 1; ext e; simp [ConcreteDiagram.mem_incEdges]
  have h2 : (Gbar.incEdges w.1).card = Fintype.card S := by
    rw [Fintype.card_subtype]; congr 1; ext e; simp [ConcreteDiagram.mem_incEdges]
  rw [h1, h2]
  let f : S → T := fun ⟨e₀, hinc⟩ ↦
    ⟨(simGraft_edgeEquiv Gs Gbar emb φ).symm (Sum.inr e₀),
      (simGraft_inc_inr_iff Gs Gbar emb φ w _).mpr (by
        rw [Equiv.apply_symm_apply]; exact hinc)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ Subtype.ext (Sum.inr.inj
      ((simGraft_edgeEquiv Gs Gbar emb φ).symm.injective (congrArg Subtype.val hab))),
      fun ⟨e, he⟩ ↦ ?_⟩
    have h' := (simGraft_inc_inr_iff Gs Gbar emb φ w e).mp he
    cases hm : simGraft_edgeEquiv Gs Gbar emb φ e with
    | inl _ => rw [hm] at h'; exact h'.elim
    | inr e₀ =>
      rw [hm] at h'
      refine ⟨⟨e₀, h'⟩, Subtype.ext ?_⟩
      change (simGraft_edgeEquiv Gs Gbar emb φ).symm (Sum.inr e₀) = e
      rw [← hm, Equiv.symm_apply_apply]
  exact (Fintype.card_of_bijective hf_bij).symm

/-- Exact raw multi-index of `simGraft Gs Gbar emb φ`. -/
theorem simGraft_countingMapRaw :
    (simGraft Gs Gbar emb φ).countingMapRaw =
      (∑ i : Fin n, ∑ u : Fin (Gs i).nv,
        Finsupp.single ((Gs i).arity u +
          (Finset.univ.filter fun e : Gbar.incEdges (emb i) ↦ φ i e = u).card) 1) +
      (Gbar.countingMapRaw - ∑ i : Fin n, Finsupp.single (Gbar.arity (emb i)) 1) := by
  classical
  rw [ConcreteDiagram.countingMapRaw_def,
    Fintype.sum_equiv (simGraft_vertexEquiv Gs Gbar emb φ) _
      (fun x ↦ Finsupp.single ((simGraft Gs Gbar emb φ).arity
        ((simGraft_vertexEquiv Gs Gbar emb φ).symm x)) 1) (fun _ ↦ by simp),
    Fintype.sum_sum_type, Fintype.sum_sigma]
  have h1 : (∑ i : Fin n, ∑ u : Fin (Gs i).nv,
      Finsupp.single ((simGraft Gs Gbar emb φ).arity
        ((simGraft_vertexEquiv Gs Gbar emb φ).symm (Sum.inl ⟨i, u⟩))) 1) =
      ∑ i : Fin n, ∑ u : Fin (Gs i).nv,
        Finsupp.single ((Gs i).arity u +
          (Finset.univ.filter fun e : Gbar.incEdges (emb i) ↦ φ i e = u).card) 1 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [simGraft_arity_inl]
  have h2 : (∑ w : { w : Fin Gbar.nv // ∀ i : Fin n, w ≠ emb i },
      Finsupp.single ((simGraft Gs Gbar emb φ).arity
        ((simGraft_vertexEquiv Gs Gbar emb φ).symm (Sum.inr w))) 1) +
      (∑ i : Fin n, Finsupp.single (Gbar.arity (emb i)) 1) = Gbar.countingMapRaw := by
    rw [ConcreteDiagram.countingMapRaw_def, Finset.sum_congr rfl fun w _ ↦ by
      rw [simGraft_arity_inr]]
    let ePart : { w : Fin Gbar.nv // ∀ i : Fin n, w ≠ emb i } ⊕ Fin n ≃ Fin Gbar.nv :=
      { toFun := fun s ↦ match s with | Sum.inl w => w.1 | Sum.inr i => emb i
        invFun := fun v ↦
          if h : ∃ i : Fin n, v = emb i then Sum.inr h.choose
          else Sum.inl ⟨v, fun i hi ↦ h ⟨i, hi⟩⟩
        left_inv := fun s ↦ by
          cases s with
          | inl w =>
            dsimp only; split_ifs with h
            · exact absurd h.choose_spec (w.2 h.choose)
            · rfl
          | inr i =>
            dsimp only; split_ifs with h
            · exact congrArg Sum.inr (emb.injective h.choose_spec.symm)
            · exact absurd ⟨i, rfl⟩ h
        right_inv := fun v ↦ by
          dsimp only; split_ifs with h
          · exact h.choose_spec.symm
          · rfl }
    have hsum := Fintype.sum_equiv ePart
      (fun s ↦ Finsupp.single (Gbar.arity (ePart s)) 1)
      (fun v ↦ Finsupp.single (Gbar.arity v) 1) (fun _ ↦ rfl)
    rw [Fintype.sum_sum_type] at hsum; exact hsum
  rw [h1, ← h2, add_tsub_cancel_right]

end SimGraftAPI

/-- Transport of simultaneous grafting along isomorphisms of the inserted and base diagrams. -/
noncomputable def simGraft_congrIso {n : ℕ} {Gs₁ Gs₂ : Fin n → ConcreteDiagram}
    {Gbar₁ Gbar₂ : ConcreteDiagram} (σ : Equiv.Perm (Fin n))
    (α : (j : Fin n) → DiagramIso (Gs₁ (σ.symm j)) (Gs₂ j))
    (β : DiagramIso Gbar₁ Gbar₂) (emb : Fin n ↪ Fin Gbar₁.nv)
    (φ : SimGraftAttach Gs₁ Gbar₁ emb) :
    let emb₂ : Fin n ↪ Fin Gbar₂.nv := (σ.symm.toEmbedding.trans emb).trans
      (DiagramIso.vEquiv β).toEmbedding
    let φ₂ : SimGraftAttach Gs₂ Gbar₂ emb₂ := fun j ⟨e₂, he₂⟩ ↦
      DiagramIso.vEquiv (α j)
        (φ (σ.symm j) ⟨(DiagramIso.eEquiv β).symm e₂, Gbar₁.mem_incEdges.mpr <|
          (DiagramIso.map_inc_fin_iff β ((DiagramIso.eEquiv β).symm e₂) (emb (σ.symm j))).mp
            (by simpa [emb₂] using Gbar₂.mem_incEdges.mp he₂)⟩)
    DiagramIso (simGraft Gs₁ Gbar₁ emb φ) (simGraft Gs₂ Gbar₂ emb₂ φ₂) := by
  intro emb₂ φ₂
  have houtM : ∀ w : Fin Gbar₁.nv,
      (∀ i : Fin n, w ≠ emb i) ↔ (∀ j : Fin n, DiagramIso.vEquiv β w ≠ emb₂ j) := fun w ↦
    ⟨fun h j hj ↦ h (σ.symm j) ((DiagramIso.vEquiv β).injective hj),
      fun h i hi ↦ h (σ i) (by simp [emb₂, hi])⟩
  let vLeft : (Σ i : Fin n, Fin (Gs₁ i).nv) ≃ (Σ j : Fin n, Fin (Gs₂ j).nv) :=
    { toFun := fun ⟨i, u⟩ ↦ ⟨σ i, DiagramIso.vEquiv (α (σ i)) ((σ.symm_apply_apply i).symm ▸ u)⟩
      invFun := fun ⟨j, u'⟩ ↦ ⟨σ.symm j, (DiagramIso.vEquiv (α j)).symm u'⟩
      left_inv := fun ⟨i, u⟩ ↦ by
        apply Sigma.ext (σ.symm_apply_apply i)
        simp only [Equiv.symm_apply_apply]
        have h : ∀ (k : Fin n) (hk : k = i), HEq (hk.symm ▸ u : Fin (Gs₁ k).nv) u := by
          rintro _ rfl; rfl
        exact h (σ.symm (σ i)) (σ.symm_apply_apply i)
      right_inv := fun ⟨j, u'⟩ ↦ by
        apply Sigma.ext (σ.apply_symm_apply j)
        have h : ∀ (k : Fin n) (hk : k = j) (h2 : σ.symm k = σ.symm j),
            HEq (DiagramIso.vEquiv (α k) (h2.symm ▸ (DiagramIso.vEquiv (α j)).symm u')) u' := by
          rintro _ rfl _; simp
        exact h (σ (σ.symm j)) (σ.apply_symm_apply j) (σ.symm_apply_apply (σ.symm j)) }
  let eLeft : (Σ i : Fin n, Fin (Gs₁ i).ne) ≃ (Σ j : Fin n, Fin (Gs₂ j).ne) :=
    { toFun := fun ⟨i, e⟩ ↦ ⟨σ i, DiagramIso.eEquiv (α (σ i)) ((σ.symm_apply_apply i).symm ▸ e)⟩
      invFun := fun ⟨j, e'⟩ ↦ ⟨σ.symm j, (DiagramIso.eEquiv (α j)).symm e'⟩
      left_inv := fun ⟨i, e⟩ ↦ by
        apply Sigma.ext (σ.symm_apply_apply i)
        simp only [Equiv.symm_apply_apply]
        have h : ∀ (k : Fin n) (hk : k = i), HEq (hk.symm ▸ e : Fin (Gs₁ k).ne) e := by
          rintro _ rfl; rfl
        exact h (σ.symm (σ i)) (σ.symm_apply_apply i)
      right_inv := fun ⟨j, e'⟩ ↦ by
        apply Sigma.ext (σ.apply_symm_apply j)
        have h : ∀ (k : Fin n) (hk : k = j) (h2 : σ.symm k = σ.symm j),
            HEq (DiagramIso.eEquiv (α k) (h2.symm ▸ (DiagramIso.eEquiv (α j)).symm e')) e' := by
          rintro _ rfl _; simp
        exact h (σ (σ.symm j)) (σ.apply_symm_apply j) (σ.symm_apply_apply (σ.symm j)) }
  let vRaw : SimGraftVertex Gs₁ Gbar₁ emb ≃ SimGraftVertex Gs₂ Gbar₂ emb₂ :=
    Equiv.sumCongr vLeft (Equiv.subtypeEquiv (DiagramIso.vEquiv β) houtM)
  let eRaw : SimGraftEdge Gs₁ Gbar₁ ≃ SimGraftEdge Gs₂ Gbar₂ :=
    Equiv.sumCongr eLeft (DiagramIso.eEquiv β)
  let vE := (simGraft_vertexEquiv Gs₁ Gbar₁ emb φ).trans
    (vRaw.trans (simGraft_vertexEquiv Gs₂ Gbar₂ emb₂ φ₂).symm)
  let eE := (simGraft_edgeEquiv Gs₁ Gbar₁ emb φ).trans
    (eRaw.trans (simGraft_edgeEquiv Gs₂ Gbar₂ emb₂ φ₂).symm)
  have hend : ∀ (e₀ : Fin Gbar₁.ne) (x : Fin Gbar₁.nv) (hx : Gbar₁.graph.Inc e₀ x),
      vRaw (simGraftEndpoint Gs₁ Gbar₁ emb φ e₀ x hx) =
        simGraftEndpoint Gs₂ Gbar₂ emb₂ φ₂ (DiagramIso.eEquiv β e₀) (DiagramIso.vEquiv β x)
          ((DiagramIso.map_inc_fin_iff β e₀ x).mpr hx) := by
    intro e₀ x hx
    by_cases h : ∃ i : Fin n, x = emb i
    · obtain ⟨i, rfl⟩ := h; rw [simGraftEndpoint_of_eq hx]
      have hemb : DiagramIso.vEquiv β (emb i) = emb₂ (σ i) := by simp [emb₂]
      have hcast : ∀ (y : Fin Gbar₂.nv) (hy : Gbar₂.graph.Inc (DiagramIso.eEquiv β e₀) y)
          (hyeq : y = emb₂ (σ i)),
          simGraftEndpoint Gs₂ Gbar₂ emb₂ φ₂ (DiagramIso.eEquiv β e₀) y hy =
            Sum.inl ⟨σ i, φ₂ (σ i) ⟨DiagramIso.eEquiv β e₀,
              Gbar₂.mem_incEdges.mpr (hyeq ▸ hy)⟩⟩ := by
        rintro _ hy rfl; exact simGraftEndpoint_of_eq hy
      rw [hcast _ _ hemb]
      simp only [vRaw, Equiv.sumCongr_apply, Sum.map_inl, vLeft, Equiv.coe_fn_mk, φ₂]
      congr 3
      have harg : ∀ (k : Fin n) (hk : k = i) (hinc : (DiagramIso.eEquiv β).symm
            (DiagramIso.eEquiv β e₀) ∈ Gbar₁.incEdges (emb k)),
          (hk.symm ▸ φ i ⟨e₀, Gbar₁.mem_incEdges.mpr hx⟩ : Fin (Gs₁ k).nv) =
            φ k ⟨(DiagramIso.eEquiv β).symm (DiagramIso.eEquiv β e₀), hinc⟩ := by
        rintro _ rfl _; simp only [Equiv.symm_apply_apply]
      exact harg (σ.symm (σ i)) (σ.symm_apply_apply i) _
    · push Not at h; rw [simGraftEndpoint_of_ne hx h, simGraftEndpoint_of_ne _ ((houtM x).mp h)]
      rfl
  refine DiagramIso.mkFin vE eE fun e a b ↦ ?_
  rw [simGraft_isLink_iff, simGraft_isLink_iff]
  have heEq : simGraft_edgeEquiv Gs₂ Gbar₂ emb₂ φ₂ (eE e) =
      eRaw (simGraft_edgeEquiv Gs₁ Gbar₁ emb φ e) := by simp [eE]
  have haEq : simGraft_vertexEquiv Gs₂ Gbar₂ emb₂ φ₂ (vE a) =
      vRaw (simGraft_vertexEquiv Gs₁ Gbar₁ emb φ a) := by simp [vE]
  have hbEq : simGraft_vertexEquiv Gs₂ Gbar₂ emb₂ φ₂ (vE b) =
      vRaw (simGraft_vertexEquiv Gs₁ Gbar₁ emb φ b) := by simp [vE]
  rw [heEq, haEq, hbEq]
  cases simGraft_edgeEquiv Gs₁ Gbar₁ emb φ e with
  | inl ie =>
    rcases ie with ⟨i, eᵢ⟩
    let e_k : Fin (Gs₁ (σ.symm (σ i))).ne := (σ.symm_apply_apply i).symm ▸ eᵢ
    change (∃ u v : Fin (Gs₁ i).nv, (Gs₁ i).graph.IsLink eᵢ u v ∧
        simGraft_vertexEquiv Gs₁ Gbar₁ emb φ a = Sum.inl ⟨i, u⟩ ∧
        simGraft_vertexEquiv Gs₁ Gbar₁ emb φ b = Sum.inl ⟨i, v⟩) ↔
      (∃ u' v' : Fin (Gs₂ (σ i)).nv,
        (Gs₂ (σ i)).graph.IsLink (DiagramIso.eEquiv (α (σ i)) e_k) u' v' ∧
        vRaw (simGraft_vertexEquiv Gs₁ Gbar₁ emb φ a) = Sum.inl ⟨σ i, u'⟩ ∧
        vRaw (simGraft_vertexEquiv Gs₁ Gbar₁ emb φ b) = Sum.inl ⟨σ i, v'⟩)
    have hlink_tr : ∀ (u v : Fin (Gs₁ i).nv),
        (Gs₁ i).graph.IsLink eᵢ u v ↔
          (Gs₁ (σ.symm (σ i))).graph.IsLink e_k
            ((σ.symm_apply_apply i).symm ▸ u) ((σ.symm_apply_apply i).symm ▸ v) := by
      intro u v
      have h : ∀ (k : Fin n) (hk : k = i),
          (Gs₁ i).graph.IsLink eᵢ u v ↔
            (Gs₁ k).graph.IsLink (hk.symm ▸ eᵢ) (hk.symm ▸ u) (hk.symm ▸ v) := by
        rintro _ rfl; rfl
      exact h (σ.symm (σ i)) (σ.symm_apply_apply i)
    constructor
    · rintro ⟨u, v, huv, ha, hb⟩
      refine ⟨DiagramIso.vEquiv (α (σ i)) ((σ.symm_apply_apply i).symm ▸ u),
        DiagramIso.vEquiv (α (σ i)) ((σ.symm_apply_apply i).symm ▸ v),
        (DiagramIso.map_isLink_fin_iff (α (σ i)) _ _ _).mpr ((hlink_tr u v).mp huv), ?_, ?_⟩
      · rw [ha]; rfl
      · rw [hb]; rfl
    · rintro ⟨u', v', huv', ha, hb⟩
      let u₀ := (DiagramIso.vEquiv (α (σ i))).symm u'
      let v₀ := (DiagramIso.vEquiv (α (σ i))).symm v'
      have huv₀ : (Gs₁ (σ.symm (σ i))).graph.IsLink e_k u₀ v₀ :=
        (DiagramIso.map_isLink_fin_iff (α (σ i)) e_k u₀ v₀).mp (by simpa [u₀, v₀] using huv')
      let u : Fin (Gs₁ i).nv := (σ.symm_apply_apply i) ▸ u₀
      let v : Fin (Gs₁ i).nv := (σ.symm_apply_apply i) ▸ v₀
      have hsymm : ∀ {k : Fin n} (hk : k = i) (w : Fin (Gs₁ k).nv),
          hk.symm ▸ (hk ▸ w) = w := by rintro _ rfl _; rfl
      have huv : (Gs₁ i).graph.IsLink eᵢ u v := by
        rw [hlink_tr]; dsimp only [u, v]
        rw [hsymm (σ.symm_apply_apply i) u₀, hsymm (σ.symm_apply_apply i) v₀]
        exact huv₀
      refine ⟨u, v, huv, vRaw.injective ?_, vRaw.injective ?_⟩
      · rw [ha]
        simp only [vRaw, Equiv.sumCongr_apply, Sum.map_inl, vLeft, Equiv.coe_fn_mk, u]
        rw [hsymm (σ.symm_apply_apply i) u₀]; simp [u₀]
      · rw [hb]
        simp only [vRaw, Equiv.sumCongr_apply, Sum.map_inl, vLeft, Equiv.coe_fn_mk, v]
        rw [hsymm (σ.symm_apply_apply i) v₀]; simp [v₀]
  | inr e₀ =>
    change (∃ x y, ∃ hxy : Gbar₁.graph.IsLink e₀ x y, _ ∧ _) ↔
      (∃ x' y', ∃ hxy' : Gbar₂.graph.IsLink (DiagramIso.eEquiv β e₀) x' y', _ ∧ _)
    constructor
    · rintro ⟨x, y, hxy, ha, hb⟩
      exact ⟨DiagramIso.vEquiv β x, DiagramIso.vEquiv β y,
        (DiagramIso.map_isLink_fin_iff β e₀ x y).mpr hxy, by rw [ha, hend], by rw [hb, hend]⟩
    · rintro ⟨x', y', hxy', ha, hb⟩
      let x := (DiagramIso.vEquiv β).symm x'; let y := (DiagramIso.vEquiv β).symm y'
      have hxy : Gbar₁.graph.IsLink e₀ x y :=
        (DiagramIso.map_isLink_fin_iff β e₀ x y).mp (by simpa [x, y] using hxy')
      have hend_c : ∀ {a₁ a₂ : Fin Gbar₂.nv} (ha₁ : Gbar₂.graph.Inc (DiagramIso.eEquiv β e₀) a₁)
          (ha₂ : Gbar₂.graph.Inc (DiagramIso.eEquiv β e₀) a₂) (_ : a₁ = a₂),
          simGraftEndpoint Gs₂ Gbar₂ emb₂ φ₂ (DiagramIso.eEquiv β e₀) a₁ ha₁ =
            simGraftEndpoint Gs₂ Gbar₂ emb₂ φ₂ (DiagramIso.eEquiv β e₀) a₂ ha₂ := by
        rintro _ _ _ _ rfl; rfl
      refine ⟨x, y, hxy, vRaw.injective ?_, vRaw.injective ?_⟩
      · rw [ha, hend]; exact hend_c hxy'.inc_left _ (Equiv.apply_symm_apply _ x').symm
      · rw [hb, hend]; exact hend_c hxy'.inc_right _ (Equiv.apply_symm_apply _ y').symm

/-! ### Single Vertex Cut, Grafting, and Simultaneous Insertion -/

/-- A trunk `C_v(G)` obtained by cutting vertex `v` out of `G`. -/
structure Trunk where
  /-- Base concrete diagram before cutting. -/
  base : ConcreteDiagram
  /-- Vertex cut out of `base`. -/
  cut : Fin base.nv

/-- Cut vertex operator `C_v(G)`. -/
def cutVertex (G : ConcreteDiagram) (v : Fin G.nv) : Trunk := ⟨G, v⟩

/-- Unfolding lemma for `cutVertex`. -/
theorem cutVertex_def (G : ConcreteDiagram) (v : Fin G.nv) : cutVertex G v = ⟨G, v⟩ := by rfl

/-- Free legs (half-edges) of a trunk `T = C_v(G)`. -/
@[expose] noncomputable def Trunk.freeLegs (T : Trunk) : Finset (Fin T.base.ne) :=
  T.base.incEdges T.cut

/-- Unfolding lemma for `Trunk.freeLegs`. -/
theorem Trunk.freeLegs_def (T : Trunk) : T.freeLegs = T.base.incEdges T.cut := by rfl

/-- Half-edge attachment map `\mathfrak{L}_T` sending each free leg to its surviving endpoint. -/
noncomputable def Trunk.attachMap (T : Trunk) (l : T.freeLegs) : Fin T.base.nv :=
  (T.base.mem_incEdges.mp l.2).other

/-- Unfolding lemma for `Trunk.attachMap`. -/
theorem Trunk.attachMap_def (T : Trunk) (l : T.freeLegs) :
    T.attachMap l = (T.base.mem_incEdges.mp l.2).other := by rfl

/-- Every free leg attaches to a vertex distinct from the cut vertex. -/
theorem Trunk.attachMap_ne_cut (T : Trunk) (l : T.freeLegs) : T.attachMap l ≠ T.cut :=
  (T.base.ne_of_isLink (T.base.mem_incEdges.mp l.2).isLink_other).symm

/-- Single grafting `\mathcal{G}(T, G₁)` of `G₁` onto a trunk `T = C_v(G₂)`. -/
noncomputable def graftTrunk (T : Trunk) (G₁ : ConcreteDiagram) : DiagramForestAlg :=
  let emb : Fin 1 ↪ Fin T.base.nv := ⟨fun _ ↦ T.cut, fun a b _ ↦ Subsingleton.elim a b⟩
  ∑ φ : SimGraftAttach (fun _ : Fin 1 ↦ G₁) T.base emb,
    MvPolynomial.X (simGraft (fun _ : Fin 1 ↦ G₁) T.base emb φ).toFeynmanDiagram

/-- Unfolding lemma for `graftTrunk`. -/
theorem graftTrunk_def (T : Trunk) (G₁ : ConcreteDiagram) :
    graftTrunk T G₁ =
      let emb : Fin 1 ↪ Fin T.base.nv := ⟨fun _ ↦ T.cut, fun a b _ ↦ Subsingleton.elim a b⟩
      ∑ φ : SimGraftAttach (fun _ : Fin 1 ↦ G₁) T.base emb,
        MvPolynomial.X (simGraft (fun _ : Fin 1 ↦ G₁) T.base emb φ).toFeynmanDiagram := by rfl

/-- Concrete single insertion `G₁ \triangleright G₂ = \sum_v \mathcal{G}(C_v(G₂), G₁)`. -/
noncomputable def concreteInsertF (G₁ G₂ : ConcreteDiagram) : DiagramForestAlg :=
  ∑ v : Fin G₂.nv, graftTrunk (cutVertex G₂ v) G₁

/-- Unfolding lemma for `concreteInsertF`. -/
theorem concreteInsertF_def (G₁ G₂ : ConcreteDiagram) :
    concreteInsertF G₁ G₂ = ∑ v : Fin G₂.nv, graftTrunk (cutVertex G₂ v) G₁ := by rfl

/-- Concrete simultaneous insertion of `Gs : Fin n → ConcreteDiagram` into `Gbar`. -/
noncomputable def concreteSimInsertF {n : ℕ} (Gs : Fin n → ConcreteDiagram)
    (Gbar : ConcreteDiagram) : DiagramForestAlg :=
  ∑ emb : Fin n ↪ Fin Gbar.nv,
    ∑ φ : SimGraftAttach Gs Gbar emb,
      MvPolynomial.X (simGraft Gs Gbar emb φ).toFeynmanDiagram

/-- Unfolding lemma for `concreteSimInsertF`. -/
theorem concreteSimInsertF_def {n : ℕ} (Gs : Fin n → ConcreteDiagram) (Gbar : ConcreteDiagram) :
    concreteSimInsertF Gs Gbar =
      ∑ emb : Fin n ↪ Fin Gbar.nv,
        ∑ φ : SimGraftAttach Gs Gbar emb,
          MvPolynomial.X (simGraft Gs Gbar emb φ).toFeynmanDiagram := by rfl

/-- Single concrete insertion equals `n = 1` simultaneous insertion. -/
theorem concreteInsertF_eq_concreteSimInsertF (G₁ G₂ : ConcreteDiagram) :
    concreteInsertF G₁ G₂ = concreteSimInsertF (fun _ : Fin 1 ↦ G₁) G₂ := by
  let e : Fin G₂.nv ≃ (Fin 1 ↪ Fin G₂.nv) :=
    ⟨fun v ↦ ⟨fun _ ↦ v, fun a b _ ↦ Subsingleton.elim a b⟩, fun emb ↦ emb 0,
      fun _ ↦ rfl, fun emb ↦ by ext i; rw [Subsingleton.elim i 0]; rfl⟩
  rw [concreteInsertF, concreteSimInsertF]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- `concreteSimInsertF` is invariant under diagram isomorphisms and tuple permutations. -/
theorem concreteSimInsertF_congrIso {n : ℕ} {Gs₁ Gs₂ : Fin n → ConcreteDiagram}
    {Gbar₁ Gbar₂ : ConcreteDiagram} (σ : Equiv.Perm (Fin n))
    (α : (j : Fin n) → DiagramIso (Gs₁ (σ.symm j)) (Gs₂ j)) (β : DiagramIso Gbar₁ Gbar₂) :
    concreteSimInsertF Gs₁ Gbar₁ = concreteSimInsertF Gs₂ Gbar₂ := by
  rw [concreteSimInsertF, concreteSimInsertF]
  let eEmb : (Fin n ↪ Fin Gbar₁.nv) ≃ (Fin n ↪ Fin Gbar₂.nv) :=
    ⟨fun emb ↦ (σ.symm.toEmbedding.trans emb).trans (DiagramIso.vEquiv β).toEmbedding,
      fun emb ↦ (σ.toEmbedding.trans emb).trans (DiagramIso.vEquiv β).symm.toEmbedding,
      fun emb ↦ by ext i; simp, fun emb ↦ by ext i; simp⟩
  refine Fintype.sum_equiv eEmb _ _ fun emb ↦ ?_
  let ePhi : SimGraftAttach Gs₁ Gbar₁ emb ≃ SimGraftAttach Gs₂ Gbar₂ (eEmb emb) :=
    { toFun := fun φ j ⟨e₂, he₂⟩ ↦
        DiagramIso.vEquiv (α j)
          (φ (σ.symm j) ⟨(DiagramIso.eEquiv β).symm e₂, Gbar₁.mem_incEdges.mpr <|
            (DiagramIso.map_inc_fin_iff β ((DiagramIso.eEquiv β).symm e₂) (emb (σ.symm j))).mp
              (by simpa [eEmb] using Gbar₂.mem_incEdges.mp he₂)⟩)
      invFun := fun φ₂ i ⟨e₁, he₁⟩ ↦
        have hinc₂ : Gbar₂.graph.Inc (DiagramIso.eEquiv β e₁) (eEmb emb (σ i)) := by
          simpa [eEmb] using (DiagramIso.map_inc_fin_iff β e₁ (emb i)).mpr
            (Gbar₁.mem_incEdges.mp he₁)
        (σ.symm_apply_apply i) ▸
          (DiagramIso.vEquiv (α (σ i))).symm
            (φ₂ (σ i) ⟨DiagramIso.eEquiv β e₁, Gbar₂.mem_incEdges.mpr hinc₂⟩)
      left_inv := fun φ ↦ by
        funext i ⟨e₁, he₁⟩; dsimp only
        simp only [Equiv.symm_apply_apply]
        have harg : ∀ (k : Fin n) (hk : k = i) (hinc : e₁ ∈ Gbar₁.incEdges (emb k)),
            (hk ▸ φ k ⟨e₁, hinc⟩ : Fin (Gs₁ i).nv) = φ i ⟨e₁, he₁⟩ := by
          rintro _ rfl _; rfl
        exact harg (σ.symm (σ i)) (σ.symm_apply_apply i) _
      right_inv := fun φ₂ ↦ by
        funext j ⟨e₂, he₂⟩; dsimp only
        have harg : ∀ (k : Fin n) (hk : k = j) (h2 : σ.symm k = σ.symm j)
            (hinc : DiagramIso.eEquiv β ((DiagramIso.eEquiv β).symm e₂) ∈
              Gbar₂.incEdges (eEmb emb k)),
            DiagramIso.vEquiv (α j) (h2 ▸ (DiagramIso.vEquiv (α k)).symm
              (φ₂ k ⟨DiagramIso.eEquiv β ((DiagramIso.eEquiv β).symm e₂), hinc⟩)) =
              φ₂ j ⟨e₂, he₂⟩ := by
          rintro _ rfl h2 _; cases h2; simp only [Equiv.apply_symm_apply]
        exact harg (σ (σ.symm j)) (σ.apply_symm_apply j) (σ.symm_apply_apply (σ.symm j)) _ }
  refine Fintype.sum_equiv ePhi _ _ fun φ ↦ ?_
  exact congrArg MvPolynomial.X (ConcreteDiagram.toFeynmanDiagram_eq_iff.mpr
    ⟨simGraft_congrIso σ α β emb φ⟩)

/-- Underlying multiset of connected diagrams in a diagram forest. -/
def forestToMultisetF (F : DiagramForest) : Multiset FeynmanDiagram :=
  F.sum fun Γ c ↦ Multiset.replicate c Γ

/-- Unfolding lemma for `forestToMultisetF`. -/
theorem forestToMultisetF_def (F : DiagramForest) :
    forestToMultisetF F = F.sum fun Γ c ↦ Multiset.replicate c Γ := by rfl

@[simp] theorem forestToMultisetF_zero : forestToMultisetF 0 = 0 := by simp [forestToMultisetF]

@[simp] theorem forestToMultisetF_single (Γ : FeynmanDiagram) (c : ℕ) :
    forestToMultisetF (Finsupp.single Γ c) = Multiset.replicate c Γ :=
  Finsupp.sum_single_index (Multiset.replicate_zero Γ)

@[simp] theorem forestToMultisetF_add (F₁ F₂ : DiagramForest) :
    forestToMultisetF (F₁ + F₂) = forestToMultisetF F₁ + forestToMultisetF F₂ :=
  Finsupp.sum_add_index' (fun _ ↦ Multiset.replicate_zero _)
    (fun _ _ _ ↦ Multiset.replicate_add _ _ _)

/-- Total number of connected components (with multiplicity) of a diagram forest. -/
def forestCardF (F : DiagramForest) : ℕ := F.sum fun _ c ↦ c

/-- Unfolding lemma for `forestCardF`. -/
theorem forestCardF_def (F : DiagramForest) : forestCardF F = F.sum fun _ c ↦ c := by rfl

@[simp] theorem forestCardF_zero : forestCardF 0 = 0 := by simp [forestCardF]
@[simp] theorem forestCardF_single (Γ : FeynmanDiagram) (c : ℕ) :
    forestCardF (Finsupp.single Γ c) = c := by simp [forestCardF]
@[simp] theorem forestCardF_add (F₁ F₂ : DiagramForest) :
    forestCardF (F₁ + F₂) = forestCardF F₁ + forestCardF F₂ :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Mapping `countingMap` over `forestToMultisetF F` yields
`forestToMultiset (forestCountingMap F)`. -/
theorem map_countingMap_forestToMultisetF (F : DiagramForest) :
    (forestToMultisetF F).map countingMap = forestToMultiset (forestCountingMap F) := by
  classical
  induction F using Finsupp.induction with
  | zero => simp
  | single_add Γ c F _ _ ih =>
    rw [forestToMultisetF_add, forestToMultisetF_single, Multiset.map_add, Multiset.map_replicate,
      ih, map_add, forestCountingMap_single, forestToMultiset_add, forestToMultiset_single]

private theorem concreteSimInsertF_cast {n m : ℕ} (h : n = m) (Gs : Fin m → ConcreteDiagram)
    (Gbar : ConcreteDiagram) :
    concreteSimInsertF (fun i : Fin n ↦ Gs (i.cast h)) Gbar = concreteSimInsertF Gs Gbar := by
  subst h; rfl

/-- Permutation invariance of `concreteSimInsertF` on ordered lists of diagram classes. -/
theorem concreteSimInsertF_eq_of_perm {L₁ L₂ : List FeynmanDiagram} (h : L₁.Perm L₂)
    (Gbar : ConcreteDiagram) :
    concreteSimInsertF (fun i : Fin L₁.length ↦ (L₁.get i).out) Gbar =
      concreteSimInsertF (fun i : Fin L₂.length ↦ (L₂.get i).out) Gbar := by
  obtain ⟨e, he⟩ := exists_equiv_of_list_perm h
  have hlen : L₁.length = L₂.length := h.length_eq
  let σ : Equiv.Perm (Fin L₁.length) := e.trans (finCongr hlen.symm)
  calc concreteSimInsertF (fun i : Fin L₁.length ↦ (L₁.get i).out) Gbar
      = concreteSimInsertF (fun j : Fin L₁.length ↦ (L₂.get (j.cast hlen)).out) Gbar := by
        refine concreteSimInsertF_congrIso σ (fun j ↦ ?_) (Graph.Iso.refl Gbar.graph)
        have hEq : L₁.get (σ.symm j) = L₂.get (j.cast hlen) := by simpa [σ] using he (σ.symm j)
        exact Classical.choice (ConcreteDiagram.toFeynmanDiagram_eq_iff.mp (by
          rw [FeynmanDiagram.out_eq, FeynmanDiagram.out_eq, hEq]))
    _ = concreteSimInsertF (fun i : Fin L₂.length ↦ (L₂.get i).out) Gbar :=
        concreteSimInsertF_cast hlen (fun i : Fin L₂.length ↦ (L₂.get i).out) Gbar

/-- Simultaneous insertion along an ordered list of diagram classes into a `FeynmanDiagram`. -/
noncomputable def simInsertListF (L : List FeynmanDiagram) : FeynmanDiagram → DiagramForestAlg :=
  FeynmanDiagram.lift (fun Gbar ↦ concreteSimInsertF (fun i : Fin L.length ↦ (L.get i).out) Gbar)
    fun _ _ ⟨β⟩ ↦ concreteSimInsertF_congrIso (Equiv.refl _)
      (fun j ↦ Graph.Iso.refl ((L.get j).out).graph) β

@[simp] theorem simInsertListF_mk (L : List FeynmanDiagram) (Gbar : ConcreteDiagram) :
    simInsertListF L Gbar.toFeynmanDiagram =
      concreteSimInsertF (fun i : Fin L.length ↦ (L.get i).out) Gbar :=
  FeynmanDiagram.lift_mk _ _ Gbar

/-- Unrestricted simultaneous insertion `F \star_\mathbf{F} \bar\Gamma`. -/
noncomputable def simInsertFFull (F : DiagramForest) (Γbar : FeynmanDiagram) : DiagramForestAlg :=
  Quot.liftOn (forestToMultisetF F) (fun L ↦ simInsertListF L Γbar) fun L₁ L₂ h ↦
    FeynmanDiagram.ind (p := fun Γ ↦ simInsertListF L₁ Γ = simInsertListF L₂ Γ)
      (fun Gbar ↦ by simp only [simInsertListF_mk]; exact concreteSimInsertF_eq_of_perm h Gbar) Γbar

/-- Evaluating `simInsertFFull` on any concrete tuple realizing `F` and concrete base `Gbar`. -/
theorem simInsertFFull_eq_concrete {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {F : DiagramForest} (hF : (List.ofFn (fun i ↦ (Gs i).toFeynmanDiagram) :
      Multiset FeynmanDiagram) = forestToMultisetF F) (Gbar : ConcreteDiagram) :
    simInsertFFull F Gbar.toFeynmanDiagram = concreteSimInsertF Gs Gbar := by
  let L := List.ofFn fun i ↦ (Gs i).toFeynmanDiagram
  have h1 : simInsertFFull F Gbar.toFeynmanDiagram =
      concreteSimInsertF (fun i : Fin L.length ↦ (L.get i).out) Gbar := by
    rw [simInsertFFull, ← hF]; exact simInsertListF_mk L Gbar
  have hlen : L.length = n := List.length_ofFn
  rw [h1]
  calc concreteSimInsertF (fun i : Fin L.length ↦ (L.get i).out) Gbar
      = concreteSimInsertF (fun i : Fin L.length ↦ Gs (i.cast hlen)) Gbar := by
        refine concreteSimInsertF_congrIso (Equiv.refl _) (fun j ↦ ?_) (Graph.Iso.refl Gbar.graph)
        refine Classical.choice (ConcreteDiagram.toFeynmanDiagram_eq_iff.mp ?_)
        rw [FeynmanDiagram.out_eq]
        change (List.ofFn fun i ↦ (Gs i).toFeynmanDiagram).get j =
          (Gs (j.cast hlen)).toFeynmanDiagram
        simp [Fin.cast]
    _ = concreteSimInsertF Gs Gbar := concreteSimInsertF_cast hlen Gs Gbar

/-- Single insertion product `\Gamma_1 \triangleright \Gamma_2`. -/
noncomputable def insertFFull (Γ₁ Γ₂ : FeynmanDiagram) : DiagramForestAlg :=
  simInsertFFull (Finsupp.single Γ₁ 1) Γ₂

/-- Unfolding lemma for `insertFFull`. -/
theorem insertFFull_def (Γ₁ Γ₂ : FeynmanDiagram) :
    insertFFull Γ₁ Γ₂ = simInsertFFull (Finsupp.single Γ₁ 1) Γ₂ := by rfl

/-- Evaluating `insertFFull` on concrete representatives equals `concreteInsertF`. -/
theorem insertFFull_mk (G₁ G₂ : ConcreteDiagram) :
    insertFFull G₁.toFeynmanDiagram G₂.toFeynmanDiagram = concreteInsertF G₁ G₂ := by
  rw [concreteInsertF_eq_concreteSimInsertF, insertFFull]
  exact simInsertFFull_eq_concrete (by simp [List.ofFn_succ]) G₂

/-- Empty-forest simultaneous insertion acts as identity on `MvPolynomial.X Γbar`. -/
@[simp] theorem simInsertFFull_zero (Γbar : FeynmanDiagram) :
    simInsertFFull 0 Γbar = MvPolynomial.X Γbar := by
  induction Γbar using FeynmanDiagram.ind with
  | _ Gbar =>
    rw [simInsertFFull_eq_concrete (Gs := Fin.elim0) (by simp), concreteSimInsertF]
    let e0 : Fin 0 ↪ Fin Gbar.nv := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
    let φ0 : SimGraftAttach Fin.elim0 Gbar e0 := fun i ↦ Fin.elim0 i
    let _ : Unique (Fin 0 ↪ Fin Gbar.nv) := ⟨⟨e0⟩, fun e ↦ by ext i; exact Fin.elim0 i⟩
    let _ : Unique (SimGraftAttach Fin.elim0 Gbar e0) :=
      ⟨⟨φ0⟩, fun φ ↦ by funext i; exact Fin.elim0 i⟩
    rw [Fintype.sum_unique, Fintype.sum_unique]
    change MvPolynomial.X (simGraft Fin.elim0 Gbar e0 φ0).toFeynmanDiagram = _
    refine congrArg MvPolynomial.X (ConcreteDiagram.toFeynmanDiagram_eq_iff.mpr ⟨?_⟩)
    let vRaw : SimGraftVertex Fin.elim0 Gbar e0 ≃ Fin Gbar.nv :=
      ⟨fun s ↦ match s with | Sum.inl p => Fin.elim0 p.1 | Sum.inr w => w.1,
        fun v ↦ Sum.inr ⟨v, fun i ↦ Fin.elim0 i⟩,
        fun s ↦ by cases s with | inl p => exact Fin.elim0 p.1 | inr _ => rfl, fun _ ↦ rfl⟩
    let eRaw : SimGraftEdge Fin.elim0 Gbar ≃ Fin Gbar.ne :=
      ⟨fun s ↦ match s with | Sum.inl p => Fin.elim0 p.1 | Sum.inr e => e, Sum.inr,
        fun s ↦ by cases s with | inl p => exact Fin.elim0 p.1 | inr _ => rfl, fun _ ↦ rfl⟩
    refine DiagramIso.mkFin ((simGraft_vertexEquiv _ _ _ _).trans vRaw)
      ((simGraft_edgeEquiv _ _ _ _).trans eRaw) fun e a b ↦ ?_
    rw [simGraft_isLink_iff]
    cases hm : simGraft_edgeEquiv Fin.elim0 Gbar e0 φ0 e with
    | inl p => exact Fin.elim0 p.1
    | inr e₀ =>
      simp only [Equiv.trans_apply]
      rw [hm]
      change (∃ x y, ∃ hxy : Gbar.graph.IsLink e₀ x y,
        simGraft_vertexEquiv Fin.elim0 Gbar e0 φ0 a =
          simGraftEndpoint Fin.elim0 Gbar e0 φ0 e₀ x hxy.inc_left ∧
        simGraft_vertexEquiv Fin.elim0 Gbar e0 φ0 b =
          simGraftEndpoint Fin.elim0 Gbar e0 φ0 e₀ y hxy.inc_right) ↔
        Gbar.graph.IsLink e₀ (vRaw (simGraft_vertexEquiv Fin.elim0 Gbar e0 φ0 a))
          (vRaw (simGraft_vertexEquiv Fin.elim0 Gbar e0 φ0 b))
      constructor
      · rintro ⟨x, y, hxy, ha, hb⟩
        rw [ha, hb, simGraftEndpoint_of_ne hxy.inc_left (fun i ↦ Fin.elim0 i),
          simGraftEndpoint_of_ne hxy.inc_right (fun i ↦ Fin.elim0 i)]
        exact hxy
      · intro hxy
        refine ⟨vRaw (simGraft_vertexEquiv Fin.elim0 Gbar e0 φ0 a),
          vRaw (simGraft_vertexEquiv Fin.elim0 Gbar e0 φ0 b), hxy, ?_, ?_⟩
        · rw [simGraftEndpoint_of_ne hxy.inc_left (fun i ↦ Fin.elim0 i)]
          exact (vRaw.left_inv _).symm
        · rw [simGraftEndpoint_of_ne hxy.inc_right (fun i ↦ Fin.elim0 i)]
          exact (vRaw.left_inv _).symm

/-- Number `I(F, \bar\Gamma, \Gamma)` of insertions of `F` into `\bar\Gamma` giving `\Gamma`. -/
noncomputable def insertCountFull (F : DiagramForest) (Γbar Γ : FeynmanDiagram) : ℕ := by
  classical
  let L := (Quot.exists_rep (forestToMultisetF F)).choose
  exact ∑ emb : Fin L.length ↪ Fin Γbar.out.nv,
    Fintype.card { φ : SimGraftAttach (fun i : Fin L.length ↦ (L.get i).out) Γbar.out emb //
      (simGraft (fun i : Fin L.length ↦ (L.get i).out) Γbar.out emb φ).toFeynmanDiagram = Γ }

/-- Coefficient of `simInsertFFull F Γbar` at a single diagram equals the insertion count. -/
theorem coeff_simInsertFFull_single {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {F : DiagramForest} (hF : (List.ofFn (fun i ↦ (Gs i).toFeynmanDiagram) :
      Multiset FeynmanDiagram) = forestToMultisetF F)
    (Gbar : ConcreteDiagram) (Γ : FeynmanDiagram) :
    (simInsertFFull F Gbar.toFeynmanDiagram).coeff (Finsupp.single Γ 1) = by
      classical
      exact ∑ emb : Fin n ↪ Fin Gbar.nv,
        (Fintype.card { φ : SimGraftAttach Gs Gbar emb //
          (simGraft Gs Gbar emb φ).toFeynmanDiagram = Γ } : ℝ) := by
  classical
  rw [simInsertFFull_eq_concrete hF Gbar, concreteSimInsertF, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun emb _ ↦ ?_
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ φ : SimGraftAttach Gs Gbar emb,
      (MvPolynomial.X (simGraft Gs Gbar emb φ).toFeynmanDiagram : DiagramForestAlg).coeff
        (Finsupp.single Γ 1) =
      if (simGraft Gs Gbar emb φ).toFeynmanDiagram = Γ then (1 : ℝ) else 0 := fun φ ↦ by
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
    simp [Finsupp.single_left_inj Nat.one_ne_zero]
  rw [Finset.sum_congr rfl fun φ _ ↦ hterm φ, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]

/-- Coefficient of `simInsertFFull F Γbar` at `Finsupp.single Γ 1` equals `insertCountFull`. -/
theorem coeff_simInsertFFull_eq_insertCountFull (F : DiagramForest) (Γbar Γ : FeynmanDiagram) :
    (simInsertFFull F Γbar).coeff (Finsupp.single Γ 1) = (insertCountFull F Γbar Γ : ℝ) := by
  classical
  let L := (Quot.exists_rep (forestToMultisetF F)).choose
  have hL : (List.ofFn (fun i : Fin L.length ↦ ((L.get i).out).toFeynmanDiagram) :
      Multiset FeynmanDiagram) = forestToMultisetF F := by
    simp only [FeynmanDiagram.out_eq, List.ofFn_get]
    exact (Quot.exists_rep (forestToMultisetF F)).choose_spec
  have h1 := coeff_simInsertFFull_single hL Γbar.out Γ
  rw [FeynmanDiagram.out_eq] at h1
  rw [h1, insertCountFull, Nat.cast_sum]

/-- Concrete evaluation of `insertCountFull` on any representatives `Gs` and `Gbar`. -/
theorem insertCountFull_eq_concrete {n : ℕ} {Gs : Fin n → ConcreteDiagram}
    {F : DiagramForest} (hF : (List.ofFn (fun i ↦ (Gs i).toFeynmanDiagram) :
      Multiset FeynmanDiagram) = forestToMultisetF F)
    (Gbar : ConcreteDiagram) (Γ : FeynmanDiagram) :
    insertCountFull F Gbar.toFeynmanDiagram Γ = by
      classical
      exact ∑ emb : Fin n ↪ Fin Gbar.nv,
        Fintype.card { φ : SimGraftAttach Gs Gbar emb //
          (simGraft Gs Gbar emb φ).toFeynmanDiagram = Γ } := by
  classical
  refine Nat.cast_injective (R := ℝ) ?_
  rw [← coeff_simInsertFFull_eq_insertCountFull, coeff_simInsertFFull_single hF Gbar Γ,
    Nat.cast_sum]

/-- Every term in `simInsertFFull F Γbar` is a degree-1 monomial `MvPolynomial.X Γ`. -/
theorem coeff_simInsertFFull_of_ne_single (F : DiagramForest) (Γbar : FeynmanDiagram)
    {H : DiagramForest} (hH : ∀ Γ : FeynmanDiagram, H ≠ Finsupp.single Γ 1) :
    (simInsertFFull F Γbar).coeff H = 0 := by
  classical
  obtain ⟨L, hL⟩ := Quot.exists_rep (forestToMultisetF F)
  induction Γbar using FeynmanDiagram.ind with
  | _ Gbar =>
    have hL' : (List.ofFn (fun i : Fin L.length ↦ ((L.get i).out).toFeynmanDiagram) :
        Multiset FeynmanDiagram) = forestToMultisetF F := by
      simp only [FeynmanDiagram.out_eq, List.ofFn_get]; exact hL
    rw [simInsertFFull_eq_concrete hL' Gbar, concreteSimInsertF, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun emb _ ↦ ?_
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; simp [Ne.symm (hH _)]

/-- Degree-restricted simultaneous insertion vanishing outside `\mathcal{F}_-`. -/
noncomputable def simInsertF (d : ℕ) (ℓ : ℝ) (F : DiagramForest)
    (Γbar : FeynmanDiagram) : DiagramForestAlg := by
  classical
  exact if IsNegDegForest d ℓ F then simInsertFFull F Γbar else 0

/-- Unfolding lemma for `simInsertF`. -/
theorem simInsertF_def (d : ℕ) (ℓ : ℝ) (F : DiagramForest) (Γbar : FeynmanDiagram) :
    simInsertF d ℓ F Γbar = by
      classical
      exact if IsNegDegForest d ℓ F then simInsertFFull F Γbar else 0 := by rfl

/-- On negative-degree forests, `simInsertF` agrees with `simInsertFFull`. -/
theorem simInsertF_of_negDeg {d : ℕ} {ℓ : ℝ} {F : DiagramForest}
    (hF : IsNegDegForest d ℓ F) (Γbar : FeynmanDiagram) :
    simInsertF d ℓ F Γbar = simInsertFFull F Γbar := by
  classical
  rw [simInsertF_def]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hF hn

/-- Outside negative-degree forests, `simInsertF` vanishes. -/
theorem simInsertF_of_not_negDeg {d : ℕ} {ℓ : ℝ} {F : DiagramForest}
    (hF : ¬ IsNegDegForest d ℓ F) (Γbar : FeynmanDiagram) :
    simInsertF d ℓ F Γbar = 0 := by
  classical
  rw [simInsertF_def]
  exact ite_eq_right_iff.mpr fun hp ↦ absurd hp hF

/-- Extended simultaneous insertion `\bar\star_\mathbf{F}` covering empty forests. -/
noncomputable def barSimInsertF (d : ℕ) (ℓ : ℝ) (F : DiagramForest)
    (Γbar : Option FeynmanDiagram) : DiagramForestAlg := by
  classical
  exact match Γbar with
  | none => if IsNegDegForestOrEmpty d ℓ F then forestMonomialF F else 0
  | some Γ =>
      if F = 0 then MvPolynomial.X Γ
      else if IsNegDegForest d ℓ F then simInsertFFull F Γ else 0

/-- Evaluation of `barSimInsertF` at `none` (empty right forest). -/
theorem barSimInsertF_none (d : ℕ) (ℓ : ℝ) (F : DiagramForest) :
    barSimInsertF d ℓ F none = by
      classical
      exact if IsNegDegForestOrEmpty d ℓ F then forestMonomialF F else 0 := by rfl

/-- Evaluation of `barSimInsertF` at `some Γ`. -/
theorem barSimInsertF_some (d : ℕ) (ℓ : ℝ) (F : DiagramForest) (Γ : FeynmanDiagram) :
    barSimInsertF d ℓ F (some Γ) = by
      classical
      exact if F = 0 then MvPolynomial.X Γ
        else if IsNegDegForest d ℓ F then simInsertFFull F Γ else 0 := by rfl

@[simp] theorem barSimInsertF_zero_some (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) :
    barSimInsertF d ℓ 0 (some Γ) = MvPolynomial.X Γ := by
  classical
  simp [barSimInsertF]

theorem barSimInsertF_none_of_negDeg {d : ℕ} {ℓ : ℝ} {F : DiagramForest}
    (hF : IsNegDegForestOrEmpty d ℓ F) :
    barSimInsertF d ℓ F none = forestMonomialF F := by
  classical
  rw [barSimInsertF]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hF hn

/-! ### Insertion Rules on Feynman Diagrams -/

/-- A Feynman diagram obeys a rule `R \subseteq \mathbb{N}` iff all vertex arities lie in `R`. -/
def IsRuleDiagram (R : Set ℕ) (Γ : FeynmanDiagram) : Prop :=
  IsRuleMultiIndex R (countingMap Γ).1

@[simp] theorem isRuleDiagram_iff (R : Set ℕ) (Γ : FeynmanDiagram) :
    IsRuleDiagram R Γ ↔ IsRuleMultiIndex R (countingMap Γ).1 := by rfl

/-- Equivalent concrete characterization of `IsRuleDiagram`: every vertex has arity in `R`. -/
theorem isRuleDiagram_mk_iff (R : Set ℕ) (G : ConcreteDiagram) :
    IsRuleDiagram R G.toFeynmanDiagram ↔ ∀ v : Fin G.nv, G.arity v ∈ R := by
  classical
  rw [isRuleDiagram_iff, isRuleMultiIndex_iff, countingMap_val, countingMapRaw_mk,
    ConcreteDiagram.countingMapRaw_def]
  constructor
  · intro h v
    refine h (G.arity v) (Finsupp.mem_support_iff.mpr ?_)
    change (Finsupp.applyAddHom (G.arity v)) (∑ u : Fin G.nv, Finsupp.single (G.arity u) 1) ≠ 0
    rw [map_sum]
    have hge : 1 ≤ ∑ u : Fin G.nv,
        (Finsupp.applyAddHom (G.arity v)) (Finsupp.single (G.arity u) (1 : ℕ)) :=
      le_trans (by simp) (Finset.single_le_sum
        (f := fun u ↦ (Finsupp.applyAddHom (G.arity v)) (Finsupp.single (G.arity u) (1 : ℕ)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))
    omega
  · intro h k hk
    rw [Finsupp.mem_support_iff] at hk
    change (Finsupp.applyAddHom k) (∑ u : Fin G.nv, Finsupp.single (G.arity u) 1) ≠ 0 at hk
    rw [map_sum] at hk
    obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply] at hv
    split_ifs at hv with hEq
    · exact hEq ▸ h v
    · exact absurd rfl hv

/-- Algebra projection `\pi_\mathcal{R}` on `DiagramForestAlg` onto diagrams obeying rule `R`. -/
noncomputable def projRuleF (R : Set ℕ) : DiagramForestAlg →ₐ[ℝ] DiagramForestAlg :=
  MvPolynomial.aeval fun Γ ↦ by
    classical
    exact if IsRuleDiagram R Γ then MvPolynomial.X Γ else 0

/-- Unfolding lemma for `projRuleF`. -/
theorem projRuleF_def (R : Set ℕ) :
    projRuleF R = MvPolynomial.aeval fun Γ ↦ by
      classical
      exact if IsRuleDiagram R Γ then MvPolynomial.X Γ else 0 := by rfl

@[simp] theorem projRuleF_X (R : Set ℕ) (Γ : FeynmanDiagram) :
    projRuleF R (MvPolynomial.X Γ) = by
      classical
      exact if IsRuleDiagram R Γ then MvPolynomial.X Γ else 0 := by simp [projRuleF]

/-- Rule-projected single insertion `\Gamma_1 \triangleright_\mathcal{R} \Gamma_2`. -/
noncomputable def insertFRule (R : Set ℕ) (Γ₁ Γ₂ : FeynmanDiagram) : DiagramForestAlg := by
  classical
  exact if IsRuleDiagram R Γ₂ then projRuleF R (insertFFull Γ₁ Γ₂) else 0

/-- Unfolding lemma for `insertFRule`. -/
theorem insertFRule_def (R : Set ℕ) (Γ₁ Γ₂ : FeynmanDiagram) :
    insertFRule R Γ₁ Γ₂ = by
      classical
      exact if IsRuleDiagram R Γ₂ then projRuleF R (insertFFull Γ₁ Γ₂) else 0 := by rfl

/-- Rule-projected simultaneous insertion `F \star_{\mathbf{F}_\mathcal{R}} \bar\Gamma`. -/
noncomputable def simInsertFRule (R : Set ℕ) (F : DiagramForest) (Γbar : FeynmanDiagram) :
    DiagramForestAlg := by
  classical
  exact if IsRuleDiagram R Γbar then projRuleF R (simInsertFFull F Γbar) else 0

/-- Unfolding lemma for `simInsertFRule`. -/
theorem simInsertFRule_def (R : Set ℕ) (F : DiagramForest) (Γbar : FeynmanDiagram) :
    simInsertFRule R F Γbar = by
      classical
      exact if IsRuleDiagram R Γbar then projRuleF R (simInsertFFull F Γbar) else 0 := by rfl

end

end Papers.arxiv_2501_08151
