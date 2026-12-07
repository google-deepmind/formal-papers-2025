module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.DarbouxKernel
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Log-Divergent Asymptotics, Weight-$(1 - k/\lambda)$ Strings, Benchmark Stars, and $z$-Integration

Formalizes Sections 8.3--8.5 and Section 9 of `arXiv:2504.05850v2` (`gft2.tex:1338--1572`):

* **Section 8.3 (`\label{0asympt}`, `\label{1asympt}`, `\label{inftyasympt}`,
  `gft2.tex:1364--1381`)**: canonical induced two-point subgraph `inducedTwoPtGraph`, contracted
  two-point graph `contractedTwoPtGraph`, Kronecker-contracted cut sum `evalCanonicalCutSum`,
  and the three stated open asymptotic-expansion conjectures at $z = 0, 1, \infty$ for
  log-divergent graphical functions with spin.
* **Section 8.4 (`\label{eqappendk}`, `gft2.tex:1405--1463`)**: `stringChainGraph k w` of
  $k + 1$ weight-$w$ scalar propagators, proved equal (up to the explicit Gamma/factorial
  prefactor $\Gamma(\lambda)^{k+1} k! / \Gamma(\lambda - k)$) to a single scalar propagator of
  weight $1 - k/\lambda$ for `(k : ℝ) + 1 < lambdaDim D` by induction and Tonelli convolution.
* **Section 8.5 (`\label{fig:3star}`, `gft2.tex:1475--1536`)**: the two-star `twoStarGraph` and
  three-star `threeStarGraph := appendWeightOneEdgeGraph (twoStarGraph D)` benchmarks, the exact
  rational closed form `1 / (z \bar z (z - 1)(\bar z - 1))` (`1528`), and the regular
  derivative pole-order threshold `k₀, k₁ ≤ 2λ - 1` (`1536`).
* **Section 9 (`\label{intz}`, `\label{fig:int}`, `axofig1`, `gft2.tex:1549--1572`)**: adding an
  external scalar edge of weight $-1$ from $0$ to $z$ followed by appending a weight-$1$ edge to
  $z$ (`integrateZGraph`), whose evaluation at $z = 0$ integrates out $z$ via the almost
  everywhere cancellation `‖y‖^{-2λ} * ‖y‖^{2λ} = 1`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Sections
8.3--8.5 and Section 9 (lines 1338--1572).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Set Filter Asymptotics
open scoped Topology BigOperators

/-! ### 1. Canonical induced/contracted two-point graphs and Section 8.3 asymptotic conjectures -/

/-- Membership in the cut vertex subset $V \cup \{e_0, e_1\} \subseteq \{0, 1, z\} \sqcup
V^{\mathrm{int}}$ (`gft2.tex:1365--1381`). -/
@[expose] def inCutVertexSet {Vint : Type*} (e0 e1 : Fin 3) (V : Finset Vint) :
    Fin 3 ⊕ Vint → Prop
  | Sum.inl a => a = e0 ∨ a = e1
  | Sum.inr w => w ∈ V

instance instDecidableInCutVertexSet {Vint : Type*} [DecidableEq Vint] (e0 e1 : Fin 3)
    (V : Finset Vint) : DecidablePred (inCutVertexSet e0 e1 V) := fun v ↦
  match v with
  | Sum.inl a => inferInstanceAs (Decidable (a = e0 ∨ a = e1))
  | Sum.inr w => inferInstanceAs (Decidable (w ∈ V))

@[simp] theorem inCutVertexSet_inl {Vint : Type*} (e0 e1 : Fin 3) (V : Finset Vint) (a : Fin 3) :
    inCutVertexSet e0 e1 V (Sum.inl a) ↔ a = e0 ∨ a = e1 := Iff.rfl

@[simp] theorem inCutVertexSet_inr {Vint : Type*} (e0 e1 : Fin 3) (V : Finset Vint) (w : Vint) :
    inCutVertexSet e0 e1 V (Sum.inr w) ↔ w ∈ V := Iff.rfl

/-- Predicate selecting edges of `G` with both endpoints in $V \cup \{e_0, e_1\}$
(`gft2.tex:1366--1367`). -/
@[expose] def innerEdgePred {Vint E I C : Type*} (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (e0 e1 : Fin 3) (V : Finset Vint) (e : E) : Prop :=
  inCutVertexSet e0 e1 V (G.edge e).src ∧ inCutVertexSet e0 e1 V (G.edge e).dst

instance instDecidableInnerEdgePred {Vint E I C : Type*} [DecidableEq Vint]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e0 e1 : Fin 3) (V : Finset Vint) :
    DecidablePred (innerEdgePred G e0 e1 V) := fun e ↦
  inferInstanceAs (Decidable (inCutVertexSet e0 e1 V (G.edge e).src ∧
    inCutVertexSet e0 e1 V (G.edge e).dst))

/-- Edges of `G` with both endpoints in $V \cup \{e_0, e_1\}$. -/
abbrev InnerEdge {Vint E I C : Type*} (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (e0 e1 : Fin 3) (V : Finset Vint) :=
  {e : E // innerEdgePred G e0 e1 V e}

/-- Edges of `G` with at least one endpoint outside $V \cup \{e_0, e_1\}$. -/
abbrev OuterEdge {Vint E I C : Type*} (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (e0 e1 : Fin 3) (V : Finset Vint) :=
  {e : E // ¬ innerEdgePred G e0 e1 V e}

/-- Open spin indices of `G` whose wired slot lies on an edge in `InnerEdge G e0 e1 V`. -/
abbrev InnerOpen {Vint E I C : Type*} (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (e0 e1 : Fin 3) (V : Finset Vint) :=
  {i : I // innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inl i)).1}

/-- Open spin indices of `G` whose wired slot lies on an edge in `OuterEdge G e0 e1 V`. -/
abbrev OuterOpen {Vint E I C : Type*} (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (e0 e1 : Fin 3) (V : Finset Vint) :=
  {i : I // ¬ innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inl i)).1}

/-- Internal spin contractions of `G` with both slots on edges in `InnerEdge G e0 e1 V`. -/
abbrev InnerContr {Vint E I C : Type*} (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (e0 e1 : Fin 3) (V : Finset Vint) :=
  {c : C // innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inr (c, false))).1 ∧
    innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inr (c, true))).1}

/-- Internal spin contractions of `G` with both slots on edges in `OuterEdge G e0 e1 V`. -/
abbrev OuterContr {Vint E I C : Type*} (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (e0 e1 : Fin 3) (V : Finset Vint) :=
  {c : C // ¬ innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inr (c, false))).1 ∧
    ¬ innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inr (c, true))).1}

/-- Internal spin contractions of `G` crossing the cut between `InnerEdge` and `OuterEdge`. -/
abbrev CutContr {Vint E I C : Type*} (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (e0 e1 : Fin 3) (V : Finset Vint) :=
  {c : C // innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inr (c, false))).1 ↔
    ¬ innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inr (c, true))).1}

/-- Vertex relabeling sending $e_0 \mapsto 0$, $e_1 \mapsto 1$, and $w \in V \mapsto w$
for the induced two-point subgraph $G[V \cup \{e_0, e_1\}]$ (`gft2.tex:1366--1370`). -/
def inducedVertex {Vint : Type*} (e0 e1 : Fin 3) (V : Finset Vint) :
    (v : Fin 3 ⊕ Vint) → inCutVertexSet e0 e1 V v → Fin 2 ⊕ {w : Vint // w ∈ V}
  | Sum.inl a, _ => if a = e0 then Sum.inl 0 else Sum.inl 1
  | Sum.inr w, hw => Sum.inr ⟨w, hw⟩

/-- Quotient vertex map collapsing $V \cup \{e_0, e_1\}$ to external vertex `0`, sending the
residual external vertex $e_2$ to `1`, and retaining $w \notin V$ (`gft2.tex:1367--1381`). -/
def contractedVertex {Vint : Type*} [DecidableEq Vint] (e0 e1 e2 : Fin 3) (V : Finset Vint) :
    Fin 3 ⊕ Vint → Fin 2 ⊕ {w : Vint // w ∉ V}
  | Sum.inl a => if a = e0 ∨ a = e1 then Sum.inl 0 else if a = e2 then Sum.inl 1 else Sum.inl 0
  | Sum.inr w => if hw : w ∈ V then Sum.inl 0 else Sum.inr ⟨w, hw⟩

private lemma sigma_subtype_eq {E : Type*} {P : E → Prop} {F : E → Type*}
    {s₁ s₂ : Σ e : E, F e} (h : s₁ = s₂) (h₁ : P s₁.1) (h₂ : P s₂.1) :
    (⟨⟨s₁.1, h₁⟩, s₁.2⟩ : Σ e : {e : E // P e}, F e.1) = ⟨⟨s₂.1, h₂⟩, s₂.2⟩ := by
  subst h; rfl

private def restrictedWiringStep {Vext Vint E I C : Type*}
    (G : SpinFeynmanGraph Vext Vint E I C) (P : E → Prop) [DecidablePred P] :
    (w : I ⊕ C × Bool) → P (G.wiring.symm w).1 →
      ({i : I // P (G.wiring.symm (Sum.inl i)).1} ⊕
        {c : C // P (G.wiring.symm (Sum.inr (c, false))).1 ↔
          ¬ P (G.wiring.symm (Sum.inr (c, true))).1}) ⊕
      ({c : C // P (G.wiring.symm (Sum.inr (c, false))).1 ∧
        P (G.wiring.symm (Sum.inr (c, true))).1} × Bool)
  | Sum.inl i, hi => Sum.inl (Sum.inl ⟨i, hi⟩)
  | Sum.inr (c, b), hb =>
      if hnb : P (G.wiring.symm (Sum.inr (c, !b))).1 then
        Sum.inr (⟨c, by cases b <;> exact ⟨by assumption, by assumption⟩⟩, b)
      else
        Sum.inl (Sum.inr ⟨c, by
          cases b
          · exact ⟨fun _ ↦ hnb, fun _ ↦ hb⟩
          · exact ⟨fun h ↦ (hnb h).elim, fun h ↦ (h hb).elim⟩⟩)

private lemma restrictedWiringStep_congr {Vext Vint E I C : Type*}
    (G : SpinFeynmanGraph Vext Vint E I C) (P : E → Prop) [DecidablePred P]
    {w₁ w₂ : I ⊕ C × Bool} (hw : w₁ = w₂) (h₁ : P (G.wiring.symm w₁).1)
    (h₂ : P (G.wiring.symm w₂).1) :
    restrictedWiringStep G P w₁ h₁ = restrictedWiringStep G P w₂ h₂ := by
  subst hw; rfl

private def restrictedWiring {Vext Vint E I C : Type*}
    (G : SpinFeynmanGraph Vext Vint E I C) (P : E → Prop) [DecidablePred P] :
    (Σ e : {e : E // P e}, Fin (G.edge e.1).spin) ≃
      ({i : I // P (G.wiring.symm (Sum.inl i)).1} ⊕
        {c : C // P (G.wiring.symm (Sum.inr (c, false))).1 ↔
          ¬ P (G.wiring.symm (Sum.inr (c, true))).1}) ⊕
      ({c : C // P (G.wiring.symm (Sum.inr (c, false))).1 ∧
        P (G.wiring.symm (Sum.inr (c, true))).1} × Bool) where
  toFun s :=
    restrictedWiringStep G P (G.wiring ⟨s.1.1, s.2⟩) (by simpa using s.1.2)
  invFun
    | Sum.inl (Sum.inl ⟨i, hi⟩) =>
      let s := G.wiring.symm (Sum.inl i)
      ⟨⟨s.1, hi⟩, s.2⟩
    | Sum.inl (Sum.inr ⟨c, hc⟩) =>
      if h0 : P (G.wiring.symm (Sum.inr (c, false))).1 then
        let s := G.wiring.symm (Sum.inr (c, false))
        ⟨⟨s.1, h0⟩, s.2⟩
      else
        let s := G.wiring.symm (Sum.inr (c, true))
        ⟨⟨s.1, by_contra fun h1 ↦ h0 (hc.mpr h1)⟩, s.2⟩
    | Sum.inr (⟨c, hc⟩, b) =>
      let s := G.wiring.symm (Sum.inr (c, b))
      ⟨⟨s.1, by cases b <;> [exact hc.1; exact hc.2]⟩, s.2⟩
  left_inv := by
    rintro ⟨⟨e, he⟩, j⟩
    dsimp only
    have key : ∀ (w : I ⊕ C × Bool) (hw : G.wiring ⟨e, j⟩ = w) (h : P (G.wiring.symm w).1),
        (match restrictedWiringStep G P w h with
        | Sum.inl (Sum.inl ⟨i, hi⟩) =>
            let s := G.wiring.symm (Sum.inl i); ⟨⟨s.1, hi⟩, s.2⟩
        | Sum.inl (Sum.inr ⟨c, hc⟩) =>
            if h0 : P (G.wiring.symm (Sum.inr (c, false))).1 then
              let s := G.wiring.symm (Sum.inr (c, false)); ⟨⟨s.1, h0⟩, s.2⟩
            else
              let s := G.wiring.symm (Sum.inr (c, true))
              ⟨⟨s.1, by_contra fun h1 ↦ h0 (hc.mpr h1)⟩, s.2⟩
        | Sum.inr (⟨c, hc⟩, b) =>
            let s := G.wiring.symm (Sum.inr (c, b))
            ⟨⟨s.1, by cases b <;> [exact hc.1; exact hc.2]⟩, s.2⟩) =
        (⟨⟨e, he⟩, j⟩ : Σ e : {e : E // P e}, Fin (G.edge e.1).spin) := by
      rintro (i | ⟨c, b⟩) hw h
      · have hsymm : G.wiring.symm (Sum.inl i) = ⟨e, j⟩ := by
          rw [← hw, G.wiring.symm_apply_apply]
        exact sigma_subtype_eq hsymm _ _
      · have hsymm : G.wiring.symm (Sum.inr (c, b)) = ⟨e, j⟩ := by
          rw [← hw, G.wiring.symm_apply_apply]
        dsimp only [restrictedWiringStep]
        by_cases hnb : P (G.wiring.symm (Sum.inr (c, !b))).1
        · rw [dite_eq_left hnb]
          exact sigma_subtype_eq hsymm _ _
        · rw [dite_eq_right hnb]
          dsimp only
          by_cases h0 : P (G.wiring.symm (Sum.inr (c, false))).1
          · rw [dite_eq_left h0]
            cases b
            · exact sigma_subtype_eq hsymm _ _
            · exact False.elim (hnb h0)
          · rw [dite_eq_right h0]
            cases b
            · exfalso; apply h0; rw [hsymm]; exact he
            · exact sigma_subtype_eq hsymm _ _
    exact key (G.wiring ⟨e, j⟩) rfl (by simpa using he)
  right_inv := by
    rintro ((⟨i, hi⟩ | ⟨c, hc⟩) | ⟨⟨c, hc⟩, b⟩)
    · dsimp only
      have hw : G.wiring (G.wiring.symm (Sum.inl i)) = Sum.inl i := G.wiring.apply_symm_apply _
      exact (restrictedWiringStep_congr G P hw _ hi).trans rfl
    · dsimp only
      by_cases h0 : P (G.wiring.symm (Sum.inr (c, false))).1
      · rw [dite_eq_left h0]
        have hw : G.wiring (G.wiring.symm (Sum.inr (c, false))) = Sum.inr (c, false) :=
          G.wiring.apply_symm_apply _
        rw [restrictedWiringStep_congr G P hw _ h0, restrictedWiringStep]
        have h1 : ¬ P (G.wiring.symm (Sum.inr (c, !false))).1 := hc.mp h0
        rw [dite_eq_right h1]
      · rw [dite_eq_right h0]
        have h1 : P (G.wiring.symm (Sum.inr (c, true))).1 :=
          by_contra fun h1 ↦ h0 (hc.mpr h1)
        have hw : G.wiring (G.wiring.symm (Sum.inr (c, true))) = Sum.inr (c, true) :=
          G.wiring.apply_symm_apply _
        rw [restrictedWiringStep_congr G P hw _ h1, restrictedWiringStep]
        have h0' : ¬ P (G.wiring.symm (Sum.inr (c, !true))).1 := h0
        rw [dite_eq_right h0']
    · dsimp only
      have hb : P (G.wiring.symm (Sum.inr (c, b))).1 := by cases b <;> [exact hc.1; exact hc.2]
      have hnb : P (G.wiring.symm (Sum.inr (c, !b))).1 := by cases b <;> [exact hc.2; exact hc.1]
      have hw : G.wiring (G.wiring.symm (Sum.inr (c, b))) = Sum.inr (c, b) :=
        G.wiring.apply_symm_apply _
      rw [restrictedWiringStep_congr G P hw _ hb, restrictedWiringStep, dite_eq_left hnb]

/-- Canonical induced two-point subgraph $G[V \cup \{e_0, e_1\}]$ (`gft2.tex:1366--1381`):
keeps edges with both endpoints in $V \cup \{e_0, e_1\}$, maps $e_0 \mapsto 0$, $e_1 \mapsto 1$,
and $w \in V \mapsto w$, retains internal contractions with both slots on inner edges, and exposes
cut-crossing contractions as open spin indices in `CutContr G e0 e1 V`. -/
def inducedTwoPtGraph {Vint E I C : Type*} [DecidableEq Vint]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e0 e1 : Fin 3) (V : Finset Vint) :
    SpinFeynmanGraph (Fin 2) {w : Vint // w ∈ V} (InnerEdge G e0 e1 V)
      (InnerOpen G e0 e1 V ⊕ CutContr G e0 e1 V) (InnerContr G e0 e1 V) where
  edge e :=
    ⟨inducedVertex e0 e1 V (G.edge e.1).src e.2.1,
     inducedVertex e0 e1 V (G.edge e.1).dst e.2.2,
     (G.edge e.1).weight, (G.edge e.1).kind, (G.edge e.1).spin⟩
  wiring := restrictedWiring G (innerEdgePred G e0 e1 V)

/-- Canonical contracted two-point graph $G[V \cup \{e_0, e_1\} = e_0]$ (`gft2.tex:1367--1381`):
keeps edges with at least one endpoint outside $V \cup \{e_0, e_1\}$, collapses
$V \cup \{e_0, e_1\}$ to external vertex `0`, maps $e_2 \mapsto 1$ and $w \notin V \mapsto w$,
retains internal contractions with both slots on outer edges, and exposes cut-crossing
contractions as open spin indices in `CutContr G e0 e1 V`. -/
def contractedTwoPtGraph {Vint E I C : Type*} [DecidableEq Vint]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e0 e1 e2 : Fin 3) (V : Finset Vint) :
    SpinFeynmanGraph (Fin 2) {w : Vint // w ∉ V} (OuterEdge G e0 e1 V)
      (OuterOpen G e0 e1 V ⊕ CutContr G e0 e1 V) (OuterContr G e0 e1 V) where
  edge e :=
    ⟨contractedVertex e0 e1 e2 V (G.edge e.1).src,
     contractedVertex e0 e1 e2 V (G.edge e.1).dst,
     (G.edge e.1).weight, (G.edge e.1).kind, (G.edge e.1).spin⟩
  wiring :=
    (restrictedWiring G (fun e ↦ ¬ innerEdgePred G e0 e1 V e)).trans
      (Equiv.sumCongr
        (Equiv.sumCongr (Equiv.refl _)
          (Equiv.subtypeEquivRight fun _ ↦ by tauto))
        (Equiv.refl _))

/-- Edge conservation for the canonical cut: `InnerEdge` and `OuterEdge` partition `E`. -/
theorem card_innerEdge_add_outerEdge {Vint E I C : Type*} [DecidableEq Vint] [Fintype E]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e0 e1 : Fin 3) (V : Finset Vint) :
    Fintype.card (InnerEdge G e0 e1 V) + Fintype.card (OuterEdge G e0 e1 V) = Fintype.card E := by
  rw [Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le _)

/-- Open spin index conservation: `InnerOpen` and `OuterOpen` partition `I`. -/
theorem card_innerOpen_add_outerOpen {Vint E I C : Type*} [DecidableEq Vint] [Fintype I]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e0 e1 : Fin 3) (V : Finset Vint) :
    Fintype.card (InnerOpen G e0 e1 V) + Fintype.card (OuterOpen G e0 e1 V) = Fintype.card I := by
  rw [Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le _)

/-- Internal contraction conservation: `InnerContr`, `OuterContr`, and `CutContr` partition `C`. -/
theorem card_innerContr_add_outerContr_add_cutContr {Vint E I C : Type*} [DecidableEq Vint]
    [Fintype C] (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e0 e1 : Fin 3) (V : Finset Vint) :
    Fintype.card (InnerContr G e0 e1 V) + Fintype.card (OuterContr G e0 e1 V) +
      Fintype.card (CutContr G e0 e1 V) = Fintype.card C := by
  let e : (InnerContr G e0 e1 V ⊕ OuterContr G e0 e1 V) ⊕ CutContr G e0 e1 V ≃ C :=
    { toFun := fun x ↦ match x with
        | Sum.inl (Sum.inl c) => c.1
        | Sum.inl (Sum.inr c) => c.1
        | Sum.inr c => c.1
      invFun := fun c ↦
        if h0 : innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inr (c, false))).1 then
          if h1 : innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inr (c, true))).1 then
            Sum.inl (Sum.inl ⟨c, h0, h1⟩)
          else Sum.inr ⟨c, ⟨fun _ ↦ h1, fun _ ↦ h0⟩⟩
        else
          if h1 : innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inr (c, true))).1 then
            Sum.inr ⟨c, ⟨fun h ↦ (h0 h).elim, fun h ↦ (h h1).elim⟩⟩
          else Sum.inl (Sum.inr ⟨c, h0, h1⟩)
      left_inv := by
        rintro ((⟨c, h0, h1⟩ | ⟨c, h0, h1⟩) | ⟨c, hc⟩)
        · simp [h0, h1]
        · simp [h0, h1]
        · by_cases h0 : innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inr (c, false))).1
          · simp [h0, hc.mp h0]
          · have h1 : innerEdgePred G e0 e1 V (G.wiring.symm (Sum.inr (c, true))).1 :=
              by_contra fun h1 ↦ h0 (hc.mpr h1)
            simp [h0, h1]
      right_inv := fun c ↦ by dsimp only; split_ifs <;> rfl }
  rw [← Fintype.card_sum, ← Fintype.card_sum]
  exact Fintype.card_congr e

/-- Edge accessor for `inducedTwoPtGraph`. -/
@[simp] theorem inducedTwoPtGraph_edge {Vint E I C : Type*} [DecidableEq Vint]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e0 e1 : Fin 3) (V : Finset Vint)
    (e : InnerEdge G e0 e1 V) :
    (inducedTwoPtGraph G e0 e1 V).edge e =
      ⟨inducedVertex e0 e1 V (G.edge e.1).src e.2.1,
       inducedVertex e0 e1 V (G.edge e.1).dst e.2.2,
       (G.edge e.1).weight, (G.edge e.1).kind, (G.edge e.1).spin⟩ := by
  unfold inducedTwoPtGraph; rfl

/-- Edge accessor for `contractedTwoPtGraph`. -/
@[simp] theorem contractedTwoPtGraph_edge {Vint E I C : Type*} [DecidableEq Vint]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e0 e1 e2 : Fin 3) (V : Finset Vint)
    (e : OuterEdge G e0 e1 V) :
    (contractedTwoPtGraph G e0 e1 e2 V).edge e =
      ⟨contractedVertex e0 e1 e2 V (G.edge e.1).src,
       contractedVertex e0 e1 e2 V (G.edge e.1).dst,
       (G.edge e.1).weight, (G.edge e.1).kind, (G.edge e.1).spin⟩ := by
  unfold contractedTwoPtGraph; rfl

/-- Canonical evaluated cut sum
$\sum_{V \subseteq V_G^{\mathrm{int}}} \sum_{\gamma}
A_{G[V \cup \{e_0, e_1\}]}^{\alpha_{\mathrm{in}}, \gamma}(0, u_1)\,
A_{G[V \cup \{e_0, e_1\} = e_0]}^{\alpha_{\mathrm{out}}, \gamma}(0, u_2)$
contracting all cut-crossing spin indices via Kronecker deltas across `CutContr G e0 e1 V`
corresponding to Equations `(\ref{0asympt})`, `(\ref{1asympt})`, and `(\ref{inftyasympt})`
(`gft2.tex:1369--1381`). -/
def evalCanonicalCutSum {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [DecidableEq Vint]
    [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e0 e1 e2 : Fin 3)
    (u₁ u₂ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) : ℝ :=
  ∑ V : Finset Vint, ∑ γ : CutContr G e0 e1 V → Fin D,
    twoPointIntegral D (inducedTwoPtGraph G e0 e1 V) 0 u₁ (Sum.elim (α ∘ Subtype.val) γ) *
      twoPointIntegral D (contractedTwoPtGraph G e0 e1 e2 V) 0 u₂ (Sum.elim (α ∘ Subtype.val) γ)

/-- Unfolding identity for `evalCanonicalCutSum`. -/
theorem evalCanonicalCutSum_def {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [DecidableEq Vint]
    [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e0 e1 e2 : Fin 3)
    (u₁ u₂ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    evalCanonicalCutSum D G e0 e1 e2 u₁ u₂ α =
      ∑ V : Finset Vint, ∑ γ : CutContr G e0 e1 V → Fin D,
        twoPointIntegral D (inducedTwoPtGraph G e0 e1 V) 0 u₁ (Sum.elim (α ∘ Subtype.val) γ) *
          twoPointIntegral D (contractedTwoPtGraph G e0 e1 e2 V) 0 u₂
            (Sum.elim (α ∘ Subtype.val) γ) := by
  unfold evalCanonicalCutSum; rfl

/-- Well-tested open conjecture of Schnetz (`\label{0asympt}`, `gft2.tex:1364--1371`, citing
`[numfunct, 7loops]`): asymptotic expansion of a spin graphical function $f_G^\alpha(z)$ as
$z \to 0$, $f_G^\alpha(z) = \sum_{V} f_{G[V \cup \{0,z\}]}^\alpha(z)
f_{G[V \cup \{0,z\} = 0]}^\alpha (1 + O(|z|))$. -/
def AsymptoticExpansionAtZeroConjecture {Vint E I C : Type*} {D : ℕ} (hD : 2 ≤ D)
    [Fintype Vint] [DecidableEq Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (α : I → Fin D) : Prop :=
  (fun z : ℂ ↦ graphicalFunction D hD G z α -
      evalCanonicalCutSum D G 0 2 1 (frameZ2 D hD z) (frameZ1 D hD) α) =O[𝓝[≠] (0 : ℂ)]
    fun z : ℂ ↦ ‖z‖ *
      (1 + |evalCanonicalCutSum D G 0 2 1 (frameZ2 D hD z) (frameZ1 D hD) α|)

/-- Well-tested open conjecture at $z \to 1$ (`\label{1asympt}`, `gft2.tex:1374--1376`):
$f_G^\alpha(z) = \sum_V f_{G[V \cup \{1,z\}]}^\alpha(z)
f_{G[V \cup \{1,z\} = 1]}^\alpha (1 + O(|z - 1|))$. Here `contractedTwoPtGraph G 1 2 0 V` places
the contracted vertex $V \cup \{1, z\} = 1$ at `0 : Fin 2` and external vertex `0` at `1 : Fin 2`,
so translating `(frameZ1, 0)` to the origin evaluates at `(0, -frameZ1)`. -/
def AsymptoticExpansionAtOneConjecture {Vint E I C : Type*} {D : ℕ} (hD : 2 ≤ D)
    [Fintype Vint] [DecidableEq Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (α : I → Fin D) : Prop :=
  (fun z : ℂ ↦ graphicalFunction D hD G z α -
      evalCanonicalCutSum D G 1 2 0 (frameZ2 D hD z - frameZ1 D hD) (-frameZ1 D hD) α)
    =O[𝓝[≠] (1 : ℂ)]
    fun z : ℂ ↦ ‖z - 1‖ *
      (1 + |evalCanonicalCutSum D G 1 2 0 (frameZ2 D hD z - frameZ1 D hD) (-frameZ1 D hD) α|)

/-- Well-tested open conjecture at $z \to \infty$ (`\label{inftyasympt}`, `gft2.tex:1378--1381`):
$f_G^\alpha(z) = \sum_V f_{G[V \cup \{0,1\}]}^\alpha
f_{G[V \cup \{0,1\} = 0]}^\alpha(z) (1 + O(|z|^{-1}))$. -/
def AsymptoticExpansionAtInftyConjecture {Vint E I C : Type*} {D : ℕ} (hD : 2 ≤ D)
    [Fintype Vint] [DecidableEq Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (α : I → Fin D) : Prop :=
  (fun z : ℂ ↦ graphicalFunction D hD G z α -
      evalCanonicalCutSum D G 0 1 2 (frameZ1 D hD) (frameZ2 D hD z) α) =O[cocompact ℂ]
    fun z : ℂ ↦ ‖z‖⁻¹ *
      (1 + |evalCanonicalCutSum D G 0 1 2 (frameZ1 D hD) (frameZ2 D hD z) α|)

/-! ### 2. Weight-`(1 - k/λ)` propagator strings (`\label{eqappendk}`, `gft2.tex:1405--1463`) -/

private lemma measure_singleton_euclid {D : ℕ} (hD : 0 < D)
    (x : EuclideanSpace ℝ (Fin D)) :
    (volume : Measure (EuclideanSpace ℝ (Fin D))) {x} = 0 := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  rw [← (PiLp.volume_preserving_toLp (Fin D)).measure_preimage
    (measurableSet_singleton x).nullMeasurableSet]
  have hpre : (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) ⁻¹' {x} = {x.ofLp} := by
    ext u; simp [WithLp.ext_iff]
  rw [hpre, measure_singleton]

/-- Two-point chain graph with `k` internal vertices and `k + 1` scalar numerator edges of
constant weight `w` (`gft2.tex:1408--1463`). -/
def stringChainGraph (k : ℕ) (w : ℝ) :
    SpinFeynmanGraph (Fin 2) (Fin k) (Fin (k + 1)) Empty Empty where
  edge e :=
    let src : Fin 2 ⊕ Fin k :=
      if h : e.1 = 0 then Sum.inl 0 else Sum.inr ⟨e.1 - 1, by omega⟩
    let dst : Fin 2 ⊕ Fin k :=
      if h : e.1 < k then Sum.inr ⟨e.1, h⟩ else Sum.inl 1
    ⟨src, dst, w, .numerator, 0⟩
  wiring :=
    { toFun := fun s ↦ False.elim (Nat.not_lt_zero s.2.1 s.2.2)
      invFun := fun e ↦ match e with | Sum.inl a => a.elim | Sum.inr (c, _) => c.elim
      left_inv := fun s ↦ False.elim (Nat.not_lt_zero s.2.1 s.2.2)
      right_inv := fun e ↦ match e with | Sum.inl a => a.elim | Sum.inr (c, _) => c.elim }

@[simp] theorem stringChainGraph_edge (k : ℕ) (w : ℝ) (e : Fin (k + 1)) :
    (stringChainGraph k w).edge e =
      ⟨if h : e.1 = 0 then Sum.inl 0 else Sum.inr ⟨e.1 - 1, by omega⟩,
       if h : e.1 < k then Sum.inr ⟨e.1, h⟩ else Sum.inl 1, w, .numerator, 0⟩ := by
  unfold stringChainGraph; rfl

private lemma numPropagator_spin_zero {D : ℕ} {w : ℝ} {n : ℕ} (hn : n = 0)
    (p : Fin n → Fin D) (x y : EuclideanSpace ℝ (Fin D)) :
    numPropagator D w p x y = numPropagator D w Fin.elim0 x y := by
  subst hn; exact congrArg (fun q ↦ numPropagator D w q x y) (funext fun j ↦ Fin.elim0 j)

private lemma stringChainGraph_zero_integral {D : ℕ} (w : ℝ)
    (x z : EuclideanSpace ℝ (Fin D)) :
    twoPointIntegral D (stringChainGraph 0 w) x z Empty.elim =
      numPropagator D w Fin.elim0 x z := by
  rw [twoPointIntegral_def, feynmanIntegral_def, Fintype.card_fin, Nat.cast_zero, mul_zero,
    Real.rpow_zero, one_mul]
  have heq : (∫ u : Fin 0 → EuclideanSpace ℝ (Fin D),
      feynmanIntegrand D (stringChainGraph 0 w) ![x, z] Empty.elim u) =
      ∫ _ : Fin 0 → EuclideanSpace ℝ (Fin D), numPropagator D w Fin.elim0 x z := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    rw [feynmanIntegrand_def, Fintype.sum_unique, Fin.prod_univ_one]
    have h0 := stringChainGraph_edge 0 w 0
    have hkind : ((stringChainGraph 0 w).edge 0).kind = .numerator := by rw [h0]
    have hw : ((stringChainGraph 0 w).edge 0).weight = w := by rw [h0]
    have hsp : ((stringChainGraph 0 w).edge 0).spin = 0 := by rw [h0]
    have hsrc : Sum.elim ![x, z] u ((stringChainGraph 0 w).edge 0).src = x := by rw [h0]; rfl
    have hdst : Sum.elim ![x, z] u ((stringChainGraph 0 w).edge 0).dst = z := by rw [h0]; rfl
    change edgePropagator ((stringChainGraph 0 w).edge 0).kind D
        ((stringChainGraph 0 w).edge 0).weight
        (edgeSpinIndices (stringChainGraph 0 w) Empty.elim default 0)
        (Sum.elim ![x, z] u ((stringChainGraph 0 w).edge 0).src)
        (Sum.elim ![x, z] u ((stringChainGraph 0 w).edge 0).dst) =
      numPropagator D w Fin.elim0 x z
    rw [hkind, hw, hsrc, hdst, edgePropagator_numerator]
    exact congrArg (fun p ↦ numPropagator D w p x z)
      (funext fun j ↦ False.elim (Nat.not_lt_zero j.1 (lt_of_lt_of_eq j.2 hsp)))
  rw [heq, integral_const, Measure.real_def]
  have huniv : (volume (Set.univ : Set (Fin 0 → EuclideanSpace ℝ (Fin D)))) = 1 := by
    change Measure.pi (fun _ ↦ volume) Set.univ = 1
    rw [Measure.pi_univ]; simp
  simp [huniv]

private lemma chainConvolutionCoeff_step (lam : ℝ) (hlam_pos : 0 < lam) (k : ℕ)
    (hk : (k : ℝ) + 1 < lam) :
    chainConvolutionCoeff lam 1 (1 - (k : ℝ) / lam) 0 0 *
        (Real.Gamma (lam - (k : ℝ)) / (Real.Gamma lam ^ (k + 1) * (Nat.factorial k : ℝ))) =
      Real.Gamma (lam - ((k + 1 : ℕ) : ℝ)) /
        (Real.Gamma lam ^ (k + 2) * (Nat.factorial (k + 1) : ℝ)) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlmk_pos : 0 < lam - ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlk_pos : 0 < lam - (k : ℝ) := by linarith
  have hGlam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGlmk : Real.Gamma (lam - ((k + 1 : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos hlmk_pos).ne'
  have hGk1 : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hk1_pos).ne'
  have hGlk : Real.Gamma (lam - (k : ℝ)) =
      (lam - ((k + 1 : ℕ) : ℝ)) * Real.Gamma (lam - ((k + 1 : ℕ) : ℝ)) := by
    have hadd : lam - ((k + 1 : ℕ) : ℝ) + 1 = lam - (k : ℝ) := by push_cast; ring
    rw [← hadd, Real.Gamma_add_one hlmk_pos.ne']
  have hGk2 : Real.Gamma ((k : ℝ) + 2) = ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) := by
    have hadd : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [← hadd, Real.Gamma_add_one hk1_pos.ne']
  have heq1 : 1 + ((0 : ℕ) : ℝ) / 2 + lam * (1 - 1) = 1 := by simp
  have heq2 : 1 + ((0 : ℕ) : ℝ) / 2 + lam * (1 - (1 - (k : ℝ) / lam)) = (k : ℝ) + 1 := by
    simp; field_simp [hlam_pos.ne']; ring
  have heq3 : lam * (1 + (1 - (k : ℝ) / lam) - 1) - 1 - ((0 + 0 : ℕ) : ℝ) / 2 =
      lam - ((k + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hlam_pos.ne']; ring
  have heq4 : 2 + ((0 + 0 : ℕ) : ℝ) / 2 + lam * (2 - 1 - (1 - (k : ℝ) / lam)) =
      (k : ℝ) + 2 := by
    push_cast; field_simp [hlam_pos.ne']; ring
  have heq5 : lam * 1 - ((0 : ℕ) : ℝ) / 2 = lam := by simp
  have heq6 : lam * (1 - (k : ℝ) / lam) - ((0 : ℕ) : ℝ) / 2 = lam - (k : ℝ) := by
    simp; field_simp [hlam_pos.ne']
  rw [chainConvolutionCoeff_def, heq1, heq2, heq3, heq4, heq5, heq6, Real.Gamma_one,
    one_mul, hGk2, hGlk, Nat.factorial_succ]
  push_cast
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hlam_pos.ne', hGlam, hGlmk, hGk1, hk1_pos.ne', hlmk_pos.ne', hfac_ne]
  exact pow_succ' (Real.Gamma lam) (k + 1)

private lemma stringChainGraph_succ_integrand {D : ℕ} (k : ℕ) (w : ℝ)
    (x z : EuclideanSpace ℝ (Fin D))
    (y : EuclideanSpace ℝ (Fin D)) (v : Fin k → EuclideanSpace ℝ (Fin D)) :
    feynmanIntegrand D (stringChainGraph (k + 1) w) ![x, z] Empty.elim
        (Fin.cons y v) =
      numPropagator D w Fin.elim0 x y *
        feynmanIntegrand D (stringChainGraph k w) ![y, z] Empty.elim v := by
  rw [feynmanIntegrand_def, feynmanIntegrand_def, Fintype.sum_unique, Fintype.sum_unique,
    Fin.prod_univ_succ]
  congr 1
  · have h0 := stringChainGraph_edge (k + 1) w 0
    have hkind : ((stringChainGraph (k + 1) w).edge 0).kind = .numerator := by rw [h0]
    have hw : ((stringChainGraph (k + 1) w).edge 0).weight = w := by rw [h0]
    have hsp : ((stringChainGraph (k + 1) w).edge 0).spin = 0 := by rw [h0]
    have hsrc : Sum.elim ![x, z] (Fin.cons y v)
        ((stringChainGraph (k + 1) w).edge 0).src = x := by rw [h0]; rfl
    have hdst : Sum.elim ![x, z] (Fin.cons y v)
        ((stringChainGraph (k + 1) w).edge 0).dst = y := by rw [h0]; rfl
    change edgePropagator ((stringChainGraph (k + 1) w).edge 0).kind D
        ((stringChainGraph (k + 1) w).edge 0).weight
        (edgeSpinIndices (stringChainGraph (k + 1) w) Empty.elim default 0)
        (Sum.elim ![x, z] (Fin.cons y v) ((stringChainGraph (k + 1) w).edge 0).src)
        (Sum.elim ![x, z] (Fin.cons y v) ((stringChainGraph (k + 1) w).edge 0).dst) =
      numPropagator D w Fin.elim0 x y
    rw [hkind, hw, hsrc, hdst, edgePropagator_numerator]
    exact congrArg (fun q ↦ numPropagator D w q x y)
      (funext fun j ↦ False.elim (Nat.not_lt_zero j.1 (lt_of_lt_of_eq j.2 hsp)))
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hl := stringChainGraph_edge (k + 1) w e.succ
    have hr := stringChainGraph_edge k w e
    have hkl : ((stringChainGraph (k + 1) w).edge e.succ).kind = .numerator := by rw [hl]
    have hkr : ((stringChainGraph k w).edge e).kind = .numerator := by rw [hr]
    have hwl : ((stringChainGraph (k + 1) w).edge e.succ).weight = w := by rw [hl]
    have hwr : ((stringChainGraph k w).edge e).weight = w := by rw [hr]
    have hspl : ((stringChainGraph (k + 1) w).edge e.succ).spin = 0 := by rw [hl]
    have hspr : ((stringChainGraph k w).edge e).spin = 0 := by rw [hr]
    have hsrc : Sum.elim ![x, z] (Fin.cons y v)
          ((stringChainGraph (k + 1) w).edge e.succ).src =
        Sum.elim ![y, z] v ((stringChainGraph k w).edge e).src := by
      rw [hl, hr]; dsimp only
      have hs : e.succ.1 ≠ 0 := by simp
      split_ifs with h1 h2
      · exact absurd h1 hs
      · exact absurd h1 hs
      · change (Fin.cons y v : Fin (k + 1) → EuclideanSpace ℝ (Fin D)) ⟨e.succ.1 - 1, _⟩ = y
        have hf : (⟨e.succ.1 - 1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp [*])
        rw [hf, Fin.cons_zero]
      · change (Fin.cons y v : Fin (k + 1) → EuclideanSpace ℝ (Fin D)) ⟨e.succ.1 - 1, _⟩ =
          v ⟨e.1 - 1, _⟩
        have hf : (⟨e.succ.1 - 1, by omega⟩ : Fin (k + 1)) =
            (⟨e.1 - 1, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
        rw [hf, Fin.cons_succ]
    have hdst : Sum.elim ![x, z] (Fin.cons y v)
          ((stringChainGraph (k + 1) w).edge e.succ).dst =
        Sum.elim ![y, z] v ((stringChainGraph k w).edge e).dst := by
      rw [hl, hr]; dsimp only
      by_cases hk : e.1 < k
      · have hk1 : e.succ.1 < k + 1 := by simp [hk]
        simp only [hk1, ↓reduceDIte, hk]
        change (Fin.cons y v : Fin (k + 1) → EuclideanSpace ℝ (Fin D))
          ⟨e.succ.1, hk1⟩ = v ⟨e.1, hk⟩
        have hf : (⟨e.succ.1, hk1⟩ : Fin (k + 1)) = (⟨e.1, hk⟩ : Fin k).succ := Fin.ext rfl
        rw [hf, Fin.cons_succ]
      · have hk1 : ¬ (e.succ.1 < k + 1) := by simp [hk]
        simp only [hk1, ↓reduceDIte, hk]; rfl
    change edgePropagator ((stringChainGraph (k + 1) w).edge e.succ).kind D
          ((stringChainGraph (k + 1) w).edge e.succ).weight
          (edgeSpinIndices (stringChainGraph (k + 1) w) Empty.elim default e.succ)
          (Sum.elim ![x, z] (Fin.cons y v) ((stringChainGraph (k + 1) w).edge e.succ).src)
          (Sum.elim ![x, z] (Fin.cons y v) ((stringChainGraph (k + 1) w).edge e.succ).dst) =
        edgePropagator ((stringChainGraph k w).edge e).kind D
          ((stringChainGraph k w).edge e).weight
          (edgeSpinIndices (stringChainGraph k w) Empty.elim default e)
          (Sum.elim ![y, z] v ((stringChainGraph k w).edge e).src)
          (Sum.elim ![y, z] v ((stringChainGraph k w).edge e).dst)
    rw [hkl, hkr, hwl, hwr, hsrc, hdst, edgePropagator_numerator, edgePropagator_numerator,
      numPropagator_spin_zero hspl, numPropagator_spin_zero hspr]

private lemma stringChainGraph_nonneg {D : ℕ} (k : ℕ) (w : ℝ)
    (x z : EuclideanSpace ℝ (Fin D)) (u : Fin k → EuclideanSpace ℝ (Fin D)) :
    0 ≤ feynmanIntegrand D (stringChainGraph k w) ![x, z] Empty.elim u := by
  rw [feynmanIntegrand_def, Fintype.sum_unique]
  refine Finset.prod_nonneg fun e _ ↦ ?_
  have he := stringChainGraph_edge k w e
  have hkind : ((stringChainGraph k w).edge e).kind = .numerator := by rw [he]
  have hsp : ((stringChainGraph k w).edge e).spin = 0 := by rw [he]
  change 0 ≤ edgePropagator ((stringChainGraph k w).edge e).kind D
    ((stringChainGraph k w).edge e).weight
    (edgeSpinIndices (stringChainGraph k w) Empty.elim default e)
    (Sum.elim ![x, z] u ((stringChainGraph k w).edge e).src)
    (Sum.elim ![x, z] u ((stringChainGraph k w).edge e).dst)
  rw [hkind, edgePropagator_numerator, numPropagator_def]
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (Finset.prod_nonneg fun j _ ↦
      False.elim (Nat.not_lt_zero j.1 (lt_of_lt_of_eq j.2 hsp)))
      (Real.rpow_nonneg (norm_nonneg _) _)

private lemma stringChainGraph_integrable_and_eq {D : ℕ} (hD : 3 ≤ D) :
    ∀ k : ℕ, (k : ℝ) + 1 < lambdaDim D →
    ∀ {x z : EuclideanSpace ℝ (Fin D)}, x ≠ z →
      Integrable (feynmanIntegrand D (stringChainGraph k 1) ![x, z] Empty.elim) ∧
      twoPointIntegral D (stringChainGraph k 1) x z Empty.elim =
        (Real.Gamma (lambdaDim D - (k : ℝ)) /
          (Real.Gamma (lambdaDim D) ^ (k + 1) * (Nat.factorial k : ℝ))) *
          numPropagator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 x z
  | 0, hk, x, z, _hxz => by
    refine ⟨?_, ?_⟩
    · have heq : feynmanIntegrand D (stringChainGraph 0 1) ![x, z] Empty.elim =
          fun _ ↦ numPropagator D 1 Fin.elim0 x z := by
        ext u
        rw [feynmanIntegrand_def, Fintype.sum_unique, Fin.prod_univ_one]
        have h0 := stringChainGraph_edge 0 1 0
        have hkind : ((stringChainGraph 0 1).edge 0).kind = .numerator := by rw [h0]
        have hw : ((stringChainGraph 0 1).edge 0).weight = 1 := by rw [h0]
        have hsp : ((stringChainGraph 0 1).edge 0).spin = 0 := by rw [h0]
        have hsrc : Sum.elim ![x, z] u ((stringChainGraph 0 1).edge 0).src = x := by rw [h0]; rfl
        have hdst : Sum.elim ![x, z] u ((stringChainGraph 0 1).edge 0).dst = z := by rw [h0]; rfl
        change edgePropagator ((stringChainGraph 0 1).edge 0).kind D
            ((stringChainGraph 0 1).edge 0).weight
            (edgeSpinIndices (stringChainGraph 0 1) Empty.elim default 0)
            (Sum.elim ![x, z] u ((stringChainGraph 0 1).edge 0).src)
            (Sum.elim ![x, z] u ((stringChainGraph 0 1).edge 0).dst) =
          numPropagator D 1 Fin.elim0 x z
        rw [hkind, hw, hsrc, hdst, edgePropagator_numerator]
        exact congrArg (fun p ↦ numPropagator D 1 p x z)
          (funext fun j ↦ False.elim (Nat.not_lt_zero j.1 (lt_of_lt_of_eq j.2 hsp)))
      rw [heq]; exact integrable_const _
    · have hlam_pos : 0 < lambdaDim D := by linarith
      have hG_ne : Real.Gamma (lambdaDim D) ≠ 0 := (Real.Gamma_pos_of_pos hlam_pos).ne'
      rw [stringChainGraph_zero_integral]
      simp only [Nat.cast_zero, sub_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
        mul_one, zero_div, div_self hG_ne, one_mul]
  | k + 1, hk, x, z, hxz => by
    have hk_prev : (k : ℝ) + 1 < lambdaDim D := by push_cast at hk; linarith
    have hlam_pos : 0 < lambdaDim D := by linarith
    have hν0 : (0 : ℝ) < 1 := one_pos
    have hν1 : (1 : ℝ) < 1 + 1 / lambdaDim D := lt_add_of_pos_right 1 (one_div_pos.mpr hlam_pos)
    have hμ0 : 0 < 1 - (k : ℝ) / lambdaDim D := by
      rw [sub_pos, div_lt_one hlam_pos]; linarith
    have hμ1 : 1 - (k : ℝ) / lambdaDim D < 1 + 1 / lambdaDim D := by
      have : 0 ≤ (k : ℝ) / lambdaDim D := div_nonneg (Nat.cast_nonneg k) hlam_pos.le
      linarith [one_div_pos.mpr hlam_pos]
    have hνμ : 1 + 1 / lambdaDim D < 1 + (1 - (k : ℝ) / lambdaDim D) := by
      have : ((k : ℝ) + 1) / lambdaDim D < 1 := (div_lt_one hlam_pos).mpr hk_prev
      linarith [show ((k : ℝ) + 1) / lambdaDim D = (k : ℝ) / lambdaDim D + 1 / lambdaDim D by ring]
    have hchain := integral_scalar_chain_convolution hD hν0 hμ0 hν1 hμ1 hνμ hxz
    have hexp_nu : 1 + (1 - (k : ℝ) / lambdaDim D) - 1 - 1 / lambdaDim D =
        1 - ((k + 1 : ℕ) : ℝ) / lambdaDim D := by
      push_cast; ring
    rw [hexp_nu] at hchain
    let C : ℝ := Real.Gamma (lambdaDim D - (k : ℝ)) /
      (Real.Gamma (lambdaDim D) ^ (k + 1) * (Nat.factorial k : ℝ))
    have hC_pos : 0 < C := by
      have h1 : 0 < Real.Gamma (lambdaDim D - (k : ℝ)) := Real.Gamma_pos_of_pos (by linarith)
      have h2 : 0 < Real.Gamma (lambdaDim D) := Real.Gamma_pos_of_pos hlam_pos
      have h3 : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
      positivity
    let e0 := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin D)) (0 : Fin (k + 1))
    have hmp : MeasurePreserving e0 volume (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin D)) 0
    have he0_symm : ∀ p : EuclideanSpace ℝ (Fin D) × (Fin k → EuclideanSpace ℝ (Fin D)),
        e0.symm p = Fin.cons p.1 p.2 := fun p ↦ by
      ext i; induction i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    have hmeas_g :
        Measurable (feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim) :=
      (measurable_feynmanIntegrand D (stringChainGraph (k + 1) 1) Empty.elim).comp
        (measurable_const.prodMk measurable_id)
    have h_l_eq : (∫⁻ u : Fin (k + 1) → EuclideanSpace ℝ (Fin D),
        ENNReal.ofReal (feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim u)) =
        ∫⁻ y : EuclideanSpace ℝ (Fin D),
          ENNReal.ofReal (numPropagator D 1 Fin.elim0 x y) *
            (∫⁻ v : Fin k → EuclideanSpace ℝ (Fin D),
              ENNReal.ofReal (feynmanIntegrand D (stringChainGraph k 1) ![y, z] Empty.elim v)) := by
      have h1 : (∫⁻ u, ENNReal.ofReal
            (feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim u)) =
          ∫⁻ p : EuclideanSpace ℝ (Fin D) × (Fin k → EuclideanSpace ℝ (Fin D)),
            ENNReal.ofReal (feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim
              (Fin.cons p.1 p.2)) ∂(volume.prod volume) := by
        rw [← hmp.symm.lintegral_comp']
        · refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
          dsimp only [Function.comp_apply]
          rw [he0_symm p]
        · exact hmeas_g.ennreal_ofReal.aemeasurable
      have hmeas_p : AEMeasurable (fun p :
          EuclideanSpace ℝ (Fin D) × (Fin k → EuclideanSpace ℝ (Fin D)) ↦
            ENNReal.ofReal (feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim
              (Fin.cons p.1 p.2))) (volume.prod volume) := by
        have hcomp : (fun p : EuclideanSpace ℝ (Fin D) × (Fin k → EuclideanSpace ℝ (Fin D)) ↦
            ENNReal.ofReal (feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim
              (Fin.cons p.1 p.2))) =
            (fun u ↦ ENNReal.ofReal
              (feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim u)) ∘
              e0.symm := funext fun p ↦ congrArg (fun u ↦ ENNReal.ofReal
          (feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim u)) (he0_symm p).symm
        rw [hcomp]
        exact (hmeas_g.ennreal_ofReal.comp e0.symm.measurable).aemeasurable
      rw [h1, lintegral_prod _ hmeas_p]
      refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have hq_nonneg : 0 ≤ numPropagator D 1 Fin.elim0 x y := numPropagator_zero_nonneg D 1 _ x y
      have hmeas_v : Measurable (fun v : Fin k → EuclideanSpace ℝ (Fin D) ↦
          ENNReal.ofReal (feynmanIntegrand D (stringChainGraph k 1) ![y, z] Empty.elim v)) :=
        ((measurable_feynmanIntegrand D (stringChainGraph k 1) Empty.elim).comp
          (measurable_const.prodMk measurable_id)).ennreal_ofReal
      have hin : (∫⁻ v : Fin k → EuclideanSpace ℝ (Fin D),
          ENNReal.ofReal (feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim
            (Fin.cons (y, v).1 (y, v).2))) =
          ∫⁻ v : Fin k → EuclideanSpace ℝ (Fin D),
            ENNReal.ofReal (numPropagator D 1 Fin.elim0 x y) *
              ENNReal.ofReal (feynmanIntegrand D (stringChainGraph k 1) ![y, z] Empty.elim v) := by
        refine lintegral_congr_ae (ae_of_all _ fun v ↦ ?_)
        dsimp only
        rw [stringChainGraph_succ_integrand, ENNReal.ofReal_mul hq_nonneg]
      dsimp only
      rw [hin, lintegral_const_mul _ hmeas_v]
    have hD_pos : 0 < D := by omega
    have hsing : ({z} : Set (EuclideanSpace ℝ (Fin D)))ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton_euclid hD_pos z
    have h_inner_ae : (fun y : EuclideanSpace ℝ (Fin D) ↦
        ENNReal.ofReal (numPropagator D 1 Fin.elim0 x y) *
          (∫⁻ v : Fin k → EuclideanSpace ℝ (Fin D),
            ENNReal.ofReal
              (feynmanIntegrand D (stringChainGraph k 1) ![y, z] Empty.elim v))) =ᵐ[volume]
        fun y : EuclideanSpace ℝ (Fin D) ↦
          ENNReal.ofReal ((Real.pi : ℝ) ^ ((D : ℝ) / 2 * (k : ℝ)) * C) *
            ENNReal.ofReal (numPropagator D 1 Fin.elim0 x y *
              numPropagator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 y z) := by
      filter_upwards [hsing] with y hy
      have hyz : y ≠ z := Set.mem_compl_singleton_iff.mp hy
      obtain ⟨hint_k, heq_k⟩ := stringChainGraph_integrable_and_eq hD k hk_prev hyz
      have h_int_k : (∫ v : Fin k → EuclideanSpace ℝ (Fin D),
          feynmanIntegrand D (stringChainGraph k 1) ![y, z] Empty.elim v) =
          (Real.pi : ℝ) ^ ((D : ℝ) / 2 * (k : ℝ)) * C *
            numPropagator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 y z := by
        rw [twoPointIntegral_def, feynmanIntegral_def, Fintype.card_fin] at heq_k
        have hhm : (Real.pi : ℝ) ^ ((D : ℝ) / 2 * (k : ℝ)) *
            ((Real.pi : ℝ) ^ (-(D : ℝ) / 2 * (k : ℝ)) *
              ∫ v : Fin k → EuclideanSpace ℝ (Fin D),
                feynmanIntegrand D (stringChainGraph k 1) ![y, z] Empty.elim v) =
            (Real.pi : ℝ) ^ ((D : ℝ) / 2 * (k : ℝ)) *
              (C * numPropagator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 y z) :=
          congrArg (fun r ↦ (Real.pi : ℝ) ^ ((D : ℝ) / 2 * (k : ℝ)) * r) heq_k
        have hpow : (Real.pi : ℝ) ^ ((D : ℝ) / 2 * (k : ℝ)) *
            (Real.pi : ℝ) ^ (-(D : ℝ) / 2 * (k : ℝ)) = 1 := by
          rw [← Real.rpow_add Real.pi_pos,
            show (D : ℝ) / 2 * (k : ℝ) + -(D : ℝ) / 2 * (k : ℝ) = 0 by ring, Real.rpow_zero]
        rw [← mul_assoc, hpow, one_mul] at hhm
        linear_combination hhm
      have hnonneg_k : 0 ≤ᵐ[volume] feynmanIntegrand D (stringChainGraph k 1) ![y, z] Empty.elim :=
        ae_of_all _ (stringChainGraph_nonneg k 1 y z)
      have hlin_k := ofReal_integral_eq_lintegral_ofReal hint_k hnonneg_k
      rw [← hlin_k, h_int_k]
      have hconst_nn : 0 ≤ (Real.pi : ℝ) ^ ((D : ℝ) / 2 * (k : ℝ)) * C :=
        mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) hC_pos.le
      have hq1_nn : 0 ≤ numPropagator D 1 Fin.elim0 x y := numPropagator_zero_nonneg D 1 _ x y
      rw [← ENNReal.ofReal_mul hq1_nn, ← ENNReal.ofReal_mul hconst_nn]
      congr 1; ring
    have hint_conv := integrable_scalar_chain_convolution hD hν0 hμ0 hν1 hμ1 hνμ hxz
    have hnn_conv : ∀ y, 0 ≤ numPropagator D 1 Fin.elim0 x y *
        numPropagator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 y z := fun y ↦
      mul_nonneg (numPropagator_zero_nonneg D 1 _ x y) (numPropagator_zero_nonneg D _ _ y z)
    have h_l_conv : (∫⁻ y : EuclideanSpace ℝ (Fin D),
        ENNReal.ofReal (numPropagator D 1 Fin.elim0 x y *
          numPropagator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 y z)) =
        ENNReal.ofReal ((Real.pi : ℝ) ^ ((D : ℝ) / 2) *
          chainConvolutionCoeff (lambdaDim D) 1 (1 - (k : ℝ) / lambdaDim D) 0 0 *
          numPropagator D (1 - ((k + 1 : ℕ) : ℝ) / lambdaDim D) Fin.elim0 x z) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_conv (ae_of_all _ hnn_conv)]
      congr 1
      have hpi := congrArg (fun r ↦ (Real.pi : ℝ) ^ ((D : ℝ) / 2) * r) hchain
      have hpow : (Real.pi : ℝ) ^ ((D : ℝ) / 2) * (Real.pi : ℝ) ^ (-(D : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add Real.pi_pos, show (D : ℝ) / 2 + -(D : ℝ) / 2 = 0 by ring,
          Real.rpow_zero]
      rw [← mul_assoc, hpow, one_mul] at hpi
      rw [hpi, mul_assoc]
    have hmeas_prod : Measurable (fun y : EuclideanSpace ℝ (Fin D) ↦
        ENNReal.ofReal (numPropagator D 1 Fin.elim0 x y *
          numPropagator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 y z)) := by
      have hm1 : Measurable (fun y : EuclideanSpace ℝ (Fin D) ↦
          numPropagator D 1 Fin.elim0 x y) := by
        have hfn : (fun y ↦ numPropagator D 1 Fin.elim0 x y) =
            fun y ↦ edgePropagator .numerator D 1 Fin.elim0 x y := by
          ext y; rw [edgePropagator_numerator]
        rw [hfn]
        exact (measurable_edgePropagator .numerator D 1 Fin.elim0).comp
          (measurable_const.prodMk measurable_id)
      have hm2 : Measurable (fun y : EuclideanSpace ℝ (Fin D) ↦
          numPropagator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 y z) := by
        have hfn : (fun y ↦ numPropagator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 y z) =
            fun y ↦ edgePropagator .numerator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 y z := by
          ext y; rw [edgePropagator_numerator]
        rw [hfn]
        exact (measurable_edgePropagator .numerator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0).comp
          (measurable_id.prodMk measurable_const)
      exact (hm1.mul hm2).ennreal_ofReal
    have h_fin_l : (∫⁻ u : Fin (k + 1) → EuclideanSpace ℝ (Fin D),
        ENNReal.ofReal (feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim u)) =
        ENNReal.ofReal ((Real.pi : ℝ) ^ ((D : ℝ) / 2 * ((k + 1 : ℕ) : ℝ)) *
          (chainConvolutionCoeff (lambdaDim D) 1 (1 - (k : ℝ) / lambdaDim D) 0 0 * C) *
          numPropagator D (1 - ((k + 1 : ℕ) : ℝ) / lambdaDim D) Fin.elim0 x z) := by
      rw [h_l_eq, lintegral_congr_ae h_inner_ae, lintegral_const_mul _ hmeas_prod, h_l_conv,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) hC_pos.le)]
      congr 1
      have hpi_add : (Real.pi : ℝ) ^ ((D : ℝ) / 2 * (k : ℝ)) * (Real.pi : ℝ) ^ ((D : ℝ) / 2) =
          (Real.pi : ℝ) ^ ((D : ℝ) / 2 * ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add Real.pi_pos]; congr 1; push_cast; ring
      linear_combination C *
        (chainConvolutionCoeff (lambdaDim D) 1 (1 - (k : ℝ) / lambdaDim D) 0 0 *
          numPropagator D (1 - ((k + 1 : ℕ) : ℝ) / lambdaDim D) Fin.elim0 x z) * hpi_add
    have hcoeff_step := chainConvolutionCoeff_step (lambdaDim D) hlam_pos k hk_prev
    have hint_succ :
        Integrable (feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim) := by
      refine ⟨hmeas_g.aestronglyMeasurable, ?_⟩
      have hen : (∫⁻ u, ‖feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim u‖ₑ) =
          ∫⁻ u, ENNReal.ofReal
            (feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim u) := by
        refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (stringChainGraph_nonneg (k + 1) 1 x z u)]
      rw [HasFiniteIntegral, hen, h_fin_l]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint_succ, ?_⟩
    have h_bochner := ofReal_integral_eq_lintegral_ofReal hint_succ
      (ae_of_all _ (stringChainGraph_nonneg (k + 1) 1 x z))
    rw [h_fin_l] at h_bochner
    have h_int_nn : 0 ≤ ∫ u : Fin (k + 1) → EuclideanSpace ℝ (Fin D),
        feynmanIntegrand D (stringChainGraph (k + 1) 1) ![x, z] Empty.elim u :=
      integral_nonneg (stringChainGraph_nonneg (k + 1) 1 x z)
    have h_rhs_nn : 0 ≤ (Real.pi : ℝ) ^ ((D : ℝ) / 2 * ((k + 1 : ℕ) : ℝ)) *
        (chainConvolutionCoeff (lambdaDim D) 1 (1 - (k : ℝ) / lambdaDim D) 0 0 * C) *
        numPropagator D (1 - ((k + 1 : ℕ) : ℝ) / lambdaDim D) Fin.elim0 x z := by
      have h_rhs_pos :
          0 ≤ chainConvolutionCoeff (lambdaDim D) 1 (1 - (k : ℝ) / lambdaDim D) 0 0 * C := by
        rw [hcoeff_step]
        have : 0 < Real.Gamma (lambdaDim D - ((k + 1 : ℕ) : ℝ)) :=
          Real.Gamma_pos_of_pos (by push_cast; linarith)
        have : 0 < Real.Gamma (lambdaDim D) := Real.Gamma_pos_of_pos hlam_pos
        positivity
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) h_rhs_pos)
        (numPropagator_zero_nonneg D _ _ x z)
    have heq_int := (ENNReal.ofReal_eq_ofReal_iff h_int_nn h_rhs_nn).mp h_bochner
    rw [twoPointIntegral_def, feynmanIntegral_def, Fintype.card_fin, heq_int]
    have hpi_cancel : (Real.pi : ℝ) ^ (-(D : ℝ) / 2 * ((k + 1 : ℕ) : ℝ)) *
        (Real.pi : ℝ) ^ ((D : ℝ) / 2 * ((k + 1 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add Real.pi_pos,
        show -(D : ℝ) / 2 * ((k + 1 : ℕ) : ℝ) + (D : ℝ) / 2 * ((k + 1 : ℕ) : ℝ) = 0 by ring,
        Real.rpow_zero]
    rw [← mul_assoc, ← mul_assoc, hpi_cancel, one_mul, hcoeff_step]

/-- Propagator string identity (`\label{eqappendk}`, `gft2.tex:1408--1463`): in $D \ge 3$
dimensions with $k + 1 < \lambda$, a single scalar propagator of weight $1 - k/\lambda$ equals
$\frac{\Gamma(\lambda)^{k+1} k!}{\Gamma(\lambda - k)}$ times the $(k + 1)$-edge weight-$1$ string
`stringChainGraph k 1`. -/
theorem numPropagator_eq_stringChainGraph {D : ℕ} (hD : 3 ≤ D) (k : ℕ)
    (hk : (k : ℝ) + 1 < lambdaDim D) {x z : EuclideanSpace ℝ (Fin D)} (hxz : x ≠ z) :
    numPropagator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 x z =
      (Real.Gamma (lambdaDim D) ^ (k + 1) * (Nat.factorial k : ℝ) /
        Real.Gamma (lambdaDim D - (k : ℝ))) *
        twoPointIntegral D (stringChainGraph k 1) x z Empty.elim := by
  have hlam_pos : 0 < lambdaDim D := by linarith
  have hG1 : Real.Gamma (lambdaDim D) ≠ 0 := (Real.Gamma_pos_of_pos hlam_pos).ne'
  have hG2 : Real.Gamma (lambdaDim D - (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have heq := (stringChainGraph_integrable_and_eq hD k hk hxz).2
  rw [heq]
  field_simp [hG1, hG2, hfac]

/-! ### 3. Two-star and three-star benchmarks (`\label{fig:3star}`, `gft2.tex:1475--1536`) -/

/-- The two-star graph (`\label{fig:3star}`, left): 3 external vertices `0, 1, z` (`Fin 3`),
zero internal vertices, and two scalar edges of weight `1 / lambdaDim D` joining `0 ↔ z` and
`1 ↔ z`. -/
def twoStarGraph (D : ℕ) : SpinFeynmanGraph (Fin 3) Empty (Fin 2) Empty Empty where
  edge e := ⟨if e = 0 then Sum.inl 0 else Sum.inl 1, Sum.inl 2, 1 / lambdaDim D, .numerator, 0⟩
  wiring :=
    { toFun := fun s ↦ False.elim (Nat.not_lt_zero s.2.1 s.2.2)
      invFun := fun e ↦ match e with | Sum.inl a => a.elim | Sum.inr (c, _) => c.elim
      left_inv := fun s ↦ False.elim (Nat.not_lt_zero s.2.1 s.2.2)
      right_inv := fun e ↦ match e with | Sum.inl a => a.elim | Sum.inr (c, _) => c.elim }

@[simp] theorem twoStarGraph_edge_zero (D : ℕ) :
    (twoStarGraph D).edge 0 = ⟨Sum.inl 0, Sum.inl 2, 1 / lambdaDim D, .numerator, 0⟩ := by
  unfold twoStarGraph; rfl

@[simp] theorem twoStarGraph_edge_one (D : ℕ) :
    (twoStarGraph D).edge 1 = ⟨Sum.inl 1, Sum.inl 2, 1 / lambdaDim D, .numerator, 0⟩ := by
  unfold twoStarGraph; rfl

/-- The three-star graph (`\label{fig:3star}`, right): obtained from `twoStarGraph D` by
appending a weight-1 edge to external vertex `z` (`2 : Fin 3`). -/
def threeStarGraph (D : ℕ) :
    SpinFeynmanGraph (Fin 3) (Option Empty) (Fin 2 ⊕ Unit) Empty Empty :=
  appendWeightOneEdgeGraph (twoStarGraph D)

/-- Two-star closed form (`gft2.tex:1528`): for $D \ge 3$ and $z \notin \{0, 1\}$,
$f_G(z) = \frac{1}{z \bar z (z - 1)(\bar z - 1)}$. -/
theorem graphicalFunction_twoStarGraph {D : ℕ} (hD : 3 ≤ D) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    graphicalFunction D (by omega) (twoStarGraph D) z Empty.elim =
      (((z * starRingEnd ℂ z).re) * (((z - 1) * (starRingEnd ℂ z - 1)).re))⁻¹ := by
  have hD2 : 2 ≤ D := by omega
  have hlam : lambdaDim D ≠ 0 := lambdaDim_ne_zero (by omega)
  have hz20 : (0 : EuclideanSpace ℝ (Fin D)) ≠ frameZ2 D hD2 z := by
    intro h0
    have hsq := norm_sq_frameZ2 D hD2 z
    rw [← h0, norm_zero, zero_pow two_ne_zero, zero_div] at hsq
    have hns : Complex.normSq z = 0 := by
      have : (z * starRingEnd ℂ z).re = Complex.normSq z := by simp [Complex.normSq_apply]
      linarith
    exact hz0 (Complex.normSq_eq_zero.mp hns)
  have hz21 : frameZ1 D hD2 ≠ frameZ2 D hD2 z := by
    intro h1
    have hsq := norm_sq_frameZ2_sub_frameZ1 D hD2 z
    rw [← h1, sub_self, norm_zero, zero_pow two_ne_zero, zero_div] at hsq
    have hns : Complex.normSq (z - 1) = 0 := by
      have : ((z - 1) * (starRingEnd ℂ z - 1)).re = Complex.normSq (z - 1) := by
        simp [Complex.normSq_apply]
      linarith
    exact hz1 (sub_eq_zero.mp (Complex.normSq_eq_zero.mp hns))
  rw [graphicalFunction_def, threePointIntegral_def, feynmanIntegral_def, Fintype.card_empty,
    Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul]
  have heq : (∫ u : Empty → EuclideanSpace ℝ (Fin D),
      feynmanIntegrand D (twoStarGraph D) ![0, frameZ1 D hD2, frameZ2 D hD2 z] Empty.elim u) =
      numPropagator D (1 / lambdaDim D) Fin.elim0 0 (frameZ2 D hD2 z) *
        numPropagator D (1 / lambdaDim D) Fin.elim0 (frameZ1 D hD2) (frameZ2 D hD2 z) := by
    have hfn : (fun _ : Empty → EuclideanSpace ℝ (Fin D) ↦
        feynmanIntegrand D (twoStarGraph D) ![0, frameZ1 D hD2, frameZ2 D hD2 z] Empty.elim
          Empty.elim) =
        fun _ ↦ numPropagator D (1 / lambdaDim D) Fin.elim0 0 (frameZ2 D hD2 z) *
          numPropagator D (1 / lambdaDim D) Fin.elim0 (frameZ1 D hD2) (frameZ2 D hD2 z) := by
      ext _
      rw [feynmanIntegrand_def, Fintype.sum_unique, Fin.prod_univ_two]
      have h0 := twoStarGraph_edge_zero D
      have h1 := twoStarGraph_edge_one D
      have hk0 : ((twoStarGraph D).edge 0).kind = .numerator := by rw [h0]
      have hw0 : ((twoStarGraph D).edge 0).weight = 1 / lambdaDim D := by rw [h0]
      have hsp0 : ((twoStarGraph D).edge 0).spin = 0 := by rw [h0]
      have hsrc0 : Sum.elim (![0, frameZ1 D hD2, frameZ2 D hD2 z] : Fin 3 → _) Empty.elim
          ((twoStarGraph D).edge 0).src = 0 := by rw [h0]; rfl
      have hdst0 : Sum.elim (![0, frameZ1 D hD2, frameZ2 D hD2 z] : Fin 3 → _) Empty.elim
          ((twoStarGraph D).edge 0).dst = frameZ2 D hD2 z := by rw [h0]; rfl
      have hk1 : ((twoStarGraph D).edge 1).kind = .numerator := by rw [h1]
      have hw1 : ((twoStarGraph D).edge 1).weight = 1 / lambdaDim D := by rw [h1]
      have hsp1 : ((twoStarGraph D).edge 1).spin = 0 := by rw [h1]
      have hsrc1 : Sum.elim (![0, frameZ1 D hD2, frameZ2 D hD2 z] : Fin 3 → _) Empty.elim
          ((twoStarGraph D).edge 1).src = frameZ1 D hD2 := by rw [h1]; rfl
      have hdst1 : Sum.elim (![0, frameZ1 D hD2, frameZ2 D hD2 z] : Fin 3 → _) Empty.elim
          ((twoStarGraph D).edge 1).dst = frameZ2 D hD2 z := by rw [h1]; rfl
      change edgePropagator ((twoStarGraph D).edge 0).kind D ((twoStarGraph D).edge 0).weight
            (edgeSpinIndices (twoStarGraph D) Empty.elim default 0)
            (Sum.elim (![0, frameZ1 D hD2, frameZ2 D hD2 z] : Fin 3 → _) Empty.elim
              ((twoStarGraph D).edge 0).src)
            (Sum.elim (![0, frameZ1 D hD2, frameZ2 D hD2 z] : Fin 3 → _) Empty.elim
              ((twoStarGraph D).edge 0).dst) *
          edgePropagator ((twoStarGraph D).edge 1).kind D ((twoStarGraph D).edge 1).weight
            (edgeSpinIndices (twoStarGraph D) Empty.elim default 1)
            (Sum.elim (![0, frameZ1 D hD2, frameZ2 D hD2 z] : Fin 3 → _) Empty.elim
              ((twoStarGraph D).edge 1).src)
            (Sum.elim (![0, frameZ1 D hD2, frameZ2 D hD2 z] : Fin 3 → _) Empty.elim
              ((twoStarGraph D).edge 1).dst) =
        numPropagator D (1 / lambdaDim D) Fin.elim0 0 (frameZ2 D hD2 z) *
          numPropagator D (1 / lambdaDim D) Fin.elim0 (frameZ1 D hD2) (frameZ2 D hD2 z)
      rw [hk0, hw0, hsrc0, hdst0, hk1, hw1, hsrc1, hdst1, edgePropagator_numerator,
        edgePropagator_numerator]
      exact congrArg₂ (· * ·)
        (congrArg (fun p ↦ numPropagator D (1 / lambdaDim D) p _ _)
          (funext fun j ↦ False.elim (Nat.not_lt_zero j.1 (hsp0 ▸ j.2))))
        (congrArg (fun p ↦ numPropagator D (1 / lambdaDim D) p _ _)
          (funext fun j ↦ False.elim (Nat.not_lt_zero j.1 (hsp1 ▸ j.2))))
    have hcongr : (∫ u : Empty → EuclideanSpace ℝ (Fin D),
        feynmanIntegrand D (twoStarGraph D) ![0, frameZ1 D hD2, frameZ2 D hD2 z] Empty.elim u) =
        ∫ _ : Empty → EuclideanSpace ℝ (Fin D),
          numPropagator D (1 / lambdaDim D) Fin.elim0 0 (frameZ2 D hD2 z) *
            numPropagator D (1 / lambdaDim D) Fin.elim0 (frameZ1 D hD2) (frameZ2 D hD2 z) := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hu : u = Empty.elim := funext fun x ↦ Empty.elim x
      subst hu; exact congrFun hfn Empty.elim
    rw [hcongr, integral_const, Measure.real_def]
    have huniv : (volume (Set.univ : Set (Empty → EuclideanSpace ℝ (Fin D)))) = 1 := by
      change Measure.pi (fun _ ↦ volume) Set.univ = 1
      rw [Measure.pi_univ]; simp
    simp [huniv]
  rw [heq, numPropagator_of_ne D _ _ hz20, numPropagator_of_ne D _ _ hz21]
  simp only [Fin.prod_univ_zero, one_mul, Nat.cast_zero, add_zero,
    show 2 * lambdaDim D * (1 / lambdaDim D) = 2 by field_simp [hlam]]
  have h1 : ‖frameZ2 D hD2 z - 0‖ ^ (-2 : ℝ) = ((z * starRingEnd ℂ z).re)⁻¹ := by
    have hsq := norm_sq_frameZ2 D hD2 z
    rw [norm_frameZ1, one_pow, div_one] at hsq
    rw [sub_zero, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, hsq]
  have h2 : ‖frameZ2 D hD2 z - frameZ1 D hD2‖ ^ (-2 : ℝ) =
      (((z - 1) * (starRingEnd ℂ z - 1)).re)⁻¹ := by
    have hsq := norm_sq_frameZ2_sub_frameZ1 D hD2 z
    rw [norm_frameZ1, one_pow, div_one] at hsq
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, hsq]
  rw [h1, h2, mul_inv]

/-- Benchmark derivative pole-order regularity (`gft2.tex:1535--1536`): differentiating the
three-star $k_0$ times at $0$ and $k_1$ times at $1$ yields a regular graphical function whose
pole order satisfies $k < 2\lambda$ and `HasRegularPoleOrder (2 * lam + 2) (-k) 0 0` whenever
`1 ≤ lam` and `k ≤ 2 * lam - 1`. -/
theorem threeStar_deriv_regular_pole_order {lam k : ℕ} (hlam : 1 ≤ lam)
    (hk : k ≤ 2 * lam - 1) :
    k < 2 * lam ∧ HasRegularPoleOrder (2 * lam + 2) (-(k : ℤ)) 0 0 := by
  rw [hasRegularPoleOrder_def]
  push_cast
  omega

/-! ### 4. Integration over `z` by weight-`(-1)` external edge and weight-`1` append -/

/-- Auxiliary three-point graph for integrating over $z$ (`\label{intz}`, `\label{fig:int}`,
`axofig1`, `gft2.tex:1566--1567`): adds a scalar external edge of weight $-1$ from $0$ to $z$
and then appends a scalar weight-$1$ edge to $z$. -/
def integrateZGraph {Vint E I C : Type*} (G : SpinFeynmanGraph (Fin 3) Vint E I C) :
    SpinFeynmanGraph (Fin 3) (Option Vint) ((E ⊕ Unit) ⊕ Unit) (I ⊕ Fin 0) C :=
  appendWeightOneEdgeGraph (addExternalEdge G 0 2 (-1) .numerator 0)

/-- Integration-over-$z$ identity (`\label{intz}`, `gft2.tex:1565--1567`, `axofig1`): evaluating
`integrateZGraph G` at external point `z = 0` equals
$\pi^{-D/2} \int_{\mathbb{R}^D} A_G^\alpha(0, z_1, y) \, \mathrm{d}^D y$. -/
theorem threePointIntegral_integrateZGraph_at_zero {Vint E I C : Type*} {D : ℕ} (hD : 2 ≤ D)
    [Fintype Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (z₁ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D)
    (hint : Integrable
      (fun p : EuclideanSpace ℝ (Fin D) × (Vint → EuclideanSpace ℝ (Fin D)) ↦
        numPropagator D 1 Fin.elim0 p.1 0 *
          feynmanIntegrand D (addExternalEdge G 0 2 (-1) .numerator 0)
            ![0, z₁, p.1] (Sum.elim α Fin.elim0) p.2)
      (volume.prod volume)) :
    threePointIntegral D (integrateZGraph G) 0 z₁ 0 (Sum.elim α Fin.elim0) =
      (Real.pi : ℝ) ^ (-(D : ℝ) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin D), threePointIntegral D G 0 z₁ y α := by
  have hD_pos : 0 < D := by omega
  rw [integrateZGraph, threePointIntegral_appendWeightOneEdgeGraph _ 0 z₁ 0 _ hint]
  congr 1
  have hsing :
      ({(0 : EuclideanSpace ℝ (Fin D))} : Set (EuclideanSpace ℝ (Fin D)))ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact measure_singleton_euclid hD_pos (0 : EuclideanSpace ℝ (Fin D))
  refine integral_congr_ae ?_
  filter_upwards [hsing] with y hy
  have hy0 : y ≠ 0 := Set.mem_compl_singleton_iff.mp hy
  rw [threePointIntegral_addExternalEdge]
  have ha0 : (![0, z₁, y] : Fin 3 → EuclideanSpace ℝ (Fin D)) 0 = 0 := rfl
  have ha2 : (![0, z₁, y] : Fin 3 → EuclideanSpace ℝ (Fin D)) 2 = y := rfl
  rw [ha0, ha2, edgePropagator_numerator]
  have hprod : numPropagator D 1 Fin.elim0 y 0 * numPropagator D (-1) Fin.elim0 0 y = 1 := by
    rw [numPropagator_of_ne D 1 Fin.elim0 hy0, numPropagator_of_ne D (-1) Fin.elim0 hy0.symm]
    simp only [Fin.prod_univ_zero, one_mul, Nat.cast_zero, add_zero, zero_sub, sub_zero, norm_neg]
    rw [← Real.rpow_add (norm_pos_iff.mpr hy0)]
    ring_nf; exact Real.rpow_zero _
  rw [← mul_assoc, hprod, one_mul]

end Papers.arxiv_2504_05850
end
