module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Torres, Ramavarapu Sreenivas, Richard
   Sowers, "Path Enumeration by Position-Visit Counts in Recombining Trinomial Trees",
   arXiv:2510.02727 (v2), https://arxiv.org/abs/2510.02727v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Enumerative.TransitionCount
public import TauCeti.Combinatorics.Enumerative.LastExit
public import PaperLib.Combinatorics.MatrixTree.Directed

import Mathlib.Tactic

/-!
# Fixed-Transition Euler-Trail Enumeration and Last-Exit Reindexing

Formalizes Lemma from
Appendix M of `arXiv:2510.02727v2`:

- `transitionMultigraph N` on finite vertex type `V` with `N u v` parallel edges from `u` to `v`.
- `eulerTrailSeqs N s t` of length-`(∑ u, ∑ v, N u v)` vertex walks from `s` to `t` realizing `N`.
- `pathOfReindexedSuccessors_mem_eulerTrailSeqs` bridging to `TauCeti.LastExitAdmissible`.
- `card_eulerTrailSeqs_eq`: denominator-cleared BEST-theorem identity counting `eulerTrailSeqs`
  via `DirectedMultigraph.IsInArborescence`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2510_02727

section EulerTrail

/-- Directed multigraph on `V` having `N u v` parallel edges from `u` to `v`. -/
def transitionMultigraph {V : Type*} (N : V → V → ℕ) :
    DirectedMultigraph V (Σ u v : V, Fin (N u v)) where
  src e := e.1
  tgt e := e.2.1

/-- Source projection of `transitionMultigraph`. -/
@[simp] theorem transitionMultigraph_src {V : Type*} (N : V → V → ℕ)
    (e : Σ u v : V, Fin (N u v)) : (transitionMultigraph N).src e = e.1 := rfl

/-- Target projection of `transitionMultigraph`. -/
@[simp] theorem transitionMultigraph_tgt {V : Type*} (N : V → V → ℕ)
    (e : Σ u v : V, Fin (N u v)) : (transitionMultigraph N).tgt e = e.2.1 := rfl

private theorem card_transitionEdge {V : Type*} [Fintype V] (N : V → V → ℕ) :
    Fintype.card (Σ u v : V, Fin (N u v)) = ∑ u : V, ∑ v : V, N u v := by
  simp [Fintype.card_sigma]

/-- Count of edges from `u` to `v` in `transitionMultigraph N` equals `N u v`. -/
theorem card_transitionPair_eq {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → V → ℕ) (u v : V) :
    ((transitionMultigraph N).outEdges u |>.filter fun e ↦
      (transitionMultigraph N).tgt e = v).card = N u v := by
  classical
  rw [← Fintype.card_fin (N u v), ← Finset.card_univ]
  refine (Finset.card_bij (fun k _ ↦ ⟨u, v, k⟩)
    (fun k _ ↦ Finset.mem_filter.mpr
      ⟨((transitionMultigraph N).mem_outEdges u _).mpr rfl, rfl⟩)
    (fun _ _ _ _ h ↦ by simpa using h)
    (fun ⟨a, b, k⟩ he ↦ by
      obtain ⟨hs, ht⟩ := Finset.mem_filter.mp he
      have ha : a = u := ((transitionMultigraph N).mem_outEdges u _).mp hs
      have hb : b = v := ht; subst ha; subst hb; exact ⟨k, Finset.mem_univ _, rfl⟩)).symm

/-- Out-degree of vertex `u` in `transitionMultigraph N` equals the row sum `∑ v, N u v`. -/
theorem outdeg_transitionMultigraph {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → V → ℕ) (u : V) : (transitionMultigraph N).outdeg u = ∑ v : V, N u v := by
  classical
  rw [DirectedMultigraph.outdeg_def,
    Finset.card_eq_sum_card_fiberwise (f := (transitionMultigraph N).tgt)
      (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun v _ ↦ card_transitionPair_eq N u v

/-- In-degree of vertex `v` in `transitionMultigraph N` equals the column sum `∑ u, N u v`. -/
theorem indeg_transitionMultigraph {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → V → ℕ) (v : V) : (transitionMultigraph N).indeg v = ∑ u : V, N u v := by
  classical
  rw [DirectedMultigraph.indeg_def,
    Finset.card_eq_sum_card_fiberwise (f := (transitionMultigraph N).src)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Fintype.card_fin (N u v), ← Finset.card_univ]
  refine (Finset.card_bij (fun k _ ↦ ⟨u, v, k⟩)
    (fun k _ ↦ Finset.mem_filter.mpr
      ⟨((transitionMultigraph N).mem_inEdges v _).mpr rfl, rfl⟩)
    (fun _ _ _ _ h ↦ by simpa using h)
    (fun ⟨a, b, k⟩ he ↦ by
      obtain ⟨ht, hs⟩ := Finset.mem_filter.mp he
      have hb : b = v := ((transitionMultigraph N).mem_inEdges v _).mp ht
      have ha : a = u := hs; subst ha; subst hb; exact ⟨k, Finset.mem_univ _, rfl⟩)).symm

/-- Finite set $\mathcal E_{s,t}(N)$ of vertex sequences starting at `s`, ending at `t`, and
realizing transition counts `N`. -/
noncomputable def eulerTrailSeqs {V : Type*} [Fintype V]
    (N : V → V → ℕ) (s t : V) : Finset (Fin ((∑ u, ∑ v, N u v) + 1) → V) :=
  @Finset.filter _ (fun w : Fin ((∑ u, ∑ v, N u v) + 1) → V ↦
    w 0 = s ∧ w (Fin.last (∑ u, ∑ v, N u v)) = t ∧
      ∀ u v : V, TauCeti.transitionCount w u v = N u v)
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `eulerTrailSeqs`. -/
@[simp] theorem mem_eulerTrailSeqs {V : Type*} [Fintype V]
    {N : V → V → ℕ} {s t : V} {w : Fin ((∑ u, ∑ v, N u v) + 1) → V} :
    w ∈ eulerTrailSeqs N s t ↔ w 0 = s ∧ w (Fin.last (∑ u, ∑ v, N u v)) = t ∧
      ∀ u v : V, TauCeti.transitionCount w u v = N u v := by
  classical
  simp [eulerTrailSeqs]

/-- Reindexing the successor array of a sequence in `eulerTrailSeqs N s t` by a
`TauCeti.LastExitAdmissible` permutation family yields another sequence in `eulerTrailSeqs N s t`
with identical visit counts. -/
theorem pathOfReindexedSuccessors_mem_eulerTrailSeqs {V : Type*} [Fintype V]
    {N : V → V → ℕ} {s t : V} {w : Fin ((∑ u, ∑ v, N u v) + 1) → V}
    (hw : w ∈ eulerTrailSeqs N s t) (π : V → Equiv.Perm ℕ)
    (hπ : TauCeti.LastExitAdmissible π
      (fun k ↦ if h : k ≤ ∑ u, ∑ v, N u v then w ⟨k, Nat.lt_succ_of_le h⟩ else t)
      (∑ u, ∑ v, N u v)) :
    (fun i : Fin ((∑ u, ∑ v, N u v) + 1) ↦ TauCeti.pathOfReindexedSuccessors π
      (fun k ↦ if h : k ≤ ∑ u, ∑ v, N u v then w ⟨k, Nat.lt_succ_of_le h⟩ else t) i.1) ∈
      eulerTrailSeqs N s t ∧ ∀ u : V, TauCeti.visitCount (TauCeti.pathOfReindexedSuccessors π
        (fun k ↦ if h : k ≤ ∑ u, ∑ v, N u v then w ⟨k, Nat.lt_succ_of_le h⟩ else t))
          u (∑ u, ∑ v, N u v) = TauCeti.visitCount
        (fun k ↦ if h : k ≤ ∑ u, ∑ v, N u v then w ⟨k, Nat.lt_succ_of_le h⟩ else t)
          u (∑ u, ∑ v, N u v) := by
  classical
  let D := ∑ u, ∑ v, N u v
  let x : ℕ → V := fun k ↦ if h : k ≤ D then w ⟨k, Nat.lt_succ_of_le h⟩ else t
  have hw' := mem_eulerTrailSeqs.mp hw
  refine ⟨mem_eulerTrailSeqs.mpr ⟨?_, ?_, fun u v ↦ ?_⟩,
    fun u ↦ TauCeti.visitCount_pathOfReindexedSuccessors π x D hπ u⟩
  · simpa [TauCeti.pathOfReindexedSuccessors_zero, x] using hw'.1
  · change TauCeti.pathOfReindexedSuccessors π x D = t
    rw [TauCeti.pathOfReindexedSuccessors_eq π x D hπ]; dsimp only [x]; rw [dite_eq_left le_rfl]
    exact hw'.2.1
  · rw [TauCeti.transitionCount_pathOfReindexedSuccessors π x D hπ u v]
    have hxw : (fun i : Fin (D + 1) ↦ x i.1) = w := by ext i; simp [x, Nat.lt_succ_iff.mp i.2]
    exact hxw ▸ hw'.2.2 u v

private abbrev LabeledTrail {V : Type*} [Fintype V]
    (N : V → V → ℕ) (s t : V) : Type _ :=
  { p : (Fin ((∑ u, ∑ v, N u v) + 1) → V) ×
      (Fin (∑ u, ∑ v, N u v) ≃ (Σ u v : V, Fin (N u v))) //
    p.1 0 = s ∧ p.1 (Fin.last (∑ u, ∑ v, N u v)) = t ∧
    ∀ i : Fin (∑ u, ∑ v, N u v),
      (transitionMultigraph N).src (p.2 i) = p.1 i.castSucc ∧
      (transitionMultigraph N).tgt (p.2 i) = p.1 i.succ }

private theorem transitionCount_of_labeledTrail {V : Type*} [Fintype V]
    {N : V → V → ℕ} {s t : V} (p : LabeledTrail N s t) (u v : V) :
    TauCeti.transitionCount p.1.1 u v = N u v := by
  classical
  rw [TauCeti.transitionCount_eq_card_filter, ← Fintype.card_fin (N u v), ← Finset.card_univ]
  refine (Finset.card_bij (fun k _ ↦ p.1.2.symm ⟨u, v, k⟩) (fun k _ ↦ ?_)
    (fun _ _ _ _ h ↦ by simpa using p.1.2.symm.injective h) (fun i hi ↦ ?_)).symm
  · have hst := p.2.2.2 (p.1.2.symm ⟨u, v, k⟩)
    simp only [Equiv.apply_symm_apply, transitionMultigraph_src, transitionMultigraph_tgt] at hst
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst.1.symm, hst.2.symm⟩
  · obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hi).2
    have hst := p.2.2.2 i; rcases he : p.1.2 i with ⟨a, b, k⟩; rw [he] at hst
    have h1 : a = u := hst.1.trans hu; have h2 : b = v := hst.2.trans hv
    subst h1; subst h2; exact ⟨k, Finset.mem_univ _, p.1.2.symm_apply_eq.mpr he.symm⟩

private theorem card_labeledTrail_eq_card_eulerTrailSeqs_mul {V : Type*} [Fintype V]
    [DecidableEq V] (N : V → V → ℕ) (s t : V) : Fintype.card (LabeledTrail N s t) =
      (eulerTrailSeqs N s t).card * (∏ u : V, ∏ v : V, Nat.factorial (N u v)) := by
  classical
  let D := ∑ u : V, ∑ v : V, N u v; let E := Σ u v : V, Fin (N u v)
  let eq1 : LabeledTrail N s t ≃
      Σ w : {w : Fin (D + 1) → V // w ∈ eulerTrailSeqs N s t},
        {e : Fin D ≃ E // ∀ i : Fin D, (e i).1 = w.1 i.castSucc ∧ (e i).2.1 = w.1 i.succ} :=
    { toFun := fun p ↦ ⟨⟨p.1.1, mem_eulerTrailSeqs.mpr
        ⟨p.2.1, p.2.2.1, transitionCount_of_labeledTrail p⟩⟩,
        ⟨p.1.2, fun i ↦ by simpa using p.2.2.2 i⟩⟩
      invFun := fun q ↦ ⟨⟨q.1.1, q.2.1⟩, (mem_eulerTrailSeqs.mp q.1.2).1,
        (mem_eulerTrailSeqs.mp q.1.2).2.1, fun i ↦ by simpa using q.2.2 i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eq1, Fintype.card_sigma]
  have hfib : ∀ w : {w : Fin (D + 1) → V // w ∈ eulerTrailSeqs N s t},
      Fintype.card {e : Fin D ≃ E //
          ∀ i : Fin D, (e i).1 = w.1 i.castSucc ∧ (e i).2.1 = w.1 i.succ} =
        ∏ u : V, ∏ v : V, Nat.factorial (N u v) := fun w ↦ by
    let fFin : Fin D → V × V := fun i ↦ (w.1 i.castSucc, w.1 i.succ)
    let fEdge : E → V × V := fun e ↦ (e.1, e.2.1)
    let eq2 : {e : Fin D ≃ E //
          ∀ i : Fin D, (e i).1 = w.1 i.castSucc ∧ (e i).2.1 = w.1 i.succ} ≃
        (∀ uv : V × V, {i : Fin D // fFin i = uv} ≃ {e : E // fEdge e = uv}) :=
      { toFun := fun e uv ↦
          { toFun := fun i ↦ ⟨e.1 i.1, (Prod.ext (e.2 i.1).1 (e.2 i.1).2).trans i.2⟩
            invFun := fun x ↦ ⟨e.1.symm x.1, by
              have h := e.2 (e.1.symm x.1); rw [e.1.apply_symm_apply] at h
              exact (Prod.ext h.1 h.2).symm.trans x.2⟩
            left_inv := fun i ↦ Subtype.ext (e.1.symm_apply_apply i.1)
            right_inv := fun x ↦ Subtype.ext (e.1.apply_symm_apply x.1) }
        invFun := fun g ↦ ⟨(Equiv.sigmaFiberEquiv fFin).symm.trans
            ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv fEdge)),
          fun i ↦ Prod.ext_iff.mp (g (fFin i) ⟨i, rfl⟩).2⟩
        left_inv := fun _ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
        right_inv := fun _ ↦ funext fun _ ↦ Equiv.ext fun x ↦ by rcases x with ⟨i, rfl⟩; rfl }
    rw [Fintype.card_congr eq2, Fintype.card_pi]
    have hcard_uv : ∀ uv : V × V,
        Fintype.card ({i : Fin D // fFin i = uv} ≃ {e : E // fEdge e = uv}) =
          Nat.factorial (N uv.1 uv.2) := fun uv ↦ by
      have hc1 : Fintype.card {i : Fin D // fFin i = uv} = N uv.1 uv.2 := by
        have hw := (mem_eulerTrailSeqs.mp w.2).2.2 uv.1 uv.2
        rw [TauCeti.transitionCount_eq_card_filter, ← Fintype.card_coe] at hw
        simpa [fFin, Prod.ext_iff] using hw
      have hc2 : Fintype.card {e : E // fEdge e = uv} = N uv.1 uv.2 := by
        let eqE : {e : E // fEdge e = uv} ≃ Fin (N uv.1 uv.2) :=
          { toFun := fun ⟨⟨a, b, c⟩, hx⟩ ↦ by
              obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hx; dsimp only [fEdge] at h1 h2
              subst h1; subst h2; exact c
            invFun := fun k ↦ ⟨⟨uv.1, uv.2, k⟩, rfl⟩
            left_inv := fun ⟨⟨a, b, c⟩, hx⟩ ↦ by
              obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hx; dsimp only [fEdge] at h1 h2
              subst h1; subst h2; rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.card_congr eqE, Fintype.card_fin]
      exact (Fintype.card_congr (Equiv.equivCongr
        (Fintype.equivFinOfCardEq hc1) (Fintype.equivFinOfCardEq hc2))).trans
        (by rw [Fintype.card_perm, Fintype.card_fin])
    simp_rw [hcard_uv, Fintype.prod_prod_type]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

private abbrev LocalOrder {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → V → ℕ) (t : V) (φ : {u : V // u ≠ t} → (Σ u v : V, Fin (N u v)))
    (hsrc : ∀ u, (transitionMultigraph N).src (φ u) = u.1) (u : V) : Type _ :=
  { σ : Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u //
    ∀ hu : u ≠ t, (σ ⟨(transitionMultigraph N).outdeg u - 1,
      Nat.sub_lt (Finset.card_pos.mpr ⟨φ ⟨u, hu⟩,
        ((transitionMultigraph N).mem_outEdges u _).mpr (hsrc ⟨u, hu⟩)⟩)
        Nat.zero_lt_one⟩).1 = φ ⟨u, hu⟩ }

private theorem localOrder_heq {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ} {t : V}
    {φ₁ φ₂ : {u : V // u ≠ t} → (Σ u v : V, Fin (N u v))}
    {h1 : ∀ u, (transitionMultigraph N).src (φ₁ u) = u.1}
    {h2 : ∀ u, (transitionMultigraph N).src (φ₂ u) = u.1}
    (hφ : φ₁ = φ₂) {u : V} {a : LocalOrder N t φ₁ h1 u} {b : LocalOrder N t φ₂ h2 u}
    (hab : ∀ k, (a.1 k).1 = (b.1 k).1) : HEq a b := by
  subst hφ; exact heq_of_eq (Subtype.ext (Equiv.ext fun k ↦ Subtype.ext (hab k)))

private theorem card_localOrder {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → V → ℕ) (t : V) (φ : {u : V // u ≠ t} → (Σ u v : V, Fin (N u v)))
    (hsrc : ∀ u, (transitionMultigraph N).src (φ u) = u.1) (u : V) :
    Fintype.card (LocalOrder N t φ hsrc u) =
      Nat.factorial (∑ v : V, N u v + (if u = t then 1 else 0) - 1) := by
  classical
  have hout := outdeg_transitionMultigraph N u
  by_cases hut : u = t
  · subst hut
    let eqT : LocalOrder N u φ hsrc u ≃
        (Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u) :=
      ⟨fun σ ↦ σ.1, fun σ ↦ ⟨σ, fun h ↦ absurd rfl h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hc : Fintype.card ((transitionMultigraph N).outEdges u) =
        (transitionMultigraph N).outdeg u := by rw [Fintype.card_coe, DirectedMultigraph.outdeg_def]
    rw [Fintype.card_congr eqT, Fintype.card_congr (Equiv.equivCongr (Equiv.refl _)
      (Fintype.equivFinOfCardEq hc)), Fintype.card_perm, Fintype.card_fin, hout]; simp
  · have hpos : 0 < (transitionMultigraph N).outdeg u := Finset.card_pos.mpr
      ⟨φ ⟨u, hut⟩, ((transitionMultigraph N).mem_outEdges u _).mpr (hsrc ⟨u, hut⟩)⟩
    let k := (transitionMultigraph N).outdeg u - 1
    let e0 : (transitionMultigraph N).outEdges u :=
      ⟨φ ⟨u, hut⟩, ((transitionMultigraph N).mem_outEdges u _).mpr (hsrc ⟨u, hut⟩)⟩
    have hk_add : k + 1 = (transitionMultigraph N).outdeg u := Nat.sub_add_cancel hpos
    have hk_lt : k < (transitionMultigraph N).outdeg u := Nat.sub_lt hpos Nat.zero_lt_one
    let eqN : LocalOrder N t φ hsrc u ≃
        (Fin k ≃ {e : (transitionMultigraph N).outEdges u // e ≠ e0}) :=
      { toFun := fun σ ↦
          { toFun := fun i ↦ ⟨σ.1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩, fun heq ↦ by
              have hval := congrArg Fin.val
                (σ.1.injective (heq.trans (Subtype.ext (σ.2 hut)).symm))
              exact absurd hval (Nat.ne_of_lt i.2)⟩
            invFun := fun y ↦ ⟨(σ.1.symm y.1).1, by
              have hne : σ.1.symm y.1 ≠ ⟨k, hk_lt⟩ := fun heq ↦ y.2 <| by
                have h := congrArg σ.1 heq; rw [σ.1.apply_symm_apply] at h
                exact h.trans (Subtype.ext (σ.2 hut))
              have hlt' : (σ.1.symm y.1).1 < k + 1 := by
                rw [hk_add]; exact (σ.1.symm y.1).2
              exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt') fun h ↦ hne (Fin.ext h)⟩
            left_inv := fun _ ↦ Fin.ext (by simp)
            right_inv := fun _ ↦ Subtype.ext (by simp) }
        invFun := fun τ ↦
          ⟨{ toFun := fun i ↦ if hi : i.1 < k then (τ ⟨i.1, hi⟩).1 else e0
             invFun := fun e ↦ if he : e = e0 then ⟨k, hk_lt⟩
               else ⟨(τ.symm ⟨e, he⟩).1, lt_of_lt_of_le (τ.symm ⟨e, he⟩).2 (Nat.sub_le _ _)⟩
             left_inv := fun i ↦ by
               by_cases hi : i.1 < k
               · simp [hi, (τ ⟨i.1, hi⟩).2]
               · have hlt' : i.1 < k + 1 := by rw [hk_add]; exact i.2
                 have hik : i = ⟨k, hk_lt⟩ := Fin.ext (Nat.le_antisymm
                   (Nat.lt_succ_iff.mp hlt') (Nat.not_lt.mp hi))
                 subst hik; simp [e0]
             right_inv := fun e ↦ by
               by_cases he : e = e0
               · simp [he]
               · simp [he, (τ.symm ⟨e, he⟩).2] },
           fun _ ↦ by simp [e0, k]⟩
        left_inv := fun σ ↦ Subtype.ext <| Equiv.ext fun i ↦ by
          by_cases hi : i.1 < k
          · simp [hi]
          · have hlt' : i.1 < k + 1 := by rw [hk_add]; exact i.2
            have hik : i = ⟨k, hk_lt⟩ := Fin.ext (Nat.le_antisymm
              (Nat.lt_succ_iff.mp hlt') (Nat.not_lt.mp hi))
            rw [hik]; dsimp only [Equiv.coe_fn_mk]; rw [dite_eq_right (lt_irrefl k)]
            exact (Subtype.ext (σ.2 hut)).symm
        right_inv := fun τ ↦ Equiv.ext fun i ↦ Subtype.ext <| by simp }
    have hc : Fintype.card {e : (transitionMultigraph N).outEdges u // e ≠ e0} = k := by
      rw [Fintype.card_subtype_compl (fun e ↦ e = e0),
        show Fintype.card {e // e = e0} = 1 from
          Fintype.card_eq_one_iff.mpr ⟨⟨e0, rfl⟩, fun x ↦ Subtype.ext x.2⟩,
        Fintype.card_coe]; rfl
    rw [Fintype.card_congr eqN, Fintype.card_congr (Equiv.equivCongr (Equiv.refl _)
      (Fintype.equivFinOfCardEq hc)), Fintype.card_perm, Fintype.card_fin]
    simp [k, hout, hut]

private def greedyNext {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ}
    (σ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    (st : V × (V → ℕ)) : V × (V → ℕ) :=
  if h : st.2 st.1 < (transitionMultigraph N).outdeg st.1 then
    ((transitionMultigraph N).tgt ((σ st.1 ⟨st.2 st.1, h⟩).1),
      Function.update st.2 st.1 (st.2 st.1 + 1))
  else st

private def greedyStep {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ}
    (σ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    (s : V) (k : ℕ) : V × (V → ℕ) :=
  (greedyNext σ)^[k] (s, fun _ ↦ 0)

private abbrev canStep {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ}
    (σ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    (s : V) (j : ℕ) : Prop :=
  (greedyStep σ s j).2 (greedyStep σ s j).1 <
    (transitionMultigraph N).outdeg (greedyStep σ s j).1

private abbrev chosenEdge {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ}
    (σ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    (s : V) (j : ℕ) (h : canStep σ s j) : Σ u v : V, Fin (N u v) :=
  ((σ (greedyStep σ s j).1) ⟨(greedyStep σ s j).2 (greedyStep σ s j).1, h⟩).1

private theorem greedyStep_succ_of_lt {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ}
    (σ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    (s : V) {k : ℕ} (h : canStep σ s k) :
    greedyStep σ s (k + 1) = ((transitionMultigraph N).tgt (chosenEdge σ s k h),
      Function.update (greedyStep σ s k).2 (greedyStep σ s k).1
        ((greedyStep σ s k).2 (greedyStep σ s k).1 + 1)) := by
  rw [greedyStep, Function.iterate_succ_apply']
  change greedyNext σ (greedyStep σ s k) = _
  dsimp only [greedyNext]; rw [dite_eq_left h]

private def greedyInCount {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ}
    (σ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    (s : V) (k : ℕ) (u : V) : ℕ :=
  ∑ j ∈ Finset.range k,
    if h : canStep σ s j then
      if (transitionMultigraph N).tgt (chosenEdge σ s j h) = u then 1 else 0
    else 0

private theorem greedyInCount_succ {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ}
    (σ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    (s : V) {k : ℕ} (u : V) (h : canStep σ s k) :
    greedyInCount σ s (k + 1) u = greedyInCount σ s k u +
      if (transitionMultigraph N).tgt (chosenEdge σ s k h) = u then 1 else 0 := by
  rw [greedyInCount, Finset.sum_range_succ, dite_eq_left h]; rfl

private theorem greedy_snd_mono {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ}
    (σ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    (s : V) {a b : ℕ} (hab : a ≤ b) (u : V) :
    (greedyStep σ s a).2 u ≤ (greedyStep σ s b).2 u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    refine (ih (by omega)).trans ?_
    rw [← add_assoc]
    conv_rhs => rw [greedyStep, Function.iterate_succ_apply', ← greedyStep]
    change (greedyStep σ s (a + m)).2 u ≤ (greedyNext σ (greedyStep σ s (a + m))).2 u
    rw [greedyNext]; split_ifs
    · dsimp only
      by_cases hu : u = (greedyStep σ s (a + m)).1
      · subst hu; rw [Function.update_self]; exact Nat.le_succ _
      · rw [Function.update_of_ne hu]
    · exact le_rfl

private theorem greedy_snd_lt_of_lt {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ}
    (σ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    (s : V) {i m : ℕ} (him : i < m) (hi : canStep σ s i) :
    (greedyStep σ s i).2 (greedyStep σ s i).1 < (greedyStep σ s m).2 (greedyStep σ s i).1 := by
  have hsucc : (greedyStep σ s i).2 (greedyStep σ s i).1 <
      (greedyStep σ s (i + 1)).2 (greedyStep σ s i).1 := by
    rw [greedyStep_succ_of_lt σ s hi]; dsimp only; rw [Function.update_self]
    exact Nat.lt_succ_self _
  exact lt_of_lt_of_le hsucc (greedy_snd_mono σ s (Nat.succ_le_of_lt him) _)

private theorem outEdge_idx_eq {V E : Type*} {G : DirectedMultigraph V E} [Fintype E]
    [DecidableEq V] (σ : ∀ u, Fin (G.outdeg u) ≃ G.outEdges u) {u v : V} (huv : u = v)
    {a : ℕ} (ha : a < G.outdeg u) {b : ℕ} (hb : b < G.outdeg v)
    (he : (σ u ⟨a, ha⟩).1 = (σ v ⟨b, hb⟩).1) : a = b := by
  subst huv; exact congrArg Fin.val ((σ u).injective (Subtype.ext he))

private theorem card_tgt_filter_le_indeg {V E : Type*} [DecidableEq V] [Fintype E]
    {G : DirectedMultigraph V E} {k : ℕ} (edge : Fin k → E) (hinj : Function.Injective edge)
    (u : V) : (Finset.univ.filter fun j : Fin k ↦ G.tgt (edge j) = u).card ≤ G.indeg u := by
  classical
  rw [G.indeg_def]
  exact Finset.card_le_card_of_injOn edge
    (fun _ hj ↦ (G.mem_inEdges u _).mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ hinj h)

private theorem card_tgt_filter_eq_indeg {V E : Type*} [DecidableEq V] [Fintype E]
    {G : DirectedMultigraph V E} {k : ℕ} (edge : Fin k → E) (hbij : Function.Bijective edge)
    (u : V) : (Finset.univ.filter fun j : Fin k ↦ G.tgt (edge j) = u).card = G.indeg u := by
  classical
  rw [G.indeg_def]
  exact Finset.card_bij (fun j _ ↦ edge j)
    (fun _ hj ↦ (G.mem_inEdges u _).mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ hbij.1 h) (fun x hx ↦ let ⟨j, hj⟩ := hbij.2 x
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ (G.mem_inEdges u x).mp hx⟩, hj⟩)

private theorem greedy_can_step {V : Type*} [Fintype V] [DecidableEq V] (N : V → V → ℕ)
    (s t : V) (hbal : ∀ i : V, (∑ j : V, (N i j : ℤ)) - ∑ j : V, (N j i : ℤ) =
      (if i = s then 1 else 0) - (if i = t then 1 else 0))
    {φ : {u : V // u ≠ t} → (Σ u v : V, Fin (N u v))}
    (hφ : (transitionMultigraph N).IsAcyclicChoice t φ)
    (σ₁ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    (hlast : ∀ u (hu : u ≠ t) (hpos : 0 < (transitionMultigraph N).outdeg u),
      (σ₁ u ⟨(transitionMultigraph N).outdeg u - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩).1 =
        φ ⟨u, hu⟩)
    {k : ℕ} (hk : k < ∑ u, ∑ v, N u v) (ih_lt : ∀ j < k, canStep σ₁ s j)
    (ih_le : ∀ u, (greedyStep σ₁ s k).2 u ≤ (transitionMultigraph N).outdeg u)
    (ih_sum : ∑ u : V, (greedyStep σ₁ s k).2 u = k)
    (ih_inj : ∀ i j : ℕ, i < j → j < k →
      ∀ (hi : canStep σ₁ s i) (hj : canStep σ₁ s j),
      chosenEdge σ₁ s i hi ≠ chosenEdge σ₁ s j hj)
    (ih_bal : ∀ u : V, ((greedyStep σ₁ s k).2 u : ℤ) - (greedyInCount σ₁ s k u : ℤ) =
      (if u = s then 1 else 0) - (if u = (greedyStep σ₁ s k).1 then 1 else 0)) :
    canStep σ₁ s k := by
  classical
  by_contra hnot
  let G := transitionMultigraph N
  have hfull : (greedyStep σ₁ s k).2 (greedyStep σ₁ s k).1 =
      G.outdeg (greedyStep σ₁ s k).1 :=
    le_antisymm (ih_le (greedyStep σ₁ s k).1) (Nat.le_of_not_lt hnot)
  let edge : Fin k → (Σ u v : V, Fin (N u v)) := fun j ↦ chosenEdge σ₁ s j.1 (ih_lt j.1 j.2)
  have hedge_src : ∀ j : Fin k, G.src (edge j) = (greedyStep σ₁ s j.1).1 := fun j ↦
    (G.mem_outEdges _ _).mp ((σ₁ (greedyStep σ₁ s j.1).1) ⟨_, ih_lt j.1 j.2⟩).2
  have hedge_inj : Function.Injective edge := fun i j hij ↦ by
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact absurd hij (ih_inj i.1 j.1 h j.2 (ih_lt i.1 i.2) (ih_lt j.1 j.2))
    · exact Fin.ext h
    · exact absurd hij.symm (ih_inj j.1 i.1 h i.2 (ih_lt j.1 j.2) (ih_lt i.1 i.2))
  have hin_sum : ∀ u : V, greedyInCount σ₁ s k u =
      (Finset.univ.filter fun j : Fin k ↦ G.tgt (edge j) = u).card := fun u ↦ by
    simp only [greedyInCount, ← Fin.sum_univ_eq_sum_range, Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left (ih_lt j.1 j.2)]
  have hin_le : ∀ u : V, greedyInCount σ₁ s k u ≤ G.indeg u := fun u ↦
    (hin_sum u).symm ▸ card_tgt_filter_le_indeg edge hedge_inj u
  let unusedOut (u : V) : ℕ := G.outdeg u - (greedyStep σ₁ s k).2 u
  let unusedIn (u : V) : ℕ := G.indeg u - greedyInCount σ₁ s k u
  have hunused_bal : ∀ u : V, (unusedOut u : ℤ) - unusedIn u =
      (if u = (greedyStep σ₁ s k).1 then 1 else 0) - (if u = t then 1 else 0) := fun u ↦ by
    have hb := hbal u; have h3 := ih_bal u
    have ho : ((transitionMultigraph N).outdeg u : ℤ) = ∑ j : V, (N u j : ℤ) := by
      exact_mod_cast outdeg_transitionMultigraph N u
    have hi : ((transitionMultigraph N).indeg u : ℤ) = ∑ j : V, (N j u : ℤ) := by
      exact_mod_cast indeg_transitionMultigraph N u
    dsimp only [unusedOut, unusedIn]
    rw [Nat.cast_sub (ih_le u), Nat.cast_sub (hin_le u)]
    dsimp only [G] at ⊢; omega
  have hvt : (greedyStep σ₁ s k).1 = t := by
    by_contra hne; have hbad := hunused_bal (greedyStep σ₁ s k).1
    have hz : unusedOut (greedyStep σ₁ s k).1 = 0 := by
      dsimp only [unusedOut]; rw [hfull, Nat.sub_self]
    rw [hz, ite_eq_left rfl, ite_eq_right hne] at hbad; omega
  have hunused_eq : ∀ u : V, unusedOut u = unusedIn u := fun u ↦ by
    have hb := hunused_bal u; rw [hvt] at hb; omega
  have hsum_unused : ∑ u : V, unusedOut u = (∑ u, ∑ v, N u v) - k := by
    have hsum_out : ∑ u : V, G.outdeg u = ∑ u, ∑ v, N u v := by
      simp_rw [G, outdeg_transitionMultigraph]
    have hsub : ∑ u : V, (G.outdeg u - (greedyStep σ₁ s k).2 u) +
        ∑ u : V, (greedyStep σ₁ s k).2 u = ∑ u : V, G.outdeg u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (ih_le u)
    dsimp only [unusedOut]; rw [hsum_out, ih_sum] at hsub; omega
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : V, 0 < unusedOut u₀ := by
    by_contra hnone; push Not at hnone
    have hz : ∑ u : V, unusedOut u = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Nat.eq_zero_of_le_zero (hnone u)
    omega
  have hprop : ∀ a b : V, (∃ hv : a ≠ t, G.tgt (φ ⟨a, hv⟩) = b) →
      0 < unusedOut a → 0 < unusedOut b := by
    rintro a b ⟨ha, rfl⟩ hua; dsimp only [unusedOut] at hua
    have hpos_a : 0 < G.outdeg a := by omega
    have hlast_eq : φ ⟨a, ha⟩ = ((σ₁ a) ⟨G.outdeg a - 1,
        Nat.sub_lt hpos_a Nat.zero_lt_one⟩).1 := (hlast a ha hpos_a).symm
    have hnot_used : ∀ j : Fin k, edge j ≠ φ ⟨a, ha⟩ := fun j heq ↦ by
      have hsrc_j : (greedyStep σ₁ s j.1).1 = a := by
        have hs := hedge_src j; rw [heq, hφ.1 ⟨a, ha⟩] at hs; exact hs.symm
      have hidx_j : (greedyStep σ₁ s j.1).2 (greedyStep σ₁ s j.1).1 = G.outdeg a - 1 :=
        outEdge_idx_eq σ₁ hsrc_j _ _ (heq.trans hlast_eq)
      have hlt := greedy_snd_lt_of_lt σ₁ s j.2 (ih_lt j.1 j.2)
      rw [hsrc_j] at hlt hidx_j; have := ih_le a; omega
    let S1 := Finset.univ.filter fun j : Fin k ↦ G.tgt (edge j) = G.tgt (φ ⟨a, ha⟩)
    have hinjS : (S1.image edge).card = S1.card := Finset.card_image_of_injective S1 hedge_inj
    have hsub : S1.image edge ⊆ (G.inEdges (G.tgt (φ ⟨a, ha⟩))).erase (φ ⟨a, ha⟩) := by
      intro e he; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_erase.mpr
        ⟨hnot_used j, (G.mem_inEdges _ _).mpr (Finset.mem_filter.mp hj).2⟩
    have hce := Finset.card_erase_add_one ((G.mem_inEdges _ _).mpr rfl : φ ⟨a, ha⟩ ∈ _)
    have hcard : S1.card ≤ ((G.inEdges (G.tgt (φ ⟨a, ha⟩))).erase (φ ⟨a, ha⟩)).card :=
      hinjS ▸ Finset.card_le_card hsub
    rw [hunused_eq]; dsimp only [unusedIn]; rw [hin_sum, G.indeg_def, ← hce]
    dsimp only [S1] at hcard; omega
  have hfull_t : (greedyStep σ₁ s k).2 t = G.outdeg t := hvt ▸ hfull
  have hu₀_ne : u₀ ≠ t := by
    rintro rfl; simp only [unusedOut, hfull_t, Nat.sub_self] at hu₀; exact lt_irrefl 0 hu₀
  have hreach : ∀ z, Relation.ReflTransGen (fun a b ↦ ∃ hv : a ≠ t, G.tgt (φ ⟨a, hv⟩) = b)
      u₀ z → 0 < unusedOut z := fun z hz ↦ by
    induction hz with | refl => exact hu₀ | tail _ hbc ih => exact hprop _ _ hbc ih
  have hbad := hreach t (hφ.2 ⟨u₀, hu₀_ne⟩)
  simp only [unusedOut, hfull_t, Nat.sub_self] at hbad; exact lt_irrefl 0 hbad

private theorem greedy_walk_spec {V : Type*} [Fintype V] [DecidableEq V] (N : V → V → ℕ)
    (s t : V) (hbal : ∀ i : V, (∑ j : V, (N i j : ℤ)) - ∑ j : V, (N j i : ℤ) =
      (if i = s then 1 else 0) - (if i = t then 1 else 0))
    {φ : {u : V // u ≠ t} → (Σ u v : V, Fin (N u v))}
    (hφ : (transitionMultigraph N).IsAcyclicChoice t φ)
    (σ₁ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    (hlast : ∀ u (hu : u ≠ t) (hpos : 0 < (transitionMultigraph N).outdeg u),
      (σ₁ u ⟨(transitionMultigraph N).outdeg u - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩).1 =
        φ ⟨u, hu⟩) :
    ∀ k ≤ ∑ u, ∑ v, N u v, (∀ j < k, canStep σ₁ s j) ∧
      (∀ u, (greedyStep σ₁ s k).2 u ≤ (transitionMultigraph N).outdeg u) ∧
      (∑ u : V, (greedyStep σ₁ s k).2 u = k) ∧
      (∀ i j : ℕ, i < j → j < k →
        ∀ (hi : canStep σ₁ s i) (hj : canStep σ₁ s j),
        chosenEdge σ₁ s i hi ≠ chosenEdge σ₁ s j hj) ∧
      (∀ u : V, ((greedyStep σ₁ s k).2 u : ℤ) - (greedyInCount σ₁ s k u : ℤ) =
        (if u = s then 1 else 0) - (if u = (greedyStep σ₁ s k).1 then 1 else 0)) := by
  let G := transitionMultigraph N
  have hedge_src : ∀ j (hj : canStep σ₁ s j),
      G.src (chosenEdge σ₁ s j hj) = (greedyStep σ₁ s j).1 := fun j hj ↦
    (G.mem_outEdges _ _).mp ((σ₁ (greedyStep σ₁ s j).1) ⟨_, hj⟩).2
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ h ↦ by omega, fun _ ↦ Nat.zero_le _, by simp [greedyStep],
      fun _ _ _ h ↦ by omega,
      fun u ↦ by
        change ((0 : ℕ) : ℤ) - (greedyInCount σ₁ s 0 u : ℤ) =
          (if u = s then 1 else 0) - (if u = s then 1 else 0)
        simp [greedyInCount]⟩
  | succ k ih =>
    obtain ⟨ih_lt, ih_le, ih_sum, ih_inj, ih_bal⟩ := ih (Nat.le_of_succ_le hk)
    have hst_k : canStep σ₁ s k :=
      greedy_can_step N s t hbal hφ σ₁ hlast hk ih_lt ih_le ih_sum ih_inj ih_bal
    have hst_succ := greedyStep_succ_of_lt σ₁ s hst_k
    refine ⟨fun j hj ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj)).elim (ih_lt j)
        (fun h ↦ h ▸ hst_k),
      fun u ↦ by
        rw [hst_succ]; dsimp only
        by_cases hu : u = (greedyStep σ₁ s k).1
        · subst hu; rw [Function.update_self]; exact hst_k
        · rw [Function.update_of_ne hu]; exact ih_le u,
      by
        rw [hst_succ]; dsimp only
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (greedyStep σ₁ s k).1),
          Function.update_self,
          Finset.sum_congr rfl fun u hu ↦ Function.update_of_ne (Finset.mem_erase.mp hu).1 _ _,
          add_assoc, add_comm 1, ← add_assoc,
          Finset.add_sum_erase _ _ (Finset.mem_univ (greedyStep σ₁ s k).1), ih_sum],
      fun i j hij hj1 hi hj heq ↦ by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj1) with hj_lt | rfl
        · exact ih_inj i j hij hj_lt hi hj heq
        · have hsrc_eq : (greedyStep σ₁ s i).1 = (greedyStep σ₁ s j).1 := by
            rw [← hedge_src i hi, ← hedge_src j hj, heq]
          have hval_eq := outEdge_idx_eq σ₁ hsrc_eq _ _ heq
          have hlt := greedy_snd_lt_of_lt σ₁ s hij hi
          rw [hsrc_eq] at hval_eq hlt; exact absurd hval_eq (Nat.ne_of_lt hlt),
      fun u ↦ by
        rw [greedyInCount_succ σ₁ s u hst_k, hst_succ]
        have hu_bal := ih_bal u; dsimp only; push_cast
        by_cases hus : u = (greedyStep σ₁ s k).1
        · subst hus; rw [Function.update_self]; rw [ite_eq_left rfl] at hu_bal
          by_cases hut : (greedyStep σ₁ s k).1 = G.tgt (chosenEdge σ₁ s k hst_k)
          · rw [ite_eq_left hut.symm, ite_eq_left hut]; omega
          · rw [ite_eq_right (Ne.symm hut), ite_eq_right hut]; omega
        · rw [Function.update_of_ne hus]; rw [ite_eq_right hus] at hu_bal
          by_cases hut : u = G.tgt (chosenEdge σ₁ s k hst_k)
          · rw [ite_eq_left hut.symm, ite_eq_left hut]; omega
          · rw [ite_eq_right (Ne.symm hut), ite_eq_right hut]; omega⟩

private def exitPositions {V : Type*} [DecidableEq V] {D : ℕ}
    (w : Fin (D + 1) → V) (u : V) : Finset (Fin D) :=
  Finset.univ.filter fun i ↦ w i.castSucc = u

private theorem card_exitPositions {V : Type*} [Fintype V] [DecidableEq V]
    {N : V → V → ℕ} {s t : V} (p : LabeledTrail N s t) (u : V) :
    (exitPositions p.1.1 u).card = (transitionMultigraph N).outdeg u := by
  classical
  rw [(transitionMultigraph N).outdeg_def]
  refine Finset.card_bij (fun i _ ↦ p.1.2 i)
    (fun i hi ↦ ((transitionMultigraph N).mem_outEdges u _).mpr
      ((p.2.2.2 i).1.trans (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ h ↦ p.1.2.injective h)
    (fun e he ↦ ⟨p.1.2.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← (p.2.2.2 (p.1.2.symm e)).1, p.1.2.apply_symm_apply]
      exact ((transitionMultigraph N).mem_outEdges u e).mp he⟩, p.1.2.apply_symm_apply e⟩)

private theorem card_fin_lt {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun m : Fin n ↦ m < k).card = k.1 := by
  have h : (Finset.univ.filter fun m : Fin n ↦ m < k).map ⟨Fin.val, Fin.val_injective⟩ =
      Finset.range k.1 := Finset.ext fun x ↦ by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range, Fin.lt_def]
    exact ⟨fun ⟨m, hm, hx⟩ ↦ hx ▸ hm, fun hx ↦ ⟨⟨x, hx.trans k.2⟩, hx, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, h, Finset.card_range]

private theorem orderIsoOfFin_symm_val {D n : ℕ} (S : Finset (Fin D)) (hc : S.card = n)
    (x : S) : ((S.orderIsoOfFin hc).symm x).1 = (S.filter fun y ↦ y < x.1).card := by
  let emb := S.orderIsoOfFin hc
  rw [← card_fin_lt (emb.symm x)]
  refine Finset.card_bij (fun m _ ↦ (emb m).1)
    (fun m hm ↦ Finset.mem_filter.mpr ⟨(emb m).2, by
      have := emb.lt_iff_lt.mpr (Finset.mem_filter.mp hm).2
      rwa [emb.apply_symm_apply] at this⟩)
    (fun _ _ _ _ h ↦ emb.injective (Subtype.ext h))
    (fun y hy ↦ by
      obtain ⟨hyS, hylt⟩ := Finset.mem_filter.mp hy
      exact ⟨emb.symm ⟨y, hyS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        emb.symm.lt_iff_lt.mpr hylt⟩, congrArg Subtype.val (emb.apply_symm_apply ⟨y, hyS⟩)⟩)

private theorem greedy_snd_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    {N : V → V → ℕ} {s : V} {D : ℕ}
    (σ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    (w : Fin (D + 1) → V) {n : ℕ} (hn : n ≤ D)
    (hstep : ∀ m < n, canStep σ s m)
    (hpos : ∀ (m : ℕ) (hm : m < n), (greedyStep σ s m).1 = w ⟨m, by omega⟩) (u : V) :
    (greedyStep σ s n).2 u =
      (Finset.univ.filter fun j : Fin D ↦ j.1 < n ∧ w j.castSucc = u).card := by
  induction n with
  | zero => simp [greedyStep]
  | succ k ih =>
    have hlt := hstep k (Nat.lt_succ_self k)
    have hst := greedyStep_succ_of_lt σ s hlt
    have hvk := hpos k (Nat.lt_succ_self k)
    have ih' := ih (Nat.le_of_succ_le hn) (fun m hm ↦ hstep m (Nat.lt_succ_of_lt hm))
      (fun m hm ↦ hpos m (Nat.lt_succ_of_lt hm))
    rw [hst]; dsimp only
    by_cases hu : u = (greedyStep σ s k).1
    · subst hu; rw [Function.update_self, ih']
      have hsplit : (Finset.univ.filter fun j : Fin D ↦ j.1 < k + 1 ∧ w j.castSucc =
            (greedyStep σ s k).1) =
          insert ⟨k, hn⟩ (Finset.univ.filter fun j : Fin D ↦ j.1 < k ∧ w j.castSucc =
            (greedyStep σ s k).1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1)).elim
            (fun h ↦ Or.inr ⟨h, h2⟩) Or.inl,
          fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ Nat.lt_succ_self k, heq ▸ hvk.symm⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_succ_of_lt h1, h2⟩)⟩
      rw [hsplit, Finset.card_insert_of_notMem (by simp)]
    · rw [Function.update_of_ne hu, ih']
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_succ_of_lt h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with h | h
      · exact ⟨h, h2⟩
      · exfalso; apply hu; have hj_eq : j = ⟨k, hn⟩ := Fin.ext h; rw [hj_eq] at h2
        exact h2.symm.trans hvk.symm

private def trailLocalEquiv {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ} {s t : V}
    (p : LabeledTrail N s t) (u : V) :
    Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u :=
  let emb := (exitPositions p.1.1 u).orderIsoOfFin (card_exitPositions p u)
  { toFun := fun k ↦ ⟨p.1.2 (emb k).1, ((transitionMultigraph N).mem_outEdges u _).mpr
      ((p.2.2.2 (emb k).1).1.trans (Finset.mem_filter.mp (emb k).2).2)⟩
    invFun := fun e ↦ emb.symm ⟨p.1.2.symm e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← (p.2.2.2 (p.1.2.symm e.1)).1, p.1.2.apply_symm_apply]
      exact ((transitionMultigraph N).mem_outEdges u e.1).mp e.2⟩⟩
    left_inv := fun _ ↦ by simp
    right_inv := fun _ ↦ Subtype.ext (by simp) }

private def trailToChoice {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ} {s t : V}
    (hout_pos : ∀ u : V, u ≠ t → 0 < (transitionMultigraph N).outdeg u)
    (p : LabeledTrail N s t) :
    Σ φ : {φ : {u : V // u ≠ t} → (Σ u v : V, Fin (N u v)) //
        (transitionMultigraph N).IsAcyclicChoice t φ},
      ∀ u : V, LocalOrder N t φ.1 φ.2.1 u :=
  let D := ∑ u : V, ∑ v : V, N u v
  let φ : {u : V // u ≠ t} → (Σ u v : V, Fin (N u v)) := fun u ↦
    (trailLocalEquiv p u.1 ⟨(transitionMultigraph N).outdeg u.1 - 1,
      Nat.sub_lt (hout_pos u.1 u.2) Nat.zero_lt_one⟩).1
  have hsrc : ∀ u : {u : V // u ≠ t}, (transitionMultigraph N).src (φ u) = u.1 := fun u ↦
    ((transitionMultigraph N).mem_outEdges u.1 _).mp (trailLocalEquiv p u.1 _).2
  have hacyc : (transitionMultigraph N).IsAcyclicChoice t φ := by
    refine ⟨hsrc, fun u ↦ ?_⟩
    let lastIdx : ∀ x : V, x ≠ t → Fin D := fun x hx ↦
      ((exitPositions p.1.1 x).orderIsoOfFin (card_exitPositions p x)
        ⟨(transitionMultigraph N).outdeg x - 1, Nat.sub_lt (hout_pos x hx) Nat.zero_lt_one⟩).1
    have hmax : ∀ (x : V) (hx : x ≠ t) (i : Fin D),
        p.1.1 i.castSucc = x → i ≤ lastIdx x hx := fun x hx i hi ↦ by
      let emb := (exitPositions p.1.1 x).orderIsoOfFin (card_exitPositions p x)
      let i' : exitPositions p.1.1 x := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      have hle : emb.symm i' ≤ ⟨(transitionMultigraph N).outdeg x - 1,
          Nat.sub_lt (hout_pos x hx) Nat.zero_lt_one⟩ := by
        change (emb.symm i').1 ≤ (transitionMultigraph N).outdeg x - 1
        have := (emb.symm i').2; omega
      exact (congrArg Subtype.val (emb.apply_symm_apply i')).symm.le.trans (emb.monotone hle)
    have hstep : ∀ (x : V) (hx : x ≠ t), (transitionMultigraph N).tgt (φ ⟨x, hx⟩) ≠ t →
        ∃ hx' : (transitionMultigraph N).tgt (φ ⟨x, hx⟩) ≠ t,
          (lastIdx x hx).1 < (lastIdx ((transitionMultigraph N).tgt (φ ⟨x, hx⟩)) hx').1 :=
      fun x hx hx' ↦ by
        have htgt : (transitionMultigraph N).tgt (φ ⟨x, hx⟩) = p.1.1 (lastIdx x hx).succ :=
          (p.2.2.2 (lastIdx x hx)).2
        have hlt_D : (lastIdx x hx).1 + 1 < D := by
          by_contra hge
          have hlast : (lastIdx x hx).succ = Fin.last D :=
            Fin.ext (by
              have hlt := (lastIdx x hx).isLt; dsimp only [D] at hlt
              simp only [Fin.val_succ, Fin.val_last]; omega)
          rw [hlast, p.2.2.1] at htgt; exact hx' htgt
        exact ⟨hx', Nat.lt_of_succ_le (hmax _ hx' ⟨(lastIdx x hx).1 + 1, hlt_D⟩
          (by rw [htgt]; rfl))⟩
    have hrec : ∀ (n : ℕ) (x : V) (hx : x ≠ t), D - (lastIdx x hx).1 ≤ n →
        Relation.ReflTransGen (fun a b ↦
          ∃ hv : a ≠ t, (transitionMultigraph N).tgt (φ ⟨a, hv⟩) = b) x t := by
      intro n; induction n with
      | zero => intro x hx _; have hlt := (lastIdx x hx).isLt; dsimp only [D] at hlt; omega
      | succ n ih =>
        intro x hx hn
        by_cases hxt : (transitionMultigraph N).tgt (φ ⟨x, hx⟩) = t
        · exact Relation.ReflTransGen.single ⟨hx, hxt⟩
        · obtain ⟨hx', hlt⟩ := hstep x hx hxt
          exact Relation.ReflTransGen.head ⟨hx, rfl⟩
            (ih ((transitionMultigraph N).tgt (φ ⟨x, hx⟩)) hx' (by omega))
    exact hrec D u.1 u.2 (Nat.sub_le _ _)
  ⟨⟨φ, hacyc⟩, fun u ↦ ⟨trailLocalEquiv p u, fun _ ↦ rfl⟩⟩

private noncomputable def choiceToTrail {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → V → ℕ) (s t : V)
    (hbal : ∀ i : V, (∑ j : V, (N i j : ℤ)) - ∑ j : V, (N j i : ℤ) =
      (if i = s then 1 else 0) - (if i = t then 1 else 0)) :
    (Σ φ : {φ : {u : V // u ≠ t} → (Σ u v : V, Fin (N u v)) //
        (transitionMultigraph N).IsAcyclicChoice t φ},
      ∀ u : V, LocalOrder N t φ.1 φ.2.1 u) → LabeledTrail N s t := fun ⟨⟨φ, hφ⟩, σ⟩ ↦
  let D := ∑ u : V, ∑ v : V, N u v
  let σ₁ := fun u ↦ (σ u).1
  have hspec := greedy_walk_spec N s t hbal hφ σ₁ (fun u hu _ ↦ (σ u).2 hu) D le_rfl
  let eFun : Fin D → (Σ u v : V, Fin (N u v)) := fun i ↦ chosenEdge σ₁ s i.1 (hspec.1 i.1 i.2)
  have heInj : Function.Injective eFun := fun i j heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hspec.2.2.2.1 i.1 j.1 h j.2 (hspec.1 i.1 i.2) (hspec.1 j.1 j.2) heq
    · exact hspec.2.2.2.1 j.1 i.1 h i.2 (hspec.1 j.1 j.2) (hspec.1 i.1 i.2) heq.symm
  have heBij : Function.Bijective eFun :=
    (Fintype.bijective_iff_injective_and_card eFun).mpr
      ⟨heInj, by rw [Fintype.card_fin, card_transitionEdge]⟩
  have hD_full : ∀ u : V, (greedyStep σ₁ s D).2 u = (transitionMultigraph N).outdeg u := fun u ↦ by
    by_contra hne
    have hsum_lt := Finset.sum_lt_sum (fun v _ ↦ hspec.2.1 v)
      ⟨u, Finset.mem_univ u, lt_of_le_of_ne (hspec.2.1 u) hne⟩
    have hsum_out : ∑ v : V, (transitionMultigraph N).outdeg v = D := by
      simp_rw [outdeg_transitionMultigraph]; rfl
    have hsum_D : ∑ u : V, (greedyStep σ₁ s D).2 u = D := hspec.2.2.1
    omega
  have hwt : (greedyStep σ₁ s D).1 = t := by
    have hin_eq : ∀ u : V, greedyInCount σ₁ s D u = (transitionMultigraph N).indeg u := fun u ↦ by
      rw [← card_tgt_filter_eq_indeg eFun heBij u, greedyInCount, ← Fin.sum_univ_eq_sum_range,
        Finset.card_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left (hspec.1 j.1 j.2)]
    have hbal_at : ∀ u : V,
        (if u = s then (1 : ℤ) else 0) - (if u = (greedyStep σ₁ s D).1 then 1 else 0) =
        (if u = s then 1 else 0) - (if u = t then 1 else 0) := fun u ↦ by
      have hb := hbal u; have h1 := hspec.2.2.2.2 u
      have ho : ((transitionMultigraph N).outdeg u : ℤ) = ∑ j : V, (N u j : ℤ) := by
        exact_mod_cast outdeg_transitionMultigraph N u
      have hi : ((transitionMultigraph N).indeg u : ℤ) = ∑ j : V, (N j u : ℤ) := by
        exact_mod_cast indeg_transitionMultigraph N u
      rw [hD_full u, hin_eq u, ho, hi] at h1; omega
    by_contra hne; have hbad := hbal_at (greedyStep σ₁ s D).1
    rw [ite_eq_left rfl, ite_eq_right hne] at hbad; omega
  ⟨⟨fun i ↦ (greedyStep σ₁ s i.1).1, Equiv.ofBijective eFun heBij⟩, rfl, hwt, fun i ↦ by
    rw [Equiv.ofBijective_apply]
    refine ⟨((transitionMultigraph N).mem_outEdges _ _).mp
      ((σ (greedyStep σ₁ s i.1).1).1 ⟨_, hspec.1 i.1 i.2⟩).2, ?_⟩
    change (transitionMultigraph N).tgt (chosenEdge σ₁ s i.1 (hspec.1 i.1 i.2)) =
      (greedyStep σ₁ s (i.1 + 1)).1
    rw [greedyStep_succ_of_lt σ₁ s (hspec.1 i.1 i.2)]⟩

private theorem trailToChoice_left_inv {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → V → ℕ) (s t : V)
    (hbal : ∀ i : V, (∑ j : V, (N i j : ℤ)) - ∑ j : V, (N j i : ℤ) =
      (if i = s then 1 else 0) - (if i = t then 1 else 0))
    (hout_pos : ∀ u : V, u ≠ t → 0 < (transitionMultigraph N).outdeg u)
    (p : LabeledTrail N s t) : choiceToTrail N s t hbal (trailToChoice hout_pos p) = p := by
  let D := ∑ u : V, ∑ v : V, N u v
  let σ := (trailToChoice hout_pos p).2
  let σ₁ := fun u ↦ (σ u).1
  have hspec := greedy_walk_spec N s t hbal (trailToChoice hout_pos p).1.2 σ₁
    (fun u hu _ ↦ (σ u).2 hu) D le_rfl
  have hstep_edge : ∀ (k : ℕ) (hk : k < D)
      (hvk : (greedyStep σ₁ s k).1 = p.1.1 ⟨k, Nat.lt_succ_of_lt hk⟩)
      (hprev : ∀ (m : ℕ) (hm : m < k), (greedyStep σ₁ s m).1 = p.1.1 ⟨m, by omega⟩),
      chosenEdge σ₁ s k (hspec.1 k hk) = p.1.2 ⟨k, hk⟩ := fun k hk hvk hprev ↦ by
    have hcnt := greedy_snd_eq_card_filter σ₁ p.1.1 hk.le
      (fun m hm ↦ hspec.1 m (hm.trans hk)) hprev (greedyStep σ₁ s k).1
    let emb := (exitPositions p.1.1 (greedyStep σ₁ s k).1).orderIsoOfFin
      (card_exitPositions p (greedyStep σ₁ s k).1)
    let kmem : exitPositions p.1.1 (greedyStep σ₁ s k).1 :=
      ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvk.symm⟩⟩
    have hidx_val : (emb.symm kmem).1 = (greedyStep σ₁ s k).2 (greedyStep σ₁ s k).1 := by
      rw [orderIsoOfFin_symm_val, hcnt]; congr 1; ext j
      simp only [exitPositions, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; tauto
    change ((trailLocalEquiv p (greedyStep σ₁ s k).1) ⟨_, hspec.1 k hk⟩).1 = p.1.2 ⟨k, hk⟩
    rw [show (⟨(greedyStep σ₁ s k).2 (greedyStep σ₁ s k).1, hspec.1 k hk⟩ :
      Fin ((transitionMultigraph N).outdeg (greedyStep σ₁ s k).1)) = emb.symm kmem from
        Fin.ext hidx_val.symm]
    exact congrArg p.1.2 (congrArg Subtype.val (emb.apply_symm_apply kmem))
  have hmatch : ∀ (k : ℕ) (hk : k ≤ D),
      (greedyStep σ₁ s k).1 = p.1.1 ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero => exact p.2.1.symm
      | succ k =>
        have hvk := ih k (Nat.lt_succ_self k) (Nat.le_of_succ_le hk)
        rw [greedyStep_succ_of_lt σ₁ s (hspec.1 k hk)]; dsimp only
        rw [hstep_edge k hk hvk
          (fun m hm ↦ ih m (Nat.lt_succ_of_lt hm) (hm.le.trans (Nat.le_of_succ_le hk)))]
        exact (p.2.2.2 ⟨k, hk⟩).2
  apply Subtype.ext; apply Prod.ext
  · ext i; exact hmatch i.1 (Nat.lt_succ_iff.mp i.2)
  · apply Equiv.ext; intro i; dsimp only [choiceToTrail]; rw [Equiv.ofBijective_apply]
    exact (hstep_edge i.1 i.2 (hmatch i.1 i.2.le)
      (fun m hm ↦ hmatch m (hm.le.trans i.2.le))).trans (congrArg p.1.2 (Fin.eta i i.2))

private theorem chosenEdge_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → ℕ}
    (σ : ∀ u : V, Fin ((transitionMultigraph N).outdeg u) ≃ (transitionMultigraph N).outEdges u)
    {u v : V} (huv : u = v) {a : ℕ} (ha : a < (transitionMultigraph N).outdeg u)
    {b : Fin ((transitionMultigraph N).outdeg v)} (hab : a = b.1) :
    ((σ u) ⟨a, ha⟩).1 = ((σ v) b).1 := by
  subst huv; exact congrArg Subtype.val (congrArg (σ u) (Fin.ext hab))

private theorem trailToChoice_right_inv {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → V → ℕ) (s t : V)
    (hbal : ∀ i : V, (∑ j : V, (N i j : ℤ)) - ∑ j : V, (N j i : ℤ) =
      (if i = s then 1 else 0) - (if i = t then 1 else 0))
    (hout_pos : ∀ u : V, u ≠ t → 0 < (transitionMultigraph N).outdeg u)
    (q : Σ φ : {φ : {u : V // u ≠ t} → (Σ u v : V, Fin (N u v)) //
        (transitionMultigraph N).IsAcyclicChoice t φ},
      ∀ u : V, LocalOrder N t φ.1 φ.2.1 u) :
    trailToChoice hout_pos (choiceToTrail N s t hbal q) = q := by
  rcases q with ⟨⟨φ, hφ⟩, σ⟩
  let σ₁ := fun u ↦ (σ u).1
  let p := choiceToTrail N s t hbal ⟨⟨φ, hφ⟩, σ⟩
  have hspec := greedy_walk_spec N s t hbal hφ σ₁ (fun u hu _ ↦ (σ u).2 hu)
    (∑ u, ∑ v, N u v) le_rfl
  have hord_eq : ∀ u (k : Fin ((transitionMultigraph N).outdeg u)),
      (trailLocalEquiv p u k).1 = (σ₁ u k).1 := fun u k ↦ by
    let emb := (exitPositions p.1.1 u).orderIsoOfFin (card_exitPositions p u)
    have h_used : (greedyStep σ₁ s (emb k).1.1).2 u = k.1 := by
      have hcnt := greedy_snd_eq_card_filter σ₁ p.1.1 (emb k).1.2.le
        (fun m hm ↦ hspec.1 m (hm.trans (emb k).1.2)) (fun _ _ ↦ rfl) u
      rw [hcnt, ← card_fin_lt k]
      refine (Finset.card_bij (fun m _ ↦ (emb m).1)
        (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨Fin.lt_def.mp (emb.lt_iff_lt.mpr (Finset.mem_filter.mp hm).2),
            (Finset.mem_filter.mp (emb m).2).2⟩⟩)
        (fun _ _ _ _ h ↦ emb.injective (Subtype.ext h))
        (fun j hj ↦ by
          obtain ⟨_, hj_lt, hj_eq⟩ := Finset.mem_filter.mp hj
          let jm : exitPositions p.1.1 u := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_eq⟩⟩
          exact ⟨emb.symm jm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            emb.lt_iff_lt.mp (by rw [emb.apply_symm_apply]; exact Fin.lt_def.mpr hj_lt)⟩,
            congrArg Subtype.val (emb.apply_symm_apply jm)⟩)).symm
    have hu_eq : (greedyStep σ₁ s (emb k).1.1).1 = u := (Finset.mem_filter.mp (emb k).2).2
    change p.1.2 (emb k).1 = (σ₁ u k).1
    have hp2 : p.1.2 (emb k).1 =
        chosenEdge σ₁ s (emb k).1.1 (hspec.1 (emb k).1.1 (emb k).1.2) := by
      dsimp only [p, choiceToTrail]; exact Equiv.ofBijective_apply _ _ (emb k).1
    rw [hp2]; dsimp only [chosenEdge]
    exact chosenEdge_eq_of_eq σ₁ hu_eq _ (by rw [hu_eq, h_used])
  have hφ_eq : (trailToChoice hout_pos p).1.1 = φ := funext fun u ↦ by
    have h1 := hord_eq u.1 ⟨(transitionMultigraph N).outdeg u.1 - 1,
      Nat.sub_lt (hout_pos u.1 u.2) Nat.zero_lt_one⟩
    exact h1.trans ((σ u.1).2 u.2)
  exact Sigma.ext (Subtype.ext hφ_eq) (Function.hfunext rfl fun u _ hu ↦ by
    cases hu; exact localOrder_heq hφ_eq fun k ↦ hord_eq u k)

/-- **Fixed-transition Euler-trail count**: for a balanced transition matrix `N` with at least one
`t`-rooted in-arborescence, the number of vertex sequences from `s` to `t` with transition counts
`N` satisfies the denominator-cleared product identity against `t`-rooted in-arborescences. -/
theorem card_eulerTrailSeqs_eq {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → V → ℕ) (s t : V)
    (hbal : ∀ i : V, (∑ j : V, (N i j : ℤ)) - ∑ j : V, (N j i : ℤ) =
      (if i = s then 1 else 0) - (if i = t then 1 else 0))
    (harb : 0 < (@Finset.filter _ ((transitionMultigraph N).IsInArborescence t)
      (Classical.decPred _) Finset.univ).card) :
    (eulerTrailSeqs N s t).card * (∏ u : V, ∏ v : V, Nat.factorial (N u v)) =
      (@Finset.filter _ ((transitionMultigraph N).IsInArborescence t)
        (Classical.decPred _) Finset.univ).card *
        (∏ u : V, Nat.factorial (∑ v : V, N u v + (if u = t then 1 else 0) - 1)) := by
  classical
  obtain ⟨T₀, hT₀⟩ := Finset.card_pos.mp harb
  have hout_pos : ∀ u : V, u ≠ t → 0 < (transitionMultigraph N).outdeg u := fun u hu ↦ by
    obtain ⟨e, ⟨_, hsrc⟩, -⟩ := (Finset.mem_filter.mp hT₀).2.2.1 u hu
    exact Finset.card_pos.mpr ⟨e, ((transitionMultigraph N).mem_outEdges u e).mpr hsrc⟩
  let eqMain : LabeledTrail N s t ≃
      Σ φ : {φ : {u : V // u ≠ t} → (Σ u v : V, Fin (N u v)) //
          (transitionMultigraph N).IsAcyclicChoice t φ},
        ∀ u : V, LocalOrder N t φ.1 φ.2.1 u :=
    ⟨trailToChoice hout_pos, choiceToTrail N s t hbal,
      trailToChoice_left_inv N s t hbal hout_pos, trailToChoice_right_inv N s t hbal hout_pos⟩
  rw [← card_labeledTrail_eq_card_eulerTrailSeqs_mul, Fintype.card_congr eqMain, Fintype.card_sigma]
  have hterm : ∀ φ : {φ : {u : V // u ≠ t} → (Σ u v : V, Fin (N u v)) //
        (transitionMultigraph N).IsAcyclicChoice t φ},
      Fintype.card (∀ u : V, LocalOrder N t φ.1 φ.2.1 u) =
        ∏ u : V, Nat.factorial (∑ v : V, N u v + (if u = t then 1 else 0) - 1) := fun φ ↦ by
    rw [Fintype.card_pi]; exact Finset.prod_congr rfl fun u _ ↦ card_localOrder N t φ.1 φ.2.1 u
  simp_rw [hterm, Finset.sum_const, smul_eq_mul, Finset.card_univ]
  have hsub : (@Finset.filter _ ((transitionMultigraph N).IsInArborescence t)
      (Classical.decPred _) Finset.univ).card =
      Fintype.card {T : Finset (Σ u v : V, Fin (N u v)) //
        (transitionMultigraph N).IsInArborescence t T} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
      fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [hsub, ← Fintype.card_congr ((transitionMultigraph N).inArborescenceEquivAcyclicChoice t)]

end EulerTrail

end Papers.arxiv_2510_02727

end
