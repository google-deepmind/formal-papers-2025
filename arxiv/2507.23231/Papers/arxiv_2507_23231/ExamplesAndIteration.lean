module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, "Perfecting the Line
   Graph", arXiv:2507.23231, https://arxiv.org/abs/2507.23231. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SpectralGraph.ThreeEigenvalues
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2507_23231.SpectrumAndRegular

/-!
# Explicit Regular Families (`K_n` and Paley Lifts) and Iterated Symmetric Lifts

This module formalizes Sections 5, 6, and 7 of *Perfecting the Line Graph* (`arXiv:2507.23231`):
- **Theorem 13 (`thm:Kn-lift`)**: for every $n \ge 4$, $\mathrm{HL}'_2(K_n)$ is connected,
  $(2(n-2))$-regular, vertex-transitive, edge-transitive, has $n(n-1)$ vertices, is perfect and
  box-perfect, admits a canonical $2$-to-$1$ graph homomorphism onto the Johnson graph $J(n, 2)$,
  and has exact four-eigenvalue spectrum $\{2(n-2),\; (n-2)^{\times(n-1)},\; (n-4)^{\times(n-1)},\;
  (-2)^{\times(n^2-3n+1)}\}$.
- **Section 6 & Theorem 14 (`thm:paley-lift-spectrum`)**: the Paley graph $G_p$ on
  $\mathbb{Z}/p\mathbb{Z}$ for prime $p \equiv 1 \pmod 4$, its exact adjacency spectrum
  $\{d,\; ((-1+\sqrt{p})/2)^{\times d},\; ((-1-\sqrt{p})/2)^{\times d}\}$ ($d = (p-1)/2$),
  Theorem 14 for $\mathrm{Spec}(\mathrm{HL}'_2(G_p))$, and the sharp second eigenvalue
  $(p - 4 + \sqrt{p}) / 2$ and spectral gap $(p - 2 - \sqrt{p}) / 2$ (paired with the $p = 5$
  counterexample to the prose display in `Counterexamples.lean`).
- **Section 7 (`Iteration of the Symmetric Lift`)**: the iterated tower $G_0 = G$,
  $G_{k+1} = \mathrm{HL}'_2(G_k)$, its degree recursion $d_{k+1} = 2 d_k - 2$ and closed form
  $d_k = 2^k (d - 2) + 2$, multiplicative vertex growth $n_{k+1} = n_k d_k$, perfection and
  box-perfection for all $k \ge 1$, and spectral recursion for $2 \le d$.
-/

@[expose] public section

namespace Papers.arxiv_2507_23231

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Symmetry Predicates and Complete-Graph Lifts (Theorem 13) -/

section CompleteGraphLifts

/-- A simple graph `H` is **vertex-transitive** if its automorphism group `H ≃g H` acts transitively
on vertices. -/
def IsVertexTransitive {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ x y : W, ∃ φ : H ≃g H, φ x = y

theorem isVertexTransitive_def {W : Type*} (H : SimpleGraph W) :
    IsVertexTransitive H ↔ ∀ x y : W, ∃ φ : H ≃g H, φ x = y :=
  Iff.rfl

/-- A simple graph `H` is **edge-transitive** if its automorphism group `H ≃g H` acts transitively
on `H.edgeSet` via `Iso.lineGraph`. -/
def IsEdgeTransitive {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ e₁ e₂ : H.edgeSet, ∃ φ : H ≃g H, φ.lineGraph e₁ = e₂

theorem isEdgeTransitive_def {W : Type*} (H : SimpleGraph W) :
    IsEdgeTransitive H ↔ ∀ e₁ e₂ : H.edgeSet, ∃ φ : H ≃g H, φ.lineGraph e₁ = e₂ :=
  Iff.rfl

theorem isVertexTransitive_of_iso {W₁ W₂ : Type*} {G : SimpleGraph W₁} {H : SimpleGraph W₂}
    (e : G ≃g H) (hG : IsVertexTransitive G) : IsVertexTransitive H := by
  intro x y
  obtain ⟨φ, hφ⟩ := hG (e.symm x) (e.symm y)
  refine ⟨(e.symm.trans φ).trans e, ?_⟩
  change e (φ (e.symm x)) = y
  rw [hφ, e.apply_symm_apply]

theorem isVertexTransitive_iff_of_iso {W₁ W₂ : Type*} {G : SimpleGraph W₁} {H : SimpleGraph W₂}
    (ψ : G ≃g H) : IsVertexTransitive G ↔ IsVertexTransitive H :=
  ⟨isVertexTransitive_of_iso ψ, isVertexTransitive_of_iso ψ.symm⟩

theorem isEdgeTransitive_of_iso {W₁ W₂ : Type*} {G : SimpleGraph W₁} {H : SimpleGraph W₂}
    (e : G ≃g H) (hG : IsEdgeTransitive G) : IsEdgeTransitive H := by
  intro e₁ e₂
  obtain ⟨φ, hφ⟩ := hG (e.symm.lineGraph e₁) (e.symm.lineGraph e₂)
  refine ⟨(e.symm.trans φ).trans e, ?_⟩
  apply Subtype.ext
  have hval := congrArg Subtype.val hφ
  change Sym2.map (⇑e ∘ ⇑φ ∘ ⇑e.symm) e₁.1 = e₂.1
  rw [← Sym2.map_map, ← Sym2.map_map]
  change Sym2.map e (φ.lineGraph (e.symm.lineGraph e₁)).1 = e₂.1
  rw [hval]
  exact congrArg Subtype.val (e.lineGraph.apply_symm_apply e₂)

theorem isEdgeTransitive_iff_of_iso {W₁ W₂ : Type*} {G : SimpleGraph W₁} {H : SimpleGraph W₂}
    (ψ : G ≃g H) : IsEdgeTransitive G ↔ IsEdgeTransitive H :=
  ⟨isEdgeTransitive_of_iso ψ, isEdgeTransitive_of_iso ψ.symm⟩

/-- Automorphism of `symmetricLiftIntrinsic (completeGraph (Fin n))` induced by a permutation
`σ : Equiv.Perm (Fin n)`. -/
def permCompleteLiftIso {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    symmetricLiftIntrinsic (completeGraph (Fin n)) ≃g
      symmetricLiftIntrinsic (completeGraph (Fin n)) where
  toEquiv :=
    { toFun := fun p ↦ ⟨(σ p.1.1, σ p.1.2), σ.injective.ne p.2⟩
      invFun := fun p ↦ ⟨(σ.symm p.1.1, σ.symm p.1.2), σ.symm.injective.ne p.2⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext (σ.symm_apply_apply _) (σ.symm_apply_apply _))
      right_inv := fun p ↦ Subtype.ext (Prod.ext (σ.apply_symm_apply _) (σ.apply_symm_apply _)) }
  map_rel_iff' {p q} := by
    simp [symmetricLiftIntrinsic_adj_iff, Subtype.ext_iff, Prod.ext_iff, σ.injective.eq_iff]

/-- `symmetricLift (completeGraph (Fin n))` is vertex-transitive for every `n : ℕ`. -/
theorem isVertexTransitive_symmetricLift_completeGraph (n : ℕ) :
    IsVertexTransitive (symmetricLift (completeGraph (Fin n))) := by
  classical
  rw [isVertexTransitive_iff_of_iso (symmetricLiftIsoIntrinsic (completeGraph (Fin n)))]
  intro p q
  rcases p with ⟨⟨u₁, v₁⟩, h₁⟩
  rcases q with ⟨⟨u₂, v₂⟩, h₂⟩
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap u₁ u₂
  have hσ₁_u : σ₁ u₁ = u₂ := Equiv.swap_apply_left u₁ u₂
  have hne_w : σ₁ v₁ ≠ u₂ := by
    rw [← hσ₁_u]
    exact σ₁.injective.ne (Ne.symm h₁)
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ v₁) v₂
  have hσ₂_u : σ₂ u₂ = u₂ := Equiv.swap_apply_of_ne_of_ne hne_w.symm h₂
  have hσ₂_v : σ₂ (σ₁ v₁) = v₂ := Equiv.swap_apply_left (σ₁ v₁) v₂
  refine ⟨permCompleteLiftIso (σ₁.trans σ₂), Subtype.ext (Prod.ext ?_ ?_)⟩
  · change σ₂ (σ₁ u₁) = u₂
    rw [hσ₁_u, hσ₂_u]
  · change σ₂ (σ₁ v₁) = v₂
    exact hσ₂_v

private lemma exists_perm_triple {n : ℕ} (hn : 3 ≤ n) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin n),
      σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b ∧ σ ⟨2, by omega⟩ = c := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by norm_num : (0 : ℕ) ≠ 1)
  have hi02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by norm_num : (0 : ℕ) ≠ 2)
  have hi12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by norm_num : (1 : ℕ) ≠ 2)
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ a
  have hτ₁_0 : τ₁ i₀ = a := Equiv.swap_apply_left i₀ a
  let b' : Fin n := τ₁.symm b
  have hb'_ne0 : b' ≠ i₀ := by
    intro h
    apply hab
    rw [← hτ₁_0, ← h, τ₁.apply_symm_apply]
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap i₁ b'
  let ρ : Equiv.Perm (Fin n) := τ₂.trans τ₁
  have hρ_0 : ρ i₀ = a := by
    change τ₁ (τ₂ i₀) = a
    rw [Equiv.swap_apply_of_ne_of_ne hi01 hb'_ne0.symm, hτ₁_0]
  have hρ_1 : ρ i₁ = b := by
    change τ₁ (τ₂ i₁) = b
    rw [Equiv.swap_apply_left, τ₁.apply_symm_apply]
  let c' : Fin n := ρ.symm c
  have hc'_ne0 : c' ≠ i₀ := by
    intro h
    apply hac
    rw [← hρ_0, ← h, ρ.apply_symm_apply]
  have hc'_ne1 : c' ≠ i₁ := by
    intro h
    apply hbc
    rw [← hρ_1, ← h, ρ.apply_symm_apply]
  let τ₃ : Equiv.Perm (Fin n) := Equiv.swap i₂ c'
  refine ⟨τ₃.trans ρ, ?_, ?_, ?_⟩
  · change ρ (τ₃ i₀) = a
    rw [Equiv.swap_apply_of_ne_of_ne hi02 hc'_ne0.symm, hρ_0]
  · change ρ (τ₃ i₁) = b
    rw [Equiv.swap_apply_of_ne_of_ne hi12 hc'_ne1.symm, hρ_1]
  · change ρ (τ₃ i₂) = c
    rw [Equiv.swap_apply_left, ρ.apply_symm_apply]

/-- `symmetricLift (completeGraph (Fin n))` is edge-transitive for every `3 ≤ n`. -/
theorem isEdgeTransitive_symmetricLift_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    IsEdgeTransitive (symmetricLift (completeGraph (Fin n))) := by
  rw [isEdgeTransitive_iff_of_iso (symmetricLiftIsoIntrinsic (completeGraph (Fin n)))]
  let H := symmetricLiftIntrinsic (completeGraph (Fin n))
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by norm_num : (0 : ℕ) ≠ 1)
  have hi02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by norm_num : (0 : ℕ) ≠ 2)
  have hi12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by norm_num : (1 : ℕ) ≠ 2)
  let p₀₁ : SymLiftVert (completeGraph (Fin n)) := ⟨(i₀, i₁), hi01⟩
  let p₀₂ : SymLiftVert (completeGraph (Fin n)) := ⟨(i₀, i₂), hi02⟩
  have hadj₀ : H.Adj p₀₁ p₀₂ :=
    ⟨fun h ↦ hi12 (congrArg (fun q : SymLiftVert _ ↦ q.1.2) h), Or.inl rfl⟩
  let e₀ : H.edgeSet := ⟨s(p₀₁, p₀₂), hadj₀⟩
  have horbit : ∀ e : H.edgeSet, ∃ φ : H ≃g H, φ.lineGraph e₀ = e := by
    rintro ⟨d, hd⟩
    induction d using Sym2.ind with
    | _ p q =>
      rw [mem_edgeSet] at hd
      have hd' := hd
      rw [symmetricLiftIntrinsic_adj_iff] at hd'
      obtain ⟨hpq, htail | hhead⟩ := hd'
      · rcases p with ⟨⟨a, b⟩, hab⟩
        rcases q with ⟨⟨a', c⟩, hac⟩
        dsimp only at htail
        subst htail
        have hbc : b ≠ c := fun h ↦ hpq (Subtype.ext (Prod.ext rfl h))
        obtain ⟨σ, h0, h1, h2⟩ := exists_perm_triple hn hab hac hbc
        refine ⟨permCompleteLiftIso σ, Subtype.ext ?_⟩
        change s(permCompleteLiftIso σ p₀₁, permCompleteLiftIso σ p₀₂) = _
        have hp1 : permCompleteLiftIso σ p₀₁ = ⟨(a, b), hab⟩ :=
          Subtype.ext (Prod.ext h0 h1)
        have hp2 : permCompleteLiftIso σ p₀₂ = ⟨(a, c), hac⟩ :=
          Subtype.ext (Prod.ext h0 h2)
        rw [hp1, hp2]
      · rcases p with ⟨⟨b, a⟩, hba⟩
        rcases q with ⟨⟨c, a'⟩, hca⟩
        dsimp only at hhead
        subst hhead
        have hbc : b ≠ c := fun h ↦ hpq (Subtype.ext (Prod.ext h rfl))
        obtain ⟨σ, h0, h1, h2⟩ := exists_perm_triple hn hba.symm hca.symm hbc
        refine ⟨(permCompleteLiftIso σ).trans (liftInvolutionIntrinsic (completeGraph (Fin n))),
          Subtype.ext ?_⟩
        change s(liftInvolutionIntrinsic _ (permCompleteLiftIso σ p₀₁),
          liftInvolutionIntrinsic _ (permCompleteLiftIso σ p₀₂)) = _
        have hp1 : liftInvolutionIntrinsic _ (permCompleteLiftIso σ p₀₁) = ⟨(b, a), hba⟩ :=
          Subtype.ext (Prod.ext h1 h0)
        have hp2 : liftInvolutionIntrinsic _ (permCompleteLiftIso σ p₀₂) = ⟨(c, a), hca⟩ :=
          Subtype.ext (Prod.ext h2 h0)
        rw [hp1, hp2]
  intro e₁ e₂
  obtain ⟨φ₁, hφ₁⟩ := horbit e₁
  obtain ⟨φ₂, hφ₂⟩ := horbit e₂
  refine ⟨φ₁.symm.trans φ₂, Subtype.ext ?_⟩
  rw [← hφ₁]
  have hsymm : φ₁.symm.lineGraph (φ₁.lineGraph e₀) = e₀ := φ₁.lineGraph.symm_apply_apply e₀
  change (Sym2.map (⇑φ₂ ∘ ⇑φ₁.symm) (φ₁.lineGraph e₀).1) = e₂.1
  rw [← Sym2.map_map]
  change (φ₂.lineGraph (φ₁.symm.lineGraph (φ₁.lineGraph e₀))).1 = e₂.1
  rw [hsymm, hφ₂]

/-- Vertex count of `symmetricLift (completeGraph (Fin n))`: `n * (n - 1)`. -/
theorem card_symmetricLift_completeGraph (n : ℕ) :
    Fintype.card (completeGraph (Fin n)).bipartiteDoubleCover.edgeSet = n * (n - 1) := by
  rw [Fintype.card_congr (symLiftVertEquivEdgeSet (completeGraph (Fin n))).symm]
  change Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1)
  rw [Fintype.card_subtype]
  let diag : Finset (Fin n × Fin n) :=
    Finset.univ.map ⟨fun x : Fin n ↦ (x, x), fun a b h ↦ (Prod.mk.inj h).1⟩
  have hcomp : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) = Finset.univ \ diag := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, diag,
      Finset.mem_map]
    constructor
    · intro hxy ⟨z, hz⟩
      exact hxy ((Prod.mk.inj hz).1.symm.trans (Prod.mk.inj hz).2)
    · intro h hxy
      exact h ⟨x, Prod.ext rfl hxy⟩
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]
  simp only [diag, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  cases n with
  | zero => simp
  | succ m =>
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    rw [hmul, Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- Canonical `2`-to-`1` graph homomorphism from `symmetricLift (completeGraph (Fin n))` onto the
Johnson graph `johnsonGraph (Fin n) 2`, sending each oriented edge `(u, v)` to `{u, v}`. -/
def completeLiftToJohnsonHom (n : ℕ) :
    symmetricLift (completeGraph (Fin n)) →g johnsonGraph (Fin n) 2 :=
  { toFun := fun e ↦
      ⟨{(symmetricLiftIsoIntrinsic (completeGraph (Fin n)) e).1.1,
        (symmetricLiftIsoIntrinsic (completeGraph (Fin n)) e).1.2},
        Finset.card_pair (symmetricLiftIsoIntrinsic (completeGraph (Fin n)) e).2⟩
    map_rel' := by
      intro e₁ e₂ hadj
      have hadj' : (symmetricLiftIntrinsic (completeGraph (Fin n))).Adj
          (symmetricLiftIsoIntrinsic _ e₁) (symmetricLiftIsoIntrinsic _ e₂) :=
        (symmetricLiftIsoIntrinsic _).map_adj_iff.mpr hadj
      set p := symmetricLiftIsoIntrinsic (completeGraph (Fin n)) e₁
      set q := symmetricLiftIsoIntrinsic (completeGraph (Fin n)) e₂
      rw [symmetricLiftIntrinsic_adj_iff] at hadj'
      obtain ⟨hpq, h1 | h2⟩ := hadj'
      · rw [johnsonGraph_adj]
        dsimp only
        have hv_ne : p.1.2 ≠ q.1.2 := fun h ↦ hpq (Subtype.ext (Prod.ext h1 h))
        have hinter : ({p.1.1, p.1.2} ∩ {q.1.1, q.1.2} : Finset (Fin n)) = {p.1.1} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp1 | hp2, hq1 | hq2⟩
            · exact hp1
            · exact hp1
            · exact hq1.trans h1.symm
            · exact False.elim (hv_ne (hp2.symm.trans hq2))
          · intro hx
            exact ⟨Or.inl hx, Or.inl (hx.trans h1)⟩
        rw [hinter, Finset.card_singleton]
      · rw [johnsonGraph_adj]
        dsimp only
        have hu_ne : p.1.1 ≠ q.1.1 := fun h ↦ hpq (Subtype.ext (Prod.ext h h2))
        have hinter : ({p.1.1, p.1.2} ∩ {q.1.1, q.1.2} : Finset (Fin n)) = {p.1.2} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp1 | hp2, hq1 | hq2⟩
            · exact False.elim (hu_ne (hp1.symm.trans hq1))
            · exact hq2.trans h2.symm
            · exact hp2
            · exact hp2
          · intro hx
            exact ⟨Or.inr hx, Or.inr (hx.trans h2)⟩
        rw [hinter, Finset.card_singleton] }

/-- Every vertex of `johnsonGraph (Fin n) 2` has exact preimage size `2` under
`completeLiftToJohnsonHom n` (`2`-to-`1` surjection). -/
theorem card_fiber_completeLiftToJohnsonHom (n : ℕ)
    (S : {s : Finset (Fin n) // s.card = 2}) :
    (Finset.univ.filter fun e ↦ completeLiftToJohnsonHom n e = S).card = 2 := by
  obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp S.2
  let p₁ : SymLiftVert (completeGraph (Fin n)) := ⟨(u, v), huv⟩
  let p₂ : SymLiftVert (completeGraph (Fin n)) := ⟨(v, u), huv.symm⟩
  let e₁ := (symmetricLiftIsoIntrinsic (completeGraph (Fin n))).symm p₁
  let e₂ := (symmetricLiftIsoIntrinsic (completeGraph (Fin n))).symm p₂
  have hne : e₁ ≠ e₂ := by
    intro h
    have hp : p₁ = p₂ := (symmetricLiftIsoIntrinsic _).symm.injective h
    exact huv (congrArg (fun q : SymLiftVert _ ↦ q.1.1) hp)
  have hfib : (Finset.univ.filter fun e ↦ completeLiftToJohnsonHom n e = S) = {e₁, e₂} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro he
      have hset : ({(symmetricLiftIsoIntrinsic _ e).1.1,
          (symmetricLiftIsoIntrinsic _ e).1.2} : Finset (Fin n)) = {u, v} := by
        have hval := congrArg Subtype.val he
        exact hval.trans hS
      have hmem1 : (symmetricLiftIsoIntrinsic _ e).1.1 ∈ ({u, v} : Finset (Fin n)) := by
        rw [← hset]; simp
      have hmem2 : (symmetricLiftIsoIntrinsic _ e).1.2 ∈ ({u, v} : Finset (Fin n)) := by
        rw [← hset]; simp
      have hp_ne := (symmetricLiftIsoIntrinsic _ e).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact False.elim (hp_ne (h1.trans h2.symm))
      · left
        apply (symmetricLiftIsoIntrinsic _).injective
        rw [show symmetricLiftIsoIntrinsic _ e₁ = p₁ from
          (symmetricLiftIsoIntrinsic _).apply_symm_apply p₁]
        exact Subtype.ext (Prod.ext h1 h2)
      · right
        apply (symmetricLiftIsoIntrinsic _).injective
        rw [show symmetricLiftIsoIntrinsic _ e₂ = p₂ from
          (symmetricLiftIsoIntrinsic _).apply_symm_apply p₂]
        exact Subtype.ext (Prod.ext h1 h2)
      · exact False.elim (hp_ne (h1.trans h2.symm))
    · rintro (rfl | rfl)
      · apply Subtype.ext
        change ({(symmetricLiftIsoIntrinsic _ e₁).1.1,
            (symmetricLiftIsoIntrinsic _ e₁).1.2} : Finset (Fin n)) = S.1
        rw [(symmetricLiftIsoIntrinsic _).apply_symm_apply p₁, hS]
      · apply Subtype.ext
        change ({(symmetricLiftIsoIntrinsic _ e₂).1.1,
            (symmetricLiftIsoIntrinsic _ e₂).1.2} : Finset (Fin n)) = S.1
        rw [(symmetricLiftIsoIntrinsic _).apply_symm_apply p₂, hS, Finset.pair_comm]
  rw [hfib, Finset.card_pair hne]

/-- Exact real adjacency spectrum of `completeGraph (Fin n)` for `1 ≤ n`:
`{(n : ℝ) - 1} + replicate (n - 1) (-1)`. -/
theorem spectrumMultiset_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    (completeGraph (Fin n)).spectrumMultiset =
      {(n : ℝ) - 1} + Multiset.replicate (n - 1) (-1) := by
  let A_col : Matrix (Fin n) Unit ℝ := Matrix.of fun _ _ ↦ 1
  let B_row : Matrix Unit (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  have hAB : A_col * B_row = (completeGraph (Fin n)).adjMatrix ℝ + (1 : ℝ) • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [A_col, B_row, Matrix.mul_apply, hij]
  have hBA_char : (B_row * A_col).charpoly = Polynomial.X - Polynomial.C (n : ℝ) := by
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [B_row, A_col, Matrix.charmatrix, Matrix.mul_apply]
  have hcomp_one : (((completeGraph (Fin n)).adjMatrix ℝ + (1 : ℝ) • 1).charpoly).comp
      (Polynomial.X + Polynomial.C 1) =
        ((completeGraph (Fin n)).adjMatrix ℝ).charpoly := by
    let evalHom : ℝ[X] →+* ℝ[X] :=
      Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C 1)
    change evalHom ((completeGraph (Fin n)).adjMatrix ℝ + (1 : ℝ) • 1).charmatrix.det =
      ((completeGraph (Fin n)).adjMatrix ℝ).charmatrix.det
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [evalHom, Matrix.charmatrix, hij, Polynomial.eval₂_sub,
      Polynomial.eval₂_X]
  have hschur := congrArg (fun p : ℝ[X] ↦ p.comp (Polynomial.X + Polynomial.C 1))
    (charpoly_mul_mul_X_pow A_col B_row)
  rw [Fintype.card_unit, pow_one, Fintype.card_fin, hAB, hBA_char] at hschur
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp, hcomp_one] at hschur
  have hfactor : (Polynomial.X + Polynomial.C (1 : ℝ)) ^ n *
      (Polynomial.X + Polynomial.C 1 - Polynomial.C (n : ℝ)) =
      ((Polynomial.X - Polynomial.C ((n : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (n - 1)) *
      (Polynomial.X + Polynomial.C 1) := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    have hX1 : Polynomial.X + Polynomial.C (1 : ℝ) = Polynomial.X - Polynomial.C (-1 : ℝ) := by
      simp [sub_eq_add_neg]
    have hpow : (Polynomial.X + Polynomial.C (1 : ℝ)) ^ n =
        (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (n - 1) * (Polynomial.X + Polynomial.C 1) := by
      nth_rw 1 [hn_eq]
      rw [pow_succ, ← hX1]
    have hXn : Polynomial.X + Polynomial.C (1 : ℝ) - Polynomial.C (n : ℝ) =
        Polynomial.X - Polynomial.C ((n : ℝ) - 1) := by
      simp [sub_eq_add_neg]
      ring
    rw [hpow, hXn]
    ring
  rw [hfactor] at hschur
  have hX_ne : (Polynomial.X + Polynomial.C (1 : ℝ)) ≠ 0 := by
    rw [show Polynomial.X + Polynomial.C (1 : ℝ) = Polynomial.X - Polynomial.C (-1 : ℝ) by
      simp [sub_eq_add_neg]]
    exact (Polynomial.monic_X_sub_C (-1 : ℝ)).ne_zero
  have hchar := mul_right_cancel₀ hX_ne hschur
  rw [SimpleGraph.spectrumMultiset_def, hchar]
  have hm1 : (Polynomial.X - Polynomial.C ((n : ℝ) - 1)).Monic := Polynomial.monic_X_sub_C _
  have hm2 : ((Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (n - 1)).Monic :=
    (Polynomial.monic_X_sub_C _).pow _
  rw [Polynomial.roots_mul (hm1.mul hm2).ne_zero, Polynomial.roots_X_sub_C,
    roots_X_sub_C_pow_eq]

theorem isRegularOfDegree_completeGraph_fin (n : ℕ) :
    (completeGraph (Fin n)).IsRegularOfDegree (n - 1) := by
  intro v
  rw [← (completeGraph (Fin n)).card_neighborFinset_eq_degree]
  have hnb : (completeGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
    ext w
    simp [ne_comm]
  rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- **Theorem 13 (`\label{thm:Kn-lift}`, Spectrum of $\mathrm{HL}'_2(K_n)$ with multiplicities)**:
For `4 ≤ n`, the adjacency spectrum multiset of `symmetricLift (completeGraph (Fin n))` consists of
`2(n - 2)` (`× 1`), `n - 2` (`× (n - 1)`), `n - 4` (`× (n - 1)`), and `-2` (`× (n^2 - 3n + 1)`),
and has `toFinset` equal to `{2(n - 2), n - 2, n - 4, -2}` of cardinality `4`. -/
theorem spectrumMultiset_symmetricLift_completeGraph {n : ℕ} (hn : 4 ≤ n) :
    (symmetricLift (completeGraph (Fin n))).spectrumMultiset =
      {2 * ((n : ℝ) - 2)} + Multiset.replicate (n - 1) ((n : ℝ) - 2) +
        Multiset.replicate (n - 1) ((n : ℝ) - 4) +
        Multiset.replicate (n ^ 2 - 3 * n + 1) (-2) ∧
    (symmetricLift (completeGraph (Fin n))).spectrumMultiset.toFinset =
      {2 * ((n : ℝ) - 2), (n : ℝ) - 2, (n : ℝ) - 4, -2} ∧
    (symmetricLift (completeGraph (Fin n))).spectrumMultiset.toFinset.card = 4 := by
  have hreg : (completeGraph (Fin n)).IsRegularOfDegree (n - 1) :=
    isRegularOfDegree_completeGraph_fin n
  have hd2 : 2 ≤ n - 1 := by omega
  have hspec := spectrumMultiset_symmetricLift_regular (completeGraph (Fin n)) hreg hd2
  have hbase := spectrumMultiset_completeGraph (by omega : 1 ≤ n)
  have hmap1 :
      (Finset.univ.val.map fun i ↦ ((n - 1 : ℕ) : ℝ) - 2 +
          (completeGraph (Fin n)).adjEigenvalues i) =
        {2 * ((n : ℝ) - 2)} + Multiset.replicate (n - 1) ((n : ℝ) - 4) := by
    calc
      (Finset.univ.val.map fun i ↦ ((n - 1 : ℕ) : ℝ) - 2 +
          (completeGraph (Fin n)).adjEigenvalues i)
        = (completeGraph (Fin n)).spectrumMultiset.map (fun x ↦ ((n - 1 : ℕ) : ℝ) - 2 + x) := by
            rw [(completeGraph (Fin n)).spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map]
            rfl
      _ = ({(n : ℝ) - 1} + Multiset.replicate (n - 1) (-1)).map
            (fun x ↦ ((n - 1 : ℕ) : ℝ) - 2 + x) := by rw [hbase]
      _ = {2 * ((n : ℝ) - 2)} + Multiset.replicate (n - 1) ((n : ℝ) - 4) := by
            rw [Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate,
              Nat.cast_sub (by omega)]
            congr 2 <;> ring
  have hmap2 :
      (Finset.univ.val.map fun i ↦ ((n - 1 : ℕ) : ℝ) - 2 -
          (completeGraph (Fin n)).adjEigenvalues i) =
        {-2} + Multiset.replicate (n - 1) ((n : ℝ) - 2) := by
    calc
      (Finset.univ.val.map fun i ↦ ((n - 1 : ℕ) : ℝ) - 2 -
          (completeGraph (Fin n)).adjEigenvalues i)
        = (completeGraph (Fin n)).spectrumMultiset.map (fun x ↦ ((n - 1 : ℕ) : ℝ) - 2 - x) := by
            rw [(completeGraph (Fin n)).spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map]
            rfl
      _ = ({(n : ℝ) - 1} + Multiset.replicate (n - 1) (-1)).map
            (fun x ↦ ((n - 1 : ℕ) : ℝ) - 2 - x) := by rw [hbase]
      _ = {-2} + Multiset.replicate (n - 1) ((n : ℝ) - 2) := by
            rw [Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate,
              Nat.cast_sub (by omega)]
            congr 2 <;> ring
  have hmult_neg2 : 1 + n * (n - 1 - 2) = n ^ 2 - 3 * n + 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 : 4 + k - 1 - 2 = k + 1 := by omega
    have h2 : (4 + k) ^ 2 = 3 * (4 + k) + (k ^ 2 + 5 * k + 4) := by ring
    rw [h1, h2, Nat.add_sub_cancel_left]
    ring
  have hfull :
      (symmetricLift (completeGraph (Fin n))).spectrumMultiset =
        {2 * ((n : ℝ) - 2)} + Multiset.replicate (n - 1) ((n : ℝ) - 2) +
          Multiset.replicate (n - 1) ((n : ℝ) - 4) +
          Multiset.replicate (n ^ 2 - 3 * n + 1) (-2) := by
    rw [hspec, hmap1, hmap2, Fintype.card_fin]
    have h1 : ({-2} : Multiset ℝ) = Multiset.replicate 1 (-2) := rfl
    rw [h1, ← hmult_neg2, Multiset.replicate_add]
    ac_rfl
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos1 : n - 1 ≠ 0 := by omega
  have hpos2 : n ^ 2 - 3 * n + 1 ≠ 0 := by
    rw [← hmult_neg2]
    omega
  have hfin : (symmetricLift (completeGraph (Fin n))).spectrumMultiset.toFinset =
      {2 * ((n : ℝ) - 2), (n : ℝ) - 2, (n : ℝ) - 4, -2} := by
    ext x
    simp only [Multiset.mem_toFinset, hfull, Multiset.mem_add, Multiset.mem_singleton,
      Multiset.mem_replicate, ne_eq, hpos1, hpos2, not_false_eq_true, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hcard4 : (symmetricLift (completeGraph (Fin n))).spectrumMultiset.toFinset.card = 4 := by
    rw [hfin]
    have h12 : 2 * ((n : ℝ) - 2) ≠ (n : ℝ) - 2 := by linarith
    have h13 : 2 * ((n : ℝ) - 2) ≠ (n : ℝ) - 4 := by linarith
    have h14 : 2 * ((n : ℝ) - 2) ≠ -2 := by linarith
    have h23 : (n : ℝ) - 2 ≠ (n : ℝ) - 4 := by linarith
    have h24 : (n : ℝ) - 2 ≠ -2 := by linarith
    have h34 : (n : ℝ) - 4 ≠ -2 := by linarith
    simp [h12, h13, h14, h23, h24, h34]
  exact ⟨hfull, hfin, hcard4⟩

/-- **Theorem 13 (`\label{thm:Kn-lift}`, Full Structural & Spectral Theorem for
$\mathrm{HL}'_2(K_n)$)**:
For every `4 ≤ n`, `symmetricLift (completeGraph (Fin n))` is connected, `(2 * (n - 2))`-regular,
vertex-transitive, edge-transitive, has `n * (n - 1)` vertices, is `IsPerfect` and `IsBoxPerfect`,
admits the canonical `2`-to-`1` homomorphism `completeLiftToJohnsonHom n` onto
`johnsonGraph (Fin n) 2`, and has exact `4`-eigenvalue spectrum `{2(n-2), n-2, n-4, -2}`. -/
theorem completeGraph_symmetricLift_properties {n : ℕ} (hn : 4 ≤ n) :
    (symmetricLift (completeGraph (Fin n))).Connected ∧
      (symmetricLift (completeGraph (Fin n))).IsRegularOfDegree (2 * (n - 2)) ∧
      IsVertexTransitive (symmetricLift (completeGraph (Fin n))) ∧
      IsEdgeTransitive (symmetricLift (completeGraph (Fin n))) ∧
      Fintype.card (completeGraph (Fin n)).bipartiteDoubleCover.edgeSet = n * (n - 1) ∧
      (symmetricLift (completeGraph (Fin n))).IsPerfect ∧
      IsBoxPerfect (symmetricLift (completeGraph (Fin n))) ∧
      (∀ S, (Finset.univ.filter fun e ↦ completeLiftToJohnsonHom n e = S).card = 2) ∧
      (symmetricLift (completeGraph (Fin n))).spectrumMultiset.toFinset =
        {2 * ((n : ℝ) - 2), (n : ℝ) - 2, (n : ℝ) - 4, -2} ∧
      (symmetricLift (completeGraph (Fin n))).spectrumMultiset.toFinset.card = 4 := by
  have h_nonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn_Kn : (completeGraph (Fin n)).Connected :=
    @Connected.mk _ _
      (fun u v ↦ if h : u = v then h ▸ Reachable.refl u else Adj.reachable h)
      h_nonempty
  have hne_Kn : (completeGraph (Fin n)).edgeSet.Nonempty :=
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  have hnbip_Kn : ¬ (completeGraph (Fin n)).IsBipartite := by
    rintro ⟨c⟩
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    have h01 : c v0 ≠ c v1 := c.valid (by simp [v0, v1, Fin.ext_iff])
    have h02 : c v0 ≠ c v2 := c.valid (by simp [v0, v2, Fin.ext_iff])
    have h12 : c v1 ≠ c v2 := c.valid (by simp [v1, v2, Fin.ext_iff])
    revert h01 h02 h12
    generalize c v0 = c0
    generalize c v1 = c1
    generalize c v2 = c2
    fin_cases c0 <;> fin_cases c1
    all_goals fin_cases c2 <;> decide
  have hconn := symmetricLift_connected_of_not_isBipartite hconn_Kn hne_Kn hnbip_Kn
  have hreg_raw := isRegularOfDegree_symmetricLift (completeGraph (Fin n))
    (isRegularOfDegree_completeGraph_fin n)
  have hdeg_eq : 2 * (n - 1) - 2 = 2 * (n - 2) := by omega
  rw [hdeg_eq] at hreg_raw
  have hspec := spectrumMultiset_symmetricLift_completeGraph hn
  exact ⟨hconn, hreg_raw, isVertexTransitive_symmetricLift_completeGraph n,
    isEdgeTransitive_symmetricLift_completeGraph (by omega),
    card_symmetricLift_completeGraph n,
    (symmetricLift_perfect_clawFree_oddHoleFree (completeGraph (Fin n))).1,
    isBoxPerfect_symmetricLift (completeGraph (Fin n)),
    card_fiber_completeLiftToJohnsonHom n, hspec.2.1, hspec.2.2⟩

end CompleteGraphLifts

/-! ### 2. Paley Graphs and Theorem 14 (Spectrum and Gap of Paley Lifts) -/

section PaleyGraphLifts

/-- The **Paley graph** `paleyGraph p` on `ZMod p` (symmetrized unconditionally so it is a
`SimpleGraph (ZMod p)` for every `p : ℕ`; for prime `p ≡ 1 (mod 4)`, `-1` is a square so
`(paleyGraph p).Adj u v ↔ u ≠ v ∧ IsSquare (u - v)`). -/
def paleyGraph (p : ℕ) : SimpleGraph (ZMod p) where
  Adj u v := u ≠ v ∧ IsSquare (u - v) ∧ IsSquare (v - u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem five_le_of_prime_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    5 ≤ p := by
  by_contra! hlt
  interval_cases p
  · exact Nat.not_prime_zero hp
  · exact Nat.not_prime_one hp
  · omega
  · omega
  · exact absurd hp (by decide)

theorem paleyGraph_adj_iff {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (u v : ZMod p) :
    (paleyGraph p).Adj u v ↔ u ≠ v ∧ IsSquare (u - v) := by
  have hneg1 : IsSquare (-1 : ZMod p) :=
    ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hne, hsq⟩ ↦ ⟨hne, hsq, ?_⟩⟩
  have hrev : v - u = (-1 : ZMod p) * (u - v) := by ring
  rw [hrev]
  exact hneg1.mul hsq

/-- For prime `p ≡ 1 (mod 4)`, `paleyGraph p` is `((p - 1) / 2)`-regular. -/
theorem isRegularOfDegree_paleyGraph {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    [DecidableRel (paleyGraph p).Adj] :
    (paleyGraph p).IsRegularOfDegree ((p - 1) / 2) := by
  classical
  have hp5 := five_le_of_prime_mod_four_eq_one Fact.out hp4
  have hchar2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hsum0 := quadraticChar_sum_zero (F := ZMod p) hchar2
  let S : Finset (ZMod p) := Finset.univ.erase 0
  let Q : Finset (ZMod p) := S.filter IsSquare
  let N : Finset (ZMod p) := S.filter (fun x ↦ ¬ IsSquare x)
  have hS_union : S = Q ∪ N := (Finset.filter_union_filter_not_eq IsSquare S).symm
  have hQN_disj : Disjoint Q N := Finset.disjoint_filter_filter_not S S IsSquare
  have hS_card : S.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hsum_S : ∑ x ∈ S, quadraticChar (ZMod p) x = 0 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), hsum0, quadraticChar_zero, sub_zero]
  have hsum_Q : ∑ x ∈ Q, quadraticChar (ZMod p) x = (Q.card : ℤ) := by
    have h1 : ∀ x ∈ Q, quadraticChar (ZMod p) x = 1 := fun x hx ↦ by
      obtain ⟨hxS, hsq⟩ := Finset.mem_filter.mp hx
      exact (quadraticChar_one_iff_isSquare (Finset.ne_of_mem_erase hxS)).mpr hsq
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_N : ∑ x ∈ N, quadraticChar (ZMod p) x = -(N.card : ℤ) := by
    have hm1 : ∀ x ∈ N, quadraticChar (ZMod p) x = -1 := fun x hx ↦
      quadraticChar_neg_one_iff_not_isSquare.mpr (Finset.mem_filter.mp hx).2
    rw [Finset.sum_congr rfl hm1, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hQ_card : Q.card = (p - 1) / 2 := by
    rw [hS_union, Finset.sum_union hQN_disj, hsum_Q, hsum_N] at hsum_S
    have hcard_union : Q.card + N.card = p - 1 := by
      rw [← Finset.card_union_of_disjoint hQN_disj, ← hS_union, hS_card]
    omega
  intro u
  rw [← (paleyGraph p).card_neighborFinset_eq_degree, ← hQ_card]
  refine Finset.card_bij (fun v _ ↦ u - v) (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_neighborFinset, paleyGraph_adj_iff hp4] at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hv.1, Finset.mem_univ _⟩,
      hv.2⟩
  · linear_combination -h
  · obtain ⟨hxS, hsq⟩ := Finset.mem_filter.mp hx
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hxS
    refine ⟨u - x, ?_, by ring⟩
    rw [mem_neighborFinset, paleyGraph_adj_iff hp4]
    have hdiff : u - (u - x) = x := by ring
    exact ⟨fun h ↦ hx0 (by linear_combination h), by rw [hdiff]; exact hsq⟩

/-- For prime `p ≡ 1 (mod 4)`, `paleyGraph p` is connected and non-bipartite. -/
theorem connected_and_not_isBipartite_paleyGraph {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    (paleyGraph p).Connected ∧ ¬ (paleyGraph p).IsBipartite := by
  have hp5 := five_le_of_prime_mod_four_eq_one Fact.out hp4
  have h1_ne : (1 : ZMod p) ≠ 0 := by
    intro h10
    have hdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by rw [Nat.cast_one]; exact h10)
    have hle := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  have hadj_step : ∀ x : ZMod p, (paleyGraph p).Adj x (x + 1) := by
    intro x
    rw [paleyGraph_adj_iff hp4]
    have hne : x ≠ x + 1 := fun h ↦ h1_ne (by linear_combination -h)
    have hneg1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hdiff : x - (x + 1) = -1 := by ring
    exact ⟨hne, hdiff ▸ hneg1⟩
  have hreach_nat : ∀ k : ℕ, (paleyGraph p).Reachable 0 (k : ZMod p) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one]
      exact ih.trans (hadj_step (m : ZMod p)).reachable
  have hconn : (paleyGraph p).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hu : (u.val : ZMod p) = u := ZMod.natCast_zmod_val u
    have hv : (v.val : ZMod p) = v := ZMod.natCast_zmod_val v
    rw [← hu, ← hv]
    exact (hreach_nat u.val).symm.trans (hreach_nat v.val)
  have hnbip : ¬ (paleyGraph p).IsBipartite := by
    rintro ⟨c⟩
    have hcol : ∀ k : ℕ, c (k : ZMod p) = if k % 2 = 0 then c 0 else 1 - c 0 := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have hstep : c ((m + 1 : ℕ) : ZMod p) ≠ c (m : ZMod p) := by
          rw [Nat.cast_add, Nat.cast_one]
          exact (c.valid (hadj_step (m : ZMod p))).symm
        rw [ih] at hstep
        by_cases hm : m % 2 = 0
        · have hm1 : (m + 1) % 2 = 1 := by omega
          simp only [hm, ↓reduceIte] at hstep
          simp only [hm1, one_ne_zero, ↓reduceIte]
          revert hstep
          generalize c 0 = c0
          generalize c ((m + 1 : ℕ) : ZMod p) = cm1
          fin_cases c0 <;> fin_cases cm1 <;> decide
        · have hm1 : (m + 1) % 2 = 0 := by omega
          simp only [hm, ↓reduceIte] at hstep
          simp only [hm1, ↓reduceIte]
          revert hstep
          generalize c 0 = c0
          generalize c ((m + 1 : ℕ) : ZMod p) = cm1
          fin_cases c0 <;> fin_cases cm1 <;> decide
    have hp_col := hcol p
    have hp_odd : p % 2 = 1 := by omega
    rw [ZMod.natCast_self, hp_odd] at hp_col
    simp only [one_ne_zero, ↓reduceIte] at hp_col
    revert hp_col
    generalize c 0 = c0
    fin_cases c0 <;> decide
  exact ⟨hconn, hnbip⟩

private lemma quadraticChar_paley_corr {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (x y : ZMod p) :
    ∑ z : ZMod p, (quadraticChar (ZMod p) (x - z) : ℝ) * (quadraticChar (ZMod p) (z - y) : ℝ) =
      if x = y then (p : ℝ) - 1 else -1 := by
  classical
  have hp5 := five_le_of_prime_mod_four_eq_one Fact.out hp4
  have hchar2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  have h1_ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hneg1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hχ_neg1 : quadraticChar (ZMod p) (-1) = 1 :=
    (quadraticChar_one_iff_isSquare hneg1_ne).mpr (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
  have hsym : ∀ a b : ZMod p, quadraticChar (ZMod p) (a - b) = quadraticChar (ZMod p) (b - a) := by
    intro a b
    have hneg : a - b = (-1) * (b - a) := by ring
    rw [hneg, map_mul, hχ_neg1, one_mul]
  simp_rw [hsym x]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hterm : ∀ z : ZMod p,
        (quadraticChar (ZMod p) (z - x) : ℝ) * (quadraticChar (ZMod p) (z - x) : ℝ) =
          if z = x then 0 else 1 := by
      intro z
      by_cases hzx : z = x
      · subst hzx; simp
      · have hsq : quadraticChar (ZMod p) (z - x) ^ 2 = 1 :=
          quadraticChar_sq_one (sub_ne_zero.mpr hzx)
        have hsqR : ((quadraticChar (ZMod p) (z - x) : ℝ)) ^ 2 = 1 := by exact_mod_cast hsq
        simp only [hzx, ↓reduceIte, ← sq, hsqR]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hrest : ∀ z ∈ Finset.univ.erase x, (if z = x then (0 : ℝ) else 1) = 1 :=
      fun z hz ↦ ite_eq_right (Finset.ne_of_mem_erase hz)
    rw [ite_eq_left rfl, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  · simp only [hxy, ↓reduceIte]
    let δ : ZMod p := x - y
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hxy
    have hcast :
        (∑ z : ZMod p,
          (quadraticChar (ZMod p) (z - x) : ℝ) * (quadraticChar (ZMod p) (z - y) : ℝ)) =
        ((∑ z : ZMod p, quadraticChar (ZMod p) (z - x) * quadraticChar (ZMod p) (z - y) : ℤ) : ℝ) :=
      by push_cast; rfl
    rw [hcast]
    suffices hZ :
        (∑ z : ZMod p, quadraticChar (ZMod p) (z - x) * quadraticChar (ZMod p) (z - y)) = -1 by
      rw [hZ]; norm_num
    have hshift :
        (∑ z : ZMod p, quadraticChar (ZMod p) (z - x) * quadraticChar (ZMod p) (z - y)) =
        ∑ w : ZMod p, quadraticChar (ZMod p) w * quadraticChar (ZMod p) (w + δ) := by
      refine Finset.sum_equiv (Equiv.subRight x) (fun _ ↦ by simp) fun z _ ↦ ?_
      have hz : z - y = (z - x) + δ := by dsimp [δ]; ring
      rw [hz]
      rfl
    rw [hshift, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
      quadraticChar_zero, zero_mul, zero_add]
    have hrewrite :
        ∀ w ∈ (Finset.univ.erase (0 : ZMod p)),
          quadraticChar (ZMod p) w * quadraticChar (ZMod p) (w + δ) =
            quadraticChar (ZMod p) (1 + δ * w⁻¹) := by
      intro w hw
      have hw0 : w ≠ 0 := Finset.ne_of_mem_erase hw
      have hfac : w + δ = w * (1 + δ * w⁻¹) := by
        rw [mul_add, mul_one, ← mul_assoc, mul_comm w δ, mul_assoc, mul_inv_cancel₀ hw0, mul_one]
      rw [hfac, map_mul, ← mul_assoc, ← sq, quadraticChar_sq_one hw0, one_mul]
    rw [Finset.sum_congr rfl hrewrite]
    have hbij :
        ∑ w ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (1 + δ * w⁻¹) =
          ∑ t ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) t := by
      refine Finset.sum_bij (fun w _ ↦ 1 + δ * w⁻¹) (fun w hw ↦ ?_)
        (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
      · have hw0 : w ≠ 0 := Finset.ne_of_mem_erase hw
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h1
        have hmul0 : δ * w⁻¹ = 0 := by linear_combination h1
        exact mul_ne_zero hδ (inv_ne_zero hw0) hmul0
      · have hmul_eq : δ * w₁⁻¹ = δ * w₂⁻¹ := by linear_combination heq
        exact inv_injective (mul_left_cancel₀ hδ hmul_eq)
      · have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase ht)
        refine ⟨δ * (t - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hδ (inv_ne_zero ht1),
          Finset.mem_univ _⟩, ?_⟩
        rw [mul_inv_rev, inv_inv, mul_comm (t - 1), ← mul_assoc, mul_inv_cancel₀ hδ, one_mul]
        ring
    rw [hbij, Finset.sum_erase_eq_sub (Finset.mem_univ (1 : ZMod p)),
      quadraticChar_sum_zero hchar2, MulChar.map_one]
    ring

/-- **Exact Adjacency Spectrum of the Paley Graph `paleyGraph p`** (`p` prime, `p ≡ 1 (mod 4)`):
`(paleyGraph p).spectrumMultiset` consists of `d = (p - 1) / 2` (`× 1`),
`(-1 + √p) / 2` (`× d`), and `(-1 - √p) / 2` (`× d`). -/
theorem spectrumMultiset_paleyGraph {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    [DecidableRel (paleyGraph p).Adj] :
    let d := (p - 1) / 2
    (paleyGraph p).HasThreeEigenvalues (d : ℝ)
        ((-1 + Real.sqrt p) / 2) ((-1 - Real.sqrt p) / 2) ∧
      (paleyGraph p).spectrumMultiset =
        {(d : ℝ)} + Multiset.replicate d ((-1 + Real.sqrt p) / 2) +
          Multiset.replicate d ((-1 - Real.sqrt p) / 2) := by
  intro d
  have hp5 := five_le_of_prime_mod_four_eq_one Fact.out hp4
  obtain ⟨hconn, hnbip⟩ := connected_and_not_isBipartite_paleyGraph hp4
  have hreg := isRegularOfDegree_paleyGraph hp4
  have hd_eq : 2 * d = p - 1 := by omega
  have hd_real : (d : ℝ) = ((p : ℝ) - 1) / 2 := by
    have hcast : (2 : ℝ) * (d : ℝ) = (p : ℝ) - 1 := by
      have h := congrArg (Nat.cast (R := ℝ)) hd_eq
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at h
      exact h
    linarith
  have hntop : paleyGraph p ≠ ⊤ := by
    intro htop
    have hnb_eq : (paleyGraph p).neighborFinset 0 = Finset.univ.erase 0 := by
      ext x
      rw [mem_neighborFinset, Finset.mem_erase, and_iff_left (Finset.mem_univ x), ne_comm]
      exact Eq.to_iff (congrFun (congrFun (congrArg SimpleGraph.Adj htop) 0) x)
    have hc := congrArg Finset.card hnb_eq
    rw [(paleyGraph p).card_neighborFinset_eq_degree, hreg 0,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card] at hc
    omega
  let A : Matrix (ZMod p) (ZMod p) ℝ := (paleyGraph p).adjMatrix ℝ
  let J : Matrix (ZMod p) (ZMod p) ℝ := Matrix.of fun _ _ ↦ 1
  let S : Matrix (ZMod p) (ZMod p) ℝ :=
    Matrix.of fun x y ↦ (quadraticChar (ZMod p) (x - y) : ℝ)
  have hS_eq : S = (2 : ℝ) • A - J + 1 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [S, A, J]
    · simp only [S, A, J, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, hxy, ↓reduceIte, add_zero, smul_eq_mul, SimpleGraph.adjMatrix_apply]
      by_cases hadj : (paleyGraph p).Adj x y
      · have hsq : IsSquare (x - y) := ((paleyGraph_adj_iff hp4 x y).mp hadj).2
        have h1 : quadraticChar (ZMod p) (x - y) = 1 :=
          (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hxy)).mpr hsq
        simp [hadj, h1]
        norm_num
      · have hnsq : ¬ IsSquare (x - y) := fun hsq ↦
          hadj ((paleyGraph_adj_iff hp4 x y).mpr ⟨hxy, hsq⟩)
        have hm1 : quadraticChar (ZMod p) (x - y) = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
        simp [hadj, hm1]
  have hS_sq : S ^ 2 = (p : ℝ) • 1 - J := by
    ext x y
    rw [sq, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [S, J, Matrix.of_apply]
    rw [quadraticChar_paley_corr hp4 x y]
    by_cases hxy : x = y <;> simp [hxy]
  have hAJ : A * J = (d : ℝ) • J := by
    ext x y
    rw [Matrix.mul_apply, Matrix.smul_apply]
    simp only [A, J, Matrix.of_apply, mul_one, smul_eq_mul, SimpleGraph.adjMatrix_apply,
      Finset.sum_boole]
    have hnb : (Finset.univ.filter fun z ↦ (paleyGraph p).Adj x z) =
        (paleyGraph p).neighborFinset x := by ext z; simp
    rw [hnb, (paleyGraph p).card_neighborFinset_eq_degree, hreg x]
  have hJA : J * A = (d : ℝ) • J := by
    have hAt : Aᵀ = A := by ext x y; simp [A, SimpleGraph.adjMatrix_apply, adj_comm]
    have hJt : Jᵀ = J := rfl
    have h := congrArg Matrix.transpose hAJ
    rwa [Matrix.transpose_mul, Matrix.transpose_smul, hAt, hJt] at h
  have hJJ : J * J = (p : ℝ) • J := by
    ext x y
    simp [J, Matrix.mul_apply, ZMod.card]
  have hA_quad :
      A ^ 2 + A - (((p : ℝ) - 1) / 4) • 1 = (((p : ℝ) - 1) / 4) • J := by
    have hexp : S ^ 2 = (4 : ℝ) • (A ^ 2 + A) + 1 - (p : ℝ) • J := by
      have hcalc : (2 : ℝ) • A - J + 1 = (2 : ℝ) • A + (-1 : ℝ) • J + 1 := by
        ext x y; simp [sub_eq_add_neg]
      rw [hS_eq, hcalc, sq]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.one_mul, smul_smul, hAJ, hJA, hJJ]
      ext x y
      by_cases hxy : x = y <;>
        simp only [sq A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          hxy, ↓reduceIte, smul_eq_mul, hd_real, J, Matrix.of_apply] <;>
        ring
    rw [hexp] at hS_sq
    ext x y
    have hxy := congrFun (congrFun hS_sq x) y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hxy ⊢
    linarith
  let θ₁ : ℝ := (-1 + Real.sqrt p) / 2
  let θ₂ : ℝ := (-1 - Real.sqrt p) / 2
  let α : ZMod p → ℝ := fun _ ↦ Real.sqrt (((p : ℝ) - 1) / 4)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < ((p : ℝ) - 1) / 4 := by
    have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    linarith
  have hlt : θ₂ < θ₁ := by
    dsimp [θ₁, θ₂]
    have hsq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    linarith
  have hα_pos : ∀ x : ZMod p, 0 < α x := fun _ ↦ Real.sqrt_pos.mpr hp1_pos
  have hrank1 :
      A ^ 2 - (θ₁ + θ₂) • A + (θ₁ * θ₂) • 1 = Matrix.vecMulVec α α := by
    have hsum : θ₁ + θ₂ = -1 := by dsimp [θ₁, θ₂]; ring
    have hprod : θ₁ * θ₂ = -(((p : ℝ) - 1) / 4) := by
      dsimp [θ₁, θ₂]
      have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
      nlinarith
    have hvec : Matrix.vecMulVec α α = (((p : ℝ) - 1) / 4) • J := by
      ext x y
      simp only [Matrix.vecMulVec_apply, α, J, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        mul_one]
      exact Real.mul_self_sqrt hp1_pos.le
    rw [hsum, hprod, hvec, ← hA_quad]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨θ₀, hthree, hα_eig, -⟩ :=
    SimpleGraph.hasThreeEigenvalues_of_rank_one hconn hntop hlt hα_pos hrank1
  have hθ₀_eq : θ₀ = (d : ℝ) := by
    have hreg_eig : A *ᵥ α = (d : ℝ) • α := by
      ext x
      have hrow : ∑ y : ZMod p, A x y = (d : ℝ) := by
        have h := congrFun (congrFun hAJ x) 0
        simp only [J, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, mul_one,
          smul_eq_mul] at h
        exact h
      simp only [Matrix.mulVec, dotProduct, α, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_mul, hrow]
    have hx := congrFun (hα_eig.symm.trans hreg_eig) 0
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    exact mul_right_cancel₀ (hα_pos 0).ne' hx
  rw [hθ₀_eq] at hthree
  have hsum_mult := hthree.sum_eigenvalueMultiplicity
  rw [ZMod.card] at hsum_mult
  have htr := hthree.trace_eq
  set m₁ := (paleyGraph p).eigenvalueMultiplicity θ₁
  set m₂ := (paleyGraph p).eigenvalueMultiplicity θ₂
  have hm_eq : m₁ = d ∧ m₂ = d := by
    have hsum_real : (1 : ℝ) + (m₁ : ℝ) + (m₂ : ℝ) = (p : ℝ) := by exact_mod_cast hsum_mult
    have hsq_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    have hdiff : ((m₁ : ℝ) - (m₂ : ℝ)) * Real.sqrt p = 0 := by
      dsimp [θ₁, θ₂] at htr
      linarith
    have hm12_real : (m₁ : ℝ) = (m₂ : ℝ) := by
      have h0 := (mul_eq_zero.mp hdiff).resolve_right hsq_ne
      linarith
    have hm12 : m₁ = m₂ := Nat.cast_injective hm12_real
    omega
  have hchar := hthree.charpoly_eq
  change ((paleyGraph p).adjMatrix ℝ).charpoly =
    (Polynomial.X - Polynomial.C (d : ℝ)) * (Polynomial.X - Polynomial.C θ₁) ^ m₁ *
      (Polynomial.X - Polynomial.C θ₂) ^ m₂ at hchar
  rw [hm_eq.1, hm_eq.2] at hchar
  have hspec_eq :
      (paleyGraph p).spectrumMultiset =
        {(d : ℝ)} + Multiset.replicate d θ₁ + Multiset.replicate d θ₂ := by
    rw [SimpleGraph.spectrumMultiset_def, hchar]
    have hm0 : (Polynomial.X - Polynomial.C (d : ℝ)).Monic := Polynomial.monic_X_sub_C _
    have hp1 : ((Polynomial.X - Polynomial.C θ₁) ^ d).Monic := (Polynomial.monic_X_sub_C _).pow _
    have hp2 : ((Polynomial.X - Polynomial.C θ₂) ^ d).Monic := (Polynomial.monic_X_sub_C _).pow _
    rw [Polynomial.roots_mul ((hm0.mul hp1).mul hp2).ne_zero,
      Polynomial.roots_mul (hm0.mul hp1).ne_zero,
      Polynomial.roots_X_sub_C, roots_X_sub_C_pow_eq, roots_X_sub_C_pow_eq]
  exact ⟨hthree, hspec_eq⟩

/-- **Theorem 14 (`\label{thm:paley-lift-spectrum}`, Spectrum of $\mathrm{HL}'_2(G_p)$)**:
Let `G_p = paleyGraph p` on `p ≡ 1 (mod 4)` vertices (`p` prime), with degree `d = (p - 1) / 2`.
Then `(symmetricLift (paleyGraph p)).spectrumMultiset` equals the multiset union of
`{d - 2 + λ : λ ∈ Spec(G_p)}`, `{d - 2 - λ : λ ∈ Spec(G_p)}`, and `{-2}^{× p(d - 2)}`. -/
theorem spectrumMultiset_symmetricLift_paleyGraph {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    [DecidableRel (paleyGraph p).Adj]
    [Fintype (paleyGraph p).bipartiteDoubleCover.edgeSet]
    [DecidableEq (paleyGraph p).bipartiteDoubleCover.edgeSet]
    [DecidableRel (symmetricLift (paleyGraph p)).Adj] :
    let d := (p - 1) / 2
    (symmetricLift (paleyGraph p)).spectrumMultiset =
      ((paleyGraph p).spectrumMultiset.map fun x ↦ (d : ℝ) - 2 + x) +
      ((paleyGraph p).spectrumMultiset.map fun x ↦ (d : ℝ) - 2 - x) +
      Multiset.replicate (p * (d - 2)) (-2) := by
  intro d
  have hp5 := five_le_of_prime_mod_four_eq_one Fact.out hp4
  have hreg := isRegularOfDegree_paleyGraph hp4
  have hd2 : 2 ≤ d := by omega
  have hspec := spectrumMultiset_symmetricLift_regular (paleyGraph p) hreg hd2
  have hrep : Fintype.card (ZMod p) * ((p - 1) / 2 - 2) = p * (d - 2) := by
    rw [ZMod.card]
  rw [hspec, hrep, (paleyGraph p).spectrumMultiset_eq_map_adjEigenvalues,
    Multiset.map_map, Multiset.map_map]
  rfl

/-- **Repaired Second Eigenvalue and Spectral Gap of Paley Lifts**
(`perfect_anew__18_.tex:L1153-L1171`):
For prime `p ≡ 1 (mod 4)` and `d = (p - 1) / 2`, since `-λ_- = (1 + √p) / 2 > (-1 + √p) / 2 = λ_+`,
the true second-largest adjacency eigenvalue of `(p - 3)`-regular `symmetricLift (paleyGraph p)` is
`d - 2 - λ_- = (p - 4 + √p) / 2` and its spectral gap is `(p - 2 - √p) / 2`
(correcting the prose display `(p - 5 + √p) / 2` and `(p - 1 - √p) / 2`; see
`Counterexamples.lean` for the `p = 5` refutation). -/
theorem secondAdjEigenvalue_and_gap_symmetricLift_paleyGraph {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) [DecidableRel (paleyGraph p).Adj] :
    let hcn := connected_and_not_isBipartite_paleyGraph hp4
    let hreg := isRegularOfDegree_paleyGraph hp4
    let hbounds := three_le_card_and_two_le_deg_of_connected_not_isBipartite hcn.1 hcn.2 hreg
    (symmetricLift (paleyGraph p)).IsRegularOfDegree (p - 3) ∧
      secondAdjEigenvalue (symmetricLift (paleyGraph p)) hbounds.2.2 =
        ((p : ℝ) - 4 + Real.sqrt p) / 2 ∧
      adjSpectralGap (symmetricLift (paleyGraph p)) (p - 3) hbounds.2.2 =
        ((p : ℝ) - 2 - Real.sqrt p) / 2 := by
  intro hcn hreg hbounds
  have hp5 := five_le_of_prime_mod_four_eq_one Fact.out hp4
  set d := (p - 1) / 2
  have hd2 : 2 ≤ d := by omega
  have h2d_eq : 2 * d - 2 = p - 3 := by omega
  have hd_real : (d : ℝ) = ((p : ℝ) - 1) / 2 := by
    have hcast : (2 : ℝ) * (d : ℝ) = (p : ℝ) - 1 := by
      have h : 2 * d = p - 1 := by omega
      have hc := congrArg (Nat.cast (R := ℝ)) h
      rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at hc
    linarith
  obtain ⟨-, hL_reg, hlam2_lift, -⟩ :=
    secondAdjEigenvalue_and_gap_symmetricLift hcn.1 hcn.2 hreg
  have hL_reg' : (symmetricLift (paleyGraph p)).IsRegularOfDegree (p - 3) := h2d_eq ▸ hL_reg
  obtain ⟨hthree, hspec_paley⟩ := spectrumMultiset_paleyGraph hp4
  let θ₁ : ℝ := (-1 + Real.sqrt p) / 2
  let θ₂ : ℝ := (-1 - Real.sqrt p) / 2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hn2 : 2 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hlast : Fintype.card (ZMod p) - 1 < Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  -- Identify `λ_2(G_p) = θ₁` and `λ_p(G_p) = θ₂` from the sorted eigenvalue multiset `hspec_paley`.
  have hlam0 : (paleyGraph p).adjEigenvalues ⟨0, by rw [ZMod.card]; omega⟩ = (d : ℝ) :=
    hreg.adjEigenvalues_zero_eq_of_regular
  let i₀ : Fin (Fintype.card (ZMod p)) := ⟨0, by rw [ZMod.card]; omega⟩
  let i₁ : Fin (Fintype.card (ZMod p)) := ⟨1, hn2⟩
  let iₙ : Fin (Fintype.card (ZMod p)) := ⟨Fintype.card (ZMod p) - 1, hlast⟩
  have htail_eq :
      ((Finset.univ.erase i₀).val.map (paleyGraph p).adjEigenvalues) =
        Multiset.replicate d θ₁ + Multiset.replicate d θ₂ := by
    have hlhs : (paleyGraph p).spectrumMultiset =
        (d : ℝ) ::ₘ ((Finset.univ.erase i₀).val.map (paleyGraph p).adjEigenvalues) := by
      rw [(paleyGraph p).spectrumMultiset_eq_map_adjEigenvalues]
      have huniv : (Finset.univ : Finset (Fin (Fintype.card (ZMod p)))).val =
          i₀ ::ₘ (Finset.univ.erase i₀).val :=
        (Finset.erase_val Finset.univ i₀) ▸ (Multiset.cons_erase (Finset.mem_univ i₀)).symm
      rw [huniv, Multiset.map_cons, hlam0]
    have hrhs : ({(d : ℝ)} : Multiset ℝ) + Multiset.replicate d θ₁ + Multiset.replicate d θ₂ =
        (d : ℝ) ::ₘ (Multiset.replicate d θ₁ + Multiset.replicate d θ₂) := by
      simp [Multiset.cons_add]
    rw [hlhs, hrhs] at hspec_paley
    exact (Multiset.cons_inj_right _).mp hspec_paley
  have hlam1_eq : (paleyGraph p).adjEigenvalues i₁ = θ₁ := by
    have hmem_lhs : (paleyGraph p).adjEigenvalues i₁ ∈
        (Finset.univ.erase i₀).val.map (paleyGraph p).adjEigenvalues :=
      Multiset.mem_map.mpr ⟨i₁,
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne one_ne_zero, Finset.mem_univ _⟩, rfl⟩
    have hle : (paleyGraph p).adjEigenvalues i₁ ≤ θ₁ := by
      rw [htail_eq, Multiset.mem_add] at hmem_lhs
      rcases hmem_lhs with h1 | h2
      · rw [Multiset.eq_of_mem_replicate h1]
      · rw [Multiset.eq_of_mem_replicate h2]; dsimp [θ₁, θ₂]; linarith
    have hθ₁_mem : θ₁ ∈ (Finset.univ.erase i₀).val.map (paleyGraph p).adjEigenvalues := by
      rw [htail_eq]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    rw [Multiset.mem_map] at hθ₁_mem
    obtain ⟨j, hj, hj_eq⟩ := hθ₁_mem
    have hj' : j ∈ Finset.univ.erase i₀ := hj
    have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj').1
    have hj_ge : i₁ ≤ j := Fin.le_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hj_ne (Fin.ext h0))
    have hge : θ₁ ≤ (paleyGraph p).adjEigenvalues i₁ :=
      hj_eq ▸ (paleyGraph p).adjEigenvalues_antitone hj_ge
    exact le_antisymm hle hge
  have hlamn_eq : (paleyGraph p).adjEigenvalues iₙ = θ₂ := by
    have hiₙ_ne : iₙ ≠ i₀ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [iₙ, i₀] at hv
      rw [ZMod.card] at hv
      omega
    have hmem_lhs : (paleyGraph p).adjEigenvalues iₙ ∈
        (Finset.univ.erase i₀).val.map (paleyGraph p).adjEigenvalues :=
      Multiset.mem_map.mpr ⟨iₙ, Finset.mem_erase.mpr ⟨hiₙ_ne, Finset.mem_univ _⟩, rfl⟩
    have hge : θ₂ ≤ (paleyGraph p).adjEigenvalues iₙ := by
      rw [htail_eq, Multiset.mem_add] at hmem_lhs
      rcases hmem_lhs with h1 | h2
      · rw [Multiset.eq_of_mem_replicate h1]; dsimp [θ₁, θ₂]; linarith
      · rw [Multiset.eq_of_mem_replicate h2]
    have hθ₂_mem : θ₂ ∈ (Finset.univ.erase i₀).val.map (paleyGraph p).adjEigenvalues := by
      rw [htail_eq]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    rw [Multiset.mem_map] at hθ₂_mem
    obtain ⟨j, -, hj_eq⟩ := hθ₂_mem
    have hj_le : j ≤ iₙ := Fin.le_def.mpr (by dsimp [iₙ]; omega)
    have hle : (paleyGraph p).adjEigenvalues iₙ ≤ θ₂ :=
      hj_eq ▸ (paleyGraph p).adjEigenvalues_antitone hj_le
    exact le_antisymm hle hge
  have hsec_val : secondAdjEigenvalue (symmetricLift (paleyGraph p)) hbounds.2.2 =
      ((p : ℝ) - 4 + Real.sqrt p) / 2 := by
    rw [hlam2_lift, secondAdjEigenvalue_def, hlam1_eq, hlamn_eq]
    have hmax : (d : ℝ) - 2 + θ₁ ≤ (d : ℝ) - 2 - θ₂ := by
      dsimp [θ₁, θ₂]; linarith
    rw [max_eq_right hmax, hd_real]
    dsimp [θ₂]
    ring
  have hgap_val : adjSpectralGap (symmetricLift (paleyGraph p)) (p - 3) hbounds.2.2 =
      ((p : ℝ) - 2 - Real.sqrt p) / 2 := by
    rw [adjSpectralGap_def, hsec_val, Nat.cast_sub (by omega : 3 ≤ p), Nat.cast_ofNat]
    ring
  exact ⟨hL_reg', hsec_val, hgap_val⟩

end PaleyGraphLifts

/-! ### 3. Iteration of the Symmetric Lift (Section 7) -/

section IteratedSymmetricLift

universe u

/-- Bundled `(vertex type, graph)` tower $G_0 = G$, $G_{k+1} = \mathrm{HL}'_2(G_k)$ staying in
`Type u` via `symmetricLiftIntrinsic` (canonically isomorphic at every step to `symmetricLift`). -/
def iteratedSymmetricLiftPair {V : Type u} (G : SimpleGraph V) :
    ℕ → Σ W : Type u, SimpleGraph W
  | 0 => ⟨V, G⟩
  | k + 1 =>
      ⟨SymLiftVert (iteratedSymmetricLiftPair G k).2,
        symmetricLiftIntrinsic (iteratedSymmetricLiftPair G k).2⟩

/-- Vertex carrier $V(G_k)$ of the `k`-th iterated symmetric lift. -/
def IteratedLiftVert {V : Type u} (G : SimpleGraph V) (k : ℕ) : Type u :=
  (iteratedSymmetricLiftPair G k).1

/-- The `k`-th iterated symmetric lift $G_k$ (`G_0 = G`, `G_{k+1} ≃g symmetricLift G_k`). -/
def iteratedSymmetricLift {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph (IteratedLiftVert G k) :=
  (iteratedSymmetricLiftPair G k).2

@[simp]
theorem iteratedSymmetricLift_zero {V : Type u} (G : SimpleGraph V) :
    iteratedSymmetricLift G 0 = G :=
  rfl

/-- Canonical step isomorphism $G_{k+1} \simeq_g \mathrm{HL}'_2(G_k)$ (`symmetricLift G_k`). -/
def iteratedSymmetricLiftSuccIso {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    iteratedSymmetricLift G (k + 1) ≃g symmetricLift (iteratedSymmetricLift G k) :=
  (symmetricLiftIsoIntrinsic (iteratedSymmetricLift G k)).symm

/-- Degree sequence $d_0 = d$, $d_{k+1} = 2 d_k - 2$ of the iterated symmetric lift (`Section 7.1`).
-/
def iteratedLiftDegree (d : ℕ) : ℕ → ℕ
  | 0 => d
  | k + 1 => 2 * iteratedLiftDegree d k - 2

@[simp]
theorem iteratedLiftDegree_zero (d : ℕ) : iteratedLiftDegree d 0 = d :=
  rfl

@[simp]
theorem iteratedLiftDegree_succ (d k : ℕ) :
    iteratedLiftDegree d (k + 1) = 2 * iteratedLiftDegree d k - 2 :=
  rfl

/-- Closed-form degree formula (`perfect_anew__18_.tex:L1195`): for `2 ≤ d`,
`d_k = 2^k * (d - 2) + 2`. -/
theorem iteratedLiftDegree_eq {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    iteratedLiftDegree d k = 2 ^ k * (d - 2) + 2 := by
  induction k with
  | zero => simp; omega
  | succ m ih =>
    rw [iteratedLiftDegree_succ, ih]
    have hpow : 2 * (2 ^ m * (d - 2) + 2) = 2 ^ (m + 1) * (d - 2) + 4 := by ring
    omega

theorem two_le_iteratedLiftDegree {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    2 ≤ iteratedLiftDegree d k := by
  rw [iteratedLiftDegree_eq hd k]
  omega

/-- Finite carrier recursion for `IteratedLiftVert G k`. -/
@[reducible] noncomputable def fintypeIteratedLiftVert {V : Type u} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : Fintype (IteratedLiftVert G k) :=
  Nat.rec ‹Fintype V›
    (fun m ih ↦
      let _ : Fintype (IteratedLiftVert G m) := ih
      let _ : DecidableRel (iteratedSymmetricLift G m).Adj := Classical.decRel _
      inferInstanceAs (Fintype (SymLiftVert (iteratedSymmetricLift G m))))
    k

/-- **Section 7.1 Regularity & Vertex-Count Recursion (`perfect_anew__18_.tex:L1188-L1202`)**:
If `G` is `d`-regular, then at every stage `k`, `iteratedSymmetricLift G k` is `d_k`-regular with
`d_{k+1} = 2 d_k - 2` and `|V(G_{k+1})| = |V(G_k)| * d_k`. -/
theorem isRegularOfDegree_and_card_iteratedSymmetricLift {V : Type u} [Fintype V]
    (G : SimpleGraph V) {d : ℕ} (hreg : ∀ v, @SimpleGraph.degree _ G v
      (by classical exact inferInstance) = d) :
    ∀ k : ℕ,
      let _ : Fintype (IteratedLiftVert G k) := fintypeIteratedLiftVert G k
      let _ : Fintype (IteratedLiftVert G (k + 1)) := fintypeIteratedLiftVert G (k + 1)
      (∀ x : IteratedLiftVert G k,
        @SimpleGraph.degree _ (iteratedSymmetricLift G k) x
          (by classical exact inferInstance) = iteratedLiftDegree d k) ∧
      @Fintype.card (IteratedLiftVert G (k + 1)) (fintypeIteratedLiftVert G (k + 1)) =
        @Fintype.card (IteratedLiftVert G k) (fintypeIteratedLiftVert G k) *
          iteratedLiftDegree d k := by
  intro k
  induction k with
  | zero =>
    classical
    let _ : Fintype (IteratedLiftVert G 1) := fintypeIteratedLiftVert G 1
    refine ⟨fun v ↦ ?_, ?_⟩
    · change @SimpleGraph.degree V G v _ = d
      exact (congrArg (@SimpleGraph.degree V G v) (Subsingleton.elim _ _)).trans (hreg v)
    have hcard1 : Fintype.card (IteratedLiftVert G 1) =
        Fintype.card G.bipartiteDoubleCover.edgeSet :=
      Fintype.card_congr (symLiftVertEquivEdgeSet G)
    have h2m : 2 * G.edgeFinset.card = Fintype.card V * d := by
      have hhand := G.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : V, G.degree v = Fintype.card V * d := by simp [hreg]
      omega
    rw [hcard1, card_symmetricLift_vert G, h2m, iteratedLiftDegree_zero]
    rfl
  | succ m ih =>
    classical
    let _ : Fintype (IteratedLiftVert G m) := fintypeIteratedLiftVert G m
    let _ : Fintype (IteratedLiftVert G (m + 1)) := fintypeIteratedLiftVert G (m + 1)
    let _ : Fintype (IteratedLiftVert G (m + 2)) := fintypeIteratedLiftVert G (m + 2)
    have hreg_m : (iteratedSymmetricLift G m).IsRegularOfDegree (iteratedLiftDegree d m) := by
      intro x
      convert ih.1 x
    have hreg_succ_sym :
        (symmetricLift (iteratedSymmetricLift G m)).IsRegularOfDegree
          (iteratedLiftDegree d (m + 1)) := by
      rw [iteratedLiftDegree_succ]
      exact isRegularOfDegree_symmetricLift (iteratedSymmetricLift G m) hreg_m
    have hreg_succ :
        (iteratedSymmetricLift G (m + 1)).IsRegularOfDegree (iteratedLiftDegree d (m + 1)) := by
      intro x
      rw [← (iteratedSymmetricLiftSuccIso G m).degree_eq x]
      exact hreg_succ_sym (iteratedSymmetricLiftSuccIso G m x)
    refine ⟨fun x ↦ by convert hreg_succ x, ?_⟩
    have hcard_step : Fintype.card (IteratedLiftVert G (m + 2)) =
        Fintype.card (iteratedSymmetricLift G (m + 1)).bipartiteDoubleCover.edgeSet :=
      Fintype.card_congr (symLiftVertEquivEdgeSet (iteratedSymmetricLift G (m + 1)))
    have h2m : 2 * (iteratedSymmetricLift G (m + 1)).edgeFinset.card =
        Fintype.card (IteratedLiftVert G (m + 1)) * iteratedLiftDegree d (m + 1) := by
      have hhand := (iteratedSymmetricLift G (m + 1)).sum_degrees_eq_twice_card_edges
      have hsum : ∑ x : IteratedLiftVert G (m + 1), (iteratedSymmetricLift G (m + 1)).degree x =
          Fintype.card (IteratedLiftVert G (m + 1)) * iteratedLiftDegree d (m + 1) := by
        simp [hreg_succ.degree_eq]
      omega
    rw [hcard_step, card_symmetricLift_vert (iteratedSymmetricLift G (m + 1)), h2m]

/-- Every positive iterate `iteratedSymmetricLift G (k + 1)` (`k ≥ 0`) is perfect, claw-free,
odd-hole-free, and box-perfect. -/
theorem iteratedSymmetricLift_succ_perfect_and_boxPerfect {V : Type u} [Finite V]
    (G : SimpleGraph V) (k : ℕ) [Fintype (IteratedLiftVert G (k + 1))] :
    (iteratedSymmetricLift G (k + 1)).IsPerfect ∧
      (iteratedSymmetricLift G (k + 1)).IsClawFree ∧
      ¬ PaperLib.SimpleGraph.HasOddHole (iteratedSymmetricLift G (k + 1)) ∧
      IsBoxPerfect (iteratedSymmetricLift G (k + 1)) := by
  classical
  have : Finite (IteratedLiftVert G k) := by
    induction k with
    | zero => exact ‹Finite V›
    | succ m ih =>
      let _ : Finite (IteratedLiftVert G m) := ih
      exact inferInstanceAs (Finite (SymLiftVert (iteratedSymmetricLift G m)))
  let Gk := iteratedSymmetricLift G k
  let _ : Fintype Gk.bipartiteDoubleCover.edgeSet := Fintype.ofFinite _
  let φ := (iteratedSymmetricLiftSuccIso G k).symm
  have hp := symmetricLift_perfect_clawFree_oddHoleFree Gk
  have hperf : (iteratedSymmetricLift G (k + 1)).IsPerfect := by
    rw [isPerfect_iff_forall_set]
    intro S
    have hiso : (iteratedSymmetricLift G (k + 1)).induce S ≃g
        (symmetricLift Gk).induce (φ ⁻¹' S) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨φ.symm x.1, by
              change φ (φ.symm x.1) ∈ S
              rw [φ.apply_symm_apply]
              exact x.2⟩
            invFun := fun y ↦ ⟨φ y.1, y.2⟩
            left_inv := fun x ↦ Subtype.ext (φ.apply_symm_apply x.1)
            right_inv := fun y ↦ Subtype.ext (φ.symm_apply_apply y.1) }
        map_rel_iff' := φ.symm.map_rel_iff' }
    rw [chromaticNumber_congr hiso, cliqueNum_congr hiso]
    exact isPerfect_iff_forall_set.mp hp.1 (φ ⁻¹' S)
  have hclaw : (iteratedSymmetricLift G (k + 1)).IsClawFree :=
    PaperLib.SimpleGraph.IsLineGraph.isClawFree ⟨_, Gk.bipartiteDoubleCover, ⟨φ.symm⟩⟩
  have hno_hole : ¬ PaperLib.SimpleGraph.HasOddHole (iteratedSymmetricLift G (k + 1)) :=
    (PaperLib.SimpleGraph.IsPerfect.isBerge hperf).not_hasOddHole
  exact ⟨hperf, hclaw, hno_hole, Iso.isBoxPerfect φ (isBoxPerfect_symmetricLift Gk)⟩

/-- **Section 7.2 Spectral Recursion in the Regular Case (`perfect_anew__18_.tex:L1210-L1220`)**:
For any `d_k`-regular stage `G_k` with `2 ≤ d_k`, the spectrum multiset of
`G_{k+1} = iteratedSymmetricLift G (k + 1)` is
`{d_k - 2 + λ : λ ∈ Spec(G_k)} + {d_k - 2 - λ : λ ∈ Spec(G_k)} + (-2)^{× n_k (d_k - 2)}`. -/
theorem spectrumMultiset_iteratedSymmetricLift_succ {V : Type u} (G : SimpleGraph V) (k : ℕ)
    [Fintype (IteratedLiftVert G k)] [DecidableEq (IteratedLiftVert G k)]
    [DecidableRel (iteratedSymmetricLift G k).Adj]
    [Fintype (IteratedLiftVert G (k + 1))] [DecidableEq (IteratedLiftVert G (k + 1))]
    [DecidableRel (iteratedSymmetricLift G (k + 1)).Adj]
    {dk : ℕ} (hreg : (iteratedSymmetricLift G k).IsRegularOfDegree dk) (hdk : 2 ≤ dk) :
    (iteratedSymmetricLift G (k + 1)).spectrumMultiset =
      ((iteratedSymmetricLift G k).spectrumMultiset.map fun x ↦ (dk : ℝ) - 2 + x) +
      ((iteratedSymmetricLift G k).spectrumMultiset.map fun x ↦ (dk : ℝ) - 2 - x) +
      Multiset.replicate (Fintype.card (IteratedLiftVert G k) * (dk - 2)) (-2) := by
  classical
  let Gk := iteratedSymmetricLift G k
  let _ : Fintype Gk.edgeSet := Fintype.ofFinite _
  let _ : Fintype Gk.bipartiteDoubleCover.edgeSet := Fintype.ofFinite _
  have hiso : (iteratedSymmetricLift G (k + 1)).spectrumMultiset =
      (symmetricLift Gk).spectrumMultiset := by
    have h := (iteratedSymmetricLiftSuccIso G k).spectrumMultiset_eq
    convert h
  rw [hiso, spectrumMultiset_symmetricLift_regular Gk hreg hdk,
    Gk.spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map, Multiset.map_map]
  rfl

end IteratedSymmetricLift

end Papers.arxiv_2507_23231
