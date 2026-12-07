module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehul Bafna, Shaghik Amirian, "Computation
   of Graph Polynomials via Tree Decomposition: Theory, Algorithms, and Python Implementation",
   arXiv:2509.16816 (v2), https://arxiv.org/abs/2509.16816. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2509_16816.CompositionOrder

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Chromatic Polynomial via Composition Order

Formalizes Section 4.2 of Bafna and Amirian (`arXiv:2509.16816v2`) under standard Lean axioms,
expressed on `SimpleGraph.chromaticPolynomial` (`P(G, x)`):

1. **Definitions 10–11 & Lemma 12**: `chromaticPolynomial_eq_sum_finpartition`,
   `monic_chromaticPolynomial`, `natDegree_chromaticPolynomial`, `eval_natCast_chromaticPolynomial`,
   and `chromaticNumber_le_card_sub_indepNum_add_one` (`χ(G) ≤ |V| - α(G) + 1`).
2. **Table 5 DP system**: `chromaticAddVertex`, `chromaticDelVertex`, `chromaticAddEdge`,
   `chromaticDPSystem`, and `runCompDP_chromaticDPSystem_eq`.
3. **Table 6 verification on Figure 6**: `fig6_chromaticNumber`, `fig6_runCompDP_chromatic`, and
   `fig6_chromaticPolynomial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_16816

open SimpleGraph Polynomial

section DefinitionsAndBounds

/-- **Definitions 10–11**: falling-factorial expansion of `G.chromaticPolynomial` over
independent-set partitions of `V`. -/
theorem chromaticPolynomial_eq_sum_finpartition {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.chromaticPolynomial =
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidablePred (fun P : Finpartition (Finset.univ : Finset V) ↦
        ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)) := Classical.decPred _
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset V) ↦
        ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)), descPochhammer ℤ P.parts.card :=
  SimpleGraph.chromaticPolynomial_eq_sum_finpartition G

/-- `P(G, x)` is a monic polynomial. -/
theorem monic_chromaticPolynomial {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticPolynomial.Monic := SimpleGraph.monic_chromaticPolynomial G

/-- `P(G, x)` has degree `|V|`. -/
theorem natDegree_chromaticPolynomial {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.chromaticPolynomial.natDegree = Fintype.card V := SimpleGraph.natDegree_chromaticPolynomial G

/-- For every `k : ℕ`, `P(G, k)` equals the number of proper `k`-colorings of `G`. -/
theorem eval_natCast_chromaticPolynomial {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.chromaticPolynomial.eval (k : ℤ) = (Fintype.card (G.Coloring (Fin k)) : ℤ) :=
  SimpleGraph.eval_chromaticPolynomial_natCast G k

/-- **Lemma 12**: `χ(G) ≤ |V| - α(G) + 1`. -/
theorem chromaticNumber_le_card_sub_indepNum_add_one {V : Type*} (G : SimpleGraph V)
    [Fintype V] : G.chromaticNumber ≤ (Fintype.card V - G.indepNum + 1 : ℕ) := by
  classical
  obtain ⟨S, hS⟩ := G.maximumIndepSet_exists; let T := Finset.univ \ S
  have hTcard : T.card = Fintype.card V - G.indepNum := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      G.maximumIndepSet_card_eq_indepNum S hS]
  let e : T ≃ Fin T.card := T.equivFin
  let c : V → Fin (T.card + 1) := fun v ↦
    if hv : v ∈ S then ⟨T.card, Nat.lt_succ_self _⟩
    else Fin.castSucc (e ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
  have hcol : G.Colorable (T.card + 1) := by
    refine ⟨Coloring.mk c fun {u v} hadj heq ↦ ?_⟩; dsimp only [c] at heq
    split_ifs at heq with hu hv hv
    · exact hS.isIndepSet hu hv (G.ne_of_adj hadj) hadj
    · exact absurd (congrArg Fin.val heq) (Nat.ne_of_gt (e _).2)
    · exact absurd (congrArg Fin.val heq) (Nat.ne_of_lt (e _).2)
    · exact G.ne_of_adj hadj (Subtype.ext_iff.mp (e.injective (Fin.castSucc_inj.mp heq)))
  calc G.chromaticNumber ≤ (T.card + 1 : ℕ) := hcol.chromaticNumber_le
    _ = (Fintype.card V - G.indepNum + 1 : ℕ) := by rw [hTcard]

end DefinitionsAndBounds

section Table5System

/-- **Table 5 (`+v`)**: vertex addition transition for the chromatic polynomial. -/
@[expose] noncomputable def chromaticAddVertex {V : Type*} [DecidableEq V] (v : V)
    (y : Finset (Finset V)) (f : Polynomial ℤ) : List (Finset (Finset V) × Polynomial ℤ) :=
  (insert {v} y, (Polynomial.X - (y.card : Polynomial ℤ)) * f) ::
    y.toList.map fun B ↦ (insert (insert v B) (y.erase B), f)
theorem chromaticAddVertex_def {V : Type*} [DecidableEq V] (v : V) :
    chromaticAddVertex v = fun y f ↦
      (insert {v} y, (Polynomial.X - (y.card : Polynomial ℤ)) * f) ::
        y.toList.map fun B ↦ (insert (insert v B) (y.erase B), f) := rfl
@[simp] theorem chromaticAddVertex_apply {V : Type*} [DecidableEq V] (v : V)
    (y : Finset (Finset V)) (f : Polynomial ℤ) : chromaticAddVertex v y f =
      (insert {v} y, (Polynomial.X - (y.card : Polynomial ℤ)) * f) ::
        y.toList.map fun B ↦ (insert (insert v B) (y.erase B), f) := rfl

/-- **Table 5 (`-v`)**: vertex deletion transition for the chromatic polynomial. -/
@[expose] def chromaticDelVertex {V : Type*} [DecidableEq V] (v : V)
    (y : Finset (Finset V)) (f : Polynomial ℤ) : List (Finset (Finset V) × Polynomial ℤ) :=
  [((y.image fun B ↦ B.erase v).filter Finset.Nonempty, f)]
theorem chromaticDelVertex_def {V : Type*} [DecidableEq V] (v : V) :
    chromaticDelVertex v = fun y f ↦
      [((y.image fun B ↦ B.erase v).filter Finset.Nonempty, f)] := rfl
@[simp] theorem chromaticDelVertex_apply {V : Type*} [DecidableEq V] (v : V)
    (y : Finset (Finset V)) (f : Polynomial ℤ) : chromaticDelVertex v y f =
      [((y.image fun B ↦ B.erase v).filter Finset.Nonempty, f)] := rfl

/-- **Table 5 (`e`)**: edge insertion transition for the chromatic polynomial. -/
@[expose] noncomputable def chromaticAddEdge {V : Type*} (e : Sym2 V)
    (y : Finset (Finset V)) (f : Polynomial ℤ) : List (Finset (Finset V) × Polynomial ℤ) :=
  let _ := Classical.propDecidable (∃ B ∈ y, ∀ u ∈ e, u ∈ B)
  if ∃ B ∈ y, ∀ u ∈ e, u ∈ B then [] else [(y, f)]
@[simp] theorem chromaticAddEdge_eq_nil {V : Type*} {e : Sym2 V} {y : Finset (Finset V)}
    {f : Polynomial ℤ} (h : ∃ B ∈ y, ∀ u ∈ e, u ∈ B) : chromaticAddEdge e y f = [] := by
  dsimp only [chromaticAddEdge]
  split_ifs
  rfl
@[simp] theorem chromaticAddEdge_eq_singleton {V : Type*} {e : Sym2 V} {y : Finset (Finset V)}
    {f : Polynomial ℤ} (h : ¬∃ B ∈ y, ∀ u ∈ e, u ∈ B) : chromaticAddEdge e y f = [(y, f)] := by
  dsimp only [chromaticAddEdge]
  split_ifs
  rfl
theorem chromaticAddEdge_eq_ite {V : Type*} (e : Sym2 V) (y : Finset (Finset V))
    (f : Polynomial ℤ) [Decidable (∃ B ∈ y, ∀ u ∈ e, u ∈ B)] :
    chromaticAddEdge e y f = if ∃ B ∈ y, ∀ u ∈ e, u ∈ B then [] else [(y, f)] := by
  split_ifs with h
  · exact chromaticAddEdge_eq_nil h
  · exact chromaticAddEdge_eq_singleton h

/-- **Table 5**: composition-order DP system for the chromatic polynomial. -/
@[expose] noncomputable def chromaticDPSystem {V : Type*} [DecidableEq V] :
    CompDPSystem V (Finset (Finset V)) (Polynomial ℤ) where
  init := Finsupp.single ∅ 1; addVertex := chromaticAddVertex
  delVertex := chromaticDelVertex; addEdge := chromaticAddEdge
@[simp] theorem chromaticDPSystem_init {V : Type*} [DecidableEq V] :
    (chromaticDPSystem (V := V)).init = Finsupp.single ∅ 1 := rfl
@[simp] theorem chromaticDPSystem_addVertex {V : Type*} [DecidableEq V] (v : V) :
    (chromaticDPSystem (V := V)).addVertex v = chromaticAddVertex v := rfl
@[simp] theorem chromaticDPSystem_delVertex {V : Type*} [DecidableEq V] (v : V) :
    (chromaticDPSystem (V := V)).delVertex v = chromaticDelVertex v := rfl
@[simp] theorem chromaticDPSystem_addEdge {V : Type*} [DecidableEq V] (e : Sym2 V) :
    (chromaticDPSystem (V := V)).addEdge e = chromaticAddEdge e := rfl

end Table5System

section DPCorrectness

private def IsProperSeen {V : Type*} (st : CompTrace V) {k : ℕ} (c : st.seenVerts → Fin k) :
    Prop :=
  ∀ e ∈ st.seenEdges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
    ∀ (hu : u ∈ st.seenVerts) (hv : v ∈ st.seenVerts), c ⟨u, hu⟩ ≠ c ⟨v, hv⟩
private def activeFiber {V : Type*} [DecidableEq V] (st : CompTrace V)
    (hact : st.activeBag ⊆ st.seenVerts) {k : ℕ} (c : st.seenVerts → Fin k)
    (u : st.activeBag) : Finset V :=
  (st.activeBag.attach.filter fun w ↦ c ⟨u.1, hact u.2⟩ = c ⟨w.1, hact w.2⟩).image Subtype.val
private def inducedActivePart {V : Type*} [DecidableEq V] (st : CompTrace V)
    (hact : st.activeBag ⊆ st.seenVerts) {k : ℕ} (c : st.seenVerts → Fin k) :
    Finset (Finset V) :=
  st.activeBag.attach.image (activeFiber st hact c)
private lemma mem_activeFiber_iff {V : Type*} [DecidableEq V] (st : CompTrace V)
    (hact : st.activeBag ⊆ st.seenVerts) {k : ℕ} (c : st.seenVerts → Fin k)
    (u : st.activeBag) (w : V) : w ∈ activeFiber st hact c u ↔
      ∃ hw : w ∈ st.activeBag, c ⟨u.1, hact u.2⟩ = c ⟨w, hact hw⟩ := by
  simp only [activeFiber, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
  exact ⟨fun ⟨x, hcol, hx⟩ ↦ hx ▸ ⟨x.2, hcol⟩, fun ⟨hw, hcol⟩ ↦ ⟨⟨w, hw⟩, hcol, rfl⟩⟩
private lemma self_mem_activeFiber {V : Type*} [DecidableEq V] (st : CompTrace V)
    (hact : st.activeBag ⊆ st.seenVerts) {k : ℕ} (c : st.seenVerts → Fin k)
    (u : st.activeBag) : u.1 ∈ activeFiber st hact c u :=
  (mem_activeFiber_iff st hact c u u.1).mpr ⟨u.2, rfl⟩
private lemma activeFiber_eq_iff {V : Type*} [DecidableEq V] (st : CompTrace V)
    (hact : st.activeBag ⊆ st.seenVerts) {k : ℕ} (c : st.seenVerts → Fin k)
    (u₁ u₂ : st.activeBag) : activeFiber st hact c u₁ = activeFiber st hact c u₂ ↔
      c ⟨u₁.1, hact u₁.2⟩ = c ⟨u₂.1, hact u₂.2⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext w; simp only [mem_activeFiber_iff, h]⟩
  exact ((mem_activeFiber_iff st hact c u₂ u₁.1).mp (h ▸ self_mem_activeFiber st hact c u₁)).2.symm
private lemma inducedActivePart_mem_powerset {V : Type*} [DecidableEq V] (st : CompTrace V)
    (hact : st.activeBag ⊆ st.seenVerts) {k : ℕ} (c : st.seenVerts → Fin k) :
    inducedActivePart st hact c ∈ st.activeBag.powerset.powerset := by
  rw [Finset.mem_powerset]; intro B hB; rcases Finset.mem_image.mp hB with ⟨u, _, rfl⟩
  rw [Finset.mem_powerset]; intro w hw; exact ((mem_activeFiber_iff st hact c u w).mp hw).1
private noncomputable def numColoringsWithPart {V : Type*} [DecidableEq V] (st : CompTrace V)
    (hact : st.activeBag ⊆ st.seenVerts) (y : Finset (Finset V)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : st.seenVerts → Fin k ↦
    IsProperSeen st c ∧ inducedActivePart st hact c = y).card
private lemma numColoringsWithPart_eq_card {V : Type*} [DecidableEq V] (st : CompTrace V)
    (hact : st.activeBag ⊆ st.seenVerts) (y : Finset (Finset V)) (k : ℕ)
    [DecidablePred fun c : st.seenVerts → Fin k ↦
      IsProperSeen st c ∧ inducedActivePart st hact c = y] :
    numColoringsWithPart st hact y k = (Finset.univ.filter fun c : st.seenVerts → Fin k ↦
      IsProperSeen st c ∧ inducedActivePart st hact c = y).card := by
  dsimp only [numColoringsWithPart]; congr 1; ext c; simp
private lemma mem_numColoringsFilter_iff {V : Type*} [DecidableEq V] (st : CompTrace V)
    (hact : st.activeBag ⊆ st.seenVerts) (y : Finset (Finset V)) (k : ℕ)
    [DecidablePred fun c : st.seenVerts → Fin k ↦
      IsProperSeen st c ∧ inducedActivePart st hact c = y]
    (c : st.seenVerts → Fin k) : c ∈ (Finset.univ.filter fun c : st.seenVerts → Fin k ↦
      IsProperSeen st c ∧ inducedActivePart st hact c = y) ↔
      IsProperSeen st c ∧ inducedActivePart st hact c = y := by simp
private lemma numColoringsWithPart_eq_zero_of_not_mem {V : Type*} [DecidableEq V]
    (st : CompTrace V) (hact : st.activeBag ⊆ st.seenVerts) {y : Finset (Finset V)}
    (hy : y ∉ st.activeBag.powerset.powerset) (k : ℕ) :
    numColoringsWithPart st hact y k = 0 := by
  classical
  rw [numColoringsWithPart_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ h ↦ hy (h.2 ▸ inducedActivePart_mem_powerset st hact _)
private lemma inducedActivePart_card_eq_image {V : Type*} [DecidableEq V]
    (st : CompTrace V) (hact : st.activeBag ⊆ st.seenVerts) {k : ℕ} (c : st.seenVerts → Fin k) :
    (inducedActivePart st hact c).card =
      (st.activeBag.attach.image fun u ↦ c ⟨u.1, hact u.2⟩).card := by
  refine Finset.card_bij (s := inducedActivePart st hact c)
    (t := st.activeBag.attach.image fun u ↦ c ⟨u.1, hact u.2⟩)
    (i := fun _ hB ↦ c ⟨(Finset.mem_image.mp hB).choose.1,
      hact (Finset.mem_image.mp hB).choose.2⟩)
    (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun _ hB₁ _ hB₂ heq ↦ by
      rw [← (Finset.mem_image.mp hB₁).choose_spec.2, ← (Finset.mem_image.mp hB₂).choose_spec.2]
      exact (activeFiber_eq_iff st hact c _ _).mpr heq)
    (fun _ ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
      exact ⟨activeFiber st hact c u, Finset.mem_image_of_mem _ (Finset.mem_univ u),
        (activeFiber_eq_iff st hact c _ u).mp (Finset.mem_image.mp
          (Finset.mem_image_of_mem (activeFiber st hact c) (Finset.mem_univ u))).choose_spec.2⟩)
private lemma activeFiber_addVertex_of_ne {V : Type*} [DecidableEq V]
    {st : CompTrace V} {v : V} (hact : st.activeBag ⊆ st.seenVerts) {k : ℕ}
    (c : (stepCompTrace st (.addVertex v)).seenVerts → Fin k) (c₀ : st.seenVerts → Fin k)
    (hc₀ : ∀ u : st.seenVerts, c₀ u = c ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
    (u : st.activeBag) (hne : c₀ ⟨u.1, hact u.2⟩ ≠ c ⟨v, Finset.mem_insert_self v st.seenVerts⟩) :
    activeFiber (stepCompTrace st (.addVertex v)) (Finset.insert_subset_insert v hact) c
      ⟨u.1, Finset.mem_insert_of_mem u.2⟩ = activeFiber st hact c₀ u := by
  ext w; rw [mem_activeFiber_iff (stepCompTrace st (.addVertex v))
    (Finset.insert_subset_insert v hact) c ⟨u.1, Finset.mem_insert_of_mem u.2⟩ w,
    mem_activeFiber_iff st hact c₀ u w]
  simp only [stepCompTrace_addVertex]
  refine ⟨fun ⟨hw, hcol⟩ ↦ ?_, fun ⟨hwA, hcol⟩ ↦ ⟨Finset.mem_insert_of_mem hwA,
    (hc₀ ⟨u.1, hact u.2⟩).symm.trans (hcol.trans (hc₀ ⟨w, hact hwA⟩))⟩⟩
  rcases Finset.mem_insert.mp hw with rfl | hwA
  exacts [absurd ((hc₀ ⟨u.1, hact u.2⟩).trans hcol) hne,
    ⟨hwA, (hc₀ ⟨u.1, hact u.2⟩).trans (hcol.trans (hc₀ ⟨w, hact hwA⟩).symm)⟩]
private lemma inducedActivePart_addVertex_of_notMem {V : Type*} [DecidableEq V]
    {st : CompTrace V} {v : V} (hact : st.activeBag ⊆ st.seenVerts) {k : ℕ}
    (c : (stepCompTrace st (.addVertex v)).seenVerts → Fin k) (c₀ : st.seenVerts → Fin k)
    (hc₀ : ∀ u : st.seenVerts, c₀ u = c ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
    (ha : c ⟨v, Finset.mem_insert_self v st.seenVerts⟩ ∉
      st.activeBag.attach.image fun u ↦ c₀ ⟨u.1, hact u.2⟩) :
    inducedActivePart (stepCompTrace st (.addVertex v))
        (Finset.insert_subset_insert v hact) c = insert {v} (inducedActivePart st hact c₀) := by
  have hno : ∀ (u : V) (hu : u ∈ st.activeBag),
      c₀ ⟨u, hact hu⟩ ≠ c ⟨v, Finset.mem_insert_self v st.seenVerts⟩ := fun u hu heq ↦
    ha (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, heq⟩)
  have hfib_v : activeFiber (stepCompTrace st (.addVertex v)) (Finset.insert_subset_insert v hact)
      c ⟨v, Finset.mem_insert_self v st.activeBag⟩ = {v} := by
    ext w; rw [mem_activeFiber_iff (stepCompTrace st (.addVertex v))
      (Finset.insert_subset_insert v hact) c ⟨v, Finset.mem_insert_self v st.activeBag⟩ w]
    simp only [stepCompTrace_addVertex, Finset.mem_singleton]
    exact ⟨fun ⟨hw, hcol⟩ ↦ (Finset.mem_insert.mp hw).resolve_right
        fun hwA ↦ hno w hwA ((hc₀ _).trans hcol.symm),
      fun hw_eq ↦ by subst hw_eq; exact ⟨Finset.mem_insert_self w st.activeBag, rfl⟩⟩
  ext B; simp only [inducedActivePart, stepCompTrace_addVertex, Finset.mem_image,
    Finset.mem_attach, true_and, Finset.mem_insert]
  refine ⟨fun ⟨⟨u, hu⟩, hB⟩ ↦ ?_, fun hB ↦ ?_⟩
  · rcases Finset.mem_insert.mp hu with rfl | huA
    exacts [Or.inl (hB ▸ hfib_v),
      Or.inr ⟨⟨u, huA⟩, hB ▸ (activeFiber_addVertex_of_ne hact c c₀ hc₀ ⟨u, huA⟩ (hno u huA)).symm⟩]
  · rcases hB with rfl | ⟨u, rfl⟩
    exacts [⟨⟨v, Finset.mem_insert_self v st.activeBag⟩, hfib_v⟩,
      ⟨⟨u.1, Finset.mem_insert_of_mem u.2⟩,
        activeFiber_addVertex_of_ne hact c c₀ hc₀ u (hno u.1 u.2)⟩]
private lemma inducedActivePart_addVertex_of_mem {V : Type*} [DecidableEq V]
    {st : CompTrace V} {v : V} (hact : st.activeBag ⊆ st.seenVerts) {k : ℕ}
    (c : (stepCompTrace st (.addVertex v)).seenVerts → Fin k) (c₀ : st.seenVerts → Fin k)
    (hc₀ : ∀ u : st.seenVerts, c₀ u = c ⟨u.1, Finset.mem_insert_of_mem u.2⟩) {u₀ : st.activeBag}
    (hu₀ : c₀ ⟨u₀.1, hact u₀.2⟩ = c ⟨v, Finset.mem_insert_self v st.seenVerts⟩) :
    inducedActivePart (stepCompTrace st (.addVertex v))
        (Finset.insert_subset_insert v hact) c =
      insert (insert v (activeFiber st hact c₀ u₀))
        ((inducedActivePart st hact c₀).erase (activeFiber st hact c₀ u₀)) := by
  have hfib_v : activeFiber (stepCompTrace st (.addVertex v)) (Finset.insert_subset_insert v hact)
      c ⟨v, Finset.mem_insert_self v st.activeBag⟩ = insert v (activeFiber st hact c₀ u₀) := by
    ext w; rw [mem_activeFiber_iff (stepCompTrace st (.addVertex v))
      (Finset.insert_subset_insert v hact) c ⟨v, Finset.mem_insert_self v st.activeBag⟩ w,
      Finset.mem_insert, mem_activeFiber_iff st hact c₀ u₀ w]
    simp only [stepCompTrace_addVertex]; refine ⟨?_, ?_⟩
    · rintro ⟨hw, hcol⟩; rcases Finset.mem_insert.mp hw with rfl | hwA
      exacts [Or.inl rfl, Or.inr ⟨hwA, by rw [hu₀, hc₀]; exact hcol⟩]
    · rintro (rfl | ⟨hwA, hcol⟩)
      exacts [⟨Finset.mem_insert_self _ _, rfl⟩,
        ⟨Finset.mem_insert_of_mem hwA, hu₀.symm.trans (hcol.trans (hc₀ ⟨w, hact hwA⟩))⟩]
  ext B; simp only [inducedActivePart, Finset.mem_image, Finset.mem_attach, true_and,
    Finset.mem_insert, Finset.mem_erase]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, hu⟩, rfl⟩; rcases Finset.mem_insert.mp hu with rfl | huA
    · exact Or.inl hfib_v
    · by_cases hcol_u : c₀ ⟨u, hact huA⟩ = c ⟨v, Finset.mem_insert_self v st.seenVerts⟩
      · exact Or.inl (((activeFiber_eq_iff (stepCompTrace st (.addVertex v))
          (Finset.insert_subset_insert v hact) c ⟨u, Finset.mem_insert_of_mem huA⟩
          ⟨v, Finset.mem_insert_self v st.activeBag⟩).mpr
            ((hc₀ ⟨u, hact huA⟩).symm.trans hcol_u)).trans hfib_v)
      · refine Or.inr ⟨fun heq ↦ ?_, ⟨u, huA⟩,
          (activeFiber_addVertex_of_ne hact c c₀ hc₀ ⟨u, huA⟩ hcol_u).symm⟩
        rw [activeFiber_addVertex_of_ne hact c c₀ hc₀ ⟨u, huA⟩ hcol_u] at heq
        exact hcol_u (((activeFiber_eq_iff st hact c₀ ⟨u, huA⟩ u₀).mp heq).trans hu₀)
  · rintro (rfl | ⟨hne, u, rfl⟩)
    exacts [⟨⟨v, Finset.mem_insert_self v st.activeBag⟩, hfib_v⟩,
      ⟨⟨u.1, Finset.mem_insert_of_mem u.2⟩, activeFiber_addVertex_of_ne hact c c₀ hc₀ u
        (fun h ↦ hne ((activeFiber_eq_iff st hact c₀ u u₀).mpr (h.trans hu₀.symm)))⟩]
private lemma eval_mergePairs_chromaticAddVertex {V : Type*} [DecidableEq V] (v : V)
    (y y' : Finset (Finset V)) (p : Polynomial ℤ) (k : ℕ) :
    ((mergePairs (chromaticAddVertex v y p)) y').eval (k : ℤ) =
      ((if insert {v} y = y' then (k : ℤ) - (y.card : ℤ) else 0) +
        ∑ B ∈ y, (if insert (insert v B) (y.erase B) = y' then (1 : ℤ) else 0)) *
        p.eval (k : ℤ) := by
  rw [chromaticAddVertex_apply, mergePairs_cons, Finsupp.add_apply, Finsupp.single_apply,
    Polynomial.eval_add, add_mul]; congr 1
  · split_ifs <;> simp
  · rw [show ∀ l : List (Finset V),
        ((mergePairs (l.map fun B ↦ (insert (insert v B) (y.erase B), p))) y').eval (k : ℤ) =
          (l.map fun B ↦ if insert (insert v B) (y.erase B) = y' then (1 : ℤ) else 0).sum *
            p.eval (k : ℤ) from fun l ↦ by
      induction l with | nil => simp | cons B bs ih =>
        rw [List.map_cons, mergePairs_cons, Finsupp.add_apply, Finsupp.single_apply,
          Polynomial.eval_add, List.map_cons, List.sum_cons, add_mul, ih]; congr 1
        split_ifs <;> simp,
      show (y.toList.map fun B ↦ if insert (insert v B) (y.erase B) = y' then (1 : ℤ) else
        0).sum = ∑ B ∈ y, if insert (insert v B) (y.erase B) = y' then (1 : ℤ) else 0 from by
      induction y using Finset.cons_induction_on <;> simp]
private lemma chrom_invariant_addVertex {V : Type*} [DecidableEq V]
    {st : CompTrace V} {v : V} (hact : st.activeBag ⊆ st.seenVerts) (hv : v ∉ st.seenVerts)
    (hedges : ∀ e ∈ st.seenEdges, ∀ u ∈ e, u ∈ st.seenVerts)
    (Z : Finset (Finset V) →₀ Polynomial ℤ) (hsupp : Z.support ⊆ st.activeBag.powerset.powerset)
    (hval : ∀ y (k : ℕ), (Z y).eval (k : ℤ) = (numColoringsWithPart st hact y k : ℤ))
    (y' : Finset (Finset V)) (k : ℕ) : ((stepDPTable (chromaticAddVertex v) Z) y').eval (k : ℤ) =
      (numColoringsWithPart (stepCompTrace st (.addVertex v))
        (Finset.insert_subset_insert v hact) y' k : ℤ) := by
  classical
  rw [stepDPTable_apply, Finsupp.sum_of_support_subset _ hsupp _ (fun y _ ↦ by
    rw [chromaticAddVertex_apply]; simp [mergePairs_map_zero]),
    ← Polynomial.coe_evalRingHom, map_sum]; simp only [Polynomial.coe_evalRingHom]
  let st' := stepCompTrace st (.addVertex v)
  let hact' : st'.activeBag ⊆ st'.seenVerts := Finset.insert_subset_insert v hact
  let splitEquiv : (st'.seenVerts → Fin k) ≃ (st.seenVerts → Fin k) × Fin k :=
    { toFun := fun c ↦
        (fun u ↦ c ⟨u.1, Finset.mem_insert_of_mem u.2⟩, c ⟨v, Finset.mem_insert_self v _⟩)
      invFun := fun p u ↦
        if hu : u.1 = v then p.2 else p.1 ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩
      left_inv := fun c ↦ by ext ⟨u, hu⟩; by_cases huv : u = v <;> simp [huv]
      right_inv := fun ⟨c₀, a⟩ ↦ by
        ext ⟨u, hu⟩
        · simp [show u ≠ v from fun h ↦ hv (h ▸ hu)]
        · simp }
  have hprop_iff : ∀ c : st'.seenVerts → Fin k,
      IsProperSeen st' c ↔ IsProperSeen st (splitEquiv c).1 := fun c ↦
    ⟨fun h e he u hu w hw huw hus hws ↦
      h e he u hu w hw huw (Finset.mem_insert_of_mem hus) (Finset.mem_insert_of_mem hws),
     fun h e he u hu w hw huw _ _ ↦ h e he u hu w hw huw (hedges e he u hu) (hedges e he w hw)⟩
  have hper_y : ∀ y ∈ st.activeBag.powerset.powerset,
      ((mergePairs (chromaticAddVertex v y (Z y))) y').eval (k : ℤ) =
        ((Finset.univ.filter fun p : (st.seenVerts → Fin k) × Fin k ↦
          IsProperSeen st p.1 ∧ inducedActivePart st hact p.1 = y ∧
          inducedActivePart st' hact' (splitEquiv.symm p) = y').card : ℤ) := by
    intro y _
    let S0 : Finset (st.seenVerts → Fin k) :=
      Finset.univ.filter fun c₀ ↦ IsProperSeen st c₀ ∧ inducedActivePart st hact c₀ = y
    have hfib : (Finset.univ.filter fun p : (st.seenVerts → Fin k) × Fin k ↦
        IsProperSeen st p.1 ∧ inducedActivePart st hact p.1 = y ∧
        inducedActivePart st' hact' (splitEquiv.symm p) = y').card =
        ∑ c₀ ∈ S0, (Finset.univ.filter fun a : Fin k ↦
          inducedActivePart st' hact' (splitEquiv.symm (c₀, a)) = y').card := by
      rw [show (Finset.univ.filter fun p : (st.seenVerts → Fin k) × Fin k ↦
            IsProperSeen st p.1 ∧ inducedActivePart st hact p.1 = y ∧
            inducedActivePart st' hact' (splitEquiv.symm p) = y') =
          S0.biUnion fun c₀ ↦ (Finset.univ.filter fun a : Fin k ↦
            inducedActivePart st' hact' (splitEquiv.symm (c₀, a)) = y').image (c₀, ·) by
          ext ⟨c₀, a⟩; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨c₀, ⟨h1, h2⟩, a, h3, rfl, rfl⟩,
            fun ⟨_, ⟨h1, h2⟩, _, h3, e1, e2⟩ ↦ e1 ▸ e2 ▸ ⟨h1, h2, h3⟩⟩,
        Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun _ _ ↦
          Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
      · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩; exact hne (congrArg Prod.fst heq).symm
    have hper_c₀ : ∀ c₀ ∈ S0, ((Finset.univ.filter fun a : Fin k ↦
          inducedActivePart st' hact' (splitEquiv.symm (c₀, a)) = y').card : ℤ) =
          (if insert {v} y = y' then (k : ℤ) - (y.card : ℤ) else 0) +
            ∑ B ∈ y, (if insert (insert v B) (y.erase B) = y' then (1 : ℤ) else 0) := by
      intro c₀ hc₀; have hy_c₀ : inducedActivePart st hact c₀ = y := (Finset.mem_filter.mp hc₀).2.2
      let img₀ := st.activeBag.attach.image fun u ↦ c₀ ⟨u.1, hact u.2⟩
      have himg₀_card : img₀.card = y.card := by rw [← hy_c₀, inducedActivePart_card_eq_image]
      have hy_card_le : y.card ≤ k :=
        himg₀_card ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      have hc₀_rest : ∀ (a : Fin k) (u : st.seenVerts),
          c₀ u = (splitEquiv.symm (c₀, a)) ⟨u.1, Finset.mem_insert_of_mem u.2⟩ := fun _ u ↦ by
        simp [splitEquiv, show u.1 ≠ v from fun h ↦ hv (h ▸ u.2)]
      have hsplit_a : (Finset.univ.filter fun a : Fin k ↦
            inducedActivePart st' hact' (splitEquiv.symm (c₀, a)) = y').card =
            (Finset.univ.filter fun a : Fin k ↦
              a ∉ img₀ ∧ inducedActivePart st' hact' (splitEquiv.symm (c₀, a)) = y').card +
            (Finset.univ.filter fun a : Fin k ↦
              a ∈ img₀ ∧ inducedActivePart st' hact' (splitEquiv.symm (c₀, a)) = y').card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
          (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1)]
        congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        tauto
      have hpart1 : ((Finset.univ.filter fun a : Fin k ↦
            a ∉ img₀ ∧ inducedActivePart st' hact' (splitEquiv.symm (c₀, a)) = y').card : ℤ) =
            if insert {v} y = y' then (k : ℤ) - (y.card : ℤ) else 0 := by
        have heq_part : ∀ a : Fin k, a ∉ img₀ →
            inducedActivePart st' hact' (splitEquiv.symm (c₀, a)) = insert {v} y := fun a ha ↦ by
          rw [← hy_c₀]; exact inducedActivePart_addVertex_of_notMem hact _ c₀ (hc₀_rest a)
            (fun h ↦ ha (by
              have hv_eq : (splitEquiv.symm (c₀, a)) ⟨v, Finset.mem_insert_self v _⟩ = a := by
                simp [splitEquiv]
              rwa [hv_eq] at h))
        split_ifs with hins
        · rw [show (Finset.univ.filter fun a : Fin k ↦
              a ∉ img₀ ∧ inducedActivePart st' hact' (splitEquiv.symm (c₀, a)) = y') =
              Finset.univ \ img₀ by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, (heq_part a ha).trans hins⟩⟩,
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, himg₀_card, Nat.cast_sub hy_card_le]
        · rw [show (Finset.univ.filter fun a : Fin k ↦
              a ∉ img₀ ∧ inducedActivePart st' hact' (splitEquiv.symm (c₀, a)) = y') = ∅ by
            rw [Finset.filter_eq_empty_iff]
            exact fun a _ ⟨ha, heq⟩ ↦ hins ((heq_part a ha).symm.trans heq)]; simp
      have hpart2 : ((Finset.univ.filter fun a : Fin k ↦
            a ∈ img₀ ∧ inducedActivePart st' hact' (splitEquiv.symm (c₀, a)) = y').card : ℤ) =
            ∑ B ∈ y, (if insert (insert v B) (y.erase B) = y' then (1 : ℤ) else 0) := by
        rw [Finset.sum_boole]; congr 1
        refine Finset.card_bij (i := fun a ha ↦ activeFiber st hact c₀
          (Finset.mem_image.mp (Finset.mem_filter.mp ha).2.1).choose) ?_ ?_ ?_
        · intro a ha; rcases Finset.mem_filter.mp ha with ⟨_, ha_img, ha_eq⟩
          have hpart_a := @inducedActivePart_addVertex_of_mem V _ st v hact k
            (splitEquiv.symm (c₀, a)) c₀ (hc₀_rest a) (Finset.mem_image.mp ha_img).choose
            (by simpa [splitEquiv] using (Finset.mem_image.mp ha_img).choose_spec.2)
          rw [hy_c₀] at hpart_a
          exact Finset.mem_filter.mpr ⟨hy_c₀ ▸ Finset.mem_image.mpr
            ⟨_, Finset.mem_attach _ _, rfl⟩, hpart_a.symm.trans ha_eq⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          exact (Finset.mem_image.mp (Finset.mem_filter.mp ha₁).2.1).choose_spec.2.symm.trans
            (((activeFiber_eq_iff st hact c₀ _ _).mp heq).trans
              (Finset.mem_image.mp (Finset.mem_filter.mp ha₂).2.1).choose_spec.2)
        · intro B hB; rcases Finset.mem_image.mp (hy_c₀.symm ▸ (Finset.mem_filter.mp hB).1) with
            ⟨u₁, _, rfl⟩
          have ha_img : c₀ ⟨u₁.1, hact u₁.2⟩ ∈ img₀ :=
            Finset.mem_image.mpr ⟨u₁, Finset.mem_attach _ _, rfl⟩
          have hpart_a := @inducedActivePart_addVertex_of_mem V _ st v hact k
            (splitEquiv.symm (c₀, c₀ ⟨u₁.1, hact u₁.2⟩)) c₀ (hc₀_rest _) u₁ (by simp [splitEquiv])
          rw [hy_c₀] at hpart_a
          exact ⟨c₀ ⟨u₁.1, hact u₁.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_img,
            hpart_a.trans (Finset.mem_filter.mp hB).2⟩, (activeFiber_eq_iff st hact c₀ _ u₁).mpr
              (Finset.mem_image.mp ha_img).choose_spec.2⟩
      rw [hsplit_a, Nat.cast_add, hpart1, hpart2]
    rw [hfib, Nat.cast_sum, Finset.sum_congr rfl hper_c₀, Finset.sum_add_distrib,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_add,
      show (S0.card : ℤ) = (Z y).eval (k : ℤ) from by rw [hval y k, numColoringsWithPart_eq_card],
      eval_mergePairs_chromaticAddVertex, mul_comm]
  rw [Finset.sum_congr rfl hper_y, ← Nat.cast_sum]; congr 1; rw [← Finset.card_biUnion]
  · rw [numColoringsWithPart_eq_card (stepCompTrace st (.addVertex v))
      (Finset.insert_subset_insert v hact)]
    refine Finset.card_bij (fun p _ ↦ splitEquiv.symm p) (fun p hp ↦ ?_)
      (fun _ _ _ _ heq ↦ splitEquiv.symm.injective heq) (fun c hc ↦ ?_)
    · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨_, _, h1, _, h3⟩; refine ⟨?_, h3⟩; rw [hprop_iff]; simpa using h1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨splitEquiv c, ?_, splitEquiv.symm_apply_apply c⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpart' : inducedActivePart st' hact' (splitEquiv.symm (splitEquiv c)) = y' := by
        rw [splitEquiv.symm_apply_apply]; exact hc.2
      exact ⟨inducedActivePart st hact (splitEquiv c).1, inducedActivePart_mem_powerset st hact _,
        (hprop_iff c).mp hc.1, rfl, hpart'⟩
  · intro y₁ _ y₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.2.1.symm.trans (Finset.mem_filter.mp hp₂).2.2.1)
private lemma inducedActivePart_delVertex {V : Type*} [DecidableEq V]
    {st : CompTrace V} {v : V} (hact : st.activeBag ⊆ st.seenVerts) {k : ℕ}
    (c : st.seenVerts → Fin k) : inducedActivePart (stepCompTrace st (.delVertex v))
      ((Finset.erase_subset v st.activeBag).trans hact) c =
      ((inducedActivePart st hact c).image fun B ↦ B.erase v).filter Finset.Nonempty := by
  have hfib_erase : ∀ u : (stepCompTrace st (.delVertex v)).activeBag,
      activeFiber (stepCompTrace st (.delVertex v))
        ((Finset.erase_subset v st.activeBag).trans hact) c u =
        (activeFiber st hact c ⟨u.1, Finset.mem_of_mem_erase u.2⟩).erase v := fun u ↦ by
    ext w; rw [mem_activeFiber_iff (stepCompTrace st (.delVertex v))
      ((Finset.erase_subset v st.activeBag).trans hact) c u w,
      Finset.mem_erase, mem_activeFiber_iff st hact c ⟨u.1, Finset.mem_of_mem_erase u.2⟩ w]
    simp only [stepCompTrace_delVertex]
    exact ⟨fun ⟨hw, hcol⟩ ↦ ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_erase.mp hw).2, hcol⟩,
      fun ⟨hwv, hwA, hcol⟩ ↦ ⟨Finset.mem_erase.mpr ⟨hwv, hwA⟩, hcol⟩⟩
  ext B; rw [Finset.mem_filter]
  simp only [inducedActivePart, Finset.mem_image, Finset.mem_attach, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    refine ⟨⟨activeFiber st hact c ⟨u.1, Finset.mem_of_mem_erase u.2⟩, ⟨_, rfl⟩,
      (hfib_erase u).symm⟩, ⟨u.1, self_mem_activeFiber (stepCompTrace st (.delVertex v))
        ((Finset.erase_subset v st.activeBag).trans hact) c u⟩⟩
  · rintro ⟨⟨_, ⟨u, rfl⟩, rfl⟩, ⟨w, hw⟩⟩
    rcases Finset.mem_erase.mp hw with ⟨hwv, hw_fib⟩
    rcases (mem_activeFiber_iff st hact c u w).mp hw_fib with ⟨hwA, hcol⟩
    refine ⟨⟨w, Finset.mem_erase.mpr ⟨hwv, hwA⟩⟩, ?_⟩
    rw [hfib_erase]; congr 1; exact ((activeFiber_eq_iff st hact c u ⟨w, hwA⟩).mpr hcol).symm
private lemma chrom_invariant_delVertex {V : Type*} [DecidableEq V]
    {st : CompTrace V} {v : V} (hact : st.activeBag ⊆ st.seenVerts)
    (Z : Finset (Finset V) →₀ Polynomial ℤ) (hsupp : Z.support ⊆ st.activeBag.powerset.powerset)
    (hval : ∀ y (k : ℕ), (Z y).eval (k : ℤ) = (numColoringsWithPart st hact y k : ℤ))
    (y' : Finset (Finset V)) (k : ℕ) : ((stepDPTable (chromaticDelVertex v) Z) y').eval (k : ℤ) =
      (numColoringsWithPart (stepCompTrace st (.delVertex v))
        ((Finset.erase_subset v st.activeBag).trans hact) y' k : ℤ) := by
  classical
  rw [stepDPTable_apply, Finsupp.sum_of_support_subset _ hsupp _ (fun y _ ↦ by simp),
    ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, chromaticDelVertex_apply, mergePairs_cons, mergePairs_nil,
    add_zero, Finsupp.single_apply]
  have hterm : ∀ y ∈ st.activeBag.powerset.powerset,
      (if ((y.image fun B ↦ B.erase v).filter Finset.Nonempty) = y' then Z y else 0).eval
        (k : ℤ) = ((Finset.univ.filter fun c : st.seenVerts → Fin k ↦
          IsProperSeen st c ∧ inducedActivePart st hact c = y ∧
          ((y.image fun B ↦ B.erase v).filter Finset.Nonempty) = y').card : ℤ) := by
    intro y _; split_ifs with hmatch
    · rw [hval y k, numColoringsWithPart_eq_card st hact]; congr 2; ext c; simp [hmatch]
    · simp [hmatch]
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]; congr 1; rw [← Finset.card_biUnion]
  · rw [numColoringsWithPart_eq_card (stepCompTrace st (.delVertex v))
      ((Finset.erase_subset v st.activeBag).trans hact)]
    congr 1; ext c; rw [Finset.mem_biUnion]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, h1, rfl, h3⟩
      refine (mem_numColoringsFilter_iff (stepCompTrace st (.delVertex v))
        ((Finset.erase_subset v st.activeBag).trans hact) y' k c).mpr ⟨h1, ?_⟩
      rw [inducedActivePart_delVertex hact c]; exact h3
    · intro hc
      obtain ⟨h1, h2⟩ := (mem_numColoringsFilter_iff (stepCompTrace st (.delVertex v))
        ((Finset.erase_subset v st.activeBag).trans hact) y' k c).mp hc
      refine ⟨inducedActivePart st hact c, inducedActivePart_mem_powerset st hact c, h1, rfl, ?_⟩
      rw [← inducedActivePart_delVertex hact c]; exact h2
  · intro y₁ _ y₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro c hc₁ hc₂
    exact hne ((Finset.mem_filter.mp hc₁).2.2.1.symm.trans (Finset.mem_filter.mp hc₂).2.2.1)
private lemma chrom_invariant_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {st : CompTrace V} {e : Sym2 V}
    (hact : st.activeBag ⊆ st.seenVerts)
    (heG : e ∈ G.edgeFinset) (he_act : ∀ u ∈ e, u ∈ st.activeBag)
    (Z : Finset (Finset V) →₀ Polynomial ℤ) (hsupp : Z.support ⊆ st.activeBag.powerset.powerset)
    (hval : ∀ y (k : ℕ), (Z y).eval (k : ℤ) = (numColoringsWithPart st hact y k : ℤ))
    (y' : Finset (Finset V)) (k : ℕ) : ((stepDPTable (chromaticAddEdge e) Z) y').eval (k : ℤ) =
      (numColoringsWithPart (stepCompTrace st (.addEdge e)) hact y' k : ℤ) := by
  classical
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := G.ne_of_adj (G.mem_edgeFinset.mp heG)
    have ha : a ∈ st.activeBag := he_act a (Sym2.mem_mk_left a b)
    have hb : b ∈ st.activeBag := he_act b (Sym2.mem_mk_right a b)
    have hprop_iff : ∀ c : st.seenVerts → Fin k,
        IsProperSeen (stepCompTrace st (.addEdge s(a, b))) c ↔
          IsProperSeen st c ∧ c ⟨a, hact ha⟩ ≠ c ⟨b, hact hb⟩ := fun c ↦ by
      refine ⟨fun h ↦ ⟨fun e' he' ↦ h e' (Finset.mem_insert_of_mem he'),
        h s(a, b) (Finset.mem_insert_self _ _) a (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b)
          hab (hact ha) (hact hb)⟩, fun ⟨h1, h2⟩ e' he' u hu w hw huw hus hws ↦ ?_⟩
      rcases Finset.mem_insert.mp he' with rfl | he''
      · rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hw with rfl | rfl
        exacts [absurd rfl huw, h2, h2.symm, absurd rfl huw]
      · exact h1 e' he'' u hu w hw huw hus hws
    have hblock_iff : ∀ c : st.seenVerts → Fin k,
        (∃ B ∈ inducedActivePart st hact c, ∀ u ∈ s(a, b), u ∈ B) ↔
          c ⟨a, hact ha⟩ = c ⟨b, hact hb⟩ := fun c ↦ by
      refine ⟨fun ⟨B, hB, hall⟩ ↦ ?_, fun hcol ↦ ⟨activeFiber st hact c ⟨a, ha⟩,
        Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, fun u hu ↦ ?_⟩⟩
      · rcases Finset.mem_image.mp hB with ⟨u, _, rfl⟩
        exact ((mem_activeFiber_iff st hact c u a).mp (hall a (Sym2.mem_mk_left a b))).2.symm.trans
          ((mem_activeFiber_iff st hact c u b).mp (hall b (Sym2.mem_mk_right a b))).2
      · rcases Sym2.mem_iff.mp hu with hu_eq | hu_eq
        · rw [hu_eq]; exact self_mem_activeFiber st hact c ⟨a, ha⟩
        · rw [hu_eq]; exact (mem_activeFiber_iff st hact c ⟨a, ha⟩ b).mpr ⟨hb, hcol⟩
    rw [stepDPTable_apply, Finsupp.sum_of_support_subset _ hsupp _ (fun y _ ↦ by
      rw [chromaticAddEdge_eq_ite]; split_ifs <;> simp), ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    by_cases hy' : y' ∈ st.activeBag.powerset.powerset
    · rw [Finset.sum_eq_single y']
      · rw [chromaticAddEdge_eq_ite]; split_ifs with hblock
        · simp only [mergePairs_nil, Finsupp.coe_zero, Pi.zero_apply, Polynomial.eval_zero]; symm
          rw [Nat.cast_eq_zero, numColoringsWithPart_eq_card (stepCompTrace st (.addEdge s(a, b)))
            hact, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun c _ ⟨hp, hpart⟩ ↦ ((hprop_iff c).mp hp).2
            ((hblock_iff c).mp (hpart.symm ▸ hblock))
        · simp only [mergePairs_cons, mergePairs_nil, add_zero, Finsupp.single_eq_same]
          rw [hval y' k, numColoringsWithPart_eq_card st hact,
            numColoringsWithPart_eq_card (stepCompTrace st (.addEdge s(a, b))) hact]
          congr 2; ext c; refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
          · obtain ⟨hp, hpart⟩ := (mem_numColoringsFilter_iff st hact y' k c).mp hc
            refine (mem_numColoringsFilter_iff (stepCompTrace st (.addEdge s(a, b)))
              hact y' k c).mpr ⟨(hprop_iff c).mpr ⟨hp, fun hcol ↦
                hblock (hpart ▸ (hblock_iff c).mpr hcol)⟩, hpart⟩
          · obtain ⟨hp, hpart⟩ := (mem_numColoringsFilter_iff
              (stepCompTrace st (.addEdge s(a, b))) hact y' k c).mp hc
            exact (mem_numColoringsFilter_iff st hact y' k c).mpr ⟨((hprop_iff c).mp hp).1, hpart⟩
      · intro y _ hne; rw [chromaticAddEdge_eq_ite]; split_ifs <;> simp [hne]
      · exact fun h ↦ absurd hy' h
    · rw [show (∑ y ∈ st.activeBag.powerset.powerset,
          ((mergePairs (chromaticAddEdge s(a, b) y (Z y))) y').eval (k : ℤ)) = 0 from
        Finset.sum_eq_zero fun y hy ↦ by
          have hne : y ≠ y' := fun h ↦ hy' (h ▸ hy)
          rw [chromaticAddEdge_eq_ite]; split_ifs <;> simp [hne],
        numColoringsWithPart_eq_zero_of_not_mem (stepCompTrace st (.addEdge s(a, b))) hact hy' k,
        Nat.cast_zero]
private noncomputable def chromStep {V : Type*} [DecidableEq V]
    (Z : Finset (Finset V) →₀ Polynomial ℤ) (tok : CompToken V) :
    Finset (Finset V) →₀ Polynomial ℤ := match tok with
  | .addVertex v => stepDPTable (chromaticDPSystem.addVertex v) Z
  | .delVertex v => stepDPTable (chromaticDPSystem.delVertex v) Z
  | .addEdge e => stepDPTable (chromaticDPSystem.addEdge e) Z
private lemma runCompDP_chromatic_invariant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ (rem : List (CompToken V)) (st : CompTrace V) (hp : ValidPrefix G st rem)
      (Z : Finset (Finset V) →₀ Polynomial ℤ), Z.support ⊆ st.activeBag.powerset.powerset →
      (∀ y (k : ℕ), (Z y).eval (k : ℤ) = (numColoringsWithPart st hp.active_sub_seen y k : ℤ)) →
      ∃ hp' : ValidPrefix G (rem.foldl stepCompTrace st) [],
        (rem.foldl chromStep Z).support ⊆
          (rem.foldl stepCompTrace st).activeBag.powerset.powerset ∧
        ∀ y (k : ℕ), ((rem.foldl chromStep Z) y).eval (k : ℤ) =
          (numColoringsWithPart (rem.foldl stepCompTrace st) hp'.active_sub_seen y k : ℤ)
  | [], _, hp, _, hsupp, hval => ⟨hp, hsupp, hval⟩
  | tok :: rem, st, hp, Z, hsupp, hval => by
    obtain ⟨hp1, hstep⟩ := hp.step; simp only [List.foldl_cons]; cases tok with
    | addVertex v =>
      dsimp only [chromStep]; rw [chromaticDPSystem_addVertex]
      refine runCompDP_chromatic_invariant rem _ hp1 (stepDPTable (chromaticAddVertex v) Z)
        (stepDPTable_support_subset _ hsupp fun y hy p hp_m ↦ ?_)
        (chrom_invariant_addVertex hp.active_sub_seen hstep hp.edges_sub_seen Z hsupp hval)
      have hy_sub := Finset.mem_powerset.mp hy; rw [chromaticAddVertex_apply] at hp_m
      simp only [List.mem_cons, List.mem_map, Finset.mem_toList] at hp_m
      rcases hp_m with rfl | ⟨B, hB, rfl⟩
      · exact Finset.mem_powerset.mpr (Finset.insert_subset (Finset.mem_powerset.mpr
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _)))
          (hy_sub.trans (Finset.powerset_mono.mpr (Finset.subset_insert v _))))
      · exact Finset.mem_powerset.mpr (Finset.insert_subset (Finset.mem_powerset.mpr
          (Finset.insert_subset (Finset.mem_insert_self v _)
            ((Finset.mem_powerset.mp (hy_sub hB)).trans (Finset.subset_insert v _))))
          ((Finset.erase_subset B y).trans
            (hy_sub.trans (Finset.powerset_mono.mpr (Finset.subset_insert v _)))))
    | delVertex v =>
      dsimp only [chromStep]; rw [chromaticDPSystem_delVertex]
      refine runCompDP_chromatic_invariant rem _ hp1 (stepDPTable (chromaticDelVertex v) Z)
        (stepDPTable_support_subset _ hsupp fun y hy p hp_m ↦ ?_)
        (chrom_invariant_delVertex hp.active_sub_seen Z hsupp hval)
      simp only [chromaticDelVertex_apply, List.mem_singleton] at hp_m
      rw [hp_m, Finset.mem_powerset]; intro C hC
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨B, hB, rfl⟩
      exact Finset.mem_powerset.mpr
        (Finset.erase_subset_erase v (Finset.mem_powerset.mp (Finset.mem_powerset.mp hy hB)))
    | addEdge e =>
      dsimp only [chromStep]; rw [chromaticDPSystem_addEdge]
      refine runCompDP_chromatic_invariant rem _ hp1 (stepDPTable (chromaticAddEdge e) Z)
        (stepDPTable_support_subset _ hsupp fun y hy p hp_m ↦ ?_)
        (chrom_invariant_addEdge hp.active_sub_seen hstep.1 hstep.2.2 Z hsupp hval)
      classical
      rw [chromaticAddEdge_eq_ite] at hp_m
      split_ifs at hp_m
      · simp at hp_m
      · simp only [List.mem_singleton] at hp_m; rw [hp_m]; exact hy

/-- **Section 4.2 DP Correctness**: for every valid composition order `ord` of `G`, executing
`chromaticDPSystem` produces `G.chromaticPolynomial` at the empty final bag `∅`. -/
theorem runCompDP_chromaticDPSystem_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ord : List (CompToken V)}
    (hord : IsCompositionOrder G ord) :
    runCompDP chromaticDPSystem ord ∅ = G.chromaticPolynomial := by
  classical
  have hp0 := hord.validPrefix_init
  have hval0 : ∀ y (m : ℕ), (((chromaticDPSystem (V := V)).init) y).eval (m : ℤ) =
      (numColoringsWithPart ⟨∅, ∅, ∅⟩ hp0.active_sub_seen y m : ℤ) := by
    intro y m; simp only [chromaticDPSystem_init, Finsupp.single_apply]; by_cases hy : y = ∅
    · subst hy; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Polynomial.eval_one,
        numColoringsWithPart_eq_card, show (Finset.univ.filter fun c : (∅ : Finset V) → Fin m ↦
          IsProperSeen ⟨∅, ∅, ∅⟩ c ∧ inducedActivePart ⟨∅, ∅, ∅⟩ hp0.active_sub_seen c = ∅) =
          Finset.univ from by ext c; simp [IsProperSeen, inducedActivePart],
        Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Finset.card_empty, pow_zero,
        Nat.cast_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hy), Polynomial.eval_zero]; symm
      rw [Nat.cast_eq_zero, numColoringsWithPart_eq_card, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      exact fun c _ h ↦ hy (h.2 ▸ by simp [inducedActivePart])
  obtain ⟨hp_end, _, hval_end⟩ := runCompDP_chromatic_invariant ord ⟨∅, ∅, ∅⟩ hp0
    chromaticDPSystem.init (by simp) hval0
  obtain ⟨hseen, hact, hedges⟩ := hp_end.final_eq
  let stF := ord.foldl stepCompTrace ⟨∅, ∅, ∅⟩
  let eV : stF.seenVerts ≃ V :=
    (Equiv.subtypeEquivRight fun v ↦ by simp [stF, hseen]).trans (Equiv.Set.univ V)
  refine SimpleGraph.eq_chromaticPolynomial_of_eval_natCast fun k ↦ ?_
  rw [runCompDP_eq_foldl]; change (ord.foldl chromStep chromaticDPSystem.init ∅).eval (k : ℤ) = _
  rw [hval_end ∅ k, numColoringsWithPart_eq_card]; congr 1
  refine Finset.card_bij (s := Finset.univ.filter fun c : stF.seenVerts → Fin k ↦
      IsProperSeen stF c ∧ inducedActivePart stF hp_end.active_sub_seen c = ∅)
    (t := Finset.univ)
    (i := fun c hc ↦ Coloring.mk (fun v ↦ c (eV.symm v)) fun {u v} hadj heq ↦ by
      have he_mem : s(u, v) ∈ stF.seenEdges := by
        rw [hedges]; exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr hadj)
      exact (Finset.mem_filter.mp hc).2.1 s(u, v) he_mem u (Sym2.mem_mk_left u v)
        v (Sym2.mem_mk_right u v) (G.ne_of_adj hadj) (by simp [stF, hseen])
        (by simp [stF, hseen]) heq)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ by
      ext x; have h1 := congrArg (fun col : G.Coloring (Fin k) ↦ col (eV x)) heq
      dsimp only [Coloring.mk] at h1; exact congrArg Fin.val (by simpa using h1))
    (fun col _ ↦ by
      refine ⟨fun x ↦ col (eV x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        by simp [stF, inducedActivePart, hact]⟩, by ext v; simp [Coloring.mk]⟩
      intro e he u hu v hv huv _ _; rw [hedges] at he; induction e using Sym2.ind with
      | h a b =>
        have hadj : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp (SimpleGraph.mem_edgeFinset.mp he)
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
        exacts [absurd rfl huv, col.valid hadj, col.valid hadj.symm, absurd rfl huv])

end DPCorrectness

section WorkedExampleFig6

/-- **Table 6 (`χ(fig6Graph) = 3`)**: the chromatic number of Figure 6 is `3`. -/
theorem fig6_chromaticNumber : fig6Graph.chromaticNumber = 3 := by
  have hcol : fig6Graph.Colorable 3 := ⟨Coloring.mk ![0, 1, 2, 0, 1, 2] fun {u v} hadj ↦ by
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide⟩
  have hle3 : fig6Graph.chromaticNumber ≤ 3 := hcol.chromaticNumber_le; refine le_antisymm hle3 ?_
  rw [← ENat.natCast_toNat (ne_top_of_le_ne_top (by decide) hle3)]; refine Nat.cast_le.mpr ?_
  obtain ⟨c⟩ := fig6Graph.colorable_chromaticNumber (fig6Graph.colorable_of_fintype)
  have hcard : ({c 0, c 1, c 2} : Finset (Fin fig6Graph.chromaticNumber.toNat)).card = 3 := by
    simp [(c.valid (by decide) : c 0 ≠ c 1), (c.valid (by decide) : c 0 ≠ c 2),
      (c.valid (by decide) : c 1 ≠ c 2)]
  calc 3 = ({c 0, c 1, c 2} : Finset (Fin fig6Graph.chromaticNumber.toNat)).card := hcard.symm
    _ ≤ Fintype.card (Fin fig6Graph.chromaticNumber.toNat) := Finset.card_le_univ _
    _ = fig6Graph.chromaticNumber.toNat := Fintype.card_fin _

private lemma stepDPTable_chromaticAddVertex_single (v : Fin 6) (y : Finset (Finset (Fin 6)))
    (f : Polynomial ℤ) : stepDPTable (chromaticAddVertex v) (Finsupp.single y f) =
      Finsupp.single (insert {v} y) ((Polynomial.X - (y.card : Polynomial ℤ)) * f) +
        mergePairs (y.toList.map fun B ↦ (insert (insert v B) (y.erase B), f)) := by
  rw [stepDPTable_single _ (fun _ ↦ by rw [chromaticAddVertex_apply]; simp [mergePairs_map_zero]),
    chromaticAddVertex_apply, mergePairs_cons]
private lemma stepDPTable_chromaticAddVertex_pair (v : Fin 6) {A B : Finset (Fin 6)} (hAB : A ≠ B)
    (f : Polynomial ℤ) : stepDPTable (chromaticAddVertex v) (Finsupp.single {A, B} f) =
      Finsupp.single {{v}, A, B} ((Polynomial.X - 2) * f) +
        Finsupp.single {insert v A, B} f + Finsupp.single {insert v B, A} f := by
  have hp : ({A, B} : Finset (Finset (Fin 6))).toList.Perm [A, B] :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by simp [hAB])).mpr fun x ↦ by simp
  rw [stepDPTable_chromaticAddVertex_single, mergePairs_perm (hp.map _)]
  simp only [List.map_cons, List.map_nil, mergePairs_cons, mergePairs_nil, add_zero,
    Finset.card_pair hAB, Finset.erase_insert_of_ne hAB, Finset.erase_insert_eq_erase,
    Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hAB), Finset.erase_singleton,
    Nat.cast_ofNat]; abel
private lemma stepDPTable_chromaticDelVertex_single (v : Fin 6) (y : Finset (Finset (Fin 6)))
    (f : Polynomial ℤ) : stepDPTable (chromaticDelVertex v) (Finsupp.single y f) =
      Finsupp.single ((y.image fun B ↦ B.erase v).filter Finset.Nonempty) f := by
  rw [stepDPTable_single _ (fun _ ↦ by simp)]; simp
private lemma stepDPTable_chromaticDelVertex_add (v : Fin 6)
    (Z₁ Z₂ : Finset (Finset (Fin 6)) →₀ Polynomial ℤ) : stepDPTable (chromaticDelVertex v)
      (Z₁ + Z₂) = stepDPTable (chromaticDelVertex v) Z₁ + stepDPTable (chromaticDelVertex v) Z₂ :=
  stepDPTable_add _ (fun _ ↦ by simp) (fun _ _ _ ↦ by
    simp only [chromaticDelVertex_apply, mergePairs_cons, mergePairs_nil, add_zero,
      Finsupp.single_add]) Z₁ Z₂
private lemma stepDPTable_chromaticAddEdge_single (e : Sym2 (Fin 6)) (y : Finset (Finset (Fin 6)))
    (f : Polynomial ℤ) : stepDPTable (chromaticAddEdge e) (Finsupp.single y f) =
      if ∃ B ∈ y, ∀ u ∈ e, u ∈ B then 0 else Finsupp.single y f := by
  classical
  rw [stepDPTable_single _ (fun _ ↦ by rw [chromaticAddEdge_eq_ite]; split_ifs <;> simp),
    chromaticAddEdge_eq_ite]
  split_ifs <;> simp
private lemma stepDPTable_chromaticAddEdge_add (e : Sym2 (Fin 6))
    (Z₁ Z₂ : Finset (Finset (Fin 6)) →₀ Polynomial ℤ) : stepDPTable (chromaticAddEdge e)
      (Z₁ + Z₂) = stepDPTable (chromaticAddEdge e) Z₁ + stepDPTable (chromaticAddEdge e) Z₂ := by
  classical
  exact stepDPTable_add _ (fun _ ↦ by rw [chromaticAddEdge_eq_ite]; split_ifs <;> simp)
    (fun _ _ _ ↦ by simp_rw [chromaticAddEdge_eq_ite]; split_ifs <;> simp [Finsupp.single_add])
    Z₁ Z₂

/-- **Table 6**: trace of `chromaticDPSystem` on `fig6CompOrder` produces
`x⁶ - 7x⁵ + 19x⁴ - 25x³ + 16x² - 4x` at `∅`. -/
theorem fig6_runCompDP_chromatic :
    runCompDP chromaticDPSystem fig6CompOrder ∅ =
      Polynomial.X ^ 6 - 7 * Polynomial.X ^ 5 + 19 * Polynomial.X ^ 4 -
        25 * Polynomial.X ^ 3 + 16 * Polynomial.X ^ 2 - 4 * Polynomial.X := by
  rw [runCompDP_eq_foldl]; change fig6CompOrder.foldl chromStep chromaticDPSystem.init ∅ = _
  have h0 : ∀ (v : Fin 6) (f : Polynomial ℤ), stepDPTable (chromaticAddVertex v)
      (Finsupp.single ∅ f) = Finsupp.single {{v}} (Polynomial.X * f) :=
    fun v f ↦ by rw [stepDPTable_chromaticAddVertex_single]; simp
  have h1s : ∀ (v : Fin 6) (A : Finset (Fin 6)) (f : Polynomial ℤ),
      stepDPTable (chromaticAddVertex v) (Finsupp.single {A} f) =
        Finsupp.single {{v}, A} ((Polynomial.X - 1) * f) + Finsupp.single {insert v A} f :=
    fun v A f ↦ by rw [stepDPTable_chromaticAddVertex_single]; simp
  let p1 : List (CompToken (Fin 6)) := [.addVertex 0, .addVertex 2, .addEdge s(0, 2)]
  let p2 : List (CompToken (Fin 6)) :=
    [.addVertex 1, .addEdge s(0, 1), .addEdge s(1, 2), .delVertex 0, .delVertex 2]
  let p3 : List (CompToken (Fin 6)) := [.addVertex 3, .addEdge s(1, 3), .delVertex 1]
  let p4 : List (CompToken (Fin 6)) := [.addVertex 4, .addEdge s(3, 4), .addVertex 5,
    .addEdge s(3, 5), .delVertex 3, .addEdge s(4, 5), .delVertex 4, .delVertex 5]
  have hp1 : p1.foldl chromStep chromaticDPSystem.init =
      Finsupp.single {{2}, {0}} (Polynomial.X * (Polynomial.X - 1)) := by
    simp [p1, chromStep, h0, h1s, stepDPTable_chromaticAddEdge_add,
      stepDPTable_chromaticAddEdge_single]; congr 1; ring
  have hp2 : p2.foldl chromStep (Finsupp.single {{2}, {0}} (Polynomial.X * (Polynomial.X - 1))) =
      Finsupp.single {{1}} (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2)) := by
    simp [p2, chromStep, stepDPTable_chromaticAddVertex_pair _
        (by decide : ({2} : Finset (Fin 6)) ≠ {0}),
      stepDPTable_chromaticAddEdge_add, stepDPTable_chromaticAddEdge_single,
      stepDPTable_chromaticDelVertex_single, Finset.image_insert, Finset.filter_insert,
      Finset.filter_singleton, Finset.nonempty_iff_ne_empty]; congr 1; ring
  have hp3 : p3.foldl chromStep
      (Finsupp.single {{1}} (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2))) =
      Finsupp.single {{3}} (Polynomial.X * (Polynomial.X - 1) ^ 2 * (Polynomial.X - 2)) := by
    simp [p3, chromStep, h1s, stepDPTable_chromaticAddEdge_add, stepDPTable_chromaticAddEdge_single,
      stepDPTable_chromaticDelVertex_single, Finset.filter_insert, Finset.filter_singleton,
      Finset.nonempty_iff_ne_empty]; congr 1; ring
  have h45 := Finset.pair_comm (5 : Fin 6) 4; have h35 := Finset.pair_comm (5 : Fin 6) 3
  rw [show fig6CompOrder = p1 ++ (p2 ++ (p3 ++ p4)) from rfl, List.foldl_append, hp1,
    List.foldl_append, hp2, List.foldl_append, hp3]
  simp [p4, chromStep, h1s,
    stepDPTable_chromaticAddVertex_pair _ (by decide : ({4} : Finset (Fin 6)) ≠ {3}),
    stepDPTable_chromaticAddEdge_add, stepDPTable_chromaticAddEdge_single,
    stepDPTable_chromaticDelVertex_add, stepDPTable_chromaticDelVertex_single, h45, h35,
    Finset.image_insert, Finset.filter_insert, Finset.filter_singleton,
    Finset.nonempty_iff_ne_empty]; ring

/-- **Table 6 (`P(fig6Graph, x) = x⁶ - 7x⁵ + 19x⁴ - 25x³ + 16x² - 4x`)**: the chromatic
polynomial of Figure 6. -/
theorem fig6_chromaticPolynomial :
    fig6Graph.chromaticPolynomial =
      Polynomial.X ^ 6 - 7 * Polynomial.X ^ 5 + 19 * Polynomial.X ^ 4 -
        25 * Polynomial.X ^ 3 + 16 * Polynomial.X ^ 2 - 4 * Polynomial.X := by
  rw [← runCompDP_chromaticDPSystem_eq fig6_isCompositionOrder, fig6_runCompDP_chromatic]

end WorkedExampleFig6

end Papers.arxiv_2509_16816
