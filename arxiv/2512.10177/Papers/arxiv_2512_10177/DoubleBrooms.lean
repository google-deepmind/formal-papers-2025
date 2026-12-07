module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2512_10177.Defs
public import Papers.arxiv_2512_10177.TreeBipartitions
public import Papers.arxiv_2512_10177.TreeDegreeClassification
import PaperLib.Combinatorics.SimpleGraph.FoldedGraph
import PaperLib.Combinatorics.SimpleGraph.HammingGraph
import Papers.arxiv_2512_10177.TreeStars
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Double Brooms and Section 5.2 Reconstruction (`lem:double-broom-reconstruction`)

This module formalizes Section 5.2 (`Double brooms`) of `arXiv:2512.10177v1`:

1. `doubleBroomGraph a b`: the double broom `B(3, a, b)` on `Fin 3 ⊕ Fin a ⊕ Fin b` formed from
   the central path `0 - 1 - 2` by attaching `a` leaves to `0` and `b` leaves to `2`, together
   with `isTree_doubleBroomGraph` and symmetry `doubleBroomGraphComm`.
2. Structural characterization of `|X| = 2` trees: `card_treeSmallerPart_doubleBroomGraph`,
   `exists_doubleBroomGraph_iso_of_card_treeSmallerPart_eq_two`, and
   `card_treeSmallerPart_eq_two_iff_exists_doubleBroom`.
3. `card_edgeFinset_bellGraph_doubleBroom` (`lem:double-broom-reconstruction`): for `2 ≤ a + b`,
   `|E(B_3(B(3, a, b)))| = (2 * (a + b) + 1) * 2 ^ (a + b - 1) + 2 ^ a + 2 ^ b - 1`, proved by
   partitioning `StablePartition (doubleBroomGraph a b) 3` into `V₀` (isomorphic to
   `bellGraph (⊥ : SimpleGraph (Fin (a + b + 1))) 2`) and `V₁` (isomorphic to
   `hypercubeGraph (a + b)`), plus `2 ^ a + 2 ^ b - 1` cross-edges.
4. `eq_or_swap_of_bellGraph_doubleBroom_iso` and `doubleBroomGraph_iso_of_bellGraph_iso`:
   reconstructing `B(3, a, b)` up to isomorphism from `B_3(B(3, a, b))`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Double Broom Graphs `B(3, a, b)` -/

/-- The double broom graph `B(3, a, b)` on `Fin 3 ⊕ Fin a ⊕ Fin b`: central path `0 - 1 - 2` on
`Fin 3`, with `a` leaves adjacent to `0` and `b` leaves adjacent to `2`. -/
def doubleBroomGraph (a b : ℕ) : SimpleGraph (Fin 3 ⊕ Fin a ⊕ Fin b) where
  Adj x y :=
    (x = .inl 0 ∧ (y = .inl 1 ∨ ∃ i : Fin a, y = .inr (.inl i))) ∨
    (x = .inl 1 ∧ (y = .inl 0 ∨ y = .inl 2)) ∨
    (x = .inl 2 ∧ (y = .inl 1 ∨ ∃ j : Fin b, y = .inr (.inr j))) ∨
    ((∃ i : Fin a, x = .inr (.inl i)) ∧ y = .inl 0) ∨
    ((∃ j : Fin b, x = .inr (.inr j)) ∧ y = .inl 2)
  symm := ⟨by
    rintro x y (⟨rfl, rfl | ⟨i, rfl⟩⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | ⟨j, rfl⟩⟩ |
      ⟨⟨i, rfl⟩, rfl⟩ | ⟨⟨j, rfl⟩, rfl⟩) <;> simp⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨rfl, h | ⟨i, h⟩⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | ⟨j, h⟩⟩ |
      ⟨⟨i, h1⟩, h2⟩ | ⟨⟨j, h1⟩, h2⟩ <;> simp_all⟩

/-- Unfolded adjacency relation of `doubleBroomGraph`. -/
theorem doubleBroomGraph_def (a b : ℕ) :
    (doubleBroomGraph a b).Adj = fun x y ↦
      (x = .inl 0 ∧ (y = .inl 1 ∨ ∃ i : Fin a, y = .inr (.inl i))) ∨
      (x = .inl 1 ∧ (y = .inl 0 ∨ y = .inl 2)) ∨
      (x = .inl 2 ∧ (y = .inl 1 ∨ ∃ j : Fin b, y = .inr (.inr j))) ∨
      ((∃ i : Fin a, x = .inr (.inl i)) ∧ y = .inl 0) ∨
      ((∃ j : Fin b, x = .inr (.inr j)) ∧ y = .inl 2) := by rfl

/-- Adjacency characterization for `doubleBroomGraph a b`. -/
@[simp, grind =]
theorem doubleBroomGraph_adj (a b : ℕ) (x y : Fin 3 ⊕ Fin a ⊕ Fin b) :
    (doubleBroomGraph a b).Adj x y ↔
      (x = .inl 0 ∧ (y = .inl 1 ∨ ∃ i : Fin a, y = .inr (.inl i))) ∨
      (x = .inl 1 ∧ (y = .inl 0 ∨ y = .inl 2)) ∨
      (x = .inl 2 ∧ (y = .inl 1 ∨ ∃ j : Fin b, y = .inr (.inr j))) ∨
      ((∃ i : Fin a, x = .inr (.inl i)) ∧ y = .inl 0) ∨
      ((∃ j : Fin b, x = .inr (.inr j)) ∧ y = .inl 2) := by rfl

/-- Decidable adjacency instance for `doubleBroomGraph a b`. -/
instance instDecidableRelDoubleBroomGraphAdj (a b : ℕ) :
    DecidableRel (doubleBroomGraph a b).Adj :=
  fun x y ↦ decidable_of_iff' _ (doubleBroomGraph_adj a b x y)

private theorem connected_doubleBroomGraph (a b : ℕ) : (doubleBroomGraph a b).Connected := by
  have hr : ∀ x : Fin 3 ⊕ Fin a ⊕ Fin b, (doubleBroomGraph a b).Reachable (.inl 1) x := by
    intro x; rcases x with k | i | j
    · fin_cases k <;> [exact Adj.reachable (by simp); exact Reachable.refl _;
        exact Adj.reachable (by simp)]
    · exact (Adj.reachable (by simp : (doubleBroomGraph a b).Adj (.inl 1) (.inl 0))).trans
        (Adj.reachable (by simp))
    · exact (Adj.reachable (by simp : (doubleBroomGraph a b).Adj (.inl 1) (.inl 2))).trans
        (Adj.reachable (by simp))
  exact Connected.mk fun x y ↦ (hr x).symm.trans (hr y)

private theorem card_edgeFinset_doubleBroomGraph (a b : ℕ) :
    (doubleBroomGraph a b).edgeFinset.card = a + b + 2 := by
  let f : Fin 2 ⊕ Fin a ⊕ Fin b → Sym2 (Fin 3 ⊕ Fin a ⊕ Fin b)
    | .inl 0 => s(.inl 0, .inl 1) | .inl 1 => s(.inl 1, .inl 2)
    | .inr (.inl i) => s(.inl 0, .inr (.inl i)) | .inr (.inr j) => s(.inl 2, .inr (.inr j))
  have hcard : (doubleBroomGraph a b).edgeFinset.card =
      (Finset.univ : Finset (Fin 2 ⊕ Fin a ⊕ Fin b)).card := by
    symm; refine Finset.card_bij (fun x _ ↦ f x) (fun x _ ↦ ?_) (fun x _ y _ h ↦ ?_) ?_
    · rcases x with k | _ | _ <;> [fin_cases k <;> simp [f]; simp [f]; simp [f]]
    · rcases x with k₁ | i₁ | j₁ <;> rcases y with k₂ | i₂ | j₂ <;>
        simp only [f, Sym2.eq_iff, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
          false_and, true_and, or_false] at h <;>
        first | (fin_cases k₁ <;> fin_cases k₂ <;> simp at h ⊢) | (fin_cases k₁ <;> simp at h) |
          (fin_cases k₂ <;> simp at h) | rw [h] | simp at h
    · intro e he; induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, doubleBroomGraph_adj] at he
      rcases he with ⟨rfl, rfl | ⟨i, rfl⟩⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | ⟨j, rfl⟩⟩ |
        ⟨⟨i, rfl⟩, rfl⟩ | ⟨⟨j, rfl⟩, rfl⟩
      exacts [⟨.inl 0, Finset.mem_univ _, rfl⟩, ⟨.inr (.inl i), Finset.mem_univ _, rfl⟩,
        ⟨.inl 0, Finset.mem_univ _, Sym2.eq_swap⟩, ⟨.inl 1, Finset.mem_univ _, rfl⟩,
        ⟨.inl 1, Finset.mem_univ _, Sym2.eq_swap⟩, ⟨.inr (.inr j), Finset.mem_univ _, rfl⟩,
        ⟨.inr (.inl i), Finset.mem_univ _, Sym2.eq_swap⟩,
        ⟨.inr (.inr j), Finset.mem_univ _, Sym2.eq_swap⟩]
  rw [hcard]; simp; omega

/-- Every double broom `doubleBroomGraph a b` is a tree. -/
theorem isTree_doubleBroomGraph (a b : ℕ) : (doubleBroomGraph a b).IsTree := by
  rw [isTree_iff_connected_and_card]; refine ⟨connected_doubleBroomGraph a b, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_doubleBroomGraph]; simp; omega

private def swapFin3 : Fin 3 ≃ Fin 3 where
  toFun k := 2 - k; invFun k := 2 - k
  left_inv k := by fin_cases k <;> decide
  right_inv k := by fin_cases k <;> decide

/-- Symmetry isomorphism `B(3, a, b) ≃g B(3, b, a)`. -/
def doubleBroomGraphComm (a b : ℕ) : doubleBroomGraph a b ≃g doubleBroomGraph b a where
  toEquiv := Equiv.sumCongr swapFin3 (Equiv.sumComm (Fin a) (Fin b))
  map_rel_iff' {x y} := by
    rcases x with k₁ | i₁ | j₁ <;> rcases y with k₂ | i₂ | j₂
    all_goals first | (fin_cases k₁ <;> fin_cases k₂ <;> simp [swapFin3]) |
      (fin_cases k₁ <;> simp [swapFin3]) | (fin_cases k₂ <;> simp [swapFin3]) | simp

/-! ### Characterization of Trees with `|X| = 2` -/

/-- For `1 ≤ a + b`, the smaller bipartition part of `doubleBroomGraph a b` has size `2`. -/
theorem card_treeSmallerPart_doubleBroomGraph (a b : ℕ) (hab : 1 ≤ a + b) :
    (treeSmallerPart (isTree_doubleBroomGraph a b)).card = 2 := by
  classical
  let A : Finset (Fin 3 ⊕ Fin a ⊕ Fin b) := {.inl 0, .inl 2}
  let B : Finset (Fin 3 ⊕ Fin a ⊕ Fin b) := Aᶜ
  have hAcard : A.card = 2 := Finset.card_pair (by simp)
  have hBcard : B.card = a + b + 1 := by simp [B, Finset.card_compl, hAcard]; omega
  have hbip : (doubleBroomGraph a b).IsBipartiteWith (A : Set _) (B : Set _) :=
    { disjoint := Finset.disjoint_coe.mpr disjoint_compl_right
      mem_of_adj := fun {x y} hxy ↦ by
        rw [doubleBroomGraph_adj] at hxy
        simp only [Finset.mem_coe, B, Finset.mem_compl, A, Finset.mem_insert, Finset.mem_singleton]
        rcases hxy with ⟨rfl, rfl | ⟨i, rfl⟩⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | ⟨j, rfl⟩⟩ |
          ⟨⟨i, rfl⟩, rfl⟩ | ⟨⟨j, rfl⟩, rfl⟩ <;> simp }
  rcases isBipartiteWith_card_eq (isTree_doubleBroomGraph a b) hbip (Finset.union_compl A) with
    ⟨hA, _⟩ | ⟨_, hB⟩
  · omega
  · have hle := treeSmallerPart_card_le (isTree_doubleBroomGraph a b); omega

/-- Any finite tree `T` with `|X| = 2` is isomorphic to `doubleBroomGraph a b` with `b ≤ a` and
`a + b + 3 = |V(T)|`. -/
theorem exists_doubleBroomGraph_iso_of_card_treeSmallerPart_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hX : (treeSmallerPart hT).card = 2) :
    ∃ a b : ℕ, b ≤ a ∧ a + b + 3 = Fintype.card V ∧ Nonempty (T ≃g doubleBroomGraph a b) := by
  classical
  obtain ⟨u, w, huw, hXeq⟩ := Finset.card_eq_two.mp hX
  obtain ⟨v, hvY, huv, hwv, _, hleaf⟩ := existsUnique_common_adj_of_card_treeSmallerPart_eq_two
    hT huw (by rw [hXeq]; simp)
  let Lu : Finset V := ((treeLargerPart hT).erase v).filter (fun y ↦ T.Adj y u)
  let Lw : Finset V := ((treeLargerPart hT).erase v).filter (fun y ↦ T.Adj y w)
  have hdisj_LW : Disjoint Lu Lw := Finset.disjoint_filter.mpr fun y hy hyu hyw ↦
    (hleaf y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1).elim
      (fun h ↦ h.2.1 hyw) (fun h ↦ h.2.1 hyu)
  have hunion : Lu ∪ Lw = (treeLargerPart hT).erase v := by
    ext y; simp only [Lu, Lw, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun ⟨hyv, hyY⟩ ↦
      (hleaf y hyY hyv).elim (fun h ↦ Or.inl ⟨⟨hyv, hyY⟩, h.1⟩)
        (fun h ↦ Or.inr ⟨⟨hyv, hyY⟩, h.1⟩)⟩
  have hsum := card_treeSmallerPart_add_treeLargerPart hT; have hle_XY := treeSmallerPart_card_le hT
  have hcard_er : Lu.card + Lw.card = Fintype.card V - 3 := by
    rw [← Finset.card_union_of_disjoint hdisj_LW, hunion, Finset.card_erase_of_mem hvY]; omega
  let eA := (Fintype.equivFinOfCardEq (Fintype.card_coe Lu)).symm
  let eB := (Fintype.equivFinOfCardEq (Fintype.card_coe Lw)).symm
  let g : Fin 3 ⊕ Fin Lu.card ⊕ Fin Lw.card → V
    | .inl 0 => u | .inl 1 => v | .inl 2 => w
    | .inr (.inl i) => (eA i).1 | .inr (.inr j) => (eB j).1
  have hdisj := Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT)
  have hbip := (isBipartiteWith_treeParts hT).mem_of_adj
  have hXuw : u ∈ treeSmallerPart hT ∧ w ∈ treeSmallerPart hT :=
    ⟨(hbip huv).elim And.left (fun h ↦ False.elim (hdisj h.2 hvY)),
     (hbip hwv).elim And.left (fun h ↦ False.elim (hdisj h.2 hvY))⟩
  have hYind : ∀ a b : V, a ∈ treeLargerPart hT → b ∈ treeLargerPart hT → ¬ T.Adj a b :=
    fun _ _ ha hb hadj ↦ (hbip hadj).elim (fun h ↦ hdisj h.1 ha) (fun h ↦ hdisj h.2 hb)
  have hXind : ∀ a b : V, a ∈ treeSmallerPart hT → b ∈ treeSmallerPart hT → ¬ T.Adj a b :=
    fun _ _ ha hb hadj ↦ (hbip hadj).elim (fun h ↦ hdisj hb h.2) (fun h ↦ hdisj ha h.1)
  have hA : ∀ i, (eA i).1 ∈ treeLargerPart hT ∧ (eA i).1 ≠ v := fun i ↦
    ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp (eA i).2).1).2,
     (Finset.mem_erase.mp (Finset.mem_filter.mp (eA i).2).1).1⟩
  have hB : ∀ j, (eB j).1 ∈ treeLargerPart hT ∧ (eB j).1 ≠ v := fun j ↦
    ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp (eB j).2).1).2,
     (Finset.mem_erase.mp (Finset.mem_filter.mp (eB j).2).1).1⟩
  have hneXY : ∀ {a b}, a ∈ treeSmallerPart hT → b ∈ treeLargerPart hT → a ≠ b :=
    fun ha hb h ↦ hdisj ha (h ▸ hb)
  have hg_inj : Function.Injective g := by
    intro x y hxy; rcases x with k₁ | i₁ | j₁ <;> rcases y with k₂ | i₂ | j₂
    · fin_cases k₁ <;> fin_cases k₂ <;> simp only [g] at hxy <;>
        first | rfl | exact absurd hxy huw | exact absurd hxy.symm huw |
          exact absurd hxy (hneXY hXuw.1 hvY) | exact absurd hxy.symm (hneXY hXuw.1 hvY) |
          exact absurd hxy (hneXY hXuw.2 hvY) | exact absurd hxy.symm (hneXY hXuw.2 hvY)
    · fin_cases k₁ <;> simp only [g] at hxy <;>
        [exact absurd hxy (hneXY hXuw.1 (hA i₂).1); exact absurd hxy.symm (hA i₂).2;
         exact absurd hxy (hneXY hXuw.2 (hA i₂).1)]
    · fin_cases k₁ <;> simp only [g] at hxy <;>
        [exact absurd hxy (hneXY hXuw.1 (hB j₂).1); exact absurd hxy.symm (hB j₂).2;
         exact absurd hxy (hneXY hXuw.2 (hB j₂).1)]
    · fin_cases k₂ <;> simp only [g] at hxy <;>
        [exact absurd hxy.symm (hneXY hXuw.1 (hA i₁).1); exact absurd hxy (hA i₁).2;
         exact absurd hxy.symm (hneXY hXuw.2 (hA i₁).1)]
    · exact congrArg (Sum.inr ∘ Sum.inl) (eA.injective (Subtype.ext hxy))
    · dsimp only [g] at hxy
      exact absurd (hxy ▸ (eB j₂).2) (Finset.disjoint_left.mp hdisj_LW (eA i₁).2)
    · fin_cases k₂ <;> simp only [g] at hxy <;>
        [exact absurd hxy.symm (hneXY hXuw.1 (hB j₁).1); exact absurd hxy (hB j₁).2;
         exact absurd hxy.symm (hneXY hXuw.2 (hB j₁).1)]
    · dsimp only [g] at hxy
      exact absurd (hxy.symm ▸ (eB j₁).2) (Finset.disjoint_left.mp hdisj_LW (eA i₂).2)
    · exact congrArg (Sum.inr ∘ Sum.inr) (eB.injective (Subtype.ext hxy))
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp; omega⟩
  have hA_nw : ∀ i : Fin Lu.card, ¬ T.Adj (eA i).1 w := fun i h ↦
    (hleaf (eA i).1 (hA i).1 (hA i).2).elim (·.2.1 h) (·.2.1 (Finset.mem_filter.mp (eA i).2).2)
  have hB_nu : ∀ j : Fin Lw.card, ¬ T.Adj (eB j).1 u := fun j h ↦
    (hleaf (eB j).1 (hB j).1 (hB j).2).elim (·.2.1 (Finset.mem_filter.mp (eB j).2).2) (·.2.1 h)
  let hiso : doubleBroomGraph Lu.card Lw.card ≃g T :=
    { toEquiv := Equiv.ofBijective g hg_bij
      map_rel_iff' {x y} := by
        change T.Adj (g x) (g y) ↔ (doubleBroomGraph Lu.card Lw.card).Adj x y
        rcases x with k₁ | i₁ | j₁ <;> rcases y with k₂ | i₂ | j₂
        · fin_cases k₁ <;> fin_cases k₂ <;> simp [g, huv, hwv, huv.symm, hwv.symm,
            hXind _ _ hXuw.1 hXuw.2, hXind _ _ hXuw.2 hXuw.1]
        · fin_cases k₁ <;> simp [g, (Finset.mem_filter.mp (eA i₂).2).2.symm,
            hYind _ _ hvY (hA i₂).1, mt Adj.symm (hA_nw i₂)]
        · fin_cases k₁ <;> simp [g, (Finset.mem_filter.mp (eB j₂).2).2.symm,
            hYind _ _ hvY (hB j₂).1, mt Adj.symm (hB_nu j₂)]
        · fin_cases k₂ <;> simp [g, (Finset.mem_filter.mp (eA i₁).2).2,
            hYind _ _ (hA i₁).1 hvY, hA_nw i₁]
        · simp [g, hYind _ _ (hA i₁).1 (hA i₂).1]
        · simp [g, hYind _ _ (hA i₁).1 (hB j₂).1]
        · fin_cases k₂ <;> simp [g, (Finset.mem_filter.mp (eB j₁).2).2,
            hYind _ _ (hB j₁).1 hvY, hB_nu j₁]
        · simp [g, hYind _ _ (hB j₁).1 (hA i₂).1]
        · simp [g, hYind _ _ (hB j₁).1 (hB j₂).1] }
  by_cases hle : Lw.card ≤ Lu.card
  exacts [⟨Lu.card, Lw.card, hle, by omega, ⟨hiso.symm⟩⟩,
    ⟨Lw.card, Lu.card, by omega, by omega, ⟨hiso.symm.trans (doubleBroomGraphComm _ _)⟩⟩]

/-- For finite trees of order `n ≥ 4`, `|X| = 2` holds if and only if `T` is isomorphic to some
double broom `doubleBroomGraph a b` with `a + b + 3 = n`. -/
theorem card_treeSmallerPart_eq_two_iff_exists_doubleBroom {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 4 ≤ Fintype.card V) :
    (treeSmallerPart hT).card = 2 ↔
      ∃ a b : ℕ, a + b + 3 = Fintype.card V ∧ Nonempty (T ≃g doubleBroomGraph a b) := by
  refine ⟨fun hX ↦ ?_, fun ⟨a, b, hcard, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨a, b, _, hcard, hiso⟩ :=
      exists_doubleBroomGraph_iso_of_card_treeSmallerPart_eq_two hT hX
    exact ⟨a, b, hcard, hiso⟩
  · rw [card_treeSmallerPart_iso_eq hT (isTree_doubleBroomGraph a b) e]
    exact card_treeSmallerPart_doubleBroomGraph a b (by omega)

/-! ### Edge Count of `B_3(B(3, a, b))` (`lem:double-broom-reconstruction`) -/

private theorem card_filter_edgeFinset_induce {W : Type*} (H : SimpleGraph W)
    [Fintype H.edgeSet] (q : W → Prop) [DecidablePred (fun e : Sym2 W ↦ ∀ x ∈ e, q x)]
    [Fintype (H.induce {x : W | q x}).edgeSet] :
    (H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, q x)).card =
      (H.induce {x : W | q x}).edgeFinset.card := by
  symm; refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
  · intro e he; induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset, mem_edgeSet, induce_adj] at he
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, fun _ hz ↦
      (Sym2.mem_iff.mp hz).elim (· ▸ Subtype.prop _) (· ▸ Subtype.prop _)⟩
  · intro e₁ _ e₂ _ h; induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    change s(x₁.1, y₁.1) = s(x₂.1, y₂.1) at h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
  · intro e he; obtain ⟨heH, hq⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset, mem_edgeSet] at heH
    exact ⟨s(⟨x, hq x (Sym2.mem_mk_left x y)⟩, ⟨y, hq y (Sym2.mem_mk_right x y)⟩),
      mem_edgeFinset.mpr heH, rfl⟩

private theorem card_edgeFinset_partition {W : Type*} [Fintype W] (H : SimpleGraph W)
    [Fintype H.edgeSet] (p : W → Prop) [DecidablePred p] [DecidableRel H.Adj]
    [Fintype (H.induce {x : W | p x}).edgeSet]
    [Fintype (H.induce {x : W | ¬ p x}).edgeSet] (hcross : ℕ)
    (hbij : (Finset.univ.filter fun xy : {x : W // p x} × {y : W // ¬ p y} ↦
      H.Adj xy.1.1 xy.2.1).card = hcross) :
    H.edgeFinset.card =
      (H.induce {x : W | p x}).edgeFinset.card +
      (H.induce {x : W | ¬ p x}).edgeFinset.card + hcross := by
  classical
  have hs1 := Finset.card_filter_add_card_filter_not (s := H.edgeFinset) (p := fun e ↦ ∀ x ∈ e, p x)
  have hs2 := Finset.card_filter_add_card_filter_not
    (s := H.edgeFinset.filter fun e ↦ ¬ ∀ x ∈ e, p x) (p := fun e ↦ ∀ x ∈ e, ¬ p x)
  have h1 : (H.edgeFinset.filter fun e ↦ ¬ ∀ x ∈ e, p x).filter (fun e ↦ ∀ x ∈ e, ¬ p x) =
      H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, ¬ p x) := by
    ext e; simp only [Finset.mem_filter]
    refine ⟨fun ⟨⟨he, _⟩, h⟩ ↦ ⟨he, h⟩, fun ⟨he, h⟩ ↦ ⟨⟨he, fun hp ↦ ?_⟩, h⟩⟩
    induction e using Sym2.ind with | _ x y =>
    exact h x (Sym2.mem_mk_left x y) (hp x (Sym2.mem_mk_left x y))
  have hc : ((H.edgeFinset.filter fun e ↦ ¬ ∀ x ∈ e, p x).filter
      (fun e ↦ ¬ ∀ x ∈ e, ¬ p x)).card = hcross := by
    rw [← hbij]; symm; refine Finset.card_bij (fun xy _ ↦ s(xy.1.1, xy.2.1)) ?_ ?_ ?_
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy; rw [Finset.mem_filter] at hxy
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hxy.2,
        fun h ↦ hy (h y (Sym2.mem_mk_right x y))⟩, fun h ↦ h x (Sym2.mem_mk_left x y) hx⟩
    · rintro ⟨⟨x₁, hx₁⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, hy₂⟩⟩ _ h; simp only [Sym2.eq_iff] at h
      exact h.elim (fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl) (fun ⟨h1, _⟩ ↦ absurd (h1 ▸ hx₁) hy₂)
    · intro e he; simp only [Finset.mem_filter] at he
      rcases he with ⟨⟨heH, hnp⟩, hnp'⟩; push Not at hnp hnp'
      obtain ⟨y, hye, hny⟩ := hnp; obtain ⟨x, hxe, hpx⟩ := hnp'
      induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at heH
      rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> rcases Sym2.mem_iff.mp hye with rfl | rfl
      exacts [absurd hpx hny,
        ⟨(⟨x, hpx⟩, ⟨y, hny⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, heH⟩, rfl⟩,
        ⟨(⟨x, hpx⟩, ⟨y, hny⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, heH.symm⟩, Sym2.eq_swap⟩,
        absurd hpx hny]
  rw [← hs1, ← hs2, h1, hc, card_filter_edgeFinset_induce, card_filter_edgeFinset_induce, add_assoc]

private theorem not_adjAt_of_partOf_eq {V : Type*} {G : SimpleGraph V} {k : ℕ} {z : V}
    {P Q : StablePartition G k} (heq : P.partOf z = Q.partOf z) : ¬ AdjAt G k z P Q := by
  intro h; obtain ⟨V₁, V₂, _, hV12, hv₁, hv₂, hP, hQ⟩ := adjAt_iff_exists_parts.mp h
  have hd := congr_arg (· \ {z})
    ((P.partOf_eq_of_mem (hP ▸ Multiset.mem_cons_self _ _) (Set.mem_insert z V₁)).symm.trans
      (heq.trans (Q.partOf_eq_of_mem (hQ ▸ Multiset.mem_cons_of_mem
        (Multiset.mem_cons_self _ _)) (Set.mem_insert z V₂))))
  rw [Set.insert_sdiff_self_of_notMem hv₁, Set.insert_sdiff_self_of_notMem hv₂] at hd; exact hV12 hd

private theorem parts_two_eq {V : Type*} (Q : StablePartition (⊥ : SimpleGraph V) 2) (x : V) :
    Q.parts = Q.partOf x ::ₘ (Q.partOf x)ᶜ ::ₘ 0 := by
  obtain ⟨R, hR, hRdisj⟩ := Q.exists_cons_partOf x
  have hRc : R.card = 1 := by
    have hc := congr_arg Multiset.card hR; rw [Q.card_parts, Multiset.card_cons] at hc; omega
  obtain ⟨T, rfl⟩ := Multiset.card_eq_one.mp hRc
  have hT : T = (Q.partOf x)ᶜ := by
    ext y; refine ⟨fun hy ↦ Set.disjoint_right.mp (hRdisj T (Multiset.mem_singleton_self T)).2 hy,
      fun hy ↦ ?_⟩
    obtain ⟨t, ht, hyt⟩ := Q.exists_mem y; rw [hR, Multiset.mem_cons, Multiset.mem_singleton] at ht
    exact ht.elim (fun h ↦ absurd (h ▸ hyt) hy) (fun h ↦ h ▸ hyt)
  rw [hR, hT]; rfl

private theorem parts_three_eq {V : Type*} {G : SimpleGraph V} (P : StablePartition G 3)
    {u v : V} (huv : P.partOf u ≠ P.partOf v) :
    P.parts = P.partOf u ::ₘ P.partOf v ::ₘ (P.partOf u ∪ P.partOf v)ᶜ ::ₘ 0 := by
  classical
  obtain ⟨R₁, hR₁⟩ := Multiset.exists_cons_of_mem (P.partOf_mem u)
  have hv1 := (Multiset.mem_cons.mp (hR₁ ▸ P.partOf_mem v)).resolve_left huv.symm
  obtain ⟨R₂, hR₂⟩ := Multiset.exists_cons_of_mem hv1
  have hc := congr_arg Multiset.card (hR₁.trans (by rw [hR₂]))
  rw [P.card_parts, Multiset.card_cons, Multiset.card_cons] at hc
  obtain ⟨T, rfl⟩ := Multiset.card_eq_one.mp (by omega : R₂.card = 1)
  have hP : P.parts = P.partOf u ::ₘ P.partOf v ::ₘ T ::ₘ 0 := by rw [hR₁, hR₂]; rfl
  have hTu : T ≠ P.partOf u := fun h ↦ by
    have := P.count_eq_one_of_nonempty (P.partOf_mem u) (P.partOf_nonempty u)
    rw [hP, h, Multiset.count_cons_self, Multiset.count_cons_of_ne huv,
      Multiset.count_cons_self] at this; omega
  have hTv : T ≠ P.partOf v := fun h ↦ by
    have := P.count_eq_one_of_nonempty (P.partOf_mem v) (P.partOf_nonempty v)
    rw [hP, h, Multiset.count_cons_of_ne huv.symm, Multiset.count_cons_self,
      Multiset.count_cons_self] at this; omega
  have hT : T = (P.partOf u ∪ P.partOf v)ᶜ := by
    ext y; constructor
    · rintro hy (hyu | hyv)
      exacts [hTu (P.eq_of_mem_of_mem (hP ▸ by simp) (P.partOf_mem u) hy hyu),
        hTv (P.eq_of_mem_of_mem (hP ▸ by simp) (P.partOf_mem v) hy hyv)]
    · intro hy; obtain ⟨s, hs, hys⟩ := P.exists_mem y
      simp only [hP, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hs
      rcases hs with rfl | rfl | rfl
      exacts [absurd (Or.inl hys) hy, absurd (Or.inr hys) hy, hys]
  rw [hP, hT]

private theorem mk_isIndepSet {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) : G.IsIndepSet S := fun x hx y hy _ ↦ h x hx y hy

private theorem isIndep_of_notMem_zero_two {a b : ℕ} {S : Set (Fin 3 ⊕ Fin a ⊕ Fin b)}
    (h0 : .inl 0 ∉ S) (h2 : .inl 2 ∉ S) : (doubleBroomGraph a b).IsIndepSet S :=
  mk_isIndepSet fun _ hx _ hy hadj ↦ by
    rw [doubleBroomGraph_adj] at hadj
    rcases hadj with ⟨rfl, _⟩ | ⟨_, rfl | rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    exacts [h0 hx, h0 hy, h2 hy, h2 hx, h0 hy, h2 hy]

private theorem isIndep_pair_endpoints (a b : ℕ) :
    (doubleBroomGraph a b).IsIndepSet ({.inl 0, .inl 2} : Set (Fin 3 ⊕ Fin a ⊕ Fin b)) :=
  mk_isIndepSet fun _ hx _ hy hadj ↦ by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp at hadj

private theorem compl_union_sdiff_eq {α : Type*} {A B A' B' : Set α} {z : α}
    (hA : A \ {z} = A' \ {z}) (hB : B \ {z} = B' \ {z}) :
    (A ∪ B)ᶜ \ {z} = (A' ∪ B')ᶜ \ {z} := by
  ext x; by_cases hxz : x = z
  · simp [hxz]
  · have h1 := iff_of_eq (congr_arg (x ∈ ·) hA); have h2 := iff_of_eq (congr_arg (x ∈ ·) hB)
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, hxz, not_false_eq_true, and_true] at h1 h2 ⊢
    simp [h1, h2]

private def dbPartOfTwoSets {a b : ℕ} (S₀ S₂ : Set (Fin 3 ⊕ Fin a ⊕ Fin b))
    (h12 : Disjoint S₀ S₂) (h0 : .inl 0 ∈ S₀) (h2 : .inl 2 ∈ S₀ ∨ .inl 2 ∈ S₂)
    (hi₀ : (doubleBroomGraph a b).IsIndepSet S₀)
    (hi₂ : (doubleBroomGraph a b).IsIndepSet S₂) :
    StablePartition (doubleBroomGraph a b) 3 :=
  stablePartitionOfThreeSets S₀ S₂ (S₀ ∪ S₂)ᶜ h12
    (disjoint_compl_right.mono_left Set.subset_union_left)
    (disjoint_compl_right.mono_left Set.subset_union_right)
    (fun x ↦ (Classical.em (x ∈ S₀)).elim Or.inl fun h0' ↦
      (Classical.em (x ∈ S₂)).elim (Or.inr ∘ Or.inl) fun h2' ↦
        Or.inr (Or.inr fun hx ↦ hx.elim h0' h2'))
    hi₀ hi₂ (isIndep_of_notMem_zero_two (fun h ↦ h (Or.inl h0)) (fun h ↦ h h2))

private theorem parts_dbPartOfTwoSets {a b : ℕ} (S₀ S₂ : Set (Fin 3 ⊕ Fin a ⊕ Fin b))
    (h12 : Disjoint S₀ S₂) (h0 : .inl 0 ∈ S₀) (h2 : .inl 2 ∈ S₀ ∨ .inl 2 ∈ S₂)
    (hi₀ : (doubleBroomGraph a b).IsIndepSet S₀)
    (hi₂ : (doubleBroomGraph a b).IsIndepSet S₂) :
    (dbPartOfTwoSets S₀ S₂ h12 h0 h2 hi₀ hi₂).parts = S₀ ::ₘ S₂ ::ₘ (S₀ ∪ S₂)ᶜ ::ₘ 0 :=
  parts_stablePartitionOfThreeSets _ _ _ _ _ _ _ _ _ _

private def dbV0 (a b : ℕ) : Set (StablePartition (doubleBroomGraph a b) 3) :=
  {P | P.partOf (.inl 0) = P.partOf (.inl 2)}

private def dbV1 (a b : ℕ) : Set (StablePartition (doubleBroomGraph a b) 3) :=
  {P | P.partOf (.inl 0) ≠ P.partOf (.inl 2)}

private theorem partOf_eq_pair_of_mem_dbV0 {a b : ℕ}
    {P : StablePartition (doubleBroomGraph a b) 3} (hP : P ∈ dbV0 a b) :
    P.partOf (.inl 0) = ({.inl 0, .inl 2} : Set (Fin 3 ⊕ Fin a ⊕ Fin b)) := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (· ▸ P.mem_partOf_self _) (· ▸ hP ▸ P.mem_partOf_self _)⟩
  rcases x with k | _ | _
  · fin_cases k
    exacts [Or.inl rfl, absurd (by simp)
      (P.not_adj_of_mem_same_part (P.partOf_mem _) (P.mem_partOf_self _) hx), Or.inr rfl]
  · exact absurd (by simp) (P.not_adj_of_mem_same_part (P.partOf_mem _) (P.mem_partOf_self _) hx)
  · exact absurd (by simp)
      (P.not_adj_of_mem_same_part (P.partOf_mem (.inl 2)) (P.mem_partOf_self (.inl 2)) (hP ▸ hx))

private def dbEmb0 (a b : ℕ) : Unit ⊕ Fin a ⊕ Fin b → Fin 3 ⊕ Fin a ⊕ Fin b
  | .inl () => .inl 1 | .inr x => .inr x

private theorem dbEmb0_injective (a b : ℕ) : Function.Injective (dbEmb0 a b) := by
  rintro (⟨⟩ | _ | _) (⟨⟩ | _ | _) h <;> simp_all [dbEmb0]

private theorem dbEmb0_ne_endpoints (a b : ℕ) (x : Unit ⊕ Fin a ⊕ Fin b) :
    dbEmb0 a b x ≠ .inl 0 ∧ dbEmb0 a b x ≠ .inl 2 := by rcases x with ⟨⟩ | _ | _ <;> simp [dbEmb0]

private theorem exists_dbEmb0_eq {a b : ℕ} {z : Fin 3 ⊕ Fin a ⊕ Fin b}
    (h0 : z ≠ .inl 0) (h2 : z ≠ .inl 2) : ∃ x, dbEmb0 a b x = z := by
  rcases z with k | i | j
  · fin_cases k <;> [exact absurd rfl h0; exact ⟨.inl (), rfl⟩; exact absurd rfl h2]
  exacts [⟨.inr (.inl i), rfl⟩, ⟨.inr (.inr j), rfl⟩]

private theorem not_adj_dbEmb0 (a b : ℕ) (x y : Unit ⊕ Fin a ⊕ Fin b) :
    ¬ (doubleBroomGraph a b).Adj (dbEmb0 a b x) (dbEmb0 a b y) := by
  rcases x with ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | _ | _ <;> simp [dbEmb0]

private noncomputable def liftV0 (a b : ℕ)
    (P : StablePartition (⊥ : SimpleGraph (Unit ⊕ Fin a ⊕ Fin b)) 2) :
    StablePartition (doubleBroomGraph a b) 3 :=
  dbPartOfTwoSets {.inl 0, .inl 2} (dbEmb0 a b '' P.partOf (.inl ()))
    (Set.disjoint_left.mpr fun _ h1 ⟨x, _, hx⟩ ↦ h1.elim
      (fun h ↦ (dbEmb0_ne_endpoints a b x).1 (hx.trans h))
      (fun h ↦ (dbEmb0_ne_endpoints a b x).2 (hx.trans h)))
    (Set.mem_insert _ _) (Or.inl (Set.mem_insert_of_mem _ rfl)) (isIndep_pair_endpoints a b)
    (mk_isIndepSet fun _ ⟨x, _, hx⟩ _ ⟨y, _, hy⟩ hadj ↦ not_adj_dbEmb0 a b x y (hx ▸ hy ▸ hadj))

private theorem parts_liftV0 (a b : ℕ)
    (Q : StablePartition (⊥ : SimpleGraph (Unit ⊕ Fin a ⊕ Fin b)) 2) :
    (liftV0 a b Q).parts = ({.inl 0, .inl 2} : Set (Fin 3 ⊕ Fin a ⊕ Fin b)) ::ₘ
      Q.parts.map (Set.image (dbEmb0 a b)) := by
  have himg : ({.inl 0, .inl 2} ∪ dbEmb0 a b '' Q.partOf (.inl ()))ᶜ =
      dbEmb0 a b '' (Q.partOf (.inl ()))ᶜ := by
    ext z; constructor
    · intro hz; obtain ⟨x, rfl⟩ := exists_dbEmb0_eq
        (fun h ↦ hz (Or.inl (h ▸ Set.mem_insert _ _)))
        (fun h ↦ hz (Or.inl (h ▸ Set.mem_insert_of_mem _ rfl)))
      exact ⟨x, fun hx ↦ hz (Or.inr ⟨x, hx, rfl⟩), rfl⟩
    · rintro ⟨x, hx, rfl⟩ (h02 | ⟨y, hy, hyx⟩)
      · exact h02.elim (dbEmb0_ne_endpoints a b x).1 (dbEmb0_ne_endpoints a b x).2
      · exact hx (dbEmb0_injective a b hyx ▸ hy)
  rw [liftV0, parts_dbPartOfTwoSets, himg, parts_two_eq Q (.inl ()), Multiset.map_cons,
    Multiset.map_cons, Multiset.map_zero]

private theorem liftV0_mem_dbV0 (a b : ℕ)
    (P : StablePartition (⊥ : SimpleGraph (Unit ⊕ Fin a ⊕ Fin b)) 2) : liftV0 a b P ∈ dbV0 a b :=
  (StablePartition.partOf_eq_of_mem _ (by rw [parts_liftV0]; exact Multiset.mem_cons_self _ _)
      (Set.mem_insert _ _)).trans
    (StablePartition.partOf_eq_of_mem _ (by rw [parts_liftV0]; exact Multiset.mem_cons_self _ _)
      (Set.mem_insert_of_mem _ rfl)).symm

private theorem liftV0_injective (a b : ℕ) : Function.Injective (liftV0 a b) := fun _ _ h ↦
  StablePartition.ext (Multiset.map_injective (Set.image_injective.mpr (dbEmb0_injective a b))
    ((Multiset.cons_inj_right _).mp (by simpa only [parts_liftV0] using congrArg (·.parts) h)))

private noncomputable def bellDoubleBroomV0Iso (a b : ℕ) :
    (bellGraph (doubleBroomGraph a b) 3).induce (dbV0 a b) ≃g
      bellGraph (⊥ : SimpleGraph (Fin (a + b + 1))) 2 :=
  let f : StablePartition (⊥ : SimpleGraph (Unit ⊕ Fin a ⊕ Fin b)) 2 →
      {P : StablePartition (doubleBroomGraph a b) 3 // P ∈ dbV0 a b} :=
    fun Q ↦ ⟨liftV0 a b Q, liftV0_mem_dbV0 a b Q⟩
  have hbij : Function.Bijective f := ⟨fun _ _ h ↦ liftV0_injective a b (congrArg Subtype.val h),
    fun ⟨P, hP⟩ ↦ by
      classical
      let Q : StablePartition (⊥ : SimpleGraph (Unit ⊕ Fin a ⊕ Fin b)) 2 :=
        stablePartitionOfTwoSets (dbEmb0 a b ⁻¹' P.partOf (.inl 1))
          (dbEmb0 a b ⁻¹' P.partOf (.inl 1))ᶜ disjoint_compl_right (fun _ ↦ Classical.em _)
          (mk_isIndepSet fun _ _ _ _ hadj ↦ hadj) (mk_isIndepSet fun _ _ _ _ hadj ↦ hadj)
      refine ⟨Q, Subtype.ext ?_⟩
      have hn01 := P.partOf_ne_of_adj (u := .inl 0) (v := .inl 1) (by simp)
      have hbp : Q.partOf (.inl ()) = dbEmb0 a b ⁻¹' P.partOf (.inl 1) :=
        StablePartition.partOf_eq_of_mem _ (by
          dsimp only [Q]; rw [parts_stablePartitionOfTwoSets]; exact Multiset.mem_cons_self _ _)
          (P.mem_partOf_self _)
      have himg1 : dbEmb0 a b '' (dbEmb0 a b ⁻¹' P.partOf (.inl 1)) = P.partOf (.inl 1) := by
        ext z; simp only [Set.mem_image, Set.mem_preimage]
        refine ⟨fun ⟨_, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ?_⟩
        obtain ⟨x, rfl⟩ := exists_dbEmb0_eq
          (fun h ↦ hn01 (P.partOf_eq_of_mem (P.partOf_mem (.inl 1)) (h ▸ hz)))
          (fun h ↦ hn01 (hP.trans (P.partOf_eq_of_mem (P.partOf_mem (.inl 1)) (h ▸ hz))))
        exact ⟨x, hz, rfl⟩
      ext1; dsimp only [f, liftV0]
      rw [parts_dbPartOfTwoSets, hbp, himg1, ← partOf_eq_pair_of_mem_dbV0 hP,
        ← parts_three_eq P hn01]⟩
  let eFin : (⊥ : SimpleGraph (Unit ⊕ Fin a ⊕ Fin b)) ≃g (⊥ : SimpleGraph (Fin (a + b + 1))) :=
    { toEquiv := Fintype.equivFinOfCardEq (by simp; omega), map_rel_iff' := by simp }
  let hiso1 : bellGraph (⊥ : SimpleGraph (Unit ⊕ Fin a ⊕ Fin b)) 2 ≃g
      (bellGraph (doubleBroomGraph a b) 3).induce (dbV0 a b) :=
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' {Q₁ Q₂} := by
        have himg_sd : ∀ (x : Unit ⊕ Fin a ⊕ Fin b)
            (S : StablePartition (⊥ : SimpleGraph (Unit ⊕ Fin a ⊕ Fin b)) 2),
            (S.parts.map (Set.image (dbEmb0 a b))).map (· \ {dbEmb0 a b x}) =
              (S.eraseVertex x).map (Set.image (dbEmb0 a b)) := fun x S ↦ by
          rw [StablePartition.eraseVertex_def, Multiset.map_map, Multiset.map_map]
          congr 1; funext t; dsimp only [Function.comp_def]
          rw [← Set.image_singleton, ← Set.image_sdiff (dbEmb0_injective a b)]
        have hp_sd : ∀ x : Unit ⊕ Fin a ⊕ Fin b,
            ({.inl 0, .inl 2} : Set (Fin 3 ⊕ Fin a ⊕ Fin b)) \ {dbEmb0 a b x} = {.inl 0, .inl 2} :=
          fun x ↦ sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr fun h ↦
            h.elim (dbEmb0_ne_endpoints a b x).1 (dbEmb0_ne_endpoints a b x).2)
        change (bellGraph (doubleBroomGraph a b) 3).Adj (liftV0 a b Q₁) (liftV0 a b Q₂) ↔
          (bellGraph (⊥ : SimpleGraph (Unit ⊕ Fin a ⊕ Fin b)) 2).Adj Q₁ Q₂
        simp only [bellGraph_adj, adjAt_iff]; constructor
        · rintro ⟨z, hne, her⟩
          have h1 := liftV0_mem_dbV0 a b Q₁; have h2 := liftV0_mem_dbV0 a b Q₂
          obtain ⟨x, rfl⟩ := exists_dbEmb0_eq
            (fun h ↦ not_adjAt_of_partOf_eq (z := (.inl 0 : Fin 3 ⊕ Fin a ⊕ Fin b))
              ((partOf_eq_pair_of_mem_dbV0 h1).trans (partOf_eq_pair_of_mem_dbV0 h2).symm)
              (adjAt_iff.mpr ⟨hne, h ▸ her⟩))
            (fun h ↦ not_adjAt_of_partOf_eq (z := (.inl 2 : Fin 3 ⊕ Fin a ⊕ Fin b))
              ((h1.symm.trans (partOf_eq_pair_of_mem_dbV0 h1)).trans
                ((partOf_eq_pair_of_mem_dbV0 h2).symm.trans h2)) (adjAt_iff.mpr ⟨hne, h ▸ her⟩))
          refine ⟨x, fun h ↦ hne (congr_arg (liftV0 a b) h), ?_⟩
          rw [StablePartition.eraseVertex_def, StablePartition.eraseVertex_def,
            parts_liftV0, parts_liftV0] at her
          simp only [Multiset.map_cons, hp_sd, himg_sd] at her
          exact Multiset.map_injective (Set.image_injective.mpr (dbEmb0_injective a b))
            ((Multiset.cons_inj_right _).mp her)
        · rintro ⟨x, hne, her⟩; refine ⟨dbEmb0 a b x, fun h ↦ hne (liftV0_injective a b h), ?_⟩
          rw [StablePartition.eraseVertex_def, StablePartition.eraseVertex_def,
            parts_liftV0, parts_liftV0]
          simp only [Multiset.map_cons, hp_sd, himg_sd, her] }
  hiso1.symm.trans (bellGraphCongr eFin 2)

private def ofCubeV1 (a b : ℕ) (c : Fin a ⊕ Fin b → Bool) :
    StablePartition (doubleBroomGraph a b) 3 :=
  dbPartOfTwoSets
    (insert (.inl 0) {x | ∃ j : Fin b, x = .inr (.inr j) ∧ c (.inr j) = true})
    (insert (.inl 2) {x | ∃ i : Fin a, x = .inr (.inl i) ∧ c (.inl i) = true})
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with rfl | ⟨_, rfl, _⟩ <;> rcases h2 with h | ⟨_, h, _⟩ <;> simp at h)
    (Set.mem_insert _ _) (Or.inr (Set.mem_insert _ _))
    (mk_isIndepSet fun _ hx _ hy hadj ↦ by
      rcases hx with rfl | ⟨_, rfl, _⟩ <;> rcases hy with rfl | ⟨_, rfl, _⟩ <;> simp at hadj)
    (mk_isIndepSet fun _ hx _ hy hadj ↦ by
      rcases hx with rfl | ⟨_, rfl, _⟩ <;> rcases hy with rfl | ⟨_, rfl, _⟩ <;> simp at hadj)

private theorem partOf_ofCubeV1_zero (a b : ℕ) (c : Fin a ⊕ Fin b → Bool) :
    (ofCubeV1 a b c).partOf (.inl 0) =
      insert (.inl 0) {x | ∃ j : Fin b, x = .inr (.inr j) ∧ c (.inr j) = true} :=
  StablePartition.partOf_eq_of_mem _
    (by rw [ofCubeV1, parts_dbPartOfTwoSets]; exact Multiset.mem_cons_self _ _)
    (Set.mem_insert _ _)

private theorem partOf_ofCubeV1_two (a b : ℕ) (c : Fin a ⊕ Fin b → Bool) :
    (ofCubeV1 a b c).partOf (.inl 2) =
      insert (.inl 2) {x | ∃ i : Fin a, x = .inr (.inl i) ∧ c (.inl i) = true} :=
  StablePartition.partOf_eq_of_mem _ (by
    rw [ofCubeV1, parts_dbPartOfTwoSets]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (Set.mem_insert _ _)

private theorem ofCubeV1_mem_dbV1 (a b : ℕ) (c : Fin a ⊕ Fin b → Bool) :
    ofCubeV1 a b c ∈ dbV1 a b := fun h ↦ by
  have hm : (.inl 0 : Fin 3 ⊕ Fin a ⊕ Fin b) ∈ (ofCubeV1 a b c).partOf (.inl 2) := by
    rw [← h, partOf_ofCubeV1_zero]; exact Set.mem_insert _ _
  rw [partOf_ofCubeV1_two] at hm; rcases hm with h0 | ⟨_, hi, _⟩ <;> simp at *

private noncomputable def toCubeV1 (a b : ℕ)
    (P : {P : StablePartition (doubleBroomGraph a b) 3 // P ∈ dbV1 a b}) :
    Fin a ⊕ Fin b → Bool
  | .inl i => by
    classical exact decide ((.inr (.inl i) : Fin 3 ⊕ Fin a ⊕ Fin b) ∈ P.1.partOf (.inl 2))
  | .inr j => by
    classical exact decide ((.inr (.inr j) : Fin 3 ⊕ Fin a ⊕ Fin b) ∈ P.1.partOf (.inl 0))

private theorem ofCubeV1_toCubeV1 (a b : ℕ)
    (P : {P : StablePartition (doubleBroomGraph a b) 3 // P ∈ dbV1 a b}) :
    ofCubeV1 a b (toCubeV1 a b P) = P.1 := by
  classical
  have hn01 := P.1.partOf_ne_of_adj (u := .inl 0) (v := .inl 1) (by simp)
  have hn12 := P.1.partOf_ne_of_adj (u := .inl 1) (v := .inl 2) (by simp)
  have hS0 : (ofCubeV1 a b (toCubeV1 a b P)).partOf (.inl 0) = P.1.partOf (.inl 0) := by
    rw [partOf_ofCubeV1_zero]; ext x; rcases x with k | _ | _
    · fin_cases k
      · simp [P.1.mem_partOf_self]
      · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd (P.1.partOf_eq_of_mem
          (P.1.partOf_mem _) h).symm hn01⟩
      · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd (P.1.partOf_eq_of_mem
          (P.1.partOf_mem _) h).symm P.2⟩
    · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd (by simp)
        (P.1.not_adj_of_mem_same_part (P.1.partOf_mem _) (P.1.mem_partOf_self _) h)⟩
    · simp [toCubeV1, eq_comm]
  have hS2 : (ofCubeV1 a b (toCubeV1 a b P)).partOf (.inl 2) = P.1.partOf (.inl 2) := by
    rw [partOf_ofCubeV1_two]; ext x; rcases x with k | _ | _
    · fin_cases k
      · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd (P.1.partOf_eq_of_mem
          (P.1.partOf_mem _) h) P.2⟩
      · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd (P.1.partOf_eq_of_mem
          (P.1.partOf_mem _) h) hn12⟩
      · simp [P.1.mem_partOf_self]
    · simp [toCubeV1, eq_comm]
    · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd (by simp)
        (P.1.not_adj_of_mem_same_part (P.1.partOf_mem _) (P.1.mem_partOf_self _) h)⟩
  ext1; rw [parts_three_eq _ (ofCubeV1_mem_dbV1 a b _), parts_three_eq P.1 P.2, hS0, hS2]

private theorem toCubeV1_ofCubeV1 (a b : ℕ) (c : Fin a ⊕ Fin b → Bool)
    (hmem : ofCubeV1 a b c ∈ dbV1 a b := ofCubeV1_mem_dbV1 a b c) :
    toCubeV1 a b ⟨ofCubeV1 a b c, hmem⟩ = c := by
  classical funext s; rcases s with _ | _ <;>
    simp [toCubeV1, partOf_ofCubeV1_two, partOf_ofCubeV1_zero]

private theorem not_adjAt_center_of_mem_dbV1 {a b : ℕ}
    {P₁ P₂ : StablePartition (doubleBroomGraph a b) 3}
    (hP1 : P₁ ∈ dbV1 a b) (hP2 : P₂ ∈ dbV1 a b) :
    ∀ k : Fin 3, ¬ AdjAt (doubleBroomGraph a b) 3 (.inl k) P₁ P₂ := by
  intro k hadj
  obtain ⟨V₁, V₂, _, hV12, hv₁, hv₂, hP₁, hP₂⟩ := adjAt_iff_exists_parts.mp hadj
  have hV2_mem : V₂ ∈ P₁.parts := hP₁ ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have hP2_mem : insert (.inl k) V₂ ∈ P₂.parts :=
    hP₂ ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have hnotV1 : V₂ ≠ P₁.partOf (.inl k) := fun h ↦ by
    have hd := congr_arg (· \ {.inl k})
      ((P₁.partOf_eq_of_mem (hP₁ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert _ _)).symm.trans
        h.symm)
    rw [Set.insert_sdiff_self_of_notMem hv₁,
      sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hv₂)] at hd; exact hV12 hd
  have h01 := P₁.partOf_ne_of_adj (u := .inl 0) (v := .inl 1) (by simp)
  have h12 := P₁.partOf_ne_of_adj (u := .inl 1) (v := .inl 2) (by simp)
  have hp2 : (P₁.partOf (.inl 0) ∪ P₁.partOf (.inl 1))ᶜ = P₁.partOf (.inl 2) :=
    (P₁.partOf_eq_of_mem (parts_three_eq P₁ h01 ▸ by simp)
      (by simp [StablePartition.mem_partOf_iff, hP1.symm, h12.symm])).symm
  rw [parts_three_eq P₁ h01, hp2] at hV2_mem
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hV2_mem
  rcases hV2_mem with rfl | rfl | rfl
  all_goals
    have hkm := (P₂.partOf_eq_of_mem hP2_mem (Set.mem_insert _ _)).trans
      (P₂.partOf_eq_of_mem hP2_mem (Set.mem_insert_of_mem _ (P₁.mem_partOf_self _))).symm
    fin_cases k <;> first | exact absurd rfl hnotV1 | exact hP2 hkm | exact hP2 hkm.symm |
      exact P₂.partOf_ne_of_adj (by simp) hkm

private noncomputable def bellDoubleBroomV1Iso (a b : ℕ) :
    (bellGraph (doubleBroomGraph a b) 3).induce (dbV1 a b) ≃g hypercubeGraph (a + b) := by
  classical
  have hiso1 : indexedHypercubeGraph (Fin a ⊕ Fin b) ≃g
      (bellGraph (doubleBroomGraph a b) 3).induce (dbV1 a b) :=
    { toEquiv :=
        { toFun := fun c ↦ ⟨ofCubeV1 a b c, ofCubeV1_mem_dbV1 a b c⟩
          invFun := toCubeV1 a b
          left_inv := toCubeV1_ofCubeV1 a b
          right_inv := fun P ↦ Subtype.ext (ofCubeV1_toCubeV1 a b P) }
      map_rel_iff' {c₁ c₂} := by
        change (bellGraph (doubleBroomGraph a b) 3).Adj (ofCubeV1 a b c₁) (ofCubeV1 a b c₂) ↔
          (indexedHypercubeGraph (Fin a ⊕ Fin b)).Adj c₁ c₂
        simp only [bellGraph_adj, adjAt_iff]; constructor
        · rintro ⟨z, hne, her⟩; rcases z with k | s₀
          · exact absurd (adjAt_iff.mpr ⟨hne, her⟩) (not_adjAt_center_of_mem_dbV1
              (ofCubeV1_mem_dbV1 a b c₁) (ofCubeV1_mem_dbV1 a b c₂) k)
          · have hp0 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq her
              (by simp : (.inl 0 : Fin 3 ⊕ Fin a ⊕ Fin b) ≠ .inr s₀)
            have hp2 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq her
              (by simp : (.inl 2 : Fin 3 ⊕ Fin a ⊕ Fin b) ≠ .inr s₀)
            have heq_c : ∀ s : Fin a ⊕ Fin b, s ≠ s₀ → c₁ s = c₂ s := fun s hs ↦ by
              have hnz : (.inr s : Fin 3 ⊕ Fin a ⊕ Fin b) ≠ .inr s₀ := Sum.inr_injective.ne hs
              rcases s with i | j
              · have hm := congr_arg ((.inr (.inl i) : Fin 3 ⊕ Fin a ⊕ Fin b) ∈ ·) hp2
                simp [partOf_ofCubeV1_two, hnz] at hm
                cases h1 : c₁ (.inl i) <;> cases h2 : c₂ (.inl i) <;> simp_all
              · have hm := congr_arg ((.inr (.inr j) : Fin 3 ⊕ Fin a ⊕ Fin b) ∈ ·) hp0
                simp [partOf_ofCubeV1_zero, hnz] at hm
                cases h1 : c₁ (.inr j) <;> cases h2 : c₂ (.inr j) <;> simp_all
            have hc12 : c₁ ≠ c₂ := fun h ↦ hne (congr_arg (ofCubeV1 a b) h)
            exact indexedHypercubeGraph_adj.mpr ⟨s₀, fun h ↦ hc12 (funext fun s ↦
              if hs : s = s₀ then hs ▸ h else heq_c s hs), heq_c⟩
        · rw [indexedHypercubeGraph_adj]; rintro ⟨s₀, hne, heq⟩
          refine ⟨.inr s₀, fun h ↦ hne ?_, ?_⟩
          · have hc := congr_arg (toCubeV1 a b) (Subtype.ext h :
              (⟨ofCubeV1 a b c₁, ofCubeV1_mem_dbV1 a b c₁⟩ : {P // P ∈ dbV1 a b}) =
                ⟨ofCubeV1 a b c₂, ofCubeV1_mem_dbV1 a b c₂⟩)
            rw [toCubeV1_ofCubeV1, toCubeV1_ofCubeV1] at hc; exact congrFun hc s₀
          · rw [StablePartition.eraseVertex_def, StablePartition.eraseVertex_def,
              ofCubeV1, ofCubeV1, parts_dbPartOfTwoSets, parts_dbPartOfTwoSets]
            have hSu : insert (.inl 0) {x : Fin 3 ⊕ Fin a ⊕ Fin b | ∃ j : Fin b,
                x = .inr (.inr j) ∧ c₁ (.inr j) = true} \ {.inr s₀} = insert (.inl 0)
                {x : Fin 3 ⊕ Fin a ⊕ Fin b | ∃ j : Fin b,
                  x = .inr (.inr j) ∧ c₂ (.inr j) = true} \ {.inr s₀} := by
              ext x; rcases x with _ | _ | j <;>
                [simp; simp; by_cases hj : Sum.inr j = s₀ <;> simp [hj, heq (.inr j)]]
            have hSw : insert (.inl 2) {x : Fin 3 ⊕ Fin a ⊕ Fin b | ∃ i : Fin a,
                x = .inr (.inl i) ∧ c₁ (.inl i) = true} \ {.inr s₀} = insert (.inl 2)
                {x : Fin 3 ⊕ Fin a ⊕ Fin b | ∃ i : Fin a,
                  x = .inr (.inl i) ∧ c₂ (.inl i) = true} \ {.inr s₀} := by
              ext x; rcases x with _ | i | _ <;>
                [simp; by_cases hi : Sum.inl i = s₀ <;> simp [hi, heq (.inl i)]; simp]
            have hSc := compl_union_sdiff_eq hSu hSw
            simp only [Multiset.map_cons, Multiset.map_zero, hSu, hSw, hSc] }
  exact hiso1.symm.trans (hammingGraphCongr finSumFinEquiv (Equiv.refl Bool))

private def crossPart (a b : ℕ) (c : Fin a ⊕ Fin b → Bool) :
    StablePartition (doubleBroomGraph a b) 3 :=
  dbPartOfTwoSets {.inl 0, .inl 2} {x | ∃ s : Fin a ⊕ Fin b, x = .inr s ∧ c s = true}
    (Set.disjoint_left.mpr fun _ h1 ⟨_, hx, _⟩ ↦ by rcases h1 with rfl | rfl <;> simp at hx)
    (Set.mem_insert _ _) (Or.inl (Set.mem_insert_of_mem _ rfl)) (isIndep_pair_endpoints a b)
    (mk_isIndepSet fun _ ⟨_, hx, _⟩ _ ⟨_, hy, _⟩ hadj ↦ by subst hx; subst hy; simp at hadj)

private theorem crossPart_mem_dbV0 (a b : ℕ) (c : Fin a ⊕ Fin b → Bool) :
    crossPart a b c ∈ dbV0 a b := by
  have hm : ({.inl 0, .inl 2} : Set (Fin 3 ⊕ Fin a ⊕ Fin b)) ∈ (crossPart a b c).parts := by
    rw [crossPart, parts_dbPartOfTwoSets]; exact Multiset.mem_cons_self _ _
  exact (StablePartition.partOf_eq_of_mem _ hm (Set.mem_insert _ _)).trans
    (StablePartition.partOf_eq_of_mem _ hm (Set.mem_insert_of_mem _ rfl)).symm

private theorem adjAt_ofCubeV1_crossPart_zero (a b : ℕ) (cb : Fin b → Bool) :
    AdjAt (doubleBroomGraph a b) 3 (.inl 0)
      (ofCubeV1 a b (Sum.elim (fun _ ↦ false) cb))
      (crossPart a b (Sum.elim (fun _ ↦ false) cb)) := by
  rw [adjAt_iff]; refine ⟨fun h ↦ ofCubeV1_mem_dbV1 a b _ (h ▸ crossPart_mem_dbV0 a b _), ?_⟩
  rw [StablePartition.eraseVertex_def, StablePartition.eraseVertex_def, ofCubeV1, crossPart,
    parts_dbPartOfTwoSets, parts_dbPartOfTwoSets]
  have h1 : insert (.inl 0) {x : Fin 3 ⊕ Fin a ⊕ Fin b | ∃ j : Fin b,
      x = .inr (.inr j) ∧ Sum.elim (fun _ : Fin a ↦ false) cb (.inr j) = true} \ {.inl 0} =
      {x | ∃ s, x = .inr s ∧ Sum.elim (fun _ : Fin a ↦ false) cb s = true} \ {.inl 0} := by
    ext x; rcases x with _ | _ | _ <;> simp [Sum.elim_inr]
  have h2 : insert (.inl 2) {x : Fin 3 ⊕ Fin a ⊕ Fin b | ∃ i : Fin a,
      x = .inr (.inl i) ∧ Sum.elim (fun _ : Fin a ↦ false) cb (.inl i) = true} \ {.inl 0} =
      ({.inl 0, .inl 2} : Set (Fin 3 ⊕ Fin a ⊕ Fin b)) \ {.inl 0} := by ext x; simp
  have h3 := (compl_union_sdiff_eq h1 h2).trans (by rw [Set.union_comm])
  simp only [Multiset.map_cons, Multiset.map_zero, h1, h2, h3]; rw [Multiset.cons_swap]

private theorem adjAt_ofCubeV1_crossPart_two (a b : ℕ) (ca : Fin a → Bool) :
    AdjAt (doubleBroomGraph a b) 3 (.inl 2)
      (ofCubeV1 a b (Sum.elim ca (fun _ ↦ false)))
      (crossPart a b (Sum.elim ca (fun _ ↦ false))) := by
  rw [adjAt_iff]; refine ⟨fun h ↦ ofCubeV1_mem_dbV1 a b _ (h ▸ crossPart_mem_dbV0 a b _), ?_⟩
  rw [StablePartition.eraseVertex_def, StablePartition.eraseVertex_def, ofCubeV1, crossPart,
    parts_dbPartOfTwoSets, parts_dbPartOfTwoSets]
  have h1 : insert (.inl 0) {x : Fin 3 ⊕ Fin a ⊕ Fin b | ∃ j : Fin b,
      x = .inr (.inr j) ∧ Sum.elim ca (fun _ : Fin b ↦ false) (.inr j) = true} \ {.inl 2} =
      ({.inl 0, .inl 2} : Set (Fin 3 ⊕ Fin a ⊕ Fin b)) \ {.inl 2} := by ext x; simp
  have h2 : insert (.inl 2) {x : Fin 3 ⊕ Fin a ⊕ Fin b | ∃ i : Fin a,
      x = .inr (.inl i) ∧ Sum.elim ca (fun _ : Fin b ↦ false) (.inl i) = true} \ {.inl 2} =
      {x | ∃ s, x = .inr s ∧ Sum.elim ca (fun _ : Fin b ↦ false) s = true} \ {.inl 2} := by
    ext x; rcases x with _ | _ | _ <;> simp [Sum.elim_inl]
  have h3 := compl_union_sdiff_eq h1 h2
  simp only [Multiset.map_cons, Multiset.map_zero, h1, h2, h3]

private theorem card_crossEdges_bellDoubleBroom (a b : ℕ)
    [Fintype (StablePartition (doubleBroomGraph a b) 3)] [DecidablePred (· ∈ dbV0 a b)]
    [DecidableRel (bellGraph (doubleBroomGraph a b) 3).Adj] :
    (Finset.univ.filter fun pq :
        {P : StablePartition (doubleBroomGraph a b) 3 // P ∈ dbV0 a b} ×
        {Q : StablePartition (doubleBroomGraph a b) 3 // ¬ Q ∈ dbV0 a b} ↦
      (bellGraph (doubleBroomGraph a b) 3).Adj pq.1.1 pq.2.1).card = 2 ^ a + 2 ^ b - 1 := by
  classical
  let F1 : (Fin b → Bool) → {P // P ∈ dbV0 a b} × {Q // ¬ Q ∈ dbV0 a b} := fun cb ↦
    (⟨crossPart a b (Sum.elim (fun _ ↦ false) cb), crossPart_mem_dbV0 a b _⟩,
     ⟨ofCubeV1 a b (Sum.elim (fun _ ↦ false) cb), ofCubeV1_mem_dbV1 a b _⟩)
  let F2 : (Fin a → Bool) → {P // P ∈ dbV0 a b} × {Q // ¬ Q ∈ dbV0 a b} := fun ca ↦
    (⟨crossPart a b (Sum.elim ca (fun _ ↦ false)), crossPart_mem_dbV0 a b _⟩,
     ⟨ofCubeV1 a b (Sum.elim ca (fun _ ↦ false)), ofCubeV1_mem_dbV1 a b _⟩)
  have hF1_inj : Function.Injective F1 := fun _ _ h ↦ funext fun j ↦ by
    have hq := congr_arg (fun pq ↦ toCubeV1 a b ⟨pq.2.1, pq.2.2⟩) h
    dsimp only [F1] at hq
    rw [toCubeV1_ofCubeV1, toCubeV1_ofCubeV1] at hq
    exact congrFun hq (.inr j)
  have hF2_inj : Function.Injective F2 := fun _ _ h ↦ funext fun i ↦ by
    have hq := congr_arg (fun pq ↦ toCubeV1 a b ⟨pq.2.1, pq.2.2⟩) h
    dsimp only [F2] at hq
    rw [toCubeV1_ofCubeV1, toCubeV1_ofCubeV1] at hq
    exact congrFun hq (.inl i)
  let S1 : Finset _ := Finset.univ.image F1; let S2 : Finset _ := Finset.univ.image F2
  have hfilter : (Finset.univ.filter fun pq : {P // P ∈ dbV0 a b} × {Q // ¬ Q ∈ dbV0 a b} ↦
      (bellGraph (doubleBroomGraph a b) 3).Adj pq.1.1 pq.2.1) = S1 ∪ S2 := by
    ext ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2,
      Finset.mem_image]
    constructor
    · rw [bellGraph_adj]; rintro ⟨z, hz⟩
      have hzw : z = .inl 0 ∨ z = .inl 2 := by
        by_contra hnot; push Not at hnot
        have hp0 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq
          hz.eraseVertex_eq hnot.1.symm
        have hmem : (.inl 2 : Fin 3 ⊕ Fin a ⊕ Fin b) ∈ Q.partOf (.inl 0) \ {z} := by
          rw [← hp0, partOf_eq_pair_of_mem_dbV0 hP]
          exact ⟨Set.mem_insert_of_mem _ rfl, fun h ↦ hnot.2 h.symm⟩
        exact hQ (Q.partOf_eq_of_mem (Q.partOf_mem (.inl 0)) hmem.1).symm
      let c := toCubeV1 a b ⟨Q, hQ⟩
      have hcQ : ofCubeV1 a b c = Q := ofCubeV1_toCubeV1 a b ⟨Q, hQ⟩
      rcases hzw with rfl | rfl
      · have hq2 : Q.partOf (.inl 2) = {.inl 2} := by
          have hp2 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq
            hz.eraseVertex_eq.symm (by simp : (.inl 2 : Fin 3 ⊕ Fin a ⊕ Fin b) ≠ .inl 0)
          have h0n : (.inl 0 : Fin 3 ⊕ Fin a ⊕ Fin b) ∉ Q.partOf (.inl 2) := fun h ↦
            hQ (Q.partOf_eq_of_mem (Q.partOf_mem (.inl 2)) h)
          rw [← sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr h0n), hp2, ← hP,
            partOf_eq_pair_of_mem_dbV0 hP]; ext x; simp
        have hQ_eq : Q = ofCubeV1 a b (Sum.elim (fun _ ↦ false) (fun j ↦ c (.inr j))) := by
          rw [← hcQ]; congr 1; funext s; rcases s with i | j
          · simp [c, toCubeV1, hq2]
          · simp [c]
        have hP_eq := subsingleton_adjAt_tree (isTree_doubleBroomGraph a b) Q (.inl 0) hz.symm
          (hQ_eq ▸ adjAt_ofCubeV1_crossPart_zero a b (fun j ↦ c (.inr j)))
        exact Or.inl ⟨_, Prod.ext (Subtype.ext hP_eq.symm) (Subtype.ext hQ_eq.symm)⟩
      · have hq0 : Q.partOf (.inl 0) = {.inl 0} := by
          have hp0 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq
            hz.eraseVertex_eq.symm (by simp : (.inl 0 : Fin 3 ⊕ Fin a ⊕ Fin b) ≠ .inl 2)
          have h2n : (.inl 2 : Fin 3 ⊕ Fin a ⊕ Fin b) ∉ Q.partOf (.inl 0) := fun h ↦
            hQ (Q.partOf_eq_of_mem (Q.partOf_mem (.inl 0)) h).symm
          rw [← sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr h2n), hp0,
            partOf_eq_pair_of_mem_dbV0 hP]; ext x; simp
        have hQ_eq : Q = ofCubeV1 a b (Sum.elim (fun i ↦ c (.inl i)) (fun _ ↦ false)) := by
          rw [← hcQ]; congr 1; funext s; rcases s with i | j
          · simp [c]
          · simp [c, toCubeV1, hq0]
        have hP_eq := subsingleton_adjAt_tree (isTree_doubleBroomGraph a b) Q (.inl 2) hz.symm
          (hQ_eq ▸ adjAt_ofCubeV1_crossPart_two a b (fun i ↦ c (.inl i)))
        exact Or.inr ⟨_, Prod.ext (Subtype.ext hP_eq.symm) (Subtype.ext hQ_eq.symm)⟩
    · rintro (⟨cb, h⟩ | ⟨ca, h⟩) <;> rcases Prod.mk.inj h with ⟨h1, h2⟩ <;>
        rw [← Subtype.mk.inj h1, ← Subtype.mk.inj h2, bellGraph_adj]
      exacts [⟨.inl 0, (adjAt_ofCubeV1_crossPart_zero a b cb).symm⟩,
        ⟨.inl 2, (adjAt_ofCubeV1_crossPart_two a b ca).symm⟩]
  have hinter : S1 ∩ S2 = {F1 (fun _ ↦ false)} := by
    ext pq; simp only [Finset.mem_inter, S1, S2, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨⟨fun _ ↦ false, rfl⟩, ⟨fun _ ↦ false, rfl⟩⟩⟩
    rintro ⟨⟨cb, h1⟩, ⟨ca, h2⟩⟩
    have hq := congr_arg (fun x ↦ toCubeV1 a b ⟨x.2.1, x.2.2⟩) (h1.trans h2.symm)
    dsimp only [F1, F2] at hq; rw [toCubeV1_ofCubeV1, toCubeV1_ofCubeV1] at hq
    have hcb : cb = fun _ ↦ false := funext fun j ↦ by
      simpa using (congrFun hq (.inr j)).symm
    rw [← h1, hcb]
  have hS1 : S1.card = 2 ^ b := by simp [S1, Finset.card_image_of_injective _ hF1_inj]
  have hS2 : S2.card = 2 ^ a := by simp [S2, Finset.card_image_of_injective _ hF2_inj]
  have hsum := Finset.card_union_add_card_inter S1 S2
  rw [← hfilter, hinter, Finset.card_singleton, hS1, hS2] at hsum; omega

/-- `lem:double-broom-reconstruction`: for `2 ≤ a + b`, the Bell `3`-coloring graph of
`doubleBroomGraph a b` has `(2 * (a + b) + 1) * 2 ^ (a + b - 1) + 2 ^ a + 2 ^ b - 1` edges. -/
theorem card_edgeFinset_bellGraph_doubleBroom (a b : ℕ) (hab : 2 ≤ a + b)
    [Fintype (bellGraph (doubleBroomGraph a b) 3).edgeSet] :
    (bellGraph (doubleBroomGraph a b) 3).edgeFinset.card =
      (2 * (a + b) + 1) * 2 ^ (a + b - 1) + 2 ^ a + 2 ^ b - 1 := by
  classical
  let _ : Fintype (StablePartition (doubleBroomGraph a b) 3) := Fintype.ofFinite _
  let _ : Fintype ((bellGraph (doubleBroomGraph a b) 3).induce {P | P ∈ dbV0 a b}).edgeSet :=
    Fintype.ofFinite _
  let _ : Fintype ((bellGraph (doubleBroomGraph a b) 3).induce (dbV0 a b)).edgeSet :=
    Fintype.ofFinite _
  let _ : Fintype ((bellGraph (doubleBroomGraph a b) 3).induce {P | ¬ P ∈ dbV0 a b}).edgeSet :=
    Fintype.ofFinite _
  let _ : Fintype ((bellGraph (doubleBroomGraph a b) 3).induce (dbV1 a b)).edgeSet :=
    Fintype.ofFinite _
  let _ : Fintype (bellGraph (⊥ : SimpleGraph (Fin (a + b + 1))) 2).edgeSet := Fintype.ofFinite _
  let e0 : (bellGraph (doubleBroomGraph a b) 3).induce {P | P ∈ dbV0 a b} ≃g
      (bellGraph (doubleBroomGraph a b) 3).induce (dbV0 a b) :=
    ⟨⟨fun P ↦ ⟨P.1, P.2⟩, fun P ↦ ⟨P.1, P.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  let e1 : (bellGraph (doubleBroomGraph a b) 3).induce {P | ¬ P ∈ dbV0 a b} ≃g
      (bellGraph (doubleBroomGraph a b) 3).induce (dbV1 a b) :=
    ⟨⟨fun P ↦ ⟨P.1, P.2⟩, fun P ↦ ⟨P.1, P.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hpart := card_edgeFinset_partition (bellGraph (doubleBroomGraph a b) 3)
    (fun P ↦ P ∈ dbV0 a b) (2 ^ a + 2 ^ b - 1) (card_crossEdges_bellDoubleBroom a b)
  have hV0 : ((bellGraph (doubleBroomGraph a b) 3).induce {P | P ∈ dbV0 a b}).edgeFinset.card =
      (a + b + 1) * 2 ^ (a + b - 1) := by
    rw [e0.card_edgeFinset_eq, (bellDoubleBroomV0Iso a b).card_edgeFinset_eq,
      card_edgeFinset_bellGraph_bot_two (by omega : 3 ≤ a + b + 1),
      show a + b + 1 - 2 = a + b - 1 by omega]
  have hV1 : ((bellGraph (doubleBroomGraph a b) 3).induce {P | ¬ P ∈ dbV0 a b}).edgeFinset.card =
      (a + b) * 2 ^ (a + b - 1) := by
    rw [e1.card_edgeFinset_eq, (bellDoubleBroomV1Iso a b).card_edgeFinset_eq,
      card_edgeFinset_hypercubeGraph]
  rw [hpart, hV0, hV1, show (a + b + 1) * 2 ^ (a + b - 1) + (a + b) * 2 ^ (a + b - 1) =
    (2 * (a + b) + 1) * 2 ^ (a + b - 1) by rw [← Nat.add_mul]; congr 1; omega]
  have hpa := Nat.one_le_two_pow (n := a); have hpb := Nat.one_le_two_pow (n := b); omega

/-! ### Reconstruction of Double Brooms (`bell-graph.tex:1541`) -/

private theorem eq_or_swap_of_two_pow_add_wlog {a b c d : ℕ}
    (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c)
    (hsum : a + b = c + d) (hpow : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  by_cases heq : a = c
  · exact ⟨heq, by omega⟩
  · have h1 : 2 ^ a * (1 + 2 ^ (b - a)) = 2 ^ a * (2 ^ (c - a) + 2 ^ (d - a)) := by
      simp only [Nat.mul_add, Nat.mul_one, ← pow_add, Nat.add_sub_of_le (by omega : a ≤ b),
        Nat.add_sub_of_le hac, Nat.add_sub_of_le (hac.trans hcd), hpow]
    have h2 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) h1
    obtain ⟨kb, hkb⟩ := dvd_pow_self 2 (by omega : b - a ≠ 0)
    obtain ⟨kc, hkc⟩ := dvd_pow_self 2 (by omega : c - a ≠ 0)
    obtain ⟨kd, hkd⟩ := dvd_pow_self 2 (by omega : d - a ≠ 0)
    have hm := congr_arg (· % 2) h2; rw [hkb, hkc, hkd] at hm; omega

private theorem eq_or_swap_of_two_pow_add {a b c d : ℕ}
    (hsum : a + b = c + d) (hpow : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hle : ∀ (x y z w : ℕ), x ≤ y → z ≤ w → x + y = z + w →
      2 ^ x + 2 ^ y = 2 ^ z + 2 ^ w → x = z ∧ y = w := fun x y z w hxy hzw hs hp ↦
    (le_total x z).elim (eq_or_swap_of_two_pow_add_wlog hxy hzw · hs hp) fun hzx ↦
      have h := eq_or_swap_of_two_pow_add_wlog hzw hxy hzx hs.symm hp.symm; ⟨h.1.symm, h.2.symm⟩
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact Or.inl (hle a b c d hab hcd hsum hpow)
  · exact Or.inr (hle a b d c hab hdc (by omega) (by rw [hpow, add_comm]))
  · have h := hle b a c d hba hcd (by omega) (by rw [add_comm (2 ^ b), hpow])
    exact Or.inr ⟨h.2, h.1⟩
  · have h := hle b a d c hba hdc (by omega) (by rw [add_comm (2 ^ b), hpow, add_comm (2 ^ d)])
    exact Or.inl ⟨h.2, h.1⟩

/-- For `2 ≤ a + b` and `2 ≤ c + d`, an isomorphism `B_3(B(3, a, b)) ≃g B_3(B(3, c, d))` forces
`{a, b} = {c, d}`. -/
theorem eq_or_swap_of_bellGraph_doubleBroom_iso {a b c d : ℕ}
    (hab : 2 ≤ a + b) (hcd : 2 ≤ c + d)
    (e : bellGraph (doubleBroomGraph a b) 3 ≃g bellGraph (doubleBroomGraph c d) 3) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have hcard := card_eq_of_bellGraph_tree_iso
    (isTree_doubleBroomGraph a b) (isTree_doubleBroomGraph c d) (by simp) e
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  let _ : Fintype (bellGraph (doubleBroomGraph a b) 3).edgeSet := Fintype.ofFinite _
  let _ : Fintype (bellGraph (doubleBroomGraph c d) 3).edgeSet := Fintype.ofFinite _
  have hedge := e.card_edgeFinset_eq
  rw [card_edgeFinset_bellGraph_doubleBroom a b hab,
    card_edgeFinset_bellGraph_doubleBroom c d hcd, show a + b = c + d by omega] at hedge
  generalize (2 * (c + d) + 1) * 2 ^ (c + d - 1) = M at hedge
  have h1 := Nat.one_le_two_pow (n := a); have h2 := Nat.one_le_two_pow (n := b)
  have h3 := Nat.one_le_two_pow (n := c); have h4 := Nat.one_le_two_pow (n := d)
  exact eq_or_swap_of_two_pow_add (by omega) (by omega)

/-- Reconstruction of double brooms (`bell-graph.tex:1541`): for `2 ≤ a + b` and `2 ≤ c + d`,
`B_3(B(3, a, b)) ≃g B_3(B(3, c, d))` implies `B(3, a, b) ≃g B(3, c, d)`. -/
theorem doubleBroomGraph_iso_of_bellGraph_iso {a b c d : ℕ}
    (hab : 2 ≤ a + b) (hcd : 2 ≤ c + d)
    (e : bellGraph (doubleBroomGraph a b) 3 ≃g bellGraph (doubleBroomGraph c d) 3) :
    Nonempty (doubleBroomGraph a b ≃g doubleBroomGraph c d) := by
  rcases eq_or_swap_of_bellGraph_doubleBroom_iso hab hcd e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨Iso.refl⟩, ⟨doubleBroomGraphComm a b⟩]

end Papers.arxiv_2512_10177
